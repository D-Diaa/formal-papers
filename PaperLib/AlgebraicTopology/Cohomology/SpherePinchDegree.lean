module

public import PaperLib.AlgebraicTopology.Cohomology.SimplexBoundaryDegree
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv

/-!
# Face-Pinching Degree Modification on Spheres

This module proves the intrinsic face-pinching degree modification theorem
(`PaperLib.exists_facePinch_simplexBoundaryDeg`) for maps on the boundary of a standard
`(d + 3)`-simplex into `StdSphere (d + 2)` (`d : ℕ`):

1. **Latitude meridian push maps**:
   Piecewise-linear latitude stretch maps `lowerLat a b` and `upperLat c` and their jointly
   continuous meridian pushes `meridianPush` on `StdSphere (d + 2)`.
2. **Three-region latitude pinch and small-chains additivity**:
   For parameters `-1 ≤ a < b < c < 1`, the map `latPinch` agrees with `g` below latitude `a`, is
   constant `g N` on `[b, c]`, and applies `α` above latitude `c`. Homotoping `(a, b, c)` to
   `(-1, -1/4, 1/4)` and applying chain-level additivity on the small singular subcomplex of the
   two-set open cover `{x_last < 1/4}, {x_last > -1/4}`
   (`TauCeti.isIso_homologyMap_smallSingularChainι`) yields
   `sphereSelfDeg d (latPinch) = sphereSelfDeg d g + sphereSelfDeg d α`.
3. **Intrinsic face-pinching degree modification (`PaperLib.exists_facePinch_simplexBoundaryDeg`)**:
   Given `f₀ : C(StdSimplexFun (d + 2), StdSphere (d + 2))` and `k : ℤ`, there is a modified map
   `f₁` agreeing with `f₀` on `∂Δ^{d+2}` such that replacing `f₀` by `f₁` on the `r`-th face of
   any `h : C(StdSimplexBdry (d + 3), StdSphere (d + 2))` changes `simplexBoundaryDeg d` by
   `(-1) ^ (r : ℕ) * k`.

## Main declarations

- `PaperLib.exists_facePinch_simplexBoundaryDeg`

## References

- Hatcher (2002), *Algebraic Topology*, Sections 2.2 and 4.2, Cambridge University Press.
- Spanier (1966), *Algebraic Topology*, Chapter 8, McGraw-Hill.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Set Topology TauCeti
open scoped RealInnerProductSpace Topology.Homotopy

namespace PaperLib

/-! ### 1. Piecewise-Linear Latitude Maps and Meridian Push -/

private def lowerLat (a b s : ℝ) : ℝ :=
  if s ≤ a then s
  else if s ≤ b then a + (1 - a) / (b - a) * (s - a)
  else 1

private def upperLat (c s : ℝ) : ℝ :=
  if s ≤ c then -1
  else -1 + 2 / (1 - c) * (s - c)

private abbrev LowerParam : Type := {q : ℝ × ℝ // -1 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1}

private abbrev UpperParam : Type := {c : ℝ // -1 ≤ c ∧ c < 1}

private lemma continuous_lowerLat_joint :
    Continuous (fun p : LowerParam × ℝ ↦ lowerLat p.1.1.1 p.1.1.2 p.2) := by
  have heq : ∀ p : LowerParam × ℝ,
      lowerLat p.1.1.1 p.1.1.2 p.2 =
        if p.2 ≤ p.1.1.1 then p.2
        else min 1 (p.1.1.1 + (1 - p.1.1.1) / (p.1.1.2 - p.1.1.1) * (p.2 - p.1.1.1)) := by
    rintro ⟨⟨⟨a, b⟩, ha, hab, hb⟩, s⟩
    simp only [lowerLat]
    by_cases hsa : s ≤ a
    · simp [hsa]
    · simp only [hsa, ↓reduceIte]
      have hba : 0 < b - a := sub_pos.mpr hab
      by_cases hsb : s ≤ b
      · simp only [hsb, ↓reduceIte]
        have hle : a + (1 - a) / (b - a) * (s - a) ≤ 1 := by
          have h1 : (s - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
          have h2 : 0 ≤ 1 - a := by linarith
          have h3 : (1 - a) / (b - a) * (s - a) = (1 - a) * ((s - a) / (b - a)) := by ring
          nlinarith
        exact (min_eq_right hle).symm
      · simp only [hsb, ↓reduceIte]
        have hge : 1 ≤ a + (1 - a) / (b - a) * (s - a) := by
          have h1 : 1 ≤ (s - a) / (b - a) := (one_le_div hba).mpr (by linarith)
          have h2 : 0 ≤ 1 - a := by linarith
          have h3 : (1 - a) / (b - a) * (s - a) = (1 - a) * ((s - a) / (b - a)) := by ring
          nlinarith
        exact (min_eq_left hge).symm
  simp_rw [heq]
  have ha : Continuous (fun p : LowerParam × ℝ ↦ p.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous (fun p : LowerParam × ℝ ↦ p.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  refine Continuous.if_le continuous_snd ?_ continuous_snd ha ?_
  · exact continuous_const.min (ha.add (((continuous_const.sub ha).div (hb.sub ha)
      (fun p ↦ (sub_pos.mpr p.1.2.2.1).ne')).mul (continuous_snd.sub ha)))
  · rintro ⟨⟨⟨a, b⟩, ha, hab, hb⟩, s⟩ hEq
    change s = a at hEq
    subst hEq
    simp only [sub_self, mul_zero, add_zero]
    exact (min_eq_right (hab.le.trans hb)).symm

private lemma continuous_upperLat_joint :
    Continuous (fun p : UpperParam × ℝ ↦ upperLat p.1.1 p.2) := by
  have heq : ∀ p : UpperParam × ℝ,
      upperLat p.1.1 p.2 = max (-1) (-1 + 2 / (1 - p.1.1) * (p.2 - p.1.1)) := by
    rintro ⟨⟨c, hc1, hc2⟩, s⟩
    simp only [upperLat]
    have hpos : 0 < 1 - c := sub_pos.mpr hc2
    by_cases hsc : s ≤ c
    · simp only [hsc, ↓reduceIte]
      have hle : -1 + 2 / (1 - c) * (s - c) ≤ -1 := by
        have : 2 / (1 - c) * (s - c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hpos.le) (sub_nonpos.mpr hsc)
        linarith
      exact (max_eq_left hle).symm
    · simp only [hsc, ↓reduceIte]
      have hge : -1 ≤ -1 + 2 / (1 - c) * (s - c) := by
        have : 0 ≤ 2 / (1 - c) * (s - c) :=
          mul_nonneg (div_nonneg (by norm_num) hpos.le) (sub_nonneg.mpr (not_le.mp hsc).le)
        linarith
      exact (max_eq_right hge).symm
  simp_rw [heq]
  have hc : Continuous (fun p : UpperParam × ℝ ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_const.max (continuous_const.add
    ((continuous_const.div (continuous_const.sub hc)
      (fun p ↦ (sub_pos.mpr p.1.2.2).ne')).mul (continuous_snd.sub hc)))

private lemma lowerLat_mem_Icc {a b s : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs1 : -1 ≤ s) (hs2 : s ≤ 1) : -1 ≤ lowerLat a b s ∧ lowerLat a b s ≤ 1 := by
  simp only [lowerLat]
  by_cases hsa : s ≤ a
  · simp only [hsa, ↓reduceIte]; exact ⟨hs1, hs2⟩
  · simp only [hsa, ↓reduceIte]
    have hba : 0 < b - a := sub_pos.mpr hab
    by_cases hsb : s ≤ b
    · simp only [hsb, ↓reduceIte]
      have h0 : 0 ≤ (1 - a) / (b - a) * (s - a) :=
        mul_nonneg (div_nonneg (by linarith) hba.le) (by linarith)
      have h1 : (1 - a) / (b - a) * (s - a) ≤ 1 - a := by
        have hr : (s - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
        have heq : (1 - a) / (b - a) * (s - a) = (1 - a) * ((s - a) / (b - a)) := by ring
        nlinarith
      exact ⟨by linarith, by linarith⟩
    · simp [hsb]

private lemma upperLat_mem_Icc {c s : ℝ} (_hc1 : -1 ≤ c) (hc2 : c < 1)
    (_hs1 : -1 ≤ s) (hs2 : s ≤ 1) : -1 ≤ upperLat c s ∧ upperLat c s ≤ 1 := by
  simp only [upperLat]
  by_cases hsc : s ≤ c
  · simp [hsc]
  · simp only [hsc, ↓reduceIte]
    have hpos : 0 < 1 - c := sub_pos.mpr hc2
    have h0 : 0 ≤ 2 / (1 - c) * (s - c) :=
      mul_nonneg (div_nonneg (by norm_num) hpos.le) (by linarith)
    have h1 : 2 / (1 - c) * (s - c) ≤ 2 := by
      have hr : (s - c) / (1 - c) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have heq : 2 / (1 - c) * (s - c) = 2 * ((s - c) / (1 - c)) := by ring
      linarith
    exact ⟨by linarith, by linarith⟩

private lemma lowerLat_pole {a b s : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs : s ^ 2 = 1) : (lowerLat a b s) ^ 2 = 1 := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp only [lowerLat]
    by_cases h1a : (1 : ℝ) ≤ a
    · simp [h1a]
    · simp only [h1a, ↓reduceIte]
      by_cases h1b : (1 : ℝ) ≤ b
      · have hb1 : b = 1 := le_antisymm hb h1b
        have hpos : (1 : ℝ) - a ≠ 0 := by linarith
        simp [hb1, div_self hpos]
      · simp [h1b]
  · simp [lowerLat, ha]

private lemma upperLat_pole {c s : ℝ} (hc1 : -1 ≤ c) (hc2 : c < 1)
    (hs : s ^ 2 = 1) : (upperLat c s) ^ 2 = 1 := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · have hnot : ¬ (1 : ℝ) ≤ c := not_le.mpr hc2
    have hpos : (1 : ℝ) - c ≠ 0 := (sub_pos.mpr hc2).ne'
    simp only [upperLat, hnot, ↓reduceIte, div_mul_cancel₀ _ hpos]
    norm_num
  · simp [upperLat, hc1]

private def sphereSouthPole (n : ℕ) : StdSphere n :=
  ⟨-(sphereNorthPole n).1, by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp (sphereNorthPole n).2⟩

private lemma sphereNorthPole_apply {n : ℕ} (i : Fin (n + 1)) :
    (sphereNorthPole n).1.ofLp i = if i = Fin.last n then 1 else 0 := by
  rw [coe_sphereNorthPole]
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma sphereSouthPole_apply {n : ℕ} (i : Fin (n + 1)) :
    (sphereSouthPole n).1.ofLp i = if i = Fin.last n then -1 else 0 := by
  simp only [sphereSouthPole, PiLp.neg_apply, sphereNorthPole_apply]
  split_ifs <;> ring

private lemma sphere_sum_sq {d : ℕ} (x : StdSphere (d + 2)) :
    ∑ i : Fin (d + 3), (x.1.ofLp i) ^ 2 = 1 := by
  have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have h2 : ‖x.1‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

private lemma sphere_last_mem_Icc {d : ℕ} (x : StdSphere (d + 2)) :
    -1 ≤ x.1.ofLp (Fin.last (d + 2)) ∧ x.1.ofLp (Fin.last (d + 2)) ≤ 1 := by
  have hle : |x.1.ofLp (Fin.last (d + 2))| ≤ 1 := by
    calc |x.1.ofLp (Fin.last (d + 2))| = ‖x.1.ofLp (Fin.last (d + 2))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 (Fin.last (d + 2))
      _ = 1 := mem_sphere_zero_iff_norm.mp x.2
  exact abs_le.mp hle

private lemma continuous_sphere_coord {d : ℕ} (i : Fin (d + 3)) :
    Continuous (fun x : StdSphere (d + 2) ↦ x.1.ofLp i) :=
  (continuous_apply i).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin (d + 3) ↦ ℝ)).comp continuous_subtype_val)

private def meridianPushVec {d : ℕ} (lat : StdSphere (d + 2) → ℝ)
    (x : StdSphere (d + 2)) : EuclideanSpace ℝ (Fin (d + 3)) :=
  let s : ℝ := x.1.ofLp (Fin.last (d + 2))
  let y : ℝ := lat x
  let coeff : ℝ := if s ^ 2 < 1 then Real.sqrt (1 - y ^ 2) / Real.sqrt (1 - s ^ 2) else 0
  (WithLp.equiv 2 (Fin (d + 3) → ℝ)).symm fun i ↦
    if i = Fin.last (d + 2) then y else coeff * x.1.ofLp i

private lemma meridianPushVec_mem_sphere {d : ℕ} (lat : StdSphere (d + 2) → ℝ)
    (hlat : ∀ x, -1 ≤ lat x ∧ lat x ≤ 1)
    (hpole : ∀ x, (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 → (lat x) ^ 2 = 1)
    (x : StdSphere (d + 2)) :
    meridianPushVec lat x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 := by
  have hhoriz : ∑ i : Fin (d + 2), (x.1.ofLp i.castSucc) ^ 2 =
      1 - (x.1.ofLp (Fin.last (d + 2))) ^ 2 := by
    have hsplit := Fin.sum_univ_castSucc (fun i : Fin (d + 3) ↦ (x.1.ofLp i) ^ 2)
    linarith [sphere_sum_sq x]
  have hy2 : 0 ≤ 1 - (lat x) ^ 2 := by nlinarith [(hlat x).1, (hlat x).2]
  have hs2 : 0 ≤ 1 - (x.1.ofLp (Fin.last (d + 2))) ^ 2 := by
    rw [← hhoriz]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [mem_sphere_zero_iff_norm]
  have hv2 : ‖meridianPushVec lat x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, meridianPushVec, WithLp.equiv_symm_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, mul_pow, ← Finset.mul_sum, hhoriz]
    by_cases hlt : (x.1.ofLp (Fin.last (d + 2))) ^ 2 < 1
    · have hpos : 0 < 1 - (x.1.ofLp (Fin.last (d + 2))) ^ 2 := sub_pos.mpr hlt
      simp only [hlt, ↓reduceIte, div_pow, Real.sq_sqrt hy2, Real.sq_sqrt hpos.le,
        div_mul_cancel₀ _ hpos.ne']
      ring
    · have hs1 : (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 :=
        le_antisymm (by linarith) (not_lt.mp hlt)
      have hy1 : (lat x) ^ 2 = 1 := hpole x hs1
      simp only [hlt, ↓reduceIte, zero_pow two_ne_zero, zero_mul, zero_add, hy1]
  have hnn : 0 ≤ ‖meridianPushVec lat x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖meridianPushVec lat x‖ - 1)]

/-- Meridian push map on `StdSphere (d + 2)` sending latitude `x_last` to `y = lat x ∈ [-1, 1]`. -/
private def meridianPush {d : ℕ} (lat : StdSphere (d + 2) → ℝ)
    (hlat : ∀ x, -1 ≤ lat x ∧ lat x ≤ 1)
    (hpole : ∀ x, (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 → (lat x) ^ 2 = 1)
    (x : StdSphere (d + 2)) : StdSphere (d + 2) :=
  ⟨meridianPushVec lat x, meridianPushVec_mem_sphere lat hlat hpole x⟩

private lemma meridianPush_apply {d : ℕ} (lat : StdSphere (d + 2) → ℝ)
    (hlat : ∀ x, -1 ≤ lat x ∧ lat x ≤ 1)
    (hpole : ∀ x, (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 → (lat x) ^ 2 = 1)
    (x : StdSphere (d + 2)) (i : Fin (d + 3)) :
    (meridianPush lat hlat hpole x).1.ofLp i =
      if i = Fin.last (d + 2) then lat x
      else (if (x.1.ofLp (Fin.last (d + 2))) ^ 2 < 1 then
        Real.sqrt (1 - (lat x) ^ 2) / Real.sqrt (1 - (x.1.ofLp (Fin.last (d + 2))) ^ 2)
        else 0) * x.1.ofLp i := rfl

private lemma meridianPush_eq_north_of_eq_one {d : ℕ} (lat : StdSphere (d + 2) → ℝ)
    (hlat : ∀ x, -1 ≤ lat x ∧ lat x ≤ 1)
    (hpole : ∀ x, (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 → (lat x) ^ 2 = 1)
    {x : StdSphere (d + 2)} (hy : lat x = 1) :
    meridianPush lat hlat hpole x = sphereNorthPole (d + 2) := by
  apply Subtype.ext; ext i
  simp only [meridianPush_apply, sphereNorthPole_apply, hy]
  split_ifs <;> simp

private lemma meridianPush_eq_south_of_eq_neg_one {d : ℕ} (lat : StdSphere (d + 2) → ℝ)
    (hlat : ∀ x, -1 ≤ lat x ∧ lat x ≤ 1)
    (hpole : ∀ x, (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 → (lat x) ^ 2 = 1)
    {x : StdSphere (d + 2)} (hy : lat x = -1) :
    meridianPush lat hlat hpole x = sphereSouthPole (d + 2) := by
  apply Subtype.ext; ext i
  simp only [meridianPush_apply, sphereSouthPole_apply, hy]
  split_ifs <;> simp

private lemma meridianPush_eq_self_of_eq {d : ℕ} (lat : StdSphere (d + 2) → ℝ)
    (hlat : ∀ x, -1 ≤ lat x ∧ lat x ≤ 1)
    (hpole : ∀ x, (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 → (lat x) ^ 2 = 1)
    {x : StdSphere (d + 2)} (hy : lat x = x.1.ofLp (Fin.last (d + 2))) :
    meridianPush lat hlat hpole x = x := by
  apply Subtype.ext; ext i
  simp only [meridianPush_apply, hy]
  by_cases hi : i = Fin.last (d + 2)
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    by_cases hlt : (x.1.ofLp (Fin.last (d + 2))) ^ 2 < 1
    · have hpos : 0 < Real.sqrt (1 - (x.1.ofLp (Fin.last (d + 2))) ^ 2) :=
        Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      simp [hlt, div_self hpos.ne']
    · simp only [hlt, ↓reduceIte, zero_mul]
      have hsplit := Fin.sum_univ_castSucc (fun j : Fin (d + 3) ↦ (x.1.ofLp j) ^ 2)
      have h0 : ∑ j : Fin (d + 2), (x.1.ofLp j.castSucc) ^ 2 = 0 := by
        have hge : 0 ≤ ∑ j : Fin (d + 2), (x.1.ofLp j.castSucc) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [sphere_sum_sq x, not_lt.mp hlt]
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      have hsq : (x.1.ofLp j.castSucc) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 j (Finset.mem_univ j)
      exact (sq_eq_zero_iff.mp hsq).symm

private lemma continuous_meridianPush_joint {d : ℕ} {P : Type*} [TopologicalSpace P]
    (lat : P × StdSphere (d + 2) → ℝ) (hcont : Continuous lat)
    (hlat : ∀ p x, -1 ≤ lat (p, x) ∧ lat (p, x) ≤ 1)
    (hpole : ∀ p x, (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 → (lat (p, x)) ^ 2 = 1) :
    Continuous (fun q : P × StdSphere (d + 2) ↦
      meridianPush (fun z ↦ lat (q.1, z)) (hlat q.1) (hpole q.1) q.2) := by
  refine Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin (d + 3) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
  by_cases hi : i = Fin.last (d + 2)
  · subst hi
    simpa [meridianPush] using hcont
  · rw [continuous_iff_continuousAt]
    rintro ⟨p, x⟩
    by_cases hlt : (x.1.ofLp (Fin.last (d + 2))) ^ 2 < 1
    · have hs_cont : Continuous (fun q : P × StdSphere (d + 2) ↦
          q.2.1.ofLp (Fin.last (d + 2))) :=
        (continuous_sphere_coord (Fin.last (d + 2))).comp continuous_snd
      have hopen : IsOpen {q : P × StdSphere (d + 2) | (q.2.1.ofLp (Fin.last (d + 2))) ^ 2 < 1} :=
        isOpen_lt (hs_cont.pow 2) continuous_const
      have hxi_cont : Continuous (fun q : P × StdSphere (d + 2) ↦ q.2.1.ofLp i) :=
        (continuous_sphere_coord i).comp continuous_snd
      have hcon : ContinuousOn (fun q : P × StdSphere (d + 2) ↦
          (Real.sqrt (1 - (lat q) ^ 2) /
            Real.sqrt (1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2)) * q.2.1.ofLp i)
          {q | (q.2.1.ofLp (Fin.last (d + 2))) ^ 2 < 1} :=
        (((Real.continuous_sqrt.comp (continuous_const.sub (hcont.pow 2))).continuousOn.div
          (Real.continuous_sqrt.comp (continuous_const.sub (hs_cont.pow 2))).continuousOn
          fun q hq ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hq)).ne').mul hxi_cont.continuousOn)
      have heq : (fun q : P × StdSphere (d + 2) ↦
          (meridianPush (fun z ↦ lat (q.1, z)) (hlat q.1) (hpole q.1) q.2).1.ofLp i) =ᶠ[𝓝 (p, x)]
          fun q ↦ (Real.sqrt (1 - (lat q) ^ 2) /
            Real.sqrt (1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2)) * q.2.1.ofLp i := by
        filter_upwards [hopen.mem_nhds hlt] with q hq
        simp only [meridianPush_apply, hi, ↓reduceIte, hq]
      exact (hcon.continuousAt (hopen.mem_nhds hlt)).congr heq.symm
    · have hs1 : (x.1.ofLp (Fin.last (d + 2))) ^ 2 = 1 := by
        have hle : (x.1.ofLp (Fin.last (d + 2))) ^ 2 ≤ 1 := by
          have hsum := sphere_sum_sq x
          have hterm := Finset.single_le_sum (f := fun j : Fin (d + 3) ↦ (x.1.ofLp j) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.last (d + 2)))
          linarith
        exact le_antisymm hle (not_lt.mp hlt)
      have hy1 : (lat (p, x)) ^ 2 = 1 := hpole p x hs1
      have hval0 : (meridianPush (fun z ↦ lat (p, z)) (hlat p) (hpole p) x).1.ofLp i = 0 := by
        simp [meridianPush_apply, hi, hlt]
      rw [ContinuousAt]
      change Filter.Tendsto
        (fun q : P × StdSphere (d + 2) ↦
          (meridianPush (fun z ↦ lat (q.1, z)) (hlat q.1) (hpole q.1) q.2).1.ofLp i)
        (𝓝 (p, x))
        (𝓝 ((meridianPush (fun z ↦ lat (p, z)) (hlat p) (hpole p) x).1.ofLp i))
      rw [hval0, tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ q : P × StdSphere (d + 2),
          ‖(meridianPush (fun z ↦ lat (q.1, z)) (hlat q.1) (hpole q.1) q.2).1.ofLp i‖ ≤
            Real.sqrt (1 - (lat q) ^ 2) := fun q ↦ by
        simp only [meridianPush_apply, hi, ↓reduceIte, Real.norm_eq_abs]
        by_cases hq : (q.2.1.ofLp (Fin.last (d + 2))) ^ 2 < 1
        · simp only [hq, ↓reduceIte]
          have hpos : 0 < 1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2 := sub_pos.mpr hq
          have hxi2 : (q.2.1.ofLp i) ^ 2 ≤ 1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2 := by
            have hsplit := Fin.sum_univ_castSucc (fun j : Fin (d + 3) ↦ (q.2.1.ofLp j) ^ 2)
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            have hle := Finset.single_le_sum
              (f := fun k : Fin (d + 2) ↦ (q.2.1.ofLp k.castSucc) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
            linarith [sphere_sum_sq q.2]
          have hsq : |q.2.1.ofLp i| ≤ Real.sqrt (1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt hxi2
          rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          calc Real.sqrt (1 - (lat q) ^ 2) /
                Real.sqrt (1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2) * |q.2.1.ofLp i|
              ≤ Real.sqrt (1 - (lat q) ^ 2) /
                Real.sqrt (1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2) *
                Real.sqrt (1 - (q.2.1.ofLp (Fin.last (d + 2))) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            _ = Real.sqrt (1 - (lat q) ^ 2) :=
              div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
        · simp [hq, Real.sqrt_nonneg]
      have htend : Filter.Tendsto (fun q : P × StdSphere (d + 2) ↦ Real.sqrt (1 - (lat q) ^ 2))
          (𝓝 (p, x)) (𝓝 0) := by
        have hc : Continuous (fun q : P × StdSphere (d + 2) ↦ Real.sqrt (1 - (lat q) ^ 2)) :=
          Real.continuous_sqrt.comp ((continuous_const (y := (1 : ℝ))).sub (hcont.pow 2))
        have ht := hc.continuousAt (x := (p, x)).tendsto
        rw [hy1, sub_self, Real.sqrt_zero] at ht
        exact ht
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

private def lowerPushMap (d : ℕ) (p : LowerParam) : C(StdSphere (d + 2), StdSphere (d + 2)) where
  toFun := meridianPush (fun z ↦ lowerLat p.1.1 p.1.2 (z.1.ofLp (Fin.last (d + 2))))
    (fun z ↦ lowerLat_mem_Icc p.2.1 p.2.2.1 p.2.2.2
      (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
    (fun z hz ↦ lowerLat_pole p.2.1 p.2.2.1 p.2.2.2 hz)
  continuous_toFun := by
    have hlat_cont : Continuous (fun q : Unit × StdSphere (d + 2) ↦
        lowerLat p.1.1 p.1.2 (q.2.1.ofLp (Fin.last (d + 2)))) :=
      continuous_lowerLat_joint.comp
        (continuous_const.prodMk
          ((continuous_sphere_coord (Fin.last (d + 2))).comp continuous_snd))
    have hj := continuous_meridianPush_joint (P := Unit) _ hlat_cont
      (fun _ z ↦ lowerLat_mem_Icc p.2.1 p.2.2.1 p.2.2.2
        (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
      (fun _ z hz ↦ lowerLat_pole p.2.1 p.2.2.1 p.2.2.2 hz)
    exact hj.comp ((continuous_const (y := ())).prodMk continuous_id)

private def upperPushMap (d : ℕ) (c : UpperParam) : C(StdSphere (d + 2), StdSphere (d + 2)) where
  toFun := meridianPush (fun z ↦ upperLat c.1 (z.1.ofLp (Fin.last (d + 2))))
    (fun z ↦ upperLat_mem_Icc c.2.1 c.2.2 (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
    (fun z hz ↦ upperLat_pole c.2.1 c.2.2 hz)
  continuous_toFun := by
    have hlat_cont : Continuous (fun q : Unit × StdSphere (d + 2) ↦
        upperLat c.1 (q.2.1.ofLp (Fin.last (d + 2)))) :=
      continuous_upperLat_joint.comp
        (continuous_const.prodMk
          ((continuous_sphere_coord (Fin.last (d + 2))).comp continuous_snd))
    have hj := continuous_meridianPush_joint (P := Unit) _ hlat_cont
      (fun _ z ↦ upperLat_mem_Icc c.2.1 c.2.2 (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
      (fun _ z hz ↦ upperLat_pole c.2.1 c.2.2 hz)
    exact hj.comp ((continuous_const (y := ())).prodMk continuous_id)

private lemma lowerPushMap_last {d : ℕ} (p : LowerParam) (x : StdSphere (d + 2)) :
    (lowerPushMap d p x).1.ofLp (Fin.last (d + 2)) =
      lowerLat p.1.1 p.1.2 (x.1.ofLp (Fin.last (d + 2))) := by
  simp [lowerPushMap, meridianPush_apply]

private lemma lowerPushMap_eq_north {d : ℕ} (p : LowerParam) {x : StdSphere (d + 2)}
    (hx : lowerLat p.1.1 p.1.2 (x.1.ofLp (Fin.last (d + 2))) = 1) :
    lowerPushMap d p x = sphereNorthPole (d + 2) :=
  meridianPush_eq_north_of_eq_one
    (fun z ↦ lowerLat p.1.1 p.1.2 (z.1.ofLp (Fin.last (d + 2))))
    (fun z ↦ lowerLat_mem_Icc p.2.1 p.2.2.1 p.2.2.2
      (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
    (fun _ hz ↦ lowerLat_pole p.2.1 p.2.2.1 p.2.2.2 hz) hx

private lemma lowerPushMap_eq_self {d : ℕ} (p : LowerParam) {x : StdSphere (d + 2)}
    (hx : lowerLat p.1.1 p.1.2 (x.1.ofLp (Fin.last (d + 2))) = x.1.ofLp (Fin.last (d + 2))) :
    lowerPushMap d p x = x :=
  meridianPush_eq_self_of_eq
    (fun z ↦ lowerLat p.1.1 p.1.2 (z.1.ofLp (Fin.last (d + 2))))
    (fun z ↦ lowerLat_mem_Icc p.2.1 p.2.2.1 p.2.2.2
      (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
    (fun _ hz ↦ lowerLat_pole p.2.1 p.2.2.1 p.2.2.2 hz) hx

private lemma upperPushMap_eq_south {d : ℕ} (c : UpperParam) {x : StdSphere (d + 2)}
    (hx : upperLat c.1 (x.1.ofLp (Fin.last (d + 2))) = -1) :
    upperPushMap d c x = sphereSouthPole (d + 2) :=
  meridianPush_eq_south_of_eq_neg_one
    (fun z ↦ upperLat c.1 (z.1.ofLp (Fin.last (d + 2))))
    (fun z ↦ upperLat_mem_Icc c.2.1 c.2.2 (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
    (fun _ hz ↦ upperLat_pole c.2.1 c.2.2 hz) hx

private lemma upperPushMap_eq_self {d : ℕ} (c : UpperParam) {x : StdSphere (d + 2)}
    (hx : upperLat c.1 (x.1.ofLp (Fin.last (d + 2))) = x.1.ofLp (Fin.last (d + 2))) :
    upperPushMap d c x = x :=
  meridianPush_eq_self_of_eq
    (fun z ↦ upperLat c.1 (z.1.ofLp (Fin.last (d + 2))))
    (fun z ↦ upperLat_mem_Icc c.2.1 c.2.2 (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
    (fun _ hz ↦ upperLat_pole c.2.1 c.2.2 hz) hx

/-! ### 2. Three-Region Latitude Pinch and Small-Chains Additivity -/

private abbrev LatTriple : Type :=
  {t : ℝ × ℝ × ℝ // -1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 1}

private def LatTriple.lower (t : LatTriple) : LowerParam :=
  ⟨(t.1.1, t.1.2.1), t.2.1, t.2.2.1, t.2.2.2.1.le.trans t.2.2.2.2.le⟩

private def LatTriple.upper (t : LatTriple) : UpperParam :=
  ⟨t.1.2.2, t.2.1.trans (t.2.2.1.le.trans t.2.2.2.1.le), t.2.2.2.2⟩

private def latPinch {d : ℕ} (t : LatTriple)
    (g α : C(StdSphere (d + 2), StdSphere (d + 2)))
    (hpt : α (sphereSouthPole (d + 2)) = g (sphereNorthPole (d + 2))) :
    C(StdSphere (d + 2), StdSphere (d + 2)) where
  toFun x :=
    if x.1.ofLp (Fin.last (d + 2)) ≤ t.1.2.1 then g (lowerPushMap d t.lower x)
    else if x.1.ofLp (Fin.last (d + 2)) ≤ t.1.2.2 then g (sphereNorthPole (d + 2))
    else α (upperPushMap d t.upper x)
  continuous_toFun := by
    have hs_cont := continuous_sphere_coord (d := d) (Fin.last (d + 2))
    refine Continuous.if_le (g.continuous.comp (lowerPushMap d t.lower).continuous) ?_
      hs_cont continuous_const ?_
    · refine Continuous.if_le continuous_const
        (α.continuous.comp (upperPushMap d t.upper).continuous) hs_cont continuous_const ?_
      intro x hx
      have hup : upperLat t.1.2.2 (x.1.ofLp (Fin.last (d + 2))) = -1 := by
        rw [upperLat, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
      change g (sphereNorthPole (d + 2)) = α (upperPushMap d t.upper x)
      rw [upperPushMap_eq_south t.upper hup, hpt]
    · intro x hx
      have hbc : x.1.ofLp (Fin.last (d + 2)) ≤ t.1.2.2 := hx.le.trans t.2.2.2.1.le
      have hlow : lowerLat t.1.1 t.1.2.1 (x.1.ofLp (Fin.last (d + 2))) = 1 := by
        rw [lowerLat, hx]
        have hnot : ¬ t.1.2.1 ≤ t.1.1 := not_le.mpr t.2.2.1
        have hpos : t.1.2.1 - t.1.1 ≠ 0 := (sub_pos.mpr t.2.2.1).ne'
        simp [hnot, div_mul_cancel₀ _ hpos]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hbc h]
      change g (lowerPushMap d t.lower x) = g (sphereNorthPole (d + 2))
      rw [lowerPushMap_eq_north t.lower hlow]

private lemma latPinch_homotopic {d : ℕ} (t₁ t₂ : LatTriple)
    (g α : C(StdSphere (d + 2), StdSphere (d + 2)))
    (hpt : α (sphereSouthPole (d + 2)) = g (sphereNorthPole (d + 2))) :
    (latPinch t₁ g α hpt).Homotopic (latPinch t₂ g α hpt) := by
  let path : unitInterval → LatTriple := fun u ↦
    ⟨((1 - (u : ℝ)) * t₁.1.1 + (u : ℝ) * t₂.1.1,
      (1 - (u : ℝ)) * t₁.1.2.1 + (u : ℝ) * t₂.1.2.1,
      (1 - (u : ℝ)) * t₁.1.2.2 + (u : ℝ) * t₂.1.2.2),
      by
        have hu0 : 0 ≤ (u : ℝ) := u.2.1
        have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
        refine ⟨by nlinarith [t₁.2.1, t₂.2.1], ?_, ?_, ?_⟩
        · by_cases hu : (u : ℝ) = 0
          · simp [hu, t₁.2.2.1]
          · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne hu0 (Ne.symm hu)
            nlinarith [t₁.2.2.1, t₂.2.2.1]
        · by_cases hu : (u : ℝ) = 0
          · simp [hu, t₁.2.2.2.1]
          · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne hu0 (Ne.symm hu)
            nlinarith [t₁.2.2.2.1, t₂.2.2.2.1]
        · by_cases hu : (u : ℝ) = 0
          · simp [hu, t₁.2.2.2.2]
          · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne hu0 (Ne.symm hu)
            nlinarith [t₁.2.2.2.2, t₂.2.2.2.2]⟩
  have hpath_cont : Continuous path := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
  have hs_cont : Continuous (fun q : unitInterval × StdSphere (d + 2) ↦
      q.2.1.ofLp (Fin.last (d + 2))) :=
    (continuous_sphere_coord (Fin.last (d + 2))).comp continuous_snd
  have hlow_param : Continuous (fun q : unitInterval × StdSphere (d + 2) ↦ (path q.1).lower) :=
    Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp (hpath_cont.comp continuous_fst))).prodMk
        (continuous_fst.comp (continuous_snd.comp
          (continuous_subtype_val.comp (hpath_cont.comp continuous_fst))))) _
  have hup_param : Continuous (fun q : unitInterval × StdSphere (d + 2) ↦ (path q.1).upper) :=
    Continuous.subtype_mk
      (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp (hpath_cont.comp continuous_fst)))) _
  have hlow_cont : Continuous (fun q : unitInterval × StdSphere (d + 2) ↦
      lowerPushMap d (path q.1).lower q.2) :=
    continuous_meridianPush_joint
      (lat := fun q ↦ lowerLat (path q.1).1.1 (path q.1).1.2.1 (q.2.1.ofLp (Fin.last (d + 2))))
      (continuous_lowerLat_joint.comp (hlow_param.prodMk hs_cont))
      (fun u z ↦ lowerLat_mem_Icc (path u).lower.2.1 (path u).lower.2.2.1 (path u).lower.2.2.2
        (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
      (fun u z hz ↦ lowerLat_pole (path u).lower.2.1 (path u).lower.2.2.1 (path u).lower.2.2.2 hz)
  have hup_cont : Continuous (fun q : unitInterval × StdSphere (d + 2) ↦
      upperPushMap d (path q.1).upper q.2) :=
    continuous_meridianPush_joint
      (lat := fun q ↦ upperLat (path q.1).1.2.2 (q.2.1.ofLp (Fin.last (d + 2))))
      (continuous_upperLat_joint.comp (hup_param.prodMk hs_cont))
      (fun u z ↦ upperLat_mem_Icc (path u).upper.2.1 (path u).upper.2.2
        (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
      (fun u z hz ↦ upperLat_pole (path u).upper.2.1 (path u).upper.2.2 hz)
  have hb_cont : Continuous (fun q : unitInterval × StdSphere (d + 2) ↦ (path q.1).1.2.1) :=
    continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp (hpath_cont.comp continuous_fst)))
  have hc_cont : Continuous (fun q : unitInterval × StdSphere (d + 2) ↦ (path q.1).1.2.2) :=
    continuous_snd.comp (continuous_snd.comp
      (continuous_subtype_val.comp (hpath_cont.comp continuous_fst)))
  refine ⟨{
    toFun := fun q ↦ latPinch (path q.1) g α hpt q.2
    continuous_toFun := by
      refine Continuous.if_le (g.continuous.comp hlow_cont) ?_ hs_cont hb_cont ?_
      · refine Continuous.if_le continuous_const (α.continuous.comp hup_cont) hs_cont hc_cont ?_
        rintro ⟨u, x⟩ hEq
        dsimp only at hEq
        have hup : upperLat (path u).1.2.2 (x.1.ofLp (Fin.last (d + 2))) = -1 := by
          rw [upperLat, ite_eq_left_iff]; intro h; exact absurd hEq.le h
        change g (sphereNorthPole (d + 2)) = α (upperPushMap d (path u).upper x)
        rw [upperPushMap_eq_south (path u).upper hup, hpt]
      · rintro ⟨u, x⟩ hEq
        dsimp only at hEq
        have hbc : x.1.ofLp (Fin.last (d + 2)) ≤ (path u).1.2.2 :=
          hEq.le.trans (path u).2.2.2.1.le
        have hlow : lowerLat (path u).1.1 (path u).1.2.1 (x.1.ofLp (Fin.last (d + 2))) = 1 := by
          rw [lowerLat, hEq]
          have hnot : ¬ (path u).1.2.1 ≤ (path u).1.1 := not_le.mpr (path u).2.2.1
          have hpos : (path u).1.2.1 - (path u).1.1 ≠ 0 := (sub_pos.mpr (path u).2.2.1).ne'
          simp [hnot, div_mul_cancel₀ _ hpos]
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hbc h]
        change g (lowerPushMap d (path u).lower x) = g (sphereNorthPole (d + 2))
        rw [lowerPushMap_eq_north (path u).lower hlow]
    map_zero_left := fun x ↦ by
      have hp0 : path 0 = t₁ := by apply Subtype.ext; ext <;> simp [path]
      simp [hp0]
    map_one_left := fun x ↦ by
      have hp1 : path 1 = t₂ := by apply Subtype.ext; ext <;> simp [path]
      simp [hp1] }⟩

private lemma smallSingular_chain_add {d : ℕ}
    (U : Bool → Set (StdSphere (d + 2))) (y₀ : StdSphere (d + 2))
    (F Fm Fp : C(StdSphere (d + 2), StdSphere (d + 2)))
    (hfalse : ∀ x ∈ U false, F x = Fm x ∧ Fp x = y₀)
    (htrue : ∀ x ∈ U true, F x = Fp x ∧ Fm x = y₀) :
    SSet.chainComplexMap
        (((TopCat.of (StdSphere (d + 2))).smallSingularSubcomplex U).ι ≫
          TopCat.toSSet.map (TopCat.ofHom F)) (ModuleCat.of ℤ ℤ) -
      SSet.chainComplexMap
        (((TopCat.of (StdSphere (d + 2))).smallSingularSubcomplex U).ι ≫
          TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀)))
        (ModuleCat.of ℤ ℤ) =
    (SSet.chainComplexMap
        (((TopCat.of (StdSphere (d + 2))).smallSingularSubcomplex U).ι ≫
          TopCat.toSSet.map (TopCat.ofHom Fm)) (ModuleCat.of ℤ ℤ) -
      SSet.chainComplexMap
        (((TopCat.of (StdSphere (d + 2))).smallSingularSubcomplex U).ι ≫
          TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀)))
        (ModuleCat.of ℤ ℤ)) +
    (SSet.chainComplexMap
        (((TopCat.of (StdSphere (d + 2))).smallSingularSubcomplex U).ι ≫
          TopCat.toSSet.map (TopCat.ofHom Fp)) (ModuleCat.of ℤ ℤ) -
      SSet.chainComplexMap
        (((TopCat.of (StdSphere (d + 2))).smallSingularSubcomplex U).ι ≫
          TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀)))
        (ModuleCat.of ℤ ℤ)) := by
  let X : TopCat.{0} := TopCat.of (StdSphere (d + 2))
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let C0 : C(StdSphere (d + 2), StdSphere (d + 2)) := ContinuousMap.const _ y₀
  let ι := (X.smallSingularSubcomplex U).ι
  change SSet.chainComplexMap (ι ≫ TopCat.toSSet.map (TopCat.ofHom F)) R -
      SSet.chainComplexMap (ι ≫ TopCat.toSSet.map (TopCat.ofHom C0)) R =
    (SSet.chainComplexMap (ι ≫ TopCat.toSSet.map (TopCat.ofHom Fm)) R -
      SSet.chainComplexMap (ι ≫ TopCat.toSSet.map (TopCat.ofHom C0)) R) +
    (SSet.chainComplexMap (ι ≫ TopCat.toSSet.map (TopCat.ofHom Fp)) R -
      SSet.chainComplexMap (ι ≫ TopCat.toSSet.map (TopCat.ofHom C0)) R)
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  refine SSet.chainComplex_hom_ext (X := (X.smallSingularSubcomplex U : SSet.{0})) (R := R)
    fun σ ↦ ?_
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.add_f_apply,
    Preadditive.comp_sub, Preadditive.comp_add, SSet.ι_chainComplexMap_f]
  obtain ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff X U σ.1).1 σ.2
  have hEqOn : ∀ (f₁ f₂ : C(StdSphere (d + 2), StdSphere (d + 2))),
      (∀ x ∈ U b, f₁ x = f₂ x) →
      (ι ≫ TopCat.toSSet.map (TopCat.ofHom f₁)).app (Opposite.op (SimplexCategory.mk n)) σ =
      (ι ≫ TopCat.toSSet.map (TopCat.ofHom f₂)).app (Opposite.op (SimplexCategory.mk n)) σ := by
    intro f₁ f₂ hfg
    apply (X.toSSetObjEquiv _).injective
    apply ContinuousMap.ext; intro z
    exact hfg _ (hb ⟨z, rfl⟩)
  cases b with
  | false =>
    rw [hEqOn F Fm fun x hx ↦ (hfalse x hx).1, hEqOn Fp C0 fun x hx ↦ (hfalse x hx).2,
      sub_self, add_zero]
  | true =>
    rw [hEqOn F Fp fun x hx ↦ (htrue x hx).1, hEqOn Fm C0 fun x hx ↦ (htrue x hx).2,
      sub_self, zero_add]

private lemma homologyMap_add_of_openCover {d : ℕ}
    (U : Bool → Set (StdSphere (d + 2))) (hU : ∀ b, IsOpen (U b))
    (hcov : ⋃ b, U b = univ) (y₀ : StdSphere (d + 2))
    (F Fm Fp : C(StdSphere (d + 2), StdSphere (d + 2)))
    (hfalse : ∀ x ∈ U false, F x = Fm x ∧ Fp x = y₀)
    (htrue : ∀ x ∈ U true, F x = Fp x ∧ Fm x = y₀) :
    HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom F)) (ModuleCat.of ℤ ℤ)) (d + 2) -
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀)))
          (ModuleCat.of ℤ ℤ)) (d + 2) =
    (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom Fm)) (ModuleCat.of ℤ ℤ)) (d + 2) -
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀)))
          (ModuleCat.of ℤ ℤ)) (d + 2)) +
    (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom Fp)) (ModuleCat.of ℤ ℤ)) (d + 2) -
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (StdSphere (d + 2)) y₀)))
          (ModuleCat.of ℤ ℤ)) (d + 2)) := by
  let X : TopCat.{0} := TopCat.of (StdSphere (d + 2))
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let C0 : C(StdSphere (d + 2), StdSphere (d + 2)) := ContinuousMap.const _ y₀
  let ι := (X.smallSingularSubcomplex U).ι
  let e := smallSingularHomologyIso (X := X) R U hU hcov (d + 2)
  have hchain := smallSingular_chain_add U y₀ F Fm Fp hfalse htrue
  have hch_comp : ∀ f : C(StdSphere (d + 2), StdSphere (d + 2)),
      SSet.chainComplexMap (ι ≫ TopCat.toSSet.map (TopCat.ofHom f)) R =
        SSet.chainComplexMap ι R ≫
          SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) R := fun f ↦
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map_comp
      ι (TopCat.toSSet.map (TopCat.ofHom f))
  apply (Iso.cancel_iso_hom_left e _ _).mp
  rw [smallSingularHomologyIso_hom]
  rw [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sub]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  rw [← hch_comp F, ← hch_comp Fm, ← hch_comp Fp, ← hch_comp C0]
  rw [← HomologicalComplex.homologyMap_sub, ← HomologicalComplex.homologyMap_sub,
    ← HomologicalComplex.homologyMap_sub, ← HomologicalComplex.homologyMap_add]
  exact congrArg (fun φ ↦ HomologicalComplex.homologyMap φ (d + 2)) hchain

/-- **Small-chains degree additivity**: if `U : Bool → Set (StdSphere (d + 2))` is an open cover
and `F, Fm, Fp` agree with a basepoint constant `y₀` on the complementary open sets, then
`sphereSelfDeg d F = sphereSelfDeg d Fm + sphereSelfDeg d Fp`. -/
private lemma sphereSelfDeg_add_of_openCover {d : ℕ}
    (U : Bool → Set (StdSphere (d + 2))) (hU : ∀ b, IsOpen (U b))
    (hcov : ⋃ b, U b = univ) (y₀ : StdSphere (d + 2))
    (F Fm Fp : C(StdSphere (d + 2), StdSphere (d + 2)))
    (hfalse : ∀ x ∈ U false, F x = Fm x ∧ Fp x = y₀)
    (htrue : ∀ x ∈ U true, F x = Fp x ∧ Fm x = y₀) :
    sphereSelfDeg d F = sphereSelfDeg d Fm + sphereSelfDeg d Fp := by
  let X : TopCat.{0} := TopCat.of (StdSphere (d + 2))
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let C0 : C(StdSphere (d + 2), StdSphere (d + 2)) := ContinuousMap.const _ y₀
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 2)).obj R
  have hsing_eq : H.map (TopCat.ofHom F) - H.map (TopCat.ofHom C0) =
      (H.map (TopCat.ofHom Fm) - H.map (TopCat.ofHom C0)) +
      (H.map (TopCat.ofHom Fp) - H.map (TopCat.ofHom C0)) :=
    homologyMap_add_of_openCover U hU hcov y₀ F Fm Fp hfalse htrue
  have hred_eq :
      (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom F) -
        (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom C0) =
      ((reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom Fm) -
        (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom C0)) +
      ((reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom Fp) -
        (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom C0)) := by
    let eIso := (reducedSingularHomologySuccIso R (d + 1)).app X
    have hnat : ∀ f : C(StdSphere (d + 2), StdSphere (d + 2)),
        (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom f) ≫ eIso.hom =
        eIso.hom ≫ H.map (TopCat.ofHom f) := fun f ↦
      (reducedSingularHomologySuccIso R (d + 1)).hom.naturality (TopCat.ofHom f)
    have hmul :
        ((reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom F) -
          (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom C0)) ≫ eIso.hom =
        (((reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom Fm) -
          (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom C0)) +
        ((reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom Fp) -
          (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom C0))) ≫ eIso.hom := by
      simp only [Preadditive.sub_comp, Preadditive.add_comp, hnat]
      rw [← Preadditive.comp_sub, ← Preadditive.comp_sub, ← Preadditive.comp_sub,
        ← Preadditive.comp_add, hsing_eq]
    exact (Iso.cancel_iso_hom_right _ _ eIso).mp hmul
  have hC0 : (reducedSingularHomologyFunctor R (d + 2)).map (TopCat.ofHom C0) = 0 := by
    rw [sphereSelfDeg_spec d C0, sphereSelfDeg_const d y₀, zero_zsmul]
  rw [hC0, sub_zero, sub_zero, sub_zero] at hred_eq
  rw [sphereSelfDeg_spec d F, sphereSelfDeg_spec d Fm, sphereSelfDeg_spec d Fp, ← add_zsmul]
    at hred_eq
  have h1 := congrArg (fun φ ↦ ((stdSphereHomologyIso d).inv ≫ φ ≫
    (stdSphereHomologyIso d).hom).hom (1 : ℤ)) hred_eq
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Iso.inv_hom_id] at h1
  simpa using h1

private lemma sphereSelfDeg_latPinch {d : ℕ} (t : LatTriple)
    (g α : C(StdSphere (d + 2), StdSphere (d + 2)))
    (hpt : α (sphereSouthPole (d + 2)) = g (sphereNorthPole (d + 2))) :
    sphereSelfDeg d (latPinch t g α hpt) = sphereSelfDeg d g + sphereSelfDeg d α := by
  let t₀ : LatTriple := ⟨(-1, -1/4, 1/4), by norm_num⟩
  rw [sphereSelfDeg_eq_of_homotopic d (latPinch_homotopic t t₀ g α hpt)]
  let U : Bool → Set (StdSphere (d + 2)) := fun b ↦
    if b then {x | (-1/4 : ℝ) < x.1.ofLp (Fin.last (d + 2))}
    else {x | x.1.ofLp (Fin.last (d + 2)) < (1/4 : ℝ)}
  have hs_cont := continuous_sphere_coord (d := d) (Fin.last (d + 2))
  have hU : ∀ b, IsOpen (U b) := fun b ↦ by
    cases b <;> simp only [U, ↓reduceIte, Bool.false_eq_true]
    · exact isOpen_lt hs_cont continuous_const
    · exact isOpen_lt continuous_const hs_cont
  have hcov : ⋃ b, U b = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : x.1.ofLp (Fin.last (d + 2)) < (1/4 : ℝ)
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      change (-1/4 : ℝ) < x.1.ofLp (Fin.last (d + 2))
      linarith [not_lt.mp h]
  let Fm : C(StdSphere (d + 2), StdSphere (d + 2)) := g.comp (lowerPushMap d t₀.lower)
  let Fp : C(StdSphere (d + 2), StdSphere (d + 2)) := α.comp (upperPushMap d t₀.upper)
  have hadd := sphereSelfDeg_add_of_openCover U hU hcov (g (sphereNorthPole (d + 2)))
    (latPinch t₀ g α hpt) Fm Fp
    (fun x hx ↦ by
      have hlt : x.1.ofLp (Fin.last (d + 2)) < (1/4 : ℝ) := hx
      constructor
      · simp only [latPinch, ContinuousMap.coe_mk, Fm, ContinuousMap.comp_apply]
        by_cases h1 : x.1.ofLp (Fin.last (d + 2)) ≤ t₀.1.2.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd (show x.1.ofLp (Fin.last (d + 2)) ≤ t₀.1.2.2
              from hlt.le) h]
          have hlow : lowerLat (-1) (-1/4) (x.1.ofLp (Fin.last (d + 2))) = 1 := by
            have hgt : (-1/4 : ℝ) < x.1.ofLp (Fin.last (d + 2)) := not_le.mp h1
            have hnot1 : ¬ x.1.ofLp (Fin.last (d + 2)) ≤ -1 := by linarith
            rw [lowerLat, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1]
          rw [lowerPushMap_eq_north t₀.lower hlow]
      · simp only [Fp, ContinuousMap.comp_apply]
        have hup : upperLat (1/4) (x.1.ofLp (Fin.last (d + 2))) = -1 := by
          rw [upperLat, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
        rw [upperPushMap_eq_south t₀.upper hup, hpt])
    (fun x hx ↦ by
      have hgt : (-1/4 : ℝ) < x.1.ofLp (Fin.last (d + 2)) := hx
      have hnot1 : ¬ x.1.ofLp (Fin.last (d + 2)) ≤ t₀.1.2.1 := not_le.mpr hgt
      constructor
      · simp only [latPinch, ContinuousMap.coe_mk, Fp, ContinuousMap.comp_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1]
        by_cases h2 : x.1.ofLp (Fin.last (d + 2)) ≤ t₀.1.2.2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          have hup : upperLat (1/4) (x.1.ofLp (Fin.last (d + 2))) = -1 := by
            rw [upperLat, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          rw [upperPushMap_eq_south t₀.upper hup, hpt]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      · simp only [Fm, ContinuousMap.comp_apply]
        have hlow : lowerLat (-1) (-1/4) (x.1.ofLp (Fin.last (d + 2))) = 1 := by
          have hnot0 : ¬ x.1.ofLp (Fin.last (d + 2)) ≤ -1 := by linarith
          rw [lowerLat, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot1]
        rw [lowerPushMap_eq_north t₀.lower hlow])
  have hFm : Fm.Homotopic g := by
    let bpath : unitInterval → LowerParam := fun u ↦
      ⟨(-1, (1 - (u : ℝ)) * (-1/4) + (u : ℝ) * 1),
        le_rfl, by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩
    have hb_cont : Continuous bpath := Continuous.subtype_mk
      (continuous_const.prodMk (((continuous_const.sub continuous_subtype_val).mul
        continuous_const).add (continuous_subtype_val.mul continuous_const))) _
    refine ⟨{
      toFun := fun q ↦ g (lowerPushMap d (bpath q.1) q.2)
      continuous_toFun := g.continuous.comp (continuous_meridianPush_joint
        (lat := fun q ↦ lowerLat (bpath q.1).1.1 (bpath q.1).1.2 (q.2.1.ofLp (Fin.last (d + 2))))
        (continuous_lowerLat_joint.comp
          ((hb_cont.comp continuous_fst).prodMk (hs_cont.comp continuous_snd)))
        (fun u z ↦ lowerLat_mem_Icc (bpath u).2.1 (bpath u).2.2.1 (bpath u).2.2.2
          (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
        (fun u z hz ↦ lowerLat_pole (bpath u).2.1 (bpath u).2.2.1 (bpath u).2.2.2 hz))
      map_zero_left := fun x ↦ by
        have hb0 : bpath 0 = t₀.lower := by
          apply Subtype.ext; ext <;> simp [bpath, t₀, LatTriple.lower]
        simp [Fm, hb0]
      map_one_left := fun x ↦ by
        have hid : lowerLat (bpath 1).1.1 (bpath 1).1.2 (x.1.ofLp (Fin.last (d + 2))) =
            x.1.ofLp (Fin.last (d + 2)) := by
          have hb1 : (bpath 1).1 = (-1, 1) := by ext <;> simp [bpath]
          rw [hb1]
          simp only [lowerLat]
          by_cases h1 : x.1.ofLp (Fin.last (d + 2)) ≤ -1
          · simp [h1]
          · simp only [h1, ↓reduceIte, (sphere_last_mem_Icc x).2]
            ring
        exact congrArg g (lowerPushMap_eq_self (bpath 1) hid) }⟩
  have hFp : Fp.Homotopic α := by
    let cpath : unitInterval → UpperParam := fun u ↦
      ⟨(1 - (u : ℝ)) * (1/4) + (u : ℝ) * (-1),
        by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩
    have hc_cont : Continuous cpath := Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _
    refine ⟨{
      toFun := fun q ↦ α (upperPushMap d (cpath q.1) q.2)
      continuous_toFun := α.continuous.comp (continuous_meridianPush_joint
        (lat := fun q ↦ upperLat (cpath q.1).1 (q.2.1.ofLp (Fin.last (d + 2))))
        (continuous_upperLat_joint.comp
          ((hc_cont.comp continuous_fst).prodMk (hs_cont.comp continuous_snd)))
        (fun u z ↦ upperLat_mem_Icc (cpath u).2.1 (cpath u).2.2
          (sphere_last_mem_Icc z).1 (sphere_last_mem_Icc z).2)
        (fun u z hz ↦ upperLat_pole (cpath u).2.1 (cpath u).2.2 hz))
      map_zero_left := fun x ↦ by
        have hc0 : cpath 0 = t₀.upper := by apply Subtype.ext; simp [cpath, t₀, LatTriple.upper]
        simp [Fp, hc0]
      map_one_left := fun x ↦ by
        have hid : upperLat (cpath 1).1 (x.1.ofLp (Fin.last (d + 2))) =
            x.1.ofLp (Fin.last (d + 2)) := by
          have hc1 : (cpath 1).1 = -1 := by simp [cpath]
          rw [hc1]
          simp only [upperLat]
          by_cases h1 : x.1.ofLp (Fin.last (d + 2)) ≤ -1
          · simp only [h1, ↓reduceIte]
            exact (le_antisymm h1 (sphere_last_mem_Icc x).1).symm
          · simp only [h1, ↓reduceIte]; ring
        exact congrArg α (upperPushMap_eq_self (cpath 1) hid) }⟩
  rw [hadd, sphereSelfDeg_eq_of_homotopic d hFm, sphereSelfDeg_eq_of_homotopic d hFp]

/-! ### 3. Pointed Self-Maps of Prescribed Degree and Intrinsic Face Pinch -/

private def poleFlipIsometry (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 3)) where
  toFun v := (WithLp.equiv 2 (Fin (d + 3) → ℝ)).symm fun i ↦
    if i = 0 ∨ i = Fin.last (d + 2) then -v.ofLp i else v.ofLp i
  invFun v := (WithLp.equiv 2 (Fin (d + 3) → ℝ)).symm fun i ↦
    if i = 0 ∨ i = Fin.last (d + 2) then -v.ofLp i else v.ofLp i
  left_inv v := by ext i; by_cases h : i = 0 ∨ i = Fin.last (d + 2) <;> simp [h]
  right_inv v := by ext i; by_cases h : i = 0 ∨ i = Fin.last (d + 2) <;> simp [h]
  map_add' u v := by ext i; by_cases h : i = 0 ∨ i = Fin.last (d + 2) <;> simp [h]; ring
  map_smul' c v := by ext i; by_cases h : i = 0 ∨ i = Fin.last (d + 2) <;> simp [h]
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, WithLp.equiv_symm_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = 0 ∨ i = Fin.last (d + 2) <;> simp [h]

private lemma det_poleFlipIsometry (d : ℕ) :
    LinearMap.det (poleFlipIsometry d).toLinearMap = 1 := by
  let b := EuclideanSpace.basisFun (Fin (d + 3)) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (poleFlipIsometry d).toLinearMap =
      Matrix.diagonal (fun i : Fin (d + 3) ↦
        if i = 0 ∨ i = Fin.last (d + 2) then (-1 : ℝ) else 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h : i = 0 ∨ i = Fin.last (d + 2) <;>
        simp [LinearMap.toMatrix_apply, b, poleFlipIsometry, EuclideanSpace.basisFun_apply, h]
    · by_cases h : i = 0 ∨ i = Fin.last (d + 2) <;>
        simp [LinearMap.toMatrix_apply, b, poleFlipIsometry, EuclideanSpace.basisFun_apply, h, hij]
  rw [hmat, Matrix.det_diagonal]
  have hne : (0 : Fin (d + 3)) ≠ Fin.last (d + 2) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hprod : ∏ i : Fin (d + 3),
      (if i = 0 ∨ i = Fin.last (d + 2) then (-1 : ℝ) else 1) =
      ∏ _i ∈ ({0, Fin.last (d + 2)} : Finset (Fin (d + 3))), (-1 : ℝ) := by
    rw [← Finset.prod_subset (Finset.subset_univ ({0, Fin.last (d + 2)} : Finset (Fin (d + 3))))]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp [hi]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]
  rw [hprod, Finset.prod_pair hne]
  norm_num

private lemma exists_pointed_sphereSelfDeg (d : ℕ) (y₀ : StdSphere (d + 2)) (k : ℤ) :
    ∃ α : C(StdSphere (d + 2), StdSphere (d + 2)),
      α (sphereSouthPole (d + 2)) = y₀ ∧ sphereSelfDeg d α = k := by
  have hX : ∀ m < d + 2, Subsingleton (HomotopyGroup (Fin m) (StdSphere (d + 2)) y₀) :=
    fun m hm ↦ subsingleton_homotopyGroup_sphere_of_lt (n := d + 2)
      (by simp) (by simpa using hm) y₀
  let ι := GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (d + 2))
  obtain ⟨q, hq⟩ := (HomotopyGroup.bijective_hurewicz hX).2 (k • (ModuleCat.Hom.hom ι (1 : ℤ)))
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  let α₀ : C(StdSphere (d + 2), StdSphere (d + 2)) := GenLoop.toSphere p
  have hα₀_pt : α₀ (sphereNorthPole (d + 2)) = y₀ := GenLoop.toSphere_sphereNorthPole p
  have hα₀_sing :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 2)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom α₀) = k • 𝟙 _ := by
    have hh : GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p = k • ι := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      simpa [HomotopyGroup.hurewicz_mk] using hq
    rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp _ p] at hh
    have hcomp : ι ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 2)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom α₀) = ι ≫ (k • 𝟙 _) := by
      simpa [ι, Preadditive.comp_zsmul, Category.comp_id] using hh
    exact (cancel_epi ι).mp hcomp
  have hα₀_deg : sphereSelfDeg d α₀ = k := by
    let e := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.app
      (TopCat.of (StdSphere (d + 2)))
    have hnat := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1)).hom.naturality
      (TopCat.ofHom α₀)
    have hred : (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (d + 2)).map
        (TopCat.ofHom α₀) = k • 𝟙 _ := by
      rw [← cancel_mono e, hnat, hα₀_sing, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp]
    exact sphereSelfDeg_eq_of_map_eq d α₀ k hred
  let rot : C(StdSphere (d + 2), StdSphere (d + 2)) :=
    ⟨(poleFlipIsometry d).toLinearIsometry.unitSphereMap,
      (poleFlipIsometry d).toLinearIsometry.continuous_unitSphereMap⟩
  have hrot_pt : rot (sphereSouthPole (d + 2)) = sphereNorthPole (d + 2) := by
    apply Subtype.ext; ext i
    change ((poleFlipIsometry d).toLinearIsometry.unitSphereMap
      (sphereSouthPole (d + 2))).1.ofLp i = (sphereNorthPole (d + 2)).1.ofLp i
    rw [LinearIsometry.coe_unitSphereMap_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    simp only [poleFlipIsometry, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply, sphereSouthPole_apply,
      sphereNorthPole_apply]
    by_cases h1 : i = Fin.last (d + 2)
    · simp [h1]
    · by_cases h0 : i = 0 <;> simp [h0, h1]
  have hrot_deg : sphereSelfDeg d rot = 1 := by
    rw [sphereSelfDeg_unitSphereMap d (poleFlipIsometry d), det_poleFlipIsometry d]
    simp
  refine ⟨α₀.comp rot, by simp [hrot_pt, hα₀_pt], ?_⟩
  rw [sphereSelfDeg_comp, hα₀_deg, hrot_deg, mul_one]

private def faceToZeroPerm (d : ℕ) : Fin (d + 4) → Equiv.Perm (Fin (d + 4)) :=
  Fin.induction (1 : Equiv.Perm (Fin (d + 4))) fun j ih ↦ Equiv.swap j.castSucc j.succ * ih

private lemma faceToZeroPerm_zero_arg (d : ℕ) : faceToZeroPerm d 0 = 1 := rfl

private lemma faceToZeroPerm_succ_arg (d : ℕ) (j : Fin (d + 3)) :
    faceToZeroPerm d j.succ = Equiv.swap j.castSucc j.succ * faceToZeroPerm d j.castSucc :=
  Fin.induction_succ _ _ j

private lemma faceToZeroPerm_zero (d : ℕ) (r : Fin (d + 4)) :
    faceToZeroPerm d r 0 = r := by
  induction r using Fin.induction with
  | zero => simp [faceToZeroPerm_zero_arg]
  | succ j ih =>
    rw [faceToZeroPerm_succ_arg, Equiv.Perm.coe_mul, Function.comp_apply, ih,
      Equiv.swap_apply_left]

private lemma faceToZeroPerm_succ (d : ℕ) (r : Fin (d + 4)) (i : Fin (d + 3)) :
    faceToZeroPerm d r i.succ = r.succAbove i := by
  induction r using Fin.induction with
  | zero => simp [faceToZeroPerm_zero_arg]
  | succ j ih =>
    rw [faceToZeroPerm_succ_arg, Equiv.Perm.coe_mul, Function.comp_apply, ih]
    by_cases hij : i.castSucc < j.castSucc
    · have h1 : j.castSucc.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ hij
      have h2 : j.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (hij.trans (Fin.castSucc_lt_succ (i := j)))
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hij)
        (ne_of_lt (hij.trans (Fin.castSucc_lt_succ (i := j))))]
    · by_cases heq : i = j
      · subst heq
        rw [Fin.succAbove_castSucc_self, Equiv.swap_apply_right, Fin.succAbove_succ_self]
      · have hgt : j < i := lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.mp (not_lt.mp hij))
          (Ne.symm heq)
        have h1 : j.castSucc.succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le)
        have h2 : j.succ.succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne (ne_of_gt ((Fin.castSucc_lt_succ (i := j)).trans
          (Fin.succ_lt_succ_iff.mpr hgt))) (ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt))]

private lemma sign_faceToZeroPerm (d : ℕ) (r : Fin (d + 4)) :
    (Equiv.Perm.sign (faceToZeroPerm d r) : ℤ) = (-1) ^ (r : ℕ) := by
  induction r using Fin.induction with
  | zero => simp [faceToZeroPerm_zero_arg]
  | succ j ih =>
    rw [faceToZeroPerm_succ_arg, map_mul, Units.val_mul,
      Equiv.Perm.sign_swap (ne_of_lt (Fin.castSucc_lt_succ (i := j))), ih]
    simp [Fin.val_succ, pow_succ, mul_comm]

private lemma permStdSimplexBdry_faceToZeroPerm_faceEmbed (d : ℕ) (r : Fin (d + 4))
    (x : StdSimplexFun (d + 2)) :
    permStdSimplexBdry (faceToZeroPerm d r) (faceEmbed r x) = faceEmbed 0 x := by
  apply Subtype.ext; apply Subtype.ext; ext i
  refine Fin.cases ?_ ?_ i
  · simp [faceToZeroPerm_zero]
  · intro j
    simp [faceToZeroPerm_succ]

/-- **Intrinsic face-pinching degree modification**: given
`f₀ : C(StdSimplexFun (d + 2), StdSphere (d + 2))` and `k : ℤ`, there exists
`f₁ : C(StdSimplexFun (d + 2), StdSphere (d + 2))` agreeing with `f₀` on `∂Δ^{d+2}` such that
replacing `f₀` by `f₁` on the `r`-th face of any map
`h : StdSimplexBdry (d + 3) → StdSphere (d + 2)` changes `simplexBoundaryDeg d` by
`(-1) ^ (r : ℕ) * k`. -/
theorem exists_facePinch_simplexBoundaryDeg (d : ℕ)
    (f₀ : C(StdSimplexFun (d + 2), StdSphere (d + 2))) (k : ℤ) :
    ∃ f₁ : C(StdSimplexFun (d + 2), StdSphere (d + 2)),
      (∀ x : StdSimplexBdry (d + 2), f₁ x.1 = f₀ x.1) ∧
      ∀ (r : Fin (d + 4)) (h h' : C(StdSimplexBdry (d + 3), StdSphere (d + 2))),
        (∀ x : StdSimplexFun (d + 2), h (faceEmbed r x) = f₀ x) →
        (∀ x : StdSimplexFun (d + 2), h' (faceEmbed r x) = f₁ x) →
        (∀ x : StdSimplexBdry (d + 3), x.1.1 r ≠ 0 → h' x = h x) →
        simplexBoundaryDeg d h' = simplexBoundaryDeg d h + (-1) ^ (r : ℕ) * k := by
  let e := stdSimplexBdryHomeomorphStdSphere (d + 2)
  let p₀ : StdSphere (d + 2) := e (faceEmbed 0 (stdBarycenter (d + 1)))
  obtain ⟨U, hU⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin (d + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 3)))
    p₀ (sphereNorthPole (d + 2))
  let s : ℤ := (SignType.sign (LinearMap.det U.toLinearMap) : ℤ)
  have hs2 : s * s = 1 := by
    have hdet : LinearMap.det U.toLinearMap ≠ 0 :=
      (LinearEquiv.isUnit_det' U.toLinearEquiv).ne_zero
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · simp [s, sign_neg hlt]
    · simp [s, sign_pos hgt]
  let Φ : StdSimplexBdry (d + 3) ≃ₜ StdSphere (d + 2) :=
    e.trans U.unitSphereIsometryEquiv.toHomeomorph
  have hΦ_bary : Φ (faceEmbed 0 (stdBarycenter (d + 1))) = sphereNorthPole (d + 2) := by
    change U.unitSphereIsometryEquiv p₀ = sphereNorthPole (d + 2)
    rw [LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul]
    exact hU
  let O : Set (StdSphere (d + 2)) :=
    Φ.symm ⁻¹' {x : StdSimplexBdry (d + 3) | ∀ i : Fin (d + 3), 0 < x.1.1 i.succ}
  have hO_open : IsOpen O := by
    have hO_eq : O = Φ.symm ⁻¹' ⋂ i : Fin (d + 3),
        {x : StdSimplexBdry (d + 3) | 0 < x.1.1 i.succ} := by
      ext x; simp [O]
    rw [hO_eq]
    exact (isOpen_iInter_of_finite fun i : Fin (d + 3) ↦ isOpen_lt continuous_const
      ((continuous_apply i.succ).comp
        (continuous_subtype_val.comp continuous_subtype_val))).preimage Φ.symm.continuous
  have hN_mem : sphereNorthPole (d + 2) ∈ O := by
    change ∀ i : Fin (d + 3), 0 < (Φ.symm (sphereNorthPole (d + 2))).1.1 i.succ
    rw [← hΦ_bary, Φ.symm_apply_apply]
    intro i
    rw [faceEmbed_apply, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove, stdBarycenter_apply]
    positivity
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hO_open _ hN_mem
  let ε : ℝ := min (1/2) (δ ^ 2 / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcap_sub : ∀ y : StdSphere (d + 2), 1 - ε < y.1.ofLp (Fin.last (d + 2)) → y ∈ O := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hnorm_sq : ‖y.1 - (sphereNorthPole (d + 2)).1‖ ^ 2 =
        2 - 2 * y.1.ofLp (Fin.last (d + 2)) := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp y.2,
        mem_sphere_zero_iff_norm.mp (sphereNorthPole (d + 2)).2]
      have hinner : @inner ℝ _ _ y.1 (sphereNorthPole (d + 2)).1 =
          y.1.ofLp (Fin.last (d + 2)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct]
      rw [hinner]; ring
    have hlt_sq : ‖y.1 - (sphereNorthPole (d + 2)).1‖ ^ 2 < δ ^ 2 := by
      have hε_le : ε ≤ δ ^ 2 / 4 := min_le_right _ _
      nlinarith
    have hnonneg : 0 ≤ ‖y.1 - (sphereNorthPole (d + 2)).1‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖y.1 - (sphereNorthPole (d + 2)).1‖ - δ)]
  have hcap_face0 : ∀ y : StdSphere (d + 2), 1 - ε < y.1.ofLp (Fin.last (d + 2)) →
      (Φ.symm y).1.1 0 = 0 := by
    intro y hy
    have hpos := hcap_sub y hy
    obtain ⟨j, hj⟩ := (Φ.symm y).2
    refine Fin.cases (motive := fun j ↦ (Φ.symm y).1.1 j = 0 → (Φ.symm y).1.1 0 = 0)
      (fun h0 ↦ h0) (fun i hi ↦ False.elim ((hpos i).ne' hi)) j hj
  let t : LatTriple := ⟨(1 - ε, 1 - 2 * ε / 3, 1 - ε / 3),
    by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨α, hα_pt, hα_deg⟩ :=
    exists_pointed_sphereSelfDeg d (f₀ (stdBarycenter (d + 1))) (s * k)
  let yOf : C(StdSimplexFun (d + 2), StdSphere (d + 2)) := (homeomorphToCMap Φ).comp (faceEmbed 0)
  let lowerPush : C(StdSphere (d + 2), StdSphere (d + 2)) := lowerPushMap d t.lower
  let upperPush : C(StdSphere (d + 2), StdSphere (d + 2)) := upperPushMap d t.upper
  have hy_last : ∀ x : StdSimplexFun (d + 2),
      (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε → lowerPush (yOf x) = yOf x := fun x hx ↦
    lowerPushMap_eq_self t.lower (by
      dsimp only [LatTriple.lower, t]
      rw [lowerLat, ite_eq_left_iff.mpr fun h ↦ absurd hx h])
  let backFace : ∀ y : StdSphere (d + 2), 1 - ε < y.1.ofLp (Fin.last (d + 2)) →
      StdSimplexFun (d + 2) := fun y hy ↦
    ⟨fun i ↦ (Φ.symm y).1.1 i.succ, fun i ↦ (Φ.symm y).1.2.1 i.succ, by
      have hsum := (Φ.symm y).1.2.2
      rw [Fin.sum_univ_succ, hcap_face0 y hy, zero_add] at hsum
      exact hsum⟩
  have hface_back : ∀ y (hy : 1 - ε < y.1.ofLp (Fin.last (d + 2))),
      faceEmbed 0 (backFace y hy) = Φ.symm y := fun y hy ↦ by
    apply Subtype.ext; apply Subtype.ext; ext i
    refine Fin.cases ?_ ?_ i
    · simp [hcap_face0 y hy]
    · intro j; simp [backFace]
  have hlower_gt : ∀ y : StdSphere (d + 2), 1 - ε < y.1.ofLp (Fin.last (d + 2)) →
      1 - ε < (lowerPush y).1.ofLp (Fin.last (d + 2)) := fun y hy ↦ by
    rw [lowerPushMap_last]
    dsimp only [LatTriple.lower, t]
    rw [lowerLat, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)]
    by_cases h2 : y.1.ofLp (Fin.last (d + 2)) ≤ 1 - 2 * ε / 3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      have hpos : 0 < (1 - (1 - ε)) / (1 - 2 * ε / 3 - (1 - ε)) *
          (y.1.ofLp (Fin.last (d + 2)) - (1 - ε)) :=
        mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]; linarith
  let f₁fun : StdSimplexFun (d + 2) → StdSphere (d + 2) := fun x ↦
    if h1 : (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε then f₀ x
    else if (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - 2 * ε / 3 then
      f₀ (backFace (lowerPush (yOf x)) (hlower_gt (yOf x) (not_le.mp h1)))
    else if (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε / 3 then
      f₀ (stdBarycenter (d + 1))
    else
      α (upperPush (yOf x))
  have hf₁_cont : Continuous f₁fun := by
    have hs_y : Continuous (fun x : StdSimplexFun (d + 2) ↦ (yOf x).1.ofLp (Fin.last (d + 2))) :=
      (continuous_sphere_coord (Fin.last (d + 2))).comp yOf.continuous
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt : (yOf x).1.ofLp (Fin.last (d + 2)) < 1 - ε
    · have hopen : IsOpen {z : StdSimplexFun (d + 2) |
          (yOf z).1.ofLp (Fin.last (d + 2)) < 1 - ε} :=
        isOpen_lt hs_y continuous_const
      refine f₀.continuous.continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds hlt] with z hz
      exact (dite_eq_left_iff.mpr fun h ↦ absurd hz.le h).symm
    · by_cases hgt : 1 - ε < (yOf x).1.ofLp (Fin.last (d + 2))
      · have hopen : IsOpen {z : StdSimplexFun (d + 2) |
            1 - ε < (yOf z).1.ofLp (Fin.last (d + 2))} :=
          isOpen_lt continuous_const hs_y
        let W : Type := {z : StdSimplexFun (d + 2) // 1 - ε < (yOf z).1.ofLp (Fin.last (d + 2))}
        have hback_cont : Continuous (fun w : W ↦
            backFace (lowerPush (yOf w.1)) (hlower_gt (yOf w.1) w.2)) :=
          Continuous.subtype_mk (continuous_pi fun i : Fin (d + 3) ↦
            (continuous_apply i.succ).comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp (Φ.symm.continuous.comp
                (lowerPush.continuous.comp (yOf.continuous.comp continuous_subtype_val)))))) _
        have hW_cont : Continuous (fun w : W ↦
            if (yOf w.1).1.ofLp (Fin.last (d + 2)) ≤ 1 - 2 * ε / 3 then
              f₀ (backFace (lowerPush (yOf w.1)) (hlower_gt (yOf w.1) w.2))
            else if (yOf w.1).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε / 3 then
              f₀ (stdBarycenter (d + 1))
            else α (upperPush (yOf w.1))) := by
          refine Continuous.if_le (f₀.continuous.comp hback_cont) ?_
            (hs_y.comp continuous_subtype_val) continuous_const ?_
          · refine Continuous.if_le continuous_const
              (α.continuous.comp (upperPush.continuous.comp
                (yOf.continuous.comp continuous_subtype_val)))
              (hs_y.comp continuous_subtype_val) continuous_const ?_
            intro w hw
            have hup : upperLat t.1.2.2 ((yOf w.1).1.ofLp (Fin.last (d + 2))) = -1 := by
              rw [upperLat, ite_eq_left_iff.mpr fun h ↦ absurd hw.le h]
            have hsp : upperPush (yOf w.1) = sphereSouthPole (d + 2) :=
              upperPushMap_eq_south t.upper hup
            rw [hsp, hα_pt]
          · intro w hw
            have hle : (yOf w.1).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε / 3 := by linarith
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
            have hlow : lowerLat t.1.1 t.1.2.1 ((yOf w.1).1.ofLp (Fin.last (d + 2))) = 1 := by
              rw [lowerLat, hw]
              have hnot : ¬ (1 - 2 * ε / 3 : ℝ) ≤ 1 - ε := by linarith
              simp only [t, hnot, ↓reduceIte, le_refl]
              have hden : (1 - 2 * ε / 3 : ℝ) - (1 - ε) ≠ 0 := by linarith
              rw [div_mul_cancel₀ _ hden]
              ring
            have hnp : lowerPush (yOf w.1) = sphereNorthPole (d + 2) :=
              lowerPushMap_eq_north t.lower hlow
            have hbf : backFace (lowerPush (yOf w.1)) (hlower_gt (yOf w.1) w.2) =
                stdBarycenter (d + 1) := by
              apply Subtype.ext; ext i
              change (Φ.symm (lowerPush (yOf w.1))).1.1 i.succ = (stdBarycenter (d + 1)).1 i
              rw [hnp, ← hΦ_bary, Φ.symm_apply_apply]
              simp
            rw [hbf]
        have hcon : ContinuousOn f₁fun {z | 1 - ε < (yOf z).1.ofLp (Fin.last (d + 2))} := by
          rw [continuousOn_iff_continuous_domRestrict]
          convert hW_cont using 1
          funext ⟨z, hz⟩
          dsimp only [Set.domRestrict_apply, f₁fun]
          have hnot : ¬ (yOf z).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε :=
            not_le.mpr (Set.mem_ofPred_eq.mp hz)
          simp only [hnot, ↓reduceDIte]
        exact hcon.continuousAt (hopen.mem_nhds hgt)
      · have heq : (yOf x).1.ofLp (Fin.last (d + 2)) = 1 - ε :=
          le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hopen : IsOpen {z : StdSimplexFun (d + 2) |
            (yOf z).1.ofLp (Fin.last (d + 2)) < 1 - 2 * ε / 3} :=
          isOpen_lt hs_y continuous_const
        have hx_in : x ∈ {z : StdSimplexFun (d + 2) |
            (yOf z).1.ofLp (Fin.last (d + 2)) < 1 - 2 * ε / 3} := by
          change (yOf x).1.ofLp (Fin.last (d + 2)) < 1 - 2 * ε / 3
          linarith
        let projFace : StdSimplexFun (d + 2) → StdSimplexFun (d + 2) := fun z ↦
          if h1 : (yOf z).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε then z
          else backFace (lowerPush (yOf z)) (hlower_gt (yOf z) (not_le.mp h1))
        have hproj_eq : ∀ z, (projFace z).1 = fun i ↦ (Φ.symm (lowerPush (yOf z))).1.1 i.succ := by
          intro z; ext i
          by_cases h1 : (yOf z).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε
          · simp only [projFace, h1, ↓reduceDIte, hy_last z h1]
            simp only [yOf, ContinuousMap.comp_apply, homeomorphToCMap_apply]
            rw [Φ.symm_apply_apply]
            simp
          · simp [projFace, h1, backFace]
        have hproj_cont : Continuous projFace := by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.congr ?_ (fun z ↦ (hproj_eq z).symm)
          exact continuous_pi fun i : Fin (d + 3) ↦ (continuous_apply i.succ).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp
              (Φ.symm.continuous.comp (lowerPush.continuous.comp yOf.continuous))))
        refine (f₀.continuous.comp hproj_cont).continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hx_in] with z hz
        change f₀ (projFace z) = f₁fun z
        by_cases h1 : (yOf z).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε
        · simp [projFace, f₁fun, h1]
        · simp only [projFace, f₁fun, h1, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hz.le h]
  let f₁ : C(StdSimplexFun (d + 2), StdSphere (d + 2)) := ⟨f₁fun, hf₁_cont⟩
  refine ⟨f₁, fun x ↦ ?_, fun r h h' hh hh' hout ↦ ?_⟩
  · have hle : (yOf x.1).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε := by
      by_contra hgt
      have hmem := hcap_sub (yOf x.1) (not_le.mp hgt)
      simp only [O, Set.mem_preimage, Set.mem_ofPred_eq, yOf, ContinuousMap.comp_apply,
        homeomorphToCMap_apply, Φ.symm_apply_apply] at hmem
      obtain ⟨i, hi⟩ := x.2
      exact (hmem i).ne' (by simpa using hi)
    exact dite_eq_left_iff.mpr fun h ↦ absurd hle h
  · let ρ := faceToZeroPerm d r
    let h₀ : C(StdSimplexBdry (d + 3), StdSphere (d + 2)) := h.comp (permStdSimplexBdry ρ.symm)
    let h₀' : C(StdSimplexBdry (d + 3), StdSphere (d + 2)) := h'.comp (permStdSimplexBdry ρ.symm)
    have hperm_symm : ∀ x : StdSimplexFun (d + 2),
        permStdSimplexBdry ρ.symm (faceEmbed 0 x) = faceEmbed r x := fun x ↦ by
      rw [← permStdSimplexBdry_faceToZeroPerm_faceEmbed d r x]
      apply Subtype.ext; apply Subtype.ext; ext i
      simp [ρ]
    have hh₀ : ∀ x, h₀ (faceEmbed 0 x) = f₀ x := fun x ↦ by
      change h (permStdSimplexBdry ρ.symm (faceEmbed 0 x)) = f₀ x
      rw [hperm_symm, hh]
    have hh₀' : ∀ x, h₀' (faceEmbed 0 x) = f₁ x := fun x ↦ by
      change h' (permStdSimplexBdry ρ.symm (faceEmbed 0 x)) = f₁ x
      rw [hperm_symm, hh']
    have hout₀ : ∀ x : StdSimplexBdry (d + 3), x.1.1 0 ≠ 0 → h₀' x = h₀ x := fun x hx0 ↦ by
      apply hout
      simp only [permStdSimplexBdry_apply]
      have hsr : ρ.symm r = 0 := by
        rw [Equiv.symm_apply_eq]
        exact (faceToZeroPerm_zero d r).symm
      simpa [hsr] using hx0
    let g : C(StdSphere (d + 2), StdSphere (d + 2)) := h₀.comp (homeomorphToCMap Φ.symm)
    have hgN : g (sphereNorthPole (d + 2)) = f₀ (stdBarycenter (d + 1)) := by
      simp only [g, ContinuousMap.comp_apply, homeomorphToCMap_apply]
      rw [← hΦ_bary, Φ.symm_apply_apply, hh₀]
    have hpinch_eq :
        h₀'.comp (homeomorphToCMap Φ.symm) = latPinch t g α (hα_pt.trans hgN.symm) := by
      apply ContinuousMap.ext; intro y
      simp only [ContinuousMap.comp_apply, homeomorphToCMap_apply, ContinuousMap.coe_mk, latPinch]
      by_cases h1 : y.1.ofLp (Fin.last (d + 2)) ≤ 1 - ε
      · have hle2 : y.1.ofLp (Fin.last (d + 2)) ≤ t.1.2.1 := by
          change _ ≤ 1 - 2 * ε / 3; linarith
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle2 h]
        have hid : lowerPushMap d t.lower y = y :=
          lowerPushMap_eq_self t.lower (by
            dsimp only [LatTriple.lower, t]
            rw [lowerLat, ite_eq_left_iff.mpr fun h ↦ absurd h1 h])
        rw [hid]
        by_cases hx0 : (Φ.symm y).1.1 0 = 0
        · let x : StdSimplexFun (d + 2) := ⟨fun i ↦ (Φ.symm y).1.1 i.succ,
            fun i ↦ (Φ.symm y).1.2.1 i.succ, by
              have hsum := (Φ.symm y).1.2.2
              rw [Fin.sum_univ_succ, hx0, zero_add] at hsum; exact hsum⟩
          have hfe : faceEmbed 0 x = Φ.symm y := by
            apply Subtype.ext; apply Subtype.ext; ext i
            refine Fin.cases (by simp [hx0]) (fun j ↦ by simp [x]) i
          have hyx : yOf x = y := by
            simp only [yOf, ContinuousMap.comp_apply, homeomorphToCMap_apply]
            rw [hfe, Φ.apply_symm_apply]
          rw [← hfe, hh₀', show g y = h₀ (faceEmbed 0 x) by simp [g, hfe], hh₀]
          dsimp only [f₁, ContinuousMap.coe_mk, f₁fun]
          exact dite_eq_left_iff.mpr fun h ↦ absurd (by rwa [hyx]) h
        · simp only [g, ContinuousMap.comp_apply, homeomorphToCMap_apply]
          exact hout₀ (Φ.symm y) hx0
      · have hy_gt : 1 - ε < y.1.ofLp (Fin.last (d + 2)) := not_le.mp h1
        let x := backFace y hy_gt
        have hfe : faceEmbed 0 x = Φ.symm y := hface_back y hy_gt
        have hyx : yOf x = y := by
          simp only [yOf, ContinuousMap.comp_apply, homeomorphToCMap_apply]
          rw [hfe, Φ.apply_symm_apply]
        rw [← hfe, hh₀']
        dsimp only [f₁, ContinuousMap.coe_mk, f₁fun, t]
        have hnot1 : ¬ (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε := by rwa [hyx]
        simp only [hnot1, ↓reduceDIte]
        by_cases h2 : y.1.ofLp (Fin.last (d + 2)) ≤ 1 - 2 * ε / 3
        · have h2x : (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - 2 * ε / 3 := by rwa [hyx]
          simp only [h2x, h2, ↓reduceIte]
          have hbf_eq : backFace (lowerPush (yOf x)) (hlower_gt (yOf x) (not_le.mp hnot1)) =
              backFace (lowerPush y) (hlower_gt y hy_gt) := by
            apply Subtype.ext; ext i; simp [backFace, hyx]
          rw [hbf_eq]
          simp only [g, ContinuousMap.comp_apply, homeomorphToCMap_apply]
          rw [← hface_back (lowerPush y) (hlower_gt y hy_gt), hh₀]
        · have h2x : ¬ (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - 2 * ε / 3 := by rwa [hyx]
          simp only [h2x, h2, ↓reduceIte]
          by_cases h3 : y.1.ofLp (Fin.last (d + 2)) ≤ 1 - ε / 3
          · have h3x : (yOf x).1.ofLp (Fin.last (d + 2)) ≤ 1 - ε / 3 := by rwa [hyx]
            simp only [h3x, h3, ↓reduceIte, hgN]
          · simp only [h3, ↓reduceIte, hyx]; rfl
    have hdeg_Φ : ∀ q : C(StdSimplexBdry (d + 3), StdSphere (d + 2)),
        sphereSelfDeg d (q.comp (homeomorphToCMap Φ.symm)) =
          s * simplexBoundaryDeg d q := fun q ↦ by
      let uInv : C(StdSphere (d + 2), StdSphere (d + 2)) :=
        ⟨U.symm.toLinearIsometry.unitSphereMap, U.symm.toLinearIsometry.continuous_unitSphereMap⟩
      have hcomp : q.comp (homeomorphToCMap Φ.symm) =
          (q.comp (homeomorphToCMap e.symm)).comp uInv := by
        apply ContinuousMap.ext; intro y
        simp only [ContinuousMap.comp_apply, homeomorphToCMap_apply]
        congr 1
        change e.symm (U.unitSphereIsometryEquiv.symm y) = e.symm (uInv y)
        congr 1
        apply Subtype.ext
        rw [LinearIsometryEquiv.unitSphereIsometryEquiv_symm,
          LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
        change (U.symm y.1 : EuclideanSpace ℝ (Fin (d + 3))) =
          (U.symm.toLinearIsometry.unitSphereMap y).1
        rw [LinearIsometry.coe_unitSphereMap_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [hcomp, sphereSelfDeg_comp, sphereSelfDeg_unitSphereMap d U.symm]
      have hdet_inv : LinearMap.det U.symm.toLinearMap = (LinearMap.det U.toLinearMap)⁻¹ := by
        have h1 : LinearMap.det U.toLinearMap * LinearMap.det U.symm.toLinearMap = 1 := by
          rw [← LinearMap.det_comp]
          have : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id := by ext v; simp
          rw [this, LinearMap.det_id]
        exact eq_inv_of_mul_eq_one_right h1
      have hsign_inv : (SignType.sign (LinearMap.det U.symm.toLinearMap) : ℤ) = s := by
        rw [hdet_inv]
        have hdet : LinearMap.det U.toLinearMap ≠ 0 :=
          (LinearEquiv.isUnit_det' U.toLinearEquiv).ne_zero
        rcases lt_or_gt_of_ne hdet with hlt | hgt
        · simp [s, sign_neg hlt, sign_neg (inv_lt_zero.mpr hlt)]
        · simp [s, sign_pos hgt, sign_pos (inv_pos.mpr hgt)]
      rw [hsign_inv, mul_comm, simplexBoundaryDeg_eq]
    have hr0 : simplexBoundaryDeg d h₀' = simplexBoundaryDeg d h₀ + k := by
      have h1 := sphereSelfDeg_latPinch t g α (hα_pt.trans hgN.symm)
      rw [← hpinch_eq, hdeg_Φ h₀', hdeg_Φ h₀, hα_deg] at h1
      calc simplexBoundaryDeg d h₀'
          = (s * s) * simplexBoundaryDeg d h₀' := by rw [hs2, one_mul]
        _ = s * (s * simplexBoundaryDeg d h₀') := by ring
        _ = s * (s * simplexBoundaryDeg d h₀ + s * k) := by rw [h1]
        _ = (s * s) * simplexBoundaryDeg d h₀ + (s * s) * k := by ring
        _ = simplexBoundaryDeg d h₀ + k := by rw [hs2, one_mul, one_mul]
    have hsign_ρ : (Equiv.Perm.sign ρ.symm : ℤ) = (-1) ^ (r : ℕ) := by
      change (Equiv.Perm.sign ρ⁻¹ : ℤ) = (-1) ^ (r : ℕ)
      rw [Equiv.Perm.sign_inv]
      exact sign_faceToZeroPerm d r
    have hdeg_h₀ : simplexBoundaryDeg d h₀ = (-1) ^ (r : ℕ) * simplexBoundaryDeg d h := by
      rw [simplexBoundaryDeg_comp_perm d h ρ.symm, hsign_ρ]
    have hdeg_h₀' : simplexBoundaryDeg d h₀' = (-1) ^ (r : ℕ) * simplexBoundaryDeg d h' := by
      rw [simplexBoundaryDeg_comp_perm d h' ρ.symm, hsign_ρ]
    have hpow2 : ((-1 : ℤ) ^ (r : ℕ)) * ((-1 : ℤ) ^ (r : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hdeg_h₀', hdeg_h₀] at hr0
    calc simplexBoundaryDeg d h'
        = (((-1 : ℤ) ^ (r : ℕ)) * ((-1 : ℤ) ^ (r : ℕ))) * simplexBoundaryDeg d h' := by
          rw [hpow2, one_mul]
      _ = (-1) ^ (r : ℕ) * ((-1) ^ (r : ℕ) * simplexBoundaryDeg d h') := by ring
      _ = (-1) ^ (r : ℕ) * ((-1) ^ (r : ℕ) * simplexBoundaryDeg d h + k) := by rw [hr0]
      _ = (((-1 : ℤ) ^ (r : ℕ)) * ((-1 : ℤ) ^ (r : ℕ))) * simplexBoundaryDeg d h +
          (-1) ^ (r : ℕ) * k := by ring
      _ = simplexBoundaryDeg d h + (-1) ^ (r : ℕ) * k := by rw [hpow2, one_mul]

end PaperLib
