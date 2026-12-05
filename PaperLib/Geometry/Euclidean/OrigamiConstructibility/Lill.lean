module

public import PaperLib.Geometry.Euclidean.OrigamiConstructibility.Subfield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Beloch–Lill Single-Fold Cubic Construction and Separation from Compass (`Lill`)

Formalization of Beloch's 1936 origami realization of Lill's method for real roots of cubic
equations and strict separation between Huzita–Justin–Hatori origami constructibility and classical
straightedge-and-compass constructibility:

1. **Universal Beloch–Lill cubic configuration**:
   `PaperLib.EuclideanGeometry.lillPointA`, `PaperLib.EuclideanGeometry.lillLineD`,
   `PaperLib.EuclideanGeometry.lillCrease`, non-incidence
   `PaperLib.EuclideanGeometry.origin_notMem_horizLine_two` and
   `PaperLib.EuclideanGeometry.lillPointA_notMem_lillLineD`, and the exact two-way equivalence
   (`PaperLib.EuclideanGeometry.lillCrease_reflect_and_inter_of_cubic_eq_zero`,
   `PaperLib.EuclideanGeometry.exists_cubic_eq_zero_of_reflect_mem`,
   `PaperLib.EuclideanGeometry.beloch_lill_cubic_iff`) between creases folding `B = (0, 0)` onto
   `y = 2` and `A = (d - b, 1 - c)` onto `x = -d - b` and real roots `r` of
   `r ^ 3 + b * r ^ 2 + c * r + d = 0` (`d ≠ 0`).
2. **Origami constructibility of all real cubic roots**:
   `PaperLib.Real.IsOrigamiConstructible.of_cubic_eq_zero` for arbitrary
   `a * r ^ 3 + b * r ^ 2 + c * r + d = 0` (`a ≠ 0`) with origami-constructible coefficients.
3. **Cube root of `2` and strict separation**:
   `PaperLib.Real.isOrigamiConstructible_cbrt_two`,
   `PaperLib.Real.not_isCompassConstructible_cbrt_two` (via irreducibility of `X ^ 3 - 2` over `ℚ`
   and Wantzel's `2 ^ m` degree bound), and `PaperLib.Real.compassSubfield_lt_origamiSubfield`.

## Main definitions

* `PaperLib.EuclideanGeometry.lillPointA`, `PaperLib.EuclideanGeometry.lillLineD`,
  `PaperLib.EuclideanGeometry.lillCrease`: the focus point, directrix, and crease line of the
  universal Beloch–Lill cubic configuration.

## Main results

* `PaperLib.EuclideanGeometry.origin_notMem_horizLine_two`,
  `PaperLib.EuclideanGeometry.lillPointA_notMem_lillLineD`: non-incidence conditions for O6.
* `PaperLib.EuclideanGeometry.lillCrease_reflect_and_inter_of_cubic_eq_zero`,
  `PaperLib.EuclideanGeometry.exists_cubic_eq_zero_of_reflect_mem`,
  `PaperLib.EuclideanGeometry.beloch_lill_cubic_iff`: exact Beloch–Lill correspondence between
  single-fold creases and real cubic roots.
* `PaperLib.Real.IsOrigamiConstructible.of_cubic_eq_zero`: every real root of a cubic over
  origami-constructible coefficients is origami-constructible.
* `PaperLib.Real.isOrigamiConstructible_cbrt_two`,
  `PaperLib.Real.not_isCompassConstructible_cbrt_two`,
  `PaperLib.Real.compassSubfield_lt_origamiSubfield`: constructibility of `2 ^ (1 / 3)` by origami
  and strict inclusion of compass-constructible reals inside origami-constructible reals.

## References

* Roger C. Alperin, *A Mathematical Theory of Origami Constructions and Numbers*, New York J. Math.
  6 (2000), 119–133.
* Thomas C. Hull, *Solving Cubics With Creases: The Work of Beloch and Lill*, Amer. Math. Monthly
  118 (2011), no. 4, 307–315, DOI `10.4169/amer.math.monthly.118.04.307`.
* George E. Martin, *Geometric Constructions*, Springer, New York, 1998,
  DOI `10.1007/978-1-4612-0629-3`.
* David A. Cox, *Galois Theory*, 2nd ed., Wiley, 2012, DOI `10.1002/9781118218457`.
-/

public section

open Polynomial
open scoped IntermediateField RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

noncomputable section

/-! ### 1. Universal Beloch–Lill cubic configuration -/

/-- Auxiliary focus point `A(b, c, d) = (d - b, 1 - c)` in the Beloch–Lill cubic configuration for
`r ^ 3 + b * r ^ 2 + c * r + d = 0`. -/
def lillPointA (b c d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (d - b) (1 - c)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.lillPointA`. -/
theorem lillPointA_def (b c d : ℝ) : lillPointA b c d = planarPt (d - b) (1 - c) := by rfl

@[simp, grind =]
theorem lillPointA_apply_zero (b c d : ℝ) : lillPointA b c d 0 = d - b := by rfl

@[simp, grind =]
theorem lillPointA_apply_one (b c d : ℝ) : lillPointA b c d 1 = 1 - c := by rfl

/-- Auxiliary directrix `D(b, d) = vertLine (-d - b)` in the Beloch–Lill cubic configuration. -/
def lillLineD (b d : ℝ) : PlanarLine :=
  vertLine (-d - b)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.lillLineD`. -/
theorem lillLineD_def (b d : ℝ) : lillLineD b d = vertLine (-d - b) := by rfl

@[simp, grind =]
theorem mem_lillLineD {b d : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lillLineD b d ↔ p 0 = -d - b := by
  rw [lillLineD_def, mem_vertLine]

/-- The Beloch–Lill crease line `{p ∈ ℝ² | r * p 0 + p 1 = r ^ 2 + 1}` with slope parameter `r`. -/
def lillCrease (r : ℝ) : PlanarLine :=
  PlanarLine.ofNormal (planarPt r 1) (planarPt_ne_zero_of_snd_one r) (r ^ 2 + 1)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.lillCrease`. -/
theorem lillCrease_def (r : ℝ) :
    lillCrease r =
      PlanarLine.ofNormal (planarPt r 1) (planarPt_ne_zero_of_snd_one r) (r ^ 2 + 1) := by
  rfl

@[simp, grind =]
theorem mem_lillCrease {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lillCrease r ↔ r * p 0 + p 1 = r ^ 2 + 1 := by
  rw [lillCrease_def, PlanarLine.mem_ofNormal, inner_eq_coord_mul_add]
  simp only [planarPt_apply_zero, planarPt_apply_one]
  constructor <;> intro h <;> linarith

/-- Non-incidence `B = (0, 0) ∉ horizLine 2` in the Beloch–Lill configuration. -/
theorem origin_notMem_horizLine_two : planarPt 0 0 ∉ horizLine 2 := by simp

/-- Non-incidence `A = (d - b, 1 - c) ∉ vertLine (-d - b)` when `d ≠ 0`. -/
theorem lillPointA_notMem_lillLineD {b c d : ℝ} (hd : d ≠ 0) :
    planarPt (d - b) (1 - c) ∉ vertLine (-d - b) := by
  rw [mem_vertLine, planarPt_apply_zero]
  intro h; exact hd (by linarith)

/-- Reflection of `B = (0, 0)` across `lillCrease r` equals `(2 * r, 2)`. -/
@[simp, grind =]
theorem lillCrease_reflect_origin (r : ℝ) :
    (lillCrease r).reflect (planarPt 0 0) = planarPt (2 * r) 2 := by
  have hr2 : r ^ 2 + 1 ≠ 0 := by positivity
  rw [lillCrease_def, PlanarLine.reflect_ofNormal_apply, norm_sq_planarPt, inner_planarPt]
  ext i; fin_cases i
  · simp only [one_pow, zero_mul, add_zero, sub_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    change 0 + (2 * (r ^ 2 + 1) / (r ^ 2 + 1)) * r = 2 * r
    field_simp [hr2]; ring
  · simp only [one_pow, zero_mul, add_zero, sub_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    change 0 + (2 * (r ^ 2 + 1) / (r ^ 2 + 1)) * 1 = 2
    field_simp [hr2]; ring

private theorem lillCrease_reflect_pointA_fst_identity (b c d r : ℝ) :
    (r ^ 2 + 1) * (((lillCrease r).reflect (planarPt (d - b) (1 - c))) 0 - (-d - b)) =
      2 * (r ^ 3 + b * r ^ 2 + c * r + d) := by
  have hr2 : r ^ 2 + 1 ≠ 0 := by positivity
  rw [lillCrease_def, PlanarLine.reflect_ofNormal_apply, norm_sq_planarPt, inner_planarPt]
  simp only [one_pow, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPt_apply_zero]
  field_simp [hr2]
  ring

/-- For `r ≠ 0`, `lillCrease r` intersects `M = horizLine 1` uniquely at `(r, 1)`. -/
theorem lillCrease_existsUnique_inter_horizLine_one {r : ℝ} (hr0 : r ≠ 0) :
    (∃! p, p ∈ lillCrease r ∧ p ∈ horizLine 1) ∧
      planarPt r 1 ∈ lillCrease r ∧ planarPt r 1 ∈ horizLine 1 := by
  refine ⟨?_, by simp [mem_lillCrease]; ring, by simp⟩
  rw [lillCrease_def, horizLine_eq_ofNormal, PlanarLine.existsUnique_mem_ofNormal_iff]
  simpa using hr0

/-- **Beloch–Lill cubic equivalence (forward direction)**: for `d ≠ 0` and any real root `r` of
`r ^ 3 + b * r ^ 2 + c * r + d = 0`, we have `r ≠ 0`, `lillCrease r` reflects `B = (0, 0)` into
`L = horizLine 2` and `A = (d - b, 1 - c)` into `D = vertLine (-d - b)`, and `lillCrease r`
intersects `M = horizLine 1` uniquely at `(r, 1)`. -/
theorem lillCrease_reflect_and_inter_of_cubic_eq_zero {b c d r : ℝ} (hd : d ≠ 0)
    (hr : r ^ 3 + b * r ^ 2 + c * r + d = 0) :
    r ≠ 0 ∧
      (lillCrease r).reflect (planarPt 0 0) ∈ horizLine 2 ∧
      (lillCrease r).reflect (planarPt (d - b) (1 - c)) ∈ vertLine (-d - b) ∧
      (∃! p, p ∈ lillCrease r ∧ p ∈ horizLine 1) ∧
      planarPt r 1 ∈ lillCrease r ∧ planarPt r 1 ∈ horizLine 1 := by
  have hr0 : r ≠ 0 := by rintro rfl; exact hd (by linarith)
  have hreflB : (lillCrease r).reflect (planarPt 0 0) ∈ horizLine 2 := by simp
  have hreflA : (lillCrease r).reflect (planarPt (d - b) (1 - c)) ∈ vertLine (-d - b) := by
    rw [mem_vertLine]
    have hid := lillCrease_reflect_pointA_fst_identity b c d r
    rw [hr, mul_zero] at hid
    have hsub : ((lillCrease r).reflect (planarPt (d - b) (1 - c))) 0 - (-d - b) = 0 :=
      (mul_eq_zero.mp hid).resolve_left (by positivity)
    linarith
  obtain ⟨huniq, hm₁, hm₂⟩ := lillCrease_existsUnique_inter_horizLine_one hr0
  exact ⟨hr0, hreflB, hreflA, huniq, hm₁, hm₂⟩

/-- **Beloch–Lill cubic equivalence (converse direction)**: for `d ≠ 0`, every planar line `ℓ`
reflecting `B = (0, 0)` into `L = horizLine 2` and `A = (d - b, 1 - c)` into `D = vertLine (-d - b)`
equals `lillCrease r` and intersects `M = horizLine 1` uniquely at `(r, 1)` for a real root `r` of
`r ^ 3 + b * r ^ 2 + c * r + d = 0`. -/
theorem exists_cubic_eq_zero_of_reflect_mem {b c d : ℝ} (hd : d ≠ 0) {ℓ : PlanarLine}
    (hB : ℓ.reflect (planarPt 0 0) ∈ horizLine 2)
    (hA : ℓ.reflect (planarPt (d - b) (1 - c)) ∈ vertLine (-d - b)) :
    ∃ r : ℝ, r ^ 3 + b * r ^ 2 + c * r + d = 0 ∧ ℓ = lillCrease r ∧
      (∃! p, p ∈ ℓ ∧ p ∈ horizLine 1) ∧ planarPt r 1 ∈ ℓ ∧ planarPt r 1 ∈ horizLine 1 := by
  set B' := ℓ.reflect (planarPt 0 0)
  have hB'1 : B' 1 = 2 := mem_horizLine.mp hB
  let r : ℝ := B' 0 / 2
  have hB'_eq : B' = planarPt (2 * r) 2 := by
    rw [← planarPt_eta B', hB'1, planarPt_ext_iff]
    exact ⟨by dsimp [r]; ring, rfl⟩
  have hBB' : planarPt 0 0 ≠ B' := by rw [hB'_eq, ne_eq, planarPt_ext_iff]; norm_num
  have hℓ_bis : ℓ = PlanarLine.perpBisector hBB' :=
    (PlanarLine.reflect_eq_iff_eq_perpBisector hBB').mp rfl
  have hℓ_eq : ℓ = lillCrease r := by
    rw [hℓ_bis, PlanarLine.perpBisector_eq_ofNormal, lillCrease_def,
      PlanarLine.ofNormal_eq_ofNormal_iff]
    refine ⟨2, two_ne_zero, ?_, ?_⟩
    · rw [hB'_eq]; ext i; fin_cases i <;> simp
    · rw [hB'_eq, norm_sq_planarPt, norm_sq_planarPt]; ring
  have hroot : r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
    have hid := lillCrease_reflect_pointA_fst_identity b c d r
    rw [← hℓ_eq, mem_vertLine.mp hA, sub_self, mul_zero] at hid
    linarith
  obtain ⟨_, _, _, huniq, hm₁, hm₂⟩ := lillCrease_reflect_and_inter_of_cubic_eq_zero hd hroot
  exact ⟨r, hroot, hℓ_eq, hℓ_eq ▸ huniq, hℓ_eq ▸ hm₁, hm₂⟩

/-- **Exact Beloch–Lill characterization**: for `d ≠ 0`, a planar line `ℓ` folds `(0, 0)` onto
`horizLine 2` and `(d - b, 1 - c)` onto `vertLine (-d - b)` iff `ℓ = lillCrease r` for some real
root `r` of `r ^ 3 + b * r ^ 2 + c * r + d = 0`. -/
theorem beloch_lill_cubic_iff {b c d : ℝ} (hd : d ≠ 0) {ℓ : PlanarLine} :
    (ℓ.reflect (planarPt 0 0) ∈ horizLine 2 ∧
        ℓ.reflect (planarPt (d - b) (1 - c)) ∈ vertLine (-d - b)) ↔
      ∃ r : ℝ, r ^ 3 + b * r ^ 2 + c * r + d = 0 ∧ ℓ = lillCrease r := by
  constructor
  · rintro ⟨hB, hA⟩
    obtain ⟨r, hroot, hℓ, -⟩ := exists_cubic_eq_zero_of_reflect_mem hd hB hA
    exact ⟨r, hroot, hℓ⟩
  · rintro ⟨r, hroot, rfl⟩
    obtain ⟨-, hB, hA, -⟩ := lillCrease_reflect_and_inter_of_cubic_eq_zero hd hroot
    exact ⟨hB, hA⟩

end

end PaperLib.EuclideanGeometry

/-! ### 2. Origami constructibility of all real cubic roots and strict separation via `2^(1/3)` -/

namespace PaperLib.Real

open PaperLib.EuclideanGeometry

/-- Every real root `r` of a cubic equation `a * r ^ 3 + b * r ^ 2 + c * r + d = 0` (`a ≠ 0`) with
origami-constructible coefficients `a, b, c, d` is origami-constructible. -/
theorem IsOrigamiConstructible.of_cubic_eq_zero {a b c d r : ℝ} (ha : a ≠ 0)
    (ha_or : IsOrigamiConstructible a) (hb_or : IsOrigamiConstructible b)
    (hc_or : IsOrigamiConstructible c) (hd_or : IsOrigamiConstructible d)
    (hr : a * r ^ 3 + b * r ^ 2 + c * r + d = 0) :
    IsOrigamiConstructible r := by
  let b' := b / a; let c' := c / a; let d' := d / a
  have hb' : b' ∈ origamiSubfield := origamiSubfield.div_mem hb_or ha_or
  have hc' : c' ∈ origamiSubfield := origamiSubfield.div_mem hc_or ha_or
  have hd' : d' ∈ origamiSubfield := origamiSubfield.div_mem hd_or ha_or
  have hmonic : r ^ 3 + b' * r ^ 2 + c' * r + d' = 0 := by
    apply mul_left_cancel₀ ha
    dsimp only [b', c', d']
    calc
      a * (r ^ 3 + b / a * r ^ 2 + c / a * r + d / a)
        = a * r ^ 3 + b * r ^ 2 + c * r + d := by field_simp [ha]
      _ = a * 0 := by rw [hr, mul_zero]
  by_cases hd0 : d' = 0
  · rw [hd0, add_zero] at hmonic
    have hfac : r * (r ^ 2 + b' * r + c') = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | hquad
    · exact IsOrigamiConstructible.zero
    · let Δ := b' ^ 2 / 4 - c'
      have hsq : (r + b' / 2) ^ 2 = Δ := by dsimp only [Δ]; linarith
      have hΔ0 : 0 ≤ Δ := hsq ▸ sq_nonneg _
      have hΔ_or : Δ ∈ origamiSubfield := origamiSubfield.sub_mem
        (origamiSubfield.div_mem (origamiSubfield.pow_mem hb' 2)
          (ratCast_mem_origamiSubfield 4))
        hc'
      have hs_or : √Δ ∈ origamiSubfield := sqrt_mem_origamiSubfield hΔ0 hΔ_or
      have habs : |r + b' / 2| = √Δ := by rw [← Real.sqrt_sq_eq_abs, hsq]
      have hb2_or : b' / 2 ∈ origamiSubfield :=
        origamiSubfield.div_mem hb' (ratCast_mem_origamiSubfield 2)
      rcases abs_eq (Real.sqrt_nonneg Δ) |>.mp habs with h1 | h1
      · have hr_eq : r = √Δ - b' / 2 := by linarith
        exact hr_eq ▸ origamiSubfield.sub_mem hs_or hb2_or
      · have hr_eq : r = -√Δ - b' / 2 := by linarith
        exact hr_eq ▸ origamiSubfield.sub_mem (origamiSubfield.neg_mem hs_or) hb2_or
  · obtain ⟨_, hreflB, hreflA, huniq, hm₁, hm₂⟩ :=
      lillCrease_reflect_and_inter_of_cubic_eq_zero hd0 hmonic
    have hA_pt : IsOrigamiPoint (planarPt (d' - b') (1 - c')) :=
      isOrigamiPoint_planarPt_iff.mpr
        ⟨origamiSubfield.sub_mem hd' hb', origamiSubfield.sub_mem origamiSubfield.one_mem hc'⟩
    have hL_or : (horizLine 2).IsOrigamiLine :=
      horizLine_isOrigamiLine (IsOrigamiConstructible.ratCast 2)
    have hD_or : (vertLine (-d' - b')).IsOrigamiLine :=
      vertLine_isOrigamiLine (origamiSubfield.sub_mem (origamiSubfield.neg_mem hd') hb')
    have hcrease : (lillCrease r).IsOrigamiLine :=
      PlanarLine.IsOrigamiLine.o6 IsOrigamiPoint.origin hA_pt hL_or hD_or
        origin_notMem_horizLine_two (lillPointA_notMem_lillLineD hd0)
        (Or.inr (horizLine_ne_vertLine 2 (-d' - b'))) hreflB hreflA
    have hpt : IsOrigamiPoint (planarPt r 1) :=
      IsOrigamiPoint.inter hcrease horizLine_one_isOrigamiLine huniq hm₁ hm₂
    exact (isOrigamiPoint_planarPt_iff.mp hpt).1

private theorem cbrt_two_pow_three : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  rw [pow_three', ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  norm_num

/-- **Origami constructibility of `2^(1/3)` (duplication of the cube)**: the real cube root of `2`
is constructible under Huzita–Justin–Hatori straight-line origami. -/
theorem isOrigamiConstructible_cbrt_two : IsOrigamiConstructible ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hm2 : IsOrigamiConstructible (-2 : ℝ) := by
    simpa using IsOrigamiConstructible.ratCast (-2)
  refine IsOrigamiConstructible.of_cubic_eq_zero (a := 1) (b := 0) (c := 0) (d := -2)
    one_ne_zero IsOrigamiConstructible.one IsOrigamiConstructible.zero IsOrigamiConstructible.zero
    hm2 ?_
  linarith [cbrt_two_pow_three]

private theorem rat_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  rw [← Rat.num_div_den q, div_pow] at hq
  have hden0 : (q.den : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr q.den_nz)
  have hmul : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := (div_eq_iff hden0).mp hq
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hmul
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have h := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  set u := q.num.natAbs; set v := q.den
  have hcop : Nat.Coprime u v := q.reduced
  have hu2 : 2 ∣ u := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨v ^ 3, hnat⟩
  obtain ⟨k, hku⟩ := hu2
  have hv_eq : v ^ 3 = 2 * (2 * k ^ 3) := by rw [hku] at hnat; ring_nf at hnat ⊢; omega
  have hv2 : 2 ∣ v := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * k ^ 3, hv_eq⟩
  have hgcd : 2 ∣ Nat.gcd u v := Nat.dvd_gcd (hku ▸ dvd_mul_right 2 k) hv2
  rw [hcop.gcd_eq_one] at hgcd
  omega

private theorem irreducible_X_pow_three_sub_two : Irreducible (X ^ 3 - C (2 : ℚ)) := by
  let P : ℚ[X] := X ^ 3 - C 2
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide)
  have hdeg : P.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (2 : ℚ))
  have hnot_unit : ¬IsUnit P := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnot_unit, fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦
    hmonic.ne_zero (by change P = f * g at hfg; rw [hfg, h0, zero_mul])
  have hg0 : g ≠ 0 := fun h0 ↦
    hmonic.ne_zero (by change P = f * g at hfg; rw [hfg, h0, mul_zero])
  have hsum : f.natDegree + g.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg]; exact hdeg
  by_cases hfd0 : f.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hfd0] at hf0 ⊢
    exact isUnit_C.mpr (IsUnit.mk0 _ (fun hc ↦ hf0 (by rw [hc, map_zero])))
  · by_cases hgd0 : g.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0] at hg0 ⊢
      exact isUnit_C.mpr (IsUnit.mk0 _ (fun hc ↦ hg0 (by rw [hc, map_zero])))
    · exfalso
      have hlin : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
      have hex_root : ∀ h : ℚ[X], h.natDegree = 1 → ∃ q : ℚ, h.eval q = 0 := by
        intro h hd1
        have h_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le
        have hc1 : h.coeff 1 ≠ 0 := by
          rw [← hd1]
          exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hd1)
        set q : ℚ := -h.coeff 0 / h.coeff 1
        refine ⟨q, ?_⟩
        rw [h_eq]; simp only [eval_add, eval_mul, eval_C, eval_X, q]
        rw [mul_div_cancel₀ _ hc1]; ring
      rcases hlin with hf1 | hg1
      · obtain ⟨q, hqf⟩ := hex_root f hf1
        have hqP : P.eval q = 0 := by
          change eval q (X ^ 3 - C 2) = 0; rw [hfg, Polynomial.eval_mul, hqf, zero_mul]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hqP
        exact rat_cube_ne_two q hqP
      · obtain ⟨q, hqg⟩ := hex_root g hg1
        have hqP : P.eval q = 0 := by
          change eval q (X ^ 3 - C 2) = 0; rw [hfg, Polynomial.eval_mul, hqg, mul_zero]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hqP
        exact rat_cube_ne_two q hqP

/-- **Impossibility of duplicating the cube by straightedge and compass**: `2^(1/3)` is not
straightedge-and-compass constructible. -/
theorem not_isCompassConstructible_cbrt_two :
    ¬IsCompassConstructible ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  intro hcomp
  set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  obtain ⟨K, _, hαK, m, hm⟩ := hcomp.exists_intermediateField_finrank_two_pow
  let P : ℚ[X] := X ^ 3 - C 2
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide)
  have haeval : Polynomial.aeval α P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat]
    linarith [cbrt_two_pow_three]
  have hInt : IsIntegral ℚ α := IsAlgebraic.isIntegral ⟨P, hmonic.ne_zero, haeval⟩
  have hmin : minpoly ℚ α = P :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_two haeval hmonic).symm
  have hdeg3 : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hInt, hmin]
    exact Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (2 : ℚ))
  have hle : ℚ⟮α⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hαK
  have hdvd_fin : Module.finrank ℚ ℚ⟮α⟯ ∣ Module.finrank ℚ K :=
    IntermediateField.finrank_dvd_of_le_right hle
  have hdvd : 3 ∣ 2 ^ m := by rwa [hdeg3, hm] at hdvd_fin
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

/-- Strict subfield inclusion `PaperLib.Real.compassSubfield < PaperLib.Real.origamiSubfield`,
witnessed by `2^(1/3) ∈ PaperLib.Real.origamiSubfield \ PaperLib.Real.compassSubfield`. -/
theorem compassSubfield_lt_origamiSubfield : compassSubfield < origamiSubfield := by
  refine lt_of_le_of_ne compassSubfield_le_origamiSubfield (fun heq ↦ ?_)
  have hmem : (2 : ℝ) ^ ((1 : ℝ) / 3) ∈ origamiSubfield := isOrigamiConstructible_cbrt_two
  rw [← heq, mem_compassSubfield] at hmem
  exact not_isCompassConstructible_cbrt_two hmem

end PaperLib.Real
