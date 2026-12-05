module

public import PaperLib.Combinatorics.Grid.Polyiamond
public import Mathlib.Analysis.Real.Sqrt

/-!
# Harary–Harborth Extremal Theorem for Planar Triangular-Lattice Polyiamonds

This module proves the Harary–Harborth minimum-perimeter and maximum-internal-edge theorem for
planar triangular-lattice polyiamonds ($n$-iamonds). For every $n \ge 1$, the minimum exposed
perimeter among all $n$-iamonds is
$$p_{\min}(n) = 2 \left\lceil \frac{n + \sqrt{6n}}{2} \right\rceil - n,$$
and the maximum number of internal shared edges is
$$b_{\max}(n) = 2n - \left\lceil \frac{n + \sqrt{6n}}{2} \right\rceil.$$

The lower bound is proved elementarily from the three directional strip-projection bounds
$|S_1(P)| + |S_2(P)| + |S_3(P)| \le p(P)$ and a discrete shell-peeling inequality
$6 |T(X, Y, Z)| \le (|X| + |Y| + |Z|)^2$ on triples with $x + y + z \in \{0, -1\}$, yielding
$6 |P| \le p(P)^2$ and $p_{\min}(|P|) \le p(P)$. The upper bound is attained by the concentric
hexagonal spiral $n$-iamonds `Combinatorics.Grid.hexSpiralPolyiamond`.

## Main declarations
- `Combinatorics.Grid.polyiamondMinPerimeter`, `polyiamondMinPerimeter_zero`,
  `polyiamondMinPerimeter_one`, `polyiamondMinPerimeter_two`, `three_le_polyiamondMinPerimeter`,
  `four_le_polyiamondMinPerimeter`
- `Combinatorics.Grid.triTileRot60`, `triTileRot60Iso`, `triTileRot60_iterate_six`, `triProjS1`,
  `triProjS2`, `triProjS3`, `triHorizBoundary`, `triSlashBoundary`, `triBackslashBoundary`,
  `card_triProj_sum_le_polyiamondPerimeter`
- `Combinatorics.Grid.tripleSumSet`, `six_mul_card_tripleSum_le`,
  `six_mul_card_le_polyiamondPerimeter_sq`, `polyiamondMinPerimeter_le_polyiamondPerimeter`,
  `three_le_polyiamondPerimeter`, `four_le_polyiamondPerimeter`
- `Combinatorics.Grid.side0Tile`, `hexLayerTile`, `hexSpiralLayer`, `hexSpiralPolyiamond`,
  `card_hexSpiralPolyiamond`, `isPolyiamond_hexSpiralPolyiamond`, `isNiamond_hexSpiralPolyiamond`,
  `polyiamondPerimeter_hexSpiralPolyiamond`
- `Combinatorics.Grid.isLeast_polyiamondPerimeter_isNiamond`, `sInf_polyiamondPerimeter_isNiamond`,
  `isLeast_polyiamondPerimeter_card_eq`, `polyiamondInternalEdges_le_sub_ceil`,
  `isGreatest_polyiamondInternalEdges_isNiamond`, `sSup_polyiamondInternalEdges_isNiamond`
-/

@[expose] public section

namespace Combinatorics.Grid

section MinPerimeterFormula

/-- Minimum exposed perimeter of an $n$-iamond,
$p_{\min}(n) = 2\lceil (n + \sqrt{6n}) / 2 \rceil_+ - n$. -/
noncomputable def polyiamondMinPerimeter (n : ℕ) : ℕ :=
  2 * ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ - n

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondMinPerimeter`. -/
lemma polyiamondMinPerimeter_def (n : ℕ) :
    polyiamondMinPerimeter n = 2 * ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ - n := rfl

private lemma le_two_mul_ceil_add_sqrt_div_two (n : ℕ) :
    n ≤ 2 * ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ := by
  rw [← @Nat.cast_le ℝ]; push_cast
  linarith [Real.sqrt_nonneg (6 * (n : ℝ)),
    Nat.le_ceil (((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2)]

private lemma ceil_add_sqrt_div_two_le_two_mul (n : ℕ) :
    ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ ≤ 2 * n := by
  refine Nat.ceil_le.mpr ?_
  have hs := Real.sqrt_nonneg (6 * (n : ℝ))
  have hsq : Real.sqrt (6 * (n : ℝ)) ^ 2 = 6 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hs_le : Real.sqrt (6 * (n : ℝ)) ≤ 3 * (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      nlinarith
  push_cast; linarith

private lemma sqrt_six_mul_gt {n a : ℕ} (h : a ^ 2 < 6 * n) :
    (a : ℝ) < Real.sqrt (6 * (n : ℝ)) := by
  have hs := Real.sqrt_nonneg (6 * (n : ℝ))
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6 * (n : ℝ))
  have hr : (a : ℝ) ^ 2 < 6 * (n : ℝ) := by exact_mod_cast h
  nlinarith

private lemma sqrt_six_mul_lt {n a : ℕ} (h : 6 * n < a ^ 2) :
    Real.sqrt (6 * (n : ℝ)) < (a : ℝ) := by
  have hs := Real.sqrt_nonneg (6 * (n : ℝ))
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6 * (n : ℝ))
  have hr : 6 * (n : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast h
  nlinarith

/-- The minimum perimeter for $n = 0$ is $0$. -/
@[simp] lemma polyiamondMinPerimeter_zero : polyiamondMinPerimeter 0 = 0 := by
  simp [polyiamondMinPerimeter_def]

/-- The minimum perimeter for $n = 1$ is $3$. -/
@[simp] lemma polyiamondMinPerimeter_one : polyiamondMinPerimeter 1 = 3 := by
  have hgt : (2 : ℝ) < Real.sqrt 6 := by simpa using sqrt_six_mul_gt (n := 1) (a := 2) (by decide)
  have hlt : Real.sqrt 6 < 3 := by simpa using sqrt_six_mul_lt (n := 1) (a := 3) (by decide)
  have hc : ⌈((1 : ℝ) + Real.sqrt 6) / 2⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num; constructor <;> linarith
  rw [polyiamondMinPerimeter_def, Nat.cast_one, mul_one, hc]

/-- The minimum perimeter for $n = 2$ is $4$. -/
@[simp] lemma polyiamondMinPerimeter_two : polyiamondMinPerimeter 2 = 4 := by
  have h12 : (6 : ℝ) * 2 = 12 := by norm_num
  have hgt : (3 : ℝ) < Real.sqrt 12 := by
    simpa [h12] using sqrt_six_mul_gt (n := 2) (a := 3) (by decide)
  have hlt : Real.sqrt 12 < 4 := by
    simpa [h12] using sqrt_six_mul_lt (n := 2) (a := 4) (by decide)
  have hc : ⌈((2 : ℝ) + Real.sqrt 12) / 2⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num; constructor <;> linarith
  rw [polyiamondMinPerimeter_def, Nat.cast_ofNat, h12, hc]

private lemma le_polyiamondMinPerimeter_of_sq_gt {n a : ℕ} (h : a ^ 2 < 6 * n) :
    a + 1 ≤ polyiamondMinPerimeter n := by
  have hgt := sqrt_six_mul_gt h
  have hceil : ((n : ℝ) + a) / 2 < (⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ : ℝ) :=
    lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  have hnat : n + a < 2 * ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ := by
    rw [← @Nat.cast_lt ℝ]; push_cast; linarith
  rw [polyiamondMinPerimeter_def]; omega

/-- Every nonempty size $n \ge 1$ satisfies $3 \le p_{\min}(n)$. -/
theorem three_le_polyiamondMinPerimeter {n : ℕ} (hn : 1 ≤ n) :
    3 ≤ polyiamondMinPerimeter n := le_polyiamondMinPerimeter_of_sq_gt (a := 2) (by omega)

/-- Every size $n \ge 2$ satisfies $4 \le p_{\min}(n)$. -/
theorem four_le_polyiamondMinPerimeter {n : ℕ} (hn : 2 ≤ n) :
    4 ≤ polyiamondMinPerimeter n := le_polyiamondMinPerimeter_of_sq_gt (a := 3) (by omega)

private lemma le_polyiamondMinPerimeter_of_sq_lt {n p : ℕ} (hp : 3 ≤ p)
    (heven : (p + n) % 2 = 0) (hlt : (p - 2) ^ 2 < 6 * n) :
    p ≤ polyiamondMinPerimeter n := by
  let m : ℕ := (p + n) / 2
  have hm_eq : 2 * m = p + n := by omega
  have hm1 : 1 ≤ m := by omega
  have hp_lt := sqrt_six_mul_gt hlt
  have h2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
  have h3 : (2 : ℝ) * (m : ℝ) = (p : ℝ) + (n : ℝ) := by exact_mod_cast hm_eq
  have hm_le : m ≤ ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ := by
    have := Nat.lt_ceil.mpr (by rw [Nat.cast_sub hm1, Nat.cast_one]; linarith :
      ((m - 1 : ℕ) : ℝ) < ((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2)
    omega
  rw [polyiamondMinPerimeter_def]; omega

end MinPerimeterFormula

section Rot60Symmetry

/-- Counterclockwise $60^\circ$ rotation around the origin vertex on `TriTile`:
`(s1, s2, isUp) ↦ (s2, s3, !isUp)`. -/
def triTileRot60 (t : TriTile) : TriTile := ⟨t.s2, t.s3, !t.isUp⟩

/-- Definitional unfolding of `Combinatorics.Grid.triTileRot60`. -/
lemma triTileRot60_def (t : TriTile) : triTileRot60 t = ⟨t.s2, t.s3, !t.isUp⟩ := rfl

/-- First strip coordinate under $60^\circ$ rotation. -/
@[simp] lemma triTileRot60_s1 (t : TriTile) : (triTileRot60 t).s1 = t.s2 := rfl

/-- Second strip coordinate under $60^\circ$ rotation. -/
@[simp] lemma triTileRot60_s2 (t : TriTile) : (triTileRot60 t).s2 = t.s3 := rfl

/-- Third strip coordinate under $60^\circ$ rotation. -/
@[simp] lemma triTileRot60_s3 (t : TriTile) : (triTileRot60 t).s3 = -t.s1 - 1 := by
  cases t with | mk a b u =>
  cases u <;> simp [triTileRot60_def, TriTile.s3_up, TriTile.s3_down]; omega

/-- Orientation under $60^\circ$ rotation. -/
@[simp] lemma triTileRot60_isUp (t : TriTile) : (triTileRot60 t).isUp = !t.isUp := rfl

/-- Three $60^\circ$ rotations equal central inversion `triTileCentralInv`. -/
lemma triTileRot60_iterate_three (t : TriTile) :
    triTileRot60^[3] t = triTileCentralInv t := by
  ext <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    triTileRot60_s1, triTileRot60_s2, triTileRot60_s3, triTileRot60_isUp, Bool.not_not] <;> rfl

/-- Six $60^\circ$ rotations equal the identity on `TriTile`. -/
@[simp] lemma triTileRot60_iterate_six (t : TriTile) : triTileRot60^[6] t = t := by
  rw [show (6 : ℕ) = 3 + 3 by rfl, Function.iterate_add_apply, triTileRot60_iterate_three,
    triTileRot60_iterate_three, triTileCentralInv_involutive t]

/-- Counterclockwise $60^\circ$ rotation as a graph automorphism of `triTileGraph`. -/
def triTileRot60Iso : triTileGraph ≃g triTileGraph where
  toFun := triTileRot60
  invFun t := ⟨-t.s3 - 1, t.s1, !t.isUp⟩
  left_inv t := by
    cases t with | mk _ _ u =>
    cases u <;> refine TriTile.ext (by
      simp only [triTileRot60_def, TriTile.s3_up, TriTile.s3_down,
        Bool.not_false, Bool.not_true]; omega) rfl rfl
  right_inv t := by
    cases t with | mk _ _ u =>
    cases u <;> refine TriTile.ext rfl (by
      simp only [triTileRot60_def, TriTile.s3_up, TriTile.s3_down,
        Bool.not_false, Bool.not_true]; omega) rfl
  map_rel_iff' {t₁ t₂} := by
    cases t₁ with | mk a1 b1 u1 => cases t₂ with | mk a2 b2 u2 =>
    change triTileGraph.Adj (triTileRot60 ⟨a1, b1, u1⟩) (triTileRot60 ⟨a2, b2, u2⟩) ↔
      triTileGraph.Adj ⟨a1, b1, u1⟩ ⟨a2, b2, u2⟩
    cases u1 <;> cases u2 <;> simp [triTileRot60_def, TriTile.s3_up, TriTile.s3_down] <;> omega

/-- Forward action of `Combinatorics.Grid.triTileRot60Iso`. -/
@[simp] lemma triTileRot60Iso_apply (t : TriTile) : triTileRot60Iso t = triTileRot60 t := rfl

/-- Inverse action of `Combinatorics.Grid.triTileRot60Iso`. -/
lemma triTileRot60Iso_symm_apply (t : TriTile) :
    triTileRot60Iso.symm t = ⟨-t.s3 - 1, t.s1, !t.isUp⟩ := rfl

/-- `triTileRot60` is injective. -/
lemma triTileRot60_injective : Function.Injective triTileRot60 := triTileRot60Iso.injective

/-- `triTileRot60` preserves `hexPolyiamond k`. -/
lemma triTileRot60_mem_hexPolyiamond {k : ℕ} {t : TriTile} :
    triTileRot60 t ∈ hexPolyiamond k ↔ t ∈ hexPolyiamond k := by
  simp only [mem_hexPolyiamond, triTileRot60_s1, triTileRot60_s2, triTileRot60_s3]; omega

/-- `triTileRot60` preserves `hexLayer k`. -/
lemma triTileRot60_mem_hexLayer {k : ℕ} {t : TriTile} :
    triTileRot60 t ∈ hexLayer k ↔ t ∈ hexLayer k := by
  simp only [hexLayer_def, Finset.mem_sdiff, triTileRot60_mem_hexPolyiamond]

/-- Iterated $60^\circ$ rotation preserves `hexPolyiamond k`. -/
lemma triTileRot60_iterate_mem_hexPolyiamond {k s : ℕ} {t : TriTile} :
    triTileRot60^[s] t ∈ hexPolyiamond k ↔ t ∈ hexPolyiamond k := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', triTileRot60_mem_hexPolyiamond, ih]

/-- Iterated $60^\circ$ rotation preserves `hexLayer k`. -/
lemma triTileRot60_iterate_mem_hexLayer {k s : ℕ} {t : TriTile} :
    triTileRot60^[s] t ∈ hexLayer k ↔ t ∈ hexLayer k := by
  simp only [hexLayer_def, Finset.mem_sdiff, triTileRot60_iterate_mem_hexPolyiamond]

private lemma triTileNeighbors_triTileRot60 (t : TriTile) :
    triTileNeighbors (triTileRot60 t) = (triTileNeighbors t).image triTileRot60 := by
  ext w; simp only [← triTileGraph_adj, Finset.mem_image]
  refine ⟨fun h ↦ ⟨triTileRot60Iso.symm w, (triTileRot60Iso.map_rel_iff).mp (by simpa using h),
      by rw [← triTileRot60Iso_apply]; exact triTileRot60Iso.apply_symm_apply w⟩,
    fun ⟨a, ha, h⟩ ↦ h ▸ triTileRot60Iso.map_rel_iff.mpr ha⟩

private lemma triTileNeighbors_triTileRot60_iterate (s : ℕ) (t : TriTile) :
    triTileNeighbors (triTileRot60^[s] t) = (triTileNeighbors t).image (triTileRot60^[s]) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', triTileNeighbors_triTileRot60, ih, Finset.image_image]
    congr 1; funext x; exact (Function.iterate_succ_apply' _ _ _).symm

end Rot60Symmetry

section StripProjectionBounds

/-- Horizontal strip projection $S_1(P) = \{t.s_1 \mid t \in P\}$. -/
def triProjS1 (P : Finset TriTile) : Finset ℤ := P.image TriTile.s1

/-- Definitional unfolding of `Combinatorics.Grid.triProjS1`. -/
lemma triProjS1_def (P : Finset TriTile) : triProjS1 P = P.image TriTile.s1 := rfl

/-- Membership characterization for `Combinatorics.Grid.triProjS1`. -/
@[simp] lemma mem_triProjS1 {P : Finset TriTile} {c : ℤ} :
    c ∈ triProjS1 P ↔ ∃ t ∈ P, t.s1 = c := Finset.mem_image

/-- `/`-diagonal strip projection $S_2(P) = \{t.s_2 \mid t \in P\}$. -/
def triProjS2 (P : Finset TriTile) : Finset ℤ := P.image TriTile.s2

/-- Definitional unfolding of `Combinatorics.Grid.triProjS2`. -/
lemma triProjS2_def (P : Finset TriTile) : triProjS2 P = P.image TriTile.s2 := rfl

/-- Membership characterization for `Combinatorics.Grid.triProjS2`. -/
@[simp] lemma mem_triProjS2 {P : Finset TriTile} {c : ℤ} :
    c ∈ triProjS2 P ↔ ∃ t ∈ P, t.s2 = c := Finset.mem_image

/-- `\`-diagonal strip projection $S_3(P) = \{t.s_3 \mid t \in P\}$. -/
def triProjS3 (P : Finset TriTile) : Finset ℤ := P.image TriTile.s3

/-- Definitional unfolding of `Combinatorics.Grid.triProjS3`. -/
lemma triProjS3_def (P : Finset TriTile) : triProjS3 P = P.image TriTile.s3 := rfl

/-- Membership characterization for `Combinatorics.Grid.triProjS3`. -/
@[simp] lemma mem_triProjS3 {P : Finset TriTile} {c : ℤ} :
    c ∈ triProjS3 P ↔ ∃ t ∈ P, t.s3 = c := Finset.mem_image

/-- Exposed horizontal boundary edges $(u, v) \in \partial P$ with $u.s_1 \ne v.s_1$. -/
def triHorizBoundary (P : Finset TriTile) : Finset (TriTile × TriTile) :=
  (polyiamondExposedBoundary P).filter fun e ↦ e.1.s1 ≠ e.2.s1

/-- Definitional unfolding of `Combinatorics.Grid.triHorizBoundary`. -/
lemma triHorizBoundary_def (P : Finset TriTile) :
    triHorizBoundary P = (polyiamondExposedBoundary P).filter fun e ↦ e.1.s1 ≠ e.2.s1 := rfl

/-- Membership characterization for `Combinatorics.Grid.triHorizBoundary`. -/
@[simp] lemma mem_triHorizBoundary {P : Finset TriTile} {e : TriTile × TriTile} :
    e ∈ triHorizBoundary P ↔ e ∈ polyiamondExposedBoundary P ∧ e.1.s1 ≠ e.2.s1 :=
  Finset.mem_filter

/-- Exposed `/`-diagonal boundary edges $(u, v) \in \partial P$ with $u.s_2 \ne v.s_2$. -/
def triSlashBoundary (P : Finset TriTile) : Finset (TriTile × TriTile) :=
  (polyiamondExposedBoundary P).filter fun e ↦ e.1.s2 ≠ e.2.s2

/-- Definitional unfolding of `Combinatorics.Grid.triSlashBoundary`. -/
lemma triSlashBoundary_def (P : Finset TriTile) :
    triSlashBoundary P = (polyiamondExposedBoundary P).filter fun e ↦ e.1.s2 ≠ e.2.s2 := rfl

/-- Membership characterization for `Combinatorics.Grid.triSlashBoundary`. -/
@[simp] lemma mem_triSlashBoundary {P : Finset TriTile} {e : TriTile × TriTile} :
    e ∈ triSlashBoundary P ↔ e ∈ polyiamondExposedBoundary P ∧ e.1.s2 ≠ e.2.s2 :=
  Finset.mem_filter

/-- Exposed `\`-diagonal boundary edges $(u, v) \in \partial P$ with $u.s_3 \ne v.s_3$. -/
def triBackslashBoundary (P : Finset TriTile) : Finset (TriTile × TriTile) :=
  (polyiamondExposedBoundary P).filter fun e ↦ e.1.s3 ≠ e.2.s3

/-- Definitional unfolding of `Combinatorics.Grid.triBackslashBoundary`. -/
lemma triBackslashBoundary_def (P : Finset TriTile) :
    triBackslashBoundary P =
      (polyiamondExposedBoundary P).filter fun e ↦ e.1.s3 ≠ e.2.s3 := rfl

/-- Membership characterization for `Combinatorics.Grid.triBackslashBoundary`. -/
@[simp] lemma mem_triBackslashBoundary {P : Finset TriTile} {e : TriTile × TriTile} :
    e ∈ triBackslashBoundary P ↔ e ∈ polyiamondExposedBoundary P ∧ e.1.s3 ≠ e.2.s3 :=
  Finset.mem_filter

private lemma adj_coord_diff {u v : TriTile} (h : triTileGraph.Adj u v) :
    (u.s1 ≠ v.s1 ∧ u.s2 = v.s2 ∧ u.s3 = v.s3) ∨
    (u.s1 = v.s1 ∧ u.s2 ≠ v.s2 ∧ u.s3 = v.s3) ∨
    (u.s1 = v.s1 ∧ u.s2 = v.s2 ∧ u.s3 ≠ v.s3) := by
  rw [triTileGraph_adj_iff_coords] at h
  rcases h with ⟨_, _, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ |
      ⟨_, _, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;>
    first | exact Or.inl ⟨by omega, h2.symm, h3.symm⟩ |
      exact Or.inr (Or.inl ⟨h1.symm, by omega, h3.symm⟩) |
      exact Or.inr (Or.inr ⟨h1.symm, h2.symm, by omega⟩)

/-- The perimeter of $P$ equals the sum of the cardinalities of its three directional
boundaries. -/
theorem polyiamondPerimeter_eq_triBoundaries (P : Finset TriTile) :
    polyiamondPerimeter P =
      (triHorizBoundary P).card + (triSlashBoundary P).card + (triBackslashBoundary P).card := by
  have hd12 : Disjoint (triHorizBoundary P) (triSlashBoundary P) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨he, _⟩ := mem_triHorizBoundary.mp h1; obtain ⟨_, _⟩ := mem_triSlashBoundary.mp h2
      rcases adj_coord_diff (mem_polyiamondExposedBoundary.mp he).2.2 with
        ⟨_, heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ <;> contradiction
  have hd123 : Disjoint (triHorizBoundary P ∪ triSlashBoundary P) (triBackslashBoundary P) :=
    Finset.disjoint_left.mpr fun e h12 h3 ↦ by
      obtain ⟨he, _⟩ := mem_triBackslashBoundary.mp h3
      have hd := adj_coord_diff (mem_polyiamondExposedBoundary.mp he).2.2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨_, _⟩ := mem_triHorizBoundary.mp h1
        rcases hd with ⟨_, _, heq⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ <;> contradiction
      · obtain ⟨_, _⟩ := mem_triSlashBoundary.mp h2
        rcases hd with ⟨_, heq, _⟩ | ⟨_, _, heq⟩ | ⟨_, heq, _⟩ <;> contradiction
  have hunion : polyiamondExposedBoundary P =
      triHorizBoundary P ∪ triSlashBoundary P ∪ triBackslashBoundary P := by
    ext e; simp only [Finset.mem_union, mem_triHorizBoundary, mem_triSlashBoundary,
      mem_triBackslashBoundary]
    refine ⟨fun he ↦ ?_, fun h ↦ by rcases h with (⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩ <;> exact he⟩
    rcases adj_coord_diff (mem_polyiamondExposedBoundary.mp he).2.2 with
      ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact Or.inl (Or.inl ⟨he, h1⟩)
    · exact Or.inl (Or.inr ⟨he, h2⟩)
    · exact Or.inr ⟨he, h3⟩
  rw [polyiamondPerimeter_def, hunion, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]

private def s1Rank (t : TriTile) : ℤ := 2 * t.s2 + if t.isUp then 1 else 0

private def s1LeftNb (t : TriTile) : TriTile :=
  if t.isUp then ⟨t.s1, t.s2, false⟩ else ⟨t.s1, t.s2 - 1, true⟩

private def s1RightNb (t : TriTile) : TriTile :=
  if t.isUp then ⟨t.s1, t.s2 + 1, false⟩ else ⟨t.s1, t.s2, true⟩

private lemma s1Rank_s1LeftNb (t : TriTile) : s1Rank (s1LeftNb t) = s1Rank t - 1 := by
  cases t with | mk a b u => cases u <;> simp [s1Rank, s1LeftNb]; omega

private lemma s1Rank_s1RightNb (t : TriTile) : s1Rank (s1RightNb t) = s1Rank t + 1 := by
  cases t with | mk a b u => cases u <;> simp [s1Rank, s1RightNb]; omega

private lemma s1LeftNb_s1 (t : TriTile) : (s1LeftNb t).s1 = t.s1 := by
  cases t with | mk a b u => cases u <;> rfl

private lemma s1RightNb_s1 (t : TriTile) : (s1RightNb t).s1 = t.s1 := by
  cases t with | mk a b u => cases u <;> rfl

private lemma adj_s1LeftNb (t : TriTile) : triTileGraph.Adj t (s1LeftNb t) := by
  cases t with | mk a b u => cases u <;> simp [s1LeftNb]

private lemma adj_s1RightNb (t : TriTile) : triTileGraph.Adj t (s1RightNb t) := by
  cases t with | mk a b u => cases u <;> simp [s1RightNb]

/-- Horizontal strip projection lower bound:
$2 |S_1(P)| \le |\partial_/ P| + |\partial_\backslash P|$. -/
theorem two_mul_card_triProjS1_le (P : Finset TriTile) :
    2 * (triProjS1 P).card ≤ (triSlashBoundary P).card + (triBackslashBoundary P).card := by
  let B : Finset (TriTile × TriTile) := triSlashBoundary P ∪ triBackslashBoundary P
  have hBcard : B.card = (triSlashBoundary P).card + (triBackslashBoundary P).card := by
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_)
    obtain ⟨he, _⟩ := mem_triSlashBoundary.mp h1; obtain ⟨_, _⟩ := mem_triBackslashBoundary.mp h2
    rcases adj_coord_diff (mem_polyiamondExposedBoundary.mp he).2.2 with
      ⟨_, heq, _⟩ | ⟨_, _, heq⟩ | ⟨_, heq, _⟩ <;> contradiction
  rw [← hBcard]
  have hfib : B = (triProjS1 P).biUnion fun c ↦ B.filter fun e ↦ e.1.s1 = c := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_triProjS1]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
    have heP := (Finset.mem_union.mp he).elim (fun h ↦ (mem_triSlashBoundary.mp h).1)
      fun h ↦ (mem_triBackslashBoundary.mp h).1
    exact ⟨e.1.s1, ⟨e.1, (mem_polyiamondExposedBoundary.mp heP).1, rfl⟩, he, rfl⟩
  have hdisj : (triProjS1 P : Set ℤ).PairwiseDisjoint fun c ↦ B.filter fun e ↦ e.1.s1 = c :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfib, Finset.card_biUnion hdisj]
  have hstrip : ∀ c ∈ triProjS1 P, 2 ≤ (B.filter fun e ↦ e.1.s1 = c).card := by
    intro c hc; obtain ⟨t₀, ht₀P, ht₀c⟩ := mem_triProjS1.mp hc
    set Rc := (P.filter fun t ↦ t.s1 = c).image s1Rank
    have hRc : Rc.Nonempty :=
      ⟨s1Rank t₀, Finset.mem_image_of_mem s1Rank (Finset.mem_filter.mpr ⟨ht₀P, ht₀c⟩)⟩
    obtain ⟨tmin, htm, hrm⟩ := Finset.mem_image.mp (Finset.min'_mem Rc hRc)
    obtain ⟨tmax, htM, hrM⟩ := Finset.mem_image.mp (Finset.max'_mem Rc hRc)
    obtain ⟨htmP, htmc⟩ := Finset.mem_filter.mp htm
    obtain ⟨htMP, htMc⟩ := Finset.mem_filter.mp htM
    have hL_out : s1LeftNb tmin ∉ P := fun hm ↦ by
      have := Finset.min'_le Rc _ (Finset.mem_image_of_mem s1Rank
        (Finset.mem_filter.mpr ⟨hm, (s1LeftNb_s1 tmin).trans htmc⟩))
      linarith [s1Rank_s1LeftNb tmin, hrm]
    have hR_out : s1RightNb tmax ∉ P := fun hm ↦ by
      have := Finset.le_max' Rc _ (Finset.mem_image_of_mem s1Rank
        (Finset.mem_filter.mpr ⟨hm, (s1RightNb_s1 tmax).trans htMc⟩))
      linarith [s1Rank_s1RightNb tmax, hrM]
    have hmem_B : ∀ {u v : TriTile}, u ∈ P → v ∉ P → triTileGraph.Adj u v →
        u.s1 = c → v.s1 = c → (u, v) ∈ B.filter fun e ↦ e.1.s1 = c := by
      intro u v hu hv hadj h1 h2
      have heP : (u, v) ∈ polyiamondExposedBoundary P :=
        mem_polyiamondExposedBoundary.mpr ⟨hu, hv, hadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, h1⟩
      rcases adj_coord_diff hadj with ⟨d1, _⟩ | ⟨_, d2, _⟩ | ⟨_, _, d3⟩
      · exact absurd (h1.trans h2.symm) d1
      · exact Or.inl (mem_triSlashBoundary.mpr ⟨heP, d2⟩)
      · exact Or.inr (mem_triBackslashBoundary.mpr ⟨heP, d3⟩)
    let eL : TriTile × TriTile := (tmin, s1LeftNb tmin)
    let eR : TriTile × TriTile := (tmax, s1RightNb tmax)
    have heL := hmem_B htmP hL_out (adj_s1LeftNb tmin) htmc ((s1LeftNb_s1 tmin).trans htmc)
    have heR := hmem_B htMP hR_out (adj_s1RightNb tmax) htMc ((s1RightNb_s1 tmax).trans htMc)
    have hne : eL ≠ eR := fun heq ↦ by
      have h2 := congrArg (fun e : TriTile × TriTile ↦ s1Rank e.2) heq
      dsimp only [eL, eR] at h2
      have := Finset.min'_le Rc _ (Finset.max'_mem Rc hRc)
      linarith [s1Rank_s1LeftNb tmin, s1Rank_s1RightNb tmax, hrm, hrM]
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he
      exacts [heL, (Finset.mem_singleton.mp he) ▸ heR])
  calc 2 * (triProjS1 P).card = ∑ _ ∈ triProjS1 P, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ triProjS1 P, (B.filter fun e ↦ e.1.s1 = c).card := Finset.sum_le_sum hstrip

private lemma card_triProjS1_rot60 (P : Finset TriTile) :
    (triProjS1 (P.map triTileRot60Iso.toEquiv.toEmbedding)).card = (triProjS2 P).card := by
  congr 1; ext c; simp only [mem_triProjS1, mem_triProjS2, Finset.mem_map,
    Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨_, ⟨t, h, rfl⟩, hc⟩ ↦ ⟨t, h, hc⟩, fun ⟨t, h, hc⟩ ↦ ⟨_, ⟨t, h, rfl⟩, hc⟩⟩

private lemma card_triProjS2_rot60 (P : Finset TriTile) :
    (triProjS2 (P.map triTileRot60Iso.toEquiv.toEmbedding)).card = (triProjS3 P).card := by
  congr 1; ext c; simp only [mem_triProjS2, mem_triProjS3, Finset.mem_map,
    Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨_, ⟨t, h, rfl⟩, hc⟩ ↦ ⟨t, h, hc⟩, fun ⟨t, h, hc⟩ ↦ ⟨_, ⟨t, h, rfl⟩, hc⟩⟩

private lemma card_boundary_filter_rot60_le (P : Finset TriTile)
    (p q : TriTile × TriTile → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ e : TriTile × TriTile, p (triTileRot60 e.1, triTileRot60 e.2) → q e) :
    ((polyiamondExposedBoundary (P.map triTileRot60Iso.toEquiv.toEmbedding)).filter p).card ≤
      ((polyiamondExposedBoundary P).filter q).card := by
  refine Finset.card_le_card_of_injOn
    (fun e ↦ (triTileRot60Iso.symm e.1, triTileRot60Iso.symm e.2))
    (fun e he ↦ ?_) fun _ _ _ _ h ↦ ?_
  · obtain ⟨heQ, hp⟩ := Finset.mem_filter.mp he
    obtain ⟨he1Q, he2Q, hadj⟩ := mem_polyiamondExposedBoundary.mp heQ
    refine Finset.mem_filter.mpr ⟨mem_polyiamondExposedBoundary.mpr ⟨?_, ?_,
      (triTileRot60Iso.symm.map_rel_iff).mpr hadj⟩, hpq _ ?_⟩
    · obtain ⟨u, huP, hu_eq⟩ := Finset.mem_map.mp he1Q
      have hu : triTileRot60Iso.symm e.1 = u := by
        rw [← hu_eq]; exact triTileRot60Iso.symm_apply_apply u
      change triTileRot60Iso.symm e.1 ∈ P; rwa [hu]
    · exact fun hm ↦ he2Q (Finset.mem_map.mpr ⟨_, hm, by
        rw [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
        exact triTileRot60Iso.apply_symm_apply _⟩)
    · rw [← triTileRot60Iso_apply, ← triTileRot60Iso_apply,
        triTileRot60Iso.apply_symm_apply, triTileRot60Iso.apply_symm_apply]; exact hp
  · exact Prod.ext (triTileRot60Iso.symm.injective (Prod.mk.inj h).1)
      (triTileRot60Iso.symm.injective (Prod.mk.inj h).2)

/-- `/`-diagonal strip projection lower bound:
$2 |S_2(P)| \le |\partial_H P| + |\partial_\backslash P|$. -/
theorem two_mul_card_triProjS2_le (P : Finset TriTile) :
    2 * (triProjS2 P).card ≤ (triHorizBoundary P).card + (triBackslashBoundary P).card := by
  have h1 := two_mul_card_triProjS1_le (P.map triTileRot60Iso.toEquiv.toEmbedding)
  have hs : (triSlashBoundary (P.map triTileRot60Iso.toEquiv.toEmbedding)).card ≤
      (triBackslashBoundary P).card :=
    card_boundary_filter_rot60_le P _ _ fun _ h ↦ by simpa using h
  have hb : (triBackslashBoundary (P.map triTileRot60Iso.toEquiv.toEmbedding)).card ≤
      (triHorizBoundary P).card :=
    card_boundary_filter_rot60_le P _ _ fun _ h ↦ by simp only [triTileRot60_s3] at h; omega
  rw [card_triProjS1_rot60] at h1; omega

/-- `\`-diagonal strip projection lower bound:
$2 |S_3(P)| \le |\partial_H P| + |\partial_/ P|$. -/
theorem two_mul_card_triProjS3_le (P : Finset TriTile) :
    2 * (triProjS3 P).card ≤ (triHorizBoundary P).card + (triSlashBoundary P).card := by
  have h2 := two_mul_card_triProjS2_le (P.map triTileRot60Iso.toEquiv.toEmbedding)
  have hh : (triHorizBoundary (P.map triTileRot60Iso.toEquiv.toEmbedding)).card ≤
      (triSlashBoundary P).card :=
    card_boundary_filter_rot60_le P _ _ fun _ h ↦ by simpa using h
  have hb : (triBackslashBoundary (P.map triTileRot60Iso.toEquiv.toEmbedding)).card ≤
      (triHorizBoundary P).card :=
    card_boundary_filter_rot60_le P _ _ fun _ h ↦ by simp only [triTileRot60_s3] at h; omega
  rw [card_triProjS2_rot60] at h2; omega

/-- **Three-direction strip projection bound**:
$|S_1(P)| + |S_2(P)| + |S_3(P)| \le p(P)$. -/
theorem card_triProj_sum_le_polyiamondPerimeter (P : Finset TriTile) :
    (triProjS1 P).card + (triProjS2 P).card + (triProjS3 P).card ≤ polyiamondPerimeter P := by
  have h1 := two_mul_card_triProjS1_le P; have h2 := two_mul_card_triProjS2_le P
  have h3 := two_mul_card_triProjS3_le P; have hp := polyiamondPerimeter_eq_triBoundaries P
  omega

end StripProjectionBounds

section TripleSumShellPeeling

/-- Triples $(x, y, z) \in X \times Y \times Z$ satisfying $x + y + z \in \{0, -1\}$. -/
def tripleSumSet (X Y Z : Finset ℤ) : Finset ((ℤ × ℤ) × ℤ) :=
  ((X ×ˢ Y) ×ˢ Z).filter fun p ↦ p.1.1 + p.1.2 + p.2 = 0 ∨ p.1.1 + p.1.2 + p.2 = -1

/-- Definitional unfolding of `Combinatorics.Grid.tripleSumSet`. -/
lemma tripleSumSet_def (X Y Z : Finset ℤ) :
    tripleSumSet X Y Z =
      ((X ×ˢ Y) ×ˢ Z).filter fun p ↦ p.1.1 + p.1.2 + p.2 = 0 ∨ p.1.1 + p.1.2 + p.2 = -1 := rfl

/-- Membership characterization for `Combinatorics.Grid.tripleSumSet`. -/
@[simp] lemma mem_tripleSumSet {X Y Z : Finset ℤ} {p : (ℤ × ℤ) × ℤ} :
    p ∈ tripleSumSet X Y Z ↔
      p.1.1 ∈ X ∧ p.1.2 ∈ Y ∧ p.2 ∈ Z ∧
        (p.1.1 + p.1.2 + p.2 = 0 ∨ p.1.1 + p.1.2 + p.2 = -1) := by
  simp only [tripleSumSet_def, Finset.mem_filter, Finset.mem_product, and_assoc]

private def tripleSumZero (X Y Z : Finset ℤ) : Finset ((ℤ × ℤ) × ℤ) :=
  ((X ×ˢ Y) ×ˢ Z).filter fun p ↦ p.1.1 + p.1.2 + p.2 = 0

private def tripleSumNegOne (X Y Z : Finset ℤ) : Finset ((ℤ × ℤ) × ℤ) :=
  ((X ×ˢ Y) ×ˢ Z).filter fun p ↦ p.1.1 + p.1.2 + p.2 = -1

private lemma card_tripleSumSet_eq_add (X Y Z : Finset ℤ) :
    (tripleSumSet X Y Z).card = (tripleSumZero X Y Z).card + (tripleSumNegOne X Y Z).card := by
  rw [show tripleSumSet X Y Z = tripleSumZero X Y Z ∪ tripleSumNegOne X Y Z by
      ext p; simp only [tripleSumSet_def, tripleSumZero, tripleSumNegOne, Finset.mem_union,
        Finset.mem_filter]; tauto,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [tripleSumZero, tripleSumNegOne, Finset.mem_filter] at h1 h2; omega)]

private lemma min'_lt_max'_of_two_le {S : Finset ℤ} (hS : 2 ≤ S.card)
    (hSn : S.Nonempty := Finset.card_pos.mp (by omega)) : S.min' hSn < S.max' hSn := by
  rcases lt_or_eq_of_le (Finset.min'_le S _ (Finset.max'_mem S hSn)) with hlt | heq
  · exact hlt
  · exfalso
    have hsub : S ⊆ {S.min' hSn} := fun x hx ↦ Finset.mem_singleton.mpr (by
      have := Finset.min'_le S x hx; have := Finset.le_max' S x hx; omega)
    have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le; omega

private def peelSet (S : Finset ℤ) : Finset ℤ :=
  if h : S.Nonempty then (S.erase (S.min' h)).erase (S.max' h) else ∅

private lemma mem_peelSet {S : Finset ℤ} (hSn : S.Nonempty) {x : ℤ} :
    x ∈ peelSet S ↔ x ∈ S ∧ x ≠ S.min' hSn ∧ x ≠ S.max' hSn := by
  simp only [peelSet, hSn, ↓reduceDIte, Finset.mem_erase]; tauto

private lemma peelSet_card {S : Finset ℤ} (hS : 2 ≤ S.card) : (peelSet S).card = S.card - 2 := by
  have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
  have hne : S.min' hSn ≠ S.max' hSn := ne_of_lt (min'_lt_max'_of_two_le hS hSn)
  simp only [peelSet, hSn, ↓reduceDIte]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.max'_mem S hSn⟩),
    Finset.card_erase_of_mem (Finset.min'_mem S hSn)]; omega

private lemma peelSet_image_add_one {S : Finset ℤ} (hSn : S.Nonempty) :
    peelSet (S.image (fun z : ℤ ↦ z + 1)) = (peelSet S).image (fun z : ℤ ↦ z + 1) := by
  have hS1n : (S.image (fun z : ℤ ↦ z + 1)).Nonempty := hSn.image _
  have hmin : (S.image (fun z : ℤ ↦ z + 1)).min' hS1n = S.min' hSn + 1 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem S hSn))) (by
      obtain ⟨z, hz, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ hS1n)
      have := Finset.min'_le S z hz; omega)
  have hmax : (S.image (fun z : ℤ ↦ z + 1)).max' hS1n = S.max' hSn + 1 :=
    le_antisymm (by obtain ⟨z, hz, _⟩ := Finset.mem_image.mp (Finset.max'_mem _ hS1n)
                    have := Finset.le_max' S z hz; omega)
      (Finset.le_max' (S.image fun z : ℤ ↦ z + 1) _
        (Finset.mem_image_of_mem _ (Finset.max'_mem S hSn)))
  ext w; simp only [mem_peelSet hS1n, mem_peelSet hSn, Finset.mem_image, hmin, hmax]
  exact ⟨fun ⟨⟨z, hz, h⟩, _⟩ ↦ ⟨z, ⟨hz, by omega, by omega⟩, h⟩,
    fun ⟨z, ⟨hz, _⟩, h⟩ ↦ ⟨⟨z, hz, h⟩, by omega, by omega⟩⟩

private lemma card_tripleSumZero_edge_le {X Y Z : Finset ℤ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty) :
    ((tripleSumZero X Y Z).filter fun p ↦
      (p.1.1 = X.min' hX ∨ p.1.2 = Y.max' hY) ∧ p.2 ≠ Z.max' hZ).card ≤ Z.card - 1 := by
  let U := (tripleSumZero X Y Z).filter fun p ↦
    (p.1.1 = X.min' hX ∨ p.1.2 = Y.max' hY) ∧ p.2 ≠ Z.max' hZ
  have hinj : Set.InjOn (fun p : (ℤ × ℤ) × ℤ ↦ p.2) U := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    simp only [U, tripleSumZero, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have := Finset.min'_le X p₁.1.1 hp₁.1.1.1.1; have := Finset.min'_le X p₂.1.1 hp₂.1.1.1.1
    have := Finset.le_max' Y p₁.1.2 hp₁.1.1.1.2; have := Finset.le_max' Y p₂.1.2 hp₂.1.1.1.2
    rcases hp₁.2.1 with _ | _ <;> rcases hp₂.2.1 with _ | _ <;> (ext <;> dsimp at heq ⊢ <;> omega)
  calc U.card = (U.image fun p ↦ p.2).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Z.erase (Z.max' hZ)).card := Finset.card_le_card fun z hz ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        simp only [U, tripleSumZero, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_erase.mpr ⟨hp.2.2, hp.1.1.2⟩
    _ = Z.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem Z hZ)

private lemma card_tripleSumZero_peel {X Y Z : Finset ℤ} (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
    (hZ : 2 ≤ Z.card) :
    (tripleSumZero X Y Z).card ≤
      (tripleSumZero (peelSet X) (peelSet Y) (peelSet Z)).card +
        (X.card + Y.card + Z.card - 3) := by
  have hXn : X.Nonempty := Finset.card_pos.mp (by omega)
  have hYn : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hZn : Z.Nonempty := Finset.card_pos.mp (by omega)
  set xm := X.min' hXn; set xM := X.max' hXn; set ym := Y.min' hYn
  set yM := Y.max' hYn; set zm := Z.min' hZn; set zM := Z.max' hZn
  let shell := (tripleSumZero X Y Z).filter fun p ↦
    p.1.1 = xm ∨ p.1.1 = xM ∨ p.1.2 = ym ∨ p.1.2 = yM ∨ p.2 = zm ∨ p.2 = zM
  have hsplit : tripleSumZero X Y Z =
      tripleSumZero (peelSet X) (peelSet Y) (peelSet Z) ∪ shell := by
    ext p; simp only [tripleSumZero, shell, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      mem_peelSet hXn, mem_peelSet hYn, mem_peelSet hZn]; tauto
  have hle_sum := (Finset.card_le_card hsplit.le).trans (Finset.card_union_le _ _)
  suffices hshell : shell.card ≤ X.card + Y.card + Z.card - 3 by omega
  by_cases htop : ((xM, yM), zM) ∈ tripleSumZero X Y Z
  · simp only [tripleSumZero, Finset.mem_filter] at htop
    have hsub : shell ⊆ {((xM, yM), zM)} := fun p hp ↦ by
      simp only [shell, tripleSumZero, Finset.mem_filter, Finset.mem_product] at hp
      have := Finset.le_max' X p.1.1 hp.1.1.1.1; have := Finset.le_max' Y p.1.2 hp.1.1.1.2
      have := Finset.le_max' Z p.2 hp.1.1.2; rw [Finset.mem_singleton]; ext <;> dsimp <;> omega
    exact (Finset.card_le_card hsub).trans (by simp; omega)
  · have htop_ne : xM + yM + zM ≠ 0 := fun h ↦ htop (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.max'_mem X hXn, Finset.max'_mem Y hYn⟩, Finset.max'_mem Z hZn⟩, h⟩)
    let U1 := (tripleSumZero X Y Z).filter fun p ↦ (p.1.1 = xm ∨ p.1.2 = yM) ∧ p.2 ≠ zM
    let U2 := (tripleSumZero X Y Z).filter fun p ↦ (p.1.2 = ym ∨ p.2 = zM) ∧ p.1.1 ≠ xM
    let U3 := (tripleSumZero X Y Z).filter fun p ↦ (p.2 = zm ∨ p.1.1 = xM) ∧ p.1.2 ≠ yM
    have hcov : shell ⊆ U1 ∪ U2 ∪ U3 := fun p hp ↦ by
      simp only [shell, U1, U2, U3, tripleSumZero, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product] at hp ⊢
      rcases hp with ⟨h0, hc⟩
      by_cases hzM : p.2 = zM
      · by_cases hxM : p.1.1 = xM
        · exact Or.inr ⟨h0, Or.inr hxM, fun h ↦ htop_ne (by omega)⟩
        · exact Or.inl (Or.inr ⟨h0, Or.inr hzM, hxM⟩)
      · by_cases h1 : p.1.1 = xm ∨ p.1.2 = yM
        · exact Or.inl (Or.inl ⟨h0, h1, hzM⟩)
        · by_cases h3 : p.2 = zm ∨ p.1.1 = xM
          · exact Or.inr ⟨h0, h3, fun h ↦ h1 (Or.inr h)⟩
          · exact Or.inl (Or.inr ⟨h0, Or.inl (by tauto), fun h ↦ h3 (Or.inr h)⟩)
    have hU1 : U1.card ≤ Z.card - 1 := card_tripleSumZero_edge_le hXn hYn hZn
    have hU2 : U2.card ≤ X.card - 1 := (Finset.card_le_card_of_injOn
      (fun p ↦ ((p.1.2, p.2), p.1.1)) (fun p hp ↦ by
        simp only [U2, tripleSumZero, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨⟨hp.1.1.1.2, hp.1.1.2⟩, hp.1.1.1.1⟩, by omega⟩, hp.2⟩)
      fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega).trans
        (card_tripleSumZero_edge_le hYn hZn hXn)
    have hU3 : U3.card ≤ Y.card - 1 := (Finset.card_le_card_of_injOn
      (fun p ↦ ((p.2, p.1.1), p.1.2)) (fun p hp ↦ by
        simp only [U3, tripleSumZero, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨⟨hp.1.1.2, hp.1.1.1.1⟩, hp.1.1.1.2⟩, by omega⟩, hp.2⟩)
      fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega).trans
        (card_tripleSumZero_edge_le hZn hXn hYn)
    have := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    omega

private lemma card_tripleSumNegOne_eq_shift (X Y Z : Finset ℤ) :
    (tripleSumNegOne X Y Z).card = (tripleSumZero X Y (Z.image (fun z : ℤ ↦ z + 1))).card := by
  refine Finset.card_bij (fun p _ ↦ ((p.1.1, p.1.2), p.2 + 1)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega) fun ⟨⟨x, y⟩, w⟩ hw ↦ ?_
  · simp only [tripleSumNegOne, tripleSumZero, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hp ⊢
    exact ⟨⟨hp.1.1, ⟨p.2, hp.1.2, rfl⟩⟩, by omega⟩
  · simp only [tripleSumZero, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hw
    rcases hw with ⟨⟨⟨hx, hy⟩, z, hz, rfl⟩, hsum⟩
    exact ⟨((x, y), z), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hz⟩,
        show x + y + z = -1 by omega⟩, rfl⟩

private lemma card_tripleSumNegOne_peel {X Y Z : Finset ℤ} (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
    (hZ : 2 ≤ Z.card) :
    (tripleSumNegOne X Y Z).card ≤
      (tripleSumNegOne (peelSet X) (peelSet Y) (peelSet Z)).card +
        (X.card + Y.card + Z.card - 3) := by
  have hZn : Z.Nonempty := Finset.card_pos.mp (by omega)
  have hZc : (Z.image (fun z : ℤ ↦ z + 1)).card = Z.card :=
    Finset.card_image_of_injective Z (fun _ _ h ↦ by omega)
  have hpeel := card_tripleSumZero_peel hX hY (by omega : 2 ≤ (Z.image (fun z : ℤ ↦ z + 1)).card)
  rw [card_tripleSumNegOne_eq_shift, card_tripleSumNegOne_eq_shift,
    ← peelSet_image_add_one hZn, ← hZc]
  exact hpeel

private lemma card_tripleSumZero_le_of_card_one {X Y Z : Finset ℤ} (hX : X.card = 1) :
    (tripleSumZero X Y Z).card ≤ Y.card ∧ (tripleSumZero X Y Z).card ≤ Z.card := by
  obtain ⟨x0, rfl⟩ := Finset.card_eq_one.mp hX
  refine ⟨?_, ?_⟩
  · refine Finset.card_le_card_of_injOn (fun p ↦ p.1.2)
      (fun p hp ↦ by
        simp only [tripleSumZero, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1.2)
      fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [tripleSumZero, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton] at hp₁ hp₂
        ext <;> dsimp only at h ⊢ <;> omega
  · refine Finset.card_le_card_of_injOn (fun p ↦ p.2)
      (fun p hp ↦ by
        simp only [tripleSumZero, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.2)
      fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [tripleSumZero, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton] at hp₁ hp₂
        ext <;> dsimp only at h ⊢ <;> omega

private lemma six_mul_card_tripleSum_le_of_card_le_one (X Y Z : Finset ℤ) (hX : X.card ≤ 1) :
    6 * (tripleSumSet X Y Z).card ≤ (X.card + Y.card + Z.card) ^ 2 := by
  by_cases h0 : X.card = 0 ∨ Y.card = 0 ∨ Z.card = 0
  · rcases h0 with h | h | h <;> (obtain rfl := Finset.card_eq_zero.mp h; simp [tripleSumSet_def])
  have hX1 : X.card = 1 := by omega
  have := Nat.one_le_iff_ne_zero.mpr (by tauto : Y.card ≠ 0)
  have := Nat.one_le_iff_ne_zero.mpr (by tauto : Z.card ≠ 0)
  rw [card_tripleSumSet_eq_add]
  have ⟨h0y, h0z⟩ := card_tripleSumZero_le_of_card_one (Y := Y) (Z := Z) hX1
  have ⟨h1y, h1z⟩ := card_tripleSumZero_le_of_card_one (Y := Y)
    (Z := Z.image (fun z : ℤ ↦ z + 1)) hX1
  rw [← card_tripleSumNegOne_eq_shift] at h1y h1z
  rw [Finset.card_image_of_injective _ (fun _ _ e ↦ by omega)] at h1z
  rcases lt_or_ge Y.card 2 with hYs | _ <;> rcases lt_or_ge Z.card 2 with hZs | _
  · have hc : (tripleSumSet X Y Z).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by simp [Finset.card_product, hX1, show Y.card = 1 by omega, show Z.card = 1 by omega])
    rw [card_tripleSumSet_eq_add] at hc
    rw [hX1, show Y.card = 1 by omega, show Z.card = 1 by omega]; nlinarith
  · rw [hX1, show Y.card = 1 by omega]; nlinarith
  · rw [hX1, show Z.card = 1 by omega]; nlinarith
  · rw [hX1]; nlinarith

private lemma card_tripleSumSet_cycle (X Y Z : Finset ℤ) :
    (tripleSumSet X Y Z).card = (tripleSumSet Y Z X).card := by
  refine Finset.card_bij (fun p _ ↦ ((p.1.2, p.2), p.1.1))
    (fun p hp ↦ by simp only [mem_tripleSumSet] at hp ⊢; exact ⟨hp.2.1, hp.2.2.1, hp.1, by omega⟩)
    (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega) fun ⟨⟨y, z⟩, x⟩ h ↦ ?_
  rcases mem_tripleSumSet.mp h with ⟨hy, hz, hx, hsum⟩; dsimp only at hsum
  refine ⟨((x, y), z), mem_tripleSumSet.mpr ⟨hx, hy, hz, ?_⟩, rfl⟩
  dsimp only; rcases hsum with h0 | h1 <;> [left; right] <;> omega

/-- **Triple-sum shell-peeling inequality**: for any finite integer sets
$X, Y, Z \subset \mathbb{Z}$, $6 |T(X, Y, Z)| \le (|X| + |Y| + |Z|)^2$. -/
theorem six_mul_card_tripleSum_le (X Y Z : Finset ℤ) :
    6 * (tripleSumSet X Y Z).card ≤ (X.card + Y.card + Z.card) ^ 2 := by
  suffices h : ∀ s : ℕ, ∀ X Y Z : Finset ℤ, X.card + Y.card + Z.card = s →
      6 * (tripleSumSet X Y Z).card ≤ (X.card + Y.card + Z.card) ^ 2 from h _ X Y Z rfl
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro X Y Z hs
    by_cases hX1 : X.card ≤ 1
    · exact six_mul_card_tripleSum_le_of_card_le_one X Y Z hX1
    by_cases hY1 : Y.card ≤ 1
    · rw [card_tripleSumSet_cycle]
      have := six_mul_card_tripleSum_le_of_card_le_one Y Z X hY1; nlinarith
    by_cases hZ1 : Z.card ≤ 1
    · rw [card_tripleSumSet_cycle, card_tripleSumSet_cycle]
      have := six_mul_card_tripleSum_le_of_card_le_one Z X Y hZ1; nlinarith
    have ⟨hX2, hY2, hZ2⟩ : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card := by omega
    have := peelSet_card hX2; have := peelSet_card hY2; have := peelSet_card hZ2
    have ih_sub := ih (s - 6) (by omega) (peelSet X) (peelSet Y) (peelSet Z) (by omega)
    have := card_tripleSumZero_peel hX2 hY2 hZ2; have := card_tripleSumNegOne_peel hX2 hY2 hZ2
    rw [card_tripleSumSet_eq_add] at ih_sub ⊢
    have hcalc : ((peelSet X).card + (peelSet Y).card + (peelSet Z).card) ^ 2 +
        12 * (X.card + Y.card + Z.card - 3) = (X.card + Y.card + Z.card) ^ 2 := by
      have h6 : (peelSet X).card + (peelSet Y).card + (peelSet Z).card + 6 =
          X.card + Y.card + Z.card := by omega
      zify [show 3 ≤ X.card + Y.card + Z.card by omega] at h6 ⊢; nlinarith
    nlinarith

/-- **Quadratic perimeter lower bound**: $6 |P| \le p(P)^2$ for every finite tile set $P$. -/
theorem six_mul_card_le_polyiamondPerimeter_sq (P : Finset TriTile) :
    6 * P.card ≤ (polyiamondPerimeter P) ^ 2 := by
  let X := triProjS1 P; let Y := (triProjS2 P).image Neg.neg; let Z := triProjS3 P
  have hYcard : Y.card = (triProjS2 P).card := Finset.card_image_of_injective _ neg_injective
  have hinj : P.card ≤ (tripleSumSet X Y Z).card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ ((t.s1, -t.s2), t.s3)) (fun t ht ↦ ?_) ?_
    · simp only [X, Y, Z, Finset.mem_coe, mem_tripleSumSet, mem_triProjS1, Finset.mem_image,
        mem_triProjS2, mem_triProjS3]
      refine ⟨⟨t, ht, rfl⟩, ⟨t.s2, ⟨t, ht, rfl⟩, rfl⟩, ⟨t, ht, rfl⟩, ?_⟩
      cases t with | mk a b u => cases u <;> simp [TriTile.s3_up, TriTile.s3_down] <;> omega
    · rintro ⟨a1, b1, u1⟩ _ ⟨a2, b2, u2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have hs1 : a1 = a2 := heq.1.1
      have hs2 : b1 = b2 := neg_injective heq.1.2
      have hs3 := heq.2
      cases u1 <;> cases u2 <;> simp only [TriTile.s3_up, TriTile.s3_down] at hs3 <;>
        first | exact TriTile.ext hs1 hs2 rfl | omega
  have hsum_le : X.card + Y.card + Z.card ≤ polyiamondPerimeter P := by
    rw [hYcard]; exact card_triProj_sum_le_polyiamondPerimeter P
  calc 6 * P.card ≤ 6 * (tripleSumSet X Y Z).card := Nat.mul_le_mul_left 6 hinj
    _ ≤ (X.card + Y.card + Z.card) ^ 2 := six_mul_card_tripleSum_le X Y Z
    _ ≤ (polyiamondPerimeter P) ^ 2 := Nat.pow_le_pow_left hsum_le 2

/-- **Harary–Harborth Perimeter Lower Bound**: $p_{\min}(|P|) \le p(P)$ for every finite
triangular-lattice tile configuration $P$. -/
theorem polyiamondMinPerimeter_le_polyiamondPerimeter (P : Finset TriTile) :
    polyiamondMinPerimeter P.card ≤ polyiamondPerimeter P := by
  have hhand := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter P
  let m := 2 * P.card - polyiamondInternalEdges P
  have hm_eq : (polyiamondPerimeter P : ℝ) + (P.card : ℝ) = 2 * (m : ℝ) := by
    exact_mod_cast (by dsimp only [m]; omega : polyiamondPerimeter P + P.card = 2 * m)
  have h6 : 6 * (P.card : ℝ) ≤ (polyiamondPerimeter P : ℝ) ^ 2 := by
    exact_mod_cast six_mul_card_le_polyiamondPerimeter_sq P
  have hp_ge : Real.sqrt (6 * (P.card : ℝ)) ≤ (polyiamondPerimeter P : ℝ) := by
    nlinarith [Real.sqrt_nonneg (6 * (P.card : ℝ)),
      Real.sq_sqrt (by positivity : 0 ≤ 6 * (P.card : ℝ)),
      (by positivity : (0 : ℝ) ≤ P.card)]
  have hceil := Nat.ceil_le.mpr (by linarith :
    ((P.card : ℝ) + Real.sqrt (6 * (P.card : ℝ))) / 2 ≤ (m : ℝ))
  rw [polyiamondMinPerimeter_def]; dsimp only [m] at hceil; omega

/-- Every nonempty tile configuration has perimeter at least $3$. -/
theorem three_le_polyiamondPerimeter {P : Finset TriTile} (hP : P.Nonempty) :
    3 ≤ polyiamondPerimeter P :=
  (three_le_polyiamondMinPerimeter (Finset.one_le_card.mpr hP)).trans
    (polyiamondMinPerimeter_le_polyiamondPerimeter P)

/-- Every tile configuration of at least $2$ tiles has perimeter at least $4$. -/
theorem four_le_polyiamondPerimeter {P : Finset TriTile} (hP : 2 ≤ P.card) :
    4 ≤ polyiamondPerimeter P :=
  (four_le_polyiamondMinPerimeter hP).trans (polyiamondMinPerimeter_le_polyiamondPerimeter P)

end TripleSumShellPeeling

section HexagonalSpiral

/-- The $j$-th tile ($0 \le j < 2k - 1$) along side $0$ ($s_1 = -k$) of the $k$-th hexagonal
layer $L_k$ ($k \ge 1$). -/
def side0Tile (k j : ℕ) : TriTile :=
  ⟨-(k : ℤ), -((k : ℤ) - 1) + ((j / 2 : ℕ) : ℤ), j % 2 = 1⟩

/-- Definitional unfolding of `Combinatorics.Grid.side0Tile`. -/
lemma side0Tile_def (k j : ℕ) :
    side0Tile k j = ⟨-(k : ℤ), -((k : ℤ) - 1) + ((j / 2 : ℕ) : ℤ), j % 2 = 1⟩ := rfl

/-- The $r$-th tile ($0 \le r < 12k - 6$) in the Hamiltonian cycle of the $k$-th hexagonal
layer $L_k$ ($k \ge 1$). -/
def hexLayerTile (k r : ℕ) : TriTile :=
  triTileRot60^[r / (2 * k - 1)] (side0Tile k (r % (2 * k - 1)))

/-- Definitional unfolding of `Combinatorics.Grid.hexLayerTile`. -/
lemma hexLayerTile_def (k r : ℕ) :
    hexLayerTile k r = triTileRot60^[r / (2 * k - 1)] (side0Tile k (r % (2 * k - 1))) := rfl

private lemma div_mod_succ_of_lt {r w : ℕ} (h : r % w + 1 < w) :
    (r + 1) / w = r / w ∧ (r + 1) % w = r % w + 1 := by
  have hr : r + 1 = w * (r / w) + (r % w + 1) := by linarith [Nat.div_add_mod r w]
  exact ⟨by rw [hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero],
    by rw [hr, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩

private lemma div_mod_succ_of_eq {r w : ℕ} (hw : 0 < w) (h : r % w + 1 = w) :
    (r + 1) / w = r / w + 1 ∧ (r + 1) % w = 0 := by
  have hr : r + 1 = w * (r / w + 1) := by linarith [Nat.div_add_mod r w]
  exact ⟨by rw [hr, Nat.mul_div_right _ hw], by rw [hr, Nat.mul_mod_right]⟩

private lemma div_mod_pred_of_pos {r w : ℕ} (hw : 0 < w) (h : 0 < r % w) :
    (r - 1) / w = r / w ∧ (r - 1) % w = r % w - 1 := by
  have hlt : r % w - 1 < w := by have := Nat.mod_lt r hw; omega
  have hr : r - 1 = w * (r / w) + (r % w - 1) := by have := Nat.div_add_mod r w; omega
  exact ⟨by rw [hr, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt, add_zero],
    by rw [hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

private lemma div_mod_pred_of_zero {r w : ℕ} (hw : 0 < w) (hr : 0 < r) (h : r % w = 0) :
    (r - 1) / w = r / w - 1 ∧ (r - 1) % w = w - 1 := by
  have hdiv : 1 ≤ r / w := Nat.div_pos (Nat.le_of_dvd hr (Nat.dvd_of_mod_eq_zero h)) hw
  have hr1 : r - 1 = w * (r / w - 1) + (w - 1) := by
    have h1 := Nat.div_add_mod r w
    have h2 : w * (r / w - 1 + 1) = r := by rw [Nat.sub_add_cancel hdiv]; omega
    rw [mul_add, mul_one] at h2; omega
  exact ⟨by rw [hr1, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega : w - 1 < w), add_zero],
    by rw [hr1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : w - 1 < w)]⟩

private lemma side0Tile_mem_hexLayer {k j : ℕ} (hk : 1 ≤ k) (hj : j < 2 * k - 1) :
    side0Tile k j ∈ hexLayer k := by
  rw [hexLayer_def, Finset.mem_sdiff, mem_hexPolyiamond, mem_hexPolyiamond]
  simp only [side0Tile_def, TriTile.s3_def]
  exact ⟨by by_cases h : j % 2 = 1 <;> simp [h] <;> omega, by omega⟩

/-- Every tile `hexLayerTile k r` belongs to `hexLayer k`. -/
lemma hexLayerTile_mem_hexLayer {k r : ℕ} (hk : 1 ≤ k) :
    hexLayerTile k r ∈ hexLayer k := by
  rw [hexLayerTile_def, triTileRot60_iterate_mem_hexLayer]
  exact side0Tile_mem_hexLayer hk (Nat.mod_lt r (by omega))

private lemma side0Tile_injective (k : ℕ) : Function.Injective (side0Tile k) := by
  intro j₁ j₂ h; simp only [side0Tile_def, TriTile.mk.injEq, decide_eq_decide] at h; omega

private lemma side0Tile_ne_rot60_iterate {k j₁ j₂ s : ℕ} (hk : 1 ≤ k) (hj₁ : j₁ < 2 * k - 1)
    (hj₂ : j₂ < 2 * k - 1) (hs1 : 1 ≤ s) (hs5 : s ≤ 5) :
    side0Tile k j₁ ≠ triTileRot60^[s] (side0Tile k j₂) := by
  have h11 : (side0Tile k j₁).s1 = -(k : ℤ) := rfl
  have h21 : (side0Tile k j₂).s1 = -(k : ℤ) := rfl
  have h12 : -((k : ℤ) - 1) ≤ (side0Tile k j₁).s2 := by simp only [side0Tile_def]; omega
  have h22 : -((k : ℤ) - 1) ≤ (side0Tile k j₂).s2 := by simp only [side0Tile_def]; omega
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hd₁ : ((j₁ / 2 : ℕ) : ℤ) + 1 ≤ k := by
    exact_mod_cast Nat.div_lt_of_lt_mul (hj₁.trans_le (Nat.sub_le _ 1))
  have hd₂ : ((j₂ / 2 : ℕ) : ℤ) + 1 ≤ k := by
    exact_mod_cast Nat.div_lt_of_lt_mul (hj₂.trans_le (Nat.sub_le _ 1))
  have h13 : 0 ≤ (side0Tile k j₁).s3 := by
    simp only [side0Tile_def, TriTile.s3_def]; split_ifs <;> linarith [hd₁, hkz]
  have h23 : 0 ≤ (side0Tile k j₂).s3 := by
    simp only [side0Tile_def, TriTile.s3_def]; split_ifs <;> linarith [hd₂, hkz]
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
    rfl | rfl | rfl | rfl | rfl <;> intro h
  · have h := congrArg TriTile.s1 h; simp only [Function.iterate_one, triTileRot60_s1] at h; omega
  · have h := congrArg TriTile.s1 h; simp only [Function.iterate_succ_apply',
      Function.iterate_zero_apply, triTileRot60_s1, triTileRot60_s2] at h; omega
  · have h := congrArg TriTile.s1 h; simp only [Function.iterate_succ_apply',
      Function.iterate_zero_apply, triTileRot60_s1, triTileRot60_s2, triTileRot60_s3] at h; omega
  · have h := congrArg TriTile.s3 h; simp only [Function.iterate_succ_apply',
      Function.iterate_zero_apply, triTileRot60_s1, triTileRot60_s2, triTileRot60_s3] at h; omega
  · have h := congrArg TriTile.s2 h; simp only [Function.iterate_succ_apply',
      Function.iterate_zero_apply, triTileRot60_s1, triTileRot60_s2, triTileRot60_s3] at h; omega

/-- `hexLayerTile k` is injective on `Finset.range (12 * k - 6)`. -/
lemma hexLayerTile_injOn {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (hexLayerTile k) (Finset.range (12 * k - 6)) := by
  intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · exact (this hr₂ hr₁ heq.symm (by omega)).symm
  let w := 2 * k - 1; have hw : 1 ≤ w := by omega
  set s₁ := r₁ / w; set s₂ := r₂ / w
  have hs₂ : s₂ < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hsle : s₁ ≤ s₂ := Nat.div_le_div_right hle
  have hrot : triTileRot60^[s₁] (side0Tile k (r₁ % w)) =
      triTileRot60^[s₁ + (s₂ - s₁)] (side0Tile k (r₂ % w)) := by
    rw [Nat.add_sub_cancel' hsle]; exact heq
  rw [Function.iterate_add_apply] at hrot
  have hcancel := Function.Injective.iterate triTileRot60_injective s₁ hrot
  rcases eq_or_lt_of_le hsle with hseq | hslt
  · rw [hseq, Nat.sub_self, Function.iterate_zero_apply] at hcancel
    have hj := side0Tile_injective k hcancel
    rw [← Nat.div_add_mod r₁ w, ← Nat.div_add_mod r₂ w]
    change w * s₁ + _ = w * s₂ + _; rw [hseq, hj]
  · exact absurd hcancel (side0Tile_ne_rot60_iterate hk (Nat.mod_lt r₁ hw) (Nat.mod_lt r₂ hw)
      (Nat.sub_pos_of_lt hslt) ((Nat.sub_le s₂ s₁).trans (Nat.le_pred_of_lt hs₂)))

/-- The image of `Finset.range (12 * k - 6)` under `hexLayerTile k` equals `hexLayer k`. -/
theorem image_hexLayerTile_eq_hexLayer {k : ℕ} (hk : 1 ≤ k) :
    (Finset.range (12 * k - 6)).image (hexLayerTile k) = hexLayer k := by
  refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    exact hexLayerTile_mem_hexLayer hk
  · rw [Finset.card_image_of_injOn (hexLayerTile_injOn hk), Finset.card_range, card_hexLayer hk]

private lemma adj_side0Tile_succ {k j : ℕ} :
    triTileGraph.Adj (side0Tile k j) (side0Tile k (j + 1)) := by
  simp only [side0Tile_def, triTileGraph_adj, triTileNeighbors_def]
  by_cases hpar : j % 2 = 0
  · simp [show ¬ j % 2 = 1 by omega, show (j + 1) % 2 = 1 by omega,
      show (j + 1) / 2 = j / 2 by omega]
  · have h1 : j % 2 = 1 := by omega
    have h2 : ¬ (j + 1) % 2 = 1 := by omega
    have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
    simp only [h1, decide_true, ite_true, h2, decide_false, hdiv, Nat.cast_add, Nat.cast_one,
      Finset.mem_insert, Finset.mem_singleton]
    right; left; refine TriTile.ext rfl (by dsimp only; ring) rfl

private lemma adj_side0Tile_end_rot60 {k : ℕ} (hk : 1 ≤ k) :
    triTileGraph.Adj (side0Tile k (2 * k - 2)) (triTileRot60 (side0Tile k 0)) := by
  have h1 : side0Tile k (2 * k - 2) = ⟨-(k : ℤ), 0, false⟩ := by
    ext <;> simp only [side0Tile_def]
    · rw [show (2 * k - 2) / 2 = k - 1 by omega]; zify [hk]; ring
    · simp [show ¬ (2 * k - 2) % 2 = 1 by omega]
  have h2 : triTileRot60 (side0Tile k 0) = ⟨-((k : ℤ) - 1), 0, true⟩ := by
    ext <;> simp [side0Tile_def, triTileRot60_def, TriTile.s3_def]
  rw [h1, h2, triTileGraph_adj, triTileNeighbors_down]
  simp only [Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq, and_true]; left; omega

/-- Consecutive tiles along the layer cycle `hexLayerTile k` are adjacent in `triTileGraph`. -/
lemma triTileGraph_adj_hexLayerTile {k r : ℕ} (hk : 1 ≤ k) :
    triTileGraph.Adj (hexLayerTile k r) (hexLayerTile k (r + 1)) := by
  let w := 2 * k - 1; have hw : 1 ≤ w := by omega
  have hrot_adj : ∀ s u v, triTileGraph.Adj u v →
      triTileGraph.Adj (triTileRot60^[s] u) (triTileRot60^[s] v) := fun s u v huv ↦ by
    induction s with
    | zero => exact huv
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (triTileRot60Iso.map_rel_iff).mpr ih
  by_cases hj : r % w + 1 < w
  · obtain ⟨hd, hm⟩ := div_mod_succ_of_lt hj
    rw [hexLayerTile_def, hexLayerTile_def]; change triTileGraph.Adj
      (triTileRot60^[r / w] (side0Tile k (r % w)))
      (triTileRot60^[(r + 1) / w] (side0Tile k ((r + 1) % w)))
    rw [hd, hm]; exact hrot_adj _ _ _ adj_side0Tile_succ
  · have hjeq : r % w + 1 = w := by have := Nat.mod_lt r hw; omega
    obtain ⟨hd, hm⟩ := div_mod_succ_of_eq hw hjeq
    rw [hexLayerTile_def, hexLayerTile_def]; change triTileGraph.Adj
      (triTileRot60^[r / w] (side0Tile k (r % w)))
      (triTileRot60^[(r + 1) / w] (side0Tile k ((r + 1) % w)))
    rw [hd, hm, show r % w = 2 * k - 2 by omega, Function.iterate_succ_apply]
    exact hrot_adj _ _ _ (adj_side0Tile_end_rot60 hk)

/-- The hexagonal layer index $k \ge 1$ containing the $n$-th tile of the hexagonal spiral
(with $6(k - 1)^2 < n \le 6k^2$), and $0$ for $n = 0$. -/
def hexSpiralLayer (n : ℕ) : ℕ := if n = 0 then 0 else Nat.sqrt ((n - 1) / 6) + 1

/-- Definitional unfolding of `Combinatorics.Grid.hexSpiralLayer`. -/
lemma hexSpiralLayer_def (n : ℕ) :
    hexSpiralLayer n = if n = 0 then 0 else Nat.sqrt ((n - 1) / 6) + 1 := rfl

/-- For $n \ge 1$, `hexSpiralLayer n` is at least $1$. -/
lemma hexSpiralLayer_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hexSpiralLayer n := by
  simp only [hexSpiralLayer_def, show n ≠ 0 by omega, ↓reduceIte]; omega

/-- Layer bracket inequalities: for $n \ge 1$ and $k = \mathrm{hexSpiralLayer}(n)$,
$6(k - 1)^2 < n \le 6k^2$. -/
theorem hexSpiralLayer_bounds {n : ℕ} (hn : 1 ≤ n) :
    6 * (hexSpiralLayer n - 1) ^ 2 < n ∧ n ≤ 6 * (hexSpiralLayer n) ^ 2 := by
  simp only [hexSpiralLayer_def, show n ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  set q := (n - 1) / 6
  have h1 : q.sqrt ^ 2 ≤ q := by rw [sq]; exact Nat.sqrt_le q
  have h2 : q < (q.sqrt + 1) ^ 2 := by rw [sq]; simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt q
  omega

/-- The canonical hexagonal-spiral configuration of $n$ tiles attaining the Harary–Harborth
minimum perimeter. -/
def hexSpiralPolyiamond (n : ℕ) : Finset TriTile :=
  if n = 0 then ∅
  else
    let k := hexSpiralLayer n
    hexPolyiamond (k - 1) ∪ (Finset.range (n - 6 * (k - 1) ^ 2)).image (hexLayerTile k)

/-- Definitional unfolding of `Combinatorics.Grid.hexSpiralPolyiamond`. -/
lemma hexSpiralPolyiamond_def (n : ℕ) :
    hexSpiralPolyiamond n =
      if n = 0 then ∅
      else
        let k := hexSpiralLayer n
        hexPolyiamond (k - 1) ∪
          (Finset.range (n - 6 * (k - 1) ^ 2)).image (hexLayerTile k) := rfl

/-- `hexSpiralPolyiamond 0` is empty. -/
@[simp] lemma hexSpiralPolyiamond_zero : hexSpiralPolyiamond 0 = ∅ := rfl

private def hexLayerPartial (k m : ℕ) : Finset TriTile :=
  hexPolyiamond (k - 1) ∪ (Finset.range m).image (hexLayerTile k)

private lemma hexLayerPartial_zero (k : ℕ) :
    hexLayerPartial k 0 = hexPolyiamond (k - 1) := by simp [hexLayerPartial]

private lemma hexLayerPartial_succ (k m : ℕ) :
    hexLayerPartial k (m + 1) = insert (hexLayerTile k m) (hexLayerPartial k m) := by
  rw [hexLayerPartial, Finset.range_add_one, Finset.image_insert, Finset.union_insert,
    hexLayerPartial]

private lemma hexLayerTile_notMem_hexLayerPartial {k m : ℕ} (hk : 1 ≤ k)
    (hm : m < 12 * k - 6) : hexLayerTile k m ∉ hexLayerPartial k m := by
  simp only [hexLayerPartial, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or,
    not_exists, not_and]
  refine ⟨(Finset.mem_sdiff.mp (hexLayer_def k ▸ hexLayerTile_mem_hexLayer hk)).2,
    fun r hr h ↦ ?_⟩
  have := hexLayerTile_injOn hk (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr hm) h
  omega

private lemma hexLayerPartial_full {k : ℕ} (hk : 1 ≤ k) :
    hexLayerPartial k (12 * k - 6) = hexPolyiamond k := by
  rw [hexLayerPartial, image_hexLayerTile_eq_hexLayer hk, hexLayer_def]
  exact Finset.union_sdiff_of_subset (hexPolyiamond_mono (by omega))

private lemma hexSpiralPolyiamond_eq_partial {n : ℕ} (hn : 1 ≤ n) :
    hexSpiralPolyiamond n = hexLayerPartial (hexSpiralLayer n)
      (n - 6 * (hexSpiralLayer n - 1) ^ 2) := by
  simp only [hexSpiralPolyiamond_def, show n ≠ 0 by omega, ↓reduceIte]; rfl

private lemma hexLayerPartial_subset_hexPolyiamond {k m : ℕ} (hk : 1 ≤ k) :
    hexLayerPartial k m ⊆ hexPolyiamond k := fun _ ht ↦ by
  rcases Finset.mem_union.mp ht with h0 | hm'
  · exact hexPolyiamond_mono (by omega) h0
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm'
    exact (Finset.mem_sdiff.mp (hexLayer_def k ▸ hexLayerTile_mem_hexLayer hk)).1

private lemma disjoint_hexPolyiamond_image_hexLayerTile {k m : ℕ} (hk : 1 ≤ k) :
    Disjoint (hexPolyiamond (k - 1)) ((Finset.range m).image (hexLayerTile k)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_sdiff.mp (hexLayer_def k ▸ hexLayerTile_mem_hexLayer hk)).2 h1

private lemma hex_sq_diff (k : ℕ) (hk : 1 ≤ k) :
    6 * k ^ 2 - 6 * (k - 1) ^ 2 = 12 * k - 6 := by
  have hsq : 6 * (k - 1) ^ 2 ≤ 6 * k ^ 2 :=
    Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)
  zify [hk, hsq, show 6 ≤ 12 * k by omega]; ring

/-- `hexSpiralPolyiamond n` contains exactly $n$ tiles. -/
@[simp] theorem card_hexSpiralPolyiamond (n : ℕ) : (hexSpiralPolyiamond n).card = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hk := hexSpiralLayer_pos hn; have hb := hexSpiralLayer_bounds hn
  have hm_le : n - 6 * (hexSpiralLayer n - 1) ^ 2 ≤ 12 * hexSpiralLayer n - 6 := by
    have := hex_sq_diff (hexSpiralLayer n) hk; omega
  rw [hexSpiralPolyiamond_eq_partial hn, hexLayerPartial,
    Finset.card_union_of_disjoint (disjoint_hexPolyiamond_image_hexLayerTile hk),
    card_hexPolyiamond, Finset.card_image_of_injOn (fun a ha b hb' ↦
      hexLayerTile_injOn hk (Finset.mem_range.mpr ((Finset.mem_range.mp ha).trans_le hm_le))
        (Finset.mem_range.mpr ((Finset.mem_range.mp hb').trans_le hm_le))),
    Finset.card_range]
  omega

private lemma isPolyiamond_hexLayerPartial {k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : m ≤ 12 * k - 6) : IsPolyiamond (hexLayerPartial k m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  induction r with
  | zero =>
    rw [Nat.zero_add, hexLayerPartial_succ, hexLayerPartial_zero]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, hexPolyiamond_zero, insert_empty_eq]; exact isPolyiamond_singleton _
    · let w : TriTile := ⟨-((k : ℤ) - 1), -((k : ℤ) - 1), true⟩
      have hw : w ∈ hexPolyiamond (k - 1) := by
        simp only [w, mem_hexPolyiamond, TriTile.s3_up]; omega
      have hadj : triTileGraph.Adj (hexLayerTile k 0) w := by
        rw [show hexLayerTile k 0 = ⟨-(k : ℤ), -((k : ℤ) - 1), false⟩ by
          simp [hexLayerTile_def, side0Tile_def], triTileGraph_adj, triTileNeighbors_down]
        simp only [Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq, and_true, w]
        left; omega
      exact (isPolyiamond_hexPolyiamond (by omega : 1 ≤ k - 1)).insert_of_adj hw hadj
  | succ r ih =>
    rw [hexLayerPartial_succ]
    refine (ih (by omega) (by omega)).insert_of_adj (w := hexLayerTile k r)
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))
      (triTileGraph_adj_hexLayerTile hk).symm

/-- For every $n \ge 1$, `hexSpiralPolyiamond n` is a connected polyiamond. -/
theorem isPolyiamond_hexSpiralPolyiamond {n : ℕ} (hn : 1 ≤ n) :
    IsPolyiamond (hexSpiralPolyiamond n) := by
  have hk := hexSpiralLayer_pos hn; have hb := hexSpiralLayer_bounds hn
  have := hex_sq_diff (hexSpiralLayer n) hk
  rw [hexSpiralPolyiamond_eq_partial hn]
  exact isPolyiamond_hexLayerPartial hk (by omega) (by omega)

/-- For every $n \ge 1$, `hexSpiralPolyiamond n` is an $n$-iamond. -/
theorem isNiamond_hexSpiralPolyiamond {n : ℕ} (hn : 1 ≤ n) :
    IsNiamond n (hexSpiralPolyiamond n) :=
  ⟨isPolyiamond_hexSpiralPolyiamond hn, card_hexSpiralPolyiamond n⟩

private lemma polyiamondPerimeter_insert {P : Finset TriTile} {v : TriTile} (hv : v ∉ P) :
    polyiamondPerimeter (insert v P) + 2 * ((triTileNeighbors v).filter (· ∈ P)).card =
      polyiamondPerimeter P + 3 := by
  have h1 := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter (insert v P)
  have h2 := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter P
  rw [polyiamondInternalEdges_insert hv, Finset.card_insert_of_notMem hv] at h1; omega

private lemma hexLayerTile_mem_hexLayerPartial_iff {k r m : ℕ} (hk : 1 ≤ k)
    (hr : r < 12 * k - 6) (hm : m ≤ 12 * k - 6) :
    hexLayerTile k r ∈ hexLayerPartial k m ↔ r < m := by
  rw [hexLayerPartial, Finset.mem_union]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h))⟩
  rcases h with h0 | hm_mem
  · exact False.elim ((Finset.mem_sdiff.mp (hexLayer_def k ▸ hexLayerTile_mem_hexLayer hk)).2 h0)
  · obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hm_mem
    have := hexLayerTile_injOn hk (Finset.mem_range.mpr ((Finset.mem_range.mp hr').trans_le hm))
      (Finset.mem_range.mpr hr) heq
    have := Finset.mem_range.mp hr'; omega

private lemma filter_triple_card (a b c : TriTile) (p : TriTile → Prop) [DecidablePred p]
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset TriTile).filter p).card =
      (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0) := by
  have : a ∉ ({b, c} : Finset TriTile) := by simp [hab, hac]
  have : b ∉ ({c} : Finset TriTile) := by simp [hbc]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp_all [Finset.card_insert_of_notMem]

private lemma rot_hexLayerTile {k r s j : ℕ} (h1 : r / (2 * k - 1) = s)
    (h2 : r % (2 * k - 1) = j) : triTileRot60^[s] (side0Tile k j) = hexLayerTile k r := by
  rw [hexLayerTile_def, h1, h2]

private lemma side0Tile_rot60_mem_hexLayerPartial {k r : ℕ} (hk : 1 ≤ k) (hr : r < 12 * k - 7) :
    ((triTileNeighbors (hexLayerTile k r)).filter (· ∈ hexLayerPartial k r)).card =
      if k = 1 then (if r = 0 then 0 else 1)
      else (if r = 0 then 1
        else if r % (2 * k - 1) < 2 * k - 2 ∧ (r % (2 * k - 1)) % 2 = 0 then 2 else 1) := by
  set w := 2 * k - 1; have hw : 1 ≤ w := by omega
  set s := r / w; set j := r % w
  have hr_decomp : w * s + j = r := Nat.div_add_mod r w
  have hs5 : s ≤ 5 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hjw : j < w := Nat.mod_lt r hw
  have hrot_filt : ((triTileNeighbors (hexLayerTile k r)).filter (· ∈ hexLayerPartial k r)).card =
      ((triTileNeighbors (side0Tile k j)).filter
        (fun x ↦ triTileRot60^[s] x ∈ hexLayerPartial k r)).card := by
    rw [hexLayerTile_def, triTileNeighbors_triTileRot60_iterate, Finset.filter_image,
      Finset.card_image_of_injOn]
    exact fun x _ y _ h ↦ (Function.Injective.iterate triTileRot60_injective s) h
  rw [hrot_filt]
  have hnot_hex : ∀ x : TriTile, x ∉ hexPolyiamond k →
      triTileRot60^[s] x ∉ hexLayerPartial k r := fun x hx hmem ↦
    hx ((triTileRot60_iterate_mem_hexPolyiamond (s := s)).mp
      (hexLayerPartial_subset_hexPolyiamond hk hmem))
  let a0 : ℤ := -((k : ℤ) - 1) + ((j / 2 : ℕ) : ℤ)
  by_cases hpar : j % 2 = 0
  · have hside : side0Tile k j = ⟨-(k : ℤ), a0, false⟩ := by
      simp only [side0Tile_def, a0, decide_eq_false (by omega : ¬ j % 2 = 1)]
    rw [hside, triTileNeighbors_down]
    let n1 : TriTile := ⟨-(k : ℤ) + 1, a0, true⟩
    let n2 : TriTile := ⟨-(k : ℤ), a0 - 1, true⟩
    let n3 : TriTile := ⟨-(k : ℤ), a0, true⟩
    classical
    change (({n1, n2, n3} : Finset TriTile).filter
      (fun x ↦ triTileRot60^[s] x ∈ hexLayerPartial k r)).card = _
    rw [filter_triple_card n1 n2 n3 _ (by simp [n1, n2]) (by simp [n1, n3]) (by simp [n2, n3])]
    have hn3_not : triTileRot60^[s] n3 ∉ hexLayerPartial k r := by
      by_cases hjmax : j < 2 * k - 2
      · obtain ⟨hd, hm⟩ := div_mod_succ_of_lt (by omega : r % w + 1 < w)
        rw [show n3 = side0Tile k (j + 1) by
              ext <;> simp [n3, side0Tile_def, a0, show (j + 1) / 2 = j / 2 by omega,
                show (j + 1) % 2 = 1 by omega],
          rot_hexLayerTile hd hm, hexLayerTile_mem_hexLayerPartial_iff hk (by omega) (by omega)]
        omega
      · exact hnot_hex n3 fun hm ↦ by
          simp only [n3, a0, mem_hexPolyiamond, TriTile.s3_up] at hm
          rw [show j / 2 = k - 1 by omega] at hm; omega
    have hn2_mem : triTileRot60^[s] n2 ∈ hexLayerPartial k r ↔ 0 < r := by
      by_cases hj0 : j = 0
      · have hn2_rot : triTileRot60 n2 = side0Tile k (2 * k - 2) := by
          refine TriTile.ext ?_ ?_ (by simp [n2, side0Tile_def,
            show ¬ (2 * k - 2) % 2 = 1 by omega])
          · simp only [n2, a0, hj0, triTileRot60_s1, side0Tile_def, Nat.zero_div,
              Nat.cast_zero, add_zero]; ring
          · simp only [n2, a0, hj0, triTileRot60_s2, TriTile.s3_up, side0Tile_def,
              Nat.zero_div, Nat.cast_zero, add_zero, show (2 * k - 2) / 2 = k - 1 by omega]
            zify [hk]; ring
        by_cases hs0 : s = 0
        · have hr0 : r = 0 := by
            rw [hs0, hj0, mul_zero, zero_add] at hr_decomp; exact hr_decomp.symm
          rw [hr0, hs0, Function.iterate_zero_apply, hexLayerPartial_zero]
          simp only [Nat.lt_irrefl, iff_false]; intro hm
          simp only [n2, mem_hexPolyiamond] at hm; omega
        · have hrpos : 0 < r := by
            have := Nat.le_mul_of_pos_right w (Nat.pos_of_ne_zero hs0); omega
          obtain ⟨hd, hm⟩ := div_mod_pred_of_zero hw hrpos hj0
          rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0), Function.iterate_add_apply,
            Function.iterate_one, hn2_rot, show 2 * k - 2 = w - 1 by omega,
            rot_hexLayerTile (s := r / w - 1) (j := w - 1) hd hm,
            hexLayerTile_mem_hexLayerPartial_iff hk (by omega) (by omega)]; omega
      · obtain ⟨hd, hm⟩ := div_mod_pred_of_pos hw (by omega : 0 < r % w)
        rw [show n2 = side0Tile k (j - 1) by
              ext <;> simp only [n2, side0Tile_def, a0]
              · have hdiv : (j - 1) / 2 + 1 = j / 2 := by omega
                zify [show 1 ≤ j / 2 by omega] at hdiv ⊢; omega
              · simp [show (j - 1) % 2 = 1 by omega],
          rot_hexLayerTile hd hm, hexLayerTile_mem_hexLayerPartial_iff hk (by omega) (by omega)]
        omega
    have hn1_mem : triTileRot60^[s] n1 ∈ hexLayerPartial k r ↔ j < 2 * k - 2 := by
      by_cases hjmax : j < 2 * k - 2
      · exact ⟨fun _ ↦ hjmax, fun _ ↦ Finset.mem_union.mpr (Or.inl
          (triTileRot60_iterate_mem_hexPolyiamond.mpr (by
            simp only [n1, a0, mem_hexPolyiamond, TriTile.s3_up]; omega)))⟩
      · have hj_eq : j = 2 * k - 2 := by omega
        have hs_lt5 : s < 5 := Classical.byContradiction fun h5 ↦ by
          have hseq : s = 5 := (by omega); rw [hseq, hj_eq] at hr_decomp; omega
        obtain ⟨hd, hm⟩ := div_mod_succ_of_eq hw (by omega : r % w + 1 = w)
        have hn1_eq : n1 = triTileRot60 (side0Tile k 0) := by
          refine TriTile.ext ?_ ?_ (by simp [n1, side0Tile_def])
          · simp only [n1, triTileRot60_s1, side0Tile_def, Nat.zero_div,
              Nat.cast_zero, add_zero]; ring
          · simp only [n1, a0, hj_eq, triTileRot60_s2, side0Tile_def, TriTile.s3_def,
              Nat.zero_div, Nat.cast_zero, add_zero, Nat.zero_mod, zero_ne_one, decide_false,
              Bool.false_eq_true, ↓reduceIte, show (2 * k - 2) / 2 = k - 1 by omega]
            zify [hk]; ring
        rw [hn1_eq, ← Function.iterate_succ_apply triTileRot60 s, rot_hexLayerTile hd hm,
          hexLayerTile_mem_hexLayerPartial_iff hk (by omega) (by omega)]; omega
    simp only [hn1_mem, hn2_mem, hn3_not, ite_false]
    change (if j < 2 * k - 2 then 1 else 0) + (if 0 < r then 1 else 0) + 0 =
      if k = 1 then (if r = 0 then 0 else 1)
      else (if r = 0 then 1 else if j < 2 * k - 2 ∧ j % 2 = 0 then 2 else 1)
    split_ifs <;> omega
  · have hk2 : 2 ≤ k := by omega
    rw [show side0Tile k j = ⟨-(k : ℤ), a0, true⟩ by
      simp only [side0Tile_def, a0, decide_eq_true (by omega : j % 2 = 1)], triTileNeighbors_up]
    let n1 : TriTile := ⟨-(k : ℤ) - 1, a0, false⟩
    let n2 : TriTile := ⟨-(k : ℤ), a0 + 1, false⟩
    let n3 : TriTile := ⟨-(k : ℤ), a0, false⟩
    classical
    change (({n1, n2, n3} : Finset TriTile).filter
      (fun x ↦ triTileRot60^[s] x ∈ hexLayerPartial k r)).card = _
    rw [filter_triple_card n1 n2 n3 _ (by simp [n1, n2]) (by simp [n1, n3]) (by simp [n2, n3])]
    have hn1_not : triTileRot60^[s] n1 ∉ hexLayerPartial k r :=
      hnot_hex n1 (by simp only [n1, mem_hexPolyiamond]; omega)
    have hn2_not : triTileRot60^[s] n2 ∉ hexLayerPartial k r := by
      obtain ⟨hd, hm⟩ := div_mod_succ_of_lt (by omega : r % w + 1 < w)
      rw [show n2 = side0Tile k (j + 1) by
            ext <;> simp [n2, side0Tile_def, a0, show (j + 1) / 2 = j / 2 + 1 by omega,
              show ¬ (j + 1) % 2 = 1 by omega]; ring,
        rot_hexLayerTile hd hm, hexLayerTile_mem_hexLayerPartial_iff hk (by omega) (by omega)]
      omega
    have hn3_in : triTileRot60^[s] n3 ∈ hexLayerPartial k r := by
      obtain ⟨hd, hm⟩ := div_mod_pred_of_pos hw (by omega : 0 < r % w)
      rw [show n3 = side0Tile k (j - 1) by
            ext <;> simp [n3, side0Tile_def, a0, show (j - 1) / 2 = j / 2 by omega,
              show ¬ (j - 1) % 2 = 1 by omega],
        rot_hexLayerTile hd hm, hexLayerTile_mem_hexLayerPartial_iff hk (by omega) (by omega)]
      omega
    simp only [hn1_not, hn2_not, hn3_in, ite_true, ite_false]
    change 0 + 0 + 1 = if k = 1 then _ else if r = 0 then 1
      else if j < 2 * k - 2 ∧ j % 2 = 0 then 2 else 1
    split_ifs <;> omega

private lemma polyiamondPerimeter_hexLayerPartial_one {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) :
    polyiamondPerimeter (hexLayerPartial 1 m) = m + 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  induction r with
  | zero =>
    rw [Nat.zero_add, hexLayerPartial_succ, hexLayerPartial_zero,
      Nat.sub_self, hexPolyiamond_zero, insert_empty_eq, polyiamondPerimeter_singleton]
  | succ r ih =>
    rw [hexLayerPartial_succ]
    have hp := polyiamondPerimeter_insert
      (hexLayerTile_notMem_hexLayerPartial (k := 1) (m := r + 1) le_rfl (by omega))
    have hc := side0Tile_rot60_mem_hexLayerPartial (k := 1) (r := r + 1) le_rfl (by omega)
    simp only [↓reduceIte, show r + 1 ≠ 0 by omega] at hc
    rw [hc, ih (by omega) (by omega)] at hp; omega

private lemma polyiamondPerimeter_hexLayerPartial_ge_two {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : m ≤ 12 * k - 7) :
    polyiamondPerimeter (hexLayerPartial k m) =
      6 * (k - 1) + (m - 1) / (2 * k - 1) +
        if (m - 1) % (2 * k - 1) = 2 * k - 2 then 3
        else if ((m - 1) % (2 * k - 1)) % 2 = 0 then 1 else 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  induction r with
  | zero =>
    rw [Nat.zero_add, hexLayerPartial_succ, hexLayerPartial_zero]
    have hp := polyiamondPerimeter_insert
      (hexLayerTile_notMem_hexLayerPartial (k := k) (m := 0) (by omega) (by omega))
    have hc := side0Tile_rot60_mem_hexLayerPartial (k := k) (r := 0) (by omega) (by omega)
    simp only [show k ≠ 1 by omega, ↓reduceIte] at hc
    rw [hc, hexLayerPartial_zero, polyiamondPerimeter_hexPolyiamond (k - 1)] at hp
    simp only [Nat.sub_self, Nat.zero_div, add_zero, Nat.zero_mod,
      show (0 : ℕ) ≠ 2 * k - 2 by omega, ↓reduceIte]; omega
  | succ r ih =>
    rw [hexLayerPartial_succ]
    have hp := polyiamondPerimeter_insert
      (hexLayerTile_notMem_hexLayerPartial (k := k) (m := r + 1) (by omega) (by omega))
    have hc := side0Tile_rot60_mem_hexLayerPartial (k := k) (r := r + 1) (by omega) (by omega)
    simp only [show k ≠ 1 by omega, show r + 1 ≠ 0 by omega, ↓reduceIte] at hc
    have ih' := ih (by omega) (by omega)
    rw [Nat.add_sub_cancel] at ih' ⊢; rw [ih', hc] at hp
    set w := 2 * k - 1; have hw : 1 ≤ w := by omega
    by_cases hjm : r % w = 2 * k - 2
    · obtain ⟨h1, h2⟩ := div_mod_succ_of_eq hw (by omega : r % w + 1 = w)
      rw [h1, h2]; rw [h2] at hp
      simp only [hjm, ↓reduceIte, show 0 < 2 * k - 2 by omega, Nat.zero_mod, and_self,
        show (0 : ℕ) ≠ 2 * k - 2 by omega] at hp ⊢; omega
    · obtain ⟨h1, h2⟩ := div_mod_succ_of_lt (by have := Nat.mod_lt r hw; omega : r % w + 1 < w)
      rw [h1, h2]; rw [h2] at hp
      by_cases hjp : (r % w) % 2 = 0
      · simp only [hjm, hjp, ↓reduceIte, show (r % w + 1) % 2 = 1 by omega,
          show r % w + 1 ≠ 2 * k - 2 by omega, show (1 : ℕ) ≠ 0 by decide, and_false] at hp ⊢
        omega
      · by_cases hj1m : r % w + 1 = 2 * k - 2
        · simp only [hjm, hjp, hj1m, ↓reduceIte, lt_self_iff_false, false_and] at hp ⊢; omega
        · simp only [hjm, hjp, hj1m, ↓reduceIte, show (r % w + 1) % 2 = 0 by omega,
            show r % w + 1 < 2 * k - 2 by have := Nat.mod_lt r hw; omega, and_self] at hp ⊢
          omega

/-- `hexSpiralPolyiamond n` attains the minimum perimeter `polyiamondMinPerimeter n`. -/
theorem polyiamondPerimeter_hexSpiralPolyiamond (n : ℕ) :
    polyiamondPerimeter (hexSpiralPolyiamond n) = polyiamondMinPerimeter n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hlow : polyiamondMinPerimeter n ≤ polyiamondPerimeter (hexSpiralPolyiamond n) := by
    simpa [card_hexSpiralPolyiamond] using
      polyiamondMinPerimeter_le_polyiamondPerimeter (hexSpiralPolyiamond n)
  refine le_antisymm (le_polyiamondMinPerimeter_of_sq_lt
    ((three_le_polyiamondMinPerimeter hn).trans hlow) ?_ ?_) hlow
  · have hhand := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter (hexSpiralPolyiamond n)
    rw [card_hexSpiralPolyiamond] at hhand; omega
  generalize hk_eq : hexSpiralLayer n = k
  have hk : 1 ≤ k := hk_eq ▸ hexSpiralLayer_pos hn
  have hb := hk_eq ▸ hexSpiralLayer_bounds hn
  set m := n - 6 * (k - 1) ^ 2
  have hm1 : 1 ≤ m := by omega
  have hm_eq : n = 6 * (k - 1) ^ 2 + m := by omega
  have := hex_sq_diff k hk
  rw [hexSpiralPolyiamond_eq_partial hn, hk_eq]
  change (polyiamondPerimeter (hexLayerPartial k m) - 2) ^ 2 < 6 * n
  by_cases hm_full : m = 12 * k - 6
  · have hn_full : n = 6 * k ^ 2 := by omega
    rw [hm_full, hexLayerPartial_full hk, polyiamondPerimeter_hexPolyiamond, hn_full]
    zify [show 2 ≤ 6 * k by omega]; nlinarith
  · have hm_lt : m ≤ 12 * k - 7 := by omega
    rcases eq_or_lt_of_le hk with hk1 | hk2
    · obtain rfl := hk1.symm
      rw [polyiamondPerimeter_hexLayerPartial_one hm1 hm_lt,
        show n = m by rw [hm_eq]; simp, Nat.add_sub_cancel]; nlinarith
    · rw [polyiamondPerimeter_hexLayerPartial_ge_two hk2 hm1 hm_lt]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk2
      set w := 2 * (k' + 2) - 1; have hw : w = 2 * k' + 3 := by omega
      set s := (m - 1) / w; set j := (m - 1) % w
      have hs5 : s ≤ 5 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      have hjw : j < w := Nat.mod_lt _ (by omega)
      have hm_expr : m = s * (2 * k' + 3) + j + 1 := by
        have := Nat.div_add_mod (m - 1) w; change w * s + j = m - 1 at this
        rw [hw, mul_comm] at this; omega
      have hn_expr : n = 6 * (k' + 1) ^ 2 + s * (2 * k' + 3) + j + 1 := by
        rw [show k' + 2 - 1 = k' + 1 by omega] at hm_eq; rw [hm_eq, hm_expr]; ring
      change (6 * (k' + 2 - 1) + s +
        (if j = 2 * (k' + 2) - 2 then 3 else if j % 2 = 0 then 1 else 2) - 2) ^ 2 < 6 * n
      rw [show k' + 2 - 1 = k' + 1 by omega, show 2 * (k' + 2) - 2 = 2 * k' + 2 by omega]
      have hsub1 : 6 * (k' + 1) + s + 3 - 2 = 6 * k' + s + 7 := Nat.sub_eq_of_eq_add (by ring)
      have hsub2 : 6 * (k' + 1) + s + 1 - 2 = 6 * k' + s + 5 := Nat.sub_eq_of_eq_add (by ring)
      have hsub3 : 6 * (k' + 1) + s + 2 - 2 = 6 * k' + s + 6 := Nat.sub_eq_of_eq_add (by ring)
      split_ifs with hjmax hjpar
      · have hs4 : s ≤ 4 := Classical.byContradiction fun h5 ↦ by
          have : s = 5 := (by omega); rw [this, hjmax] at hm_expr; omega
        rw [hn_expr, hjmax, hsub1]; nlinarith only [hs4]
      · rw [hn_expr, hsub2]; nlinarith only [hs5]
      · rw [hn_expr, hsub3]; nlinarith only [hs5, (by omega : 1 ≤ j)]

/-- The number of internal shared edges of `hexSpiralPolyiamond n` equals
$2n - \lceil (n + \sqrt{6n}) / 2 \rceil_+$. -/
theorem polyiamondInternalEdges_hexSpiralPolyiamond (n : ℕ) :
    polyiamondInternalEdges (hexSpiralPolyiamond n) =
      2 * n - ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ := by
  have hhand := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter (hexSpiralPolyiamond n)
  rw [card_hexSpiralPolyiamond, polyiamondPerimeter_hexSpiralPolyiamond,
    polyiamondMinPerimeter_def] at hhand
  have h1 := le_two_mul_ceil_add_sqrt_div_two n; have h2 := ceil_add_sqrt_div_two_le_two_mul n
  omega

end HexagonalSpiral

section HararyHarborthPolyiamonds

/-- **Harary–Harborth Theorem (Polyiamond Minimum Perimeter)**: for every $n \ge 1$, the minimum
perimeter over all $n$-iamonds is $p_{\min}(n) = 2\lceil (n + \sqrt{6n}) / 2 \rceil_+ - n$,
attained by `Combinatorics.Grid.hexSpiralPolyiamond`. -/
theorem isLeast_polyiamondPerimeter_isNiamond {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (polyiamondPerimeter '' {P : Finset TriTile | IsNiamond n P})
      (polyiamondMinPerimeter n) := by
  refine ⟨⟨hexSpiralPolyiamond n, isNiamond_hexSpiralPolyiamond hn,
    polyiamondPerimeter_hexSpiralPolyiamond n⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩; rw [← hP.card_eq]; exact polyiamondMinPerimeter_le_polyiamondPerimeter P

/-- Infimum form of the Harary–Harborth minimum-perimeter theorem for $n$-iamonds. -/
theorem sInf_polyiamondPerimeter_isNiamond {n : ℕ} (hn : 1 ≤ n) :
    sInf (polyiamondPerimeter '' {P : Finset TriTile | IsNiamond n P}) =
      polyiamondMinPerimeter n := (isLeast_polyiamondPerimeter_isNiamond hn).csInf_eq

/-- Minimum perimeter over all $n$-tile triangular configurations (connected or not) equals
`Combinatorics.Grid.polyiamondMinPerimeter n`. -/
theorem isLeast_polyiamondPerimeter_card_eq (n : ℕ) :
    IsLeast (polyiamondPerimeter '' {P : Finset TriTile | P.card = n})
      (polyiamondMinPerimeter n) := by
  refine ⟨⟨hexSpiralPolyiamond n, card_hexSpiralPolyiamond n,
    polyiamondPerimeter_hexSpiralPolyiamond n⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩; rw [← hP]; exact polyiamondMinPerimeter_le_polyiamondPerimeter P

/-- Universal upper bound on internal shared edges:
$b(P) \le 2 |P| - \lceil (|P| + \sqrt{6|P|}) / 2 \rceil_+$. -/
theorem polyiamondInternalEdges_le_sub_ceil (P : Finset TriTile) :
    polyiamondInternalEdges P ≤
      2 * P.card - ⌈((P.card : ℝ) + Real.sqrt (6 * (P.card : ℝ))) / 2⌉₊ := by
  have hhand := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter P
  have hlow := polyiamondMinPerimeter_le_polyiamondPerimeter P
  rw [polyiamondMinPerimeter_def] at hlow
  have h1 := le_two_mul_ceil_add_sqrt_div_two P.card
  have h2 := ceil_add_sqrt_div_two_le_two_mul P.card
  omega

/-- **Harary–Harborth Theorem (Polyiamond Maximum Internal Edges)**: for every $n \ge 1$, the
maximum number of internal shared edges over all $n$-iamonds is
$2n - \lceil (n + \sqrt{6n}) / 2 \rceil_+$, attained by
`Combinatorics.Grid.hexSpiralPolyiamond`. -/
theorem isGreatest_polyiamondInternalEdges_isNiamond {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (polyiamondInternalEdges '' {P : Finset TriTile | IsNiamond n P})
      (2 * n - ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊) := by
  refine ⟨⟨hexSpiralPolyiamond n, isNiamond_hexSpiralPolyiamond hn,
    polyiamondInternalEdges_hexSpiralPolyiamond n⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩; rw [← hP.card_eq]; exact polyiamondInternalEdges_le_sub_ceil P

/-- Supremum form of the Harary–Harborth maximum-internal-edge theorem for $n$-iamonds. -/
theorem sSup_polyiamondInternalEdges_isNiamond {n : ℕ} (hn : 1 ≤ n) :
    sSup (polyiamondInternalEdges '' {P : Finset TriTile | IsNiamond n P}) =
      2 * n - ⌈((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2⌉₊ :=
  (isGreatest_polyiamondInternalEdges_isNiamond hn).csSup_eq

end HararyHarborthPolyiamonds

end Combinatorics.Grid
