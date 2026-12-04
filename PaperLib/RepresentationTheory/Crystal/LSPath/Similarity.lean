module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IntervalBondGcd
public import TauCeti.RepresentationTheory.LSPath.CappedReflection
public import TauCeti.RepresentationTheory.LSPath.Similarity
public import TauCeti.RepresentationTheory.LSPath.Stretch
public import TauCeti.RepresentationTheory.LSPath.StringLength

import TauCeti.LinearAlgebra.Reflection

/-!
# Capped Reflection Composition, Dilation Covariance, and Littelmann's Similarity Theorem

This module proves the shifted-cap composition law for capped record reflections on
piecewise-linear paths, deduces positive-integer dilation covariance for multi-step realized
Lakshmibai–Seshadri root operators, and characterizes the image of the stretching map
`TauCeti.LSPath.stretch`:

- **Composition of capped record reflections**: applying `TauCeti.PLPath.reflectRecords` (or
  `TauCeti.PLPath.cappedReflection`) with cap $c_1$ followed by shifted cap
  $c_2 - 2 \max(0, c_1 - \min H)$ agrees up to elementary path moves with a single capped
  reflection at cap $c_2$ whenever $c_1 \le c_2$ and $f(x) = 2$.
- **Littelmann's similarity theorem and stretching image**: on `TauCeti.LSPath`, stretching by
  $n > 0$ multiplies minimal simple-coroot heights by $n$, intertwines single-step root operators
  with $n$-fold root operators on realized paths (with multi-step $(k n)$-fold covariance), and has
  image consisting of those paths of shape $n \lambda$ whose internal breaks admit $a$-chains for
  $\lambda$ (equivalently, for dominant $\lambda$, whose break denominators divide
  `TauCeti.intervalBondGcd` for $\lambda$).

## Main results

- `PaperLib.PLPath.normalize_reflectRecords_reflectRecords_of_le`,
  `PaperLib.PLPath.cappedReflection_cappedReflection_of_le`: shifted-cap composition law for
  successive capped record reflections on segment lists and piecewise-linear paths when `c₁ ≤ c₂`.
- `PaperLib.PLPath.raiseIter_eq_some_reverse_cappedReflection`: closed-form formula for iterated
  raising operators via `TauCeti.PLPath.cappedReflection`.
- `PaperLib.PLPath.map_smul_injective`: injectivity of nonzero scalar dilation on piecewise-linear
  paths.
- `PaperLib.LSPath.lowerIter_mul_toPLPath_stretch`,
  `PaperLib.LSPath.raiseIter_mul_toPLPath_stretch`: multi-step Littelmann similarity for realized
  stretched Lakshmibai–Seshadri paths.
- `PaperLib.LSPath.mem_range_stretch_iff`,
  `PaperLib.LSPath.mem_range_stretch_iff_den_dvd_intervalBondGcd`: characterizations of the image of
  `TauCeti.LSPath.stretch` via $a$-chains and interval bond gcds.
- `PaperLib.PLPath.exists_nontrivial_cappedReflection_composition`,
  `PaperLib.LSPath.exists_mem_and_exists_notMem_range_stretch`: domain-authentic nontrivial
  witnesses for two-step capped reflection composition on `PLPath ℚ ℚ` and positive/negative
  membership in the image of `TauCeti.LSPath.stretch` on the simply connected type $A_1$ root
  datum.

## References

- P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. (2) 142
  (1995), 499–525, DOI: 10.2307/2118553.
- P. Littelmann, *A plactic algebra for semisimple Lie algebras*, Adv. Math. 124 (1996), 312–331,
  DOI: 10.1006/aima.1996.0085.
- D. Bump and A. Schilling, *Crystal Bases*, World Scientific, 2017.
-/

public section

namespace PaperLib.PLPath

open Module TauCeti TauCeti.PLPath

section Composition

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {f : Dual 𝕜 V} {x : V}

/-- Second-pass reflection on the pieces of `v :: l` when the first cap `c₁ > 0` lies strictly
below the later minimum height `f v + listMinHeight f l`, so the tail `l` is untouched by the first
pass and the kept piece `(1 - c₁ / f v) • v` is cut up to `min (f v + listMinHeight f l) c₂`. -/
private theorem normalize_reflectRecords_cut_lt (hx : f x = 2) {v : V} {l : List V} {c₁ c₂ : 𝕜}
    (hc : c₁ ≤ c₂) (hc₁ : 0 < c₁) (hlt : c₁ < f v + listMinHeight f l) :
    normalize 𝕜 (reflectRecords f x (c₂ - 2 * c₁)
      (preReflection x f ((c₁ / f v) • v) :: (1 - c₁ / f v) • v :: l)) =
      normalize 𝕜 (preReflection x f ((min (f v + listMinHeight f l) c₂ / f v) • v) ::
        (1 - min (f v + listMinHeight f l) c₂ / f v) • v :: reflectRecords f x (c₂ - f v) l) := by
  have hl : listMinHeight f l ≤ 0 := listMinHeight_nonpos l
  have hfv : 0 < f v := by linarith
  have hfv0 : f v ≠ 0 := hfv.ne'
  have hs₁ : f (preReflection x f ((c₁ / f v) • v)) = -c₁ := by
    rw [apply_preReflection hx, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv0]
  have hk₁ : f ((1 - c₁ / f v) • v) = f v - c₁ := by
    rw [map_smul, smul_eq_mul, sub_mul, one_mul, div_mul_cancel₀ _ hfv0]
  have hstep1 : min (f (preReflection x f ((c₁ / f v) • v)) +
      listMinHeight f ((1 - c₁ / f v) • v :: l)) (c₂ - 2 * c₁) ≤ 0 := by
    have hm0 : listMinHeight f ((1 - c₁ / f v) • v :: l) ≤ 0 := listMinHeight_nonpos _
    rw [hs₁]
    exact min_le_of_left_le (by linarith)
  have hcap1 : c₂ - 2 * c₁ - f (preReflection x f ((c₁ / f v) • v)) = c₂ - c₁ := by
    rw [hs₁]
    ring
  rw [reflectRecords_cons_of_nonpos hstep1, hcap1]
  set r₂ := min (f v + listMinHeight f l) c₂ with hr₂
  rcases hc.eq_or_lt with rfl | hclt
  · have hr₂_eq : r₂ = c₁ := min_eq_right hlt.le
    have hstep2 : min (f ((1 - c₁ / f v) • v) + listMinHeight f l) (c₁ - c₁) ≤ 0 := by
      rw [sub_self]
      exact min_le_right _ _
    have htail1 : c₁ - f v ≤ listMinHeight f l := by linarith
    have htail2 : c₁ - c₁ - f ((1 - c₁ / f v) • v) ≤ listMinHeight f l := by
      rw [sub_self, hk₁]
      linarith
    rw [reflectRecords_cons_of_nonpos hstep2, reflectRecords_of_le_listMinHeight htail2,
      reflectRecords_of_le_listMinHeight htail1, hr₂_eq]
  · have hr₂c₁ : 0 < r₂ - c₁ := by
      rw [hr₂]
      exact sub_pos.mpr (lt_min hlt hclt)
    have hmin2 : min (f ((1 - c₁ / f v) • v) + listMinHeight f l) (c₂ - c₁) = r₂ - c₁ := by
      rw [hk₁, hr₂, ← min_sub_sub_right]
      congr 1
      ring
    rw [reflectRecords_cons_of_pos (by rwa [hmin2]), hmin2,
      show c₂ - c₁ - f ((1 - c₁ / f v) • v) = c₂ - f v by rw [hk₁]; ring, hk₁]
    have hfvc₁ : 0 < f v - c₁ := by linarith
    have hfrac : ((r₂ - c₁) / (f v - c₁)) • (1 - c₁ / f v) • v = ((r₂ - c₁) / f v) • v := by
      rw [smul_smul]
      congr 1
      field_simp [hfvc₁.ne']
    have hkept : (1 - (r₂ - c₁) / (f v - c₁)) • (1 - c₁ / f v) • v = (1 - r₂ / f v) • v := by
      rw [smul_smul]
      congr 1
      field_simp [hfvc₁.ne']
      ring
    have hray : SameRay 𝕜 (preReflection x f ((c₁ / f v) • v))
        (preReflection x f (((r₂ - c₁) / f v) • v)) := by
      rw [map_smul, map_smul]
      exact (SameRay.sameRay_nonneg_smul_left _
        (div_nonneg hc₁.le hfv.le)).nonneg_smul_right (div_nonneg hr₂c₁.le hfv.le)
    have hsum_refl : preReflection x f ((c₁ / f v) • v) +
        preReflection x f (((r₂ - c₁) / f v) • v) = preReflection x f ((r₂ / f v) • v) := by
      rw [← map_add, ← add_smul]
      congr 2
      rw [← add_div, add_sub_cancel]
    rw [hfrac, hkept]
    simp only [normalize_cons, consMerge_consMerge hray, hsum_refl]

/-- Reflecting the increasing records of a segment list `l` up to cap `c₁` and then reflecting the
resulting list up to the shifted cap `c₂ - 2 * max 0 (c₁ - listMinHeight f l)` agrees after
normalization with a single record reflection at cap `c₂` whenever `f x = 2` and `c₁ ≤ c₂`. -/
theorem normalize_reflectRecords_reflectRecords_of_le (hx : f x = 2) {c₁ c₂ : 𝕜} (hc : c₁ ≤ c₂)
    (l : List V) :
    normalize 𝕜 (reflectRecords f x (c₂ - 2 * max 0 (c₁ - listMinHeight f l))
      (reflectRecords f x c₁ l)) =
      normalize 𝕜 (reflectRecords f x c₂ l) := by
  induction l generalizing c₁ c₂ with
  | nil => simp
  | cons v l ih =>
    rcases le_or_gt c₁ (listMinHeight f (v :: l)) with hle | hgt
    · rw [reflectRecords_of_le_listMinHeight hle, max_eq_left (sub_nonpos.mpr hle),
        mul_zero, sub_zero]
    · have hl : listMinHeight f l ≤ 0 := listMinHeight_nonpos l
      by_cases h₁ : 0 < min (f v + listMinHeight f l) c₁
      · set r₁ := min (f v + listMinHeight f l) c₁ with hr₁
        set r₂ := min (f v + listMinHeight f l) c₂ with hr₂
        have hm : listMinHeight f (v :: l) = 0 := by
          rw [listMinHeight_cons]
          exact min_eq_left (h₁.trans_le (min_le_left _ _)).le
        have hc₁ : 0 < c₁ := h₁.trans_le (min_le_right _ _)
        have h₂ : 0 < r₂ := h₁.trans_le (min_le_min le_rfl hc)
        have hfv : 0 < f v := by
          have := min_le_left (f v + listMinHeight f l) c₁
          linarith
        have hfv0 : f v ≠ 0 := hfv.ne'
        have hs₁ : f (preReflection x f ((r₁ / f v) • v)) = -r₁ := by
          rw [apply_preReflection hx, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv0]
        have hk₁ : f ((1 - r₁ / f v) • v) = f v - r₁ := by
          rw [map_smul, smul_eq_mul, sub_mul, one_mul, div_mul_cancel₀ _ hfv0]
        rw [reflectRecords_cons_of_pos h₁, ← hr₁, hm, sub_zero, max_eq_right hc₁.le,
          reflectRecords_cons_of_pos h₂, ← hr₂]
        have hstep1 (m : List V) :
            min (f (preReflection x f ((r₁ / f v) • v)) + listMinHeight f m) (c₂ - 2 * c₁) ≤ 0 := by
          have hm0 : listMinHeight f m ≤ 0 := listMinHeight_nonpos m
          rw [hs₁]
          exact min_le_of_left_le (by linarith)
        rcases lt_or_ge c₁ (f v + listMinHeight f l) with hlt | hge
        · have htail_cap : c₁ - f v ≤ listMinHeight f l := by linarith
          rw [hr₁, min_eq_right hlt.le, reflectRecords_of_le_listMinHeight htail_cap, hr₂]
          exact normalize_reflectRecords_cut_lt hx hc hc₁ hlt
        · have hr₁_eq : r₁ = f v + listMinHeight f l := min_eq_left hge
          have hr₂_eq : r₂ = f v + listMinHeight f l := min_eq_left (hge.trans hc)
          have hmin_tail : min (listMinHeight f l) (c₁ - f v) = listMinHeight f l :=
            min_eq_left (by linarith)
          have hl'_min : listMinHeight f (reflectRecords f x (c₁ - f v) l) =
              listMinHeight f l - (min (f l.sum) (c₁ - f v) - listMinHeight f l) := by
            rw [listMinHeight_reflectRecords hx, hmin_tail]
          have hle_sum : listMinHeight f l ≤ min (f l.sum) (c₁ - f v) :=
            le_min (listMinHeight_le_apply_sum l) (by linarith)
          rw [reflectRecords_cons_of_nonpos (hstep1 _)]
          have hcap1 : c₂ - 2 * c₁ - f (preReflection x f ((r₁ / f v) • v)) =
              c₂ - 2 * c₁ + r₁ := by
            rw [hs₁]
            ring
          rw [hcap1]
          have hstep2 : min (f ((1 - r₁ / f v) • v) +
              listMinHeight f (reflectRecords f x (c₁ - f v) l)) (c₂ - 2 * c₁ + r₁) ≤ 0 := by
            rw [hk₁, hr₁_eq, hl'_min]
            exact min_le_of_left_le (by linarith)
          rw [reflectRecords_cons_of_nonpos hstep2]
          have hcap2 : c₂ - 2 * c₁ + r₁ - f ((1 - r₁ / f v) • v) =
              (c₂ - f v) - 2 * max 0 ((c₁ - f v) - listMinHeight f l) := by
            rw [hk₁, hr₁_eq, max_eq_right (by linarith : (0 : 𝕜) ≤ (c₁ - f v) - listMinHeight f l)]
            ring
          rw [hcap2, hr₁_eq, hr₂_eq]
          simp only [normalize_cons, ih (sub_le_sub_right hc (f v))]
      · rw [not_lt] at h₁
        have hfvl : f v + listMinHeight f l ≤ 0 := by
          by_contra! hpos
          rw [listMinHeight_cons, min_eq_left hpos.le] at hgt
          exact h₁.not_gt (lt_min hpos hgt)
        have h₂ : min (f v + listMinHeight f l) c₂ ≤ 0 := min_le_of_left_le hfvl
        have hm : listMinHeight f (v :: l) = f v + listMinHeight f l := by
          rw [listMinHeight_cons, min_eq_right hfvl]
        have hstep1 : min (f v + listMinHeight f (reflectRecords f x (c₁ - f v) l))
            (c₂ - 2 * max 0 (c₁ - listMinHeight f (v :: l))) ≤ 0 := by
          rw [listMinHeight_reflectRecords hx]
          have hle_sum : min (listMinHeight f l) (c₁ - f v) ≤ min (f l.sum) (c₁ - f v) :=
            min_le_min (listMinHeight_le_apply_sum l) le_rfl
          exact min_le_of_left_le (by linarith)
        have hcap : c₂ - 2 * max 0 (c₁ - listMinHeight f (v :: l)) - f v =
            (c₂ - f v) - 2 * max 0 ((c₁ - f v) - listMinHeight f l) := by
          have hm1 : max 0 (c₁ - listMinHeight f (v :: l)) = c₁ - listMinHeight f (v :: l) :=
            max_eq_right (sub_nonneg.mpr hgt.le)
          have hm2 : max 0 ((c₁ - f v) - listMinHeight f l) = (c₁ - f v) - listMinHeight f l :=
            max_eq_right (by rw [hm] at hgt; linarith)
          rw [hm1, hm2, hm]
          ring
        rw [reflectRecords_cons_of_nonpos h₁, reflectRecords_cons_of_nonpos h₂,
          reflectRecords_cons_of_nonpos hstep1, hcap, normalize_cons, normalize_cons,
          ih (sub_le_sub_right hc (f v))]

/-- **Composition law for capped record reflections**: reflecting a path `p` up to cap `c₁` and
then up to the shifted cap `c₂ - 2 * max 0 (c₁ - p.minHeight f)` equals a single capped reflection
at cap `c₂` whenever `f x = 2` and `c₁ ≤ c₂`. -/
theorem cappedReflection_cappedReflection_of_le (hx : f x = 2) {c₁ c₂ : 𝕜} (hc : c₁ ≤ c₂)
    (p : PLPath 𝕜 V) :
    cappedReflection f x (c₂ - 2 * max 0 (c₁ - p.minHeight f))
      (cappedReflection f x c₁ p) =
      cappedReflection f x c₂ p := by
  obtain ⟨l, rfl⟩ := ofSegments_surjective p
  apply TauCeti.PLPath.ext
  simp only [cappedReflection_ofSegments, minHeight_ofSegments, segments_ofSegments,
    normalize_reflectRecords_reflectRecords_of_le hx hc]

/-- Closed-form formula for iterated raising: for any path `p` and any `n : ℕ` within the raising
bound `(n : 𝕜) ≤ -p.minHeight f`, applying `raise f x` `n` times yields the reversal of the capped
reflection of `p.reverse` at cap `p.minHeight f - f p.endpoint + n`. -/
theorem raiseIter_eq_some_reverse_cappedReflection (hx : f x = 2) (n : ℕ) (p : PLPath 𝕜 V)
    (hn : (n : 𝕜) ≤ -p.minHeight f) :
    raiseIter f x n p =
      some (cappedReflection f x (p.minHeight f - f p.endpoint + n) p.reverse).reverse :=
  raiseIter_eq_some_reverse_cappedReflection_reverse hx p hn

end Composition

section Dilation

variable {𝕜 V : Type*} [Field 𝕜]

section MapSmulInjective

variable [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Scaling a piecewise-linear path by a nonzero scalar `a : 𝕜` is injective. -/
theorem map_smul_injective {a : 𝕜} (ha : a ≠ 0) :
    Function.Injective (fun p : PLPath 𝕜 V ↦ p.map (a • LinearMap.id)) := by
  intro p q h
  have hinv := congrArg (fun r : PLPath 𝕜 V ↦ r.map (a⁻¹ • LinearMap.id)) h
  have hcomp : (a⁻¹ • (LinearMap.id : V →ₗ[𝕜] V)).comp (a • LinearMap.id) = LinearMap.id := by
    ext v
    simp [inv_smul_smul₀ ha]
  simpa only [map_map, hcomp, map_id] using hinv

end MapSmulInjective

section Witness

/-- Non-vacuity witness on `PLPath ℚ ℚ`: a two-segment path on which capped reflections at caps `1`
and `2` both act nontrivially and compose via
`PaperLib.PLPath.cappedReflection_cappedReflection_of_le`. -/
theorem exists_nontrivial_cappedReflection_composition :
    ∃ (f : Dual ℚ ℚ) (x : ℚ) (p : PLPath ℚ ℚ),
      f x = 2 ∧
      cappedReflection f x 1 p ≠ p ∧
      cappedReflection f x 2 p ≠ cappedReflection f x 1 p ∧
      cappedReflection f x (2 - 2 * max 0 (1 - p.minHeight f))
        (cappedReflection f x 1 p) = cappedReflection f x 2 p := by
  let f : Dual ℚ ℚ := (2 : ℚ) • LinearMap.id
  let p : PLPath ℚ ℚ := ofSegments ℚ [(-1 / 2 : ℚ), 2]
  have hx : f 1 = 2 := by simp [f]
  have hmin : p.minHeight f = -1 := by
    rw [minHeight_ofSegments]
    simp [f]
    norm_num
  have hend : p.endpoint = 3 / 2 := by
    rw [endpoint_ofSegments]
    norm_num
  have h1 : (cappedReflection f 1 1 p).endpoint = -1 / 2 := by
    rw [endpoint_cappedReflection, hend, hmin]
    simp [f]
    norm_num
  have h2 : (cappedReflection f 1 2 p).endpoint = -3 / 2 := by
    rw [endpoint_cappedReflection, hend, hmin]
    simp [f]
    norm_num
  refine ⟨f, 1, p, hx, ?_, ?_, cappedReflection_cappedReflection_of_le hx (by norm_num) p⟩
  · intro heq
    have := congrArg endpoint heq
    rw [h1, hend] at this
    norm_num at this
  · intro heq
    have := congrArg endpoint heq
    rw [h2, h1] at this
    norm_num at this

end Witness

end Dilation

end PaperLib.PLPath

namespace PaperLib.LSPath

open Module RootPairing TauCeti TauCeti.LSPath

section Similarity

variable {ι M N 𝕜 V : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

omit [Finite ι] [P.IsReduced] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem apply_root_eq_two {f : M →+ V} {i : b.support} {F : Dual 𝕜 V}
    (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜)) : F (f (P.root i)) = 2 := by
  rw [hF, P.root_coroot'_eq_pairing, P.pairing_same, Int.cast_ofNat]

/-- Multi-step similarity for lowering on realized Lakshmibai–Seshadri paths: applying `(k * n)`
lowering steps along `αᵢ` to `(π.stretch n hn).toPLPath 𝕜 f` dilates `k` lowering steps on
`π.toPLPath 𝕜 f`. -/
theorem lowerIter_mul_toPLPath_stretch (π : LSPath P b lam) (k n : ℕ) (hn : 0 < n) (f : M →+ V)
    (i : b.support) (F : Dual 𝕜 V) (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜)) :
    PLPath.lowerIter F (f (P.root i)) (k * n) ((π.stretch n hn).toPLPath 𝕜 f) =
      (PLPath.lowerIter F (f (P.root i)) k (π.toPLPath 𝕜 f)).map
        (fun q ↦ q.map ((n : 𝕜) • LinearMap.id)) := by
  rw [toPLPath_stretch, Nat.mul_comm k n,
    PLPath.lowerIter_mul_map_natCast_smul (apply_root_eq_two hF) hn k]

/-- Multi-step similarity for raising on realized Lakshmibai–Seshadri paths: applying `(k * n)`
raising steps along `αᵢ` to `(π.stretch n hn).toPLPath 𝕜 f` dilates `k` raising steps on
`π.toPLPath 𝕜 f`. -/
theorem raiseIter_mul_toPLPath_stretch (π : LSPath P b lam) (k n : ℕ) (hn : 0 < n) (f : M →+ V)
    (i : b.support) (F : Dual 𝕜 V) (hF : ∀ m, F (f m) = (P.coroot' i m : 𝕜)) :
    PLPath.raiseIter F (f (P.root i)) (k * n) ((π.stretch n hn).toPLPath 𝕜 f) =
      (PLPath.raiseIter F (f (P.root i)) k (π.toPLPath 𝕜 f)).map
        (fun q ↦ q.map ((n : 𝕜) • LinearMap.id)) := by
  rw [toPLPath_stretch, Nat.mul_comm k n,
    PLPath.raiseIter_mul_map_natCast_smul (apply_root_eq_two hF) hn k]

end Similarity

section StretchRange

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

/-- **Characterization of the image of `LSPath.stretch`**: a Lakshmibai–Seshadri path `ρ` of shape
`n • lam` (`n > 0`) is the `n`-stretch of a Lakshmibai–Seshadri path of shape `lam` if and only if
every internal break `ρ.time j.castSucc.succ` admits an `a`-chain for `lam` between the minimal
coset representatives `(ρ.dir j.castSucc).1` and `(ρ.dir j.succ).1`. -/
theorem mem_range_stretch_iff {n : ℕ} (hn : 0 < n) (ρ : LSPath P b (n • lam)) :
    ρ ∈ Set.range (fun π : LSPath P b lam ↦ π.stretch n hn) ↔
      ∀ j : Fin ρ.length,
        ∃ C : (weylCoxeterSystem P b).MinimalCosetRepChain (P.wallIndices b lam),
          C.head.1 = (ρ.dir j.castSucc).1 ∧ C.last.1 = (ρ.dir j.succ).1 ∧
            IsAChain (ρ.time j.castSucc.succ) lam C := by
  constructor
  · rintro ⟨π, rfl⟩ j
    let j' : Fin π.length := j.cast (π.length_stretch n hn)
    obtain ⟨C, hhead, hlast, hC⟩ := π.exists_isAChain j'
    refine ⟨C, ?_, ?_, ?_⟩
    · rw [congrArg Subtype.val hhead, dir_stretch]
      rfl
    · rw [congrArg Subtype.val hlast, dir_stretch]
      rfl
    · rw [time_stretch]
      exact hC
  · intro h
    let unlift := (P.minimalCosetRepNsmulEquiv b lam n hn.ne').symm
    have hunlift : ∀ w, (unlift w).1 = w.1 :=
      P.coe_minimalCosetRepNsmulEquiv_symm b lam n hn.ne'
    have hchain (j : Fin ρ.length) :
        ∃ C : (weylCoxeterSystem P b).MinimalCosetRepChain (P.wallIndices b lam),
          C.head = unlift (ρ.dir j.castSucc) ∧ C.last = unlift (ρ.dir j.succ) ∧
            IsAChain (ρ.time j.castSucc.succ) lam C := by
      obtain ⟨C, hhead, hlast, hC⟩ := h j
      exact ⟨C, Subtype.ext (hhead.trans (hunlift _).symm),
        Subtype.ext (hlast.trans (hunlift _).symm), hC⟩
    let π : LSPath P b lam :=
      { length := ρ.length
        dir := fun j ↦ unlift (ρ.dir j)
        time := ρ.time
        time_zero := ρ.time_zero
        time_last := ρ.time_last
        strictMono_time := ρ.strictMono_time
        dir_succ_ne := fun j heq ↦ ρ.dir_succ_ne j (unlift.injective heq)
        exists_isAChain := hchain }
    refine ⟨π, ?_⟩
    apply TauCeti.LSPath.ext
    · apply List.map_injective_iff.mpr Subtype.val_injective
      simp only [List.map_ofFn, Function.comp_def, ofFn_dir_stretch, π, hunlift]
    · simp only [ofFn_time_stretch, π]

/-- For a dominant weight `lam`, a Lakshmibai–Seshadri path `ρ` of shape `n • lam` (`n > 0`) lies
in the image of `LSPath.stretch n hn` if and only if at every internal break the denominator of
`ρ.time j.castSucc.succ` divides the interval bond gcd `intervalBondGcd b lam` of the adjacent
directions for shape `lam`. -/
theorem mem_range_stretch_iff_den_dvd_intervalBondGcd
    (hlam : lam ∈ dominantChamber P b) {n : ℕ} (hn : 0 < n) (ρ : LSPath P b (n • lam)) :
    ρ ∈ Set.range (fun π : LSPath P b lam ↦ π.stretch n hn) ↔
      ∀ j : Fin ρ.length,
        (ρ.time j.castSucc.succ).den ∣
          intervalBondGcd b lam (ρ.dir j.castSucc).1 (ρ.dir j.succ).1 := by
  rw [mem_range_stretch_iff hn]
  refine forall_congr' fun j ↦ ?_
  have hx : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
      (ρ.dir j.castSucc).1 := by
    simpa only [P.wallIndices_nsmul b hn.ne' lam] using (ρ.dir j.castSucc).2
  have hy : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam)
      (ρ.dir j.succ).1 := by
    simpa only [P.wallIndices_nsmul b hn.ne' lam] using (ρ.dir j.succ).2
  exact exists_isAChain_iff_den_dvd_intervalBondGcd hlam hx hy (ρ.bruhatLE_dir_succ j)

end StretchRange

section Witness

private def a1SimpleIdx : (DynkinType.typeASimplyConnectedBase 1).support :=
  ⟨DynkinType.typeASimpleIndex 1 0,
    DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩

private theorem coroot'_a1SimpleIdx_single :
    (DynkinType.typeASimplyConnectedRootDatum 1).coroot' a1SimpleIdx (Pi.single 0 1) = 1 := by
  rw [LinearMap.flip_apply, DynkinType.toLinearMap_typeASimplyConnectedRootDatum]
  change (Pi.single 0 1 : Fin 1 → ℤ) ⬝ᵥ
    (DynkinType.typeASimplyConnectedRootDatum 1).coroot (DynkinType.typeASimpleIndex 1 0) = 1
  rw [DynkinType.coroot_typeASimpleIndex]
  simp

private theorem single_mem_dominantChamber_typeA_one :
    (Pi.single 0 1 : Fin 1 → ℤ) ∈ dominantChamber (DynkinType.typeASimplyConnectedRootDatum 1)
      (DynkinType.typeASimplyConnectedBase 1) := by
  rw [mem_dominantChamber]
  intro k hk
  have hklt : (k : ℕ) < 1 := DynkinType.mem_typeASimplyConnectedBase_support.mp hk
  have hk0 : k = a1SimpleIdx := Fin.ext (by simp [a1SimpleIdx]; omega)
  rw [hk0, coroot'_a1SimpleIdx_single]
  omega

/-- Positive and negative witnesses on the simply connected type `A₁` root datum: for fundamental
weight `ω₁ = Pi.single 0 1`, `LSPath P b (2 • ω₁)` contains both a path in the image of
`stretch 2` (namely `straight (2 • ω₁)`) and a path outside the image of `stretch 2` (namely the
two-direction path `simple` with break `a = 1/2`, since `(1/2) * ⟨ω₁, α₁^∨⟩ = 1/2 ∉ ℤ`). -/
theorem exists_mem_and_exists_notMem_range_stretch :
    (∃ ρ : LSPath (DynkinType.typeASimplyConnectedRootDatum 1)
        (DynkinType.typeASimplyConnectedBase 1) (2 • Pi.single 0 1),
      ρ ∈ Set.range (fun π : LSPath (DynkinType.typeASimplyConnectedRootDatum 1)
          (DynkinType.typeASimplyConnectedBase 1) (Pi.single 0 1) ↦
        π.stretch 2 Nat.two_pos)) ∧
    (∃ ρ : LSPath (DynkinType.typeASimplyConnectedRootDatum 1)
        (DynkinType.typeASimplyConnectedBase 1) (2 • Pi.single 0 1),
      ρ ∉ Set.range (fun π : LSPath (DynkinType.typeASimplyConnectedRootDatum 1)
          (DynkinType.typeASimplyConnectedBase 1) (Pi.single 0 1) ↦
        π.stretch 2 Nat.two_pos)) := by
  refine ⟨⟨straight (2 • Pi.single 0 1), straight (Pi.single 0 1),
      stretch_straight (Pi.single 0 1) 2 Nat.two_pos⟩, ?_⟩
  have := (DynkinType.typeASimplyConnectedRootDatum 1).flip_isReduced
  have hcor1 : (DynkinType.typeASimplyConnectedRootDatum 1).coroot' a1SimpleIdx
      (Pi.single 0 1) ≠ 0 := by rw [coroot'_a1SimpleIdx_single]; omega
  have hcor2 : (DynkinType.typeASimplyConnectedRootDatum 1).coroot' a1SimpleIdx
      (2 • Pi.single 0 1) = 2 := by
    rw [map_nsmul, coroot'_a1SimpleIdx_single]
    rfl
  have hne2 : (DynkinType.typeASimplyConnectedRootDatum 1).coroot' a1SimpleIdx
      (2 • Pi.single 0 1) ≠ 0 := by omega
  have ha : ∃ z : ℤ, (1 / 2 : ℚ) *
      (DynkinType.typeASimplyConnectedRootDatum 1).coroot' a1SimpleIdx
        (2 • Pi.single 0 1) = z :=
    ⟨1, by rw [hcor2]; norm_num⟩
  refine ⟨simple (P := DynkinType.typeASimplyConnectedRootDatum 1)
      (b := DynkinType.typeASimplyConnectedBase 1) (lam := 2 • Pi.single 0 1)
      a1SimpleIdx hne2 (1 / 2 : ℚ) (by norm_num) (by norm_num) ha, fun h ↦ ?_⟩
  rw [mem_range_stretch_iff_den_dvd_intervalBondGcd single_mem_dominantChamber_typeA_one
    Nat.two_pos] at h
  have h0 := h ⟨0, by simp⟩
  have hcov := minimalCosetRepCovBy_one_simple_of_coroot'_ne_zero
    (b := DynkinType.typeASimplyConnectedBase 1) hcor1
  have ht : (simple (P := DynkinType.typeASimplyConnectedRootDatum 1)
      (b := DynkinType.typeASimplyConnectedBase 1) (lam := 2 • Pi.single 0 1)
      a1SimpleIdx hne2 (1 / 2 : ℚ) (by norm_num) (by norm_num) ha).time
      (Fin.succ (Fin.castSucc ⟨0, by simp⟩)) = 1 / 2 :=
    (congrArg _ (Fin.ext (by simp))).trans time_simple_one
  have hd0 : ((simple (P := DynkinType.typeASimplyConnectedRootDatum 1)
      (b := DynkinType.typeASimplyConnectedBase 1) (lam := 2 • Pi.single 0 1)
      a1SimpleIdx hne2 (1 / 2 : ℚ) (by norm_num) (by norm_num) ha).dir
      (Fin.castSucc ⟨0, by simp⟩)).1 =
      (weylCoxeterSystem (DynkinType.typeASimplyConnectedRootDatum 1)
        (DynkinType.typeASimplyConnectedBase 1)).simple a1SimpleIdx := by
    refine (congrArg (fun k ↦ ((simple (P := DynkinType.typeASimplyConnectedRootDatum 1)
      (b := DynkinType.typeASimplyConnectedBase 1) (lam := 2 • Pi.single 0 1)
      a1SimpleIdx hne2 (1 / 2 : ℚ) (by norm_num) (by norm_num) ha).dir k).1)
      (a₂ := 0) (Fin.ext ?_)).trans dir_simple_zero
    simp
  have hd1 : ((simple (P := DynkinType.typeASimplyConnectedRootDatum 1)
      (b := DynkinType.typeASimplyConnectedBase 1) (lam := 2 • Pi.single 0 1)
      a1SimpleIdx hne2 (1 / 2 : ℚ) (by norm_num) (by norm_num) ha).dir
      (Fin.succ ⟨0, by simp⟩)).1 = 1 := by
    refine (congrArg (fun k ↦ ((simple (P := DynkinType.typeASimplyConnectedRootDatum 1)
      (b := DynkinType.typeASimplyConnectedBase 1) (lam := 2 • Pi.single 0 1)
      a1SimpleIdx hne2 (1 / 2 : ℚ) (by norm_num) (by norm_num) ha).dir k).1)
      (a₂ := 1) (Fin.ext ?_)).trans dir_simple_one
    simp
  rw [ht, hd0, hd1,
    intervalBondGcd_of_minimalCosetRepCovBy single_mem_dominantChamber_typeA_one hcov,
    reflectionBond_simple_smul_one_smul, coroot'_a1SimpleIdx_single] at h0
  norm_num at h0

end Witness

end PaperLib.LSPath

end
