module

public import PaperLib.Geometry.Discrete.Delone.LocalRegularity

/-!
# Open Conjectures on the Growth of the Delone Regularity Radius

Canonical open-conjecture `Prop` definitions, one-dimensional stabilization and lower-bound
witnesses, boundary equivalences across `d ≥ 1`, and conditional implications for the universal
regularity radius `ρ̂_d(r, R)` of Euclidean `(r, R)`-Delone sets, following Dolbilin, Garber,
Schulte, and Senechal (*Discrete & Computational Geometry* 72 (2024), 1397–1415).

## Main declarations

- `PaperLib.EuclideanGeometry.IsDeloneSet.isClusterIsometric_of_lt`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.two_mul_r_le_familyRegularityRadius`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.two_mul_r_le_regularityRadius`
- `PaperLib.EuclideanGeometry.finite_deloneClusterGroup_one`,
  `PaperLib.EuclideanGeometry.natCard_deloneClusterGroup_one_le_two`,
  `PaperLib.EuclideanGeometry.deloneClusterOmega_one_le_one`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_one_le_six_mul_R`,
  `PaperLib.EuclideanGeometry.regularityRadius_one_le_six_mul_R`
- `PaperLib.EuclideanGeometry.asymmetricLineDelone`,
  `PaperLib.EuclideanGeometry.isDeloneSet_asymmetricLineDelone`,
  `PaperLib.EuclideanGeometry.isExactDeloneParams_asymmetricLineDelone`,
  `PaperLib.EuclideanGeometry.not_isRegularSystem_asymmetricLineDelone`,
  `PaperLib.EuclideanGeometry.two_mul_r_le_regularityRadius_one`,
  `PaperLib.EuclideanGeometry.le_regularityRadius_one_half`,
  `PaperLib.EuclideanGeometry.one_le_regularityRadius_one`,
  `PaperLib.EuclideanGeometry.half_le_regularityRadius_one`
- `PaperLib.EuclideanGeometry.DeloneRegularityWeakConjecture`,
  `PaperLib.EuclideanGeometry.DeloneRegularityStrongConjecture`,
  `PaperLib.EuclideanGeometry.DeloneClusterGroupOrderConjecture`
- `PaperLib.EuclideanGeometry.DeloneRegularityStrongConjecture.toWeak`,
  `PaperLib.EuclideanGeometry.DeloneRegularityWeakConjecture.iff_exists_max_one_logb`,
  `PaperLib.EuclideanGeometry.DeloneRegularityStrongConjecture.iff_exists_max_one_logb`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_le_six_mul_of_natCard_le`,
  `PaperLib.EuclideanGeometry.eventually_regularityRadius_le_of_clusterGroupOrderConjecture`,
  `PaperLib.EuclideanGeometry.exists_eventually_regularityRadius_le_of_clusterGroupOrderConjecture`,
  `PaperLib.EuclideanGeometry.deloneRegularityStrongConjecture_of_forall_natCard_le`,
  `PaperLib.EuclideanGeometry.deloneRegularityStrongConjecture_of_clusterGroupOrderConjecture`

## References

- N. P. Dolbilin, J. C. Lagarias, and M. Senechal, *Multiregular Point Systems*, Discrete Comput.
  Geom. 20 (1998), 477–498. DOI: 10.1007/pl00009397.
- I. A. Baburin, M. Bouniaev, N. Dolbilin, N. Yu. Erokhovets, A. Garber, S. V. Krivovichev, and
  E. Schulte, *On the origin of crystallinity: a lower bound for the regularity radius of Delone
  sets*, Acta Crystallogr. Sect. A 74 (2018), 616–629. DOI: 10.1107/s2053273318012135.
- N. Dolbilin, A. Garber, E. Schulte, and M. Senechal, *Bounds for the Regularity Radius of Delone
  Sets*, Discrete Comput. Geom. 72 (2024), 1397–1415. DOI: 10.1007/s00454-024-00666-6.
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### Sub-`2r` cluster isometricity and general non-regular lower bounds -/

section SubTwoR

/-- Every `(r, R)`-Delone set in a real seminormed space is `ρ`-cluster-isometric for every radius
`0 ≤ ρ < 2 * r`, since all `ρ`-clusters reduce to singletons. -/
theorem IsDeloneSet.isClusterIsometric_of_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {r R ρ : ℝ} {X : Set E} (hX : IsDeloneSet r R X)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 2 * r) :
    IsClusterIsometric X ρ := by
  rw [isClusterIsometric_iff]
  intro x hx x' hx'
  rw [areEquivalentClusters_iff, hX.deloneCluster_eq_singleton_of_lt hρ0 hρ hx,
    hX.deloneCluster_eq_singleton_of_lt hρ0 hρ hx']
  let g : E ≃ᵢ E :=
    { toFun := fun z ↦ z + (x' - x)
      invFun := fun z ↦ z - (x' - x)
      left_inv := fun z ↦ add_sub_cancel_right z (x' - x)
      right_inv := fun z ↦ sub_add_cancel z (x' - x)
      isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ dist_add_right z₁ z₂ (x' - x) }
  refine ⟨g, add_sub_cancel x x', ?_⟩
  rw [Set.image_singleton]
  exact congrArg Set.singleton (add_sub_cancel x x')

/-- If a family `ℱ` of subsets of `ℝ^d` contains at least one `(r, R)`-Delone set that is not a
regular system, then `2 * r ≤ familyRegularityRadius d r R ℱ`. -/
theorem IsDeloneSet.two_mul_r_le_familyRegularityRadius {d : ℕ} {r R : ℝ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsDeloneSet r R X) (hXℱ : X ∈ ℱ) (hnot : ¬ IsRegularSystem X) :
    2 * r ≤ familyRegularityRadius d r R ℱ := by
  by_contra! hlt
  have hnonneg : 0 ≤ familyRegularityRadius d r R ℱ := familyRegularityRadius_nonneg d r R ℱ
  set ρ : ℝ := (familyRegularityRadius d r R ℱ + 2 * r) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith [hX.pos_r]
  have hρ_lt : ρ < 2 * r := by dsimp [ρ]; linarith
  have hgt : familyRegularityRadius d r R ℱ < ρ := by dsimp [ρ]; linarith
  exact hnot (isRegularSystem_of_gt_familyRegularityRadius hgt hXℱ hX
    (hX.isClusterIsometric_of_lt hρ0 hρ_lt))

/-- If there exists an `(r, R)`-Delone set in `ℝ^d` that is not a regular system, then
`2 * r ≤ regularityRadius d r R`. -/
theorem IsDeloneSet.two_mul_r_le_regularityRadius {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X) (hnot : ¬ IsRegularSystem X) :
    2 * r ≤ regularityRadius d r R := by
  rw [regularityRadius_def]
  exact hX.two_mul_r_le_familyRegularityRadius (Set.mem_univ X) hnot

end SubTwoR

/-! ### One-dimensional stabilizer bounds, `6R` upper bound, and periodic mod-`5` witness -/

section DimensionOne

private def pt1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ t

private lemma ofLp_pt1 (t : ℝ) : (pt1 t).ofLp 0 = t := rfl

private lemma eq_pt1 (x : EuclideanSpace ℝ (Fin 1)) : x = pt1 (x.ofLp 0) := by
  ext i
  fin_cases i
  rfl

private lemma pt1_injective : Function.Injective pt1 := fun a b h ↦ by
  simpa [ofLp_pt1] using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h

private lemma dist_eq_abs_ofLp (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x.ofLp 0 - y.ofLp 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

private lemma dist_pt1 (a b : ℝ) : dist (pt1 a) (pt1 b) = |a - b| :=
  dist_eq_abs_ofLp (pt1 a) (pt1 b)

private lemma isometryEquiv_fin_one_step (x : EuclideanSpace ℝ (Fin 1))
    {g : EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)} (hgx : g x = x) :
    (g (pt1 (x.ofLp 0 + 1))).ofLp 0 = x.ofLp 0 + 1 ∨
      (g (pt1 (x.ofLp 0 + 1))).ofLp 0 = x.ofLp 0 - 1 := by
  have hd : dist (g (pt1 (x.ofLp 0 + 1))) x = 1 := by
    rw [← hgx, g.dist_eq, hgx, dist_eq_abs_ofLp, ofLp_pt1]
    norm_num
  rw [dist_eq_abs_ofLp] at hd
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hd with hpos | hneg
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private lemma isometryEquiv_fin_one_eq_of_fix_and_step (x : EuclideanSpace ℝ (Fin 1))
    {g₁ g₂ : EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)}
    (hg₁ : g₁ x = x) (hg₂ : g₂ x = x)
    (hstep : (g₁ (pt1 (x.ofLp 0 + 1))).ofLp 0 = (g₂ (pt1 (x.ofLp 0 + 1))).ofLp 0) :
    g₁ = g₂ := by
  ext y i
  fin_cases i
  change (g₁ y).ofLp 0 = (g₂ y).ofLp 0
  set x₁ : EuclideanSpace ℝ (Fin 1) := pt1 (x.ofLp 0 + 1)
  set t : ℝ := y.ofLp 0 - x.ofLp 0
  set s₁ : ℝ := (g₁ y).ofLp 0 - x.ofLp 0
  set s₂ : ℝ := (g₂ y).ofLp 0 - x.ofLp 0
  have hs₁_abs : |s₁| = |t| := by
    have h := g₁.dist_eq y x
    rwa [hg₁, dist_eq_abs_ofLp, dist_eq_abs_ofLp] at h
  have hs₂_abs : |s₂| = |t| := by
    have h := g₂.dist_eq y x
    rwa [hg₂, dist_eq_abs_ofLp, dist_eq_abs_ofLp] at h
  have hs_sq : s₁ ^ 2 = s₂ ^ 2 := by
    rw [← sq_abs s₁, ← sq_abs s₂, hs₁_abs, hs₂_abs]
  have hs_eq : s₁ = s₂ := by
    rcases isometryEquiv_fin_one_step x hg₁ with h₁ | h₁
    · have h₂ : (g₂ x₁).ofLp 0 = x.ofLp 0 + 1 := hstep.symm.trans h₁
      have hd₁ : |s₁ - 1| = |t - 1| := by
        have h := g₁.dist_eq y x₁
        rw [dist_eq_abs_ofLp, dist_eq_abs_ofLp, h₁, ofLp_pt1] at h
        convert h using 2 <;> ring
      have hd₂ : |s₂ - 1| = |t - 1| := by
        have h := g₂.dist_eq y x₁
        rw [dist_eq_abs_ofLp, dist_eq_abs_ofLp, h₂, ofLp_pt1] at h
        convert h using 2 <;> ring
      have hd_sq : (s₁ - 1) ^ 2 = (s₂ - 1) ^ 2 := by
        rw [← sq_abs (s₁ - 1), ← sq_abs (s₂ - 1), hd₁, hd₂]
      linarith
    · have h₂ : (g₂ x₁).ofLp 0 = x.ofLp 0 - 1 := hstep.symm.trans h₁
      have hd₁ : |s₁ + 1| = |t - 1| := by
        have h := g₁.dist_eq y x₁
        rw [dist_eq_abs_ofLp, dist_eq_abs_ofLp, h₁, ofLp_pt1] at h
        convert h using 2 <;> ring
      have hd₂ : |s₂ + 1| = |t - 1| := by
        have h := g₂.dist_eq y x₁
        rw [dist_eq_abs_ofLp, dist_eq_abs_ofLp, h₂, ofLp_pt1] at h
        convert h using 2 <;> ring
      have hd_sq : (s₁ + 1) ^ 2 = (s₂ + 1) ^ 2 := by
        rw [← sq_abs (s₁ + 1), ← sq_abs (s₂ + 1), hd₁, hd₂]
      linarith
  dsimp [s₁, s₂] at hs_eq
  linarith

private lemma exists_injective_deloneClusterGroup_one_to_bool
    (X : Set (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) :
    ∃ φ : deloneClusterGroup X x ρ → Bool, Function.Injective φ := by
  classical
  refine ⟨fun g ↦ decide ((g.1 (pt1 (x.ofLp 0 + 1))).ofLp 0 = x.ofLp 0 + 1), ?_⟩
  intro g₁ g₂ hφ
  apply Subtype.ext
  have hg₁ : g₁.1 x = x := (mem_deloneClusterGroup_iff.mp g₁.2).1
  have hg₂ : g₂.1 x = x := (mem_deloneClusterGroup_iff.mp g₂.2).1
  refine isometryEquiv_fin_one_eq_of_fix_and_step x hg₁ hg₂ ?_
  have heq_iff :
      (g₁.1 (pt1 (x.ofLp 0 + 1))).ofLp 0 = x.ofLp 0 + 1 ↔
        (g₂.1 (pt1 (x.ofLp 0 + 1))).ofLp 0 = x.ofLp 0 + 1 :=
    decide_eq_decide.mp hφ
  rcases isometryEquiv_fin_one_step x hg₁ with h₁ | h₁
  · exact h₁.trans (heq_iff.mp h₁).symm
  · rcases isometryEquiv_fin_one_step x hg₂ with h₂ | h₂
    · linarith [heq_iff.mpr h₂]
    · exact h₁.trans h₂.symm

/-- Every cluster group `deloneClusterGroup X x ρ` in `ℝ^1` is finite (for arbitrary `X`, `x`, and
`ρ`). -/
theorem finite_deloneClusterGroup_one (X : Set (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) :
    Finite (deloneClusterGroup X x ρ) :=
  let ⟨φ, hφ⟩ := exists_injective_deloneClusterGroup_one_to_bool X x ρ
  Finite.of_injective φ hφ

/-- Every cluster group `deloneClusterGroup X x ρ` in `ℝ^1` has cardinality at most `2`. -/
theorem natCard_deloneClusterGroup_one_le_two (X : Set (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) :
    Nat.card (deloneClusterGroup X x ρ) ≤ 2 := by
  obtain ⟨φ, hφ⟩ := exists_injective_deloneClusterGroup_one_to_bool X x ρ
  exact (Nat.card_le_card_of_injective φ hφ).trans_eq (by simp)

/-- In `ℝ^1`, the prime-factor multiplicity `deloneClusterOmega X x ρ` is at most `1`. -/
theorem deloneClusterOmega_one_le_one (X : Set (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) :
    deloneClusterOmega X x ρ ≤ 1 := by
  have _ : Finite (deloneClusterGroup X x ρ) := finite_deloneClusterGroup_one X x ρ
  have hpow : 2 ^ deloneClusterOmega X x ρ ≤ 2 ^ 1 := by
    rw [pow_one, deloneClusterOmega_def]
    exact (two_pow_groupPrimeFactorCount_le Nat.card_pos).trans
      (natCard_deloneClusterGroup_one_le_two X x ρ)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

/-- Unconditional `r`-independent upper bound `familyRegularityRadius 1 r R ℱ ≤ 6 * R` for every
family `ℱ` of subsets of `ℝ^1` and parameters `0 < r ≤ R`. -/
theorem familyRegularityRadius_one_le_six_mul_R {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin 1)))) :
    familyRegularityRadius 1 r R ℱ ≤ 6 * R := by
  have hle := familyRegularityRadius_le_tower hr hrR zero_le_one (ℱ := ℱ) fun X _ hX _ ↦
    let ⟨x, hx⟩ := hX.nonempty
    ⟨x, hx, by exact_mod_cast deloneClusterOmega_one_le_one X x (2 * R)⟩
  linarith

/-- Unconditional `r`-independent upper bound `regularityRadius 1 r R ≤ 6 * R` in dimension `1` for
all `0 < r ≤ R`. -/
theorem regularityRadius_one_le_six_mul_R {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    regularityRadius 1 r R ≤ 6 * R := by
  rw [regularityRadius_def]
  exact familyRegularityRadius_one_le_six_mul_R hr hrR Set.univ

/-- Periodic asymmetric Delone set `{ n * R | n ∈ ℤ, n % 5 ∈ {0, 1, 3} }` in `ℝ^1` with spacing
pattern `(R, 2R, 2R)` of period `5R`. -/
def asymmetricLineDelone (R : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | ∃ n : ℤ, (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 3) ∧ x = WithLp.toLp 2 fun _ ↦ (n : ℝ) * R }

theorem asymmetricLineDelone_def (R : ℝ) :
    asymmetricLineDelone R =
      { x | ∃ n : ℤ, (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 3) ∧
        x = WithLp.toLp 2 fun _ ↦ (n : ℝ) * R } := by
  rfl

@[grind =]
theorem mem_asymmetricLineDelone_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ asymmetricLineDelone R ↔
      ∃ n : ℤ, (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 3) ∧ x = WithLp.toLp 2 fun _ ↦ (n : ℝ) * R :=
  Iff.rfl

/-- Whenever `0 < r` and `2 * r ≤ R`, `asymmetricLineDelone R` is an `(r, R)`-Delone set in `ℝ^1`.
-/
theorem isDeloneSet_asymmetricLineDelone {r R : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ R) :
    IsDeloneSet r R (asymmetricLineDelone R) := by
  have hR : 0 < R := by linarith
  rw [isDeloneSet_iff_isSpherePacking]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [_root_.EuclideanGeometry.isSpherePacking_iff]
    refine ⟨hr, ?_⟩
    rintro _ ⟨n₁, _, rfl⟩ _ ⟨n₂, _, rfl⟩ hne
    have hn_ne : n₁ ≠ n₂ := fun h ↦ hne (by subst h; rfl)
    have habs_int : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
      have hz : (1 : ℤ) ≤ |n₁ - n₂| := Int.one_le_abs (sub_ne_zero.mpr hn_ne)
      exact_mod_cast hz
    change 2 * r ≤ dist (pt1 ((n₁ : ℝ) * R)) (pt1 ((n₂ : ℝ) * R))
    rw [dist_pt1, ← sub_mul, abs_mul, abs_of_pos hR]
    nlinarith
  · intro y
    let t : ℝ := y.ofLp 0 / R
    let m : ℤ := ⌊t⌋
    have hm_le : (m : ℝ) ≤ t := Int.floor_le t
    have hm_lt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
    have hmod : (m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 3) ∨
        ((m + 1) % 5 = 0 ∨ (m + 1) % 5 = 1 ∨ (m + 1) % 5 = 3) := by omega
    rcases hmod with hm | hm1
    · refine ⟨pt1 ((m : ℝ) * R), ⟨m, hm, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_eq_abs_ofLp, ofLp_pt1]
      have hy : y.ofLp 0 = t * R := (div_mul_cancel₀ (y.ofLp 0) hR.ne').symm
      rw [hy, ← sub_mul, abs_mul, abs_of_pos hR]
      have habs : |(m : ℝ) - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    · refine ⟨pt1 (((m + 1 : ℤ) : ℝ) * R), ⟨m + 1, hm1, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_eq_abs_ofLp, ofLp_pt1, Int.cast_add, Int.cast_one]
      have hy : y.ofLp 0 = t * R := (div_mul_cancel₀ (y.ofLp 0) hR.ne').symm
      rw [hy, ← sub_mul, abs_mul, abs_of_pos hR]
      have habs : |(m : ℝ) + 1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith

/-- For every `R > 0`, `asymmetricLineDelone R` has exact Delone parameters `(R / 2, R)` in `ℝ^1`.
-/
theorem isExactDeloneParams_asymmetricLineDelone {R : ℝ} (hR : 0 < R) :
    IsExactDeloneParams (R / 2) R (asymmetricLineDelone R) := by
  rw [isExactDeloneParams_iff]
  refine ⟨isDeloneSet_asymmetricLineDelone (half_pos hR) (by linarith),
    fun r' hr' hsub ↦ ?_, fun R' _hR'0 hR' hcov ↦ ?_⟩
  · let p₀ : EuclideanSpace ℝ (Fin 1) := pt1 ((0 : ℤ) * R)
    let p₁ : EuclideanSpace ℝ (Fin 1) := pt1 ((1 : ℤ) * R)
    let mid : EuclideanSpace ℝ (Fin 1) := pt1 (R / 2)
    have hp₀ : p₀ ∈ asymmetricLineDelone R ∩ Metric.ball mid r' := by
      refine ⟨⟨0, Or.inl rfl, rfl⟩, Metric.mem_ball.mpr ?_⟩
      rw [dist_pt1]
      norm_num
      rwa [abs_of_pos (half_pos hR)]
    have hp₁ : p₁ ∈ asymmetricLineDelone R ∩ Metric.ball mid r' := by
      refine ⟨⟨1, Or.inr (Or.inl rfl), rfl⟩, Metric.mem_ball.mpr ?_⟩
      dsimp [p₁, mid]
      rw [dist_pt1, Int.cast_one, show (1 : ℝ) * R - R / 2 = R / 2 by ring,
        abs_of_pos (half_pos hR)]
      exact hr'
    have heq : p₀ = p₁ := hsub mid hp₀ hp₁
    have h0R : (0 : ℝ) = R := by
      simpa [p₀, p₁] using pt1_injective heq
    linarith
  · obtain ⟨_, ⟨n, hn_mod, rfl⟩, hn_ball⟩ := hcov (pt1 (2 * R))
    have hn_ne : n ≠ 2 := by omega
    have habs_int : (1 : ℝ) ≤ |(n : ℝ) - 2| := by
      have hz : (1 : ℤ) ≤ |n - 2| := Int.one_le_abs (sub_ne_zero.mpr hn_ne)
      exact_mod_cast hz
    rw [Metric.mem_closedBall] at hn_ball
    change dist (pt1 ((n : ℝ) * R)) (pt1 (2 * R)) ≤ R' at hn_ball
    rw [dist_pt1, ← sub_mul, abs_mul, abs_of_pos hR] at hn_ball
    nlinarith

/-- For `R > 0`, `asymmetricLineDelone R` is not a regular system because its `R`-cluster at `0`
contains two distinct points `{0, R}` whereas its `R`-cluster at `3 * R` is the singleton `{3 * R}`.
-/
theorem not_isRegularSystem_asymmetricLineDelone {R : ℝ} (hR : 0 < R) :
    ¬ IsRegularSystem (asymmetricLineDelone R) := by
  intro hreg
  have hx₀ : pt1 0 ∈ asymmetricLineDelone R :=
    ⟨0, Or.inl rfl, by simp [pt1]⟩
  have hx₁ : pt1 R ∈ asymmetricLineDelone R :=
    ⟨1, Or.inr (Or.inl rfl), by simp [pt1]⟩
  have hx₃ : pt1 (3 * R) ∈ asymmetricLineDelone R :=
    ⟨3, Or.inr (Or.inr rfl), by simp [pt1]⟩
  obtain ⟨g, _, hgC⟩ :=
    areEquivalentClusters_iff.mp (isClusterIsometric_iff.mp (hreg.isClusterIsometric R)
      (pt1 0) hx₀ (pt1 (3 * R)) hx₃)
  have hcl₀_0 : pt1 0 ∈ deloneCluster (asymmetricLineDelone R) (pt1 0) R :=
    self_mem_deloneCluster hx₀ hR.le
  have hcl₀_R : pt1 R ∈ deloneCluster (asymmetricLineDelone R) (pt1 0) R := by
    rw [mem_deloneCluster_iff]
    refine ⟨hx₁, ?_⟩
    rw [dist_pt1, sub_zero, abs_of_pos hR]
  have hsingle : ∀ z ∈ deloneCluster (asymmetricLineDelone R) (pt1 (3 * R)) R,
      z = pt1 (3 * R) := by
    intro z hz
    rcases mem_deloneCluster_iff.mp hz with ⟨⟨n, hn_mod, rfl⟩, hdist⟩
    change dist (pt1 ((n : ℝ) * R)) (pt1 (3 * R)) ≤ R at hdist
    rw [dist_pt1, ← sub_mul, abs_mul, abs_of_pos hR] at hdist
    have habs_le : |(n : ℝ) - 3| ≤ 1 := by nlinarith
    rcases abs_le.mp habs_le with ⟨hlow, hhigh⟩
    have hn_ge : (2 : ℤ) ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (n : ℝ))
    have hn_le : n ≤ 4 := by exact_mod_cast (by linarith : (n : ℝ) ≤ 4)
    have hn_eq : n = 3 := by omega
    subst hn_eq
    simp [pt1]
  have hg0 : g (pt1 0) = pt1 (3 * R) :=
    hsingle (g (pt1 0)) (hgC ▸ ⟨pt1 0, hcl₀_0, rfl⟩)
  have hgR : g (pt1 R) = pt1 (3 * R) :=
    hsingle (g (pt1 R)) (hgC ▸ ⟨pt1 R, hcl₀_R, rfl⟩)
  have h0R : (0 : ℝ) = R := pt1_injective (g.injective (hg0.trans hgR.symm))
  linarith

/-- Whenever `0 < r` and `2 * r ≤ R`, the one-dimensional universal regularity radius satisfies
`2 * r ≤ regularityRadius 1 r R`. -/
theorem two_mul_r_le_regularityRadius_one {r R : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ R) :
    2 * r ≤ regularityRadius 1 r R :=
  (isDeloneSet_asymmetricLineDelone hr h2r).two_mul_r_le_regularityRadius
    (not_isRegularSystem_asymmetricLineDelone (by linarith))

/-- For every `R > 0`, `R ≤ regularityRadius 1 (R / 2) R`. -/
theorem le_regularityRadius_one_half {R : ℝ} (hR : 0 < R) :
    R ≤ regularityRadius 1 (R / 2) R := by
  have h := two_mul_r_le_regularityRadius_one (half_pos hR) (by linarith : 2 * (R / 2) ≤ R)
  linarith

/-- Positive lower bound `1 ≤ regularityRadius 1 (1 / 2) 1` in dimension `1`. -/
theorem one_le_regularityRadius_one : 1 ≤ regularityRadius 1 (1 / 2) 1 :=
  le_regularityRadius_one_half zero_lt_one

/-- Positive lower bound `1 / 2 ≤ regularityRadius 1 (1 / 2) 1` in dimension `1`, demonstrating that
`regularityRadius 1 (1 / 2) 1` is strictly positive despite `Real.logb 2 1 = 0`. -/
theorem half_le_regularityRadius_one : (1 / 2 : ℝ) ≤ regularityRadius 1 (1 / 2) 1 :=
  (by norm_num : (1 / 2 : ℝ) ≤ 1).trans one_le_regularityRadius_one

end DimensionOne

/-! ### Canonical open conjectures on the Delone regularity radius and `2R`-cluster groups -/

section OpenConjectures

/-- The **Weak Regularity-Radius Conjecture** of N. P. Dolbilin, A. Garber, E. Schulte, and
M. Senechal (*Discrete & Computational Geometry* 72 (2024), 1397–1415,
`https://doi.org/10.1007/s00454-024-00666-6`, `arXiv:2306.11127v1`): there exists an absolute
constant `c > 0`, independent of `d`, `r`, and `R`, such that for every dimension `d ≥ 2` and all
Delone parameters `0 < r ≤ R`, `regularityRadius d r R ≤ c * (d ^ 2 * Real.logb 2 d) * R`.

Formulating the uniform bound for `d ≥ 2` avoids the `Real.logb 2 1 = 0` vanishing at `d = 1`
(where `1 ≤ regularityRadius 1 (1 / 2) 1 ≤ 6`) and is equivalent to the `d ≥ 1` bound replacing
`Real.logb 2 d` by `max 1 (Real.logb 2 d)`. -/
def DeloneRegularityWeakConjecture : Prop :=
  ∃ c > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
    regularityRadius d r R ≤ c * ((d : ℝ) ^ 2 * Real.logb 2 d) * R

theorem deloneRegularityWeakConjecture_def :
    DeloneRegularityWeakConjecture =
      (∃ c > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
        regularityRadius d r R ≤ c * ((d : ℝ) ^ 2 * Real.logb 2 d) * R) := by
  rfl

theorem deloneRegularityWeakConjecture_iff :
    DeloneRegularityWeakConjecture ↔
      ∃ c > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
        regularityRadius d r R ≤ c * ((d : ℝ) ^ 2 * Real.logb 2 d) * R :=
  Iff.rfl

/-- The **Strong Regularity-Radius Conjecture** of N. P. Dolbilin, A. Garber, E. Schulte, and
M. Senechal (*Discrete & Computational Geometry* 72 (2024), 1397–1415,
`https://doi.org/10.1007/s00454-024-00666-6`, `arXiv:2306.11127v1`): there exists an absolute
constant `c > 0`, independent of `d`, `r`, and `R`, such that for every dimension `d ≥ 2` and all
Delone parameters `0 < r ≤ R`, `regularityRadius d r R ≤ c * (d * Real.logb 2 d) * R`. -/
def DeloneRegularityStrongConjecture : Prop :=
  ∃ c > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
    regularityRadius d r R ≤ c * ((d : ℝ) * Real.logb 2 d) * R

theorem deloneRegularityStrongConjecture_def :
    DeloneRegularityStrongConjecture =
      (∃ c > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
        regularityRadius d r R ≤ c * ((d : ℝ) * Real.logb 2 d) * R) := by
  rfl

theorem deloneRegularityStrongConjecture_iff :
    DeloneRegularityStrongConjecture ↔
      ∃ c > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
        regularityRadius d r R ≤ c * ((d : ℝ) * Real.logb 2 d) * R :=
  Iff.rfl

/-- The **Cluster-Group Order Conjecture** of N. P. Dolbilin, A. Garber, E. Schulte, and
M. Senechal (*Discrete & Computational Geometry* 72 (2024), 1397–1415,
`https://doi.org/10.1007/s00454-024-00666-6`, `arXiv:2306.11127v1`): for all sufficiently large
dimensions `d`, every `2R`-cluster-isometric `(r, R)`-Delone set `X ⊆ ℝ^d` and every `x ∈ X` satisfy
`Nat.card (deloneClusterGroup X x (2 * R)) ≤ 2 ^ d * Nat.factorial d` (the order of the hypercubic
orthogonal group `B_d`). -/
def DeloneClusterGroupOrderConjecture : Prop :=
  ∀ᶠ d in Filter.atTop, ∀ r R : ℝ, ∀ X : Set (EuclideanSpace ℝ (Fin d)),
    IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
    ∀ x ∈ X, Nat.card (deloneClusterGroup X x (2 * R)) ≤ 2 ^ d * Nat.factorial d

theorem deloneClusterGroupOrderConjecture_def :
    DeloneClusterGroupOrderConjecture =
      (∀ᶠ d in Filter.atTop, ∀ r R : ℝ, ∀ X : Set (EuclideanSpace ℝ (Fin d)),
        IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
        ∀ x ∈ X, Nat.card (deloneClusterGroup X x (2 * R)) ≤ 2 ^ d * Nat.factorial d) := by
  rfl

theorem deloneClusterGroupOrderConjecture_iff :
    DeloneClusterGroupOrderConjecture ↔
      ∀ᶠ d in Filter.atTop, ∀ r R : ℝ, ∀ X : Set (EuclideanSpace ℝ (Fin d)),
        IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
        ∀ x ∈ X, Nat.card (deloneClusterGroup X x (2 * R)) ≤ 2 ^ d * Nat.factorial d :=
  Iff.rfl

end OpenConjectures

/-! ### Conditional implications and `d ≥ 1` boundary equivalences -/

section ConjectureImplications

private lemma one_le_logb_two_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) ≤ Real.logb 2 d := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hd_real
  rwa [Real.logb_self_eq_one (by norm_num)] at hlog

/-- The Strong Regularity-Radius Conjecture implies the Weak Regularity-Radius Conjecture. -/
theorem DeloneRegularityStrongConjecture.toWeak
    (h : DeloneRegularityStrongConjecture) :
    DeloneRegularityWeakConjecture := by
  rcases h with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun d hd r R hr hrR ↦ (hbd d hd r R hr hrR).trans ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  have hlog : 0 ≤ Real.logb 2 d := zero_le_one.trans (one_le_logb_two_of_two_le hd)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hmul : (d : ℝ) * Real.logb 2 d ≤ (d : ℝ) ^ 2 * Real.logb 2 d :=
    mul_le_mul_of_nonneg_right hd_sq hlog
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hc.le) hR.le

/-- Equivalence of `DeloneRegularityWeakConjecture` (`d ≥ 2`) with the uniform `d ≥ 1` bound using
`max 1 (Real.logb 2 d)`. -/
theorem DeloneRegularityWeakConjecture.iff_exists_max_one_logb :
    DeloneRegularityWeakConjecture ↔
      ∃ c > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
        regularityRadius d r R ≤ c * ((d : ℝ) ^ 2 * max 1 (Real.logb 2 d)) * R := by
  refine ⟨fun ⟨c₀, hc₀, hbd⟩ ↦ ?_, fun ⟨c, hc, hbd⟩ ↦ ⟨c, hc, fun d hd r R hr hrR ↦ ?_⟩⟩
  · refine ⟨max c₀ 6, by positivity, fun d hd r R hr hrR ↦ ?_⟩
    have hR : 0 < R := hr.trans_le hrR
    rcases eq_or_lt_of_le hd with rfl | hd2
    · have h1 : regularityRadius 1 r R ≤ 6 * R := regularityRadius_one_le_six_mul_R hr hrR
      have hmax : max (1 : ℝ) (Real.logb 2 (1 : ℕ)) = 1 := by simp
      have h6 : (6 : ℝ) ≤ max c₀ 6 := le_max_right c₀ 6
      rw [hmax]
      norm_num
      nlinarith
    · have hd2' : 2 ≤ d := hd2
      have hlog : (1 : ℝ) ≤ Real.logb 2 d := one_le_logb_two_of_two_le hd2'
      rw [max_eq_right hlog]
      have hc_le : c₀ ≤ max c₀ 6 := le_max_left c₀ 6
      have hterm_nonneg : 0 ≤ (d : ℝ) ^ 2 * Real.logb 2 d := by positivity
      exact (hbd d hd2' r R hr hrR).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hterm_nonneg) hR.le)
  · have hlog : (1 : ℝ) ≤ Real.logb 2 d := one_le_logb_two_of_two_le hd
    simpa only [max_eq_right hlog] using hbd d (by omega) r R hr hrR

/-- Equivalence of `DeloneRegularityStrongConjecture` (`d ≥ 2`) with the uniform `d ≥ 1` bound using
`max 1 (Real.logb 2 d)`. -/
theorem DeloneRegularityStrongConjecture.iff_exists_max_one_logb :
    DeloneRegularityStrongConjecture ↔
      ∃ c > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ r R : ℝ, 0 < r → r ≤ R →
        regularityRadius d r R ≤ c * ((d : ℝ) * max 1 (Real.logb 2 d)) * R := by
  refine ⟨fun ⟨c₀, hc₀, hbd⟩ ↦ ?_, fun ⟨c, hc, hbd⟩ ↦ ⟨c, hc, fun d hd r R hr hrR ↦ ?_⟩⟩
  · refine ⟨max c₀ 6, by positivity, fun d hd r R hr hrR ↦ ?_⟩
    have hR : 0 < R := hr.trans_le hrR
    rcases eq_or_lt_of_le hd with rfl | hd2
    · have h1 : regularityRadius 1 r R ≤ 6 * R := regularityRadius_one_le_six_mul_R hr hrR
      have hmax : max (1 : ℝ) (Real.logb 2 (1 : ℕ)) = 1 := by simp
      have h6 : (6 : ℝ) ≤ max c₀ 6 := le_max_right c₀ 6
      rw [hmax]
      norm_num
      nlinarith
    · have hd2' : 2 ≤ d := hd2
      have hlog : (1 : ℝ) ≤ Real.logb 2 d := one_le_logb_two_of_two_le hd2'
      rw [max_eq_right hlog]
      have hc_le : c₀ ≤ max c₀ 6 := le_max_left c₀ 6
      have hterm_nonneg : 0 ≤ (d : ℝ) * Real.logb 2 d := by positivity
      exact (hbd d hd2' r R hr hrR).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hterm_nonneg) hR.le)
  · have hlog : (1 : ℝ) ≤ Real.logb 2 d := one_le_logb_two_of_two_le hd
    simpa only [max_eq_right hlog] using hbd d (by omega) r R hr hrR

private lemma familyRegularityRadius_le_of_natCard_le_mul_hypercube {d : ℕ} (hd : 2 ≤ d)
    {r R C₁ : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hC₁ : 1 ≤ C₁)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcard : ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
      ∃ x ∈ X,
        (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤
          C₁ * ((2 : ℝ) ^ d * (Nat.factorial d : ℝ))) :
    familyRegularityRadius d r R ℱ ≤
      (2 * Real.logb 2 C₁ + 6) * ((d : ℝ) * Real.logb 2 d) * R := by
  have _hR : 0 < R := hr.trans_le hrR
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge_two : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_d : (1 : ℝ) ≤ Real.logb 2 d := one_le_logb_two_of_two_le hd
  have hlog_C₁ : 0 ≤ Real.logb 2 C₁ :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hC₁
  set B : ℝ := Real.logb 2 C₁ + (d : ℝ) + (d : ℝ) * Real.logb 2 d
  have hB_nonneg : 0 ≤ B := by positivity
  have htower : familyRegularityRadius d r R ℱ ≤ 2 * (B + 2) * R := by
    refine familyRegularityRadius_le_tower hr hrR hB_nonneg fun X hXℱ hX hiso ↦ ?_
    obtain ⟨x, hx, hx_card⟩ := hcard X hXℱ hX hiso
    refine ⟨x, hx, ?_⟩
    have _ : Finite (deloneClusterGroup X x (2 * R)) :=
      hX.finite_deloneClusterGroup_of_two_mul_R_le hx le_rfl
    have hΩ1 : (deloneClusterOmega X x (2 * R) : ℝ) + 1 ≤
        Real.logb 2 (2 * (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ)) := by
      rw [deloneClusterOmega_def]
      exact groupPrimeFactorCount_add_one_le_logb_two Nat.card_pos
    have hfac : (Nat.factorial d : ℝ) ≤ (d : ℝ) ^ d := by
      exact_mod_cast Nat.factorial_le_pow d
    have hprod_le :
        2 * (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤
          2 * C₁ * (2 : ℝ) ^ d * (d : ℝ) ^ d := by
      have h1 : (2 : ℝ) ^ d * (Nat.factorial d : ℝ) ≤ (2 : ℝ) ^ d * (d : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      have h2 : C₁ * ((2 : ℝ) ^ d * (Nat.factorial d : ℝ)) ≤
          C₁ * ((2 : ℝ) ^ d * (d : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hcard_pos : (0 : ℝ) < 2 * (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) := by
      have hpos : 0 < Nat.card (deloneClusterGroup X x (2 * R)) := Nat.card_pos
      positivity
    have hlog_upper :
        Real.logb 2 (2 * (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ)) ≤
          1 + Real.logb 2 C₁ + (d : ℝ) + (d : ℝ) * Real.logb 2 d := by
      refine (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos hprod_le).trans_eq ?_
      have hC₁_ne : C₁ ≠ 0 := by positivity
      have h2d_ne : ((2 : ℝ) ^ d) ≠ 0 := by positivity
      have hdd_ne : ((d : ℝ) ^ d) ≠ 0 := by positivity
      rw [Real.logb_mul (mul_ne_zero (mul_ne_zero two_ne_zero hC₁_ne) h2d_ne) hdd_ne,
        Real.logb_mul (mul_ne_zero two_ne_zero hC₁_ne) h2d_ne,
        Real.logb_mul two_ne_zero hC₁_ne, Real.logb_self_eq_one (by norm_num),
        ← Real.rpow_natCast 2 d, Real.logb_rpow (by norm_num) (by norm_num),
        Real.logb_pow]
    dsimp [B]
    linarith
  refine htower.trans ?_
  set L : ℝ := (d : ℝ) * Real.logb 2 d
  have hL_ge_d : (d : ℝ) ≤ L := le_mul_of_one_le_right hd_pos.le hlog_d
  have _hL_ge_two : (2 : ℝ) ≤ L := hd_ge_two.trans hL_ge_d
  have hC₁_L : Real.logb 2 C₁ ≤ Real.logb 2 C₁ * L :=
    le_mul_of_one_le_right hlog_C₁ (by linarith)
  have _hB_le : B + 2 ≤ (Real.logb 2 C₁ + 3) * L := by
    change Real.logb 2 C₁ + (d : ℝ) + L + 2 ≤ (Real.logb 2 C₁ + 3) * L
    linarith
  nlinarith

/-- In dimension `d ≥ 2`, if every `2R`-cluster-isometric `(r, R)`-Delone set in `ℱ` has a point
`x` whose `2R`-cluster group has order at most `2 ^ d * d!`, then
`familyRegularityRadius d r R ℱ ≤ 6 * (d * Real.logb 2 d) * R`. -/
theorem familyRegularityRadius_le_six_mul_of_natCard_le {d : ℕ} (hd : 2 ≤ d) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcard : ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
      ∃ x ∈ X, Nat.card (deloneClusterGroup X x (2 * R)) ≤ 2 ^ d * Nat.factorial d) :
    familyRegularityRadius d r R ℱ ≤ 6 * ((d : ℝ) * Real.logb 2 d) * R := by
  have h := familyRegularityRadius_le_of_natCard_le_mul_hypercube hd hr hrR le_rfl (ℱ := ℱ)
    fun X hXℱ hX hiso ↦ by
      obtain ⟨x, hx, hx_le⟩ := hcard X hXℱ hX hiso
      refine ⟨x, hx, ?_⟩
      rw [one_mul]
      exact_mod_cast hx_le
  simpa using h

/-- `DeloneClusterGroupOrderConjecture` implies that for all sufficiently large dimensions `d` and
all `0 < r ≤ R`, `regularityRadius d r R ≤ 6 * (d * Real.logb 2 d) * R`. -/
theorem eventually_regularityRadius_le_of_clusterGroupOrderConjecture
    (h : DeloneClusterGroupOrderConjecture) :
    ∀ᶠ d in Filter.atTop, ∀ r R : ℝ, 0 < r → r ≤ R →
      regularityRadius d r R ≤ 6 * ((d : ℝ) * Real.logb 2 d) * R := by
  refine (h.and (Filter.eventually_ge_atTop 2)).mono fun d ⟨hd_card, hd2⟩ r R hr hrR ↦ ?_
  rw [regularityRadius_def]
  exact familyRegularityRadius_le_six_mul_of_natCard_le hd2 hr hrR fun X _ hX hiso ↦
    let ⟨x, hx⟩ := hX.nonempty
    ⟨x, hx, hd_card r R X hX hiso x hx⟩

/-- `DeloneClusterGroupOrderConjecture` implies an eventual `r`-independent `O(d log_2 d) R` upper
bound on `regularityRadius d r R` as `d → ∞`. -/
theorem exists_eventually_regularityRadius_le_of_clusterGroupOrderConjecture
    (h : DeloneClusterGroupOrderConjecture) :
    ∃ c > (0 : ℝ), ∀ᶠ d in Filter.atTop, ∀ r R : ℝ, 0 < r → r ≤ R →
      regularityRadius d r R ≤ c * ((d : ℝ) * Real.logb 2 d) * R :=
  ⟨6, by norm_num, eventually_regularityRadius_le_of_clusterGroupOrderConjecture h⟩

/-- If a uniform constant multiple `C₀ * (2 ^ d * d!)` bounds `|S_x(2R)|` across all dimensions
`d ≥ 2` and all `2R`-cluster-isometric `(r, R)`-Delone sets `X ⊆ ℝ^d`, then
`DeloneRegularityStrongConjecture` holds. -/
theorem deloneRegularityStrongConjecture_of_forall_natCard_le {C₀ : ℝ}
    (hcard : ∀ d : ℕ, 2 ≤ d → ∀ r R : ℝ, ∀ X : Set (EuclideanSpace ℝ (Fin d)),
      IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
      ∀ x ∈ X,
        (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤
          C₀ * ((2 : ℝ) ^ d * (Nat.factorial d : ℝ))) :
    DeloneRegularityStrongConjecture := by
  let C₁ : ℝ := max C₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right C₀ 1
  have hlog_nonneg : 0 ≤ Real.logb 2 C₁ := Real.logb_nonneg (by norm_num) hC₁
  refine ⟨2 * Real.logb 2 C₁ + 6, by linarith, fun d hd r R hr hrR ↦ ?_⟩
  rw [regularityRadius_def]
  refine familyRegularityRadius_le_of_natCard_le_mul_hypercube hd hr hrR hC₁ fun X _ hX hiso ↦ ?_
  obtain ⟨x, hx⟩ := hX.nonempty
  refine ⟨x, hx, (hcard d hd r R X hX hiso x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity)

/-- `DeloneClusterGroupOrderConjecture`, combined with `(r, R)`-independent finiteness of the
extremal `2R`-cluster-group order in each individual dimension `d ≥ 2`, implies
`DeloneRegularityStrongConjecture`. -/
theorem deloneRegularityStrongConjecture_of_clusterGroupOrderConjecture
    (hconj : DeloneClusterGroupOrderConjecture)
    (hfin : ∀ d : ℕ, 2 ≤ d → ∃ M : ℕ, ∀ r R : ℝ, ∀ X : Set (EuclideanSpace ℝ (Fin d)),
      IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
      ∀ x ∈ X, Nat.card (deloneClusterGroup X x (2 * R)) ≤ M) :
    DeloneRegularityStrongConjecture := by
  rw [deloneClusterGroupOrderConjecture_iff, Filter.eventually_atTop] at hconj
  obtain ⟨D₀, hD₀⟩ := hconj
  have hfin' : ∀ d : ℕ, ∃ M : ℕ, 2 ≤ d → ∀ r R : ℝ, ∀ X : Set (EuclideanSpace ℝ (Fin d)),
      IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
      ∀ x ∈ X, Nat.card (deloneClusterGroup X x (2 * R)) ≤ M := fun d ↦
    if hd : 2 ≤ d then
      let ⟨M, hM⟩ := hfin d hd
      ⟨M, fun _ ↦ hM⟩
    else
      ⟨0, fun h2 ↦ absurd h2 hd⟩
  choose M hM using hfin'
  let C₀ : ℝ := max 1 (∑ i ∈ Finset.Ico 2 D₀, (M i : ℝ))
  refine deloneRegularityStrongConjecture_of_forall_natCard_le (C₀ := C₀)
    fun d hd r R X hX hiso x hx ↦ ?_
  have hpos_prod : (1 : ℝ) ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
    have h1 : 1 ≤ 2 ^ d * Nat.factorial d :=
      Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.factorial_pos d)
    exact_mod_cast h1
  by_cases hdD₀ : D₀ ≤ d
  · have hle : (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤
        1 * ((2 : ℝ) ^ d * (Nat.factorial d : ℝ)) := by
      rw [one_mul]
      exact_mod_cast hD₀ d hdD₀ r R X hX hiso x hx
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hd_lt : d < D₀ := Nat.lt_of_not_ge hdD₀
    have hMd : Nat.card (deloneClusterGroup X x (2 * R)) ≤ M d :=
      hM d hd r R X hX hiso x hx
    have hM_le_sum : (M d : ℝ) ≤ ∑ i ∈ Finset.Ico 2 D₀, (M i : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Ico.mpr ⟨hd, hd_lt⟩)
    have hM_le_C₀ : (M d : ℝ) ≤ C₀ := hM_le_sum.trans (le_max_right _ _)
    have hC₀_nonneg : 0 ≤ C₀ := zero_le_one.trans (le_max_left _ _)
    calc
      (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤ (M d : ℝ) := by exact_mod_cast hMd
      _ ≤ C₀ * 1 := by linarith
      _ ≤ C₀ * ((2 : ℝ) ^ d * (Nat.factorial d : ℝ)) :=
        mul_le_mul_of_nonneg_left hpos_prod hC₀_nonneg

end ConjectureImplications

end PaperLib.EuclideanGeometry
