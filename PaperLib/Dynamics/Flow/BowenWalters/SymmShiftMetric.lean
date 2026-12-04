module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift

/-!
# Symmetric Dyadic Ultrametric on Two-Sided Topological Markov Shifts

This module equips two-sided topological Markov shifts with the symmetric dyadic ultrametric
$d(x, y) = 2^{-\min\{|j| : x_j \neq y_j\}}$ (with $d(x, x) = 0$) on a dedicated wrapper type
`PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` whose metric topology agrees definitionally with the
induced product topology from `Dynamics.TwoSidedMarkovSpace T`:

1. **Wrapper space, topology, compactness, Borel structure, and shift**:
   - `PaperLib.Dynamics.SymmTwoSidedMarkovSpace`: wrapper around `Dynamics.TwoSidedMarkovSpace T`
     carrying the induced product topology, compactness over finite discrete alphabets,
     second-countability over second-countable alphabets, the Borel measurable space `borel _`,
     and the two-sided shift homeomorphism `PaperLib.Dynamics.symmShift T`.
2. **Symmetric agreement length and ultrametric space**:
   - `PaperLib.Dynamics.symmAgreeLen` and `PaperLib.Dynamics.symmMarkovDist`: least absolute
     coordinate index of disagreement and the resulting ultrametric $d(x, y) \le 1$.
   - `PaperLib.Dynamics.instMetricSpaceSymmTwoSidedMarkovSpace`: genuine `MetricSpace` whose
     induced topology is definitionally equal to the product topology, avoiding topological and
     Borel instance diamonds.
3. **Exact ball-equals-cylinder identities and `2`-bi-Lipschitz shift**:
   - `PaperLib.Dynamics.symmMarkovCylinder`: symmetric coordinate cylinders
     $\{y \mid \forall j,\; |j| < n \to y_j = x_j\}$, proved clopen and Borel measurable, with
     exact identities `Metric.ball x (2⁻¹ ^ n) = symmMarkovCylinder T x (n + 1)` and
     `Metric.closedBall x (2⁻¹ ^ n) = symmMarkovCylinder T x n`.
   - `PaperLib.Dynamics.dist_symmShift_le`, `PaperLib.Dynamics.dist_symmShift_symm_le`,
     `PaperLib.Dynamics.dist_le_two_mul_dist_symmShift`,
     `PaperLib.Dynamics.dist_le_two_mul_dist_symmShift_symm`,
     `PaperLib.Dynamics.dist_symmShift_zpow_le`, `PaperLib.Dynamics.ball_symmShift_subset`, and
     `PaperLib.Dynamics.image_ball_symmShift_subset`.

## Main definitions

- `PaperLib.Dynamics.SymmTwoSidedMarkovSpace`: wrapper around `Dynamics.TwoSidedMarkovSpace T`
  carrying the product topology and symmetric dyadic ultrametric.
- `PaperLib.Dynamics.symmToMarkovEquiv`, `PaperLib.Dynamics.symmToMarkovHomeomorph`,
  `PaperLib.Dynamics.symmShift`: canonical equivalence, homeomorphism, and two-sided shift.
- `PaperLib.Dynamics.symmAgreeLen`, `PaperLib.Dynamics.symmMarkovDist`,
  `PaperLib.Dynamics.instMetricSpaceSymmTwoSidedMarkovSpace`: agreement length, symmetric dyadic
  distance, and induced metric space structure.
- `PaperLib.Dynamics.symmMarkovCylinder`: symmetric coordinate cylinders.

## Main results

- `PaperLib.Dynamics.toTopologicalSpace_instMetricSpaceSymmTwoSidedMarkovSpace`,
  `PaperLib.Dynamics.dist_symmTwoSidedMarkovSpace_le_max`,
  `PaperLib.Dynamics.dist_symmTwoSidedMarkovSpace_le_one`: metric topology compatibility,
  ultrametric inequality, and unit diameter bound.
- `PaperLib.Dynamics.isClopen_symmMarkovCylinder`,
  `PaperLib.Dynamics.measurableSet_symmMarkovCylinder`,
  `PaperLib.Dynamics.ball_inv_two_pow_eq_symmMarkovCylinder`,
  `PaperLib.Dynamics.closedBall_inv_two_pow_eq_symmMarkovCylinder`: topological, Borel, and
  ball-equals-cylinder identities.
- `PaperLib.Dynamics.dist_symmShift_le`, `PaperLib.Dynamics.dist_symmShift_symm_le`,
  `PaperLib.Dynamics.dist_le_two_mul_dist_symmShift`,
  `PaperLib.Dynamics.dist_le_two_mul_dist_symmShift_symm`,
  `PaperLib.Dynamics.dist_symmShift_zpow_le`, `PaperLib.Dynamics.dist_symmShift_iterate_le`,
  `PaperLib.Dynamics.lipschitzWith_symmShift`, `PaperLib.Dynamics.lipschitzWith_symmShift_symm`,
  `PaperLib.Dynamics.ball_symmShift_subset`, `PaperLib.Dynamics.image_ball_symmShift_subset`:
  `2`-bi-Lipschitz estimates and ball inclusions for the two-sided shift.

## References

- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press (1995), `doi:10.1017/9781108899727`.
- R. Bowen and P. Walters, *Expansive one-parameter flows*, Journal of Differential Equations
  **12** (1972), no. 1, 180–193, `doi:10.1016/0022-0396(72)90013-7`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), `doi:10.1017/cbo9780511809187`.
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section WrapperAndShift

variable {A : Type*}

/-- Wrapper around `Dynamics.TwoSidedMarkovSpace T` carrying the symmetric dyadic ultrametric
$d(x, y) = 2^{-\min\{|j| : x_j \neq y_j\}}$ while keeping the underlying product topology. -/
@[ext]
structure SymmTwoSidedMarkovSpace (T : A → A → Prop) where
  /-- The underlying two-sided `T`-admissible Markov sequence. -/
  toMarkov : TwoSidedMarkovSpace T

/-- Coordinatewise extensionality for `PaperLib.Dynamics.SymmTwoSidedMarkovSpace`. -/
theorem SymmTwoSidedMarkovSpace.ext_coord {T : A → A → Prop}
    {x y : SymmTwoSidedMarkovSpace T} (h : ∀ j : ℤ, x.toMarkov.1 j = y.toMarkov.1 j) :
    x = y :=
  SymmTwoSidedMarkovSpace.ext (Subtype.ext (funext h))

/-- Canonical bijection between `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` and
`Dynamics.TwoSidedMarkovSpace T`. -/
def symmToMarkovEquiv (T : A → A → Prop) :
    SymmTwoSidedMarkovSpace T ≃ TwoSidedMarkovSpace T where
  toFun := SymmTwoSidedMarkovSpace.toMarkov
  invFun := SymmTwoSidedMarkovSpace.mk
  left_inv _ := by rfl
  right_inv _ := by rfl

lemma symmToMarkovEquiv_def (T : A → A → Prop) :
    symmToMarkovEquiv T =
      { toFun := SymmTwoSidedMarkovSpace.toMarkov
        invFun := SymmTwoSidedMarkovSpace.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by
  rfl

@[simp, grind =]
lemma symmToMarkovEquiv_apply (T : A → A → Prop) (x : SymmTwoSidedMarkovSpace T) :
    symmToMarkovEquiv T x = x.toMarkov := by
  rfl

@[simp, grind =]
lemma symmToMarkovEquiv_symm_apply (T : A → A → Prop) (x : TwoSidedMarkovSpace T) :
    (symmToMarkovEquiv T).symm x = ⟨x⟩ := by
  rfl

/-- Product topology on `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`, induced from
`Dynamics.TwoSidedMarkovSpace T`. -/
instance instTopologicalSpaceSymmTwoSidedMarkovSpace [TopologicalSpace A] (T : A → A → Prop) :
    TopologicalSpace (SymmTwoSidedMarkovSpace T) :=
  TopologicalSpace.induced SymmTwoSidedMarkovSpace.toMarkov inferInstance

/-- Canonical homeomorphism between `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` and
`Dynamics.TwoSidedMarkovSpace T`. -/
def symmToMarkovHomeomorph [TopologicalSpace A] (T : A → A → Prop) :
    SymmTwoSidedMarkovSpace T ≃ₜ TwoSidedMarkovSpace T where
  toEquiv := symmToMarkovEquiv T
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

lemma symmToMarkovHomeomorph_def [TopologicalSpace A] (T : A → A → Prop) :
    (symmToMarkovHomeomorph T).toEquiv = symmToMarkovEquiv T := by
  rfl

@[simp, grind =]
lemma symmToMarkovHomeomorph_apply [TopologicalSpace A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) :
    symmToMarkovHomeomorph T x = x.toMarkov := by
  rfl

@[simp, grind =]
lemma symmToMarkovHomeomorph_symm_apply [TopologicalSpace A] (T : A → A → Prop)
    (x : TwoSidedMarkovSpace T) :
    (symmToMarkovHomeomorph T).symm x = ⟨x⟩ := by
  rfl

/-- Over a finite discrete alphabet `A`, `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` is compact.
-/
instance instCompactSpaceSymmTwoSidedMarkovSpace [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (T : A → A → Prop) :
    CompactSpace (SymmTwoSidedMarkovSpace T) :=
  (symmToMarkovHomeomorph T).symm.compactSpace

/-- Over a second-countable alphabet `A`, `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` is
second-countable. -/
instance instSecondCountableTopologySymmTwoSidedMarkovSpace [TopologicalSpace A]
    [SecondCountableTopology A] (T : A → A → Prop) :
    SecondCountableTopology (SymmTwoSidedMarkovSpace T) :=
  (symmToMarkovHomeomorph T).isInducing.secondCountableTopology

/-- Borel measurable space on `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`. -/
instance instMeasurableSpaceSymmTwoSidedMarkovSpace [TopologicalSpace A] (T : A → A → Prop) :
    MeasurableSpace (SymmTwoSidedMarkovSpace T) :=
  borel (SymmTwoSidedMarkovSpace T)

/-- `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` carries its Borel `σ`-algebra. -/
instance instBorelSpaceSymmTwoSidedMarkovSpace [TopologicalSpace A] (T : A → A → Prop) :
    BorelSpace (SymmTwoSidedMarkovSpace T) :=
  ⟨rfl⟩

/-- The two-sided topological Markov shift homeomorphism on
`PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`. -/
def symmShift [TopologicalSpace A] (T : A → A → Prop) :
    SymmTwoSidedMarkovSpace T ≃ₜ SymmTwoSidedMarkovSpace T :=
  (symmToMarkovHomeomorph T).trans ((twoSidedMarkovShift T).trans (symmToMarkovHomeomorph T).symm)

lemma symmShift_def [TopologicalSpace A] (T : A → A → Prop) :
    symmShift T =
      (symmToMarkovHomeomorph T).trans
        ((twoSidedMarkovShift T).trans (symmToMarkovHomeomorph T).symm) := by
  rfl

@[simp, grind =]
lemma symmShift_toMarkov [TopologicalSpace A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) :
    (symmShift T x).toMarkov = twoSidedMarkovShift T x.toMarkov := by
  rfl

@[simp, grind =]
lemma symmShift_symm_toMarkov [TopologicalSpace A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) :
    ((symmShift T).symm x).toMarkov = (twoSidedMarkovShift T).symm x.toMarkov := by
  rfl

@[grind =]
lemma symmShift_coord [TopologicalSpace A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) (k : ℤ) :
    (symmShift T x).toMarkov.1 k = x.toMarkov.1 (k + 1) := by
  rfl

@[grind =]
lemma symmShift_symm_coord [TopologicalSpace A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) (k : ℤ) :
    ((symmShift T).symm x).toMarkov.1 k = x.toMarkov.1 (k - 1) := by
  rfl

@[simp, grind =]
lemma symmShift_iterate_toMarkov [TopologicalSpace A] (T : A → A → Prop) (n : ℕ)
    (x : SymmTwoSidedMarkovSpace T) :
    ((⇑(symmShift T))^[n] x).toMarkov = (⇑(twoSidedMarkovShift T))^[n] x.toMarkov :=
  (show Function.Semiconj SymmTwoSidedMarkovSpace.toMarkov ⇑(symmShift T)
    ⇑(twoSidedMarkovShift T) from fun _ ↦ rfl).iterate_right n x

@[grind =]
lemma symmShift_iterate_coord [TopologicalSpace A] (T : A → A → Prop) (n : ℕ)
    (x : SymmTwoSidedMarkovSpace T) (k : ℤ) :
    ((⇑(symmShift T))^[n] x).toMarkov.1 k = x.toMarkov.1 (k + n) := by
  rw [symmShift_iterate_toMarkov, twoSidedMarkovShift_iterate_coe_apply]

@[simp, grind =]
lemma symmShift_zpow_toMarkov [TopologicalSpace A] (T : A → A → Prop) (n : ℤ)
    (x : SymmTwoSidedMarkovSpace T) :
    ((symmShift T ^ n) x).toMarkov = (twoSidedMarkovShift T ^ n) x.toMarkov := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact symmShift_iterate_toMarkov T m x
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_neg, ← inv_zpow,
      ← inv_zpow, show (symmShift T)⁻¹ = (symmShift T).symm from rfl,
      show (twoSidedMarkovShift T)⁻¹ = (twoSidedMarkovShift T).symm from rfl,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    exact (show Function.Semiconj SymmTwoSidedMarkovSpace.toMarkov ⇑(symmShift T).symm
      ⇑(twoSidedMarkovShift T).symm from fun _ ↦ rfl).iterate_right (m + 1) x

@[grind =]
lemma symmShift_zpow_coord [TopologicalSpace A] (T : A → A → Prop) (n : ℤ)
    (x : SymmTwoSidedMarkovSpace T) (k : ℤ) :
    ((symmShift T ^ n) x).toMarkov.1 k = x.toMarkov.1 (k + n) := by
  rw [symmShift_zpow_toMarkov, twoSidedMarkovShift_zpow_coe_apply]

@[simp, grind =]
lemma symmShift_pow_coord [TopologicalSpace A] (T : A → A → Prop) (n : ℕ)
    (x : SymmTwoSidedMarkovSpace T) (k : ℤ) :
    ((symmShift T ^ n) x).toMarkov.1 k = x.toMarkov.1 (k + n) := by
  simpa only [← zpow_natCast] using symmShift_zpow_coord T (n : ℤ) x k

end WrapperAndShift

section AgreeLenAndDist

variable {A : Type*} {T : A → A → Prop}

/-- Symmetric agreement length `symmAgreeLen x y`: when `x ≠ y`, the least `k : ℕ` for which
there exists `j : ℤ` with `j.natAbs = k` and `x.toMarkov.1 j ≠ y.toMarkov.1 j`; returns `0` when
`x = y`. -/
noncomputable def symmAgreeLen (x y : SymmTwoSidedMarkovSpace T) : ℕ :=
  @dite _ (∃ k : ℕ, ∃ j : ℤ, j.natAbs = k ∧ x.toMarkov.1 j ≠ y.toMarkov.1 j)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ 0)

lemma symmAgreeLen_def (x y : SymmTwoSidedMarkovSpace T) :
    symmAgreeLen x y =
      @dite _ (∃ k : ℕ, ∃ j : ℤ, j.natAbs = k ∧ x.toMarkov.1 j ≠ y.toMarkov.1 j)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 0) := by
  rfl

private lemma exists_natAbs_coord_ne_iff {x y : SymmTwoSidedMarkovSpace T} :
    (∃ k : ℕ, ∃ j : ℤ, j.natAbs = k ∧ x.toMarkov.1 j ≠ y.toMarkov.1 j) ↔ x ≠ y := by
  constructor
  · rintro ⟨_, j, _, hj⟩ hxy
    exact hj (congrArg (fun z : SymmTwoSidedMarkovSpace T ↦ z.toMarkov.1 j) hxy)
  · intro hne
    by_contra hall
    push Not at hall
    exact hne (SymmTwoSidedMarkovSpace.ext_coord fun j ↦ hall j.natAbs j rfl)

@[simp, grind =]
lemma symmAgreeLen_self (x : SymmTwoSidedMarkovSpace T) : symmAgreeLen x x = 0 := by
  classical
  rw [symmAgreeLen_def]
  exact dite_eq_right fun h ↦ (exists_natAbs_coord_ne_iff.mp h) rfl

/-- When `x ≠ y`, there exists an index `j : ℤ` of absolute value `symmAgreeLen x y` where `x` and
`y` differ. -/
theorem exists_coord_ne_of_ne {x y : SymmTwoSidedMarkovSpace T} (hne : x ≠ y) :
    ∃ j : ℤ, j.natAbs = symmAgreeLen x y ∧ x.toMarkov.1 j ≠ y.toMarkov.1 j := by
  classical
  have hex := exists_natAbs_coord_ne_iff.mpr hne
  have hfind : symmAgreeLen x y = @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex := by
    rw [symmAgreeLen_def]
    exact dite_eq_left hex
  rw [hfind]
  exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex

/-- Every coordinate `j : ℤ` with `j.natAbs < symmAgreeLen x y` agrees for `x` and `y`. -/
theorem coord_eq_of_natAbs_lt_symmAgreeLen {x y : SymmTwoSidedMarkovSpace T} {j : ℤ}
    (hj : j.natAbs < symmAgreeLen x y) :
    x.toMarkov.1 j = y.toMarkov.1 j := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
  · have hex := exists_natAbs_coord_ne_iff.mpr hxy
    have hfind : symmAgreeLen x y = @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex := by
      rw [symmAgreeLen_def]
      exact dite_eq_left hex
    rw [hfind] at hj
    by_contra hne
    exact @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex j.natAbs hj ⟨j, rfl, hne⟩

/-- If `x` and `y` disagree at coordinate `j`, then `symmAgreeLen x y ≤ j.natAbs`. -/
theorem symmAgreeLen_le_natAbs_of_ne {x y : SymmTwoSidedMarkovSpace T} {j : ℤ}
    (hj : x.toMarkov.1 j ≠ y.toMarkov.1 j) :
    symmAgreeLen x y ≤ j.natAbs := by
  by_contra hlt
  push Not at hlt
  exact hj (coord_eq_of_natAbs_lt_symmAgreeLen hlt)

/-- If `x ≠ y` agree on all coordinates `j` with `j.natAbs < n`, then `n ≤ symmAgreeLen x y`. -/
theorem le_symmAgreeLen_of_forall_coord_eq {x y : SymmTwoSidedMarkovSpace T} {n : ℕ}
    (hne : x ≠ y) (h : ∀ j : ℤ, j.natAbs < n → x.toMarkov.1 j = y.toMarkov.1 j) :
    n ≤ symmAgreeLen x y := by
  obtain ⟨j, hj_abs, hj_ne⟩ := exists_coord_ne_of_ne hne
  by_contra hlt
  push Not at hlt
  exact hj_ne (h j (hj_abs.trans_lt hlt))

/-- Symmetry of `PaperLib.Dynamics.symmAgreeLen`. -/
theorem symmAgreeLen_comm (x y : SymmTwoSidedMarkovSpace T) :
    symmAgreeLen x y = symmAgreeLen y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · refine le_antisymm ?_ ?_
    · obtain ⟨j, hj_abs, hj_ne⟩ := exists_coord_ne_of_ne (Ne.symm hxy)
      exact hj_abs ▸ symmAgreeLen_le_natAbs_of_ne (Ne.symm hj_ne)
    · obtain ⟨j, hj_abs, hj_ne⟩ := exists_coord_ne_of_ne hxy
      exact hj_abs ▸ symmAgreeLen_le_natAbs_of_ne (Ne.symm hj_ne)

/-- Ultrametric inequality for `PaperLib.Dynamics.symmAgreeLen`: if `x, y, z` are pairwise distinct,
then `min (symmAgreeLen x y) (symmAgreeLen y z) ≤ symmAgreeLen x z`. -/
theorem min_symmAgreeLen_le {x y z : SymmTwoSidedMarkovSpace T} (hxz : x ≠ z) :
    min (symmAgreeLen x y) (symmAgreeLen y z) ≤ symmAgreeLen x z := by
  by_cases hxy : x = y
  · subst hxy; simp [symmAgreeLen_self]
  · by_cases hyz : y = z
    · subst hyz; simp [symmAgreeLen_self]
    · refine le_symmAgreeLen_of_forall_coord_eq hxz fun j hj ↦ ?_
      have h1 := coord_eq_of_natAbs_lt_symmAgreeLen (lt_of_lt_of_le hj (min_le_left _ _))
      have h2 := coord_eq_of_natAbs_lt_symmAgreeLen (lt_of_lt_of_le hj (min_le_right _ _))
      exact h1.trans h2

/-- Symmetric dyadic distance on `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`: `0` when `x = y`,
and `(2 : ℝ)⁻¹ ^ symmAgreeLen x y` when `x ≠ y`. -/
noncomputable def symmMarkovDist (x y : SymmTwoSidedMarkovSpace T) : ℝ :=
  @ite _ (x = y) (Classical.propDecidable _) 0 ((2 : ℝ)⁻¹ ^ symmAgreeLen x y)

lemma symmMarkovDist_def (x y : SymmTwoSidedMarkovSpace T) :
    symmMarkovDist x y =
      @ite _ (x = y) (Classical.propDecidable _) 0 ((2 : ℝ)⁻¹ ^ symmAgreeLen x y) := by
  rfl

@[simp, grind =]
lemma symmMarkovDist_self (x : SymmTwoSidedMarkovSpace T) : symmMarkovDist x x = 0 := by
  classical
  rw [symmMarkovDist_def]
  exact ite_eq_left rfl

lemma symmMarkovDist_of_ne {x y : SymmTwoSidedMarkovSpace T} (h : x ≠ y) :
    symmMarkovDist x y = (2 : ℝ)⁻¹ ^ symmAgreeLen x y := by
  classical
  rw [symmMarkovDist_def]
  exact ite_eq_right h

/-- Nonnegativity of `PaperLib.Dynamics.symmMarkovDist`. -/
theorem symmMarkovDist_nonneg (x y : SymmTwoSidedMarkovSpace T) : 0 ≤ symmMarkovDist x y := by
  by_cases h : x = y
  · rw [h, symmMarkovDist_self]
  · rw [symmMarkovDist_of_ne h]
    positivity

/-- Unit upper bound `symmMarkovDist x y ≤ 1`. -/
theorem symmMarkovDist_le_one (x y : SymmTwoSidedMarkovSpace T) : symmMarkovDist x y ≤ 1 := by
  by_cases h : x = y
  · rw [h, symmMarkovDist_self]
    exact zero_le_one
  · rw [symmMarkovDist_of_ne h]
    exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Symmetry of `PaperLib.Dynamics.symmMarkovDist`. -/
theorem symmMarkovDist_comm (x y : SymmTwoSidedMarkovSpace T) :
    symmMarkovDist x y = symmMarkovDist y x := by
  by_cases h : x = y
  · rw [h]
  · rw [symmMarkovDist_of_ne h, symmMarkovDist_of_ne (Ne.symm h), symmAgreeLen_comm]

/-- Separation property `symmMarkovDist x y = 0 ↔ x = y`. -/
@[simp, grind =]
theorem symmMarkovDist_eq_zero_iff {x y : SymmTwoSidedMarkovSpace T} :
    symmMarkovDist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ symmMarkovDist_self x⟩
  by_contra hne
  rw [symmMarkovDist_of_ne hne] at h0
  exact (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (symmAgreeLen x y)).ne' h0

/-- Ultrametric inequality `symmMarkovDist x z ≤ max (symmMarkovDist x y) (symmMarkovDist y z)`. -/
theorem symmMarkovDist_le_max (x y z : SymmTwoSidedMarkovSpace T) :
    symmMarkovDist x z ≤ max (symmMarkovDist x y) (symmMarkovDist y z) := by
  by_cases hxz : x = z
  · rw [hxz, symmMarkovDist_self]
    exact (symmMarkovDist_nonneg z y).trans (le_max_left _ _)
  · by_cases hxy : x = y
    · rw [hxy]
      exact le_max_right _ _
    · by_cases hyz : y = z
      · rw [hyz]
        exact le_max_left _ _
      · rw [symmMarkovDist_of_ne hxz, symmMarkovDist_of_ne hxy, symmMarkovDist_of_ne hyz]
        have hmin : min (symmAgreeLen x y) (symmAgreeLen y z) ≤ symmAgreeLen x z :=
          min_symmAgreeLen_le hxz
        rcases le_total (symmAgreeLen x y) (symmAgreeLen y z) with hle | hle
        · rw [min_eq_left hle] at hmin
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin).trans (le_max_left _ _)
        · rw [min_eq_right hle] at hmin
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin).trans (le_max_right _ _)

/-- Triangle inequality for `PaperLib.Dynamics.symmMarkovDist`. -/
theorem symmMarkovDist_triangle (x y z : SymmTwoSidedMarkovSpace T) :
    symmMarkovDist x z ≤ symmMarkovDist x y + symmMarkovDist y z :=
  (symmMarkovDist_le_max x y z).trans
    (max_le_add_of_nonneg (symmMarkovDist_nonneg x y) (symmMarkovDist_nonneg y z))

/-- Symmetric cylinder `symmMarkovCylinder T x n` of sequences matching `x` on all coordinates `j :
ℤ`
with `j.natAbs < n`. -/
def symmMarkovCylinder (T : A → A → Prop) (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    Set (SymmTwoSidedMarkovSpace T) :=
  {y | ∀ j : ℤ, j.natAbs < n → y.toMarkov.1 j = x.toMarkov.1 j}

lemma symmMarkovCylinder_def (T : A → A → Prop) (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    symmMarkovCylinder T x n = {y | ∀ j : ℤ, j.natAbs < n → y.toMarkov.1 j = x.toMarkov.1 j} := by
  rfl

@[grind =]
lemma mem_symmMarkovCylinder_iff {x y : SymmTwoSidedMarkovSpace T} {n : ℕ} :
    y ∈ symmMarkovCylinder T x n ↔ ∀ j : ℤ, j.natAbs < n → y.toMarkov.1 j = x.toMarkov.1 j :=
  Iff.rfl

@[simp, grind =]
lemma symmMarkovCylinder_zero (x : SymmTwoSidedMarkovSpace T) :
    symmMarkovCylinder T x 0 = Set.univ := by
  ext y
  simp [mem_symmMarkovCylinder_iff]

/-- Every configuration belongs to its own symmetric `n`-cylinder. -/
lemma self_mem_symmMarkovCylinder (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    x ∈ symmMarkovCylinder T x n :=
  fun _ _ ↦ rfl

private lemma mem_symmMarkovCylinder_iff_symmMarkovDist_le {x y : SymmTwoSidedMarkovSpace T} {n :
ℕ} :
    y ∈ symmMarkovCylinder T x n ↔ symmMarkovDist x y ≤ (2 : ℝ)⁻¹ ^ n := by
  by_cases hxy : x = y
  · subst hxy
    simp [mem_symmMarkovCylinder_iff, symmMarkovDist_self]
  · rw [symmMarkovDist_of_ne hxy, mem_symmMarkovCylinder_iff]
    constructor
    · intro h
      have hle : n ≤ symmAgreeLen x y :=
        le_symmAgreeLen_of_forall_coord_eq hxy fun j hj ↦ (h j hj).symm
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    · intro hle j hj
      have hn : n ≤ symmAgreeLen x y := by
        by_contra hlt
        push Not at hlt
        have hstrict : (2 : ℝ)⁻¹ ^ n < (2 : ℝ)⁻¹ ^ symmAgreeLen x y :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
        exact not_lt_of_ge hle hstrict
      exact (coord_eq_of_natAbs_lt_symmAgreeLen (hj.trans_le hn)).symm

private lemma mem_symmMarkovCylinder_succ_iff_symmMarkovDist_lt {x y : SymmTwoSidedMarkovSpace T}
    {n : ℕ} :
    y ∈ symmMarkovCylinder T x (n + 1) ↔ symmMarkovDist x y < (2 : ℝ)⁻¹ ^ n := by
  by_cases hxy : x = y
  · subst hxy
    simp [mem_symmMarkovCylinder_iff, symmMarkovDist_self]
  · rw [symmMarkovDist_of_ne hxy, mem_symmMarkovCylinder_iff]
    constructor
    · intro h
      have hle : n + 1 ≤ symmAgreeLen x y :=
        le_symmAgreeLen_of_forall_coord_eq hxy fun j hj ↦ (h j hj).symm
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_of_succ_le hle)
    · intro hlt j hj
      have hn : n < symmAgreeLen x y := by
        by_contra hge
        push Not at hge
        have hle : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ symmAgreeLen x y :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        exact not_lt_of_ge hle hlt
      exact (coord_eq_of_natAbs_lt_symmAgreeLen (hj.trans_le hn)).symm

end AgreeLenAndDist

section MetricSpaceAndCylinders

variable {A : Type*} [TopologicalSpace A]

/-- Over a discrete alphabet `A`, every symmetric cylinder `PaperLib.Dynamics.symmMarkovCylinder T x
n` is clopen in `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`. -/
theorem isClopen_symmMarkovCylinder [DiscreteTopology A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    IsClopen (symmMarkovCylinder T x n) := by
  have h_eq : symmMarkovCylinder T x n =
      ⋂ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
        (fun y : SymmTwoSidedMarkovSpace T ↦ y.toMarkov.1 j) ⁻¹' {x.toMarkov.1 j} := by
    ext y
    simp only [mem_symmMarkovCylinder_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_Ioo]
    exact forall_congr' fun j ↦ ⟨fun h hj ↦ h (by omega), fun h hj ↦ h (by omega)⟩
  rw [h_eq]
  refine (Finset.Ioo (-(n : ℤ)) (n : ℤ)).finite_toSet.isClopen_biInter fun j _ ↦ ?_
  have hcont : Continuous (fun y : SymmTwoSidedMarkovSpace T ↦ y.toMarkov.1 j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp (symmToMarkovHomeomorph T).continuous)
  exact (isClopen_discrete {x.toMarkov.1 j}).preimage hcont

/-- Over a discrete alphabet `A`, every symmetric cylinder is open. -/
theorem isOpen_symmMarkovCylinder [DiscreteTopology A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    IsOpen (symmMarkovCylinder T x n) :=
  (isClopen_symmMarkovCylinder T x n).isOpen

/-- Over a discrete alphabet `A`, every symmetric cylinder is closed. -/
theorem isClosed_symmMarkovCylinder [DiscreteTopology A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    IsClosed (symmMarkovCylinder T x n) :=
  (isClopen_symmMarkovCylinder T x n).isClosed

/-- Over a discrete alphabet `A`, every symmetric cylinder is Borel measurable. -/
theorem measurableSet_symmMarkovCylinder [DiscreteTopology A] (T : A → A → Prop)
    (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    MeasurableSet (symmMarkovCylinder T x n) :=
  (isOpen_symmMarkovCylinder T x n).measurableSet

/-- Over a discrete alphabet `A`, open sets in the product topology on
`PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` coincide with metric-open sets for `symmMarkovDist`.
-/
theorem isOpen_iff_symmMarkovDist [DiscreteTopology A] {T : A → A → Prop}
    (s : Set (SymmTwoSidedMarkovSpace T)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, symmMarkovDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨N, hN_sub⟩ := exists_markovWordCylinder_subset_of_isOpen hU_open hx
    refine ⟨(2 : ℝ)⁻¹ ^ N, by positivity, fun y hy ↦ ?_⟩
    have hy_cyl : y ∈ symmMarkovCylinder T x (N + 1) :=
      mem_symmMarkovCylinder_succ_iff_symmMarkovDist_lt.mpr hy
    refine hN_sub fun j ↦ ?_
    exact hy_cyl (-(N : ℤ) + (j : ℤ)) (by omega)
  · intro h
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := h x hx
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine Filter.mem_of_superset ((isOpen_symmMarkovCylinder T x N).mem_nhds
      (self_mem_symmMarkovCylinder x N)) fun y hy ↦ ?_
    exact hball y ((mem_symmMarkovCylinder_iff_symmMarkovDist_le.mp hy).trans_lt hN)

/-- Genuine metric space structure on `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T` given by the
symmetric dyadic ultrametric `symmMarkovDist`, whose induced topology is definitionally equal to the
product topology. -/
noncomputable instance instMetricSpaceSymmTwoSidedMarkovSpace [DiscreteTopology A]
    (T : A → A → Prop) : MetricSpace (SymmTwoSidedMarkovSpace T) :=
  MetricSpace.ofDistTopology symmMarkovDist symmMarkovDist_self symmMarkovDist_comm
    symmMarkovDist_triangle isOpen_iff_symmMarkovDist
    fun _ _ h ↦ symmMarkovDist_eq_zero_iff.mp h

/-- The topology induced by `PaperLib.Dynamics.instMetricSpaceSymmTwoSidedMarkovSpace` agrees
definitionally with the product topology
`PaperLib.Dynamics.instTopologicalSpaceSymmTwoSidedMarkovSpace`. -/
theorem toTopologicalSpace_instMetricSpaceSymmTwoSidedMarkovSpace [DiscreteTopology A]
    (T : A → A → Prop) :
    (instMetricSpaceSymmTwoSidedMarkovSpace T).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceSymmTwoSidedMarkovSpace T := by
  rfl

variable [DiscreteTopology A] {T : A → A → Prop}

@[simp, grind =]
lemma dist_symmTwoSidedMarkovSpace_eq (x y : SymmTwoSidedMarkovSpace T) :
    dist x y = symmMarkovDist x y := by
  rfl

/-- Explicit distance formula for distinct points in `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`.
-/
theorem dist_symmTwoSidedMarkovSpace_of_ne {x y : SymmTwoSidedMarkovSpace T} (h : x ≠ y) :
    dist x y = (2 : ℝ)⁻¹ ^ symmAgreeLen x y :=
  symmMarkovDist_of_ne h

/-- Ultrametric inequality for the distance on `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`. -/
theorem dist_symmTwoSidedMarkovSpace_le_max (x y z : SymmTwoSidedMarkovSpace T) :
    dist x z ≤ max (dist x y) (dist y z) :=
  symmMarkovDist_le_max x y z

/-- Unit diameter bound `dist x y ≤ 1` on `PaperLib.Dynamics.SymmTwoSidedMarkovSpace T`. -/
theorem dist_symmTwoSidedMarkovSpace_le_one (x y : SymmTwoSidedMarkovSpace T) :
    dist x y ≤ 1 :=
  symmMarkovDist_le_one x y

/-- Exact open-ball characterization: `Metric.ball x ((2 : ℝ)⁻¹ ^ n) = symmMarkovCylinder T x (n +
1)`
for every `n : ℕ`. -/
theorem ball_inv_two_pow_eq_symmMarkovCylinder (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    Metric.ball x ((2 : ℝ)⁻¹ ^ n) = symmMarkovCylinder T x (n + 1) := by
  ext y
  rw [Metric.mem_ball, dist_comm, dist_symmTwoSidedMarkovSpace_eq,
    mem_symmMarkovCylinder_succ_iff_symmMarkovDist_lt]

/-- Exact closed-ball characterization: `Metric.closedBall x ((2 : ℝ)⁻¹ ^ n) = symmMarkovCylinder T
x n`
for every `n : ℕ`. -/
theorem closedBall_inv_two_pow_eq_symmMarkovCylinder (x : SymmTwoSidedMarkovSpace T) (n : ℕ) :
    Metric.closedBall x ((2 : ℝ)⁻¹ ^ n) = symmMarkovCylinder T x n := by
  ext y
  rw [Metric.mem_closedBall, dist_comm, dist_symmTwoSidedMarkovSpace_eq,
    mem_symmMarkovCylinder_iff_symmMarkovDist_le]

/-- General integer-power expansion bound:
`dist ((symmShift T ^ k) x) ((symmShift T ^ k) y) ≤ 2 ^ k.natAbs * dist x y`. -/
theorem dist_symmShift_zpow_le (k : ℤ) (x y : SymmTwoSidedMarkovSpace T) :
    dist ((symmShift T ^ k) x) ((symmShift T ^ k) y) ≤ (2 : ℝ) ^ k.natAbs * dist x y := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hne : (symmShift T ^ k) x ≠ (symmShift T ^ k) y := fun h ↦
      hxy ((symmShift T ^ k).injective h)
    rw [dist_symmTwoSidedMarkovSpace_of_ne hne, dist_symmTwoSidedMarkovSpace_of_ne hxy]
    obtain ⟨j, hj_abs, hj_ne⟩ := exists_coord_ne_of_ne hne
    rw [symmShift_zpow_coord, symmShift_zpow_coord] at hj_ne
    have hle_ag : symmAgreeLen x y ≤ symmAgreeLen ((symmShift T ^ k) x) ((symmShift T ^ k) y) +
        k.natAbs := by
      have h1 : symmAgreeLen x y ≤ (j + k).natAbs := symmAgreeLen_le_natAbs_of_ne hj_ne
      omega
    have hpow : (2 : ℝ)⁻¹ ^ (symmAgreeLen ((symmShift T ^ k) x) ((symmShift T ^ k) y) + k.natAbs) ≤
        (2 : ℝ)⁻¹ ^ symmAgreeLen x y :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_ag
    have hmul : (2 : ℝ)⁻¹ ^ symmAgreeLen ((symmShift T ^ k) x) ((symmShift T ^ k) y) =
        (2 : ℝ) ^ k.natAbs *
          (2 : ℝ)⁻¹ ^ (symmAgreeLen ((symmShift T ^ k) x) ((symmShift T ^ k) y) + k.natAbs) := by
      rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ k.natAbs), mul_assoc, ← mul_pow]
      norm_num
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Forward `2`-Lipschitz bound for `PaperLib.Dynamics.symmShift T`. -/
theorem dist_symmShift_le (x y : SymmTwoSidedMarkovSpace T) :
    dist (symmShift T x) (symmShift T y) ≤ 2 * dist x y := by
  simpa using dist_symmShift_zpow_le 1 x y

/-- Backward `2`-Lipschitz bound for `(PaperLib.Dynamics.symmShift T).symm`. -/
theorem dist_symmShift_symm_le (x y : SymmTwoSidedMarkovSpace T) :
    dist ((symmShift T).symm x) ((symmShift T).symm y) ≤ 2 * dist x y := by
  simpa [zpow_neg_one] using dist_symmShift_zpow_le (-1) x y

/-- Lower bi-Lipschitz bound `dist x y ≤ 2 * dist (symmShift T x) (symmShift T y)`. -/
theorem dist_le_two_mul_dist_symmShift (x y : SymmTwoSidedMarkovSpace T) :
    dist x y ≤ 2 * dist (symmShift T x) (symmShift T y) := by
  simpa using dist_symmShift_symm_le (symmShift T x) (symmShift T y)

/-- Lower bi-Lipschitz bound for `(PaperLib.Dynamics.symmShift T).symm`. -/
theorem dist_le_two_mul_dist_symmShift_symm (x y : SymmTwoSidedMarkovSpace T) :
    dist x y ≤ 2 * dist ((symmShift T).symm x) ((symmShift T).symm y) := by
  simpa using dist_symmShift_le ((symmShift T).symm x) ((symmShift T).symm y)

/-- Iterate expansion bound `dist ((⇑(symmShift T))^[n] x) ((⇑(symmShift T))^[n] y) ≤
2 ^ n * dist x y`. -/
theorem dist_symmShift_iterate_le (n : ℕ) (x y : SymmTwoSidedMarkovSpace T) :
    dist ((⇑(symmShift T))^[n] x) ((⇑(symmShift T))^[n] y) ≤ (2 : ℝ) ^ n * dist x y := by
  have h := dist_symmShift_zpow_le (n : ℤ) x y
  rwa [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate,
    Int.natAbs_natCast] at h

/-- `PaperLib.Dynamics.symmShift T` is `2`-Lipschitz. -/
theorem lipschitzWith_symmShift (T : A → A → Prop) :
    LipschitzWith 2 ⇑(symmShift T) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_symmShift_le x y

/-- `(PaperLib.Dynamics.symmShift T).symm` is `2`-Lipschitz. -/
theorem lipschitzWith_symmShift_symm (T : A → A → Prop) :
    LipschitzWith 2 ⇑(symmShift T).symm :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_symmShift_symm_le x y

/-- Preimage ball inclusion under `PaperLib.Dynamics.symmShift T`:
`(symmShift T) ⁻¹' Metric.ball (symmShift T x) r ⊆ Metric.ball x (2 * r)`. -/
theorem ball_symmShift_subset (x : SymmTwoSidedMarkovSpace T) (r : ℝ) :
    ⇑(symmShift T) ⁻¹' Metric.ball (symmShift T x) r ⊆ Metric.ball x (2 * r) := by
  intro y hy
  rw [Set.mem_preimage, Metric.mem_ball] at hy
  rw [Metric.mem_ball]
  exact (dist_le_two_mul_dist_symmShift y x).trans_lt (mul_lt_mul_of_pos_left hy zero_lt_two)

/-- Forward image ball inclusion under `PaperLib.Dynamics.symmShift T`:
`(symmShift T) '' Metric.ball ((symmShift T).symm x) r ⊆ Metric.ball x (2 * r)`. -/
theorem image_ball_symmShift_subset (x : SymmTwoSidedMarkovSpace T) (r : ℝ) :
    ⇑(symmShift T) '' Metric.ball ((symmShift T).symm x) r ⊆ Metric.ball x (2 * r) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_ball] at hy ⊢
  calc dist (symmShift T y) x
      = dist (symmShift T y) (symmShift T ((symmShift T).symm x)) := by simp
    _ ≤ 2 * dist y ((symmShift T).symm x) := dist_symmShift_le _ _
    _ < 2 * r := mul_lt_mul_of_pos_left hy zero_lt_two

end MetricSpaceAndCylinders

end PaperLib.Dynamics
