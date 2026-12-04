module

public import PaperLib.Topology.Constructions.Quotient.GoodQuotient

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# First-Coordinate Scaling Good Quotient Separating Good and Geometric Quotients

For the coordinatewise multiplicative action of the subgroup
$H = \{u \in (\mathbb{R}^\times)^{\{0, 1\}} \mid u(1) = 1\}$
(`PaperLib.MulAction.firstCoordScaleSubgroup`) on $\mathbb{R}^{\{0, 1\}}$ (`Fin 2 → ℝ`) equipped
with the product Euclidean topology, we study the second-coordinate projection
$\pi : \mathbb{R}^{\{0, 1\}} \to \mathbb{R}$ given by $\pi(x) = x(1)$
(`PaperLib.MulAction.firstCoordScaleProj`) and its continuous zero-first-coordinate section
$\sigma : \mathbb{R} \to \mathbb{R}^{\{0, 1\}}$ given by $\sigma(t) = (0, t)$
(`PaperLib.MulAction.firstCoordZeroSection`).

Using the shrinking sequence $u_n(0) = (n + 1)^{-1}$, $u_n(1) = 1$ in $H$, every orbit
$H \cdot x$ accumulates at $\sigma(x(1)) = (0, x(1))$ in $\mathbb{R}^{\{0, 1\}}$. Consequently,
every $H$-invariant closed subset $W \subseteq \mathbb{R}^{\{0, 1\}}$ satisfies
$\pi(W) = \sigma^{-1}(W)$, making $\pi$ a good quotient (`PaperLib.MulAction.IsGoodQuotient`)
between nontrivial Euclidean Hausdorff spaces with continuous group action. At the same time, the
origin has singleton orbit $H \cdot (0, 0) = \{(0, 0)\}$ whereas $(1, 0)$
(`PaperLib.MulAction.firstCoordUnitVec`) satisfies $\pi(1, 0) = \pi(0, 0) = 0$ and
$(1, 0) \notin H \cdot (0, 0)$, so $\pi$ is neither a geometric quotient
(`PaperLib.MulAction.IsGeometricQuotient`) nor a set-theoretic categorical quotient
(`PaperLib.MulAction.IsSetCategoricalQuotient`). All results are proved unconditionally under
standard Lean axioms.

## Main declarations

- `PaperLib.MulAction.firstCoordScaleSubgroup`, `PaperLib.MulAction.firstCoordScaleElem`: the
  subgroup $H = \{u \in (\mathbb{R}^\times)^{\{0, 1\}} \mid u(1) = 1\}$ and its canonical embedding
  $\mathbb{R}^\times \to H$ scaling coordinate $0$ and fixing coordinate $1$.
- `PaperLib.MulAction.firstCoordScaleProj`, `PaperLib.MulAction.firstCoordZeroSection`: the
  second-coordinate projection $\pi(x) = x(1)$ and continuous axis section $\sigma(t) = (0, t)$.
- `PaperLib.MulAction.firstCoordZeroSection_mem_closure_orbit`,
  `PaperLib.MulAction.firstCoordZeroSection_mem_of_isClosed_isInvariantSet`,
  `PaperLib.MulAction.image_firstCoordScaleProj_eq_preimage_firstCoordZeroSection`: orbit
  accumulation at $(0, x(1))$ and the identity $\pi(W) = \sigma^{-1}(W)$ for $H$-invariant closed
  subsets $W$.
- `PaperLib.MulAction.isGoodQuotient_firstCoordScaleProj`,
  `PaperLib.MulAction.not_isGeometricQuotient_firstCoordScaleProj`,
  `PaperLib.MulAction.not_isSetCategoricalQuotient_firstCoordScaleProj`,
  `PaperLib.MulAction.exists_nontrivial_t2Space_isGoodQuotient_not_isGeometricQuotient`: separation
  of good quotients from geometric and set-theoretic categorical quotients on nontrivial Hausdorff
  spaces.

## References

- D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994
  (ISBN 978-3-642-57916-5).
- A. Białynicki-Birula, *Quotients by Actions of Groups*, in *Algebraic Quotients. Torus Actions
  and Cohomology*, Springer, 2002 (DOI 10.1007/978-3-662-05071-2_1).
-/

public section

namespace PaperLib.MulAction

open _root_.MulAction PaperLib.Set

section FirstCoordScaleSetup

/-- The first-coordinate scaling subgroup
$H = \{u \in (\mathbb{R}^\times)^{\{0, 1\}} \mid u(1) = 1\}$ of $(\mathbb{R}^\times)^{\{0, 1\}}$,
acting coordinatewise on $\mathbb{R}^{\{0, 1\}}$ by scaling coordinate $0$ and fixing $1$. -/
@[expose]
def firstCoordScaleSubgroup : Subgroup (Fin 2 → ℝˣ) where
  carrier := {u : Fin 2 → ℝˣ | u 1 = 1}
  mul_mem' {u v} hu hv := by
    change (u * v) 1 = 1
    rw [Pi.mul_apply, hu, hv, mul_one]
  one_mem' := rfl
  inv_mem' {u} hu := by
    change u⁻¹ 1 = 1
    rw [Pi.inv_apply, hu, inv_one]

/-- Explicit structural unfolding of `PaperLib.MulAction.firstCoordScaleSubgroup`. -/
lemma firstCoordScaleSubgroup_def :
    firstCoordScaleSubgroup =
      { carrier := {u : Fin 2 → ℝˣ | u 1 = 1}
        mul_mem' := fun {u v} hu hv ↦ by
          change (u * v) 1 = 1
          rw [Pi.mul_apply, hu, hv, mul_one]
        one_mem' := rfl
        inv_mem' := fun {u} hu ↦ by
          change u⁻¹ 1 = 1
          rw [Pi.inv_apply, hu, inv_one] } :=
  rfl

/-- Membership in `PaperLib.MulAction.firstCoordScaleSubgroup` means fixing coordinate $1$ at
$1$. -/
@[simp, grind =]
lemma mem_firstCoordScaleSubgroup_iff {u : Fin 2 → ℝˣ} :
    u ∈ firstCoordScaleSubgroup ↔ u 1 = 1 :=
  Iff.rfl

/-- Coordinatewise scalar action of `u : firstCoordScaleSubgroup` on `x : Fin 2 → ℝ`. -/
lemma firstCoordScaleSubgroup_smul_apply (u : firstCoordScaleSubgroup) (x : Fin 2 → ℝ)
    (i : Fin 2) :
    (u • x) i = ((u : Fin 2 → ℝˣ) i : ℝ) * x i :=
  rfl

/-- At coordinate $0$, `u : firstCoordScaleSubgroup` scales `x 0` by `(u : Fin 2 → ℝˣ) 0`. -/
lemma firstCoordScaleSubgroup_smul_zero (u : firstCoordScaleSubgroup) (x : Fin 2 → ℝ) :
    (u • x) 0 = ((u : Fin 2 → ℝˣ) 0 : ℝ) * x 0 :=
  rfl

/-- At coordinate $1$, every `u : firstCoordScaleSubgroup` fixes `x 1`. -/
lemma firstCoordScaleSubgroup_smul_one (u : firstCoordScaleSubgroup) (x : Fin 2 → ℝ) :
    (u • x) 1 = x 1 := by
  rw [firstCoordScaleSubgroup_smul_apply, u.2, Units.val_one, one_mul]

/-- The subgroup `PaperLib.MulAction.firstCoordScaleSubgroup` is nontrivial, as witnessed by the
identity and reflection in coordinate $0$. -/
theorem nontrivial_firstCoordScaleSubgroup : Nontrivial firstCoordScaleSubgroup := by
  refine ⟨1, ⟨fun i ↦ if i = 0 then -1 else 1, rfl⟩, ?_⟩
  intro h
  have h0 : ((1 : ℝˣ) : ℝ) = ((-1 : ℝˣ) : ℝ) :=
    congrArg (fun u : firstCoordScaleSubgroup ↦ (((u : Fin 2 → ℝˣ) 0 : ℝˣ) : ℝ)) h
  simp only [Units.val_one, Units.val_neg] at h0
  exact (neg_lt_self zero_lt_one).ne h0.symm

/-- Constructs the element of `PaperLib.MulAction.firstCoordScaleSubgroup` with zeroth coordinate
`u₀` and first coordinate `1`. -/
@[expose]
def firstCoordScaleElem (u₀ : ℝˣ) : firstCoordScaleSubgroup :=
  ⟨fun i ↦ if i = 0 then u₀ else 1, by simp⟩

/-- Explicit subtype unfolding of `PaperLib.MulAction.firstCoordScaleElem`. -/
lemma firstCoordScaleElem_def (u₀ : ℝˣ) :
    firstCoordScaleElem u₀ = ⟨fun i ↦ if i = 0 then u₀ else 1, by simp⟩ :=
  rfl

/-- Underlying zeroth coordinate of `PaperLib.MulAction.firstCoordScaleElem u₀`. -/
@[simp, grind =]
lemma firstCoordScaleElem_coe_zero (u₀ : ℝˣ) :
    (firstCoordScaleElem u₀ : Fin 2 → ℝˣ) 0 = u₀ :=
  rfl

/-- Underlying first coordinate of `PaperLib.MulAction.firstCoordScaleElem u₀`. -/
@[simp, grind =]
lemma firstCoordScaleElem_coe_one (u₀ : ℝˣ) :
    (firstCoordScaleElem u₀ : Fin 2 → ℝˣ) 1 = 1 :=
  rfl

/-- Acting by `PaperLib.MulAction.firstCoordScaleElem u₀` multiplies coordinate $0$ by
`(u₀ : ℝ)`. -/
@[simp, grind =]
lemma firstCoordScaleElem_smul_zero (u₀ : ℝˣ) (x : Fin 2 → ℝ) :
    (firstCoordScaleElem u₀ • x) 0 = (u₀ : ℝ) * x 0 :=
  rfl

/-- Acting by `PaperLib.MulAction.firstCoordScaleElem u₀` fixes coordinate $1$. -/
@[simp, grind =]
lemma firstCoordScaleElem_smul_one (u₀ : ℝˣ) (x : Fin 2 → ℝ) :
    (firstCoordScaleElem u₀ • x) 1 = x 1 :=
  firstCoordScaleSubgroup_smul_one (firstCoordScaleElem u₀) x

/-- Second-coordinate projection $\pi : \mathbb{R}^{\{0, 1\}} \to \mathbb{R}$, $\pi(x) = x(1)$. -/
@[expose]
def firstCoordScaleProj (x : Fin 2 → ℝ) : ℝ :=
  x 1

/-- Explicit function-level unfolding of `PaperLib.MulAction.firstCoordScaleProj`. -/
lemma firstCoordScaleProj_def :
    firstCoordScaleProj = fun x : Fin 2 → ℝ ↦ x 1 :=
  rfl

/-- Pointwise evaluation of `PaperLib.MulAction.firstCoordScaleProj`. -/
@[simp, grind =]
lemma firstCoordScaleProj_apply (x : Fin 2 → ℝ) :
    firstCoordScaleProj x = x 1 :=
  rfl

/-- The zero-first-coordinate section $\sigma : \mathbb{R} \to \mathbb{R}^{\{0, 1\}}$ sending $t$
to $(0, t)$. -/
@[expose]
def firstCoordZeroSection (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 0 else t

/-- Explicit function-level unfolding of `PaperLib.MulAction.firstCoordZeroSection`. -/
lemma firstCoordZeroSection_def :
    firstCoordZeroSection = fun (t : ℝ) (i : Fin 2) ↦ if i = 0 then 0 else t :=
  rfl

/-- Evaluating `PaperLib.MulAction.firstCoordZeroSection t` at coordinate $0$ yields $0$. -/
@[simp, grind =]
lemma firstCoordZeroSection_zero (t : ℝ) :
    firstCoordZeroSection t 0 = 0 :=
  rfl

/-- Evaluating `PaperLib.MulAction.firstCoordZeroSection t` at coordinate $1$ yields $t$. -/
@[simp, grind =]
lemma firstCoordZeroSection_one (t : ℝ) :
    firstCoordZeroSection t 1 = t :=
  rfl

/-- At $t = 0$, `PaperLib.MulAction.firstCoordZeroSection 0` equals $0 \in \mathbb{R}^{\{0, 1\}}$.
-/
lemma firstCoordZeroSection_zero_eq :
    firstCoordZeroSection 0 = 0 := by
  ext i
  change (if i = 0 then (0 : ℝ) else 0) = 0
  exact ite_self 0

/-- `PaperLib.MulAction.firstCoordZeroSection` is a right inverse to
`PaperLib.MulAction.firstCoordScaleProj`. -/
lemma rightInverse_firstCoordZeroSection_firstCoordScaleProj :
    Function.RightInverse firstCoordZeroSection firstCoordScaleProj :=
  fun t ↦ by simp

/-- Composing `PaperLib.MulAction.firstCoordScaleProj` with
`PaperLib.MulAction.firstCoordZeroSection` is `id`. -/
@[simp]
lemma firstCoordScaleProj_comp_firstCoordZeroSection :
    firstCoordScaleProj ∘ firstCoordZeroSection = id :=
  funext rightInverse_firstCoordZeroSection_firstCoordScaleProj

/-- `PaperLib.MulAction.firstCoordZeroSection` is continuous for the product topology on
$\mathbb{R}^{\{0, 1\}}$. -/
lemma continuous_firstCoordZeroSection : Continuous firstCoordZeroSection := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simpa only [firstCoordZeroSection_zero] using continuous_const
  · have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1
    simpa only [firstCoordZeroSection_one] using continuous_id'

/-- Every axis point $\sigma(t) = (0, t)$ is fixed by
`PaperLib.MulAction.firstCoordScaleSubgroup`. -/
lemma smul_firstCoordZeroSection (u : firstCoordScaleSubgroup) (t : ℝ) :
    u • firstCoordZeroSection t = firstCoordZeroSection t := by
  ext i
  by_cases hi : i = 0
  · subst hi
    rw [firstCoordScaleSubgroup_smul_zero, firstCoordZeroSection_zero, mul_zero]
  · have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1
    exact firstCoordScaleSubgroup_smul_one u (firstCoordZeroSection t)

/-- Every axis point $\sigma(t) = (0, t)$ has singleton orbit under
`PaperLib.MulAction.firstCoordScaleSubgroup`. -/
theorem orbit_firstCoordZeroSection (t : ℝ) :
    orbit firstCoordScaleSubgroup (firstCoordZeroSection t) = {firstCoordZeroSection t} := by
  refine _root_.Set.Subset.antisymm ?_
    (_root_.Set.singleton_subset_iff.mpr (mem_orbit_self (firstCoordZeroSection t)))
  rintro y ⟨u, rfl⟩
  rw [_root_.Set.mem_singleton_iff]
  exact smul_firstCoordZeroSection u t

end FirstCoordScaleSetup

section OrbitAccumulation

/-- Part (a), orbit-closure form: for every $x \in \mathbb{R}^{\{0, 1\}}$, the axis point
$\sigma(x(1)) = (0, x(1))$ belongs to the topological closure of the orbit $H \cdot x$ under
`PaperLib.MulAction.firstCoordScaleSubgroup`. -/
theorem firstCoordZeroSection_mem_closure_orbit (x : Fin 2 → ℝ) :
    firstCoordZeroSection (x 1) ∈ closure (orbit firstCoordScaleSubgroup x) := by
  let u : ℕ → firstCoordScaleSubgroup :=
    fun n ↦ firstCoordScaleElem (Units.mk0 ((n + 1 : ℝ)⁻¹) (by positivity))
  have htend : Filter.Tendsto (fun n : ℕ ↦ u n • x) Filter.atTop
      (nhds (firstCoordZeroSection (x 1))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi
      rw [firstCoordZeroSection_zero, ← zero_mul (x 0)]
      simp_rw [u, firstCoordScaleElem_smul_zero, Units.val_mk0, ← one_div]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (x 0)
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      rw [firstCoordZeroSection_one]
      simp_rw [u, firstCoordScaleElem_smul_one]
      exact tendsto_const_nhds
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ mem_orbit x (u n))

/-- Part (a): for every closed subset $W \subseteq \mathbb{R}^{\{0, 1\}}$ invariant under
`PaperLib.MulAction.firstCoordScaleSubgroup` and every $x \in W$, $(0, x(1)) \in W$. -/
theorem firstCoordZeroSection_mem_of_isClosed_isInvariantSet {W : _root_.Set (Fin 2 → ℝ)}
    (hW_closed : IsClosed W) (hW_inv : IsInvariantSet firstCoordScaleSubgroup W)
    {x : Fin 2 → ℝ} (hx : x ∈ W) :
    firstCoordZeroSection (x 1) ∈ W := by
  have horb : orbit firstCoordScaleSubgroup x ⊆ W := by
    rintro y ⟨u, rfl⟩
    exact hW_inv.smul_mem u hx
  exact hW_closed.closure_subset_iff.mpr horb (firstCoordZeroSection_mem_closure_orbit x)

/-- For every closed subset $W \subseteq \mathbb{R}^{\{0, 1\}}$ invariant under
`PaperLib.MulAction.firstCoordScaleSubgroup`, its direct image $\pi(W)$ under
`PaperLib.MulAction.firstCoordScaleProj` coincides with the section preimage $\sigma^{-1}(W)$. -/
theorem image_firstCoordScaleProj_eq_preimage_firstCoordZeroSection {W : _root_.Set (Fin 2 → ℝ)}
    (hW_closed : IsClosed W) (hW_inv : IsInvariantSet firstCoordScaleSubgroup W) :
    firstCoordScaleProj '' W = firstCoordZeroSection ⁻¹' W := by
  ext t
  simp only [_root_.Set.mem_image, _root_.Set.mem_preimage, firstCoordScaleProj_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact firstCoordZeroSection_mem_of_isClosed_isInvariantSet hW_closed hW_inv hx
  · intro ht
    exact ⟨firstCoordZeroSection t, ht, firstCoordZeroSection_one t⟩

end OrbitAccumulation

section GoodVsGeometricSeparation

/-- The second-coordinate projection `PaperLib.MulAction.firstCoordScaleProj` is continuous. -/
lemma continuous_firstCoordScaleProj : Continuous firstCoordScaleProj := by
  rw [firstCoordScaleProj_def]
  exact continuous_apply 1

/-- The second-coordinate projection `PaperLib.MulAction.firstCoordScaleProj` is surjective. -/
lemma surjective_firstCoordScaleProj : Function.Surjective firstCoordScaleProj :=
  rightInverse_firstCoordZeroSection_firstCoordScaleProj.surjective

/-- `PaperLib.MulAction.firstCoordScaleProj` is invariant under
`PaperLib.MulAction.firstCoordScaleSubgroup`. -/
lemma isInvariantMap_firstCoordScaleProj :
    IsInvariantMap firstCoordScaleSubgroup firstCoordScaleProj :=
  isInvariantMap_iff.mpr fun u x ↦ by
    rw [firstCoordScaleProj_apply, firstCoordScaleProj_apply, firstCoordScaleSubgroup_smul_one]

/-- `PaperLib.MulAction.firstCoordScaleProj` maps every closed subset
$W \subseteq \mathbb{R}^{\{0, 1\}}$ invariant under `PaperLib.MulAction.firstCoordScaleSubgroup` to
a closed subset of $\mathbb{R}$. -/
theorem isClosed_image_firstCoordScaleProj {W : _root_.Set (Fin 2 → ℝ)}
    (hW_closed : IsClosed W) (hW_inv : IsInvariantSet firstCoordScaleSubgroup W) :
    IsClosed (firstCoordScaleProj '' W) := by
  rw [image_firstCoordScaleProj_eq_preimage_firstCoordZeroSection hW_closed hW_inv]
  exact hW_closed.preimage continuous_firstCoordZeroSection

/-- `PaperLib.MulAction.firstCoordScaleProj` maps disjoint closed subsets
$W_1, W_2 \subseteq \mathbb{R}^{\{0, 1\}}$ invariant under
`PaperLib.MulAction.firstCoordScaleSubgroup` to disjoint subsets of $\mathbb{R}$. -/
theorem disjoint_image_firstCoordScaleProj {W₁ W₂ : _root_.Set (Fin 2 → ℝ)}
    (hW₁_closed : IsClosed W₁) (hW₂_closed : IsClosed W₂)
    (hW₁_inv : IsInvariantSet firstCoordScaleSubgroup W₁)
    (hW₂_inv : IsInvariantSet firstCoordScaleSubgroup W₂)
    (hdisj : Disjoint W₁ W₂) :
    Disjoint (firstCoordScaleProj '' W₁) (firstCoordScaleProj '' W₂) := by
  rw [image_firstCoordScaleProj_eq_preimage_firstCoordZeroSection hW₁_closed hW₁_inv,
    image_firstCoordScaleProj_eq_preimage_firstCoordZeroSection hW₂_closed hW₂_inv]
  exact hdisj.preimage firstCoordZeroSection

/-- Part (b), good-quotient property: `PaperLib.MulAction.firstCoordScaleProj` is a good quotient
for the action of `PaperLib.MulAction.firstCoordScaleSubgroup` on $\mathbb{R}^{\{0, 1\}}$. -/
theorem isGoodQuotient_firstCoordScaleProj :
    IsGoodQuotient firstCoordScaleSubgroup firstCoordScaleProj :=
  isGoodQuotient_iff.mpr ⟨continuous_firstCoordScaleProj, isInvariantMap_firstCoordScaleProj,
    surjective_firstCoordScaleProj,
    fun W hW_closed hW_inv ↦ isClosed_image_firstCoordScaleProj (W := W) hW_closed hW_inv,
    fun W₁ W₂ hW₁_closed hW₂_closed hW₁_inv hW₂_inv hdisj ↦
      disjoint_image_firstCoordScaleProj (W₁ := W₁) (W₂ := W₂) hW₁_closed hW₂_closed hW₁_inv
        hW₂_inv hdisj⟩

/-- `PaperLib.MulAction.firstCoordScaleProj` is a topological quotient map. -/
theorem isQuotientMap_firstCoordScaleProj :
    _root_.Topology.IsQuotientMap firstCoordScaleProj :=
  isGoodQuotient_firstCoordScaleProj.isQuotientMap

/-- Under `PaperLib.MulAction.firstCoordScaleSubgroup`, the origin
$(0, 0) \in \mathbb{R}^{\{0, 1\}}$ has singleton orbit $\{(0, 0)\}$. -/
theorem orbit_zero_firstCoordScaleSubgroup :
    orbit firstCoordScaleSubgroup (0 : Fin 2 → ℝ) = {0} := by
  simpa only [firstCoordZeroSection_zero_eq] using orbit_firstCoordZeroSection 0

/-- The first-coordinate unit vector $(1, 0) \in \mathbb{R}^{\{0, 1\}}$, whose projection under
`PaperLib.MulAction.firstCoordScaleProj` agrees with $\pi(0, 0) = 0$ even though $(1, 0)$ lies
outside the orbit of $(0, 0)$. -/
@[expose]
def firstCoordUnitVec : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else 0

/-- Explicit function-level unfolding of `PaperLib.MulAction.firstCoordUnitVec`. -/
lemma firstCoordUnitVec_def :
    firstCoordUnitVec = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Evaluating `PaperLib.MulAction.firstCoordUnitVec` at coordinate $0$ yields $1$. -/
@[simp, grind =]
lemma firstCoordUnitVec_zero : firstCoordUnitVec 0 = 1 :=
  rfl

/-- Evaluating `PaperLib.MulAction.firstCoordUnitVec` at coordinate $1$ yields $0$. -/
@[simp, grind =]
lemma firstCoordUnitVec_one : firstCoordUnitVec 1 = 0 :=
  rfl

/-- The vector $(1, 0)$ (`PaperLib.MulAction.firstCoordUnitVec`) lies outside the orbit of $(0, 0)$
under `PaperLib.MulAction.firstCoordScaleSubgroup`. -/
theorem firstCoordUnitVec_notMem_orbit_zero :
    firstCoordUnitVec ∉ orbit firstCoordScaleSubgroup (0 : Fin 2 → ℝ) := by
  rw [orbit_zero_firstCoordScaleSubgroup, _root_.Set.mem_singleton_iff]
  intro h
  have h0 : firstCoordUnitVec 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
  rw [firstCoordUnitVec_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- The closed orbit $H \cdot (0, 0) = \{(0, 0)\}$ is not saturated with respect to the good
quotient `PaperLib.MulAction.firstCoordScaleProj`, since $\pi(1, 0) = \pi(0, 0) = 0$ while
$(1, 0) \notin H \cdot (0, 0)$. -/
theorem not_isSaturated_orbit_zero_firstCoordScaleProj :
    ¬ IsSaturated firstCoordScaleProj (orbit firstCoordScaleSubgroup (0 : Fin 2 → ℝ)) := by
  intro hsat
  have hπ : firstCoordScaleProj firstCoordUnitVec = firstCoordScaleProj (0 : Fin 2 → ℝ) := rfl
  exact firstCoordUnitVec_notMem_orbit_zero
    (isSaturated_iff.mp hsat (mem_orbit_self (0 : Fin 2 → ℝ)) hπ)

/-- Part (b), failure of geometric-quotient orbit separation:
`PaperLib.MulAction.firstCoordScaleProj` is not a geometric quotient for
`PaperLib.MulAction.firstCoordScaleSubgroup`, because $\pi(1, 0) = 0 = \pi(0, 0)$ whereas
$(1, 0) \notin H \cdot (0, 0)$. -/
theorem not_isGeometricQuotient_firstCoordScaleProj :
    ¬ IsGeometricQuotient firstCoordScaleSubgroup firstCoordScaleProj := by
  intro hgeom
  have hπ : firstCoordScaleProj firstCoordUnitVec = firstCoordScaleProj (0 : Fin 2 → ℝ) := rfl
  exact firstCoordUnitVec_notMem_orbit_zero (hgeom.eq_iff_mem_orbit.mp hπ)

/-- Part (b), failure of categorical quotient property: `PaperLib.MulAction.firstCoordScaleProj` is
not a set-theoretic categorical quotient for `PaperLib.MulAction.firstCoordScaleSubgroup`. -/
theorem not_isSetCategoricalQuotient_firstCoordScaleProj :
    ¬ IsSetCategoricalQuotient firstCoordScaleSubgroup firstCoordScaleProj :=
  mt IsSetCategoricalQuotient.isGeometricQuotient not_isGeometricQuotient_firstCoordScaleProj

/-- Non-vacuity separation witness between good quotients and geometric (or set-theoretic
categorical) quotients: there exist a nontrivial topological group $G$ acting continuously on a
nontrivial Hausdorff space $X$, a nontrivial Hausdorff space $Y$, and a good quotient
$\pi : X \to Y$ that is neither a geometric quotient nor a set-theoretic categorical quotient. -/
theorem exists_nontrivial_t2Space_isGoodQuotient_not_isGeometricQuotient :
    ∃ (G X Y : Type) (instG : Group G) (instAct : MulAction G X)
      (tG : TopologicalSpace G) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (π : X → Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧
        @T2Space X tX ∧ @T2Space Y tY ∧
        @ContinuousSMul G X instAct.toSMul tG tX ∧
        @IsGoodQuotient G X Y instG instAct tX tY π ∧
        ¬ @IsGeometricQuotient G X Y instG instAct π ∧
        ¬ @IsSetCategoricalQuotient G X Y instG instAct π :=
  ⟨firstCoordScaleSubgroup, Fin 2 → ℝ, ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, firstCoordScaleProj,
    nontrivial_firstCoordScaleSubgroup, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    isGoodQuotient_firstCoordScaleProj,
    not_isGeometricQuotient_firstCoordScaleProj,
    not_isSetCategoricalQuotient_firstCoordScaleProj⟩

end GoodVsGeometricSeparation

end PaperLib.MulAction
