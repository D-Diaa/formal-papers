module

public import PaperLib.Algebra.AffineMonoid.Gordan
public import PaperLib.Combinatorics.LatticePolytope.Unimodular

import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Cones over Lattice Polytopes and the Integer Decomposition Property

This module develops cones over convex sets and lattice polytopes $P \subseteq \mathbb{R}^\iota$
embedded at height $1$ inside $\mathbb{R}^{\mathrm{Option}\,\iota}$, their integer cone monoids
$M(P) = \mathrm{cone}(P) \cap \mathbb{Z}^{\mathrm{Option}\,\iota}$, positive height gradings,
Gordan finite generation, the integer decomposition property (`IsIDP`), unimodular affine and
reindexing invariance, and the Hilbert-basis height-$1$ characterization under standard Lean axioms.

## Main declarations

- Cone lifts, cones over subsets, and integer cone monoids:
  `LatticePolytope.coneLift`, `LatticePolytope.intConeLift`, `LatticePolytope.coneOver`,
  `LatticePolytope.coneOver_convexHull`, `LatticePolytope.mem_coneOver_iff`,
  `LatticePolytope.coneLift_zero_mem_coneOver_iff`,
  `LatticePolytope.coneLift_mem_coneOver_iff_of_pos`, `LatticePolytope.coneMonoid`,
  `LatticePolytope.mem_coneMonoid_iff_latticeSet`,
  `LatticePolytope.intConeLift_mem_coneMonoid_iff`,
  `LatticePolytope.hasPositiveGrading_coneMonoid`,
  `LatticePolytope.subsingleton_addUnits_coneMonoid`,
  `LatticePolytope.IsLatticePolytope.fg_coneMonoid`.
- Integer decomposition property and Hilbert basis characterization:
  `LatticePolytope.IsIDP`, `LatticePolytope.isIDP_iff_latticeSet`,
  `LatticePolytope.IsIDP.image_affineEquiv`, `LatticePolytope.isIDP_image_affineEquiv_iff`,
  `LatticePolytope.isIDP_reindexPolytope_iff`,
  `LatticePolytope.addIrreducible_of_height_one_coneMonoid`,
  `LatticePolytope.isIDP_iff_hilbertBasis_eq_height_one`,
  `LatticePolytope.IsLatticePolytope.isIDP_iff_hilbertBasis_eq_height_one`.
-/

public section

open scoped Pointwise

namespace LatticePolytope

/-! ### Cone lifts, cones over subsets, and integer cone monoids -/

section ConeOver

/-- Lift a height scalar $h \in \mathbb{R}$ and spatial vector $x \in \mathbb{R}^\iota$ to
$\mathbb{R}^{\mathrm{Option}\,\iota}$ (`none` = height $h$, `some i` = $x_i$). -/
def coneLift {ι : Type*} (h : ℝ) (x : ι → ℝ) : Option ι → ℝ :=
  Option.elim' h x

/-- Definitional characterization of `LatticePolytope.coneLift`. -/
theorem coneLift_def {ι : Type*} (h : ℝ) (x : ι → ℝ) :
    coneLift h x = Option.elim' h x := by rfl

/-- Evaluating `LatticePolytope.coneLift` at `none` recovers the height scalar. -/
@[simp, grind =]
lemma coneLift_none {ι : Type*} (h : ℝ) (x : ι → ℝ) :
    coneLift h x none = h := by rfl

/-- Evaluating `LatticePolytope.coneLift` at `some i` recovers coordinate $i$. -/
@[simp, grind =]
lemma coneLift_some {ι : Type*} (h : ℝ) (x : ι → ℝ) (i : ι) :
    coneLift h x (some i) = x i := by rfl

/-- Lift an integer height $h \in \mathbb{Z}$ and spatial lattice vector $z \in \mathbb{Z}^\iota$
to $\mathbb{Z}^{\mathrm{Option}\,\iota}$ (`none` = height $h$, `some i` = $z_i$). -/
def intConeLift {ι : Type*} (h : ℤ) (z : ι → ℤ) : Option ι → ℤ :=
  Option.elim' h z

/-- Definitional characterization of `LatticePolytope.intConeLift`. -/
theorem intConeLift_def {ι : Type*} (h : ℤ) (z : ι → ℤ) :
    intConeLift h z = Option.elim' h z := by rfl

/-- Evaluating `LatticePolytope.intConeLift` at `none` recovers the integer height. -/
@[simp, grind =]
lemma intConeLift_none {ι : Type*} (h : ℤ) (z : ι → ℤ) :
    intConeLift h z none = h := by rfl

/-- Evaluating `LatticePolytope.intConeLift` at `some i` recovers integer coordinate $i$. -/
@[simp, grind =]
lemma intConeLift_some {ι : Type*} (h : ℤ) (z : ι → ℤ) (i : ι) :
    intConeLift h z (some i) = z i := by rfl

/-- Coordinatewise inclusion commutes with `intConeLift` and `coneLift`. -/
@[simp, grind =]
theorem intCast_intConeLift {ι : Type*} (h : ℤ) (z : ι → ℤ) :
    intCast (intConeLift h z) = coneLift (h : ℝ) (intCast z) := by
  funext o; cases o <;> rfl

/-- `intConeLift` is additive in height and spatial coordinates. -/
@[simp, grind =]
theorem intConeLift_add {ι : Type*} (h₁ h₂ : ℤ) (z₁ z₂ : ι → ℤ) :
    intConeLift (h₁ + h₂) (z₁ + z₂) = intConeLift h₁ z₁ + intConeLift h₂ z₂ := by
  funext o; cases o <;> rfl

/-- `intConeLift` maps `(0, 0)` to `0`. -/
@[simp, grind =]
theorem intConeLift_zero {ι : Type*} :
    intConeLift 0 (0 : ι → ℤ) = 0 := by
  funext o; cases o <;> rfl

private lemma coneLift_add {ι : Type*} (h₁ h₂ : ℝ) (x₁ x₂ : ι → ℝ) :
    coneLift (h₁ + h₂) (x₁ + x₂) = coneLift h₁ x₁ + coneLift h₂ x₂ := by
  funext o; cases o <;> rfl

private lemma coneLift_smul {ι : Type*} (r h : ℝ) (x : ι → ℝ) :
    r • coneLift h x = coneLift (r * h) (r • x) := by
  funext o; cases o <;> rfl

private lemma intConeLift_sum {α ι : Type*} (s : Finset α) (h : α → ℤ) (z : α → ι → ℤ) :
    ∑ a ∈ s, intConeLift (h a) (z a) = intConeLift (∑ a ∈ s, h a) (∑ a ∈ s, z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The pointed cone $\mathrm{cone}(P) \subseteq \mathbb{R}^{\mathrm{Option}\,\iota}$ generated
over $\mathbb{R}_{\ge 0}$ by the height-$1$ lift of $P \subseteq \mathbb{R}^\iota$. -/
def coneOver {ι : Type*} (P : Set (ι → ℝ)) : PointedCone ℝ (Option ι → ℝ) :=
  PointedCone.hull ℝ (coneLift 1 '' P)

/-- Definitional characterization of `LatticePolytope.coneOver`. -/
theorem coneOver_def {ι : Type*} (P : Set (ι → ℝ)) :
    coneOver P = PointedCone.hull ℝ (coneLift 1 '' P) := by rfl

/-- Taking the cone over a convex hull agrees with the pointed cone generated by the height-$1$
lifts of the generating set. -/
theorem coneOver_convexHull {ι : Type*} (S : Set (ι → ℝ)) :
    coneOver (convexHull ℝ S) = PointedCone.hull ℝ (coneLift 1 '' S) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (subset_convexHull ℝ S)))
  rw [coneOver_def, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  let T : Set (ι → ℝ) := {z : ι → ℝ | coneLift 1 z ∈ PointedCone.hull ℝ (coneLift 1 '' S)}
  have hconv : Convex ℝ T := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have heq : coneLift 1 (a • x₁ + b • x₂) = a • coneLift 1 x₁ + b • coneLift 1 x₂ := by
      rw [coneLift_smul, coneLift_smul, ← coneLift_add, mul_one, mul_one, hab]
    change coneLift 1 (a • x₁ + b • x₂) ∈ PointedCone.hull ℝ (coneLift 1 '' S)
    rw [heq]
    exact (PointedCone.hull ℝ (coneLift 1 '' S)).add_mem
      (PointedCone.smul_mem _ ha hx₁) (PointedCone.smul_mem _ hb hx₂)
  have hsub : S ⊆ T := fun z hz ↦ PointedCone.subset_hull (Set.mem_image_of_mem _ hz)
  exact convexHull_min hsub hconv hx

/-- Dilation-slice characterization of membership in `coneOver P` for a convex set
$P \subseteq \mathbb{R}^\iota$. -/
theorem mem_coneOver_iff {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    {y : Option ι → ℝ} :
    y ∈ coneOver P ↔
      0 ≤ y none ∧ (y none = 0 → y = 0) ∧ (0 < y none → (fun i ↦ y (some i)) ∈ (y none) • P) := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨p, hp, rfl⟩
      exact ⟨zero_le_one, fun h ↦ absurd h one_ne_zero, fun _ ↦ by simpa using hp⟩
    | zero => exact ⟨le_rfl, fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
    | add u v _ _ ihu ihv =>
      refine ⟨add_nonneg ihu.1 ihv.1, fun h0 ↦ ?_, fun hpos ↦ ?_⟩
      · have h0' : u none + v none = 0 := h0
        have hu0 : u none = 0 := le_antisymm (by linarith [ihu.1, ihv.1]) ihu.1
        have hv0 : v none = 0 := le_antisymm (by linarith [ihu.1, ihv.1]) ihv.1
        rw [ihu.2.1 hu0, ihv.2.1 hv0, add_zero]
      · rcases eq_or_lt_of_le ihu.1 with hu0 | hupos
        · rw [ihu.2.1 hu0.symm, zero_add] at hpos ⊢; exact ihv.2.2 hpos
        · rcases eq_or_lt_of_le ihv.1 with hv0 | hvpos
          · rw [ihv.2.1 hv0.symm, add_zero] at hpos ⊢; exact ihu.2.2 hpos
          · rcases ihu.2.2 hupos with ⟨p₁, hp₁, hp₁_eq⟩
            rcases ihv.2.2 hvpos with ⟨p₂, hp₂, hp₂_eq⟩
            obtain ⟨q, hqP, hq_eq⟩ := hconv.exists_mem_add_smul_eq hp₁ hp₂ hupos.le hvpos.le
            refine ⟨q, hqP, ?_⟩
            funext i
            exact (congrFun hq_eq i).trans
              (congrArg₂ (· + ·) (congrFun hp₁_eq i) (congrFun hp₂_eq i))
    | smul c u _ ihu =>
      change 0 ≤ c.1 * u none ∧ (c.1 * u none = 0 → c.1 • u = 0) ∧
        (0 < c.1 * u none → c.1 • (fun i ↦ u (some i)) ∈ (c.1 * u none) • P)
      refine ⟨mul_nonneg c.2 ihu.1, fun h0 ↦ ?_, fun hpos ↦ ?_⟩
      · rcases mul_eq_zero.mp h0 with hc0 | hu0
        · rw [hc0, zero_smul]
        · rw [ihu.2.1 hu0, smul_zero]
      · rcases ihu.2.2 (pos_of_mul_pos_right hpos c.2) with ⟨p, hpP, hp_eq⟩
        have hp' : u none • p = fun i ↦ u (some i) := hp_eq
        exact ⟨p, hpP, by dsimp only; rw [← hp', smul_smul]⟩
  · rintro ⟨h0, hzero, hpos⟩
    rcases eq_or_lt_of_le h0 with hn0 | hnpos
    · rw [hzero hn0.symm]; exact (coneOver P).zero_mem
    · rcases hpos hnpos with ⟨p, hpP, hp_eq⟩
      have heq : y = y none • coneLift 1 p := by
        funext o; cases o with | none => simp | some i => exact (congrFun hp_eq i).symm
      rw [heq]
      exact PointedCone.smul_mem (coneOver P) hnpos.le (PointedCone.subset_hull ⟨p, hpP, rfl⟩)

/-- A height-$0$ cone lift lies in `coneOver P` (for convex $P$) if and only if its spatial vector
is $0$. -/
theorem coneLift_zero_mem_coneOver_iff {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    {x : ι → ℝ} :
    coneLift 0 x ∈ coneOver P ↔ x = 0 := by
  rw [mem_coneOver_iff hconv]
  refine ⟨fun ⟨_, hz, _⟩ ↦ funext fun i ↦ congrFun (hz rfl) (some i), ?_⟩
  rintro rfl
  exact ⟨le_rfl, fun _ ↦ by funext o; cases o <;> rfl, fun h ↦ absurd h (lt_irrefl 0)⟩

/-- A positive-height cone lift `coneLift h x` ($h > 0$) lies in `coneOver P` (for convex $P$) if
and only if $x \in h \cdot P$. -/
theorem coneLift_mem_coneOver_iff_of_pos {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    {h : ℝ} (hh : 0 < h) {x : ι → ℝ} :
    coneLift h x ∈ coneOver P ↔ x ∈ h • P := by
  rw [mem_coneOver_iff hconv]
  simp [hh.le, hh.ne', hh]

/-- The integer cone monoid $M(P) = \mathrm{cone}(P) \cap \mathbb{Z}^{\mathrm{Option}\,\iota}$ of
a subset $P \subseteq \mathbb{R}^\iota$. -/
def coneMonoid {ι : Type*} (P : Set (ι → ℝ)) : AddSubmonoid (Option ι → ℤ) where
  carrier := {w : Option ι → ℤ | intCast w ∈ (coneOver P : Set (Option ι → ℝ))}
  zero_mem' := by change intCast (0 : Option ι → ℤ) ∈ coneOver P; rw [intCast_zero]; simp
  add_mem' {a b} ha hb := by
    change intCast (a + b) ∈ coneOver P; rw [intCast_add]; exact (coneOver P).add_mem ha hb

/-- Definitional characterization of `LatticePolytope.coneMonoid`. -/
theorem coneMonoid_def {ι : Type*} (P : Set (ι → ℝ)) :
    (coneMonoid P : Set (Option ι → ℤ)) =
      {w : Option ι → ℤ | intCast w ∈ (coneOver P : Set (Option ι → ℝ))} := by rfl

/-- Membership in `LatticePolytope.coneMonoid` is membership of the real cast in `coneOver P`. -/
@[simp, grind =]
lemma mem_coneMonoid_iff {ι : Type*} {P : Set (ι → ℝ)} {w : Option ι → ℤ} :
    w ∈ coneMonoid P ↔ intCast w ∈ coneOver P := by rfl

private lemma nonneg_none_of_mem_coneMonoid {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    {w : Option ι → ℤ} (hw : w ∈ coneMonoid P) : 0 ≤ w none := by
  have hmem := ((mem_coneOver_iff hconv).mp hw).1
  rw [intCast_apply] at hmem
  exact_mod_cast hmem

private lemma eq_zero_of_mem_coneMonoid_of_none_eq_zero {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) {w : Option ι → ℤ} (hw : w ∈ coneMonoid P)
    (hw0 : w none = 0) : w = 0 :=
  intCast_injective <| by
    rw [intCast_zero]
    refine ((mem_coneOver_iff hconv).mp hw).2.1 ?_
    rw [intCast_apply, hw0, Int.cast_zero]

/-- Characterization of `coneMonoid P` via dilation lattice sets `latticeSet P` for convex nonempty
$P \subseteq \mathbb{R}^\iota$. -/
theorem mem_coneMonoid_iff_latticeSet {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    (hne : P.Nonempty) {w : Option ι → ℤ} :
    w ∈ coneMonoid P ↔ 0 ≤ w none ∧ (fun i ↦ w (some i)) ∈ latticeSet P (w none).toNat := by
  constructor
  · intro hw
    have hw0 : 0 ≤ w none := nonneg_none_of_mem_coneMonoid hconv hw
    refine ⟨hw0, ?_⟩
    rcases eq_or_lt_of_le hw0 with hzero | hwpos
    · rw [← hzero, Int.toNat_zero, latticeSet_zero_of_nonempty hne,
        eq_zero_of_mem_coneMonoid_of_none_eq_zero hconv hw hzero.symm]
      rfl
    · rw [mem_latticeSet, show ((w none).toNat : ℝ) = (w none : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg hw0]
      exact ((mem_coneOver_iff hconv).mp hw).2.2 (by rw [intCast_apply]; exact_mod_cast hwpos)
  · rintro ⟨hw0, hlat⟩
    rw [mem_coneMonoid_iff, mem_coneOver_iff hconv]
    have hcast : ((w none).toNat : ℝ) = (w none : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw0
    refine ⟨by rw [intCast_apply]; exact_mod_cast hw0, fun hz0 ↦ ?_, fun _ ↦ ?_⟩
    · have hw_zero : w none = 0 := Int.cast_eq_zero.mp hz0
      rw [hw_zero, Int.toNat_zero, latticeSet_zero_of_nonempty hne, Set.mem_singleton_iff] at hlat
      funext o; cases o with
      | none => exact hz0
      | some i => simp [intCast_apply, congrFun hlat i]
    · rw [intCast_apply]
      rwa [mem_latticeSet, hcast] at hlat

/-- An integer cone lift at natural height $m$ belongs to `coneMonoid P` (for convex nonempty $P$)
if and only if its spatial part belongs to `latticeSet P m`. -/
theorem intConeLift_mem_coneMonoid_iff {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    (hne : P.Nonempty) (m : ℕ) (z : ι → ℤ) :
    intConeLift (m : ℤ) z ∈ coneMonoid P ↔ z ∈ latticeSet P m := by
  rw [mem_coneMonoid_iff_latticeSet hconv hne]
  simp

/-- For any convex subset $P \subseteq \mathbb{R}^\iota$, the height functional
$w \mapsto w(\mathrm{none})$ equips `coneMonoid P` with a strictly positive integral grading. -/
theorem hasPositiveGrading_coneMonoid {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P) :
    AddCommMonoid.HasPositiveGrading (coneMonoid P) := by
  refine ⟨⟨{ toFun := fun w ↦ w.1 none, map_zero' := rfl, map_add' := fun _ _ ↦ rfl },
    fun w hw0 ↦ ?_⟩⟩
  have h0 : 0 ≤ w.1 none := nonneg_none_of_mem_coneMonoid hconv w.2
  exact lt_of_le_of_ne h0 fun hz ↦
    hw0 (Subtype.ext (eq_zero_of_mem_coneMonoid_of_none_eq_zero hconv w.2 hz.symm))

/-- For any convex subset $P \subseteq \mathbb{R}^\iota$, the integer cone monoid `coneMonoid P`
is pointed (has trivial additive units). -/
theorem subsingleton_addUnits_coneMonoid {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P) :
    Subsingleton (AddUnits (coneMonoid P)) :=
  (hasPositiveGrading_coneMonoid hconv).subsingleton_addUnits

/-- **Gordan's lemma for lattice polytopes**: for a finite index type $\iota$ and any lattice
polytope $P \subseteq \mathbb{R}^\iota$, the integer cone monoid `coneMonoid P` is finitely
generated. -/
theorem IsLatticePolytope.fg_coneMonoid {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) : AddMonoid.FG (coneMonoid P) := by
  classical
  let _ := Fintype.ofFinite ι
  rcases hP with ⟨S, rfl⟩
  let iQ : (Option ι → ℤ) →+ (Option ι → ℚ) :=
    { toFun := fun w o ↦ (w o : ℚ)
      map_zero' := by funext o; simp
      map_add' := fun u v ↦ by funext o; simp }
  let SQ : Finset (Option ι → ℚ) := S.image (fun s ↦ iQ (intConeLift 1 s))
  let CQ : PointedCone ℚ (Option ι → ℚ) := PointedCone.hull ℚ (SQ : Set (Option ι → ℚ))
  have hCQ_fg : CQ.FG := ⟨SQ, rfl⟩
  have heq : coneMonoid (convexHull ℝ (intCast '' (S : Set (ι → ℤ)))) = CQ.latticePoints iQ := by
    ext w
    rw [mem_coneMonoid_iff, coneOver_convexHull, PointedCone.mem_latticePoints]
    have himgR : coneLift 1 '' (intCast '' (S : Set (ι → ℤ))) =
        (fun s : ι → ℤ ↦ intCast (intConeLift 1 s)) '' (S : Set (ι → ℤ)) := by
      ext y; simp [intCast_intConeLift]
    rw [himgR]
    constructor
    · intro hwR
      by_contra hwQ
      obtain ⟨φ, hφC, hφw⟩ := hCQ_fg.exists_cone_dual_nonneg_and_lt_zero hwQ
      let Φ : (Option ι → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y ↦ ∑ o : Option ι, (φ (Pi.single o 1) : ℝ) * y o
          map_add' := fun y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r y ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun o _ ↦ by ring }
      have hΦ_cast : ∀ z : Option ι → ℤ, Φ (intCast z) = (φ (iQ z) : ℝ) := fun z ↦ by
        have hz : iQ z = ∑ o : Option ι, (iQ z o) • Pi.single o (1 : ℚ) := by
          funext p; simp [Pi.single_apply]
        have hφz : φ (iQ z) = ∑ o : Option ι, φ (Pi.single o 1) * iQ z o := by
          conv_lhs => rw [hz, map_sum]
          exact Finset.sum_congr rfl fun o _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        rw [hφz]; simp [Φ, iQ, intCast_apply]
      have hΦ_nonneg : ∀ y ∈ PointedCone.hull ℝ
          ((fun s : ι → ℤ ↦ intCast (intConeLift 1 s)) '' (S : Set (ι → ℤ))), 0 ≤ Φ y := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨s, hs, rfl⟩; rw [hΦ_cast]
          exact_mod_cast hφC _
            (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs)))
        | zero => simp
        | add _ _ _ _ hu hv => rw [map_add]; exact add_nonneg hu hv
        | smul c u _ hu =>
          change 0 ≤ Φ (c.1 • u); rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 hu
      have hw_nonneg := hΦ_nonneg _ hwR
      rw [hΦ_cast w] at hw_nonneg
      linarith [show (φ (iQ w) : ℝ) < 0 by exact_mod_cast hφw]
    · intro hwQ
      let castQR : (Option ι → ℚ) →+ (Option ι → ℝ) :=
        { toFun := fun u o ↦ (u o : ℝ)
          map_zero' := by funext o; simp
          map_add' := fun u v ↦ by funext o; simp }
      have hsub : ∀ u ∈ CQ, castQR u ∈ PointedCone.hull ℝ
          ((fun s : ι → ℤ ↦ intCast (intConeLift 1 s)) '' (S : Set (ι → ℤ))) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem v hv =>
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨s, hs, rfl⟩
          have hcast : castQR (iQ (intConeLift 1 s)) = intCast (intConeLift 1 s) := by
            funext o; simp [castQR, iQ, intCast_apply]
          exact hcast ▸ PointedCone.subset_hull ⟨s, hs, rfl⟩
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha =>
          let r : ℚ := c.1
          change castQR (r • a) ∈ _
          have hsmul : castQR (r • a) = (r : ℝ) • castQR a := by funext o; simp [castQR]
          rw [hsmul]
          exact PointedCone.smul_mem _ (by exact_mod_cast c.2) ha
      exact (show castQR (iQ w) = intCast w by funext o; simp [castQR, iQ, intCast_apply]) ▸
        hsub (iQ w) hwQ
  rw [AddMonoid.fg_iff_addSubmonoid_fg, heq]
  exact PointedCone.fg_latticePoints_hull_finset SQ iQ

end ConeOver

/-! ### Integer Decomposition Property (`IsIDP`) and Hilbert basis characterization -/

section IDP

/-- A subset $P \subseteq \mathbb{R}^\iota$ satisfies the integer decomposition property (`IsIDP`)
if every height-$m$ element ($m \ge 1$) of `coneMonoid P` decomposes as a sum of $m$ height-$1$
elements of `coneMonoid P`. -/
def IsIDP {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ w ∈ coneMonoid P, w none = (m : ℤ) →
    ∃ x : Fin m → ι → ℤ, (∀ k, intConeLift 1 (x k) ∈ coneMonoid P) ∧ w = ∑ k, intConeLift 1 (x k)

/-- Definitional characterization of `LatticePolytope.IsIDP`. -/
theorem isIDP_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsIDP P =
      (∀ (m : ℕ), 0 < m → ∀ w ∈ coneMonoid P, w none = (m : ℤ) →
        ∃ x : Fin m → ι → ℤ,
          (∀ k, intConeLift 1 (x k) ∈ coneMonoid P) ∧ w = ∑ k, intConeLift 1 (x k)) := by rfl

/-- Unfolding equivalence for `LatticePolytope.IsIDP`. -/
@[simp, grind =]
lemma isIDP_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsIDP P ↔
      ∀ (m : ℕ), 0 < m → ∀ w ∈ coneMonoid P, w none = (m : ℤ) →
        ∃ x : Fin m → ι → ℤ,
          (∀ k, intConeLift 1 (x k) ∈ coneMonoid P) ∧ w = ∑ k, intConeLift 1 (x k) := by rfl

/-- For a convex nonempty subset $P \subseteq \mathbb{R}^\iota$, `IsIDP P` is equivalent to every
$z \in L_m(P)$ ($m \ge 1$) decomposing as a sum of $m$ elements of $L_1(P)$. -/
theorem isIDP_iff_latticeSet {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    (hne : P.Nonempty) :
    IsIDP P ↔
      ∀ (m : ℕ), 0 < m → ∀ z ∈ latticeSet P m,
        ∃ x : Fin m → ι → ℤ, (∀ k, x k ∈ latticeSet P 1) ∧ z = ∑ k, x k := by
  rw [isIDP_iff]
  constructor
  · intro hidp m hm z hz
    obtain ⟨x, hx, hsum⟩ := hidp m hm (intConeLift (m : ℤ) z)
      ((intConeLift_mem_coneMonoid_iff hconv hne m z).mpr hz) rfl
    rw [intConeLift_sum] at hsum
    exact ⟨x, fun k ↦ (intConeLift_mem_coneMonoid_iff hconv hne 1 (x k)).mp (hx k),
      funext fun i ↦ congrFun hsum (some i)⟩
  · intro hlat m hm w hw hwm
    have hw_eq : w = intConeLift (m : ℤ) (fun i ↦ w (some i)) := by
      funext o; cases o with | none => exact hwm | some i => rfl
    obtain ⟨x, hx, hsum⟩ := hlat m hm _
      ((intConeLift_mem_coneMonoid_iff hconv hne m _).mp (hw_eq ▸ hw))
    refine ⟨x, fun k ↦ (intConeLift_mem_coneMonoid_iff hconv hne 1 (x k)).mpr (hx k), ?_⟩
    rw [intConeLift_sum, hw_eq, hsum]; simp

private noncomputable def coneRealLinearMap {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) :
    (Option ι → ℝ) →ₗ[ℝ] (Option κ → ℝ) where
  toFun y := coneLift (y none) (f.linear (fun i ↦ y (some i)) + y none • f 0)
  map_add' y₁ y₂ := by
    funext o; cases o with
    | none => simp
    | some j =>
      change (f.linear ((fun i ↦ y₁ (some i)) + (fun i ↦ y₂ (some i))) +
          (y₁ none + y₂ none) • f 0) j = _
      rw [map_add, add_smul]; simp [Pi.add_apply]; ring
  map_smul' r y := by
    funext o; cases o with
    | none => simp
    | some j =>
      change (f.linear (r • fun i ↦ y (some i)) + (r * y none) • f 0) j = _
      rw [map_smul, mul_smul]; simp [Pi.smul_apply, mul_add]

private lemma coneRealLinearMap_coneLift_one {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ))
    (x : ι → ℝ) :
    coneRealLinearMap f (coneLift 1 x) = coneLift 1 (f x) := by
  have hfx : f x = f.linear x + f 0 := by simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  funext o; cases o with | none => rfl | some j => simp [coneRealLinearMap, hfx]

private noncomputable def coneRealLinearEquiv {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) :
    (Option ι → ℝ) ≃ₗ[ℝ] (Option κ → ℝ) :=
  LinearEquiv.ofLinearMap (coneRealLinearMap f) (coneRealLinearMap f.symm)
    (LinearMap.ext fun y ↦ by
      have hf0 : f.linear (f.symm 0) + f 0 = 0 := by
        have h : f (f.symm 0) = f.linear (f.symm 0) + f 0 := by
          simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 (f.symm 0)
        simpa using h.symm
      funext o; cases o with
      | none => rfl
      | some j =>
        change (f.linear (f.symm.linear (fun k ↦ y (some k)) + y none • f.symm 0) +
            y none • f 0) j = y (some j)
        rw [map_add, map_smul, show f.linear (f.symm.linear (fun k ↦ y (some k))) =
          fun k ↦ y (some k) by simp, add_assoc, ← smul_add, hf0, smul_zero, add_zero])
    (LinearMap.ext fun y ↦ by
      have hfs0 : f.symm.linear (f 0) + f.symm 0 = 0 := by
        have h : f.symm (f 0) = f.symm.linear (f 0) + f.symm 0 := by
          simpa only [vadd_eq_add, add_zero] using f.symm.map_vadd 0 (f 0)
        simpa using h.symm
      funext o; cases o with
      | none => rfl
      | some i =>
        change (f.symm.linear (f.linear (fun k ↦ y (some k)) + y none • f 0) +
            y none • f.symm 0) i = y (some i)
        rw [map_add, map_smul, show f.symm.linear (f.linear (fun k ↦ y (some k))) =
          fun k ↦ y (some k) by simp, add_assoc, ← smul_add, hfs0, smul_zero, add_zero])

private lemma coneRealLinearEquiv_image_coneOver {ι κ : Type*} (f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ))
    (P : Set (ι → ℝ)) :
    (coneRealLinearEquiv f) '' (coneOver P : Set (Option ι → ℝ)) =
      (coneOver (f '' P) : Set (Option κ → ℝ)) := by
  change (PointedCone.map (coneRealLinearEquiv f).toLinearMap (coneOver P) : Set (Option κ → ℝ)) =
    (coneOver (f '' P) : Set (Option κ → ℝ))
  congr 1; rw [coneOver_def, coneOver_def]
  refine (Submodule.map_span
    ((coneRealLinearEquiv f).toLinearMap.restrictScalars {c : ℝ // 0 ≤ c}) _).trans ?_
  congr 1; ext y; simp only [Set.mem_image]
  constructor <;> rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · exact ⟨f x, ⟨x, hx, rfl⟩, (coneRealLinearMap_coneLift_one f x).symm⟩
  · exact ⟨coneLift 1 x, ⟨x, hx, rfl⟩, coneRealLinearMap_coneLift_one f x⟩

private lemma isUnimodularAffineEquiv_symm {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) : IsUnimodularAffineEquiv f.symm := by
  rw [isUnimodularAffineEquiv_iff] at hf ⊢; exact ⟨hf.2, hf.1⟩

private noncomputable def unimodularMapInt {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (z : ι → ℤ) : κ → ℤ :=
  ((isUnimodularAffineEquiv_iff.mp hf).1 z).choose

private lemma intCast_unimodularMapInt {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (z : ι → ℤ) :
    intCast (unimodularMapInt hf z) = f (intCast z) :=
  ((isUnimodularAffineEquiv_iff.mp hf).1 z).choose_spec.symm

private noncomputable def coneIntAddMap {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (w : Option ι → ℤ) : Option κ → ℤ :=
  intConeLift (w none)
    (unimodularMapInt hf (fun i ↦ w (some i)) - unimodularMapInt hf 0 +
      w none • unimodularMapInt hf 0)

private lemma intCast_coneIntAddMap {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (w : Option ι → ℤ) :
    intCast (coneIntAddMap hf w) = coneRealLinearEquiv f (intCast w) := by
  have hv₀ : intCast (unimodularMapInt hf 0) = f 0 := by
    simpa only [intCast_zero] using intCast_unimodularMapInt hf 0
  have hfw := intCast_unimodularMapInt hf (fun i ↦ w (some i))
  have hlin : f (intCast fun i ↦ w (some i)) = f.linear (intCast fun i ↦ w (some i)) + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 (intCast fun i ↦ w (some i))
  funext o; cases o with
  | none => rfl
  | some j =>
    change intCast (unimodularMapInt hf (fun i ↦ w (some i)) - unimodularMapInt hf 0 +
        w none • unimodularMapInt hf 0) j =
      (f.linear (fun i ↦ (w (some i) : ℝ)) + (w none : ℝ) • f 0) j
    rw [intCast_add, intCast_sub, intCast_zsmul, hfw, hv₀, hlin, add_sub_cancel_right]; rfl

private noncomputable def coneIntAddEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) : (Option ι → ℤ) ≃+ (Option κ → ℤ) where
  toFun := coneIntAddMap hf
  invFun := coneIntAddMap (isUnimodularAffineEquiv_symm hf)
  left_inv w := intCast_injective <| by
    rw [intCast_coneIntAddMap, intCast_coneIntAddMap]
    exact (coneRealLinearEquiv f).symm_apply_apply (intCast w)
  right_inv w := intCast_injective <| by
    rw [intCast_coneIntAddMap, intCast_coneIntAddMap]
    exact (coneRealLinearEquiv f).apply_symm_apply (intCast w)
  map_add' w₁ w₂ := intCast_injective <| by
    rw [intCast_add, intCast_coneIntAddMap, intCast_coneIntAddMap, intCast_coneIntAddMap,
      intCast_add, map_add]

private lemma coneIntAddEquiv_intConeLift_one {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (z : ι → ℤ) :
    coneIntAddEquiv hf (intConeLift 1 z) = intConeLift 1 (unimodularMapInt hf z) :=
  intCast_injective <| by
    change intCast (coneIntAddMap hf (intConeLift 1 z)) =
      intCast (intConeLift 1 (unimodularMapInt hf z))
    rw [intCast_coneIntAddMap, intCast_intConeLift, intCast_intConeLift, Int.cast_one,
      intCast_unimodularMapInt]
    exact coneRealLinearMap_coneLift_one f (intCast z)

private lemma coneIntAddEquiv_mem_coneMonoid {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} {w : Option ι → ℤ}
    (hw : w ∈ coneMonoid P) : coneIntAddEquiv hf w ∈ coneMonoid (f '' P) := by
  have hmem : coneRealLinearEquiv f (intCast w) ∈
      (coneRealLinearEquiv f) '' (coneOver P : Set (Option ι → ℝ)) := ⟨intCast w, hw, rfl⟩
  rw [coneRealLinearEquiv_image_coneOver] at hmem
  rw [mem_coneMonoid_iff]
  exact (intCast_coneIntAddMap hf w).symm ▸ hmem

/-- Unimodular affine equivalences preserve `LatticePolytope.IsIDP`. -/
theorem IsIDP.image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : IsIDP P) :
    IsIDP (f '' P) := by
  let E := coneIntAddEquiv hf
  have hEsmem : ∀ {u : Option κ → ℤ}, u ∈ coneMonoid (f '' P) → E.symm u ∈ coneMonoid P :=
    fun hu ↦ by
      have himg : f.symm '' (f '' P) = P := by ext; simp
      have hmem := coneIntAddEquiv_mem_coneMonoid (isUnimodularAffineEquiv_symm hf) hu
      rwa [himg] at hmem
  rw [isIDP_iff] at hP ⊢
  intro m hm w hw hwm
  obtain ⟨x, hx, hsum⟩ := hP m hm (E.symm w) (hEsmem hw) hwm
  refine ⟨fun k ↦ unimodularMapInt hf (x k), fun k ↦ ?_, ?_⟩
  · rw [← coneIntAddEquiv_intConeLift_one hf (x k)]
    exact coneIntAddEquiv_mem_coneMonoid hf (hx k)
  · calc w = E (E.symm w) := (E.apply_symm_apply w).symm
      _ = E (∑ k, intConeLift 1 (x k)) := by rw [hsum]
      _ = ∑ k, E (intConeLift 1 (x k)) := map_sum E _ _
      _ = ∑ k, intConeLift 1 (unimodularMapInt hf (x k)) :=
          Finset.sum_congr rfl fun k _ ↦ coneIntAddEquiv_intConeLift_one hf (x k)

/-- `IsIDP` is invariant under unimodular affine equivalences. -/
theorem isIDP_image_affineEquiv_iff {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} :
    IsIDP (f '' P) ↔ IsIDP P :=
  ⟨fun h ↦ (show f.symm '' (f '' P) = P by ext; simp) ▸
      h.image_affineEquiv (isUnimodularAffineEquiv_symm hf),
    fun h ↦ h.image_affineEquiv hf⟩

/-- `IsIDP` is invariant under coordinate reindexing. -/
theorem isIDP_reindexPolytope_iff {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)} :
    IsIDP (reindexPolytope e P) ↔ IsIDP P := by
  let L : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  let f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ) := L.toAffineEquiv
  have hf : IsUnimodularAffineEquiv f := by
    rw [isUnimodularAffineEquiv_iff]
    refine ⟨fun z ↦ ⟨z ∘ e.symm, by funext k; simp [f, L]⟩, fun w ↦ ⟨w ∘ e, ?_⟩⟩
    funext i; change L.symm (intCast w) i = (w (e i) : ℝ); simp [L]
  have himg : reindexPolytope e P = f '' P := by
    ext y
    exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun k ↦ by simp [f, L]⟩,
      fun ⟨_, hx, h⟩ ↦ h ▸ by simpa [mem_reindexPolytope, f, L, Function.comp_def] using hx⟩
  rw [himg]
  exact isIDP_image_affineEquiv_iff hf

/-- For a convex subset $P \subseteq \mathbb{R}^\iota$, every height-$1$ element of
`coneMonoid P` is additively irreducible in `coneMonoid P`. -/
theorem addIrreducible_of_height_one_coneMonoid {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) {w : coneMonoid P} (hw : w.1 none = 1) :
    AddIrreducible w := by
  have _ : Subsingleton (AddUnits (coneMonoid P)) := subsingleton_addUnits_coneMonoid hconv
  rw [addIrreducible_iff, isAddUnit_iff_eq_zero]
  refine ⟨fun h0 ↦ by have := congrArg (fun u : coneMonoid P ↦ u.1 none) h0; simp [hw] at this,
    fun a b hab ↦ ?_⟩
  have ha0 : 0 ≤ a.1 none := nonneg_none_of_mem_coneMonoid hconv a.2
  have hb0 : 0 ≤ b.1 none := nonneg_none_of_mem_coneMonoid hconv b.2
  have hsum : a.1 none + b.1 none = 1 := by
    have := congrArg (fun u : coneMonoid P ↦ u.1 none) hab; simpa [hw] using this.symm
  rcases (show a.1 none = 0 ∨ b.1 none = 0 by omega) with ha_zero | hb_zero
  · exact Or.inl (isAddUnit_iff_eq_zero.mpr (Subtype.ext
      (eq_zero_of_mem_coneMonoid_of_none_eq_zero hconv a.2 ha_zero)))
  · exact Or.inr (isAddUnit_iff_eq_zero.mpr (Subtype.ext
      (eq_zero_of_mem_coneMonoid_of_none_eq_zero hconv b.2 hb_zero)))

/-- **Hilbert basis height-$1$ characterization of IDP**: for a convex subset
$P \subseteq \mathbb{R}^\iota$ whose integer cone monoid `coneMonoid P` is finitely generated,
`IsIDP P` holds if and only if the Hilbert basis of `coneMonoid P` consists precisely of the
height-$1$ elements of `coneMonoid P`. -/
theorem isIDP_iff_hilbertBasis_eq_height_one {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) [AddMonoid.FG (coneMonoid P)] :
    IsIDP P ↔
      @Set.image (coneMonoid P) (Option ι → ℤ) Subtype.val
        (@AffineAddMonoid.hilbertBasis (coneMonoid P) _
          (subsingleton_addUnits_coneMonoid hconv) _) =
        {w : Option ι → ℤ | w ∈ coneMonoid P ∧ w none = 1} := by
  let _ : Subsingleton (AddUnits (coneMonoid P)) := subsingleton_addUnits_coneMonoid hconv
  let _ : IsCancelAdd (coneMonoid P) :=
    Subtype.val_injective.isCancelAdd Subtype.val (fun _ _ ↦ rfl)
  let H : Set (coneMonoid P) := {u : coneMonoid P | u.1 none = 1}
  have hH_sub_hb : H ⊆ (AffineAddMonoid.hilbertBasis (coneMonoid P) : Set (coneMonoid P)) :=
    fun _ hu ↦ AffineAddMonoid.mem_hilbertBasis_iff.mpr
      (addIrreducible_of_height_one_coneMonoid hconv hu)
  constructor
  · intro hidp
    have hcl : AddSubmonoid.closure H = ⊤ := by
      rw [eq_top_iff]; intro u _
      have hu0 : 0 ≤ u.1 none := nonneg_none_of_mem_coneMonoid hconv u.2
      rcases eq_or_lt_of_le hu0 with hzero | hpos
      · have hu_eq0 : u = 0 := Subtype.ext
          (eq_zero_of_mem_coneMonoid_of_none_eq_zero hconv u.2 hzero.symm)
        rw [hu_eq0]; exact zero_mem _
      · let m : ℕ := (u.1 none).toNat
        have hm_pos : 0 < m := by omega
        obtain ⟨x, hx, hsum⟩ := hidp m hm_pos u.1 u.2 (Int.toNat_of_nonneg hu0).symm
        let g : Fin m → coneMonoid P := fun k ↦ ⟨intConeLift 1 (x k), hx k⟩
        have hg_sum : u = ∑ k, g k := Subtype.ext <|
          hsum.trans (map_sum (coneMonoid P).subtype g Finset.univ).symm
        rw [hg_sum]
        exact sum_mem fun k _ ↦ AddSubmonoid.subset_closure (by simp [H, g])
    have heq : (AffineAddMonoid.hilbertBasis (coneMonoid P) : Set (coneMonoid P)) = H :=
      Set.Subset.antisymm (AffineAddMonoid.hilbertBasis_subset_of_closure_eq_top hcl) hH_sub_hb
    ext w; simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, (Set.ext_iff.mp heq u).mp hu⟩
    · rintro ⟨hwM, hw1⟩; exact ⟨⟨w, hwM⟩, (Set.ext_iff.mp heq ⟨w, hwM⟩).mpr hw1, rfl⟩
  · intro himg
    have hhb_eq : (AffineAddMonoid.hilbertBasis (coneMonoid P) : Set (coneMonoid P)) = H := by
      ext u
      have hval := Set.ext_iff.mp himg u.1
      simp only [Set.mem_image, Finset.mem_coe, Subtype.exists] at hval
      exact ⟨fun hu ↦ (hval.mp ⟨u.1, u.2, hu, rfl⟩).2,
        fun huH ↦ by rcases hval.mpr ⟨u.2, huH⟩ with ⟨_, _, hhb, rfl⟩; exact hhb⟩
    have hcl : AddSubmonoid.closure H = ⊤ :=
      hhb_eq ▸ AffineAddMonoid.closure_hilbertBasis (coneMonoid P)
    have hdecomp : ∀ u : coneMonoid P,
        ∃ (n : ℕ) (f : Fin n → coneMonoid P), (∀ k, (f k).1 none = 1) ∧ u = ∑ k, f k := by
      intro u
      refine AddSubmonoid.closure_induction
        (motive := fun v _ ↦
          ∃ (n : ℕ) (f : Fin n → coneMonoid P), (∀ k, (f k).1 none = 1) ∧ v = ∑ k, f k)
        (fun s hs ↦ ⟨1, fun _ ↦ s, fun _ ↦ hs, by simp⟩)
        ⟨0, Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
        (fun a b _ _ ⟨n₁, f₁, hf₁, ha⟩ ⟨n₂, f₂, hf₂, hb⟩ ↦
          ⟨n₁ + n₂, Fin.append f₁ f₂,
            fun k ↦ Fin.addCases (fun i ↦ by simpa using hf₁ i) (fun j ↦ by simpa using hf₂ j) k,
            by rw [ha, hb, Fin.sum_univ_add]; simp⟩)
        (hcl ▸ trivial : u ∈ AddSubmonoid.closure H)
    rw [isIDP_iff]
    intro m _ w hw hwm
    obtain ⟨n, f, hf1, huf⟩ := hdecomp ⟨w, hw⟩
    have hsum_val : w = ∑ k : Fin n, (f k).1 := by simpa using congrArg Subtype.val huf
    have hnm : n = m := by
      have hnone := congrFun hsum_val none
      simp only [Finset.sum_apply, hf1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hwm] at hnone
      omega
    subst hnm
    have hfk : ∀ k : Fin n, intConeLift 1 (fun i ↦ (f k).1 (some i)) = (f k).1 := fun k ↦ by
      funext o; cases o with | none => exact (hf1 k).symm | some i => rfl
    exact ⟨fun k i ↦ (f k).1 (some i), fun k ↦ (hfk k).symm ▸ (f k).2,
      hsum_val.trans (Finset.sum_congr rfl fun k _ ↦ (hfk k).symm)⟩

/-- Specialization of the Hilbert-basis height-$1$ characterization of IDP to lattice polytopes in
finite dimension (where `coneMonoid P` is automatically finitely generated by Gordan's lemma). -/
theorem IsLatticePolytope.isIDP_iff_hilbertBasis_eq_height_one {ι : Type*} [Finite ι]
    {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) :
    IsIDP P ↔
      @Set.image (coneMonoid P) (Option ι → ℤ) Subtype.val
        (@AffineAddMonoid.hilbertBasis (coneMonoid P) _
          (subsingleton_addUnits_coneMonoid hP.convex) hP.fg_coneMonoid) =
        {w : Option ι → ℤ | w ∈ coneMonoid P ∧ w none = 1} := by
  let _ : AddMonoid.FG (coneMonoid P) := hP.fg_coneMonoid
  exact LatticePolytope.isIDP_iff_hilbertBasis_eq_height_one hP.convex

end IDP

end LatticePolytope
