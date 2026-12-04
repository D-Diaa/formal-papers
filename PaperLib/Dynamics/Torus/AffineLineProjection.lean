module

public import PaperLib.Dynamics.Torus.Automorphism
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import PaperLib.NumberTheory.Equidistribution.Multivariate

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice Translations, Compact Torus Intersections, and Affine Line Projections on Tori

This module develops integer lattice translations and lattice-orbit equivalence on $\mathbb{R}^d$,
compactness bounds on integer translation vectors meeting two compact subsets of $\mathbb{R}^d$
(yielding finiteness of projected intersections on `UnitAddTorus d`), $\mathrm{GL}_d(\mathbb{Z})$
equivariance of torus projections and projected intersections, and the complete topological
dichotomy for affine lines and half-lines on the two-dimensional torus `UnitAddTorus (Fin 2)`
(injectivity and half-line density for irrational slope vs. non-injectivity, compactness,
closedness, and non-density for rational or vertical lines).

## Main declarations

- `UnitAddTorus.intVec`, `UnitAddTorus.latticeTranslateSet`, `UnitAddTorus.SameLatticeOrbit`:
  integer coordinate cast `(d → ℤ) → (d → ℝ)`, lattice set translation, and lattice-orbit
  equivalence with quotient-projection invariance `torusMk_image_eq_of_sameLatticeOrbit`.
- `UnitAddTorus.finite_intVec_shifts_of_isCompact`,
  `UnitAddTorus.finite_inter_torusMk_image_of_isCompact`: finiteness of integer shifts
  $\{v \in \mathbb{Z}^d \mid (S_1 + v) \cap S_2 \ne \emptyset\}$ and projected torus intersections
  for compact subsets of $\mathbb{R}^d$.
- `UnitAddTorus.torusMk_mulVec_intCast`, `UnitAddTorus.image_matrixAutomorphism_torusMk_image`,
  `UnitAddTorus.image_matrixAutomorphism_inter_torusMk_image`: $\mathrm{GL}_d(\mathbb{Z})$
  equivariance of `torusMk` and torus intersection sets.
- `UnitAddTorus.graphLine`, `UnitAddTorus.graphHalfLineGe`, `UnitAddTorus.verticalLine`:
  affine slope-intercept lines, upper half-lines, and vertical lines in $\mathbb{R}^2$.
- `UnitAddTorus.injOn_torusMk_graphLine_iff`,
  `UnitAddTorus.dense_torusMk_image_graphHalfLineGe`,
  `UnitAddTorus.dense_torusMk_image_graphLine`,
  `UnitAddTorus.isCompact_torusMk_image_graphLine_of_rat`,
  `UnitAddTorus.isClosed_torusMk_image_graphLine_of_rat`,
  `UnitAddTorus.not_dense_torusMk_image_graphLine_of_rat`,
  `UnitAddTorus.isCompact_torusMk_image_verticalLine`: Kronecker rational-vs.-irrational slope
  dichotomy for affine lines on `UnitAddTorus (Fin 2)`.
-/

@[expose] public section

namespace UnitAddTorus

open Filter Set Topology

section LatticeTranslation

variable {d : Type*}

/-- Coordinatewise embedding `(d → ℤ) → (d → ℝ)` sending `v ↦ (i ↦ (v i : ℝ))`. -/
def intVec (v : d → ℤ) : d → ℝ :=
  fun i ↦ (v i : ℝ)

lemma intVec_def (v : d → ℤ) : intVec v = fun i ↦ (v i : ℝ) := rfl

@[simp, grind =]
lemma intVec_apply (v : d → ℤ) (i : d) : intVec v i = (v i : ℝ) := rfl

@[simp]
lemma intVec_zero : intVec (0 : d → ℤ) = 0 := by ext i; simp

lemma intVec_add (u v : d → ℤ) : intVec (u + v) = intVec u + intVec v := by ext i; simp

lemma intVec_neg (v : d → ℤ) : intVec (-v) = -intVec v := by ext i; simp

lemma intVec_sub (u v : d → ℤ) : intVec (u - v) = intVec u - intVec v := by ext i; simp

/-- `UnitAddTorus.intVec` is injective. -/
theorem intVec_injective : Function.Injective (intVec (d := d)) := by
  intro u v huv
  ext i
  exact Int.cast_injective (congrFun huv i)

@[simp]
theorem torusMk_intVec (v : d → ℤ) : torusMk (intVec v) = 0 :=
  torusMk_intCast v

@[simp]
theorem torusMk_add_intVec (x : d → ℝ) (v : d → ℤ) :
    torusMk (x + intVec v) = torusMk x :=
  torusMk_add_intCast x v

/-- Translation $\tau_v(S) = \{x + v \mid x \in S\} \subseteq \mathbb{R}^d$ of a subset
$S \subseteq \mathbb{R}^d$ by an integer vector $v : d \to \mathbb{Z}$. -/
def latticeTranslateSet (v : d → ℤ) (S : Set (d → ℝ)) : Set (d → ℝ) :=
  (· + intVec v) '' S

lemma latticeTranslateSet_def (v : d → ℤ) (S : Set (d → ℝ)) :
    latticeTranslateSet v S = (· + intVec v) '' S := rfl

@[simp, grind =]
theorem mem_latticeTranslateSet_iff {v : d → ℤ} {S : Set (d → ℝ)} {y : d → ℝ} :
    y ∈ latticeTranslateSet v S ↔ y - intVec v ∈ S := by
  simp only [latticeTranslateSet, Set.mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨y - intVec v, hy, sub_add_cancel _ _⟩⟩

@[simp]
theorem latticeTranslateSet_zero (S : Set (d → ℝ)) :
    latticeTranslateSet 0 S = S := by
  ext y; simp

theorem latticeTranslateSet_add (u v : d → ℤ) (S : Set (d → ℝ)) :
    latticeTranslateSet (u + v) S = latticeTranslateSet v (latticeTranslateSet u S) := by
  ext y
  simp only [mem_latticeTranslateSet_iff, intVec_add, sub_add_eq_sub_sub, sub_right_comm]

/-- Translating a set by an integer vector does not change its projection in `UnitAddTorus d`. -/
@[simp]
theorem torusMk_image_latticeTranslateSet (v : d → ℤ) (S : Set (d → ℝ)) :
    torusMk '' latticeTranslateSet v S = torusMk '' S := by
  ext z
  simp only [latticeTranslateSet, Set.mem_image, exists_exists_and_eq_and, torusMk_add_intVec]

/-- Two subsets $S_1, S_2 \subseteq \mathbb{R}^d$ lie in the **same $\mathbb{Z}^d$-orbit** if
$S_2 = \tau_v(S_1)$ for some $v : d \to \mathbb{Z}$. -/
def SameLatticeOrbit (S₁ S₂ : Set (d → ℝ)) : Prop :=
  ∃ v : d → ℤ, latticeTranslateSet v S₁ = S₂

lemma sameLatticeOrbit_def (S₁ S₂ : Set (d → ℝ)) :
    SameLatticeOrbit S₁ S₂ = ∃ v : d → ℤ, latticeTranslateSet v S₁ = S₂ := rfl

@[simp, grind =]
theorem sameLatticeOrbit_iff (S₁ S₂ : Set (d → ℝ)) :
    SameLatticeOrbit S₁ S₂ ↔ ∃ v : d → ℤ, latticeTranslateSet v S₁ = S₂ := Iff.rfl

theorem SameLatticeOrbit.refl (S : Set (d → ℝ)) : SameLatticeOrbit S S :=
  ⟨0, latticeTranslateSet_zero S⟩

theorem SameLatticeOrbit.symm {S₁ S₂ : Set (d → ℝ)} (h : SameLatticeOrbit S₁ S₂) :
    SameLatticeOrbit S₂ S₁ := by
  rcases h with ⟨v, rfl⟩
  exact ⟨-v, by rw [← latticeTranslateSet_add, add_neg_cancel, latticeTranslateSet_zero]⟩

theorem SameLatticeOrbit.trans {S₁ S₂ S₃ : Set (d → ℝ)}
    (h₁₂ : SameLatticeOrbit S₁ S₂) (h₂₃ : SameLatticeOrbit S₂ S₃) :
    SameLatticeOrbit S₁ S₃ := by
  rcases h₁₂ with ⟨u, rfl⟩
  rcases h₂₃ with ⟨v, rfl⟩
  exact ⟨u + v, latticeTranslateSet_add u v S₁⟩

/-- Subsets in the same $\mathbb{Z}^d$-orbit have identical projections on `UnitAddTorus d`. -/
theorem torusMk_image_eq_of_sameLatticeOrbit {S₁ S₂ : Set (d → ℝ)}
    (h : SameLatticeOrbit S₁ S₂) :
    torusMk '' S₁ = torusMk '' S₂ := by
  rcases h with ⟨v, rfl⟩
  exact (torusMk_image_latticeTranslateSet v S₁).symm

/-- Decomposition of the intersection of two torus projections into the union of translated affine
intersections: $\pi(S_1) \cap \pi(S_2) = \bigcup_{v \in \mathbb{Z}^d} \pi(\tau_v(S_1) \cap S_2)$. -/
theorem inter_torusMk_image_eq_iUnion (S₁ S₂ : Set (d → ℝ)) :
    torusMk '' S₁ ∩ torusMk '' S₂ =
      ⋃ v : d → ℤ, torusMk '' (latticeTranslateSet v S₁ ∩ S₂) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_iUnion, mem_latticeTranslateSet_iff]
  constructor
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx_eq⟩⟩
    obtain ⟨m, rfl⟩ := torusMk_eq_iff.mp hx_eq.symm
    refine ⟨m, x₁ + intVec m, ⟨?_, hx₂⟩, torusMk_add_intVec x₁ m⟩
    simpa [intVec] using hx₁
  · rintro ⟨v, y, ⟨hy₁, hy₂⟩, rfl⟩
    refine ⟨⟨y - intVec v, hy₁, ?_⟩, ⟨y, hy₂, rfl⟩⟩
    have hsub : torusMk (y - intVec v) = torusMk (y + intVec (-v)) := by
      rw [sub_eq_add_neg, intVec_neg]
    rw [hsub, torusMk_add_intVec]

end LatticeTranslation

section CompactShifts

variable {d : Type*} [Finite d]

/-- For any two compact subsets $K_1, K_2 \subseteq \mathbb{R}^d$, only finitely many integer shifts
$v \in \mathbb{Z}^d$ satisfy $(K_1 + v) \cap K_2 \ne \emptyset$. -/
theorem finite_intVec_shifts_of_isCompact {K₁ K₂ : Set (d → ℝ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {v : d → ℤ | (latticeTranslateSet v K₁ ∩ K₂).Nonempty}.Finite := by
  have hcoord (i : d) :
      ∃ N : ℕ, ∀ x₁ ∈ K₁, ∀ x₂ ∈ K₂, |x₂ i - x₁ i| ≤ (N : ℝ) := by
    let D : Set ℝ := (fun p : (d → ℝ) × (d → ℝ) ↦ p.2 i - p.1 i) '' (K₁ ×ˢ K₂)
    have hD_comp : IsCompact D :=
      (hK₁.prod hK₂).image (((continuous_apply i).comp continuous_snd).sub
        ((continuous_apply i).comp continuous_fst))
    obtain ⟨R, hR⟩ := hD_comp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨⌊max R 0⌋₊ + 1, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hmem : x₂ i - x₁ i ∈ Metric.closedBall (0 : ℝ) R := hR ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
    have hdist : |x₂ i - x₁ i| ≤ R := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hmem
    have h1 : max R 0 < (⌊max R 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max R 0)
    have h2 : R ≤ max R 0 := le_max_left R 0
    push_cast
    linarith
  choose N hN using hcoord
  let box : Set (d → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (-(N i : ℤ)) (N i : ℤ)
  have hbox_fin : box.Finite := Set.Finite.pi fun i ↦ Set.finite_Icc _ _
  refine hbox_fin.subset fun v ⟨y, hy₁, hy₂⟩ i _ ↦ ?_
  rw [mem_latticeTranslateSet_iff] at hy₁
  have hi : |((v i : ℤ) : ℝ)| ≤ (N i : ℝ) := by
    have hbd := hN i (y - intVec v) hy₁ y hy₂
    have heq : y i - (y - intVec v) i = (v i : ℝ) := by simp [intVec]
    rwa [heq] at hbd
  rw [← Int.cast_natCast (N i), ← Int.cast_abs, Int.cast_le, abs_le] at hi
  exact hi

/-- If $K_1, K_2 \subseteq \mathbb{R}^d$ are compact and every lattice translate $K_1 + v$ meets
$K_2$ in finitely many points, then their projections on `UnitAddTorus d` intersect in finitely many
points. -/
theorem finite_inter_torusMk_image_of_isCompact {K₁ K₂ : Set (d → ℝ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hfin : ∀ v : d → ℤ, (latticeTranslateSet v K₁ ∩ K₂).Finite) :
    (torusMk '' K₁ ∩ torusMk '' K₂).Finite := by
  rw [inter_torusMk_image_eq_iUnion]
  have hsupp : (⋃ v : d → ℤ, torusMk '' (latticeTranslateSet v K₁ ∩ K₂)) =
      ⋃ v ∈ {v : d → ℤ | (latticeTranslateSet v K₁ ∩ K₂).Nonempty},
        torusMk '' (latticeTranslateSet v K₁ ∩ K₂) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, x, hx, hxz⟩ ↦ ⟨v, ⟨x, hx⟩, x, hx, hxz⟩,
      fun ⟨v, _, x, hx, hxz⟩ ↦ ⟨v, x, hx, hxz⟩⟩
  rw [hsupp]
  exact (finite_intVec_shifts_of_isCompact hK₁ hK₂).biUnion fun v _ ↦ (hfin v).image torusMk

end CompactShifts

section GLEquivariance

variable {d : Type*} [Fintype d]

/-- Equivariance of `UnitAddTorus.torusMk` under integer matrix multiplication. -/
theorem torusMk_mulVec_intCast (A : Matrix d d ℤ) (x : d → ℝ) :
    torusMk ((A.map (Int.castRingHom ℝ)).mulVec x) = matrixEndomorphism A (torusMk x) :=
  (matrixEndomorphism_coe A x).symm

/-- Equivariance of projected subsets under `UnitAddTorus.matrixAutomorphism` for
$A \in \mathrm{GL}_d(\mathbb{Z})$. -/
theorem image_matrixAutomorphism_torusMk_image [DecidableEq d]
    (A : Matrix.GeneralLinearGroup d ℤ) (S : Set (d → ℝ)) :
    matrixAutomorphism A '' (torusMk '' S) =
      torusMk '' ((fun x ↦ (A.val.map (Int.castRingHom ℝ)).mulVec x) '' S) := by
  ext z
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [matrixAutomorphism_apply, torusMk_mulVec_intCast]

/-- Applying `UnitAddTorus.matrixAutomorphism A` for $A \in \mathrm{GL}_d(\mathbb{Z})$ commutes with
intersecting torus projections. -/
theorem image_matrixAutomorphism_inter_torusMk_image [DecidableEq d]
    (A : Matrix.GeneralLinearGroup d ℤ) (S₁ S₂ : Set (d → ℝ)) :
    matrixAutomorphism A '' (torusMk '' S₁ ∩ torusMk '' S₂) =
      torusMk '' ((fun x ↦ (A.val.map (Int.castRingHom ℝ)).mulVec x) '' S₁) ∩
        torusMk '' ((fun x ↦ (A.val.map (Int.castRingHom ℝ)).mulVec x) '' S₂) := by
  rw [Set.image_inter (matrixAutomorphism A).injective, image_matrixAutomorphism_torusMk_image,
    image_matrixAutomorphism_torusMk_image]

end GLEquivariance

section AffineLines2D

/-- The affine slope-intercept line $\ell(\theta, \beta) = \{(x, y) \in \mathbb{R}^2 \mid y =
\theta x + \beta\}$. -/
def graphLine (θ β : ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 1 = θ * p 0 + β}

lemma graphLine_def (θ β : ℝ) : graphLine θ β = {p | p 1 = θ * p 0 + β} := rfl

@[simp, grind =]
theorem mem_graphLine_iff {θ β : ℝ} {p : Fin 2 → ℝ} :
    p ∈ graphLine θ β ↔ p 1 = θ * p 0 + β := Iff.rfl

/-- The closed upper half-line $\{(x, y) \in \mathbb{R}^2 \mid y = \theta x + \beta \wedge x \ge
t_0\}$. -/
def graphHalfLineGe (θ β t₀ : ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 1 = θ * p 0 + β ∧ t₀ ≤ p 0}

lemma graphHalfLineGe_def (θ β t₀ : ℝ) :
    graphHalfLineGe θ β t₀ = {p | p 1 = θ * p 0 + β ∧ t₀ ≤ p 0} := rfl

@[simp, grind =]
theorem mem_graphHalfLineGe_iff {θ β t₀ : ℝ} {p : Fin 2 → ℝ} :
    p ∈ graphHalfLineGe θ β t₀ ↔ p 1 = θ * p 0 + β ∧ t₀ ≤ p 0 := Iff.rfl

theorem graphHalfLineGe_subset_graphLine (θ β t₀ : ℝ) :
    graphHalfLineGe θ β t₀ ⊆ graphLine θ β :=
  fun _ h ↦ h.1

/-- The vertical affine line $\{(x, y) \in \mathbb{R}^2 \mid x = \alpha\}$. -/
def verticalLine (α : ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 0 = α}

lemma verticalLine_def (α : ℝ) : verticalLine α = {p | p 0 = α} := rfl

@[simp, grind =]
theorem mem_verticalLine_iff {α : ℝ} {p : Fin 2 → ℝ} :
    p ∈ verticalLine α ↔ p 0 = α := Iff.rfl

/-- **Injectivity dichotomy on `UnitAddTorus (Fin 2)`**: the torus projection `torusMk` restricted
to the affine line `graphLine θ β` is injective if and only if the slope $\theta$ is irrational. -/
theorem injOn_torusMk_graphLine_iff (θ β : ℝ) :
    Set.InjOn torusMk (graphLine θ β) ↔ Irrational θ := by
  constructor
  · rintro hinj ⟨q, rfl⟩
    let p₀ : Fin 2 → ℝ := ![0, β]
    let p₁ : Fin 2 → ℝ := ![(q.den : ℝ), (q.num : ℝ) + β]
    have hp₀ : p₀ ∈ graphLine (q : ℝ) β := by simp [p₀]
    have hp₁ : p₁ ∈ graphLine (q : ℝ) β := by
      simp only [mem_graphLine_iff, p₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      rw [Rat.cast_def, div_mul_cancel₀ _ hden]
    have hmk : torusMk p₀ = torusMk p₁ := by
      rw [torusMk_eq_iff]
      refine ⟨![(q.den : ℤ), q.num], ?_⟩
      ext i
      fin_cases i <;> simp [p₀, p₁, add_comm]
    have heq := hinj hp₀ hp₁ hmk
    have h0 := congrFun heq 0
    simp only [p₀, p₁, Matrix.cons_val_zero] at h0
    exact q.pos.ne' (Nat.cast_eq_zero.mp h0.symm)
  · intro hirr p₁ hp₁ p₂ hp₂ hmk
    obtain ⟨m, rfl⟩ := torusMk_eq_iff.mp hmk
    rw [mem_graphLine_iff] at hp₁ hp₂
    have hrel : p₁ 1 + (m 1 : ℝ) = θ * (p₁ 0 + (m 0 : ℝ)) + β := by
      simpa only [Pi.add_apply] using hp₂
    have hm0 : m 0 = 0 := by
      by_contra hne
      have hmul : θ * (m 0 : ℝ) = (m 1 : ℝ) := by linarith [hp₁, hrel]
      have hm0_r : (m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
      exact hirr ⟨(m 1 : ℚ) / (m 0 : ℚ), by push_cast; exact (eq_div_of_mul_eq hm0_r hmul).symm⟩
    have hm1 : m 1 = 0 := by
      rw [hp₁, hm0, Int.cast_zero, add_zero] at hrel
      have hm1_r : (m 1 : ℝ) = 0 := by linarith
      exact Int.cast_eq_zero.mp hm1_r
    ext i
    fin_cases i <;> simp [hm0, hm1]

/-- **Half-line Kronecker density on `UnitAddTorus (Fin 2)`**: if $\theta \in \mathbb{R}$ is
irrational, then for every intercept $\beta \in \mathbb{R}$ and threshold $t_0 \in \mathbb{R}$, the
projection `torusMk '' graphHalfLineGe θ β t₀` is dense in `UnitAddTorus (Fin 2)`. -/
theorem dense_torusMk_image_graphHalfLineGe {θ : ℝ} (hθ : Irrational θ) (β t₀ : ℝ) :
    Dense (torusMk '' graphHalfLineGe θ β t₀) := by
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (z 0)
  set M : ℕ := ⌈max (t₀ - u) 0⌉₊
  have huM : t₀ ≤ u + (M : ℝ) := by
    have hle : t₀ - u ≤ (M : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    linarith
  let P : Polynomial ℝ := Polynomial.C (θ * (u + (M : ℝ)) + β) + Polynomial.C θ * Polynomial.X
  have hd1 : DenseRange (fun n : ℕ ↦ ((P.eval (n : ℝ) : ℝ) : UnitAddCircle)) := by
    rw [Real.denseRange_polynomial_eval_unitAddCircle_iff]
    refine ⟨1, le_rfl, ?_⟩
    simpa [P] using hθ
  have hz1 : z 1 ∈ closure (Set.range fun n : ℕ ↦ ((P.eval (n : ℝ) : ℝ) : UnitAddCircle)) :=
    hd1.closure_eq ▸ Set.mem_univ (z 1)
  rw [mem_closure_iff_nhds] at hz1 ⊢
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  rcases hU with ⟨I, -, V, hV, hsub⟩
  obtain ⟨y, hyV1, ⟨n, rfl⟩⟩ := hz1 (V 1) (hV 1)
  have hmk_shift :
      torusMk ![u + (M : ℝ) + (n : ℝ), P.eval (n : ℝ)] = torusMk ![u, P.eval (n : ℝ)] := by
    rw [torusMk_eq_iff]
    refine ⟨![-((M + n : ℕ) : ℤ), 0], ?_⟩
    ext j
    fin_cases j
    · dsimp
      push_cast
      ring
    · simp
  refine ⟨torusMk ![u + (M : ℝ) + (n : ℝ), P.eval (n : ℝ)], hsub fun i _ ↦ ?_, ?_⟩
  · rw [hmk_shift]
    fin_cases i
    · simpa [torusMk_apply, hu] using mem_of_mem_nhds (hV 0)
    · simpa [torusMk_apply] using hyV1
  · refine ⟨![u + (M : ℝ) + (n : ℝ), P.eval (n : ℝ)], ⟨?_, ?_⟩, rfl⟩
    · simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    · simp only [Matrix.cons_val_zero]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith

/-- If $\theta \in \mathbb{R}$ is irrational, then `torusMk '' graphLine θ β` is dense in
`UnitAddTorus (Fin 2)`. -/
theorem dense_torusMk_image_graphLine {θ : ℝ} (hθ : Irrational θ) (β : ℝ) :
    Dense (torusMk '' graphLine θ β) :=
  (dense_torusMk_image_graphHalfLineGe hθ β 0).mono
    (Set.image_mono (graphHalfLineGe_subset_graphLine θ β 0))

/-- For any rational slope $q \in \mathbb{Q}$ and intercept $\beta \in \mathbb{R}$, the torus image
`torusMk '' graphLine (q : ℝ) β` is compact. -/
theorem isCompact_torusMk_image_graphLine_of_rat (q : ℚ) (β : ℝ) :
    IsCompact (torusMk '' graphLine (q : ℝ) β) := by
  let γ : ℝ → UnitAddTorus (Fin 2) := fun t ↦ torusMk ![t, (q : ℝ) * t + β]
  have hγ_cont : Continuous γ := by
    refine continuous_torusMk.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop
  suffices heq : torusMk '' graphLine (q : ℝ) β = γ '' Set.Icc 0 (q.den : ℝ) by
    rw [heq]
    exact isCompact_Icc.image hγ_cont
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_graphLine_iff] at hp
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    set k : ℤ := ⌊p 0 / (q.den : ℝ)⌋
    set t : ℝ := p 0 - (k : ℝ) * (q.den : ℝ)
    have ht0 : 0 ≤ t := by
      have hk := Int.floor_le (p 0 / (q.den : ℝ))
      have hmul := mul_le_mul_of_nonneg_right hk hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
      linarith
    have ht1 : t ≤ (q.den : ℝ) := by
      have hk := Int.lt_floor_add_one (p 0 / (q.den : ℝ))
      have hmul := mul_lt_mul_of_pos_right hk hden_pos
      rw [div_mul_cancel₀ _ hden_pos.ne', add_mul, one_mul] at hmul
      linarith
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    dsimp only [γ]
    rw [torusMk_eq_iff]
    refine ⟨![k * (q.den : ℤ), k * q.num], ?_⟩
    have hqmul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hden_pos.ne']
    ext i
    fin_cases i
    · simp [t]
    · change p 1 = ((q : ℝ) * t + β) + ((k * q.num : ℤ) : ℝ)
      rw [hp]
      dsimp only [t]
      push_cast
      calc (q : ℝ) * p 0 + β
          = (q : ℝ) * p 0 + β - (k : ℝ) * ((q : ℝ) * (q.den : ℝ) - (q.num : ℝ)) := by
              rw [hqmul, sub_self, mul_zero, sub_zero]
        _ = (q : ℝ) * (p 0 - (k : ℝ) * (q.den : ℝ)) + β + (k : ℝ) * (q.num : ℝ) := by ring
  · rintro ⟨t, -, rfl⟩
    exact ⟨![t, (q : ℝ) * t + β], rfl, rfl⟩

/-- For any rational slope $q \in \mathbb{Q}$ and intercept $\beta \in \mathbb{R}$, the torus image
`torusMk '' graphLine (q : ℝ) β` is closed in `UnitAddTorus (Fin 2)`. -/
theorem isClosed_torusMk_image_graphLine_of_rat (q : ℚ) (β : ℝ) :
    IsClosed (torusMk '' graphLine (q : ℝ) β) :=
  (isCompact_torusMk_image_graphLine_of_rat q β).isClosed

/-- For any rational slope $q \in \mathbb{Q}$ and intercept $\beta \in \mathbb{R}$, the torus image
`torusMk '' graphLine (q : ℝ) β` is not dense in `UnitAddTorus (Fin 2)`. -/
theorem not_dense_torusMk_image_graphLine_of_rat (q : ℚ) (β : ℝ) :
    ¬ Dense (torusMk '' graphLine (q : ℝ) β) := by
  intro hd
  have huniv : torusMk '' graphLine (q : ℝ) β = Set.univ := by
    rw [← (isClosed_torusMk_image_graphLine_of_rat q β).closure_eq, hd.closure_eq]
  have hmem : torusMk ![0, β + 1 / (2 * (q.den : ℝ))] ∈ torusMk '' graphLine (q : ℝ) β :=
    huniv.symm ▸ Set.mem_univ _
  rcases hmem with ⟨p, hp, hmk⟩
  rw [mem_graphLine_iff] at hp
  obtain ⟨m, hm⟩ := torusMk_eq_iff.mp hmk
  have hm0 : (0 : ℝ) = p 0 + (m 0 : ℝ) := by
    simpa only [Matrix.cons_val_zero, Pi.add_apply] using congrFun hm 0
  have hm1 : β + 1 / (2 * (q.den : ℝ)) = p 1 + (m 1 : ℝ) := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply] using congrFun hm 1
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hp0 : p 0 = -(m 0 : ℝ) := by linarith
  rw [hp, hp0, Rat.cast_def] at hm1
  have h2den_ne : 2 * (q.den : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hden_ne
  have hclear : (1 : ℝ) = 2 * (-(m 0 : ℝ) * (q.num : ℝ) + (m 1 : ℝ) * (q.den : ℝ)) := by
    field_simp [hden_ne, h2den_ne] at hm1
    linarith
  have hint_r : ((1 : ℤ) : ℝ) = ((2 * (-m 0 * q.num + m 1 * (q.den : ℤ)) : ℤ) : ℝ) := by
    push_cast
    linarith [hclear]
  have hint : (1 : ℤ) = 2 * (-m 0 * q.num + m 1 * (q.den : ℤ)) :=
    Int.cast_injective hint_r
  omega

/-- The torus image of any vertical affine line `verticalLine α` is compact in
`UnitAddTorus (Fin 2)`. -/
theorem isCompact_torusMk_image_verticalLine (α : ℝ) :
    IsCompact (torusMk '' verticalLine α) := by
  let γ : ℝ → UnitAddTorus (Fin 2) := fun t ↦ torusMk ![α, t]
  have hγ_cont : Continuous γ := by
    refine continuous_torusMk.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop
  suffices heq : torusMk '' verticalLine α = γ '' Set.Icc 0 1 by
    rw [heq]
    exact isCompact_Icc.image hγ_cont
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_verticalLine_iff] at hp
    refine ⟨Int.fract (p 1), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    dsimp only [γ]
    rw [torusMk_eq_iff]
    refine ⟨![0, ⌊p 1⌋], ?_⟩
    ext i
    fin_cases i
    · simp [hp]
    · change p 1 = Int.fract (p 1) + (⌊p 1⌋ : ℝ)
      rw [Int.fract]
      ring
  · rintro ⟨t, -, rfl⟩
    exact ⟨![α, t], rfl, rfl⟩

end AffineLines2D

end UnitAddTorus
