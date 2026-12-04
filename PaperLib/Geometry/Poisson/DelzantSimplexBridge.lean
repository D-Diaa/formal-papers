module

public import PaperLib.Geometry.Symplectic.ToricSimplex
public import TauCeti.Geometry.Toric.Delzant.Quotient.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import TauCeti.Geometry.Toric.Delzant.Basic
import TauCeti.Geometry.Toric.Delzant.Level
import TauCeti.Geometry.Toric.Delzant.Simplex

/-!
# Delzant Moment Map, Toric Action-Angle Simplex, and Poisson-Commuting Bridge

This module connects the Delzant symplectic toric construction (`TauCeti.Toric`) with the open
toric action-angle simplex (`Symplectic.openToricActionSimplex`), the planar half-plane spinor
coordinate map (`Symplectic.halfPlaneSpinorMap`), and the canonical Poisson bracket
(`TauCeti.SymplecticForm.poissonBracket`) on standard symplectic space
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, all proved under standard Lean axioms.

## Main declarations

* **Standard Delzant $n$-simplex ($\mathbb{C}P^n$)**:
  `stdSimplexLattice`, `stdSimplexNormals`, `stdSimplexConsts`,
  `isIntegralLattice_stdSimplexLattice`, `mem_facetPolyhedron_stdSimplex_iff`,
  `mem_activeSet_stdSimplex_none_iff`, `mem_activeSet_stdSimplex_some_iff`,
  `isBounded_facetPolyhedron_stdSimplex`, `isSmoothVertex_stdSimplex_of_extremePoints`,
  `standardSimplex_isDelzant_projectiveSpace`, `surjective_linearCombination_stdSimplex`,
  `mem_ker_linearCombination_stdSimplex_iff`, `mem_delzantLevel_stdSimplex_iff`,
  `delzantLevel_stdSimplex_isManifold`, `contMDiff_coe_delzantLevel_stdSimplex`.
* **Action-angle embedding into the Delzant quotient**:
  `stdSimplexActionAngleLift`, `stdSimplexActionAngleMap`,
  `reducedMomentMap_openSimplex_actionAngle`, `injOn_stdSimplexActionAngleMap`,
  `exists_starFold_delzantSimplex_embedding`.
* **Half-plane spinor and Delzant moment norm-squared bridge**:
  `halfPlaneSpinor_delzantMoment_normSq`, `halfPlaneSpinor_reducedMomentMap_mk`,
  `halfPlaneSpinor_openSimplex_mem`, `halfPlaneSpinor_starFold_delzantMoment_bound`.
* **Poisson-commuting action-angle and Delzant moment invariants**:
  `actionCoord`, `angleCoord`, `toricActionObs`, `toricSpinorAngleObs`,
  `hamiltonianVectorField_actionCoord`, `hamiltonianVectorField_angleCoord`,
  `hamiltonianVectorField_toricActionObs`, `poissonBracket_actionCoord_actionCoord`,
  `poissonBracket_angleCoord_angleCoord`, `poissonBracket_actionCoord_angleCoord`,
  `poissonBracket_delzantMomentMap`, `poissonBracket_toricActionObs_toricActionObs`,
  `poissonBracket_toricActionObs_toricSpinorAngleObs`,
  `actionAngle_toricCoord_poissonCommute`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Springer, 2008.
  DOI: `10.1007/978-3-540-45330-7`.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339. DOI: `10.24033/bsmf.2100`.
* V. Guillemin, *Kaehler structures on toric varieties*,
  J. Differential Geom. 40 (1994), 285–309. DOI: `10.4310/jdg/1214455538`.
* I. Vaisman, *Lectures on the Geometry of Poisson Manifolds*, Birkhäuser, 1994.
  DOI: `10.1007/978-3-0348-8495-2`.
-/

public section

open Set Real
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace PaperLib.Geometry.Poisson

/-! ### 1. Standard Delzant `n`-Simplex Presentation and Smooth Level-Set Manifold -/

section StandardSimplex

/-- The standard integral lattice $\mathbb{Z}^n \hookrightarrow \mathbb{R}^n$ given by
coordinatewise integer casting. -/
def stdSimplexLattice (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) :=
  (Int.castAddHom ℝ).compLeft (Fin n)

/-- Definitional characterization of `stdSimplexLattice`. -/
theorem stdSimplexLattice_def (n : ℕ) :
    stdSimplexLattice n = (Int.castAddHom ℝ).compLeft (Fin n) := by rfl

/-- Coordinate evaluation of `stdSimplexLattice`. -/
@[simp, grind =]
theorem stdSimplexLattice_apply (n : ℕ) (v : Fin n → ℤ) (k : Fin n) :
    stdSimplexLattice n v k = (v k : ℝ) := by rfl

/-- The standard coordinate lattice $\mathbb{Z}^n \hookrightarrow \mathbb{R}^n$ is an integral
lattice. -/
theorem isIntegralLattice_stdSimplexLattice (n : ℕ) :
    TauCeti.Toric.IsIntegralLattice (stdSimplexLattice n) :=
  TauCeti.Toric.isIntegralLattice_intCast n

/-- Inward facet normals of the standard $n$-simplex in $\mathbb{R}^n$: `some k` carries the $k$-th
coordinate basis vector $e_k$, and `none` carries the slanted normal $(-1, \dots, -1)$. -/
def stdSimplexNormals (n : ℕ) : Option (Fin n) → (Fin n → ℤ)
  | none => fun _ ↦ -1
  | some k => Pi.single k 1

/-- Definitional characterization of `stdSimplexNormals`. -/
theorem stdSimplexNormals_def (n : ℕ) :
    stdSimplexNormals n = fun o ↦ Option.elim o (fun _ ↦ -1) (fun k ↦ Pi.single k 1) := by
  funext o; cases o <;> rfl

/-- The slanted inward normal of the standard $n$-simplex. -/
@[simp, grind =]
theorem stdSimplexNormals_none (n : ℕ) :
    stdSimplexNormals n none = fun _ ↦ -1 := by rfl

/-- The $k$-th coordinate inward normal of the standard $n$-simplex. -/
@[simp, grind =]
theorem stdSimplexNormals_some (n : ℕ) (k : Fin n) :
    stdSimplexNormals n (some k) = Pi.single k 1 := by rfl

/-- Support constants of the standard $n$-simplex of size $r$: `-r` on the slanted facet `none`
and `0` on every coordinate facet `some k`. -/
def stdSimplexConsts (n : ℕ) (r : ℝ) : Option (Fin n) → ℝ
  | none => -r
  | some _ => 0

/-- Definitional characterization of `stdSimplexConsts`. -/
theorem stdSimplexConsts_def (n : ℕ) (r : ℝ) :
    stdSimplexConsts n r = fun o ↦ Option.elim o (-r) (fun _ ↦ 0) := by
  funext o; cases o <;> rfl

/-- The slanted support constant of the standard $n$-simplex. -/
@[simp, grind =]
theorem stdSimplexConsts_none (n : ℕ) (r : ℝ) :
    stdSimplexConsts n r none = -r := by rfl

/-- The coordinate support constant of the standard $n$-simplex. -/
@[simp, grind =]
theorem stdSimplexConsts_some (n : ℕ) (r : ℝ) (k : Fin n) :
    stdSimplexConsts n r (some k) = 0 := by rfl

private lemma stdSimplexNormals_eq_simplexNormal (n : ℕ) :
    stdSimplexNormals n = TauCeti.Toric.simplexNormal (Fin n) := by
  funext o
  cases o with
  | none =>
    rw [stdSimplexNormals_none, TauCeti.Toric.simplexNormal_none]
    rfl
  | some k =>
    rw [stdSimplexNormals_some, TauCeti.Toric.simplexNormal_some]

private lemma stdSimplexConsts_eq_simplexSupport (n : ℕ) (r : ℝ) :
    stdSimplexConsts n r = TauCeti.Toric.simplexSupport r := by
  funext o
  cases o with
  | none => rw [stdSimplexConsts_none, TauCeti.Toric.simplexSupport_none]
  | some k => rw [stdSimplexConsts_some, TauCeti.Toric.simplexSupport_some]

private lemma stdSimplexLattice_normals_none (n : ℕ) :
    stdSimplexLattice n (stdSimplexNormals n none) = fun _ ↦ -1 := by
  ext k; simp

private lemma stdSimplexLattice_normals_some (n : ℕ) (k : Fin n) :
    stdSimplexLattice n (stdSimplexNormals n (some k)) = Pi.single k 1 := by
  ext m
  simp only [stdSimplexLattice_apply, stdSimplexNormals_some, Pi.single_apply]
  split_ifs <;> simp

/-- Characterization of the facet polyhedron of the standard $n$-simplex of size $r$:
$0 \le y(e_k)$ for all $k$ and $\sum_k y(e_k) \le r$. -/
theorem mem_facetPolyhedron_stdSimplex_iff {n : ℕ} {r : ℝ} {y : StrongDual ℝ (Fin n → ℝ)} :
    y ∈ TauCeti.Toric.facetPolyhedron (stdSimplexLattice n) (stdSimplexNormals n)
        (stdSimplexConsts n r) ↔
      (∀ k : Fin n, 0 ≤ y (Pi.single k 1)) ∧ ∑ k : Fin n, y (Pi.single k 1) ≤ r := by
  rw [stdSimplexLattice_def, stdSimplexNormals_eq_simplexNormal,
    stdSimplexConsts_eq_simplexSupport]
  exact TauCeti.Toric.mem_facetPolyhedron_simplex_iff

/-- Characterization of activity of the slanted facet `none` of the standard $n$-simplex. -/
theorem mem_activeSet_stdSimplex_none_iff {n : ℕ} {r : ℝ} {y : StrongDual ℝ (Fin n → ℝ)} :
    none ∈ TauCeti.activeSet
        (TauCeti.Toric.facetPairing (stdSimplexLattice n) (stdSimplexNormals n))
        (stdSimplexConsts n r) y ↔
      ∑ k : Fin n, y (Pi.single k 1) = r := by
  rw [stdSimplexLattice_def, stdSimplexNormals_eq_simplexNormal,
    stdSimplexConsts_eq_simplexSupport]
  exact TauCeti.Toric.none_mem_activeSet_simplex_iff

/-- Characterization of activity of the $k$-th coordinate facet `some k` of the standard
$n$-simplex. -/
theorem mem_activeSet_stdSimplex_some_iff {n : ℕ} {r : ℝ} {y : StrongDual ℝ (Fin n → ℝ)}
    {k : Fin n} :
    some k ∈ TauCeti.activeSet
        (TauCeti.Toric.facetPairing (stdSimplexLattice n) (stdSimplexNormals n))
        (stdSimplexConsts n r) y ↔
      y (Pi.single k 1) = 0 := by
  rw [stdSimplexLattice_def, stdSimplexNormals_eq_simplexNormal,
    stdSimplexConsts_eq_simplexSupport]
  exact TauCeti.Toric.some_mem_activeSet_simplex_iff

/-- The standard $n$-simplex facet polyhedron is bounded. -/
theorem isBounded_facetPolyhedron_stdSimplex (n : ℕ) (r : ℝ) :
    Bornology.IsBounded
      (TauCeti.Toric.facetPolyhedron (stdSimplexLattice n) (stdSimplexNormals n)
        (stdSimplexConsts n r)) := by
  rw [stdSimplexLattice_def, stdSimplexNormals_eq_simplexNormal,
    stdSimplexConsts_eq_simplexSupport]
  exact TauCeti.Toric.isBounded_facetPolyhedron_simplex r

/-- **The standard $n$-simplex is a Delzant polytope (projective space $\mathbb{C}P^n$).** For
every $n \ge 1$ and $r > 0$, the standard $n$-simplex presentation satisfies
`TauCeti.Toric.IsDelzant`. -/
theorem standardSimplex_isDelzant_projectiveSpace (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 < r) :
    TauCeti.Toric.IsDelzant (stdSimplexLattice n) (stdSimplexNormals n) (stdSimplexConsts n r) := by
  have : Nonempty (Fin n) := ⟨0⟩
  rw [stdSimplexLattice_def, stdSimplexNormals_eq_simplexNormal,
    stdSimplexConsts_eq_simplexSupport]
  exact TauCeti.Toric.isDelzant_simplex hr

/-- Every extreme point of the standard $n$-simplex ($r > 0$) is a smooth vertex. -/
theorem isSmoothVertex_stdSimplex_of_extremePoints {n : ℕ} {r : ℝ} (hr : 0 < r)
    {y : StrongDual ℝ (Fin n → ℝ)}
    (hy : y ∈ (TauCeti.Toric.facetPolyhedron (stdSimplexLattice n) (stdSimplexNormals n)
      (stdSimplexConsts n r)).extremePoints ℝ) :
    TauCeti.Toric.IsSmoothVertex (stdSimplexLattice n) (stdSimplexNormals n)
      (stdSimplexConsts n r) y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA : TauCeti.activeSet
        (TauCeti.Toric.facetPairing (stdSimplexLattice 0) (stdSimplexNormals 0))
        (stdSimplexConsts 0 r) y = ∅ := by
      ext o
      cases o with
      | none =>
        rw [mem_activeSet_stdSimplex_none_iff]
        simp [hr.ne]
      | some k => exact Fin.elim0 k
    rw [TauCeti.Toric.isSmoothVertex_iff_linearIndepOn, hA]
    refine ⟨by simp [LinearIndepOn], ?_⟩
    rw [eq_top_iff]
    intro v _
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv]
    exact Submodule.zero_mem _
  · have : NeZero n := ⟨hn.ne'⟩
    exact (standardSimplex_isDelzant_projectiveSpace n hr).isSmoothVertex y hy

private lemma surjective_linearCombination_int_stdSimplex (n : ℕ) :
    Function.Surjective (Fintype.linearCombination ℤ (stdSimplexNormals n)) := by
  intro v
  refine ⟨fun o ↦ Option.elim o 0 v, ?_⟩
  ext m
  simp [Fintype.linearCombination_apply, Fintype.sum_option, Pi.single_apply]

/-- The real linear combination map
$\beta_{\mathbb{R}} \colon \mathbb{R}^{\mathrm{Option}(\mathrm{Fin}\; n)} \to \mathbb{R}^n$
attached to the standard $n$-simplex normals is surjective. -/
theorem surjective_linearCombination_stdSimplex (n : ℕ) :
    Function.Surjective
      (Fintype.linearCombination ℝ fun j : Option (Fin n) ↦
        stdSimplexLattice n (stdSimplexNormals n j)) :=
  TauCeti.Toric.surjective_linearCombination_real
    (isIntegralLattice_stdSimplexLattice n).span_range_eq_top
    (surjective_linearCombination_int_stdSimplex n)

/-- Kernel characterization of $\beta_{\mathbb{R}}$ for the standard $n$-simplex:
$t \in \ker \beta_{\mathbb{R}}$ iff $t(\mathrm{some}\; k) = t(\mathrm{none})$ for all $k$. -/
theorem mem_ker_linearCombination_stdSimplex_iff {n : ℕ} {t : Option (Fin n) → ℝ} :
    t ∈ LinearMap.ker
        (Fintype.linearCombination ℝ fun j : Option (Fin n) ↦
          stdSimplexLattice n (stdSimplexNormals n j)) ↔
      ∀ k : Fin n, t (some k) = t none := by
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fintype.sum_option,
    stdSimplexLattice_normals_none]
  simp only [stdSimplexLattice_normals_some, funext_iff, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, Pi.zero_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine forall_congr' fun k ↦ ?_
  constructor <;> intro h <;> linarith

/-- **Sphere characterization of the standard-simplex Delzant level set:**
$x \in Z_{\Delta^n(r)}$ iff $\sum_{j \in \mathrm{Option}(\mathrm{Fin}\; n)}
\frac{q_j^2 + p_j^2}{2} = r$. -/
theorem mem_delzantLevel_stdSimplex_iff {n : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))} :
    x ∈ TauCeti.Toric.delzantLevel (stdSimplexLattice n) (stdSimplexNormals n)
        (stdSimplexConsts n r) ↔
      ∑ j : Option (Fin n), (x.1 j ^ 2 + x.2 j ^ 2) / 2 = r := by
  rw [TauCeti.Toric.mem_delzantLevel]
  constructor
  · intro hx
    have h1 : (fun _ : Option (Fin n) ↦ (1 : ℝ)) ∈ LinearMap.ker
        (Fintype.linearCombination ℝ fun j : Option (Fin n) ↦
          stdSimplexLattice n (stdSimplexNormals n j)) :=
      mem_ker_linearCombination_stdSimplex_iff.mpr fun _ ↦ rfl
    have hval := hx _ h1
    rw [TauCeti.Toric.delzantMomentMap_apply] at hval
    simp only [one_mul, Finset.sum_add_distrib, Fintype.sum_option, stdSimplexConsts_none,
      stdSimplexConsts_some, Finset.sum_const_zero, add_zero] at hval
    rw [Fintype.sum_option]
    linarith
  · intro hsum t ht
    have htk : ∀ k : Fin n, t (some k) = t none :=
      mem_ker_linearCombination_stdSimplex_iff.mp ht
    have hall : ∀ j : Option (Fin n), t j = t none := fun j ↦ by
      cases j with
      | none => rfl
      | some k => exact htk k
    rw [TauCeti.Toric.delzantMomentMap_apply]
    simp_rw [hall]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum, Fintype.sum_option]
    simp only [stdSimplexConsts_none, stdSimplexConsts_some, Finset.sum_const_zero, add_zero,
      add_neg_cancel, mul_zero]

/-- The Delzant level set of the standard $n$-simplex ($n \ge 1$, $r > 0$) is a $C^m$ manifold
of dimension $(n + 1) + n = 2n + 1$ for every smoothness class $m$. -/
theorem delzantLevel_stdSimplex_isManifold (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 < r)
    (m : WithTop ℕ∞) :
    let _ := (standardSimplex_isDelzant_projectiveSpace n hr).delzantLevelChartedSpace
      (isIntegralLattice_stdSimplexLattice n)
    IsManifold
      𝓘(ℝ, Fin (Fintype.card (Option (Fin n)) + Module.finrank ℝ (Fin n → ℝ)) → ℝ) m
      (TauCeti.Toric.delzantLevel (stdSimplexLattice n) (stdSimplexNormals n)
        (stdSimplexConsts n r)) :=
  (standardSimplex_isDelzant_projectiveSpace n hr).isManifold_delzantLevel
    (isIntegralLattice_stdSimplexLattice n) m

/-- The inclusion of the standard $n$-simplex Delzant level set into
$\mathbb{C}^{n+1} \cong \mathbb{R}^{n+1} \times \mathbb{R}^{n+1}$ is $C^m$ for every $m$. -/
theorem contMDiff_coe_delzantLevel_stdSimplex (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 < r)
    {m : WithTop ℕ∞} :
    let _ := (standardSimplex_isDelzant_projectiveSpace n hr).delzantLevelChartedSpace
      (isIntegralLattice_stdSimplexLattice n)
    ContMDiff
      𝓘(ℝ, Fin (Fintype.card (Option (Fin n)) + Module.finrank ℝ (Fin n → ℝ)) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))) m
      ((↑) : TauCeti.Toric.delzantLevel (stdSimplexLattice n) (stdSimplexNormals n)
        (stdSimplexConsts n r) →
        EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))) :=
  (standardSimplex_isDelzant_projectiveSpace n hr).contMDiff_coe_delzantLevel
    (isIntegralLattice_stdSimplexLattice n)

end StandardSimplex

/-! ### 2. Reduced Moment-Map Interior and `Symplectic.openToricActionSimplex` Identification -/

section ActionAngleBridge

private lemma eq_of_cos_sin_eq_mem_Ioo {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Ioo 0 (2 * Real.pi))
    (hcos : Real.cos θ₁ = Real.cos θ₂) (hsin : Real.sin θ₁ = Real.sin θ₂) :
    θ₁ = θ₂ := by
  have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : θ₁ = θ₂ + k * (2 * Real.pi) := by
    have h := congr_arg Complex.im hk
    simpa [mul_assoc] using h
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
      nlinarith [Real.pi_pos, h₁.1, h₂.2]
    · have hkge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hkgt
      nlinarith [Real.pi_pos, h₁.2, h₂.1]
  simp [him, hk0]

/-- Explicit polar lift from the open toric action-angle simplex $\Delta_{\mathrm{act}}^n(c)$ to
the sphere level set $Z_{\Delta^n(c / 2\pi)}$ of the standard $n$-simplex. -/
noncomputable def stdSimplexActionAngleLift (n : ℕ) (c : ℝ)
    (x : {x // x ∈ Symplectic.openToricActionSimplex n c}) :
    TauCeti.Toric.delzantLevel (stdSimplexLattice n) (stdSimplexNormals n)
      (stdSimplexConsts n (c / (2 * Real.pi))) :=
  ⟨(WithLp.toLp 2 fun o : Option (Fin n) ↦
      match o with
      | none => √(2 * (c / (2 * Real.pi) - ∑ k : Fin n, x.1.1 k))
      | some k => √(2 * x.1.1 k) * Real.cos (x.1.2 k),
    WithLp.toLp 2 fun o : Option (Fin n) ↦
      match o with
      | none => 0
      | some k => √(2 * x.1.1 k) * Real.sin (x.1.2 k)),
    by
      rw [mem_delzantLevel_stdSimplex_iff, Fintype.sum_option]
      have hx := (Symplectic.mem_openToricActionSimplex_iff).mp x.2
      have hslack : 0 < c / (2 * Real.pi) - ∑ k : Fin n, x.1.1 k := by
        rw [sub_pos, lt_div_iff₀ (mul_pos two_pos Real.pi_pos)]
        linarith [hx.2.2]
      have hnone : (√(2 * (c / (2 * Real.pi) - ∑ k : Fin n, x.1.1 k)) ^ 2 + (0 : ℝ) ^ 2) / 2 =
          c / (2 * Real.pi) - ∑ k : Fin n, x.1.1 k := by
        rw [Real.sq_sqrt (by positivity)]
        ring
      have hsome : ∀ k : Fin n,
          ((√(2 * x.1.1 k) * Real.cos (x.1.2 k)) ^ 2 +
            (√(2 * x.1.1 k) * Real.sin (x.1.2 k)) ^ 2) / 2 = x.1.1 k := fun k ↦ by
        have hk : 0 ≤ 2 * x.1.1 k := by linarith [hx.1 k]
        rw [mul_pow, mul_pow, Real.sq_sqrt hk, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        ring
      simp only [hnone, hsome]
      ring⟩

/-- Definitional characterization of `stdSimplexActionAngleLift`. -/
theorem stdSimplexActionAngleLift_def (n : ℕ) (c : ℝ)
    (x : {x // x ∈ Symplectic.openToricActionSimplex n c}) :
    ((stdSimplexActionAngleLift n c x :
      EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n)))) =
      (WithLp.toLp 2 fun o : Option (Fin n) ↦
        match o with
        | none => √(2 * (c / (2 * Real.pi) - ∑ k : Fin n, x.1.1 k))
        | some k => √(2 * x.1.1 k) * Real.cos (x.1.2 k),
      WithLp.toLp 2 fun o : Option (Fin n) ↦
        match o with
        | none => 0
        | some k => √(2 * x.1.1 k) * Real.sin (x.1.2 k)) := by rfl

/-- The `none` first coordinate of `stdSimplexActionAngleLift`. -/
@[simp]
theorem stdSimplexActionAngleLift_val_fst_none (n : ℕ) (c : ℝ)
    (x : {x // x ∈ Symplectic.openToricActionSimplex n c}) :
    ((stdSimplexActionAngleLift n c x :
      EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))).1) none =
      √(2 * (c / (2 * Real.pi) - ∑ k : Fin n, x.1.1 k)) := by rfl

/-- The `none` second coordinate of `stdSimplexActionAngleLift`. -/
@[simp]
theorem stdSimplexActionAngleLift_val_snd_none (n : ℕ) (c : ℝ)
    (x : {x // x ∈ Symplectic.openToricActionSimplex n c}) :
    ((stdSimplexActionAngleLift n c x :
      EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))).2) none = 0 := by rfl

/-- The `some k` first coordinate of `stdSimplexActionAngleLift`. -/
@[simp]
theorem stdSimplexActionAngleLift_val_fst_some (n : ℕ) (c : ℝ)
    (x : {x // x ∈ Symplectic.openToricActionSimplex n c}) (k : Fin n) :
    ((stdSimplexActionAngleLift n c x :
      EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))).1) (some k) =
      √(2 * x.1.1 k) * Real.cos (x.1.2 k) := by rfl

/-- The `some k` second coordinate of `stdSimplexActionAngleLift`. -/
@[simp]
theorem stdSimplexActionAngleLift_val_snd_some (n : ℕ) (c : ℝ)
    (x : {x // x ∈ Symplectic.openToricActionSimplex n c}) (k : Fin n) :
    ((stdSimplexActionAngleLift n c x :
      EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))).2) (some k) =
      √(2 * x.1.1 k) * Real.sin (x.1.2 k) := by rfl

/-- The action-angle map from the open toric action simplex $\Delta_{\mathrm{act}}^n(c)$ into the
Delzant quotient $M_{\Delta^n(c / 2\pi)}$. -/
noncomputable def stdSimplexActionAngleMap (n : ℕ) (c : ℝ) :
    {x // x ∈ Symplectic.openToricActionSimplex n c} →
      TauCeti.Toric.DelzantQuotient (stdSimplexLattice n) (stdSimplexNormals n)
        (stdSimplexConsts n (c / (2 * Real.pi))) :=
  TauCeti.Toric.DelzantQuotient.mk ∘ stdSimplexActionAngleLift n c

/-- Definitional characterization of `stdSimplexActionAngleMap`. -/
theorem stdSimplexActionAngleMap_def (n : ℕ) (c : ℝ) :
    stdSimplexActionAngleMap n c =
      TauCeti.Toric.DelzantQuotient.mk ∘ stdSimplexActionAngleLift n c := by rfl

/-- Pointwise evaluation of `stdSimplexActionAngleMap`. -/
@[simp]
theorem stdSimplexActionAngleMap_apply (n : ℕ) (c : ℝ)
    (x : {x // x ∈ Symplectic.openToricActionSimplex n c}) :
    stdSimplexActionAngleMap n c x =
      TauCeti.Toric.DelzantQuotient.mk (stdSimplexActionAngleLift n c x) := by rfl

/-- **Reduced moment-map interior and open toric action-angle simplex identification.**
For every $x \in \Delta_{\mathrm{act}}^n(c)$, the reduced moment map of
`stdSimplexActionAngleMap n c ⟨x, hx⟩` evaluates on $e_k$ to the action coordinate $x_{1,k}$, has
empty active facet set (so the residual torus acts freely on it), and conversely any point of the
Delzant quotient with empty active facet set paired with angles $\theta \in (0, 2\pi)^n$ lies in
$\Delta_{\mathrm{act}}^n(c)$. -/
theorem reducedMomentMap_openSimplex_actionAngle (n : ℕ) (c : ℝ) :
    (∀ (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (hx : x ∈ Symplectic.openToricActionSimplex n c),
      (∀ k : Fin n,
        TauCeti.Toric.DelzantQuotient.reducedMomentMap
          (surjective_linearCombination_stdSimplex n)
          (stdSimplexActionAngleMap n c ⟨x, hx⟩) (Pi.single k 1) = x.1 k) ∧
      TauCeti.activeSet
        (TauCeti.Toric.facetPairing (stdSimplexLattice n) (stdSimplexNormals n))
        (stdSimplexConsts n (c / (2 * Real.pi)))
        (TauCeti.Toric.DelzantQuotient.reducedMomentMap
          (surjective_linearCombination_stdSimplex n)
          (stdSimplexActionAngleMap n c ⟨x, hx⟩)) = ∅ ∧
      ∀ θ : (Option (Fin n) → AddCircle (2 * Real.pi)) ⧸
        (TauCeti.Toric.facetTorusHom (stdSimplexLattice n) (stdSimplexNormals n)
          (2 * Real.pi)).ker,
        θ +ᵥ stdSimplexActionAngleMap n c ⟨x, hx⟩ = stdSimplexActionAngleMap n c ⟨x, hx⟩ ↔
          θ = 0) ∧
    (∀ (q : TauCeti.Toric.DelzantQuotient (stdSimplexLattice n) (stdSimplexNormals n)
        (stdSimplexConsts n (c / (2 * Real.pi)))),
      TauCeti.activeSet
        (TauCeti.Toric.facetPairing (stdSimplexLattice n) (stdSimplexNormals n))
        (stdSimplexConsts n (c / (2 * Real.pi)))
        (TauCeti.Toric.DelzantQuotient.reducedMomentMap
          (surjective_linearCombination_stdSimplex n) q) = ∅ →
      ∀ θ : EuclideanSpace ℝ (Fin n), (∀ k : Fin n, θ k ∈ Ioo 0 (2 * Real.pi)) →
        (WithLp.toLp 2 fun k ↦
          TauCeti.Toric.DelzantQuotient.reducedMomentMap
            (surjective_linearCombination_stdSimplex n) q (Pi.single k 1), θ) ∈
          Symplectic.openToricActionSimplex n c) := by
  refine ⟨fun x hx ↦ ?_, fun q hq θ hθ ↦ ?_⟩
  · have hx' := (Symplectic.mem_openToricActionSimplex_iff).mp hx
    have hcoord : ∀ k : Fin n,
        TauCeti.Toric.DelzantQuotient.reducedMomentMap
          (surjective_linearCombination_stdSimplex n)
          (stdSimplexActionAngleMap n c ⟨x, hx⟩) (Pi.single k 1) = x.1 k := fun k ↦ by
      rw [stdSimplexActionAngleMap_apply, ← stdSimplexLattice_normals_some n k,
        TauCeti.Toric.DelzantQuotient.reducedMomentMap_mk_apply,
        stdSimplexActionAngleLift_val_fst_some, stdSimplexActionAngleLift_val_snd_some,
        stdSimplexConsts_some, add_zero]
      have hk : 0 ≤ 2 * x.1 k := by linarith [hx'.1 k]
      rw [mul_pow, mul_pow, Real.sq_sqrt hk, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      ring
    have hempty : TauCeti.activeSet
        (TauCeti.Toric.facetPairing (stdSimplexLattice n) (stdSimplexNormals n))
        (stdSimplexConsts n (c / (2 * Real.pi)))
        (TauCeti.Toric.DelzantQuotient.reducedMomentMap
          (surjective_linearCombination_stdSimplex n)
          (stdSimplexActionAngleMap n c ⟨x, hx⟩)) = ∅ := by
      ext o
      simp only [mem_empty_iff_false, iff_false]
      cases o with
      | none =>
        rw [mem_activeSet_stdSimplex_none_iff]
        simp_rw [hcoord]
        have hlt : ∑ k : Fin n, x.1 k < c / (2 * Real.pi) := by
          rw [lt_div_iff₀ (mul_pos two_pos Real.pi_pos)]
          linarith [hx'.2.2]
        exact hlt.ne
      | some k =>
        rw [mem_activeSet_stdSimplex_some_iff, hcoord k]
        exact (hx'.1 k).ne'
    exact ⟨hcoord, hempty, fun θ ↦
      TauCeti.Toric.DelzantQuotient.vadd_eq_self_iff_of_activeSet_eq_empty
        (surjective_linearCombination_stdSimplex n) hempty⟩
  · have hmem := TauCeti.Toric.DelzantQuotient.reducedMomentMap_mem_facetPolyhedron
      (surjective_linearCombination_stdSimplex n) q
    obtain ⟨hnonneg, hsum_le⟩ := mem_facetPolyhedron_stdSimplex_iff.mp hmem
    rw [Symplectic.mem_openToricActionSimplex_iff]
    refine ⟨fun k ↦ ?_, hθ, ?_⟩
    · have hne : TauCeti.Toric.DelzantQuotient.reducedMomentMap
          (surjective_linearCombination_stdSimplex n) q (Pi.single k 1) ≠ 0 := by
        intro h0
        have hmem_k := (mem_activeSet_stdSimplex_some_iff (r := c / (2 * Real.pi))).mpr h0
        rw [hq] at hmem_k
        exact hmem_k
      exact (hnonneg k).lt_of_ne' hne
    · have hne_sum : ∑ k : Fin n,
          TauCeti.Toric.DelzantQuotient.reducedMomentMap
            (surjective_linearCombination_stdSimplex n) q (Pi.single k 1) ≠
          c / (2 * Real.pi) := by
        intro heq
        have hmem_none := mem_activeSet_stdSimplex_none_iff.mpr heq
        rw [hq] at hmem_none
        exact hmem_none
      have hlt : ∑ k : Fin n,
          TauCeti.Toric.DelzantQuotient.reducedMomentMap
            (surjective_linearCombination_stdSimplex n) q (Pi.single k 1) <
          c / (2 * Real.pi) := hsum_le.lt_of_ne hne_sum
      have hmul := (lt_div_iff₀ (mul_pos two_pos Real.pi_pos)).mp hlt
      simpa only [WithLp.ofLp_toLp, mul_comm] using hmul

/-- Injectivity of `stdSimplexActionAngleMap` from $\Delta_{\mathrm{act}}^n(c)$ into the Delzant
quotient $M_{\Delta^n(c / 2\pi)}$. -/
theorem injOn_stdSimplexActionAngleMap (n : ℕ) (c : ℝ) :
    Function.Injective (stdSimplexActionAngleMap n c) := by
  intro x y hxy
  have hact : ∀ k : Fin n, x.1.1 k = y.1.1 k := fun k ↦ by
    have hx := ((reducedMomentMap_openSimplex_actionAngle n c).1 x.1 x.2).1 k
    have hy := ((reducedMomentMap_openSimplex_actionAngle n c).1 y.1 y.2).1 k
    rw [← hx, ← hy, hxy]
  have hx1_eq : x.1.1 = y.1.1 := by ext k; exact hact k
  rw [stdSimplexActionAngleMap_apply, stdSimplexActionAngleMap_apply,
    TauCeti.Toric.DelzantQuotient.mk_eq_mk_iff] at hxy
  obtain ⟨θ, hθ_ker, hθ_eq⟩ := hxy
  have hθ_mem : θ ∈ (TauCeti.Toric.facetTorusHom (stdSimplexLattice n) (stdSimplexNormals n)
      (2 * Real.pi)).ker := hθ_ker
  have hker_eq := TauCeti.Toric.coe_ker_facetTorusHom (i := stdSimplexLattice n)
    (u := stdSimplexNormals n) (p := 2 * Real.pi) (surjective_linearCombination_int_stdSimplex n)
  have hθ_set : θ ∈ ((TauCeti.Toric.facetTorusHom (stdSimplexLattice n) (stdSimplexNormals n)
      (2 * Real.pi)).ker : Set _) := hθ_mem
  rw [hker_eq] at hθ_set
  obtain ⟨t, ht_ker, rfl⟩ := hθ_set
  have ht_const : ∀ j : Option (Fin n), t j = t none := fun j ↦ by
    cases j with
    | none => rfl
    | some k => exact mem_ker_linearCombination_stdSimplex_iff.mp ht_ker k
  have hcoe_eq : TauCeti.weightRotation (-t) (stdSimplexActionAngleLift n c y).1 =
      (stdSimplexActionAngleLift n c x).1 := by
    have hval := congrArg Subtype.val hθ_eq
    simpa [TauCeti.Toric.coe_vadd_delzantLevel, TauCeti.torusRotation_coe] using hval
  have hy_mem := (Symplectic.mem_openToricActionSimplex_iff).mp y.2
  have hx_mem := (Symplectic.mem_openToricActionSimplex_iff).mp x.2
  have hslack_pos : 0 < c / (2 * Real.pi) - ∑ k : Fin n, y.1.1 k := by
    rw [sub_pos, lt_div_iff₀ (mul_pos two_pos Real.pi_pos)]
    linarith [hy_mem.2.2]
  have hrt_none_pos : 0 < √(2 * (c / (2 * Real.pi) - ∑ k : Fin n, y.1.1 k)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hnone1 := congrArg
    (fun p : EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n)) ↦ p.1 none)
    hcoe_eq
  have hnone2 := congrArg
    (fun p : EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n)) ↦ p.2 none)
    hcoe_eq
  simp only [TauCeti.weightRotation_apply_fst, TauCeti.weightRotation_apply_snd, Pi.neg_apply,
    Real.cos_neg, Real.sin_neg, stdSimplexActionAngleLift_val_fst_none,
    stdSimplexActionAngleLift_val_snd_none, mul_zero, sub_zero, add_zero, hx1_eq] at hnone1 hnone2
  have hcos_t : Real.cos (t none) = 1 := by
    have h1 : Real.cos (t none) * √(2 * (c / (2 * Real.pi) - ∑ k : Fin n, y.1.1 k)) =
        1 * √(2 * (c / (2 * Real.pi) - ∑ k : Fin n, y.1.1 k)) := by linarith
    exact mul_right_cancel₀ hrt_none_pos.ne' h1
  have hsin_t : Real.sin (t none) = 0 := by
    have h2 : (-Real.sin (t none)) * √(2 * (c / (2 * Real.pi) - ∑ k : Fin n, y.1.1 k)) = 0 :=
      hnone2
    have hneg : -Real.sin (t none) = 0 := (mul_eq_zero.mp h2).resolve_right hrt_none_pos.ne'
    linarith
  have hangle : ∀ k : Fin n, x.1.2 k = y.1.2 k := fun k ↦ by
    have hrt_k_pos : 0 < √(2 * y.1.1 k) := Real.sqrt_pos.mpr (mul_pos two_pos (hy_mem.1 k))
    have hk1 := congrArg
      (fun p : EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n)) ↦
        p.1 (some k)) hcoe_eq
    have hk2 := congrArg
      (fun p : EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n)) ↦
        p.2 (some k)) hcoe_eq
    simp only [TauCeti.weightRotation_apply_fst, TauCeti.weightRotation_apply_snd, Pi.neg_apply,
      ht_const (some k), Real.cos_neg, Real.sin_neg, hcos_t, hsin_t, one_mul, neg_zero, zero_mul,
      sub_zero, zero_add, stdSimplexActionAngleLift_val_fst_some,
      stdSimplexActionAngleLift_val_snd_some, hx1_eq] at hk1 hk2
    exact eq_of_cos_sin_eq_mem_Ioo (hx_mem.2.1 k) (hy_mem.2.1 k)
      (mul_left_cancel₀ hrt_k_pos.ne' hk1.symm)
      (mul_left_cancel₀ hrt_k_pos.ne' hk2.symm)
  exact Subtype.ext (Prod.ext hx1_eq (by ext k; exact hangle k))

/-- **Traynor ball embedding into the Delzant simplex quotient and Gromov width bridge.**
For every dimension $n \ge 1$, radius $R > 0$, and slack $\varepsilon > 0$, there exists a smooth
symplectic embedding $f$ of the open symplectic ball $B^{2n}(R)$ into
$\Delta_{\mathrm{act}}^n(\pi R^2 + \varepsilon)$ whose composition with
`stdSimplexActionAngleMap` injects $B^{2n}(R)$ into the Delzant quotient interior with exact
reduced moment values $(f(z))_{1,k}$, empty active facet set, and exact Gromov width
$c_G(\Delta_{\mathrm{act}}^n(\pi R^2 + \varepsilon)) = \pi R^2 + \varepsilon$. -/
theorem exists_starFold_delzantSimplex_embedding (n : ℕ) [NeZero n] {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ f,
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
        (TauCeti.symplecticBall n R)
        (Symplectic.openToricActionSimplex n (Real.pi * R ^ 2 + ε)) f ∧
      (∀ (z₁ z₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        z₁ ∈ TauCeti.symplecticBall n R → z₂ ∈ TauCeti.symplecticBall n R →
        ∀ (hf₁ : f z₁ ∈ Symplectic.openToricActionSimplex n (Real.pi * R ^ 2 + ε))
          (hf₂ : f z₂ ∈ Symplectic.openToricActionSimplex n (Real.pi * R ^ 2 + ε)),
        stdSimplexActionAngleMap n (Real.pi * R ^ 2 + ε) ⟨f z₁, hf₁⟩ =
          stdSimplexActionAngleMap n (Real.pi * R ^ 2 + ε) ⟨f z₂, hf₂⟩ → z₁ = z₂) ∧
      (∀ (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (hfz : f z ∈ Symplectic.openToricActionSimplex n (Real.pi * R ^ 2 + ε)),
        (∀ k : Fin n,
          TauCeti.Toric.DelzantQuotient.reducedMomentMap
            (surjective_linearCombination_stdSimplex n)
            (stdSimplexActionAngleMap n (Real.pi * R ^ 2 + ε) ⟨f z, hfz⟩)
            (Pi.single k 1) = (f z).1 k) ∧
        TauCeti.activeSet
          (TauCeti.Toric.facetPairing (stdSimplexLattice n) (stdSimplexNormals n))
          (stdSimplexConsts n ((Real.pi * R ^ 2 + ε) / (2 * Real.pi)))
          (TauCeti.Toric.DelzantQuotient.reducedMomentMap
            (surjective_linearCombination_stdSimplex n)
            (stdSimplexActionAngleMap n (Real.pi * R ^ 2 + ε) ⟨f z, hfz⟩)) = ∅) ∧
      TauCeti.gromovWidth n (Symplectic.openToricActionSimplex n (Real.pi * R ^ 2 + ε)) =
        ENNReal.ofReal (Real.pi * R ^ 2 + ε) := by
  obtain ⟨f, hf⟩ := Symplectic.traynor_symplecticBall_openToricActionSimplex n hR hε
  have hc_nonneg : 0 ≤ Real.pi * R ^ 2 + ε := by positivity
  refine ⟨f, hf, ?_, ?_, Symplectic.gromovWidth_openToricActionSimplex n hc_nonneg⟩
  · intro z₁ z₂ hz₁ hz₂ hf₁ hf₂ heq
    have hsub := injOn_stdSimplexActionAngleMap n (Real.pi * R ^ 2 + ε) heq
    have hfeq : f z₁ = f z₂ := congrArg Subtype.val hsub
    exact (TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp hf).2.2.1 hz₁ hz₂ hfeq
  · intro z hfz
    have h := (reducedMomentMap_openSimplex_actionAngle n (Real.pi * R ^ 2 + ε)).1 (f z) hfz
    exact ⟨h.1, h.2.1⟩

end ActionAngleBridge

/-! ### 3. Half-Plane Spinor Map and Delzant Moment Norm-Squared Bridge -/

section HalfPlaneSpinorBridge

/-- **Half-plane spinor and Delzant moment norm-squared identity:** for every finite index type
`ι`, support constants `c`, point `x`, and Lie algebra vector `t`, the Delzant moment map equals
$\sum_j t_j (2 (\Xi(q_j, p_j))_1 + c_j)$. -/
theorem halfPlaneSpinor_delzantMoment_normSq {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ι → ℝ) :
    TauCeti.Toric.delzantMomentMap c x t =
      ∑ j, t j * (2 * (Symplectic.halfPlaneSpinorMap (x.1 j, x.2 j)).1 + c j) := by
  rw [TauCeti.Toric.delzantMomentMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Symplectic.halfPlaneSpinorMap_def]
  ring

/-- Expression of the reduced Delzant moment map on facet normals in terms of the first component
of `Symplectic.halfPlaneSpinorMap`. -/
theorem halfPlaneSpinor_reducedMomentMap_mk {ι N V : Type*} [Fintype ι]
    [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {i : N →+ V} {u : ι → N} {c : ι → ℝ}
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (x : TauCeti.Toric.delzantLevel i u c) (j : ι) :
    TauCeti.Toric.DelzantQuotient.reducedMomentMap hβ (TauCeti.Toric.DelzantQuotient.mk x)
        (i (u j)) =
      2 * (Symplectic.halfPlaneSpinorMap
        ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j,
          (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j)).1 + c j := by
  rw [TauCeti.Toric.DelzantQuotient.reducedMomentMap_mk_apply, Symplectic.halfPlaneSpinorMap_def]
  ring

/-- For every point $x$ on the standard $n$-simplex Delzant level set whose first coordinates
$q_j$ are all strictly positive, the coordinatewise half-plane spinor image
$(2(\Xi(q_k, p_k))_1,\; (\Xi(q_k, p_k))_2)_{k \in \mathrm{Fin}\; n}$ lies in
`Symplectic.openToricActionSimplex n (2 * Real.pi * r)`. -/
theorem halfPlaneSpinor_openSimplex_mem {n : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Option (Fin n)) × EuclideanSpace ℝ (Option (Fin n))}
    (hx : x ∈ TauCeti.Toric.delzantLevel (stdSimplexLattice n) (stdSimplexNormals n)
      (stdSimplexConsts n r))
    (hpos : ∀ j : Option (Fin n), 0 < x.1 j) :
    (WithLp.toLp 2 fun k : Fin n ↦
        2 * (Symplectic.halfPlaneSpinorMap (x.1 (some k), x.2 (some k))).1,
      WithLp.toLp 2 fun k : Fin n ↦
        (Symplectic.halfPlaneSpinorMap (x.1 (some k), x.2 (some k))).2) ∈
      Symplectic.openToricActionSimplex n (2 * Real.pi * r) := by
  rw [Symplectic.mem_openToricActionSimplex_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · simp only [Symplectic.halfPlaneSpinorMap_def]
    have hk : 0 < x.1 (some k) ^ 2 + x.2 (some k) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (hpos (some k))) (sq_nonneg _)
    linarith
  · simp only [Symplectic.halfPlaneSpinorMap_def]
    have h1 := Real.neg_pi_div_two_lt_arctan (x.2 (some k) / x.1 (some k))
    have h2 := Real.arctan_lt_pi_div_two (x.2 (some k) / x.1 (some k))
    exact ⟨by linarith, by linarith⟩
  · have hsum := mem_delzantLevel_stdSimplex_iff.mp hx
    rw [Fintype.sum_option] at hsum
    have hnone_pos : 0 < (x.1 none ^ 2 + x.2 none ^ 2) / 2 := by
      have hsq : 0 < x.1 none ^ 2 + x.2 none ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos (hpos none)) (sq_nonneg _)
      linarith
    have hlt_r : ∑ k : Fin n, (x.1 (some k) ^ 2 + x.2 (some k) ^ 2) / 2 < r := by linarith
    have heq_sum :
        (∑ k : Fin n,
          (WithLp.toLp 2 fun m : Fin n ↦
            2 * (Symplectic.halfPlaneSpinorMap (x.1 (some m), x.2 (some m))).1) k) =
        ∑ k : Fin n, (x.1 (some k) ^ 2 + x.2 (some k) ^ 2) / 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Symplectic.halfPlaneSpinorMap_def]
      ring
    rw [heq_sum]
    exact mul_lt_mul_of_pos_left hlt_r (mul_pos two_pos Real.pi_pos)

/-- Combining star-shaped half-plane folding (`Symplectic.exists_starFold_symplecticEmbeddingOn`)
with the 1-dimensional Delzant moment map and `Symplectic.halfPlaneSpinorMap`. -/
theorem halfPlaneSpinor_starFold_delzantMoment_bound {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (c : Fin 1 → ℝ) :
    ∃ Φ : ℝ × ℝ → ℝ × ℝ,
      (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < R ^ 2} {w : ℝ × ℝ | 0 < w.1} Φ ∧
      ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < R ^ 2 →
        let w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
          (WithLp.toLp 2 fun _ ↦ (Φ z).1, WithLp.toLp 2 fun _ ↦ (Φ z).2)
        TauCeti.Toric.delzantMomentMap c w (fun _ ↦ 1) =
          2 * (Symplectic.halfPlaneSpinorMap (Φ z)).1 + c 0 ∧
        TauCeti.Toric.delzantMomentMap c w (fun _ ↦ 1) < z.1 ^ 2 + z.2 ^ 2 + ε / 2 + c 0 := by
  obtain ⟨Φ, hΦ_symp, hΦ_bound⟩ := Symplectic.exists_starFold_symplecticEmbeddingOn hR hε
  refine ⟨Φ, hΦ_symp, fun z hz ↦ ?_⟩
  dsimp only
  have h1 : TauCeti.Toric.delzantMomentMap c
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (Φ z).1, WithLp.toLp 2 fun _ : Fin 1 ↦ (Φ z).2)
      (fun _ ↦ 1) = 2 * (Symplectic.halfPlaneSpinorMap (Φ z)).1 + c 0 := by
    rw [halfPlaneSpinor_delzantMoment_normSq, Fin.sum_univ_one]
    simp
  refine ⟨h1, ?_⟩
  rw [h1, Symplectic.halfPlaneSpinorMap_def]
  have hb := hΦ_bound z hz
  linarith

end HalfPlaneSpinorBridge

/-! ### 4. Poisson-Commuting Action-Angle and Delzant Moment Invariants -/

section PoissonInvariants

/-- The $j$-th radial action observable $I_j(q, p) = \frac{1}{2}(q_j^2 + p_j^2)$ on
$\mathbb{R}^\iota \times \mathbb{R}^\iota$. -/
noncomputable def actionCoord {ι : Type*} (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  (x.1 j ^ 2 + x.2 j ^ 2) / 2

/-- Definitional characterization of `actionCoord`. -/
theorem actionCoord_def {ι : Type*} (j : ι) :
    actionCoord j = fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (x.1 j ^ 2 + x.2 j ^ 2) / 2 := by rfl

/-- Pointwise evaluation of `actionCoord`. -/
@[simp, grind =]
theorem actionCoord_apply {ι : Type*} (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    actionCoord j x = (x.1 j ^ 2 + x.2 j ^ 2) / 2 := by rfl

/-- The $j$-th half-plane polar angle observable $\varphi_j(q, p) = \arctan(p_j / q_j)$ on
$\mathbb{R}^\iota \times \mathbb{R}^\iota$. -/
noncomputable def angleCoord {ι : Type*} (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  Real.arctan (x.2 j / x.1 j)

/-- Definitional characterization of `angleCoord`. -/
theorem angleCoord_def {ι : Type*} (j : ι) :
    angleCoord j = fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.arctan (x.2 j / x.1 j) := by rfl

/-- Pointwise evaluation of `angleCoord`. -/
@[simp, grind =]
theorem angleCoord_apply {ι : Type*} (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    angleCoord j x = Real.arctan (x.2 j / x.1 j) := by rfl

/-- The $j$-th shifted Delzant toric action observable
$J_j(q, p) = \frac{1}{2}(q_j^2 + p_j^2) + c_j$. -/
noncomputable def toricActionObs {ι : Type*} (c : ι → ℝ) (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j

/-- Definitional characterization of `toricActionObs`. -/
theorem toricActionObs_def {ι : Type*} (c : ι → ℝ) (j : ι) :
    toricActionObs c j = fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j := by rfl

/-- Pointwise evaluation of `toricActionObs`. -/
@[simp, grind =]
theorem toricActionObs_apply {ι : Type*} (c : ι → ℝ) (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    toricActionObs c j x = (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j := by rfl

/-- The $j$-th half-plane spinor angle observable
$\theta_j(q, p) = (\Xi(q_j, p_j))_2 = \pi + 2\arctan(p_j / q_j)$. -/
noncomputable def toricSpinorAngleObs {ι : Type*} (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  (Symplectic.halfPlaneSpinorMap (x.1 j, x.2 j)).2

/-- Definitional characterization of `toricSpinorAngleObs`. -/
theorem toricSpinorAngleObs_def {ι : Type*} (j : ι) :
    toricSpinorAngleObs j = fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (Symplectic.halfPlaneSpinorMap (x.1 j, x.2 j)).2 := by rfl

/-- Pointwise evaluation of `toricSpinorAngleObs`. -/
@[simp, grind =]
theorem toricSpinorAngleObs_apply {ι : Type*} (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    toricSpinorAngleObs j x = (Symplectic.halfPlaneSpinorMap (x.1 j, x.2 j)).2 := by rfl

private lemma hasFDerivAt_actionCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    HasFDerivAt (actionCoord j)
      ((innerSL ℝ (EuclideanSpace.single j (x.1 j))).coprod
        (innerSL ℝ (EuclideanSpace.single j (x.2 j)))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.1 j)
      ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.1 j).comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.2 j)
      ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.2 j).comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have hdiv : actionCoord j = fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (y.1 j ^ 2 + y.2 j ^ 2) := by
    funext y; rw [actionCoord_apply]; ring
  rw [hdiv]
  refine (((h1.pow 2).add (h2.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, coe_innerSL_apply,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    PiLp.proj_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma hasFDerivAt_angleCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x.1 j ≠ 0) :
    HasFDerivAt (angleCoord j)
      ((innerSL ℝ (EuclideanSpace.single j (-(x.2 j) / (x.1 j ^ 2 + x.2 j ^ 2)))).coprod
        (innerSL ℝ (EuclideanSpace.single j (x.1 j / (x.1 j ^ 2 + x.2 j ^ 2))))) x := by
  have hpos : 0 < x.1 j ^ 2 + x.2 j ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.1 j)
      ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.1 j).comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.2 j)
      ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.2 j).comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (y.1 j)⁻¹)
      ((-(x.1 j ^ 2)⁻¹) • ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) x :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := Inv.inv) x (hasDerivAt_inv hx) h1)
  have hquot : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.2 j / y.1 j)
      (x.2 j • ((-(x.1 j ^ 2)⁻¹) •
          ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (x.1 j)⁻¹ • ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _))) x := by
    simp_rw [div_eq_mul_inv]
    exact h2.mul hinv
  have hatan := HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) x
    (Real.hasDerivAt_arctan (x.2 j / x.1 j)) hquot
  refine hatan.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, coe_innerSL_apply,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    PiLp.proj_apply, smul_eq_mul]
  field_simp [hx, hpos.ne']

/-- The Hamiltonian vector field of the $j$-th action coordinate $I_j(q, p) = \frac{1}{2}(q_j^2 +
p_j^2)$ is $(p_j e_j, -q_j e_j)$. -/
theorem hamiltonianVectorField_actionCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (actionCoord j) x =
      (EuclideanSpace.single j (x.2 j), -EuclideanSpace.single j (x.1 j)) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_actionCoord j x)

/-- The Hamiltonian vector field of the $j$-th angle coordinate $\varphi_j(q, p) = \arctan(p_j /
q_j)$ at a point with $q_j \ne 0$ is
$\bigl(\frac{q_j}{q_j^2 + p_j^2} e_j,\; \frac{p_j}{q_j^2 + p_j^2} e_j\bigr)$. -/
theorem hamiltonianVectorField_angleCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x.1 j ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (angleCoord j) x =
      (EuclideanSpace.single j (x.1 j / (x.1 j ^ 2 + x.2 j ^ 2)),
        EuclideanSpace.single j (x.2 j / (x.1 j ^ 2 + x.2 j ^ 2))) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_angleCoord j hx)]
  ext k
  · rfl
  · simp only [PiLp.neg_apply, EuclideanSpace.single, PiLp.single_apply, neg_div]
    split_ifs <;> simp

/-- The Hamiltonian vector field of the shifted toric action observable
$J_j(q, p) = \frac{1}{2}(q_j^2 + p_j^2) + c_j$ coincides with that of $I_j$. -/
theorem hamiltonianVectorField_toricActionObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (j : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (toricActionObs c j) x =
      (EuclideanSpace.single j (x.2 j), -EuclideanSpace.single j (x.1 j)) := by
  have heq : toricActionObs c j = fun y ↦ actionCoord j y + c j := rfl
  rw [heq, TauCeti.SymplecticForm.hamiltonianVectorField_add_const,
    hamiltonianVectorField_actionCoord]

/-- All radial action coordinates Poisson-commute: $\{I_j, I_k\} = 0$. -/
theorem poissonBracket_actionCoord_actionCoord {ι : Type*} [Fintype ι] (j k : ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (actionCoord j) (actionCoord k) x = 0 := by
  classical
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_actionCoord j x)
    (hasFDerivAt_actionCoord k x)]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply,
    RCLike.conj_to_real]
  split_ifs with hjk
  · subst hjk; ring
  · ring

/-- All half-plane angle coordinates Poisson-commute on $\{q_j \ne 0, q_k \ne 0\}$:
$\{\varphi_j, \varphi_k\} = 0$. -/
theorem poissonBracket_angleCoord_angleCoord {ι : Type*} [Fintype ι] (j k : ι)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hxj : x.1 j ≠ 0) (hxk : x.1 k ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (angleCoord j) (angleCoord k) x = 0 := by
  classical
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_angleCoord j hxj)
    (hasFDerivAt_angleCoord k hxk)]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply,
    RCLike.conj_to_real]
  split_ifs with hjk
  · subst hjk; ring
  · ring

/-- Canonical action-angle Poisson conjugacy: $\{I_j, \varphi_k\} = \delta_{jk}$ whenever
$q_k \ne 0$. -/
theorem poissonBracket_actionCoord_angleCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j k : ι) {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hxk : x.1 k ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (actionCoord j) (angleCoord k) x = if j = k then 1 else 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_actionCoord j x)
    (hasFDerivAt_angleCoord k hxk)]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply,
    RCLike.conj_to_real]
  split_ifs with hjk
  · subst hjk
    have hpos : 0 < x.1 j ^ 2 + x.2 j ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hxk) (sq_nonneg _)
    field_simp [hpos.ne']
    ring
  · ring

/-- **Complete Poisson involutivity of the Delzant moment map:** all components
$\langle \mu, s \rangle$ and $\langle \mu, t \rangle$ of `TauCeti.Toric.delzantMomentMap`
Poisson-commute everywhere. -/
theorem poissonBracket_delzantMomentMap {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (s t : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (fun y ↦ TauCeti.Toric.delzantMomentMap c y s)
        (fun y ↦ TauCeti.Toric.delzantMomentMap c y t) x = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.Toric.hamiltonianVectorField_delzantMomentMap,
    TauCeti.Toric.hamiltonianVectorField_delzantMomentMap,
    TauCeti.stdSymplecticForm_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    TauCeti.weightGenerator_apply_fst, TauCeti.weightGenerator_apply_snd,
    Pi.neg_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  ring

/-- Shifted toric action observables Poisson-commute: $\{J_j, J_k\} = 0$. -/
theorem poissonBracket_toricActionObs_toricActionObs {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (j k : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (toricActionObs c j) (toricActionObs c k) x = 0 := by
  have hj : toricActionObs c j = fun y ↦ actionCoord j y + c j := rfl
  have hk : toricActionObs c k = fun y ↦ actionCoord k y + c k := rfl
  rw [hj, hk, TauCeti.SymplecticForm.poissonBracket_add_const_left,
    TauCeti.SymplecticForm.poissonBracket_add_const_right,
    poissonBracket_actionCoord_actionCoord]

/-- Poisson bracket of the shifted Delzant action observable $J_j$ with the half-plane spinor angle
$\theta_k = \pi + 2\arctan(p_k / q_k)$: $\{J_j, \theta_k\} = 2 \delta_{jk}$ whenever
$q_k \ne 0$. -/
theorem poissonBracket_toricActionObs_toricSpinorAngleObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (j k : ι) {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hxk : x.1 k ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (toricActionObs c j) (toricSpinorAngleObs k) x = if j = k then 2 else 0 := by
  have hj : toricActionObs c j = fun y ↦ actionCoord j y + c j := rfl
  have hk : toricSpinorAngleObs k = fun y ↦ (2 * angleCoord k y) + Real.pi := by
    funext y
    rw [toricSpinorAngleObs_apply, Symplectic.halfPlaneSpinorMap_def, angleCoord_apply]
    ring
  rw [hj, hk, TauCeti.SymplecticForm.poissonBracket_add_const_left,
    TauCeti.SymplecticForm.poissonBracket_add_const_right,
    TauCeti.SymplecticForm.poissonBracket_const_mul_right,
    poissonBracket_actionCoord_angleCoord j k hxk]
  split_ifs <;> norm_num

/-- **Unified Poisson involutivity, canonical conjugacy, and torus-rotation invariance of toric
action-angle coordinates.** -/
theorem actionAngle_toricCoord_poissonCommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) :
    (∀ (s t : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (fun y ↦ TauCeti.Toric.delzantMomentMap c y s)
        (fun y ↦ TauCeti.Toric.delzantMomentMap c y t) x = 0) ∧
    (∀ (j k : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (toricActionObs c j) (toricActionObs c k) x = 0) ∧
    (∀ (j k : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (actionCoord j) (actionCoord k) x = 0) ∧
    (∀ (j k : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι), x.1 k ≠ 0 →
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).poissonBracket
        (actionCoord j) (angleCoord k) x = if j = k then 1 else 0) ∧
    (∀ (j : ι) (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      toricActionObs c j (TauCeti.weightRotation θ x) = toricActionObs c j x) := by
  refine ⟨poissonBracket_delzantMomentMap c,
    poissonBracket_toricActionObs_toricActionObs c,
    poissonBracket_actionCoord_actionCoord,
    fun j k x hxk ↦ poissonBracket_actionCoord_angleCoord j k hxk,
    fun j θ x ↦ ?_⟩
  simp only [toricActionObs_apply, TauCeti.weightRotation_apply_fst,
    TauCeti.weightRotation_apply_snd]
  linear_combination (x.1 j ^ 2 + x.2 j ^ 2) / 2 * Real.sin_sq_add_cos_sq (θ j)

end PoissonInvariants

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- **Concrete $\mathbb{C}P^2$ ($n = 2$, $r = 1$) Delzant simplex witness:** exhibits the Delzant
property, an explicit interior point in `Symplectic.openToricActionSimplex 2 (2 * Real.pi)`, a
lifted point in the sphere level set `delzantLevel`, and the exact spinor norm-squared moment
value `1 / 4`. -/
private theorem stdSimplex_two_delzant_witness :
    TauCeti.Toric.IsDelzant (stdSimplexLattice 2) (stdSimplexNormals 2) (stdSimplexConsts 2 1) ∧
    ∃ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      x ∈ Symplectic.openToricActionSimplex 2 (2 * Real.pi) ∧
      ∃ z ∈ TauCeti.Toric.delzantLevel (stdSimplexLattice 2) (stdSimplexNormals 2)
          (stdSimplexConsts 2 1),
        TauCeti.Toric.delzantMomentMap (stdSimplexConsts 2 1) z (Pi.single (some 0) 1) =
          2 * (Symplectic.halfPlaneSpinorMap (z.1 (some 0), z.2 (some 0))).1 ∧
        TauCeti.Toric.delzantMomentMap (stdSimplexConsts 2 1) z (Pi.single (some 0) 1) =
          1 / 4 := by
  refine ⟨standardSimplex_isDelzant_projectiveSpace 2 one_pos, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 4 : ℝ), WithLp.toLp 2 fun _ : Fin 2 ↦ Real.pi)
  have hx₀ : x₀ ∈ Symplectic.openToricActionSimplex 2 (2 * Real.pi) := by
    rw [Symplectic.mem_openToricActionSimplex_iff]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [x₀, Fin.sum_univ_two]
    linarith [Real.pi_pos]
  have hr_eq : (2 * Real.pi) / (2 * Real.pi) = 1 :=
    div_self (mul_pos two_pos Real.pi_pos).ne'
  let z₀ := stdSimplexActionAngleLift 2 (2 * Real.pi) ⟨x₀, hx₀⟩
  have hz₀_mem : z₀.1 ∈ TauCeti.Toric.delzantLevel (stdSimplexLattice 2) (stdSimplexNormals 2)
      (stdSimplexConsts 2 1) := by
    rw [mem_delzantLevel_stdSimplex_iff]
    simpa [hr_eq] using mem_delzantLevel_stdSimplex_iff.mp z₀.2
  refine ⟨x₀, hx₀, z₀.1, hz₀_mem, ?_, ?_⟩
  · rw [halfPlaneSpinor_delzantMoment_normSq]
    simp [Pi.single_apply]
  · rw [TauCeti.Toric.delzantMomentMap_apply]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, stdSimplexConsts_some, add_zero, z₀, stdSimplexActionAngleLift_val_fst_some,
      stdSimplexActionAngleLift_val_snd_some, x₀, Real.cos_pi, Real.sin_pi, mul_neg, mul_one,
      mul_zero, neg_sq, zero_pow two_ne_zero]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- **Non-degeneracy witness for the toric action-angle Poisson bracket:** on
$\mathbb{R}^2 \times \mathbb{R}^2$ ($n = 2$), the toric action observables and Delzant moment
components Poisson-commute ($\{J_0, J_1\} = 0$ and $\{\langle\mu, e_0\rangle,
\langle\mu, e_1\rangle\} = 0$), while the canonical action-angle pair is non-trivial
($\{I_0, \varphi_0\} = 1 \ne 0$ and $\{J_0, \theta_0\} = 2$). -/
private theorem actionAngle_poissonBracket_nondegenerate_witness :
    ∃ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (toricActionObs (0 : Fin 2 → ℝ) 0) (toricActionObs (0 : Fin 2 → ℝ) 1) x = 0 ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (fun y ↦ TauCeti.Toric.delzantMomentMap (0 : Fin 2 → ℝ) y (Pi.single 0 1))
        (fun y ↦ TauCeti.Toric.delzantMomentMap (0 : Fin 2 → ℝ) y (Pi.single 1 1)) x = 0 ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (actionCoord (0 : Fin 2)) (angleCoord (0 : Fin 2)) x = 1 ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (actionCoord (0 : Fin 2)) (angleCoord (0 : Fin 2)) x ≠ 0 ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (toricActionObs (0 : Fin 2 → ℝ) 0) (toricSpinorAngleObs (0 : Fin 2)) x = 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ), 0)
  have hx₀ : x₀.1 0 ≠ 0 := by simp [x₀]
  have h1 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (actionCoord (0 : Fin 2)) (angleCoord (0 : Fin 2)) x₀ = 1 := by
    simpa using poissonBracket_actionCoord_angleCoord (0 : Fin 2) 0 hx₀
  refine ⟨x₀, poissonBracket_toricActionObs_toricActionObs 0 0 1 x₀,
    poissonBracket_delzantMomentMap 0 (Pi.single 0 1) (Pi.single 1 1) x₀,
    h1, by rw [h1]; exact one_ne_zero, ?_⟩
  simpa using poissonBracket_toricActionObs_toricSpinorAngleObs (0 : Fin 2 → ℝ) 0 0 hx₀

end Witnesses

end PaperLib.Geometry.Poisson
