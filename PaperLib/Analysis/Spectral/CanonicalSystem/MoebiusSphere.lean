module

public import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Complex.UpperHalfPlane.Compactification
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Riemann Sphere Geometry and Projective Möbius Action

This module establishes the Riemann sphere (`OnePoint ℂ`) half-sphere geometry, homogeneous
coordinates, and projective Möbius action used in the spectral theory of two-dimensional
canonical systems:

1. **Riemann sphere subsets**:
   The extended real line `CanonicalSystem.extendedReals`, the open upper half-sphere
   `CanonicalSystem.openUpperHalfSphere`, the closed upper half-sphere
   `CanonicalSystem.closedUpperHalfSphere`, topological closure/interior relations, and sphere
   negation `CanonicalSystem.sphereNeg`.
2. **Homogeneous coordinates and projective Möbius action**:
   The homogeneous projection `CanonicalSystem.projSphere` from $\mathbb{C}^2$ to `OnePoint ℂ`,
   canonical extended-real representatives `CanonicalSystem.extendedRealVec`, the projective
   Möbius action `CanonicalSystem.moebiusAct`, its reflection symmetry
   `CanonicalSystem.sphereNeg_moebiusAct_sphereNeg`, $\mathrm{SL}(2, \mathbb{R})$ invariance,
   and parametric holomorphy `CanonicalSystem.mdifferentiable_moebiusAct`.

## Main declarations

* `CanonicalSystem.extendedReals`, `CanonicalSystem.openUpperHalfSphere`,
  `CanonicalSystem.closedUpperHalfSphere`, `CanonicalSystem.interior_closedUpperHalfSphere`
* `CanonicalSystem.sphereNeg`, `CanonicalSystem.projSphere`, `CanonicalSystem.extendedRealVec`
* `CanonicalSystem.moebiusAct`, `CanonicalSystem.moebiusAct_projSphere`,
  `CanonicalSystem.moebiusAct_mul`, `CanonicalSystem.sphereNeg_moebiusAct_sphereNeg`,
  `CanonicalSystem.moebiusAct_liftRealMatrix_mem_openUpperHalfSphere_iff`,
  `CanonicalSystem.mdifferentiable_moebiusAct`
-/

public section

open Filter Matrix Set Topology
open scoped Manifold OnePoint

namespace CanonicalSystem

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

/-! ### Riemann sphere subsets, homogeneous coordinates, and projective Möbius action -/

/-- The extended real line $\mathbb{R} \cup \{\infty\}$ embedded in `OnePoint ℂ`. -/
def extendedReals : Set (OnePoint ℂ) :=
  insert ∞ (((↑) : ℂ → OnePoint ℂ) '' Set.range Complex.ofReal)

/-- The open upper half-plane embedded in `OnePoint ℂ`. -/
def openUpperHalfSphere : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' UpperHalfPlane.upperHalfPlaneSet

/-- The closed upper half-plane together with $\infty$ embedded in `OnePoint ℂ`. -/
def closedUpperHalfSphere : Set (OnePoint ℂ) :=
  insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 0 ≤ z.im})

theorem extendedReals_def :
    extendedReals = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' Set.range Complex.ofReal) := by rfl

theorem openUpperHalfSphere_def :
    openUpperHalfSphere = ((↑) : ℂ → OnePoint ℂ) '' UpperHalfPlane.upperHalfPlaneSet := by rfl

theorem closedUpperHalfSphere_def :
    closedUpperHalfSphere = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 0 ≤ z.im}) := by rfl

@[simp] theorem infty_mem_extendedReals : (∞ : OnePoint ℂ) ∈ extendedReals := Set.mem_insert _ _

@[simp, grind =] theorem coe_mem_extendedReals_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ extendedReals ↔ z.im = 0 := by
  simp only [extendedReals, Set.mem_insert_iff, OnePoint.coe_ne_infty, false_or, Set.mem_image,
    Set.mem_range, OnePoint.coe_eq_coe, exists_exists_eq_and]
  exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; simp, fun h ↦ ⟨z.re, Complex.ext rfl h.symm⟩⟩

/-- Every real number embeds into `extendedReals`. -/
theorem ofReal_mem_extendedReals (x : ℝ) : ((x : ℂ) : OnePoint ℂ) ∈ extendedReals := by simp

@[simp, grind =] theorem coe_mem_openUpperHalfSphere_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ openUpperHalfSphere ↔ 0 < z.im := by
  simp [openUpperHalfSphere, UpperHalfPlane.upperHalfPlaneSet]

@[simp] theorem infty_not_mem_openUpperHalfSphere : (∞ : OnePoint ℂ) ∉ openUpperHalfSphere := by
  simp [openUpperHalfSphere]

@[simp, grind =] theorem coe_mem_closedUpperHalfSphere_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ closedUpperHalfSphere ↔ 0 ≤ z.im := by simp [closedUpperHalfSphere]

@[simp] theorem infty_mem_closedUpperHalfSphere : (∞ : OnePoint ℂ) ∈ closedUpperHalfSphere :=
  Set.mem_insert _ _

/-- The open upper half-sphere is contained in the closed upper half-sphere. -/
theorem openUpperHalfSphere_subset_closedUpperHalfSphere :
    openUpperHalfSphere ⊆ closedUpperHalfSphere := by
  intro w hw
  induction w using OnePoint.rec with
  | infty => exact (infty_not_mem_openUpperHalfSphere hw).elim
  | coe z =>
    rw [coe_mem_closedUpperHalfSphere_iff]
    exact ((coe_mem_openUpperHalfSphere_iff z).mp hw).le

/-- The extended real line is contained in the closed upper half-sphere. -/
theorem extendedReals_subset_closedUpperHalfSphere :
    extendedReals ⊆ closedUpperHalfSphere := by
  intro w hw
  induction w using OnePoint.rec with
  | infty => exact infty_mem_closedUpperHalfSphere
  | coe z =>
    rw [coe_mem_closedUpperHalfSphere_iff]
    exact ((coe_mem_extendedReals_iff z).mp hw).ge

/-- The closed upper half-sphere decomposes as the union of the open upper half-sphere and the
extended real line. -/
theorem closedUpperHalfSphere_eq_union :
    closedUpperHalfSphere = openUpperHalfSphere ∪ extendedReals := by
  ext w; induction w using OnePoint.rec with
  | infty => simp
  | coe z => simp [le_iff_lt_or_eq, eq_comm]

/-- The open upper half-sphere and the extended real line are disjoint. -/
theorem disjoint_openUpperHalfSphere_extendedReals :
    Disjoint openUpperHalfSphere extendedReals := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  induction w using OnePoint.rec with
  | infty => exact infty_not_mem_openUpperHalfSphere hw1
  | coe z =>
    exact ((coe_mem_openUpperHalfSphere_iff z).mp hw1).ne'
      ((coe_mem_extendedReals_iff z).mp hw2)

/-- The open upper half-sphere is open in `OnePoint ℂ`. -/
theorem isOpen_openUpperHalfSphere : IsOpen openUpperHalfSphere :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- The closure of the open upper half-sphere in `OnePoint ℂ` is `closedUpperHalfSphere`. -/
theorem closure_openUpperHalfSphere : closure openUpperHalfSphere = closedUpperHalfSphere := by
  simpa [openUpperHalfSphere, closedUpperHalfSphere] using
    TauCeti.closure_coe_image_upperHalfPlaneSet

/-- The closed upper half-sphere is closed in `OnePoint ℂ`. -/
theorem isClosed_closedUpperHalfSphere : IsClosed closedUpperHalfSphere := by
  rw [← closure_openUpperHalfSphere]; exact isClosed_closure

/-- The interior of the closed upper half-sphere in `OnePoint ℂ` is `openUpperHalfSphere`. -/
theorem interior_closedUpperHalfSphere :
    interior closedUpperHalfSphere = openUpperHalfSphere := by
  refine subset_antisymm ?_
    (interior_maximal openUpperHalfSphere_subset_closedUpperHalfSphere isOpen_openUpperHalfSphere)
  intro w hw
  induction w using OnePoint.rec with
  | infty =>
    have hcomp : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' interior closedUpperHalfSphere)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem' hw).mp isOpen_interior).1
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hcomp.isBounded
    let z : ℂ := -((max C 0 + 1 : ℝ) : ℂ) * Complex.I
    have hz : (z : OnePoint ℂ) ∈ interior closedUpperHalfSphere := by
      by_contra hnot
      have hball : z ∈ Metric.closedBall (0 : ℂ) C := hC hnot
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hnorm : ‖z‖ = max C 0 + 1 := by
        rw [show z = -(((max C 0 + 1 : ℝ) : ℂ) * Complex.I) by simp [z], norm_neg, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith [le_max_left C 0]
    have him : 0 ≤ z.im := (coe_mem_closedUpperHalfSphere_iff z).mp (interior_subset hz)
    have him2 : z.im = -(max C 0 + 1) := by simp [z]
    linarith [le_max_right C 0]
  | coe z =>
    have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' interior closedUpperHalfSphere) :=
      isOpen_interior.preimage OnePoint.continuous_coe
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hw
    let u : ℂ := z - ((r / 2 : ℝ) : ℂ) * Complex.I
    have hu : u ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, show u - z = -((r / 2 : ℝ) : ℂ) * Complex.I by ring]
      simp [abs_of_pos hr]; linarith
    have him : 0 ≤ u.im := (coe_mem_closedUpperHalfSphere_iff u).mp (interior_subset (hball hu))
    have him2 : u.im = z.im - r / 2 := by simp [u]
    rw [coe_mem_openUpperHalfSphere_iff]; linarith

/-- Negation $w \mapsto -w$ on the Riemann sphere `OnePoint ℂ`, fixing $\infty$. -/
noncomputable def sphereNeg (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim ∞ (fun z : ℂ ↦ ((-z : ℂ) : OnePoint ℂ))

theorem sphereNeg_def (w : OnePoint ℂ) :
    sphereNeg w = w.elim ∞ (fun z : ℂ ↦ ((-z : ℂ) : OnePoint ℂ)) := by rfl

@[simp, grind =] theorem sphereNeg_infty : sphereNeg ∞ = ∞ := by rfl

@[simp, grind =] theorem sphereNeg_coe (z : ℂ) :
    sphereNeg (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := by rfl

@[simp, grind =] theorem sphereNeg_sphereNeg (w : OnePoint ℂ) :
    sphereNeg (sphereNeg w) = w := by induction w using OnePoint.rec <;> simp

/-- Sphere negation is an involution on `OnePoint ℂ`. -/
theorem sphereNeg_involutive : Function.Involutive sphereNeg := sphereNeg_sphereNeg

/-- Sphere negation is a bijection on `OnePoint ℂ`. -/
theorem sphereNeg_bijective : Function.Bijective sphereNeg := sphereNeg_involutive.bijective

@[simp, grind =] theorem sphereNeg_mem_extendedReals_iff {w : OnePoint ℂ} :
    sphereNeg w ∈ extendedReals ↔ w ∈ extendedReals := by induction w using OnePoint.rec <;> simp

/-- Negation maps the complement of `closedUpperHalfSphere` onto `openUpperHalfSphere`. -/
theorem sphereNeg_mem_openUpperHalfSphere_iff {w : OnePoint ℂ} :
    sphereNeg w ∈ openUpperHalfSphere ↔ w ∉ closedUpperHalfSphere := by
  induction w using OnePoint.rec with
  | infty => simp
  | coe z => simp [not_le]

/-- Negation maps the complement of `openUpperHalfSphere` onto `closedUpperHalfSphere`. -/
theorem sphereNeg_mem_closedUpperHalfSphere_iff {w : OnePoint ℂ} :
    sphereNeg w ∈ closedUpperHalfSphere ↔ w ∉ openUpperHalfSphere := by
  induction w using OnePoint.rec with
  | infty => simp
  | coe z => simp [not_lt]

/-- Homogeneous projection $\mathbb{C}^2 \to \widehat{\mathbb{C}} = \mathrm{OnePoint}\ \mathbb{C}$,
sending $(v_0, v_1)$ to $v_0 / v_1$ when $v_1 \neq 0$ and $\infty$ when $v_1 = 0$. -/
noncomputable def projSphere (v : Fin 2 → ℂ) : OnePoint ℂ :=
  if v 1 = 0 then ∞ else ((v 0 / v 1 : ℂ) : OnePoint ℂ)

theorem projSphere_def (v : Fin 2 → ℂ) :
    projSphere v = if v 1 = 0 then ∞ else ((v 0 / v 1 : ℂ) : OnePoint ℂ) := by rfl

/-- When the second coordinate vanishes, homogeneous projection evaluates to $\infty$. -/
theorem projSphere_of_snd_eq_zero {v : Fin 2 → ℂ} (hv : v 1 = 0) : projSphere v = ∞ := by
  simp [projSphere_def, hv]

/-- When the second coordinate is nonzero, homogeneous projection evaluates to $v_0 / v_1$. -/
theorem projSphere_of_snd_ne_zero {v : Fin 2 → ℂ} (hv : v 1 ≠ 0) :
    projSphere v = ((v 0 / v 1 : ℂ) : OnePoint ℂ) := by simp [projSphere_def, hv]

@[simp, grind =] theorem projSphere_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 2 → ℂ) :
    projSphere (c • v) = projSphere v := by
  by_cases hv : v 1 = 0 <;> simp [projSphere_def, hv, hc]; field_simp

/-- Two nonzero vectors in $\mathbb{C}^2$ have the same homogeneous projection if and only if they
are nonzero scalar multiples of one another. -/
theorem projSphere_eq_projSphere_iff {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    projSphere u = projSphere v ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c • v := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hc_eq⟩ ↦ by rw [hc_eq, projSphere_smul hc]⟩
  by_cases hu1 : u 1 = 0
  · have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by fin_cases i <;> assumption)
    have hv1 : v 1 = 0 := by
      by_contra hv1
      rw [projSphere_of_snd_eq_zero hu1, projSphere_of_snd_ne_zero hv1] at h
      exact absurd h (OnePoint.infty_ne_coe _)
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨u 0 / v 0, div_ne_zero hu0 hv0, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hu1, hv1, div_mul_cancel₀ _ hv0]
  · have hv1 : v 1 ≠ 0 := by
      intro hv1; rw [projSphere_of_snd_ne_zero hu1, projSphere_of_snd_eq_zero hv1] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    rw [projSphere_of_snd_ne_zero hu1, projSphere_of_snd_ne_zero hv1, OnePoint.coe_eq_coe] at h
    refine ⟨u 1 / v 1, div_ne_zero hu1 hv1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]
      calc u 0 = (u 0 / u 1) * u 1 := (div_mul_cancel₀ _ hu1).symm
        _ = (v 0 / v 1) * u 1 := by rw [h]
        _ = (u 1 / v 1) * v 0 := by ring
    · simp [div_mul_cancel₀ _ hv1]

/-- Every point on the Riemann sphere `OnePoint ℂ` is represented by a nonzero vector in
$\mathbb{C}^2$. -/
theorem exists_projSphere_eq (w : OnePoint ℂ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ projSphere v = w := by
  induction w using OnePoint.rec with
  | infty => exact ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), by simp [projSphere_def]⟩
  | coe z => exact ⟨![z, 1], fun h ↦ one_ne_zero (congrFun h 1), by simp [projSphere_def]⟩

/-- The homogeneous projection of any real vector lies in `extendedReals`. -/
theorem projSphere_ofReal_mem_extendedReals (v : Fin 2 → ℝ) :
    projSphere (Complex.ofReal ∘ v) ∈ extendedReals := by
  by_cases hv1 : v 1 = 0
  · simp [projSphere_def, hv1]
  · simp only [projSphere_def, Function.comp_apply, Complex.ofReal_eq_zero, hv1, ↓reduceIte,
      coe_mem_extendedReals_iff]
    rw [← Complex.ofReal_div, Complex.ofReal_im]

/-- Canonical nonzero real homogeneous representative vector for a point of `OnePoint ℂ`:
$\infty \mapsto (1, 0)$ and $z \mapsto (\mathrm{Re}\, z, 1)$. -/
noncomputable def extendedRealVec (x : OnePoint ℂ) : Fin 2 → ℝ :=
  x.elim ![1, 0] (fun z : ℂ ↦ ![z.re, 1])

theorem extendedRealVec_def (x : OnePoint ℂ) :
    extendedRealVec x = x.elim ![1, 0] (fun z : ℂ ↦ ![z.re, 1]) := by rfl

@[simp, grind =] theorem extendedRealVec_infty : extendedRealVec ∞ = ![1, 0] := by rfl

@[simp, grind =] theorem extendedRealVec_coe (z : ℂ) :
    extendedRealVec (z : OnePoint ℂ) = ![z.re, 1] := by rfl

/-- The canonical representative vector `extendedRealVec x` is always nonzero. -/
theorem extendedRealVec_ne_zero (x : OnePoint ℂ) : extendedRealVec x ≠ 0 := by
  induction x using OnePoint.rec with
  | infty => exact fun h ↦ one_ne_zero (congrFun h 0)
  | coe z => exact fun h ↦ one_ne_zero (congrFun h 1)

/-- For $x \in \mathbb{R}_\infty$, the homogeneous projection of `extendedRealVec x` equals $x$. -/
theorem projSphere_extendedRealVec {x : OnePoint ℂ} (hx : x ∈ extendedReals) :
    projSphere (Complex.ofReal ∘ extendedRealVec x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [projSphere_def]
  | coe z =>
    have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl ((coe_mem_extendedReals_iff z).mp hx).symm
    simp [projSphere_def, hz]

/-- The projective Möbius action of a $2 \times 2$ complex matrix $B$ on the Riemann sphere
`OnePoint ℂ`. -/
noncomputable def moebiusAct (B : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim (projSphere ![B 0 0, B 1 0])
    (fun z : ℂ ↦ projSphere ![B 0 0 * z + B 0 1, B 1 0 * z + B 1 1])

theorem moebiusAct_def (B : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) :
    moebiusAct B w = w.elim (projSphere ![B 0 0, B 1 0])
      (fun z : ℂ ↦ projSphere ![B 0 0 * z + B 0 1, B 1 0 * z + B 1 1]) := by rfl

@[simp, grind =] theorem moebiusAct_infty (B : Matrix (Fin 2) (Fin 2) ℂ) :
    moebiusAct B ∞ = projSphere ![B 0 0, B 1 0] := by rfl

@[simp, grind =] theorem moebiusAct_coe (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    moebiusAct B (z : OnePoint ℂ) =
      projSphere ![B 0 0 * z + B 0 1, B 1 0 * z + B 1 1] := by rfl

/-- When $\det B \neq 0$, `moebiusAct B` agrees with the Mathlib projective linear group action
on `OnePoint ℂ`. -/
theorem moebiusAct_eq_gl_smul {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) (w : OnePoint ℂ) :
    moebiusAct B w = Matrix.GeneralLinearGroup.mkOfDetNeZero B hB • w := by
  induction w using OnePoint.rec with
  | infty =>
    rw [moebiusAct_infty, OnePoint.smul_infty_eq_ite]
    by_cases h10 : B 1 0 = 0 <;> simp [projSphere_def, h10]
  | coe z =>
    rw [moebiusAct_coe, OnePoint.smul_some_eq_ite]
    by_cases hden : B 1 0 * z + B 1 1 = 0 <;> simp [projSphere_def, hden]

/-- Equivariance of homogeneous projection under matrix multiplication:
$B \cdot \pi(v) = \pi(B v)$ for every $v \neq 0$. -/
theorem moebiusAct_projSphere (B : Matrix (Fin 2) (Fin 2) ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    moebiusAct B (projSphere v) = projSphere (B *ᵥ v) := by
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [projSphere_of_snd_eq_zero hv1, moebiusAct_infty]
    have hmul : B *ᵥ v = v 0 • ![B 0 0, B 1 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] <;> ring
    rw [hmul, projSphere_smul hv0]
  · rw [projSphere_of_snd_ne_zero hv1, moebiusAct_coe]
    have hmul : B *ᵥ v = v 1 • ![B 0 0 * (v 0 / v 1) + B 0 1, B 1 0 * (v 0 / v 1) + B 1 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp
    rw [hmul, projSphere_smul hv1]

@[simp, grind =] theorem moebiusAct_one (w : OnePoint ℂ) : moebiusAct 1 w = w := by
  induction w using OnePoint.rec <;> simp [projSphere_def]

/-- Multiplicativity of the projective Möbius action for invertible matrices. -/
theorem moebiusAct_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (w : OnePoint ℂ) : moebiusAct (A * B) w = moebiusAct A (moebiusAct B w) := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  rw [moebiusAct_eq_gl_smul hAB, moebiusAct_eq_gl_smul hA, moebiusAct_eq_gl_smul hB, ← mul_smul]
  congr 1; ext i j; simp

/-- Left inverse property for the projective Möbius action. -/
theorem moebiusAct_inv_moebiusAct {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0)
    (w : OnePoint ℂ) : moebiusAct B⁻¹ (moebiusAct B w) = w := by
  have hBi : B⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hB
  rw [← moebiusAct_mul hBi hB, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    moebiusAct_one]

/-- Right inverse property for the projective Möbius action. -/
theorem moebiusAct_moebiusAct_inv {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0)
    (w : OnePoint ℂ) : moebiusAct B (moebiusAct B⁻¹ w) = w := by
  have hBi : B⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hB
  rw [← moebiusAct_mul hB hBi, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    moebiusAct_one]

/-- An invertible complex $2 \times 2$ matrix acts bijectively on `OnePoint ℂ`. -/
theorem moebiusAct_bijective {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) :
    Function.Bijective (moebiusAct B) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨moebiusAct B⁻¹, moebiusAct_inv_moebiusAct hB, moebiusAct_moebiusAct_inv hB⟩

/-- Nonzero scalar multiples of a matrix induce the same Möbius map. -/
theorem moebiusAct_smul {c : ℂ} (hc : c ≠ 0) (B : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) :
    moebiusAct (c • B) w = moebiusAct B w := by
  obtain ⟨v, hv, rfl⟩ := exists_projSphere_eq w
  rw [moebiusAct_projSphere (c • B) hv, moebiusAct_projSphere B hv, Matrix.smul_mulVec,
    projSphere_smul hc]

/-- For an invertible matrix $B$, the Möbius map `moebiusAct B` is continuous on `OnePoint ℂ`. -/
theorem continuous_moebiusAct {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) :
    Continuous (moebiusAct B) := by
  rw [show moebiusAct B = fun w ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero B hB • w from
    funext (moebiusAct_eq_gl_smul hB)]
  exact continuous_const_smul _

/-- For an invertible matrix $B$, the Möbius map `moebiusAct B` is an open map on `OnePoint ℂ`. -/
theorem isOpenMap_moebiusAct {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) :
    IsOpenMap (moebiusAct B) := by
  have hBi : B⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hB
  exact Homeomorph.isOpenMap
    { toFun := moebiusAct B, invFun := moebiusAct B⁻¹,
      left_inv := moebiusAct_inv_moebiusAct hB, right_inv := moebiusAct_moebiusAct_inv hB,
      continuous_toFun := continuous_moebiusAct hB,
      continuous_invFun := continuous_moebiusAct hBi }

/-- Sphere negation coincides with the Möbius action of `signMatrix`. -/
theorem sphereNeg_eq_moebiusAct_signMatrix (w : OnePoint ℂ) :
    sphereNeg w = moebiusAct signMatrix w := by
  induction w using OnePoint.rec <;> simp [projSphere_def, div_neg]

/-- Sphere negation is continuous on `OnePoint ℂ`. -/
theorem continuous_sphereNeg : Continuous sphereNeg := by
  rw [show sphereNeg = moebiusAct signMatrix from funext sphereNeg_eq_moebiusAct_signMatrix]
  exact continuous_moebiusAct (B := signMatrix) (by simp)

/-- Sphere negation is complex-differentiable on `OnePoint ℂ`. -/
theorem mdifferentiable_sphereNeg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) sphereNeg := by
  have hsign : signMatrix.det ≠ 0 := by simp
  rw [show sphereNeg = fun w ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero signMatrix hsign • w from
    funext fun w ↦ (sphereNeg_eq_moebiusAct_signMatrix w).trans (moebiusAct_eq_gl_smul hsign w)]
  exact (contMDiff_const_smul (n := 1) _).mdifferentiable one_ne_zero

/-- Conjugating a Möbius action by sphere negation conjugates the matrix by `signMatrix`:
$-(B \cdot (-w)) = (\sigma B \sigma) \cdot w$. -/
theorem sphereNeg_moebiusAct_sphereNeg (B : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) :
    sphereNeg (moebiusAct B (sphereNeg w)) = moebiusAct (signMatrix * B * signMatrix) w := by
  have hmul : signMatrix * B * signMatrix =
      Matrix.of ![![B 0 0, -B 0 1], ![-B 1 0, B 1 1]] := by
    apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul]
  induction w using OnePoint.rec with
  | infty => by_cases h10 : B 1 0 = 0 <;> simp [projSphere_def, h10, div_neg]
  | coe z =>
    have hcond : B 1 0 * (-z) + B 1 1 = -(B 1 0 * z) + B 1 1 := by ring
    have hcond' : -B 1 0 * z + B 1 1 = -(B 1 0 * z) + B 1 1 := by ring
    simp only [sphereNeg_coe, moebiusAct_coe, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, projSphere_def, hcond, hcond']
    split_ifs with hden
    · simp only [hden, ↓reduceIte, sphereNeg_infty]
    · simp only [hden, ↓reduceIte, sphereNeg_coe, OnePoint.coe_eq_coe]; field_simp; ring

/-- An element of $\mathrm{SL}(2, \mathbb{R})$ preserves `openUpperHalfSphere`. -/
theorem moebiusAct_liftRealMatrix_mem_openUpperHalfSphere_iff
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1) (w : OnePoint ℂ) :
    moebiusAct (liftRealMatrix S) w ∈ openUpperHalfSphere ↔ w ∈ openUpperHalfSphere := by
  suffices hfwd : ∀ {T : Matrix (Fin 2) (Fin 2) ℝ}, T.det = 1 →
      ∀ u ∈ openUpperHalfSphere, moebiusAct (liftRealMatrix T) u ∈ openUpperHalfSphere by
    refine ⟨fun h ↦ ?_, hfwd hS w⟩
    have hSi : S⁻¹.det = 1 := by simp [hS]
    have hdet : (liftRealMatrix S).det ≠ 0 := by simp [hS]
    simpa [← liftRealMatrix_inv, moebiusAct_inv_moebiusAct hdet] using hfwd hSi _ h
  intro T hT u hu
  induction u using OnePoint.rec with
  | infty => exact (infty_not_mem_openUpperHalfSphere hu).elim
  | coe z =>
    have hz : 0 < z.im := (coe_mem_openUpperHalfSphere_iff z).mp hu
    let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL ⟨T, hT⟩
    have hgcoe : (g : Matrix (Fin 2) (Fin 2) ℝ) = T := rfl
    have hgpos : 0 < g.det.val := by simp [hgcoe, hT]
    let τ : UpperHalfPlane := ⟨z, hz⟩
    have hden' : (T 1 0 : ℂ) * z + T 1 1 ≠ 0 := by
      simpa [UpperHalfPlane.denom, hgcoe, τ] using UpperHalfPlane.denom_ne_zero g τ
    have him : 0 < (↑(g • τ) : ℂ).im := (g • τ).im_pos
    have hcoe : (↑(g • τ) : ℂ) = ((T 0 0 : ℂ) * z + T 0 1) / ((T 1 0 : ℂ) * z + T 1 1) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hgpos]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, hgcoe, τ]
    rw [hcoe] at him; simp [projSphere_def, hden', him]

/-- An element of $\mathrm{SL}(2, \mathbb{R})$ preserves `extendedReals`. -/
theorem moebiusAct_liftRealMatrix_mem_extendedReals_iff
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1) (w : OnePoint ℂ) :
    moebiusAct (liftRealMatrix S) w ∈ extendedReals ↔ w ∈ extendedReals := by
  suffices hfwd : ∀ {T : Matrix (Fin 2) (Fin 2) ℝ}, T.det = 1 →
      ∀ u ∈ extendedReals, moebiusAct (liftRealMatrix T) u ∈ extendedReals by
    refine ⟨fun h ↦ ?_, hfwd hS w⟩
    have hSi : S⁻¹.det = 1 := by simp [hS]
    have hdet : (liftRealMatrix S).det ≠ 0 := by simp [hS]
    simpa [← liftRealMatrix_inv, moebiusAct_inv_moebiusAct hdet] using hfwd hSi _ h
  intro T _ u hu
  induction u using OnePoint.rec with
  | infty =>
    by_cases h10 : (T 1 0 : ℂ) = 0
    · simp [projSphere_def, h10]
    · simp [projSphere_def, h10, show ((T 0 0 : ℂ) / T 1 0).im = 0 from by
        rw [← Complex.ofReal_div, Complex.ofReal_im]]
  | coe z =>
    have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl ((coe_mem_extendedReals_iff z).mp hu).symm
    by_cases hden : (T 1 0 : ℂ) * z + T 1 1 = 0
    · simp [projSphere_def, hden]
    · simp only [moebiusAct_coe, liftRealMatrix_apply, projSphere_def, Matrix.cons_val_one,
        hden, ↓reduceIte, coe_mem_extendedReals_iff, Matrix.cons_val_zero]
      rw [← hz, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_im]

/-- An element of $\mathrm{SL}(2, \mathbb{R})$ preserves `closedUpperHalfSphere`. -/
theorem moebiusAct_liftRealMatrix_mem_closedUpperHalfSphere_iff
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1) (w : OnePoint ℂ) :
    moebiusAct (liftRealMatrix S) w ∈ closedUpperHalfSphere ↔ w ∈ closedUpperHalfSphere := by
  simp only [closedUpperHalfSphere_eq_union, Set.mem_union,
    moebiusAct_liftRealMatrix_mem_openUpperHalfSphere_iff hS,
    moebiusAct_liftRealMatrix_mem_extendedReals_iff hS]

private theorem mdifferentiableAt_projSphere_pair {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {num den : X → ℂ} {x₀ : X}
    (hnum : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) num x₀) (hden : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) den x₀)
    (hne : num x₀ ≠ 0 ∨ den x₀ ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ projSphere ![num x, den x]) x₀ := by
  have hinv_diff : ∀ {c : ℂ}, c ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ w⁻¹) c :=
    fun hc ↦ (hasDerivAt_inv hc).differentiableAt.mdifferentiableAt
  by_cases hden0 : den x₀ = 0
  · have hnum0 : num x₀ ≠ 0 := hne.elim id (fun h ↦ absurd hden0 h)
    have hev : ∀ᶠ x in 𝓝 x₀, projSphere ![num x, den x] =
        OnePoint.invChart.symm (den x / num x) := by
      filter_upwards [hnum.continuousAt.eventually_ne hnum0] with x hx
      by_cases hd : den x = 0
      · simp [projSphere_def, hd]
      · simp [projSphere_def, hd, div_ne_zero hd hx, inv_div]
    have hdiv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ den x / num x) x₀ := by
      rw [show (fun x ↦ den x / num x) = den * (fun x ↦ (num x)⁻¹) from
        funext fun x ↦ div_eq_mul_inv _ _]
      exact hden.mul ((hinv_diff hnum0).comp x₀ hnum)
    exact (((OnePoint.contMDiff_invChart_symm (den x₀ / num x₀)).mdifferentiableAt
      (by simp)).comp x₀ hdiv).congr_of_eventuallyEq hev
  · have hev : ∀ᶠ x in 𝓝 x₀,
        projSphere ![num x, den x] = ((num x / den x : ℂ) : OnePoint ℂ) := by
      filter_upwards [hden.continuousAt.eventually_ne hden0] with x hx; simp [projSphere_def, hx]
    have hdiv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ num x / den x) x₀ := by
      rw [show (fun x ↦ num x / den x) = num * (fun x ↦ (den x)⁻¹) from
        funext fun x ↦ div_eq_mul_inv _ _]
      exact hnum.mul ((hinv_diff hden0).comp x₀ hden)
    exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr hdiv).congr_of_eventuallyEq hev

/-- Parametric holomorphy of the Möbius action on `OnePoint ℂ`: if $A : X \to M_2(\mathbb{C})$
has holomorphic entries and $\det A(x) \neq 0$ everywhere, and $F : X \to \widehat{\mathbb{C}}$
is holomorphic, then $x \mapsto A(x) \cdot F(x)$ is holomorphic. -/
theorem mdifferentiable_moebiusAct {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {A : X → Matrix (Fin 2) (Fin 2) ℂ} {F : X → OnePoint ℂ}
    (hA : ∀ i j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ A x i j))
    (hdet : ∀ x, (A x).det ≠ 0) (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ moebiusAct (A x) (F x)) := by
  intro x₀
  by_cases hFx₀ : F x₀ = ∞
  · have hFchart := (OnePoint.mdifferentiableAt_iff_of_eq_infty hFx₀).mp (hF x₀)
    let h := OnePoint.invChart ∘ F
    have hh0 : h x₀ = 0 := by simp [h, hFx₀]
    let num : X → ℂ := fun x ↦ A x 0 0 + A x 0 1 * h x
    let den : X → ℂ := fun x ↦ A x 1 0 + A x 1 1 * h x
    have hnum : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) num x₀ := (hA 0 0 x₀).add ((hA 0 1 x₀).mul hFchart.2)
    have hden : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) den x₀ := (hA 1 0 x₀).add ((hA 1 1 x₀).mul hFchart.2)
    have hne : num x₀ ≠ 0 ∨ den x₀ ≠ 0 := by
      by_contra! h0; apply hdet x₀
      have h00 : A x₀ 0 0 = 0 := by simpa [num, hh0] using h0.1
      have h10 : A x₀ 1 0 = 0 := by simpa [den, hh0] using h0.2
      simp [Matrix.det_fin_two, h00, h10]
    have hev : ∀ᶠ x in 𝓝 x₀, moebiusAct (A x) (F x) = projSphere ![num x, den x] := by
      have hmem : F x₀ ∈ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
        hFx₀ ▸ OnePoint.infty_ne_coe 0
      filter_upwards [hFchart.1.preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds hmem)] with x hx
      have hx0 : F x ≠ ((0 : ℂ) : OnePoint ℂ) := hx
      induction hFx : F x using OnePoint.rec with
      | infty => simp [num, den, h, hFx]
      | coe z =>
        have hz : z ≠ 0 := fun h0 ↦ hx0 (by simp [hFx, h0])
        have hvec : ![A x 0 0 * z + A x 0 1, A x 1 0 * z + A x 1 1] = z • ![num x, den x] := by
          ext i; fin_cases i <;> simp [num, den, h, hFx, mul_add] <;> field_simp
        rw [moebiusAct_coe, hvec, projSphere_smul hz]
    exact (mdifferentiableAt_projSphere_pair hnum hden hne).congr_of_eventuallyEq hev
  · have hFchart := (OnePoint.mdifferentiableAt_iff_of_ne_infty hFx₀).mp (hF x₀)
    let g := OnePoint.affineChart ∘ F
    let num : X → ℂ := fun x ↦ A x 0 0 * g x + A x 0 1
    let den : X → ℂ := fun x ↦ A x 1 0 * g x + A x 1 1
    have hnum : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) num x₀ := ((hA 0 0 x₀).mul hFchart.2).add (hA 0 1 x₀)
    have hden : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) den x₀ := ((hA 1 0 x₀).mul hFchart.2).add (hA 1 1 x₀)
    have hne : num x₀ ≠ 0 ∨ den x₀ ≠ 0 := by
      by_contra! h0; apply hdet x₀
      rw [Matrix.det_fin_two, eq_neg_of_add_eq_zero_right h0.1, eq_neg_of_add_eq_zero_right h0.2]
      ring
    have hev : ∀ᶠ x in 𝓝 x₀, moebiusAct (A x) (F x) = projSphere ![num x, den x] := by
      filter_upwards [hFchart.1.preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds hFx₀)] with x hx
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hx
      simp [← hz, g, num, den]
    exact (mdifferentiableAt_projSphere_pair hnum hden hne).congr_of_eventuallyEq hev

end CanonicalSystem
