module

public import PaperLib.Dynamics.Billiard.CollisionCone
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Dynamics.Billiard.Wall

/-!
# Dispersing Billiard Phase Space, Wavefront Curvature, Contact Structure, and SRB Measure

This module develops smooth dispersing scatterer families, the arclength-angle Poincaré collision
cross-section and grazing locus, linear free flight and flight-time horizon predicates, planar
specular reflection, $3 \times 3$ moving-frame free-flight and collision matrices, the scalar
Riccati wavefront curvature cocycle, contact $1$-form invariance and hyperbolicity expansion
constants, and the Poincaré collision derivative Jacobian and Sinai–Ruelle–Bowen (SRB) probability
density normalization, following Sinai, Bunimovich–Sinai–Chernov, Chernov, and Chernov–Markarian:

- **Smooth dispersing scatterer families, Poincaré collision space, and free flight
  (`\label{sec:dispersing-billiard-wavefront}`, `\label{def:dispersing-billiard-table-phase-space}`,
  `\label{lem:dispersing-billiard-table-phase-space}`)**: total boundary perimeter
  `Dynamics.scattererTotalPerimeter`, smooth dispersing scatterer predicate
  `Dynamics.IsSmoothDispersingScattererFamily`, collision cross-section
  `Dynamics.poincareCollisionSpace`, grazing locus `Dynamics.poincareGrazingSet`, non-tangential
  interior decomposition and cosine sign characterizations, linear free flight
  `Dynamics.freeFlightMap`, and flight-time horizon predicates `Dynamics.HasFiniteFlightHorizon`,
  `Dynamics.HasNoCornersFlight`, and `Dynamics.HasUniformFlightTime`.
- **Specular reflection, moving-frame wavefront cocycle, contact form, and expansion constants
  (`\label{def:specular-reflection-wavefront-contact}`,
  `\label{thm:specular-reflection-wavefront-hyperbolicity}`)**: planar specular reflection
  `Dynamics.specularReflVec` across unit normals with involution, $L^2$-isometry, normal reversal,
  and tangential invariance; $3 \times 3$ moving-frame matrices `Dynamics.flightFrameMatrix` and
  `Dynamics.collisionFrameMatrix` with unit determinants; scalar wavefront curvature evolutions
  `Dynamics.wavefrontCurvatureFlight`, `Dynamics.wavefrontCurvatureReflect`, and
  `Dynamics.wavefrontCurvatureStep` with moving-frame slope-ratio bridges and free-flight semigroup
  law; contact $1$-form `Dynamics.contactFormVal`, quadrant-cone preservation on
  `Dynamics.increasingCone` and `Dynamics.decreasingCone`, and uniform expansion constants
  `Dynamics.collisionExpansionConst` and `Dynamics.flowExpansionConst`.
- **Poincaré collision derivative and invariant SRB density
  (`\label{def:poincare-derivative-and-srb-measure}`,
  `\label{thm:poincare-jacobian-and-srb-invariance}`)**: arclength-angle collision derivative matrix
  `Dynamics.poincareCollisionMatrix` bridged to `Dynamics.billiardDiffSignedMatrix`, SRB
  normalization constants `Dynamics.srbInvNormConst` and `Dynamics.srbNormConst`, cosine-weighted
  SRB density `Dynamics.srbDensity`, exact Jacobian determinant and SRB density invariance
  identities, angular fiber integral $L^{-1}$, and unit probability normalization across all
  scatterers.

## Main declarations

- `Dynamics.scattererTotalPerimeter`, `Dynamics.IsSmoothDispersingScattererFamily`: total boundary
  perimeter $|\partial\mathcal{Q}| = \sum_{i=1}^d \ell_i$ and smooth dispersing scatterer family
  predicate with curvature and derivative bounds on $[0, \ell_i]$.
- `Dynamics.poincareCollisionSpace`, `Dynamics.poincareGrazingSet`,
  `Dynamics.poincareCollisionSpace_diff_poincareGrazingSet`,
  `Dynamics.cos_nonneg_of_mem_poincareCollisionSpace`,
  `Dynamics.cos_pos_of_mem_poincareCollisionSpace_diff_grazing`,
  `Dynamics.cos_eq_zero_iff_of_mem_Icc_neg_pi_div_two`: Poincaré collision cross-section $M$,
  grazing locus $\mathcal{S}_0$, non-tangential interior $M \setminus \mathcal{S}_0$, and outgoing
  normal cosine sign characterizations.
- `Dynamics.freeFlightMap`, `Dynamics.HasFiniteFlightHorizon`, `Dynamics.HasNoCornersFlight`,
  `Dynamics.HasUniformFlightTime`: linear free-flight semigroup on
  $(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$ and flight-time bounds.
- `Dynamics.specularReflVec`, `Dynamics.flightFrameMatrix`, `Dynamics.collisionFrameMatrix`,
  `Dynamics.wavefrontCurvatureFlight`, `Dynamics.wavefrontCurvatureReflect`,
  `Dynamics.wavefrontCurvatureStep`, `Dynamics.contactFormVal`,
  `Dynamics.collisionExpansionConst`, `Dynamics.flowExpansionConst`: specular reflection, moving
  frame matrices, Riccati wavefront curvature cocycle, contact pairing, and hyperbolicity rates.
- `Dynamics.poincareCollisionMatrix`, `Dynamics.srbInvNormConst`, `Dynamics.srbNormConst`,
  `Dynamics.srbDensity`, `Dynamics.det_poincareCollisionMatrix`,
  `Dynamics.srbDensity_mul_det_poincareCollisionMatrix`, `Dynamics.intervalIntegral_srbDensity`,
  `Dynamics.sum_intervalIntegral_srbDensity`: Poincaré collision derivative matrix, SRB density,
  Jacobian determinant invariance, and total probability normalization.
-/

@[expose] public section

namespace Dynamics

/-! ### Smooth dispersing scatterer families, Poincaré collision space, and free flight -/

section ScattererPerimeterAndFamily

/-- Total boundary perimeter $|\partial\mathcal{Q}| = \sum_{i=0}^{d-1} \ell_i$ of a family of $d$
scatterers with boundary arclength perimeters $\ell : \mathrm{Fin}\,d \to \mathbb{R}$. -/
def scattererTotalPerimeter (d : ℕ) (ℓ : Fin d → ℝ) : ℝ := ∑ i : Fin d, ℓ i

/-- Definitional expansion of `Dynamics.scattererTotalPerimeter`. -/
@[simp, grind =]
lemma scattererTotalPerimeter_apply (d : ℕ) (ℓ : Fin d → ℝ) :
    scattererTotalPerimeter d ℓ = ∑ i : Fin d, ℓ i := rfl

/-- The total boundary perimeter of zero scatterers is $0$. -/
lemma scattererTotalPerimeter_zero (ℓ : Fin 0 → ℝ) : scattererTotalPerimeter 0 ℓ = 0 := by simp

/-- For $d \ge 1$ scatterers with strictly positive boundary arclengths $\ell_i > 0$, the total
perimeter `Dynamics.scattererTotalPerimeter` is strictly positive. -/
theorem scattererTotalPerimeter_pos_of_pos {d : ℕ} {ℓ : Fin d → ℝ} (hd : 1 ≤ d)
    (hℓ : ∀ i : Fin d, 0 < ℓ i) : 0 < scattererTotalPerimeter d ℓ := by
  rw [scattererTotalPerimeter_apply]
  exact Finset.sum_pos (fun i _ ↦ hℓ i) ⟨⟨0, Nat.zero_lt_of_lt hd⟩, Finset.mem_univ _⟩

/-- Predicate asserting that $d \ge 1$ scatterer boundary components of arclengths
$\ell : \mathrm{Fin}\,d \to \mathbb{R}$ carry scalar curvatures
$K : \mathrm{Fin}\,d \to \mathbb{R} \to \mathbb{R}$ with derivatives
$K' : \mathrm{Fin}\,d \to \mathbb{R} \to \mathbb{R}$ on $[0, \ell_i]$ satisfying $\ell_i > 0$,
$0 < K_{\min} \le K_i(r) \le K_{\max}$, and $|K_i'(r)| \le E_{\max}$ ($E_{\max} \ge 0$). -/
def IsSmoothDispersingScattererFamily (d : ℕ) (ℓ : Fin d → ℝ) (K K' : Fin d → ℝ → ℝ)
    (Kmin Kmax Emax : ℝ) : Prop :=
  1 ≤ d ∧ 0 < Kmin ∧ 0 ≤ Emax ∧
    ∀ i : Fin d, 0 < ℓ i ∧ ∀ r ∈ Set.Icc 0 (ℓ i),
      HasDerivWithinAt (K i) (K' i r) (Set.Icc 0 (ℓ i)) r ∧
        Kmin ≤ K i r ∧ K i r ≤ Kmax ∧ |K' i r| ≤ Emax

/-- Characterization of `Dynamics.IsSmoothDispersingScattererFamily` by scatterer count, positive
curvature bounds, and derivative bounds on each component $[0, \ell_i]$. -/
@[simp, grind =]
lemma isSmoothDispersingScattererFamily_iff {d : ℕ} {ℓ : Fin d → ℝ} {K K' : Fin d → ℝ → ℝ}
    {Kmin Kmax Emax : ℝ} :
    IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax ↔
      1 ≤ d ∧ 0 < Kmin ∧ 0 ≤ Emax ∧ ∀ i : Fin d, 0 < ℓ i ∧ ∀ r ∈ Set.Icc 0 (ℓ i),
        HasDerivWithinAt (K i) (K' i r) (Set.Icc 0 (ℓ i)) r ∧
          Kmin ≤ K i r ∧ K i r ≤ Kmax ∧ |K' i r| ≤ Emax := Iff.rfl

end ScattererPerimeterAndFamily

section ScattererFamilyProjections

variable {d : ℕ} {ℓ : Fin d → ℝ} {K K' : Fin d → ℝ → ℝ} {Kmin Kmax Emax : ℝ}

/-- Every smooth dispersing scatterer family has at least one scatterer ($1 \le d$). -/
lemma IsSmoothDispersingScattererFamily.one_le_d
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) : 1 ≤ d := h.1

/-- Every smooth dispersing scatterer family has strictly positive curvature lower bound
$K_{\min} > 0$. -/
lemma IsSmoothDispersingScattererFamily.kmin_pos
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) : 0 < Kmin := h.2.1

/-- Every smooth dispersing scatterer family has nonnegative curvature-derivative bound
$E_{\max} \ge 0$. -/
lemma IsSmoothDispersingScattererFamily.emax_nonneg
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) : 0 ≤ Emax := h.2.2.1

/-- Each scatterer component $i$ in a smooth dispersing scatterer family has strictly positive
boundary perimeter $\ell_i > 0$. -/
lemma IsSmoothDispersingScattererFamily.length_pos
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) (i : Fin d) : 0 < ℓ i :=
  (h.2.2.2 i).1

/-- Curvature differentiability within $[0, \ell_i]$ on each scatterer component $i$ of a smooth
dispersing scatterer family. -/
lemma IsSmoothDispersingScattererFamily.hasDerivWithinAt_curvature
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) (i : Fin d) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (ℓ i)) : HasDerivWithinAt (K i) (K' i r) (Set.Icc 0 (ℓ i)) r :=
  ((h.2.2.2 i).2 r hr).1

/-- Lower curvature bound $K_{\min} \le K_i(r)$ on $[0, \ell_i]$ for a smooth dispersing scatterer
family. -/
lemma IsSmoothDispersingScattererFamily.kmin_le_curvature
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) (i : Fin d) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (ℓ i)) : Kmin ≤ K i r := ((h.2.2.2 i).2 r hr).2.1

/-- Upper curvature bound $K_i(r) \le K_{\max}$ on $[0, \ell_i]$ for a smooth dispersing scatterer
family. -/
lemma IsSmoothDispersingScattererFamily.curvature_le_kmax
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) (i : Fin d) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (ℓ i)) : K i r ≤ Kmax := ((h.2.2.2 i).2 r hr).2.2.1

/-- Curvature-derivative bound $|K_i'(r)| \le E_{\max}$ on $[0, \ell_i]$ for a smooth dispersing
scatterer family. -/
lemma IsSmoothDispersingScattererFamily.abs_curvatureDeriv_le_emax
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) (i : Fin d) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (ℓ i)) : |K' i r| ≤ Emax := ((h.2.2.2 i).2 r hr).2.2.2

/-- Every smooth dispersing scatterer family satisfies $K_{\min} \le K_{\max}$. -/
theorem IsSmoothDispersingScattererFamily.kmin_le_kmax
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) : Kmin ≤ Kmax := by
  let i₀ : Fin d := ⟨0, Nat.zero_lt_of_lt h.one_le_d⟩
  have hr : (0 : ℝ) ∈ Set.Icc 0 (ℓ i₀) := Set.left_mem_Icc.mpr (h.length_pos i₀).le
  exact (h.kmin_le_curvature i₀ hr).trans (h.curvature_le_kmax i₀ hr)

/-- Every smooth dispersing scatterer family has strictly positive total boundary perimeter
$|\partial\mathcal{Q}| = \sum_{i=0}^{d-1} \ell_i > 0$. -/
theorem IsSmoothDispersingScattererFamily.scattererTotalPerimeter_pos
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) :
    0 < scattererTotalPerimeter d ℓ :=
  scattererTotalPerimeter_pos_of_pos h.one_le_d h.length_pos

/-- Every smooth dispersing scatterer family has strictly positive scalar curvature
$K_i(r) > 0$ at every arclength parameter $r \in [0, \ell_i]$. -/
theorem IsSmoothDispersingScattererFamily.curvature_pos
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) (i : Fin d) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (ℓ i)) : 0 < K i r :=
  h.kmin_pos.trans_le (h.kmin_le_curvature i hr)

end ScattererFamilyProjections

section ScattererWitnessesAndCollisionSpace

/-- Concrete positive witness: $d \ge 1$ unit-circle scatterers of perimeter $2\pi$ and constant
scalar curvature $K_i(r) = 1$ ($K_i'(r) = 0$) form a smooth dispersing scatterer family. -/
theorem isSmoothDispersingScattererFamily_unitCircle {d : ℕ} (hd : 1 ≤ d) :
    IsSmoothDispersingScattererFamily d (fun _ ↦ 2 * Real.pi) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
      1 1 0 := by
  refine ⟨hd, zero_lt_one, le_rfl, fun _ ↦ ⟨by positivity, fun r _ ↦ ?_⟩⟩
  exact ⟨hasDerivWithinAt_const r (Set.Icc 0 (2 * Real.pi)) 1, le_rfl, le_rfl, by simp⟩

/-- Non-vacuity witness for `Dynamics.IsSmoothDispersingScattererFamily` on two scatterers. -/
theorem exists_isSmoothDispersingScattererFamily :
    ∃ (ℓ : Fin 2 → ℝ) (K K' : Fin 2 → ℝ → ℝ),
      IsSmoothDispersingScattererFamily 2 ℓ K K' 1 1 0 :=
  ⟨fun _ ↦ 2 * Real.pi, fun _ _ ↦ 1, fun _ _ ↦ 0,
    isSmoothDispersingScattererFamily_unitCircle (by decide)⟩

/-- Flat boundaries ($K_i \equiv 0$) fail `Dynamics.IsSmoothDispersingScattererFamily` for every
choice of curvature bounds. -/
theorem not_isSmoothDispersingScattererFamily_zero_curvature (d : ℕ) (ℓ : Fin d → ℝ)
    (K' : Fin d → ℝ → ℝ) (Kmin Kmax Emax : ℝ) :
    ¬ IsSmoothDispersingScattererFamily d ℓ (fun _ _ ↦ 0) K' Kmin Kmax Emax := by
  intro h
  let i₀ : Fin d := ⟨0, Nat.zero_lt_of_lt h.one_le_d⟩
  have hr : (0 : ℝ) ∈ Set.Icc 0 (ℓ i₀) := Set.left_mem_Icc.mpr (h.length_pos i₀).le
  linarith [h.curvature_pos i₀ hr]

/-- Non-tautology witness for `Dynamics.IsSmoothDispersingScattererFamily` on two scatterers. -/
theorem exists_not_isSmoothDispersingScattererFamily :
    ∃ (ℓ : Fin 2 → ℝ) (K K' : Fin 2 → ℝ → ℝ),
      ¬ IsSmoothDispersingScattererFamily 2 ℓ K K' 1 1 0 :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 0,
    not_isSmoothDispersingScattererFamily_zero_curvature 2 _ _ 1 1 0⟩

/-- Arclength-angle Poincaré collision cross-section
$M = \{(i, r, \varphi) \mid r \in [0, \ell_i) \text{ and } \varphi \in [-\pi/2, \pi/2]\}$. -/
def poincareCollisionSpace (d : ℕ) (ℓ : Fin d → ℝ) : Set (Fin d × ℝ × ℝ) :=
  {x | x.2.1 ∈ Set.Ico 0 (ℓ x.1) ∧ x.2.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)}

/-- Definitional expansion of `Dynamics.poincareCollisionSpace`. -/
lemma poincareCollisionSpace_def (d : ℕ) (ℓ : Fin d → ℝ) :
    poincareCollisionSpace d ℓ =
      {x | x.2.1 ∈ Set.Ico 0 (ℓ x.1) ∧ x.2.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)} := rfl

/-- Membership characterization for `Dynamics.poincareCollisionSpace`. -/
@[simp, grind =]
lemma mem_poincareCollisionSpace_iff {d : ℕ} {ℓ : Fin d → ℝ}
    {x : Fin d × ℝ × ℝ} : x ∈ poincareCollisionSpace d ℓ ↔
      x.2.1 ∈ Set.Ico 0 (ℓ x.1) ∧ x.2.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := Iff.rfl

/-- Grazing collision locus
$\mathcal{S}_0 = \{(i, r, \varphi) \in M \mid \varphi = -\pi/2 \text{ or } \varphi = \pi/2\}$. -/
def poincareGrazingSet (d : ℕ) (ℓ : Fin d → ℝ) : Set (Fin d × ℝ × ℝ) :=
  {x ∈ poincareCollisionSpace d ℓ | x.2.2 = -(Real.pi / 2) ∨ x.2.2 = Real.pi / 2}

/-- Definitional expansion of `Dynamics.poincareGrazingSet`. -/
lemma poincareGrazingSet_def (d : ℕ) (ℓ : Fin d → ℝ) :
    poincareGrazingSet d ℓ =
      {x ∈ poincareCollisionSpace d ℓ | x.2.2 = -(Real.pi / 2) ∨ x.2.2 = Real.pi / 2} := rfl

/-- Membership characterization for `Dynamics.poincareGrazingSet`. -/
@[simp, grind =]
lemma mem_poincareGrazingSet_iff {d : ℕ} {ℓ : Fin d → ℝ} {x : Fin d × ℝ × ℝ} :
    x ∈ poincareGrazingSet d ℓ ↔
      x ∈ poincareCollisionSpace d ℓ ∧ (x.2.2 = -(Real.pi / 2) ∨ x.2.2 = Real.pi / 2) := Iff.rfl

/-- The grazing locus $\mathcal{S}_0$ is a subset of `Dynamics.poincareCollisionSpace`. -/
lemma poincareGrazingSet_subset_poincareCollisionSpace (d : ℕ) (ℓ : Fin d → ℝ) :
    poincareGrazingSet d ℓ ⊆ poincareCollisionSpace d ℓ := fun _ hx ↦ hx.1

/-- The non-tangential collision interior $M \setminus \mathcal{S}_0$ consists precisely of states
$(i, r, \varphi)$ with $r \in [0, \ell_i)$ and $\varphi \in (-\pi/2, \pi/2)$. -/
theorem poincareCollisionSpace_diff_poincareGrazingSet (d : ℕ) (ℓ : Fin d → ℝ) :
    poincareCollisionSpace d ℓ \ poincareGrazingSet d ℓ =
      {x | x.2.1 ∈ Set.Ico 0 (ℓ x.1) ∧ x.2.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
  ext x
  simp only [Set.mem_sdiff, mem_poincareGrazingSet_iff, mem_poincareCollisionSpace_iff,
    Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq, not_and, not_or]
  refine ⟨fun ⟨⟨hr, hlo, hhi⟩, hng⟩ ↦ ?_,
    fun ⟨hr, hlo, hhi⟩ ↦ ⟨⟨hr, hlo.le, hhi.le⟩, fun _ ↦ ⟨hlo.ne', hhi.ne⟩⟩⟩
  have ⟨hne1, hne2⟩ := hng ⟨hr, hlo, hhi⟩
  exact ⟨hr, lt_of_le_of_ne hlo (Ne.symm hne1), lt_of_le_of_ne hhi hne2⟩

/-- On the Poincaré collision cross-section $M$, the outgoing normal velocity component
$\cos\varphi$ is nonnegative. -/
theorem cos_nonneg_of_mem_poincareCollisionSpace {d : ℕ} {ℓ : Fin d → ℝ} {x : Fin d × ℝ × ℝ}
    (hx : x ∈ poincareCollisionSpace d ℓ) : 0 ≤ Real.cos x.2.2 :=
  Real.cos_nonneg_of_mem_Icc hx.2

/-- Off the grazing locus $\mathcal{S}_0$, the outgoing normal velocity component $\cos\varphi$ is
strictly positive. -/
theorem cos_pos_of_mem_poincareCollisionSpace_diff_grazing {d : ℕ} {ℓ : Fin d → ℝ}
    {x : Fin d × ℝ × ℝ} (hx : x ∈ poincareCollisionSpace d ℓ \ poincareGrazingSet d ℓ) :
    0 < Real.cos x.2.2 := by
  rw [poincareCollisionSpace_diff_poincareGrazingSet] at hx
  exact Real.cos_pos_of_mem_Ioo hx.2

/-- For $\varphi \in [-\pi/2, \pi/2]$, $\cos\varphi = 0$ if and only if
$\varphi = -\pi/2$ or $\varphi = \pi/2$. -/
theorem cos_eq_zero_iff_of_mem_Icc_neg_pi_div_two {φ : ℝ}
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos φ = 0 ↔ φ = -(Real.pi / 2) ∨ φ = Real.pi / 2 := by
  refine ⟨fun hcos ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases eq_or_lt_of_le hφ.1 with hlo | hlo
  · exact Or.inl hlo.symm
  · rcases lt_or_eq_of_le hφ.2 with hhi | hhi
    · exact absurd hcos (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
    · exact Or.inr hhi

/-- For any collision state $x \in M$, $\cos x_{2,2} = 0$ if and only if $x$ lies in the grazing
locus $\mathcal{S}_0$. -/
theorem cos_snd_eq_zero_iff_mem_poincareGrazingSet {d : ℕ} {ℓ : Fin d → ℝ} {x : Fin d × ℝ × ℝ}
    (hx : x ∈ poincareCollisionSpace d ℓ) : Real.cos x.2.2 = 0 ↔ x ∈ poincareGrazingSet d ℓ := by
  rw [mem_poincareGrazingSet_iff, and_iff_right hx]
  exact cos_eq_zero_iff_of_mem_Icc_neg_pi_div_two hx.2

/-- Non-vacuity witness for the non-tangential interior $M \setminus \mathcal{S}_0$. -/
theorem exists_mem_poincareCollisionSpace_diff_grazing :
    ∃ x : Fin 2 × ℝ × ℝ,
      x ∈ poincareCollisionSpace 2 (fun _ ↦ 1) \ poincareGrazingSet 2 (fun _ ↦ 1) := by
  refine ⟨(0, 0, 0), ?_⟩
  rw [poincareCollisionSpace_diff_poincareGrazingSet]
  exact ⟨⟨le_rfl, zero_lt_one⟩, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Non-vacuity witness for `Dynamics.poincareGrazingSet`. -/
theorem exists_mem_poincareGrazingSet :
    ∃ x : Fin 2 × ℝ × ℝ, x ∈ poincareGrazingSet 2 (fun _ ↦ 1) :=
  ⟨(0, 0, Real.pi / 2), ⟨⟨⟨le_rfl, zero_lt_one⟩, by linarith [Real.pi_pos], le_rfl⟩, Or.inr rfl⟩⟩

/-- Non-tautology witness for `Dynamics.poincareCollisionSpace`. -/
theorem exists_notMem_poincareCollisionSpace :
    ∃ x : Fin 2 × ℝ × ℝ, x ∉ poincareCollisionSpace 2 (fun _ ↦ 1) := ⟨(0, -1, 0), by simp⟩

/-- Linear free-flight map $(q, p) \mapsto (q + t p, p)$ on planar position-velocity phase space
$(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$. -/
def freeFlightMap (t : ℝ) (qp : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (qp.1 + t • qp.2, qp.2)

/-- Definitional expansion of `Dynamics.freeFlightMap`. -/
lemma freeFlightMap_def (t : ℝ) (qp : (ℝ × ℝ) × (ℝ × ℝ)) :
    freeFlightMap t qp = (qp.1 + t • qp.2, qp.2) := rfl

/-- Position coordinate of `Dynamics.freeFlightMap`. -/
@[simp, grind =]
lemma freeFlightMap_fst (t : ℝ) (qp : (ℝ × ℝ) × (ℝ × ℝ)) :
    (freeFlightMap t qp).1 = qp.1 + t • qp.2 := rfl

/-- Velocity coordinate of `Dynamics.freeFlightMap`. -/
@[simp, grind =]
lemma freeFlightMap_snd (t : ℝ) (qp : (ℝ × ℝ) × (ℝ × ℝ)) :
    (freeFlightMap t qp).2 = qp.2 := rfl

/-- Zero-time identity law for `Dynamics.freeFlightMap`: free flight for time $0$ is the
identity. -/
@[simp, grind =]
theorem freeFlightMap_zero (qp : (ℝ × ℝ) × (ℝ × ℝ)) : freeFlightMap 0 qp = qp := by ext <;> simp

/-- Additive semigroup law for `Dynamics.freeFlightMap`:
$\Phi_{t_1 + t_2}(q, p) = \Phi_{t_2}(\Phi_{t_1}(q, p))$. -/
theorem freeFlightMap_add (t₁ t₂ : ℝ) (qp : (ℝ × ℝ) × (ℝ × ℝ)) :
    freeFlightMap (t₁ + t₂) qp = freeFlightMap t₂ (freeFlightMap t₁ qp) := by
  ext <;> simp [add_smul, add_assoc]

/-- Composition simplification law
$\Phi_{t_2}(\Phi_{t_1}(q, p)) = \Phi_{t_1 + t_2}(q, p)$ for `Dynamics.freeFlightMap`. -/
@[simp]
lemma freeFlightMap_freeFlightMap (t₁ t₂ : ℝ) (qp : (ℝ × ℝ) × (ℝ × ℝ)) :
    freeFlightMap t₂ (freeFlightMap t₁ qp) = freeFlightMap (t₁ + t₂) qp :=
  (freeFlightMap_add t₁ t₂ qp).symm

/-- Finite-horizon condition on an inter-collision flight time $\tau : X \to \mathbb{R}$:
$\tau_{\max} > 0$ and $\tau(x) \le \tau_{\max}$ for every $x \in X$. -/
def HasFiniteFlightHorizon {X : Type*} (τMax : ℝ) (τ : X → ℝ) : Prop :=
  0 < τMax ∧ ∀ x : X, τ x ≤ τMax

/-- Characterization of `Dynamics.HasFiniteFlightHorizon` by positivity of $\tau_{\max}$ and a
uniform upper bound on $\tau$. -/
@[simp, grind =]
lemma hasFiniteFlightHorizon_iff {X : Type*} {τMax : ℝ} {τ : X → ℝ} :
    HasFiniteFlightHorizon τMax τ ↔ 0 < τMax ∧ ∀ x : X, τ x ≤ τMax := Iff.rfl

/-- No-corners lower-bound condition on an inter-collision flight time $\tau : X \to \mathbb{R}$:
$\tau_{\min} > 0$ and $\tau_{\min} \le \tau(x)$ for every $x \in X$. -/
def HasNoCornersFlight {X : Type*} (τMin : ℝ) (τ : X → ℝ) : Prop :=
  0 < τMin ∧ ∀ x : X, τMin ≤ τ x

/-- Characterization of `Dynamics.HasNoCornersFlight` by positivity of $\tau_{\min}$ and a uniform
lower bound on $\tau$. -/
@[simp, grind =]
lemma hasNoCornersFlight_iff {X : Type*} {τMin : ℝ} {τ : X → ℝ} :
    HasNoCornersFlight τMin τ ↔ 0 < τMin ∧ ∀ x : X, τMin ≤ τ x := Iff.rfl

/-- Uniform flight-time condition on $[\tau_{\min}, \tau_{\max}]$:
$0 < \tau_{\min} \le \tau_{\max}$ and $\tau_{\min} \le \tau(x) \le \tau_{\max}$ for all
$x \in X$. -/
def HasUniformFlightTime {X : Type*} (τMin τMax : ℝ) (τ : X → ℝ) : Prop :=
  0 < τMin ∧ τMin ≤ τMax ∧ ∀ x : X, τMin ≤ τ x ∧ τ x ≤ τMax

/-- Characterization of `Dynamics.HasUniformFlightTime` by two-sided uniform positive bounds on
$\tau$. -/
@[simp, grind =]
lemma hasUniformFlightTime_iff {X : Type*} {τMin τMax : ℝ} {τ : X → ℝ} :
    HasUniformFlightTime τMin τMax τ ↔
      0 < τMin ∧ τMin ≤ τMax ∧ ∀ x : X, τMin ≤ τ x ∧ τ x ≤ τMax := Iff.rfl

/-- On any nonempty domain $X$, `Dynamics.HasUniformFlightTime` is equivalent to the conjunction of
`Dynamics.HasNoCornersFlight` and `Dynamics.HasFiniteFlightHorizon`. -/
theorem hasUniformFlightTime_iff_noCorners_and_finiteHorizon {X : Type*} [Nonempty X]
    {τMin τMax : ℝ} {τ : X → ℝ} :
    HasUniformFlightTime τMin τMax τ ↔
      HasNoCornersFlight τMin τ ∧ HasFiniteFlightHorizon τMax τ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simp only [hasUniformFlightTime_iff, hasNoCornersFlight_iff, hasFiniteFlightHorizon_iff]
  exact ⟨fun ⟨hmin, hle, h⟩ ↦ ⟨⟨hmin, fun x ↦ (h x).1⟩, ⟨hmin.trans_le hle, fun x ↦ (h x).2⟩⟩,
    fun ⟨⟨hmin, hlo⟩, ⟨_, hhi⟩⟩ ↦ ⟨hmin, (hlo x₀).trans (hhi x₀), fun x ↦ ⟨hlo x, hhi x⟩⟩⟩

/-- Every uniform flight time satisfies `Dynamics.HasNoCornersFlight`. -/
theorem HasUniformFlightTime.hasNoCornersFlight {X : Type*} {τMin τMax : ℝ} {τ : X → ℝ}
    (h : HasUniformFlightTime τMin τMax τ) : HasNoCornersFlight τMin τ :=
  ⟨h.1, fun x ↦ (h.2.2 x).1⟩

/-- Every uniform flight time satisfies `Dynamics.HasFiniteFlightHorizon`. -/
theorem HasUniformFlightTime.hasFiniteFlightHorizon {X : Type*} {τMin τMax : ℝ} {τ : X → ℝ}
    (h : HasUniformFlightTime τMin τMax τ) : HasFiniteFlightHorizon τMax τ :=
  ⟨h.1.trans_le h.2.1, fun x ↦ (h.2.2 x).2⟩

/-- Every flight time satisfying `Dynamics.HasNoCornersFlight` is strictly positive everywhere. -/
theorem HasNoCornersFlight.pos {X : Type*} {τMin : ℝ} {τ : X → ℝ}
    (h : HasNoCornersFlight τMin τ) (x : X) : 0 < τ x := h.1.trans_le (h.2 x)

/-- Every uniform flight time is strictly positive everywhere. -/
theorem HasUniformFlightTime.pos {X : Type*} {τMin τMax : ℝ} {τ : X → ℝ}
    (h : HasUniformFlightTime τMin τMax τ) (x : X) : 0 < τ x := h.hasNoCornersFlight.pos x

/-- Non-vacuity witness for `Dynamics.HasUniformFlightTime` on $\mathbb{R}$. -/
theorem exists_hasUniformFlightTime_real : ∃ τ : ℝ → ℝ, HasUniformFlightTime 1 2 τ :=
  ⟨fun _ ↦ 1, ⟨zero_lt_one, by norm_num, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩⟩

/-- Non-vacuity witness for `Dynamics.HasFiniteFlightHorizon` on $\mathbb{R}$. -/
theorem exists_hasFiniteFlightHorizon_real : ∃ τ : ℝ → ℝ, HasFiniteFlightHorizon 2 τ :=
  ⟨fun _ ↦ 1, ⟨by norm_num, fun _ ↦ by norm_num⟩⟩

/-- Non-vacuity witness for `Dynamics.HasNoCornersFlight` on $\mathbb{R}$. -/
theorem exists_hasNoCornersFlight_real : ∃ τ : ℝ → ℝ, HasNoCornersFlight 1 τ :=
  ⟨fun _ ↦ 1, ⟨zero_lt_one, fun _ ↦ le_rfl⟩⟩

/-- Non-tautology witness for `Dynamics.HasFiniteFlightHorizon` on $\mathbb{R}$. -/
theorem exists_not_hasFiniteFlightHorizon_real (τMax : ℝ) :
    ∃ τ : ℝ → ℝ, ¬ HasFiniteFlightHorizon τMax τ := by
  refine ⟨fun x ↦ x, ?_⟩
  rw [hasFiniteFlightHorizon_iff, not_and_or]
  exact Or.inr (not_forall.mpr ⟨τMax + 1, by linarith⟩)

/-- Non-tautology witness for `Dynamics.HasNoCornersFlight` on $\mathbb{R}$. -/
theorem exists_not_hasNoCornersFlight_real (τMin : ℝ) :
    ∃ τ : ℝ → ℝ, ¬ HasNoCornersFlight τMin τ := by
  refine ⟨fun x ↦ |x|, ?_⟩
  rw [hasNoCornersFlight_iff, not_and_or]
  by_cases h : 0 < τMin
  · exact Or.inr (not_forall.mpr ⟨0, by simpa using h⟩)
  · exact Or.inl h

/-- Non-tautology witness for `Dynamics.HasUniformFlightTime` on $\mathbb{R}$. -/
theorem exists_not_hasUniformFlightTime_real (τMin τMax : ℝ) :
    ∃ τ : ℝ → ℝ, ¬ HasUniformFlightTime τMin τMax τ := by
  obtain ⟨τ, hτ⟩ := exists_not_hasFiniteFlightHorizon_real τMax
  exact ⟨τ, fun hu ↦ hτ hu.hasFiniteFlightHorizon⟩

end ScattererWitnessesAndCollisionSpace

/-! ### Specular reflection, moving-frame wavefront cocycle, and contact hyperbolicity -/

section SpecularReflectionWavefrontAndContact

/-- Planar specular reflection $R_n(p) = p - 2 \langle p, n \rangle n$ of velocity
$p \in \mathbb{R} \times \mathbb{R}$ across a normal vector $n \in \mathbb{R} \times \mathbb{R}$. -/
def specularReflVec (n p : ℝ × ℝ) : ℝ × ℝ := p - (2 * planarDot p n) • n

/-- Definitional expansion of `Dynamics.specularReflVec`. -/
lemma specularReflVec_def (n p : ℝ × ℝ) :
    specularReflVec n p = p - (2 * planarDot p n) • n := rfl

/-- First coordinate of `Dynamics.specularReflVec`. -/
@[simp, grind =]
lemma specularReflVec_fst (n p : ℝ × ℝ) :
    (specularReflVec n p).1 = p.1 - 2 * planarDot p n * n.1 := rfl

/-- Second coordinate of `Dynamics.specularReflVec`. -/
@[simp, grind =]
lemma specularReflVec_snd (n p : ℝ × ℝ) :
    (specularReflVec n p).2 = p.2 - 2 * planarDot p n * n.2 := rfl

/-- Specular reflection of the zero vector is zero. -/
@[simp, grind =]
lemma specularReflVec_zero (n : ℝ × ℝ) : specularReflVec n 0 = 0 := by ext <;> simp

/-- Additivity of `Dynamics.specularReflVec` in the reflected velocity vector. -/
lemma specularReflVec_add (n p q : ℝ × ℝ) :
    specularReflVec n (p + q) = specularReflVec n p + specularReflVec n q := by
  ext <;> simp only [specularReflVec_fst, specularReflVec_snd, planarDot_apply, Prod.fst_add,
    Prod.snd_add] <;> ring

/-- Scalar homogeneity of `Dynamics.specularReflVec` in the reflected velocity vector. -/
lemma specularReflVec_smul (n : ℝ × ℝ) (c : ℝ) (p : ℝ × ℝ) :
    specularReflVec n (c • p) = c • specularReflVec n p := by
  ext <;> simp only [specularReflVec_fst, specularReflVec_snd, planarDot_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

/-- Negation equivariance of `Dynamics.specularReflVec` in the reflected velocity vector. -/
lemma specularReflVec_neg (n p : ℝ × ℝ) : specularReflVec n (-p) = -specularReflVec n p := by
  ext <;> simp only [specularReflVec_fst, specularReflVec_snd, planarDot_apply, Prod.fst_neg,
    Prod.snd_neg] <;> ring

/-- Across a unit normal $n \in \mathbb{R}^2$ ($\|n\|_2^2 = 1$), `Dynamics.specularReflVec`
reverses the normal component: $\langle R_n(p), n \rangle = -\langle p, n \rangle$. -/
theorem planarDot_specularReflVec_normal {n : ℝ × ℝ} (hn : planarNormSq n = 1) (p : ℝ × ℝ) :
    planarDot (specularReflVec n p) n = -planarDot p n := by
  rw [planarNormSq_apply] at hn
  simp only [planarDot_apply, specularReflVec_fst, specularReflVec_snd]
  linear_combination -2 * (p.1 * n.1 + p.2 * n.2) * hn

/-- Across a unit normal $n \in \mathbb{R}^2$ ($\|n\|_2^2 = 1$), `Dynamics.specularReflVec` is an
involution: $R_n(R_n(p)) = p$. -/
theorem specularReflVec_involutive {n : ℝ × ℝ} (hn : planarNormSq n = 1) (p : ℝ × ℝ) :
    specularReflVec n (specularReflVec n p) = p := by
  have hdot := planarDot_specularReflVec_normal hn p
  ext <;> simp only [specularReflVec_fst, specularReflVec_snd, hdot] <;> ring

/-- Across a unit normal $n \in \mathbb{R}^2$ ($\|n\|_2^2 = 1$), `Dynamics.specularReflVec`
preserves the squared Euclidean norm $\|R_n(p)\|_2^2 = \|p\|_2^2$. -/
theorem planarNormSq_specularReflVec {n : ℝ × ℝ} (hn : planarNormSq n = 1) (p : ℝ × ℝ) :
    planarNormSq (specularReflVec n p) = planarNormSq p := by
  rw [planarNormSq_apply] at hn
  simp only [planarNormSq_apply, specularReflVec_fst, specularReflVec_snd, planarDot_apply]
  linear_combination 4 * (p.1 * n.1 + p.2 * n.2) ^ 2 * hn

/-- Across a unit normal $n \in \mathbb{R}^2$ ($\|n\|_2^2 = 1$), `Dynamics.specularReflVec`
preserves the Euclidean $L^2$ norm $\|R_n(p)\|_2 = \|p\|_2$. -/
theorem planarNorm_specularReflVec {n : ℝ × ℝ} (hn : planarNormSq n = 1) (p : ℝ × ℝ) :
    planarNorm (specularReflVec n p) = planarNorm p := by
  have hsq := planarNormSq_specularReflVec hn p
  rw [planarNormSq_apply, planarNormSq_apply] at hsq
  rw [planarNorm_apply, planarNorm_apply, hsq]

/-- Tangential invariance of `Dynamics.specularReflVec`: for any vector $v \in \mathbb{R}^2$
orthogonal to $n$ ($\langle n, v \rangle = 0$), $\langle R_n(p), v \rangle =
\langle p, v \rangle$. -/
theorem planarDot_specularReflVec_of_ortho {n v : ℝ × ℝ} (hv : planarDot n v = 0) (p : ℝ × ℝ) :
    planarDot (specularReflVec n p) v = planarDot p v := by
  rw [planarDot_apply] at hv
  simp only [planarDot_apply, specularReflVec_fst, specularReflVec_snd]
  linear_combination -2 * (p.1 * n.1 + p.2 * n.2) * hv

/-- Moving-frame $3 \times 3$ free-flight matrix $M_{\mathrm{flight}}(t)$ acting on
$(\mathrm{d}\xi, \mathrm{d}\eta, \mathrm{d}\vartheta) \in \mathbb{R}^3$ by
$(\mathrm{d}\xi + t\,\mathrm{d}\vartheta, \mathrm{d}\eta, \mathrm{d}\vartheta)$. -/
def flightFrameMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 2 => t | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0

/-- Definitional expansion of `Dynamics.flightFrameMatrix`. -/
lemma flightFrameMatrix_def (t : ℝ) :
    flightFrameMatrix t = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1 | 0, 2 => t | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := rfl

/-- Entry $(0, 0)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_zero_zero (t : ℝ) : flightFrameMatrix t 0 0 = 1 := rfl

/-- Entry $(0, 1)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_zero_one (t : ℝ) : flightFrameMatrix t 0 1 = 0 := rfl

/-- Entry $(0, 2)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_zero_two (t : ℝ) : flightFrameMatrix t 0 2 = t := rfl

/-- Entry $(1, 0)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_one_zero (t : ℝ) : flightFrameMatrix t 1 0 = 0 := rfl

/-- Entry $(1, 1)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_one_one (t : ℝ) : flightFrameMatrix t 1 1 = 1 := rfl

/-- Entry $(1, 2)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_one_two (t : ℝ) : flightFrameMatrix t 1 2 = 0 := rfl

/-- Entry $(2, 0)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_two_zero (t : ℝ) : flightFrameMatrix t 2 0 = 0 := rfl

/-- Entry $(2, 1)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_two_one (t : ℝ) : flightFrameMatrix t 2 1 = 0 := rfl

/-- Entry $(2, 2)$ of `Dynamics.flightFrameMatrix`. -/
@[simp, grind =]
lemma flightFrameMatrix_two_two (t : ℝ) : flightFrameMatrix t 2 2 = 1 := rfl

/-- At flight time $t = 0$, `Dynamics.flightFrameMatrix` equals the identity matrix. -/
lemma flightFrameMatrix_zero : flightFrameMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Semigroup multiplication law for `Dynamics.flightFrameMatrix`:
$M_{\mathrm{flight}}(t_2) M_{\mathrm{flight}}(t_1) = M_{\mathrm{flight}}(t_1 + t_2)$. -/
theorem flightFrameMatrix_mul (t₁ t₂ : ℝ) :
    flightFrameMatrix t₂ * flightFrameMatrix t₁ = flightFrameMatrix (t₁ + t₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, add_comm]

/-- Moving-frame $3 \times 3$ collision reflection matrix $M_{\mathrm{coll}}(K, c^+)$ acting on
$(\mathrm{d}\xi, \mathrm{d}\eta, \mathrm{d}\vartheta) \in \mathbb{R}^3$ by
$(\mathrm{d}\xi, -\mathrm{d}\eta, (-2K/c^+)\,\mathrm{d}\xi - \mathrm{d}\vartheta)$. -/
noncomputable def collisionFrameMatrix (K cPlus : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => -1 | 2, 0 => -2 * K / cPlus | 2, 2 => -1 | _, _ => 0

/-- Definitional expansion of `Dynamics.collisionFrameMatrix`. -/
lemma collisionFrameMatrix_def (K cPlus : ℝ) :
    collisionFrameMatrix K cPlus = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => -1 | 2, 0 => -2 * K / cPlus | 2, 2 => -1 | _, _ => 0 := rfl

/-- Entry $(0, 0)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_zero_zero (K cPlus : ℝ) : collisionFrameMatrix K cPlus 0 0 = 1 := rfl

/-- Entry $(0, 1)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_zero_one (K cPlus : ℝ) : collisionFrameMatrix K cPlus 0 1 = 0 := rfl

/-- Entry $(0, 2)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_zero_two (K cPlus : ℝ) : collisionFrameMatrix K cPlus 0 2 = 0 := rfl

/-- Entry $(1, 0)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_one_zero (K cPlus : ℝ) : collisionFrameMatrix K cPlus 1 0 = 0 := rfl

/-- Entry $(1, 1)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_one_one (K cPlus : ℝ) : collisionFrameMatrix K cPlus 1 1 = -1 := rfl

/-- Entry $(1, 2)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_one_two (K cPlus : ℝ) : collisionFrameMatrix K cPlus 1 2 = 0 := rfl

/-- Entry $(2, 0)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_two_zero (K cPlus : ℝ) :
    collisionFrameMatrix K cPlus 2 0 = -2 * K / cPlus := rfl

/-- Entry $(2, 1)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_two_one (K cPlus : ℝ) : collisionFrameMatrix K cPlus 2 1 = 0 := rfl

/-- Entry $(2, 2)$ of `Dynamics.collisionFrameMatrix`. -/
@[simp, grind =]
lemma collisionFrameMatrix_two_two (K cPlus : ℝ) : collisionFrameMatrix K cPlus 2 2 = -1 := rfl

/-- The free-flight moving-frame matrix `Dynamics.flightFrameMatrix` has unit determinant
$\det M_{\mathrm{flight}}(t) = 1$. -/
theorem det_flightFrameMatrix (t : ℝ) : (flightFrameMatrix t).det = 1 := by
  rw [Matrix.det_fin_three]; simp

/-- The collision moving-frame matrix `Dynamics.collisionFrameMatrix` has unit determinant
$\det M_{\mathrm{coll}}(K, c^+) = 1$. -/
theorem det_collisionFrameMatrix (K cPlus : ℝ) : (collisionFrameMatrix K cPlus).det = 1 := by
  rw [Matrix.det_fin_three]; simp

/-- The composite moving-frame step matrix $M_{\mathrm{coll}}(K, c^+) M_{\mathrm{flight}}(t)$
preserves contact phase-space volume: $\det(M_{\mathrm{coll}} M_{\mathrm{flight}}) = 1$. -/
theorem det_collisionFrameMatrix_mul_flightFrameMatrix (K cPlus t : ℝ) :
    (collisionFrameMatrix K cPlus * flightFrameMatrix t).det = 1 := by
  rw [Matrix.det_mul, det_collisionFrameMatrix, det_flightFrameMatrix, mul_one]

/-- Coordinate $0$ of the matrix-vector product `Dynamics.flightFrameMatrix` applied to $v$. -/
@[simp]
lemma mulVec_flightFrameMatrix_zero (t : ℝ) (v : Fin 3 → ℝ) :
    Matrix.mulVec (flightFrameMatrix t) v 0 = v 0 + t * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate $1$ of the matrix-vector product `Dynamics.flightFrameMatrix` applied to $v$. -/
@[simp]
lemma mulVec_flightFrameMatrix_one (t : ℝ) (v : Fin 3 → ℝ) :
    Matrix.mulVec (flightFrameMatrix t) v 1 = v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate $2$ of the matrix-vector product `Dynamics.flightFrameMatrix` applied to $v$. -/
@[simp]
lemma mulVec_flightFrameMatrix_two (t : ℝ) (v : Fin 3 → ℝ) :
    Matrix.mulVec (flightFrameMatrix t) v 2 = v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate $0$ of the matrix-vector product `Dynamics.collisionFrameMatrix` applied to $v$. -/
@[simp]
lemma mulVec_collisionFrameMatrix_zero (K cPlus : ℝ) (v : Fin 3 → ℝ) :
    Matrix.mulVec (collisionFrameMatrix K cPlus) v 0 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate $1$ of the matrix-vector product `Dynamics.collisionFrameMatrix` applied to $v$. -/
@[simp]
lemma mulVec_collisionFrameMatrix_one (K cPlus : ℝ) (v : Fin 3 → ℝ) :
    Matrix.mulVec (collisionFrameMatrix K cPlus) v 1 = -v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate $2$ of the matrix-vector product `Dynamics.collisionFrameMatrix` applied to $v$. -/
@[simp]
lemma mulVec_collisionFrameMatrix_two (K cPlus : ℝ) (v : Fin 3 → ℝ) :
    Matrix.mulVec (collisionFrameMatrix K cPlus) v 2 = (-2 * K / cPlus) * v 0 - v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Scalar wavefront curvature free-flight evolution
$\mathcal{B}(t) = \mathcal{B}_0 / (1 + t \mathcal{B}_0)$. -/
noncomputable def wavefrontCurvatureFlight (B₀ t : ℝ) : ℝ := B₀ / (1 + t * B₀)

/-- Definitional expansion of `Dynamics.wavefrontCurvatureFlight`. -/
@[simp, grind =]
lemma wavefrontCurvatureFlight_apply (B₀ t : ℝ) :
    wavefrontCurvatureFlight B₀ t = B₀ / (1 + t * B₀) := rfl

/-- Scalar wavefront curvature specular reflection jump
$\mathcal{B}^+ = \mathcal{B}^- + 2 K / \cos\varphi^+$. -/
noncomputable def wavefrontCurvatureReflect (Bminus K φPlus : ℝ) : ℝ :=
  Bminus + 2 * K / Real.cos φPlus

/-- Definitional expansion of `Dynamics.wavefrontCurvatureReflect`. -/
@[simp, grind =]
lemma wavefrontCurvatureReflect_apply (Bminus K φPlus : ℝ) :
    wavefrontCurvatureReflect Bminus K φPlus = Bminus + 2 * K / Real.cos φPlus := rfl

/-- One-step collision-to-collision scalar wavefront curvature map
$\mathcal{B}_1 = \mathcal{B}_0 / (1 + \tau \mathcal{B}_0) + 2 K / \cos\varphi^+$. -/
noncomputable def wavefrontCurvatureStep (B₀ τ K φPlus : ℝ) : ℝ :=
  B₀ / (1 + τ * B₀) + 2 * K / Real.cos φPlus

/-- Definitional expansion of `Dynamics.wavefrontCurvatureStep`. -/
@[simp, grind =]
lemma wavefrontCurvatureStep_apply (B₀ τ K φPlus : ℝ) :
    wavefrontCurvatureStep B₀ τ K φPlus = B₀ / (1 + τ * B₀) + 2 * K / Real.cos φPlus := rfl

/-- `Dynamics.wavefrontCurvatureStep` is the composition of `Dynamics.wavefrontCurvatureFlight`
followed by `Dynamics.wavefrontCurvatureReflect`. -/
theorem wavefrontCurvatureStep_eq_reflect_flight (B₀ τ K φPlus : ℝ) :
    wavefrontCurvatureStep B₀ τ K φPlus =
      wavefrontCurvatureReflect (wavefrontCurvatureFlight B₀ τ) K φPlus := rfl

/-- At flight time $t = 0$, `Dynamics.wavefrontCurvatureFlight` equals the initial curvature
$\mathcal{B}_0$. -/
theorem wavefrontCurvatureFlight_zero (B₀ : ℝ) : wavefrontCurvatureFlight B₀ 0 = B₀ := by simp

/-- Nonvanishing of the transverse spatial component under `Dynamics.flightFrameMatrix` when
$v_0 \ne 0$ and $1 + t (v_2 / v_0) \ne 0$. -/
lemma mulVec_flightFrameMatrix_zero_ne_zero {t : ℝ} {v : Fin 3 → ℝ} (hv0 : v 0 ≠ 0)
    (hden : 1 + t * (v 2 / v 0) ≠ 0) : Matrix.mulVec (flightFrameMatrix t) v 0 ≠ 0 := by
  rw [mulVec_flightFrameMatrix_zero]
  have heq : v 0 + t * v 2 = v 0 * (1 + t * (v 2 / v 0)) := by field_simp
  rw [heq]; exact mul_ne_zero hv0 hden

/-- Moving-frame slope-ratio bridge for `Dynamics.flightFrameMatrix`: for any $v \in \mathbb{R}^3$
with $v_0 \ne 0$, the outgoing slope $(M_{\mathrm{flight}}(t) v)_2 / (M_{\mathrm{flight}}(t) v)_0$
equals `Dynamics.wavefrontCurvatureFlight` at initial slope $v_2 / v_0$. -/
theorem mulVec_flightFrameMatrix_slope_eq {t : ℝ} {v : Fin 3 → ℝ} (hv0 : v 0 ≠ 0) :
    Matrix.mulVec (flightFrameMatrix t) v 2 / Matrix.mulVec (flightFrameMatrix t) v 0 =
      wavefrontCurvatureFlight (v 2 / v 0) t := by
  rw [mulVec_flightFrameMatrix_two, mulVec_flightFrameMatrix_zero, wavefrontCurvatureFlight_apply]
  have heq : v 0 + t * v 2 = v 0 * (1 + t * (v 2 / v 0)) := by field_simp
  rw [heq, div_mul_eq_div_div]

/-- Moving-frame slope-ratio bridge for `Dynamics.collisionFrameMatrix`: for any
$v \in \mathbb{R}^3$ with $v_0 \ne 0$, the orientation-restored outgoing slope
$-(M_{\mathrm{coll}}(K, \cos\varphi^+) v)_2 / (M_{\mathrm{coll}}(K, \cos\varphi^+) v)_0$ equals
`Dynamics.wavefrontCurvatureReflect` at incoming slope $v_2 / v_0$. -/
theorem mulVec_collisionFrameMatrix_slope_eq (K φPlus : ℝ) {v : Fin 3 → ℝ} (hv0 : v 0 ≠ 0) :
    -(Matrix.mulVec (collisionFrameMatrix K (Real.cos φPlus)) v 2) /
        Matrix.mulVec (collisionFrameMatrix K (Real.cos φPlus)) v 0 =
      wavefrontCurvatureReflect (v 2 / v 0) K φPlus := by
  rw [mulVec_collisionFrameMatrix_two, mulVec_collisionFrameMatrix_zero,
    wavefrontCurvatureReflect_apply]
  have hnum : -((-2 * K / Real.cos φPlus) * v 0 - v 2) = v 2 + (2 * K / Real.cos φPlus) * v 0 := by
    ring
  rw [hnum, add_div, mul_div_cancel_right₀ _ hv0]

/-- Moving-frame slope-ratio bridge for the composite step matrix
$M_{\mathrm{coll}}(K, \cos\varphi^+) M_{\mathrm{flight}}(\tau)$ when $v_0 \ne 0$ and
$1 + \tau (v_2 / v_0) \ne 0$. -/
theorem mulVec_collisionFrameMatrix_mul_flightFrameMatrix_slope_eq (τ K φPlus : ℝ)
    {v : Fin 3 → ℝ} (hv0 : v 0 ≠ 0) (hden : 1 + τ * (v 2 / v 0) ≠ 0) :
    -(Matrix.mulVec (collisionFrameMatrix K (Real.cos φPlus) * flightFrameMatrix τ) v 2) /
        Matrix.mulVec (collisionFrameMatrix K (Real.cos φPlus) * flightFrameMatrix τ) v 0 =
      wavefrontCurvatureStep (v 2 / v 0) τ K φPlus := by
  rw [← Matrix.mulVec_mulVec,
    mulVec_collisionFrameMatrix_slope_eq K φPlus (mulVec_flightFrameMatrix_zero_ne_zero hv0 hden),
    mulVec_flightFrameMatrix_slope_eq hv0, wavefrontCurvatureStep_eq_reflect_flight]

/-- Free-flight Riccati semigroup identity for `Dynamics.wavefrontCurvatureFlight`: whenever
$1 + t_1 \mathcal{B}_0 \ne 0$,
$\mathcal{B}(t_1 + t_2) = \mathcal{B}(t_1) / (1 + t_2 \mathcal{B}(t_1))$. -/
theorem wavefrontCurvatureFlight_add {B₀ t₁ : ℝ} (t₂ : ℝ) (h₁ : 1 + t₁ * B₀ ≠ 0) :
    wavefrontCurvatureFlight B₀ (t₁ + t₂) =
      wavefrontCurvatureFlight (wavefrontCurvatureFlight B₀ t₁) t₂ := by
  rw [wavefrontCurvatureFlight_apply, wavefrontCurvatureFlight_apply,
    wavefrontCurvatureFlight_apply]
  have hden : 1 + t₂ * (B₀ / (1 + t₁ * B₀)) = (1 + (t₁ + t₂) * B₀) / (1 + t₁ * B₀) := by
    rw [mul_div_assoc', one_add_div h₁]; congr 1; ring
  rw [hden, div_div_div_cancel_right₀ h₁]

/-- For $\mathcal{B}_0 > 0$ and $t \ge 0$, `Dynamics.wavefrontCurvatureFlight` remains strictly
positive: $0 < \mathcal{B}(t)$. -/
theorem wavefrontCurvatureFlight_pos {B₀ t : ℝ} (hB₀ : 0 < B₀) (ht : 0 ≤ t) :
    0 < wavefrontCurvatureFlight B₀ t := by
  rw [wavefrontCurvatureFlight_apply]; exact div_pos hB₀ (by positivity)

/-- For $\mathcal{B}_0 > 0$ and $t \ge 0$, `Dynamics.wavefrontCurvatureFlight` is nonincreasing:
$\mathcal{B}(t) \le \mathcal{B}_0$. -/
theorem wavefrontCurvatureFlight_le_self {B₀ t : ℝ} (hB₀ : 0 < B₀) (ht : 0 ≤ t) :
    wavefrontCurvatureFlight B₀ t ≤ B₀ := by
  rw [wavefrontCurvatureFlight_apply]
  exact div_le_self hB₀.le (by linarith [mul_nonneg ht hB₀.le])

/-- Combined positivity and monotonicity bounds $0 < \mathcal{B}(t) \le \mathcal{B}_0$ for
`Dynamics.wavefrontCurvatureFlight` when $\mathcal{B}_0 > 0$ and $t \ge 0$. -/
theorem wavefrontCurvatureFlight_pos_and_le {B₀ t : ℝ} (hB₀ : 0 < B₀) (ht : 0 ≤ t) :
    0 < wavefrontCurvatureFlight B₀ t ∧ wavefrontCurvatureFlight B₀ t ≤ B₀ :=
  ⟨wavefrontCurvatureFlight_pos hB₀ ht, wavefrontCurvatureFlight_le_self hB₀ ht⟩

/-- Contact $1$-form evaluation $\alpha_{(q,p)}(\delta q, \delta p) = \langle p, \delta q \rangle$
on planar phase-space variations. -/
def contactFormVal (p δq : ℝ × ℝ) : ℝ := planarDot p δq

/-- Definitional expansion of `Dynamics.contactFormVal`. -/
@[simp, grind =]
lemma contactFormVal_apply (p δq : ℝ × ℝ) :
    contactFormVal p δq = planarDot p δq := rfl

/-- Free flight preserves orthogonality to velocity $p$: if $\langle p, \delta q \rangle = 0$ and
$\langle p, \delta p \rangle = 0$, then $\langle p, \delta q + t \delta p \rangle = 0$ for all
$t \in \mathbb{R}$. -/
theorem planarDot_add_smul_eq_zero {p δq δp : ℝ × ℝ} (hq : planarDot p δq = 0)
    (hp : planarDot p δp = 0) (t : ℝ) : planarDot p (δq + t • δp) = 0 := by
  rw [planarDot_apply] at hq hp ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination hq + t * hp

/-- Contact $1$-form kernel invariance under free flight: if $\alpha(p, \delta q) = 0$ and
$\langle p, \delta p \rangle = 0$, then $\alpha(p, \delta q + t \delta p) = 0$. -/
theorem contactFormVal_add_smul_eq_zero {p δq δp : ℝ × ℝ} (hq : contactFormVal p δq = 0)
    (hp : planarDot p δp = 0) (t : ℝ) : contactFormVal p (δq + t • δp) = 0 :=
  planarDot_add_smul_eq_zero hq hp t

/-- Monotonicity of the spatial-angular pairing $\langle \delta q, \delta p \rangle$ along forward
free flight ($t \ge 0$):
$\langle \delta q, \delta p \rangle \le \langle \delta q + t \delta p, \delta p \rangle$. -/
theorem planarDot_le_add_smul_left {t : ℝ} (ht : 0 ≤ t) (δq δp : ℝ × ℝ) :
    planarDot δq δp ≤ planarDot (δq + t • δp) δp := by
  simp only [planarDot_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linarith [mul_nonneg ht (show 0 ≤ δp.1 ^ 2 + δp.2 ^ 2 by positivity)]

/-- Forward free flight ($t \ge 0$) preserves `Dynamics.increasingCone` in moving-frame transverse
coordinates $(\mathrm{d}\xi, \mathrm{d}\vartheta) \mapsto
(\mathrm{d}\xi + t\,\mathrm{d}\vartheta, \mathrm{d}\vartheta)$. -/
theorem flight_mem_increasingCone {t : ℝ} (ht : 0 ≤ t) {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    (v.1 + t * v.2, v.2) ∈ increasingCone := by
  rw [mem_increasingCone_iff] at hv ⊢; dsimp only; linarith [mul_nonneg ht (sq_nonneg v.2)]

/-- Backward free flight ($t \le 0$) preserves `Dynamics.decreasingCone` in moving-frame transverse
coordinates $(\mathrm{d}\xi, \mathrm{d}\vartheta) \mapsto
(\mathrm{d}\xi + t\,\mathrm{d}\vartheta, \mathrm{d}\vartheta)$. -/
theorem backward_flight_mem_decreasingCone {t : ℝ} (ht : t ≤ 0) {v : ℝ × ℝ}
    (hv : v ∈ decreasingCone) : (v.1 + t * v.2, v.2) ∈ decreasingCone := by
  rw [mem_decreasingCone_iff] at hv ⊢
  dsimp only
  linarith [mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg v.2)]

/-- Dispersing collision reflection with $K \ge 0$ and $\cos\varphi^+ > 0$ maps every
$(\mathrm{d}\xi^-, \mathrm{d}\vartheta^-) \in \mathcal{C}_{\mathrm{inc}}$ to an
orientation-restored post-collision pair
$(\mathrm{d}\xi^+, -\mathrm{d}\vartheta^+) \in \mathcal{C}_{\mathrm{inc}}$. -/
theorem collision_reflect_mem_increasingCone {K φPlus : ℝ} (hK : 0 ≤ K)
    (hc : 0 < Real.cos φPlus) {v : ℝ × ℝ} (hv : v ∈ increasingCone) :
    (v.1, -((-2 * K / Real.cos φPlus) * v.1 - v.2)) ∈ increasingCone := by
  rw [mem_increasingCone_iff] at hv ⊢
  dsimp only
  have heq : v.1 * -((-2 * K / Real.cos φPlus) * v.1 - v.2) =
      v.1 * v.2 + 2 * K / Real.cos φPlus * v.1 ^ 2 := by ring
  rw [heq]
  exact add_nonneg hv (mul_nonneg (div_nonneg (by positivity) hc.le) (sq_nonneg v.1))

/-- Per-collision wavefront expansion constant $\Lambda = 1 + 2 K_{\min} \tau_{\min}$. -/
def collisionExpansionConst (Kmin τMin : ℝ) : ℝ := 1 + 2 * Kmin * τMin

/-- Definitional expansion of `Dynamics.collisionExpansionConst`. -/
@[simp, grind =]
lemma collisionExpansionConst_apply (Kmin τMin : ℝ) :
    collisionExpansionConst Kmin τMin = 1 + 2 * Kmin * τMin := rfl

/-- Continuous-time flow expansion rate
$\Lambda_{\mathrm{flow}} = (1 + \tau_{\max} K_{\min})^{1 / \tau_{\max}}$. -/
noncomputable def flowExpansionConst (Kmin τMax : ℝ) : ℝ := (1 + τMax * Kmin) ^ (τMax⁻¹)

/-- Definitional expansion of `Dynamics.flowExpansionConst`. -/
@[simp, grind =]
lemma flowExpansionConst_apply (Kmin τMax : ℝ) :
    flowExpansionConst Kmin τMax = (1 + τMax * Kmin) ^ (τMax⁻¹) := rfl

/-- Post-collision wavefront curvature lower bound: for $0 \le K_{\min} \le K$,
$\cos\varphi^+ > 0$, and $\mathcal{B}^- \ge 0$, one has $2 K_{\min} \le \mathcal{B}^+$. -/
theorem two_mul_le_wavefrontCurvatureReflect {Bminus Kmin K φPlus : ℝ} (hKmin : 0 ≤ Kmin)
    (hK : Kmin ≤ K) (hc : 0 < Real.cos φPlus) (hB : 0 ≤ Bminus) :
    2 * Kmin ≤ wavefrontCurvatureReflect Bminus K φPlus := by
  rw [wavefrontCurvatureReflect_apply]
  have hdiv : 2 * Kmin ≤ 2 * K / Real.cos φPlus :=
    (le_div_iff₀ hc).mpr (by nlinarith [Real.cos_le_one φPlus])
  linarith

/-- Strict positivity $0 < 2 K_{\min} \le \mathcal{B}^+$ of post-collision wavefront curvature when
$0 < K_{\min} \le K$, $\cos\varphi^+ > 0$, and $\mathcal{B}^- \ge 0$. -/
theorem wavefrontCurvatureReflect_pos {Bminus Kmin K φPlus : ℝ} (hKmin : 0 < Kmin)
    (hK : Kmin ≤ K) (hc : 0 < Real.cos φPlus) (hB : 0 ≤ Bminus) :
    0 < wavefrontCurvatureReflect Bminus K φPlus :=
  (by positivity : 0 < 2 * Kmin).trans_le
    (two_mul_le_wavefrontCurvatureReflect hKmin.le hK hc hB)

/-- Uniform per-collision expansion lower bound: for $0 \le K_{\min} \le K$, $\cos\varphi^+ > 0$,
$\mathcal{B}^- \ge 0$, and $0 \le \tau_{\min} \le \tau$, one has
$\Lambda = 1 + 2 K_{\min} \tau_{\min} \le 1 + \tau \mathcal{B}^+$. -/
theorem collisionExpansionConst_le_one_add_mul_wavefrontCurvatureReflect
    {Bminus Kmin K φPlus τMin τ : ℝ} (hKmin : 0 ≤ Kmin) (hK : Kmin ≤ K)
    (hc : 0 < Real.cos φPlus) (hB : 0 ≤ Bminus) (hτMin : 0 ≤ τMin) (hτ : τMin ≤ τ) :
    collisionExpansionConst Kmin τMin ≤ 1 + τ * wavefrontCurvatureReflect Bminus K φPlus := by
  rw [collisionExpansionConst_apply]
  have hBplus := two_mul_le_wavefrontCurvatureReflect hKmin hK hc hB
  linarith [mul_le_mul hτ hBplus (by positivity) (hτMin.trans hτ)]

/-- Uniform hyperbolicity of the per-collision expansion constant: whenever $K_{\min} > 0$ and
$\tau_{\min} > 0$, $\Lambda = 1 + 2 K_{\min} \tau_{\min} > 1$. -/
theorem one_lt_collisionExpansionConst {Kmin τMin : ℝ} (hKmin : 0 < Kmin) (hτMin : 0 < τMin) :
    1 < collisionExpansionConst Kmin τMin := by
  rw [collisionExpansionConst_apply]; linarith [mul_pos hKmin hτMin]

/-- Uniform hyperbolicity of the continuous-time flow expansion constant: whenever $K_{\min} > 0$
and $\tau_{\max} > 0$,
$\Lambda_{\mathrm{flow}} = (1 + \tau_{\max} K_{\min})^{1/\tau_{\max}} > 1$. -/
theorem one_lt_flowExpansionConst {Kmin τMax : ℝ} (hKmin : 0 < Kmin) (hτMax : 0 < τMax) :
    1 < flowExpansionConst Kmin τMax := by
  rw [flowExpansionConst_apply]
  exact Real.one_lt_rpow (by linarith [mul_pos hτMax hKmin]) (inv_pos.mpr hτMax)

end SpecularReflectionWavefrontAndContact

/-! ### Poincaré collision derivative Jacobian and invariant SRB probability density -/

section PoincareDerivativeAndSRBMeasure

/-- Arclength-angle $2 \times 2$ Poincaré collision derivative matrix $D_{(r,\varphi)} T$ for
flight time $\tau$, curvatures $K, K_1$, and collision angles $\varphi, \varphi_1$:
$-\frac{1}{\cos\varphi_1} \begin{pmatrix} \cos\varphi + \tau K & \tau \\
K_1 \cos\varphi + \tau K_1 K + K \cos\varphi_1 & \cos\varphi_1 + \tau K_1 \end{pmatrix}$. -/
noncomputable def poincareCollisionMatrix (τ K K₁ φ φ₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => -((Real.cos φ + τ * K) / Real.cos φ₁)
    | 0, 1 => -(τ / Real.cos φ₁)
    | 1, 0 => -((K₁ * Real.cos φ + τ * K₁ * K + K * Real.cos φ₁) / Real.cos φ₁)
    | 1, 1 => -((Real.cos φ₁ + τ * K₁) / Real.cos φ₁)

/-- Definitional expansion of `Dynamics.poincareCollisionMatrix`. -/
lemma poincareCollisionMatrix_def (τ K K₁ φ φ₁ : ℝ) :
    poincareCollisionMatrix τ K K₁ φ φ₁ = Matrix.of fun
      | 0, 0 => -((Real.cos φ + τ * K) / Real.cos φ₁)
      | 0, 1 => -(τ / Real.cos φ₁)
      | 1, 0 => -((K₁ * Real.cos φ + τ * K₁ * K + K * Real.cos φ₁) / Real.cos φ₁)
      | 1, 1 => -((Real.cos φ₁ + τ * K₁) / Real.cos φ₁) := rfl

/-- Entry $(0, 0)$ of `Dynamics.poincareCollisionMatrix`. -/
@[simp, grind =]
lemma poincareCollisionMatrix_zero_zero (τ K K₁ φ φ₁ : ℝ) :
    poincareCollisionMatrix τ K K₁ φ φ₁ 0 0 = -((Real.cos φ + τ * K) / Real.cos φ₁) := rfl

/-- Entry $(0, 1)$ of `Dynamics.poincareCollisionMatrix`. -/
@[simp, grind =]
lemma poincareCollisionMatrix_zero_one (τ K K₁ φ φ₁ : ℝ) :
    poincareCollisionMatrix τ K K₁ φ φ₁ 0 1 = -(τ / Real.cos φ₁) := rfl

/-- Entry $(1, 0)$ of `Dynamics.poincareCollisionMatrix`. -/
@[simp, grind =]
lemma poincareCollisionMatrix_one_zero (τ K K₁ φ φ₁ : ℝ) :
    poincareCollisionMatrix τ K K₁ φ φ₁ 1 0 =
      -((K₁ * Real.cos φ + τ * K₁ * K + K * Real.cos φ₁) / Real.cos φ₁) := rfl

/-- Entry $(1, 1)$ of `Dynamics.poincareCollisionMatrix`. -/
@[simp, grind =]
lemma poincareCollisionMatrix_one_one (τ K K₁ φ φ₁ : ℝ) :
    poincareCollisionMatrix τ K K₁ φ φ₁ 1 1 = -((Real.cos φ₁ + τ * K₁) / Real.cos φ₁) := rfl

/-- Exact matrix bridge equating `Dynamics.poincareCollisionMatrix` with
`Dynamics.billiardDiffSignedMatrix` at cosines $c = \cos\varphi$ and $c_1 = \cos\varphi_1$. -/
theorem poincareCollisionMatrix_eq_billiardDiffSignedMatrix (τ K K₁ φ φ₁ : ℝ) :
    poincareCollisionMatrix τ K K₁ φ φ₁ =
      billiardDiffSignedMatrix τ K K₁ (Real.cos φ) (Real.cos φ₁) := by
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [Fin.isValue, poincareCollisionMatrix_zero_zero, poincareCollisionMatrix_zero_one,
      poincareCollisionMatrix_one_zero, poincareCollisionMatrix_one_one,
      billiardDiffSignedMatrix_zero_zero, billiardDiffSignedMatrix_zero_one,
      billiardDiffSignedMatrix_one_zero, billiardDiffSignedMatrix_one_one] <;>
    ring

/-- Reciprocal Sinai–Ruelle–Bowen normalization constant $c_{\mathrm{SRB}}^{-1} = 2 L$ for total
scatterer perimeter $L$. -/
def srbInvNormConst (L : ℝ) : ℝ := 2 * L

/-- Definitional expansion of `Dynamics.srbInvNormConst`. -/
@[simp, grind =]
lemma srbInvNormConst_apply (L : ℝ) : srbInvNormConst L = 2 * L := rfl

/-- Sinai–Ruelle–Bowen normalization constant $c_{\mathrm{SRB}} = (2 L)^{-1}$ for total scatterer
perimeter $L$. -/
noncomputable def srbNormConst (L : ℝ) : ℝ := (2 * L)⁻¹

/-- Definitional expansion of `Dynamics.srbNormConst`. -/
@[simp, grind =]
lemma srbNormConst_apply (L : ℝ) : srbNormConst L = (2 * L)⁻¹ := rfl

/-- Cosine-weighted Sinai–Ruelle–Bowen probability density $\rho_{\mathrm{SRB}}(\varphi) =
\cos\varphi / (2 L)$ on the Poincaré collision cross-section of total perimeter $L$. -/
noncomputable def srbDensity (L φ : ℝ) : ℝ := Real.cos φ / (2 * L)

/-- Definitional expansion of `Dynamics.srbDensity`. -/
@[simp, grind =]
lemma srbDensity_apply (L φ : ℝ) : srbDensity L φ = Real.cos φ / (2 * L) := rfl

/-- Factorization $\rho_{\mathrm{SRB}}(\varphi) = c_{\mathrm{SRB}} \cos \varphi$ of
`Dynamics.srbDensity`. -/
lemma srbDensity_eq_srbNormConst_mul_cos (L φ : ℝ) :
    srbDensity L φ = srbNormConst L * Real.cos φ := by
  rw [srbDensity_apply, srbNormConst_apply, div_eq_inv_mul]

/-- Whenever $\cos\varphi_1 \ne 0$, the Poincaré collision derivative Jacobian determinant equals
$\det D_{(r,\varphi)} T = \cos\varphi / \cos\varphi_1$. -/
theorem det_poincareCollisionMatrix (τ K K₁ φ : ℝ) {φ₁ : ℝ} (hφ₁ : Real.cos φ₁ ≠ 0) :
    (poincareCollisionMatrix τ K K₁ φ φ₁).det = Real.cos φ / Real.cos φ₁ := by
  rw [poincareCollisionMatrix_eq_billiardDiffSignedMatrix,
    det_billiardDiffSignedMatrix τ K K₁ (Real.cos φ) (Real.cos φ₁) hφ₁]

/-- Cosine Liouville form invariance $\cos\varphi_1 \det D_{(r,\varphi)} T = \cos\varphi$ whenever
$\cos\varphi_1 \ne 0$. -/
theorem cos_mul_det_poincareCollisionMatrix (τ K K₁ φ : ℝ) {φ₁ : ℝ} (hφ₁ : Real.cos φ₁ ≠ 0) :
    Real.cos φ₁ * (poincareCollisionMatrix τ K K₁ φ φ₁).det = Real.cos φ := by
  rw [det_poincareCollisionMatrix τ K K₁ φ hφ₁, mul_div_cancel₀ _ hφ₁]

/-- Pointwise SRB density invariance
$\rho_{\mathrm{SRB}}(\varphi_1) \det D_{(r,\varphi)} T = \rho_{\mathrm{SRB}}(\varphi)$ whenever
$\cos\varphi_1 \ne 0$. -/
theorem srbDensity_mul_det_poincareCollisionMatrix (L τ K K₁ φ : ℝ) {φ₁ : ℝ}
    (hφ₁ : Real.cos φ₁ ≠ 0) :
    srbDensity L φ₁ * (poincareCollisionMatrix τ K K₁ φ φ₁).det = srbDensity L φ := by
  rw [det_poincareCollisionMatrix τ K K₁ φ hφ₁, srbDensity_apply, srbDensity_apply,
    div_mul_div_comm, mul_comm (Real.cos φ₁), mul_div_mul_right _ _ hφ₁]

/-- For $L \ge 0$ and $\varphi \in [-\pi/2, \pi/2]$, the SRB density `Dynamics.srbDensity` is
nonnegative. -/
theorem srbDensity_nonneg {L φ : ℝ} (hL : 0 ≤ L)
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) : 0 ≤ srbDensity L φ := by
  rw [srbDensity_apply]; exact div_nonneg (Real.cos_nonneg_of_mem_Icc hφ) (by positivity)

/-- For $L > 0$ and $\varphi \in (-\pi/2, \pi/2)$, the SRB density `Dynamics.srbDensity` is
strictly positive. -/
theorem srbDensity_pos {L φ : ℝ} (hL : 0 < L)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < srbDensity L φ := by
  rw [srbDensity_apply]; exact div_pos (Real.cos_pos_of_mem_Ioo hφ) (by positivity)

/-- Normalization constant inverse identity $c_{\mathrm{SRB}} c_{\mathrm{SRB}}^{-1} = 1$ when
$L \ne 0$. -/
theorem srbNormConst_mul_srbInvNormConst {L : ℝ} (hL : L ≠ 0) :
    srbNormConst L * srbInvNormConst L = 1 := by
  rw [srbNormConst_apply, srbInvNormConst_apply]
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero hL)

/-- Interval integrability of `Dynamics.srbDensity` over any bounded real interval $[a, b]$. -/
lemma intervalIntegrable_srbDensity (L a b : ℝ) :
    IntervalIntegrable (srbDensity L) MeasureTheory.volume a b :=
  (Real.continuous_cos.div_const (2 * L)).intervalIntegrable a b

/-- Angular fiber integral of `Dynamics.srbDensity` over $[-\pi/2, \pi/2]$ equals $L^{-1}$. -/
theorem intervalIntegral_srbDensity (L : ℝ) :
    ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), srbDensity L φ = L⁻¹ := by
  have hfun : (fun φ ↦ srbDensity L φ) = fun φ ↦ (2 * L)⁻¹ * Real.cos φ := by
    ext φ; exact srbDensity_eq_srbNormConst_mul_cos L φ
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_neg_pi_div_two_to_pi_div_two,
    mul_inv_rev, inv_mul_cancel_right₀ two_ne_zero]

/-- Total probability normalization of `Dynamics.srbDensity` over the Poincaré collision space:
when $L = \sum_{i=0}^{d-1} \ell_i \ne 0$, integrating $\rho_{\mathrm{SRB}}(\varphi)$ over
$[-\pi/2, \pi/2]$ and $[0, \ell_i]$ summed across all $d$ scatterers equals $1$. -/
theorem sum_intervalIntegral_srbDensity {d : ℕ} {ℓ : Fin d → ℝ}
    (hL : scattererTotalPerimeter d ℓ ≠ 0) :
    ∑ i : Fin d,
        ∫ _r in (0 : ℝ)..(ℓ i),
          (∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
            srbDensity (scattererTotalPerimeter d ℓ) φ) = 1 := by
  simp only [intervalIntegral_srbDensity, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← Finset.sum_mul, ← scattererTotalPerimeter_apply, mul_inv_cancel₀ hL]

/-- For every smooth dispersing scatterer family, the integrated SRB measure over the Poincaré
collision space has unit total mass. -/
theorem IsSmoothDispersingScattererFamily.sum_intervalIntegral_srbDensity {d : ℕ} {ℓ : Fin d → ℝ}
    {K K' : Fin d → ℝ → ℝ} {Kmin Kmax Emax : ℝ}
    (h : IsSmoothDispersingScattererFamily d ℓ K K' Kmin Kmax Emax) :
    ∑ i : Fin d,
        ∫ _r in (0 : ℝ)..(ℓ i),
          (∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
            srbDensity (scattererTotalPerimeter d ℓ) φ) = 1 :=
  Dynamics.sum_intervalIntegral_srbDensity h.scattererTotalPerimeter_pos.ne'

end PoincareDerivativeAndSRBMeasure

end Dynamics
