module

public import PaperLib.Dynamics.Billiard.CollisionDifferential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Asymmetric Lemon and Petal Billiard Tables

This module formalizes the Cartesian geometry, collision phase spaces, involutive symmetries, and
branch-cut-free analytic ray-exit billiard maps for asymmetric lemon billiard tables (intersections
of two circular disks of unequal radii $0 < r < R$) and their flat-wall petal-table limits, with
all results proved under standard Lean axioms.

## Main declarations

- `Dynamics.LemonParams`, `Dynamics.LemonParams.ς`, `Dynamics.LemonParams.centerDist`: parameter
  bundle $(r, R, \zeta)$ with $0 < r < R$ and $0 < \zeta < \pi / 2$, large-arc half-angle, and
  center separation.
- `Dynamics.LemonParams.gammaSmall`, `Dynamics.LemonParams.gammaLarge`,
  `Dynamics.LemonParams.flatWall`, `Dynamics.billiardVel`, `Dynamics.LemonParams.lemonTable`,
  `Dynamics.LemonParams.petalTable`: boundary parameterizations, unit velocities, and table sets.
- `Dynamics.LemonPhase`, `Dynamics.PetalPhase`, `Dynamics.LemonPhase.symI`,
  `Dynamics.LemonPhase.symJ`, `Dynamics.PetalPhase.symI`: phase spaces, involutive symmetries,
  and component sets.
- `Dynamics.billiardExitTimeCircle`, `Dynamics.billiardCircleAngleSmall`,
  `Dynamics.billiardCircleAngleLarge`, `Dynamics.billiardReflAngle`,
  `Dynamics.LemonParams.flightTime`, `Dynamics.LemonParams.billiardMap`,
  `Dynamics.LemonParams.billiardMapInv`, `Dynamics.LemonParams.petalMap`,
  `Dynamics.LemonParams.petalMapInv`: exact ray-exit billiard maps and inverses.
- `Dynamics.LemonParams.exitTimeSmall_gammaSmall`, `Dynamics.LemonParams.exitTimeLarge_gammaLarge`,
  `Dynamics.LemonParams.gammaSmall_add_flight`, `Dynamics.LemonParams.gammaLarge_add_flight`,
  `Dynamics.LemonParams.billiardMap_small_shear`,
  `Dynamics.LemonParams.billiardMap_small_shear_wrap`, `Dynamics.sampleLemonParams`: chord-flight
  identities, circular shear formulas on the small arc, and a non-vacuity witness.
-/

@[expose] public section

namespace Dynamics

/-! ### Geometric parameters and Cartesian table -/

section LemonGeometry

/-- Geometric parameters $(r, R, \zeta)$ of an asymmetric lemon billiard table with $0 < r < R$
and small-circle cut half-angle $\zeta \in (0, \pi / 2)$. -/
structure LemonParams where
  /-- Radius of the smaller circular disk. -/
  r : ℝ
  /-- Radius of the larger circular disk. -/
  R : ℝ
  /-- Half-angle on the smaller circle cut out by the intersection chord. -/
  ζ : ℝ
  /-- Positivity of the smaller radius. -/
  hr : 0 < r
  /-- Strict asymmetry between the two disk radii. -/
  hR : r < R
  /-- Positivity of the small-circle cut half-angle. -/
  hζ_pos : 0 < ζ
  /-- Upper bound placing the intersection chord in the lower semicircle. -/
  hζ_lt : ζ < Real.pi / 2

/-- Positivity of the larger radius $R$. -/
lemma LemonParams.R_pos (p : LemonParams) : 0 < p.R := p.hr.trans p.hR

/-- Positivity of $\sin \zeta$. -/
lemma LemonParams.sin_ζ_pos (p : LemonParams) : 0 < Real.sin p.ζ :=
  Real.sin_pos_of_pos_of_lt_pi p.hζ_pos (by linarith [p.hζ_lt, Real.pi_pos])

/-- Positivity of $\cos \zeta$. -/
lemma LemonParams.cos_ζ_pos (p : LemonParams) : 0 < Real.cos p.ζ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [p.hζ_pos, Real.pi_pos], p.hζ_lt⟩

/-- Half-angle $\varsigma = \arcsin((r / R) \sin \zeta)$ subtended by the chord on the large
circle. -/
noncomputable def LemonParams.ς (p : LemonParams) : ℝ :=
  Real.arcsin ((p.r / p.R) * Real.sin p.ζ)

private lemma LemonParams.r_div_R_mul_sin_ζ_pos (p : LemonParams) :
    0 < (p.r / p.R) * Real.sin p.ζ :=
  mul_pos (div_pos p.hr p.R_pos) p.sin_ζ_pos

private lemma LemonParams.r_div_R_mul_sin_ζ_lt_sin_ζ (p : LemonParams) :
    (p.r / p.R) * Real.sin p.ζ < Real.sin p.ζ := by
  have hlt : p.r / p.R < 1 := (div_lt_one p.R_pos).2 p.hR
  nlinarith [p.sin_ζ_pos]

private lemma LemonParams.r_div_R_mul_sin_ζ_lt_one (p : LemonParams) :
    (p.r / p.R) * Real.sin p.ζ < 1 := by
  have hsin_lt : Real.sin p.ζ < 1 := lt_of_le_of_ne (Real.sin_le_one p.ζ) fun h => by
    have hsq := Real.sin_sq_add_cos_sq p.ζ
    nlinarith [p.cos_ζ_pos]
  exact p.r_div_R_mul_sin_ζ_lt_sin_ζ.trans hsin_lt

/-- The large-arc half-angle $\varsigma$ is strictly positive. -/
theorem LemonParams.ς_pos (p : LemonParams) : 0 < p.ς := by
  unfold LemonParams.ς
  rw [← Real.arcsin_zero]
  exact Real.arcsin_lt_arcsin (by norm_num) p.r_div_R_mul_sin_ζ_pos
    p.r_div_R_mul_sin_ζ_lt_one.le

/-- The large-arc half-angle satisfies $\varsigma < \zeta$. -/
theorem LemonParams.ς_lt_ζ (p : LemonParams) : p.ς < p.ζ := by
  unfold LemonParams.ς
  calc
    Real.arcsin ((p.r / p.R) * Real.sin p.ζ) < Real.arcsin (Real.sin p.ζ) :=
      Real.arcsin_lt_arcsin (by linarith [p.r_div_R_mul_sin_ζ_pos])
        p.r_div_R_mul_sin_ζ_lt_sin_ζ (Real.sin_le_one p.ζ)
    _ = p.ζ := Real.arcsin_sin (by linarith [p.hζ_pos, Real.pi_pos]) p.hζ_lt.le

/-- The large-arc half-angle satisfies $\varsigma < \pi / 2$. -/
theorem LemonParams.ς_lt_pi_div_two (p : LemonParams) : p.ς < Real.pi / 2 :=
  p.ς_lt_ζ.trans p.hζ_lt

/-- Chord-matching identity $R \sin \varsigma = r \sin \zeta$. -/
theorem LemonParams.R_mul_sin_ς (p : LemonParams) : p.R * Real.sin p.ς = p.r * Real.sin p.ζ := by
  unfold LemonParams.ς
  rw [Real.sin_arcsin (by linarith [p.r_div_R_mul_sin_ζ_pos]) p.r_div_R_mul_sin_ζ_lt_one.le]
  field_simp [p.R_pos.ne']

/-- Positivity of $\cos \varsigma$. -/
theorem LemonParams.cos_ς_pos (p : LemonParams) : 0 < Real.cos p.ς :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [p.ς_pos, Real.pi_pos], p.ς_lt_pi_div_two⟩

/-- Vertical separation $b = R \cos \varsigma - r \cos \zeta$ between the two disk centers. -/
noncomputable def LemonParams.centerDist (p : LemonParams) : ℝ :=
  p.R * Real.cos p.ς - p.r * Real.cos p.ζ

/-- The center separation $b$ is strictly positive. -/
theorem LemonParams.centerDist_pos (p : LemonParams) : 0 < p.centerDist := by
  unfold LemonParams.centerDist
  have hcos_lt : Real.cos p.ζ < Real.cos p.ς :=
    Real.strictAntiOn_cos ⟨p.ς_pos.le, by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩
      ⟨p.hζ_pos.le, by linarith [p.hζ_lt, Real.pi_pos]⟩ p.ς_lt_ζ
  have h1 : p.r * Real.cos p.ζ < p.r * Real.cos p.ς := mul_lt_mul_of_pos_left hcos_lt p.hr
  have h2 : p.r * Real.cos p.ς < p.R * Real.cos p.ς := mul_lt_mul_of_pos_right p.hR p.cos_ς_pos
  linarith

/-- Law-of-cosines identity $b^2 + r^2 + 2 b r \cos \zeta = R^2$. -/
theorem LemonParams.centerDist_sq_add (p : LemonParams) :
    p.centerDist ^ 2 + p.r ^ 2 + 2 * p.centerDist * p.r * Real.cos p.ζ = p.R ^ 2 := by
  unfold LemonParams.centerDist
  have h1 : (p.R * Real.sin p.ς) ^ 2 = (p.r * Real.sin p.ζ) ^ 2 := congrArg (· ^ 2) p.R_mul_sin_ς
  have h2 : p.R ^ 2 * (Real.sin p.ς ^ 2 + Real.cos p.ς ^ 2) = p.R ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  have h3 : p.r ^ 2 * (Real.sin p.ζ ^ 2 + Real.cos p.ζ ^ 2) = p.r ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  linarith

/-- Center $(0, 0)$ of the smaller circular disk. -/
def LemonParams.centerSmall (_ : LemonParams) : ℝ × ℝ := (0, 0)

/-- Center $(0, b)$ of the larger circular disk. -/
noncomputable def LemonParams.centerLarge (p : LemonParams) : ℝ × ℝ := (0, p.centerDist)

/-- Left corner $A = (-r \sin \zeta, -r \cos \zeta)$ of the lemon table. -/
noncomputable def LemonParams.cornerA (p : LemonParams) : ℝ × ℝ :=
  (-p.r * Real.sin p.ζ, -p.r * Real.cos p.ζ)

/-- Right corner $B = (r \sin \zeta, -r \cos \zeta)$ of the lemon table. -/
noncomputable def LemonParams.cornerB (p : LemonParams) : ℝ × ℝ :=
  (p.r * Real.sin p.ζ, -p.r * Real.cos p.ζ)

/-- Counterclockwise parameterization $\gamma_r(\varphi) = (r \sin \varphi, -r \cos \varphi)$ of
the smaller circle. -/
noncomputable def LemonParams.gammaSmall (p : LemonParams) (φ : ℝ) : ℝ × ℝ :=
  (p.r * Real.sin φ, -p.r * Real.cos φ)

/-- Counterclockwise parameterization $\gamma_R(\Phi) = (R \sin \Phi, b - R \cos \Phi)$ of the
larger circle. -/
noncomputable def LemonParams.gammaLarge (p : LemonParams) (Φ : ℝ) : ℝ × ℝ :=
  (p.R * Real.sin Φ, p.centerDist - p.R * Real.cos Φ)

/-- Horizontal parameterization $(s, -r \cos \zeta)$ of the flat chord wall. -/
noncomputable def LemonParams.flatWall (p : LemonParams) (s : ℝ) : ℝ × ℝ :=
  (s, -p.r * Real.cos p.ζ)

/-- Unit velocity $(\cos(\alpha + \theta), \sin(\alpha + \theta))$ at tangent angle $\alpha$ and
collision angle $\theta$. -/
noncomputable def billiardVel (α θ : ℝ) : ℝ × ℝ :=
  (Real.cos (α + θ), Real.sin (α + θ))

/-- Coordinate formula for `Dynamics.billiardVel`. -/
@[simp, grind =]
lemma billiardVel_apply (α θ : ℝ) :
    billiardVel α θ = (Real.cos (α + θ), Real.sin (α + θ)) := rfl

/-- Points on the small-circle parameterization have squared Euclidean norm $r^2$. -/
theorem LemonParams.planarNormSq_gammaSmall (p : LemonParams) (φ : ℝ) :
    planarNormSq (p.gammaSmall φ) = p.r ^ 2 := by
  simp only [planarNormSq_apply, LemonParams.gammaSmall]
  linear_combination p.r ^ 2 * Real.sin_sq_add_cos_sq φ

/-- Points on the large-circle parameterization lie at squared distance $R^2$ from $(0, b)$. -/
theorem LemonParams.planarNormSq_gammaLarge_sub_centerLarge (p : LemonParams) (Φ : ℝ) :
    planarNormSq ((p.gammaLarge Φ).1, (p.gammaLarge Φ).2 - p.centerDist) = p.R ^ 2 := by
  simp only [planarNormSq_apply, LemonParams.gammaLarge]
  linear_combination p.R ^ 2 * Real.sin_sq_add_cos_sq Φ

/-- The small-circle arc starts at the right corner $B$ at $\varphi = \zeta$. -/
@[simp]
theorem LemonParams.gammaSmall_ζ (p : LemonParams) : p.gammaSmall p.ζ = p.cornerB := rfl

/-- The small-circle arc ends at the left corner $A$ at $\varphi = 2 \pi - \zeta$. -/
@[simp]
theorem LemonParams.gammaSmall_two_pi_sub_ζ (p : LemonParams) :
    p.gammaSmall (2 * Real.pi - p.ζ) = p.cornerA := by
  simp only [LemonParams.gammaSmall, LemonParams.cornerA, Real.sin_two_pi_sub,
    Real.cos_two_pi_sub, mul_neg, neg_mul]

/-- The large-circle arc meets the right corner $B$ at $\Phi = \varsigma$. -/
@[simp]
theorem LemonParams.gammaLarge_ς (p : LemonParams) : p.gammaLarge p.ς = p.cornerB := by
  ext
  · simpa [LemonParams.gammaLarge, LemonParams.cornerB] using p.R_mul_sin_ς
  · simp [LemonParams.gammaLarge, LemonParams.centerDist, LemonParams.cornerB]

/-- The large-circle arc meets the left corner $A$ at $\Phi = -\varsigma$. -/
@[simp]
theorem LemonParams.gammaLarge_neg_ς (p : LemonParams) : p.gammaLarge (-p.ς) = p.cornerA := by
  ext
  · simp only [LemonParams.gammaLarge, LemonParams.cornerA, Real.sin_neg, mul_neg, neg_mul]
    linarith [p.R_mul_sin_ς]
  · simp [LemonParams.gammaLarge, LemonParams.centerDist, LemonParams.cornerA, Real.cos_neg]

/-- The flat chord wall meets the right corner $B$ at $s = r \sin \zeta$. -/
@[simp]
theorem LemonParams.flatWall_pos_end (p : LemonParams) :
    p.flatWall (p.r * Real.sin p.ζ) = p.cornerB := rfl

/-- The flat chord wall meets the left corner $A$ at $s = -r \sin \zeta$. -/
@[simp]
theorem LemonParams.flatWall_neg_end (p : LemonParams) :
    p.flatWall (-p.r * Real.sin p.ζ) = p.cornerA := rfl

/-- Every velocity vector `Dynamics.billiardVel α θ` has unit Euclidean norm. -/
theorem planarNormSq_billiardVel (α θ : ℝ) : planarNormSq (billiardVel α θ) = 1 := by
  simp only [planarNormSq_apply, billiardVel_apply]
  linarith [Real.sin_sq_add_cos_sq (α + θ)]

/-- Exact squared distance from $\gamma_r(\psi)$ to the large disk center $(0, b)$. -/
theorem LemonParams.planarNormSq_gammaSmall_sub_centerLarge (p : LemonParams) (ψ : ℝ) :
    planarNormSq ((p.gammaSmall ψ).1, (p.gammaSmall ψ).2 - p.centerDist) =
      p.R ^ 2 + 2 * p.centerDist * p.r * (Real.cos ψ - Real.cos p.ζ) := by
  simp only [planarNormSq_apply, LemonParams.gammaSmall]
  linear_combination p.r ^ 2 * Real.sin_sq_add_cos_sq ψ + p.centerDist_sq_add

/-- The asymmetric lemon billiard table $Q = \overline{B}_r(0, 0) \cap \overline{B}_R(0, b)$. -/
def LemonParams.lemonTable (p : LemonParams) : Set (ℝ × ℝ) :=
  {q | planarNormSq q ≤ p.r ^ 2 ∧ planarNormSq (q.1, q.2 - p.centerDist) ≤ p.R ^ 2}

/-- The flat-wall petal billiard table $\{q \in \overline{B}_r(0, 0) : q_2 \ge -r \cos \zeta\}$. -/
def LemonParams.petalTable (p : LemonParams) : Set (ℝ × ℝ) :=
  {q | planarNormSq q ≤ p.r ^ 2 ∧ -p.r * Real.cos p.ζ ≤ q.2}

private lemma LemonParams.cos_le_cos_ζ_of_mem_Icc (p : LemonParams) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ)) : Real.cos ψ ≤ Real.cos p.ζ := by
  by_cases hle : ψ ≤ Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn ⟨p.hζ_pos.le, by linarith [p.hζ_lt, Real.pi_pos]⟩
      ⟨by linarith [p.hζ_pos, hψ.1], hle⟩ hψ.1
  · push Not at hle
    rw [← Real.cos_two_pi_sub ψ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨p.hζ_pos.le, by linarith [p.hζ_lt, Real.pi_pos]⟩
      ⟨by linarith [p.hζ_pos, hψ.2], by linarith⟩ (by linarith [hψ.2])

/-- Every small-circle point $\gamma_r(\psi)$ with $\psi \in [\zeta, 2 \pi - \zeta]$ lies in
`lemonTable`. -/
theorem LemonParams.gammaSmall_mem_lemonTable (p : LemonParams) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ)) : p.gammaSmall ψ ∈ p.lemonTable := by
  refine ⟨by rw [p.planarNormSq_gammaSmall], ?_⟩
  rw [p.planarNormSq_gammaSmall_sub_centerLarge]
  have hcos := p.cos_le_cos_ζ_of_mem_Icc hψ
  have hpos : 0 < 2 * p.centerDist * p.r := mul_pos (mul_pos two_pos p.centerDist_pos) p.hr
  nlinarith

/-- The right corner $B$ lies in `lemonTable`. -/
theorem LemonParams.cornerB_mem_lemonTable (p : LemonParams) : p.cornerB ∈ p.lemonTable := by
  rw [← p.gammaSmall_ζ]
  exact p.gammaSmall_mem_lemonTable ⟨le_rfl, by linarith [p.hζ_lt, Real.pi_pos]⟩

/-- The left corner $A$ lies in `lemonTable`. -/
theorem LemonParams.cornerA_mem_lemonTable (p : LemonParams) : p.cornerA ∈ p.lemonTable := by
  rw [← p.gammaSmall_two_pi_sub_ζ]
  exact p.gammaSmall_mem_lemonTable ⟨by linarith [p.hζ_lt, Real.pi_pos], le_rfl⟩

/-- The right corner $B$ lies in `petalTable`. -/
theorem LemonParams.cornerB_mem_petalTable (p : LemonParams) : p.cornerB ∈ p.petalTable :=
  ⟨by rw [← p.gammaSmall_ζ, p.planarNormSq_gammaSmall], le_rfl⟩

/-- The left corner $A$ lies in `petalTable`. -/
theorem LemonParams.cornerA_mem_petalTable (p : LemonParams) : p.cornerA ∈ p.petalTable :=
  ⟨by rw [← p.gammaSmall_two_pi_sub_ζ, p.planarNormSq_gammaSmall], le_rfl⟩

end LemonGeometry

/-! ### Phase spaces and involutive symmetries -/

section PhaseSpaces

/-- Collision phase space for the asymmetric lemon billiard. -/
inductive LemonPhase where
  /-- Collision on the small arc $\Gamma_r$ at arc angle $\varphi$ and reflection angle $\theta$. -/
  | small (φ θ : ℝ)
  /-- Collision on the large arc $\Gamma_R$ at arc angle $\Phi$ and reflection angle $\theta$. -/
  | large (Φ θ : ℝ)

/-- Collision phase space for the flat-wall petal billiard. -/
inductive PetalPhase where
  /-- Collision on the small arc $\Gamma_r$ at arc angle $\varphi$ and reflection angle $\theta$. -/
  | small (φ θ : ℝ)
  /-- Collision on the flat chord wall at horizontal position $s$ and angle $\theta$. -/
  | flat (s θ : ℝ)

/-- Time-reversal involution $I : (\alpha, \theta) \mapsto (\alpha, \pi - \theta)$ on
`Dynamics.LemonPhase`. -/
noncomputable def LemonPhase.symI : LemonPhase → LemonPhase
  | .small φ θ => .small φ (Real.pi - θ)
  | .large Φ θ => .large Φ (Real.pi - θ)

/-- Reflection involution $J$ on `Dynamics.LemonPhase`. -/
noncomputable def LemonPhase.symJ : LemonPhase → LemonPhase
  | .small φ θ => .small (2 * Real.pi - φ) θ
  | .large Φ θ => .large (-Φ) θ

/-- Time-reversal involution on `Dynamics.PetalPhase`. -/
noncomputable def PetalPhase.symI : PetalPhase → PetalPhase
  | .small φ θ => .small φ (Real.pi - θ)
  | .flat s θ => .flat s (Real.pi - θ)

/-- `Dynamics.LemonPhase.symI` is an involution. -/
theorem LemonPhase.symI_involutive : Function.Involutive LemonPhase.symI := fun x => by
  cases x <;> simp [LemonPhase.symI]

/-- Simplification rule for double application of `Dynamics.LemonPhase.symI`. -/
@[simp]
lemma LemonPhase.symI_symI (x : LemonPhase) : x.symI.symI = x := LemonPhase.symI_involutive x

/-- `Dynamics.LemonPhase.symJ` is an involution. -/
theorem LemonPhase.symJ_involutive : Function.Involutive LemonPhase.symJ := fun x => by
  cases x <;> simp [LemonPhase.symJ]

/-- Simplification rule for double application of `Dynamics.LemonPhase.symJ`. -/
@[simp]
lemma LemonPhase.symJ_symJ (x : LemonPhase) : x.symJ.symJ = x := LemonPhase.symJ_involutive x

/-- The involutions `symI` and `symJ` commute on `Dynamics.LemonPhase`. -/
theorem LemonPhase.symI_symJ_comm (x : LemonPhase) : x.symI.symJ = x.symJ.symI := by
  cases x <;> simp [LemonPhase.symI, LemonPhase.symJ]

/-- `Dynamics.PetalPhase.symI` is an involution. -/
theorem PetalPhase.symI_involutive : Function.Involutive PetalPhase.symI := fun x => by
  cases x <;> simp [PetalPhase.symI]

/-- Simplification rule for double application of `Dynamics.PetalPhase.symI`. -/
@[simp]
lemma PetalPhase.symI_symI (x : PetalPhase) : x.symI.symI = x := PetalPhase.symI_involutive x

/-- Cartesian collision position on the lemon boundary. -/
noncomputable def LemonParams.pos (p : LemonParams) : LemonPhase → ℝ × ℝ
  | .small φ _ => p.gammaSmall φ
  | .large Φ _ => p.gammaLarge Φ

/-- Unit outgoing billiard velocity for a lemon phase point. -/
noncomputable def LemonParams.vel (_ : LemonParams) : LemonPhase → ℝ × ℝ
  | .small φ θ => billiardVel φ θ
  | .large Φ θ => billiardVel Φ θ

/-- Cartesian collision position on the petal boundary. -/
noncomputable def LemonParams.petalPos (p : LemonParams) : PetalPhase → ℝ × ℝ
  | .small φ _ => p.gammaSmall φ
  | .flat s _ => p.flatWall s

/-- Unit outgoing billiard velocity for a petal phase point. -/
noncomputable def LemonParams.petalVel (_ : LemonParams) : PetalPhase → ℝ × ℝ
  | .small φ θ => billiardVel φ θ
  | .flat _ θ => (Real.cos θ, Real.sin θ)

/-- Closed small-arc component $M_r = [\zeta, 2 \pi - \zeta] \times [0, \pi]$. -/
def LemonParams.smallComponent (p : LemonParams) : Set LemonPhase :=
  {x | match x with
    | .small φ θ => φ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Icc 0 Real.pi
    | .large _ _ => False}

/-- Closed large-arc component $M_R = [-\varsigma, \varsigma] \times [0, \pi]$. -/
def LemonParams.largeComponent (p : LemonParams) : Set LemonPhase :=
  {x | match x with
    | .small _ _ => False
    | .large Φ θ => Φ ∈ Set.Icc (-p.ς) p.ς ∧ θ ∈ Set.Icc 0 Real.pi}

/-- Total closed collision phase space $M = M_r \cup M_R$ of the lemon billiard. -/
def LemonParams.phaseSpace (p : LemonParams) : Set LemonPhase :=
  p.smallComponent ∪ p.largeComponent

/-- Open interior $\mathrm{int}\,M_r = (\zeta, 2 \pi - \zeta) \times (0, \pi)$. -/
def LemonParams.smallComponentInt (p : LemonParams) : Set LemonPhase :=
  {x | match x with
    | .small φ θ => φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi
    | .large _ _ => False}

/-- Open interior $\mathrm{int}\,M_R = (-\varsigma, \varsigma) \times (0, \pi)$. -/
def LemonParams.largeComponentInt (p : LemonParams) : Set LemonPhase :=
  {x | match x with
    | .small _ _ => False
    | .large Φ θ => Φ ∈ Set.Ioo (-p.ς) p.ς ∧ θ ∈ Set.Ioo 0 Real.pi}

/-- Singular boundary $\mathcal{S}_0 = M \setminus (\mathrm{int}\,M_r \cup \mathrm{int}\,M_R)$. -/
def LemonParams.phaseBoundary (p : LemonParams) : Set LemonPhase :=
  p.phaseSpace \ (p.smallComponentInt ∪ p.largeComponentInt)

/-- Closed flat-wall component $M_{\mathrm{f}} = [-r \sin \zeta, r \sin \zeta] \times [0, \pi]$. -/
def LemonParams.flatComponent (p : LemonParams) : Set PetalPhase :=
  {x | match x with
    | .small _ _ => False
    | .flat s θ => s ∈ Set.Icc (-p.r * Real.sin p.ζ) (p.r * Real.sin p.ζ) ∧
        θ ∈ Set.Icc 0 Real.pi}

/-- Open interior of the flat-wall component of the petal phase space. -/
def LemonParams.flatComponentInt (p : LemonParams) : Set PetalPhase :=
  {x | match x with
    | .small _ _ => False
    | .flat s θ => s ∈ Set.Ioo (-p.r * Real.sin p.ζ) (p.r * Real.sin p.ζ) ∧
        θ ∈ Set.Ioo 0 Real.pi}

/-- Closed small-arc component of the petal phase space. -/
def LemonParams.petalSmallComponent (p : LemonParams) : Set PetalPhase :=
  {x | match x with
    | .small φ θ => φ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Icc 0 Real.pi
    | .flat _ _ => False}

/-- Open interior of the small-arc component of the petal phase space. -/
def LemonParams.petalSmallComponentInt (p : LemonParams) : Set PetalPhase :=
  {x | match x with
    | .small φ θ => φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi
    | .flat _ _ => False}

/-- Total closed collision phase space of the petal billiard. -/
def LemonParams.petalPhaseSpace (p : LemonParams) : Set PetalPhase :=
  p.petalSmallComponent ∪ p.flatComponent

/-- Time reversal `symI` preserves `smallComponent`. -/
theorem LemonParams.symI_mem_smallComponent_iff (p : LemonParams) (x : LemonPhase) :
    x.symI ∈ p.smallComponent ↔ x ∈ p.smallComponent := by
  cases x with
  | small φ θ =>
    simp only [LemonPhase.symI, LemonParams.smallComponent, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩,
      fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩⟩
  | large Φ θ => simp [LemonPhase.symI, LemonParams.smallComponent]

/-- Time reversal `symI` preserves `largeComponent`. -/
theorem LemonParams.symI_mem_largeComponent_iff (p : LemonParams) (x : LemonPhase) :
    x.symI ∈ p.largeComponent ↔ x ∈ p.largeComponent := by
  cases x with
  | small φ θ => simp [LemonPhase.symI, LemonParams.largeComponent]
  | large Φ θ =>
    simp only [LemonPhase.symI, LemonParams.largeComponent, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩,
      fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩⟩

/-- Time reversal `symI` preserves `smallComponentInt`. -/
theorem LemonParams.symI_mem_smallComponentInt_iff (p : LemonParams) (x : LemonPhase) :
    x.symI ∈ p.smallComponentInt ↔ x ∈ p.smallComponentInt := by
  cases x with
  | small φ θ =>
    simp only [LemonPhase.symI, LemonParams.smallComponentInt, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩,
      fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩⟩
  | large Φ θ => simp [LemonPhase.symI, LemonParams.smallComponentInt]

/-- Time reversal `symI` preserves `largeComponentInt`. -/
theorem LemonParams.symI_mem_largeComponentInt_iff (p : LemonParams) (x : LemonPhase) :
    x.symI ∈ p.largeComponentInt ↔ x ∈ p.largeComponentInt := by
  cases x with
  | small φ θ => simp [LemonPhase.symI, LemonParams.largeComponentInt]
  | large Φ θ =>
    simp only [LemonPhase.symI, LemonParams.largeComponentInt, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩,
      fun ⟨h, a, b⟩ => ⟨h, by linarith, by linarith⟩⟩

/-- Time reversal `symI` preserves `phaseSpace`. -/
theorem LemonParams.symI_mem_phaseSpace_iff (p : LemonParams) (x : LemonPhase) :
    x.symI ∈ p.phaseSpace ↔ x ∈ p.phaseSpace := by
  simp only [LemonParams.phaseSpace, Set.mem_union, p.symI_mem_smallComponent_iff,
    p.symI_mem_largeComponent_iff]

/-- Reflection `symJ` preserves `smallComponent`. -/
theorem LemonParams.symJ_mem_smallComponent_iff (p : LemonParams) (x : LemonPhase) :
    x.symJ ∈ p.smallComponent ↔ x ∈ p.smallComponent := by
  cases x with
  | small φ θ =>
    simp only [LemonPhase.symJ, LemonParams.smallComponent, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩,
      fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩⟩
  | large Φ θ => simp [LemonPhase.symJ, LemonParams.smallComponent]

/-- Reflection `symJ` preserves `largeComponent`. -/
theorem LemonParams.symJ_mem_largeComponent_iff (p : LemonParams) (x : LemonPhase) :
    x.symJ ∈ p.largeComponent ↔ x ∈ p.largeComponent := by
  cases x with
  | small φ θ => simp [LemonPhase.symJ, LemonParams.largeComponent]
  | large Φ θ =>
    simp only [LemonPhase.symJ, LemonParams.largeComponent, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩,
      fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩⟩

/-- Reflection `symJ` preserves `smallComponentInt`. -/
theorem LemonParams.symJ_mem_smallComponentInt_iff (p : LemonParams) (x : LemonPhase) :
    x.symJ ∈ p.smallComponentInt ↔ x ∈ p.smallComponentInt := by
  cases x with
  | small φ θ =>
    simp only [LemonPhase.symJ, LemonParams.smallComponentInt, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩,
      fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩⟩
  | large Φ θ => simp [LemonPhase.symJ, LemonParams.smallComponentInt]

/-- Reflection `symJ` preserves `largeComponentInt`. -/
theorem LemonParams.symJ_mem_largeComponentInt_iff (p : LemonParams) (x : LemonPhase) :
    x.symJ ∈ p.largeComponentInt ↔ x ∈ p.largeComponentInt := by
  cases x with
  | small φ θ => simp [LemonPhase.symJ, LemonParams.largeComponentInt]
  | large Φ θ =>
    simp only [LemonPhase.symJ, LemonParams.largeComponentInt, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩,
      fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by linarith, by linarith⟩, h⟩⟩

/-- Reflection `symJ` preserves `phaseSpace`. -/
theorem LemonParams.symJ_preserves_phaseSpace (p : LemonParams) (x : LemonPhase) :
    x.symJ ∈ p.phaseSpace ↔ x ∈ p.phaseSpace := by
  simp only [LemonParams.phaseSpace, Set.mem_union, p.symJ_mem_smallComponent_iff,
    p.symJ_mem_largeComponent_iff]

end PhaseSpaces

/-! ### Analytic ray-exit billiard maps -/

section BilliardMaps

/-- Forward ray-exit time $t = -\langle w, v \rangle + \sqrt{\langle w, v \rangle^2 + \rho^2 -
\|w\|^2}$ from $q$ along unit velocity $v$ to the circle of center `center` and radius `rad`. -/
noncomputable def billiardExitTimeCircle (center : ℝ × ℝ) (rad : ℝ) (q v : ℝ × ℝ) : ℝ :=
  let w := (q.1 - center.1, q.2 - center.2)
  (-planarDot w v) + Real.sqrt (planarDot w v ^ 2 + rad ^ 2 - planarNormSq w)

/-- Branch-cut-free angle recovery $\pi + \arg(q_2 - i q_1)$ on the small circle. -/
noncomputable def billiardCircleAngleSmall (q : ℝ × ℝ) : ℝ :=
  Real.pi + Complex.arg ⟨q.2, -q.1⟩

/-- Branch-cut-free angle recovery $\arctan(q_1 / (b - q_2))$ on the large circle. -/
noncomputable def billiardCircleAngleLarge (centerY : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.arctan (q.1 / (centerY - q.2))

/-- Post-collision reflection angle $\arccos(v_1 \cos \alpha + v_2 \sin \alpha) \in [0, \pi]$. -/
noncomputable def billiardReflAngle (α : ℝ) (v : ℝ × ℝ) : ℝ :=
  Real.arccos (v.1 * Real.cos α + v.2 * Real.sin α)

/-- Exact inversion of `Dynamics.billiardCircleAngleSmall` on $(0, 2 \pi)$. -/
theorem billiardCircleAngleSmall_gamma {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ)
    (hφ2π : φ < 2 * Real.pi) :
    billiardCircleAngleSmall (r * Real.sin φ, -r * Real.cos φ) = φ := by
  unfold billiardCircleAngleSmall
  have hz : (⟨-r * Real.cos φ, -(r * Real.sin φ)⟩ : ℂ) =
      (r : ℂ) * Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub_pi, Real.sin_sub_pi]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [hz, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
  ring

/-- Exact inversion of `Dynamics.billiardCircleAngleSmall` along `LemonParams.gammaSmall`. -/
theorem LemonParams.billiardCircleAngleSmall_gammaSmall (p : LemonParams) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ2π : φ < 2 * Real.pi) :
    billiardCircleAngleSmall (p.gammaSmall φ) = φ :=
  billiardCircleAngleSmall_gamma p.hr hφ0 hφ2π

/-- Exact inversion of `Dynamics.billiardCircleAngleLarge` on $(-\pi / 2, \pi / 2)$. -/
theorem billiardCircleAngleLarge_gamma {R b Φ : ℝ} (hR : 0 < R)
    (hΦ1 : -(Real.pi / 2) < Φ) (hΦ2 : Φ < Real.pi / 2) :
    billiardCircleAngleLarge b (R * Real.sin Φ, b - R * Real.cos Φ) = Φ := by
  unfold billiardCircleAngleLarge
  have hcos : 0 < Real.cos Φ := Real.cos_pos_of_mem_Ioo ⟨hΦ1, hΦ2⟩
  have hratio : R * Real.sin Φ / (b - (b - R * Real.cos Φ)) = Real.tan Φ := by
    rw [sub_sub_cancel, Real.tan_eq_sin_div_cos]
    field_simp [hR.ne', hcos.ne']
  rw [hratio, Real.arctan_tan hΦ1 hΦ2]

/-- Exact inversion of `Dynamics.billiardCircleAngleLarge` along `LemonParams.gammaLarge`. -/
theorem LemonParams.billiardCircleAngleLarge_gammaLarge (p : LemonParams) {Φ : ℝ}
    (hΦ1 : -(Real.pi / 2) < Φ) (hΦ2 : Φ < Real.pi / 2) :
    billiardCircleAngleLarge p.centerDist (p.gammaLarge Φ) = Φ :=
  billiardCircleAngleLarge_gamma p.R_pos hΦ1 hΦ2

/-- Circular elastic reflection preserves the collision angle $\theta \in [0, \pi]$. -/
theorem billiardReflAngle_billiardVel (φ θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    billiardReflAngle (φ + 2 * θ) (billiardVel φ θ) = θ := by
  unfold billiardReflAngle billiardVel
  have hsub := Real.cos_sub (φ + 2 * θ) (φ + θ)
  have harg : (φ + 2 * θ) - (φ + θ) = θ := by ring
  rw [harg] at hsub
  have hdot : Real.cos (φ + θ) * Real.cos (φ + 2 * θ) +
      Real.sin (φ + θ) * Real.sin (φ + 2 * θ) = Real.cos θ := by linarith
  rw [hdot, Real.arccos_cos hθ.1 hθ.2]

/-- Periodic ($2 \pi$-shifted) version of `Dynamics.billiardReflAngle_billiardVel`. -/
theorem billiardReflAngle_billiardVel_sub_two_pi (φ θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    billiardReflAngle (φ + 2 * θ - 2 * Real.pi) (billiardVel φ θ) = θ := by
  unfold billiardReflAngle
  rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  exact billiardReflAngle_billiardVel φ θ hθ

/-- Forward ray-exit time to the small circle $\partial B_r(0, 0)$. -/
noncomputable def LemonParams.exitTimeSmall (p : LemonParams) (q v : ℝ × ℝ) : ℝ :=
  billiardExitTimeCircle (0, 0) p.r q v

/-- Forward ray-exit time to the large circle $\partial B_R(0, b)$. -/
noncomputable def LemonParams.exitTimeLarge (p : LemonParams) (q v : ℝ × ℝ) : ℝ :=
  billiardExitTimeCircle (0, p.centerDist) p.R q v

/-- Flight time $\tau(x) = \min(t_r(q, v), t_R(q, v))$ to the next lemon boundary collision. -/
noncomputable def LemonParams.flightTime (p : LemonParams) (x : LemonPhase) : ℝ :=
  min (p.exitTimeSmall (p.pos x) (p.vel x)) (p.exitTimeLarge (p.pos x) (p.vel x))

/-- Exact analytic billiard collision map on the asymmetric lemon table. -/
noncomputable def LemonParams.billiardMap (p : LemonParams) (x : LemonPhase) : LemonPhase :=
  let q := p.pos x
  let v := p.vel x
  let tS := p.exitTimeSmall q v
  let tL := p.exitTimeLarge q v
  if tS ≤ tL then
    let q' := (q.1 + tS * v.1, q.2 + tS * v.2)
    let φ' := billiardCircleAngleSmall q'
    .small φ' (billiardReflAngle φ' v)
  else
    let q' := (q.1 + tL * v.1, q.2 + tL * v.2)
    let Φ' := billiardCircleAngleLarge p.centerDist q'
    .large Φ' (billiardReflAngle Φ' v)

/-- Time-reversed inverse billiard map $T^{-1} = I \circ T \circ I$ on the lemon table. -/
noncomputable def LemonParams.billiardMapInv (p : LemonParams) (x : LemonPhase) : LemonPhase :=
  (p.billiardMap x.symI).symI

/-- Exact analytic billiard collision map on the flat-wall petal table. -/
noncomputable def LemonParams.petalMap (p : LemonParams) (x : PetalPhase) : PetalPhase :=
  match x with
  | .small φ θ =>
    let q := p.gammaSmall φ
    let v := billiardVel φ θ
    let tS := p.exitTimeSmall q v
    let qS := (q.1 + tS * v.1, q.2 + tS * v.2)
    if qS.2 < -p.r * Real.cos p.ζ then
      let tF := (-p.r * Real.cos p.ζ - q.2) / v.2
      let s := q.1 + tF * v.1
      .flat s (Real.arccos v.1)
    else
      let φ' := billiardCircleAngleSmall qS
      .small φ' (billiardReflAngle φ' v)
  | .flat s θ =>
    let q := p.flatWall s
    let v := (Real.cos θ, Real.sin θ)
    let tS := p.exitTimeSmall q v
    let qS := (q.1 + tS * v.1, q.2 + tS * v.2)
    let φ' := billiardCircleAngleSmall qS
    .small φ' (billiardReflAngle φ' v)

/-- Time-reversed inverse billiard map on the petal table. -/
noncomputable def LemonParams.petalMapInv (p : LemonParams) (x : PetalPhase) : PetalPhase :=
  (p.petalMap x.symI).symI

end BilliardMaps

/-! ### Flight-time, chord-geometry, and circular shear theorems -/

section FlightAndShear

private lemma circle_ray_normSq_eq {c q v : ℝ × ℝ} {rad t : ℝ} (hv : planarNormSq v = 1) :
    let w := (q.1 - c.1, q.2 - c.2)
    planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) - rad ^ 2 =
      (t + planarDot w v) ^ 2 - (planarDot w v ^ 2 + rad ^ 2 - planarNormSq w) := by
  simp only [planarNormSq_apply, planarDot_apply] at hv ⊢
  linear_combination t ^ 2 * hv

/-- A unit-speed ray point $q + t v$ inside the closed disk $\overline{B}_\rho(c)$ satisfies
$t \le t_{\mathrm{exit}}(c, \rho, q, v)$. -/
theorem le_billiardExitTimeCircle_of_normSq_le {c q v : ℝ × ℝ} {rad t : ℝ}
    (hv : planarNormSq v = 1)
    (hmem : planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) ≤ rad ^ 2) :
    t ≤ billiardExitTimeCircle c rad q v := by
  unfold billiardExitTimeCircle
  have hid := circle_ray_normSq_eq (c := c) (q := q) (rad := rad) (t := t) hv
  dsimp only at hid ⊢
  set w := (q.1 - c.1, q.2 - c.2)
  have hsq : (t + planarDot w v) ^ 2 ≤ planarDot w v ^ 2 + rad ^ 2 - planarNormSq w := by linarith
  have hle : t + planarDot w v ≤ Real.sqrt (planarDot w v ^ 2 + rad ^ 2 - planarNormSq w) :=
    calc
      t + planarDot w v ≤ |t + planarDot w v| := le_abs_self _
      _ = Real.sqrt ((t + planarDot w v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  linarith

/-- Strict version of `Dynamics.le_billiardExitTimeCircle_of_normSq_le` for the open disk. -/
theorem lt_billiardExitTimeCircle_of_normSq_lt {c q v : ℝ × ℝ} {rad t : ℝ}
    (hv : planarNormSq v = 1)
    (hmem : planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) < rad ^ 2) :
    t < billiardExitTimeCircle c rad q v := by
  unfold billiardExitTimeCircle
  have hid := circle_ray_normSq_eq (c := c) (q := q) (rad := rad) (t := t) hv
  dsimp only at hid ⊢
  set w := (q.1 - c.1, q.2 - c.2)
  have hsq : (t + planarDot w v) ^ 2 < planarDot w v ^ 2 + rad ^ 2 - planarNormSq w := by linarith
  have hlt : t + planarDot w v < Real.sqrt (planarDot w v ^ 2 + rad ^ 2 - planarNormSq w) :=
    calc
      t + planarDot w v ≤ |t + planarDot w v| := le_abs_self _
      _ = Real.sqrt ((t + planarDot w v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

private lemma billiardExitTimeCircle_arc (cy rad α : ℝ) (hrad : 0 ≤ rad) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    billiardExitTimeCircle (0, cy) rad (rad * Real.sin α, cy - rad * Real.cos α)
      (billiardVel α θ) = 2 * rad * Real.sin θ := by
  unfold billiardExitTimeCircle
  simp only [billiardVel_apply, sub_zero, sub_sub_cancel_left, planarDot_apply, planarNormSq_apply]
  have hsub : Real.sin α * Real.cos (α + θ) - Real.cos α * Real.sin (α + θ) = -Real.sin θ := by
    rw [← Real.sin_sub]
    have harg : α - (α + θ) = -θ := by ring
    rw [harg, Real.sin_neg]
  have hdot : rad * Real.sin α * Real.cos (α + θ) + -(rad * Real.cos α) * Real.sin (α + θ) =
      -(rad * Real.sin θ) := by linear_combination rad * hsub
  have hnorm : (rad * Real.sin α) ^ 2 + (-(rad * Real.cos α)) ^ 2 = rad ^ 2 := by
    linear_combination rad ^ 2 * Real.sin_sq_add_cos_sq α
  rw [hdot, hnorm]
  have hsimp : (-(rad * Real.sin θ)) ^ 2 + rad ^ 2 - rad ^ 2 = (rad * Real.sin θ) ^ 2 := by ring
  rw [hsimp, Real.sqrt_sq (mul_nonneg hrad (Real.sin_nonneg_of_mem_Icc hθ))]
  ring

/-- Exact chord length $2 r \sin \theta$ for a ray leaving $\Gamma_r$ at angle
$\theta \in [0, \pi]$. -/
theorem LemonParams.exitTimeSmall_gammaSmall (p : LemonParams) (φ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) = 2 * p.r * Real.sin θ := by
  have h := billiardExitTimeCircle_arc 0 p.r φ p.hr.le hθ
  simpa [LemonParams.exitTimeSmall, LemonParams.gammaSmall] using h

/-- Exact chord length $2 R \sin \theta$ for a ray leaving $\Gamma_R$ at angle
$\theta \in [0, \pi]$. -/
theorem LemonParams.exitTimeLarge_gammaLarge (p : LemonParams) (Φ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) = 2 * p.R * Real.sin θ :=
  billiardExitTimeCircle_arc p.centerDist p.R Φ p.R_pos.le hθ

private lemma sin_add_two_mul_eq (α θ : ℝ) :
    Real.sin α + 2 * Real.sin θ * Real.cos (α + θ) = Real.sin (α + 2 * θ) := by
  have h1 := Real.sin_add (α + θ) θ
  have h2 := Real.sin_sub (α + θ) θ
  have ha : (α + θ) + θ = α + 2 * θ := by ring
  have hb : (α + θ) - θ = α := by ring
  rw [ha] at h1; rw [hb] at h2; linarith

private lemma neg_cos_add_two_mul_eq (α θ : ℝ) :
    -Real.cos α + 2 * Real.sin θ * Real.sin (α + θ) = -Real.cos (α + 2 * θ) := by
  have h1 := Real.cos_add (α + θ) θ
  have h2 := Real.cos_sub (α + θ) θ
  have ha : (α + θ) + θ = α + 2 * θ := by ring
  have hb : (α + θ) - θ = α := by ring
  rw [ha] at h1; rw [hb] at h2; linarith

/-- Chord-endpoint identity on $\Gamma_r$: flying $2 r \sin \theta$ along `billiardVel φ θ` moves
$\gamma_r(\varphi)$ to $\gamma_r(\varphi + 2 \theta)$. -/
theorem LemonParams.gammaSmall_add_flight (p : LemonParams) (φ θ : ℝ) :
    ((p.gammaSmall φ).1 + (2 * p.r * Real.sin θ) * (billiardVel φ θ).1,
      (p.gammaSmall φ).2 + (2 * p.r * Real.sin θ) * (billiardVel φ θ).2) =
      p.gammaSmall (φ + 2 * θ) := by
  simp only [LemonParams.gammaSmall, billiardVel_apply, Prod.mk.injEq]
  exact ⟨by linear_combination p.r * sin_add_two_mul_eq φ θ,
    by linear_combination p.r * neg_cos_add_two_mul_eq φ θ⟩

/-- Chord-endpoint identity on $\Gamma_R$: flying $2 R \sin \theta$ along `billiardVel Φ θ` moves
$\gamma_R(\Phi)$ to $\gamma_R(\Phi + 2 \theta)$. -/
theorem LemonParams.gammaLarge_add_flight (p : LemonParams) (Φ θ : ℝ) :
    ((p.gammaLarge Φ).1 + (2 * p.R * Real.sin θ) * (billiardVel Φ θ).1,
      (p.gammaLarge Φ).2 + (2 * p.R * Real.sin θ) * (billiardVel Φ θ).2) =
      p.gammaLarge (Φ + 2 * θ) := by
  simp only [LemonParams.gammaLarge, billiardVel_apply, Prod.mk.injEq]
  exact ⟨by linear_combination p.R * sin_add_two_mul_eq Φ θ,
    by linear_combination p.R * neg_cos_add_two_mul_eq Φ θ⟩

/-- Time-reversal conjugation identity $I(T(x)) = T^{-1}(I(x))$ for the lemon billiard map. -/
theorem LemonParams.billiardMap_symI_conj (p : LemonParams) (x : LemonPhase) :
    (p.billiardMap x).symI = p.billiardMapInv x.symI := by
  simp [LemonParams.billiardMapInv]

/-- Equivalent form $T^{-1}(I(x)) = I(T(x))$ of time-reversal conjugation. -/
theorem LemonParams.billiardMapInv_symI (p : LemonParams) (x : LemonPhase) :
    p.billiardMapInv x.symI = (p.billiardMap x).symI :=
  (p.billiardMap_symI_conj x).symm

/-- Time-reversal conjugation identity for the petal billiard map. -/
theorem LemonParams.petalMap_symI_conj (p : LemonParams) (x : PetalPhase) :
    (p.petalMap x).symI = p.petalMapInv x.symI := by
  simp [LemonParams.petalMapInv]

/-- Periodicity of `LemonParams.gammaSmall` under shifts by $-2 \pi$. -/
lemma LemonParams.gammaSmall_sub_two_pi (p : LemonParams) (φ : ℝ) :
    p.gammaSmall (φ - 2 * Real.pi) = p.gammaSmall φ := by
  simp [LemonParams.gammaSmall, Real.sin_sub_two_pi, Real.cos_sub_two_pi]

private lemma LemonParams.exitTimeSmall_le_exitTimeLarge_of_mem_lemonTable (p : LemonParams)
    {φ θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (hmem : p.gammaSmall (φ + 2 * θ) ∈ p.lemonTable) :
    p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) ≤
      p.exitTimeLarge (p.gammaSmall φ) (billiardVel φ θ) := by
  rw [p.exitTimeSmall_gammaSmall φ hθ]
  apply le_billiardExitTimeCircle_of_normSq_le (planarNormSq_billiardVel φ θ)
  have hpt := p.gammaSmall_add_flight φ θ
  have hfst : (p.gammaSmall φ).1 + (2 * p.r * Real.sin θ) * (billiardVel φ θ).1 - 0 =
      (p.gammaSmall (φ + 2 * θ)).1 := by linarith [congrArg Prod.fst hpt]
  have hsnd : (p.gammaSmall φ).2 + (2 * p.r * Real.sin θ) * (billiardVel φ θ).2 - p.centerDist =
      (p.gammaSmall (φ + 2 * θ)).2 - p.centerDist := by linarith [congrArg Prod.snd hpt]
  rw [hfst, hsnd]
  exact hmem.2

/-- When $\varphi + 2 \theta \in [\zeta, 2 \pi - \zeta]$, the small-circle exit time does not
exceed the large-circle exit time. -/
theorem LemonParams.exitTimeSmall_le_exitTimeLarge_of_mem_Icc (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hψ : φ + 2 * θ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ)) :
    p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) ≤
      p.exitTimeLarge (p.gammaSmall φ) (billiardVel φ θ) :=
  p.exitTimeSmall_le_exitTimeLarge_of_mem_lemonTable hθ (p.gammaSmall_mem_lemonTable hψ)

/-- Wrapped version of `exitTimeSmall_le_exitTimeLarge_of_mem_Icc` for
$\varphi + 2 \theta - 2 \pi \in [\zeta, 2 \pi - \zeta]$. -/
theorem LemonParams.exitTimeSmall_le_exitTimeLarge_of_sub_two_pi_mem_Icc (p : LemonParams)
    {φ θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hψ : φ + 2 * θ - 2 * Real.pi ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ)) :
    p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) ≤
      p.exitTimeLarge (p.gammaSmall φ) (billiardVel φ θ) := by
  apply p.exitTimeSmall_le_exitTimeLarge_of_mem_lemonTable hθ
  rw [← p.gammaSmall_sub_two_pi (φ + 2 * θ)]
  exact p.gammaSmall_mem_lemonTable hψ

/-- Flight-time formula on $\Gamma_r$ whenever the small-circle exit occurs first. -/
theorem LemonParams.flightTime_small_of_le (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hle : p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) ≤
      p.exitTimeLarge (p.gammaSmall φ) (billiardVel φ θ)) :
    p.flightTime (.small φ θ) = 2 * p.r * Real.sin θ := by
  unfold LemonParams.flightTime
  simp only [LemonParams.pos, LemonParams.vel, min_eq_left hle]
  exact p.exitTimeSmall_gammaSmall φ hθ

/-- Exact circular shear on $\Gamma_r$ when the small-circle exit occurs first and
$\varphi + 2 \theta \in (0, 2 \pi)$. -/
theorem LemonParams.billiardMap_small_of_le (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hφ0 : 0 < φ + 2 * θ) (hφ2π : φ + 2 * θ < 2 * Real.pi)
    (hle : p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) ≤
      p.exitTimeLarge (p.gammaSmall φ) (billiardVel φ θ)) :
    p.billiardMap (.small φ θ) = .small (φ + 2 * θ) θ := by
  simp only [LemonParams.billiardMap, LemonParams.pos, LemonParams.vel, hle, ↓reduceIte]
  rw [p.exitTimeSmall_gammaSmall φ hθ, p.gammaSmall_add_flight φ θ,
    p.billiardCircleAngleSmall_gammaSmall hφ0 hφ2π, billiardReflAngle_billiardVel φ θ hθ]

/-- Exact circular shear on $\Gamma_r$ (wrapped by $-2 \pi$) when the small-circle exit occurs
first and $\varphi + 2 \theta - 2 \pi \in (0, 2 \pi)$. -/
theorem LemonParams.billiardMap_small_sub_two_pi_of_le (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ0 : 0 < φ + 2 * θ - 2 * Real.pi) (hφ2π : φ + 2 * θ - 2 * Real.pi < 2 * Real.pi)
    (hle : p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) ≤
      p.exitTimeLarge (p.gammaSmall φ) (billiardVel φ θ)) :
    p.billiardMap (.small φ θ) = .small (φ + 2 * θ - 2 * Real.pi) θ := by
  simp only [LemonParams.billiardMap, LemonParams.pos, LemonParams.vel, hle, ↓reduceIte]
  rw [p.exitTimeSmall_gammaSmall φ hθ, p.gammaSmall_add_flight φ θ,
    ← p.gammaSmall_sub_two_pi (φ + 2 * θ),
    p.billiardCircleAngleSmall_gammaSmall hφ0 hφ2π,
    billiardReflAngle_billiardVel_sub_two_pi φ θ hθ]

/-- Geometric circular shear on $\Gamma_r$: when $\varphi + 2 \theta \in [\zeta, 2 \pi - \zeta]$,
the lemon billiard map acts as $(\varphi, \theta) \mapsto (\varphi + 2 \theta, \theta)$ with
flight time $2 r \sin \theta$. -/
theorem LemonParams.billiardMap_small_shear (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hψ : φ + 2 * θ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ)) :
    p.billiardMap (.small φ θ) = .small (φ + 2 * θ) θ ∧
      p.flightTime (.small φ θ) = 2 * p.r * Real.sin θ := by
  have hle := p.exitTimeSmall_le_exitTimeLarge_of_mem_Icc hθ hψ
  exact ⟨p.billiardMap_small_of_le hθ (lt_of_lt_of_le p.hζ_pos hψ.1)
    (lt_of_le_of_lt hψ.2 (by linarith [p.hζ_pos])) hle,
    p.flightTime_small_of_le hθ hle⟩

/-- Wrapped geometric circular shear on $\Gamma_r$ for
$\varphi + 2 \theta - 2 \pi \in [\zeta, 2 \pi - \zeta]$. -/
theorem LemonParams.billiardMap_small_shear_wrap (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hψ : φ + 2 * θ - 2 * Real.pi ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ)) :
    p.billiardMap (.small φ θ) = .small (φ + 2 * θ - 2 * Real.pi) θ ∧
      p.flightTime (.small φ θ) = 2 * p.r * Real.sin θ := by
  have hle := p.exitTimeSmall_le_exitTimeLarge_of_sub_two_pi_mem_Icc hθ hψ
  exact ⟨p.billiardMap_small_sub_two_pi_of_le hθ (lt_of_lt_of_le p.hζ_pos hψ.1)
    (lt_of_le_of_lt hψ.2 (by linarith [p.hζ_pos])) hle,
    p.flightTime_small_of_le hθ hle⟩

/-- Exact circular shear for the petal billiard map on $\Gamma_r$ when
$\varphi + 2 \theta \in [\zeta, 2 \pi - \zeta]$. -/
theorem LemonParams.petalMap_small_shear (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hψ : φ + 2 * θ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ)) :
    p.petalMap (.small φ θ) = .small (φ + 2 * θ) θ := by
  unfold LemonParams.petalMap
  dsimp only
  have ht := p.exitTimeSmall_gammaSmall φ hθ
  have hpt := p.gammaSmall_add_flight φ θ
  have hcos := p.cos_le_cos_ζ_of_mem_Icc hψ
  split_ifs with hlt
  · exfalso
    have hsnd : (p.gammaSmall φ).2 + p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) *
        (billiardVel φ θ).2 = -p.r * Real.cos (φ + 2 * θ) := by
      rw [ht]
      simpa [LemonParams.gammaSmall] using congrArg Prod.snd hpt
    rw [hsnd] at hlt
    nlinarith [p.hr]
  · rw [ht, hpt, p.billiardCircleAngleSmall_gammaSmall (lt_of_lt_of_le p.hζ_pos hψ.1)
      (lt_of_le_of_lt hψ.2 (by linarith [p.hζ_pos])), billiardReflAngle_billiardVel φ θ hθ]

end FlightAndShear

/-! ### Unfolding API -/

section UnfoldingAPI

/-- Definitional expansion of `LemonParams.ς`. -/
lemma LemonParams.ς_def (p : LemonParams) :
    p.ς = Real.arcsin ((p.r / p.R) * Real.sin p.ζ) := rfl

/-- Definitional expansion of `LemonParams.centerDist`. -/
lemma LemonParams.centerDist_def (p : LemonParams) :
    p.centerDist = p.R * Real.cos p.ς - p.r * Real.cos p.ζ := rfl

/-- Definitional expansion of `LemonParams.centerSmall`. -/
lemma LemonParams.centerSmall_def (p : LemonParams) : p.centerSmall = (0, 0) := rfl

/-- Definitional expansion of `LemonParams.centerLarge`. -/
lemma LemonParams.centerLarge_def (p : LemonParams) : p.centerLarge = (0, p.centerDist) := rfl

/-- Definitional expansion of `LemonParams.cornerA`. -/
lemma LemonParams.cornerA_def (p : LemonParams) :
    p.cornerA = (-p.r * Real.sin p.ζ, -p.r * Real.cos p.ζ) := rfl

/-- Definitional expansion of `LemonParams.cornerB`. -/
lemma LemonParams.cornerB_def (p : LemonParams) :
    p.cornerB = (p.r * Real.sin p.ζ, -p.r * Real.cos p.ζ) := rfl

/-- Definitional expansion of `LemonParams.gammaSmall`. -/
lemma LemonParams.gammaSmall_def (p : LemonParams) (φ : ℝ) :
    p.gammaSmall φ = (p.r * Real.sin φ, -p.r * Real.cos φ) := rfl

/-- Definitional expansion of `LemonParams.gammaLarge`. -/
lemma LemonParams.gammaLarge_def (p : LemonParams) (Φ : ℝ) :
    p.gammaLarge Φ = (p.R * Real.sin Φ, p.centerDist - p.R * Real.cos Φ) := rfl

/-- Definitional expansion of `LemonParams.flatWall`. -/
lemma LemonParams.flatWall_def (p : LemonParams) (s : ℝ) :
    p.flatWall s = (s, -p.r * Real.cos p.ζ) := rfl

/-- Membership characterization for `LemonParams.lemonTable`. -/
lemma LemonParams.mem_lemonTable_iff (p : LemonParams) (q : ℝ × ℝ) :
    q ∈ p.lemonTable ↔
      planarNormSq q ≤ p.r ^ 2 ∧ planarNormSq (q.1, q.2 - p.centerDist) ≤ p.R ^ 2 := Iff.rfl

/-- Membership characterization for `LemonParams.petalTable`. -/
lemma LemonParams.mem_petalTable_iff (p : LemonParams) (q : ℝ × ℝ) :
    q ∈ p.petalTable ↔ planarNormSq q ≤ p.r ^ 2 ∧ -p.r * Real.cos p.ζ ≤ q.2 := Iff.rfl

/-- Evaluation of `LemonPhase.symI` on a small-arc phase point. -/
@[simp]
lemma LemonPhase.symI_small (φ θ : ℝ) :
    (LemonPhase.small φ θ).symI = LemonPhase.small φ (Real.pi - θ) := rfl

/-- Evaluation of `LemonPhase.symI` on a large-arc phase point. -/
@[simp]
lemma LemonPhase.symI_large (Φ θ : ℝ) :
    (LemonPhase.large Φ θ).symI = LemonPhase.large Φ (Real.pi - θ) := rfl

/-- Evaluation of `LemonPhase.symJ` on a small-arc phase point. -/
@[simp]
lemma LemonPhase.symJ_small (φ θ : ℝ) :
    (LemonPhase.small φ θ).symJ = LemonPhase.small (2 * Real.pi - φ) θ := rfl

/-- Evaluation of `LemonPhase.symJ` on a large-arc phase point. -/
@[simp]
lemma LemonPhase.symJ_large (Φ θ : ℝ) :
    (LemonPhase.large Φ θ).symJ = LemonPhase.large (-Φ) θ := rfl

/-- Evaluation of `PetalPhase.symI` on a small-arc petal phase point. -/
@[simp]
lemma PetalPhase.symI_small (φ θ : ℝ) :
    (PetalPhase.small φ θ).symI = PetalPhase.small φ (Real.pi - θ) := rfl

/-- Evaluation of `PetalPhase.symI` on a flat-wall petal phase point. -/
@[simp]
lemma PetalPhase.symI_flat (s θ : ℝ) :
    (PetalPhase.flat s θ).symI = PetalPhase.flat s (Real.pi - θ) := rfl

/-- Evaluation of `LemonParams.pos` on a small-arc phase point. -/
@[simp]
lemma LemonParams.pos_small (p : LemonParams) (φ θ : ℝ) :
    p.pos (.small φ θ) = p.gammaSmall φ := rfl

/-- Evaluation of `LemonParams.pos` on a large-arc phase point. -/
@[simp]
lemma LemonParams.pos_large (p : LemonParams) (Φ θ : ℝ) :
    p.pos (.large Φ θ) = p.gammaLarge Φ := rfl

/-- Evaluation of `LemonParams.vel` on a small-arc phase point. -/
@[simp]
lemma LemonParams.vel_small (p : LemonParams) (φ θ : ℝ) :
    p.vel (.small φ θ) = billiardVel φ θ := rfl

/-- Evaluation of `LemonParams.vel` on a large-arc phase point. -/
@[simp]
lemma LemonParams.vel_large (p : LemonParams) (Φ θ : ℝ) :
    p.vel (.large Φ θ) = billiardVel Φ θ := rfl

/-- Evaluation of `LemonParams.petalPos` on a small-arc petal phase point. -/
@[simp]
lemma LemonParams.petalPos_small (p : LemonParams) (φ θ : ℝ) :
    p.petalPos (.small φ θ) = p.gammaSmall φ := rfl

/-- Evaluation of `LemonParams.petalPos` on a flat-wall petal phase point. -/
@[simp]
lemma LemonParams.petalPos_flat (p : LemonParams) (s θ : ℝ) :
    p.petalPos (.flat s θ) = p.flatWall s := rfl

/-- Evaluation of `LemonParams.petalVel` on a small-arc petal phase point. -/
@[simp]
lemma LemonParams.petalVel_small (p : LemonParams) (φ θ : ℝ) :
    p.petalVel (.small φ θ) = billiardVel φ θ := rfl

/-- Evaluation of `LemonParams.petalVel` on a flat-wall petal phase point. -/
@[simp]
lemma LemonParams.petalVel_flat (p : LemonParams) (s θ : ℝ) :
    p.petalVel (.flat s θ) = (Real.cos θ, Real.sin θ) := rfl

/-- Membership of a small-arc point in `LemonParams.smallComponent`. -/
@[simp]
lemma LemonParams.mem_smallComponent_small (p : LemonParams) (φ θ : ℝ) :
    LemonPhase.small φ θ ∈ p.smallComponent ↔
      φ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Icc 0 Real.pi := Iff.rfl

/-- No large-arc point belongs to `LemonParams.smallComponent`. -/
@[simp]
lemma LemonParams.mem_smallComponent_large (p : LemonParams) (Φ θ : ℝ) :
    LemonPhase.large Φ θ ∈ p.smallComponent ↔ False := Iff.rfl

/-- No small-arc point belongs to `LemonParams.largeComponent`. -/
@[simp]
lemma LemonParams.mem_largeComponent_small (p : LemonParams) (φ θ : ℝ) :
    LemonPhase.small φ θ ∈ p.largeComponent ↔ False := Iff.rfl

/-- Membership of a large-arc point in `LemonParams.largeComponent`. -/
@[simp]
lemma LemonParams.mem_largeComponent_large (p : LemonParams) (Φ θ : ℝ) :
    LemonPhase.large Φ θ ∈ p.largeComponent ↔
      Φ ∈ Set.Icc (-p.ς) p.ς ∧ θ ∈ Set.Icc 0 Real.pi := Iff.rfl

/-- Membership characterization for `LemonParams.phaseSpace`. -/
lemma LemonParams.mem_phaseSpace_iff (p : LemonParams) (x : LemonPhase) :
    x ∈ p.phaseSpace ↔ x ∈ p.smallComponent ∨ x ∈ p.largeComponent := Iff.rfl

/-- Membership of a small-arc point in `LemonParams.smallComponentInt`. -/
@[simp]
lemma LemonParams.mem_smallComponentInt_small (p : LemonParams) (φ θ : ℝ) :
    LemonPhase.small φ θ ∈ p.smallComponentInt ↔
      φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi := Iff.rfl

/-- No large-arc point belongs to `LemonParams.smallComponentInt`. -/
@[simp]
lemma LemonParams.mem_smallComponentInt_large (p : LemonParams) (Φ θ : ℝ) :
    LemonPhase.large Φ θ ∈ p.smallComponentInt ↔ False := Iff.rfl

/-- No small-arc point belongs to `LemonParams.largeComponentInt`. -/
@[simp]
lemma LemonParams.mem_largeComponentInt_small (p : LemonParams) (φ θ : ℝ) :
    LemonPhase.small φ θ ∈ p.largeComponentInt ↔ False := Iff.rfl

/-- Membership of a large-arc point in `LemonParams.largeComponentInt`. -/
@[simp]
lemma LemonParams.mem_largeComponentInt_large (p : LemonParams) (Φ θ : ℝ) :
    LemonPhase.large Φ θ ∈ p.largeComponentInt ↔
      Φ ∈ Set.Ioo (-p.ς) p.ς ∧ θ ∈ Set.Ioo 0 Real.pi := Iff.rfl

/-- Membership characterization for `LemonParams.phaseBoundary`. -/
lemma LemonParams.mem_phaseBoundary_iff (p : LemonParams) (x : LemonPhase) :
    x ∈ p.phaseBoundary ↔
      x ∈ p.phaseSpace ∧ x ∉ p.smallComponentInt ∪ p.largeComponentInt := Iff.rfl

/-- No small-arc point belongs to `LemonParams.flatComponent`. -/
@[simp]
lemma LemonParams.mem_flatComponent_small (p : LemonParams) (φ θ : ℝ) :
    PetalPhase.small φ θ ∈ p.flatComponent ↔ False := Iff.rfl

/-- Membership of a flat-wall point in `LemonParams.flatComponent`. -/
@[simp]
lemma LemonParams.mem_flatComponent_flat (p : LemonParams) (s θ : ℝ) :
    PetalPhase.flat s θ ∈ p.flatComponent ↔
      s ∈ Set.Icc (-p.r * Real.sin p.ζ) (p.r * Real.sin p.ζ) ∧ θ ∈ Set.Icc 0 Real.pi := Iff.rfl

/-- No small-arc point belongs to `LemonParams.flatComponentInt`. -/
@[simp]
lemma LemonParams.mem_flatComponentInt_small (p : LemonParams) (φ θ : ℝ) :
    PetalPhase.small φ θ ∈ p.flatComponentInt ↔ False := Iff.rfl

/-- Membership of a flat-wall point in `LemonParams.flatComponentInt`. -/
@[simp]
lemma LemonParams.mem_flatComponentInt_flat (p : LemonParams) (s θ : ℝ) :
    PetalPhase.flat s θ ∈ p.flatComponentInt ↔
      s ∈ Set.Ioo (-p.r * Real.sin p.ζ) (p.r * Real.sin p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi := Iff.rfl

/-- Membership of a small-arc point in `LemonParams.petalSmallComponent`. -/
@[simp]
lemma LemonParams.mem_petalSmallComponent_small (p : LemonParams) (φ θ : ℝ) :
    PetalPhase.small φ θ ∈ p.petalSmallComponent ↔
      φ ∈ Set.Icc p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Icc 0 Real.pi := Iff.rfl

/-- No flat-wall point belongs to `LemonParams.petalSmallComponent`. -/
@[simp]
lemma LemonParams.mem_petalSmallComponent_flat (p : LemonParams) (s θ : ℝ) :
    PetalPhase.flat s θ ∈ p.petalSmallComponent ↔ False := Iff.rfl

/-- Membership of a small-arc point in `LemonParams.petalSmallComponentInt`. -/
@[simp]
lemma LemonParams.mem_petalSmallComponentInt_small (p : LemonParams) (φ θ : ℝ) :
    PetalPhase.small φ θ ∈ p.petalSmallComponentInt ↔
      φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi := Iff.rfl

/-- No flat-wall point belongs to `LemonParams.petalSmallComponentInt`. -/
@[simp]
lemma LemonParams.mem_petalSmallComponentInt_flat (p : LemonParams) (s θ : ℝ) :
    PetalPhase.flat s θ ∈ p.petalSmallComponentInt ↔ False := Iff.rfl

/-- Membership characterization for `LemonParams.petalPhaseSpace`. -/
lemma LemonParams.mem_petalPhaseSpace_iff (p : LemonParams) (x : PetalPhase) :
    x ∈ p.petalPhaseSpace ↔ x ∈ p.petalSmallComponent ∨ x ∈ p.flatComponent := Iff.rfl

/-- Definitional expansion of `Dynamics.billiardExitTimeCircle`. -/
lemma billiardExitTimeCircle_def (center : ℝ × ℝ) (rad : ℝ) (q v : ℝ × ℝ) :
    billiardExitTimeCircle center rad q v =
      let w := (q.1 - center.1, q.2 - center.2)
      (-planarDot w v) + Real.sqrt (planarDot w v ^ 2 + rad ^ 2 - planarNormSq w) := rfl

/-- Definitional expansion of `Dynamics.billiardCircleAngleSmall`. -/
lemma billiardCircleAngleSmall_def (q : ℝ × ℝ) :
    billiardCircleAngleSmall q = Real.pi + Complex.arg ⟨q.2, -q.1⟩ := rfl

/-- Definitional expansion of `Dynamics.billiardCircleAngleLarge`. -/
lemma billiardCircleAngleLarge_def (centerY : ℝ) (q : ℝ × ℝ) :
    billiardCircleAngleLarge centerY q = Real.arctan (q.1 / (centerY - q.2)) := rfl

/-- Definitional expansion of `Dynamics.billiardReflAngle`. -/
lemma billiardReflAngle_def (α : ℝ) (v : ℝ × ℝ) :
    billiardReflAngle α v = Real.arccos (v.1 * Real.cos α + v.2 * Real.sin α) := rfl

/-- Definitional expansion of `LemonParams.exitTimeSmall`. -/
lemma LemonParams.exitTimeSmall_def (p : LemonParams) (q v : ℝ × ℝ) :
    p.exitTimeSmall q v = billiardExitTimeCircle (0, 0) p.r q v := rfl

/-- Definitional expansion of `LemonParams.exitTimeLarge`. -/
lemma LemonParams.exitTimeLarge_def (p : LemonParams) (q v : ℝ × ℝ) :
    p.exitTimeLarge q v = billiardExitTimeCircle (0, p.centerDist) p.R q v := rfl

/-- Definitional expansion of `LemonParams.flightTime`. -/
lemma LemonParams.flightTime_def (p : LemonParams) (x : LemonPhase) :
    p.flightTime x = min (p.exitTimeSmall (p.pos x) (p.vel x))
      (p.exitTimeLarge (p.pos x) (p.vel x)) := rfl

/-- Definitional expansion of `LemonParams.billiardMap`. -/
lemma LemonParams.billiardMap_def (p : LemonParams) (x : LemonPhase) :
    p.billiardMap x =
      let q := p.pos x
      let v := p.vel x
      let tS := p.exitTimeSmall q v
      let tL := p.exitTimeLarge q v
      if tS ≤ tL then
        let q' := (q.1 + tS * v.1, q.2 + tS * v.2)
        let φ' := billiardCircleAngleSmall q'
        .small φ' (billiardReflAngle φ' v)
      else
        let q' := (q.1 + tL * v.1, q.2 + tL * v.2)
        let Φ' := billiardCircleAngleLarge p.centerDist q'
        .large Φ' (billiardReflAngle Φ' v) := rfl

/-- Definitional expansion of `LemonParams.billiardMapInv`. -/
lemma LemonParams.billiardMapInv_def (p : LemonParams) (x : LemonPhase) :
    p.billiardMapInv x = (p.billiardMap x.symI).symI := rfl

/-- Evaluation of `LemonParams.petalMap` on a small-arc petal phase point. -/
lemma LemonParams.petalMap_small (p : LemonParams) (φ θ : ℝ) :
    p.petalMap (.small φ θ) =
      let q := p.gammaSmall φ
      let v := billiardVel φ θ
      let tS := p.exitTimeSmall q v
      let qS := (q.1 + tS * v.1, q.2 + tS * v.2)
      if qS.2 < -p.r * Real.cos p.ζ then
        let tF := (-p.r * Real.cos p.ζ - q.2) / v.2
        let s := q.1 + tF * v.1
        .flat s (Real.arccos v.1)
      else
        let φ' := billiardCircleAngleSmall qS
        .small φ' (billiardReflAngle φ' v) := rfl

/-- Evaluation of `LemonParams.petalMap` on a flat-wall petal phase point. -/
lemma LemonParams.petalMap_flat (p : LemonParams) (s θ : ℝ) :
    p.petalMap (.flat s θ) =
      let q := p.flatWall s
      let v := (Real.cos θ, Real.sin θ)
      let tS := p.exitTimeSmall q v
      let qS := (q.1 + tS * v.1, q.2 + tS * v.2)
      let φ' := billiardCircleAngleSmall qS
      .small φ' (billiardReflAngle φ' v) := rfl

/-- Definitional expansion of `LemonParams.petalMapInv`. -/
lemma LemonParams.petalMapInv_def (p : LemonParams) (x : PetalPhase) :
    p.petalMapInv x = (p.petalMap x.symI).symI := rfl

end UnfoldingAPI

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-degenerate asymmetric lemon billiard parameters with $r = 1$, $R = 10^6$, and
$\zeta = \pi / 12$. -/
noncomputable def sampleLemonParams : LemonParams where
  r := 1
  R := 1000000
  ζ := Real.pi / 12
  hr := by norm_num
  hR := by norm_num
  hζ_pos := by linarith [Real.pi_pos]
  hζ_lt := by linarith [Real.pi_pos]

/-- Basic non-vacuity properties of `Dynamics.sampleLemonParams`. -/
theorem sampleLemonParams_properties :
    0 < sampleLemonParams.ς ∧
      0 < sampleLemonParams.centerDist ∧
      sampleLemonParams.cornerA ∈ sampleLemonParams.lemonTable ∧
      sampleLemonParams.cornerB ∈ sampleLemonParams.lemonTable ∧
      sampleLemonParams.cornerA ∈ sampleLemonParams.petalTable ∧
      sampleLemonParams.cornerB ∈ sampleLemonParams.petalTable :=
  ⟨sampleLemonParams.ς_pos, sampleLemonParams.centerDist_pos,
    sampleLemonParams.cornerA_mem_lemonTable, sampleLemonParams.cornerB_mem_lemonTable,
    sampleLemonParams.cornerA_mem_petalTable, sampleLemonParams.cornerB_mem_petalTable⟩

end NonVacuity

end Dynamics
