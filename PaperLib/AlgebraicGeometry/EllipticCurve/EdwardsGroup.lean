module

public import PaperLib.AlgebraicGeometry.EllipticCurve.TwistedEdwards
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Completeness of Twisted Edwards Curves, Unified Group Law, and Montgomery Group Isomorphism

This module formalizes the Bernstein--Birkner--Joye--Lange--Peters completeness theorem for twisted
Edwards curves $E_{a,d}$ over fields of characteristic different from $2$, the complete unified
rational abelian group law on $E_{a,d}(K)$, the explicit global group isomorphism
$E_{a,d}(K) \simeq_+ M(E_{a,d})(K)$ with the associated monic Montgomery Weierstrass curve, finite
field point-count equality, and concrete rational witnesses and separating non-examples over
$\mathbb{Q}$.

## Main declarations

- `TwistedEdwardsCurve.IsComplete`, `TwistedEdwardsCurve.IsComplete.toIsElliptic`: completeness
  mixin ($\mathrm{char}(K) \ne 2$, $a \ne 0$, $a \in K^2$, $d \notin K^2$) and ellipticity bridge.
- `TwistedEdwardsCurve.one_add_d_mul_ne_zero`, `TwistedEdwardsCurve.one_sub_d_mul_ne_zero`,
  `TwistedEdwardsCurve.equation_add`, `TwistedEdwardsCurve.instAddPoint`,
  `TwistedEdwardsCurve.instAddCommGroupPoint`: nonvanishing of the unified addition denominators on
  $E_{a,d}(K) \times E_{a,d}(K)$, unified group closure, and abelian group structure.
- `TwistedEdwardsCurve.neg_eq_self_iff`, `TwistedEdwardsCurve.two_nsmul_eq_zero_iff`,
  `TwistedEdwardsCurve.addOrderOf_twoTorsionPoint`: classification of the $2$-torsion subgroup
  $\{O, T_0\}$.
- `TwistedEdwardsCurve.pointAddEquivMontgomery`, `TwistedEdwardsCurve.card_point_eq_pointCount`:
  explicit global group isomorphism $E_{a,d}(K) \simeq_+ M(E_{a,d})(K)$ and finite-field point
  count identity.
- `TwistedEdwardsCurve.instIsCompleteEdwardsOneThird`,
  `TwistedEdwardsCurve.edwardsOneThirdOrderFourPoint`,
  `TwistedEdwardsCurve.addOrderOf_edwardsOneThirdOrderFourPoint`,
  `TwistedEdwardsCurve.edwardsOneThirdGenericPoint`,
  `TwistedEdwardsCurve.edwardsOneThirdGenericPoint_ne_multiples`,
  `TwistedEdwardsCurve.not_isComplete_edwardsFour`,
  `TwistedEdwardsCurve.exists_isElliptic_and_not_isComplete_rat`: $\mathbb{Q}$-rational completeness
  witnesses, point of order $4$, non-$4$-torsion point $(2, 3)$, and elliptic non-complete witness.
-/

public section

namespace TwistedEdwardsCurve

/-! ### Completeness theorem and unified abelian group law -/

section Completeness

variable {K : Type*} [Field K] (E : TwistedEdwardsCurve K)

/-- Completeness condition of Bernstein--Birkner--Joye--Lange--Peters for a twisted Edwards curve
$E_{a,d}$ over a field $K$: $\mathrm{char}(K) \ne 2$, $a \ne 0$, $a$ is a square in $K$, and $d$ is
not a square in $K$. -/
protected class IsComplete : Prop where
  /-- The characteristic of $K$ is different from $2$. -/
  two_ne_zero : (2 : K) ≠ 0
  /-- The quadratic coefficient $a$ is nonzero. -/
  a_ne_zero : E.a ≠ 0
  /-- The quadratic coefficient $a$ is a square in $K$. -/
  isSquare_a : IsSquare E.a
  /-- The biquadratic coefficient $d$ is not a square in $K$. -/
  not_isSquare_d : ¬ IsSquare E.d

/-- Unfolding characterization of `TwistedEdwardsCurve.IsComplete`. -/
@[simp, grind =]
theorem isComplete_iff :
    E.IsComplete ↔ (2 : K) ≠ 0 ∧ E.a ≠ 0 ∧ IsSquare E.a ∧ ¬ IsSquare E.d :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every complete twisted Edwards curve over a field $K$ is elliptic ($2 \ne 0$, $a \ne 0$,
$d \ne 0$, and $a \ne d$). -/
instance IsComplete.toIsElliptic [hC : E.IsComplete] : E.IsElliptic := by
  rw [isElliptic_iff_ne_zero]
  exact ⟨hC.two_ne_zero, hC.a_ne_zero, fun hd ↦ hC.not_isSquare_d (hd ▸ IsSquare.zero),
    fun had ↦ hC.not_isSquare_d (had ▸ hC.isSquare_a)⟩

section CompleteGroup

variable [hC : E.IsComplete]

private lemma eps_sq_ne_one (P Q : E.Point) :
    (E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2) ^ 2 ≠ 1 := by
  intro heps
  set x₁ := P.1.1; set y₁ := P.1.2; set x₂ := Q.1.1; set y₂ := Q.1.2
  set ε := E.d * x₁ * x₂ * y₁ * y₂
  obtain ⟨s, hs⟩ := hC.isSquare_a
  have h1 : s ^ 2 * x₁ ^ 2 + y₁ ^ 2 = 1 + E.d * x₁ ^ 2 * y₁ ^ 2 := by simpa [hs, sq] using P.2
  have h2 : s ^ 2 * x₂ ^ 2 + y₂ ^ 2 = 1 + E.d * x₂ ^ 2 * y₂ ^ 2 := by simpa [hs, sq] using Q.2
  have hx₁y₁ : x₁ * y₁ ≠ 0 := by
    intro h0
    have hε0 : ε = 0 := by dsimp only [ε]; linear_combination E.d * x₂ * y₂ * h0
    rw [hε0] at heps; norm_num at heps
  have hy₂ : y₂ ≠ 0 := by
    intro h0; rw [show ε = 0 by simp [ε, h0]] at heps; norm_num at heps
  have hid_pos : (s * x₁ + ε * y₁) ^ 2 = E.d * (x₁ * y₁ * (s * x₂ + y₂)) ^ 2 := by
    dsimp only [ε] at heps ⊢
    linear_combination h1 + (y₁ ^ 2 - 1) * heps - E.d * x₁ ^ 2 * y₁ ^ 2 * h2
  have hid_neg : (s * x₁ - ε * y₁) ^ 2 = E.d * (x₁ * y₁ * (s * x₂ - y₂)) ^ 2 := by
    dsimp only [ε] at heps ⊢
    linear_combination h1 + (y₁ ^ 2 - 1) * heps - E.d * x₁ ^ 2 * y₁ ^ 2 * h2
  by_cases hplus : s * x₂ + y₂ = 0
  · have hminus : s * x₂ - y₂ ≠ 0 := fun hm ↦
      mul_ne_zero hC.two_ne_zero hy₂ (by linear_combination hplus - hm)
    have hw : x₁ * y₁ * (s * x₂ - y₂) ≠ 0 := mul_ne_zero hx₁y₁ hminus
    refine hC.not_isSquare_d ⟨(s * x₁ - ε * y₁) / (x₁ * y₁ * (s * x₂ - y₂)), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hw), hid_neg]
  · have hw : x₁ * y₁ * (s * x₂ + y₂) ≠ 0 := mul_ne_zero hx₁y₁ hplus
    refine hC.not_isSquare_d ⟨(s * x₁ + ε * y₁) / (x₁ * y₁ * (s * x₂ + y₂)), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hw), hid_pos]

/-- **Completeness of the $x$-addition denominator**: for all $P, Q \in E_{a,d}(K)$ on a complete
twisted Edwards curve, $1 + d x_1 x_2 y_1 y_2 \ne 0$. -/
theorem one_add_d_mul_ne_zero (P Q : E.Point) :
    1 + E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2 ≠ 0 := fun h ↦
  E.eps_sq_ne_one P Q (by linear_combination (E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2 - 1) * h)

/-- **Completeness of the $y$-addition denominator**: for all $P, Q \in E_{a,d}(K)$ on a complete
twisted Edwards curve, $1 - d x_1 x_2 y_1 y_2 \ne 0$. -/
theorem one_sub_d_mul_ne_zero (P Q : E.Point) :
    1 - E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2 ≠ 0 := fun h ↦
  E.eps_sq_ne_one P Q (by linear_combination -(E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2 + 1) * h)

/-- Unified rational addition on a complete twisted Edwards curve preserves the curve equation for
all $P, Q \in E_{a,d}(K)$. -/
theorem equation_add (P Q : E.Point) :
    E.Equation
      ((P.1.1 * Q.1.2 + P.1.2 * Q.1.1) / (1 + E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2))
      ((P.1.2 * Q.1.2 - E.a * P.1.1 * Q.1.1) / (1 - E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2)) := by
  have hdx2 : (1 + E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (E.one_add_d_mul_ne_zero P Q)
  have hdy2 : (1 - E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (E.one_sub_d_mul_ne_zero P Q)
  set a := E.a; set d := E.d
  set x₁ := P.1.1; set y₁ := P.1.2; set x₂ := Q.1.1; set y₂ := Q.1.2
  have h₁ : a * x₁ ^ 2 + y₁ ^ 2 = 1 + d * x₁ ^ 2 * y₁ ^ 2 := (E.equation_iff _ _).mp P.2
  have h₂ : a * x₂ ^ 2 + y₂ ^ 2 = 1 + d * x₂ ^ 2 * y₂ ^ 2 := (E.equation_iff _ _).mp Q.2
  rw [equation_iff]
  rw [div_pow, div_pow]
  have hclear : ∀ u v w z : K, w ≠ 0 → z ≠ 0 → a * u * z + v * w = w * z + d * u * v →
      a * (u / w) + v / z = 1 + d * (u / w) * (v / z) := by
    intro u v w z hw hz h; field_simp; linear_combination h
  apply hclear _ _ _ _ hdx2 hdy2
  linear_combination
    (y₂ ^ 4 - 2 * d * x₂ ^ 2 * y₂ ^ 2 - d * y₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 -
      d ^ 2 * x₂ ^ 4 * y₂ ^ 4 + d ^ 2 * y₁ ^ 2 * x₂ ^ 4 * y₂ ^ 4 +
      d ^ 3 * x₁ ^ 2 * y₁ ^ 2 * x₂ ^ 4 * y₂ ^ 4 + 4 * a * x₂ ^ 2 * y₂ ^ 2 -
      2 * a * x₂ ^ 2 * y₂ ^ 4 + 2 * a * d * x₂ ^ 4 * y₂ ^ 4 -
      a * d * y₁ ^ 2 * x₂ ^ 4 * y₂ ^ 2 - a * d * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 +
      a * d ^ 2 * x₁ ^ 2 * x₂ ^ 4 * y₂ ^ 4 + a ^ 2 * x₂ ^ 4 -
      2 * a ^ 2 * x₂ ^ 4 * y₂ ^ 2 - a ^ 2 * d * x₁ ^ 2 * x₂ ^ 4 * y₂ ^ 2) * h₁ +
    (1 + y₂ ^ 2 - y₁ ^ 2 * y₂ ^ 2 + d * x₂ ^ 2 * y₂ ^ 2 -
      2 * d * y₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 + d * y₁ ^ 4 * x₂ ^ 2 * y₂ ^ 2 +
      a * x₂ ^ 2 - 2 * a * x₂ ^ 2 * y₂ ^ 2 - a * y₁ ^ 2 * x₂ ^ 2 +
      2 * a * y₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 - a * x₁ ^ 2 * y₂ ^ 2 -
      2 * a * d * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 - a ^ 2 * x₁ ^ 2 * x₂ ^ 2 +
      2 * a ^ 2 * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 + a ^ 2 * d * x₁ ^ 4 * x₂ ^ 2 * y₂ ^ 2) * h₂

/-- Unified rational point addition on a complete twisted Edwards curve $E_{a,d}(K)$. -/
noncomputable instance instAddPoint : Add E.Point where
  add P Q :=
    ⟨(((P.1.1 * Q.1.2 + P.1.2 * Q.1.1) / (1 + E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2)),
      ((P.1.2 * Q.1.2 - E.a * P.1.1 * Q.1.1) / (1 - E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2))),
     E.equation_add P Q⟩

/-- The $x$-coordinate of the unified sum $P + Q$ on a complete twisted Edwards curve. -/
@[simp, grind =] theorem fst_add (P Q : E.Point) :
    (P + Q).1.1 = (P.1.1 * Q.1.2 + P.1.2 * Q.1.1) / (1 + E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2) :=
  (rfl)

/-- The $y$-coordinate of the unified sum $P + Q$ on a complete twisted Edwards curve. -/
@[simp, grind =] theorem snd_add (P Q : E.Point) :
    (P + Q).1.2 =
      (P.1.2 * Q.1.2 - E.a * P.1.1 * Q.1.1) / (1 - E.d * P.1.1 * Q.1.1 * P.1.2 * Q.1.2) :=
  (rfl)

/-- Right neutrality of $O = (0, 1)$ for unified rational addition on $E_{a,d}(K)$. -/
protected theorem add_zero (P : E.Point) : P + 0 = P := by ext <;> simp

/-- Left neutrality of $O = (0, 1)$ for unified rational addition on $E_{a,d}(K)$. -/
protected theorem zero_add (P : E.Point) : 0 + P = P := by ext <;> simp

/-- Left inverse law $(-P) + P = O$ for unified rational addition on $E_{a,d}(K)$. -/
protected theorem neg_add_cancel (P : E.Point) : -P + P = 0 := by
  have hden : 1 + E.d * P.1.1 ^ 2 * P.1.2 ^ 2 ≠ 0 := by
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using E.one_sub_d_mul_ne_zero (-P) P
  ext
  · simp only [fst_add, neg_fst, neg_snd, zero_fst]
    rw [show -P.1.1 * P.1.2 + P.1.2 * P.1.1 = 0 by ring, zero_div]
  · simp only [snd_add, neg_fst, neg_snd, zero_snd]
    rw [show P.1.2 * P.1.2 - E.a * -P.1.1 * P.1.1 = E.a * P.1.1 ^ 2 + P.1.2 ^ 2 by ring,
      show 1 - E.d * -P.1.1 * P.1.1 * P.1.2 * P.1.2 = 1 + E.d * P.1.1 ^ 2 * P.1.2 ^ 2 by ring,
      (E.equation_iff _ _).mp P.2, div_self hden]

/-- Commutativity of unified rational addition on $E_{a,d}(K)$. -/
protected theorem add_comm (P Q : E.Point) : P + Q = Q + P := by
  ext <;> simp only [fst_add, snd_add] <;> (congr 1 <;> ring)

/-- Adding the distinguished two-torsion point $T_0 = (0, -1)$ negates both coordinates. -/
theorem add_twoTorsionPoint (P : E.Point) :
    P + E.twoTorsionPoint = ⟨(-P.1.1, -P.1.2), P.2.neg.neg_snd⟩ := by ext <;> simp

/-- The distinguished two-torsion point satisfies $T_0 + T_0 = O$. -/
@[simp] theorem twoTorsionPoint_add_self : E.twoTorsionPoint + E.twoTorsionPoint = 0 := by
  ext <;> simp

/-! ### Non-vanishing away from $\{O, T_0\}$ and $\{\infty, (0, 0)\}$ -/

omit [E.IsComplete] in
/-- A rational point $P \in E_{a,d}(K)$ has $x = 0$ if and only if $P = O$ or $P = T_0$. -/
theorem fst_eq_zero_iff (P : E.Point) : P.1.1 = 0 ↔ P = 0 ∨ P = E.twoTorsionPoint := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hy : P.1.2 ^ 2 = 1 := by
    have heq := P.2; rw [equation_iff, hx] at heq; linear_combination heq
  exact (sq_eq_one_iff.mp hy).imp (fun hy1 ↦ Point.ext hx hy1)
    (fun hy2 ↦ Point.ext (hx.trans E.twoTorsionPoint_fst.symm)
      (hy2.trans E.twoTorsionPoint_snd.symm))

omit [E.IsComplete] in
/-- Every point $(x, y) \in E_{a,d}(K) \setminus \{O, T_0\}$ has $x \ne 0$. -/
theorem fst_ne_zero_of_ne {P : E.Point} (hP0 : P ≠ 0) (hPT : P ≠ E.twoTorsionPoint) :
    P.1.1 ≠ 0 := fun hx ↦ ((E.fst_eq_zero_iff P).mp hx).elim hP0 hPT

/-- A rational point $P \in E_{a,d}(K)$ has $y = 1$ if and only if $P = O$. -/
theorem snd_eq_one_iff (P : E.Point) : P.1.2 = 1 ↔ P = 0 := by
  refine ⟨fun hy ↦ Point.ext ?_ hy, fun h ↦ h ▸ rfl⟩
  have heq := P.2; rw [equation_iff, hy] at heq
  exact sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show (E.a - E.d) * P.1.1 ^ 2 = 0 by linear_combination heq)).resolve_left
      IsElliptic.isUnit_sub.ne_zero)

/-- A rational point $P \in E_{a,d}(K)$ has $y = -1$ if and only if $P = T_0$. -/
theorem snd_eq_neg_one_iff (P : E.Point) : P.1.2 = -1 ↔ P = E.twoTorsionPoint := by
  refine ⟨fun hy ↦ Point.ext ?_ (hy.trans E.twoTorsionPoint_snd.symm),
    fun h ↦ h ▸ E.twoTorsionPoint_snd⟩
  have heq := P.2; rw [equation_iff, hy] at heq
  have hx0 : P.1.1 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show (E.a - E.d) * P.1.1 ^ 2 = 0 by linear_combination heq)).resolve_left
      IsElliptic.isUnit_sub.ne_zero)
  exact hx0.trans E.twoTorsionPoint_fst.symm

/-- Every point $(x, y) \in E_{a,d}(K) \setminus \{O\}$ satisfies $1 - y \ne 0$. -/
theorem one_sub_snd_ne_zero {P : E.Point} (hP0 : P ≠ 0) : 1 - P.1.2 ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm ((E.snd_eq_one_iff P).not.mpr hP0))

/-- Every point $(x, y) \in E_{a,d}(K) \setminus \{T_0\}$ satisfies $1 + y \ne 0$. -/
theorem one_add_snd_ne_zero {P : E.Point} (hPT : P ≠ E.twoTorsionPoint) : 1 + P.1.2 ≠ 0 :=
  fun h ↦ hPT ((E.snd_eq_neg_one_iff P).mp (by linear_combination h))

/-- On the associated Montgomery model $M(E_{a,d})$ of a complete twisted Edwards curve, no affine
point has $Y = 0$ except the distinguished two-torsion point $(0, 0)$. -/
theorem montgomery_Y_ne_zero {X Y : K}
    (h : E.toMontgomeryModel.toAffine.Nonsingular X Y) (hX : X ≠ 0) : Y ≠ 0 := by
  intro hY
  have heq : Y ^ 2 = X ^ 3 + E.montgomeryA * E.montgomeryB * X ^ 2 + E.montgomeryB ^ 2 * X := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h.1
  rw [hY] at heq
  have hsub : E.a - E.d ≠ 0 := IsElliptic.isUnit_sub.ne_zero
  obtain ⟨s, hs⟩ := hC.isSquare_a
  have hs0 : s ≠ 0 := fun h0 ↦ hC.a_ne_zero (by simp [hs, h0])
  have hquad : X ^ 2 + E.montgomeryA * E.montgomeryB * X + E.montgomeryB ^ 2 = 0 :=
    mul_left_cancel₀ hX (by linear_combination -heq)
  have hdisc : (2 * X + E.montgomeryA * E.montgomeryB) ^ 2 =
      E.d * (4 * s * E.montgomeryB / (E.a - E.d)) ^ 2 := by
    have hsq : E.montgomeryA ^ 2 - 4 = 16 * E.a * E.d / (E.a - E.d) ^ 2 := by
      rw [E.montgomeryA_eq_div, eq_div_iff (pow_ne_zero 2 hsub)]; field_simp [hsub]; ring
    rw [div_pow, show (2 * X + E.montgomeryA * E.montgomeryB) ^ 2 =
        4 * (X ^ 2 + E.montgomeryA * E.montgomeryB * X + E.montgomeryB ^ 2) +
        E.montgomeryB ^ 2 * (E.montgomeryA ^ 2 - 4) by ring, hquad, mul_zero, zero_add, hsq, hs]
    ring
  have hw : 4 * s * E.montgomeryB / (E.a - E.d) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero E.four_ne_zero_of_elliptic hs0) E.montgomeryB_ne_zero)
      hsub
  refine hC.not_isSquare_d ⟨(2 * X + E.montgomeryA * E.montgomeryB) /
      (4 * s * E.montgomeryB / (E.a - E.d)), ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hw), hdisc]

/-- On the associated Montgomery model $M(E_{a,d})$ of a complete twisted Edwards curve, every
affine point $(X, Y)$ satisfies $X + B(E_{a,d}) \ne 0$. -/
theorem montgomery_X_add_B_ne_zero {X Y : K}
    (h : E.toMontgomeryModel.toAffine.Nonsingular X Y) : X + E.montgomeryB ≠ 0 := by
  intro hXB
  have heq : Y ^ 2 = X ^ 3 + E.montgomeryA * E.montgomeryB * X ^ 2 + E.montgomeryB ^ 2 * X := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h.1
  rw [show X = -E.montgomeryB by linear_combination hXB] at heq
  have hsub : E.a - E.d ≠ 0 := IsElliptic.isUnit_sub.ne_zero
  have hd_sq : Y ^ 2 = E.d * (16 / (E.a - E.d) ^ 2) ^ 2 := by
    rw [heq, E.montgomeryA_eq_div, E.montgomeryB_eq_div]; field_simp [hsub]; ring
  have hw : (16 : K) / (E.a - E.d) ^ 2 ≠ 0 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num]
    exact div_ne_zero (pow_ne_zero 4 hC.two_ne_zero) (pow_ne_zero 2 hsub)
  refine hC.not_isSquare_d ⟨Y / (16 / (E.a - E.d) ^ 2), ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hw), hd_sq]

/-- For any rational point $(x, y) \in E_{a,d}(K) \setminus \{O, T_0\}$, its birational image
$(B(1+y)/(1-y),\, B^2(1+y)/((1-y)x))$ is a nonsingular affine point on $M(E_{a,d})$. -/
theorem toMontgomery_nonsingular {P : E.Point} (hP0 : P ≠ 0) (hPT : P ≠ E.twoTorsionPoint) :
    E.toMontgomeryModel.toAffine.Nonsingular
      (E.montgomeryB * (1 + P.1.2) / (1 - P.1.2))
      (E.montgomeryB ^ 2 * (1 + P.1.2) / ((1 - P.1.2) * P.1.1)) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
    show E.montgomeryB * (1 + P.1.2) / (1 - P.1.2) =
      E.montgomeryB * ((1 + P.1.2) / (1 - P.1.2)) by ring,
    show E.montgomeryB ^ 2 * (1 + P.1.2) / ((1 - P.1.2) * P.1.1) =
      E.montgomeryB ^ 2 * ((1 + P.1.2) / ((1 - P.1.2) * P.1.1)) by ring,
    TauCeti.Montgomery.equation_model_iff E.montgomeryB_ne_zero, E.montgomeryA_eq_div,
    E.montgomeryB_eq_div]
  have hx := E.fst_ne_zero_of_ne hP0 hPT
  have hy1 := E.one_sub_snd_ne_zero hP0
  have hsub : E.a - E.d ≠ 0 := IsElliptic.isUnit_sub.ne_zero
  have heq : E.a * P.1.1 ^ 2 + P.1.2 ^ 2 = 1 + E.d * P.1.1 ^ 2 * P.1.2 ^ 2 :=
    (E.equation_iff _ _).mp P.2
  field_simp [hx, hy1, hsub]
  linear_combination -4 * (1 + P.1.2) * heq

/-- For any affine point $(X, Y)$ on $M(E_{a,d})$ with $X \ne 0$, its inverse birational image
$(B X / Y,\, (X - B)/(X + B))$ satisfies the twisted Edwards equation of $E_{a,d}$. -/
theorem ofMontgomery_equation {X Y : K}
    (h : E.toMontgomeryModel.toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    E.Equation (E.montgomeryB * X / Y) ((X - E.montgomeryB) / (X + E.montgomeryB)) := by
  have hY := E.montgomery_Y_ne_zero h hX
  have hXB := E.montgomery_X_add_B_ne_zero h
  have hB := E.montgomeryB_ne_zero
  have heq : Y ^ 2 = X ^ 3 + E.montgomeryA * E.montgomeryB * X ^ 2 + E.montgomeryB ^ 2 * X := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h.1
  rw [equation_iff, E.montgomery_a_eq_div, E.montgomery_d_eq_div]
  field_simp [hY, hXB, hB]
  linear_combination -4 * E.montgomeryB * X * heq

private noncomputable def toMontgomeryFun [DecidableEq K] (P : E.Point) :
    E.toMontgomeryModel.toAffine.Point :=
  if hP0 : P = 0 then 0
  else if hPT : P = E.twoTorsionPoint then
    TauCeti.Montgomery.twoTorsionPoint E.montgomeryA E.montgomeryB_ne_zero
  else
    .some (E.montgomeryB * (1 + P.1.2) / (1 - P.1.2))
      (E.montgomeryB ^ 2 * (1 + P.1.2) / ((1 - P.1.2) * P.1.1))
      (E.toMontgomery_nonsingular hP0 hPT)

private noncomputable def ofMontgomeryFun [DecidableEq K]
    (Q : E.toMontgomeryModel.toAffine.Point) : E.Point :=
  match Q with
  | .zero => 0
  | .some X Y h =>
    if hX : X = 0 then E.twoTorsionPoint
    else ⟨(E.montgomeryB * X / Y, (X - E.montgomeryB) / (X + E.montgomeryB)),
      E.ofMontgomery_equation h hX⟩

private lemma ofMontgomeryFun_toMontgomeryFun [DecidableEq K] (P : E.Point) :
    E.ofMontgomeryFun (E.toMontgomeryFun P) = P := by
  by_cases hP0 : P = 0
  · subst hP0; rw [show E.toMontgomeryFun 0 = 0 from dite_eq_left rfl]; rfl
  by_cases hPT : P = E.twoTorsionPoint
  · subst hPT
    have hT : E.toMontgomeryFun E.twoTorsionPoint =
        TauCeti.Montgomery.twoTorsionPoint E.montgomeryA E.montgomeryB_ne_zero := by
      rw [toMontgomeryFun]; rw [dite_eq_right hP0, dite_eq_left rfl]
    rw [hT, TauCeti.Montgomery.twoTorsionPoint_def, ofMontgomeryFun, dite_eq_left rfl]
  have hx := E.fst_ne_zero_of_ne hP0 hPT
  have hy1 := E.one_sub_snd_ne_zero hP0
  have hy2 := E.one_add_snd_ne_zero hPT
  have hB := E.montgomeryB_ne_zero
  have h2 := hC.two_ne_zero
  have hX0 : E.montgomeryB * (1 + P.1.2) / (1 - P.1.2) ≠ 0 :=
    div_ne_zero (mul_ne_zero hB hy2) hy1
  have hgen : E.toMontgomeryFun P =
      .some (E.montgomeryB * (1 + P.1.2) / (1 - P.1.2))
        (E.montgomeryB ^ 2 * (1 + P.1.2) / ((1 - P.1.2) * P.1.1))
        (E.toMontgomery_nonsingular hP0 hPT) := by
    rw [toMontgomeryFun]; rw [dite_eq_right hP0, dite_eq_right hPT]
  rw [hgen, ofMontgomeryFun, dite_eq_right hX0]
  ext <;> dsimp only
  · field_simp [hB, hy2, hy1, hx]
  · have hXB_eq : E.montgomeryB * (1 + P.1.2) / (1 - P.1.2) + E.montgomeryB =
        2 * E.montgomeryB / (1 - P.1.2) := by rw [eq_div_iff hy1]; field_simp [hy1]; ring
    have hXB_sub : E.montgomeryB * (1 + P.1.2) / (1 - P.1.2) - E.montgomeryB =
        2 * E.montgomeryB * P.1.2 / (1 - P.1.2) := by rw [eq_div_iff hy1]; field_simp [hy1]; ring
    rw [hXB_sub, hXB_eq, div_div_div_cancel_right₀ hy1, mul_div_cancel_left₀ _ (mul_ne_zero h2 hB)]

private lemma toMontgomeryFun_ofMontgomeryFun [DecidableEq K]
    (Q : E.toMontgomeryModel.toAffine.Point) :
    E.toMontgomeryFun (E.ofMontgomeryFun Q) = Q := by
  rcases Q with _ | ⟨X, Y, h⟩
  · exact dite_eq_left rfl
  by_cases hX : X = 0
  · rw [(TauCeti.Montgomery.some_eq_twoTorsionPoint_iff E.montgomeryB_ne_zero h).mpr hX,
      TauCeti.Montgomery.twoTorsionPoint_def, ofMontgomeryFun, dite_eq_left rfl]
    rw [toMontgomeryFun]
    rw [dite_eq_right (E.twoTorsionPoint_ne_zero hC.two_ne_zero.isUnit), dite_eq_left rfl,
      TauCeti.Montgomery.twoTorsionPoint_def]
  have hY := E.montgomery_Y_ne_zero h hX
  have hXB := E.montgomery_X_add_B_ne_zero h
  have hB := E.montgomeryB_ne_zero
  have h2 := hC.two_ne_zero
  set P : E.Point := ⟨(E.montgomeryB * X / Y, (X - E.montgomeryB) / (X + E.montgomeryB)),
    E.ofMontgomery_equation h hX⟩
  have hPx : P.1.1 ≠ 0 := div_ne_zero (mul_ne_zero hB hX) hY
  have hP0 : P ≠ 0 := fun h0 ↦ hPx ((congrArg (·.1.1) h0).trans E.zero_fst)
  have hPT : P ≠ E.twoTorsionPoint :=
    fun hT ↦ hPx ((congrArg (·.1.1) hT).trans E.twoTorsionPoint_fst)
  rw [show E.ofMontgomeryFun (.some X Y h) = P by rw [ofMontgomeryFun, dite_eq_right hX]]
  rw [toMontgomeryFun]
  rw [dite_eq_right hP0, dite_eq_right hPT, WeierstrassCurve.Affine.Point.some.injEq]
  have h1py : 1 + (X - E.montgomeryB) / (X + E.montgomeryB) = 2 * X / (X + E.montgomeryB) := by
    rw [eq_div_iff hXB]; field_simp [hXB]; ring
  have h1my : 1 - (X - E.montgomeryB) / (X + E.montgomeryB) =
      2 * E.montgomeryB / (X + E.montgomeryB) := by rw [eq_div_iff hXB]; field_simp [hXB]; ring
  have hratio_y : (1 + P.1.2) / (1 - P.1.2) = X / E.montgomeryB := by
    dsimp only [P]; rw [h1py, h1my, div_div_div_cancel_right₀ hXB, mul_div_mul_left _ _ h2]
  refine ⟨by rw [mul_div_assoc, hratio_y, mul_div_cancel₀ _ hB], ?_⟩
  rw [← div_div, mul_div_assoc, hratio_y]; dsimp only [P]; field_simp [hB, hX, hY]

private lemma ofMontgomeryFun_neg [DecidableEq K] (Q : E.toMontgomeryModel.toAffine.Point) :
    E.ofMontgomeryFun (-Q) = -E.ofMontgomeryFun Q := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change E.ofMontgomeryFun 0 = -(0 : E.Point); simp [ofMontgomeryFun]
  by_cases hX : X = 0
  · rw [WeierstrassCurve.Affine.Point.neg_some, ofMontgomeryFun, ofMontgomeryFun,
      dite_eq_left hX, dite_eq_left hX, neg_twoTorsionPoint]
  · rw [WeierstrassCurve.Affine.Point.neg_some, ofMontgomeryFun, ofMontgomeryFun,
      dite_eq_right hX, dite_eq_right hX]
    ext
    · simp only [neg_fst, WeierstrassCurve.Affine.negY, TauCeti.Montgomery.model_a₁,
        TauCeti.Montgomery.model_a₃, zero_mul, sub_zero, div_neg]
    · rfl

private lemma ofMontgomeryFun_add_twoTorsion [DecidableEq K]
    {X Y : K} (h : E.toMontgomeryModel.toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    E.ofMontgomeryFun (.some X Y h +
        TauCeti.Montgomery.twoTorsionPoint E.montgomeryA E.montgomeryB_ne_zero) =
      E.ofMontgomeryFun (.some X Y h) + E.twoTorsionPoint := by
  have hY := E.montgomery_Y_ne_zero h hX
  have hB := E.montgomeryB_ne_zero
  have hXB := E.montgomery_X_add_B_ne_zero h
  have heq : Y ^ 2 = X ^ 3 + E.montgomeryA * E.montgomeryB * X ^ 2 + E.montgomeryB ^ 2 * X := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h.1
  rw [TauCeti.Montgomery.twoTorsionPoint_def, WeierstrassCurve.Affine.Point.add_of_X_ne hX]
  have hslope : E.toMontgomeryModel.toAffine.slope X 0 Y 0 = Y / X := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX, sub_zero, sub_zero]
  have haddX : E.toMontgomeryModel.toAffine.addX X 0 (Y / X) = E.montgomeryB ^ 2 / X := by
    simp only [WeierstrassCurve.Affine.addX, TauCeti.Montgomery.model_a₁,
      TauCeti.Montgomery.model_a₂, zero_mul, add_zero, sub_zero]
    field_simp [hX]; linear_combination heq
  have haddY : E.toMontgomeryModel.toAffine.addY X 0 Y (Y / X) =
      -(E.montgomeryB ^ 2 * Y) / X ^ 2 := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, haddX, TauCeti.Montgomery.model_a₁,
      TauCeti.Montgomery.model_a₃, zero_mul, sub_zero]
    field_simp [hX]; ring
  have hX3_ne : E.toMontgomeryModel.toAffine.addX X 0
      (E.toMontgomeryModel.toAffine.slope X 0 Y 0) ≠ 0 := by
    rw [hslope, haddX]; exact div_ne_zero (pow_ne_zero 2 hB) hX
  rw [ofMontgomeryFun, dite_eq_right hX3_ne, ofMontgomeryFun, dite_eq_right hX, add_twoTorsionPoint]
  ext <;> dsimp only
  · rw [hslope, haddX, haddY]; field_simp [hX, hY, hB]
  · rw [hslope, haddX]
    have hnum_sub : E.montgomeryB ^ 2 / X - E.montgomeryB =
        E.montgomeryB * (E.montgomeryB - X) / X := by rw [eq_div_iff hX]; field_simp [hX]
    have hnum_add : E.montgomeryB ^ 2 / X + E.montgomeryB =
        E.montgomeryB * (X + E.montgomeryB) / X := by
      rw [eq_div_iff hX, add_mul, div_mul_cancel₀ _ hX]; ring
    rw [hnum_sub, hnum_add, div_div_div_cancel_right₀ hX, mul_div_mul_left _ _ hB]
    field_simp [hXB]; ring

private lemma edwards_add_ofMontgomery
    {X₁ Y₁ X₂ Y₂ : K} (h₁ : E.toMontgomeryModel.toAffine.Nonsingular X₁ Y₁)
    (h₂ : E.toMontgomeryModel.toAffine.Nonsingular X₂ Y₂) (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0) :
    let B := E.montgomeryB
    let A := E.montgomeryA
    let P₁ : E.Point := ⟨(B * X₁ / Y₁, (X₁ - B) / (X₁ + B)), E.ofMontgomery_equation h₁ hX₁⟩
    let P₂ : E.Point := ⟨(B * X₂ / Y₂, (X₂ - B) / (X₂ + B)), E.ofMontgomery_equation h₂ hX₂⟩
    let Nx := B * (X₁ * (X₂ - B) * (X₁ + B) * Y₂ + X₂ * (X₁ - B) * (X₂ + B) * Y₁)
    let Dx := Y₁ * Y₂ * (X₁ + B) * (X₂ + B) + B * (A - 2) * X₁ * X₂ * (X₁ - B) * (X₂ - B)
    let Ny := (X₁ - B) * (X₂ - B) * Y₁ * Y₂ - B * (A + 2) * X₁ * X₂ * (X₁ + B) * (X₂ + B)
    let Dy := Y₁ * Y₂ * (X₁ + B) * (X₂ + B) - B * (A - 2) * X₁ * X₂ * (X₁ - B) * (X₂ - B)
    (P₁ + P₂).1.1 = Nx / Dx ∧ Dx ≠ 0 ∧ (P₁ + P₂).1.2 = Ny / Dy ∧ Dy ≠ 0 := by
  dsimp only
  have hY₁ := E.montgomery_Y_ne_zero h₁ hX₁; have hY₂ := E.montgomery_Y_ne_zero h₂ hX₂
  have hXB₁ := E.montgomery_X_add_B_ne_zero h₁; have hXB₂ := E.montgomery_X_add_B_ne_zero h₂
  have hB := E.montgomeryB_ne_zero
  have hd_prod : Y₁ * Y₂ * (X₁ + E.montgomeryB) * (X₂ + E.montgomeryB) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hY₁ hY₂) hXB₁) hXB₂
  set B := E.montgomeryB; set A := E.montgomeryA
  set P₁ : E.Point := ⟨(B * X₁ / Y₁, (X₁ - B) / (X₁ + B)), E.ofMontgomery_equation h₁ hX₁⟩
  set P₂ : E.Point := ⟨(B * X₂ / Y₂, (X₂ - B) / (X₂ + B)), E.ofMontgomery_equation h₂ hX₂⟩
  have hdx := E.one_add_d_mul_ne_zero P₁ P₂; have hdy := E.one_sub_d_mul_ne_zero P₁ P₂
  have hnx : P₁.1.1 * P₂.1.2 + P₁.1.2 * P₂.1.1 =
      B * (X₁ * (X₂ - B) * (X₁ + B) * Y₂ + X₂ * (X₁ - B) * (X₂ + B) * Y₁) /
        (Y₁ * Y₂ * (X₁ + B) * (X₂ + B)) := by
    dsimp only [P₁, P₂]; field_simp
  have hd_eq : E.d = (A - 2) / B := E.montgomery_d_eq_div
  have ha_eq : E.a = (A + 2) / B := E.montgomery_a_eq_div
  have hdx_eq : 1 + E.d * P₁.1.1 * P₂.1.1 * P₁.1.2 * P₂.1.2 =
      (Y₁ * Y₂ * (X₁ + B) * (X₂ + B) + B * (A - 2) * X₁ * X₂ * (X₁ - B) * (X₂ - B)) /
        (Y₁ * Y₂ * (X₁ + B) * (X₂ + B)) := by
    dsimp only [P₁, P₂]; rw [hd_eq]; field_simp
  have hny : P₁.1.2 * P₂.1.2 - E.a * P₁.1.1 * P₂.1.1 =
      ((X₁ - B) * (X₂ - B) * Y₁ * Y₂ - B * (A + 2) * X₁ * X₂ * (X₁ + B) * (X₂ + B)) /
        (Y₁ * Y₂ * (X₁ + B) * (X₂ + B)) := by
    dsimp only [P₁, P₂]; rw [ha_eq]; field_simp
  have hdy_eq : 1 - E.d * P₁.1.1 * P₂.1.1 * P₁.1.2 * P₂.1.2 =
      (Y₁ * Y₂ * (X₁ + B) * (X₂ + B) - B * (A - 2) * X₁ * X₂ * (X₁ - B) * (X₂ - B)) /
        (Y₁ * Y₂ * (X₁ + B) * (X₂ + B)) := by
    dsimp only [P₁, P₂]; rw [hd_eq]; field_simp
  refine ⟨?_, fun hz ↦ hdx (by rw [hdx_eq, hz, zero_div]), ?_,
    fun hz ↦ hdy (by rw [hdy_eq, hz, zero_div])⟩
  · rw [fst_add, hnx, hdx_eq, div_div_div_cancel_right₀ hd_prod]
  · rw [snd_add, hny, hdy_eq, div_div_div_cancel_right₀ hd_prod]

private lemma ofMontgomeryFun_add_secant [DecidableEq K]
    {X₁ Y₁ X₂ Y₂ : K} (h₁ : E.toMontgomeryModel.toAffine.Nonsingular X₁ Y₁)
    (h₂ : E.toMontgomeryModel.toAffine.Nonsingular X₂ Y₂)
    (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0) (hX12 : X₁ ≠ X₂)
    (hX3 : E.toMontgomeryModel.toAffine.addX X₁ X₂
      (E.toMontgomeryModel.toAffine.slope X₁ X₂ Y₁ Y₂) ≠ 0) :
    E.ofMontgomeryFun (.some X₁ Y₁ h₁ + .some X₂ Y₂ h₂) =
      E.ofMontgomeryFun (.some X₁ Y₁ h₁) + E.ofMontgomeryFun (.some X₂ Y₂ h₂) := by
  have e₁ : Y₁ ^ 2 = X₁ ^ 3 + E.montgomeryA * E.montgomeryB * X₁ ^ 2 + E.montgomeryB ^ 2 * X₁ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h₁.1
  have e₂ : Y₂ ^ 2 = X₂ ^ 3 + E.montgomeryA * E.montgomeryB * X₂ ^ 2 + E.montgomeryB ^ 2 * X₂ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h₂.1
  set A := E.montgomeryA; set B := E.montgomeryB
  set ℓ := E.toMontgomeryModel.toAffine.slope X₁ X₂ Y₁ Y₂
  set X₃ := E.toMontgomeryModel.toAffine.addX X₁ X₂ ℓ
  set Y₃ := E.toMontgomeryModel.toAffine.addY X₁ X₂ Y₁ ℓ
  have hns₃ : E.toMontgomeryModel.toAffine.Nonsingular X₃ Y₃ :=
    WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h ↦ hX12 h.1)
  have hY₃ := E.montgomery_Y_ne_zero hns₃ hX3; have hXB₃ := E.montgomery_X_add_B_ne_zero hns₃
  have hXdiff : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX12
  have hden_v : X₁ * X₂ * (X₁ - X₂) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hX₁ hX₂) (pow_ne_zero 2 hXdiff)
  have hden_v3 : X₁ * X₂ * (X₁ - X₂) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hX₁ hX₂) (pow_ne_zero 3 hXdiff)
  have hℓ : ℓ = (Y₁ - Y₂) / (X₁ - X₂) := WeierstrassCurve.Affine.slope_of_X_ne hX12
  have hVieta : X₃ = (X₁ * Y₂ - X₂ * Y₁) ^ 2 / (X₁ * X₂ * (X₁ - X₂) ^ 2) := by
    dsimp only [X₃]
    rw [WeierstrassCurve.Affine.addX, hℓ, TauCeti.Montgomery.model_a₁,
      TauCeti.Montgomery.model_a₂, eq_div_iff hden_v]
    field_simp [hXdiff]; linear_combination (X₁ * X₂ - X₂ ^ 2) * e₁ + (X₁ * X₂ - X₁ ^ 2) * e₂
  set D_sec := (X₁ + X₂) * Y₁ * Y₂ - X₁ * X₂ * (2 * (X₁ * X₂ + B ^ 2) + A * B * (X₁ + X₂))
  have hY₃_eq : Y₃ = -(X₁ * Y₂ - X₂ * Y₁) * D_sec / (X₁ * X₂ * (X₁ - X₂) ^ 3) := by
    change -(ℓ * (X₃ - X₁) + Y₁) - E.toMontgomeryModel.a₁ * X₃ - E.toMontgomeryModel.a₃ = _
    rw [hVieta, hℓ, TauCeti.Montgomery.model_a₁, TauCeti.Montgomery.model_a₃, eq_div_iff hden_v3]
    field_simp [hX₁, hX₂, hXdiff]; dsimp only [D_sec]
    linear_combination (X₁ * Y₂ - X₂ * Y₁) * (X₂ * e₁ + X₁ * e₂)
  rcases E.edwards_add_ofMontgomery h₁ h₂ hX₁ hX₂ with ⟨hed_x, hDx, hed_y, hDy⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hX12, ofMontgomeryFun, dite_eq_right hX3,
    ofMontgomeryFun, dite_eq_right hX₁, ofMontgomeryFun, dite_eq_right hX₂]
  ext
  · change B * X₃ / Y₃ = _
    have hD_sec : D_sec ≠ 0 := fun hz ↦ hY₃ (by rw [hY₃_eq, hz, mul_zero, zero_div])
    have hratio : B * X₃ / Y₃ = -B * (X₁ * Y₂ - X₂ * Y₁) * (X₁ - X₂) / D_sec := by
      rw [div_eq_div_iff hY₃ hD_sec, hVieta, hY₃_eq]; field_simp [hX₁, hX₂, hXdiff]
    rw [hratio, hed_x, div_eq_div_iff hD_sec hDx]
    dsimp only [D_sec]
    linear_combination -2 * B * X₁ * X₂ * (X₂ ^ 2 - B ^ 2) * Y₂ * e₁ -
      2 * B * X₁ * X₂ * (X₁ ^ 2 - B ^ 2) * Y₁ * e₂
  · change (X₃ - B) / (X₃ + B) = _
    set M_base := (X₁ + X₂) * (X₁ * X₂ + B ^ 2) + 2 * A * B * X₁ * X₂ - 2 * Y₁ * Y₂
    have hnum_sq : (X₁ * Y₂ - X₂ * Y₁) ^ 2 = X₁ * X₂ * M_base := by
      dsimp only [M_base]; linear_combination X₂ ^ 2 * e₁ + X₁ ^ 2 * e₂
    have hX3_red : X₃ = M_base / (X₁ - X₂) ^ 2 := by
      rw [hVieta, hnum_sq, mul_div_mul_left _ _ (mul_ne_zero hX₁ hX₂)]
    have hX3B_add : X₃ + B = (M_base + B * (X₁ - X₂) ^ 2) / (X₁ - X₂) ^ 2 := by
      rw [hX3_red, eq_div_iff (pow_ne_zero 2 hXdiff)]; field_simp [hXdiff]
    have hX3B_sub : X₃ - B = (M_base - B * (X₁ - X₂) ^ 2) / (X₁ - X₂) ^ 2 := by
      rw [hX3_red, eq_div_iff (pow_ne_zero 2 hXdiff)]; field_simp [hXdiff]
    have hMp : M_base + B * (X₁ - X₂) ^ 2 ≠ 0 := fun hz ↦ hXB₃ (by rw [hX3B_add, hz, zero_div])
    rw [hX3B_sub, hX3B_add, div_div_div_cancel_right₀ (pow_ne_zero 2 hXdiff), hed_y,
      div_eq_div_iff hMp hDy]
    dsimp only [M_base]
    linear_combination -4 * B * (X₁ + X₂) * Y₂ ^ 2 * e₁ -
      4 * B * (X₁ + X₂) * (X₁ ^ 3 + A * B * X₁ ^ 2 + B ^ 2 * X₁) * e₂

private lemma ofMontgomeryFun_add_tangent [DecidableEq K]
    {X₁ Y₁ : K} (h₁ : E.toMontgomeryModel.toAffine.Nonsingular X₁ Y₁) (hX₁ : X₁ ≠ 0)
    (hX3 : E.toMontgomeryModel.toAffine.addX X₁ X₁
      (E.toMontgomeryModel.toAffine.slope X₁ X₁ Y₁ Y₁) ≠ 0) :
    E.ofMontgomeryFun (.some X₁ Y₁ h₁ + .some X₁ Y₁ h₁) =
      E.ofMontgomeryFun (.some X₁ Y₁ h₁) + E.ofMontgomeryFun (.some X₁ Y₁ h₁) := by
  have hY₁ := E.montgomery_Y_ne_zero h₁ hX₁; have h2 := hC.two_ne_zero
  have e₁ : Y₁ ^ 2 = X₁ ^ 3 + E.montgomeryA * E.montgomeryB * X₁ ^ 2 + E.montgomeryB ^ 2 * X₁ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h₁.1
  set A := E.montgomeryA; set B := E.montgomeryB
  have hy_ne : Y₁ ≠ E.toMontgomeryModel.toAffine.negY X₁ Y₁ := by
    simp only [WeierstrassCurve.Affine.negY, TauCeti.Montgomery.model_a₁,
      TauCeti.Montgomery.model_a₃, zero_mul, sub_zero]
    exact fun hy ↦ mul_ne_zero h2 hY₁ (by linear_combination hy)
  set ℓ := E.toMontgomeryModel.toAffine.slope X₁ X₁ Y₁ Y₁
  set X₃ := E.toMontgomeryModel.toAffine.addX X₁ X₁ ℓ
  set Y₃ := E.toMontgomeryModel.toAffine.addY X₁ X₁ Y₁ ℓ
  have hns₃ : E.toMontgomeryModel.toAffine.Nonsingular X₃ Y₃ :=
    WeierstrassCurve.Affine.nonsingular_add h₁ h₁ (fun h ↦ hy_ne h.2)
  have hY₃ := E.montgomery_Y_ne_zero hns₃ hX3; have hXB₃ := E.montgomery_X_add_B_ne_zero hns₃
  have h2Y : 2 * Y₁ ≠ 0 := mul_ne_zero h2 hY₁
  have h4Y : 4 * Y₁ ^ 2 ≠ 0 :=
    (show (4 : K) * Y₁ ^ 2 = (2 * Y₁) ^ 2 by ring) ▸ pow_ne_zero 2 h2Y
  have h8Y : 8 * Y₁ ^ 3 ≠ 0 :=
    (show (8 : K) * Y₁ ^ 3 = (2 * Y₁) ^ 3 by ring) ▸ pow_ne_zero 3 h2Y
  have hℓ : ℓ = (3 * X₁ ^ 2 + 2 * A * B * X₁ + B ^ 2) / (2 * Y₁) := by
    dsimp only [ℓ]; rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp only [WeierstrassCurve.Affine.negY, TauCeti.Montgomery.model_a₁,
      TauCeti.Montgomery.model_a₂, TauCeti.Montgomery.model_a₃, TauCeti.Montgomery.model_a₄]
    congr 1 <;> ring
  have hX₃_eq : X₃ = (X₁ ^ 2 - B ^ 2) ^ 2 / (4 * Y₁ ^ 2) := by
    dsimp only [X₃]
    rw [WeierstrassCurve.Affine.addX, hℓ, TauCeti.Montgomery.model_a₁,
      TauCeti.Montgomery.model_a₂, eq_div_iff h4Y, div_pow, show (2 * Y₁) ^ 2 = 4 * Y₁ ^ 2 by ring]
    rw [show ((3 * X₁ ^ 2 + 2 * A * B * X₁ + B ^ 2) ^ 2 / (4 * Y₁ ^ 2) +
        0 * ((3 * X₁ ^ 2 + 2 * A * B * X₁ + B ^ 2) / (2 * Y₁)) - A * B - X₁ - X₁) *
        (4 * Y₁ ^ 2) = (3 * X₁ ^ 2 + 2 * A * B * X₁ + B ^ 2) ^ 2 -
        (A * B + 2 * X₁) * (4 * Y₁ ^ 2) by
      rw [zero_mul, add_zero, sub_sub, sub_mul, sub_mul, div_mul_cancel₀ _ h4Y]; ring]
    linear_combination -4 * (A * B + 2 * X₁) * e₁
  set Q_tan := X₁ ^ 4 + 2 * A * B * X₁ ^ 3 + 6 * B ^ 2 * X₁ ^ 2 + 2 * A * B ^ 3 * X₁ + B ^ 4
  have hY₃_eq : Y₃ = (X₁ ^ 2 - B ^ 2) * Q_tan / (8 * Y₁ ^ 3) := by
    change -(ℓ * (X₃ - X₁) + Y₁) - E.toMontgomeryModel.a₁ * X₃ - E.toMontgomeryModel.a₃ = _
    rw [hX₃_eq, hℓ, TauCeti.Montgomery.model_a₁, TauCeti.Montgomery.model_a₃, eq_div_iff h8Y]
    have hsub1 : (X₁ ^ 2 - B ^ 2) ^ 2 / (4 * Y₁ ^ 2) - X₁ =
        ((X₁ ^ 2 - B ^ 2) ^ 2 - 4 * X₁ * Y₁ ^ 2) / (4 * Y₁ ^ 2) := by
      rw [eq_div_iff h4Y, sub_mul, div_mul_cancel₀ _ h4Y]; ring
    rw [hsub1, div_mul_div_comm, show (2 * Y₁) * (4 * Y₁ ^ 2) = 8 * Y₁ ^ 3 by ring,
      zero_mul, sub_zero, sub_zero, neg_mul, add_mul, div_mul_cancel₀ _ h8Y]
    dsimp only [Q_tan]
    linear_combination (4 * X₁ ^ 3 - 4 * B ^ 2 * X₁ - 8 * Y₁ ^ 2) * e₁
  rcases E.edwards_add_ofMontgomery h₁ h₁ hX₁ hX₁ with ⟨hed_x, hDx, hed_y, hDy⟩
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne, ofMontgomeryFun, dite_eq_right hX3,
    ofMontgomeryFun, dite_eq_right hX₁]
  ext
  · change B * X₃ / Y₃ = _
    have hQ : Q_tan ≠ 0 := fun hz ↦ hY₃ (by rw [hY₃_eq, hz, mul_zero, zero_div])
    have hratio : B * X₃ / Y₃ = 2 * B * Y₁ * (X₁ ^ 2 - B ^ 2) / Q_tan := by
      rw [div_eq_div_iff hY₃ hQ, hX₃_eq, hY₃_eq]
      have hclear : ∀ w c : K, c = 2 * Y₁ * w → w ≠ 0 → c ≠ 0 →
          B * ((X₁ ^ 2 - B ^ 2) ^ 2 / w) * Q_tan =
          2 * B * Y₁ * (X₁ ^ 2 - B ^ 2) * ((X₁ ^ 2 - B ^ 2) * Q_tan / c) := by
        intro w c hc hw1 hw2; subst hc; field_simp
      exact hclear (4 * Y₁ ^ 2) (8 * Y₁ ^ 3) (by ring) h4Y h8Y
    rw [hratio, hed_x, div_eq_div_iff hQ hDx]
    dsimp only [Q_tan]
    linear_combination 2 * B * (X₁ ^ 2 - B ^ 2) * (X₁ + B) ^ 2 * Y₁ * e₁
  · change (X₃ - B) / (X₃ + B) = _
    have hX3B_add : X₃ + B = ((X₁ ^ 2 - B ^ 2) ^ 2 + 4 * B * Y₁ ^ 2) / (4 * Y₁ ^ 2) := by
      rw [hX₃_eq, eq_div_iff h4Y, add_mul, div_mul_cancel₀ _ h4Y]; ring
    have hX3B_sub : X₃ - B = ((X₁ ^ 2 - B ^ 2) ^ 2 - 4 * B * Y₁ ^ 2) / (4 * Y₁ ^ 2) := by
      rw [hX₃_eq, eq_div_iff h4Y, sub_mul, div_mul_cancel₀ _ h4Y]; ring
    have hMp : (X₁ ^ 2 - B ^ 2) ^ 2 + 4 * B * Y₁ ^ 2 ≠ 0 :=
      fun hz ↦ hXB₃ (by rw [hX3B_add, hz, zero_div])
    rw [hX3B_sub, hX3B_add, div_div_div_cancel_right₀ h4Y, hed_y, div_eq_div_iff hMp hDy]
    linear_combination (-4 * B * X₁ * (X₁ ^ 2 - B ^ 2) ^ 2 - 8 * B * (X₁ ^ 2 + B ^ 2) * Y₁ ^ 2) * e₁

private lemma add_neg_snd_self (P : E.Point) :
    P + (⟨(P.1.1, -P.1.2), P.2.neg_snd⟩ : E.Point) = E.twoTorsionPoint := by
  have hden : 1 + E.d * P.1.1 ^ 2 * P.1.2 ^ 2 ≠ 0 := by
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using E.one_sub_d_mul_ne_zero (-P) P
  ext
  · rw [fst_add, twoTorsionPoint_fst]; dsimp only
    rw [show P.1.1 * -P.1.2 + P.1.2 * P.1.1 = 0 by ring, zero_div]
  · rw [snd_add, twoTorsionPoint_snd]; dsimp only
    rw [show P.1.2 * -P.1.2 - E.a * P.1.1 * P.1.1 = -(E.a * P.1.1 ^ 2 + P.1.2 ^ 2) by ring,
      show 1 - E.d * P.1.1 * P.1.1 * P.1.2 * -P.1.2 = 1 + E.d * P.1.1 ^ 2 * P.1.2 ^ 2 by ring,
      (E.equation_iff _ _).mp P.2, neg_div, div_self hden]

private lemma ofMontgomeryFun_add [DecidableEq K]
    (P' Q' : E.toMontgomeryModel.toAffine.Point) :
    E.ofMontgomeryFun (P' + Q') = E.ofMontgomeryFun P' + E.ofMontgomeryFun Q' := by
  set T_M : E.toMontgomeryModel.toAffine.Point :=
    TauCeti.Montgomery.twoTorsionPoint E.montgomeryA E.montgomeryB_ne_zero
  have hTM : E.ofMontgomeryFun T_M = E.twoTorsionPoint := by
    dsimp only [T_M]; rw [TauCeti.Montgomery.twoTorsionPoint_def, ofMontgomeryFun, dite_eq_left rfl]
  by_cases hP0 : P' = 0
  · subst hP0; rw [zero_add]; exact (E.zero_add _).symm
  by_cases hQ0 : Q' = 0
  · subst hQ0; rw [add_zero]; exact (E.add_zero _).symm
  by_cases hsum0 : P' + Q' = 0
  · rw [hsum0, eq_neg_of_add_eq_zero_left hsum0, E.ofMontgomeryFun_neg, E.neg_add_cancel]; rfl
  by_cases hQT : Q' = T_M
  · subst hQT
    by_cases hPT : P' = T_M
    · subst hPT; rw [TauCeti.Montgomery.twoTorsionPoint_add_self, hTM, E.twoTorsionPoint_add_self]
      rfl
    · rcases P' with _ | ⟨X, Y, h⟩
      · exact False.elim (hP0 rfl)
      rw [hTM]
      exact E.ofMontgomeryFun_add_twoTorsion h fun hx ↦ hPT
        ((TauCeti.Montgomery.some_eq_twoTorsionPoint_iff E.montgomeryB_ne_zero h).mpr hx)
  by_cases hPT : P' = T_M
  · subst hPT
    rcases Q' with _ | ⟨X, Y, h⟩
    · exact False.elim (hQ0 rfl)
    rw [add_comm T_M, E.add_comm (E.ofMontgomeryFun T_M), hTM]
    exact E.ofMontgomeryFun_add_twoTorsion h fun hx ↦ hQT
      ((TauCeti.Montgomery.some_eq_twoTorsionPoint_iff E.montgomeryB_ne_zero h).mpr hx)
  by_cases hsumT : P' + Q' = T_M
  · have hQ_eq : Q' = -P' + T_M := by rw [← hsumT, neg_add_cancel_left]
    rcases hp : -P' with _ | ⟨X, Y, h⟩
    · exact False.elim (hP0 (neg_eq_zero.mp hp))
    have hX : X ≠ 0 := fun hx ↦ hPT <| by
      have hnP : -P' = T_M := hp ▸
        (TauCeti.Montgomery.some_eq_twoTorsionPoint_iff E.montgomeryB_ne_zero h).mpr hx
      rw [← neg_neg P', hnP, TauCeti.Montgomery.neg_twoTorsionPoint]
    have hQ_ed : E.ofMontgomeryFun Q' =
        (⟨((E.ofMontgomeryFun P').1.1, -(E.ofMontgomeryFun P').1.2),
          (E.ofMontgomeryFun P').2.neg_snd⟩ : E.Point) := by
      rw [hQ_eq, hp, E.ofMontgomeryFun_add_twoTorsion h hX, ← hp, E.ofMontgomeryFun_neg,
        add_twoTorsionPoint]
      ext <;> simp
    rw [hsumT, hTM, hQ_ed, E.add_neg_snd_self]
  · rcases P' with _ | ⟨X₁, Y₁, h₁⟩
    · exact False.elim (hP0 rfl)
    rcases Q' with _ | ⟨X₂, Y₂, h₂⟩
    · exact False.elim (hQ0 rfl)
    have hX₁ : X₁ ≠ 0 := fun hx ↦ hPT
      ((TauCeti.Montgomery.some_eq_twoTorsionPoint_iff E.montgomeryB_ne_zero h₁).mpr hx)
    have hX₂ : X₂ ≠ 0 := fun hx ↦ hQT
      ((TauCeti.Montgomery.some_eq_twoTorsionPoint_iff E.montgomeryB_ne_zero h₂).mpr hx)
    have hxy : ¬(X₁ = X₂ ∧ Y₁ = E.toMontgomeryModel.toAffine.negY X₂ Y₂) :=
      fun h ↦ hsum0 (WeierstrassCurve.Affine.Point.add_of_Y_eq h.1 h.2)
    have hX3 : E.toMontgomeryModel.toAffine.addX X₁ X₂
        (E.toMontgomeryModel.toAffine.slope X₁ X₂ Y₁ Y₂) ≠ 0 := fun hx3 ↦ hsumT <| by
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      exact (TauCeti.Montgomery.some_eq_twoTorsionPoint_iff E.montgomeryB_ne_zero _).mpr hx3
    by_cases hX12 : X₁ = X₂
    · subst hX12
      obtain rfl := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl (fun hy ↦ hxy ⟨rfl, hy⟩)
      exact E.ofMontgomeryFun_add_tangent h₁ hX₁ hX3
    · exact E.ofMontgomeryFun_add_secant h₁ h₂ hX₁ hX₂ hX12 hX3

/-- Associativity of unified rational addition on $E_{a,d}(K)$. -/
protected theorem add_assoc (P Q R : E.Point) : P + Q + R = P + (Q + R) := by
  classical
  have hhom : ∀ A B : E.Point, E.toMontgomeryFun (A + B) =
      E.toMontgomeryFun A + E.toMontgomeryFun B := fun A B ↦ by
    have h1 := E.ofMontgomeryFun_add (E.toMontgomeryFun A) (E.toMontgomeryFun B)
    rw [E.ofMontgomeryFun_toMontgomeryFun, E.ofMontgomeryFun_toMontgomeryFun] at h1
    rw [← h1, E.toMontgomeryFun_ofMontgomeryFun]
  apply (Function.LeftInverse.injective E.ofMontgomeryFun_toMontgomeryFun)
  rw [hhom, hhom, hhom, hhom, _root_.add_assoc]

/-- Equipped with unified rational addition, neutral element $O = (0, 1)$, and coordinate negation
$-(x, y) = (-x, y)$, the rational points $E_{a,d}(K)$ of a complete twisted Edwards curve form an
abelian group. -/
noncomputable instance instAddCommGroupPoint : AddCommGroup E.Point where
  add_assoc := E.add_assoc
  zero_add := E.zero_add
  add_zero := E.add_zero
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := E.neg_add_cancel
  add_comm := E.add_comm

/-- Classification of 2-torsion by negation on a complete twisted Edwards curve: $-P = P$ if and
only if $P = O$ or $P = T_0$. -/
theorem neg_eq_self_iff (P : E.Point) : -P = P ↔ P = 0 ∨ P = E.twoTorsionPoint := by
  rw [← E.fst_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ Point.ext (by simp [hx]) rfl⟩
  have hx : -P.1.1 = P.1.1 := congrArg (fun Q : E.Point ↦ Q.1.1) h
  exact (mul_eq_zero.mp (show (2 : K) * P.1.1 = 0 by linear_combination -hx)).resolve_left
    hC.two_ne_zero

/-- Classification of the $2$-torsion subgroup of $E_{a,d}(K)$: $2 \cdot P = O$ if and only if
$P = O$ or $P = T_0 = (0, -1)$. -/
theorem two_nsmul_eq_zero_iff (P : E.Point) : 2 • P = 0 ↔ P = 0 ∨ P = E.twoTorsionPoint := by
  rw [two_nsmul, add_eq_zero_iff_neg_eq, E.neg_eq_self_iff]

/-- The distinguished point $T_0 = (0, -1)$ has exact additive order $2$ in $E_{a,d}(K)$. -/
@[simp] theorem addOrderOf_twoTorsionPoint : addOrderOf E.twoTorsionPoint = 2 :=
  addOrderOf_eq_prime (by rw [two_nsmul, E.twoTorsionPoint_add_self])
    (E.twoTorsionPoint_ne_zero hC.two_ne_zero.isUnit)

/-! ### Explicit global group isomorphism with the Montgomery model -/

section MontgomeryGroupIso

variable [DecidableEq K]

/-- Explicit isomorphism of abelian groups $E_{a,d}(K) \simeq_+ M(E_{a,d})(K)$ between a complete
twisted Edwards curve and its associated monic Montgomery Weierstrass curve over $K$. -/
noncomputable def pointAddEquivMontgomery :
    E.Point ≃+ E.toMontgomeryModel.toAffine.Point where
  toFun := E.toMontgomeryFun
  invFun := E.ofMontgomeryFun
  left_inv := E.ofMontgomeryFun_toMontgomeryFun
  right_inv := E.toMontgomeryFun_ofMontgomeryFun
  map_add' P Q := by
    have h1 := E.ofMontgomeryFun_add (E.toMontgomeryFun P) (E.toMontgomeryFun Q)
    rw [E.ofMontgomeryFun_toMontgomeryFun, E.ofMontgomeryFun_toMontgomeryFun] at h1
    rw [← h1, E.toMontgomeryFun_ofMontgomeryFun]

/-- The Montgomery group isomorphism sends the neutral point $O = (0, 1)$ to $\infty$. -/
@[simp] theorem pointAddEquivMontgomery_zero : E.pointAddEquivMontgomery 0 = 0 :=
  map_zero E.pointAddEquivMontgomery

/-- The Montgomery group isomorphism sends $T_0 = (0, -1)$ to the Montgomery $2$-torsion point
$(0, 0)$. -/
@[simp] theorem pointAddEquivMontgomery_twoTorsionPoint :
    E.pointAddEquivMontgomery E.twoTorsionPoint =
      TauCeti.Montgomery.twoTorsionPoint E.montgomeryA E.montgomeryB_ne_zero := by
  change E.toMontgomeryFun E.twoTorsionPoint = _
  rw [toMontgomeryFun]
  rw [dite_eq_right (E.twoTorsionPoint_ne_zero hC.two_ne_zero.isUnit), dite_eq_left rfl]

/-- Explicit affine formula for `E.pointAddEquivMontgomery P` away from $\{O, T_0\}$. -/
@[simp] theorem pointAddEquivMontgomery_apply_of_ne {P : E.Point}
    (hP0 : P ≠ 0) (hPT : P ≠ E.twoTorsionPoint) :
    E.pointAddEquivMontgomery P =
      .some (E.montgomeryB * (1 + P.1.2) / (1 - P.1.2))
        (E.montgomeryB ^ 2 * (1 + P.1.2) / ((1 - P.1.2) * P.1.1))
        (E.toMontgomery_nonsingular hP0 hPT) := by
  change E.toMontgomeryFun P = _
  rw [toMontgomeryFun]; rw [dite_eq_right hP0, dite_eq_right hPT]

/-- The inverse Montgomery group isomorphism sends $\infty$ to the neutral point $O = (0, 1)$. -/
@[simp] theorem pointAddEquivMontgomery_symm_zero : E.pointAddEquivMontgomery.symm 0 = 0 :=
  map_zero E.pointAddEquivMontgomery.symm

/-- The inverse Montgomery group isomorphism sends the Montgomery $2$-torsion point $(0, 0)$ to
$T_0 = (0, -1)$. -/
@[simp] theorem pointAddEquivMontgomery_symm_twoTorsionPoint :
    E.pointAddEquivMontgomery.symm
        (TauCeti.Montgomery.twoTorsionPoint E.montgomeryA E.montgomeryB_ne_zero) =
      E.twoTorsionPoint := by
  change E.ofMontgomeryFun _ = _
  rw [TauCeti.Montgomery.twoTorsionPoint_def, ofMontgomeryFun, dite_eq_left rfl]

/-- Explicit affine formula for `E.pointAddEquivMontgomery.symm (.some X Y h)` when $X \ne 0$. -/
@[simp] theorem pointAddEquivMontgomery_symm_some_of_ne_zero {X Y : K}
    (h : E.toMontgomeryModel.toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    E.pointAddEquivMontgomery.symm (.some X Y h) =
      ⟨(E.montgomeryB * X / Y, (X - E.montgomeryB) / (X + E.montgomeryB)),
        E.ofMontgomery_equation h hX⟩ := by
  change E.ofMontgomeryFun (.some X Y h) = _; rw [ofMontgomeryFun, dite_eq_right hX]

end MontgomeryGroupIso

/-- Over a finite field $K$, the cardinality of $E_{a,d}(K)$ equals the projective point count
`E.toMontgomeryModel.pointCount` of the associated Montgomery model. -/
theorem card_point_eq_pointCount [Finite K] :
    Nat.card E.Point = E.toMontgomeryModel.pointCount := by
  classical
  rw [WeierstrassCurve.pointCount_eq_card_point]
  exact Nat.card_congr E.pointAddEquivMontgomery.toEquiv

end CompleteGroup

end Completeness

/-! ### Rational witnesses and separating non-examples -/

section Witnesses

private lemma not_isSquare_one_third_rat : ¬ IsSquare (1 / 3 : ℚ) := by
  rintro ⟨r, hr⟩
  have hq : (r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2 = 1 / 3 := by
    rw [← div_pow, Rat.num_div_den, sq, ← hr]
  have hden : (r.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
  have hmul : (3 : ℚ) * (r.num : ℚ) ^ 2 = (r.den : ℚ) ^ 2 := by
    field_simp [hden] at hq; linear_combination hq
  have hint : 3 * r.num.natAbs ^ 2 = r.den ^ 2 := by
    have hz : 3 * r.num ^ 2 = (r.den : ℤ) ^ 2 := by exact_mod_cast hmul
    rw [← Int.natAbs_sq] at hz; exact_mod_cast hz
  have hp : Nat.Prime 3 := by decide
  rcases hp.dvd_of_dvd_pow (hint ▸ dvd_mul_right 3 (r.num.natAbs ^ 2)) with ⟨k, hk⟩
  have hnum_sq : r.num.natAbs ^ 2 = 3 * k ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [hint, hk]; ring)
  have hdvd_num : 3 ∣ r.num.natAbs :=
    hp.dvd_of_dvd_pow (hnum_sq.symm ▸ dvd_mul_right 3 (k ^ 2))
  exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd hdvd_num ⟨k, hk⟩)

/-- The untwisted Edwards curve $E_{1, 1/3}$ over $\mathbb{Q}$ is complete. -/
instance instIsCompleteEdwardsOneThird : (edwardsCurve (1 / 3 : ℚ)).IsComplete where
  two_ne_zero := by norm_num
  a_ne_zero := by norm_num
  isSquare_a := by simp
  not_isSquare_d := by simpa using not_isSquare_one_third_rat

/-- The rational point $(1, 0)$ on the complete Edwards curve $E_{1, 1/3}(\mathbb{Q})$. -/
def edwardsOneThirdOrderFourPoint : (edwardsCurve (1 / 3 : ℚ)).Point :=
  ⟨(1, 0), by rw [equation_iff]; norm_num⟩

/-- The $x$-coordinate of `edwardsOneThirdOrderFourPoint` is $1$. -/
@[simp] theorem edwardsOneThirdOrderFourPoint_fst : edwardsOneThirdOrderFourPoint.1.1 = 1 := (rfl)

/-- The $y$-coordinate of `edwardsOneThirdOrderFourPoint` is $0$. -/
@[simp] theorem edwardsOneThirdOrderFourPoint_snd : edwardsOneThirdOrderFourPoint.1.2 = 0 := (rfl)

/-- Doubling $(1, 0)$ on $E_{1, 1/3}(\mathbb{Q})$ yields the two-torsion point $T_0 = (0, -1)$. -/
@[simp] theorem two_nsmul_edwardsOneThirdOrderFourPoint :
    2 • edwardsOneThirdOrderFourPoint = (edwardsCurve (1 / 3 : ℚ)).twoTorsionPoint := by
  rw [two_nsmul]; ext <;> simp

/-- On $E_{1, 1/3}(\mathbb{Q})$, the point $(1, 0)$ has exact additive order $4$. -/
@[simp] theorem addOrderOf_edwardsOneThirdOrderFourPoint :
    addOrderOf edwardsOneThirdOrderFourPoint = 4 := by
  refine (addOrderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_, ?_⟩
  · rw [show (4 : ℕ) • edwardsOneThirdOrderFourPoint =
        2 • (2 • edwardsOneThirdOrderFourPoint) by rw [← mul_nsmul],
      two_nsmul_edwardsOneThirdOrderFourPoint, two_nsmul, twoTorsionPoint_add_self]
  · intro m hm4 hm0 hmul
    interval_cases m
    · simp only [one_nsmul] at hmul
      exact one_ne_zero (congrArg (fun P : (edwardsCurve (1 / 3 : ℚ)).Point ↦ P.1.1) hmul)
    · exact (edwardsCurve (1 / 3 : ℚ)).twoTorsionPoint_ne_zero (by norm_num)
        (two_nsmul_edwardsOneThirdOrderFourPoint ▸ hmul)
    · rw [show (3 : ℕ) • edwardsOneThirdOrderFourPoint =
          2 • edwardsOneThirdOrderFourPoint + edwardsOneThirdOrderFourPoint from rfl,
        two_nsmul_edwardsOneThirdOrderFourPoint] at hmul
      have h1 : (-1 : ℚ) = 0 := by simpa using congrArg (·.1.1) hmul
      norm_num at h1

/-- The rational point $(2, 3)$ on the complete Edwards curve $E_{1, 1/3}(\mathbb{Q})$. -/
def edwardsOneThirdGenericPoint : (edwardsCurve (1 / 3 : ℚ)).Point :=
  ⟨(2, 3), by rw [equation_iff]; norm_num⟩

/-- The $x$-coordinate of `edwardsOneThirdGenericPoint` is $2$. -/
@[simp] theorem edwardsOneThirdGenericPoint_fst : edwardsOneThirdGenericPoint.1.1 = 2 := (rfl)

/-- The $y$-coordinate of `edwardsOneThirdGenericPoint` is $3$. -/
@[simp] theorem edwardsOneThirdGenericPoint_snd : edwardsOneThirdGenericPoint.1.2 = 3 := (rfl)

/-- On $E_{1, 1/3}(\mathbb{Q})$, the rational point $(2, 3)$ is distinct from all four multiples
$(0, 1)$, $(1, 0)$, $(0, -1)$, and $(-1, 0)$ of $(1, 0)$. -/
theorem edwardsOneThirdGenericPoint_ne_multiples :
    edwardsOneThirdGenericPoint ≠ 0 ∧
      edwardsOneThirdGenericPoint ≠ edwardsOneThirdOrderFourPoint ∧
      edwardsOneThirdGenericPoint ≠ (edwardsCurve (1 / 3 : ℚ)).twoTorsionPoint ∧
      edwardsOneThirdGenericPoint ≠ -edwardsOneThirdOrderFourPoint := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := congrArg (·.1.1) h; simp at hx
  · have hx := congrArg (·.1.1) h; simp at hx
  · have hx := congrArg (·.1.1) h; simp at hx
  · have hx := congrArg (·.1.1) h; simp at hx; norm_num at hx

/-- Positive witness: there exists a complete twisted Edwards curve over $\mathbb{Q}$. -/
theorem exists_isComplete_rat : ∃ E : TwistedEdwardsCurve ℚ, E.IsComplete :=
  ⟨edwardsCurve (1 / 3 : ℚ), inferInstance⟩

/-- Negative / separating witness: $E_{1, 4}$ over $\mathbb{Q}$ is elliptic yet not complete,
because $4 = 2^2$ is a square in $\mathbb{Q}$. -/
theorem not_isComplete_edwardsFour : ¬ (edwardsCurve (4 : ℚ)).IsComplete := fun hC ↦
  hC.not_isSquare_d ⟨2, by simp [edwardsCurve_d]; norm_num⟩

/-- Separating witness: there exists an elliptic twisted Edwards curve over $\mathbb{Q}$ that is
not complete. -/
theorem exists_isElliptic_and_not_isComplete_rat :
    ∃ E : TwistedEdwardsCurve ℚ, E.IsElliptic ∧ ¬ E.IsComplete :=
  ⟨edwardsCurve (4 : ℚ), inferInstance, not_isComplete_edwardsFour⟩

end Witnesses

end TwistedEdwardsCurve

end
