module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Archimedean Torus Phase Norm, Chordal Bounds, and Torus Pigeonhole Estimates

This module develops the Archimedean phase-norm geometry of complex additive characters on
finite abelian groups, providing the quantitative analytic backbone for Bourgain's regular
Bohr set theory and density-increment arguments for Roth's theorem.

Every complex additive character `ψ : AddChar G ℂ` on a finite abelian group `G` takes values
on the complex unit circle `Circle` via `AddChar.circleEquivComplex` and lifts across the
canonical topological group homeomorphism `unitTorusHomeo : AddCircle (1 : ℝ) ≃ₜ Circle` to a
unique phase class `addCharPhase ψ x : AddCircle (1 : ℝ)` in `ℝ / ℤ`. Taking the quotient norm
on `AddCircle (1 : ℝ)` yields the Archimedean phase distance `charPhaseNorm ψ x ∈ [0, 1 / 2]`
measuring distance to the nearest integer.

## Main declarations

* `unitTorusHomeo`: canonical homeomorphism `AddCircle (1 : ℝ) ≃ₜ Circle`.
* `exists_signed_lift`: existence of a real lift `r : ℝ` of `t : AddCircle (1 : ℝ)` satisfying
  `|r| = ‖t‖`.
* `addCharPhase`: canonical torus phase `addCharPhase ψ x : AddCircle (1 : ℝ)` of `ψ x`.
* `charPhaseNorm`: Archimedean phase norm `‖addCharPhase ψ x‖ ∈ [0, 1 / 2]`.
* `norm_apply_sub_one_eq_two_mul_sin`: exact Euclidean chordal formula
  `‖ψ x - 1‖ = 2 * Real.sin (Real.pi * charPhaseNorm ψ x)`.
* `four_mul_charPhaseNorm_le_norm_sub_one` and `norm_sub_one_le_two_pi_mul_charPhaseNorm`:
  two-sided Jordan bounds `4 * charPhaseNorm ψ x ≤ ‖ψ x - 1‖ ≤ 2 * π * charPhaseNorm ψ x`.
* `maxPhaseNorm`: uniform multi-character phase norm over a finite frequency set `Γ`.
* `phaseBall`: finite Bohr sublevel set `{x : G | maxPhaseNorm Γ x ≤ ρ}`.
* `real_card_le_card_phaseBall_one_div_mul_pow` and `phaseBall_card_lower_bound`:
  integer `M`-box pigeonhole bound and Dirichlet-Minkowski volume lower bound
  `(ρ / 2) ^ Γ.card * Fintype.card G ≤ (phaseBall Γ ρ).card` for `0 < ρ ≤ 1`.
* `card_phaseBall_two_mul_le`: global `4 ^ Γ.card` doubling bound
  `(phaseBall Γ (2 * ρ)).card ≤ 4 ^ Γ.card * (phaseBall Γ ρ).card` for all `0 ≤ ρ`.
* `zmod_addCharPhase`, `zmod_charPhaseNorm_natCast`, and concrete evaluations on `ZMod 2`,
  `ZMod 4`, and `ZMod 5`, including sharpness of Jordan's lower constant `4`.

## References

* J. Bourgain (1999), "On triples in arithmetic progression", *Geom. Funct. Anal.* 9, 968-984.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge University Press, Chapter 4
  (especially Lemmas 4.20 and 4.22).

All declarations are proved under standard Lean axioms.
-/

public section

namespace RegularBohrSet.ArchimedeanPhaseNorm

/-!
### Unit Torus Homeomorphism and Real Representative Lifts

We first establish the algebraic and metric interface for `AddCircle (1 : ℝ)` and its
homeomorphism `unitTorusHomeo` onto `Circle`, together with signed real lifts in `[-1 / 2, 1 / 2]`
and half-open lifts in `[0, 1)`.
-/

section UnitTorus

/-- The canonical homeomorphism between the additive unit torus `AddCircle (1 : ℝ)` and the
multiplicative complex unit circle `Circle`. -/
@[expose]
noncomputable def unitTorusHomeo : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

lemma unitTorusHomeo_def : unitTorusHomeo = AddCircle.homeomorphCircle one_ne_zero := rfl

@[scoped simp]
lemma unitTorusHomeo_apply (t : AddCircle (1 : ℝ)) : unitTorusHomeo t = AddCircle.toCircle t :=
  AddCircle.homeomorphCircle_apply one_ne_zero t

@[scoped simp]
lemma unitTorusHomeo_zero : unitTorusHomeo 0 = 1 := by
  rw [unitTorusHomeo_apply]
  exact AddCircle.toCircle_zero

lemma unitTorusHomeo_add (s t : AddCircle (1 : ℝ)) :
    unitTorusHomeo (s + t) = unitTorusHomeo s * unitTorusHomeo t := by
  rw [unitTorusHomeo_apply, unitTorusHomeo_apply, unitTorusHomeo_apply]
  exact AddCircle.toCircle_add s t

private lemma unitTorusHomeo_neg (t : AddCircle (1 : ℝ)) :
    unitTorusHomeo (-t) = (unitTorusHomeo t)⁻¹ := by
  rw [unitTorusHomeo_apply, unitTorusHomeo_apply]
  exact AddCircle.toCircle_neg t

/-- Complex conjugation identity for `unitTorusHomeo` on negated torus phases. -/
theorem coe_unitTorusHomeo_neg (t : AddCircle (1 : ℝ)) :
    (unitTorusHomeo (-t) : ℂ) = star (unitTorusHomeo t : ℂ) := by
  rw [unitTorusHomeo_neg, Circle.coe_inv_eq_conj]
  rfl

@[scoped simp]
lemma unitTorusHomeo_symm_one : unitTorusHomeo.symm 1 = 0 := by
  apply unitTorusHomeo.injective
  rw [Homeomorph.apply_symm_apply, unitTorusHomeo_zero]

lemma unitTorusHomeo_symm_mul (u v : Circle) :
    unitTorusHomeo.symm (u * v) = unitTorusHomeo.symm u + unitTorusHomeo.symm v := by
  apply unitTorusHomeo.injective
  rw [Homeomorph.apply_symm_apply, unitTorusHomeo_add]
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- Explicit complex exponential formula for `unitTorusHomeo` evaluated at the quotient class of
a real number `r`. -/
theorem coe_unitTorusHomeo_real (r : ℝ) :
    (unitTorusHomeo (r : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp (2 * Real.pi * r * Complex.I) := by
  rw [unitTorusHomeo_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Casting a real number `r` to `AddCircle (1 : ℝ)` never increases its norm. -/
theorem norm_coe_unitAddCircle_le_abs (r : ℝ) : ‖(r : AddCircle (1 : ℝ))‖ ≤ |r| := by
  rw [AddCircle.norm_eq]
  have hsimp : r - (round ((1 : ℝ)⁻¹ * r) : ℝ) * (1 : ℝ) = r - (round r : ℝ) := by simp
  rw [hsimp]
  simpa using round_le r 0

/-- Every point of the additive unit circle `AddCircle (1 : ℝ)` has quotient norm at most
`1 / 2`. -/
theorem norm_unitAddCircle_le_half (t : AddCircle (1 : ℝ)) : ‖t‖ ≤ 1 / 2 := by
  have h := AddCircle.norm_le_half_period (1 : ℝ) (x := t) one_ne_zero
  simpa using h

private lemma coe_sub_unitAddCircle (a b : ℝ) :
    (((a - b) : ℝ) : AddCircle (1 : ℝ)) =
      (a : AddCircle (1 : ℝ)) - (b : AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk_sub _ a b

private lemma coe_sub_intCast_unitAddCircle (x : ℝ) (k : ℤ) :
    (((x - (k : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul]
  ring

/-- Every element `t : AddCircle (1 : ℝ)` admits a signed real representative `r : ℝ` projecting
to `t` with `|r| = ‖t‖`. -/
theorem exists_signed_lift (t : AddCircle (1 : ℝ)) :
    ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = t ∧ |r| = ‖t‖ := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨x - (round x : ℝ), coe_sub_intCast_unitAddCircle x (round x), ?_⟩
    rw [AddCircle.norm_eq]
    simp

/-- Refined signed representative existence recording `|r| ≤ 1 / 2` alongside `|r| = ‖t‖`. -/
theorem exists_signed_lift_le_half (t : AddCircle (1 : ℝ)) :
    ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = t ∧ |r| = ‖t‖ ∧ |r| ≤ 1 / 2 := by
  obtain ⟨r, hr_coe, hr_abs⟩ := exists_signed_lift t
  refine ⟨r, hr_coe, hr_abs, ?_⟩
  rw [hr_abs]
  exact norm_unitAddCircle_le_half t

/-- Every element `t : AddCircle (1 : ℝ)` admits a real representative `u ∈ [0, 1)` projecting
to `t`. -/
theorem exists_unit_interval_lift (t : AddCircle (1 : ℝ)) :
    ∃ u : ℝ, (u : AddCircle (1 : ℝ)) = t ∧ 0 ≤ u ∧ u < 1 := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨Int.fract x, ?_, Int.fract_nonneg x, Int.fract_lt_one x⟩
    rw [Int.fract]
    exact coe_sub_intCast_unitAddCircle x ⌊x⌋

private noncomputable def signedLift (t : AddCircle (1 : ℝ)) : ℝ :=
  (exists_signed_lift t).choose

private lemma signedLift_coe (t : AddCircle (1 : ℝ)) : (signedLift t : AddCircle (1 : ℝ)) = t :=
  (exists_signed_lift t).choose_spec.1

private lemma abs_signedLift (t : AddCircle (1 : ℝ)) : |signedLift t| = ‖t‖ :=
  (exists_signed_lift t).choose_spec.2

private noncomputable def unitIntervalLift (t : AddCircle (1 : ℝ)) : ℝ :=
  (exists_unit_interval_lift t).choose

private lemma unitIntervalLift_coe (t : AddCircle (1 : ℝ)) :
    (unitIntervalLift t : AddCircle (1 : ℝ)) = t :=
  (exists_unit_interval_lift t).choose_spec.1

private lemma unitIntervalLift_nonneg (t : AddCircle (1 : ℝ)) : 0 ≤ unitIntervalLift t :=
  (exists_unit_interval_lift t).choose_spec.2.1

private lemma unitIntervalLift_lt_one (t : AddCircle (1 : ℝ)) : unitIntervalLift t < 1 :=
  (exists_unit_interval_lift t).choose_spec.2.2

end UnitTorus

/-!
### Canonical Torus Phase Extraction on Finite Abelian Groups

Given a finite abelian group `G` and an additive character `ψ : AddChar G ℂ`, Pontryagin duality
identifies `ψ` with a `Circle`-valued character via `AddChar.circleEquivComplex.symm`. Pulling back
along `unitTorusHomeo` extracts the canonical additive torus phase `addCharPhase ψ x` in
`AddCircle (1 : ℝ)`, whose quotient norm defines `charPhaseNorm ψ x`.
-/

section CharacterPhase

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The canonical additive phase in `AddCircle (1 : ℝ)` of a complex character `ψ : AddChar G ℂ`
evaluated at `x : G`. -/
@[expose]
noncomputable def addCharPhase (ψ : AddChar G ℂ) (x : G) : AddCircle (1 : ℝ) :=
  unitTorusHomeo.symm ((AddChar.circleEquivComplex.symm ψ) x)

lemma addCharPhase_def (ψ : AddChar G ℂ) (x : G) :
    addCharPhase ψ x = unitTorusHomeo.symm ((AddChar.circleEquivComplex.symm ψ) x) :=
  rfl

private lemma coe_circleEquivComplex_apply (φ : AddChar G Circle) (x : G) :
    (AddChar.circleEquivComplex φ) x = (φ x : ℂ) :=
  rfl

private lemma coe_circleEquivComplex_symm_apply (ψ : AddChar G ℂ) (x : G) :
    (((AddChar.circleEquivComplex.symm ψ) x : Circle) : ℂ) = ψ x := by
  rw [← coe_circleEquivComplex_apply, AddEquiv.apply_symm_apply]

/-- Applying `unitTorusHomeo` to `addCharPhase ψ x` recovers `ψ x` inside `ℂ`. -/
theorem apply_eq_unitTorusHomeo_addCharPhase (ψ : AddChar G ℂ) (x : G) :
    ψ x = (unitTorusHomeo (addCharPhase ψ x) : ℂ) := by
  rw [addCharPhase_def, Homeomorph.apply_symm_apply]
  exact (coe_circleEquivComplex_symm_apply ψ x).symm

/-- Applying `AddCircle.toCircle` to `addCharPhase ψ x` recovers `ψ x` inside `ℂ`. -/
theorem apply_eq_toCircle_addCharPhase (ψ : AddChar G ℂ) (x : G) :
    ψ x = (AddCircle.toCircle (addCharPhase ψ x) : ℂ) := by
  rw [apply_eq_unitTorusHomeo_addCharPhase, unitTorusHomeo_apply]

/-- At the identity `0 : G`, the extracted torus phase of any character vanishes. -/
@[scoped simp]
theorem addCharPhase_zero_right (ψ : AddChar G ℂ) : addCharPhase ψ 0 = 0 := by
  rw [addCharPhase_def, AddChar.map_zero_eq_one, unitTorusHomeo_symm_one]

/-- The trivial character `0 : AddChar G ℂ` has identically zero torus phase. -/
@[scoped simp]
theorem addCharPhase_zero_left (x : G) : addCharPhase (0 : AddChar G ℂ) x = 0 := by
  rw [addCharPhase_def, map_zero, AddChar.zero_apply, unitTorusHomeo_symm_one]

/-- The torus phase `addCharPhase ψ` is additive in the group argument `x + y`. -/
theorem addCharPhase_add_right (ψ : AddChar G ℂ) (x y : G) :
    addCharPhase ψ (x + y) = addCharPhase ψ x + addCharPhase ψ y := by
  rw [addCharPhase_def, AddChar.map_add_eq_mul, unitTorusHomeo_symm_mul]
  rfl

/-- Negating the group argument negates the torus phase. -/
@[scoped simp]
theorem addCharPhase_neg_right (ψ : AddChar G ℂ) (x : G) :
    addCharPhase ψ (-x) = -addCharPhase ψ x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← addCharPhase_add_right, neg_add_cancel, addCharPhase_zero_right]

/-- Subtracting group elements subtracts their torus phases. -/
theorem addCharPhase_sub_right (ψ : AddChar G ℂ) (x y : G) :
    addCharPhase ψ (x - y) = addCharPhase ψ x - addCharPhase ψ y := by
  rw [sub_eq_add_neg, addCharPhase_add_right, addCharPhase_neg_right, ← sub_eq_add_neg]

/-- The torus phase is additive in the character argument `ψ₁ + ψ₂`. -/
theorem addCharPhase_add_left (ψ₁ ψ₂ : AddChar G ℂ) (x : G) :
    addCharPhase (ψ₁ + ψ₂) x = addCharPhase ψ₁ x + addCharPhase ψ₂ x := by
  rw [addCharPhase_def, map_add, AddChar.add_apply, unitTorusHomeo_symm_mul]
  rfl

/-- Negating the character negates the extracted torus phase. -/
@[scoped simp]
theorem addCharPhase_neg_left (ψ : AddChar G ℂ) (x : G) :
    addCharPhase (-ψ) x = -addCharPhase ψ x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← addCharPhase_add_left, neg_add_cancel, addCharPhase_zero_left]

/-- Subtracting characters subtracts their torus phases. -/
theorem addCharPhase_sub_left (ψ₁ ψ₂ : AddChar G ℂ) (x : G) :
    addCharPhase (ψ₁ - ψ₂) x = addCharPhase ψ₁ x - addCharPhase ψ₂ x := by
  rw [sub_eq_add_neg, addCharPhase_add_left, addCharPhase_neg_left, ← sub_eq_add_neg]

/-- Natural-number scalar multiplication commutes with `addCharPhase`. -/
theorem addCharPhase_nsmul_right (ψ : AddChar G ℂ) (n : ℕ) (x : G) :
    addCharPhase ψ (n • x) = n • addCharPhase ψ x := by
  induction n with
  | zero =>
    rw [zero_smul, zero_smul, addCharPhase_zero_right]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, addCharPhase_add_right, ih]

/-- Integer scalar multiplication commutes with `addCharPhase`. -/
theorem addCharPhase_zsmul_right (ψ : AddChar G ℂ) (n : ℤ) (x : G) :
    addCharPhase ψ (n • x) = n • addCharPhase ψ x := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul]
    exact addCharPhase_nsmul_right ψ k x
  | negSucc k =>
    rw [negSucc_zsmul, negSucc_zsmul, addCharPhase_neg_right, addCharPhase_nsmul_right]

/-- The torus phase vanishes if and only if the character evaluates to `1`. -/
theorem addCharPhase_eq_zero_iff (ψ : AddChar G ℂ) (x : G) :
    addCharPhase ψ x = 0 ↔ ψ x = 1 := by
  constructor
  · intro h
    rw [apply_eq_unitTorusHomeo_addCharPhase, h, unitTorusHomeo_zero]
    rfl
  · intro h
    apply unitTorusHomeo.injective
    apply Subtype.ext
    rw [← apply_eq_unitTorusHomeo_addCharPhase, h, unitTorusHomeo_zero]
    rfl

/-- The Archimedean phase norm `‖ψ(x)‖_{ℝ/ℤ} = ‖addCharPhase ψ x‖`, measuring the distance of the
normalized phase of `ψ x` to the nearest integer in `[0, 1 / 2]`. -/
@[expose]
noncomputable def charPhaseNorm (ψ : AddChar G ℂ) (x : G) : ℝ :=
  ‖addCharPhase ψ x‖

lemma charPhaseNorm_def (ψ : AddChar G ℂ) (x : G) :
    charPhaseNorm ψ x = ‖addCharPhase ψ x‖ :=
  rfl

/-- The Archimedean phase norm is nonnegative. -/
theorem charPhaseNorm_nonneg (ψ : AddChar G ℂ) (x : G) : 0 ≤ charPhaseNorm ψ x :=
  norm_nonneg (addCharPhase ψ x)

/-- The Archimedean phase norm never exceeds `1 / 2`. -/
theorem charPhaseNorm_le_half (ψ : AddChar G ℂ) (x : G) : charPhaseNorm ψ x ≤ 1 / 2 :=
  norm_unitAddCircle_le_half (addCharPhase ψ x)

/-- At `0 : G`, the phase norm of every character is `0`. -/
@[scoped simp]
theorem charPhaseNorm_zero_right (ψ : AddChar G ℂ) : charPhaseNorm ψ 0 = 0 := by
  rw [charPhaseNorm_def, addCharPhase_zero_right, norm_zero]

/-- The trivial character `0` has identically zero phase norm. -/
@[scoped simp]
theorem charPhaseNorm_zero_left (x : G) : charPhaseNorm (0 : AddChar G ℂ) x = 0 := by
  rw [charPhaseNorm_def, addCharPhase_zero_left, norm_zero]

/-- The phase norm is even in the group argument: `charPhaseNorm ψ (-x) = charPhaseNorm ψ x`. -/
@[scoped simp]
theorem charPhaseNorm_neg_right (ψ : AddChar G ℂ) (x : G) :
    charPhaseNorm ψ (-x) = charPhaseNorm ψ x := by
  rw [charPhaseNorm_def, addCharPhase_neg_right, norm_neg, ← charPhaseNorm_def]

/-- The phase norm is invariant under character inversion `-ψ`. -/
@[scoped simp]
theorem charPhaseNorm_neg_left (ψ : AddChar G ℂ) (x : G) :
    charPhaseNorm (-ψ) x = charPhaseNorm ψ x := by
  rw [charPhaseNorm_def, addCharPhase_neg_left, norm_neg, ← charPhaseNorm_def]

/-- Symmetry of the phase norm on differences:
`charPhaseNorm ψ (x - y) = charPhaseNorm ψ (y - x)`. -/
theorem charPhaseNorm_sub_comm (ψ : AddChar G ℂ) (x y : G) :
    charPhaseNorm ψ (x - y) = charPhaseNorm ψ (y - x) := by
  rw [← neg_sub y x, charPhaseNorm_neg_right]

/-- Subadditivity (triangle inequality) of `charPhaseNorm` in the group argument. -/
theorem charPhaseNorm_add_le (ψ : AddChar G ℂ) (x y : G) :
    charPhaseNorm ψ (x + y) ≤ charPhaseNorm ψ x + charPhaseNorm ψ y := by
  rw [charPhaseNorm_def, addCharPhase_add_right]
  exact norm_add_le (addCharPhase ψ x) (addCharPhase ψ y)

/-- Triangle inequality for `charPhaseNorm` on differences `x - y`. -/
theorem charPhaseNorm_sub_le (ψ : AddChar G ℂ) (x y : G) :
    charPhaseNorm ψ (x - y) ≤ charPhaseNorm ψ x + charPhaseNorm ψ y := by
  rw [sub_eq_add_neg]
  calc
    charPhaseNorm ψ (x + -y) ≤ charPhaseNorm ψ x + charPhaseNorm ψ (-y) :=
      charPhaseNorm_add_le ψ x (-y)
    _ = charPhaseNorm ψ x + charPhaseNorm ψ y := by
      rw [charPhaseNorm_neg_right]

/-- Reverse triangle inequality for `charPhaseNorm`. -/
theorem abs_charPhaseNorm_sub_le (ψ : AddChar G ℂ) (x y : G) :
    |charPhaseNorm ψ x - charPhaseNorm ψ y| ≤ charPhaseNorm ψ (x - y) := by
  rw [charPhaseNorm_def, charPhaseNorm_def, charPhaseNorm_def, addCharPhase_sub_right]
  exact abs_norm_sub_norm_le (addCharPhase ψ x) (addCharPhase ψ y)

/-- Subadditivity of `charPhaseNorm` in the character argument `ψ₁ + ψ₂`. -/
theorem charPhaseNorm_add_left_le (ψ₁ ψ₂ : AddChar G ℂ) (x : G) :
    charPhaseNorm (ψ₁ + ψ₂) x ≤ charPhaseNorm ψ₁ x + charPhaseNorm ψ₂ x := by
  rw [charPhaseNorm_def, addCharPhase_add_left]
  exact norm_add_le (addCharPhase ψ₁ x) (addCharPhase ψ₂ x)

/-- Natural-number dilation bound `charPhaseNorm ψ (n • x) ≤ n * charPhaseNorm ψ x`. -/
theorem charPhaseNorm_nsmul_le (ψ : AddChar G ℂ) (n : ℕ) (x : G) :
    charPhaseNorm ψ (n • x) ≤ (n : ℝ) * charPhaseNorm ψ x := by
  rw [charPhaseNorm_def, addCharPhase_nsmul_right]
  have h : ‖n • addCharPhase ψ x‖ ≤ (n : ℝ) * ‖addCharPhase ψ x‖ := norm_nsmul_le
  simpa [charPhaseNorm_def] using h

/-- Integer dilation bound `charPhaseNorm ψ (n • x) ≤ |(n : ℝ)| * charPhaseNorm ψ x`. -/
theorem charPhaseNorm_zsmul_le (ψ : AddChar G ℂ) (n : ℤ) (x : G) :
    charPhaseNorm ψ (n • x) ≤ |(n : ℝ)| * charPhaseNorm ψ x := by
  rw [charPhaseNorm_def, addCharPhase_zsmul_right]
  have h := norm_zsmul_le n (addCharPhase ψ x)
  simpa [Int.norm_eq_abs, charPhaseNorm_def] using h

/-- The Archimedean phase norm vanishes if and only if `ψ x = 1`. -/
theorem charPhaseNorm_eq_zero_iff (ψ : AddChar G ℂ) (x : G) :
    charPhaseNorm ψ x = 0 ↔ ψ x = 1 := by
  rw [charPhaseNorm_def, norm_eq_zero, addCharPhase_eq_zero_iff]

/-- The Archimedean phase norm is strictly positive if and only if `ψ x ≠ 1`. -/
theorem charPhaseNorm_pos_iff (ψ : AddChar G ℂ) (x : G) :
    0 < charPhaseNorm ψ x ↔ ψ x ≠ 1 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    rw [ne_eq, ← charPhaseNorm_eq_zero_iff]
    exact hne.symm
  · intro hne
    refine ⟨charPhaseNorm_nonneg ψ x, ?_⟩
    intro hzero
    exact hne ((charPhaseNorm_eq_zero_iff ψ x).mp hzero.symm)

/-- Every character value `ψ x` admits a real phase `r ∈ [-1 / 2, 1 / 2]` satisfying
`(r : AddCircle (1 : ℝ)) = addCharPhase ψ x`, `|r| = charPhaseNorm ψ x`, and
`ψ x = Complex.exp (2 * π * r * I)`. -/
theorem exists_signed_phase_rep (ψ : AddChar G ℂ) (x : G) :
    ∃ r : ℝ,
      (r : AddCircle (1 : ℝ)) = addCharPhase ψ x ∧
      |r| = charPhaseNorm ψ x ∧
      ψ x = Complex.exp (2 * Real.pi * r * Complex.I) := by
  obtain ⟨r, hr_coe, hr_abs⟩ := exists_signed_lift (addCharPhase ψ x)
  refine ⟨r, hr_coe, ?_, ?_⟩
  · rw [hr_abs, charPhaseNorm_def]
  · rw [apply_eq_unitTorusHomeo_addCharPhase, ← hr_coe, coe_unitTorusHomeo_real]

end CharacterPhase

/-!
### Exact Euclidean Chordal Identity and Two-Sided Jordan Bounds

Relating the intrinsic torus distance `charPhaseNorm ψ x` to the ambient Euclidean distance
`‖ψ x - 1‖` in `ℂ` is fundamental to passing between physical Bohr neighborhoods and Fourier
sums. Using the signed lift `|r| = charPhaseNorm ψ x ≤ 1 / 2` so that `π * charPhaseNorm ψ x`
lies in `[0, π / 2]`, we prove the exact identity `‖ψ x - 1‖ = 2 * sin (π * charPhaseNorm ψ x)`
and deduce the sharp linear bounds `4 * charPhaseNorm ψ x ≤ ‖ψ x - 1‖` and
`‖ψ x - 1‖ ≤ 2 * π * charPhaseNorm ψ x`.
-/

section ChordalAndJordanBounds

private lemma abs_sin_pi_mul_eq_sin_pi_mul_abs (r : ℝ) :
    |Real.sin (Real.pi * r)| = |Real.sin (Real.pi * |r|)| := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg hr, mul_neg, Real.sin_neg, abs_neg]

/-- Exact Euclidean chordal length formula on the additive unit torus `AddCircle (1 : ℝ)`. -/
theorem norm_coe_unitTorusHomeo_sub_one (t : AddCircle (1 : ℝ)) :
    ‖(unitTorusHomeo t : ℂ) - 1‖ = 2 * Real.sin (Real.pi * ‖t‖) := by
  obtain ⟨r, hr_coe, hr_abs, hr_le⟩ := exists_signed_lift_le_half t
  have hunit : (unitTorusHomeo t : ℂ) = Complex.exp (2 * Real.pi * r * Complex.I) := by
    rw [← hr_coe, coe_unitTorusHomeo_real]
  have hexp :
      Complex.exp (2 * Real.pi * r * Complex.I) =
        Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  have hhalf : (2 * Real.pi * r) / 2 = Real.pi * r := by ring
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  rw [hunit, hexp, Complex.norm_exp_I_mul_ofReal_sub_one, hhalf, Real.norm_eq_abs, abs_mul, htwo]
  rw [abs_sin_pi_mul_eq_sin_pi_mul_abs, hr_abs]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * ‖t‖) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (norm_nonneg t))
    have hle_half : ‖t‖ ≤ 1 / 2 := hr_abs ▸ hr_le
    nlinarith [Real.pi_pos]
  rw [abs_of_nonneg hsin_nonneg]

/-- Jordan lower bound on the additive unit torus: `4 * ‖t‖ ≤ ‖unitTorusHomeo t - 1‖`. -/
theorem four_mul_norm_le_chordal (t : AddCircle (1 : ℝ)) :
    4 * ‖t‖ ≤ ‖(unitTorusHomeo t : ℂ) - 1‖ := by
  rw [norm_coe_unitTorusHomeo_sub_one]
  have h0 : 0 ≤ Real.pi * ‖t‖ := mul_nonneg Real.pi_pos.le (norm_nonneg t)
  have h1 : Real.pi * ‖t‖ ≤ Real.pi / 2 := by
    have ht := norm_unitAddCircle_le_half t
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin h0 h1
  have hcancel : 2 / Real.pi * (Real.pi * ‖t‖) = 2 * ‖t‖ := by field_simp [Real.pi_ne_zero]
  rw [hcancel] at hjordan
  linarith

/-- Linear upper bound on the additive unit torus: `‖unitTorusHomeo t - 1‖ ≤ 2 * π * ‖t‖`. -/
theorem chordal_le_two_pi_mul_norm (t : AddCircle (1 : ℝ)) :
    ‖(unitTorusHomeo t : ℂ) - 1‖ ≤ 2 * Real.pi * ‖t‖ := by
  rw [norm_coe_unitTorusHomeo_sub_one]
  have h0 : 0 ≤ Real.pi * ‖t‖ := mul_nonneg Real.pi_pos.le (norm_nonneg t)
  have hsin := Real.sin_le h0
  linarith

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Exact Euclidean chordal identity `‖ψ x - 1‖ = 2 * sin (π * charPhaseNorm ψ x)`. -/
theorem norm_apply_sub_one_eq_two_mul_sin (ψ : AddChar G ℂ) (x : G) :
    ‖ψ x - 1‖ = 2 * Real.sin (Real.pi * charPhaseNorm ψ x) := by
  rw [apply_eq_unitTorusHomeo_addCharPhase, charPhaseNorm_def]
  exact norm_coe_unitTorusHomeo_sub_one (addCharPhase ψ x)

/-- Jordan chordal lower bound `4 * charPhaseNorm ψ x ≤ ‖ψ x - 1‖`. -/
theorem four_mul_charPhaseNorm_le_norm_sub_one (ψ : AddChar G ℂ) (x : G) :
    4 * charPhaseNorm ψ x ≤ ‖ψ x - 1‖ := by
  rw [apply_eq_unitTorusHomeo_addCharPhase, charPhaseNorm_def]
  exact four_mul_norm_le_chordal (addCharPhase ψ x)

/-- Linear chordal upper bound `‖ψ x - 1‖ ≤ 2 * π * charPhaseNorm ψ x`. -/
theorem norm_sub_one_le_two_pi_mul_charPhaseNorm (ψ : AddChar G ℂ) (x : G) :
    ‖ψ x - 1‖ ≤ 2 * Real.pi * charPhaseNorm ψ x := by
  rw [apply_eq_unitTorusHomeo_addCharPhase, charPhaseNorm_def]
  exact chordal_le_two_pi_mul_norm (addCharPhase ψ x)

/-- Two-sided Jordan sandwich inequality comparing `‖ψ x - 1‖` with `charPhaseNorm ψ x`. -/
theorem jordan_chordal_bounds (ψ : AddChar G ℂ) (x : G) :
    4 * charPhaseNorm ψ x ≤ ‖ψ x - 1‖ ∧ ‖ψ x - 1‖ ≤ 2 * Real.pi * charPhaseNorm ψ x :=
  ⟨four_mul_charPhaseNorm_le_norm_sub_one ψ x, norm_sub_one_le_two_pi_mul_charPhaseNorm ψ x⟩

/-- Translation-invariant chordal formula for character differences `‖ψ x - ψ y‖`. -/
theorem norm_apply_sub_apply_eq_two_mul_sin (ψ : AddChar G ℂ) (x y : G) :
    ‖ψ x - ψ y‖ = 2 * Real.sin (Real.pi * charPhaseNorm ψ (x - y)) := by
  have hfact : ψ x - ψ y = ψ y * (ψ (x - y) - 1) := by
    rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [hfact, norm_mul, ψ.norm_apply y, one_mul]
  exact norm_apply_sub_one_eq_two_mul_sin ψ (x - y)

/-- Jordan lower bound for character differences `‖ψ x - ψ y‖`. -/
theorem four_mul_charPhaseNorm_sub_le_norm_sub (ψ : AddChar G ℂ) (x y : G) :
    4 * charPhaseNorm ψ (x - y) ≤ ‖ψ x - ψ y‖ := by
  rw [norm_apply_sub_apply_eq_two_mul_sin, ← norm_apply_sub_one_eq_two_mul_sin]
  exact four_mul_charPhaseNorm_le_norm_sub_one ψ (x - y)

/-- Linear upper bound for character differences `‖ψ x - ψ y‖`. -/
theorem norm_sub_le_two_pi_mul_charPhaseNorm_sub (ψ : AddChar G ℂ) (x y : G) :
    ‖ψ x - ψ y‖ ≤ 2 * Real.pi * charPhaseNorm ψ (x - y) := by
  rw [norm_apply_sub_apply_eq_two_mul_sin, ← norm_apply_sub_one_eq_two_mul_sin]
  exact norm_sub_one_le_two_pi_mul_charPhaseNorm ψ (x - y)

end ChordalAndJordanBounds

/-!
### Multi-Character Maximum Phase Norm

For a finite frequency set `Γ : Finset (AddChar G ℂ)`, the uniform Bohr seminorm `maxPhaseNorm Γ x`
takes the maximum of `charPhaseNorm ψ x` across `ψ ∈ Γ` (with convention `0` when `Γ = ∅`).
-/

section MaxPhaseNorm

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The uniform multi-character phase norm `max_{ψ ∈ Γ} ‖ψ(x)‖_{ℝ/ℤ}`, equal to `0` when `Γ` is
empty. -/
@[expose]
noncomputable def maxPhaseNorm (Γ : Finset (AddChar G ℂ)) (x : G) : ℝ :=
  if h : Γ.Nonempty then Γ.sup' h (fun ψ ↦ charPhaseNorm ψ x) else 0

lemma maxPhaseNorm_def (Γ : Finset (AddChar G ℂ)) (x : G) :
    maxPhaseNorm Γ x =
      if h : Γ.Nonempty then Γ.sup' h (fun ψ ↦ charPhaseNorm ψ x) else 0 :=
  rfl

/-- Over the empty frequency set, `maxPhaseNorm ∅ x` vanishes identically. -/
@[scoped simp]
theorem maxPhaseNorm_empty (x : G) : maxPhaseNorm (∅ : Finset (AddChar G ℂ)) x = 0 := by
  simp [maxPhaseNorm_def]

/-- When `Γ` is nonempty, `maxPhaseNorm Γ x` equals the `Finset.sup'` of `charPhaseNorm ψ x`. -/
theorem maxPhaseNorm_of_nonempty {Γ : Finset (AddChar G ℂ)} (h : Γ.Nonempty) (x : G) :
    maxPhaseNorm Γ x = Γ.sup' h (fun ψ ↦ charPhaseNorm ψ x) := by
  simp [maxPhaseNorm_def, h]

/-- On a singleton frequency set `{ψ}`, `maxPhaseNorm` reduces to `charPhaseNorm ψ`. -/
@[scoped simp]
theorem maxPhaseNorm_singleton (ψ : AddChar G ℂ) (x : G) :
    maxPhaseNorm {ψ} x = charPhaseNorm ψ x := by
  rw [maxPhaseNorm_of_nonempty (Finset.singleton_nonempty ψ)]
  exact Finset.sup'_singleton _

/-- Every constituent character `ψ ∈ Γ` has phase norm bounded above by `maxPhaseNorm Γ x`. -/
theorem charPhaseNorm_le_maxPhaseNorm {Γ : Finset (AddChar G ℂ)} {ψ : AddChar G ℂ}
    (hψ : ψ ∈ Γ) (x : G) :
    charPhaseNorm ψ x ≤ maxPhaseNorm Γ x := by
  have hne : Γ.Nonempty := ⟨ψ, hψ⟩
  rw [maxPhaseNorm_of_nonempty hne]
  exact Finset.le_sup' (fun χ ↦ charPhaseNorm χ x) hψ

/-- Fundamental characterizing equivalence: for any nonnegative radius `0 ≤ ρ`,
`maxPhaseNorm Γ x ≤ ρ` holds if and only if `charPhaseNorm ψ x ≤ ρ` for every `ψ ∈ Γ`. -/
theorem maxPhaseNorm_le_iff {Γ : Finset (AddChar G ℂ)} {x : G} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    maxPhaseNorm Γ x ≤ ρ ↔ ∀ ψ ∈ Γ, charPhaseNorm ψ x ≤ ρ := by
  by_cases hne : Γ.Nonempty
  · rw [maxPhaseNorm_of_nonempty hne, Finset.sup'_le_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [maxPhaseNorm_empty]
    constructor
    · intro _ ψ hψ
      exact False.elim (Finset.notMem_empty ψ hψ)
    · intro _
      exact hρ

/-- `maxPhaseNorm Γ x` is always nonnegative. -/
theorem maxPhaseNorm_nonneg (Γ : Finset (AddChar G ℂ)) (x : G) : 0 ≤ maxPhaseNorm Γ x := by
  by_cases hne : Γ.Nonempty
  · obtain ⟨ψ, hψ⟩ := hne
    exact (charPhaseNorm_nonneg ψ x).trans (charPhaseNorm_le_maxPhaseNorm hψ x)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [maxPhaseNorm_empty]

/-- `maxPhaseNorm Γ x` never exceeds `1 / 2`. -/
theorem maxPhaseNorm_le_half (Γ : Finset (AddChar G ℂ)) (x : G) : maxPhaseNorm Γ x ≤ 1 / 2 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by
    norm_num
  rw [maxPhaseNorm_le_iff hhalf]
  intro ψ _
  exact charPhaseNorm_le_half ψ x

/-- At the group identity `0 : G`, `maxPhaseNorm Γ 0` vanishes. -/
@[scoped simp]
theorem maxPhaseNorm_zero_right (Γ : Finset (AddChar G ℂ)) : maxPhaseNorm Γ (0 : G) = 0 := by
  apply le_antisymm
  · rw [maxPhaseNorm_le_iff le_rfl]
    intro ψ _
    rw [charPhaseNorm_zero_right]
  · exact maxPhaseNorm_nonneg Γ 0

/-- Symmetry of `maxPhaseNorm` under group negation: `maxPhaseNorm Γ (-x) = maxPhaseNorm Γ x`. -/
@[scoped simp]
theorem maxPhaseNorm_neg (Γ : Finset (AddChar G ℂ)) (x : G) :
    maxPhaseNorm Γ (-x) = maxPhaseNorm Γ x := by
  by_cases hne : Γ.Nonempty
  · rw [maxPhaseNorm_of_nonempty hne, maxPhaseNorm_of_nonempty hne]
    congr 1
    ext ψ
    exact charPhaseNorm_neg_right ψ x
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [maxPhaseNorm_empty, maxPhaseNorm_empty]

/-- Symmetry of `maxPhaseNorm` on differences `x - y`. -/
theorem maxPhaseNorm_sub_comm (Γ : Finset (AddChar G ℂ)) (x y : G) :
    maxPhaseNorm Γ (x - y) = maxPhaseNorm Γ (y - x) := by
  rw [← neg_sub y x, maxPhaseNorm_neg]

/-- Triangle inequality for `maxPhaseNorm` on sums `x + y`. -/
theorem maxPhaseNorm_add_le (Γ : Finset (AddChar G ℂ)) (x y : G) :
    maxPhaseNorm Γ (x + y) ≤ maxPhaseNorm Γ x + maxPhaseNorm Γ y := by
  have hsum_nonneg : 0 ≤ maxPhaseNorm Γ x + maxPhaseNorm Γ y :=
    add_nonneg (maxPhaseNorm_nonneg Γ x) (maxPhaseNorm_nonneg Γ y)
  rw [maxPhaseNorm_le_iff hsum_nonneg]
  intro ψ hψ
  calc
    charPhaseNorm ψ (x + y) ≤ charPhaseNorm ψ x + charPhaseNorm ψ y :=
      charPhaseNorm_add_le ψ x y
    _ ≤ maxPhaseNorm Γ x + maxPhaseNorm Γ y :=
      add_le_add (charPhaseNorm_le_maxPhaseNorm hψ x) (charPhaseNorm_le_maxPhaseNorm hψ y)

/-- Triangle inequality for `maxPhaseNorm` on differences `x - y`. -/
theorem maxPhaseNorm_sub_le (Γ : Finset (AddChar G ℂ)) (x y : G) :
    maxPhaseNorm Γ (x - y) ≤ maxPhaseNorm Γ x + maxPhaseNorm Γ y := by
  rw [sub_eq_add_neg]
  calc
    maxPhaseNorm Γ (x + -y) ≤ maxPhaseNorm Γ x + maxPhaseNorm Γ (-y) :=
      maxPhaseNorm_add_le Γ x (-y)
    _ = maxPhaseNorm Γ x + maxPhaseNorm Γ y := by
      rw [maxPhaseNorm_neg]

/-- Natural-number dilation bound for `maxPhaseNorm`. -/
theorem maxPhaseNorm_nsmul_le (Γ : Finset (AddChar G ℂ)) (n : ℕ) (x : G) :
    maxPhaseNorm Γ (n • x) ≤ (n : ℝ) * maxPhaseNorm Γ x := by
  have hnonneg : 0 ≤ (n : ℝ) * maxPhaseNorm Γ x :=
    mul_nonneg (Nat.cast_nonneg n) (maxPhaseNorm_nonneg Γ x)
  rw [maxPhaseNorm_le_iff hnonneg]
  intro ψ hψ
  calc
    charPhaseNorm ψ (n • x) ≤ (n : ℝ) * charPhaseNorm ψ x :=
      charPhaseNorm_nsmul_le ψ n x
    _ ≤ (n : ℝ) * maxPhaseNorm Γ x :=
      mul_le_mul_of_nonneg_left (charPhaseNorm_le_maxPhaseNorm hψ x) (Nat.cast_nonneg n)

/-- Integer dilation bound for `maxPhaseNorm`. -/
theorem maxPhaseNorm_zsmul_le (Γ : Finset (AddChar G ℂ)) (n : ℤ) (x : G) :
    maxPhaseNorm Γ (n • x) ≤ |(n : ℝ)| * maxPhaseNorm Γ x := by
  have hnonneg : 0 ≤ |(n : ℝ)| * maxPhaseNorm Γ x :=
    mul_nonneg (abs_nonneg _) (maxPhaseNorm_nonneg Γ x)
  rw [maxPhaseNorm_le_iff hnonneg]
  intro ψ hψ
  calc
    charPhaseNorm ψ (n • x) ≤ |(n : ℝ)| * charPhaseNorm ψ x :=
      charPhaseNorm_zsmul_le ψ n x
    _ ≤ |(n : ℝ)| * maxPhaseNorm Γ x :=
      mul_le_mul_of_nonneg_left (charPhaseNorm_le_maxPhaseNorm hψ x) (abs_nonneg _)

/-- Monotonicity of `maxPhaseNorm` with respect to frequency-set inclusion `Γ₁ ⊆ Γ₂`. -/
theorem maxPhaseNorm_mono {Γ₁ Γ₂ : Finset (AddChar G ℂ)} (hsub : Γ₁ ⊆ Γ₂) (x : G) :
    maxPhaseNorm Γ₁ x ≤ maxPhaseNorm Γ₂ x := by
  rw [maxPhaseNorm_le_iff (maxPhaseNorm_nonneg Γ₂ x)]
  intro ψ hψ
  exact charPhaseNorm_le_maxPhaseNorm (hsub hψ) x

/-- `maxPhaseNorm Γ x = 0` holds if and only if `ψ x = 1` for all `ψ ∈ Γ`. -/
theorem maxPhaseNorm_eq_zero_iff (Γ : Finset (AddChar G ℂ)) (x : G) :
    maxPhaseNorm Γ x = 0 ↔ ∀ ψ ∈ Γ, ψ x = 1 := by
  have hle_iff := maxPhaseNorm_le_iff (Γ := Γ) (x := x) (ρ := 0) le_rfl
  constructor
  · intro h0 ψ hψ
    have hψ_le : charPhaseNorm ψ x ≤ 0 := (hle_iff.mp h0.le) ψ hψ
    have hψ_eq : charPhaseNorm ψ x = 0 := le_antisymm hψ_le (charPhaseNorm_nonneg ψ x)
    exact (charPhaseNorm_eq_zero_iff ψ x).mp hψ_eq
  · intro hall
    apply le_antisymm
    · rw [hle_iff]
      intro ψ hψ
      rw [(charPhaseNorm_eq_zero_iff ψ x).mpr (hall ψ hψ)]
    · exact maxPhaseNorm_nonneg Γ x

/-- Uniform Euclidean chordal bound controlled by `maxPhaseNorm Γ x`. -/
theorem norm_sub_one_le_two_pi_mul_maxPhaseNorm {Γ : Finset (AddChar G ℂ)} {ψ : AddChar G ℂ}
    (hψ : ψ ∈ Γ) (x : G) :
    ‖ψ x - 1‖ ≤ 2 * Real.pi * maxPhaseNorm Γ x := by
  calc
    ‖ψ x - 1‖ ≤ 2 * Real.pi * charPhaseNorm ψ x :=
      norm_sub_one_le_two_pi_mul_charPhaseNorm ψ x
    _ ≤ 2 * Real.pi * maxPhaseNorm Γ x := by
      apply mul_le_mul_of_nonneg_left (charPhaseNorm_le_maxPhaseNorm hψ x)
      positivity

/-- Inverse uniform Jordan transfer: if `‖ψ x - 1‖ ≤ ε` for every `ψ ∈ Γ` with `0 ≤ ε`, then
`maxPhaseNorm Γ x ≤ ε / 4`. -/
theorem maxPhaseNorm_le_div_four_of_norm_sub_one_le {Γ : Finset (AddChar G ℂ)} {x : G}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ε) :
    maxPhaseNorm Γ x ≤ ε / 4 := by
  have hdiv : 0 ≤ ε / 4 := by
    linarith
  rw [maxPhaseNorm_le_iff hdiv]
  intro ψ hψ
  have hj := four_mul_charPhaseNorm_le_norm_sub_one ψ x
  have hψ_le := h ψ hψ
  linarith

end MaxPhaseNorm

/-!
### Bohr Phase Balls, Dirichlet-Minkowski Volume Bound, and Global `4^d` Doubling

On a finite abelian group `[AddCommGroup G] [Fintype G]`, the sublevel set
`phaseBall Γ ρ = {x : G | maxPhaseNorm Γ x ≤ ρ}` is the closed Bohr set of frequency set `Γ` and
Archimedean radius `ρ`. Partitioning `[0, 1)^Γ` into `M^|Γ|` equal boxes of side `1 / M` yields the
Dirichlet-Minkowski lower volume bound (Tao-Vu, Lemma 4.20), while partitioning `[-2ρ, 2ρ]^Γ` into
`4^|Γ|` intervals of length `ρ` via signed torus lifts yields the global `4^|Γ|` doubling estimate
(Tao-Vu, Lemma 4.22) valid for all `ρ ≥ 0`.
-/

section PhaseBall

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The Bohr phase sublevel set `{x : G | maxPhaseNorm Γ x ≤ ρ}` associated with a frequency set
`Γ` and radius `ρ : ℝ`. -/
@[expose]
noncomputable def phaseBall (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  Finset.univ.filter (fun x ↦ maxPhaseNorm Γ x ≤ ρ)

lemma phaseBall_def (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    phaseBall Γ ρ = Finset.univ.filter (fun x ↦ maxPhaseNorm Γ x ≤ ρ) :=
  rfl

/-- Membership characterization for `phaseBall Γ ρ`. -/
@[scoped simp]
theorem mem_phaseBall {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ phaseBall Γ ρ ↔ maxPhaseNorm Γ x ≤ ρ := by
  simp [phaseBall_def]

/-- Coordinatewise membership characterization for `phaseBall Γ ρ` when `0 ≤ ρ`. -/
theorem mem_phaseBall_iff_forall {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : G} :
    x ∈ phaseBall Γ ρ ↔ ∀ ψ ∈ Γ, charPhaseNorm ψ x ≤ ρ := by
  rw [mem_phaseBall, maxPhaseNorm_le_iff hρ]

/-- For every `0 ≤ ρ`, the group identity `0 : G` belongs to `phaseBall Γ ρ`. -/
theorem zero_mem_phaseBall {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : G) ∈ phaseBall Γ ρ := by
  rw [mem_phaseBall, maxPhaseNorm_zero_right]
  exact hρ

/-- Every Bohr phase ball of nonnegative radius is nonempty. -/
theorem phaseBall_nonempty {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (phaseBall Γ ρ).Nonempty :=
  ⟨0, zero_mem_phaseBall hρ⟩

/-- Symmetry of Bohr phase balls under negation. -/
theorem neg_mem_phaseBall {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G}
    (hx : x ∈ phaseBall Γ ρ) :
    -x ∈ phaseBall Γ ρ := by
  rw [mem_phaseBall, maxPhaseNorm_neg]
  exact mem_phaseBall.mp hx

/-- Additive grading of Bohr phase balls into radius `ρ₁ + ρ₂`. -/
theorem add_mem_phaseBall {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} {x y : G}
    (hx : x ∈ phaseBall Γ ρ₁) (hy : y ∈ phaseBall Γ ρ₂) :
    x + y ∈ phaseBall Γ (ρ₁ + ρ₂) := by
  rw [mem_phaseBall] at hx hy ⊢
  exact (maxPhaseNorm_add_le Γ x y).trans (add_le_add hx hy)

/-- Difference grading of Bohr phase balls. -/
theorem sub_mem_phaseBall {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} {x y : G}
    (hx : x ∈ phaseBall Γ ρ₁) (hy : y ∈ phaseBall Γ ρ₂) :
    x - y ∈ phaseBall Γ (ρ₁ + ρ₂) := by
  rw [sub_eq_add_neg]
  exact add_mem_phaseBall hx (neg_mem_phaseBall hy)

/-- Monotonicity of `phaseBall Γ ρ` in the radius parameter `ρ`. -/
theorem phaseBall_mono_radius {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    phaseBall Γ ρ₁ ⊆ phaseBall Γ ρ₂ := by
  intro x hx
  rw [mem_phaseBall] at hx ⊢
  exact hx.trans hρ

/-- Antitonicity of `phaseBall Γ ρ` with respect to frequency-set enlargement `Γ₁ ⊆ Γ₂`. -/
theorem phaseBall_anti_freq {Γ₁ Γ₂ : Finset (AddChar G ℂ)} (hΓ : Γ₁ ⊆ Γ₂) (ρ : ℝ) :
    phaseBall Γ₂ ρ ⊆ phaseBall Γ₁ ρ := by
  intro x hx
  rw [mem_phaseBall] at hx ⊢
  exact (maxPhaseNorm_mono hΓ x).trans hx

/-- For radii `1 / 2 ≤ ρ`, the Bohr phase ball equals all of `G`. -/
theorem phaseBall_eq_univ_of_half_le {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    phaseBall Γ ρ = Finset.univ := by
  ext x
  simp only [mem_phaseBall, Finset.mem_univ, iff_true]
  exact (maxPhaseNorm_le_half Γ x).trans hρ

/-- Over the empty frequency set and `0 ≤ ρ`, `phaseBall ∅ ρ` equals `Finset.univ`. -/
theorem phaseBall_empty_freq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    phaseBall (∅ : Finset (AddChar G ℂ)) ρ = Finset.univ := by
  ext x
  simp only [mem_phaseBall, maxPhaseNorm_empty, Finset.mem_univ, iff_true]
  exact hρ

private noncomputable def unitBin (M : ℕ) (hM : 1 ≤ M) (t : AddCircle (1 : ℝ)) : Fin M :=
  ⟨⌊(M : ℝ) * unitIntervalLift t⌋₊, by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hnonneg : 0 ≤ (M : ℝ) * unitIntervalLift t :=
      mul_nonneg hM_pos.le (unitIntervalLift_nonneg t)
    rw [Nat.floor_lt hnonneg]
    calc
      (M : ℝ) * unitIntervalLift t < (M : ℝ) * 1 :=
        mul_lt_mul_of_pos_left (unitIntervalLift_lt_one t) hM_pos
      _ = (M : ℝ) := mul_one (M : ℝ)⟩

private lemma norm_sub_le_one_div_of_unitBin_eq {M : ℕ} (hM : 1 ≤ M)
    {s t : AddCircle (1 : ℝ)} (hbin : unitBin M hM s = unitBin M hM t) :
    ‖s - t‖ ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hval : ⌊(M : ℝ) * unitIntervalLift s⌋₊ = ⌊(M : ℝ) * unitIntervalLift t⌋₊ :=
    congrArg Fin.val hbin
  set k : ℕ := ⌊(M : ℝ) * unitIntervalLift s⌋₊
  have hs_lo : (k : ℝ) ≤ (M : ℝ) * unitIntervalLift s :=
    Nat.floor_le (mul_nonneg hM_pos.le (unitIntervalLift_nonneg s))
  have hs_hi : (M : ℝ) * unitIntervalLift s < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one ((M : ℝ) * unitIntervalLift s)
  have ht_lo : (k : ℝ) ≤ (M : ℝ) * unitIntervalLift t := by
    rw [hval]
    exact Nat.floor_le (mul_nonneg hM_pos.le (unitIntervalLift_nonneg t))
  have ht_hi : (M : ℝ) * unitIntervalLift t < (k : ℝ) + 1 := by
    rw [hval]
    exact Nat.lt_floor_add_one ((M : ℝ) * unitIntervalLift t)
  have hdiff_mul : |(M : ℝ) * unitIntervalLift s - (M : ℝ) * unitIntervalLift t| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hdiff : |unitIntervalLift s - unitIntervalLift t| ≤ 1 / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos, mul_comm]
    calc
      (M : ℝ) * |unitIntervalLift s - unitIntervalLift t| =
          |(M : ℝ)| * |unitIntervalLift s - unitIntervalLift t| := by
        rw [abs_of_pos hM_pos]
      _ = |(M : ℝ) * (unitIntervalLift s - unitIntervalLift t)| :=
        (abs_mul (M : ℝ) _).symm
      _ = |(M : ℝ) * unitIntervalLift s - (M : ℝ) * unitIntervalLift t| := by
        rw [mul_sub]
      _ ≤ 1 := hdiff_mul
  have hcoe : (((unitIntervalLift s - unitIntervalLift t) : ℝ) : AddCircle (1 : ℝ)) = s - t := by
    rw [coe_sub_unitAddCircle, unitIntervalLift_coe s, unitIntervalLift_coe t]
  rw [← hcoe]
  exact (norm_coe_unitAddCircle_le_abs _).trans hdiff

/-- Natural-number `M`-box pigeonhole lower bound: for every integer `M ≥ 1`,
`Fintype.card G ≤ (phaseBall Γ (1 / M)).card * M ^ Γ.card`. -/
theorem card_le_card_phaseBall_one_div_mul_pow (Γ : Finset (AddChar G ℂ)) {M : ℕ}
    (hM : 1 ≤ M) :
    Fintype.card G ≤ (phaseBall Γ (1 / (M : ℝ))).card * M ^ Γ.card := by
  classical
  let profile : G → (Γ → Fin M) :=
    fun x ψ ↦ unitBin M hM (addCharPhase ψ.1 x)
  have hmaps :
      Set.MapsTo profile ↑(Finset.univ : Finset G) ↑(Finset.univ : Finset (Γ → Fin M)) := by
    intro x _
    exact Finset.mem_coe.mpr (Finset.mem_univ (profile x))
  have hfiber_bound :
      ∀ c ∈ (Finset.univ : Finset (Γ → Fin M)),
        (Finset.univ.filter (fun x : G ↦ profile x = c)).card ≤
          (phaseBall Γ (1 / (M : ℝ))).card := by
    intro c _
    set Fc : Finset G := Finset.univ.filter (fun x : G ↦ profile x = c)
    by_cases hFc : Fc.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hFc
      have hx₀_prof : profile x₀ = c := (Finset.mem_filter.mp hx₀).2
      refine Finset.card_le_card_of_injOn (fun x : G ↦ x - x₀) ?_ ?_
      · intro x hx
        have hx_prof : profile x = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hM_nonneg : (0 : ℝ) ≤ 1 / (M : ℝ) := by
          positivity
        rw [Finset.mem_coe, mem_phaseBall_iff_forall hM_nonneg]
        intro ψ hψ
        have hbin_eq :
            unitBin M hM (addCharPhase ψ x) = unitBin M hM (addCharPhase ψ x₀) :=
          congrFun (hx_prof.trans hx₀_prof.symm) ⟨ψ, hψ⟩
        rw [charPhaseNorm_def, addCharPhase_sub_right]
        exact norm_sub_le_one_div_of_unitBin_eq hM hbin_eq
      · intro x₁ _ x₂ _ hsub
        exact sub_left_injective hsub
    · rw [Finset.not_nonempty_iff_eq_empty] at hFc
      rw [hFc, Finset.card_empty]
      exact Nat.zero_le _
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  calc
    Fintype.card G = (Finset.univ : Finset G).card := Finset.card_univ.symm
    _ = ∑ c ∈ (Finset.univ : Finset (Γ → Fin M)),
          (Finset.univ.filter (fun x : G ↦ profile x = c)).card := hsum
    _ ≤ ∑ _c ∈ (Finset.univ : Finset (Γ → Fin M)), (phaseBall Γ (1 / (M : ℝ))).card :=
      Finset.sum_le_sum hfiber_bound
    _ = (Finset.univ : Finset (Γ → Fin M)).card * (phaseBall Γ (1 / (M : ℝ))).card := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = M ^ Γ.card * (phaseBall Γ (1 / (M : ℝ))).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ = (phaseBall Γ (1 / (M : ℝ))).card * M ^ Γ.card :=
      Nat.mul_comm _ _

/-- Real-valued integer `M`-box pigeonhole lower bound: for every `1 ≤ M`,
`(Fintype.card G : ℝ) ≤ ((phaseBall Γ (1 / M)).card : ℝ) * (M : ℝ) ^ Γ.card`. -/
theorem real_card_le_card_phaseBall_one_div_mul_pow (Γ : Finset (AddChar G ℂ)) {M : ℕ}
    (hM : 1 ≤ M) :
    (Fintype.card G : ℝ) ≤ ((phaseBall Γ (1 / (M : ℝ))).card : ℝ) * (M : ℝ) ^ Γ.card := by
  have hnat := card_le_card_phaseBall_one_div_mul_pow Γ hM
  exact_mod_cast hnat

/-- Dirichlet-Minkowski lower volume bound for Bohr sets (Tao and Vu, *Additive Combinatorics*,
Lemma 4.20): for every `0 < ρ ≤ 1`,
`(ρ / 2) ^ Γ.card * (Fintype.card G : ℝ) ≤ ((phaseBall Γ ρ).card : ℝ)`. -/
theorem phaseBall_card_lower_bound (Γ : Finset (AddChar G ℂ)) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (ρ / 2) ^ Γ.card * (Fintype.card G : ℝ) ≤ ((phaseBall Γ ρ).card : ℝ) := by
  set M : ℕ := ⌊1 / ρ⌋₊ + 1
  have hM_one : 1 ≤ M := Nat.le_add_left 1 ⌊1 / ρ⌋₊
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM_one)
  have hinv_lt : 1 / ρ < (M : ℝ) := by
    change 1 / ρ < ((⌊1 / ρ⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one (1 / ρ)
  have hone_div_le : 1 / (M : ℝ) ≤ ρ := by
    rw [div_le_iff₀ hM_pos]
    have h := (div_lt_iff₀ hρ₀).mp hinv_lt
    linarith
  have hone_le_inv : 1 ≤ 1 / ρ := one_le_one_div hρ₀ hρ₁
  have hfloor_le : (⌊1 / ρ⌋₊ : ℝ) ≤ 1 / ρ := Nat.floor_le (by positivity)
  have hM_le : (M : ℝ) ≤ 2 / ρ := by
    have hM_cast : (M : ℝ) = (⌊1 / ρ⌋₊ : ℝ) + 1 := by
      change ((⌊1 / ρ⌋₊ + 1 : ℕ) : ℝ) = (⌊1 / ρ⌋₊ : ℝ) + 1
      push_cast
      rfl
    have htwo : 1 / ρ + 1 / ρ = 2 / ρ := by ring
    linarith
  have hcard_mono :
      ((phaseBall Γ (1 / (M : ℝ))).card : ℝ) ≤ ((phaseBall Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (phaseBall_mono_radius hone_div_le)
  have hpow_le : (M : ℝ) ^ Γ.card ≤ (2 / ρ) ^ Γ.card := pow_le_pow_left₀ hM_pos.le hM_le Γ.card
  have hbox := real_card_le_card_phaseBall_one_div_mul_pow Γ hM_one
  have hstep : (Fintype.card G : ℝ) ≤ ((phaseBall Γ ρ).card : ℝ) * (2 / ρ) ^ Γ.card := by
    calc
      (Fintype.card G : ℝ) ≤
          ((phaseBall Γ (1 / (M : ℝ))).card : ℝ) * (M : ℝ) ^ Γ.card := hbox
      _ ≤ ((phaseBall Γ ρ).card : ℝ) * (2 / ρ) ^ Γ.card :=
        mul_le_mul hcard_mono hpow_le (by positivity) (Nat.cast_nonneg _)
  have hpos_pow : 0 ≤ (ρ / 2) ^ Γ.card := by positivity
  calc
    (ρ / 2) ^ Γ.card * (Fintype.card G : ℝ) ≤
        (ρ / 2) ^ Γ.card * (((phaseBall Γ ρ).card : ℝ) * (2 / ρ) ^ Γ.card) :=
      mul_le_mul_of_nonneg_left hstep hpos_pow
    _ = ((phaseBall Γ ρ).card : ℝ) * ((ρ / 2) * (2 / ρ)) ^ Γ.card := by
      rw [mul_pow]
      ring
    _ = ((phaseBall Γ ρ).card : ℝ) := by
      have hcancel : (ρ / 2) * (2 / ρ) = 1 := by field_simp [hρ₀.ne']
      rw [hcancel, one_pow, mul_one]

private noncomputable def quadrantCell (ρ r : ℝ) : Fin 4 :=
  if r < -ρ then 0
  else if r < 0 then 1
  else if r ≤ ρ then 2
  else 3

private lemma abs_sub_le_of_quadrantCell_eq {ρ r₁ r₂ : ℝ}
    (hr₁ : |r₁| ≤ 2 * ρ) (hr₂ : |r₂| ≤ 2 * ρ)
    (hcell : quadrantCell ρ r₁ = quadrantCell ρ r₂) :
    |r₁ - r₂| ≤ ρ := by
  obtain ⟨hr₁_lo, hr₁_hi⟩ := abs_le.mp hr₁
  obtain ⟨hr₂_lo, hr₂_hi⟩ := abs_le.mp hr₂
  unfold quadrantCell at hcell
  split_ifs at hcell
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · nomatch hcell
  · nomatch hcell
  · nomatch hcell
  · nomatch hcell
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · nomatch hcell
  · nomatch hcell
  · nomatch hcell
  · nomatch hcell
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · nomatch hcell
  · nomatch hcell
  · nomatch hcell
  · nomatch hcell
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `Fin 4`-valued cell partition of `phaseBall Γ (2 * ρ)` into `4 ^ Γ.card` fibers whose
pairwise differences lie inside `phaseBall Γ ρ`. -/
theorem exists_quadrant_cell_partition (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ cell : G → (Γ → Fin 4),
      ∀ x ∈ phaseBall Γ (2 * ρ), ∀ y ∈ phaseBall Γ (2 * ρ),
        cell x = cell y → x - y ∈ phaseBall Γ ρ := by
  refine ⟨fun x ψ ↦ quadrantCell ρ (signedLift (addCharPhase ψ.1 x)), ?_⟩
  intro x hx y hy hcell
  have h2ρ : 0 ≤ 2 * ρ := by linarith
  have hx_all := (mem_phaseBall_iff_forall h2ρ).mp hx
  have hy_all := (mem_phaseBall_iff_forall h2ρ).mp hy
  rw [mem_phaseBall_iff_forall hρ]
  intro ψ hψ
  have hx_abs : |signedLift (addCharPhase ψ x)| ≤ 2 * ρ := by
    rw [abs_signedLift, ← charPhaseNorm_def]
    exact hx_all ψ hψ
  have hy_abs : |signedLift (addCharPhase ψ y)| ≤ 2 * ρ := by
    rw [abs_signedLift, ← charPhaseNorm_def]
    exact hy_all ψ hψ
  have hdiff_abs :=
    abs_sub_le_of_quadrantCell_eq hx_abs hy_abs (congrFun hcell ⟨ψ, hψ⟩)
  have hcoe :
      (((signedLift (addCharPhase ψ x) - signedLift (addCharPhase ψ y)) : ℝ) :
          AddCircle (1 : ℝ)) = addCharPhase ψ (x - y) := by
    rw [addCharPhase_sub_right, coe_sub_unitAddCircle, signedLift_coe, signedLift_coe]
  rw [charPhaseNorm_def, ← hcoe]
  exact (norm_coe_unitAddCircle_le_abs _).trans hdiff_abs

/-- Global `4 ^ Γ.card` doubling bound for Bohr phase balls (Tao and Vu, *Additive Combinatorics*,
Lemma 4.22): for every `0 ≤ ρ`,
`(phaseBall Γ (2 * ρ)).card ≤ 4 ^ Γ.card * (phaseBall Γ ρ).card`. -/
theorem card_phaseBall_two_mul_le (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (phaseBall Γ (2 * ρ)).card ≤ 4 ^ Γ.card * (phaseBall Γ ρ).card := by
  classical
  obtain ⟨cell, hcell⟩ := exists_quadrant_cell_partition Γ hρ
  set S : Finset G := phaseBall Γ (2 * ρ)
  have hmaps : Set.MapsTo cell ↑S ↑(Finset.univ : Finset (Γ → Fin 4)) := by
    intro x _
    exact Finset.mem_coe.mpr (Finset.mem_univ (cell x))
  have hfiber_bound :
      ∀ c ∈ (Finset.univ : Finset (Γ → Fin 4)),
        (S.filter (fun x : G ↦ cell x = c)).card ≤ (phaseBall Γ ρ).card := by
    intro c _
    set Fc : Finset G := S.filter (fun x : G ↦ cell x = c)
    by_cases hFc : Fc.Nonempty
    · obtain ⟨y, hy⟩ := hFc
      have hy_S : y ∈ S := (Finset.mem_filter.mp hy).1
      have hy_c : cell y = c := (Finset.mem_filter.mp hy).2
      refine Finset.card_le_card_of_injOn (fun x : G ↦ x - y) ?_ ?_
      · intro x hx
        have hx_mem := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        rw [Finset.mem_coe]
        exact hcell x hx_mem.1 y hy_S (hx_mem.2.trans hy_c.symm)
      · intro x₁ _ x₂ _ hsub
        exact sub_left_injective hsub
    · rw [Finset.not_nonempty_iff_eq_empty] at hFc
      rw [hFc, Finset.card_empty]
      exact Nat.zero_le _
  calc
    S.card = ∑ c ∈ (Finset.univ : Finset (Γ → Fin 4)),
        (S.filter (fun x : G ↦ cell x = c)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _c ∈ (Finset.univ : Finset (Γ → Fin 4)), (phaseBall Γ ρ).card :=
      Finset.sum_le_sum hfiber_bound
    _ = (Finset.univ : Finset (Γ → Fin 4)).card * (phaseBall Γ ρ).card := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = 4 ^ Γ.card * (phaseBall Γ ρ).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- Real-valued formulation of the global `4 ^ Γ.card` Bohr doubling bound. -/
theorem real_card_phaseBall_two_mul_le (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((phaseBall Γ (2 * ρ)).card : ℝ) ≤ (4 : ℝ) ^ Γ.card * ((phaseBall Γ ρ).card : ℝ) := by
  have hnat := card_phaseBall_two_mul_le Γ hρ
  exact_mod_cast hnat

/-- Iterated `2 ^ k` radius doubling bound: for all `k : ℕ` and `0 ≤ ρ`,
`(phaseBall Γ (2 ^ k * ρ)).card ≤ (4 ^ Γ.card) ^ k * (phaseBall Γ ρ).card`. -/
theorem card_phaseBall_two_pow_mul_le (Γ : Finset (AddChar G ℂ)) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (phaseBall Γ ((2 : ℝ) ^ k * ρ)).card ≤ (4 ^ Γ.card) ^ k * (phaseBall Γ ρ).card := by
  induction k with
  | zero => rw [pow_zero, one_mul, pow_zero, one_mul]
  | succ m ih =>
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ m * ρ := by positivity
    have hsplit : (2 : ℝ) ^ (m + 1) * ρ = 2 * ((2 : ℝ) ^ m * ρ) := by ring
    rw [hsplit]
    calc
      (phaseBall Γ (2 * ((2 : ℝ) ^ m * ρ))).card ≤
          4 ^ Γ.card * (phaseBall Γ ((2 : ℝ) ^ m * ρ)).card :=
        card_phaseBall_two_mul_le Γ hpow_nonneg
      _ ≤ 4 ^ Γ.card * ((4 ^ Γ.card) ^ m * (phaseBall Γ ρ).card) := Nat.mul_le_mul_left _ ih
      _ = (4 ^ Γ.card) ^ (m + 1) * (phaseBall Γ ρ).card := by rw [pow_succ', Nat.mul_assoc]

end PhaseBall

/-!
### Cyclic Group Phase Formulas and Concrete Sharpness Witnesses

We establish closed formulas for `addCharPhase`, `charPhaseNorm`, and singleton `phaseBall` sets
on `ZMod n` via `AddChar.zmodAddEquiv` and `ZMod.toAddCircle`, and then evaluate concrete
witnesses on `ZMod 2`, `ZMod 4`, and `ZMod 5`. In particular, the non-trivial character on
`ZMod 2` at `1 : ZMod 2` attains `charPhaseNorm = 1 / 2` and `‖ψ 1 - 1‖ = 2`, proving sharpness
of the constant `4` in Jordan's lower bound `4 * charPhaseNorm ψ x ≤ ‖ψ x - 1‖`.
-/

section ConcreteWitnesses

/-- On `ZMod n` (`n ≠ 0`), the torus phase of `AddChar.zmodAddEquiv a` at `y` equals
`ZMod.toAddCircle (a * y)`. -/
theorem zmod_addCharPhase {n : ℕ} [NeZero n] (a y : ZMod n) :
    addCharPhase (AddChar.zmodAddEquiv a) y = ZMod.toAddCircle (a * y) := by
  apply unitTorusHomeo.injective
  have h1 : (AddChar.circleEquivComplex.symm (AddChar.zmodAddEquiv a)) y = AddChar.zmod n a y := by
    rw [AddChar.zmodAddEquiv_apply, AddEquiv.symm_apply_apply]
  rw [addCharPhase_def, Homeomorph.apply_symm_apply, unitTorusHomeo_apply, h1]
  rfl

/-- Explicit rational formula for `charPhaseNorm` on `ZMod n` at natural-number representatives:
`charPhaseNorm (AddChar.zmodAddEquiv a) b = min ((a * b) % n) (n - (a * b) % n) / n`. -/
theorem zmod_charPhaseNorm_natCast {n : ℕ} [NeZero n] (a b : ℕ) :
    charPhaseNorm (AddChar.zmodAddEquiv (a : ZMod n)) (b : ZMod n) =
      ((min ((a * b) % n) (n - (a * b) % n) : ℕ) : ℝ) / (n : ℝ) := by
  let localFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [charPhaseNorm_def, zmod_addCharPhase]
  have hcast : ((a : ZMod n) * (b : ZMod n)) = (((a * b : ℕ) : ZMod n)) := by
    push_cast
    rfl
  rw [hcast, ZMod.toAddCircle_natCast]
  have hmul : (((a * b : ℕ) : ℝ) / (n : ℝ)) = ((a * b : ℕ) : ℝ) / (n : ℝ) * (1 : ℝ) := by
    ring
  rw [hmul, AddCircle.norm_div_natCast, one_mul]

private lemma zmod_phaseBall_singleton_rat {n : ℕ} [NeZero n] (a p q : ℕ) (hq : 0 < q) :
    phaseBall {AddChar.zmodAddEquiv (a : ZMod n)} ((p : ℝ) / (q : ℝ)) =
      Finset.univ.filter (fun x : ZMod n ↦
        min ((a * x.val) % n) (n - (a * x.val) % n) * q ≤ p * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  ext x
  rw [mem_phaseBall, maxPhaseNorm_singleton, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [zmod_charPhaseNorm_natCast]
  rw [div_le_div_iff₀ hn_pos hq_pos]
  exact_mod_cast Iff.rfl

/-- Unconditional evaluation of `unitTorusHomeo` at `0 : AddCircle (1 : ℝ)`. -/
theorem unitTorusHomeo_zero_complex : (unitTorusHomeo (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by
  rw [unitTorusHomeo_zero]
  rfl

/-- Unconditional evaluation of `unitTorusHomeo` at `(1 / 2 : ℝ)` in `AddCircle (1 : ℝ)`. -/
theorem unitTorusHomeo_half_complex :
    (unitTorusHomeo ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = -1 := by
  rw [coe_unitTorusHomeo_real]
  have harg : (2 : ℂ) * ↑Real.pi * (1 / 2 : ℝ) * Complex.I = ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Unconditional evaluation of `unitTorusHomeo` at `(1 / 4 : ℝ)` in `AddCircle (1 : ℝ)`. -/
theorem unitTorusHomeo_quarter_complex :
    (unitTorusHomeo ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = Complex.I := by
  rw [coe_unitTorusHomeo_real]
  have harg : (2 : ℂ) * ↑Real.pi * (1 / 4 : ℝ) * Complex.I = (↑Real.pi / 2) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

/-- Concrete torus phase of the order-2 character on `ZMod 2` at `1 : ZMod 2`. -/
theorem zmod2_addCharPhase_one_one :
    addCharPhase (AddChar.zmodAddEquiv (1 : ZMod 2)) (1 : ZMod 2) =
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 : (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) := Nat.cast_one.symm
  rw [zmod_addCharPhase, mul_one, h1, ZMod.toAddCircle_natCast]
  norm_num

/-- Concrete torus phase of the generator character on `ZMod 4` at `1 : ZMod 4`. -/
theorem zmod4_addCharPhase_one_one :
    addCharPhase (AddChar.zmodAddEquiv (1 : ZMod 4)) (1 : ZMod 4) =
      ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 : (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) := Nat.cast_one.symm
  rw [zmod_addCharPhase, mul_one, h1, ZMod.toAddCircle_natCast]
  norm_num

/-- Concrete torus phase of the generator character on `ZMod 5` at `2 : ZMod 5`. -/
theorem zmod5_addCharPhase_one_two :
    addCharPhase (AddChar.zmodAddEquiv (1 : ZMod 5)) (2 : ZMod 5) =
      ((2 / 5 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [zmod_addCharPhase, one_mul]
  have h2 : (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) := by norm_num
  rw [h2, ZMod.toAddCircle_natCast]
  norm_num

/-- Concrete phase norm of the non-trivial character on `ZMod 2` at `1 : ZMod 2`, attaining the
global maximum `1 / 2`. -/
theorem zmod2_charPhaseNorm_one_one :
    charPhaseNorm (AddChar.zmodAddEquiv (1 : ZMod 2)) (1 : ZMod 2) = 1 / 2 := by
  have h := zmod_charPhaseNorm_natCast (n := 2) 1 1
  norm_num at h ⊢
  exact h

/-- Sharpness of Jordan's lower constant `4`: at `1 : ZMod 2` for the order-2 character,
both `4 * charPhaseNorm ψ 1` and `‖ψ 1 - 1‖` equal `2`. -/
theorem zmod2_jordan_lower_sharp :
    4 * charPhaseNorm (AddChar.zmodAddEquiv (1 : ZMod 2)) (1 : ZMod 2) =
      ‖(AddChar.zmodAddEquiv (1 : ZMod 2)) (1 : ZMod 2) - 1‖ := by
  rw [norm_apply_sub_one_eq_two_mul_sin, zmod2_charPhaseNorm_one_one]
  have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- Concrete phase norm on `ZMod 4` at `(1, 1)`, equal to `1 / 4`. -/
theorem zmod4_charPhaseNorm_one_one :
    charPhaseNorm (AddChar.zmodAddEquiv (1 : ZMod 4)) (1 : ZMod 4) = 1 / 4 := by
  have h := zmod_charPhaseNorm_natCast (n := 4) 1 1
  norm_num at h ⊢
  exact h

/-- Concrete phase norm on `ZMod 4` at `(1, 3)`, illustrating wrap-around symmetry `min 3 1 = 1`. -/
theorem zmod4_charPhaseNorm_one_three :
    charPhaseNorm (AddChar.zmodAddEquiv (1 : ZMod 4)) (3 : ZMod 4) = 1 / 4 := by
  have h := zmod_charPhaseNorm_natCast (n := 4) 1 3
  norm_num at h ⊢
  exact h

/-- Concrete phase norm on `ZMod 5` at `(1, 2)`, equal to `2 / 5`. -/
theorem zmod5_charPhaseNorm_one_two :
    charPhaseNorm (AddChar.zmodAddEquiv (1 : ZMod 5)) (2 : ZMod 5) = 2 / 5 := by
  have h := zmod_charPhaseNorm_natCast (n := 5) 1 2
  norm_num at h ⊢
  exact h

/-- Concrete evaluation of `maxPhaseNorm` on `ZMod 2` for `{ψ₁}` at `1`. -/
theorem zmod2_maxPhaseNorm_singleton_one :
    maxPhaseNorm {AddChar.zmodAddEquiv (1 : ZMod 2)} (1 : ZMod 2) = 1 / 2 := by
  rw [maxPhaseNorm_singleton]
  exact zmod2_charPhaseNorm_one_one

/-- Concrete evaluation of `maxPhaseNorm` on `ZMod 4` for `{ψ₁}` at `1`. -/
theorem zmod4_maxPhaseNorm_singleton_one :
    maxPhaseNorm {AddChar.zmodAddEquiv (1 : ZMod 4)} (1 : ZMod 4) = 1 / 4 := by
  rw [maxPhaseNorm_singleton]
  exact zmod4_charPhaseNorm_one_one

/-- Concrete two-character evaluation of `maxPhaseNorm` on `ZMod 5` over `{ψ₁, ψ₂}` at `1 : ZMod 5`,
attaining `max (1 / 5) (2 / 5) = 2 / 5`. -/
theorem zmod5_maxPhaseNorm_pair_one :
    maxPhaseNorm
      ({AddChar.zmodAddEquiv (1 : ZMod 5), AddChar.zmodAddEquiv (2 : ZMod 5)} :
        Finset (AddChar (ZMod 5) ℂ))
      (1 : ZMod 5) = 2 / 5 := by
  have h1 : charPhaseNorm (AddChar.zmodAddEquiv (1 : ZMod 5)) (1 : ZMod 5) = 1 / 5 := by
    have h := zmod_charPhaseNorm_natCast (n := 5) 1 1
    norm_num at h ⊢
    exact h
  have h2 : charPhaseNorm (AddChar.zmodAddEquiv (2 : ZMod 5)) (1 : ZMod 5) = 2 / 5 := by
    have h := zmod_charPhaseNorm_natCast (n := 5) 2 1
    norm_num at h ⊢
    exact h
  apply le_antisymm
  · have hpos : (0 : ℝ) ≤ 2 / 5 := by norm_num
    rw [maxPhaseNorm_le_iff hpos]
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hmem
    · rw [h1]
      norm_num
    · rw [Finset.mem_singleton.mp hmem, h2]
  · have hmem2 :
        AddChar.zmodAddEquiv (2 : ZMod 5) ∈
          ({AddChar.zmodAddEquiv (1 : ZMod 5), AddChar.zmodAddEquiv (2 : ZMod 5)} :
            Finset (AddChar (ZMod 5) ℂ)) := by simp
    rw [← h2]
    exact charPhaseNorm_le_maxPhaseNorm hmem2 (1 : ZMod 5)

/-- Concrete Bohr ball cardinality on `ZMod 2` at radius `1 / 4`: only `0` lies in the ball. -/
theorem zmod2_card_phaseBall_quarter :
    (phaseBall {AddChar.zmodAddEquiv (1 : ZMod 2)} (1 / 4 : ℝ)).card = 1 := by
  have h1 : (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) := Nat.cast_one.symm
  have hq : (1 / 4 : ℝ) = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  rw [h1, hq, zmod_phaseBall_singleton_rat 1 1 4 (by norm_num)]
  decide

/-- Concrete Bohr ball cardinality on `ZMod 2` at radius `1 / 2`: the ball covers all `2`
elements. -/
theorem zmod2_card_phaseBall_half :
    (phaseBall {AddChar.zmodAddEquiv (1 : ZMod 2)} (1 / 2 : ℝ)).card = 2 := by
  rw [phaseBall_eq_univ_of_half_le le_rfl, Finset.card_univ, ZMod.card]

/-- Concrete Bohr ball cardinality on `ZMod 4` at radius `1 / 4`: the ball equals `{0, 1, 3}` of
cardinality `3`. -/
theorem zmod4_card_phaseBall_quarter :
    (phaseBall {AddChar.zmodAddEquiv (1 : ZMod 4)} (1 / 4 : ℝ)).card = 3 := by
  have h1 : (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) := Nat.cast_one.symm
  have hq : (1 / 4 : ℝ) = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  rw [h1, hq, zmod_phaseBall_singleton_rat 1 1 4 (by norm_num)]
  decide

/-- Concrete Bohr ball cardinality on `ZMod 5` at radius `1 / 4`: the ball equals `{0, 1, 4}` of
cardinality `3`. -/
theorem zmod5_card_phaseBall_quarter :
    (phaseBall {AddChar.zmodAddEquiv (1 : ZMod 5)} (1 / 4 : ℝ)).card = 3 := by
  have h1 : (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) := Nat.cast_one.symm
  have hq : (1 / 4 : ℝ) = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
  rw [h1, hq, zmod_phaseBall_singleton_rat 1 1 4 (by norm_num)]
  decide

end ConcreteWitnesses

end RegularBohrSet.ArchimedeanPhaseNorm
