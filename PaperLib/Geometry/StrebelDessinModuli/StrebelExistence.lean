module

public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli

import PaperLib.Geometry.StrebelDessinModuli.StrebelSphereProof

/-!
# Strebel Existence and Uniqueness on the Riemann Sphere

This module proves the Strebel existence and uniqueness theorem on the Riemann sphere `OnePoint ℂ`,
derives its standard consequences for three-pole and four-pole Legendre differentials and the
Strebel accessory parameter `strebelAccessory w`, and proves base-case witnesses and
hypothesis-sharpness counterexamples:

## Main declarations

* `TauCeti.RiemannSurface.strebel_sphere_existence_uniqueness`: Strebel existence and uniqueness
  theorem on the Riemann sphere (Strebel 1984, *Quadratic Differentials*, Theorem 23.5).
* `strebelAccessory`, `isStrebelOn_threePoleQuadDiff`, `existsUnique_fourPoleStrebel`,
  `isStrebelOn_strebelAccessory`, `eq_strebelAccessory`, `strebelAccessory_one_sub`,
  `strebelAccessory_inv`, `strebelAccessory_neg_one`, `strebelAccessory_two`,
  `strebelAccessory_half`, `strebelAccessory_equianharmonic_add`,
  `strebelAccessory_equianharmonic_sub`: standard three-pole and four-pole consequences.
* `exists_strebelOn_two_pole_pureZFC`, `exists_strebelOn_four_pole_harmonic_pureZFC`,
  `sharpness_two_pole_unequal_circumference_pureZFC`,
  `sharpness_singleton_pole_pureZFC`, `sharpness_nonpos_circumference_pureZFC`:
  unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
  counterexamples.
-/

@[expose] public section

open Filter OnePoint Set

namespace TauCeti.RiemannSurface

open PaperLib.Geometry.StrebelDessinModuli

/-! ### 1. Strebel Existence and Uniqueness Theorem -/

section Pillar

/-- **Strebel existence and uniqueness theorem on the Riemann sphere**
(Strebel 1984, *Quadratic Differentials*, Theorem 23.5): for every finite pole set
`P : Finset (OnePoint ℂ)` with `3 ≤ P.card` and strictly positive prescribed ring-domain
circumferences `L : OnePoint ℂ → ℝ` on `P`, there exists a unique meromorphic quadratic
differential `q : QuadraticDifferential (OnePoint ℂ)` satisfying `q.IsStrebelOn P L`. -/
theorem strebel_sphere_existence_uniqueness
    (P : Finset (OnePoint ℂ)) (hcard : 3 ≤ P.card)
    (L : OnePoint ℂ → ℝ) (hL : ∀ p ∈ P, 0 < L p) :
    ∃! q : QuadraticDifferential (OnePoint ℂ), q.IsStrebelOn P L :=
  strebel_sphere_existence_uniqueness_proof P hcard L hL

end Pillar

/-! ### 2. standard Lean axioms Accessory Parameter Definition and Base / Sharpness Witnesses
-/

section StandardAxioms

/-- The four-pole Strebel accessory parameter `μ(w)` selecting the unique `μ : ℂ` (for
`w ∈ ℂ \ {0, 1}`) making `fourPoleQuadDiff w μ` a unit-residue Strebel differential on
`fourPoleSet w`, totalized to `0` at `w ∈ {0, 1}`. -/
noncomputable def strebelAccessory (w : ℂ) : ℂ := by
  classical
  exact if h : w ≠ 0 ∧ w ≠ 1 ∧
      ∃ μ : ℂ, (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1)
    then h.2.2.choose
    else 0

/-- Totalized boundary value of `strebelAccessory` at `0`. -/
@[simp, grind =]
theorem strebelAccessory_zero : strebelAccessory 0 = 0 := by
  classical simp [strebelAccessory]

/-- Totalized boundary value of `strebelAccessory` at `1`. -/
@[simp, grind =]
theorem strebelAccessory_one : strebelAccessory 1 = 0 := by
  classical simp [strebelAccessory]

/-- Base-case (under standard Lean axioms) witness 1: explicit two-pole unit-residue Strebel
differential on
`{0, ∞}`. -/
theorem exists_strebelOn_two_pole_pureZFC :
    ∃ q : QuadraticDifferential (OnePoint ℂ),
      q.IsStrebelOn (by classical exact {((0 : ℂ) : OnePoint ℂ), ∞}) (fun _ ↦ 1) :=
  ⟨sphereUnitStrebelOneForm.sq, by classical exact isStrebelOn_sphereUnitStrebelOneForm_sq⟩

/-- Base-case (under standard Lean axioms) witness 2: explicit four-pole unit-residue harmonic
Strebel differential
`fourPoleQuadDiff (-1) 0` on `{0, 1, -1, ∞}`. -/
theorem exists_strebelOn_four_pole_harmonic_pureZFC :
    ∃ q : QuadraticDifferential (OnePoint ℂ),
      q.IsStrebelOn (fourPoleSet (-1)) (fun _ ↦ 1) :=
  ⟨fourPoleQuadDiff (-1) 0, isStrebelOn_fourPoleQuadDiff_neg_one_zero⟩

/-- Sharpness (under standard Lean axioms) counterexample 1 (`3 ≤ P.card` cannot drop to `2`): no
Strebel differential
exists on `{0, ∞}` when prescribed circumferences at `0` and `∞` differ (`1 ≠ 2`). -/
theorem sharpness_two_pole_unequal_circumference_pureZFC [DecidableEq (OnePoint ℂ)] :
    ¬ ∃ q : QuadraticDifferential (OnePoint ℂ),
      q.IsStrebelOn ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ))
        (fun x ↦ if x = ((0 : ℂ) : OnePoint ℂ) then 1 else 2) :=
  not_exists_isStrebelOn_sphere_pair_ne
    (p₁ := ((0 : ℂ) : OnePoint ℂ)) (p₂ := OnePoint.infty)
    (L := fun x ↦ if x = ((0 : ℂ) : OnePoint ℂ) then 1 else 2)
    (OnePoint.coe_ne_infty 0) (by simp)

/-- Sharpness (under standard Lean axioms) counterexample 2 (`3 ≤ P.card` cannot drop to `1`): no
Strebel differential
exists on any singleton pole set `{p}`. -/
theorem sharpness_singleton_pole_pureZFC (p : OnePoint ℂ) (L : OnePoint ℂ → ℝ) :
    ¬ ∃ q : QuadraticDifferential (OnePoint ℂ), q.IsStrebelOn {p} L :=
  not_exists_isStrebelOn_sphere_singleton p L

/-- Sharpness (under standard Lean axioms) counterexample 3 (strict positivity `0 < L p` is
necessary): if `L p ≤ 0`
for some `p ∈ P`, no `q` satisfies `q.IsStrebelOn P L`. -/
theorem sharpness_nonpos_circumference_pureZFC {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    {p : OnePoint ℂ} (hp : p ∈ P) (hL : L p ≤ 0) :
    ¬ ∃ q : QuadraticDifferential (OnePoint ℂ), q.IsStrebelOn P L := by
  rintro ⟨q, hq⟩
  exact not_isStrebelOn_of_nonpos ⟨p, hp, hL⟩ hq

end StandardAxioms

/-! ### 3. Standard Three-Pole and Four-Pole Consequences -/

section Corollaries

/-- Every three-pole quadratic differential `threePoleQuadDiff L₀ L₁ L₂` with strictly positive
circumferences `L₀, L₁, L₂ > 0` is Strebel on `{0, 1, ∞}`. -/
theorem isStrebelOn_threePoleQuadDiff [DecidableEq (OnePoint ℂ)]
    {L₀ L₁ L₂ : ℝ} (h0 : 0 < L₀) (h1 : 0 < L₁) (hinf : 0 < L₂) :
    (threePoleQuadDiff L₀ L₁ L₂).IsStrebelOn
      ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ))
      (fun x ↦ if x = ((0 : ℂ) : OnePoint ℂ) then L₀
        else if x = ((1 : ℂ) : OnePoint ℂ) then L₁ else L₂) := by
  let P : Finset (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}
  let L : OnePoint ℂ → ℝ := fun x ↦
    if x = ((0 : ℂ) : OnePoint ℂ) then L₀ else if x = ((1 : ℂ) : OnePoint ℂ) then L₁ else L₂
  have h01 : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := fun h ↦
    zero_ne_one (OnePoint.coe_injective h)
  have hcard : P.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, OnePoint.coe_ne_infty]),
      Finset.card_pair (OnePoint.coe_ne_infty 1)]
  have hL : ∀ p ∈ P, 0 < L p := by
    intro p hp; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [L] using h0
    · simpa [L, h01.symm] using h1
    · simpa [L] using hinf
  obtain ⟨q, hq, -⟩ := strebel_sphere_existence_uniqueness P (by omega) L hL
  have h3 := isStrebelRingPole_threePoleQuadDiff h0 h1 hinf
  have hq_eq : q = threePoleQuadDiff L₀ L₁ L₂ := by
    apply eq_of_isStrebelRingPole_three_sphere hq.meromorphicAt
      (meromorphicAt_threePoleQuadDiff L₀ L₁ L₂)
      (fun x hx ↦ hq.holomorphicAt_of_notMem (by simpa [P] using hx))
      (fun x hx ↦ holomorphicAt_threePoleQuadDiff_of_notMem L₀ L₁ L₂ hx)
      ⟨by simpa [L] using hq.isStrebelRingPole (p := ((0 : ℂ) : OnePoint ℂ)) (by simp [P]), h3.1⟩
      ⟨by simpa [L, h01.symm] using
        hq.isStrebelRingPole (p := ((1 : ℂ) : OnePoint ℂ)) (by simp [P]), h3.2.1⟩
      ⟨by simpa [L] using hq.isStrebelRingPole (p := (∞ : OnePoint ℂ)) (by simp [P]), h3.2.2⟩
    intro x hx
    rw [hq.apply_eq_zero (by simpa [P] using hx), threePoleQuadDiff_apply_eq_zero L₀ L₁ L₂ hx]
  rwa [← hq_eq]

/-- **Four-pole Legendre existence and uniqueness**: for every `w ∈ ℂ \ {0, 1}`, there exists a
unique accessory parameter `μ : ℂ` for which `fourPoleQuadDiff w μ` is a unit-residue Strebel
differential on `fourPoleSet w`. -/
theorem existsUnique_fourPoleStrebel {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∃! μ : ℂ, (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) := by
  have hcard : 3 ≤ (fourPoleSet w).card := by rw [card_fourPoleSet hw0 hw1]; norm_num
  obtain ⟨q, hq, huniq⟩ :=
    strebel_sphere_existence_uniqueness (fourPoleSet w) hcard (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  obtain ⟨μ, hq_eq, -⟩ := existsUnique_fourPoleQuadDiff hw0 hw1 hq.meromorphicAt
    (fun x hx ↦ hq.holomorphicAt_of_notMem hx) (fun p hp ↦ hq.isStrebelRingPole hp)
    (fun p hp ↦ hq.apply_eq_zero hp)
  refine ⟨μ, by dsimp only; rwa [← hq_eq], fun μ' hμ' ↦ ?_⟩
  have heq : fourPoleQuadDiff w μ' = fourPoleQuadDiff w μ := (huniq _ hμ').trans hq_eq
  exact ((fourPoleQuadDiff_eq_iff hw0 hw1 hw0 hw1).mp heq).2

/-- For every `w ∈ ℂ \ {0, 1}`, `fourPoleQuadDiff w (strebelAccessory w)` is a unit-residue
Strebel differential on `fourPoleSet w`. -/
theorem isStrebelOn_strebelAccessory {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    (fourPoleQuadDiff w (strebelAccessory w)).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) := by
  classical
  have hex : ∃ μ : ℂ, (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) :=
    (existsUnique_fourPoleStrebel hw0 hw1).exists
  have hcond : w ≠ 0 ∧ w ≠ 1 ∧
      ∃ μ : ℂ, (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) :=
    ⟨hw0, hw1, hex⟩
  dsimp only [strebelAccessory]
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact hcond.2.2.choose_spec

/-- Uniqueness characterization of `strebelAccessory w`. -/
theorem eq_strebelAccessory {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (h : (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1)) :
    μ = strebelAccessory w :=
  (existsUnique_fourPoleStrebel hw0 hw1).unique h (isStrebelOn_strebelAccessory hw0 hw1)

/-- Reflection functional equation `μ(1 - w) = 2 - μ(w)` for `w ∈ ℂ \ {0, 1}`. -/
theorem strebelAccessory_one_sub {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    strebelAccessory (1 - w) = 2 - strebelAccessory w := by
  classical
  have h1w0 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h1w1 : 1 - w ≠ 1 := fun h ↦ hw0 (by linear_combination -h)
  let g := mkGL2 (-1) 1 0 1 (by norm_num)
  have hact_inf : g • (∞ : OnePoint ℂ) = ∞ := by
    rw [OnePoint.smul_infty_eq_ite]; simp [g]
  have hact_coe : ∀ z : ℂ, g • (z : OnePoint ℂ) = ((1 - z : ℂ) : OnePoint ℂ) := fun z ↦ by
    rw [OnePoint.smul_some_eq_ite]; simp [g]; ring
  have hg_invol : ∀ x : OnePoint ℂ, g • (g • x) = x := fun x ↦ by
    induction x using OnePoint.rec with
    | infty => simp [hact_inf]
    | coe z => simp [hact_coe]
  have hst := (isStrebelOn_strebelAccessory hw0 hw1).pullback_diffeomorph (mobiusDiffeomorph g)
  rw [pullback_one_sub_fourPoleQuadDiff w (strebelAccessory w)] at hst
  have hPeq : (fourPoleSet w).map (mobiusDiffeomorph g).symm.toEquiv.toEmbedding =
      fourPoleSet (1 - w) := by
    ext x
    simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
      mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, mem_fourPoleSet]
    have hginv : ∀ y : OnePoint ℂ, g⁻¹ • y = g • y := fun y ↦ by
      rw [inv_smul_eq_iff, hg_invol]
    simp_rw [hginv]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [hact_inf, hact_coe]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [hact_coe]⟩
      · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [hact_coe]⟩
      · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by simp [hact_coe]⟩
      · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), hact_inf⟩
  rw [hPeq] at hst
  exact (eq_strebelAccessory h1w0 h1w1 hst).symm

/-- Inversion functional equation `μ(w⁻¹) = μ(w) / w` for `w ∈ ℂ \ {0, 1}`. -/
theorem strebelAccessory_inv {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    strebelAccessory w⁻¹ = strebelAccessory w / w := by
  classical
  have hwi0 : w⁻¹ ≠ 0 := inv_ne_zero hw0
  have hwi1 : w⁻¹ ≠ 1 := fun h ↦ hw1 (by rw [← inv_inv w, h, inv_one])
  let g := mkGL2 0 1 1 0 (by norm_num)
  have hact_inf : g • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]; simp [g]
  have hact_coe : ∀ z : ℂ, g • (z : OnePoint ℂ) =
      if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ) := fun z ↦ by
    rw [OnePoint.smul_some_eq_ite]; simp [g]
  have hg_invol : ∀ x : OnePoint ℂ, g • (g • x) = x := fun x ↦ by
    induction x using OnePoint.rec with
    | infty => simp [hact_inf, hact_coe]
    | coe z =>
      by_cases hz : z = 0
      · subst hz; simp [hact_coe, hact_inf]
      · simp [hact_coe, hz]
  have hst := (isStrebelOn_strebelAccessory hw0 hw1).pullback_diffeomorph (mobiusDiffeomorph g)
  rw [pullback_inv_fourPoleQuadDiff hw0 (strebelAccessory w)] at hst
  have hPeq : (fourPoleSet w).map (mobiusDiffeomorph g).symm.toEquiv.toEmbedding =
      fourPoleSet w⁻¹ := by
    ext x
    simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
      mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, mem_fourPoleSet]
    have hginv : ∀ y : OnePoint ℂ, g⁻¹ • y = g • y := fun y ↦ by
      rw [inv_smul_eq_iff, hg_invol]
    simp_rw [hginv]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [hact_inf, hact_coe, hw0]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), hact_inf⟩
      · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [hact_coe]⟩
      · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by simp [hact_coe, hw0]⟩
      · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [hact_coe]⟩
  rw [hPeq] at hst
  exact (eq_strebelAccessory hwi0 hwi1 hst).symm

/-- Harmonic special value `μ(-1) = 0`. -/
theorem strebelAccessory_neg_one : strebelAccessory (-1) = 0 :=
  (eq_strebelAccessory (by norm_num) (by norm_num) isStrebelOn_fourPoleQuadDiff_neg_one_zero).symm

/-- Harmonic special value `μ(2) = 2`. -/
theorem strebelAccessory_two : strebelAccessory 2 = 2 := by
  have h := strebelAccessory_one_sub (w := (-1 : ℂ)) (by norm_num) (by norm_num)
  rw [show (1 : ℂ) - (-1) = 2 by ring, strebelAccessory_neg_one, sub_zero] at h
  exact h

/-- Harmonic special value `μ(1/2) = 1`. -/
theorem strebelAccessory_half : strebelAccessory (1 / 2) = 1 := by
  have h := strebelAccessory_inv (w := (2 : ℂ)) (by norm_num) (by norm_num)
  rw [show (2 : ℂ)⁻¹ = 1 / 2 by norm_num, strebelAccessory_two] at h
  norm_num at h; exact h

private theorem strebelAccessory_of_quad_eq_zero {w : ℂ} (hquad : w ^ 2 - w + 1 = 0) :
    strebelAccessory w * (w + 1) = 2 * w := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hquad; norm_num at hquad
  have hw1 : w ≠ 1 := fun h ↦ by rw [h] at hquad; norm_num at hquad
  have hinv : w⁻¹ = 1 - w := by
    apply mul_left_cancel₀ hw0
    rw [mul_inv_cancel₀ hw0]; linear_combination hquad
  have h1 := strebelAccessory_one_sub hw0 hw1
  have h2 := strebelAccessory_inv hw0 hw1
  rw [hinv] at h2
  have heq : strebelAccessory w / w = 2 - strebelAccessory w := h2.symm.trans h1
  field_simp [hw0] at heq; linear_combination heq

/-- Equianharmonic special value `μ((1 + i√3)/2) = 1 + i√3/3`. -/
theorem strebelAccessory_equianharmonic_add :
    strebelAccessory ((1 + Complex.I * Real.sqrt 3) / 2) =
      1 + Complex.I * Real.sqrt 3 / 3 := by
  set w : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, hsq3]; ring
  have hquad : w ^ 2 - w + 1 = 0 := by dsimp only [w]; linear_combination (1 / 4) * hI3
  have hw_add1 : w + 1 ≠ 0 := fun h ↦ by
    have : w = -1 := by linear_combination h
    rw [this] at hquad; norm_num at hquad
  apply mul_right_cancel₀ hw_add1
  rw [strebelAccessory_of_quad_eq_zero hquad]; dsimp only [w]
  linear_combination -(1 / 6) * hI3

/-- Equianharmonic special value `μ((1 - i√3)/2) = 1 - i√3/3`. -/
theorem strebelAccessory_equianharmonic_sub :
    strebelAccessory ((1 - Complex.I * Real.sqrt 3) / 2) =
      1 - Complex.I * Real.sqrt 3 / 3 := by
  set w : ℂ := (1 - Complex.I * Real.sqrt 3) / 2
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, hsq3]; ring
  have hquad : w ^ 2 - w + 1 = 0 := by dsimp only [w]; linear_combination (1 / 4) * hI3
  have hw_add1 : w + 1 ≠ 0 := fun h ↦ by
    have : w = -1 := by linear_combination h
    rw [this] at hquad; norm_num at hquad
  apply mul_right_cancel₀ hw_add1
  rw [strebelAccessory_of_quad_eq_zero hquad]; dsimp only [w]
  linear_combination -(1 / 6) * hI3

end Corollaries

end TauCeti.RiemannSurface
