module

public import PaperLib.AlgebraicGeometry.HodgeStructure.NeronSeveri.Basic

/-!
# The Rational and Real Hodge Index Theorem for Ample Hodge Pairings

This module develops primitive signed definiteness under the Hodge–Riemann sign `(-1)^p` and the
rational and real Hodge index inequalities (with exact collinearity equality criteria) for ample
Hodge pairings (`PaperLib.AlgebraicGeometry.HodgeStructure.IsAmpleHodgePairing`) in arbitrary even
weight `n = 2 * p`, without finite-dimensionality assumptions, together with nondegeneracy and
orthogonality disjointness of `Q` on `Hg^p(H)`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

All declarations below live in `PaperLib.AlgebraicGeometry.HodgeStructure.IsAmpleHodgePairing`:

* `IsAmpleHodgePairing.primitiveSubstructure`,
  `IsAmpleHodgePairing.primitiveSubstructure_WQ`,
  `IsAmpleHodgePairing.primitiveSubstructure_WC`,
  `IsAmpleHodgePairing.isRatPolarization_primitiveSubstructure`:
  the primitive orthogonal substructure `ℓ^⊥` and its induced rational polarization `(-1)^p • Q`.
* `IsAmpleHodgePairing.negOnePow_mul_re_self_pos_of_mem_realHodgeClasses_of_orthogonal`,
  `IsAmpleHodgePairing.re_self_neg_of_mem_realHodgeClasses_of_orthogonal`,
  `IsAmpleHodgePairing.re_self_pos_of_mem_realHodgeClasses_of_orthogonal`,
  `IsAmpleHodgePairing.negOnePow_mul_self_pos_of_mem_rationalHodgeClasses_of_orthogonal`,
  `IsAmpleHodgePairing.self_neg_of_mem_rationalHodgeClasses_of_orthogonal`,
  `IsAmpleHodgePairing.self_pos_of_mem_rationalHodgeClasses_of_orthogonal`:
  primitive signed definiteness on real and rational `(p, p)`-Hodge classes (general `(-1)^p` form,
  negative definiteness for odd `p`, and positive definiteness for even `p`).
* `IsAmpleHodgePairing.negOnePow_mul_hodge_index_nonneg`,
  `IsAmpleHodgePairing.hodge_index_le`,
  `IsAmpleHodgePairing.hodge_index_ge_of_even`,
  `IsAmpleHodgePairing.hodge_index_eq_iff`,
  `IsAmpleHodgePairing.negOnePow_mul_real_hodge_index_nonneg`,
  `IsAmpleHodgePairing.real_hodge_index_le`,
  `IsAmpleHodgePairing.real_hodge_index_ge_of_even`,
  `IsAmpleHodgePairing.real_hodge_index_eq_iff`:
  rational and real Hodge index inequalities (general signed, odd `p`, and even `p`) with equality
  if and only if collinearity with `ℓ`.
* `IsAmpleHodgePairing.nondegenerate_restrict_rationalHodgeClasses`,
  `IsAmpleHodgePairing.disjoint_rationalHodgeClasses_orthogonal`,
  `IsAmpleHodgePairing.disjoint_complex_rationalHodgeClasses_orthogonal`:
  nondegeneracy of `Q` restricted to `Hg^p(H)` and rational/complex orthogonality disjointness.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, John Wiley & Sons, New York
  (1994), `doi:10.1002/9781118032527`.
* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge University Press (2016),
  `doi:10.1017/cbo9781316594193`.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press (2002),
  `doi:10.1017/cbo9780511615344`.
-/

public section

open scoped ComplexOrder

namespace PaperLib.AlgebraicGeometry.HodgeStructure

open TauCeti TauCeti.Hodge

universe u v w

section HodgeIndex

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

private theorem rationalToComplexMap_injective (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) : Function.Injective (rationalToComplexMap hℚ ιℂ) := by
  intro x y hxy
  rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
    ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ] at hxy
  exact Module.Flat.tensorProduct_mk_injective ℚ Vℚ ℂ
    ((rationalToComplexLinearEquiv hℚ hℂ).injective hxy)

private theorem ratBilinFormToComplex_isSymm (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {Q : LinearMap.BilinForm ℚ Vℚ} (hQsymm : Q.IsSymm) :
    (ratBilinFormToComplex hℚ hℂ Q).IsSymm where
  eq x y := by
    have := ratBilinFormToComplex_symm_weight hℚ hℂ Q (r := 1)
      (fun u v ↦ by rw [one_mul, hQsymm.eq v u]) y x
    simpa using this

namespace IsAmpleHodgePairing

section ArbitraryDim

variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n p : ℤ} {hs : HodgeStructure hℂ n} {hn : n = 2 * p}
variable {Q : LinearMap.BilinForm ℚ Vℚ} {ℓ : Vℚ}

/-- Shorthand for the primitive orthogonal rational Hodge substructure `ℓ^⊥` of an ample Hodge
pairing. -/
noncomputable def primitiveSubstructure (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    RationalHodgeSubstructure hℚ hs :=
  primitiveOrthogonalSubstructure hℚ hℂ hs hn Q hA.orthogonal_F
    hA.mem_rationalHodgeClasses hA.self_pos.ne'

/-- The rational subspace of `hA.primitiveSubstructure` is `Q.orthogonal (ℚ ∙ ℓ)`. -/
@[simp]
theorem primitiveSubstructure_WQ (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.primitiveSubstructure.WQ = Q.orthogonal (ℚ ∙ ℓ) :=
  primitiveOrthogonalSubstructure_WQ hℚ hℂ hs hn Q hA.orthogonal_F
    hA.mem_rationalHodgeClasses hA.self_pos.ne'

/-- The complexification of `hA.primitiveSubstructure` is the complex orthogonal complement of
`(ℚ ∙ ℓ)ℂ` under `ratBilinFormToComplex hℚ hℂ Q`. -/
@[simp]
theorem primitiveSubstructure_WC (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.primitiveSubstructure.WC =
      (ratBilinFormToComplex hℚ hℂ Q).orthogonal
        (rationalToComplexSubmodule hℚ hℂ (ℚ ∙ ℓ)) :=
  primitiveOrthogonalSubstructure_WC hℚ hℂ hs hn Q hA.orthogonal_F
    hA.mem_rationalHodgeClasses hA.self_pos.ne'

/-- On `hA.primitiveSubstructure`, the Hodge–Riemann signed form `(-1)^p • Q` is a rational
polarization. -/
theorem isRatPolarization_primitiveSubstructure (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational hℚ hA.primitiveSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.primitiveSubstructure.WQ)
      hA.primitiveSubstructure.hodgeStructure
      (((p.negOnePow : ℚ) • Q).restrict hA.primitiveSubstructure.WQ) :=
  hA.isRatPolarization_primitive

/-- **Primitive signed definiteness on real `(p, p)`-Hodge classes.** For every nonzero
`x ∈ hs.realHodgeClasses p` orthogonal to `ℓℂ = rationalToComplexMap hℚ ιℂ ℓ`,
`0 < (-1)^p * (ratBilinFormToComplex hℚ hℂ Q x x).re`. -/
theorem negOnePow_mul_re_self_pos_of_mem_realHodgeClasses_of_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) {x : Vℂ}
    (hx : x ∈ hs.realHodgeClasses p)
    (horth : ratBilinFormToComplex hℚ hℂ Q (rationalToComplexMap hℚ ιℂ ℓ) x = 0)
    (hx0 : x ≠ 0) :
    0 < (p.negOnePow : ℝ) * (ratBilinFormToComplex hℚ hℂ Q x x).re := by
  obtain ⟨hx_conj, hx_piece⟩ := (hs.mem_realHodgeClasses_iff p x).mp hx
  rw [latticeConjugation_toEquiv_apply] at hx_conj
  have hx_WC : x ∈ rationalToComplexSubmodule hℚ hℂ hA.primitiveSubstructure.WQ := by
    rw [← hA.primitiveSubstructure.WC_def, hA.primitiveSubstructure_WC,
      rationalToComplexSubmodule_span_singleton]
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearMap.map_smul₂, smul_eq_mul, horth, mul_zero]
  let x_sub : rationalToComplexSubmodule hℚ hℂ hA.primitiveSubstructure.WQ := ⟨x, hx_WC⟩
  have hx_sub_piece : x_sub ∈ hA.primitiveSubstructure.hodgeStructure.piece p := by
    rw [hA.primitiveSubstructure.hodgeStructure_piece]
    exact hx_piece
  have hx_sub_ne : x_sub ≠ 0 := Subtype.coe_ne_coe.mp hx0
  have hpol := hA.isRatPolarization_primitiveSubstructure
  have hpos := hpol.positive p x_sub hx_sub_piece hx_sub_ne
  have hexp : 2 * p - n = 0 := by omega
  have hval : ratBilinFormToComplex
      (isBaseChange_integralSubmoduleToRational hℚ hA.primitiveSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.primitiveSubstructure.WQ)
      (((p.negOnePow : ℚ) • Q).restrict hA.primitiveSubstructure.WQ) x_sub
      (latticeConj (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.primitiveSubstructure.WQ)
        x_sub) = ((p.negOnePow : ℝ) : ℂ) * ratBilinFormToComplex hℚ hℂ Q x x := by
    rw [ratBilinFormToComplex_restrict, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, coe_latticeConj_integralSubmoduleToComplex,
      hx_conj, ratBilinFormToComplex_smul]
    change ((p.negOnePow : ℚ) : ℂ) * ratBilinFormToComplex hℚ hℂ Q x x = _
    rw [Rat.cast_intCast, Complex.ofReal_intCast]
  rw [hexp, zpow_zero, one_mul, hval, Complex.pos_iff, Complex.re_ofReal_mul] at hpos
  exact hpos.left

/-- **Primitive negative definiteness on real `(p, p)`-Hodge classes for odd `p`.** For odd `p` and
every nonzero `x ∈ hs.realHodgeClasses p` orthogonal to `ℓℂ = rationalToComplexMap hℚ ιℂ ℓ`,
`(ratBilinFormToComplex hℚ hℂ Q x x).re < 0`. -/
theorem re_self_neg_of_mem_realHodgeClasses_of_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Odd p) {x : Vℂ}
    (hx : x ∈ hs.realHodgeClasses p)
    (horth : ratBilinFormToComplex hℚ hℂ Q (rationalToComplexMap hℚ ιℂ ℓ) x = 0)
    (hx0 : x ≠ 0) :
    (ratBilinFormToComplex hℚ hℂ Q x x).re < 0 := by
  have hpos := hA.negOnePow_mul_re_self_pos_of_mem_realHodgeClasses_of_orthogonal hx horth hx0
  rw [Int.negOnePow_odd p hp] at hpos
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hpos
  linarith

/-- **Primitive positive definiteness on real `(p, p)`-Hodge classes for even `p`.** For even `p`
and every nonzero `x ∈ hs.realHodgeClasses p` orthogonal to `ℓℂ = rationalToComplexMap hℚ ιℂ ℓ`,
`0 < (ratBilinFormToComplex hℚ hℂ Q x x).re`. -/
theorem re_self_pos_of_mem_realHodgeClasses_of_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Even p) {x : Vℂ}
    (hx : x ∈ hs.realHodgeClasses p)
    (horth : ratBilinFormToComplex hℚ hℂ Q (rationalToComplexMap hℚ ιℂ ℓ) x = 0)
    (hx0 : x ≠ 0) :
    0 < (ratBilinFormToComplex hℚ hℂ Q x x).re := by
  have hpos := hA.negOnePow_mul_re_self_pos_of_mem_realHodgeClasses_of_orthogonal hx horth hx0
  rw [Int.negOnePow_even p hp] at hpos
  simpa only [Units.val_one, Int.cast_one, one_mul] using hpos

/-- **Primitive signed definiteness on rational `(p, p)`-Hodge classes.** For every nonzero
`x ∈ rationalHodgeClasses hℚ hℂ hs p` satisfying `Q ℓ x = 0`, `0 < (-1)^p * Q x x`. -/
theorem negOnePow_mul_self_pos_of_mem_rationalHodgeClasses_of_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) {x : Vℚ}
    (hx : x ∈ rationalHodgeClasses hℚ hℂ hs p) (horth : Q ℓ x = 0) (hx0 : x ≠ 0) :
    0 < (p.negOnePow : ℚ) * Q x x := by
  let xℂ : Vℂ := rationalToComplexMap hℚ ιℂ x
  have hxℂ_conj : latticeConj hℂ xℂ = xℂ := by
    dsimp only [xℂ]
    rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ]
    exact latticeConj_rationalToComplexLinearEquiv_one_tmul hℚ hℂ x
  have hxℂ_real : xℂ ∈ hs.realHodgeClasses p := by
    rw [hs.mem_realHodgeClasses_iff, latticeConjugation_toEquiv_apply]
    exact ⟨hxℂ_conj, (mem_rationalHodgeClasses_iff hℚ hℂ hs p x).mp hx⟩
  have hxℂ_orth : ratBilinFormToComplex hℚ hℂ Q (rationalToComplexMap hℚ ιℂ ℓ) xℂ = 0 := by
    dsimp only [xℂ]
    rw [ratBilinFormToComplex_apply_rationalToComplexMap, horth, Rat.cast_zero]
  have hxℂ_ne : xℂ ≠ 0 := fun h0 ↦
    hx0 (rationalToComplexMap_injective hℚ hℂ (h0.trans (map_zero _).symm))
  have hpos :=
    hA.negOnePow_mul_re_self_pos_of_mem_realHodgeClasses_of_orthogonal hxℂ_real hxℂ_orth hxℂ_ne
  dsimp only [xℂ] at hpos
  rw [ratBilinFormToComplex_apply_rationalToComplexMap, Complex.ratCast_re] at hpos
  exact_mod_cast hpos

/-- **Primitive negative definiteness on rational `(p, p)`-Hodge classes for odd `p`.** For odd `p`
and every nonzero `x ∈ rationalHodgeClasses hℚ hℂ hs p` satisfying `Q ℓ x = 0`, `Q x x < 0`. -/
theorem self_neg_of_mem_rationalHodgeClasses_of_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Odd p) {x : Vℚ}
    (hx : x ∈ rationalHodgeClasses hℚ hℂ hs p) (horth : Q ℓ x = 0) (hx0 : x ≠ 0) :
    Q x x < 0 := by
  have hpos :=
    hA.negOnePow_mul_self_pos_of_mem_rationalHodgeClasses_of_orthogonal hx horth hx0
  rw [Int.negOnePow_odd p hp] at hpos
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hpos
  linarith

/-- **Primitive positive definiteness on rational `(p, p)`-Hodge classes for even `p`.** For even
`p` and every nonzero `x ∈ rationalHodgeClasses hℚ hℂ hs p` satisfying `Q ℓ x = 0`, `0 < Q x x`. -/
theorem self_pos_of_mem_rationalHodgeClasses_of_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Even p) {x : Vℚ}
    (hx : x ∈ rationalHodgeClasses hℚ hℂ hs p) (horth : Q ℓ x = 0) (hx0 : x ≠ 0) :
    0 < Q x x := by
  have hpos :=
    hA.negOnePow_mul_self_pos_of_mem_rationalHodgeClasses_of_orthogonal hx horth hx0
  rw [Int.negOnePow_even p hp] at hpos
  simpa only [Units.val_one, Int.cast_one, one_mul] using hpos

/-- **The signed rational Hodge index inequality**: for arbitrary `p : ℤ` and every
`x ∈ rationalHodgeClasses hℚ hℂ hs p`, `0 ≤ (-1)^p * (Q ℓ ℓ * Q x x - (Q ℓ x) ^ 2)`. -/
theorem negOnePow_mul_hodge_index_nonneg (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) {x : Vℚ}
    (hx : x ∈ rationalHodgeClasses hℚ hℂ hs p) :
    0 ≤ (p.negOnePow : ℚ) * (Q ℓ ℓ * Q x x - (Q ℓ x) ^ 2) := by
  let y : Vℚ := Q ℓ ℓ • x - Q ℓ x • ℓ
  have hy_mem : y ∈ rationalHodgeClasses hℚ hℂ hs p :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hx)
      (Submodule.smul_mem _ _ hA.mem_rationalHodgeClasses)
  have hy_orth : Q ℓ y = 0 := by
    simp only [y, map_sub, map_smul, smul_eq_mul]
    ring
  have hy_nonneg : 0 ≤ (p.negOnePow : ℚ) * Q y y := by
    rcases eq_or_ne y 0 with hy0 | hy0
    · rw [hy0, map_zero, mul_zero]
    · exact (hA.negOnePow_mul_self_pos_of_mem_rationalHodgeClasses_of_orthogonal
        hy_mem hy_orth hy0).le
  have hexpand : Q y y = Q ℓ ℓ * (Q ℓ ℓ * Q x x - (Q ℓ x) ^ 2) := by
    simp only [y, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hA.isSymm.eq x ℓ]
    ring
  rw [hexpand, mul_left_comm] at hy_nonneg
  exact nonneg_of_mul_nonneg_right hy_nonneg hA.self_pos

/-- **The rational Hodge index inequality (odd `p`)**: for odd `p` and every
`x ∈ rationalHodgeClasses hℚ hℂ hs p`, `Q ℓ ℓ * Q x x ≤ (Q ℓ x) ^ 2`. -/
theorem hodge_index_le (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Odd p) {x : Vℚ}
    (hx : x ∈ rationalHodgeClasses hℚ hℂ hs p) :
    Q ℓ ℓ * Q x x ≤ (Q ℓ x) ^ 2 := by
  have h := hA.negOnePow_mul_hodge_index_nonneg hx
  rw [Int.negOnePow_odd p hp] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  linarith

/-- **The rational Hodge index inequality (even `p`)**: for even `p` and every
`x ∈ rationalHodgeClasses hℚ hℂ hs p`, `(Q ℓ x) ^ 2 ≤ Q ℓ ℓ * Q x x`. -/
theorem hodge_index_ge_of_even (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Even p) {x : Vℚ}
    (hx : x ∈ rationalHodgeClasses hℚ hℂ hs p) :
    (Q ℓ x) ^ 2 ≤ Q ℓ ℓ * Q x x := by
  have h := hA.negOnePow_mul_hodge_index_nonneg hx
  rw [Int.negOnePow_even p hp] at h
  simp only [Units.val_one, Int.cast_one, one_mul] at h
  linarith

/-- **Equality in the rational Hodge index inequality**: for arbitrary `p : ℤ` and
`x ∈ rationalHodgeClasses hℚ hℂ hs p`, `Q ℓ ℓ * Q x x = (Q ℓ x) ^ 2` holds if and only if
`x ∈ ℚ ∙ ℓ`. -/
theorem hodge_index_eq_iff (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) {x : Vℚ}
    (hx : x ∈ rationalHodgeClasses hℚ hℂ hs p) :
    Q ℓ ℓ * Q x x = (Q ℓ x) ^ 2 ↔ x ∈ (ℚ ∙ ℓ) := by
  let y : Vℚ := Q ℓ ℓ • x - Q ℓ x • ℓ
  have hy_mem : y ∈ rationalHodgeClasses hℚ hℂ hs p :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hx)
      (Submodule.smul_mem _ _ hA.mem_rationalHodgeClasses)
  have hy_orth : Q ℓ y = 0 := by
    simp only [y, map_sub, map_smul, smul_eq_mul]
    ring
  have hexpand : Q y y = Q ℓ ℓ * (Q ℓ ℓ * Q x x - (Q ℓ x) ^ 2) := by
    simp only [y, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hA.isSymm.eq x ℓ]
    ring
  refine ⟨fun heq ↦ ?_, fun hspan ↦ ?_⟩
  · have hyy0 : Q y y = 0 := by rw [hexpand, heq, sub_self, mul_zero]
    have hy0 : y = 0 := by
      by_contra hne
      have hpos :=
        hA.negOnePow_mul_self_pos_of_mem_rationalHodgeClasses_of_orthogonal hy_mem hy_orth hne
      rw [hyy0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hxeq : x = (Q ℓ x / Q ℓ ℓ) • ℓ := by
      have h1 : Q ℓ ℓ • x = Q ℓ x • ℓ := sub_eq_zero.mp hy0
      calc x = (Q ℓ ℓ)⁻¹ • (Q ℓ ℓ • x) := by rw [inv_smul_smul₀ hA.self_pos.ne']
        _ = (Q ℓ ℓ)⁻¹ • (Q ℓ x • ℓ) := by rw [h1]
        _ = (Q ℓ x / Q ℓ ℓ) • ℓ := by rw [smul_smul, div_eq_inv_mul]
    rw [hxeq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ℓ)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

private theorem ratBilinFormToComplex_sub_smul_re (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {Q : LinearMap.BilinForm ℚ Vℚ} (hQsymm : Q.IsSymm)
    {ℓℂ x : Vℂ} (hℓ_rp : ℓℂ ∈ realPoints (latticeConj hℂ))
    (hx_rp : x ∈ realPoints (latticeConj hℂ)) :
    let a : ℝ := (ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ).re
    let b : ℝ := (ratBilinFormToComplex hℚ hℂ Q ℓℂ x).re
    (ratBilinFormToComplex hℚ hℂ Q (a • x - b • ℓℂ) (a • x - b • ℓℂ)).re =
      a * (a * (ratBilinFormToComplex hℚ hℂ Q x x).re - b ^ 2) := by
  intro a b
  let B := ratBilinFormToComplex hℚ hℂ Q
  have ha_eq : B ℓℂ ℓℂ = (a : ℂ) :=
    ratBilinFormToComplex_eq_re_of_mem_realPoints hℚ hℂ Q hℓ_rp hℓ_rp
  have hb_eq : B ℓℂ x = (b : ℂ) :=
    ratBilinFormToComplex_eq_re_of_mem_realPoints hℚ hℂ Q hℓ_rp hx_rp
  let d : ℝ := (B x x).re
  have hxx_eq : B x x = (d : ℂ) :=
    ratBilinFormToComplex_eq_re_of_mem_realPoints hℚ hℂ Q hx_rp hx_rp
  have hsymm : B x ℓℂ = (b : ℂ) :=
    ((ratBilinFormToComplex_isSymm hℚ hℂ hQsymm).eq x ℓℂ).trans hb_eq
  have hyC : B (a • x - b • ℓℂ) (a • x - b • ℓℂ) =
      (((a * (a * d - b ^ 2)) : ℝ) : ℂ) := by
    have h1 : B (a • x - b • ℓℂ) (a • x - b • ℓℂ) =
        B (a • x - b • ℓℂ) ((a : ℂ) • x) - B (a • x - b • ℓℂ) ((b : ℂ) • ℓℂ) := by
      rw [← Complex.coe_smul a x, ← Complex.coe_smul b ℓℂ, map_sub]
    have h2 : B (a • x - b • ℓℂ) ((a : ℂ) • x) =
        (a : ℂ) * ((a : ℂ) * B x x - (b : ℂ) * B ℓℂ x) := by
      rw [map_smul, smul_eq_mul, ← Complex.coe_smul a x, ← Complex.coe_smul b ℓℂ,
        LinearMap.map_sub₂, LinearMap.map_smul₂, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul]
    have h3 : B (a • x - b • ℓℂ) ((b : ℂ) • ℓℂ) =
        (b : ℂ) * ((a : ℂ) * B x ℓℂ - (b : ℂ) * B ℓℂ ℓℂ) := by
      rw [map_smul, smul_eq_mul, ← Complex.coe_smul a x, ← Complex.coe_smul b ℓℂ,
        LinearMap.map_sub₂, LinearMap.map_smul₂, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul]
    rw [h1, h2, h3, ha_eq, hb_eq, hsymm, hxx_eq]
    push_cast
    ring
  change (B (a • x - b • ℓℂ) (a • x - b • ℓℂ)).re = a * (a * d - b ^ 2)
  rw [hyC, Complex.ofReal_re]

/-- **The signed real Hodge index inequality** on
`hs.realHodgeClasses p = H^{p, p} ∩ V_ℂ^{conj = 1}`: for arbitrary `p : ℤ`,
`ℓℂ = rationalToComplexMap hℚ ιℂ ℓ`, and every `x ∈ hs.realHodgeClasses p`,
`0 ≤ (-1)^p * ((Qℂ ℓℂ ℓℂ).re * (Qℂ x x).re - (Qℂ ℓℂ x).re ^ 2)`. -/
theorem negOnePow_mul_real_hodge_index_nonneg (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    {x : Vℂ} (hx : x ∈ hs.realHodgeClasses p) :
    let ℓℂ := rationalToComplexMap hℚ ιℂ ℓ
    0 ≤ (p.negOnePow : ℝ) *
      ((ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ).re * (ratBilinFormToComplex hℚ hℂ Q x x).re -
        (ratBilinFormToComplex hℚ hℂ Q ℓℂ x).re ^ 2) := by
  intro ℓℂ
  have hℓ_conj : latticeConj hℂ ℓℂ = ℓℂ := by
    dsimp only [ℓℂ]
    rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ]
    exact latticeConj_rationalToComplexLinearEquiv_one_tmul hℚ hℂ ℓ
  have hℓ_real : ℓℂ ∈ hs.realHodgeClasses p := by
    rw [hs.mem_realHodgeClasses_iff, latticeConjugation_toEquiv_apply]
    exact ⟨hℓ_conj, (mem_rationalHodgeClasses_iff hℚ hℂ hs p ℓ).mp hA.mem_rationalHodgeClasses⟩
  have hℓ_rp : ℓℂ ∈ realPoints (latticeConj hℂ) := mem_realPoints.mpr hℓ_conj
  have hx_rp : x ∈ realPoints (latticeConj hℂ) := by
    have hx_c := ((hs.mem_realHodgeClasses_iff p x).mp hx).left
    rw [latticeConjugation_toEquiv_apply] at hx_c
    exact mem_realPoints.mpr hx_c
  let a : ℝ := (ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ).re
  let b : ℝ := (ratBilinFormToComplex hℚ hℂ Q ℓℂ x).re
  have ha_eq : ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ = (a : ℂ) :=
    ratBilinFormToComplex_eq_re_of_mem_realPoints hℚ hℂ Q hℓ_rp hℓ_rp
  have hb_eq : ratBilinFormToComplex hℚ hℂ Q ℓℂ x = (b : ℂ) :=
    ratBilinFormToComplex_eq_re_of_mem_realPoints hℚ hℂ Q hℓ_rp hx_rp
  have ha_pos : 0 < a := by
    dsimp only [a, ℓℂ]
    rw [ratBilinFormToComplex_apply_rationalToComplexMap, Complex.ratCast_re]
    exact Rat.cast_pos.mpr hA.self_pos
  let y : Vℂ := a • x - b • ℓℂ
  have hy_mem : y ∈ hs.realHodgeClasses p :=
    Submodule.sub_mem _ (Submodule.smul_mem _ a hx) (Submodule.smul_mem _ b hℓ_real)
  have hy_orth : ratBilinFormToComplex hℚ hℂ Q ℓℂ y = 0 := by
    dsimp only [y]
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_sub, map_smul, map_smul,
      ha_eq, hb_eq, smul_eq_mul, smul_eq_mul]
    ring
  have hy_nonneg : 0 ≤ (p.negOnePow : ℝ) * (ratBilinFormToComplex hℚ hℂ Q y y).re := by
    rcases eq_or_ne y 0 with hy0 | hy0
    · rw [hy0, map_zero, Complex.zero_re, mul_zero]
    · exact (hA.negOnePow_mul_re_self_pos_of_mem_realHodgeClasses_of_orthogonal
        hy_mem hy_orth hy0).le
  have hexpand := ratBilinFormToComplex_sub_smul_re hℚ hℂ hA.isSymm hℓ_rp hx_rp
  dsimp only at hexpand
  change (ratBilinFormToComplex hℚ hℂ Q y y).re = _ at hexpand
  rw [hexpand, mul_left_comm] at hy_nonneg
  exact nonneg_of_mul_nonneg_right hy_nonneg ha_pos

/-- **The real Hodge index inequality (odd `p`)** on
`hs.realHodgeClasses p = H^{p, p} ∩ V_ℂ^{conj = 1}`: for odd `p`,
`ℓℂ = rationalToComplexMap hℚ ιℂ ℓ`, and every `x ∈ hs.realHodgeClasses p`,
`(Qℂ ℓℂ ℓℂ).re * (Qℂ x x).re ≤ (Qℂ ℓℂ x).re ^ 2`. -/
theorem real_hodge_index_le (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Odd p) {x : Vℂ}
    (hx : x ∈ hs.realHodgeClasses p) :
    let ℓℂ := rationalToComplexMap hℚ ιℂ ℓ
    (ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ).re * (ratBilinFormToComplex hℚ hℂ Q x x).re ≤
      (ratBilinFormToComplex hℚ hℂ Q ℓℂ x).re ^ 2 := by
  intro ℓℂ
  have h := hA.negOnePow_mul_real_hodge_index_nonneg hx
  dsimp only at h
  rw [Int.negOnePow_odd p hp] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  linarith

/-- **The real Hodge index inequality (even `p`)** on
`hs.realHodgeClasses p = H^{p, p} ∩ V_ℂ^{conj = 1}`: for even `p`,
`ℓℂ = rationalToComplexMap hℚ ιℂ ℓ`, and every `x ∈ hs.realHodgeClasses p`,
`(Qℂ ℓℂ x).re ^ 2 ≤ (Qℂ ℓℂ ℓℂ).re * (Qℂ x x).re`. -/
theorem real_hodge_index_ge_of_even (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hp : Even p)
    {x : Vℂ} (hx : x ∈ hs.realHodgeClasses p) :
    let ℓℂ := rationalToComplexMap hℚ ιℂ ℓ
    (ratBilinFormToComplex hℚ hℂ Q ℓℂ x).re ^ 2 ≤
      (ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ).re * (ratBilinFormToComplex hℚ hℂ Q x x).re := by
  intro ℓℂ
  have h := hA.negOnePow_mul_real_hodge_index_nonneg hx
  dsimp only at h
  rw [Int.negOnePow_even p hp] at h
  simp only [Units.val_one, Int.cast_one, one_mul] at h
  linarith

/-- **Equality in the real Hodge index inequality** on `hs.realHodgeClasses p`: for arbitrary
`p : ℤ`, equality holds if and only if `x ∈ Submodule.span ℝ {rationalToComplexMap hℚ ιℂ ℓ}`. -/
theorem real_hodge_index_eq_iff (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) {x : Vℂ}
    (hx : x ∈ hs.realHodgeClasses p) :
    let ℓℂ := rationalToComplexMap hℚ ιℂ ℓ
    (ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ).re * (ratBilinFormToComplex hℚ hℂ Q x x).re =
      (ratBilinFormToComplex hℚ hℂ Q ℓℂ x).re ^ 2 ↔
      x ∈ Submodule.span ℝ {ℓℂ} := by
  intro ℓℂ
  have hℓ_conj : latticeConj hℂ ℓℂ = ℓℂ := by
    dsimp only [ℓℂ]
    rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ]
    exact latticeConj_rationalToComplexLinearEquiv_one_tmul hℚ hℂ ℓ
  have hℓ_real : ℓℂ ∈ hs.realHodgeClasses p := by
    rw [hs.mem_realHodgeClasses_iff, latticeConjugation_toEquiv_apply]
    exact ⟨hℓ_conj, (mem_rationalHodgeClasses_iff hℚ hℂ hs p ℓ).mp hA.mem_rationalHodgeClasses⟩
  have hℓ_rp : ℓℂ ∈ realPoints (latticeConj hℂ) := mem_realPoints.mpr hℓ_conj
  have hx_rp : x ∈ realPoints (latticeConj hℂ) := by
    have hx_c := ((hs.mem_realHodgeClasses_iff p x).mp hx).left
    rw [latticeConjugation_toEquiv_apply] at hx_c
    exact mem_realPoints.mpr hx_c
  let a : ℝ := (ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ).re
  let b : ℝ := (ratBilinFormToComplex hℚ hℂ Q ℓℂ x).re
  have ha_eq : ratBilinFormToComplex hℚ hℂ Q ℓℂ ℓℂ = (a : ℂ) :=
    ratBilinFormToComplex_eq_re_of_mem_realPoints hℚ hℂ Q hℓ_rp hℓ_rp
  have hb_eq : ratBilinFormToComplex hℚ hℂ Q ℓℂ x = (b : ℂ) :=
    ratBilinFormToComplex_eq_re_of_mem_realPoints hℚ hℂ Q hℓ_rp hx_rp
  have ha_pos : 0 < a := by
    dsimp only [a, ℓℂ]
    rw [ratBilinFormToComplex_apply_rationalToComplexMap, Complex.ratCast_re]
    exact Rat.cast_pos.mpr hA.self_pos
  let y : Vℂ := a • x - b • ℓℂ
  have hy_mem : y ∈ hs.realHodgeClasses p :=
    Submodule.sub_mem _ (Submodule.smul_mem _ a hx) (Submodule.smul_mem _ b hℓ_real)
  have hy_orth : ratBilinFormToComplex hℚ hℂ Q ℓℂ y = 0 := by
    dsimp only [y]
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_sub, map_smul, map_smul,
      ha_eq, hb_eq, smul_eq_mul, smul_eq_mul]
    ring
  have hexpand := ratBilinFormToComplex_sub_smul_re hℚ hℂ hA.isSymm hℓ_rp hx_rp
  dsimp only at hexpand
  change (ratBilinFormToComplex hℚ hℂ Q y y).re = _ at hexpand
  refine ⟨fun heq ↦ ?_, fun hspan ↦ ?_⟩
  · have hyy0 : (ratBilinFormToComplex hℚ hℂ Q y y).re = 0 := by
      rw [hexpand, heq, sub_self, mul_zero]
    have hy0 : y = 0 := by
      by_contra hne
      have hpos :=
        hA.negOnePow_mul_re_self_pos_of_mem_realHodgeClasses_of_orthogonal hy_mem hy_orth hne
      rw [hyy0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hxeq : x = (b / a) • ℓℂ := by
      have h1 : a • x = b • ℓℂ := sub_eq_zero.mp hy0
      calc x = a⁻¹ • (a • x) := by rw [inv_smul_smul₀ ha_pos.ne']
        _ = a⁻¹ • (b • ℓℂ) := by rw [h1]
        _ = (b / a) • ℓℂ := by rw [smul_smul, div_eq_inv_mul]
    rw [hxeq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ℓℂ)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    rw [← Complex.coe_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ha_eq]
    have hcalc : ((c : ℂ) * (a : ℂ)) = ((c * a : ℝ) : ℂ) := by push_cast; rfl
    have hcalc2 : ((c : ℂ) * ((c : ℂ) * (a : ℂ))) = ((c * c * a : ℝ) : ℂ) := by push_cast; ring
    rw [hcalc2, hcalc]
    simp only [Complex.ofReal_re]
    dsimp only [a]
    ring

/-- **Nondegeneracy of the intersection form on `Hg^p(H)`.** Under an ample Hodge pairing in
arbitrary even weight `n = 2 * p`, the restriction of `Q` to `rationalHodgeClasses hℚ hℂ hs p` is
nondegenerate. -/
theorem nondegenerate_restrict_rationalHodgeClasses
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    (Q.restrict (rationalHodgeClasses hℚ hℂ hs p)).Nondegenerate := by
  have hrefl : (Q.restrict (rationalHodgeClasses hℚ hℂ hs p)).IsRefl :=
    fun x y hxy ↦ (hA.isSymm.eq y.val x.val).trans hxy
  refine hrefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ ?_
  by_contra hx0
  have hx1_ne : (x : Vℚ) ≠ 0 := Subtype.coe_ne_coe.mpr hx0
  have horth_ℓ : Q ℓ x.val = 0 := by
    rw [hA.isSymm.eq ℓ x.val]
    exact hx ⟨ℓ, hA.mem_rationalHodgeClasses⟩
  have hxx : Q x.val x.val = 0 := hx x
  have hpos :=
    hA.negOnePow_mul_self_pos_of_mem_rationalHodgeClasses_of_orthogonal x.property horth_ℓ hx1_ne
  rw [hxx, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `rationalHodgeClasses hℚ hℂ hs p` is disjoint from its `Q`-orthogonal complement. -/
theorem disjoint_rationalHodgeClasses_orthogonal (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    Disjoint (rationalHodgeClasses hℚ hℂ hs p)
      (Q.orthogonal (rationalHodgeClasses hℚ hℂ hs p)) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  exact congrArg Subtype.val
    (hA.nondegenerate_restrict_rationalHodgeClasses.right ⟨x, hx1⟩ fun y ↦ hx2 y.val y.property)

/-- The complexification of `rationalHodgeClasses hℚ hℂ hs p` is disjoint from its
`Qℂ`-orthogonal complement. -/
theorem disjoint_complex_rationalHodgeClasses_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    Disjoint (rationalToComplexSubmodule hℚ hℂ (rationalHodgeClasses hℚ hℂ hs p))
      ((ratBilinFormToComplex hℚ hℂ Q).orthogonal
        (rationalToComplexSubmodule hℚ hℂ (rationalHodgeClasses hℚ hℂ hs p))) := by
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  have hnd := nondegenerate_ratBilinFormToComplex
    (isBaseChange_integralSubmoduleToRational hℚ (rationalHodgeClasses hℚ hℂ hs p))
    (isBaseChange_integralSubmoduleToComplex hℚ hℂ (rationalHodgeClasses hℚ hℂ hs p))
    hA.nondegenerate_restrict_rationalHodgeClasses
  rw [ratBilinFormToComplex_restrict] at hnd
  exact congrArg Subtype.val (hnd.right ⟨z, hz1⟩ fun y ↦ hz2 y.val y.property)

end ArbitraryDim

end IsAmpleHodgePairing

end HodgeIndex

end PaperLib.AlgebraicGeometry.HodgeStructure
