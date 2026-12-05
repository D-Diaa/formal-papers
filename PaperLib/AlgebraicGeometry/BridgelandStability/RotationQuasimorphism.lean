module

public import PaperLib.AlgebraicGeometry.BridgelandStability.CoveringGroup
public import PaperLib.Dynamics.Circle.TranslationQuasimorphism

/-!
# Poincaré Translation Quasimorphism on the Universal Cover of `GL⁺(2, ℝ)`

The canonical homomorphism from the universal covering group `Complex.UniversalCoverGL2Pos` of
$\mathrm{GL}^+(2, \mathbb{R})$ into the group `Units CircleDeg1Lift` of orientation-preserving
degree-one lifts on $\mathbb{R}$, its compatibility with central extensions, the induced
homogeneous translation quasimorphism `Complex.UniversalCoverGL2Pos.translationNumber`, and
asymptotic phase growth along `Complex.UniversalCoverGL2Pos`-orbits of Bridgeland slicings.

## Main declarations

- `Complex.UniversalCoverGL2Pos.toCircleDeg1Lift`,
  `Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift`,
  `Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_eq_one_iff`: canonical group homomorphism
  $\widetilde{\mathrm{GL}}^+(2, \mathbb{R}) \to \mathrm{Homeo}^+_{\mathbb{Z}}(\mathbb{R})$ whose
  kernel consists precisely of positive scalar dilations `scaledRotate 0 c hc`.
- `Complex.UniversalCoverGL2Pos.deckHom`,
  `Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_deck`,
  `Complex.UniversalCoverGL2Pos.toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_of_linEquiv_eq`,
  `Complex.UniversalCoverGL2Pos.toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_one_iff`:
  morphism of central extensions relating the short exact sequences
  `0 → ℤ → UniversalCoverGL2Pos → GL⁺(2, ℝ) → 1` and
  `0 → ℤ → Units CircleDeg1Lift → Homeo⁺(S¹) → 1`.
- `Complex.UniversalCoverGL2Pos.translationNumber`,
  `Complex.UniversalCoverGL2Pos.isHomogeneousQuasimorphism_translationNumber`,
  `Complex.UniversalCoverGL2Pos.abs_translationNumber_mul_sub_le_one`,
  `Complex.UniversalCoverGL2Pos.translationNumber_scaledRotate`,
  `Complex.UniversalCoverGL2Pos.translationNumber_rotate`,
  `Complex.UniversalCoverGL2Pos.translationNumber_deck`,
  `Complex.UniversalCoverGL2Pos.translationNumber_shear`,
  `Complex.UniversalCoverGL2Pos.translationNumber_eq_of_phaseMap_eq_add_int`,
  `Complex.UniversalCoverGL2Pos.tendsto_phaseMap_pow_div_translationNumber`,
  `Complex.UniversalCoverGL2Pos.exists_translationNumber_mul_ne_add`,
  `Complex.UniversalCoverGL2Pos.quasimorphismDefect_translationNumber_pos`:
  the induced homogeneous quasimorphism, exact evaluations, asymptotic phase growth, and a concrete
  non-homomorphism witness built from B-field shears and a quarter-turn rotation.
- `CategoryTheory.Triangulated.Slicing.tendsto_topPhase_pow_smul_div`,
  `CategoryTheory.Triangulated.Slicing.tendsto_botPhase_pow_smul_div`,
  `CategoryTheory.Triangulated.BridgelandPreStability.tendsto_topPhase_actRight_pow_div`,
  `CategoryTheory.Triangulated.BridgelandPreStability.tendsto_botPhase_actRight_pow_div`:
  asymptotic phase growth of Bridgeland slicings and pre-stability conditions under powers of
  `g : Complex.UniversalCoverGL2Pos`.
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace Complex
namespace UniversalCoverGL2Pos

section LiftHom

/-- Underlying monotone degree-one lift `CircleDeg1Lift` associated to `g.phaseMap`. -/
def toCircleDeg1Lift (g : UniversalCoverGL2Pos) : CircleDeg1Lift where
  toFun := g.phaseMap
  monotone' := g.strictMono_phaseMap.monotone
  map_add_one' := g.phaseMap_add_one

/-- Definitional unfolding of `Complex.UniversalCoverGL2Pos.toCircleDeg1Lift`. -/
theorem toCircleDeg1Lift_def (g : UniversalCoverGL2Pos) :
    g.toCircleDeg1Lift =
      { toFun := g.phaseMap
        monotone' := g.strictMono_phaseMap.monotone
        map_add_one' := g.phaseMap_add_one } := rfl

/-- Pointwise evaluation of `g.toCircleDeg1Lift` agrees with `g.phaseMap`. -/
@[simp, grind =] theorem toCircleDeg1Lift_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.toCircleDeg1Lift φ = g.phaseMap φ := rfl

/-- The identity element of `UniversalCoverGL2Pos` maps to `1 : CircleDeg1Lift`. -/
@[simp, grind =] theorem toCircleDeg1Lift_one :
    (1 : UniversalCoverGL2Pos).toCircleDeg1Lift = 1 := rfl

/-- Multiplicativity of `toCircleDeg1Lift`. -/
@[simp, grind =] theorem toCircleDeg1Lift_mul (g₁ g₂ : UniversalCoverGL2Pos) :
    (g₁ * g₂).toCircleDeg1Lift = g₁.toCircleDeg1Lift * g₂.toCircleDeg1Lift := rfl

/-- Power compatibility `(g ^ n).toCircleDeg1Lift = g.toCircleDeg1Lift ^ n`. -/
@[simp, grind =] theorem toCircleDeg1Lift_pow (g : UniversalCoverGL2Pos) (n : ℕ) :
    (g ^ n).toCircleDeg1Lift = g.toCircleDeg1Lift ^ n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, toCircleDeg1Lift_mul, ih]

/-- Right inverse cancellation for `toCircleDeg1Lift`. -/
theorem toCircleDeg1Lift_mul_inv (g : UniversalCoverGL2Pos) :
    g.toCircleDeg1Lift * g⁻¹.toCircleDeg1Lift = 1 :=
  CircleDeg1Lift.ext fun φ ↦ g.phaseMap_inv_phaseMap φ

/-- Left inverse cancellation for `toCircleDeg1Lift`. -/
theorem toCircleDeg1Lift_inv_mul (g : UniversalCoverGL2Pos) :
    g⁻¹.toCircleDeg1Lift * g.toCircleDeg1Lift = 1 :=
  CircleDeg1Lift.ext fun φ ↦ g.inv_phaseMap_phaseMap φ

/-- Canonical group homomorphism `UniversalCoverGL2Pos →* Units CircleDeg1Lift` sending
`g = (linEquiv, phaseMap)` to its bijective degree-one lift `phaseMap`. -/
noncomputable def toUnitsCircleDeg1Lift : UniversalCoverGL2Pos →* Units CircleDeg1Lift where
  toFun g :=
    { val := g.toCircleDeg1Lift
      inv := g⁻¹.toCircleDeg1Lift
      val_inv := g.toCircleDeg1Lift_mul_inv
      inv_val := g.toCircleDeg1Lift_inv_mul }
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- Definitional unfolding of `Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift`. -/
theorem toUnitsCircleDeg1Lift_def (g : UniversalCoverGL2Pos) :
    toUnitsCircleDeg1Lift g =
      { val := g.toCircleDeg1Lift
        inv := g⁻¹.toCircleDeg1Lift
        val_inv := g.toCircleDeg1Lift_mul_inv
        inv_val := g.toCircleDeg1Lift_inv_mul } := rfl

/-- Underlying `CircleDeg1Lift` of `toUnitsCircleDeg1Lift g`. -/
@[simp, grind =] theorem val_toUnitsCircleDeg1Lift (g : UniversalCoverGL2Pos) :
    (toUnitsCircleDeg1Lift g : CircleDeg1Lift) = g.toCircleDeg1Lift := rfl

/-- Pointwise evaluation of `toUnitsCircleDeg1Lift g` on `ℝ`. -/
@[grind =] theorem toUnitsCircleDeg1Lift_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    (toUnitsCircleDeg1Lift g : CircleDeg1Lift) φ = g.phaseMap φ := rfl

/-- Scaled rotations map to rigid translations under `toUnitsCircleDeg1Lift`. -/
@[simp, grind =] theorem toUnitsCircleDeg1Lift_scaledRotate (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    toUnitsCircleDeg1Lift (scaledRotate θ c hc) =
      CircleDeg1Lift.translate (Multiplicative.ofAdd θ) :=
  Units.ext (CircleDeg1Lift.ext fun φ ↦ by
    rw [toUnitsCircleDeg1Lift_apply, scaledRotate_phaseMap_apply, CircleDeg1Lift.translate_apply,
      add_comm])

/-- Pure rotations map to rigid translations under `toUnitsCircleDeg1Lift`. -/
@[simp, grind =] theorem toUnitsCircleDeg1Lift_rotate (θ : ℝ) :
    toUnitsCircleDeg1Lift (rotate θ) = CircleDeg1Lift.translate (Multiplicative.ofAdd θ) :=
  toUnitsCircleDeg1Lift_scaledRotate θ zero_lt_one

/-- Bundled central deck homomorphism `Multiplicative ℤ →* UniversalCoverGL2Pos`. -/
noncomputable def deckHom : Multiplicative ℤ →* UniversalCoverGL2Pos where
  toFun k := deck (Multiplicative.toAdd k)
  map_one' := deck_zero
  map_mul' k₁ k₂ := deck_add (Multiplicative.toAdd k₁) (Multiplicative.toAdd k₂)

/-- Definitional unfolding of `Complex.UniversalCoverGL2Pos.deckHom`. -/
theorem deckHom_def (k : Multiplicative ℤ) : deckHom k = deck (Multiplicative.toAdd k) := rfl

/-- Evaluation of `deckHom` on `Multiplicative.ofAdd k`. -/
@[simp, grind =] theorem deckHom_ofAdd (k : ℤ) : deckHom (Multiplicative.ofAdd k) = deck k := rfl

/-- Injectivity of the central deck homomorphism `deckHom`. -/
theorem injective_deckHom : Function.Injective deckHom :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (injective_deck h)

/-- Every element in the image of `deckHom` lies in `Subgroup.center UniversalCoverGL2Pos`. -/
theorem deckHom_mem_center (k : Multiplicative ℤ) :
    deckHom k ∈ Subgroup.center UniversalCoverGL2Pos :=
  deck_mem_center (Multiplicative.toAdd k)

/-- On central deck transformations, `toUnitsCircleDeg1Lift` acts as `k ↦ 2 * k` into
`CircleDeg1Lift.intShiftHom`. -/
@[grind =] theorem toUnitsCircleDeg1Lift_deck (k : ℤ) :
    toUnitsCircleDeg1Lift (deck k) =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (2 * k)) := by
  rw [deck_def, toUnitsCircleDeg1Lift_rotate, CircleDeg1Lift.intShiftHom_ofAdd]
  push_cast; rfl

private lemma exp_pi_mul_half_I :
    Complex.exp (Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [show Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_pi_mul_quarter_I :
    Complex.exp (Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Kernel characterization of `toUnitsCircleDeg1Lift`: an element of `UniversalCoverGL2Pos` acts
trivially on phases iff it is a positive scalar dilation `scaledRotate 0 c hc`. -/
theorem toUnitsCircleDeg1Lift_eq_one_iff (g : UniversalCoverGL2Pos) :
    toUnitsCircleDeg1Lift g = 1 ↔ ∃ (c : ℝ) (hc : 0 < c), g = scaledRotate 0 c hc := by
  constructor
  · intro hg
    have hph : ∀ φ : ℝ, g.phaseMap φ = φ := fun φ ↦ by
      have h := congr_arg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) φ) hg
      simpa using h
    obtain ⟨r₀, hr₀, h₀⟩ := g.exists_pos_linEquiv_exp 0
    obtain ⟨r₁, hr₁, h₁⟩ := g.exists_pos_linEquiv_exp (1 / 2 : ℝ)
    obtain ⟨r₂, hr₂, h₂⟩ := g.exists_pos_linEquiv_exp (1 / 4 : ℝ)
    rw [hph 0] at h₀; rw [hph (1 / 2)] at h₁; rw [hph (1 / 4)] at h₂
    have h1 : g.linEquiv 1 = (r₀ : ℂ) := by simpa using h₀
    have hI : g.linEquiv Complex.I = (r₁ : ℂ) * Complex.I := by
      simpa only [exp_pi_mul_half_I] using h₁
    set s : ℝ := Real.sqrt 2 / 2
    have hs : s ≠ 0 := by positivity
    have hlin_q : g.linEquiv (Complex.exp (Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I)) =
        ((s * r₀ : ℝ) : ℂ) + ((s * r₁ : ℝ) : ℂ) * Complex.I := by
      have hsplit : ((s : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I =
          s • (1 : ℂ) + s • Complex.I := by simp [Complex.real_smul]
      rw [exp_pi_mul_quarter_I, hsplit, map_add, map_smul, map_smul, h1, hI]
      simp only [Complex.real_smul, Complex.ofReal_mul]; ring
    have hrhs_q : (r₂ : ℂ) * Complex.exp (Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I) =
        ((r₂ * s : ℝ) : ℂ) + ((r₂ * s : ℝ) : ℂ) * Complex.I := by
      rw [exp_pi_mul_quarter_I]; simp only [Complex.ofReal_mul]; ring
    rw [hlin_q, hrhs_q] at h₂
    have hre := congr_arg Complex.re h₂
    have him := congr_arg Complex.im h₂
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hre him
    have hr10 : r₁ = r₀ := mul_left_cancel₀ hs (by linarith)
    refine ⟨r₀, hr₀,
      UniversalCoverGL2Pos.ext (LinearEquiv.ext fun z ↦ ?_) (funext fun φ ↦ ?_)⟩
    · have hexp0 : Real.pi * ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
      rw [scaledRotate_linEquiv_apply, hexp0, Complex.exp_zero, mul_one]
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, h1, hI, hr10, Complex.real_smul, Complex.real_smul]
      conv_rhs => rw [← Complex.re_add_im z]
      ring
    · rw [scaledRotate_phaseMap_apply, add_zero, hph φ]
  · rintro ⟨c, hc, rfl⟩
    rw [toUnitsCircleDeg1Lift_scaledRotate, show Multiplicative.ofAdd (0 : ℝ) = 1 from rfl,
      map_one]

/-- Every central deck transformation maps to the identity circle homeomorphism on
`UnitAddCircle`. -/
@[grind =] theorem toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_deck (k : ℤ) :
    CircleDeg1Lift.toUnitAddCircleHomeo (toUnitsCircleDeg1Lift (deck k)) = 1 := by
  rw [toUnitsCircleDeg1Lift_deck]
  exact (CircleDeg1Lift.toUnitAddCircleHomeo_eq_one_iff _).mpr ⟨2 * k, rfl⟩

/-- The induced circle homeomorphism on `UnitAddCircle` depends only on `g.linEquiv`. -/
theorem toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_of_linEquiv_eq
    {g₁ g₂ : UniversalCoverGL2Pos} (h : g₁.linEquiv = g₂.linEquiv) :
    CircleDeg1Lift.toUnitAddCircleHomeo (toUnitsCircleDeg1Lift g₁) =
      CircleDeg1Lift.toUnitAddCircleHomeo (toUnitsCircleDeg1Lift g₂) := by
  obtain ⟨k, rfl⟩ := (linEquiv_eq_iff_exists_deck g₁ g₂).mp h
  rw [map_mul, map_mul, toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_deck, mul_one]

/-- Kernel characterization of `UniversalCoverGL2Pos →* (UnitAddCircle ≃ₜ UnitAddCircle)`: an
element induces the identity on `UnitAddCircle` iff it is an integer-phase scaled rotation. -/
theorem toUnitAddCircleHomeo_toUnitsCircleDeg1Lift_eq_one_iff (g : UniversalCoverGL2Pos) :
    CircleDeg1Lift.toUnitAddCircleHomeo (toUnitsCircleDeg1Lift g) = 1 ↔
      ∃ (k : ℤ) (c : ℝ) (hc : 0 < c), g = scaledRotate k c hc := by
  constructor
  · intro hg
    obtain ⟨k, hk⟩ := (CircleDeg1Lift.toUnitAddCircleHomeo_eq_one_iff _).mp hg
    have h1 : toUnitsCircleDeg1Lift ((rotate (k : ℝ))⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hk, toUnitsCircleDeg1Lift_rotate, CircleDeg1Lift.intShiftHom_ofAdd,
        inv_mul_cancel]
    obtain ⟨c, hc, hsc⟩ := (toUnitsCircleDeg1Lift_eq_one_iff _).mp h1
    refine ⟨k, c, hc, ?_⟩
    have hg_eq : g = rotate (k : ℝ) * scaledRotate 0 c hc := eq_mul_of_inv_mul_eq hsc
    rw [hg_eq, rotate_def, scaledRotate_mul_scaledRotate]
    ext z <;> simp
  · rintro ⟨k, c, hc, rfl⟩
    rw [toUnitsCircleDeg1Lift_scaledRotate]
    exact (CircleDeg1Lift.toUnitAddCircleHomeo_eq_one_iff _).mpr ⟨k, rfl⟩

end LiftHom

section TranslationQuasimorphism

/-- The Poincaré translation number of `g : UniversalCoverGL2Pos`, defined via its degree-one lift
`g.toCircleDeg1Lift`. -/
noncomputable def translationNumber (g : UniversalCoverGL2Pos) : ℝ :=
  g.toCircleDeg1Lift.translationNumber

/-- Definitional unfolding of `Complex.UniversalCoverGL2Pos.translationNumber`. -/
theorem translationNumber_def (g : UniversalCoverGL2Pos) :
    g.translationNumber = g.toCircleDeg1Lift.translationNumber := rfl

/-- Compatibility of `UniversalCoverGL2Pos.translationNumber` with
`CircleDeg1Lift.unitTranslationNumber`. -/
theorem translationNumber_eq_unitTranslationNumber (g : UniversalCoverGL2Pos) :
    g.translationNumber = CircleDeg1Lift.unitTranslationNumber (toUnitsCircleDeg1Lift g) := rfl

/-- `Complex.UniversalCoverGL2Pos.translationNumber` is a homogeneous quasimorphism on
`UniversalCoverGL2Pos`. -/
theorem isHomogeneousQuasimorphism_translationNumber :
    Group.IsHomogeneousQuasimorphism translationNumber :=
  CircleDeg1Lift.isHomogeneousQuasimorphism_translationNumber.comp_monoidHom toUnitsCircleDeg1Lift

/-- Defect bound on `UniversalCoverGL2Pos`:
`|(g₁ * g₂).translationNumber - g₁.translationNumber - g₂.translationNumber| ≤ 1`. -/
theorem abs_translationNumber_mul_sub_le_one (g₁ g₂ : UniversalCoverGL2Pos) :
    |(g₁ * g₂).translationNumber - g₁.translationNumber - g₂.translationNumber| ≤ 1 := by
  simpa only [translationNumber_eq_unitTranslationNumber,
    CircleDeg1Lift.unitTranslationNumber_apply, map_mul] using
    CircleDeg1Lift.abs_translationNumber_mul_sub_le_one
      (toUnitsCircleDeg1Lift g₁) (toUnitsCircleDeg1Lift g₂)

/-- `Complex.UniversalCoverGL2Pos.translationNumber` is a `1`-quasimorphism. -/
theorem isQuasimorphismWith_translationNumber :
    Group.IsQuasimorphismWith 1 translationNumber :=
  ⟨zero_le_one, abs_translationNumber_mul_sub_le_one⟩

/-- The quasimorphism defect of `Complex.UniversalCoverGL2Pos.translationNumber` is at most `1`. -/
theorem quasimorphismDefect_translationNumber_le_one :
    Group.quasimorphismDefect translationNumber ≤ 1 :=
  (isHomogeneousQuasimorphism_translationNumber.1.quasimorphismDefect_le_iff zero_le_one).mpr
    isQuasimorphismWith_translationNumber

/-- The identity element has translation number `0`. -/
@[simp, grind =] theorem translationNumber_one :
    (1 : UniversalCoverGL2Pos).translationNumber = 0 :=
  isHomogeneousQuasimorphism_translationNumber.2.map_one

/-- Inversion negates the translation number. -/
@[simp, grind =] theorem translationNumber_inv (g : UniversalCoverGL2Pos) :
    g⁻¹.translationNumber = -g.translationNumber :=
  isHomogeneousQuasimorphism_translationNumber.2.map_inv g

/-- Natural-power homogeneity `(g ^ n).translationNumber = n * g.translationNumber`. -/
@[simp, grind =] theorem translationNumber_pow (g : UniversalCoverGL2Pos) (n : ℕ) :
    (g ^ n).translationNumber = (n : ℝ) * g.translationNumber :=
  isHomogeneousQuasimorphism_translationNumber.2.map_pow g n

/-- Integer-power homogeneity `(g ^ k).translationNumber = k * g.translationNumber`. -/
@[simp, grind =] theorem translationNumber_zpow (g : UniversalCoverGL2Pos) (k : ℤ) :
    (g ^ k).translationNumber = (k : ℝ) * g.translationNumber :=
  isHomogeneousQuasimorphism_translationNumber.2 g k

/-- Conjugation invariance of `translationNumber` on `UniversalCoverGL2Pos`. -/
theorem translationNumber_conj (x g : UniversalCoverGL2Pos) :
    (x * g * x⁻¹).translationNumber = g.translationNumber :=
  isHomogeneousQuasimorphism_translationNumber.map_conj x g

/-- Additivity of `translationNumber` on commuting pairs in `UniversalCoverGL2Pos`. -/
theorem translationNumber_mul_of_commute {g₁ g₂ : UniversalCoverGL2Pos}
    (h : Commute g₁ g₂) :
    (g₁ * g₂).translationNumber = g₁.translationNumber + g₂.translationNumber :=
  isHomogeneousQuasimorphism_translationNumber.map_mul_of_commute h

/-- Exact evaluation on scaled rotations: `(scaledRotate θ c hc).translationNumber = θ`. -/
@[simp, grind =] theorem translationNumber_scaledRotate (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    (scaledRotate θ c hc).translationNumber = θ := by
  rw [translationNumber_eq_unitTranslationNumber, toUnitsCircleDeg1Lift_scaledRotate,
    CircleDeg1Lift.unitTranslationNumber_translate]

/-- Exact evaluation on pure rotations: `(rotate θ).translationNumber = θ`. -/
@[simp, grind =] theorem translationNumber_rotate (θ : ℝ) :
    (rotate θ).translationNumber = θ :=
  translationNumber_scaledRotate θ zero_lt_one

/-- Exact evaluation on central deck transformations: `(deck k).translationNumber = 2 * k`. -/
@[simp, grind =] theorem translationNumber_deck (k : ℤ) :
    (deck k).translationNumber = 2 * (k : ℝ) :=
  translationNumber_rotate (2 * (k : ℝ))

/-- Multiplying by a central deck transformation shifts `translationNumber` by `2 * k`. -/
theorem translationNumber_mul_deck (g : UniversalCoverGL2Pos) (k : ℤ) :
    (g * deck k).translationNumber = g.translationNumber + 2 * (k : ℝ) := by
  rw [translationNumber_mul_of_commute (deck_mul_comm k g).symm, translationNumber_deck]

/-- Fixed-ray evaluation: if `g.phaseMap φ = φ + k` for some `φ : ℝ` and `k : ℤ`, then
`g.translationNumber = k`. -/
theorem translationNumber_eq_of_phaseMap_eq_add_int {g : UniversalCoverGL2Pos} {φ : ℝ} {k : ℤ}
    (h : g.phaseMap φ = φ + k) : g.translationNumber = k :=
  g.toCircleDeg1Lift.translationNumber_of_eq_add_int h

/-- Integer characterization: `g.translationNumber = k` iff `g.phaseMap φ = φ + k` for some
`φ : ℝ`. -/
theorem translationNumber_eq_int_iff (g : UniversalCoverGL2Pos) (k : ℤ) :
    g.translationNumber = k ↔ ∃ φ : ℝ, g.phaseMap φ = φ + k :=
  CircleDeg1Lift.unitTranslationNumber_eq_int_iff (toUnitsCircleDeg1Lift g) k

/-- Every upper-half-plane-preserving canonical lift has translation number `0`. -/
@[simp, grind =] theorem translationNumber_ofUpperHalfPlanePreserving (T : ℂ ≃ₗ[ℝ] ℂ)
    (hre1 : 0 < (T 1).re) (him1 : (T 1).im = 0) (himI : 0 < (T Complex.I).im) :
    (ofUpperHalfPlanePreserving T hre1 him1 himI).translationNumber = 0 := by
  simpa using translationNumber_eq_of_phaseMap_eq_add_int (φ := 0) (k := 0)
    (by simpa using ofUpperHalfPlanePreserving_phaseMap_int T hre1 him1 himI 0)

/-- Every B-field shear `shear s` has translation number `0`. -/
@[simp, grind =] theorem translationNumber_shear (s : ℝ) : (shear s).translationNumber = 0 :=
  translationNumber_ofUpperHalfPlanePreserving _ _ _ _

/-- Asymptotic phase growth: `((g ^ n).phaseMap φ) / n → g.translationNumber` as `n → ∞`. -/
theorem tendsto_phaseMap_pow_div_translationNumber (g : UniversalCoverGL2Pos) (φ : ℝ) :
    Tendsto (fun n : ℕ ↦ (g ^ n).phaseMap φ / (n : ℝ)) atTop (𝓝 g.translationNumber) := by
  refine (g.toCircleDeg1Lift.tendsto_iterate_div_translationNumber φ).congr fun n ↦ ?_
  rw [← CircleDeg1Lift.coe_pow, ← toCircleDeg1Lift_pow, toCircleDeg1Lift_apply]

/-- Basepoint-subtracted asymptotic phase growth:
`((g ^ n).phaseMap φ - φ) / n → g.translationNumber` as `n → ∞`. -/
theorem tendsto_phaseMap_pow_sub_div_translationNumber (g : UniversalCoverGL2Pos) (φ : ℝ) :
    Tendsto (fun n : ℕ ↦ ((g ^ n).phaseMap φ - φ) / (n : ℝ)) atTop
      (𝓝 g.translationNumber) := by
  refine (g.toCircleDeg1Lift.tendsto_translationNumber φ).congr fun n ↦ ?_
  rw [← toCircleDeg1Lift_pow, toCircleDeg1Lift_apply]

/-- Compatibility with `Dynamics.circleRotationNumber` on `UnitAddCircle`. -/
theorem circleRotationNumber_toUnitsCircleDeg1Lift (g : UniversalCoverGL2Pos) :
    Dynamics.circleRotationNumber
        (CircleDeg1Lift.toUnitAddCircleHomeo (toUnitsCircleDeg1Lift g)) =
      Int.fract g.translationNumber :=
  CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo (toUnitsCircleDeg1Lift g)

private lemma exp_pi_mul_neg_half_I :
    Complex.exp (Real.pi * ((-1 / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have heq : Real.pi * ((-1 / 2 : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_pi_mul_one_I :
    Complex.exp (Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = -1 := by simp

/-- Non-homomorphism witness on `UniversalCoverGL2Pos`: two conjugate B-field shears of
translation number `0` have product with nonzero translation number (its cube lifts `-id`). -/
theorem exists_translationNumber_mul_ne_add :
    ∃ g₁ g₂ : UniversalCoverGL2Pos,
      g₁.translationNumber = 0 ∧ g₂.translationNumber = 0 ∧
        (g₁ * g₂).translationNumber ≠ 0 := by
  let g₁ : UniversalCoverGL2Pos := shear (-1)
  let g₂ : UniversalCoverGL2Pos := rotate (-1 / 2) * shear (-1) * (rotate (-1 / 2))⁻¹
  have hg₁ : g₁.translationNumber = 0 := translationNumber_shear (-1)
  have hg₂ : g₂.translationNumber = 0 := by
    rw [translationNumber_conj, translationNumber_shear]
  have hstep : ∀ z : ℂ, (g₁ * g₂).linEquiv z =
      ((-z.im : ℝ) : ℂ) + ((z.re + z.im : ℝ) : ℂ) * Complex.I := fun z ↦ by
    have hrot_inv : (rotate (-1 / 2))⁻¹ = rotate (1 / 2) := by rw [rotate_inv]; norm_num
    change (shear (-1)).linEquiv ((rotate (-1 / 2)).linEquiv
      ((shear (-1)).linEquiv ((rotate (-1 / 2))⁻¹.linEquiv z))) = _
    rw [hrot_inv, rotate_linEquiv_apply, rotate_linEquiv_apply, exp_pi_mul_neg_half_I,
      exp_pi_mul_half_I, shear_linEquiv_apply, shear_linEquiv_apply]
    apply Complex.ext <;> simp
  have hcube : ((g₁ * g₂) ^ 3).linEquiv = (rotate 1).linEquiv := by
    apply LinearEquiv.ext; intro z
    rw [pow_succ, pow_succ, pow_one, mul_linEquiv_apply, mul_linEquiv_apply,
      hstep, hstep, hstep, rotate_linEquiv_apply, exp_pi_mul_one_I]
    apply Complex.ext <;> simp
  obtain ⟨k, hk⟩ := (linEquiv_eq_iff_exists_deck ((g₁ * g₂) ^ 3) (rotate 1)).mp hcube
  have htau3 : 3 * (g₁ * g₂).translationNumber = 1 + 2 * (k : ℝ) := by
    have h := congr_arg translationNumber hk
    rw [translationNumber_pow, translationNumber_mul_deck, translationNumber_rotate] at h
    norm_num at h; exact h
  have hne : (g₁ * g₂).translationNumber ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at htau3
    have hint : (1 + 2 * k : ℤ) = 0 := by exact_mod_cast htau3.symm
    omega
  exact ⟨g₁, g₂, hg₁, hg₂, hne⟩

/-- `Complex.UniversalCoverGL2Pos.translationNumber` is not a group homomorphism: its quasimorphism
defect is strictly positive. -/
theorem quasimorphismDefect_translationNumber_pos :
    0 < Group.quasimorphismDefect translationNumber := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hne⟩ := exists_translationNumber_mul_ne_add
  have h := isHomogeneousQuasimorphism_translationNumber.1.abs_map_mul_sub_le g₁ g₂
  rw [hg₁, hg₂, sub_zero, sub_zero] at h
  exact (abs_pos.mpr hne).trans_le h

end TranslationQuasimorphism

end UniversalCoverGL2Pos
end Complex

namespace CategoryTheory.Triangulated

open Category Limits Preadditive Pretriangulated ZeroObject
universe w v u

section SlicingPhaseGrowth

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

namespace Slicing

/-- Asymptotic growth of maximal Harder–Narasimhan phases along left `UniversalCoverGL2Pos` orbits
of a Bridgeland slicing: `((g ^ n • P).topPhase E hE) / n → g.translationNumber`. -/
theorem tendsto_topPhase_pow_smul_div (g : Complex.UniversalCoverGL2Pos) (P : Slicing D)
    (E : D) (hE : ¬ IsZero E) :
    Tendsto (fun n : ℕ ↦ ((g ^ n) • P).topPhase E hE / (n : ℝ)) atTop
      (𝓝 g.translationNumber) := by
  simpa only [smul_topPhase] using
    g.tendsto_phaseMap_pow_div_translationNumber (P.topPhase E hE)

/-- Asymptotic growth of minimal Harder–Narasimhan phases along left `UniversalCoverGL2Pos` orbits
of a Bridgeland slicing: `((g ^ n • P).botPhase E hE) / n → g.translationNumber`. -/
theorem tendsto_botPhase_pow_smul_div (g : Complex.UniversalCoverGL2Pos) (P : Slicing D)
    (E : D) (hE : ¬ IsZero E) :
    Tendsto (fun n : ℕ ↦ ((g ^ n) • P).botPhase E hE / (n : ℝ)) atTop
      (𝓝 g.translationNumber) := by
  simpa only [smul_botPhase] using
    g.tendsto_phaseMap_pow_div_translationNumber (P.botPhase E hE)

/-- Basepoint-subtracted asymptotic growth of maximal Harder–Narasimhan phases along left
`UniversalCoverGL2Pos` orbits of a Bridgeland slicing. -/
theorem tendsto_topPhase_pow_smul_sub_div (g : Complex.UniversalCoverGL2Pos) (P : Slicing D)
    (E : D) (hE : ¬ IsZero E) :
    Tendsto (fun n : ℕ ↦ (((g ^ n) • P).topPhase E hE - P.topPhase E hE) / (n : ℝ)) atTop
      (𝓝 g.translationNumber) := by
  simpa only [smul_topPhase] using
    g.tendsto_phaseMap_pow_sub_div_translationNumber (P.topPhase E hE)

/-- Basepoint-subtracted asymptotic growth of minimal Harder–Narasimhan phases along left
`UniversalCoverGL2Pos` orbits of a Bridgeland slicing. -/
theorem tendsto_botPhase_pow_smul_sub_div (g : Complex.UniversalCoverGL2Pos) (P : Slicing D)
    (E : D) (hE : ¬ IsZero E) :
    Tendsto (fun n : ℕ ↦ (((g ^ n) • P).botPhase E hE - P.botPhase E hE) / (n : ℝ)) atTop
      (𝓝 g.translationNumber) := by
  simpa only [smul_botPhase] using
    g.tendsto_phaseMap_pow_sub_div_translationNumber (P.botPhase E hE)

end Slicing

namespace BridgelandPreStability

variable [EssentiallySmall.{w} D]

/-- Asymptotic growth of maximal Harder–Narasimhan phases along Bridgeland's right action:
`((σ.actRight (g ^ n)).slicing.topPhase E hE) / n → -g.translationNumber`. -/
theorem tendsto_topPhase_actRight_pow_div (σ : BridgelandPreStability D)
    (g : Complex.UniversalCoverGL2Pos) (E : D) (hE : ¬ IsZero E) :
    Tendsto (fun n : ℕ ↦ (σ.actRight (g ^ n)).slicing.topPhase E hE / (n : ℝ)) atTop
      (𝓝 (-g.translationNumber)) := by
  rw [← Complex.UniversalCoverGL2Pos.translationNumber_inv]
  refine (σ.slicing.tendsto_topPhase_pow_smul_div g⁻¹ E hE).congr fun n ↦ ?_
  rw [actRight_def, smul_slicing, inv_pow]

/-- Asymptotic growth of minimal Harder–Narasimhan phases along Bridgeland's right action:
`((σ.actRight (g ^ n)).slicing.botPhase E hE) / n → -g.translationNumber`. -/
theorem tendsto_botPhase_actRight_pow_div (σ : BridgelandPreStability D)
    (g : Complex.UniversalCoverGL2Pos) (E : D) (hE : ¬ IsZero E) :
    Tendsto (fun n : ℕ ↦ (σ.actRight (g ^ n)).slicing.botPhase E hE / (n : ℝ)) atTop
      (𝓝 (-g.translationNumber)) := by
  rw [← Complex.UniversalCoverGL2Pos.translationNumber_inv]
  refine (σ.slicing.tendsto_botPhase_pow_smul_div g⁻¹ E hE).congr fun n ↦ ?_
  rw [actRight_def, smul_slicing, inv_pow]

end BridgelandPreStability

end SlicingPhaseGrowth

end CategoryTheory.Triangulated
