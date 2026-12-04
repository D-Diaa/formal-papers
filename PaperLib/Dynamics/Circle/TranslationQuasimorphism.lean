module

public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism

/-!
# Poincaré Translation Number as a Homogeneous Quasimorphism

The Poincaré translation number $\tau$ on the group `Units CircleDeg1Lift` of bijective monotone
degree-one lifts of orientation-preserving circle homeomorphisms, studied as a homogeneous
quasimorphism and through the central extension
$$0 \longrightarrow \mathbb{Z} \longrightarrow \mathrm{Homeo}^+_{\mathbb{Z}}(\mathbb{R})
  \longrightarrow \mathrm{Homeo}^+(\mathbb{S}^1) \longrightarrow 1.$$

## Main declarations

- `CircleDeg1Lift.evalZero`, `CircleDeg1Lift.abs_mul_evalZero_sub_le_one`,
  `CircleDeg1Lift.isQuasimorphismWith_evalZero`: evaluation at $0$ as a $1$-quasimorphism on
  `Units CircleDeg1Lift`.
- `CircleDeg1Lift.unitTranslationNumber`, `CircleDeg1Lift.homogenizeQuasimorphism_evalZero`,
  `CircleDeg1Lift.isHomogeneousQuasimorphism_translationNumber`,
  `CircleDeg1Lift.abs_translationNumber_mul_sub_le_one`,
  `CircleDeg1Lift.quasimorphismDefect_unitTranslationNumber`: the Poincaré translation number as
  the homogenization of `evalZero` and a homogeneous quasimorphism of exact defect $1$, witnessed by
  a concrete piecewise-linear non-homomorphism pair.
- `CircleDeg1Lift.tendsto_iterate_div_translationNumber`,
  `CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int`,
  `CircleDeg1Lift.unitTranslationNumber_eq_int_iff`: asymptotic orbit growth $f^{[n]}(x) / n \to
  \tau(f)$ and fixed-point evaluation for integer translation numbers.
- `CircleDeg1Lift.intShiftHom`, `CircleDeg1Lift.toUnitAddCircleHomeo`,
  `CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom`,
  `CircleDeg1Lift.mem_range_toUnitAddCircleHomeo_iff`,
  `CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo`: the central extension
  $0 \to \mathbb{Z} \to \mathrm{Units}\;\mathrm{CircleDeg1Lift} \to \mathrm{Homeo}^+(\mathbb{S}^1)
  \to 1$ and compatibility with `Dynamics.circleRotationNumber`.
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace CircleDeg1Lift

section EvaluationAndHomogenization

/-- Asymptotic orbit growth without basepoint subtraction: `f^[n] x / n → f.translationNumber`
for every `f : CircleDeg1Lift` and `x : ℝ`. -/
theorem tendsto_iterate_div_translationNumber (f : CircleDeg1Lift) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (f^[n] x) / (n : ℝ)) atTop (𝓝 f.translationNumber) := by
  have h0 : Tendsto (fun n : ℕ ↦ x / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := x)).div_atTop tendsto_natCast_atTop_atTop
  have hsum := (f.tendsto_translationNumber x).add h0
  rw [add_zero] at hsum
  refine hsum.congr' ((eventually_ne_atTop 0).mono fun n _ ↦ ?_)
  rw [f.coe_pow n, sub_div, sub_add_cancel]

/-- Evaluation at `0` on the group `Units CircleDeg1Lift`. -/
def evalZero (f : Units CircleDeg1Lift) : ℝ := (f : CircleDeg1Lift) 0

/-- Definitional unfolding of `CircleDeg1Lift.evalZero`. -/
theorem evalZero_def : evalZero = fun f : Units CircleDeg1Lift ↦ (f : CircleDeg1Lift) 0 := rfl

/-- Pointwise evaluation of `CircleDeg1Lift.evalZero`. -/
@[simp, grind =] theorem evalZero_apply (f : Units CircleDeg1Lift) :
    evalZero f = (f : CircleDeg1Lift) 0 := rfl

/-- Coboundary defect bound for evaluation at `0`: `|(f * g) 0 - f 0 - g 0| ≤ 1`. -/
theorem abs_mul_evalZero_sub_le_one (f g : Units CircleDeg1Lift) :
    |((f * g : Units CircleDeg1Lift) : CircleDeg1Lift) 0 -
      (f : CircleDeg1Lift) 0 - (g : CircleDeg1Lift) 0| ≤ 1 := by
  have hlt := ((f : CircleDeg1Lift).dist_map_map_zero_lt (g : CircleDeg1Lift)).le
  rw [dist_comm, Real.dist_eq, sub_add_eq_sub_sub] at hlt
  exact hlt

/-- Evaluation at `0` is a `1`-quasimorphism on `Units CircleDeg1Lift`. -/
theorem isQuasimorphismWith_evalZero : Group.IsQuasimorphismWith 1 evalZero :=
  ⟨zero_le_one, fun f g ↦ abs_mul_evalZero_sub_le_one f g⟩

/-- Evaluation at `0` is a quasimorphism on `Units CircleDeg1Lift`. -/
theorem isQuasimorphism_evalZero : Group.IsQuasimorphism evalZero :=
  isQuasimorphismWith_evalZero.isQuasimorphism

/-- The Poincaré translation number viewed as a real-valued function on `Units CircleDeg1Lift`. -/
noncomputable def unitTranslationNumber (f : Units CircleDeg1Lift) : ℝ :=
  (f : CircleDeg1Lift).translationNumber

/-- Definitional unfolding of `CircleDeg1Lift.unitTranslationNumber`. -/
theorem unitTranslationNumber_def :
    unitTranslationNumber =
      fun f : Units CircleDeg1Lift ↦ (f : CircleDeg1Lift).translationNumber := rfl

/-- Evaluation of `CircleDeg1Lift.unitTranslationNumber`. -/
@[grind =] theorem unitTranslationNumber_apply (f : Units CircleDeg1Lift) :
    unitTranslationNumber f = (f : CircleDeg1Lift).translationNumber := rfl

/-- Homogenizing `CircleDeg1Lift.evalZero` recovers the Poincaré translation number on
`Units CircleDeg1Lift`. -/
theorem homogenizeQuasimorphism_evalZero :
    Group.homogenizeQuasimorphism evalZero = unitTranslationNumber := by
  ext f
  have h1 := isQuasimorphism_evalZero.tendsto_homogenizeQuasimorphism f
  have h2 : Tendsto (fun n : ℕ ↦ evalZero (f ^ n) / (n : ℝ)) atTop
      (𝓝 (unitTranslationNumber f)) := by
    simpa only [evalZero_apply, Units.val_pow_eq_pow_val, unitTranslationNumber_apply] using
      (f : CircleDeg1Lift).tendsto_translation_number₀
  exact tendsto_nhds_unique h1 h2

/-- The Poincaré translation number is a homogeneous quasimorphism on `Units CircleDeg1Lift`. -/
theorem isHomogeneousQuasimorphism_translationNumber :
    Group.IsHomogeneousQuasimorphism unitTranslationNumber := by
  rw [← homogenizeQuasimorphism_evalZero]
  exact isQuasimorphism_evalZero.isHomogeneousQuasimorphism_homogenizeQuasimorphism

private lemma translationNumber_mul_le_add_one (f g : Units CircleDeg1Lift) :
    ((f * g : Units CircleDeg1Lift) : CircleDeg1Lift).translationNumber ≤
      (f : CircleDeg1Lift).translationNumber + (g : CircleDeg1Lift).translationNumber + 1 := by
  set m : ℤ :=
    ⌊(f : CircleDeg1Lift).translationNumber + (g : CircleDeg1Lift).translationNumber⌋ + 1
  have hm_ge :
      ((f * g : Units CircleDeg1Lift) : CircleDeg1Lift).translationNumber ≤ (m : ℝ) := by
    by_contra! hlt
    have hpt :=
      ((f * g : Units CircleDeg1Lift) : CircleDeg1Lift).lt_map_of_int_lt_translationNumber hlt
    have hle : (translate (Multiplicative.ofAdd (m : ℝ)) : CircleDeg1Lift) *
        (f⁻¹ : Units CircleDeg1Lift) ≤ (g : CircleDeg1Lift) := fun x ↦ by
      have hx := (f⁻¹ : Units CircleDeg1Lift).val.mono (hpt x).le
      have h1 : (f⁻¹ : Units CircleDeg1Lift).val (x + (m : ℝ)) =
          (f⁻¹ : Units CircleDeg1Lift).val x + (m : ℝ) :=
        (f⁻¹ : Units CircleDeg1Lift).val.map_add_int x m
      have h2 : (f⁻¹ : Units CircleDeg1Lift).val (((f * g : Units CircleDeg1Lift) :
          CircleDeg1Lift) x) = (g : CircleDeg1Lift) x := by
        simp [mul_apply]
      rw [mul_apply, translate_apply, add_comm (m : ℝ)]
      linarith
    have hcomm : Commute (translate (Multiplicative.ofAdd (m : ℝ)) : CircleDeg1Lift)
        (f⁻¹ : Units CircleDeg1Lift) := by
      ext x
      simp [mul_apply, translate_apply]
    have htau := translationNumber_mono hle
    rw [translationNumber_mul_of_commute hcomm, translationNumber_translate,
      translationNumber_units_inv] at htau
    have hm_gt : (f : CircleDeg1Lift).translationNumber +
        (g : CircleDeg1Lift).translationNumber < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Int.lt_floor_add_one _
    linarith
  have hm_le : (m : ℝ) ≤ (f : CircleDeg1Lift).translationNumber +
      (g : CircleDeg1Lift).translationNumber + 1 := by
    dsimp only [m]; push_cast; linarith [Int.floor_le
      ((f : CircleDeg1Lift).translationNumber + (g : CircleDeg1Lift).translationNumber)]
  exact hm_ge.trans hm_le

/-- Sharp defect bound for the Poincaré translation number:
`|τ(f * g) - τ(f) - τ(g)| ≤ 1` for all `f, g : Units CircleDeg1Lift`. -/
theorem abs_translationNumber_mul_sub_le_one (f g : Units CircleDeg1Lift) :
    |((f * g : Units CircleDeg1Lift) : CircleDeg1Lift).translationNumber -
      (f : CircleDeg1Lift).translationNumber - (g : CircleDeg1Lift).translationNumber| ≤ 1 := by
  have hup := translationNumber_mul_le_add_one f g
  have hlow := translationNumber_mul_le_add_one g⁻¹ f⁻¹
  rw [← mul_inv_rev, translationNumber_units_inv, translationNumber_units_inv,
    translationNumber_units_inv] at hlow
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The Poincaré translation number is a `1`-quasimorphism on `Units CircleDeg1Lift`. -/
theorem isQuasimorphismWith_translationNumber :
    Group.IsQuasimorphismWith 1 unitTranslationNumber :=
  ⟨zero_le_one, fun f g ↦ abs_translationNumber_mul_sub_le_one f g⟩

/-- Evaluation of `unitTranslationNumber` on a rigid translation `translate (ofAdd r)`. -/
@[simp, grind =] theorem unitTranslationNumber_translate (r : ℝ) :
    unitTranslationNumber (translate (Multiplicative.ofAdd r)) = r :=
  translationNumber_translate r

/-- Fixed-point evaluation for units: if `f x = x + k` for some `x : ℝ` and `k : ℤ`, then
`unitTranslationNumber f = k`. -/
theorem unitTranslationNumber_eq_of_exists_map_eq_add_int {f : Units CircleDeg1Lift} {k : ℤ}
    (h : ∃ x : ℝ, (f : CircleDeg1Lift) x = x + k) : unitTranslationNumber f = k :=
  let ⟨_, hx⟩ := h; (f : CircleDeg1Lift).translationNumber_of_eq_add_int hx

/-- Every unit `f : Units CircleDeg1Lift` is continuous on `ℝ`. -/
theorem continuous_units (f : Units CircleDeg1Lift) : Continuous (f : CircleDeg1Lift) :=
  (f : CircleDeg1Lift).continuous_iff_surjective.mpr (isUnit_iff_bijective.mp f.isUnit).2

/-- Integer translation-number characterization on `Units CircleDeg1Lift`:
`unitTranslationNumber f = k` iff `f x = x + k` for some `x : ℝ`. -/
theorem unitTranslationNumber_eq_int_iff (f : Units CircleDeg1Lift) (k : ℤ) :
    unitTranslationNumber f = k ↔ ∃ x : ℝ, (f : CircleDeg1Lift) x = x + k :=
  (f : CircleDeg1Lift).translationNumber_eq_int_iff (continuous_units f)

end EvaluationAndHomogenization

section ExactDefectWitness

private noncomputable def plDefectFun (x : ℝ) : ℝ :=
  ⌊x⌋ + min (3 * Int.fract x) ((Int.fract x + 2) / 3)

private noncomputable def plDefectInvFun (y : ℝ) : ℝ :=
  ⌊y⌋ + max (Int.fract y / 3) (3 * Int.fract y - 2)

private lemma plDefectFun_fract_mem_Ico (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    min (3 * t) ((t + 2) / 3) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨le_min (by linarith [ht.1]) (by linarith [ht.1]),
    (min_le_right _ _).trans_lt (by linarith [ht.2])⟩

private lemma plDefectInvFun_fract_mem_Ico (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    max (s / 3) (3 * s - 2) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨le_max_of_le_left (by linarith [hs.1]),
    max_lt (by linarith [hs.2]) (by linarith [hs.2])⟩

private lemma monotone_plDefectFun : Monotone plDefectFun := by
  intro x y hxy; dsimp only [plDefectFun]
  rcases eq_or_lt_of_le (Int.floor_mono hxy) with heq | hlt
  · have hfr : Int.fract x ≤ Int.fract y := by
      have hx := Int.fract_add_floor x; have hy := Int.fract_add_floor y
      have hcast : (⌊x⌋ : ℝ) = ⌊y⌋ := congrArg Int.cast heq
      linarith
    rw [heq]; gcongr
  · have hstep : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hx := plDefectFun_fract_mem_Ico (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hy := plDefectFun_fract_mem_Ico (Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    linarith [hx.2, hy.1]

private lemma monotone_plDefectInvFun : Monotone plDefectInvFun := by
  intro x y hxy; dsimp only [plDefectInvFun]
  rcases eq_or_lt_of_le (Int.floor_mono hxy) with heq | hlt
  · have hfr : Int.fract x ≤ Int.fract y := by
      have hx := Int.fract_add_floor x; have hy := Int.fract_add_floor y
      have hcast : (⌊x⌋ : ℝ) = ⌊y⌋ := congrArg Int.cast heq
      linarith
    rw [heq]; gcongr
  · have hstep : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hx :=
      plDefectInvFun_fract_mem_Ico (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hy :=
      plDefectInvFun_fract_mem_Ico (Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    linarith [hx.2, hy.1]

private lemma plDefectFun_add_one (x : ℝ) : plDefectFun (x + 1) = plDefectFun x + 1 := by
  dsimp only [plDefectFun]
  rw [show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast; ring

private lemma plDefectInvFun_add_one (y : ℝ) : plDefectInvFun (y + 1) = plDefectInvFun y + 1 := by
  dsimp only [plDefectInvFun]
  rw [show y + 1 = y + ((1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast; ring

private lemma plDefectInvFun_plDefectFun (x : ℝ) : plDefectInvFun (plDefectFun x) = x := by
  set t := Int.fract x
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hu : min (3 * t) ((t + 2) / 3) ∈ Set.Ico (0 : ℝ) 1 := plDefectFun_fract_mem_Ico t ht
  dsimp only [plDefectInvFun, plDefectFun]
  rw [add_comm (⌊x⌋ : ℝ), Int.floor_add_intCast, Int.fract_add_intCast,
    Int.floor_eq_zero_iff.mpr hu, Int.fract_eq_self.mpr hu, zero_add]
  have hback : max (min (3 * t) ((t + 2) / 3) / 3) (3 * min (3 * t) ((t + 2) / 3) - 2) = t := by
    by_cases h : t ≤ 1 / 4
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [hback, add_comm]; exact Int.fract_add_floor x

private lemma plDefectFun_plDefectInvFun (y : ℝ) : plDefectFun (plDefectInvFun y) = y := by
  set s := Int.fract y
  have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have hu : max (s / 3) (3 * s - 2) ∈ Set.Ico (0 : ℝ) 1 := plDefectInvFun_fract_mem_Ico s hs
  dsimp only [plDefectFun, plDefectInvFun]
  rw [add_comm (⌊y⌋ : ℝ), Int.floor_add_intCast, Int.fract_add_intCast,
    Int.floor_eq_zero_iff.mpr hu, Int.fract_eq_self.mpr hu, zero_add]
  have hback : min (3 * max (s / 3) (3 * s - 2)) ((max (s / 3) (3 * s - 2) + 2) / 3) = s := by
    by_cases h : s ≤ 3 / 4
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  rw [hback, add_comm]; exact Int.fract_add_floor y

private noncomputable def plDefectUnit : Units CircleDeg1Lift where
  val := ⟨⟨plDefectFun, monotone_plDefectFun⟩, plDefectFun_add_one⟩
  inv := ⟨⟨plDefectInvFun, monotone_plDefectInvFun⟩, plDefectInvFun_add_one⟩
  val_inv := CircleDeg1Lift.ext plDefectFun_plDefectInvFun
  inv_val := CircleDeg1Lift.ext plDefectInvFun_plDefectFun

private lemma plDefectUnit_apply (x : ℝ) :
    (plDefectUnit : CircleDeg1Lift) x = plDefectFun x := rfl

/-- Non-homomorphism witness on `Units CircleDeg1Lift`: there exist `f, g` with
`unitTranslationNumber f = 0`, `unitTranslationNumber g = 0`, and
`unitTranslationNumber (f * g) = 1`. -/
theorem exists_unitTranslationNumber_mul_ne_add :
    ∃ f g : Units CircleDeg1Lift,
      unitTranslationNumber f = 0 ∧ unitTranslationNumber g = 0 ∧
        unitTranslationNumber (f * g) = 1 := by
  let g : Units CircleDeg1Lift := plDefectUnit
  let t : Units CircleDeg1Lift := translate (Multiplicative.ofAdd (1 / 2 : ℝ))
  let f : Units CircleDeg1Lift := t * g * t⁻¹
  have hg0 : (g : CircleDeg1Lift) 0 = 0 + (0 : ℤ) := by
    rw [plDefectUnit_apply, plDefectFun]; norm_num
  have htau_g : unitTranslationNumber g = 0 := by
    simpa using unitTranslationNumber_eq_of_exists_map_eq_add_int (f := g) (k := 0) ⟨0, hg0⟩
  have htau_f : unitTranslationNumber f = 0 := by
    rw [unitTranslationNumber_apply, Units.val_mul, Units.val_mul,
      translationNumber_conj_eq t (g : CircleDeg1Lift)]
    exact htau_g
  have hg_quarter : (g : CircleDeg1Lift) (1 / 4) = 3 / 4 := by
    rw [plDefectUnit_apply, plDefectFun]
    have hfl : ⌊(1 / 4 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    have hfr : Int.fract (1 / 4 : ℝ) = 1 / 4 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl, hfr]; norm_num
  have hfg_quarter : ((f * g : Units CircleDeg1Lift) : CircleDeg1Lift) (1 / 4) =
      1 / 4 + (1 : ℤ) := by
    change (t : CircleDeg1Lift) ((g : CircleDeg1Lift) ((t⁻¹ : Units CircleDeg1Lift).val
      ((g : CircleDeg1Lift) (1 / 4)))) = 1 / 4 + (1 : ℤ)
    rw [hg_quarter]
    have hinv : (t⁻¹ : Units CircleDeg1Lift).val (3 / 4) = 1 / 4 := by
      change (translate (Multiplicative.ofAdd (1 / 2 : ℝ)))⁻¹ (3 / 4) = 1 / 4
      rw [translate_inv_apply]; norm_num
    rw [hinv, hg_quarter]
    change (translate (Multiplicative.ofAdd (1 / 2 : ℝ))) (3 / 4) = 1 / 4 + (1 : ℤ)
    rw [translate_apply]; norm_num
  have htau_fg : unitTranslationNumber (f * g) = 1 := by
    simpa using unitTranslationNumber_eq_of_exists_map_eq_add_int (f := f * g) (k := 1)
      ⟨1 / 4, hfg_quarter⟩
  exact ⟨f, g, htau_f, htau_g, htau_fg⟩

/-- The exact quasimorphism defect of the Poincaré translation number on `Units CircleDeg1Lift`
equals `1`. -/
theorem quasimorphismDefect_unitTranslationNumber :
    Group.quasimorphismDefect unitTranslationNumber = 1 := by
  have hle : Group.quasimorphismDefect unitTranslationNumber ≤ 1 :=
    (isHomogeneousQuasimorphism_translationNumber.1.quasimorphismDefect_le_iff zero_le_one).mpr
      isQuasimorphismWith_translationNumber
  obtain ⟨f, g, hf, hg, hfg⟩ := exists_unitTranslationNumber_mul_ne_add
  have hge : 1 ≤ Group.quasimorphismDefect unitTranslationNumber := by
    have h := isHomogeneousQuasimorphism_translationNumber.1.abs_map_mul_sub_le f g
    rw [hfg, hf, hg] at h; norm_num at h; exact h
  exact le_antisymm hle hge

end ExactDefectWitness

section CentralExtension

/-- The canonical central embedding `ℤ → Units CircleDeg1Lift` sending `k` to translation by
`k`. -/
def intShiftHom : Multiplicative ℤ →* Units CircleDeg1Lift :=
  translate.comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ))

/-- Definitional unfolding of `CircleDeg1Lift.intShiftHom`. -/
theorem intShiftHom_def :
    intShiftHom = translate.comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)) := rfl

/-- Evaluation of `CircleDeg1Lift.intShiftHom` on `Multiplicative.ofAdd k`. -/
@[simp, grind =] theorem intShiftHom_ofAdd (k : ℤ) :
    intShiftHom (Multiplicative.ofAdd k) = translate (Multiplicative.ofAdd (k : ℝ)) := rfl

/-- Pointwise evaluation of `CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd k)` on `ℝ`. -/
@[grind =] theorem intShiftHom_apply (k : ℤ) (x : ℝ) :
    (intShiftHom (Multiplicative.ofAdd k) : CircleDeg1Lift) x = (k : ℝ) + x := rfl

/-- `CircleDeg1Lift.intShiftHom` is injective. -/
theorem injective_intShiftHom : Function.Injective intShiftHom := by
  intro a b hab
  have h0 := congr_arg (fun f : Units CircleDeg1Lift ↦ (f : CircleDeg1Lift) 0) hab
  change ((Multiplicative.toAdd a : ℤ) : ℝ) + 0 =
    ((Multiplicative.toAdd b : ℤ) : ℝ) + 0 at h0
  have hint : Multiplicative.toAdd a = Multiplicative.toAdd b := by
    exact_mod_cast (by linarith : ((Multiplicative.toAdd a : ℤ) : ℝ) =
      ((Multiplicative.toAdd b : ℤ) : ℝ))
  exact Multiplicative.toAdd.injective hint

/-- Every integer shift lies in the center of `Units CircleDeg1Lift`. -/
theorem intShiftHom_mem_center (k : Multiplicative ℤ) :
    intShiftHom k ∈ Subgroup.center (Units CircleDeg1Lift) := by
  rw [Subgroup.mem_center_iff]
  intro f; apply Units.ext; ext x
  simp [mul_apply, intShiftHom_def, translate_apply]

/-- Evaluation of `unitTranslationNumber` on integer shifts `intShiftHom (ofAdd k)`. -/
@[grind =] theorem unitTranslationNumber_intShiftHom (k : ℤ) :
    unitTranslationNumber (intShiftHom (Multiplicative.ofAdd k)) = k :=
  translationNumber_translate (k : ℝ)

/-- Canonical group homomorphism `Units CircleDeg1Lift →* (UnitAddCircle ≃ₜ UnitAddCircle)`
descending each bijective monotone degree-one lift to an orientation-preserving homeomorphism of
`UnitAddCircle`. -/
noncomputable def toUnitAddCircleHomeo :
    Units CircleDeg1Lift →* (UnitAddCircle ≃ₜ UnitAddCircle) where
  toFun f := (f : CircleDeg1Lift).toHomeomorphOfBijective (isUnit_iff_bijective.mp f.isUnit)
  map_one' := by ext z; change (1 : CircleDeg1Lift).toCircle z = z; simp
  map_mul' f g := by
    ext z
    change ((f * g : Units CircleDeg1Lift) : CircleDeg1Lift).toCircle z =
      (f : CircleDeg1Lift).toCircle ((g : CircleDeg1Lift).toCircle z)
    simp

/-- Definitional unfolding of `CircleDeg1Lift.toUnitAddCircleHomeo`. -/
theorem toUnitAddCircleHomeo_def (f : Units CircleDeg1Lift) :
    toUnitAddCircleHomeo f =
      (f : CircleDeg1Lift).toHomeomorphOfBijective (isUnit_iff_bijective.mp f.isUnit) := rfl

/-- Underlying function of `toUnitAddCircleHomeo f` is `(f : CircleDeg1Lift).toCircle`. -/
@[simp, grind =] theorem coe_toUnitAddCircleHomeo (f : Units CircleDeg1Lift) :
    ⇑(toUnitAddCircleHomeo f) = (f : CircleDeg1Lift).toCircle := rfl

/-- Evaluation of `toUnitAddCircleHomeo f` on a real representative in `UnitAddCircle`. -/
@[grind =] theorem toUnitAddCircleHomeo_coe (f : Units CircleDeg1Lift) (x : ℝ) :
    toUnitAddCircleHomeo f (x : UnitAddCircle) = ((f : CircleDeg1Lift) x : UnitAddCircle) := rfl

/-- Every circle homeomorphism in the image of `toUnitAddCircleHomeo` is orientation-preserving. -/
theorem isOrientationPreservingCircleHomeo_toUnitAddCircleHomeo (f : Units CircleDeg1Lift) :
    Dynamics.IsOrientationPreservingCircleHomeo (toUnitAddCircleHomeo f) :=
  (f : CircleDeg1Lift).isOrientationPreservingCircleHomeo_toCircle
    (isUnit_iff_bijective.mp f.isUnit)

/-- The range of `toUnitAddCircleHomeo` consists precisely of orientation-preserving circle
homeomorphisms on `UnitAddCircle`. -/
theorem mem_range_toUnitAddCircleHomeo_iff (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ MonoidHom.range toUnitAddCircleHomeo ↔
      Dynamics.IsOrientationPreservingCircleHomeo h := by
  constructor
  · rintro ⟨f, rfl⟩; exact isOrientationPreservingCircleHomeo_toUnitAddCircleHomeo f
  · intro hh
    obtain ⟨F, hbij, hto⟩ :=
      (Dynamics.isOrientationPreservingCircleHomeo_iff_exists_bijective h).mp hh
    obtain ⟨u, hu⟩ := isUnit_iff_bijective.mpr hbij
    refine ⟨u, ?_⟩
    ext z; rw [coe_toUnitAddCircleHomeo, hu]; exact congr_fun hto z

/-- Exactness at `Units CircleDeg1Lift`: `toUnitAddCircleHomeo f = 1` iff `f` is an integer
translation `intShiftHom (Multiplicative.ofAdd k)`. -/
theorem toUnitAddCircleHomeo_eq_one_iff (f : Units CircleDeg1Lift) :
    toUnitAddCircleHomeo f = 1 ↔ ∃ k : ℤ, f = intShiftHom (Multiplicative.ofAdd k) := by
  constructor
  · intro hf
    have hproj : ∀ x : ℝ, (((f : CircleDeg1Lift) x - x : ℝ) : UnitAddCircle) = 0 :=
      fun x ↦ by
        rw [AddCircle.coe_sub, sub_eq_zero, ← toUnitAddCircleHomeo_coe, hf, Homeomorph.one_apply]
    obtain ⟨k, hk⟩ := exists_int_of_continuous_of_forall_mem_zmultiples
      ((continuous_units f).sub continuous_id) hproj
    refine ⟨k, Units.ext (CircleDeg1Lift.ext fun x ↦ ?_)⟩
    have hkx : (f : CircleDeg1Lift) x - x = (k : ℝ) := hk x
    rw [intShiftHom_apply]; linarith
  · rintro ⟨k, rfl⟩
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [toUnitAddCircleHomeo_coe, intShiftHom_apply, Homeomorph.one_apply]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((k : ℝ) + x) x).mpr ⟨k, by ring⟩

/-- Kernel-range exactness of the central extension
`0 → ℤ → Units CircleDeg1Lift → Homeo⁺(S¹) → 1`. -/
theorem ker_toUnitAddCircleHomeo_eq_range_intShiftHom :
    MonoidHom.ker toUnitAddCircleHomeo = MonoidHom.range intShiftHom := by
  ext f
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, toUnitAddCircleHomeo_eq_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, hk.symm⟩,
    fun ⟨a, ha⟩ ↦ ⟨Multiplicative.toAdd a, ha.symm⟩⟩

/-- Compatibility between the Poincaré rotation number on `UnitAddCircle` and the Poincaré
translation number on `Units CircleDeg1Lift`. -/
theorem circleRotationNumber_toUnitAddCircleHomeo (f : Units CircleDeg1Lift) :
    Dynamics.circleRotationNumber (toUnitAddCircleHomeo f) =
      Int.fract (unitTranslationNumber f) := by
  rw [coe_toUnitAddCircleHomeo, unitTranslationNumber_apply]
  exact (f : CircleDeg1Lift).circleRotationNumber_toCircle (isUnit_iff_bijective.mp f.isUnit)

end CentralExtension

end CircleDeg1Lift
