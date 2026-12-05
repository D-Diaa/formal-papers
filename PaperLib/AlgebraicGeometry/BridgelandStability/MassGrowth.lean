module

public import PaperLib.AlgebraicGeometry.BridgelandStability.SupportWallCrossing
public import PaperLib.CategoryTheory.Triangulated.Complexity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Bridgeland Mass, Semistable Charge Floors, and Ikeda's Mass–Complexity Bound

This module develops the $t$-weighted Bridgeland mass $m_{\sigma, t}(E)$ on pretriangulated and
triangulated categories, semistable charge floors (including their automatic derivation from the
support property over a discrete charge lattice), distinguished-triangle subadditivity (Ikeda's
triangle inequality via the integral representation of the heart profile), biproduct additivity,
and Ikeda's mass–complexity comparison inequality.

## Main declarations

- `CategoryTheory.Triangulated.BridgelandPreStability.weightedMass`, `weightedMass_def`,
  `weightedMass_zero_param`, `weightedMass_nonneg`, `weightedMass_eq_zero_iff`,
  `weightedMass_pos_iff`, `weightedMass_eq_sum_tower`, `weightedMass_congr`,
  `weightedMass_shift`, `weightedMass_of_slice`: $t$-weighted Bridgeland mass and its basic API.
- `CategoryTheory.Triangulated.BridgelandPreStability.HasSemistableChargeFloor`,
  `hasSemistableChargeFloor_def`, `hasSemistableChargeFloor_iff`,
  `HasSupportProperty.hasSemistableChargeFloor_of_norm_lowerBound`,
  `HasSupportProperty.hasSemistableChargeFloor_of_discreteSubgroup`,
  `BridgelandStabilitySpace.hasSemistableChargeFloor_of_discreteSubgroup`: uniform lower bounds on
  semistable central charge magnitudes and their derivation from the support property.
- `weightedMass_le_mass_mul_exp_topPhase`, `weightedMass_le_mass_mul_exp_botPhase`,
  `mul_exp_topPhase_le_weightedMass`, `mul_exp_botPhase_le_weightedMass`: extremal-phase mass
  envelopes.
- `weightedMass_triangle_le`, `weightedMass_biprod`, `weightedMass_le_biprod_left`,
  `weightedMass_le_complexity_mul`: distinguished-triangle subadditivity, biproduct additivity,
  and Ikeda's mass–complexity inequality.
- `hasSemistableChargeFloor_boundedDerivedRatPreStability`,
  `weightedMass_boundedDerivedRatLineObj_shift`: concrete `[Nontrivial]` witnesses on
  `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace CategoryTheory.Triangulated
open Category Limits Preadditive Pretriangulated ZeroObject

universe u_k w v u

/-! ### `t`-weighted Bridgeland mass and semistable charge floors -/

section WeightedMassCore
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]

private noncomputable def singleTowerMG {slice : ℝ → ObjectProperty D} {E : D} {φ : ℝ}
    (hφ : slice φ E) (hE : ¬ IsZero E) : HarderNarasimhanTower slice E :=
  { length := 1, obj := fun i ↦ if i.1 = 0 then 0 else E, grade := fun _ ↦ E, phase := fun _ ↦ φ,
    isZero_zero := Limits.isZero_zero D, isoLast := Iso.refl E, grade_mem := fun _ ↦ hφ,
    phase_strictAnti := fun _ _ hij ↦ by omega, not_isZero_grade := fun _ ↦ hE, mor₁ := fun _ ↦ 0,
    mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E, mor₃ := fun _ ↦ 0,
    distinguished := fun ⟨0, _⟩ ↦ contractible_distinguished₁ E }

private noncomputable def shiftTowerMG (P : Slicing D) {E : D}
    (T : HarderNarasimhanTower P.slice E) (n : ℤ) : HarderNarasimhanTower P.slice (E⟦n⟧) :=
  { length := T.length, obj := fun i ↦ (T.obj i)⟦n⟧, grade := fun i ↦ (T.grade i)⟦n⟧,
    phase := fun i ↦ T.phase i + n,
    isZero_zero := (CategoryTheory.shiftFunctor D n).map_isZero T.isZero_zero,
    isoLast := (CategoryTheory.shiftFunctor D n).mapIso T.isoLast,
    phase_strictAnti := fun _ _ hij ↦ by dsimp; linarith [T.phase_strictAnti hij],
    grade_mem := fun i ↦ (P.slice_shift n (T.phase i) (T.grade i)).mpr (T.grade_mem i),
    not_isZero_grade := fun i hZ ↦ T.not_isZero_grade i
      (((CategoryTheory.shiftFunctor D (-n)).map_isZero hZ).of_iso
        ((shiftEquiv D n).unitIso.app (T.grade i))),
    mor₁ := fun i ↦ n.negOnePow • (T.mor₁ i)⟦n⟧', mor₂ := fun i ↦ n.negOnePow • (T.mor₂ i)⟦n⟧',
    mor₃ := fun i ↦
      n.negOnePow • (T.mor₃ i)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (T.obj i.castSucc),
    distinguished := fun i ↦ Triangle.shift_distinguished _ (T.distinguished i) n }

private def prefixTowerMG {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (k : ℕ) (hk : k ≤ T.length) :
    HarderNarasimhanTower slice (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) :=
  { length := k, obj := fun j ↦ T.obj (Fin.castLE (Nat.succ_le_succ hk) j),
    grade := fun j ↦ T.grade (Fin.castLE hk j), phase := fun j ↦ T.phase (Fin.castLE hk j),
    isZero_zero := T.isZero_zero, isoLast := Iso.refl _,
    phase_strictAnti := fun _ _ hij ↦ T.phase_strictAnti (Fin.mk_lt_mk.mpr hij),
    grade_mem := fun j ↦ T.grade_mem (Fin.castLE hk j),
    not_isZero_grade := fun j ↦ T.not_isZero_grade (Fin.castLE hk j),
    mor₁ := fun j ↦ T.mor₁ (Fin.castLE hk j), mor₂ := fun j ↦ T.mor₂ (Fin.castLE hk j),
    mor₃ := fun j ↦ T.mor₃ (Fin.castLE hk j),
    distinguished := fun j ↦ T.distinguished (Fin.castLE hk j) }

namespace BridgelandPreStability

/-- The $t$-weighted Bridgeland mass
`σ.weightedMass E t = ∑ i, ‖σ.charge [A_i]‖ * Real.exp (φ_i * t)` of `E : D`. -/
noncomputable def weightedMass (σ : BridgelandPreStability D) (E : D) (t : ℝ) : ℝ :=
  let T := (σ.slicing.exists_harderNarasimhan E).some
  ∑ i : Fin T.length, ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t)

/-- Definitional unfolding of `BridgelandPreStability.weightedMass`. -/
theorem weightedMass_def (σ : BridgelandPreStability D) (E : D) (t : ℝ) :
    σ.weightedMass E t = let T := (σ.slicing.exists_harderNarasimhan E).some
      ∑ i : Fin T.length,
        ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t) := rfl

/-- At `t = 0`, `σ.weightedMass E 0` reduces to Bridgeland's mass `σ.mass E`. -/
@[simp, grind =] theorem weightedMass_zero_param (σ : BridgelandPreStability D) (E : D) :
    σ.weightedMass E 0 = σ.mass E := by simp [weightedMass_def, mass_def]

private lemma norm_charge_pos_of_slice' (σ : BridgelandPreStability D) {φ : ℝ} {E : D}
    (hslice : σ.slicing.slice φ E) (hE : ¬ IsZero E) :
    0 < ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ := by
  obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hE
  have harg : (Real.pi : ℂ) * (φ : ℂ) * Complex.I = ((Real.pi * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simpa [hZ, harg, abs_of_pos hm] using hm

/-- `σ.weightedMass E t` is always nonnegative. -/
theorem weightedMass_nonneg (σ : BridgelandPreStability D) (E : D) (t : ℝ) :
    0 ≤ σ.weightedMass E t :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- `σ.weightedMass E t = 0` if and only if `E` is a zero object. -/
@[simp, grind =] theorem weightedMass_eq_zero_iff (σ : BridgelandPreStability D) {E : D} (t : ℝ) :
    σ.weightedMass E t = 0 ↔ IsZero E := by
  rw [weightedMass_def]
  let T := (σ.slicing.exists_harderNarasimhan E).some
  change (∑ i : Fin T.length,
    ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t)) = 0 ↔ IsZero E
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  refine ⟨fun h0 ↦ by_contra fun hE ↦ ?_, fun hE i _ ↦
    (((σ.slicing.tower_length_pos_iff T).mp (Nat.zero_lt_of_lt i.2)) hE).elim⟩
  have hm : 0 < T.length := (σ.slicing.tower_length_pos_iff T).mpr hE
  exact (mul_pos (σ.norm_charge_pos_of_slice' (T.grade_mem ⟨0, hm⟩) (T.not_isZero_grade ⟨0, hm⟩))
    (Real.exp_pos _)).ne' (h0 ⟨0, hm⟩ (Finset.mem_univ _))

/-- `0 < σ.weightedMass E t` if and only if `E` is nonzero. -/
theorem weightedMass_pos_iff (σ : BridgelandPreStability D) {E : D} (t : ℝ) :
    0 < σ.weightedMass E t ↔ ¬ IsZero E :=
  (σ.weightedMass_nonneg E t).lt_iff_ne.trans
    (not_iff_not.mpr (eq_comm.trans (σ.weightedMass_eq_zero_iff t)))

/-- A pre-stability condition `σ` has a *semistable charge floor* if there is a uniform constant
`c > 0` with `c ≤ ‖σ.charge [A]‖` for every nonzero `σ`-semistable object `A`. -/
def HasSemistableChargeFloor (σ : BridgelandPreStability D) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℝ) ⦃A : D⦄, σ.slicing.slice φ A → ¬ IsZero A →
    c ≤ ‖σ.charge (TauCeti.TriangulatedK0.of A)‖

/-- Definitional unfolding of `BridgelandPreStability.HasSemistableChargeFloor`. -/
theorem hasSemistableChargeFloor_def (σ : BridgelandPreStability D) :
    σ.HasSemistableChargeFloor = (∃ c : ℝ, 0 < c ∧ ∀ (φ : ℝ) ⦃A : D⦄, σ.slicing.slice φ A →
      ¬ IsZero A → c ≤ ‖σ.charge (TauCeti.TriangulatedK0.of A)‖) := rfl

/-- Characterization of `BridgelandPreStability.HasSemistableChargeFloor`. -/
@[grind =] theorem hasSemistableChargeFloor_iff {σ : BridgelandPreStability D} :
    σ.HasSemistableChargeFloor ↔ ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℝ) ⦃A : D⦄, σ.slicing.slice φ A →
      ¬ IsZero A → c ≤ ‖σ.charge (TauCeti.TriangulatedK0.of A)‖ := Iff.rfl

/-- If `σ` has the support property with respect to `v : K₀(D) →+ V` and nonzero semistable classes
have norm bounded below by `δ > 0`, then `σ` has a semistable charge floor `δ / C`. -/
theorem HasSupportProperty.hasSemistableChargeFloor_of_norm_lowerBound
    {σ : BridgelandPreStability D} {V : Type*} [SeminormedAddCommGroup V]
    {v : TauCeti.TriangulatedK0 D →+ V} (hsupp : σ.HasSupportProperty v) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ (φ : ℝ) ⦃A : D⦄, σ.slicing.slice φ A → ¬ IsZero A →
      δ ≤ ‖v (TauCeti.TriangulatedK0.of A)‖) : σ.HasSemistableChargeFloor := by
  obtain ⟨C, hC, hbound⟩ := BridgelandPreStability.hasSupportProperty_iff.mp hsupp
  exact ⟨δ / C, div_pos hδ hC, fun φ A hslice hA ↦
    (div_le_iff₀' hC).mpr ((hlow φ hslice hA).trans (hbound φ hslice hA))⟩

/-- Discrete lattice bridge: if `σ` satisfies `HasSupportProperty v`, `σ.charge` factors through
`v` on its kernel (`v x = 0 → σ.charge x = 0`), and `v` maps into a discrete additive subgroup
`Γ : AddSubgroup V` of a normed group `V`, then `σ` automatically has a semistable charge floor. -/
theorem HasSupportProperty.hasSemistableChargeFloor_of_discreteSubgroup
    {σ : BridgelandPreStability D} {V : Type*} [NormedAddCommGroup V]
    {v : TauCeti.TriangulatedK0 D →+ V} (hsupp : σ.HasSupportProperty v)
    (hker : ∀ x : TauCeti.TriangulatedK0 D, v x = 0 → σ.charge x = 0)
    (Γ : AddSubgroup V) [DiscreteTopology Γ] (hv : ∀ x, v x ∈ Γ) :
    σ.HasSemistableChargeFloor := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({(0 : Γ)} : Set Γ)) 0 rfl
  refine hsupp.hasSemistableChargeFloor_of_norm_lowerBound hδ fun φ A hslice hA ↦ ?_
  by_contra hlt; push Not at hlt
  have hmem : (⟨v (TauCeti.TriangulatedK0.of A), hv _⟩ : Γ) ∈ Metric.ball (0 : Γ) δ := by
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right] using hlt
  exact (σ.norm_charge_pos_of_slice' hslice hA).ne'
    (by rw [hker _ (congrArg Subtype.val (hball hmem)), norm_zero])

/-- Upper bound for `0 ≤ t`: `σ.weightedMass E t ≤ σ.mass E * Real.exp (φ⁺(E) * t)`. -/
theorem weightedMass_le_mass_mul_exp_topPhase (σ : BridgelandPreStability D) {E : D}
    (hE : ¬ IsZero E) {t : ℝ} (ht : 0 ≤ t) :
    σ.weightedMass E t ≤ σ.mass E * Real.exp (σ.slicing.topPhase E hE * t) := by
  rw [weightedMass_def, mass_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right ((σ.slicing.exists_harderNarasimhan E).some.phase_strictAnti.antitone
      (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) ht) (norm_nonneg _)

/-- Upper bound for `t ≤ 0`: `σ.weightedMass E t ≤ σ.mass E * Real.exp (φ⁻(E) * t)`. -/
theorem weightedMass_le_mass_mul_exp_botPhase (σ : BridgelandPreStability D) {E : D}
    (hE : ¬ IsZero E) {t : ℝ} (ht : t ≤ 0) :
    σ.weightedMass E t ≤ σ.mass E * Real.exp (σ.slicing.botPhase E hE * t) := by
  rw [weightedMass_def, mass_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonpos_right ((σ.slicing.exists_harderNarasimhan E).some.phase_strictAnti.antitone
      (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))) ht) (norm_nonneg _)

/-- Lower bound from the top Harder–Narasimhan factor for every `t : ℝ`. -/
theorem mul_exp_topPhase_le_weightedMass (σ : BridgelandPreStability D) {c : ℝ}
    (hc : ∀ (φ : ℝ) ⦃A : D⦄, σ.slicing.slice φ A → ¬ IsZero A →
      c ≤ ‖σ.charge (TauCeti.TriangulatedK0.of A)‖) {E : D} (hE : ¬ IsZero E) (t : ℝ) :
    c * Real.exp (σ.slicing.topPhase E hE * t) ≤ σ.weightedMass E t := by
  rw [weightedMass_def]; let T := (σ.slicing.exists_harderNarasimhan E).some
  let i₀ : Fin T.length := ⟨0, (σ.slicing.tower_length_pos_iff T).mpr hE⟩
  refine (mul_le_mul_of_nonneg_right (hc _ (T.grade_mem i₀) (T.not_isZero_grade i₀))
    (Real.exp_pos _).le).trans ?_
  exact Finset.single_le_sum (f := fun i : Fin T.length ↦
    ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t))
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ i₀)

/-- Lower bound from the bottom Harder–Narasimhan factor for every `t : ℝ`. -/
theorem mul_exp_botPhase_le_weightedMass (σ : BridgelandPreStability D) {c : ℝ}
    (hc : ∀ (φ : ℝ) ⦃A : D⦄, σ.slicing.slice φ A → ¬ IsZero A →
      c ≤ ‖σ.charge (TauCeti.TriangulatedK0.of A)‖) {E : D} (hE : ¬ IsZero E) (t : ℝ) :
    c * Real.exp (σ.slicing.botPhase E hE * t) ≤ σ.weightedMass E t := by
  rw [weightedMass_def]; let T := (σ.slicing.exists_harderNarasimhan E).some
  have hm : 0 < T.length := (σ.slicing.tower_length_pos_iff T).mpr hE
  let i₁ : Fin T.length := ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
  refine (mul_le_mul_of_nonneg_right (hc _ (T.grade_mem i₁) (T.not_isZero_grade i₁))
    (Real.exp_pos _).le).trans ?_
  exact Finset.single_le_sum (f := fun i : Fin T.length ↦
    ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t))
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ i₁)

section TriangulatedWeightedMass
variable [IsTriangulated D]
/-- Intrinsic tower independence: every Harder–Narasimhan tower of `E` computes
`σ.weightedMass E t`. -/
theorem weightedMass_eq_sum_tower (σ : BridgelandPreStability D) {E : D}
    (T : HarderNarasimhanTower σ.slicing.slice E) (t : ℝ) :
    σ.weightedMass E t =
      ∑ i : Fin T.length,
        ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t) := by
  rw [weightedMass_def]; let T₀ := (σ.slicing.exists_harderNarasimhan E).some
  have hlen : T₀.length = T.length := σ.slicing.tower_length_eq T₀ T
  refine Finset.sum_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (Fin.cast_injective hlen) h)
    (fun j _ ↦ ⟨j.cast hlen.symm, Finset.mem_univ _, by simp⟩) fun i _ ↦ ?_
  obtain ⟨e⟩ := σ.slicing.tower_grade_nonempty_iso T₀ T i
  rw [TauCeti.TriangulatedK0.of_congr e, σ.slicing.tower_phase_eq T₀ T i]

/-- Isomorphic objects have equal $t$-weighted Bridgeland mass. -/
theorem weightedMass_congr (σ : BridgelandPreStability D) {E E' : D} (e : E ≅ E') (t : ℝ) :
    σ.weightedMass E t = σ.weightedMass E' t := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  exact (σ.weightedMass_eq_sum_tower T t).trans
    (σ.weightedMass_eq_sum_tower { T with isoLast := T.isoLast ≪≫ e } t).symm

/-- Shift equivariance: `σ.weightedMass (E⟦k⟧) t = Real.exp (k * t) * σ.weightedMass E t`. -/
@[simp, grind =] theorem weightedMass_shift (σ : BridgelandPreStability D) (k : ℤ) (E : D) (t : ℝ) :
    σ.weightedMass (E⟦k⟧) t = Real.exp ((k : ℝ) * t) * σ.weightedMass E t := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  rw [σ.weightedMass_eq_sum_tower (shiftTowerMG σ.slicing T k) t,
    σ.weightedMass_eq_sum_tower T t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [shiftTowerMG]
  rw [TauCeti.TriangulatedK0.of_shift k (T.grade i), map_zsmul, zsmul_eq_mul, Int.cast_negOnePow,
    norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, add_mul, Real.exp_add]; ring

/-- Semistable evaluation: for `E ∈ σ.slicing.slice φ`,
`σ.weightedMass E t = ‖σ.charge [E]‖ * Real.exp (φ * t)`. -/
theorem weightedMass_of_slice (σ : BridgelandPreStability D) {φ : ℝ} {E : D}
    (hslice : σ.slicing.slice φ E) (t : ℝ) :
    σ.weightedMass E t = ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ * Real.exp (φ * t) := by
  by_cases hE : IsZero E
  · simp [(σ.weightedMass_eq_zero_iff t).mpr hE, TauCeti.TriangulatedK0.of_eq_zero_of_isZero hE]
  · rw [σ.weightedMass_eq_sum_tower (singleTowerMG hslice hE) t]
    change (∑ _ : Fin 1, ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ * Real.exp (φ * t)) = _; simp
end TriangulatedWeightedMass
end BridgelandPreStability
/-- For a stability condition `σ : BridgelandStabilitySpace D v` whose lattice map `v` lands in a
discrete additive subgroup `Γ : AddSubgroup V`, `σ.toPreStability` automatically admits a
semistable charge floor. -/
theorem BridgelandStabilitySpace.hasSemistableChargeFloor_of_discreteSubgroup
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : TauCeti.TriangulatedK0 D →+ V}
    (σ : BridgelandStabilitySpace D v) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x, v x ∈ Γ) : σ.toPreStability.HasSemistableChargeFloor :=
  σ.hasSupportProperty.hasSemistableChargeFloor_of_discreteSubgroup
    (fun x hx ↦ by simp [hx]) Γ hv
end WeightedMassCore

/-! ### Distinguished-triangle subadditivity, biproduct additivity, and mass–complexity bound -/

section WeightedMassSubadditivity
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

private lemma sliceIic_of_shift_neg_one (P : Slicing D) {c : ℝ} {X : D} (hX : P.sliceIic c X) :
    P.sliceIic (c - 1) (X⟦(-1 : ℤ)⟧) := by
  simpa [sub_eq_add_neg] using (P.sliceIic_shift_iff (-1 : ℤ) c X).mpr hX

private lemma sliceIoi_of_shift_neg_one (P : Slicing D) {c : ℝ} {X : D} (hX : P.sliceIoi c X) :
    P.sliceIoi (c - 1) (X⟦(-1 : ℤ)⟧) := by
  simpa [sub_eq_add_neg] using (P.sliceIoi_shift_iff (-1 : ℤ) c X).mpr hX

private lemma sliceIoi_of_shift_one (P : Slicing D) {c : ℝ} {X : D} (hX : P.sliceIoi c X) :
    P.sliceIoi (c + 1) (X⟦(1 : ℤ)⟧) := by simpa using (P.sliceIoi_shift_iff (1 : ℤ) c X).mpr hX

private lemma sliceIic_of_shift_one (P : Slicing D) {c : ℝ} {X : D} (hX : P.sliceIic c X) :
    P.sliceIic (c + 1) (X⟦(1 : ℤ)⟧) := by simpa using (P.sliceIic_shift_iff (1 : ℤ) c X).mpr hX

private lemma slice_of_forall_sliceIoi_and_sliceIic (P : Slicing D) {φ : ℝ} {X : D}
    (hgt : ∀ α < φ, P.sliceIoi α X) (hle : P.sliceIic φ X) : P.slice φ X := by
  by_cases h0 : IsZero X
  · exact (P.slice φ).prop_of_isZero h0
  · obtain ⟨T₁, hT₁⟩ := hle
    have htop_le : P.topPhase X h0 ≤ φ := (P.topPhase_eq_tower_phase h0 T₁).trans_le (hT₁ _)
    have hbot_ge : φ ≤ P.botPhase X h0 := by
      by_contra hlt; push Not at hlt
      obtain ⟨T₂, hT₂⟩ := hgt ((P.botPhase X h0 + φ) / 2) (by linarith)
      linarith [P.botPhase_eq_tower_phase h0 T₂,
        hT₂ ⟨T₂.length - 1, Nat.sub_lt ((P.tower_length_pos_iff T₂).mpr h0) zero_lt_one⟩]
    have heq := le_antisymm (P.botPhase_le_topPhase X h0) (hbot_ge.trans' htop_le)
    exact (le_antisymm htop_le (heq ▸ hbot_ge)) ▸ (P.botPhase_eq_topPhase_iff X h0).mp heq

private lemma exists_distTriang_of_iso₃ {T : Triangle D} (hT : T ∈ distTriang D) {W : D}
    (e : T.obj₃ ≅ W) : ∃ (v : T.obj₂ ⟶ W) (w : W ⟶ T.obj₁⟦(1 : ℤ)⟧),
      Triangle.mk T.mor₁ v w ∈ distTriang D :=
  ⟨T.mor₂ ≫ e.hom, e.inv ≫ T.mor₃, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp))⟩

private lemma exists_distTriang_of_iso₁ {T : Triangle D} (hT : T ∈ distTriang D) {W : D}
    (e : T.obj₁ ≅ W) : ∃ (u : W ⟶ T.obj₂) (w : T.obj₃ ⟶ W⟦(1 : ℤ)⟧),
      Triangle.mk u T.mor₂ w ∈ distTriang D :=
  ⟨e.inv ≫ T.mor₁, T.mor₃ ≫ e.hom⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp [← Functor.map_comp]))⟩

private lemma exists_distTriang_biprod {X₁ X₂ X₃ Y₁ Y₂ Y₃ : D}
    {u : X₁ ⟶ X₂} {v : X₂ ⟶ X₃} {w : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    {u' : Y₁ ⟶ Y₂} {v' : Y₂ ⟶ Y₃} {w' : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D) (hT' : Triangle.mk u' v' w' ∈ distTriang D) :
    ∃ (a : X₁ ⊞ Y₁ ⟶ X₂ ⊞ Y₂) (b : X₂ ⊞ Y₂ ⟶ X₃ ⊞ Y₃) (c : X₃ ⊞ Y₃ ⟶ (X₁ ⊞ Y₁)⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang D := by
  let fam : Bool → Triangle D := fun b ↦ if b then Triangle.mk u v w else Triangle.mk u' v' w'
  let isoPi (f : Bool → D) : f true ⊞ f false ≅ ∏ᶜ f :=
    { hom := Pi.lift fun b ↦ match b with | true => biprod.fst | false => biprod.snd
      inv := biprod.lift (Pi.π f true) (Pi.π f false)
      hom_inv_id := by ext <;> simp, inv_hom_id := by ext b; cases b <;> simp }
  let e₁ := isoPi fun j ↦ (fam j).obj₁
  let e₂ := isoPi fun j ↦ (fam j).obj₂
  let e₃ := isoPi fun j ↦ (fam j).obj₃
  exact ⟨e₁.hom ≫ (productTriangle fam).mor₁ ≫ e₂.inv,
    e₂.hom ≫ (productTriangle fam).mor₂ ≫ e₃.inv,
    e₃.hom ≫ (productTriangle fam).mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ (productTriangle_distinguished fam fun b ↦ by cases b <;> assumption)
      _ (Triangle.isoMk _ _ e₁ e₂ e₃
        (by dsimp [productTriangle]; rw [assoc, assoc, e₂.inv_hom_id, comp_id])
        (by dsimp [productTriangle]; rw [assoc, assoc, e₃.inv_hom_id, comp_id])
        (by dsimp [productTriangle]; rw [assoc, assoc, ← Functor.map_comp, e₁.inv_hom_id,
          Functor.map_id, comp_id]))⟩

private lemma exists_terminal_tower_triangle {slice : ℝ → ObjectProperty D} {Z : D}
    (TZ : HarderNarasimhanTower slice Z) (m : ℕ) (hm : TZ.length = m + 1) :
    ∃ (u : TZ.obj ⟨m, by omega⟩ ⟶ Z) (p : Z ⟶ TZ.grade ⟨m, by omega⟩),
      Triangle.mk u p (TZ.mor₃ ⟨m, by omega⟩) ∈ distTriang D := by
  let idx : Fin TZ.length := ⟨m, by omega⟩
  have hsucc : TZ.obj idx.succ = TZ.obj (Fin.last TZ.length) :=
    congr_arg TZ.obj (Fin.ext (by dsimp [idx]; omega))
  exact ⟨TZ.mor₁ idx ≫ eqToHom hsucc ≫ TZ.isoLast.hom,
    TZ.isoLast.inv ≫ eqToHom hsucc.symm ≫ TZ.mor₂ idx,
    isomorphic_distinguished _ (TZ.distinguished idx) _
      (Triangle.isoMk _ _ (Iso.refl _) (TZ.isoLast.symm ≪≫ eqToIso hsucc.symm) (Iso.refl _)
        (by simp [assoc]) (by simp [assoc]) (by simp [idx]))⟩

variable [IsTriangulated D]
private lemma tStructure_isLE_zero_iff (P : Slicing D) (c : ℝ) (X : D) :
    (P.tStructure c).IsLE X 0 ↔ P.sliceIoi c X := by
  rw [← (P.tStructure c).le_iff_isLE, Slicing.tStructure_le]; simp

private lemma tStructure_isGE_one_iff (P : Slicing D) (c : ℝ) (X : D) :
    (P.tStructure c).IsGE X 1 ↔ P.sliceIic c X := by
  rw [← (P.tStructure c).ge_iff_isGE, Slicing.tStructure_ge]; simp

private lemma sliceIoi_of_distTriang (P : Slicing D) (c : ℝ) {X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang D)
    (hX : P.sliceIoi c X) (hZ : P.sliceIoi c Z) : P.sliceIoi c Y :=
  (tStructure_isLE_zero_iff P c Y).mp <| (P.tStructure c).isLE₂ _ hT 0
    ((tStructure_isLE_zero_iff P c X).mpr hX) ((tStructure_isLE_zero_iff P c Z).mpr hZ)

private lemma sliceIic_of_distTriang (P : Slicing D) (c : ℝ) {X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang D)
    (hX : P.sliceIic c X) (hZ : P.sliceIic c Z) : P.sliceIic c Y :=
  (tStructure_isGE_one_iff P c Y).mp <| (P.tStructure c).isGE₂ _ hT 1
    ((tStructure_isGE_one_iff P c X).mpr hX) ((tStructure_isGE_one_iff P c Z).mpr hZ)

private lemma sliceIoc_of_distTriang (P : Slicing D) (a b : ℝ) {X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang D)
    (hX : P.sliceIoc a b X) (hZ : P.sliceIoc a b Z) : P.sliceIoc a b Y :=
  ⟨sliceIoi_of_distTriang P a hT hX.1 hZ.1, sliceIic_of_distTriang P b hT hX.2 hZ.2⟩

private lemma exists_cutoff_triangle (P : Slicing D) (c : ℝ) (E : D) :
    ∃ (X Z : D) (u : X ⟶ E) (v : E ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang D ∧ P.sliceIoi c X ∧ P.sliceIic c Z := by
  obtain ⟨X, Z, hX, hZ, u, v, w, hT⟩ := (P.tStructure c).exists_triangle_zero_one E
  exact ⟨X, Z, u, v, w, hT, (tStructure_isLE_zero_iff P c X).mp ⟨hX⟩,
    (tStructure_isGE_one_iff P c Z).mp ⟨hZ⟩⟩

private lemma sliceIic_of_triangle_and_hom_zero (P : Slicing D) (θ : ℝ) {K I Y : D}
    {u : K ⟶ I} {v : I ⟶ Y} {w : Y ⟶ K⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    (hK : P.sliceIic 0 K) (hY : P.sliceIic θ Y) (hθ : 0 ≤ θ) : P.sliceIic θ I := by
  obtain ⟨Igt, Ile, a, b, c, hIΔ, hIgt, hIle⟩ := exists_cutoff_triangle P θ I
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hΔ a
    (P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hIgt hY _)
  have ha0 : a = 0 := by rw [hg, P.hom_eq_zero_of_sliceIoi_sliceIic hθ hIgt hK g, zero_comp]
  have hcomp : (𝟙 Igt : Igt ⟶ (Triangle.mk a b c).invRotate.obj₂) ≫
      (Triangle.mk a b c).invRotate.mor₂ = 0 := by change 𝟙 Igt ≫ a = 0; rw [id_comp, ha0]
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hIΔ) (𝟙 Igt) hcomp
  have hr0 : r = 0 := P.hom_eq_zero_of_sliceIoi_sliceIic (by linarith) hIgt
    (sliceIic_of_shift_neg_one P hIle) r
  have hIgt0 : IsZero Igt := (IsZero.iff_id_eq_zero Igt).mpr (by rw [hr, hr0, zero_comp]; rfl)
  exact (P.sliceIic θ).prop_of_iso (Triangle.obj₂IsoObj₃OfIsZero₁ hIΔ hIgt0).symm hIle

private lemma sliceIoi_of_triangle_and_hom_zero (P : Slicing D) (θ : ℝ) {K J Y : D}
    {u : Y ⟶ J} {v : J ⟶ K⟦(1 : ℤ)⟧} {w : K⟦(1 : ℤ)⟧ ⟶ Y⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) (hY : P.sliceIoi θ Y) (hK : P.sliceIoi 0 K)
    (hθ : θ ≤ 1) : P.sliceIoi θ J := by
  obtain ⟨Jgt, Jle, a, b, c, hJΔ, hJgt, hJle⟩ := exists_cutoff_triangle P θ J
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hΔ b
    (P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hY hJle _)
  have hb0 : b = 0 := by
    rw [hg, P.hom_eq_zero_of_sliceIoi_sliceIic (by linarith) (sliceIoi_of_shift_one P hK) hJle g,
      comp_zero]
  have hcomp : (Triangle.mk a b c).rotate.mor₁ ≫
      (𝟙 Jle : (Triangle.mk a b c).rotate.obj₂ ⟶ Jle) = 0 := by
    change b ≫ 𝟙 Jle = 0; rw [comp_id, hb0]
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ hJΔ) (𝟙 Jle) hcomp
  have hr0 : r = 0 := P.hom_eq_zero_of_sliceIoi_sliceIic (by linarith)
    (sliceIoi_of_shift_one P hJgt) hJle r
  have hJle0 : IsZero Jle := (IsZero.iff_id_eq_zero Jle).mpr (by rw [hr, hr0, comp_zero]; rfl)
  exact (P.sliceIoi θ).prop_of_iso (Triangle.obj₁IsoObj₂OfIsZero₃ hJΔ hJle0) hJgt

private lemma exists_strictAnti_cutoff {m : ℕ} (p : Fin m → ℝ) (hp : StrictAnti p) (c : ℝ)
    (strictLeft : Bool) : ∃ k ≤ m,
      (∀ i : Fin m, i.1 < k → if strictLeft then c < p i else c ≤ p i) ∧
      (∀ i : Fin m, k ≤ i.1 → if strictLeft then p i ≤ c else p i < c) := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    by_cases hlast : if strictLeft then c < p (Fin.last m) else c ≤ p (Fin.last m)
    · refine ⟨m + 1, le_rfl, fun i _ ↦ ?_, fun _ hi ↦ by omega⟩
      cases strictLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast ⊢
      · exact hlast.trans (hp.antitone (Fin.le_last i))
      · exact hlast.trans_le (hp.antitone (Fin.le_last i))
    · obtain ⟨k, hkm, hl, hr⟩ := ih (fun i ↦ p i.castSucc)
        (fun _ _ hij ↦ hp (Fin.castSucc_lt_castSucc_iff.mpr hij))
      refine ⟨k, Nat.le_succ_of_le hkm, fun i hi ↦ hl ⟨i.1, by omega⟩ hi, fun i hi ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · exact hr i' hi
      · cases strictLeft <;>
          simp only [Bool.false_eq_true, ↓reduceIte, not_le, not_lt] at hlast ⊢ <;> exact hlast
variable [EssentiallySmall.{w} D]
namespace BridgelandPreStability

private noncomputable def rotate (σ : BridgelandPreStability D) (δ : ℝ) :
    BridgelandPreStability D where
  charge := { toFun := fun x ↦ Complex.exp (Real.pi * δ * Complex.I) * σ.charge x
              map_zero' := by simp
              map_add' := fun x y ↦ by rw [map_add, mul_add] }
  slicing := σ.slicing.translate δ
  exists_pos_charge_eq φ E hslice hE := by
    rw [Slicing.translate_slice] at hslice
    obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq (φ - δ) hslice hE
    refine ⟨m, hm, ?_⟩
    dsimp; rw [hZ, ← mul_assoc, mul_comm (Complex.exp _) (m : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

private lemma weightedMass_rotate (σ : BridgelandPreStability D) (δ : ℝ) (E : D) (t : ℝ) :
    (σ.rotate δ).weightedMass E t = Real.exp (δ * t) * σ.weightedMass E t := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  let T' : HarderNarasimhanTower (σ.rotate δ).slicing.slice E :=
    { length := T.length, obj := T.obj, grade := T.grade, phase := fun i ↦ T.phase i + δ,
      isZero_zero := T.isZero_zero, isoLast := T.isoLast,
      phase_strictAnti := fun _ _ hij ↦ by dsimp; linarith [T.phase_strictAnti hij],
      grade_mem := fun i ↦ by simpa [rotate, Slicing.translate_slice] using T.grade_mem i,
      not_isZero_grade := T.not_isZero_grade, mor₁ := T.mor₁, mor₂ := T.mor₂, mor₃ := T.mor₃,
      distinguished := T.distinguished }
  rw [(σ.rotate δ).weightedMass_eq_sum_tower T' t, σ.weightedMass_eq_sum_tower T t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : ‖Complex.exp (Real.pi * (δ : ℂ) * Complex.I)‖ = 1 := by
    rw [show (Real.pi * (δ : ℂ) * Complex.I : ℂ) = ((Real.pi * δ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  dsimp [T', rotate]; rw [norm_mul, hexp, one_mul, add_mul, Real.exp_add]; ring

private lemma weightedMass_snoc_of_slice (σ : BridgelandPreStability D) {X Y A : D} {ψ : ℝ}
    {u : X ⟶ Y} {v : Y ⟶ A} {w : A ⟶ X⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    (hX : σ.slicing.sliceIoi ψ X) (hA : σ.slicing.slice ψ A) (t : ℝ) :
    σ.weightedMass Y t = σ.weightedMass X t + σ.weightedMass A t := by
  by_cases hA0 : IsZero A
  · have eXY : X ≅ Y := Triangle.obj₁IsoObj₂OfIsZero₃ hΔ hA0
    rw [σ.weightedMass_congr eXY.symm t, (σ.weightedMass_eq_zero_iff t).mpr hA0, add_zero]
  · let T := (σ.slicing.exists_harderNarasimhan Y).some
    obtain ⟨k, hk, hgt, hle⟩ := exists_strictAnti_cutoff T.phase T.phase_strictAnti ψ true
    simp only [↓reduceIte] at hgt hle
    obtain ⟨Q, f, g, h, TQ, hlenQ, hΔ0, hphQ⟩ := T.exists_split_triangle k hk
    let preT := prefixTowerMG T k hk
    obtain ⟨eΔ, _⟩ := (σ.slicing.tStructure ψ).triangle_iso_exists hΔ hΔ0 (Iso.refl Y) 0 1
      ((tStructure_isLE_zero_iff σ.slicing ψ X).mpr hX)
      ((tStructure_isGE_one_iff σ.slicing ψ A).mpr (σ.slicing.slice_le_sliceIic le_rfl _ hA))
      ((tStructure_isLE_zero_iff σ.slicing ψ _).mpr ⟨preT, fun j ↦ hgt (Fin.castLE hk j) j.2⟩)
      ((tStructure_isGE_one_iff σ.slicing ψ Q).mpr ⟨TQ, fun r ↦ by
        rw [hphQ r]; exact hle ⟨k + r.1, by omega⟩ (Nat.le_add_right k r.1)⟩)
    have hIsoX : X ≅ T.obj ⟨k, Nat.lt_succ_of_le hk⟩ := Triangle.π₁.mapIso eΔ
    have hIsoA : A ≅ Q := Triangle.π₃.mapIso eΔ
    have hlen1 : TQ.length = 1 :=
      σ.slicing.tower_length_eq TQ { singleTowerMG hA hA0 with isoLast := hIsoA }
    have hTlen : T.length = k + 1 := by omega
    have hph_last : T.phase ⟨k, by omega⟩ = ψ := by
      simpa [singleTowerMG] using (hphQ ⟨0, by omega⟩).symm.trans
        (σ.slicing.tower_phase_eq TQ { singleTowerMG hA hA0 with isoLast := hIsoA } ⟨0, by omega⟩)
    obtain ⟨uL, pL, hΔlast⟩ := exists_terminal_tower_triangle T k hTlen
    obtain ⟨eΔ', _⟩ := (σ.slicing.tStructure ψ).triangle_iso_exists hΔlast hΔ (Iso.refl Y) 0 1
      ((tStructure_isLE_zero_iff σ.slicing ψ _).mpr ⟨preT, fun j ↦ hgt (Fin.castLE hk j) j.2⟩)
      ((tStructure_isGE_one_iff σ.slicing ψ _).mpr
        (σ.slicing.slice_le_sliceIic hph_last.le _ (T.grade_mem ⟨k, by omega⟩)))
      ((tStructure_isLE_zero_iff σ.slicing ψ X).mpr hX)
      ((tStructure_isGE_one_iff σ.slicing ψ A).mpr (σ.slicing.slice_le_sliceIic le_rfl _ hA))
    rw [σ.weightedMass_eq_sum_tower T t, σ.weightedMass_congr hIsoX t,
      σ.weightedMass_eq_sum_tower preT t, σ.weightedMass_of_slice hA t]
    let fsum : Fin T.length → ℝ := fun i ↦
      ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t)
    have hbi : ∑ i : Fin T.length, fsum i = ∑ i : Fin (k + 1), fsum (i.cast hTlen.symm) :=
      Finset.sum_bij (fun i _ ↦ i.cast hTlen) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ (Fin.cast_injective hTlen) h)
        (fun j _ ↦ ⟨j.cast hTlen.symm, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ by simp)
    refine (hbi.trans (Fin.sum_univ_castSucc _)).trans ?_
    have hpre : ∑ i : Fin k, fsum (Fin.castLE hk i) =
        ∑ i : Fin preT.length, ‖σ.charge (TauCeti.TriangulatedK0.of (preT.grade i))‖ *
          Real.exp (preT.phase i * t) := rfl
    rw [← hpre]; dsimp only [fsum]
    have eA : T.grade ⟨k, by omega⟩ ≅ A := Triangle.π₃.mapIso eΔ'
    have hidx : (Fin.last k).cast hTlen.symm = ⟨k, by omega⟩ := rfl
    rw [hidx, TauCeti.TriangulatedK0.of_congr eA, hph_last]; rfl

private lemma weightedMass_add_of_cutoff (σ : BridgelandPreStability D) (c : ℝ) {X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    (hX : σ.slicing.sliceIoi c X) (hZ : σ.slicing.sliceIic c Z) (t : ℝ) :
    σ.weightedMass Y t = σ.weightedMass X t + σ.weightedMass Z t := by
  suffices ∀ (m : ℕ) {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D → σ.slicing.sliceIoi c X →
      ∀ (TZ : HarderNarasimhanTower σ.slicing.slice Z), TZ.length = m →
        (∀ j, TZ.phase j ≤ c) → σ.weightedMass Y t = σ.weightedMass X t + σ.weightedMass Z t by
    rcases hZ with ⟨TZ, hTZ⟩; exact this TZ.length hΔ hX TZ rfl hTZ
  intro m; induction m with
  | zero =>
    intro X Y Z u v w hΔ _ TZ hm _
    have hZ0 : IsZero Z :=
      by_contra fun hZ ↦ (hm ▸ (σ.slicing.tower_length_pos_iff TZ).mpr hZ).false
    have eXY : X ≅ Y := Triangle.obj₁IsoObj₂OfIsZero₃ hΔ hZ0
    rw [σ.weightedMass_congr eXY.symm t, (σ.weightedMass_eq_zero_iff t).mpr hZ0, add_zero]
  | succ m ih =>
    intro X Y Z u v w hΔ hX TZ hm hTZ
    obtain ⟨uZ, pZA, hΔZ⟩ := exists_terminal_tower_triangle TZ m hm
    obtain ⟨Y', a, b, hΔY⟩ := distinguished_cocone_triangle₁ (v ≫ pZA)
    let oct := someOctahedron' (u₁₂ := v) (u₂₃ := pZA) rfl hΔ hΔZ hΔY
    let preTZ := prefixTowerMG TZ m (by omega)
    have hpre_gt : σ.slicing.sliceIoi (TZ.phase ⟨m, by omega⟩) (TZ.obj ⟨m, by omega⟩) :=
      ⟨preTZ, fun j ↦ TZ.phase_strictAnti (Fin.mk_lt_mk.mpr j.isLt)⟩
    have hY'_gt := sliceIoi_of_distTriang σ.slicing _ oct.mem
      (σ.slicing.sliceIoi_antitone (hTZ ⟨m, by omega⟩) _ hX) hpre_gt
    have hIH := ih oct.mem hX preTZ rfl fun j ↦ hTZ ⟨j.1, by have hj : j.1 < m := j.isLt; omega⟩
    have hY_eq := σ.weightedMass_snoc_of_slice hΔY hY'_gt (TZ.grade_mem ⟨m, by omega⟩) t
    have hZ_eq := σ.weightedMass_snoc_of_slice hΔZ hpre_gt (TZ.grade_mem ⟨m, by omega⟩) t
    change σ.weightedMass Z t = _ + _ at hZ_eq; change σ.weightedMass Y' t = _ + _ at hIH; linarith

omit [IsTriangulated D] in
private lemma tower_phase_mem_Ioc_of_sliceIoc (σ : BridgelandPreStability D) {a b : ℝ} {E : D}
    (hE : σ.slicing.sliceIoc a b E) (T : HarderNarasimhanTower σ.slicing.slice E)
    (i : Fin T.length) : T.phase i ∈ Set.Ioc a b := by
  have h0 : ¬ IsZero E := (σ.slicing.tower_length_pos_iff T).mp (Nat.zero_lt_of_lt i.2)
  rcases hE with ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
  have htop : T.phase ⟨0, (σ.slicing.tower_length_pos_iff T).mpr h0⟩ ≤ b := by
    rw [σ.slicing.topPhase_eq T T₂ h0]; exact hT₂ _
  have hbot : a < T.phase ⟨T.length - 1,
      Nat.sub_lt ((σ.slicing.tower_length_pos_iff T).mpr h0) zero_lt_one⟩ := by
    rw [σ.slicing.botPhase_eq T T₁ h0]; exact hT₁ _
  exact ⟨hbot.trans_le (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))),
    (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans htop⟩

omit [IsTriangulated D] in
private lemma charge_polar_of_slice (σ : BridgelandPreStability D) {φ : ℝ} {A : D}
    (hslice : σ.slicing.slice φ A) :
    (σ.charge (TauCeti.TriangulatedK0.of A)).re =
        ‖σ.charge (TauCeti.TriangulatedK0.of A)‖ * Real.cos (Real.pi * φ) ∧
      (σ.charge (TauCeti.TriangulatedK0.of A)).im =
        ‖σ.charge (TauCeti.TriangulatedK0.of A)‖ * Real.sin (Real.pi * φ) := by
  by_cases hA : IsZero A
  · simp [TauCeti.TriangulatedK0.of_eq_zero_of_isZero hA]
  · obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hA
    have harg : (Real.pi : ℂ) * (φ : ℂ) * Complex.I = ((Real.pi * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hZ]
    simp [harg, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, abs_of_pos hm]

private noncomputable def phaseProj (θ : ℝ) (z : ℂ) : ℝ :=
  (z * Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I)).im

private lemma phaseProj_add (θ : ℝ) (z w : ℂ) :
    phaseProj θ (z + w) = phaseProj θ z + phaseProj θ w := by simp [phaseProj, add_mul]

private lemma phaseProj_sum {ι : Type*} (s : Finset ι) (θ : ℝ) (f : ι → ℂ) :
    phaseProj θ (∑ i ∈ s, f i) = ∑ i ∈ s, phaseProj θ (f i) := by
  simp [phaseProj, Finset.sum_mul, Complex.im_sum]

omit [IsTriangulated D] in
private lemma phaseProj_charge_of_slice (σ : BridgelandPreStability D) {φ : ℝ} {A : D}
    (hslice : σ.slicing.slice φ A) (θ : ℝ) :
    phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of A)) =
      ‖σ.charge (TauCeti.TriangulatedK0.of A)‖ * Real.sin (Real.pi * (φ - θ)) := by
  obtain ⟨hre, him⟩ := σ.charge_polar_of_slice hslice
  simp only [phaseProj, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    show -((Real.pi * θ : ℝ) : ℂ) * Complex.I = ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, hre, him, Real.sin_neg, Real.cos_neg, mul_sub, Real.sin_sub]
  ring

omit [IsTriangulated D] in
private lemma phaseProj_nonneg_of_sliceIoc (σ : BridgelandPreStability D) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {E : D} (hE : σ.slicing.sliceIoc θ 1 E) :
    0 ≤ phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of E)) := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  rw [BridgelandPreStability.triangulatedK0_of_tower T, map_sum, phaseProj_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi := σ.tower_phase_mem_Ioc_of_sliceIoc hE T i
  rw [σ.phaseProj_charge_of_slice (T.grade_mem i) θ]
  exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos, hi.1]) (by nlinarith [Real.pi_pos, hθ.1, hi.2]))

omit [IsTriangulated D] in
private lemma phaseProj_nonpos_of_sliceIoc (σ : BridgelandPreStability D) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {E : D} (hE : σ.slicing.sliceIoc 0 θ E) :
    phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of E)) ≤ 0 := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  rw [BridgelandPreStability.triangulatedK0_of_tower T, map_sum, phaseProj_sum]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hi := σ.tower_phase_mem_Ioc_of_sliceIoc hE T i
  rw [σ.phaseProj_charge_of_slice (T.grade_mem i) θ]
  refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
  rw [show Real.pi * (T.phase i - θ) = -(Real.pi * (θ - T.phase i)) by ring, Real.sin_neg,
    neg_nonpos]
  exact Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos, hi.2]) (by nlinarith [Real.pi_pos, hθ.2, hi.1])

private lemma phaseProj_le_cutoff_of_heart_subobj (σ : BridgelandPreStability D) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {X Y Q Ygt Yle : D}
    {u : X ⟶ Y} {v : Y ⟶ Q} {w : Q ⟶ X⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    {a : Ygt ⟶ Y} {b : Y ⟶ Yle} {c : Yle ⟶ Ygt⟦(1 : ℤ)⟧} (hYΔ : Triangle.mk a b c ∈ distTriang D)
    (hX : σ.slicing.sliceIoc 0 1 X) (hQ : σ.slicing.sliceIoc 0 1 Q)
    (hYgt : σ.slicing.sliceIoi θ Ygt) (hYle : σ.slicing.sliceIic θ Yle) :
    phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of X)) ≤
      phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of Ygt)) := by
  obtain ⟨K, fK, gK, hKΔ⟩ := distinguished_cocone_triangle₁ (u ≫ b)
  let oct1 := someOctahedron' (u₁₂ := u) (u₂₃ := b) rfl (inv_rot_of_distTriang _ hΔ) hYΔ hKΔ
  obtain ⟨Kgt, Kle, iK, pK, dK, hKcut, hKgt, hKle⟩ := exists_cutoff_triangle σ.slicing 0 K
  have hK_le1 := sliceIic_of_distTriang σ.slicing 1 (inv_rot_of_distTriang _ hKΔ)
    (σ.slicing.sliceIic_monotone (by linarith [hθ.2]) _
      (sliceIic_of_shift_neg_one σ.slicing hYle)) hX.2
  obtain ⟨I, iI, pI, hIΔ⟩ := distinguished_cocone_triangle (iK ≫ fK)
  let octI := someOctahedron rfl hKcut hKΔ hIΔ
  obtain ⟨vKY, wKY, hKYgt⟩ :=
    exists_distTriang_of_iso₃ (rot_of_distTriang _ oct1.mem) (shiftNegShift Q (1 : ℤ))
  obtain ⟨J, iJ, pJ, hJΔ⟩ := distinguished_cocone_triangle (iK ≫ oct1.m₃)
  let octJ := someOctahedron rfl hKcut hKYgt hJΔ
  have hI : σ.slicing.sliceIoc 0 θ I :=
    ⟨sliceIoi_of_distTriang σ.slicing 0 (rot_of_distTriang _ hIΔ) hX.1
      (σ.slicing.sliceIoi_antitone (by norm_num) _ (sliceIoi_of_shift_one σ.slicing hKgt)),
      sliceIic_of_triangle_and_hom_zero σ.slicing θ octI.mem hKle hYle hθ.1⟩
  have hJ : σ.slicing.sliceIoc θ 1 J :=
    ⟨sliceIoi_of_triangle_and_hom_zero σ.slicing θ (rot_of_distTriang _ hJΔ) hYgt hKgt hθ.2,
      sliceIic_of_distTriang σ.slicing 1 octJ.mem
        (σ.slicing.sliceIic_monotone (by norm_num) _ hKle) hQ.2⟩
  have hKI : σ.charge (TauCeti.TriangulatedK0.of X) =
      σ.charge (TauCeti.TriangulatedK0.of Kgt) + σ.charge (TauCeti.TriangulatedK0.of I) := by
    have h0 := TauCeti.TriangulatedK0.of_distTriang hIΔ; dsimp at h0; rw [h0, map_add]
  have hKJ : σ.charge (TauCeti.TriangulatedK0.of Ygt) =
      σ.charge (TauCeti.TriangulatedK0.of Kgt) + σ.charge (TauCeti.TriangulatedK0.of J) := by
    have h0 := TauCeti.TriangulatedK0.of_distTriang hJΔ; dsimp at h0; rw [h0, map_add]
  rw [hKI, hKJ, phaseProj_add, phaseProj_add]
  linarith [σ.phaseProj_nonpos_of_sliceIoc hθ hI, σ.phaseProj_nonneg_of_sliceIoc hθ hJ]

private lemma phaseProj_cutoff_triangle_le (σ : BridgelandPreStability D) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {A C B Agt Ale Cgt Cle Bgt Ble : D}
    {u : A ⟶ C} {v : C ⟶ B} {w : B ⟶ A⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    {aA : Agt ⟶ A} {bA : A ⟶ Ale} {cA : Ale ⟶ Agt⟦(1 : ℤ)⟧}
    (hAΔ : Triangle.mk aA bA cA ∈ distTriang D)
    {aC : Cgt ⟶ C} {bC : C ⟶ Cle} {cC : Cle ⟶ Cgt⟦(1 : ℤ)⟧}
    (hCΔ : Triangle.mk aC bC cC ∈ distTriang D)
    {aB : Bgt ⟶ B} {bB : B ⟶ Ble} {cB : Ble ⟶ Bgt⟦(1 : ℤ)⟧}
    (hBΔ : Triangle.mk aB bB cB ∈ distTriang D)
    (hA : σ.slicing.sliceIoc 0 1 A) (hB : σ.slicing.sliceIoc 0 1 B)
    (hAgt : σ.slicing.sliceIoi θ Agt) (hAle : σ.slicing.sliceIic θ Ale)
    (hCgt : σ.slicing.sliceIoi θ Cgt) (hCle : σ.slicing.sliceIic θ Cle)
    (hBgt : σ.slicing.sliceIoi θ Bgt) (hBle : σ.slicing.sliceIic θ Ble) :
    phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of Cgt)) ≤
      phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of Agt)) +
        phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of Bgt)) := by
  have hC := sliceIoc_of_distTriang σ.slicing 0 1 hΔ hA hB
  have hCgt_le1 := sliceIic_of_distTriang σ.slicing 1 (inv_rot_of_distTriang _ hCΔ)
    (σ.slicing.sliceIic_monotone (by linarith [hθ.2]) _
      (sliceIic_of_shift_neg_one σ.slicing hCle)) hC.2
  have hCgt_gt0 := σ.slicing.sliceIoi_antitone hθ.1 _ hCgt
  obtain ⟨M, fM, gM, hMΔ⟩ := distinguished_cocone_triangle₁ (aC ≫ v)
  let oct := someOctahedron' (u₁₂ := aC) (u₂₃ := v) rfl (inv_rot_of_distTriang _ hCΔ) hΔ hMΔ
  obtain ⟨vMA, wMA, hMA⟩ :=
    exists_distTriang_of_iso₃ (rot_of_distTriang _ oct.mem) (shiftNegShift Cle (1 : ℤ))
  obtain ⟨Mgt, Mle, iM, pM, dM, hMcut, hMgt, hMle⟩ := exists_cutoff_triangle σ.slicing 0 M
  have hM_gt := sliceIoi_of_distTriang σ.slicing (-1) (inv_rot_of_distTriang _ hMΔ)
    (by simpa using sliceIoi_of_shift_neg_one σ.slicing hB.1)
    (σ.slicing.sliceIoi_antitone (by norm_num) _ hCgt_gt0)
  have hM_le1 := sliceIic_of_distTriang σ.slicing 1 (inv_rot_of_distTriang _ hMΔ)
    (σ.slicing.sliceIic_monotone (by norm_num) _ (sliceIic_of_shift_neg_one σ.slicing hB.2))
    hCgt_le1
  have hMgt_le1 := sliceIic_of_distTriang σ.slicing 1 (inv_rot_of_distTriang _ hMcut)
    (σ.slicing.sliceIic_monotone (by norm_num) _ (sliceIic_of_shift_neg_one σ.slicing hMle)) hM_le1
  have hMle_gt := sliceIoi_of_distTriang σ.slicing (-1) (rot_of_distTriang _ hMcut) hM_gt
    (σ.slicing.sliceIoi_antitone (by norm_num) _ (sliceIoi_of_shift_one σ.slicing hMgt))
  obtain ⟨R, iR, pR, hRΔ⟩ := distinguished_cocone_triangle (iM ≫ oct.m₃)
  let octR := someOctahedron rfl hMcut hMA hRΔ
  obtain ⟨I', iI', pI', hI'Δ⟩ := distinguished_cocone_triangle (iM ≫ fM)
  let octI' := someOctahedron rfl hMcut hMΔ hI'Δ
  have h1 := σ.phaseProj_le_cutoff_of_heart_subobj hθ hRΔ hAΔ ⟨hMgt, hMgt_le1⟩
    ⟨sliceIoi_of_distTriang σ.slicing 0 (rot_of_distTriang _ hRΔ) hA.1
      (σ.slicing.sliceIoi_antitone (by norm_num) _ (sliceIoi_of_shift_one σ.slicing hMgt)),
     sliceIic_of_distTriang σ.slicing 1 octR.mem (σ.slicing.sliceIic_monotone (by norm_num) _ hMle)
      (σ.slicing.sliceIic_monotone hθ.2 _ hCle)⟩ hAgt hAle
  have h2 := σ.phaseProj_le_cutoff_of_heart_subobj hθ (rot_of_distTriang _ octI'.mem) hBΔ
    ⟨sliceIoi_of_distTriang σ.slicing 0 (rot_of_distTriang _ hI'Δ) hCgt_gt0
      (σ.slicing.sliceIoi_antitone (by norm_num) _ (sliceIoi_of_shift_one σ.slicing hMgt)),
     sliceIic_of_distTriang σ.slicing 1 octI'.mem
      (σ.slicing.sliceIic_monotone (by norm_num) _ hMle) hB.2⟩
    ⟨by simpa using sliceIoi_of_shift_one σ.slicing hMle_gt,
     by simpa using sliceIic_of_shift_one σ.slicing hMle⟩ hBgt hBle
  dsimp at h2
  have hCeq : σ.charge (TauCeti.TriangulatedK0.of Cgt) =
      σ.charge (TauCeti.TriangulatedK0.of Mgt) + σ.charge (TauCeti.TriangulatedK0.of I') := by
    have h0 := TauCeti.TriangulatedK0.of_distTriang hI'Δ; dsimp at h0; rw [h0, map_add]
  rw [hCeq, phaseProj_add]; linarith

private noncomputable def heartProfile (σ : BridgelandPreStability D) (E : D) (θ : ℝ) : ℝ :=
  let T := (σ.slicing.exists_harderNarasimhan E).some
  ∑ i : Fin T.length, if θ < T.phase i then
    ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.sin (Real.pi * (T.phase i - θ)) else 0

private lemma heartProfile_eq_phaseProj_cutoff (σ : BridgelandPreStability D) {E Egt Ele : D}
    {θ : ℝ} {a : Egt ⟶ E} {b : E ⟶ Ele} {c : Ele ⟶ Egt⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk a b c ∈ distTriang D)
    (hEgt : σ.slicing.sliceIoi θ Egt) (hEle : σ.slicing.sliceIic θ Ele) :
    σ.heartProfile E θ = phaseProj θ (σ.charge (TauCeti.TriangulatedK0.of Egt)) := by
  let T0 := (σ.slicing.exists_harderNarasimhan E).some
  obtain ⟨k, hk, hgt, hle⟩ := exists_strictAnti_cutoff T0.phase T0.phase_strictAnti θ true
  simp only [↓reduceIte] at hgt hle
  obtain ⟨Q, f, g, h, TQ, _, hΔ0, hphQ⟩ := T0.exists_split_triangle k hk
  let preT := prefixTowerMG T0 k hk
  obtain ⟨eΔ, _⟩ := (σ.slicing.tStructure θ).triangle_iso_exists hΔ hΔ0 (Iso.refl E) 0 1
    ((tStructure_isLE_zero_iff σ.slicing θ Egt).mpr hEgt)
    ((tStructure_isGE_one_iff σ.slicing θ Ele).mpr hEle)
    ((tStructure_isLE_zero_iff σ.slicing θ _).mpr ⟨preT, fun j ↦ hgt (Fin.castLE hk j) j.2⟩)
    ((tStructure_isGE_one_iff σ.slicing θ Q).mpr ⟨TQ, fun r ↦ by
      rw [hphQ r]; exact hle ⟨k + r.1, by omega⟩ (Nat.le_add_right k r.1)⟩)
  have hEgtIso : Egt ≅ T0.obj ⟨k, Nat.lt_succ_of_le hk⟩ := Triangle.π₁.mapIso eΔ
  rw [TauCeti.TriangulatedK0.of_congr hEgtIso,
    BridgelandPreStability.triangulatedK0_of_tower preT, map_sum, phaseProj_sum]
  simp_rw [σ.phaseProj_charge_of_slice (preT.grade_mem _) θ]
  dsimp only [heartProfile, preT, prefixTowerMG]
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun i hi ↦ ⟨i.1, by
      by_contra hge; exact not_lt_of_ge (hle i (Nat.le_of_not_lt hge)) (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun j _ ↦ ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt _ j.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hIntS, hEqS⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hIntI := hf i (Finset.mem_insert_self i s)
    refine ⟨by simpa [Finset.sum_insert hi] using hIntI.add hIntS, ?_⟩
    simp_rw [Finset.sum_insert hi]; rw [intervalIntegral.integral_add hIntI hIntS, hEqS]

private lemma integral_exp_sin_single (φ t : ℝ) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    IntervalIntegrable
        (fun θ ↦ (if θ < φ then Real.sin (Real.pi * (φ - θ)) else 0) * Real.exp (θ * t))
        MeasureTheory.volume 0 1 ∧
      (t ^ 2 + Real.pi ^ 2) * (∫ θ in (0 : ℝ)..1,
          (if θ < φ then Real.sin (Real.pi * (φ - θ)) else 0) * Real.exp (θ * t)) =
        Real.pi * Real.exp (φ * t) - t * Real.sin (Real.pi * φ) -
          Real.pi * Real.cos (Real.pi * φ) := by
  let g : ℝ → ℝ := fun θ ↦ Real.sin (Real.pi * (φ - θ)) * Real.exp (θ * t)
  have hcont : Continuous g := by fun_prop
  have hmem : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ φ := by rw [MeasureTheory.ae_iff]; simp
  have hint1 : IntervalIntegrable (fun θ ↦ if θ < φ then g θ else 0) MeasureTheory.volume 0 φ := by
    refine (hcont.intervalIntegrable 0 φ).congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_of_ae hmem,
      MeasureTheory.ae_restrict_mem measurableSet_uIoc] with θ hθ hIoc
    rw [Set.uIoc_of_le hφ] at hIoc; simp [lt_of_le_of_ne hIoc.2 hθ]
  have hint2 : IntervalIntegrable (fun θ ↦ if θ < φ then g θ else 0) MeasureTheory.volume φ 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with θ hIoc
    rw [Set.uIoc_of_le hφ1] at hIoc; simp [not_lt_of_ge hIoc.1.le]
  have hfun : (fun θ ↦ (if θ < φ then Real.sin (Real.pi * (φ - θ)) else 0) * Real.exp (θ * t)) =
      (fun θ ↦ if θ < φ then g θ else 0) := by ext θ; split_ifs <;> simp [g]
  refine ⟨hfun ▸ hint1.trans hint2, ?_⟩
  let F : ℝ → ℝ := fun θ ↦
    Real.exp (θ * t) * (t * Real.sin (Real.pi * (φ - θ)) + Real.pi * Real.cos (Real.pi * (φ - θ)))
  have hftc : ∫ θ in (0 : ℝ)..φ, (t ^ 2 + Real.pi ^ 2) * g θ = F φ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.exp (x * t)) (Real.exp (θ * t) * t) θ := by
        simpa using ((hasDerivAt_id θ).mul_const t).exp
      have harg : HasDerivAt (fun x ↦ Real.pi * (φ - x)) (-Real.pi) θ := by
        simpa using ((hasDerivAt_const θ φ).sub (hasDerivAt_id θ)).const_mul Real.pi
      convert h1.mul ((harg.sin.const_mul t).add (harg.cos.const_mul Real.pi)) using 1
      dsimp [g]; ring) ((continuous_const.mul hcont).intervalIntegrable 0 φ)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hI1 : ∫ θ in (0 : ℝ)..φ, (if θ < φ then g θ else 0) = ∫ θ in (0 : ℝ)..φ, g θ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hmem] with θ hθ hIoc
    rw [Set.uIoc_of_le hφ] at hIoc; simp [lt_of_le_of_ne hIoc.2 hθ]
  have hI2 : ∫ θ in φ..1, (if θ < φ then g θ else 0) = 0 := by
    rw [← intervalIntegral.integral_zero (a := φ) (b := 1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with θ hIoc; rw [Set.uIoc_of_le hφ1] at hIoc; simp [not_lt_of_ge hIoc.1.le]
  rw [hfun, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2, add_zero,
    hftc]
  dsimp [F]
  simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, Real.exp_zero, sub_zero]
  ring

omit [IsTriangulated D] in
private lemma heart_weightedMass_integral_identity (σ : BridgelandPreStability D) {E : D}
    (hE : σ.slicing.sliceIoc 0 1 E) (t : ℝ) :
    IntervalIntegrable (fun θ ↦ σ.heartProfile E θ * Real.exp (θ * t)) MeasureTheory.volume 0 1 ∧
      Real.pi * σ.weightedMass E t =
        (t ^ 2 + Real.pi ^ 2) * (∫ θ in (0 : ℝ)..1, σ.heartProfile E θ * Real.exp (θ * t)) +
          t * (σ.charge (TauCeti.TriangulatedK0.of E)).im +
          Real.pi * (σ.charge (TauCeti.TriangulatedK0.of E)).re := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  let term (i : Fin T.length) (θ : ℝ) : ℝ :=
    ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ *
      ((if θ < T.phase i then Real.sin (Real.pi * (T.phase i - θ)) else 0) * Real.exp (θ * t))
  have hfun : (fun θ ↦ σ.heartProfile E θ * Real.exp (θ * t)) =
      fun θ ↦ ∑ i : Fin T.length, term i θ := by
    ext θ; dsimp only [heartProfile, term, T]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  obtain ⟨hint_sum, hsum_eq⟩ := intervalIntegral_sum_finset Finset.univ term 0 1 fun i _ ↦
    (integral_exp_sin_single (T.phase i) t (σ.tower_phase_mem_Ioc_of_sliceIoc hE T i).1.le
      (σ.tower_phase_mem_Ioc_of_sliceIoc hE T i).2).1.const_mul _
  refine ⟨hfun ▸ hint_sum, ?_⟩
  rw [hfun, hsum_eq, Finset.mul_sum, weightedMass_def]
  change Real.pi * ∑ i : Fin T.length,
      ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ * Real.exp (T.phase i * t) = _
  rw [Finset.mul_sum, BridgelandPreStability.triangulatedK0_of_tower T, map_sum, Complex.im_sum,
    Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul, mul_left_comm (t ^ 2 + Real.pi ^ 2),
    (integral_exp_sin_single (T.phase i) t (σ.tower_phase_mem_Ioc_of_sliceIoc hE T i).1.le
      (σ.tower_phase_mem_Ioc_of_sliceIoc hE T i).2).2,
    (σ.charge_polar_of_slice (T.grade_mem i)).1, (σ.charge_polar_of_slice (T.grade_mem i)).2]
  ring

private lemma weightedMass_triangle_le_of_sliceIoc (σ : BridgelandPreStability D) {A C B : D}
    {u : A ⟶ C} {v : C ⟶ B} {w : B ⟶ A⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    (hA : σ.slicing.sliceIoc 0 1 A) (hB : σ.slicing.sliceIoc 0 1 B) (t : ℝ) :
    σ.weightedMass C t ≤ σ.weightedMass A t + σ.weightedMass B t := by
  obtain ⟨hIntA, hEqA⟩ := σ.heart_weightedMass_integral_identity hA t
  obtain ⟨hIntB, hEqB⟩ := σ.heart_weightedMass_integral_identity hB t
  obtain ⟨hIntC, hEqC⟩ :=
    σ.heart_weightedMass_integral_identity (sliceIoc_of_distTriang σ.slicing 0 1 hΔ hA hB) t
  have hint_le : ∫ θ in (0 : ℝ)..1, σ.heartProfile C θ * Real.exp (θ * t) ≤
      (∫ θ in (0 : ℝ)..1, σ.heartProfile A θ * Real.exp (θ * t)) +
        ∫ θ in (0 : ℝ)..1, σ.heartProfile B θ * Real.exp (θ * t) := by
    rw [← intervalIntegral.integral_add hIntA hIntB]
    refine intervalIntegral.integral_mono_on (by norm_num) hIntC (hIntA.add hIntB) fun θ hθ ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    obtain ⟨Agt, Ale, _, _, _, hAΔ, hAgt, hAle⟩ := exists_cutoff_triangle σ.slicing θ A
    obtain ⟨Cgt, Cle, _, _, _, hCΔ, hCgt, hCle⟩ := exists_cutoff_triangle σ.slicing θ C
    obtain ⟨Bgt, Ble, _, _, _, hBΔ, hBgt, hBle⟩ := exists_cutoff_triangle σ.slicing θ B
    rw [σ.heartProfile_eq_phaseProj_cutoff hCΔ hCgt hCle,
      σ.heartProfile_eq_phaseProj_cutoff hAΔ hAgt hAle,
      σ.heartProfile_eq_phaseProj_cutoff hBΔ hBgt hBle]
    exact σ.phaseProj_cutoff_triangle_le hθ hΔ hAΔ hCΔ hBΔ hA hB hAgt hAle hCgt hCle hBgt hBle
  have hZ : σ.charge (TauCeti.TriangulatedK0.of C) =
      σ.charge (TauCeti.TriangulatedK0.of A) + σ.charge (TauCeti.TriangulatedK0.of B) := by
    have h0 := TauCeti.TriangulatedK0.of_distTriang hΔ; dsimp at h0; rw [h0, map_add]
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ t ^ 2 + Real.pi ^ 2)
  rw [hZ, Complex.add_im, Complex.add_re] at hEqC
  exact le_of_mul_le_mul_left (by linarith) Real.pi_pos

omit [IsTriangulated D] in
private lemma re_charge_eq_neg_norm_of_slice_one (σ : BridgelandPreStability D) {X : D}
    (hX : σ.slicing.slice 1 X) :
    (σ.charge (TauCeti.TriangulatedK0.of X)).re = -‖σ.charge (TauCeti.TriangulatedK0.of X)‖ ∧
      (σ.charge (TauCeti.TriangulatedK0.of X)).im = 0 := by
  simpa [Real.cos_pi, Real.sin_pi] using σ.charge_polar_of_slice hX

omit [IsTriangulated D] in
private lemma slice_one_of_sliceIoc_im_eq_zero (σ : BridgelandPreStability D) {K : D}
    (hK : σ.slicing.sliceIoc 0 1 K) (him : (σ.charge (TauCeti.TriangulatedK0.of K)).im = 0) :
    σ.slicing.slice 1 K := by
  by_cases h0 : IsZero K
  · exact (σ.slicing.slice 1).prop_of_isZero h0
  · let T := (σ.slicing.exists_harderNarasimhan K).some
    have hm : 0 < T.length := (σ.slicing.tower_length_pos_iff T).mpr h0
    have hph := fun i ↦ σ.tower_phase_mem_Ioc_of_sliceIoc hK T i
    rw [BridgelandPreStability.triangulatedK0_of_tower T, map_sum, Complex.im_sum] at him
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin T.length)),
        0 ≤ (σ.charge (TauCeti.TriangulatedK0.of (T.grade i))).im := fun i _ ↦ by
      rcases σ.charge_mem_upperHalfPlane_of_slice (hph i) (T.grade_mem i)
        (T.not_isZero_grade i) with h | ⟨h, _⟩ <;> linarith
    let il : Fin T.length := ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp him il (Finset.mem_univ il)
    have hre : (σ.charge (TauCeti.TriangulatedK0.of (T.grade il))).re < 0 := by
      rcases σ.charge_mem_upperHalfPlane_of_slice (hph il) (T.grade_mem il)
        (T.not_isZero_grade il) with h | ⟨_, hr⟩ <;> [linarith; exact hr]
    have hbot_eq : σ.slicing.botPhase K h0 = 1 := by
      rw [σ.slicing.botPhase_eq_tower_phase h0 T,
        ← σ.bridgelandPhase_charge_of_slice (hph il) (T.grade_mem il) (T.not_isZero_grade il),
        Complex.bridgelandPhase_def, Complex.arg_eq_pi_iff.mpr ⟨hre, hi0⟩, div_self Real.pi_ne_zero]
    have heq : σ.slicing.botPhase K h0 = σ.slicing.topPhase K h0 :=
      le_antisymm (σ.slicing.botPhase_le_topPhase K h0)
        (((σ.slicing.topPhase_eq_tower_phase h0 T).le.trans (hph ⟨0, hm⟩).2).trans hbot_eq.symm.le)
    exact (heq.symm.trans hbot_eq) ▸ (σ.slicing.botPhase_eq_topPhase_iff K h0).mp heq

private lemma weightedMass_triangle_le_of_slice_one_Icc (σ : BridgelandPreStability D)
    {E12 Y12 B : D} {u : E12 ⟶ Y12} {v : Y12 ⟶ B} {w : B ⟶ E12⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) (hB : σ.slicing.slice 1 B)
    (hE_gt : ∀ β < (0 : ℝ), σ.slicing.sliceIoi β E12) (hE_le : σ.slicing.sliceIic 1 E12) (t : ℝ) :
    σ.weightedMass Y12 t ≤ σ.weightedMass E12 t + σ.weightedMass B t := by
  have hY_gt : ∀ β < (0 : ℝ), σ.slicing.sliceIoi β Y12 := fun β hβ ↦
    sliceIoi_of_distTriang σ.slicing β hΔ (hE_gt β hβ)
      (σ.slicing.slice_le_sliceIoi (by linarith) _ hB)
  obtain ⟨E1, E2, iE1, pE2, dE, hEcut, hE1_gt, hE2_le⟩ := exists_cutoff_triangle σ.slicing 0 E12
  obtain ⟨Y1, Y2, iY1, pY2, dY, hYcut, hY1_gt, hY2_le⟩ := exists_cutoff_triangle σ.slicing 0 Y12
  have hE1_le := sliceIic_of_distTriang σ.slicing 1 (inv_rot_of_distTriang _ hEcut)
    (σ.slicing.sliceIic_monotone (by norm_num) _ (sliceIic_of_shift_neg_one σ.slicing hE2_le)) hE_le
  have hE2_slice : σ.slicing.slice 0 E2 :=
    slice_of_forall_sliceIoi_and_sliceIic σ.slicing (fun β hβ ↦
      sliceIoi_of_distTriang σ.slicing β (rot_of_distTriang _ hEcut) (hE_gt β hβ)
        (σ.slicing.sliceIoi_antitone (by linarith) _ (sliceIoi_of_shift_one σ.slicing hE1_gt)))
      hE2_le
  have hY2_slice : σ.slicing.slice 0 Y2 :=
    slice_of_forall_sliceIoi_and_sliceIic σ.slicing (fun β hβ ↦
      sliceIoi_of_distTriang σ.slicing β (rot_of_distTriang _ hYcut) (hY_gt β hβ)
        (σ.slicing.sliceIoi_antitone (by linarith) _ (sliceIoi_of_shift_one σ.slicing hY1_gt)))
      hY2_le
  obtain ⟨f1, hf1⟩ := Triangle.coyoneda_exact₂ _ hYcut (iE1 ≫ u)
    (σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hE1_gt hY2_le _)
  obtain ⟨W, aW, bW, hWΔ⟩ := distinguished_cocone_triangle (iE1 ≫ u)
  let octE := someOctahedron rfl hEcut hΔ hWΔ
  obtain ⟨K, aK, bK, hKΔ⟩ := distinguished_cocone_triangle f1
  let octY := someOctahedron hf1.symm hKΔ hYcut hWΔ
  obtain ⟨C0, aC0, bC0, hC0Δ⟩ := distinguished_cocone_triangle (octE.m₁ ≫ octY.m₃)
  let octC := someOctahedron rfl octE.mem (rot_of_distTriang _ octY.mem) hC0Δ
  have hW_le1 := sliceIic_of_distTriang σ.slicing 1 octE.mem
    (σ.slicing.slice_le_sliceIic (by norm_num) _ hE2_slice)
    (σ.slicing.slice_le_sliceIic le_rfl _ hB)
  have hK_gt0 := sliceIoi_of_distTriang σ.slicing 0 (rot_of_distTriang _ hKΔ) hY1_gt
    (σ.slicing.sliceIoi_antitone (by norm_num) _ (sliceIoi_of_shift_one σ.slicing hE1_gt))
  have hK_le1 := sliceIic_of_distTriang σ.slicing 1 (inv_rot_of_distTriang _ octY.mem)
    (σ.slicing.sliceIic_monotone (by norm_num) _ (sliceIic_of_shift_neg_one σ.slicing hY2_le))
    hW_le1
  have hC0_slice : σ.slicing.slice 1 C0 := slice_of_forall_sliceIoi_and_sliceIic σ.slicing
    (fun β hβ ↦ sliceIoi_of_distTriang σ.slicing β octC.mem (σ.slicing.slice_le_sliceIoi hβ _ hB)
      (σ.slicing.sliceIoi_antitone (by linarith) _ (sliceIoi_of_shift_one σ.slicing hK_gt0)))
    (sliceIic_of_distTriang σ.slicing 1 (rot_of_distTriang _ hC0Δ)
      (σ.slicing.slice_le_sliceIic (by norm_num) _ hY2_slice)
      (by simpa using sliceIic_of_shift_one σ.slicing hE2_le))
  have hZK : σ.charge (TauCeti.TriangulatedK0.of C0) =
      σ.charge (TauCeti.TriangulatedK0.of B) - σ.charge (TauCeti.TriangulatedK0.of K) := by
    have h0 := TauCeti.TriangulatedK0.of_distTriang octC.mem; dsimp at h0
    rw [h0, TauCeti.TriangulatedK0.of_shift (1 : ℤ) K, map_add, map_zsmul]; simp [sub_eq_add_neg]
  have hKim : (σ.charge (TauCeti.TriangulatedK0.of K)).im = 0 := by
    have him := congrArg Complex.im hZK
    rw [Complex.sub_im, (σ.re_charge_eq_neg_norm_of_slice_one hC0_slice).2,
      (σ.re_charge_eq_neg_norm_of_slice_one hB).2] at him; linarith
  have hK_slice : σ.slicing.slice 1 K := σ.slice_one_of_sliceIoc_im_eq_zero ⟨hK_gt0, hK_le1⟩ hKim
  have hKB_norm : ‖σ.charge (TauCeti.TriangulatedK0.of K)‖ ≤
      ‖σ.charge (TauCeti.TriangulatedK0.of B)‖ := by
    have hre := congrArg Complex.re hZK
    rw [Complex.sub_re, (σ.re_charge_eq_neg_norm_of_slice_one hC0_slice).1,
      (σ.re_charge_eq_neg_norm_of_slice_one hB).1,
      (σ.re_charge_eq_neg_norm_of_slice_one hK_slice).1] at hre
    linarith [norm_nonneg (σ.charge (TauCeti.TriangulatedK0.of C0))]
  have hY2E2_norm : ‖σ.charge (TauCeti.TriangulatedK0.of Y2)‖ ≤
      ‖σ.charge (TauCeti.TriangulatedK0.of E2)‖ := by
    have h0 := TauCeti.TriangulatedK0.of_distTriang hC0Δ; dsimp at h0
    have hZ0 : σ.charge (TauCeti.TriangulatedK0.of (E2⟦(1 : ℤ)⟧)) =
        σ.charge (TauCeti.TriangulatedK0.of (Y2⟦(1 : ℤ)⟧)) +
          σ.charge (TauCeti.TriangulatedK0.of C0) := by
      rw [TauCeti.TriangulatedK0.of_shift (1 : ℤ) E2, TauCeti.TriangulatedK0.of_shift (1 : ℤ) Y2,
        h0, map_zsmul, map_zsmul, map_add]; simp [Int.negOnePow]
    have hre := congrArg Complex.re hZ0
    have hE2s : σ.slicing.slice 1 (E2⟦(1 : ℤ)⟧) :=
      by simpa using (σ.slicing.slice_shift 1 0 E2).mpr hE2_slice
    have hY2s : σ.slicing.slice 1 (Y2⟦(1 : ℤ)⟧) :=
      by simpa using (σ.slicing.slice_shift 1 0 Y2).mpr hY2_slice
    rw [Complex.add_re, (σ.re_charge_eq_neg_norm_of_slice_one hE2s).1,
      (σ.re_charge_eq_neg_norm_of_slice_one hY2s).1,
      (σ.re_charge_eq_neg_norm_of_slice_one hC0_slice).1] at hre
    have hsh : ∀ X : D, ‖σ.charge (TauCeti.TriangulatedK0.of (X⟦(1 : ℤ)⟧))‖ =
        ‖σ.charge (TauCeti.TriangulatedK0.of X)‖ := fun X ↦ by
      rw [TauCeti.TriangulatedK0.of_shift (1 : ℤ) X, map_zsmul]; simp
    rw [hsh E2, hsh Y2] at hre; linarith [norm_nonneg (σ.charge (TauCeti.TriangulatedK0.of C0))]
  have hY1_le := σ.weightedMass_triangle_le_of_sliceIoc hKΔ ⟨hE1_gt, hE1_le⟩ ⟨hK_gt0, hK_le1⟩ t
  dsimp at hY1_le
  have hKB_mass : σ.weightedMass K t ≤ σ.weightedMass B t := by
    rw [σ.weightedMass_of_slice hK_slice t, σ.weightedMass_of_slice hB t]
    exact mul_le_mul_of_nonneg_right hKB_norm (Real.exp_pos _).le
  have hY2E2_mass : σ.weightedMass Y2 t ≤ σ.weightedMass E2 t := by
    rw [σ.weightedMass_of_slice hY2_slice t, σ.weightedMass_of_slice hE2_slice t]
    exact mul_le_mul_of_nonneg_right hY2E2_norm (Real.exp_pos _).le
  rw [σ.weightedMass_add_of_cutoff 0 hYcut hY1_gt hY2_le t,
    σ.weightedMass_add_of_cutoff 0 hEcut hE1_gt hE2_le t]; linarith

private lemma weightedMass_triangle_le_of_slice_one (σ : BridgelandPreStability D) {E Y B : D}
    {u : E ⟶ Y} {v : Y ⟶ B} {w : B ⟶ E⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    (hB : σ.slicing.slice 1 B) (t : ℝ) :
    σ.weightedMass Y t ≤ σ.weightedMass E t + σ.weightedMass B t := by
  obtain ⟨Egt, Ele, iE, pE, dE, hEcut, hEgt, hEle⟩ := exists_cutoff_triangle σ.slicing 1 E
  obtain ⟨Yle, fY, gY, hYΔ⟩ := distinguished_cocone_triangle (iE ≫ u)
  let oct1 := someOctahedron rfl hEcut hΔ hYΔ
  have hYle := sliceIic_of_distTriang σ.slicing 1 oct1.mem hEle
    (σ.slicing.slice_le_sliceIic le_rfl _ hB)
  rw [σ.weightedMass_add_of_cutoff 1 hEcut hEgt hEle t,
    σ.weightedMass_add_of_cutoff 1 hYΔ hEgt hYle t]
  suffices hstep1 : σ.weightedMass Yle t ≤ σ.weightedMass Ele t + σ.weightedMass B t by linarith
  let Tle := (σ.slicing.exists_harderNarasimhan Ele).some
  obtain ⟨k, hk, hge0, hlt0⟩ := exists_strictAnti_cutoff Tle.phase Tle.phase_strictAnti 0 false
  simp only [Bool.false_eq_true, ↓reduceIte] at hge0 hlt0
  obtain ⟨E3, f12, g12, h12, TE3, hlenE3, hΔ12, hphE3⟩ := Tle.exists_split_triangle k hk
  let E12 := Tle.obj ⟨k, Nat.lt_succ_of_le hk⟩
  let pre12 := prefixTowerMG Tle k hk
  obtain ⟨α, hα0, hαE3⟩ : ∃ α : ℝ, α < 0 ∧ (∀ r : Fin TE3.length, TE3.phase r ≤ α) := by
    rcases Nat.eq_zero_or_pos TE3.length with h0 | hpos
    · exact ⟨-1, by norm_num, fun r ↦ absurd r.2 (by omega)⟩
    · exact ⟨TE3.phase ⟨0, hpos⟩, (hphE3 ⟨0, hpos⟩).trans_lt (hlt0 ⟨k, by omega⟩ (by simp)),
        fun r ↦ TE3.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le r.1))⟩
  have hE12_gtα : σ.slicing.sliceIoi α E12 :=
    ⟨pre12, fun j ↦ hα0.trans_le (hge0 (Fin.castLE hk j) j.2)⟩
  have hE3_leα : σ.slicing.sliceIic α E3 := ⟨TE3, hαE3⟩
  have hE12_le1 := sliceIic_of_distTriang σ.slicing 1 (inv_rot_of_distTriang _ hΔ12)
    (σ.slicing.sliceIic_monotone (by linarith) _ (sliceIic_of_shift_neg_one σ.slicing hE3_leα)) hEle
  let w_le : B ⟶ Ele⟦(1 : ℤ)⟧ := w ≫ pE⟦(1 : ℤ)⟧'
  obtain ⟨w12, hw12⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished _ hΔ12 1) w_le
    (σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic (by linarith)
      (σ.slicing.slice_le_sliceIoi (by linarith : α + 1 < 1) _ hB)
      (sliceIic_of_shift_one σ.slicing hE3_leα) _)
  obtain ⟨Y12, a12, b12, hΔY12_raw⟩ := distinguished_cocone_triangle₁ w12
  have hfac : w12 ≫ (-f12⟦(1 : ℤ)⟧') = w_le := by
    change w_le = w12 ≫ ((-1 : ℤ) • f12⟦(1 : ℤ)⟧') at hw12; simpa using hw12.symm
  let oct2 := someOctahedron' (u₁₂ := w12) (u₂₃ := -f12⟦(1 : ℤ)⟧') hfac hΔY12_raw
    (rot_of_distTriang _ (rot_of_distTriang _ hΔ12)) (rot_of_distTriang _ oct1.mem)
  obtain ⟨u12, w12', hΔY12⟩ :=
    exists_distTriang_of_iso₁ (inv_rot_of_distTriang _ hΔY12_raw) (shiftShiftNeg E12 (1 : ℤ))
  have hY12_gtα := sliceIoi_of_distTriang σ.slicing α hΔY12 hE12_gtα
    (σ.slicing.slice_le_sliceIoi (by linarith) _ hB)
  have hYle_eq := σ.weightedMass_add_of_cutoff α oct2.mem hY12_gtα hE3_leα t
  dsimp [Triangle.rotate] at hYle_eq
  have hY12_le := σ.weightedMass_triangle_le_of_slice_one_Icc hΔY12 hB
    (fun β hβ ↦ ⟨pre12, fun j ↦ hβ.trans_le (hge0 (Fin.castLE hk j) j.2)⟩) hE12_le1 t
  dsimp [E12, Triangle.invRotate] at hY12_le
  rw [hYle_eq, σ.weightedMass_add_of_cutoff α hΔ12 hE12_gtα hE3_leα t]; linarith

private lemma weightedMass_triangle_le_of_slice (σ : BridgelandPreStability D) {E Y B : D} {ψ : ℝ}
    {u : E ⟶ Y} {v : Y ⟶ B} {w : B ⟶ E⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D)
    (hB : σ.slicing.slice ψ B) (t : ℝ) :
    σ.weightedMass Y t ≤ σ.weightedMass E t + σ.weightedMass B t := by
  have hrot := (σ.rotate (1 - ψ)).weightedMass_triangle_le_of_slice_one hΔ
    (by simpa [rotate, Slicing.translate_slice] using hB) t
  rw [σ.weightedMass_rotate, σ.weightedMass_rotate, σ.weightedMass_rotate, ← mul_add] at hrot
  exact le_of_mul_le_mul_left hrot (Real.exp_pos _)

/-- **Distinguished-triangle subadditivity of $t$-weighted Bridgeland mass** (Ikeda, Prop. 3.3):
for every distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` and `t : ℝ`,
`σ.weightedMass Y t ≤ σ.weightedMass X t + σ.weightedMass Z t`. -/
theorem weightedMass_triangle_le (σ : BridgelandPreStability D) {X Y Z : D}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D) (t : ℝ) :
    σ.weightedMass Y t ≤ σ.weightedMass X t + σ.weightedMass Z t := by
  suffices ∀ (m : ℕ) {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D →
      ∀ (TZ : HarderNarasimhanTower σ.slicing.slice Z), TZ.length = m →
        σ.weightedMass Y t ≤ σ.weightedMass X t + σ.weightedMass Z t from
    this (σ.slicing.exists_harderNarasimhan Z).some.length hΔ _ rfl
  intro m; induction m with
  | zero =>
    intro X Y Z u v w hΔ TZ hm
    have hZ0 : IsZero Z :=
      by_contra fun hZ ↦ (hm ▸ (σ.slicing.tower_length_pos_iff TZ).mpr hZ).false
    have eXY : X ≅ Y := Triangle.obj₁IsoObj₂OfIsZero₃ hΔ hZ0
    rw [σ.weightedMass_congr eXY.symm t, (σ.weightedMass_eq_zero_iff t).mpr hZ0, add_zero]
  | succ m ih =>
    intro X Y Z u v w hΔ TZ hm
    obtain ⟨uZ, pZA, hΔZ⟩ := exists_terminal_tower_triangle TZ m hm
    obtain ⟨Y', a, b, hΔY⟩ := distinguished_cocone_triangle₁ (v ≫ pZA)
    let oct := someOctahedron' (u₁₂ := v) (u₂₃ := pZA) rfl hΔ hΔZ hΔY
    let preTZ := prefixTowerMG TZ m (by omega)
    have hIH := ih oct.mem preTZ rfl
    have hstep := σ.weightedMass_triangle_le_of_slice hΔY (TZ.grade_mem ⟨m, by omega⟩) t
    have hmassZ := σ.weightedMass_snoc_of_slice hΔZ
      ⟨preTZ, fun j ↦ TZ.phase_strictAnti (Fin.mk_lt_mk.mpr j.isLt)⟩ (TZ.grade_mem ⟨m, by omega⟩) t
    change σ.weightedMass Z t = _ + _ at hmassZ; change σ.weightedMass Y' t ≤ _ + _ at hIH; linarith

private lemma weightedMass_biprod_of_slice (σ : BridgelandPreStability D) {φ : ℝ} {A B : D}
    (hA : σ.slicing.slice φ A) (hB : σ.slicing.slice φ B) (t : ℝ) :
    σ.slicing.slice φ (A ⊞ B) ∧
      σ.weightedMass (A ⊞ B) t = σ.weightedMass A t + σ.weightedMass B t := by
  have hAB : σ.slicing.slice φ (A ⊞ B) :=
    slice_of_forall_sliceIoi_and_sliceIic σ.slicing
      (fun α hα ↦ sliceIoi_of_distTriang σ.slicing α (binaryBiproductTriangle_distinguished A B)
        (σ.slicing.slice_le_sliceIoi hα _ hA) (σ.slicing.slice_le_sliceIoi hα _ hB))
      (sliceIic_of_distTriang σ.slicing φ (binaryBiproductTriangle_distinguished A B)
        (σ.slicing.slice_le_sliceIic le_rfl _ hA) (σ.slicing.slice_le_sliceIic le_rfl _ hB))
  refine ⟨hAB, ?_⟩
  have h0 := TauCeti.TriangulatedK0.of_distTriang (binaryBiproductTriangle_distinguished A B)
  dsimp [binaryBiproductTriangle] at h0
  obtain ⟨hreAB, himAB⟩ := σ.charge_polar_of_slice hAB
  obtain ⟨hreA, himA⟩ := σ.charge_polar_of_slice hA
  obtain ⟨hreB, himB⟩ := σ.charge_polar_of_slice hB
  have hre_sum := congrArg Complex.re (congrArg σ.charge h0)
  have him_sum := congrArg Complex.im (congrArg σ.charge h0)
  rw [map_add, Complex.add_re, hreAB, hreA, hreB] at hre_sum
  rw [map_add, Complex.add_im, himAB, himA, himB] at him_sum
  have hnorm_add : ‖σ.charge (TauCeti.TriangulatedK0.of (A ⊞ B))‖ =
      ‖σ.charge (TauCeti.TriangulatedK0.of A)‖ + ‖σ.charge (TauCeti.TriangulatedK0.of B)‖ := by
    have h1 := congrArg (· * Real.cos (Real.pi * φ)) hre_sum
    have h2 := congrArg (· * Real.sin (Real.pi * φ)) him_sum
    have h3 : (‖σ.charge (TauCeti.TriangulatedK0.of (A ⊞ B))‖ -
        (‖σ.charge (TauCeti.TriangulatedK0.of A)‖ + ‖σ.charge (TauCeti.TriangulatedK0.of B)‖)) *
        (Real.cos (Real.pi * φ) ^ 2 + Real.sin (Real.pi * φ) ^ 2) = 0 := by linarith
    rw [Real.cos_sq_add_sin_sq, mul_one, sub_eq_zero] at h3; exact h3
  rw [σ.weightedMass_of_slice hAB t, σ.weightedMass_of_slice hA t, σ.weightedMass_of_slice hB t,
    hnorm_add, add_mul]

/-- **Biproduct additivity of $t$-weighted Bridgeland mass**:
`σ.weightedMass (X ⊞ Y) t = σ.weightedMass X t + σ.weightedMass Y t`. -/
theorem weightedMass_biprod (σ : BridgelandPreStability D) (X Y : D) (t : ℝ) :
    σ.weightedMass (X ⊞ Y) t = σ.weightedMass X t + σ.weightedMass Y t := by
  suffices ∀ (n : ℕ) (X Y : D),
      (σ.slicing.exists_harderNarasimhan X).some.length +
        (σ.slicing.exists_harderNarasimhan Y).some.length ≤ n →
      σ.weightedMass (X ⊞ Y) t = σ.weightedMass X t + σ.weightedMass Y t from this _ X Y le_rfl
  intro n; induction n with
  | zero =>
    intro X Y hn
    have hX0 : IsZero X := by_contra fun h ↦ by
      have := (σ.slicing.tower_length_pos_iff (σ.slicing.exists_harderNarasimhan X).some).mpr h
      omega
    have hY0 : IsZero Y := by_contra fun h ↦ by
      have := (σ.slicing.tower_length_pos_iff (σ.slicing.exists_harderNarasimhan Y).some).mpr h
      omega
    have hXY0 : IsZero (X ⊞ Y) :=
      Triangle.isZero₂_of_isZero₁₃ _ (binaryBiproductTriangle_distinguished X Y) hX0 hY0
    rw [(σ.weightedMass_eq_zero_iff t).mpr hX0, (σ.weightedMass_eq_zero_iff t).mpr hY0,
      (σ.weightedMass_eq_zero_iff t).mpr hXY0, add_zero]
  | succ n ih =>
    intro X Y hn
    by_cases hX : IsZero X
    · have e : X ⊞ Y ≅ Y :=
        Triangle.obj₂IsoObj₃OfIsZero₁ (binaryBiproductTriangle_distinguished X Y) hX
      rw [σ.weightedMass_congr e t, (σ.weightedMass_eq_zero_iff t).mpr hX, zero_add]
    · by_cases hY : IsZero Y
      · have e : X ≅ X ⊞ Y :=
          Triangle.obj₁IsoObj₂OfIsZero₃ (binaryBiproductTriangle_distinguished X Y) hY
        rw [σ.weightedMass_congr e.symm t, (σ.weightedMass_eq_zero_iff t).mpr hY, add_zero]
      · wlog hle : σ.slicing.topPhase Y hY ≤ σ.slicing.topPhase X hX generalizing X Y
        · rw [σ.weightedMass_congr (biprod.braiding X Y) t, add_comm]
          exact this Y X (by omega) hY hX (le_of_not_ge hle)
        have hsplit : ∀ {Z : D} (hZ : ¬ IsZero Z),
            ∃ (A Z' : D) (u : A ⟶ Z) (v : Z ⟶ Z') (w : Z' ⟶ A⟦(1 : ℤ)⟧)
              (c : ℝ), Triangle.mk u v w ∈ distTriang D ∧
              σ.slicing.slice (σ.slicing.topPhase Z hZ) A ∧ c < σ.slicing.topPhase Z hZ ∧
              σ.slicing.sliceIic c Z' ∧ (σ.slicing.exists_harderNarasimhan Z').some.length =
                (σ.slicing.exists_harderNarasimhan Z).some.length - 1 ∧
              σ.weightedMass Z t = σ.weightedMass A t + σ.weightedMass Z' t := fun {Z} hZ ↦ by
          let TZ := (σ.slicing.exists_harderNarasimhan Z).some
          have hm : 0 < TZ.length := (σ.slicing.tower_length_pos_iff TZ).mpr hZ
          obtain ⟨Z', f, g, h, TZ', hlen', hΔ', hph'⟩ := TZ.exists_split_triangle 1 hm
          have hIso0 : IsIso (TZ.mor₂ ⟨0, hm⟩) :=
            (Triangle.isZero₁_iff_isIso₂ _ (TZ.distinguished ⟨0, hm⟩)).mp TZ.isZero_zero
          have hA : σ.slicing.slice (σ.slicing.topPhase Z hZ) (TZ.obj ⟨1, Nat.succ_lt_succ hm⟩) :=
            (σ.slicing.slice _).prop_of_iso (asIso (TZ.mor₂ ⟨0, hm⟩)).symm (TZ.grade_mem ⟨0, hm⟩)
          obtain ⟨c, hc, hZ'le⟩ : ∃ c < σ.slicing.topPhase Z hZ, σ.slicing.sliceIic c Z' := by
            rcases Nat.eq_zero_or_pos TZ'.length with h0 | hp
            · exact ⟨σ.slicing.topPhase Z hZ - 1, by linarith, ⟨TZ', fun r ↦ absurd r.2 (by omega)⟩⟩
            · exact ⟨TZ'.phase ⟨0, hp⟩,
                (hph' ⟨0, hp⟩).trans_lt (TZ.phase_strictAnti (Fin.mk_lt_mk.mpr (by omega))),
                ⟨TZ', fun r ↦ TZ'.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le r.1))⟩⟩
          exact ⟨_, Z', f, g, h, c, hΔ', hA, hc, hZ'le,
            (σ.slicing.tower_length_eq _ TZ').trans hlen',
            σ.weightedMass_add_of_cutoff c hΔ' (σ.slicing.slice_le_sliceIoi hc _ hA) hZ'le t⟩
        have hlenX :=
          (σ.slicing.tower_length_pos_iff (σ.slicing.exists_harderNarasimhan X).some).mpr hX
        have hlenY :=
          (σ.slicing.tower_length_pos_iff (σ.slicing.exists_harderNarasimhan Y).some).mpr hY
        obtain ⟨AX, X', uX, vX, wX, cX, hΔX, hAX, hcX, hX'le, hlenX', hmassX⟩ := hsplit hX
        rcases hle.lt_or_eq with hlt | heq
        · let c := max cX (σ.slicing.topPhase Y hY)
          have hYle : σ.slicing.sliceIic c Y := ⟨(σ.slicing.exists_harderNarasimhan Y).some, fun j ↦
            ((σ.slicing.exists_harderNarasimhan Y).some.phase_strictAnti.antitone
              (Fin.mk_le_mk.mpr (Nat.zero_le j.1))).trans (le_max_right _ _)⟩
          obtain ⟨a, b, d, hT⟩ := exists_distTriang_biprod hΔX (contractible_distinguished₁ Y)
          have e1 : AX ⊞ (0 : D) ≅ AX :=
            { hom := biprod.fst, inv := biprod.inl,
              hom_inv_id := by ext; simp, inv_hom_id := by simp }
          obtain ⟨u', w', hT'⟩ := exists_distTriang_of_iso₁ hT e1
          have h1 := σ.weightedMass_add_of_cutoff c hT'
            (σ.slicing.slice_le_sliceIoi (max_lt hcX hlt) _ hAX)
            (sliceIic_of_distTriang σ.slicing c (binaryBiproductTriangle_distinguished X' Y)
              (σ.slicing.sliceIic_monotone (le_max_left _ _) _ hX'le) hYle) t
          dsimp at h1; rw [h1, ih X' Y (by omega), hmassX]; ring
        · obtain ⟨AY, Y', uY, vY, wY, cY, hΔY, hAY, hcY, hY'le, hlenY', hmassY⟩ := hsplit hY
          let c := max cX cY
          obtain ⟨a, b, d, hT⟩ := exists_distTriang_biprod hΔX hΔY
          obtain ⟨hAXY_slice, hmassAXY⟩ := σ.weightedMass_biprod_of_slice hAX (heq ▸ hAY) t
          rw [σ.weightedMass_add_of_cutoff c hT
            (σ.slicing.slice_le_sliceIoi (max_lt hcX (heq ▸ hcY)) _ hAXY_slice)
            (sliceIic_of_distTriang σ.slicing c (binaryBiproductTriangle_distinguished X' Y')
              (σ.slicing.sliceIic_monotone (le_max_left _ _) _ hX'le)
              (σ.slicing.sliceIic_monotone (le_max_right _ _) _ hY'le)) t,
            hmassAXY, ih X' Y' (by omega), hmassX, hmassY]; ring

/-- Direct-summand monotonicity of $t$-weighted Bridgeland mass. -/
theorem weightedMass_le_biprod_left (σ : BridgelandPreStability D) (X Y : D) (t : ℝ) :
    σ.weightedMass X t ≤ σ.weightedMass (X ⊞ Y) t := by
  rw [σ.weightedMass_biprod]; linarith [σ.weightedMass_nonneg Y t]

/-- **Ikeda's mass–complexity inequality** (Ikeda, Prop. 3.4): whenever `complexity E₁ E₂ t < ⊤`,
`ENNReal.ofReal (σ.weightedMass E₂ t) ≤ complexity E₁ E₂ t * ENNReal.ofReal (σ.weightedMass E₁ t)`.
-/
theorem weightedMass_le_complexity_mul (σ : BridgelandPreStability D) {E₁ E₂ : D} {t : ℝ}
    (h12 : complexity E₁ E₂ t < ⊤) :
    ENNReal.ofReal (σ.weightedMass E₂ t) ≤
      complexity E₁ E₂ t * ENNReal.ofReal (σ.weightedMass E₁ t) := by
  by_cases h2 : IsZero E₂
  · simp [(σ.weightedMass_eq_zero_iff t).mpr h2]
  · obtain ⟨T0⟩ := (complexity_lt_top_iff E₁ E₂ t).mp h12
    have : Nonempty (ExtensionTower E₁ E₂) := ⟨T0⟩
    rw [complexity_of_not_isZero E₁ h2, ENNReal.iInf_mul (fun h ↦ (ENNReal.ofReal_ne_top h).elim)]
    refine le_iInf fun T ↦ ?_
    have htower : ∀ (j : ℕ) (hj : j ≤ T.shifts.length),
        ENNReal.ofReal (σ.weightedMass (T.obj ⟨j, Nat.lt_succ_of_le hj⟩) t) ≤
          ((T.shifts.take j).map fun n : ℤ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * t))).sum *
            ENNReal.ofReal (σ.weightedMass E₁ t) := fun j ↦ by
      induction j with
      | zero => intro _; simp [(σ.weightedMass_eq_zero_iff t).mpr T.isZero_zero]
      | succ j ih =>
        intro hj
        refine ((ENNReal.ofReal_le_ofReal (σ.weightedMass_triangle_le
          (T.distTriang_step ⟨j, hj⟩) t)).trans_eq
            (ENNReal.ofReal_add (σ.weightedMass_nonneg _ t) (σ.weightedMass_nonneg _ t))).trans ?_
        rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, add_mul]
        refine add_le_add (ih (Nat.le_of_succ_le hj)) (le_of_eq ?_)
        have hidx : T.shifts[(⟨j, hj⟩ : Fin T.shifts.length)] = T.shifts[j] := rfl
        rw [hidx, σ.weightedMass_shift, ENNReal.ofReal_mul (Real.exp_pos _).le]
    obtain ⟨F, ⟨e⟩⟩ := T.exists_summand
    have hlast := htower T.shifts.length le_rfl
    rw [List.take_length, ← ExtensionTower.weight_def] at hlast
    exact (ENNReal.ofReal_le_ofReal ((σ.weightedMass_congr e t).symm ▸
      σ.weightedMass_le_biprod_left E₂ F t)).trans hlast

end BridgelandPreStability
end WeightedMassSubadditivity

/-! ### Concrete `[Nontrivial]` witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` -/

section ConcreteMassGrowthWitnesses

attribute [local instance] HasDerivedCategory.standard

local instance instEssentiallySmallBoundedDerivedRatMass :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- Concrete `[Nontrivial]` semistable charge floor witness: `boundedDerivedRatPreStability` on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` satisfies `HasSemistableChargeFloor` with floor
equal to the central charge magnitude of the generator of `K₀(Dᵇ(FGModuleCat.{0} ℚ)) ≃+ ℤ`. -/
theorem hasSemistableChargeFloor_boundedDerivedRatPreStability :
    boundedDerivedRatPreStability.HasSemistableChargeFloor := by
  let e : TauCeti.TriangulatedK0 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) ≃+ ℤ :=
    (TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ)).symm.trans
      (TauCeti.AbelianK0.finrankEquiv (k := ℚ))
  let x₀ := e.symm 1
  have hgen : ∀ x, x = (e x) • x₀ := fun x ↦ by
    apply e.injective; simp [x₀, map_zsmul]
  have hx₀_ne : boundedDerivedRatPreStability.charge x₀ ≠ 0 := fun h0 ↦ by
    have hline_pos : 0 < ‖boundedDerivedRatPreStability.charge
        (TauCeti.TriangulatedK0.of boundedDerivedRatLineObj)‖ := by
      have hm := (boundedDerivedRatPreStability.weightedMass_pos_iff 0).mpr
        hasSupportProperty_boundedDerivedRatPreStability.1
      simpa [boundedDerivedRatPreStability.weightedMass_of_slice
        hasSupportProperty_boundedDerivedRatPreStability.2.1 0] using hm
    have hline_zero : boundedDerivedRatPreStability.charge
        (TauCeti.TriangulatedK0.of boundedDerivedRatLineObj) = 0 := by
      rw [hgen (TauCeti.TriangulatedK0.of boundedDerivedRatLineObj), map_zsmul, h0, smul_zero]
    rw [hline_zero, norm_zero] at hline_pos
    exact lt_irrefl 0 hline_pos
  rw [BridgelandPreStability.hasSemistableChargeFloor_iff]
  refine ⟨‖boundedDerivedRatPreStability.charge x₀‖, norm_pos_iff.mpr hx₀_ne,
    fun φ A hslice hA ↦ ?_⟩
  obtain ⟨m, hm, hZ⟩ := boundedDerivedRatPreStability.exists_pos_charge_eq φ hslice hA
  have hA_ne : boundedDerivedRatPreStability.charge (TauCeti.TriangulatedK0.of A) ≠ 0 := by
    rw [hZ]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') (Complex.exp_ne_zero _)
  set k : ℤ := e (TauCeti.TriangulatedK0.of A)
  have hk_ne : k ≠ 0 := fun hk0 ↦ hA_ne <| by
    rw [hgen (TauCeti.TriangulatedK0.of A), show e (TauCeti.TriangulatedK0.of A) = 0 from hk0,
      zero_zsmul, map_zero]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    exact_mod_cast this
  have hnorm : ‖boundedDerivedRatPreStability.charge (TauCeti.TriangulatedK0.of A)‖ =
      |(k : ℝ)| * ‖boundedDerivedRatPreStability.charge x₀‖ := by
    conv_lhs => rw [hgen (TauCeti.TriangulatedK0.of A)]
    change ‖boundedDerivedRatPreStability.charge (k • x₀)‖ = _
    rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
  rw [hnorm]
  exact le_mul_of_one_le_left (norm_nonneg _) hk1

/-- Concrete `[Nontrivial]` weighted-mass witness on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`:
shifting `ℚ[0]` by `m : ℤ` multiplies its `t`-weighted Bridgeland mass by `exp ((m + 1) * t)` and
remains strictly positive. -/
theorem weightedMass_boundedDerivedRatLineObj_shift (m : ℤ) (t : ℝ) :
    boundedDerivedRatPreStability.weightedMass (boundedDerivedRatLineObj⟦m⟧) t =
      Real.exp (((m : ℝ) + 1) * t) *
        ‖boundedDerivedRatPreStability.charge
          (TauCeti.TriangulatedK0.of boundedDerivedRatLineObj)‖ ∧
    0 < boundedDerivedRatPreStability.weightedMass (boundedDerivedRatLineObj⟦m⟧) t := by
  have hslice := hasSupportProperty_boundedDerivedRatPreStability.2.1
  have hnz := hasSupportProperty_boundedDerivedRatPreStability.1
  have hval : boundedDerivedRatPreStability.weightedMass (boundedDerivedRatLineObj⟦m⟧) t =
      Real.exp (((m : ℝ) + 1) * t) *
        ‖boundedDerivedRatPreStability.charge
          (TauCeti.TriangulatedK0.of boundedDerivedRatLineObj)‖ := by
    rw [boundedDerivedRatPreStability.weightedMass_shift,
      boundedDerivedRatPreStability.weightedMass_of_slice hslice t, ← mul_assoc,
      mul_right_comm, ← Real.exp_add]
    congr 2; ring
  have hpos_ch : 0 < ‖boundedDerivedRatPreStability.charge
      (TauCeti.TriangulatedK0.of boundedDerivedRatLineObj)‖ := by
    have hm := (boundedDerivedRatPreStability.weightedMass_pos_iff 0).mpr hnz
    simpa [boundedDerivedRatPreStability.weightedMass_of_slice hslice 0] using hm
  exact ⟨hval, hval ▸ mul_pos (Real.exp_pos _) hpos_ch⟩

end ConcreteMassGrowthWitnesses

end CategoryTheory.Triangulated

