module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Induced

/-!
# Algebraic and `ℚ`-Model Metrics and Model Functions

Defines algebraic (`ℤ`) and `ℚ`-model metrics, their semipositive variants, and `ℤ`- and `ℚ`-model
functions on `X^{\mathrm{an}}`, proves power/isomorphism/constant-twist invariance, and gives
(under standard Lean axioms) base-case, dimension-1, and sharpness witnesses on `Spec K`, `ℙ¹_K`,
and
`𝔸¹_K`.

## Main declarations

- `AlgebraicGeometry.IsAlgebraicModelMetric`,
  `AlgebraicGeometry.IsAlgebraicSemipositiveModelMetric`: algebraic (`ℤ`) model and semipositive
  model metrics.
- `AlgebraicGeometry.IsModelMetric`, `AlgebraicGeometry.IsSemipositiveModelMetric`: `ℚ`-model and
  `ℚ`-semipositive model metrics.
- `AlgebraicGeometry.zModelFunctions`, `AlgebraicGeometry.modelFunctions`: `ℤ`- and `ℚ`-model
  functions on `X^{\mathrm{an}}`.
- `AlgebraicGeometry.isModelMetric_pow_iff`, `isSemipositiveModelMetric_pow_iff`,
  `mem_modelFunctions_iff_exists_nat_smul`, `add_const_rat_mul_log_norm_mem_modelFunctions`:
  structural properties of model metrics and model functions.
- `AlgebraicGeometry.isAlgebraicSemipositiveModelMetric_trivialMetric_projectiveLine`,
  `AlgebraicGeometry.zero_mem_modelFunctions_projectiveLine`: proved under standard Lean axioms,
  dimension-1 positive
  witnesses on `ℙ¹_K`.
- `AlgebraicGeometry.dense_modelFunctions_spec_self`,
  `AlgebraicGeometry.not_dense_modelFunctions_spec_self_of_trivial`,
  `AlgebraicGeometry.not_dense_modelFunctions_affineLine`: proved under standard Lean axioms,
  base-case and sharpness
  witnesses for Gubler density.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal TensorProduct

namespace AlgebraicGeometry

open ModelMetric

section ModelMetricsAndFunctions

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- An **algebraic (`ℤ`-model) metric** on `L` is induced by an invertible sheaf `ℒ` on some proper
flat model `(𝒳, j)` of `X` over `Spec K°`. -/
def IsAlgebraicModelMetric {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) : Prop :=
  ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
    (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
    (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L),
    IsInducedByModel h𝒳 ℒ e m

/-- An **algebraic semipositive (`ℤ`-model) metric** on `L` is induced by a vertically nef
invertible sheaf `ℒ` on some proper flat model `(𝒳, j)` of `X` over `Spec K°`. -/
def IsAlgebraicSemipositiveModelMetric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) : Prop :=
  ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
    (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
    (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L),
    IsVerticallyNefOver K 𝒳 ℒ ∧ IsInducedByModel h𝒳 ℒ e m

/-- A **(`ℚ`-)model metric** on `L` is a continuous metric whose `n`-th tensor power is an
algebraic model metric for some integer `n ≥ 1`. -/
def IsModelMetric {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsAlgebraicModelMetric K (m.pow n)

/-- A **semipositive (`ℚ`-)model metric** on `L` is a continuous metric whose `n`-th tensor power
is an algebraic semipositive model metric for some integer `n ≥ 1`. -/
def IsSemipositiveModelMetric {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsAlgebraicSemipositiveModelMetric K (m.pow n)

/-- Definitional unfolding of `IsAlgebraicModelMetric`. -/
theorem isAlgebraicModelMetric_def {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsAlgebraicModelMetric K m =
      ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
        (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
        (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L),
        IsInducedByModel h𝒳 ℒ e m := by rfl

/-- Characterization of algebraic (`ℤ`-)model metrics as metrics induced by an invertible sheaf on
some proper flat model of `X`. -/
theorem isAlgebraicModelMetric_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsAlgebraicModelMetric K m ↔
      ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
        (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
        (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L),
        IsInducedByModel h𝒳 ℒ e m := by rfl

/-- Definitional unfolding of `IsAlgebraicSemipositiveModelMetric`. -/
theorem isAlgebraicSemipositiveModelMetric_def {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsAlgebraicSemipositiveModelMetric K m =
      ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
        (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
        (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L),
        IsVerticallyNefOver K 𝒳 ℒ ∧ IsInducedByModel h𝒳 ℒ e m := by rfl

/-- Characterization of algebraic semipositive (`ℤ`-)model metrics as metrics induced by a
vertically nef invertible sheaf on some proper flat model of `X`. -/
theorem isAlgebraicSemipositiveModelMetric_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsAlgebraicSemipositiveModelMetric K m ↔
      ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
        (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
        (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L),
        IsVerticallyNefOver K 𝒳 ℒ ∧ IsInducedByModel h𝒳 ℒ e m := by rfl

/-- Definitional unfolding of `IsModelMetric`. -/
theorem isModelMetric_def {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    IsModelMetric K m = ∃ n : ℕ, 0 < n ∧ IsAlgebraicModelMetric K (m.pow n) := by rfl

/-- Characterization of `ℚ`-model metrics via algebraic modelness of a positive tensor power. -/
@[grind =]
theorem isModelMetric_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    IsModelMetric K m ↔ ∃ n : ℕ, 0 < n ∧ IsAlgebraicModelMetric K (m.pow n) := by rfl

/-- Definitional unfolding of `IsSemipositiveModelMetric`. -/
theorem isSemipositiveModelMetric_def {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsSemipositiveModelMetric K m =
      ∃ n : ℕ, 0 < n ∧ IsAlgebraicSemipositiveModelMetric K (m.pow n) := by rfl

/-- Characterization of `ℚ`-semipositive model metrics via algebraic semipositive modelness of a
positive tensor power. -/
@[grind =]
theorem isSemipositiveModelMetric_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsSemipositiveModelMetric K m ↔
      ∃ n : ℕ, 0 < n ∧ IsAlgebraicSemipositiveModelMetric K (m.pow n) := by rfl

variable {K}

/-- Algebraic (`ℤ`-)model metrics are preserved under isomorphism of invertible sheaves. -/
theorem IsAlgebraicModelMetric.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L L' : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsAlgebraicModelMetric K m)
    (e' : L ≅ L') : IsAlgebraicModelMetric K (m.ofIso e') := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hind⟩ := hm
  exact ⟨𝒳, inferInstance, j, h𝒳, ℒ, e ≪≫ e', hind.ofIso e'⟩

/-- Algebraic semipositive (`ℤ`-)model metrics are preserved under isomorphism of invertible
sheaves. -/
theorem IsAlgebraicSemipositiveModelMetric.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L L' : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsAlgebraicSemipositiveModelMetric K m) (e' : L ≅ L') :
    IsAlgebraicSemipositiveModelMetric K (m.ofIso e') := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hnef, hind⟩ := hm
  exact ⟨𝒳, inferInstance, j, h𝒳, ℒ, e ≪≫ e', hnef, hind.ofIso e'⟩

/-- Every algebraic semipositive model metric is an algebraic model metric. -/
theorem IsAlgebraicSemipositiveModelMetric.isAlgebraicModelMetric {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsAlgebraicSemipositiveModelMetric K m) : IsAlgebraicModelMetric K m := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, _, hind⟩ := hm
  exact ⟨𝒳, inferInstance, j, h𝒳, ℒ, e, hind⟩

/-- Every `ℕ`-tensor power of an algebraic model metric is an algebraic model metric. -/
theorem IsAlgebraicModelMetric.pow {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsAlgebraicModelMetric K m) (n : ℕ) :
    IsAlgebraicModelMetric K (m.pow n) := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hind⟩ := hm
  obtain ⟨e_n, hind_n⟩ := hind.pow n
  exact ⟨𝒳, inferInstance, j, h𝒳, ℒ.npow n, e_n, hind_n⟩

/-- Every `ℕ`-tensor power of an algebraic semipositive model metric is an algebraic semipositive
model metric. -/
theorem IsAlgebraicSemipositiveModelMetric.pow {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsAlgebraicSemipositiveModelMetric K m) (n : ℕ) :
    IsAlgebraicSemipositiveModelMetric K (m.pow n) := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hnef, hind⟩ := hm
  obtain ⟨e_n, hind_n⟩ := hind.pow n
  exact ⟨𝒳, inferInstance, j, h𝒳, ℒ.npow n, e_n, hnef.pow K n, hind_n⟩

/-- Every algebraic (`ℤ`-)model metric is a `ℚ`-model metric. -/
theorem IsAlgebraicModelMetric.isModelMetric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsAlgebraicModelMetric K m) :
    IsModelMetric K m :=
  ⟨1, Nat.one_pos, by rw [pow_one_eq_ofIso]; exact hm.ofIso _⟩

/-- Every algebraic semipositive (`ℤ`-)model metric is a `ℚ`-semipositive model metric. -/
theorem IsAlgebraicSemipositiveModelMetric.isSemipositiveModelMetric {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsAlgebraicSemipositiveModelMetric K m) : IsSemipositiveModelMetric K m :=
  ⟨1, Nat.one_pos, by rw [pow_one_eq_ofIso]; exact hm.ofIso _⟩

/-- Every `ℚ`-semipositive model metric is a `ℚ`-model metric. -/
theorem IsSemipositiveModelMetric.isModelMetric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsSemipositiveModelMetric K m) :
    IsModelMetric K m := by
  obtain ⟨n, hn, halg⟩ := hm
  exact ⟨n, hn, halg.isAlgebraicModelMetric⟩

omit [IsUltrametricDist K] in
private lemma pow_pow_comm_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (k n : ℕ) :
    (m.pow k).pow n = ((m.pow n).pow k).ofIso
      (powMulIso L n k ≪≫ eqToIso (congrArg L.npow (Nat.mul_comm n k)) ≪≫
        (powMulIso L k n).symm) := by
  rw [← ContinuousMetric.ofIso_ofIso, ← ContinuousMetric.ofIso_ofIso, pow_mul_eq_ofIso,
    ofIso_eqToIso_pow m (Nat.mul_comm n k), ← pow_mul_eq_ofIso m k n, ContinuousMetric.ofIso_ofIso,
    Iso.self_symm_id, ContinuousMetric.ofIso_refl]

/-- A metric is a `ℚ`-model metric if and only if any positive tensor power `m.pow k` is. -/
theorem isModelMetric_pow_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) {k : ℕ} (hk : 0 < k) :
    IsModelMetric K (m.pow k) ↔ IsModelMetric K m := by
  refine ⟨fun ⟨n, hn, halg⟩ ↦ ?_, fun ⟨n, hn, halg⟩ ↦ ?_⟩
  · refine ⟨k * n, Nat.mul_pos hk hn, ?_⟩
    rw [← pow_mul_eq_ofIso m k n]
    exact halg.ofIso _
  · refine ⟨n, hn, ?_⟩
    rw [pow_pow_comm_ofIso m k n]
    exact (halg.pow k).ofIso _

/-- A metric is a `ℚ`-semipositive model metric if and only if any positive tensor power is. -/
theorem isSemipositiveModelMetric_pow_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) {k : ℕ} (hk : 0 < k) :
    IsSemipositiveModelMetric K (m.pow k) ↔ IsSemipositiveModelMetric K m := by
  refine ⟨fun ⟨n, hn, halg⟩ ↦ ?_, fun ⟨n, hn, halg⟩ ↦ ?_⟩
  · refine ⟨k * n, Nat.mul_pos hk hn, ?_⟩
    rw [← pow_mul_eq_ofIso m k n]
    exact halg.ofIso _
  · refine ⟨n, hn, ?_⟩
    rw [pow_pow_comm_ofIso m k n]
    exact (halg.pow k).ofIso _

private noncomputable def powCongrIso {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂) :
    ∀ n : ℕ, L₁.npow n ≅ L₂.npow n
  | 0 => Iso.refl _
  | n + 1 => tensorCongrRight e ≪≫ tensorCongrLeft (powCongrIso e n)

omit [IsUltrametricDist K] in
private lemma pow_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) (m : ContinuousMetric K L₁) (n : ℕ) :
    (m.ofIso e).pow n = (m.pow n).ofIso (powCongrIso e n) := by
  induction n with
  | zero =>
    change ContinuousMetric.trivialMetric K X =
      (ContinuousMetric.trivialMetric K X).ofIso (Iso.refl _)
    exact (ContinuousMetric.ofIso_refl _).symm
  | succ n ih =>
    change ((m.ofIso e).pow n).tensorProduct (m.ofIso e) = _
    rw [ih, tensorProduct_ofIso_left, tensorProduct_ofIso_right, ContinuousMetric.ofIso_ofIso]
    rfl

/-- `ℚ`-model metrics are preserved under isomorphism of invertible sheaves. -/
theorem IsModelMetric.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))] {L L' : InvertibleSheaf X}
    {m : ContinuousMetric K L} (hm : IsModelMetric K m) (e : L ≅ L') :
    IsModelMetric K (m.ofIso e) := by
  obtain ⟨n, hn, halg⟩ := hm
  exact ⟨n, hn, by rw [pow_ofIso]; exact halg.ofIso _⟩

/-- `ℚ`-semipositive model metrics are preserved under isomorphism of invertible sheaves. -/
theorem IsSemipositiveModelMetric.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L L' : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsSemipositiveModelMetric K m)
    (e : L ≅ L') : IsSemipositiveModelMetric K (m.ofIso e) := by
  obtain ⟨n, hn, halg⟩ := hm
  exact ⟨n, hn, by rw [pow_ofIso]; exact halg.ofIso _⟩

/-- Twisting an algebraic model metric by the constant `Real.log ‖(a : K)‖` (`a : Kˣ`) yields an
algebraic model metric. -/
theorem IsAlgebraicModelMetric.twist_const_log_norm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsAlgebraicModelMetric K m) (a : Kˣ) :
    IsAlgebraicModelMetric K (m.twist (ContinuousMap.const _ (Real.log ‖(a : K)‖))) := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hind⟩ := hm
  obtain ⟨e', hind'⟩ := hind.twist_const_log_norm a
  exact ⟨𝒳, inferInstance, j, h𝒳, ℒ, e', hind'⟩

/-- Twisting an algebraic semipositive model metric by the constant `Real.log ‖(a : K)‖` (`a : Kˣ`)
preserves semipositivity. -/
theorem IsAlgebraicSemipositiveModelMetric.twist_const_log_norm {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsAlgebraicSemipositiveModelMetric K m) (a : Kˣ) :
    IsAlgebraicSemipositiveModelMetric K
      (m.twist (ContinuousMap.const _ (Real.log ‖(a : K)‖))) := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hnef, hind⟩ := hm
  obtain ⟨e', hind'⟩ := hind.twist_const_log_norm a
  exact ⟨𝒳, inferInstance, j, h𝒳, ℒ, e', hnef, hind'⟩

omit [IsUltrametricDist K] in
private lemma nsmul_const_rat_mul_log_norm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (n : ℕ) (q : ℚ) (a : Kˣ) :
    (n * q.den) • ContinuousMap.const (X.BerkovichAnalytification K)
      ((q : ℝ) * Real.log ‖(a : K)‖) =
      ContinuousMap.const _ (Real.log ‖((a ^ (n * q.num) : Kˣ) : K)‖) := by
  ext p
  have hnorm : ‖((a ^ (n * q.num) : Kˣ) : K)‖ = ‖(a : K)‖ ^ (n * q.num) := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]
  rw [ContinuousMap.const_apply, hnorm, Real.log_zpow]
  simp only [nsmul_eq_mul, ContinuousMap.coe_mul, ContinuousMap.coe_natCast, Pi.mul_apply,
    Pi.natCast_apply, ContinuousMap.const_apply, Rat.cast_def, Nat.cast_mul, Int.cast_mul,
    Int.cast_natCast]
  have hd0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  field_simp [hd0]

/-- Twisting a `ℚ`-model metric by any rational multiple `q * log ‖a‖` (`a : Kˣ`) yields a
`ℚ`-model metric. -/
theorem IsModelMetric.twist_const_rat_mul_log_norm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsModelMetric K m) (q : ℚ) (a : Kˣ) :
    IsModelMetric K (m.twist (ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖))) := by
  obtain ⟨n, hn, halg⟩ := hm
  have hpow : IsAlgebraicModelMetric K (m.pow (n * q.den)) := by
    rw [← pow_mul_eq_ofIso m n q.den]; exact (halg.pow q.den).ofIso _
  refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
  rw [ContinuousMetric.pow_twist, nsmul_const_rat_mul_log_norm]
  exact hpow.twist_const_log_norm (a ^ (n * q.num))

/-- Twisting a `ℚ`-semipositive model metric by any rational multiple `q * log ‖a‖` (`a : Kˣ`)
preserves semipositivity. -/
theorem IsSemipositiveModelMetric.twist_const_rat_mul_log_norm {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsSemipositiveModelMetric K m) (q : ℚ) (a : Kˣ) :
    IsSemipositiveModelMetric K
      (m.twist (ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖))) := by
  obtain ⟨n, hn, halg⟩ := hm
  have hpow : IsAlgebraicSemipositiveModelMetric K (m.pow (n * q.den)) := by
    rw [← pow_mul_eq_ofIso m n q.den]; exact (halg.pow q.den).ofIso _
  refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
  rw [ContinuousMetric.pow_twist, nsmul_const_rat_mul_log_norm]
  exact hpow.twist_const_log_norm (a ^ (n * q.num))

variable (K)

/-- The set `𝒟_ℤ(X)` of `ℤ`-model functions: continuous functions `φ ∈ C(X^{\mathrm{an}}, ℝ)` such
that `(trivialMetric K X).twist φ` is an algebraic model metric on `𝒪_X`. -/
def zModelFunctions (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    Set C(X.BerkovichAnalytification K, ℝ) :=
  {φ | IsAlgebraicModelMetric K ((ContinuousMetric.trivialMetric K X).twist φ)}

/-- The set `𝒟(X)` of (`ℚ`-)model functions: continuous functions `φ ∈ C(X^{\mathrm{an}}, ℝ)` such
that `(trivialMetric K X).twist φ` is a model metric on `𝒪_X`. -/
def modelFunctions (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    Set C(X.BerkovichAnalytification K, ℝ) :=
  {φ | IsModelMetric K ((ContinuousMetric.trivialMetric K X).twist φ)}

/-- Membership in `zModelFunctions K X` holds iff twisting `trivialMetric K X` by `φ` is an
algebraic model metric. -/
@[simp, grind =]
theorem mem_zModelFunctions_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ : C(X.BerkovichAnalytification K, ℝ)} :
    φ ∈ zModelFunctions K X ↔
      IsAlgebraicModelMetric K ((ContinuousMetric.trivialMetric K X).twist φ) := Iff.rfl

/-- Membership in `modelFunctions K X` holds iff twisting `trivialMetric K X` by `φ` is a
`ℚ`-model metric. -/
@[simp, grind =]
theorem mem_modelFunctions_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ : C(X.BerkovichAnalytification K, ℝ)} :
    φ ∈ modelFunctions K X ↔
      IsModelMetric K ((ContinuousMetric.trivialMetric K X).twist φ) := Iff.rfl

private noncomputable def trivialPowIso (X : Scheme.{u}) :
    ∀ n : ℕ, (InvertibleSheaf.trivial X).npow n ≅ InvertibleSheaf.trivial X
  | 0 => Iso.refl _
  | n + 1 => tensorCongrLeft (trivialPowIso X n) ≪≫ tensorTrivialLeft (InvertibleSheaf.trivial X)

omit [IsUltrametricDist K] in
private lemma trivialMetric_pow_eq_ofIso (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) :
    (ContinuousMetric.trivialMetric K X).pow n =
      (ContinuousMetric.trivialMetric K X).ofIso (trivialPowIso X n).symm := by
  induction n with
  | zero =>
    change ContinuousMetric.trivialMetric K X =
      (ContinuousMetric.trivialMetric K X).ofIso (Iso.refl _).symm
    rw [Iso.refl_symm, ContinuousMetric.ofIso_refl]
  | succ n ih =>
    change ((ContinuousMetric.trivialMetric K X).pow n).tensorProduct
      (ContinuousMetric.trivialMetric K X) = _
    rw [ih, tensorProduct_ofIso_left, tensorProduct_trivialLeft, ContinuousMetric.ofIso_ofIso]
    rfl

/-- A continuous function `φ` is a `ℚ`-model function if and only if some positive integer multiple
`n • φ` is a `ℤ`-model function. -/
theorem mem_modelFunctions_iff_exists_nat_smul {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ : C(X.BerkovichAnalytification K, ℝ)} :
    φ ∈ modelFunctions K X ↔ ∃ n : ℕ, 0 < n ∧ n • φ ∈ zModelFunctions K X := by
  simp only [mem_modelFunctions_iff, isModelMetric_iff, mem_zModelFunctions_iff,
    ContinuousMetric.pow_twist, trivialMetric_pow_eq_ofIso]
  refine ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, ?_⟩, fun ⟨n, hn, h⟩ ↦ ⟨n, hn, ?_⟩⟩
  · have h' := h.ofIso (trivialPowIso X n)
    rwa [← ContinuousMetric.ofIso_twist, ContinuousMetric.ofIso_ofIso, Iso.symm_self_id,
      ContinuousMetric.ofIso_refl] at h'
  · rw [← ContinuousMetric.ofIso_twist]
    exact h.ofIso _

/-- Adding a constant in `ℚ · log |Kˣ|` to a `ℚ`-model function yields a `ℚ`-model function. -/
theorem add_const_rat_mul_log_norm_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ : C(X.BerkovichAnalytification K, ℝ)} (hφ : φ ∈ modelFunctions K X) (q : ℚ) (a : Kˣ) :
    φ + ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖) ∈ modelFunctions K X := by
  rw [mem_modelFunctions_iff, ← ContinuousMetric.twist_twist]
  exact hφ.twist_const_rat_mul_log_norm q a

/-! #### standard Lean axioms Model-Function Witnesses on `Spec K`, `ℙ¹_K`, and `𝔸¹_K` -/

/-- On `Spec K`, the trivial metric on `𝒪_{Spec K}` is an algebraic semipositive model metric,
induced by `𝒪_{Spec K°}` on the canonical model `Spec K°`. -/
theorem isAlgebraicSemipositiveModelMetric_trivialMetric_spec_self :
    IsAlgebraicSemipositiveModelMetric K (ContinuousMetric.trivialMetric K (Spec (.of K))) := by
  obtain ⟨e, hind⟩ := IsInducedByModel.trivialMetric (isProperFlatModelOver_spec_self K)
  exact ⟨Spec (.of (NormedField.valuationSubring K)), inferInstance,
    NormedField.specValuationSubringMap K, isProperFlatModelOver_spec_self K,
    InvertibleSheaf.trivial _, e, isVerticallyNefOver_spec_valuationSubring K _, hind⟩

/-- On `Spec K`, twisting the trivial metric by any rational multiple `q * log ‖a‖` (`a : Kˣ`)
yields a `ℚ`-semipositive model metric. -/
theorem isSemipositiveModelMetric_twist_rat_mul_log_norm_spec_self (q : ℚ) (a : Kˣ) :
    IsSemipositiveModelMetric K
      ((ContinuousMetric.trivialMetric K (Spec (.of K))).twist
        (ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖))) :=
  ((isAlgebraicSemipositiveModelMetric_trivialMetric_spec_self
    K).isSemipositiveModelMetric).twist_const_rat_mul_log_norm q a

/-- Under standard Lean axioms, dimension-1 positive witness: on the projective line `ℙ¹_K`, the
trivial metric on
`𝒪_{ℙ¹_K}` is an algebraic semipositive model metric, induced by `𝒪_{ℙ¹_{K°}}` on the proper flat
model `ℙ¹_{K°}`. -/
theorem isAlgebraicSemipositiveModelMetric_trivialMetric_projectiveLine :
    IsAlgebraicSemipositiveModelMetric K
      (ContinuousMetric.trivialMetric K (TauCeti.AlgebraicGeometry.projectiveLine K)) := by
  obtain ⟨e, hind⟩ := IsInducedByModel.trivialMetric (isProperFlatModelOver_projectiveLine K)
  exact ⟨TauCeti.AlgebraicGeometry.projectiveLine (NormedField.valuationSubring K), inferInstance,
    TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection
      (NormedField.valuationSubring K) K,
    isProperFlatModelOver_projectiveLine K,
    InvertibleSheaf.trivial _, e, isVerticallyNefOver_trivial K _, hind⟩

/-- Under standard Lean axioms, dimension-1 positive witness: the zero function is a `ℚ`-model
function on the
projective line `ℙ¹_K`. -/
theorem zero_mem_modelFunctions_projectiveLine :
    (0 : C((TauCeti.AlgebraicGeometry.projectiveLine K).BerkovichAnalytification K, ℝ)) ∈
      modelFunctions K (TauCeti.AlgebraicGeometry.projectiveLine K) := by
  rw [mem_modelFunctions_iff, ContinuousMetric.twist_zero]
  exact ((isAlgebraicSemipositiveModelMetric_trivialMetric_projectiveLine
    K).isSemipositiveModelMetric).isModelMetric

/-- Sharpness (under standard Lean axioms) witness: over a trivially valued field `K` (`∀ c ≠ 0, ‖c‖
= 1`), the only
model function on `Spec K` is `0`, so Gubler density fails without nontrivial valuation. -/
theorem modelFunctions_spec_self_eq_singleton_zero_of_trivial
    (htriv : ∀ c : K, c ≠ 0 → ‖c‖ = 1) :
    modelFunctions K (Spec (.of K)) = {0} := by
  ext φ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hφ ↦ ?_, fun h0 ↦ h0 ▸ by
    rw [mem_modelFunctions_iff, ContinuousMetric.twist_zero]
    exact ((isAlgebraicSemipositiveModelMetric_trivialMetric_spec_self
      K).isSemipositiveModelMetric).isModelMetric⟩
  obtain ⟨n, hn, halg⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hφ
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hind⟩ := halg
  obtain ⟨𝒰, t, hx𝒰⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj (reductionCenter h𝒳 default)
  let s := Scheme.Modules.trivializationGenerator ℒ.obj t
  have hs : reductionCenter h𝒳 default ∈ ℒ.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hx𝒰
  have h1 := hind default 𝒰 s hs
  rw [ContinuousMetric.twist_norm] at h1
  let tsec : Γ((InvertibleSheaf.trivial (Spec (.of K))).obj, j ⁻¹ᵁ 𝒰) :=
    e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)
  have hpos : 0 < (ContinuousMetric.trivialMetric K (Spec (.of K))).norm (j ⁻¹ᵁ 𝒰) tsec default :=
    pos_of_mul_pos_right (h1.symm ▸ zero_lt_one) (Real.exp_nonneg _)
  have hnorm1 :
      (ContinuousMetric.trivialMetric K (Spec (.of K))).norm (j ⁻¹ᵁ 𝒰) tsec default = 1 := by
    let fsec : Γ(Spec (.of K), j ⁻¹ᵁ 𝒰) :=
      (InvertibleSheaf.trivialObjIsoUnit (Spec (.of K))).hom.app (j ⁻¹ᵁ 𝒰) tsec
    have htriv_eq :
        (ContinuousMetric.trivialMetric K (Spec (.of K))).norm (j ⁻¹ᵁ 𝒰) tsec default =
        (Spec (.of K)).evalNorm K (j ⁻¹ᵁ 𝒰) fsec default := rfl
    rw [htriv_eq] at hpos ⊢
    let p₀ : (Spec (.of K)).BerkovichAnalytification K := default
    have hmem : p₀.point ∈ j ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒳 hx𝒰
    rw [(Spec (.of K)).evalNorm_of_mem fsec hmem] at hpos ⊢
    let val := (Spec (.of K)).evaluation (j ⁻¹ᵁ 𝒰) p₀.point hmem fsec
    have hval0 : val ≠ 0 := fun h0 ↦ by
      change p₀.seminorm val > 0 at hpos; rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos
    let isoK := Scheme.Spec.residueFieldIsoOfField p₀.point
    let c : K := isoK.hom val
    have hbase : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      rw [specOverSpec_over]; exact Spec.map_id _
    have hc' : (Spec (.of K)).residueFieldFromBase K p₀.point c = val := by
      rw [Scheme.residueFieldFromBase_eq_Γevaluation K (Spec (.of K)) p₀.point, hbase,
        Scheme.Hom.id_appTop, Category.id_comp, ← Scheme.Spec.residueFieldIsoOfField_inv]
      change (isoK.hom ≫ isoK.inv) val = val
      rw [Iso.hom_inv_id]; rfl
    have hc0 : c ≠ 0 := fun h0 ↦ hval0 (by rw [← hc', h0, map_zero])
    change p₀.seminorm val = 1
    rw [← hc', p₀.extends_norm, htriv c hc0]
  rw [hnorm1, mul_one, Real.exp_eq_one_iff, neg_eq_zero] at h1
  ext p
  rw [Subsingleton.elim p default, ContinuousMap.zero_apply]
  have hns : (n • φ) default = (n : ℝ) * φ default := by
    simp only [nsmul_eq_mul, ContinuousMap.coe_mul, ContinuousMap.coe_natCast, Pi.mul_apply,
      Pi.natCast_apply]
  rw [hns] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Over a trivially valued field `K`, `modelFunctions K (Spec K)` is not dense in
`C((Spec K)^{\mathrm{an}}, ℝ)`. -/
theorem not_dense_modelFunctions_spec_self_of_trivial
    (htriv : ∀ c : K, c ≠ 0 → ‖c‖ = 1) :
    ¬ Dense (modelFunctions K (Spec (.of K))) := by
  rw [modelFunctions_spec_self_eq_singleton_zero_of_trivial K htriv, Metric.dense_iff]
  intro h
  obtain ⟨g, hball, hg⟩ := h (ContinuousMap.const _ 1) 1 zero_lt_one
  rw [Set.mem_singleton_iff] at hg
  subst hg
  rw [Metric.mem_ball, dist_comm, ContinuousMap.dist_lt_iff zero_lt_one] at hball
  have h1 := hball default
  simp at h1

/-- Sharpness (under standard Lean axioms) witness: on the non-proper affine line `𝔸¹_K = Spec
  K[X]`,
there are no
model functions (`modelFunctions = ∅`), so Gubler density fails without properness. -/
theorem modelFunctions_affineLine_eq_empty :
    modelFunctions K (Spec (.of (Polynomial K))) = ∅ := by
  ext φ
  simp only [Set.mem_empty_iff_false, iff_false, mem_modelFunctions_iff, isModelMetric_iff,
    isAlgebraicModelMetric_iff]
  rintro ⟨_, _, 𝒳, _, j, h𝒳, _⟩
  exact not_isProperFlatModelOver_affineLine K 𝒳 j h𝒳

/-- On the non-proper affine line `𝔸¹_K`, `modelFunctions` is not dense in
`C((𝔸¹_K)^{\mathrm{an}}, ℝ)`. -/
theorem not_dense_modelFunctions_affineLine :
    ¬ Dense (modelFunctions K (Spec (.of (Polynomial K)))) := by
  rw [modelFunctions_affineLine_eq_empty]
  intro h
  have h0 := h (0 : C((Spec (.of (Polynomial K))).BerkovichAnalytification K, ℝ))
  simp at h0

end ModelMetricsAndFunctions

/-- Base-case (under standard Lean axioms) witness for Gubler's model-function density theorem: over
any nontrivially
valued ultrametric field `K`, `modelFunctions K (Spec K)` is dense in
`C((Spec K)^{\mathrm{an}}, ℝ)`. -/
theorem dense_modelFunctions_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    Dense (modelFunctions K (Spec (.of K))) := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc; linarith
  let a : Kˣ := Units.mk0 c hc0
  have hlog : 0 < Real.log ‖(a : K)‖ := Real.log_pos hc
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn
    (show (f default - ε) / Real.log ‖(a : K)‖ < (f default + ε) / Real.log ‖(a : K)‖ by
      exact div_lt_div_of_pos_right (by linarith) hlog)
  let g : C((Spec (.of K)).BerkovichAnalytification K, ℝ) :=
    ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖)
  refine ⟨g, ?_, (isSemipositiveModelMetric_twist_rat_mul_log_norm_spec_self K q a).isModelMetric⟩
  rw [Metric.mem_ball, dist_comm, ContinuousMap.dist_lt_iff hε]
  intro p
  rw [Subsingleton.elim p default, Real.dist_eq, ContinuousMap.const_apply]
  have h1 : f default - ε < (q : ℝ) * Real.log ‖(a : K)‖ := (div_lt_iff₀ hlog).mp hq_lt
  have h2 : (q : ℝ) * Real.log ‖(a : K)‖ < f default + ε := (lt_div_iff₀ hlog).mp hq_gt
  rw [abs_lt]
  constructor <;> linarith

end AlgebraicGeometry
