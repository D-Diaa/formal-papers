module

public import PaperLib.Analysis.Normed.WeightedLinfty

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Composite Norms, Orthant Monotonicity, and Aggregate Metzler Majorants

Formalizes composite norms on dependent products of real normed spaces assembled from a real
aggregating norm on `ι → ℝ`, characterizes subadditivity via orthant monotonicity of the
aggregating norm, constructs the resulting Banach space `NormedSpace.CompositeSpace`, and proves
aggregate majorant bounds for the induced operator norm and Lozinskii--Dahlquist logarithmic norm
of block continuous linear operators under standard Lean axioms.

## Main declarations

* `NormedSpace.IsMonotoneAggNorm`, `NormedSpace.isMonotoneAggNorm_weightedLinfty`, and
  `NormedSpace.isMonotoneAggNorm_withLp`: orthant monotonicity of an aggregating norm, verified for
  diagonally weighted $\ell_\infty$ norms and all standard $\ell^p$ norms ($1 \le p \le \infty$).
* `NormedSpace.rawCompositeNorm` and `NormedSpace.rawCompositeNorm_add_le_iff_isMonotoneAggNorm`:
  raw composite norm functional and exact equivalence between its triangle inequality and orthant
  monotonicity of the aggregating norm on nontrivial component spaces, accompanied by the sharpness
  counterexample `NormedSpace.compositeNorm_nonmonotone_counterexample`.
* `NormedSpace.CompositeSpace`, `NormedSpace.CompositeSpace.linearEquiv`,
  `NormedSpace.norm_compositeSpace_eq`, `NormedSpace.instCompleteSpaceCompositeSpace`, and
  `NormedSpace.instModuleFiniteCompositeSpace`: Banach composite normed space structure.
* `NormedSpace.aggMatrixCLM`, `NormedSpace.aggMajorant`, `NormedSpace.aggMetzlerMajorant`,
  `NormedSpace.compositeBlockCLM`, `NormedSpace.norm_compositeBlockCLM_le`, and
  `NormedSpace.logNorm_compositeBlockCLM_le`: aggregate entrywise and Metzler majorant bounds for
  block operators on composite spaces.
* `NormedSpace.compositeSpaceWithLpIso` and `NormedSpace.compositeSpaceWithLpIso_apply`:
  isometric equivalence between nested $\ell^p$ composite spaces and flattened $\ell^p$ spaces.
-/

public section

open Filter Function Matrix
open scoped ENNReal NNReal Topology

namespace NormedSpace

section Monotonicity

section Def
variable {ι Agg : Type*} [NormedAddCommGroup Agg] [NormedSpace ℝ Agg]
  (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg)

/-- An aggregating norm via `aggEquiv` is monotone on the nonnegative orthant if `0 ≤ u ≤ v`
coordinatewise implies `‖aggEquiv u‖ ≤ ‖aggEquiv v‖`. -/
def IsMonotoneAggNorm : Prop :=
  ∀ ⦃u v : ι → ℝ⦄, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → ‖aggEquiv u‖ ≤ ‖aggEquiv v‖

/-- Definitional unfolding of `IsMonotoneAggNorm`. -/
theorem isMonotoneAggNorm_def :
    IsMonotoneAggNorm aggEquiv ↔
      ∀ ⦃u v : ι → ℝ⦄, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → ‖aggEquiv u‖ ≤ ‖aggEquiv v‖ :=
  Iff.rfl

/-- Characterization of `IsMonotoneAggNorm` by coordinatewise inequalities on the nonnegative
orthant. -/
@[simp] theorem isMonotoneAggNorm_iff :
    IsMonotoneAggNorm aggEquiv ↔
      ∀ ⦃u v : ι → ℝ⦄, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → ‖aggEquiv u‖ ≤ ‖aggEquiv v‖ :=
  Iff.rfl
end Def

/-- The diagonally weighted $\ell_\infty$ aggregating norm is orthant monotone. -/
theorem isMonotoneAggNorm_weightedLinfty {ι : Type*} [Fintype ι] (η : ι → ℝ)
    [Fact (∀ i, 0 < η i)] : IsMonotoneAggNorm (WeightedLinfty.linearEquiv η) := by
  have hη : ∀ i, 0 < η i := Fact.out
  intro u v hu huv
  rw [WeightedLinfty.linearEquiv_apply, WeightedLinfty.linearEquiv_apply,
    norm_weightedLinfty_eq, norm_weightedLinfty_eq,
    Matrix.weightedInfNorm_le_iff (Matrix.weightedInfNorm_nonneg η _)]
  intro i
  calc |u i / η i| = u i / η i := abs_of_nonneg (div_nonneg (hu i) (hη i).le)
    _ ≤ v i / η i := div_le_div_of_nonneg_right (huv i) (hη i).le
    _ ≤ |v i / η i| := le_abs_self _
    _ ≤ Matrix.weightedInfNorm η v := Matrix.abs_div_le_weightedInfNorm η v i

/-- Typeclass fact witnessing orthant monotonicity of `WeightedLinfty.linearEquiv η`. -/
instance instFactIsMonotoneWeightedLinfty {ι : Type*} [Fintype ι] (η : ι → ℝ)
    [Fact (∀ i, 0 < η i)] : Fact (IsMonotoneAggNorm (WeightedLinfty.linearEquiv η)) :=
  ⟨isMonotoneAggNorm_weightedLinfty η⟩

/-- Every standard $\ell^p$ aggregating norm (`1 ≤ p`) is orthant monotone. -/
theorem isMonotoneAggNorm_withLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsMonotoneAggNorm (WithLp.linearEquiv p ℝ (ι → ℝ)).symm := by
  intro u v hu huv
  change ‖WithLp.toLp p u‖ ≤ ‖WithLp.toLp p v‖
  rcases p.dichotomy with rfl | hp1
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    cases isEmpty_or_nonempty ι with
    | inl _ => simp
    | inr _ =>
      refine ciSup_le fun i ↦ ?_
      calc ‖u i‖ = u i := by rw [Real.norm_eq_abs, abs_of_nonneg (hu i)]
        _ ≤ ‖v i‖ := (huv i).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
        _ ≤ ⨆ j, ‖v j‖ := le_ciSup (Finite.bddAbove_range (fun j : ι ↦ ‖v j‖)) i
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le)
      (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (hu i), Real.norm_eq_abs]
    exact (huv i).trans (le_abs_self _)

/-- Typeclass fact witnessing orthant monotonicity of the standard $\ell^p$ aggregating norm. -/
instance instFactIsMonotoneWithLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (IsMonotoneAggNorm (WithLp.linearEquiv p ℝ (ι → ℝ)).symm) :=
  ⟨isMonotoneAggNorm_withLp p⟩

end Monotonicity

section RawCompositeNorm

variable {ι Agg : Type*} [NormedAddCommGroup Agg] [NormedSpace ℝ Agg]
  (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Raw composite norm functional `‖aggEquiv (fun i ↦ ‖x i‖)‖` without assuming monotonicity. -/
noncomputable def rawCompositeNorm (x : ∀ i, E i) : ℝ := ‖aggEquiv (fun i ↦ ‖x i‖)‖

/-- Definitional unfolding of `rawCompositeNorm`. -/
theorem rawCompositeNorm_def (x : ∀ i, E i) :
    rawCompositeNorm aggEquiv x = ‖aggEquiv (fun i ↦ ‖x i‖)‖ := by rfl

/-- Nonnegativity of `rawCompositeNorm`. -/
theorem rawCompositeNorm_nonneg (x : ∀ i, E i) : 0 ≤ rawCompositeNorm aggEquiv x := norm_nonneg _

/-- Value of `rawCompositeNorm` at zero. -/
@[simp] theorem rawCompositeNorm_zero : rawCompositeNorm aggEquiv (0 : ∀ i, E i) = 0 := by
  rw [rawCompositeNorm_def,
    show (fun i ↦ ‖(0 : ∀ j, E j) i‖) = 0 from funext fun _ ↦ norm_zero,
    map_zero, norm_zero]

/-- Absolute homogeneity of `rawCompositeNorm`. -/
theorem rawCompositeNorm_smul [∀ i, NormedSpace ℝ (E i)] (c : ℝ) (x : ∀ i, E i) :
    rawCompositeNorm aggEquiv (c • x) = |c| * rawCompositeNorm aggEquiv x := by
  rw [rawCompositeNorm_def, rawCompositeNorm_def,
    show (fun i ↦ ‖(c • x) i‖) = |c| • (fun i ↦ ‖x i‖) from funext fun _ ↦ norm_smul _ _,
    map_smul, norm_smul, Real.norm_eq_abs, abs_abs]

/-- Positive definiteness of `rawCompositeNorm`. -/
theorem rawCompositeNorm_eq_zero_iff (x : ∀ i, E i) :
    rawCompositeNorm aggEquiv x = 0 ↔ x = 0 := by
  rw [rawCompositeNorm_def, norm_eq_zero, aggEquiv.map_eq_zero_iff, funext_iff]
  simp [funext_iff]

private lemma rawCompositeNorm_add_le (hmono : IsMonotoneAggNorm aggEquiv) (x y : ∀ i, E i) :
    rawCompositeNorm aggEquiv (x + y) ≤
      rawCompositeNorm aggEquiv x + rawCompositeNorm aggEquiv y := by
  refine (hmono (fun _ ↦ norm_nonneg _) (fun i ↦ norm_add_le (x i) (y i))).trans ?_
  change ‖aggEquiv ((fun i ↦ ‖x i‖) + (fun i ↦ ‖y i‖))‖ ≤ _
  rw [map_add]
  exact norm_add_le _ _

private lemma norm_aggEquiv_update_le [DecidableEq ι] [∀ i, NormedSpace ℝ (E i)]
    (e : ∀ i, E i) (he_norm : ∀ i, ‖e i‖ = 1)
    (htri : ∀ x y : ∀ i, E i, rawCompositeNorm aggEquiv (x + y) ≤
      rawCompositeNorm aggEquiv x + rawCompositeNorm aggEquiv y)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ι) {a : ℝ} (ha0 : 0 ≤ a) (haw : a ≤ w k) :
    ‖aggEquiv (Function.update w k a)‖ ≤ ‖aggEquiv w‖ := by
  have hzero : ‖aggEquiv (Function.update w k 0)‖ ≤ ‖aggEquiv w‖ := by
    let x : ∀ i, E i := fun i ↦ w i • e i
    let y : ∀ i, E i := fun i ↦ (if i = k then -w i else w i) • e i
    have hx : (fun i ↦ ‖x i‖) = w :=
      funext fun i ↦ by simp [x, norm_smul, he_norm i, Real.norm_of_nonneg (hw i)]
    have hy : (fun i ↦ ‖y i‖) = w := funext fun i ↦ by
      dsimp [y]
      split_ifs <;> simp [norm_smul, he_norm i, Real.norm_of_nonneg (hw i)]
    have hxy : (fun i ↦ ‖(x + y) i‖) = (2 : ℝ) • Function.update w k 0 := by
      ext i
      dsimp [x, y]
      by_cases hik : i = k
      · subst hik; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hik h).elim), ← two_smul ℝ, norm_smul, norm_smul,
          he_norm i, mul_one, Real.norm_of_nonneg zero_le_two, Real.norm_of_nonneg (hw i),
          Function.update_of_ne hik]
    have hmain := htri x y
    rw [rawCompositeNorm_def, rawCompositeNorm_def, rawCompositeNorm_def, hx, hy, hxy, map_smul,
      norm_smul, Real.norm_of_nonneg zero_le_two] at hmain
    linarith
  rcases eq_or_lt_of_le (hw k) with hwk0 | hwk_pos
  · have ha0' : a = 0 := le_antisymm (haw.trans hwk0.symm.le) ha0
    rw [show Function.update w k a = w from funext fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp [ha0', ← hwk0]
      · simp [hik]]
  · set t := a / w k
    have ht0 : 0 ≤ t := div_nonneg ha0 hwk_pos.le
    have ht1 : t ≤ 1 := (div_le_one hwk_pos).mpr haw
    have hcomb : Function.update w k a = t • w + (1 - t) • Function.update w k 0 := by
      ext i
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          Function.update_self, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
        exact (div_mul_cancel₀ _ hwk_pos.ne').symm
      · simp [hik]; ring
    calc ‖aggEquiv (Function.update w k a)‖
      _ = ‖t • aggEquiv w + (1 - t) • aggEquiv (Function.update w k 0)‖ := by
          rw [hcomb, map_add, map_smul, map_smul]
      _ ≤ t * ‖aggEquiv w‖ + (1 - t) * ‖aggEquiv (Function.update w k 0)‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0,
            Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
      _ ≤ t * ‖aggEquiv w‖ + (1 - t) * ‖aggEquiv w‖ := by
          have := sub_nonneg.mpr ht1
          gcongr
      _ = ‖aggEquiv w‖ := by ring

/-- When `ι` is finite and every component space `E i` is nontrivial, subadditivity of
`rawCompositeNorm` is equivalent to orthant monotonicity `IsMonotoneAggNorm aggEquiv`. -/
theorem rawCompositeNorm_add_le_iff_isMonotoneAggNorm [Finite ι] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, Nontrivial (E i)] :
    (∀ x y : ∀ i, E i,
      rawCompositeNorm aggEquiv (x + y) ≤
        rawCompositeNorm aggEquiv x + rawCompositeNorm aggEquiv y) ↔
      IsMonotoneAggNorm aggEquiv := by
  refine ⟨fun htri u v hu huv ↦ ?_, fun hmono x y ↦ rawCompositeNorm_add_le aggEquiv hmono x y⟩
  classical
  have := Fintype.ofFinite ι
  have he : ∀ i : ι, ∃ e : E i, ‖e‖ = 1 := fun i ↦ by
    obtain ⟨w, hw⟩ := exists_ne (0 : E i)
    exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
  choose e he_norm using he
  have hpatch : ∀ s : Finset ι, ‖aggEquiv (fun i ↦ if i ∈ s then u i else v i)‖ ≤ ‖aggEquiv v‖ :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        have hnn : ∀ i, 0 ≤ (fun j ↦ if j ∈ s then u j else v j) i := fun i ↦ by
          by_cases hi : i ∈ s <;> simp [hi, hu i, (hu i).trans (huv i)]
        rw [show (fun i ↦ if i ∈ insert k s then u i else v i) =
            Function.update (fun i ↦ if i ∈ s then u i else v i) k (u k) from
          funext fun i ↦ by by_cases hik : i = k <;> simp [hik]]
        exact (norm_aggEquiv_update_le aggEquiv e he_norm htri hnn k (hu k)
          (by simp [hks, huv k])).trans ih
  simpa using hpatch Finset.univ

end RawCompositeNorm

/-- Sharpness counterexample showing that orthant monotonicity is necessary for subadditivity
of `rawCompositeNorm`: on `ℝ²` with the sheared $\ell^1$ aggregating norm
`u ↦ ‖WithLp.toLp 1 ![u 0 - u 1, u 1]‖` and local spaces `EuclideanSpace ℝ (Fin 1)`,
subadditivity fails (`4 > 1 + 1`). -/
theorem compositeNorm_nonmonotone_counterexample :
    ∃ (aggEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] WithLp 1 (Fin 2 → ℝ))
      (x y : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1)),
      ¬ IsMonotoneAggNorm aggEquiv ∧
      rawCompositeNorm aggEquiv x = 1 ∧ rawCompositeNorm aggEquiv y = 1 ∧
      rawCompositeNorm aggEquiv (x + y) = 4 ∧
      rawCompositeNorm aggEquiv x + rawCompositeNorm aggEquiv y <
        rawCompositeNorm aggEquiv (x + y) := by
  let aggEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] WithLp 1 (Fin 2 → ℝ) :=
    { toFun := fun u ↦ WithLp.toLp 1 ![u 0 - u 1, u 1]
      invFun := fun w ↦ ![w.ofLp 0 + w.ofLp 1, w.ofLp 1]
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [sub_add_sub_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_sub] }
  let x : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![1]]
  let y : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]]
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hx1 : rawCompositeNorm aggEquiv x = 1 := by
    simp [rawCompositeNorm_def, aggEquiv, x, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L2]
  have hy1 : rawCompositeNorm aggEquiv y = 1 := by
    simp [rawCompositeNorm_def, aggEquiv, y, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L2]
  have hxy4 : rawCompositeNorm aggEquiv (x + y) = 4 := by
    simp only [rawCompositeNorm_def, aggEquiv, LinearEquiv.coe_mk, PiLp.norm_eq_of_L1,
      PiLp.norm_eq_of_L2, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Pi.add_apply, PiLp.add_apply, x, y]
    norm_num [hsq4]
  have hnot : ¬ IsMonotoneAggNorm aggEquiv := fun hmono ↦ by
    have hle := hmono (u := ![0, 1]) (v := ![1, 1])
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    simp only [aggEquiv, LinearEquiv.coe_mk, PiLp.norm_eq_of_L1, Fin.sum_univ_two,
      Fin.isValue] at hle
    norm_num at hle
  exact ⟨aggEquiv, x, y, hnot, hx1, hy1, hxy4, by linarith⟩

section CompositeSpace

/-- Wrapper equipping `∀ i, E i` with the composite norm `‖aggEquiv (fun i ↦ ‖x.toPi i‖)‖`. -/
@[ext]
structure CompositeSpace {ι Agg : Type*} [NormedAddCommGroup Agg] [NormedSpace ℝ Agg]
    (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) (E : ι → Type*) where
  /-- Constructor wrapping `∀ i, E i` into `CompositeSpace aggEquiv E`. -/
  ofPi ::
  /-- Underlying tuple of component vectors in `∀ i, E i`. -/
  toPi : ∀ i, E i

namespace CompositeSpace
variable {ι Agg : Type*} [NormedAddCommGroup Agg] [NormedSpace ℝ Agg]
  {aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg} {E : ι → Type*}

/-- Underlying bijection between `CompositeSpace aggEquiv E` and `∀ i, E i`. -/
protected def equiv (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) (E : ι → Type*) :
    CompositeSpace aggEquiv E ≃ (∀ i, E i) :=
  ⟨toPi, ofPi, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup [∀ i, AddCommGroup (E i)] :
    AddCommGroup (CompositeSpace aggEquiv E) :=
  (CompositeSpace.equiv aggEquiv E).addCommGroup

/-- Additive equivalence between `CompositeSpace aggEquiv E` and `∀ i, E i`. -/
protected def addEquiv (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) (E : ι → Type*) [∀ i, AddCommGroup (E i)] :
    CompositeSpace aggEquiv E ≃+ (∀ i, E i) :=
  ⟨CompositeSpace.equiv aggEquiv E, fun _ _ ↦ by rfl⟩

instance instModule [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] :
    Module ℝ (CompositeSpace aggEquiv E) :=
  fast_instance% (CompositeSpace.addEquiv aggEquiv E).module ℝ

@[simp] theorem ofPi_toPi (x : CompositeSpace aggEquiv E) : ofPi x.toPi = x := rfl

@[simp] theorem toPi_ofPi (x : ∀ i, E i) : (ofPi x : CompositeSpace aggEquiv E).toPi = x := rfl

section AlgSimp
variable [∀ i, AddCommGroup (E i)]

@[simp] theorem toPi_zero : (0 : CompositeSpace aggEquiv E).toPi = 0 := by rfl

@[simp] theorem toPi_add (x y : CompositeSpace aggEquiv E) :
    (x + y).toPi = x.toPi + y.toPi := by rfl

@[simp] theorem toPi_sub (x y : CompositeSpace aggEquiv E) :
    (x - y).toPi = x.toPi - y.toPi := by rfl

@[simp] theorem toPi_neg (x : CompositeSpace aggEquiv E) : (-x).toPi = -x.toPi := by rfl

@[simp] theorem toPi_smul [∀ i, Module ℝ (E i)] (c : ℝ) (x : CompositeSpace aggEquiv E) :
    (c • x).toPi = c • x.toPi := by rfl

@[simp] theorem toPi_sum {α : Type*} (s : Finset α) (f : α → CompositeSpace aggEquiv E) :
    (∑ a ∈ s, f a).toPi = ∑ a ∈ s, (f a).toPi := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [ih]

end AlgSimp

/-- Canonical `ℝ`-linear equivalence `(∀ i, E i) ≃ₗ[ℝ] CompositeSpace aggEquiv E`. -/
def linearEquiv (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) (E : ι → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] :
    (∀ i, E i) ≃ₗ[ℝ] CompositeSpace aggEquiv E where
  toFun := ofPi
  invFun := toPi
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp] theorem linearEquiv_apply (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) (E : ι → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (x : ∀ i, E i) :
    linearEquiv aggEquiv E x = ofPi x := by rfl

@[simp] theorem linearEquiv_symm_apply (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) (E : ι → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (x : CompositeSpace aggEquiv E) :
    (linearEquiv aggEquiv E).symm x = x.toPi := by rfl

end CompositeSpace

section NormedComposite
variable {ι Agg : Type*} [NormedAddCommGroup Agg] [NormedSpace ℝ Agg]
  (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) [Fact (IsMonotoneAggNorm aggEquiv)]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Normed additive group structure on `CompositeSpace aggEquiv E` induced by an orthant-monotone
aggregating norm. -/
noncomputable instance instNormedAddCommGroupCompositeSpace :
    NormedAddCommGroup (CompositeSpace aggEquiv E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖aggEquiv (fun i ↦ ‖x.toPi i‖)‖
      map_zero' := by
        change ‖aggEquiv (fun i ↦ ‖(0 : CompositeSpace aggEquiv E).toPi i‖)‖ = 0
        rw [show (fun i ↦ ‖(0 : CompositeSpace aggEquiv E).toPi i‖) = 0 from
          funext fun _ ↦ norm_zero, map_zero, norm_zero]
      add_le' := fun x y ↦ by
        simpa [rawCompositeNorm_def] using
          rawCompositeNorm_add_le aggEquiv (Fact.out : IsMonotoneAggNorm aggEquiv) x.toPi y.toPi
      neg' := fun x ↦ by simp
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        rw [← rawCompositeNorm_def, rawCompositeNorm_eq_zero_iff] at hx
        exact CompositeSpace.ext hx }

/-- Definitional formula for the norm on `CompositeSpace aggEquiv E`. -/
theorem norm_compositeSpace_eq (x : CompositeSpace aggEquiv E) :
    ‖x‖ = ‖aggEquiv (fun i ↦ ‖x.toPi i‖)‖ := by rfl

/-- Real normed space structure on `CompositeSpace aggEquiv E`. -/
instance instNormedSpaceCompositeSpace [∀ i, NormedSpace ℝ (E i)] :
    NormedSpace ℝ (CompositeSpace aggEquiv E) where
  norm_smul_le c x := by
    change rawCompositeNorm aggEquiv (c • x.toPi) ≤ ‖c‖ * rawCompositeNorm aggEquiv x.toPi
    rw [rawCompositeNorm_smul, Real.norm_eq_abs]

/-- Completeness of `CompositeSpace aggEquiv E` for finitely many Banach component spaces. -/
instance instCompleteSpaceCompositeSpace [Finite ι] [∀ i, CompleteSpace (E i)] :
    CompleteSpace (CompositeSpace aggEquiv E) := by
  have := Fintype.ofFinite ι
  let eAgg : (ι → ℝ) ≃L[ℝ] Agg := aggEquiv.toContinuousLinearEquiv
  have hpi : ∀ x y : CompositeSpace aggEquiv E,
      ‖fun i ↦ ‖x.toPi i - y.toPi i‖‖ = dist x.toPi y.toPi := fun x y ↦ by
    rw [dist_eq_norm, Pi.norm_def, Pi.norm_def]
    exact congrArg ((↑) : ℝ≥0 → ℝ) (Finset.sup_congr rfl fun _ _ ↦ by ext; simp)
  have hLip : LipschitzWith ‖(eAgg.symm : Agg →L[ℝ] (ι → ℝ))‖₊
      (CompositeSpace.toPi : CompositeSpace aggEquiv E → ∀ i, E i) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [← hpi x y, dist_eq_norm, norm_compositeSpace_eq]
      have heq : (fun i ↦ ‖x.toPi i - y.toPi i‖) =
          eAgg.symm (aggEquiv fun i ↦ ‖(x - y).toPi i‖) := funext fun i ↦ by
        change _ = aggEquiv.symm (aggEquiv fun j ↦ ‖(x - y).toPi j‖) i
        rw [aggEquiv.symm_apply_apply]; simp
      rw [heq]
      exact ((eAgg.symm : Agg →L[ℝ] (ι → ℝ)).le_opNorm _).trans_eq (by simp [coe_nnNorm])
  have hAnti : AntilipschitzWith ‖(eAgg : (ι → ℝ) →L[ℝ] Agg)‖₊
      (CompositeSpace.toPi : CompositeSpace aggEquiv E → ∀ i, E i) :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [← hpi x y, dist_eq_norm, norm_compositeSpace_eq]
      simp only [CompositeSpace.toPi_sub, Pi.sub_apply]
      exact ((eAgg : (ι → ℝ) →L[ℝ] Agg).le_opNorm (fun i ↦ ‖x.toPi i - y.toPi i‖)).trans_eq
        (by simp [coe_nnNorm])
  refine (completeSpace_iff_isComplete_range (hAnti.isUniformInducing hLip.uniformContinuous)).mpr
    ?_
  rw [Set.range_eq_univ.mpr fun v ↦ ⟨CompositeSpace.ofPi v, rfl⟩]
  exact completeSpace_iff_isComplete_univ.mp inferInstance

end NormedComposite

/-- Finite-dimensionality of `CompositeSpace aggEquiv E` when `ι` is finite and each `E i` is
finite-dimensional over `ℝ`. -/
instance instModuleFiniteCompositeSpace {ι Agg : Type*} [NormedAddCommGroup Agg]
    [NormedSpace ℝ Agg] (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [Finite ι] [∀ i, Module.Finite ℝ (E i)] :
    Module.Finite ℝ (CompositeSpace aggEquiv E) :=
  Module.Finite.equiv (CompositeSpace.linearEquiv aggEquiv E)

section Majorants
section AggMatrix
variable {ι : Type*} [Fintype ι] {Agg : Type*} [NormedAddCommGroup Agg]
  [NormedSpace ℝ Agg] (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg)

/-- Continuous linear endomorphism on `Agg` representing `M : Matrix ι ι ℝ` via `aggEquiv`. -/
noncomputable def aggMatrixCLM (M : Matrix ι ι ℝ) : Agg →L[ℝ] Agg :=
  have : FiniteDimensional ℝ Agg := Module.Finite.equiv aggEquiv
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ aggEquiv (M *ᵥ aggEquiv.symm y)
      map_add' := fun _ _ ↦ by simp [mulVec_add]
      map_smul' := fun _ _ ↦ by simp [mulVec_smul] }

@[simp] theorem aggMatrixCLM_apply (M : Matrix ι ι ℝ) (y : Agg) :
    aggMatrixCLM aggEquiv M y = aggEquiv (M *ᵥ aggEquiv.symm y) := by rfl

/-- Evaluation of `aggMatrixCLM` on vectors of the form `aggEquiv u`. -/
theorem aggMatrixCLM_apply_aggEquiv (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    aggMatrixCLM aggEquiv M (aggEquiv u) = aggEquiv (M *ᵥ u) := by simp

@[simp] theorem aggMatrixCLM_one [DecidableEq ι] :
    aggMatrixCLM aggEquiv (1 : Matrix ι ι ℝ) = 1 := by ext y; simp

@[simp] theorem aggMatrixCLM_add (M N : Matrix ι ι ℝ) :
    aggMatrixCLM aggEquiv (M + N) = aggMatrixCLM aggEquiv M + aggMatrixCLM aggEquiv N := by
  ext y; simp [add_mulVec]

@[simp] theorem aggMatrixCLM_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    aggMatrixCLM aggEquiv (c • M) = c • aggMatrixCLM aggEquiv M := by
  ext y; simp [smul_mulVec]

private lemma aggMatrixCLM_diagonal_norm_le [DecidableEq ι] (d : ι → ℝ) :
    ‖aggMatrixCLM aggEquiv (Matrix.diagonal d)‖ ≤
      (‖(aggEquiv.toContinuousLinearEquiv : (ι → ℝ) →L[ℝ] Agg)‖ *
        ‖(aggEquiv.toContinuousLinearEquiv.symm : Agg →L[ℝ] (ι → ℝ))‖) * ∑ i, |d i| := by
  let eAgg := aggEquiv.toContinuousLinearEquiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hvec : ‖Matrix.diagonal d *ᵥ aggEquiv.symm y‖ ≤ (∑ i, |d i|) * ‖aggEquiv.symm y‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun i ↦ |d i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k)) (norm_le_pi_norm (aggEquiv.symm y) k) (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  calc ‖aggMatrixCLM aggEquiv (Matrix.diagonal d) y‖
    _ ≤ ‖(eAgg : (ι → ℝ) →L[ℝ] Agg)‖ * ‖Matrix.diagonal d *ᵥ aggEquiv.symm y‖ :=
        (eAgg : (ι → ℝ) →L[ℝ] Agg).le_opNorm _
    _ ≤ ‖(eAgg : (ι → ℝ) →L[ℝ] Agg)‖ *
          ((∑ i, |d i|) * (‖(eAgg.symm : Agg →L[ℝ] (ι → ℝ))‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (hvec.trans (mul_le_mul_of_nonneg_left
          ((eAgg.symm : Agg →L[ℝ] (ι → ℝ)).le_opNorm y)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end AggMatrix

section MatrixMajorants
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Aggregate entrywise majorant matrix with entries `‖A i j‖`. -/
noncomputable def aggMajorant (A : ∀ i j, E j →L[ℝ] E i) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ‖A i j‖

@[simp] theorem aggMajorant_apply (A : ∀ i j, E j →L[ℝ] E i) (i j : ι) :
    aggMajorant A i j = ‖A i j‖ := by rfl

/-- `aggMajorant A` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_aggMajorant (A : ∀ i j, E j →L[ℝ] E i) :
    (aggMajorant A).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by simp [norm_nonneg]

/-- Aggregate Metzler majorant matrix with diagonal entries `(A i i).logNorm` and off-diagonal
entries `‖A i j‖`. -/
noncomputable def aggMetzlerMajorant [DecidableEq ι] (A : ∀ i j, E j →L[ℝ] E i) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then (A i i).logNorm else ‖A i j‖

@[simp] theorem aggMetzlerMajorant_apply [DecidableEq ι] (A : ∀ i j, E j →L[ℝ] E i) (i j : ι) :
    aggMetzlerMajorant A i j = if i = j then (A i i).logNorm else ‖A i j‖ := by rfl

/-- `aggMetzlerMajorant A` is a Metzler matrix. -/
theorem isMetzler_aggMetzlerMajorant [DecidableEq ι] (A : ∀ i j, E j →L[ℝ] E i) :
    (aggMetzlerMajorant A).IsMetzler :=
  Matrix.isMetzler_iff.mpr fun _ _ hij ↦ by simp [hij]

end MatrixMajorants
end Majorants

section BlockBounds
variable {ι : Type*} [Fintype ι] {Agg : Type*} [NormedAddCommGroup Agg] [NormedSpace ℝ Agg]
  (aggEquiv : (ι → ℝ) ≃ₗ[ℝ] Agg) [Fact (IsMonotoneAggNorm aggEquiv)]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

omit [∀ i, NormedSpace ℝ (E i)] in
private lemma norm_composite_le_of_coord_bound (N : Matrix ι ι ℝ)
    {f : CompositeSpace aggEquiv E → CompositeSpace aggEquiv E}
    (hf : ∀ x i, ‖(f x).toPi i‖ ≤ (N *ᵥ fun j ↦ ‖x.toPi j‖) i)
    (x : CompositeSpace aggEquiv E) : ‖f x‖ ≤ ‖aggMatrixCLM aggEquiv N‖ * ‖x‖ := by
  calc ‖f x‖ = ‖aggEquiv (fun i ↦ ‖(f x).toPi i‖)‖ := norm_compositeSpace_eq aggEquiv (f x)
    _ ≤ ‖aggEquiv (N *ᵥ fun j ↦ ‖x.toPi j‖)‖ :=
        (Fact.out : IsMonotoneAggNorm aggEquiv) (fun _ ↦ norm_nonneg _) (hf x)
    _ = ‖aggMatrixCLM aggEquiv N (aggEquiv fun j ↦ ‖x.toPi j‖)‖ := by
        rw [aggMatrixCLM_apply_aggEquiv]
    _ ≤ ‖aggMatrixCLM aggEquiv N‖ * ‖x‖ :=
        ((aggMatrixCLM aggEquiv N).le_opNorm _).trans_eq
          (by rw [← norm_compositeSpace_eq aggEquiv x])

private lemma compositeBlock_coord_le (A : ∀ i j, E j →L[ℝ] E i) (x : ∀ i, E i) (i : ι) :
    ‖∑ j, A i j (x j)‖ ≤ ((aggMajorant A) *ᵥ fun j ↦ ‖x j‖) i := by
  calc ‖∑ j, A i j (x j)‖ ≤ ∑ j, ‖A i j (x j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := Finset.sum_le_sum fun j _ ↦ (A i j).le_opNorm _
    _ = ((aggMajorant A) *ᵥ fun j ↦ ‖x j‖) i := by simp [Matrix.mulVec, dotProduct]

/-- Block continuous linear operator on `CompositeSpace aggEquiv E` induced by a family of block
operators `A i j : E j →L[ℝ] E i`. -/
noncomputable def compositeBlockCLM (A : ∀ i j, E j →L[ℝ] E i) :
    CompositeSpace aggEquiv E →L[ℝ] CompositeSpace aggEquiv E :=
  let L : CompositeSpace aggEquiv E →ₗ[ℝ] CompositeSpace aggEquiv E :=
    { toFun := fun x ↦ CompositeSpace.ofPi (fun i ↦ ∑ j, A i j (x.toPi j))
      map_add' := fun _ _ ↦ by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [Finset.smul_sum] }
  L.mkContinuous ‖aggMatrixCLM aggEquiv (aggMajorant A)‖ fun x ↦
    norm_composite_le_of_coord_bound aggEquiv (aggMajorant A)
      (fun y i ↦ compositeBlock_coord_le A y.toPi i) x

@[simp] theorem compositeBlockCLM_apply (A : ∀ i j, E j →L[ℝ] E i)
    (x : CompositeSpace aggEquiv E) :
    compositeBlockCLM aggEquiv A x =
      CompositeSpace.ofPi (fun i ↦ ∑ j, A i j (x.toPi j)) := by rfl

/-- The operator norm of a block operator on `CompositeSpace aggEquiv E` is bounded above by the
aggregating operator norm of `aggMajorant A`. -/
theorem norm_compositeBlockCLM_le (A : ∀ i j, E j →L[ℝ] E i) :
    ‖compositeBlockCLM aggEquiv A‖ ≤ ‖aggMatrixCLM aggEquiv (aggMajorant A)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
    norm_composite_le_of_coord_bound aggEquiv (aggMajorant A) (fun y i ↦ by
      rw [compositeBlockCLM_apply, CompositeSpace.toPi_ofPi]
      exact compositeBlock_coord_le A y.toPi i) x

/-- The logarithmic norm of a block operator on `CompositeSpace aggEquiv E` is bounded above by
the aggregating logarithmic norm of `aggMetzlerMajorant A`. -/
theorem logNorm_compositeBlockCLM_le [DecidableEq ι] (A : ∀ i j, E j →L[ℝ] E i) :
    (compositeBlockCLM aggEquiv A).logNorm ≤
      (aggMatrixCLM aggEquiv (aggMetzlerMajorant A)).logNorm := by
  classical
  by_cases hnt : ∃ i₀ : ι, Nontrivial (E i₀)
  · obtain ⟨i₀, hi₀⟩ := hnt
    have : Nontrivial (CompositeSpace aggEquiv E) := by
      obtain ⟨v, hv⟩ := @exists_ne (E i₀) _ 0
      refine ⟨0, CompositeSpace.ofPi (Function.update 0 i₀ v), fun h ↦ hv ?_⟩
      simpa using (congrArg (fun z : CompositeSpace aggEquiv E ↦ z.toPi i₀) h).symm
    have : Nontrivial Agg := ⟨0, aggEquiv (Function.update 0 i₀ (1 : ℝ)), fun h ↦
      (zero_ne_one (α := ℝ))
        (by simpa using congrArg (fun y ↦ (aggEquiv.symm y) i₀) h.symm)⟩
    let C : ℝ := ‖(aggEquiv.toContinuousLinearEquiv : (ι → ℝ) →L[ℝ] Agg)‖ *
      ‖(aggEquiv.toContinuousLinearEquiv.symm : Agg →L[ℝ] (ι → ℝ))‖
    let d : ℝ → ι → ℝ := fun h i ↦
      if Nontrivial (E i) then (‖(1 : E i →L[ℝ] E i) + h • A i i‖ - 1) / h - (A i i).logNorm
      else 0
    have hd_lim : ∀ i : ι, Tendsto (fun h : ℝ ↦ |d h i|) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
      by_cases hi : Nontrivial (E i)
      · have h0 := (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT
          (A i i)).sub_const (A i i).logNorm
        rw [sub_self] at h0
        simpa [d, hi] using h0.abs
      · simp [d, hi]
    have hsum_lim : Tendsto (fun h : ℝ ↦ ∑ i : ι, |d h i|) (𝓝[>] 0) (𝓝 0) := by
      suffices ∀ s : Finset ι, Tendsto (fun h : ℝ ↦ ∑ i ∈ s, |d h i|) (𝓝[>] 0) (𝓝 0) from
        this Finset.univ
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s _ ih => simpa only [Finset.sum_cons, add_zero] using (hd_lim i).add ih
    have hrhs_lim : Tendsto (fun h : ℝ ↦
        (‖(1 : Agg →L[ℝ] Agg) + h • aggMatrixCLM aggEquiv (aggMetzlerMajorant A)‖ - 1) / h +
          C * ∑ i, |d h i|) (𝓝[>] 0)
        (𝓝 ((aggMatrixCLM aggEquiv (aggMetzlerMajorant A)).logNorm + 0)) :=
      (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT _).add
        (by simpa using hsum_lim.const_mul C)
    rw [add_zero] at hrhs_lim
    refine le_of_tendsto_of_tendsto
      (ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT _) hrhs_lim ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    let M : Matrix ι ι ℝ := Matrix.of fun i j ↦
      if i = j then (if Nontrivial (E i) then ‖(1 : E i →L[ℝ] E i) + h • A i i‖
        else 1 + h * (A i i).logNorm) else h * ‖A i j‖
    have hM_eq : M = ((1 : Matrix ι ι ℝ) + h • aggMetzlerMajorant A) +
        h • Matrix.diagonal (d h) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : Nontrivial (E i)
        · simp only [M, Matrix.of_apply, ↓reduceIte, hi, Matrix.add_apply, Matrix.one_apply_eq,
            Matrix.smul_apply, smul_eq_mul, aggMetzlerMajorant_apply, Matrix.diagonal_apply_eq, d]
          field_simp [hh.ne']
          ring
        · simp [M, hi, d]
      · simp [M, hij]
    have hT_le : ‖(1 : CompositeSpace aggEquiv E →L[ℝ] CompositeSpace aggEquiv E) +
        h • compositeBlockCLM aggEquiv A‖ ≤ ‖aggMatrixCLM aggEquiv M‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        (norm_composite_le_of_coord_bound aggEquiv M fun x i ↦ ?_)
      have hx_eq : ((1 + h • compositeBlockCLM aggEquiv A) x).toPi i =
          ((1 : E i →L[ℝ] E i) + h • A i i) (x.toPi i) +
            ∑ j ∈ Finset.univ.erase i, h • A i j (x.toPi j) := by
        simp only [add_apply, one_apply_eq_self, smul_apply, compositeBlockCLM_apply,
          CompositeSpace.toPi_add, CompositeSpace.toPi_smul, Pi.add_apply, Pi.smul_apply]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j (x.toPi j)) (Finset.mem_univ i),
          smul_add, Finset.smul_sum]
        abel
      have hdiag_le : ‖((1 : E i →L[ℝ] E i) + h • A i i) (x.toPi i)‖ ≤
          M i i * ‖x.toPi i‖ := by
        by_cases hi : Nontrivial (E i)
        · simpa [M, hi] using ((1 : E i →L[ℝ] E i) + h • A i i).le_opNorm (x.toPi i)
        · have : Subsingleton (E i) := not_nontrivial_iff_subsingleton.mp hi
          rw [Subsingleton.elim (x.toPi i) 0, map_zero, norm_zero, mul_zero]
      have hoff_le : ‖∑ j ∈ Finset.univ.erase i, h • A i j (x.toPi j)‖ ≤
          ∑ j ∈ Finset.univ.erase i, M i j * ‖x.toPi j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        rw [norm_smul, Real.norm_of_nonneg hh.le]
        exact (mul_le_mul_of_nonneg_left ((A i j).le_opNorm _) hh.le).trans_eq
          (by simp [M, hne.symm, mul_assoc])
      calc ‖((1 + h • compositeBlockCLM aggEquiv A) x).toPi i‖
        _ ≤ ‖((1 : E i →L[ℝ] E i) + h • A i i) (x.toPi i)‖ +
            ‖∑ j ∈ Finset.univ.erase i, h • A i j (x.toPi j)‖ :=
            by rw [hx_eq]; exact norm_add_le _ _
        _ ≤ (M *ᵥ (fun j ↦ ‖x.toPi j‖)) i := by
            rw [Matrix.mulVec, dotProduct,
              ← Finset.add_sum_erase Finset.univ (fun j ↦ M i j * ‖x.toPi j‖) (Finset.mem_univ i)]
            exact add_le_add hdiag_le hoff_le
    have hM_norm : ‖aggMatrixCLM aggEquiv M‖ ≤
        ‖(1 : Agg →L[ℝ] Agg) + h • aggMatrixCLM aggEquiv (aggMetzlerMajorant A)‖ +
          h * (C * ∑ i, |d h i|) := by
      rw [hM_eq, aggMatrixCLM_add, aggMatrixCLM_add, aggMatrixCLM_one, aggMatrixCLM_smul,
        aggMatrixCLM_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      gcongr
      exact aggMatrixCLM_diagonal_norm_le aggEquiv (d h)
    have hnum : ‖(1 : CompositeSpace aggEquiv E →L[ℝ] CompositeSpace aggEquiv E) +
        h • compositeBlockCLM aggEquiv A‖ - 1 ≤
        (‖(1 : Agg →L[ℝ] Agg) + h • aggMatrixCLM aggEquiv (aggMetzlerMajorant A)‖ - 1) +
          h * (C * ∑ i, |d h i|) := by linarith [hT_le, hM_norm]
    exact (div_le_div_of_nonneg_right hnum hh.le).trans_eq
      (by rw [add_div, mul_div_cancel_left₀ _ hh.ne'])
  · push Not at hnt
    have : ∀ i, Subsingleton (E i) := hnt
    have : Subsingleton (CompositeSpace aggEquiv E) :=
      ⟨fun _ _ ↦ CompositeSpace.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
    have hM0 : aggMetzlerMajorant A = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; have hA0 : A i i = 0 := Subsingleton.elim _ _; simp [hA0]
      · have hA0 : A i j = 0 := Subsingleton.elim _ _; simp [hij, hA0]
    rw [Subsingleton.elim (compositeBlockCLM aggEquiv A) 0,
      show aggMatrixCLM aggEquiv (aggMetzlerMajorant A) = 0 from by rw [hM0]; ext y; simp,
      ContinuousLinearMap.logNorm_zero, ContinuousLinearMap.logNorm_zero]

end BlockBounds

/-- Composing local $\ell^p$ norms with an $\ell^p$ aggregating norm yields a linear isometry
equivalence to `WithLp p ((Σ i, n i) → ℝ)`. -/
noncomputable def compositeSpaceWithLpIso {ι : Type*} [Fintype ι] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (n : ι → Type*) [∀ i, Fintype (n i)] :
    CompositeSpace (WithLp.linearEquiv p ℝ (ι → ℝ)).symm (fun i ↦ WithLp p (n i → ℝ)) ≃ₗᵢ[ℝ]
      WithLp p ((Σ i, n i) → ℝ) :=
  let e₁ : CompositeSpace (WithLp.linearEquiv p ℝ (ι → ℝ)).symm
      (fun i ↦ WithLp p (n i → ℝ)) ≃ₗᵢ[ℝ] WithLp p (∀ i, WithLp p (n i → ℝ)) :=
    { toFun := fun x ↦ WithLp.toLp p x.toPi
      invFun := fun w ↦ CompositeSpace.ofPi w.ofLp
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp p x.toPi‖ = ‖x‖
        rw [norm_compositeSpace_eq, WithLp.linearEquiv_symm_apply]
        rcases p.dichotomy with rfl | hp1
        · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]; simp
        · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
          rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]; simp }
  e₁.trans (LinearIsometryEquiv.piLpCurry ℝ p (fun i (_ : n i) ↦ ℝ)).symm

@[simp] theorem compositeSpaceWithLpIso_apply {ι : Type*} [Fintype ι] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (n : ι → Type*) [∀ i, Fintype (n i)]
    (x : CompositeSpace (WithLp.linearEquiv p ℝ (ι → ℝ)).symm (fun i ↦ WithLp p (n i → ℝ))) :
    compositeSpaceWithLpIso p n x =
      WithLp.toLp p (fun k : Σ i, n i ↦ (x.toPi k.1).ofLp k.2) := by
  ext k
  rfl

end CompositeSpace

end NormedSpace
