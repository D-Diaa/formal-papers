/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Rademacher Step Functions and Menchoff Orthogonal Blocks on the Unit Interval

This module constructs the dyadic Rademacher sign system and Menchoff's finite orthonormal
Cauchy-step blocks on the unit interval `unitInterval = Set.Icc (0 : ℝ) 1` equipped with Lebesgue
measure `volume` and the equipartition cell-index map `TauCeti.unitInterval.cellIdx`:

1. **Equipartition step integration, dyadic step functions, and Rademacher signs**:
   - `PaperLib.unitInterval.integrable_comp_cellIdx` and
     `PaperLib.unitInterval.integral_comp_cellIdx`: any real function factored through
     `TauCeti.unitInterval.cellIdx m` (`0 < m`) is integrable and its integral equals
     `(m : ℝ)⁻¹ * ∑ i : Fin m, g i`.
   - `PaperLib.unitInterval.IsDyadicStep L f`: predicate stating that `f : unitInterval → ℝ`
     factors through the dyadic equipartition `TauCeti.unitInterval.cellIdx (2 ^ L)`, together
     with level monotonicity, boundedness, measurability, integrability, and ring-closure
     properties.
   - `PaperLib.unitInterval.rademacherSign L`: the `L`-th Rademacher sign function taking `+1` on
     even and `-1` on odd cells of level `L + 1`, with `rademacherSign_sq`, `abs_rademacherSign`,
     orthogonality `integral_comp_cellIdx_mul_rademacherSign` against all dyadic step functions of
     level `M ≤ L`, pairwise orthonormality (`integral_rademacherSign`,
     `integral_rademacherSign_mul_of_ne`, `integral_rademacherSign_mul_self`), inner-product
     invariance `integral_rademacherSign_mul_mul_rademacherSign_mul`, and cross-level orthogonality
     `integral_mul_rademacherSign_mul_eq_zero`.

2. **Menchoff finite orthonormal Cauchy-step blocks**:
   - `PaperLib.unitInterval.menchoffMeshLevel`, `PaperLib.unitInterval.menchoffCoeff`, and
     `PaperLib.unitInterval.menchoffBlock`: explicit dyadic Cauchy-step orthonormal family of
     `8 * 2 ^ q` functions on `unitInterval` at mesh level `2 * q + 9` with uniform `ℓ²`-unit
     coefficients `1 / √(8 * 2 ^ q)`.
   - `PaperLib.unitInterval.isDyadicStep_menchoffBlock`,
     `PaperLib.unitInterval.menchoffBlock_eq_comp_cellIdx`,
     `PaperLib.unitInterval.measurable_menchoffBlock`,
     `PaperLib.unitInterval.integrable_menchoffBlock`,
     `PaperLib.unitInterval.abs_menchoffBlock_le`,
     `PaperLib.unitInterval.integral_menchoffBlock_mul`,
     `PaperLib.unitInterval.sum_menchoffCoeff_sq`,
     `PaperLib.unitInterval.exists_le_abs_partialSum_menchoffBlock`,
     `PaperLib.unitInterval.ae_exists_le_abs_partialSum_menchoffBlock`, and the packaged existence
     theorem `PaperLib.unitInterval.exists_menchoffBlock`: for every `q ≥ 2`, `menchoffBlock q` is
     orthonormal in `L²(unitInterval)`, uniformly bounded by `2 * 2 ^ q`, and its `ℓ²`-normalized
     partial sums achieve magnitude at least `(q : ℝ) / 32` at every point `x : unitInterval`
     (hence almost everywhere).

## Main declarations

* `PaperLib.unitInterval.integrable_comp_cellIdx`, `PaperLib.unitInterval.integral_comp_cellIdx`.
* `PaperLib.unitInterval.IsDyadicStep`, `PaperLib.unitInterval.isDyadicStep_def`,
  `PaperLib.unitInterval.isDyadicStep_iff`, `PaperLib.unitInterval.isDyadicStep_comp_cellIdx`,
  `PaperLib.unitInterval.IsDyadicStep.const`, `PaperLib.unitInterval.IsDyadicStep.mono`,
  `PaperLib.unitInterval.IsDyadicStep.measurable`,
  `PaperLib.unitInterval.IsDyadicStep.integrable`,
  `PaperLib.unitInterval.IsDyadicStep.exists_abs_le`, `PaperLib.unitInterval.IsDyadicStep.add`,
  `PaperLib.unitInterval.IsDyadicStep.sub`, `PaperLib.unitInterval.IsDyadicStep.neg`,
  `PaperLib.unitInterval.IsDyadicStep.smul`, `PaperLib.unitInterval.IsDyadicStep.mul`,
  `PaperLib.unitInterval.IsDyadicStep.finset_sum`.
* `PaperLib.unitInterval.rademacherSign`, `PaperLib.unitInterval.rademacherSign_def`,
  `PaperLib.unitInterval.rademacherSign_eq_comp_cellIdx`,
  `PaperLib.unitInterval.isDyadicStep_rademacherSign`,
  `PaperLib.unitInterval.measurable_rademacherSign`,
  `PaperLib.unitInterval.integrable_rademacherSign`,
  `PaperLib.unitInterval.rademacherSign_mul_self_apply`, `PaperLib.unitInterval.rademacherSign_sq`,
  `PaperLib.unitInterval.abs_rademacherSign`,
  `PaperLib.unitInterval.integral_comp_cellIdx_mul_rademacherSign`,
  `PaperLib.unitInterval.IsDyadicStep.integral_mul_rademacherSign`,
  `PaperLib.unitInterval.IsDyadicStep.integral_rademacherSign_mul`,
  `PaperLib.unitInterval.integral_rademacherSign`,
  `PaperLib.unitInterval.integral_rademacherSign_mul_of_ne`,
  `PaperLib.unitInterval.integral_rademacherSign_mul_self`,
  `PaperLib.unitInterval.integral_rademacherSign_mul_mul_rademacherSign_mul`,
  `PaperLib.unitInterval.IsDyadicStep.rademacherSign_mul`,
  `PaperLib.unitInterval.integral_mul_rademacherSign_mul_eq_zero`,
  `PaperLib.unitInterval.integral_rademacherSign_mul_mul_eq_zero`.
* `PaperLib.unitInterval.menchoffMeshLevel`, `PaperLib.unitInterval.menchoffMeshLevel_def`,
  `PaperLib.unitInterval.menchoffMeshLevel_eq`, `PaperLib.unitInterval.menchoffCoeff`,
  `PaperLib.unitInterval.menchoffCoeff_def`, `PaperLib.unitInterval.menchoffCoeff_apply`,
  `PaperLib.unitInterval.sum_menchoffCoeff_sq`, `PaperLib.unitInterval.menchoffBlock`,
  `PaperLib.unitInterval.isDyadicStep_menchoffBlock`,
  `PaperLib.unitInterval.menchoffBlock_eq_comp_cellIdx`,
  `PaperLib.unitInterval.measurable_menchoffBlock`,
  `PaperLib.unitInterval.integrable_menchoffBlock`, `PaperLib.unitInterval.abs_menchoffBlock_le`,
  `PaperLib.unitInterval.integral_menchoffBlock_mul`,
  `PaperLib.unitInterval.exists_le_abs_partialSum_menchoffBlock`,
  `PaperLib.unitInterval.ae_exists_le_abs_partialSum_menchoffBlock`,
  `PaperLib.unitInterval.exists_menchoffBlock`.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal unitInterval BigOperators

namespace PaperLib.unitInterval

/-! ### 1. Equipartition Step Integration, Dyadic Step Functions, and Rademacher Signs -/

private lemma comp_cellIdx_eq_sum_indicator {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) (x : unitInterval) :
    g (TauCeti.unitInterval.cellIdx m x) =
      ∑ i ∈ Finset.range m,
        (TauCeti.unitInterval.cellIdx m ⁻¹' {i}).indicator (fun _ ↦ g i) x := by
  classical
  have hlt : TauCeti.unitInterval.cellIdx m x ∈ Finset.range m :=
    Finset.mem_range.mpr (TauCeti.unitInterval.cellIdx_lt hm x)
  symm
  refine (Finset.sum_eq_single (TauCeti.unitInterval.cellIdx m x) ?_ ?_).trans
    (Set.indicator_of_mem rfl _)
  · intro i _ hne
    refine Set.indicator_of_notMem (fun hx ↦ ?_) _
    have hx' : TauCeti.unitInterval.cellIdx m x = i := hx
    exact hne hx'.symm
  · exact fun hnot ↦ absurd hlt hnot

/-- Any real-valued function on `unitInterval` factored through `TauCeti.unitInterval.cellIdx m`
(`0 < m`) is Bochner integrable with respect to `volume`. -/
theorem integrable_comp_cellIdx {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) :
    Integrable (fun x : unitInterval ↦ g (TauCeti.unitInterval.cellIdx m x)) := by
  rw [show (fun x : unitInterval ↦ g (TauCeti.unitInterval.cellIdx m x)) =
      fun x ↦ ∑ i ∈ Finset.range m,
        (TauCeti.unitInterval.cellIdx m ⁻¹' {i}).indicator (fun _ ↦ g i) x from
    funext (comp_cellIdx_eq_sum_indicator hm g)]
  exact integrable_finsetSum _ fun i _ ↦
    (integrable_const (g i)).indicator (TauCeti.unitInterval.measurableSet_preimage_cellIdx m i)

private lemma integral_comp_cellIdx_eq_inv_mul_sum_range {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) :
    (∫ x : unitInterval, g (TauCeti.unitInterval.cellIdx m x)) =
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g i := by
  calc
    (∫ x : unitInterval, g (TauCeti.unitInterval.cellIdx m x))
        = ∫ x : unitInterval, ∑ i ∈ Finset.range m,
            (TauCeti.unitInterval.cellIdx m ⁻¹' {i}).indicator (fun _ ↦ g i) x :=
          integral_congr_ae (Eventually.of_forall (comp_cellIdx_eq_sum_indicator hm g))
    _ = ∑ i ∈ Finset.range m,
          ∫ x : unitInterval,
            (TauCeti.unitInterval.cellIdx m ⁻¹' {i}).indicator (fun _ ↦ g i) x :=
          integral_finsetSum _ fun i _ ↦
            (integrable_const (g i)).indicator
              (TauCeti.unitInterval.measurableSet_preimage_cellIdx m i)
    _ = ∑ i ∈ Finset.range m, (m : ℝ)⁻¹ * g i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [integral_indicator_const _ (TauCeti.unitInterval.measurableSet_preimage_cellIdx m i),
            measureReal_def,
            TauCeti.unitInterval.volume_preimage_cellIdx (Finset.mem_range.mp hi),
            ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    _ = (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g i := (Finset.mul_sum _ _ _).symm

/-- Integrating a real function of the `m`-cell index (`0 < m`) over `unitInterval` yields the
uniform average `(m : ℝ)⁻¹ * ∑ i : Fin m, g i`. -/
theorem integral_comp_cellIdx {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) :
    (∫ x : unitInterval, g (TauCeti.unitInterval.cellIdx m x)) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, g i := by
  rw [integral_comp_cellIdx_eq_inv_mul_sum_range hm g, Fin.sum_univ_eq_sum_range]

/-- Predicate asserting that `f : unitInterval → ℝ` is constant on each cell of the `2 ^ L`-fold
dyadic equipartition `TauCeti.unitInterval.cellIdx (2 ^ L)`. -/
@[expose] def IsDyadicStep (L : ℕ) (f : unitInterval → ℝ) : Prop :=
  ∃ g : ℕ → ℝ, ∀ x : unitInterval, f x = g (TauCeti.unitInterval.cellIdx (2 ^ L) x)

/-- Definitional unfolding of `PaperLib.unitInterval.IsDyadicStep`. -/
theorem isDyadicStep_def (L : ℕ) (f : unitInterval → ℝ) :
    IsDyadicStep L f =
      ∃ g : ℕ → ℝ, ∀ x : unitInterval, f x = g (TauCeti.unitInterval.cellIdx (2 ^ L) x) := rfl

/-- Characterization of `PaperLib.unitInterval.IsDyadicStep`. -/
@[grind =]
theorem isDyadicStep_iff {L : ℕ} {f : unitInterval → ℝ} :
    IsDyadicStep L f ↔
      ∃ g : ℕ → ℝ, ∀ x : unitInterval, f x = g (TauCeti.unitInterval.cellIdx (2 ^ L) x) := Iff.rfl

/-- Any function explicitly factored through `TauCeti.unitInterval.cellIdx (2 ^ L)` is a dyadic
step function of level `L`. -/
theorem isDyadicStep_comp_cellIdx (L : ℕ) (g : ℕ → ℝ) :
    IsDyadicStep L (fun x : unitInterval ↦ g (TauCeti.unitInterval.cellIdx (2 ^ L) x)) :=
  ⟨g, fun _ ↦ rfl⟩

/-- Every constant function on `unitInterval` is a dyadic step function at every level `L`. -/
theorem IsDyadicStep.const (L : ℕ) (c : ℝ) : IsDyadicStep L (fun _ : unitInterval ↦ c) :=
  ⟨fun _ ↦ c, fun _ ↦ rfl⟩

/-- Monotonicity of dyadic step levels: a dyadic step function of level `M` is also a dyadic step
function of every finer level `L ≥ M`. -/
theorem IsDyadicStep.mono {M L : ℕ} {f : unitInterval → ℝ} (hML : M ≤ L)
    (hf : IsDyadicStep M f) : IsDyadicStep L f := by
  rcases hf with ⟨g, hg⟩
  refine ⟨fun u ↦ g (u / 2 ^ (L - M)), fun x ↦ ?_⟩
  have hpow : 2 ^ L = 2 ^ M * 2 ^ (L - M) := by rw [← pow_add]; congr 1; omega
  dsimp only
  rw [hg x, hpow, TauCeti.unitInterval.cellIdx_mul_div (by positivity) x]

/-- Every dyadic step function on `unitInterval` is measurable. -/
theorem IsDyadicStep.measurable {L : ℕ} {f : unitInterval → ℝ} (hf : IsDyadicStep L f) :
    Measurable f := by
  rcases hf with ⟨g, hg⟩
  rw [show f = g ∘ TauCeti.unitInterval.cellIdx (2 ^ L) from funext hg]
  exact (measurable_of_countable g).comp TauCeti.unitInterval.measurable_cellIdx

/-- Every dyadic step function on `unitInterval` is Bochner integrable. -/
theorem IsDyadicStep.integrable {L : ℕ} {f : unitInterval → ℝ} (hf : IsDyadicStep L f) :
    Integrable f := by
  rcases hf with ⟨g, hg⟩
  rw [show f = fun x ↦ g (TauCeti.unitInterval.cellIdx (2 ^ L) x) from funext hg]
  exact integrable_comp_cellIdx (by positivity) g

/-- Every dyadic step function on `unitInterval` is uniformly bounded in absolute value. -/
theorem IsDyadicStep.exists_abs_le {L : ℕ} {f : unitInterval → ℝ} (hf : IsDyadicStep L f) :
    ∃ B : ℝ, ∀ x : unitInterval, |f x| ≤ B := by
  rcases hf with ⟨g, hg⟩
  refine ⟨∑ i ∈ Finset.range (2 ^ L), |g i|, fun x ↦ ?_⟩
  rw [hg x]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i))
    (Finset.mem_range.mpr (TauCeti.unitInterval.cellIdx_lt (by positivity) x))

/-- Pointwise sum of two dyadic step functions of level `L` has level `L`. -/
theorem IsDyadicStep.add {L : ℕ} {f₁ f₂ : unitInterval → ℝ}
    (hf₁ : IsDyadicStep L f₁) (hf₂ : IsDyadicStep L f₂) :
    IsDyadicStep L (fun x ↦ f₁ x + f₂ x) := by
  rcases hf₁ with ⟨g₁, hg₁⟩; rcases hf₂ with ⟨g₂, hg₂⟩
  exact ⟨fun u ↦ g₁ u + g₂ u, fun x ↦ by dsimp only; rw [hg₁ x, hg₂ x]⟩

/-- Pointwise difference of two dyadic step functions of level `L` has level `L`. -/
theorem IsDyadicStep.sub {L : ℕ} {f₁ f₂ : unitInterval → ℝ}
    (hf₁ : IsDyadicStep L f₁) (hf₂ : IsDyadicStep L f₂) :
    IsDyadicStep L (fun x ↦ f₁ x - f₂ x) := by
  rcases hf₁ with ⟨g₁, hg₁⟩; rcases hf₂ with ⟨g₂, hg₂⟩
  exact ⟨fun u ↦ g₁ u - g₂ u, fun x ↦ by dsimp only; rw [hg₁ x, hg₂ x]⟩

/-- Pointwise negation of a dyadic step function of level `L` has level `L`. -/
theorem IsDyadicStep.neg {L : ℕ} {f : unitInterval → ℝ} (hf : IsDyadicStep L f) :
    IsDyadicStep L (fun x ↦ -f x) := by
  rcases hf with ⟨g, hg⟩
  exact ⟨fun u ↦ -g u, fun x ↦ by dsimp only; rw [hg x]⟩

/-- Scalar multiple of a dyadic step function of level `L` has level `L`. -/
theorem IsDyadicStep.smul {L : ℕ} {f : unitInterval → ℝ} (c : ℝ) (hf : IsDyadicStep L f) :
    IsDyadicStep L (fun x ↦ c * f x) := by
  rcases hf with ⟨g, hg⟩
  exact ⟨fun u ↦ c * g u, fun x ↦ by dsimp only; rw [hg x]⟩

/-- Pointwise product of two dyadic step functions of level `L` has level `L`. -/
theorem IsDyadicStep.mul {L : ℕ} {f₁ f₂ : unitInterval → ℝ}
    (hf₁ : IsDyadicStep L f₁) (hf₂ : IsDyadicStep L f₂) :
    IsDyadicStep L (fun x ↦ f₁ x * f₂ x) := by
  rcases hf₁ with ⟨g₁, hg₁⟩; rcases hf₂ with ⟨g₂, hg₂⟩
  exact ⟨fun u ↦ g₁ u * g₂ u, fun x ↦ by dsimp only; rw [hg₁ x, hg₂ x]⟩

/-- Finite sum of dyadic step functions of level `L` has level `L`. -/
theorem IsDyadicStep.finset_sum {ι : Type*} {L : ℕ} (s : Finset ι)
    {f : ι → unitInterval → ℝ} (hf : ∀ i ∈ s, IsDyadicStep L (f i)) :
    IsDyadicStep L (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsDyadicStep.const L 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- The `L`-th Rademacher sign function on `unitInterval`, equal to `+1` on even cells and `-1` on
odd cells of the `2 ^ (L + 1)`-fold dyadic equipartition. -/
@[expose] def rademacherSign (L : ℕ) (x : unitInterval) : ℝ :=
  if TauCeti.unitInterval.cellIdx (2 ^ (L + 1)) x % 2 = 0 then 1 else -1

/-- Definitional unfolding of `PaperLib.unitInterval.rademacherSign`. -/
theorem rademacherSign_def (L : ℕ) (x : unitInterval) :
    rademacherSign L x =
      if TauCeti.unitInterval.cellIdx (2 ^ (L + 1)) x % 2 = 0 then 1 else -1 := rfl

/-- Explicit representation of `rademacherSign L` as a composition with
`TauCeti.unitInterval.cellIdx (2 ^ (L + 1))`. -/
theorem rademacherSign_eq_comp_cellIdx (L : ℕ) :
    rademacherSign L =
      fun x : unitInterval ↦
        (fun u : ℕ ↦ if u % 2 = 0 then (1 : ℝ) else -1)
          (TauCeti.unitInterval.cellIdx (2 ^ (L + 1)) x) := rfl

/-- `rademacherSign L` is a dyadic step function of level `L + 1`. -/
theorem isDyadicStep_rademacherSign (L : ℕ) : IsDyadicStep (L + 1) (rademacherSign L) :=
  ⟨fun u ↦ if u % 2 = 0 then 1 else -1, fun _ ↦ rfl⟩

/-- `rademacherSign L` is measurable on `unitInterval`. -/
@[fun_prop]
theorem measurable_rademacherSign (L : ℕ) : Measurable (rademacherSign L) :=
  (isDyadicStep_rademacherSign L).measurable

/-- `rademacherSign L` is Bochner integrable on `unitInterval`. -/
theorem integrable_rademacherSign (L : ℕ) : Integrable (rademacherSign L) :=
  (isDyadicStep_rademacherSign L).integrable

@[simp, grind =]
theorem rademacherSign_mul_self_apply (L : ℕ) (x : unitInterval) :
    rademacherSign L x * rademacherSign L x = 1 := by
  rw [rademacherSign_def]; split_ifs <;> norm_num

@[simp, grind =]
theorem rademacherSign_sq (L : ℕ) (x : unitInterval) : (rademacherSign L x) ^ 2 = 1 := by
  rw [sq, rademacherSign_mul_self_apply]

@[simp, grind =]
theorem abs_rademacherSign (L : ℕ) (x : unitInterval) : |rademacherSign L x| = 1 := by
  rw [rademacherSign_def]; split_ifs <;> norm_num

private lemma sum_range_two_mul_div_mul_parity (N : ℕ) (g : ℕ → ℝ) :
    (∑ u ∈ Finset.range (N * 2), g (u / 2) * (if u % 2 = 0 then (1 : ℝ) else -1)) = 0 := by
  induction N with
  | zero => simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [show (n + 1) * 2 = (n * 2 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (n * 2) / 2 = n by omega, show (n * 2) % 2 = 0 by omega,
      show (n * 2 + 1) / 2 = n by omega, show (n * 2 + 1) % 2 = 1 by omega]
    norm_num

/-- `rademacherSign L` is orthogonal in `L²(unitInterval)` to every dyadic step function of coarser
or equal level `M ≤ L`. -/
theorem integral_comp_cellIdx_mul_rademacherSign {M L : ℕ} (hML : M ≤ L) (g : ℕ → ℝ) :
    (∫ x : unitInterval,
      g (TauCeti.unitInterval.cellIdx (2 ^ M) x) * rademacherSign L x) = 0 := by
  have hpowM : 2 ^ L = 2 ^ M * 2 ^ (L - M) := by rw [← pow_add]; congr 1; omega
  have hpowL : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
  let G : ℕ → ℝ := fun u ↦ g ((u / 2) / 2 ^ (L - M)) * (if u % 2 = 0 then (1 : ℝ) else -1)
  have hcongr :
      (fun x : unitInterval ↦
          g (TauCeti.unitInterval.cellIdx (2 ^ M) x) * rademacherSign L x) =
        fun x : unitInterval ↦ G (TauCeti.unitInterval.cellIdx (2 ^ (L + 1)) x) := by
    ext x
    have hc1 : TauCeti.unitInterval.cellIdx (2 ^ L) x / 2 ^ (L - M) =
        TauCeti.unitInterval.cellIdx (2 ^ M) x := by
      rw [hpowM]; exact TauCeti.unitInterval.cellIdx_mul_div (by positivity) x
    have hc2 : TauCeti.unitInterval.cellIdx (2 ^ (L + 1)) x / 2 =
        TauCeti.unitInterval.cellIdx (2 ^ L) x := by
      rw [hpowL]; exact TauCeti.unitInterval.cellIdx_mul_div (by decide) x
    dsimp only [G]
    rw [rademacherSign_def, hc2, hc1]
  rw [hcongr, integral_comp_cellIdx_eq_inv_mul_sum_range (by positivity) G, hpowL]
  dsimp only [G]
  rw [sum_range_two_mul_div_mul_parity (2 ^ L) (fun k ↦ g (k / 2 ^ (L - M))), mul_zero]

/-- Any dyadic step function `f` of level `M ≤ L` integrates to `0` against `rademacherSign L`. -/
theorem IsDyadicStep.integral_mul_rademacherSign {M L : ℕ} {f : unitInterval → ℝ}
    (hML : M ≤ L) (hf : IsDyadicStep M f) :
    (∫ x : unitInterval, f x * rademacherSign L x) = 0 := by
  rcases hf with ⟨g, hg⟩
  rw [show (fun x : unitInterval ↦ f x * rademacherSign L x) =
      fun x ↦ g (TauCeti.unitInterval.cellIdx (2 ^ M) x) * rademacherSign L x from
    funext fun x ↦ by rw [hg x]]
  exact integral_comp_cellIdx_mul_rademacherSign hML g

/-- Commuted form of `IsDyadicStep.integral_mul_rademacherSign`. -/
theorem IsDyadicStep.integral_rademacherSign_mul {M L : ℕ} {f : unitInterval → ℝ}
    (hML : M ≤ L) (hf : IsDyadicStep M f) :
    (∫ x : unitInterval, rademacherSign L x * f x) = 0 := by
  rw [show (fun x : unitInterval ↦ rademacherSign L x * f x) =
      fun x ↦ f x * rademacherSign L x from funext fun _ ↦ mul_comm _ _]
  exact hf.integral_mul_rademacherSign hML

/-- Every Rademacher sign function has mean zero over `unitInterval`. -/
theorem integral_rademacherSign (L : ℕ) :
    (∫ x : unitInterval, rademacherSign L x) = 0 := by
  simpa only [one_mul] using
    (IsDyadicStep.const 0 (1 : ℝ)).integral_mul_rademacherSign (Nat.zero_le L)

/-- Distinct Rademacher sign functions are orthogonal in `L²(unitInterval)`. -/
theorem integral_rademacherSign_mul_of_ne {L₁ L₂ : ℕ} (h : L₁ ≠ L₂) :
    (∫ x : unitInterval, rademacherSign L₁ x * rademacherSign L₂ x) = 0 := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact (isDyadicStep_rademacherSign L₁).integral_mul_rademacherSign hlt
  · exact (isDyadicStep_rademacherSign L₂).integral_rademacherSign_mul hgt

/-- Each Rademacher sign function has unit `L²(unitInterval)` norm squared. -/
theorem integral_rademacherSign_mul_self (L : ℕ) :
    (∫ x : unitInterval, rademacherSign L x * rademacherSign L x) = 1 := by
  have heq : (fun x : unitInterval ↦ rademacherSign L x * rademacherSign L x) =
      fun x ↦ (fun _ : ℕ ↦ (1 : ℝ)) (TauCeti.unitInterval.cellIdx 1 x) :=
    funext fun x ↦ rademacherSign_mul_self_apply L x
  rw [heq, integral_comp_cellIdx_eq_inv_mul_sum_range (m := 1) (by decide) (fun _ ↦ (1 : ℝ))]
  norm_num

/-- Multiplying two functions by the same `rademacherSign L` preserves their `L²(unitInterval)`
inner product pointwise and in integral. -/
theorem integral_rademacherSign_mul_mul_rademacherSign_mul (L : ℕ) (f₁ f₂ : unitInterval → ℝ) :
    (∫ x : unitInterval, (rademacherSign L x * f₁ x) * (rademacherSign L x * f₂ x)) =
      ∫ x : unitInterval, f₁ x * f₂ x := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  calc
    (rademacherSign L x * f₁ x) * (rademacherSign L x * f₂ x)
        = (rademacherSign L x * rademacherSign L x) * (f₁ x * f₂ x) := by ring
    _ = f₁ x * f₂ x := by rw [rademacherSign_mul_self_apply, one_mul]

/-- Multiplying a dyadic step function of level `M ≤ L + 1` by `rademacherSign L` produces a dyadic
step function of level `L + 1`. -/
theorem IsDyadicStep.rademacherSign_mul {M L : ℕ} {f : unitInterval → ℝ}
    (hML : M ≤ L + 1) (hf : IsDyadicStep M f) :
    IsDyadicStep (L + 1) (fun x ↦ rademacherSign L x * f x) :=
  (isDyadicStep_rademacherSign L).mul (hf.mono hML)

/-- If `h` and `f` are dyadic step functions of levels `M₁ ≤ L` and `M₂ ≤ L`, then `h` is
orthogonal to `rademacherSign L * f` in `L²(unitInterval)`. -/
theorem integral_mul_rademacherSign_mul_eq_zero {M₁ M₂ L : ℕ} {h f : unitInterval → ℝ}
    (hM₁ : M₁ ≤ L) (hM₂ : M₂ ≤ L) (hh : IsDyadicStep M₁ h) (hf : IsDyadicStep M₂ f) :
    (∫ x : unitInterval, h x * (rademacherSign L x * f x)) = 0 := by
  rw [show (fun x : unitInterval ↦ h x * (rademacherSign L x * f x)) =
      fun x ↦ (h x * f x) * rademacherSign L x from funext fun _ ↦ by ring]
  exact ((hh.mono hM₁).mul (hf.mono hM₂)).integral_mul_rademacherSign le_rfl

/-- Commuted form of `integral_mul_rademacherSign_mul_eq_zero`. -/
theorem integral_rademacherSign_mul_mul_eq_zero {M₁ M₂ L : ℕ} {h f : unitInterval → ℝ}
    (hM₁ : M₁ ≤ L) (hM₂ : M₂ ≤ L) (hh : IsDyadicStep M₁ h) (hf : IsDyadicStep M₂ f) :
    (∫ x : unitInterval, (rademacherSign L x * f x) * h x) = 0 := by
  rw [show (fun x : unitInterval ↦ (rademacherSign L x * f x) * h x) =
      fun x ↦ h x * (rademacherSign L x * f x) from funext fun _ ↦ mul_comm _ _]
  exact integral_mul_rademacherSign_mul_eq_zero hM₁ hM₂ hh hf

/-! ### 2. Discrete Combinatorial Sums and Menchoff Cauchy-Step Kernel -/

private lemma sum_range_mul_div (M d : ℕ) (hd : 0 < d) (g : ℕ → ℝ) :
    (∑ u ∈ Finset.range (M * d), g (u / d)) = (d : ℝ) * ∑ r ∈ Finset.range M, g r := by
  induction M with
  | zero => simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hconst : ∀ t ∈ Finset.range d, g ((m * d + t) / d) = g m := fun t ht ↦ by
      rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt (Finset.mem_range.mp ht), add_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_range_mul_mod (M p : ℕ) (hp : 0 < p) (G : ℕ → ℕ → ℝ) :
    (∑ v ∈ Finset.range (M * p), G (v / p) (v % p)) =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range p, G a b := by
  induction M with
  | zero => simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hlt : b < p := Finset.mem_range.mp hb
    rw [show (m * p + b) / p = m by
        rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero],
      show (m * p + b) % p = b by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]]

private lemma mod_eq_if_of_lt_two_mul {a N : ℕ} (ha : a < 2 * N) :
    a % N = if a < N then a else a - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a = N + (a - N) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma sum_range_add_mod {N : ℕ} (hN : 0 < N) (K : ℕ) (F : ℕ → ℝ) :
    (∑ u ∈ Finset.range N, F ((u + K) % N)) = ∑ v ∈ Finset.range N, F v := by
  let k : ℕ := K % N
  have hk : k < N := Nat.mod_lt K hN
  have hmodK : ∀ u : ℕ, (u + K) % N = (u + k) % N := fun u ↦ by
    dsimp only [k]; rw [Nat.add_mod u (K % N), Nat.mod_mod, ← Nat.add_mod]
  simp_rw [hmodK]
  refine Finset.sum_bij (fun u _ ↦ (u + k) % N) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ < N := Finset.mem_range.mp hu₁
    have h2 : u₂ < N := Finset.mem_range.mp hu₂
    rw [mod_eq_if_of_lt_two_mul (by omega), mod_eq_if_of_lt_two_mul (by omega)] at heq
    split_ifs at heq <;> omega
  · intro v hv
    have hvlt : v < N := Finset.mem_range.mp hv
    let k' : ℕ := (N - k) % N
    refine ⟨(v + k') % N, Finset.mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
    have hk' : k' < N := Nat.mod_lt _ hN
    have hvk' : (v + k') % N < N := Nat.mod_lt _ hN
    rw [mod_eq_if_of_lt_two_mul (a := (v + k') % N + k) (by omega),
      mod_eq_if_of_lt_two_mul (a := v + k') (by omega)]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hk'0 : k' = 0 := by dsimp only [k']; rw [hk0, Nat.sub_zero, Nat.mod_self]
      simp only [hk0, hk'0, add_zero, hvlt, ↓reduceIte]
    · have hk'eq : k' = N - k := Nat.mod_eq_of_lt (by omega)
      split_ifs <;> omega

private lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) ^ 2)) ≤ 2 := by
  rcases N with _ | m
  · norm_num
  · rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    rw [h0]
    have hterm : ∀ k ∈ Finset.range m,
        1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      intro k _
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      have hpos : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
      have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, hdiff]
      exact one_div_le_one_div_of_le hpos (by nlinarith [hk0])
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) m] at hsum
    have h0' : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith [h0', hsum, hpos]

private lemma sum_inv_add_half_sq_le_six (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1 / 2) ^ 2)) ≤ 6 := by
  rcases N with _ | m
  · norm_num
  · rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 = 4 := by norm_num
    rw [h0]
    have hle : ∀ k ∈ Finset.range m,
        1 / (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := fun k _ ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hk0])
    linarith [(Finset.sum_le_sum hle).trans (sum_inv_sq_le_two m)]

private lemma le_sum_inv_add_half_pow (K : ℕ) :
    2 + (K : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ K), 1 / ((m : ℝ) + 1 / 2) := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega, Finset.sum_range_add]
    have hterm : ∀ m ∈ Finset.range (2 ^ k),
        1 / (2 * (2 ^ k : ℝ)) ≤ 1 / (((2 ^ k + m : ℕ) : ℝ) + 1 / 2) := by
      intro m hm
      have hmR : (m : ℝ) + 1 ≤ (2 ^ k : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have htail : (1 / 2 : ℝ) ≤
        ∑ m ∈ Finset.range (2 ^ k), 1 / (((2 ^ k + m : ℕ) : ℝ) + 1 / 2) := by
      calc
        (1 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) * (1 / (2 * (2 ^ k : ℝ))) := by
          push_cast; have hp : (2 ^ k : ℝ) ≠ 0 := by positivity
          field_simp
        _ = ∑ _ ∈ Finset.range (2 ^ k), 1 / (2 * (2 ^ k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range (2 ^ k), 1 / (((2 ^ k + m : ℕ) : ℝ) + 1 / 2) :=
          Finset.sum_le_sum hterm
    push_cast at htail ⊢
    linarith

private lemma int_sub_half_ne_zero (z : ℤ) : (z : ℝ) - 1 / 2 ≠ 0 := by
  intro h
  have h2 : (2 * z : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z : ℝ) = 1)
  omega

private lemma one_div_mul_one_div_eq {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : b - a = d) : (1 / a) * (1 / b) = (1 / d) * (1 / a - 1 / b) := by
  rw [← h]
  have hba : b - a ≠ 0 := by rw [h]; exact hd
  field_simp

private noncomputable def shiftedInv (p m : ℕ) : ℝ :=
  1 / ((m : ℝ) - (3 * (p : ℝ) - 1 / 2))

private lemma shiftedInv_denom_ne_zero (p m : ℕ) :
    (m : ℝ) - (3 * (p : ℝ) - 1 / 2) ≠ 0 := by
  rw [show (m : ℝ) - (3 * (p : ℝ) - 1 / 2) =
      (((m : ℤ) - 3 * (p : ℤ) + 1 : ℤ) : ℝ) - 1 / 2 by push_cast; ring]
  exact int_sub_half_ne_zero _

private noncomputable def menchoffCauchy (q j u : ℕ) : ℝ :=
  1 / ((j : ℝ) + (2 ^ q : ℝ) - ((u / 2 ^ (q - 2) : ℕ) : ℝ) - 1 / 2)

private noncomputable def menchoffGram (q i j : ℕ) : ℝ :=
  ∑ u ∈ Finset.range ((2 ^ q) ^ 2), menchoffCauchy q i u * menchoffCauchy q j u

private lemma menchoffGram_comm (q i j : ℕ) :
    menchoffGram q i j = menchoffGram q j i := by
  simp only [menchoffGram, mul_comm]

private lemma four_mul_sub_two_pow {q : ℕ} (hq : 2 ≤ q) : 4 * 2 ^ (q - 2) = 2 ^ q := by
  have h : 2 ^ 2 * 2 ^ (q - 2) = 2 ^ q := by rw [← pow_add]; congr 1; omega
  simpa only [show (2 ^ 2 : ℕ) = 4 by decide] using h

private lemma menchoffGram_eq_mul_sum_shiftedInv {q : ℕ} (hq : 2 ≤ q) (i j : ℕ) :
    menchoffGram q i j =
      (2 ^ (q - 2) : ℝ) *
        ∑ t ∈ Finset.range (4 * 2 ^ q),
          shiftedInv (2 ^ q) (t + i) * shiftedInv (2 ^ q) (t + j) := by
  let p : ℕ := 2 ^ q
  let d : ℕ := 2 ^ (q - 2)
  have h4d : 4 * d = p := four_mul_sub_two_pow hq
  have hp2 : (2 ^ q) ^ 2 = (4 * p) * d := by change p ^ 2 = (4 * p) * d; nlinarith [h4d]
  rw [menchoffGram, hp2]
  let g : ℕ → ℝ := fun r ↦
    (1 / ((i : ℝ) + (2 ^ q : ℝ) - (r : ℝ) - 1 / 2)) *
      (1 / ((j : ℝ) + (2 ^ q : ℝ) - (r : ℝ) - 1 / 2))
  have hfun : ∀ u : ℕ, menchoffCauchy q i u * menchoffCauchy q j u = g (u / d) := fun _ ↦ rfl
  simp_rw [hfun]
  rw [sum_range_mul_div (4 * p) d (by positivity) g,
    show ((d : ℕ) : ℝ) = (2 ^ (q - 2) : ℝ) by dsimp only [d]; push_cast; rfl]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ 4 * p - 1 := by have := Finset.mem_range.mp hr; omega
  have hcast : ((4 * p - 1 - r : ℕ) : ℝ) = 4 * (2 ^ q : ℝ) - 1 - (r : ℝ) := by
    rw [Nat.cast_sub hrle, Nat.cast_sub (by positivity : 0 < 4 * p)]; dsimp only [p]; push_cast; rfl
  dsimp only [g, shiftedInv]
  dsimp only [p] at hcast ⊢
  push_cast
  rw [hcast]
  exact congrArg₂ (· * ·) (congrArg (1 / ·) (by ring)) (congrArg (1 / ·) (by ring))

private lemma abs_menchoffGram_le_half_of_lt {q i j : ℕ} (hq : 2 ≤ q)
    (hij : i < j) (hj : j < 2 ^ q) :
    |menchoffGram q i j| ≤ 1 / 2 := by
  let p : ℕ := 2 ^ q
  let Δ : ℕ := j - i
  have hΔpos : 0 < Δ := by omega
  have h4d : (4 : ℝ) * (2 ^ (q - 2) : ℝ) = (2 ^ q : ℝ) := by
    exact_mod_cast four_mul_sub_two_pow hq
  have hpR : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
  have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔpos
  rw [menchoffGram_eq_mul_sum_shiftedInv hq i j]
  have hpf : ∀ t : ℕ,
      shiftedInv p (t + i) * shiftedInv p (t + j) =
        (1 / (Δ : ℝ)) * (shiftedInv p (t + i) - shiftedInv p (t + i + Δ)) := by
    intro t
    rw [show t + j = t + i + Δ by omega]
    refine one_div_mul_one_div_eq (shiftedInv_denom_ne_zero p (t + i))
      (shiftedInv_denom_ne_zero p (t + i + Δ)) hΔR.ne' ?_
    push_cast; ring
  change |(2 ^ (q - 2) : ℝ) * ∑ t ∈ Finset.range (4 * p),
      shiftedInv p (t + i) * shiftedInv p (t + j)| ≤ 1 / 2
  simp_rw [hpf, ← Finset.mul_sum]
  have htel :
      (∑ t ∈ Finset.range (4 * p), (shiftedInv p (t + i) - shiftedInv p (t + i + Δ))) =
        (∑ t ∈ Finset.range Δ, shiftedInv p (t + i)) -
          ∑ t ∈ Finset.range Δ, shiftedInv p (4 * p + t + i) := by
    have hA := Finset.sum_range_add (fun t ↦ shiftedInv p (t + i)) (4 * p) Δ
    have hB := Finset.sum_range_add (fun t ↦ shiftedInv p (t + i)) Δ (4 * p)
    rw [Nat.add_comm Δ (4 * p)] at hB
    have hB' : (∑ x ∈ Finset.range (4 * p), shiftedInv p (Δ + x + i)) =
        ∑ t ∈ Finset.range (4 * p), shiftedInv p (t + i + Δ) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [show Δ + t + i = t + i + Δ by omega]
    rw [Finset.sum_sub_distrib]; linarith [hA, hB, hB']
  rw [htel]
  have hp_eq : ((p : ℕ) : ℝ) = (2 ^ q : ℝ) := by dsimp only [p]; push_cast; rfl
  have hlow : ∀ t ∈ Finset.range Δ, |shiftedInv p (t + i)| ≤ 1 / (2 ^ q : ℝ) := by
    intro t ht
    have htip : t + i < p := by have := Finset.mem_range.mp ht; omega
    have htiR : ((t + i : ℕ) : ℝ) + 1 ≤ (2 ^ q : ℝ) := by rw [← hp_eq]; exact_mod_cast htip
    simp only [shiftedInv, hp_eq, one_div, abs_inv]
    exact inv_anti₀ hpR (by rw [abs_of_neg (by linarith)]; linarith)
  have hhigh : ∀ t ∈ Finset.range Δ, |shiftedInv p (4 * p + t + i)| ≤ 1 / (2 ^ q : ℝ) := by
    intro t _
    have hge : 4 * p ≤ 4 * p + t + i := by omega
    have hge' : ((4 * p : ℕ) : ℝ) ≤ ((4 * p + t + i : ℕ) : ℝ) := by exact_mod_cast hge
    have h4p : ((4 * p : ℕ) : ℝ) = 4 * (2 ^ q : ℝ) := by push_cast [hp_eq]; rfl
    simp only [shiftedInv, hp_eq, one_div, abs_inv]
    exact inv_anti₀ hpR (by rw [abs_of_pos (by linarith)]; linarith)
  have hsum1 : |∑ t ∈ Finset.range Δ, shiftedInv p (t + i)| ≤ (Δ : ℝ) * (1 / (2 ^ q : ℝ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hlow).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
  have hsum2 : |∑ t ∈ Finset.range Δ, shiftedInv p (4 * p + t + i)| ≤
      (Δ : ℝ) * (1 / (2 ^ q : ℝ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hhigh).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
  have hdiff_abs :
      |(∑ t ∈ Finset.range Δ, shiftedInv p (t + i)) -
          ∑ t ∈ Finset.range Δ, shiftedInv p (4 * p + t + i)| ≤
        2 * (Δ : ℝ) * (1 / (2 ^ q : ℝ)) := by
    linarith [abs_sub (∑ t ∈ Finset.range Δ, shiftedInv p (t + i))
      (∑ t ∈ Finset.range Δ, shiftedInv p (4 * p + t + i))]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ (q - 2) : ℝ)),
    abs_of_pos (one_div_pos.mpr hΔR)]
  calc
    (2 ^ (q - 2) : ℝ) * ((1 / (Δ : ℝ)) *
        |(∑ t ∈ Finset.range Δ, shiftedInv p (t + i)) -
          ∑ t ∈ Finset.range Δ, shiftedInv p (4 * p + t + i)|)
        ≤ (2 ^ (q - 2) : ℝ) * ((1 / (Δ : ℝ)) * (2 * (Δ : ℝ) * (1 / (2 ^ q : ℝ)))) := by gcongr
    _ = 1 / 2 := by
          have hpne : (2 ^ q : ℝ) ≠ 0 := hpR.ne'
          have hΔne : (Δ : ℝ) ≠ 0 := hΔR.ne'
          field_simp; linarith [h4d]

private lemma abs_menchoffGram_le_half {q i j : ℕ} (hq : 2 ≤ q)
    (hi : i < 2 ^ q) (hj : j < 2 ^ q) (hne : i ≠ j) :
    |menchoffGram q i j| ≤ 1 / 2 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact abs_menchoffGram_le_half_of_lt hq hlt hj
  · rw [menchoffGram_comm]; exact abs_menchoffGram_le_half_of_lt hq hgt hi

private lemma menchoffGram_self_nonneg (q j : ℕ) : 0 ≤ menchoffGram q j j :=
  Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (menchoffCauchy q j u)

private lemma menchoffGram_self_le {q j : ℕ} (hq : 2 ≤ q) (hj : j < 2 ^ q) :
    menchoffGram q j j ≤ 3 * (2 ^ q : ℝ) := by
  let p : ℕ := 2 ^ q
  have h4d : (4 : ℝ) * (2 ^ (q - 2) : ℝ) = (2 ^ q : ℝ) := by exact_mod_cast four_mul_sub_two_pow hq
  rw [menchoffGram_eq_mul_sum_shiftedInv hq j j]
  let t₀ : ℕ := 3 * p - j
  have hsplit : 4 * 2 ^ q = t₀ + (4 * p - t₀) := by change 4 * p = t₀ + (4 * p - t₀); omega
  have hp_eq : ((p : ℕ) : ℝ) = (2 ^ q : ℝ) := by dsimp only [p]; push_cast; rfl
  have hsum_le :
      (∑ t ∈ Finset.range (4 * 2 ^ q),
        shiftedInv (2 ^ q) (t + j) * shiftedInv (2 ^ q) (t + j)) ≤ 12 := by
    rw [hsplit, Finset.sum_range_add]
    have hpart1 :
        (∑ t ∈ Finset.range t₀, shiftedInv (2 ^ q) (t + j) * shiftedInv (2 ^ q) (t + j)) =
          ∑ k ∈ Finset.range t₀, 1 / ((k : ℝ) + 1 / 2) ^ 2 := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < t₀ := Finset.mem_range.mp hk
      have hidx : t₀ - 1 - k + j = 3 * p - 1 - k := by omega
      have hcast : ((3 * p - 1 - k : ℕ) : ℝ) = 3 * (2 ^ q : ℝ) - 1 - (k : ℝ) := by
        rw [show 3 * p - 1 - k = 3 * p - (k + 1) by omega, Nat.cast_sub (by omega)]
        push_cast [hp_eq]; ring
      dsimp only [shiftedInv]
      rw [hidx, hcast, Nat.cast_pow, Nat.cast_ofNat, div_mul_div_comm, one_mul, ← sq]
      congr 1; ring
    have hpart2 :
        (∑ k ∈ Finset.range (4 * p - t₀),
            shiftedInv (2 ^ q) (t₀ + k + j) * shiftedInv (2 ^ q) (t₀ + k + j)) =
          ∑ k ∈ Finset.range (4 * p - t₀), 1 / ((k : ℝ) + 1 / 2) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [shiftedInv]
      rw [show t₀ + k + j = 3 * p + k by omega]
      push_cast [hp_eq]
      rw [div_mul_div_comm, one_mul, ← sq]
      congr 1; ring
    rw [hpart1, hpart2]
    linarith [sum_inv_add_half_sq_le_six t₀, sum_inv_add_half_sq_le_six (4 * p - t₀)]
  calc
    (2 ^ (q - 2) : ℝ) * ∑ t ∈ Finset.range (4 * 2 ^ q),
        shiftedInv (2 ^ q) (t + j) * shiftedInv (2 ^ q) (t + j)
        ≤ (2 ^ (q - 2) : ℝ) * 12 := by gcongr
    _ = 3 * (2 ^ q : ℝ) := by linarith [h4d]

private noncomputable def menchoffDefect (q j : ℕ) : ℝ :=
  4 * (2 ^ q : ℝ) -
    (menchoffGram q j j +
      ∑ b ∈ Finset.range (2 ^ q), if b = j then 0 else |menchoffGram q j b|)

private lemma menchoffDefect_nonneg {q j : ℕ} (hq : 2 ≤ q) (hj : j < 2 ^ q) :
    0 ≤ menchoffDefect q j := by
  have hoff :
      (∑ b ∈ Finset.range (2 ^ q), if b = j then (0 : ℝ) else |menchoffGram q j b|) ≤
        (2 ^ q : ℝ) / 2 := by
    calc
      (∑ b ∈ Finset.range (2 ^ q), if b = j then (0 : ℝ) else |menchoffGram q j b|)
          ≤ ∑ _ ∈ Finset.range (2 ^ q), (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            split_ifs with hbj
            · norm_num
            · exact abs_menchoffGram_le_half hq hj (Finset.mem_range.mp hb) (Ne.symm hbj)
      _ = (2 ^ q : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hdiag := menchoffGram_self_le hq hj
  have hp0 : (0 : ℝ) ≤ (2 ^ q : ℝ) := by positivity
  rw [menchoffDefect]
  linarith

private lemma menchoffDefect_le {q j : ℕ} : menchoffDefect q j ≤ 4 * (2 ^ q : ℝ) := by
  have h1 := menchoffGram_self_nonneg q j
  have h2 : 0 ≤ ∑ b ∈ Finset.range (2 ^ q), if b = j then (0 : ℝ) else |menchoffGram q j b| :=
    Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity
  rw [menchoffDefect]; linarith

private noncomputable def menchoffCorr (q j a b : ℕ) : ℝ :=
  if a = b then
    if j = a then Real.sqrt (menchoffDefect q a) else 0
  else if a < b then
    if j = a then Real.sqrt |menchoffGram q a b|
    else if j = b then
      -(if 0 ≤ menchoffGram q a b then 1 else -1) * Real.sqrt |menchoffGram q a b|
    else 0
  else 0

private noncomputable def menchoffBaseRaw (q j u : ℕ) : ℝ :=
  if u < (2 ^ q) ^ 2 then
    menchoffCauchy q j u
  else if u < 2 * (2 ^ q) ^ 2 then
    menchoffCorr q j ((u - (2 ^ q) ^ 2) / 2 ^ q) ((u - (2 ^ q) ^ 2) % 2 ^ q)
  else 0

private lemma sum_menchoffBaseRaw_mul_eq (q i j : ℕ) :
    (∑ u ∈ Finset.range (2 * (2 ^ q) ^ 2), menchoffBaseRaw q i u * menchoffBaseRaw q j u) =
      menchoffGram q i j +
        ∑ a ∈ Finset.range (2 ^ q), ∑ b ∈ Finset.range (2 ^ q),
          menchoffCorr q i a b * menchoffCorr q j a b := by
  let p : ℕ := 2 ^ q
  have hp : 0 < p := by positivity
  rw [show 2 * (2 ^ q) ^ 2 = p ^ 2 + p * p by dsimp only [p]; ring, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hult : u < (2 ^ q) ^ 2 := Finset.mem_range.mp hu
    simp only [menchoffBaseRaw, hult, ↓reduceIte]
  · have hrew : ∀ v ∈ Finset.range (p * p),
        menchoffBaseRaw q i (p ^ 2 + v) * menchoffBaseRaw q j (p ^ 2 + v) =
          menchoffCorr q i (v / p) (v % p) * menchoffCorr q j (v / p) (v % p) := by
      intro v hv
      have hvlt : v < p * p := Finset.mem_range.mp hv
      have h1 : ¬ p ^ 2 + v < (2 ^ q) ^ 2 := by change ¬ p ^ 2 + v < p ^ 2; omega
      have h2 : p ^ 2 + v < 2 * (2 ^ q) ^ 2 := by change p ^ 2 + v < 2 * p ^ 2; nlinarith
      have hsub : p ^ 2 + v - (2 ^ q) ^ 2 = v := by change p ^ 2 + v - p ^ 2 = v; omega
      simp only [menchoffBaseRaw, h1, h2, hsub, ↓reduceIte]; rfl
    rw [Finset.sum_congr rfl hrew]
    exact sum_range_mul_mod p p hp (fun a b ↦ menchoffCorr q i a b * menchoffCorr q j a b)

private lemma sum_menchoffBaseRaw_mul_of_lt {q i j : ℕ}
    (hij : i < j) (hj : j < 2 ^ q) :
    (∑ u ∈ Finset.range (2 * (2 ^ q) ^ 2), menchoffBaseRaw q i u * menchoffBaseRaw q j u) = 0 := by
  rw [sum_menchoffBaseRaw_mul_eq]
  have hi_mem : i ∈ Finset.range (2 ^ q) := Finset.mem_range.mpr (lt_trans hij hj)
  have hj_mem : j ∈ Finset.range (2 ^ q) := Finset.mem_range.mpr hj
  have hdouble :
      (∑ a ∈ Finset.range (2 ^ q), ∑ b ∈ Finset.range (2 ^ q),
          menchoffCorr q i a b * menchoffCorr q j a b) = -menchoffGram q i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [menchoffCorr, ne_of_lt hij, hij, (ne_of_lt hij).symm, ↓reduceIte]
        let g : ℝ := menchoffGram q i j
        calc
          Real.sqrt |g| * (-(if 0 ≤ g then (1 : ℝ) else -1) * Real.sqrt |g|)
              = -(if 0 ≤ g then (1 : ℝ) else -1) * (Real.sqrt |g| * Real.sqrt |g|) := by ring
          _ = -(if 0 ≤ g then (1 : ℝ) else -1) * |g| := by rw [Real.mul_self_sqrt (abs_nonneg g)]
          _ = -g := by
                split_ifs with hg
                · rw [abs_of_nonneg hg]; ring
                · rw [abs_of_neg (lt_of_not_ge hg)]; ring
      · intro b _ hbj; simp only [menchoffCorr]; (split_ifs <;> try omega); all_goals ring
      · exact fun hnot ↦ absurd hj_mem hnot
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp only [menchoffCorr]; (split_ifs <;> try omega); all_goals ring
    · exact fun hnot ↦ absurd hi_mem hnot
  linarith

private lemma sum_menchoffBaseRaw_sq {q j : ℕ} (hq : 2 ≤ q) (hj : j < 2 ^ q) :
    (∑ u ∈ Finset.range (2 * (2 ^ q) ^ 2),
      menchoffBaseRaw q j u * menchoffBaseRaw q j u) = 4 * (2 ^ q : ℝ) := by
  rw [sum_menchoffBaseRaw_mul_eq]
  let p : ℕ := 2 ^ q
  have hrow : ∀ a ∈ Finset.range p,
      (∑ b ∈ Finset.range p, menchoffCorr q j a b * menchoffCorr q j a b) =
        (if a < j then |menchoffGram q j a| else 0) +
          (if a = j then
            menchoffDefect q j + ∑ b ∈ Finset.range p, if j < b then |menchoffGram q j b| else 0
          else 0) := by
    intro a _
    rcases lt_trichotomy a j with haj | rfl | hja
    · have hj_mem : j ∈ Finset.range p := Finset.mem_range.mpr hj
      simp only [haj, ne_of_lt haj, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single j]
      · simp only [menchoffCorr, ne_of_lt haj, haj, (ne_of_lt haj).symm, ↓reduceIte]
        let g : ℝ := menchoffGram q a j
        have hsign : (-(if 0 ≤ g then (1 : ℝ) else -1)) *
            (-(if 0 ≤ g then (1 : ℝ) else -1)) = 1 := by split_ifs <;> norm_num
        calc
          (-(if 0 ≤ g then (1 : ℝ) else -1) * Real.sqrt |g|) *
              (-(if 0 ≤ g then (1 : ℝ) else -1) * Real.sqrt |g|)
              = ((-(if 0 ≤ g then (1 : ℝ) else -1)) * (-(if 0 ≤ g then (1 : ℝ) else -1))) *
                  (Real.sqrt |g| * Real.sqrt |g|) := by ring
          _ = |g| := by rw [hsign, one_mul, Real.mul_self_sqrt (abs_nonneg g)]
          _ = |menchoffGram q j a| := by dsimp only [g]; rw [menchoffGram_comm]
      · intro b _ hbj; simp only [menchoffCorr]; (split_ifs <;> try omega); all_goals ring
      · exact fun hnot ↦ absurd hj_mem hnot
    · simp only [lt_irrefl, ↓reduceIte, zero_add]
      have hterm : ∀ b ∈ Finset.range p,
          menchoffCorr q a a b * menchoffCorr q a a b =
            (if b = a then menchoffDefect q a else 0) +
              (if a < b then |menchoffGram q a b| else 0) := by
        intro b _
        rcases lt_trichotomy a b with hab | rfl | hba
        · simp only [menchoffCorr, ne_of_lt hab, hab, ne_of_gt hab, ↓reduceIte, zero_add]
          exact Real.mul_self_sqrt (abs_nonneg _)
        · simp only [menchoffCorr, lt_irrefl, ↓reduceIte, add_zero]
          exact Real.mul_self_sqrt (menchoffDefect_nonneg hq hj)
        · simp only [menchoffCorr, ne_of_gt hba, not_lt_of_gt hba, ne_of_lt hba, ↓reduceIte,
            add_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      have ha_mem : a ∈ Finset.range p := Finset.mem_range.mpr hj
      simp only [Finset.sum_ite_eq', ha_mem, ↓reduceIte]
    · simp only [not_lt_of_gt hja, ne_of_gt hja, ↓reduceIte, add_zero]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp only [menchoffCorr]; (split_ifs <;> try omega); all_goals ring
  change menchoffGram q j j +
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, menchoffCorr q j a b * menchoffCorr q j a b =
    4 * (2 ^ q : ℝ)
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hj_mem : j ∈ Finset.range p := Finset.mem_range.mpr hj
  simp only [Finset.sum_ite_eq', hj_mem, ↓reduceIte]
  have hcomb :
      (∑ x ∈ Finset.range p, if x < j then |menchoffGram q j x| else 0) +
          (∑ b ∈ Finset.range p, if j < b then |menchoffGram q j b| else 0) =
        ∑ b ∈ Finset.range p, if b = j then 0 else |menchoffGram q j b| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    (split_ifs <;> try omega); all_goals ring
  have hdef : menchoffDefect q j = 4 * (2 ^ q : ℝ) -
      (menchoffGram q j j + ∑ b ∈ Finset.range p, if b = j then 0 else |menchoffGram q j b|) := rfl
  linarith

private noncomputable def menchoffPsi (q j u : ℕ) : ℝ :=
  Real.sqrt ((2 ^ q : ℝ) / 2) * menchoffBaseRaw q j u

private lemma sum_menchoffPsi_mul {q i j : ℕ} (hq : 2 ≤ q)
    (hi : i < 2 ^ q) (hj : j < 2 ^ q) :
    ((2 * (2 ^ q : ℝ) ^ 2)⁻¹ *
      ∑ u ∈ Finset.range (2 * (2 ^ q) ^ 2), menchoffPsi q i u * menchoffPsi q j u) =
      if i = j then 1 else 0 := by
  have hrew : ∀ u : ℕ, menchoffPsi q i u * menchoffPsi q j u =
      ((2 ^ q : ℝ) / 2) * (menchoffBaseRaw q i u * menchoffBaseRaw q j u) := fun u ↦ by
    simp only [menchoffPsi]
    calc
      (Real.sqrt ((2 ^ q : ℝ) / 2) * menchoffBaseRaw q i u) *
          (Real.sqrt ((2 ^ q : ℝ) / 2) * menchoffBaseRaw q j u)
          = (Real.sqrt ((2 ^ q : ℝ) / 2) * Real.sqrt ((2 ^ q : ℝ) / 2)) *
              (menchoffBaseRaw q i u * menchoffBaseRaw q j u) := by ring
      _ = ((2 ^ q : ℝ) / 2) * (menchoffBaseRaw q i u * menchoffBaseRaw q j u) := by
            rw [Real.mul_self_sqrt (by positivity)]
  simp_rw [hrew, ← Finset.mul_sum]
  split_ifs with heq
  · subst heq
    rw [sum_menchoffBaseRaw_sq hq hi]
    have hp : (2 ^ q : ℝ) ≠ 0 := by positivity
    field_simp; ring
  · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · rw [sum_menchoffBaseRaw_mul_of_lt hlt hj, mul_zero, mul_zero]
    · have hcomm :
          (∑ u ∈ Finset.range (2 * (2 ^ q) ^ 2),
              menchoffBaseRaw q i u * menchoffBaseRaw q j u) =
            ∑ u ∈ Finset.range (2 * (2 ^ q) ^ 2),
              menchoffBaseRaw q j u * menchoffBaseRaw q i u := by
        simp only [mul_comm]
      rw [hcomm, sum_menchoffBaseRaw_mul_of_lt hgt hi, mul_zero, mul_zero]

private lemma sqrt_four_eq_two : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma abs_menchoffCorr_le {q j a b : ℕ} (hq : 2 ≤ q)
    (ha : a < 2 ^ q) (hb : b < 2 ^ q) (h2 : (2 : ℝ) ≤ 2 * Real.sqrt (2 ^ q : ℝ)) :
    |menchoffCorr q j a b| ≤ 2 * Real.sqrt (2 ^ q : ℝ) := by
  dsimp only [menchoffCorr]
  rcases eq_or_ne a b with hab | hab
  · simp only [hab, ↓reduceIte]
    rcases eq_or_ne j b with hjb | hjb
    · simp only [hjb, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        Real.sqrt (menchoffDefect q b) ≤ Real.sqrt (4 * (2 ^ q : ℝ)) :=
          Real.sqrt_le_sqrt menchoffDefect_le
        _ = 2 * Real.sqrt (2 ^ q : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
    · simp only [hjb, ↓reduceIte, abs_zero]; positivity
  · simp only [hab, ↓reduceIte]
    rcases lt_or_gt_of_ne hab with hab' | hab'
    · simp only [hab', ↓reduceIte]
      have hg : |menchoffGram q a b| ≤ 1 / 2 := abs_menchoffGram_le_half hq ha hb hab
      have hs1 : Real.sqrt |menchoffGram q a b| ≤ 2 :=
        (Real.sqrt_le_sqrt (by linarith)).trans sqrt_four_eq_two.le
      rcases eq_or_ne j a with hja | hja
      · simp only [hja, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hs1.trans h2
      · simp only [hja, ↓reduceIte]
        rcases eq_or_ne j b with hjb | hjb
        · simp only [hjb, ↓reduceIte, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hsign : |-(if 0 ≤ menchoffGram q a b then (1 : ℝ) else -1)| = 1 := by
            rcases le_or_gt 0 (menchoffGram q a b) with h0 | h0
            · simp only [h0, ↓reduceIte]; norm_num
            · simp only [not_le_of_gt h0, ↓reduceIte]; norm_num
          rw [hsign, one_mul]; exact hs1.trans h2
        · simp only [hjb, ↓reduceIte, abs_zero]; positivity
    · simp only [not_lt_of_gt hab', ↓reduceIte, abs_zero]; positivity

private lemma abs_menchoffBaseRaw_le {q j u : ℕ} (hq : 2 ≤ q) :
    |menchoffBaseRaw q j u| ≤ 2 * Real.sqrt (2 ^ q : ℝ) := by
  have hp4 : (4 : ℝ) ≤ (2 ^ q : ℝ) := by
    have h4 : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    exact_mod_cast h4
  have hsqrt_ge_two : (2 : ℝ) ≤ 2 * Real.sqrt (2 ^ q : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ q : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  simp only [menchoffBaseRaw]
  split_ifs with hu1 hu2
  · rw [menchoffCauchy, one_div, abs_inv]
    let m : ℕ := u / 2 ^ (q - 2)
    let z : ℤ := (j : ℤ) + (2 ^ q : ℤ) - (m : ℤ)
    have hz : (j : ℝ) + (2 ^ q : ℝ) - ((u / 2 ^ (q - 2) : ℕ) : ℝ) - 1 / 2 =
        (z : ℝ) - 1 / 2 := by
      change (j : ℝ) + (2 ^ q : ℝ) - (m : ℝ) - 1 / 2 = (z : ℝ) - 1 / 2
      dsimp only [z]; push_cast; ring
    have hhalf : (1 / 2 : ℝ) ≤
        |(j : ℝ) + (2 ^ q : ℝ) - ((u / 2 ^ (q - 2) : ℕ) : ℝ) - 1 / 2| := by
      rw [hz]
      rcases le_or_gt z 0 with hz0 | hz1
      · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
        rw [abs_of_neg (by linarith)]; linarith
      · have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (hz1 : 1 ≤ z)
        rw [abs_of_pos (by linarith)]; linarith
    exact ((inv_anti₀ (by norm_num) hhalf).trans (by norm_num)).trans hsqrt_ge_two
  · have ha : (u - (2 ^ q) ^ 2) / 2 ^ q < 2 ^ q := Nat.div_lt_of_lt_mul (by
      have hsq : (2 ^ q) * (2 ^ q) = (2 ^ q) ^ 2 := (sq _).symm; omega)
    exact abs_menchoffCorr_le hq ha (Nat.mod_lt _ (by positivity)) hsqrt_ge_two
  · rw [abs_zero]; positivity

private def menchoffShift (q s u : ℕ) : ℕ :=
  (u + (9 - s) * 2 ^ (2 * q - 2)) % (2 * (2 ^ q) ^ 2)

/-! ### 3. Menchoff 8-Octant Orthonormal Block on `unitInterval` -/

/-- Dyadic mesh level `2 * q + 9` at which all `8 * 2 ^ q` functions of `menchoffBlock q` are
dyadic step functions. -/
@[expose] def menchoffMeshLevel (q : ℕ) : ℕ := 2 * q + 9

/-- Definitional unfolding of `PaperLib.unitInterval.menchoffMeshLevel`. -/
theorem menchoffMeshLevel_def (q : ℕ) : menchoffMeshLevel q = 2 * q + 9 := rfl

/-- Simp evaluation of `PaperLib.unitInterval.menchoffMeshLevel`. -/
@[simp, grind =]
theorem menchoffMeshLevel_eq (q : ℕ) : menchoffMeshLevel q = 2 * q + 9 := rfl

/-- Uniform `ℓ²`-unit coefficient `1 / √(8 * 2 ^ q)` on `Fin (8 * 2 ^ q)`. -/
@[expose] def menchoffCoeff (q : ℕ) (_ : Fin (8 * 2 ^ q)) : ℝ :=
  1 / Real.sqrt (8 * (2 ^ q : ℝ))

/-- Definitional unfolding of `PaperLib.unitInterval.menchoffCoeff`. -/
theorem menchoffCoeff_def (q : ℕ) (j : Fin (8 * 2 ^ q)) :
    menchoffCoeff q j = 1 / Real.sqrt (8 * (2 ^ q : ℝ)) := rfl

/-- Evaluation of `PaperLib.unitInterval.menchoffCoeff`. -/
@[simp, grind =]
theorem menchoffCoeff_apply (q : ℕ) (j : Fin (8 * 2 ^ q)) :
    menchoffCoeff q j = 1 / Real.sqrt (8 * (2 ^ q : ℝ)) := rfl

/-- The coefficients `menchoffCoeff q` have unit `ℓ²` norm squared on `Fin (8 * 2 ^ q)`. -/
theorem sum_menchoffCoeff_sq (q : ℕ) :
    (∑ j : Fin (8 * 2 ^ q), (menchoffCoeff q j) ^ 2) = 1 := by
  have hpos : (0 : ℝ) < 8 * (2 ^ q : ℝ) := by positivity
  simp only [menchoffCoeff_apply, one_div, inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hpos.ne'

/-- Menchoff's finite family of `8 * 2 ^ q` dyadic step functions on `unitInterval`, built by
shifting the normalized Cauchy-step block across the eight octants of `[0, 1]` and multiplying
octant block `s` by `rademacherSign (2 * q + 1 + s)`. -/
def menchoffBlock (q : ℕ) (m : Fin (8 * 2 ^ q)) (x : unitInterval) : ℝ :=
  rademacherSign (2 * q + 1 + (m : ℕ) / 2 ^ q) x *
    menchoffPsi q ((m : ℕ) % 2 ^ q)
      (menchoffShift q ((m : ℕ) / 2 ^ q)
        (TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x))

private lemma menchoffBlock_eq (q : ℕ) (m : Fin (8 * 2 ^ q)) (x : unitInterval) :
    menchoffBlock q m x =
      rademacherSign (2 * q + 1 + (m : ℕ) / 2 ^ q) x *
        menchoffPsi q ((m : ℕ) % 2 ^ q)
          (menchoffShift q ((m : ℕ) / 2 ^ q)
            (TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x)) := rfl

/-- Every function in `menchoffBlock q` is a dyadic step function of level
`menchoffMeshLevel q = 2 * q + 9`. -/
theorem isDyadicStep_menchoffBlock (q : ℕ) (m : Fin (8 * 2 ^ q)) :
    IsDyadicStep (menchoffMeshLevel q) (menchoffBlock q m) := by
  have hm : (m : ℕ) < 8 * 2 ^ q := m.isLt
  have hs_lt : (m : ℕ) / 2 ^ q < 8 := Nat.div_lt_of_lt_mul (by linarith)
  have hlev1 : (2 * q + 1 + (m : ℕ) / 2 ^ q) + 1 ≤ menchoffMeshLevel q := by
    rw [menchoffMeshLevel_eq]; omega
  have hlev2 : 2 * q + 1 ≤ menchoffMeshLevel q := by rw [menchoffMeshLevel_eq]; omega
  exact ((isDyadicStep_rademacherSign _).mono hlev1).mul
    ((isDyadicStep_comp_cellIdx (2 * q + 1)
      (fun u ↦ menchoffPsi q ((m : ℕ) % 2 ^ q) (menchoffShift q ((m : ℕ) / 2 ^ q) u))).mono hlev2)

/-- Every function in `menchoffBlock q` factors explicitly through
`TauCeti.unitInterval.cellIdx (2 ^ menchoffMeshLevel q)`. -/
theorem menchoffBlock_eq_comp_cellIdx (q : ℕ) (m : Fin (8 * 2 ^ q)) :
    ∃ g : ℕ → ℝ, ∀ x : unitInterval,
      menchoffBlock q m x = g (TauCeti.unitInterval.cellIdx (2 ^ menchoffMeshLevel q) x) :=
  isDyadicStep_menchoffBlock q m

/-- Every function in `menchoffBlock q` is measurable on `unitInterval`. -/
@[fun_prop]
theorem measurable_menchoffBlock (q : ℕ) (m : Fin (8 * 2 ^ q)) :
    Measurable (menchoffBlock q m) :=
  (isDyadicStep_menchoffBlock q m).measurable

/-- Every function in `menchoffBlock q` is Bochner integrable on `unitInterval`. -/
theorem integrable_menchoffBlock (q : ℕ) (m : Fin (8 * 2 ^ q)) :
    Integrable (menchoffBlock q m) :=
  (isDyadicStep_menchoffBlock q m).integrable

/-- For `q ≥ 2`, every function in `menchoffBlock q` is bounded in absolute value by
`2 * 2 ^ q` at every point of `unitInterval`. -/
theorem abs_menchoffBlock_le {q : ℕ} (hq : 2 ≤ q) (m : Fin (8 * 2 ^ q)) (x : unitInterval) :
    |menchoffBlock q m x| ≤ 2 * (2 ^ q : ℝ) := by
  rw [menchoffBlock_eq, abs_mul, abs_rademacherSign, one_mul, menchoffPsi, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hraw : |menchoffBaseRaw q ((m : ℕ) % 2 ^ q)
      (menchoffShift q ((m : ℕ) / 2 ^ q) (TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x))| ≤
      2 * Real.sqrt (2 ^ q : ℝ) := abs_menchoffBaseRaw_le hq
  have hsqrt_le : Real.sqrt ((2 ^ q : ℝ) / 2) ≤ Real.sqrt (2 ^ q : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (2 ^ q : ℝ) by positivity])
  calc
    Real.sqrt ((2 ^ q : ℝ) / 2) * |menchoffBaseRaw q ((m : ℕ) % 2 ^ q) _|
        ≤ Real.sqrt (2 ^ q : ℝ) * (2 * Real.sqrt (2 ^ q : ℝ)) := by gcongr
    _ = 2 * (Real.sqrt (2 ^ q : ℝ) * Real.sqrt (2 ^ q : ℝ)) := by ring
    _ = 2 * (2 ^ q : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]

private lemma two_mul_sq_pow_eq {q : ℕ} : 2 * (2 ^ q) ^ 2 = 2 ^ (2 * q + 1) := by
  calc
    2 * (2 ^ q) ^ 2 = 2 ^ 1 * 2 ^ (2 * q) := by rw [pow_one, ← pow_mul]; ring_nf
    _ = 2 ^ (2 * q + 1) := by rw [← pow_add]; congr 1; omega

/-- Exact `L²(unitInterval)` orthonormality of `menchoffBlock q` for `q ≥ 2`. -/
theorem integral_menchoffBlock_mul {q : ℕ} (hq : 2 ≤ q) (m₁ m₂ : Fin (8 * 2 ^ q)) :
    (∫ x : unitInterval, menchoffBlock q m₁ x * menchoffBlock q m₂ x) =
      if m₁ = m₂ then 1 else 0 := by
  let p : ℕ := 2 ^ q
  let s₁ : ℕ := (m₁ : ℕ) / p
  let j₁ : ℕ := (m₁ : ℕ) % p
  let s₂ : ℕ := (m₂ : ℕ) / p
  let j₂ : ℕ := (m₂ : ℕ) % p
  have hp : 0 < p := by positivity
  have hj₁ : j₁ < 2 ^ q := Nat.mod_lt _ hp
  have hj₂ : j₂ < 2 ^ q := Nat.mod_lt _ hp
  rcases lt_trichotomy s₁ s₂ with hlt | hs_eq | hgt
  · have hm_ne : m₁ ≠ m₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
    simp only [hm_ne, ↓reduceIte]
    let L : ℕ := 2 * q + 1 + s₂
    have hL₁ : (2 * q + 1 + s₁) + 1 ≤ L := by
      dsimp only [L]; have := Nat.zero_le s₁; omega
    have hL₀ : 2 * q + 1 ≤ L := Nat.le_add_right (2 * q + 1) s₂
    have hh : IsDyadicStep L (menchoffBlock q m₁) :=
      ((isDyadicStep_rademacherSign (2 * q + 1 + s₁)).mono hL₁).mul
        ((isDyadicStep_comp_cellIdx (2 * q + 1)
          (fun u ↦ menchoffPsi q j₁ (menchoffShift q s₁ u))).mono hL₀)
    have hf : IsDyadicStep (2 * q + 1)
        (fun x : unitInterval ↦ menchoffPsi q j₂ (menchoffShift q s₂
          (TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x))) :=
      isDyadicStep_comp_cellIdx (2 * q + 1) (fun u ↦ menchoffPsi q j₂ (menchoffShift q s₂ u))
    exact integral_mul_rademacherSign_mul_eq_zero le_rfl hL₀ hh hf
  · have heq : ∀ x : unitInterval,
        menchoffBlock q m₁ x * menchoffBlock q m₂ x =
          (rademacherSign (2 * q + 1 + s₁) x *
              menchoffPsi q j₁
                (menchoffShift q s₁ (TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x))) *
            (rademacherSign (2 * q + 1 + s₁) x *
              menchoffPsi q j₂
                (menchoffShift q s₁ (TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x))) := by
      intro x
      change (rademacherSign (2 * q + 1 + s₁) x * menchoffPsi q j₁ (menchoffShift q s₁ _)) *
          (rademacherSign (2 * q + 1 + s₂) x * menchoffPsi q j₂ (menchoffShift q s₂ _)) = _
      rw [hs_eq]
    rw [integral_congr_ae (Eventually.of_forall heq),
      integral_rademacherSign_mul_mul_rademacherSign_mul]
    have hInt := integral_comp_cellIdx_eq_inv_mul_sum_range (m := 2 ^ (2 * q + 1)) (by positivity)
      (fun u ↦ menchoffPsi q j₁ (menchoffShift q s₁ u) * menchoffPsi q j₂ (menchoffShift q s₁ u))
    rw [hInt, ← two_mul_sq_pow_eq]
    push_cast
    dsimp only [menchoffShift]
    rw [sum_range_add_mod (by positivity) ((9 - s₁) * 2 ^ (2 * q - 2))
      (fun v ↦ menchoffPsi q j₁ v * menchoffPsi q j₂ v),
      sum_menchoffPsi_mul hq hj₁ hj₂]
    have hm_iff : m₁ = m₂ ↔ j₁ = j₂ := by
      refine ⟨fun hm ↦ by subst hm; rfl, fun hj_eq ↦ ?_⟩
      ext
      have hd1 := Nat.div_add_mod (m₁ : ℕ) p
      have hd2 := Nat.div_add_mod (m₂ : ℕ) p
      change p * s₁ + j₁ = m₁ at hd1
      change p * s₂ + j₂ = m₂ at hd2
      rw [hs_eq, hj_eq] at hd1
      exact hd1.symm.trans hd2
    simp only [hm_iff]
  · have hm_ne : m₁ ≠ m₂ := fun h ↦ by subst h; exact lt_irrefl _ hgt
    simp only [hm_ne, ↓reduceIte]
    let L : ℕ := 2 * q + 1 + s₁
    have hL₂ : (2 * q + 1 + s₂) + 1 ≤ L := by
      dsimp only [L]; have := Nat.zero_le s₂; omega
    have hL₀ : 2 * q + 1 ≤ L := Nat.le_add_right (2 * q + 1) s₁
    have hh : IsDyadicStep L (menchoffBlock q m₂) :=
      ((isDyadicStep_rademacherSign (2 * q + 1 + s₂)).mono hL₂).mul
        ((isDyadicStep_comp_cellIdx (2 * q + 1)
          (fun u ↦ menchoffPsi q j₂ (menchoffShift q s₂ u))).mono hL₀)
    have hf : IsDyadicStep (2 * q + 1)
        (fun x : unitInterval ↦ menchoffPsi q j₁ (menchoffShift q s₁
          (TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x))) :=
      isDyadicStep_comp_cellIdx (2 * q + 1) (fun u ↦ menchoffPsi q j₁ (menchoffShift q s₁ u))
    exact integral_rademacherSign_mul_mul_eq_zero le_rfl hL₀ hh hf

private lemma exists_intraBlock_oscillation {q v : ℕ} (hq : 2 ≤ q)
    (hv_lo : 2 ^ (2 * q - 2) ≤ v) (hv_hi : v < 2 * 2 ^ (2 * q - 2)) :
    ∃ k₀ < 2 ^ q,
      (q : ℝ) / 4 ≤ |∑ j ∈ Finset.range (k₀ + 1), menchoffBaseRaw q j v| := by
  let p : ℕ := 2 ^ q
  let d : ℕ := 2 ^ (q - 2)
  let Q : ℕ := 2 ^ (2 * q - 2)
  change Q ≤ v at hv_lo
  change v < 2 * Q at hv_hi
  have h4d : 4 * d = p := four_mul_sub_two_pow hq
  have hpQ : p * d = Q := by dsimp only [p, d, Q]; rw [← pow_add]; congr 1; omega
  have hv_p2 : v < (2 ^ q) ^ 2 := by change v < p ^ 2; nlinarith [h4d, hpQ, hv_hi]
  have hd_pos : 0 < d := by positivity
  let r : ℕ := v / d
  have hr_lo : p ≤ r := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [hpQ, hv_lo])
  have hr_hi : r < 2 * p := Nat.div_lt_of_lt_mul (by nlinarith [hpQ, hv_hi])
  let r₀ : ℕ := r - p
  have hr₀_lt : r₀ < 2 ^ q := by change r₀ < p; omega
  have hraw : ∀ j : ℕ, menchoffBaseRaw q j v = 1 / ((j : ℝ) - (r₀ : ℝ) - 1 / 2) := by
    intro j
    simp only [menchoffBaseRaw, hv_p2, ↓reduceIte, menchoffCauchy]
    have hr_eq : (v / 2 ^ (q - 2) : ℕ) = p + r₀ := by change r = p + r₀; omega
    rw [hr_eq]; dsimp only [p]; push_cast; congr 1; ring
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, menchoffBaseRaw q j v
  have hSr₀ : S (r₀ + 1) = -∑ m ∈ Finset.range (r₀ + 1), 1 / ((m : ℝ) + 1 / 2) := by
    dsimp only [S]; simp_rw [hraw]
    rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ r₀ := by have := Finset.mem_range.mp hm; omega
    rw [show r₀ + 1 - 1 - m = r₀ - m by omega, Nat.cast_sub hm_le]
    rw [show (r₀ : ℝ) - (m : ℝ) - (r₀ : ℝ) - 1 / 2 = -((m : ℝ) + 1 / 2) by ring, div_neg, one_div]
  have hSdiff : S p - S (r₀ + 1) =
      ∑ m ∈ Finset.range (p - 1 - r₀), 1 / ((m : ℝ) + 1 / 2) := by
    dsimp only [S]
    conv_lhs => rw [show p = (r₀ + 1) + (p - 1 - r₀) by omega, Finset.sum_range_add]
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hraw]; push_cast; congr 1; ring
  have hhalf_pow : 2 * 2 ^ (q - 1) = p := by
    dsimp only [p]
    have h1 : 2 ^ 1 * 2 ^ (q - 1) = 2 ^ q := by rw [← pow_add]; congr 1; omega
    simpa only [pow_one] using h1
  have hH : (q : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ (q - 1)), 1 / ((m : ℝ) + 1 / 2) := by
    have hbase := le_sum_inv_add_half_pow (q - 1)
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    linarith
  rcases le_or_gt (2 ^ (q - 1)) (r₀ + 1) with hcase1 | hcase2
  · refine ⟨r₀, hr₀_lt, ?_⟩
    have hmono : (∑ m ∈ Finset.range (2 ^ (q - 1)), 1 / ((m : ℝ) + 1 / 2)) ≤
        ∑ m ∈ Finset.range (r₀ + 1), 1 / ((m : ℝ) + 1 / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcase1) fun _ _ _ ↦ by positivity
    have hpos : 0 ≤ ∑ m ∈ Finset.range (r₀ + 1), 1 / ((m : ℝ) + 1 / 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have habs : |S (r₀ + 1)| = ∑ m ∈ Finset.range (r₀ + 1), 1 / ((m : ℝ) + 1 / 2) := by
      rw [hSr₀, abs_neg, abs_of_nonneg hpos]
    change (q : ℝ) / 4 ≤ |S (r₀ + 1)|
    linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
  · have hcase2' : 2 ^ (q - 1) ≤ p - 1 - r₀ := by omega
    have hmono : (∑ m ∈ Finset.range (2 ^ (q - 1)), 1 / ((m : ℝ) + 1 / 2)) ≤
        S p - S (r₀ + 1) := by
      rw [hSdiff]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcase2')
        fun _ _ _ ↦ by positivity
    have htri : S p - S (r₀ + 1) ≤ |S p| + |S (r₀ + 1)| :=
      (le_abs_self _).trans (abs_sub _ _)
    rcases le_or_gt ((q : ℝ) / 4) |S (r₀ + 1)| with hA | hB
    · exact ⟨r₀, hr₀_lt, hA⟩
    · refine ⟨p - 1, by change p - 1 < p; omega, ?_⟩
      change (q : ℝ) / 4 ≤ |S (p - 1 + 1)|
      rw [show p - 1 + 1 = p by omega]
      linarith

private lemma fin_prefix_sum_eq_sum_range {N : ℕ} (k : Fin N) (F : ℕ → ℝ) :
    (∑ j : Fin N, if j ≤ k then F (j : ℕ) else 0) =
      ∑ j ∈ Finset.range ((k : ℕ) + 1), F j := by
  let K : ℕ := (k : ℕ) + 1
  have hK : K ≤ N := k.isLt
  have hle : ∀ j : Fin N, (j ≤ k) ↔ (j : ℕ) < K := fun j ↦ by
    rw [Fin.le_iff_val_le_val]; dsimp only [K]; omega
  simp_rw [hle]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < K then F j else 0) N]
  conv_lhs => rw [show N = K + (N - K) by omega, Finset.sum_range_add]
  have hhead : (∑ x ∈ Finset.range K, if x < K then F x else 0) = ∑ j ∈ Finset.range K, F j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range.mp hj, ↓reduceIte]
  have htail : (∑ x ∈ Finset.range (N - K), if K + x < K then F (K + x) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : ¬ K + x < K := by omega
    simp only [hnot, ↓reduceIte]
  rw [hhead, htail, add_zero]

/-- At every point `x : unitInterval` and for every `q ≥ 2`, some partial sum of the normalized
Menchoff block `∑_{j ≤ k} menchoffCoeff q j * menchoffBlock q j x` has magnitude at least
`(q : ℝ) / 32`. -/
theorem exists_le_abs_partialSum_menchoffBlock {q : ℕ} (hq : 2 ≤ q) (x : unitInterval) :
    ∃ k : Fin (8 * 2 ^ q),
      (q : ℝ) / 32 ≤
        |∑ j : Fin (8 * 2 ^ q), if j ≤ k then menchoffCoeff q j * menchoffBlock q j x else 0| := by
  let p : ℕ := 2 ^ q
  let d : ℕ := 2 ^ (q - 2)
  let Q : ℕ := 2 ^ (2 * q - 2)
  have hp_pos : 0 < p := by positivity
  have hQ_pos : 0 < Q := by positivity
  have h4d : 4 * d = p := four_mul_sub_two_pow hq
  have hpQ : p * d = Q := by dsimp only [p, d, Q]; rw [← pow_add]; congr 1; omega
  have h8Q : 8 * Q = 2 * (2 ^ q) ^ 2 := by change 8 * Q = 2 * p ^ 2; nlinarith [h4d, hpQ]
  have hpow2q1 : 2 ^ (2 * q + 1) = 8 * Q := by rw [← two_mul_sq_pow_eq]; exact h8Q.symm
  let u : ℕ := TauCeti.unitInterval.cellIdx (2 ^ (2 * q + 1)) x
  have hu_lt : u < 8 * Q := by
    rw [← hpow2q1]; exact TauCeti.unitInterval.cellIdx_lt (by positivity) x
  let s : ℕ := u / Q
  have hs_lt : s < 8 := Nat.div_lt_of_lt_mul (by linarith)
  let v : ℕ := menchoffShift q s u
  have hv_eq : v = Q + u % Q := by
    dsimp only [v, menchoffShift]
    have hu_decomp : Q * s + u % Q = u := Nat.div_add_mod u Q
    have hrem_lt : u % Q < Q := Nat.mod_lt u hQ_pos
    have h9Q : (9 - s) * Q + Q * s = 9 * Q := by
      calc (9 - s) * Q + Q * s = ((9 - s) + s) * Q := by ring
        _ = 9 * Q := by rw [show (9 - s) + s = 9 by omega]
    have hsum : u + (9 - s) * Q = (Q + u % Q) + 8 * Q := by linarith [hu_decomp, h9Q]
    change (u + (9 - s) * Q) % (2 * (2 ^ q) ^ 2) = Q + u % Q
    rw [← h8Q, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hv_lo : Q ≤ v := by rw [hv_eq]; omega
  have hv_hi : v < 2 * Q := by have hrem_lt : u % Q < Q := Nat.mod_lt u hQ_pos; rw [hv_eq]; omega
  obtain ⟨k₀, hk₀_lt, hk₀_osc⟩ := exists_intraBlock_oscillation hq hv_lo hv_hi
  let F : ℕ → ℝ := fun m ↦
    (1 / Real.sqrt (8 * (2 ^ q : ℝ))) *
      (rademacherSign (2 * q + 1 + m / p) x *
        menchoffPsi q (m % p) (menchoffShift q (m / p) u))
  have hF_fin : ∀ m : Fin (8 * 2 ^ q), menchoffCoeff q m * menchoffBlock q m x = F (m : ℕ) :=
    fun _ ↦ rfl
  have hblock_sum : (q : ℝ) / 16 ≤ |∑ j ∈ Finset.range (k₀ + 1), F (s * p + j)| := by
    have hterm : ∀ j ∈ Finset.range (k₀ + 1),
        F (s * p + j) =
          ((1 / Real.sqrt (8 * (2 ^ q : ℝ))) * Real.sqrt ((2 ^ q : ℝ) / 2) *
            rademacherSign (2 * q + 1 + s) x) * menchoffBaseRaw q j v := by
      intro j hj
      have hj_lt : j < p := lt_of_lt_of_le (Finset.mem_range.mp hj) hk₀_lt
      have hdiv : (s * p + j) / p = s := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hj_lt, add_zero]
      have hmod : (s * p + j) % p = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
      dsimp only [F, menchoffPsi, v]; rw [hdiv, hmod]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, abs_mul, abs_mul,
      abs_rademacherSign, mul_one]
    have hcoeff : |(1 / Real.sqrt (8 * (2 ^ q : ℝ))) * Real.sqrt ((2 ^ q : ℝ) / 2)| = 1 / 4 := by
      have hp2_pos : (0 : ℝ) < (2 ^ q : ℝ) / 2 := by positivity
      have hsqrt16 : Real.sqrt (8 * (2 ^ q : ℝ)) = 4 * Real.sqrt ((2 ^ q : ℝ) / 2) := by
        rw [show 8 * (2 ^ q : ℝ) = ((4 : ℝ) ^ 2) * ((2 ^ q : ℝ) / 2) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hne : Real.sqrt ((2 ^ q : ℝ) / 2) ≠ 0 := (Real.sqrt_pos.mpr hp2_pos).ne'
      rw [hsqrt16, show (1 / (4 * Real.sqrt ((2 ^ q : ℝ) / 2))) *
        Real.sqrt ((2 ^ q : ℝ) / 2) = 1 / 4 by field_simp]
      norm_num
    rw [hcoeff]; linarith [hk₀_osc]
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · let k : Fin (8 * 2 ^ q) := ⟨k₀, by omega⟩
    refine ⟨k, ?_⟩
    simp_rw [hF_fin]; rw [fin_prefix_sum_eq_sum_range k F]
    change (q : ℝ) / 32 ≤ |∑ j ∈ Finset.range (k₀ + 1), F j|
    rw [hs0] at hblock_sum
    have h0 : (∑ j ∈ Finset.range (k₀ + 1), F (0 * p + j)) =
        ∑ j ∈ Finset.range (k₀ + 1), F j := by simp only [Nat.zero_mul, Nat.zero_add]
    rw [h0] at hblock_sum
    linarith [hblock_sum, show (0 : ℝ) ≤ (q : ℝ) by positivity]
  · have hsp_pos : 0 < s * p := Nat.mul_pos hs_pos hp_pos
    have hsp_le : s * p ≤ 8 * p := Nat.mul_le_mul_right p hs_lt.le
    have hs1_le : (s + 1) * p ≤ 8 * p := Nat.mul_le_mul_right p hs_lt
    let k₁ : Fin (8 * 2 ^ q) := ⟨s * p - 1, by change s * p - 1 < 8 * p; omega⟩
    let k₂ : Fin (8 * 2 ^ q) := ⟨s * p + k₀, by
      change s * p + k₀ < 8 * p
      have h1 : s * p + k₀ < (s + 1) * p := by rw [Nat.succ_mul]; omega
      omega⟩
    have hk₁_succ : (k₁ : ℕ) + 1 = s * p := by change s * p - 1 + 1 = s * p; omega
    have hk₂_succ : (k₂ : ℕ) + 1 = s * p + (k₀ + 1) := by
      change s * p + k₀ + 1 = s * p + (k₀ + 1); omega
    have hdiff :
        (∑ m ∈ Finset.range ((k₂ : ℕ) + 1), F m) -
          (∑ m ∈ Finset.range ((k₁ : ℕ) + 1), F m) =
          ∑ j ∈ Finset.range (k₀ + 1), F (s * p + j) := by
      rw [hk₁_succ, hk₂_succ, Finset.sum_range_add, add_sub_cancel_left]
    have htri :
        |∑ j ∈ Finset.range (k₀ + 1), F (s * p + j)| ≤
          |∑ m ∈ Finset.range ((k₂ : ℕ) + 1), F m| +
            |∑ m ∈ Finset.range ((k₁ : ℕ) + 1), F m| := by
      rw [← hdiff]; exact abs_sub _ _
    rcases le_or_gt ((q : ℝ) / 32) |∑ m ∈ Finset.range ((k₁ : ℕ) + 1), F m| with h1 | h2
    · refine ⟨k₁, ?_⟩
      simp_rw [hF_fin]; rw [fin_prefix_sum_eq_sum_range k₁ F]; exact h1
    · refine ⟨k₂, ?_⟩
      simp_rw [hF_fin]; rw [fin_prefix_sum_eq_sum_range k₂ F]; linarith [hblock_sum, htri]

/-- Almost-everywhere partial-sum oscillation bound for `menchoffBlock q` (`q ≥ 2`). -/
theorem ae_exists_le_abs_partialSum_menchoffBlock {q : ℕ} (hq : 2 ≤ q) :
    ∀ᵐ x : unitInterval, ∃ k : Fin (8 * 2 ^ q),
      (q : ℝ) / 32 ≤
        |∑ j : Fin (8 * 2 ^ q),
          if j ≤ k then menchoffCoeff q j * menchoffBlock q j x else 0| :=
  Eventually.of_forall (exists_le_abs_partialSum_menchoffBlock hq)

/-- **Menchoff's finite orthogonal Cauchy-step block theorem.** For every `q ≥ 2`, there exist an
orthonormal family `ϕ : Fin (8 * 2 ^ q) → unitInterval → ℝ` of dyadic step functions of common mesh
level `M`, a uniform pointwise bound `B`, and `ℓ²`-unit coefficients
`c : Fin (8 * 2 ^ q) → ℝ` whose partial sums reach magnitude at least `(q : ℝ) / 32` at every
`x : unitInterval`. -/
theorem exists_menchoffBlock {q : ℕ} (hq : 2 ≤ q) :
    ∃ (ϕ : Fin (8 * 2 ^ q) → unitInterval → ℝ) (c : Fin (8 * 2 ^ q) → ℝ)
      (M : ℕ) (B : ℝ),
      (∀ j, IsDyadicStep M (ϕ j)) ∧
      (∀ j x, |ϕ j x| ≤ B) ∧
      (∀ i j, (∫ x : unitInterval, ϕ i x * ϕ j x) = if i = j then 1 else 0) ∧
      (∑ j, (c j) ^ 2 = 1) ∧
      (∀ x : unitInterval, ∃ k : Fin (8 * 2 ^ q),
        (q : ℝ) / 32 ≤
          |∑ j : Fin (8 * 2 ^ q), if j ≤ k then c j * ϕ j x else 0|) :=
  ⟨menchoffBlock q, menchoffCoeff q, menchoffMeshLevel q, 2 * (2 ^ q : ℝ),
    isDyadicStep_menchoffBlock q, abs_menchoffBlock_le hq,
    integral_menchoffBlock_mul hq, sum_menchoffCoeff_sq q,
    exists_le_abs_partialSum_menchoffBlock hq⟩

end PaperLib.unitInterval
