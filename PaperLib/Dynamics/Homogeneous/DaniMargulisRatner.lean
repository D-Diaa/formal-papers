module

public import PaperLib.Dynamics.Homogeneous.HorocycleEntropy
public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelHarishChandra
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ExteriorSubmodularity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RatnerApplications
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RatnerCompanionPillars
public import PaperLib.Dynamics.Homogeneous.RatnerRigidity
public import PaperLib.Meta.Megatheorem

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Algebra.Lie.GeneralLinear.Radical

/-!
# Dani–Margulis Non-Divergence, Mautner–Moore Ergodicity, and Ratner Unipotent Synthesis

Provides a unified synthesis of homogeneous dynamics on $\mathrm{SL}(n, \mathbb{R}) / \Gamma$
combining results proved purely under standard Lean axioms with `@[megatheorem_corollary]`
specializations of Ratner's measure, orbit-closure, and unipotent equidistribution theorems:

1. **One-parameter subgroups, nilpotent unipotence, and Dani–Margulis non-escape** (standard Lean
   axioms): `slOneParamHom`, `isAdUnipotent_slExp_of_pow_eq_zero`,
   `isAdUnipotentOneParamGenerated_range_slOneParamHom`,
   `daniMargulis_nonDivergence_slExp`, `daniMargulis_nonEscape_slExp_pos_fraction`, and
   `exists_compact_accumulation_of_unipotent_nonSingular` (extracting a convergent subsequence in
   the compact Mahler thick part of $\mathrm{SL}(n, \mathbb{R}) / \mathrm{SL}(n, \mathbb{Z})$).
2. **Mautner–Moore ergodicity and $\mathrm{SL}(2, \mathbb{R})$ non-divergence** (standard Lean
   axioms): `ergodic_sl2Geodesic_quotientProbMeasure`,
   `ergodicSMul_sl2GeodesicSubgroup_quotientProbMeasure`,
   `sl2_geodesic_and_horocycle_ergodic_zero_entropy`,
   `sl2UpperHorocycle_trajectory_nonDivergence_or_cusp`, and `borel_zariskiDensity_slComplex`.
3. **Base cases and sharpness counterexamples** (standard Lean axioms):
   `daniMargulis_ratner_base_and_sharpness`.
4. **Ratner unipotent equidistribution and rigidity synthesis** (`@[megatheorem_corollary]`):
   `slOneParamHom_equidistribution_specialLinearInt` and `ratner_unipotent_synthesis`.

## Main declarations

- `Dynamics.slOneParamHom`, `Dynamics.isAdUnipotent_slExp_of_pow_eq_zero`,
  `Dynamics.isAdUnipotentOneParamGenerated_range_slOneParamHom`: one-parameter subgroups of
  `SL(n, ℝ)` and `Ad`-unipotence for nilpotent generators.
- `Dynamics.daniMargulis_nonDivergence_slExp`, `Dynamics.daniMargulis_nonEscape_slExp_pos_fraction`,
  `Dynamics.exists_compact_accumulation_of_unipotent_nonSingular`: quantitative Dani–Margulis
  non-divergence, positive-fraction non-escape, and Mahler compact accumulation.
- `Dynamics.ergodic_sl2Geodesic_quotientProbMeasure`,
  `Dynamics.ergodicSMul_sl2GeodesicSubgroup_quotientProbMeasure`,
  `Dynamics.sl2_geodesic_and_horocycle_ergodic_zero_entropy`: Mautner–Moore ergodicity and zero
  horocycle entropy on finite-volume quotients of `SL(2, ℝ)`.
- `Dynamics.sl2UpperHorocycle_trajectory_nonDivergence_or_cusp`,
  `Dynamics.borel_zariskiDensity_slComplex`: explicit horocycle cusp vs. non-divergence dichotomy
  and Borel Zariski density in `SL(N, ℂ)`.
- `Dynamics.daniMargulis_ratner_base_and_sharpness`: base cases and sharpness witnesses under
  standard Lean axioms.
- `Dynamics.slOneParamHom_equidistribution_specialLinearInt`,
  `Dynamics.ratner_unipotent_synthesis`: `@[megatheorem_corollary]` Ratner equidistribution and
  rigidity synthesis.
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Manifold Matrix MatrixGroups Matrix.Norms.Operator NNReal Pointwise

namespace Dynamics

/-! ### 1. Nilpotent `SL(n, ℝ)` one-parameter subgroups and Dani–Margulis non-escape -/
section NilpotentOneParamAndNonEscape

private lemma secondCountable_sl_dmr (n : ℕ) : SecondCountableTopology SL(n, ℝ) :=
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  (⟨rfl⟩ : Topology.IsInducing (fun g : SL(n, ℝ) ↦ g.1)).secondCountableTopology

private lemma locallyCompact_sl_dmr (n : ℕ) : LocallyCompactSpace SL(n, ℝ) :=
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := Pi.locallyCompactSpace_of_finite
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private lemma polishSpace_sl_dmr (n : ℕ) : PolishSpace SL(n, ℝ) :=
  have _ : PolishSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (PolishSpace (Fin n → Fin n → ℝ))
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.polishSpace

private lemma exp_smul_eq_sum_of_pow_eq_zero {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hpow : X ^ n = 0) (t : ℝ) :
    NormedSpace.exp (t • X) =
      ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • (t • X) ^ k := by
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  exact tsum_eq_sum fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
    rw [smul_pow, pow_add X, hpow, zero_mul, smul_zero, smul_zero]

/-- One-parameter subgroup `t ↦ slExp (t • X)` in `SL(n, ℝ)` associated to `X ∈ sl(n, ℝ)`. -/
noncomputable def slOneParamHom {n : ℕ}
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    Multiplicative ℝ →* SL(n, ℝ) where
  toFun t := slExp (Multiplicative.toAdd t • X)
  map_one' := by simp [slExp_zero]
  map_mul' s t := by
    change slExp ((Multiplicative.toAdd s + Multiplicative.toAdd t) • X) = _
    exact slExp_add_smul X (Multiplicative.toAdd s) (Multiplicative.toAdd t)

/-- Definitional unfolding of `Dynamics.slOneParamHom`. -/
theorem slOneParamHom_def {n : ℕ}
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    (slOneParamHom X : Multiplicative ℝ → SL(n, ℝ)) =
      fun t ↦ slExp (Multiplicative.toAdd t • X) := by
  rfl

/-- Evaluation formula for `Dynamics.slOneParamHom`. -/
@[simp, grind =] theorem slOneParamHom_apply {n : ℕ}
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) (t : Multiplicative ℝ) :
    slOneParamHom X t = slExp (Multiplicative.toAdd t • X) := by
  rfl

/-- The one-parameter homomorphism `Dynamics.slOneParamHom` is continuous. -/
theorem continuous_slOneParamHom {n : ℕ}
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    Continuous (slOneParamHom X) :=
  (continuous_slExp_smul X).comp continuous_toAdd

/-- For every nilpotent `X ∈ sl(n, ℝ)` (`X ^ n = 0`) and `t : ℝ`, `slExp (t • X)` is
`Ad`-unipotent in `SL(n, ℝ)`. -/
theorem isAdUnipotent_slExp_of_pow_eq_zero {n : ℕ}
    {X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ}
    (hpow : (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0) (t : ℝ) :
    IsAdUnipotent 𝓘(ℝ, slLieModel n) (slExp (t • X)) := by
  refine isAdUnipotent_sl_of_isNilpotent_sub_one ?_
  rw [slExp_def, show ((t • X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = t • (X : Matrix (Fin n) (Fin n) ℝ) from rfl,
    exp_smul_eq_sum_of_pow_eq_zero hpow t]
  rcases n with _ | m
  · exact ⟨1, Subsingleton.elim _ _⟩
  · let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      ∑ k ∈ Finset.range m, (((k + 1).factorial : ℝ)⁻¹ * t ^ (k + 1)) •
        (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ^ k
    have hsub : (∑ k ∈ Finset.range (m + 1),
        (k.factorial : ℝ)⁻¹ • (t • (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) ^ k) - 1 =
        (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * A := by
      rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_pow, smul_smul, Matrix.mul_smul,
        pow_succ' (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)]
    have hcomm : Commute (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) A := by
      refine Commute.sum_right _ _ _ fun k _ ↦ ?_
      exact ((Commute.refl _).pow_right k).smul_right _
    rw [hsub]
    exact hcomm.isNilpotent_mul_right ⟨m + 1, hpow⟩

/-- For nilpotent `X ∈ sl(n, ℝ)` (`X ^ n = 0`), the image of `Dynamics.slOneParamHom X` is
generated by `Ad`-unipotent one-parameter subgroups of `SL(n, ℝ)`. -/
theorem isAdUnipotentOneParamGenerated_range_slOneParamHom {n : ℕ}
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ)
    (hpow : (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0) :
    IsAdUnipotentOneParamGenerated 𝓘(ℝ, slLieModel n) (slOneParamHom X).range :=
  isAdUnipotentOneParamGenerated_range (I := 𝓘(ℝ, slLieModel n))
    (slOneParamHom X) (continuous_slOneParamHom X)
    fun t ↦ isAdUnipotent_slExp_of_pow_eq_zero hpow (Multiplicative.toAdd t)

/-- **Dani–Margulis quantitative non-divergence for nilpotent one-parameter flows**
`t ↦ slExp (t • X) * g` in `SL(n, ℝ)` (`2 ≤ n`). -/
theorem daniMargulis_nonDivergence_slExp {n : ℕ} (hn : 2 ≤ n) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ),
        (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0 →
        ∀ (g : SL(n, ℝ)) (a b : ℝ), a < b → ∀ ρ ∈ Ioc (0 : ℝ) 1,
          (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n - 1 →
            ∀ v : Fin ℓ → (Fin n → ℤ), IsPrimitiveIntFrame v →
              ρ ≤ sSup ((fun t : ℝ ↦
                ‖slExteriorAction ℓ (slExp (t • X) * g) (intFrameWedge v)‖) '' Icc a b)) →
          ∀ ε ∈ Ioc (0 : ℝ) ρ,
            volume.real {t : ℝ | t ∈ Icc a b ∧
              cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) < ε} ≤
              C * (ε / ρ) ^ α * (b - a) := by
  obtain ⟨C, α, hC, hα, hdm⟩ := daniMargulis_nonDivergence hn (d := n - 1) (by omega)
  exact ⟨C, α, hC, hα, fun X hpow g a b hab ρ hρ hsup ε hε ↦
    hdm a b hab ρ hρ (fun t ↦ slExp (t • X) * g)
      (isPolynomialSLMap_slExp_mul_of_pow_eq_zero hpow g) hsup ε hε⟩

private lemma volume_real_thick_of_cusp_bound {n : ℕ}
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) (g : SL(n, ℝ))
    {a b ε : ℝ} (hab : a ≤ b)
    (hcusp : volume.real {t : ℝ | t ∈ Icc a b ∧
      cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) < ε} ≤ (b - a) / 2) :
    (b - a) / 2 ≤ volume.real {t : ℝ | t ∈ Icc a b ∧
      ε ≤ cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g))} := by
  let f : ℝ → ℝ := fun t ↦ cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g))
  have hf_cont : Continuous f := (continuous_cosetMinkowskiSystole n).comp <|
    (QuotientGroup.continuous_mk).comp ((continuous_slExp_smul X).mul continuous_const)
  let Sbad : Set ℝ := {t : ℝ | t ∈ Icc a b ∧ f t < ε}
  let Sgood : Set ℝ := {t : ℝ | t ∈ Icc a b ∧ ε ≤ f t}
  have hSbad_m : MeasurableSet Sbad :=
    measurableSet_Icc.inter (isOpen_lt hf_cont continuous_const).measurableSet
  have hSgood_m : MeasurableSet Sgood :=
    measurableSet_Icc.inter (isClosed_le continuous_const hf_cont).measurableSet
  have hdisj : Disjoint Sbad Sgood := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1.2
  have hunion : Sbad ∪ Sgood = Icc a b := ext fun t ↦ by
    simp only [mem_union, mem_ofPred_eq, Sbad, Sgood]
    exact ⟨fun h ↦ h.elim And.left And.left, fun ht ↦ (lt_or_ge (f t) ε).imp (⟨ht, ·⟩) (⟨ht, ·⟩)⟩
  have hfin_Icc : volume (Icc a b) ≠ ⊤ := measure_Icc_lt_top.ne
  have hfin_bad : volume Sbad ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_Icc (measure_mono fun _ h ↦ h.1)
  have hfin_good : volume Sgood ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_Icc (measure_mono fun _ h ↦ h.1)
  have hadd : volume.real (Icc a b) = volume.real Sbad + volume.real Sgood := by
    rw [← hunion, measureReal_union hdisj hSgood_m hfin_bad hfin_good]
  rw [Real.volume_real_Icc_of_le hab] at hadd
  linarith

private lemma exists_eps_half_bound {C α ρ : ℝ} (hC : 0 < C) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ ε ∈ Ioc (0 : ℝ) ρ, C * (ε / ρ) ^ α ≤ (1 : ℝ) / 2 := by
  let δ : ℝ := (2 * C)⁻¹ ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) _
  let ε : ℝ := min ρ (ρ * δ)
  have hε_pos : 0 < ε := lt_min hρ (mul_pos hρ hδ_pos)
  have hε_le_ρ : ε ≤ ρ := min_le_left _ _
  have hdiv_le : ε / ρ ≤ δ := (div_le_iff₀ hρ).mpr (by rw [mul_comm]; exact min_le_right _ _)
  have hrpow : (ε / ρ) ^ α ≤ (2 * C)⁻¹ := by
    calc (ε / ρ) ^ α ≤ δ ^ α :=
          Real.rpow_le_rpow (div_nonneg hε_pos.le hρ.le) hdiv_le hα.le
      _ = (2 * C)⁻¹ ^ (1 / α * α) := (Real.rpow_mul (inv_nonneg.mpr (by positivity)) _ _).symm
      _ = (2 * C)⁻¹ := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
  refine ⟨ε, ⟨hε_pos, hε_le_ρ⟩, ?_⟩
  calc C * (ε / ρ) ^ α ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hrpow hC.le
    _ = 1 / 2 := by field_simp

/-- **Quantitative positive-fraction non-escape for nilpotent one-parameter flows**:
for `2 ≤ n`, nilpotent `X`, `a < b`, and `ρ ∈ (0, 1]`, under the `ρ`-exterior lower bound on
`[a, b]`, there exists `ε ∈ (0, ρ]` (depending only on `n` and `ρ`) such that at least half of
`[a, b]` stays inside the compact Mahler thick part `{x | ε ≤ cosetMinkowskiSystole x}`. -/
theorem daniMargulis_nonEscape_slExp_pos_fraction {n : ℕ} (hn : 2 ≤ n)
    {X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ}
    (hpow : (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0)
    (g : SL(n, ℝ)) {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hsup : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n - 1 →
      ∀ v : Fin ℓ → (Fin n → ℤ), IsPrimitiveIntFrame v →
        ρ ≤ sSup ((fun t : ℝ ↦
          ‖slExteriorAction ℓ (slExp (t • X) * g) (intFrameWedge v)‖) '' Icc a b)) :
    ∃ ε ∈ Ioc (0 : ℝ) ρ,
      (b - a) / 2 ≤ volume.real {t : ℝ | t ∈ Icc a b ∧
        ε ≤ cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g))} ∧
      ∃ t ∈ Icc a b, ε ≤ cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) := by
  obtain ⟨C, α, hC, hα, hdm⟩ := daniMargulis_nonDivergence_slExp hn
  obtain ⟨ε, hε, hCα⟩ := exists_eps_half_bound hC hα hρ.1
  have hcusp : volume.real {t : ℝ | t ∈ Icc a b ∧
      cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) < ε} ≤ (b - a) / 2 := by
    calc volume.real {t : ℝ | t ∈ Icc a b ∧
            cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) < ε}
        ≤ C * (ε / ρ) ^ α * (b - a) := hdm X hpow g a b hab ρ hρ hsup ε hε
      _ ≤ (1 / 2) * (b - a) := mul_le_mul_of_nonneg_right hCα (sub_nonneg.mpr hab.le)
      _ = (b - a) / 2 := by ring
  have hgood := volume_real_thick_of_cusp_bound X g hab.le hcusp
  have hne : ({t : ℝ | t ∈ Icc a b ∧
      ε ≤ cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g))}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hgood
    linarith
  obtain ⟨t, ht_Icc, ht_sys⟩ := hne
  exact ⟨ε, hε, hgood, t, ht_Icc, ht_sys⟩

/-- **Mahler compact accumulation for non-singular unipotent trajectories**:
if `T_k → ∞` (`T_k > 0`) and the uniform `ρ`-exterior lower bound holds on every dyadic window
`[T_k, 2 T_k]`, then there exist `ε ∈ (0, ρ]`, times `t_k ∈ [T_k, 2 T_k]` (`t_k → ∞`), a
strictly increasing extraction `φ : ℕ → ℕ`, and an accumulation point `y` in the compact Mahler
thick part `{x | ε ≤ cosetMinkowskiSystole x}` such that `slExp (t_{φ(k)} • X) * g` converges to
`y` in `SL(n, ℝ) ⧸ specialLinearIntSubgroup n`. -/
theorem exists_compact_accumulation_of_unipotent_nonSingular {n : ℕ} (hn : 2 ≤ n)
    {X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ}
    (hpow : (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0)
    (g : SL(n, ℝ)) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    {T : ℕ → ℝ} (hT_pos : ∀ k : ℕ, 0 < T k) (hT_top : Tendsto T atTop atTop)
    (hsup : ∀ k : ℕ, ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n - 1 →
      ∀ v : Fin ℓ → (Fin n → ℤ), IsPrimitiveIntFrame v →
        ρ ≤ sSup ((fun t : ℝ ↦
          ‖slExteriorAction ℓ (slExp (t • X) * g) (intFrameWedge v)‖) ''
            Icc (T k) (2 * T k))) :
    ∃ ε ∈ Ioc (0 : ℝ) ρ, ∃ (t : ℕ → ℝ) (φ : ℕ → ℕ)
      (y : SL(n, ℝ) ⧸ specialLinearIntSubgroup n),
      (∀ k : ℕ, t k ∈ Icc (T k) (2 * T k)) ∧
      Tendsto t atTop atTop ∧
      StrictMono φ ∧
      ε ≤ cosetMinkowskiSystole y ∧
      Tendsto (fun k : ℕ ↦ (QuotientGroup.mk (slExp (t (φ k) • X) * g) :
        SL(n, ℝ) ⧸ specialLinearIntSubgroup n)) atTop (𝓝 y) := by
  obtain ⟨C, α, hC, hα, hdm⟩ := daniMargulis_nonDivergence_slExp hn
  obtain ⟨ε, hε, hCα⟩ := exists_eps_half_bound hC hα hρ.1
  have hpick : ∀ k : ℕ, ∃ tk ∈ Icc (T k) (2 * T k),
      ε ≤ cosetMinkowskiSystole (QuotientGroup.mk (slExp (tk • X) * g)) := fun k ↦ by
    have hlt : T k < 2 * T k := by linarith [hT_pos k]
    have hcusp : volume.real {t : ℝ | t ∈ Icc (T k) (2 * T k) ∧
        cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) < ε} ≤
          (2 * T k - T k) / 2 := by
      calc volume.real {t : ℝ | t ∈ Icc (T k) (2 * T k) ∧
              cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) < ε}
          ≤ C * (ε / ρ) ^ α * (2 * T k - T k) :=
            hdm X hpow g (T k) (2 * T k) hlt ρ hρ (hsup k) ε hε
        _ ≤ (1 / 2) * (2 * T k - T k) := mul_le_mul_of_nonneg_right hCα (sub_nonneg.mpr hlt.le)
        _ = (2 * T k - T k) / 2 := by ring
    have hgood := volume_real_thick_of_cusp_bound X g hlt.le hcusp
    have hne : ({t : ℝ | t ∈ Icc (T k) (2 * T k) ∧
        ε ≤ cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g))}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hgood
      linarith
    obtain ⟨tk, htk_Icc, htk_sys⟩ := hne
    exact ⟨tk, htk_Icc, htk_sys⟩
  choose t ht_Icc ht_sys using hpick
  have ht_top : Tendsto t atTop atTop := tendsto_atTop_mono (fun k ↦ (ht_Icc k).1) hT_top
  have _ : SecondCountableTopology SL(n, ℝ) := secondCountable_sl_dmr n
  have _ : SecondCountableTopology (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  let K : Set (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) :=
    {x | ε ≤ cosetMinkowskiSystole x}
  have hK_comp : IsCompact K := isCompact_setOf_le_cosetMinkowskiSystole hε.1
  obtain ⟨y, hyK, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq (x := fun k ↦ QuotientGroup.mk (slExp (t k • X) * g)) ht_sys
  exact ⟨ε, hε, t, φ, y, ht_Icc, ht_top, hφ_mono, hyK, hφ_lim⟩

end NilpotentOneParamAndNonEscape

/-! ### 2. Mautner–Moore ergodicity for `SL(2, ℝ)` flows, horocycle non-divergence, and Borel
Zariski density -/
section MautnerErgodicityHorocycleAndBorel

private lemma sl2Quotient_setup_dmr {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)}
    [μ.IsHaarMeasure] [μ.Regular] (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    T2Space (SL(2, ℝ) ⧸ Γ) ∧ LocallyCompactSpace (SL(2, ℝ) ⧸ Γ) ∧
      SecondCountableTopology (SL(2, ℝ) ⧸ Γ) ∧ BorelSpace (SL(2, ℝ) ⧸ Γ) ∧
      IsProbabilityMeasure (QuotientGroup.quotientProbMeasure Γ μ 𝓕) ∧
      ErgodicSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) (QuotientGroup.quotientProbMeasure Γ μ 𝓕) := by
  have _ : IsClosed (Γ : Set SL(2, ℝ)) := hΓ.isClosed
  have _ : T2Space (SL(2, ℝ) ⧸ Γ) := QuotientGroup.instT2Space
  have _ : LocallyCompactSpace SL(2, ℝ) := locallyCompact_sl_dmr 2
  have _ : SecondCountableTopology SL(2, ℝ) := secondCountable_sl_dmr 2
  have _ : PolishSpace SL(2, ℝ) := polishSpace_sl_dmr 2
  have _ : LocallyCompactSpace (SL(2, ℝ) ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have _ : SecondCountableTopology (SL(2, ℝ) ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  have hB : BorelSpace (SL(2, ℝ) ⧸ Γ) := CosetSpace.borelSpace
  have _ : Countable Γ := hΓ.countable
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hΓ
  have _ : μ.IsInvInvariant := ⟨by
    let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
    have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
    have μeq : μ = c ^ 2 • μ := by
      have hmap2 : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
        rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
          smul_smul, pow_two]
      rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hmap2
      simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using hmap2
    have K : TopologicalSpace.PositiveCompacts SL(2, ℝ) := Classical.arbitrary _
    have hc2 : c ^ 2 = 1 ^ 2 := (ENNReal.mul_left_inj
      ((isOpen_interior.measure_pos μ K.interior_nonempty).trans_le
        (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne).mp
      (by conv_rhs => rw [μeq]; simp)
    rw [hc, (ENNReal.pow_right_strictMono two_ne_zero).injective hc2, one_smul]⟩
  have hinv_dom : IsFundamentalDomain Γ (Inv.inv ⁻¹' 𝓕) μ :=
    h𝓕.preimage_of_equiv (Measure.measurePreserving_inv μ).quasiMeasurePreserving
      ((Subgroup.equivOp Γ).symm.bijective.comp inv_involutive.bijective) fun γ x ↦ by
      change ((MulOpposite.unop γ.1)⁻¹ * x)⁻¹ = x⁻¹ * MulOpposite.unop γ.1
      rw [mul_inv_rev, inv_inv]
  have hvol : μ 𝓕 = covolume Γ SL(2, ℝ) μ := by
    rw [← Measure.measure_preimage_inv (μ := μ) (A := 𝓕), hinv_dom.covolume_eq_volume μ]
  exact ⟨inferInstance, inferInstance, inferInstance, hB,
    QuotientGroup.isProbabilityMeasure_quotientProbMeasure
      (hvol ▸ hΓ.covolume_ne_zero) (hvol ▸ hΓ.covolume_ne_top),
    QuotientGroup.ergodicSMul_quotientProbMeasure h𝓕⟩

private lemma innerRegularCompactLTTop_dmr {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.InnerRegularCompactLTTop := by
  have _ : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set X, IsCompact C ∧ μ Cᶜ < ε := fun ε hε ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ μ (K n)ᶜ) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, (K n)ᶜ) = ∅ := by rw [← compl_iUnion, K.iUnion_eq, Set.compl_univ]
      simpa only [Function.comp_def, hinter, measure_empty] using
        tendsto_measure_iInter_atTop
          (fun n ↦ (K.isCompact n).isClosed.measurableSet.compl.nullMeasurableSet)
          (fun _ _ h ↦ compl_subset_compl.mpr (K.subset h)) ⟨0, measure_ne_top μ _⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact ⟨K n, K.isCompact n, hn⟩
  have hcl : μ.InnerRegularWRT IsCompact IsClosed :=
    MeasureTheory.innerRegularWRT_of_exists_compl_lt (fun _ _ hA hB ↦ hA.inter_right hB) htight
  exact ⟨Measure.InnerRegularWRT.measurableSet_of_isOpen
    (hcl.trans (Measure.InnerRegularWRT.of_pseudoMetrizableSpace μ))
    fun _ _ hK hU ↦ hK.inter_right hU.isClosed_compl⟩

private lemma ergodicSMul_sl2_zpowers_geodesic_quotientProbMeasure
    {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {t : ℝ} (ht : t ≠ 0) :
    ErgodicSMul (Subgroup.zpowers (sl2Geodesic t)) (SL(2, ℝ) ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ μ 𝓕) := by
  obtain ⟨_, _, _, _, _, _⟩ := sl2Quotient_setup_dmr hΓ h𝓕
  let ν := QuotientGroup.quotientProbMeasure Γ μ 𝓕
  have _ : ν.InnerRegularCompactLTTop := innerRegularCompactLTTop_dmr ν
  have hunit : (koopmanMeanZeroRep ℂ ν SL(2, ℝ)).IsUnitary :=
    isUnitary_koopmanMeanZeroRep ℂ ν SL(2, ℝ)
  have hsc : (koopmanMeanZeroRep ℂ ν SL(2, ℝ)).IsJointlyContinuous :=
    hunit.isJointlyContinuous_iff_forall_continuous_apply.mpr fun u ↦
      Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
        ((isJointlyContinuous_koopmanRep SL(2, ℝ) ν ℂ ℂ).continuous_apply u.1).congr fun g ↦
          (coe_koopmanMeanZeroRep_apply ℂ ν g u).symm
  rw [ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν, eq_bot_iff]
  intro u hu
  have hu_t : koopmanMeanZeroRep ℂ ν SL(2, ℝ) (sl2Geodesic t) u = u :=
    (ContRepresentation.mem_invariants u).mp hu ⟨sl2Geodesic t, Subgroup.mem_zpowers _⟩
  have hu_all : ∀ g : SL(2, ℝ), koopmanMeanZeroRep ℂ ν SL(2, ℝ) g u = u :=
    sl2_apply_eq_self_of_sl2Geodesic_eq hunit hsc ht hu_t
  have htop : ErgodicSMul (⊤ : Subgroup SL(2, ℝ)) (SL(2, ℝ) ⧸ Γ) ν :=
    ⟨fun {A} hA hinv ↦ aeconst_of_forall_preimage_smul_ae_eq SL(2, ℝ) hA.nullMeasurableSet
      fun g ↦ hinv ⟨g, trivial⟩⟩
  have hbot :
      ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict (⊤ : Subgroup SL(2, ℝ)).subtype).invariants =
        ⊥ := (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν _).mp htop
  exact (Submodule.mem_bot ℂ).mpr ((Submodule.mem_bot ℂ).mp
    (hbot ▸ (ContRepresentation.mem_invariants u).mpr fun g ↦ hu_all g.1))

private lemma ergodic_smul_of_ergodicSMul_zpowers {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] {ν : Measure X} {g : G}
    (herg : ErgodicSMul (Subgroup.zpowers g) X ν) : Ergodic (g • ·) ν := by
  have hmp_zpow (k : ℤ) : MeasurePreserving ((g ^ k : G) • ·) ν ν :=
    measurePreserving_smul (⟨g ^ k, Subgroup.zpow_mem_zpowers g k⟩ : Subgroup.zpowers g) ν
  refine ⟨by simpa using hmp_zpow 1, ⟨fun {s} hs hinv ↦ ?_⟩⟩
  have hpow (n : ℕ) : ((g ^ n : G) • ·) ⁻¹' s =ᵐ[ν] s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpre : ((g ^ (n + 1) : G) • ·) ⁻¹' s = ((g ^ n : G) • ·) ⁻¹' ((g • ·) ⁻¹' s) := by
        ext x; simp [pow_succ', mul_smul]
      rw [hpre]
      exact ((by simpa using hmp_zpow (n : ℤ) :
        MeasurePreserving ((g ^ n : G) • ·) ν ν).quasiMeasurePreserving.preimage_ae_eq
        hinv).trans ih
  have hinv_neg : (g⁻¹ • ·) ⁻¹' s =ᵐ[ν] s := by
    have hpre : (g⁻¹ • ·) ⁻¹' ((g • ·) ⁻¹' s) = s := by ext x; simp
    have h1 := (by simpa using hmp_zpow (-1) :
      MeasurePreserving (g⁻¹ • ·) ν ν).quasiMeasurePreserving.preimage_ae_eq hinv
    rw [hpre] at h1
    exact h1.symm
  have hpow_neg (n : ℕ) : (((g⁻¹) ^ n : G) • ·) ⁻¹' s =ᵐ[ν] s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpre : (((g⁻¹) ^ (n + 1) : G) • ·) ⁻¹' s =
          (((g⁻¹) ^ n : G) • ·) ⁻¹' ((g⁻¹ • ·) ⁻¹' s) := by
        ext x; simp [pow_succ', mul_smul]
      have hmpn : MeasurePreserving (((g⁻¹) ^ n : G) • ·) ν ν := by
        simpa [zpow_neg, zpow_natCast, inv_pow] using hmp_zpow (-(n : ℤ))
      rw [hpre]
      exact (hmpn.quasiMeasurePreserving.preimage_ae_eq hinv_neg).trans ih
  have hzpow : ∀ h : Subgroup.zpowers g, (h • · : X → X) ⁻¹' s =ᵐ[ν] s := fun ⟨h, hh⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n => simpa [zpow_negSucc, inv_pow] using hpow_neg (n + 1)
  obtain ⟨t, ht, hst⟩ := hs
  have hzpow_t : ∀ h : Subgroup.zpowers g, (h • · : X → X) ⁻¹' t =ᵐ[ν] t := fun h ↦
    ((measurePreserving_smul h ν).quasiMeasurePreserving.preimage_ae_eq hst.symm).trans
      ((hzpow h).trans hst)
  have hae := @ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq _ _ _ _ _ herg t ht hzpow_t
  rcases Filter.eventuallyEmptyOrUniv_iff'.mp hae with h0 | h1
  · exact Filter.eventuallyEmptyOrUniv_iff'.mpr (Or.inl (hst.trans h0))
  · exact Filter.eventuallyEmptyOrUniv_iff'.mpr (Or.inr (hst.trans h1))

/-- **Mautner–Moore ergodicity of the time-`t` geodesic transformation** `(sl2Geodesic t • ·)` on
`(SL(2, ℝ) ⧸ Γ, quotientProbMeasure Γ μ 𝓕)` for every regular Haar lattice `Γ ≤ SL(2, ℝ)` and
every `t ≠ 0`. -/
theorem ergodic_sl2Geodesic_quotientProbMeasure
    {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {t : ℝ} (ht : t ≠ 0) :
    Ergodic (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2Geodesic t • x)
      (QuotientGroup.quotientProbMeasure Γ μ 𝓕) :=
  ergodic_smul_of_ergodicSMul_zpowers
    (ergodicSMul_sl2_zpowers_geodesic_quotientProbMeasure hΓ h𝓕 ht)

/-- **Mautner–Moore ergodicity of the full geodesic flow subgroup** `sl2GeodesicSubgroup` on
`(SL(2, ℝ) ⧸ Γ, quotientProbMeasure Γ μ 𝓕)`. -/
theorem ergodicSMul_sl2GeodesicSubgroup_quotientProbMeasure
    {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ErgodicSMul sl2GeodesicSubgroup (SL(2, ℝ) ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ μ 𝓕) := by
  have _ : Countable Γ := hΓ.countable
  have _ : LocallyCompactSpace SL(2, ℝ) := locallyCompact_sl_dmr 2
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hΓ
  have h1 := ergodicSMul_sl2_zpowers_geodesic_quotientProbMeasure hΓ h𝓕 one_ne_zero
  have hle : Subgroup.zpowers (sl2Geodesic 1) ≤ sl2GeodesicSubgroup :=
    Subgroup.zpowers_le.mpr (mem_sl2GeodesicSubgroup_iff.mpr ⟨1, rfl⟩)
  have _ : SMulInvariantMeasure sl2GeodesicSubgroup (SL(2, ℝ) ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ μ 𝓕) :=
    ⟨fun h s hs ↦ (QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕).measure_preimage_smul
      h.1 hs⟩
  refine ⟨fun {s} hs hinv ↦ @ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq _ _ _ _ _ h1 s hs
    fun h ↦ hinv ⟨h.1, hle h.2⟩⟩

/-- **Unified Mautner–Moore ergodicity and zero horocycle entropy on `SL(2, ℝ) ⧸ Γ`**:
for every regular Haar lattice `Γ ≤ SL(2, ℝ)` and fundamental domain `𝓕`, with
`ν = quotientProbMeasure Γ μ 𝓕`:
1. every nontrivial geodesic time-`t` map `(sl2Geodesic t • ·)` (`t ≠ 0`) is ergodic;
2. `sl2GeodesicSubgroup`, `sl2UpperHorocycleSubgroup`, and `sl2LowerHorocycleSubgroup` all act
   ergodically;
3. every upper and lower horocycle time-`s` map has zero Kolmogorov–Sinai entropy for `ν` and
   zero AKM topological entropy on every nonempty compact invariant subset. -/
theorem sl2_geodesic_and_horocycle_ergodic_zero_entropy
    {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    let ν := QuotientGroup.quotientProbMeasure Γ μ 𝓕
    (∀ t : ℝ, t ≠ 0 → Ergodic (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2Geodesic t • x) ν) ∧
    ErgodicSMul sl2GeodesicSubgroup (SL(2, ℝ) ⧸ Γ) ν ∧
    ErgodicSMul sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν ∧
    ErgodicSMul sl2LowerHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν ∧
    (∀ s : ℝ, kolmogorovSinaiEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x) ν = 0) ∧
    (∀ s : ℝ, kolmogorovSinaiEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) ν = 0) ∧
    (∀ (s : ℝ) (K : Set (SL(2, ℝ) ⧸ Γ)), K.Nonempty → IsCompact K →
      MapsTo (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x) K K →
      akmEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x) K = 0) ∧
    (∀ (s : ℝ) (K : Set (SL(2, ℝ) ⧸ Γ)), K.Nonempty → IsCompact K →
      MapsTo (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) K K →
      akmEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) K = 0) := by
  obtain ⟨_, _, _, _, _, _⟩ := sl2Quotient_setup_dmr hΓ h𝓕
  have _ : Countable Γ := hΓ.countable
  have _ : LocallyCompactSpace SL(2, ℝ) := locallyCompact_sl_dmr 2
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hΓ
  have _ : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ μ 𝓕) :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕
  refine ⟨fun _ ht ↦ ergodic_sl2Geodesic_quotientProbMeasure hΓ h𝓕 ht,
    ergodicSMul_sl2GeodesicSubgroup_quotientProbMeasure hΓ h𝓕,
    ergodicSMul_sl2UpperHorocycleSubgroup_quotientProbMeasure hΓ h𝓕,
    ergodicSMul_sl2LowerHorocycleSubgroup_quotientProbMeasure hΓ h𝓕,
    fun s ↦ kolmogorovSinaiEntropy_sl2UpperHorocycle_eq_zero hΓ.isClosed
      (measurePreserving_smul (sl2UpperHorocycle s) _),
    fun s ↦ kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero hΓ.isClosed
      (measurePreserving_smul (sl2LowerHorocycle s) _),
    fun _ _ hne hc hinv ↦ akmEntropy_sl2UpperHorocycle_eq_zero hne hc hinv,
    fun _ _ hne hc hinv ↦ akmEntropy_sl2LowerHorocycle_eq_zero hne hc hinv⟩

private lemma sl2UpperHorocycle_mulVec_apply (t : ℝ) (g : SL(2, ℝ)) (z : Fin 2 → ℤ) :
    (sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)) =
      ![(g.1.mulVec (fun i ↦ (z i : ℝ))) 0 + t * (g.1.mulVec (fun i ↦ (z i : ℝ))) 1,
        (g.1.mulVec (fun i ↦ (z i : ℝ))) 1] := by
  have hmul : (sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)) =
      (sl2UpperHorocycle t).1.mulVec (g.1.mulVec (fun i ↦ (z i : ℝ))) := by
    change ((sl2UpperHorocycle t).1 * g.1).mulVec _ = _
    rw [Matrix.mulVec_mulVec]
  rw [hmul]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2UpperHorocycle_apply]

private lemma finite_short_int_vecs_sl2 (g : SL(2, ℝ)) :
    {z : Fin 2 → ℤ | ‖WithLp.toLp 2 (g.1.mulVec (fun i ↦ (z i : ℝ)))‖ < 1}.Finite := by
  let C : ℝ := |g⁻¹.1 0 0| + |g⁻¹.1 0 1| + |g⁻¹.1 1 0| + |g⁻¹.1 1 1|
  let M : ℤ := ⌈C⌉ + 1
  refine (Set.Finite.pi fun _ : Fin 2 ↦ Set.finite_Icc (-M) M).subset fun z hz ↦ ?_
  intro i _
  have hinv_mul : g⁻¹.1.mulVec (g.1.mulVec (fun k ↦ (z k : ℝ))) = fun k ↦ (z k : ℝ) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (g.1.mulVec (fun k ↦ (z k : ℝ)))
  have hw0 : |w 0| ≤ 1 := (PiLp.norm_apply_le w 0).trans (le_of_lt hz)
  have hw1 : |w 1| ≤ 1 := (PiLp.norm_apply_le w 1).trans (le_of_lt hz)
  have hzi : |(z i : ℝ)| ≤ C := by
    have hinv_mul' : g⁻¹.1.mulVec (fun k ↦ w k) = fun k ↦ (z k : ℝ) := hinv_mul
    have hval := congrFun hinv_mul' i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hval
    rw [← hval]
    have htri : |g⁻¹.1 i 0 * w 0 + g⁻¹.1 i 1 * w 1| ≤ |g⁻¹.1 i 0| + |g⁻¹.1 i 1| := by
      calc |g⁻¹.1 i 0 * w 0 + g⁻¹.1 i 1 * w 1|
          ≤ |g⁻¹.1 i 0 * w 0| + |g⁻¹.1 i 1 * w 1| := abs_add_le _ _
        _ = |g⁻¹.1 i 0| * |w 0| + |g⁻¹.1 i 1| * |w 1| := by simp only [abs_mul]
        _ ≤ |g⁻¹.1 i 0| * 1 + |g⁻¹.1 i 1| * 1 := by gcongr
        _ = |g⁻¹.1 i 0| + |g⁻¹.1 i 1| := by ring
    have hle_C : |g⁻¹.1 i 0| + |g⁻¹.1 i 1| ≤ C := by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        dsimp only [C] <;>
        linarith [abs_nonneg (g⁻¹.1 0 0), abs_nonneg (g⁻¹.1 0 1),
          abs_nonneg (g⁻¹.1 1 0), abs_nonneg (g⁻¹.1 1 1)]
    exact htri.trans hle_C
  have hleM : |(z i : ℝ)| ≤ (M : ℝ) := by
    have hc : C ≤ (⌈C⌉ : ℝ) := Int.le_ceil C
    have : (M : ℝ) = (⌈C⌉ : ℝ) + 1 := by push_cast [M]; ring
    linarith
  have hbounds := abs_le.mp hleM
  exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩

private lemma continuous_norm_slFrameWedge_horocycle_one (g : SL(2, ℝ))
    (v : Fin 1 → (Fin 2 → ℤ)) :
    Continuous fun t : ℝ ↦ ‖slFrameWedge (sl2UpperHorocycle t * g) v‖ := by
  have hv_eq : v = fun _ : Fin 1 ↦ v 0 := funext fun j ↦ by rw [Fin.eq_zero j]
  have hfun : (fun t : ℝ ↦ ‖slFrameWedge (sl2UpperHorocycle t * g) v‖) =
      fun t : ℝ ↦ ‖WithLp.toLp 2 ((sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (v 0 i : ℝ)))‖ :=
    funext fun t ↦ by rw [hv_eq, norm_slFrameWedge_one]
  rw [hfun]
  have hvec : Continuous (fun t : ℝ ↦
      (sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (v 0 i : ℝ))) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hc (j : Fin 2) : Continuous fun t : ℝ ↦ (sl2UpperHorocycle t * g).1 i j :=
      (continuous_apply_apply i j).comp
        ((continuous_subtype_val : Continuous fun h : SL(2, ℝ) ↦ h.1).comp
          (continuous_sl2UpperHorocycle.mul continuous_const))
    exact ((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)
  exact ((PiLp.continuous_toLp 2 _).comp hvec).norm

/-- **Explicit cusp vs. Dani–Margulis non-divergence dichotomy for `sl2UpperHorocycle` on
`SL(2, ℝ) ⧸ SL(2, ℤ)`**:
for every `g : SL(2, ℝ)`, either:
1. *(Cusp / horizontal lattice vector)*: there exists `z ∈ ℤ² \ {0}` with `(g z)_1 = 0`, so
   `t ↦ ‖sl2UpperHorocycle t * g * z‖` is constant along the horocycle orbit; or
2. *(Non-cusp / Dani–Margulis non-divergence)*: for every `z ∈ ℤ² \ {0}`, `(g z)_1 ≠ 0` and
   `‖sl2UpperHorocycle t * g * z‖ → ∞` as `t → ∞`, AND:
   - on every interval `[0, T]` (`T > 0`), the exterior lower bound holds with
     `ρ = min 1 (cosetMinkowskiSystole (QuotientGroup.mk g))`,
   - and there exists `T₀ > 0` such that on every `[0, T]` (`T ≥ T₀`), the `ρ = 1` exterior lower
     bound holds uniformly over all primitive frames `v : Fin 1 → (Fin 2 → ℤ)`. -/
theorem sl2UpperHorocycle_trajectory_nonDivergence_or_cusp (g : SL(2, ℝ)) :
    (∃ z : Fin 2 → ℤ, z ≠ 0 ∧ (g.1.mulVec (fun i ↦ (z i : ℝ))) 1 = 0 ∧
      ∀ t : ℝ, ‖WithLp.toLp 2 ((sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)))‖ =
        ‖WithLp.toLp 2 (g.1.mulVec (fun i ↦ (z i : ℝ)))‖) ∨
    ((∀ z : Fin 2 → ℤ, z ≠ 0 →
        (g.1.mulVec (fun i ↦ (z i : ℝ))) 1 ≠ 0 ∧
        Tendsto (fun t : ℝ ↦
          ‖WithLp.toLp 2 ((sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)))‖)
          atTop atTop) ∧
      (∀ T : ℝ, 0 < T → ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ 2 - 1 →
        ∀ v : Fin ℓ → (Fin 2 → ℤ), IsPrimitiveIntFrame v →
          min 1 (cosetMinkowskiSystole (QuotientGroup.mk g)) ≤ sSup ((fun t : ℝ ↦
            ‖slFrameWedge (sl2UpperHorocycle t * g) v‖) '' Icc 0 T)) ∧
      (∃ T₀ > 0, ∀ T ≥ T₀, ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ 2 - 1 →
        ∀ v : Fin ℓ → (Fin 2 → ℤ), IsPrimitiveIntFrame v →
          (1 : ℝ) ≤ sSup ((fun t : ℝ ↦
            ‖slFrameWedge (sl2UpperHorocycle t * g) v‖) '' Icc 0 T))) := by
  by_cases hcusp : ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ (g.1.mulVec (fun i ↦ (z i : ℝ))) 1 = 0
  · obtain ⟨z, hz0, hz1⟩ := hcusp
    refine Or.inl ⟨z, hz0, hz1, fun t ↦ ?_⟩
    congr 1
    rw [sl2UpperHorocycle_mulVec_apply, hz1, mul_zero, add_zero]
    ext i; fin_cases i <;> simp [hz1]
  · push Not at hcusp
    refine Or.inr ⟨?_, ?_, ?_⟩
    · intro z hz0
      have hv1 : (g.1.mulVec (fun i ↦ (z i : ℝ))) 1 ≠ 0 := hcusp z hz0
      refine ⟨hv1, ?_⟩
      let v0 : ℝ := (g.1.mulVec (fun i ↦ (z i : ℝ))) 0
      let v1 : ℝ := (g.1.mulVec (fun i ↦ (z i : ℝ))) 1
      have hge (t : ℝ) :
          t * |v1| - |v0| ≤
            ‖WithLp.toLp 2 ((sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)))‖ := by
        have hcoord : |v0 + t * v1| ≤
            ‖WithLp.toLp 2 ((sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)))‖ := by
          have h0 := PiLp.norm_apply_le
            (WithLp.toLp 2 ((sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)))) (0 : Fin 2)
          have h0_eq : (WithLp.toLp 2
              ((sl2UpperHorocycle t * g).1.mulVec (fun i ↦ (z i : ℝ)))) (0 : Fin 2) =
              v0 + t * v1 := by
            rw [WithLp.ofLp_toLp, sl2UpperHorocycle_mulVec_apply]; rfl
          rwa [h0_eq, Real.norm_eq_abs] at h0
        have htri : |t * v1| - |v0| ≤ |v0 + t * v1| := by
          have h := abs_sub_abs_le_abs_sub (t * v1) (-v0)
          rw [abs_neg, sub_neg_eq_add, add_comm] at h
          exact h
        have habs : t * |v1| ≤ |t * v1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg v1)
        linarith
      refine tendsto_atTop_mono hge ?_
      have hmul : Tendsto (fun t : ℝ ↦ t * |v1|) atTop atTop :=
        Filter.Tendsto.atTop_mul_const (abs_pos.mpr hv1) tendsto_id
      exact hmul.atTop_add tendsto_const_nhds
    · intro T hT ℓ hℓ1 hℓ2 v hv
      have hℓ : ℓ = 1 := by omega
      subst hℓ
      have hv_eq : v = fun _ : Fin 1 ↦ v 0 := funext fun j ↦ by rw [Fin.eq_zero j]
      have hbdd : BddAbove ((fun t : ℝ ↦
          ‖slFrameWedge (sl2UpperHorocycle t * g) v‖) '' Icc 0 T) :=
        (isCompact_Icc.image (continuous_norm_slFrameWedge_horocycle_one g v)).bddAbove
      have h0 : min 1 (cosetMinkowskiSystole (QuotientGroup.mk g)) ≤
          ‖slFrameWedge (sl2UpperHorocycle 0 * g) v‖ := by
        rw [hv_eq, norm_slFrameWedge_one, sl2UpperHorocycle_zero, one_mul]
        refine (min_le_right _ _).trans ?_
        rw [cosetMinkowskiSystole_mk]
        have hv0_ne : v 0 ≠ 0 := (isPrimitiveIntFrame_iff.mp hv).1.ne_zero (0 : Fin 1)
        have hw_ne : WithLp.toLp 2 (g.1.mulVec (fun i ↦ (v 0 i : ℝ))) ≠ 0 := by
          intro hzero
          apply hv0_ne
          have hmv : g.1.mulVec (fun i ↦ (v 0 i : ℝ)) = 0 := by
            simpa using congrArg WithLp.ofLp hzero
          have hinv := congrArg (g⁻¹.1.mulVec) hmv
          rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
          ext i
          simpa using (show (v 0 i : ℝ) = 0 from congrFun hinv i)
        exact minkowskiSystole_le_norm (mem_unimodularLatticeOfMatrix_iff.mpr ⟨v 0, rfl⟩) hw_ne
      exact h0.trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
    · let Sshort : Set (Fin 2 → ℤ) :=
        {z | z ≠ 0 ∧ ‖WithLp.toLp 2 (g.1.mulVec (fun i ↦ (z i : ℝ)))‖ < 1}
      have hSshort_fin : Sshort.Finite :=
        (finite_short_int_vecs_sl2 g).subset fun _ h ↦ h.2
      let F : Finset (Fin 2 → ℤ) := hSshort_fin.toFinset
      let bound : (Fin 2 → ℤ) → ℝ := fun z ↦
        (1 + |(g.1.mulVec (fun i ↦ (z i : ℝ))) 0|) / |(g.1.mulVec (fun i ↦ (z i : ℝ))) 1|
      let T₀ : ℝ := if hF : F.Nonempty then max 1 (F.sup' hF bound) else 1
      have hT₀_pos : 0 < T₀ := by
        dsimp only [T₀]
        split_ifs with hF
        · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        · exact zero_lt_one
      refine ⟨T₀, hT₀_pos, fun T hT ℓ hℓ1 hℓ2 v hv ↦ ?_⟩
      have hℓ : ℓ = 1 := by omega
      subst hℓ
      let z : Fin 2 → ℤ := v 0
      have hz0 : z ≠ 0 := (isPrimitiveIntFrame_iff.mp hv).1.ne_zero (0 : Fin 1)
      have hv_eq : v = fun _ : Fin 1 ↦ z := funext fun j ↦ by rw [Fin.eq_zero j]
      have hbdd : BddAbove ((fun t : ℝ ↦
          ‖slFrameWedge (sl2UpperHorocycle t * g) v‖) '' Icc 0 T) :=
        (isCompact_Icc.image (continuous_norm_slFrameWedge_horocycle_one g v)).bddAbove
      by_cases hge1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 (g.1.mulVec (fun i ↦ (z i : ℝ)))‖
      · have h0 : (1 : ℝ) ≤ ‖slFrameWedge (sl2UpperHorocycle 0 * g) v‖ := by
          rw [hv_eq, norm_slFrameWedge_one, sl2UpperHorocycle_zero, one_mul]
          exact hge1
        exact h0.trans (le_csSup hbdd ⟨0, ⟨le_rfl, (hT₀_pos.trans_le hT).le⟩, rfl⟩)
      · have hzF : z ∈ F := hSshort_fin.mem_toFinset.mpr ⟨hz0, lt_of_not_ge hge1⟩
        have hFne : F.Nonempty := ⟨z, hzF⟩
        have hbd_le : bound z ≤ T := by
          have hT₀_eq : T₀ = max 1 (F.sup' hFne bound) := by simp [T₀, hFne]
          calc bound z ≤ F.sup' hFne bound := Finset.le_sup' bound hzF
            _ ≤ max 1 (F.sup' hFne bound) := le_max_right _ _
            _ = T₀ := hT₀_eq.symm
            _ ≤ T := hT
        have hv1 : (g.1.mulVec (fun i ↦ (z i : ℝ))) 1 ≠ 0 := hcusp z hz0
        have hv1_pos : 0 < |(g.1.mulVec (fun i ↦ (z i : ℝ))) 1| := abs_pos.mpr hv1
        have hT_ge1 : (1 : ℝ) ≤
            ‖WithLp.toLp 2 ((sl2UpperHorocycle T * g).1.mulVec (fun i ↦ (z i : ℝ)))‖ := by
          have h0 := PiLp.norm_apply_le
            (WithLp.toLp 2 ((sl2UpperHorocycle T * g).1.mulVec (fun i ↦ (z i : ℝ)))) (0 : Fin 2)
          have h0_eq : (WithLp.toLp 2
              ((sl2UpperHorocycle T * g).1.mulVec (fun i ↦ (z i : ℝ)))) (0 : Fin 2) =
              (g.1.mulVec (fun i ↦ (z i : ℝ))) 0 + T * (g.1.mulVec (fun i ↦ (z i : ℝ))) 1 := by
            rw [WithLp.ofLp_toLp, sl2UpperHorocycle_mulVec_apply]; rfl
          rw [h0_eq, Real.norm_eq_abs] at h0
          have htri : |T * (g.1.mulVec (fun i ↦ (z i : ℝ))) 1| -
              |(g.1.mulVec (fun i ↦ (z i : ℝ))) 0| ≤
              |(g.1.mulVec (fun i ↦ (z i : ℝ))) 0 + T * (g.1.mulVec (fun i ↦ (z i : ℝ))) 1| := by
            have h := abs_sub_abs_le_abs_sub (T * (g.1.mulVec (fun i ↦ (z i : ℝ))) 1)
              (-(g.1.mulVec (fun i ↦ (z i : ℝ))) 0)
            rw [abs_neg, sub_neg_eq_add, add_comm] at h
            exact h
          have hmul : 1 + |(g.1.mulVec (fun i ↦ (z i : ℝ))) 0| ≤
              T * |(g.1.mulVec (fun i ↦ (z i : ℝ))) 1| := (div_le_iff₀ hv1_pos).mp hbd_le
          have hTpos : 0 ≤ T := (hT₀_pos.trans_le hT).le
          rw [abs_mul, abs_of_nonneg hTpos] at htri
          linarith
        have hT_ext : (1 : ℝ) ≤ ‖slFrameWedge (sl2UpperHorocycle T * g) v‖ := by
          rw [hv_eq, norm_slFrameWedge_one]; exact hT_ge1
        exact hT_ext.trans (le_csSup hbdd ⟨T, ⟨(hT₀_pos.trans_le hT).le, le_rfl⟩, rfl⟩)

/-! ### 2b. Borel Zariski density for `SL(N, ℝ)` and `SL(N, ℤ)` in `SL(N, ℂ)` -/
section BorelSLComplex

private lemma isConnected_slComplexGLSubgroup (N : ℕ) :
    IsConnected (slComplexGLSubgroup N : Set (GL (Fin N) ℂ)) := by
  let J : Subgroup (SL(N, ℂ)) :=
    { carrier := {g : SL(N, ℂ) | Joined 1 g}, one_mem' := Joined.refl 1
      mul_mem' := fun ⟨γa⟩ ⟨γb⟩ ↦
        ⟨⟨⟨fun s ↦ γa s * γb s, γa.continuous.mul γb.continuous⟩, by simp, by simp⟩⟩
      inv_mem' := fun ⟨γ⟩ ↦ ⟨⟨⟨fun s ↦ (γ s)⁻¹, γ.continuous.inv⟩, by simp, by simp⟩⟩ }
  have hJ_top : J = ⊤ := by
    rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨⟨fun s ↦ Matrix.SpecialLinearGroup.transvection t.hij (((s : ℝ) : ℂ) * t.c),
      Continuous.subtype_mk (continuous_matrix fun a b ↦ by
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        refine continuous_const.add ?_; split_ifs <;> fun_prop) _⟩,
      by ext a b; simp,
      by ext a b; simp [Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.TransvectionStruct.toSpecialLinearGroup]⟩⟩
  have hpc : PathConnectedSpace SL(N, ℂ) := PathConnectedSpace.mk ⟨1⟩ fun g₁ g₂ ↦
    Joined.trans (show g₁ ∈ J from hJ_top ▸ Subgroup.mem_top g₁).symm
      (show g₂ ∈ J from hJ_top ▸ Subgroup.mem_top g₂)
  have hconnSL : ConnectedSpace SL(N, ℂ) := @PathConnectedSpace.connectedSpace _ _ hpc
  have himg : (Matrix.SpecialLinearGroup.toGL : SL(N, ℂ) → GL (Fin N) ℂ) '' univ =
      (slComplexGLSubgroup N : Set (GL (Fin N) ℂ)) := ext fun g ↦ by
    simp only [mem_image, mem_univ, true_and, SetLike.mem_coe, mem_slComplexGLSubgroup_iff]
    exact ⟨by rintro ⟨u, rfl⟩; exact u.2, fun hg ↦ ⟨⟨g.1, hg⟩, Units.ext rfl⟩⟩
  rw [← himg]
  exact isConnected_univ.image _ Matrix.SpecialLinearGroup.continuous_toGL.continuousOn

private lemma realPointsGL_slComplexGLSubgroup (N : ℕ) :
    realPointsGL (slComplexGLSubgroup N) = slToGLRange N := by
  ext g
  simp only [mem_realPointsGL_iff, mem_slComplexGLSubgroup_iff, coe_realToComplexGL,
    slToGLRange_def, MonoidHom.mem_range]
  rw [show ((g : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)).det =
      algebraMap ℝ ℂ (g : Matrix (Fin N) (Fin N) ℝ).det from
      (RingHom.map_det (algebraMap ℝ ℂ) (g : Matrix (Fin N) (Fin N) ℝ)).symm,
    show algebraMap ℝ ℂ = Complex.ofRealHom from rfl,
    Complex.ofRealHom_eq_coe, Complex.ofReal_eq_one]
  exact ⟨fun hd ↦ ⟨⟨g.1, hd⟩, Units.ext rfl⟩, fun ⟨u, hu⟩ ↦ by rw [← hu]; exact u.2⟩

private lemma realPointsIdentityComponent_slComplexGLSubgroup (N : ℕ) :
    realPointsIdentityComponent (slComplexGLSubgroup N) = slToGLRange N := by
  rw [realPointsIdentityComponent_def, realPointsGL_slComplexGLSubgroup N]
  have _ : ConnectedSpace SL(N, ℝ) := connectedSpace_specialLinearGroup N
  have hconnR : IsPreconnected (univ : Set (slToGLRange N)) := by
    have himg : (slToGLRangeHomeomorph N) '' (univ : Set SL(N, ℝ)) = univ := by
      rw [image_univ, (slToGLRangeHomeomorph N).surjective.range_eq]
    rw [← himg]
    exact isPreconnected_univ.image _ (slToGLRangeHomeomorph N).continuous.continuousOn
  have htop : Subgroup.connectedComponentOfOne (slToGLRange N) = ⊤ := by
    ext x
    simp only [Subgroup.mem_top, iff_true]
    exact hconnR.subset_connectedComponent (mem_univ (1 : slToGLRange N)) (mem_univ x)
  rw [htop]
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype, Subtype.exists,
    exists_prop, exists_eq_right]

section SLComplexLieAndCompactNormal
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem isSemisimple_glSubgroupLieSubalgebra_sl_dmr (n : ℕ) :
    LieAlgebra.IsSemisimple ℝ (glSubgroupLieSubalgebra (slToGLRange n)) := by
  let eGL := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)
  let eSL : glSubgroupLieSubalgebra (slToGLRange n) ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin n) ℝ :=
    { toFun := fun X ↦ ⟨eGL X.1,
        (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl
          (eGL X.1)).mp (by rw [eGL.symm_apply_apply, ← slToGLRange_def]; exact X.2)⟩
      invFun := fun A ↦ ⟨eGL.symm A.1, by
        change eGL.symm A.1 ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (slToGLRange n)
        rw [slToGLRange_def]
        exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl
          A.1).mpr A.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add eGL _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eGL _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext (eGL.map_lie _ _)
      left_inv := fun X ↦ Subtype.ext (eGL.symm_apply_apply X.1)
      right_inv := fun A ↦ Subtype.ext (eGL.apply_symm_apply A.1) }
  have _ : LieAlgebra.IsKilling ℝ (glSubgroupLieSubalgebra (slToGLRange n)) := eSL.symm.isKilling
  have _ : Module.Finite ℝ (glSubgroupLieSubalgebra (slToGLRange n)) :=
    Module.Finite.equiv eSL.toLinearEquiv.symm
  infer_instance
end SLComplexLieAndCompactNormal

private theorem finite_of_normal_isCompact_sl_dmr {n : ℕ} (hn : 2 ≤ n)
    (KSL : Subgroup SL(n, ℝ)) (hKSL_norm : KSL.Normal)
    (hKSL_comp : IsCompact (KSL : Set SL(n, ℝ))) : (KSL : Set SL(n, ℝ)).Finite := by
  have hdiag (g : SL(n, ℝ)) (hg : g ∈ KSL) (i j : Fin n) (hij : i ≠ j) : g.1 i j = 0 := by
    by_contra hne
    obtain ⟨M, hM⟩ := (hKSL_comp.image (f := fun h : SL(n, ℝ) ↦ |h.1 i j|)
      (((continuous_apply_apply i j).comp
        (continuous_subtype_val : Continuous fun h : SL(n, ℝ) ↦ h.1)).abs)).bddAbove
    let t : ℝ := max 1 ((|M| + 1) / |g.1 i j| + 1)
    have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    let f : Fin n → ℝ := fun k ↦ if k = i then t else if k = j then t⁻¹ else 1
    have hprod_f : ∏ k : Fin n, f k = 1 := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.prod_eq_one fun k hk ↦ by
          simp [f, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]]
      simp [f, hij.symm, mul_inv_cancel₀ ht0.ne']
    let d : SL(n, ℝ) := ⟨Matrix.diagonal f, by rw [Matrix.det_diagonal]; exact hprod_f⟩
    have hd_inv : d⁻¹.1 = Matrix.diagonal (fun k ↦ (f k)⁻¹) := by
      have hmul : d.1 * Matrix.diagonal (fun k ↦ (f k)⁻¹) = 1 := by
        change Matrix.diagonal f * Matrix.diagonal (fun k ↦ (f k)⁻¹) = 1
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one; simp only [f]; split_ifs <;> simp [ht0.ne']
      calc d⁻¹.1 = (d⁻¹.1 * d.1) * Matrix.diagonal (fun k ↦ (f k)⁻¹) := by
              rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
        _ = Matrix.diagonal (fun k ↦ (f k)⁻¹) := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    have hle : |(d * g * d⁻¹).1 i j| ≤ M := hM ⟨d * g * d⁻¹, hKSL_norm.conj_mem g hg d, rfl⟩
    have hval : (d * g * d⁻¹).1 i j = t ^ 2 * g.1 i j := by
      change (Matrix.diagonal f * g.1 * d⁻¹.1) i j = _
      rw [hd_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [f, hij.symm, pow_two]; ring
    rw [hval, abs_mul, abs_pow, abs_of_pos ht0] at hle
    have hge : t * |g.1 i j| ≤ t ^ 2 * |g.1 i j| := by
      rw [sq, mul_assoc]; exact le_mul_of_one_le_left (by positivity) ht1
    have hgt : |M| + 1 < t * |g.1 i j| := by
      have h1 := mul_le_mul_of_nonneg_right
        (le_max_right 1 ((|M| + 1) / |g.1 i j| + 1)) (abs_nonneg (g.1 i j))
      rw [add_mul, div_mul_cancel₀ _ (abs_ne_zero.mpr hne), one_mul] at h1
      linarith [abs_pos.mpr hne]
    linarith [le_abs_self M]
  have hscalar (g : SL(n, ℝ)) (hg : g ∈ KSL) (i j : Fin n) : g.1 i i = g.1 j j := by
    by_cases hij : i = j
    · rw [hij]
    · let u := Matrix.SpecialLinearGroup.transvection hij (1 : ℝ)
      let u' := Matrix.SpecialLinearGroup.transvection hij (-1 : ℝ)
      have hu_inv : u⁻¹ = u' := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
        change (1 + Matrix.single i j (1 : ℝ)) * (1 + Matrix.single i j (-1 : ℝ)) = 1
        rw [add_mul, mul_add, mul_add, one_mul, mul_one,
          Matrix.single_mul_single_of_ne (h := Ne.symm hij), add_zero, add_assoc]
        ext a b; simp [Matrix.single_apply]; split_ifs <;> ring
      have h0 := hdiag (u * g * u⁻¹) (hKSL_norm.conj_mem g hg u) i j hij; rw [hu_inv] at h0
      have h1 : (Matrix.single i j (1 : ℝ) * g.1) i j = g.1 j j := by
        rw [Matrix.mul_apply]; simp [Matrix.single_apply]
      have h2 : (g.1 * Matrix.single i j (-1 : ℝ)) i j = -g.1 i i := by
        rw [Matrix.mul_apply]; simp [Matrix.single_apply]
      have h3 : (Matrix.single i j (1 : ℝ) * g.1 * Matrix.single i j (-1 : ℝ)) i j = 0 := by
        rw [Matrix.mul_apply]
        simp [Matrix.single_apply, Matrix.mul_apply, hdiag g hg j i (Ne.symm hij)]
      change ((1 + Matrix.single i j (1 : ℝ)) * g.1 *
        (1 + Matrix.single i j (-1 : ℝ))) i j = 0 at h0
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.add_apply, h1, h2, h3,
        hdiag g hg i j hij] at h0
      linarith
  have hsub : (KSL : Set SL(n, ℝ)) ⊆
      Subtype.val ⁻¹' ({(1 : Matrix (Fin n) (Fin n) ℝ), -1} : Set _) := fun g hg ↦ by
    let i₀ : Fin n := ⟨0, by omega⟩; let c : ℝ := g.1 i₀ i₀
    have hg_eq : g.1 = c • (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [c, hscalar g hg i i₀]
      · simp [hij, hdiag g hg i j hij]
    have hc_pow : c ^ n = 1 := by
      have hd := g.2; rwa [hg_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
    have habs : |c| = 1 := pow_left_inj₀ (abs_nonneg c) zero_le_one (by omega : n ≠ 0) |>.mp <| by
      rw [← abs_pow, hc_pow, abs_one, one_pow]
    rcases (abs_eq zero_le_one).mp habs with hc1 | hcm1
    · exact Or.inl (by simpa [hc1] using hg_eq)
    · exact Or.inr (by simpa [hcm1] using hg_eq)
  exact ((Set.toFinite ({(1 : Matrix (Fin n) (Fin n) ℝ), -1} : Set _)).preimage
    Subtype.val_injective.injOn).subset hsub

private theorem borel_zariskiDensity_slComplex_lattice {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure SL(N, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup SL(N, ℝ)} (hΓ : Γ.IsMeasureLattice μ) :
    IsZariskiDenseInGL
      ((fun γ : SL(N, ℝ) ↦ realToComplexGL N γ.toGL) '' (Γ : Set SL(N, ℝ)))
      (slComplexGLSubgroup N) := by
  let G := realPointsIdentityComponent (slComplexGLSubgroup N)
  have hG_eq : G = slToGLRange N := realPointsIdentityComponent_slComplexGLSubgroup N
  have hto_mem (g : SL(N, ℝ)) : g.toGL ∈ G := by
    rw [hG_eq, slToGLRange_def]
    exact ⟨g, rfl⟩
  have hinv_det (u : G) : u.1.1.det = 1 := by
    have hu : u.1 ∈ slToGLRange N := by simpa [hG_eq] using u.2
    rw [slToGLRange_def] at hu
    obtain ⟨g, hg⟩ := hu
    rw [← hg]; exact g.2
  let eHom : SL(N, ℝ) ≃ₜ G :=
    { toFun := fun g ↦ ⟨g.toGL, hto_mem g⟩
      invFun := fun u ↦ ⟨u.1.1, hinv_det u⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      continuous_toFun := Matrix.SpecialLinearGroup.continuous_toGL.subtype_mk hto_mem
      continuous_invFun :=
        (Units.continuous_val.comp continuous_subtype_val).subtype_mk hinv_det }
  have he_mul (a b : SL(N, ℝ)) : eHom (a * b) = eHom a * eHom b :=
    Subtype.ext (Units.ext rfl)
  let eMul : SL(N, ℝ) ≃* G :=
    { toEquiv := eHom.toEquiv, map_mul' := he_mul }
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μG : Measure G := Measure.map eHom μ
  have _ : μG.IsMulLeftInvariant := ⟨fun g ↦ by
    let a := eHom.symm g
    have hcomp : (g * · : G → G) ∘ eHom = eHom ∘ (a * · : SL(N, ℝ) → SL(N, ℝ)) := funext fun x ↦ by
      change g * eHom x = eHom (eHom.symm g * x)
      rw [he_mul, Homeomorph.apply_symm_apply]
    change Measure.map (g * ·) (Measure.map eHom μ) = Measure.map eHom μ
    rw [Measure.map_map (continuous_const_mul g).measurable eHom.continuous.measurable, hcomp,
      ← Measure.map_map eHom.continuous.measurable (continuous_const_mul a).measurable,
      MeasureTheory.map_mul_left_eq_self]⟩
  have _ : μG.IsOpenPosMeasure := ⟨fun U hU hUne ↦ by
    rw [Measure.map_apply eHom.continuous.measurable hU.measurableSet]
    obtain ⟨y, hy⟩ := hUne
    exact (hU.preimage eHom.continuous).measure_ne_zero μ ⟨eHom.symm y, by simpa using hy⟩⟩
  have _ : IsFiniteMeasureOnCompacts μG := ⟨fun K hK ↦ by
    have hK_cl : IsClosed K := hK.isClosed
    rw [Measure.map_apply eHom.continuous.measurable hK_cl.measurableSet]
    have hpre : IsCompact (eHom ⁻¹' K) := eHom.isCompact_preimage.mpr hK
    exact hpre.measure_lt_top⟩
  have _ : μG.IsHaarMeasure := ⟨⟩
  have hmap_apply (S : Set G) : μG S = μ (eHom ⁻¹' S) :=
    eHom.toMeasurableEquiv.measurableEmbedding.map_apply μ S
  have _ : μG.OuterRegular := ⟨fun A hA r hAr ↦ by
    rw [hmap_apply] at hAr
    obtain ⟨U, hAU, hUopen, hUr⟩ := Set.exists_isOpen_lt_of_lt (eHom ⁻¹' A) r hAr
    refine ⟨eHom '' U, ?_, eHom.isOpenMap U hUopen, ?_⟩
    · intro y hy
      exact ⟨eHom.symm y, hAU (by simpa using hy), eHom.apply_symm_apply y⟩
    · rwa [hmap_apply, eHom.injective.preimage_image]⟩
  have _ : μG.Regular :=
    { innerRegular := fun U hU r hr ↦ by
        rw [hmap_apply] at hr
        obtain ⟨K, hKU, hKc, hrK⟩ :=
          Measure.Regular.innerRegular (μ := μ) (hU.preimage eHom.continuous) r hr
        refine ⟨eHom '' K, ?_, hKc.image eHom.continuous, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; exact hKU hx
        · rwa [hmap_apply, eHom.injective.preimage_image] }
  let ΓG : Subgroup G := Γ.map eMul.toMonoidHom
  have hΓG : ΓG.IsMeasureLattice μG := by
    rw [Subgroup.isMeasureLattice_iff]
    have hdisc : DiscreteTopology ΓG := by
      have hdiscΓ : DiscreteTopology Γ := hΓ.discreteTopology
      refine discreteTopology_iff_isOpen_singleton.mpr fun ⟨y, hy⟩ ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hy
      have hxopen : IsOpen ({(⟨x, hx⟩ : Γ)} : Set Γ) := isOpen_discrete _
      rw [isOpen_induced_iff] at hxopen
      obtain ⟨U, hUopen, hUeq⟩ := hxopen
      refine isOpen_induced_iff.mpr ⟨eHom '' U, eHom.isOpenMap U hUopen, ext fun ⟨z, hz⟩ ↦ ?_⟩
      simp only [mem_preimage, mem_image, mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, huU, huz⟩
        obtain ⟨w, hw, rfl⟩ := hz
        have hwu : w = u := eHom.injective huz.symm
        subst hwu
        have hmem : (⟨w, hw⟩ : Γ) ∈ Subtype.val ⁻¹' U := huU
        rw [hUeq, mem_singleton_iff] at hmem
        exact Subtype.ext (congrArg eHom (congrArg Subtype.val hmem))
      · intro h
        have hz_eq : z = eHom x := congrArg Subtype.val h
        refine ⟨x, ?_, hz_eq.symm⟩
        have hmem : (⟨x, hx⟩ : Γ) ∈ ({(⟨x, hx⟩ : Γ)} : Set Γ) := rfl
        rw [← hUeq] at hmem; exact hmem
    have hcountΓ : Countable Γ := hΓ.countable
    have hcount : Countable ΓG := by
      let f : Γ → ΓG := fun γ ↦ ⟨eMul γ.1, ⟨γ.1, γ.2, rfl⟩⟩
      exact Function.Surjective.countable (f := f) fun ⟨_, γ, hγ, rfl⟩ ↦ ⟨⟨γ, hγ⟩, rfl⟩
    obtain ⟨F, hF⟩ := hΓ.hasFundamentalDomain
    have hFG : IsFundamentalDomain ΓG (eHom '' F) μG := by
      have hpre : eHom.symm ⁻¹' F = eHom '' F := ext fun y ↦
        ⟨fun hy ↦ ⟨eHom.symm y, hy, eHom.apply_symm_apply y⟩,
         by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
      have hmp_symm : MeasurePreserving eHom.symm μG μ :=
        ⟨eHom.symm.continuous.measurable, by
          change Measure.map eHom.symm (Measure.map eHom μ) = μ
          rw [Measure.map_map eHom.symm.continuous.measurable eHom.continuous.measurable]
          convert Measure.map_id
          funext x; exact eHom.symm_apply_apply x⟩
      rw [← hpre]
      exact hF.preimage_of_equiv hmp_symm.quasiMeasurePreserving
        (show Function.Bijective (fun γ : Γ ↦ (⟨eMul γ.1, ⟨γ.1, γ.2, rfl⟩⟩ : ΓG)) from
          ⟨fun a b hab ↦ Subtype.ext (eMul.injective (congrArg Subtype.val hab)),
           fun ⟨_, γ, hγ, rfl⟩ ↦ ⟨⟨γ, hγ⟩, rfl⟩⟩)
        fun γ y ↦ by
          change eHom.symm (eMul γ.1 * y) = γ.1 * eHom.symm y
          simpa [eMul] using map_mul eMul.symm (eMul γ.1) y
    have hcov_eq : covolume ΓG G μG = covolume Γ SL(N, ℝ) μ := by
      rw [hFG.covolume_eq_volume μG, hF.covolume_eq_volume μ, hmap_apply,
        eHom.injective.preimage_image]
    exact ⟨hdisc, hcount, ⟨eHom '' F, hFG⟩, hcov_eq ▸ hΓ.covolume_ne_zero,
      hcov_eq ▸ hΓ.covolume_ne_top⟩
  have hss : LieAlgebra.IsSemisimple ℝ (glSubgroupLieSubalgebra G) := by
    rw [hG_eq]; exact isSemisimple_glSubgroupLieSubalgebra_sl_dmr N
  have hnc : ∀ K : Subgroup G, K.Normal → IsCompact (K : Set G) → (K : Set G).Finite := by
    intro K hKn hKc
    let KSL : Subgroup SL(N, ℝ) := K.comap eMul.toMonoidHom
    have hKSL_norm : KSL.Normal := ⟨fun a ha b ↦ by
      change eMul (b * a * b⁻¹) ∈ K
      rw [map_mul, map_mul, map_inv]
      exact hKn.conj_mem (eMul a) ha (eMul b)⟩
    have hKSL_comp : IsCompact (KSL : Set SL(N, ℝ)) := eHom.isCompact_preimage.mpr hKc
    have hfin := finite_of_normal_isCompact_sl_dmr hN KSL hKSL_norm hKSL_comp
    have himg : (K : Set G) = eHom '' (KSL : Set SL(N, ℝ)) := ext fun y ↦ by
      simp only [SetLike.mem_coe, mem_image, KSL, Subgroup.mem_comap]
      exact ⟨fun hy ↦ ⟨eHom.symm y, by simpa [eMul] using hy, eHom.apply_symm_apply y⟩,
        by rintro ⟨x, hx, rfl⟩; exact hx⟩
    rw [himg]
    exact hfin.image eHom
  have hres := borel_zariskiDensity (slComplexGLSubgroup N)
    (isRealAlgebraicGLSubgroup_slComplex N) (isConnected_slComplexGLSubgroup N) hss hnc hΓG
  have hset : ((fun γ : G ↦ realToComplexGL N γ.1) '' (ΓG : Set G)) =
      ((fun γ : SL(N, ℝ) ↦ realToComplexGL N γ.toGL) '' (Γ : Set SL(N, ℝ))) := ext fun g ↦ by
    simp only [mem_image, SetLike.mem_coe, ΓG, Subgroup.mem_map]
    exact ⟨by rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩; exact ⟨γ, hγ, rfl⟩,
      by rintro ⟨γ, hγ, rfl⟩; exact ⟨eMul γ, ⟨γ, hγ, rfl⟩, rfl⟩⟩
  rwa [hset] at hres

/-- **Borel's Zariski density theorem for `SL(N, ℝ)` lattices and `SL(N, ℤ)` in `SL(N, ℂ)`**:
for every `N ≥ 2`:
1. every measure lattice `Γ ≤ SL(N, ℝ)` is Zariski-dense in `SL(N, ℂ)`;
2. in particular, `SL(N, ℤ)` (`specialLinearIntSubgroup N`) is Zariski-dense in `SL(N, ℂ)`. -/
theorem borel_zariskiDensity_slComplex {N : ℕ} (hN : 2 ≤ N) :
    (∀ {μ : Measure SL(N, ℝ)} [μ.IsHaarMeasure] [μ.Regular] {Γ : Subgroup SL(N, ℝ)},
      Γ.IsMeasureLattice μ →
      IsZariskiDenseInGL
        ((fun γ : SL(N, ℝ) ↦ realToComplexGL N γ.toGL) '' (Γ : Set SL(N, ℝ)))
        (slComplexGLSubgroup N)) ∧
    IsZariskiDenseInGL
      ((fun γ : SL(N, ℝ) ↦ realToComplexGL N γ.toGL) ''
        (specialLinearIntSubgroup N : Set SL(N, ℝ)))
      (slComplexGLSubgroup N) := by
  refine ⟨fun {_} _ _ {_} hΓ ↦ borel_zariskiDensity_slComplex_lattice hN hΓ, ?_⟩
  obtain ⟨μSL, hHaar, hReg, hLat⟩ := borelHarishChandra_specialLinearIntLattice (by omega : 1 ≤ N)
  exact borel_zariskiDensity_slComplex_lattice hN hLat

end BorelSLComplex

end MautnerErgodicityHorocycleAndBorel

/-! ### 3. Base cases and hypothesis-sharpness counterexamples (standard Lean axioms) -/
section BaseCasesAndSharpness
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Base cases and sharpness counterexamples** proved purely under standard Lean axioms:
1. periodic closed horocycle orbit at `[1] ∈ SL(2, ℝ) ⧸ SL(2, ℤ)`;
2. cusp divergence of `diagonalEscapeFlow 2` to `cocompact`;
3. non-unipotence and failure of Ratner orbit-closure rigidity for `sl2GeodesicSubgroup`;
4. bounded proper geodesic orbit closure for `goldenSqrtTwoMatrix`;
5. Kronecker irrational rotation measure and orbit-closure rigidity on the circle;
6. Dani–Margulis constant base case vs. sharpness cusp witness;
7. failure of adjoint Zariski density for `⊥ ≤ GL (Fin 2) ℝ`. -/
theorem daniMargulis_ratner_base_and_sharpness :
    (sl2UpperHorocycle 1 • (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) =
      QuotientGroup.mk 1) ∧
    Tendsto (fun t : ℝ ↦ (QuotientGroup.mk (diagonalEscapeFlow 2 t) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2))
      atTop (cocompact (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) ∧
    (∀ t : ℝ, t ≠ 0 → ¬ IsAdUnipotent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (sl2Geodesic t).toGL) ∧
    ¬ IsAdUnipotentOneParamGenerated 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (sl2GeodesicSubgroup.map Matrix.SpecialLinearGroup.toGL) ∧
    ¬ IsRatnerOrbitClosureRigid TauCeti.Lie.integralSL2Subgroup sl2GeodesicSubgroup ∧
    closure (MulAction.orbit sl2GeodesicSubgroup
      (QuotientGroup.mk goldenSqrtTwoMatrix : UnitAreaTorusStratum)) ⊂ univ ∧
    (∀ α : ℝ, Irrational α →
      IsRatnerMeasureRigid QuotientGroup.intMulSubgroup
        (Subgroup.zpowers (Multiplicative.ofAdd α)) ∧
      IsRatnerOrbitClosureRigid QuotientGroup.intMulSubgroup
        (Subgroup.zpowers (Multiplicative.ofAdd α))) ∧
    (∀ (n : ℕ) (g : SL(n, ℝ)) (a b ε : ℝ),
      ε ≤ cosetMinkowskiSystole (QuotientGroup.mk g) →
      IsPolynomialSLMap 1 (fun _ : ℝ ↦ g) ∧
      volume.real {t : ℝ | t ∈ Icc a b ∧ cosetMinkowskiSystole (QuotientGroup.mk g) < ε} = 0) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (a b : ℝ), a ≤ b → ∀ (ε : ℝ), 0 < ε →
      ∃ g : SL(n, ℝ), IsPolynomialSLMap 1 (fun _ : ℝ ↦ g) ∧
      volume.real {t : ℝ | t ∈ Icc a b ∧
        cosetMinkowskiSystole (QuotientGroup.mk g) < ε} = b - a) ∧
    ¬ IsAdZariskiDense 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (⊥ : Subgroup (GL (Fin 2) ℝ)) :=
  ⟨sl2UpperHorocycle_one_smul_one_eq_one,
   tendsto_cocompact_diagonalEscapeFlow (by omega),
   fun _ ht ↦ not_isAdUnipotent_sl2Geodesic_toGL ht,
   not_isAdUnipotentOneParamGenerated_sl2Geodesic_toGL,
   not_isRatnerOrbitClosureRigid_sl2Geodesic,
   closure_orbit_sl2Geodesic_goldenSqrtTwo_ssubset_univ,
   fun _ hα ↦ ⟨isRatnerMeasureRigid_intMulSubgroup_kronecker hα,
     isRatnerOrbitClosureRigid_intMulSubgroup_kronecker hα⟩,
   fun _ g a b ε hε ↦ daniMargulis_nonDivergence_const g a b ε hε,
   fun _ hn a b hab _ hε ↦ daniMargulis_nonDivergence_sharpness_cusp hn a b hab hε,
   not_isAdZariskiDense_bot_gl2⟩

end BaseCasesAndSharpness

/-! ### 4. `@[megatheorem_corollary]`: Ratner measure, orbit-closure, and unipotent
equidistribution synthesis -/
section RatnerUnipotentSynthesis

/-- **Ratner unipotent equidistribution on `SL(n, ℝ) ⧸ SL(n, ℤ)`**:
for every `2 ≤ n`, every nilpotent `X ∈ sl(n, ℝ)` (`X ^ n = 0`), and every
`x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n`, there exist a closed connected subgroup
`L ≤ SL(n, ℝ)` containing the range of `slOneParamHom X` and a unique
`L`-invariant Borel probability measure `ν` supported on `L • x` such that
`closure (orbit) = L • x`, `ν` is ergodic for the one-parameter flow, and the Cesàro averages
`T⁻¹ ∫₀ᵀ ψ(slExp (t • X) • x) dt` converge to `∫ ψ dν` for every bounded continuous `ψ`. -/
@[megatheorem_corollary]
theorem slOneParamHom_equidistribution_specialLinearInt {n : ℕ} (hn : 2 ≤ n)
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ)
    (hpow : (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0)
    (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n) :
    ∃ (L : Subgroup SL(n, ℝ)) (ν : Measure (SL(n, ℝ) ⧸ specialLinearIntSubgroup n)),
      (slOneParamHom X).range ≤ L ∧
      IsClosed (L : Set SL(n, ℝ)) ∧ IsConnected (L : Set SL(n, ℝ)) ∧
      closure (MulAction.orbit (slOneParamHom X).range x) = MulAction.orbit L x ∧
      IsProbabilityMeasure ν ∧
      SMulInvariantMeasure L (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ν ∧
      ErgodicSMul (slOneParamHom X).range
        (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ν ∧
      ν (MulAction.orbit L x)ᶜ = 0 ∧
      ν.support = MulAction.orbit L x ∧
      (∀ ν' : Measure (SL(n, ℝ) ⧸ specialLinearIntSubgroup n),
        IsProbabilityMeasure ν' →
        SMulInvariantMeasure L (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ν' →
        ν' (MulAction.orbit L x)ᶜ = 0 → ν' = ν) ∧
      ∀ ψ : BoundedContinuousFunction (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ℝ,
        Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (slExp (t • X) • x))
          atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  obtain ⟨μSL, hHaar, hReg, hLat⟩ := borelHarishChandra_specialLinearIntLattice (by omega : 1 ≤ n)
  have _ : SecondCountableTopology SL(n, ℝ) := secondCountable_sl_dmr n
  have _ : PolishSpace SL(n, ℝ) := polishSpace_sl_dmr n
  have _ : ConnectedSpace SL(n, ℝ) := connectedSpace_specialLinearGroup n
  have _ : SecondCountableTopology (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : BorelSpace (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) := CosetSpace.borelSpace
  have hres := ratner_unipotentEquidistribution (I := 𝓘(ℝ, slLieModel n)) hLat
    (slOneParamHom X) (continuous_slOneParamHom X)
    (fun t ↦ isAdUnipotent_slExp_of_pow_eq_zero hpow (Multiplicative.toAdd t)) x
  simpa only [slOneParamHom_apply, toAdd_ofAdd] using hres

/-- **Cohesive Ratner unipotent rigidity and Dani–Margulis non-divergence synthesis**:
1. connected-component Ratner measure classification for connected `Ad`-unipotent-generated
   subgroups;
2. Ratner orbit-closure rigidity with unique invariant measure;
3. Dani–Smillie `SL(2, ℝ)` horocycle dichotomy, Hedlund minimality, and Furstenberg unique
   ergodicity;
4. Margulis–Oppenheim theorem on indefinite irrational ternary quadratic forms (with the
   `x₀² + √2 x₁² - x₂²` witness);
5. nilpotent `SL(n, ℝ)` one-parameter equidistribution on `SL(n, ℝ) ⧸ SL(n, ℤ)` (`2 ≤ n`);
6. Dani–Margulis quantitative non-divergence for nilpotent one-parameter flows (`2 ≤ n`). -/
@[megatheorem_corollary]
theorem ratner_unipotent_synthesis.{uE, uH, uG, uE', uH', uG'} :
    (∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {G : Type uG} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
        [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [ConnectedSpace G]
        (Γ : Subgroup G) [DiscreteTopology Γ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (U : Subgroup G), IsConnected (U : Set G) → IsAdUnipotentGenerated I U →
        ∀ (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν],
      ∃ (L₀ : Subgroup G) (g : G),
        U ≤ L₀ ∧ IsClosed (L₀ : Set G) ∧ IsConnected (L₀ : Set G) ∧
        IsClosed (MulAction.orbit L₀ (QuotientGroup.mk g : G ⧸ Γ)) ∧
        SMulInvariantMeasure L₀ (G ⧸ Γ) ν ∧
        ν (MulAction.orbit L₀ (QuotientGroup.mk g : G ⧸ Γ))ᶜ = 0 ∧
        ν.support = MulAction.orbit L₀ (QuotientGroup.mk g : G ⧸ Γ)) ∧
    (∀ {E : Type uE'} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type uH'} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {G : Type uG'} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
        [ConnectedSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
        {Γ : Subgroup G}, Γ.IsMeasureLattice μ →
        ∀ [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
          {U : Subgroup G}, IsAdUnipotentOneParamGenerated I U → ∀ x : G ⧸ Γ,
      ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
        U ≤ L ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
        closure (MulAction.orbit U x) = MulAction.orbit L x ∧
        IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
        ν (MulAction.orbit L x)ᶜ = 0 ∧ ν.support = MulAction.orbit L x ∧
        ∀ ν' : Measure (G ⧸ Γ), IsProbabilityMeasure ν' → SMulInvariantMeasure L (G ⧸ Γ) ν' →
          ν' (MulAction.orbit L x)ᶜ = 0 → ν' = ν) ∧
    (∀ {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
        {Γ : Subgroup SL(2, ℝ)}, Γ.IsMeasureLattice μ →
        ∀ [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
          {m : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure m]
          [SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) m],
      (∀ (ν : Measure (SL(2, ℝ) ⧸ Γ)) [IsProbabilityMeasure ν]
          [ErgodicSMul sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν],
        ν = m ∨
          ∃ (x : SL(2, ℝ) ⧸ Γ) (t₀ : ℝ), 0 < t₀ ∧ sl2UpperHorocycle t₀ • x = x ∧
            IsClosed (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
            ν (MulAction.orbit sl2UpperHorocycleSubgroup x)ᶜ = 0 ∧
            ν.support = MulAction.orbit sl2UpperHorocycleSubgroup x ∧
            ∀ ν' : Measure (SL(2, ℝ) ⧸ Γ), IsProbabilityMeasure ν' →
              SMulInvariantMeasure sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν' →
              ν' (MulAction.orbit sl2UpperHorocycleSubgroup x)ᶜ = 0 → ν' = ν) ∧
      (∀ x : SL(2, ℝ) ⧸ Γ,
        (IsClosed (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
          ∃ t₀ : ℝ, 0 < t₀ ∧ sl2UpperHorocycle t₀ • x = x) ∨
        (Dense (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
          ∀ ψ : BoundedContinuousFunction (SL(2, ℝ) ⧸ Γ) ℝ,
            Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (sl2UpperHorocycle t • x))
              atTop (𝓝 (∫ y, ψ y ∂m)))) ∧
      (Γ.IsCocompactLattice →
        (∀ x : SL(2, ℝ) ⧸ Γ, Dense (MulAction.orbit sl2UpperHorocycleSubgroup x)) ∧
        (∀ (ν : Measure (SL(2, ℝ) ⧸ Γ)) [IsProbabilityMeasure ν]
          [SMulInvariantMeasure sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν], ν = m))) ∧
    ((∀ Q : QuadraticForm ℝ (Fin 3 → ℝ),
      (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft →
      (∃ u : Fin 3 → ℝ, 0 < Q u) →
      (∃ v : Fin 3 → ℝ, Q v < 0) →
      IsIrrationalQuadraticForm Q →
      Dense (Q '' {v : Fin 3 → ℝ | ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ v = fun i ↦ (z i : ℝ)})) ∧
      Dense (sqrtTwoDiagForm ''
        {v : Fin 3 → ℝ | ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ v = fun i ↦ (z i : ℝ)})) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ),
        (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0 →
        ∀ (x : SL(n, ℝ) ⧸ specialLinearIntSubgroup n),
      ∃ (L : Subgroup SL(n, ℝ)) (ν : Measure (SL(n, ℝ) ⧸ specialLinearIntSubgroup n)),
        (slOneParamHom X).range ≤ L ∧
        IsClosed (L : Set SL(n, ℝ)) ∧ IsConnected (L : Set SL(n, ℝ)) ∧
        closure (MulAction.orbit (slOneParamHom X).range x) = MulAction.orbit L x ∧
        IsProbabilityMeasure ν ∧
        SMulInvariantMeasure L (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ν ∧
        ErgodicSMul (slOneParamHom X).range
          (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ν ∧
        ν (MulAction.orbit L x)ᶜ = 0 ∧
        ν.support = MulAction.orbit L x ∧
        (∀ ν' : Measure (SL(n, ℝ) ⧸ specialLinearIntSubgroup n),
          IsProbabilityMeasure ν' →
          SMulInvariantMeasure L (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ν' →
          ν' (MulAction.orbit L x)ᶜ = 0 → ν' = ν) ∧
        ∀ ψ : BoundedContinuousFunction (SL(n, ℝ) ⧸ specialLinearIntSubgroup n) ℝ,
          Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (slExp (t • X) • x))
            atTop (𝓝 (∫ y, ψ y ∂ν))) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ),
        (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0 →
        ∀ (g : SL(n, ℝ)) (a b : ℝ), a < b → ∀ ρ ∈ Ioc (0 : ℝ) 1,
          (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n - 1 →
            ∀ v : Fin ℓ → (Fin n → ℤ), IsPrimitiveIntFrame v →
              ρ ≤ sSup ((fun t : ℝ ↦
                ‖slExteriorAction ℓ (slExp (t • X) * g) (intFrameWedge v)‖) '' Icc a b)) →
          ∀ ε ∈ Ioc (0 : ℝ) ρ,
            volume.real {t : ℝ | t ∈ Icc a b ∧
              cosetMinkowskiSystole (QuotientGroup.mk (slExp (t • X) * g)) < ε} ≤
              C * (ε / ρ) ^ α * (b - a)) :=
  ⟨fun Γ _ _ _ U hUc hU ν _ _ ↦ ratner_measureClassification_connected Γ U hUc hU ν,
   ratner_horocycle_and_oppenheim_corollaries.{uE', uH', uG'}.1,
   ratner_horocycle_and_oppenheim_corollaries.{0, 0, 0}.2.1,
   ratner_horocycle_and_oppenheim_corollaries.{0, 0, 0}.2.2,
   fun hn X hpow x ↦ slOneParamHom_equidistribution_specialLinearInt hn X hpow x,
   fun hn ↦ daniMargulis_nonDivergence_slExp hn⟩

end RatnerUnipotentSynthesis

end Dynamics
