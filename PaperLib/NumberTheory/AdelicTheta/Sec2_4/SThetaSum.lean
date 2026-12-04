module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.ModulatedDecay
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SchwartzBruhat
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import PaperLib.NumberTheory.AdelicTheta.Sec2_4.LatticeCounting
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Lattice

/-!
# The `S`-Unit Summation Operators `Φ_{F,S}(f)` and `Φ_{F,S,ω}(f)`

For a number field `F` and a finite set `S` of finite places of `F`, this file defines the
normalized Haar probability measure on `J_{F,S}¹`, the `S`-unit summation operator
`Φ_{F,S}(f)(g) = ∑_{u ∈ O_{F,S}ˣ} f(u g)` on `GL₁(𝔸_{F,S})` and `J_{F,S}`, and the
character-averaged operator `Φ_{F,S,ω}(f)` against any continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`,
together with absolute summability, continuity, polylogarithmic bounds, rapid decay at `+∞`,
and uniform global norm-power bounds.

## Main declarations

* `NumberField.AdelicTheta.SUnitDecay.sIdeleClassNormOneHaar`,
  `NumberField.AdelicTheta.SUnitDecay.sThetaSum`,
  `NumberField.AdelicTheta.SUnitDecay.sThetaSumClass`,
  `NumberField.AdelicTheta.SUnitDecay.sThetaSumCharClass`,
  `NumberField.AdelicTheta.SUnitDecay.sThetaSumChar`: normalized Haar measure on `J_{F,S}¹`,
  unaveraged `S`-unit theta sums, and character-averaged operators.
* `NumberField.AdelicTheta.SUnitDecay.summable_norm_sThetaSum`,
  `NumberField.AdelicTheta.SUnitDecay.continuous_sThetaSum`,
  `NumberField.AdelicTheta.SUnitDecay.continuous_sThetaSumClass`,
  `NumberField.AdelicTheta.SUnitDecay.integrable_sThetaSumClass_mul_inv_char`: convergence,
  continuity, and integrability.
* `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSum_le_polylog`,
  `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSum_rapid_decay`,
  `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSum_mul_rpow_half_le`,
  `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSumChar_mul_rpow_half_le`,
  `NumberField.AdelicTheta.SUnitDecay.exists_rpow_mul_log_weight_mul_norm_sThetaSum_le`:
  polylogarithmic, rapid-decay, global half-exponent, and weighted Sobolev bounds.
-/

public section
noncomputable section

open Filter Finset IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
open scoped Asymptotics NNReal Topology

namespace NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### Bridges between `sIdeleNormOne`, `sIdeleClassNormOne`, and `normOneSubgroup` -/

section NormOneBridges

/-- `sIdeleNormOne F S` coincides as a subgroup with `normOneSubgroup sIdeleNorm`. -/
theorem sIdeleNormOne_eq_normOneSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sIdeleNormOne F S = normOneSubgroup (sIdeleNorm (F := F) (S := S)) := by
  ext g
  simp

/-- `sIdeleClassNormOne F S` coincides as a subgroup with `normOneSubgroup sIdeleClassNorm`. -/
theorem sIdeleClassNormOne_eq_normOneSubgroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sIdeleClassNormOne F S = normOneSubgroup (sIdeleClassNorm (F := F) (S := S)) := by
  ext c
  simp

/-- The norm-one subgroup `normOneSubgroup sIdeleClassNorm` is compact. -/
instance compactSpace_normOneSubgroup_sIdeleClassNorm (S : Finset (HeightOneSpectrum (𝓞 F))) :
    CompactSpace (normOneSubgroup (sIdeleClassNorm (F := F) (S := S))) := by
  rw [← sIdeleClassNormOne_eq_normOneSubgroup (F := F) S]
  exact compactSpace_sIdeleClassNormOne S

variable (F) in
/-- The canonical normalized Borel probability Haar measure on the compact norm-one `S`-idele class
group `J_{F,S}¹ = sIdeleClassNormOne F S`. -/
def sIdeleClassNormOneHaar (S : Finset (HeightOneSpectrum (𝓞 F))) :
    @Measure (sIdeleClassNormOne F S) (borel (sIdeleClassNormOne F S)) :=
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  have _ : BorelSpace (sIdeleClassNormOne F S) := ⟨rfl⟩
  compactProbHaar (sIdeleClassNormOne F S)

/-- The normalized Borel probability Haar measure on `J_{F,S}¹` assigns mass `1` to `Set.univ`. -/
theorem sIdeleClassNormOneHaar_univ (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
    sIdeleClassNormOneHaar F S Set.univ = 1 := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  have _ : BorelSpace (sIdeleClassNormOne F S) := ⟨rfl⟩
  exact compactProbHaar_univ (sIdeleClassNormOne F S)

/-- The real total mass of `sIdeleClassNormOneHaar F S` is `1`. -/
theorem sIdeleClassNormOneHaar_real_univ (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
    (sIdeleClassNormOneHaar F S).real Set.univ = 1 := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  rw [Measure.real, sIdeleClassNormOneHaar_univ, ENNReal.toReal_one]

/-- The quotient map `GL₁(𝔸_{F,S}) → J_{F,S}` pushes `normZeroPlusFilter sIdeleNorm` forward into
`normZeroPlusFilter sIdeleClassNorm`. -/
theorem tendsto_quotientMk_normZeroPlusFilter (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Tendsto (QuotientGroup.mk : SIdeleGroup F S → SIdeleClassGroup F S)
      (normZeroPlusFilter (sIdeleNorm (F := F) (S := S)))
      (normZeroPlusFilter (sIdeleClassNorm (F := F) (S := S))) := by
  rw [normZeroPlusFilter_def, normZeroPlusFilter_def, tendsto_comap_iff]
  simpa only [Function.comp_def, sIdeleClassNorm_mk] using tendsto_comap

end NormOneBridges

/-! ### Coordinate-to-lattice reduction for `S`-unit sums -/

section LatticeBridge

private lemma log_completionNormalizedAbsValue_sUnit_mul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (g : SIdeleGroup F S) :
    Real.log (completionNormalizedAbsValue w
        (((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S).1 w)) =
      (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) -
        (-(w.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖) := by
  have hu_pos : 0 < w ((u : Fˣ) : F) := InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
  have hg_pos : 0 < ‖(sIdeleInfiniteCoord w g : w.Completion)‖ :=
    norm_pos_iff.mpr (sIdeleInfiniteCoord w g).ne_zero
  have hcoord :
      ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S).1 w =
        (sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion) *
          (sIdeleInfiniteCoord w g : w.Completion) := by
    rw [← coe_sIdeleInfiniteCoord, map_mul, Units.val_mul]
  rw [hcoord, completionNormalizedAbsValue_apply, norm_mul,
    norm_sIdeleInfiniteCoord_sUnitEmbedding, Real.log_pow,
    Real.log_mul hu_pos.ne' hg_pos.ne']
  ring

private lemma maxArchLogExcess_eq_sup_sUnit_mul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (g : SIdeleGroup F S) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    max 0 (Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace F ↦
      Real.log (completionNormalizedAbsValue w
        (((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S).1 w)))) =
      maxArchLogExcess (fun w : InfinitePlace F ↦
        -(w.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖) u := by
  rw [maxArchLogExcess_def]
  congr 1
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun w _ ↦ ?_
  exact log_completionNormalizedAbsValue_sUnit_mul w u g

/-- Master lattice-summation bound for the absolute `S`-unit series of any `f ∈ 𝒮(𝔸_{F,S})` at any
archimedean decay rate `α > 0`. -/
private theorem exists_tsum_norm_sUnit_master_bounds {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {α : ℝ} (hα : 0 < α) :
    ∃ (C : ℝ) (c : ℝ), 0 ≤ C ∧
      ∀ g : SIdeleGroup F S,
        let a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ := fun u ↦
          ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖
        let D : ℝ := c - Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)
        Summable a ∧
          (∑' u, a u ≤ C * (1 + max 0 D) ^ (NumberField.Units.rank F + #S)) ∧
          (D ≤ 0 →
            ∑' u, a u ≤ C * Real.exp ((α / (2 * (Fintype.card (InfinitePlace F) : ℝ))) * D)) := by
  obtain ⟨B, _, hB_supp⟩ := exists_finite_support_bound f
  obtain ⟨K, hK_nonneg, hK_decay⟩ := exists_exp_arch_decay_bound f hα
  obtain ⟨C₀, hC₀_nonneg, hmaster⟩ := exists_tsum_sUnit_exp_decay_bounds (F := F) S hα
  refine ⟨C₀ * K, ∑ v : S, Real.log (B v), mul_nonneg hC₀_nonneg hK_nonneg, fun g ↦ ?_⟩
  let L_inf : InfinitePlace F → ℝ := fun w ↦
    -(w.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖
  let U_fin : S → ℝ := fun v ↦
    Real.log (B v) - Real.log ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖
  let a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ := fun u ↦
    ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖
  have hD_eq :
      (∑ w : InfinitePlace F, L_inf w) + (∑ v : S, U_fin v) =
        (∑ v : S, Real.log (B v)) - Real.log ((sIdeleNorm g : ℝ≥0) : ℝ) := by
    rw [log_sIdeleNorm g]
    simp only [L_inf, U_fin, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  have hsupp : ∀ u, a u ≠ 0 → ∀ v : S,
      Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ U_fin v := by
    intro u hu v
    have hf_ne : sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S) ≠ 0 :=
      norm_ne_zero_iff.mp hu
    have hle := hB_supp ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S) hf_ne v
    have hcoord :
        ‖((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S).2 v‖ =
          FinitePlace.mk v.1 ((u : Fˣ) : F) * ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ := by
      rw [← coe_sIdeleFiniteCoord, map_mul, Units.val_mul, norm_mul,
        norm_sIdeleFiniteCoord_sUnitEmbedding]
    rw [hcoord] at hle
    have hu_pos : 0 < FinitePlace.mk v.1 ((u : Fˣ) : F) :=
      FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
    have hg_pos : 0 < ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ :=
      norm_pos_iff.mpr (sIdeleFiniteCoord v g).ne_zero
    have hlog := Real.log_le_log (mul_pos hu_pos hg_pos) hle
    rw [Real.log_mul hu_pos.ne' hg_pos.ne'] at hlog
    simp only [U_fin]
    linarith
  have hdecay : ∀ u, a u ≤ K * Real.exp (-α * maxArchLogExcess L_inf u) := by
    intro u
    have h := hK_decay ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)
    rwa [maxArchLogExcess_eq_sup_sUnit_mul g u] at h
  have hres := hmaster L_inf U_fin K a hK_nonneg (fun _ ↦ norm_nonneg _) hsupp hdecay
  simpa only [hD_eq] using hres

end LatticeBridge

/-! ### The `S`-unit summation operator `Φ_{F,S}(f)` on `GL₁(𝔸_{F,S})` and `J_{F,S}` -/

section SThetaSum

/-- The `S`-unit summation operator `Φ_{F,S}(f)(g) = ∑_{u ∈ O_{F,S}ˣ} f(u g)` for
`f ∈ 𝒮(𝔸_{F,S})` and `g ∈ GL₁(𝔸_{F,S})`. -/
def sThetaSum {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (g : SIdeleGroup F S) : ℂ :=
  ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
    sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)

/-- Definitional expansion of `sThetaSum`. -/
theorem sThetaSum_def {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    sThetaSum f g = ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S) := by
  rfl

/-- The `S`-unit summation defining `Φ_{F,S}(f)(g)` is absolutely summable. -/
theorem summable_norm_sThetaSum {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    Summable (fun u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖) := by
  obtain ⟨_, _, _, h⟩ := exists_tsum_norm_sUnit_master_bounds f zero_lt_one
  exact (h g).1

/-- The `S`-unit summation defining `Φ_{F,S}(f)(g)` is summable in `ℂ`. -/
theorem summable_sThetaSum {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    Summable (fun u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)) :=
  (summable_norm_sThetaSum f g).of_norm

@[simp]
theorem sThetaSum_zero {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SIdeleGroup F S) :
    sThetaSum (0 : SSchwartzSpace F S) g = 0 := by
  simp [sThetaSum_def]

@[simp]
theorem sThetaSum_add {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f₁ f₂ : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    sThetaSum (f₁ + f₂) g = sThetaSum f₁ g + sThetaSum f₂ g := by
  simp only [sThetaSum_def, sSchwartzEval_add]
  exact (summable_sThetaSum f₁ g).tsum_add (summable_sThetaSum f₂ g)

@[simp]
theorem sThetaSum_smul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (c : ℂ) (f : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    sThetaSum (c • f) g = c * sThetaSum f g := by
  simp only [sThetaSum_def, sSchwartzEval_smul, tsum_mul_left]

@[simp]
theorem sThetaSum_neg {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    sThetaSum (-f) g = -sThetaSum f g := by
  simp only [sThetaSum_def, sSchwartzEval_neg, tsum_neg]

@[simp]
theorem sThetaSum_sub {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f₁ f₂ : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    sThetaSum (f₁ - f₂) g = sThetaSum f₁ g - sThetaSum f₂ g := by
  simp only [sThetaSum_def, sSchwartzEval_sub]
  exact (summable_sThetaSum f₁ g).tsum_sub (summable_sThetaSum f₂ g)

/-- `Φ_{F,S}(f)` is invariant under left multiplication by embedded `S`-units. -/
@[simp]
theorem sThetaSum_sUnit_mul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (g : SIdeleGroup F S) :
    sThetaSum f (sUnitEmbedding u * g) = sThetaSum f g := by
  rw [sThetaSum_def, sThetaSum_def]
  have heq : (fun u' : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
        sSchwartzEval f ((sUnitEmbedding u' * (sUnitEmbedding u * g) : SIdeleGroup F S) :
          SAdeleRing F S)) =
      fun u' ↦ sSchwartzEval f
        ((sUnitEmbedding (Equiv.mulRight u u') * g : SIdeleGroup F S) : SAdeleRing F S) := by
    funext u'
    change sSchwartzEval f ((sUnitEmbedding u' * (sUnitEmbedding u * g) : SIdeleGroup F S) :
        SAdeleRing F S) =
      sSchwartzEval f ((sUnitEmbedding (u' * u) * g : SIdeleGroup F S) : SAdeleRing F S)
    rw [map_mul, mul_assoc]
  rw [heq]
  exact (Equiv.mulRight u).tsum_eq
    (fun u' ↦ sSchwartzEval f ((sUnitEmbedding u' * g : SIdeleGroup F S) : SAdeleRing F S))

/-- `Φ_{F,S}(f)` is invariant under right multiplication by embedded `S`-units. -/
@[simp]
theorem sThetaSum_mul_sUnit {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (g : SIdeleGroup F S)
    (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sThetaSum f (g * sUnitEmbedding u) = sThetaSum f g := by
  rw [mul_comm, sThetaSum_sUnit_mul]

/-- The `S`-unit summation operator `Φ_{F,S}(f)` is continuous on `GL₁(𝔸_{F,S})`. -/
@[continuity, fun_prop]
theorem continuous_sThetaSum {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    Continuous (sThetaSum f) := by
  obtain ⟨B, _, hB_supp⟩ := exists_finite_support_bound f
  obtain ⟨K, hK_nonneg, hK_decay⟩ := exists_exp_arch_decay_bound f zero_lt_one
  obtain ⟨_, _, hmaster⟩ := exists_tsum_sUnit_exp_decay_bounds (F := F) S zero_lt_one
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  let U : Set (SIdeleGroup F S) :=
    (⋂ w : InfinitePlace F,
      {g : SIdeleGroup F S |
        ‖(sIdeleInfiniteCoord w g₀ : w.Completion)‖ / 2 <
          ‖(sIdeleInfiniteCoord w g : w.Completion)‖}) ∩
    (⋂ v : S,
      {g : SIdeleGroup F S |
        ‖(sIdeleFiniteCoord v g₀ : v.1.adicCompletion F)‖ / 2 <
          ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖})
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · refine isOpen_iInter_of_finite fun w ↦ isOpen_lt continuous_const ?_
      exact continuous_norm.comp (Units.continuous_val.comp (continuous_sIdeleInfiniteCoord w))
    · refine isOpen_iInter_of_finite fun v ↦ isOpen_lt continuous_const ?_
      exact continuous_norm.comp (Units.continuous_val.comp (continuous_sIdeleFiniteCoord v))
  have hg₀_mem : g₀ ∈ U := by
    refine ⟨Set.mem_iInter.mpr fun w ↦ ?_, Set.mem_iInter.mpr fun v ↦ ?_⟩
    · exact half_lt_self (norm_pos_iff.mpr (sIdeleInfiniteCoord w g₀).ne_zero)
    · exact half_lt_self (norm_pos_iff.mpr (sIdeleFiniteCoord v g₀).ne_zero)
  let L_inf₀ : InfinitePlace F → ℝ := fun w ↦
    -(w.mult : ℝ) * Real.log (‖(sIdeleInfiniteCoord w g₀ : w.Completion)‖ / 2)
  let U_fin₀ : S → ℝ := fun v ↦
    Real.log (B v) - Real.log (‖(sIdeleFiniteCoord v g₀ : v.1.adicCompletion F)‖ / 2)
  let M : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ := fun u ↦
    if ∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ U_fin₀ v then
      K * Real.exp (-1 * maxArchLogExcess L_inf₀ u)
    else 0
  have hM_summ : Summable M := by
    have hM_nonneg : ∀ u, 0 ≤ M u := fun u ↦ by
      dsimp only [M]
      split_ifs <;> positivity
    have hM_supp : ∀ u, M u ≠ 0 → ∀ v : S,
        Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ U_fin₀ v := by
      intro u hu
      by_contra hnot
      exact hu (by simp only [M, hnot, ↓reduceIte])
    have hM_decay : ∀ u, M u ≤ K * Real.exp (-1 * maxArchLogExcess L_inf₀ u) := by
      intro u
      dsimp only [M]
      split_ifs
      · exact le_rfl
      · positivity
    exact (hmaster L_inf₀ U_fin₀ K M hK_nonneg hM_nonneg hM_supp hM_decay).1
  have hterm_cont : ∀ u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      ContinuousOn (fun g : SIdeleGroup F S ↦
        sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)) U := by
    intro u
    exact ((continuous_sSchwartzEval f).comp
      (Units.continuous_val.comp (continuous_const.mul continuous_id))).continuousOn
  have hdom : ∀ (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S),
      g ∈ U →
        ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖ ≤ M u := by
    intro u g hg
    by_cases hval : sSchwartzEval f
        ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S) = 0
    · rw [hval, norm_zero]
      dsimp only [M]
      split_ifs <;> positivity
    · have hfin_cond : ∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ U_fin₀ v := by
        intro v
        have hle := hB_supp ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S) hval v
        have hcoord :
            ‖((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S).2 v‖ =
              FinitePlace.mk v.1 ((u : Fˣ) : F) *
                ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ := by
          rw [← coe_sIdeleFiniteCoord, map_mul, Units.val_mul, norm_mul,
            norm_sIdeleFiniteCoord_sUnitEmbedding]
        rw [hcoord] at hle
        have hu_pos : 0 < FinitePlace.mk v.1 ((u : Fˣ) : F) :=
          FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
        have hg₀_half_pos : 0 < ‖(sIdeleFiniteCoord v g₀ : v.1.adicCompletion F)‖ / 2 :=
          half_pos (norm_pos_iff.mpr (sIdeleFiniteCoord v g₀).ne_zero)
        have hgv_gt : ‖(sIdeleFiniteCoord v g₀ : v.1.adicCompletion F)‖ / 2 <
            ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ :=
          Set.mem_iInter.mp hg.2 v
        have hprod_le :
            FinitePlace.mk v.1 ((u : Fˣ) : F) *
              (‖(sIdeleFiniteCoord v g₀ : v.1.adicCompletion F)‖ / 2) ≤ B v :=
          (mul_le_mul_of_nonneg_left hgv_gt.le hu_pos.le).trans hle
        have hlog := Real.log_le_log (mul_pos hu_pos hg₀_half_pos) hprod_le
        rw [Real.log_mul hu_pos.ne' hg₀_half_pos.ne'] at hlog
        simp only [U_fin₀]
        linarith
      have hM_eq : M u = K * Real.exp (-1 * maxArchLogExcess L_inf₀ u) := by
        dsimp only [M]
        exact ite_eq_left hfin_cond
      rw [hM_eq]
      refine (hK_decay ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)).trans ?_
      rw [maxArchLogExcess_eq_sup_sUnit_mul g u]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK_nonneg
      have hexcess_le : maxArchLogExcess L_inf₀ u ≤
          maxArchLogExcess (fun w : InfinitePlace F ↦
            -(w.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖) u := by
        rw [maxArchLogExcess_def, maxArchLogExcess_def]
        refine max_le_max_left 0 ?_
        refine Finset.sup'_le _ _ fun w _ ↦ ?_
        refine le_trans ?_ (Finset.le_sup' (f := fun w' : InfinitePlace F ↦
          (w'.mult : ℝ) * Real.log (w' ((u : Fˣ) : F)) -
            (-(w'.mult : ℝ) * Real.log ‖(sIdeleInfiniteCoord w' g : w'.Completion)‖))
          (Finset.mem_univ w))
        have hg₀_half_pos : 0 < ‖(sIdeleInfiniteCoord w g₀ : w.Completion)‖ / 2 :=
          half_pos (norm_pos_iff.mpr (sIdeleInfiniteCoord w g₀).ne_zero)
        have hgw_gt : ‖(sIdeleInfiniteCoord w g₀ : w.Completion)‖ / 2 <
            ‖(sIdeleInfiniteCoord w g : w.Completion)‖ :=
          Set.mem_iInter.mp hg.1 w
        have hlog_le : Real.log (‖(sIdeleInfiniteCoord w g₀ : w.Completion)‖ / 2) ≤
            Real.log ‖(sIdeleInfiniteCoord w g : w.Completion)‖ :=
          Real.log_le_log hg₀_half_pos hgw_gt.le
        have hmult_nonneg : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
        simp only [L_inf₀]
        nlinarith
      linarith
  have hcontOn : ContinuousOn (sThetaSum f) U :=
    continuousOn_tsum hterm_cont hM_summ hdom
  exact hcontOn.continuousAt (hU_open.mem_nhds hg₀_mem)

/-- The `S`-unit summation operator descended to the `S`-idele class group
`J_{F,S} = GL₁(𝔸_{F,S}) / O_{F,S}ˣ`. -/
def sThetaSumClass {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) : SIdeleClassGroup F S → ℂ :=
  Quotient.lift (sThetaSum f) fun g₁ g₂ hrel ↦ by
    obtain ⟨u, hu⟩ := mem_sUnitSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp hrel)
    have hmul : g₂ = g₁ * sUnitEmbedding u := by
      rw [hu, mul_inv_cancel_left]
    rw [hmul, sThetaSum_mul_sUnit]

@[simp]
theorem sThetaSumClass_mk {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (g : SIdeleGroup F S) :
    sThetaSumClass f (g : SIdeleClassGroup F S) = sThetaSum f g := by
  rfl

@[simp]
theorem sThetaSumClass_zero {S : Finset (HeightOneSpectrum (𝓞 F))} (c : SIdeleClassGroup F S) :
    sThetaSumClass (0 : SSchwartzSpace F S) c = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact sThetaSum_zero g

@[simp]
theorem sThetaSumClass_add {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f₁ f₂ : SSchwartzSpace F S) (c : SIdeleClassGroup F S) :
    sThetaSumClass (f₁ + f₂) c = sThetaSumClass f₁ c + sThetaSumClass f₂ c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact sThetaSum_add f₁ f₂ g

@[simp]
theorem sThetaSumClass_smul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (a : ℂ) (f : SSchwartzSpace F S) (c : SIdeleClassGroup F S) :
    sThetaSumClass (a • f) c = a * sThetaSumClass f c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact sThetaSum_smul a f g

@[simp]
theorem sThetaSumClass_neg {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (c : SIdeleClassGroup F S) :
    sThetaSumClass (-f) c = -sThetaSumClass f c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact sThetaSum_neg f g

@[simp]
theorem sThetaSumClass_sub {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f₁ f₂ : SSchwartzSpace F S) (c : SIdeleClassGroup F S) :
    sThetaSumClass (f₁ - f₂) c = sThetaSumClass f₁ c - sThetaSumClass f₂ c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact sThetaSum_sub f₁ f₂ g

/-- The descended `S`-unit summation operator `Φ_{F,S}(f)` is continuous on `J_{F,S}`. -/
@[continuity, fun_prop]
theorem continuous_sThetaSumClass {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    Continuous (sThetaSumClass f) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_sThetaSum f)

end SThetaSum

/-! ### Character-averaged operator `Φ_{F,S,ω}(f)` over compact `J_{F,S}¹` -/

section SThetaSumChar

/-- The character-averaged `S`-unit summation operator `Φ_{F,S,ω}(f)` on `J_{F,S}`, defined by
integrating `Φ_{F,S}(f)(c * h) * (ω h)⁻¹` over the compact norm-one `S`-idele class group
`J_{F,S}¹` with respect to its normalized Borel probability Haar measure. -/
@[expose] def sThetaSumCharClass {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (c : SIdeleClassGroup F S) : ℂ :=
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  ∫ h : sIdeleClassNormOne F S,
    sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω h : ℂ)⁻¹)
      ∂(sIdeleClassNormOneHaar F S)

/-- The character-averaged `S`-unit summation operator `Φ_{F,S,ω}(f)` lifted to `GL₁(𝔸_{F,S})`. -/
def sThetaSumChar {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (g : SIdeleGroup F S) : ℂ :=
  sThetaSumCharClass f ω (g : SIdeleClassGroup F S)

/-- Definitional expansion of `sThetaSumCharClass`. -/
theorem sThetaSumCharClass_def {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (c : SIdeleClassGroup F S) :
    let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
    sThetaSumCharClass f ω c =
      ∫ h : sIdeleClassNormOne F S,
        sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω h : ℂ)⁻¹)
          ∂(sIdeleClassNormOneHaar F S) :=
  rfl

/-- Definitional expansion of `sThetaSumChar`. -/
theorem sThetaSumChar_eq_sThetaSumCharClass {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (g : SIdeleGroup F S) :
    sThetaSumChar f ω g = sThetaSumCharClass f ω (g : SIdeleClassGroup F S) := by
  rfl

/-- The character-twisted integrand `h ↦ Φ_{F,S}(f)(c * h) * (ω h)⁻¹` is continuous on `J_{F,S}¹`
and Bochner integrable with respect to the normalized Haar probability measure. -/
theorem integrable_sThetaSumClass_mul_inv_char {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (c : SIdeleClassGroup F S) :
    let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
    Integrable
      (fun h : sIdeleClassNormOne F S ↦
        sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω h : ℂ)⁻¹))
      (sIdeleClassNormOneHaar F S) := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  have _ : BorelSpace (sIdeleClassNormOne F S) := ⟨rfl⟩
  have _ : IsProbabilityMeasure (sIdeleClassNormOneHaar F S) :=
    ⟨sIdeleClassNormOneHaar_univ S⟩
  have hcont : Continuous (fun h : sIdeleClassNormOne F S ↦
      sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω h : ℂ)⁻¹)) :=
    ((continuous_sThetaSumClass f).comp (continuous_const.mul continuous_subtype_val)).mul
      (Continuous.inv₀ (Units.continuous_val.comp ω.continuous) fun h ↦ Units.ne_zero (ω h))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[simp]
theorem sThetaSumCharClass_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (c : SIdeleClassGroup F S) :
    sThetaSumCharClass (0 : SSchwartzSpace F S) ω c = 0 := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  simp [sThetaSumCharClass]

@[simp]
theorem sThetaSumCharClass_add {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f₁ f₂ : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (c : SIdeleClassGroup F S) :
    sThetaSumCharClass (f₁ + f₂) ω c =
      sThetaSumCharClass f₁ ω c + sThetaSumCharClass f₂ ω c := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  simp only [sThetaSumCharClass, sThetaSumClass_add, add_mul]
  exact integral_add (integrable_sThetaSumClass_mul_inv_char f₁ ω c)
    (integrable_sThetaSumClass_mul_inv_char f₂ ω c)

@[simp]
theorem sThetaSumCharClass_smul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (a : ℂ) (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (c : SIdeleClassGroup F S) :
    sThetaSumCharClass (a • f) ω c = a * sThetaSumCharClass f ω c := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  simp only [sThetaSumCharClass, sThetaSumClass_smul, mul_assoc]
  exact integral_const_mul a _

@[simp]
theorem sThetaSumChar_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (g : SIdeleGroup F S) :
    sThetaSumChar (0 : SSchwartzSpace F S) ω g = 0 :=
  sThetaSumCharClass_zero ω g

@[simp]
theorem sThetaSumChar_add {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f₁ f₂ : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (g : SIdeleGroup F S) :
    sThetaSumChar (f₁ + f₂) ω g = sThetaSumChar f₁ ω g + sThetaSumChar f₂ ω g :=
  sThetaSumCharClass_add f₁ f₂ ω g

@[simp]
theorem sThetaSumChar_smul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (a : ℂ) (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (g : SIdeleGroup F S) :
    sThetaSumChar (a • f) ω g = a * sThetaSumChar f ω g :=
  sThetaSumCharClass_smul a f ω g

/-- `Φ_{F,S,ω}(f)` is invariant under multiplication by `S`-units. -/
@[simp]
theorem sThetaSumChar_sUnit_mul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S) :
    sThetaSumChar f ω (sUnitEmbedding u * g) = sThetaSumChar f ω g := by
  rw [sThetaSumChar_eq_sThetaSumCharClass, sThetaSumChar_eq_sThetaSumCharClass]
  have hmk : ((sUnitEmbedding u * g : SIdeleGroup F S) : SIdeleClassGroup F S) =
      (g : SIdeleClassGroup F S) := by
    rw [QuotientGroup.eq, mem_sUnitSubgroup_iff]
    refine ⟨u⁻¹, ?_⟩
    simp [mul_comm]
  rw [hmk]

/-- `Φ_{F,S,ω}(f)` transforms by `ω` under multiplication by elements of `J_{F,S}¹`. -/
theorem sThetaSumCharClass_mul_normOne {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (c : SIdeleClassGroup F S) (h₀ : sIdeleClassNormOne F S) :
    sThetaSumCharClass f ω (c * (h₀ : SIdeleClassGroup F S)) =
      (ω h₀ : ℂ) * sThetaSumCharClass f ω c := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  have _ : BorelSpace (sIdeleClassNormOne F S) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (sIdeleClassNormOneHaar F S) :=
    isHaarMeasure_compactProbHaar (sIdeleClassNormOne F S)
  change ∫ h : sIdeleClassNormOne F S,
      sThetaSumClass f (c * (h₀ : SIdeleClassGroup F S) * (h : SIdeleClassGroup F S)) *
        ((ω h : ℂ)⁻¹) ∂(sIdeleClassNormOneHaar F S) =
    (ω h₀ : ℂ) * ∫ h : sIdeleClassNormOne F S,
      sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω h : ℂ)⁻¹)
        ∂(sIdeleClassNormOneHaar F S)
  have hshift := integral_mul_left_eq_self (μ := sIdeleClassNormOneHaar F S)
    (fun h : sIdeleClassNormOne F S ↦
      sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω h : ℂ)⁻¹)) h₀
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hω : ((ω (h₀ * h) : ℂ)⁻¹) = (ω h₀ : ℂ)⁻¹ * (ω h : ℂ)⁻¹ := by
    rw [map_mul, Units.val_mul, mul_inv]
  have hne : (ω h₀ : ℂ) ≠ 0 := Units.ne_zero (ω h₀)
  rw [Subgroup.coe_mul, ← mul_assoc c, hω]
  calc sThetaSumClass f (c * (h₀ : SIdeleClassGroup F S) * (h : SIdeleClassGroup F S)) *
        (ω h : ℂ)⁻¹
      = ((ω h₀ : ℂ) * (ω h₀ : ℂ)⁻¹) *
          (sThetaSumClass f (c * (h₀ : SIdeleClassGroup F S) * (h : SIdeleClassGroup F S)) *
            (ω h : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ hne, one_mul]
    _ = (ω h₀ : ℂ) *
          (sThetaSumClass f (c * (h₀ : SIdeleClassGroup F S) * (h : SIdeleClassGroup F S)) *
            ((ω h₀ : ℂ)⁻¹ * (ω h : ℂ)⁻¹)) := by ring

/-- Pointwise bound for `Φ_{F,S,ω}(f)` by integrating a uniform bound over compact `J_{F,S}¹`. -/
theorem norm_sThetaSumCharClass_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (c : SIdeleClassGroup F S) {B : ℝ}
    (hB : ∀ h : sIdeleClassNormOne F S,
      ‖sThetaSumClass f (c * (h : SIdeleClassGroup F S))‖ ≤ B) :
    ‖sThetaSumCharClass f ω c‖ ≤ B := by
  let _ : MeasurableSpace (sIdeleClassNormOne F S) := borel (sIdeleClassNormOne F S)
  have _ : IsProbabilityMeasure (sIdeleClassNormOneHaar F S) :=
    ⟨sIdeleClassNormOneHaar_univ S⟩
  have hae : ∀ᵐ (h : sIdeleClassNormOne F S) ∂(sIdeleClassNormOneHaar F S),
      ‖sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω h : ℂ)⁻¹)‖ ≤ B :=
    Filter.Eventually.of_forall fun h ↦ by
      rw [norm_mul, norm_inv_continuousMonoidHom_eq_one_of_compactSpace ω h, mul_one]
      exact hB h
  have hle := norm_integral_le_of_norm_le_const (μ := sIdeleClassNormOneHaar F S) hae
  rw [sIdeleClassNormOneHaar_real_univ S, mul_one] at hle
  exact hle

/-- Identification of `sThetaSumCharClass` with the general modulated character average
`charTwistAvg` over `normOneSubgroup sIdeleClassNorm`. -/
theorem sThetaSumCharClass_eq_charTwistAvg {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (c : SIdeleClassGroup F S) :
    let e : normOneSubgroup (sIdeleClassNorm (F := F) (S := S)) →ₜ* sIdeleClassNormOne F S :=
      { toFun h := ⟨h.1, (mem_sIdeleClassNormOne_iff).mpr ((mem_normOneSubgroup_iff _).mp h.2)⟩
        map_one' := rfl
        map_mul' _ _ := rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _ }
    let _ : MeasurableSpace (normOneSubgroup (sIdeleClassNorm (F := F) (S := S))) :=
      borel (normOneSubgroup (sIdeleClassNorm (F := F) (S := S)))
    have _ : BorelSpace (normOneSubgroup (sIdeleClassNorm (F := F) (S := S))) := ⟨rfl⟩
    sThetaSumCharClass f ω c =
      charTwistAvg (compactProbHaar (normOneSubgroup (sIdeleClassNorm (F := F) (S := S))))
        (sThetaSumClass f) (ω.comp e) c := by
  have heq : sIdeleClassNormOne F S = normOneSubgroup (sIdeleClassNorm (F := F) (S := S)) :=
    sIdeleClassNormOne_eq_normOneSubgroup S
  have hgen : ∀ (H₁ H₂ : Subgroup (SIdeleClassGroup F S)) (hH : H₁ = H₂)
      [CompactSpace H₁] [CompactSpace H₂]
      (ω₁ : H₁ →ₜ* ℂˣ),
      let e : H₂ →ₜ* H₁ :=
        { toFun h := ⟨h.1, hH.symm ▸ h.2⟩
          map_one' := rfl
          map_mul' _ _ := rfl
          continuous_toFun := continuous_subtype_val.subtype_mk _ }
      let _ : MeasurableSpace H₁ := borel H₁
      have _ : BorelSpace H₁ := ⟨rfl⟩
      let _ : MeasurableSpace H₂ := borel H₂
      have _ : BorelSpace H₂ := ⟨rfl⟩
      ∫ h : H₁, sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * ((ω₁ h : ℂ)⁻¹)
          ∂(compactProbHaar H₁) =
      ∫ h : H₂, sThetaSumClass f (c * (h : SIdeleClassGroup F S)) * (((ω₁.comp e) h : ℂ)⁻¹)
          ∂(compactProbHaar H₂) := by
    rintro H₁ H₂ rfl _ _ ω₁
    rfl
  exact hgen (sIdeleClassNormOne F S) (normOneSubgroup (sIdeleClassNorm (F := F) (S := S))) heq ω

end SThetaSumChar

/-! ### Polylogarithmic bound, rapid decay at `+∞`, and global norm-power bounds -/

section GlobalBounds

/-- **Polylogarithmic bound for the absolute `S`-unit sum**: for every `f ∈ 𝒮(𝔸_{F,S})`,
`∑_{u ∈ O_{F,S}ˣ} ‖f(u g)‖ ≤ C * (1 + max 0 (c - log |g|_{F,S}))^{rank(O_Fˣ) + #S}`. -/
theorem exists_tsum_norm_sThetaSum_le_polylog {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    ∃ (C : ℝ) (c : ℝ), 0 ≤ C ∧
      ∀ g : SIdeleGroup F S,
        ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
          ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖ ≤
            C * (1 + max 0 (c - Real.log ((sIdeleNorm g : ℝ≥0) : ℝ))) ^
              (NumberField.Units.rank F + #S) := by
  obtain ⟨C, c, hC, hmaster⟩ := exists_tsum_norm_sUnit_master_bounds f zero_lt_one
  exact ⟨C, c, hC, fun g ↦ (hmaster g).2.1⟩

/-- **Polylogarithmic bound for `Φ_{F,S}(f)`**: for every `f ∈ 𝒮(𝔸_{F,S})`,
`‖Φ_{F,S}(f)(g)‖ ≤ C * (1 + max 0 (c - log |g|_{F,S}))^{rank(O_Fˣ) + #S}`. -/
theorem exists_norm_sThetaSum_le_polylog {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) :
    ∃ (C : ℝ) (c : ℝ), 0 ≤ C ∧
      ∀ g : SIdeleGroup F S,
        ‖sThetaSum f g‖ ≤
          C * (1 + max 0 (c - Real.log ((sIdeleNorm g : ℝ≥0) : ℝ))) ^
            (NumberField.Units.rank F + #S) := by
  obtain ⟨C, c, hC, hpoly⟩ := exists_tsum_norm_sThetaSum_le_polylog f
  refine ⟨C, c, hC, fun g ↦ ?_⟩
  exact (norm_tsum_le_tsum_norm (summable_norm_sThetaSum f g)).trans (hpoly g)

/-- **Rapid decay of `Φ_{F,S}(f)` as `|g|_{F,S} → +∞`**: for every `f ∈ 𝒮(𝔸_{F,S})` and every
exponent `N : ℝ`, there exists `C ≥ 0` such that `‖Φ_{F,S}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}` for all
`g ∈ GL₁(𝔸_{F,S})` with `1 ≤ |g|_{F,S}`. -/
theorem exists_norm_sThetaSum_rapid_decay {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (N : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ g : SIdeleGroup F S, 1 ≤ ((sIdeleNorm g : ℝ≥0) : ℝ) →
      ‖sThetaSum f g‖ ≤ C * ((sIdeleNorm g : ℝ≥0) : ℝ) ^ (-N) := by
  let β : ℝ := max 1 N
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN_le_β : N ≤ β := le_max_right _ _
  let nInf : ℝ := (Fintype.card (InfinitePlace F) : ℝ)
  have hnInf_pos : 0 < nInf := Nat.cast_pos.mpr Fintype.card_pos
  let α : ℝ := 2 * nInf * β
  have hα_pos : 0 < α := by positivity
  obtain ⟨C₁, c, hC₁, hmaster⟩ := exists_tsum_norm_sUnit_master_bounds f hα_pos
  let r : ℕ := NumberField.Units.rank F + #S
  let C_large : ℝ := C₁ * Real.exp (β * c)
  let C_mid : ℝ := C₁ * (1 + max 0 c) ^ r * (max 1 (Real.exp c)) ^ β
  refine ⟨max C_large C_mid, by positivity, fun g hg1 ↦ ?_⟩
  set t : ℝ := ((sIdeleNorm g : ℝ≥0) : ℝ)
  have ht_pos : 0 < t := sIdeleNorm_pos g
  have hnorm_le : ‖sThetaSum f g‖ ≤
      ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖ :=
    norm_tsum_le_tsum_norm (summable_norm_sThetaSum f g)
  by_cases htc : Real.exp c ≤ t
  · have hD_nonpos : c - Real.log t ≤ 0 := by
      have hlog := Real.log_le_log (Real.exp_pos c) htc
      rw [Real.log_exp] at hlog
      linarith
    have hcoeff : α / (2 * nInf) = β := by
      simp only [α]
      field_simp [hnInf_pos.ne']
    have hexp := (hmaster g).2.2 hD_nonpos
    rw [hcoeff] at hexp
    have hexp_eq : Real.exp (β * (c - Real.log t)) = Real.exp (β * c) * t ^ (-β) := by
      rw [Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq] at hexp
    have ht_pow_le : t ^ (-β) ≤ t ^ (-N) :=
      Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
    calc ‖sThetaSum f g‖
        ≤ C₁ * (Real.exp (β * c) * t ^ (-β)) := hnorm_le.trans hexp
      _ = C_large * t ^ (-β) := by ring
      _ ≤ C_large * t ^ (-N) := mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
      _ ≤ max C_large C_mid * t ^ (-N) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
  · push Not at htc
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg hg1
    have hpoly_step :
        ‖sThetaSum f g‖ ≤ C₁ * (1 + max 0 c) ^ r := by
      refine (hnorm_le.trans (hmaster g).2.1).trans ?_
      have hmax_le : max 0 (c - Real.log t) ≤ max 0 c :=
        max_le_max_left 0 (by linarith)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) r) hC₁
    have ht_le_max : t ≤ max 1 (Real.exp c) := htc.le.trans (le_max_right _ _)
    have hpow_le : t ^ N ≤ (max 1 (Real.exp c)) ^ β := by
      calc t ^ N ≤ t ^ β := Real.rpow_le_rpow_of_exponent_le hg1 hN_le_β
        _ ≤ (max 1 (Real.exp c)) ^ β := Real.rpow_le_rpow ht_pos.le ht_le_max hβ_pos.le
    have hone_le : 1 ≤ (max 1 (Real.exp c)) ^ β * t ^ (-N) := by
      have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg ht_pos.le (-N))
      rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    calc ‖sThetaSum f g‖
        ≤ C₁ * (1 + max 0 c) ^ r := hpoly_step
      _ = (C₁ * (1 + max 0 c) ^ r) * 1 := (mul_one _).symm
      _ ≤ (C₁ * (1 + max 0 c) ^ r) * ((max 1 (Real.exp c)) ^ β * t ^ (-N)) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = C_mid * t ^ (-N) := by ring
      _ ≤ max C_large C_mid * t ^ (-N) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

/-- **Global half-exponent bound for the absolute `S`-unit sum**: for every `f ∈ 𝒮(𝔸_{F,S})`
and `ε > 0`, `(∑_{u ∈ O_{F,S}ˣ} ‖f(u g)‖) · |g|_{F,S}^{ε/2}` is uniformly bounded over
`GL₁(𝔸_{F,S})`. -/
theorem exists_tsum_norm_mul_rpow_half_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ g : SIdeleGroup F S,
      (∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖) *
        ((sIdeleNorm g : ℝ≥0) : ℝ) ^ (ε / 2) ≤ A := by
  let nInf : ℝ := (Fintype.card (InfinitePlace F) : ℝ)
  have hnInf_pos : 0 < nInf := Nat.cast_pos.mpr Fintype.card_pos
  let α : ℝ := nInf * ε
  have hα_pos : 0 < α := mul_pos hnInf_pos hε
  obtain ⟨C, c, hC, hmaster⟩ := exists_tsum_norm_sUnit_master_bounds f hα_pos
  let t₀ : ℝ := Real.exp c
  have ht₀_pos : 0 < t₀ := Real.exp_pos c
  let r : ℕ := NumberField.Units.rank F + #S
  obtain ⟨A₁, hA₁, hpoly⟩ := exists_poly_log_mul_rpow_le (c := c) (d := 1) ht₀_pos hε r
  obtain ⟨A₂, hA₂, hexp⟩ :=
    exists_exp_decay_mul_rpow_le (t₀ := t₀) (β := ε / 2) (ε := ε) ht₀_pos (by linarith)
  let K₂ : ℝ := C * Real.exp ((ε / 2) * c)
  refine ⟨max (C * A₁) (K₂ * A₂), by positivity, fun g ↦ ?_⟩
  set t : ℝ := ((sIdeleNorm g : ℝ≥0) : ℝ)
  have ht_pos : 0 < t := sIdeleNorm_pos g
  have hrpow_nonneg : 0 ≤ t ^ (ε / 2) := Real.rpow_nonneg ht_pos.le _
  rcases le_total t t₀ with hle | hge
  · calc
      (∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
          ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖) *
          t ^ (ε / 2)
          ≤ (C * (1 + max 0 (c - 1 * Real.log t)) ^ r) * t ^ (ε / 2) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hmaster g).2.1 hrpow_nonneg
      _ = C * ((1 + max 0 (c - 1 * Real.log t)) ^ r * t ^ (ε / 2)) := by ring
      _ ≤ C * A₁ := mul_le_mul_of_nonneg_left (hpoly t ht_pos hle) hC
      _ ≤ max (C * A₁) (K₂ * A₂) := le_max_left _ _
  · have hD_nonpos : c - Real.log t ≤ 0 := by
      have hlog := Real.log_le_log ht₀_pos hge
      rw [Real.log_exp] at hlog
      linarith
    have hcoeff : α / (2 * nInf) = ε / 2 := by
      simp only [α]
      field_simp [hnInf_pos.ne']
    have hbound := (hmaster g).2.2 hD_nonpos
    rw [hcoeff] at hbound
    have hexp_split :
        Real.exp ((ε / 2) * (c - Real.log t)) =
          Real.exp ((ε / 2) * c) * Real.exp (-(ε / 2) * Real.log t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split] at hbound
    calc
      (∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
          ‖sSchwartzEval f ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)‖) *
          t ^ (ε / 2)
          ≤ (C * (Real.exp ((ε / 2) * c) * Real.exp (-(ε / 2) * Real.log t))) * t ^ (ε / 2) :=
            mul_le_mul_of_nonneg_right hbound hrpow_nonneg
      _ = K₂ * (Real.exp (-(ε / 2) * Real.log t) * t ^ (ε / 2)) := by
            simp only [K₂]
            ring
      _ ≤ K₂ * A₂ := mul_le_mul_of_nonneg_left (hexp t hge) (by positivity)
      _ ≤ max (C * A₁) (K₂ * A₂) := le_max_right _ _

/-- Global half-exponent power bound: for every `f ∈ 𝒮(𝔸_{F,S})` and every `ε > 0`, there
exists `A ≥ 0` such that `‖Φ_{F,S}(f)(g) · |g|_{F,S}^{ε/2}‖ ≤ A` for all `g ∈ GL₁(𝔸_{F,S})`. -/
theorem exists_norm_sThetaSum_mul_rpow_half_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ g : SIdeleGroup F S,
      ‖sThetaSum f g * ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A := by
  obtain ⟨A, hA, hbound⟩ := exists_tsum_norm_mul_rpow_half_le f hε
  refine ⟨A, hA, fun g ↦ ?_⟩
  have hrpow_nonneg : 0 ≤ ((sIdeleNorm g : ℝ≥0) : ℝ) ^ (ε / 2) :=
    Real.rpow_nonneg (sIdeleNorm_pos g).le _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpow_nonneg]
  exact (mul_le_mul_of_nonneg_right
    (norm_tsum_le_tsum_norm (summable_norm_sThetaSum f g)) hrpow_nonneg).trans (hbound g)

/-- Global power bound at arbitrary positive exponent `ε > 0`:
`‖Φ_{F,S}(f)(g) · |g|_{F,S}^ε‖ ≤ A` for all `g ∈ GL₁(𝔸_{F,S})`. -/
theorem exists_norm_sThetaSum_mul_rpow_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ g : SIdeleGroup F S,
      ‖sThetaSum f g * ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖ ≤ A := by
  obtain ⟨A, hA, hbound⟩ := exists_norm_sThetaSum_mul_rpow_half_le f (ε := 2 * ε) (by linarith)
  refine ⟨A, hA, fun g ↦ ?_⟩
  simpa only [mul_div_cancel_left₀ ε two_ne_zero] using hbound g

/-- Global half-exponent power bound descended to `J_{F,S}`. -/
theorem exists_norm_sThetaSumClass_mul_rpow_half_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ c : SIdeleClassGroup F S,
      ‖sThetaSumClass f c * ((((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A := by
  obtain ⟨A, hA, hbound⟩ := exists_norm_sThetaSum_mul_rpow_half_le f hε
  refine ⟨A, hA, fun c ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  simpa only [sThetaSumClass_mk, sIdeleClassNorm_mk] using hbound g

/-- **Global half-exponent power bound for `Φ_{F,S,ω}(f)` (uniform in `ω ∈ J_{F,S}¹^`)**:
for every `f ∈ 𝒮(𝔸_{F,S})` and `ε > 0`, there exists `A ≥ 0` independent of `ω` such that
`‖Φ_{F,S,ω}(f)(c) · |c|_{F,S}^{ε/2}‖ ≤ A` for all continuous characters `ω : J_{F,S}¹ →ₜ* ℂˣ`
and all `c ∈ J_{F,S}`. -/
theorem exists_norm_sThetaSumCharClass_mul_rpow_half_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (c : SIdeleClassGroup F S),
      ‖sThetaSumCharClass f ω c *
        ((((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A := by
  obtain ⟨A, hA, hbound⟩ := exists_norm_sThetaSumClass_mul_rpow_half_le f hε
  refine ⟨A, hA, fun ω c ↦ ?_⟩
  have hc_pos : 0 < ((sIdeleClassNorm c : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt (sIdeleClassNorm c))
  have hrpow_pos : 0 < ((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ (ε / 2) :=
    Real.rpow_pos_of_pos hc_pos _
  have hfiber : ∀ h : sIdeleClassNormOne F S,
      ‖sThetaSumClass f (c * (h : SIdeleClassGroup F S))‖ ≤
        A / ((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ (ε / 2) := by
    intro h
    have hnorm_mul : sIdeleClassNorm (c * (h : SIdeleClassGroup F S)) = sIdeleClassNorm c := by
      rw [map_mul, (mem_sIdeleClassNormOne_iff).mp h.2, mul_one]
    have hstep := hbound (c * (h : SIdeleClassGroup F S))
    rw [hnorm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpow_pos.le] at hstep
    exact (le_div_iff₀ hrpow_pos).mpr hstep
  have havg := norm_sThetaSumCharClass_le f ω c hfiber
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpow_pos.le]
  calc
    ‖sThetaSumCharClass f ω c‖ * ((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ (ε / 2)
        ≤ (A / ((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ (ε / 2)) *
            ((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right havg hrpow_pos.le
    _ = A := div_mul_cancel₀ A hrpow_pos.ne'

/-- Global half-exponent power bound for `Φ_{F,S,ω}(f)` on `GL₁(𝔸_{F,S})`, uniform in `ω`. -/
theorem exists_norm_sThetaSumChar_mul_rpow_half_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) (g : SIdeleGroup F S),
      ‖sThetaSumChar f ω g * ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A := by
  obtain ⟨A, hA, hbound⟩ := exists_norm_sThetaSumCharClass_mul_rpow_half_le f hε
  refine ⟨A, hA, fun ω g ↦ ?_⟩
  simpa only [sThetaSumChar_eq_sThetaSumCharClass, sIdeleClassNorm_mk] using hbound ω g

/-- Global weighted bound combining an arbitrary positive power `|g|_{F,S}^ε` with any logarithmic
Sobolev weight `(1 + (log |g|_{F,S})^2)^{s/2}`. -/
theorem exists_rpow_mul_log_weight_mul_norm_sThetaSum_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∃ A ≥ (0 : ℝ), ∀ g : SIdeleGroup F S,
      ((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε *
        (1 + (Real.log ((sIdeleNorm g : ℝ≥0) : ℝ)) ^ 2) ^ (s / 2) *
        ‖sThetaSum f g‖ ≤ A := by
  let k : ℕ := ⌈max 0 s⌉₊
  have hs_le_k : s ≤ (k : ℝ) := (le_max_right 0 s).trans (Nat.le_ceil _)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let β : ℝ := ε / (2 * ((k : ℝ) + 1))
  have hβ_pos : 0 < β := div_pos hε (by positivity)
  have hkβ_le : (k : ℝ) * β ≤ ε / 2 := by
    have hk_lt : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    calc (k : ℝ) * β = ((k : ℝ) / ((k : ℝ) + 1)) * (ε / 2) := by
            simp only [β]
            field_simp
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hk_lt)
            (half_pos hε).le
      _ = ε / 2 := one_mul _
  obtain ⟨A₀, hA₀, hsmall⟩ := exists_norm_sThetaSum_mul_rpow_half_le f hε
  obtain ⟨C₁, hC₁, hrapid⟩ := exists_norm_sThetaSum_rapid_decay f (ε + (k : ℝ) * β)
  let δ : ℝ := β / 2
  have hδ_pos : 0 < δ := half_pos hβ_pos
  let c₀ : ℝ := 1 + (1 / δ) ^ 2
  have hlog_bound : ∀ t : ℝ, 0 < t →
      (1 + (Real.log t) ^ 2) ^ (s / 2) ≤
        c₀ ^ k * max (t ^ (-(k : ℝ) * β)) (t ^ ((k : ℝ) * β)) := by
    intro t ht_pos
    have hbase_ge : 1 ≤ 1 + (Real.log t) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hpow_le : (1 + (Real.log t) ^ 2) ^ (s / 2) ≤ (1 + (Real.log t) ^ 2) ^ k := by
      have h1 : (1 + (Real.log t) ^ 2) ^ (s / 2) ≤ (1 + (Real.log t) ^ 2) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge (by linarith)
      simpa only [Real.rpow_natCast] using h1
    have habs_log : |Real.log t| ≤ (1 / δ) * max (t ^ (-δ)) (t ^ δ) := by
      rcases le_total 1 t with ht1 | ht1
      · rw [abs_of_nonneg (Real.log_nonneg ht1)]
        have h := Real.log_le_rpow_div ht_pos.le hδ_pos
        calc Real.log t ≤ t ^ δ / δ := h
          _ = (1 / δ) * t ^ δ := by ring
          _ ≤ (1 / δ) * max (t ^ (-δ)) (t ^ δ) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      · rw [abs_of_nonpos (Real.log_nonpos ht_pos.le ht1)]
        have h := Real.log_le_rpow_div (inv_nonneg.mpr ht_pos.le) hδ_pos
        rw [Real.log_inv, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le] at h
        calc -Real.log t ≤ t ^ (-δ) / δ := h
          _ = (1 / δ) * t ^ (-δ) := by ring
          _ ≤ (1 / δ) * max (t ^ (-δ)) (t ^ δ) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hmax_ge_one : 1 ≤ max (t ^ (-δ)) (t ^ δ) := by
      rcases le_total 1 t with ht1 | ht1
      · exact (Real.one_le_rpow ht1 hδ_pos.le).trans (le_max_right _ _)
      · have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht1
        have h1 : 1 ≤ (t⁻¹) ^ δ := Real.one_le_rpow hinv hδ_pos.le
        rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le] at h1
        exact h1.trans (le_max_left _ _)
    have hquad : 1 + (Real.log t) ^ 2 ≤ c₀ * (max (t ^ (-δ)) (t ^ δ)) ^ 2 := by
      have hsq : (Real.log t) ^ 2 ≤ (1 / δ) ^ 2 * (max (t ^ (-δ)) (t ^ δ)) ^ 2 := by
        calc (Real.log t) ^ 2 = |Real.log t| ^ 2 := (sq_abs _).symm
          _ ≤ ((1 / δ) * max (t ^ (-δ)) (t ^ δ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_log 2
          _ = (1 / δ) ^ 2 * (max (t ^ (-δ)) (t ^ δ)) ^ 2 := by ring
      have hone_sq : 1 ≤ (max (t ^ (-δ)) (t ^ δ)) ^ 2 := by nlinarith [hmax_ge_one]
      simp only [c₀]
      nlinarith
    have hmax_sq : (max (t ^ (-δ)) (t ^ δ)) ^ 2 = max (t ^ (-β)) (t ^ β) := by
      rcases le_total 1 t with ht1 | ht1
      · have hle : t ^ (-δ) ≤ t ^ δ :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        have hle2 : t ^ (-β) ≤ t ^ β :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        rw [max_eq_right hle, max_eq_right hle2, ← Real.rpow_natCast,
          ← Real.rpow_mul ht_pos.le]
        congr 1
        simp only [δ]
        ring
      · have hle : t ^ δ ≤ t ^ (-δ) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith)
        have hle2 : t ^ β ≤ t ^ (-β) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith)
        rw [max_eq_left hle, max_eq_left hle2, ← Real.rpow_natCast,
          ← Real.rpow_mul ht_pos.le]
        congr 1
        simp only [δ]
        ring
    have hmax_pow : (max (t ^ (-β)) (t ^ β)) ^ k =
        max (t ^ (-(k : ℝ) * β)) (t ^ ((k : ℝ) * β)) := by
      rcases le_total 1 t with ht1 | ht1
      · have hle : t ^ (-β) ≤ t ^ β :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        have hle2 : t ^ (-(k : ℝ) * β) ≤ t ^ ((k : ℝ) * β) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by nlinarith)
        rw [max_eq_right hle, max_eq_right hle2, ← Real.rpow_natCast,
          ← Real.rpow_mul ht_pos.le]
        congr 1
        ring
      · have hle : t ^ β ≤ t ^ (-β) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith)
        have hle2 : t ^ ((k : ℝ) * β) ≤ t ^ (-(k : ℝ) * β) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by nlinarith)
        rw [max_eq_left hle, max_eq_left hle2, ← Real.rpow_natCast,
          ← Real.rpow_mul ht_pos.le]
        congr 1
        ring
    rw [hmax_sq] at hquad
    refine hpow_le.trans ?_
    calc (1 + (Real.log t) ^ 2) ^ k
        ≤ (c₀ * max (t ^ (-β)) (t ^ β)) ^ k := pow_le_pow_left₀ (by positivity) hquad k
      _ = c₀ ^ k * (max (t ^ (-β)) (t ^ β)) ^ k := mul_pow _ _ _
      _ = c₀ ^ k * max (t ^ (-(k : ℝ) * β)) (t ^ ((k : ℝ) * β)) := by rw [hmax_pow]
  refine ⟨c₀ ^ k * max A₀ C₁, by positivity, fun g ↦ ?_⟩
  set t : ℝ := ((sIdeleNorm g : ℝ≥0) : ℝ)
  have ht_pos : 0 < t := sIdeleNorm_pos g
  have hlog_g := hlog_bound t ht_pos
  rcases le_total t 1 with ht1 | ht1
  · have hmax_eq : max (t ^ (-(k : ℝ) * β)) (t ^ ((k : ℝ) * β)) = t ^ (-(k : ℝ) * β) :=
      max_eq_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by nlinarith))
    rw [hmax_eq] at hlog_g
    have hsm := hsmall g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at hsm
    have hpow_le : t ^ (ε - (k : ℝ) * β) ≤ t ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith)
    calc t ^ ε * (1 + (Real.log t) ^ 2) ^ (s / 2) * ‖sThetaSum f g‖
        ≤ t ^ ε * (c₀ ^ k * t ^ (-(k : ℝ) * β)) * ‖sThetaSum f g‖ := by
          gcongr
      _ = c₀ ^ k * (t ^ ε * t ^ (-(k : ℝ) * β)) * ‖sThetaSum f g‖ := by ring
      _ = c₀ ^ k * t ^ (ε - (k : ℝ) * β) * ‖sThetaSum f g‖ := by
          rw [← Real.rpow_add ht_pos, show ε + -(k : ℝ) * β = ε - (k : ℝ) * β by ring]
      _ ≤ c₀ ^ k * t ^ (ε / 2) * ‖sThetaSum f g‖ := by
          gcongr
      _ = c₀ ^ k * (‖sThetaSum f g‖ * t ^ (ε / 2)) := by ring
      _ ≤ c₀ ^ k * A₀ := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ ≤ c₀ ^ k * max A₀ C₁ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have hmax_eq : max (t ^ (-(k : ℝ) * β)) (t ^ ((k : ℝ) * β)) = t ^ ((k : ℝ) * β) :=
      max_eq_right (Real.rpow_le_rpow_of_exponent_le ht1 (by nlinarith))
    rw [hmax_eq] at hlog_g
    have hr := hrapid g ht1
    calc t ^ ε * (1 + (Real.log t) ^ 2) ^ (s / 2) * ‖sThetaSum f g‖
        ≤ t ^ ε * (c₀ ^ k * t ^ ((k : ℝ) * β)) * (C₁ * t ^ (-(ε + (k : ℝ) * β))) := by
          gcongr
      _ = c₀ ^ k * C₁ * ((t ^ ε * t ^ ((k : ℝ) * β)) * t ^ (-(ε + (k : ℝ) * β))) := by ring
      _ = c₀ ^ k * C₁ * 1 := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      _ = c₀ ^ k * C₁ := mul_one _
      _ ≤ c₀ ^ k * max A₀ C₁ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end GlobalBounds

end NumberField.AdelicTheta.SUnitDecay
