/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Clark
public import PaperLib.Analysis.Complex.HardySpace.HankelOperator

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Hardy Units, Model-Space Submodules, and Crofoot's Multiplier Theorem

Develops the group of invertible boundary Hardy multipliers $\mathscr{G} H^\infty(\mathbb{T})$,
co-Hardy units $\mathscr{G} \overline{H^\infty(\mathbb{T})}$, the model space $\mathcal{K}_\theta$
as a closed Hilbert subspace of $L^2(\mathbb{T})$, its reproducing kernel $k_0^\theta$ at the
origin, and Crofoot's characterization of bounded invertible symbols mapping $\mathcal{K}_\theta$
onto $\mathcal{K}_\alpha$. All results are proved under standard Lean axioms.

## Main declarations

- `HardySpace.smul_lpInftyToLpTwo`, `HardySpace.star_lpInftyToLpTwo`,
  `HardySpace.ae_mul_inv_of_isUnit`, `HardySpace.isUnit_lpInfty_iff_ae_norm_ge`,
  `HardySpace.isUnit_star_lpInfty_iff`, `HardySpace.mem_hardyMultiplierAlgebra_and_star_iff`,
  `HardySpace.inner_mul_star_eq_one`, `HardySpace.star_mul_inner_eq_one`,
  `HardySpace.isUnit_of_isInnerMultiplier`: $L^\infty(\mathbb{T})$ units, constancy of
  $H^\infty(\mathbb{T}) \cap \overline{H^\infty(\mathbb{T})}$, and inner multiplier unit identities.
- `HardySpace.IsHardyUnit`, `HardySpace.isHardyUnit_def`, `HardySpace.isHardyUnit_iff`,
  `HardySpace.IsCoHardyUnit`, `HardySpace.isCoHardyUnit_def`, `HardySpace.isCoHardyUnit_iff`,
  `HardySpace.IsHardyUnit.mem_hardyMultiplierAlgebra`, `HardySpace.IsHardyUnit.isUnit`,
  `HardySpace.IsHardyUnit.inv_mem_hardyMultiplierAlgebra`, `HardySpace.IsHardyUnit.inv`,
  `HardySpace.isHardyUnit_one`, `HardySpace.IsHardyUnit.mul`, `HardySpace.isHardyUnit_algebraMap`,
  `HardySpace.isHardyUnit_one_sub_of_norm_lt_one`, `HardySpace.IsCoHardyUnit.isUnit`,
  `HardySpace.IsCoHardyUnit.mul`, `HardySpace.IsCoHardyUnit.inv`, `HardySpace.isCoHardyUnit_one`,
  `HardySpace.isCoHardyUnit_star_iff`, `HardySpace.mapsTo_hardySubmodule_of_isHardyUnit`,
  `HardySpace.mul_hardySubmodule_eq_iff_isHardyUnit`: Hardy and co-Hardy unit groups and
  surjectivity of Toeplitz/multiplication operators on $H^2(\mathbb{T})$.
- `HardySpace.modelSubmodule`, `HardySpace.modelSubmodule_def`, `HardySpace.mem_modelSubmodule_iff`,
  `HardySpace.modelSubmodule_le_hardySubmodule`, `HardySpace.modelSubmoduleIso`,
  `HardySpace.coe_modelSubmoduleIso`, `HardySpace.isClosed_modelSubmodule`,
  `HardySpace.instCompleteSpaceModelSubmodule`, `HardySpace.innerModelSpace_eq_ker_toeplitz_star`,
  `HardySpace.mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal`,
  `HardySpace.not_exists_algebraMap_of_innerModelSpace_ne_bot`,
  `HardySpace.norm_fourierCoeff_zero_lt_one_of_innerModelSpace_ne_bot`,
  `HardySpace.reproducingKernelZero`, `HardySpace.reproducingKernelZero_def`,
  `HardySpace.isHardyUnit_reproducingKernelZero`,
  `HardySpace.lpInftyToLpTwo_reproducingKernelZero_mem_modelSubmodule`: model spaces as closed
  $L^2$-submodules and reproducing kernels at $0$.
- `HardySpace.mem_hardyMultiplierAlgebra_of_mul_modelSubmodule_subset`,
  `HardySpace.mul_modelSubmodule_eq_iff_crofoot`,
  `HardySpace.mul_modelSubmodule_eq_iff_exists_isHardyUnit`,
  `HardySpace.innerModelSpace_fourierLp_one_ne_bot`,
  `HardySpace.isHardyUnit_one_sub_half_fourierLp_one_witness`: Crofoot's multiplier theorem and
  non-degenerate witnesses.

## References

- R. B. Crofoot, *Multipliers between invariant subspaces of the backward shift*, Pacific J. Math.
  166 (1994), no. 2, 225--246.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and Their Operators*,
  Cambridge University Press (2016).
- D. Sarason, *Algebraic properties of truncated Toeplitz operators*, Oper. Matrices 1 (2007),
  no. 4, 491--526.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule
open scoped ENNReal InnerProductSpace NNReal

namespace HardySpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Private Lp, Fourier, and inner-product helpers -/

private lemma ae_hardyBasis_zero :
    ((TauCeti.hardyBasis 0 : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun _ ↦ 1 := by
  have h0 : (TauCeti.hardyBasis 0 : L2T) = fourierLp (T := 1) 2 0 := by
    rw [TauCeti.coe_hardyBasis 0, Nat.cast_zero, ← coe_fourierBasis]
  filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t ht
  rw [h0, ht, fourier_zero]

/-- Multiplication by an `L∞` symbol commutes with `AddCircle.lpInftyToLpTwo`. -/
@[simp] theorem smul_lpInftyToLpTwo
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    a • AddCircle.lpInftyToLpTwo b = AddCircle.lpInftyToLpTwo (a * b) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a (AddCircle.lpInftyToLpTwo b),
    AddCircle.coeFn_lpInftyToLpTwo b, AddCircle.coeFn_lpInftyToLpTwo (a * b),
    Lp.coeFn_mul a b] with t h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4, Pi.mul_apply, smul_eq_mul]

/-- `AddCircle.lpInftyToLpTwo` commutes with `star`. -/
@[simp] theorem star_lpInftyToLpTwo
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    star (AddCircle.lpInftyToLpTwo a) = AddCircle.lpInftyToLpTwo (star a) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (AddCircle.lpInftyToLpTwo a),
    AddCircle.coeFn_lpInftyToLpTwo a, AddCircle.coeFn_lpInftyToLpTwo (star a),
    Lp.coeFn_star a] with t h1 h2 h3 h4
  rw [h1, Pi.star_apply, h2, h3, h4, Pi.star_apply]

private lemma lpInftyToLpTwo_one :
    AddCircle.lpInftyToLpTwo (1 : LinfT) = (TauCeti.hardyBasis 0 : L2T) := by
  apply Lp.ext
  filter_upwards [AddCircle.coeFn_lpInftyToLpTwo 1,
    Lp.coeFn_one (E := ℂ) (μ := μT), ae_hardyBasis_zero] with t h1 ho h0
  rw [h1, ho, Pi.one_apply, h0]

private lemma lpInftyToLpTwo_algebraMap (c : ℂ) :
    AddCircle.lpInftyToLpTwo (algebraMap ℂ LinfT c) = c • (TauCeti.hardyBasis 0 : L2T) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, lpInftyToLpTwo_one]

private lemma star_algebraMap_lp (c : ℂ) :
    star (algebraMap ℂ LinfT c) = algebraMap ℂ LinfT (starRingEnd ℂ c) := by
  apply AddCircle.lpInftyToLpTwo_injective
  rw [← star_lpInftyToLpTwo, lpInftyToLpTwo_algebraMap, lpInftyToLpTwo_algebraMap, star_smul,
    ← lpInftyToLpTwo_one, star_lpInftyToLpTwo, star_one, lpInftyToLpTwo_one]
  rfl

private lemma smul_smul_lp (a b : LinfT) (f : L2T) : a • (b • f) = (a * b) • f := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_comp_multiplicationOperator]

private lemma one_smul_lp (f : L2T) : (1 : LinfT) • f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (1 : LinfT) f,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul h1
  rw [hmul, Pi.smul_apply', h1, Pi.one_apply, smul_eq_mul, one_mul]

private lemma star_smul_lp (a : LinfT) (f : L2T) : star (a • f) = star a • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a • f), Lp.coeFn_lpSMul (r := 2) a f,
    Lp.coeFn_lpSMul (r := 2) (star a) (star f), Lp.coeFn_star a, Lp.coeFn_star f] with
    t h1 h2 h3 h4 h5
  rw [h1, Pi.star_apply, h2, h3, Pi.smul_apply', Pi.smul_apply', h4, h5, Pi.star_apply,
    Pi.star_apply, smul_eq_mul, smul_eq_mul, star_mul']

private lemma inner_smul_lp_left (a : LinfT) (u v : L2T) :
    ⟪a • u, v⟫_ℂ = ⟪u, star a • v⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right (Lp.multiplicationOperator (E := ℂ) a) u v
  rw [Lp.adjoint_multiplicationOperator] at h
  simpa only [Lp.multiplicationOperator_apply] using h.symm

private lemma smul_mem_hardySubmodule {a : LinfT} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    {f : L2T} (hf : f ∈ TauCeti.hardySubmodule) : a • f ∈ TauCeti.hardySubmodule := by
  rw [← Lp.multiplicationOperator_apply]
  exact (TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
    ((TauCeti.mem_hardyMultiplierAlgebra_iff a).mp ha) hf

private lemma star_smul_mem_hardySubmodule_orthogonal {a : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) {v : L2T} (hv : v ∈ TauCeti.hardySubmoduleᗮ) :
    star a • v ∈ TauCeti.hardySubmoduleᗮ := by
  rw [Submodule.mem_orthogonal]
  intro h hh
  rw [← inner_smul_lp_left a h v]
  exact (Submodule.mem_orthogonal _ _).mp hv (a • h) (smul_mem_hardySubmodule ha hh)

private lemma fourierCoeff_sub_lp (a b : LinfT) (n : ℤ) :
    fourierCoeff ((a - b : LinfT) : UnitAddCircle → ℂ) n =
      fourierCoeff (a : UnitAddCircle → ℂ) n - fourierCoeff (b : UnitAddCircle → ℂ) n := by
  have ha_int : Integrable (a : UnitAddCircle → ℂ) μT := (Lp.memLp a).integrable le_top
  have hb_int : Integrable (((-1 : ℂ) • b : LinfT) : UnitAddCircle → ℂ) μT :=
    (Lp.memLp ((-1 : ℂ) • b)).integrable le_top
  have hadd : ((a - b : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
      (a : UnitAddCircle → ℂ) + (((-1 : ℂ) • b : LinfT) : UnitAddCircle → ℂ) := by
    filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_smul (-1 : ℂ) b] with t ht hs
    rw [ht, Pi.sub_apply, Pi.add_apply, hs, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  rw [congrFun (fourierCoeff_congr_ae hadd) n,
    congrFun (fourierCoeff.add ha_int hb_int) n, Pi.add_apply,
    congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul (-1 : ℂ) b)) n,
    fourierCoeff.const_smul, neg_one_smul, sub_eq_add_neg]

private lemma fourierCoeff_smul_lp (c : ℂ) (a : LinfT) (n : ℤ) :
    fourierCoeff ((c • a : LinfT) : UnitAddCircle → ℂ) n =
      c * fourierCoeff (a : UnitAddCircle → ℂ) n := by
  rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c a)) n, fourierCoeff.const_smul, smul_eq_mul]

private lemma fourierCoeff_algebraMap_lp (c : ℂ) (n : ℤ) :
    fourierCoeff ((algebraMap ℂ LinfT c : LinfT) : UnitAddCircle → ℂ) n =
      if n = 0 then c else 0 := by
  rw [← AddCircle.fourierCoeff_lpInftyToLpTwo, lpInftyToLpTwo_algebraMap,
    congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c _)) n, fourierCoeff.const_smul,
    TauCeti.coe_hardyBasis 0, coe_fourierBasis, Nat.cast_zero,
    TauCeti.fourierCoeff_fourierLp 2 0 n]
  split_ifs <;> simp

/-! ### L∞ units, H∞ ∩ conj(H∞) = ℂ, and inner multiplier units -/

/-- Pointwise almost-everywhere inverse identity for units in `L∞(𝕋)`. -/
theorem ae_mul_inv_of_isUnit (u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t *
        ((u⁻¹ : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
          Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t = 1 := by
  filter_upwards [Lp.coeFn_mul (u : LinfT) ((u⁻¹ : LinfTˣ) : LinfT),
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul h1
  have hu : (u : LinfT) * ((u⁻¹ : LinfTˣ) : LinfT) = 1 := u.mul_inv
  rw [hu, h1, Pi.one_apply, Pi.mul_apply] at hmul
  exact hmul.symm

/-- An element `a : L∞(𝕋)` is a unit iff it is essentially bounded away from zero. -/
theorem isUnit_lpInfty_iff_ae_norm_ge (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsUnit a ↔ ∃ c : ℝ, 0 < c ∧ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), c ≤ ‖a t‖ := by
  constructor
  · rintro ⟨u, rfl⟩
    have hnorm : ‖((u⁻¹ : LinfTˣ) : LinfT)‖ ≠ 0 := by
      intro h0
      have h1 : (1 : LinfT) = 0 := by
        calc (1 : LinfT) = (u : LinfT) * ((u⁻¹ : LinfTˣ) : LinfT) := u.mul_inv.symm
          _ = (u : LinfT) * 0 := by rw [norm_eq_zero.mp h0]
          _ = 0 := mul_zero _
      exact one_ne_zero h1
    have hpos : 0 < ‖((u⁻¹ : LinfTˣ) : LinfT)‖ :=
      lt_of_le_of_ne (norm_nonneg _) hnorm.symm
    refine ⟨‖((u⁻¹ : LinfTˣ) : LinfT)‖⁻¹, inv_pos.mpr hpos, ?_⟩
    filter_upwards [ae_mul_inv_of_isUnit u,
      Lp.ae_norm_le_norm_top ((u⁻¹ : LinfTˣ) : LinfT)] with t hmul1 hle
    have hu_pos : 0 < ‖(u : LinfT) t‖ := by
      by_contra hle0
      have hz : (u : LinfT) t = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle0) (norm_nonneg _))
      simp [hz] at hmul1
    have hinv_eq : ‖((u⁻¹ : LinfTˣ) : LinfT) t‖ = (‖(u : LinfT) t‖)⁻¹ := by
      have hnm := congrArg norm hmul1
      rw [norm_mul, norm_one] at hnm
      exact eq_inv_of_mul_eq_one_right hnm
    rw [hinv_eq] at hle
    exact (inv_le_comm₀ hu_pos hpos).mp hle
  · rintro ⟨c, hc, hae⟩
    let gFun : UnitAddCircle → ℂ := (a : UnitAddCircle → ℂ)⁻¹
    have hmeas : AEStronglyMeasurable gFun μT :=
      (Lp.aestronglyMeasurable a).aemeasurable.inv.aestronglyMeasurable
    have hbd : ∀ᵐ t ∂μT, ‖gFun t‖ ≤ c⁻¹ := by
      filter_upwards [hae] with t ht
      change ‖(a t)⁻¹‖ ≤ c⁻¹
      rw [norm_inv]
      exact inv_anti₀ hc ht
    have hmem : MemLp gFun ∞ μT := memLp_top_of_bound hmeas c⁻¹ hbd
    refine isUnit_iff_exists_inv.mpr ⟨hmem.toLp gFun, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_mul a (hmem.toLp gFun), hmem.coeFn_toLp, hae,
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hg ht h1
    have hat : a t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ht; linarith
    rw [hmul, Pi.mul_apply, hg, h1, Pi.one_apply]
    exact mul_inv_cancel₀ hat

/-- An element `a : L∞(𝕋)` is a unit iff its conjugate `star a` is a unit. -/
theorem isUnit_star_lpInfty_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsUnit (star a) ↔ IsUnit a := by
  rw [isUnit_lpInfty_iff_ae_norm_ge, isUnit_lpInfty_iff_ae_norm_ge]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    filter_upwards [h, Lp.coeFn_star a] with t ht hst
    rwa [hst, Pi.star_apply, norm_star] at ht
  · intro h
    filter_upwards [h, Lp.coeFn_star a] with t ht hst
    rwa [hst, Pi.star_apply, norm_star]

/-- A bounded symbol belongs to both `H∞(𝕋)` and `star '' H∞(𝕋)` iff it is constant. -/
theorem mem_hardyMultiplierAlgebra_and_star_iff
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    a ∈ TauCeti.hardyMultiplierAlgebra ∧ star a ∈ TauCeti.hardyMultiplierAlgebra ↔
      ∃ c : ℂ, a = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c := by
  constructor
  · rintro ⟨ha, hstar⟩
    rw [TauCeti.mem_hardyMultiplierAlgebra_iff] at ha hstar
    refine ⟨fourierCoeff (a : UnitAddCircle → ℂ) 0, AddCircle.lpInftyToLpTwo_injective ?_⟩
    apply (fourierBasis (T := 1)).repr.injective
    ext n
    rw [lpInftyToLpTwo_algebraMap, map_smul, TauCeti.coe_hardyBasis 0, Nat.cast_zero,
      HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, fourierBasis_repr,
      AddCircle.fourierCoeff_lpInftyToLpTwo]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [lp.single_apply]
      rw [Pi.single_eq_of_ne hn, smul_zero]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact ha n hlt
      · have hs := hstar (-n) (by omega)
        rw [Lp.fourierCoeff_star, neg_neg] at hs
        exact (map_eq_zero (starRingEnd ℂ)).mp hs
  · rintro ⟨c, rfl⟩
    refine ⟨TauCeti.hardyMultiplierAlgebra.algebraMap_mem c, ?_⟩
    rw [star_algebraMap_lp]
    exact TauCeti.hardyMultiplierAlgebra.algebraMap_mem (starRingEnd ℂ c)

/-- Every inner multiplier satisfies `θ * star θ = 1` in `L∞(𝕋)`. -/
theorem inner_mul_star_eq_one {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) : θ * star θ = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul θ (star θ), Lp.coeFn_star θ,
    Lp.coeFn_one (E := ℂ) (μ := μT), hθ.ae_norm_eq_one] with t hmul hst h1 hn
  rw [hmul, Pi.mul_apply, hst, Pi.star_apply, h1, Pi.one_apply, RCLike.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- Every inner multiplier satisfies `star θ * θ = 1` in `L∞(𝕋)`. -/
theorem star_mul_inner_eq_one {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) : star θ * θ = 1 := by
  rw [mul_comm, inner_mul_star_eq_one hθ]

/-- Every inner multiplier is a unit in `L∞(𝕋)`. -/
theorem isUnit_of_isInnerMultiplier {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) : IsUnit θ :=
  isUnit_iff_exists_inv.mpr ⟨star θ, inner_mul_star_eq_one hθ⟩

/-! ### Hardy units and co-Hardy units -/

/-- A bounded symbol `a ∈ L∞(𝕋)` is a *Hardy unit* (`a ∈ G H∞`) if `a ∈ H∞(𝕋)` and `a` is
invertible inside the Banach algebra `H∞(𝕋)`. -/
def IsHardyUnit (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  ∃ ha : a ∈ TauCeti.hardyMultiplierAlgebra,
    IsUnit (⟨a, ha⟩ : TauCeti.hardyMultiplierAlgebra)

/-- Definitional expansion of `HardySpace.IsHardyUnit`. -/
theorem isHardyUnit_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsHardyUnit a =
      ∃ ha : a ∈ TauCeti.hardyMultiplierAlgebra,
        IsUnit (⟨a, ha⟩ : TauCeti.hardyMultiplierAlgebra) := (rfl)

/-- Explicit membership-and-inverse characterization of `HardySpace.IsHardyUnit`. -/
theorem isHardyUnit_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsHardyUnit a ↔
      a ∈ TauCeti.hardyMultiplierAlgebra ∧
        ∃ b ∈ TauCeti.hardyMultiplierAlgebra, a * b = 1 := by
  rw [isHardyUnit_def]
  constructor
  · rintro ⟨ha, hu⟩
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨ha, b.1, b.2, congrArg Subtype.val hb⟩
  · rintro ⟨ha, b, hb, hab⟩
    exact ⟨ha, isUnit_iff_exists_inv.mpr ⟨⟨b, hb⟩, Subtype.ext hab⟩⟩

/-- A bounded symbol `a ∈ L∞(𝕋)` is a *co-Hardy unit* if `star a` is a Hardy unit. -/
def IsCoHardyUnit (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  IsHardyUnit (star a)

/-- Definitional expansion of `HardySpace.IsCoHardyUnit`. -/
theorem isCoHardyUnit_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCoHardyUnit a = IsHardyUnit (star a) := (rfl)

/-- Characterization of `HardySpace.IsCoHardyUnit` in terms of `IsHardyUnit (star a)`. -/
theorem isCoHardyUnit_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCoHardyUnit a ↔ IsHardyUnit (star a) := Iff.rfl

/-- Every Hardy unit belongs to `TauCeti.hardyMultiplierAlgebra`. -/
theorem IsHardyUnit.mem_hardyMultiplierAlgebra
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : IsHardyUnit a) :
    a ∈ TauCeti.hardyMultiplierAlgebra :=
  ((isHardyUnit_iff a).mp ha).1

/-- Every Hardy unit is a unit in `L∞(𝕋)`. -/
theorem IsHardyUnit.isUnit {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : IsHardyUnit a) : IsUnit a := by
  obtain ⟨_, b, _, hab⟩ := (isHardyUnit_iff a).mp ha
  exact isUnit_iff_exists_inv.mpr ⟨b, hab⟩

/-- The `L∞`-inverse of a Hardy unit lies in `TauCeti.hardyMultiplierAlgebra`. -/
theorem IsHardyUnit.inv_mem_hardyMultiplierAlgebra
    (u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ)
    (hu : IsHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    ((u⁻¹ : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
      Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ∈ TauCeti.hardyMultiplierAlgebra := by
  obtain ⟨_, b, hb, hab⟩ := (isHardyUnit_iff _).mp hu
  have hbeq : b = ((u⁻¹ : LinfTˣ) : LinfT) := by
    calc b = 1 * b := (one_mul b).symm
      _ = (((u⁻¹ : LinfTˣ) : LinfT) * (u : LinfT)) * b := by rw [u.inv_mul]
      _ = ((u⁻¹ : LinfTˣ) : LinfT) * ((u : LinfT) * b) := mul_assoc _ _ _
      _ = ((u⁻¹ : LinfTˣ) : LinfT) := by rw [hab, mul_one]
  rwa [← hbeq]

/-- The `L∞`-inverse of a Hardy unit is again a Hardy unit. -/
theorem IsHardyUnit.inv
    {u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ}
    (hu : IsHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    IsHardyUnit ((u⁻¹ : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
      Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  (isHardyUnit_iff _).mpr
    ⟨hu.inv_mem_hardyMultiplierAlgebra u, (u : LinfT), hu.mem_hardyMultiplierAlgebra, u.inv_mul⟩

/-- `1` is a Hardy unit. -/
theorem isHardyUnit_one :
    IsHardyUnit (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  (isHardyUnit_iff 1).mpr
    ⟨TauCeti.hardyMultiplierAlgebra.one_mem, 1, TauCeti.hardyMultiplierAlgebra.one_mem, one_mul 1⟩

/-- The product of two Hardy units is a Hardy unit. -/
theorem IsHardyUnit.mul {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : IsHardyUnit a) (hb : IsHardyUnit b) : IsHardyUnit (a * b) := by
  obtain ⟨ha_mem, a', ha'_mem, haa'⟩ := (isHardyUnit_iff a).mp ha
  obtain ⟨hb_mem, b', hb'_mem, hbb'⟩ := (isHardyUnit_iff b).mp hb
  refine (isHardyUnit_iff (a * b)).mpr
    ⟨TauCeti.hardyMultiplierAlgebra.mul_mem ha_mem hb_mem, b' * a',
      TauCeti.hardyMultiplierAlgebra.mul_mem hb'_mem ha'_mem, ?_⟩
  calc (a * b) * (b' * a') = a * (b * b') * a' := by ring
    _ = a * 1 * a' := by rw [hbb']
    _ = 1 := by rw [mul_one, haa']

/-- Nonzero complex constants define Hardy units via `algebraMap`. -/
theorem isHardyUnit_algebraMap {c : ℂ} (hc : c ≠ 0) :
    IsHardyUnit (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c) := by
  refine (isHardyUnit_iff _).mpr
    ⟨TauCeti.hardyMultiplierAlgebra.algebraMap_mem c, algebraMap ℂ LinfT c⁻¹,
      TauCeti.hardyMultiplierAlgebra.algebraMap_mem c⁻¹, ?_⟩
  rw [← map_mul, mul_inv_cancel₀ hc, map_one]

/-- Neumann series criterion: if `a ∈ H∞(𝕋)` has `‖a‖ < 1`, then `1 - a` is a Hardy unit. -/
theorem isHardyUnit_one_sub_of_norm_lt_one
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hnorm : ‖a‖ < 1) :
    IsHardyUnit (1 - a) := by
  have hmem : 1 - a ∈ TauCeti.hardyMultiplierAlgebra :=
    TauCeti.hardyMultiplierAlgebra.sub_mem TauCeti.hardyMultiplierAlgebra.one_mem ha
  refine ⟨hmem, ?_⟩
  have hnorm' : ‖(⟨a, ha⟩ : TauCeti.hardyMultiplierAlgebra)‖ < 1 := hnorm
  exact (Units.oneSub (⟨a, ha⟩ : TauCeti.hardyMultiplierAlgebra) hnorm').isUnit

/-- Every co-Hardy unit is a unit in `L∞(𝕋)`. -/
theorem IsCoHardyUnit.isUnit {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : IsCoHardyUnit a) : IsUnit a :=
  (isUnit_star_lpInfty_iff a).mp (IsHardyUnit.isUnit ha)

/-- The product of two co-Hardy units is a co-Hardy unit. -/
theorem IsCoHardyUnit.mul {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : IsCoHardyUnit a) (hb : IsCoHardyUnit b) : IsCoHardyUnit (a * b) := by
  rw [isCoHardyUnit_iff] at ha hb ⊢
  rw [star_mul']
  exact IsHardyUnit.mul ha hb

/-- The `L∞`-inverse of a co-Hardy unit is again a co-Hardy unit. -/
theorem IsCoHardyUnit.inv
    {u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ}
    (hu : IsCoHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    IsCoHardyUnit ((u⁻¹ : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
      Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  rw [isCoHardyUnit_iff]
  have hst : star ((u⁻¹ : LinfTˣ) : LinfT) = (((star u)⁻¹ : LinfTˣ) : LinfT) := by
    change star ((u⁻¹ : LinfTˣ) : LinfT) = star ((u⁻¹ : LinfTˣ) : LinfT)
    rfl
  rw [hst]
  exact IsHardyUnit.inv hu

/-- `1` is a co-Hardy unit. -/
theorem isCoHardyUnit_one :
    IsCoHardyUnit (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  rw [isCoHardyUnit_iff, star_one]
  exact isHardyUnit_one

/-- `star a` is a co-Hardy unit iff `a` is a Hardy unit. -/
theorem isCoHardyUnit_star_iff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCoHardyUnit (star a) ↔ IsHardyUnit a := by
  rw [isCoHardyUnit_iff, star_star]

/-- Multiplication by a Hardy unit maps `TauCeti.hardySubmodule` into itself. -/
theorem mapsTo_hardySubmodule_of_isHardyUnit
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : IsHardyUnit a) :
    Set.MapsTo (Lp.multiplicationOperator (E := ℂ) a)
      (TauCeti.hardySubmodule : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
      (TauCeti.hardySubmodule : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :=
  (TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
    ((TauCeti.mem_hardyMultiplierAlgebra_iff a).mp ha.mem_hardyMultiplierAlgebra)

/-- Multiplication by `a ∈ L∞(𝕋)` maps `H²(𝕋)` onto `H²(𝕋)` iff `a` is a Hardy unit. -/
theorem mul_hardySubmodule_eq_iff_isHardyUnit
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule.map (Lp.multiplicationOperator (E := ℂ) a).toLinearMap TauCeti.hardySubmodule =
      TauCeti.hardySubmodule ↔ IsHardyUnit a := by
  constructor
  · intro heq
    have hmaps : Set.MapsTo (Lp.multiplicationOperator (E := ℂ) a)
        (TauCeti.hardySubmodule : Set L2T) (TauCeti.hardySubmodule : Set L2T) := by
      intro f hf
      change (Lp.multiplicationOperator (E := ℂ) a) f ∈ TauCeti.hardySubmodule
      rw [← heq]
      exact ⟨f, hf, rfl⟩
    have ha : a ∈ TauCeti.hardyMultiplierAlgebra :=
      (TauCeti.mem_hardyMultiplierAlgebra_iff a).mpr
        ((TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mp hmaps)
    have h0mem : (TauCeti.hardyBasis 0 : L2T) ∈
        Submodule.map (Lp.multiplicationOperator (E :=
          ℂ) a).toLinearMap TauCeti.hardySubmodule := by
      rw [heq]; exact (TauCeti.hardyBasis 0).property
    obtain ⟨g, _, hg⟩ := h0mem
    have ha_ne_zero : ∀ᵐ t ∂μT, a t ≠ 0 := by
      have hg' : a • g = (TauCeti.hardyBasis 0 : L2T) := by
        simpa only [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply] using hg
      filter_upwards [Lp.coeFn_lpSMul (r := 2) a g, ae_hardyBasis_zero] with t hmul h0
      intro hat
      have heval : (a • g : L2T) t = (TauCeti.hardyBasis 0 : L2T) t := by rw [hg']
      rw [hmul, Pi.smul_apply', smul_eq_mul, h0, hat, zero_mul] at heval
      exact zero_ne_one heval
    have hinj : Function.Injective (TauCeti.toeplitz a) := by
      intro f₁ f₂ h12
      apply Subtype.ext; apply Lp.ext
      have hcoe : a • (f₁ : L2T) = a • (f₂ : L2T) := by
        rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
          ← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha f₁,
          ← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha f₂, h12]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) a (f₁ : L2T),
        Lp.coeFn_lpSMul (r := 2) a (f₂ : L2T), ha_ne_zero] with t h1 h2 hne
      have heval : (a • (f₁ : L2T) : L2T) t = (a • (f₂ : L2T) : L2T) t := by rw [hcoe]
      rw [h1, h2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul] at heval
      exact mul_left_cancel₀ hne heval
    have hsurj : Function.Surjective (TauCeti.toeplitz a) := by
      intro y
      have hymem : (y : L2T) ∈ Submodule.map (Lp.multiplicationOperator (E := ℂ) a).toLinearMap
          TauCeti.hardySubmodule := by rw [heq]; exact y.property
      obtain ⟨x, hx, hxy⟩ := hymem
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha ⟨x, hx⟩]
      exact hxy
    let e : TauCeti.HardySpace ≃L[ℂ] TauCeti.HardySpace :=
      ContinuousLinearEquiv.ofBijective (TauCeti.toeplitz a)
        (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    have hS : e.symm.toContinuousLinearMap ∘L TauCeti.toeplitz a =
        ContinuousLinearMap.id ℂ TauCeti.HardySpace :=
      ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x
    have hS' : TauCeti.toeplitz a ∘L e.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ TauCeti.HardySpace :=
      ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
    have hcomm_a : Commute (TauCeti.toeplitz a) (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) :=
      (TauCeti.commute_toeplitz_fourierLp_one_iff a).mpr ha
    have hcomm_inv : Commute e.symm.toContinuousLinearMap
        (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) := by
      rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      calc e.symm.toContinuousLinearMap ∘L TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)
            = e.symm.toContinuousLinearMap ∘L
              (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) ∘L
                (TauCeti.toeplitz a ∘L e.symm.toContinuousLinearMap)) := by
                rw [hS', ContinuousLinearMap.comp_id]
        _ = e.symm.toContinuousLinearMap ∘L
              ((TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) ∘L TauCeti.toeplitz a) ∘L
                e.symm.toContinuousLinearMap) := by rw [ContinuousLinearMap.comp_assoc]
        _ = e.symm.toContinuousLinearMap ∘L
              ((TauCeti.toeplitz a ∘L TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) ∘L
                e.symm.toContinuousLinearMap) := by
                rw [show TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) ∘L TauCeti.toeplitz a =
                  TauCeti.toeplitz a ∘L TauCeti.toeplitz (fourierLp (T :=
                    1) ∞ 1) from hcomm_a.eq.symm]
        _ = (e.symm.toContinuousLinearMap ∘L TauCeti.toeplitz a) ∘L
              (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) ∘L e.symm.toContinuousLinearMap) := by
                simp only [ContinuousLinearMap.comp_assoc]
        _ = TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) ∘L e.symm.toContinuousLinearMap := by
                rw [hS, ContinuousLinearMap.id_comp]
    obtain ⟨b, hb, _⟩ := (TauCeti.existsUnique_toeplitz_eq_iff_commute _).mpr hcomm_inv
    refine (isHardyUnit_iff a).mpr ⟨ha, b.1, b.2, ?_⟩
    apply TauCeti.toeplitz_injective
    have hmul : TauCeti.toeplitz (a * b.1) = TauCeti.toeplitz a ∘L TauCeti.toeplitz b.1 := by
      have hm := map_mul TauCeti.hardyMultiplierHom ⟨a, ha⟩ b
      simpa only [TauCeti.hardyMultiplierHom_apply, ContinuousLinearMap.mul_def,
        Subalgebra.coe_mul] using hm
    have hone : TauCeti.toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
      simpa only [map_one, one_smul] using TauCeti.toeplitz_algebraMap 1
    rw [hmul, hb, hS', hone]
  · intro ha
    obtain ⟨ha_mem, b, hb_mem, hab⟩ := (isHardyUnit_iff a).mp ha
    have hmaps_a := (TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
      ((TauCeti.mem_hardyMultiplierAlgebra_iff a).mp ha_mem)
    have hmaps_b := (TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff b).mpr
      ((TauCeti.mem_hardyMultiplierAlgebra_iff b).mp hb_mem)
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩; exact hmaps_a hf
    · intro f hf
      refine ⟨Lp.multiplicationOperator (E := ℂ) b f, hmaps_b hf, ?_⟩
      change Lp.multiplicationOperator (E := ℂ) a (Lp.multiplicationOperator (E := ℂ) b f) = f
      rw [Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, smul_smul_lp, hab,
        one_smul_lp]

/-! ### Model space as an L² submodule and reproducing kernel at 0 -/

/-- The model space `K_θ` viewed directly as a submodule of `L²(𝕋)`. -/
def modelSubmodule (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  (TauCeti.innerModelSpace θ).map TauCeti.hardySubmodule.subtype

/-- Definitional formula for `HardySpace.modelSubmodule`. -/
theorem modelSubmodule_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSubmodule θ = (TauCeti.innerModelSpace θ).map TauCeti.hardySubmodule.subtype := (rfl)

/-- Membership criterion for `HardySpace.modelSubmodule`. -/
@[simp] theorem mem_modelSubmodule_iff (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ modelSubmodule θ ↔
      ∃ hf : f ∈ TauCeti.hardySubmodule,
        (⟨f, hf⟩ : TauCeti.HardySpace) ∈ TauCeti.innerModelSpace θ := by
  rw [modelSubmodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩
  · rintro ⟨hf, hx⟩; exact ⟨⟨f, hf⟩, hx, rfl⟩

/-- Every model space `modelSubmodule θ` is contained in `TauCeti.hardySubmodule`. -/
theorem modelSubmodule_le_hardySubmodule
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSubmodule θ ≤ TauCeti.hardySubmodule := fun f hf ↦
  ((mem_modelSubmodule_iff θ f).mp hf).1

/-- Canonical linear isometry equivalence between `HardySpace.modelSubmodule θ` and
`TauCeti.innerModelSpace θ`. -/
def modelSubmoduleIso (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSubmodule θ ≃ₗᵢ[ℂ] TauCeti.innerModelSpace θ where
  toFun y :=
    ⟨⟨y.1, ((mem_modelSubmodule_iff θ y.1).mp y.2).1⟩,
      ((mem_modelSubmodule_iff θ y.1).mp y.2).2⟩
  invFun x := ⟨((x : TauCeti.HardySpace) : L2T), (mem_modelSubmodule_iff θ _).mpr ⟨x.1.2, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Coercing `modelSubmoduleIso θ x` to `L²(𝕋)` recovers the underlying `L²` element. -/
@[simp] theorem coe_modelSubmoduleIso (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (x : modelSubmodule θ) :
    ((modelSubmoduleIso θ x : TauCeti.HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := (rfl)

/-- `HardySpace.modelSubmodule θ` is a closed subspace of `L²(𝕋)`. -/
theorem isClosed_modelSubmodule (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsClosed (modelSubmodule θ : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  have hiso : Isometry (fun x : TauCeti.innerModelSpace θ ↦
      ((x : TauCeti.HardySpace) : L2T)) :=
    isometry_subtype_coe.comp isometry_subtype_coe
  have hrange : Set.range (fun x : TauCeti.innerModelSpace θ ↦
      ((x : TauCeti.HardySpace) : L2T)) = (modelSubmodule θ : Set L2T) := by
    ext y
    simp only [Set.mem_range, SetLike.mem_coe, mem_modelSubmodule_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨x.1.property, x.property⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨⟨⟨y, hy1⟩, hy2⟩, rfl⟩⟩
  rw [← hrange]
  exact hiso.isUniformInducing.isComplete_range.isClosed

/-- Every `HardySpace.modelSubmodule θ` is a complete Hilbert subspace of `L²(𝕋)`. -/
instance instCompleteSpaceModelSubmodule (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    CompleteSpace (modelSubmodule θ) :=
  (isClosed_modelSubmodule θ).completeSpace_coe

/-- Kernel description of the model space: `K_θ = ker (T_{θ̄})`. -/
theorem innerModelSpace_eq_ker_toeplitz_star
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (_hθ : TauCeti.IsInnerMultiplier θ) :
    TauCeti.innerModelSpace θ =
      LinearMap.ker (TauCeti.toeplitz (star θ)).toLinearMap := by
  ext f
  rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal, LinearMap.mem_ker]
  constructor
  · intro hf
    apply ext_inner_left ℂ
    intro g
    rw [inner_zero_right]
    change ⟪g, TauCeti.toeplitz (star θ) f⟫_ℂ = 0
    rw [← TauCeti.adjoint_toeplitz θ, ContinuousLinearMap.adjoint_inner_right]
    exact hf _ ⟨g, rfl⟩
  · rintro hf _ ⟨g, rfl⟩
    change ⟪TauCeti.toeplitz θ g, f⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, TauCeti.adjoint_toeplitz θ]
    change ⟪g, (TauCeti.toeplitz (star θ)).toLinearMap f⟫_ℂ = 0
    rw [hf, inner_zero_right]

/-- For an inner multiplier `θ`, `f ∈ K_θ` iff `f ∈ H²` and `star θ • f ∈ (H²)ᗮ`. -/
theorem mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ modelSubmodule θ ↔
      f ∈ TauCeti.hardySubmodule ∧ star θ • f ∈ TauCeti.hardySubmoduleᗮ := by
  rw [mem_modelSubmodule_iff, innerModelSpace_eq_ker_toeplitz_star hθ]
  constructor
  · rintro ⟨hf, hker⟩
    rw [LinearMap.mem_ker] at hker
    exact ⟨hf, (TauCeti.toeplitz_apply_eq_zero_iff (star θ) ⟨f, hf⟩).mp hker⟩
  · rintro ⟨hf, horth⟩
    exact ⟨hf, (LinearMap.mem_ker (f := (TauCeti.toeplitz (star θ)).toLinearMap)).mpr
      ((TauCeti.toeplitz_apply_eq_zero_iff (star θ) ⟨f, hf⟩).mpr horth)⟩

/-- An inner multiplier with nontrivial model space cannot be a scalar constant. -/
theorem not_exists_algebraMap_of_innerModelSpace_ne_bot
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hne : TauCeti.innerModelSpace θ ≠ ⊥) :
    ¬ ∃ c : ℂ, θ = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c := by
  rintro ⟨c, rfl⟩
  have hc : c ≠ 0 := fun h0 ↦ by
    subst h0; rw [map_zero] at hθ; exact TauCeti.not_isInnerMultiplier_zero hθ
  apply hne
  rw [TauCeti.innerModelSpace_def, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hmem : f ∈ LinearMap.range (TauCeti.toeplitz (algebraMap ℂ LinfT c)).toLinearMap :=
    ⟨c⁻¹ • f, by
      change TauCeti.toeplitz (algebraMap ℂ LinfT c) (c⁻¹ • f) = f
      rw [TauCeti.toeplitz_algebraMap, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hf f hmem)

/-- If `θ` is an inner multiplier with nontrivial model space, then `|θ̂(0)| < 1`. -/
theorem norm_fourierCoeff_zero_lt_one_of_innerModelSpace_ne_bot
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hne : TauCeti.innerModelSpace θ ≠ ⊥) :
    ‖fourierCoeff (θ : UnitAddCircle → ℂ) 0‖ < 1 := by
  let f : TauCeti.HardySpace :=
    ⟨AddCircle.lpInftyToLpTwo θ,
      (AddCircle.mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule θ).mp
        hθ.mem_hardyMultiplierAlgebra⟩
  have hf_norm : ‖f‖ = 1 := by
    change ‖AddCircle.lpInftyToLpTwo θ‖ = 1
    have h2 : AddCircle.lpInftyToLpTwo θ = θ • (TauCeti.hardyBasis 0 : L2T) := by
      rw [← lpInftyToLpTwo_one, smul_lpInftyToLpTwo, mul_one]
    rw [h2, ← Lp.multiplicationOperator_apply,
      Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hθ.ae_norm_eq_one]
    simpa only [Submodule.norm_coe] using TauCeti.hardyBasis.orthonormal.1 0
  have hinner_eq : ⟪TauCeti.hardyBasis 0, f⟫_ℂ = fourierCoeff (θ : UnitAddCircle → ℂ) 0 := by
    rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr f 0, Nat.cast_zero]
    exact AddCircle.fourierCoeff_lpInftyToLpTwo θ 0
  have hpyth := TauCeti.norm_sq_eq_norm_inner_hardyBasis_zero_sq_add_norm_adjoint_hardyShift_sq f
  rw [hf_norm, one_pow, hinner_eq] at hpyth
  have hle : ‖fourierCoeff (θ : UnitAddCircle → ℂ) 0‖ ≤ 1 := by
    have hsq : ‖fourierCoeff (θ : UnitAddCircle → ℂ) 0‖ ^ 2 ≤ 1 ^ 2 := by
      nlinarith [sq_nonneg ‖ContinuousLinearMap.adjoint TauCeti.hardyShift f‖]
    nlinarith [norm_nonneg (fourierCoeff (θ : UnitAddCircle → ℂ) 0)]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hadj : ContinuousLinearMap.adjoint TauCeti.hardyShift f = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [heq, one_pow] at hpyth; linarith))
  have hf_eq := TauCeti.eq_inner_hardyBasis_zero_add_hardyShift_adjoint f
  rw [hadj, ContinuousLinearMap.map_zero, add_zero, hinner_eq] at hf_eq
  apply not_exists_algebraMap_of_innerModelSpace_ne_bot hθ hne
  refine ⟨fourierCoeff (θ : UnitAddCircle → ℂ) 0, AddCircle.lpInftyToLpTwo_injective ?_⟩
  rw [lpInftyToLpTwo_algebraMap]
  exact congrArg Subtype.val hf_eq

/-- The reproducing kernel `k₀^θ = 1 - conj(θ̂(0)) • θ` at the origin, viewed in `L∞(𝕋)`. -/
def reproducingKernelZero (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  1 - (starRingEnd ℂ (fourierCoeff (AddCircle.lpInftyToLpTwo θ) 0)) • θ

/-- Definitional formula for `HardySpace.reproducingKernelZero`. -/
theorem reproducingKernelZero_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    reproducingKernelZero θ =
      1 - (starRingEnd ℂ (fourierCoeff (AddCircle.lpInftyToLpTwo θ) 0)) • θ := (rfl)

/-- When `θ` is a nonconstant inner multiplier (`K_θ ≠ ⊥`), `k₀^θ` is a Hardy unit. -/
theorem isHardyUnit_reproducingKernelZero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (hne : TauCeti.innerModelSpace θ ≠ ⊥) :
    IsHardyUnit (reproducingKernelZero θ) := by
  rw [reproducingKernelZero_def, AddCircle.fourierCoeff_lpInftyToLpTwo]
  refine isHardyUnit_one_sub_of_norm_lt_one
    (TauCeti.hardyMultiplierAlgebra.smul_mem hθ.mem_hardyMultiplierAlgebra _) ?_
  rw [norm_smul, Complex.norm_conj, hθ.norm_eq_one, mul_one]
  exact norm_fourierCoeff_zero_lt_one_of_innerModelSpace_ne_bot hθ hne

/-- For every inner multiplier `θ`, `lpInftyToLpTwo (k₀^θ)` lies in `modelSubmodule θ`. -/
theorem lpInftyToLpTwo_reproducingKernelZero_mem_modelSubmodule
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    AddCircle.lpInftyToLpTwo (reproducingKernelZero θ) ∈ modelSubmodule θ := by
  have hk_mem : reproducingKernelZero θ ∈ TauCeti.hardyMultiplierAlgebra :=
    TauCeti.hardyMultiplierAlgebra.sub_mem TauCeti.hardyMultiplierAlgebra.one_mem
      (TauCeti.hardyMultiplierAlgebra.smul_mem hθ.mem_hardyMultiplierAlgebra _)
  refine (mem_modelSubmodule_iff θ _).mpr
    ⟨(AddCircle.mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule _).mp hk_mem, ?_⟩
  rw [innerModelSpace_eq_ker_toeplitz_star hθ, LinearMap.mem_ker]
  change TauCeti.toeplitz (star θ) ⟨AddCircle.lpInftyToLpTwo (reproducingKernelZero θ), _⟩ = 0
  rw [TauCeti.toeplitz_apply_eq_zero_iff, TauCeti.mem_hardySubmodule_orthogonal_iff]
  intro n
  have hprod : star θ • AddCircle.lpInftyToLpTwo (reproducingKernelZero θ) =
      AddCircle.lpInftyToLpTwo (star θ - algebraMap ℂ LinfT
        (starRingEnd ℂ (fourierCoeff (AddCircle.lpInftyToLpTwo θ) 0))) := by
    rw [smul_lpInftyToLpTwo, reproducingKernelZero_def, mul_sub, mul_one, mul_smul_comm,
      star_mul_inner_eq_one hθ, Algebra.algebraMap_eq_smul_one]
  change fourierCoeff (star θ • AddCircle.lpInftyToLpTwo (reproducingKernelZero θ)) (n : ℤ) = 0
  rw [hprod, AddCircle.fourierCoeff_lpInftyToLpTwo, fourierCoeff_sub_lp,
    Lp.fourierCoeff_star, RCLike.star_def, fourierCoeff_algebraMap_lp,
    AddCircle.fourierCoeff_lpInftyToLpTwo]
  by_cases h0 : (n : ℤ) = 0
  · rw [h0, neg_zero, ite_eq_left rfl, sub_self]
  · rw [ite_eq_right h0, sub_zero,
      (TauCeti.mem_hardyMultiplierAlgebra_iff θ).mp hθ.mem_hardyMultiplierAlgebra (-(n : ℤ))
        (by omega), map_zero]

/-! ### Crofoot's multiplier theorem and non-degenerate witnesses -/

private lemma mulOp_apply (a : LinfT) (f : L2T) :
    (Lp.multiplicationOperator (E := ℂ) a).toLinearMap f = a • f :=
  Lp.multiplicationOperator_apply a f

/-- If `θ` is a nonconstant inner multiplier and `b • K_θ ⊆ H²`, then `b ∈ H∞`. -/
theorem mem_hardyMultiplierAlgebra_of_mul_modelSubmodule_subset
    {θ b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) (hne : TauCeti.innerModelSpace θ ≠ ⊥)
    (hb : Submodule.map (Lp.multiplicationOperator (E := ℂ) b).toLinearMap (modelSubmodule θ) ≤
      TauCeti.hardySubmodule) :
    b ∈ TauCeti.hardyMultiplierAlgebra := by
  have hk_mem :
      AddCircle.lpInftyToLpTwo (b * reproducingKernelZero θ) ∈ TauCeti.hardySubmodule := by
    rw [← smul_lpInftyToLpTwo, ← mulOp_apply]
    exact hb ⟨AddCircle.lpInftyToLpTwo (reproducingKernelZero θ),
      lpInftyToLpTwo_reproducingKernelZero_mem_modelSubmodule hθ, rfl⟩
  have hbk_H : b * reproducingKernelZero θ ∈ TauCeti.hardyMultiplierAlgebra :=
    (AddCircle.mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule _).mpr hk_mem
  obtain ⟨_, kinv, hkinv_H, hkk⟩ :=
    (isHardyUnit_iff (reproducingKernelZero θ)).mp (isHardyUnit_reproducingKernelZero hθ hne)
  have hprod : (b * reproducingKernelZero θ) * kinv = b := by
    rw [mul_assoc, hkk, mul_one]
  rw [← hprod]
  exact TauCeti.hardyMultiplierAlgebra.mul_mem hbk_H hkinv_H

private lemma innerModelSpace_ne_bot_of_map_eq
    {θ α : LinfT} (u : LinfTˣ) (hne : TauCeti.innerModelSpace θ ≠ ⊥)
    (heq : Submodule.map (Lp.multiplicationOperator (E := ℂ) (u : LinfT)).toLinearMap
      (modelSubmodule θ) = modelSubmodule α) :
    TauCeti.innerModelSpace α ≠ ⊥ := by
  intro hbot
  apply hne
  rw [eq_bot_iff]
  intro x hx
  have hx_mod : ((x : TauCeti.HardySpace) : L2T) ∈ modelSubmodule θ :=
    (mem_modelSubmodule_iff θ _).mpr ⟨x.property, hx⟩
  have hux_mod : (u : LinfT) • ((x : TauCeti.HardySpace) : L2T) ∈ modelSubmodule α := by
    rw [← heq]
    exact ⟨((x : TauCeti.HardySpace) : L2T), hx_mod, mulOp_apply _ _⟩
  obtain ⟨_, hux_K⟩ := (mem_modelSubmodule_iff α _).mp hux_mod
  rw [hbot, Submodule.mem_bot] at hux_K
  have hux_zero : (u : LinfT) • ((x : TauCeti.HardySpace) : L2T) = 0 := by
    rw [← Submodule.coe_zero (p := TauCeti.hardySubmodule), ← hux_K]
  have h0 : ((u⁻¹ : LinfTˣ) : LinfT) • (0 : L2T) = 0 := by
    rw [← Lp.multiplicationOperator_apply, map_zero]
  have hx_zero : ((x : TauCeti.HardySpace) : L2T) = 0 := by
    calc ((x : TauCeti.HardySpace) : L2T)
          = (1 : LinfT) • ((x : TauCeti.HardySpace) : L2T) := (one_smul_lp _).symm
      _ = (((u⁻¹ : LinfTˣ) : LinfT) * (u : LinfT)) • ((x : TauCeti.HardySpace) : L2T) := by
            rw [u.inv_mul]
      _ = ((u⁻¹ : LinfTˣ) : LinfT) • ((u : LinfT) • ((x : TauCeti.HardySpace) : L2T)) :=
            (smul_smul_lp _ _ _).symm
      _ = ((u⁻¹ : LinfTˣ) : LinfT) • (0 : L2T) := by rw [hux_zero]
      _ = 0 := h0
  exact Subtype.ext (Subtype.ext (by simpa using hx_zero))

private lemma map_inv_modelSubmodule_eq
    {θ α : LinfT} (u : LinfTˣ)
    (heq : Submodule.map (Lp.multiplicationOperator (E := ℂ) (u : LinfT)).toLinearMap
      (modelSubmodule θ) = modelSubmodule α) :
    Submodule.map (Lp.multiplicationOperator (E := ℂ) ((u⁻¹ : LinfTˣ) : LinfT)).toLinearMap
      (modelSubmodule α) = modelSubmodule θ := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    rw [← heq] at hg
    obtain ⟨f, hf, huf⟩ := hg
    rw [mulOp_apply] at huf
    rw [mulOp_apply, ← huf, smul_smul_lp, u.inv_mul, one_smul_lp]
    exact hf
  · intro f hf
    have huf : (u : LinfT) • f ∈ modelSubmodule α := by
      rw [← heq]
      exact ⟨f, hf, mulOp_apply _ _⟩
    refine ⟨(u : LinfT) • f, huf, ?_⟩
    rw [mulOp_apply, smul_smul_lp, u.inv_mul, one_smul_lp]

private lemma fourierLp_neg_one_mul_star :
    fourierLp (T := 1) ∞ (-1) * star (fourierLp (T := 1) ∞ (-1)) = 1 := by
  rw [TauCeti.star_fourierLp, neg_neg]
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) (fourierLp (T := 1) ∞ 1),
    coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) ∞ 1,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hm hm1 h1 ho
  rw [hm, Pi.mul_apply, hm1, h1, ho, Pi.one_apply, TauCeti.fourier_neg_mul_fourier]

private lemma crofoot_aux_mem_hardyMultiplierAlgebra
    {θ α : LinfT} (u : LinfTˣ)
    (hθ : TauCeti.IsInnerMultiplier θ) (hα : TauCeti.IsInnerMultiplier α)
    (hne : TauCeti.innerModelSpace θ ≠ ⊥)
    (heq : Submodule.map (Lp.multiplicationOperator (E := ℂ) (u : LinfT)).toLinearMap
      (modelSubmodule θ) = modelSubmodule α) :
    α * star (u : LinfT) * star θ * ((u⁻¹ : LinfTˣ) : LinfT) ∈
      TauCeti.hardyMultiplierAlgebra := by
  refine mem_hardyMultiplierAlgebra_of_mul_modelSubmodule_subset hθ hne ?_
  rintro _ ⟨f, hf, rfl⟩
  refine modelSubmodule_le_hardySubmodule θ ?_
  let x : TauCeti.innerModelSpace θ := modelSubmoduleIso θ ⟨f, hf⟩
  let cx : TauCeti.innerModelSpace θ := ModelSpace.modelSpaceConjugation θ hθ x
  have hcx_mod : ((cx : TauCeti.HardySpace) : L2T) ∈ modelSubmodule θ :=
    (mem_modelSubmodule_iff θ _).mpr ⟨cx.1.property, cx.property⟩
  have hucx_mod : (u : LinfT) • ((cx : TauCeti.HardySpace) : L2T) ∈ modelSubmodule α := by
    rw [← heq]
    exact ⟨((cx : TauCeti.HardySpace) : L2T), hcx_mod, mulOp_apply _ _⟩
  let y : TauCeti.innerModelSpace α := modelSubmoduleIso α ⟨_, hucx_mod⟩
  let cy : TauCeti.innerModelSpace α := ModelSpace.modelSpaceConjugation α hα y
  have hcy_mod : ((cy : TauCeti.HardySpace) : L2T) ∈ modelSubmodule α :=
    (mem_modelSubmodule_iff α _).mpr ⟨cy.1.property, cy.property⟩
  have hcx_coe : ((cx : TauCeti.HardySpace) : L2T) =
      (θ * fourierLp (T := 1) ∞ (-1)) • star f :=
    ModelSpace.coe_modelSpaceConjugation_eq θ hθ x
  have hcy_coe : ((cy : TauCeti.HardySpace) : L2T) =
      (α * fourierLp (T := 1) ∞ (-1)) • star ((u : LinfT) • ((cx : TauCeti.HardySpace) : L2T)) :=
    ModelSpace.coe_modelSpaceConjugation_eq α hα y
  have hstep1 :
      ((u⁻¹ : LinfTˣ) : LinfT) • ((cy : TauCeti.HardySpace) : L2T) ∈ modelSubmodule θ := by
    rw [← map_inv_modelSubmodule_eq u heq]
    exact ⟨((cy : TauCeti.HardySpace) : L2T), hcy_mod, mulOp_apply _ _⟩
  have hprod : ((u⁻¹ : LinfTˣ) : LinfT) • ((cy : TauCeti.HardySpace) : L2T) =
      (α * star (u : LinfT) * star θ * ((u⁻¹ : LinfTˣ) : LinfT)) • f := by
    rw [hcy_coe, hcx_coe, star_smul_lp, star_smul_lp, star_star,
      smul_smul_lp, smul_smul_lp, smul_smul_lp, star_mul']
    congr 1
    calc _
        = (α * star (u : LinfT) * star θ * ((u⁻¹ : LinfTˣ) : LinfT)) *
            (fourierLp (T := 1) ∞ (-1) * star (fourierLp (T := 1) ∞ (-1))) := by ring
      _ = α * star (u : LinfT) * star θ * ((u⁻¹ : LinfTˣ) : LinfT) := by
            rw [fourierLp_neg_one_mul_star, mul_one]
  rw [mulOp_apply, ← hprod]
  exact hstep1

private lemma smul_smul_lp_complex (c : ℂ) (a : LinfT) (f : L2T) :
    (c • a) • f = c • (a • f) := by
  rw [Algebra.smul_def, ← smul_smul_lp, ← Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_algebraMap, smul_apply, ContinuousLinearMap.id_apply]

private lemma mul_modelSubmodule_subset_of_crofoot
    {θ α : LinfT} (u : LinfTˣ)
    (hθ : TauCeti.IsInnerMultiplier θ) (hα : TauCeti.IsInnerMultiplier α)
    (hu : IsHardyUnit (u : LinfT)) (c : Circle)
    (hc : α * star (u : LinfT) = (c : ℂ) • (θ * (u : LinfT))) :
    Submodule.map (Lp.multiplicationOperator (E := ℂ) (u : LinfT)).toLinearMap
      (modelSubmodule θ) ≤ modelSubmodule α := by
  rintro _ ⟨f, hf, rfl⟩
  rw [mulOp_apply, mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal hα]
  refine ⟨smul_mem_hardySubmodule hu.mem_hardyMultiplierAlgebra
    (modelSubmodule_le_hardySubmodule θ hf), ?_⟩
  set z : ℂ := (c : ℂ)
  have hstar_id : star α * (u : LinfT) =
      (starRingEnd ℂ z) • (star (u : LinfT) * star θ) := by
    have hst := congrArg star hc
    simpa only [star_mul', star_star, star_smul, Complex.star_def, mul_comm (u : LinfT) (star α),
      mul_comm (star θ) (star (u : LinfT))] using hst
  have hθ_orth : star θ • f ∈ TauCeti.hardySubmoduleᗮ :=
    ((mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal hθ f).mp hf).2
  have hu_orth : star (u : LinfT) • (star θ • f) ∈ TauCeti.hardySubmoduleᗮ :=
    star_smul_mem_hardySubmodule_orthogonal hu.mem_hardyMultiplierAlgebra hθ_orth
  have hsmul_eq : star α • ((u : LinfT) • f) =
      (starRingEnd ℂ z) • (star (u : LinfT) • (star θ • f)) := by
    rw [smul_smul_lp, hstar_id, smul_smul_lp_complex, smul_smul_lp]
  rw [hsmul_eq]
  exact TauCeti.hardySubmoduleᗮ.smul_mem _ hu_orth

/-- **Crofoot's theorem**: for a unit `u : L∞(𝕋)ˣ`, inner multipliers `θ, α` with `K_θ ≠ ⊥`,
multiplication by `u` maps `K_θ` onto `K_α` iff `u` is a Hardy unit and
`α * star u = c • (θ * u)` for some unimodular constant `c : Circle`. -/
theorem mul_modelSubmodule_eq_iff_crofoot
    {θ α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ)
    (hθ : TauCeti.IsInnerMultiplier θ) (hα : TauCeti.IsInnerMultiplier α)
    (hne : TauCeti.innerModelSpace θ ≠ ⊥) :
    Submodule.map (Lp.multiplicationOperator (E := ℂ) (u : _)).toLinearMap (modelSubmodule θ) =
        modelSubmodule α ↔
      IsHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ∧
        ∃ c : Circle, α * star (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
          (c : ℂ) • (θ * (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) := by
  constructor
  · intro heq
    have hne_α : TauCeti.innerModelSpace α ≠ ⊥ := innerModelSpace_ne_bot_of_map_eq u hne heq
    have heq_inv := map_inv_modelSubmodule_eq u heq
    have hu_H : (u : LinfT) ∈ TauCeti.hardyMultiplierAlgebra :=
      mem_hardyMultiplierAlgebra_of_mul_modelSubmodule_subset hθ hne
        (heq.le.trans (modelSubmodule_le_hardySubmodule α))
    have huinv_H : ((u⁻¹ : LinfTˣ) : LinfT) ∈ TauCeti.hardyMultiplierAlgebra :=
      mem_hardyMultiplierAlgebra_of_mul_modelSubmodule_subset hα hne_α
        (heq_inv.le.trans (modelSubmodule_le_hardySubmodule θ))
    have hu_unit : IsHardyUnit (u : LinfT) :=
      (isHardyUnit_iff (u : LinfT)).mpr ⟨hu_H, _, huinv_H, u.mul_inv⟩
    set w : LinfT := α * star (u : LinfT) * star θ * ((u⁻¹ : LinfTˣ) : LinfT)
    have hw_H : w ∈ TauCeti.hardyMultiplierAlgebra :=
      crofoot_aux_mem_hardyMultiplierAlgebra u hθ hα hne heq
    have hstarw_H : star w ∈ TauCeti.hardyMultiplierAlgebra := by
      have h1 := crofoot_aux_mem_hardyMultiplierAlgebra u⁻¹ hα hθ hne_α heq_inv
      have hst : star w = θ * star ((u⁻¹ : LinfTˣ) : LinfT) * star α * (u : LinfT) := by
        simp only [w, star_mul', star_star]
        ring
      rwa [hst]
    obtain ⟨c₀, hc₀⟩ := (mem_hardyMultiplierAlgebra_and_star_iff w).mp ⟨hw_H, hstarw_H⟩
    have hw_unit : w * star w = 1 := by
      have hst : star w = star α * (u : LinfT) * θ * star ((u⁻¹ : LinfTˣ) : LinfT) := by
        simp only [w, star_mul', star_star]
      have hu_star : star (u : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT) = 1 := by
        rw [← star_mul', u.mul_inv, star_one]
      rw [hst]
      calc (α * star (u : LinfT) * star θ * ((u⁻¹ : LinfTˣ) : LinfT)) *
            (star α * (u : LinfT) * θ * star ((u⁻¹ : LinfTˣ) : LinfT))
          = (α * star α) * (star θ * θ) * ((u : LinfT) * ((u⁻¹ : LinfTˣ) : LinfT)) *
              (star (u : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT)) := by ring
        _ = 1 := by
              rw [inner_mul_star_eq_one hα, star_mul_inner_eq_one hθ, u.mul_inv, hu_star,
                mul_one, mul_one, mul_one]
    have hc₀_mul : c₀ * starRingEnd ℂ c₀ = 1 := by
      have halg : algebraMap ℂ LinfT (c₀ * starRingEnd ℂ c₀) = algebraMap ℂ LinfT 1 := by
        rw [map_mul, ← hc₀, ← star_algebraMap_lp, ← hc₀, hw_unit, map_one]
      have h2 := congrArg AddCircle.lpInftyToLpTwo halg
      rw [lpInftyToLpTwo_algebraMap, lpInftyToLpTwo_algebraMap, one_smul] at h2
      have h3 := congrArg (fun z : L2T ↦ ⟪(TauCeti.hardyBasis 0 : L2T), z⟫_ℂ) h2
      have horth : ⟪(TauCeti.hardyBasis 0 : L2T), (TauCeti.hardyBasis 0 : L2T)⟫_ℂ = 1 := by
        simpa only [Submodule.coe_inner] using
          (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 0).trans (ite_eq_left rfl)
      simpa only [inner_smul_right, horth, mul_one] using h3
    have hc₀_norm : ‖c₀‖ = 1 := by
      have hsq : ‖c₀‖ ^ 2 = 1 := by
        simpa [Complex.mul_conj', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using
          congrArg Complex.re hc₀_mul
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg c₀])
    let c : Circle := ⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀_norm⟩
    refine ⟨hu_unit, c, ?_⟩
    have hmul : w * (θ * (u : LinfT)) = (c : ℂ) • (θ * (u : LinfT)) := by
      rw [hc₀, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hlhs : w * (θ * (u : LinfT)) = α * star (u : LinfT) := by
      calc (α * star (u : LinfT) * star θ * ((u⁻¹ : LinfTˣ) : LinfT)) * (θ * (u : LinfT))
            = α * star (u : LinfT) * (star θ * θ) * (((u⁻¹ : LinfTˣ) : LinfT) * (u : LinfT)) := by
                ring
        _ = α * star (u : LinfT) := by
              rw [star_mul_inner_eq_one hθ, u.inv_mul, mul_one, mul_one]
    exact hlhs.symm.trans hmul
  · rintro ⟨hu, c, hc⟩
    apply le_antisymm
    · exact mul_modelSubmodule_subset_of_crofoot u hθ hα hu c hc
    · have hc_inv : θ * star ((u⁻¹ : LinfTˣ) : LinfT) =
          ((c⁻¹ : Circle) : ℂ) • (α * ((u⁻¹ : LinfTˣ) : LinfT)) := by
        have hu_star : star (u : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT) = 1 := by
          rw [← star_mul', u.mul_inv, star_one]
        have hmul := congrArg
          (fun x : LinfT ↦ ((c⁻¹ : Circle) : ℂ) • (x * (((u⁻¹ : LinfTˣ) : LinfT) *
            star ((u⁻¹ : LinfTˣ) : LinfT)))) hc
        have hlhs : ((c⁻¹ : Circle) : ℂ) • ((α * star (u : LinfT)) *
            (((u⁻¹ : LinfTˣ) : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT))) =
            ((c⁻¹ : Circle) : ℂ) • (α * ((u⁻¹ : LinfTˣ) : LinfT)) := by
          congr 1
          calc (α * star (u : LinfT)) * (((u⁻¹ : LinfTˣ) : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT))
                = (α * ((u⁻¹ : LinfTˣ) : LinfT)) *
                    (star (u : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT)) := by ring
            _ = α * ((u⁻¹ : LinfTˣ) : LinfT) := by rw [hu_star, mul_one]
        have hrhs : ((c⁻¹ : Circle) : ℂ) • (((c : ℂ) • (θ * (u : LinfT))) *
            (((u⁻¹ : LinfTˣ) : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT))) =
            θ * star ((u⁻¹ : LinfTˣ) : LinfT) := by
          rw [smul_mul_assoc, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
            one_smul]
          calc (θ * (u : LinfT)) * (((u⁻¹ : LinfTˣ) : LinfT) * star ((u⁻¹ : LinfTˣ) : LinfT))
                = θ * ((u : LinfT) * ((u⁻¹ : LinfTˣ) : LinfT)) *
                    star ((u⁻¹ : LinfTˣ) : LinfT) := by ring
            _ = θ * star ((u⁻¹ : LinfTˣ) : LinfT) := by rw [u.mul_inv, mul_one]
        exact ((hlhs.symm.trans hmul).trans hrhs).symm
      have hsub_inv := mul_modelSubmodule_subset_of_crofoot u⁻¹ hα hθ hu.inv c⁻¹ hc_inv
      intro g hg
      have hg_mem : ((u⁻¹ : LinfTˣ) : LinfT) • g ∈ modelSubmodule θ :=
        hsub_inv ⟨g, hg, mulOp_apply _ _⟩
      refine ⟨((u⁻¹ : LinfTˣ) : LinfT) • g, hg_mem, ?_⟩
      rw [mulOp_apply, smul_smul_lp, u.mul_inv, one_smul_lp]

/-- **Crofoot's theorem (Hardy-unit factor form)**: for `u : L∞(𝕋)ˣ`, inner multipliers `θ, α`
with `K_θ ≠ ⊥`, multiplication by `u` maps `K_θ` onto `K_α` iff `u` is a Hardy unit and
`u = star θ * α * star h` for some Hardy unit `h`. -/
theorem mul_modelSubmodule_eq_iff_exists_isHardyUnit
    {θ α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ)
    (hθ : TauCeti.IsInnerMultiplier θ) (hα : TauCeti.IsInnerMultiplier α)
    (hne : TauCeti.innerModelSpace θ ≠ ⊥) :
    Submodule.map (Lp.multiplicationOperator (E := ℂ) (u : _)).toLinearMap (modelSubmodule θ) =
        modelSubmodule α ↔
      IsHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ∧
        ∃ h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
          IsHardyUnit h ∧
            (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = star θ * α * star h := by
  constructor
  · intro heq
    obtain ⟨hu, c, hc⟩ := (mul_modelSubmodule_eq_iff_crofoot u hθ hα hne).mp heq
    set z : ℂ := (c : ℂ)
    have hz_ne : z ≠ 0 := Circle.coe_ne_zero c
    have hz_conj : starRingEnd ℂ z * z = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]
    refine ⟨hu, z • (u : LinfT), ?_, ?_⟩
    · have halg : z • (u : LinfT) = algebraMap ℂ LinfT z * (u : LinfT) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [halg]
      exact (isHardyUnit_algebraMap hz_ne).mul hu
    · rw [star_smul, Complex.star_def]
      calc (u : LinfT)
            = (starRingEnd ℂ z * z) • ((star θ * θ) * (u : LinfT)) := by
                rw [hz_conj, star_mul_inner_eq_one hθ, one_mul, one_smul]
        _ = (starRingEnd ℂ z) • (star θ * (z • (θ * (u : LinfT)))) := by
              rw [mul_smul_comm, smul_smul, mul_assoc]
        _ = (starRingEnd ℂ z) • (star θ * (α * star (u : LinfT))) := by rw [← hc]
        _ = star θ * α * ((starRingEnd ℂ z) • star (u : LinfT)) := by
              rw [← smul_mul_assoc, ← mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  · rintro ⟨hu, h, hh, heq_u⟩
    obtain ⟨_, h', hh'_H, hhh'⟩ := (isHardyUnit_iff h).mp hh
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      rw [mulOp_apply, mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal hα]
      refine ⟨smul_mem_hardySubmodule hu.mem_hardyMultiplierAlgebra
        (modelSubmodule_le_hardySubmodule θ hf), ?_⟩
      have hstar_id : star α * (u : LinfT) = star h * star θ := by
        calc star α * (u : LinfT)
              = star α * (star θ * α * star h) := by rw [heq_u]
          _ = (star α * α) * (star θ * star h) := by ring
          _ = star h * star θ := by rw [star_mul_inner_eq_one hα, one_mul, mul_comm]
      have hθ_orth : star θ • f ∈ TauCeti.hardySubmoduleᗮ :=
        ((mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal hθ f).mp hf).2
      rw [smul_smul_lp, hstar_id, ← smul_smul_lp]
      exact star_smul_mem_hardySubmodule_orthogonal hh.mem_hardyMultiplierAlgebra hθ_orth
    · intro g hg
      have hinv_mem : ((u⁻¹ : LinfTˣ) : LinfT) • g ∈ modelSubmodule θ := by
        rw [mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal hθ]
        refine ⟨smul_mem_hardySubmodule (hu.inv_mem_hardyMultiplierAlgebra u)
          (modelSubmodule_le_hardySubmodule α hg), ?_⟩
        have hstar_id : star θ * ((u⁻¹ : LinfTˣ) : LinfT) = star h' * star α := by
          have hh_star : star h * star h' = 1 := by
            rw [← star_mul', hhh', star_one]
          calc star θ * ((u⁻¹ : LinfTˣ) : LinfT)
                = star θ * ((u⁻¹ : LinfTˣ) : LinfT) * (α * star α) * (star h * star h') := by
                    rw [inner_mul_star_eq_one hα, hh_star, mul_one, mul_one]
            _ = (((u⁻¹ : LinfTˣ) : LinfT) * (star θ * α * star h) * star h') * star α := by ring
            _ = (((u⁻¹ : LinfTˣ) : LinfT) * (u : LinfT) * star h') * star α := by rw [← heq_u]
            _ = star h' * star α := by rw [u.inv_mul, one_mul]
        have hα_orth : star α • g ∈ TauCeti.hardySubmoduleᗮ :=
          ((mem_modelSubmodule_iff_hardy_and_star_mul_mem_orthogonal hα g).mp hg).2
        rw [smul_smul_lp, hstar_id, ← smul_smul_lp]
        exact star_smul_mem_hardySubmodule_orthogonal hh'_H hα_orth
      refine ⟨((u⁻¹ : LinfTˣ) : LinfT) • g, hinv_mem, ?_⟩
      rw [mulOp_apply, smul_smul_lp, u.mul_inv, one_smul_lp]

private lemma hardyBasis_zero_mem_innerModelSpace_fourierLp_one :
    TauCeti.hardyBasis 0 ∈ TauCeti.innerModelSpace (fourierLp (T := 1) ∞ 1) := by
  have hz : TauCeti.IsInnerMultiplier (fourierLp (T := 1) ∞ 1) := by
    simpa using TauCeti.isInnerMultiplier_fourierLp_natCast 1
  rw [innerModelSpace_eq_ker_toeplitz_star hz, LinearMap.mem_ker]
  change TauCeti.toeplitz (star (fourierLp (T := 1) ∞ 1)) (TauCeti.hardyBasis 0) = 0
  rw [TauCeti.star_fourierLp, TauCeti.toeplitz_apply_eq_zero_iff,
    TauCeti.mem_hardySubmodule_orthogonal_iff]
  intro n
  rw [TauCeti.fourierCoeff_fourierLp_smul, sub_neg_eq_add, TauCeti.coe_hardyBasis 0,
    coe_fourierBasis, Nat.cast_zero, TauCeti.fourierCoeff_fourierLp 2 0 ((n : ℤ) + 1),
    ite_eq_right (fun h ↦ by omega)]

/-- The model space `K_z` for the coordinate inner function `z = fourierLp ∞ 1` is nontrivial
(it contains `TauCeti.hardyBasis 0`). -/
theorem innerModelSpace_fourierLp_one_ne_bot :
    TauCeti.innerModelSpace (fourierLp (T := 1) ∞ 1) ≠ ⊥ := by
  intro hbot
  have hmem := hardyBasis_zero_mem_innerModelSpace_fourierLp_one
  rw [hbot, Submodule.mem_bot] at hmem
  exact TauCeti.hardyBasis.orthonormal.ne_zero 0 hmem

/-- Non-degenerate concrete Hardy unit witness: `1 - (1 / 2) • fourierLp ∞ 1` is a nonconstant
Hardy unit in `H∞(𝕋)`. -/
theorem isHardyUnit_one_sub_half_fourierLp_one_witness :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
      1 - (1 / 2 : ℂ) • fourierLp (T := 1) ∞ 1
    IsHardyUnit a ∧
      ¬ ∃ c : ℂ, a = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c := by
  intro a
  have hz_mem : fourierLp (T := 1) ∞ 1 ∈ TauCeti.hardyMultiplierAlgebra :=
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr (by omega)
  have hhalf_mem : (1 / 2 : ℂ) • fourierLp (T := 1) ∞ 1 ∈ TauCeti.hardyMultiplierAlgebra :=
    TauCeti.hardyMultiplierAlgebra.smul_mem hz_mem (1 / 2 : ℂ)
  have hnorm_z : ‖fourierLp (T := 1) ∞ 1‖ ≤ 1 := by simp
  have hnorm_half : ‖(1 / 2 : ℂ) • fourierLp (T := 1) ∞ 1‖ < 1 := by
    rw [norm_smul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    linarith
  refine ⟨isHardyUnit_one_sub_of_norm_lt_one hhalf_mem hnorm_half, ?_⟩
  rintro ⟨c, hc⟩
  have hfc := congrArg (fun f : LinfT ↦ fourierCoeff (f : UnitAddCircle → ℂ) 1) hc
  have hfc_lhs : fourierCoeff (a : UnitAddCircle → ℂ) 1 = -(1 / 2 : ℂ) := by
    rw [fourierCoeff_sub_lp, fourierCoeff_smul_lp]
    have h1_fc : fourierCoeff ((1 : LinfT) : UnitAddCircle → ℂ) 1 = 0 := by
      have h1_alg : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
      rw [h1_alg, fourierCoeff_algebraMap_lp, ite_eq_right (fun h ↦ by omega)]
    have hz_fc : fourierCoeff ((fourierLp (T := 1) ∞ 1 : LinfT) : UnitAddCircle → ℂ) 1 = 1 := by
      rw [← AddCircle.fourierCoeff_lpInftyToLpTwo]
      have hz2 : AddCircle.lpInftyToLpTwo (fourierLp (T := 1) ∞ 1) = fourierLp (T := 1) 2 1 := by
        apply Lp.ext
        filter_upwards [AddCircle.coeFn_lpInftyToLpTwo (fourierLp (T := 1) ∞ 1),
          coeFn_fourierLp (T := 1) ∞ 1, coeFn_fourierLp (T := 1) 2 1] with t h1 h2 h3
        rw [h1, h2, h3]
      rw [hz2, TauCeti.fourierCoeff_fourierLp 2 1 1, ite_eq_left rfl]
    rw [h1_fc, hz_fc, mul_one, zero_sub]
  have hfc_rhs : fourierCoeff ((algebraMap ℂ LinfT c : LinfT) : UnitAddCircle → ℂ) 1 = 0 := by
    rw [fourierCoeff_algebraMap_lp, ite_eq_right (fun h ↦ by omega)]
  rw [hfc_lhs, hfc_rhs] at hfc
  norm_num at hfc

end HardySpace


