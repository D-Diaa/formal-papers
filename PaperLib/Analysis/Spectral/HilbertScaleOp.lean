module

public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Spectral Scale Embeddings, Fractional Powers, and Skew-Adjoint Conjugation

Operators acting between fractional Hilbert scales `HilbertBasis.HilbertScale`, together with
skew-adjoint one-parameter orthogonal groups and completing-the-square conjugation identities on
real Hilbert spaces.

## Main declarations

- **Scale embeddings and Rellich–Kondrachov spectral compactness** (`HilbertBasis.HilbertScale`):
  `inclusionCLM`, `inclusionCLM_def`, `val_inclusionCLM_apply`, `norm_inclusionCLM_le`,
  `inclusionCLM_injective`, `inclusionCLM_comp`, `inclusionCLM_refl`,
  `isCompactOperator_inclusionCLM`, `isCompactOperator_inclusionCLM_comp`,
  `not_isCompactOperator_inclusionCLM_self`.
- **Fractional spectral power equivalences and operator conjugation**
  (`HilbertBasis.HilbertScale`): `powerEquiv`, `powerEquiv_def`, `repr_powerEquiv_apply`,
  `repr_powerEquiv_symm_apply`, `powerEquiv_basis`, `powerEquiv_zero`, `powerEquiv_trans`,
  `inner_powerEquiv_eq_inner_scale`, `conjPowerEquiv`, `conjPowerEquiv_def`,
  `conjPowerEquiv_apply`, `norm_conjPowerEquiv`, `isCompactOperator_conjPowerEquiv_iff`,
  `adjoint_conjPowerEquiv`.
- **Skew-adjoint one-parameter orthogonal groups and completing the square**
  (`ContinuousLinearMap`): `adjoint_eq_neg_iff_skewSymmetric`, `adjoint_eq_neg_of_skewSymmetric`,
  `exp_smul_comm_self`, `inner_exp_smul_of_skewSymmetric`, `norm_exp_smul_of_skewSymmetric`,
  `hasDerivAt_exp_smul_apply`, `skewSymmetric_complete_square`.
- **Concrete non-vacuity and sharpness witnesses**:
  `HilbertBasis.HilbertScale.isCompactOperator_inclusionCLM_stdL2`,
  `HilbertBasis.HilbertScale.not_isCompactOperator_inclusionCLM_stdL2_self`,
  `ContinuousLinearMap.skewRotation2D`,
  `ContinuousLinearMap.skewSymmetric_complete_square_rotation2D_witness`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal RealInnerProductSpace lp

/-! ### 1. Continuous Scale Embeddings and Rellich–Kondrachov Spectral Compactness -/

namespace HilbertBasis

namespace HilbertScale

section ScaleInclusion

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous linear inclusion $\mathbb{H}^q \hookrightarrow \mathbb{H}^p$ for exponents
`p ≤ q` when the spectral weights satisfy `c ≤ eigval i` for a positive constant `c`. -/
noncomputable def inclusionCLM (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hpq : p ≤ q) :
    HilbertScale b eigval heig q →L[ℝ] HilbertScale b eigval heig p :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, u.mem.mono hc hlow hpq⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (c ^ (p - q))
    fun u ↦ by
      rw [norm_eq_hilbertScaleNorm, norm_eq_hilbertScaleNorm]
      exact b.hilbertScaleNorm_le_mul_of_le hc hlow hpq u.mem

/-- Definitional formula for `inclusionCLM` on elements of `HilbertScale`. -/
theorem inclusionCLM_def (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hpq : p ≤ q) (u : HilbertScale b eigval heig q) :
    inclusionCLM b eigval heig hc hlow hpq u = ⟨u.val, u.mem.mono hc hlow hpq⟩ :=
  rfl

/-- Applying `inclusionCLM` preserves the underlying vector in `H`. -/
@[simp, grind =]
theorem val_inclusionCLM_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hpq : p ≤ q) (u : HilbertScale b eigval heig q) :
    (inclusionCLM b eigval heig hc hlow hpq u).val = u.val :=
  rfl

/-- Operator norm bound `‖inclusionCLM‖ ≤ c ^ (p - q)` for `p ≤ q` and `c ≤ eigval i`. -/
theorem norm_inclusionCLM_le (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hpq : p ≤ q) :
    ‖inclusionCLM b eigval heig hc hlow hpq‖ ≤ c ^ (p - q) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hc.le _) _

/-- The scale inclusion `inclusionCLM` is injective. -/
theorem inclusionCLM_injective (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hpq : p ≤ q) :
    Function.Injective (inclusionCLM b eigval heig hc hlow hpq) := by
  intro u v huv
  exact HilbertScale.ext (congrArg (HilbertScale.val (p := p)) huv)

/-- Functoriality of scale inclusions: composing `ℍ^r ↪ ℍ^q` with `ℍ^q ↪ ℍ^p` equals
`ℍ^r ↪ ℍ^p`. -/
theorem inclusionCLM_comp (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p q r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusionCLM b eigval heig hc hlow hpq).comp (inclusionCLM b eigval heig hc hlow hqr) =
      inclusionCLM b eigval heig hc hlow (hpq.trans hqr) := by
  ext u
  rfl

/-- The scale inclusion for `p ≤ p` is the identity operator on `ℍ^p`. -/
@[simp]
theorem inclusionCLM_refl (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) :
    inclusionCLM b eigval heig hc hlow (le_refl p) =
      ContinuousLinearMap.id ℝ (HilbertScale b eigval heig p) := by
  ext u
  rfl

/-- Rellich–Kondrachov spectral compactness: if `0 ≤ p < q`, `c ≤ eigval i` for some `c > 0`,
and `eigval i → ∞` along `Filter.cofinite`, then the scale inclusion
`inclusionCLM : ℍ^q →L[ℝ] ℍ^p` is a compact linear operator. -/
theorem isCompactOperator_inclusionCLM (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpq : p < q) (htend : Tendsto eigval cofinite atTop) :
    IsCompactOperator (inclusionCLM b eigval heig hc hlow hpq.le) := by
  have hq : 0 ≤ q := hp.trans hpq.le
  let e_p := toLpEquiv b eigval heig hc hlow hp
  let e_q := toLpEquiv b eigval heig hc hlow hq
  let μ : ι → ℝ := fun i ↦ (eigval i) ^ (p - q)
  have hμ_mem : Memℓp μ ∞ := by
    refine memℓp_infty ⟨c ^ (p - q), ?_⟩
    rintro _ ⟨i, rfl⟩
    change ‖(eigval i) ^ (p - q)‖ ≤ c ^ (p - q)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (heig i).le _)]
    exact Real.rpow_le_rpow_of_nonpos hc (hlow i) (by linarith)
  let d : ℓ^∞(ι, ℝ) := ⟨μ, hμ_mem⟩
  have hμ_zero : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (-(q - p))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hpq)
    have hcomp : Tendsto μ cofinite (𝓝 0) := by
      simpa only [μ, Function.comp_def, neg_sub] using hpow.comp htend
    simpa only [d, norm_zero] using hcomp.norm
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) d) :=
    lp.isCompactOperator_diagonalCLM d hμ_zero
  have hfactor :
      inclusionCLM b eigval heig hc hlow hpq.le =
        e_p.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((lp.diagonalCLM (p := 2) d).comp e_q.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext1 u
    apply e_p.injective
    ext i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
      lp.diagonalCLM_apply, e_p, e_q, d, μ, toLpEquiv_apply, val_inclusionCLM_apply]
    rw [← mul_assoc, ← Real.rpow_add (heig i)]
    congr 2
    ring
  rw [hfactor]
  exact (hdiag.comp_clm e_q.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    e_p.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Boundedness-to-compactness transfer across spectral scale levels: composing any bounded linear
operator into `ℍ^q` with the strict scale embedding `ℍ^q ↪ ℍ^p` (`0 ≤ p < q`, `eigval → ∞`)
yields a compact operator. -/
theorem isCompactOperator_inclusionCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (heig : ∀ i, 0 < eigval i)
    {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hp : 0 ≤ p) (hpq : p < q)
    (htend : Tendsto eigval cofinite atTop) (T : E →L[ℝ] HilbertScale b eigval heig q) :
    IsCompactOperator ((inclusionCLM b eigval heig hc hlow hpq.le).comp T) :=
  (isCompactOperator_inclusionCLM b eigval heig hc hlow hp hpq htend).comp_clm T

/-- Sharpness of the strict exponent gap `p < q` in Rellich–Kondrachov compactness: on an
infinite index set `ι`, the self-inclusion `inclusionCLM` at `p = q` is the identity on an
infinite-dimensional Hilbert scale space and is therefore not compact. -/
theorem not_isCompactOperator_inclusionCLM_self [Infinite ι] (b : HilbertBasis ι ℝ H)
    (eigval : ι → ℝ) (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ eigval i) :
    ¬ IsCompactOperator (inclusionCLM b eigval heig hc hlow (le_refl p)) := by
  rw [inclusionCLM_refl]
  intro hcomp
  have hfin : FiniteDimensional ℝ (HilbertScale b eigval heig p) :=
    isCompactOperator_id_iff_finiteDimensional.mp hcomp
  let valLM : HilbertScale b eigval heig p →ₗ[ℝ] H :=
    { toFun := HilbertScale.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hli : LinearIndependent ℝ
      (fun i : ι ↦ (⟨b i, b.memHilbertScale_basis eigval p i⟩ :
        HilbertScale b eigval heig p)) := by
    refine LinearIndependent.of_comp valLM ?_
    simpa only [Function.comp_def, valLM, LinearMap.coe_mk, AddHom.coe_mk] using
      b.orthonormal.linearIndependent
  have hinf : Cardinal.aleph0 ≤ Cardinal.lift (Module.rank ℝ (HilbertScale b eigval heig p)) := by
    have h1 := Cardinal.lift_le.mpr (Cardinal.aleph0_le_mk ι)
    rw [Cardinal.lift_aleph0] at h1
    exact h1.trans hli.cardinal_lift_le_rank
  have hlt : Cardinal.lift (Module.rank ℝ (HilbertScale b eigval heig p)) < Cardinal.aleph0 := by
    have h2 := Cardinal.lift_lt.mpr (Module.rank_lt_aleph0_iff.mpr hfin)
    rwa [Cardinal.lift_aleph0] at h2
  exact hinf.not_gt hlt

end ScaleInclusion

/-! ### 2. Fractional Spectral Power Equivalences and Scale-Shifted Operator Conjugation -/

section FractionalPower

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fractional spectral power isometric equivalence `ℍ^(p + r) ≃ₗᵢ[ℝ] ℍ^p` multiplying the `i`-th
basis coordinate by `(eigval i) ^ r`, constructed by composing `toLpEquiv` across scale levels
for `0 ≤ p` and `0 ≤ p + r`. -/
noncomputable def powerEquiv (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r) :
    HilbertScale b eigval heig (p + r) ≃ₗᵢ[ℝ] HilbertScale b eigval heig p :=
  (toLpEquiv b eigval heig hc hlow hpr).trans (toLpEquiv b eigval heig hc hlow hp).symm

/-- Definitional factorization of `powerEquiv` via `toLpEquiv`. -/
theorem powerEquiv_def (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r) :
    powerEquiv b eigval heig hc hlow hp hpr =
      (toLpEquiv b eigval heig hc hlow hpr).trans (toLpEquiv b eigval heig hc hlow hp).symm :=
  rfl

/-- Applying `powerEquiv` multiplies the `i`-th Hilbert basis coordinate by `(eigval i) ^ r`. -/
@[simp, grind =]
theorem repr_powerEquiv_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r) (u : HilbertScale b eigval heig (p + r)) (i : ι) :
    b.repr (powerEquiv b eigval heig hc hlow hp hpr u).val i =
      (eigval i) ^ r * b.repr u.val i := by
  rw [powerEquiv_def, LinearIsometryEquiv.trans_apply, repr_toLpEquiv_symm, toLpEquiv_apply,
    ← mul_assoc, ← Real.rpow_add (heig i)]
  congr 2
  ring

/-- Applying `(powerEquiv).symm` multiplies the `i`-th Hilbert basis coordinate by
`(eigval i) ^ (-r)`. -/
@[simp, grind =]
theorem repr_powerEquiv_symm_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r) (v : HilbertScale b eigval heig p) (i : ι) :
    b.repr ((powerEquiv b eigval heig hc hlow hp hpr).symm v).val i =
      (eigval i) ^ (-r) * b.repr v.val i := by
  have hsymm :
      (powerEquiv b eigval heig hc hlow hp hpr).symm v =
        (toLpEquiv b eigval heig hc hlow hpr).symm (toLpEquiv b eigval heig hc hlow hp v) :=
    rfl
  rw [hsymm, repr_toLpEquiv_symm, toLpEquiv_apply, ← mul_assoc, ← Real.rpow_add (heig i)]
  congr 2
  ring

/-- Action of `powerEquiv` on Hilbert basis vectors: `b i ↦ (eigval i) ^ r • b i`. -/
@[simp, grind =]
theorem powerEquiv_basis (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r) (i : ι) :
    powerEquiv b eigval heig hc hlow hp hpr ⟨b i, b.memHilbertScale_basis eigval (p + r) i⟩ =
      (eigval i) ^ r • ⟨b i, b.memHilbertScale_basis eigval p i⟩ := by
  classical
  ext
  apply b.repr.injective
  ext j
  simp only [repr_powerEquiv_apply, val_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

/-- At exponent `r = 0`, `powerEquiv` acts as the identity on underlying vectors in `H`. -/
theorem powerEquiv_zero (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hp0 : 0 ≤ p + 0) (u : HilbertScale b eigval heig (p + 0)) :
    (powerEquiv b eigval heig hc hlow hp hp0 u).val = u.val := by
  apply b.repr.injective
  ext i
  rw [repr_powerEquiv_apply, Real.rpow_zero, one_mul]

/-- Group composition law for fractional spectral powers: applying `powerEquiv` of order `r₂`
followed by `powerEquiv` of order `r₁` equals `powerEquiv` of order `r₁ + r₂`. -/
theorem powerEquiv_trans (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r₁ r₂ : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr₁ : 0 ≤ p + r₁) (hpr₁₂ : 0 ≤ p + r₁ + r₂) (hpr_sum : 0 ≤ p + (r₁ + r₂))
    (u : HilbertScale b eigval heig (p + r₁ + r₂)) :
    powerEquiv b eigval heig hc hlow hp hpr₁
        (powerEquiv b eigval heig hc hlow hpr₁ hpr₁₂ u) =
      powerEquiv b eigval heig hc hlow hp hpr_sum
        ⟨u.val, by simpa only [add_assoc] using u.mem⟩ := by
  ext
  apply b.repr.injective
  ext i
  rw [repr_powerEquiv_apply, repr_powerEquiv_apply, repr_powerEquiv_apply, ← mul_assoc,
    ← Real.rpow_add (heig i)]

/-- Isometric inner-product identity across spectral scale levels:
`⟪u, v⟫_{ℍ^(p+r)} = ⟪powerEquiv u, powerEquiv v⟫_{ℍ^p}`. -/
theorem inner_powerEquiv_eq_inner_scale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r) (u v : HilbertScale b eigval heig (p + r)) :
    ⟪u, v⟫ =
      ⟪powerEquiv b eigval heig hc hlow hp hpr u,
        powerEquiv b eigval heig hc hlow hp hpr v⟫ :=
  ((powerEquiv b eigval heig hc hlow hp hpr).inner_map_map u v).symm

/-- Conjugation of a bounded operator `T : ℍ^p →L[ℝ] ℍ^p` by the fractional power isometry
`powerEquiv : ℍ^(p+r) ≃ₗᵢ[ℝ] ℍ^p`, yielding a unitarily equivalent operator on `ℍ^(p+r)`. -/
noncomputable def conjPowerEquiv (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r)
    (T : HilbertScale b eigval heig p →L[ℝ] HilbertScale b eigval heig p) :
    HilbertScale b eigval heig (p + r) →L[ℝ] HilbertScale b eigval heig (p + r) :=
  let e := powerEquiv b eigval heig hc hlow hp hpr
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional formula for `conjPowerEquiv`. -/
theorem conjPowerEquiv_def (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r)
    (T : HilbertScale b eigval heig p →L[ℝ] HilbertScale b eigval heig p) :
    conjPowerEquiv b eigval heig hc hlow hp hpr T =
      let e := powerEquiv b eigval heig hc hlow hp hpr
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap) :=
  rfl

/-- Evaluation of `conjPowerEquiv` on a vector `u ∈ ℍ^(p+r)`. -/
@[simp, grind =]
theorem conjPowerEquiv_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r)
    (T : HilbertScale b eigval heig p →L[ℝ] HilbertScale b eigval heig p)
    (u : HilbertScale b eigval heig (p + r)) :
    conjPowerEquiv b eigval heig hc hlow hp hpr T u =
      (powerEquiv b eigval heig hc hlow hp hpr).symm
        (T (powerEquiv b eigval heig hc hlow hp hpr u)) :=
  rfl

/-- Conjugation by `powerEquiv` preserves operator norm. -/
theorem norm_conjPowerEquiv (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r)
    (T : HilbertScale b eigval heig p →L[ℝ] HilbertScale b eigval heig p) :
    ‖conjPowerEquiv b eigval heig hc hlow hp hpr T‖ = ‖T‖ := by
  let e := powerEquiv b eigval heig hc hlow hp hpr
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ ?_
    rw [conjPowerEquiv_apply, e.symm.norm_map, ← e.norm_map u]
    exact T.le_opNorm (e u)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv := (conjPowerEquiv b eigval heig hc hlow hp hpr T).le_opNorm (e.symm v)
    rw [conjPowerEquiv_apply] at hv
    simpa only [e, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] using hv

/-- Conjugation by `powerEquiv` preserves compactness of operators. -/
theorem isCompactOperator_conjPowerEquiv_iff (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r)
    (T : HilbertScale b eigval heig p →L[ℝ] HilbertScale b eigval heig p) :
    IsCompactOperator (conjPowerEquiv b eigval heig hc hlow hp hpr T) ↔
      IsCompactOperator T := by
  let e := powerEquiv b eigval heig hc hlow hp hpr
  constructor
  · intro hcomp
    have hT : T = e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((conjPowerEquiv b eigval heig hc hlow hp hpr T).comp
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      ext1 v
      simp [e]
    rw [hT]
    exact (hcomp.comp_clm e.symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      e.toContinuousLinearEquiv.toContinuousLinearMap
  · intro hcomp
    rw [conjPowerEquiv_def]
    exact (hcomp.comp_clm e.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Conjugation by `powerEquiv` commutes with the Hilbert-space adjoint. -/
theorem adjoint_conjPowerEquiv (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (hpr : 0 ≤ p + r)
    [CompleteSpace (HilbertScale b eigval heig p)]
    [CompleteSpace (HilbertScale b eigval heig (p + r))]
    (T : HilbertScale b eigval heig p →L[ℝ] HilbertScale b eigval heig p) :
    ContinuousLinearMap.adjoint (conjPowerEquiv b eigval heig hc hlow hp hpr T) =
      conjPowerEquiv b eigval heig hc hlow hp hpr (ContinuousLinearMap.adjoint T) := by
  let e := powerEquiv b eigval heig hc hlow hp hpr
  have he_adj :
      ContinuousLinearMap.adjoint e.toContinuousLinearEquiv.toContinuousLinearMap =
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    e.adjoint_eq_symm
  have hes_adj :
      ContinuousLinearMap.adjoint e.symm.toContinuousLinearEquiv.toContinuousLinearMap =
        e.toContinuousLinearEquiv.toContinuousLinearMap :=
    e.symm.adjoint_eq_symm
  rw [conjPowerEquiv_def, conjPowerEquiv_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, he_adj, hes_adj, ContinuousLinearMap.comp_assoc]

end FractionalPower

end HilbertScale

end HilbertBasis

/-! ### 3. Skew-Adjoint One-Parameter Orthogonal Groups and Completing the Square -/

namespace ContinuousLinearMap

section ExpCommute

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The one-parameter group `NormedSpace.exp (t • A)` commutes with its generator `A`. -/
theorem exp_smul_comm_self (A : H →L[ℝ] H) (t : ℝ) (x : H) :
    NormedSpace.exp (t • A) (A x) = A (NormedSpace.exp (t • A) x) := by
  have hcomm : Commute (NormedSpace.exp (t • A)) A :=
    ((Commute.refl A).smul_left t).exp_left
  exact congrArg (fun T : H →L[ℝ] H ↦ T x) hcomm.eq

end ExpCommute

section SkewSymmetricGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded operator `A` on a complete real Hilbert space satisfies `A† = -A` if and only if
`⟪A x, y⟫ = -⟪x, A y⟫` for all `x, y : H`. -/
theorem adjoint_eq_neg_iff_skewSymmetric (A : H →L[ℝ] H) :
    ContinuousLinearMap.adjoint A = -A ↔ ∀ x y : H, ⟪A x, y⟫ = -⟪x, A y⟫ := by
  constructor
  · intro hA x y
    rw [← A.adjoint_inner_right, hA, neg_apply, inner_neg_right]
  · intro hA
    ext1 x
    apply ext_inner_left ℝ
    intro y
    rw [A.adjoint_inner_right, neg_apply, inner_neg_right, hA y x]

/-- Skew-symmetry `∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫` implies `A† = -A`. -/
theorem adjoint_eq_neg_of_skewSymmetric {A : H →L[ℝ] H}
    (hA : ∀ x y : H, ⟪A x, y⟫ = -⟪x, A y⟫) :
    ContinuousLinearMap.adjoint A = -A :=
  (adjoint_eq_neg_iff_skewSymmetric A).mpr hA

/-- If `A : H →L[ℝ] H` is skew-symmetric on a complete real Hilbert space, then
`NormedSpace.exp (t • A)` preserves the inner product for every `t : ℝ`. -/
theorem inner_exp_smul_of_skewSymmetric {A : H →L[ℝ] H}
    (hA : ∀ x y : H, ⟪A x, y⟫ = -⟪x, A y⟫) (t : ℝ) (x y : H) :
    ⟪NormedSpace.exp (t • A) x, NormedSpace.exp (t • A) y⟫ = ⟪x, y⟫ := by
  let f : ℝ → ℝ := fun s ↦ ⟪NormedSpace.exp (s • A) x, NormedSpace.exp (s • A) y⟫
  have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hx : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) x)
        (A (NormedSpace.exp (s • A) x)) s := by
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using
        (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s x)
    have hy : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) y)
        (A (NormedSpace.exp (s • A) y)) s := by
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using
        (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s y)
    have hinner := HasDerivAt.inner ℝ hx hy
    have hzero : ⟪NormedSpace.exp (s • A) x, A (NormedSpace.exp (s • A) y)⟫ +
        ⟪A (NormedSpace.exp (s • A) x), NormedSpace.exp (s • A) y⟫ = 0 := by
      rw [hA (NormedSpace.exp (s • A) x) (NormedSpace.exp (s • A) y), add_neg_cancel]
    rwa [hzero] at hinner
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  simpa only [f, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] using hconst

/-- If `A : H →L[ℝ] H` is skew-symmetric on a complete real Hilbert space, then
`NormedSpace.exp (t • A)` is an isometry for every `t : ℝ`. -/
theorem norm_exp_smul_of_skewSymmetric {A : H →L[ℝ] H}
    (hA : ∀ x y : H, ⟪A x, y⟫ = -⟪x, A y⟫) (t : ℝ) (x : H) :
    ‖NormedSpace.exp (t • A) x‖ = ‖x‖ := by
  have hsq : ‖NormedSpace.exp (t • A) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_exp_smul_of_skewSymmetric hA t x x]
  nlinarith [norm_nonneg (NormedSpace.exp (t • A) x), norm_nonneg x]

/-- Product-rule derivative of the conjugated curve `s ↦ NormedSpace.exp ((c * s) • A) (v s)`. -/
theorem hasDerivAt_exp_smul_apply (A : H →L[ℝ] H) (c : ℝ) {v : ℝ → H} {v' : H} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * s) • A) (v s))
      (NormedSpace.exp ((c * t) • A) (v' + c • A (v t))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * s) • A))
      (NormedSpace.exp ((c * t) • A) * (c • A)) t := by
    have h := hasDerivAt_exp_smul_const (c • A) t
    simpa only [smul_smul, mul_comm] using h
  have hprod := hexp.clm_apply hv
  convert hprod using 1
  rw [map_add, mul_apply_eq_comp, smul_apply, add_comm]

/-- Completing-the-square conjugation identity for skew-symmetric index forms on a complete real
Hilbert space: for `δ > 0`, skew-symmetric `A : H →L[ℝ] H`, and a curve `v : ℝ → H` with
derivative `v'` at `t`, the orthogonally conjugated curve
`w s = NormedSpace.exp (-(s / (2 * δ)) • A) (v s)` has derivative
`w' = NormedSpace.exp (-(t / (2 * δ)) • A) (v' - (2 * δ)⁻¹ • A (v t))` at `t` and satisfies
`δ * ‖w'‖ ^ 2 + ⟪A (w t), w'⟫ = δ * ‖v'‖ ^ 2 - (4 * δ)⁻¹ * ‖A (v t)‖ ^ 2`. -/
theorem skewSymmetric_complete_square {A : H →L[ℝ] H}
    (hA : ∀ x y : H, ⟪A x, y⟫ = -⟪x, A y⟫) {δ : ℝ} (hδ : 0 < δ)
    {v : ℝ → H} {v' : H} {t : ℝ} (hv : HasDerivAt v v' t) :
    let w : ℝ → H := fun s ↦ NormedSpace.exp ((-(s / (2 * δ))) • A) (v s)
    let w' : H := NormedSpace.exp ((-(t / (2 * δ))) • A) (v' - (2 * δ)⁻¹ • A (v t))
    HasDerivAt w w' t ∧
      δ * ‖w'‖ ^ 2 + ⟪A (w t), w'⟫ = δ * ‖v'‖ ^ 2 - (4 * δ)⁻¹ * ‖A (v t)‖ ^ 2 := by
  intro w w'
  have hderiv : HasDerivAt w w' t := by
    have h := hasDerivAt_exp_smul_apply A (-(2 * δ)⁻¹) hv
    have hcoeff : ∀ s : ℝ, -(2 * δ)⁻¹ * s = -(s / (2 * δ)) := fun s ↦ by ring
    have hfun : (fun s : ℝ ↦ NormedSpace.exp ((-(2 * δ)⁻¹ * s) • A) (v s)) = w := by
      ext s
      rw [hcoeff s]
    rw [hfun, hcoeff t, neg_smul (2 * δ)⁻¹, ← sub_eq_add_neg] at h
    exact h
  refine ⟨hderiv, ?_⟩
  have hδne : δ ≠ 0 := hδ.ne'
  set α : ℝ := -(t / (2 * δ))
  have hnorm_w' : ‖w'‖ ^ 2 =
      ‖v'‖ ^ 2 - δ⁻¹ * ⟪A (v t), v'⟫ + (4 * δ ^ 2)⁻¹ * ‖A (v t)‖ ^ 2 := by
    rw [show ‖w'‖ = ‖v' - (2 * δ)⁻¹ • A (v t)‖ from
      norm_exp_smul_of_skewSymmetric hA α (v' - (2 * δ)⁻¹ • A (v t))]
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm v' (A (v t)), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * δ)), mul_pow]
    field_simp [hδne]
    ring
  have hinner_Aw : ⟪A (w t), w'⟫ = ⟪A (v t), v'⟫ - (2 * δ)⁻¹ * ‖A (v t)‖ ^ 2 := by
    have hAw : A (w t) = NormedSpace.exp (α • A) (A (v t)) :=
      (exp_smul_comm_self A α (v t)).symm
    rw [hAw, inner_exp_smul_of_skewSymmetric hA α (A (v t)) (v' - (2 * δ)⁻¹ • A (v t)),
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hnorm_w', hinner_Aw]
  field_simp [hδne]
  ring

end SkewSymmetricGroup

end ContinuousLinearMap

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace HilbertBasis

namespace HilbertScale

/-- Positive compactness witness on `lp (fun _ : ℕ ↦ ℝ) 2` (`stdL2Basis`) with weights
`n ↦ n + 1`: for `0 ≤ p < q`, the scale inclusion `ℍ^q →L[ℝ] ℍ^p` is compact. -/
theorem isCompactOperator_inclusionCLM_stdL2 {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    IsCompactOperator
      (inclusionCLM stdL2Basis (fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ by positivity)
        (c := 1) zero_lt_one (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hpq.le) := by
  refine isCompactOperator_inclusionCLM stdL2Basis (fun n : ℕ ↦ (n : ℝ) + 1)
    (fun n ↦ by positivity) zero_lt_one (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    hp hpq ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Sharpness witness on `lp (fun _ : ℕ ↦ ℝ) 2` (`stdL2Basis`) with weights `n ↦ n + 1`:
the self-inclusion at `p = q` is not compact. -/
theorem not_isCompactOperator_inclusionCLM_stdL2_self (p : ℝ) :
    ¬ IsCompactOperator
      (inclusionCLM stdL2Basis (fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ by positivity)
        (c := 1) zero_lt_one (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_refl p)) :=
  not_isCompactOperator_inclusionCLM_self stdL2Basis (fun n : ℕ ↦ (n : ℝ) + 1)
    (fun n ↦ by positivity) zero_lt_one (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])

end HilbertScale

end HilbertBasis

namespace ContinuousLinearMap

/-- The quarter-turn skew-symmetric rotation `(x₀, x₁) ↦ (-x₁, x₀)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def skewRotation2D :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp }

/-- Coordinate evaluation of `skewRotation2D` at index `0`. -/
@[simp]
theorem skewRotation2D_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    skewRotation2D x 0 = -x 1 :=
  rfl

/-- Coordinate evaluation of `skewRotation2D` at index `1`. -/
@[simp]
theorem skewRotation2D_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    skewRotation2D x 1 = x 0 :=
  rfl

/-- `skewRotation2D` is skew-symmetric on `EuclideanSpace ℝ (Fin 2)`. -/
theorem skewRotation2D_skewSymmetric (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪skewRotation2D x, y⟫ = -⟪x, skewRotation2D y⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    skewRotation2D_apply_zero, skewRotation2D_apply_one]
  ring

/-- Nontrivial planar witness for `skewSymmetric_complete_square` on `EuclideanSpace ℝ (Fin 2)`:
with `A = skewRotation2D`, `δ = 1`, `v(s) = (s, 1)`, `v' = (1, 0)`, and `t = 0`, we have
`A ≠ 0`, `A† = -A`, `HasDerivAt w w' 0`, and `1 * ‖w'‖ ^ 2 + ⟪A (w 0), w'⟫ = 3 / 4`. -/
theorem skewSymmetric_complete_square_rotation2D_witness :
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, 1]
    let v' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ NormedSpace.exp ((-(s / (2 * (1 : ℝ)))) • skewRotation2D) (v s)
    let w' : EuclideanSpace ℝ (Fin 2) :=
      NormedSpace.exp ((-(0 / (2 * (1 : ℝ)))) • skewRotation2D)
        (v' - (2 * (1 : ℝ))⁻¹ • skewRotation2D (v 0))
    skewRotation2D ≠ 0 ∧
      ContinuousLinearMap.adjoint skewRotation2D = -skewRotation2D ∧
      HasDerivAt w w' 0 ∧
      (1 : ℝ) * ‖w'‖ ^ 2 + ⟪skewRotation2D (w 0), w'⟫ = 3 / 4 := by
  intro v v' w w'
  have hne : skewRotation2D ≠ 0 := by
    intro h0
    have hval := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T (WithLp.toLp 2 ![(1 : ℝ), 0]) 1) h0
    norm_num at hval
  have hv : HasDerivAt v v' 0 := by
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hfun : v = fun s : ℝ ↦ s • v' + c₀ := by
      ext s i
      fin_cases i <;> simp [v, v', c₀]
    rw [hfun]
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v').add_const c₀
  have hcs := skewSymmetric_complete_square skewRotation2D_skewSymmetric
    (zero_lt_one : (0 : ℝ) < 1) hv
  have hnorm_v' : ‖v'‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [v']
  have hnorm_Av : ‖skewRotation2D (v 0)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [v]
  refine ⟨hne, adjoint_eq_neg_of_skewSymmetric skewRotation2D_skewSymmetric, hcs.1, ?_⟩
  rw [hcs.2, hnorm_v', hnorm_Av]
  norm_num

end ContinuousLinearMap
