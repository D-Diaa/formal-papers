module

public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import PaperLib.Topology.TopologicalGroup.HeisenbergPlancherel.GaussianTwisted

import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import PaperLib.Topology.TopologicalGroup.HeisenbergPlancherel.CentralAveraging
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Type I Property of the 3-Dimensional Heisenberg Group

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that every strongly continuous unitary representation of the 3-dimensional real
Heisenberg group `HeisenbergGroupN 1` on an arbitrary complete complex Hilbert space `H`
generates a Type I von Neumann algebra, and consequently that `HeisenbergGroupN 1` is a Type I
locally compact group (`TopologicalGroup.IsTypeIGroup (HeisenbergGroupN 1)`).

## Main declarations

- `PaperLib.HeisenbergGroupN.isTypeI_adjoin_of_isUnitary_isStronglyContinuous`: for any strongly
  continuous unitary representation `π` of `HeisenbergGroupN 1` on a complete complex Hilbert
  space `H`, the generated von Neumann algebra `π(HeisenbergGroupN 1)''` has Murray–von Neumann
  Type I.
- `PaperLib.HeisenbergGroupN.isTypeIGroup_heisenbergOne`: `HeisenbergGroupN 1` is a Type I
  topological group (`TopologicalGroup.IsTypeIGroup (HeisenbergGroupN 1)`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

namespace PaperLib.HeisenbergGroupN

open _root_.HeisenbergGroupN

section TypeIProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_rep_apply_typeI {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (η : HeisenbergGroupN 1) (v : H) : ‖π η v‖ = ‖v‖ := by
  rw [← hπ.coe_toLinearIsometryEquiv η]
  exact (hπ.toLinearIsometryEquiv η).norm_map v

/-! ### 1. Case A: Central Action Trivial on the Support of `z` -/

private theorem commutator_eq_central_mul (g h : HeisenbergGroupN 1) :
    g * h = ⟨0, 0, 4 * (g.x 0 * h.y 0 - h.x 0 * g.y 0)⟩ * (h * g) := by
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin 1), inner ℝ a b = a 0 * b 0 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [mul_comm]
  ext i
  · simp [add_comm]
  · simp [add_comm]
  · simp [mul_τ, hinner]
    ring

private theorem isTypeI_caseA
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H} (hπ : π.IsUnitary)
    {z : VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H))}
    (hz0 : z ≠ 0) (hzc : VonNeumannAlgebra.IsCentralProjection z)
    (hU : ∀ τ : ℝ, (π ⟨0, 0, τ⟩ : H →L[ℂ] H) * z.1 = z.1) :
    ∃ p : VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H)),
      p ≠ 0 ∧ VonNeumannAlgebra.ProjLe p z ∧ VonNeumannAlgebra.IsAbelianProjection p := by
  let S : Set (H →L[ℂ] H) := Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H)
  let M : VonNeumannAlgebra H := VonNeumannAlgebra.adjoin S
  have hz_comm : ∀ x : M, z.1 * x.1 = x.1 * z.1 := fun x ↦ congrArg Subtype.val (hzc.2 x)
  have hz_mul_rep_comm : ∀ g h : HeisenbergGroupN 1,
      (z.1 * (π g : H →L[ℂ] H)) * (π h : H →L[ℂ] H) =
        (π h : H →L[ℂ] H) * (z.1 * (π g : H →L[ℂ] H)) := by
    intro g h
    have hgh := commutator_eq_central_mul g h
    have hrep_gh : (π g : H →L[ℂ] H) * (π h : H →L[ℂ] H) =
        (π ⟨0, 0, 4 * (g.x 0 * h.y 0 - h.x 0 * g.y 0)⟩ : H →L[ℂ] H) *
          ((π h : H →L[ℂ] H) * (π g : H →L[ℂ] H)) := by
      rw [← map_mul, ← map_mul, ← map_mul, hgh]
    have hz_h : z.1 * (π h : H →L[ℂ] H) = (π h : H →L[ℂ] H) * z.1 :=
      hz_comm ⟨π h, VonNeumannAlgebra.subset_adjoin S ⟨h, rfl⟩⟩
    have hz_u : z.1 * (π ⟨0, 0, 4 * (g.x 0 * h.y 0 - h.x 0 * g.y 0)⟩ : H →L[ℂ] H) = z.1 := by
      rw [hz_comm ⟨π ⟨0, 0, 4 * (g.x 0 * h.y 0 - h.x 0 * g.y 0)⟩,
        VonNeumannAlgebra.subset_adjoin S ⟨_, rfl⟩⟩, hU]
    calc (z.1 * (π g : H →L[ℂ] H)) * (π h : H →L[ℂ] H)
        = z.1 * ((π g : H →L[ℂ] H) * (π h : H →L[ℂ] H)) := by rw [mul_assoc]
      _ = (z.1 * (π ⟨0, 0, 4 * (g.x 0 * h.y 0 - h.x 0 * g.y 0)⟩ : H →L[ℂ] H)) *
            ((π h : H →L[ℂ] H) * (π g : H →L[ℂ] H)) := by rw [hrep_gh, mul_assoc]
      _ = (z.1 * (π h : H →L[ℂ] H)) * (π g : H →L[ℂ] H) := by rw [hz_u, mul_assoc]
      _ = (π h : H →L[ℂ] H) * (z.1 * (π g : H →L[ℂ] H)) := by rw [hz_h, mul_assoc]
  have hz_mul_rep_mem_comm : ∀ g : HeisenbergGroupN 1, z.1 * (π g : H →L[ℂ] H) ∈ M.commutant := by
    intro g
    change z.1 * (π g : H →L[ℂ] H) ∈ (M.commutant : Set (H →L[ℂ] H))
    rw [VonNeumannAlgebra.coe_commutant_adjoin]
    intro T hT
    rcases hT with ⟨h, rfl⟩ | ⟨h, hh⟩
    · exact (hz_mul_rep_comm g h).symm
    · have hT_eq : T = star (π h : H →L[ℂ] H) := by rw [← star_star T, ← hh]
      have hstar : star (π h : H →L[ℂ] H) = (π h⁻¹ : H →L[ℂ] H) := by
        rw [ContinuousLinearMap.star_eq_adjoint, hπ.adjoint_eq_inv]
      rw [hT_eq, hstar]; exact (hz_mul_rep_comm g h⁻¹).symm
  have hz_mul_mem_comm : ∀ y : M, z.1 * y.1 ∈ M.commutant := by
    intro y
    change z.1 * y.1 ∈ (M.commutant : Set (H →L[ℂ] H))
    rw [VonNeumannAlgebra.coe_commutant_adjoin]
    intro T hT
    have hcomm_rep : ∀ g : HeisenbergGroupN 1,
        (π g : H →L[ℂ] H) * (z.1 * y.1) = (z.1 * y.1) * (π g : H →L[ℂ] H) := fun g ↦ by
      have hy_comm : y.1 * (z.1 * (π g : H →L[ℂ] H)) = (z.1 * (π g : H →L[ℂ] H)) * y.1 :=
        VonNeumannAlgebra.mem_commutant_iff.mp (hz_mul_rep_mem_comm g) y.1 y.2
      have hz_g : z.1 * (π g : H →L[ℂ] H) = (π g : H →L[ℂ] H) * z.1 :=
        hz_comm ⟨π g, VonNeumannAlgebra.subset_adjoin S ⟨g, rfl⟩⟩
      calc (π g : H →L[ℂ] H) * (z.1 * y.1)
          = (z.1 * (π g : H →L[ℂ] H)) * y.1 := by rw [← mul_assoc, ← hz_g]
        _ = y.1 * (z.1 * (π g : H →L[ℂ] H)) := hy_comm.symm
        _ = (z.1 * y.1) * (π g : H →L[ℂ] H) := by rw [← mul_assoc, ← hz_comm y]
    rcases hT with ⟨g, rfl⟩ | ⟨g, hg⟩
    · exact hcomm_rep g
    · have hT_eq : T = star (π g : H →L[ℂ] H) := by rw [← star_star T, ← hg]
      have hstar : star (π g : H →L[ℂ] H) = (π g⁻¹ : H →L[ℂ] H) := by
        rw [ContinuousLinearMap.star_eq_adjoint, hπ.adjoint_eq_inv]
      rw [hT_eq, hstar]; exact hcomm_rep g⁻¹
  refine ⟨z, hz0, hzc.1.isIdempotentElem, hzc.1, fun x y ↦ Subtype.ext ?_⟩
  change (z.1 * x.1 * z.1) * (z.1 * y.1 * z.1) = (z.1 * y.1 * z.1) * (z.1 * x.1 * z.1)
  have hxy : (z.1 * x.1) * y.1 = y.1 * (z.1 * x.1) :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (hz_mul_mem_comm x) y.1 y.2).symm
  have hz2 : z.1 * z.1 = z.1 := congrArg Subtype.val hzc.1.isIdempotentElem.eq
  calc (z.1 * x.1 * z.1) * (z.1 * y.1 * z.1)
      = ((z.1 * x.1) * (z.1 * z.1)) * (y.1 * z.1) := by simp only [mul_assoc]
    _ = ((z.1 * x.1) * z.1) * (y.1 * z.1) := by rw [hz2]
    _ = (z.1 * (z.1 * x.1)) * (y.1 * z.1) := by rw [mul_assoc z.1 x.1 z.1, ← hz_comm x, ← mul_assoc]
    _ = (z.1 * x.1) * y.1 * z.1 := by rw [← mul_assoc z.1 z.1, hz2, ← mul_assoc]
    _ = y.1 * (z.1 * x.1) * z.1 := by rw [hxy]
    _ = (z.1 * y.1) * (x.1 * z.1) := by rw [← mul_assoc y.1 z.1, ← hz_comm y, mul_assoc]
    _ = (z.1 * y.1 * z.1) * (z.1 * x.1 * z.1) := by
        calc (z.1 * y.1) * (x.1 * z.1)
            = (z.1 * z.1 * y.1) * (x.1 * z.1) := by rw [hz2]
          _ = (z.1 * (y.1 * z.1)) * (x.1 * z.1) := by rw [mul_assoc z.1 z.1, hz_comm y]
          _ = ((z.1 * y.1) * (z.1 * z.1)) * (x.1 * z.1) := by rw [hz2]; simp only [mul_assoc]
          _ = (z.1 * y.1 * z.1) * (z.1 * x.1 * z.1) := by simp only [mul_assoc]

/-! ### 2. Case B Step 1: Bump-Function Test and Nonvanishing -/

private theorem exists_real_profile_z_mul_gaussianTwistedOp_ne_zero
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {z : VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H))}
    (hzc : VonNeumannAlgebra.IsCentralProjection z)
    {τ₀ : ℝ} (hτ₀ : (π ⟨0, 0, τ₀⟩ : H →L[ℂ] H) * z.1 ≠ z.1) :
    ∃ φ : ℝ → ℝ, IsCompactAwayFromZero (fun lam ↦ (φ lam : ℂ)) ∧
      z.1 * gaussianTwistedOp π (fun lam ↦ (φ lam : ℂ)) ≠ 0 := by
  have hex_complex : ∃ φ : ℝ → ℂ, IsCompactAwayFromZero φ ∧
      z.1 * gaussianTwistedOp π φ ≠ 0 := by
    by_contra! hvan
    let η : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let ηC : ℝ → ℂ := fun lam ↦ (η lam : ℂ)
    have hηC_cd : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp η.contDiff
    have hηC_supp : HasCompactSupport ηC := η.hasCompactSupport.comp_left Complex.ofReal_zero
    have hηC_supp_div : ∀ r : ℝ, r ≠ 0 → HasCompactSupport (fun lam : ℝ ↦ ηC (lam / r)) :=
      fun r hr ↦ by
        simpa [div_eq_mul_inv, Function.comp_def] using
          hηC_supp.comp_homeomorph (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr))
    let h : ℝ → ℂ := fun s ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ, ηC lam * Complex.exp (-((lam * s : ℝ) : ℂ) * Complex.I)
    have hh_bound : ∃ C_h : ℝ, 0 ≤ C_h ∧ ∀ s : ℝ, ‖h s‖ ≤ C_h * (1 + s ^ 2)⁻¹ := by
      have hcd1 : ContDiff ℝ ∞ (deriv ηC) := (contDiff_infty_iff_deriv.mp hηC_cd).2
      have hcd2 : ContDiff ℝ ∞ (deriv (deriv ηC)) := (contDiff_infty_iff_deriv.mp hcd1).2
      have h1 : ∀ x, HasDerivAt ηC (deriv ηC x) x := fun x ↦
        ((contDiff_infty_iff_deriv.mp hηC_cd).1 x).hasDerivAt
      have h2 : ∀ x, HasDerivAt (deriv ηC) (deriv (deriv ηC) x) x := fun x ↦
        ((contDiff_infty_iff_deriv.mp hcd1).1 x).hasDerivAt
      refine ⟨(2 * Real.pi)⁻¹ * ((∫ lam, ‖ηC lam‖) + ∫ lam, ‖deriv (deriv ηC) lam‖),
        mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
          (integral_nonneg fun _ ↦ norm_nonneg _)), fun s ↦ ?_⟩
      dsimp [h]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hibp := norm_integral_mul_cexp_le_ibp hηC_supp h1 h2 hηC_cd.continuous
        hcd1.continuous hcd2.continuous s
      calc (2 * Real.pi)⁻¹ * ‖∫ lam, ηC lam * Complex.exp (-((lam * s : ℝ) : ℂ) * Complex.I)‖
          ≤ (2 * Real.pi)⁻¹ *
              ((1 + s ^ 2)⁻¹ * ((∫ lam, ‖ηC lam‖) + ∫ lam, ‖deriv (deriv ηC) lam‖)) :=
            mul_le_mul_of_nonneg_left hibp (by positivity)
        _ = _ := by ring
    obtain ⟨C_h, _, hh_le⟩ := hh_bound
    have hh_cont : Continuous h := by
      dsimp [h]
      refine continuous_const.mul (continuous_of_dominated (bound :=
        fun lam ↦ ‖ηC lam‖) ?_ ?_ ?_ ?_)
      · intro s; exact (hηC_cd.continuous.mul (by fun_prop)).aestronglyMeasurable
      · intro s; refine Eventually.of_forall fun lam ↦ ?_
        rw [norm_mul, show ‖Complex.exp (-((lam * s : ℝ) : ℂ) * Complex.I)‖ = 1 by
          simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(lam * s)), mul_one]
      · exact hηC_cd.continuous.norm.integrable_of_hasCompactSupport (hηC_supp.comp_left norm_zero)
      · exact Eventually.of_forall fun lam ↦ by fun_prop
    have hh_int : Integrable h volume :=
      (integrable_inv_one_add_sq.const_mul C_h).mono' hh_cont.aestronglyMeasurable
        (Eventually.of_forall hh_le)
    have hh_int_one : ∫ s : ℝ, h s = 1 := by
      have hinv := fourier_inversion_angular hηC_cd hηC_supp 0
      have hη0 : ηC 0 = 1 := by
        dsimp [ηC]
        rw [η.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
        simp
      simpa [h, hη0] using hinv
    have hscale_fourier : ∀ r : ℝ, 0 < r → ∀ τ : ℝ,
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ lam : ℝ, (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) * ηC (lam / r) *
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) =
        (r : ℂ) * h (r * τ) - (r : ℂ) * h (r * (τ + τ₀)) := by
      intro r hr τ
      have hterm : ∀ t : ℝ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ lam : ℝ, ηC (lam / r) * Complex.exp (-((lam * t : ℝ) : ℂ) * Complex.I) =
          (r : ℂ) * h (r * t) := fun t ↦ by
        dsimp [h]
        have hch : ∫ lam : ℝ, ηC (lam / r) * Complex.exp (-((lam * t : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) * ∫ u : ℝ, ηC u * Complex.exp (-((u * (r * t) : ℝ) : ℂ) * Complex.I) := by
          have hc := Measure.integral_comp_div (fun u : ℝ ↦
            ηC u * Complex.exp (-((u * (r * t) : ℝ) : ℂ) * Complex.I)) r
          rw [abs_of_pos hr, Complex.real_smul] at hc
          rw [← hc]
          refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
          dsimp only; congr 2; congr 1; congr 1; field_simp [hr.ne']
        rw [hch]; ring
      have hcomp_supp : HasCompactSupport (fun lam : ℝ ↦ ηC (lam / r)) :=
        hηC_supp_div r hr.ne'
      have hint1 : Integrable (fun lam : ℝ ↦
          ηC (lam / r) * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) :=
        ((hηC_cd.continuous.comp (continuous_id.div_const r)).mul
          (by fun_prop)).integrable_of_hasCompactSupport hcomp_supp.mul_right
      have hint2 : Integrable (fun lam : ℝ ↦
          ηC (lam / r) * Complex.exp (-((lam * (τ + τ₀) : ℝ) : ℂ) * Complex.I)) :=
        ((hηC_cd.continuous.comp (continuous_id.div_const r)).mul
          (by fun_prop)).integrable_of_hasCompactSupport hcomp_supp.mul_right
      have hsplit : ∫ lam : ℝ, (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) *
            ηC (lam / r) * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) =
          (∫ lam : ℝ, ηC (lam / r) * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) -
            (∫ lam : ℝ, ηC (lam / r) * Complex.exp (-((lam * (τ + τ₀) : ℝ) : ℂ) * Complex.I)) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        dsimp only
        have hexp : Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-((lam * (τ + τ₀) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) * ηC (lam / r) *
              Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)
            = ηC (lam / r) * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) -
              ηC (lam / r) * (Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [hexp]
      rw [hsplit, mul_sub, hterm τ, hterm (τ + τ₀)]
    have hneg_eq : ∀ v : H, z.1 (π ⟨0, 0, -τ₀⟩ v) = z.1 v := by
      intro v
      refine ext_inner_left ℂ fun w ↦ ?_
      let F : ℝ → ℂ := fun τ ↦ ⟪w, z.1 (π ⟨0, 0, τ⟩ v)⟫_ℂ
      have hF_cont : Continuous F :=
        continuous_const.inner (z.1.continuous.comp ((hcont v).comp
          (homeomorphProd.symm.continuous.comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
      let M : ℝ := ‖w‖ * (‖z.1‖ * ‖v‖)
      have hF_bdd : ∀ τ : ℝ, ‖F τ‖ ≤ M := fun τ ↦ by
        calc ‖⟪w, z.1 (π ⟨0, 0, τ⟩ v)⟫_ℂ‖
            ≤ ‖w‖ * ‖z.1 (π ⟨0, 0, τ⟩ v)‖ := norm_inner_le_norm _ _
          _ ≤ ‖w‖ * (‖z.1‖ * ‖π ⟨0, 0, τ⟩ v‖) :=
              mul_le_mul_of_nonneg_left (z.1.le_opNorm _) (norm_nonneg _)
          _ = M := by rw [norm_rep_apply_typeI hπ]
      have hψ_van : ∀ ψ : ℝ → ℂ, IsCompactAwayFromZero ψ →
          ∫ τ : ℝ, (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ lam : ℝ, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) * F τ = 0 := by
        intro ψ hψ
        obtain ⟨hψ_cd, hψ_supp, _⟩ := (isCompactAwayFromZero_iff ψ).mp hψ
        have h0 := central_fourier_vanishing_of_gaussianTwistedOp_zero hπ hcont hzc hvan hψ v
        have hint : Integrable (fun τ : ℝ ↦ (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ lam : ℝ, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) •
            z.1 (π ⟨0, 0, τ⟩ v)) volume := by
          have hcd1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ_cd).2
          have hcd2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp hcd1).2
          have h1 : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x ↦
            ((contDiff_infty_iff_deriv.mp hψ_cd).1 x).hasDerivAt
          have h2 : ∀ x, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := fun x ↦
            ((contDiff_infty_iff_deriv.mp hcd1).1 x).hasDerivAt
          have hc0 := hψ_cd.continuous
          have hK_c : Continuous (fun τ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ lam : ℝ, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) :=
            continuous_const.mul (continuous_of_dominated (bound := fun lam ↦ ‖ψ lam‖)
              (fun τ ↦ (hc0.mul (by fun_prop)).aestronglyMeasurable)
              (fun τ ↦ Eventually.of_forall fun lam ↦ by
                rw [norm_mul, show ‖Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)‖ = 1 by
                  simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(lam * τ)), mul_one])
              (hc0.norm.integrable_of_hasCompactSupport (hψ_supp.comp_left norm_zero))
              (Eventually.of_forall fun lam ↦ by fun_prop))
          have hrep_c : Continuous (fun τ : ℝ ↦ z.1 (π ⟨0, 0, τ⟩ v)) :=
            z.1.continuous.comp ((hcont v).comp (homeomorphProd.symm.continuous.comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
          let C_ψ : ℝ :=
            (2 * Real.pi)⁻¹ * ((∫ lam, ‖ψ lam‖) + ∫ lam, ‖deriv (deriv ψ) lam‖) * (‖z.1‖ * ‖v‖)
          refine (integrable_inv_one_add_sq.const_mul C_ψ).mono'
            (hK_c.smul hrep_c).aestronglyMeasurable (Eventually.of_forall fun τ ↦ ?_)
          rw [norm_smul, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hibp := norm_integral_mul_cexp_le_ibp hψ_supp h1 h2 hc0 hcd1.continuous
            hcd2.continuous τ
          have hzv : ‖z.1 (π ⟨0, 0, τ⟩ v)‖ ≤ ‖z.1‖ * ‖v‖ := by
            calc ‖z.1 (π _ v)‖ ≤ ‖z.1‖ * ‖π _ v‖ := z.1.le_opNorm _
              _ = ‖z.1‖ * ‖v‖ := by rw [norm_rep_apply_typeI hπ]
          have hnonneg : 0 ≤ (∫ lam, ‖ψ lam‖) + ∫ lam, ‖deriv (deriv ψ) lam‖ :=
            add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
              (integral_nonneg fun _ ↦ norm_nonneg _)
          calc (2 * Real.pi)⁻¹ *
                ‖∫ lam, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)‖ *
                ‖z.1 (π ⟨0, 0, τ⟩ v)‖
              ≤ (2 * Real.pi)⁻¹ *
                  ((1 + τ ^ 2)⁻¹ * ((∫ lam, ‖ψ lam‖) + ∫ lam, ‖deriv (deriv ψ) lam‖)) *
                  (‖z.1‖ * ‖v‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hibp (by positivity)) hzv (norm_nonneg _)
                  (by positivity)
            _ = C_ψ * (1 + τ ^ 2)⁻¹ := by dsimp [C_ψ]; ring
        have hinner := (innerSL ℂ w).integral_comp_comm hint
        rw [h0, map_zero] at hinner
        rw [← hinner]
        refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
        dsimp only; rw [innerSL_apply_apply, inner_smul_right]
      have hR_zero : ∀ R : ℝ, 1 < R →
          ∫ s : ℝ, h s * (F (s / R) - F (s / R - τ₀)) = 0 := by
        intro R hR
        have hR_pos : 0 < R := by linarith
        have hδ_eq : ∀ δ : ℝ, 0 < δ → δ < 1 →
            ∫ s : ℝ, h s * (F (s / R) - F (s / R - τ₀)) =
              ∫ s : ℝ, (h s - h (s + δ * τ₀)) * F (s / δ) := by
          intro δ hδ0 hδ1
          let ψ : ℝ → ℂ := fun lam ↦
            (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) * (ηC (lam / R) - ηC (lam / δ))
          have hψ_cafz : IsCompactAwayFromZero ψ := by
            have hcd : ContDiff ℝ ∞ ψ := by
              have hlin : ContDiff ℝ ∞ (fun lam : ℝ ↦ -((lam * τ₀ : ℝ) : ℂ) * Complex.I) := by
                have : (fun lam : ℝ ↦ -((lam * τ₀ : ℝ) : ℂ) * Complex.I) =
                    fun lam : ℝ ↦ Complex.ofRealCLM lam * (-(τ₀ : ℂ) * Complex.I) := by
                  ext lam; simp [Complex.ofRealCLM_apply]; ring
                rw [this]; exact Complex.ofRealCLM.contDiff.mul contDiff_const
              exact (contDiff_const.sub hlin.cexp).mul
                ((hηC_cd.comp (contDiff_id.div_const R)).sub
                  (hηC_cd.comp (contDiff_id.div_const δ)))
            have hsupp : HasCompactSupport ψ :=
              ((hηC_supp_div R hR_pos.ne').sub (hηC_supp_div δ hδ0.ne')).mul_left
            have h0_not : (0 : ℝ) ∉ tsupport ψ := by
              rw [notMem_tsupport_iff_eventuallyEq]
              filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with lam hlam
              have habs : |lam| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hlam
              have h1 : lam / δ ∈ Metric.closedBall (0 : ℝ) 1 := by
                rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ0,
                  div_le_one hδ0]
                exact habs.le
              have h2 : lam / R ∈ Metric.closedBall (0 : ℝ) 1 := by
                rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos,
                  div_le_one hR_pos]
                linarith
              simp [ψ, ηC, η.one_of_mem_closedBall h1, η.one_of_mem_closedBall h2]
            exact (isCompactAwayFromZero_iff ψ).mpr ⟨hcd, hsupp, h0_not⟩
          have h0 := hψ_van ψ hψ_cafz
          have hkernel_eq : ∀ τ : ℝ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ lam : ℝ, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) =
              ((R : ℂ) * h (R * τ) - (R : ℂ) * h (R * (τ + τ₀))) -
                ((δ : ℂ) * h (δ * τ) - (δ : ℂ) * h (δ * (τ + τ₀))) := by
            intro τ
            have hintR : Integrable (fun lam : ℝ ↦
                (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) * ηC (lam / R) *
                  Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) :=
              (((by fun_prop : Continuous _).mul
                (hηC_cd.continuous.comp (continuous_id.div_const R))).mul
                (by fun_prop)).integrable_of_hasCompactSupport
                ((hηC_supp_div R hR_pos.ne').mul_left).mul_right
            have hintδ : Integrable (fun lam : ℝ ↦
                (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) * ηC (lam / δ) *
                  Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) :=
              (((by fun_prop : Continuous _).mul
                (hηC_cd.continuous.comp (continuous_id.div_const δ))).mul
                (by fun_prop)).integrable_of_hasCompactSupport
                (((hηC_supp_div δ hδ0.ne').mul_left).mul_right)
            have hsub : ∫ lam : ℝ, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) =
                (∫ lam : ℝ, (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) *
                  ηC (lam / R) * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) -
                (∫ lam : ℝ, (1 - Complex.exp (-((lam * τ₀ : ℝ) : ℂ) * Complex.I)) *
                  ηC (lam / δ) * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) := by
              rw [← integral_sub hintR hintδ]
              refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
              dsimp [ψ]; ring
            rw [hsub, mul_sub, hscale_fourier R hR_pos τ, hscale_fourier δ hδ0 τ]
          simp_rw [hkernel_eq] at h0
          have hint_term : ∀ (r : ℝ) (hr : 0 < r) (shift : ℝ),
              Integrable (fun τ : ℝ ↦ (r : ℂ) * h (r * (τ + shift)) * F τ) volume := by
            intro r hr shift
            have hbase : Integrable (fun τ : ℝ ↦ h (r * (τ + shift))) volume :=
              ((hh_int.comp_mul_left' hr.ne').comp_add_right shift).congr
                (Eventually.of_forall fun _ ↦ rfl)
            refine ((hbase.norm.mul_const M).const_mul r).mono'
              (((continuous_const.mul (hh_cont.comp (continuous_const.mul
                (continuous_id.add continuous_const)))).mul hF_cont)).aestronglyMeasurable
              (Eventually.of_forall fun τ ↦ ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
            calc r * ‖h (r * (τ + shift))‖ * ‖F τ‖
                ≤ r * ‖h (r * (τ + shift))‖ * M := by gcongr; exact hF_bdd τ
              _ = r * (‖h (r * (τ + shift))‖ * M) := by ring
          have hintR0 : Integrable (fun τ : ℝ ↦ (R : ℂ) * h (R * τ) * F τ) volume := by
            simpa using hint_term R hR_pos 0
          have hintR1 := hint_term R hR_pos τ₀
          have hintδ0 : Integrable (fun τ : ℝ ↦ (δ : ℂ) * h (δ * τ) * F τ) volume := by
            simpa using hint_term δ hδ0 0
          have hintδ1 := hint_term δ hδ0 τ₀
          have hsub_int : ∫ τ : ℝ, (((R : ℂ) * h (R * τ) - (R : ℂ) * h (R * (τ + τ₀))) -
                ((δ : ℂ) * h (δ * τ) - (δ : ℂ) * h (δ * (τ + τ₀)))) * F τ =
              (∫ τ : ℝ, ((R : ℂ) * h (R * τ) * F τ - (R : ℂ) * h (R * (τ + τ₀)) * F τ)) -
                (∫ τ : ℝ, ((δ : ℂ) * h (δ * τ) * F τ - (δ : ℂ) * h (δ * (τ + τ₀)) * F τ)) := by
            have h3 := integral_sub (hintR0.sub hintR1) (hintδ0.sub hintδ1)
            dsimp only [Pi.sub_apply] at h3
            rw [← h3]
            refine integral_congr_ae (Eventually.of_forall fun τ ↦ by dsimp only; ring)
          rw [hsub_int, sub_eq_zero] at h0
          have hchange_R : ∫ τ : ℝ, ((R : ℂ) * h (R * τ) * F τ -
                (R : ℂ) * h (R * (τ + τ₀)) * F τ) =
              ∫ s : ℝ, h s * (F (s / R) - F (s / R - τ₀)) := by
            rw [integral_sub hintR0 hintR1]
            have h1 : ∫ τ : ℝ, (R : ℂ) * h (R * τ) * F τ = ∫ s : ℝ, h s * F (s / R) := by
              have hc := Measure.integral_comp_mul_left (fun s : ℝ ↦ h s * F (s / R)) R
              rw [abs_inv, abs_of_pos hR_pos, Complex.real_smul] at hc
              have hinv := congrArg (fun z : ℂ ↦ (R : ℂ) * z) hc
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR_pos.ne',
                Complex.ofReal_one, one_mul, ← integral_const_mul] at hinv
              rw [← hinv]
              refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
              dsimp only; rw [mul_div_cancel_left₀ _ hR_pos.ne']; ring
            have h2 : ∫ τ : ℝ, (R : ℂ) * h (R * (τ + τ₀)) * F τ =
                ∫ s : ℝ, h s * F (s / R - τ₀) := by
              rw [← integral_add_right_eq_self _ (-τ₀)]
              have hc := Measure.integral_comp_mul_left (fun s : ℝ ↦ h s * F (s / R - τ₀)) R
              rw [abs_inv, abs_of_pos hR_pos, Complex.real_smul] at hc
              have hinv := congrArg (fun z : ℂ ↦ (R : ℂ) * z) hc
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR_pos.ne',
                Complex.ofReal_one, one_mul, ← integral_const_mul] at hinv
              rw [← hinv]
              refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
              dsimp only
              rw [show τ + -τ₀ + τ₀ = τ by ring, mul_div_cancel_left₀ _ hR_pos.ne',
                show τ + -τ₀ = τ - τ₀ by ring]
              ring
            rw [h1, h2, ← integral_sub]
            · refine integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; ring)
            · refine (hh_int.norm.mul_const M).mono'
                (hh_cont.mul (hF_cont.comp (continuous_id.div_const R))).aestronglyMeasurable
                (Eventually.of_forall fun s ↦ ?_)
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hF_bdd _) (norm_nonneg _)
            · refine (hh_int.norm.mul_const M).mono'
                (hh_cont.mul (hF_cont.comp
                  ((continuous_id.div_const R).sub continuous_const))).aestronglyMeasurable
                (Eventually.of_forall fun s ↦ ?_)
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hF_bdd _) (norm_nonneg _)
          have hchange_δ : ∫ τ : ℝ, ((δ : ℂ) * h (δ * τ) * F τ -
                (δ : ℂ) * h (δ * (τ + τ₀)) * F τ) =
              ∫ s : ℝ, (h s - h (s + δ * τ₀)) * F (s / δ) := by
            have hc := Measure.integral_comp_mul_left
              (fun s : ℝ ↦ (h s - h (s + δ * τ₀)) * F (s / δ)) δ
            rw [abs_inv, abs_of_pos hδ0, Complex.real_smul] at hc
            have hinv := congrArg (fun z : ℂ ↦ (δ : ℂ) * z) hc
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ0.ne',
              Complex.ofReal_one, one_mul, ← integral_const_mul] at hinv
            rw [← hinv]
            refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
            dsimp only; rw [mul_div_cancel_left₀ _ hδ0.ne', mul_add]; ring
          rw [← hchange_R, ← hchange_δ]; exact h0
        have htend_δ : Tendsto (fun δ : ℝ ↦ ∫ s : ℝ, (h s - h (s + δ * τ₀)) * F (s / δ))
            (𝓝[>] 0) (𝓝 0) := by
          have hnorm_lim : Tendsto (fun δ : ℝ ↦ ∫ s : ℝ, ‖h s - h (s + δ * τ₀)‖)
              (𝓝[>] 0) (𝓝 0) := by
            let dom : ℝ → ℝ := fun s ↦ C_h * (1 + 2 * (1 + τ₀ ^ 2)) * (1 + s ^ 2)⁻¹
            have hlim := tendsto_integral_filter_of_dominated_convergence dom
              (F := fun δ s ↦ ‖h s - h (s + δ * τ₀)‖) (f := fun _ ↦ (0 : ℝ))
              (l := 𝓝[>] 0) ?_ ?_ (integrable_inv_one_add_sq.const_mul _) ?_
            · simpa using hlim
            · filter_upwards [self_mem_nhdsWithin] with δ _
              exact (hh_cont.sub (hh_cont.comp
                (continuous_id.add continuous_const))).norm.aestronglyMeasurable
            · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ ⟨hδ0, hδ1⟩
              refine Eventually.of_forall fun s ↦ ?_
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              have hineq : 1 + s ^ 2 ≤ 2 * (1 + τ₀ ^ 2) * (1 + (s + δ * τ₀) ^ 2) := by
                have hδsq : δ ^ 2 ≤ 1 := by nlinarith
                nlinarith [sq_nonneg (s + 2 * (δ * τ₀)), sq_nonneg (s + δ * τ₀), sq_nonneg τ₀]
              have hinv_le : (1 + (s + δ * τ₀) ^ 2)⁻¹ ≤ 2 * (1 + τ₀ ^ 2) * (1 + s ^ 2)⁻¹ := by
                have h1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
                have h2 : (0 : ℝ) < 1 + (s + δ * τ₀) ^ 2 := by positivity
                rw [inv_le_iff_one_le_mul₀' h2]
                have hmul : 1 ≤ 2 * (1 + τ₀ ^ 2) * (1 + (s + δ * τ₀) ^ 2) / (1 + s ^ 2) :=
                  (one_le_div h1).mpr hineq
                convert hmul using 1
                ring
              calc ‖h s - h (s + δ * τ₀)‖
                  ≤ ‖h s‖ + ‖h (s + δ * τ₀)‖ := norm_sub_le _ _
                _ ≤ C_h * (1 + s ^ 2)⁻¹ + C_h * (1 + (s + δ * τ₀) ^ 2)⁻¹ :=
                    add_le_add (hh_le s) (hh_le (s + δ * τ₀))
                _ ≤ C_h * (1 + s ^ 2)⁻¹ + C_h * (2 * (1 + τ₀ ^ 2) * (1 + s ^ 2)⁻¹) := by gcongr
                _ = dom s := by dsimp [dom]; ring
            · refine Eventually.of_forall fun s ↦ ?_
              have hc : Continuous (fun δ : ℝ ↦ ‖h s - h (s + δ * τ₀)‖) :=
                (continuous_const.sub (hh_cont.comp
                  (continuous_const.add (continuous_id.mul continuous_const)))).norm
              have h0 : Tendsto (fun δ : ℝ ↦ ‖h s - h (s + δ * τ₀)‖) (𝓝 0)
                  (𝓝 ‖h s - h (s + (0 : ℝ) * τ₀)‖) := hc.continuousAt.tendsto
              simpa using h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero_norm' ?_ (by simpa using hnorm_lim.const_mul M)
          filter_upwards [self_mem_nhdsWithin] with δ _
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖∫ s : ℝ, (h s - h (s + δ * τ₀)) * F (s / δ)‖
              ≤ ∫ s : ℝ, ‖(h s - h (s + δ * τ₀)) * F (s / δ)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ s : ℝ, M * ‖h s - h (s + δ * τ₀)‖ := by
                have hint1 : Integrable (fun s : ℝ ↦ ‖(h s - h (s + δ * τ₀)) * F (s / δ)‖) := by
                  have hshift : Integrable (fun s : ℝ ↦ h (s + δ * τ₀)) volume :=
                    hh_int.comp_add_right (δ * τ₀)
                  refine (((hh_int.sub hshift).norm).const_mul M).mono'
                    (((hh_cont.sub (hh_cont.comp (continuous_id.add continuous_const))).mul
                      (hF_cont.comp (continuous_id.div_const δ))).norm).aestronglyMeasurable
                    (Eventually.of_forall fun s ↦ ?_)
                  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, mul_comm M]
                  exact mul_le_mul_of_nonneg_left (hF_bdd _) (norm_nonneg _)
                have hint2 : Integrable (fun s : ℝ ↦ M * ‖h s - h (s + δ * τ₀)‖) :=
                  ((hh_int.sub (hh_int.comp_add_right (δ * τ₀))).norm).const_mul M
                exact integral_mono hint1 hint2 fun s ↦ by
                  rw [norm_mul, mul_comm M]
                  exact mul_le_mul_of_nonneg_left (hF_bdd _) (norm_nonneg _)
            _ = M * ∫ s : ℝ, ‖h s - h (s + δ * τ₀)‖ := integral_const_mul _ _
        have hev : (fun _ : ℝ ↦ ∫ s : ℝ, h s * (F (s / R) - F (s / R - τ₀))) =ᶠ[𝓝[>] 0]
            fun δ : ℝ ↦ ∫ s : ℝ, (h s - h (s + δ * τ₀)) * F (s / δ) := by
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ ⟨hδ0, hδ1⟩
          exact hδ_eq δ hδ0 hδ1
        exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) htend_δ
      have htend_R : Tendsto (fun R : ℝ ↦ ∫ s : ℝ, h s * (F (s / R) - F (s / R - τ₀)))
          atTop (𝓝 (∫ s : ℝ, h s * (F 0 - F (-τ₀)))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 2 * M * ‖h s‖)
          ?_ ?_ (hh_int.norm.const_mul (2 * M)) ?_
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R _
          exact (hh_cont.mul ((hF_cont.comp (continuous_id.div_const R)).sub
            (hF_cont.comp ((continuous_id.div_const R).sub continuous_const)))).aestronglyMeasurable
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R _
          refine Eventually.of_forall fun s ↦ ?_
          rw [norm_mul]
          have hsub : ‖F (s / R) - F (s / R - τ₀)‖ ≤ 2 * M := by
            calc ‖F (s / R) - F (s / R - τ₀)‖
                ≤ ‖F (s / R)‖ + ‖F (s / R - τ₀)‖ := norm_sub_le _ _
              _ ≤ M + M := add_le_add (hF_bdd _) (hF_bdd _)
              _ = 2 * M := by ring
          calc ‖h s‖ * ‖F (s / R) - F (s / R - τ₀)‖
              ≤ ‖h s‖ * (2 * M) := mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
            _ = 2 * M * ‖h s‖ := by ring
        · refine Eventually.of_forall fun s ↦ ?_
          have hdiv : Tendsto (fun R : ℝ ↦ s / R) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h1 : Tendsto (fun R : ℝ ↦ F (s / R)) atTop (𝓝 (F 0)) :=
            hF_cont.continuousAt.tendsto.comp hdiv
          have h2 : Tendsto (fun R : ℝ ↦ F (s / R - τ₀)) atTop (𝓝 (F (-τ₀))) := by
            have hsub : Tendsto (fun R : ℝ ↦ s / R - τ₀) atTop (𝓝 (-τ₀)) := by
              simpa using hdiv.sub_const τ₀
            exact hF_cont.continuousAt.tendsto.comp hsub
          exact tendsto_const_nhds.mul (h1.sub h2)
      have hev_R : (fun R : ℝ ↦ ∫ s : ℝ, h s * (F (s / R) - F (s / R - τ₀))) =ᶠ[atTop]
          fun _ ↦ (0 : ℂ) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
        exact hR_zero R hR
      have hdiff0 : ∫ s : ℝ, h s * (F 0 - F (-τ₀)) = 0 :=
        tendsto_nhds_unique htend_R (tendsto_const_nhds.congr' hev_R.symm)
      rw [integral_mul_const, hh_int_one, one_mul, sub_eq_zero] at hdiff0
      have h0_eq : (⟨0, 0, 0⟩ : HeisenbergGroupN 1) = 1 := rfl
      simpa [F, h0_eq] using hdiff0.symm
    have hcontra : (π ⟨0, 0, τ₀⟩ : H →L[ℂ] H) * z.1 = z.1 := by
      ext v
      have hz_comm : z.1 * (π ⟨0, 0, τ₀⟩ : H →L[ℂ] H) = (π ⟨0, 0, τ₀⟩ : H →L[ℂ] H) * z.1 :=
        congrArg Subtype.val (hzc.2 ⟨π ⟨0, 0, τ₀⟩, VonNeumannAlgebra.subset_adjoin _ ⟨_, rfl⟩⟩)
      change (π ⟨0, 0, τ₀⟩ * z.1) v = z.1 v
      rw [← hz_comm]
      change z.1 (π ⟨0, 0, τ₀⟩ v) = z.1 v
      have h1 := hneg_eq (π ⟨0, 0, τ₀⟩ v)
      have hmul : π ⟨0, 0, -τ₀⟩ (π ⟨0, 0, τ₀⟩ v) = v := by
        have hprod : (⟨0, 0, -τ₀⟩ : HeisenbergGroupN 1) * ⟨0, 0, τ₀⟩ = 1 := by
          ext i <;> [simp; simp; simp]
        change (π ⟨0, 0, -τ₀⟩ * π ⟨0, 0, τ₀⟩) v = v
        rw [← map_mul, hprod, map_one]
        rfl
      rw [hmul] at h1
      exact h1.symm
    exact hτ₀ hcontra
  obtain ⟨φ, hφ, hne⟩ := hex_complex
  by_cases hre : z.1 * gaussianTwistedOp π (fun lam ↦ ((φ lam).re : ℂ)) ≠ 0
  · exact ⟨fun lam ↦ (φ lam).re, hφ.re_ofReal, hre⟩
  · push Not at hre
    refine ⟨fun lam ↦ (φ lam).im, hφ.im_ofReal, fun him ↦ hne ?_⟩
    have hdecomp : φ = fun lam ↦ ((φ lam).re : ℂ) + Complex.I * ((φ lam).im : ℂ) := by
      ext lam; rw [mul_comm]; exact (Complex.re_add_im (φ lam)).symm
    rw [hdecomp, gaussianTwistedOp_add hπ hcont hφ.re_ofReal (hφ.im_ofReal.smul Complex.I),
      gaussianTwistedOp_smul hπ hcont Complex.I hφ.im_ofReal, mul_add, hre, zero_add,
      mul_smul_comm, him, smul_zero]

/-! ### 3. Case B Step 2: Range Projection, Strong Convergence, and WOT Density -/

omit [CompleteSpace H] in
private theorem tendsto_strong_comp_of_bdd
    {q : ℕ → H →L[ℂ] H} {p : H →L[ℂ] H} {C : ℝ}
    (hbdd : ∀ n, ‖q n‖ ≤ C) (hstrong : ∀ v : H, Tendsto (fun n ↦ q n v) atTop (𝓝 (p v)))
    {u : ℕ → H} {u₀ : H} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ q n (u n)) atTop (𝓝 (p u₀)) := by
  have hdiff : Tendsto (fun n ↦ q n (u n) - p u₀) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n ↦ C * ‖u n - u₀‖ + ‖q n u₀ - p u₀‖) atTop (𝓝 0) := by
      have hu' : Tendsto (fun n ↦ ‖u n - u₀‖) atTop (𝓝 0) := by
        simpa [← tendsto_zero_iff_norm_tendsto_zero] using hu.sub_const u₀
      have hq' : Tendsto (fun n ↦ ‖q n u₀ - p u₀‖) atTop (𝓝 0) := by
        simpa [← tendsto_zero_iff_norm_tendsto_zero] using (hstrong u₀).sub_const (p u₀)
      simpa using (hu'.const_mul C).add hq'
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h1
    calc ‖q n (u n) - p u₀‖
        = ‖q n (u n - u₀) + (q n u₀ - p u₀)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖q n (u n - u₀)‖ + ‖q n u₀ - p u₀‖ := norm_add_le _ _
      _ ≤ ‖q n‖ * ‖u n - u₀‖ + ‖q n u₀ - p u₀‖ := by gcongr; exact (q n).le_opNorm _
      _ ≤ C * ‖u n - u₀‖ + ‖q n u₀ - p u₀‖ := by gcongr; exact hbdd n
  simpa using hdiff.add_const (p u₀)

private theorem isTypeI_caseB
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {z : VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H))}
    (hzc : VonNeumannAlgebra.IsCentralProjection z)
    {τ₀ : ℝ} (hτ₀ : (π ⟨0, 0, τ₀⟩ : H →L[ℂ] H) * z.1 ≠ z.1) :
    ∃ p : VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H)),
      p ≠ 0 ∧ VonNeumannAlgebra.ProjLe p z ∧ VonNeumannAlgebra.IsAbelianProjection p := by
  let R : Set (H →L[ℂ] H) := Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H)
  let M : VonNeumannAlgebra H := VonNeumannAlgebra.adjoin R
  obtain ⟨φ_r, hφ_r, hT_ne⟩ :=
    exists_real_profile_z_mul_gaussianTwistedOp_ne_zero hπ hcont hzc hτ₀
  let φ : ℝ → ℂ := fun lam ↦ (φ_r lam : ℂ)
  let T : H →L[ℂ] H := z.1 * gaussianTwistedOp π φ
  have hE_mem : gaussianTwistedOp π φ ∈ M := gaussianTwistedOp_mem_adjoin hπ hcont hφ_r
  have hT_mem : T ∈ M := M.mul_mem z.2 hE_mem
  have hE_sa : star (gaussianTwistedOp π φ) = gaussianTwistedOp π φ := by
    rw [star_gaussianTwistedOp hπ hcont hφ_r]
    congr 1; ext lam; simp [φ]
  have hz_sa : star z.1 = z.1 := congrArg Subtype.val hzc.1.isSelfAdjoint
  have hz_idem : z.1 * z.1 = z.1 := congrArg Subtype.val hzc.1.isIdempotentElem.eq
  have hz_comm : ∀ x ∈ M, z.1 * x = x * z.1 := fun x hx ↦ congrArg Subtype.val (hzc.2 ⟨x, hx⟩)
  have hT_sa : IsSelfAdjoint T := by
    change star (z.1 * gaussianTwistedOp π φ) = z.1 * gaussianTwistedOp π φ
    rw [star_mul, hE_sa, hz_sa, ← hz_comm _ hE_mem]
  let c : ℝ := (‖T‖ ^ 2 + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  let A : H →L[ℂ] H := c • (T * T)
  let φ_A : ℝ → ℂ := fun lam ↦ (c : ℂ) * (φ lam * φ lam)
  have hφ_A : IsCompactAwayFromZero φ_A := (hφ_r.mul hφ_r).smul (c : ℂ)
  have hA_eq : A = z.1 * gaussianTwistedOp π φ_A := by
    have hE2 : gaussianTwistedOp π φ * gaussianTwistedOp π φ =
        gaussianTwistedOp π (fun lam ↦ φ lam * φ lam) := by
      have h := gaussianTwistedOp_mul_rep_mul hπ hcont hφ_r hφ_r 1
      simp only [map_one, mul_one, one_τ, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_x, one_y, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Real.exp_zero, Complex.ofReal_one] at h
      exact h
    dsimp [A, T, φ_A]
    rw [← Complex.coe_smul, gaussianTwistedOp_smul hπ hcont (c : ℂ) (hφ_r.mul hφ_r),
      ← hE2, mul_smul_comm]
    congr 1
    calc (z.1 * gaussianTwistedOp π φ) * (z.1 * gaussianTwistedOp π φ)
        = (z.1 * (gaussianTwistedOp π φ * z.1)) * gaussianTwistedOp π φ := by
          simp only [mul_assoc]
      _ = (z.1 * z.1) * (gaussianTwistedOp π φ * gaussianTwistedOp π φ) := by
          rw [← hz_comm _ hE_mem]; simp only [mul_assoc]
      _ = z.1 * (gaussianTwistedOp π φ * gaussianTwistedOp π φ) := by rw [hz_idem]
  have hA_mem : A ∈ M := by
    dsimp [A]; rw [← Complex.coe_smul]; exact M.smul_mem (M.mul_mem hT_mem hT_mem) (c : ℂ)
  have hA_sa : IsSelfAdjoint A := by
    change star (c • (T * T)) = c • (T * T)
    rw [star_smul, star_mul, hT_sa.star_eq]; simp
  have hA_nonneg : 0 ≤ A := by
    have hTT : 0 ≤ T * T := by simpa [hT_sa.star_eq] using star_mul_self_nonneg T
    exact smul_nonneg hc_pos.le hTT
  have hA_ne : A ≠ 0 := by
    intro h0
    have hTT0 : T * T = 0 := by
      have h1 := congrArg (fun X : H →L[ℂ] H ↦ c⁻¹ • X) h0
      dsimp [A] at h1
      rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul, smul_zero] at h1
      exact h1
    have hn0 : ‖T‖ ^ 2 = 0 := by
      have := CStarRing.norm_star_mul_self (x := T)
      rw [hT_sa.star_eq, hTT0, norm_zero] at this
      nlinarith
    exact hT_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0))
  have hA_norm_lt : ‖A‖ < 1 := by
    have hTT_norm : ‖T * T‖ = ‖T‖ ^ 2 := by
      have := CStarRing.norm_star_mul_self (x := T)
      rw [hT_sa.star_eq] at this
      linarith [sq ‖T‖]
    dsimp [A]
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hTT_norm]
    dsimp [c]; rw [inv_mul_eq_div, div_lt_one (by positivity)]; linarith
  have : Nontrivial H := by
    obtain ⟨v₀, hv₀⟩ : ∃ v : H, A v ≠ 0 := by
      by_contra! hall; exact hA_ne (ContinuousLinearMap.ext hall)
    exact ⟨⟨A v₀, 0, hv₀⟩⟩
  have hspec : spectrum ℝ A ⊆ Set.Icc 0 1 := by
    intro s hs
    refine ⟨spectrum_nonneg_of_nonneg hA_nonneg hs, ?_⟩
    have hnorm := spectrum.norm_le_norm_of_mem hs
    rw [Real.norm_eq_abs] at hnorm
    linarith [le_abs_self s]
  let q : ℕ → H →L[ℂ] H := fun n ↦ 1 - (1 - A) ^ n
  have hq_rep : ∀ n : ℕ, 1 ≤ n →
      ∃ ψ : ℝ → ℂ, IsCompactAwayFromZero ψ ∧ q n = z.1 * gaussianTwistedOp π ψ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => refine ⟨φ_A, hφ_A, ?_⟩; simp [q, hA_eq]
    | succ k hk ih =>
        obtain ⟨ψ, hψ, hqk⟩ := ih
        refine ⟨fun lam ↦ ψ lam + φ_A lam - ψ lam * φ_A lam,
          (hψ.add hφ_A).sub (hψ.mul hφ_A), ?_⟩
        have hstep : q (k + 1) = q k + A - q k * A := by
          dsimp [q]; rw [pow_succ]; noncomm_ring
        have hprod : q k * A = z.1 * gaussianTwistedOp π (fun lam ↦ ψ lam * φ_A lam) := by
          rw [hqk, hA_eq]
          have hEprod : gaussianTwistedOp π ψ * gaussianTwistedOp π φ_A =
              gaussianTwistedOp π (fun lam ↦ ψ lam * φ_A lam) := by
            have h := gaussianTwistedOp_mul_rep_mul hπ hcont hψ hφ_A 1
            simp only [map_one, mul_one, one_τ, mul_zero, Complex.ofReal_zero, zero_mul,
              Complex.exp_zero, one_x, one_y, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, add_zero, Real.exp_zero, Complex.ofReal_one] at h
            exact h
          have hEψ_mem := gaussianTwistedOp_mem_adjoin hπ hcont hψ
          calc (z.1 * gaussianTwistedOp π ψ) * (z.1 * gaussianTwistedOp π φ_A)
              = (z.1 * (gaussianTwistedOp π ψ * z.1)) * gaussianTwistedOp π φ_A := by
                simp only [mul_assoc]
            _ = (z.1 * z.1) * (gaussianTwistedOp π ψ * gaussianTwistedOp π φ_A) := by
                rw [← hz_comm _ hEψ_mem]; simp only [mul_assoc]
            _ = z.1 * gaussianTwistedOp π (fun lam ↦ ψ lam * φ_A lam) := by rw [hz_idem, hEprod]
        rw [hstep, hprod, hqk, hA_eq,
          gaussianTwistedOp_sub hπ hcont (hψ.add hφ_A) (hψ.mul hφ_A),
          gaussianTwistedOp_add hπ hcont hψ hφ_A, mul_sub, mul_add]
  have hq_comm5 : ∀ n : ℕ, 1 ≤ n → ∀ g₁ g₂ : HeisenbergGroupN 1,
      q n * (π g₁ : H →L[ℂ] H) * q n * (π g₂ : H →L[ℂ] H) * q n =
        q n * (π g₂ : H →L[ℂ] H) * q n * (π g₁ : H →L[ℂ] H) * q n := by
    intro n hn g₁ g₂
    obtain ⟨ψ, hψ, hqn⟩ := hq_rep n hn
    have hEψ_mem := gaussianTwistedOp_mem_adjoin hπ hcont hψ
    have hpull : ∀ a b : HeisenbergGroupN 1,
        (z.1 * gaussianTwistedOp π ψ) * (π a : H →L[ℂ] H) *
          (z.1 * gaussianTwistedOp π ψ) * (π b : H →L[ℂ] H) *
          (z.1 * gaussianTwistedOp π ψ) =
        z.1 * (gaussianTwistedOp π ψ * (π a : H →L[ℂ] H) *
          gaussianTwistedOp π ψ * (π b : H →L[ℂ] H) * gaussianTwistedOp π ψ) := by
      intro a b
      have ha : (π a : H →L[ℂ] H) ∈ M := VonNeumannAlgebra.subset_adjoin R ⟨a, rfl⟩
      have hb : (π b : H →L[ℂ] H) ∈ M := VonNeumannAlgebra.subset_adjoin R ⟨b, rfl⟩
      have h1 : gaussianTwistedOp π ψ * (π a : H →L[ℂ] H) * z.1 =
          z.1 * (gaussianTwistedOp π ψ * (π a : H →L[ℂ] H)) :=
        (hz_comm _ (M.mul_mem hEψ_mem ha)).symm
      have h3 : (gaussianTwistedOp π ψ * (π a : H →L[ℂ] H)) *
          (gaussianTwistedOp π ψ * (π b : H →L[ℂ] H)) * z.1 =
          z.1 * ((gaussianTwistedOp π ψ * (π a : H →L[ℂ] H)) *
            (gaussianTwistedOp π ψ * (π b : H →L[ℂ] H))) :=
        (hz_comm _ (M.mul_mem (M.mul_mem hEψ_mem ha) (M.mul_mem hEψ_mem hb))).symm
      calc (z.1 * gaussianTwistedOp π ψ) * (π a : H →L[ℂ] H) *
              (z.1 * gaussianTwistedOp π ψ) * (π b : H →L[ℂ] H) *
              (z.1 * gaussianTwistedOp π ψ)
          = (z.1 * (gaussianTwistedOp π ψ * (π a : H →L[ℂ] H) * z.1)) *
              (gaussianTwistedOp π ψ * (π b : H →L[ℂ] H)) * (z.1 * gaussianTwistedOp π ψ) := by
              simp only [mul_assoc]
        _ = (z.1 * z.1) * (gaussianTwistedOp π ψ * (π a : H →L[ℂ] H)) *
              (gaussianTwistedOp π ψ * (π b : H →L[ℂ] H)) * (z.1 * gaussianTwistedOp π ψ) := by
              rw [h1]; simp only [mul_assoc]
        _ = z.1 * ((gaussianTwistedOp π ψ * (π a : H →L[ℂ] H)) *
              (gaussianTwistedOp π ψ * (π b : H →L[ℂ] H)) * z.1) * gaussianTwistedOp π ψ := by
              rw [hz_idem]; simp only [mul_assoc]
        _ = (z.1 * z.1) * (gaussianTwistedOp π ψ * (π a : H →L[ℂ] H) *
              gaussianTwistedOp π ψ * (π b : H →L[ℂ] H) * gaussianTwistedOp π ψ) := by
              rw [h3]; simp only [mul_assoc]
        _ = z.1 * (gaussianTwistedOp π ψ * (π a : H →L[ℂ] H) *
              gaussianTwistedOp π ψ * (π b : H →L[ℂ] H) * gaussianTwistedOp π ψ) := by
              rw [hz_idem]
    rw [hqn, hpull g₁ g₂, hpull g₂ g₁,
      gaussianTwistedOp_mul_rep_mul_comm hπ hcont hψ hψ hψ g₁ g₂]
  let K : Submodule ℂ H := (LinearMap.range A.toLinearMap).topologicalClosure
  have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : K.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hK_closed
  let P : H →L[ℂ] H := K.starProjection
  have hadjP : ∀ a b : H, ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ := fun a b ↦ by
    have hPsa : star P = P := (isStarProjection_starProjection (U := K)).isSelfAdjoint
    conv_lhs => rw [← hPsa, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left P b a
  have hP_mem : P ∈ M := by
    rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
    intro S hS
    have hSA : S * A = A * S := (VonNeumannAlgebra.mem_commutant_iff.mp hS A hA_mem).symm
    have hSsA : star S * A = A * star S :=
      (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hS) A hA_mem).symm
    have hmaps : ∀ T : H →L[ℂ] H, T * A = A * T → ∀ w ∈ K, T w ∈ K := by
      intro T hTA w hw
      have hsub : Set.range A ⊆ T ⁻¹' (K : Set H) := by
        rintro _ ⟨u, rfl⟩
        change (T * A) u ∈ K
        rw [hTA]
        exact Submodule.le_topologicalClosure _ ⟨T u, rfl⟩
      exact (closure_minimal hsub (hK_closed.preimage T.continuous)) hw
    have hS_K : ∀ w ∈ K, S w ∈ K := hmaps S hSA
    have hS_Kperp : ∀ w ∈ Kᗮ, S w ∈ Kᗮ := by
      intro w hw u hu
      have hadj : ⟪u, S w⟫_ℂ = ⟪star S u, w⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_left S w u).symm
      rw [hadj]
      exact (Submodule.mem_orthogonal K w).mp hw (star S u) (hmaps (star S) hSsA u hu)
    ext v
    change S (P v) = P (S v)
    have hv_decomp : v = P v + (v - P v) := by abel
    have hPv_K : P v ∈ K := K.starProjection_apply_mem v
    have hperp : v - P v ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hPu : P u = u := K.starProjection_eq_self_iff.mpr hu
      rw [inner_sub_right, ← hadjP u v, hPu, sub_self]
    have hP_SPv : P (S (P v)) = S (P v) := K.starProjection_eq_self_iff.mpr (hS_K (P v) hPv_K)
    have hP_Sperp : P (S (v - P v)) = 0 :=
      LinearMap.mem_ker.mp (by rw [K.ker_starProjection]; exact hS_Kperp (v - P v) hperp)
    conv_rhs => rw [hv_decomp, map_add, map_add, hP_SPv, hP_Sperp, add_zero]
  let p : M := ⟨P, hP_mem⟩
  have hp_starProj : IsStarProjection p := by
    have hPsp := isStarProjection_starProjection (U := K)
    exact isStarProjection_iff'.mpr
      ⟨Subtype.ext hPsp.isIdempotentElem.eq, Subtype.ext hPsp.isSelfAdjoint⟩
  have hp_ne : p ≠ 0 := by
    intro hp0
    obtain ⟨v₀, hv₀⟩ : ∃ v : H, A v ≠ 0 := by
      by_contra! hall; exact hA_ne (ContinuousLinearMap.ext hall)
    have hAv : A v₀ ∈ K := Submodule.le_topologicalClosure _ ⟨v₀, rfl⟩
    have hPAv : P (A v₀) = A v₀ := K.starProjection_eq_self_iff.mpr hAv
    have h0 := congrArg (fun X : H →L[ℂ] H ↦ X (A v₀)) (congrArg Subtype.val hp0)
    change P (A v₀) = 0 at h0
    exact hv₀ (hPAv.symm.trans h0)
  have hp_le : VonNeumannAlgebra.ProjLe p z := by
    rw [VonNeumannAlgebra.projLe_iff_mul_left hp_starProj hzc.1]
    refine Subtype.ext (ContinuousLinearMap.ext fun v ↦ ?_)
    change z.1 (P v) = P v
    have hfix_closed : IsClosed {w : H | z.1 w = w} := isClosed_eq z.1.continuous continuous_id
    have hsub : Set.range A ⊆ {w : H | z.1 w = w} := by
      rintro _ ⟨u, rfl⟩
      change (z.1 * A) u = A u
      rw [hA_eq, ← mul_assoc, hz_idem]
    exact (closure_minimal hsub hfix_closed) (K.starProjection_apply_mem v)
  have h1mA_norm : ‖(1 : H →L[ℂ] H) - A‖ ≤ 1 := by
    have hcfc : (1 : H →L[ℂ] H) - A = cfc (fun s : ℝ ↦ 1 - s) A := by
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ s) A continuousOn_const continuousOn_id,
        cfc_const (1 : ℝ) A, map_one, cfc_id' ℝ A]
    rw [hcfc]
    refine norm_cfc_le (by norm_num) fun s hs ↦ ?_
    obtain ⟨hs0, hs1⟩ := hspec hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hq_bdd : ∀ n : ℕ, ‖q n‖ ≤ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [q]
    · calc ‖1 - (1 - A) ^ n‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖(1 - A) ^ n‖ := norm_sub_le _ _
        _ ≤ 1 + ‖(1 : H →L[ℂ] H) - A‖ ^ n := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · exact norm_pow_le' _ (Nat.pos_of_ne_zero hn)
        _ ≤ 1 + 1 ^ n := by gcongr
        _ = 2 := by norm_num
  have hq_pow_A : ∀ n : ℕ, 1 ≤ n → ‖(1 - A) ^ n * A‖ ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hcfc : (1 - A) ^ n * A = cfc (fun s : ℝ ↦ (1 - s) ^ n * s) A := by
      rw [cfc_mul (fun s : ℝ ↦ (1 - s) ^ n) (fun s : ℝ ↦ s) A
        ((continuousOn_const.sub continuousOn_id).pow n) continuousOn_id,
        cfc_pow (fun s : ℝ ↦ 1 - s) n A (continuousOn_const.sub continuousOn_id),
        cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ s) A continuousOn_const continuousOn_id,
        cfc_const (1 : ℝ) A, map_one, cfc_id' ℝ A]
    rw [hcfc]
    refine norm_cfc_le (by positivity) fun s hs ↦ ?_
    obtain ⟨hs0, hs1⟩ := hspec hs
    rw [Real.norm_of_nonneg (by positivity)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [inv_eq_one_div, le_div_iff₀' hn_pos]
    have hbern : 1 + (n : ℝ) * s ≤ (1 + s) ^ n := one_add_mul_le_pow (by linarith) n
    have h1s : 0 ≤ (1 - s) ^ n := pow_nonneg (by linarith) n
    have hprod : (1 - s) ^ n * (1 + s) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    calc (n : ℝ) * ((1 - s) ^ n * s)
        = (1 - s) ^ n * ((n : ℝ) * s) := by ring
      _ ≤ (1 - s) ^ n * (1 + s) ^ n := mul_le_mul_of_nonneg_left (by linarith) h1s
      _ ≤ 1 := hprod
  have hq_strong : ∀ v : H, Tendsto (fun n ↦ q n v) atTop (𝓝 (P v)) := by
    intro v
    have hperp_zero : ∀ u ∈ Kᗮ, ∀ n : ℕ, q n u = 0 := by
      intro u hu n
      have hAu : A u = 0 := by
        refine ext_inner_left ℂ fun w ↦ ?_
        have h1 : ⟪w, A u⟫_ℂ = ⟪A w, u⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left A u w,
            ← ContinuousLinearMap.star_eq_adjoint, hA_sa.star_eq]
        rw [h1, inner_zero_right]
        exact (Submodule.mem_orthogonal K u).mp hu (A w)
          (Submodule.le_topologicalClosure _ ⟨w, rfl⟩)
      have hpow : ∀ m : ℕ, (((1 : H →L[ℂ] H) - A) ^ m) u = u := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ']
            change ((1 : H →L[ℂ] H) - A) ((((1 : H →L[ℂ] H) - A) ^ m) u) = u
            rw [ih, sub_apply]
            change u - A u = u
            rw [hAu, sub_zero]
      simp [q, hpow]
    have hrange_lim : ∀ w : H, Tendsto (fun n ↦ q n (A w)) atTop (𝓝 (A w)) := by
      intro w
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ‖w‖) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ‖w‖
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have heq : q n (A w) - A w = -(((1 - A) ^ n * A) w) := by simp [q]
      rw [heq, norm_neg]
      calc ‖((1 - A) ^ n * A) w‖ ≤ ‖(1 - A) ^ n * A‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (n : ℝ)⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right (hq_pow_A n hn) (norm_nonneg _)
    have hperp : v - P v ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hPu : P u = u := K.starProjection_eq_self_iff.mpr hu
      rw [inner_sub_right, ← hadjP u v, hPu, sub_self]
    have hqv_eq : ∀ n : ℕ, q n v = q n (P v) := fun n ↦ by
      have : v = P v + (v - P v) := by abel
      conv_lhs => rw [this, map_add, hperp_zero (v - P v) hperp n, add_zero]
    simp_rw [hqv_eq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem : P v ∈ closure (Set.range A) := K.starProjection_apply_mem v
    obtain ⟨_, ⟨w, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 4) (by linarith)
    rw [dist_eq_norm] at hdist
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hrange_lim w) (ε / 4) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hwn := hN n hn
    rw [dist_eq_norm] at hwn
    calc ‖q n (P v) - P v‖
        = ‖q n (P v - A w) + (q n (A w) - A w) + (A w - P v)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖q n (P v - A w) + (q n (A w) - A w)‖ + ‖A w - P v‖ := norm_add_le _ _
      _ ≤ (‖q n (P v - A w)‖ + ‖q n (A w) - A w‖) + ‖A w - P v‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (2 * ‖P v - A w‖ + ‖q n (A w) - A w‖) + ‖P v - A w‖ := by
          rw [norm_sub_rev (A w) (P v)]
          gcongr
          calc ‖q n (P v - A w)‖ ≤ ‖q n‖ * ‖P v - A w‖ := (q n).le_opNorm _
            _ ≤ 2 * ‖P v - A w‖ := mul_le_mul_of_nonneg_right (hq_bdd n) (norm_nonneg _)
      _ < 2 * (ε / 4) + ε / 4 + ε / 4 := by linarith
      _ = ε := by ring
  have hP_comm_rep : ∀ g₁ g₂ : HeisenbergGroupN 1,
      (P * (π g₁ : H →L[ℂ] H) * P) * (P * (π g₂ : H →L[ℂ] H) * P) =
        (P * (π g₂ : H →L[ℂ] H) * P) * (P * (π g₁ : H →L[ℂ] H) * P) := by
    intro g₁ g₂
    have hP2 : P * P = P := (isStarProjection_starProjection (U := K)).isIdempotentElem.eq
    have h5 : P * (π g₁ : H →L[ℂ] H) * P * (π g₂ : H →L[ℂ] H) * P =
        P * (π g₂ : H →L[ℂ] H) * P * (π g₁ : H →L[ℂ] H) * P := by
      ext v
      have hlim : ∀ a b : HeisenbergGroupN 1,
          Tendsto (fun n ↦ (q n * (π a : H →L[ℂ] H) * q n * (π b : H →L[ℂ] H) * q n) v)
            atTop (𝓝 ((P * (π a : H →L[ℂ] H) * P * (π b : H →L[ℂ] H) * P) v)) := fun a b ↦ by
        have h1 : Tendsto (fun n ↦ q n v) atTop (𝓝 (P v)) := hq_strong v
        have h2 : Tendsto (fun n ↦ π b (q n v)) atTop (𝓝 (π b (P v))) :=
          (π b).continuous.continuousAt.tendsto.comp h1
        have h3 : Tendsto (fun n ↦ q n (π b (q n v))) atTop (𝓝 (P (π b (P v)))) :=
          tendsto_strong_comp_of_bdd hq_bdd hq_strong h2
        have h4 : Tendsto (fun n ↦ π a (q n (π b (q n v)))) atTop (𝓝 (π a (P (π b (P v))))) :=
          (π a).continuous.continuousAt.tendsto.comp h3
        exact tendsto_strong_comp_of_bdd hq_bdd hq_strong h4
      have hev : (fun n ↦ (q n * (π g₁ : H →L[ℂ] H) * q n * (π g₂ : H →L[ℂ] H) * q n) v) =ᶠ[atTop]
          fun n ↦ (q n * (π g₂ : H →L[ℂ] H) * q n * (π g₁ : H →L[ℂ] H) * q n) v := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact congrArg (fun X : H →L[ℂ] H ↦ X v) (hq_comm5 n hn g₁ g₂)
      exact tendsto_nhds_unique (hlim g₁ g₂) ((hlim g₂ g₁).congr' hev.symm)
    calc (P * (π g₁ : H →L[ℂ] H) * P) * (P * (π g₂ : H →L[ℂ] H) * P)
        = P * (π g₁ : H →L[ℂ] H) * (P * P) * (π g₂ : H →L[ℂ] H) * P := by simp only [mul_assoc]
      _ = P * (π g₁ : H →L[ℂ] H) * P * (π g₂ : H →L[ℂ] H) * P := by rw [hP2]
      _ = P * (π g₂ : H →L[ℂ] H) * P * (π g₁ : H →L[ℂ] H) * P := h5
      _ = P * (π g₂ : H →L[ℂ] H) * (P * P) * (π g₁ : H →L[ℂ] H) * P := by rw [hP2]
      _ = (P * (π g₂ : H →L[ℂ] H) * P) * (P * (π g₁ : H →L[ℂ] H) * P) := by simp only [mul_assoc]
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ R
  have hS_sub_span : (S : Set (H →L[ℂ] H)) ⊆ (Submodule.span ℂ R : Set (H →L[ℂ] H)) := by
    let spanAlg : StarSubalgebra ℂ (H →L[ℂ] H) :=
      { carrier := (Submodule.span ℂ R : Set (H →L[ℂ] H))
        add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
        zero_mem' := Submodule.zero_mem _
        one_mem' := Submodule.subset_span ⟨1, map_one π⟩
        mul_mem' := fun {x y} hx hy ↦ by
          refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ Submodule.span ℂ R) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨g₁, rfl⟩
            refine Submodule.span_induction
              (p := fun b _ ↦ (π g₁ : H →L[ℂ] H) * b ∈ Submodule.span ℂ R) ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨g₂, rfl⟩; exact Submodule.subset_span ⟨g₁ * g₂, map_mul π g₁ g₂⟩
            · simp
            · intro b₁ b₂ _ _ hb₁ hb₂; rw [mul_add]; exact Submodule.add_mem _ hb₁ hb₂
            · intro a b _ hb; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hb
          · simp
          · intro a₁ a₂ _ _ ha₁ ha₂; rw [add_mul]; exact Submodule.add_mem _ ha₁ ha₂
          · intro a b _ hb; rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hb
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, map_one π⟩)
        star_mem' := fun {x} hx ↦ by
          refine Submodule.span_induction (p :=
            fun a _ ↦ star a ∈ Submodule.span ℂ R) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨g, rfl⟩
            have hst : star (π g : H →L[ℂ] H) = (π g⁻¹ : H →L[ℂ] H) := by
              rw [ContinuousLinearMap.star_eq_adjoint, hπ.adjoint_eq_inv]
            rw [hst]; exact Submodule.subset_span ⟨g⁻¹, rfl⟩
          · simp
          · intro a₁ a₂ _ _ ha₁ ha₂; rw [star_add]; exact Submodule.add_mem _ ha₁ ha₂
          · intro a b _ hb; rw [star_smul]; exact Submodule.smul_mem _ (star a) hb }
    exact StarAlgebra.adjoin_le (S := spanAlg) fun x hx ↦ Submodule.subset_span hx
  have hP_comm_S : ∀ x ∈ S, ∀ y ∈ S,
      (P * x * P) * (P * y * P) = (P * y * P) * (P * x * P) := by
    intro x hx y hy
    have hx' : x ∈ Submodule.span ℂ R := hS_sub_span hx
    have hy' : y ∈ Submodule.span ℂ R := hS_sub_span hy
    refine Submodule.span_induction
      (p := fun a _ ↦ (P * a * P) * (P * y * P) = (P * y * P) * (P * a * P)) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨g₁, rfl⟩
      refine Submodule.span_induction
        (p := fun b _ ↦ (P * (π g₁ : H →L[ℂ] H) * P) * (P * b * P) =
          (P * b * P) * (P * (π g₁ : H →L[ℂ] H) * P)) ?_ ?_ ?_ ?_ hy'
      · rintro _ ⟨g₂, rfl⟩; exact hP_comm_rep g₁ g₂
      · simp
      · intro b₁ b₂ _ _ hb₁ hb₂; simp only [mul_add, add_mul] at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
      · intro a b _ hb; simp only [mul_smul_comm, smul_mul_assoc] at hb ⊢; rw [hb]
    · simp
    · intro a₁ a₂ _ _ ha₁ ha₂; simp only [mul_add, add_mul] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]
    · intro a b _ hb; simp only [mul_smul_comm, smul_mul_assoc] at hb ⊢; rw [hb]
  have hM_eq_S'' : (M : Set (H →L[ℂ] H)) = (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
    have hcomm_eq : (M.commutant : Set (H →L[ℂ] H)) = (S : Set (H →L[ℂ] H)).centralizer := by
      ext T
      rw [VonNeumannAlgebra.coe_commutant_adjoin]
      constructor
      · intro hT x hx
        have hx' : x ∈ Submodule.span ℂ R := hS_sub_span hx
        refine Submodule.span_induction (p := fun a _ ↦ a * T = T * a) ?_ ?_ ?_ ?_ hx'
        · rintro _ ⟨g, rfl⟩; exact hT (π g) (Or.inl ⟨g, rfl⟩)
        · simp
        · intro a₁ a₂ _ _ h1 h2; rw [add_mul, mul_add, h1, h2]
        · intro a b _ h1; rw [smul_mul_assoc, mul_smul_comm, h1]
      · intro hT x hx
        rcases hx with ⟨g, rfl⟩ | ⟨g, hg⟩
        · exact hT (π g) (StarAlgebra.subset_adjoin ℂ R ⟨g, rfl⟩)
        · have hx_eq : x = star (π g : H →L[ℂ] H) := by rw [← star_star x, ← hg]
          rw [hx_eq]
          exact hT (star (π g : H →L[ℂ] H))
            (star_mem (StarAlgebra.subset_adjoin ℂ R ⟨g, rfl⟩))
    rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.coe_commutant, hcomm_eq]
  have hWOT_ext : ∀ B : H →L[ℂ] H,
      (∀ x ∈ S, (P * x * P) * (P * B * P) = (P * B * P) * (P * x * P)) →
      ∀ x ∈ M, (P * x * P) * (P * B * P) = (P * B * P) * (P * x * P) := by
    intro B hBS x hx
    have hP2 : P * P = P := (isStarProjection_starProjection (U := K)).isIdempotentElem.eq
    let r : ℝ := (‖x‖ + 1)⁻¹
    have hr_pos : 0 < r := by positivity
    let x₁ : H →L[ℂ] H := r • x
    have hx₁_mem : x₁ ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ Metric.closedBall 0 1 := by
      refine ⟨?_, ?_⟩
      · rw [← hM_eq_S'']
        dsimp [x₁]; rw [← Complex.coe_smul]; exact M.smul_mem hx (r : ℂ)
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le]
        dsimp [r]; rw [inv_mul_eq_div, div_le_one (by positivity)]; linarith
    have hx₁_cl : ContinuousLinearMapWOT.ofCLM x₁ ∈
        closure (ContinuousLinearMapWOT.ofCLM ''
          ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
      rw [StarSubalgebra.closure_image_ofCLM_inter_closedBall S]
      exact ⟨x₁, hx₁_mem, rfl⟩
    have hcomm_x₁ : (P * x₁ * P) * (P * B * P) = (P * B * P) * (P * x₁ * P) := by
      ext v
      refine ext_inner_left ℂ fun w ↦ ?_
      let L : (H →WOT[ℂ] H) → ℂ := fun T ↦ ⟪P w, T (P (B (P v)))⟫_ℂ
      let R' : (H →WOT[ℂ] H) → ℂ := fun T ↦ ⟪P (star B (P w)), T (P v)⟫_ℂ
      have hL_cont : Continuous L := ContinuousLinearMapWOT.continuous_iff.mp continuous_id _ _
      have hR_cont : Continuous R' := ContinuousLinearMapWOT.continuous_iff.mp continuous_id _ _
      have hclosed : IsClosed {T : H →WOT[ℂ] H | L T = R' T} := isClosed_eq hL_cont hR_cont
      have hsub : ContinuousLinearMapWOT.ofCLM '' ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1) ⊆
          {T : H →WOT[ℂ] H | L T = R' T} := by
        rintro _ ⟨y, ⟨hyS, _⟩, rfl⟩
        change ⟪P w, y (P (B (P v)))⟫_ℂ = ⟪P (star B (P w)), y (P v)⟫_ℂ
        have h1 : ⟪P w, y (P (B (P v)))⟫_ℂ = ⟪w, ((P * y * P) * (P * B * P)) v⟫_ℂ := by
          rw [hadjP]; congr 1
          change P (y (P (B (P v)))) = (P * y * (P * P) * B * P) v; rw [hP2]; rfl
        have h2 : ⟪P (star B (P w)), y (P v)⟫_ℂ = ⟪w, ((P * B * P) * (P * y * P)) v⟫_ℂ := by
          rw [hadjP, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
            hadjP]; congr 1
          change P (B (P (y (P v)))) = (P * B * (P * P) * y * P) v; rw [hP2]; rfl
        rw [h1, h2, hBS y hyS]
      have hmem := closure_minimal hsub hclosed hx₁_cl
      change ⟪P w, x₁ (P (B (P v)))⟫_ℂ = ⟪P (star B (P w)), x₁ (P v)⟫_ℂ at hmem
      have h1 : ⟪P w, x₁ (P (B (P v)))⟫_ℂ = ⟪w, ((P * x₁ * P) * (P * B * P)) v⟫_ℂ := by
        rw [hadjP]; congr 1
        change P (x₁ (P (B (P v)))) = (P * x₁ * (P * P) * B * P) v; rw [hP2]; rfl
      have h2 : ⟪P (star B (P w)), x₁ (P v)⟫_ℂ = ⟪w, ((P * B * P) * (P * x₁ * P)) v⟫_ℂ := by
        rw [hadjP, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
          hadjP]; congr 1
        change P (B (P (x₁ (P v)))) = (P * B * (P * P) * x₁ * P) v; rw [hP2]; rfl
      rw [← h1, ← h2]; exact hmem
    have hinv : x = r⁻¹ • x₁ := by
      dsimp [x₁]; rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    rw [hinv]; simp only [mul_smul_comm, smul_mul_assoc, hcomm_x₁]
  have hP_comm_M : ∀ x ∈ M, ∀ y ∈ M,
      (P * x * P) * (P * y * P) = (P * y * P) * (P * x * P) := by
    intro x hx y hy
    have hstep1 : ∀ y' ∈ S, (P * x * P) * (P * y' * P) = (P * y' * P) * (P * x * P) :=
      fun y' hy' ↦ hWOT_ext y' (fun x' hx' ↦ hP_comm_S x' hx' y' hy') x hx
    exact (hWOT_ext x (fun y' hy' ↦ (hstep1 y' hy').symm) y hy).symm
  exact ⟨p, hp_ne, hp_le, hp_starProj, fun x y ↦ Subtype.ext (hP_comm_M x.1 x.2 y.1 y.2)⟩

/-! ### 4. Main Type I Theorems -/

/-- Every strongly continuous unitary representation of the 3-dimensional Heisenberg group
`HeisenbergGroupN 1` on a complete complex Hilbert space generates a Type I von Neumann algebra. -/
theorem isTypeI_adjoin_of_isUnitary_isStronglyContinuous
    (π : ContRepresentation ℂ (HeisenbergGroupN 1) H)
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    (VonNeumannAlgebra.adjoin
      (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H))).IsTypeI := by
  intro z hz0 hzc
  by_cases hU : ∀ τ : ℝ, (π ⟨0, 0, τ⟩ : H →L[ℂ] H) * z.1 = z.1
  · exact isTypeI_caseA hπ hz0 hzc hU
  · push Not at hU
    obtain ⟨τ₀, hτ₀⟩ := hU
    exact isTypeI_caseB hπ hcont hzc hτ₀

end TypeIProof

/-- The 3-dimensional real Heisenberg group `HeisenbergGroupN 1` is unconditionally a Type I
topological group under standard Lean axioms. -/
theorem isTypeIGroup_heisenbergOne : TopologicalGroup.IsTypeIGroup (HeisenbergGroupN 1) :=
  fun _ _ _ _ π hπ hcont ↦ isTypeI_adjoin_of_isUnitary_isStronglyContinuous π hπ hcont

end PaperLib.HeisenbergGroupN
