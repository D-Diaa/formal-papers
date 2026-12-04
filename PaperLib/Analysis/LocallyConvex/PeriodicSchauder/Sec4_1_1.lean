/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_1.BasisTheory
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_1.FourierDivergence
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_1.NuclearTrace
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_1.SmoothTorus

import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Periodic Schauder Bases — Section 4.1.1: Basic Concepts and Properties

This module assembles the foundational theory of frames, Schauder bases, Riesz bases, Markushevich
bases, Schatten–von Neumann and nuclear operators, the flagship nuclear Fréchet torus model
$C^\infty(\mathbb{T})$, and the classical $C(\mathbb{T})$ and $L^1(\mathbb{T})$ Fourier
divergence theorems:

1. **Finite-dimensional basic frames, Riesz bases, Markushevich bases, and locally convex
   Schauder bases** (`BasisTheory`):
   - Finite-dimensional $\mathbb{C}$-linear coordinate frames (`Module.finBasis`), basis-invariant
     traces (`LinearMap.trace_eq_sum_basis_coord`), and canonical absolute unconditional Schauder
     bases on finite-dimensional normed spaces.
   - `LocallyConvex.SchauderBasis`, `LocallyConvex.UnconditionalSchauderBasis`,
     `LocallyConvex.SeqSchauderBasis`, and `LocallyConvex.SchauderBasis.IsAbsolute`, with
     finite-rank projections, uniqueness, transport, and automatic unconditional convergence in
     complete Hausdorff polynormable spaces.
   - Characterization of Hilbert-space Riesz bases as topological linear images of Hilbert bases
     (`InnerProductSpace.isRieszBasis_iff_exists_hilbertBasis_cle`) and their embedding as
     unconditional Schauder bases (`InnerProductSpace.IsRieszBasis.toUnconditionalSchauderBasis`).
   - `LocallyConvex.IsMarkushevichBasis`, dense-range pushforward criterion, and the sharpness
     counterexample `LocallyConvex.exists_injective_denseRange_not_isMarkushevichBasis` on
     $\ell^2(\mathbb{N}, \mathbb{C})$.
2. **Smooth functions on the unit circle $C^\infty(\mathbb{T})$** (`SmoothTorus` & assembly below):
   - Nuclear Fréchet structure (`UnitAddCircle.SmoothFun.isFrechetSpace`,
     `UnitAddCircle.SmoothFun.isNuclearSpace`) via the Fourier isomorphism
     `UnitAddCircle.SmoothFun.fourierCoeffEquiv` onto the rapidly decreasing Köthe space
     $s(\mathbb{N})$.
   - The exponential system $e_m(x) = e^{2\pi i m x}$ packaged as an **absolute unconditional
     Schauder basis** `UnitAddCircle.SmoothFun.expSchauderBasis` of $C^\infty(\mathbb{T})$
     (`UnitAddCircle.SmoothFun.isAbsolute_expSchauderBasis`), together with its dense continuous
     embedding `UnitAddCircle.SmoothFun.toL2CLM` sending $e_m$ to the orthonormal Fourier basis of
     $L^2(\mathbb{T})$.
3. **Schatten–von Neumann ideals and nuclear trace formulas** (`NuclearTrace` & assembly below):
   - Inclusions $S_1 \subseteq S_2 \subseteq S_p$ ($p \ge 2$), nuclear = trace-class equivalence,
     and the Riesz-basis trace formula
     `ContinuousLinearMap.tsum_inner_dualFamily_apply_eq_operatorTrace`.
   - Projective tensor trace and well-defined Banach nuclear trace under the approximation property
     (`TauCeti.NuclearOperator.approxTrace`), together with Litvinov's Schauder-basis trace theorem
     (`SchauderBasis.hasSum_coord_apply_eq_nuclearTrace`,
     `UnconditionalSchauderBasis.hasSum_coord_apply_eq_nuclearTrace`).
   - Locally convex nuclear trace formula for barrelled polynormable spaces with an absolute
     unconditional Schauder basis (`LocallyConvex.SchauderBasis.hasSum_coord_apply_of_isNuclearRep`,
     `LocallyConvex.SchauderBasis.tsum_diag_eq_of_isNuclearRep`) and its concrete specialization
     to nuclear endomorphisms of $C^\infty(\mathbb{T})$
     (`UnitAddCircle.SmoothFun.hasSum_fourierCoeff_apply_expMode_of_isNuclearRep`).
4. **Classical Fourier-series divergence in $C(\mathbb{T})$ and $L^1(\mathbb{T})$**
   (`FourierDivergence`):
   - Exact Lebesgue-constant operator norms, harmonic lower bound, and Banach–Steinhaus divergence
     in $C(\mathbb{T})$ and $L^1(\mathbb{T})$.

## Main declarations

- `UnitAddCircle.SmoothFun.expSchauderBasis`: the exponential system $\{e_m\}_{m \in \mathbb{Z}}$
  as a `LocallyConvex.UnconditionalSchauderBasis ℤ ℂ UnitAddCircle.SmoothFun`.
- `UnitAddCircle.SmoothFun.isAbsolute_expSchauderBasis`: the exponential Schauder basis of
  $C^\infty(\mathbb{T})$ is absolute.
- `UnitAddCircle.SmoothFun.isMarkushevichBasis_expMode`: the exponential system is a Markushevich
  basis of $C^\infty(\mathbb{T})$.
- `LocallyConvex.SchauderBasis.equicontinuous_proj_of_isAbsolute`: in a barrelled polynormable
  space, the finite projections of an absolute unconditional Schauder basis are uniformly
  equicontinuous (via Banach–Steinhaus).
- `LocallyConvex.SchauderBasis.hasSum_coord_apply_of_isNuclearRep`: for any nuclear operator
  `T : E →L[𝕜] E` on a Hausdorff barrelled polynormable space `E` equipped with an absolute
  unconditional Schauder basis `b`, the basis diagonal series `i ↦ b.coord i (T (b i))` converges
  unconditionally to `∑' n, a n * f n (y n)` for every nuclear representation `(a, f, y)` of `T`.
- `LocallyConvex.SchauderBasis.tsum_diag_eq_of_isNuclearRep`: representation independence of the
  nuclear trace on a Hausdorff barrelled polynormable space admitting an absolute unconditional
  Schauder basis.
- `UnitAddCircle.SmoothFun.hasSum_fourierCoeff_apply_expMode_of_isNuclearRep`: Litvinov-type
  nuclear trace formula on $C^\infty(\mathbb{T})$ computed in the exponential Schauder basis.
- `UnitAddCircle.SmoothFun.dyadicFourierMultiplier`: concrete nuclear endomorphism of
  $C^\infty(\mathbb{T})$ acting by $e_m \mapsto 2^{-|m|} e_m$, witnessing
  `LocallyConvex.IsNuclearOperator` with exact nuclear trace $3$
  (`UnitAddCircle.SmoothFun.dyadicFourierMultiplier_isNuclear_and_trace_eq_three`).

## Source correspondence

Assembles Section 4.1.1 (basic concepts and properties of finite frames, Hilbert/Riesz/Markushevich
bases, Schauder and absolute Schauder bases, $C^\infty(\mathbb{T})$ vs.
$C(\mathbb{T})$/$L^1(\mathbb{T})$ Fourier convergence, Schatten–von Neumann classes, and nuclear
trace computation via Schauder bases).
-/

@[expose] public section

open AddCircle Filter Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: The exponential system as an absolute Schauder basis of `C^∞(𝕋)` -/

namespace UnitAddCircle

namespace SmoothFun

/-- The exponential system `{expMode m}_{m ∈ ℤ}` with continuous Fourier coefficient functionals
`fourierCoeffCLM m` as an unconditional `LocallyConvex.SchauderBasis` of the nuclear Fréchet space
`C^∞(𝕋)`. -/
noncomputable def expSchauderBasis :
    LocallyConvex.UnconditionalSchauderBasis ℤ ℂ SmoothFun where
  basis := expMode
  coord := fourierCoeffCLM
  ortho m n := by
    rw [fourierCoeffCLM_expMode]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  expansion := hasSum_fourierSeries

@[simp]
theorem expSchauderBasis_apply (m : ℤ) : expSchauderBasis m = expMode m := rfl

@[simp]
theorem expSchauderBasis_coord (m : ℤ) : expSchauderBasis.coord m = fourierCoeffCLM m := rfl

/-- The exponential Schauder basis of `C^∞(𝕋)` is **absolute**: for every continuous seminorm `p`
on `SmoothFun` and every `f : SmoothFun`, `∑ m : ℤ, ‖fourierCoeffCLM m f‖ * p (expMode m)` is
summable. -/
theorem isAbsolute_expSchauderBasis : expSchauderBasis.IsAbsolute := by
  rw [LocallyConvex.SchauderBasis.isAbsolute_iff]
  intro p hp f
  exact summable_norm_fourierCoeff_mul_seminorm hp f

/-- The exponential system `(expMode, fourierCoeffCLM)` is a Markushevich basis of `C^∞(𝕋)`. -/
theorem isMarkushevichBasis_expMode :
    LocallyConvex.IsMarkushevichBasis expMode fourierCoeffCLM :=
  expSchauderBasis.isMarkushevichBasis

end SmoothFun

end UnitAddCircle

/-! ### Part 2: Equicontinuity and nuclear trace formula for absolute Schauder bases -/

namespace LocallyConvex

namespace SchauderBasis

section BarrelledAbsoluteTrace

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]

/-- In a barrelled topological vector space `E`, the finite coordinate projections `b.proj A` of an
absolute unconditional Schauder basis `b` are uniformly equicontinuous: every continuous seminorm
`p` is uniformly bounded on `{b.proj A | A : Finset ι}` by `C * q` for some continuous seminorm
`q` and constant `C ≥ 0`. -/
theorem equicontinuous_proj_of_isAbsolute (b : UnconditionalSchauderBasis ι 𝕜 E)
    (habs : b.IsAbsolute) (p : Seminorm 𝕜 E) (hp : Continuous p) :
    ∃ (q : Seminorm 𝕜 E) (C : ℝ), Continuous q ∧ 0 ≤ C ∧
      ∀ (A : Finset ι) (x : E), p (∑ i ∈ A, b.coord i x • b i) ≤ C * q x := by
  have hbdd : BddAbove (Set.range fun A : Finset ι ↦ p.comp (b.proj A).toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    refine ⟨∑' i, ‖b.coord i x‖ * p (b i), ?_⟩
    rintro _ ⟨A, rfl⟩
    dsimp only
    rw [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, proj_apply]
    have htri : p (∑ i ∈ A, b.coord i x • b i) ≤ ∑ i ∈ A, ‖b.coord i x‖ * p (b i) := by
      classical
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        refine (map_add_le_add p _ _).trans ?_
        rw [map_smul_eq_mul]
        exact add_le_add le_rfl ih
    exact htri.trans ((habs p hp x).sum_le_tsum A fun i _ ↦
      mul_nonneg (norm_nonneg _) (apply_nonneg p _))
  have hq_cont : Continuous (⇑(⨆ A : Finset ι, p.comp (b.proj A).toLinearMap : Seminorm 𝕜 E)) := by
    rw [Seminorm.coe_iSup_eq hbdd]
    exact Seminorm.continuous_iSup (fun A ↦ p.comp (b.proj A).toLinearMap)
      (fun A ↦ hp.comp (b.proj A).continuous) hbdd
  refine ⟨⨆ A : Finset ι, p.comp (b.proj A).toLinearMap, 1, hq_cont, zero_le_one, fun A x ↦ ?_⟩
  rw [one_mul]
  have hle : p.comp (b.proj A).toLinearMap ≤ ⨆ B : Finset ι, p.comp (b.proj B).toLinearMap :=
    le_ciSup hbdd A
  simpa [proj_apply] using hle x

/-- **Nuclear trace formula in an absolute Schauder basis (Litvinov).** Let `E` be a barrelled
polynormable space (in particular any Fréchet space) with an absolute unconditional Schauder basis
`b`, and let `T : E →L[𝕜] E` admit a nuclear representation `(a, f, y)`. Then the diagonal series
`i ↦ b.coord i (T (b i))` is unconditionally summable to `∑' n, a n * f n (y n)`. -/
theorem hasSum_coord_apply_of_isNuclearRep [PolynormableSpace 𝕜 E]
    (b : UnconditionalSchauderBasis ι 𝕜 E) (habs : b.IsAbsolute)
    {T : E →L[𝕜] E} {a : ℕ → 𝕜} {f : ℕ → StrongDual 𝕜 E} {y : ℕ → E}
    (hrep : IsNuclearRep T a f y) :
    HasSum (fun i ↦ b.coord i (T (b i))) (∑' n, a n * f n (y n)) :=
  hrep.tendsto_sum_coord_apply
    (b := b) (c := b.coord) (l := atTop)
    (fun x ↦ b.expansion x)
    (fun p hp ↦ b.equicontinuous_proj_of_isAbsolute habs p hp)

/-- **Representation independence of the nuclear trace.** On a barrelled polynormable
space admitting an absolute unconditional Schauder basis, any two nuclear representations
`(a₁, f₁, y₁)` and `(a₂, f₂, y₂)` of an endomorphism `T : E →L[𝕜] E` have the same trace sum
`∑' n, a₁ n * f₁ n (y₁ n) = ∑' n, a₂ n * f₂ n (y₂ n)`. -/
theorem tsum_diag_eq_of_isNuclearRep [PolynormableSpace 𝕜 E]
    (b : UnconditionalSchauderBasis ι 𝕜 E) (habs : b.IsAbsolute)
    {T : E →L[𝕜] E}
    {a₁ a₂ : ℕ → 𝕜} {f₁ f₂ : ℕ → StrongDual 𝕜 E} {y₁ y₂ : ℕ → E}
    (hrep₁ : IsNuclearRep T a₁ f₁ y₁) (hrep₂ : IsNuclearRep T a₂ f₂ y₂) :
    (∑' n, a₁ n * f₁ n (y₁ n)) = ∑' n, a₂ n * f₂ n (y₂ n) :=
  hrep₁.tsum_diag_eq_of_equicontinuous_projections hrep₂
    (b := b) (c := b.coord) (l := atTop)
    (fun x ↦ b.expansion x)
    (fun p hp ↦ b.equicontinuous_proj_of_isAbsolute habs p hp)

end BarrelledAbsoluteTrace

end SchauderBasis

end LocallyConvex

/-! ### Part 3: Nuclear trace formula and concrete nuclear endomorphism witness on `C^∞(𝕋)` -/

namespace UnitAddCircle

namespace SmoothFun

/-- The smooth torus Fréchet space `C^∞(𝕋)` is barrelled (being a Fréchet, hence Baire, space). -/
instance instBarrelledSpace : BarrelledSpace ℂ SmoothFun :=
  isFrechetSpace.barrelledSpace

/-- The smooth torus Fréchet space `C^∞(𝕋)` is polynormable (generated by `ckSeminorm`). -/
instance instPolynormableSpace : PolynormableSpace ℂ SmoothFun :=
  withSeminorms_ckSeminorm.toPolynormableSpace

/-- **Nuclear trace formula on `C^∞(𝕋)` in the exponential Schauder basis.** For any nuclear
endomorphism `T : C^∞(𝕋) →L[ℂ] C^∞(𝕋)` with nuclear representation `(a, f, y)`, the Fourier
diagonal series `m ↦ fourierCoeffCLM m (T (expMode m))` converges unconditionally to
`∑' n, a n * f n (y n)`. -/
theorem hasSum_fourierCoeff_apply_expMode_of_isNuclearRep
    {T : SmoothFun →L[ℂ] SmoothFun}
    {a : ℕ → ℂ} {f : ℕ → StrongDual ℂ SmoothFun} {y : ℕ → SmoothFun}
    (hrep : LocallyConvex.IsNuclearRep T a f y) :
    HasSum (fun m : ℤ ↦ fourierCoeffCLM m (T (expMode m))) (∑' n, a n * f n (y n)) :=
  expSchauderBasis.hasSum_coord_apply_of_isNuclearRep isAbsolute_expSchauderBasis hrep

/-- Representation independence of the nuclear trace for nuclear endomorphisms of `C^∞(𝕋)`. -/
theorem tsum_diag_eq_of_isNuclearRep
    {T : SmoothFun →L[ℂ] SmoothFun}
    {a₁ a₂ : ℕ → ℂ} {f₁ f₂ : ℕ → StrongDual ℂ SmoothFun} {y₁ y₂ : ℕ → SmoothFun}
    (hrep₁ : LocallyConvex.IsNuclearRep T a₁ f₁ y₁)
    (hrep₂ : LocallyConvex.IsNuclearRep T a₂ f₂ y₂) :
    (∑' n, a₁ n * f₁ n (y₁ n)) = ∑' n, a₂ n * f₂ n (y₂ n) :=
  expSchauderBasis.tsum_diag_eq_of_isNuclearRep isAbsolute_expSchauderBasis hrep₁ hrep₂

section DyadicMultiplierWitness

private lemma hasSum_half_pow_natAbs_complex :
    HasSum (fun m : ℤ ↦ ((1 / 2 : ℂ) ^ m.natAbs)) (3 : ℂ) := by
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) (2 : ℂ) := by
    convert hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℂ)) (by norm_num) using 1
    norm_num
  have hpos : HasSum (fun n : ℕ ↦ (1 / 2 : ℂ) ^ (n + 1)) (1 : ℂ) := by
    have h := hgeom.mul_left (1 / 2 : ℂ)
    convert h using 1
    · ext n; rw [pow_succ']
    · norm_num
  have hsum_inl : HasSum (fun x : ℕ ⊕ ℕ ↦ Sum.elim (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n)
      (fun _ : ℕ ↦ (0 : ℂ)) x) (2 : ℂ) := by
    refine (Function.Injective.hasSum_iff Sum.inl_injective ?_).mp hgeom
    intro x hx
    cases x with
    | inl n => exact (hx ⟨n, rfl⟩).elim
    | inr n => rfl
  have hsum_inr : HasSum (fun x : ℕ ⊕ ℕ ↦ Sum.elim (fun _ : ℕ ↦ (0 : ℂ))
      (fun n : ℕ ↦ (1 / 2 : ℂ) ^ (n + 1)) x) (1 : ℂ) := by
    refine (Function.Injective.hasSum_iff Sum.inr_injective ?_).mp hpos
    intro x hx
    cases x with
    | inl n => rfl
    | inr n => exact (hx ⟨n, rfl⟩).elim
  let e : ℕ ⊕ ℕ ≃ ℤ := Equiv.intEquivNatSumNat.symm
  have hsum_sum : HasSum (fun x : ℕ ⊕ ℕ ↦ (1 / 2 : ℂ) ^ (e x).natAbs) ((2 : ℂ) + 1) := by
    refine (hsum_inl.add hsum_inr).congr_fun fun x ↦ ?_
    cases x with
    | inl n => simp [e, Equiv.intEquivNatSumNat]
    | inr n => simp [e, Equiv.intEquivNatSumNat, Int.natAbs_negSucc]
  have hZ : HasSum (fun m : ℤ ↦ (1 / 2 : ℂ) ^ m.natAbs) ((2 : ℂ) + 1) :=
    (e.hasSum_iff (f := fun m : ℤ ↦ (1 / 2 : ℂ) ^ m.natAbs)).mp hsum_sum
  simpa [show (2 : ℂ) + 1 = 3 by norm_num] using hZ

/-- Concrete dyadic smoothing Fourier multiplier on `C^∞(𝕋)` sending `e_m ↦ 2^{-|m|} e_m`,
realized via `fourierCoeffEquiv` as a continuous linear endomorphism of `SmoothFun`. -/
noncomputable def dyadicFourierMultiplier : SmoothFun →L[ℂ] SmoothFun :=
  let toLM : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix →ₗ[ℂ]
      KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
    { toFun := fun c ↦
        { toFun := fun n ↦ ((1 / 2 : ℂ) ^ (Equiv.intEquivNat.symm n).natAbs) * c n
          mem' := fun k ↦ by
            have hy_sum : Summable (fun n : ℕ ↦ ‖(rapidlyDecreasingMatrix n k : ℂ) * c n‖) := by
              let y := KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k c
              have hsum := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y).summable
              refine hsum.congr fun n ↦ ?_
              have hc : y n = (rapidlyDecreasingMatrix n k : ℂ) * c n :=
                KoetheSpace.weightMap_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
                  rapidlyDecreasingMatrix k c n
              rw [hc, ENNReal.toReal_one, Real.rpow_one]
            have hmem : Memℓp (fun n : ℕ ↦
                (rapidlyDecreasingMatrix n k : ℂ) *
                  (((1 / 2 : ℂ) ^ (Equiv.intEquivNat.symm n).natAbs) * c n)) 1 := by
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
              simp only [ENNReal.toReal_one, Real.rpow_one]
              refine hy_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
              rw [← mul_assoc, mul_right_comm, norm_mul, norm_pow]
              have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
              rw [hhalf]
              calc ‖(rapidlyDecreasingMatrix n k : ℂ) * c n‖ *
                      (1 / 2 : ℝ) ^ (Equiv.intEquivNat.symm n).natAbs
                  ≤ ‖(rapidlyDecreasingMatrix n k : ℂ) * c n‖ * 1 :=
                    mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
                      (norm_nonneg _)
                _ = ‖(rapidlyDecreasingMatrix n k : ℂ) * c n‖ := mul_one _
            exact ⟨⟨_, hmem⟩, fun _ ↦ rfl⟩ }
      map_add' := fun c d ↦ KoetheSpace.ext_of_forall fun n ↦ by
        change ((1 / 2 : ℂ) ^ (Equiv.intEquivNat.symm n).natAbs) * (c + d) n = _
        rw [KoetheSpace.coe_add, mul_add]; rfl
      map_smul' := fun a c ↦ KoetheSpace.ext_of_forall fun n ↦ by
        change ((1 / 2 : ℂ) ^ (Equiv.intEquivNat.symm n).natAbs) * (a • c) n = _
        rw [KoetheSpace.coe_smul, smul_eq_mul, mul_left_comm]; rfl }
  let diagCLM : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix →L[ℂ]
      KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
    { __ := toLM
      cont := (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
          rapidlyDecreasingMatrix).continuous_of_isBounded
        (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) toLM fun k ↦
          ⟨{k}, 1, fun c ↦ by
            simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply]
            let y₁ := KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k
              (toLM c)
            let y₂ := KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k c
            change ‖y₁‖ ≤ ‖y₂‖
            have h1 : HasSum (fun n : ℕ ↦ ‖y₁ n‖) ‖y₁‖ := by
              simpa only [ENNReal.toReal_one, Real.rpow_one] using
                lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y₁
            have h2 : HasSum (fun n : ℕ ↦ ‖y₂ n‖) ‖y₂‖ := by
              simpa only [ENNReal.toReal_one, Real.rpow_one] using
                lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y₂
            refine hasSum_le (fun n ↦ ?_) h1 h2
            have hc1 : y₁ n = (rapidlyDecreasingMatrix n k : ℂ) *
                (((1 / 2 : ℂ) ^ (Equiv.intEquivNat.symm n).natAbs) * c n) :=
              KoetheSpace.weightMap_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
                rapidlyDecreasingMatrix k (toLM c) n
            have hc2 : y₂ n = (rapidlyDecreasingMatrix n k : ℂ) * c n :=
              KoetheSpace.weightMap_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
                rapidlyDecreasingMatrix k c n
            rw [hc1, hc2, ← mul_assoc, mul_right_comm, norm_mul, norm_pow]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            calc ‖(rapidlyDecreasingMatrix n k : ℂ) * c n‖ *
                    (1 / 2 : ℝ) ^ (Equiv.intEquivNat.symm n).natAbs
                ≤ ‖(rapidlyDecreasingMatrix n k : ℂ) * c n‖ * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
                    (norm_nonneg _)
              _ = ‖(rapidlyDecreasingMatrix n k : ℂ) * c n‖ := mul_one _⟩ }
  (fourierCoeffEquiv.symm :
      KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix →L[ℂ] SmoothFun).comp
    (diagCLM.comp
      (fourierCoeffEquiv :
        SmoothFun →L[ℂ] KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix))

/-- Fourier coefficients of `dyadicFourierMultiplier g` are scaled by `2^{-|m|}`. -/
theorem fourierCoeffCLM_dyadicFourierMultiplier (m : ℤ) (g : SmoothFun) :
    fourierCoeffCLM m (dyadicFourierMultiplier g) =
      (1 / 2 : ℂ) ^ m.natAbs * fourierCoeffCLM m g := by
  have h1 : fourierCoeffEquiv (dyadicFourierMultiplier g) (Equiv.intEquivNat m) =
      (1 / 2 : ℂ) ^ m.natAbs * fourierCoeffCLM m g := by
    unfold dyadicFourierMultiplier
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [fourierCoeffEquiv_apply]
  simpa [fourierCoeffEquiv_apply] using h1

@[simp]
theorem dyadicFourierMultiplier_expMode (m : ℤ) :
    dyadicFourierMultiplier (expMode m) = ((1 / 2 : ℂ) ^ m.natAbs) • expMode m := by
  apply fourierCoeffEquiv.injective
  refine KoetheSpace.ext_of_forall fun n ↦ ?_
  rw [fourierCoeffEquiv_apply, fourierCoeffCLM_dyadicFourierMultiplier, fourierCoeffEquiv_apply,
    map_smul, smul_eq_mul, fourierCoeffCLM_expMode]
  split_ifs with hnm
  · subst hnm; simp
  · simp

/-- Non-vacuity witness on the nuclear Fréchet space `C^∞(𝕋)`: the dyadic smoothing Fourier
multiplier `dyadicFourierMultiplier` is a locally convex nuclear operator whose exponential
Schauder-basis trace equals `3 = ∑_{m ∈ ℤ} 2^{-|m|}`. -/
theorem dyadicFourierMultiplier_isNuclear_and_trace_eq_three :
    LocallyConvex.IsNuclearOperator dyadicFourierMultiplier ∧
      HasSum (fun m : ℤ ↦ fourierCoeffCLM m (dyadicFourierMultiplier (expMode m))) (3 : ℂ) := by
  let e := Equiv.intEquivNat.symm
  let a : ℕ → ℂ := fun n ↦ ((3 / 4 : ℂ) ^ (e n).natAbs)
  let f : ℕ → StrongDual ℂ SmoothFun := fun n ↦ fourierCoeffCLM (e n)
  let y : ℕ → SmoothFun := fun n ↦ ((2 / 3 : ℂ) ^ (e n).natAbs) • expMode (e n)
  have ha : Summable (fun n : ℕ ↦ ‖a n‖) := by
    rw [show (fun n : ℕ ↦ ‖a n‖) = (fun m : ℤ ↦ (3 / 4 : ℝ) ^ m.natAbs) ∘ e by
      ext n; simp [a, norm_pow]]
    rw [e.summable_iff]
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    · simpa [Int.natAbs_neg] using
        summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hf : ∃ p : Seminorm ℂ SmoothFun, Continuous p ∧ ∀ n x, ‖f n x‖ ≤ p x :=
    ⟨ckSeminorm 0, withSeminorms_ckSeminorm.continuous_seminorm 0,
      fun n x ↦ norm_fourierCoeffCLM_le (e n) x⟩
  have hy : Bornology.IsVonNBounded ℂ (Set.range y) := by
    rw [withSeminorms_ckSeminorm.isVonNBounded_iff_seminorm_bddAbove]
    intro k
    have hlim : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n * (1 + 2 * Real.pi * (n : ℝ)) ^ k)
        atTop (𝓝 0) := by
      have hsum : Summable (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n * (1 + 2 * Real.pi * (n : ℝ)) ^ k) := by
        have hgeom := summable_pow_mul_geometric_of_norm_lt_one k (r := (2 / 3 : ℝ)) (by norm_num)
        have hdom : Summable (fun n : ℕ ↦
            (2 ^ k : ℝ) * ((2 / 3 : ℝ) ^ n) +
              (2 ^ k * (2 * Real.pi) ^ k : ℝ) * ((n : ℝ) ^ k * (2 / 3 : ℝ) ^ n)) :=
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
            (hgeom.mul_left _)
        refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        have hpow : (1 + 2 * Real.pi * (n : ℝ)) ^ k ≤
            2 ^ k * (1 + (2 * Real.pi * (n : ℝ)) ^ k) :=
          (add_pow_le zero_le_one (by positivity) k).trans <| by
            rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le k 1]
        calc (2 / 3 : ℝ) ^ n * (1 + 2 * Real.pi * (n : ℝ)) ^ k
            ≤ (2 / 3 : ℝ) ^ n * (2 ^ k * (1 + (2 * Real.pi * (n : ℝ)) ^ k)) := by gcongr
          _ = (2 ^ k : ℝ) * ((2 / 3 : ℝ) ^ n) +
                (2 ^ k * (2 * Real.pi) ^ k : ℝ) * ((n : ℝ) ^ k * (2 / 3 : ℝ) ^ n) := by
              rw [mul_pow]; ring
      exact hsum.tendsto_atTop_zero
    obtain ⟨M, hM⟩ := hlim.bddAbove_range
    refine ⟨M, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [map_smul_eq_mul, norm_pow]
    have h23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
    rw [h23]
    have hck := ckSeminorm_expMode_le k (e n)
    have habs : |((e n : ℤ) : ℝ)| = ((e n).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs] at hck
    exact (mul_le_mul_of_nonneg_left hck (by positivity)).trans (hM ⟨(e n).natAbs, rfl⟩)
  have hrep : LocallyConvex.IsNuclearRep dyadicFourierMultiplier a f y := by
    refine ⟨ha, hf, hy, fun g ↦ ?_⟩
    have hfac (n : ℕ) :
        a n • f n g • y n =
          ((1 / 2 : ℂ) ^ (e n).natAbs * fourierCoeffCLM (e n) g) • expMode (e n) := by
      simp only [a, f, y, smul_smul]
      congr 1
      have hprod : (3 / 4 : ℂ) ^ (e n).natAbs * (2 / 3 : ℂ) ^ (e n).natAbs =
          (1 / 2 : ℂ) ^ (e n).natAbs := by
        rw [← mul_pow]; congr 1; norm_num
      calc (3 / 4 : ℂ) ^ (e n).natAbs * (fourierCoeffCLM (e n) g * (2 / 3 : ℂ) ^ (e n).natAbs)
          = ((3 / 4 : ℂ) ^ (e n).natAbs * (2 / 3 : ℂ) ^ (e n).natAbs) *
              fourierCoeffCLM (e n) g := by ring
        _ = (1 / 2 : ℂ) ^ (e n).natAbs * fourierCoeffCLM (e n) g := by rw [hprod]
    simp_rw [hfac]
    refine (e.hasSum_iff (f := fun m : ℤ ↦
        ((1 / 2 : ℂ) ^ m.natAbs * fourierCoeffCLM m g) • expMode m)).mpr ?_
    have hexp := hasSum_fourierSeries (dyadicFourierMultiplier g)
    refine hexp.congr_fun fun m ↦ ?_
    rw [fourierCoeffCLM_dyadicFourierMultiplier]
  have htr_diag : (∑' n, a n * f n (y n)) = (3 : ℂ) := by
    have hterm : (fun n : ℕ ↦ a n * f n (y n)) = fun n : ℕ ↦ (1 / 2 : ℂ) ^ (e n).natAbs := by
      ext n
      simp only [a, f, y, map_smul, fourierCoeffCLM_expMode, ↓reduceIte, smul_eq_mul, mul_one]
      rw [← mul_pow]
      congr 1
      norm_num
    rw [hterm, e.tsum_eq (fun m : ℤ ↦ (1 / 2 : ℂ) ^ m.natAbs)]
    exact hasSum_half_pow_natAbs_complex.tsum_eq
  refine ⟨⟨a, f, y, hrep⟩, ?_⟩
  simpa only [htr_diag] using hasSum_fourierCoeff_apply_expMode_of_isNuclearRep hrep

end DyadicMultiplierWitness

end SmoothFun

end UnitAddCircle
