/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DividedPowerAlgebra.Init
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.DividedPowerAlgebra.TensorPower

/-!
# Affine Divided-Power Multiplicative Group Scheme `𝔾_m^♯`

This module constructs the affine divided-power multiplicative group scheme `𝔾_m^♯` over an
arbitrary commutative ring `R`, together with its coordinate ring `D_{𝔾_m}({1}) = Γ_R(R)`,
divided-power basis `{(u - 1)^{[n]}}`, multiplicative bialgebra structure, and localized
Hopf algebra `H_{𝔾_m^♯}(R) = D_{𝔾_m}({1})[u⁻¹]`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.FormalScheme.GmSharpPDAlgebra`: divided-power envelope
  `D_{𝔾_m}({1}) := DividedPowerAlgebra R R` with generators `gmSharpDP R n = (u - 1)^{[n]}`,
  coordinate `gmSharpX R = x`, and multiplicative coordinate `gmSharpCoordU R = u = 1 + x`.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpLiftSeq`: universal `R`-algebra lift from
  `GmSharpPDAlgebra R` sending `(u - 1)^{[n]}` to a divided-power sequence `c n`.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpCoeff` and
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpBasis`: dual coordinate functionals `γ_n` and
  the canonical free `R`-basis `{(u - 1)^{[n]}}_{n : ℕ}` of `GmSharpPDAlgebra R`.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpComulAlgHom`,
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpCounitAlgHom`, and
  `PaperLib.AlgebraicGeometry.FormalScheme.instBialgebraGmSharpPDAlgebra`: multiplicative
  commutative `R`-bialgebra structure on `GmSharpPDAlgebra R`.
* `PaperLib.AlgebraicGeometry.FormalScheme.GmSharpHopf`,
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpHopfComulAlgHom`,
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpHopfCounitAlgHom`,
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpHopfAntipodeAlgHom`, and
  `PaperLib.AlgebraicGeometry.FormalScheme.instHopfAlgebraGmSharpHopf`: localized commutative
  `R`-Hopf algebra `D_{𝔾_m}({1})[u⁻¹]` and its antipode.

## Main results

* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpPDAlgebra_algHom_ext` and
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpHopf_algHom_ext`: algebra-homomorphism
  extensionality on divided-power generators.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharp_eq_sum_range_dp`: finite divided-power
  basis expansion in `GmSharpPDAlgebra R`.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharp_comul_dp` and
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharp_comul_coordU`: comultiplication formulas
  `Δ((u - 1)^{[n]}) = ∑_{a+b=n} (u - 1)^{[a]} ⊗ u^a (u - 1)^{[b]}` and `Δ(u) = u ⊗ u`.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpHopf_antipode_apply_dp`,
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpHopf_antipode_apply_u`, and
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpHopf_antipode_apply_uInv`: antipode formulas
  `S((u - 1)^{[n]}) = (-u⁻¹)^n (u - 1)^{[n]}`, `S(u) = u⁻¹`, and `S(u⁻¹) = u`.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, preprint (2022), arXiv:2201.06120.
* N. Roby, *Lois polynômes et lois formelles en théorie des modules*, Ann. Sci. Éc. Norm.
  Supér. (3) **80** (1963), no. 3, 213–348, doi:10.24033/asens.1124.
* N. Roby, *Les Algèbres à Puissances Divisées*, Bull. Sci. Math. (2) **89** (1965), 75–91.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Graduate Texts in Mathematics 66,
  Springer-Verlag, New York, 1979, doi:10.1007/978-1-4612-6217-6.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series
  in Mathematics 82, American Mathematical Society, 1993, doi:10.1090/cbms/082.
-/

public section

noncomputable section

open Finset TensorProduct
open scoped DirectSum TensorProduct

namespace PaperLib.AlgebraicGeometry.FormalScheme

universe u

/-! ### Section 1: Affine Divided-Power Group Scheme `𝔾_m^♯` -/

section GmSharpAlgebra

variable (R : Type u) [CommRing R]

/-- Divided-power envelope `D_{𝔾_m}({1}) = Γ_R(R)` of the identity in `𝔾_m`. -/
abbrev GmSharpPDAlgebra : Type u := DividedPowerAlgebra R R

/-- The `n`-th divided-power generator `(u - 1)^{[n]} = dp R n 1`. -/
@[expose] def gmSharpDP (n : ℕ) : GmSharpPDAlgebra R := DividedPowerAlgebra.dp R n (1 : R)

/-- The coordinate `x = u - 1 = dp R 1 1`. -/
@[expose] def gmSharpX : GmSharpPDAlgebra R := DividedPowerAlgebra.dp R 1 (1 : R)

/-- The multiplicative coordinate `u = 1 + x`. -/
@[expose] def gmSharpCoordU : GmSharpPDAlgebra R := 1 + DividedPowerAlgebra.dp R 1 (1 : R)

/-- The zeroth divided-power generator `(u - 1)^{[0]}` equals `1`. -/
@[simp] theorem gmSharpDP_zero : gmSharpDP R 0 = 1 := DividedPowerAlgebra.dp_zero

/-- The coordinate `x` equals the degree-one divided-power generator `(u - 1)^{[1]}`. -/
theorem gmSharpX_eq_gmSharpDP_one : gmSharpX R = gmSharpDP R 1 := rfl

/-- The multiplicative coordinate `u` decomposes as `1 + x`. -/
theorem gmSharpCoordU_def : gmSharpCoordU R = 1 + gmSharpX R := rfl

/-- Divided-power multiplication law on generators `(u - 1)^{[m]}`. -/
theorem gmSharpDP_mul (m n : ℕ) :
    gmSharpDP R m * gmSharpDP R n = (m + n).choose m • gmSharpDP R (m + n) :=
  DividedPowerAlgebra.dp_mul

/-- Express `dp R n r` as the `R`-multiple `r ^ n • (u - 1)^{[n]}`. -/
theorem gmSharpDP_eq_dp_one (n : ℕ) (r : R) :
    DividedPowerAlgebra.dp R n r = r ^ n • gmSharpDP R n := by
  simpa [gmSharpDP] using DividedPowerAlgebra.dp_smul (R := R) (r := r) (n := n) (m := (1 : R))

end GmSharpAlgebra

section GmSharpLift

/-- Algebra-homomorphism extensionality for `GmSharpPDAlgebra R` on `gmSharpDP R n`. -/
theorem gmSharpPDAlgebra_algHom_ext {R : Type u} {A : Type*} [CommRing R] [CommSemiring A]
    [Algebra R A] {f g : GmSharpPDAlgebra R →ₐ[R] A}
    (h : ∀ n : ℕ, f (gmSharpDP R n) = g (gmSharpDP R n)) : f = g :=
  DividedPowerAlgebra.algHom_ext fun n _ ↦ by rw [gmSharpDP_eq_dp_one, map_smul, map_smul, h n]

/-- Construct an `R`-algebra homomorphism out of `GmSharpPDAlgebra R` from a DP sequence. -/
def gmSharpLiftSeq {R : Type u} {A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
    (c : ℕ → A) (hc0 : c 0 = 1) (hcmul : ∀ m n : ℕ, c m * c n = (m + n).choose m • c (m + n)) :
    GmSharpPDAlgebra R →ₐ[R] A :=
  DividedPowerAlgebra.lift' (f := fun nr : ℕ × R ↦ nr.2 ^ nr.1 • c nr.1) (fun _ ↦ by simp [hc0])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_pow, mul_smul])
    (fun _ _ _ ↦ by dsimp only; rw [smul_mul_smul_comm, hcmul, pow_add, smul_comm])
    fun _ u v ↦ by
      dsimp only; rw [(Commute.all u v).add_pow', Finset.sum_smul]
      refine Finset.sum_congr rfl fun ⟨_, _⟩ hab ↦ ?_
      rw [smul_mul_smul_comm, hcmul, Finset.mem_antidiagonal.mp hab, smul_comm, smul_assoc]

/-- Evaluation of `gmSharpLiftSeq` on the `n`-th divided-power generator `(u - 1)^{[n]}`. -/
@[simp] theorem gmSharpLiftSeq_apply_dp {R : Type u} {A : Type*} [CommRing R] [CommSemiring A]
    [Algebra R A] (c : ℕ → A) (hc0 : c 0 = 1)
    (hcmul : ∀ m n : ℕ, c m * c n = (m + n).choose m • c (m + n)) (n : ℕ) :
    gmSharpLiftSeq c hc0 hcmul (gmSharpDP R n) = c n := by simp [gmSharpLiftSeq, gmSharpDP]

end GmSharpLift

section GmSharpBasis

/-- The `n`-th divided-power coordinate functional `GmSharpPDAlgebra R →ₗ[R] R`. -/
def gmSharpCoeff (R : Type u) [CommRing R] (n : ℕ) : GmSharpPDAlgebra R →ₗ[R] R :=
  (PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R n R)).comp
    ((DividedPowerAlgebra.toTensorPower n).comp (DividedPowerAlgebra.homogeneousProj R R n))

/-- Evaluation of the coordinate functional `gmSharpCoeff R n` on `(u - 1)^{[m]}`. -/
@[simp] theorem gmSharpCoeff_dp (R : Type u) [CommRing R] (n m : ℕ) :
    gmSharpCoeff R n (gmSharpDP R m) = if m = n then 1 else 0 := by
  simp only [gmSharpCoeff, gmSharpDP, LinearMap.comp_apply,
    DividedPowerAlgebra.homogeneousProj_apply, DividedPowerAlgebra.decompose_dp]
  by_cases h : m = n
  · subst h; simp [DividedPowerAlgebra.toTensorPower_dp]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero, map_zero,
      ite_eq_right_iff.mpr fun hm ↦ absurd hm h]

private theorem gmSharp_mem_span_dp {R : Type u} [CommRing R] (z : GmSharpPDAlgebra R) :
    z ∈ Submodule.span R (Set.range (gmSharpDP R)) := by
  induction z using DividedPowerAlgebra.induction_on with
  | C r => rw [Algebra.algebraMap_eq_smul_one, ← gmSharpDP_zero R]
           exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | dp _ n r hx => induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨k, rfl⟩ := hy; rw [gmSharpDP_eq_dp_one, mul_smul_comm, gmSharpDP_mul, smul_comm]
      exact nsmul_mem (Submodule.smul_mem (Submodule.span R (Set.range (gmSharpDP R))) (r ^ n)
        (Submodule.subset_span ⟨k + n, rfl⟩)) _
    | zero => simp | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- The canonical `ℕ`-indexed `R`-basis `{gmSharpDP R n}` of `GmSharpPDAlgebra R`. -/
def gmSharpBasis (R : Type u) [CommRing R] : Module.Basis ℕ R (GmSharpPDAlgebra R) :=
  Module.Basis.mk (v := gmSharpDP R)
    (by rw [linearIndependent_iff']; intro s g hg i hi
        have h0 : gmSharpCoeff R i (∑ j ∈ s, g j • gmSharpDP R j) = 0 := by rw [hg, map_zero]
        simp only [map_sum, map_smul, gmSharpCoeff_dp, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq'] at h0; simpa [hi] using h0)
    fun z _ ↦ gmSharp_mem_span_dp z

/-- The `n`-th basis element of `gmSharpBasis R` is `gmSharpDP R n`. -/
@[simp] theorem gmSharpBasis_apply (R : Type u) [CommRing R] (n : ℕ) :
    gmSharpBasis R n = gmSharpDP R n := by simp [gmSharpBasis]

/-- The `n`-th coordinate of `z` in `gmSharpBasis R` is `gmSharpCoeff R n z`. -/
@[simp] theorem gmSharpBasis_repr_apply (R : Type u) [CommRing R] (z : GmSharpPDAlgebra R)
    (n : ℕ) : (gmSharpBasis R).repr z n = gmSharpCoeff R n z :=
  LinearMap.congr_fun ((gmSharpBasis R).ext (f₁ := Finsupp.lapply n ∘ₗ
    (gmSharpBasis R).repr.toLinearMap) (f₂ := gmSharpCoeff R n) fun m ↦ by
      dsimp; rw [Module.Basis.repr_self, Finsupp.single_apply, gmSharpBasis_apply,
        gmSharpCoeff_dp, eq_comm]) z

/-- Every element of `GmSharpPDAlgebra R` is a finite `R`-linear combination of `gmSharpDP R n`. -/
theorem gmSharp_eq_sum_range_dp {R : Type u} [CommRing R] (z : GmSharpPDAlgebra R) :
    ∃ N : ℕ, z = ∑ n ∈ Finset.range N, gmSharpCoeff R n z • gmSharpDP R n := by
  obtain ⟨N, hN⟩ := ((gmSharpBasis R).repr z).support.bddAbove; refine ⟨N + 1, ?_⟩
  simp_rw [← gmSharpBasis_repr_apply, ← gmSharpBasis_apply]
  have h1 := ((gmSharpBasis R).linearCombination_repr z).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1; conv_lhs => rw [h1]
  exact Finset.sum_subset (fun _ hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hN hn)))
    fun _ _ hn ↦ by rw [Finsupp.notMem_support_iff.mp hn, zero_smul]

end GmSharpBasis

section GmSharpBialgebraHelpers

open PowerSeries

variable {R : Type u} [CommRing R]

private theorem gmSharpComulSeq_mul_gen {B : Type*} [CommRing B] [Algebra R B] (d : ℕ → B) (u : B)
    (hdp : ∀ m n : ℕ, d m * d n = (m + n).choose m • d (m + n)) (m n : ℕ) :
    (∑ p ∈ Finset.antidiagonal m, d p.1 ⊗ₜ[R] (u ^ p.1 * d p.2)) *
      (∑ q ∈ Finset.antidiagonal n, d q.1 ⊗ₜ[R] (u ^ q.1 * d q.2)) =
      (m + n).choose m • ∑ r ∈ Finset.antidiagonal (m + n), d r.1 ⊗ₜ[R] (u ^ r.1 * d r.2) := by
  let F₁ : (B ⊗[R] B)⟦X⟧ := PowerSeries.mk fun k ↦ d k ⊗ₜ[R] 1
  let F₂ : (B ⊗[R] B)⟦X⟧ := PowerSeries.mk fun k ↦ 1 ⊗ₜ[R] d k
  have hF₁ : ∀ a b, coeff a (rescale (1 ⊗ₜ[R] u) F₁) * coeff b (rescale (1 ⊗ₜ[R] u) F₁) =
      (a + b).choose a • coeff (a + b) (rescale (1 ⊗ₜ[R] u) F₁) := fun a b ↦ by
    simp only [F₁, coeff_rescale, coeff_mk, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hdp, smul_tmul', ← pow_add]
  have hF₂ : ∀ a b, coeff a F₂ * coeff b F₂ = (a + b).choose a • coeff (a + b) F₂ := fun a b ↦ by
    simp only [F₂, coeff_mk, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hdp, tmul_smul]
  have hcoeff : ∀ k, coeff k (rescale (1 ⊗ₜ[R] u) F₁ * F₂) =
      ∑ p ∈ Finset.antidiagonal k, d p.1 ⊗ₜ[R] (u ^ p.1 * d p.2) := fun k ↦ by
    rw [coeff_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [F₁, F₂, coeff_rescale, coeff_mk, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  simpa only [hcoeff] using coeff_mul_coeff_mul_eq_choose_nsmul hF₁ hF₂ m n

private theorem gmSharpComul_coassoc_gen {B : Type*} [CommRing B] [Algebra R B]
    (Δ : B →ₐ[R] B ⊗[R] B) (d : ℕ → B) (u : B)
    (hΔd : ∀ n, Δ (d n) = ∑ p ∈ Finset.antidiagonal n, d p.1 ⊗ₜ[R] (u ^ p.1 * d p.2))
    (hΔu : Δ u = u ⊗ₜ[R] u) (n : ℕ) :
    (Algebra.TensorProduct.assoc R R R B B B) ((Algebra.TensorProduct.map Δ (.id R B)) (Δ (d n))) =
      (Algebra.TensorProduct.map (.id R B) Δ) (Δ (d n)) := by
  let E₁ : (B ⊗[R] (B ⊗[R] B))⟦X⟧ := PowerSeries.mk fun k ↦ d k ⊗ₜ[R] (1 ⊗ₜ[R] 1)
  let E₂ : (B ⊗[R] (B ⊗[R] B))⟦X⟧ := PowerSeries.mk fun k ↦ 1 ⊗ₜ[R] (d k ⊗ₜ[R] 1)
  let E₃ : (B ⊗[R] (B ⊗[R] B))⟦X⟧ := PowerSeries.mk fun k ↦ 1 ⊗ₜ[R] (1 ⊗ₜ[R] d k)
  let u₂₃ : B ⊗[R] (B ⊗[R] B) := 1 ⊗ₜ[R] (u ⊗ₜ[R] u)
  let u₃ : B ⊗[R] (B ⊗[R] B) := 1 ⊗ₜ[R] (1 ⊗ₜ[R] u)
  have hL : (Algebra.TensorProduct.assoc R R R B B B)
      ((Algebra.TensorProduct.map Δ (.id R B)) (Δ (d n))) =
      coeff n (rescale u₂₃ E₁ * rescale u₃ E₂ * E₃) := by
    rw [hΔd, map_sum, map_sum, coeff_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hΔd, TensorProduct.sum_tmul, map_sum,
      coeff_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    simp only [E₁, E₂, E₃, coeff_rescale, coeff_mk, u₂₃, u₃, Algebra.TensorProduct.tmul_pow,
      one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Algebra.TensorProduct.assoc_tmul]
    rw [← Finset.mem_antidiagonal.mp hab, pow_add, mul_assoc (u ^ a) (u ^ b) (d p.2)]
  have hR : (Algebra.TensorProduct.map (.id R B) Δ) (Δ (d n)) =
      coeff n (rescale u₂₃ E₁ * (rescale u₃ E₂ * E₃)) := by
    rw [hΔd, map_sum, coeff_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_pow, hΔu, hΔd,
      Algebra.TensorProduct.tmul_pow, Finset.mul_sum, TensorProduct.tmul_sum, coeff_mul,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [E₁, E₂, E₃, coeff_rescale, coeff_mk, u₂₃, u₃, Algebra.TensorProduct.tmul_pow,
      one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [hL, hR, mul_assoc]

private theorem gmSharpCounit_tensor_gen {B : Type*} [CommRing B] [Algebra R B]
    (Δ : B →ₐ[R] B ⊗[R] B) (ε : B →ₐ[R] R) (d : ℕ → B) (u : B) (hd0 : d 0 = 1)
    (hΔd : ∀ n, Δ (d n) = ∑ p ∈ Finset.antidiagonal n, d p.1 ⊗ₜ[R] (u ^ p.1 * d p.2))
    (hεd : ∀ n, ε (d n) = if n = 0 then 1 else 0) (hεu : ε u = 1) (n : ℕ) :
    (Algebra.TensorProduct.map ε (.id R B)) (Δ (d n)) = 1 ⊗ₜ[R] d n ∧
    (Algebra.TensorProduct.map (.id R B) ε) (Δ (d n)) = d n ⊗ₜ[R] 1 := by
  refine ⟨?_, ?_⟩ <;> rw [hΔd, map_sum]
  · rw [Finset.sum_eq_single (0, n)]
    · simp [hd0]
    · intro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
      simp [hεd, show a ≠ 0 from fun h ↦ hne (Prod.ext h (by omega))]
    · exact fun h ↦ absurd (by simp [Finset.mem_antidiagonal]) h
  · rw [Finset.sum_eq_single (n, 0)]
    · simp [hεu, hd0]
    · intro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
      simp [hεd, show b ≠ 0 from fun h ↦ hne (Prod.ext (by omega) h)]
    · exact fun h ↦ absurd (by simp [Finset.mem_antidiagonal]) h

end GmSharpBialgebraHelpers

section GmSharpBialgebra

variable (R : Type u) [CommRing R]

/-- The comultiplication `Δ` on `GmSharpPDAlgebra R`. -/
def gmSharpComulAlgHom : GmSharpPDAlgebra R →ₐ[R] GmSharpPDAlgebra R ⊗[R] GmSharpPDAlgebra R :=
  gmSharpLiftSeq (fun n ↦ ∑ p ∈ Finset.antidiagonal n,
      gmSharpDP R p.1 ⊗ₜ[R] (gmSharpCoordU R ^ p.1 * gmSharpDP R p.2))
    (by simp [gmSharpDP_zero, Algebra.TensorProduct.one_def])
    (gmSharpComulSeq_mul_gen (gmSharpDP R) (gmSharpCoordU R) (gmSharpDP_mul R))

/-- Comultiplication formula `Δ((u - 1)^{[n]}) = ∑_{a+b=n} (u - 1)^{[a]} ⊗ u^a (u - 1)^{[b]}`. -/
@[simp] theorem gmSharpComulAlgHom_dp (n : ℕ) :
    gmSharpComulAlgHom R (gmSharpDP R n) = ∑ p ∈ Finset.antidiagonal n,
      gmSharpDP R p.1 ⊗ₜ[R] (gmSharpCoordU R ^ p.1 * gmSharpDP R p.2) := gmSharpLiftSeq_apply_dp ..

/-- Comultiplication on `x = u - 1`: `Δ(x) = 1 ⊗ x + x ⊗ u`. -/
@[simp] theorem gmSharpComulAlgHom_x :
    gmSharpComulAlgHom R (gmSharpX R) = 1 ⊗ₜ[R] gmSharpX R + gmSharpX R ⊗ₜ[R] gmSharpCoordU R := by
  rw [gmSharpX_eq_gmSharpDP_one, gmSharpComulAlgHom_dp,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  simp [gmSharpDP_zero]

/-- Group-like comultiplication on `u`: `Δ(u) = u ⊗ u`. -/
@[simp] theorem gmSharpComulAlgHom_coordU :
    gmSharpComulAlgHom R (gmSharpCoordU R) = gmSharpCoordU R ⊗ₜ[R] gmSharpCoordU R := by
  rw [gmSharpCoordU_def, map_add, map_one, gmSharpComulAlgHom_x, Algebra.TensorProduct.one_def,
    ← add_assoc, ← tmul_add, ← gmSharpCoordU_def, ← add_tmul, ← gmSharpCoordU_def]

/-- The counit `ε : GmSharpPDAlgebra R →ₐ[R] R`. -/
def gmSharpCounitAlgHom : GmSharpPDAlgebra R →ₐ[R] R := DividedPowerAlgebra.augmentation R R

/-- Counit evaluation on divided-power generators: `ε((u - 1)^{[n]}) = δ_{n, 0}`. -/
@[simp] theorem gmSharpCounitAlgHom_dp (n : ℕ) :
    gmSharpCounitAlgHom R (gmSharpDP R n) = if n = 0 then 1 else 0 :=
  DividedPowerAlgebra.augmentation_dp n 1

/-- Counit vanishes on `x = u - 1`. -/
@[simp] theorem gmSharpCounitAlgHom_x : gmSharpCounitAlgHom R (gmSharpX R) = 0 := by
  simp [gmSharpX_eq_gmSharpDP_one]

/-- Counit evaluates to `1` on the multiplicative coordinate `u`. -/
@[simp] theorem gmSharpCounitAlgHom_coordU : gmSharpCounitAlgHom R (gmSharpCoordU R) = 1 := by
  simp [gmSharpCoordU_def]

/-- Coassociativity of `gmSharpComulAlgHom R`. -/
theorem gmSharpComul_coassoc :
    (Algebra.TensorProduct.assoc R R R (GmSharpPDAlgebra R) (GmSharpPDAlgebra R)
        (GmSharpPDAlgebra R)).toAlgHom.comp ((Algebra.TensorProduct.map (gmSharpComulAlgHom R)
          (.id R _)).comp (gmSharpComulAlgHom R)) =
      (Algebra.TensorProduct.map (.id R _) (gmSharpComulAlgHom R)).comp (gmSharpComulAlgHom R) :=
  gmSharpPDAlgebra_algHom_ext fun n ↦ gmSharpComul_coassoc_gen (gmSharpComulAlgHom R)
    (gmSharpDP R) (gmSharpCoordU R) (gmSharpComulAlgHom_dp R) (gmSharpComulAlgHom_coordU R) n

/-- Left counit axiom for `gmSharpComulAlgHom R` and `gmSharpCounitAlgHom R`. -/
theorem gmSharpCounit_rTensor :
    (Algebra.TensorProduct.map (gmSharpCounitAlgHom R) (.id R (GmSharpPDAlgebra R))).comp
        (gmSharpComulAlgHom R) = (Algebra.TensorProduct.lid R (GmSharpPDAlgebra R)).symm.toAlgHom :=
  gmSharpPDAlgebra_algHom_ext fun n ↦ (gmSharpCounit_tensor_gen (gmSharpComulAlgHom R)
    (gmSharpCounitAlgHom R) (gmSharpDP R) (gmSharpCoordU R) (gmSharpDP_zero R)
    (gmSharpComulAlgHom_dp R) (gmSharpCounitAlgHom_dp R) (gmSharpCounitAlgHom_coordU R) n).1

/-- Right counit axiom for `gmSharpComulAlgHom R` and `gmSharpCounitAlgHom R`. -/
theorem gmSharpCounit_lTensor :
    (Algebra.TensorProduct.map (.id R (GmSharpPDAlgebra R)) (gmSharpCounitAlgHom R)).comp
        (gmSharpComulAlgHom R) =
      (Algebra.TensorProduct.rid R R (GmSharpPDAlgebra R)).symm.toAlgHom :=
  gmSharpPDAlgebra_algHom_ext fun n ↦ (gmSharpCounit_tensor_gen (gmSharpComulAlgHom R)
    (gmSharpCounitAlgHom R) (gmSharpDP R) (gmSharpCoordU R) (gmSharpDP_zero R)
    (gmSharpComulAlgHom_dp R) (gmSharpCounitAlgHom_dp R) (gmSharpCounitAlgHom_coordU R) n).2

/-- Scoped `Bialgebra R (GmSharpPDAlgebra R)` instance. -/
scoped instance instBialgebraGmSharpPDAlgebra : Bialgebra R (GmSharpPDAlgebra R) :=
  Bialgebra.ofAlgHom (gmSharpComulAlgHom R) (gmSharpCounitAlgHom R)
    (gmSharpComul_coassoc R) (gmSharpCounit_rTensor R) (gmSharpCounit_lTensor R)

/-- Coalgebra comultiplication formula on `(u - 1)^{[n]}` in `GmSharpPDAlgebra R`. -/
@[simp] theorem gmSharp_comul_dp (n : ℕ) :
    Coalgebra.comul (R := R) (gmSharpDP R n) = ∑ p ∈ Finset.antidiagonal n,
      gmSharpDP R p.1 ⊗ₜ[R] (gmSharpCoordU R ^ p.1 * gmSharpDP R p.2) := gmSharpComulAlgHom_dp R n

/-- Coalgebra comultiplication on `u` in `GmSharpPDAlgebra R`. -/
@[simp] theorem gmSharp_comul_coordU :
    Coalgebra.comul (R := R) (gmSharpCoordU R) = gmSharpCoordU R ⊗ₜ[R] gmSharpCoordU R :=
  gmSharpComulAlgHom_coordU R

/-- Coalgebra counit on `(u - 1)^{[n]}` in `GmSharpPDAlgebra R`. -/
@[simp] theorem gmSharp_counit_dp (n : ℕ) :
    Coalgebra.counit (R := R) (gmSharpDP R n) = if n = 0 then 1 else 0 := gmSharpCounitAlgHom_dp R n

/-- Coalgebra counit on `u` in `GmSharpPDAlgebra R`. -/
@[simp] theorem gmSharp_counit_coordU :
    Coalgebra.counit (R := R) (gmSharpCoordU R) = 1 := gmSharpCounitAlgHom_coordU R

end GmSharpBialgebra

section GmSharpHopfBase

variable (R : Type u) [CommRing R]

/-- The Hopf algebra `GmSharpHopf R := Localization.Away (gmSharpCoordU R)`. -/
@[expose] def GmSharpHopf : Type u := Localization.Away (gmSharpCoordU R)

/-- Scoped `CommRing` instance on `GmSharpHopf R`. -/
scoped instance instCommRingGmSharpHopf : CommRing (GmSharpHopf R) :=
  inferInstanceAs (CommRing (Localization.Away (gmSharpCoordU R)))

/-- Scoped `GmSharpPDAlgebra R`-algebra instance on `GmSharpHopf R`. -/
scoped instance instAlgebraGmSharpPDAlgebraGmSharpHopf :
    Algebra (GmSharpPDAlgebra R) (GmSharpHopf R) :=
  inferInstanceAs (Algebra (GmSharpPDAlgebra R) (Localization.Away (gmSharpCoordU R)))

/-- Scoped `R`-algebra instance on `GmSharpHopf R`. -/
scoped instance instAlgebraRGmSharpHopf : Algebra R (GmSharpHopf R) :=
  inferInstanceAs (Algebra R (Localization.Away (gmSharpCoordU R)))

/-- Scoped scalar-tower instance `IsScalarTower R (GmSharpPDAlgebra R) (GmSharpHopf R)`. -/
scoped instance instIsScalarTowerGmSharpHopf :
    IsScalarTower R (GmSharpPDAlgebra R) (GmSharpHopf R) :=
  inferInstanceAs (IsScalarTower R (GmSharpPDAlgebra R) (Localization.Away (gmSharpCoordU R)))

/-- Scoped `IsLocalization.Away` instance presenting `GmSharpHopf R` as the localization away
from `gmSharpCoordU R`. -/
scoped instance instIsLocalizationGmSharpHopf :
    IsLocalization.Away (gmSharpCoordU R) (GmSharpHopf R) :=
  inferInstanceAs (IsLocalization.Away (gmSharpCoordU R) (Localization.Away (gmSharpCoordU R)))

/-- Canonical localization algebra homomorphism `GmSharpPDAlgebra R →ₐ[R] GmSharpHopf R`. -/
@[expose] def gmSharpToHopf : GmSharpPDAlgebra R →ₐ[R] GmSharpHopf R :=
  IsScalarTower.toAlgHom R (GmSharpPDAlgebra R) (GmSharpHopf R)

/-- The localized multiplicative coordinate `u` in `GmSharpHopf R`. -/
@[expose] def gmSharpHopfU : GmSharpHopf R := gmSharpToHopf R (gmSharpCoordU R)

/-- The inverse coordinate `u⁻¹` in `GmSharpHopf R`. -/
@[expose] def gmSharpHopfUInv : GmSharpHopf R := IsLocalization.Away.invSelf (gmSharpCoordU R)

/-- The image of the `n`-th divided-power generator `(u - 1)^{[n]}` in `GmSharpHopf R`. -/
@[expose] def gmSharpHopfDP (n : ℕ) : GmSharpHopf R := gmSharpToHopf R (gmSharpDP R n)

/-- Right-inverse identity `u * u⁻¹ = 1` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopfU_mul_inv : gmSharpHopfU R * gmSharpHopfUInv R = 1 :=
  IsLocalization.Away.mul_invSelf (gmSharpCoordU R)

/-- Left-inverse identity `u⁻¹ * u = 1` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopfUInv_mul_u : gmSharpHopfUInv R * gmSharpHopfU R = 1 := by
  rw [mul_comm, gmSharpHopfU_mul_inv]

end GmSharpHopfBase

section GmSharpHopfLift

/-- Algebra-homomorphism extensionality on `GmSharpHopf R` along `gmSharpToHopf R`. -/
theorem gmSharpHopf_algHom_ext {R : Type u} {A : Type*} [CommRing R] [CommSemiring A]
    [Algebra R A] {f g : GmSharpHopf R →ₐ[R] A}
    (h : f.comp (gmSharpToHopf R) = g.comp (gmSharpToHopf R)) : f = g := by
  ext z; obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (gmSharpCoordU R) z
  change z * gmSharpHopfU R ^ k = gmSharpToHopf R a at ha
  have hu : IsUnit (f (gmSharpHopfU R)) :=
    IsUnit.of_mul_eq_one (f (gmSharpHopfUInv R)) (by rw [← map_mul, gmSharpHopfU_mul_inv, map_one])
  refine (hu.pow k).mul_right_cancel ?_
  calc f z * f (gmSharpHopfU R) ^ k = f (gmSharpToHopf R a) := by rw [← map_pow, ← map_mul, ha]
    _ = g (gmSharpToHopf R a) := AlgHom.congr_fun h a
    _ = g z * (g.comp (gmSharpToHopf R)) (gmSharpCoordU R) ^ k := by
      rw [← ha, map_mul, map_pow]; rfl
    _ = g z * f (gmSharpHopfU R) ^ k := by rw [← h]; rfl

private def gmSharpHopfLift {R : Type u} {A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : GmSharpPDAlgebra R →ₐ[R] A) (hu : IsUnit (f (gmSharpCoordU R))) :
    GmSharpHopf R →ₐ[R] A := IsLocalization.Away.liftAlgHom (gmSharpCoordU R) hu

private theorem gmSharpHopfLift_comp {R : Type u} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (f : GmSharpPDAlgebra R →ₐ[R] A) (hu : IsUnit (f (gmSharpCoordU R))) :
    (gmSharpHopfLift f hu).comp (gmSharpToHopf R) = f :=
  AlgHom.ext fun z ↦ IsLocalization.Away.lift_eq (gmSharpCoordU R) hu z

end GmSharpHopfLift

section GmSharpHopf

variable (R : Type u) [CommRing R]

/-- The comultiplication `GmSharpHopf R →ₐ[R] GmSharpHopf R ⊗[R] GmSharpHopf R`. -/
def gmSharpHopfComulAlgHom : GmSharpHopf R →ₐ[R] GmSharpHopf R ⊗[R] GmSharpHopf R :=
  gmSharpHopfLift
    ((Algebra.TensorProduct.map (gmSharpToHopf R) (gmSharpToHopf R)).comp (gmSharpComulAlgHom R))
    (by rw [AlgHom.comp_apply, gmSharpComulAlgHom_coordU, Algebra.TensorProduct.map_tmul]
        refine IsUnit.of_mul_eq_one (gmSharpHopfUInv R ⊗ₜ[R] gmSharpHopfUInv R) ?_
        change (gmSharpHopfU R ⊗ₜ[R] gmSharpHopfU R) * _ = 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, gmSharpHopfU_mul_inv,
          Algebra.TensorProduct.one_def])

/-- The counit `GmSharpHopf R →ₐ[R] R`. -/
def gmSharpHopfCounitAlgHom : GmSharpHopf R →ₐ[R] R :=
  gmSharpHopfLift (gmSharpCounitAlgHom R) (by simp)

private theorem gmSharpHopfAntipodeSeq_mul (m n : ℕ) :
    ((-gmSharpHopfUInv R) ^ m * gmSharpHopfDP R m) *
        ((-gmSharpHopfUInv R) ^ n * gmSharpHopfDP R n) =
      (m + n).choose m • ((-gmSharpHopfUInv R) ^ (m + n) * gmSharpHopfDP R (m + n)) := by
  rw [mul_mul_mul_comm, ← pow_add]
  simp only [gmSharpHopfDP, ← map_mul, gmSharpDP_mul, map_nsmul, mul_smul_comm]

private theorem gmSharpHopfDP_one_eq_u_sub : gmSharpHopfDP R 1 = gmSharpHopfU R - 1 := by
  rw [gmSharpHopfDP,
    show gmSharpDP R 1 = gmSharpCoordU R - 1 by simp [gmSharpCoordU_def, gmSharpX_eq_gmSharpDP_one],
    map_sub, map_one]; rfl

/-- The antipode `GmSharpHopf R →ₐ[R] GmSharpHopf R`. -/
def gmSharpHopfAntipodeAlgHom : GmSharpHopf R →ₐ[R] GmSharpHopf R :=
  gmSharpHopfLift (gmSharpLiftSeq (fun n ↦ (-gmSharpHopfUInv R) ^ n * gmSharpHopfDP R n)
      (by simp [gmSharpHopfDP]) (gmSharpHopfAntipodeSeq_mul R))
    (IsUnit.of_mul_eq_one (gmSharpHopfU R) (by
      rw [gmSharpCoordU_def, map_add, map_one, gmSharpX_eq_gmSharpDP_one,
        gmSharpLiftSeq_apply_dp, pow_one, gmSharpHopfDP_one_eq_u_sub]
      linear_combination -(gmSharpHopfU R - 1) * (gmSharpHopfUInv_mul_u R)))

/-- Compatibility of `gmSharpHopfComulAlgHom R` with the localization map `gmSharpToHopf R`. -/
theorem gmSharpHopf_comul_toHopf : (gmSharpHopfComulAlgHom R).comp (gmSharpToHopf R) =
    (Algebra.TensorProduct.map (gmSharpToHopf R) (gmSharpToHopf R)).comp (gmSharpComulAlgHom R) :=
  gmSharpHopfLift_comp ..

private theorem gmSharpHopf_counit_toHopf :
    (gmSharpHopfCounitAlgHom R).comp (gmSharpToHopf R) = gmSharpCounitAlgHom R :=
  gmSharpHopfLift_comp ..

private theorem gmSharpHopf_antipode_toHopf : (gmSharpHopfAntipodeAlgHom R).comp (gmSharpToHopf R) =
    gmSharpLiftSeq (fun n ↦ (-gmSharpHopfUInv R) ^ n * gmSharpHopfDP R n)
      (by simp [gmSharpHopfDP]) (gmSharpHopfAntipodeSeq_mul R) := gmSharpHopfLift_comp ..

/-- Comultiplication formula on `gmSharpHopfDP R n` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopf_comul_dp (n : ℕ) :
    gmSharpHopfComulAlgHom R (gmSharpHopfDP R n) = ∑ p ∈ Finset.antidiagonal n,
      gmSharpHopfDP R p.1 ⊗ₜ[R] (gmSharpHopfU R ^ p.1 * gmSharpHopfDP R p.2) := by
  simpa only [AlgHom.comp_apply, gmSharpHopfDP, gmSharpComulAlgHom_dp, map_sum,
    Algebra.TensorProduct.map_tmul, map_mul, map_pow, gmSharpHopfU] using
    AlgHom.congr_fun (gmSharpHopf_comul_toHopf R) (gmSharpDP R n)

/-- Group-like comultiplication on `u` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopf_comul_u :
    gmSharpHopfComulAlgHom R (gmSharpHopfU R) = gmSharpHopfU R ⊗ₜ[R] gmSharpHopfU R := by
  simpa only [AlgHom.comp_apply, gmSharpComulAlgHom_coordU, Algebra.TensorProduct.map_tmul,
    gmSharpHopfU] using AlgHom.congr_fun (gmSharpHopf_comul_toHopf R) (gmSharpCoordU R)

/-- Counit formula on `gmSharpHopfDP R n` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopf_counit_dp (n : ℕ) :
    gmSharpHopfCounitAlgHom R (gmSharpHopfDP R n) = if n = 0 then 1 else 0 := by
  simpa [gmSharpHopfDP] using AlgHom.congr_fun (gmSharpHopf_counit_toHopf R) (gmSharpDP R n)

/-- Counit evaluates to `1` on `u` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopf_counit_u : gmSharpHopfCounitAlgHom R (gmSharpHopfU R) = 1 := by
  simpa [gmSharpHopfU] using AlgHom.congr_fun (gmSharpHopf_counit_toHopf R) (gmSharpCoordU R)

/-- Antipode formula `S((u - 1)^{[n]}) = (-u⁻¹)^n (u - 1)^{[n]}` for `gmSharpHopfAntipodeAlgHom`. -/
@[simp] theorem gmSharpHopf_antipode_dp (n : ℕ) :
    gmSharpHopfAntipodeAlgHom R (gmSharpHopfDP R n) =
      (-gmSharpHopfUInv R) ^ n * gmSharpHopfDP R n := by
  simpa [gmSharpHopfDP] using AlgHom.congr_fun (gmSharpHopf_antipode_toHopf R) (gmSharpDP R n)

/-- Antipode of `u` is `u⁻¹` for `gmSharpHopfAntipodeAlgHom`. -/
@[simp] theorem gmSharpHopf_antipode_u :
    gmSharpHopfAntipodeAlgHom R (gmSharpHopfU R) = gmSharpHopfUInv R := by
  rw [show gmSharpHopfU R = 1 + gmSharpHopfDP R 1 by rw [gmSharpHopfDP_one_eq_u_sub]; ring,
    map_add, map_one, gmSharpHopf_antipode_dp, pow_one, gmSharpHopfDP_one_eq_u_sub]
  linear_combination -(gmSharpHopfUInv_mul_u R)

/-- Antipode of `u⁻¹` is `u` for `gmSharpHopfAntipodeAlgHom`. -/
@[simp] theorem gmSharpHopf_antipode_uInv :
    gmSharpHopfAntipodeAlgHom R (gmSharpHopfUInv R) = gmSharpHopfU R := by
  have h := congrArg (gmSharpHopfAntipodeAlgHom R) (gmSharpHopfU_mul_inv R)
  rw [map_mul, gmSharpHopf_antipode_u, map_one] at h
  rw [← one_mul (gmSharpHopfAntipodeAlgHom R _), ← gmSharpHopfU_mul_inv R, mul_assoc, h, mul_one]

/-- Coassociativity of `gmSharpHopfComulAlgHom R`. -/
theorem gmSharpHopf_comul_coassoc :
    (Algebra.TensorProduct.assoc R R R (GmSharpHopf R) (GmSharpHopf R)
        (GmSharpHopf R)).toAlgHom.comp ((Algebra.TensorProduct.map (gmSharpHopfComulAlgHom R)
          (.id R _)).comp (gmSharpHopfComulAlgHom R)) =
      (Algebra.TensorProduct.map (.id R _) (gmSharpHopfComulAlgHom R)).comp
        (gmSharpHopfComulAlgHom R) :=
  gmSharpHopf_algHom_ext (gmSharpPDAlgebra_algHom_ext fun n ↦ gmSharpComul_coassoc_gen
    (gmSharpHopfComulAlgHom R) (gmSharpHopfDP R) (gmSharpHopfU R)
    (gmSharpHopf_comul_dp R) (gmSharpHopf_comul_u R) n)

/-- Left counit axiom for `gmSharpHopfComulAlgHom R` and `gmSharpHopfCounitAlgHom R`. -/
theorem gmSharpHopf_counit_rTensor :
    (Algebra.TensorProduct.map (gmSharpHopfCounitAlgHom R) (.id R _)).comp
        (gmSharpHopfComulAlgHom R) = (Algebra.TensorProduct.lid R (GmSharpHopf R)).symm.toAlgHom :=
  gmSharpHopf_algHom_ext (gmSharpPDAlgebra_algHom_ext fun n ↦ (gmSharpCounit_tensor_gen
    (gmSharpHopfComulAlgHom R) (gmSharpHopfCounitAlgHom R) (gmSharpHopfDP R) (gmSharpHopfU R)
    (by simp [gmSharpHopfDP]) (gmSharpHopf_comul_dp R) (gmSharpHopf_counit_dp R)
    (gmSharpHopf_counit_u R) n).1)

/-- Right counit axiom for `gmSharpHopfComulAlgHom R` and `gmSharpHopfCounitAlgHom R`. -/
theorem gmSharpHopf_counit_lTensor :
    (Algebra.TensorProduct.map (.id R _) (gmSharpHopfCounitAlgHom R)).comp
        (gmSharpHopfComulAlgHom R) =
      (Algebra.TensorProduct.rid R R (GmSharpHopf R)).symm.toAlgHom :=
  gmSharpHopf_algHom_ext (gmSharpPDAlgebra_algHom_ext fun n ↦ (gmSharpCounit_tensor_gen
    (gmSharpHopfComulAlgHom R) (gmSharpHopfCounitAlgHom R) (gmSharpHopfDP R) (gmSharpHopfU R)
    (by simp [gmSharpHopfDP]) (gmSharpHopf_comul_dp R) (gmSharpHopf_counit_dp R)
    (gmSharpHopf_counit_u R) n).2)

/-- Scoped `Bialgebra R (GmSharpHopf R)` instance on `𝔾_m^♯`. -/
scoped instance instBialgebraGmSharpHopf : Bialgebra R (GmSharpHopf R) :=
  Bialgebra.ofAlgHom (gmSharpHopfComulAlgHom R) (gmSharpHopfCounitAlgHom R)
    (gmSharpHopf_comul_coassoc R) (gmSharpHopf_counit_rTensor R) (gmSharpHopf_counit_lTensor R)

private theorem gmSharpHopfDP_mul_eq {a b m : ℕ} (hab : a + b = m + 1) :
    gmSharpHopfDP R a * gmSharpHopfDP R b =
      ((m + 1).choose a : GmSharpHopf R) * gmSharpHopfDP R (m + 1) := by
  rw [gmSharpHopfDP, gmSharpHopfDP, ← map_mul, gmSharpDP_mul, map_nsmul, nsmul_eq_mul, hab]; rfl

private theorem gmSharpHopf_antipode_aux
    (f : GmSharpHopf R ⊗[R] GmSharpHopf R →ₐ[R] GmSharpHopf R)
    (h0 : f (1 ⊗ₜ[R] 1) = 1)
    (hsucc : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal (m + 1),
      f (gmSharpHopfDP R p.1 ⊗ₜ[R] (gmSharpHopfU R ^ p.1 * gmSharpHopfDP R p.2)) = 0) :
    f.comp (gmSharpHopfComulAlgHom R) =
      (Algebra.ofId R (GmSharpHopf R)).comp (gmSharpHopfCounitAlgHom R) :=
  gmSharpHopf_algHom_ext (gmSharpPDAlgebra_algHom_ext fun n ↦ by
    change f (gmSharpHopfComulAlgHom R (gmSharpHopfDP R n)) =
      (algebraMap R (GmSharpHopf R)) (gmSharpHopfCounitAlgHom R (gmSharpHopfDP R n))
    rw [gmSharpHopf_comul_dp, map_sum, gmSharpHopf_counit_dp]; cases n with
    | zero =>
      rw [show Finset.antidiagonal 0 = {(0, 0)} from rfl, Finset.sum_singleton]
      simpa [gmSharpHopfDP] using h0
    | succ m => simpa using hsucc m)

/-- Left antipode axiom `m ∘ (S ⊗ id) ∘ Δ = η ∘ ε` for `GmSharpHopf R`. -/
theorem gmSharpHopf_antipode_left :
    (Algebra.TensorProduct.lift (gmSharpHopfAntipodeAlgHom R) (.id R _)
        (fun _ _ ↦ Commute.all _ _)).comp (gmSharpHopfComulAlgHom R) =
      (Algebra.ofId R (GmSharpHopf R)).comp (gmSharpHopfCounitAlgHom R) :=
  gmSharpHopf_antipode_aux R _ (by simp [Algebra.TensorProduct.lift_tmul]) fun m ↦ by
    have hterm : ∀ p ∈ Finset.antidiagonal (m + 1), (Algebra.TensorProduct.lift
        (gmSharpHopfAntipodeAlgHom R) (.id R _) (fun _ _ ↦ Commute.all _ _))
          (gmSharpHopfDP R p.1 ⊗ₜ[R] (gmSharpHopfU R ^ p.1 * gmSharpHopfDP R p.2)) =
        ((-1 : GmSharpHopf R) ^ p.1 * ((m + 1).choose p.1 : GmSharpHopf R)) *
          gmSharpHopfDP R (m + 1) := fun ⟨a, b⟩ hab ↦ by
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, gmSharpHopf_antipode_dp,
        neg_eq_neg_one_mul, mul_pow, show ((-1 : GmSharpHopf R) ^ a * gmSharpHopfUInv R ^ a *
          gmSharpHopfDP R a) * (gmSharpHopfU R ^ a * gmSharpHopfDP R b) = (-1 : GmSharpHopf R) ^ a
          * (gmSharpHopfUInv R * gmSharpHopfU R) ^ a * (gmSharpHopfDP R a * gmSharpHopfDP R b)
          by rw [mul_pow]; ring, gmSharpHopfUInv_mul_u, one_pow, mul_one,
        gmSharpHopfDP_mul_eq R (Finset.mem_antidiagonal.mp hab), mul_assoc]
    have hsum : (∑ k ∈ Finset.range (m + 2),
        (-1 : GmSharpHopf R) ^ k * ((m + 1).choose k : GmSharpHopf R)) = 0 := by
      simpa [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] using
        (add_pow (-1 : GmSharpHopf R) 1 (m + 1)).symm
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a _ ↦ (-1 : GmSharpHopf R) ^ a * ((m + 1).choose a : GmSharpHopf R)), hsum, zero_mul]

/-- Right antipode axiom `m ∘ (id ⊗ S) ∘ Δ = η ∘ ε` for `GmSharpHopf R`. -/
theorem gmSharpHopf_antipode_right :
    (Algebra.TensorProduct.lift (.id R _) (gmSharpHopfAntipodeAlgHom R)
        (fun _ _ ↦ Commute.all _ _)).comp (gmSharpHopfComulAlgHom R) =
      (Algebra.ofId R (GmSharpHopf R)).comp (gmSharpHopfCounitAlgHom R) :=
  gmSharpHopf_antipode_aux R _ (by simp [Algebra.TensorProduct.lift_tmul]) fun m ↦ by
    have hterm : ∀ p ∈ Finset.antidiagonal (m + 1), (Algebra.TensorProduct.lift (.id R _)
        (gmSharpHopfAntipodeAlgHom R) (fun _ _ ↦ Commute.all _ _))
          (gmSharpHopfDP R p.1 ⊗ₜ[R] (gmSharpHopfU R ^ p.1 * gmSharpHopfDP R p.2)) =
        ((-1 : GmSharpHopf R) ^ p.2 * ((m + 1).choose p.1 : GmSharpHopf R)) *
          (gmSharpHopfUInv R ^ (m + 1) * gmSharpHopfDP R (m + 1)) := fun ⟨a, b⟩ hab ↦ by
      have hab' : a + b = m + 1 := Finset.mem_antidiagonal.mp hab
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_mul, map_pow,
        gmSharpHopf_antipode_u, gmSharpHopf_antipode_dp, neg_eq_neg_one_mul, mul_pow,
        show gmSharpHopfDP R a * (gmSharpHopfUInv R ^ a * ((-1) ^ b * gmSharpHopfUInv R ^ b *
          gmSharpHopfDP R b)) = (-1 : GmSharpHopf R) ^ b * gmSharpHopfUInv R ^ (a + b) *
          (gmSharpHopfDP R a * gmSharpHopfDP R b) by rw [pow_add]; ring,
        hab', gmSharpHopfDP_mul_eq R hab']; ring
    have hsum : (∑ k ∈ Finset.range (m + 2),
        (-1 : GmSharpHopf R) ^ (m + 1 - k) * ((m + 1).choose k : GmSharpHopf R)) = 0 := by
      simpa [add_neg_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, one_mul] using
        (add_pow (1 : GmSharpHopf R) (-1 : GmSharpHopf R) (m + 1)).symm
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (-1 : GmSharpHopf R) ^ b * ((m + 1).choose a : GmSharpHopf R)), hsum, zero_mul]

/-- Scoped `HopfAlgebra R (GmSharpHopf R)` instance on `𝔾_m^♯ = D_{𝔾_m}({1})[u⁻¹]`. -/
scoped instance instHopfAlgebraGmSharpHopf : HopfAlgebra R (GmSharpHopf R) :=
  HopfAlgebra.ofAlgHom (gmSharpHopfAntipodeAlgHom R)
    (gmSharpHopf_antipode_left R) (gmSharpHopf_antipode_right R)

/-- Hopf antipode formula `S((u - 1)^{[n]}) = (-u⁻¹)^n (u - 1)^{[n]}` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopf_antipode_apply_dp (n : ℕ) :
    HopfAlgebra.antipode R (gmSharpHopfDP R n) =
      (-gmSharpHopfUInv R) ^ n * gmSharpHopfDP R n := gmSharpHopf_antipode_dp R n

/-- Hopf antipode of `u` is `u⁻¹` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopf_antipode_apply_u :
    HopfAlgebra.antipode R (gmSharpHopfU R) = gmSharpHopfUInv R := gmSharpHopf_antipode_u R

/-- Hopf antipode of `u⁻¹` is `u` in `GmSharpHopf R`. -/
@[simp] theorem gmSharpHopf_antipode_apply_uInv :
    HopfAlgebra.antipode R (gmSharpHopfUInv R) = gmSharpHopfU R := gmSharpHopf_antipode_uInv R

end GmSharpHopf

end PaperLib.AlgebraicGeometry.FormalScheme
