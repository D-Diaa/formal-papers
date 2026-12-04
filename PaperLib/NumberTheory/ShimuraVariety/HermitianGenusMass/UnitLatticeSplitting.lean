/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertFiberCounts
public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalCongruenceCounts

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Tame
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.IntegralUnits
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import TauCeti.RingTheory.DedekindDomain.Factorization

import TauCeti.RingTheory.Norm.Quadratic

/-!
# Prime Support of Norms, Uniformizer Factorization, and Norm-One Orthogonal Splitting

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields unramified at
all dyadic primes of $F$, and let $(V, H)$ be a Hermitian space of dimension $n \ge 2$ over
$(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`). Building on `InertFiberCounts` and
`LocalCongruenceCounts`, following H. Braun (*Ann. of Math.* (2) **42** (1941), 831–868), R.
Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465), G. Shimura (*Euler Products and Eisenstein
Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst.
Hautes Études Sci.* **93** (2001), 149–196), this module proves under standard Lean axioms (`0`
megatheorems):

1. **Prime support of $t$, uniformizer factorization, and unit-norm orthogonal splitting**:
   `tPrimesFinset`, `tPrimeExp`, `extendAdicUnitary`, `adicBaseLattice_orthSplit_of_notMem`,
   and `mem_localHermitianDual_of_unramified`.
2. **Dedekind divisor-sum factorization and local polynomial identities**:
   `divisor_finsum_eq_prod_tPrimesFinset`, `localDivisorPoly_split`,
   `localDivisorPoly_inert_even`, and `localDivisorPoly_inert_odd`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts
open scoped Matrix NumberField Pointwise TensorProduct nonZeroDivisors AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
  QuasiDualGenus LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.UnitLatticeSplitting
section InertDVRFiberTotals

variable {K₀ K₁ R₀ R₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
  [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Algebra R₀ R₁] [Algebra R₀ K₁] [IsScalarTower R₀ R₁ K₁] [IsScalarTower R₀ K₀ K₁]
  {σ : K₁ ≃ₐ[K₀] K₁} {σR₁ : R₁ →+* R₁}

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
/-- Partition bijection between `inertDVRFiber` and the disjoint union of `inertStratumSet`
  strata. -/
@[expose]
def inertStratumEquiv {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0) (k : ℕ)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ k * algebraMap R₀ R₁ u_t))
    (NW : Submodule R₁ (orthComplement H₁ v₀)) :
    (Σ i : Fin (k - (k + 1) / 2 + 1),
      inertStratumSet H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) k ((k + 1) / 2 + i.1) NW) ≃
      inertDVRFiber H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) k NW := by
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  refine Equiv.ofBijective (fun ⟨_, ⟨Λ, hΛ, _⟩⟩ ↦ ⟨Λ, hΛ⟩) ⟨?_, ?_⟩
  · rintro ⟨i₁, ⟨Λ₁, hΛ₁, hJ₁⟩⟩ ⟨i₂, ⟨Λ₂, hΛ₂, hJ₂⟩⟩ h
    cases Subtype.ext_iff.mp h
    have hId : Ideal.span {π₁ ^ (k - ((k + 1) / 2 + i₁.1))} =
        Ideal.span {π₁ ^ (k - ((k + 1) / 2 + i₂.1))} :=
      SetLike.coe_injective (hJ₁.symm.trans hJ₂)
    have hpow := span_pow_eq_imp_eq hπ₁.ne_zero hπ₁.not_isUnit hId
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    rfl
  · rintro ⟨Λ, hΛ⟩
    obtain ⟨r, hr_lo, hr_hi, hJ, _⟩ :=
      inertSelfDual_vec_decomp hσ_compat hπ₁ hu_t H₁ hv₀ k hv₀_form hΛ.1 hΛ.2.1
    have hlt : r - (k + 1) / 2 < k - (k + 1) / 2 + 1 := by omega
    refine ⟨⟨⟨r - (k + 1) / 2, hlt⟩, ⟨Λ, hΛ, ?_⟩⟩, rfl⟩
    dsimp only
    rwa [show (k + 1) / 2 + (r - (k + 1) / 2) = r by omega]

/-- **Exact Inert DVR Fiber Count (Even Valuation `k = 2m`)**: over a self-dual lattice `NW` of
rank `d ≥ 1` on `orthComplement H₁ v₀`, `inertDVRFiber` is finite of cardinality
`1 + ∑_{s = 0}^{m - 1} q^{(2s + 1) d} (q^d - (-1)^d)`. -/
theorem natCard_inertDVRFiber_even {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    (hfix_K₀ : ∀ z : K₁, σ z = z → z ∈ Set.range (algebraMap K₀ K₁))
    {π₀ u_t : R₀} (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀))
    (hu_t : IsUnit u_t)
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁)
    [Finite (IsLocalRing.ResidueField R₁)]
    (hσ_res : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm))
    (h2 : IsUnit (2 : R₀))
    (hnorm_surj : ∀ u₀ : R₀, IsUnit u₀ → ∃ c : R₁, IsUnit c ∧ c * σR₁ c = algebraMap R₀ R₁ u₀)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : Module.finrank K₁ (orthComplement H₁ v₀) = d) (m : ℕ)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m) * algebraMap R₀ R₁ u_t))
    {NW : Submodule R₁ (orthComplement H₁ v₀)}
    (hNW : IsInertUnimodular (orthComplementSpace H₁ v₀ hv₀) NW) :
    Finite (inertDVRFiber H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m) NW) ∧
      (Nat.card (inertDVRFiber H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m) NW) : ℤ) =
        1 + ∑ s ∈ Finset.range m,
          (Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) ^ ((2 * s + 1) * d) *
            ((Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) ^ d - (-1 : ℤ) ^ d) := by
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  obtain ⟨bN, hbN⟩ := inert_selfDual_basis hσR_inv hσ_compat hfix_K₀ hπ₀ hπ₁ hσm hσ_res h2
    hnorm_surj d HW₁ hd hNW
  let bM : Module.Basis (Fin d) R₁ (inertDual HW₁ NW) :=
    bN.map (LinearEquiv.ofEq NW (inertDual HW₁ NW) hNW.2.symm)
  have hbM_coe : ∀ i : Fin d, (bM i).1 = (bN i).1 := fun _ ↦ rfl
  have hbase := natCard_inertStratum_even_base hσ_compat hπ₁ hu_t H₁ hv₀ m hv₀_form hNW
  have hpos : ∀ j : Fin m,
      Finite (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m) (m + j.1 + 1) NW) ∧
        (Nat.card (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m) (m + j.1 + 1) NW) : ℤ) =
          (Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) ^ ((2 * j.1 + 1) * d) *
            ((Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) ^ d - (-1 : ℤ) ^ d) :=
    fun j ↦ by
      have hp := natCard_inertStratum_pos hσR_inv hσ_compat hπ₁ hu_t hσm hσ_res H₁ hv₀ hd1
        (ε := 0) (by omega) m j.1 (by omega) (by simpa using hv₀_form) hNW.1 hNW.2.symm.le
        (by rw [pow_zero, one_smul, hNW.2]) bM
        (fun i k₀ ↦ by rw [hbM_coe, hbM_coe, hbN i k₀, pow_zero, inv_one, ite_self])
        (fun i _ ↦ by
          rw [hbM_coe]
          exact (bN i).2)
      simpa only [add_zero, ↓reduceIte] using hp
  let eqv := inertStratumEquiv hσ_compat hπ₁ hu_t H₁ hv₀ (2 * m) hv₀_form NW
  have : ∀ i : Fin (2 * m - (2 * m + 1) / 2 + 1),
      Finite (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m) ((2 * m + 1) / 2 + i.1) NW) := fun i ↦ by
    rcases eq_or_ne i.1 0 with hi0 | hi_pos
    · rw [show (2 * m + 1) / 2 + i.1 = m by omega]
      exact hbase.1
    · let j : Fin m := ⟨i.1 - 1, by omega⟩
      have hij : (2 * m + 1) / 2 + i.1 = m + j.1 + 1 := by
        dsimp [j]
        omega
      rw [hij]
      exact (hpos j).1
  have : Finite (inertDVRFiber H₁ v₀ hv₀ π₁ (2 * m) NW) := Finite.of_equiv _ eqv
  refine ⟨this, ?_⟩
  rw [← Nat.card_congr eqv, Nat.card_sigma]
  let eFin : Fin (m + 1) ≃ Fin (2 * m - (2 * m + 1) / 2 + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ, Nat.cast_add, Nat.cast_sum]
  have h0 : Nat.card (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m)
      ((2 * m + 1) / 2 + (eFin 0).1) NW) = 1 := by
    have hidx : (2 * m + 1) / 2 + (eFin 0).1 = m := by
      dsimp [eFin]
      omega
    rw [hidx]
    exact hbase.2
  rw [h0, Nat.cast_one]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (2 * m + 1) / 2 + (eFin j.succ).1 = m + j.1 + 1 := by
    dsimp [eFin]
    omega
  rw [hidx]
  exact (hpos j).2

/-- **Exact Inert DVR Fiber Count (Odd Valuation `k = 2m + 1`)**: over a `π₀`-almost-self-dual
lattice `NW` of rank `d ≥ 1` on `orthComplement H₁ v₀`, `inertDVRFiber` is finite of cardinality
`∑_{s = 0}^m (q + 1) q^{2 s d}`. -/
theorem natCard_inertDVRFiber_odd {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    (hfix_K₀ : ∀ z : K₁, σ z = z → z ∈ Set.range (algebraMap K₀ K₁))
    {π₀ u_t : R₀} (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀))
    (hu_t : IsUnit u_t)
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁)
    [Finite (IsLocalRing.ResidueField R₁)]
    (hσ_res : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm))
    (h2 : IsUnit (2 : R₀))
    (hnorm_surj : ∀ u₀ : R₀, IsUnit u₀ → ∃ c : R₁, IsUnit c ∧ c * σR₁ c = algebraMap R₀ R₁ u₀)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : Module.finrank K₁ (orthComplement H₁ v₀) = d) (m : ℕ)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m + 1) * algebraMap R₀ R₁ u_t))
    {NW : Submodule R₁ (orthComplement H₁ v₀)}
    (hNW : IsAlmostUnimodular (orthComplementSpace H₁ v₀ hv₀) (algebraMap R₀ R₁ π₀) NW) :
    Finite (inertDVRFiber H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m + 1) NW) ∧
      (Nat.card (inertDVRFiber H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m + 1) NW) : ℤ) =
        ∑ s ∈ Finset.range (m + 1),
          ((Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) + 1) *
            (Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) ^ (2 * s * d) := by
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have hσπ : σR₁ π₁ = π₁ := conj_algebraMap_base hσ_compat π₀
  obtain ⟨bN, hbN⟩ := inert_almostSelfDual_basis hσR_inv hσ_compat hfix_K₀ hπ₀ hπ₁ hσm hσ_res h2
    hnorm_surj hd1 HW₁ hd hNW
  let vecVal : Fin d → orthComplement H₁ v₀ := fun i ↦
    if (i : ℕ) = 0 then (algebraMap R₁ K₁ π₁)⁻¹ • (bN i).1 else (bN i).1
  have hvec_pair : ∀ i j : Fin d, HW₁.form (vecVal i) (bN j).1 = if i = j then 1 else 0 :=
    fun i j ↦ by
      dsimp only [vecVal]
      by_cases hi0 : (i : ℕ) = 0
      · rw [ite_eq_left hi0, HW₁.form_smul_left, hbN i j]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, hi0, show algebraMap R₀ R₁ π₀ = π₁ from rfl,
            inv_mul_cancel₀ hπ₁K_ne]
        · simp only [hij, ↓reduceIte, mul_zero]
      · rw [ite_eq_right hi0, hbN i j]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, hi0]
        · simp only [hij, ↓reduceIte]
  let vecM : Fin d → inertDual HW₁ NW := fun i ↦ ⟨vecVal i, fun y hy ↦ by
    have hy_sum : ∑ j : Fin d, (bN.repr ⟨y, hy⟩ j • bN j).1 = y := by
      simpa only [Submodule.coe_sum] using congrArg Subtype.val (bN.sum_repr ⟨y, hy⟩)
    rw [← hy_sum, map_sum (HW₁.form (vecVal i))]
    refine Subring.sum_mem (algebraMap R₁ K₁).range fun j _ ↦ ?_
    rw [Submodule.coe_smul, ← algebraMap_smul K₁, HW₁.form_smul_right, hvec_pair i j, hσ_compat]
    split_ifs
    exacts [⟨σR₁ _, by rw [mul_one]⟩, ⟨0, by rw [mul_zero, map_zero]⟩]⟩
  have hli_M : LinearIndependent R₁ vecM := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrArg (fun u : inertDual HW₁ NW ↦ HW₁.form u.1 (bN j).1) hc
    rw [ZeroMemClass.coe_zero, HW₁.form_zero_left, Submodule.coe_sum, map_sum HW₁.form,
      LinearMap.sum_apply] at h0
    have hsum : ∑ i : Fin d, HW₁.form (c i • vecM i).1 (bN j).1 = algebraMap R₁ K₁ (c j) := by
      rw [Finset.sum_eq_single j]
      · rw [Submodule.coe_smul, ← algebraMap_smul K₁, HW₁.form_smul_left]
        change _ *
          HW₁.form (vecVal j) (bN j).1 = _
        rw [hvec_pair j j, ite_eq_left rfl, mul_one]
      · intro i _ hij
        rw [Submodule.coe_smul, ← algebraMap_smul K₁, HW₁.form_smul_left]
        change _ * HW₁.form (vecVal i) (bN j).1 = 0
        rw [hvec_pair i j, ite_eq_right hij, mul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ j))
    exact hinj₁ ((hsum.symm.trans h0).trans (map_zero _).symm)
  have hspan_M : Submodule.span R₁ (Set.range vecM) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    choose f hf using fun j : Fin d ↦ x.2 (bN j).1 (bN j).2
    have hx_eq : x = ∑ j : Fin d, f j • vecM j := Subtype.ext <| by
      refine sub_eq_zero.mp (HW₁.nondegenerate _ fun y ↦ ?_)
      have hy_bN : ∀ u ∈ Submodule.span K₁ (NW : Set (orthComplement H₁ v₀)),
          HW₁.form (x.1 - (∑ j : Fin d, f j • vecM j).1) u = 0 := fun u hu ↦ by
        induction hu using Submodule.span_induction with
        | mem w hw =>
          have hw_sum : ∑ k₀ : Fin d, (bN.repr ⟨w, hw⟩ k₀ • bN k₀).1 = w := by
            simpa only [Submodule.coe_sum] using congrArg Subtype.val (bN.sum_repr ⟨w, hw⟩)
          rw [← hw_sum, map_sum (HW₁.form _)]
          refine Finset.sum_eq_zero fun k₀ _ ↦ ?_
          rw [Submodule.coe_smul, ← algebraMap_smul K₁, HW₁.form_smul_right, map_sub,
            LinearMap.sub_apply, ← hf k₀, Submodule.coe_sum, map_sum HW₁.form, LinearMap.sum_apply]
          have hs1 : ∑ j : Fin d, HW₁.form (f j • vecM j).1 (bN k₀).1 =
              algebraMap R₁ K₁ (f k₀) := by
            rw [Finset.sum_eq_single k₀]
            · rw [Submodule.coe_smul, ← algebraMap_smul K₁, HW₁.form_smul_left]
              change _ * HW₁.form (vecVal k₀) (bN k₀).1 = _
              rw [hvec_pair k₀ k₀, ite_eq_left rfl, mul_one]
            · intro j _ hjk
              rw [Submodule.coe_smul, ← algebraMap_smul K₁, HW₁.form_smul_left]
              change _ * HW₁.form (vecVal j) (bN k₀).1 = 0
              rw [hvec_pair j k₀, ite_eq_right hjk, mul_zero]
            · exact fun h ↦ False.elim (h (Finset.mem_univ k₀))
          rw [hs1, sub_self, mul_zero]
        | zero => rw [map_zero]
        | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | smul a _ _ ih => rw [HW₁.form_smul_right, ih, mul_zero]
      exact hy_bN y (hNW.1.1 ▸ Submodule.mem_top)
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩)
  let bM : Module.Basis (Fin d) R₁ (inertDual HW₁ NW) := Module.Basis.mk hli_M hspan_M.ge
  have hbM_val : ∀ i : Fin d, (bM i).1 = vecVal i := fun i ↦ by simp [bM, vecM]
  have hbM_form : ∀ i j : Fin d, HW₁.form (bM i).1 (bM j).1 =
      if i = j then (if (i : ℕ) = 0 then ((algebraMap R₁ K₁ π₁) ^ 1)⁻¹ else 1) else 0 :=
    fun i j ↦ by
      rw [hbM_val i, hbM_val j]
      dsimp only [vecVal]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        by_cases hi0 : (i : ℕ) = 0
        · rw [ite_eq_left hi0, ite_eq_left hi0, pow_one, HW₁.form_smul_left, HW₁.form_smul_right,
            hbN i i, ite_eq_left rfl, ite_eq_left hi0, show algebraMap R₀ R₁ π₀ = π₁ from rfl,
            map_inv₀, hσ_compat, hσπ, inv_mul_cancel₀ hπ₁K_ne, mul_one]
        · rw [ite_eq_right hi0, ite_eq_right hi0, hbN i i, ite_eq_left rfl, ite_eq_right hi0]
      · rw [ite_eq_right hij]
        by_cases hi0 : (i : ℕ) = 0
        · by_cases hj0 : (j : ℕ) = 0
          · exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
          · rw [ite_eq_left hi0, ite_eq_right hj0, HW₁.form_smul_left, hbN i j, ite_eq_right hij,
              mul_zero]
        · by_cases hj0 : (j : ℕ) = 0
          · rw [ite_eq_right hi0, ite_eq_left hj0, HW₁.form_smul_right, hbN i j, ite_eq_right hij,
              mul_zero]
          · rw [ite_eq_right hi0, ite_eq_right hj0, hbN i j, ite_eq_right hij]
  have hpos : ∀ j : Fin (m + 1),
      Finite (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m + 1) (m + j.1 + 1) NW) ∧
        (Nat.card (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m + 1) (m + j.1 + 1) NW) : ℤ) =
          ((Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) + 1) *
            (Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm) : ℤ) ^ (2 * j.1 * d) :=
    fun j ↦ by
      have hp := natCard_inertStratum_pos hσR_inv hσ_compat hπ₁ hu_t hσm hσ_res H₁ hv₀ hd1
        (ε := 1) le_rfl m j.1 (by omega) hv₀_form hNW.1 hNW.2.1
        (by rw [pow_one]
            exact hNW.2.2.1) bM hbM_form
        (fun i hi0 ↦ by
          rw [hbM_val i]
          dsimp [vecVal]
          rw [ite_eq_right hi0]
          exact (bN i).2)
      simpa only [one_ne_zero, ↓reduceIte] using hp
  let eqv := inertStratumEquiv hσ_compat hπ₁ hu_t H₁ hv₀ (2 * m + 1) hv₀_form NW
  have : ∀ i : Fin ((2 * m + 1) - (2 * m + 1 + 1) / 2 + 1),
      Finite (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m + 1) ((2 * m + 1 + 1) / 2 + i.1) NW) :=
    fun i ↦ by
      let j : Fin (m + 1) := ⟨i.1, by omega⟩
      have hij : (2 * m + 1 + 1) / 2 + i.1 = m + j.1 + 1 := by
        dsimp [j]
        omega
      rw [hij]
      exact (hpos j).1
  have : Finite (inertDVRFiber H₁ v₀ hv₀ π₁ (2 * m + 1) NW) := Finite.of_equiv _ eqv
  refine ⟨this, ?_⟩
  rw [← Nat.card_congr eqv, Nat.card_sigma]
  let eFin : Fin (m + 1) ≃ Fin ((2 * m + 1) - (2 * m + 1 + 1) / 2 + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp eFin, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (2 * m + 1 + 1) / 2 + (eFin j).1 = m + j.1 + 1 := by
    dsimp [eFin]
    omega
  rw [hidx]
  exact (hpos j).2

end InertDVRFiberTotals


/-! ### 1. Prime Support of `t`, Uniformizer Factorization, and Norm-One Orthogonal Splitting -/

section UnitOrthogonalSplitting

/-- Finite set of height-one primes of `𝓞 F` dividing a nonzero `t : 𝓞 F`. -/
@[expose]
def tPrimesFinset (F : Type*) [Field F] [NumberField F] {t : 𝓞 F} (ht_ne : t ≠ 0) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr ht_ne)).toFinset

/-- Membership in `tPrimesFinset F ht_ne` is `t ∈ 𝔭.asIdeal`. -/
@[scoped simp]
theorem mem_tPrimesFinset {F : Type*} [Field F] [NumberField F] {t : 𝓞 F}
    {ht_ne : t ≠ 0} {𝔭 : HeightOneSpectrum (𝓞 F)} :
    𝔭 ∈ tPrimesFinset F ht_ne ↔ t ∈ 𝔭.asIdeal := by
  rw [tPrimesFinset, Set.Finite.mem_toFinset]
  exact Ideal.dvd_iff_le.trans (Ideal.span_singleton_le_iff_mem 𝔭.asIdeal)

/-- If `t - 1 ∈ badModulusIdeal F E T`, then `tPrimesFinset F ht_ne` is disjoint from
`badModulusFinset F E T`. -/
theorem disjoint_tPrimesFinset_badModulusFinset {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {T : Finset (HeightOneSpectrum (𝓞 F))}
    {t : 𝓞 F} (ht_ne : t ≠ 0) (ht_mod : t - 1 ∈ badModulusIdeal F E T) :
    Disjoint (tPrimesFinset F ht_ne) (badModulusFinset F E T) := by
  rw [Finset.disjoint_left]
  intro 𝔭 h𝔭_t h𝔭_bad
  have hone : (1 : 𝓞 F) ∈ 𝔭.asIdeal := by
    rw [show (1 : 𝓞 F) = t - (t - 1) by ring]
    exact 𝔭.asIdeal.sub_mem (mem_tPrimesFinset.mp h𝔭_t) (badModulusIdeal_le_of_mem h𝔭_bad ht_mod)
  exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)

/-- Multiplicity `v_𝔭(t)` of a height-one prime `𝔭` in `Ideal.span {t}`. -/
@[expose]
def tPrimeExp (F : Type*) [Field F] [NumberField F] (t : 𝓞 F)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (Associates.mk 𝔭.asIdeal).count (Associates.mk (Ideal.span {t})).factors

/-- Unfolding characterization of `tPrimeExp`. -/
theorem tPrimeExp_def (F : Type*) [Field F] [NumberField F] (t : 𝓞 F)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    tPrimeExp F t 𝔭 =
      (Associates.mk 𝔭.asIdeal).count (Associates.mk (Ideal.span {t})).factors := rfl

/-- Outside `tPrimesFinset F ht_ne`, `tPrimeExp F t 𝔭 = 0`. -/
theorem tPrimeExp_eq_zero_of_notMem {F : Type*} [Field F] [NumberField F] {t : 𝓞 F}
    (ht_ne : t ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 F)} (hnot : 𝔭 ∉ tPrimesFinset F ht_ne) :
    tPrimeExp F t 𝔭 = 0 := by
  by_contra hpos
  have hle := (HeightOneSpectrum.le_count_associates_iff_le_pow 𝔭
    (Ideal.span_singleton_eq_bot.not.mpr ht_ne) 1).mp (Nat.pos_of_ne_zero hpos)
  rw [pow_one, Ideal.span_singleton_le_iff_mem] at hle
  exact hnot (mem_tPrimesFinset.mpr hle)

/-- On `tPrimesFinset F ht_ne`, `1 ≤ tPrimeExp F t 𝔭`. -/
theorem tPrimeExp_pos_of_mem {F : Type*} [Field F] [NumberField F] {t : 𝓞 F}
    (ht_ne : t ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 F)} (hmem : 𝔭 ∈ tPrimesFinset F ht_ne) :
    1 ≤ tPrimeExp F t 𝔭 := by
  rw [tPrimeExp, HeightOneSpectrum.le_count_associates_iff_le_pow 𝔭
    (Ideal.span_singleton_eq_bot.not.mpr ht_ne) 1, pow_one, Ideal.span_singleton_le_iff_mem]
  exact mem_tPrimesFinset.mp hmem

/-- Dedekind prime-power factorization of `Ideal.span {t}` over `tPrimesFinset F ht_ne`. -/
theorem span_singleton_eq_prod_tPrimesFinset {F : Type*} [Field F] [NumberField F]
    {t : 𝓞 F} (ht_ne : t ≠ 0) :
    Ideal.span {t} = ∏ 𝔭 ∈ tPrimesFinset F ht_ne, 𝔭.asIdeal ^ tPrimeExp F t 𝔭 := by
  have hfinprod := Ideal.finprod_heightOneSpectrum_factorization
    (Ideal.span_singleton_eq_bot.not.mpr ht_ne)
  change (∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.asIdeal ^ tPrimeExp F t 𝔭) =
    Ideal.span {t} at hfinprod
  rw [← hfinprod, finprod_eq_prod_of_mulSupport_subset _ (s := tPrimesFinset F ht_ne)]
  intro 𝔭 h𝔭
  by_contra hnot
  rw [Function.mem_mulSupport, tPrimeExp_eq_zero_of_notMem ht_ne hnot, pow_zero] at h𝔭
  exact h𝔭 rfl

/-- Local uniformizer-power factorization `algebraMap (𝓞 F) R_𝔭 t = π₀^(tPrimeExp F t 𝔭) * u_t`
in `𝔭.adicCompletionIntegers F`. -/
theorem algebraMap_eq_uniformizer_pow_mul_unit {F : Type*} [Field F] [NumberField F]
    {t : 𝓞 F} (ht_ne : t ≠ 0) (𝔭 : HeightOneSpectrum (𝓞 F))
    {π₀ : 𝔭.adicCompletionIntegers F} (hπ₀ : Irreducible π₀) :
    ∃ u_t : 𝔭.adicCompletionIntegers F, IsUnit u_t ∧
      algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) t = π₀ ^ tPrimeExp F t 𝔭 * u_t := by
  classical
  let R₀ := 𝔭.adicCompletionIntegers F
  have hmap_prime : ∀ w : HeightOneSpectrum (𝓞 F),
      Ideal.map (algebraMap (𝓞 F) R₀) w.asIdeal =
        if w = 𝔭 then Ideal.span {π₀} else ⊤ := fun w ↦ by
    by_cases hw : w = 𝔭
    · subst hw
      rw [ite_eq_left rfl, w.map_asIdeal_adicCompletionIntegers, hπ₀.maximalIdeal_eq]
    · rw [ite_eq_right hw]
      obtain ⟨a, haw, ha𝔭⟩ := HeightOneSpectrum.exists_mem_notMem (Ne.symm hw)
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haw)
        ((𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) a).mpr ha𝔭)
  have hmap_prod : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      Ideal.map (algebraMap (𝓞 F) R₀) (∏ w ∈ S, w.asIdeal ^ tPrimeExp F t w) =
        ∏ w ∈ S, Ideal.map (algebraMap (𝓞 F) R₀) (w.asIdeal ^ tPrimeExp F t w) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top]
      exact Ideal.one_eq_top.symm
    | insert w₀ s hnot ih =>
      rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Ideal.map_mul, ih]
  have hspan_eq : Ideal.span {algebraMap (𝓞 F) R₀ t} = Ideal.span {π₀ ^ tPrimeExp F t 𝔭} := by
    rw [← Set.image_singleton, ← Ideal.map_span (algebraMap (𝓞 F) R₀) {t},
      span_singleton_eq_prod_tPrimesFinset ht_ne, hmap_prod]
    by_cases hmem : 𝔭 ∈ tPrimesFinset F ht_ne
    · rw [← Finset.mul_prod_erase _ _ hmem, Ideal.map_pow, hmap_prime 𝔭, ite_eq_left rfl,
        Ideal.span_singleton_pow]
      have herase : ∏ w ∈ (tPrimesFinset F ht_ne).erase 𝔭,
          Ideal.map (algebraMap (𝓞 F) R₀) (w.asIdeal ^ tPrimeExp F t w) = 1 :=
        Finset.prod_eq_one fun w hw ↦ by
          rw [Ideal.map_pow, hmap_prime w, ite_eq_right (Finset.ne_of_mem_erase hw),
            ← Ideal.one_eq_top, one_pow]
      rw [herase, mul_one]
    · rw [tPrimeExp_eq_zero_of_notMem ht_ne hmem, pow_zero, Ideal.span_singleton_one,
        ← Ideal.one_eq_top]
      exact Finset.prod_eq_one fun w hw ↦ by
        have hne : w ≠ 𝔭 := fun h ↦ hmem (h ▸ hw)
        rw [Ideal.map_pow, hmap_prime w, ite_eq_right hne, ← Ideal.one_eq_top, one_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
  exact ⟨u.1, u.isUnit, hu.symm⟩

/-- `F`-linear orthogonal projection from `V` onto `orthComplement H v₀`. -/
@[expose]
def orthProjF {F E V : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) :
    V →ₗ[E] orthComplement H v₀ where
  toFun w := ⟨w - (H.form w v₀ / H.form v₀ v₀) • v₀, by
    rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, H.form_smul_left,
      div_mul_cancel₀ _ hv₀, sub_self]⟩
  map_add' w₁ w₂ := Subtype.ext <| by
    change (w₁ + w₂) - _ = (w₁ - _) + (w₂ - _)
    rw [map_add, LinearMap.add_apply, add_div, add_smul]
    abel
  map_smul' c w := Subtype.ext <| by
    change c • w - (H.form (c • w) v₀ / H.form v₀ v₀) • v₀ = c • (w - _)
    rw [H.form_smul_left, mul_div_assoc, mul_smul, smul_sub]

/-- `F_𝔭`-linear inclusion `F_𝔭 ⊗[F] (orthComplement H v₀) →ₗ[F_𝔭] F_𝔭 ⊗[F] V`. -/
@[expose]
def orthInclAdic {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (𝔭.adicCompletion F ⊗[F] orthComplement H v₀) →ₗ[𝔭.adicCompletion F]
      (𝔭.adicCompletion F ⊗[F] V) :=
  ((orthComplement H v₀).subtype.restrictScalars F).baseChange (𝔭.adicCompletion F)

/-- Action of `orthInclAdic` on pure tensors. -/
@[scoped simp]
theorem orthInclAdic_tmul {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (𝔭 : HeightOneSpectrum (𝓞 F))
    (c : 𝔭.adicCompletion F) (u : orthComplement H v₀) :
    orthInclAdic H v₀ 𝔭 (c ⊗ₜ[F] u) = c ⊗ₜ[F] u.1 := by rfl

/-- `F_𝔭`-linear orthogonal projection `F_𝔭 ⊗[F] V →ₗ[F_𝔭] F_𝔭 ⊗[F] (orthComplement H v₀)`. -/
@[expose]
def orthProjAdic {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (𝔭.adicCompletion F ⊗[F] V) →ₗ[𝔭.adicCompletion F]
      (𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :=
  ((orthProjF H v₀ hv₀).restrictScalars F).baseChange (𝔭.adicCompletion F)

/-- Action of `orthProjAdic` on pure tensors (coerced to `V`). -/
@[scoped simp]
theorem orthProjAdic_tmul_coe {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (c : 𝔭.adicCompletion F) (x : V) :
    orthInclAdic H v₀ 𝔭 (orthProjAdic H v₀ hv₀ 𝔭 (c ⊗ₜ[F] x)) =
      c ⊗ₜ[F] (x - (H.form x v₀ / H.form v₀ v₀) • v₀) := by rfl

/-- Retraction identity `orthProjAdic ∘ orthInclAdic = id`. -/
@[scoped simp]
theorem orthProjAdic_comp_orthInclAdic {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (z : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :
    orthProjAdic H v₀ hv₀ 𝔭 (orthInclAdic H v₀ 𝔭 z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul c u =>
    change c ⊗ₜ[F] orthProjF H v₀ hv₀ u.1 = c ⊗ₜ[F] u
    congr 1
    apply Subtype.ext
    change u.1 - (H.form u.1 v₀ / H.form v₀ v₀) • v₀ = u.1
    rw [mem_orthComplement_iff.mp u.2, zero_div, zero_smul, sub_zero]
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

/-- `orthProjAdic` vanishes on `1 ⊗ₜ (a • v₀)`. -/
@[scoped simp]
theorem orthProjAdic_vec {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (a : E) :
    orthProjAdic H v₀ hv₀ 𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (a • v₀)) = 0 := by
  change (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (orthProjF H v₀ hv₀ (a • v₀)) = 0
  have h0 : orthProjF H v₀ hv₀ (a • v₀) = 0 := Subtype.ext <| by
    change a • v₀ - (H.form (a • v₀) v₀ / H.form v₀ v₀) • v₀ = 0
    rw [H.form_smul_left, mul_div_cancel_right₀ _ hv₀, sub_self]
  rw [h0, TensorProduct.tmul_zero]

/-- Extension of `ψ : localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭` to `localAdicUnitary H 𝔭`
fixing `1 ⊗ₜ v₀`. -/
@[expose]
def extendAdicUnitary {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F))
    (ψ : localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭) :
    localAdicUnitary H 𝔭 := by
  let K₀ := 𝔭.adicCompletion F
  let ι := orthInclAdic H v₀ 𝔭
  let pr := orthProjAdic H v₀ hv₀ 𝔭
  obtain ⟨hψ_comm, hψ_quad⟩ := mem_localAdicUnitary_iff.mp ψ.2
  have hpr_sub : ∀ z : K₀ ⊗[F] V, pr (z - ι (pr z)) = 0 := fun z ↦ by
    rw [map_sub, orthProjAdic_comp_orthInclAdic, sub_self]
  let fwd : (K₀ ⊗[F] V) →ₗ[K₀] (K₀ ⊗[F] V) :=
    (LinearMap.id - ι.comp pr) + ι.comp (ψ.1.toLinearMap.comp pr)
  let bwd : (K₀ ⊗[F] V) →ₗ[K₀] (K₀ ⊗[F] V) :=
    (LinearMap.id - ι.comp pr) + ι.comp (ψ.1.symm.toLinearMap.comp pr)
  let eqv : (K₀ ⊗[F] V) ≃ₗ[K₀] (K₀ ⊗[F] V) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun z ↦ by
        have hpr_bwd : pr (bwd z) = ψ.1.symm (pr z) := by
          change pr ((z - ι (pr z)) + ι (ψ.1.symm (pr z))) = _
          rw [map_add, hpr_sub, zero_add, orthProjAdic_comp_orthInclAdic]
        change (bwd z - ι (pr (bwd z))) + ι (ψ.1 (pr (bwd z))) = z
        rw [hpr_bwd, ψ.1.apply_symm_apply]
        change ((z - ι (pr z)) + ι (ψ.1.symm (pr z)) - ι (ψ.1.symm (pr z))) + ι (pr z) = z
        abel)
      (LinearMap.ext fun z ↦ by
        have hpr_fwd : pr (fwd z) = ψ.1 (pr z) := by
          change pr ((z - ι (pr z)) + ι (ψ.1 (pr z))) = _
          rw [map_add, hpr_sub, zero_add, orthProjAdic_comp_orthInclAdic]
        change (fwd z - ι (pr (fwd z))) + ι (ψ.1.symm (pr (fwd z))) = z
        rw [hpr_fwd, ψ.1.symm_apply_apply]
        change ((z - ι (pr z)) + ι (ψ.1 (pr z)) - ι (ψ.1 (pr z))) + ι (pr z) = z
        abel)
  have hι_comm : ∀ a : E,
      ι.comp (((LinearMap.lsmul E (orthComplement H v₀) a).restrictScalars F).baseChange K₀) =
        (((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀).comp ι := fun a ↦
    LinearMap.restrictScalars_injective F <| TensorProduct.ext' fun _ _ ↦ rfl
  have hpr_comm : ∀ a : E,
      pr.comp (((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀) =
        (((LinearMap.lsmul E (orthComplement H v₀) a).restrictScalars F).baseChange K₀).comp pr :=
    fun a ↦ LinearMap.restrictScalars_injective F <| TensorProduct.ext' fun c x ↦ by
      change c ⊗ₜ[F] orthProjF H v₀ hv₀ (a • x) = c ⊗ₜ[F] (a • orthProjF H v₀ hv₀ x)
      rw [(orthProjF H v₀ hv₀).map_smul]
  have horth_pol : ∀ (z : K₀ ⊗[F] V) (w : K₀ ⊗[F] orthComplement H v₀),
      H.symmFForm.baseChange K₀ (z - ι (pr z)) (ι w) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ =>
      intro w
      rw [show (z₁ + z₂) - ι (pr (z₁ + z₂)) = (z₁ - ι (pr z₁)) + (z₂ - ι (pr z₂)) by
        rw [map_add, map_add]
        abel, map_add, LinearMap.add_apply, ih₁ w, ih₂ w, add_zero]
    | tmul c x =>
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
      | tmul d u =>
        have hsub_tmul : c ⊗ₜ[F] x - ι (pr (c ⊗ₜ[F] x)) =
            c ⊗ₜ[F] ((H.form x v₀ / H.form v₀ v₀) • v₀) := by
          change c ⊗ₜ[F] x - c ⊗ₜ[F] (x - (H.form x v₀ / H.form v₀ v₀) • v₀) = _
          rw [← TensorProduct.tmul_sub]
          congr 1
          abel
        rw [hsub_tmul]
        change H.symmFForm.baseChange K₀ (c ⊗ₜ[F] ((H.form x v₀ / H.form v₀ v₀) • v₀))
          (d ⊗ₜ[F] u.1) = 0
        rw [LinearMap.BilinForm.baseChange_tmul, CMHermitianSpace.symmFForm_apply,
          H.form_smul_left, H.symm u.1 v₀, mem_orthComplement_iff.mp u.2, map_zero, mul_zero,
          map_zero, zero_smul]
  have hquad_ι : ∀ w : K₀ ⊗[F] orthComplement H v₀,
      H.quadFForm.baseChange K₀ (ι w) =
        (orthComplementSpace H v₀ hv₀).quadFForm.baseChange K₀ w := by
    have hcomp_q : (H.quadFForm.baseChange K₀).comp ι =
        (orthComplementSpace H v₀ hv₀).quadFForm.baseChange K₀ :=
      _root_.baseChange_ext fun u ↦ by
        change H.quadFForm.baseChange K₀ (1 ⊗ₜ[F] u.1) =
          (orthComplementSpace H v₀ hv₀).quadFForm.baseChange K₀ (1 ⊗ₜ[F] u)
        simp [CMHermitianSpace.quadFForm_apply]
    exact fun w ↦ QuadraticMap.congr_fun hcomp_q w
  refine ⟨eqv, mem_localAdicUnitary_iff.mpr ⟨fun a ↦ LinearMap.ext fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · have hc_ι := fun w ↦ LinearMap.congr_fun (hι_comm a) w
    have hc_pr := LinearMap.congr_fun (hpr_comm a) z
    have hc_ψ := LinearMap.congr_fun (hψ_comm a) (pr z)
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc_ι hc_pr hc_ψ ⊢
    change fwd ((((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀) z) =
      (((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀) (fwd z)
    dsimp only [fwd, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hc_pr, hc_ψ, hc_ι, hc_ι, map_add, map_sub]
  · change H.quadFForm.baseChange K₀ ((z - ι (pr z)) + ι (ψ.1 (pr z))) =
      H.quadFForm.baseChange K₀ z
    have hdecomp : z = (z - ι (pr z)) + ι (pr z) := by abel
    have hq_sum : ∀ w : K₀ ⊗[F] orthComplement H v₀,
        H.quadFForm.baseChange K₀ ((z - ι (pr z)) + ι w) =
          H.quadFForm.baseChange K₀ (z - ι (pr z)) +
            (orthComplementSpace H v₀ hv₀).quadFForm.baseChange K₀ w := fun w ↦ by
      have hp := polar_quadFForm_baseChange hσ H (z - ι (pr z)) (ι w)
      rw [horth_pol z w] at hp
      dsimp only [QuadraticMap.polar] at hp
      rw [← hquad_ι w]
      linear_combination hp
    rw [hq_sum (ψ.1 (pr z)), hψ_quad (pr z)]
    conv_rhs => rw [hdecomp]
    rw [hq_sum (pr z)]

/-- `extendAdicUnitary` fixes `1 ⊗ₜ (a • v₀)` for every `a : E`. -/
@[scoped simp]
theorem extendAdicUnitary_vec {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F))
    (ψ : localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭) (a : E) :
    (extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ).1
      ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (a • v₀)) =
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (a • v₀) := by
  change ((1 ⊗ₜ[F] (a • v₀) - orthInclAdic H v₀ 𝔭
      (orthProjAdic H v₀ hv₀ 𝔭 (1 ⊗ₜ[F] (a • v₀)))) +
    orthInclAdic H v₀ 𝔭 (ψ.1 (orthProjAdic H v₀ hv₀ 𝔭 (1 ⊗ₜ[F] (a • v₀))))) = _
  rw [orthProjAdic_vec, map_zero, map_zero, map_zero, sub_zero, add_zero]

/-- `extendAdicUnitary` intertwines `orthInclAdic`. -/
@[scoped simp]
theorem extendAdicUnitary_orthIncl {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F))
    (ψ : localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭)
    (w : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :
    (extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ).1 (orthInclAdic H v₀ 𝔭 w) =
      orthInclAdic H v₀ 𝔭 (ψ.1 w) := by
  change (orthInclAdic H v₀ 𝔭 w -
      orthInclAdic H v₀ 𝔭 (orthProjAdic H v₀ hv₀ 𝔭 (orthInclAdic H v₀ 𝔭 w))) +
    orthInclAdic H v₀ 𝔭
      (ψ.1 (orthProjAdic H v₀ hv₀ 𝔭 (orthInclAdic H v₀ 𝔭 w))) = _
  rw [orthProjAdic_comp_orthInclAdic, sub_self, zero_add]

/-- Base-changed global extension `toAdicUnitary H 𝔭 (extendOrthIsometry ...)`
coincides with `extendAdicUnitary` of `toAdicUnitary HW 𝔭 ψ`. -/
theorem toAdicUnitary_extendOrthIsometry {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    (𝔭 : HeightOneSpectrum (𝓞 F))
    (ψ : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀)
    (hψ : ∀ x y : orthComplement H v₀,
      (orthComplementSpace H v₀ hv₀).form (ψ x) (ψ y) =
        (orthComplementSpace H v₀ hv₀).form x y) :
    toAdicUnitary H 𝔭 (extendOrthIsometry H v₀ hv₀ ψ)
      (extendOrthComplementIsometry_form H v₀ hv₀ ψ hψ) =
      extendAdicUnitary hσ H v₀ hv₀ 𝔭
        (toAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭 ψ hψ) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.restrictScalars_injective F
  refine TensorProduct.ext' fun c x ↦ ?_
  change (toAdicUnitary H 𝔭 (extendOrthIsometry H v₀ hv₀ ψ)
      (extendOrthComplementIsometry_form H v₀ hv₀ ψ hψ)).1 (c ⊗ₜ[F] x) =
    (extendAdicUnitary hσ H v₀ hv₀ 𝔭
      (toAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭 ψ hψ)).1 (c ⊗ₜ[F] x)
  set a : E := H.form x v₀ / H.form v₀ v₀
  set u : orthComplement H v₀ := orthProjF H v₀ hv₀ x
  have hx : x = a • v₀ + u.1 := by
    change x = a • v₀ + (x - a • v₀)
    abel
  have hsmul : c ⊗ₜ[F] x = c • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (a • v₀)) +
      orthInclAdic H v₀ 𝔭 (c ⊗ₜ[F] u) := by
    conv_lhs => rw [hx, TensorProduct.tmul_add]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [hsmul, map_add, LinearEquiv.map_smul, map_add, LinearEquiv.map_smul,
    extendAdicUnitary_vec, extendAdicUnitary_orthIncl]
  congr 1
  · congr 1
    rw [coe_toLocalAdicUnitary]
    change (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (extendOrthIsometry H v₀ hv₀ ψ (a • v₀)) = _
    rw [(extendOrthIsometry H v₀ hv₀ ψ).map_smul, extendOrthIsometry_vec]
  · rw [coe_toLocalAdicUnitary, coe_toLocalAdicUnitary]
    change c ⊗ₜ[F] (extendOrthIsometry H v₀ hv₀ ψ u.1) = c ⊗ₜ[F] (ψ u).1
    rw [extendOrthIsometry_coe]

/-- Rank-one `R_𝔭`-lattice spanned by `1 ⊗ₜ (r • v₀)` (`r : 𝓞 E`) in `F_𝔭 ⊗[F] V`. -/
@[expose]
def vecSpanLattice (F E : Type*) [Field F] [NumberField F] [Field E]
    {V : Type*} [AddCommGroup V] [Module F V] [Module (𝓞 E) V]
    (v₀ : V) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V) :=
  Submodule.span (𝔭.adicCompletionIntegers F)
    ((fun r : 𝓞 E ↦ (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (r • v₀)) '' Set.univ)

/-- Fullness and integrality of `M ∩ orthComplement H v₀` for a full integral `M ⊆ V` with
`v₀ ∈ M`. -/
theorem isFullOELattice_comap_orthComplement {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {M : Submodule (𝓞 E) V} (hM_full : IsFullOELattice (E := E) M)
    (hM_int : M ≤ cmHermitianDual H M) (hv₀_M : v₀ ∈ M) :
    let MW := M.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))
    IsFullOELattice (E := E) MW ∧ MW ≤ cmHermitianDual (orthComplementSpace H v₀ hv₀) MW := by
  intro MW
  have ht_E : H.form v₀ v₀ = algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) t) := by
    rw [← H.algebraMap_quadFForm hσ v₀, hv₀_quad,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F E, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E]
  have htF_ne : algebraMap (𝓞 F) F t ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr ht_ne
  have hmul_mem : ∀ x ∈ M, algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x ∈ MW := fun x hx ↦ by
    obtain ⟨rx, hrx⟩ := hM_int hx v₀ hv₀_M
    change (algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x).1 ∈ M
    have hval : (algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x).1 =
        algebraMap (𝓞 F) (𝓞 E) t • x - rx • v₀ := by
      rw [Submodule.coe_smul_of_tower, ← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) t)]
      change algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) t) •
        (x - (H.form x v₀ / H.form v₀ v₀) • v₀) = _
      rw [smul_sub, ← hrx, ht_E, smul_smul, mul_div_cancel₀ _ (ht_E ▸ hv₀),
        algebraMap_smul E, algebraMap_smul E]
    rw [hval]
    exact M.sub_mem (M.smul_mem _ hx) (M.smul_mem rx hv₀_M)
  have hspan : Submodule.span E (MW : Set (orthComplement H v₀)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    have hmap_span : ∀ v ∈ Submodule.span E (M : Set V),
        algebraMap F E (algebraMap (𝓞 F) F t) • orthProjF H v₀ hv₀ v ∈
          Submodule.span E (MW : Set (orthComplement H v₀)) := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem x hx =>
        have hsc : algebraMap F E (algebraMap (𝓞 F) F t) • orthProjF H v₀ hv₀ x =
            algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x := by
          rw [← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) t),
            ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
            IsScalarTower.algebraMap_apply (𝓞 F) F E]
        rw [hsc]
        exact Submodule.subset_span (hmul_mem x hx)
      | zero =>
        rw [map_zero, smul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add, smul_add]
        exact Submodule.add_mem _ h₁ h₂
      | smul a _ _ ih =>
        rw [(orthProjF H v₀ hv₀).map_smul, smul_comm]
        exact Submodule.smul_mem _ a ih
    have hpr_w : orthProjF H v₀ hv₀ w.1 = w := Subtype.ext <| by
      change w.1 - (H.form w.1 v₀ / H.form v₀ v₀) • v₀ = w.1
      rw [mem_orthComplement_iff.mp w.2, zero_div, zero_smul, sub_zero]
    have htE_ne : algebraMap F E (algebraMap (𝓞 F) F t) ≠ 0 := (map_ne_zero _).mpr htF_ne
    have hm := hmap_span ((algebraMap F E (algebraMap (𝓞 F) F t))⁻¹ • w.1)
      (hM_full.1 ▸ Submodule.mem_top)
    rwa [(orthProjF H v₀ hv₀).map_smul, hpr_w, smul_inv_smul₀ htE_ne] at hm
  let incMW : MW →ₗ[𝓞 E] M :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite (𝓞 E) M := hM_full.2
  refine ⟨⟨hspan, Module.Finite.of_injective incMW fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : M ↦ z.1) h))⟩, fun u hu w hw ↦ ?_⟩
  rw [orthComplementSpace_form_apply]
  exact hM_int hu w.1 hw

/-- **Adic Orthogonal Splitting at Norm-One-Valuation Primes `t ∉ 𝔭`**: for any integral `𝓞
  E`-lattice
`M ⊆ V` containing `v₀` with `H.quadFForm v₀ = t`, at every prime `𝔭` with `t ∉ 𝔭.asIdeal`, both
`adicBaseLattice F 𝔭 M` and `adicBaseLattice F 𝔭 (cmHermitianDual H M)` split as direct sums of
`vecSpanLattice F E v₀ 𝔭` with the image of `M ∩ W` (resp. `(M ∩ W)^∨`), inducing an `R_𝔭`-linear
isomorphism on local dual quotients. -/
theorem adicBaseLattice_orthSplit_of_notMem {F E V : Type*} [Field F] [NumberField F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {M : Submodule (𝓞 E) V} (hM_int : M ≤ cmHermitianDual H M) (hv₀_M : v₀ ∈ M)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hnot : 𝔭 ∉ tPrimesFinset F ht_ne) :
    let R₀ := 𝔭.adicCompletionIntegers F
    let ι := (orthInclAdic H v₀ 𝔭).restrictScalars R₀
    let MW := M.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))
    let DW := cmHermitianDual (orthComplementSpace H v₀ hv₀) MW
    (adicBaseLattice F 𝔭 M).comap ι = adicBaseLattice F 𝔭 MW ∧
      adicBaseLattice F 𝔭 M = vecSpanLattice F E v₀ 𝔭 ⊔ (adicBaseLattice F 𝔭 MW).map ι ∧
      (adicBaseLattice F 𝔭 (cmHermitianDual H M)).comap ι = adicBaseLattice F 𝔭 DW ∧
      adicBaseLattice F 𝔭 (cmHermitianDual H M) =
        vecSpanLattice F E v₀ 𝔭 ⊔ (adicBaseLattice F 𝔭 DW).map ι ∧
      Nonempty
        ((↥(adicBaseLattice F 𝔭 (cmHermitianDual H M)) ⧸
            (adicBaseLattice F 𝔭 M).comap (adicBaseLattice F 𝔭 (cmHermitianDual H M)).subtype) ≃
          (↥(adicBaseLattice F 𝔭 DW) ⧸
            (adicBaseLattice F 𝔭 MW).comap (adicBaseLattice F 𝔭 DW).subtype)) := by
  intro R₀ ι MW DW
  let K₀ := 𝔭.adicCompletion F
  let pr := (orthProjAdic H v₀ hv₀ 𝔭).restrictScalars R₀
  have ht_not : t ∉ 𝔭.asIdeal := fun hm ↦ hnot (mem_tPrimesFinset.mpr hm)
  obtain ⟨ut, hut⟩ := (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) t).mpr ht_not
  have hut_K : ((ut : R₀) : K₀) = algebraMap F K₀ (algebraMap (𝓞 F) F t) := by
    rw [hut]
    exact (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
      (R := 𝓞 F) (K := F) (v := 𝔭) t).symm
  have hut_inv_K : ((↑ut⁻¹ : R₀) : K₀) * algebraMap F K₀ (algebraMap (𝓞 F) F t) = 1 := by
    rw [← hut_K]
    exact congrArg (fun z : R₀ ↦ (z : K₀)) (Units.inv_mul ut)
  have ht_E : H.form v₀ v₀ = algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) t) := by
    rw [← H.algebraMap_quadFForm hσ v₀, hv₀_quad,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F E, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E]
  have htmul_t_V : ∀ u : V,
      (↑ut⁻¹ : R₀) • ((1 : K₀) ⊗ₜ[F] (algebraMap (𝓞 F) (𝓞 E) t • u)) = (1 : K₀) ⊗ₜ[F] u :=
    fun u ↦ by
      have hsc : algebraMap (𝓞 F) (𝓞 E) t • u = algebraMap (𝓞 F) F t • u := by
        rw [← algebraMap_smul E, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
      change ((↑ut⁻¹ : R₀) : K₀) • ((1 : K₀) ⊗ₜ[F] (algebraMap (𝓞 F) (𝓞 E) t • u)) = _
      rw [hsc, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        TensorProduct.smul_tmul', smul_eq_mul, hut_inv_K]
  have htmul_t_W : ∀ u : orthComplement H v₀,
      (↑ut⁻¹ : R₀) • ((1 : K₀) ⊗ₜ[F] (algebraMap (𝓞 F) (𝓞 E) t • u)) = (1 : K₀) ⊗ₜ[F] u :=
    fun u ↦ by
      have hsc : algebraMap (𝓞 F) (𝓞 E) t • u = algebraMap (𝓞 F) F t • u := by
        rw [← algebraMap_smul E, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E]
      change ((↑ut⁻¹ : R₀) : K₀) • ((1 : K₀) ⊗ₜ[F] (algebraMap (𝓞 F) (𝓞 E) t • u)) = _
      rw [hsc, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        TensorProduct.smul_tmul', smul_eq_mul, hut_inv_K]
  have hdecomp_gen : ∀ (x : V) (rx : 𝓞 E), H.form x v₀ = algebraMap (𝓞 E) E rx →
      algebraMap (𝓞 F) (𝓞 E) t • (orthProjF H v₀ hv₀ x).1 =
        algebraMap (𝓞 F) (𝓞 E) t • x - rx • v₀ ∧
      (1 : K₀) ⊗ₜ[F] x =
        (↑ut⁻¹ : R₀) • ((1 : K₀) ⊗ₜ[F] (rx • v₀)) +
          ι ((↑ut⁻¹ : R₀) • ((1 : K₀) ⊗ₜ[F] (algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x))) :=
    fun x rx hrx ↦ by
      have h1 : algebraMap (𝓞 F) (𝓞 E) t • (orthProjF H v₀ hv₀ x).1 =
          algebraMap (𝓞 F) (𝓞 E) t • x - rx • v₀ := by
        rw [← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) t)]
        change algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) t) •
          (x - (H.form x v₀ / H.form v₀ v₀) • v₀) = _
        rw [smul_sub, hrx, ht_E, smul_smul, mul_div_cancel₀ _ (ht_E ▸ hv₀),
          algebraMap_smul E, algebraMap_smul E]
      refine ⟨h1, ?_⟩
      rw [htmul_t_W]
      change (1 : K₀) ⊗ₜ[F] x =
        (↑ut⁻¹ : R₀) • ((1 : K₀) ⊗ₜ[F] (rx • v₀)) + (1 : K₀) ⊗ₜ[F] (orthProjF H v₀ hv₀ x).1
      have h2 : (1 : K₀) ⊗ₜ[F] x - (1 : K₀) ⊗ₜ[F] (orthProjF H v₀ hv₀ x).1 =
          (↑ut⁻¹ : R₀) • ((1 : K₀) ⊗ₜ[F] (rx • v₀)) := by
        have hsub : x - (orthProjF H v₀ hv₀ x).1 = (algebraMap (𝓞 F) F t)⁻¹ • (rx • v₀) := by
          change x - (x - (H.form x v₀ / H.form v₀ v₀) • v₀) = _
          rw [sub_sub_cancel, hrx, ← H.algebraMap_quadFForm hσ v₀, hv₀_quad, div_eq_inv_mul,
            mul_smul, ← map_inv₀ (algebraMap F E), IsScalarTower.algebraMap_smul E,
            algebraMap_smul E]
        have htK_ne : algebraMap F K₀ (algebraMap (𝓞 F) F t) ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hut_inv_K
          exact zero_ne_one hut_inv_K
        have hinv : (algebraMap F K₀ (algebraMap (𝓞 F) F t))⁻¹ = ((↑ut⁻¹ : R₀) : K₀) :=
          mul_right_cancel₀ htK_ne ((inv_mul_cancel₀ htK_ne).trans hut_inv_K.symm)
        change (1 : K₀) ⊗ₜ[F] x - (1 : K₀) ⊗ₜ[F] (orthProjF H v₀ hv₀ x).1 =
          ((↑ut⁻¹ : R₀) : K₀) • ((1 : K₀) ⊗ₜ[F] (rx • v₀))
        rw [← TensorProduct.tmul_sub, hsub, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          map_inv₀, hinv, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact eq_add_of_sub_eq h2
  have hpr_v₀Span : ∀ z ∈ vecSpanLattice F E v₀ 𝔭, pr z = 0 := fun z hz ↦ by
    rw [vecSpanLattice] at hz
    induction hz using Submodule.span_induction with
    | mem _ hr =>
      obtain ⟨r, _, rfl⟩ := hr
      change orthProjAdic H v₀ hv₀ 𝔭 ((1 : K₀) ⊗ₜ[F] (r • v₀)) = 0
      rw [← algebraMap_smul E r v₀]
      exact orthProjAdic_vec H v₀ hv₀ 𝔭 _
    | zero => exact map_zero pr
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | smul c _ _ ih => rw [pr.map_smul, ih, smul_zero]
  have hsplit_sub : ∀ (B : Submodule (𝓞 E) V) (BW : Submodule (𝓞 E) (orthComplement H v₀)),
      v₀ ∈ B → (∀ b ∈ B, H.form b v₀ ∈ Set.range (algebraMap (𝓞 E) E)) →
      (∀ u ∈ BW, algebraMap (𝓞 F) (𝓞 E) t • u.1 ∈ B) →
      (∀ b ∈ B, ∀ rx : 𝓞 E, H.form b v₀ = algebraMap (𝓞 E) E rx →
        algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ b ∈ BW) →
      vecSpanLattice F E v₀ 𝔭 ≤ adicBaseLattice F 𝔭 B ∧
        (adicBaseLattice F 𝔭 BW).map ι ≤ adicBaseLattice F 𝔭 B ∧
        adicBaseLattice F 𝔭 B = vecSpanLattice F E v₀ 𝔭 ⊔ (adicBaseLattice F 𝔭 BW).map ι ∧
        (adicBaseLattice F 𝔭 B).comap ι = adicBaseLattice F 𝔭 BW :=
    fun B BW hv₀B hformB htBW hprojB ↦ by
      have hv₀_le : vecSpanLattice F E v₀ 𝔭 ≤ adicBaseLattice F 𝔭 B := by
        rw [vecSpanLattice, Submodule.span_le]
        rintro _ ⟨r, _, rfl⟩
        exact Submodule.subset_span ⟨r • v₀, B.smul_mem r hv₀B, rfl⟩
      have hmap_le : (adicBaseLattice F 𝔭 BW).map ι ≤ adicBaseLattice F 𝔭 B := by
        rintro _ ⟨w, hw, rfl⟩
        change w ∈ Submodule.span R₀ ((fun v ↦ (1 : K₀) ⊗ₜ[F] v) '' (BW : Set _)) at hw
        induction hw using Submodule.span_induction with
        | mem _ hu =>
          obtain ⟨u, huBW, rfl⟩ := hu
          change (1 : K₀) ⊗ₜ[F] u.1 ∈ adicBaseLattice F 𝔭 B
          rw [← htmul_t_V u.1]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, htBW u huBW, rfl⟩)
        | zero =>
          rw [map_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [map_add]
          exact Submodule.add_mem _ h₁ h₂
        | smul c _ _ ih =>
          rw [ι.map_smul]
          exact Submodule.smul_mem _ c ih
      have hsup : adicBaseLattice F 𝔭 B =
          vecSpanLattice F E v₀ 𝔭 ⊔ (adicBaseLattice F 𝔭 BW).map ι := by
        refine le_antisymm ?_ (sup_le hv₀_le hmap_le)
        change Submodule.span R₀ ((fun v ↦ (1 : K₀) ⊗ₜ[F] v) '' (B : Set V)) ≤ _
        rw [Submodule.span_le]
        rintro _ ⟨b, hbB, rfl⟩
        dsimp only
        obtain ⟨rb, hrb⟩ := hformB b hbB
        rw [(hdecomp_gen b rb hrb.symm).2]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨rb, trivial, rfl⟩)))
          (Submodule.mem_sup_right ⟨_, Submodule.smul_mem _ _
            (Submodule.subset_span ⟨_, hprojB b hbB rb hrb.symm, rfl⟩), rfl⟩)
      have hcomap : (adicBaseLattice F 𝔭 B).comap ι = adicBaseLattice F 𝔭 BW := by
        refine le_antisymm (fun w hw ↦ ?_) (fun w hw ↦ hmap_le ⟨w, hw, rfl⟩)
        change ι w ∈ adicBaseLattice F 𝔭 B at hw
        rw [hsup] at hw
        obtain ⟨y₁, hy₁, y₂, hy₂, heq⟩ := Submodule.mem_sup.mp hw
        obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hy₂
        have hpr_eq := congrArg pr heq
        rw [map_add, hpr_v₀Span y₁ hy₁, zero_add] at hpr_eq
        change orthProjAdic H v₀ hv₀ 𝔭 (orthInclAdic H v₀ 𝔭 w₀) =
          orthProjAdic H v₀ hv₀ 𝔭 (orthInclAdic H v₀ 𝔭 w) at hpr_eq
        rw [orthProjAdic_comp_orthInclAdic,
          orthProjAdic_comp_orthInclAdic] at hpr_eq
        exact hpr_eq ▸ hw₀
      exact ⟨hv₀_le, hmap_le, hsup, hcomap⟩
  obtain ⟨hv₀_le_M, _, hM_sup, hM_comap⟩ := hsplit_sub M MW hv₀_M
    (fun x hxM ↦ hM_int hxM v₀ hv₀_M)
    (fun u huMW ↦ M.smul_mem _ huMW)
    (fun x hxM rx hrx ↦ by
      change (algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x).1 ∈ M
      rw [Submodule.coe_smul_of_tower, (hdecomp_gen x rx hrx).1]
      exact M.sub_mem (M.smul_mem _ hxM) (M.smul_mem rx hv₀_M))
  obtain ⟨_, hmap_DW_le, hD_sup, hD_comap⟩ := hsplit_sub (cmHermitianDual H M) DW (hM_int hv₀_M)
    (fun d hdD ↦ hdD v₀ hv₀_M)
    (fun u huDW x hxM ↦ by
      obtain ⟨rx, hrx⟩ := hM_int hxM v₀ hv₀_M
      have hMW_mem : algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x ∈ MW := by
        change (algebraMap (𝓞 F) (𝓞 E) t • orthProjF H v₀ hv₀ x).1 ∈ M
        rw [Submodule.coe_smul_of_tower, (hdecomp_gen x rx hrx.symm).1]
        exact M.sub_mem (M.smul_mem _ hxM) (M.smul_mem rx hv₀_M)
      obtain ⟨ru, hru⟩ := huDW _ hMW_mem
      refine ⟨ru, ?_⟩
      rw [hru, orthComplementSpace_form_apply, Submodule.coe_smul_of_tower,
        (hdecomp_gen x rx hrx.symm).1, map_sub, ← algebraMap_smul E rx v₀, H.form_smul_right,
        mem_orthComplement_iff.mp u.2, mul_zero, sub_zero,
        ← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) t),
        ← algebraMap_smul E (algebraMap (𝓞 F) (𝓞 E) t), H.form_smul_left, H.form_smul_right,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
        IsScalarTower.algebraMap_apply (𝓞 F) F E, σ.commutes])
    (fun d hdD rd hrd w hwMW ↦ by
      rw [orthComplementSpace_form_apply, Submodule.coe_smul_of_tower, (hdecomp_gen d rd hrd).1]
      exact (cmHermitianDual H M).sub_mem ((cmHermitianDual H M).smul_mem _ hdD)
        ((cmHermitianDual H M).smul_mem rd (hM_int hv₀_M)) w.1 hwMW)
  let pM := (adicBaseLattice F 𝔭 M).comap (adicBaseLattice F 𝔭 (cmHermitianDual H M)).subtype
  let pMW := (adicBaseLattice F 𝔭 MW).comap (adicBaseLattice F 𝔭 DW).subtype
  let qMap : (↥(adicBaseLattice F 𝔭 DW) ⧸ pMW) →
      (↥(adicBaseLattice F 𝔭 (cmHermitianDual H M)) ⧸ pM) :=
    Quotient.lift (fun w : ↥(adicBaseLattice F 𝔭 DW) ↦
      Submodule.Quotient.mk (p := pM) ⟨ι w.1, hmap_DW_le ⟨w.1, w.2, rfl⟩⟩) fun w₁ w₂ hrel ↦ by
        have hw : w₁.1 - w₂.1 ∈ adicBaseLattice F 𝔭 MW := (adicSubmodule_quotient_eq pMW).2.mp hrel
        rw [← hM_comap] at hw
        refine (adicSubmodule_quotient_eq pM).1.mpr ?_
        change ι w₁.1 - ι w₂.1 ∈ adicBaseLattice F 𝔭 M
        rw [← map_sub ι]
        exact hw
  have hqMap_bij : Function.Bijective qMap := ⟨fun q₁ q₂ hq ↦ by
    obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective pMW q₁
    obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective pMW q₂
    have hm : ι w₁.1 - ι w₂.1 ∈ adicBaseLattice F 𝔭 M := (adicSubmodule_quotient_eq pM).1.mp hq
    rw [← map_sub ι] at hm
    have hmW : w₁.1 - w₂.1 ∈ adicBaseLattice F 𝔭 MW := hM_comap ▸ hm
    exact (adicSubmodule_quotient_eq pMW).1.mpr hmW, fun q ↦ by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective pM q
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp (hD_sup ▸ hz)
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy₂
    refine ⟨Submodule.Quotient.mk (p := pMW) ⟨w, hw⟩, (adicSubmodule_quotient_eq pM).1.mpr ?_⟩
    change ι w - (y₁ + ι w) ∈ adicBaseLattice F 𝔭 M
    rw [show ι w - (y₁ + ι w) = -y₁ by abel]
    exact (adicBaseLattice F 𝔭 M).neg_mem (hv₀_le_M hy₁)⟩
  exact ⟨hM_comap, hM_sup, hD_comap, hD_sup, ⟨(Equiv.ofBijective qMap hqMap_bij).symm⟩⟩

/-- **Unramified Local Trace-Dual Characterization**: at any prime `𝔭 ∉ ramifiedSupport F E` and
for any `𝓞 E`-stable `R_𝔭`-submodule `Λ ⊆ F_𝔭 ⊗[F] V`, `localHermitianDual H 𝔭 Λ` equals the plain
`R_𝔭`-dual of `Λ` under `H.symmFForm.baseChange (𝔭.adicCompletion F)`. -/
theorem mem_localHermitianDual_of_unramified
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hunram : 𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E)
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hOE : ∀ (r : 𝓞 E) (w : 𝔭.adicCompletion F ⊗[F] V), w ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) w ∈ Λ)
    (z : 𝔭.adicCompletion F ⊗[F] V) :
    z ∈ localHermitianDual H 𝔭 Λ ↔
      ∀ w ∈ Λ, H.symmFForm.baseChange (𝔭.adicCompletion F) z w ∈ 𝔭.adicCompletionIntegers F := by
  rw [mem_localHermitianDual_iff]
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let actE : E → (K₀ ⊗[F] V) →ₗ[K₀] (K₀ ⊗[F] V) :=
    fun a ↦ ((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hone_codiff : (1 : E) ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E) := by
    rw [Submodule.mem_traceDual]
    rintro _ ⟨r, rfl⟩
    rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one, Algebra.traceForm_apply,
      one_mul]
    let s : 𝓞 E := r + σO r
    have hmap : algebraMap F E (Algebra.trace F E (algebraMap (𝓞 E) E r)) =
        algebraMap (𝓞 E) E s := by
      rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ]
      rfl
    obtain ⟨p, hp_m, hp_e⟩ := s.isIntegral_coe
    have hintF : IsIntegral ℤ (Algebra.trace F E (algebraMap (𝓞 E) E r)) := ⟨p, hp_m,
      (algebraMap F E).injective <| by
        rw [map_zero, Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F E),
          show (algebraMap F E).comp (algebraMap ℤ F) = algebraMap ℤ E from RingHom.ext_int _ _,
          hmap]
        exact hp_e⟩
    exact ⟨⟨Algebra.trace F E (algebraMap (𝓞 E) E r), hintF⟩, rfl⟩
  refine ⟨fun h w hw ↦ ?_, fun h a ha w hw ↦ ?_⟩
  · have h1 := h 1 hone_codiff w hw
    have hid : actE 1 z = z := by
      have hl : (LinearMap.lsmul E V (1 : E)).restrictScalars F = LinearMap.id := by
        ext v
        exact one_smul E v
      change (((LinearMap.lsmul E V (1 : E)).restrictScalars F).baseChange K₀) z = z
      rw [hl, LinearMap.baseChange_id, LinearMap.id_apply]
    rwa [hid] at h1
  · have hcop_all : ∀ P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E),
        IsCoprime P (differentIdeal (𝓞 F) (𝓞 E)) := fun P hP ↦ by
      obtain ⟨hP_prime, hP_over⟩ :=
        (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mp hP
      have hP_ne_bot : P ≠ ⊥ := fun h0 ↦ 𝔭.ne_bot <| by
        have h := (Ideal.liesOver_iff P 𝔭.asIdeal).mp hP_over
        rwa [h0, Ideal.under_bot] at h
      have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
      have hur : Algebra.IsUnramifiedAt (𝓞 F) P :=
        TauCeti.NumberField.isUnramifiedAway_ramifiedSupport 𝔭 hunram P
      have hndvd : ¬ (P ∣ differentIdeal (𝓞 F) (𝓞 E)) := not_dvd_differentIdeal_iff.mpr hur
      rw [Ideal.dvd_iff_le] at hndvd
      refine Ideal.isCoprime_iff_sup_eq.mpr ?_
      by_contra hlt
      exact hndvd (le_sup_right.trans (hP_max.eq_of_le hlt le_sup_left).symm.le)
    obtain ⟨e₁, he₁, s, hs_diff, hes1⟩ := Submodule.mem_sup.mp
      ((Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.prod_left hcop_all)) ▸
        Submodule.mem_top : (1 : 𝓞 E) ∈ _)
    have hs_not_P : ∀ (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal], s ∉ P :=
      fun P _ _ hsP ↦ by
        have hP_mem : P ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E) :=
          (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 E)).mpr
            ⟨inferInstance, inferInstance⟩
        have he₁P : e₁ ∈ P := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hP_mem) he₁
        exact (‹P.IsPrime›).ne_top ((Ideal.eq_top_iff_one P).mpr (hes1 ▸ P.add_mem he₁P hsP))
    let s_norm_E : 𝓞 E := s * σO s
    have hfix_sn : σ (algebraMap (𝓞 E) E s_norm_E) = algebraMap (𝓞 E) E s_norm_E := by
      change σ (algebraMap (𝓞 E) E (s * σO s)) = _
      rw [map_mul, map_mul, show algebraMap (𝓞 E) E (σO s) = σ (algebraMap (𝓞 E) E s) from rfl,
        cmInvolutive_of_ne_one hσ]
      ring
    let r₀F : F := toBaseOfFixed hσ hfix_sn
    have hr₀_map : algebraMap F E r₀F = algebraMap (𝓞 E) E s_norm_E :=
      algebraMap_toBaseOfFixed hσ hfix_sn
    obtain ⟨pr₀, hpr₀_m, hpr₀_e⟩ := s_norm_E.isIntegral_coe
    let r₀ : 𝓞 F := ⟨r₀F, pr₀, hpr₀_m, (algebraMap F E).injective <| by
      rw [map_zero, Polynomial.hom_eval₂ pr₀ (algebraMap ℤ F) (algebraMap F E),
        show (algebraMap F E).comp (algebraMap ℤ F) = algebraMap ℤ E from RingHom.ext_int _ _,
        hr₀_map]
      exact hpr₀_e⟩
    have hr₀_OE : algebraMap (𝓞 F) (𝓞 E) r₀ = s * σO s :=
      FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E]
        exact hr₀_map
    have hr₀_not_p : r₀ ∉ 𝔭.asIdeal := fun hrp ↦ by
      obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
      have hQ_over : Q.asIdeal.LiesOver 𝔭.asIdeal :=
        HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
      have hQ_comap : 𝔭.asIdeal = Q.asIdeal.under (𝓞 F) :=
        (Ideal.liesOver_iff Q.asIdeal 𝔭.asIdeal).mp hQ_over
      have hrp' : r₀ ∈ Q.asIdeal.under (𝓞 F) := hQ_comap ▸ hrp
      have hmemQ : algebraMap (𝓞 F) (𝓞 E) r₀ ∈ Q.asIdeal := hrp'
      rw [hr₀_OE] at hmemQ
      rcases Q.isPrime.mem_or_mem hmemQ with hsQ | hσsQ
      · exact hs_not_P Q.asIdeal hsQ
      · let P' : Ideal (𝓞 E) := Q.asIdeal.comap σO.toRingHom
        have : P'.IsPrime := Q.isPrime.comap σO.toRingHom
        have hcomm_alg : ∀ x : 𝓞 F, σO (algebraMap (𝓞 F) (𝓞 E) x) = algebraMap (𝓞 F) (𝓞 E) x :=
          fun x ↦ FaithfulSMul.algebraMap_injective (𝓞 E) E <| by
            change σ (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) x)) = _
            rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
              IsScalarTower.algebraMap_apply (𝓞 F) F E, σ.commutes]
        have hP'_under : 𝔭.asIdeal = P'.under (𝓞 F) := by
          rw [hQ_comap]
          ext x
          simp only [P', Ideal.under_def, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, hcomm_alg x]
        have : P'.LiesOver 𝔭.asIdeal := (Ideal.liesOver_iff P' 𝔭.asIdeal).mpr hP'_under
        exact hs_not_P P' hσsQ
    obtain ⟨ur₀, hur₀⟩ :=
      (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) r₀).mpr hr₀_not_p
    have hs_div : algebraMap (𝓞 E) E s ∈
        (1 : Submodule (𝓞 E) E) / Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E) := by
      rw [← coeSubmodule_differentIdeal (𝓞 F) F (B := 𝓞 E) (L := E)]
      exact ⟨s, hs_diff, rfl⟩
    obtain ⟨ca₀, hca₀⟩ := Submodule.mem_one.mp (Submodule.mem_div_iff_forall_mul_mem.mp hs_div a ha)
    let ca : 𝓞 E := σO s * ca₀
    have hca_eq : algebraMap (𝓞 E) E ca = algebraMap F E (algebraMap (𝓞 F) F r₀) * a := by
      change algebraMap (𝓞 E) E (σO s * ca₀) = _
      rw [map_mul, hca₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F E,
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, hr₀_OE, map_mul]
      ring
    have hadj : ∀ u₁ u₂ : K₀ ⊗[F] V,
        H.symmFForm.baseChange K₀ (actE (algebraMap (𝓞 E) E ca) u₁) u₂ =
          H.symmFForm.baseChange K₀ u₁ (actE (algebraMap (𝓞 E) E (σO ca)) u₂) := by
      intro u₁
      induction u₁ using TensorProduct.inductionOn with
      | add x₁ x₂ ih₁ ih₂ =>
        intro u₂
        rw [map_add, map_add, LinearMap.add_apply, map_add (H.symmFForm.baseChange K₀),
          LinearMap.add_apply, ih₁, ih₂]
      | tmul c₁ v₁ =>
        intro u₂
        induction u₂ using TensorProduct.inductionOn with
        | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
        | tmul c₂ v₂ =>
          change H.symmFForm.baseChange K₀ (c₁ ⊗ₜ[F] (algebraMap (𝓞 E) E ca • v₁)) (c₂ ⊗ₜ[F] v₂) =
            H.symmFForm.baseChange K₀ (c₁ ⊗ₜ[F] v₁) (c₂ ⊗ₜ[F] (σ (algebraMap (𝓞 E) E ca) • v₂))
          rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
            CMHermitianSpace.symmFForm_apply, CMHermitianSpace.symmFForm_apply,
            H.form_smul_left, H.form_smul_right, cmInvolutive_of_ne_one hσ]
    have hscale_act : actE (algebraMap (𝓞 E) E ca) z =
        algebraMap F K₀ (algebraMap (𝓞 F) F r₀) • actE a z := by
      have hl : (LinearMap.lsmul E V (algebraMap (𝓞 E) E ca)).restrictScalars F =
          algebraMap (𝓞 F) F r₀ • (LinearMap.lsmul E V a).restrictScalars F := by
        ext v
        change algebraMap (𝓞 E) E ca • v = algebraMap (𝓞 F) F r₀ • (a • v)
        rw [hca_eq, mul_smul, IsScalarTower.algebraMap_smul E]
      change (((LinearMap.lsmul E V (algebraMap (𝓞 E) E ca)).restrictScalars F).baseChange K₀) z = _
      rw [hl, LinearMap.baseChange_smul, LinearMap.smul_apply,
        ← IsScalarTower.algebraMap_smul K₀ (algebraMap (𝓞 F) F r₀)]
    have hur₀_K : ((ur₀ : R₀) : K₀) = algebraMap F K₀ (algebraMap (𝓞 F) F r₀) := by
      rw [hur₀]
      exact (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
        (R := 𝓞 F) (K := F) (v := 𝔭) r₀).symm
    have hprod_mem : ((ur₀ : R₀) : K₀) * H.symmFForm.baseChange K₀ (actE a z) w ∈ R₀ := by
      rw [hur₀_K, ← smul_eq_mul, ← LinearMap.smul_apply, ← LinearMap.map_smul, ← hscale_act, hadj]
      exact h _ (hOE (σO ca) w hw)
    have heq_val : H.symmFForm.baseChange K₀ (actE a z) w =
        ((↑ur₀⁻¹ : R₀) : K₀) * (((ur₀ : R₀) : K₀) * H.symmFForm.baseChange K₀ (actE a z) w) := by
      rw [← mul_assoc, show ((↑ur₀⁻¹ : R₀) : K₀) * ((ur₀ : R₀) : K₀) = 1 from
        congrArg (fun x : R₀ ↦ (x : K₀)) (Units.inv_mul ur₀), one_mul]
    rw [heq_val]
    exact mul_mem (↑ur₀⁻¹ : R₀).2 hprod_mem

end UnitOrthogonalSplitting


end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.UnitLatticeSplitting
