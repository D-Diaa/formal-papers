/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.MinusculeDoubleCosets
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Integral Determinant Hecke Operators and Tamagawa Zeta Euler Factors for `GL_n(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, uniformizer `π`, and
residue cardinality `q = Nat.card 𝓀[F]`, this module develops the integral determinant slices
`D_d = {g ∈ GL_n(F) ∩ M_n(𝒪[F]) | v_F(det g) = d}`, the spherical Hecke operators
`T_d = ∑_{λ} [K₀ π^λ K₀]`, the unconditional Satake identity `S(T_d) = (√q)^{d(n-1)} h_d(X)`,
formal and convergent `tsum`/determinant Tamagawa Euler factor identities, rank `1, 2, 3` checks,
and a `ℚ_[2]` witness, all proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* T. Tamagawa, *On the ζ-functions of a division algebra*, Ann. of Math. (2) 77 (1963), 387–405.
* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField Matrix.GeneralLinearGroup
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Integral Determinant Slices and `integralDetHecke` -/

private lemma finite_integralDetCoweightSet (n d : ℕ) :
    {lam : HeckeCosetModule.DominantCoweight n |
      (∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i) ∧
        ∑ i : Fin n, Multiplicative.toAdd lam.val i = (d : ℤ)}.Finite := by
  refine Set.Finite.of_finite_image ((Set.Finite.pi fun _ : Fin n ↦ Set.finite_Icc 0 (d : ℤ)).subset
    ?_) (fun _ _ _ _ h ↦ HeckeCosetModule.DominantCoweight.ext (Multiplicative.toAdd.injective h))
  rintro _ ⟨lam, ⟨hnn, hsum⟩, rfl⟩ i _
  exact ⟨hnn i, hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)⟩

/-- The finite set of non-negative dominant coweights of `GL_n` whose coordinates sum to `d`. -/
noncomputable def integralDetCoweights (n d : ℕ) :
    Finset (HeckeCosetModule.DominantCoweight n) := (finite_integralDetCoweightSet n d).toFinset

/-- Membership characterization for `integralDetCoweights`. -/
@[grind =]
theorem mem_integralDetCoweights_iff (n d : ℕ) (lam : HeckeCosetModule.DominantCoweight n) :
    lam ∈ integralDetCoweights n d ↔ (∀ i : Fin n, 0 ≤ Multiplicative.toAdd lam.val i) ∧
      ∑ i : Fin n, Multiplicative.toAdd lam.val i = (d : ℤ) := by
  dsimp only [integralDetCoweights]; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma integralDetCoweights_zero (n : ℕ) :
    integralDetCoweights n 0 = {minusculeDominantCoweight n 0} := by
  ext lam; simp only [mem_integralDetCoweights_iff, Nat.cast_zero, Finset.mem_singleton]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨fun _ ↦ by simp, by simp⟩⟩
  apply HeckeCosetModule.DominantCoweight.ext; apply Multiplicative.toAdd.injective; ext i
  simp [(Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn j)).mp hsum i (Finset.mem_univ i)]

section IntegralDetAlgebraic
variable {F : Type*} [Field F] [ValuativeRel F]

variable (F) in
/-- The integral-determinant Hecke operator `T_d = ∑_{λ ∈ integralDetCoweights n d} [K₀ π^λ K₀]`
in `𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) R`. -/
noncomputable def integralDetHecke (n : ℕ) (R : Type*) [CommRing R] (π : Fˣ) (d : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) R :=
  ∑ lam ∈ integralDetCoweights n d, HeckeCosetModule.single R (HeckeCoset.mk
    (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
    ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1

/-- Definitional unfolding of `integralDetHecke`. -/
theorem integralDetHecke_def (n : ℕ) (R : Type*) [CommRing R] (π : Fˣ) (d : ℕ) :
    integralDetHecke F n R π d = ∑ lam ∈ integralDetCoweights n d, HeckeCosetModule.single R
      (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1 := by dsimp only [integralDetHecke]

/-- For `d = 0`, `integralDetHecke F n R π 0 = 1`. -/
@[simp]
theorem integralDetHecke_zero (n : ℕ) (R : Type*) [CommRing R] (π : Fˣ) :
    integralDetHecke F n R π 0 = 1 := by
  rw [integralDetHecke_def, integralDetCoweights_zero, Finset.sum_singleton,
    minusculeDominantCoweight_zero_val, cartanDiag_one]; rfl

end IntegralDetAlgebraic

section LocalField
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- The slice `D_d = {g ∈ GL_n(F) ∩ M_n(𝒪[F]) | v_F(det g) = d}`. -/
noncomputable def integralDetSet (n d : ℕ) : Set (GL (Fin n) F) :=
  {g : GL (Fin n) F | (g : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n ∧
    TauCeti.normalizedValuation F (det g) = Multiplicative.ofAdd (d : ℤ)}

/-- Definitional unfolding of `integralDetSet`. -/
theorem integralDetSet_def (n d : ℕ) :
    integralDetSet F n d = {g : GL (Fin n) F |
      (g : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n ∧
        TauCeti.normalizedValuation F (det g) = Multiplicative.ofAdd (d : ℤ)} := by
  dsimp only [integralDetSet]

/-- Membership characterization for `integralDetSet`. -/
@[grind =]
theorem mem_integralDetSet_iff (n d : ℕ) (g : GL (Fin n) F) :
    g ∈ integralDetSet F n d ↔ (g : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n ∧
      TauCeti.normalizedValuation F (det g) = Multiplicative.ofAdd (d : ℤ) := by
  rw [integralDetSet_def]; rfl

/-- Cartan decomposition of `integralDetSet F n d`: `g ∈ integralDetSet F n d` iff
`g ∈ K₀ π^λ K₀` for some `λ ∈ integralDetCoweights n d`. -/
theorem mem_integralDetSet_iff_exists_cartan {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (g : GL (Fin n) F) :
    g ∈ integralDetSet F n d ↔ ∃ lam ∈ integralDetCoweights n d,
      g ∈ cartanDoubleCosetSet π lam := by
  refine ⟨fun hg ↦ ?_, fun ⟨lam, hlam, hg⟩ ↦ ?_⟩
  · obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ g; rw [← cartanDoubleCosetSet_def] at hlam
    obtain ⟨hint, hdet⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ hlam
    rw [mem_integralDetSet_iff] at hg; exact ⟨lam, (mem_integralDetCoweights_iff n d lam).mpr
      ⟨hint.mp hg.1, Multiplicative.ofAdd.injective (hdet.symm.trans hg.2)⟩, hlam⟩
  · obtain ⟨hint, hdet⟩ := mem_integralMatrixSubring_doubleCoset_iff hπ hg
    rw [mem_integralDetCoweights_iff] at hlam
    exact (mem_integralDetSet_iff n d g).mpr ⟨hint.mpr hlam.1, hdet.trans (congrArg _ hlam.2)⟩

private lemma integralDetSet_mul_mem_iff_right {n d : ℕ} {g k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    g * k ∈ integralDetSet F n d ↔ g ∈ integralDetSet F n d := by
  simp only [mem_integralDetSet_iff, map_mul, normalizedValuation_det_integral_eq_one hk,
    mul_one, Units.val_mul]
  refine ⟨fun ⟨hgk, hd⟩ ↦ ⟨?_, hd⟩, fun ⟨hg, hd⟩ ↦
    ⟨(integralMatrixSubring F n).mul_mem hg (mem_integralMatrixSubring_iff.mpr hk.1), hd⟩⟩
  rw [show (g : Matrix (Fin n) (Fin n) F) = ((g : Matrix (Fin n) (Fin n) F) *
      (k : Matrix (Fin n) (Fin n) F)) * ((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) by
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]]
  exact (integralMatrixSubring F n).mul_mem hgk
    (mem_integralMatrixSubring_iff.mpr ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk).1)

private lemma integralDetSet_rep_mk_bot_iff {n d : ℕ} {g : GL (Fin n) F}
    {z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])}
    (hz : z = HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top _⟩) :
    (z.rep : GL (Fin n) F) ∈ integralDetSet F n d ↔ g ∈ integralDetSet F n d := by
  have hk := HeckeCoset.mk_bot_eq_mk_bot.mp ((HeckeCoset.mk_rep z).trans hz)
  rw [show g = (z.rep : GL (Fin n) F) * ((z.rep : GL (Fin n) F)⁻¹ * g) by group,
    integralDetSet_mul_mem_iff_right hk]

/-! ### 2. Satake Transform of `T_d` -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma upperUnitriangular_det_eq_one {n : ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) : det (u : GL (Fin n) F) = 1 := by
  apply Units.ext; change ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = 1
  rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperUnitriangularGroup.isUpperTriangular u)]
  exact Finset.prod_eq_one fun i _ ↦ TauCeti.UpperUnitriangularGroup.apply_diag u i

/-- Characterization of `π^ν u ∈ integralDetSet F n d` for `ν : Multiplicative (Fin n → ℤ)` and
`u ∈ N(F)`. -/
theorem cartanDiag_mul_upperUnitriangular_mem_integralDetSet_iff {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    (cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F) ∈ integralDetSet F n d ↔
      (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
        (∑ i : Fin n, Multiplicative.toAdd ν i = (d : ℤ)) ∧
        u ∈ rowMonotoneUnipotentSet π (fun i _ ↦ (Multiplicative.toAdd ν i).toNat) := by
  rw [mem_integralDetSet_iff, map_mul, upperUnitriangular_det_eq_one u, mul_one,
    normalizedValuation_det_cartanDiag hπ ν]
  have hent (i j : Fin n) : (((cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F) :
      GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = (π : F) ^ Multiplicative.toAdd ν i *
      ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j := by
    simp only [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul]
  have hdiag (i : Fin n) : (π : F) ^ Multiplicative.toAdd ν i ∈ 𝒪[F] ↔
      0 ≤ Multiplicative.toAdd ν i := by
    rw [← Units.val_zpow_eq_zpow_val π, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      _root_.mul_one]
  have hmat : (((cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F) : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n ↔
      (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
        u ∈ rowMonotoneUnipotentSet π (fun i _ ↦ (Multiplicative.toAdd ν i).toNat) := by
    rw [mem_integralMatrixSubring_iff, mem_rowMonotoneUnipotentSet_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hnn, hu⟩ i j ↦ ?_⟩
    · have hnn : ∀ i, 0 ≤ Multiplicative.toAdd ν i := fun i ↦ by
        have hii := h i i
        rwa [hent, TauCeti.UpperUnitriangularGroup.apply_diag u i, mul_one, hdiag] at hii
      refine ⟨hnn, fun i j _ ↦ ?_⟩; have hij' := h i j; rw [hent] at hij'
      rwa [← zpow_natCast (π : F), Int.toNat_of_nonneg (hnn i)]
    · rw [hent]; rcases lt_trichotomy i j with hij | rfl | hji
      · have hu_ij := hu i j hij; rwa [← zpow_natCast (π : F), Int.toNat_of_nonneg (hnn i)] at hu_ij
      · rw [TauCeti.UpperUnitriangularGroup.apply_diag u i, mul_one, hdiag]; exact hnn i
      · rw [(TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hji, mul_zero]; exact zero_mem _
  rw [hmat, Multiplicative.ofAdd.injective.eq_iff]; tauto

private lemma sum_lt_add_eq {n : ℕ} (f : Fin n → ℤ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (f i + f j) =
      ((n - 1 : ℕ) : ℤ) * ∑ i : Fin n, f i := by
  have hsplit (a b : ℤ) (p : Prop) [Decidable p] :
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
        split_ifs <;> simp
  simp_rw [Finset.sum_filter, hsplit, Finset.sum_add_distrib]
  rw [show (∑ i : Fin n, ∑ j : Fin n, if i < j then f j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then f i else 0 from Finset.sum_comm,
    ← Finset.sum_add_distrib]
  have hrow (i : Fin n) : ((∑ j : Fin n, if i < j then f i else 0) +
      ∑ j : Fin n, if j < i then f i else 0) = ((n - 1 : ℕ) : ℤ) * f i := by
    rw [← Finset.sum_add_distrib]
    have hcond (j : Fin n) : (if i < j then f i else 0) + (if j < i then f i else 0) =
        if j ≠ i then f i else 0 := by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt_of_gt h, h.ne']
      · simp
      · simp [h, not_lt_of_gt h, h.ne]
    simp_rw [hcond, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
  simp_rw [hrow, ← Finset.mul_sum]

private lemma iwasawaWeight_cartanDiag_mul {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
        ⟨(cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F), Submonoid.mem_top _⟩) = ν := by
  let d_tri := TauCeti.UpperTriangularGroup.diagonalHom (R := F) fun i ↦
    π ^ (Multiplicative.toAdd ν i)
  let u_tri : TauCeti.upperTriangularGroup (Fin n) F :=
    ⟨u, TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.2⟩
  refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) (d_tri * u_tri).2
    (integralSubgroup (Fin n) 𝒪[F]).one_mem
    (by rw [Subgroup.coe_mul, coe_diagonalHom_coweight, mul_one])).trans ?_
  rw [map_mul]; apply Multiplicative.toAdd.injective; ext i
  rw [toAdd_mul, Pi.add_apply, coweightHom_apply u_tri i,
    TauCeti.UpperTriangularGroup.diag_eq_one_iff.mpr u.2, Pi.one_apply, map_one, toAdd_one,
    add_zero, coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom, map_zpow,
    toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]

private lemma mem_smulOrbit_one_iff {n : ℕ} (π : Fˣ) (lam : HeckeCosetModule.DominantCoweight n)
    (z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])) :
    z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1 ↔
      (z.rep : GL (Fin n) F) ∈ cartanDoubleCosetSet π lam := by
  conv_lhs => rw [← HeckeCoset.mk_rep z]
  rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
    one_mul, ← cartanDoubleCosetSet_def]

private lemma card_integralDet_iwasawa_fiber {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ))
    (hnn : ∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i)
    (hsum : ∑ i : Fin n, Multiplicative.toAdd ν i = (d : ℤ)) :
    (∑ lam ∈ integralDetCoweights n d, ((HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
        ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1).filter fun z ↦
          HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν).card)
      = Nat.card 𝓀[F] ^
        (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (i < ·), (Multiplicative.toAdd ν i).toNat) := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]; let U := TauCeti.upperUnitriangularGroup (Fin n) F
  let U₀ := integralUpperUnitriangularSubgroup F n
  let Fset (lam : HeckeCosetModule.DominantCoweight n) := (HeckeCoset.smulOrbit K₀
    ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1).filter fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν
  have hdisj : Set.PairwiseDisjoint (integralDetCoweights n d : Set _) Fset := fun l₁ _ l₂ _ hne ↦
    Finset.disjoint_left.mpr fun z h₁ h₂ ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_cartanDoubleCosetSet hπ trivial trivial hne)
      ((mem_smulOrbit_one_iff π l₁ z).mp (Finset.mem_filter.mp h₁).1)
      ((mem_smulOrbit_one_iff π l₂ z).mp (Finset.mem_filter.mp h₂).1)
  rw [← Finset.card_biUnion hdisj]
  let S := (integralDetCoweights n d).biUnion Fset
  let m : Fin n → Fin n → ℕ := fun i _ ↦ (Multiplicative.toAdd ν i).toNat
  let T : Set (U ⧸ U₀) := {q | q.out ∈ rowMonotoneUnipotentSet π m}
  let ψ : U ⧸ U₀ → HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀ := Quotient.lift
    (fun u : U ↦ HeckeCoset.mk ⊥ K₀ ⟨(cartanDiag π ν : GL (Fin n) F) * u, Submonoid.mem_top _⟩)
    fun u₁ u₂ hu ↦ by
      have hu' : u₁⁻¹ * u₂ ∈ U₀ := QuotientGroup.eq.mp (Quotient.sound hu)
      rw [mem_integralUpperUnitriangularSubgroup_iff, Subgroup.coe_mul, Subgroup.coe_inv] at hu'
      rw [HeckeCoset.mk_bot_eq_mk_bot]
      change ((cartanDiag π ν : GL (Fin n) F) * (u₁ : GL (Fin n) F))⁻¹ *
        ((cartanDiag π ν : GL (Fin n) F) * (u₂ : GL (Fin n) F)) ∈ K₀
      rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hrm_mk (u : U) : (QuotientGroup.mk (s := U₀) u).out ∈ rowMonotoneUnipotentSet π m ↔
      u ∈ rowMonotoneUnipotentSet π m := by
    have hk := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s := U₀) u)).symm
    have h1 := cartanDiag_mul_upperUnitriangular_mem_integralDetSet_iff (d := d) hπ ν
      (QuotientGroup.mk (s := U₀) u).out
    have h2 := cartanDiag_mul_upperUnitriangular_mem_integralDetSet_iff (d := d) hπ ν u
    rw [show (cartanDiag π ν : GL (Fin n) F) * ((QuotientGroup.mk (s := U₀) u).out : GL (Fin n) F)
        = ((cartanDiag π ν : GL (Fin n) F) * u) *
          ((u⁻¹ * (QuotientGroup.mk (s := U₀) u).out : U) : GL (Fin n) F) by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, mul_inv_cancel_right],
      integralDetSet_mul_mem_iff_right ((mem_integralUpperUnitriangularSubgroup_iff _).mp hk)] at h1
    exact ⟨fun h ↦ (h2.mp (h1.mpr ⟨hnn, hsum, h⟩)).2.2,
      fun h ↦ (h1.mp (h2.mpr ⟨hnn, hsum, h⟩)).2.2⟩
  have hmem_S (z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀) : z ∈ S ↔
      (z.rep : GL (Fin n) F) ∈ integralDetSet F n d ∧
        HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν := by
    simp only [S, Finset.mem_biUnion, Fset, Finset.mem_filter,
      mem_integralDetSet_iff_exists_cartan hπ, K₀, mem_smulOrbit_one_iff]
    exact ⟨fun ⟨lam, hlam, h1, h2⟩ ↦ ⟨⟨lam, hlam, h1⟩, h2⟩,
      fun ⟨⟨lam, hlam, h1⟩, h2⟩ ↦ ⟨lam, hlam, h1, h2⟩⟩
  have hBij : Set.BijOn ψ T (S : Set _) := ⟨fun q hq ↦ by
    induction q using Quotient.inductionOn' with | h u =>
      rw [Finset.mem_coe, hmem_S]; exact ⟨(integralDetSet_rep_mk_bot_iff rfl).mpr
        ((cartanDiag_mul_upperUnitriangular_mem_integralDetSet_iff hπ ν u).mpr
          ⟨hnn, hsum, (hrm_mk u).mp hq⟩), iwasawaWeight_cartanDiag_mul hπ ν u⟩,
    fun q₁ _ q₂ _ hq ↦ by
      induction q₁ using Quotient.inductionOn' with | h u₁ =>
      induction q₂ using Quotient.inductionOn' with | h u₂ =>
        change HeckeCoset.mk ⊥ K₀ _ = HeckeCoset.mk ⊥ K₀ _ at hq
        rw [HeckeCoset.mk_bot_eq_mk_bot] at hq; apply QuotientGroup.eq.mpr
        rw [mem_integralUpperUnitriangularSubgroup_iff, Subgroup.coe_mul, Subgroup.coe_inv]
        change ((cartanDiag π ν : GL (Fin n) F) * (u₁ : GL (Fin n) F))⁻¹ *
          ((cartanDiag π ν : GL (Fin n) F) * (u₂ : GL (Fin n) F)) ∈ K₀ at hq
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hq,
    fun z hz ↦ by
      obtain ⟨hz_det, hz_wt⟩ := (hmem_S z).mp (Finset.mem_coe.mp hz)
      obtain ⟨u, hu_eq⟩ :=
        (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep
          hπ z _).mp rfl
      rw [hz_wt] at hu_eq; rw [integralDetSet_rep_mk_bot_iff hu_eq] at hz_det
      exact ⟨QuotientGroup.mk u, (hrm_mk u).mpr
        ((cartanDiag_mul_upperUnitriangular_mem_integralDetSet_iff hπ ν u).mp hz_det).2.2,
        hu_eq.symm⟩⟩
  rw [← Set.ncard_coe_finset, ← hBij.ncard_eq,
    card_upperUnitriangular_quot_rowMonotone hπ m (fun _ _ _ _ _ ↦ le_rfl)]

private lemma sqrt_natCard_sq :
    (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ 2 = (Nat.card 𝓀[F] : ℂ) := by
  have h := sqrt_natCard_residueField_pow_two_mul (F := F) 1; rwa [mul_one, pow_one] at h

/-- **Satake transform coefficient of `integralDetHecke` (`T_d`)**: the `ν`-coefficient of
`S(T_d)` is `(√q)^{d(n - 1)}` if `ν ≥ 0` and `∑ ν_i = d`, and `0` otherwise. -/
theorem satakeTransform_integralDetHecke_coeff {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ)) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (integralDetHecke F n ℂ π d)).coeff ν =
      if (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
          ∑ i : Fin n, Multiplicative.toAdd ν i = (d : ℤ)
      then (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (d * (n - 1)) else 0 := by
  classical
  rw [integralDetHecke_def, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [satakeTransform_single_coeff_eq, ← Finset.sum_mul, ← Nat.cast_sum]
  split_ifs with hcond
  · rw [card_integralDet_iwasawa_fiber hπ ν hcond.1 hcond.2, Nat.cast_pow, modularHalfChar_apply]
    have hne : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
    let e₁ := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (Multiplicative.toAdd ν i).toNat
    have h2e : ((2 * e₁ : ℕ) : ℤ) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (2 * Multiplicative.toAdd ν i) := by
      dsimp [e₁]; push_cast; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Int.toNat_of_nonneg (hcond.1 i) ▸ rfl
    rw [show (Nat.card 𝓀[F] : ℂ) ^ e₁ = (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ ((2 * e₁ : ℕ) : ℤ)
      by rw [zpow_natCast, pow_mul, sqrt_natCard_sq (F := F)], ← zpow_add₀ hne, h2e,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib, show (∑ i : Fin n,
        ((∑ j ∈ Finset.univ.filter (i < ·), 2 * Multiplicative.toAdd ν i) -
          ∑ j ∈ Finset.univ.filter (i < ·), (Multiplicative.toAdd ν i - Multiplicative.toAdd ν j)))
        = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          (Multiplicative.toAdd ν i + Multiplicative.toAdd ν j) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_lt_add_eq, hcond.2, mul_comm, ← Int.natCast_mul, zpow_natCast]
  · rw [Finset.sum_eq_zero (fun lam hlam ↦ Finset.card_eq_zero.mpr <|
      Finset.filter_eq_empty_iff.mpr fun z hz_orb hz_wt ↦ by
        obtain ⟨u, hu_eq⟩ :=
          (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep
            hπ z _).mp rfl
        rw [hz_wt] at hu_eq
        have hok := (cartanDiag_mul_upperUnitriangular_mem_integralDetSet_iff hπ ν u).mp
          ((integralDetSet_rep_mk_bot_iff hu_eq).mp ((mem_integralDetSet_iff_exists_cartan hπ _).mpr
            ⟨lam, hlam, (mem_smulOrbit_one_iff π lam z).mp hz_orb⟩))
        exact hcond ⟨hok.1, hok.2.1⟩), Nat.cast_zero, zero_mul]

private lemma laurentOfMvPoly_hsymm_coeff {n d : ℕ} (R : Type*) [CommSemiring R]
    (ν : Multiplicative (Fin n → ℤ)) :
    (laurentOfMvPoly n R (MvPolynomial.hsymm (Fin n) R d)).coeff ν =
      if (∀ i : Fin n, 0 ≤ Multiplicative.toAdd ν i) ∧
          ∑ i : Fin n, Multiplicative.toAdd ν i = (d : ℤ) then (1 : R) else 0 := by
  classical
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm (γ : Fin n → ℕ) :
      laurentOfMvPoly n R (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ γ i) =
        MonoidAlgebra.single (Multiplicative.ofAdd fun i ↦ (γ i : ℤ)) (1 : R) := by
    rw [map_prod]; simp_rw [map_pow, laurentOfMvPoly_X, MonoidAlgebra.single_pow, one_pow,
      MonoidAlgebra.prod_single, Finset.prod_const_one]
    congr 1; apply Multiplicative.toAdd.injective; ext j
    have h1 (c : Fin n) : Multiplicative.toAdd
        (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin n ↦ ℤ) c (1 : ℤ)) ^ γ c) j =
        if j = c then (γ c : ℤ) else 0 := by
      rw [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, Pi.single_apply]
      split_ifs <;> simp
    rw [toAdd_prod, Finset.sum_apply]; simp [h1]
  simp_rw [hterm, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hcond
  · let γ₀ : Fin n → ℕ := fun i ↦ (Multiplicative.toAdd ν i).toNat
    have hγ₀ : Multiplicative.ofAdd (fun i ↦ (γ₀ i : ℤ)) = ν :=
      Multiplicative.toAdd.injective (funext fun i ↦ Int.toNat_of_nonneg (hcond.1 i))
    have hsum_γ₀ : Finset.univ.sum γ₀ = d := Int.ofNat.inj <|
      (Nat.cast_sum Finset.univ γ₀).trans
        ((Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hcond.1 i)).trans hcond.2)
    rw [Finset.sum_eq_single γ₀ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (funext fun i ↦ Int.ofNat.inj <| by
          have hi := congrFun (congrArg Multiplicative.toAdd (h.trans hγ₀.symm)) i
          simpa only [toAdd_ofAdd, Int.ofNat_eq_natCast] using hi) hne)
      (fun hnot ↦ absurd (Finset.mem_piAntidiag.mpr ⟨hsum_γ₀, fun _ _ ↦ Finset.mem_univ _⟩)
        hnot), ite_eq_left_iff.mpr fun h ↦ absurd hγ₀ h]
  · refine Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨fun i ↦ ?_, ?_⟩ hcond
    · have hi := congrFun (congrArg Multiplicative.toAdd h) i
      simp only [toAdd_ofAdd] at hi; rw [← hi]; exact Int.natCast_nonneg _
    · rw [← h, toAdd_ofAdd, ← Nat.cast_sum, (Finset.mem_piAntidiag.mp hγ).1]

/-- **Explicit Satake transform of `T_d`**:
`S(T_d) = (√q)^{d(n - 1)} · laurentOfMvPoly n ℂ (MvPolynomial.hsymm (Fin n) ℂ d)`. -/
theorem satakeTransform_integralDetHecke {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (integralDetHecke F n ℂ π d) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (d * (n - 1))) •
        laurentOfMvPoly n ℂ (MvPolynomial.hsymm (Fin n) ℂ d) := by
  ext ν; rw [satakeTransform_integralDetHecke_coeff hπ ν, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, laurentOfMvPoly_hsymm_coeff]; split_ifs <;> simp

/-- **Symmetric-subalgebra identity for `S(T_d)`**:
`S(T_d) = (√q)^{d(n - 1)} • symmPolyToWInvariant n ℂ ⟨MvPolynomial.hsymm (Fin n) ℂ d, _⟩`. -/
theorem satakeTransform_integralDetHecke_eq_symmPoly {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (integralDetHecke F n ℂ π d) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (d * (n - 1))) •
        (symmPolyToWInvariant n ℂ ⟨MvPolynomial.hsymm (Fin n) ℂ d,
          MvPolynomial.hsymm_isSymmetric _ _ d⟩ :
            MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) := by
  rw [satakeTransform_integralDetHecke hπ, coe_symmPolyToWInvariant_apply]

/-- **`S_n`-invariance of `S(T_d)`**: `S(T_d) ∈ wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ`. -/
theorem satakeTransform_integralDetHecke_mem_wInvariantSubalgebra {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (integralDetHecke F n ℂ π d) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) := by
  rw [satakeTransform_integralDetHecke_eq_symmPoly hπ]
  exact (HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ _).smul_mem (Subtype.prop _) _

/-! ### 3. Tamagawa Zeta Series and Euler Factor Identity -/

variable (F) in
/-- The `d`-th Tamagawa zeta coefficient `λ_d(α)` evaluating `S(T_d)` at
`e^ν ↦ ∏_i α_i^{ν_i}`. -/
noncomputable def tamagawaZetaCoeff (n : ℕ) (π : Fˣ) (α : Fin n → ℂˣ) (d : ℕ) : ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
    { toFun := fun ν ↦ ∏ i : Fin n, (α i : ℂ) ^ Multiplicative.toAdd ν i
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (α _).ne_zero, Finset.prod_mul_distrib] }
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
      (integralDetHecke F n ℂ π d))

/-- Definitional unfolding of `tamagawaZetaCoeff`. -/
theorem tamagawaZetaCoeff_def (n : ℕ) (π : Fˣ) (α : Fin n → ℂˣ) (d : ℕ) :
    tamagawaZetaCoeff F n π α d =
      MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
        { toFun := fun ν ↦ ∏ i : Fin n, (α i : ℂ) ^ Multiplicative.toAdd ν i
          map_one' := by simp
          map_mul' := fun _ _ ↦ by
            simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (α _).ne_zero, Finset.prod_mul_distrib] }
        (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
          (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
          (integralDetHecke F n ℂ π d)) := by dsimp only [tamagawaZetaCoeff]

/-- At `d = 0`, `tamagawaZetaCoeff F n π α 0 = 1`. -/
@[simp]
theorem tamagawaZetaCoeff_zero (n : ℕ) (π : Fˣ) (α : Fin n → ℂˣ) :
    tamagawaZetaCoeff F n π α 0 = 1 := by
      rw [tamagawaZetaCoeff_def, integralDetHecke_zero, map_one, map_one]

/-- Expression of `tamagawaZetaCoeff` via `HeckeCosetModule.wOrbitAlgHom`. -/
theorem tamagawaZetaCoeff_eq_wOrbitAlgHom {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (d : ℕ) :
    tamagawaZetaCoeff F n π α d = (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (d * (n - 1)) *
      HeckeCosetModule.wOrbitAlgHom ℂ (W := Equiv.Perm (Fin n))
        { toFun := fun ν : Multiplicative (Fin n → ℤ) ↦ ∏ i : Fin n, α i ^ Multiplicative.toAdd ν i
          map_one' := by simp
          map_mul' := fun _ _ ↦ by
            simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib] }
        (symmPolyToWInvariant n ℂ
          ⟨MvPolynomial.hsymm (Fin n) ℂ d, MvPolynomial.hsymm_isSymmetric _ _ d⟩) := by
  have hhom : (Units.coeHom ℂ).comp
      { toFun := fun ν : Multiplicative (Fin n → ℤ) ↦ ∏ i : Fin n, α i ^ Multiplicative.toAdd ν i
        map_one' := by simp
        map_mul' := fun _ _ ↦ by
          simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib] } =
      { toFun := fun ν : Multiplicative (Fin n → ℤ) ↦
          ∏ i : Fin n, (α i : ℂ) ^ Multiplicative.toAdd ν i
        map_one' := by simp
        map_mul' := fun _ _ ↦ by
          simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (α _).ne_zero, Finset.prod_mul_distrib] } :=
    MonoidHom.ext fun ν ↦ by simp
  rw [tamagawaZetaCoeff_def, satakeTransform_integralDetHecke_eq_symmPoly hπ, map_smul,
    smul_eq_mul, HeckeCosetModule.wOrbitAlgHom_apply, hhom]

/-- **Explicit formula for `tamagawaZetaCoeff`**:
`tamagawaZetaCoeff F n π α d = (√q)^{d(n - 1)} h_d(α₀, ..., α_{n-1})`. -/
theorem tamagawaZetaCoeff_eq {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (α : Fin n → ℂˣ) (d : ℕ) :
    tamagawaZetaCoeff F n π α d = (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (d * (n - 1)) *
      MvPolynomial.eval (fun i ↦ (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d) := by
  rw [tamagawaZetaCoeff_def, satakeTransform_integralDetHecke hπ, map_smul, smul_eq_mul]
  have hcomp : (MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
      { toFun := fun ν ↦ ∏ i : Fin n, (α i : ℂ) ^ Multiplicative.toAdd ν i, map_one' := by simp,
        map_mul' := fun _ _ ↦ by
          simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (α _).ne_zero, Finset.prod_mul_distrib] }
      ).comp (laurentOfMvPoly n ℂ) = MvPolynomial.aeval (fun i ↦ (α i : ℂ)) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, laurentOfMvPoly_X, MvPolynomial.aeval_X,
      MonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, zpow_one]
  exact congrArg _ (congrArg (fun f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ ↦
    f (MvPolynomial.hsymm (Fin n) ℂ d)) hcomp)

private lemma aeval_hsymm_const_mul {n : ℕ} (c : ℂ) (α : Fin n → ℂˣ) (d : ℕ) :
    c ^ d * MvPolynomial.eval (fun i ↦ (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d) =
      MvPolynomial.aeval (fun i ↦ c * (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d) := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  simp only [map_prod, map_pow, MvPolynomial.eval_X, MvPolynomial.aeval_X, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [(Finset.mem_piAntidiag.mp hγ).1]

private lemma one_sub_C_mul_X_mul_mk_pow (x : ℂ) :
    (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.mk (fun d : ℕ ↦ x ^ d) = 1 := by
  ext d; cases d <;> simp [sub_mul, mul_assoc, pow_succ']

/-- **Formal Tamagawa Euler factor identity** in `PowerSeries ℂ`:
`(∏ i, (1 - (√q)^{n - 1} α_i X)) * ∑_d λ_d(α) X^d = 1`. -/
theorem tamagawaEulerFactor_powerSeries_mul_eq_one {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) :
    (∏ i : Fin n, (1 - PowerSeries.C ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) *
        (α i : ℂ)) * PowerSeries.X)) * PowerSeries.mk (tamagawaZetaCoeff F n π α) = 1 := by
  let c : ℂ := (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1)
  have hmk : PowerSeries.mk (tamagawaZetaCoeff F n π α) = PowerSeries.mk (fun d ↦
      MvPolynomial.aeval (fun i ↦ c * (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d)) := by
    ext d; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, tamagawaZetaCoeff_eq hπ α d,
      ← aeval_hsymm_const_mul c α d, ← pow_mul, mul_comm (n - 1) d]
  rw [hmk, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ one_sub_C_mul_X_mul_mk_pow (c * (α i : ℂ))

private lemma summable_and_tsum_prod_mk_pow {n : ℕ} (z : Fin n → ℂ) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, ‖z i‖ < 1) :
    Summable (fun d : ℕ ↦ ‖PowerSeries.coeff d (∏ i ∈ s, PowerSeries.mk (fun m : ℕ ↦ z i ^ m))‖) ∧
      (∑' d : ℕ, PowerSeries.coeff d (∏ i ∈ s, PowerSeries.mk (fun m : ℕ ↦ z i ^ m))) =
        ∏ i ∈ s, (1 - z i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun d ↦ by split_ifs <;> simp, tsum_ite_eq 0 1⟩
  | @insert a s ha ih =>
    obtain ⟨ih_sum, ih_tsum⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    have ha_lt : ‖z a‖ < 1 := hs a (Finset.mem_insert_self a s)
    have ha_norm : Summable fun m : ℕ ↦ ‖z a ^ m‖ := summable_norm_geometric_of_norm_lt_one ha_lt
    let g : ℕ → ℂ := fun m ↦ PowerSeries.coeff m (∏ i ∈ s, PowerSeries.mk (fun k ↦ z i ^ k))
    have hcoeff (d : ℕ) : PowerSeries.coeff d (∏ i ∈ insert a s,
        PowerSeries.mk (fun m : ℕ ↦ z i ^ m)) = ∑ kl ∈ Finset.antidiagonal d,
        (z a ^ kl.1) * g kl.2 := by
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [PowerSeries.coeff_mk]
    simp_rw [hcoeff]
    have hg_sum : Summable (fun m ↦ ‖g m‖) := ih_sum
    have hg_tsum : ∑' m, g m = ∏ i ∈ s, (1 - z i)⁻¹ := ih_tsum
    refine ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun m ↦ z a ^ m) (g := g)
        ha_norm hg_sum, ?_⟩
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hg_sum,
      tsum_geometric_of_norm_lt_one ha_lt, hg_tsum, Finset.prod_insert ha]

private lemma tamagawaZetaCoeff_mul_cpow_eq {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ) (d : ℕ) :
    tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s) = PowerSeries.coeff d
      (∏ i : Fin n, PowerSeries.mk (fun m : ℕ ↦ ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) *
        (α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ m)) := by
  let q : ℂ := (Nat.card 𝓀[F] : ℂ)
  let c : ℂ := (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * q ^ (-s)
  have hcp : q ^ (-(d : ℂ) * s) = (q ^ (-s)) ^ d := by
    rw [show -(d : ℂ) * s = (d : ℂ) * (-s) by ring, Complex.cpow_nat_mul]
  have hmul_c : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (d * (n - 1)) *
      MvPolynomial.eval (fun i ↦ (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d) * (q ^ (-s)) ^ d =
      c ^ d * MvPolynomial.eval (fun i ↦ (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d) := by
    dsimp [c]; rw [mul_pow, ← pow_mul, mul_comm (n - 1) d]; ring
  have hps := congrArg (PowerSeries.coeff d)
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (fun i ↦ c * (α i : ℂ)))
  rw [PowerSeries.coeff_mk] at hps
  rw [tamagawaZetaCoeff_eq hπ α d, hcp, hmul_c, aeval_hsymm_const_mul c α d, hps]
  exact congrArg (PowerSeries.coeff d) (Finset.prod_congr rfl fun i _ ↦
    congrArg PowerSeries.mk (funext fun m ↦ congrArg (· ^ m) (by dsimp [c, q]; ring)))

/-- **Absolute summability** of the Tamagawa zeta series when every factor has norm `< 1`. -/
theorem tamagawaEulerFactor_summable {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin n, ‖(Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ) *
      (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    Summable (fun d : ℕ ↦ tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) := by
  simp_rw [tamagawaZetaCoeff_mul_cpow_eq hπ α s]
  exact (summable_and_tsum_prod_mk_pow _ Finset.univ (fun i _ ↦ hs i)).1.of_norm

/-- **Analytic Tamagawa Euler factor identity**:
`∑' d, λ_d(α) q^{-ds} = ∏ i, (1 - q^{(n - 1)/2} α_i q^{-s})⁻¹`. -/
theorem tamagawaEulerFactor_tsum_eq {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin n, ‖(Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ) *
      (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      ∏ i : Fin n, (1 - (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ) *
        (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  simp_rw [tamagawaZetaCoeff_mul_cpow_eq hπ α s]
  exact (summable_and_tsum_prod_mk_pow _ Finset.univ (fun i _ ↦ hs i)).2

/-- **Determinant inverse form of the Tamagawa Euler factor**:
`∑' d, λ_d(α) q^{-ds} = det(I_n - q^{-s} diag(q^{(n-1)/2} α_i))⁻¹`. -/
theorem tamagawaEulerFactor_tsum_eq_det_inv {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin n, ‖(Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ) *
      (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      (Matrix.det (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s) • Matrix.diagonal (fun i : Fin n ↦
        (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ))))⁻¹ := by
  rw [tamagawaEulerFactor_tsum_eq hπ α s hs, show (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s) •
      Matrix.diagonal (fun i : Fin n ↦ (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) *
        (α i : ℂ))) = Matrix.diagonal (fun i : Fin n ↦ 1 - (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^
      (n - 1) * (α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) by
    ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> [ring; simp],
    Matrix.det_diagonal, Finset.prod_inv_distrib]

private lemma cpow_neg_half_eq_sqrt_zpow (d k : ℕ) :
    (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * (k : ℂ) / 2)) =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-(d * k : ℤ)) := by
  let q : ℝ := Nat.card 𝓀[F]
  have hq_nn : 0 ≤ q := Nat.cast_nonneg _
  have hsr_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  have hcp : (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * (k : ℂ) / 2)) =
      ((q ^ (-((d * k : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (Nat.card 𝓀[F] : ℂ) = (q : ℂ) by rfl,
      show -((d : ℂ) * (k : ℂ) / 2) = ((-((d * k : ℕ) : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hq_nn]
  have hrp : q ^ (-((d * k : ℕ) : ℝ) / 2) = (Real.sqrt q) ^ (-(d * k : ℤ)) := by
    calc q ^ (-((d * k : ℕ) : ℝ) / 2)
        = (Real.sqrt q ^ (2 : ℝ)) ^ (-((d * k : ℕ) : ℝ) / 2) := by
          rw [Real.rpow_two, Real.sq_sqrt hq_nn]
      _ = Real.sqrt q ^ (2 * (-((d * k : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_mul hsr_pos.le]
      _ = Real.sqrt q ^ ((-(d * k : ℤ) : ℤ) : ℝ) := by congr 1; push_cast; ring
      _ = (Real.sqrt q) ^ (-(d * k : ℤ)) := Real.rpow_intCast _ _
  rw [hcp, hrp, Complex.ofReal_zpow]

/-- Normalized Tamagawa coefficient identity `q^{-d(n-1)/2} S(T_d)(α) = h_d(α)`. -/
theorem normalizedTamagawaZetaCoeff_eq {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (d : ℕ) :
    (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) * tamagawaZetaCoeff F n π α d =
      MvPolynomial.eval (fun i ↦ (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d) := by
  have hne : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [cpow_neg_half_eq_sqrt_zpow, tamagawaZetaCoeff_eq hπ α d, ← mul_assoc,
    ← zpow_natCast _ (d * (n - 1)), ← zpow_add₀ hne, Nat.cast_mul, neg_add_cancel, zpow_zero,
    one_mul]

/-- **Normalized formal Tamagawa Euler factor identity** in `PowerSeries ℂ`:
`(∏ i, (1 - α_i X)) * ∑_d q^{-d(n-1)/2} S(T_d)(α) X^d = 1`. -/
theorem normalizedTamagawaEulerFactor_powerSeries_mul_eq_one {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) :
    (∏ i : Fin n, (1 - PowerSeries.C (α i : ℂ) * PowerSeries.X)) *
        PowerSeries.mk (fun d : ℕ ↦
          (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) *
            tamagawaZetaCoeff F n π α d) = 1 := by
  have hmk : PowerSeries.mk (fun d : ℕ ↦
        (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) *
          tamagawaZetaCoeff F n π α d) =
      PowerSeries.mk (fun d ↦
        MvPolynomial.aeval (fun i ↦ (α i : ℂ)) (MvPolynomial.hsymm (Fin n) ℂ d)) := by
    ext d; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, normalizedTamagawaZetaCoeff_eq hπ α d]
    rfl
  rw [hmk, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ one_sub_C_mul_X_mul_mk_pow (α i : ℂ)

private lemma normalizedTamagawaZetaCoeff_mul_cpow_eq {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ) (d : ℕ) :
    (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) *
        tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s) =
      PowerSeries.coeff d (∏ i : Fin n,
        PowerSeries.mk (fun m : ℕ ↦ ((α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ m)) := by
  let q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hcp : q ^ (-(d : ℂ) * s) = (q ^ (-s)) ^ d := by
    rw [show -(d : ℂ) * s = (d : ℂ) * (-s) by ring, Complex.cpow_nat_mul]
  have hps := congrArg (PowerSeries.coeff d)
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (fun i ↦ q ^ (-s) * (α i : ℂ)))
  rw [PowerSeries.coeff_mk] at hps
  rw [normalizedTamagawaZetaCoeff_eq hπ α d, mul_comm _ (q ^ (-(d : ℂ) * s)), hcp,
    aeval_hsymm_const_mul (q ^ (-s)) α d, hps]
  exact congrArg (PowerSeries.coeff d) (Finset.prod_congr rfl fun i _ ↦
    congrArg PowerSeries.mk (funext fun m ↦ congrArg (· ^ m) (by ring)))

/-- **Normalized analytic Tamagawa Euler factor identity**:
`∑' d, q^{-d(n-1)/2} S(T_d)(α) q^{-ds} = ∏ i, (1 - α_i q^{-s})⁻¹`. -/
theorem normalizedTamagawaEulerFactor_tsum_eq {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin n, ‖(α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) *
        tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      ∏ i : Fin n, (1 - (α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  simp_rw [normalizedTamagawaZetaCoeff_mul_cpow_eq hπ α s]
  exact (summable_and_tsum_prod_mk_pow _ Finset.univ (fun i _ ↦ hs i)).2

/-- **Normalized determinant inverse form of the Tamagawa Euler factor**:
`∑' d, q^{-d(n-1)/2} S(T_d)(α) q^{-ds} = det(I_n - q^{-s} diag(α))⁻¹`. -/
theorem normalizedTamagawaEulerFactor_tsum_eq_det_inv {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin n, ‖(α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) *
        tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      (Matrix.det (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s) •
        Matrix.diagonal (fun i : Fin n ↦ (α i : ℂ))))⁻¹ := by
  rw [normalizedTamagawaEulerFactor_tsum_eq hπ α s hs, show (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s) •
      Matrix.diagonal (fun i : Fin n ↦ (α i : ℂ))) = Matrix.diagonal (fun i : Fin n ↦
        1 - (α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) by
    ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> [ring; simp],
    Matrix.det_diagonal, Finset.prod_inv_distrib]

/-! ### 4. Exact Rationality Checks at `n = 1, 2, 3` and `ℚ_[2]` Witness -/

/-- **Rank-one rationality check**: `∑' d, λ_d(α) q^{-ds} = (1 - α₀ q^{-s})⁻¹`. -/
theorem tamagawaEulerFactor_fin_one {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (α : Fin 1 → ℂˣ) (s : ℂ) (hs : ‖(α 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, tamagawaZetaCoeff F 1 π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      (1 - (α 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  rw [tamagawaEulerFactor_tsum_eq hπ α s fun i ↦ by
    rw [Fin.fin_one_eq_zero i]; simp only [Nat.sub_self, pow_zero, one_mul]; exact hs,
    Fin.prod_univ_one]; simp only [Nat.sub_self, pow_zero, one_mul]

/-- **Rank-two rationality check**:
`∑' d, λ_d(α) q^{-ds} = (1 - √q (α₀ + α₁) q^{-s} + q α₀ α₁ q^{-2s})⁻¹`. -/
theorem tamagawaEulerFactor_fin_two {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (α : Fin 2 → ℂˣ) (s : ℂ) (hs : ∀ i : Fin 2,
      ‖(Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) * (α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, tamagawaZetaCoeff F 2 π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      (1 - (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ)) *
          (Nat.card 𝓀[F] : ℂ) ^ (-s) + (Nat.card 𝓀[F] : ℂ) * (α 0 : ℂ) * (α 1 : ℂ) *
          (Nat.card 𝓀[F] : ℂ) ^ (-(2 : ℂ) * s))⁻¹ := by
  rw [tamagawaEulerFactor_tsum_eq hπ α s fun i ↦ by
      simp only [Nat.reduceSub, pow_one]; exact hs i, Fin.prod_univ_two, ← mul_inv]
  have hq2 : (Nat.card 𝓀[F] : ℂ) ^ (-s) * (Nat.card 𝓀[F] : ℂ) ^ (-s) =
      (Nat.card 𝓀[F] : ℂ) ^ (-(2 : ℂ) * s) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; congr 1; ring
  congr 1; simp only [Nat.reduceSub, pow_one]
  rw [show (1 - (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) * (α 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) *
        (1 - (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) * (α 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) =
      1 - (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) * ((α 0 : ℂ) + (α 1 : ℂ)) *
        (Nat.card 𝓀[F] : ℂ) ^ (-s) + (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ 2 * (α 0 : ℂ) *
        (α 1 : ℂ) * ((Nat.card 𝓀[F] : ℂ) ^ (-s) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) by ring,
    sqrt_natCard_sq (F := F), hq2]

/-- **Rank-three rationality check**:
`∑' d, λ_d(α) q^{-ds} = ((1 - q α₀ q^{-s})(1 - q α₁ q^{-s})(1 - q α₂ q^{-s}))⁻¹`. -/
theorem tamagawaEulerFactor_fin_three {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (α : Fin 3 → ℂˣ) (s : ℂ) (hs : ∀ i : Fin 3,
      ‖(Nat.card 𝓀[F] : ℂ) * (α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, tamagawaZetaCoeff F 3 π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      ((1 - (Nat.card 𝓀[F] : ℂ) * (α 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) *
        (1 - (Nat.card 𝓀[F] : ℂ) * (α 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) *
        (1 - (Nat.card 𝓀[F] : ℂ) * (α 2 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)))⁻¹ := by
  rw [tamagawaEulerFactor_tsum_eq hπ α s fun i ↦ by
      simp only [Nat.reduceSub, sqrt_natCard_sq (F := F)]; exact hs i,
    Fin.prod_univ_three, ← mul_inv, ← mul_inv]; simp only [Nat.reduceSub, sqrt_natCard_sq (F := F)]

/-- **Normalized rank-two rationality check**:
`∑' d, q^{-d/2} S(T_d)(α) q^{-ds} = ((1 - α₀ q^{-s})(1 - α₁ q^{-s}))⁻¹`. -/
theorem normalizedTamagawaEulerFactor_fin_two {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (α : Fin 2 → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin 2, ‖(α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((2 - 1 : ℕ) : ℂ) / 2)) *
        tamagawaZetaCoeff F 2 π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      ((1 - (α 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) *
        (1 - (α 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)))⁻¹ := by
  rw [normalizedTamagawaEulerFactor_tsum_eq hπ α s hs, Fin.prod_univ_two, ← mul_inv]

/-- **Normalized rank-three rationality check**:
`∑' d, q^{-d} S(T_d)(α) q^{-ds} = ((1 - α₀ q^{-s})(1 - α₁ q^{-s})(1 - α₂ q^{-s}))⁻¹`. -/
theorem normalizedTamagawaEulerFactor_fin_three {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (α : Fin 3 → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin 3, ‖(α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((3 - 1 : ℕ) : ℂ) / 2)) *
        tamagawaZetaCoeff F 3 π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      ((1 - (α 0 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) *
        (1 - (α 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) *
        (1 - (α 2 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)))⁻¹ := by
  rw [normalizedTamagawaEulerFactor_tsum_eq hπ α s hs, Fin.prod_univ_three, ← mul_inv, ← mul_inv]

end LocalField

/-- **Concrete `ℚ_[2]` non-degenerate witness**: over `F = ℚ_[2]` with uniformizer `π₂ = 2` and
`α = (1, 2, 3)` at `s = 4`, verifies `T_0 = 1`, `T_1 ≠ 0`, `S(T_1) ∈ ℂ[ℤ^3]^{S_3}`,
`λ_1(α) = 12`, the formal power series identity, and `∑' d, λ_d(α) 2^{-4d} = 256 / 105`, as well
as a normalized `n = 3` Euler factor check. -/
private theorem exists_tamagawaZeta_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let α : Fin 3 → ℂˣ := ![1, Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num)]
    integralDetHecke ℚ_[2] 3 ℂ π₂ 0 = 1 ∧ integralDetHecke ℚ_[2] 3 ℂ π₂ 1 ≠ 0 ∧
      HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
          (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3)
          (integralDetHecke ℚ_[2] 3 ℂ π₂ 1) ∈
        HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
          (Multiplicative (Fin 3 → ℤ)) ∧
      tamagawaZetaCoeff ℚ_[2] 3 π₂ α 1 = 12 ∧
      (∏ i : Fin 3,
        (1 - PowerSeries.C ((Real.sqrt (Nat.card 𝓀[ℚ_[2]] : ℝ) : ℂ) ^ (3 - 1) * (α i : ℂ)) *
          PowerSeries.X)) * PowerSeries.mk (tamagawaZetaCoeff ℚ_[2] 3 π₂ α) = 1 ∧
      (∑' d : ℕ, tamagawaZetaCoeff ℚ_[2] 3 π₂ α d * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) =
        (256 / 105 : ℂ) ∧
      (∑' d : ℕ, (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-((d : ℂ) * ((3 - 1 : ℕ) : ℂ) / 2)) *
        tamagawaZetaCoeff ℚ_[2] 3 π₂ α d * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) =
        (2048 / 1365 : ℂ) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let α : Fin 3 → ℂˣ := ![1, Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num)]
  have hcard : Nat.card 𝓀[ℚ_[2]] = 2 := _root_.Padic.natCard_residueField 2
  have hsq2 : (Real.sqrt (Nat.card 𝓀[ℚ_[2]] : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    rw [sqrt_natCard_sq (F := ℚ_[2]), hcard]; norm_num
  have hT1_ne : integralDetHecke ℚ_[2] 3 ℂ π₂ 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f ↦ (HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3) f).coeff
      (minusculeDominantCoweight 3 1).val) h0
    rw [map_zero, MonoidAlgebra.coeff_zero, satakeTransform_integralDetHecke_coeff hπ₂,
      ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨fun i ↦ by
        rw [minusculeDominantCoweight_apply]; split_ifs <;> decide,
        sum_minusculeDominantCoweight (by decide)⟩ hnot,
      show 1 * (3 - 1) = 2 by decide, hsq2] at hc; norm_num at hc
  have hcoeff1 : tamagawaZetaCoeff ℚ_[2] 3 π₂ α 1 = 12 := by
    rw [tamagawaZetaCoeff_eq hπ₂ α 1, show 1 * (3 - 1) = 2 by decide, hsq2,
      MvPolynomial.hsymm_one, map_sum, Fin.sum_univ_three]
    simp only [MvPolynomial.eval_X]; norm_num [α]
  have hpow2 : (2 : ℂ) ^ (-(4 : ℂ)) = (1 / 16 : ℂ) := by
    rw [show -(4 : ℂ) = ((-4 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; norm_num
  have hs : ∀ i : Fin 3, ‖(Nat.card 𝓀[ℚ_[2]] : ℂ) * (α i : ℂ) *
      (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(4 : ℂ))‖ < 1 := fun i ↦ by
    rw [hcard, show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; fin_cases i <;> norm_num [α]
  have hs_n : ∀ i : Fin 3, ‖(α i : ℂ) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(4 : ℂ))‖ < 1 := fun i ↦ by
    rw [hcard, show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; fin_cases i <;> norm_num [α]
  refine ⟨integralDetHecke_zero 3 ℂ π₂, hT1_ne,
    satakeTransform_integralDetHecke_mem_wInvariantSubalgebra hπ₂, hcoeff1,
    tamagawaEulerFactor_powerSeries_mul_eq_one hπ₂ α, ?_, ?_⟩
  · rw [tamagawaEulerFactor_fin_three hπ₂ α 4 hs, hcard,
      show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; norm_num [α]
  · rw [normalizedTamagawaEulerFactor_fin_three hπ₂ α 4 hs_n, hcard,
      show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; norm_num [α]

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
