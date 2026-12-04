/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import PaperLib.Algebra.Lie.KostantSlice.StationaryDS

/-!
# Universal Differential Polynomials, Zero-Curvature Holomorphicity, and the Fuchsian Model

This file completes the differential Drinfeld--Sokolov theory on the Kostant slice:

1. **Universal differential polynomials (`\label{thm:kostant-diff-ds}(2)`)**: over the jet
   polynomial algebra `MvPolynomial (ι × ℕ) K` with jet weight `jetWeight (i, k) = k + 1` and shift
   derivation `jetDeriv (X (i, k)) = X (i, k + 1)`, we construct universal weighted-homogeneous
   differential polynomials `diffDSPoly` of weight `e_a + 1` depending only on jet orders `k ≤ e_a`
   such that for every commutative `K`-algebra `A`, derivation `D₁`, and Cartan potential
   `q_H = -∑ i, q_i ⊗ h_i`, the `a`-th Kostant slice coordinate of `diffDSSlice A D₁ q_H` equals
   `aeval (fun p ↦ (D₁^[p.2]) (q p.1)) (b.diffDSPoly a)`.
2. **Zero-curvature holomorphicity criterion (`\label{thm:kostant-diff-ds}(3)`)**: if `D₁, D₂` are
   commuting `K`-linear derivations on `A` and `D₁ E_+ - D₂ q_H + ⁅1 ⊗ F_pr + q_H, E_+⁆ = 0` for
   some `E_+ ∈ n⁺_A`, then `derivTensor A D₂ (b.diffDSSlice A D₁ q_H) = 0` (and
   `D₂ (b.kostantSliceCoordA A a (b.diffDSSlice A D₁ q_H)) = 0` for every `a : ι`).
3. **Fuchsian model on Laurent polynomials (`\label{thm:kostant-fuchsian-model}`)**: over
   `LaurentPolynomial K` with `∂_z (C c * T n) = C (n * c) * T (n - 1)`, the differential DS
   solution for `q_H = -T (-1) ⊗ x` (`x ∈ H`) has gauge `∑_{m=1}^M T (-m) ⊗ (X_0(x))_m` and slice
   `∑_a (C (c_a(x)) * T (-(e_a + 1))) ⊗ s_a`, and evaluating `diffDSPoly a` on `∂_z^k (x_i z⁻¹)`
   yields `c_a(x) z^{-(e_a + 1)}`.
-/

public section

open LieAlgebra MvPolynomial
open scoped TensorProduct LaurentPolynomial

namespace LieAlgebra.Basis

variable {K : Type*} {L : Type*} {ι : Type*}
  [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
  (b : LieAlgebra.Basis ι H)

/-! ### Section 1: Universal weighted-homogeneous differential polynomials -/

section UniversalJet

/-- Weight assignment `wt(u_{i, k}) = k + 1` on jet variables `ι × ℕ`. -/
def jetWeight : ι × ℕ → ℕ := fun p ↦ p.2 + 1

omit [Fintype ι] in
@[simp]
theorem jetWeight_apply (i : ι) (k : ℕ) : jetWeight (i, k) = k + 1 := by
  rw [jetWeight]

/-- Universal shift derivation `∂(X (i, k)) = X (i, k + 1)` on `MvPolynomial (σ × ℕ) R`. -/
noncomputable def jetDeriv (R σ : Type*) [CommSemiring R] :
    Derivation R (MvPolynomial (σ × ℕ) R) (MvPolynomial (σ × ℕ) R) :=
  MvPolynomial.mkDerivation R fun p ↦ MvPolynomial.X (p.1, p.2 + 1)

@[simp]
theorem jetDeriv_X (R σ : Type*) [CommSemiring R] (i : σ) (k : ℕ) :
    jetDeriv R σ (MvPolynomial.X (i, k)) = MvPolynomial.X (i, k + 1) :=
  MvPolynomial.mkDerivationₗ_X _ (i, k)

/-- Universal Cartan potential `-∑ i, X (i, 0) ⊗ₜ h_i` in `MvPolynomial (ι × ℕ) K ⊗[K] L`. -/
noncomputable def univJetPotential : MvPolynomial (ι × ℕ) K ⊗[K] L :=
  -∑ i : ι, (MvPolynomial.X (i, 0) : MvPolynomial (ι × ℕ) K) ⊗ₜ[K] b.h i

/-- Universal differential polynomial `𝒫_a ∈ K[u_{i, k}]` realizing the `a`-th Kostant slice
coordinate under differential Drinfeld--Sokolov reduction (`\label{thm:kostant-diff-ds}(2)`). -/
noncomputable def diffDSPoly (a : ι) : MvPolynomial (ι × ℕ) K :=
  b.kostantSliceCoordA (MvPolynomial (ι × ℕ) K) a
    (b.diffDSSlice (MvPolynomial (ι × ℕ) K) (jetDeriv K ι) b.univJetPotential)

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private noncomputable def jetHomogSubmodule (w ord : ℕ) :
    Submodule K (MvPolynomial (ι × ℕ) K ⊗[K] L) :=
  Submodule.span K {z | ∃ (p : MvPolynomial (ι × ℕ) K) (u : L),
    p.IsWeightedHomogeneous jetWeight w ∧ (∀ v ∈ p.vars, v.2 ≤ ord) ∧ z = p ⊗ₜ[K] u}

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem tmul_mem_jetHomogSubmodule {p : MvPolynomial (ι × ℕ) K} {w ord : ℕ}
    (hw : p.IsWeightedHomogeneous jetWeight w) (hord : ∀ v ∈ p.vars, v.2 ≤ ord) (u : L) :
    p ⊗ₜ[K] u ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) w ord :=
  Submodule.subset_span ⟨p, u, hw, hord, rfl⟩

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem jetHomogSubmodule_mono_ord {w ord₁ ord₂ : ℕ} (hle : ord₁ ≤ ord₂) :
    jetHomogSubmodule (K := K) (L := L) (ι := ι) w ord₁ ≤
      jetHomogSubmodule (K := K) (L := L) (ι := ι) w ord₂ := by
  refine Submodule.span_mono fun z ⟨p, u, hw, hord, hz⟩ ↦ ?_
  exact ⟨p, u, hw, fun v hv ↦ (hord v hv).trans hle, hz⟩

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem map_baseChange_mem_jetHomogSubmodule (f : L →ₗ[K] L) {w ord : ℕ}
    {Z : MvPolynomial (ι × ℕ) K ⊗[K] L}
    (hZ : Z ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) w ord) :
    f.baseChange (MvPolynomial (ι × ℕ) K) Z ∈
      jetHomogSubmodule (K := K) (L := L) (ι := ι) w ord := by
  induction hZ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, u, hw, hord, rfl⟩ := hz
    rw [LinearMap.baseChange_tmul]
    exact tmul_mem_jetHomogSubmodule hw hord (f u)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c z _ h1 =>
    rw [← algebraMap_smul (MvPolynomial (ι × ℕ) K) c, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ c h1

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem lie_mem_jetHomogSubmodule {w₁ w₂ ord₁ ord₂ : ℕ}
    {U V : MvPolynomial (ι × ℕ) K ⊗[K] L}
    (hU : U ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) w₁ ord₁)
    (hV : V ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) w₂ ord₂) :
    ⁅U, V⁆ ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) (w₁ + w₂) (max ord₁ ord₂) := by
  classical
  let P : MvPolynomial (ι × ℕ) K ⊗[K] L → Prop := fun X ↦
    ⁅X, V⁆ ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) (w₁ + w₂) (max ord₁ ord₂)
  refine Submodule.span_induction (p := fun X _ ↦ P X) ?_ ?_ ?_ ?_ hU
  · rintro _ ⟨p, x, hpw, hpord, rfl⟩
    dsimp only [P]
    let Q : MvPolynomial (ι × ℕ) K ⊗[K] L → Prop := fun Y ↦
      ⁅p ⊗ₜ[K] x, Y⁆ ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) (w₁ + w₂) (max ord₁ ord₂)
    refine Submodule.span_induction (p := fun Y _ ↦ Q Y) ?_ ?_ ?_ ?_ hV
    · rintro _ ⟨q, y, hqw, hqord, rfl⟩
      dsimp only [Q]
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      refine tmul_mem_jetHomogSubmodule (hpw.mul hqw) (fun z hz ↦ ?_) ⁅x, y⁆
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul p q hz) with hzp | hzq
      · exact (hpord z hzp).trans (le_max_left _ _)
      · exact (hqord z hzq).trans (le_max_right _ _)
    · dsimp only [Q]; rw [lie_zero]; exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ h1 h2; dsimp only [Q] at h1 h2 ⊢
      rw [lie_add]; exact Submodule.add_mem _ h1 h2
    · intro c y _ h1; dsimp only [Q] at h1 ⊢; rw [lie_smul]; exact Submodule.smul_mem _ c h1
  · dsimp only [P]; rw [zero_lie]; exact Submodule.zero_mem _
  · intro x₁ x₂ _ _ h1 h2; dsimp only [P] at h1 h2 ⊢; rw [add_lie]; exact Submodule.add_mem _ h1 h2
  · intro c x _ h1; dsimp only [P] at h1 ⊢; rw [smul_lie]; exact Submodule.smul_mem _ c h1

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem jetDeriv_monomial_homog_and_vars (d : (ι × ℕ) →₀ ℕ) (r : K) {w ord : ℕ}
    (hw : Finsupp.weight jetWeight d = w) (hord : ∀ v ∈ d.support, v.2 ≤ ord) :
    (jetDeriv K ι (monomial d r)).IsWeightedHomogeneous jetWeight (w + 1) ∧
      ∀ v ∈ (jetDeriv K ι (monomial d r)).vars, v.2 ≤ ord + 1 := by
  classical
  change (MvPolynomial.mkDerivationₗ K (fun p : ι × ℕ ↦ X (p.1, p.2 + 1))
      (monomial d r)).IsWeightedHomogeneous jetWeight (w + 1) ∧
    ∀ v ∈ (MvPolynomial.mkDerivationₗ K (fun p : ι × ℕ ↦ X (p.1, p.2 + 1)) (monomial d r)).vars,
      v.2 ≤ ord + 1
  rw [MvPolynomial.mkDerivationₗ_monomial, Finsupp.sum]
  have h1 : ∀ p ∈ d.support,
      ((monomial (d - Finsupp.single p 1) (d p : K) : MvPolynomial (ι × ℕ) K) •
        (X (p.1, p.2 + 1) : MvPolynomial (ι × ℕ) K)).IsWeightedHomogeneous jetWeight (w + 1) ∧
      ∀ v ∈ ((monomial (d - Finsupp.single p 1) (d p : K) : MvPolynomial (ι × ℕ) K) •
        (X (p.1, p.2 + 1) : MvPolynomial (ι × ℕ) K)).vars, v.2 ≤ ord + 1 := by
    intro p hp
    have hdp : 1 ≤ d p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hsub_add : d - Finsupp.single p 1 + Finsupp.single p 1 = d := by
      ext q; by_cases hqp : q = p
      · subst hqp; simp [Nat.sub_add_cancel hdp]
      · simp [hqp]
    have hw_sub := congrArg (Finsupp.weight (jetWeight (ι := ι))) hsub_add
    rw [map_add, Finsupp.weight_single, one_smul, hw] at hw_sub
    have hprod : ((monomial (d - Finsupp.single p 1) (d p : K) : MvPolynomial (ι × ℕ) K) •
        (X (p.1, p.2 + 1) : MvPolynomial (ι × ℕ) K)) =
        monomial (d - Finsupp.single p 1 + Finsupp.single (p.1, p.2 + 1) 1) (d p : K) := by
      rw [smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hprod]
    have hw_new : Finsupp.weight jetWeight
        (d - Finsupp.single p 1 + Finsupp.single (p.1, p.2 + 1) 1) = w + 1 := by
      rw [map_add, Finsupp.weight_single, one_nsmul, jetWeight_apply]
      rw [show jetWeight p = p.2 + 1 from jetWeight_apply p.1 p.2] at hw_sub; omega
    refine ⟨MvPolynomial.isWeightedHomogeneous_monomial jetWeight _ _ hw_new, fun v hv ↦ ?_⟩
    have hv_supp : v ∈ (d - Finsupp.single p 1 + Finsupp.single (p.1, p.2 + 1) 1).support := by
      obtain ⟨e, he, hve⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
      split_ifs at he with hed
      · subst hed; exact hve
      · exact absurd rfl he
    rcases Finset.mem_union.mp (Finsupp.support_add hv_supp) with hvd | hvs
    · have hvd' : v ∈ d.support := by
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hvd
        exact Finsupp.mem_support_iff.mpr (by omega)
      exact (hord v hvd').trans (Nat.le_succ ord)
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hvs)]
      exact Nat.succ_le_succ (hord p hp)
  have hsum_homog := (MvPolynomial.weightedHomogeneousSubmodule K jetWeight (w + 1)).sum_mem
    fun p hp ↦ (h1 p hp).1
  refine ⟨(MvPolynomial.weightedHomogeneousSubmodule K jetWeight (w + 1)).smul_mem r hsum_homog,
    fun v hv ↦ ?_⟩
  rw [← MvPolynomial.C_mul'] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hvc | hvs
  · simp [MvPolynomial.vars_C] at hvc
  · obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvs)
    exact (h1 p hp).2 v hvp

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype ι] in
private theorem derivTensor_jetDeriv_mem_jetHomogSubmodule {w ord : ℕ}
    {Z : MvPolynomial (ι × ℕ) K ⊗[K] L}
    (hZ : Z ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) w ord) :
    derivTensor (L := L) (MvPolynomial (ι × ℕ) K) (jetDeriv K ι) Z ∈
      jetHomogSubmodule (K := K) (L := L) (ι := ι) (w + 1) (ord + 1) := by
  classical
  induction hZ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, u, hpw, hpord, rfl⟩ := hz
    rw [derivTensor_tmul, p.as_sum, map_sum, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hdc : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hd_ord : ∀ v ∈ d.support, v.2 ≤ ord := fun v hv ↦
      hpord v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)
    have hmon := jetDeriv_monomial_homog_and_vars d (p.coeff d) (hpw hdc) hd_ord
    exact tmul_mem_jetHomogSubmodule hmon.1 hmon.2 u
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c z _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1

private theorem kostantSliceCoordA_homog_and_vars (a : ι) {w ord : ℕ}
    {Z : MvPolynomial (ι × ℕ) K ⊗[K] L}
    (hZ : Z ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) w ord) :
    (b.kostantSliceCoordA (MvPolynomial (ι × ℕ) K) a Z).IsWeightedHomogeneous jetWeight w ∧
      ∀ v ∈ (b.kostantSliceCoordA (MvPolynomial (ι × ℕ) K) a Z).vars, v.2 ≤ ord := by
  classical
  let P : MvPolynomial (ι × ℕ) K ⊗[K] L → Prop := fun W ↦
    (b.kostantSliceCoordA (MvPolynomial (ι × ℕ) K) a W).IsWeightedHomogeneous jetWeight w ∧
      ∀ v ∈ (b.kostantSliceCoordA (MvPolynomial (ι × ℕ) K) a W).vars, v.2 ≤ ord
  refine Submodule.span_induction (p := fun W _ ↦ P W) ?_ ?_ ?_ ?_ hZ
  · rintro _ ⟨p, u, hpw, hpord, rfl⟩
    dsimp only [P]
    rw [b.kostantSliceCoordA_tmul]
    refine ⟨(MvPolynomial.weightedHomogeneousSubmodule K jetWeight w).smul_mem _ hpw,
      fun v hv ↦ ?_⟩
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hv
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hvc | hvp
    · simp [MvPolynomial.vars_C] at hvc
    · exact hpord v hvp
  · dsimp only [P]; rw [map_zero]
    exact ⟨MvPolynomial.isWeightedHomogeneous_zero K jetWeight w, by simp⟩
  · intro u v _ _ hu hv
    dsimp only [P] at hu hv ⊢
    rw [map_add]
    refine ⟨hu.1.add hv.1, fun z hz ↦ ?_⟩
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hz) with hzu | hzv
    · exact hu.2 z hzu
    · exact hv.2 z hzv
  · intro c u _ hu
    dsimp only [P] at hu ⊢
    rw [show b.kostantSliceCoordA (MvPolynomial (ι × ℕ) K) a (c • u) =
      c • b.kostantSliceCoordA (MvPolynomial (ι × ℕ) K) a u by
        rw [← algebraMap_smul (MvPolynomial (ι × ℕ) K) c, map_smul, algebraMap_smul]]
    refine ⟨(MvPolynomial.weightedHomogeneousSubmodule K jetWeight w).smul_mem c hu.1,
      fun z hz ↦ ?_⟩
    rw [← MvPolynomial.C_mul'] at hz
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hz) with hzc | hzu
    · simp [MvPolynomial.vars_C] at hzc
    · exact hu.2 z hzu

/-- Inductive weighted homogeneity and jet-order bound for `diffDSPairAux`. -/
private theorem diffDSPairAux_jet_homog (m : ℕ) :
    (∀ r : ℕ, 1 ≤ r →
      b.gradeProjA (MvPolynomial (ι × ℕ) K) (r : ℤ)
        (b.diffDSPairAux (MvPolynomial (ι × ℕ) K) (jetDeriv K ι) b.univJetPotential m).1 ∈
        jetHomogSubmodule (K := K) (L := L) (ι := ι) r (r - 1)) ∧
    (∀ r : ℕ, 1 ≤ r →
      b.gradeProjA (MvPolynomial (ι × ℕ) K) (r : ℤ)
        (b.diffDSPairAux (MvPolynomial (ι × ℕ) K) (jetDeriv K ι) b.univJetPotential m).2 ∈
        jetHomogSubmodule (K := K) (L := L) (ι := ι) (r + 1) r) := by
  classical
  set R := MvPolynomial (ι × ℕ) K
  set qH := b.univJetPotential
  have hqH_homog : qH ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) 1 0 := by
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    refine tmul_mem_jetHomogSubmodule (MvPolynomial.isWeightedHomogeneous_X K jetWeight (i, 0))
      (fun v hv ↦ ?_) (b.h i)
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
    rw [hv]
  have hF_homog : (1 : R) ⊗ₜ[K] b.principalF ∈ jetHomogSubmodule (K := K) (L := L) (ι := ι) 0 0 :=
    tmul_mem_jetHomogSubmodule (MvPolynomial.isWeightedHomogeneous_one K jetWeight)
      (by simp [MvPolynomial.vars_one]) b.principalF
  have hqH_grade : qH ∈ b.principalGradeA R 0 := by
    rw [b.principalGradeA_zero_eq R, cartanA_def]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.tmul_mem_baseChange_of_mem (X (i, 0))
        (b.coe_cartanBasis i ▸ (b.cartanBasis i).2))
  have hF_grade : (1 : R) ⊗ₜ[K] b.principalF ∈ b.principalGradeA R (-1) := by
    rw [b.principalGradeA_def R]
    exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
  induction m with
  | zero =>
    refine ⟨fun r hr ↦ ?_, fun r _ ↦ ?_⟩
    · rw [diffDSPairAux_zero]
      by_cases hr1 : r = 1
      · subst hr1
        change b.gradeProjA R 1 (-(b.invAdPrincipalFOne.baseChange R qH)) ∈
          jetHomogSubmodule (K := K) (L := L) (ι := ι) 1 0
        rw [map_neg, b.gradeProjA_def R]
        exact Submodule.neg_mem _ (map_baseChange_mem_jetHomogSubmodule (b.gradeProj 1)
          (map_baseChange_mem_jetHomogSubmodule b.invAdPrincipalFOne hqH_homog))
      · change b.gradeProjA R (r : ℤ) (-(b.invAdPrincipalFOne.baseChange R qH)) ∈ _
        rw [map_neg, b.gradeProjA_of_mem_ne R (by omega : (1 : ℤ) ≠ (r : ℤ))
          (b.invAdPrincipalFOne_baseChange_mem R qH), neg_zero]
        exact Submodule.zero_mem _
    · rw [diffDSPairAux_zero, map_zero]
      exact Submodule.zero_mem _
  | succ m ih =>
    rcases ih with ⟨ihX, ihS⟩
    set prev := b.diffDSPairAux R (jetDeriv K ι) qH m
    have hXprev_pos : prev.1 ∈ b.posNilradicalA R := (b.diffDSPairAux_mem R (jetDeriv K ι) qH m).1
    have hXprev_supp : ∀ t : ℤ, (m + 1 : ℤ) < t → b.gradeProjA R t prev.1 = 0 :=
      (b.diffDSPairAux_mem R (jetDeriv K ι) qH m).2.1
    have hpow_homog : ∀ (k : ℕ) (V : R ⊗[K] L) (g₀ : ℤ) (w₀ ord₀ : ℕ),
        -1 ≤ g₀ →
        (∀ t : ℤ, t < g₀ → b.gradeProjA R t V = 0) →
        (∀ t : ℤ, g₀ ≤ t →
          b.gradeProjA R t V ∈
            jetHomogSubmodule (K := K) (L := L) (ι := ι) ((t - g₀).toNat + w₀) ord₀) →
        ∀ r : ℤ, g₀ ≤ r →
        b.gradeProjA R r (((ad R (R ⊗[K] L) prev.1) ^ k) V) ∈
          jetHomogSubmodule (K := K) (L := L) (ι := ι)
            ((r - g₀).toNat + w₀) (max ord₀ (max m (r - g₀ - 1).toNat)) := by
      intro k
      induction k with
      | zero =>
        intro V g₀ w₀ ord₀ _ _ hVh r hr
        simp only [pow_zero, one_apply_eq_self]
        exact jetHomogSubmodule_mono_ord (le_max_left _ _) (hVh r hr)
      | succ k ihk =>
        intro V g₀ w₀ ord₀ hg₀ hVsupp hVh r hr
        rw [pow_succ', mul_apply_eq_comp, ad_apply]
        set U := ((ad R (R ⊗[K] L) prev.1) ^ k) V
        rw [← b.sum_gradeProjA R prev.1, ← b.sum_gradeProjA R U, sum_lie, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [lie_sum, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hij : i + j = r
        · by_cases hi : i ≤ 0
          · rw [(b.mem_posNilradicalA_iff_gradeProjA R).mp hXprev_pos i hi, zero_lie, map_zero]
            exact Submodule.zero_mem _
          · by_cases him : (m + 1 : ℤ) < i
            · rw [hXprev_supp i him, zero_lie, map_zero]
              exact Submodule.zero_mem _
            · by_cases hj : j < g₀ + (k : ℤ)
              · rw [b.gradeProjA_ad_pow_eq_zero_of_le R hXprev_pos k g₀ j hVsupp hj,
                  lie_zero, map_zero]
                exact Submodule.zero_mem _
              · have hi_nat : 1 ≤ i.toNat := by omega
                have hi_eq : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
                have hXi : b.gradeProjA R i prev.1 ∈
                    jetHomogSubmodule (K := K) (L := L) (ι := ι) i.toNat (i.toNat - 1) := by
                  rw [← hi_eq]; exact ihX i.toNat hi_nat
                have hjg : g₀ ≤ j := by omega
                have hUj := ihk V g₀ w₀ ord₀ hg₀ hVsupp hVh j hjg
                have hbr := lie_mem_jetHomogSubmodule hXi hUj
                have hmem_r : ⁅b.gradeProjA R i prev.1, b.gradeProjA R j U⁆ ∈
                    b.principalGradeA R r := by
                  rw [← hij]
                  exact b.lie_mem_principalGradeA R (b.gradeProjA_mem R i prev.1)
                    (b.gradeProjA_mem R j U)
                rw [b.gradeProjA_of_mem_same R hmem_r]
                rw [show i.toNat + ((j - g₀).toNat + w₀) = (r - g₀).toNat + w₀ by omega] at hbr
                exact jetHomogSubmodule_mono_ord (by omega) hbr
        · rw [b.gradeProjA_of_mem_ne R hij (b.lie_mem_principalGradeA R
            (b.gradeProjA_mem R i prev.1) (b.gradeProjA_mem R j U))]
          exact Submodule.zero_mem _
    have hDX_supp : ∀ t : ℤ, t < 1 →
        b.gradeProjA R t (derivTensor (L := L) R (jetDeriv K ι) prev.1) = 0 := fun t ht ↦ by
      rw [b.gradeProjA_derivTensor R (jetDeriv K ι) t prev.1,
        (b.mem_posNilradicalA_iff_gradeProjA R).mp hXprev_pos t (by omega), map_zero]
    have hDX_homog : ∀ t : ℤ, 1 ≤ t →
        b.gradeProjA R t (derivTensor (L := L) R (jetDeriv K ι) prev.1) ∈
          jetHomogSubmodule (K := K) (L := L) (ι := ι) ((t - 1).toNat + 2) (m + 1) := by
      intro t ht
      rw [b.gradeProjA_derivTensor R (jetDeriv K ι) t prev.1]
      by_cases htm : (m + 1 : ℤ) < t
      · rw [hXprev_supp t htm, map_zero]; exact Submodule.zero_mem _
      · have ht_eq : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
        have hXt : b.gradeProjA R t prev.1 ∈
            jetHomogSubmodule (K := K) (L := L) (ι := ι) t.toNat (t.toNat - 1) := by
          rw [← ht_eq]; exact ihX t.toNat (by omega)
        have hDt := derivTensor_jetDeriv_mem_jetHomogSubmodule hXt
        rw [show t.toNat + 1 = (t - 1).toNat + 2 by omega] at hDt
        exact jetHomogSubmodule_mono_ord (by omega) hDt
    have hW_homog : b.gradeProjA R (m + 1 : ℤ)
        (b.gaugeTransform R (jetDeriv K ι) prev.1 ((1 : R) ⊗ₜ[K] b.principalF + qH)) ∈
        jetHomogSubmodule (K := K) (L := L) (ι := ι) (m + 2) (m + 1) := by
      rw [b.gaugeTransform_def R, map_sub, b.expAdA_def R, map_sum, map_sum]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ ↦ ?_)
        (Submodule.sum_mem _ fun k _ ↦ ?_)
      · rw [smul_assoc, one_smul, ← algebraMap_smul R ((k.factorial : K)⁻¹), map_smul,
          algebraMap_smul]
        refine Submodule.smul_mem _ _ ?_
        rw [map_add, map_add]
        have hF_t := hpow_homog k _ (-1) 0 0 le_rfl
          (fun t ht ↦ b.gradeProjA_of_mem_ne R (by omega : (-1 : ℤ) ≠ t) hF_grade)
          (fun t _ ↦ by
            by_cases ht1 : t = -1
            · subst ht1; simpa [b.gradeProjA_of_mem_same R hF_grade] using hF_homog
            · rw [b.gradeProjA_of_mem_ne R (Ne.symm ht1) hF_grade]; exact Submodule.zero_mem _)
          (m + 1 : ℤ) (by omega)
        have hqH_t := hpow_homog k _ 0 1 0 (by omega)
          (fun t ht ↦ b.gradeProjA_of_mem_ne R (by omega : (0 : ℤ) ≠ t) hqH_grade)
          (fun t _ ↦ by
            by_cases ht0 : t = 0
            · subst ht0; simpa [b.gradeProjA_of_mem_same R hqH_grade] using hqH_homog
            · rw [b.gradeProjA_of_mem_ne R (Ne.symm ht0) hqH_grade]; exact Submodule.zero_mem _)
          (m + 1 : ℤ) (by omega)
        rw [show (((m + 1 : ℤ) - -1).toNat + 0) = m + 2 by omega] at hF_t
        rw [show (((m + 1 : ℤ) - 0).toNat + 1) = m + 2 by omega] at hqH_t
        exact Submodule.add_mem _ (jetHomogSubmodule_mono_ord (by omega) hF_t)
          (jetHomogSubmodule_mono_ord (by omega) hqH_t)
      · rw [smul_assoc, one_smul, ← algebraMap_smul R (((k + 1).factorial : K)⁻¹), map_smul,
          algebraMap_smul]
        refine Submodule.smul_mem _ _ ?_
        have hD_t := hpow_homog k _ 1 2 (m + 1) (by omega) hDX_supp hDX_homog (m + 1 : ℤ) (by omega)
        rw [show (((m + 1 : ℤ) - 1).toNat + 2) = m + 2 by omega] at hD_t
        exact jetHomogSubmodule_mono_ord (by omega) hD_t
    set W := b.gradeProjA R (m + 1 : ℤ)
      (b.gaugeTransform R (jetDeriv K ι) prev.1 ((1 : R) ⊗ₜ[K] b.principalF + qH))
    set dX := (b.dsStepLeft (m + 1 : ℤ) (by omega)).baseChange R W
    set dS := (b.dsStepRight (m + 1 : ℤ) (by omega)).baseChange R W
    have hdX_mem : dX ∈ b.principalGradeA R ((m + 1 : ℤ) + 1) :=
      b.dsStepLeft_baseChange_mem R (m + 1 : ℤ) (by omega) W
    have hdS_mem : dS ∈ b.kostantSliceDirA R ⊓ b.principalGradeA R (m + 1 : ℤ) :=
      b.dsStepRight_baseChange_mem R (m + 1 : ℤ) (by omega) W
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [diffDSPairAux_succ, map_add]
      refine Submodule.add_mem _ (ihX r hr) ?_
      by_cases hrm : r = m + 2
      · subst hrm
        rw [show ((m + 2 : ℕ) : ℤ) = (m + 1 : ℤ) + 1 by omega,
          b.gradeProjA_of_mem_same R hdX_mem]
        exact map_baseChange_mem_jetHomogSubmodule (b.dsStepLeft (m + 1 : ℤ) (by omega)) hW_homog
      · rw [b.gradeProjA_of_mem_ne R (by omega) hdX_mem]; exact Submodule.zero_mem _
    · rw [diffDSPairAux_succ, map_add]
      refine Submodule.add_mem _ (ihS r hr) ?_
      by_cases hrm : r = m + 1
      · subst hrm
        rw [show ((m + 1 : ℕ) : ℤ) = (m + 1 : ℤ) by omega,
          b.gradeProjA_of_mem_same R hdS_mem.2]
        exact map_baseChange_mem_jetHomogSubmodule (b.dsStepRight (m + 1 : ℤ) (by omega)) hW_homog
      · rw [b.gradeProjA_of_mem_ne R (by omega) hdS_mem.2]; exact Submodule.zero_mem _

/-- Each universal differential polynomial `b.diffDSPoly a` is weighted homogeneous of weight
`b.kostantExponent a + 1` for `jetWeight (i, k) = k + 1` (`\label{thm:kostant-diff-ds}(2a)`). -/
theorem isWeightedHomogeneous_diffDSPoly (a : ι) :
    (b.diffDSPoly a).IsWeightedHomogeneous jetWeight (b.kostantExponent a + 1) := by
  rw [diffDSPoly, b.kostantSliceCoordA_eq_gradeProjA (MvPolynomial (ι × ℕ) K) a, b.diffDSSlice_def]
  exact (b.kostantSliceCoordA_homog_and_vars a
    ((b.diffDSPairAux_jet_homog b.gradeBound).2 (b.kostantExponent a)
      (b.one_le_kostantExponent a))).1

/-- Every jet variable `(i, k)` appearing in `b.diffDSPoly a` has jet order
`k ≤ b.kostantExponent a` (`\label{thm:kostant-diff-ds}(2)`). -/
theorem snd_le_kostantExponent_of_mem_vars_diffDSPoly (a : ι) {v : ι × ℕ}
    (hv : v ∈ (b.diffDSPoly a).vars) :
    v.2 ≤ b.kostantExponent a := by
  rw [diffDSPoly, b.kostantSliceCoordA_eq_gradeProjA (MvPolynomial (ι × ℕ) K) a,
    b.diffDSSlice_def] at hv
  exact (b.kostantSliceCoordA_homog_and_vars a
    ((b.diffDSPairAux_jet_homog b.gradeBound).2 (b.kostantExponent a)
      (b.one_le_kostantExponent a))).2 v hv

/-- Universal evaluation of `b.diffDSPoly a` (`\label{thm:kostant-diff-ds}(2b)`). -/
theorem aeval_diffDSPoly (A : Type*) [CommRing A] [Algebra K A] (D₁ : Derivation K A A)
    (q : ι → A) (a : ι) :
    MvPolynomial.aeval (fun p : ι × ℕ ↦ (D₁^[p.2]) (q p.1)) (b.diffDSPoly a) =
      b.kostantSliceCoordA A a (b.diffDSSlice A D₁ (-∑ i : ι, q i ⊗ₜ[K] b.h i)) := by
  set R := MvPolynomial (ι × ℕ) K
  let φ : R →ₐ[K] A := MvPolynomial.aeval (fun p : ι × ℕ ↦ (D₁^[p.2]) (q p.1))
  have hφ_deriv : ∀ p : R, φ (jetDeriv K ι p) = D₁ (φ p) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, (jetDeriv K ι).map_algebraMap, map_zero, φ.commutes,
        D₁.map_algebraMap]
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | mul_X f u hf =>
      rcases u with ⟨i, k⟩
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, jetDeriv_X,
        hf, map_mul φ f, D₁.leibniz, smul_eq_mul, smul_eq_mul]
      have hx1 : φ (X (i, k)) = (D₁^[k]) (q i) := MvPolynomial.aeval_X _ (i, k)
      have hx2 : φ (X (i, k + 1)) = D₁ ((D₁^[k]) (q i)) := by
        rw [MvPolynomial.aeval_X, Function.iterate_succ_apply']
      rw [hx1, hx2, add_comm]
  have hqH_R : b.univJetPotential ∈ cartanA (H := H) R := by
    rw [cartanA_def]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.tmul_mem_baseChange_of_mem (X (i, 0)) (b.coe_cartanBasis i ▸ (b.cartanBasis i).2))
  have hmap := (b.map_diffDS R φ (jetDeriv K ι) D₁ hφ_deriv hqH_R).2
  have hf_pot : LinearMap.rTensor L φ.toLinearMap b.univJetPotential =
      -∑ i : ι, q i ⊗ₜ[K] b.h i := by
    rw [univJetPotential, map_neg, map_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change φ (X (i, 0)) ⊗ₜ[K] b.h i = q i ⊗ₜ[K] b.h i
    rw [MvPolynomial.aeval_X, Function.iterate_zero_apply]
  rw [hf_pot] at hmap
  have hcoord : ∀ U : R ⊗[K] L, φ (b.kostantSliceCoordA R a U) =
      b.kostantSliceCoordA A a (LinearMap.rTensor L φ.toLinearMap U) := fun U ↦ by
    induction U using TensorProduct.inductionOn with
    | tmul p u =>
      change φ (b.kostantSliceCoordA R a (p ⊗ₜ[K] u)) = b.kostantSliceCoordA A a (φ p ⊗ₜ[K] u)
      rw [b.kostantSliceCoordA_tmul, b.kostantSliceCoordA_tmul, map_smul]
    | add U₁ U₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
  change φ (b.kostantSliceCoordA R a (b.diffDSSlice R (jetDeriv K ι) b.univJetPotential)) = _
  rw [hcoord, hmap]

end UniversalJet

/-! ### Section 2: Zero-curvature holomorphicity criterion -/

section ZeroCurvature

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Zero-curvature holomorphicity criterion (`\label{thm:kostant-diff-ds}(3)`):
let `D₁, D₂ : Derivation K A A` be commuting `K`-linear derivations on `A`, let `q_H ∈ H_A`, and
suppose there exists `E_+ ∈ n⁺_A` satisfying the zero-curvature equation
`derivTensor A D₁ E_+ - derivTensor A D₂ q_H + ⁅1 ⊗ F_pr + q_H, E_+⁆ = 0`.
Then `derivTensor A D₂ (b.diffDSSlice A D₁ q_H) = 0`. -/
theorem derivTensor_diffDSSlice_eq_zero_of_zeroCurvature (A : Type*) [CommRing A] [Algebra K A]
    (D₁ D₂ : Derivation K A A) (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a))
    {qH Epos : A ⊗[K] L} (hqH : qH ∈ cartanA (H := H) A) (hEpos : Epos ∈ b.posNilradicalA A)
    (hcurv : derivTensor (L := L) A D₁ Epos - derivTensor (L := L) A D₂ qH +
      ⁅(1 : A) ⊗ₜ[K] b.principalF + qH, Epos⁆ = 0) :
    derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH) = 0 := by
  let d₁ : LieDerivation K (A ⊗[K] L) (A ⊗[K] L) := lieDerivTensor (L := L) A D₁
  let d₂ : LieDerivation K (A ⊗[K] L) (A ⊗[K] L) := lieDerivTensor (L := L) A D₂
  have hd_comm : ⁅d₁, d₂⁆ = 0 := by
    ext U; simp only [d₁, d₂, LieDerivation.commutator_apply, LieDerivation.zero_apply,
      lieDerivTensor_apply]
    exact sub_eq_zero.mpr (derivTensor_comm A D₁ D₂ hcomm U)
  have hd_comm' : ⁅d₂, d₁⁆ = 0 := by rw [← neg_eq_zero, lie_skew, hd_comm]
  have hlie_plane : ∀ u v : K × K, ⁅u, v⁆ = 0 := fun u v ↦ by
    change u * v - v * u = 0; rw [mul_comm, sub_self]
  let ψ : (K × K) →ₗ⁅K⁆ LieDerivation K (A ⊗[K] L) (A ⊗[K] L) :=
    { toFun := fun v ↦ v.1 • d₁ + v.2 • d₂
      map_add' := fun u v ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c u ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      map_lie' := fun {u v} ↦ by
        rw [hlie_plane]
        simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, add_lie, lie_add,
          smul_lie, lie_smul, lie_self, hd_comm, hd_comm', smul_zero] }
  let Semi := (A ⊗[K] L) ⋊⁅ψ⁆ (K × K)
  let _ : LieAlgebra ℚ Semi := TauCeti.ratLieAlgebra K Semi
  have hX : b.diffDSGauge A D₁ qH ∈ b.posNilradicalA A := b.diffDSGauge_mem A D₁ qH
  have hS : b.diffDSSlice A D₁ qH ∈ b.kostantSliceDirA A := b.diffDSSlice_mem A D₁ qH
  have hψ_apply : ∀ (v : K × K) (U : A ⊗[K] L),
      ψ v U = derivTensor (L := L) A (v.1 • D₁ + v.2 • D₂) U := fun v U ↦ by
    induction U using TensorProduct.inductionOn with
    | tmul a x =>
      change (v.1 • d₁ + v.2 • d₂) (a ⊗ₜ[K] x) = _
      simp only [d₁, d₂, LieDerivation.add_apply, LieDerivation.smul_apply, lieDerivTensor_apply,
        derivTensor_tmul, add_apply, smul_apply, TensorProduct.add_tmul,
        TensorProduct.smul_tmul']
    | add U₁ U₂ h1 h2 => rw [map_add, map_add, h1, h2]
  have had_semi_pow : ∀ (k : ℕ) (U : A ⊗[K] L) (v : K × K),
      ((ad K Semi (SemiDirectSum.inl ψ (b.diffDSGauge A D₁ qH))) ^ (k + 1)) ⟨U, v⟩ =
      ⟨((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ (k + 1)) U -
        ((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ k)
          (derivTensor (L := L) A (v.1 • D₁ + v.2 • D₂) (b.diffDSGauge A D₁ qH)), 0⟩ := by
    intro k U v
    induction k with
    | zero =>
      rw [zero_add, pow_one, pow_zero, one_apply_eq_self, ad_apply, SemiDirectSum.inl_eq_mk,
        SemiDirectSum.lie_eq_mk]
      simp only [map_zero, LieDerivation.zero_apply, add_zero, hψ_apply, hlie_plane, pow_one,
        ad_apply]
    | succ k ih =>
      rw [pow_succ' (ad K Semi _), mul_apply_eq_comp, ih, ad_apply, SemiDirectSum.inl_eq_mk,
        SemiDirectSum.lie_eq_mk]
      simp only [map_zero, LieDerivation.zero_apply, add_zero, sub_zero, hlie_plane]
      congr 1; rw [lie_sub, ← ad_apply A (A ⊗[K] L), ← ad_apply A (A ⊗[K] L),
        ← mul_apply_eq_comp, ← pow_succ' (ad A (A ⊗[K] L) _) (k + 1),
        ← mul_apply_eq_comp, ← pow_succ' (ad A (A ⊗[K] L) _) k]
  have had_semi_zero : ∀ z : Semi,
      ((ad K Semi (SemiDirectSum.inl ψ (b.diffDSGauge A D₁ qH))) ^ (2 * b.gradeBound + 2)) z =
        0 := by
    rintro ⟨U, v⟩
    rw [had_semi_pow (2 * b.gradeBound + 1) U v, b.ad_pow_eq_zero_of_mem_posNilradicalA A hX,
      LinearMap.zero_apply, pow_succ' (ad A (A ⊗[K] L) _) (2 * b.gradeBound + 1),
      b.ad_pow_eq_zero_of_mem_posNilradicalA A hX, mul_zero, LinearMap.zero_apply, sub_self]; rfl
  have hnilp : ∀ z : Semi,
      ∃ n : ℕ, ((ad K Semi (SemiDirectSum.inl ψ (b.diffDSGauge A D₁ qH))) ^ n) z = 0 :=
    fun z ↦ ⟨2 * b.gradeBound + 2, had_semi_zero z⟩
  have hexp_semi : ∀ (U : A ⊗[K] L) (v : K × K),
      TauCeti.expAd (K := K) (SemiDirectSum.inl ψ (b.diffDSGauge A D₁ qH)) hnilp ⟨U, v⟩ =
      ⟨b.gaugeTransform A (v.1 • D₁ + v.2 • D₂) (b.diffDSGauge A D₁ qH) U, v⟩ := fun U v ↦ by
    erw [TauCeti.expAd_apply_eq_sum _ (had_semi_zero ⟨U, v⟩)]
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self, one_smul]
    set D := v.1 • D₁ + v.2 • D₂
    have hq_smul : ∀ (m : ℕ) (W : A ⊗[K] L), (((m.factorial : ℚ)⁻¹ : ℚ) • (⟨W, 0⟩ : Semi)) =
        ⟨(((m.factorial : K)⁻¹ • (1 : A)) • W), 0⟩ := fun m W ↦ by
      have hmfℚ : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      have hmfK : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      have hnsmul : m.factorial • (((m.factorial : ℚ)⁻¹ : ℚ) • (⟨W, 0⟩ : Semi)) =
          m.factorial • (⟨(((m.factorial : K)⁻¹ • (1 : A)) • W), 0⟩ : Semi) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hmfℚ, one_smul,
          ← SemiDirectSum.inl_eq_mk ψ, ← SemiDirectSum.inl_eq_mk ψ, ← map_nsmul,
          ← Nat.cast_smul_eq_nsmul K, smul_assoc, one_smul, smul_smul, mul_inv_cancel₀ hmfK,
          one_smul]
      have hdiff : m.factorial • ((((m.factorial : ℚ)⁻¹ : ℚ) • (⟨W, 0⟩ : Semi)) -
          ⟨(((m.factorial : K)⁻¹ • (1 : A)) • W), 0⟩) = 0 := by rw [smul_sub, hnsmul, sub_self]
      rw [← Nat.cast_smul_eq_nsmul ℚ] at hdiff
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hmfℚ)
    have hsum_terms : ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
        ((((k + 1).factorial : ℚ)⁻¹ : ℚ) •
          (((ad K Semi (SemiDirectSum.inl ψ (b.diffDSGauge A D₁ qH))) ^ (k + 1)) ⟨U, v⟩)) =
        ⟨∑ k ∈ Finset.range (2 * b.gradeBound + 1),
          (((((k + 1).factorial : K)⁻¹ • (1 : A)) •
              (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ (k + 1)) U)) -
           ((((k + 1).factorial : K)⁻¹ • (1 : A)) •
              (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ k)
                (derivTensor (L := L) A D (b.diffDSGauge A D₁ qH))))), 0⟩ := by
      have h1 : ∀ k ∈ Finset.range (2 * b.gradeBound + 1),
          ((((k + 1).factorial : ℚ)⁻¹ : ℚ) •
            (((ad K Semi (SemiDirectSum.inl ψ (b.diffDSGauge A D₁ qH))) ^ (k + 1)) ⟨U, v⟩)) =
          SemiDirectSum.inl ψ
            (((((k + 1).factorial : K)⁻¹ • (1 : A)) •
                (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ (k + 1)) U)) -
             ((((k + 1).factorial : K)⁻¹ • (1 : A)) •
               (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ k)
                (derivTensor (L := L) A D (b.diffDSGauge A D₁ qH))))) := fun k _ ↦ by
        rw [had_semi_pow k U v, hq_smul (k + 1), smul_sub, ← SemiDirectSum.inl_eq_mk ψ]
      rw [Finset.sum_congr rfl h1, ← map_sum, SemiDirectSum.inl_eq_mk]
    rw [hsum_terms, SemiDirectSum.add_eq_mk, zero_add]; congr 1
    rw [Finset.sum_sub_distrib, b.gaugeTransform_def A D _ U, b.expAdA_def A _ U]
    have hexp_split : ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
        ((((k + 1).factorial : K)⁻¹ • (1 : A)) •
          (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ (k + 1)) U)) + U =
        ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
          (((k.factorial : K)⁻¹ • (1 : A)) •
            (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ k) U)) := by
      have htop : (((((2 * b.gradeBound + 1).factorial : K)⁻¹ • (1 : A)) •
          (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ (2 * b.gradeBound + 1)) U))) = 0 := by
        rw [b.ad_pow_eq_zero_of_mem_posNilradicalA A hX, LinearMap.zero_apply, smul_zero]
      have hsucc := Finset.sum_range_succ' (fun k ↦ (((k.factorial : K)⁻¹ • (1 : A)) •
        (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ k) U))) (2 * b.gradeBound + 1)
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
        one_apply_eq_self] at hsucc
      have hsucc2 := Finset.sum_range_succ (fun k ↦ (((k.factorial : K)⁻¹ • (1 : A)) •
        (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ k) U))) (2 * b.gradeBound + 1)
      rw [htop, add_zero] at hsucc2; rw [← hsucc2, hsucc]
    rw [sub_add_eq_add_sub, hexp_split]
  let z₁ : Semi := ⟨(1 : A) ⊗ₜ[K] b.principalF + qH, (1, 0)⟩
  let z₂ : Semi := ⟨Epos, (0, 1)⟩
  have hz_lie : ⁅z₁, z₂⁆ = 0 := by
    rw [SemiDirectSum.lie_eq_mk]
    simp only [z₁, z₂, hlie_plane, hψ_apply, one_smul, zero_smul, add_zero, zero_add,
      map_add, derivTensor_one_tmul]
    rw [SemiDirectSum.zero_eq_mk]; congr 1; rw [← hcurv]; abel
  let aut := TauCeti.expAd (K := K) (SemiDirectSum.inl ψ (b.diffDSGauge A D₁ qH)) hnilp
  have haut_lie := aut.map_lie z₁ z₂; rw [hz_lie, map_zero] at haut_lie
  have hz1_img : aut z₁ = ⟨(1 : A) ⊗ₜ[K] b.principalF + b.diffDSSlice A D₁ qH, (1, 0)⟩ := by
    change TauCeti.expAd (K := K) _ hnilp z₁ = _; rw [hexp_semi]
    simp only [one_smul, zero_smul, add_zero, b.gaugeTransform_diffDSGauge A D₁ hqH]
  set B : A ⊗[K] L := b.gaugeTransform A D₂ (b.diffDSGauge A D₁ qH) Epos
  have hz2_img : aut z₂ = ⟨B, (0, 1)⟩ := by
    change TauCeti.expAd (K := K) _ hnilp z₂ = _; rw [hexp_semi]
    simp only [zero_smul, one_smul, zero_add, B]
  rw [hz1_img, hz2_img, SemiDirectSum.lie_eq_mk] at haut_lie
  have hB_eq : ⁅(1 : A) ⊗ₜ[K] b.principalF + b.diffDSSlice A D₁ qH, B⁆ +
      derivTensor (L := L) A D₁ B - derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH) = 0 := by
    have hleft := (congrArg (SemiDirectSum.projl ψ) haut_lie).symm
    rw [map_zero, SemiDirectSum.projl_mk, hψ_apply, hψ_apply] at hleft
    simpa only [one_smul, zero_smul, add_zero, zero_add, map_add, derivTensor_one_tmul] using hleft
  have hDS_eq : derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH) =
      derivTensor (L := L) A D₁ B + ⁅(1 : A) ⊗ₜ[K] b.principalF + b.diffDSSlice A D₁ qH, B⁆ := by
    rw [← sub_eq_zero.mp hB_eq]; abel
  have hB_pos : B ∈ b.posNilradicalA A := by
    have hpow_pos : ∀ (k : ℕ) {V : A ⊗[K] L}, V ∈ b.posNilradicalA A →
        (((ad A (A ⊗[K] L) (b.diffDSGauge A D₁ qH)) ^ k) V) ∈ b.posNilradicalA A := fun k _ hV ↦ by
      induction k with
      | zero => simpa using hV
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ad_apply]; exact b.lie_mem_posNilradicalA A hX ih
    dsimp only [B]; rw [b.gaugeTransform_def A D₂ _ Epos, b.expAdA_def A _ Epos]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (hpow_pos k hEpos)) (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (hpow_pos k (b.derivTensor_mem_posNilradicalA A D₂ hX)))
  have hDS_slice : derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH) ∈ b.kostantSliceDirA A :=
    b.derivTensor_mem_kostantSliceDirA A D₂ hS
  have hF_mem : (1 : A) ⊗ₜ[K] b.principalF ∈ b.principalGradeA A (-1) := by
    rw [b.principalGradeA_def A]
    exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
  have hS_pos : b.diffDSSlice A D₁ qH ∈ b.posNilradicalA A :=
    b.kostantSliceDirA_le_posNilradicalA A hS
  have hFB_proj : ∀ m : ℕ, b.gradeProjA A (m : ℤ) ⁅(1 : A) ⊗ₜ[K] b.principalF, B⁆ =
      ⁅(1 : A) ⊗ₜ[K] b.principalF, b.gradeProjA A ((m : ℤ) + 1) B⁆ := fun m ↦ by
    conv_lhs => rw [← b.sum_gradeProjA A B, lie_sum, map_sum]
    by_cases hmem : ((m : ℤ) + 1) ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ)
    · rw [Finset.sum_eq_single ((m : ℤ) + 1)]
      · have h1 : ⁅(1 : A) ⊗ₜ[K] b.principalF, b.gradeProjA A ((m : ℤ) + 1) B⁆ ∈
            b.principalGradeA A (m : ℤ) := by
          have := b.lie_mem_principalGradeA A hF_mem (b.gradeProjA_mem A ((m : ℤ) + 1) B)
          rwa [show (-1 : ℤ) + ((m : ℤ) + 1) = (m : ℤ) by omega] at this
        exact b.gradeProjA_of_mem_same A h1
      · intro j _ hj
        exact b.gradeProjA_of_mem_ne A (by omega : -1 + j ≠ (m : ℤ))
          (b.lie_mem_principalGradeA A hF_mem (b.gradeProjA_mem A j B))
      · intro hnot; exact absurd hmem hnot
    · have hgt : (b.gradeBound : ℤ) < |(m : ℤ) + 1| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with hlt | hgt'
        · omega
        · rw [abs_of_nonneg (by omega)]; exact hgt'
      rw [b.gradeProjA_eq_zero_of_gradeBound_lt A hgt B, lie_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : -1 + j ≠ (m : ℤ) := by
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmem; omega
      exact b.gradeProjA_of_mem_ne A hjne
        (b.lie_mem_principalGradeA A hF_mem (b.gradeProjA_mem A j B))
  have hind : ∀ m : ℕ,
      (∀ r : ℤ, r ≤ (m : ℤ) + 1 → b.gradeProjA A r B = 0) ∧
      (∀ r : ℤ, r ≤ (m : ℤ) →
        b.gradeProjA A r (derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH)) = 0) := by
    intro m
    induction m with
    | zero =>
      have hDS_0 : ∀ r : ℤ, r ≤ 0 →
          b.gradeProjA A r (derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH)) = 0 :=
        (b.mem_posNilradicalA_iff_gradeProjA A).mp
          (b.kostantSliceDirA_le_posNilradicalA A hDS_slice)
      have hDB_0 : b.gradeProjA A 0 (derivTensor (L := L) A D₁ B) = 0 := by
        rw [b.gradeProjA_derivTensor A D₁ 0 B,
          (b.mem_posNilradicalA_iff_gradeProjA A).mp hB_pos 0 le_rfl, map_zero]
      have hSB_0 : b.gradeProjA A 0 ⁅b.diffDSSlice A D₁ qH, B⁆ = 0 :=
        b.gradeProjA_lie_eq_zero_of_le A (k := 1) hS_pos
          (fun r hr ↦ (b.mem_posNilradicalA_iff_gradeProjA A).mp hB_pos r (by omega)) (by omega)
      have h0 := congrArg (b.gradeProjA A 0) hDS_eq
      rw [hDS_0 0 le_rfl, map_add, add_lie, map_add, hDB_0,
        show b.gradeProjA A 0 ⁅(1 : A) ⊗ₜ[K] b.principalF, B⁆ =
          ⁅(1 : A) ⊗ₜ[K] b.principalF, b.gradeProjA A 1 B⁆ by simpa using hFB_proj 0,
        hSB_0, zero_add, add_zero] at h0
      have hlie_B1 : ⁅b.gradeProjA A 1 B, (1 : A) ⊗ₜ[K] b.principalF⁆ = 0 := by
        rw [← lie_skew (b.gradeProjA A 1 B) ((1 : A) ⊗ₜ[K] b.principalF), ← h0, neg_zero]
      have hB1 : b.gradeProjA A 1 B = 0 := by
        rw [← b.invAdPrincipalFOne_baseChange_lie_principalF A (b.gradeProjA_mem A 1 B),
          hlie_B1, map_zero]
      refine ⟨fun r hr ↦ ?_, hDS_0⟩
      rcases lt_or_eq_of_le hr with hr0 | rfl
      · exact (b.mem_posNilradicalA_iff_gradeProjA A).mp hB_pos r (by omega)
      · exact hB1
    | succ m ih =>
      rcases ih with ⟨ihB, ihDS⟩
      have hm1 : (1 : ℤ) ≤ (m + 1 : ℤ) := by omega
      have hDB_m1 : b.gradeProjA A (m + 1 : ℤ) (derivTensor (L := L) A D₁ B) = 0 := by
        rw [b.gradeProjA_derivTensor A D₁ (m + 1 : ℤ) B, ihB (m + 1 : ℤ) (by omega), map_zero]
      have hSB_m1 : b.gradeProjA A (m + 1 : ℤ) ⁅b.diffDSSlice A D₁ qH, B⁆ = 0 :=
        b.gradeProjA_lie_eq_zero_of_le A (k := (m + 1 : ℤ) + 1) hS_pos
          (fun r hr ↦ ihB r (by omega)) (by omega)
      have hm_eq := congrArg (b.gradeProjA A (m + 1 : ℤ)) hDS_eq
      rw [map_add, add_lie, map_add, hDB_m1,
        show b.gradeProjA A (m + 1 : ℤ) ⁅(1 : A) ⊗ₜ[K] b.principalF, B⁆ =
          ⁅(1 : A) ⊗ₜ[K] b.principalF, b.gradeProjA A ((m + 1 : ℤ) + 1) B⁆ by
          simpa [Nat.cast_succ] using hFB_proj (m + 1),
        hSB_m1, zero_add, add_zero] at hm_eq
      have hdiff_zero : b.gradeProjA A (m + 1 : ℤ)
          (derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH)) -
          ⁅-b.gradeProjA A ((m + 1 : ℤ) + 1) B, (1 : A) ⊗ₜ[K] b.principalF⁆ = 0 := by
        rw [hm_eq, neg_lie, ← lie_skew (b.gradeProjA A ((m + 1 : ℤ) + 1) B)
          ((1 : A) ⊗ₜ[K] b.principalF), neg_neg, sub_self]
      have hpair := b.dsStep_left_right_baseChange_eq A hm1
        (Submodule.neg_mem _ (b.gradeProjA_mem A ((m + 1 : ℤ) + 1) B))
        (b.gradeProjA_mem_kostantSliceDirA A hDS_slice (m + 1 : ℤ) hm1)
      have hBm2 : b.gradeProjA A ((m + 1 : ℤ) + 1) B = 0 := by
        have hneg := hpair.1; rw [hdiff_zero, map_zero] at hneg; exact neg_eq_zero.mp hneg.symm
      have hDSm1 : b.gradeProjA A (m + 1 : ℤ)
          (derivTensor (L := L) A D₂ (b.diffDSSlice A D₁ qH)) = 0 := by
        have hr := hpair.2; rw [hdiff_zero, map_zero] at hr; exact hr.symm
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · rcases lt_or_eq_of_le hr with hr_lt | rfl
        · exact ihB r (by omega)
        · simpa [Nat.cast_succ] using hBm2
      · rcases lt_or_eq_of_le hr with hr_lt | rfl
        · exact ihDS r (by omega)
        · simpa [Nat.cast_succ] using hDSm1
  apply b.ext_gradeProjA A
  intro r
  rw [map_zero]
  by_cases hr : r ≤ (b.gradeBound : ℤ)
  · exact (hind b.gradeBound).2 r hr
  · exact b.gradeProjA_eq_zero_of_gradeBound_lt A (by rw [abs_of_nonneg (by omega)]; omega) _

/-- Coordinate form of the zero-curvature holomorphicity criterion
(`\label{thm:kostant-diff-ds}(3)`). -/
theorem deriv_kostantSliceCoordA_diffDSSlice_eq_zero_of_zeroCurvature
    (A : Type*) [CommRing A] [Algebra K A]
    (D₁ D₂ : Derivation K A A) (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a))
    {qH Epos : A ⊗[K] L} (hqH : qH ∈ cartanA (H := H) A) (hEpos : Epos ∈ b.posNilradicalA A)
    (hcurv : derivTensor (L := L) A D₁ Epos - derivTensor (L := L) A D₂ qH +
      ⁅(1 : A) ⊗ₜ[K] b.principalF + qH, Epos⁆ = 0)
    (a : ι) :
    D₂ (b.kostantSliceCoordA A a (b.diffDSSlice A D₁ qH)) = 0 := by
  have hintertwine : ∀ U : A ⊗[K] L,
      D₂ (b.kostantSliceCoordA A a U) =
        b.kostantSliceCoordA A a (derivTensor (L := L) A D₂ U) := by
    intro U
    induction U using TensorProduct.inductionOn with
    | tmul r u =>
      rw [derivTensor_tmul, b.kostantSliceCoordA_tmul, b.kostantSliceCoordA_tmul, D₂.map_smul]
    | add U₁ U₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
  rw [hintertwine, b.derivTensor_diffDSSlice_eq_zero_of_zeroCurvature A D₁ D₂ hcomm hqH hEpos hcurv,
    map_zero]

end ZeroCurvature

/-! ### Section 3: Fuchsian model evaluation on Laurent polynomials -/

section FuchsianModel

private noncomputable def laurentDerivLinear (R : Type*) [CommRing R] :
    LaurentPolynomial R →ₗ[R] LaurentPolynomial R :=
  Finsupp.lsum R (fun n : ℤ ↦
    { toFun := fun c : R ↦ LaurentPolynomial.C ((n : R) * c) * LaurentPolynomial.T (n - 1)
      map_add' := fun c₁ c₂ ↦ by simp [mul_add, add_mul]
      map_smul' := fun (r : R) (c : R) ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, LaurentPolynomial.smul_eq_C_mul]
        rw [← mul_assoc (LaurentPolynomial.C r), ← map_mul]; congr 2; ring })
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem laurentDerivLinear_C_mul_T (R : Type*) [CommRing R] (c : R) (n : ℤ) :
    laurentDerivLinear R (LaurentPolynomial.C c * LaurentPolynomial.T n) =
      LaurentPolynomial.C ((n : R) * c) * LaurentPolynomial.T (n - 1) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change Finsupp.lsum R _ (Finsupp.single n c) = _; simp

/-- Formal differentiation `∂_z` on `LaurentPolynomial R`, sending `C c * T n` to
`C ((n : R) * c) * T (n - 1)`. -/
noncomputable def laurentDeriv (R : Type*) [CommRing R] :
    Derivation R (LaurentPolynomial R) (LaurentPolynomial R) where
  toLinearMap := laurentDerivLinear R
  map_one_eq_zero' := by
    have h1 : (1 : LaurentPolynomial R) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by simp
    rw [h1, laurentDerivLinear_C_mul_T]; simp
  leibniz' p q := by
    change laurentDerivLinear R (p * q) = p • laurentDerivLinear R q + q • laurentDerivLinear R p
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, map_add, map_add, hp₁, hp₂, add_smul, smul_add]; abel
    | C_mul_T m a =>
      induction q using LaurentPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, map_add, map_add, hq₁, hq₂, smul_add, add_smul]; abel
      | C_mul_T n c =>
        have hmul : ∀ (x y : R) (i j : ℤ),
            (LaurentPolynomial.C x * LaurentPolynomial.T i) *
              (LaurentPolynomial.C y * LaurentPolynomial.T j) =
              LaurentPolynomial.C (x * y) * LaurentPolynomial.T (i + j) := fun x y i j ↦ by
          rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
            ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single]
        rw [hmul, laurentDerivLinear_C_mul_T, laurentDerivLinear_C_mul_T,
          laurentDerivLinear_C_mul_T, smul_eq_mul, smul_eq_mul, hmul, hmul,
          show m + (n - 1) = m + n - 1 by omega, show n + (m - 1) = m + n - 1 by omega,
          ← add_mul, ← map_add]
        congr 2; push_cast; ring

@[simp, nolint simpNF]
theorem laurentDeriv_C_mul_T (R : Type*) [CommRing R] (c : R) (n : ℤ) :
    laurentDeriv R (LaurentPolynomial.C c * LaurentPolynomial.T n) =
      LaurentPolynomial.C ((n : R) * c) * LaurentPolynomial.T (n - 1) :=
  laurentDerivLinear_C_mul_T R c n

@[simp]
theorem laurentDeriv_T (R : Type*) [CommRing R] (n : ℤ) :
    laurentDeriv R (LaurentPolynomial.T n) =
      LaurentPolynomial.C (n : R) * LaurentPolynomial.T (n - 1) := by
  simpa using laurentDeriv_C_mul_T R 1 n

/-- Iterated formal derivatives `(laurentDeriv R)^[k] (C c * T (-1))` on `LaurentPolynomial R`. -/
theorem iterate_laurentDeriv_C_mul_T_neg_one (R : Type*) [CommRing R] (c : R) (k : ℕ) :
    ((laurentDeriv R)^[k]) (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) =
      LaurentPolynomial.C ((-1 : R) ^ k * (k.factorial : R) * c) *
        LaurentPolynomial.T (-(k + 1 : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, laurentDeriv_C_mul_T]
    have hexp : -(k + 1 : ℤ) - 1 = -((k + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp]; congr 2; rw [Nat.factorial_succ]; push_cast; ring

/-- `LaurentPolynomial K`-linear grading map `Ψ(U) = ∑_{m=-M}^M T (-m) • gradeProjA m U`. -/
private noncomputable def laurentGradingMap :
    LaurentPolynomial K ⊗[K] L →ₗ[LaurentPolynomial K] LaurentPolynomial K ⊗[K] L where
  toFun U := ∑ m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ),
    (LaurentPolynomial.T (-m) : LaurentPolynomial K) •
      b.gradeProjA (LaurentPolynomial K) m U
  map_add' U V := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' p U := by
    simp only [map_smul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _

private theorem laurentGradingMap_apply (U : LaurentPolynomial K ⊗[K] L) :
    b.laurentGradingMap U = ∑ m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ),
      (LaurentPolynomial.T (-m) : LaurentPolynomial K) •
        b.gradeProjA (LaurentPolynomial K) m U := rfl

private theorem laurentGradingMap_of_mem {m : ℤ} {U : LaurentPolynomial K ⊗[K] L}
    (hU : U ∈ b.principalGradeA (LaurentPolynomial K) m) :
    b.laurentGradingMap U = (LaurentPolynomial.T (-m) : LaurentPolynomial K) • U := by
  rw [laurentGradingMap_apply]
  by_cases hmem : m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ)
  · rw [Finset.sum_eq_single m, b.gradeProjA_of_mem_same (LaurentPolynomial K) hU]
    · intro k _ hkm; rw [b.gradeProjA_of_mem_ne (LaurentPolynomial K) (Ne.symm hkm) hU, smul_zero]
    · intro hnot; exact absurd hmem hnot
  · have hgt : (b.gradeBound : ℤ) < |m| := by
      rw [Finset.mem_Icc] at hmem
      rcases le_or_gt 0 m with hm0 | hm0
      · rw [abs_of_nonneg hm0]; omega
      · rw [abs_of_neg hm0]; omega
    have hU0 : U = 0 := by
      rw [← b.gradeProjA_of_mem_same (LaurentPolynomial K) hU,
        b.gradeProjA_eq_zero_of_gradeBound_lt (LaurentPolynomial K) hgt U]
    rw [hU0, smul_zero]; exact Finset.sum_eq_zero fun _ _ ↦ by rw [map_zero, smul_zero]

private theorem laurentGradingMap_lie (U V : LaurentPolynomial K ⊗[K] L) :
    b.laurentGradingMap ⁅U, V⁆ = ⁅b.laurentGradingMap U, b.laurentGradingMap V⁆ := by
  conv_lhs =>
    rw [← b.sum_gradeProjA (LaurentPolynomial K) U, ← b.sum_gradeProjA (LaurentPolynomial K) V]
  conv_rhs => rw [b.laurentGradingMap_apply U, b.laurentGradingMap_apply V]
  rw [sum_lie, map_sum, sum_lie]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie_sum, map_sum, lie_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [b.laurentGradingMap_of_mem (b.lie_mem_principalGradeA (LaurentPolynomial K)
      (b.gradeProjA_mem (LaurentPolynomial K) i U) (b.gradeProjA_mem (LaurentPolynomial K) j V)),
    smul_lie, lie_smul, smul_smul, ← LaurentPolynomial.T_add]
  congr 2; omega

/-- Key differential identity for `laurentGradingMap`:
`∂_z (Ψ (1 ⊗ u)) = -T (-1) • Ψ (1 ⊗ [ρ^∨, u])`. -/
private theorem derivTensor_laurentGradingMap_one_tmul (u : L) :
    derivTensor (L := L) (LaurentPolynomial K) (laurentDeriv K)
        (b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] u)) =
      -(LaurentPolynomial.T (-1) : LaurentPolynomial K) •
        b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] ⁅(b.principalCoroot : L), u⁆) := by
  conv_lhs => rw [← b.sum_gradeProj u, TensorProduct.tmul_sum]
  conv_rhs => rw [← b.sum_gradeProj u, lie_sum, TensorProduct.tmul_sum]
  rw [map_sum, map_sum, map_sum, neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hum : b.gradeProj m u ∈ b.principalGrade m := b.gradeProj_mem m u
  have h1m : (1 : LaurentPolynomial K) ⊗ₜ[K] b.gradeProj m u ∈
      b.principalGradeA (LaurentPolynomial K) m := by
    rw [b.principalGradeA_def (LaurentPolynomial K)]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hum
  have hlie_u : ⁅(b.principalCoroot : L), b.gradeProj m u⁆ = (m : K) • b.gradeProj m u :=
    b.mem_principalGrade.mp hum
  have h1m_lie : (1 : LaurentPolynomial K) ⊗ₜ[K] ((m : K) • b.gradeProj m u) ∈
      b.principalGradeA (LaurentPolynomial K) m := by
    rw [b.principalGradeA_def (LaurentPolynomial K)]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.smul_mem _ (m : K) hum)
  rw [hlie_u, b.laurentGradingMap_of_mem h1m, b.laurentGradingMap_of_mem h1m_lie,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, derivTensor_tmul, laurentDeriv_T,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
    LaurentPolynomial.smul_eq_C_mul, TensorProduct.smul_tmul', smul_eq_mul,
    ← TensorProduct.neg_tmul]
  congr 1; rw [show (-m - 1 : ℤ) = -1 + -m by omega, LaurentPolynomial.T_add (-1) (-m)]
  simp only [Int.cast_neg, map_neg]; ring

/-- **Fuchsian model evaluation on Laurent polynomials** (`\label{thm:kostant-fuchsian-model}`). -/
theorem fuchsian_diffDS_eq (x : H) :
    b.diffDSGauge (LaurentPolynomial K) (laurentDeriv K)
        (-(LaurentPolynomial.T (-1) : LaurentPolynomial K) ⊗ₜ[K] (x : L)) =
      (∑ m ∈ Finset.Icc (1 : ℤ) (b.gradeBound : ℤ),
        (LaurentPolynomial.T (-m) : LaurentPolynomial K) ⊗ₜ[K]
          b.gradeProj m (b.stationaryDSGauge x)) ∧
    b.diffDSSlice (LaurentPolynomial K) (laurentDeriv K)
        (-(LaurentPolynomial.T (-1) : LaurentPolynomial K) ⊗ₜ[K] (x : L)) =
      ∑ a : ι,
        (LaurentPolynomial.C (b.stationaryDSCoord a x) *
          LaurentPolynomial.T (-(b.kostantExponent a + 1 : ℤ))) ⊗ₜ[K]
          (b.kostantSliceBasis a : L) := by
  have hX₀ : b.stationaryDSGauge x ∈ b.posNilradical := b.stationaryDSGauge_mem x
  let X : LaurentPolynomial K ⊗[K] L :=
    b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
  let S : LaurentPolynomial K ⊗[K] L := ∑ a : ι,
    (LaurentPolynomial.C (b.stationaryDSCoord a x) *
      LaurentPolynomial.T (-(b.kostantExponent a + 1 : ℤ))) ⊗ₜ[K] (b.kostantSliceBasis a : L)
  have hX_sum : X = ∑ m ∈ Finset.Icc (1 : ℤ) (b.gradeBound : ℤ),
      (LaurentPolynomial.T (-m) : LaurentPolynomial K) ⊗ₜ[K]
        b.gradeProj m (b.stationaryDSGauge x) := by
    have hterm : ∀ m : ℤ, (LaurentPolynomial.T (-m) : LaurentPolynomial K) •
        b.gradeProjA (LaurentPolynomial K) m
          ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x) =
        (LaurentPolynomial.T (-m) : LaurentPolynomial K) ⊗ₜ[K]
          b.gradeProj m (b.stationaryDSGauge x) := fun m ↦ by
      rw [gradeProjA_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change ∑ m ∈ Finset.Icc (-(b.gradeBound : ℤ)) (b.gradeBound : ℤ), _ = _
    simp_rw [hterm]; symm
    refine Finset.sum_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) (fun m hm hnot ↦ ?_)
    rw [Finset.mem_Icc] at hm hnot
    rw [b.mem_posNilradical_iff_gradeProj.mp hX₀ m (by omega), TensorProduct.tmul_zero]
  have hX_mem : X ∈ b.posNilradicalA (LaurentPolynomial K) := by
    rw [hX_sum, b.posNilradicalA_def (LaurentPolynomial K)]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    exact Submodule.tmul_mem_baseChange_of_mem _
      (b.principalGrade_le_posNilradical hm.1 (b.gradeProj_mem m (b.stationaryDSGauge x)))
  have hS_mem : S ∈ b.kostantSliceDirA (LaurentPolynomial K) := by
    rw [b.kostantSliceDirA_def (LaurentPolynomial K)]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.tmul_mem_baseChange_of_mem _ (b.kostantSliceBasis a).2
  have hqH_mem : -(LaurentPolynomial.T (-1) : LaurentPolynomial K) ⊗ₜ[K] (x : L) ∈
      cartanA (H := H) (LaurentPolynomial K) := by
    rw [cartanA_def]; exact Submodule.tmul_mem_baseChange_of_mem _ x.2
  have had_pow : ∀ (k : ℕ) (u : L),
      ((ad (LaurentPolynomial K) (LaurentPolynomial K ⊗[K] L) X) ^ k)
        (b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] u)) =
      b.laurentGradingMap
        ((1 : LaurentPolynomial K) ⊗ₜ[K] (((ad K L (b.stationaryDSGauge x)) ^ k) u)) := fun k u ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, ad_apply, ih,
        ← b.laurentGradingMap_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  have hΨ_F : (1 : LaurentPolynomial K) ⊗ₜ[K] b.principalF =
      (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
        b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] b.principalF) := by
    have hF1 : (1 : LaurentPolynomial K) ⊗ₜ[K] b.principalF ∈
        b.principalGradeA (LaurentPolynomial K) (-1) := by
      rw [b.principalGradeA_def (LaurentPolynomial K)]
      exact Submodule.tmul_mem_baseChange_of_mem 1 b.principalF_mem_principalGrade_neg_one
    rw [b.laurentGradingMap_of_mem hF1, neg_neg, smul_smul, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, one_smul]
  have hΨ_x : -(LaurentPolynomial.T (-1) : LaurentPolynomial K) ⊗ₜ[K] (x : L) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
        b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] (-(x : L))) := by
    have hx0 : (1 : LaurentPolynomial K) ⊗ₜ[K] (-(x : L)) ∈
        b.principalGradeA (LaurentPolynomial K) 0 := by
      rw [b.principalGradeA_zero_eq (LaurentPolynomial K), cartanA_def]
      exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.neg_mem _ x.2)
    rw [b.laurentGradingMap_of_mem hx0, neg_zero, LaurentPolynomial.T_zero, one_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_neg,
      ← TensorProduct.neg_tmul]
  have hDX_pow : ∀ k : ℕ, ((ad (LaurentPolynomial K) (LaurentPolynomial K ⊗[K] L) X) ^ k)
        (derivTensor (L := L) (LaurentPolynomial K) (laurentDeriv K) X) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
        b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K]
          (((ad K L (b.stationaryDSGauge x)) ^ (k + 1)) (b.principalCoroot : L))) := fun k ↦ by
    change ((ad (LaurentPolynomial K) (LaurentPolynomial K ⊗[K] L) X) ^ k)
      (derivTensor (L := L) (LaurentPolynomial K) (laurentDeriv K)
        (b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x))) = _
    rw [b.derivTensor_laurentGradingMap_one_tmul, map_smul, neg_smul, had_pow,
      pow_succ, mul_apply_eq_comp, ad_apply,
      ← lie_skew (b.principalCoroot : L) (b.stationaryDSGauge x), map_neg,
      TensorProduct.tmul_neg, map_neg, smul_neg, neg_neg]
  have hpow_1tmul : ∀ (j : ℕ) (u : L),
      ((ad (LaurentPolynomial K) (LaurentPolynomial K ⊗[K] L)
          ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)) ^ j)
        ((1 : LaurentPolynomial K) ⊗ₜ[K] u) =
      (1 : LaurentPolynomial K) ⊗ₜ[K] (((ad K L (b.stationaryDSGauge x)) ^ j) u) := fun j u ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, ad_apply, ih,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  have hgauge_eq : b.gaugeTransform (LaurentPolynomial K) (laurentDeriv K) X
      ((1 : LaurentPolynomial K) ⊗ₜ[K] b.principalF +
        (-(LaurentPolynomial.T (-1) : LaurentPolynomial K) ⊗ₜ[K] (x : L))) =
      (1 : LaurentPolynomial K) ⊗ₜ[K] b.principalF + S := by
    have hU_eq : (1 : LaurentPolynomial K) ⊗ₜ[K] b.principalF +
        (-(LaurentPolynomial.T (-1) : LaurentPolynomial K) ⊗ₜ[K] (x : L)) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
          b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalF - (x : L))) := by
      rw [hΨ_F, hΨ_x, ← smul_add, ← map_add, ← TensorProduct.tmul_add, sub_eq_add_neg]
    rw [b.gaugeTransform_def (LaurentPolynomial K), b.expAdA_def (LaurentPolynomial K), hU_eq]
    have hsum1 : ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
        (((k.factorial : K)⁻¹ • (1 : LaurentPolynomial K)) •
          (((ad (LaurentPolynomial K) (LaurentPolynomial K ⊗[K] L) X) ^ k)
            ((LaurentPolynomial.T (-1) : LaurentPolynomial K) •
              b.laurentGradingMap ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalF - (x : L)))))) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
          b.laurentGradingMap (b.expAdA (LaurentPolynomial K)
            ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
            ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalF - (x : L)))) := by
      rw [b.expAdA_def (LaurentPolynomial K), map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, had_pow, hpow_1tmul, map_smul, smul_comm]
    have hsum2 : ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
        ((((k + 1).factorial : K)⁻¹ • (1 : LaurentPolynomial K)) •
          (((ad (LaurentPolynomial K) (LaurentPolynomial K ⊗[K] L) X) ^ k)
            (derivTensor (L := L) (LaurentPolynomial K) (laurentDeriv K) X))) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
          b.laurentGradingMap (b.expAdA (LaurentPolynomial K)
              ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
              ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalCoroot : L)) -
            (1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalCoroot : L)) := by
      have hexp_ρ : b.expAdA (LaurentPolynomial K)
          ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
          ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalCoroot : L)) -
          (1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalCoroot : L) =
          ∑ k ∈ Finset.range (2 * b.gradeBound + 1),
            ((((k + 1).factorial : K)⁻¹ • (1 : LaurentPolynomial K)) •
              ((1 : LaurentPolynomial K) ⊗ₜ[K]
                (((ad K L (b.stationaryDSGauge x)) ^ (k + 1)) (b.principalCoroot : L)))) := by
        rw [b.expAdA_def (LaurentPolynomial K), Finset.sum_range_succ']
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
          one_apply_eq_self, add_sub_cancel_right]
        have hlast : (((((2 * b.gradeBound + 1).factorial : K)⁻¹ • (1 : LaurentPolynomial K)) •
            ((1 : LaurentPolynomial K) ⊗ₜ[K] (((ad K L (b.stationaryDSGauge x)) ^
              (2 * b.gradeBound + 1)) (b.principalCoroot : L))))) = 0 := by
          rw [b.ad_pow_eq_zero_of_mem_posNilradical hX₀, LinearMap.zero_apply,
            TensorProduct.tmul_zero, smul_zero]
        rw [Finset.sum_range_succ (fun k ↦
          ((((k + 1).factorial : K)⁻¹ • (1 : LaurentPolynomial K)) •
            ((1 : LaurentPolynomial K) ⊗ₜ[K] (((ad K L (b.stationaryDSGauge x)) ^ (k + 1))
              (b.principalCoroot : L))))), hlast, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow_1tmul (k + 1)]
      rw [hexp_ρ, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hDX_pow k, map_smul, smul_comm]
    rw [hsum1, hsum2, ← smul_sub, ← map_sub]
    have hstat_K : b.expAdA K ((1 : K) ⊗ₜ[K] b.stationaryDSGauge x)
        ((1 : K) ⊗ₜ[K] (b.principalF - (x : L) - (b.principalCoroot : L))) =
        (1 : K) ⊗ₜ[K] (b.principalF - (b.principalCoroot : L) + b.stationaryDSSlice x) := by
      have hh₀ : (1 : K) ⊗ₜ[K] (-(b.principalCoroot : L)) ∈ cartanA (H := H) K := by
        rw [cartanA_def]
        exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.neg_mem _ b.principalCoroot.2)
      have hy : ∀ r : ℤ, r < 0 →
          b.gradeProjA K r ((1 : K) ⊗ₜ[K] (-(x : L) - (b.principalCoroot : L))) = 0 := fun r hr ↦ by
        rw [gradeProjA_tmul, b.gradeProj_of_mem_ne (by omega : (0 : ℤ) ≠ r)
          (by rw [b.principalGrade_zero_eq]
              exact Submodule.sub_mem _ (Submodule.neg_mem _ x.2) b.principalCoroot.2),
          TensorProduct.tmul_zero]
      have hpair := b.expAdA_stationaryDSPairAuxA K hh₀ hy
      rw [b.stationaryDSPairAuxA_K_eq x, ← TensorProduct.tmul_add] at hpair
      rw [show b.principalF - (x : L) - (b.principalCoroot : L) =
          b.principalF + (-(x : L) - (b.principalCoroot : L)) by abel, hpair,
        TensorProduct.tmul_add, TensorProduct.tmul_sub]
      simp only [TensorProduct.tmul_neg]; abel
    let ιA : K →ₐ[K] LaurentPolynomial K := Algebra.ofId K (LaurentPolynomial K)
    have hstat_A := congrArg (LinearMap.rTensor L ιA.toLinearMap) hstat_K
    rw [b.map_expAdA K ιA] at hstat_A
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hstat_A
    have hexp_sub : b.expAdA (LaurentPolynomial K)
        ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
        ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalF - (x : L))) -
        b.expAdA (LaurentPolynomial K) ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
          ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalCoroot : L)) =
        b.expAdA (LaurentPolynomial K) ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
          ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalF - (x : L) - (b.principalCoroot : L))) := by
      rw [b.expAdA_def, b.expAdA_def, b.expAdA_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, ← map_sub, ← TensorProduct.tmul_sub]
    have hinner : b.expAdA (LaurentPolynomial K)
        ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
        ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalF - (x : L))) -
        (b.expAdA (LaurentPolynomial K) ((1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSGauge x)
          ((1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalCoroot : L)) -
          (1 : LaurentPolynomial K) ⊗ₜ[K] (b.principalCoroot : L)) =
        (1 : LaurentPolynomial K) ⊗ₜ[K] b.principalF +
          (1 : LaurentPolynomial K) ⊗ₜ[K] b.stationaryDSSlice x := by
      rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc, hexp_sub, hstat_A,
        TensorProduct.tmul_add, TensorProduct.tmul_sub]; abel
    rw [hinner, map_add, smul_add, ← hΨ_F]; congr 1
    rw [← b.sum_stationaryDSCoord_smul x, TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsa : (1 : LaurentPolynomial K) ⊗ₜ[K]
        (b.stationaryDSCoord a x • (b.kostantSliceBasis a : L)) ∈
        b.principalGradeA (LaurentPolynomial K) (b.kostantExponent a : ℤ) := by
      rw [b.principalGradeA_def (LaurentPolynomial K)]
      exact Submodule.tmul_mem_baseChange_of_mem 1
        (Submodule.smul_mem _ _ (b.kostantSliceBasis_mem_principalGrade a))
    rw [b.laurentGradingMap_of_mem hsa, smul_smul, ← LaurentPolynomial.T_add,
      show (-1 + -(b.kostantExponent a : ℤ)) = -(b.kostantExponent a + 1 : ℤ) by omega,
      ← TensorProduct.smul_tmul, LaurentPolynomial.smul_eq_C_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
  have hpair := b.eq_diffDS_of_gaugeTransform_eq (LaurentPolynomial K) (laurentDeriv K)
    hqH_mem hX_mem hS_mem hgauge_eq
  rw [← hpair.1, ← hpair.2]; exact ⟨hX_sum, rfl⟩

/-- Evaluating `b.diffDSPoly a` on the Fuchsian Laurent jet yields
`C (b.stationaryDSCoord a x) * T (-(b.kostantExponent a + 1))`
(`\label{thm:kostant-fuchsian-model}`). -/
theorem aeval_diffDSPoly_laurent (x : H) (a : ι) :
    MvPolynomial.aeval
        (fun p : ι × ℕ ↦
          ((laurentDeriv K)^[p.2]) (LaurentPolynomial.C (b.cartanBasis.equivFun x p.1) *
            LaurentPolynomial.T (-1)))
        (b.diffDSPoly a) =
      LaurentPolynomial.C (b.stationaryDSCoord a x) *
        LaurentPolynomial.T (-(b.kostantExponent a + 1 : ℤ)) := by
  classical
  rw [b.aeval_diffDSPoly (LaurentPolynomial K) (laurentDeriv K)
    (fun i ↦ LaurentPolynomial.C (b.cartanBasis.equivFun x i) * LaurentPolynomial.T (-1)) a]
  have hpot : -(∑ i : ι,
      (LaurentPolynomial.C (b.cartanBasis.equivFun x i) * LaurentPolynomial.T (-1)) ⊗ₜ[K] b.h i) =
      -(LaurentPolynomial.T (-1) : LaurentPolynomial K) ⊗ₜ[K] (x : L) := by
    have hx_sum : ∑ i : ι, b.cartanBasis.equivFun x i • b.h i = (x : L) := by
      have h2 := congrArg (Submodule.subtype (H : Submodule K L)) (b.cartanBasis.sum_equivFun x)
      rw [map_sum] at h2
      exact (Finset.sum_congr rfl fun i _ ↦ by
        change _ = b.cartanBasis.equivFun x i • (b.cartanBasis i : L)
        rw [b.coe_cartanBasis]).trans h2
    rw [← hx_sum, TensorProduct.tmul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← TensorProduct.smul_tmul, LaurentPolynomial.smul_eq_C_mul]
  rw [hpot, (b.fuchsian_diffDS_eq x).2, map_sum, Finset.sum_eq_single a]
  · simp [b.kostantSliceCoordA_tmul, b.kostantSliceCoord_kostantSliceBasis]
  · intro c _ hca; simp [b.kostantSliceCoordA_tmul, b.kostantSliceCoord_kostantSliceBasis, hca]
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

/-- Scalar evaluation of `b.diffDSPoly a` on the Fuchsian jet
`(i, k) ↦ (-1)^k * k! * x_i * z^{-(k + 1)}` at any `z ≠ 0` in `K` yields
`b.stationaryDSCoord a x * z^{-(b.kostantExponent a + 1 : ℤ)}`
(`\label{thm:kostant-fuchsian-model}`). -/
theorem eval_diffDSPoly_fuchsian (x : H) (a : ι) {z : K} (hz : z ≠ 0) :
    MvPolynomial.eval
        (fun p : ι × ℕ ↦
          (-1 : K) ^ p.2 * (p.2.factorial : K) * b.cartanBasis.equivFun x p.1 *
            z ^ (-(p.2 + 1 : ℤ)))
        (b.diffDSPoly a) =
      b.stationaryDSCoord a x * z ^ (-(b.kostantExponent a + 1 : ℤ)) := by
  let u : Kˣ := Units.mk0 z hz
  let ev : LaurentPolynomial K →ₐ[K] K :=
    { LaurentPolynomial.eval₂ (RingHom.id K) u with
      commutes' := fun c ↦ LaurentPolynomial.eval₂_C (RingHom.id K) u c }
  have hev := congrArg ev (b.aeval_diffDSPoly_laurent x a)
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at hev
  have harg : (fun p : ι × ℕ ↦
      ev (((laurentDeriv K)^[p.2])
        (LaurentPolynomial.C (b.cartanBasis.equivFun x p.1) * LaurentPolynomial.T (-1)))) =
      fun p : ι × ℕ ↦
        (-1 : K) ^ p.2 * (p.2.factorial : K) * b.cartanBasis.equivFun x p.1 *
          z ^ (-(p.2 + 1 : ℤ)) := by
    ext ⟨i, k⟩; rw [iterate_laurentDeriv_C_mul_T_neg_one]
    change LaurentPolynomial.eval₂ (RingHom.id K) u _ = _
    rw [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
  rw [harg, MvPolynomial.aeval_eq_eval] at hev
  rw [hev]; change LaurentPolynomial.eval₂ (RingHom.id K) u _ = _
  rw [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]

end FuchsianModel

end LieAlgebra.Basis
