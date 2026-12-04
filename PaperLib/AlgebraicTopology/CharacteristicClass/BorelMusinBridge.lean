module

public import PaperLib.AlgebraicTopology.CharacteristicClass.DualStiefelWhitney
public import PaperLib.Geometry.Discrete.MassPartition.Defs
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import Mathlib.Algebra.CharP.Two
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Interlacing
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Fin.StrictAnti
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Borel–Musin Ideal Bridge via Complete Homogeneous Polynomials and Pieri Interlacing

Connects the mod-`2` Borel ideal `AlgebraicTopology.borelIdeal` in the dual Stiefel–Whitney
algebra `(ZMod 2)[w₁, …, wₖ]` to Musin's Stiefel truncation ideal
`PaperLib.MvPolynomial.musinIdeal` in `(ZMod 2)[x₁, …, xₖ]` via the fundamental isomorphism
`MvPolynomial.esymmAlgEquiv`:

1. **Dual Stiefel–Whitney polynomials as complete homogeneous symmetric polynomials**: identifies
   the image of `dualSWPoly k r` under `MvPolynomial.esymmAlgEquiv` with
   `MvPolynomial.hsymm (Fin k) (ZMod 2) r` by applying `PowerSeries.map` to
   `totalSWPowerSeries_mul_dualSWPowerSeries`.
2. **Integral Vandermonde, alternants, and alternating expansions**: defines the integral
   Vandermonde polynomial `AlgebraicTopology.vdmInt`, identifies it with
   `TauCeti.alternant (Fin k) ℤ (fun i ↦ k - 1 - i.1)`, reduces `vdmInt k` modulo `2` to
   `PaperLib.MvPolynomial.subsetSumFactor k 2`, and expands every `ℤ`-alternating polynomial in
   strictly decreasing `TauCeti.alternant`s.
3. **Pieri's interlacing identity and Borel–Musin bridge**: proves Pieri's rule
   `TauCeti.alternant (Fin k) ℤ θ * MvPolynomial.hsymm (Fin k) ℤ R =`
   `∑ μ ∈ pieriFinset k θ R, TauCeti.alternant (Fin k) ℤ μ`, bounds the leading exponent
   `μ ⟨0, hk⟩ ≥ R + k - 1`, and proves that whenever `k ≥ 1`, `k ≤ d`, and a symmetric
   polynomial `f` pulls back along `MvPolynomial.esymmAlgEquiv` into `borelIdeal (d + 1) k`, the
   product `PaperLib.MvPolynomial.subsetSumFactor k 2 * f` lies in
   `PaperLib.MvPolynomial.musinIdeal k d`.

## Main declarations

- `AlgebraicTopology.esymmAlgEquiv_dualSWPoly`.
- `AlgebraicTopology.vdmInt`, `AlgebraicTopology.vdmInt_def`,
  `AlgebraicTopology.vdmInt_eq_alternant`, `AlgebraicTopology.rename_vdmInt`,
  `AlgebraicTopology.map_vdmInt_eq_subsetSumFactor`,
  `AlgebraicTopology.exists_eq_sum_alternant_of_alternating`.
- `AlgebraicTopology.pieriFinset`, `AlgebraicTopology.pieriFinset_def`,
  `AlgebraicTopology.mem_pieriFinset_iff`, `AlgebraicTopology.mem_pieriFinset_iff_pos`,
  `AlgebraicTopology.alternant_mul_hsymm`,
  `AlgebraicTopology.le_head_of_mem_pieriFinset`,
  `AlgebraicTopology.map_alternant_mem_musinIdeal`,
  `AlgebraicTopology.subsetSumFactor_mul_symm_mul_hsymm_mem_musinIdeal`,
  `AlgebraicTopology.subsetSumFactor_mul_mem_musinIdeal_of_symm_mem_borelIdeal`.

## Formalization Notes

None.
-/

public section

namespace AlgebraicTopology

open MvPolynomial

/-! ### 1. Dual Stiefel–Whitney polynomials as complete homogeneous symmetric polynomials -/

/-- Under `MvPolynomial.esymmAlgEquiv`, the universal dual Stiefel–Whitney polynomial
`dualSWPoly k r` maps to `MvPolynomial.hsymm (Fin k) (ZMod 2) r`. -/
theorem esymmAlgEquiv_dualSWPoly (k r : ℕ) :
    ((MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k))
      (dualSWPoly k r)).val = MvPolynomial.hsymm (Fin k) (ZMod 2) r := by
  let φ : MvPolynomial (Fin k) (ZMod 2) →+* MvPolynomial (Fin k) (ZMod 2) :=
    ((MvPolynomial.symmetricSubalgebra (Fin k) (ZMod 2)).val.comp
      (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).toAlgHom).toRingHom
  have hφ_apply : ∀ p : MvPolynomial (Fin k) (ZMod 2),
      φ p = ((MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)) p).val :=
    fun _ ↦ rfl
  have hφ_X : ∀ j : Fin k, φ (X j) = MvPolynomial.esymm (Fin k) (ZMod 2) (j.1 + 1) := by
    intro j
    rw [hφ_apply, MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply,
      MvPolynomial.aeval_X]
  have hmap_tot : PowerSeries.map φ (totalSWPowerSeries k) =
      PowerSeries.mk (fun n ↦ MvPolynomial.esymm (Fin k) (ZMod 2) n) := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, totalSWPowerSeries_def, map_add, map_sum,
      PowerSeries.coeff_one, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      simp only [↓reduceIte, MvPolynomial.esymm_zero]
      have h0 : ∑ j : Fin k, PowerSeries.coeff 0
          (PowerSeries.C (X j : MvPolynomial (Fin k) (ZMod 2)) *
            PowerSeries.X ^ (j.1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
      rw [h0, add_zero, map_one]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      have hterm : ∀ j : Fin k,
          PowerSeries.coeff (m + 1)
            (PowerSeries.C (X j : MvPolynomial (Fin k) (ZMod 2)) *
              PowerSeries.X ^ (j.1 + 1)) =
            if j.1 = m then (X j : MvPolynomial (Fin k) (ZMod 2)) else 0 := fun j ↦ by
        rw [PowerSeries.coeff_C_mul_X_pow]
        split_ifs with hjm hjm <;> try rfl
        · omega
        · omega
      simp_rw [hterm, map_sum]
      by_cases hmk : m < k
      · have hsum : (∑ j : Fin k, φ (if j.1 = m then X j else 0)) =
            φ (X ⟨m, hmk⟩) := by
          refine (Finset.sum_eq_single ⟨m, hmk⟩ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans
            (by simp)
          intro j _ hj
          have hjne : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
          simp [hjne]
        rw [hsum, hφ_X ⟨m, hmk⟩]
      · have hsum : (∑ j : Fin k, φ (if j.1 = m then X j else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hjne : j.1 ≠ m := fun h ↦ hmk (h ▸ j.isLt)
          simp [hjne]
        have hes : MvPolynomial.esymm (Fin k) (ZMod 2) (m + 1) = 0 := by
          rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp; omega),
            Finset.sum_empty]
        rw [hsum, hes]
  have hneg : PowerSeries.mk (fun n ↦ MvPolynomial.esymm (Fin k) (ZMod 2) n) =
      PowerSeries.mk (fun n ↦ (-1 : MvPolynomial (Fin k) (ZMod 2)) ^ n *
        MvPolynomial.esymm (Fin k) (ZMod 2) n) := by
    ext n
    have h1 : (-1 : MvPolynomial (Fin k) (ZMod 2)) = 1 := by
      rw [← map_one (C : ZMod 2 →+* _), ← map_neg]
      congr 1
    simp [h1]
  have hprod_he : PowerSeries.mk (fun n ↦ MvPolynomial.hsymm (Fin k) (ZMod 2) n) *
      PowerSeries.map φ (totalSWPowerSeries k) = 1 := by
    rw [hmap_tot, hneg]
    exact TauCeti.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (ZMod 2)
  have hprod_ed : PowerSeries.map φ (totalSWPowerSeries k) *
      PowerSeries.map φ (dualSWPowerSeries k) = 1 := by
    rw [← map_mul, totalSWPowerSeries_mul_dualSWPowerSeries, map_one]
  have hser : PowerSeries.map φ (dualSWPowerSeries k) =
      PowerSeries.mk (fun n ↦ MvPolynomial.hsymm (Fin k) (ZMod 2) n) := by
    calc PowerSeries.map φ (dualSWPowerSeries k)
        = 1 * PowerSeries.map φ (dualSWPowerSeries k) := (one_mul _).symm
      _ = (PowerSeries.mk (fun n ↦ MvPolynomial.hsymm (Fin k) (ZMod 2) n) *
            PowerSeries.map φ (totalSWPowerSeries k)) *
          PowerSeries.map φ (dualSWPowerSeries k) := by rw [hprod_he]
      _ = PowerSeries.mk (fun n ↦ MvPolynomial.hsymm (Fin k) (ZMod 2) n) *
            (PowerSeries.map φ (totalSWPowerSeries k) *
              PowerSeries.map φ (dualSWPowerSeries k)) := mul_assoc _ _ _
      _ = PowerSeries.mk (fun n ↦ MvPolynomial.hsymm (Fin k) (ZMod 2) n) := by
            rw [hprod_ed, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff r) hser
  simpa only [PowerSeries.coeff_map, coeff_dualSWPowerSeries, PowerSeries.coeff_mk,
    hφ_apply] using hcoeff

/-! ### 2. Integral Vandermonde, alternants, and alternating expansions -/

/-- The integral Vandermonde polynomial `∏_{i < j} (Xᵢ - Xⱼ)` in `ℤ[x₀, …, x_{k-1}]`. -/
noncomputable def vdmInt (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j)

/-- Definitional unfolding of `AlgebraicTopology.vdmInt`. -/
theorem vdmInt_def (k : ℕ) :
    vdmInt k = ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) := by
  rfl

/-- The integral Vandermonde polynomial `vdmInt k` is the alternant of the decreasing staircase
`(k - 1, k - 2, …, 0)`. -/
theorem vdmInt_eq_alternant (k : ℕ) :
    vdmInt k = TauCeti.alternant (Fin k) ℤ (fun i : Fin k ↦ k - 1 - i.1) := by
  let rev : Equiv.Perm (Fin k) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev_alt : MvPolynomial.rename rev (TauCeti.alternant (Fin k) ℤ (fun j ↦ (j : ℕ))) =
      TauCeti.alternant (Fin k) ℤ (fun i : Fin k ↦ k - 1 - i.1) := by
    rw [TauCeti.rename_alternant, ← TauCeti.alternant_comp_perm]
    congr 1
    funext i
    simp [rev, Fin.val_rev]
    omega
  rw [← hrev_alt, TauCeti.alternant_fin_val_eq_vandermonde, vdmInt_def, map_prod]
  simp_rw [map_prod, map_sub, rename_X]
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨rev p.2, rev p.1⟩) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ hpq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ by simp [rev])
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_Ioi,
      true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · have h2 : rev p₁.2 = rev p₂.2 := congrArg Sigma.fst hpq
    have h1 : rev p₁.1 = rev p₂.1 := by
      simpa only [rev] using congrArg Sigma.snd hpq
    exact Sigma.ext (rev.injective h1) (by simpa using rev.injective h2)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
    refine ⟨⟨rev q.2, rev q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact Fin.rev_lt_rev.mpr (by simpa [rev] using hq)
    · ext <;> simp [rev]

/-- Permuting the variables of `AlgebraicTopology.vdmInt k` scales it by the sign of the
permutation. -/
theorem rename_vdmInt (k : ℕ) (τ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename τ (vdmInt k) = (Equiv.Perm.sign τ : ℤ) • vdmInt k := by
  rw [vdmInt_eq_alternant, TauCeti.rename_alternant, Units.smul_def]

/-- Modulo `2`, `AlgebraicTopology.vdmInt k` reduces to
`PaperLib.MvPolynomial.subsetSumFactor k 2`. -/
theorem map_vdmInt_eq_subsetSumFactor (k : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod 2)) (vdmInt k) =
      PaperLib.MvPolynomial.subsetSumFactor k 2 := by
  classical
  rw [vdmInt_def, PaperLib.MvPolynomial.subsetSumFactor_def, map_prod]
  simp_rw [map_prod, map_sub, map_X]
  have hneg : ∀ (i j : Fin k),
      (X i - X j : MvPolynomial (Fin k) (ZMod 2)) = X i + X j := fun i j ↦ by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  simp_rw [hneg]
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin k)))
    (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_) (fun I hI ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp hq
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin k)) := hpq ▸ Finset.mem_insert_self _ _
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin k)) :=
      hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hq1 : q.1 ∈ ({p.1, p.2} : Finset (Fin k)) := hpq.symm ▸ Finset.mem_insert_self _ _
    have hq2 : q.2 ∈ ({p.1, p.2} : Finset (Fin k)) :=
      hpq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1 hq2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;>
      rcases hq1 with h3 | h3 <;> rcases hq2 with h4 | h4 <;>
      first | (exfalso; omega) | exact Sigma.ext (by omega) (by simp; omega)
  · rw [Finset.mem_powersetCard] at hI
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hI.2
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt⟩⟩, rfl⟩
    · refine ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt⟩⟩, ?_⟩
      exact Finset.pair_comm y x
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    exact (Finset.sum_pair hp.ne).symm

/-- Every `ℤ`-alternating polynomial in `k` variables is a `ℤ`-linear combination of alternants
`TauCeti.alternant (Fin k) ℤ θ` with strictly decreasing exponent tuples `θ`. -/
theorem exists_eq_sum_alternant_of_alternating {k : ℕ} {g : MvPolynomial (Fin k) ℤ}
    (hg : ∀ σ : Equiv.Perm (Fin k), MvPolynomial.rename σ g = (Equiv.Perm.sign σ : ℤ) • g) :
    ∃ (S : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℤ),
      (∀ θ ∈ S, StrictAnti θ) ∧ g = ∑ θ ∈ S, c θ • TauCeti.alternant (Fin k) ℤ θ := by
  classical
  let S : Finset (Fin k → ℕ) :=
    (g.support.image fun α : Fin k →₀ ℕ ↦ (α : Fin k → ℕ)).filter StrictAnti
  let c : (Fin k → ℕ) → ℤ := fun θ ↦ g.coeff (Finsupp.equivFunOnFinite.symm θ)
  refine ⟨S, c, fun θ hθ ↦ (Finset.mem_filter.mp hθ).2, ?_⟩
  have hcoeff_perm : ∀ (α : Fin k →₀ ℕ) (τ : Equiv.Perm (Fin k)),
      g.coeff (α.mapDomain τ) = (Equiv.Perm.sign τ : ℤ) * g.coeff α := fun α τ ↦ by
    have h1 : (MvPolynomial.rename τ g).coeff (α.mapDomain τ) = g.coeff α :=
      MvPolynomial.coeff_rename_mapDomain τ τ.injective g α
    rw [hg τ, MvPolynomial.coeff_smul, smul_eq_mul] at h1
    have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    calc g.coeff (α.mapDomain τ)
        = ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) * g.coeff (α.mapDomain τ) := by
          rw [hsq, one_mul]
      _ = (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign τ : ℤ) * g.coeff (α.mapDomain τ)) :=
          mul_assoc _ _ _
      _ = (Equiv.Perm.sign τ : ℤ) * g.coeff α := by rw [h1]
  have hcoeff_eq_zero : ∀ α : Fin k →₀ ℕ,
      ¬ Function.Injective (α : Fin k → ℕ) → g.coeff α = 0 := fun α hninj ↦ by
    simp only [Function.Injective, not_forall] at hninj
    obtain ⟨i, j, hij, hne⟩ := hninj
    have hmap : α.mapDomain (Equiv.swap i j) = α := by
      ext m
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
      rcases eq_or_ne m i with rfl | hmi
      · simpa [Equiv.swap_apply_left] using hij.symm
      · rcases eq_or_ne m j with rfl | hmj
        · simpa [Equiv.swap_apply_right] using hij
        · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
    have hperm := hcoeff_perm α (Equiv.swap i j)
    rw [hmap, Equiv.Perm.sign_swap hne] at hperm
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at hperm
    omega
  ext α
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hinj : Function.Injective (α : Fin k → ℕ)
  · let τ₀ : Equiv.Perm (Fin k) := Tuple.sortDesc (α : Fin k → ℕ)
    let θ₀ : Fin k → ℕ := (α : Fin k → ℕ) ∘ τ₀
    have hθ₀ : StrictAnti θ₀ := hinj.strictAnti_sortDesc
    have hmapα : Finsupp.equivFunOnFinite.symm θ₀ = α.mapDomain ⇑τ₀⁻¹ := by
      ext i
      simp [θ₀]
    have hα_form : α = Finsupp.equivFunOnFinite.symm (θ₀ ∘ ⇑τ₀⁻¹) := by
      ext i
      simp [θ₀]
    have halt_other : ∀ θ ∈ S, θ ≠ θ₀ →
        (TauCeti.alternant (Fin k) ℤ θ).coeff α = 0 := fun θ hθ hne ↦ by
      rw [TauCeti.coeff_alternant]
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      rw [Finset.mem_filter] at hρ
      have hρ_strict : StrictAnti ((α : Fin k → ℕ) ∘ ⇑ρ) := by
        rw [hρ.2]
        exact (Finset.mem_filter.mp hθ).2
      have heq : ρ = τ₀ := hρ_strict.perm_eq hθ₀
      exact absurd (by rw [← hρ.2, heq]) hne
    have halt_self : (TauCeti.alternant (Fin k) ℤ θ₀).coeff α =
        (Equiv.Perm.sign τ₀ : ℤ) := by
      conv_lhs => rw [hα_form]
      rw [TauCeti.coeff_alternant_of_injective hθ₀.injective τ₀⁻¹, Equiv.Perm.sign_inv]
      norm_cast
    by_cases hga : g.coeff α = 0
    · rw [hga]
      symm
      refine Finset.sum_eq_zero fun θ hθ ↦ ?_
      by_cases hθeq : θ = θ₀
      · subst hθeq
        have hc0 : c θ₀ = 0 := by
          rw [show c θ₀ = g.coeff (Finsupp.equivFunOnFinite.symm θ₀) from rfl,
            hmapα, hcoeff_perm, hga, mul_zero]
        rw [hc0, zero_mul]
      · rw [halt_other θ hθ hθeq, mul_zero]
    · have hc_ne : g.coeff (Finsupp.equivFunOnFinite.symm θ₀) ≠ 0 := by
        rw [hmapα, hcoeff_perm, Equiv.Perm.sign_inv]
        intro h0
        rcases mul_eq_zero.mp h0 with hs | hg0
        · rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with hs1 | hs1 <;>
            simp [hs1] at hs
        · exact hga hg0
      have hθ₀S : θ₀ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm θ₀,
          MvPolynomial.mem_support_iff.mpr hc_ne, rfl⟩, hθ₀⟩
      rw [Finset.sum_eq_single θ₀ (fun θ hθ hne ↦ by rw [halt_other θ hθ hne, mul_zero])
        (fun hnot ↦ absurd hθ₀S hnot)]
      rw [halt_self, show c θ₀ = g.coeff (Finsupp.equivFunOnFinite.symm θ₀) from rfl,
        hmapα, hcoeff_perm, Equiv.Perm.sign_inv]
      have hsq : (Equiv.Perm.sign τ₀ : ℤ) * (Equiv.Perm.sign τ₀ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with hs1 | hs1 <;> simp [hs1]
      calc g.coeff α
          = 1 * g.coeff α := (one_mul _).symm
        _ = ((Equiv.Perm.sign τ₀ : ℤ) * (Equiv.Perm.sign τ₀ : ℤ)) * g.coeff α := by rw [hsq]
        _ = (Equiv.Perm.sign τ₀ : ℤ) * g.coeff α * (Equiv.Perm.sign τ₀ : ℤ) := by ring
  · rw [hcoeff_eq_zero α hinj]
    symm
    refine Finset.sum_eq_zero fun θ hθ ↦ ?_
    have hα_coeff0 : (TauCeti.alternant (Fin k) ℤ θ).coeff α = 0 := by
      rw [TauCeti.coeff_alternant]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      rw [Finset.mem_filter] at hτ
      exfalso
      apply hinj
      have hinj_comp : Function.Injective ((α : Fin k → ℕ) ∘ ⇑τ) := by
        rw [hτ.2]
        exact (Finset.mem_filter.mp hθ).2.injective
      intro a b hab
      have h' := hinj_comp (by simp only [Function.comp_apply, Equiv.apply_symm_apply, hab] :
        ((α : Fin k → ℕ) ∘ ⇑τ) (τ.symm a) = ((α : Fin k → ℕ) ∘ ⇑τ) (τ.symm b))
      exact τ.symm.injective h'
    rw [hα_coeff0, mul_zero]

/-! ### 3. Pieri's interlacing identity, head bound, and Borel–Musin bridge -/

/-- The finite set of interlacing exponent tuples `μ : Fin k → ℕ` appearing in Pieri's expansion of
`TauCeti.alternant (Fin k) ℤ θ * MvPolynomial.hsymm (Fin k) ℤ R`. -/
def pieriFinset (k : ℕ) (θ : Fin k → ℕ) (R : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.piAntidiag (Finset.univ : Finset (Fin k)) (R + ∑ i : Fin k, θ i)).filter
    fun μ ↦ (∀ j : Fin k, θ j ≤ μ j) ∧
      ∀ j : Fin k, (hj : 0 < j.1) →
        μ j < θ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- Definitional unfolding of `AlgebraicTopology.pieriFinset`. -/
theorem pieriFinset_def (k : ℕ) (θ : Fin k → ℕ) (R : ℕ) :
    pieriFinset k θ R =
      (Finset.piAntidiag (Finset.univ : Finset (Fin k)) (R + ∑ i : Fin k, θ i)).filter
        fun μ ↦ (∀ j : Fin k, θ j ≤ μ j) ∧
          ∀ j : Fin k, (hj : 0 < j.1) →
            μ j < θ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
  rfl

/-- Membership characterization for `AlgebraicTopology.pieriFinset`. -/
@[simp, grind =]
theorem mem_pieriFinset_iff {k : ℕ} {θ : Fin k → ℕ} {R : ℕ} {μ : Fin k → ℕ} :
    μ ∈ pieriFinset k θ R ↔
      (∑ i : Fin k, μ i = R + ∑ i : Fin k, θ i) ∧
        (∀ j : Fin k, θ j ≤ μ j) ∧
        (∀ j : Fin k, (hj : 0 < j.1) →
          μ j < θ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) := by
  rw [pieriFinset_def, Finset.mem_filter, Finset.mem_piAntidiag]
  simp only [Finset.mem_univ, implies_true, and_true]

/-- Membership characterization for `AlgebraicTopology.pieriFinset` separating index `0` when
`0 < k`. -/
theorem mem_pieriFinset_iff_pos {k : ℕ} (hk : 0 < k) {θ : Fin k → ℕ} {R : ℕ} {μ : Fin k → ℕ} :
    μ ∈ pieriFinset k θ R ↔
      (∑ i : Fin k, μ i = R + ∑ i : Fin k, θ i) ∧
        θ ⟨0, hk⟩ ≤ μ ⟨0, hk⟩ ∧
        ∀ j : Fin k, (hj : 0 < j.1) →
          θ j ≤ μ j ∧ μ j < θ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
  rw [mem_pieriFinset_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hle, hlt⟩ ↦ ⟨hle ⟨0, hk⟩, fun j hj ↦ ⟨hle j, hlt j hj⟩⟩,
    fun ⟨h0, hrest⟩ ↦ ⟨fun j ↦ ?_, fun j hj ↦ (hrest j hj).2⟩⟩
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · convert h0 using 2 <;> exact Fin.ext hj0
  · exact (hrest j hjpos).1

private lemma strictAnti_of_mem_pieriFinset {k : ℕ} {θ : Fin k → ℕ} {R : ℕ} {μ : Fin k → ℕ}
    (hμ : μ ∈ pieriFinset k θ R) : StrictAnti μ := by
  rw [mem_pieriFinset_iff] at hμ
  have hstep : ∀ (m : ℕ) (hm : m + 1 < k),
      μ ⟨m + 1, hm⟩ < μ ⟨m, Nat.lt_of_succ_lt hm⟩ := fun m hm ↦ by
    have hlt := hμ.2.2 ⟨m + 1, hm⟩ (Nat.succ_pos m)
    have hle := hμ.2.1 ⟨m, Nat.lt_of_succ_lt hm⟩
    exact lt_of_lt_of_le (by simpa using hlt) hle
  intro i j hij
  have hchain : ∀ n, i.1 + 1 ≤ n → ∀ hnk : n < k, μ ⟨n, hnk⟩ < μ i := by
    intro n hn
    induction hn with
    | refl => intro hnk; exact hstep i.1 hnk
    | step _ ih => intro hnk; exact lt_trans (hstep _ hnk) (ih (Nat.lt_of_succ_lt hnk))
  exact hchain j.1 (Fin.lt_def.mp hij) j.isLt

/-- **Pieri's interlacing identity over `ℤ`**: for strictly decreasing `θ : Fin k → ℕ`,
`TauCeti.alternant (Fin k) ℤ θ * MvPolynomial.hsymm (Fin k) ℤ R` expands as the unweighted sum
of `TauCeti.alternant (Fin k) ℤ μ` over all `μ ∈ pieriFinset k θ R`. -/
theorem alternant_mul_hsymm {k : ℕ} {θ : Fin k → ℕ} (hθ : StrictAnti θ) (R : ℕ) :
    TauCeti.alternant (Fin k) ℤ θ * MvPolynomial.hsymm (Fin k) ℤ R =
      ∑ μ ∈ pieriFinset k θ R, TauCeti.alternant (Fin k) ℤ μ := by
  classical
  obtain ⟨ν, hνcol, hνβ⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hθ
  have hθ_eq : θ = fun j : Fin k ↦ ν.betaNumber k j := funext fun j ↦ (hνβ j).symm
  rw [mul_comm]
  conv_lhs => rw [hθ_eq]
  rw [TauCeti.hsymm_mul_alternant_betaNumber (R := ℤ) ν hνcol R]
  refine Finset.sum_bij (fun μ _ j ↦ (YoungDiagram.ofPartition μ).betaNumber k j)
    (fun μ hμ ↦ ?_) (fun μ₁ hμ₁ μ₂ hμ₂ h ↦ ?_) (fun μf hμf ↦ ?_) (fun μ _ ↦ rfl)
  · obtain ⟨hint, hμcol⟩ := (Finset.mem_filter.mp hμ).2
    rw [mem_pieriFinset_iff]
    refine ⟨?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · have hθsum : ∑ i : Fin k, θ i = ∑ i : Fin k, ν.betaNumber k i := by
        simp_rw [hνβ]
      rw [hθsum, YoungDiagram.sum_betaNumber _ hμcol, YoungDiagram.sum_betaNumber _ hνcol,
        YoungDiagram.card_ofPartition]
      omega
    · rw [← hνβ j, YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]
      exact Nat.add_le_add_right (hint.rowLen_le j.1) _
    · rw [← hνβ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩,
        YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]
      have hrow : (YoungDiagram.ofPartition μ).rowLen j.1 ≤ ν.rowLen (j.1 - 1) := by
        simpa only [Nat.sub_add_cancel hj] using hint.rowLen_succ_le (j.1 - 1)
      have hjlt : j.1 < k := j.isLt
      dsimp only
      omega
  · have h₁ : (YoungDiagram.ofPartition μ₁).colLen 0 ≤ k := (Finset.mem_filter.mp hμ₁).2.2
    have h₂ : (YoungDiagram.ofPartition μ₂).colLen 0 ≤ k := (Finset.mem_filter.mp hμ₂).2.2
    exact YoungDiagram.ofPartition_injective
      (YoungDiagram.eq_of_betaNumber_eq h₁ h₂ fun i hi ↦ congrFun h ⟨i, hi⟩)
  · have hμf_strict : StrictAnti μf := strictAnti_of_mem_pieriFinset hμf
    obtain ⟨Y, hYcol, hYβ⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hμf_strict
    have hμf_mem := mem_pieriFinset_iff.mp hμf
    have hcard : Y.card = ν.card + R := by
      have hsumY := Y.sum_betaNumber hYcol
      have hsumν := ν.sum_betaNumber hνcol
      have hsum_eq : ∑ j : Fin k, Y.betaNumber k j = R + ∑ j : Fin k, ν.betaNumber k j := by
        simp_rw [hYβ, hνβ]
        exact hμf_mem.1
      omega
    refine ⟨Y.toPartition hcard, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.interlacedBy_iff]
      intro i
      refine ⟨?_, ?_⟩
      · by_cases hi : i + 1 < k
        · have hlt := hμf_mem.2.2 ⟨i + 1, hi⟩ (Nat.succ_pos i)
          have hid : (⟨(⟨i + 1, hi⟩ : Fin k).1 - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi⟩ : Fin k) = ⟨i, Nat.lt_of_succ_lt hi⟩ :=
            Fin.ext (by simp)
          rw [hid, ← hYβ ⟨i + 1, hi⟩, ← hνβ ⟨i, Nat.lt_of_succ_lt hi⟩,
            YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def] at hlt
          dsimp only at hlt
          omega
        · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hYcol.trans (Nat.not_lt.mp hi))]
          exact Nat.zero_le _
      · by_cases hi : i < k
        · have hle := hμf_mem.2.1 ⟨i, hi⟩
          rw [← hYβ ⟨i, hi⟩, ← hνβ ⟨i, hi⟩,
            YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def] at hle
          dsimp only at hle
          omega
        · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hνcol.trans (Nat.not_lt.mp hi))]
          exact Nat.zero_le _
    · rwa [YoungDiagram.ofPartition_toPartition]
    · funext j
      rw [YoungDiagram.ofPartition_toPartition, hYβ j]

/-- For `1 ≤ k`, every `μ ∈ pieriFinset k θ R` satisfies `R + k - 1 ≤ μ ⟨0, hk⟩`. -/
theorem le_head_of_mem_pieriFinset {k : ℕ} (hk : 1 ≤ k) {θ : Fin k → ℕ}
    {R : ℕ} {μ : Fin k → ℕ} (hμ : μ ∈ pieriFinset k θ R) :
    R + k - 1 ≤ μ ⟨0, hk⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [mem_pieriFinset_iff] at hμ
  have hsum_μ : ∑ i : Fin (m + 1), μ i = μ 0 + ∑ j : Fin m, μ j.succ := Fin.sum_univ_succ μ
  have hsum_θ : ∑ i : Fin (m + 1), θ i =
      (∑ j : Fin m, θ j.castSucc) + θ (Fin.last m) := Fin.sum_univ_castSucc θ
  have hlt_step : ∀ j : Fin m, μ j.succ + 1 ≤ θ j.castSucc := fun j ↦ by
    have h := hμ.2.2 j.succ (by simp)
    have hid : (⟨j.succ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.succ.isLt⟩ :
        Fin (m + 1)) = j.castSucc := Fin.ext (by simp)
    rw [hid] at h
    exact h
  have hsum_le : (∑ j : Fin m, μ j.succ) + m ≤ ∑ j : Fin m, θ j.castSucc := by
    calc (∑ j : Fin m, μ j.succ) + m
        = ∑ j : Fin m, (μ j.succ + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
      _ ≤ ∑ j : Fin m, θ j.castSucc := Finset.sum_le_sum fun j _ ↦ hlt_step j
  have htotal : μ 0 + ∑ j : Fin m, μ j.succ =
      R + ((∑ j : Fin m, θ j.castSucc) + θ (Fin.last m)) := by
    rw [← hsum_μ, ← hsum_θ, hμ.1]
  have hzero_eq : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
  rw [hzero_eq]
  omega

/-- If `μ ⟨0, hk⟩ ≥ d + 1`, then the mod-`2` reduction of `TauCeti.alternant (Fin k) ℤ μ` lies
in `PaperLib.MvPolynomial.musinIdeal k d`. -/
theorem map_alternant_mem_musinIdeal {k d : ℕ} (hk : 1 ≤ k) {μ : Fin k → ℕ}
    (hμ : d + 1 ≤ μ ⟨0, hk⟩) :
    MvPolynomial.map (Int.castRingHom (ZMod 2)) (TauCeti.alternant (Fin k) ℤ μ) ∈
      PaperLib.MvPolynomial.musinIdeal k d := by
  rw [PaperLib.MvPolynomial.mem_musinIdeal_iff]
  intro α hα
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hα
  have hα_int : (TauCeti.alternant (Fin k) ℤ μ).coeff α ≠ 0 :=
    fun h0 ↦ hα (by rw [h0, map_zero])
  rw [TauCeti.alternant_eq_sum, MvPolynomial.coeff_sum] at hα_int
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα_int
  have hmon : (∏ i : Fin k, (X (σ i) : MvPolynomial (Fin k) ℤ) ^ μ i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ μ (σ⁻¹ i)) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    calc (∏ i : Fin k, (X (σ i) : MvPolynomial (Fin k) ℤ) ^ μ i)
        = ∏ i : Fin k, (X (σ i) : MvPolynomial (Fin k) ℤ) ^ μ (σ⁻¹ (σ i)) := by simp
      _ = ∏ j : Fin k, (X j : MvPolynomial (Fin k) ℤ) ^ μ (σ⁻¹ j) :=
          Equiv.prod_comp σ fun j ↦ (X j : MvPolynomial (Fin k) ℤ) ^ μ (σ⁻¹ j)
      _ = (Finsupp.equivFunOnFinite.symm fun i ↦ μ (σ⁻¹ i)).prod
            (fun i a ↦ (X i : MvPolynomial (Fin k) ℤ) ^ a) := by
          rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
          simp
  rw [MvPolynomial.coeff_smul, Units.smul_def, smul_eq_mul, hmon,
    MvPolynomial.coeff_monomial] at hσ
  have heq : Finsupp.equivFunOnFinite.symm (fun i ↦ μ (σ⁻¹ i)) = α := by
    split_ifs at hσ with h
    · exact h
    · rw [mul_zero] at hσ
      exact absurd rfl hσ
  refine ⟨σ ⟨0, hk⟩, ?_⟩
  have hαi : α (σ ⟨0, hk⟩) = μ ⟨0, hk⟩ := by
    rw [← heq]
    simp
  rw [hαi]
  omega

/-- Whenever `1 ≤ k`, `k ≤ d`, `d + 2 - k ≤ R`, and `f ∈ (ZMod 2)[x₀, …, x_{k-1}]` is symmetric,
the product `PaperLib.MvPolynomial.subsetSumFactor k 2 * f * MvPolynomial.hsymm (Fin k) (ZMod 2) R`
lies in `PaperLib.MvPolynomial.musinIdeal k d`. -/
theorem subsetSumFactor_mul_symm_mul_hsymm_mem_musinIdeal {k d R : ℕ}
    (hk : 1 ≤ k) (hkd : k ≤ d) (hR : d + 2 - k ≤ R)
    {f : MvPolynomial (Fin k) (ZMod 2)} (hf : f.IsSymmetric) :
    PaperLib.MvPolynomial.subsetSumFactor k 2 * f * MvPolynomial.hsymm (Fin k) (ZMod 2) R ∈
      PaperLib.MvPolynomial.musinIdeal k d := by
  classical
  let fℤ : MvPolynomial (Fin k) ℤ := ∑ α ∈ f.support, MvPolynomial.monomial α 1
  have hfℤ_map : MvPolynomial.map (Int.castRingHom (ZMod 2)) fℤ = f := by
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hc : f.coeff α = 1 := by
      have hne := MvPolynomial.mem_support_iff.mp hα
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (f.coeff α) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    rw [MvPolynomial.map_monomial, map_one, hc]
  have hfℤ_symm : ∀ σ : Equiv.Perm (Fin k), MvPolynomial.rename σ fℤ = fℤ := fun σ ↦ by
    rw [map_sum]
    refine Finset.sum_nbij' (fun α ↦ α.mapDomain ⇑σ) (fun α ↦ α.mapDomain ⇑σ⁻¹)
      (fun α hα ↦ ?_) (fun α hα ↦ ?_) (fun α _ ↦ ?_) (fun α _ ↦ ?_) (fun α _ ↦ ?_)
    · rw [MvPolynomial.mem_support_iff] at hα ⊢
      have hcoeff : f.coeff (α.mapDomain ⇑σ) = f.coeff α := by
        conv_rhs => rw [← MvPolynomial.coeff_rename_mapDomain ⇑σ σ.injective f α, hf σ]
      rwa [hcoeff]
    · rw [MvPolynomial.mem_support_iff] at hα ⊢
      have hcoeff : f.coeff (α.mapDomain ⇑σ⁻¹) = f.coeff α := by
        conv_rhs => rw [← MvPolynomial.coeff_rename_mapDomain ⇑σ⁻¹ (σ⁻¹).injective
          f α, hf σ⁻¹]
      rwa [hcoeff]
    · ext i
      simp
    · ext i
      simp
    · rw [MvPolynomial.rename_monomial]
  have hg_alt : ∀ σ : Equiv.Perm (Fin k),
      MvPolynomial.rename σ (vdmInt k * fℤ) = (Equiv.Perm.sign σ : ℤ) • (vdmInt k * fℤ) := by
    intro σ
    rw [map_mul, rename_vdmInt, hfℤ_symm σ, smul_mul_assoc]
  obtain ⟨S, c, hS, hdecomp⟩ := exists_eq_sum_alternant_of_alternating hg_alt
  have hprod_int : vdmInt k * fℤ * MvPolynomial.hsymm (Fin k) ℤ R =
      ∑ θ ∈ S, (c θ : MvPolynomial (Fin k) ℤ) *
        ∑ μ ∈ pieriFinset k θ R, TauCeti.alternant (Fin k) ℤ μ := by
    rw [hdecomp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    rw [smul_mul_assoc, zsmul_eq_mul, alternant_mul_hsymm (hS θ hθ) R]
  have hprod_mod :
      PaperLib.MvPolynomial.subsetSumFactor k 2 * f * MvPolynomial.hsymm (Fin k) (ZMod 2) R =
      ∑ θ ∈ S, ((c θ : ℤ) : MvPolynomial (Fin k) (ZMod 2)) *
        ∑ μ ∈ pieriFinset k θ R,
          MvPolynomial.map (Int.castRingHom (ZMod 2)) (TauCeti.alternant (Fin k) ℤ μ) := by
    rw [← map_vdmInt_eq_subsetSumFactor, ← hfℤ_map,
      ← MvPolynomial.map_hsymm (Fin k) ℤ R (Int.castRingHom (ZMod 2)),
      ← map_mul, ← map_mul, hprod_int, map_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [map_mul, map_intCast, map_sum]
  rw [hprod_mod]
  refine Ideal.sum_mem _ fun θ _ ↦ Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun μ hμ ↦ ?_)
  have hhead : d + 1 ≤ μ ⟨0, hk⟩ := by
    have hle := le_head_of_mem_pieriFinset hk hμ
    omega
  exact map_alternant_mem_musinIdeal hk hhead

/-- **Main Borel–Musin bridge theorem**: if `1 ≤ k ≤ d` and `f ∈ (ZMod 2)[x₀, …, x_{k-1}]` is a
symmetric polynomial whose pullback along `MvPolynomial.esymmAlgEquiv` lies in
`borelIdeal (d + 1) k`, then `PaperLib.MvPolynomial.subsetSumFactor k 2 * f` lies in
`PaperLib.MvPolynomial.musinIdeal k d`. -/
theorem subsetSumFactor_mul_mem_musinIdeal_of_symm_mem_borelIdeal
    {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {f : MvPolynomial (Fin k) (ZMod 2)}
    (hf : f ∈ MvPolynomial.symmetricSubalgebra (Fin k) (ZMod 2))
    (hs : (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).symm ⟨f, hf⟩ ∈
      borelIdeal (d + 1) k) :
    PaperLib.MvPolynomial.subsetSumFactor k 2 * f ∈ PaperLib.MvPolynomial.musinIdeal k d := by
  let E := MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)
  rw [borelIdeal_def, borelIdealOfCodim_def, Ideal.mem_span_range_iff_exists_fun] at hs
  obtain ⟨q, hq⟩ := hs
  have hf_eq : f = ∑ j : Fin k, (E (q j)).val *
      MvPolynomial.hsymm (Fin k) (ZMod 2) ((d + 1 - k) + 1 + j.1) := by
    have hE := congrArg (fun x ↦ (E x).val) hq
    dsimp only [E] at hE
    simp only [AlgEquiv.apply_symm_apply, map_sum, AddSubmonoidClass.coe_finsetSum,
      map_mul, Subalgebra.coe_mul, esymmAlgEquiv_dualSWPoly] at hE
    exact hE.symm
  rw [hf_eq, Finset.mul_sum]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  rw [← mul_assoc]
  exact subsetSumFactor_mul_symm_mul_hsymm_mem_musinIdeal
    hk hkd (by omega) (E (q j)).2

end AlgebraicTopology
