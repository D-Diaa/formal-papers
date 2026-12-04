/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

import TauCeti.RingTheory.Huber.LaurentSeries
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Classification and Rigidity of Continuous Endomorphisms and Automorphisms of `K⸨X⸩`

Over a field `K`, equip `K⸨X⸩` with its `X`-adic valuation topology (`LaurentSeries.valued`).
In contrast to `K⟦X⟧` (where every `K`-algebra endomorphism is automatically continuous and given
by substitution), `K⸨X⸩` is a transcendental field extension of `K` admitting discontinuous
algebra automorphisms. Working under standard Lean axioms, this module establishes the complete
topological classification and automatic rigidity of continuous `K`-algebra endomorphisms and
automorphisms of `K⸨X⸩`:

1. **Continuous endomorphisms (`PaperLib.LaurentSeries.continuous_algHom_tfae`)**: a `K`-algebra
   endomorphism `ψ : K⸨X⸩ →ₐ[K] K⸨X⸩` is continuous iff it maps `powerSeries_as_subring K`
   (equivalently `lattice K K 0`) into itself with `Valued.v (ψ (single 1 1)) < 1`, iff
   `ψ = TauCeti.LaurentSeries.substAlgHom hφ hφ₀` for a unique nonzero `φ : K⟦X⟧` with zero
   constant coefficient.
2. **Continuous automorphisms and automatic rigidity
   (`PaperLib.LaurentSeries.continuous_algEquiv_tfae`)**: for a `K`-algebra automorphism
   `σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩`, continuity of `σ` alone automatically implies continuity of `σ.symm`
   (homeomorphism rigidity), `X`-adic valuation and `orderTop` isometry rigidity, surjectivity
   onto the valuation subring `powerSeries_as_subring K`, and unique representation
   `σ = TauCeti.LaurentSeries.substAlgEquiv φ` for `φ : TauCeti.FormalCoordinate K`.
3. **Group isomorphism (`PaperLib.FormalCoordinate.continuousLaurentAutMulEquiv`)**:
   `φ ↦ op (substAlgEquiv φ)` gives a canonical group isomorphism
   `TauCeti.FormalCoordinate K ≃* (PaperLib.LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ`.

## Main definitions

* `PaperLib.LaurentSeries.continuousLaurentAutSubgroup`: subgroup of continuous `K`-algebra
  automorphisms of `K⸨X⸩`.
* `PaperLib.FormalCoordinate.continuousLaurentAutMulEquiv`: canonical group isomorphism
  `TauCeti.FormalCoordinate K ≃* (PaperLib.LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ`.

## Main results

* `PaperLib.LaurentSeries.continuous_algHom_tfae`,
  `PaperLib.LaurentSeries.continuous_algHom_iff_existsUnique_substAlgHom`: `TFAE` and `∃!`
  characterization of continuous `K`-algebra endomorphisms of `K⸨X⸩`.
* `PaperLib.LaurentSeries.substAlgEquiv_injective`,
  `PaperLib.LaurentSeries.continuous_algEquiv_tfae`,
  `PaperLib.LaurentSeries.continuous_algEquiv_iff_existsUnique_substAlgEquiv`,
  `PaperLib.LaurentSeries.continuous_symm_of_continuous_algEquiv`,
  `PaperLib.LaurentSeries.valuation_eq_of_continuous_algEquiv`: injectivity of `substAlgEquiv`,
  `TFAE`, `∃!`, automatic homeomorphism rigidity, and automatic isometry rigidity for continuous
  automorphisms of `K⸨X⸩`.
* `PaperLib.LaurentSeries.mem_continuousLaurentAutSubgroup_iff`: membership characterization for
  `continuousLaurentAutSubgroup K`.
* `PaperLib.FormalCoordinate.coe_unop_continuousLaurentAutMulEquiv`,
  `PaperLib.FormalCoordinate.substAlgEquiv_continuousLaurentAutMulEquiv_symm`,
  `PaperLib.FormalCoordinate.coe_toPowerSeries_continuousLaurentAutMulEquiv_symm`: evaluation API
  for `continuousLaurentAutMulEquiv` and its inverse.
* `PaperLib.LaurentSeries.continuous_not_surjective_subst_X_sq_rat`,
  `PaperLib.LaurentSeries.nontrivial_continuousLaurentAutSubgroup_rat`: concrete separating and
  nontriviality realizations over `ℚ`.

## References

* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 1--4, doi:10.1017/cbo9781139171885.
* [N. Bourbaki, *Commutative Algebra. Chapters 1--7*][bourbaki1989b] (1989), Elements of
  Mathematics, Ch. III, §2; Ch. VI, §§1--3, ISBN 3-540-19371-5.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Elements of Mathematics, Ch. IV,
  §4, ISBN 3-540-19375-8, MR1080964.
-/

public section

open HahnSeries PowerSeries Filter Topology WithZero
open scoped LaurentSeries PowerSeries

namespace PaperLib

namespace LaurentSeries

open TauCeti.LaurentSeries (lattice mem_lattice_iff coeff_eq_zero_of_mem_lattice
  mul_mem_lattice coe_powerSeries_mem_lattice_zero mem_lattice_zero_iff substAlgHom
  substAlgHom_coe substAlgHom_single_one valuation_coe_lt_one_iff continuous_substAlgHom
  order_substAlgHom valuation_substAlgHom valuation_eq_exp_neg_order substAlgEquiv
  coe_substAlgEquiv substAlgEquiv_symm substAlgEquiv_one substAlgEquiv_mul
  coeff_substAlgHom_X_pow_of_not_dvd)

section ContinuousClassification

variable {K : Type*} [Field K]

private theorem map_coe_polynomial_eq_aeval (ψ : K⸨X⸩ →ₐ[K] K⸨X⸩) (p : Polynomial K) :
    ψ ((p : K⟦X⟧) : K⸨X⸩) = Polynomial.aeval (ψ (single 1 1)) p := by
  have hcomp := PowerSeries.algHom_coe_eq_aeval
    (ψ.comp (IsScalarTower.toAlgHom K K⟦X⟧ K⸨X⸩)) p
  simpa [IsScalarTower.coe_toAlgHom', _root_.LaurentSeries.coe_algebraMap,
    PowerSeries.coe_X] using hcomp

private theorem tendsto_coe_trunc (g : K⟦X⟧) :
    Tendsto (fun n : ℕ ↦ ((g.trunc n : K⟦X⟧) : K⸨X⸩)) atTop (𝓝 (g : K⸨X⸩)) := by
  rw [TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  intro D
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  rw [HahnSeries.le_orderTop_iff_forall]
  intro z hz
  have hz' : z < D := WithTop.coe_lt_coe.mp hz
  by_cases hz0 : z < 0
  · simp [PowerSeries.coeff_coe, hz0]
  · simp [PowerSeries.coeff_coe, hz0, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      show z.natAbs < n by omega]

private theorem valuation_lt_one_of_continuous_algHom {ψ : K⸨X⸩ →ₐ[K] K⸨X⸩}
    (hcont : Continuous ψ) :
    Valued.v (ψ (single 1 1)) < 1 := by
  have htend_X : Tendsto (fun n : ℕ ↦ (single (1 : ℤ) (1 : K) : K⸨X⸩) ^ n) atTop (𝓝 0) :=
    Valued.tendsto_zero_pow_of_le_exp_neg_one
      (by simpa using (_root_.LaurentSeries.valuation_single_zpow (K := K) 1).le)
  have htend_ψ : Tendsto (fun n : ℕ ↦ (ψ (single 1 1)) ^ n) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def, map_pow] using (hcont.tendsto 0).comp htend_X
  by_contra hge
  have hmem : {x : K⸨X⸩ | Valued.v x < 1} ∈ 𝓝 (0 : K⸨X⸩) :=
    Valued.mem_nhds_zero.mpr ⟨1, fun _ hx ↦ by
      simpa using Valued.v.restrict_lt_iff_lt_embedding.mp hx⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_ψ.eventually hmem)
  have hlt : Valued.v ((ψ (single 1 1)) ^ N) < 1 := hN N le_rfl
  rw [map_pow] at hlt
  exact hlt.not_ge (one_le_pow₀ (not_lt.mp hge))

private theorem maps_powerSeries_of_continuous_algHom {ψ : K⸨X⸩ →ₐ[K] K⸨X⸩}
    (hcont : Continuous ψ) :
    ∀ f ∈ _root_.LaurentSeries.powerSeries_as_subring K,
      ψ f ∈ _root_.LaurentSeries.powerSeries_as_subring K := by
  have hvX : Valued.v (ψ (single 1 1)) ≤ 1 := (valuation_lt_one_of_continuous_algHom hcont).le
  have hclosed :
      IsClosed ((_root_.LaurentSeries.powerSeries_as_subring K : Subring K⸨X⸩) : Set K⸨X⸩) :=
    TauCeti.Huber.LaurentSeries.coe_powerSeries_as_subring K ▸ Valued.isClosed_integer K⸨X⸩
  rintro _ ⟨g, -, rfl⟩
  have hpoly (p : Polynomial K) :
      ψ ((p : K⟦X⟧) : K⸨X⸩) ∈ (_root_.LaurentSeries.powerSeries_as_subring K : Set K⸨X⸩) := by
    rw [TauCeti.Huber.LaurentSeries.coe_powerSeries_as_subring, SetLike.mem_coe,
      map_coe_polynomial_eq_aeval, Polynomial.aeval_eq_sum_range]
    refine Subring.sum_mem _ fun i _ ↦ Subring.mul_mem _ ?_ (Subring.pow_mem _ hvX i)
    rw [Valuation.mem_integer_iff, RingHom.comp_apply]
    exact (_root_.LaurentSeries.val_le_one_iff_eq_coe K _).mpr ⟨_, rfl⟩
  exact hclosed.mem_of_tendsto ((hcont.tendsto _).comp (tendsto_coe_trunc g))
    (Eventually.of_forall fun n ↦ hpoly (g.trunc n))

private theorem mem_powerSeries_subring_iff_mem_lattice_zero (f : K⸨X⸩) :
    f ∈ _root_.LaurentSeries.powerSeries_as_subring K ↔ f ∈ lattice K K 0 := by
  rw [mem_lattice_zero_iff]
  exact ⟨by rintro ⟨g, -, rfl⟩; exact ⟨g, rfl⟩, by rintro ⟨g, rfl⟩; exact ⟨g, trivial, rfl⟩⟩

private theorem existsUnique_substAlgHom_of_maps_powerSeries {ψ : K⸨X⸩ →ₐ[K] K⸨X⸩}
    (hmap : ∀ f ∈ _root_.LaurentSeries.powerSeries_as_subring K,
      ψ f ∈ _root_.LaurentSeries.powerSeries_as_subring K)
    (hvX : Valued.v (ψ (single 1 1)) < 1) :
    ∃! φ : K⟦X⟧, ∃ (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0),
      ψ = substAlgHom hφ hφ₀ := by
  -- Step 1: Extract `φ = ψ(X) ∈ K⟦X⟧` with `φ(0) = 0` and `φ ≠ 0`.
  obtain ⟨φ, hφ_coe⟩ := (_root_.LaurentSeries.val_le_one_iff_eq_coe K _).mp hvX.le
  have hφ : PowerSeries.constantCoeff φ = 0 := valuation_coe_lt_one_iff.mp (hφ_coe.symm ▸ hvX)
  have hX_ne : (single (1 : ℤ) (1 : K) : K⸨X⸩) ≠ 0 := by simp
  have hφ₀ : φ ≠ 0 := fun h0 ↦ hX_ne <| ψ.toRingHom.injective <|
    (show ψ (single 1 1) = 0 by simpa [h0] using hφ_coe.symm).trans ψ.map_zero.symm
  -- Step 2: Show `φ ^ N ∈ U_N` for all `N : ℕ`.
  have hφ_mem : (φ : K⸨X⸩) ∈ lattice K K 1 := mem_lattice_iff.mpr fun m hm ↦ by
    by_cases hm0 : m < 0
    · simp [PowerSeries.coeff_coe, hm0]
    · obtain rfl : m = 0 := by omega
      exact (by simpa using _root_.LaurentSeries.coeff_coe_powerSeries φ 0 :
        (φ : K⸨X⸩).coeff 0 = _).trans hφ
  have hφ_pow (N : ℕ) : ((φ : K⸨X⸩) ^ N) ∈ lattice K K (N : ℤ) := by
    induction N with
    | zero =>
      rw [pow_zero, Nat.cast_zero, ← PowerSeries.coe_one]
      exact coe_powerSeries_mem_lattice_zero 1
    | succ k ih => rw [pow_succ, Nat.cast_succ]; exact mul_mem_lattice ih hφ_mem
  -- Step 3: Show `ψ = substAlgHom hφ hφ₀` by `U_N`-approximation on `K⟦X⟧`.
  have hψ_eq : ψ = substAlgHom hφ hφ₀ := by
    refine AlgHom.toRingHom_injective (IsFractionRing.ringHom_ext (A := K⟦X⟧) fun g ↦ ?_)
    simp only [RingHom.coe_coe, _root_.LaurentSeries.coe_algebraMap]
    have hpoly_eq (p : Polynomial K) :
        ψ ((p : K⟦X⟧) : K⸨X⸩) = substAlgHom hφ hφ₀ ((p : K⟦X⟧) : K⸨X⸩) := by
      rw [map_coe_polynomial_eq_aeval, map_coe_polynomial_eq_aeval,
        substAlgHom_single_one, hφ_coe]
    suffices hdiff : ∀ N : ℕ,
        ψ (g : K⸨X⸩) - substAlgHom hφ hφ₀ (g : K⸨X⸩) ∈ lattice K K (N : ℤ) by
      apply sub_eq_zero.mp
      ext n
      exact coeff_eq_zero_of_mem_lattice (hdiff (n + 1).toNat) (by omega)
    intro N
    let hN : K⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + N) g
    have hg_split : g = (g.trunc N : K⟦X⟧) + PowerSeries.X ^ N * hN := by
      simpa [hN, add_comm] using PowerSeries.eq_X_pow_mul_shift_add_trunc N g
    have hψ_hN : ψ (hN : K⸨X⸩) ∈ lattice K K 0 :=
      (mem_powerSeries_subring_iff_mem_lattice_zero _).mp (hmap (hN : K⸨X⸩) ⟨hN, trivial, rfl⟩)
    have hσ_hN : substAlgHom hφ hφ₀ (hN : K⸨X⸩) ∈ lattice K K 0 := by
      rw [TauCeti.LaurentSeries.substAlgHom_coe]
      exact coe_powerSeries_mem_lattice_zero _
    have hcalc : ψ (g : K⸨X⸩) - substAlgHom hφ hφ₀ (g : K⸨X⸩) =
        (φ : K⸨X⸩) ^ N * (ψ (hN : K⸨X⸩) - substAlgHom hφ hφ₀ (hN : K⸨X⸩)) := by
      conv_lhs => rw [hg_split]
      rw [PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X,
        map_add, map_add, hpoly_eq, map_mul, map_mul, map_pow, map_pow,
        hφ_coe.symm, substAlgHom_single_one]
      ring
    rw [hcalc, ← add_zero (N : ℤ)]
    exact mul_mem_lattice (hφ_pow N) ((lattice K K 0).sub_mem hψ_hN hσ_hN)
  -- Step 4: Uniqueness via evaluation at `X`.
  refine ⟨φ, ⟨hφ, hφ₀, hψ_eq⟩, fun φ' ⟨_, _, hψ'⟩ ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
  exact (by rw [hψ', substAlgHom_single_one] : (φ' : K⸨X⸩) = ψ (single 1 1)).trans hφ_coe.symm

/-- **Classification of continuous `K`-algebra endomorphisms of `K⸨X⸩`**. -/
theorem continuous_algHom_tfae (ψ : K⸨X⸩ →ₐ[K] K⸨X⸩) :
    List.TFAE
      [Continuous ψ,
       (∀ f ∈ _root_.LaurentSeries.powerSeries_as_subring K,
          ψ f ∈ _root_.LaurentSeries.powerSeries_as_subring K) ∧
         Valued.v (ψ (single 1 1)) < 1,
       (∀ f ∈ lattice K K 0, ψ f ∈ lattice K K 0) ∧ Valued.v (ψ (single 1 1)) < 1,
       ∃ φ : K⟦X⟧, ∃ (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0),
         ψ = substAlgHom hφ hφ₀,
       ∃! φ : K⟦X⟧, ∃ (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0),
         ψ = substAlgHom hφ hφ₀] := by
  tfae_have 1 → 2 := fun hcont ↦
    ⟨maps_powerSeries_of_continuous_algHom hcont, valuation_lt_one_of_continuous_algHom hcont⟩
  tfae_have 2 ↔ 3 := by simp_rw [← mem_powerSeries_subring_iff_mem_lattice_zero]
  tfae_have 2 → 5 := fun ⟨hmap, hvX⟩ ↦ existsUnique_substAlgHom_of_maps_powerSeries hmap hvX
  tfae_have 5 → 4 := ExistsUnique.exists
  tfae_have 4 → 1 := by rintro ⟨_, hφ, hφ₀, rfl⟩; exact continuous_substAlgHom hφ hφ₀
  tfae_finish

/-- A `K`-algebra endomorphism `ψ` of `K⸨X⸩` is continuous iff `ψ = substAlgHom hφ hφ₀` for a
unique nonzero `φ : K⟦X⟧` with `constantCoeff φ = 0`. -/
theorem continuous_algHom_iff_existsUnique_substAlgHom (ψ : K⸨X⸩ →ₐ[K] K⸨X⸩) :
    Continuous ψ ↔
      ∃! φ : K⟦X⟧, ∃ (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0),
        ψ = substAlgHom hφ hφ₀ :=
  (continuous_algHom_tfae ψ).out 1 5

private theorem eq_substAlgEquiv_of_continuous {σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hcont : Continuous σ) :
    ∃ φ : TauCeti.FormalCoordinate K, σ = substAlgEquiv φ := by
  obtain ⟨φ, ⟨hφ, hφ₀, hσ⟩, -⟩ :=
    (continuous_algHom_iff_existsUnique_substAlgHom σ.toAlgHom).mp hcont
  let f : K⸨X⸩ := σ.symm (single 1 1)
  have hord : (1 : ℤ) = φ.order.toNat * f.order := by
    have h3 := congrArg HahnSeries.order
      ((σ.apply_symm_apply (single 1 1)).symm.trans (congr($hσ f)))
    rwa [HahnSeries.order_single one_ne_zero, order_substAlgHom] at h3
  have hord1 : φ.order.toNat = 1 := by
    have hφ_pos : 0 < φ.order.toNat :=
      Nat.pos_of_ne_zero (PowerSeries.toNat_order_ne_zero hφ hφ₀)
    have hle : (φ.order.toNat : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨f.order, hord⟩
    omega
  have hc1_ne : PowerSeries.coeff 1 φ ≠ 0 := by
    have hord_eq : φ.order = 1 := by
      rw [← ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hφ₀), hord1, Nat.cast_one]
    exact (PowerSeries.order_eq_nat.mp hord_eq).1
  refine ⟨⟨φ, hφ, isUnit_iff_ne_zero.mpr hc1_ne⟩, AlgEquiv.ext fun g ↦ ?_⟩
  rw [coe_substAlgEquiv]
  exact congr($hσ g)

private theorem eq_substAlgEquiv_of_subring_map_eq {σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩}
    (hsub : Subring.map σ.toRingHom (_root_.LaurentSeries.powerSeries_as_subring K) =
      _root_.LaurentSeries.powerSeries_as_subring K) :
    ∃ φ : TauCeti.FormalCoordinate K, σ = substAlgEquiv φ := by
  have hmem (x : _root_.LaurentSeries.powerSeries_as_subring K) :
      σ x.1 ∈ _root_.LaurentSeries.powerSeries_as_subring K := by
    have hx : σ x.1 ∈ Subring.map σ.toRingHom (_root_.LaurentSeries.powerSeries_as_subring K) :=
      Subring.mem_map.mpr ⟨x.1, x.2, rfl⟩
    rwa [hsub] at hx
  have hsymm_mem (x : _root_.LaurentSeries.powerSeries_as_subring K) :
      σ.symm x.1 ∈ _root_.LaurentSeries.powerSeries_as_subring K := by
    have hx : x.1 ∈ Subring.map σ.toRingHom (_root_.LaurentSeries.powerSeries_as_subring K) := by
      rw [hsub]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := Subring.mem_map.mp hx
    rwa [show σ.symm x.1 = y by rw [← hyx]; exact σ.symm_apply_apply y]
  let eS :
      _root_.LaurentSeries.powerSeries_as_subring K ≃+*
        _root_.LaurentSeries.powerSeries_as_subring K :=
    { toFun x := ⟨σ x.1, hmem x⟩
      invFun x := ⟨σ.symm x.1, hsymm_mem x⟩
      left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
      right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
      map_mul' x y := Subtype.ext (map_mul σ x.1 y.1)
      map_add' x y := Subtype.ext (map_add σ x.1 y.1) }
  let ePSRing : K⟦X⟧ ≃+* K⟦X⟧ :=
    ((_root_.LaurentSeries.powerSeriesEquivSubring K).trans eS).trans
      (_root_.LaurentSeries.powerSeriesEquivSubring K).symm
  have hePS_coe (g : K⟦X⟧) : ((ePSRing g : K⟦X⟧) : K⸨X⸩) = σ (g : K⸨X⸩) := by
    change ((_root_.LaurentSeries.powerSeriesEquivSubring K
      ((_root_.LaurentSeries.powerSeriesEquivSubring K).symm
        (eS (_root_.LaurentSeries.powerSeriesEquivSubring K g)))) : K⸨X⸩) = σ (g : K⸨X⸩)
    rw [RingEquiv.apply_symm_apply]
    rfl
  let ePS : K⟦X⟧ ≃ₐ[K] K⟦X⟧ :=
    AlgEquiv.ofRingEquiv (f := ePSRing) fun c ↦ by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
      change ((ePSRing (algebraMap K K⟦X⟧ c) : K⟦X⟧) : K⸨X⸩) =
        ((algebraMap K K⟦X⟧ c : K⟦X⟧) : K⸨X⸩)
      rw [hePS_coe, PowerSeries.algebraMap_eq, PowerSeries.coe_C,
        ← _root_.LaurentSeries.algebraMap_apply, AlgEquiv.commutes,
        _root_.LaurentSeries.algebraMap_apply]
  let φ : TauCeti.FormalCoordinate K := TauCeti.FormalCoordinate.ofAlgEquiv ePS
  have hePS_eq : ePS = φ.substAlgEquiv :=
    (TauCeti.FormalCoordinate.substAlgEquiv_ofAlgEquiv ePS).symm
  have hhom : σ.toRingHom = (substAlgEquiv φ).toRingHom :=
    IsFractionRing.ringHom_ext (A := K⟦X⟧) fun g ↦ by
      simp only [_root_.LaurentSeries.coe_algebraMap]
      change σ (g : K⸨X⸩) = substAlgEquiv φ (g : K⸨X⸩)
      rw [← hePS_coe, TauCeti.LaurentSeries.substAlgEquiv_coe]
      exact congrArg (fun p : K⟦X⟧ ↦ (p : K⸨X⸩)) (congr($hePS_eq g))
  exact ⟨φ, AlgEquiv.ext fun f ↦ congr($hhom f)⟩

/-- `substAlgEquiv : TauCeti.FormalCoordinate K → K⸨X⸩ ≃ₐ[K] K⸨X⸩` is injective. -/
theorem substAlgEquiv_injective :
    Function.Injective (substAlgEquiv (K := K)) := fun _ _ h ↦ by
  apply TauCeti.FormalCoordinate.ext
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hX := congrArg (fun e : K⸨X⸩ ≃ₐ[K] K⸨X⸩ ↦ e (single 1 1)) h
  simpa only [coe_substAlgEquiv, substAlgHom_single_one] using hX

/-- **Classification and Automatic Rigidity of Continuous `K`-Algebra Automorphisms of
`K⸨X⸩`**. -/
theorem continuous_algEquiv_tfae (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) :
    List.TFAE
      [Continuous σ,
       Continuous σ ∧ Continuous σ.symm,
       ∀ f : K⸨X⸩, Valued.v (σ f) = Valued.v f,
       ∀ f : K⸨X⸩, (σ f).orderTop = f.orderTop,
       Subring.map σ.toRingHom (_root_.LaurentSeries.powerSeries_as_subring K) =
         _root_.LaurentSeries.powerSeries_as_subring K,
       σ '' (lattice K K 0 : Set K⸨X⸩) = (lattice K K 0 : Set K⸨X⸩),
       ∃ φ : TauCeti.FormalCoordinate K, σ = substAlgEquiv φ,
       ∃! φ : TauCeti.FormalCoordinate K, σ = substAlgEquiv φ] := by
  tfae_have 1 → 7 := eq_substAlgEquiv_of_continuous
  tfae_have 7 → 8 := by rintro ⟨φ, rfl⟩; exact ⟨φ, rfl, fun _ hψ ↦ substAlgEquiv_injective hψ.symm⟩
  tfae_have 8 → 7 := ExistsUnique.exists
  tfae_have 7 → 2 := by
    rintro ⟨φ, rfl⟩
    rw [substAlgEquiv_symm, coe_substAlgEquiv, coe_substAlgEquiv]
    exact ⟨continuous_substAlgHom _ _, continuous_substAlgHom _ _⟩
  tfae_have 2 → 1 := And.left
  tfae_have 7 → 3 := by
    rintro ⟨φ, rfl⟩ f
    rw [coe_substAlgEquiv, valuation_substAlgHom, φ.order_toPowerSeries, ENat.toNat_one, pow_one]
  tfae_have 3 ↔ 4 := by
    refine ⟨fun hv f ↦ ?_, fun hord f ↦ ?_⟩ <;> rcases eq_or_ne f 0 with rfl | hf
    · simp
    · have hσf : σ f ≠ 0 := (map_ne_zero σ).mpr hf
      have h := hv f
      rw [valuation_eq_exp_neg_order hσf, valuation_eq_exp_neg_order hf, exp_inj, neg_inj] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hσf,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hf, h]
    · simp
    · have hσf : σ f ≠ 0 := (map_ne_zero σ).mpr hf
      have h := hord f
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hσf,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_inj] at h
      rw [valuation_eq_exp_neg_order hσf, valuation_eq_exp_neg_order hf, h]
  tfae_have 3 → 5 := by
    intro hv
    have hmem (x : K⸨X⸩) : x ∈ _root_.LaurentSeries.powerSeries_as_subring K ↔ Valued.v x ≤ 1 := by
      rw [TauCeti.Huber.LaurentSeries.powerSeries_as_subring_eq_integer, Valuation.mem_integer_iff]
    refine SetLike.ext fun f ↦ ?_
    rw [Subring.mem_map]
    refine ⟨?_, fun hf ↦ ⟨σ.symm f, ?_, σ.apply_symm_apply f⟩⟩
    · rintro ⟨g, hg, rfl⟩; exact (hmem _).mpr ((hv g).trans_le ((hmem g).mp hg))
    · exact (hmem _).mpr ((hv (σ.symm f)).symm.trans_le
        (by simpa [σ.apply_symm_apply] using (hmem f).mp hf))
  tfae_have 5 ↔ 6 := by
    have hset : ((_root_.LaurentSeries.powerSeries_as_subring K : Subring K⸨X⸩) : Set K⸨X⸩) =
        (lattice K K 0 : Set K⸨X⸩) := Set.ext mem_powerSeries_subring_iff_mem_lattice_zero
    rw [← SetLike.coe_set_eq, Subring.coe_map, hset]
    rfl
  tfae_have 5 → 7 := eq_substAlgEquiv_of_subring_map_eq
  tfae_finish

/-- A `K`-algebra automorphism `σ` of `K⸨X⸩` is continuous iff `σ = substAlgEquiv φ` for a unique
formal coordinate `φ : TauCeti.FormalCoordinate K`. -/
theorem continuous_algEquiv_iff_existsUnique_substAlgEquiv (σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) :
    Continuous σ ↔ ∃! φ : TauCeti.FormalCoordinate K, σ = substAlgEquiv φ :=
  (continuous_algEquiv_tfae σ).out 1 8

/-- **Automatic homeomorphism rigidity**: every continuous `K`-algebra automorphism of `K⸨X⸩` has
a continuous inverse. -/
@[fun_prop]
theorem continuous_symm_of_continuous_algEquiv {σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hcont : Continuous σ) :
    Continuous σ.symm := by
  have h : Continuous σ ↔ Continuous σ ∧ Continuous σ.symm := (continuous_algEquiv_tfae σ).out 1 2
  exact (h.mp hcont).2

/-- **Automatic isometry rigidity**: every continuous `K`-algebra automorphism of `K⸨X⸩` is an
`X`-adic valuation isometry. -/
theorem valuation_eq_of_continuous_algEquiv {σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hcont : Continuous σ)
    (f : K⸨X⸩) :
    Valued.v (σ f) = Valued.v f := by
  have h : Continuous σ ↔ ∀ g : K⸨X⸩, Valued.v (σ g) = Valued.v g :=
    (continuous_algEquiv_tfae σ).out 1 3
  exact h.mp hcont f

variable (K) in
/-- Subgroup `Aut_{K-alg}^{cont}(K⸨X⸩) ≤ (K⸨X⸩ ≃ₐ[K] K⸨X⸩)` of continuous `K`-algebra
automorphisms of `K⸨X⸩`. -/
def continuousLaurentAutSubgroup : Subgroup (K⸨X⸩ ≃ₐ[K] K⸨X⸩) where
  carrier := {σ | Continuous σ}
  one_mem' := continuous_id
  mul_mem' hσ hτ := hσ.comp hτ
  inv_mem' hσ := continuous_symm_of_continuous_algEquiv hσ

/-- Membership in `continuousLaurentAutSubgroup K` holds iff the automorphism is continuous. -/
@[simp, grind =]
theorem mem_continuousLaurentAutSubgroup_iff {σ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} :
    σ ∈ continuousLaurentAutSubgroup K ↔ Continuous σ := by
  rfl

end ContinuousClassification

end LaurentSeries

namespace FormalCoordinate

section ContinuousIso

variable (K : Type*) [Field K]

private noncomputable def continuousLaurentAutHom :
    TauCeti.FormalCoordinate K →* (LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ where
  toFun φ := MulOpposite.op ⟨TauCeti.LaurentSeries.substAlgEquiv φ, by
    rw [LaurentSeries.mem_continuousLaurentAutSubgroup_iff,
      TauCeti.LaurentSeries.coe_substAlgEquiv]
    exact TauCeti.LaurentSeries.continuous_substAlgHom _ _⟩
  map_one' := MulOpposite.unop_injective (Subtype.ext TauCeti.LaurentSeries.substAlgEquiv_one)
  map_mul' φ ψ :=
    MulOpposite.unop_injective (Subtype.ext (TauCeti.LaurentSeries.substAlgEquiv_mul φ ψ))

/-- **Group isomorphism between formal coordinates and continuous Laurent automorphisms**:
`φ ↦ MulOpposite.op (substAlgEquiv φ)` defines a canonical multiplicative equivalence
`TauCeti.FormalCoordinate K ≃* (PaperLib.LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ`. -/
noncomputable def continuousLaurentAutMulEquiv :
    TauCeti.FormalCoordinate K ≃* (LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ :=
  MulEquiv.ofBijective (continuousLaurentAutHom K)
    ⟨fun _ _ h ↦ LaurentSeries.substAlgEquiv_injective
        (congrArg Subtype.val (MulOpposite.op_injective h)),
      fun σ ↦ by
        have htfae :
            Continuous σ.unop.1 ↔
              ∃ φ : TauCeti.FormalCoordinate K, σ.unop.1 = TauCeti.LaurentSeries.substAlgEquiv φ :=
          (LaurentSeries.continuous_algEquiv_tfae σ.unop.1).out 1 7
        obtain ⟨φ, hφ⟩ := htfae.mp σ.unop.2
        exact ⟨φ, MulOpposite.unop_injective (Subtype.ext hφ.symm)⟩⟩

/-- Unwrapping `continuousLaurentAutMulEquiv K φ` recovers the substitution automorphism
`substAlgEquiv φ`. -/
@[simp, grind =]
theorem coe_unop_continuousLaurentAutMulEquiv (φ : TauCeti.FormalCoordinate K) :
    ((continuousLaurentAutMulEquiv K φ).unop : K⸨X⸩ ≃ₐ[K] K⸨X⸩) =
      TauCeti.LaurentSeries.substAlgEquiv φ := by
  rfl

/-- Applying `substAlgEquiv` to `(continuousLaurentAutMulEquiv K).symm σ` recovers `σ.unop`. -/
@[simp, grind =]
theorem substAlgEquiv_continuousLaurentAutMulEquiv_symm
    (σ : (LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ) :
    TauCeti.LaurentSeries.substAlgEquiv ((continuousLaurentAutMulEquiv K).symm σ) =
      (σ.unop : K⸨X⸩ ≃ₐ[K] K⸨X⸩) := by
  simpa only [coe_unop_continuousLaurentAutMulEquiv] using
    congrArg (fun τ : (LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ ↦
      (τ.unop : K⸨X⸩ ≃ₐ[K] K⸨X⸩)) ((continuousLaurentAutMulEquiv K).apply_symm_apply σ)

/-- The inverse of `continuousLaurentAutMulEquiv` sends `σ` to the coordinate `σ(X)`. -/
@[simp, grind =]
theorem coe_toPowerSeries_continuousLaurentAutMulEquiv_symm
    (σ : (LaurentSeries.continuousLaurentAutSubgroup K)ᵐᵒᵖ) :
    (((continuousLaurentAutMulEquiv K).symm σ).toPowerSeries : K⸨X⸩) =
      (σ.unop : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (single 1 1) := by
  rw [← substAlgEquiv_continuousLaurentAutMulEquiv_symm K σ,
    TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single_one]

end ContinuousIso

end FormalCoordinate

namespace LaurentSeries

section Examples

/-- Concrete separating example over `ℚ`: the ramified substitution `X ↦ X ^ 2` is a continuous
`ℚ`-algebra endomorphism of `ℚ⸨X⸩` that is not surjective (hence not an automorphism). -/
theorem continuous_not_surjective_subst_X_sq_rat :
    ∃ ψ : ℚ⸨X⸩ →ₐ[ℚ] ℚ⸨X⸩, Continuous ψ ∧ ¬ Function.Surjective ψ := by
  have hφ : PowerSeries.constantCoeff (PowerSeries.X ^ 2 : ℚ⟦X⟧) = 0 := by simp
  have hφ₀ : (PowerSeries.X ^ 2 : ℚ⟦X⟧) ≠ 0 := pow_ne_zero 2 PowerSeries.X_ne_zero
  refine ⟨TauCeti.LaurentSeries.substAlgHom hφ hφ₀,
    TauCeti.LaurentSeries.continuous_substAlgHom hφ hφ₀, fun hsurj ↦ ?_⟩
  obtain ⟨f, hf⟩ := hsurj (single 1 1)
  have hcoeff := TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_of_not_dvd
    (K := ℚ) (e := 2) (by decide) f (n := 1) (by decide)
  rw [hf, coeff_single_same] at hcoeff
  exact one_ne_zero hcoeff

/-- Non-vacuity realization over `ℚ`: `continuousLaurentAutSubgroup ℚ` is nontrivial, exhibited by
the strict formal coordinate `X + X ^ 2`. -/
theorem nontrivial_continuousLaurentAutSubgroup_rat :
    Nontrivial (continuousLaurentAutSubgroup ℚ) := by
  let φ : TauCeti.FormalCoordinate ℚ := TauCeti.FormalCoordinate.ofStrictCoeffs (Pi.single 1 1)
  have hφ_ne : φ ≠ 1 := fun h ↦ by
    have hc := congrArg (PowerSeries.coeff 2 ∘ TauCeti.FormalCoordinate.toPowerSeries) h
    have hc1 := TauCeti.FormalCoordinate.coeff_succ_ofStrictCoeffs (Pi.single (1 : ℕ+) (1 : ℚ)) 1
    simp only [Function.comp_apply, TauCeti.FormalCoordinate.toPowerSeries_one,
      PowerSeries.coeff_X, show (2 : ℕ) ≠ 1 by decide, ite_false] at hc
    rw [show ((1 : ℕ+) : ℕ) + 1 = 2 from rfl, Pi.single_eq_same] at hc1
    exact one_ne_zero (hc1.symm.trans hc)
  refine ⟨⟨(FormalCoordinate.continuousLaurentAutMulEquiv ℚ φ).unop, 1, fun h ↦ hφ_ne ?_⟩⟩
  apply (FormalCoordinate.continuousLaurentAutMulEquiv ℚ).injective
  rw [map_one]
  exact MulOpposite.unop_injective h

end Examples

end LaurentSeries

end PaperLib
