/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.NumberField.SUnits.Regulator
public import TauCeti.Topology.MetricSpace.Lipschitz.Parametrizable

import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount

/-!
# S-Unit Torsion, Fiber Counting, and Coset-Uniform Lattice Point Counting

This module establishes the $S$-unit torsion identification, exact torsion-fiber counting, and
coset-uniform lattice point counting over a number field $F$ and a finite set $S$ of finite places
of $\mathcal{O}_F$.

Every torsion element of the $S$-unit group $\mathcal{O}_{F, S}^\times$ has trivial valuation at
every finite place, so $\mathcal{O}_F^\times \hookrightarrow \mathcal{O}_{F, S}^\times$ restricts
to an isomorphism between the $S$-unit torsion subgroup and $\mu(F) = \mathrm{torsion}(F)$ of order
$w_F = \mathrm{torsionOrder}(F)$. Since the kernel of `logEmbedding S` is the torsion subgroup,
every nonempty fiber has cardinality $w_F$, and any $B \subseteq \mathrm{logSpace}(S)$ meeting the
$S$-unit lattice $\Lambda_S$ finitely has finite preimage of size $w_F \cdot |B \cap \Lambda_S|$.
Instantiating the coset-uniform lattice point count on $\Lambda_S$ (covolume $R_S$, dimension
$\mathrm{rank}(F) + |S|$) yields uniform asymptotic and upper-bound estimates for
$|(c \cdot D) \cap (\xi + \Lambda_S)|$.

## Main declarations

- `NumberField.AdelicAnalysis.sUnitTorsionEquivUnitsTorsion`,
  `NumberField.AdelicAnalysis.coe_sUnitTorsionEquivUnitsTorsion`,
  `NumberField.AdelicAnalysis.coe_sUnitTorsionEquivUnitsTorsion_symm`,
  `NumberField.AdelicAnalysis.unitOfUnits_sUnitTorsionEquivUnitsTorsion`,
  `NumberField.AdelicAnalysis.val_sUnitTorsionEquivUnitsTorsion_symm`,
  `NumberField.AdelicAnalysis.card_sUnitTorsion_eq_torsionOrder`.
- `NumberField.AdelicAnalysis.finite_inter_sUnitLattice_of_isBounded`,
  `NumberField.AdelicAnalysis.finite_preimage_sUnitLogEmbedding`,
  `NumberField.AdelicAnalysis.finite_preimage_sUnitLogEmbedding_of_isBounded`,
  `NumberField.AdelicAnalysis.ncard_preimage_sUnitLogEmbedding`.
- `NumberField.AdelicAnalysis.exists_abs_ncard_smul_inter_vadd_sUnitLattice_sub_le`,
  `NumberField.AdelicAnalysis.exists_ncard_smul_inter_vadd_sUnitLattice_le`,
  `NumberField.AdelicAnalysis.exists_abs_ncard_preimage_smul_sUnitLogEmbedding_sub_le`.
-/

public section

open scoped Finset NumberField Pointwise
open Bornology IsDedekindDomain MeasureTheory Module NumberField TauCeti.NumberField.SUnit
  TauCeti.SUnit

-- Infinite places carry no computable equality decidability; matching TauCeti's `logSpace`,
-- `unitLattice`, and `regulator` instances supplies `Fintype` on `{w : InfinitePlace F // w ≠ w₀}`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField.AdelicAnalysis

/-! ### Identification of S-unit torsion with ordinary unit torsion -/

section SUnitTorsion

private lemma mem_unit_empty_of_mem_torsion {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {x : S.unit F}
    (hx : x ∈ CommGroup.torsion (S.unit F)) :
    (x : Fˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 F))).unit F := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion x).mp hx)
  refine (Set.mem_unit_iff _ F).mpr fun v _ ↦ ?_
  have hpow : (v.valuation F ((x : Fˣ) : F)) ^ n = 1 := by
    rw [← map_pow]
    have hcoe := congrArg (fun u : S.unit F ↦ ((u : Fˣ) : F)) hxn
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one] at hcoe
    rw [hcoe, map_one]
  cases h : v.valuation F ((x : Fˣ) : F) with
  | zero =>
    rw [h, zero_pow hn.ne'] at hpow
    exact absurd hpow zero_ne_one
  | coe a =>
    rw [h, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at hpow
    have hto := congrArg Multiplicative.toAdd hpow
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at hto
    have ha0 : Multiplicative.toAdd a = 0 :=
      (mul_eq_zero.mp hto).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    rw [Multiplicative.toAdd.injective (ha0.trans toAdd_one.symm), WithZero.coe_one]

/-- The canonical multiplicative isomorphism identifying the torsion subgroup of the `S`-units of
`F` with the torsion subgroup `NumberField.Units.torsion F` of the ordinary unit group `(𝓞 F)ˣ`. -/
noncomputable def sUnitTorsionEquivUnitsTorsion (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) ≃*
      NumberField.Units.torsion F where
  toFun ζ :=
    ⟨Set.unitEmptyEquivUnits F ⟨(ζ.1 : Fˣ), mem_unit_empty_of_mem_torsion ζ.2⟩,
      (CommGroup.mem_torsion _).mpr <|
        (Set.unitEmptyEquivUnits F).toMonoidHom.isOfFinOrder <|
          (Submonoid.isOfFinOrder_coe
            (x := (⟨(ζ.1 : Fˣ), mem_unit_empty_of_mem_torsion ζ.2⟩ :
              (∅ : Set (HeightOneSpectrum (𝓞 F))).unit F))).mp <|
            (Submonoid.isOfFinOrder_coe (x := ζ.1)).mpr ((CommGroup.mem_torsion ζ.1).mp ζ.2)⟩
  invFun u :=
    ⟨unitOfUnits (S : Set (HeightOneSpectrum (𝓞 F))) F (u : (𝓞 F)ˣ),
      (CommGroup.mem_torsion _).mpr
        ((unitOfUnits (S : Set (HeightOneSpectrum (𝓞 F))) F).isOfFinOrder
          ((CommGroup.mem_torsion u.1).mp u.2))⟩
  left_inv ζ := by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    rw [val_unitOfUnits]
    exact Set.algebraMap_unitEmptyEquivUnits_apply F _
  right_inv u := by
    apply Subtype.ext; apply NumberField.Units.coe_injective F
    change algebraMap (𝓞 F) F ((Set.unitEmptyEquivUnits F ⟨_, _⟩ : (𝓞 F)ˣ) : 𝓞 F) =
      algebraMap (𝓞 F) F ((u : (𝓞 F)ˣ) : 𝓞 F)
    rw [Set.algebraMap_unitEmptyEquivUnits_apply]
    exact val_unitOfUnits (S : Set (HeightOneSpectrum (𝓞 F))) F (u : (𝓞 F)ˣ)
  map_mul' ζ₁ ζ₂ := Subtype.ext <| map_mul (Set.unitEmptyEquivUnits F)
    ⟨(ζ₁.1 : Fˣ), mem_unit_empty_of_mem_torsion ζ₁.2⟩
    ⟨(ζ₂.1 : Fˣ), mem_unit_empty_of_mem_torsion ζ₂.2⟩

/-- The image of a torsion `S`-unit under `sUnitTorsionEquivUnitsTorsion` represents the same
element of `F`. -/
@[simp, grind =]
theorem coe_sUnitTorsionEquivUnitsTorsion {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) :
    ((sUnitTorsionEquivUnitsTorsion F S ζ : (𝓞 F)ˣ) : F) =
      (((ζ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) := by
  exact Set.algebraMap_unitEmptyEquivUnits_apply F _

/-- The inverse of `sUnitTorsionEquivUnitsTorsion` sends an ordinary torsion unit to its image
under `TauCeti.SUnit.unitOfUnits`. -/
@[simp, grind =]
theorem coe_sUnitTorsionEquivUnitsTorsion_symm {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (u : NumberField.Units.torsion F) :
    ((sUnitTorsionEquivUnitsTorsion F S).symm u :
      (S : Set (HeightOneSpectrum (𝓞 F))).unit F) =
      unitOfUnits (S : Set (HeightOneSpectrum (𝓞 F))) F (u : (𝓞 F)ˣ) := by
  rfl

/-- Applying `unitOfUnits` to `sUnitTorsionEquivUnitsTorsion F S ζ` recovers `ζ` as an `S`-unit. -/
@[simp, grind =]
theorem unitOfUnits_sUnitTorsionEquivUnitsTorsion {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) :
    unitOfUnits (S : Set (HeightOneSpectrum (𝓞 F))) F
        (sUnitTorsionEquivUnitsTorsion F S ζ : (𝓞 F)ˣ) =
      (ζ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) := by
  apply Subtype.ext; apply Units.ext
  rw [val_unitOfUnits]
  exact coe_sUnitTorsionEquivUnitsTorsion ζ

/-- The inverse of `sUnitTorsionEquivUnitsTorsion` preserves the underlying element of `F`. -/
theorem val_sUnitTorsionEquivUnitsTorsion_symm {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (u : NumberField.Units.torsion F) :
    ((((sUnitTorsionEquivUnitsTorsion F S).symm u :
      (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) = ((u : (𝓞 F)ˣ) : F) := by
  rw [coe_sUnitTorsionEquivUnitsTorsion_symm]
  exact val_unitOfUnits (S : Set (HeightOneSpectrum (𝓞 F))) F (u : (𝓞 F)ˣ)

/-- The torsion subgroup of the `S`-units of a number field `F` has cardinality equal to
`NumberField.Units.torsionOrder F`. -/
theorem card_sUnitTorsion_eq_torsionOrder (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Nat.card (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) =
      NumberField.Units.torsionOrder F :=
  Nat.card_congr (sUnitTorsionEquivUnitsTorsion F S).toEquiv

end SUnitTorsion

/-! ### Exact torsion-fiber counting for the S-logarithmic embedding -/

section FiberCounting

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

private lemma nonempty_sUnitLogEmbedding_fiber_equiv {y : logSpace S} (hy : y ∈ unitLattice S) :
    Nonempty (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) ≃
      {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F //
        logEmbedding S (Additive.ofMul ξ) = y}) := by
  obtain ⟨ξ₀, hξ₀⟩ := mem_unitLattice_iff.mp hy
  refine ⟨{
    toFun := fun ζ ↦ ⟨ζ.1 * ξ₀, by
      rw [ofMul_mul, map_add, (logEmbedding_eq_zero_iff S).mpr ζ.2, zero_add, hξ₀]⟩
    invFun := fun ξ ↦ ⟨ξ.1 * ξ₀⁻¹, by
      rw [← logEmbedding_eq_zero_iff, ofMul_mul, ofMul_inv, map_add, map_neg, ξ.2, hξ₀,
        add_neg_cancel]⟩
    left_inv := fun ζ ↦ Subtype.ext (mul_inv_cancel_right ζ.1 ξ₀)
    right_inv := fun ξ ↦ Subtype.ext (inv_mul_cancel_right ξ.1 ξ₀) }⟩

/-- Every bounded subset of `logSpace S` intersects the `S`-unit lattice in a finite set. -/
theorem finite_inter_sUnitLattice_of_isBounded {B : Set (logSpace S)} (hB : IsBounded B) :
    (B ∩ (unitLattice S : Set (logSpace S))).Finite := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : logSpace S)
  exact (unitLattice_inter_ball_finite S r).subset fun y hy ↦ ⟨hy.2, hr hy.1⟩

/-- If `B ⊆ logSpace S` meets the `S`-unit lattice in a finite set, then only finitely many
`S`-units have `S`-logarithmic image in `B`. -/
theorem finite_preimage_sUnitLogEmbedding {B : Set (logSpace S)}
    (hB : (B ∩ (unitLattice S : Set (logSpace S))).Finite) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul ξ) ∈ B}.Finite := by
  have hfinTors : Finite (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) :=
    Finite.of_equiv _ (sUnitTorsionEquivUnitsTorsion F S).symm.toEquiv
  have hU_eq : {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul ξ) ∈ B} =
      ⋃ y ∈ B ∩ (unitLattice S : Set (logSpace S)),
        {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
          logEmbedding S (Additive.ofMul ξ) = y} := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hξ ↦ ⟨_, ⟨hξ, logEmbedding_mem_unitLattice S (Additive.ofMul ξ)⟩, rfl⟩,
      fun ⟨_, hy, hξ⟩ ↦ hξ ▸ hy.1⟩
  rw [hU_eq]
  refine hB.biUnion fun y hy ↦ ?_
  obtain ⟨e⟩ := nonempty_sUnitLogEmbedding_fiber_equiv (F := F) (S := S) hy.2
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)

/-- Only finitely many `S`-units have `S`-logarithmic image in any bounded subset of
`logSpace S`. -/
theorem finite_preimage_sUnitLogEmbedding_of_isBounded {B : Set (logSpace S)} (hB : IsBounded B) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul ξ) ∈ B}.Finite :=
  finite_preimage_sUnitLogEmbedding (finite_inter_sUnitLattice_of_isBounded hB)

/-- **Exact torsion-fiber count for `logEmbedding S`.** For any subset `B ⊆ logSpace S` meeting the
`S`-unit lattice in a finite set, the number of `S`-units mapping into `B` equals
`NumberField.Units.torsionOrder F` times the number of lattice points of `unitLattice S` in `B`. -/
theorem ncard_preimage_sUnitLogEmbedding {B : Set (logSpace S)}
    (hB : (B ∩ (unitLattice S : Set (logSpace S))).Finite) :
    ({ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul ξ) ∈ B}).ncard =
      NumberField.Units.torsionOrder F *
        (B ∩ (unitLattice S : Set (logSpace S))).ncard := by
  classical
  let f : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → logSpace S :=
    fun ξ ↦ logEmbedding S (Additive.ofMul ξ)
  let U : Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) := {ξ | f ξ ∈ B}
  let L : Set (logSpace S) := B ∩ (unitLattice S : Set (logSpace S))
  have hU : U.Finite := finite_preimage_sUnitLogEmbedding hB
  have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := hU.toFinset) (t := hB.toFinset)
    (fun ξ hξ ↦ hB.mem_toFinset.mpr
      ⟨hU.mem_toFinset.mp hξ, logEmbedding_mem_unitLattice S (Additive.ofMul ξ)⟩)
  rw [← Set.ncard_eq_toFinset_card U hU] at hcard
  have hsum : ∑ y ∈ hB.toFinset, #{ξ ∈ hU.toFinset | f ξ = y} =
      ∑ _y ∈ hB.toFinset, NumberField.Units.torsionOrder F := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyL : y ∈ L := hB.mem_toFinset.mp hy
    have hset : (↑({ξ ∈ hU.toFinset | f ξ = y}) :
        Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) = {ξ | f ξ = y} := by
      ext ξ
      simp only [Finset.mem_coe, Finset.mem_filter, hU.mem_toFinset, Set.mem_ofPred_eq,
        and_iff_right_iff_imp]
      intro hξ; change f ξ ∈ B; rw [hξ]; exact hyL.1
    obtain ⟨e⟩ := nonempty_sUnitLogEmbedding_fiber_equiv (F := F) (S := S) hyL.2
    rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr e).symm.trans (card_sUnitTorsion_eq_torsionOrder F S)
  rw [hcard, hsum, Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card L hB]

end FiberCounting

/-! ### Coset-uniform lattice point counting on the S-unit lattice -/

section LatticeCounting

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- **Coset-uniform lattice point asymptotic for the `S`-unit lattice.** For any bounded set
`D ⊆ logSpace S` whose frontier is Lipschitz parametrizable in codimension one, there exists
`A ≥ 0` such that for every translate `ξ : logSpace S` and every dilation `c ≥ 1`,
`|#((c • D) ∩ (ξ +ᵥ unitLattice S)) - vol(D) / R_S * c ^ (rank F + #S)|` is bounded by
`A * c ^ (rank F + #S - 1)` (with truncated `ℕ` subtraction, giving a constant error bound when
`rank F + #S = 0`). -/
theorem exists_abs_ncard_smul_inter_vadd_sUnitLattice_sub_le {D : Set (logSpace S)}
    (hDb : IsBounded D)
    (hDfr : TauCeti.IsLipschitzParametrizable (finrank ℝ (logSpace S) - 1) (frontier D)) :
    ∃ A ≥ (0 : ℝ), ∀ (ξ : logSpace S) (c : ℝ), 1 ≤ c →
      |(((c • D) ∩ (ξ +ᵥ (unitLattice S : Set (logSpace S)))).ncard : ℝ) -
          volume.real D / regulator S * c ^ (NumberField.Units.rank F + S.card)| ≤
        A * c ^ (NumberField.Units.rank F + S.card - 1) := by
  obtain ⟨A, hA0, hlat⟩ := TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le
    (μ := (volume : Measure (logSpace S))) (L := unitLattice S) hDb hDfr
  refine ⟨A, hA0, fun ξ c hc ↦ ?_⟩
  have h := hlat ξ c hc
  rwa [← regulator_def S, finrank_logSpace S] at h

/-- **Coset-uniform upper bound for the `S`-unit lattice.** Under the same boundedness and
codimension-one Lipschitz frontier hypotheses on `D ⊆ logSpace S`, there exists `C > 0` such that
for all `ξ : logSpace S` and all `c ≥ 1`,
`#((c • D) ∩ (ξ +ᵥ unitLattice S)) ≤ C * c ^ (rank F + #S)`. -/
theorem exists_ncard_smul_inter_vadd_sUnitLattice_le {D : Set (logSpace S)}
    (hDb : IsBounded D)
    (hDfr : TauCeti.IsLipschitzParametrizable (finrank ℝ (logSpace S) - 1) (frontier D)) :
    ∃ C > (0 : ℝ), ∀ (ξ : logSpace S) (c : ℝ), 1 ≤ c →
      (((c • D) ∩ (ξ +ᵥ (unitLattice S : Set (logSpace S)))).ncard : ℝ) ≤
        C * c ^ (NumberField.Units.rank F + S.card) := by
  obtain ⟨A, hA0, hlat⟩ := exists_abs_ncard_smul_inter_vadd_sUnitLattice_sub_le hDb hDfr
  let V : ℝ := volume.real D / regulator S
  have hV0 : 0 ≤ V := div_nonneg ENNReal.toReal_nonneg (regulator_pos S).le
  refine ⟨V + A + 1, by linarith, fun ξ c hc ↦ ?_⟩
  have hbound := (abs_le.mp (hlat ξ c hc)).2
  have hpow : c ^ (NumberField.Units.rank F + S.card - 1) ≤
      c ^ (NumberField.Units.rank F + S.card) :=
    pow_le_pow_right₀ hc (Nat.sub_le (NumberField.Units.rank F + S.card) 1)
  have hc_pow : 0 ≤ c ^ (NumberField.Units.rank F + S.card) :=
    pow_nonneg (zero_le_one.trans hc) _
  calc (((c • D) ∩ (ξ +ᵥ (unitLattice S : Set (logSpace S)))).ncard : ℝ)
      ≤ V * c ^ (NumberField.Units.rank F + S.card) +
          A * c ^ (NumberField.Units.rank F + S.card - 1) := by linarith
    _ ≤ V * c ^ (NumberField.Units.rank F + S.card) +
          A * c ^ (NumberField.Units.rank F + S.card) := by gcongr
    _ = (V + A) * c ^ (NumberField.Units.rank F + S.card) := by ring
    _ ≤ (V + A + 1) * c ^ (NumberField.Units.rank F + S.card) :=
        mul_le_mul_of_nonneg_right (by linarith) hc_pow

/-- **Asymptotic count of `S`-units in a dilated body.** Combining exact torsion-fiber counting
with the `S`-unit lattice point asymptotic gives
`|#{ξ ∈ O_{F, S}ˣ | logEmbedding S ξ ∈ c • D} - w_F * vol(D) / R_S * c ^ (rank F + #S)|`
bounded by `A * c ^ (rank F + #S - 1)` for all `c ≥ 1` (with truncated `ℕ` subtraction, giving a
constant error bound when `rank F + #S = 0`). -/
theorem exists_abs_ncard_preimage_smul_sUnitLogEmbedding_sub_le {D : Set (logSpace S)}
    (hDb : IsBounded D)
    (hDfr : TauCeti.IsLipschitzParametrizable (finrank ℝ (logSpace S) - 1) (frontier D)) :
    ∃ A ≥ (0 : ℝ), ∀ c : ℝ, 1 ≤ c →
      |(({ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
            logEmbedding S (Additive.ofMul ξ) ∈ c • D}).ncard : ℝ) -
          (NumberField.Units.torsionOrder F : ℝ) * volume.real D / regulator S *
            c ^ (NumberField.Units.rank F + S.card)| ≤
        A * c ^ (NumberField.Units.rank F + S.card - 1) := by
  obtain ⟨A₀, hA₀, hlat⟩ := exists_abs_ncard_smul_inter_vadd_sUnitLattice_sub_le hDb hDfr
  refine ⟨(NumberField.Units.torsionOrder F : ℝ) * A₀, by positivity, fun c hc ↦ ?_⟩
  have hncard : (({ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul ξ) ∈ c • D}).ncard : ℝ) =
      (NumberField.Units.torsionOrder F : ℝ) *
        (((c • D) ∩ (unitLattice S : Set (logSpace S))).ncard : ℝ) := by
    rw [ncard_preimage_sUnitLogEmbedding (finite_inter_sUnitLattice_of_isBounded (hDb.smul₀ c)),
      Nat.cast_mul]
  have hkey := hlat 0 c hc
  simp only [zero_vadd] at hkey
  rw [hncard, show (NumberField.Units.torsionOrder F : ℝ) *
        (((c • D) ∩ (unitLattice S : Set (logSpace S))).ncard : ℝ) -
      (NumberField.Units.torsionOrder F : ℝ) * volume.real D / regulator S *
        c ^ (NumberField.Units.rank F + S.card) =
      (NumberField.Units.torsionOrder F : ℝ) *
        ((((c • D) ∩ (unitLattice S : Set (logSpace S))).ncard : ℝ) -
          volume.real D / regulator S * c ^ (NumberField.Units.rank F + S.card)) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg _)

end LatticeCounting

end NumberField.AdelicAnalysis

end
