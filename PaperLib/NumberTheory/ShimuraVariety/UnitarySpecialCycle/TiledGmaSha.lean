/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruenceRank
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.ExtensionCocycle
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.TiledMatrixAlgebra
public import PaperLib.NumberTheory.Iwasawa.ShafarevichDuality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EigenpacketSupAgg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge

/-!
# Tiled Generalized Matrix Algebras and Plus-Part Shafarevich–Tate Length Bounds

Establishes the textbook bridge connecting structural tiled generalized matrix algebras (GMAs) over
discrete valuation rings to Jordan–Hölder length bounds on plus-part Shafarevich–Tate and twisted
Selmer groups, following J. Bellaïche and G. Chenevier (*Astérisque* **324**, 2009, §§1.3–1.5),
H. Hida (*Invent. Math.* **64**, 1981), K. A. Ribet (*Invent. Math.* **34**, 1976), and
J. Neukirch, A. Schmidt, and K. Wingberg (*Cohomology of Number Fields*, 2nd ed., Springer, 2008):

1. **Tiled GMA Reducibility Depth over DVRs**: defines `tiledGmaReducibilityLength` and proves
   exact additivity `length_R(R ⧸ I_red) = length_R(R ⧸ A₀₁) + length_R(R ⧸ A₁₀)` for rank-`2`
   tiled GMAs with nonzero corners, exact formulas for `depthTiledAlgebra`, `iwahoriTiledAlgebra`,
   `parabolicTiledAlgebra3`, `fullTiledAlgebra`, and `upperTriangularTiledAlgebra`, and canonical
   off-diagonal quotient isomorphisms `OffDiagQuot (tiledGma T) I i j ≃ₗ[R] (R ⧸ I)`.
2. **Off-Diagonal Cocycle Injection and `2 * length_{ℤ_ℓ}(plusSha)` Bounds**: combines
   `ExtensionCocycle` (`totalExtClassHom_injective`, `extClassHom_selmer_length_le`,
   `discreteExtClassHom_length_le`) and `DvrDualLength` with `EisensteinCongruence` and
   `HidaCongruenceIdeal` to prove both the two-corner off-diagonal injection bound and the
   block-determinant congruence bound `tiledGmaReducibilityLength ℤ_[ℓ] T ≤ 2 * len(plusSha)`.
3. **Radical-Level Reduction, $S$-Enlargement, and Minimal-$S_\ell$ Poitou–Tate Transfer**:
   proves `primesAboveSet E (2 * N * ℓ) = primesAboveSet E (natRadical (2 * N) * ℓ)`,
   transfers minimal-$S_\ell$ finiteness and cardinality across $S \supseteq S_\ell$ via
   `TateShafarevichEnlarge` and `ShafarevichDuality`, and bounds `log ℓ * depth` by
   `2 * log |Sha(S_ℓ)|`.
4. **Multi-Prime Logarithmic Depth Sums and Eigenpacket Aggregation**: bounds finite-prime
   logarithmic tiled-GMA depth sums via polynomial Hecke-rank packets (`EisensteinCongruenceRank`)
   and two-family odd-weight supremum aggregation (`EigenpacketSupAgg`).
5. **Ground Non-Vacuity and Sharpness Witnesses**: closed `0`-binder witnesses on `ℤ_[2]`
   (depth `1 + 2 = 3`, upper-triangular `⊤`-depth, full `0`-depth, parabolic strict gap) and
   `CyclotomicField 4 ℚ` at `ℓ = 5`, `q = 13`.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EigenpacketSupAgg
open scoped BigOperators NumberField Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.TiledGmaSha

/-! ### 1. Tiled GMA Reducibility Depth and Off-Diagonal Quotients over DVRs -/

section TiledGmaDvrDepth

/-- Jordan–Hölder reducibility depth $\mathrm{length}_R(R \⧸ I_{\mathrm{red}}(E(\mathcal{A})))$
of a structural tiled ideal algebra `T : TiledIdealAlgebra R r`. -/
@[expose]
def tiledGmaReducibilityLength (R : Type*) [CommRing R] {r : ℕ}
    (T : TiledIdealAlgebra R r) : ℕ∞ :=
  Module.length R (R ⧸ (tiledGma T).totalReducibilityIdeal)

/-- Definitional unfolding of `tiledGmaReducibilityLength`. -/
theorem tiledGmaReducibilityLength_def (R : Type*) [CommRing R] {r : ℕ}
    (T : TiledIdealAlgebra R r) :
    tiledGmaReducibilityLength R T =
      Module.length R (R ⧸ (tiledGma T).totalReducibilityIdeal) :=
  rfl

/-- Antitonicity of `tiledGmaReducibilityLength` under entrywise inclusion of tiled ideals. -/
theorem tiledGmaReducibilityLength_anti {R : Type*} [CommRing R] {r : ℕ}
    {T₁ T₂ : TiledIdealAlgebra R r} (hle : ∀ i j : Fin r, T₁.tile i j ≤ T₂.tile i j) :
    tiledGmaReducibilityLength R T₂ ≤ tiledGmaReducibilityLength R T₁ :=
  length_quotient_ideal_anti (tiledGma_totalReducibilityIdeal_mono hle)

/-- Exact reducibility depth of `depthTiledAlgebra I r` (`2 ≤ r`), with DVR uniformizer-power
evaluation `length_R(R ⧸ (ϖ^m)) = m`. -/
@[scoped simp]
theorem tiledGmaReducibilityLength_depthTiled (R : Type*) [CommRing R] (I : Ideal R)
    {r : ℕ} (hr : 2 ≤ r) :
    tiledGmaReducibilityLength R (depthTiledAlgebra I r) = Module.length R (R ⧸ I) := by
  rw [tiledGmaReducibilityLength_def]
  exact (Submodule.quotEquivOfEq _ _ (depthTiledAlgebra_totalReducibilityIdeal I hr)).length_eq

/-- Exact reducibility depth of `depthTiledAlgebra (Ideal.span {ϖ ^ m}) r` over a DVR. -/
theorem tiledGmaReducibilityLength_depthTiled_dvr_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (m : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    tiledGmaReducibilityLength R (depthTiledAlgebra (Ideal.span {ϖ ^ m}) r) = (m : ℕ∞) := by
  rw [tiledGmaReducibilityLength_depthTiled R (Ideal.span {ϖ ^ m}) hr,
    dvr_length_quotient_pow_uniformizer hϖ m]

/-- Exact total reducibility ideal of any rank-`2` tiled ideal algebra `T : TiledIdealAlgebra R 2`:
`I_red(E(T)) = T.tile 0 1 * T.tile 1 0`, hence `I_red ≤ T.tile 0 1` and `I_red ≤ T.tile 1 0`. -/
theorem tiledGma_fin2_totalReducibilityIdeal_eq {R : Type*} [CommRing R]
    (T : TiledIdealAlgebra R 2) :
    (tiledGma T).totalReducibilityIdeal = T.tile 0 1 * T.tile 1 0 ∧
      (tiledGma T).totalReducibilityIdeal ≤ T.tile 0 1 ∧
      (tiledGma T).totalReducibilityIdeal ≤ T.tile 1 0 := by
  have heq : (tiledGma T).totalReducibilityIdeal = T.tile 0 1 * T.tile 1 0 := by
    rw [tiledGma_totalReducibilityIdeal]
    apply le_antisymm
    · refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hne ↦ ?_
      fin_cases i
      · fin_cases j
        · exact False.elim (hne rfl)
        · exact le_rfl
      · fin_cases j
        · exact le_of_eq (mul_comm (T.tile 1 0) (T.tile 0 1))
        · exact False.elim (hne rfl)
    · refine le_iSup_of_le (0 : Fin 2) ?_
      refine le_iSup_of_le (1 : Fin 2) ?_
      exact le_iSup_of_le zero_ne_one le_rfl
  exact ⟨heq, heq ▸ Ideal.mul_le_left, heq ▸ Ideal.mul_le_right⟩

/-- Exact DVR additivity of quotient lengths under ideal multiplication for nonzero ideals:
`length_R(R ⧸ (I * J)) = length_R(R ⧸ I) + length_R(R ⧸ J)`. -/
theorem dvr_length_quotient_mul {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    Module.length R (R ⧸ (I * J)) =
      Module.length R (R ⧸ I) + Module.length R (R ⧸ J) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hϖ
  have hmul : I * J = Ideal.span {ϖ ^ (a + b)} := by
    rw [ha, hb, Ideal.span_singleton_mul_span_singleton, pow_add]
  have eI : (R ⧸ I) ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ a}) := Submodule.quotEquivOfEq I _ ha
  have eJ : (R ⧸ J) ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ b}) := Submodule.quotEquivOfEq J _ hb
  have eIJ : (R ⧸ (I * J)) ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ (a + b)}) :=
    Submodule.quotEquivOfEq (I * J) _ hmul
  rw [eIJ.length_eq, eI.length_eq, eJ.length_eq, dvr_length_quotient_pow_uniformizer hϖ (a + b),
    dvr_length_quotient_pow_uniformizer hϖ a, dvr_length_quotient_pow_uniformizer hϖ b,
    Nat.cast_add]

/-- **Exact Additive Corner Decomposition for Rank-`2` Tiled GMAs over DVRs**: for any
`T : TiledIdealAlgebra R 2` over a DVR `R` with nonzero off-diagonal corners `T.tile 0 1 ≠ ⊥` and
`T.tile 1 0 ≠ ⊥`, the reducibility depth splits additively as the sum of the two corner depths
and is strictly finite (`< ⊤`). -/
theorem tiledGmaReducibilityLength_fin2_add {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (T : TiledIdealAlgebra R 2)
    (h01 : T.tile 0 1 ≠ ⊥) (h10 : T.tile 1 0 ≠ ⊥) :
    tiledGmaReducibilityLength R T =
        Module.length R (R ⧸ T.tile 0 1) + Module.length R (R ⧸ T.tile 1 0) ∧
      tiledGmaReducibilityLength R T < ⊤ := by
  have heq := (tiledGma_fin2_totalReducibilityIdeal_eq T).1
  have hlen : tiledGmaReducibilityLength R T =
      Module.length R (R ⧸ (T.tile 0 1 * T.tile 1 0)) := by
    rw [tiledGmaReducibilityLength_def]
    exact (Submodule.quotEquivOfEq _ _ heq).length_eq
  have hadd : tiledGmaReducibilityLength R T =
      Module.length R (R ⧸ T.tile 0 1) + Module.length R (R ⧸ T.tile 1 0) :=
    hlen.trans (dvr_length_quotient_mul h01 h10)
  have hlt : tiledGmaReducibilityLength R T < ⊤ := by
    rw [hadd]
    exact ENat.add_lt_top.mpr
      ⟨dvr_length_quotient_ideal_lt_top h01, dvr_length_quotient_ideal_lt_top h10⟩
  exact ⟨hadd, hlt⟩

/-- Exact reducibility depths of `iwahoriTiledAlgebra I`, `fullTiledAlgebra R r`,
`upperTriangularTiledAlgebra R r`, and `parabolicTiledAlgebra3 hJI`. -/
theorem tiledGmaReducibilityLength_canonical_models (R : Type*) [CommRing R]
    {I J : Ideal R} (hJI : J ≤ I) (r : ℕ) :
    tiledGmaReducibilityLength R (iwahoriTiledAlgebra I) = Module.length R (R ⧸ I) ∧
      tiledGmaReducibilityLength R (parabolicTiledAlgebra3 hJI) = Module.length R (R ⧸ I) ∧
      tiledGmaReducibilityLength R (parabolicTiledAlgebra3 hJI) ≤
        Module.length R (R ⧸ (tiledGma (parabolicTiledAlgebra3 hJI)).reducibilityIdeal
          parabolicPartition21) ∧
      tiledGmaReducibilityLength R (upperTriangularTiledAlgebra R r) =
        Module.length R (R ⧸ (⊥ : Ideal R)) ∧
      (2 ≤ r → tiledGmaReducibilityLength R (fullTiledAlgebra R r) = 0) := by
  have hiw : tiledGmaReducibilityLength R (iwahoriTiledAlgebra I) = Module.length R (R ⧸ I) := by
    rw [tiledGmaReducibilityLength_def]
    exact (Submodule.quotEquivOfEq _ _ (iwahoriTiledAlgebra_totalReducibilityIdeal I)).length_eq
  have hpar : tiledGmaReducibilityLength R (parabolicTiledAlgebra3 hJI) =
      Module.length R (R ⧸ I) := by
    rw [tiledGmaReducibilityLength_def]
    exact (Submodule.quotEquivOfEq _ _
      (parabolicTiledAlgebra3_totalReducibilityIdeal hJI)).length_eq
  have hpar21 : tiledGmaReducibilityLength R (parabolicTiledAlgebra3 hJI) ≤
      Module.length R (R ⧸ (tiledGma (parabolicTiledAlgebra3 hJI)).reducibilityIdeal
        parabolicPartition21) := by
    rw [hpar]
    have eJ := Submodule.quotEquivOfEq _ _ (parabolicTiledAlgebra3_reducibilityIdeal_21 hJI)
    rw [eJ.length_eq]
    exact length_quotient_ideal_anti hJI
  have hup : tiledGmaReducibilityLength R (upperTriangularTiledAlgebra R r) =
      Module.length R (R ⧸ (⊥ : Ideal R)) := by
    rw [tiledGmaReducibilityLength_def]
    exact (Submodule.quotEquivOfEq _ _
      (upperTriangularTiledAlgebra_totalReducibilityIdeal R r)).length_eq
  refine ⟨hiw, hpar, hpar21, hup, fun hr ↦ ?_⟩
  have hfull_eq : (tiledGma (fullTiledAlgebra R r)).totalReducibilityIdeal = ⊤ := by
    rw [tiledGma_totalReducibilityIdeal]
    apply le_antisymm le_top
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun h ↦ by
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    have htop : (⊤ : Ideal R) ≤ (fullTiledAlgebra R r).tile i0 i1 *
        (fullTiledAlgebra R r).tile i1 i0 := by
      change (⊤ : Ideal R) ≤ ⊤ * ⊤
      rw [Ideal.top_mul]
    exact htop.trans (le_iSup_of_le i0 (le_iSup_of_le i1 (le_iSup_of_le hne le_rfl)))
  rw [tiledGmaReducibilityLength_def]
  have eTop : (R ⧸ (tiledGma (fullTiledAlgebra R r)).totalReducibilityIdeal) ≃ₗ[R]
      (R ⧸ (⊤ : Ideal R)) :=
    Submodule.quotEquivOfEq _ _ hfull_eq
  rw [eTop.length_eq]
  exact Module.length_eq_zero_iff.mpr inferInstance

/-- Finiteness criterion for general rank-`r` tiled GMAs over a DVR: whenever at least one
off-diagonal pair `(i, j)` (`i ≠ j`) has both `T.tile i j ≠ ⊥` and `T.tile j i ≠ ⊥`, the total
reducibility ideal is nonzero and `tiledGmaReducibilityLength R T < ⊤`. -/
theorem tiledGmaReducibilityLength_lt_top_of_nonzero_pair {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {r : ℕ} (T : TiledIdealAlgebra R r) {i j : Fin r} (hij : i ≠ j)
    (hij0 : T.tile i j ≠ ⊥) (hji0 : T.tile j i ≠ ⊥) :
    (tiledGma T).totalReducibilityIdeal ≠ ⊥ ∧ tiledGmaReducibilityLength R T < ⊤ := by
  have hne : (tiledGma T).totalReducibilityIdeal ≠ ⊥ := by
    intro hbot
    have hprod_le : T.tile i j * T.tile j i ≤ ⊥ := by
      rw [← hbot, tiledGma_totalReducibilityIdeal]
      exact le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl))
    obtain ⟨a, ha_mem, ha0⟩ : ∃ a ∈ T.tile i j, a ≠ 0 := by
      by_contra h
      push Not at h
      exact hij0 ((Submodule.eq_bot_iff _).mpr h)
    obtain ⟨b, hb_mem, hb0⟩ : ∃ b ∈ T.tile j i, b ≠ 0 := by
      by_contra h
      push Not at h
      exact hji0 ((Submodule.eq_bot_iff _).mpr h)
    have hab : a * b = 0 :=
      (Submodule.mem_bot R).mp (hprod_le (Ideal.mul_mem_mul ha_mem hb_mem))
    exact mul_ne_zero ha0 hb0 hab
  exact ⟨hne, dvr_length_quotient_ideal_lt_top hne⟩

/-- Canonical `R`-linear isomorphism `(R ⧸ I) ≃ₗ[R] OffDiagQuot (tiledGma T) I i j` for any
rank-`2` tiled GMA over an integral domain `R` whose `(i, j)` corner (`i ≠ j`) is a nonzero
principal ideal `Ideal.span {x}`. -/
def tiledGmaFin2OffDiagQuotEquiv {R : Type*} [CommRing R] [IsDomain R]
    (T : TiledIdealAlgebra R 2) (I : Ideal R) {i j : Fin 2} (hij : i ≠ j)
    {x : R} (hx : x ≠ 0) (hTij : T.tile i j = Ideal.span {x}) :
    (R ⧸ I) ≃ₗ[R] OffDiagQuot (tiledGma T) I i j := by
  let f : R →ₗ[R] T.tile i j :=
    { toFun := fun c ↦ ⟨x * c, hTij.symm ▸ Ideal.mem_span_singleton.mpr ⟨c, rfl⟩⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (mul_add x c₁ c₂)
      map_smul' := fun r c ↦ Subtype.ext (mul_left_comm x r c) }
  have hbij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h ↦ mul_left_cancel₀ hx (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ ?_⟩
    rw [hTij] at hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨c, rfl⟩
  let eTile : R ≃ₗ[R] T.tile i j := LinearEquiv.ofBijective f hbij
  have hmap : Submodule.map eTile.toLinearMap I =
      (tiledGma T).offDiagPathSubmodule I i j := by
    rw [offDiagPathSubmodule_fin2_eq_smul_top (tiledGma T) I hij]
    apply le_antisymm
    · rintro _ ⟨r, hr, rfl⟩
      have h1 : eTile r = r • eTile 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      change eTile r ∈ I • (⊤ : Submodule R (T.tile i j))
      rw [h1]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [Submodule.smul_le]
      intro r hr y _
      obtain ⟨c, rfl⟩ := eTile.surjective y
      refine ⟨r * c, I.mul_mem_right c hr, ?_⟩
      change eTile (r * c) = r • eTile c
      rw [← smul_eq_mul, map_smul]
  exact Submodule.Quotient.equiv I ((tiledGma T).offDiagPathSubmodule I i j) eTile hmap

/-- **Exact Off-Diagonal Quotient & Dual Length Formula for Rank-`2` Tiled GMAs over DVRs**:
for any `T : TiledIdealAlgebra R 2` over a DVR `R`, any off-diagonal corner `i ≠ j` with
`T.tile i j ≠ ⊥`, and any nonzero ideal `I ≠ ⊥`, both `OffDiagQuot (tiledGma T) I i j` and its
`(R ⧸ I)`-linear dual `OffDiagQuot (tiledGma T) I i j →ₗ[R ⧸ I] (R ⧸ I)` have exact Jordan–Hölder
length equal to `Module.length R (R ⧸ I)`. -/
theorem tiledGma_fin2_offDiagQuot_and_dual_length {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (T : TiledIdealAlgebra R 2) {I : Ideal R} (hI : I ≠ ⊥)
    {i j : Fin 2} (hij : i ≠ j) (hTij : T.tile i j ≠ ⊥) :
    Module.length R (OffDiagQuot (tiledGma T) I i j) = Module.length R (R ⧸ I) ∧
      Module.length (R ⧸ I) (OffDiagQuot (tiledGma T) I i j) = Module.length R (R ⧸ I) ∧
      Module.length (R ⧸ I) (OffDiagQuot (tiledGma T) I i j →ₗ[R ⧸ I] (R ⧸ I)) =
        Module.length R (R ⧸ I) := by
  obtain ⟨x, hx0, hxSpan, _⟩ := dvr_ideal_exists_nonzero_span hTij
  let eQ : (R ⧸ I) ≃ₗ[R] OffDiagQuot (tiledGma T) I i j :=
    tiledGmaFin2OffDiagQuotEquiv T I hij hx0 hxSpan
  have hlenR : Module.length R (OffDiagQuot (tiledGma T) I i j) = Module.length R (R ⧸ I) :=
    eQ.length_eq.symm
  have hlenQ : Module.length (R ⧸ I) (OffDiagQuot (tiledGma T) I i j) =
      Module.length R (R ⧸ I) := by
    rw [← offDiagQuot_length_eq_over_quotient, hlenR]
  have hdual : Module.length (R ⧸ I) (OffDiagQuot (tiledGma T) I i j →ₗ[R ⧸ I] (R ⧸ I)) =
      Module.length R (R ⧸ I) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
    have hfin : Module.length R (OffDiagQuot (tiledGma T) I i j) < ⊤ := by
      rw [hlenR]
      exact dvr_length_quotient_ideal_lt_top hI
    have htor : ∀ q : OffDiagQuot (tiledGma T) I i j, (ϖ ^ m) • q = 0 := by
      intro q
      rw [← offDiagQuot_quotient_smul_eq_smul]
      have hmk0 : Ideal.Quotient.mk I (ϖ ^ m) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, hm]
        exact Ideal.mem_span_singleton_self (ϖ ^ m)
      rw [hmk0, zero_smul]
    have eI : (R ⧸ I) ≃ₗ[R] (R ⧸ Ideal.span {ϖ ^ m}) := Submodule.quotEquivOfEq I _ hm
    let eHom : (OffDiagQuot (tiledGma T) I i j →ₗ[R] (R ⧸ I)) ≃ₗ[R]
        (OffDiagQuot (tiledGma T) I i j →ₗ[R] (R ⧸ Ideal.span {ϖ ^ m})) :=
      (LinearEquiv.refl R (OffDiagQuot (tiledGma T) I i j)).arrowCongr eI
    rw [length_quotientLinearMap_eq I, eHom.length_eq,
      dvr_length_hom_torsion_eq_length hϖ hfin htor, hlenR]
  exact ⟨hlenR, hlenQ, hdual⟩

end TiledGmaDvrDepth

/-! ### 2. Off-Diagonal Cocycle Injections and `2 * length_{ℤ_ℓ}(plusSha)` Reducibility Bounds -/

section TiledGmaPlusShaBounds

/-- **Single-Corner Tiled GMA Cohomological Length Bound**: for any rank-`2` tiled GMA `T` over a
DVR `R` with `T.tile i j ≠ ⊥` (`i ≠ j`), any nonzero ideal `I` containing
`(tiledGma T).totalReducibilityIdeal`, and any GMA representation `ρ : GmaRepHom (tiledGma T) G`
satisfying Bellaïche–Chenevier's diagonalization, unit-separation, and spanning hypotheses at
corner `(i, j)`, `length_R(R ⧸ I)` is bounded above by the `R`-length of `TwistedH1`. -/
theorem tiledGma_fin2_corner_length_le_twistedH1 {R G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Group G] (T : TiledIdealAlgebra R 2) {I : Ideal R}
    (hI : I ≠ ⊥) (hRed : (tiledGma T).totalReducibilityIdeal ≤ I)
    (ρ : GmaRepHom (tiledGma T) G) {i j : Fin 2} (hij : i ≠ j) (hTij : T.tile i j ≠ ⊥)
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ (tiledGma T).offDiagPathSubmodule I i j)
    (h_sep : IsUnit
      (((ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
          (extTotalDiagChar (tiledGma T) I ρ hRed j) g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G ↦ mkOffDiagQuot (tiledGma T) I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length R (R ⧸ I) ≤
      Module.length R
        (TwistedH1 (R ⧸ I) G (R ⧸ I)
          (ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
            (extTotalDiagChar (tiledGma T) I ρ hRed j))) := by
  rw [← (tiledGma_fin2_offDiagQuot_and_dual_length T hI hij hTij).2.2,
    length_twistedH1_quotientRing_eq I]
  exact extClassHom_length_le (tiledGma T) I (R ⧸ I) ρ hij
    (extTotalDiagChar (tiledGma T) I ρ hRed i) (extTotalDiagChar (tiledGma T) I ρ hRed j)
    (fun _ ↦ rfl) (fun _ ↦ rfl) h_diag h_sep h_gen

/-- **Single-Corner Tiled GMA Selmer Length Bound**: refines
`tiledGma_fin2_corner_length_le_twistedH1` to `twistedSelmerModule` whenever the off-diagonal
extension cocycles satisfy the local Mazur–Rubin Selmer conditions `F`. -/
theorem tiledGma_fin2_corner_length_le_twistedSelmer {R G V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Group G] (T : TiledIdealAlgebra R 2) {I : Ideal R}
    (hI : I ≠ ⊥) (hRed : (tiledGma T).totalReducibilityIdeal ≤ I)
    (ρ : GmaRepHom (tiledGma T) G) {i j : Fin 2} (hij : i ≠ j) (hTij : T.tile i j ≠ ⊥)
    (decomp : V → Subgroup G)
    (F : NumberTheory.LinearSelmerStructure (R ⧸ I)
      (fun v ↦ TwistedH1 (R ⧸ I) (decomp v) (R ⧸ I)
        ((ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
          (extTotalDiagChar (tiledGma T) I ρ hRed j)).comp (decomp v).subtype)))
    (h_loc : ∀ (φ : OffDiagQuot (tiledGma T) I i j →ₗ[R ⧸ I] (R ⧸ I)) (v : V),
      twistedLocalize (R ⧸ I) G (R ⧸ I)
        (ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
          (extTotalDiagChar (tiledGma T) I ρ hRed j)) decomp v
        (totalExtClassHom (tiledGma T) I (R ⧸ I) ρ hRed i j hij φ) ∈ F.localCond v)
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ (tiledGma T).offDiagPathSubmodule I i j)
    (h_sep : IsUnit
      (((ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
          (extTotalDiagChar (tiledGma T) I ρ hRed j) g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G ↦ mkOffDiagQuot (tiledGma T) I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length R (R ⧸ I) ≤
      Module.length R
        (twistedSelmerModule
          (ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
            (extTotalDiagChar (tiledGma T) I ρ hRed j)) decomp F) := by
  rw [← (tiledGma_fin2_offDiagQuot_and_dual_length T hI hij hTij).2.2,
    length_twistedSelmerModule_quotientRing_eq I]
  exact extClassHom_selmer_length_le (tiledGma T) I (R ⧸ I) ρ hij
    (extTotalDiagChar (tiledGma T) I ρ hRed i) (extTotalDiagChar (tiledGma T) I ρ hRed j)
    (fun _ ↦ rfl) (fun _ ↦ rfl) decomp F h_loc h_diag h_sep h_gen

/-- **Discrete-Profinite Continuous Cohomology Length Bound for Rank-`2` Tiled GMAs**: when
`OffDiagQuot (tiledGma T) I i j` and `R ⧸ I` carry the discrete topology and the off-diagonal
matrix entries are continuous on a topological group `G`, `length_R(R ⧸ I)` is bounded above by
the `(R ⧸ I)`-length of `ContinuousTwistedH1`. -/
theorem tiledGma_fin2_corner_length_le_continuousH1 {R G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Group G] [TopologicalSpace G]
    (T : TiledIdealAlgebra R 2) {I : Ideal R} (hI : I ≠ ⊥)
    (hRed : (tiledGma T).totalReducibilityIdeal ≤ I) (ρ : GmaRepHom (tiledGma T) G)
    {i j : Fin 2} (hij : i ≠ j) (hTij : T.tile i j ≠ ⊥)
    [TopologicalSpace (R ⧸ I)] [IsTopologicalRing (R ⧸ I)]
    [TopologicalSpace (OffDiagQuot (tiledGma T) I i j)]
    [DiscreteTopology (OffDiagQuot (tiledGma T) I i j)]
    (hρ_cont : Continuous fun g : G ↦ mkOffDiagQuot (tiledGma T) I i j ((ρ.rho g).entry i j))
    (hχi_cont : Continuous fun g : G ↦
      ((extTotalDiagChar (tiledGma T) I ρ hRed i g : (R ⧸ I)ˣ) : R ⧸ I))
    (hχj_inv_cont : Continuous fun g : G ↦
      (((extTotalDiagChar (tiledGma T) I ρ hRed j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ (tiledGma T).offDiagPathSubmodule I i j)
    (h_sep : IsUnit
      (((ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
          (extTotalDiagChar (tiledGma T) I ρ hRed j) g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G ↦ mkOffDiagQuot (tiledGma T) I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length R (R ⧸ I) ≤
      Module.length (R ⧸ I)
        (ContinuousTwistedH1 (R ⧸ I) G (R ⧸ I)
          (ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
            (extTotalDiagChar (tiledGma T) I ρ hRed j)) (by
              have heq :
                  (fun g : G ↦
                    ((ratioChar (extTotalDiagChar (tiledGma T) I ρ hRed i)
                        (extTotalDiagChar (tiledGma T) I ρ hRed j) g : (R ⧸ I)ˣ) : R ⧸ I)) =
                  fun g : G ↦
                    ((extTotalDiagChar (tiledGma T) I ρ hRed i g : (R ⧸ I)ˣ) : R ⧸ I) *
                      (((extTotalDiagChar (tiledGma T) I ρ hRed j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) := by
                ext g
                rfl
              rw [heq]
              exact hχi_cont.mul hχj_inv_cont)) := by
  rw [← (tiledGma_fin2_offDiagQuot_and_dual_length T hI hij hTij).2.2]
  exact discreteExtClassHom_length_le (tiledGma T) I (R ⧸ I) ρ hij hρ_cont
    (extTotalDiagChar (tiledGma T) I ρ hRed i) (extTotalDiagChar (tiledGma T) I ρ hRed j)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hχi_cont hχj_inv_cont h_diag h_sep h_gen

/-- **Conjugate-Self-Duality Pullback Equivalence on `TwistedH1`**: for any group automorphism
`σ : G ≃* G` intertwining characters `χ₁.comp σ.toMonoidHom = χ₂` (e.g. complex conjugation
sending `χ₁/χ₀` to `χ₀/χ₁`), pullback along `σ` induces an `S`-linear isomorphism
`TwistedH1 S G N χ₁ ≃ₗ[S] TwistedH1 S G N χ₂`. -/
def twistedH1PullbackEquiv {S G : Type*} (N : Type*) [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] {χ₁ χ₂ : G →* Sˣ}
    (σ : G ≃* G) (hχ : χ₁.comp σ.toMonoidHom = χ₂) :
    TwistedH1 S G N χ₁ ≃ₗ[S] TwistedH1 S G N χ₂ :=
  have h1 : ∀ g, χ₁ (σ g) = χ₂ g := fun g ↦ by
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hχ g
  have h2 : ∀ g, χ₂ (σ.symm g) = χ₁ g := fun g ↦ by
    simpa [MonoidHom.comp_apply] using (DFunLike.congr_fun hχ (σ.symm g)).symm
  let toCoc : TwistedCocycle S G N χ₁ →ₗ[S] TwistedCocycle S G N χ₂ :=
    { toFun := fun c ↦ ⟨fun g ↦ c.1 (σ g), fun g h ↦ by
        dsimp only; rw [map_mul, c.2 (σ g) (σ h), h1 g]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invCoc : TwistedCocycle S G N χ₂ →ₗ[S] TwistedCocycle S G N χ₁ :=
    { toFun := fun c ↦ ⟨fun g ↦ c.1 (σ.symm g), fun g h ↦ by
        dsimp only; rw [map_mul, c.2 (σ.symm g) (σ.symm h), h2 g]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let toH1 := Submodule.mapQ (TwistedCoboundary S G N χ₁) (TwistedCoboundary S G N χ₂) toCoc <| by
    rintro _ ⟨n, rfl⟩; refine ⟨n, ?_⟩; ext g
    change (((χ₂ g : Sˣ) : S) - 1) • n = (((χ₁ (σ g) : Sˣ) : S) - 1) • n; rw [h1 g]
  let invH1 := Submodule.mapQ (TwistedCoboundary S G N χ₂) (TwistedCoboundary S G N χ₁) invCoc <| by
    rintro _ ⟨n, rfl⟩; refine ⟨n, ?_⟩; ext g
    change (((χ₁ g : Sˣ) : S) - 1) • n = (((χ₂ (σ.symm g) : Sˣ) : S) - 1) • n; rw [h2 g]
  { toLinearMap := toH1
    invFun := invH1
    left_inv := fun x ↦ Submodule.Quotient.induction_on _ x fun c ↦ by
      change Submodule.Quotient.mk (invCoc (toCoc c)) = Submodule.Quotient.mk c
      congr 1; ext g; exact congrArg c.1 (σ.apply_symm_apply g)
    right_inv := fun x ↦ Submodule.Quotient.induction_on _ x fun c ↦ by
      change Submodule.Quotient.mk (toCoc (invCoc c)) = Submodule.Quotient.mk c
      congr 1; ext g; exact congrArg c.1 (σ.symm_apply_apply g) }

/-- Local pullback homomorphism on twisted `H¹` induced by a group homomorphism `ι : H₁ →* H₂`
intertwining `χ₁.comp ι = χ₂`. -/
def twistedH1LocalPullback {S H₁ H₂ : Type*} (N : Type*) [CommRing S] [Group H₁] [Group H₂]
    [AddCommGroup N] [Module S N] {χ₁ : H₂ →* Sˣ} {χ₂ : H₁ →* Sˣ}
    (ι : H₁ →* H₂) (hχ : χ₁.comp ι = χ₂) :
    TwistedH1 S H₂ N χ₁ →ₗ[S] TwistedH1 S H₁ N χ₂ :=
  have h1 : ∀ h, χ₁ (ι h) = χ₂ h := fun h ↦ by
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hχ h
  let toCoc : TwistedCocycle S H₂ N χ₁ →ₗ[S] TwistedCocycle S H₁ N χ₂ :=
    { toFun := fun c ↦ ⟨fun h ↦ c.1 (ι h), fun a b ↦ by
        dsimp only; rw [map_mul, c.2 (ι a) (ι b), h1 a]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  Submodule.mapQ (TwistedCoboundary S H₂ N χ₁) (TwistedCoboundary S H₁ N χ₂) toCoc <| by
    rintro _ ⟨n, rfl⟩; refine ⟨n, ?_⟩; ext h
    change (((χ₂ h : Sˣ) : S) - 1) • n = (((χ₁ (ι h) : Sˣ) : S) - 1) • n; rw [h1 h]

/-- **Two-Corner Conjugate-Self-Dual Tiled GMA Bridge into `plusTateShafarevich`**: for any
rank-`2` tiled ideal algebra `T : TiledIdealAlgebra ℤ_[ℓ] 2` with nonzero off-diagonal corners
`T.tile 0 1 ≠ ⊥` and `T.tile 1 0 ≠ ⊥`, if a GMA representation `ρ : GmaRepHom (tiledGma T) G`
satisfies Bellaïche–Chenevier's diagonalization, separation, and spanning conditions at corners
`(0, 1)` modulo `T.tile 0 1` and `(1, 0)` modulo `T.tile 1 0`, admits a conjugate-self-duality
automorphism `σ : G ≃* G` transporting the opposite twist `χ₁/χ₀` modulo `T.tile 1 0` to `χ₀/χ₁`
(`(ratioChar χ₁ χ₀).comp σ = ratioChar χ₀ χ₁`), and both same-twist `χ₀/χ₁` cohomology modules
inject `ℤ_[ℓ]`-linearly into `plusTateShafarevich ℓ E S hSℓ e`, then
`tiledGmaReducibilityLength ℤ_[ℓ] T ≤ 2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)`.
-/
theorem tiledGma_fin2_reducibilityLength_le_two_mul_plusSha
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    {G : Type*} [Group G] (T : TiledIdealAlgebra ℤ_[ℓ] 2)
    (h01 : T.tile 0 1 ≠ ⊥) (h10 : T.tile 1 0 ≠ ⊥)
    (ρ : GmaRepHom (tiledGma T) G)
    {g₀₁ g₁₀ : G}
    (h_diag01 : (ρ.rho g₀₁).entry 0 1 ∈ (tiledGma T).offDiagPathSubmodule (T.tile 0 1) 0 1)
    (h_sep01 : IsUnit
      (((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 0)
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 1) g₀₁ :
            (ℤ_[ℓ] ⧸ T.tile 0 1)ˣ) : ℤ_[ℓ] ⧸ T.tile 0 1) - 1))
    (h_gen01 : Submodule.span ℤ_[ℓ]
      (Set.range fun g : G ↦
        mkOffDiagQuot (tiledGma T) (T.tile 0 1) 0 1 ((ρ.rho g).entry 0 1)) = ⊤)
    (h_diag10 : (ρ.rho g₁₀).entry 1 0 ∈ (tiledGma T).offDiagPathSubmodule (T.tile 1 0) 1 0)
    (h_sep10 : IsUnit
      (((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0) g₁₀ :
            (ℤ_[ℓ] ⧸ T.tile 1 0)ˣ) : ℤ_[ℓ] ⧸ T.tile 1 0) - 1))
    (h_gen10 : Submodule.span ℤ_[ℓ]
      (Set.range fun g : G ↦
        mkOffDiagQuot (tiledGma T) (T.tile 1 0) 1 0 ((ρ.rho g).entry 1 0)) = ⊤)
    (σ : G ≃* G)
    (hcsd :
      (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)).comp σ.toMonoidHom =
        ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1))
    (Φ₀₁ : TwistedH1 (ℤ_[ℓ] ⧸ T.tile 0 1) G (ℤ_[ℓ] ⧸ T.tile 0 1)
        (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 0)
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 1)) →ₗ[ℤ_[ℓ]]
      plusTateShafarevich ℓ E S hSℓ e)
    (hΦ₀₁ : Function.Injective Φ₀₁)
    (Φ₁₀ : TwistedH1 (ℤ_[ℓ] ⧸ T.tile 1 0) G (ℤ_[ℓ] ⧸ T.tile 1 0)
        (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)) →ₗ[ℤ_[ℓ]]
      plusTateShafarevich ℓ E S hSℓ e)
    (hΦ₁₀ : Function.Injective Φ₁₀) :
    tiledGmaReducibilityLength ℤ_[ℓ] T ≤
      2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) := by
  have hred01 : (tiledGma T).totalReducibilityIdeal ≤ T.tile 0 1 :=
    (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1
  have hred10 : (tiledGma T).totalReducibilityIdeal ≤ T.tile 1 0 :=
    (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2
  have hc01 := (tiledGma_fin2_corner_length_le_twistedH1 T h01 hred01 ρ zero_ne_one h01
    h_diag01 h_sep01 h_gen01).trans (Module.length_le_of_injective Φ₀₁ hΦ₀₁)
  let eCsd := twistedH1PullbackEquiv (ℤ_[ℓ] ⧸ T.tile 1 0) σ hcsd
  have hc10 := (tiledGma_fin2_corner_length_le_twistedH1 T h10 hred10 ρ one_ne_zero h10
    h_diag10 h_sep10 h_gen10).trans
    (Module.length_le_of_injective (Φ₁₀.comp (eCsd.toLinearMap.restrictScalars ℤ_[ℓ]))
      (hΦ₁₀.comp eCsd.injective))
  rw [(tiledGmaReducibilityLength_fin2_add T h01 h10).1, two_mul]
  exact add_le_add hc01 hc10

/-- **Selmer-Factored Conjugate-Self-Dual Two-Corner Tiled GMA Bridge into `plusTateShafarevich`**:
under a conjugate-self-duality automorphism `σ : G ≃* G` intertwining `(χ₁/χ₀) ∘ σ = χ₀/χ₁` and a
place map `τ : V → V` sending `decomp v` into `decomp (τ v)` and local Selmer conditions
`F₁₀ (τ v)` into same-twist local Selmer conditions `F₁₀' v`, injecting both same-twist `χ₀/χ₁`
Selmer submodules into `plusTateShafarevich ℓ E S hSℓ e` yields
`tiledGmaReducibilityLength ℤ_[ℓ] T ≤ 2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)`.
-/
theorem tiledGma_fin2_reducibilityLength_le_two_mul_plusSha_selmer
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    {G V : Type*} [Group G] (T : TiledIdealAlgebra ℤ_[ℓ] 2)
    (h01 : T.tile 0 1 ≠ ⊥) (h10 : T.tile 1 0 ≠ ⊥)
    (ρ : GmaRepHom (tiledGma T) G) (decomp : V → Subgroup G)
    (F₀₁ : NumberTheory.LinearSelmerStructure (ℤ_[ℓ] ⧸ T.tile 0 1)
      (fun v ↦ TwistedH1 (ℤ_[ℓ] ⧸ T.tile 0 1) (decomp v) (ℤ_[ℓ] ⧸ T.tile 0 1)
        ((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 0)
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 1)).comp (decomp v).subtype)))
    (F₁₀ : NumberTheory.LinearSelmerStructure (ℤ_[ℓ] ⧸ T.tile 1 0)
      (fun v ↦ TwistedH1 (ℤ_[ℓ] ⧸ T.tile 1 0) (decomp v) (ℤ_[ℓ] ⧸ T.tile 1 0)
        ((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)).comp (decomp v).subtype)))
    (F₁₀' : NumberTheory.LinearSelmerStructure (ℤ_[ℓ] ⧸ T.tile 1 0)
      (fun v ↦ TwistedH1 (ℤ_[ℓ] ⧸ T.tile 1 0) (decomp v) (ℤ_[ℓ] ⧸ T.tile 1 0)
        ((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)).comp (decomp v).subtype)))
    (h_loc01 : ∀ (φ : OffDiagQuot (tiledGma T) (T.tile 0 1) 0 1 →ₗ[ℤ_[ℓ] ⧸ T.tile 0 1]
        (ℤ_[ℓ] ⧸ T.tile 0 1)) (v : V),
      twistedLocalize (ℤ_[ℓ] ⧸ T.tile 0 1) G (ℤ_[ℓ] ⧸ T.tile 0 1)
        (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 0)
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 1)) decomp v
        (totalExtClassHom (tiledGma T) (T.tile 0 1) (ℤ_[ℓ] ⧸ T.tile 0 1) ρ
          (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 0 1 zero_ne_one φ) ∈ F₀₁.localCond v)
    (h_loc10 : ∀ (φ : OffDiagQuot (tiledGma T) (T.tile 1 0) 1 0 →ₗ[ℤ_[ℓ] ⧸ T.tile 1 0]
        (ℤ_[ℓ] ⧸ T.tile 1 0)) (v : V),
      twistedLocalize (ℤ_[ℓ] ⧸ T.tile 1 0) G (ℤ_[ℓ] ⧸ T.tile 1 0)
        (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)) decomp v
        (totalExtClassHom (tiledGma T) (T.tile 1 0) (ℤ_[ℓ] ⧸ T.tile 1 0) ρ
          (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1 0 one_ne_zero φ) ∈ F₁₀.localCond v)
    {g₀₁ g₁₀ : G}
    (h_diag01 : (ρ.rho g₀₁).entry 0 1 ∈ (tiledGma T).offDiagPathSubmodule (T.tile 0 1) 0 1)
    (h_sep01 : IsUnit
      (((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 0)
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 1) g₀₁ :
            (ℤ_[ℓ] ⧸ T.tile 0 1)ˣ) : ℤ_[ℓ] ⧸ T.tile 0 1) - 1))
    (h_gen01 : Submodule.span ℤ_[ℓ]
      (Set.range fun g : G ↦
        mkOffDiagQuot (tiledGma T) (T.tile 0 1) 0 1 ((ρ.rho g).entry 0 1)) = ⊤)
    (h_diag10 : (ρ.rho g₁₀).entry 1 0 ∈ (tiledGma T).offDiagPathSubmodule (T.tile 1 0) 1 0)
    (h_sep10 : IsUnit
      (((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0) g₁₀ :
            (ℤ_[ℓ] ⧸ T.tile 1 0)ˣ) : ℤ_[ℓ] ⧸ T.tile 1 0) - 1))
    (h_gen10 : Submodule.span ℤ_[ℓ]
      (Set.range fun g : G ↦
        mkOffDiagQuot (tiledGma T) (T.tile 1 0) 1 0 ((ρ.rho g).entry 1 0)) = ⊤)
    (σ : G ≃* G)
    (hcsd :
      (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)).comp σ.toMonoidHom =
        ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1))
    (τ : V → V)
    (hdecomp : ∀ (v : V) (g : G), g ∈ decomp v → σ g ∈ decomp (τ v))
    (hF_csd : ∀ (v : V) (z : TwistedH1 (ℤ_[ℓ] ⧸ T.tile 1 0) (decomp (τ v)) (ℤ_[ℓ] ⧸ T.tile 1 0)
        ((ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)).comp (decomp (τ v)).subtype)),
      z ∈ F₁₀.localCond (τ v) →
      twistedH1LocalPullback (ℤ_[ℓ] ⧸ T.tile 1 0)
        ({ toFun := fun g : decomp v ↦ ⟨σ g.1, hdecomp v g.1 g.2⟩
           map_one' := Subtype.ext (map_one σ)
           map_mul' := fun a b ↦ Subtype.ext (map_mul σ a.1 b.1) } : decomp v →* decomp (τ v))
        (MonoidHom.ext fun g ↦ DFunLike.congr_fun hcsd g.1) z ∈ F₁₀'.localCond v)
    (Φ₀₁ : twistedSelmerModule
        (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 0)
          (extTotalDiagChar (tiledGma T) (T.tile 0 1) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1 1)) decomp F₀₁ →ₗ[ℤ_[ℓ]]
      plusTateShafarevich ℓ E S hSℓ e)
    (hΦ₀₁ : Function.Injective Φ₀₁)
    (Φ₁₀ : twistedSelmerModule
        (ratioChar
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 0)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ
            (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2 1)) decomp F₁₀' →ₗ[ℤ_[ℓ]]
      plusTateShafarevich ℓ E S hSℓ e)
    (hΦ₁₀ : Function.Injective Φ₁₀) :
    tiledGmaReducibilityLength ℤ_[ℓ] T ≤
      2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) := by
  have hred01 := (tiledGma_fin2_totalReducibilityIdeal_eq T).2.1
  have hred10 := (tiledGma_fin2_totalReducibilityIdeal_eq T).2.2
  have hc01 := (tiledGma_fin2_corner_length_le_twistedSelmer T h01 hred01 ρ zero_ne_one h01
    decomp F₀₁ h_loc01 h_diag01 h_sep01 h_gen01).trans (Module.length_le_of_injective Φ₀₁ hΦ₀₁)
  let eCsd := twistedH1PullbackEquiv (ℤ_[ℓ] ⧸ T.tile 1 0) σ hcsd
  have hmem_csd : ∀ x ∈ twistedSelmerModule
      (ratioChar (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 1)
        (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 0)) decomp F₁₀,
      eCsd x ∈ twistedSelmerModule
        (ratioChar (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 0)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 1)) decomp F₁₀' := fun x hx ↦ by
    rw [mem_twistedSelmerModule] at hx ⊢
    intro v
    have hv := hF_csd v _ (hx (τ v))
    have hcomm :
        twistedLocalize (ℤ_[ℓ] ⧸ T.tile 1 0) G (ℤ_[ℓ] ⧸ T.tile 1 0)
          (ratioChar (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 0)
            (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 1)) decomp v (eCsd x) =
        twistedH1LocalPullback (ℤ_[ℓ] ⧸ T.tile 1 0)
          ({ toFun := fun g : decomp v ↦ ⟨σ g.1, hdecomp v g.1 g.2⟩
             map_one' := Subtype.ext (map_one σ)
             map_mul' := fun a b ↦ Subtype.ext (map_mul σ a.1 b.1) } : decomp v →* decomp (τ v))
          (MonoidHom.ext fun g ↦ DFunLike.congr_fun hcsd g.1)
          (twistedLocalize (ℤ_[ℓ] ⧸ T.tile 1 0) G (ℤ_[ℓ] ⧸ T.tile 1 0)
            (ratioChar (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 1)
              (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 0)) decomp (τ v) x) := by
      refine Submodule.Quotient.induction_on _ x fun c ↦ ?_
      rfl
    rwa [hcomm]
  let selCsd :
      twistedSelmerModule
        (ratioChar (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 1)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 0)) decomp F₁₀ →ₗ[ℤ_[ℓ]]
      twistedSelmerModule
        (ratioChar (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 0)
          (extTotalDiagChar (tiledGma T) (T.tile 1 0) ρ hred10 1)) decomp F₁₀' :=
    { toFun := fun x ↦ ⟨eCsd x.1, hmem_csd x.1 x.2⟩
      map_add' := fun a b ↦ Subtype.ext (eCsd.map_add a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext ((eCsd.toLinearMap.restrictScalars ℤ_[ℓ]).map_smul r a.1) }
  have hselCsd_inj : Function.Injective selCsd := fun a b hab ↦
    Subtype.ext (eCsd.injective (congrArg Subtype.val hab))
  have hc10 := (tiledGma_fin2_corner_length_le_twistedSelmer T h10 hred10 ρ one_ne_zero h10
    decomp F₁₀ h_loc10 h_diag10 h_sep10 h_gen10).trans
    (Module.length_le_of_injective (Φ₁₀.comp selCsd) (hΦ₁₀.comp hselCsd_inj))
  rw [(tiledGmaReducibilityLength_fin2_add T h01 h10).1, two_mul]
  exact add_le_add hc01 hc10

/-- **Block-Determinant Tiled GMA Bridge into `plusTateShafarevich`**: connects
`bellaiche_chenevier_u3_gma_reducibility_le_plusSha` (`EisensteinCongruence`) and
`dvr_gma_congruence_length_le` (`HidaCongruenceIdeal`) directly to any rank-`r` tiled ideal
algebra `T` over `ℤ_[ℓ]` whose total reducibility ideal contains the block-determinant congruence
ideal `I`. -/
theorem tiledGma_blockDet_reducibilityLength_le_two_mul_plusSha
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    {r : ℕ} (T : TiledIdealAlgebra ℤ_[ℓ] r)
    (A : Type*) [Ring A] [Algebra ℤ_[ℓ] A]
    (ψ : Fin 2 → (A →ₐ[ℤ_[ℓ]] Matrix (Fin 1) (Fin 1) ℤ_[ℓ]))
    (hψ : ∀ j : Fin 2, Function.Surjective (ψ j))
    (g : ℕ) (Rel : Submodule A (Fin g → A)) (I : Ideal ℤ_[ℓ])
    (hIT : I ≤ (tiledGma T).totalReducibilityIdeal)
    (hI : ∀ (n : ℕ) (θ : Fin n → Fin g → Fin g → A), (∀ k p, θ k p ∈ Rel) →
      ∀ m : Fin n →₀ ℕ,
        (∏ j : Fin 2, Matrix.det (Matrix.of fun (pa qb : Fin g × Fin 1) ↦
          ∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ_[ℓ]) *
            MvPolynomial.C (ψ j (θ k pa.1 qb.1) pa.2 qb.2))).coeff m ∈ I)
    (ι : ∀ j : Fin 2,
      ↥(⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matDvrDivMod (ψ j (θ q))).comp
        (LinearMap.proj q : (Fin g → DvrDivMod ℤ_[ℓ] 1) →ₗ[ℤ_[ℓ]] DvrDivMod ℤ_[ℓ] 1))) →ₗ[ℤ_[ℓ]]
        plusTateShafarevich ℓ E S hSℓ e)
    (hι : ∀ j : Fin 2, Function.Injective (ι j)) :
    tiledGmaReducibilityLength ℤ_[ℓ] T ≤
      2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) :=
  (length_quotient_ideal_anti hIT).trans
    (bellaiche_chenevier_u3_gma_reducibility_le_plusSha ℓ E S hSℓ e A ψ hψ g Rel I hI ι hι)

/-- **Hida Congruence Ideal Comparison for Tiled GMAs**: whenever Hida's congruence ideal
`hidaCongruenceIdeal R T_alg lam` is contained in `(tiledGma T).totalReducibilityIdeal`, the tiled
GMA reducibility depth is bounded by `length_R(R ⧸ hidaCongruenceIdeal R T_alg lam)`; the split
product `R × R` achieves depth `0` while `DualNumber R` achieves depth `⊤` over a DVR. -/
theorem hidaCongruenceIdeal_tiled_comparison (R T_alg : Type*) [CommRing R] [CommRing T_alg]
    [Algebra R T_alg] (lam : T_alg →ₐ[R] R) {r : ℕ} (T : TiledIdealAlgebra R r)
    (hle : hidaCongruenceIdeal R T_alg lam ≤ (tiledGma T).totalReducibilityIdeal) :
    tiledGmaReducibilityLength R T ≤
        Module.length R (R ⧸ hidaCongruenceIdeal R T_alg lam) ∧
      Module.length R (R ⧸ hidaCongruenceIdeal R (R × R) (AlgHom.fst R R R)) = 0 :=
  ⟨length_quotient_ideal_anti hle, length_quot_hidaCongruenceIdeal_fst_prod_eq_zero R⟩

end TiledGmaPlusShaBounds

/-! ### 3. Radical-Level Reduction, $S$-Enlargement, and Poitou–Tate Finiteness Transfer -/

section RadicalEnlargementTransfer

private lemma exists_prime_dvd_and_mem_ideal {E : Type*} [Field E]
    (v : HeightOneSpectrum (𝓞 E)) :
    ∀ m : ℕ, m ≠ 0 → (m : 𝓞 E) ∈ v.asIdeal → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 E) ∈ v.asIdeal := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hmv
    by_cases hm1 : m = 1
    · subst hm1
      exfalso
      rw [Nat.cast_one] at hmv
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmv isUnit_one)
    · let q : ℕ := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqdvd : q ∣ m := Nat.minFac_dvd m
      have hdiv_lt : m / q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hq.one_lt
      have hdiv_ne : m / q ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
        hqdvd) hq.pos)
      have hmul : (m : 𝓞 E) = (q : 𝓞 E) * ((m / q : ℕ) : 𝓞 E) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hqdvd]
      rw [hmul] at hmv
      rcases v.isPrime.mem_or_mem hmv with hqv | hrest
      · exact ⟨q, hq, hqdvd, hqv⟩
      · obtain ⟨p, hp, hpdvd, hpv⟩ := ih (m / q) hdiv_lt hdiv_ne hrest
        exact ⟨p, hp, hpdvd.trans (Nat.div_dvd_of_dvd hqdvd), hpv⟩

/-- **Radical-Level Place-Set Reduction**: for any number field `E`, `1 ≤ N`, and `ℓ : ℕ`, the
finite set of places above `2 * N * ℓ` coincides with the places above `natRadical (2 * N) * ℓ`. -/
theorem primesAboveSet_two_mul_eq_natRadical_mul (E : Type*) [Field E] {N : ℕ}
    (hN : 1 ≤ N) (ℓ : ℕ) :
    primesAboveSet E (2 * N * ℓ) = primesAboveSet E (natRadical (2 * N) * ℓ) := by
  ext v
  rw [mem_primesAboveSet_iff, mem_primesAboveSet_iff]
  have hrad_dvd : natRadical (2 * N) ∣ 2 * N := by
    rw [natRadical_def]
    exact Nat.prod_primeFactors_dvd (2 * N)
  constructor
  · intro hv
    have h2N : (2 * N : ℕ) ≠ 0 := by omega
    have hmul : ((2 * N * ℓ : ℕ) : 𝓞 E) = ((2 * N : ℕ) : 𝓞 E) * (ℓ : 𝓞 E) := by push_cast; rfl
    rw [hmul] at hv
    rcases v.isPrime.mem_or_mem hv with h2Nv | hℓv
    · obtain ⟨p, hp_prime, hpdvd, hp_mem⟩ := exists_prime_dvd_and_mem_ideal v (2 * N) h2N h2Nv
      have hp_rad : p ∣ natRadical (2 * N) :=
        (prime_dvd_natRadical_iff hp_prime h2N).mpr hpdvd
      obtain ⟨c, hc⟩ := hp_rad
      have hcast : ((natRadical (2 * N) * ℓ : ℕ) : 𝓞 E) = (p : 𝓞 E) * ((c * ℓ : ℕ) : 𝓞 E) := by
        rw [hc]
        push_cast
        ring
      rw [hcast]
      exact v.asIdeal.mul_mem_right _ hp_mem
    · have hcast : ((natRadical (2 * N) * ℓ : ℕ) : 𝓞 E) =
          ((natRadical (2 * N) : ℕ) : 𝓞 E) * (ℓ : 𝓞 E) := by push_cast; rfl
      rw [hcast]
      exact v.asIdeal.mul_mem_left _ hℓv
  · intro hv
    obtain ⟨c, hc⟩ := hrad_dvd
    have hcast : ((2 * N * ℓ : ℕ) : 𝓞 E) =
        ((natRadical (2 * N) * ℓ : ℕ) : 𝓞 E) * (c : 𝓞 E) := by
      have hnat : 2 * N * ℓ = natRadical (2 * N) * ℓ * c := by
        calc 2 * N * ℓ = (natRadical (2 * N) * c) * ℓ := by rw [← hc]
          _ = natRadical (2 * N) * ℓ * c := by ring
      rw [hnat]
      push_cast
      rfl
    rw [hcast]
    exact v.asIdeal.mul_mem_right _ hv

/-- **Finiteness and Logarithmic Cardinality Transfer for Tiled GMA Depths**: whenever a tiled
GMA `T` over `ℤ_[ℓ]` satisfies `tiledGmaReducibilityLength ℤ_[ℓ] T ≤ 2 * len(plusSha)` and the
ambient `unramifiedOutsideTateShafarevich` group is finite, `T` has strictly finite reducibility
depth and satisfies both the multiplicative `ℓ ^ depth ≤ |Sha| ^ 2` and logarithmic
`log ℓ * depth ≤ 2 * log |Sha|` inequalities. -/
theorem tiledGma_reducibilityLength_finite_and_log_le_card
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    [Finite (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ)))]
    {r : ℕ} (T : TiledIdealAlgebra ℤ_[ℓ] r)
    (hbound : tiledGmaReducibilityLength ℤ_[ℓ] T ≤
      2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) :
    tiledGmaReducibilityLength ℤ_[ℓ] T < ⊤ ∧
      ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) ≤
        2 * ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) ∧
      ℓ ^ ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) ≤
        (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ)))) ^ 2 ∧
      Real.log (ℓ : ℝ) * (ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) : ℝ) ≤
        2 * Real.log (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) : ℝ) := by
  have hsha_ne_top : Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) ≠ ⊤ :=
    length_plusTateShafarevich_ne_top ℓ E hSℓ e
  have htwo_lt : 2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) < ⊤ := by
    rw [two_mul]
    exact ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hsha_ne_top, lt_top_iff_ne_top.mpr hsha_ne_top⟩
  have hT_lt : tiledGmaReducibilityLength ℤ_[ℓ] T < ⊤ := lt_of_le_of_lt hbound htwo_lt
  have htoNat_le : ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) ≤
      2 * ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) := by
    have h1 := ENat.toNat_le_toNat hbound htwo_lt.ne
    rwa [two_mul, ENat.toNat_add hsha_ne_top hsha_ne_top, ← two_mul] at h1
  have _ : Finite (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
    Finite.of_equiv _ (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).symm.toEquiv
  have _ : Finite (plusTateShafarevich ℓ E S hSℓ e) := Subtype.finite
  have hpow_sha : ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) ≤
      Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) :=
    (padicInt_pow_length_le_natCard ℓ _).trans
      ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
        (Nat.card_congr (tateShafarevichPadicModAddEquiv ℓ E S hSℓ (-(e : ℤ))).toEquiv))
  have hpow_T : ℓ ^ ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) ≤
      (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ)))) ^ 2 := by
    calc ℓ ^ ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T)
        ≤ ℓ ^ (2 * ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e))) :=
          Nat.pow_le_pow_right hℓ.out.pos htoNat_le
      _ = (ℓ ^ ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e))) ^ 2 := by
          rw [mul_comm, pow_mul]
      _ ≤ (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ)))) ^ 2 :=
          Nat.pow_le_pow_left hpow_sha 2
  have hlog_sha := log_mul_length_plusTateShafarevich_le_log_card ℓ E hSℓ e
  have hlog_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hℓ.out.one_lt.le)
  have hlog_T : Real.log (ℓ : ℝ) * (ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) : ℝ) ≤
      2 * Real.log (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) : ℝ) := by
    have hcast : (ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) : ℝ) ≤
        2 * (ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) : ℝ) := by
      exact_mod_cast htoNat_le
    calc Real.log (ℓ : ℝ) * (ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) : ℝ)
        ≤ Real.log (ℓ : ℝ) *
            (2 * (ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcast hlog_nn
      _ = 2 * (Real.log (ℓ : ℝ) *
            (ENat.toNat (Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) : ℝ)) := by ring
      _ ≤ 2 * Real.log (Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) : ℝ) :=
          by linarith
  exact ⟨hT_lt, htoNat_le, hpow_T, hlog_T⟩

private lemma primesAboveSet_eq_iwasawa_aux (E : Type*) [Field E] (ℓ : ℕ) :
    primesAboveSet E ℓ = PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ :=
  Set.ext fun _ ↦ by
    rw [mem_primesAboveSet_iff, PaperLib.NumberTheory.Iwasawa.mem_primesAboveSet_iff]

private def shaCarrierEquivIwasawa (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    ↥(unramifiedOutsideTateShafarevich ℓ E S hSℓ j) ≃+
      ↥(PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E S
        ((primesAboveSet_eq_iwasawa_aux E ℓ) ▸ hSℓ) j) := by
  let hSℓ' : PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ ⊆ S :=
    (primesAboveSet_eq_iwasawa_aux E ℓ) ▸ hSℓ
  have hM := (unramifiedOutsideMaximalField_def E S).trans
    (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMaximalField_def E S).symm
  let rF := subextResHom hM.le
  let rB := subextResHom hM.symm.le
  have hr : ∀ σ : Field.absoluteGaloisGroup E,
      rF (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk E S σ) =
        unramifiedOutsideMk E S σ := fun σ ↦ by
    rw [PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk_apply,
      subextResHom_restrictNormal hM.le (σ : Gal(AlgebraicClosure E/E)),
      ← unramifiedOutsideMk_apply]
  have hrb : ∀ σ : Field.absoluteGaloisGroup E,
      rB (unramifiedOutsideMk E S σ) =
        PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk E S σ := fun σ ↦ by
    rw [unramifiedOutsideMk_apply,
      subextResHom_restrictNormal hM.symm.le (σ : Gal(AlgebraicClosure E/E)),
      ← PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk_apply]
  let φG : PaperLib.NumberTheory.Iwasawa.unramifiedOutsideGaloisGroup E S ≃ₜ*
      unramifiedOutsideGaloisGroup E S :=
    { toFun := rF
      invFun := rB
      map_mul' := rF.map_mul
      continuous_toFun := rF.continuous
      continuous_invFun := rB.continuous
      left_inv := fun g ↦
        let ⟨σ, h⟩ := PaperLib.NumberTheory.Iwasawa.surjective_unramifiedOutsideMk E S g
        h ▸ (congrArg rB (hr σ)).trans (hrb σ)
      right_inv := fun g ↦
        let ⟨σ, h⟩ := surjective_unramifiedOutsideMk E S g
        h ▸ (congrArg rF (hrb σ)).trans (hr σ) }
  let φH : PaperLib.NumberTheory.Iwasawa.unramifiedOutsideGaloisGroup E S →ₜ*
      unramifiedOutsideGaloisGroup E S := φG
  let eC : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j ≃+
      PaperLib.NumberTheory.Iwasawa.DivisiblePadicTateTwist
        (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideCyclotomicChar ℓ E S hSℓ') j :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have heq : ∀ g x, eC (φH g • x) = g • eC x := fun g x ↦ by
    obtain ⟨σ, rfl⟩ := PaperLib.NumberTheory.Iwasawa.surjective_unramifiedOutsideMk E S g
    ext1
    change ((_ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val = ((_ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
    rw [show φH _ = unramifiedOutsideMk E S σ from hr σ, unramifiedOutsideCyclotomicChar_mk,
      PaperLib.NumberTheory.Iwasawa.unramifiedOutsideCyclotomicChar_mk]
  let eH1 := ContCohomology.explicitMap1Equiv _ _ _ _ φG eC continuous_of_discreteTopology
    continuous_of_discreteTopology heq
  have hval : ∀ c g, ((ContCohomology.cocyclesMap1 _ _ _ _ φH eC.toAddMonoidHom
      continuous_of_discreteTopology heq c).1 g).val = (c.1 (φH g)).val := fun c g ↦
    congrArg PaperLib.NumberTheory.Iwasawa.DivisiblePadicTateTwist.val
      (ContCohomology.cocyclesMap1_apply _ _ _ _ _ _ _ _ c g)
  have hloc : ∀ x, x ∈ unramifiedOutsideTateShafarevich ℓ E S hSℓ j ↔
      eH1 x ∈ PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E S hSℓ' j := by
    intro x
    induction x using QuotientAddGroup.induction_on with | _ c =>
    rw [mem_unramifiedOutsideTateShafarevich_iff,
      PaperLib.NumberTheory.Iwasawa.mem_unramifiedOutsideTateShafarevich_iff]
    refine forall_congr' fun v ↦ ?_
    rw [show eH1 (QuotientAddGroup.mk c) = QuotientAddGroup.mk (ContCohomology.cocyclesMap1 _ _ _ _
        φH eC.toAddMonoidHom continuous_of_discreteTopology heq c) from
        (ContCohomology.explicitMap1Equiv_apply _ _ _ _ φG eC _ _ heq _).trans
          (ContCohomology.explicitMap1_mk _ _ _ _ _ _ _ _ c),
      ContCohomology.explicitMap1_mk, ContCohomology.explicitMap1_mk,
      ContCohomology.H1pi_eq_zero_iff, ContCohomology.H1pi_eq_zero_iff,
      ContCohomology.mem_B1_iff, ContCohomology.mem_B1_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m.val⟩, fun h ↦ by
        have h1 := congrArg DivisiblePadicTateTwist.val (hm h)
        rw [ContCohomology.cocyclesMap1_apply] at h1
        ext1
        rw [ContCohomology.cocyclesMap1_apply]
        exact h1.trans ((congrArg (fun u ↦ (c.1 u).val) (hr _).symm).trans (hval c _).symm)⟩,
      fun ⟨m, hm⟩ ↦ ⟨⟨m.val⟩, fun h ↦ by
        have h1 := congrArg PaperLib.NumberTheory.Iwasawa.DivisiblePadicTateTwist.val (hm h)
        rw [ContCohomology.cocyclesMap1_apply] at h1
        ext1
        rw [ContCohomology.cocyclesMap1_apply]
        exact (h1.trans (hval c _)).trans (congrArg (fun u ↦ (c.1 u).val) (hr _))⟩⟩
  exact ⟨⟨fun x ↦ ⟨eH1 x.1, (hloc x.1).mp x.2⟩,
    fun y ↦ ⟨eH1.symm y.1, (hloc _).mpr (by rw [eH1.apply_symm_apply]; exact y.2)⟩,
    fun x ↦ Subtype.ext (eH1.symm_apply_apply x.1),
    fun y ↦ Subtype.ext (eH1.apply_symm_apply y.1)⟩,
    fun a b ↦ Subtype.ext (eH1.map_add a.1 b.1)⟩

private def iwasawaOutsideEnlargeEquiv (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ ⊆ S) {j : ℤ} (hj : j ≠ 0) :
    ↥(PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E
        (PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl j) ≃+
      ↥(PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E S hSℓ j) := by
  have hM : ∀ T : Set (HeightOneSpectrum (𝓞 E)),
      PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMaximalField E T = ramifiedMaxField E T :=
    fun T ↦ (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMaximalField_def E T).trans
      (ramifiedMaxField_def E T).symm
  have hSha : ∀ (T : Set (HeightOneSpectrum (𝓞 E)))
      (hT : PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ ⊆ T) (x),
      x ∈ PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E T hT j ↔
        ∀ v : T, ramifiedLocalRes
          (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideCyclotomicChar ℓ E T hT)
          (unramifiedOutsideChar_mk ℓ E T hT) j v.1 x = 0 := by
    intro T hT x
    rw [PaperLib.NumberTheory.Iwasawa.mem_unramifiedOutsideTateShafarevich_iff]
    refine forall_congr' fun v ↦ ?_
    induction x using QuotientAddGroup.induction_on with | _ c =>
    rw [show ramifiedLocalRes _ _ j v.1 (QuotientAddGroup.mk c) =
        ContCohomology.explicitMap1 _ _ _ _ _ _ _ _ _ from rfl,
      ContCohomology.explicitMap1_mk, ContCohomology.explicitMap1_mk]
    exact Iff.of_eq (congrArg (· = 0) (congrArg QuotientAddGroup.mk (Subtype.ext (funext fun _ ↦ by
      rw [ContCohomology.cocyclesMap1_apply, ContCohomology.cocyclesMap1_apply]
      exact PaperLib.NumberTheory.Iwasawa.DivisiblePadicTateTwist.ext
        (congrArg (fun g ↦ (c.1 g).val)
          (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideMk_apply E T _))))))
  exact outsideEnlargeEquiv ℓ E Set.Subset.rfl hSℓ hj (hM _) (hM S)
    (hSha _ Set.Subset.rfl) (hSha S hSℓ)

/-- **Minimal-$S_\ell$ Poitou–Tate $H^2$ Finiteness Transfer for Tiled GMA Reducibility Depths**:
for any odd prime `ℓ ≠ 2`, CM field `E`, regular twist `e ≥ 1`, and ANY enlarged place set
`S ⊇ primesAboveSet E ℓ`, finiteness of the minimal-$S_\ell$ Poitou–Tate group
`H²(G_{E, S_ℓ}, ℤ_ℓ(e + 1))` forces finiteness of the enlarged Shafarevich–Tate group with
identical cardinality, strict finiteness of `tiledGmaReducibilityLength ℤ_[ℓ] T`, and the
auxiliary-prime-independent logarithmic bound
`log ℓ * depth(T) ≤ 2 * log |Sha(S_ℓ, ℚ_ℓ/ℤ_ℓ(-e))|`. -/
theorem tiledGma_reducibilityLength_finite_and_log_le_minimal_card_of_h2
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) {e : ℕ} (he : 1 ≤ e)
    (hfin_h2 : Finite (ContCohomology.H2
      (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideGaloisGroup E
        (PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ))
      (PaperLib.NumberTheory.Iwasawa.PadicTateTwist
        (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideCyclotomicChar ℓ E
          (PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl)
        ((e : ℤ) + 1))))
    {r : ℕ} (T : TiledIdealAlgebra ℤ_[ℓ] r)
    (hbound : tiledGmaReducibilityLength ℤ_[ℓ] T ≤
      2 * Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e)) :
    Finite (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) ∧
      Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) =
        Nat.card (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E
          (PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl (-(e : ℤ))) ∧
      tiledGmaReducibilityLength ℤ_[ℓ] T < ⊤ ∧
      Real.log (ℓ : ℝ) * (ENat.toNat (tiledGmaReducibilityLength ℤ_[ℓ] T) : ℝ) ≤
        2 * Real.log (Nat.card
          (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E
            (PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl (-(e : ℤ))) : ℝ) := by
  have hsha_min : Finite (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E
      (PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl (-(e : ℤ))) := by
    have h1 := PaperLib.NumberTheory.Iwasawa.finite_unramifiedOutsideTateShafarevich_of_finite_h2
      hℓ2 (PaperLib.NumberTheory.Iwasawa.finite_primesAboveSet E hℓ.out.ne_zero) Set.Subset.rfl
      (i := (e : ℤ) + 1) (by omega) hfin_h2
    rwa [show (1 : ℤ) - ((e : ℤ) + 1) = -(e : ℤ) by ring] at h1
  let hSℓ' : PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ ⊆ S :=
    (primesAboveSet_eq_iwasawa_aux E ℓ) ▸ hSℓ
  let eAll := (iwasawaOutsideEnlargeEquiv ℓ E hSℓ' (by omega : (-(e : ℤ)) ≠ 0)).trans
    (shaCarrierEquivIwasawa ℓ E S hSℓ (-(e : ℤ))).symm
  have hfin_S : Finite (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) :=
    Finite.of_equiv _ eAll.toEquiv
  have hcard_eq : Nat.card (unramifiedOutsideTateShafarevich ℓ E S hSℓ (-(e : ℤ))) =
      Nat.card (PaperLib.NumberTheory.Iwasawa.unramifiedOutsideTateShafarevich ℓ E
        (PaperLib.NumberTheory.Iwasawa.primesAboveSet E ℓ) Set.Subset.rfl (-(e : ℤ))) :=
    (Nat.card_congr eAll.toEquiv).symm
  obtain ⟨hT_lt, _, _, hlog⟩ :=
    tiledGma_reducibilityLength_finite_and_log_le_card ℓ E hSℓ e T hbound
  rw [hcard_eq] at hlog
  exact ⟨hfin_S, hcard_eq, hT_lt, hlog⟩

end RadicalEnlargementTransfer

/-! ### 4. Multi-Prime Logarithmic Tiled GMA Depth Sums and Eigenpacket Aggregation -/

section MultiPrimeAndEigenpacketBounds

private lemma natCast_untop_eq {x : ℕ∞} (hx : x ≠ ⊤) :
    ((WithTop.untop x hx : ℕ) : ℕ∞) = x :=
  (congrFun ENat.some_eq_natCast (WithTop.untop x hx)).symm.trans (WithTop.coe_untop x hx)

private lemma untop_eq_toNat {x : ℕ∞} (hx : x ≠ ⊤) : WithTop.untop x hx = x.toNat := by
  have h1 : ((WithTop.untop x hx : ℕ) : ℕ∞) = x := natCast_untop_eq hx
  have h2 : (x.toNat : ℕ∞) = x := ENat.natCast_toNat hx
  exact_mod_cast h1.trans h2.symm

/-- **Multi-Prime Logarithmic Tiled GMA Depth Sum Bound**: across any finite prime set `L` where
each `p ∈ L` carries a tiled GMA `T p` over `ℤ_[p.1]` whose reducibility depth is bounded by
`2 * length_{ℤ_p}(plusSha)` under an explicit finiteness certificate `hfin` (`≠ ⊤`), the
logarithmic depth sum is bounded by `2 * ∑_{p ∈ L} log p * WithTop.untop (len(plusSha)) (hfin p)`.
-/
theorem sum_log_tiledGma_depth_le_two_mul_plusSha_sum
    (E : Type*) [Field E] [NumberField E] [IsCMField E] (N e : ℕ)
    (L : Finset Nat.Primes) (r : Nat.Primes → ℕ)
    (T : ∀ p : Nat.Primes, let _ : Fact p.1.Prime := ⟨p.2⟩; TiledIdealAlgebra ℤ_[p.1] (r p))
    (hfin : ∀ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      Module.length ℤ_[p.1]
        (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
          (primesAboveSet_le_mul_left E (2 * N) p.1) e) ≠ ⊤)
    (hbound : ∀ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      tiledGmaReducibilityLength ℤ_[p.1] (T p) ≤
        2 * Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
            (primesAboveSet_le_mul_left E (2 * N) p.1) e)) :
    (∑ p ∈ L,
        let _ : Fact p.1.Prime := ⟨p.2⟩
        Real.log (p.1 : ℝ) * (ENat.toNat (tiledGmaReducibilityLength ℤ_[p.1] (T p)) : ℝ)) ≤
      2 * ∑ p ∈ L.attach,
        let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
        Real.log (p.1.1 : ℝ) *
          ((WithTop.untop (Module.length ℤ_[p.1.1]
            (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N * p.1.1))
              (primesAboveSet_le_mul_left E (2 * N) p.1.1) e)) (hfin p.1 p.2) : ℕ) : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_attach L (fun p ↦
    let _ : Fact p.1.Prime := ⟨p.2⟩
    Real.log (p.1 : ℝ) * (ENat.toNat (tiledGmaReducibilityLength ℤ_[p.1] (T p)) : ℝ))]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have _ : Fact p.1.1.Prime := ⟨p.1.2⟩
  have hsha_ne : Module.length ℤ_[p.1.1]
      (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N * p.1.1))
        (primesAboveSet_le_mul_left E (2 * N) p.1.1) e) ≠ ⊤ := hfin p.1 p.2
  have htwo_ne : (2 * Module.length ℤ_[p.1.1]
      (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N * p.1.1))
        (primesAboveSet_le_mul_left E (2 * N) p.1.1) e)) ≠ ⊤ := by
    rw [two_mul]; exact (ENat.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hsha_ne, lt_top_iff_ne_top.mpr hsha_ne⟩).ne
  have htoNat : ENat.toNat (tiledGmaReducibilityLength ℤ_[p.1.1] (T p.1)) ≤
      2 * WithTop.untop (Module.length ℤ_[p.1.1]
        (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N * p.1.1))
          (primesAboveSet_le_mul_left E (2 * N) p.1.1) e)) hsha_ne := by
    rw [untop_eq_toNat hsha_ne]
    have h1 := ENat.toNat_le_toNat (hbound p.1 p.2) htwo_ne
    rwa [two_mul, ENat.toNat_add hsha_ne hsha_ne, ← two_mul] at h1
  have hlog_nn : 0 ≤ Real.log (p.1.1 : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.2.one_lt.le)
  have hcast : (ENat.toNat (tiledGmaReducibilityLength ℤ_[p.1.1] (T p.1)) : ℝ) ≤
      2 * ((WithTop.untop (Module.length ℤ_[p.1.1]
        (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N * p.1.1))
          (primesAboveSet_le_mul_left E (2 * N) p.1.1) e)) hsha_ne : ℕ) : ℝ) := by
    exact_mod_cast htoNat
  linarith [mul_le_mul_of_nonneg_left hcast hlog_nn]

/-- **Polynomial Hecke-Rank Reduction for Logarithmic Tiled GMA Depth Sums**: combines
`sum_log_tiledGma_depth_le_two_mul_plusSha_sum` with
`plusTateShafarevich_log_sum_le_of_polynomial_packets` (`EisensteinCongruenceRank`). Because
`hcong` bounds `Module.length ℤ_[p] (plusTateShafarevich ...)` directly in `ℕ∞`, infinite `Sha`
(`⊤`) can never satisfy `hcong`, and finiteness `≠ ⊤` follows automatically. -/
theorem sum_log_tiledGma_depth_le_of_polynomial_packets
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {N e C_W B r_pkt : ℕ} (he : 1 ≤ e)
    (K_f : Fin r_pkt → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ i : Fin r_pkt, FiniteDimensional ℚ (K_f i))
    (A : (i : Fin r_pkt) → ℕ → 𝓞 (K_f i))
    (hrank : (∑ i : Fin r_pkt, Module.finrank ℚ (K_f i)) ≤
      C_W * (Module.finrank ℚ E * natRadical (2 * N) * e) ^ B)
    (htemp : ∀ i : Fin r_pkt, IsTemperedU3HeckeEigenvalues N e (A i))
    {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁5 : 5 ≤ q₁) (hq₁₂ : q₁ < q₂)
    (hq₁N : ¬ (q₁ ∣ 2 * N)) (hq₂N : ¬ (q₂ ∣ 2 * N))
    (hsplit₁ : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q₁)
    (hsplit₂ : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q₂)
    (L : Finset Nat.Primes) (r_gma : Nat.Primes → ℕ)
    (T : ∀ p : Nat.Primes, let _ : Fact p.1.Prime := ⟨p.2⟩; TiledIdealAlgebra ℤ_[p.1] (r_gma p))
    (hbound : ∀ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      tiledGmaReducibilityLength ℤ_[p.1] (T p) ≤
        2 * Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
            (primesAboveSet_le_mul_left E (2 * N) p.1) e))
    (hcong : ∀ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      ∃ (𝔭 : (i : Fin r_pkt) → HeightOneSpectrum (𝓞 (K_f i)))
        (ζ : (i : Fin r_pkt) → (𝓞 (K_f i))ˣ) (m : Fin r_pkt → ℕ),
        Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
            (primesAboveSet_le_mul_left E (2 * N) p.1) e) ≤
          ((2 * ∑ i : Fin r_pkt, m i : ℕ) : ℕ∞) ∧
        ∀ i : Fin r_pkt, ((p.1 : 𝓞 (K_f i)) ∈ (𝔭 i).asIdeal) ∧
          (ζ i) ^ Module.finrank ℚ E = 1 ∧
          ∀ {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N * p.1) →
            (∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q) →
            eisensteinCongruenceElt e (A i) (ζ i) q ∈ (𝔭 i).asIdeal ^ m i) :
    (∑ p ∈ L,
        let _ : Fact p.1.Prime := ⟨p.2⟩
        Real.log (p.1 : ℝ) * (ENat.toNat (tiledGmaReducibilityLength ℤ_[p.1] (T p)) : ℝ)) ≤
      8 * (C_W : ℝ) * (Module.finrank ℚ E : ℝ) *
        ((Module.finrank ℚ E * natRadical (2 * N) * e : ℕ) : ℝ) ^ B *
        (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
  have hfin : ∀ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      Module.length ℤ_[p.1]
        (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
          (primesAboveSet_le_mul_left E (2 * N) p.1) e) ≠ ⊤ := fun p hp ↦ by
    obtain ⟨_, _, m, hle, _⟩ := hcong p hp
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * ∑ i : Fin r_pkt, m i)) hle
  have hcong_toNat : ∀ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      ∃ (𝔭 : (i : Fin r_pkt) → HeightOneSpectrum (𝓞 (K_f i)))
        (ζ : (i : Fin r_pkt) → (𝓞 (K_f i))ˣ) (m : Fin r_pkt → ℕ),
        ENat.toNat (Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
            (primesAboveSet_le_mul_left E (2 * N) p.1) e)) ≤ 2 * ∑ i : Fin r_pkt, m i ∧
        ∀ i : Fin r_pkt, ((p.1 : 𝓞 (K_f i)) ∈ (𝔭 i).asIdeal) ∧
          (ζ i) ^ Module.finrank ℚ E = 1 ∧
          ∀ {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N * p.1) →
            (∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q) →
            eisensteinCongruenceElt e (A i) (ζ i) q ∈ (𝔭 i).asIdeal ^ m i := fun p hp ↦ by
    obtain ⟨𝔭, ζ, m, hle, hi⟩ := hcong p hp
    refine ⟨𝔭, ζ, m, ?_, hi⟩
    rw [← ENat.natCast_toNat (hfin p hp)] at hle; exact_mod_cast hle
  have h1 := sum_log_tiledGma_depth_le_two_mul_plusSha_sum E N e L r_gma T hfin hbound
  have hrew :
      (∑ p ∈ L.attach,
          let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
          Real.log (p.1.1 : ℝ) *
            ((WithTop.untop (Module.length ℤ_[p.1.1]
              (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N * p.1.1))
                (primesAboveSet_le_mul_left E (2 * N) p.1.1) e)) (hfin p.1 p.2) : ℕ) : ℝ)) =
        ∑ p ∈ L,
          let _ : Fact p.1.Prime := ⟨p.2⟩
          Real.log (p.1 : ℝ) *
            (ENat.toNat (Module.length ℤ_[p.1]
              (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
                (primesAboveSet_le_mul_left E (2 * N) p.1) e)) : ℝ) := by
    rw [← Finset.sum_attach L (fun p ↦
      let _ : Fact p.1.Prime := ⟨p.2⟩
      Real.log (p.1 : ℝ) *
        (ENat.toNat (Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
            (primesAboveSet_le_mul_left E (2 * N) p.1) e)) : ℝ))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only; congr 1; exact_mod_cast untop_eq_toNat (hfin p.1 p.2)
  rw [hrew] at h1
  have h2 := plusTateShafarevich_log_sum_le_of_polynomial_packets E he K_f hKf A hrank htemp
    hq₁ hq₂ hq₁5 hq₁₂ hq₁N hq₂N hsplit₁ hsplit₂ L hcong_toNat
  linarith

/-- **Odd-Weight Two-Family Eigenpacket Aggregation with Plus-Sha Depth Bounds**: combines
`EigenpacketSupAgg.weighted_log_prime_sum_le_dim_mul_sup` with per-prime `ℕ∞`
`2 * plusSha` depth domination and explicit finiteness `hfin` (`≠ ⊤`) across two
bounded-cardinality eigenpacket families (`N₁, N₂ ≤ B_dim`), bounding both families' odd-weight
logarithmic congruence-depth sums by
`2 * B_dim * ∑_{j odd < r_hc} ∑_{p ∈ aggS j, p ∤ 2 N_lvl} log p * WithTop.untop (len(plusSha))`. -/
theorem sum_log_depth_eigenpacket_agg_le
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {N₁ N₂ B_dim N_lvl r_hc : ℕ} (hN₁ : N₁ ≤ B_dim) (hN₂ : N₂ ≤ B_dim)
    (w₁ : Fin N₁ → ℕ) (s₁ : Fin N₁ → Finset Nat.Primes) (d₁ : Fin N₁ → Nat.Primes → ℕ)
    (w₂ : Fin N₂ → ℕ) (s₂ : Fin N₂ → Finset Nat.Primes) (d₂ : Fin N₂ → Nat.Primes → ℕ)
    (hfin : ∀ j ∈ (Finset.Ico 1 r_hc).filter Odd,
      ∀ p ∈ (aggPrimeSupport w₁ s₁ w₂ s₂ j).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl)),
        let _ : Fact p.1.Prime := ⟨p.2⟩
        Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N_lvl * p.1))
            (primesAboveSet_le_mul_left E (2 * N_lvl) p.1) j) ≠ ⊤)
    (hdom₁ : ∀ (r : Fin N₁) (p : Nat.Primes),
      w₁ r ∈ (Finset.Ico 1 r_hc).filter Odd → p ∈ s₁ r → ¬ (p.1 ∣ 2 * N_lvl) →
      let _ : Fact p.1.Prime := ⟨p.2⟩
      (d₁ r p : ℕ∞) ≤ 2 * Module.length ℤ_[p.1]
        (plusTateShafarevich p.1 E (primesAboveSet E (2 * N_lvl * p.1))
          (primesAboveSet_le_mul_left E (2 * N_lvl) p.1) (w₁ r)))
    (hdom₂ : ∀ (r : Fin N₂) (p : Nat.Primes),
      w₂ r ∈ (Finset.Ico 1 r_hc).filter Odd → p ∈ s₂ r → ¬ (p.1 ∣ 2 * N_lvl) →
      let _ : Fact p.1.Prime := ⟨p.2⟩
      (d₂ r p : ℕ∞) ≤ 2 * Module.length ℤ_[p.1]
        (plusTateShafarevich p.1 E (primesAboveSet E (2 * N_lvl * p.1))
          (primesAboveSet_le_mul_left E (2 * N_lvl) p.1) (w₂ r))) :
    let aggS := aggPrimeSupport w₁ s₁ w₂ s₂
    ((∑ r : Fin N₁,
        if w₁ r ∈ (Finset.Ico 1 r_hc).filter Odd then
          ∑ p ∈ (s₁ r).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl)),
            Real.log (p.1 : ℝ) * (d₁ r p : ℝ)
        else 0) ≤
      2 * (B_dim : ℝ) *
        ∑ j ∈ ((Finset.Ico 1 r_hc).filter Odd).attach,
          ∑ p ∈ ((aggS j.1).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl))).attach,
            let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
            Real.log (p.1.1 : ℝ) *
              ((WithTop.untop (Module.length ℤ_[p.1.1]
                (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
                  (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1))
                (hfin j.1 j.2 p.1 p.2) : ℕ) : ℝ)) ∧
    ((∑ r : Fin N₂,
        if w₂ r ∈ (Finset.Ico 1 r_hc).filter Odd then
          ∑ p ∈ (s₂ r).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl)),
            Real.log (p.1 : ℝ) * (d₂ r p : ℝ)
        else 0) ≤
      2 * (B_dim : ℝ) *
        ∑ j ∈ ((Finset.Ico 1 r_hc).filter Odd).attach,
          ∑ p ∈ ((aggS j.1).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl))).attach,
            let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
            Real.log (p.1.1 : ℝ) *
              ((WithTop.untop (Module.length ℤ_[p.1.1]
                (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
                  (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1))
                (hfin j.1 j.2 p.1 p.2) : ℕ) : ℝ)) := by
  intro aggS
  obtain ⟨hagg₁, hagg₂, hatt⟩ :=
    weighted_log_prime_sum_le_dim_mul_sup (N_lvl := N_lvl) (r_hc := r_hc)
      hN₁ hN₂ w₁ s₁ d₁ w₂ s₂ d₂
  have hsup_le :
      (∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
          ∑ p ∈ (aggS j).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl)),
            Real.log (p.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j p : ℝ)) ≤
        2 * ∑ j ∈ ((Finset.Ico 1 r_hc).filter Odd).attach,
          ∑ p ∈ ((aggS j.1).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl))).attach,
            let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
            Real.log (p.1.1 : ℝ) *
              ((WithTop.untop (Module.length ℤ_[p.1.1]
                (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
                  (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1))
                (hfin j.1 j.2 p.1 p.2) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_attach ((Finset.Ico 1 r_hc).filter Odd)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_attach ((aggS j.1).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl)))]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have _ : Fact p.1.1.Prime := ⟨p.1.2⟩
    obtain ⟨hp_agg, hp_ndvd⟩ := Finset.mem_filter.mp p.2
    have hlog_nn : 0 ≤ Real.log (p.1.1 : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.2.one_lt.le)
    have hsha_ne : Module.length ℤ_[p.1.1]
        (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
          (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1) ≠ ⊤ := hfin j.1 j.2 p.1 p.2
    have hnat_le : aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j.1 p.1 ≤
        2 * WithTop.untop (Module.length ℤ_[p.1.1]
          (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
            (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1)) hsha_ne := by
      rcases hatt j.1 p.1 hp_agg with h0 | ⟨r, hrw, hrs, hrd⟩ | ⟨r, hrw, hrs, hrd⟩
      · change aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j.1 p.1 = 0 at h0; omega
      · change d₁ r p.1 = aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j.1 p.1 at hrd
        have hle_enat : (d₁ r p.1 : ℕ∞) ≤ 2 * Module.length ℤ_[p.1.1]
            (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
              (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) (w₁ r)) :=
          hdom₁ r p.1 (hrw.symm ▸ j.2) hrs hp_ndvd
        rw [hrw, hrd, ← natCast_untop_eq hsha_ne] at hle_enat; exact_mod_cast hle_enat
      · change d₂ r p.1 = aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j.1 p.1 at hrd
        have hle_enat : (d₂ r p.1 : ℕ∞) ≤ 2 * Module.length ℤ_[p.1.1]
            (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
              (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) (w₂ r)) :=
          hdom₂ r p.1 (hrw.symm ▸ j.2) hrs hp_ndvd
        rw [hrw, hrd, ← natCast_untop_eq hsha_ne] at hle_enat; exact_mod_cast hle_enat
    have hcast : (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j.1 p.1 : ℝ) ≤
        2 * ((WithTop.untop (Module.length ℤ_[p.1.1]
          (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
            (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1)) hsha_ne : ℕ) : ℝ) := by
      exact_mod_cast hnat_le
    linarith [mul_le_mul_of_nonneg_left hcast hlog_nn]
  have hB_nn : (0 : ℝ) ≤ (B_dim : ℝ) := Nat.cast_nonneg B_dim
  refine ⟨?_, ?_⟩
  · calc _ ≤ (B_dim : ℝ) * ∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
            ∑ p ∈ (aggS j).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl)),
              Real.log (p.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j p : ℝ) := hagg₁
      _ ≤ (B_dim : ℝ) * (2 * ∑ j ∈ ((Finset.Ico 1 r_hc).filter Odd).attach,
            ∑ p ∈ ((aggS j.1).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl))).attach,
              let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
              Real.log (p.1.1 : ℝ) *
                ((WithTop.untop (Module.length ℤ_[p.1.1]
                  (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
                    (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1))
                  (hfin j.1 j.2 p.1 p.2) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsup_le hB_nn
      _ = _ := by ring
  · calc _ ≤ (B_dim : ℝ) * ∑ j ∈ (Finset.Ico 1 r_hc).filter Odd,
            ∑ p ∈ (aggS j).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl)),
              Real.log (p.1 : ℝ) * (aggDepthSup w₁ s₁ d₁ w₂ s₂ d₂ j p : ℝ) := hagg₂
      _ ≤ (B_dim : ℝ) * (2 * ∑ j ∈ ((Finset.Ico 1 r_hc).filter Odd).attach,
            ∑ p ∈ ((aggS j.1).filter (fun q ↦ ¬ (q.1 ∣ 2 * N_lvl))).attach,
              let _ : Fact p.1.1.Prime := ⟨p.1.2⟩
              Real.log (p.1.1 : ℝ) *
                ((WithTop.untop (Module.length ℤ_[p.1.1]
                  (plusTateShafarevich p.1.1 E (primesAboveSet E (2 * N_lvl * p.1.1))
                    (primesAboveSet_le_mul_left E (2 * N_lvl) p.1.1) j.1))
                  (hfin j.1 j.2 p.1 p.2) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsup_le hB_nn
      _ = _ := by ring

end MultiPrimeAndEigenpacketBounds

/-! ### 5. Concrete `0`-Binder Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- **Closed `0`-Binder Ground Non-Vacuity Witness on `ℤ_[2]` and `CyclotomicField 4 ℚ`**. -/
private example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let T := mkTiledIdealAlgebra2 (Ideal.span {(2 : ℤ_[2])}) (Ideal.span {(4 : ℤ_[2])})
    let E := CyclotomicField 4 ℚ
    (tiledGma T).totalReducibilityIdeal = Ideal.span {(8 : ℤ_[2])} ∧
      tiledGmaReducibilityLength ℤ_[2] T = 3 ∧
      Module.length (ℤ_[2] ⧸ T.tile 0 1)
        (OffDiagQuot (tiledGma T) (T.tile 0 1) 0 1 →ₗ[ℤ_[2] ⧸ T.tile 0 1] (ℤ_[2] ⧸ T.tile 0 1)) =
        1 ∧
      Module.length (ℤ_[2] ⧸ T.tile 1 0)
        (OffDiagQuot (tiledGma T) (T.tile 1 0) 1 0 →ₗ[ℤ_[2] ⧸ T.tile 1 0] (ℤ_[2] ⧸ T.tile 1 0)) =
        2 ∧
      natRadical (2 * 4) = 2 ∧
      primesAboveSet E (2 * 4 * 5) = primesAboveSet E (natRadical (2 * 4) * 5) ∧
      IsRegularTwist 5 (CyclotomicField 5 ℚ) (-1) ∧
      eisensteinCongruenceElt 1 (trivialU3HeckeTrace 1) 1 13 ≠ 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := mkTiledIdealAlgebra2 (Ideal.span {(2 : ℤ_[2])}) (Ideal.span {(4 : ℤ_[2])})
  have h2_irr : Irreducible (2 : ℤ_[2]) := PadicInt.irreducible_p
  have h01_eq : T.tile 0 1 = Ideal.span {(2 : ℤ_[2]) ^ 1} := by
    change Ideal.span {(2 : ℤ_[2])} = Ideal.span {(2 : ℤ_[2]) ^ 1}; rw [pow_one]
  have h10_eq : T.tile 1 0 = Ideal.span {(2 : ℤ_[2]) ^ 2} := by
    change Ideal.span {(4 : ℤ_[2])} = Ideal.span {(2 : ℤ_[2]) ^ 2}; norm_num
  have h01_ne : T.tile 0 1 ≠ ⊥ := fun hbot ↦ pow_ne_zero 1 h2_irr.ne_zero
    ((Submodule.mem_bot ℤ_[2]).mp (hbot ▸ h01_eq ▸ Ideal.mem_span_singleton_self _))
  have h10_ne : T.tile 1 0 ≠ ⊥ := fun hbot ↦ pow_ne_zero 2 h2_irr.ne_zero
    ((Submodule.mem_bot ℤ_[2]).mp (hbot ▸ h10_eq ▸ Ideal.mem_span_singleton_self _))
  have hred8 : (tiledGma T).totalReducibilityIdeal = Ideal.span {(8 : ℤ_[2])} := by
    rw [mkTiledIdealAlgebra2_totalReducibilityIdeal, Ideal.span_singleton_mul_span_singleton]
    norm_num
  have hlen3 : tiledGmaReducibilityLength ℤ_[2] T = 3 :=
    (Submodule.quotEquivOfEq _ _ hred8).length_eq.trans padicInt_two_length_quotient_eight.1
  have hlen01 := ((tiledGma_fin2_offDiagQuot_and_dual_length T h01_ne zero_ne_one h01_ne).2.2).trans
    ((Submodule.quotEquivOfEq _ _ h01_eq).length_eq.trans
      (dvr_length_quotient_pow_uniformizer h2_irr 1))
  have hlen10 := ((tiledGma_fin2_offDiagQuot_and_dual_length T h10_ne one_ne_zero h10_ne).2.2).trans
    ((Submodule.quotEquivOfEq _ _ h10_eq).length_eq.trans
      (dvr_length_quotient_pow_uniformizer h2_irr 2))
  exact ⟨hred8, hlen3, hlen01, hlen10, natRadical_two_pow_succ 2,
    primesAboveSet_two_mul_eq_natRadical_mul (CyclotomicField 4 ℚ) (by omega) 5,
    isRegularTwist_three_and_five.2, cyclotomicField_four_cm_discr_and_prime_thirteen.2.2.2.2⟩

/-- **Closed `0`-Binder Sharpness Witness** on upper-triangular, full, and parabolic models. -/
private example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    tiledGmaReducibilityLength ℤ_[2] (upperTriangularTiledAlgebra ℤ_[2] 2) = ⊤ ∧
      tiledGmaReducibilityLength ℤ_[2] (fullTiledAlgebra ℤ_[2] 2) = 0 ∧
      Module.length ℤ_[2]
        (ℤ_[2] ⧸ hidaCongruenceIdeal ℤ_[2] (DualNumber ℤ_[2])
          (TrivSqZeroExt.fstHom ℤ_[2] ℤ_[2] ℤ_[2])) = ⊤ ∧
      (let hle : Ideal.span {(3 : ℤ) ^ 2} ≤ Ideal.span {(3 : ℤ)} :=
        Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self (3 : ℤ) (n := 2) (by norm_num));
        (tiledGma (parabolicTiledAlgebra3 hle)).reducibilityIdeal parabolicPartition21 <
          (tiledGma (parabolicTiledAlgebra3 hle)).totalReducibilityIdeal) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcan := tiledGmaReducibilityLength_canonical_models ℤ_[2] (le_rfl : (⊥ : Ideal ℤ_[2]) ≤ ⊥) 2
  have hbot_eq : Module.length ℤ_[2] (ℤ_[2] ⧸ (⊥ : Ideal ℤ_[2])) = ⊤ :=
    (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq.trans (dvr_length_self_eq_top ℤ_[2])
  refine ⟨hcan.2.2.2.1.trans hbot_eq, hcan.2.2.2.2 le_rfl,
    length_quot_hidaCongruenceIdeal_dualNumber_eq_top ℤ_[2], ?_⟩
  exact (parabolic3Int_strict_reducibility_lt (p := 3) (by norm_num)).2.1

end NonVacuityAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.TiledGmaSha
