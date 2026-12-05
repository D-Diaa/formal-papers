module

public import Mathlib.Algebra.Module.Lattice.Basic
public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nakayama

/-!
# DVR Lattices, Primitive Rescaling, and Pullback Filtrations for Ribet's Lemma

This module develops the discrete-valuation-ring (DVR) lattice and filtration theory underpinning
Ribet's construction of non-split Galois extensions and level-lowering arguments, proved
unconditionally under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Mathematical Overview

Let `R` be a DVR (`IsDiscreteValuationRing R`) with uniformizer `ϖ : R` (`Irreducible ϖ`) and
fraction field `K` (`IsFractionRing R K`), and let `V` be a `K`-module (`IsScalarTower R K V`).
1. **Full and `G`-stable lattices (`IsFullDvrLattice`, `GStableDvrLattice`)**: closed under `Kˣ`
   scaling, `(algebraMap R K ϖ) ^ m • L`, `(ϖ ^ n) • L`, sums `L₁ + L₂`, and finite-rank
   intersections `L₁ ⊓ L₂`, with denominator clearing `(ϖ ^ n) • L₁ ≤ L₂` (`exists_pow_smul_le`).
2. **Krull intersection, primitive rescaling, and Nakayama (`exists_primitive_rescale`,
   `reductionMap`, `eq_iff_surjective_reductionMap`)**: `(⨅ k, (ϖ ^ k) • L₂) = ⊥`
   (`iInf_pow_smul_eq_bot`), yielding `M' = u • M ≤ N` with `¬ (M' ≤ ϖ • N)` and nonzero
   `G`-equivariant `reductionMap ϖ hMN`, surjective iff `M' = N`.
3. **Pullback filtrations and `ϖ`-adic chains (`pullbackLattice`, `IsRibetChain`,
   `ribetsChain_add_pow_eq`, `ribetsChain_complete_intersection_pi`)**: `pullbackLattice L ϖ U`
   sits between `ϖ • L` and `L`, while Ribet chains satisfy `(ϖ ^ n) • L 0 ≤ L n` and
   `L (n + 2) + (ϖ ^ (n + 1)) • L 0 = L (n + 1)`, and over complete DVRs strictly descending
   chains on `Fin d → R` with `ϖ • L 0 < L 1` have nonzero proper intersection `⨅ n, L (n + 1)`.
4. **Concrete `p`-adic witnesses and sharpness**: explicit witnesses over `ℤ_[2]` and `ℤ_[3]`,
   plus sharpness counterexamples `sharpness_powSMulChain_iInf_eq_bot` and
   `sharpness_stabilizingChain_contains_smul`.

## References

* K. A. Ribet (1976), *A modular construction of unramified p-extensions of Q(mu_p)*,
  Invent. Math. 34, 151–162 (Section 2).
* K. A. Ribet (1990), *On modular representations of Gal(bar{Q}/Q) arising from modular forms*,
  Invent. Math. 100, 431–476.
* J.-P. Serre (1979), *Local Fields*, Graduate Texts in Mathematics 67, Springer.
-/

@[expose] public section

open IsLocalRing Submodule
open scoped Pointwise

namespace ModularityLifting.RibetLattice.DvrLattice

/-! ### 1. Full `R`-Lattices, Reduction Maps, and `G`-Stable Lattices -/

section FullLatticesBasic
variable {R : Type*} [CommRing R] (K : Type*) [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V]
/-- An `R`-submodule `L` of a `K`-vector space `V` is a full lattice if `L` is finitely generated
over `R` and its `K`-linear span equals `⊤`. -/
def IsFullDvrLattice (L : Submodule R V) : Prop := L.FG ∧ Submodule.span K (L : Set V) = ⊤

@[simp] theorem isFullDvrLattice_iff {L : Submodule R V} :
    IsFullDvrLattice K L ↔ L.FG ∧ Submodule.span K (L : Set V) = ⊤ := Iff.rfl

variable {K}
theorem IsFullDvrLattice.fg {L : Submodule R V} (hL : IsFullDvrLattice K L) : L.FG := hL.1

theorem IsFullDvrLattice.span_eq_top {L : Submodule R V} (hL : IsFullDvrLattice K L) :
    Submodule.span K (L : Set V) = ⊤ := hL.2

/-- Every full `R`-lattice is a finitely generated `R`-module. -/
theorem IsFullDvrLattice.finite {L : Submodule R V} (hL : IsFullDvrLattice K L) :
    Module.Finite R ↥L := Module.Finite.iff_fg.mpr hL.fg

/-- In a nontrivial `K`-vector space `V`, a full `R`-lattice is nonzero. -/
theorem IsFullDvrLattice.ne_bot [Nontrivial V] {L : Submodule R V}
    (hL : IsFullDvrLattice K L) : L ≠ ⊥ := by
  intro hbot
  have hsp := hL.span_eq_top
  rw [hbot] at hsp
  simp at hsp

/-- An `R`-submodule sitting between a full `R`-lattice and a finitely generated `R`-submodule
is itself a full `R`-lattice over a Noetherian base ring `R`. -/
theorem IsFullDvrLattice.of_le_of_le [IsNoetherianRing R]
    {L₁ L L₂ : Submodule R V} (hL₁ : IsFullDvrLattice K L₁) (hL₂ : L₂.FG)
    (h₁ : L₁ ≤ L) (h₂ : L ≤ L₂) : IsFullDvrLattice K L := by
  refine ⟨?_, ?_⟩
  · have _ : Module.Finite R ↥L₂ := Module.Finite.iff_fg.mpr hL₂
    have _ : IsNoetherian R ↥L := isNoetherian_of_le h₂
    exact Module.Finite.iff_fg.mp inferInstance
  · rw [eq_top_iff, ← hL₁.span_eq_top]
    exact Submodule.span_mono h₁
end FullLatticesBasic

section FullLatticesTower
variable {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
/-- Equivalence between `IsFullDvrLattice` and Mathlib's `Submodule.IsFullLattice` class. -/
theorem isFullDvrLattice_iff_isLattice [IsFractionRing R K] {L : Submodule R V} :
    IsFullDvrLattice K L ↔ L.IsFullLattice K :=
  ⟨fun ⟨hfg, hsp⟩ => { toIsLattice := .of_fg K hfg, span_eq_top := hsp },
   fun h => ⟨h.fg, h.span_eq_top⟩⟩

variable {K}
/-- Converts `IsFullDvrLattice K L` to `L.IsFullLattice K`. -/
theorem IsFullDvrLattice.toIsLattice [IsFractionRing R K]
    {L : Submodule R V} (hL : IsFullDvrLattice K L) :
    L.IsFullLattice K := (isFullDvrLattice_iff_isLattice K).mp hL

/-- Over a principal ideal domain `R` with fraction field `K`, every full `R`-lattice is free. -/
theorem IsFullDvrLattice.free [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K]
    {L : Submodule R V} (hL : IsFullDvrLattice K L) : Module.Free R ↥L := by
  have _ : L.IsFullLattice K := hL.toIsLattice
  exact Submodule.IsLattice.free K L

/-- Scaling a full `R`-lattice by a unit `u : Kˣ` yields a full `R`-lattice. -/
theorem IsFullDvrLattice.units_smul {L : Submodule R V} (hL : IsFullDvrLattice K L) (u : Kˣ) :
    IsFullDvrLattice K (u • L) := by
  refine ⟨hL.fg.map (DistribSMul.toLinearMap R V u), eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hv : (u⁻¹ : Kˣ) • v ∈ Submodule.span K (L : Set V) := hL.span_eq_top ▸ Submodule.mem_top
  have hle : ∀ w ∈ Submodule.span K (L : Set V),
      (u : Kˣ) • w ∈ Submodule.span K ((u • L : Submodule R V) : Set V) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ ihx ihy => rw [smul_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx =>
      rw [Units.smul_def, smul_comm, ← Units.smul_def]
      exact Submodule.smul_mem _ c ihx
  simpa using hle ((u⁻¹ : Kˣ) • v) hv

omit [Algebra R K] [IsScalarTower R K V] in
/-- The sum `L₁ + L₂` of two full `R`-lattices is a full `R`-lattice. -/
theorem IsFullDvrLattice.add {L₁ L₂ : Submodule R V}
    (hL₁ : IsFullDvrLattice K L₁) (hL₂ : IsFullDvrLattice K L₂) :
    IsFullDvrLattice K (L₁ + L₂) :=
  ⟨hL₁.fg.sup hL₂.fg,
   eq_top_iff.mpr (hL₁.span_eq_top ▸ Submodule.span_mono fun _ hx ↦ Submodule.mem_sup_left hx)⟩

/-- In a finite-dimensional `K`-vector space over the fraction field of a PID, the intersection
`L₁ ⊓ L₂` of two full `R`-lattices is a full `R`-lattice. -/
theorem IsFullDvrLattice.inf [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K]
    {L₁ L₂ : Submodule R V}
    (hL₁ : IsFullDvrLattice K L₁) (hL₂ : IsFullDvrLattice K L₂) :
    IsFullDvrLattice K (L₁ ⊓ L₂) := by
  have _ : L₁.IsFullLattice K := hL₁.toIsLattice
  have _ : L₂.IsFullLattice K := hL₂.toIsLattice
  exact (isFullDvrLattice_iff_isLattice K).mpr inferInstance
end FullLatticesTower

section UniformizerScaling
variable {R : Type*} [CommRing R] [IsDomain R] {V : Type*} [AddCommGroup V] [Module R V]
/-- A nonzero element of `R` maps to a unit in the fraction field `K`. -/
noncomputable def nonzeroToUnit (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {r : R} (hr : r ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap R K r) (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr))

@[simp] theorem coe_nonzeroToUnit (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {r : R} (hr : r ≠ 0) : ((nonzeroToUnit K hr : Kˣ) : K) = algebraMap R K r := rfl

/-- The unit in `Kˣ` attached to a uniformizer `ϖ` of `R`. -/
noncomputable def uniformizerUnit (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) : Kˣ := nonzeroToUnit K hϖ.ne_zero

@[simp] theorem coe_uniformizerUnit (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) : ((uniformizerUnit K hϖ : Kˣ) : K) = algebraMap R K ϖ := rfl

theorem coe_zpow_uniformizerUnit (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) (m : ℤ) :
    (((uniformizerUnit K hϖ ^ m : Kˣ) : K)) = (algebraMap R K ϖ) ^ m :=
  Units.val_zpow_eq_zpow_val (uniformizerUnit K hϖ) m

/-- Nonzero scalar multiplication from `R` on a `K`-vector space `V` is injective. -/
theorem smul_right_injective_of_ne_zero (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Module K V] [IsScalarTower R K V] {r : R} (hr : r ≠ 0) :
    Function.Injective (fun v : V => r • v) := fun _ _ h =>
  (MulAction.injective (nonzeroToUnit K hr))
    (by simpa only [Units.smul_def, coe_nonzeroToUnit, algebraMap_smul] using h)

/-- Cancellation of `(ϖ ^ k) • ·` on submodule inclusions inside `V`. -/
theorem le_iff_pow_smul_le_pow_smul (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Module K V] [IsScalarTower R K V] {ϖ : R} (hϖ : Irreducible ϖ) (k : ℕ)
    {M N : Submodule R V} : M ≤ N ↔ (ϖ ^ k) • M ≤ (ϖ ^ k) • N := by
  refine ⟨fun hMN => smul_mono_right (ϖ ^ k) hMN, fun h v hv => ?_⟩
  rcases (mem_smul_pointwise_iff_exists _ (ϖ ^ k) N).mp
    (h (smul_mem_pointwise_smul v (ϖ ^ k) M hv)) with ⟨w, hwN, hw_eq⟩
  exact (smul_right_injective_of_ne_zero K (V := V) (pow_ne_zero k hϖ.ne_zero) hw_eq) ▸ hwN

/-- Pointwise `ℕ`-power uniformizer action `(ϖ ^ n) • L` agrees with
`(uniformizerUnit K hϖ ^ (n : ℤ)) • L`. -/
theorem pow_smul_eq_uniformizerUnit_zpow_smul (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [Module K V] [IsScalarTower R K V] {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ)
    (L : Submodule R V) : (ϖ ^ n) • L = (uniformizerUnit K hϖ ^ (n : ℤ)) • L := by
  ext v
  simp only [mem_smul_pointwise_iff_exists, Units.smul_def, zpow_natCast,
    Units.val_pow_eq_pow_val, coe_uniformizerUnit, ← map_pow, algebraMap_smul]

section WithFractionTower
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Module K V] [IsScalarTower R K V]
/-- Pointwise `Kˣ`-action by `uniformizerUnit K hϖ ^ m` agrees with `(algebraMap R K ϖ) ^ m • L`. -/
theorem uniformizerUnit_zpow_smul_eq {ϖ : R} (hϖ : Irreducible ϖ) (m : ℤ) (L : Submodule R V) :
    (uniformizerUnit K hϖ ^ m) • L = ((algebraMap R K ϖ) ^ m) • L := by
  ext v
  simp only [mem_smul_pointwise_iff_exists, Units.smul_def, coe_zpow_uniformizerUnit]

/-- Scaling a full `R`-lattice by any `ℤ`-power `(algebraMap R K ϖ) ^ m` preserves fullness. -/
theorem IsFullDvrLattice.zpow_uniformizer_smul {ϖ : R} (hϖ : Irreducible ϖ)
    {L : Submodule R V} (hL : IsFullDvrLattice K L) (m : ℤ) :
    IsFullDvrLattice K (((algebraMap R K ϖ) ^ m) • L) := by
  rw [← uniformizerUnit_zpow_smul_eq hϖ m L]
  exact hL.units_smul (uniformizerUnit K hϖ ^ m)

/-- Scaling a full `R`-lattice by `(ϖ ^ n)` (`n : ℕ`) preserves fullness. -/
theorem IsFullDvrLattice.pow_uniformizer_smul {ϖ : R} (hϖ : Irreducible ϖ)
    {L : Submodule R V} (hL : IsFullDvrLattice K L) (n : ℕ) :
    IsFullDvrLattice K ((ϖ ^ n) • L) := by
  rw [pow_smul_eq_uniformizerUnit_zpow_smul K hϖ n L]
  exact hL.units_smul (uniformizerUnit K hϖ ^ (n : ℤ))

/-- Scaling a full `R`-lattice by `ϖ` preserves fullness. -/
theorem IsFullDvrLattice.uniformizer_smul {ϖ : R} (hϖ : Irreducible ϖ)
    {L : Submodule R V} (hL : IsFullDvrLattice K L) : IsFullDvrLattice K (ϖ • L) := by
  simpa only [pow_one] using hL.pow_uniformizer_smul hϖ 1
end WithFractionTower
end UniformizerScaling

section ReductionMap
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
/-- Inclusion `M ≤ N` carries `ϖ • ⊤` on `↥M` into `ϖ • ⊤` on `↥N`. -/
theorem map_inclusion_smul_top_le {M N : Submodule R V} (ϖ : R) (hMN : M ≤ N) :
    (ϖ • (⊤ : Submodule R ↥M)).map (Submodule.inclusion hMN) ≤ ϖ • (⊤ : Submodule R ↥N) := by
  rintro _ ⟨y, hy, rfl⟩
  rcases (mem_smul_pointwise_iff_exists y ϖ ⊤).mp hy with ⟨x, -, rfl⟩
  rw [map_smul]
  exact smul_mem_pointwise_smul (Submodule.inclusion hMN x) ϖ ⊤ trivial

/-- Canonical `R`-linear mod-`ϖ` reduction map `(↥M ⧸ (ϖ • ⊤)) →ₗ[R] (↥N ⧸ (ϖ • ⊤))` induced
by an inclusion `M ≤ N`. -/
def reductionMap {M N : Submodule R V} (ϖ : R) (hMN : M ≤ N) :
    (↥M ⧸ (ϖ • (⊤ : Submodule R ↥M))) →ₗ[R] (↥N ⧸ (ϖ • (⊤ : Submodule R ↥N))) :=
  Submodule.mapQ (ϖ • (⊤ : Submodule R ↥M)) (ϖ • (⊤ : Submodule R ↥N))
    (Submodule.inclusion hMN)
    (Submodule.map_le_iff_le_comap.mp (map_inclusion_smul_top_le ϖ hMN))

@[simp] theorem reductionMap_mk {M N : Submodule R V} (ϖ : R) (hMN : M ≤ N) (x : ↥M) :
    reductionMap ϖ hMN (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.inclusion hMN x) := rfl

/-- An element `y : ↥N` lies in `ϖ • (⊤ : Submodule R ↥N)` iff `(y : V) ∈ ϖ • N`. -/
@[scoped simp] theorem mem_smul_top_iff {N : Submodule R V} (ϖ : R) (y : ↥N) :
    y ∈ ϖ • (⊤ : Submodule R ↥N) ↔ (y : V) ∈ ϖ • N := by
  constructor
  · rintro ⟨z, -, rfl⟩
    exact smul_mem_pointwise_smul z.1 ϖ N z.2
  · rintro ⟨w, hw, hEq⟩
    exact ⟨⟨w, hw⟩, trivial, Subtype.ext hEq⟩

/-- The mod-`ϖ` reduction map `reductionMap ϖ hMN` is zero if and only if `M ≤ ϖ • N`. -/
theorem reductionMap_eq_zero_iff {M N : Submodule R V} (ϖ : R) (hMN : M ≤ N) :
    reductionMap ϖ hMN = 0 ↔ M ≤ ϖ • N := by
  constructor
  · intro h0 v hv
    have hq : reductionMap ϖ hMN (Submodule.Quotient.mk ⟨v, hv⟩) = 0 := by
      rw [h0, LinearMap.zero_apply]
    rw [reductionMap_mk, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff] at hq
    exact hq
  · intro hle
    ext ⟨v, hv⟩
    simp only [Submodule.mkQ_apply, LinearMap.coe_comp, Function.comp_apply, reductionMap_mk,
      LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
    exact hle hv

/-- The mod-`ϖ` reduction map `reductionMap ϖ hMN` is nonzero if and only if `¬ (M ≤ ϖ • N)`. -/
theorem reductionMap_ne_zero_iff {M N : Submodule R V} (ϖ : R) (hMN : M ≤ N) :
    reductionMap ϖ hMN ≠ 0 ↔ ¬ (M ≤ ϖ • N) := (reductionMap_eq_zero_iff ϖ hMN).not

/-- **Nakayama Homothety / Surjectivity Characterization**: over a DVR `R` with uniformizer `ϖ`,
for any finitely generated `R`-submodule `N` and `M ≤ N`, `M = N` if and only if the induced
mod-`ϖ` reduction map `reductionMap ϖ hMN` is surjective. -/
theorem eq_iff_surjective_reductionMap [IsDomain R] [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {M N : Submodule R V} (hN : N.FG) (hMN : M ≤ N) :
    M = N ↔ Function.Surjective (reductionMap ϖ hMN) := by
  constructor
  · intro hEq
    subst hEq
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · intro hsurj
    refine le_antisymm hMN ?_
    have hsup : N ≤ M ⊔ (maximalIdeal R) • N := by
      rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul]
      intro v hv
      obtain ⟨q, hq⟩ := hsurj (Submodule.Quotient.mk ⟨v, hv⟩)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [reductionMap_mk, Submodule.Quotient.eq] at hq
      have hsub : ((Submodule.inclusion hMN x - ⟨v, hv⟩ : ↥N) : V) ∈ ϖ • N :=
        (mem_smul_top_iff ϖ _).mp hq
      have hv_decomp : v = x.1 - (x.1 - v) := by abel
      rw [hv_decomp]
      exact sub_mem (mem_sup_left x.2) (mem_sup_right hsub)
    exact Submodule.le_of_le_smul_of_le_jacobson hN (ringJacobson_eq_maximalIdeal R).ge hsup

/-- When `M < N`, `¬ (M ≤ ϖ • N)`, and `N.FG` over a DVR `R`, the image of `reductionMap ϖ hMN`
is a nonzero proper submodule of `↥N ⧸ (ϖ • ⊤)`. -/
theorem range_reductionMap_nontrivial_proper_of_lt [IsDomain R] [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {M N : Submodule R V} (hN : N.FG)
    (hlt : M < N) (hnot : ¬ (M ≤ ϖ • N)) :
    ⊥ < LinearMap.range (reductionMap ϖ hlt.le) ∧
      LinearMap.range (reductionMap ϖ hlt.le) < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · rw [ne_eq, LinearMap.range_eq_bot]
    exact (reductionMap_ne_zero_iff ϖ hlt.le).mpr hnot
  · rw [ne_eq, LinearMap.range_eq_top]
    exact fun hsurj => hlt.ne ((eq_iff_surjective_reductionMap hϖ hN hlt.le).mpr hsurj)
end ReductionMap

section GStableLattices
variable (R K : Type*) [CommRing R] [Field K]
variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module K V] [Module R V]
/-- A full `R`-lattice inside `V` stable under a `K`-linear representation
`ρ : G →* (V →ₗ[K] V)`. -/
structure GStableDvrLattice (ρ : G →* (V →ₗ[K] V)) where
  /-- Underlying `R`-submodule of `V`. -/
  carrier : Submodule R V
  /-- Proof that `carrier` is a full `R`-lattice in `V`. -/
  isFull : IsFullDvrLattice K carrier
  /-- Invariance of `carrier` under the action of every `g : G`. -/
  stable : ∀ g : G, ∀ v ∈ carrier, ρ g v ∈ carrier

namespace GStableDvrLattice

variable {R K} {ρ : G →* (V →ₗ[K] V)}
@[ext] theorem ext {L₁ L₂ : GStableDvrLattice R K ρ} (h : L₁.carrier = L₂.carrier) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr

instance : SetLike (GStableDvrLattice R K ρ) V where
  coe L := L.carrier
  coe_injective _ _ h := ext (SetLike.coe_injective h)

@[simp] theorem mem_carrier {L : GStableDvrLattice R K ρ} {v : V} : v ∈ L.carrier ↔ v ∈ L := Iff.rfl

section WithTower
variable [Algebra R K] [IsScalarTower R K V]
/-- Restriction of `ρ g` to an `R`-linear endomorphism of `↥L.carrier`. -/
def restrict (L : GStableDvrLattice R K ρ) (g : G) : ↥L.carrier →ₗ[R] ↥L.carrier where
  toFun x := ⟨ρ g x.1, L.stable g x.1 x.2⟩
  map_add' x y := Subtype.ext (map_add (ρ g) x.1 y.1)
  map_smul' r x := Subtype.ext ((ρ g).map_smul_of_tower r x.1)

@[simp] theorem coe_restrict_apply (L : GStableDvrLattice R K ρ) (g : G) (x : ↥L.carrier) :
    ((L.restrict g x : ↥L.carrier) : V) = ρ g x.1 := rfl

/-- Residual `R`-linear endomorphism induced by `g : G` on `↥L.carrier ⧸ (ϖ • ⊤)`. -/
def residualEnd (L : GStableDvrLattice R K ρ) (ϖ : R) (g : G) :
    (↥L.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L.carrier))) →ₗ[R]
      (↥L.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L.carrier))) :=
  Submodule.mapQ (ϖ • (⊤ : Submodule R ↥L.carrier)) (ϖ • (⊤ : Submodule R ↥L.carrier))
    (L.restrict g) (by
      rw [← Submodule.map_le_iff_le_comap]
      rintro _ ⟨y, hy, rfl⟩
      rcases (mem_smul_pointwise_iff_exists y ϖ ⊤).mp hy with ⟨x, -, rfl⟩
      rw [map_smul]
      exact smul_mem_pointwise_smul (L.restrict g x) ϖ ⊤ trivial)

@[simp] theorem residualEnd_mk (L : GStableDvrLattice R K ρ) (ϖ : R) (g : G) (x : ↥L.carrier) :
    L.residualEnd ϖ g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (L.restrict g x) := rfl

/-- `G`-equivariance of `reductionMap ϖ hMN` between `G`-stable full `R`-lattices. -/
theorem reductionMap_equivariant {L₁ L₂ : GStableDvrLattice R K ρ} (ϖ : R)
    (h12 : L₁.carrier ≤ L₂.carrier) (g : G)
    (q : ↥L₁.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₁.carrier))) :
    reductionMap ϖ h12 (L₁.residualEnd ϖ g q) =
      L₂.residualEnd ϖ g (reductionMap ϖ h12 q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rfl

/-- Scaling a `G`-stable full `R`-lattice by `u : Kˣ` yields a `G`-stable full `R`-lattice. -/
def unitsSMul (L : GStableDvrLattice R K ρ) (u : Kˣ) : GStableDvrLattice R K ρ where
  carrier := u • L.carrier
  isFull := L.isFull.units_smul u
  stable g v hv := by
    rcases (mem_smul_pointwise_iff_exists v u L.carrier).mp hv with ⟨w, hw, rfl⟩
    have hmap : ρ g (u • w) = u • ρ g w := by
      rw [Units.smul_def, (ρ g).map_smul, ← Units.smul_def]
    rw [hmap]
    exact smul_mem_pointwise_smul (ρ g w) u L.carrier (L.stable g w hw)

@[simp] theorem carrier_unitsSMul (L : GStableDvrLattice R K ρ) (u : Kˣ) :
    (L.unitsSMul u).carrier = u • L.carrier := rfl

/-- Sum `L₁ + L₂` of two `G`-stable full `R`-lattices. -/
def add (L₁ L₂ : GStableDvrLattice R K ρ) : GStableDvrLattice R K ρ where
  carrier := L₁.carrier + L₂.carrier
  isFull := L₁.isFull.add L₂.isFull
  stable g v hv := by
    rw [Submodule.add_eq_sup] at hv ⊢
    rcases Submodule.mem_sup.mp hv with ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact add_mem (mem_sup_left (L₁.stable g x hx)) (mem_sup_right (L₂.stable g y hy))

omit [Algebra R K] [IsScalarTower R K V] in
@[simp] theorem carrier_add (L₁ L₂ : GStableDvrLattice R K ρ) :
    (L₁.add L₂).carrier = L₁.carrier + L₂.carrier := rfl

/-- Intersection `L₁ ⊓ L₂` of two `G`-stable full `R`-lattices (over a PID `R` in finite rank). -/
def inf [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K]
    (L₁ L₂ : GStableDvrLattice R K ρ) : GStableDvrLattice R K ρ where
  carrier := L₁.carrier ⊓ L₂.carrier
  isFull := L₁.isFull.inf L₂.isFull
  stable g v hv := ⟨L₁.stable g v hv.1, L₂.stable g v hv.2⟩

@[simp]
theorem carrier_inf [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K]
    (L₁ L₂ : GStableDvrLattice R K ρ) :
    (L₁.inf L₂).carrier = L₁.carrier ⊓ L₂.carrier := rfl

/-- Scaling a `G`-stable full `R`-lattice by `(algebraMap R K ϖ) ^ m` (`m : ℤ`). -/
noncomputable def zpowSMul [IsDomain R] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ)
    (L : GStableDvrLattice R K ρ) (m : ℤ) : GStableDvrLattice R K ρ where
  carrier := ((algebraMap R K ϖ) ^ m) • L.carrier
  isFull := L.isFull.zpow_uniformizer_smul hϖ m
  stable g v hv := by
    rw [← uniformizerUnit_zpow_smul_eq hϖ m L.carrier] at hv ⊢
    exact (L.unitsSMul (uniformizerUnit K hϖ ^ m)).stable g v hv

@[simp] theorem carrier_zpowSMul [IsDomain R] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ)
    (L : GStableDvrLattice R K ρ) (m : ℤ) :
    (L.zpowSMul hϖ m).carrier = ((algebraMap R K ϖ) ^ m) • L.carrier := rfl

/-- Scaling a `G`-stable full `R`-lattice by `ϖ ^ n` (`n : ℕ`). -/
def powSMul [IsDomain R] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ)
    (L : GStableDvrLattice R K ρ) (n : ℕ) : GStableDvrLattice R K ρ where
  carrier := (ϖ ^ n) • L.carrier
  isFull := L.isFull.pow_uniformizer_smul hϖ n
  stable g v hv := by
    rcases (mem_smul_pointwise_iff_exists v (ϖ ^ n) L.carrier).mp hv with ⟨w, hw, rfl⟩
    rw [(ρ g).map_smul_of_tower (ϖ ^ n) w]
    exact smul_mem_pointwise_smul (ρ g w) (ϖ ^ n) L.carrier (L.stable g w hw)

@[simp] theorem carrier_powSMul [IsDomain R] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ)
    (L : GStableDvrLattice R K ρ) (n : ℕ) :
    (L.powSMul hϖ n).carrier = (ϖ ^ n) • L.carrier := rfl
end WithTower
end GStableDvrLattice
end GStableLattices

/-! ### 2. Denominator Clearing, Krull Intersection, and Ribet's Primitive Rescaling -/

section PrimitiveRescaling
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
/-- For a single vector `v : V` and a spanning `R`-submodule `L₂` (`span K L₂ = ⊤`), some power
`(ϖ ^ n)` clears the denominator of `v` into `L₂`. -/
theorem exists_pow_smul_mem_of_span_eq_top {ϖ : R} (hϖ : Irreducible ϖ)
    {L₂ : Submodule R V} (hsp : Submodule.span K (L₂ : Set V) = ⊤) (v : V) :
    ∃ n : ℕ, (ϖ ^ n) • v ∈ L₂ := by
  have hv : v ∈ Submodule.span K (L₂ : Set V) := by
    rw [hsp]
    trivial
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hv
  · intro x hx
    refine ⟨0, ?_⟩
    simpa only [pow_zero, one_smul] using SetLike.mem_coe.mp hx
  · intro x y _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, ?_⟩
    rw [smul_add]
    apply add_mem
    · have h₁ : max n₁ n₂ = (max n₁ n₂ - n₁) + n₁ := (Nat.sub_add_cancel (le_max_left n₁ n₂)).symm
      rw [h₁, pow_add, mul_smul]
      exact L₂.smul_mem _ hn₁
    · have h₂ : max n₁ n₂ = (max n₁ n₂ - n₂) + n₂ := (Nat.sub_add_cancel (le_max_right n₁ n₂)).symm
      rw [h₂, pow_add, mul_smul]
      exact L₂.smul_mem _ hn₂
  · intro c x _ ⟨m, hm⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    obtain ⟨k, u, hbu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨k + m, ?_⟩
    have hbK : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hR : ϖ ^ (k + m) * a = a * ↑u⁻¹ * ϖ ^ m * b := by
      rw [hbu, pow_add]
      calc
        ϖ ^ k * ϖ ^ m * a = a * 1 * (ϖ ^ m * ϖ ^ k) := by ring
        _ = a * ((u : R) * ↑u⁻¹) * (ϖ ^ m * ϖ ^ k) := by rw [Units.mul_inv]
        _ = a * ↑u⁻¹ * ϖ ^ m * ((u : R) * ϖ ^ k) := by ring
    have hcalc : algebraMap R K (ϖ ^ (k + m)) * (algebraMap R K a / algebraMap R K b) =
        algebraMap R K (a * ↑u⁻¹) * algebraMap R K (ϖ ^ m) := by
      rw [← mul_div_assoc, div_eq_iff hbK, ← map_mul, ← map_mul, ← map_mul, hR]
    have hsmul : (ϖ ^ (k + m)) • ((algebraMap R K a / algebraMap R K b) • x) =
        (a * ↑u⁻¹) • ((ϖ ^ m) • x) := by
      rw [← algebraMap_smul K (ϖ ^ (k + m)), smul_smul, hcalc, ← smul_smul,
        algebraMap_smul, algebraMap_smul]
    rw [hsmul]
    exact L₂.smul_mem (a * ↑u⁻¹) hm

/-- **Denominator-Clearing Containment Lemma**: if `L₁` is finitely generated over `R` and `L₂`
spans `V` over `K` (in particular for any two full `R`-lattices), there exists `n : ℕ` such that
`(ϖ ^ n) • L₁ ≤ L₂`. -/
theorem exists_pow_smul_le {ϖ : R} (hϖ : Irreducible ϖ)
    {L₁ L₂ : Submodule R V} (hL₁ : L₁.FG) (hsp : Submodule.span K (L₂ : Set V) = ⊤) :
    ∃ n : ℕ, (ϖ ^ n) • L₁ ≤ L₂ := by
  classical
  rcases hL₁ with ⟨s, hs⟩
  choose f hf using fun v : V => exists_pow_smul_mem_of_span_eq_top hϖ hsp v
  refine ⟨s.sup f, ?_⟩
  have hle : L₁ ≤ L₂.comap (DistribSMul.toLinearMap R V (ϖ ^ s.sup f)) := by
    rw [← hs, Submodule.span_le]
    intro v hv
    have hsplit : s.sup f = (s.sup f - f v) + f v := (Nat.sub_add_cancel (Finset.le_sup hv)).symm
    simp only [SetLike.mem_coe, mem_comap, DistribSMul.toLinearMap_apply]
    rw [hsplit, pow_add, mul_smul]
    exact L₂.smul_mem _ (hf v)
  rintro w ⟨v, hv, rfl⟩
  exact hle hv

/-- Full-lattice specialization of `exists_pow_smul_le`. -/
theorem IsFullDvrLattice.exists_pow_smul_le {ϖ : R} (hϖ : Irreducible ϖ)
    {L₁ L₂ : Submodule R V} (hL₁ : IsFullDvrLattice K L₁) (hL₂ : IsFullDvrLattice K L₂) :
    ∃ n : ℕ, (ϖ ^ n) • L₁ ≤ L₂ := DvrLattice.exists_pow_smul_le hϖ hL₁.fg hL₂.span_eq_top

/-- **Krull Intersection for Finitely Generated DVR Submodules**: for any finitely generated
`R`-submodule `L` of `M` over a DVR `R` with uniformizer `ϖ`, `(⨅ k : ℕ, (ϖ ^ k) • L) = ⊥`. -/
theorem iInf_pow_smul_eq_bot {M : Type*} [AddCommGroup M] [Module R M]
    {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R M} (hL : L.FG) :
    (⨅ k : ℕ, (ϖ ^ k) • L) = ⊥ := by
  have _ : Module.Finite R ↥L := Module.Finite.iff_fg.mpr hL
  rw [eq_bot_iff]
  intro x hx
  have hx0 : x ∈ L := by simpa only [pow_zero, one_smul] using (Submodule.mem_iInf _).mp hx 0
  have hhaus : (⟨x, hx0⟩ : ↥L) = 0 := by
    apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal R) ↥L) ⟨x, hx0⟩
    intro k
    rw [SModEq.zero, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul]
    rcases (mem_smul_pointwise_iff_exists x (ϖ ^ k) L).mp ((Submodule.mem_iInf _).mp hx k) with
      ⟨y, hy, rfl⟩
    exact smul_mem_pointwise_smul (⟨y, hy⟩ : ↥L) (ϖ ^ k) ⊤ trivial
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val hhaus

/-- If `L₁ ≤ L₂` with `L₁ ≠ ⊥` and `L₂.FG` over a DVR `R`, there exists a unique maximal power
`k : ℕ` such that `L₁ ≤ (ϖ ^ k) • L₂`. -/
theorem exists_max_pow_smul_ge {M : Type*} [AddCommGroup M] [Module R M]
    {ϖ : R} (hϖ : Irreducible ϖ) {L₁ L₂ : Submodule R M}
    (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂.FG) (hle : L₁ ≤ L₂) :
    ∃ k : ℕ, L₁ ≤ (ϖ ^ k) • L₂ ∧ ¬ (L₁ ≤ (ϖ ^ (k + 1)) • L₂) ∧
      ∀ j : ℕ, L₁ ≤ (ϖ ^ j) • L₂ → j ≤ k := by
  classical
  have hex : ∃ m : ℕ, ¬ (L₁ ≤ (ϖ ^ m) • L₂) := by
    by_contra h_all
    have hall : ∀ m : ℕ, L₁ ≤ (ϖ ^ m) • L₂ := fun m => of_not_not (forall_not_of_not_exists h_all m)
    have hbot : L₁ ≤ ⨅ m : ℕ, (ϖ ^ m) • L₂ := le_iInf hall
    rw [iInf_pow_smul_eq_bot hϖ hL₂, le_bot_iff] at hbot
    exact hL₁ hbot
  let m₀ := Nat.find hex
  have hm₀_spec : ¬ (L₁ ≤ (ϖ ^ m₀) • L₂) := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 =>
    hm₀_spec (by simpa only [h0, pow_zero, one_smul] using hle)
  refine ⟨m₀ - 1, of_not_not (Nat.find_min hex (Nat.sub_lt hm₀_pos Nat.one_pos)),
    by rwa [Nat.sub_add_cancel hm₀_pos], ?_⟩
  intro j hj
  by_contra hnot
  have hlt : m₀ ≤ j := by omega
  have hpow : (ϖ ^ j) • L₂ ≤ (ϖ ^ m₀) • L₂ := by
    rw [(Nat.add_sub_of_le hlt).symm, pow_add, mul_smul]
    exact smul_mono_right (ϖ ^ m₀) (Submodule.smul_le_self_of_tower (ϖ ^ (j - m₀)) L₂)
  exact hm₀_spec (hj.trans hpow)

/-- **Ribet's Primitive Rescaling Lemma**: for any two full `R`-lattices `M, N` in a nontrivial
`K`-vector space `V`, there exists `m : ℤ` such that `M' = ((algebraMap R K ϖ) ^ m) • M` is a full
`R`-lattice satisfying `M' ≤ N`, `¬ (M' ≤ ϖ • N)`, and nonzero mod-`ϖ` reduction map. -/
theorem exists_primitive_rescale [Nontrivial V] {ϖ : R} (hϖ : Irreducible ϖ)
    {M N : Submodule R V} (hM : IsFullDvrLattice K M) (hN : IsFullDvrLattice K N) :
    ∃ (m : ℤ) (hMN : (((algebraMap R K ϖ) ^ m) • M) ≤ N),
      IsFullDvrLattice K (((algebraMap R K ϖ) ^ m) • M) ∧
        ¬ ((((algebraMap R K ϖ) ^ m) • M) ≤ ϖ • N) ∧
        reductionMap ϖ hMN ≠ 0 := by
  obtain ⟨n, hn⟩ := hM.exists_pow_smul_le hϖ hN
  have hMn_full : IsFullDvrLattice K ((ϖ ^ n) • M) := hM.pow_uniformizer_smul hϖ n
  obtain ⟨k, hk_le, hk_not, -⟩ := exists_max_pow_smul_ge hϖ hMn_full.ne_bot hN.fg hn
  let m : ℤ := (n : ℤ) - (k : ℤ)
  have hpow_eq : (ϖ ^ k) • (((algebraMap R K ϖ) ^ m) • M) = (ϖ ^ n) • M := by
    rw [pow_smul_eq_uniformizerUnit_zpow_smul K hϖ k,
      pow_smul_eq_uniformizerUnit_zpow_smul K hϖ n,
      ← uniformizerUnit_zpow_smul_eq hϖ m M, ← mul_smul, ← zpow_add]
    have hexp : (k : ℤ) + m = (n : ℤ) := by omega
    rw [hexp]
  have hMN : (((algebraMap R K ϖ) ^ m) • M) ≤ N := by
    rw [le_iff_pow_smul_le_pow_smul K hϖ k, hpow_eq]
    exact hk_le
  have hnot : ¬ ((((algebraMap R K ϖ) ^ m) • M) ≤ ϖ • N) := fun hbad => by
    rw [le_iff_pow_smul_le_pow_smul K hϖ k, hpow_eq, ← mul_smul, ← pow_succ] at hbad
    exact hk_not hbad
  exact ⟨m, hMN, hM.zpow_uniformizer_smul hϖ m, hnot, (reductionMap_ne_zero_iff ϖ hMN).mpr hnot⟩

/-- **`G`-Equivariant Primitive Rescaling Lemma**: for any two `G`-stable full `R`-lattices `M, N`
in a nontrivial `V`, there exists `u : Kˣ` such that `M' = M.unitsSMul u` satisfies
`M'.carrier ≤ N.carrier`, `¬ (M'.carrier ≤ ϖ • N.carrier)`, and the `G`-equivariant reduction map
`reductionMap ϖ hMN` is nonzero. -/
theorem GStableDvrLattice.exists_primitive_rescale [Nontrivial V] {ρ : G →* (V →ₗ[K] V)}
    {ϖ : R} (hϖ : Irreducible ϖ) (M N : GStableDvrLattice R K ρ) :
    ∃ (u : Kˣ) (hMN : (M.unitsSMul u).carrier ≤ N.carrier),
      ¬ ((M.unitsSMul u).carrier ≤ ϖ • N.carrier) ∧
        reductionMap ϖ hMN ≠ 0 ∧
        ∀ g q, reductionMap ϖ hMN ((M.unitsSMul u).residualEnd ϖ g q) =
          N.residualEnd ϖ g (reductionMap ϖ hMN q) := by
  obtain ⟨m, hMN_raw, -, hnot_raw, -⟩ :=
    DvrLattice.exists_primitive_rescale hϖ M.isFull N.isFull
  let u : Kˣ := uniformizerUnit K hϖ ^ m
  have hu_eq : (M.unitsSMul u).carrier = (((algebraMap R K ϖ) ^ m) • M.carrier) :=
    uniformizerUnit_zpow_smul_eq hϖ m M.carrier
  have hMN : (M.unitsSMul u).carrier ≤ N.carrier := hu_eq ▸ hMN_raw
  have hnot : ¬ ((M.unitsSMul u).carrier ≤ ϖ • N.carrier) := hu_eq ▸ hnot_raw
  refine ⟨u, hMN, hnot, (reductionMap_ne_zero_iff ϖ hMN).mpr hnot, fun g q => ?_⟩
  exact GStableDvrLattice.reductionMap_equivariant ϖ hMN g q
end PrimitiveRescaling

/-! ### 3. Pullback Filtrations, Ribet's Chain Identity, and `ϖ`-Adic Intersection -/

section PullbackFiltration
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
/-- Preimage sublattice in `V` associated to an `R`-submodule `U` of the mod-`ϖ` quotient
`↥L ⧸ (ϖ • ⊤)`, satisfying `ϖ • L ≤ pullbackLattice L ϖ U ≤ L`. -/
def pullbackLattice (L : Submodule R V) (ϖ : R)
    (U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))) : Submodule R V :=
  (U.comap (Submodule.mkQ (ϖ • (⊤ : Submodule R ↥L)))).map L.subtype

@[simp] theorem mem_pullbackLattice {L : Submodule R V} {ϖ : R}
    {U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))} {v : V} :
    v ∈ pullbackLattice L ϖ U ↔
      ∃ hv : v ∈ L, (Submodule.Quotient.mk ⟨v, hv⟩ : ↥L ⧸ (ϖ • (⊤ : Submodule R ↥L))) ∈ U := by
  constructor
  · rintro ⟨⟨w, hw⟩, hU, rfl⟩
    exact ⟨hw, hU⟩
  · rintro ⟨hv, hU⟩
    exact ⟨⟨v, hv⟩, hU, rfl⟩

theorem pullbackLattice_le (L : Submodule R V) (ϖ : R)
    (U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))) :
    pullbackLattice L ϖ U ≤ L :=
  L.map_subtype_le (U.comap (Submodule.mkQ (ϖ • (⊤ : Submodule R ↥L))))

theorem smul_le_pullbackLattice (L : Submodule R V) (ϖ : R)
    (U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))) :
    ϖ • L ≤ pullbackLattice L ϖ U := by
  rintro w hw
  rcases (mem_smul_pointwise_iff_exists w ϖ L).mp hw with ⟨v, hv, rfl⟩
  rw [mem_pullbackLattice]
  refine ⟨L.smul_mem ϖ hv, ?_⟩
  have hmk : (Submodule.Quotient.mk ⟨ϖ • v, L.smul_mem ϖ hv⟩ :
      ↥L ⧸ (ϖ • (⊤ : Submodule R ↥L))) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
    exact smul_mem_pointwise_smul v ϖ L hv
  rw [hmk]
  exact U.zero_mem

@[simp] theorem pullbackLattice_bot (L : Submodule R V) (ϖ : R) :
    pullbackLattice L ϖ ⊥ = ϖ • L := by
  refine le_antisymm ?_ (smul_le_pullbackLattice L ϖ ⊥)
  intro v hv
  rcases mem_pullbackLattice.mp hv with ⟨hvL, h0⟩
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff] at h0
  exact h0

@[simp] theorem pullbackLattice_top (L : Submodule R V) (ϖ : R) :
    pullbackLattice L ϖ ⊤ = L :=
  le_antisymm (pullbackLattice_le L ϖ ⊤) fun _ hv => mem_pullbackLattice.mpr ⟨hv, trivial⟩

theorem pullbackLattice_le_iff {L : Submodule R V} {ϖ : R}
    {U₁ U₂ : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))} :
    pullbackLattice L ϖ U₁ ≤ pullbackLattice L ϖ U₂ ↔ U₁ ≤ U₂ := by
  constructor
  · intro hle q hq
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases mem_pullbackLattice.mp (hle (mem_pullbackLattice.mpr ⟨hv, hq⟩)) with ⟨_, hq₂⟩
    exact hq₂
  · intro hU v hv
    rcases mem_pullbackLattice.mp hv with ⟨hvL, hq₁⟩
    exact mem_pullbackLattice.mpr ⟨hvL, hU hq₁⟩

theorem smul_lt_pullbackLattice_iff {L : Submodule R V} {ϖ : R}
    {U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))} :
    ϖ • L < pullbackLattice L ϖ U ↔ U ≠ ⊥ := by
  rw [← pullbackLattice_bot L ϖ, lt_iff_le_not_ge, pullbackLattice_le_iff, pullbackLattice_le_iff]
  simp only [bot_le, true_and, le_bot_iff]

theorem pullbackLattice_lt_self_iff {L : Submodule R V} {ϖ : R}
    {U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))} :
    pullbackLattice L ϖ U < L ↔ U ≠ ⊤ := by
  rw [lt_iff_le_not_ge]
  refine ⟨fun ⟨_, hnot⟩ htop => hnot ?_, fun hne => ⟨pullbackLattice_le L ϖ U, fun hge => hne ?_⟩⟩
  · subst htop
    rw [pullbackLattice_top]
  · rw [eq_top_iff, ← pullbackLattice_le_iff (L := L) (ϖ := ϖ), pullbackLattice_top]
    exact hge

@[simp] theorem range_reductionMap_pullbackLattice (L : Submodule R V) (ϖ : R)
    (U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))) :
    LinearMap.range (reductionMap ϖ (pullbackLattice_le L ϖ U)) = U := by
  ext q
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    rw [reductionMap_mk] at hp
    rcases mem_pullbackLattice.mp hw with ⟨hwL, hwU⟩
    have hEq : (Submodule.Quotient.mk ⟨w, hwL⟩ : ↥L ⧸ (ϖ • (⊤ : Submodule R ↥L))) =
        Submodule.Quotient.mk ⟨v, hv⟩ := hp
    exact hEq ▸ hwU
  · exact fun hU => ⟨Submodule.Quotient.mk ⟨v, mem_pullbackLattice.mpr ⟨hv, hU⟩⟩, rfl⟩
section DvrPullback
variable [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] [Module K V] [IsScalarTower R K V]
/-- Over a DVR `R`, `pullbackLattice L ϖ U` of a full `R`-lattice `L` is again a full lattice. -/
theorem IsFullDvrLattice.pullbackLattice {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R V}
    (hL : IsFullDvrLattice K L) (U : Submodule R (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L)))) :
    IsFullDvrLattice K (DvrLattice.pullbackLattice L ϖ U) :=
  IsFullDvrLattice.of_le_of_le (hL.uniformizer_smul hϖ) hL.fg
    (smul_le_pullbackLattice L ϖ U) (pullbackLattice_le L ϖ U)

/-- Bundled `G`-stable pullback lattice for a `G`-invariant subspace `U` of `L ⧸ (ϖ • L)`. -/
def GStableDvrLattice.pullback {G : Type*} [Monoid G] {ρ : G →* (V →ₗ[K] V)} {ϖ : R}
    (hϖ : Irreducible ϖ) (L : GStableDvrLattice R K ρ)
    (U : Submodule R (↥L.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L.carrier))))
    (hU : ∀ g : G, ∀ q ∈ U, L.residualEnd ϖ g q ∈ U) : GStableDvrLattice R K ρ where
  carrier := DvrLattice.pullbackLattice L.carrier ϖ U
  isFull := L.isFull.pullbackLattice hϖ U
  stable g v hv := by
    rcases mem_pullbackLattice.mp hv with ⟨hvL, hqU⟩
    refine mem_pullbackLattice.mpr ⟨L.stable g v hvL, ?_⟩
    have hmem := hU g (Submodule.Quotient.mk ⟨v, hvL⟩) hqU
    rwa [GStableDvrLattice.residualEnd_mk] at hmem

@[simp] theorem GStableDvrLattice.carrier_pullback {G : Type*} [Monoid G] {ρ : G →* (V →ₗ[K] V)}
    {ϖ : R} (hϖ : Irreducible ϖ) (L : GStableDvrLattice R K ρ)
    (U : Submodule R (↥L.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L.carrier))))
    (hU : ∀ g : G, ∀ q ∈ U, L.residualEnd ϖ g q ∈ U) :
    (L.pullback hϖ U hU).carrier = DvrLattice.pullbackLattice L.carrier ϖ U := rfl
end DvrPullback
end PullbackFiltration

section RibetChainAlgebra
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
/-- Predicate for a descending chain `L : ℕ → Submodule R V` satisfying Ribet's sandwich and
two-step exactness relations `ϖ • L n ≤ L (n + 1) ≤ L n` and `L (n + 2) + ϖ • L n = L (n + 1)`. -/
def IsRibetChain (ϖ : R) (L : ℕ → Submodule R V) : Prop :=
  (∀ n : ℕ, ϖ • L n ≤ L (n + 1) ∧ L (n + 1) ≤ L n) ∧
    ∀ n : ℕ, L (n + 2) + ϖ • L n = L (n + 1)

@[simp] theorem isRibetChain_iff {ϖ : R} {L : ℕ → Submodule R V} :
    IsRibetChain ϖ L ↔
      (∀ n : ℕ, ϖ • L n ≤ L (n + 1) ∧ L (n + 1) ≤ L n) ∧
        ∀ n : ℕ, L (n + 2) + ϖ • L n = L (n + 1) := Iff.rfl

/-- **Ribet Chain Containment `(a)`**: if `∀ n, ϖ • L n ≤ L (n + 1) ∧ L (n + 1) ≤ L n`, then
`(ϖ ^ n) • L 0 ≤ L n` for all `n : ℕ`. -/
theorem ribetsChain_pow_smul_le {ϖ : R} {L : ℕ → Submodule R V}
    (hstep : ∀ n : ℕ, ϖ • L n ≤ L (n + 1) ∧ L (n + 1) ≤ L n) :
    ∀ n : ℕ, (ϖ ^ n) • L 0 ≤ L n := by
  intro n
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact (smul_mono_right ϖ ih).trans (hstep n).1

/-- **Ribet's Inductive Algebraic Identity `(b)`**: if `L : ℕ → Submodule R V` satisfies
`∀ n, ϖ • L n ≤ L (n + 1) ∧ L (n + 1) ≤ L n` and `∀ n, L (n + 2) + ϖ • L n = L (n + 1)`, then
`∀ n, L (n + 2) + (ϖ ^ (n + 1)) • L 0 = L (n + 1)`. -/
theorem ribetsChain_add_pow_eq {ϖ : R} {L : ℕ → Submodule R V}
    (hstep : ∀ n : ℕ, ϖ • L n ≤ L (n + 1) ∧ L (n + 1) ≤ L n)
    (hadd : ∀ n : ℕ, L (n + 2) + ϖ • L n = L (n + 1)) :
    ∀ n : ℕ, L (n + 2) + (ϖ ^ (n + 1)) • L 0 = L (n + 1) := by
  intro n
  induction n with
  | zero =>
    rw [pow_one]
    exact hadd 0
  | succ n ih =>
    have hsmul : ϖ • L (n + 1) = ϖ • L (n + 2) + (ϖ ^ (n + 2)) • L 0 := by
      rw [← ih, smul_add, ← mul_smul, ← pow_succ']
    have habsorb : L (n + 3) + ϖ • L (n + 2) = L (n + 3) := by
      rw [Submodule.add_eq_sup, sup_eq_left]
      exact (hstep (n + 2)).1
    calc
      L (n + 3) + (ϖ ^ (n + 2)) • L 0
          = (L (n + 3) + ϖ • L (n + 2)) + (ϖ ^ (n + 2)) • L 0 := by rw [habsorb]
      _ = L (n + 3) + (ϖ • L (n + 2) + (ϖ ^ (n + 2)) • L 0) := by rw [add_assoc]
      _ = L (n + 3) + ϖ • L (n + 1) := by rw [hsmul]
      _ = L (n + 2) := hadd (n + 1)

theorem IsRibetChain.pow_smul_le {ϖ : R} {L : ℕ → Submodule R V} (hL : IsRibetChain ϖ L) :
    ∀ n : ℕ, (ϖ ^ n) • L 0 ≤ L n := ribetsChain_pow_smul_le hL.1

theorem IsRibetChain.add_pow_eq {ϖ : R} {L : ℕ → Submodule R V} (hL : IsRibetChain ϖ L) :
    ∀ n : ℕ, L (n + 2) + (ϖ ^ (n + 1)) • L 0 = L (n + 1) := ribetsChain_add_pow_eq hL.1 hL.2

/-- For a Ribet chain `L`, strict descent `∀ n, L (n + 1) < L n` is equivalent to
`∀ n, ¬ ((ϖ ^ n) • L 0 ≤ L (n + 1))`. -/
theorem IsRibetChain.strictAnti_iff_forall_not_pow_smul_le {ϖ : R} {L : ℕ → Submodule R V}
    (hL : IsRibetChain ϖ L) :
    (∀ n : ℕ, L (n + 1) < L n) ↔ ∀ n : ℕ, ¬ ((ϖ ^ n) • L 0 ≤ L (n + 1)) := by
  constructor
  · intro hlt n hbad
    cases n with
    | zero =>
      rw [pow_zero, one_smul] at hbad
      exact (hlt 0).ne (le_antisymm (hL.1 0).2 hbad)
    | succ n =>
      have hEq : L (n + 1) = L (n + 2) := by
        rw [← hL.add_pow_eq n, Submodule.add_eq_sup, sup_eq_left]
        exact hbad
      exact (hlt (n + 1)).ne hEq.symm
  · intro hnot n
    exact lt_of_le_of_ne (hL.1 n).2 fun hEq => hnot n (hEq ▸ hL.pow_smul_le n)

/-- A strictly descending Ribet chain never contains `(ϖ ^ m) • L 0` inside `⨅ n, L (n + 1)`. -/
theorem IsRibetChain.not_exists_pow_smul_le_iInf {ϖ : R} {L : ℕ → Submodule R V}
    (hL : IsRibetChain ϖ L) (hlt : ∀ n : ℕ, L (n + 1) < L n) :
    ¬ ∃ m : ℕ, (ϖ ^ m) • L 0 ≤ ⨅ n : ℕ, L (n + 1) := by
  rintro ⟨m, hm⟩
  have hpow : (ϖ ^ (m + 1)) • L 0 ≤ (ϖ ^ m) • L 0 := by
    rw [pow_succ, mul_smul]
    exact smul_mono_right (ϖ ^ m) (Submodule.smul_le_self_of_tower ϖ (L 0))
  exact (hL.strictAnti_iff_forall_not_pow_smul_le.mp hlt) (m + 1)
    (hpow.trans (hm.trans (iInf_le (fun n : ℕ => L (n + 1)) (m + 1))))
end RibetChainAlgebra

section AdicIntersection
/-- Scalar power series `∑_{k ≥ 0} ϖ ^ k * a (m + k)` in an `(maximalIdeal R)`-adically complete
local ring `R` satisfies the one-step shift identity `C m = a m + ϖ * C (m + 1)`. -/
private theorem exists_adic_shift_limits {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] {ϖ : R} (hϖ_mem : ϖ ∈ maximalIdeal R) (a : ℕ → R) :
    ∃ C : ℕ → R, ∀ m : ℕ, C m = a m + ϖ * C (m + 1) := by
  let I : Ideal R := maximalIdeal R
  let f : ℕ → ℕ → R := fun m N => ∑ k ∈ Finset.range N, ϖ ^ k * a (m + k)
  have hf_cauchy : ∀ m : ℕ, ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ →
      f m N₁ ≡ f m N₂ [SMOD (I ^ N₁ • (⊤ : Submodule R R))] := by
    intro m N₁ N₂ hle
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    dsimp only [f]
    rw [(Nat.add_sub_of_le hle).symm, Finset.sum_range_add, sub_add_cancel_left, neg_mem_iff]
    refine Submodule.sum_mem (I ^ N₁) fun k _ => ?_
    rw [pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ (I ^ N₁) (Ideal.pow_mem_pow hϖ_mem N₁)
  choose C hC using fun m : ℕ => IsPrecomplete.prec (I := I) (M := R) inferInstance (hf_cauchy m)
  refine ⟨C, fun m => ?_⟩
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro N
  have hstep_sum : f m (N + 1) = a m + ϖ * f (m + 1) N := by
    dsimp only [f]
    rw [Finset.sum_range_succ', pow_zero, one_mul, add_zero, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', mul_assoc]
    have hidx : m + (k + 1) = m + 1 + k := by omega
    rw [hidx]
  have h1 : f m (N + 1) ≡ C m [SMOD (I ^ N • (⊤ : Submodule R R))] :=
    (hC m (N + 1)).mono (Submodule.pow_smul_top_le I R N.le_succ)
  have h2 : a m + ϖ * f (m + 1) N ≡ a m + ϖ * C (m + 1) [SMOD (I ^ N • (⊤ : Submodule R R))] := by
    rw [SModEq.sub_mem]
    have hsub : (a m + ϖ * f (m + 1) N) - (a m + ϖ * C (m + 1)) =
        ϖ • (f (m + 1) N - C (m + 1)) := by
      simp only [smul_eq_mul]
      ring
    rw [hsub]
    exact Submodule.smul_mem _ ϖ ((SModEq.sub_mem).mp (hC (m + 1) N))
  exact h1.symm.trans (hstep_sum ▸ h2)

/-- **`ϖ`-Adic Limit Intersection Theorem (General Finitely Generated Form)**: if `R` is
`(maximalIdeal R)`-adically complete, `ϖ ∈ maximalIdeal R`, `(L 0).FG`, `IsRibetChain ϖ L`, and
`¬ (L 1 ≤ ϖ • L 0)`, then `⨅ n, L (n + 1)` contains a nonzero element outside `ϖ • L 0`. -/
theorem IsRibetChain.exists_mem_iInf_not_mem_smul_of_fg {R V : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [AddCommGroup V] [Module R V]
    {ϖ : R} (hϖ_mem : ϖ ∈ maximalIdeal R) {L : ℕ → Submodule R V}
    (hL : IsRibetChain ϖ L) (hfg : (L 0).FG) (hnot : ¬ (L 1 ≤ ϖ • L 0)) :
    ∃ x ∈ ⨅ n : ℕ, L (n + 1), x ∉ ϖ • L 0 ∧ x ≠ 0 := by
  classical
  have hex_y₀ : ∃ y₀ ∈ L 1, y₀ ∉ ϖ • L 0 := by
    by_contra h_all
    refine hnot fun v hv => ?_
    by_contra hv_not
    exact h_all ⟨v, hv, hv_not⟩
  obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := hex_y₀
  have hdecomp : ∀ (n : ℕ) (y : ↥(L (n + 1))),
      ∃ (y' : ↥(L (n + 2))) (z : V), z ∈ L 0 ∧ (y : V) = (y' : V) + (ϖ ^ (n + 1)) • z := by
    intro n y
    have hy : (y : V) ∈ L (n + 2) ⊔ (ϖ ^ (n + 1)) • L 0 := by
      rw [← Submodule.add_eq_sup, hL.add_pow_eq n]
      exact y.2
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, hEq⟩
    rcases (mem_smul_pointwise_iff_exists w (ϖ ^ (n + 1)) (L 0)).mp hw with ⟨z, hz, rfl⟩
    exact ⟨⟨u, hu⟩, z, hz, hEq.symm⟩
  let seq : ∀ n : ℕ, ↥(L (n + 1)) := fun n =>
    Nat.rec (motive := fun k => ↥(L (k + 1))) ⟨y₀, hy₀_mem⟩
      (fun k prev => Classical.choose (hdecomp k prev)) n
  choose z hz_mem hz_eq using fun n : ℕ => Classical.choose_spec (hdecomp n (seq n))
  rcases hfg with ⟨s, hs⟩
  have hz_span : ∀ n : ℕ, ∃ c : ↥s → R, ∑ i : ↥s, c i • (i : V) = z n := by
    intro n
    have hzn : z n ∈ Submodule.span R (Set.range (Subtype.val : ↥s → V)) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hs]
      exact hz_mem n
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hzn with ⟨cf, hcf⟩
    refine ⟨fun i => cf i, ?_⟩
    rw [← hcf, Finsupp.sum_fintype]
    exact fun i => zero_smul R (i : V)
  choose c hc using hz_span
  choose C hC using fun i : ↥s => exists_adic_shift_limits hϖ_mem (fun n => c n i)
  let w : ℕ → V := fun m => ∑ i : ↥s, C i m • (i : V)
  have hw_mem : ∀ m : ℕ, w m ∈ L 0 := fun m => by
    rw [← hs]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (C i m) (Submodule.subset_span i.2)
  have hw_step : ∀ m : ℕ, w m = z m + ϖ • w (m + 1) := fun m => by
    calc
      w m = ∑ i : ↥s, (c m i + ϖ * C i (m + 1)) • (i : V) :=
        Finset.sum_congr rfl fun i _ => by rw [hC i m]
      _ = (∑ i : ↥s, c m i • (i : V)) + ∑ i : ↥s, (ϖ * C i (m + 1)) • (i : V) := by
        simp only [add_smul, Finset.sum_add_distrib]
      _ = z m + ϖ • w (m + 1) := by
        rw [hc m, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_smul ϖ (C i (m + 1)) (i : V)
  let x_inf : V := ((seq 0 : ↥(L 1)) : V) - ϖ • w 0
  have hx_eq : ∀ m : ℕ, x_inf = ((seq m : ↥(L (m + 1))) : V) - (ϖ ^ (m + 1)) • w m := by
    intro m
    induction m with
    | zero =>
      dsimp only [x_inf]
      rw [pow_one]
    | succ m ih =>
      rw [ih, hz_eq m, hw_step m, smul_add, ← mul_smul, ← pow_succ]
      abel
  have hx_mem : x_inf ∈ ⨅ m : ℕ, L (m + 1) := by
    rw [Submodule.mem_iInf]
    intro m
    rw [hx_eq m]
    exact sub_mem (seq m).2
      (hL.pow_smul_le (m + 1) (smul_mem_pointwise_smul (w m) (ϖ ^ (m + 1)) (L 0) (hw_mem m)))
  have hx_not : x_inf ∉ ϖ • L 0 := fun hbad => hy₀_not (by
    rw [(sub_add_cancel y₀ (ϖ • w 0)).symm]
    exact add_mem hbad (smul_mem_pointwise_smul (w 0) ϖ (L 0) (hw_mem 0)))
  exact ⟨x_inf, hx_mem, hx_not, fun hzero => hx_not (hzero ▸ (ϖ • L 0).zero_mem)⟩

/-- **Ribet's Complete DVR Chain Intersection Theorem on `Fin d → R`**: over a complete DVR `R`
with uniformizer `ϖ`, any strictly descending Ribet chain `L : ℕ → Submodule R (Fin d → R)` with
`ϖ • L 0 < L 1` has a nonzero proper limit intersection `⨅ n, L (n + 1)`:
1. `∃ x ∈ ⨅ n, L (n + 1), x ∉ ϖ • L 0 ∧ x ≠ 0`, and
2. `¬ (∃ m : ℕ, (ϖ ^ m) • L 0 ≤ ⨅ n, L (n + 1))`. -/
theorem ribetsChain_complete_intersection_pi {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    {ϖ : R} (hϖ : Irreducible ϖ) {d : ℕ} {L : ℕ → Submodule R (Fin d → R)}
    (hL : IsRibetChain ϖ L) (hlt : ∀ n : ℕ, L (n + 1) < L n) (hgt : ϖ • L 0 < L 1) :
    (∃ x ∈ ⨅ n : ℕ, L (n + 1), x ∉ ϖ • L 0 ∧ x ≠ 0) ∧
      ¬ ∃ m : ℕ, (ϖ ^ m) • L 0 ≤ ⨅ n : ℕ, L (n + 1) := by
  have hϖ_mem : ϖ ∈ maximalIdeal R := hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl
  exact ⟨hL.exists_mem_iInf_not_mem_smul_of_fg hϖ_mem (IsNoetherian.noetherian (L 0))
    (not_le_of_gt hgt), hL.not_exists_pow_smul_le_iInf hlt⟩
end AdicIntersection

/-! ### 4. Concrete `p`-Adic Witnesses, Producers, and Sharpness Counterexamples -/

section ConcreteConstructionsAndSharpness
/-- Standard full `R`-lattice `R^d` inside `Fin d → K`, spanned by the standard basis vectors. -/
def stdLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K] (d : ℕ) :
    Submodule R (Fin d → K) := Submodule.span R (Set.range fun i : Fin d => Pi.single i (1 : K))

@[simp] theorem mem_stdLattice_iff {R K : Type*} [CommRing R] [Field K] [Algebra R K] {d : ℕ}
    {v : Fin d → K} :
    v ∈ stdLattice R K d ↔ ∀ i : Fin d, ∃ r : R, algebraMap R K r = v i := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ (fun _ => ⟨0, map_zero _⟩) ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩ i
      by_cases hij : i = j
      · subst hij
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hij]⟩
    · intro x y _ _ hx hy i
      rcases hx i with ⟨rx, hrx⟩
      rcases hy i with ⟨ry, hry⟩
      exact ⟨rx + ry, by simp [hrx, hry]⟩
    · intro c x _ hx i
      rcases hx i with ⟨rx, hrx⟩
      exact ⟨c * rx, by simp [Algebra.smul_def, hrx]⟩
  · intro hv
    choose r hr using hv
    have hv_sum : v = ∑ j : Fin d, r j • Pi.single j (1 : K) := by
      ext i
      simp [Pi.single_apply, Algebra.smul_def, hr i]
    rw [hv_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (r j) (Submodule.subset_span ⟨j, rfl⟩)

/-- `stdLattice R K d` is unconditionally a full `R`-lattice in `Fin d → K`. -/
theorem isFullDvrLattice_stdLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K] (d : ℕ) :
    IsFullDvrLattice K (stdLattice R K d) := by
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [stdLattice, Submodule.span_span_of_tower, eq_top_iff]
  intro v _
  have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : K) := by
    ext i
    simp [Pi.single_apply]
  rw [hv_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (v j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Scaled first-coordinate `R`-lattice `ϖ R e_0 ⊕ R e_1` inside `Fin 2 → K`. -/
def scaledFirstCoordLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K] (ϖ : R) :
    Submodule R (Fin 2 → K) :=
  Submodule.span R ({![algebraMap R K ϖ, 0], ![(0 : K), 1]} : Set (Fin 2 → K))

@[simp] theorem mem_scaledFirstCoordLattice_iff {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {ϖ : R} {v : Fin 2 → K} :
    v ∈ scaledFirstCoordLattice R K ϖ ↔
      (∃ r₀ : R, algebraMap R K (ϖ * r₀) = v 0) ∧ ∃ r₁ : R, algebraMap R K r₁ = v 1 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ ?_ ?_ hv
    · rintro _ (rfl | rfl)
      · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      · exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    · rintro _ _ _ _ ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩ ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩⟩
      exact ⟨⟨a₀ + b₀, by simp [mul_add, ha₀, hb₀]⟩, ⟨a₁ + b₁, by simp [ha₁, hb₁]⟩⟩
    · rintro c _ _ ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩
      exact ⟨⟨c * a₀, by simp [Algebra.smul_def, ← ha₀, mul_left_comm]⟩,
        ⟨c * a₁, by simp [Algebra.smul_def, ha₁]⟩⟩
  · rintro ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
    have hv : v = r₀ • ![algebraMap R K ϖ, (0 : K)] + r₁ • ![(0 : K), 1] := by
      ext i
      fin_cases i
      · simp [Algebra.smul_def, ← hr₀, mul_comm]
      · simp [Algebra.smul_def, hr₁]
    rw [hv]
    exact add_mem (Submodule.smul_mem _ r₀ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ r₁ (Submodule.subset_span (Or.inr rfl)))

/-- When `ϖ ≠ 0` in an integral domain `R` with fraction field `K`, `scaledFirstCoordLattice R K ϖ`
is a full `R`-lattice in `Fin 2 → K`. -/
theorem isFullDvrLattice_scaledFirstCoordLattice {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : ϖ ≠ 0) :
    IsFullDvrLattice K (scaledFirstCoordLattice R K ϖ) := by
  refine ⟨Submodule.fg_span (by simp), ?_⟩
  rw [scaledFirstCoordLattice, Submodule.span_span_of_tower, eq_top_iff]
  intro v _
  have hϖK : algebraMap R K ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ)
  have hv : v = (v 0 / algebraMap R K ϖ) • ![algebraMap R K ϖ, (0 : K)] + v 1 • ![(0 : K), 1] := by
    ext i
    fin_cases i
    · simp [div_mul_cancel₀ _ hϖK]
    · simp
  rw [hv]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

/-- For an irreducible `ϖ`, `scaledFirstCoordLattice R K ϖ` is strictly contained in
`stdLattice R K 2`. -/
theorem scaledFirstCoordLattice_lt_stdLattice {R K : Type*} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    scaledFirstCoordLattice R K ϖ < stdLattice R K 2 := by
  refine lt_of_le_of_ne (fun v hv => ?_) (fun hEq => ?_)
  · rcases mem_scaledFirstCoordLattice_iff.mp hv with ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
    rw [mem_stdLattice_iff]
    intro i
    fin_cases i
    · exact ⟨ϖ * r₀, hr₀⟩
    · exact ⟨r₁, hr₁⟩
  · have he₀ : ![(1 : K), 0] ∈ scaledFirstCoordLattice R K ϖ := by
      rw [hEq, mem_stdLattice_iff]
      intro i
      fin_cases i
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    rcases (mem_scaledFirstCoordLattice_iff.mp he₀).1 with ⟨r, hr⟩
    have hr1 : ϖ * r = 1 := IsFractionRing.injective R K (by simpa using hr)
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, hr1⟩)

/-- Upper-triangular unipotent shear representation `Multiplicative ℤ →* ((Fin 2 → K) →ₗ[K] ...)`
sending `ofAdd m` to `v ↦ ![v 0 + m * c * v 1, v 1]`. -/
def unipotentShearRep (K : Type*) [Field K] (c : K) :
    Multiplicative ℤ →* ((Fin 2 → K) →ₗ[K] (Fin 2 → K)) where
  toFun g :=
    { toFun := fun v => ![v 0 + ((Multiplicative.toAdd g : ℤ) : K) * c * v 1, v 1]
      map_add' := fun u v => by
        ext i
        fin_cases i
        · simp [Fin.zero_eta]
          ring
        · simp [Fin.mk_one]
      map_smul' := fun a v => by
        ext i
        fin_cases i
        · simp [Fin.zero_eta]
          ring
        · simp [Fin.mk_one] }
  map_one' := by
    ext v i
    fin_cases i
    · simp
    · simp
  map_mul' g₁ g₂ := by
    ext v i
    fin_cases i
    · simp [Fin.zero_eta, toAdd_mul, Int.cast_add]
      ring
    · simp [Fin.mk_one]

@[simp] theorem unipotentShearRep_apply_zero {K : Type*} [Field K] (c : K) (g : Multiplicative ℤ)
    (v : Fin 2 → K) :
    unipotentShearRep K c g v 0 = v 0 + ((Multiplicative.toAdd g : ℤ) : K) * c * v 1 := rfl

@[simp] theorem unipotentShearRep_apply_one {K : Type*} [Field K] (c : K) (g : Multiplicative ℤ)
    (v : Fin 2 → K) : unipotentShearRep K c g v 1 = v 1 := rfl

/-- Standard `G`-stable full `R`-lattice `R^2` for `unipotentShearRep K (algebraMap R K ϖ)`. -/
def stdShearLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K] (ϖ : R) :
    GStableDvrLattice R K (unipotentShearRep K (algebraMap R K ϖ)) where
  carrier := stdLattice R K 2
  isFull := isFullDvrLattice_stdLattice R K 2
  stable g v hv := by
    rw [mem_stdLattice_iff] at hv ⊢
    rcases hv 0 with ⟨r₀, hr₀⟩
    rcases hv 1 with ⟨r₁, hr₁⟩
    intro i
    fin_cases i
    · exact ⟨r₀ + Multiplicative.toAdd g * ϖ * r₁, by simp [hr₀, hr₁]⟩
    · exact ⟨r₁, hr₁⟩

/-- Scaled `G`-stable full `R`-lattice `ϖ R e_0 ⊕ R e_1` for
`unipotentShearRep K (algebraMap R K ϖ)`. -/
def scaledShearLattice {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    GStableDvrLattice R K (unipotentShearRep K (algebraMap R K ϖ)) where
  carrier := scaledFirstCoordLattice R K ϖ
  isFull := isFullDvrLattice_scaledFirstCoordLattice hϖ.ne_zero
  stable g v hv := by
    rw [mem_scaledFirstCoordLattice_iff] at hv ⊢
    rcases hv with ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
    refine ⟨⟨r₀ + ((Multiplicative.toAdd g : ℤ) : R) * r₁, ?_⟩, ⟨r₁, hr₁⟩⟩
    simp only [unipotentShearRep_apply_zero, mul_add, map_add, hr₀, ← hr₁, map_mul, map_intCast]
    ring

/-- Concrete unconditional producer 1 (`p = 2`): distinct full and `G`-stable `ℤ_[2]`-lattices in
`Fin 2 → ℚ_[2]`. -/
theorem witness_padicTwo_gStableLattices :
    IsFullDvrLattice ℚ_[2] (stdLattice ℤ_[2] ℚ_[2] 2) ∧
      IsFullDvrLattice ℚ_[2] (scaledFirstCoordLattice ℤ_[2] ℚ_[2] (2 : ℤ_[2])) ∧
      (scaledShearLattice (K := ℚ_[2]) (PadicInt.irreducible_p (p := 2))).carrier <
        (stdShearLattice ℤ_[2] ℚ_[2] (2 : ℤ_[2])).carrier :=
  ⟨isFullDvrLattice_stdLattice ℤ_[2] ℚ_[2] 2,
    isFullDvrLattice_scaledFirstCoordLattice (PadicInt.irreducible_p (p := 2)).ne_zero,
    scaledFirstCoordLattice_lt_stdLattice (PadicInt.irreducible_p (p := 2))⟩

/-- Concrete unconditional producer 2 (`p = 3`): distinct full and `G`-stable `ℤ_[3]`-lattices in
`Fin 2 → ℚ_[3]`, together with distinct `pullbackLattice` realizations. -/
theorem witness_padicThree_gStableAndPullback :
    let L := stdLattice ℤ_[3] ℚ_[3] 2
    IsFullDvrLattice ℚ_[3] L ∧
      IsFullDvrLattice ℚ_[3] (scaledFirstCoordLattice ℤ_[3] ℚ_[3] (3 : ℤ_[3])) ∧
      pullbackLattice L (3 : ℤ_[3]) ⊥ < pullbackLattice L (3 : ℤ_[3]) ⊤ ∧
      (scaledShearLattice (K := ℚ_[3]) (PadicInt.irreducible_p (p := 3))).carrier <
        (stdShearLattice ℤ_[3] ℚ_[3] (3 : ℤ_[3])).carrier := by
  let L := stdLattice ℤ_[3] ℚ_[3] 2
  have h3 : Irreducible (3 : ℤ_[3]) := PadicInt.irreducible_p (p := 3)
  have hnt : Nontrivial (↥L ⧸ ((3 : ℤ_[3]) • (⊤ : Submodule ℤ_[3] ↥L))) := by
    refine Submodule.Quotient.nontrivial_iff.mpr fun htop => ?_
    have he₀ : ![(1 : ℚ_[3]), 0] ∈ L := by
      rw [mem_stdLattice_iff]
      intro i
      fin_cases i
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    have hmem : (⟨![(1 : ℚ_[3]), 0], he₀⟩ : ↥L) ∈ (3 : ℤ_[3]) • (⊤ : Submodule ℤ_[3] ↥L) := by
      rw [htop]
      trivial
    rcases (mem_smul_pointwise_iff_exists _ (3 : ℤ_[3]) L).mp ((mem_smul_top_iff _ _).mp hmem) with
      ⟨w, hw, hw_eq⟩
    rcases (mem_stdLattice_iff.mp hw) 0 with ⟨r, hr⟩
    have h0 : ((3 : ℤ_[3]) • w) 0 = ![(1 : ℚ_[3]), 0] 0 := congrFun hw_eq 0
    rw [Pi.smul_apply, ← algebraMap_smul ℚ_[3], ← hr, smul_eq_mul, ← map_mul] at h0
    have hr1 : (3 : ℤ_[3]) * r = 1 := IsFractionRing.injective ℤ_[3] ℚ_[3] (by simpa using h0)
    exact h3.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, hr1⟩)
  refine ⟨isFullDvrLattice_stdLattice ℤ_[3] ℚ_[3] 2,
    isFullDvrLattice_scaledFirstCoordLattice h3.ne_zero, ?_,
    scaledFirstCoordLattice_lt_stdLattice h3⟩
  rw [pullbackLattice_bot L (3 : ℤ_[3])]
  exact (smul_lt_pullbackLattice_iff (L := L) (ϖ := (3 : ℤ_[3])) (U := ⊤)).mpr top_ne_bot

/-- Coordinate-divisibility chain `coordDivChain ϖ n = { v : Fin 2 → R | ϖ ^ n ∣ v 0 }`, a
canonical model of Ribet's strictly descending chain on `R²`. -/
def coordDivChain {R : Type*} [CommRing R] (ϖ : R) (n : ℕ) : Submodule R (Fin 2 → R) where
  carrier := {v : Fin 2 → R | ϖ ^ n ∣ v 0}
  add_mem' ha hb := dvd_add ha hb
  zero_mem' := dvd_zero (ϖ ^ n)
  smul_mem' r _ hv := dvd_mul_of_dvd_right hv r

@[simp] theorem mem_coordDivChain {R : Type*} [CommRing R] {ϖ : R} {n : ℕ} {v : Fin 2 → R} :
    v ∈ coordDivChain ϖ n ↔ ϖ ^ n ∣ v 0 := Iff.rfl

@[simp] theorem coordDivChain_zero {R : Type*} [CommRing R] (ϖ : R) : coordDivChain ϖ 0 = ⊤ := by
  ext v
  simp

/-- `coordDivChain ϖ` satisfies `IsRibetChain ϖ` over any commutative ring `R`. -/
theorem isRibetChain_coordDivChain {R : Type*} [CommRing R] (ϖ : R) :
    IsRibetChain ϖ (coordDivChain ϖ) := by
  refine ⟨fun n => ⟨?_, fun v hv => (pow_dvd_pow ϖ n.le_succ).trans hv⟩, fun n => ?_⟩
  · rintro w hw
    rcases (mem_smul_pointwise_iff_exists w ϖ (coordDivChain ϖ n)).mp hw with ⟨v, hv, rfl⟩
    rw [mem_coordDivChain] at hv ⊢
    rw [pow_succ', Pi.smul_apply, smul_eq_mul]
    exact mul_dvd_mul_left ϖ hv
  · refine le_antisymm ?_ ?_
    · rw [Submodule.add_eq_sup, sup_le_iff]
      refine ⟨fun v hv => (pow_dvd_pow ϖ (n + 1).le_succ).trans hv, ?_⟩
      rintro w hw
      rcases (mem_smul_pointwise_iff_exists w ϖ (coordDivChain ϖ n)).mp hw with ⟨v, hv, rfl⟩
      rw [mem_coordDivChain] at hv ⊢
      rw [pow_succ', Pi.smul_apply, smul_eq_mul]
      exact mul_dvd_mul_left ϖ hv
    · intro v hv
      rcases mem_coordDivChain.mp hv with ⟨c, hc⟩
      rw [Submodule.add_eq_sup, Submodule.mem_sup]
      refine ⟨![0, v 1], by simp, ϖ • ![ϖ ^ n * c, 0],
        smul_mem_pointwise_smul ![ϖ ^ n * c, 0] ϖ (coordDivChain ϖ n) ⟨c, rfl⟩, ?_⟩
      ext i
      fin_cases i
      · simp [hc, pow_succ', mul_assoc]
      · simp

/-- Over an integral domain `R` with irreducible `ϖ`, `coordDivChain ϖ` is strictly descending and
satisfies `ϖ • coordDivChain ϖ 0 < coordDivChain ϖ 1`. -/
theorem coordDivChain_strictAnti_and_smul_lt {R : Type*} [CommRing R] [IsDomain R]
    {ϖ : R} (hϖ : Irreducible ϖ) :
    (∀ n : ℕ, coordDivChain ϖ (n + 1) < coordDivChain ϖ n) ∧
      ϖ • coordDivChain ϖ 0 < coordDivChain ϖ 1 := by
  refine ⟨fun n => lt_of_le_of_ne ((isRibetChain_coordDivChain ϖ).1 n).2 fun hEq => ?_,
    lt_of_le_of_ne ((isRibetChain_coordDivChain ϖ).1 0).1 fun hEq => ?_⟩
  · have hmem : ![ϖ ^ n, 0] ∈ coordDivChain ϖ n := by simp
    rw [← hEq, mem_coordDivChain] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc' : ϖ ^ n * 1 = ϖ ^ n * (ϖ * c) := by simpa [pow_succ, mul_assoc] using hc
    have h1 : ϖ * c = 1 := (mul_left_cancel₀ (pow_ne_zero n hϖ.ne_zero) hc').symm
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, h1⟩)
  · have he₁ : ![(0 : R), 1] ∈ coordDivChain ϖ 1 := by simp
    rw [← hEq] at he₁
    rcases (mem_smul_pointwise_iff_exists _ ϖ (coordDivChain ϖ 0)).mp he₁ with ⟨w, -, hw⟩
    have hw1 : ϖ * w 1 = 1 := by simpa using congrFun hw 1
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨w 1, hw1⟩)

/-- Concrete unconditional producer 1 for `IsRibetChain` (`p = 2`): `coordDivChain (2 : ℤ_[2])`
simultaneously inhabits all hypotheses of `ribetsChain_complete_intersection_pi`. -/
theorem witness_padicTwo_ribetChain :
    IsRibetChain (2 : ℤ_[2]) (coordDivChain (2 : ℤ_[2])) ∧
      (∃ x ∈ ⨅ n : ℕ, coordDivChain (2 : ℤ_[2]) (n + 1),
        x ∉ (2 : ℤ_[2]) • coordDivChain (2 : ℤ_[2]) 0 ∧ x ≠ 0) ∧
      ¬ ∃ m : ℕ, ((2 : ℤ_[2]) ^ m) • coordDivChain (2 : ℤ_[2]) 0 ≤
        ⨅ n : ℕ, coordDivChain (2 : ℤ_[2]) (n + 1) := by
  have h2 : Irreducible (2 : ℤ_[2]) := PadicInt.irreducible_p (p := 2)
  have hchain := isRibetChain_coordDivChain (2 : ℤ_[2])
  obtain ⟨hlt, hgt⟩ := coordDivChain_strictAnti_and_smul_lt h2
  exact ⟨hchain, ribetsChain_complete_intersection_pi h2 hchain hlt hgt⟩

/-- Concrete unconditional producer 2 for `IsRibetChain` (`p = 3`): `coordDivChain (3 : ℤ_[3])`
simultaneously inhabits all hypotheses of `ribetsChain_complete_intersection_pi`. -/
theorem witness_padicThree_ribetChain :
    IsRibetChain (3 : ℤ_[3]) (coordDivChain (3 : ℤ_[3])) ∧
      (∃ x ∈ ⨅ n : ℕ, coordDivChain (3 : ℤ_[3]) (n + 1),
        x ∉ (3 : ℤ_[3]) • coordDivChain (3 : ℤ_[3]) 0 ∧ x ≠ 0) ∧
      ¬ ∃ m : ℕ, ((3 : ℤ_[3]) ^ m) • coordDivChain (3 : ℤ_[3]) 0 ≤
        ⨅ n : ℕ, coordDivChain (3 : ℤ_[3]) (n + 1) := by
  have h3 : Irreducible (3 : ℤ_[3]) := PadicInt.irreducible_p (p := 3)
  have hchain := isRibetChain_coordDivChain (3 : ℤ_[3])
  obtain ⟨hlt, hgt⟩ := coordDivChain_strictAnti_and_smul_lt h3
  exact ⟨hchain, ribetsChain_complete_intersection_pi h3 hchain hlt hgt⟩

/-- Uniformizer-power chain `powSMulChain ϖ L₀ n = (ϖ ^ n) • L₀` (sharpness witness dropping
`ϖ • L 0 < L 1`). -/
def powSMulChain {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ϖ : R) (L₀ : Submodule R V) (n : ℕ) : Submodule R V := (ϖ ^ n) • L₀

@[simp] theorem powSMulChain_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ϖ : R) (L₀ : Submodule R V) (n : ℕ) : powSMulChain ϖ L₀ n = (ϖ ^ n) • L₀ := rfl

/-- **Sharpness Counterexample 1 (Necessity of `ϖ • L 0 < L 1`)**: `powSMulChain ϖ L₀` satisfies
`IsRibetChain ϖ` and is strictly descending on `Fin (d + 1) → R`, failing only `ϖ • L 0 < L 1`,
yet its intersection `⨅ n, powSMulChain ϖ L₀ n` (and `⨅ n, powSMulChain ϖ L₀ (n + 1)`) collapses
to `⊥` over a DVR `R`. -/
theorem sharpness_powSMulChain_iInf_eq_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (d : ℕ) :
    let L := powSMulChain ϖ (⊤ : Submodule R (Fin (d + 1) → R))
    IsRibetChain ϖ L ∧
      (∀ n : ℕ, L (n + 1) < L n) ∧
      L 1 = ϖ • L 0 ∧
      (⨅ n : ℕ, L n) = ⊥ ∧
      (⨅ n : ℕ, L (n + 1)) = ⊥ := by
  let L := powSMulChain ϖ (⊤ : Submodule R (Fin (d + 1) → R))
  have hchain : IsRibetChain ϖ L := by
    refine ⟨fun n => ⟨?_, ?_⟩, fun n => ?_⟩
    · dsimp only [L, powSMulChain]
      rw [pow_succ', mul_smul]
    · dsimp only [L, powSMulChain]
      rw [pow_succ, mul_smul]
      exact smul_mono_right (ϖ ^ n) (Submodule.smul_le_self_of_tower ϖ ⊤)
    · dsimp only [L, powSMulChain]
      have hsub : (ϖ ^ (n + 2)) • (⊤ : Submodule R (Fin (d + 1) → R)) ≤ ϖ • (ϖ ^ n) • ⊤ := by
        rw [pow_succ' ϖ (n + 1), pow_succ ϖ n, mul_smul, mul_smul]
        exact smul_mono_right ϖ (smul_mono_right (ϖ ^ n) (Submodule.smul_le_self_of_tower ϖ ⊤))
      rw [Submodule.add_eq_sup, sup_eq_right.mpr hsub, ← mul_smul, ← pow_succ']
  have hlt : ∀ n : ℕ, L (n + 1) < L n := fun n =>
    lt_of_le_of_ne (hchain.1 n).2 fun hEq => by
      have hv : Pi.single (0 : Fin (d + 1)) (ϖ ^ n) ∈ L n := by
        refine ⟨Pi.single 0 1, trivial, ?_⟩
        ext i
        by_cases hi : i = 0
        · subst hi
          simp
        · simp [Pi.single_eq_of_ne hi]
      rw [← hEq] at hv
      rcases (mem_smul_pointwise_iff_exists _ (ϖ ^ (n + 1)) ⊤).mp hv with ⟨w, -, hw⟩
      have hw0 : ϖ ^ n * (ϖ * w 0) = ϖ ^ n * 1 := by simpa [pow_succ, mul_assoc] using congrFun hw 0
      have h1 : ϖ * w 0 = 1 := mul_left_cancel₀ (pow_ne_zero n hϖ.ne_zero) hw0
      exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨w 0, h1⟩)
  have hL1 : L 1 = ϖ • L 0 := by
    dsimp only [L, powSMulChain]
    rw [pow_one, pow_zero, one_smul]
  have hbot₀ : (⨅ n : ℕ, L n) = ⊥ := iInf_pow_smul_eq_bot hϖ Module.Finite.fg_top
  have hbot₁ : (⨅ n : ℕ, L (n + 1)) = ⊥ := by
    rw [eq_bot_iff, ← hbot₀]
    refine le_iInf fun n => ?_
    cases n with
    | zero => exact (iInf_le (fun k : ℕ => L (k + 1)) 0).trans (hchain.1 0).2
    | succ n => exact iInf_le (fun k : ℕ => L (k + 1)) n
  exact ⟨hchain, hlt, hL1, hbot₀, hbot₁⟩

/-- Stabilizing Ribet chain `0 ↦ ⊤`, `n + 1 ↦ coordDivChain ϖ 1` (sharpness witness dropping
strict descent `∀ n, L (n + 1) < L n` for `n ≥ 1`). -/
def stabilizingChain {R : Type*} [CommRing R] (ϖ : R) : ℕ → Submodule R (Fin 2 → R)
  | 0 => ⊤
  | _ + 1 => coordDivChain ϖ 1

@[simp]
theorem stabilizingChain_zero {R : Type*} [CommRing R] (ϖ : R) : stabilizingChain ϖ 0 = ⊤ := rfl

@[simp] theorem stabilizingChain_succ {R : Type*} [CommRing R] (ϖ : R) (n : ℕ) :
    stabilizingChain ϖ (n + 1) = coordDivChain ϖ 1 := rfl

/-- **Sharpness Counterexample 2 (Necessity of Strict Descent `∀ n, L (n + 1) < L n`)**:
`stabilizingChain ϖ` satisfies `IsRibetChain ϖ`, `stabilizingChain ϖ 1 < stabilizingChain ϖ 0`,
and `ϖ • stabilizingChain ϖ 0 < stabilizingChain ϖ 1`, yet `ϖ • stabilizingChain ϖ 0` is contained
in `⨅ n, stabilizingChain ϖ (n + 1)` because `L 2 = L 1`. -/
theorem sharpness_stabilizingChain_contains_smul {R : Type*} [CommRing R] [IsDomain R]
    {ϖ : R} (hϖ : Irreducible ϖ) :
    let L := stabilizingChain ϖ
    IsRibetChain ϖ L ∧
      L 1 < L 0 ∧
      ϖ • L 0 < L 1 ∧
      (ϖ ^ 1) • L 0 ≤ ⨅ n : ℕ, L (n + 1) := by
  let L := stabilizingChain ϖ
  obtain ⟨hlt_coord, hgt_coord⟩ := coordDivChain_strictAnti_and_smul_lt hϖ
  have h10 : L 1 < L 0 := by
    simpa only [L, stabilizingChain_succ, stabilizingChain_zero, coordDivChain_zero]
      using hlt_coord 0
  have hgt : ϖ • L 0 < L 1 := by
    simpa only [L, stabilizingChain_succ, stabilizingChain_zero, coordDivChain_zero] using hgt_coord
  have hchain : IsRibetChain ϖ L := by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · cases n with
      | zero => exact ⟨hgt.le, h10.le⟩
      | succ n => exact ⟨Submodule.smul_le_self_of_tower ϖ (coordDivChain ϖ 1), le_rfl⟩
    · cases n with
      | zero =>
        change coordDivChain ϖ 1 + ϖ • ⊤ = coordDivChain ϖ 1
        rw [Submodule.add_eq_sup, sup_eq_left, ← coordDivChain_zero ϖ]
        exact hgt_coord.le
      | succ n =>
        change coordDivChain ϖ 1 + ϖ • coordDivChain ϖ 1 = coordDivChain ϖ 1
        rw [Submodule.add_eq_sup, sup_eq_left]
        exact Submodule.smul_le_self_of_tower ϖ (coordDivChain ϖ 1)
  refine ⟨hchain, h10, hgt, ?_⟩
  rw [pow_one]
  refine le_iInf fun _ => ?_
  change ϖ • ⊤ ≤ coordDivChain ϖ 1
  rw [← coordDivChain_zero ϖ]
  exact hgt_coord.le
end ConcreteConstructionsAndSharpness
end ModularityLifting.RibetLattice.DvrLattice
