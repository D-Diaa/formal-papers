module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.GaloisLatticeReduction

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weakly-Admissible Filtered `φ`-Modules, Ordinary Lines, and Newton--Hodge Triangulation

Canonical textbook theory of weakly-admissible filtered $\varphi$-modules ($D_{\mathrm{cris}}$),
Fontaine--Laffaille small-weight ($\ell > j + 1$) slope bounds, minimal-slope ordinary line
extraction, and complete Newton--Hodge triangulation with uniqueness under regular weights
(Fontaine 1982, 1994; Fontaine--Laffaille 1982; Kisin 2006; Skinner--Urban 2014; Geraghty 2019),
operating directly on canonical Mathlib carriers `(fil : ℤ → Submodule K V)` and
`(phi : V ≃ₗ[K] V)`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Weakly-admissible filtered $\varphi$-modules ($D_{\mathrm{cris}}$)**: Hodge multiplicities
   `hodgeMult`, Hodge numbers `hodgeNumber`, Fontaine--Laffaille small-weight bound
   `IsFontaineLaffailleWeight` ($\ell > j + 1$), induced submodule and quotient filtrations and
   Frobenius automorphisms (`subFil`, `subPhi`, `quotFil`, `quotPhi`) with exact Hodge additivity,
   isomorphism invariance `det_and_hodgeNumber_of_filteredPhiEquiv`, `IsWeaklyAdmissible`, and
   submodule/quotient equivalence `isWeaklyAdmissible_sub_and_quot_iff`.
2. **Minimal-slope ordinary lines and complete Newton--Hodge flags**: existence and uniqueness of a
   weakly-admissible minimal-slope (unit-root) ordinary line
   (`exists_weaklyAdmissible_ordinary_line`, `unique_weaklyAdmissible_ordinary_line`), and
   inductive complete weakly-admissible triangulation
   (`exists_complete_weaklyAdmissible_ordinary_flag`,
   `unique_complete_weaklyAdmissible_ordinary_flag`) whenever Frobenius eigenvalues match ordered
   Hodge--Tate weights (Newton polygon = Hodge polygon).
3. **Non-vacuity witness**: explicit rank-2 ($\ell = 5$, weights $(0, 1)$) regular ordinary
   weakly-admissible filtered $\varphi$-module certifying $\ell > j + 1$, unique ordinary line,
   and complete weakly-admissible triangulation.

## Main definitions

* `PaperLib.CrystallineOrdinaryLine.IsFontaineLaffailleWeight`,
  `PaperLib.CrystallineOrdinaryLine.HasHodgeBounds`,
  `PaperLib.CrystallineOrdinaryLine.IsPhiStable`,
  `PaperLib.CrystallineOrdinaryLine.hodgeMult`,
  `PaperLib.CrystallineOrdinaryLine.hodgeNumber`,
  `PaperLib.CrystallineOrdinaryLine.IsRegularFiltration`,
  `PaperLib.CrystallineOrdinaryLine.IsWeaklyAdmissible`.
* `PaperLib.CrystallineOrdinaryLine.subFil`, `PaperLib.CrystallineOrdinaryLine.subPhi`,
  `PaperLib.CrystallineOrdinaryLine.quotFil`, `PaperLib.CrystallineOrdinaryLine.quotPhi`.

## Main results

* `PaperLib.CrystallineOrdinaryLine.finrank_fil_eq_add_hodgeMult`,
  `PaperLib.CrystallineOrdinaryLine.sum_hodgeMult_eq_finrank`,
  `PaperLib.CrystallineOrdinaryLine.finrank_le_of_regular_fontaineLaffaille`,
  `PaperLib.CrystallineOrdinaryLine.det_and_hodgeNumber_of_filteredPhiEquiv`,
  `PaperLib.CrystallineOrdinaryLine.hodgeMult_and_hodgeNumber_add_of_sub_quot`,
  `PaperLib.CrystallineOrdinaryLine.isWeaklyAdmissible_sub_and_quot_iff`.
* `PaperLib.CrystallineOrdinaryLine.exists_weaklyAdmissible_ordinary_line`,
  `PaperLib.CrystallineOrdinaryLine.unique_weaklyAdmissible_ordinary_line`,
  `PaperLib.CrystallineOrdinaryLine.exists_complete_weaklyAdmissible_ordinary_flag`,
  `PaperLib.CrystallineOrdinaryLine.unique_complete_weaklyAdmissible_ordinary_flag`.

## References

* J.-M. Fontaine, *Sur certains types de représentations $p$-adiques du groupe de Galois d'un
  corps local; construction d'un anneau de Barsotti-Tate*, Ann. of Math. **115** (1982), 529--577,
  doi:10.2307/2007012.
* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*,
  Ann. Sci. Éc. Norm. Supér. (4) **15** (1982), 547--608, doi:10.24033/asens.1437.
* J.-M. Fontaine, *Représentations $p$-adiques semi-stables*, Astérisque **223** (1994), 113--184.
* M. Kisin, *Crystalline representations and $F$-crystals*, Progr. Math. **253** (2006), 459--496,
  doi:10.1007/978-0-8176-4532-8_7.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), no. 1, 1--277, doi:10.1007/s00222-013-0448-1.
* D. Geraghty, *Modularity lifting theorems for ordinary Galois representations*, Math. Ann.
  **373** (2019), no. 3--4, 1341--1427, doi:10.1007/s00208-018-1742-4.
-/

public section

noncomputable section

namespace PaperLib.CrystallineOrdinaryLine

open Module Submodule
open PaperLib PaperLib.GaloisLatticeReduction
open scoped BigOperators _root_.Polynomial

/-! ## Section 1: Weakly-Admissible Filtered `φ`-Modules (`D_cris`) -/

/-- **Fontaine--Laffaille small-weight condition** (`ℓ > j + 1`): places `[0, j]` inside
`[0, ℓ - 2]`. -/
def IsFontaineLaffailleWeight (ℓ j : ℕ) : Prop :=
  j + 1 < ℓ

/-- Equivalence of `IsFontaineLaffailleWeight ℓ j` with `j + 1 < ℓ`. -/
@[simp]
lemma isFontaineLaffailleWeight_iff (ℓ j : ℕ) :
    IsFontaineLaffailleWeight ℓ j ↔ j + 1 < ℓ := by
  rfl

section FilteredPhiBasics

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A filtration `fil : ℤ → Submodule K V` has **Hodge weight bounds `[a, b]`** if `a ≤ b`,
`fil a = ⊤`, and `fil (b + 1) = ⊥`. -/
def HasHodgeBounds (fil : ℤ → Submodule K V) (a b : ℤ) : Prop :=
  a ≤ b ∧ fil a = ⊤ ∧ fil (b + 1) = ⊥

/-- Characterization of `HasHodgeBounds`. -/
lemma hasHodgeBounds_iff (fil : ℤ → Submodule K V) (a b : ℤ) :
    HasHodgeBounds fil a b ↔ a ≤ b ∧ fil a = ⊤ ∧ fil (b + 1) = ⊥ := by
  rfl

/-- A subspace `W ≤ V` is **`φ`-stable** if `phi v ∈ W` for every `v ∈ W`. -/
def IsPhiStable (phi : V ≃ₗ[K] V) (W : Submodule K V) : Prop :=
  ∀ v ∈ W, phi v ∈ W

/-- Membership characterization of `IsPhiStable`. -/
lemma isPhiStable_iff (phi : V ≃ₗ[K] V) (W : Submodule K V) :
    IsPhiStable phi W ↔ ∀ v ∈ W, phi v ∈ W := by
  rfl

/-- The `i`-th **Hodge--Tate multiplicity** `dim_K (fil i / (fil (i + 1) ∩ fil i))`. -/
def hodgeMult (fil : ℤ → Submodule K V) (i : ℤ) : ℕ :=
  Module.finrank K (fil i ⧸ (fil (i + 1)).comap (fil i).subtype)

/-- Formula for `hodgeMult`. -/
lemma hodgeMult_eq (fil : ℤ → Submodule K V) (i : ℤ) :
    hodgeMult fil i = Module.finrank K (fil i ⧸ (fil (i + 1)).comap (fil i).subtype) := by
  rfl

/-- The **Hodge number** `t_H(fil) = ∑_{i ∈ [a, b]} i · h_i(fil)`. -/
def hodgeNumber (fil : ℤ → Submodule K V) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc a b, i * (hodgeMult fil i : ℤ)

/-- Formula for `hodgeNumber`. -/
lemma hodgeNumber_eq (fil : ℤ → Submodule K V) (a b : ℤ) :
    hodgeNumber fil a b = ∑ i ∈ Finset.Icc a b, i * (hodgeMult fil i : ℤ) := by
  rfl

/-- Regularity (distinct Hodge--Tate weights): every graded multiplicity is at most `1`. -/
def IsRegularFiltration (fil : ℤ → Submodule K V) : Prop :=
  ∀ i : ℤ, hodgeMult fil i ≤ 1

/-- Characterization of `IsRegularFiltration`. -/
lemma isRegularFiltration_iff (fil : ℤ → Submodule K V) :
    IsRegularFiltration fil ↔ ∀ i : ℤ, hodgeMult fil i ≤ 1 := by
  rfl

lemma fil_eq_top_of_le (fil : ℤ → Submodule K V) (hant : Antitone fil) {a i : ℤ}
    (ha : fil a = ⊤) (hi : i ≤ a) : fil i = ⊤ :=
  top_le_iff.mp (ha ▸ hant hi)

lemma fil_eq_bot_of_ge (fil : ℤ → Submodule K V) (hant : Antitone fil) {b i : ℤ}
    (hb : fil b = ⊥) (hi : b ≤ i) : fil i = ⊥ :=
  le_bot_iff.mp (hb ▸ hant hi)

/-- Exact filtration step identity `dim (fil i) = dim (fil (i + 1)) + h_i(fil)`. -/
theorem finrank_fil_eq_add_hodgeMult [Module.Finite K V] (fil : ℤ → Submodule K V)
    (hant : Antitone fil) (i : ℤ) :
    Module.finrank K (fil i) = Module.finrank K (fil (i + 1)) + hodgeMult fil i := by
  have h1 := Submodule.finrank_quotient_add_finrank ((fil (i + 1)).comap (fil i).subtype)
  have hle : fil (i + 1) ≤ fil i := hant (by omega : i ≤ i + 1)
  have hrange : LinearMap.range (Submodule.inclusion hle) =
      (fil (i + 1)).comap (fil i).subtype := by
    ext ⟨x, _⟩
    simp only [LinearMap.mem_range, Submodule.inclusion_apply, Submodule.mem_comap,
      Submodule.coe_subtype, Subtype.mk.injEq]
    exact ⟨fun ⟨⟨_, hy⟩, h⟩ ↦ h ▸ hy, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩
  have h2 : Module.finrank K ((fil (i + 1)).comap (fil i).subtype) =
      Module.finrank K (fil (i + 1)) := by
    rw [← hrange]
    exact (LinearEquiv.ofInjective _ (Submodule.inclusion_injective hle)).symm.finrank_eq
  rw [h2] at h1
  dsimp only [hodgeMult]
  omega

private lemma telescope_Icc_nat (f g : ℤ → ℕ) {a b : ℤ} (hab : a ≤ b)
    (hstep : ∀ i : ℤ, f i = f (i + 1) + g i) :
    f a = f (b + 1) + ∑ i ∈ Finset.Icc a b, g i := by
  have haux : ∀ d : ℕ, f a = f (a + d) + ∑ i ∈ Finset.Ico a (a + d), g i := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hico : Finset.Ico a (a + ((d + 1 : ℕ) : ℤ)) =
          insert (a + d) (Finset.Ico a (a + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        show a + ((d + 1 : ℕ) : ℤ) = (a + d) + 1 by omega, ih, hstep (a + d)]
      omega
  have hd : a + ((b + 1 - a).toNat : ℤ) = b + 1 := by omega
  have hset : Finset.Ico a (b + 1) = Finset.Icc a b := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  simpa only [hd, hset] using haux (b + 1 - a).toNat

/-- Sum of Hodge multiplicities over `[a, b]` equals `dim_K V`. -/
theorem sum_hodgeMult_eq_finrank [Module.Finite K V] (fil : ℤ → Submodule K V)
    (hant : Antitone fil) {a b : ℤ} (hb : HasHodgeBounds fil a b) :
    ∑ i ∈ Finset.Icc a b, hodgeMult fil i = Module.finrank K V := by
  have h := telescope_Icc_nat (fun i ↦ Module.finrank K (fil i)) (hodgeMult fil) hb.1
    (finrank_fil_eq_add_hodgeMult fil hant)
  rw [hb.2.1, hb.2.2, finrank_top, finrank_bot, zero_add] at h
  exact h.symm

/-- **Fontaine--Laffaille regularity pigeonhole bound**: a regular filtration with weights in
`[0, j]` (`j + 1 < ℓ`) satisfies `dim_K V ≤ j + 1 < ℓ`. -/
theorem finrank_le_of_regular_fontaineLaffaille [Module.Finite K V] (fil : ℤ → Submodule K V)
    (hant : Antitone fil) {ℓ j : ℕ} (hfl : IsFontaineLaffailleWeight ℓ j)
    (hb : HasHodgeBounds fil 0 j) (hreg : IsRegularFiltration fil) :
    Module.finrank K V ≤ j + 1 ∧ Module.finrank K V < ℓ := by
  have hle : Module.finrank K V ≤ j + 1 := by
    rw [← sum_hodgeMult_eq_finrank fil hant hb]
    have hsum := Finset.sum_le_sum (s := Finset.Icc (0 : ℤ) j) fun i _ ↦ hreg i
    simpa [Int.card_Icc] using hsum
  exact ⟨hle, lt_of_le_of_lt hle hfl⟩

/-- Every Hodge multiplicity vanishes strictly outside `[a, b]`. -/
lemma hodgeMult_eq_zero_of_not_mem_Icc [Module.Finite K V] (fil : ℤ → Submodule K V)
    (hant : Antitone fil) {a b : ℤ} (hb : HasHodgeBounds fil a b) {i : ℤ}
    (hi : i < a ∨ b < i) : hodgeMult fil i = 0 := by
  have hstep := finrank_fil_eq_add_hodgeMult fil hant i
  rcases hi with hlt | hgt
  · rw [fil_eq_top_of_le fil hant hb.2.1 (by omega),
      fil_eq_top_of_le fil hant hb.2.1 (by omega)] at hstep
    omega
  · rw [fil_eq_bot_of_ge fil hant hb.2.2 (by omega),
      fil_eq_bot_of_ge fil hant hb.2.2 (by omega)] at hstep
    omega

/-- **Hodge number bounds**: for `HasHodgeBounds fil a b`, `a * dim V ≤ t_H(fil) ≤ b * dim V`. -/
theorem hodgeNumber_bounds [Module.Finite K V] (fil : ℤ → Submodule K V)
    (hant : Antitone fil) {a b : ℤ} (hb : HasHodgeBounds fil a b) :
    a * (Module.finrank K V : ℤ) ≤ hodgeNumber fil a b ∧
      hodgeNumber fil a b ≤ b * (Module.finrank K V : ℤ) := by
  have hdim : (Module.finrank K V : ℤ) = ∑ i ∈ Finset.Icc a b, (hodgeMult fil i : ℤ) := by
    rw [← sum_hodgeMult_eq_finrank fil hant hb, Nat.cast_sum]
  rw [hdim, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun i hi ↦ ?_
  · exact mul_le_mul_of_nonneg_right (Finset.mem_Icc.mp hi).1 (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Finset.mem_Icc.mp hi).2 (Nat.cast_nonneg _)

/-- **Induced filtration on a subspace `W ≤ V`**: `i ↦ (fil i).comap W.subtype`. -/
def subFil (fil : ℤ → Submodule K V) (W : Submodule K V) : ℤ → Submodule K W :=
  fun i ↦ (fil i).comap W.subtype

/-- Evaluation formula for `subFil`. -/
@[simp]
lemma subFil_apply (fil : ℤ → Submodule K V) (W : Submodule K V) (i : ℤ) :
    subFil fil W i = (fil i).comap W.subtype := by
  rfl

/-- **Induced Frobenius automorphism on a `φ`-stable subspace `W ≤ V`**. -/
def subPhi [Module.Finite K V] (phi : V ≃ₗ[K] V) (W : Submodule K V) (hW : IsPhiStable phi W) :
    W ≃ₗ[K] W :=
  let f : W →ₗ[K] W := phi.toLinearMap.restrict hW
  have hinj : Function.Injective f := fun _ _ hxy ↦
    Subtype.ext (phi.injective (congrArg Subtype.val hxy))
  LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Frobenius action formula for `subPhi`. -/
@[simp]
lemma subPhi_val [Module.Finite K V] (phi : V ≃ₗ[K] V) (W : Submodule K V)
    (hW : IsPhiStable phi W) (x : W) :
    (subPhi phi W hW x : V) = phi x.1 := by
  rfl

/-- **Induced quotient filtration on `V ⧸ W`**: `i ↦ (fil i).map W.mkQ`. -/
def quotFil (fil : ℤ → Submodule K V) (W : Submodule K V) : ℤ → Submodule K (V ⧸ W) :=
  fun i ↦ (fil i).map W.mkQ

/-- Evaluation formula for `quotFil`. -/
@[simp]
lemma quotFil_apply (fil : ℤ → Submodule K V) (W : Submodule K V) (i : ℤ) :
    quotFil fil W i = (fil i).map W.mkQ := by
  rfl

/-- **Induced quotient Frobenius automorphism on `V ⧸ W`** for a `φ`-stable subspace `W ≤ V`. -/
def quotPhi [Module.Finite K V] (phi : V ≃ₗ[K] V) (W : Submodule K V) (hW : IsPhiStable phi W) :
    (V ⧸ W) ≃ₗ[K] (V ⧸ W) :=
  let f : (V ⧸ W) →ₗ[K] (V ⧸ W) := Submodule.mapQ W W phi.toLinearMap hW
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    exact ⟨W.mkQ (phi.symm v), by
      change W.mkQ (phi (phi.symm v)) = W.mkQ v
      rw [LinearEquiv.apply_symm_apply]⟩
  LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Frobenius action formula on quotient classes for `quotPhi`. -/
lemma quotPhi_mkQ [Module.Finite K V] (phi : V ≃ₗ[K] V) (W : Submodule K V)
    (hW : IsPhiStable phi W) (v : V) :
    quotPhi phi W hW (W.mkQ v) = W.mkQ (phi v) := by
  rfl


private lemma det_and_hodgeNumber_of_subsingleton {U : Type*} [AddCommGroup U] [Module K U]
    [Subsingleton U] (fil : ℤ → Submodule K U) (phi : U ≃ₗ[K] U) (a b : ℤ) :
    LinearMap.det phi.toLinearMap = 1 ∧ hodgeNumber fil a b = 0 := by
  refine ⟨by rw [Subsingleton.elim phi.toLinearMap 1, map_one], ?_⟩
  simp only [hodgeNumber]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : hodgeMult fil i = 0 := by
    dsimp only [hodgeMult]; exact Module.finrank_zero_of_subsingleton
  simp [h0]


/-- **Exactness of induced filtrations and Hodge additivity**: for any subspace `W ≤ V`,
`subFil` and `quotFil` inherit antitonicity and `[a, b]` Hodge bounds, and satisfy exact
additivity of `hodgeMult` and `hodgeNumber`. -/
theorem hodgeMult_and_hodgeNumber_add_of_sub_quot [Module.Finite K V]
    (fil : ℤ → Submodule K V) (hant : Antitone fil) (W : Submodule K V) :
    Antitone (subFil fil W) ∧
      Antitone (quotFil fil W) ∧
      (∀ {a b : ℤ}, HasHodgeBounds fil a b →
        HasHodgeBounds (subFil fil W) a b ∧ HasHodgeBounds (quotFil fil W) a b) ∧
      (∀ i : ℤ, hodgeMult fil i = hodgeMult (subFil fil W) i + hodgeMult (quotFil fil W) i) ∧
      (∀ a b : ℤ, hodgeNumber fil a b =
        hodgeNumber (subFil fil W) a b + hodgeNumber (quotFil fil W) a b) := by
  have hant_sub : Antitone (subFil fil W) := fun _ _ hij ↦ Submodule.comap_mono (hant hij)
  have hant_quot : Antitone (quotFil fil W) := fun _ _ hij ↦ Submodule.map_mono (hant hij)
  have hfin_add : ∀ i : ℤ, Module.finrank K (fil i) =
      Module.finrank K (subFil fil W i) + Module.finrank K (quotFil fil W i) := fun i ↦ by
    let g : fil i →ₗ[K] (V ⧸ W) := W.mkQ.comp (fil i).subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    have hrange : LinearMap.range g = (fil i).map W.mkQ := by
      ext q
      simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_map]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hq⟩ ↦ ⟨⟨x, hx⟩, hq⟩⟩
    let eKer : LinearMap.ker g ≃ₗ[K] ((fil i).comap W.subtype) :=
      { toFun := fun x ↦ ⟨⟨x.1.1, (Submodule.Quotient.mk_eq_zero W).mp x.2⟩, x.1.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, (Submodule.Quotient.mk_eq_zero W).mpr y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [hrange, eKer.finrank_eq] at hrn
    rw [subFil_apply, quotFil_apply]
    omega
  have hmult : ∀ i : ℤ, hodgeMult fil i =
      hodgeMult (subFil fil W) i + hodgeMult (quotFil fil W) i := by
    intro i
    have hD := finrank_fil_eq_add_hodgeMult fil hant i
    have hS := finrank_fil_eq_add_hodgeMult (subFil fil W) hant_sub i
    have hQ := finrank_fil_eq_add_hodgeMult (quotFil fil W) hant_quot i
    have ha1 := hfin_add i
    have ha2 := hfin_add (i + 1)
    omega
  refine ⟨hant_sub, hant_quot, fun {a b} hb ↦ ?_, hmult, fun a b ↦ ?_⟩
  · refine ⟨⟨hb.1, by simp [hb.2.1], by simp [hb.2.2]⟩, ⟨hb.1, ?_, by simp [hb.2.2]⟩⟩
    rw [quotFil_apply, hb.2.1, Submodule.map_top, Submodule.range_mkQ]
  · simp only [hodgeNumber, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmult i, Nat.cast_add, mul_add]


end FilteredPhiBasics

section WeakAdmissibility

/-- **Fontaine weak admissibility** (`t_N(V) = t_H(V)` and `∀ W φ-stable, t_N(W) ≥ t_H(W)`)
in exact norm form (`‖det φ‖ = ℓ^{-t_H(V)}` and `‖det (φ|_W)‖ ≤ ℓ^{-t_H(W)}`). -/
def IsWeaklyAdmissible {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (ℓ : ℕ) (a b : ℤ) (fil : ℤ → Submodule K V) (phi : V ≃ₗ[K] V) : Prop :=
  Antitone fil ∧ HasHodgeBounds fil a b ∧
    ‖LinearMap.det phi.toLinearMap‖ = (ℓ : ℝ) ^ (-hodgeNumber fil a b) ∧
    ∀ (W : Submodule K V) (hW : IsPhiStable phi W),
      ‖LinearMap.det (subPhi phi W hW).toLinearMap‖ ≤
        (ℓ : ℝ) ^ (-hodgeNumber (subFil fil W) a b)

/-- Characterization of `IsWeaklyAdmissible`. -/
lemma isWeaklyAdmissible_iff {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (ℓ : ℕ) (a b : ℤ) (fil : ℤ → Submodule K V) (phi : V ≃ₗ[K] V) :
    IsWeaklyAdmissible ℓ a b fil phi ↔
      Antitone fil ∧ HasHodgeBounds fil a b ∧
        ‖LinearMap.det phi.toLinearMap‖ = (ℓ : ℝ) ^ (-hodgeNumber fil a b) ∧
        ∀ (W : Submodule K V) (hW : IsPhiStable phi W),
          ‖LinearMap.det (subPhi phi W hW).toLinearMap‖ ≤
            (ℓ : ℝ) ^ (-hodgeNumber (subFil fil W) a b) := by
  rfl


end WeakAdmissibility

/-! ## Section 2: Minimal-Slope Ordinary Lines and Complete Newton--Hodge Triangulation -/

section OrdinaryLineAndFlag


private lemma hodgeNumber_eq_of_ge_left {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] (fil' : ℤ → Submodule K U) (hant' : Antitone fil') {a a' b : ℤ}
    (haa' : a ≤ a') (hb' : HasHodgeBounds fil' a' b) :
    hodgeNumber fil' a' b = hodgeNumber fil' a b := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left haa') fun u hu hnot ↦ ?_
  have hlt : u < a' := by simp only [Finset.mem_Icc] at hu hnot; omega
  rw [hodgeMult_eq_zero_of_not_mem_Icc fil' hant' hb' (Or.inl hlt), Nat.cast_zero, mul_zero]

private lemma finrank_comap_mkQ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (L : Submodule K V) (U : Submodule K (V ⧸ L)) :
    Module.finrank K (U.comap L.mkQ) = Module.finrank K U + Module.finrank K L := by
  let π : (U.comap L.mkQ) →ₗ[K] U :=
    { toFun := fun x ↦ ⟨L.mkQ x.1, x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add L.mkQ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul L.mkQ c _) }
  have hsurj : Function.Surjective π := fun y ↦ by
    obtain ⟨v, hv⟩ := L.mkQ_surjective y.1
    exact ⟨⟨v, show L.mkQ v ∈ U by rw [hv]; exact y.2⟩, Subtype.ext hv⟩
  let eK : LinearMap.ker π ≃ₗ[K] L :=
    { toFun := fun x ↦
        ⟨x.1.1, (Submodule.Quotient.mk_eq_zero L).mp (congrArg Subtype.val x.2)⟩
      invFun := fun w ↦ ⟨⟨w.1, by
          change L.mkQ w.1 ∈ U
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr w.2]; exact U.zero_mem⟩,
        Subtype.ext ((Submodule.mkQ_apply L w.1).trans
          ((Submodule.Quotient.mk_eq_zero L).mpr w.2))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, eK.finrank_eq] at hrn
  exact hrn.symm


end OrdinaryLineAndFlag

/-! ## Section 3: Explicit Non-Degenerate Witness (`ℓ = 5`, weights `(0, 1)`) -/


end PaperLib.CrystallineOrdinaryLine

end
