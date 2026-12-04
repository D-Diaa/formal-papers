/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.RepresentationTheory.ClassicalGroups.HarishChandraAsymptotics.WeylIntegrality
public import Mathlib.Algebra.Lie.Classical

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Osborne's Filtered-to-Graded Enveloping Finiteness Lemma and `𝔰𝔩₂(ℂ)` Witness

Formulation and strong-induction PBW filtration proof of Osborne's enveloping finiteness lemma,
together with an unconditional Casimir–Iwasawa verification on `𝔰𝔩₂(ℂ)`, following Wallach (*Real
Reductive Groups I*, §3.7, Theorem 3.7.1) and Casselman (*Canonical extensions of Harish-Chandra
modules to representations of G*, Canad. J. Math. 41 (1989), 385–438, §2). All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* **Osborne's enveloping finiteness lemma**: `OsborneWeyl.osborneGeneratorSet`,
  `OsborneWeyl.osborneSpan`, `OsborneWeyl.IsOsborneSymbol`,
  `OsborneWeyl.mul_mem_osborneSpan_left`, `OsborneWeyl.mul_mem_osborneSpan_right`,
  `OsborneWeyl.mul_mem_osborneSpan_center_left`, `OsborneWeyl.mul_mem_osborneSpan_center_right`,
  `OsborneWeyl.pbwFiltration_le_osborneSpan`, `OsborneWeyl.mem_osborneSpan`,
  `OsborneWeyl.osborne_enveloping_finiteness`.
* **Classical `𝔰𝔩₂(ℂ)` Casimir–Iwasawa witness**: `OsborneWeyl.sl2Casimir`,
  `OsborneWeyl.sl2_iwasawa_sum_eq_top`, `OsborneWeyl.sl2Casimir_eq_sub_add_ef`,
  `OsborneWeyl.sl2Casimir_mem_center`, `OsborneWeyl.sl2_h_sq_iwasawa_decomp`,
  `OsborneWeyl.sl2_osborneSymbolData`, `OsborneWeyl.sl2_enveloping_eq_osborneSpan`.

## Source correspondence

* Blueprint companion `OsborneSpan.tex` (`\label{sec:cg-hca-osborne-span}`):
  * `\label{def:ow-osborne-symbol-data}`, `\label{lem:ow-osborne-bimodule-center}`,
    `\label{thm:ow-osborne-finiteness}` — Section 1 (`osborneGeneratorSet` through
    `osborne_enveloping_finiteness`).
  * `\label{def:ow-sl2-iwasawa-casimir}`, `\label{thm:ow-sl2-osborne-witness}` — Section 2
    (`sl2E` through `sl2_enveloping_eq_osborneSpan`).
-/

public section

namespace PaperLib.OsborneWeyl

open TauCeti.UniversalEnvelopingAlgebra

universe u

/-! ### Section 1: Osborne's Filtered-to-Graded Enveloping Finiteness Lemma -/

section OsborneLemma

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- The generator set `{u_n * f * z * u_k | u_n ∈ U(𝔫), f ∈ F, z ∈ Z₀, u_k ∈ U(𝔨)}` appearing in
Osborne's lemma. -/
@[expose] def osborneGeneratorSet (𝔫 𝔨 : LieSubalgebra ℂ 𝔤)
    (Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤))
    (F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)) :
    Set (UniversalEnvelopingAlgebra ℂ 𝔤) :=
  {u | ∃ u_n ∈ envelopingSubalgebra ℂ 𝔫,
    ∃ f ∈ F,
    ∃ z ∈ Z₀,
    ∃ u_k ∈ envelopingSubalgebra ℂ 𝔨,
      u_n * f * z * u_k = u}

@[simp]
theorem mem_osborneGeneratorSet {𝔫 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {u : UniversalEnvelopingAlgebra ℂ 𝔤} :
    u ∈ osborneGeneratorSet 𝔫 𝔨 Z₀ F ↔
      ∃ u_n ∈ envelopingSubalgebra ℂ 𝔫,
        ∃ f ∈ F,
        ∃ z ∈ Z₀,
        ∃ u_k ∈ envelopingSubalgebra ℂ 𝔨,
          u_n * f * z * u_k = u :=
  Iff.rfl

/-- The `ℂ`-submodule `∑_{f ∈ F} U(𝔫) * f * Z₀ * U(𝔨)` spanned by
`osborneGeneratorSet 𝔫 𝔨 Z₀ F`. -/
@[expose] def osborneSpan (𝔫 𝔨 : LieSubalgebra ℂ 𝔤)
    (Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤))
    (F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)) :
    Submodule ℂ (UniversalEnvelopingAlgebra ℂ 𝔤) :=
  Submodule.span ℂ (osborneGeneratorSet 𝔫 𝔨 Z₀ F)

/-- **Harish-Chandra / Osborne Graded Symbol Condition.** Packages centrality of `Z₀`, membership
`1 ∈ F`, the vector-space Iwasawa decomposition `𝔫 + 𝔞 + 𝔨 = 𝔤`, and the graded symbol decomposition
placing every homogeneous degree-`d` generator product from `𝔞` (`d ≥ 1`) inside
`(osborneSpan 𝔫 𝔨 Z₀ F ⊓ pbwFiltration ℂ 𝔤 d) + pbwFiltration ℂ 𝔤 (d - 1)`. -/
structure IsOsborneSymbol (𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤)
    (Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤))
    (F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)) : Prop where
  /-- `Z₀` lies in the center of `UniversalEnvelopingAlgebra ℂ 𝔤`. -/
  central_le : Z₀ ≤ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)
  /-- `F` contains the multiplicative identity `1`. -/
  one_mem : (1 : UniversalEnvelopingAlgebra ℂ 𝔤) ∈ F
  /-- `𝔫`, `𝔞`, and `𝔨` span `𝔤` over `ℂ`. -/
  iwasawa_span : (𝔫 : Submodule ℂ 𝔤) + (𝔞 : Submodule ℂ 𝔤) + (𝔨 : Submodule ℂ 𝔤) = ⊤
  /-- Every homogeneous degree-`d` generator product from `𝔞` (`d ≥ 1`) lies in
  `(osborneSpan 𝔫 𝔨 Z₀ F ⊓ pbwFiltration ℂ 𝔤 d) + pbwFiltration ℂ 𝔤 (d - 1)`. -/
  symbol_decomp : ∀ ⦃d : ℕ⦄, 1 ≤ d → ∀ y : Fin d → 𝔞,
    lieSubalgebraWordProd 𝔞 y ∈
      (osborneSpan 𝔫 𝔨 Z₀ F ⊓ pbwFiltration ℂ 𝔤 d) + pbwFiltration ℂ 𝔤 (d - 1)

/-- Left multiplication by an element of `envelopingSubalgebra ℂ 𝔫` preserves `osborneSpan`. -/
theorem mul_mem_osborneSpan_left {𝔫 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {u_n m : UniversalEnvelopingAlgebra ℂ 𝔤}
    (hun : u_n ∈ envelopingSubalgebra ℂ 𝔫) (hm : m ∈ osborneSpan 𝔫 𝔨 Z₀ F) :
    u_n * m ∈ osborneSpan 𝔫 𝔨 Z₀ F := by
  change m ∈ (osborneSpan 𝔫 𝔨 Z₀ F).comap (LinearMap.mulLeft ℂ u_n)
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨v_n, hvn, f, hf, z, hz, v_k, hvk, rfl⟩
  refine Submodule.subset_span
    ⟨u_n * v_n, (envelopingSubalgebra ℂ 𝔫).mul_mem hun hvn, f, hf, z, hz, v_k, hvk, ?_⟩
  simp only [LinearMap.mulLeft_apply, mul_assoc]

/-- Right multiplication by an element of `envelopingSubalgebra ℂ 𝔨` preserves `osborneSpan`. -/
theorem mul_mem_osborneSpan_right {𝔫 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {m u_k : UniversalEnvelopingAlgebra ℂ 𝔤}
    (hm : m ∈ osborneSpan 𝔫 𝔨 Z₀ F) (huk : u_k ∈ envelopingSubalgebra ℂ 𝔨) :
    m * u_k ∈ osborneSpan 𝔫 𝔨 Z₀ F := by
  change m ∈ (osborneSpan 𝔫 𝔨 Z₀ F).comap (LinearMap.mulRight ℂ u_k)
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨v_n, hvn, f, hf, z, hz, v_k, hvk, rfl⟩
  refine Submodule.subset_span
    ⟨v_n, hvn, f, hf, z, hz, v_k * u_k, (envelopingSubalgebra ℂ 𝔨).mul_mem hvk huk, ?_⟩
  simp only [LinearMap.mulRight_apply, mul_assoc]

/-- When `Z₀` is central in `UniversalEnvelopingAlgebra ℂ 𝔤`, left multiplication by `z₀ ∈ Z₀`
preserves `osborneSpan`. -/
theorem mul_mem_osborneSpan_center_left {𝔫 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    (hcent : Z₀ ≤ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤))
    {z₀ m : UniversalEnvelopingAlgebra ℂ 𝔤}
    (hz₀ : z₀ ∈ Z₀) (hm : m ∈ osborneSpan 𝔫 𝔨 Z₀ F) :
    z₀ * m ∈ osborneSpan 𝔫 𝔨 Z₀ F := by
  have hz₀_comm := Subalgebra.mem_center_iff.mp (hcent hz₀)
  change m ∈ (osborneSpan 𝔫 𝔨 Z₀ F).comap (LinearMap.mulLeft ℂ z₀)
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨v_n, hvn, f, hf, z, hz, v_k, hvk, rfl⟩
  refine Submodule.subset_span ⟨v_n, hvn, f, hf, z₀ * z, Z₀.mul_mem hz₀ hz, v_k, hvk, ?_⟩
  calc
    v_n * f * (z₀ * z) * v_k = ((v_n * f) * z₀) * z * v_k := by simp only [mul_assoc]
    _ = (z₀ * (v_n * f)) * z * v_k := by rw [hz₀_comm (v_n * f)]
    _ = z₀ * (v_n * f * z * v_k) := by simp only [mul_assoc]

/-- When `Z₀` is central in `UniversalEnvelopingAlgebra ℂ 𝔤`, right multiplication by `z₀ ∈ Z₀`
preserves `osborneSpan`. -/
theorem mul_mem_osborneSpan_center_right {𝔫 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    (hcent : Z₀ ≤ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤))
    {m z₀ : UniversalEnvelopingAlgebra ℂ 𝔤}
    (hm : m ∈ osborneSpan 𝔫 𝔨 Z₀ F) (hz₀ : z₀ ∈ Z₀) :
    m * z₀ ∈ osborneSpan 𝔫 𝔨 Z₀ F := by
  rw [Subalgebra.mem_center_iff.mp (hcent hz₀) m]
  exact mul_mem_osborneSpan_center_left hcent hz₀ hm

/-- **Filtered Form of Osborne's Lemma.** Under `IsOsborneSymbol 𝔫 𝔞 𝔨 Z₀ F`, every PBW
filtration step `pbwFiltration ℂ 𝔤 d` is contained in `osborneSpan 𝔫 𝔨 Z₀ F`. -/
theorem pbwFiltration_le_osborneSpan {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    (h : IsOsborneSymbol 𝔫 𝔞 𝔨 Z₀ F) (d : ℕ) :
    pbwFiltration ℂ 𝔤 d ≤ osborneSpan 𝔫 𝔨 Z₀ F := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      cases d with
      | zero =>
          rw [pbwFiltration_zero, Submodule.one_le]
          exact Submodule.subset_span
            ⟨1, (envelopingSubalgebra ℂ 𝔫).one_mem, 1, h.one_mem, 1, Z₀.one_mem,
              1, (envelopingSubalgebra ℂ 𝔨).one_mem, by simp⟩
      | succ m =>
          have ihm : pbwFiltration ℂ 𝔤 m ≤ osborneSpan 𝔫 𝔨 Z₀ F := ih m (Nat.lt_succ_self m)
          refine (pbwFiltration_succ_le_iwasawaFiltered_sup h.iwasawa_span m).trans (sup_le ?_ ihm)
          refine Submodule.span_le.mpr ?_
          rintro u ⟨d_n, d_a, d_k, hsum, y_n, y_a, y_k, rfl⟩
          have hun := lieSubalgebraWordProd_mem_envelopingSubalgebra 𝔫 y_n
          have huk := lieSubalgebraWordProd_mem_envelopingSubalgebra 𝔨 y_k
          cases d_a with
          | zero =>
              have hya : lieSubalgebraWordProd 𝔞 y_a = 1 := by simp [lieSubalgebraWordProd_def]
              rw [hya, mul_one]
              exact Submodule.subset_span
                ⟨lieSubalgebraWordProd 𝔫 y_n, hun, 1, h.one_mem, 1, Z₀.one_mem,
                  lieSubalgebraWordProd 𝔨 y_k, huk, by simp⟩
          | succ q =>
              obtain ⟨p, hp, r, hr, hp_add_r⟩ :=
                Submodule.mem_sup.mp (h.symbol_decomp (Nat.succ_pos q) y_a)
              rw [← hp_add_r, mul_add, add_mul]
              have hfirst := mul_mem_osborneSpan_right (mul_mem_osborneSpan_left hun hp.1) huk
              have hr_deg :
                  lieSubalgebraWordProd 𝔫 y_n * r * lieSubalgebraWordProd 𝔨 y_k ∈
                    pbwFiltration ℂ 𝔤 m := by
                have hprod := mul_mem_pbwFiltration ℂ 𝔤
                  (mul_mem_pbwFiltration ℂ 𝔤
                    (lieSubalgebraWordProd_mem_pbwFiltration 𝔫 y_n) hr)
                  (lieSubalgebraWordProd_mem_pbwFiltration 𝔨 y_k)
                have hdeg_eq : d_n + (q + 1 - 1) + d_k = m := by omega
                rwa [hdeg_eq] at hprod
              exact Submodule.add_mem _ hfirst (ihm hr_deg)

/-- Elementwise form of Osborne's lemma: under `IsOsborneSymbol 𝔫 𝔞 𝔨 Z₀ F`, every element of
`UniversalEnvelopingAlgebra ℂ 𝔤` lies in `osborneSpan 𝔫 𝔨 Z₀ F`. -/
theorem mem_osborneSpan {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    (h : IsOsborneSymbol 𝔫 𝔞 𝔨 Z₀ F) (u : UniversalEnvelopingAlgebra ℂ 𝔤) :
    u ∈ osborneSpan 𝔫 𝔨 Z₀ F := by
  obtain ⟨d, hd⟩ := exists_mem_pbwFiltration ℂ 𝔤 u
  exact pbwFiltration_le_osborneSpan h d hd

/-- **Osborne's Enveloping Finiteness Lemma.** Under the Harish-Chandra / Osborne graded symbol
condition `IsOsborneSymbol 𝔫 𝔞 𝔨 Z₀ F`, `UniversalEnvelopingAlgebra ℂ 𝔤` equals the `ℂ`-span of
`{u_n * f * z * u_k | u_n ∈ U(𝔫), f ∈ F, z ∈ Z₀, u_k ∈ U(𝔨)}`. -/
theorem osborne_enveloping_finiteness {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    {Z₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)}
    {F : Finset (UniversalEnvelopingAlgebra ℂ 𝔤)}
    (h : IsOsborneSymbol 𝔫 𝔞 𝔨 Z₀ F) :
    osborneSpan 𝔫 𝔨 Z₀ F = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ mem_osborneSpan h u

end OsborneLemma

/-! ### Section 2: Classical `𝔰𝔩₂(ℂ)` Casimir–Iwasawa Witness for Osborne's Lemma -/

section Sl2OsborneWitness

/-- Upper nilpotent generator `e = E_{01}` in `𝔰𝔩₂(ℂ)`. -/
@[expose] def sl2E : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LieAlgebra.SpecialLinear.single (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one 1

/-- Lower nilpotent generator `f = E_{10}` in `𝔰𝔩₂(ℂ)`. -/
@[expose] def sl2F : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LieAlgebra.SpecialLinear.single (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm 1

/-- Diagonal Cartan generator `h = E_{00} - E_{11}` in `𝔰𝔩₂(ℂ)`. -/
@[expose] def sl2H : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) (1 : Fin 2) 1

/-- Compact Iwasawa generator `k = e - f` in `𝔰𝔩₂(ℂ)`. -/
@[expose] def sl2K : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  sl2E - sl2F

/-- Nilpotent Iwasawa Lie subalgebra `𝔫 = ℂ · e` of `𝔰𝔩₂(ℂ)`. -/
@[expose] def sl2NSubalgebra : LieSubalgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) where
  toSubmodule := Submodule.span ℂ {sl2E}
  lie_mem' {a b} ha hb := by
    change a ∈ Submodule.span ℂ {sl2E} at ha
    change b ∈ Submodule.span ℂ {sl2E} at hb
    obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp

/-- Abelian Iwasawa Cartan subalgebra `𝔞 = ℂ · h` of `𝔰𝔩₂(ℂ)`. -/
@[expose] def sl2ASubalgebra : LieSubalgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) where
  toSubmodule := Submodule.span ℂ {sl2H}
  lie_mem' {a b} ha hb := by
    change a ∈ Submodule.span ℂ {sl2H} at ha
    change b ∈ Submodule.span ℂ {sl2H} at hb
    obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp

/-- Compact Iwasawa Lie subalgebra `𝔨 = ℂ · (e - f)` of `𝔰𝔩₂(ℂ)`. -/
@[expose] def sl2KSubalgebra : LieSubalgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) where
  toSubmodule := Submodule.span ℂ {sl2K}
  lie_mem' {a b} ha hb := by
    change a ∈ Submodule.span ℂ {sl2K} at ha
    change b ∈ Submodule.span ℂ {sl2K} at hb
    obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp

/-- The quadratic Casimir element `Ω = h² + 2h + 4fe` in
`UniversalEnvelopingAlgebra ℂ (𝔰𝔩₂(ℂ))`. -/
@[expose] noncomputable def sl2Casimir :
    UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  let E := UniversalEnvelopingAlgebra.ι ℂ sl2E
  let Fop := UniversalEnvelopingAlgebra.ι ℂ sl2F
  let H := UniversalEnvelopingAlgebra.ι ℂ sl2H
  H ^ 2 + (2 : ℂ) • H + (4 : ℂ) • (Fop * E)

/-- Polynomial central subalgebra `Z₀ = ℂ[Ω]` generated by `sl2Casimir`. -/
@[expose] noncomputable def sl2CasimirSubalgebra :
    Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :=
  Algebra.adjoin ℂ {sl2Casimir}

/-- Two-element Weyl-lift subset `F = {1, ι(h)}` for `𝔰𝔩₂(ℂ)`. -/
@[expose] noncomputable def sl2OsborneFinset :
    Finset (UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) := by
  classical
  exact {1, UniversalEnvelopingAlgebra.ι ℂ sl2H}

private theorem sl2_ext_entries {A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ}
    (h00 : A.val 0 0 = B.val 0 0) (h01 : A.val 0 1 = B.val 0 1)
    (h10 : A.val 1 0 = B.val 1 0) (h11 : A.val 1 1 = B.val 1 1) : A = B := by
  apply Subtype.ext
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem sl2_bracket_ef : ⁅sl2E, sl2F⁆ = sl2H := by
  refine sl2_ext_entries ?_ ?_ ?_ ?_
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2E, sl2F, sl2H]
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2E, sl2F, sl2H]
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2E, sl2F, sl2H]
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2E, sl2F, sl2H]

private theorem sl2_bracket_he : ⁅sl2H, sl2E⁆ = (2 : ℂ) • sl2E := by
  refine sl2_ext_entries ?_ ?_ ?_ ?_
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2E]
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2E, Matrix.mul_apply]
    norm_num
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2E]
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2E]

private theorem sl2_bracket_hf : ⁅sl2H, sl2F⁆ = (-2 : ℂ) • sl2F := by
  refine sl2_ext_entries ?_ ?_ ?_ ?_
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2F]
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2F]
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2F, Matrix.mul_apply]
    norm_num
  · rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [sl2H, sl2F]

private theorem sl2_elem_decomp (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    A = A.val 0 0 • sl2H + A.val 0 1 • sl2E + A.val 1 0 • sl2F := by
  have htr : Matrix.trace A.val = 0 := LinearMap.mem_ker.mp A.2
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply] at htr
  have h11 : A.val 1 1 = -A.val 0 0 := eq_neg_of_add_eq_zero_right htr
  refine sl2_ext_entries ?_ ?_ ?_ ?_
  · simp [sl2H, sl2E, sl2F]
  · simp [sl2H, sl2E, sl2F]
  · simp [sl2H, sl2E, sl2F]
  · simp [sl2H, sl2E, sl2F, h11]

/-- Vector-space Iwasawa decomposition `𝔫 + 𝔞 + 𝔨 = 𝔰𝔩₂(ℂ)`. -/
theorem sl2_iwasawa_sum_eq_top :
    (sl2NSubalgebra : Submodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) +
      (sl2ASubalgebra : Submodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) +
      (sl2KSubalgebra : Submodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hA : A = (A.val 0 1 + A.val 1 0) • sl2E + A.val 0 0 • sl2H + (-A.val 1 0) • sl2K := by
    conv_lhs => rw [sl2_elem_decomp A]
    simp only [sl2K]
    module
  rw [hA]
  have hn : sl2E ∈ (sl2NSubalgebra : Submodule ℂ _) := Submodule.subset_span (Set.mem_singleton _)
  have ha : sl2H ∈ (sl2ASubalgebra : Submodule ℂ _) := Submodule.subset_span (Set.mem_singleton _)
  have hk : sl2K ∈ (sl2KSubalgebra : Submodule ℂ _) := Submodule.subset_span (Set.mem_singleton _)
  exact Submodule.add_mem _
    (Submodule.mem_sup_left
      (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ hn))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ ha))))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ hk))

private theorem sl2_ι_bracket (x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x =
      UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ :=
  TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie (AlgHom.id ℂ _) x y

/-- Equivalent expression `Ω = h² - 2h + 4ef` for the `𝔰𝔩₂(ℂ)` Casimir element. -/
theorem sl2Casimir_eq_sub_add_ef :
    sl2Casimir =
      (UniversalEnvelopingAlgebra.ι ℂ sl2H) ^ 2 -
        (2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ sl2H +
        (4 : ℂ) •
          (UniversalEnvelopingAlgebra.ι ℂ sl2E * UniversalEnvelopingAlgebra.ι ℂ sl2F) := by
  have hef := sl2_bracket_ef ▸ sl2_ι_bracket sl2E sl2F
  have hfe : UniversalEnvelopingAlgebra.ι ℂ sl2F * UniversalEnvelopingAlgebra.ι ℂ sl2E =
      UniversalEnvelopingAlgebra.ι ℂ sl2E * UniversalEnvelopingAlgebra.ι ℂ sl2F -
        UniversalEnvelopingAlgebra.ι ℂ sl2H := by
    rw [← hef]
    abel
  dsimp [sl2Casimir]
  rw [hfe, smul_sub]
  module

private theorem sq_mul_of_comm_smul {A : Type*} [Ring A] [Algebra ℂ A] (H X : A) (c : ℂ)
    (h : H * X = X * H + c • X) :
    H ^ 2 * X = X * H ^ 2 + (2 * c) • (X * H) + (c ^ 2) • X := by
  calc
    H ^ 2 * X = H * (H * X) := by noncomm_ring
    _ = H * (X * H + c • X) := by rw [h]
    _ = (X * H + c • X) * H + c • (X * H + c • X) := by
      rw [mul_add, mul_smul_comm, ← mul_assoc, h]
    _ = X * H ^ 2 + (2 * c) • (X * H) + (c ^ 2) • X := by
      rw [add_mul, smul_mul_assoc, smul_add, smul_smul, mul_assoc, ← sq, ← sq, two_mul, add_smul]
      abel

/-- The Casimir element `sl2Casimir` lies in the center of
`UniversalEnvelopingAlgebra ℂ (𝔰𝔩₂(ℂ))`. -/
theorem sl2Casimir_mem_center :
    sl2Casimir ∈
      Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) := by
  let E := UniversalEnvelopingAlgebra.ι ℂ sl2E
  let Fop := UniversalEnvelopingAlgebra.ι ℂ sl2F
  let H := UniversalEnvelopingAlgebra.ι ℂ sl2H
  have hef : Fop * E = E * Fop - H := by
    have h := sl2_bracket_ef ▸ sl2_ι_bracket sl2E sl2F
    dsimp [E, Fop, H]
    rw [← h]
    abel
  have hhe : H * E = E * H + (2 : ℂ) • E := by
    have h := sl2_ι_bracket sl2H sl2E
    rw [sl2_bracket_he, map_smul] at h
    dsimp [E, H]
    rw [← h]
    abel
  have hhf : H * Fop = Fop * H + (-2 : ℂ) • Fop := by
    have h := sl2_ι_bracket sl2H sl2F
    rw [sl2_bracket_hf, map_smul] at h
    dsimp [Fop, H]
    rw [← h]
    abel
  have hcommE : Commute sl2Casimir E := by
    change (H ^ 2 + (2 : ℂ) • H + (4 : ℂ) • (Fop * E)) * E =
      E * (H ^ 2 + (2 : ℂ) • H + (4 : ℂ) • (Fop * E))
    have hHE2 := sq_mul_of_comm_smul H E 2 hhe
    have hFEE : (Fop * E) * E = E * Fop * E - E * H - (2 : ℂ) • E := by
      rw [hef, sub_mul, hhe]
      abel
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hHE2, hhe, hFEE,
      mul_add, mul_add, mul_smul_comm, mul_smul_comm]
    norm_num
    simp only [mul_assoc]
    module
  have hcommF : Commute sl2Casimir Fop := by
    change sl2Casimir * Fop = Fop * sl2Casimir
    rw [sl2Casimir_eq_sub_add_ef]
    change (H ^ 2 - (2 : ℂ) • H + (4 : ℂ) • (E * Fop)) * Fop =
      Fop * (H ^ 2 - (2 : ℂ) • H + (4 : ℂ) • (E * Fop))
    have hHF2 := sq_mul_of_comm_smul H Fop (-2) hhf
    have hef' : E * Fop = Fop * E + H := by
      rw [hef]
      abel
    have hEFF : (E * Fop) * Fop = Fop * E * Fop + Fop * H + (-2 : ℂ) • Fop := by
      rw [hef', add_mul, hhf, add_assoc]
    rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, hHF2, hhf, hEFF,
      mul_add, mul_sub, mul_smul_comm, mul_smul_comm]
    norm_num
    simp only [mul_assoc]
    module
  have hcommH : Commute sl2Casimir H := by
    change (H ^ 2 + (2 : ℂ) • H + (4 : ℂ) • (Fop * E)) * H =
      H * (H ^ 2 + (2 : ℂ) • H + (4 : ℂ) • (Fop * E))
    have heh : E * H = H * E - (2 : ℂ) • E := by
      rw [hhe]
      abel
    have hfh : Fop * H - (2 : ℂ) • Fop = H * Fop := by
      rw [hhf, neg_smul]
      abel
    have hFEH : (Fop * E) * H = H * (Fop * E) := by
      calc
        (Fop * E) * H = Fop * (H * E - (2 : ℂ) • E) := by rw [mul_assoc, heh]
        _ = (Fop * H - (2 : ℂ) • Fop) * E := by
          rw [mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc, mul_assoc]
        _ = H * (Fop * E) := by rw [hfh, mul_assoc]
    have hH3 : H ^ 2 * H = H * H ^ 2 := by noncomm_ring
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hFEH, hH3,
      mul_add, mul_add, mul_smul_comm, mul_smul_comm]
  refine Subalgebra.mem_center_iff.mpr fun u ↦ ?_
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (adjoin_range_ι ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ▸ Algebra.mem_top) ?_).symm
  rintro _ ⟨A, rfl⟩
  rw [sl2_elem_decomp A, map_add, map_add, map_smul, map_smul, map_smul]
  exact ((hcommH.smul_right _).add_right (hcommE.smul_right _)).add_right
    (hcommF.smul_right _)

/-- Explicit `𝔰𝔩₂(ℂ)` Iwasawa decomposition of `h²` via the Casimir element `Ω`, `2h`, `e²`, and
`e(e - f)`: `h² = Ω + 2h - 4e² + 4ek`. -/
theorem sl2_h_sq_iwasawa_decomp :
    (UniversalEnvelopingAlgebra.ι ℂ sl2H) ^ 2 =
      sl2Casimir + (2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ sl2H -
        (4 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ sl2E) ^ 2 +
        (4 : ℂ) •
          (UniversalEnvelopingAlgebra.ι ℂ sl2E * UniversalEnvelopingAlgebra.ι ℂ sl2K) := by
  have hk : UniversalEnvelopingAlgebra.ι ℂ sl2K =
      UniversalEnvelopingAlgebra.ι ℂ sl2E - UniversalEnvelopingAlgebra.ι ℂ sl2F := by
    simp [sl2K]
  rw [sl2Casimir_eq_sub_add_ef, hk, mul_sub]
  simp only [sq]
  module

private theorem pow_ι_comm_mem_pbwFiltration {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (x y : 𝔤) :
    ∀ k : ℕ,
      (UniversalEnvelopingAlgebra.ι ℂ x) ^ k * UniversalEnvelopingAlgebra.ι ℂ y -
        UniversalEnvelopingAlgebra.ι ℂ y * (UniversalEnvelopingAlgebra.ι ℂ x) ^ k ∈
      pbwFiltration ℂ 𝔤 k
  | 0 => by
      simp only [pow_zero, one_mul, mul_one, sub_self]
      exact (pbwFiltration ℂ 𝔤 0).zero_mem
  | k + 1 => by
      let X := UniversalEnvelopingAlgebra.ι ℂ x
      let Y := UniversalEnvelopingAlgebra.ι ℂ y
      have hsplit : X ^ (k + 1) * Y - Y * X ^ (k + 1) =
          X * (X ^ k * Y - Y * X ^ k) + (X * Y - Y * X) * X ^ k := by
        rw [pow_succ' X k]
        noncomm_ring
      rw [hsplit]
      have h1 : X * (X ^ k * Y - Y * X ^ k) ∈ pbwFiltration ℂ 𝔤 (k + 1) := by
        simpa only [Nat.add_comm 1 k] using
          mul_mem_pbwFiltration ℂ 𝔤 (ι_mem_pbwFiltration_one ℂ 𝔤 x)
            (pow_ι_comm_mem_pbwFiltration x y k)
      have hxy : X * Y - Y * X = UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ :=
        TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie (AlgHom.id ℂ _) x y
      have h2 : (X * Y - Y * X) * X ^ k ∈ pbwFiltration ℂ 𝔤 (k + 1) := by
        rw [hxy]
        simpa only [Nat.add_comm 1 k] using
          mul_mem_pbwFiltration ℂ 𝔤 (ι_mem_pbwFiltration_one ℂ 𝔤 ⁅x, y⁆)
            (ι_pow_mem_pbwFiltration ℂ 𝔤 x k)
      exact Submodule.add_mem _ h1 h2

private theorem sl2Casimir_mem_pbwFiltration_two :
    sl2Casimir ∈ pbwFiltration ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) 2 := by
  dsimp [sl2Casimir]
  refine Submodule.add_mem _ (Submodule.add_mem _ (ι_pow_mem_pbwFiltration ℂ _ sl2H 2) ?_) ?_
  · exact Submodule.smul_mem _ _
      (pbwFiltration_mono ℂ _ (by omega : 1 ≤ 2) (ι_mem_pbwFiltration_one ℂ _ sl2H))
  · exact Submodule.smul_mem _ _ (mul_mem_pbwFiltration ℂ _
      (ι_mem_pbwFiltration_one ℂ _ sl2F) (ι_mem_pbwFiltration_one ℂ _ sl2E))

private theorem sandwich_sl2_osborne {k d_n d_z d_k : ℕ} (hk : 1 ≤ k)
    (hdeg : d_n + d_z + d_k = 2)
    {u_n x z u_k : UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)}
    (hun : u_n ∈ envelopingSubalgebra ℂ sl2NSubalgebra)
    (hun_d : u_n ∈ pbwFiltration ℂ _ d_n)
    (hz : z ∈ sl2CasimirSubalgebra) (hz_d : z ∈ pbwFiltration ℂ _ d_z)
    (huk : u_k ∈ envelopingSubalgebra ℂ sl2KSubalgebra)
    (huk_d : u_k ∈ pbwFiltration ℂ _ d_k)
    (hx : x ∈
      (osborneSpan sl2NSubalgebra sl2KSubalgebra sl2CasimirSubalgebra sl2OsborneFinset ⊓
        pbwFiltration ℂ _ k) + pbwFiltration ℂ _ (k - 1)) :
    u_n * x * z * u_k ∈
      (osborneSpan sl2NSubalgebra sl2KSubalgebra sl2CasimirSubalgebra sl2OsborneFinset ⊓
        pbwFiltration ℂ _ (k + 2)) + pbwFiltration ℂ _ (k + 1) := by
  have hcent : sl2CasimirSubalgebra ≤ Subalgebra.center ℂ _ := by
    rw [sl2CasimirSubalgebra, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact sl2Casimir_mem_center
  obtain ⟨m, hm, r, hr, rfl⟩ := Submodule.mem_sup.mp hx
  have hsplit : u_n * (m + r) * z * u_k = u_n * m * z * u_k + u_n * r * z * u_k := by
    noncomm_ring
  rw [hsplit]
  have hm_M := mul_mem_osborneSpan_right
    (mul_mem_osborneSpan_center_right hcent (mul_mem_osborneSpan_left hun hm.1) hz) huk
  have hm_F : u_n * m * z * u_k ∈ pbwFiltration ℂ _ (k + 2) := by
    have hp := mul_mem_pbwFiltration ℂ _
      (mul_mem_pbwFiltration ℂ _ (mul_mem_pbwFiltration ℂ _ hun_d hm.2) hz_d) huk_d
    have heq : d_n + k + d_z + d_k = k + 2 := by omega
    rwa [heq] at hp
  have hr_F : u_n * r * z * u_k ∈ pbwFiltration ℂ _ (k + 1) := by
    have hp := mul_mem_pbwFiltration ℂ _
      (mul_mem_pbwFiltration ℂ _ (mul_mem_pbwFiltration ℂ _ hun_d hr) hz_d) huk_d
    have heq : d_n + (k - 1) + d_z + d_k = k + 1 := by omega
    rwa [heq] at hp
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hm_M, hm_F⟩) (Submodule.mem_sup_right hr_F)

private theorem sl2_h_pow_mem_osborne (d : ℕ) (hd : 1 ≤ d) :
    (UniversalEnvelopingAlgebra.ι ℂ sl2H) ^ d ∈
      (osborneSpan sl2NSubalgebra sl2KSubalgebra sl2CasimirSubalgebra sl2OsborneFinset ⊓
        pbwFiltration ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) d) +
        pbwFiltration ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (d - 1) := by
  let M := osborneSpan sl2NSubalgebra sl2KSubalgebra sl2CasimirSubalgebra sl2OsborneFinset
  let FStep := pbwFiltration ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
  let E := UniversalEnvelopingAlgebra.ι ℂ sl2E
  let H := UniversalEnvelopingAlgebra.ι ℂ sl2H
  let K := UniversalEnvelopingAlgebra.ι ℂ sl2K
  have hone_F : (1 : UniversalEnvelopingAlgebra ℂ _) ∈ sl2OsborneFinset := by
    classical
    simp [sl2OsborneFinset]
  have hH_F : H ∈ sl2OsborneFinset := by
    classical
    simp [sl2OsborneFinset, H]
  have hE_mem : E ∈ envelopingSubalgebra ℂ sl2NSubalgebra :=
    ι_mem_envelopingSubalgebra ℂ (show sl2E ∈ sl2NSubalgebra from
      Submodule.subset_span (Set.mem_singleton _))
  have hK_mem : K ∈ envelopingSubalgebra ℂ sl2KSubalgebra :=
    ι_mem_envelopingSubalgebra ℂ (show sl2K ∈ sl2KSubalgebra from
      Submodule.subset_span (Set.mem_singleton _))
  have hCas_mem : sl2Casimir ∈ sl2CasimirSubalgebra := Algebra.subset_adjoin rfl
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      rcases eq_or_lt_of_le hd with rfl | hd_gt1
      · refine Submodule.mem_sup_left ⟨?_, ?_⟩
        · rw [pow_one]
          exact Submodule.subset_span
            ⟨1, (envelopingSubalgebra ℂ _).one_mem, H, hH_F, 1, sl2CasimirSubalgebra.one_mem,
              1, (envelopingSubalgebra ℂ _).one_mem, by simp [H]⟩
        · rw [pow_one]
          exact ι_mem_pbwFiltration_one ℂ _ sl2H
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_gt1) with rfl | hd_gt2
        · let m₂ := sl2Casimir - (4 : ℂ) • E ^ 2 + (4 : ℂ) • (E * K)
          have t1 : sl2Casimir ∈ M := Submodule.subset_span
            ⟨1, (envelopingSubalgebra ℂ _).one_mem, 1, hone_F, sl2Casimir, hCas_mem,
              1, (envelopingSubalgebra ℂ _).one_mem, by simp⟩
          have t2 : E ^ 2 ∈ M := Submodule.subset_span
            ⟨E ^ 2, (envelopingSubalgebra ℂ _).pow_mem hE_mem 2, 1, hone_F,
              1, sl2CasimirSubalgebra.one_mem, 1, (envelopingSubalgebra ℂ _).one_mem, by simp⟩
          have t3 : E * K ∈ M := Submodule.subset_span
            ⟨E, hE_mem, 1, hone_F, 1, sl2CasimirSubalgebra.one_mem, K, hK_mem, by simp⟩
          have hm₂_M : m₂ ∈ M := Submodule.add_mem _
            (Submodule.sub_mem _ t1 (Submodule.smul_mem _ _ t2)) (Submodule.smul_mem _ _ t3)
          have hm₂_F : m₂ ∈ FStep 2 := Submodule.add_mem _
            (Submodule.sub_mem _ sl2Casimir_mem_pbwFiltration_two
              (Submodule.smul_mem _ _ (ι_pow_mem_pbwFiltration ℂ _ sl2E 2)))
            (Submodule.smul_mem _ _ (mul_mem_pbwFiltration ℂ _
              (ι_mem_pbwFiltration_one ℂ _ sl2E) (ι_mem_pbwFiltration_one ℂ _ sl2K)))
          have hH2_eq : H ^ 2 = m₂ + (2 : ℂ) • H := by
            dsimp [H, E, K, m₂]
            rw [sl2_h_sq_iwasawa_decomp]
            abel
          rw [hH2_eq]
          exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hm₂_M, hm₂_F⟩)
            (Submodule.mem_sup_right (Submodule.smul_mem _ _ (ι_mem_pbwFiltration_one ℂ _ sl2H)))
        · let k := d - 2
          have hk_ge1 : 1 ≤ k := by omega
          have ihk := ih k (by omega) hk_ge1
          have s1 := sandwich_sl2_osborne hk_ge1 (show 0 + 2 + 0 = 2 from rfl)
            (envelopingSubalgebra ℂ _).one_mem (one_mem_pbwFiltration ℂ _ 0)
            hCas_mem sl2Casimir_mem_pbwFiltration_two
            (envelopingSubalgebra ℂ _).one_mem (one_mem_pbwFiltration ℂ _ 0) ihk
          have s2 := sandwich_sl2_osborne hk_ge1 (show 2 + 0 + 0 = 2 from rfl)
            ((envelopingSubalgebra ℂ _).pow_mem hE_mem 2) (ι_pow_mem_pbwFiltration ℂ _ sl2E 2)
            sl2CasimirSubalgebra.one_mem (one_mem_pbwFiltration ℂ _ 0)
            (envelopingSubalgebra ℂ _).one_mem (one_mem_pbwFiltration ℂ _ 0) ihk
          have s3 := sandwich_sl2_osborne hk_ge1 (show 1 + 0 + 1 = 2 from rfl)
            hE_mem (ι_mem_pbwFiltration_one ℂ _ sl2E)
            sl2CasimirSubalgebra.one_mem (one_mem_pbwFiltration ℂ _ 0)
            hK_mem (ι_mem_pbwFiltration_one ℂ _ sl2K) ihk
          simp only [one_mul, mul_one] at s1 s2 s3
          have hcomm_E2 : H ^ k * E ^ 2 - E ^ 2 * H ^ k ∈ FStep (k + 1) := by
            have hsplit : H ^ k * E ^ 2 - E ^ 2 * H ^ k =
                (H ^ k * E - E * H ^ k) * E + E * (H ^ k * E - E * H ^ k) := by noncomm_ring
            rw [hsplit]
            have hc := pow_ι_comm_mem_pbwFiltration sl2H sl2E k
            refine Submodule.add_mem _
              (mul_mem_pbwFiltration ℂ _ hc (ι_mem_pbwFiltration_one ℂ _ sl2E)) ?_
            simpa only [Nat.add_comm 1 k] using
              mul_mem_pbwFiltration ℂ _ (ι_mem_pbwFiltration_one ℂ _ sl2E) hc
          have hcomm_EK : H ^ k * (E * K) - E * H ^ k * K ∈ FStep (k + 1) := by
            have hsplit : H ^ k * (E * K) - E * H ^ k * K = (H ^ k * E - E * H ^ k) * K := by
              noncomm_ring
            rw [hsplit]
            exact mul_mem_pbwFiltration ℂ _
              (pow_ι_comm_mem_pbwFiltration sl2H sl2E k) (ι_mem_pbwFiltration_one ℂ _ sl2K)
          let Sub := (M ⊓ FStep (k + 2)) + FStep (k + 1)
          have hrem : (2 : ℂ) • H ^ (k + 1) - (4 : ℂ) • (H ^ k * E ^ 2 - E ^ 2 * H ^ k) +
              (4 : ℂ) • (H ^ k * (E * K) - E * H ^ k * K) ∈ Sub :=
            Submodule.mem_sup_right (Submodule.add_mem _
              (Submodule.sub_mem _
                (Submodule.smul_mem _ _ (ι_pow_mem_pbwFiltration ℂ _ sl2H (k + 1)))
                (Submodule.smul_mem _ _ hcomm_E2))
              (Submodule.smul_mem _ _ hcomm_EK))
          have hsum_mem : H ^ k * sl2Casimir - (4 : ℂ) • (E ^ 2 * H ^ k) +
              (4 : ℂ) • (E * H ^ k * K) +
              ((2 : ℂ) • H ^ (k + 1) - (4 : ℂ) • (H ^ k * E ^ 2 - E ^ 2 * H ^ k) +
                (4 : ℂ) • (H ^ k * (E * K) - E * H ^ k * K)) ∈ Sub :=
            Submodule.add_mem _
              (Submodule.add_mem _
                (Submodule.sub_mem _ s1 (Submodule.smul_mem _ _ s2))
                (Submodule.smul_mem _ _ s3))
              hrem
          have hpow_eq : H ^ (k + 2) =
              H ^ k * sl2Casimir - (4 : ℂ) • (E ^ 2 * H ^ k) + (4 : ℂ) • (E * H ^ k * K) +
              ((2 : ℂ) • H ^ (k + 1) - (4 : ℂ) • (H ^ k * E ^ 2 - E ^ 2 * H ^ k) +
                (4 : ℂ) • (H ^ k * (E * K) - E * H ^ k * K)) := by
            have hH2 : H ^ 2 = sl2Casimir + (2 : ℂ) • H - (4 : ℂ) • E ^ 2 + (4 : ℂ) • (E * K) :=
              sl2_h_sq_iwasawa_decomp
            have hHk1 : H ^ k * H = H ^ (k + 1) := (pow_succ H k).symm
            calc
              H ^ (k + 2) = H ^ k * H ^ 2 := pow_add H k 2
              _ = H ^ k * (sl2Casimir + (2 : ℂ) • H - (4 : ℂ) • E ^ 2 + (4 : ℂ) • (E * K)) := by
                rw [hH2]
              _ = H ^ k * sl2Casimir + (2 : ℂ) • H ^ (k + 1) -
                  (4 : ℂ) • (H ^ k * E ^ 2) + (4 : ℂ) • (H ^ k * (E * K)) := by
                rw [mul_add, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hHk1]
              _ = _ := by module
          have hd_eq : d = k + 2 := by omega
          rw [hd_eq, Nat.add_sub_assoc (by omega : 1 ≤ 2), hpow_eq]
          exact hsum_mem

private theorem sl2_word_prod_eq_smul_pow :
    ∀ {d : ℕ} (y : Fin d → sl2ASubalgebra),
      ∃ c : ℂ, lieSubalgebraWordProd sl2ASubalgebra y =
        c • (UniversalEnvelopingAlgebra.ι ℂ sl2H) ^ d
  | 0, y => ⟨1, by simp [lieSubalgebraWordProd_def]⟩
  | d + 1, y => by
      have hy0 : (y 0 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ∈ Submodule.span ℂ {sl2H} :=
        (y 0).2
      rw [Submodule.mem_span_singleton] at hy0
      obtain ⟨c₀, hc₀⟩ := hy0
      obtain ⟨c', hc'⟩ := sl2_word_prod_eq_smul_pow (fun i : Fin d ↦ y i.succ)
      refine ⟨c₀ * c', ?_⟩
      rw [lieSubalgebraWordProd_def, List.ofFn_succ, List.prod_cons, ← lieSubalgebraWordProd_def,
        hc', ← hc₀, map_smul, smul_mul_smul_comm, pow_succ']

/-- Unconditional instantiation of `IsOsborneSymbol` on `𝔰𝔩₂(ℂ)` for the Iwasawa subalgebras
`𝔫 = ℂe`, `𝔞 = ℂh`, `𝔨 = ℂ(e - f)`, Casimir subalgebra `ℂ[Ω]`, and Weyl lift `{1, h}`. -/
theorem sl2_osborneSymbolData :
    IsOsborneSymbol sl2NSubalgebra sl2ASubalgebra sl2KSubalgebra
      sl2CasimirSubalgebra sl2OsborneFinset where
  central_le := by
    rw [sl2CasimirSubalgebra, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact sl2Casimir_mem_center
  one_mem := by
    classical
    simp [sl2OsborneFinset]
  iwasawa_span := sl2_iwasawa_sum_eq_top
  symbol_decomp d hd y := by
    obtain ⟨c, hc⟩ := sl2_word_prod_eq_smul_pow y
    rw [hc]
    exact Submodule.smul_mem _ c (sl2_h_pow_mem_osborne d hd)

/-- Concrete `𝔰𝔩₂(ℂ)` instance of Osborne's enveloping finiteness theorem:
`U(𝔰𝔩₂(ℂ)) = osborneSpan sl2NSubalgebra sl2KSubalgebra ℂ[Ω] {1, h}`. -/
theorem sl2_enveloping_eq_osborneSpan :
    osborneSpan sl2NSubalgebra sl2KSubalgebra sl2CasimirSubalgebra sl2OsborneFinset = ⊤ :=
  osborne_enveloping_finiteness sl2_osborneSymbolData

end Sl2OsborneWitness

end PaperLib.OsborneWeyl
