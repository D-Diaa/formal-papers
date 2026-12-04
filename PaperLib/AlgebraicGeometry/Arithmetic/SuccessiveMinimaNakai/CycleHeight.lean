/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.Order.KrullDimension
public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import PaperLib.AlgebraicGeometry.Analytification.Affine
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Adelic Cycle Heights, Codimension Filtration, and Algebraic Successive Minima

This module develops the scheme-theoretic and arithmetic-Chow foundations of normalized adelic
heights of closed algebraic subvarieties and Zhang's successive minima `e₁ ≥ e₂ ≥ ⋯ ≥ e_{d+1}`:

1. **Absolute Weil heights and Northcott finiteness**: `absWeilMulHeight` and `absWeilLogHeight`
   on linear projectivizations `ℙ F (ι → F)` over algebraic extensions `F / ℚ`, comparison with
   relative heights over number fields `K`, and Northcott finiteness.
2. **Zariski-generic thresholds and essential minimum**: `zariskiGenericThresholds`,
   `zariskiEssentialMinimum`, Northcott threshold divergence, and the Bogomolov non-density
   criterion `0 < μ^{ess}(S, h)`.
3. **Codimension filtration and algebraic successive minima**: `codimGeCloseds`, `openComplInf`,
   `successiveMinimumEReal`, and `successiveMinimum`, including antitonicity
   `e₁ ≥ e₂ ≥ ⋯ ≥ e_{d+1}`, identification of `e_{d+1}` with the global infimum, identification
   of `e₁` with `zariskiEssentialMinimum`, shift covariance, positive homogeneity, pullback
   functoriality, and Noetherian essential-to-absolute positivity.
4. **Normalized arithmetic height of closed subvarieties**: `normalizedArithHeight` on
   arithmetic cycle intersections and `chowNormalizedArithHeight` in any `IsArithmeticChowRing`,
   together with constant-metric shift invariance, scaling homogeneity, numerical equivalence
   invariance, morphism pullback functoriality, and concrete projective Chow model evaluation.

## Main definitions

- `PaperLib.AlgebraicGeometry.SuccessiveMinima.absWeilMulHeight`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.absWeilLogHeight`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.zariskiGenericThresholds`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.zariskiEssentialMinimum`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.codimGeCloseds`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.openComplInf`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.successiveMinimumEReal`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.successiveMinimum`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.normalizedArithHeight`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.chowNormalizedArithHeight`

## Main results

- `PaperLib.AlgebraicGeometry.SuccessiveMinima.finite_absWeilMulHeight_le`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.finite_absWeilLogHeight_le`
- `zero_lt_zariskiEssentialMinimum_iff_exists_closed_ne_top`
- `successiveMinimumEReal_antitone`, `successiveMinimum_antitone`,
  `successiveMinimum_succ_eq_sInf`, `successiveMinimum_one_eq_zariskiEssentialMinimum`
- `exists_pos_le_of_forall_irreducible_zariskiEssentialMinimum_pos`,
  `isVarietyOver_successiveMinimum_succ_pos`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.normalizedArithHeight_constTwist`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.normalizedArithHeight_smul`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.normalizedArithHeight_pullback`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.chowNormalizedArithHeight_add_constMetric`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.chowNormalizedArithHeight_smul`

## References

* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public noncomputable section

open TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Arakelov
open scoped LinearAlgebra.Projectivization

universe u

namespace PaperLib.AlgebraicGeometry.SuccessiveMinima

/-! ### Part 1: Absolute Weil Heights and Northcott Finiteness -/

section AbsWeilHeight

variable {F : Type*} [Field F] [CharZero F] {ι : Type*} [Finite ι]

/-- The **absolute multiplicative Weil height** `H(p) ≥ 1` of a point `p ∈ ℙ F (ι → F)` over an
algebraic extension `F / ℚ`, defined via `TauCeti.absoluteProjectiveTupleHeight`. -/
@[expose]
def absWeilMulHeight [Algebra.IsAlgebraic ℚ F] (p : ℙ F (ι → F)) : ℝ :=
  p.lift (fun r ↦ TauCeti.absoluteProjectiveTupleHeight r.val) (fun a b t h ↦ by
    have ht : t ≠ 0 := by
      rintro rfl
      exact a.prop (by simpa using h)
    rw [h, TauCeti.absoluteProjectiveTupleHeight_smul b.val ht
      (Algebra.IsAlgebraic.isAlgebraic t)])

/-- `absWeilMulHeight` is independent of homogeneous representative. -/
@[simp]
theorem absWeilMulHeight_mk [Algebra.IsAlgebraic ℚ F] {x : ι → F} (hx : x ≠ 0) :
    absWeilMulHeight (Projectivization.mk F x hx) = TauCeti.absoluteProjectiveTupleHeight x := by
  rw [absWeilMulHeight, Projectivization.lift_mk]

/-- Representative evaluation formula for `absWeilMulHeight`. -/
theorem absWeilMulHeight_eq_rep [Algebra.IsAlgebraic ℚ F] (p : ℙ F (ι → F)) :
    absWeilMulHeight p = TauCeti.absoluteProjectiveTupleHeight p.rep := by
  have h := absWeilMulHeight_mk (F := F) p.rep_ne_zero
  rwa [Projectivization.mk_rep] at h

/-- Every projective point has `absWeilMulHeight ≥ 1`. -/
theorem one_le_absWeilMulHeight [Algebra.IsAlgebraic ℚ F] (p : ℙ F (ι → F)) :
    1 ≤ absWeilMulHeight p := by
  rw [absWeilMulHeight_eq_rep]
  exact TauCeti.one_le_absoluteProjectiveTupleHeight p.rep

/-- The **absolute logarithmic Weil height** `h(p) = log H(p) ≥ 0` on `ℙ F (ι → F)`. -/
@[expose]
def absWeilLogHeight [Algebra.IsAlgebraic ℚ F] (p : ℙ F (ι → F)) : ℝ :=
  Real.log (absWeilMulHeight p)

/-- `absWeilLogHeight` on a representative `Projectivization.mk F x hx`. -/
@[simp]
theorem absWeilLogHeight_mk [Algebra.IsAlgebraic ℚ F] {x : ι → F} (hx : x ≠ 0) :
    absWeilLogHeight (Projectivization.mk F x hx) =
      Real.log (TauCeti.absoluteProjectiveTupleHeight x) := by
  rw [absWeilLogHeight, absWeilMulHeight_mk]

/-- Nonnegativity of `absWeilLogHeight`. -/
theorem absWeilLogHeight_nonneg [Algebra.IsAlgebraic ℚ F] (p : ℙ F (ι → F)) :
    0 ≤ absWeilLogHeight p :=
  Real.log_nonneg (one_le_absWeilMulHeight p)

/-- Comparison with Mathlib's relative projective height over a number field `K`:
`H_abs(p) = H_K(p)^{1 / [K : ℚ]}`. -/
theorem absWeilMulHeight_eq_mulHeight_rpow {K : Type*} [Field K] [NumberField K]
    (p : ℙ K (ι → K)) :
    absWeilMulHeight p =
      (Projectivization.mulHeight p) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [absWeilMulHeight_mk, Projectivization.mulHeight_mk hx,
    TauCeti.absoluteProjectiveTupleHeight_eq]

/-- Comparison with Mathlib's relative projective logarithmic height over a number field `K`:
`h_abs(p) = h_K(p) / [K : ℚ]`. -/
theorem absWeilLogHeight_eq_logHeight_div {K : Type*} [Field K] [NumberField K]
    (p : ℙ K (ι → K)) :
    absWeilLogHeight p = Projectivization.logHeight p / (Module.finrank ℚ K : ℝ) := by
  rw [absWeilLogHeight, absWeilMulHeight_eq_mulHeight_rpow,
    Real.log_rpow (Projectivization.mulHeight_pos p),
    Projectivization.logHeight_eq_log_mulHeight, div_eq_mul_inv, mul_comm]

/-- **Northcott finiteness** for `absWeilMulHeight` over any number field `K`. -/
theorem finite_absWeilMulHeight_le {K : Type*} [Field K] [NumberField K] (B : ℝ) :
    {p : ℙ K (ι → K) | absWeilMulHeight p ≤ B}.Finite := by
  refine (Northcott.finite_le (h := Projectivization.mulHeight (K := K) (ι := ι))
    (B ^ Module.finrank ℚ K)).subset fun p hp ↦ ?_
  change absWeilMulHeight p ≤ B at hp
  change Projectivization.mulHeight p ≤ B ^ Module.finrank ℚ K
  rw [absWeilMulHeight_eq_mulHeight_rpow] at hp
  have hp_pos : 0 < Projectivization.mulHeight p := Projectivization.mulHeight_pos p
  have hp_rpow_nonneg : 0 ≤ (Projectivization.mulHeight p) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
    positivity
  have hpow := pow_le_pow_left₀ hp_rpow_nonneg hp (Module.finrank ℚ K)
  rwa [Real.rpow_inv_natCast_pow hp_pos.le Module.finrank_pos.ne'] at hpow

/-- **Northcott finiteness** for `absWeilLogHeight` over any number field `K`. -/
theorem finite_absWeilLogHeight_le {K : Type*} [Field K] [NumberField K] (B : ℝ) :
    {p : ℙ K (ι → K) | absWeilLogHeight p ≤ B}.Finite := by
  refine (Northcott.finite_le (h := Projectivization.logHeight (K := K) (ι := ι))
    ((Module.finrank ℚ K : ℝ) * B)).subset fun p hp ↦ ?_
  change absWeilLogHeight p ≤ B at hp
  change Projectivization.logHeight p ≤ (Module.finrank ℚ K : ℝ) * B
  rw [absWeilLogHeight_eq_logHeight_div] at hp
  have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  exact (div_le_iff₀' hd).mp hp

end AbsWeilHeight

/-! ### Part 2: Zariski-Generic Thresholds and Essential Minimum -/

section ZariskiEssentialMinimum

variable {P X : Type*} [TopologicalSpace X]

/-- Set of **Zariski-generic height thresholds** for `S ⊆ P` mapped into `X` via `ι : P → X`:
`θ ∈ zariskiGenericThresholds ι h S` means `{x ∈ S | h x ≤ θ}` meets every open set meeting
`ι '' S`. -/
@[expose]
def zariskiGenericThresholds (ι : P → X) (h : P → ℝ) (S : Set P) : Set ℝ :=
  {θ : ℝ | ∀ U : Set X, IsOpen U → (U ∩ (ι '' S)).Nonempty →
    (U ∩ (ι '' {x ∈ S | h x ≤ θ})).Nonempty}

/-- Upward closure of `zariskiGenericThresholds`. -/
theorem zariskiGenericThresholds_mem_of_le {ι : P → X} {h : P → ℝ} {S : Set P} {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ zariskiGenericThresholds ι h S) (hle : θ₁ ≤ θ₂) :
    θ₂ ∈ zariskiGenericThresholds ι h S := fun U hU hne ↦ by
  obtain ⟨_, hyU, x, ⟨hxS, hx1⟩, rfl⟩ := h₁ U hU hne
  exact ⟨ι x, hyU, x, ⟨hxS, hx1.trans hle⟩, rfl⟩

/-- Subset inclusion of Zariski-generic thresholds when shrinking a dense subset `S₁ ⊆ S₂`
whose Zariski closure agrees. -/
theorem zariskiGenericThresholds_mono_subset {ι : P → X} {h : P → ℝ} {S₁ S₂ : Set P}
    (hsub : S₁ ⊆ S₂) (hcl : ∀ U : Set X, IsOpen U → (U ∩ (ι '' S₂)).Nonempty →
      (U ∩ (ι '' S₁)).Nonempty) :
    zariskiGenericThresholds ι h S₁ ⊆ zariskiGenericThresholds ι h S₂ := by
  intro θ hθ U hU hne
  obtain ⟨_, hyU, x, ⟨hx1, hxθ⟩, rfl⟩ := hθ U hU (hcl U hU hne)
  exact ⟨ι x, hyU, x, ⟨hsub hx1, hxθ⟩, rfl⟩

/-- **Zhang's essential minimum** `μ^{ess}(S, h)`, the infimum of all Zariski-generic height
thresholds of `S`. -/
@[expose]
def zariskiEssentialMinimum (ι : P → X) (h : P → ℝ) (S : Set P) : ℝ :=
  sInf (zariskiGenericThresholds ι h S)

/-- Nonnegativity of `zariskiEssentialMinimum` whenever `h ≥ 0` on nonempty `S` and generic
thresholds exist. -/
theorem zariskiEssentialMinimum_nonneg {ι : P → X} {h : P → ℝ} {S : Set P}
    (hnonneg : ∀ x ∈ S, 0 ≤ h x) (hS : S.Nonempty)
    (hgen : (zariskiGenericThresholds ι h S).Nonempty) :
    0 ≤ zariskiEssentialMinimum ι h S := by
  refine le_csInf hgen fun θ hθ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨_, _, x, ⟨hxS, hxθ⟩, _⟩ :=
    hθ Set.univ isOpen_univ ⟨ι x₀, Set.mem_univ _, x₀, hx₀, rfl⟩
  exact (hnonneg x hxS).trans hxθ

/-- Under a Northcott finiteness assumption on `(S, h)`, no finite threshold `θ` can be
Zariski-generic on an infinite `T₁` locus `ι '' S`. -/
theorem zariskiGenericThresholds_eq_empty_of_northcott [T1Space X] {ι : P → X} {h : P → ℝ}
    {S : Set P} (hfin : ∀ θ : ℝ, {x ∈ S | h x ≤ θ}.Finite) (hinf : (ι '' S).Infinite) :
    zariskiGenericThresholds ι h S = ∅ := by
  ext θ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hθ
  let F : Set X := ι '' {x ∈ S | h x ≤ θ}
  have hF_fin : F.Finite := (hfin θ).image ι
  have hF_closed : IsClosed F := hF_fin.isClosed
  have hne : (Fᶜ ∩ (ι '' S)).Nonempty := by
    obtain ⟨y, hyS, hyF⟩ := (hinf.sdiff hF_fin).nonempty
    exact ⟨y, hyF, hyS⟩
  obtain ⟨y, hyU, x, hx, hyx⟩ := hθ Fᶜ hF_closed.isOpen_compl hne
  exact hyU (hyx ▸ ⟨x, hx, rfl⟩)

end ZariskiEssentialMinimum

/-! ### Part 3: Codimension Filtration and Algebraic Successive Minima -/

section CodimCloseds

variable (X : Type*) [TopologicalSpace X]

/-- Closed subsets `Y : Closeds X` of Krull codimension at least `i` inside an ambient space of
dimension `d`, encoded in `WithBot ℕ∞` as `topologicalKrullDim (Y : Set X) + i ≤ d`.
Because `topologicalKrullDim ∅ = ⊥` and `⊥ + i = ⊥ ≤ d`, the empty closed subset `⊥` belongs to
`codimGeCloseds X d i` for every `i : ℕ`. -/
@[expose]
def codimGeCloseds (d i : ℕ) : Set (Closeds X) :=
  {Y : Closeds X | topologicalKrullDim (Y : Set X) + (i : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)}

/-- Membership characterization for `codimGeCloseds`. -/
@[simp]
theorem mem_codimGeCloseds_iff {d i : ℕ} {Y : Closeds X} :
    Y ∈ codimGeCloseds X d i ↔
      topologicalKrullDim (Y : Set X) + (i : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
  Iff.rfl

/-- The empty closed subset `⊥` belongs to `codimGeCloseds X d i` for all `d, i : ℕ`. -/
theorem bot_mem_codimGeCloseds (d i : ℕ) :
    (⊥ : Closeds X) ∈ codimGeCloseds X d i := by
  rw [mem_codimGeCloseds_iff]
  have hempty : topologicalKrullDim ((⊥ : Closeds X) : Set X) = ⊥ := by
    have : IsEmpty (IrreducibleCloseds ((⊥ : Closeds X) : Set X)) :=
      ⟨fun Z ↦ Z.isIrreducible.nonempty.some.2⟩
    exact Order.krullDim_eq_bot
  rw [hempty, WithBot.bot_add]
  exact bot_le

/-- Antitonicity of `codimGeCloseds X d i` in the codimension parameter `i`. -/
theorem codimGeCloseds_antitone (d : ℕ) :
    Antitone (codimGeCloseds X d) := by
  intro i j hij Y hY
  rw [mem_codimGeCloseds_iff] at hY ⊢
  refine le_trans (add_le_add_right (mod_cast hij) _) hY

/-- At `i = d + 1`, the only closed subset of codimension `≥ d + 1` is `⊥`. -/
@[simp]
theorem codimGeCloseds_succ_eq_singleton_bot (d : ℕ) :
    codimGeCloseds X d (d + 1) = {(⊥ : Closeds X)} := by
  ext Y
  constructor
  · intro hY
    by_contra hne
    have hnonempty : (Y : Set X).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hem
      exact hne (SetLike.coe_injective hem)
    obtain ⟨y, hy⟩ := hnonempty
    have : Nonempty (IrreducibleCloseds (Y : Set X)) :=
      ⟨⟨closure ({⟨y, hy⟩} : Set (Y : Set X)), isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have hzero : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (Y : Set X) :=
      Order.krullDim_nonneg
    rw [mem_codimGeCloseds_iff] at hY
    have hle : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      calc ((d + 1 : ℕ) : WithBot ℕ∞)
          = 0 + ((d + 1 : ℕ) : WithBot ℕ∞) := (zero_add _).symm
        _ ≤ topologicalKrullDim (Y : Set X) + ((d + 1 : ℕ) : WithBot ℕ∞) :=
            add_le_add_left hzero _
        _ ≤ (d : WithBot ℕ∞) := hY
    have hlt : (d : WithBot ℕ∞) < ((d + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self d
    exact not_lt_of_ge hle hlt
  · intro hY
    rw [Set.mem_singleton_iff] at hY
    subst hY
    exact bot_mem_codimGeCloseds X d (d + 1)

end CodimCloseds

section SuccessiveMinimaDefs

variable {P X : Type*} [TopologicalSpace X]

/-- For an irreducible space `X` of finite Krull dimension `d`, codimension-`≥ 1` closed subsets
are precisely the proper closed subsets `Y ≠ ⊤`. -/
theorem mem_codimGeCloseds_one_iff_ne_top [IrreducibleSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞)) {Y : Closeds X} :
    Y ∈ codimGeCloseds X d 1 ↔ Y ≠ ⊤ := by
  constructor
  · intro hY htop
    subst htop
    rw [mem_codimGeCloseds_iff] at hY
    have huniv : topologicalKrullDim ((⊤ : Closeds X) : Set X) = topologicalKrullDim X :=
      (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
    rw [huniv, hdim] at hY
    have hlt : (d : WithBot ℕ∞) < (d : WithBot ℕ∞) + (1 : WithBot ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self d
    exact not_lt_of_ge hY hlt
  · intro hne
    rw [mem_codimGeCloseds_iff, ← hdim]
    have hne_set : (Y : Set X) ≠ Set.univ := fun h ↦ hne (SetLike.coe_injective h)
    simpa using IsClosed.topologicalKrullDim_add_one_le Y.isClosed hne_set

/-- Extended-real infimum of `h` over `{x ∈ S | ι x ∉ (Y : Set X)}`. When the complement contains
no points of `ι '' S`, the infimum is `⊤`. -/
@[expose]
def openComplInf (ι : P → X) (h : P → ℝ) (S : Set P) (Y : Closeds X) : EReal :=
  sInf ((fun x ↦ (h x : EReal)) '' {x ∈ S | ι x ∉ (Y : Set X)})

/-- On `⊥ : Closeds X`, `openComplInf` is the global infimum of `h` on `S`. -/
@[simp]
theorem openComplInf_bot (ι : P → X) (h : P → ℝ) (S : Set P) :
    openComplInf ι h S ⊥ = sInf ((fun x ↦ (h x : EReal)) '' S) := by
  simp [openComplInf]

/-- On `⊤ : Closeds X`, `openComplInf` equals `⊤`. -/
@[simp]
theorem openComplInf_top (ι : P → X) (h : P → ℝ) (S : Set P) :
    openComplInf ι h S ⊤ = ⊤ := by
  simp [openComplInf]

/-- Larger closed subsets yield larger infima on their complements. -/
theorem openComplInf_mono_closed (ι : P → X) (h : P → ℝ) (S : Set P) {Y₁ Y₂ : Closeds X}
    (hY : Y₁ ≤ Y₂) :
    openComplInf ι h S Y₁ ≤ openComplInf ι h S Y₂ := by
  refine sInf_le_sInf ?_
  rintro _ ⟨x, ⟨hxS, hx₂⟩, rfl⟩
  exact ⟨x, ⟨hxS, fun hx₁ ↦ hx₂ (hY hx₁)⟩, rfl⟩

/-- Pointwise monotonicity of `openComplInf` in the height function `h`. -/
theorem openComplInf_mono_height (ι : P → X) {h₁ h₂ : P → ℝ} (S : Set P)
    (hh : ∀ x ∈ S, h₁ x ≤ h₂ x) (Y : Closeds X) :
    openComplInf ι h₁ S Y ≤ openComplInf ι h₂ S Y := by
  refine le_sInf ?_
  rintro _ ⟨x, ⟨hxS, hxY⟩, rfl⟩
  exact le_trans (sInf_le ⟨x, ⟨hxS, hxY⟩, rfl⟩) (EReal.coe_le_coe_iff.mpr (hh x hxS))

/-- Zhang's **`i`-th successive minimum** in `EReal`,
`e_i(X, S, h) := ⨆ Y ∈ codimGeCloseds X d i, openComplInf ι h S Y`. -/
@[expose]
def successiveMinimumEReal (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P) (i : ℕ) : EReal :=
  ⨆ Y ∈ codimGeCloseds X d i, openComplInf ι h S Y

/-- Zhang's **`i`-th successive minimum** in `ℝ`, defined as the real part of
`successiveMinimumEReal d ι h S i`. -/
@[expose]
def successiveMinimum (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P) (i : ℕ) : ℝ :=
  (successiveMinimumEReal d ι h S i).toReal

end SuccessiveMinimaDefs

section SuccessiveMinimaProps

variable {P X : Type*} [TopologicalSpace X]

/-- Antitonicity of `successiveMinimumEReal` in `i`: `e_j ≤ e_i` whenever `i ≤ j`. -/
theorem successiveMinimumEReal_antitone (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P) :
    Antitone (successiveMinimumEReal d ι h S) := by
  intro i j hij
  refine iSup₂_le fun Y hY ↦ ?_
  exact le_iSup₂ (f := fun Z _ ↦ openComplInf ι h S Z) Y (codimGeCloseds_antitone X d hij hY)

/-- Pointwise monotonicity of `successiveMinimumEReal` in the height function `h`. -/
theorem successiveMinimumEReal_mono_height (d : ℕ) (ι : P → X) {h₁ h₂ : P → ℝ} (S : Set P)
    (hh : ∀ x ∈ S, h₁ x ≤ h₂ x) (i : ℕ) :
    successiveMinimumEReal d ι h₁ S i ≤ successiveMinimumEReal d ι h₂ S i :=
  iSup₂_le fun Y hY ↦
    le_trans (openComplInf_mono_height ι S hh Y)
      (le_iSup₂ (f := fun Z _ ↦ openComplInf ι h₂ S Z) Y hY)

/-- Every `openComplInf` is bounded below by `sInf ((fun x ↦ (h x : EReal)) '' S)`. -/
theorem sInf_le_openComplInf (ι : P → X) (h : P → ℝ) (S : Set P) (Y : Closeds X) :
    sInf ((fun x ↦ (h x : EReal)) '' S) ≤ openComplInf ι h S Y :=
  openComplInf_bot ι h S ▸ openComplInf_mono_closed ι h S bot_le

/-- For every `i : ℕ`, `sInf ((fun x ↦ (h x : EReal)) '' S) ≤ successiveMinimumEReal d ι h S i`. -/
theorem sInf_le_successiveMinimumEReal (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P) (i : ℕ) :
    sInf ((fun x ↦ (h x : EReal)) '' S) ≤ successiveMinimumEReal d ι h S i :=
  (openComplInf_bot ι h S).symm.trans_le
    (le_iSup₂ (f := fun Z _ ↦ openComplInf ι h S Z) ⊥ (bot_mem_codimGeCloseds X d i))

/-- At `i = d + 1`, `successiveMinimumEReal` equals the extended-real infimum of `h` on `S`. -/
@[simp]
theorem successiveMinimumEReal_succ_eq_sInf (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P) :
    successiveMinimumEReal d ι h S (d + 1) = sInf ((fun x ↦ (h x : EReal)) '' S) := by
  rw [successiveMinimumEReal, codimGeCloseds_succ_eq_singleton_bot]
  simp

private lemma toReal_sInf_image_eq {α : Type*} {f : α → ℝ} {S : Set α}
    (hS : S.Nonempty) (hbdd : BddBelow (f '' S)) :
    (sInf ((fun x ↦ (f x : EReal)) '' S)).toReal = sInf (f '' S) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨x₀, hx₀⟩ := id hS
  have hle : (B : EReal) ≤ sInf ((fun x ↦ (f x : EReal)) '' S) := by
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)
  have htop : sInf ((fun x ↦ (f x : EReal)) '' S) ≤ (f x₀ : EReal) :=
    sInf_le ⟨x₀, hx₀, rfl⟩
  have hne_bot : sInf ((fun x ↦ (f x : EReal)) '' S) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe B) hle)
  have hne_top : sInf ((fun x ↦ (f x : EReal)) '' S) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt htop (EReal.coe_lt_top _))
  apply le_antisymm
  · rw [le_csInf_iff ⟨B, hB⟩ (Set.Nonempty.image f hS)]
    rintro _ ⟨x, hx, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
    exact sInf_le ⟨x, hx, rfl⟩
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le ⟨B, hB⟩ ⟨x, hx, rfl⟩)

/-- At `i = d + 1`, whenever `S` is nonempty and `h` is bounded below on `S`,
`successiveMinimum d ι h S (d + 1)` equals the real infimum `sInf (h '' S)`. -/
theorem successiveMinimum_succ_eq_sInf (d : ℕ) (ι : P → X) {h : P → ℝ} {S : Set P}
    (hS : S.Nonempty) (hbdd : BddBelow (h '' S)) :
    successiveMinimum d ι h S (d + 1) = sInf (h '' S) := by
  rw [successiveMinimum, successiveMinimumEReal_succ_eq_sInf]
  exact toReal_sInf_image_eq hS hbdd

/-- If `successiveMinimumEReal d ι h S i = 0`, then `successiveMinimum d ι h S i = 0`. -/
theorem successiveMinimum_eq_zero_of_ereal_eq_zero {d : ℕ} {ι : P → X} {h : P → ℝ}
    {S : Set P} {i : ℕ} (h0 : successiveMinimumEReal d ι h S i = 0) :
    successiveMinimum d ι h S i = 0 := by
  rw [successiveMinimum, h0, EReal.toReal_zero]

/-- Antitonicity of `successiveMinimum` in `ℝ` when `e_i < ⊤` and `h` is bounded below on `S`. -/
theorem successiveMinimum_antitone_of_ne_top {d : ℕ} {ι : P → X} {h : P → ℝ} {S : Set P}
    (hbdd : BddBelow (h '' S)) {i j : ℕ} (hij : i ≤ j)
    (hi : successiveMinimumEReal d ι h S i ≠ ⊤) :
    successiveMinimum d ι h S j ≤ successiveMinimum d ι h S i := by
  obtain ⟨B, hB⟩ := hbdd
  have hbot : (B : EReal) ≤ sInf ((fun x ↦ (h x : EReal)) '' S) := by
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)
  have hle := successiveMinimumEReal_antitone d ι h S hij
  have hjb : successiveMinimumEReal d ι h S j ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe B)
      (hbot.trans (sInf_le_successiveMinimumEReal d ι h S j)))
  exact EReal.toReal_le_toReal hle hjb hi

/-- Antitonicity of `successiveMinimum` in `ℝ` assuming `successiveMinimumEReal d ι h S 1 ≠ ⊤`
for `1 ≤ i ≤ j`. -/
theorem successiveMinimum_antitone {d : ℕ} {ι : P → X} {h : P → ℝ} {S : Set P}
    (hbdd : BddBelow (h '' S))
    (h1 : successiveMinimumEReal d ι h S 1 ≠ ⊤) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    successiveMinimum d ι h S j ≤ successiveMinimum d ι h S i := by
  have hi_ne_top : successiveMinimumEReal d ι h S i ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (successiveMinimumEReal_antitone d ι h S hi1)
      (lt_top_iff_ne_top.mpr h1))
  exact successiveMinimum_antitone_of_ne_top hbdd hij hi_ne_top

/-- Pointwise monotonicity of `successiveMinimum` in `ℝ` when `e_i(h₂) ≠ ⊤` and `h₁` is bounded
below on `S`. -/
theorem successiveMinimum_mono_height {d : ℕ} {ι : P → X} {h₁ h₂ : P → ℝ} {S : Set P}
    (hbdd₁ : BddBelow (h₁ '' S)) (hh : ∀ x ∈ S, h₁ x ≤ h₂ x) {i : ℕ}
    (hi₂ : successiveMinimumEReal d ι h₂ S i ≠ ⊤) :
    successiveMinimum d ι h₁ S i ≤ successiveMinimum d ι h₂ S i := by
  obtain ⟨B, hB⟩ := hbdd₁
  have hbot : (B : EReal) ≤ sInf ((fun x ↦ (h₁ x : EReal)) '' S) := by
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)
  have hjb : successiveMinimumEReal d ι h₁ S i ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe B)
      (hbot.trans (sInf_le_successiveMinimumEReal d ι h₁ S i)))
  exact EReal.toReal_le_toReal (successiveMinimumEReal_mono_height d ι S hh i) hjb hi₂

/-- Shift covariance of `openComplInf` under adding a constant `c : ℝ`. -/
theorem openComplInf_add_const (ι : P → X) (h : P → ℝ) (S : Set P) (c : ℝ) (Y : Closeds X) :
    openComplInf ι (fun x ↦ h x + c) S Y = openComplInf ι h S Y + (c : EReal) := by
  apply le_antisymm
  · rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c)),
      openComplInf]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c)),
      ← EReal.coe_add]
    exact sInf_le ⟨x, hx, rfl⟩
  · rw [openComplInf]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    have hs : openComplInf ι h S Y ≤ (h x : EReal) := sInf_le ⟨x, hx, rfl⟩
    calc openComplInf ι h S Y + (c : EReal)
        ≤ (h x : EReal) + (c : EReal) := add_le_add hs le_rfl
      _ = ((h x + c : ℝ) : EReal) := (EReal.coe_add (h x) c).symm

/-- Shift covariance of `successiveMinimumEReal` under adding a constant `c : ℝ`. -/
theorem successiveMinimumEReal_add_const (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P) (c : ℝ)
    (i : ℕ) :
    successiveMinimumEReal d ι (fun x ↦ h x + c) S i =
      successiveMinimumEReal d ι h S i + (c : EReal) := by
  rw [successiveMinimumEReal, successiveMinimumEReal]
  apply le_antisymm
  · refine iSup₂_le fun Y hY ↦ ?_
    rw [openComplInf_add_const]
    exact add_le_add (le_iSup₂ (f := fun Z _ ↦ openComplInf ι h S Z) Y hY) le_rfl
  · rw [← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))]
    refine iSup₂_le fun Y hY ↦ ?_
    rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c)),
      ← openComplInf_add_const]
    exact le_iSup₂ (f := fun Z _ ↦ openComplInf ι (fun x ↦ h x + c) S Z) Y hY

/-- Shift covariance of `successiveMinimum` in `ℝ` when `successiveMinimumEReal` is finite. -/
theorem successiveMinimum_add_const {d : ℕ} {ι : P → X} {h : P → ℝ} {S : Set P} (c : ℝ) {i : ℕ}
    (hne_top : successiveMinimumEReal d ι h S i ≠ ⊤)
    (hne_bot : successiveMinimumEReal d ι h S i ≠ ⊥) :
    successiveMinimum d ι (fun x ↦ h x + c) S i = successiveMinimum d ι h S i + c := by
  rw [successiveMinimum, successiveMinimumEReal_add_const,
    EReal.toReal_add hne_top hne_bot (EReal.coe_ne_top c) (EReal.coe_ne_bot c),
    EReal.toReal_coe]
  rfl

private lemma ereal_mul_inv_cancel_left {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * z) = z := by
  induction z using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hc), EReal.coe_mul_bot_of_pos hc]
  | top =>
    rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hc), EReal.coe_mul_top_of_pos hc]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']

private lemma mul_openComplInf_le (ι : P → X) (h : P → ℝ) (S : Set P) {c : ℝ} (hc : 0 < c)
    (Y : Closeds X) :
    (c : EReal) * openComplInf ι h S Y ≤ openComplInf ι (fun x ↦ c * h x) S Y := by
  rw [openComplInf, openComplInf]
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  have hs : openComplInf ι h S Y ≤ (h x : EReal) := sInf_le ⟨x, hx, rfl⟩
  calc (c : EReal) * openComplInf ι h S Y
      ≤ (c : EReal) * (h x : EReal) := mul_le_mul_of_nonneg_left hs (EReal.coe_nonneg.mpr hc.le)
    _ = ((c * h x : ℝ) : EReal) := (EReal.coe_mul c (h x)).symm

/-- Positive homogeneity of `openComplInf` under scaling `h` by `c > 0`. -/
theorem openComplInf_const_mul_of_pos (ι : P → X) (h : P → ℝ) (S : Set P) {c : ℝ} (hc : 0 < c)
    (Y : Closeds X) :
    openComplInf ι (fun x ↦ c * h x) S Y = (c : EReal) * openComplInf ι h S Y := by
  apply le_antisymm _ (mul_openComplInf_le ι h S hc Y)
  have h1 := mul_openComplInf_le ι (fun x ↦ c * h x) S (inv_pos.mpr hc) Y
  have h2 : openComplInf ι (fun x ↦ c⁻¹ * (c * h x)) S Y = openComplInf ι h S Y := by
    congr 1; ext x; exact inv_mul_cancel_left₀ hc.ne' (h x)
  rw [h2] at h1
  calc openComplInf ι (fun x ↦ c * h x) S Y
      = (c : EReal) * (((c⁻¹ : ℝ) : EReal) * openComplInf ι (fun x ↦ c * h x) S Y) :=
          (ereal_mul_inv_cancel_left hc _).symm
    _ ≤ (c : EReal) * openComplInf ι h S Y :=
        mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr hc.le)

private lemma successiveMinimumEReal_const_mul_le (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    successiveMinimumEReal d ι (fun x ↦ c * h x) S i ≤
      (c : EReal) * successiveMinimumEReal d ι h S i := by
  refine iSup₂_le fun Y hY ↦ ?_
  rw [openComplInf_const_mul_of_pos ι h S hc Y]
  exact mul_le_mul_of_nonneg_left
    (le_iSup₂ (f := fun Z _ ↦ openComplInf ι h S Z) Y hY)
    (EReal.coe_nonneg.mpr hc.le)

/-- Positive homogeneity of `successiveMinimumEReal` under scaling `h` by `c > 0`. -/
theorem successiveMinimumEReal_const_mul_of_pos (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    successiveMinimumEReal d ι (fun x ↦ c * h x) S i =
      (c : EReal) * successiveMinimumEReal d ι h S i := by
  apply le_antisymm (successiveMinimumEReal_const_mul_le d ι h S hc i)
  have h1 := successiveMinimumEReal_const_mul_le d ι (fun x ↦ c * h x) S (inv_pos.mpr hc) i
  have h2 : successiveMinimumEReal d ι (fun x ↦ c⁻¹ * (c * h x)) S i =
      successiveMinimumEReal d ι h S i := by
    congr 1; ext x; exact inv_mul_cancel_left₀ hc.ne' (h x)
  rw [h2] at h1
  calc (c : EReal) * successiveMinimumEReal d ι h S i
      ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) *
          successiveMinimumEReal d ι (fun x ↦ c * h x) S i) :=
        mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr hc.le)
    _ = successiveMinimumEReal d ι (fun x ↦ c * h x) S i :=
        ereal_mul_inv_cancel_left hc _

/-- Positive homogeneity of `successiveMinimum` in `ℝ` under scaling `h` by `c > 0`. -/
theorem successiveMinimum_const_mul_of_pos (d : ℕ) (ι : P → X) (h : P → ℝ) (S : Set P)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    successiveMinimum d ι (fun x ↦ c * h x) S i = c * successiveMinimum d ι h S i := by
  rw [successiveMinimum, successiveMinimumEReal_const_mul_of_pos d ι h S hc i,
    EReal.toReal_mul, EReal.toReal_coe]
  rfl

/-- Pullback functoriality of `openComplInf` along a point map `f : P' → P`. -/
theorem openComplInf_comp {P' : Type*} (f : P' → P) (ι : P → X) (h : P → ℝ) (S' : Set P')
    (Y : Closeds X) :
    openComplInf (ι ∘ f) (h ∘ f) S' Y = openComplInf ι h (f '' S') Y := by
  rw [openComplInf, openComplInf]
  congr 1
  ext z
  constructor
  · rintro ⟨x', ⟨hx', hxY⟩, rfl⟩
    exact ⟨f x', ⟨⟨x', hx', rfl⟩, hxY⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x', hx', rfl⟩, hxY⟩, rfl⟩
    exact ⟨x', ⟨hx', hxY⟩, rfl⟩

/-- Topological pullback functoriality of `openComplInf` along a continuous map `f : X → Y`. -/
theorem openComplInf_continuous_preimage {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (ι : P → X) (h : P → ℝ) (S : Set P) (Z : Closeds Y) :
    openComplInf (f ∘ ι) h S Z = openComplInf ι h S ⟨f ⁻¹' (Z : Set Y), Z.isClosed.preimage hf⟩ :=
  rfl

/-- Subset anti-monotonicity of `successiveMinimumEReal`: shrinking `S₁ ⊆ S₂` can only raise the
successive minima. -/
theorem successiveMinimumEReal_mono_subset (d : ℕ) (ι : P → X) (h : P → ℝ) {S₁ S₂ : Set P}
    (hsub : S₁ ⊆ S₂) (i : ℕ) :
    successiveMinimumEReal d ι h S₂ i ≤ successiveMinimumEReal d ι h S₁ i := by
  refine iSup₂_le fun Y hY ↦ le_trans ?_ (le_iSup₂ (f := fun Z _ ↦ openComplInf ι h S₁ Z) Y hY)
  refine sInf_le_sInf ?_
  rintro _ ⟨x, ⟨hx₁, hxY⟩, rfl⟩
  exact ⟨x, ⟨hsub hx₁, hxY⟩, rfl⟩

/-- Under a Northcott finiteness assumption on `(S, h)` with an infinite `T₁` image `ι '' S` in an
irreducible space of Krull dimension `d`, the first successive minimum diverges: `e₁ = ⊤`. -/
theorem successiveMinimumEReal_one_eq_top_of_northcott [IrreducibleSpace X] [T1Space X] {d : ℕ}
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞)) {ι : P → X} {h : P → ℝ} {S : Set P}
    (hfin : ∀ θ : ℝ, {x ∈ S | h x ≤ θ}.Finite) (hinf : (ι '' S).Infinite) :
    successiveMinimumEReal d ι h S 1 = ⊤ := by
  have hge : ∀ θ : ℝ, (θ : EReal) ≤ successiveMinimumEReal d ι h S 1 := by
    intro θ
    let Y : Closeds X := ⟨ι '' {x ∈ S | h x ≤ θ}, ((hfin θ).image ι).isClosed⟩
    have hYne : Y ≠ ⊤ := by
      intro htop
      have hsub : ι '' S ⊆ (Y : Set X) := by rw [htop]; exact Set.subset_univ _
      exact hinf (((hfin θ).image ι).subset hsub)
    have hYmem : Y ∈ codimGeCloseds X d 1 :=
      (mem_codimGeCloseds_one_iff_ne_top hdim).mpr hYne
    refine le_trans ?_ (le_iSup₂ (f := fun Z _ ↦ openComplInf ι h S Z) Y hYmem)
    refine le_sInf ?_
    rintro _ ⟨x, ⟨hxS, hxY⟩, rfl⟩
    refine EReal.coe_le_coe_iff.mpr (not_lt.mp fun hlt ↦ hxY ?_)
    exact ⟨x, ⟨hxS, hlt.le⟩, rfl⟩
  generalize hx : successiveMinimumEReal d ι h S 1 = x at hge ⊢
  clear hx
  induction x using EReal.rec with
  | bot => exact absurd (hge 0) (EReal.bot_lt_coe 0).not_ge
  | top => rfl
  | coe r => exact absurd (hge (r + 1)) (EReal.coe_lt_coe_iff.mpr (lt_add_one r)).not_ge

end SuccessiveMinimaProps

section EssentialMinimumComparison

variable {P X : Type*} [TopologicalSpace X]

private lemma closed_compl_nonempty_of_ne_top {Y : Closeds X} (hY : Y ≠ ⊤) :
    (Y : Set X)ᶜ.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hem
  apply hY
  apply SetLike.coe_injective
  rw [Closeds.coe_top, ← Set.compl_empty_iff, ← hem]

/-- Any real `θ` strictly exceeding `e₁(X, S, h)` is a Zariski-generic threshold. -/
theorem mem_zariskiGenericThresholds_of_successiveMinimumEReal_lt [IrreducibleSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞)) {ι : P → X} {h : P → ℝ} {S : Set P}
    {θ : ℝ} (hθ : successiveMinimumEReal d ι h S 1 < (θ : EReal)) :
    θ ∈ zariskiGenericThresholds ι h S := by
  intro U hU ⟨y, hyU, x₀, hx₀, hy⟩
  rw [← hy] at hyU
  let Y : Closeds X := ⟨Uᶜ, isClosed_compl_iff.mpr hU⟩
  have hYne : Y ≠ ⊤ := by
    intro htop
    have : ι x₀ ∈ ((⊤ : Closeds X) : Set X) := trivial
    rw [← htop] at this
    exact this hyU
  have hYmem : Y ∈ codimGeCloseds X d 1 :=
    (mem_codimGeCloseds_one_iff_ne_top hdim).mpr hYne
  have hinf_lt : openComplInf ι h S Y < (θ : EReal) :=
    lt_of_le_of_lt (le_iSup₂ (f := fun Z _ ↦ openComplInf ι h S Z) Y hYmem) hθ
  rw [openComplInf, sInf_lt_iff] at hinf_lt
  obtain ⟨_, ⟨x, ⟨hxS, hxY⟩, rfl⟩, hxlt⟩ := hinf_lt
  have hxU' : ι x ∈ U := not_not.mp hxY
  exact ⟨ι x, hxU', x, ⟨hxS, (EReal.coe_lt_coe_iff.mp hxlt).le⟩, rfl⟩

/-- Every Zariski-generic threshold bounds `e₁(X, S, h)` from above when `ι '' S` is dense in
`X`. -/
theorem successiveMinimumEReal_one_le_of_mem_zariskiGenericThresholds [IrreducibleSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞)) {ι : P → X} {h : P → ℝ}
    {S : Set P} (hdense : Dense (ι '' S)) {θ : ℝ}
    (hθ : θ ∈ zariskiGenericThresholds ι h S) :
    successiveMinimumEReal d ι h S 1 ≤ (θ : EReal) := by
  refine iSup₂_le fun Y hY ↦ ?_
  have hYne : Y ≠ ⊤ := (mem_codimGeCloseds_one_iff_ne_top hdim).mp hY
  have hU_ne : (Y : Set X)ᶜ.Nonempty := closed_compl_nonempty_of_ne_top hYne
  have hinter : ((Y : Set X)ᶜ ∩ ι '' S).Nonempty :=
    hdense.inter_open_nonempty (Y : Set X)ᶜ Y.isClosed.isOpen_compl hU_ne
  obtain ⟨_, hxU, x, ⟨hxS, hxle⟩, rfl⟩ := hθ (Y : Set X)ᶜ Y.isClosed.isOpen_compl hinter
  exact le_trans (sInf_le ⟨x, ⟨hxS, hxU⟩, rfl⟩) (EReal.coe_le_coe_iff.mpr hxle)

/-- Identification of Zhang's first successive minimum `e₁` in `EReal` with
`zariskiEssentialMinimum`. -/
theorem successiveMinimumEReal_one_eq_zariskiEssentialMinimum [IrreducibleSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞)) {ι : P → X} {h : P → ℝ}
    {S : Set P} (hdense : Dense (ι '' S)) (hS : S.Nonempty) (hbdd : BddBelow (h '' S))
    (hgen : (zariskiGenericThresholds ι h S).Nonempty) :
    successiveMinimumEReal d ι h S 1 = (zariskiEssentialMinimum ι h S : EReal) := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_gen : BddBelow (zariskiGenericThresholds ι h S) := by
    refine ⟨B, fun θ hθ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := id hS
    obtain ⟨_, _, x, ⟨hxS, hxle⟩, _⟩ :=
      hθ Set.univ isOpen_univ ⟨ι x₀, Set.mem_univ _, x₀, hx₀, rfl⟩
    exact (hB ⟨x, hxS, rfl⟩).trans hxle
  obtain ⟨θ₀, hθ₀⟩ := id hgen
  have he1_le_θ₀ : successiveMinimumEReal d ι h S 1 ≤ (θ₀ : EReal) :=
    successiveMinimumEReal_one_le_of_mem_zariskiGenericThresholds hdim hdense hθ₀
  have hbot : (B : EReal) ≤ sInf ((fun x ↦ (h x : EReal)) '' S) := by
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)
  have hne_top : successiveMinimumEReal d ι h S 1 ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt he1_le_θ₀ (EReal.coe_lt_top θ₀))
  have hne_bot : successiveMinimumEReal d ι h S 1 ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe B)
      (hbot.trans (sInf_le_successiveMinimumEReal d ι h S 1)))
  have hreal_le : (successiveMinimumEReal d ι h S 1).toReal ≤ zariskiEssentialMinimum ι h S := by
    refine le_csInf hgen fun θ hθ ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
    exact successiveMinimumEReal_one_le_of_mem_zariskiGenericThresholds hdim hdense hθ
  have hle_real : zariskiEssentialMinimum ι h S ≤ (successiveMinimumEReal d ι h S 1).toReal := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hδ₂ : 0 < δ / 2 := half_pos hδ
    have hlt : successiveMinimumEReal d ι h S 1 <
        (((successiveMinimumEReal d ι h S 1).toReal + δ / 2 : ℝ) : EReal) := by
      calc successiveMinimumEReal d ι h S 1
          = ((successiveMinimumEReal d ι h S 1).toReal : EReal) :=
              (EReal.coe_toReal hne_top hne_bot).symm
        _ < (((successiveMinimumEReal d ι h S 1).toReal + δ / 2 : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ₂)
    have hmem :
        (successiveMinimumEReal d ι h S 1).toReal + δ / 2 ∈ zariskiGenericThresholds ι h S :=
      mem_zariskiGenericThresholds_of_successiveMinimumEReal_lt hdim hlt
    exact lt_of_le_of_lt (csInf_le hbdd_gen hmem) (by linarith)
  have htoReal : (successiveMinimumEReal d ι h S 1).toReal = zariskiEssentialMinimum ι h S :=
    le_antisymm hreal_le hle_real
  rw [← htoReal, EReal.coe_toReal hne_top hne_bot]

/-- Identification of Zhang's first successive minimum `e₁` in `ℝ` with
`zariskiEssentialMinimum`. -/
theorem successiveMinimum_one_eq_zariskiEssentialMinimum [IrreducibleSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞)) {ι : P → X} {h : P → ℝ}
    {S : Set P} (hdense : Dense (ι '' S)) (hS : S.Nonempty) (hbdd : BddBelow (h '' S))
    (hgen : (zariskiGenericThresholds ι h S).Nonempty) :
    successiveMinimum d ι h S 1 = zariskiEssentialMinimum ι h S := by
  rw [successiveMinimum,
    successiveMinimumEReal_one_eq_zariskiEssentialMinimum hdim hdense hS hbdd hgen,
    EReal.toReal_coe]

/-- **Zariski non-density (Bogomolov-type) characterization of strictly positive essential
minimum**: `0 < μ^{ess}(S, h)` if and only if there exist `θ > 0` and a proper closed subset
`Y ≠ ⊤` containing every point of `ι '' S` of height `< θ`. -/
theorem zero_lt_zariskiEssentialMinimum_iff_exists_closed_ne_top {ι : P → X} {h : P → ℝ}
    {S : Set P} (hdense : Dense (ι '' S))
    (hgen : (zariskiGenericThresholds ι h S).Nonempty) :
    0 < zariskiEssentialMinimum ι h S ↔
      ∃ θ : ℝ, 0 < θ ∧ ∃ Y : Closeds X, Y ≠ ⊤ ∧ ∀ x ∈ S, ι x ∉ (Y : Set X) → θ ≤ h x := by
  constructor
  · intro hpos
    have hbdd_gen : BddBelow (zariskiGenericThresholds ι h S) := by
      by_contra hnb
      rw [zariskiEssentialMinimum, Real.sInf_of_not_bddBelow hnb] at hpos
      exact lt_irrefl 0 hpos
    let θ := zariskiEssentialMinimum ι h S / 2
    have hθ_pos : 0 < θ := half_pos hpos
    have hθ_not_mem : θ ∉ zariskiGenericThresholds ι h S := by
      intro hmem
      have hle : zariskiEssentialMinimum ι h S ≤ θ := csInf_le hbdd_gen hmem
      dsimp only [θ] at hle
      linarith
    change ¬ ∀ U : Set X, IsOpen U → (U ∩ (ι '' S)).Nonempty →
      (U ∩ (ι '' {x ∈ S | h x ≤ θ})).Nonempty at hθ_not_mem
    push Not at hθ_not_mem
    obtain ⟨U, hU, ⟨y, hyU, x₀, hx₀S, hy⟩, hUempty⟩ := hθ_not_mem
    rw [← hy] at hyU
    let Y : Closeds X := ⟨Uᶜ, isClosed_compl_iff.mpr hU⟩
    have hYne : Y ≠ ⊤ := by
      intro htop
      have : ι x₀ ∈ ((⊤ : Closeds X) : Set X) := trivial
      rw [← htop] at this
      exact this hyU
    refine ⟨θ, hθ_pos, Y, hYne, fun x hxS hxY ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hxU : ι x ∈ U := not_not.mp hxY
    have hmem_empty : ι x ∈ (∅ : Set X) :=
      hUempty ▸ ⟨hxU, ⟨x, ⟨hxS, hlt.le⟩, rfl⟩⟩
    exact hmem_empty
  · rintro ⟨θ, hθ_pos, Y, hYne, hbound⟩
    have hU_ne : (Y : Set X)ᶜ.Nonempty := closed_compl_nonempty_of_ne_top hYne
    have hinter : ((Y : Set X)ᶜ ∩ ι '' S).Nonempty :=
      hdense.inter_open_nonempty (Y : Set X)ᶜ Y.isClosed.isOpen_compl hU_ne
    refine lt_of_lt_of_le hθ_pos (le_csInf hgen fun η hη ↦ ?_)
    obtain ⟨_, hxU, x, ⟨hxS, hxle⟩, rfl⟩ := hη (Y : Set X)ᶜ Y.isClosed.isOpen_compl hinter
    exact (hbound x hxS hxU).trans hxle

end EssentialMinimumComparison

/-! ### Part 4: Normalized Arithmetic Height of Closed Subvarieties -/

section NormalizedArithHeight

/-- The **normalized arithmetic height** of a closed subvariety `Z : Sub` with respect to an
arithmetic intersection class `L : R`:
`h_hat_{L}(Z) = (L|_Z^{dim Z + 1}) / ((dim Z + 1) * deg_L(Z))`. -/
@[expose]
def normalizedArithHeight {Sub R : Type*} (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    (Z : Sub) (L : R) : ℝ :=
  arithTopSelf Z L / (((subDim Z + 1 : ℕ) : ℝ) * geomDeg Z L)

/-- Shift covariance of `normalizedArithHeight` under a constant-metric twist `L ↦ L + const c`
whenever `arithTopSelf Z (L + const c) = arithTopSelf Z L + (dim Z + 1) * c * geomDeg Z L` and
`geomDeg Z (L + const c) = geomDeg Z L ≠ 0`. -/
theorem normalizedArithHeight_constTwist {Sub R : Type*}
    (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ) {twist : R → ℝ → R}
    {Z : Sub} {L : R} (c : ℝ) (hdeg_ne : geomDeg Z L ≠ 0)
    (hdeg_twist : geomDeg Z (twist L c) = geomDeg Z L)
    (htop_twist : arithTopSelf Z (twist L c) =
      arithTopSelf Z L + ((subDim Z + 1 : ℕ) : ℝ) * c * geomDeg Z L) :
    normalizedArithHeight subDim arithTopSelf geomDeg Z (twist L c) =
      normalizedArithHeight subDim arithTopSelf geomDeg Z L + c := by
  rw [normalizedArithHeight, normalizedArithHeight, htop_twist, hdeg_twist]
  have hdim_ne : (((subDim Z + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [hdim_ne, hdeg_ne]

/-- Positive homogeneity of `normalizedArithHeight` under scalar multiplication `L ↦ m • L`
whenever `arithTopSelf Z (m • L) = m ^ (dim Z + 1) * arithTopSelf Z L` and
`geomDeg Z (m • L) = m ^ (dim Z) * geomDeg Z L`. -/
theorem normalizedArithHeight_smul {Sub R : Type*} [SMul ℝ R]
    (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    {Z : Sub} {L : R} {m : ℝ} (hm : m ≠ 0)
    (hdeg_smul : geomDeg Z (m • L) = m ^ subDim Z * geomDeg Z L)
    (htop_smul : arithTopSelf Z (m • L) = m ^ (subDim Z + 1) * arithTopSelf Z L) :
    normalizedArithHeight subDim arithTopSelf geomDeg Z (m • L) =
      m * normalizedArithHeight subDim arithTopSelf geomDeg Z L := by
  rw [normalizedArithHeight, normalizedArithHeight, htop_smul, hdeg_smul, pow_succ]
  have hm_pow : m ^ subDim Z ≠ 0 := pow_ne_zero _ hm
  have hdim_ne : (((subDim Z + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  by_cases hdeg : geomDeg Z L = 0
  · simp [hdeg]
  · field_simp [hm, hm_pow, hdim_ne, hdeg]

/-- Functoriality of `normalizedArithHeight` under a morphism pulling back `(Sub', R')` to
`(Sub, R)` while preserving relative dimension, top arithmetic intersection, and geometric
degree. -/
theorem normalizedArithHeight_pullback {Sub Sub' R R' : Type*}
    (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    (subDim' : Sub' → ℕ) (arithTopSelf' geomDeg' : Sub' → R' → ℝ)
    (pushSub : Sub' → Sub) (pullClass : R → R')
    {Z' : Sub'} {L : R}
    (hdim : subDim (pushSub Z') = subDim' Z')
    (htop : arithTopSelf (pushSub Z') L = arithTopSelf' Z' (pullClass L))
    (hdeg : geomDeg (pushSub Z') L = geomDeg' Z' (pullClass L)) :
    normalizedArithHeight subDim' arithTopSelf' geomDeg' Z' (pullClass L) =
      normalizedArithHeight subDim arithTopSelf geomDeg (pushSub Z') L := by
  simp only [normalizedArithHeight, hdim, htop, hdeg]

/-- Monotonicity of `normalizedArithHeight` in the top self-intersection when `0 < geomDeg Z L`. -/
theorem normalizedArithHeight_mono {Sub R : Type*}
    (subDim : Sub → ℕ) (arithTopSelf₁ arithTopSelf₂ geomDeg : Sub → R → ℝ)
    {Z : Sub} {L : R} (hdeg_pos : 0 < geomDeg Z L)
    (hle : arithTopSelf₁ Z L ≤ arithTopSelf₂ Z L) :
    normalizedArithHeight subDim arithTopSelf₁ geomDeg Z L ≤
      normalizedArithHeight subDim arithTopSelf₂ geomDeg Z L := by
  refine div_le_div_of_nonneg_right hle ?_
  have hdim_pos : (0 : ℝ) ≤ (subDim Z + 1 : ℕ) := Nat.cast_nonneg _
  exact mul_nonneg hdim_pos hdeg_pos.le

/-- Positivity characterization of `normalizedArithHeight`: when `0 < geomDeg Z L`,
`0 < normalizedArithHeight subDim arithTopSelf geomDeg Z L ↔ 0 < arithTopSelf Z L`. -/
theorem normalizedArithHeight_pos_iff {Sub R : Type*}
    (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    {Z : Sub} {L : R} (hdeg_pos : 0 < geomDeg Z L) :
    0 < normalizedArithHeight subDim arithTopSelf geomDeg Z L ↔ 0 < arithTopSelf Z L := by
  have hden_pos : 0 < ((subDim Z + 1 : ℕ) : ℝ) * geomDeg Z L :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hdeg_pos
  rw [normalizedArithHeight, div_pos_iff_of_pos_right hden_pos]

/-- Upper bound on `normalizedArithHeight` from an upper bound on `arithTopSelf` when
`subDim Z = d` and `0 ≤ geomDeg Z L`. -/
theorem normalizedArithHeight_le_div_of_le {Sub R : Type*}
    (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    {Z : Sub} {L : R} {d : ℕ} {v : ℝ} (hZ_dim : subDim Z = d)
    (hdeg_nonneg : 0 ≤ geomDeg Z L) (hle : arithTopSelf Z L ≤ v) :
    normalizedArithHeight subDim arithTopSelf geomDeg Z L ≤
      v / (((d + 1 : ℕ) : ℝ) * geomDeg Z L) := by
  rw [normalizedArithHeight, hZ_dim]
  exact div_le_div_of_nonneg_right hle (mul_nonneg (Nat.cast_nonneg _) hdeg_nonneg)

/-- Evaluation of `normalizedArithHeight` when `arithTopSelf Z L = (subDim Z + 1) * c * geomDeg Z L`
and `geomDeg Z L ≠ 0`. -/
theorem normalizedArithHeight_eq_of_eq_mul {Sub R : Type*}
    (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    {Z : Sub} {L : R} {c : ℝ} (hdeg : geomDeg Z L ≠ 0)
    (heq : arithTopSelf Z L = ((subDim Z + 1 : ℕ) : ℝ) * c * geomDeg Z L) :
    normalizedArithHeight subDim arithTopSelf geomDeg Z L = c := by
  rw [normalizedArithHeight, heq]
  have hdim_ne : (((subDim Z + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [hdim_ne, hdeg]

/-- **Normalized arithmetic height** of an arithmetic Chow class `L : R` in an
`IsArithmeticChowRing n` (`n = dim X + 1`):
`h_hat(L) = arithVol arithDeg n L / (n * complexVol chern complexInt n L)`. -/
@[expose]
def chowNormalizedArithHeight {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (n : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ) (L : R) : ℝ :=
  arithVol arithDeg n L / ((n : ℝ) * complexVol chern complexInt n L)

/-- Equivalence between a normalized volume quotient `a / (n * c)` and
`chowNormalizedArithHeight` whenever `a = arithVol arithDeg n L` and
`c = complexVol chern complexInt n L`. -/
theorem div_eq_chowNormalizedArithHeight {R Ω : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing Ω] [Algebra ℝ Ω] {n : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {L : R} {a c : ℝ}
    (ha : a = arithVol arithDeg n L) (hc : c = complexVol chern complexInt n L) :
    a / ((n : ℝ) * c) = chowNormalizedArithHeight n arithDeg chern complexInt L := by
  rw [ha, hc, chowNormalizedArithHeight]

section ChowNormalizedProps

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
variable {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
  {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
  [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]

include dim hA in
/-- Constant-metric twist invariance in any `IsArithmeticChowRing`:
`h_hat(L + constMetric pureArchClosed c) = h_hat(L) + c` when `1 ≤ n` and `complexVol ≠ 0`. -/
theorem chowNormalizedArithHeight_add_constMetric {n : ℕ} (hn : 1 ≤ n) (L : R) (c : ℝ)
    (hvol : complexVol chern complexInt n L ≠ 0) :
    chowNormalizedArithHeight n arithDeg chern complexInt (L + constMetric pureArchClosed c) =
      chowNormalizedArithHeight n arithDeg chern complexInt L + c := by
  have hchern : chern (L + constMetric pureArchClosed c) = chern L := by
    rw [map_add, constMetric_def,
      IsArithmeticChowRing.chern_pureArchClosed_apply (dim := dim)
        (arithDeg := arithDeg) (complexInt := complexInt),
      add_zero]
  have hcvol : complexVol chern complexInt n (L + constMetric pureArchClosed c) =
      complexVol chern complexInt n L := by
    rw [complexVol_def, complexVol_def, hchern]
  have havol : arithVol arithDeg n (L + constMetric pureArchClosed c) =
      arithVol arithDeg n L + (n : ℝ) * c * complexVol chern complexInt n L :=
    arithVol_add_constMetric (dim := dim) (pureArchClosed := pureArchClosed) hn L c
  rw [chowNormalizedArithHeight, chowNormalizedArithHeight, havol, hcvol]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  field_simp [hn_ne, hvol]

/-- Scaling homogeneity in any `IsArithmeticChowRing`:
`h_hat(m • L) = m * h_hat(L)` for `1 ≤ n` and `m ≠ 0`. -/
theorem chowNormalizedArithHeight_smul {n : ℕ} (hn : 1 ≤ n) (L : R) {m : ℝ} (hm : m ≠ 0) :
    chowNormalizedArithHeight n arithDeg chern complexInt (m • L) =
      m * chowNormalizedArithHeight n arithDeg chern complexInt L := by
  rw [chowNormalizedArithHeight, chowNormalizedArithHeight, arithVol_smul,
    complexVol_def, complexVol_def, map_smul, smul_pow, map_smul, smul_eq_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one]
  simp only [Nat.add_sub_cancel, pow_succ]
  have hm_pow : m ^ d ≠ 0 := pow_ne_zero d hm
  have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  by_cases hcv : complexInt (chern L ^ d) = 0
  · simp [hcv]
  · field_simp [hm, hm_pow, hd_ne, hcv]

include dim pureArchClosed hA in
/-- Invariance of `chowNormalizedArithHeight` under numerical equivalence when complex
integration is nondegenerate. -/
theorem chowNormalizedArithHeight_eq_of_isNumericallyEquiv
    (hNondeg : ∀ ω : Ω, (∀ g : Ω, complexInt (ω * g) = 0) → ω = 0)
    (n : ℕ) {L₁ L₂ : R} (h : IsNumericallyEquiv arithDeg L₁ L₂) :
    chowNormalizedArithHeight n arithDeg chern complexInt L₁ =
      chowNormalizedArithHeight n arithDeg chern complexInt L₂ := by
  rw [chowNormalizedArithHeight, chowNormalizedArithHeight,
    arithVol_eq_of_isNumericallyEquiv h n,
    complexVol_eq_of_isNumericallyEquiv (dim := dim) (pureArchClosed := pureArchClosed) hNondeg h n]

end ChowNormalizedProps

/-- Functoriality of `chowNormalizedArithHeight` under an arithmetic Chow pullback
`(f : R →ₐ[ℝ] R', g : Ω →ₐ[ℝ] Ω')` intertwining `arithDeg`, `chern`, and `complexInt`. -/
theorem chowNormalizedArithHeight_map
    {R Ω R' Ω' : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    [CommRing R'] [Algebra ℝ R'] [CommRing Ω'] [Algebra ℝ Ω']
    (n : ℕ)
    (arithDeg : R →ₗ[ℝ] ℝ) (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ)
    (arithDeg' : R' →ₗ[ℝ] ℝ) (chern' : R' →ₐ[ℝ] Ω') (complexInt' : Ω' →ₗ[ℝ] ℝ)
    (f : R →ₐ[ℝ] R') (g : Ω →ₐ[ℝ] Ω')
    (harith : ∀ x : R, arithDeg' (f x) = arithDeg x)
    (hchern : ∀ x : R, chern' (f x) = g (chern x))
    (hint : ∀ ω : Ω, complexInt' (g ω) = complexInt ω)
    (L : R) :
    chowNormalizedArithHeight n arithDeg' chern' complexInt' (f L) =
      chowNormalizedArithHeight n arithDeg chern complexInt L := by
  rw [chowNormalizedArithHeight, chowNormalizedArithHeight, arithVol_def, arithVol_def,
    complexVol_def, complexVol_def, ← map_pow f, harith, hchern, ← map_pow g, hint]

/-- Exact normalized height of the canonical arithmetic hyperplane class
`projectiveHyperplaneClass (d + 1) h` in `ProjectiveArithChowRing (d + 1)`:
`h_hat = h`. -/
@[simp]
theorem chowNormalizedArithHeight_projectiveHyperplaneClass (d : ℕ) (c₀ h : ℝ) :
    chowNormalizedArithHeight (d + 1) (projectiveArithDeg (d + 1) c₀)
        (projectiveChern (d + 1)) (truncatedComplexInt (d + 1))
        (projectiveHyperplaneClass (d + 1) h) = h := by
  have hd1 : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
  rw [chowNormalizedArithHeight, arithVol_projectiveHyperplaneClass hd1 c₀ h,
    complexVol_projectiveHyperplaneClass hd1 h, mul_one]
  have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  exact mul_div_cancel_left₀ h hd_ne

end NormalizedArithHeight

/-! ### Part 5: Noetherian Essential-to-Absolute Positivity and Varieties -/

section NoetherianAndVarieties

/-- On an integral finite-type variety `X` over a field `K`, closed subsets of codimension at
least `1` (`codimGeCloseds X (X.varietyDim K) 1`) are precisely the proper closed subsets
`Y ≠ ⊤`. -/
theorem isVarietyOver_mem_codimGeCloseds_one_iff_ne_top {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [hX : X.IsVarietyOver K] {Y : Closeds X} :
    Y ∈ codimGeCloseds X (X.varietyDim K) 1 ↔ Y ≠ ⊤ := by
  have hiff := (Scheme.isVarietyOver_iff K (X := X)).mp hX
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hiff.2.2.1
  exact mem_codimGeCloseds_one_iff_ne_top (Scheme.topologicalKrullDim_eq_varietyDim K)

variable {P X : Type*} [TopologicalSpace X]

/-- **Zhang's Noetherian-induction positivity criterion**: on any `NoetherianSpace X`, if every
nonempty irreducible closed subset `Y : Closeds X` meeting `ι '' S` satisfies
`0 < zariskiEssentialMinimum ι h {x ∈ S | ι x ∈ (Y : Set X)}`, then `h` admits a uniform strictly
positive lower bound `θ > 0` on all of `S`. -/
theorem exists_pos_le_of_forall_irreducible_zariskiEssentialMinimum_pos [NoetherianSpace X]
    (ι : P → X) (h : P → ℝ) (S : Set P)
    (hpos : ∀ Y : Closeds X, (Y : Set X).Nonempty → IsIrreducible (Y : Set X) →
      (ι '' {x ∈ S | ι x ∈ (Y : Set X)}).Nonempty →
      0 < zariskiEssentialMinimum ι h {x ∈ S | ι x ∈ (Y : Set X)}) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ S, θ ≤ h x := by
  have hclosed : ∀ Y : Closeds X, ∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ S, ι x ∈ (Y : Set X) → θ ≤ h x := by
    intro Y
    refine WellFoundedLT.induction
      (motive := fun Z : Closeds X ↦ ∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ S, ι x ∈ (Z : Set X) → θ ≤ h x)
      Y fun Y ih ↦ ?_
    rcases eq_or_ne Y ⊥ with rfl | hYne
    · refine ⟨1, zero_lt_one, fun x _ hx ↦ ?_⟩
      exfalso
      exact hx
    · by_cases hirr : IsPreirreducible (Y : Set X)
      · have hYirred : IsIrreducible (Y : Set X) := ⟨Closeds.coe_nonempty.2 hYne, hirr⟩
        let S_Y : Set P := {x ∈ S | ι x ∈ (Y : Set X)}
        by_cases hSY : (ι '' S_Y).Nonempty
        · have hmu_pos : 0 < zariskiEssentialMinimum ι h S_Y :=
            hpos Y (Closeds.coe_nonempty.2 hYne) hYirred hSY
          have hbdd_gen : BddBelow (zariskiGenericThresholds ι h S_Y) := by
            by_contra hnb
            rw [zariskiEssentialMinimum, Real.sInf_of_not_bddBelow hnb] at hmu_pos
            exact lt_irrefl 0 hmu_pos
          let θ₀ := zariskiEssentialMinimum ι h S_Y / 2
          have hθ₀_pos : 0 < θ₀ := half_pos hmu_pos
          have hθ₀_not : θ₀ ∉ zariskiGenericThresholds ι h S_Y := by
            intro hmem
            have hle : zariskiEssentialMinimum ι h S_Y ≤ θ₀ := csInf_le hbdd_gen hmem
            dsimp only [θ₀] at hle
            linarith
          change ¬ ∀ U : Set X, IsOpen U → (U ∩ (ι '' S_Y)).Nonempty →
            (U ∩ (ι '' {x ∈ S_Y | h x ≤ θ₀})).Nonempty at hθ₀_not
          push Not at hθ₀_not
          obtain ⟨U, hU, ⟨y, hyU, x₀, hx₀SY, hy⟩, hUempty⟩ := hθ₀_not
          rw [← hy] at hyU
          let Z : Closeds X := Y ⊓ ⟨Uᶜ, isClosed_compl_iff.mpr hU⟩
          have hZ_lt : Z < Y := by
            refine lt_of_le_of_ne inf_le_left fun hZY ↦ ?_
            have hx₀Z : ι x₀ ∈ (Z : Set X) := hZY.symm ▸ hx₀SY.2
            exact hx₀Z.2 hyU
          obtain ⟨θ_Z, hθ_Z_pos, hθ_Z_bound⟩ := ih Z hZ_lt
          refine ⟨min θ₀ θ_Z, lt_min hθ₀_pos hθ_Z_pos, fun x hxS hxY ↦ ?_⟩
          by_cases hxZ : ι x ∈ (Z : Set X)
          · exact (min_le_right θ₀ θ_Z).trans (hθ_Z_bound x hxS hxZ)
          · have hxU : ι x ∈ U := by
              by_contra hnotU
              exact hxZ ⟨hxY, hnotU⟩
            have hnot_le : ¬ h x ≤ θ₀ := fun hle ↦
              (Set.not_nonempty_iff_eq_empty.mpr hUempty)
                ⟨ι x, hxU, x, ⟨⟨hxS, hxY⟩, hle⟩, rfl⟩
            exact (min_le_left θ₀ θ_Z).trans (not_le.mp hnot_le).le
        · refine ⟨1, zero_lt_one, fun x hxS hxY ↦ ?_⟩
          exfalso
          exact hSY ⟨ι x, x, ⟨hxS, hxY⟩, rfl⟩
      · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hirr
        obtain ⟨z₁, z₂, hz₁, hz₂, hsub, hz₁', hz₂'⟩ := hirr
        let Z₁ : Closeds X := Y ⊓ ⟨z₁, hz₁⟩
        let Z₂ : Closeds X := Y ⊓ ⟨z₂, hz₂⟩
        have hZ₁_lt : Z₁ < Y := inf_lt_left.2 hz₁'
        have hZ₂_lt : Z₂ < Y := inf_lt_left.2 hz₂'
        obtain ⟨θ₁, hθ₁_pos, hθ₁_bound⟩ := ih Z₁ hZ₁_lt
        obtain ⟨θ₂, hθ₂_pos, hθ₂_bound⟩ := ih Z₂ hZ₂_lt
        refine ⟨min θ₁ θ₂, lt_min hθ₁_pos hθ₂_pos, fun x hxS hxY ↦ ?_⟩
        rcases hsub hxY with hx₁ | hx₂
        · exact (min_le_left θ₁ θ₂).trans (hθ₁_bound x hxS ⟨hxY, hx₁⟩)
        · exact (min_le_right θ₁ θ₂).trans (hθ₂_bound x hxS ⟨hxY, hx₂⟩)
  obtain ⟨θ, hθ_pos, hθ_bound⟩ := hclosed ⊤
  exact ⟨θ, hθ_pos, fun x hxS ↦ hθ_bound x hxS trivial⟩

/-- Equivalence between a strictly positive absolute lower bound on `S` and strict positivity of
`zariskiEssentialMinimum` on every nonempty irreducible closed subset meeting `ι '' S`, assuming
generic thresholds exist on nonempty subvarieties. -/
theorem exists_pos_le_iff_forall_irreducible_zariskiEssentialMinimum_pos [NoetherianSpace X]
    (ι : P → X) (h : P → ℝ) (S : Set P)
    (hgen : ∀ Y : Closeds X, (ι '' {x ∈ S | ι x ∈ (Y : Set X)}).Nonempty →
      (zariskiGenericThresholds ι h {x ∈ S | ι x ∈ (Y : Set X)}).Nonempty) :
    (∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ S, θ ≤ h x) ↔
      ∀ Y : Closeds X, (Y : Set X).Nonempty → IsIrreducible (Y : Set X) →
        (ι '' {x ∈ S | ι x ∈ (Y : Set X)}).Nonempty →
        0 < zariskiEssentialMinimum ι h {x ∈ S | ι x ∈ (Y : Set X)} := by
  constructor
  · rintro ⟨θ, hθ_pos, hθ_bound⟩ Y _ _ hSY
    refine lt_of_lt_of_le hθ_pos (le_csInf (hgen Y hSY) fun η hη ↦ ?_)
    obtain ⟨_, ⟨x₀, hx₀SY, rfl⟩⟩ := id hSY
    obtain ⟨_, _, x, ⟨hxSY, hle⟩, _⟩ :=
      hη Set.univ isOpen_univ ⟨ι x₀, Set.mem_univ _, x₀, hx₀SY, rfl⟩
    exact (hθ_bound x hxSY.1).trans hle
  · exact exists_pos_le_of_forall_irreducible_zariskiEssentialMinimum_pos ι h S

/-- On an integral finite-type variety `X` over a field `K`, strict positivity of
`zariskiEssentialMinimum` on every nonempty irreducible closed subvariety meeting `ι '' S`
implies `0 < e_{d+1}(X, S, h)`. -/
theorem isVarietyOver_successiveMinimum_succ_pos
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [hX : X.IsVarietyOver K] {P : Type*} (ι : P → X) {h : P → ℝ} {S : Set P} (hS : S.Nonempty)
    (hbdd : BddBelow (h '' S))
    (hpos : ∀ Y : Closeds X, (Y : Set X).Nonempty → IsIrreducible (Y : Set X) →
      (ι '' {x ∈ S | ι x ∈ (Y : Set X)}).Nonempty →
      0 < zariskiEssentialMinimum ι h {x ∈ S | ι x ∈ (Y : Set X)}) :
    0 < successiveMinimum (X.varietyDim K) ι h S (X.varietyDim K + 1) := by
  have : IsNoetherian X := Scheme.IsVarietyOver.isNoetherian (K := K)
  have : NoetherianSpace X := inferInstance
  obtain ⟨θ, hθ_pos, hθ_bound⟩ :=
    exists_pos_le_of_forall_irreducible_zariskiEssentialMinimum_pos ι h S hpos
  rw [successiveMinimum_succ_eq_sInf (X.varietyDim K) ι hS hbdd]
  refine lt_of_lt_of_le hθ_pos (le_csInf (Set.Nonempty.image h hS) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hθ_bound x hx

end NoetherianAndVarieties

/-! ### Part 6: Non-Vacuity Witnesses -/

section Witnesses

private theorem successiveMinimum_spec_rat_witness :
    let X := Spec (.of ℚ)
    let P := Projectivization.mk ℚ (1 : Fin 2 → ℚ) (by simp)
    let h : X.Analytification ℚ → ℝ := fun _ ↦ absWeilLogHeight P
    codimGeCloseds X 0 1 = {⊥} ∧
      successiveMinimum 0 Scheme.Analytification.toScheme h Set.univ 1 = 0 := by
  intro X P h
  have hP0 : absWeilLogHeight P = 0 := by
    rw [show P = Projectivization.mk ℚ (1 : Fin 2 → ℚ) (by simp) from rfl,
      absWeilLogHeight_mk, TauCeti.absoluteProjectiveTupleHeight_one, Real.log_one]
  refine ⟨codimGeCloseds_succ_eq_singleton_bot X 0, ?_⟩
  let p₀ : X.Analytification ℚ := Spec.analytificationEquivAlgHom.symm (Algebra.ofId ℚ ℚ)
  have : Nonempty (X.Analytification ℚ) := ⟨p₀⟩
  have heq := successiveMinimum_succ_eq_sInf 0
    (Scheme.Analytification.toScheme (K := ℚ) (X := X)) (h := h) (S := Set.univ)
    Set.univ_nonempty ⟨0, fun _ ⟨_, _, hy⟩ ↦ by subst hy; simp [h, hP0]⟩
  simpa [h, hP0] using heq

private def affineLineRatEval (q : ℚ) :
    (Spec (.of (Polynomial ℚ))).Analytification ℚ :=
  Spec.analytificationEquivAlgHom.symm (Polynomial.aeval q)

private lemma affineLineRatEval_toScheme_mem_zeroLocus {q : ℚ} {f : Polynomial ℚ} :
    (affineLineRatEval q).toScheme ∈ PrimeSpectrum.zeroLocus ({f} : Set (Polynomial ℚ)) ↔
      f.eval q = 0 := by
  have hmem : (affineLineRatEval q).toScheme ∈
      (Spec (.of (Polynomial ℚ))).basicOpen ((Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv f) ↔
      (affineLineRatEval q).evalTop ((Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv f) ≠ 0 :=
    Scheme.Analytification.toScheme_mem_basicOpen_top_iff _ _
  rw [← Spec.analytificationEquivAlgHom_apply] at hmem
  have happ : Spec.analytificationEquivAlgHom (affineLineRatEval q) f = f.eval q := by
    simp [affineLineRatEval, Polynomial.aeval_def]
  rw [happ, AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of (Polynomial ℚ)) f]
    at hmem
  let pt : PrimeSpectrum (Polynomial ℚ) := (affineLineRatEval q).toScheme
  change pt ∈ PrimeSpectrum.basicOpen f ↔ _ at hmem
  rw [PrimeSpectrum.mem_basicOpen, not_iff_comm, not_not] at hmem
  change pt ∈ PrimeSpectrum.zeroLocus ({f} : Set (Polynomial ℚ)) ↔ _
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  exact hmem.symm

private lemma affineLinePoint_eval_X_eq_zero_iff
    (p : (Spec (.of (Polynomial ℚ))).Analytification ℚ) (f : Polynomial ℚ) :
    p.toScheme ∈ PrimeSpectrum.zeroLocus ({f} : Set (Polynomial ℚ)) ↔
      f.eval (Spec.analytificationEquivAlgHom p Polynomial.X) = 0 := by
  have hp : p = affineLineRatEval (Spec.analytificationEquivAlgHom p Polynomial.X) := by
    apply Spec.analytificationEquivAlgHom.injective
    ext1
    simp [affineLineRatEval]
  conv_lhs => rw [hp]
  exact affineLineRatEval_toScheme_mem_zeroLocus

private lemma log_two_le_logHeight₁_of_ne {q : ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    Real.log 2 ≤ _root_.Height.logHeight₁ q := by
  rw [_root_.Height.logHeight₁_eq_log_mulHeight₁]
  refine Real.log_le_log zero_lt_two ?_
  rw [Rat.mulHeight₁_eq_max]
  by_contra hlt
  push Not at hlt
  have hmax : max q.num.natAbs q.den < 2 := by exact_mod_cast hlt
  have hden : q.den < 2 := lt_of_le_of_lt (le_max_right _ _) hmax
  have hden1 : q.den = 1 := by
    have := q.pos
    omega
  have hnum : q.num.natAbs < 2 := lt_of_le_of_lt (le_max_left _ _) hmax
  have hnum_cases : q.num = 0 ∨ q.num = 1 ∨ q.num = -1 := by omega
  rcases hnum_cases with h | h | h
  · exact hq0 (Rat.ext h (by rw [hden1]; rfl))
  · exact hq1 (Rat.ext h (by rw [hden1]; rfl))
  · exact hqm1 (Rat.ext h (by rw [hden1]; rfl))

private theorem successiveMinimum_affineLine_rat_separation_witness :
    let X := Spec (.of (Polynomial ℚ))
    let h : X.Analytification ℚ → ℝ := fun p ↦
      min (Real.log 2) (_root_.Height.logHeight₁ (Spec.analytificationEquivAlgHom p Polynomial.X))
    successiveMinimum 1 Scheme.Analytification.toScheme h Set.univ 2 = 0 ∧
      successiveMinimum 1 Scheme.Analytification.toScheme h Set.univ 1 = Real.log 2 ∧
      zariskiEssentialMinimum Scheme.Analytification.toScheme h Set.univ = Real.log 2 ∧
      successiveMinimum 1 Scheme.Analytification.toScheme h Set.univ 2 <
        successiveMinimum 1 Scheme.Analytification.toScheme h Set.univ 1 := by
  intro X h
  have : Nonempty (X.Analytification ℚ) := ⟨affineLineRatEval 0⟩
  have hdim : topologicalKrullDim X = (1 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim ℚ, Scheme.varietyDim_spec_polynomial ℚ]
    rfl
  have hnonneg : ∀ p, 0 ≤ h p := fun p ↦
    le_min (Real.log_nonneg one_le_two) (_root_.Height.zero_le_logHeight₁ _)
  have hle_log2 : ∀ p, h p ≤ Real.log 2 := fun p ↦ min_le_left _ _
  have hp0 : h (affineLineRatEval 0) = 0 := by
    have hev : Spec.analytificationEquivAlgHom (affineLineRatEval 0) Polynomial.X = 0 := by
      simp [affineLineRatEval]
    simp only [h, hev, _root_.Height.logHeight₁_zero]
    exact min_eq_right (Real.log_nonneg one_le_two)
  have he2 : successiveMinimum 1 (Scheme.Analytification.toScheme (K := ℚ) (X := X))
      h Set.univ 2 = 0 := by
    have hsInf := successiveMinimum_succ_eq_sInf 1
      (Scheme.Analytification.toScheme (K := ℚ) (X := X)) (h := h) (S := Set.univ)
      Set.univ_nonempty ⟨0, fun _ ⟨p, _, hy⟩ ↦ hy ▸ hnonneg p⟩
    rw [hsInf]
    refine le_antisymm ?_
      (le_csInf (Set.Nonempty.image h Set.univ_nonempty) fun _ ⟨p, _, hy⟩ ↦ hy ▸ hnonneg p)
    exact csInf_le ⟨0, fun _ ⟨p, _, hy⟩ ↦ hy ▸ hnonneg p⟩ ⟨affineLineRatEval 0, Set.mem_univ _, hp0⟩
  let f₀ : Polynomial ℚ := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1)
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hval := congrArg (Polynomial.eval (2 : ℚ)) h0
    norm_num [f₀] at hval
  let Y₀ : Closeds X := ⟨PrimeSpectrum.zeroLocus ({f₀} : Set (Polynomial ℚ)),
    PrimeSpectrum.isClosed_zeroLocus _⟩
  have hY₀_ne : Y₀ ≠ ⊤ := by
    intro htop
    have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ)) ∈ Y₀ := by
      rw [htop]; trivial
    change (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ)) ∈
      PrimeSpectrum.zeroLocus ({f₀} : Set (Polynomial ℚ)) at hmem
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_bot]
      at hmem
    exact hf₀_ne hmem
  have hdense : Dense (Scheme.Analytification.toScheme (K := ℚ) (X := X) '' Set.univ) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial ℚ)).exists_subset_of_mem_open
        hxU hU
    have hg_ne : g ≠ 0 := by
      intro h0
      subst h0
      let x' : PrimeSpectrum (Polynomial ℚ) := x
      change x' ∈ (PrimeSpectrum.basicOpen (0 : Polynomial ℚ) : Set _) at hxg
      rw [PrimeSpectrum.basicOpen_zero, Opens.coe_bot] at hxg
      exact hxg
    obtain ⟨q, -, hq⟩ := (Set.infinite_univ (α := ℚ)).exists_notMem_finset g.roots.toFinset
    have hq_ne : g.eval q ≠ 0 := by
      intro heval
      apply hq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne]
      exact heval
    have hmem_basic : (affineLineRatEval q).toScheme ∈ PrimeSpectrum.basicOpen g := by
      let pt : PrimeSpectrum (Polynomial ℚ) := (affineLineRatEval q).toScheme
      change pt ∈ PrimeSpectrum.basicOpen g
      rw [PrimeSpectrum.mem_basicOpen]
      intro hmem
      have hzero : (affineLineRatEval q).toScheme ∈
          PrimeSpectrum.zeroLocus ({g} : Set (Polynomial ℚ)) := by
        change pt ∈ PrimeSpectrum.zeroLocus ({g} : Set (Polynomial ℚ))
        rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
        exact hmem
      rw [affineLineRatEval_toScheme_mem_zeroLocus] at hzero
      exact hq_ne hzero
    exact ⟨(affineLineRatEval q).toScheme, hgU hmem_basic,
      ⟨affineLineRatEval q, Set.mem_univ _, rfl⟩⟩
  have hlog2_gen : Real.log 2 ∈
      zariskiGenericThresholds
        (Scheme.Analytification.toScheme (K := ℚ) (X := X)) h Set.univ := by
    intro U _ ⟨y, hyU, p, hpS, hy⟩
    rw [← hy] at hyU
    exact ⟨p.toScheme, hyU, p, ⟨hpS, hle_log2 p⟩, rfl⟩
  have hbound_Y0 : ∀ p ∈ (Set.univ : Set (X.Analytification ℚ)),
      p.toScheme ∉ (Y₀ : Set X) → Real.log 2 ≤ h p := by
    intro p _ hpY0
    change p.toScheme ∉ PrimeSpectrum.zeroLocus ({f₀} : Set (Polynomial ℚ)) at hpY0
    rw [affineLinePoint_eval_X_eq_zero_iff] at hpY0
    set q := Spec.analytificationEquivAlgHom p Polynomial.X
    have hq0 : q ≠ 0 := fun hq ↦ hpY0 (by simp [f₀, q, hq])
    have hq1 : q ≠ 1 := fun hq ↦ hpY0 (by simp [f₀, q, hq])
    have hqm1 : q ≠ -1 := fun hq ↦ hpY0 (by simp [f₀, q, hq])
    exact le_min le_rfl (log_two_le_logHeight₁_of_ne hq0 hq1 hqm1)
  have hess : zariskiEssentialMinimum (Scheme.Analytification.toScheme (K := ℚ) (X := X))
      h Set.univ = Real.log 2 := by
    apply le_antisymm (csInf_le ⟨0, fun θ hθ ↦ by
      obtain ⟨_, _, p, ⟨_, hle⟩, _⟩ :=
        hθ Set.univ isOpen_univ ⟨(affineLineRatEval 0).toScheme, Set.mem_univ _,
          affineLineRatEval 0, Set.mem_univ _, rfl⟩
      exact (hnonneg p).trans hle⟩ hlog2_gen)
    refine le_csInf ⟨Real.log 2, hlog2_gen⟩ fun η hη ↦ ?_
    have hU_ne : (Y₀ : Set X)ᶜ.Nonempty := closed_compl_nonempty_of_ne_top hY₀_ne
    have hinter : ((Y₀ : Set X)ᶜ ∩
        Scheme.Analytification.toScheme (K := ℚ) (X := X) '' Set.univ).Nonempty :=
      hdense.inter_open_nonempty _ Y₀.isClosed.isOpen_compl hU_ne
    obtain ⟨_, hpU, p, ⟨hpS, hle⟩, rfl⟩ := hη (Y₀ : Set X)ᶜ Y₀.isClosed.isOpen_compl hinter
    exact (hbound_Y0 p hpS hpU).trans hle
  have he1 : successiveMinimum 1 (Scheme.Analytification.toScheme (K := ℚ) (X := X))
      h Set.univ 1 = Real.log 2 := by
    rw [successiveMinimum_one_eq_zariskiEssentialMinimum hdim hdense Set.univ_nonempty
      ⟨0, fun _ ⟨p, _, hy⟩ ↦ hy ▸ hnonneg p⟩ ⟨Real.log 2, hlog2_gen⟩, hess]
  exact ⟨he2, he1, hess, by rw [he2, he1]; exact Real.log_pos one_lt_two⟩

private theorem chowNormalizedArithHeight_projective_witness :
    chowNormalizedArithHeight 3 (projectiveArithDeg 3 0) (projectiveChern 3)
        (truncatedComplexInt 3) (projectiveHyperplaneClass 3 (Real.log 2)) = Real.log 2 ∧
      chowNormalizedArithHeight 3 (projectiveArithDeg 3 0) (projectiveChern 3)
        (truncatedComplexInt 3)
        ((2 : ℝ) • projectiveHyperplaneClass 3 (Real.log 2)) = 2 * Real.log 2 := by
  have h1 := chowNormalizedArithHeight_projectiveHyperplaneClass 2 0 (Real.log 2)
  have h2 := chowNormalizedArithHeight_smul (arithDeg := projectiveArithDeg 3 0)
    (chern := projectiveChern 3) (complexInt := truncatedComplexInt 3)
    (n := 3) (by omega) (projectiveHyperplaneClass 3 (Real.log 2)) (m := 2) two_ne_zero
  rw [h1] at h2
  exact ⟨h1, h2⟩

end Witnesses

end PaperLib.AlgebraicGeometry.SuccessiveMinima
