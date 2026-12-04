/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula.ChowlaSelbergPeriod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colmez CM Faltings Height Formula and Exact Averaged Colmez Formula

This module formalizes the Colmez CM Faltings height formula and the exact averaged Colmez formula
over all `2^g` CM types under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **CM involution spaces and CM types (`CmInvolution`, `CmType`)**: fixed-point-free complex
   conjugation `c` on `Ω` of size `2g`, CM types `Φ` (`Φ ⊔ c(Φ) = Ω`, `|Φ| = g`), `|CmType| = 2^g`,
   and direct sums (`CmInvolution.sum`, `CmType.sum`).
2. **Galois CM actions and Artin weights (`GaloisCmAction`, `colmezCount`, `artinWeight`)**:
   `a_Φ(σ) = |Φ ∩ σ Φ|` (`a_Φ(1) = g`, `a_Φ(σ) + a_Φ(c σ) = g`, `a_Φ(c) = 0`, inversion/conjugate
   invariance, sum additivity) and `μ_{Φ, χ}` (`μ_{Φ, 1} = g / 2`, even vanishing, reality).
3. **Colmez height functional (`ArtinCharacterSpectrum`, `colmezFaltingsHeight`)**: direct-sum
   additivity, conductor-scaling sensitivity, and `g = 1` compatibility with Chowla–Selberg
   `h_Fal(E_K) = -log (2π Ω_K)`.
4. **Exact Averaged Colmez Formula (`cmQuadInducedChar`, `avgArtinWeight`, `avg_colmezCount_eq`,
   `avg_colmezFaltingsHeight_eq`, `cmQuadInducedChar_eq_indQuadExtChar`)**: averaging over all `2^g`
   CM types yields `g / 2 + (1 / 2) Ind_{H^+}^G(χ_{E/E^+})`, canceling orthogonal Artin components.
5. **Closed `0`-binder realizations (`g = 1, 2, 3`) and sharp counterexamples**.

## References
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*,
  Ann. of Math. (2) **138** (1993), 625–683.
* T. Yang, *The Chowla–Selberg formula and the Colmez conjecture*,
  Canad. J. Math. **62** (2010), 456–472.
* X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*,
  Ann. of Math. (2) **187** (2018), 533–638.
* F. Andreatta, E. Z. Goren, B. Howard, K. Madapusi Pera, *Faltings heights of abelian varieties
  with complex multiplication*, Ann. of Math. (2) **187** (2018), 391–531.
-/

public noncomputable section

open scoped BigOperators Real
open Finset

namespace PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula

/-! ### 1. Abstract CM Involution Spaces, CM Types, and `2^g` Enumeration -/

section CmTypes

/-- A **CM involution space** on a finite set `Ω` of complex embeddings `Hom(E, ℂ)`: a
fixed-point-free involution `conj : Ω → Ω` modeling complex conjugation. -/
structure CmInvolution (Ω : Type*) where
  /-- Complex conjugation acting on `Ω`. -/
  conj : Ω → Ω
  /-- `conj (conj x) = x`. -/
  conj_involutive : Function.Involutive conj
  /-- Fixed-point-free (totally imaginary / CM condition). -/
  conj_ne_self : ∀ x : Ω, conj x ≠ x

namespace CmInvolution

variable {Ω Ω₁ Ω₂ : Type*}

/-- Double conjugation is the identity. -/
@[simp]
theorem conj_conj (S : CmInvolution Ω) (x : Ω) : S.conj (S.conj x) = x := S.conj_involutive x

/-- Complex conjugation is injective. -/
theorem conj_injective (S : CmInvolution Ω) : Function.Injective S.conj :=
  S.conj_involutive.injective

/-- Complex conjugation as a bijection `Ω ≃ Ω`. -/
@[expose]
def conjEquiv (S : CmInvolution Ω) : Ω ≃ Ω := S.conj_involutive.toPerm

/-- The **genus** `g = |Ω| / 2` of a finite CM involution space `Ω`. -/
@[expose]
def genus [Fintype Ω] (_S : CmInvolution Ω) : ℕ := Fintype.card Ω / 2

/-- Direct sum of two CM involution spaces (`Hom(E₁ × E₂, ℂ) ≃ Hom(E₁, ℂ) ⊕ Hom(E₂, ℂ)`). -/
@[expose]
def sum (S₁ : CmInvolution Ω₁) (S₂ : CmInvolution Ω₂) : CmInvolution (Ω₁ ⊕ Ω₂) where
  conj := Sum.map S₁.conj S₂.conj
  conj_involutive x := by cases x <;> simp [S₁.conj_conj, S₂.conj_conj]
  conj_ne_self x := by cases x <;> simp [S₁.conj_ne_self, S₂.conj_ne_self]

end CmInvolution

/-- A **CM type** `Φ` on a finite CM involution space `(Ω, conj)`: a subset `Φ ⊆ Ω` with
`Φ ∩ conj(Φ) = ∅` and `Φ ∪ conj(Φ) = Ω`. -/
structure CmType {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CmInvolution Ω) where
  /-- The underlying finite set of embeddings in `Φ`. -/
  toFinset : Finset Ω
  /-- `Φ` is disjoint from `conj(Φ)`. -/
  disjoint_conj : Disjoint toFinset (toFinset.image S.conj)
  /-- `Φ ∪ conj(Φ) = Ω`. -/
  union_conj : toFinset ∪ toFinset.image S.conj = Finset.univ

namespace CmType

variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Ω₁] [DecidableEq Ω₁]
  [Fintype Ω₂] [DecidableEq Ω₂] {S : CmInvolution Ω} {S₁ : CmInvolution Ω₁} {S₂ : CmInvolution Ω₂}

/-- Extensionality for CM types. -/
@[ext]
theorem ext {Φ Ψ : CmType S} (h : Φ.toFinset = Ψ.toFinset) : Φ = Ψ := by
  cases Φ; cases Ψ; congr

/-- Decidable equality on `CmType S` induced from `Finset Ω`. -/
instance instDecidableEq : DecidableEq (CmType S) := fun Φ Ψ ↦
  if h : Φ.toFinset = Ψ.toFinset then isTrue (CmType.ext h)
  else isFalse fun heq ↦ h (congrArg CmType.toFinset heq)

/-- Membership in `conj(Φ)` is equivalent to conjugate membership in `Φ`. -/
theorem mem_image_conj (Φ : CmType S) (x : Ω) :
    x ∈ Φ.toFinset.image S.conj ↔ S.conj x ∈ Φ.toFinset :=
  ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩; simpa [S.conj_conj] using hy,
   fun hx ↦ Finset.mem_image.mpr ⟨S.conj x, hx, S.conj_conj x⟩⟩

/-- **Partition characterization**: `x ∈ Φ ↔ conj x ∉ Φ`. -/
theorem mem_iff_conj_not_mem (Φ : CmType S) (x : Ω) :
    x ∈ Φ.toFinset ↔ S.conj x ∉ Φ.toFinset :=
  ⟨fun hx hcx ↦ Finset.disjoint_left.mp Φ.disjoint_conj hx ((Φ.mem_image_conj x).mpr hcx),
   fun hcx ↦ by
    have hu : x ∈ Φ.toFinset ∪ Φ.toFinset.image S.conj := by
      rw [Φ.union_conj]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hu with hx | hx
    · exact hx
    · exact False.elim (hcx ((Φ.mem_image_conj x).mp hx))⟩

/-- No element lies in both `Φ` and `conj(Φ)`. -/
theorem not_mem_and_conj_mem (Φ : CmType S) (x : Ω) :
    ¬ (x ∈ Φ.toFinset ∧ S.conj x ∈ Φ.toFinset) :=
  fun ⟨hx, hcx⟩ ↦ (Φ.mem_iff_conj_not_mem x).mp hx hcx

/-- Every `x ∈ Ω` belongs to either `Φ` or `conj(Φ)`. -/
theorem mem_or_conj_mem (Φ : CmType S) (x : Ω) : x ∈ Φ.toFinset ∨ S.conj x ∈ Φ.toFinset := by
  by_cases hx : x ∈ Φ.toFinset
  · exact Or.inl hx
  · exact Or.inr (by rwa [← not_not (a := S.conj x ∈ Φ.toFinset), ← Φ.mem_iff_conj_not_mem])

/-- Construct a `CmType S` from any subset `T : Finset Ω` satisfying `x ∈ T ↔ S.conj x ∉ T`. -/
@[expose]
def ofMemIff (S : CmInvolution Ω) (T : Finset Ω) (hT : ∀ x : Ω, x ∈ T ↔ S.conj x ∉ T) :
    CmType S where
  toFinset := T
  disjoint_conj := Finset.disjoint_left.mpr fun x hx hix ↦ by
    rcases Finset.mem_image.mp hix with ⟨y, hy, rfl⟩
    exact (hT y).mp hy (by simpa [S.conj_conj] using hx)
  union_conj := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    by_cases hx : x ∈ T
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨S.conj x, by by_contra hnc; exact hx ((hT x).mpr hnc), S.conj_conj x⟩)

/-- `2 * |Φ| = |Ω|` for every CM type `Φ`. -/
theorem two_mul_card (Φ : CmType S) : 2 * Φ.toFinset.card = Fintype.card Ω := by
  have hcard : Φ.toFinset.card + (Φ.toFinset.image S.conj).card = Fintype.card Ω := by
    rw [← Finset.card_union_of_disjoint Φ.disjoint_conj, Φ.union_conj, Finset.card_univ]
  rw [Finset.card_image_of_injective _ S.conj_injective] at hcard; omega

/-- Every CM type has cardinality equal to the genus `S.genus`. -/
theorem card_eq_genus (Φ : CmType S) : Φ.toFinset.card = S.genus := by
  have := Φ.two_mul_card; unfold CmInvolution.genus; omega

/-- The **conjugate CM type** `conj(Φ)`. -/
@[expose]
def conjType (Φ : CmType S) : CmType S :=
  ofMemIff S (Φ.toFinset.image S.conj) fun x ↦ by
    rw [Φ.mem_image_conj, Φ.mem_image_conj, S.conj_conj]
    exact (Φ.mem_iff_conj_not_mem (S.conj x)).trans (by rw [S.conj_conj])

/-- Double conjugation returns the original CM type. -/
@[simp]
theorem conjType_conjType (Φ : CmType S) : Φ.conjType.conjType = Φ := by
  ext x; change x ∈ Φ.conjType.toFinset.image S.conj ↔ _
  rw [Φ.conjType.mem_image_conj]; change S.conj x ∈ Φ.toFinset.image S.conj ↔ _
  rw [Φ.mem_image_conj, S.conj_conj]

/-- Direct sum of two CM types `Φ₁` on `Ω₁` and `Φ₂` on `Ω₂`. -/
@[expose]
def sum (Φ₁ : CmType S₁) (Φ₂ : CmType S₂) : CmType (S₁.sum S₂) :=
  ofMemIff (S₁.sum S₂) (Φ₁.toFinset.disjSum Φ₂.toFinset) fun x ↦ by
    cases x with
    | inl a => simpa [CmInvolution.sum] using Φ₁.mem_iff_conj_not_mem a
    | inr b => simpa [CmInvolution.sum] using Φ₂.mem_iff_conj_not_mem b

/-- Canonical `Fintype` instance on `CmType S`. -/
instance instFintype : Fintype (CmType S) :=
  Fintype.ofEquiv
    { T : Finset Ω // Disjoint T (T.image S.conj) ∧ T ∪ T.image S.conj = Finset.univ }
    { toFun := fun T ↦ ⟨T.1, T.2.1, T.2.2⟩
      invFun := fun Φ ↦ ⟨Φ.toFinset, Φ.disjoint_conj, Φ.union_conj⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Build the CM type specified by a Boolean sign choice `s : Φ₀.toFinset → Bool`. -/
@[expose]
def ofSign (Φ₀ : CmType S) (s : Φ₀.toFinset → Bool) : CmType S :=
  ofMemIff S
    (Finset.univ.filter fun y ↦
      if hy : y ∈ Φ₀.toFinset then s ⟨y, hy⟩ = true
      else s ⟨S.conj y, by rwa [← not_not (a := S.conj y ∈ Φ₀.toFinset),
        ← Φ₀.mem_iff_conj_not_mem]⟩ = false)
    fun y ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : y ∈ Φ₀.toFinset
      · have hcy := (Φ₀.mem_iff_conj_not_mem y).mp hy
        simp only [hy, hcy, ↓reduceDIte, S.conj_conj, Bool.not_eq_false]
      · have hcy : S.conj y ∈ Φ₀.toFinset := by
          rwa [← not_not (a := S.conj y ∈ Φ₀.toFinset), ← Φ₀.mem_iff_conj_not_mem]
        simp only [hy, hcy, ↓reduceDIte, Bool.not_eq_true]

/-- The canonical pair representative in `Φ₀.toFinset` of any embedding `y : Ω`. -/
@[expose]
def pairRep (Φ₀ : CmType S) (y : Ω) : Φ₀.toFinset :=
  if hy : y ∈ Φ₀.toFinset then ⟨y, hy⟩
  else ⟨S.conj y, by rwa [← not_not (a := S.conj y ∈ Φ₀.toFinset), ← Φ₀.mem_iff_conj_not_mem]⟩

/-- The Boolean orientation of `y : Ω` relative to `Φ₀`. -/
@[expose]
def pairBit (Φ₀ : CmType S) (y : Ω) : Bool := decide (y ∈ Φ₀.toFinset)

/-- Membership in `ofSign Φ₀ s` reduces to `s (pairRep Φ₀ y) = pairBit Φ₀ y`. -/
theorem mem_ofSign_iff (Φ₀ : CmType S) (s : Φ₀.toFinset → Bool) (y : Ω) :
    y ∈ (ofSign Φ₀ s).toFinset ↔ s (pairRep Φ₀ y) = pairBit Φ₀ y := by
  simp only [ofSign, ofMemIff, pairRep, pairBit, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hy : y ∈ Φ₀.toFinset <;> simp [hy]

/-- Two embeddings share the same `pairRep` iff they are equal or complex conjugates. -/
theorem pairRep_eq_iff (Φ₀ : CmType S) (x y : Ω) :
    pairRep Φ₀ x = pairRep Φ₀ y ↔ x = y ∨ x = S.conj y := by
  unfold pairRep
  by_cases hx : x ∈ Φ₀.toFinset <;> by_cases hy : y ∈ Φ₀.toFinset <;>
    simp only [hx, hy, ↓reduceDIte, Subtype.mk.injEq]
  · exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ False.elim (Φ₀.not_mem_and_conj_mem y ⟨hy, h' ▸ hx⟩)⟩
  · exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ False.elim (hy (h' ▸ hx))) id⟩
  · exact ⟨fun h ↦ Or.inr (by rw [← S.conj_conj x, h]),
      fun h ↦ h.elim (fun h' ↦ False.elim (hx (h' ▸ hy))) fun h' ↦ by rw [h', S.conj_conj]⟩
  · exact ⟨fun h ↦ Or.inl (S.conj_injective h),
      fun h ↦ h.elim (fun h' ↦ by rw [h']) fun h' ↦ False.elim (hx (by
        rw [h']; rwa [← not_not (a := S.conj y ∈ Φ₀.toFinset), ← Φ₀.mem_iff_conj_not_mem]))⟩

/-- Explicit bijection `CmType S ≃ (Φ₀.toFinset → Bool)` for any reference CM type `Φ₀`. -/
@[expose]
def signEquiv (Φ₀ : CmType S) : CmType S ≃ (Φ₀.toFinset → Bool) where
  toFun Φ x := decide (x.1 ∈ Φ.toFinset)
  invFun := ofSign Φ₀
  left_inv Φ := by
    ext y; rw [mem_ofSign_iff]; unfold pairRep pairBit
    by_cases hy : y ∈ Φ₀.toFinset
    · simp [hy]
    · simp only [hy, ↓reduceDIte, decide_false, decide_eq_false_iff_not]
      exact (Φ.mem_iff_conj_not_mem y).symm
  right_inv s := funext fun x ↦ by
    have hx := mem_ofSign_iff Φ₀ s x.1
    rw [show pairRep Φ₀ x.1 = x by simp [pairRep, x.2],
      show pairBit Φ₀ x.1 = true by simp [pairBit, x.2]] at hx
    simp [hx]

end CmType

/-- Every finite CM involution space admits at least one CM type. -/
theorem CmInvolution.nonempty_cmType {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CmInvolution Ω) : Nonempty (CmType S) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin Ω
  refine ⟨CmType.ofMemIff S (Finset.univ.filter fun x ↦ e x < e (S.conj x)) fun x ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S.conj_conj, not_lt]
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun h ↦ S.conj_ne_self x (e.injective h).symm⟩

/-- For every finite CM involution space, `2 * S.genus = Fintype.card Ω`. -/
theorem CmInvolution.two_mul_genus {Ω : Type*} [Fintype Ω] (S : CmInvolution Ω) :
    2 * S.genus = Fintype.card Ω := by
  classical
  obtain ⟨Φ⟩ := S.nonempty_cmType; rw [← Φ.card_eq_genus, Φ.two_mul_card]

/-- **Genus additivity** under direct sum of CM involution spaces. -/
theorem CmInvolution.genus_sum {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (S₁ : CmInvolution Ω₁) (S₂ : CmInvolution Ω₂) :
    (S₁.sum S₂).genus = S₁.genus + S₂.genus := by
  have h1 := S₁.two_mul_genus; have h2 := S₂.two_mul_genus
  have h12 := (S₁.sum S₂).two_mul_genus; rw [Fintype.card_sum] at h12; omega

/-- **Exact CM type count**: every finite CM involution space of genus `g` has `2^g` CM types. -/
theorem card_cmType_eq_two_pow_genus {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CmInvolution Ω) : Fintype.card (CmType S) = 2 ^ S.genus := by
  obtain ⟨Φ₀⟩ := S.nonempty_cmType
  rw [Fintype.card_congr Φ₀.signEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Φ₀.card_eq_genus]

end CmTypes

/-! ### 2. Galois CM Actions, Reflex Multiplicity `a_Φ(σ)`, and Artin Weights `μ_{Φ, χ}` -/

section GaloisActionAndWeights

/-- A **Galois CM action** of `G` (`Gal(L / ℚ)`) on `(Ω, conj)` with central involution `c ∈ G`. -/
structure GaloisCmAction (G : Type*) [Group G] {Ω : Type*} (S : CmInvolution Ω) where
  /-- Left action of `G` on `Ω`. -/
  act : G → Ω → Ω
  /-- `1 • x = x`. -/
  one_act : ∀ x : Ω, act 1 x = x
  /-- `(g * h) • x = g • (h • x)`. -/
  mul_act : ∀ g h : G, ∀ x : Ω, act (g * h) x = act g (act h x)
  /-- Complex conjugation element `c ∈ G`. -/
  conjElem : G
  /-- `c • x = S.conj x`. -/
  conjElem_act : ∀ x : Ω, act conjElem x = S.conj x
  /-- `c * c = 1`. -/
  conjElem_sq : conjElem * conjElem = 1
  /-- `c` is central in `G`. -/
  conjElem_comm : ∀ g : G, conjElem * g = g * conjElem

namespace GaloisCmAction

section
variable {G G' Ω Ω₁ Ω₂ : Type*} [Group G] [Group G']
  {S : CmInvolution Ω} {S₁ : CmInvolution Ω₁} {S₂ : CmInvolution Ω₂}

/-- Left inverse action cancels `A.act g`. -/
@[simp]
theorem act_inv_act (A : GaloisCmAction G S) (g : G) (x : Ω) : A.act g⁻¹ (A.act g x) = x := by
  rw [← A.mul_act, inv_mul_cancel, A.one_act]

/-- Right inverse action cancels `A.act g⁻¹`. -/
@[simp]
theorem act_act_inv (A : GaloisCmAction G S) (g : G) (x : Ω) : A.act g (A.act g⁻¹ x) = x := by
  rw [← A.mul_act, mul_inv_cancel, A.one_act]

/-- `A.act g` is injective for every `g : G`. -/
theorem act_injective (A : GaloisCmAction G S) (g : G) : Function.Injective (A.act g) :=
  fun _ _ h ↦ by simpa using congrArg (A.act g⁻¹) h

/-- Every Galois element `g : G` commutes with `S.conj`. -/
theorem act_conj (A : GaloisCmAction G S) (g : G) (x : Ω) :
    A.act g (S.conj x) = S.conj (A.act g x) := by
  rw [← A.conjElem_act x, ← A.mul_act, ← A.conjElem_comm g, A.mul_act, A.conjElem_act]

/-- `conjElem⁻¹ = conjElem`. -/
@[simp]
theorem conjElem_inv (A : GaloisCmAction G S) : A.conjElem⁻¹ = A.conjElem :=
  inv_eq_of_mul_eq_one_right A.conjElem_sq

/-- Direct sum of two Galois CM actions of `G` on `Ω₁` and `Ω₂`. -/
@[expose]
def sum (A₁ : GaloisCmAction G S₁) (A₂ : GaloisCmAction G S₂) (hc : A₁.conjElem = A₂.conjElem) :
    GaloisCmAction G (S₁.sum S₂) where
  act g := Sum.map (A₁.act g) (A₂.act g)
  one_act x := by cases x <;> simp [A₁.one_act, A₂.one_act]
  mul_act g h x := by cases x <;> simp [A₁.mul_act, A₂.mul_act]
  conjElem := A₁.conjElem
  conjElem_act x := by
    cases x with
    | inl a => simp [CmInvolution.sum, A₁.conjElem_act]
    | inr b => simp [CmInvolution.sum, hc, A₂.conjElem_act]
  conjElem_sq := A₁.conjElem_sq
  conjElem_comm := A₁.conjElem_comm

/-- Pull back a Galois CM action along a homomorphism `φ : G' →* G` carrying `c'` to `c`. -/
@[expose]
def pullback (φ : G' →* G) (A : GaloisCmAction G S) (c' : G')
    (hφc : φ c' = A.conjElem) (hc'sq : c' * c' = 1) (hc'comm : ∀ g : G', c' * g = g * c') :
    GaloisCmAction G' S where
  act g x := A.act (φ g) x
  one_act x := by simp [A.one_act]
  mul_act g h x := by simp [A.mul_act]
  conjElem := c'
  conjElem_act x := by simp [hφc, A.conjElem_act]
  conjElem_sq := hc'sq
  conjElem_comm := hc'comm

end

/-- The regular CM involution on a group `G` with an involution `c ≠ 1`. -/
@[expose]
def regularInv (G : Type*) [Group G] (c : G) (hcsq : c * c = 1) (hcne : c ≠ 1) :
    CmInvolution G where
  conj g := c * g
  conj_involutive g := by dsimp only; rw [← mul_assoc, hcsq, one_mul]
  conj_ne_self g h := hcne (by simpa using congrArg (· * g⁻¹) h)

/-- The regular Galois CM action of an abelian group `G` on itself by left multiplication. -/
@[expose]
def regular (G : Type*) [CommGroup G] (c : G) (hcsq : c * c = 1) (hcne : c ≠ 1) :
    GaloisCmAction G (regularInv G c hcsq hcne) where
  act g x := g * x
  one_act := one_mul
  mul_act g h x := mul_assoc g h x
  conjElem := c
  conjElem_act _ := rfl
  conjElem_sq := hcsq
  conjElem_comm g := mul_comm c g

end GaloisCmAction

variable {G Ω Ω₁ Ω₂ : Type*} [Group G] [Fintype Ω] [DecidableEq Ω]
  [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
  {S : CmInvolution Ω} {S₁ : CmInvolution Ω₁} {S₂ : CmInvolution Ω₂}

/-- The **Colmez reflex multiplicity function** `a_Φ(σ) = |Φ ∩ σ Φ|` on `G`. -/
@[expose]
def colmezCount (A : GaloisCmAction G S) (Φ : CmType S) (σ : G) : ℕ :=
  (Φ.toFinset.filter fun x ↦ A.act σ⁻¹ x ∈ Φ.toFinset).card

/-- `a_Φ(1) = g`. -/
theorem colmezCount_one (A : GaloisCmAction G S) (Φ : CmType S) :
    colmezCount A Φ 1 = S.genus := by
  unfold colmezCount; simp only [inv_one, A.one_act]
  rw [Finset.filter_true_of_mem fun _ hx ↦ hx, Φ.card_eq_genus]

/-- `a_Φ(c) = 0`. -/
theorem colmezCount_conjElem (A : GaloisCmAction G S) (Φ : CmType S) :
    colmezCount A Φ A.conjElem = 0 := by
  unfold colmezCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx; rw [A.conjElem_inv, A.conjElem_act]; exact (Φ.mem_iff_conj_not_mem x).mp hx

/-- **Fundamental reflection identity** `a_Φ(σ) + a_Φ(c σ) = g` for every `σ ∈ G`. -/
theorem colmezCount_add_conjElem_mul (A : GaloisCmAction G S) (Φ : CmType S) (σ : G) :
    colmezCount A Φ σ + colmezCount A Φ (A.conjElem * σ) = S.genus := by
  unfold colmezCount
  rw [show (Φ.toFinset.filter fun x ↦ A.act (A.conjElem * σ)⁻¹ x ∈ Φ.toFinset) =
      (Φ.toFinset.filter fun x ↦ ¬ (A.act σ⁻¹ x ∈ Φ.toFinset)) by
    ext x; simp only [Finset.mem_filter, mul_inv_rev, A.conjElem_inv, A.mul_act, A.conjElem_act]
    rw [A.act_conj, Φ.mem_iff_conj_not_mem (S.conj (A.act σ⁻¹ x)), S.conj_conj],
    Finset.card_filter_add_card_filter_not, Φ.card_eq_genus]

/-- **Inversion symmetry** `a_Φ(σ⁻¹) = a_Φ(σ)`. -/
theorem colmezCount_inv (A : GaloisCmAction G S) (Φ : CmType S) (σ : G) :
    colmezCount A Φ σ⁻¹ = colmezCount A Φ σ := by
  unfold colmezCount
  exact Finset.card_bij (fun x _ ↦ A.act σ x)
    (fun _ hx ↦ by
      simp only [Finset.mem_filter, inv_inv] at hx ⊢; exact ⟨hx.2, by simpa using hx.1⟩)
    (fun _ _ _ _ h ↦ A.act_injective σ h)
    (fun y hy ↦ by
      simp only [Finset.mem_filter] at hy
      exact ⟨A.act σ⁻¹ y, Finset.mem_filter.mpr ⟨hy.2, by simpa using hy.1⟩, A.act_act_inv σ y⟩)

/-- **Conjugate-type invariance** `a_{c(Φ)}(σ) = a_Φ(σ)`. -/
theorem colmezCount_conjType (A : GaloisCmAction G S) (Φ : CmType S) (σ : G) :
    colmezCount A Φ.conjType σ = colmezCount A Φ σ := by
  unfold colmezCount
  exact Finset.card_bij (fun x _ ↦ S.conj x)
    (fun _ hx ↦ by
      simp only [Finset.mem_filter, CmType.conjType, CmType.ofMemIff, Φ.mem_image_conj] at hx ⊢
      exact ⟨hx.1, by rw [A.act_conj]; exact hx.2⟩)
    (fun _ _ _ _ h ↦ S.conj_injective h)
    (fun y hy ↦ by
      simp only [Finset.mem_filter] at hy
      refine ⟨S.conj y, ?_, S.conj_conj y⟩
      simp only [Finset.mem_filter, CmType.conjType, CmType.ofMemIff, Φ.mem_image_conj, S.conj_conj]
      exact ⟨hy.1, by rw [A.act_conj, S.conj_conj]; exact hy.2⟩)

/-- `a_Φ(σ) ≤ g` for every `σ ∈ G`. -/
theorem colmezCount_le_genus (A : GaloisCmAction G S) (Φ : CmType S) (σ : G) :
    colmezCount A Φ σ ≤ S.genus := by
  have := colmezCount_add_conjElem_mul A Φ σ; omega

/-- **Additivity of `colmezCount`** under direct sums of CM types. -/
theorem colmezCount_sum (A₁ : GaloisCmAction G S₁) (A₂ : GaloisCmAction G S₂)
    (hc : A₁.conjElem = A₂.conjElem) (Φ₁ : CmType S₁) (Φ₂ : CmType S₂) (σ : G) :
    colmezCount (A₁.sum A₂ hc) (Φ₁.sum Φ₂) σ = colmezCount A₁ Φ₁ σ + colmezCount A₂ Φ₂ σ := by
  unfold colmezCount
  rw [show ((Φ₁.sum Φ₂).toFinset.filter fun x ↦ (A₁.sum A₂ hc).act σ⁻¹ x ∈ (Φ₁.sum Φ₂).toFinset) =
      (Φ₁.toFinset.filter fun a ↦ A₁.act σ⁻¹ a ∈ Φ₁.toFinset).disjSum
        (Φ₂.toFinset.filter fun b ↦ A₂.act σ⁻¹ b ∈ Φ₂.toFinset) by
    ext x; cases x <;>
      simp [Finset.mem_filter, Finset.mem_disjSum, CmType.sum, CmType.ofMemIff, GaloisCmAction.sum],
    Finset.card_disjSum]

/-- The complex **Artin multiplicity weight** `μ_{Φ, χ} = |G|⁻¹ ∑_{σ ∈ G} a_Φ(σ) conj(χ(σ))`. -/
@[expose]
def artinWeight [Fintype G] (A : GaloisCmAction G S) (Φ : CmType S) (χ : G → ℂ) : ℂ :=
  ((Fintype.card G : ℂ)⁻¹) * ∑ σ : G, (colmezCount A Φ σ : ℂ) * star (χ σ)

/-- The real part of `artinWeight A Φ χ`. -/
@[expose]
def artinWeightReal [Fintype G] (A : GaloisCmAction G S) (Φ : CmType S) (χ : G → ℂ) : ℝ :=
  (artinWeight A Φ χ).re

/-- **Reality of `artinWeight`** whenever `χ(σ⁻¹) = conj(χ(σ))`. -/
theorem artinWeight_im_eq_zero [Fintype G] (A : GaloisCmAction G S) (Φ : CmType S) {χ : G → ℂ}
    (hχ : ∀ σ : G, χ σ⁻¹ = star (χ σ)) : (artinWeight A Φ χ).im = 0 := by
  have hstar : star (artinWeight A Φ χ) = artinWeight A Φ χ := by
    unfold artinWeight
    rw [star_mul', star_inv₀, star_sum, Complex.star_def, Complex.conj_natCast]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun σ ↦ by
      simp [Equiv.inv_apply, colmezCount_inv, hχ, mul_comm]
  have him := congrArg Complex.im hstar; simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For any `χ` with `χ(σ⁻¹) = conj(χ(σ))`, `(artinWeightReal A Φ χ : ℂ) = artinWeight A Φ χ`. -/
theorem ofReal_artinWeightReal [Fintype G] (A : GaloisCmAction G S) (Φ : CmType S) {χ : G → ℂ}
    (hχ : ∀ σ : G, χ σ⁻¹ = star (χ σ)) :
    (artinWeightReal A Φ χ : ℂ) = artinWeight A Φ χ :=
  Complex.ext rfl (by simp [artinWeight_im_eq_zero A Φ hχ])

/-- **Trivial character weight**: `μ_{Φ, 1} = g / 2`. -/
theorem artinWeight_triv [Fintype G] (A : GaloisCmAction G S) (Φ : CmType S) :
    artinWeight A Φ (fun _ ↦ 1) = (S.genus : ℂ) / 2 := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hshift : ∑ σ : G, (colmezCount A Φ (A.conjElem * σ) : ℂ) =
      ∑ σ : G, (colmezCount A Φ σ : ℂ) :=
    Fintype.sum_equiv (Equiv.mulLeft A.conjElem) _ _ fun _ ↦ rfl
  have h2 : (2 : ℂ) * ∑ σ : G, (colmezCount A Φ σ : ℂ) = (Fintype.card G : ℂ) * (S.genus : ℂ) := by
    rw [two_mul]; nth_rw 2 [← hshift]; rw [← Finset.sum_add_distrib]
    trans ∑ _σ : G, (S.genus : ℂ)
    · exact Finset.sum_congr rfl fun σ _ ↦ by exact_mod_cast colmezCount_add_conjElem_mul A Φ σ
    · simp
  unfold artinWeight; simp only [star_one, mul_one]
  rw [show ∑ σ : G, (colmezCount A Φ σ : ℂ) = (Fintype.card G : ℂ) * (S.genus : ℂ) / 2 by
    linear_combination h2 / 2]; field_simp [hG]

/-- **Vanishing of even nontrivial Artin weights**: if `χ(c σ) = χ(σ)` and `∑_σ χ(σ) = 0`, then
`μ_{Φ, χ} = 0`. -/
theorem artinWeight_eq_zero_of_even [Fintype G] (A : GaloisCmAction G S) (Φ : CmType S)
    {χ : G → ℂ} (heven : ∀ σ : G, χ (A.conjElem * σ) = χ σ) (hsum : ∑ σ : G, χ σ = 0) :
    artinWeight A Φ χ = 0 := by
  have hshift : ∑ σ : G, (colmezCount A Φ (A.conjElem * σ) : ℂ) * star (χ σ) =
      ∑ σ : G, (colmezCount A Φ σ : ℂ) * star (χ σ) :=
    Fintype.sum_equiv (Equiv.mulLeft A.conjElem) _ _ fun σ ↦ by
      change (colmezCount A Φ (A.conjElem * σ) : ℂ) * star (χ σ) =
        (colmezCount A Φ (A.conjElem * σ) : ℂ) * star (χ (A.conjElem * σ))
      rw [heven]
  have h2 : (2 : ℂ) * ∑ σ : G, (colmezCount A Φ σ : ℂ) * star (χ σ) =
      (S.genus : ℂ) * star (∑ σ : G, χ σ) := by
    rw [two_mul]; nth_rw 2 [← hshift]; rw [← Finset.sum_add_distrib, star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [← add_mul]; congr 1; exact_mod_cast colmezCount_add_conjElem_mul A Φ σ
  rw [hsum, star_zero, mul_zero] at h2
  unfold artinWeight
  rw [show ∑ σ : G, (colmezCount A Φ σ : ℂ) * star (χ σ) = 0 by linear_combination h2 / 2, mul_zero]

/-- **Conjugate-type invariance** of `artinWeight`. -/
theorem artinWeight_conjType [Fintype G] (A : GaloisCmAction G S) (Φ : CmType S) (χ : G → ℂ) :
    artinWeight A Φ.conjType χ = artinWeight A Φ χ := by
  unfold artinWeight; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [colmezCount_conjType]

/-- **Additivity of `artinWeight`** under direct sums of CM types. -/
theorem artinWeight_sum [Fintype G] (A₁ : GaloisCmAction G S₁) (A₂ : GaloisCmAction G S₂)
    (hc : A₁.conjElem = A₂.conjElem) (Φ₁ : CmType S₁) (Φ₂ : CmType S₂) (χ : G → ℂ) :
    artinWeight (A₁.sum A₂ hc) (Φ₁.sum Φ₂) χ = artinWeight A₁ Φ₁ χ + artinWeight A₂ Φ₂ χ := by
  unfold artinWeight; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [colmezCount_sum, Nat.cast_add, add_mul]

/-- **Additivity of `artinWeightReal`** under direct sums of CM types. -/
theorem artinWeightReal_sum [Fintype G] (A₁ : GaloisCmAction G S₁) (A₂ : GaloisCmAction G S₂)
    (hc : A₁.conjElem = A₂.conjElem) (Φ₁ : CmType S₁) (Φ₂ : CmType S₂) (χ : G → ℂ) :
    artinWeightReal (A₁.sum A₂ hc) (Φ₁.sum Φ₂) χ =
      artinWeightReal A₁ Φ₁ χ + artinWeightReal A₂ Φ₂ χ := by
  simp [artinWeightReal, artinWeight_sum]

end GaloisActionAndWeights

/-! ### 3. Colmez Faltings Height Functional, Additivity, and `g = 1` Chowla–Selberg Bridge -/

section ColmezHeightFunctional

/-- Spectral Artin `L`-function data indexed by a finite set `ι`: each component carries a character
`χ_i : G → ℂ`, its logarithmic derivative `L'(0, χ_i) / L(0, χ_i) ∈ ℝ`, and a strictly positive
Artin conductor `f_i > 0`. -/
structure ArtinCharacterSpectrum (G ι : Type*) [Fintype ι] where
  /-- The Artin character `χ_i : G → ℂ` of component `i`. -/
  char : ι → G → ℂ
  /-- The logarithmic derivative `L'(0, χ_i) / L(0, χ_i)` at `s = 0`. -/
  logDerivZero : ι → ℝ
  /-- The Artin conductor `f(χ_i) > 0`. -/
  conductor : ι → ℝ
  /-- Positivity of every Artin conductor, ensuring `log (conductor i)` is well-defined. -/
  conductor_pos : ∀ i : ι, 0 < conductor i

/-- The **Colmez CM Faltings height linear functional** (Colmez 1993):
`h_Fal(Φ) = -∑_i μ_{Φ, χ_i} (L'(0, χ_i) / L(0, χ_i) + (1 / 2) log f_i) - (g / 2) log (2π)`. -/
@[expose]
def colmezFaltingsHeight {G Ω ι : Type*} [Group G] [Fintype G] [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] {S : CmInvolution Ω} (A : GaloisCmAction G S) (Φ : CmType S)
    (L : ArtinCharacterSpectrum G ι) : ℝ :=
  -(∑ i : ι, artinWeightReal A Φ (L.char i) *
      (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
    ((S.genus : ℝ) / 2) * Real.log (2 * Real.pi)

/-- **Conjugate-type invariance** of the Colmez Faltings height: `h_Fal(c(Φ)) = h_Fal(Φ)`. -/
theorem colmezFaltingsHeight_conjType {G Ω ι : Type*} [Group G] [Fintype G] [Fintype Ω]
    [DecidableEq Ω] [Fintype ι] {S : CmInvolution Ω} (A : GaloisCmAction G S) (Φ : CmType S)
    (L : ArtinCharacterSpectrum G ι) :
    colmezFaltingsHeight A Φ.conjType L = colmezFaltingsHeight A Φ L := by
  unfold colmezFaltingsHeight artinWeightReal; simp [artinWeight_conjType]

/-- **Additivity of the Colmez Faltings height** under direct sums / products of CM types. -/
theorem colmezFaltingsHeight_sum {G Ω₁ Ω₂ ι : Type*} [Group G] [Fintype G]
    [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂] [Fintype ι]
    {S₁ : CmInvolution Ω₁} {S₂ : CmInvolution Ω₂}
    (A₁ : GaloisCmAction G S₁) (A₂ : GaloisCmAction G S₂) (hc : A₁.conjElem = A₂.conjElem)
    (Φ₁ : CmType S₁) (Φ₂ : CmType S₂) (L : ArtinCharacterSpectrum G ι) :
    colmezFaltingsHeight (A₁.sum A₂ hc) (Φ₁.sum Φ₂) L =
      colmezFaltingsHeight A₁ Φ₁ L + colmezFaltingsHeight A₂ Φ₂ L := by
  unfold colmezFaltingsHeight
  rw [CmInvolution.genus_sum, Nat.cast_add,
    show ∑ i : ι, artinWeightReal (A₁.sum A₂ hc) (Φ₁.sum Φ₂) (L.char i) *
          (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i)) =
        (∑ i : ι, artinWeightReal A₁ Φ₁ (L.char i) *
          (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) +
        (∑ i : ι, artinWeightReal A₂ Φ₂ (L.char i) *
          (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [artinWeightReal_sum]; ring]; ring

/-- **Conductor-scaling sensitivity**: scaling every conductor by `c > 0` shifts `h_Fal`. -/
theorem colmezFaltingsHeight_scale_conductor {G Ω ι : Type*} [Group G] [Fintype G] [Fintype Ω]
    [DecidableEq Ω] [Fintype ι] {S : CmInvolution Ω} (A : GaloisCmAction G S) (Φ : CmType S)
    (L : ArtinCharacterSpectrum G ι) {c : ℝ} (hc : 0 < c) :
    colmezFaltingsHeight A Φ
      ⟨L.char, L.logDerivZero, fun i ↦ c * L.conductor i, fun i ↦ mul_pos hc (L.conductor_pos i)⟩ =
      colmezFaltingsHeight A Φ L -
        (1 / 2 : ℝ) * (∑ i : ι, artinWeightReal A Φ (L.char i)) * Real.log c := by
  unfold colmezFaltingsHeight
  rw [show ∑ i : ι, artinWeightReal A Φ (L.char i) *
          (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (c * L.conductor i)) =
        (∑ i : ι, artinWeightReal A Φ (L.char i) *
          (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) +
        (1 / 2 : ℝ) * (∑ i : ι, artinWeightReal A Φ (L.char i)) * Real.log c by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.log_mul hc.ne' (L.conductor_pos i).ne']; ring]
  ring

/-- The canonical `g = 1` CM involution on `ℤˣ = {1, -1}` (`conj x = -x`). -/
@[expose]
def quadCmInv : CmInvolution ℤˣ := GaloisCmAction.regularInv ℤˣ (-1) (by decide) (by decide)

/-- The canonical `g = 1` Galois CM action of `ℤˣ` on `ℤˣ`. -/
@[expose]
def quadGaloisAction : GaloisCmAction ℤˣ quadCmInv :=
  GaloisCmAction.regular ℤˣ (-1) (by decide) (by decide)

/-- The canonical `g = 1` CM type `{1}` on `ℤˣ`. -/
@[expose]
def quadCmType : CmType quadCmInv :=
  CmType.ofMemIff quadCmInv {1} fun x ↦ by rcases Int.units_eq_one_or x with rfl | rfl <;> decide

/-- The unique odd quadratic character `ℤˣ → ℂ` sending `u ↦ (u : ℤ)`. -/
@[expose]
def quadOddChar (u : ℤˣ) : ℂ := ((u : ℤ) : ℂ)

/-- The `g = 1` Artin `L`-spectrum for an imaginary quadratic field `ℚ(√D)` with `D ≠ 0`. -/
@[expose]
def imagQuadSpectrum (D : ℤ) (hD : D ≠ 0) : ArtinCharacterSpectrum ℤˣ Unit where
  char _ := quadOddChar
  logDerivZero _ := quadLogDerivZero D
  conductor _ := (D.natAbs : ℝ)
  conductor_pos _ := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD)

/-- Genus of `quadCmInv` is `1`. -/
@[simp]
theorem quadCmInv_genus : quadCmInv.genus = 1 := by unfold CmInvolution.genus; decide

/-- Exact Artin weight `μ_{Φ, χ} = 1 / 2` for every `g = 1` CM type `Φ` on `ℤˣ`. -/
theorem artinWeight_quadOddChar (Φ : CmType quadCmInv) :
    artinWeight quadGaloisAction Φ quadOddChar = 1 / 2 := by
  have h1 : colmezCount quadGaloisAction Φ 1 = 1 := by rw [colmezCount_one, quadCmInv_genus]
  have hm1 : colmezCount quadGaloisAction Φ (-1) = 0 := colmezCount_conjElem quadGaloisAction Φ
  unfold artinWeight
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by decide,
    Finset.sum_insert (by decide : (1 : ℤˣ) ∉ ({-1} : Finset ℤˣ)),
    Finset.sum_singleton, h1, hm1, show Fintype.card ℤˣ = 2 by decide]
  norm_num [quadOddChar]

/-- **Exact `g = 1` specialization of Colmez's Faltings height formula** for `ℚ(√D)` (`D ≠ 0`). -/
theorem colmezFaltingsHeight_imagQuad (D : ℤ) (hD : D ≠ 0) (Φ : CmType quadCmInv) :
    colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum D hD) =
      -(1 / 2 : ℝ) * quadLogDerivZero D - (1 / 4 : ℝ) * Real.log (D.natAbs : ℝ) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  unfold colmezFaltingsHeight artinWeightReal imagQuadSpectrum
  rw [Fintype.sum_unique, artinWeight_quadOddChar Φ, quadCmInv_genus]; norm_num; ring

/-- **Colmez–Chowla–Selberg Compatibility Theorem (`g = 1`)**: for every fundamental discriminant
`D` with `L(0, χ_D) > 0`, `h_Fal(Φ) = -log (2π Ω_K)`. -/
theorem colmezFaltingsHeight_imagQuad_eq_neg_log_period {D : ℤ}
    (hD : IsFundamentalDiscriminant D) (hL0 : 0 < quadDirichletLZero D) (Φ : CmType quadCmInv) :
    colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum D hD.ne_zero) =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod D) := by
  rw [colmezFaltingsHeight_imagQuad D hD.ne_zero Φ, neg_log_two_pi_mul_chowlaSelbergPeriod hD hL0]

end ColmezHeightFunctional

/-! ### 4. The Exact Averaged Colmez Formula and Cancellation of Non-Quadratic Components -/

section AveragedColmezFormula

variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq Ω] {S : CmInvolution Ω}

/-- Number of embeddings `x ∈ Ω` fixed by `σ` (`σ • x = x`). -/
@[expose]
def fixedCount (A : GaloisCmAction G S) (σ : G) : ℕ :=
  (Finset.univ.filter fun x : Ω ↦ A.act σ x = x).card

/-- Number of embeddings `x ∈ Ω` conjugated by `σ` (`σ • x = conj x`). -/
@[expose]
def conjFlipCount (A : GaloisCmAction G S) (σ : G) : ℕ :=
  (Finset.univ.filter fun x : Ω ↦ A.act σ x = S.conj x).card

/-- The **canonical induced quadratic character function**
`χ_ind(σ) = (N_+(σ) - N_-(σ)) / 2` on `G`, which equals `Ind_{H^+}^G(χ_{E/E^+})(σ)` for every
transitive CM field `E / E^+`. -/
@[expose]
def cmQuadInducedChar (A : GaloisCmAction G S) (σ : G) : ℂ :=
  ((fixedCount A σ : ℂ) - (conjFlipCount A σ : ℂ)) / 2

/-- The **averaged Artin multiplicity weight** over all `2^g` CM types of `S`:
`avgArtinWeight A χ = (2^g)⁻¹ ∑_{Φ : CmType S} μ_{Φ, χ}`. -/
@[expose]
def avgArtinWeight [Fintype G] (A : GaloisCmAction G S) (χ : G → ℂ) : ℂ :=
  ((2 ^ S.genus : ℂ)⁻¹) * ∑ Φ : CmType S, artinWeight A Φ χ

/-- Real part of `avgArtinWeight A χ`. -/
@[expose]
def avgArtinWeightReal [Fintype G] (A : GaloisCmAction G S) (χ : G → ℂ) : ℝ :=
  (avgArtinWeight A χ).re

/-- The **averaged Colmez Faltings height** over all `2^g` CM types of `S`. -/
@[expose]
def avgColmezFaltingsHeight [Fintype G] {ι : Type*} [Fintype ι] (A : GaloisCmAction G S)
    (L : ArtinCharacterSpectrum G ι) : ℝ :=
  ((2 ^ S.genus : ℝ)⁻¹) * ∑ Φ : CmType S, colmezFaltingsHeight A Φ L

private theorem card_filter_update_flip {α : Type*} [DecidableEq α]
    (F : Finset (α → Bool)) (q : α) (b : Bool)
    (hflip : ∀ s ∈ F, Function.update s q (!s q) ∈ F) :
    2 * (F.filter fun s ↦ s q = b).card = F.card := by
  have hbij : (F.filter fun s ↦ s q = b).card = (F.filter fun s ↦ ¬ s q = b).card :=
    Finset.card_bij (fun s _ ↦ Function.update s q (!s q))
      (fun s hs ↦ by simp only [Finset.mem_filter] at hs ⊢; exact ⟨hflip s hs.1, by simp [hs.2]⟩)
      (fun s₁ hs₁ s₂ hs₂ h ↦ by
        simp only [Finset.mem_filter] at hs₁ hs₂
        funext x; by_cases hxq : x = q
        · subst hxq; rw [hs₁.2, hs₂.2]
        · simpa [Function.update, hxq] using congrFun h x)
      (fun t ht ↦ by
        simp only [Finset.mem_filter] at ht
        refine ⟨Function.update t q (!t q), Finset.mem_filter.mpr ⟨hflip t ht.1, by
          simp only [Function.update_self]; cases b <;> cases h : t q <;> simp_all⟩,
          funext fun x ↦ ?_⟩
        by_cases hxq : x = q
        · subst hxq; simp
        · simp [Function.update, hxq])
  have hsum := Finset.card_filter_add_card_filter_not (s := F) (p := fun s ↦ s q = b)
  omega

private theorem card_pi_bool_fix_one {α : Type*} [Fintype α] [DecidableEq α] (p : α) (b : Bool) :
    2 * (Finset.univ.filter fun s : α → Bool ↦ s p = b).card = 2 ^ Fintype.card α := by
  have h := card_filter_update_flip Finset.univ p b fun _ _ ↦ Finset.mem_univ _
  simpa [Fintype.card_fun, Fintype.card_bool] using h

private theorem card_pi_bool_fix_two {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α} (hpq : p ≠ q) (b₁ b₂ : Bool) :
    4 * (Finset.univ.filter fun s : α → Bool ↦ s p = b₁ ∧ s q = b₂).card =
      2 ^ Fintype.card α := by
  set F₁ := Finset.univ.filter fun s : α → Bool ↦ s p = b₁
  have h2 := card_filter_update_flip F₁ q b₂ fun s hs ↦ by
    simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    simp [Function.update, hpq, hs]
  rw [show (F₁.filter fun s ↦ s q = b₂) =
      Finset.univ.filter fun s : α → Bool ↦ s p = b₁ ∧ s q = b₂ by ext s; simp [F₁]] at h2
  have h1 : 2 * F₁.card = 2 ^ Fintype.card α := card_pi_bool_fix_one p b₁
  omega

/-- **Exact Integer Averaged Reflex-Count Identity**:
`4 * ∑_{Φ : CmType S} a_Φ(σ) = 2^g * (2g + N_+(σ) - N_-(σ))`. -/
theorem four_mul_sum_colmezCount_eq (A : GaloisCmAction G S) (σ : G) :
    (4 : ℤ) * ∑ Φ : CmType S, (colmezCount A Φ σ : ℤ) =
      (2 ^ S.genus : ℤ) * (2 * (S.genus : ℤ) + (fixedCount A σ : ℤ) - (conjFlipCount A σ : ℤ)) := by
  obtain ⟨Φ₀⟩ := S.nonempty_cmType
  have hcardΦ₀ : Fintype.card Φ₀.toFinset = S.genus := by rw [Fintype.card_coe, Φ₀.card_eq_genus]
  have hreidx : ∑ Φ : CmType S, (colmezCount A Φ σ : ℤ) =
      ∑ s : Φ₀.toFinset → Bool, (colmezCount A (Φ₀.ofSign s) σ : ℤ) :=
    (Fintype.sum_equiv Φ₀.signEquiv.symm _ _ fun _ ↦ rfl).symm
  have hswap : ∑ s : Φ₀.toFinset → Bool, (colmezCount A (Φ₀.ofSign s) σ : ℤ) =
      ∑ x : Ω, ((Finset.univ.filter fun s : Φ₀.toFinset → Bool ↦
        x ∈ (Φ₀.ofSign s).toFinset ∧ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset).card : ℤ) := by
    have hpt : ∀ s : Φ₀.toFinset → Bool, (colmezCount A (Φ₀.ofSign s) σ : ℤ) =
        ∑ x : Ω, if x ∈ (Φ₀.ofSign s).toFinset ∧ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset
          then (1 : ℤ) else 0 := fun s ↦ by
      unfold colmezCount
      rw [show ((Φ₀.ofSign s).toFinset.filter fun x ↦ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset) =
          Finset.univ.filter fun x ↦
            x ∈ (Φ₀.ofSign s).toFinset ∧ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset by ext x; simp,
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    simp_rw [hpt]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_boole]
  have hterm : ∀ x : Ω,
      (4 : ℤ) * ((Finset.univ.filter fun s : Φ₀.toFinset → Bool ↦
          x ∈ (Φ₀.ofSign s).toFinset ∧ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset).card : ℤ) =
        (2 ^ S.genus : ℤ) * (1 + (if A.act σ x = x then (1 : ℤ) else 0) -
          (if A.act σ x = S.conj x then (1 : ℤ) else 0)) := fun x ↦ by
    have hfix_iff : A.act σ⁻¹ x = x ↔ A.act σ x = x :=
      ⟨fun h ↦ by have h1 := congrArg (A.act σ) h; simpa using h1.symm,
       fun h ↦ by have h1 := congrArg (A.act σ⁻¹) h; simpa using h1.symm⟩
    have hflip_iff : A.act σ⁻¹ x = S.conj x ↔ A.act σ x = S.conj x := by
      constructor <;> intro h
      · have h1 := congrArg (A.act σ) h; rw [A.act_act_inv, A.act_conj] at h1
        simpa [S.conj_conj] using congrArg S.conj h1.symm
      · have h1 := congrArg (A.act σ⁻¹) h; rw [A.act_inv_act, A.act_conj] at h1
        simpa [S.conj_conj] using congrArg S.conj h1.symm
    by_cases hfx : A.act σ x = x
    · have hfilt : (Finset.univ.filter fun s : Φ₀.toFinset → Bool ↦
          x ∈ (Φ₀.ofSign s).toFinset ∧ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset) =
          (Finset.univ.filter fun s : Φ₀.toFinset → Bool ↦ s (Φ₀.pairRep x) = Φ₀.pairBit x) := by
        ext s; simp [hfix_iff.mpr hfx, Φ₀.mem_ofSign_iff]
      rw [hfilt]; simp only [hfx, (S.conj_ne_self x).symm, ↓reduceIte]
      have h1 := card_pi_bool_fix_one (Φ₀.pairRep x) (Φ₀.pairBit x); rw [hcardΦ₀] at h1
      have h1Z := congrArg (Nat.cast (R := ℤ)) h1; push_cast at h1Z; linarith
    · by_cases hfl : A.act σ x = S.conj x
      · have hempty : (Finset.univ.filter fun s : Φ₀.toFinset → Bool ↦
            x ∈ (Φ₀.ofSign s).toFinset ∧ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro s _
          rw [hflip_iff.mpr hfl]; exact (Φ₀.ofSign s).not_mem_and_conj_mem x
        rw [hempty, Finset.card_empty]; simp only [hfl, S.conj_ne_self x, ↓reduceIte]; ring
      · have hrep_ne : Φ₀.pairRep x ≠ Φ₀.pairRep (A.act σ⁻¹ x) := fun heq ↦ by
          rcases (Φ₀.pairRep_eq_iff x (A.act σ⁻¹ x)).mp heq with h | h
          · exact hfx (hfix_iff.mp h.symm)
          · exact hfl (hflip_iff.mp (by rw [← S.conj_conj (A.act σ⁻¹ x), ← h]))
        have hfilt : (Finset.univ.filter fun s : Φ₀.toFinset → Bool ↦
            x ∈ (Φ₀.ofSign s).toFinset ∧ A.act σ⁻¹ x ∈ (Φ₀.ofSign s).toFinset) =
            (Finset.univ.filter fun s : Φ₀.toFinset → Bool ↦ s (Φ₀.pairRep x) = Φ₀.pairBit x ∧
              s (Φ₀.pairRep (A.act σ⁻¹ x)) = Φ₀.pairBit (A.act σ⁻¹ x)) := by
          ext s; simp [Φ₀.mem_ofSign_iff]
        rw [hfilt]; simp only [hfx, hfl, ↓reduceIte]
        have h2 := card_pi_bool_fix_two hrep_ne (Φ₀.pairBit x) (Φ₀.pairBit (A.act σ⁻¹ x))
        rw [hcardΦ₀] at h2
        have h2Z := congrArg (Nat.cast (R := ℤ)) h2; push_cast at h2Z; linarith
  rw [hreidx, hswap, Finset.mul_sum]; simp_rw [hterm, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_boole,
    fixedCount, conjFlipCount, ← S.two_mul_genus, Nat.cast_mul, Nat.cast_ofNat]

/-- **Exact Averaged Reflex Function Theorem**: averaging `a_Φ(σ)` over all `2^g` CM types gives
`(1 / 2^g) ∑_{Φ : CmType S} a_Φ(σ) = g / 2 + (1 / 2) cmQuadInducedChar A σ`. -/
theorem avg_colmezCount_eq (A : GaloisCmAction G S) (σ : G) :
    ((2 ^ S.genus : ℂ)⁻¹) * ∑ Φ : CmType S, (colmezCount A Φ σ : ℂ) =
      (S.genus : ℂ) / 2 + cmQuadInducedChar A σ / 2 := by
  have h2g : (2 ^ S.genus : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hZ := congrArg (Int.cast (R := ℂ)) (four_mul_sum_colmezCount_eq A σ)
  push_cast at hZ; unfold cmQuadInducedChar
  have hsum : ∑ Φ : CmType S, (colmezCount A Φ σ : ℂ) =
      (2 ^ S.genus : ℂ) * ((S.genus : ℂ) / 2 +
        ((fixedCount A σ : ℂ) - (conjFlipCount A σ : ℂ)) / 4) := by linear_combination hZ / 4
  rw [hsum]; field_simp [h2g]; ring

/-- **Averaged Artin Weight Theorem**: for any character `χ : G → ℂ` with `∑_{σ ∈ G} χ(σ) = 0`,
`avgArtinWeight A χ = (1 / 2) ⟨cmQuadInducedChar A, χ⟩_G`. -/
theorem avgArtinWeight_eq_of_sum_zero [Fintype G] (A : GaloisCmAction G S) {χ : G → ℂ}
    (hχ : ∑ σ : G, χ σ = 0) :
    avgArtinWeight A χ =
      (1 / 2 : ℂ) * (((Fintype.card G : ℂ)⁻¹) * ∑ σ : G, cmQuadInducedChar A σ * star (χ σ)) := by
  have h2g : (2 ^ S.genus : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold avgArtinWeight artinWeight
  rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm]
  have hinner : ∑ σ : G, ∑ Φ : CmType S, (colmezCount A Φ σ : ℂ) * star (χ σ) =
      ∑ σ : G, ((2 ^ S.genus : ℂ) * ((S.genus : ℂ) / 2 + cmQuadInducedChar A σ / 2)) *
        star (χ σ) :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [← Finset.sum_mul, ← avg_colmezCount_eq A σ]; field_simp [h2g]
  rw [hinner, show ∑ σ : G, ((2 ^ S.genus : ℂ) * ((S.genus : ℂ) / 2 + cmQuadInducedChar A σ / 2)) *
        star (χ σ) =
      (2 ^ S.genus : ℂ) * ((S.genus : ℂ) / 2) * star (∑ σ : G, χ σ) +
      (2 ^ S.genus : ℂ) * (1 / 2 : ℂ) * ∑ σ : G, cmQuadInducedChar A σ * star (χ σ) by
      rw [star_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hχ, star_zero, mul_zero, zero_add]
  field_simp [h2g]

/-- **Exact Cancellation of Orthogonal / Non-Quadratic Artin Components**: every nontrivial Artin
character `χ` orthogonal to `cmQuadInducedChar A` has identically zero averaged Colmez weight. -/
theorem avgArtinWeight_eq_zero_of_orthogonal [Fintype G] (A : GaloisCmAction G S) {χ : G → ℂ}
    (hχ : ∑ σ : G, χ σ = 0)
    (horth : ∑ σ : G, cmQuadInducedChar A σ * star (χ σ) = 0) :
    avgArtinWeight A χ = 0 := by
  rw [avgArtinWeight_eq_of_sum_zero A hχ, horth, mul_zero, mul_zero]

/-- **Exact Averaged Colmez Height Formula** (Yuan–Zhang 2018; Andreatta–Goren–Howard–Madapusi Pera
2018): averaging `h_Fal(Φ)` over all `2^g` CM types reduces the Artin sum to the canonical
quadratic character `cmQuadInducedChar A`. -/
theorem avg_colmezFaltingsHeight_eq [Fintype G] {ι : Type*} [Fintype ι] (A : GaloisCmAction G S)
    (L : ArtinCharacterSpectrum G ι) (hsum : ∀ i : ι, ∑ σ : G, L.char i σ = 0) :
    avgColmezFaltingsHeight A L =
      -(1 / 2 : ℝ) * (∑ i : ι,
          (((Fintype.card G : ℂ)⁻¹ *
            ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ)).re) *
            (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
        ((S.genus : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have h2g : (2 ^ S.genus : ℝ) ≠ 0 := by positivity
  unfold avgColmezFaltingsHeight colmezFaltingsHeight
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    card_cmType_eq_two_pow_genus, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_comm,
    mul_sub, mul_neg, Finset.mul_sum]
  have hterm : ∀ i : ι, ((2 ^ S.genus : ℝ)⁻¹) * ∑ Φ : CmType S, artinWeightReal A Φ (L.char i) *
        (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i)) =
      (1 / 2 : ℝ) * ((((Fintype.card G : ℂ)⁻¹ *
        ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ)).re) *
        (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) := fun i ↦ by
    rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc]; congr 1
    have havg := congrArg Complex.re (avgArtinWeight_eq_of_sum_zero A (hsum i))
    unfold avgArtinWeight at havg
    have hre_lhs : (((2 ^ S.genus : ℂ)⁻¹) * ∑ Φ : CmType S, artinWeight A Φ (L.char i)).re =
        ((2 ^ S.genus : ℝ)⁻¹) * ∑ Φ : CmType S, artinWeightReal A Φ (L.char i) := by
      rw [show ((2 ^ S.genus : ℂ)⁻¹) = (((2 ^ S.genus : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_sum]; rfl
    have hre_rhs : ((1 / 2 : ℂ) * (((Fintype.card G : ℂ)⁻¹) *
        ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ))).re = (1 / 2 : ℝ) *
        (((Fintype.card G : ℂ)⁻¹) * ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ)).re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    linarith
  simp_rw [hterm, ← Finset.mul_sum]
  rw [show ((2 ^ S.genus : ℝ)⁻¹) * ((2 : ℝ) ^ S.genus *
      ((S.genus : ℝ) / 2 * Real.log (2 * Real.pi))) =
      ((S.genus : ℝ) / 2) * Real.log (2 * Real.pi) by field_simp [h2g]]; ring

/-- Additivity of `cmQuadInducedChar` under direct sums of Galois CM actions. -/
theorem cmQuadInducedChar_sum {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [DecidableEq Ω₁]
    [Fintype Ω₂] [DecidableEq Ω₂] {S₁ : CmInvolution Ω₁} {S₂ : CmInvolution Ω₂}
    (A₁ : GaloisCmAction G S₁) (A₂ : GaloisCmAction G S₂) (hc : A₁.conjElem = A₂.conjElem)
    (σ : G) :
    cmQuadInducedChar (A₁.sum A₂ hc) σ = cmQuadInducedChar A₁ σ + cmQuadInducedChar A₂ σ := by
  have hfix : fixedCount (A₁.sum A₂ hc) σ = fixedCount A₁ σ + fixedCount A₂ σ := by
    unfold fixedCount
    rw [show (Finset.univ.filter fun x : Ω₁ ⊕ Ω₂ ↦ (A₁.sum A₂ hc).act σ x = x) =
        (Finset.univ.filter fun a : Ω₁ ↦ A₁.act σ a = a).disjSum
          (Finset.univ.filter fun b : Ω₂ ↦ A₂.act σ b = b) by
        ext x; rw [Finset.mem_filter]; cases x <;> simp [GaloisCmAction.sum],
      Finset.card_disjSum]
  have hflip : conjFlipCount (A₁.sum A₂ hc) σ = conjFlipCount A₁ σ + conjFlipCount A₂ σ := by
    unfold conjFlipCount
    rw [show (Finset.univ.filter fun x : Ω₁ ⊕ Ω₂ ↦
          (A₁.sum A₂ hc).act σ x = (S₁.sum S₂).conj x) =
        (Finset.univ.filter fun a : Ω₁ ↦ A₁.act σ a = S₁.conj a).disjSum
          (Finset.univ.filter fun b : Ω₂ ↦ A₂.act σ b = S₂.conj b) by
        ext x; rw [Finset.mem_filter]; cases x <;> simp [GaloisCmAction.sum, CmInvolution.sum],
      Finset.card_disjSum]
  unfold cmQuadInducedChar; rw [hfix, hflip]; push_cast; ring

/-- Pullback compatibility of `cmQuadInducedChar` along a group homomorphism `φ : G' →* G`. -/
theorem cmQuadInducedChar_pullback {G' : Type*} [Group G'] (φ : G' →* G)
    (A : GaloisCmAction G S) (c' : G') (hφc : φ c' = A.conjElem) (hc'sq : c' * c' = 1)
    (hc'comm : ∀ g : G', c' * g = g * c') (σ : G') :
    cmQuadInducedChar (A.pullback φ c' hφc hc'sq hc'comm) σ = cmQuadInducedChar A (φ σ) := rfl

/-- Stabilizer `H = Stab_G(x₀)` of a base embedding `x₀ : Ω`. -/
@[expose]
def cmStab [Fintype G] (A : GaloisCmAction G S) (x₀ : Ω) : Finset G :=
  Finset.univ.filter fun g : G ↦ A.act g x₀ = x₀

/-- Real-place stabilizer `H⁺ = Stab_G({x₀, conj x₀})`. -/
@[expose]
def cmRealStab [Fintype G] (A : GaloisCmAction G S) (x₀ : Ω) : Finset G :=
  Finset.univ.filter fun g : G ↦ A.act g x₀ = x₀ ∨ A.act g x₀ = S.conj x₀

/-- The quadratic extension character `χ_{E/E^+}` supported on `H⁺` (`+1` on `H`, `-1` on
`H⁺ \ H`, `0` outside `H⁺`). -/
@[expose]
def quadExtChar (A : GaloisCmAction G S) (x₀ : Ω) (g : G) : ℂ :=
  if A.act g x₀ = x₀ then 1 else if A.act g x₀ = S.conj x₀ then -1 else 0

/-- The induced character `Ind_{H^+}^G(χ_{E/E^+})(σ) = |H⁺|⁻¹ ∑_{τ ∈ G} χ_{E/E^+}(τ⁻¹ σ τ)`. -/
@[expose]
def indQuadExtChar [Fintype G] (A : GaloisCmAction G S) (x₀ : Ω) (σ : G) : ℂ :=
  ((cmRealStab A x₀).card : ℂ)⁻¹ * ∑ τ : G, quadExtChar A x₀ (τ⁻¹ * σ * τ)

/-- **Transitive CM Field Identification**: when `G` acts transitively on `Ω`,
`cmQuadInducedChar A σ` equals the Frobenius induced character `Ind_{H^+}^G(χ_{E/E^+})(σ)`. -/
theorem cmQuadInducedChar_eq_indQuadExtChar [Fintype G] (A : GaloisCmAction G S)
    (x₀ : Ω) (htrans : ∀ y : Ω, ∃ g : G, A.act g x₀ = y) (σ : G) :
    cmQuadInducedChar A σ = indQuadExtChar A x₀ σ := by
  classical
  have hHpos : 0 < (cmStab A x₀).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.one_act x₀⟩⟩
  have hHplus : (cmRealStab A x₀).card = 2 * (cmStab A x₀).card := by
    have hdisj : Disjoint (cmStab A x₀)
        (Finset.univ.filter fun g : G ↦ A.act g x₀ = S.conj x₀) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [cmStab, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact S.conj_ne_self x₀ (h2.symm.trans h1)
    have hbij : (cmStab A x₀).card = (Finset.univ.filter fun g : G ↦ A.act g x₀ = S.conj x₀).card :=
      Finset.card_bij (fun g _ ↦ A.conjElem * g)
        (fun _ hg ↦ by simp only [cmStab, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
                       rw [A.mul_act, hg, A.conjElem_act])
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun g hg ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact ⟨A.conjElem * g, by simp only [cmStab, Finset.mem_filter, Finset.mem_univ, true_and]
                                    rw [A.mul_act, hg, A.conjElem_act, S.conj_conj],
            by rw [← mul_assoc, A.conjElem_sq, one_mul]⟩)
    rw [show cmRealStab A x₀ = cmStab A x₀ ∪
        (Finset.univ.filter fun g : G ↦ A.act g x₀ = S.conj x₀) by ext g; simp [cmRealStab, cmStab],
      Finset.card_union_of_disjoint hdisj, ← hbij]; omega
  have hfiber : ∀ y : Ω,
      (Finset.univ.filter fun τ : G ↦ A.act τ x₀ = y).card = (cmStab A x₀).card := fun y ↦ by
    obtain ⟨g₀, hg₀⟩ := htrans y
    exact Finset.card_bij (fun τ _ ↦ g₀⁻¹ * τ)
      (fun _ hτ ↦ by simp only [cmStab, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
                     rw [A.mul_act, hτ, ← hg₀, A.act_inv_act])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun h hh ↦ by
        simp only [cmStab, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact ⟨g₀ * h, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                          rw [A.mul_act, hh, hg₀],
          by rw [← mul_assoc, inv_mul_cancel, one_mul]⟩)
  have hsum_eq : ∑ τ : G, quadExtChar A x₀ (τ⁻¹ * σ * τ) =
      ((cmStab A x₀).card : ℂ) * ((fixedCount A σ : ℂ) - (conjFlipCount A σ : ℂ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : G ↦ A.act τ x₀)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hconst : ∀ y : Ω,
        ∑ τ ∈ Finset.univ.filter (fun τ : G ↦ A.act τ x₀ = y),
          quadExtChar A x₀ (τ⁻¹ * σ * τ) =
        ((cmStab A x₀).card : ℂ) *
          ((if A.act σ y = y then (1 : ℂ) else 0) -
            (if A.act σ y = S.conj y then (1 : ℂ) else 0)) := fun y ↦ by
      rw [Finset.sum_congr rfl fun τ hτ ↦ ?_, Finset.sum_const, hfiber y, nsmul_eq_mul]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      have heq1 : A.act (τ⁻¹ * σ * τ) x₀ = x₀ ↔ A.act σ y = y := by
        rw [mul_assoc, A.mul_act, A.mul_act, hτ]
        exact ⟨fun h ↦ by simpa [hτ] using congrArg (A.act τ) h,
          fun h ↦ by rw [h, ← hτ, A.act_inv_act]⟩
      have heq2 : A.act (τ⁻¹ * σ * τ) x₀ = S.conj x₀ ↔ A.act σ y = S.conj y := by
        rw [mul_assoc, A.mul_act, A.mul_act, hτ]
        constructor <;> intro h
        · have h1 := congrArg (A.act τ) h; rwa [A.act_act_inv, A.act_conj, hτ] at h1
        · rw [h, ← hτ, ← A.act_conj, A.act_inv_act]
      unfold quadExtChar
      by_cases h1 : A.act σ y = y
      · simp [heq1.mpr h1, h1, (S.conj_ne_self y).symm]
      · by_cases h2 : A.act σ y = S.conj y
        · simp [heq2.mpr h2, h2, S.conj_ne_self x₀, S.conj_ne_self y]
        · simp [mt heq1.mp h1, mt heq2.mp h2, h1, h2]
    simp_rw [hconst, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
  unfold cmQuadInducedChar indQuadExtChar
  rw [hsum_eq, hHplus, Nat.cast_mul, Nat.cast_ofNat]
  have hHne : ((cmStab A x₀).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hHpos.ne'
  field_simp [hHne]

/-- **Regular abelian CM field simplification**: for the regular action of a finite abelian group
`G` with involution `c ≠ 1`, `cmQuadInducedChar` is supported exclusively on `{1, c}`, taking
values `+g` and `-g`. -/
theorem cmQuadInducedChar_regular {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (c : G) (hcsq : c * c = 1) (hcne : c ≠ 1) (σ : G) :
    cmQuadInducedChar (GaloisCmAction.regular G c hcsq hcne) σ =
      if σ = 1 then ((GaloisCmAction.regularInv G c hcsq hcne).genus : ℂ)
      else if σ = c then -((GaloisCmAction.regularInv G c hcsq hcne).genus : ℂ)
      else 0 := by
  set S := GaloisCmAction.regularInv G c hcsq hcne
  set A := GaloisCmAction.regular G c hcsq hcne
  have h2g : (2 : ℂ) * (S.genus : ℂ) = (Fintype.card G : ℂ) := by exact_mod_cast S.two_mul_genus
  have hfix : fixedCount A σ = if σ = 1 then Fintype.card G else 0 := by
    unfold fixedCount; by_cases h1 : σ = 1
    · subst h1; simp [A, GaloisCmAction.regular]
    · simp only [h1, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _ hx; exact h1 (by simpa [A, GaloisCmAction.regular] using hx)
  have hflip : conjFlipCount A σ = if σ = c then Fintype.card G else 0 := by
    unfold conjFlipCount; by_cases hc : σ = c
    · subst hc; simp [A, GaloisCmAction.regular, GaloisCmAction.regularInv]
    · simp only [hc, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hc (mul_right_cancel (b := x) (by
        simpa [A, S, GaloisCmAction.regular, GaloisCmAction.regularInv] using hx))
  unfold cmQuadInducedChar; rw [hfix, hflip]
  by_cases h1 : σ = 1
  · subst h1; simp only [↓reduceIte, hcne.symm, Nat.cast_zero, sub_zero, ← h2g]
    change _ = (S.genus : ℂ); ring
  · by_cases hc : σ = c
    · subst hc; simp only [↓reduceIte, hcne, Nat.cast_zero, zero_sub, ← h2g]
      change _ = -(S.genus : ℂ); ring
    · simp [h1, hc]

end AveragedColmezFormula

/-! ### 5. Closed `0`-Binder Concrete Realizations (`g = 1, 2, 3`) -/

section ConcreteRealizations

/-- **Concrete `0`-binder realization 1 (`g = 1` CM elliptic curves `D = -3, -4, -7`)**. -/
theorem realization_g1_elliptic_cm_curves :
    colmezFaltingsHeight quadGaloisAction quadCmType
        (imagQuadSpectrum (-3) isImagQuadDisc_neg_three.1.ne_zero) =
      -Real.log (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi)) ∧
    colmezFaltingsHeight quadGaloisAction quadCmType
        (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero) =
      -Real.log (Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi)) ∧
    colmezFaltingsHeight quadGaloisAction quadCmType
        (imagQuadSpectrum (-7) isImagQuadDisc_neg_seven.1.ne_zero) =
      -Real.log (Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (2 * Real.pi)) := by
  have hpi := Real.pi_pos; have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [colmezFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_three.1
        (by rw [quadDirichletLZero_neg_three]; norm_num), chowlaSelbergPeriod_neg_three]
    congr 2; field_simp [hpi.ne']; ring
  · rw [colmezFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_four.1
        (by rw [quadDirichletLZero_neg_four]; norm_num), chowlaSelbergPeriod_neg_four,
      show (2 * Real.pi) ^ (3 / 2 : ℝ) = (2 * Real.pi) * Real.sqrt (2 * Real.pi) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h2pi.le (by norm_num)]; norm_num]
    congr 2; field_simp [h2pi.ne']
  · rw [colmezFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_seven.1
        (by rw [quadDirichletLZero_neg_seven]; norm_num), chowlaSelbergPeriod_neg_seven]
    congr 2; field_simp [hpi.ne']; ring

/-- The `g = 2` biquadratic CM involution space on `G = ℤˣ × ℤˣ` with `c = (-1, -1)`. -/
@[expose]
def biquadCmInv : CmInvolution (ℤˣ × ℤˣ) :=
  GaloisCmAction.regularInv (ℤˣ × ℤˣ) (-1, -1) (by decide) (by decide)

/-- The `g = 2` biquadratic Galois CM action of `ℤˣ × ℤˣ` on itself. -/
@[expose]
def biquadGaloisAction : GaloisCmAction (ℤˣ × ℤˣ) biquadCmInv :=
  GaloisCmAction.regular (ℤˣ × ℤˣ) (-1, -1) (by decide) (by decide)

/-- The biquadratic Artin `L`-spectrum for `ℚ(√D₁, √D₂)`. -/
@[expose]
def biquadSpectrum (D₁ D₂ : ℤ) (h₁ : D₁ ≠ 0) (h₂ : D₂ ≠ 0) :
    ArtinCharacterSpectrum (ℤˣ × ℤˣ) (Fin 2) where
  char i g := if i = 0 then quadOddChar g.1 else quadOddChar g.2
  logDerivZero i := if i = 0 then quadLogDerivZero D₁ else quadLogDerivZero D₂
  conductor i := if i = 0 then (D₁.natAbs : ℝ) else (D₂.natAbs : ℝ)
  conductor_pos i := by
    fin_cases i
    · exact Nat.cast_pos.mpr (Int.natAbs_pos.mpr h₁)
    · exact Nat.cast_pos.mpr (Int.natAbs_pos.mpr h₂)

/-- Genus of `biquadCmInv` is `2`, so there are `2^2 = 4` CM types. -/
theorem biquadCmInv_genus_and_card :
    biquadCmInv.genus = 2 ∧ Fintype.card (CmType biquadCmInv) = 4 := by
  have hg : biquadCmInv.genus = 2 := by unfold CmInvolution.genus; decide
  exact ⟨hg, by rw [card_cmType_eq_two_pow_genus, hg]; norm_num⟩

/-- **Concrete `0`-binder realization 2 (`g = 2` biquadratic CM field averaging over all 4 CM
types)**: for `ℚ(√-3, √-4)`, averaging over all `4` CM types equals
`-log (2π Ω_{-3}) - log (2π Ω_{-4})`. -/
theorem realization_g2_biquadratic_averaged :
    biquadCmInv.genus = 2 ∧ Fintype.card (CmType biquadCmInv) = 4 ∧
    avgColmezFaltingsHeight biquadGaloisAction
        (biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
          isImagQuadDisc_neg_four.1.ne_zero) =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-3)) -
        Real.log (2 * Real.pi * chowlaSelbergPeriod (-4)) := by
  have ⟨hg, hcard⟩ := biquadCmInv_genus_and_card
  refine ⟨hg, hcard, ?_⟩
  set L := biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
    isImagQuadDisc_neg_four.1.ne_zero
  have huniv : (Finset.univ : Finset (ℤˣ × ℤˣ)) = {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by decide
  have hsum : ∀ i : Fin 2, ∑ σ : ℤˣ × ℤˣ, L.char i σ = 0 := fun i ↦ by
    fin_cases i <;> (rw [huniv]; simp [L, biquadSpectrum, quadOddChar])
  rw [avg_colmezFaltingsHeight_eq biquadGaloisAction L hsum, hg]
  have hip : ∀ i : Fin 2, ((Fintype.card (ℤˣ × ℤˣ) : ℂ)⁻¹ *
      ∑ σ : ℤˣ × ℤˣ, cmQuadInducedChar biquadGaloisAction σ * star (L.char i σ)) = 1 := fun i ↦ by
    have hreg : ∀ σ : ℤˣ × ℤˣ, cmQuadInducedChar biquadGaloisAction σ =
        if σ = (1, 1) then (2 : ℂ) else if σ = (-1, -1) then (-2 : ℂ) else 0 := fun σ ↦ by
      have h : cmQuadInducedChar biquadGaloisAction σ =
          if σ = (1, 1) then (biquadCmInv.genus : ℂ)
          else if σ = (-1, -1) then -(biquadCmInv.genus : ℂ) else 0 :=
        cmQuadInducedChar_regular (-1, -1) (by decide) (by decide) σ
      rw [h, hg]; norm_num
    rw [show Fintype.card (ℤˣ × ℤˣ) = 4 by decide, huniv]
    fin_cases i <;> (simp [hreg, L, biquadSpectrum, quadOddChar]; norm_num)
  rw [Fin.sum_univ_two, hip 0, hip 1]
  have h3 := neg_log_two_pi_mul_chowlaSelbergPeriod isImagQuadDisc_neg_three.1
    (by rw [quadDirichletLZero_neg_three]; norm_num)
  have h4 := neg_log_two_pi_mul_chowlaSelbergPeriod isImagQuadDisc_neg_four.1
    (by rw [quadDirichletLZero_neg_four]; norm_num)
  simp only [Complex.one_re, one_mul, L, biquadSpectrum, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff]; norm_num; linarith

/-- The `g = 3` direct-sum CM involution space `ℤˣ ⊕ ℤˣ ⊕ ℤˣ`. -/
@[expose]
def prodThreeCmInv : CmInvolution ((ℤˣ ⊕ ℤˣ) ⊕ ℤˣ) := (quadCmInv.sum quadCmInv).sum quadCmInv

/-- The `g = 3` Galois action of `ℤˣ × ℤˣ × ℤˣ` on `ℤˣ ⊕ ℤˣ ⊕ ℤˣ`. -/
@[expose]
def prodThreeGaloisAction : GaloisCmAction (ℤˣ × ℤˣ × ℤˣ) prodThreeCmInv :=
  ((quadGaloisAction.pullback (MonoidHom.fst ℤˣ (ℤˣ × ℤˣ)) (-1, -1, -1) rfl (by decide)
      (fun _ ↦ mul_comm _ _)).sum
    (quadGaloisAction.pullback ((MonoidHom.fst ℤˣ ℤˣ).comp (MonoidHom.snd ℤˣ (ℤˣ × ℤˣ)))
      (-1, -1, -1) rfl (by decide) (fun _ ↦ mul_comm _ _)) rfl).sum
    (quadGaloisAction.pullback ((MonoidHom.snd ℤˣ ℤˣ).comp (MonoidHom.snd ℤˣ (ℤˣ × ℤˣ)))
      (-1, -1, -1) rfl (by decide) (fun _ ↦ mul_comm _ _)) rfl

/-- The triple-product odd Artin character `χ₁₂₃(u, v, w) = u * v * w` on `ℤˣ × ℤˣ × ℤˣ`. -/
@[expose]
def tripleProdOddChar (g : ℤˣ × ℤˣ × ℤˣ) : ℂ :=
  quadOddChar g.1 * quadOddChar g.2.1 * quadOddChar g.2.2

/-- The `g = 3` Artin `L`-spectrum for `E_{-3} × E_{-4} × E_{-7}` with `χ₁₂₃`. -/
@[expose]
def prodThreeSpectrum : ArtinCharacterSpectrum (ℤˣ × ℤˣ × ℤˣ) (Fin 4) where
  char i g := match i with
    | ⟨0, _⟩ => quadOddChar g.1 | ⟨1, _⟩ => quadOddChar g.2.1
    | ⟨2, _⟩ => quadOddChar g.2.2 | ⟨3, _⟩ => tripleProdOddChar g
  logDerivZero i := match i with
    | ⟨0, _⟩ => quadLogDerivZero (-3) | ⟨1, _⟩ => quadLogDerivZero (-4)
    | ⟨2, _⟩ => quadLogDerivZero (-7) | ⟨3, _⟩ => 0
  conductor i := match i with
    | ⟨0, _⟩ => ((-3 : ℤ).natAbs : ℝ) | ⟨1, _⟩ => ((-4 : ℤ).natAbs : ℝ)
    | ⟨2, _⟩ => ((-7 : ℤ).natAbs : ℝ) | ⟨3, _⟩ => 1
  conductor_pos i := by fin_cases i <;> norm_num

/-- **Concrete `0`-binder realization 3 (`g = 3` CM product additivity and exact cancellation of
`χ₁₂₃`)**: on `E_{-3} × E_{-4} × E_{-7}`, `avgArtinWeight` vanishes on `χ₁₂₃` and the Colmez
height is the exact sum of the three elliptic Chowla–Selberg heights. -/
theorem realization_g3_cm_product_additivity :
    prodThreeCmInv.genus = 3 ∧ Fintype.card (CmType prodThreeCmInv) = 8 ∧
    avgArtinWeight prodThreeGaloisAction tripleProdOddChar = 0 ∧
    colmezFaltingsHeight prodThreeGaloisAction
        ((quadCmType.sum quadCmType).sum quadCmType) prodThreeSpectrum =
      colmezFaltingsHeight quadGaloisAction quadCmType
          (imagQuadSpectrum (-3) isImagQuadDisc_neg_three.1.ne_zero) +
        colmezFaltingsHeight quadGaloisAction quadCmType
          (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero) +
        colmezFaltingsHeight quadGaloisAction quadCmType
          (imagQuadSpectrum (-7) isImagQuadDisc_neg_seven.1.ne_zero) := by
  let A₁ := quadGaloisAction.pullback (MonoidHom.fst ℤˣ (ℤˣ × ℤˣ)) (-1, -1, -1) rfl (by decide)
    (fun _ ↦ mul_comm _ _)
  let A₂ := quadGaloisAction.pullback ((MonoidHom.fst ℤˣ ℤˣ).comp (MonoidHom.snd ℤˣ (ℤˣ × ℤˣ)))
    (-1, -1, -1) rfl (by decide) (fun _ ↦ mul_comm _ _)
  let A₃ := quadGaloisAction.pullback ((MonoidHom.snd ℤˣ ℤˣ).comp (MonoidHom.snd ℤˣ (ℤˣ × ℤˣ)))
    (-1, -1, -1) rfl (by decide) (fun _ ↦ mul_comm _ _)
  have hg : prodThreeCmInv.genus = 3 := by
    simp [prodThreeCmInv, CmInvolution.genus_sum, quadCmInv_genus]
  have hG8 : Fintype.card (ℤˣ × ℤˣ × ℤˣ) = 8 := by decide
  have hunivG : (Finset.univ : Finset (ℤˣ × ℤˣ × ℤˣ)) =
      {(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
       (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)} := by decide
  have hchi_sum : ∑ σ : ℤˣ × ℤˣ × ℤˣ, tripleProdOddChar σ = 0 := by
    rw [hunivG]; simp [tripleProdOddChar, quadOddChar]
  have hquad1 : ∀ u : ℤˣ, cmQuadInducedChar quadGaloisAction u = quadOddChar u := fun u ↦ by
    have h : cmQuadInducedChar quadGaloisAction u =
        if u = 1 then (quadCmInv.genus : ℂ) else if u = -1 then -(quadCmInv.genus : ℂ) else 0 :=
      cmQuadInducedChar_regular (-1 : ℤˣ) (by decide) (by decide) u
    rw [h, quadCmInv_genus]; rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [quadOddChar]
  have hquad_eval : ∀ σ : ℤˣ × ℤˣ × ℤˣ,
      cmQuadInducedChar prodThreeGaloisAction σ =
        quadOddChar σ.1 + quadOddChar σ.2.1 + quadOddChar σ.2.2 := fun σ ↦
    (cmQuadInducedChar_sum (A₁.sum A₂ rfl) A₃ rfl σ).trans (by
      rw [cmQuadInducedChar_sum A₁ A₂ rfl σ]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hquad1 σ.1) (hquad1 σ.2.1)) (hquad1 σ.2.2))
  have horth : ∑ σ : ℤˣ × ℤˣ × ℤˣ,
      cmQuadInducedChar prodThreeGaloisAction σ * star (tripleProdOddChar σ) = 0 := by
    simp_rw [hquad_eval]; rw [hunivG]; simp [tripleProdOddChar, quadOddChar]
  refine ⟨hg, by rw [card_cmType_eq_two_pow_genus, hg]; norm_num,
    avgArtinWeight_eq_zero_of_orthogonal prodThreeGaloisAction hchi_sum horth, ?_⟩
  have hadd : colmezFaltingsHeight prodThreeGaloisAction
      ((quadCmType.sum quadCmType).sum quadCmType) prodThreeSpectrum =
      colmezFaltingsHeight A₁ quadCmType prodThreeSpectrum +
        colmezFaltingsHeight A₂ quadCmType prodThreeSpectrum +
        colmezFaltingsHeight A₃ quadCmType prodThreeSpectrum :=
    (colmezFaltingsHeight_sum (A₁.sum A₂ rfl) A₃ rfl (quadCmType.sum quadCmType) quadCmType
      prodThreeSpectrum).trans (by rw [colmezFaltingsHeight_sum A₁ A₂ rfl])
  have hqc : ∀ u : ℤˣ, colmezCount quadGaloisAction quadCmType u = if u = 1 then 1 else 0 :=
    fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  have hw : ∀ (A : GaloisCmAction (ℤˣ × ℤˣ × ℤˣ) quadCmInv) (j : Fin 4) (proj : ℤˣ × ℤˣ × ℤˣ → ℤˣ)
      (_hc : ∀ σ, colmezCount A quadCmType σ = if proj σ = 1 then 1 else 0)
      (_heval : ∀ i : Fin 4, ∑ σ ∈ ({(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
        (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)} : Finset (ℤˣ × ℤˣ × ℤˣ)),
        ((if proj σ = 1 then (1 : ℕ) else 0 : ℕ) : ℂ) * star (prodThreeSpectrum.char i σ) =
          if i = j then 4 else 0),
      ∀ i : Fin 4, artinWeight A quadCmType (prodThreeSpectrum.char i) =
        if i = j then 1 / 2 else 0 := fun A j proj hc heval i ↦ by
    unfold artinWeight; simp_rw [hc]; rw [hG8, hunivG, heval i]; split_ifs <;> norm_num
  have hw₁ := hw A₁ 0 Prod.fst (fun ⟨u, _, _⟩ ↦ hqc u) fun i ↦ by
    fin_cases i <;> simp [prodThreeSpectrum, tripleProdOddChar, quadOddChar]; norm_num
  have hw₂ := hw A₂ 1 (fun σ ↦ σ.2.1) (fun ⟨_, v, _⟩ ↦ hqc v) fun i ↦ by
    fin_cases i <;> simp [prodThreeSpectrum, tripleProdOddChar, quadOddChar]; norm_num
  have hw₃ := hw A₃ 2 (fun σ ↦ σ.2.2) (fun ⟨_, _, w⟩ ↦ hqc w) fun i ↦ by
    fin_cases i <;> simp [prodThreeSpectrum, tripleProdOddChar, quadOddChar]; norm_num
  rw [hadd, colmezFaltingsHeight_imagQuad (-3) isImagQuadDisc_neg_three.1.ne_zero,
    colmezFaltingsHeight_imagQuad (-4) isImagQuadDisc_neg_four.1.ne_zero,
    colmezFaltingsHeight_imagQuad (-7) isImagQuadDisc_neg_seven.1.ne_zero]
  unfold colmezFaltingsHeight artinWeightReal
  simp only [Fin.sum_univ_four, hw₁, hw₂, hw₃, quadCmInv_genus]
  simp only [prodThreeSpectrum]; norm_num; ring

/-- The `g = 3` cyclic sextic CM involution space `Multiplicative (ZMod 6)` with `c = 3`. -/
@[expose]
def sexticCmInv : CmInvolution (Multiplicative (ZMod 6)) :=
  GaloisCmAction.regularInv (Multiplicative (ZMod 6)) (Multiplicative.ofAdd (3 : ZMod 6))
    (by decide) (by decide)

/-- The `g = 3` cyclic sextic Galois CM action of `Multiplicative (ZMod 6)` on itself. -/
@[expose]
def sexticGaloisAction : GaloisCmAction (Multiplicative (ZMod 6)) sexticCmInv :=
  GaloisCmAction.regular (Multiplicative (ZMod 6)) (Multiplicative.ofAdd (3 : ZMod 6))
    (by decide) (by decide)

/-- The contiguous half-interval CM type `Φ_cyc = {0, 1, 2}` on `Multiplicative (ZMod 6)`. -/
@[expose]
def sexticHalfCmType : CmType sexticCmInv :=
  CmType.ofMemIff sexticCmInv
    {Multiplicative.ofAdd (0 : ZMod 6), Multiplicative.ofAdd (1 : ZMod 6),
     Multiplicative.ofAdd (2 : ZMod 6)}
    fun x ↦ by fin_cases x <;> decide

/-- **Concrete `0`-binder realization 4 (`g = 3` cyclic sextic discrepancy cancellation)**:
on `Multiplicative (ZMod 6)`, `Φ_cyc = {0, 1, 2}` has `a_{Φ_cyc}(1) = 2` and `a_{Φ_cyc}(2) = 1`,
while averaging over all `2^3 = 8` CM types cancels the discrepancy to `3 / 2`. -/
theorem realization_g3_cyclic_sextic_averaging :
    sexticCmInv.genus = 3 ∧ Fintype.card (CmType sexticCmInv) = 8 ∧
    colmezCount sexticGaloisAction sexticHalfCmType (Multiplicative.ofAdd (1 : ZMod 6)) = 2 ∧
    colmezCount sexticGaloisAction sexticHalfCmType (Multiplicative.ofAdd (2 : ZMod 6)) = 1 ∧
    ((2 ^ sexticCmInv.genus : ℂ)⁻¹) * ∑ Φ : CmType sexticCmInv,
        (colmezCount sexticGaloisAction Φ (Multiplicative.ofAdd (1 : ZMod 6)) : ℂ) = 3 / 2 ∧
    ((2 ^ sexticCmInv.genus : ℂ)⁻¹) * ∑ Φ : CmType sexticCmInv,
        (colmezCount sexticGaloisAction Φ (Multiplicative.ofAdd (2 : ZMod 6)) : ℂ) = 3 / 2 := by
  have hg : sexticCmInv.genus = 3 := by unfold CmInvolution.genus; decide
  have hreg : ∀ σ : Multiplicative (ZMod 6), cmQuadInducedChar sexticGaloisAction σ =
      if σ = 1 then (sexticCmInv.genus : ℂ)
      else if σ = Multiplicative.ofAdd (3 : ZMod 6) then -(sexticCmInv.genus : ℂ) else 0 :=
    fun σ ↦ cmQuadInducedChar_regular (Multiplicative.ofAdd (3 : ZMod 6)) (by decide) (by decide) σ
  refine ⟨hg, by rw [card_cmType_eq_two_pow_genus, hg]; norm_num, by decide, by decide, ?_, ?_⟩
  · rw [avg_colmezCount_eq, hreg, hg]
    simp [show Multiplicative.ofAdd (1 : ZMod 6) ≠ 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 6) ≠ Multiplicative.ofAdd (3 : ZMod 6) by decide]
  · rw [avg_colmezCount_eq, hreg, hg]
    simp [show Multiplicative.ofAdd (2 : ZMod 6) ≠ 1 by decide,
      show Multiplicative.ofAdd (2 : ZMod 6) ≠ Multiplicative.ofAdd (3 : ZMod 6) by decide]

end ConcreteRealizations

/-! ### 6. Sharp Counterexamples -/

section SharpCounterexamples

private theorem log_Gamma_inv_lower {n : ℝ} (hn : 2 < n) :
    n * Real.log n - Real.log Real.pi ≤ n * Real.log (Real.Gamma (1 / n)) := by
  have hn0 : 0 < n := by linarith
  have hden : 0 < n + 2 := by linarith
  have hg := Real.Gamma_pos_of_pos (div_pos one_pos hn0)
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < 1 / n + 1))
    (show 0 ≤ 2 / (n + 2) by positivity) (show 0 ≤ n / (n + 2) by positivity)
    (by field_simp [hden.ne']; ring)
  have harg : (2 / (n + 2)) * (1 / 2) + (n / (n + 2)) * (1 / n + 1) = 1 := by
    field_simp [hn0.ne', hden.ne']; ring
  simp only [Function.comp_apply, smul_eq_mul, harg, Real.Gamma_one, Real.log_one,
    Real.Gamma_one_half_eq, Real.Gamma_add_one (div_pos one_pos hn0).ne'] at hconv
  rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (div_pos one_pos hn0).ne' hg.ne',
    Real.log_div one_ne_zero hn0.ne', Real.log_one, zero_sub] at hconv
  have hm := mul_le_mul_of_nonneg_left hconv hden.le; rw [mul_zero] at hm
  have hsimp : (n + 2) * (2 / (n + 2) * (Real.log Real.pi / 2) +
      n / (n + 2) * (-Real.log n + Real.log (Real.Gamma (1 / n)))) =
      Real.log Real.pi - n * Real.log n + n * Real.log (Real.Gamma (1 / n)) := by
    field_simp [hden.ne']; ring
  linarith

private theorem log_two_pi_mul_period_neg_three_pos :
    0 < Real.log (2 * Real.pi * chowlaSelbergPeriod (-3)) := by
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have hpi := Real.pi_pos
  have hlogG := log_Gamma_inv_lower (by norm_num : (2 : ℝ) < 3)
  rw [show 2 * Real.pi * chowlaSelbergPeriod (-3) =
      Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) by
      rw [chowlaSelbergPeriod_neg_three]; field_simp [hpi.ne']; ring,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' (pow_pos hg 3).ne',
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.log_pow, Real.log_mul two_ne_zero hpi.ne']
  have hpi4 : Real.log Real.pi < Real.log 4 := Real.log_lt_log hpi Real.pi_lt_four
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlt : Real.log ((2 : ℝ) ^ 10) < Real.log ((3 : ℝ) ^ 7) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt; norm_num at hlt; norm_num; linarith

private theorem log_two_pi_mul_period_neg_four_pos :
    0 < Real.log (2 * Real.pi * chowlaSelbergPeriod (-4)) := by
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hpi := Real.pi_pos; have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlogG := log_Gamma_inv_lower (by norm_num : (2 : ℝ) < 4)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [show 2 * Real.pi * chowlaSelbergPeriod (-4) =
      Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi) by
      rw [chowlaSelbergPeriod_neg_four,
        show (2 * Real.pi) ^ (3 / 2 : ℝ) = (2 * Real.pi) * Real.sqrt (2 * Real.pi) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h2pi.le (by norm_num)]; norm_num]
      field_simp [h2pi.ne'],
    Real.log_div (pow_pos hg 2).ne' (Real.sqrt_pos.mpr h2pi).ne', Real.log_pow,
    Real.log_sqrt h2pi.le, Real.log_mul two_ne_zero hpi.ne']
  have hpi4 : Real.log Real.pi < Real.log 4 := Real.log_lt_log hpi Real.pi_lt_four
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num; linarith

/-- **Sharp Counterexample 1 (Non-CM-type subset fails disjointness and `a(σ) + a(cσ) = g`)**. -/
theorem counterexample_non_cm_type_subset :
    let T : Finset (ℤˣ × ℤˣ) := {(1, 1), (-1, -1)}
    T.card = biquadCmInv.genus ∧ ¬ Disjoint T (T.image biquadCmInv.conj) ∧
    T ∪ T.image biquadCmInv.conj ≠ Finset.univ ∧
    (T.filter fun x ↦ biquadGaloisAction.act (1 : ℤˣ × ℤˣ)⁻¹ x ∈ T).card +
      (T.filter fun x ↦ biquadGaloisAction.act biquadGaloisAction.conjElem⁻¹ x ∈ T).card ≠
      biquadCmInv.genus := by
  dsimp only; rw [biquadCmInv_genus_and_card.1]
  exact ⟨by decide, Finset.not_disjoint_iff.mpr ⟨(1, 1), by decide, by decide⟩,
    by decide, by decide⟩

/-- **Sharp Counterexample 2 (Wrong Artin conductor shift breaks Chowla–Selberg agreement)**:
replacing the true conductor `|-4| = 4` of `ℚ(i)` by `1` increases the Colmez functional by
`+(1 / 2) log 2 ≠ 0`, breaking equality with `-log (2π Ω_{ℚ(i)})`. -/
theorem counterexample_wrong_conductor_shift :
    let Lwrong : ArtinCharacterSpectrum ℤˣ Unit :=
      ⟨fun _ ↦ quadOddChar, fun _ ↦ quadLogDerivZero (-4), fun _ ↦ 1, fun _ ↦ by norm_num⟩
    colmezFaltingsHeight quadGaloisAction quadCmType Lwrong -
        colmezFaltingsHeight quadGaloisAction quadCmType
          (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero) = (1 / 2 : ℝ) * Real.log 2 ∧
    colmezFaltingsHeight quadGaloisAction quadCmType Lwrong ≠
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-4)) := by
  dsimp only
  set Lwrong : ArtinCharacterSpectrum ℤˣ Unit :=
    ⟨fun _ ↦ quadOddChar, fun _ ↦ quadLogDerivZero (-4), fun _ ↦ 1, fun _ ↦ by norm_num⟩
  have hwrong : colmezFaltingsHeight quadGaloisAction quadCmType Lwrong =
      -(1 / 2 : ℝ) * quadLogDerivZero (-4) - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    unfold colmezFaltingsHeight artinWeightReal
    rw [Fintype.sum_unique, artinWeight_quadOddChar, quadCmInv_genus]; norm_num; ring
  have htrue1 := colmezFaltingsHeight_imagQuad (-4) isImagQuadDisc_neg_four.1.ne_zero quadCmType
  have htrue2 := colmezFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_four.1
    (by rw [quadDirichletLZero_neg_four]; norm_num) quadCmType
  have h4 : Real.log (((-4 : ℤ).natAbs : ℝ)) = 2 * Real.log 2 := by
    rw [show ((-4 : ℤ).natAbs : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hdiff : colmezFaltingsHeight quadGaloisAction quadCmType Lwrong -
      colmezFaltingsHeight quadGaloisAction quadCmType
        (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [hwrong, htrue1, h4]; ring
  exact ⟨hdiff, fun heq ↦ by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩

/-- **Sharp Counterexample 3 (Unweighted sum without `1 / 2^g` fails the averaged Colmez formula)**:
for `ℚ(√-3, √-4)`, the averaged height is strictly negative, so the unweighted sum over all `4` CM
types equals `4 * h_avg ≠ h_avg`. -/
theorem counterexample_unweighted_sum_without_inv_two_pow :
    let L := biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
      isImagQuadDisc_neg_four.1.ne_zero
    avgColmezFaltingsHeight biquadGaloisAction L < 0 ∧
    (∑ Φ : CmType biquadCmInv, colmezFaltingsHeight biquadGaloisAction Φ L) =
      4 * avgColmezFaltingsHeight biquadGaloisAction L ∧
    (∑ Φ : CmType biquadCmInv, colmezFaltingsHeight biquadGaloisAction Φ L) ≠
      avgColmezFaltingsHeight biquadGaloisAction L := by
  dsimp only
  set L := biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
    isImagQuadDisc_neg_four.1.ne_zero
  have hneg : avgColmezFaltingsHeight biquadGaloisAction L < 0 := by
    rw [realization_g2_biquadratic_averaged.2.2]
    linarith [log_two_pi_mul_period_neg_three_pos, log_two_pi_mul_period_neg_four_pos]
  have h4 : (∑ Φ : CmType biquadCmInv, colmezFaltingsHeight biquadGaloisAction Φ L) =
      4 * avgColmezFaltingsHeight biquadGaloisAction L := by
    unfold avgColmezFaltingsHeight; rw [biquadCmInv_genus_and_card.1]; norm_num; ring
  exact ⟨hneg, h4, fun heq ↦ by linarith⟩

end SharpCounterexamples

end PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
