/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Basic
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.ForcingAxioms

/-!
# Internal Projective Hierarchy, $\Sigma^1_n$-Separation, and $S$-Properness in Transitive Models

This module provides canonical internal definitions (under standard Lean axioms) for arbitrary
transitive $\mathrm{ZF}$/$\mathrm{ZFC}$ model classes `M : ZFClass.{u}`, bridging internal
forcing theory (`PaperLib.SetTheory.IteratedProperForcing.ModelForcing`) and descriptive set
theory (`PaperLib.SetTheory.Descriptive.ProjectiveHierarchy`):

1. **Internal reals, CH, and countable ordinal codes in `M`**:
   - `IsModelReal M x`: $x \in M$ is a subset of $\omega$ (`x ⊆ Ordinal.omega0.toZFSet`).
   - `IsModelCH M`: $(2^{\aleph_0})^M = (\omega_1)^M$, i.e. `M.HasModelContinuumEq M.modelOmegaOne`.
   - `IsModelOrdCode M α r`: `r` is a real in `M` coding a reflexive well-ordering `R ⊆ D × D`
     on a subset `D ⊆ ω` (`D = {m ∈ ω | ⟨m, m⟩ ∈ r}`) of order type $\alpha < (\omega_1)^M$, valid
     for all countable ordinals (both finite and infinite), with uniqueness (`ord_unique`) and
     ambient existence (`exists_isModelOrdCode_univ`).
2. **Internal second-order / projective definability ($\Sigma^1_n$, $\Pi^1_n$, $\Delta^1_n$) in
   `M`**:
   - `ArithFormula` and `ArithFormula.Realize`: first-order arithmetic syntax and truth over
     $(\omega, +, \cdot, <)$ with real membership parameters.
   - `IsModelLightfaceSigma1Rel M n k R`: recursive $\Sigma^1_n$ predicates on
     $(\mathcal{P}^M(\omega))^k$.
   - `IsModelLightfaceSigma1`, `IsModelLightfacePi1`, `IsModelLightfaceDelta1`: lightface
     projective subsets of $\mathcal{P}^M(\omega)$.
   - `IsModelRealParamSigma1`, `IsModelRealParamPi1`, `IsModelRealParamDelta1`:
     real-parameterized projective subsets of $\mathcal{P}^M(\omega)$.
   - `IsModelBoldfaceSigma1`, `IsModelBoldfacePi1`, `IsModelBoldfaceDelta1`: boldface
     $\boldsymbol{\Sigma}^1_n$, $\boldsymbol{\Pi}^1_n$, $\boldsymbol{\Delta}^1_n$ subsets of
     $\mathcal{P}^M(\omega)$.
   - `IsModelOrdParamSigma1`, `IsModelOrdParamPi1`, `IsModelOrdParamDelta1`: code-invariant
     ordinal-parameterized $\Sigma^1_n(\alpha_0)$, $\Pi^1_n(\alpha_0)$, and $\Delta^1_n(\alpha_0)$
     subsets of $\mathcal{P}^M(\omega)$ relative to a coded countable ordinal
     $\alpha_0 < (\omega_1)^M$ (requiring a single lightface $\Sigma^1_n$ binary relation uniform
     across all codes `r` of $\alpha_0$), together with non-collapse separation from boldface
     `IsModelBoldfaceDelta1` (`exists_isModelBoldfaceDelta1_not_isModelOrdParamDelta1_univ`).
3. **Internal separation properties in `M`**:
   - `SatisfiesModelBoldfaceSigma1Sep M n`, `SatisfiesModelLightfaceSigma1Sep M n`, and
     `SatisfiesModelOrdParamSigma1Sep M n α₀`.
4. **Internal $S$-proper forcing and internal Suslin trees**:
   - `IsModelSProper M S pSet leSet one` with `isModelSProper_of_isModelProper`,
     `IsModelSProper.mono`, and `isModelSProper_univ_of_isModelCountable`.
   - `IsModelSuslinTree M T R` and
     `satisfiesModelSuslinHypothesis_iff_not_exists_isModelSuslinTree`.

## Main declarations

- `IsModelReal`, `IsModelCH`, `IsModelOrdCode`, `IsModelOrdCode.ord_unique`,
  `exists_isModelOrdCode_univ` (in `PaperLib.SetTheory.IteratedProperForcing`).
- `ArithFormula`, `ArithFormula.Realize`, `IsModelLightfaceSigma1Rel`,
  `IsModelLightfaceSigma1`, `IsModelLightfacePi1`, `IsModelLightfaceDelta1`,
  `IsModelRealParamSigma1`, `IsModelRealParamPi1`, `IsModelRealParamDelta1`,
  `IsModelBoldfaceSigma1`, `IsModelBoldfacePi1`, `IsModelBoldfaceDelta1`,
  `IsModelOrdParamSigma1`, `IsModelOrdParamPi1`, `IsModelOrdParamDelta1`,
  `exists_isModelBoldfaceDelta1_not_isModelOrdParamDelta1_univ`.
- `SatisfiesModelBoldfaceSigma1Sep`, `SatisfiesModelLightfaceSigma1Sep`,
  `SatisfiesModelOrdParamSigma1Sep`.
- `IsModelSProper`, `isModelSProper_of_isModelProper`, `IsModelSProper.mono`,
  `isModelSProper_univ_of_isModelCountable`, `IsModelSuslinTree`,
  `satisfiesModelSuslinHypothesis_iff_not_exists_isModelSuslinTree`.

## References

- J. W. Addison, *Separation principles in the hierarchies of classical and effective descriptive
  set theory*, Fundamenta Mathematicae 46 (1958), 123–135, `doi:10.4064/fm-46-2-123-135`.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York, 1995,
  `doi:10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam, 1980,
  `doi:10.1016/s0049-237x(08)x7037-5`, ISBN `978-0-444-85401-8`.
- E. W. Miller, *A Note on Souslin's Problem*, Amer. J. Math. 65 (1943), 673–678,
  `doi:10.2307/2371874`.
- Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, Providence, RI, 2009,
  `doi:10.1090/surv/155`.
- S. Shelah, *Proper and Improper Forcing*, 2nd ed., Springer-Verlag, Berlin, 1998,
  `doi:10.1007/978-3-662-12831-2`, ISBN `978-3-540-51700-9`.
-/

public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace PaperLib.SetTheory.IteratedProperForcing

/-! ### 1. Internal Reals, Continuum Hypothesis, and Countable Ordinal Codes -/

section ModelRealsAndCH

/-- `IsModelReal M x` asserts that `x ∈ M` is a real (subset of `ω.toZFSet`). -/
def IsModelReal (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ M ∧ x ⊆ Ordinal.omega0.toZFSet

theorem isModelReal_def (M : ZFClass.{u}) (x : ZFSet.{u}) :
    IsModelReal M x = (x ∈ M ∧ x ⊆ Ordinal.omega0.toZFSet) := by
  unfold IsModelReal; rfl

@[grind =]
theorem isModelReal_iff {M : ZFClass.{u}} {x : ZFSet.{u}} :
    IsModelReal M x ↔ x ∈ M ∧ x ⊆ Ordinal.omega0.toZFSet := Iff.rfl

/-- `IsModelCH M` asserts that `M` satisfies the Continuum Hypothesis
$(2^{\aleph_0})^M = (\omega_1)^M$. -/
def IsModelCH (M : ZFClass.{u}) : Prop :=
  M.HasModelContinuumEq M.modelOmegaOne

theorem isModelCH_def (M : ZFClass.{u}) :
    IsModelCH M = M.HasModelContinuumEq M.modelOmegaOne := by
  unfold IsModelCH; rfl

@[simp, grind =]
theorem isModelCH_iff {M : ZFClass.{u}} :
    IsModelCH M ↔ M.HasModelContinuumEq M.modelOmegaOne := Iff.rfl

/-- `IsModelOrdCode M α r` asserts that `r` is a real in `M` coding a reflexive well-ordering
`R ⊆ D × D` on a field `D ⊆ ω` (`D = {m ∈ ω | ⟨m, m⟩ ∈ r}`) of order type `α < (ω₁)^M`, via
Cantor pairing `Nat.pair` embedded in `ω.toZFSet`. This handles every countable ordinal
`α < (ω₁)^M`, both finite (including `0` and `1`) and infinite. -/
def IsModelOrdCode (M : ZFClass.{u}) (α : Ordinal.{u}) (r : ZFSet.{u}) : Prop :=
  α < M.modelOmegaOne ∧ IsModelReal M r ∧
  ∃ (D R : ZFSet.{u}), D ∈ M ∧ R ∈ M ∧ D ⊆ Ordinal.omega0.toZFSet ∧ R ⊆ D.prod D ∧
    (∀ m : ℕ, (m : Ordinal.{u}).toZFSet ∈ D ↔
      ZFSet.pair (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet ∈ R) ∧
    (∀ m n : ℕ, ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R ↔
      ((Nat.pair m n : ℕ) : Ordinal.{u}).toZFSet ∈ r) ∧
    ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet D f ∧
      ∀ β < α, ∀ γ < α, ∀ m n : ℕ,
        ZFSet.pair β.toZFSet (m : Ordinal.{u}).toZFSet ∈ f →
        ZFSet.pair γ.toZFSet (n : Ordinal.{u}).toZFSet ∈ f →
        (β ≤ γ ↔ ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R)

theorem isModelOrdCode_def (M : ZFClass.{u}) (α : Ordinal.{u}) (r : ZFSet.{u}) :
    IsModelOrdCode M α r =
      (α < M.modelOmegaOne ∧ IsModelReal M r ∧
        ∃ (D R : ZFSet.{u}), D ∈ M ∧ R ∈ M ∧ D ⊆ Ordinal.omega0.toZFSet ∧ R ⊆ D.prod D ∧
          (∀ m : ℕ, (m : Ordinal.{u}).toZFSet ∈ D ↔
            ZFSet.pair (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet ∈ R) ∧
          (∀ m n : ℕ, ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R ↔
            ((Nat.pair m n : ℕ) : Ordinal.{u}).toZFSet ∈ r) ∧
          ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet D f ∧
            ∀ β < α, ∀ γ < α, ∀ m n : ℕ,
              ZFSet.pair β.toZFSet (m : Ordinal.{u}).toZFSet ∈ f →
              ZFSet.pair γ.toZFSet (n : Ordinal.{u}).toZFSet ∈ f →
              (β ≤ γ ↔ ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R)) := by
  unfold IsModelOrdCode; rfl

@[grind =]
theorem isModelOrdCode_iff {M : ZFClass.{u}} {α : Ordinal.{u}} {r : ZFSet.{u}} :
    IsModelOrdCode M α r ↔
      α < M.modelOmegaOne ∧ IsModelReal M r ∧
      ∃ (D R : ZFSet.{u}), D ∈ M ∧ R ∈ M ∧ D ⊆ Ordinal.omega0.toZFSet ∧ R ⊆ D.prod D ∧
        (∀ m : ℕ, (m : Ordinal.{u}).toZFSet ∈ D ↔
          ZFSet.pair (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet ∈ R) ∧
        (∀ m n : ℕ, ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R ↔
          ((Nat.pair m n : ℕ) : Ordinal.{u}).toZFSet ∈ r) ∧
        ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet D f ∧
          ∀ β < α, ∀ γ < α, ∀ m n : ℕ,
            ZFSet.pair β.toZFSet (m : Ordinal.{u}).toZFSet ∈ f →
            ZFSet.pair γ.toZFSet (n : Ordinal.{u}).toZFSet ∈ f →
            (β ≤ γ ↔ ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R) :=
  Iff.rfl

theorem IsModelOrdCode.lt_modelOmegaOne {M : ZFClass.{u}} {α : Ordinal.{u}} {r : ZFSet.{u}}
    (h : IsModelOrdCode M α r) : α < M.modelOmegaOne := h.1

theorem IsModelOrdCode.isModelReal {M : ZFClass.{u}} {α : Ordinal.{u}} {r : ZFSet.{u}}
    (h : IsModelOrdCode M α r) : IsModelReal M r := h.2.1

private theorem mem_omega0_toZFSet_iff {z : ZFSet.{u}} :
    z ∈ Ordinal.omega0.toZFSet ↔ ∃ m : ℕ, z = (m : Ordinal.{u}).toZFSet := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [Ordinal.lt_omega0] at hβ
    obtain ⟨m, rfl⟩ := hβ
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(m : Ordinal.{u}), Ordinal.lt_omega0.mpr ⟨m, rfl⟩, rfl⟩

/-- Any ordinal code `r` determines at most one ordinal `α`. -/
theorem IsModelOrdCode.ord_unique {M : ZFClass.{u}} {α β : Ordinal.{u}} {r : ZFSet.{u}}
    (hα : IsModelOrdCode M α r) (hβ : IsModelOrdCode M β r) : α = β := by
  obtain ⟨_, _, D₁, R₁, _, _, hD₁ω, hR₁sub, hD₁mem, hR₁mem, f₁, _, hf₁bij, hf₁ord⟩ := hα
  obtain ⟨_, _, D₂, R₂, _, _, hD₂ω, hR₂sub, hD₂mem, hR₂mem, f₂, _, hf₂bij, hf₂ord⟩ := hβ
  have hDeq : D₁ = D₂ := by
    ext z
    constructor
    · intro hz
      obtain ⟨m, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₁ω hz)
      exact (hD₂mem m).mpr ((hR₂mem m m).mpr ((hR₁mem m m).mp ((hD₁mem m).mp hz)))
    · intro hz
      obtain ⟨m, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₂ω hz)
      exact (hD₁mem m).mpr ((hR₁mem m m).mpr ((hR₂mem m m).mp ((hD₂mem m).mp hz)))
  subst hDeq
  have hReq : R₁ = R₂ := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hR₁sub hp)
      obtain ⟨m, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₁ω ha)
      obtain ⟨n, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₁ω hb)
      exact (hR₂mem m n).mpr ((hR₁mem m n).mp hp)
    · intro hp
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hR₂sub hp)
      obtain ⟨m, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₁ω ha)
      obtain ⟨n, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₁ω hb)
      exact (hR₁mem m n).mpr ((hR₂mem m n).mp hp)
  subst hReq
  let Rstrict : ZFSet.{u} := R₁.sep fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ a ≠ b
  have toStrictIso : ∀ {ξ : Ordinal.{u}} {f : ZFSet.{u}},
      ZFSet.IsZFBijection ξ.toZFSet D₁ f →
      (∀ γ < ξ, ∀ δ < ξ, ∀ m n : ℕ,
        ZFSet.pair γ.toZFSet (m : Ordinal.{u}).toZFSet ∈ f →
        ZFSet.pair δ.toZFSet (n : Ordinal.{u}).toZFSet ∈ f →
        (γ ≤ δ ↔ ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R₁)) →
      ZFSet.IsZFOrdRelIso f ξ.toZFSet D₁ Rstrict := by
    intro ξ f hfbij hford
    refine ⟨ZFSet.isOrdinal_toZFSet ξ, hfbij.1, hfbij.2.2, ?_⟩
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu₁
    obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu₂
    obtain ⟨m, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₁ω hv₁)
    obtain ⟨n, rfl⟩ := mem_omega0_toZFSet_iff.mp (hD₁ω hv₂)
    rw [Ordinal.toZFSet_mem_toZFSet_iff]
    simp only [Rstrict, ZFSet.mem_sep]
    constructor
    · intro hlt
      refine ⟨(hford γ hγ δ hδ m n hp₁ hp₂).mp hlt.le,
        (m : Ordinal.{u}).toZFSet, (n : Ordinal.{u}).toZFSet, rfl, ?_⟩
      intro heq
      have hγδ : γ.toZFSet = δ.toZFSet :=
        hfbij.2.1 _ hu₁ _ hu₂ _ hp₁ (heq ▸ hp₂)
      exact hlt.ne (Ordinal.toZFSet_injective hγδ)
    · rintro ⟨hmem, a, b, hpair, hne⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
      have hle := (hford γ hγ δ hδ m n hp₁ hp₂).mpr hmem
      refine lt_of_le_of_ne hle ?_
      rintro rfl
      obtain ⟨w, _, hw⟩ := hfbij.1.2 _ hu₁
      exact hne ((hw _ hp₁).trans (hw _ hp₂).symm)
  have h1 : ZFSet.IsZFOrdRelIso f₁ α.toZFSet D₁ Rstrict := toStrictIso hf₁bij hf₁ord
  have h2 : ZFSet.IsZFOrdRelIso f₂ β.toZFSet D₁ Rstrict := toStrictIso hf₂bij hf₂ord
  exact Ordinal.toZFSet_injective (h1.unique h2).1

/-- Positive non-vacuity witness: `∅` codes `0` in `Set.univ`. -/
theorem isModelOrdCode_zero_empty_univ :
    IsModelOrdCode (Set.univ : ZFClass.{u}) 0 ∅ := by
  refine ⟨?_, ⟨Set.mem_univ _, ZFSet.empty_subset _⟩,
    ∅, ∅, Set.mem_univ _, Set.mem_univ _, ZFSet.empty_subset _, ZFSet.empty_subset _,
    fun m ↦ by simp, fun m n ↦ by simp,
    ∅, Set.mem_univ _, ?_, fun β hβ ↦ (not_lt_of_ge zero_le hβ).elim⟩
  · rw [ZFClass.modelOmegaOne_univ, Cardinal.lt_ord]
    simp
  · simpa [Ordinal.toZFSet_zero] using ZFSet.isZFBijection_empty

/-- Positive non-vacuity witness: every countable ordinal `α < (ω₁)^V` admits an ordinal code
`r` in `Set.univ` (covering both finite ordinals and infinite countable ordinals). -/
theorem exists_isModelOrdCode_univ {α : Ordinal.{u}}
    (hα : α < ZFClass.modelOmegaOne (Set.univ : ZFClass.{u})) :
    ∃ r : ZFSet.{u}, IsModelOrdCode (Set.univ : ZFClass.{u}) α r := by
  have hcard : α.card ≤ ℵ₀ := by
    rw [ZFClass.modelOmegaOne_univ] at hα
    have hlt : α.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hα
    rw [← Cardinal.succ_aleph0] at hlt
    exact Order.lt_succ_iff.mp hlt
  have hcnt : (Set.Iio α).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Ordinal.cardinalMk_Iio]
    simpa [Cardinal.lift_aleph0] using Cardinal.lift_le.{u + 1, u}.mpr hcard
  have : Countable (Set.Iio α) := hcnt.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Set.Iio α)
  let D : ZFSet.{u} := Ordinal.omega0.toZFSet.sep fun z ↦
    ∃ β : Set.Iio α, z = (g β : Ordinal.{u}).toZFSet
  let f : ZFSet.{u} := (α.toZFSet.prod D).sep fun p ↦
    ∃ β : Set.Iio α, p = ZFSet.pair β.1.toZFSet (g β : Ordinal.{u}).toZFSet
  let R : ZFSet.{u} := (D.prod D).sep fun p ↦
    ∃ β γ : Set.Iio α, β.1 ≤ γ.1 ∧
      p = ZFSet.pair (g β : Ordinal.{u}).toZFSet (g γ : Ordinal.{u}).toZFSet
  let r : ZFSet.{u} := Ordinal.omega0.toZFSet.sep fun z ↦
    ∃ m n : ℕ, ZFSet.pair (m : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ∈ R ∧
      z = ((Nat.pair m n : ℕ) : Ordinal.{u}).toZFSet
  have hnat_inj : ∀ {m n : ℕ},
      ((m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet) ↔ m = n := fun {m n} ↦ by
    constructor
    · intro h
      exact Nat.cast_injective (Ordinal.toZFSet_injective h)
    · rintro rfl; rfl
  have hgD : ∀ β : Set.Iio α, (g β : Ordinal.{u}).toZFSet ∈ D := by
    intro β
    rw [ZFSet.mem_sep]
    exact ⟨mem_omega0_toZFSet_iff.mpr ⟨_, rfl⟩, β, rfl⟩
  refine ⟨r, hα, ⟨Set.mem_univ _, ZFSet.sep_subset⟩,
    D, R, Set.mem_univ _, Set.mem_univ _, ZFSet.sep_subset, ZFSet.sep_subset,
    ?_, ?_, f, Set.mem_univ _, ?_, ?_⟩
  · intro m
    simp only [D, R, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨hmω, β, hβ⟩
      refine ⟨⟨⟨hmω, β, hβ⟩, ⟨hmω, β, hβ⟩⟩, β, β, le_rfl, ?_⟩
      rw [hβ]
    · rintro ⟨⟨hmD, _⟩, β, γ, _, hpair⟩
      obtain ⟨h1, _⟩ := ZFSet.pair_inj.mp hpair
      exact ⟨hmD.1, β, h1⟩
  · intro m n
    simp only [r, ZFSet.mem_sep]
    constructor
    · intro hmn
      exact ⟨mem_omega0_toZFSet_iff.mpr ⟨_, rfl⟩, m, n, hmn, rfl⟩
    · rintro ⟨_, m', n', hm'n', heq⟩
      have hpair : Nat.pair m n = Nat.pair m' n' := hnat_inj.mp heq
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hpair
      exact hm'n'
  · refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩,
      fun a₁ ha₁ a₂ ha₂ b hp₁ hp₂ ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      refine ⟨(g ⟨β, hβ⟩ : Ordinal.{u}).toZFSet, ?_, fun y hy ↦ ?_⟩
      · exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hgD ⟨β, hβ⟩⟩, ⟨β, hβ⟩, rfl⟩
      · simp only [f, ZFSet.mem_sep] at hy
        obtain ⟨_, γ, hpair⟩ := hy
        obtain ⟨hβγ, hyeq⟩ := ZFSet.pair_inj.mp hpair
        have : (⟨β, hβ⟩ : Set.Iio α) = γ := Subtype.ext (Ordinal.toZFSet_injective hβγ)
        rw [← this] at hyeq
        exact hyeq
    · simp only [f, ZFSet.mem_sep] at hp₁ hp₂
      obtain ⟨_, β₁, h1⟩ := hp₁
      obtain ⟨_, β₂, h2⟩ := hp₂
      obtain ⟨ha₁eq, hb₁⟩ := ZFSet.pair_inj.mp h1
      obtain ⟨ha₂eq, hb₂⟩ := ZFSet.pair_inj.mp h2
      have hgeq : g β₁ = g β₂ := hnat_inj.mp (hb₁.symm.trans hb₂)
      have hβeq : β₁ = β₂ := hg hgeq
      rw [ha₁eq, ha₂eq, hβeq]
    · simp only [D, ZFSet.mem_sep] at hb
      obtain ⟨_, β, rfl⟩ := hb
      refine ⟨β.1.toZFSet, Ordinal.mem_toZFSet_iff.mpr ⟨β.1, β.2, rfl⟩, ?_⟩
      exact ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨Ordinal.mem_toZFSet_iff.mpr ⟨β.1, β.2, rfl⟩, hgD β⟩, β, rfl⟩
  · intro β hβ γ hγ m n hp₁ hp₂
    simp only [f, ZFSet.mem_sep] at hp₁ hp₂
    obtain ⟨_, β', h1⟩ := hp₁
    obtain ⟨_, γ', h2⟩ := hp₂
    obtain ⟨hβeq, hm⟩ := ZFSet.pair_inj.mp h1
    obtain ⟨hγeq, hn⟩ := ZFSet.pair_inj.mp h2
    have hβ' : β' = ⟨β, hβ⟩ := Subtype.ext (Ordinal.toZFSet_injective hβeq.symm)
    have hγ' : γ' = ⟨γ, hγ⟩ := Subtype.ext (Ordinal.toZFSet_injective hγeq.symm)
    subst hβ'; subst hγ'
    simp only [R, ZFSet.mem_sep]
    constructor
    · intro hle
      rw [hm, hn]
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hgD ⟨β, hβ⟩, hgD ⟨γ, hγ⟩⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩, hle, rfl⟩
    · rintro ⟨_, β₂, γ₂, hle, hpair⟩
      obtain ⟨hm', hn'⟩ := ZFSet.pair_inj.mp hpair
      have h1' : β₂ = ⟨β, hβ⟩ := hg (hnat_inj.mp (hm'.symm.trans hm))
      have h2' : γ₂ = ⟨γ, hγ⟩ := hg (hnat_inj.mp (hn'.symm.trans hn))
      subst h1'; subst h2'
      exact hle

end ModelRealsAndCH

/-! ### 2. Internal Second-Order Arithmetic and Projective Hierarchy in `M` -/

section InternalProjective

/-- First-order arithmetic formula language over `(ω, ∈, x₀, ..., x_{k-1})`: bounded quantifiers
range strictly over `ω.toZFSet` (representing arithmetic in `ℕ` with real predicates `n ∈ x_i`). -/
inductive ArithFormula (k : ℕ) : ℕ → Type
  /-- Atomic equality of natural-number variables `i = j`. -/
  | eqNat {m : ℕ} (i j : Fin m) : ArithFormula k m
  /-- Atomic order of natural-number variables `i < j` (i.e. `i ∈ j` in `ω`). -/
  | ltNat {m : ℕ} (i j : Fin m) : ArithFormula k m
  /-- Atomic addition graph `i + j = l` on `ℕ`. -/
  | addNat {m : ℕ} (i j l : Fin m) : ArithFormula k m
  /-- Atomic multiplication graph `i * j = l` on `ℕ`. -/
  | mulNat {m : ℕ} (i j l : Fin m) : ArithFormula k m
  /-- Atomic real membership `v_i ∈ x_r` for a real variable `r : Fin k`. -/
  | memReal {m : ℕ} (i : Fin m) (r : Fin k) : ArithFormula k m
  /-- Falsum. -/
  | falsum {m : ℕ} : ArithFormula k m
  /-- Implication. -/
  | imp {m : ℕ} (φ ψ : ArithFormula k m) : ArithFormula k m
  /-- Existential quantifier over `ℕ`. -/
  | exNat {m : ℕ} (φ : ArithFormula k (m + 1)) : ArithFormula k m

/-- Truth evaluation of an `ArithFormula k m` on a tuple of reals `x : Fin k → ZFSet.{u}`
and natural-number assignment `ν : Fin m → ℕ`. Notice this evaluation depends solely on the
sets `x i ∩ ω`, making arithmetical truth completely absolute between all transitive models
containing `x`. -/
@[expose] def ArithFormula.Realize {k : ℕ} :
    ∀ {m : ℕ}, ArithFormula k m → (Fin k → ZFSet.{u}) → (Fin m → ℕ) → Prop
  | _, .eqNat i j, _, ν => ν i = ν j
  | _, .ltNat i j, _, ν => ν i < ν j
  | _, .addNat i j l, _, ν => ν i + ν j = ν l
  | _, .mulNat i j l, _, ν => ν i * ν j = ν l
  | _, .memReal i r, x, ν => ((ν i : ℕ) : Ordinal.{u}).toZFSet ∈ x r
  | _, .falsum, _, _ => False
  | _, .imp φ ψ, x, ν => φ.Realize x ν → ψ.Realize x ν
  | _, .exNat φ, x, ν => ∃ n : ℕ, φ.Realize x (Fin.cons n ν)

/-- Reindex the real parameter variables of an `ArithFormula` along `ρ : Fin k → Fin k'`. -/
@[expose] def ArithFormula.relabelReal {k k' : ℕ} (ρ : Fin k → Fin k') :
    ∀ {m : ℕ}, ArithFormula k m → ArithFormula k' m
  | _, .eqNat i j => .eqNat i j
  | _, .ltNat i j => .ltNat i j
  | _, .addNat i j l => .addNat i j l
  | _, .mulNat i j l => .mulNat i j l
  | _, .memReal i r => .memReal i (ρ r)
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (φ.relabelReal ρ) (ψ.relabelReal ρ)
  | _, .exNat φ => .exNat (φ.relabelReal ρ)

theorem ArithFormula.realize_relabelReal {k k' : ℕ} (ρ : Fin k → Fin k') :
    ∀ {m : ℕ} (φ : ArithFormula k m) (x : Fin k' → ZFSet.{u}) (ν : Fin m → ℕ),
      (φ.relabelReal ρ).Realize x ν ↔ φ.Realize (x ∘ ρ) ν
  | _, .eqNat _ _, _, _ => Iff.rfl
  | _, .ltNat _ _, _, _ => Iff.rfl
  | _, .addNat _ _ _, _, _ => Iff.rfl
  | _, .mulNat _ _ _, _, _ => Iff.rfl
  | _, .memReal _ _, _, _ => Iff.rfl
  | _, .falsum, _, _ => Iff.rfl
  | _, .imp φ ψ, x, ν => by
    simp only [ArithFormula.relabelReal, ArithFormula.Realize]
    rw [ArithFormula.realize_relabelReal ρ φ x ν, ArithFormula.realize_relabelReal ρ ψ x ν]
  | _, .exNat φ, x, ν => by
    simp only [ArithFormula.relabelReal, ArithFormula.Realize]
    exact exists_congr fun n ↦ ArithFormula.realize_relabelReal ρ φ x (Fin.cons n ν)

private def ArithFormula.toNat {k : ℕ} : ∀ {m : ℕ}, ArithFormula k m → ℕ
  | _, .eqNat i j => Nat.pair 0 (Nat.pair i j)
  | _, .ltNat i j => Nat.pair 1 (Nat.pair i j)
  | _, .addNat i j l => Nat.pair 2 (Nat.pair i (Nat.pair j l))
  | _, .mulNat i j l => Nat.pair 3 (Nat.pair i (Nat.pair j l))
  | _, .memReal i r => Nat.pair 4 (Nat.pair i r)
  | _, .falsum => Nat.pair 5 0
  | _, .imp φ ψ => Nat.pair 6 (Nat.pair φ.toNat ψ.toNat)
  | _, .exNat φ => Nat.pair 7 φ.toNat

private theorem ArithFormula.toNat_injective {k m : ℕ} :
    Function.Injective (@ArithFormula.toNat k m) := by
  intro φ ψ h
  induction φ with
  | eqNat i j =>
    cases ψ <;> simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, hi, hj⟩
    rw [Fin.ext hi, Fin.ext hj]
  | ltNat i j =>
    cases ψ <;> simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, hi, hj⟩
    rw [Fin.ext hi, Fin.ext hj]
  | addNat i j l =>
    cases ψ <;> simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, hi, hj, hl⟩
    rw [Fin.ext hi, Fin.ext hj, Fin.ext hl]
  | mulNat i j l =>
    cases ψ <;> simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, hi, hj, hl⟩
    rw [Fin.ext hi, Fin.ext hj, Fin.ext hl]
  | memReal i r =>
    cases ψ <;> simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, hi, hr⟩
    rw [Fin.ext hi, Fin.ext hr]
  | falsum =>
    cases ψ <;> simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h <;> try omega
    rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h
      rcases h with ⟨_, h₁, h₂⟩
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h; omega
  | exNat φ ih =>
    cases ψ with
    | exNat ψ =>
      simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h
      rw [ih h.2]
    | _ => simp only [ArithFormula.toNat, Nat.pair_eq_pair] at h; omega

instance ArithFormula.instCountable (k m : ℕ) : Countable (ArithFormula k m) :=
  ArithFormula.toNat_injective.countable

/-- Recursive evaluation of a **lightface $\Sigma^1_n$ formula** on a `k`-tuple of reals in a
transitive class `M`:
- `n = 0`: an `ArithFormula k 0` evaluated at `x`;
- `n + 1`: existential quantifier `∃ y` over `IsModelReal M y` of the negation of a
  lightface $\Sigma^1_n$ formula on `(y, x)`. -/
def IsModelLightfaceSigma1Rel (M : ZFClass.{u}) :
    ∀ (_n : ℕ) (k : ℕ), ((Fin k → ZFSet.{u}) → Prop) → Prop
  | 0, k, R =>
    ∃ φ : ArithFormula k 0, ∀ x : Fin k → ZFSet.{u}, (∀ i, IsModelReal M (x i)) →
      (R x ↔ φ.Realize x Fin.elim0)
  | n + 1, k, R =>
    ∃ Q : (Fin (k + 1) → ZFSet.{u}) → Prop,
      IsModelLightfaceSigma1Rel M n (k + 1) Q ∧
      ∀ x : Fin k → ZFSet.{u}, (∀ i, IsModelReal M (x i)) →
        (R x ↔ ∃ y : ZFSet.{u}, IsModelReal M y ∧ ¬ Q (Fin.cons y x))

/-- Weakening a lightface $\Sigma^1_n$ relation along a real-variable reindexing
`ρ : Fin k → Fin k'`. -/
theorem IsModelLightfaceSigma1Rel.comp {M : ZFClass.{u}} :
    ∀ {n k k' : ℕ} (ρ : Fin k → Fin k') {R : (Fin k → ZFSet.{u}) → Prop},
      IsModelLightfaceSigma1Rel M n k R →
      IsModelLightfaceSigma1Rel M n k' (fun x ↦ R (x ∘ ρ))
  | 0, k, k', ρ, R, ⟨φ, hφ⟩ => by
    refine ⟨φ.relabelReal ρ, fun x hx ↦ ?_⟩
    rw [ArithFormula.realize_relabelReal]
    exact hφ (x ∘ ρ) fun i ↦ hx (ρ i)
  | n + 1, k, k', ρ, R, ⟨Q, hQ, hR⟩ => by
    let ρ' : Fin (k + 1) → Fin (k' + 1) := Fin.cons 0 (Fin.succ ∘ ρ)
    have hQ' : IsModelLightfaceSigma1Rel M n (k' + 1) (fun z ↦ Q (z ∘ ρ')) :=
      IsModelLightfaceSigma1Rel.comp ρ' hQ
    refine ⟨fun z ↦ Q (z ∘ ρ'), hQ', fun x hx ↦ ?_⟩
    dsimp only
    rw [hR (x ∘ ρ) fun i ↦ hx (ρ i)]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    have hcomp : Fin.cons y x ∘ ρ' = Fin.cons y (x ∘ ρ) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hcomp]

private theorem isModelLightfaceSigma1Rel_false_and_true {M : ZFClass.{u}}
    (hreal : ∃ y : ZFSet.{u}, IsModelReal M y) :
    ∀ (n k : ℕ),
      IsModelLightfaceSigma1Rel M n k (fun _ ↦ False) ∧
      IsModelLightfaceSigma1Rel M n k (fun _ ↦ True)
  | 0, k =>
    ⟨⟨.falsum, fun _ _ ↦ Iff.rfl⟩, ⟨.imp .falsum .falsum, fun _ _ ↦ by simp [ArithFormula.Realize]⟩⟩
  | n + 1, k => by
    have ih := isModelLightfaceSigma1Rel_false_and_true hreal n (k + 1)
    refine ⟨⟨fun _ ↦ True, ih.2, fun _ _ ↦ by simp⟩, ⟨fun _ ↦ False, ih.1, fun _ _ ↦ ?_⟩⟩
    obtain ⟨y, hy⟩ := hreal
    exact ⟨fun _ ↦ ⟨y, hy, not_false⟩, fun _ ↦ trivial⟩

/-- Lightface $\Sigma^1_n$ subset of the reals of `M`: unary specialization of
`IsModelLightfaceSigma1Rel`. -/
def IsModelLightfaceSigma1 (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) : Prop :=
  A ⊆ {x | IsModelReal M x} ∧
  IsModelLightfaceSigma1Rel M n 1 (fun xs ↦ xs 0 ∈ A)

theorem isModelLightfaceSigma1_def (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) :
    IsModelLightfaceSigma1 M n A =
      (A ⊆ {x | IsModelReal M x} ∧
        IsModelLightfaceSigma1Rel M n 1 (fun xs ↦ xs 0 ∈ A)) := by
  unfold IsModelLightfaceSigma1; rfl

@[grind =]
theorem isModelLightfaceSigma1_iff {M : ZFClass.{u}} {n : ℕ} {A : Set ZFSet.{u}} :
    IsModelLightfaceSigma1 M n A ↔
      A ⊆ {x | IsModelReal M x} ∧
      IsModelLightfaceSigma1Rel M n 1 (fun xs ↦ xs 0 ∈ A) := Iff.rfl

/-- Lightface $\Pi^1_n$ subset of the reals of `M`: a subset `A` of the reals of `M` whose
relative complement `{x | IsModelReal M x} \ A` is lightface $\Sigma^1_n$ in `M`. -/
def IsModelLightfacePi1 (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) : Prop :=
  A ⊆ {x | IsModelReal M x} ∧
  IsModelLightfaceSigma1 M n ({x | IsModelReal M x} \ A)

theorem isModelLightfacePi1_def (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) :
    IsModelLightfacePi1 M n A =
      (A ⊆ {x | IsModelReal M x} ∧
        IsModelLightfaceSigma1 M n ({x | IsModelReal M x} \ A)) := by
  unfold IsModelLightfacePi1; rfl

@[grind =]
theorem isModelLightfacePi1_iff {M : ZFClass.{u}} {n : ℕ} {A : Set ZFSet.{u}} :
    IsModelLightfacePi1 M n A ↔
      A ⊆ {x | IsModelReal M x} ∧
      IsModelLightfaceSigma1 M n ({x | IsModelReal M x} \ A) := Iff.rfl

/-- Lightface $\Delta^1_n$ subset of the reals of `M`: both $\Sigma^1_n$ and $\Pi^1_n$. -/
def IsModelLightfaceDelta1 (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) : Prop :=
  IsModelLightfaceSigma1 M n A ∧ IsModelLightfacePi1 M n A

theorem isModelLightfaceDelta1_def (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) :
    IsModelLightfaceDelta1 M n A =
      (IsModelLightfaceSigma1 M n A ∧ IsModelLightfacePi1 M n A) := by
  unfold IsModelLightfaceDelta1; rfl

@[grind =]
theorem isModelLightfaceDelta1_iff {M : ZFClass.{u}} {n : ℕ} {A : Set ZFSet.{u}} :
    IsModelLightfaceDelta1 M n A ↔
      IsModelLightfaceSigma1 M n A ∧ IsModelLightfacePi1 M n A := Iff.rfl

/-- Real-parameterized $\Sigma^1_n(p)$ subset of the reals of `M`, for a fixed real `p` in `M`. -/
def IsModelRealParamSigma1 (M : ZFClass.{u}) (n : ℕ) (p : ZFSet.{u}) (A : Set ZFSet.{u}) : Prop :=
  IsModelReal M p ∧ A ⊆ {x | IsModelReal M x} ∧
  ∃ R : (Fin 2 → ZFSet.{u}) → Prop,
    IsModelLightfaceSigma1Rel M n 2 R ∧
    ∀ x : ZFSet.{u}, IsModelReal M x → (x ∈ A ↔ R ![x, p])

theorem isModelRealParamSigma1_def (M : ZFClass.{u}) (n : ℕ) (p : ZFSet.{u})
    (A : Set ZFSet.{u}) :
    IsModelRealParamSigma1 M n p A =
      (IsModelReal M p ∧ A ⊆ {x | IsModelReal M x} ∧
        ∃ R : (Fin 2 → ZFSet.{u}) → Prop,
          IsModelLightfaceSigma1Rel M n 2 R ∧
          ∀ x : ZFSet.{u}, IsModelReal M x → (x ∈ A ↔ R ![x, p])) := by
  unfold IsModelRealParamSigma1; rfl

@[grind =]
theorem isModelRealParamSigma1_iff {M : ZFClass.{u}} {n : ℕ} {p : ZFSet.{u}}
    {A : Set ZFSet.{u}} :
    IsModelRealParamSigma1 M n p A ↔
      IsModelReal M p ∧ A ⊆ {x | IsModelReal M x} ∧
      ∃ R : (Fin 2 → ZFSet.{u}) → Prop,
        IsModelLightfaceSigma1Rel M n 2 R ∧
        ∀ x : ZFSet.{u}, IsModelReal M x → (x ∈ A ↔ R ![x, p]) := Iff.rfl

/-- Real-parameterized $\Pi^1_n(p)$ subset of the reals of `M`. -/
def IsModelRealParamPi1 (M : ZFClass.{u}) (n : ℕ) (p : ZFSet.{u}) (A : Set ZFSet.{u}) : Prop :=
  IsModelReal M p ∧ A ⊆ {x | IsModelReal M x} ∧
  IsModelRealParamSigma1 M n p ({x | IsModelReal M x} \ A)

theorem isModelRealParamPi1_def (M : ZFClass.{u}) (n : ℕ) (p : ZFSet.{u}) (A : Set ZFSet.{u}) :
    IsModelRealParamPi1 M n p A =
      (IsModelReal M p ∧ A ⊆ {x | IsModelReal M x} ∧
        IsModelRealParamSigma1 M n p ({x | IsModelReal M x} \ A)) := by
  unfold IsModelRealParamPi1; rfl

@[grind =]
theorem isModelRealParamPi1_iff {M : ZFClass.{u}} {n : ℕ} {p : ZFSet.{u}} {A : Set ZFSet.{u}} :
    IsModelRealParamPi1 M n p A ↔
      IsModelReal M p ∧ A ⊆ {x | IsModelReal M x} ∧
      IsModelRealParamSigma1 M n p ({x | IsModelReal M x} \ A) := Iff.rfl

/-- Real-parameterized $\Delta^1_n(p)$ subset of the reals of `M`. -/
def IsModelRealParamDelta1 (M : ZFClass.{u}) (n : ℕ) (p : ZFSet.{u}) (A : Set ZFSet.{u}) : Prop :=
  IsModelRealParamSigma1 M n p A ∧ IsModelRealParamPi1 M n p A

theorem isModelRealParamDelta1_def (M : ZFClass.{u}) (n : ℕ) (p : ZFSet.{u})
    (A : Set ZFSet.{u}) :
    IsModelRealParamDelta1 M n p A =
      (IsModelRealParamSigma1 M n p A ∧ IsModelRealParamPi1 M n p A) := by
  unfold IsModelRealParamDelta1; rfl

@[grind =]
theorem isModelRealParamDelta1_iff {M : ZFClass.{u}} {n : ℕ} {p : ZFSet.{u}}
    {A : Set ZFSet.{u}} :
    IsModelRealParamDelta1 M n p A ↔
      IsModelRealParamSigma1 M n p A ∧ IsModelRealParamPi1 M n p A := Iff.rfl

/-- Boldface $\boldsymbol{\Sigma}^1_n$ subset of the reals of `M`: $\Sigma^1_n(p)$ for some real
parameter `p` in `M`. -/
def IsModelBoldfaceSigma1 (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) : Prop :=
  ∃ p : ZFSet.{u}, IsModelRealParamSigma1 M n p A

theorem isModelBoldfaceSigma1_def (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) :
    IsModelBoldfaceSigma1 M n A = ∃ p : ZFSet.{u}, IsModelRealParamSigma1 M n p A := by
  unfold IsModelBoldfaceSigma1; rfl

@[grind =]
theorem isModelBoldfaceSigma1_iff {M : ZFClass.{u}} {n : ℕ} {A : Set ZFSet.{u}} :
    IsModelBoldfaceSigma1 M n A ↔ ∃ p : ZFSet.{u}, IsModelRealParamSigma1 M n p A := Iff.rfl

/-- Boldface $\boldsymbol{\Pi}^1_n$ subset of the reals of `M`. -/
def IsModelBoldfacePi1 (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) : Prop :=
  A ⊆ {x | IsModelReal M x} ∧ IsModelBoldfaceSigma1 M n ({x | IsModelReal M x} \ A)

theorem isModelBoldfacePi1_def (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) :
    IsModelBoldfacePi1 M n A =
      (A ⊆ {x | IsModelReal M x} ∧ IsModelBoldfaceSigma1 M n ({x | IsModelReal M x} \ A)) := by
  unfold IsModelBoldfacePi1; rfl

@[grind =]
theorem isModelBoldfacePi1_iff {M : ZFClass.{u}} {n : ℕ} {A : Set ZFSet.{u}} :
    IsModelBoldfacePi1 M n A ↔
      A ⊆ {x | IsModelReal M x} ∧ IsModelBoldfaceSigma1 M n ({x | IsModelReal M x} \ A) := Iff.rfl

/-- Boldface $\boldsymbol{\Delta}^1_n$ subset of the reals of `M`. -/
def IsModelBoldfaceDelta1 (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) : Prop :=
  IsModelBoldfaceSigma1 M n A ∧ IsModelBoldfacePi1 M n A

theorem isModelBoldfaceDelta1_def (M : ZFClass.{u}) (n : ℕ) (A : Set ZFSet.{u}) :
    IsModelBoldfaceDelta1 M n A =
      (IsModelBoldfaceSigma1 M n A ∧ IsModelBoldfacePi1 M n A) := by
  unfold IsModelBoldfaceDelta1; rfl

@[grind =]
theorem isModelBoldfaceDelta1_iff {M : ZFClass.{u}} {n : ℕ} {A : Set ZFSet.{u}} :
    IsModelBoldfaceDelta1 M n A ↔
      IsModelBoldfaceSigma1 M n A ∧ IsModelBoldfacePi1 M n A := Iff.rfl

/-- Ordinal-parameterized $\Sigma^1_n(\alpha_0)$ subset of the reals of `M`, for a coded
countable ordinal $\alpha_0 < (\omega_1)^M$: `α₀` admits at least one code in `M`,
`A ⊆ {x | IsModelReal M x}`, and there exists a *single* binary lightface $\Sigma^1_n$ relation
`R` in `M` such that for *every* code `r` of `α₀` in `M` and every real `x` in `M`,
`x ∈ A ↔ R ![x, r]`. -/
def IsModelOrdParamSigma1 (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u})
    (A : Set ZFSet.{u}) : Prop :=
  (∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) ∧
  A ⊆ {x | IsModelReal M x} ∧
  ∃ R : (Fin 2 → ZFSet.{u}) → Prop,
    IsModelLightfaceSigma1Rel M n 2 R ∧
    ∀ r : ZFSet.{u}, IsModelOrdCode M α₀ r →
      ∀ x : ZFSet.{u}, IsModelReal M x → (x ∈ A ↔ R ![x, r])

theorem isModelOrdParamSigma1_def (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u})
    (A : Set ZFSet.{u}) :
    IsModelOrdParamSigma1 M n α₀ A =
      ((∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) ∧
        A ⊆ {x | IsModelReal M x} ∧
        ∃ R : (Fin 2 → ZFSet.{u}) → Prop,
          IsModelLightfaceSigma1Rel M n 2 R ∧
          ∀ r : ZFSet.{u}, IsModelOrdCode M α₀ r →
            ∀ x : ZFSet.{u}, IsModelReal M x → (x ∈ A ↔ R ![x, r])) := by
  unfold IsModelOrdParamSigma1; rfl

@[grind =]
theorem isModelOrdParamSigma1_iff {M : ZFClass.{u}} {n : ℕ} {α₀ : Ordinal.{u}}
    {A : Set ZFSet.{u}} :
    IsModelOrdParamSigma1 M n α₀ A ↔
      (∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) ∧
      A ⊆ {x | IsModelReal M x} ∧
      ∃ R : (Fin 2 → ZFSet.{u}) → Prop,
        IsModelLightfaceSigma1Rel M n 2 R ∧
        ∀ r : ZFSet.{u}, IsModelOrdCode M α₀ r →
          ∀ x : ZFSet.{u}, IsModelReal M x → (x ∈ A ↔ R ![x, r]) := Iff.rfl

/-- Ordinal-parameterized $\Pi^1_n(\alpha_0)$ subset of the reals of `M`: a subset `A` of the
reals of `M` whose relative complement `{x | IsModelReal M x} \ A` is
$\Sigma^1_n(\alpha_0)$ in `M`. -/
def IsModelOrdParamPi1 (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u})
    (A : Set ZFSet.{u}) : Prop :=
  (∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) ∧
  A ⊆ {x | IsModelReal M x} ∧
  IsModelOrdParamSigma1 M n α₀ ({x | IsModelReal M x} \ A)

theorem isModelOrdParamPi1_def (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u})
    (A : Set ZFSet.{u}) :
    IsModelOrdParamPi1 M n α₀ A =
      ((∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) ∧
        A ⊆ {x | IsModelReal M x} ∧
        IsModelOrdParamSigma1 M n α₀ ({x | IsModelReal M x} \ A)) := by
  unfold IsModelOrdParamPi1; rfl

@[grind =]
theorem isModelOrdParamPi1_iff {M : ZFClass.{u}} {n : ℕ} {α₀ : Ordinal.{u}}
    {A : Set ZFSet.{u}} :
    IsModelOrdParamPi1 M n α₀ A ↔
      (∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) ∧
      A ⊆ {x | IsModelReal M x} ∧
      IsModelOrdParamSigma1 M n α₀ ({x | IsModelReal M x} \ A) := Iff.rfl

/-- Ordinal-parameterized $\Delta^1_n(\alpha_0)$ subset of the reals of `M`: both
$\Sigma^1_n(\alpha_0)$ and $\Pi^1_n(\alpha_0)$ in `M`, i.e., code-invariantly $\Delta^1_n(r)$
across every real code `r` of $\alpha_0 < (\omega_1)^M$ via a single pair of binary lightface
$\Sigma^1_n$ relations. -/
def IsModelOrdParamDelta1 (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u})
    (A : Set ZFSet.{u}) : Prop :=
  IsModelOrdParamSigma1 M n α₀ A ∧ IsModelOrdParamPi1 M n α₀ A

theorem isModelOrdParamDelta1_def (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u})
    (A : Set ZFSet.{u}) :
    IsModelOrdParamDelta1 M n α₀ A =
      (IsModelOrdParamSigma1 M n α₀ A ∧ IsModelOrdParamPi1 M n α₀ A) := by
  unfold IsModelOrdParamDelta1; rfl

@[grind =]
theorem isModelOrdParamDelta1_iff {M : ZFClass.{u}} {n : ℕ} {α₀ : Ordinal.{u}}
    {A : Set ZFSet.{u}} :
    IsModelOrdParamDelta1 M n α₀ A ↔
      IsModelOrdParamSigma1 M n α₀ A ∧ IsModelOrdParamPi1 M n α₀ A := Iff.rfl

theorem IsModelOrdParamSigma1.isModelRealParamSigma1 {M : ZFClass.{u}} {n : ℕ}
    {α₀ : Ordinal.{u}} {r : ZFSet.{u}} {A : Set ZFSet.{u}}
    (hA : IsModelOrdParamSigma1 M n α₀ A) (hr : IsModelOrdCode M α₀ r) :
    IsModelRealParamSigma1 M n r A :=
  let ⟨_, hsub, R, hR, hiff⟩ := hA
  ⟨hr.isModelReal, hsub, R, hR, fun x hx ↦ hiff r hr x hx⟩

theorem IsModelOrdParamPi1.isModelRealParamPi1 {M : ZFClass.{u}} {n : ℕ}
    {α₀ : Ordinal.{u}} {r : ZFSet.{u}} {A : Set ZFSet.{u}}
    (hA : IsModelOrdParamPi1 M n α₀ A) (hr : IsModelOrdCode M α₀ r) :
    IsModelRealParamPi1 M n r A :=
  ⟨hr.isModelReal, hA.2.1, hA.2.2.isModelRealParamSigma1 hr⟩

theorem IsModelOrdParamDelta1.isModelRealParamDelta1 {M : ZFClass.{u}} {n : ℕ}
    {α₀ : Ordinal.{u}} {r : ZFSet.{u}} {A : Set ZFSet.{u}}
    (hA : IsModelOrdParamDelta1 M n α₀ A) (hr : IsModelOrdCode M α₀ r) :
    IsModelRealParamDelta1 M n r A :=
  ⟨hA.1.isModelRealParamSigma1 hr, hA.2.isModelRealParamPi1 hr⟩

theorem IsModelOrdParamDelta1.isModelBoldfaceDelta1 {M : ZFClass.{u}} {n : ℕ}
    {α₀ : Ordinal.{u}} {A : Set ZFSet.{u}} (hA : IsModelOrdParamDelta1 M n α₀ A) :
    IsModelBoldfaceDelta1 M n A := by
  obtain ⟨⟨r, hr⟩, hsub, _⟩ := hA.1
  have hd := hA.isModelRealParamDelta1 hr
  exact ⟨⟨r, hd.1⟩, hsub, ⟨r, hd.2.2.2⟩⟩

theorem IsModelLightfaceSigma1.isModelOrdParamSigma1 {M : ZFClass.{u}} {n : ℕ}
    {α₀ : Ordinal.{u}} {A : Set ZFSet.{u}} (hA : IsModelLightfaceSigma1 M n A)
    (hcode : ∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) :
    IsModelOrdParamSigma1 M n α₀ A := by
  refine ⟨hcode, hA.1, fun xs ↦ xs 0 ∈ A, ?_, fun _ _ _ _ ↦ Iff.rfl⟩
  simpa [Function.comp] using IsModelLightfaceSigma1Rel.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) hA.2

theorem IsModelLightfacePi1.isModelOrdParamPi1 {M : ZFClass.{u}} {n : ℕ}
    {α₀ : Ordinal.{u}} {A : Set ZFSet.{u}} (hA : IsModelLightfacePi1 M n A)
    (hcode : ∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) :
    IsModelOrdParamPi1 M n α₀ A :=
  ⟨hcode, hA.1, hA.2.isModelOrdParamSigma1 hcode⟩

theorem IsModelLightfaceDelta1.isModelOrdParamDelta1 {M : ZFClass.{u}} {n : ℕ}
    {α₀ : Ordinal.{u}} {A : Set ZFSet.{u}} (hA : IsModelLightfaceDelta1 M n A)
    (hcode : ∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) :
    IsModelOrdParamDelta1 M n α₀ A :=
  ⟨hA.1.isModelOrdParamSigma1 hcode, hA.2.isModelOrdParamPi1 hcode⟩

/-- Positive non-vacuity witness: `∅` is $\Delta^1_n(\alpha_0)$ in `M` whenever `α₀` has a code
in `M`. -/
theorem isModelOrdParamDelta1_empty {M : ZFClass.{u}} (n : ℕ) {α₀ : Ordinal.{u}}
    (hcode : ∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) :
    IsModelOrdParamDelta1 M n α₀ ∅ := by
  have hreal : ∃ y : ZFSet.{u}, IsModelReal M y :=
    let ⟨r, hr⟩ := hcode; ⟨r, hr.isModelReal⟩
  have hft := isModelLightfaceSigma1Rel_false_and_true hreal n 2
  refine ⟨⟨hcode, Set.empty_subset _, fun _ ↦ False, hft.1, fun _ _ _ _ ↦ by simp⟩,
    hcode, Set.empty_subset _, hcode, fun _ h ↦ h.1, fun _ ↦ True, hft.2,
    fun _ _ x hx ↦ ?_⟩
  simp [hx]

/-- Non-collapse sharpness witness: in `Set.univ`, boldface $\boldsymbol{\Delta}^1_0$ strictly
contains $\Delta^1_0(0)$ (every real singleton `{p}` is $\boldsymbol{\Delta}^1_0$, whereas only
countably many sets are $\Delta^1_0(0)$). -/
theorem exists_isModelBoldfaceDelta1_not_isModelOrdParamDelta1_univ :
    ∃ A : Set ZFSet.{u},
      IsModelBoldfaceDelta1 (Set.univ : ZFClass.{u}) 0 A ∧
      ¬ IsModelOrdParamDelta1 (Set.univ : ZFClass.{u}) 0 0 A := by
  let φeq : ArithFormula 2 0 :=
    .imp (.exNat (.imp (.imp (.memReal 0 0) (.memReal 0 1))
      (.imp (.imp (.memReal 0 1) (.memReal 0 0)) .falsum))) .falsum
  have hφeq : ∀ x p : ZFSet.{u}, IsModelReal Set.univ x → IsModelReal Set.univ p →
      (x = p ↔ φeq.Realize ![x, p] Fin.elim0) := by
    intro x p hx hp
    have hform : φeq.Realize ![x, p] Fin.elim0 ↔
        ∀ n : ℕ, ((n : Ordinal.{u}).toZFSet ∈ x ↔ (n : Ordinal.{u}).toZFSet ∈ p) := by
      simp only [φeq, ArithFormula.Realize, Fin.cons_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · intro h n
        by_contra hne
        exact h ⟨n, fun h1 h2 ↦ hne ⟨h1, h2⟩⟩
      · intro hall ⟨n, hn⟩
        exact hn (fun hx' ↦ (hall n).mp hx') (fun hp' ↦ (hall n).mpr hp')
    rw [hform]
    constructor
    · rintro rfl n; exact Iff.rfl
    · intro hall
      ext z
      constructor
      · intro hz
        obtain ⟨n, rfl⟩ := mem_omega0_toZFSet_iff.mp (hx.2 hz)
        exact (hall n).mp hz
      · intro hz
        obtain ⟨n, rfl⟩ := mem_omega0_toZFSet_iff.mp (hp.2 hz)
        exact (hall n).mpr hz
  have hsingleton : ∀ p : ZFSet.{u}, IsModelReal Set.univ p →
      IsModelBoldfaceDelta1 (Set.univ : ZFClass.{u}) 0 {p} := by
    intro p hp
    have hsub : ({p} : Set ZFSet.{u}) ⊆ {x | IsModelReal Set.univ x} := by
      rintro x rfl; exact hp
    refine ⟨⟨p, hp, hsub, fun xs ↦ φeq.Realize xs Fin.elim0, ⟨φeq, fun _ _ ↦ Iff.rfl⟩,
      fun x hx ↦ ?_⟩, hsub, p, hp, Set.sdiff_subset,
      fun xs ↦ (φeq.imp .falsum).Realize xs Fin.elim0,
      ⟨φeq.imp .falsum, fun _ _ ↦ Iff.rfl⟩, fun x hx ↦ ?_⟩
    · simpa [Set.mem_singleton_iff] using hφeq x p hx hp
    · simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, ArithFormula.Realize]
      exact ⟨fun ⟨_, hne⟩ ↦ fun h ↦ hne ((hφeq x p hx hp).mpr h),
        fun h ↦ ⟨hx, fun heq ↦ h ((hφeq x p hx hp).mp heq)⟩⟩
  let realOfSet (s : Set ℕ) : ZFSet.{u} :=
    Ordinal.omega0.toZFSet.sep fun z ↦ ∃ n ∈ s, z = (n : Ordinal.{u}).toZFSet
  have hrealOfSet_mem : ∀ (s : Set ℕ) (n : ℕ),
      (n : Ordinal.{u}).toZFSet ∈ realOfSet s ↔ n ∈ s := by
    intro s n
    simp only [realOfSet, ZFSet.mem_sep]
    constructor
    · rintro ⟨_, m, hm, heq⟩
      obtain rfl : n = m := Nat.cast_injective (Ordinal.toZFSet_injective heq)
      exact hm
    · intro hn
      exact ⟨mem_omega0_toZFSet_iff.mpr ⟨n, rfl⟩, n, hn, rfl⟩
  have hrealOfSet_inj : Function.Injective realOfSet := by
    intro s₁ s₂ heq
    ext n
    rw [← hrealOfSet_mem s₁ n, ← hrealOfSet_mem s₂ n, heq]
  have hrealOfSet_real : ∀ s : Set ℕ, IsModelReal Set.univ (realOfSet s) := fun s ↦
    ⟨Set.mem_univ _, ZFSet.sep_subset⟩
  by_contra hAll
  push Not at hAll
  have hpick : ∀ s : Set ℕ, ∃ φ : ArithFormula 2 0,
      ∀ x : ZFSet.{u}, IsModelReal Set.univ x →
        (x = realOfSet s ↔ φ.Realize ![x, ∅] Fin.elim0) := by
    intro s
    have hs := hAll {realOfSet s} (hsingleton _ (hrealOfSet_real s))
    obtain ⟨_, _, R, ⟨φ, hφ⟩, hiff⟩ := hs.1
    refine ⟨φ, fun x hx ↦ ?_⟩
    have h0 := hiff ∅ isModelOrdCode_zero_empty_univ x hx
    have hφ' := hφ ![x, ∅] fun i ↦ by
      fin_cases i
      · exact hx
      · exact isModelOrdCode_zero_empty_univ.isModelReal
    simpa [Set.mem_singleton_iff, hφ'] using h0
  choose F hF using hpick
  have hFinj : Function.Injective F := by
    intro s₁ s₂ heq
    apply hrealOfSet_inj
    have h1 := (hF s₁ (realOfSet s₁) (hrealOfSet_real s₁)).mp rfl
    rw [heq] at h1
    exact (hF s₂ (realOfSet s₁) (hrealOfSet_real s₁)).mpr h1
  have hcnt : Countable (Set ℕ) := hFinj.countable
  have hlt : (ℵ₀ : Cardinal.{0}) < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor (ℵ₀ : Cardinal.{0})
  exact hlt.not_ge Cardinal.mk_le_aleph0

/-- **Internal boldface $\boldsymbol{\Sigma}^1_n$-separation property in `M`**:
every pair of disjoint $\boldsymbol{\Sigma}^1_n$ subsets of $\mathcal{P}^M(\omega)$ is separated
by a $\boldsymbol{\Delta}^1_n$ subset of $\mathcal{P}^M(\omega)$ in `M`. -/
def SatisfiesModelBoldfaceSigma1Sep (M : ZFClass.{u}) (n : ℕ) : Prop :=
  ∀ A₁ A₂ : Set ZFSet.{u},
    IsModelBoldfaceSigma1 M n A₁ → IsModelBoldfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
    ∃ C : Set ZFSet.{u}, IsModelBoldfaceDelta1 M n C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C

theorem satisfiesModelBoldfaceSigma1Sep_def (M : ZFClass.{u}) (n : ℕ) :
    SatisfiesModelBoldfaceSigma1Sep M n =
      ∀ A₁ A₂ : Set ZFSet.{u},
        IsModelBoldfaceSigma1 M n A₁ → IsModelBoldfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
        ∃ C : Set ZFSet.{u},
          IsModelBoldfaceDelta1 M n C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C := by
  unfold SatisfiesModelBoldfaceSigma1Sep; rfl

@[grind =]
theorem satisfiesModelBoldfaceSigma1Sep_iff {M : ZFClass.{u}} {n : ℕ} :
    SatisfiesModelBoldfaceSigma1Sep M n ↔
      ∀ A₁ A₂ : Set ZFSet.{u},
        IsModelBoldfaceSigma1 M n A₁ → IsModelBoldfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
        ∃ C : Set ZFSet.{u},
          IsModelBoldfaceDelta1 M n C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C := Iff.rfl

/-- **Internal lightface $\Sigma^1_n$-separation property in `M`**:
every pair of disjoint lightface $\Sigma^1_n$ subsets of $\mathcal{P}^M(\omega)$ is separated by
a lightface $\Delta^1_n$ subset of $\mathcal{P}^M(\omega)$ in `M`. -/
def SatisfiesModelLightfaceSigma1Sep (M : ZFClass.{u}) (n : ℕ) : Prop :=
  ∀ A₁ A₂ : Set ZFSet.{u},
    IsModelLightfaceSigma1 M n A₁ → IsModelLightfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
    ∃ C : Set ZFSet.{u}, IsModelLightfaceDelta1 M n C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C

theorem satisfiesModelLightfaceSigma1Sep_def (M : ZFClass.{u}) (n : ℕ) :
    SatisfiesModelLightfaceSigma1Sep M n =
      ∀ A₁ A₂ : Set ZFSet.{u},
        IsModelLightfaceSigma1 M n A₁ → IsModelLightfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
        ∃ C : Set ZFSet.{u},
          IsModelLightfaceDelta1 M n C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C := by
  unfold SatisfiesModelLightfaceSigma1Sep; rfl

@[grind =]
theorem satisfiesModelLightfaceSigma1Sep_iff {M : ZFClass.{u}} {n : ℕ} :
    SatisfiesModelLightfaceSigma1Sep M n ↔
      ∀ A₁ A₂ : Set ZFSet.{u},
        IsModelLightfaceSigma1 M n A₁ → IsModelLightfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
        ∃ C : Set ZFSet.{u},
          IsModelLightfaceDelta1 M n C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C := Iff.rfl

/-- **Internal ordinal-parameterized lightface $\Sigma^1_n$-separation in `M`**:
every pair of disjoint lightface $\Sigma^1_n$ subsets of $\mathcal{P}^M(\omega)$ is separated by
a code-invariant $\Delta^1_n(\alpha_0)$ subset of $\mathcal{P}^M(\omega)$ in `M`. -/
def SatisfiesModelOrdParamSigma1Sep (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u}) : Prop :=
  ∀ A₁ A₂ : Set ZFSet.{u},
    IsModelLightfaceSigma1 M n A₁ → IsModelLightfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
    ∃ C : Set ZFSet.{u},
      IsModelOrdParamDelta1 M n α₀ C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C

theorem satisfiesModelOrdParamSigma1Sep_def (M : ZFClass.{u}) (n : ℕ) (α₀ : Ordinal.{u}) :
    SatisfiesModelOrdParamSigma1Sep M n α₀ =
      ∀ A₁ A₂ : Set ZFSet.{u},
        IsModelLightfaceSigma1 M n A₁ → IsModelLightfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
        ∃ C : Set ZFSet.{u},
          IsModelOrdParamDelta1 M n α₀ C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C := by
  unfold SatisfiesModelOrdParamSigma1Sep; rfl

@[grind =]
theorem satisfiesModelOrdParamSigma1Sep_iff {M : ZFClass.{u}} {n : ℕ} {α₀ : Ordinal.{u}} :
    SatisfiesModelOrdParamSigma1Sep M n α₀ ↔
      ∀ A₁ A₂ : Set ZFSet.{u},
        IsModelLightfaceSigma1 M n A₁ → IsModelLightfaceSigma1 M n A₂ → Disjoint A₁ A₂ →
        ∃ C : Set ZFSet.{u},
          IsModelOrdParamDelta1 M n α₀ C ∧ A₁ ⊆ C ∧ A₂ ⊆ {x | IsModelReal M x} \ C := Iff.rfl

/-- Lightface $\Sigma^1_n$-separation implies ordinal-parameterized separation at any coded
countable ordinal $\alpha_0 < (\omega_1)^M$. -/
theorem SatisfiesModelLightfaceSigma1Sep.satisfiesModelOrdParamSigma1Sep
    {M : ZFClass.{u}} {n : ℕ} {α₀ : Ordinal.{u}}
    (hsep : SatisfiesModelLightfaceSigma1Sep M n)
    (hcode : ∃ r : ZFSet.{u}, IsModelOrdCode M α₀ r) :
    SatisfiesModelOrdParamSigma1Sep M n α₀ := by
  intro A₁ A₂ h₁ h₂ hdisj
  obtain ⟨C, hC, hA₁, hA₂⟩ := hsep A₁ A₂ h₁ h₂ hdisj
  exact ⟨C, hC.isModelOrdParamDelta1 hcode, hA₁, hA₂⟩

end InternalProjective

/-! ### 3. Internal $S$-Proper Forcing and Internal Suslin Trees -/

section InternalSProperAndSuslin

/-- **Internal $S$-proper forcing inside `M`**: for `S ⊆ (ω₁)^M` (`S ∈ M`), a forcing poset
`(pSet, leSet, one) ∈ M` is *$S$-proper* inside `M` if for every transitive set `H ∈ M`
containing `pSet, leSet, one` and `(ω₁)^M`, there exists an internal club `C ∈ M` of
`M`-countable subsets of `H` such that for every `X ∈ C` whose intersection with `(ω₁)^M`
belongs to `S` (i.e., `X ∩ (ω₁)^M ∈ S`) and every `p ∈ X ∩ pSet`, there is an `(X, P)`-generic
extension `q ≤ p`. -/
def IsModelSProper (M : ZFClass.{u}) (S pSet leSet one : ZFSet.{u}) : Prop :=
  ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
  S ∈ M ∧ S ⊆ M.modelOmegaOne.toZFSet ∧
  ∀ H ∈ M, H.IsTransitive → pSet ∈ H → leSet ∈ H → one ∈ H →
    M.modelOmegaOne.toZFSet ∈ H →
    ∃ C ∈ M,
      (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
      (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
      (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
        (∀ m n : ℕ, m ≤ n → ∀ X Y,
          ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
          ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
        H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
          ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C) ∧
      ∀ X ∈ C, (X ∩ M.modelOmegaOne.toZFSet) ∈ S → ∀ p ∈ X, p ∈ pSet →
        ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
          ∀ D ∈ X, ZFClass.IsModelDenseSubset pSet leSet D →
            ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
              ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet

theorem isModelSProper_def (M : ZFClass.{u}) (S pSet leSet one : ZFSet.{u}) :
    IsModelSProper M S pSet leSet one =
      (ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        S ∈ M ∧ S ⊆ M.modelOmegaOne.toZFSet ∧
        ∀ H ∈ M, H.IsTransitive → pSet ∈ H → leSet ∈ H → one ∈ H →
          M.modelOmegaOne.toZFSet ∈ H →
          ∃ C ∈ M,
            (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
            (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
            (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
              (∀ m n : ℕ, m ≤ n → ∀ X Y,
                ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
                ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
              H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
                ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C) ∧
            ∀ X ∈ C, (X ∩ M.modelOmegaOne.toZFSet) ∈ S → ∀ p ∈ X, p ∈ pSet →
              ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
                ∀ D ∈ X, ZFClass.IsModelDenseSubset pSet leSet D →
                  ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                    ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet,
                      ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet) := by
  unfold IsModelSProper; rfl

@[grind =]
theorem isModelSProper_iff {M : ZFClass.{u}} {S pSet leSet one : ZFSet.{u}} :
    IsModelSProper M S pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        S ∈ M ∧ S ⊆ M.modelOmegaOne.toZFSet ∧
        ∀ H ∈ M, H.IsTransitive → pSet ∈ H → leSet ∈ H → one ∈ H →
          M.modelOmegaOne.toZFSet ∈ H →
          ∃ C ∈ M,
            (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
            (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
            (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
              (∀ m n : ℕ, m ≤ n → ∀ X Y,
                ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
                ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
              H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
                ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C) ∧
            ∀ X ∈ C, (X ∩ M.modelOmegaOne.toZFSet) ∈ S → ∀ p ∈ X, p ∈ pSet →
              ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
                ∀ D ∈ X, ZFClass.IsModelDenseSubset pSet leSet D →
                  ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                    ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet,
                      ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet := Iff.rfl

/-- Every internally proper forcing poset in `M` is automatically `S`-proper for every
`S ∈ M` with `S ⊆ (ω₁)^M`. -/
theorem isModelSProper_of_isModelProper {M : ZFClass.{u}} {S pSet leSet one : ZFSet.{u}}
    (hProp : M.IsModelProper pSet leSet one) (hSM : S ∈ M) (hSsub : S ⊆ M.modelOmegaOne.toZFSet) :
    IsModelSProper M S pSet leSet one := by
  obtain ⟨hP, hpM, hleM, honeM, hProper⟩ := ZFClass.isModelProper_iff.mp hProp
  refine ⟨hP, hpM, hleM, honeM, hSM, hSsub, fun H hHM hHtr hpH hleH honeH _ ↦ ?_⟩
  obtain ⟨C, hCM, hCsub, hCcof, hCcl, hCgen⟩ := hProper H hHM hHtr hpH hleH honeH
  exact ⟨C, hCM, hCsub, hCcof, hCcl, fun X hXC _ p hpX hpp ↦ hCgen X hXC p hpX hpp⟩

/-- Monotonicity of `IsModelSProper`: if `S₁ ⊆ S₂` and `P` is `S₂`-proper, then `P` is
`S₁`-proper. -/
theorem IsModelSProper.mono {M : ZFClass.{u}} {S₁ S₂ pSet leSet one : ZFSet.{u}}
    (h : IsModelSProper M S₂ pSet leSet one) (hS₁M : S₁ ∈ M) (hsub : S₁ ⊆ S₂) :
    IsModelSProper M S₁ pSet leSet one := by
  obtain ⟨hP, hpM, hleM, honeM, _, hS₂sub, hSProper⟩ := h
  refine ⟨hP, hpM, hleM, honeM, hS₁M, hsub.trans hS₂sub,
    fun H hHM hHtr hpH hleH honeH hω1H ↦ ?_⟩
  obtain ⟨C, hCM, hCsub, hCcof, hCcl, hCgen⟩ := hSProper H hHM hHtr hpH hleH honeH hω1H
  exact ⟨C, hCM, hCsub, hCcof, hCcl,
    fun X hXC hXS₁ p hpX hpp ↦ hCgen X hXC (hsub hXS₁) p hpX hpp⟩

/-- Positive non-vacuity witness: over `Set.univ`, every countable forcing poset is `S`-proper
for every subset `S ⊆ (ω₁)^V`. -/
theorem isModelSProper_univ_of_isModelCountable {S pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hcnt : ZFClass.IsModelCountable (Set.univ : ZFClass.{u}) pSet)
    (hSsub : S ⊆ (ZFClass.modelOmegaOne (Set.univ : ZFClass.{u})).toZFSet) :
    IsModelSProper (Set.univ : ZFClass.{u}) S pSet leSet one :=
  isModelSProper_of_isModelProper
    (ZFClass.isModelProper_univ_of_isModelCountable hP hcnt) trivial hSsub

/-- **Internal Suslin tree in `M`**: a set-theoretic tree `(T, R) ∈ M` (partial order with
strict predecessor sets internally well-ordered in `M`) that is `M`-uncountable and has all its
`M`-chains and `M`-antichains `M`-countable. -/
def IsModelSuslinTree (M : ZFClass.{u}) (T R : ZFSet.{u}) : Prop :=
  T ∈ M ∧ R ∈ M ∧
  R ⊆ T.prod T ∧
  (∀ x ∈ T, ZFSet.pair x x ∈ R) ∧
  (∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
    ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R) ∧
  (∀ t ∈ T, ∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x t ∈ R → ZFSet.pair y t ∈ R →
    ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) ∧
  (∀ t ∈ T, ∀ S ∈ M, S ⊆ T → (∀ x ∈ S, x ≠ t ∧ ZFSet.pair x t ∈ R) →
    (∃ x, x ∈ S) → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → ZFSet.pair y m ∉ R) ∧
  ¬ M.IsModelCountable T ∧
  (∀ C ∈ M, C ⊆ T →
    (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) → M.IsModelCountable C) ∧
  (∀ A ∈ M, A ⊆ T →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) → M.IsModelCountable A)

theorem isModelSuslinTree_def (M : ZFClass.{u}) (T R : ZFSet.{u}) :
    IsModelSuslinTree M T R =
      (T ∈ M ∧ R ∈ M ∧
        R ⊆ T.prod T ∧
        (∀ x ∈ T, ZFSet.pair x x ∈ R) ∧
        (∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y) ∧
        (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
          ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R) ∧
        (∀ t ∈ T, ∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x t ∈ R → ZFSet.pair y t ∈ R →
          ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) ∧
        (∀ t ∈ T, ∀ S ∈ M, S ⊆ T → (∀ x ∈ S, x ≠ t ∧ ZFSet.pair x t ∈ R) →
          (∃ x, x ∈ S) → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → ZFSet.pair y m ∉ R) ∧
        ¬ M.IsModelCountable T ∧
        (∀ C ∈ M, C ⊆ T →
          (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) → M.IsModelCountable C) ∧
        (∀ A ∈ M, A ⊆ T →
          (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) → M.IsModelCountable A)) := by
  unfold IsModelSuslinTree; rfl

@[grind =]
theorem isModelSuslinTree_iff {M : ZFClass.{u}} {T R : ZFSet.{u}} :
    IsModelSuslinTree M T R ↔
      T ∈ M ∧ R ∈ M ∧
      R ⊆ T.prod T ∧
      (∀ x ∈ T, ZFSet.pair x x ∈ R) ∧
      (∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R) ∧
      (∀ t ∈ T, ∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x t ∈ R → ZFSet.pair y t ∈ R →
        ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) ∧
      (∀ t ∈ T, ∀ S ∈ M, S ⊆ T → (∀ x ∈ S, x ≠ t ∧ ZFSet.pair x t ∈ R) →
        (∃ x, x ∈ S) → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → ZFSet.pair y m ∉ R) ∧
      ¬ M.IsModelCountable T ∧
      (∀ C ∈ M, C ⊆ T →
        (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) → M.IsModelCountable C) ∧
      (∀ A ∈ M, A ⊆ T →
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) → M.IsModelCountable A) := Iff.rfl

/-- `M.SatisfiesModelSuslinHypothesis` is equivalent to the non-existence of any internal Suslin
tree `(T, R)` in `M`. -/
theorem satisfiesModelSuslinHypothesis_iff_not_exists_isModelSuslinTree (M : ZFClass.{u}) :
    M.SatisfiesModelSuslinHypothesis ↔ ¬ ∃ T R : ZFSet.{u}, IsModelSuslinTree M T R := by
  rw [ZFClass.satisfiesModelSuslinHypothesis_iff]
  constructor
  · rintro hSH ⟨T, R, hTM, hRM, hsub, hrefl, hanti, htrans, hlin, hwf, hunc, hch, han⟩
    rcases hSH T R hTM hRM hsub hrefl hanti htrans hlin hwf hunc with
      ⟨C, hCM, hCT, hCch, hCunc⟩ | ⟨A, hAM, hAT, hAan, hAunc⟩
    · exact hCunc (hch C hCM hCT hCch)
    · exact hAunc (han A hAM hAT hAan)
  · intro hNo T R hTM hRM hsub hrefl hanti htrans hlin hwf hunc
    by_contra hNot
    push Not at hNot
    exact hNo ⟨T, R, hTM, hRM, hsub, hrefl, hanti, htrans, hlin, hwf, hunc,
      hNot.1, hNot.2⟩

end InternalSProperAndSuslin

end PaperLib.SetTheory.IteratedProperForcing
