/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Analytic.Germ
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import PaperLib.Analysis.Analytic.GermRing
import TauCeti.Analysis.Analytic.ConstantOrder.Basic
import TauCeti.Analysis.Analytic.Submanifold.Dimension
import TauCeti.Analysis.Analytic.Submanifold.Transport

/-!
# Complex Analytic Subspaces, Dimension, Singular Locus, and Reduced Germs

This module develops foundational definitions and basic properties for complex analytic geometry
on open subsets $\mathcal{U} \subseteq \mathbb{C}^m$ (`EuclideanSpace ℂ (Fin m)`), using the
integral-domain instance on scalar analytic germs from `PaperLib.Analysis.Analytic.GermRing`,
proved under standard Lean axioms.

## Main definitions

- `PaperLib.ComplexAnalytic.IsClosedComplexAnalyticIn`: closed complex analytic subsets of an open
  set $\mathcal{U} \subseteq \mathbb{C}^m$.
- `PaperLib.ComplexAnalytic.zeroLocus`: the zero locus $V_{\mathcal{U}}(f)$ of
  $f : \mathbb{C}^m \to \mathbb{C}$ in $\mathcal{U}$.
- `PaperLib.ComplexAnalytic.IsAnalyticallyIrreducibleIn`,
  `PaperLib.ComplexAnalytic.IsAnalyticIrreducibleComponentOf`: analytic irreducibility and
  irreducible components in $\mathcal{U}$.
- `PaperLib.ComplexAnalytic.complexAnalyticDim`,
  `PaperLib.ComplexAnalytic.analyticSingularLocus`: complex analytic dimension in
  $\mathrm{WithBot}\,\mathbb{N}$ and geometric singular locus via `TauCeti.IsAnalyticSubmanifold`.
- `PaperLib.ComplexAnalytic.IsNowhereLocallyConstantOn`,
  `PaperLib.ComplexAnalytic.criticalZeroLocus`, `PaperLib.ComplexAnalytic.IsReducedAnalyticOn`:
  nowhere locally constant holomorphic functions, coordinate-free critical zero locus via
  `fderiv`, and radical principal germ ideals.
- `PaperLib.ComplexAnalytic.coordZero`, `PaperLib.ComplexAnalytic.coordZeroSq`: coordinate
  benchmarks $z \mapsto z_0$ and $z \mapsto z_0^2$ on $\mathbb{C}^{n+1}$.

## Main results

- `PaperLib.ComplexAnalytic.IsClosedComplexAnalyticIn.inter`,
  `PaperLib.ComplexAnalytic.IsClosedComplexAnalyticIn.union`,
  `PaperLib.ComplexAnalytic.isClosedComplexAnalyticIn_zeroLocus`: closure under finite
  intersections, finite unions, and holomorphic zero loci.
- `PaperLib.ComplexAnalytic.complexAnalyticDim_le`,
  `PaperLib.ComplexAnalytic.complexAnalyticDim_of_isAnalyticSubmanifold`,
  `PaperLib.ComplexAnalytic.analyticSingularLocus_eq_empty_of_isAnalyticSubmanifold`: dimension
  bounds and submanifold computations.
- `PaperLib.ComplexAnalytic.isNowhereLocallyConstantOn_iff_analyticGerms`: germ characterization
  of nowhere locally constant functions.
- `PaperLib.ComplexAnalytic.isAnalyticallyIrreducibleIn_self`,
  `PaperLib.ComplexAnalytic.complexAnalyticDim_eq`: analytic identity irreducibility and
  dimension of nonempty preconnected open sets.
- `PaperLib.ComplexAnalytic.isReducedAnalyticOn_coordZero`,
  `PaperLib.ComplexAnalytic.not_isReducedAnalyticOn_coordZeroSq`,
  `PaperLib.ComplexAnalytic.complexAnalyticDim_zeroLocus_coordZero`: coordinate hyperplane and
  double-hyperplane benchmarks.

## References

- R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, AMS Chelsea
  Publishing, 2009, DOI:10.1090/chel/368.
- H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Grundlehren der mathematischen
  Wissenschaften 265, Springer, 1984, DOI:10.1007/978-3-642-69582-7.
- A. Dimca, *Singularities and Topology of Hypersurfaces*, Universitext, Springer, 1992,
  DOI:10.1007/978-1-4612-4404-2.
- J. Milnor, *Singular Points of Complex Hypersurfaces*, Annals of Mathematics Studies 61,
  Princeton University Press, 1969, DOI:10.1515/9781400881819.
-/
public section

open Filter Metric Set Topology

local notation "Eℂ[" m "]" => EuclideanSpace ℂ (Fin m)

namespace PaperLib.ComplexAnalytic

/-! ### 1. Complex analytic subsets, zero loci, and irreducibility -/

section SubsetsAndIrreducibility

variable {m : ℕ}

/-- $Y \subseteq \mathcal{U} \subseteq \mathbb{C}^m$ is *closed complex analytic in
$\mathcal{U}$* if $Y \subseteq \mathcal{U}$, $Y$ is relatively closed in $\mathcal{U}$, and around
every $x \in \mathcal{U}$, $Y$ is locally cut out by finitely many functions holomorphic at $x$. -/
def IsClosedComplexAnalyticIn (U Y : Set Eℂ[m]) : Prop :=
  Y ⊆ U ∧ IsClosed ((↑) ⁻¹' Y : Set U) ∧ ∀ x ∈ U, ∃ (k : ℕ) (g : Fin k → Eℂ[m] → ℂ),
    (∀ i, AnalyticAt ℂ (g i) x) ∧ ∀ᶠ y in 𝓝 x, y ∈ Y ↔ ∀ i, g i y = 0

/-- Equivalence characterization of `IsClosedComplexAnalyticIn`. -/
@[grind =] theorem isClosedComplexAnalyticIn_iff {U Y : Set Eℂ[m]} :
    IsClosedComplexAnalyticIn U Y ↔ Y ⊆ U ∧ IsClosed ((↑) ⁻¹' Y : Set U) ∧
      ∀ x ∈ U, ∃ (k : ℕ) (g : Fin k → Eℂ[m] → ℂ),
        (∀ i, AnalyticAt ℂ (g i) x) ∧ ∀ᶠ y in 𝓝 x, y ∈ Y ↔ ∀ i, g i y = 0 := Iff.rfl

/-- Every closed complex analytic subset of $\mathcal{U}$ is contained in $\mathcal{U}$. -/
theorem IsClosedComplexAnalyticIn.subset {U Y : Set Eℂ[m]}
    (hY : IsClosedComplexAnalyticIn U Y) : Y ⊆ U := hY.1

/-- Every closed complex analytic subset of $\mathcal{U}$ is relatively closed in $\mathcal{U}$. -/
theorem IsClosedComplexAnalyticIn.isClosed_preimage {U Y : Set Eℂ[m]}
    (hY : IsClosedComplexAnalyticIn U Y) : IsClosed ((↑) ⁻¹' Y : Set U) := hY.2.1

/-- The empty set is closed complex analytic in every $\mathcal{U} \subseteq \mathbb{C}^m$. -/
@[simp] theorem isClosedComplexAnalyticIn_empty (U : Set Eℂ[m]) :
    IsClosedComplexAnalyticIn U ∅ := ⟨empty_subset U, isClosed_empty, fun _ _ ↦
  ⟨1, fun _ _ ↦ 1, fun _ ↦ analyticAt_const, .of_forall fun _ ↦ by simp⟩⟩

/-- Every open $\mathcal{U} \subseteq \mathbb{C}^m$ is closed complex analytic in itself. -/
theorem isClosedComplexAnalyticIn_self {U : Set Eℂ[m]} (hU : IsOpen U) :
    IsClosedComplexAnalyticIn U U :=
  ⟨Subset.rfl, by simp, fun x hx ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0,
    Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦ hy⟩⟩⟩

/-- Closed complex analytic subsets of $\mathcal{U}$ are closed under binary intersection. -/
theorem IsClosedComplexAnalyticIn.inter {U Y₁ Y₂ : Set Eℂ[m]}
    (h₁ : IsClosedComplexAnalyticIn U Y₁) (h₂ : IsClosedComplexAnalyticIn U Y₂) :
    IsClosedComplexAnalyticIn U (Y₁ ∩ Y₂) := by
  refine ⟨inter_subset_left.trans h₁.1, h₁.2.1.inter h₂.2.1, fun x hx ↦ ?_⟩
  obtain ⟨k₁, g₁, hg₁, hev₁⟩ := h₁.2.2 x hx; obtain ⟨k₂, g₂, hg₂, hev₂⟩ := h₂.2.2 x hx
  let e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂) := finSumFinEquiv
  refine ⟨k₁ + k₂, fun k ↦ Sum.elim g₁ g₂ (e.symm k), fun k ↦ ?_, ?_⟩
  · cases h : e.symm k with | inl i => simpa [h] using hg₁ i | inr j => simpa [h] using hg₂ j
  · filter_upwards [hev₁, hev₂] with y hy₁ hy₂; rw [mem_inter_iff, hy₁, hy₂]
    refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun hk ↦ ⟨fun i ↦ by simpa using hk (e (.inl i)),
      fun j ↦ by simpa using hk (e (.inr j))⟩⟩
    cases h : e.symm k with | inl i => simpa [h] using h1 i | inr j => simpa [h] using h2 j

/-- Closed complex analytic subsets of $\mathcal{U}$ are closed under binary union. -/
theorem IsClosedComplexAnalyticIn.union {U Y₁ Y₂ : Set Eℂ[m]}
    (h₁ : IsClosedComplexAnalyticIn U Y₁) (h₂ : IsClosedComplexAnalyticIn U Y₂) :
    IsClosedComplexAnalyticIn U (Y₁ ∪ Y₂) := by
  refine ⟨union_subset h₁.1 h₂.1, h₁.2.1.union h₂.2.1, fun x hx ↦ ?_⟩
  obtain ⟨k₁, g₁, hg₁, hev₁⟩ := h₁.2.2 x hx; obtain ⟨k₂, g₂, hg₂, hev₂⟩ := h₂.2.2 x hx
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  refine ⟨k₁ * k₂, fun k y ↦ g₁ (e.symm k).1 y * g₂ (e.symm k).2 y,
    fun k ↦ (hg₁ (e.symm k).1).mul (hg₂ (e.symm k).2), ?_⟩
  filter_upwards [hev₁, hev₂] with y hy₁ hy₂; rw [mem_union, hy₁, hy₂]
  refine ⟨fun h k ↦ by rcases h with h | h <;> simp [h], fun hk ↦ ?_⟩
  by_cases h1 : ∀ i, g₁ i y = 0
  · exact Or.inl h1
  · push Not at h1; obtain ⟨i₀, hi₀⟩ := h1
    exact Or.inr fun j ↦ (mul_eq_zero.mp (by simpa using hk (e (i₀, j)))).resolve_left hi₀

/-- Restricting $Y$ to open $\mathcal{U}' \subseteq \mathcal{U}$ preserves closed analyticity. -/
theorem IsClosedComplexAnalyticIn.inter_of_isOpen_subset {U U' Y : Set Eℂ[m]}
    (hY : IsClosedComplexAnalyticIn U Y) (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsClosedComplexAnalyticIn U' (Y ∩ U') := by
  have hpre : ((↑) ⁻¹' (Y ∩ U') : Set U') = Set.inclusion hsub ⁻¹' ((↑) ⁻¹' Y : Set U) := by
    ext z; simp
  refine ⟨inter_subset_right, hpre ▸ hY.2.1.preimage (continuous_inclusion hsub), fun x hx ↦ ?_⟩
  obtain ⟨k, g, hg, hev⟩ := hY.2.2 x (hsub hx)
  exact ⟨k, g, hg, by filter_upwards [hev, hU'.mem_nhds hx] with y hy hyU'; simp [hyU', hy]⟩

/-- The *zero locus* $V_{\mathcal{U}}(f) = \{x \in \mathcal{U} : f(x) = 0\}$. -/
def zeroLocus (U : Set Eℂ[m]) (f : Eℂ[m] → ℂ) : Set Eℂ[m] := {x ∈ U | f x = 0}

/-- Membership characterization of `zeroLocus`. -/
@[simp, grind =] theorem mem_zeroLocus_iff {U : Set Eℂ[m]} {f : Eℂ[m] → ℂ} {x : Eℂ[m]} :
    x ∈ zeroLocus U f ↔ x ∈ U ∧ f x = 0 := Iff.rfl

/-- `zeroLocus U f` is contained in `U`. -/
theorem zeroLocus_subset (U : Set Eℂ[m]) (f : Eℂ[m] → ℂ) : zeroLocus U f ⊆ U :=
  sep_subset U _

/-- For open $\mathcal{U}$ and holomorphic $f$, $V_{\mathcal{U}}(f)$ is closed analytic in
$\mathcal{U}$. -/
theorem isClosedComplexAnalyticIn_zeroLocus {U : Set Eℂ[m]} {f : Eℂ[m] → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) : IsClosedComplexAnalyticIn U (zeroLocus U f) := by
  have hcont : Continuous (fun z : U ↦ f z.1) :=
    hf.continuousOn.comp_continuous continuous_subtype_val Subtype.prop
  have hpre : ((↑) ⁻¹' zeroLocus U f : Set U) = (fun z : U ↦ f z.1) ⁻¹' {0} := by ext z; simp [z.2]
  exact ⟨zeroLocus_subset U f, hpre ▸ isClosed_singleton.preimage hcont, fun x hx ↦
    ⟨1, fun _ ↦ f, fun _ ↦ hf x hx, by filter_upwards [hU.mem_nhds hx] with y hy; simp [hy]⟩⟩

/-- $C \subseteq \mathcal{U}$ is *analytically irreducible in $\mathcal{U}$*. -/
def IsAnalyticallyIrreducibleIn (U C : Set Eℂ[m]) : Prop :=
  IsClosedComplexAnalyticIn U C ∧ C.Nonempty ∧
    ∀ Z₁ Z₂, IsClosedComplexAnalyticIn U Z₁ → IsClosedComplexAnalyticIn U Z₂ →
      C ⊆ Z₁ ∪ Z₂ → C ⊆ Z₁ ∨ C ⊆ Z₂

/-- Equivalence characterization of `IsAnalyticallyIrreducibleIn`. -/
@[grind =] theorem isAnalyticallyIrreducibleIn_iff {U C : Set Eℂ[m]} :
    IsAnalyticallyIrreducibleIn U C ↔ IsClosedComplexAnalyticIn U C ∧ C.Nonempty ∧
      ∀ Z₁ Z₂, IsClosedComplexAnalyticIn U Z₁ → IsClosedComplexAnalyticIn U Z₂ →
        C ⊆ Z₁ ∪ Z₂ → C ⊆ Z₁ ∨ C ⊆ Z₂ := Iff.rfl

/-- An analytically irreducible subset in $\mathcal{U}$ is closed complex analytic in
$\mathcal{U}$. -/
theorem IsAnalyticallyIrreducibleIn.isClosedComplexAnalyticIn {U C : Set Eℂ[m]}
    (hC : IsAnalyticallyIrreducibleIn U C) : IsClosedComplexAnalyticIn U C := hC.1

/-- An analytically irreducible subset in $\mathcal{U}$ is nonempty. -/
theorem IsAnalyticallyIrreducibleIn.nonempty {U C : Set Eℂ[m]}
    (hC : IsAnalyticallyIrreducibleIn U C) : C.Nonempty := hC.2.1

/-- $C$ is an *analytic irreducible component* of $Y$ in $\mathcal{U}$. -/
def IsAnalyticIrreducibleComponentOf (U Y C : Set Eℂ[m]) : Prop :=
  IsAnalyticallyIrreducibleIn U C ∧ C ⊆ Y ∧
    ∀ C', IsAnalyticallyIrreducibleIn U C' → C ⊆ C' → C' ⊆ Y → C' = C

/-- Equivalence characterization of `IsAnalyticIrreducibleComponentOf`. -/
@[grind =] theorem isAnalyticIrreducibleComponentOf_iff {U Y C : Set Eℂ[m]} :
    IsAnalyticIrreducibleComponentOf U Y C ↔ IsAnalyticallyIrreducibleIn U C ∧ C ⊆ Y ∧
      ∀ C', IsAnalyticallyIrreducibleIn U C' → C ⊆ C' → C' ⊆ Y → C' = C := Iff.rfl

/-- Inheritance of analytic irreducible components along $C \subseteq Z \subseteq Y$. -/
theorem IsAnalyticIrreducibleComponentOf.of_subset {U Y Z C : Set Eℂ[m]}
    (hC : IsAnalyticIrreducibleComponentOf U Y C) (hCZ : C ⊆ Z) (hZY : Z ⊆ Y) :
    IsAnalyticIrreducibleComponentOf U Z C :=
  ⟨hC.1, hCZ, fun C' hC' hCC' hC'Z ↦ hC.2.2 C' hC' hCC' (hC'Z.trans hZY)⟩

/-- Any analytically irreducible $Y$ in $\mathcal{U}$ is an irreducible component of itself. -/
theorem IsAnalyticallyIrreducibleIn.isAnalyticIrreducibleComponentOf_self {U Y : Set Eℂ[m]}
    (hY : IsAnalyticallyIrreducibleIn U Y) : IsAnalyticIrreducibleComponentOf U Y Y :=
  ⟨hY, Subset.rfl, fun _ _ h₁ h₂ ↦ Subset.antisymm h₂ h₁⟩

/-- An analytically irreducible $Y$ in $\mathcal{U}$ is its own unique irreducible component. -/
theorem IsAnalyticallyIrreducibleIn.isAnalyticIrreducibleComponentOf_iff {U Y C : Set Eℂ[m]}
    (hY : IsAnalyticallyIrreducibleIn U Y) : IsAnalyticIrreducibleComponentOf U Y C ↔ C = Y :=
  ⟨fun hC ↦ (hC.2.2 Y hY hC.2.1 Subset.rfl).symm,
    fun h ↦ h ▸ hY.isAnalyticIrreducibleComponentOf_self⟩

end SubsetsAndIrreducibility

/-! ### 2. Complex analytic dimension and geometric singular locus -/

section DimensionAndSingularLocus

variable {m : ℕ}

/-- The *complex analytic dimension* $\dim_{\mathbb{C}}(Y) \in \mathrm{WithBot}\,\mathbb{N}$. -/
noncomputable def complexAnalyticDim (Y : Set Eℂ[m]) : WithBot ℕ := by
  classical
  exact if Y = ∅ then ⊥ else
    ((Finset.range (m + 1)).filter fun d ↦ d = 0 ∨ ∃ W : Set Eℂ[m], IsOpen W ∧
        (Y ∩ W).Nonempty ∧
        TauCeti.IsAnalyticSubmanifold d ((EuclideanSpace.equiv (Fin m) ℂ) '' (Y ∩ W))).sup
      fun d : ℕ ↦ (d : WithBot ℕ)

/-- Definitional formula for `complexAnalyticDim`. -/
theorem complexAnalyticDim_def (Y : Set Eℂ[m]) :
    complexAnalyticDim Y = (by
      classical
      exact if Y = ∅ then ⊥ else
        ((Finset.range (m + 1)).filter fun d ↦ d = 0 ∨ ∃ W : Set Eℂ[m], IsOpen W ∧
            (Y ∩ W).Nonempty ∧
            TauCeti.IsAnalyticSubmanifold d ((EuclideanSpace.equiv (Fin m) ℂ) '' (Y ∩ W))).sup
          fun d : ℕ ↦ (d : WithBot ℕ)) := by rfl

/-- The complex analytic dimension of the empty set is $\bot$. -/
@[simp] theorem complexAnalyticDim_empty : complexAnalyticDim (∅ : Set Eℂ[m]) = ⊥ := by
  classical
  simp [complexAnalyticDim_def]

/-- $\dim_{\mathbb{C}}(Y) = \bot$ if and only if $Y = \emptyset$. -/
@[simp, grind =] theorem complexAnalyticDim_eq_bot_iff {Y : Set Eℂ[m]} :
    complexAnalyticDim Y = ⊥ ↔ Y = ∅ := by
  classical
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ complexAnalyticDim_empty⟩
  rw [complexAnalyticDim_def] at h
  split_ifs at h
  have h0 : 0 ∈ (Finset.range (m + 1)).filter fun d ↦ d = 0 ∨ ∃ W : Set Eℂ[m], IsOpen W ∧
      (Y ∩ W).Nonempty ∧
      TauCeti.IsAnalyticSubmanifold d ((EuclideanSpace.equiv (Fin m) ℂ) '' (Y ∩ W)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  exact WithBot.coe_ne_bot (le_bot_iff.mp (h ▸ Finset.le_sup (f := fun d : ℕ ↦ (d : WithBot ℕ)) h0))

/-- For every subset $Y \subseteq \mathbb{C}^m$, $\dim_{\mathbb{C}}(Y) \le m$. -/
theorem complexAnalyticDim_le (Y : Set Eℂ[m]) :
    complexAnalyticDim Y ≤ (m : WithBot ℕ) := by
  classical
  rw [complexAnalyticDim_def]
  split_ifs
  · exact (bot_le : (⊥ : WithBot ℕ) ≤ _)
  · refine Finset.sup_le fun d hd ↦ ?_
    have hd_lt := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
    have hle : d ≤ m := by omega
    exact_mod_cast hle

/-- Every nonempty $Y \subseteq \mathbb{C}^m$ has a natural dimension $d \le m$. -/
theorem exists_nat_eq_complexAnalyticDim_of_nonempty {Y : Set Eℂ[m]} (hY : Y.Nonempty) :
    ∃ d : ℕ, d ≤ m ∧ complexAnalyticDim Y = d := by
  rcases hd : complexAnalyticDim Y with _ | d
  · exact False.elim (hY.ne_empty (complexAnalyticDim_eq_bot_iff.mp hd))
  · have hle := complexAnalyticDim_le Y; rw [hd] at hle
    exact ⟨d, WithBot.coe_le_coe.mp hle, rfl⟩

/-- A nonempty $d$-dimensional complex analytic submanifold $Y$ has $\dim_{\mathbb{C}}(Y) = d$. -/
theorem complexAnalyticDim_of_isAnalyticSubmanifold {Y : Set Eℂ[m]} {d : ℕ} (hY : Y.Nonempty)
    (hSub : TauCeti.IsAnalyticSubmanifold d ((EuclideanSpace.equiv (Fin m) ℂ) '' Y)) :
    complexAnalyticDim Y = d := by
  classical
  rw [complexAnalyticDim_def]
  split_ifs with hemp
  · exact False.elim (hY.ne_empty hemp)
  · refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) ?_
    · rcases (Finset.mem_filter.mp hk).2 with rfl | ⟨W, -, -, hSubW⟩
      · exact_mod_cast Nat.zero_le d
      · exact_mod_cast hSubW.dim_le_of_subset hSub (image_mono inter_subset_left)
    · exact Finset.le_sup (f := fun k : ℕ ↦ (k : WithBot ℕ))
        (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hSub.le),
            Or.inr ⟨univ, isOpen_univ, by simpa using hY, by simpa using hSub⟩⟩)

/-- Every singleton $\{x\} \subseteq \mathbb{C}^m$ has complex analytic dimension $0$. -/
@[simp] theorem complexAnalyticDim_singleton (x : Eℂ[m]) :
    complexAnalyticDim ({x} : Set Eℂ[m]) = (0 : ℕ) :=
  complexAnalyticDim_of_isAnalyticSubmanifold (singleton_nonempty x)
    (by rw [image_singleton]; exact TauCeti.isAnalyticSubmanifold_singleton _)

/-- The *geometric singular locus* $\Sigma Y \subseteq Y$. -/
def analyticSingularLocus (Y : Set Eℂ[m]) : Set Eℂ[m] :=
  {x ∈ Y | ¬ ∃ (d : ℕ) (W : Set Eℂ[m]), IsOpen W ∧ x ∈ W ∧
    TauCeti.IsAnalyticSubmanifold d ((EuclideanSpace.equiv (Fin m) ℂ) '' (Y ∩ W))}

/-- Membership characterization of `analyticSingularLocus`. -/
@[grind =] theorem mem_analyticSingularLocus_iff {Y : Set Eℂ[m]} {x : Eℂ[m]} :
    x ∈ analyticSingularLocus Y ↔ x ∈ Y ∧ ¬ ∃ (d : ℕ) (W : Set Eℂ[m]), IsOpen W ∧ x ∈ W ∧
      TauCeti.IsAnalyticSubmanifold d ((EuclideanSpace.equiv (Fin m) ℂ) '' (Y ∩ W)) := Iff.rfl

/-- The geometric singular locus $\Sigma Y$ is contained in $Y$. -/
theorem analyticSingularLocus_subset (Y : Set Eℂ[m]) : analyticSingularLocus Y ⊆ Y :=
  sep_subset Y _

/-- The geometric singular locus of the empty set is empty. -/
@[simp] theorem analyticSingularLocus_empty : analyticSingularLocus (∅ : Set Eℂ[m]) = ∅ := by
  ext x; simp [mem_analyticSingularLocus_iff]

/-- Every complex analytic submanifold has empty geometric singular locus. -/
theorem analyticSingularLocus_eq_empty_of_isAnalyticSubmanifold {Y : Set Eℂ[m]} {d : ℕ}
    (hSub : TauCeti.IsAnalyticSubmanifold d ((EuclideanSpace.equiv (Fin m) ℂ) '' Y)) :
    analyticSingularLocus Y = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦
    hx.2 ⟨d, univ, isOpen_univ, mem_univ x, by simpa using hSub⟩

end DimensionAndSingularLocus

/-! ### 3. Nowhere locally constant functions, critical zero locus, and reduced germs -/

section ReducedGerms

variable {m : ℕ}

/-- $f : \mathbb{C}^m \to \mathbb{C}$ is *nowhere locally constant on $\mathcal{U}$*. -/
def IsNowhereLocallyConstantOn (U : Set Eℂ[m]) (f : Eℂ[m] → ℂ) : Prop :=
  AnalyticOnNhd ℂ f U ∧ ∀ x ∈ U, ¬ (f =ᶠ[𝓝 x] fun _ ↦ f x)

/-- Equivalence characterization of `IsNowhereLocallyConstantOn`. -/
@[grind =] theorem isNowhereLocallyConstantOn_iff {U : Set Eℂ[m]} {f : Eℂ[m] → ℂ} :
    IsNowhereLocallyConstantOn U f ↔
      AnalyticOnNhd ℂ f U ∧ ∀ x ∈ U, ¬ (f =ᶠ[𝓝 x] fun _ ↦ f x) := Iff.rfl

/-- Germ characterization of `IsNowhereLocallyConstantOn` in $\mathcal{O}_{\mathbb{C}^m, x}$. -/
theorem isNowhereLocallyConstantOn_iff_analyticGerms {U : Set Eℂ[m]} {f : Eℂ[m] → ℂ} :
    IsNowhereLocallyConstantOn U f ↔ ∃ hf : AnalyticOnNhd ℂ f U, ∀ (x : Eℂ[m]) (hx : x ∈ U),
      TauCeti.analyticGerms.ofAnalyticAt (fun y ↦ f y - f x)
        ((hf x hx).sub analyticAt_const) ≠ 0 := by
  refine ⟨fun ⟨hf, hnc⟩ ↦ ⟨hf, fun x hx h0 ↦ hnc x hx ?_⟩,
    fun ⟨hf, hnc⟩ ↦ ⟨hf, fun x hx hev ↦ hnc x hx ?_⟩⟩
  · rw [← TauCeti.analyticGerms.ofAnalyticAt_zero (𝕜 := ℂ),
      TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff] at h0
    exact h0.mono fun _ hy ↦ sub_eq_zero.mp hy
  · rw [← TauCeti.analyticGerms.ofAnalyticAt_zero (𝕜 := ℂ),
      TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
    exact hev.mono fun _ hy ↦ sub_eq_zero.mpr hy

/-- The *critical zero locus*
$\Sigma_{\mathrm{crit}}(f) = \{x \in \mathcal{U} : f(x) = 0 \text{ and } Df(x) = 0\}$. -/
noncomputable def criticalZeroLocus (U : Set Eℂ[m]) (f : Eℂ[m] → ℂ) : Set Eℂ[m] :=
  {x ∈ U | f x = 0 ∧ fderiv ℂ f x = 0}

/-- Membership characterization of `criticalZeroLocus`. -/
@[grind =] theorem mem_criticalZeroLocus_iff {U : Set Eℂ[m]} {f : Eℂ[m] → ℂ} {x : Eℂ[m]} :
    x ∈ criticalZeroLocus U f ↔ x ∈ U ∧ f x = 0 ∧ fderiv ℂ f x = 0 := Iff.rfl

/-- `criticalZeroLocus U f` is contained in `zeroLocus U f`. -/
theorem criticalZeroLocus_subset_zeroLocus (U : Set Eℂ[m]) (f : Eℂ[m] → ℂ) :
    criticalZeroLocus U f ⊆ zeroLocus U f := fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- $f : \mathbb{C}^m \to \mathbb{C}$ is *reduced on $\mathcal{U}$*. -/
def IsReducedAnalyticOn (U : Set Eℂ[m]) (f : Eℂ[m] → ℂ) : Prop :=
  ∃ hf : AnalyticOnNhd ℂ f U, ∀ (x : Eℂ[m]) (hx : x ∈ U),
    (Ideal.span ({TauCeti.analyticGerms.ofAnalyticAt f (hf x hx)} :
      Set (TauCeti.analyticGerms ℂ x))).IsRadical

/-- Equivalence characterization of `IsReducedAnalyticOn`. -/
@[grind =] theorem isReducedAnalyticOn_iff {U : Set Eℂ[m]} {f : Eℂ[m] → ℂ} :
    IsReducedAnalyticOn U f ↔ ∃ hf : AnalyticOnNhd ℂ f U, ∀ (x : Eℂ[m]) (hx : x ∈ U),
      (Ideal.span ({TauCeti.analyticGerms.ofAnalyticAt f (hf x hx)} :
        Set (TauCeti.analyticGerms ℂ x))).IsRadical := Iff.rfl

end ReducedGerms

/-! ### 4. Analytic identity irreducibility and coordinate-germ benchmarks -/

section IrreducibilityAndCoordinateGerms

/-- **Analytic identity irreducibility**: every nonempty preconnected open subset
$\mathcal{U} \subseteq \mathbb{C}^m$ is analytically irreducible in itself. -/
theorem isAnalyticallyIrreducibleIn_self {m : ℕ} {U : Set Eℂ[m]}
    (hU : IsOpen U) (hUne : U.Nonempty) (hUconn : IsPreconnected U) :
    IsAnalyticallyIrreducibleIn U U := by
  refine ⟨isClosedComplexAnalyticIn_self hU, hUne, fun Z₁ Z₂ hZ₁ hZ₂ hcov ↦ ?_⟩
  rw [or_iff_not_imp_left]; intro hnot₁
  obtain ⟨x₀, hx₀U, hx₀Z₁⟩ := not_subset.mp hnot₁
  have hdiff_open : IsOpen (U \ Z₁) := by
    have heq : U \ Z₁ = Subtype.val '' (((↑) ⁻¹' Z₁ : Set U)ᶜ) := by
      ext y; exact ⟨fun ⟨hyU, hyZ₁⟩ ↦ ⟨⟨y, hyU⟩, hyZ₁, rfl⟩,
        fun ⟨⟨_, hzU⟩, hzZ₁, h⟩ ↦ h ▸ ⟨hzU, hzZ₁⟩⟩
    exact heq ▸ hU.isOpenMap_subtype_val _ hZ₁.2.1.isOpen_compl
  have hdiff_sub : U \ Z₁ ⊆ Z₂ := fun y ⟨hyU, hyZ₁⟩ ↦ (hcov hyU).resolve_left hyZ₁
  set W : Set Eℂ[m] := interior Z₂ ∩ U
  have hW_open : IsOpen W := isOpen_interior.inter hU
  have hx₀W : x₀ ∈ W := ⟨interior_maximal hdiff_sub hdiff_open ⟨hx₀U, hx₀Z₁⟩, hx₀U⟩
  suffices hUW : U ⊆ W from hUW.trans (inter_subset_left.trans interior_subset)
  refine hUconn.subset_of_closure_inter_subset hW_open ⟨x₀, hx₀U, hx₀W⟩ ?_
  rintro x ⟨hxcl, hxU⟩
  obtain ⟨k, g, hg, hev⟩ := hZ₂.2.2 x hxU
  have hall_an : ∀ᶠ y in 𝓝 x, ∀ i : Fin k, AnalyticAt ℂ (g i) y :=
    Filter.eventually_all.mpr fun i ↦ (hg i).eventually_analyticAt
  have hU_ev : ∀ᶠ y in 𝓝 x, y ∈ U := Filter.eventually_of_mem (hU.mem_nhds hxU) fun _ hy ↦ hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hU_ev.and (hall_an.and hev))
  set B := Metric.ball x r
  obtain ⟨y₀, hy₀B, hy₀W⟩ := mem_closure_iff.mp hxcl B isOpen_ball (mem_ball_self hr)
  have hg_zero_on_B : ∀ i : Fin k, EqOn (g i) 0 B := fun i ↦ by
    have hgi_B : AnalyticOnNhd ℂ (g i) B := fun z hz ↦ (hball z hz).2.1 i
    have hgi_y₀ : g i =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [(isOpen_ball.inter hW_open).mem_nhds ⟨hy₀B, hy₀W⟩] with z ⟨hzB, hzW⟩
      exact ((hball z hzB).2.2.mp (interior_subset hzW.1)) i
    exact hgi_B.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball x r).isPreconnected hy₀B hgi_y₀
  have hB_sub_Z₂ : B ⊆ Z₂ := fun z hzB ↦ (hball z hzB).2.2.mpr fun i ↦ hg_zero_on_B i hzB
  exact ⟨interior_maximal hB_sub_Z₂ isOpen_ball (mem_ball_self hr), hxU⟩

/-- Every nonempty preconnected open $\mathcal{U} \subseteq \mathbb{C}^m$ is an analytic
irreducible component of itself. -/
theorem isAnalyticIrreducibleComponentOf_self {m : ℕ} {U : Set Eℂ[m]}
    (hU : IsOpen U) (hUne : U.Nonempty) (hUconn : IsPreconnected U) :
    IsAnalyticIrreducibleComponentOf U U U :=
  (isAnalyticallyIrreducibleIn_self hU hUne hUconn).isAnalyticIrreducibleComponentOf_self

/-- Every nonempty open $\mathcal{U} \subseteq \mathbb{C}^m$ has complex analytic dimension $m$. -/
theorem complexAnalyticDim_eq {m : ℕ} {U : Set Eℂ[m]} (hU : IsOpen U)
    (hUne : U.Nonempty) : complexAnalyticDim U = (m : WithBot ℕ) :=
  let e := EuclideanSpace.equiv (Fin m) ℂ
  complexAnalyticDim_of_isAnalyticSubmanifold hUne
    ((e.toHomeomorph.isOpenMap U hU).isAnalyticSubmanifold (hUne.image e))

/-- The $0$-th complex coordinate projection $z \mapsto z_0$ on $\mathbb{C}^{n+1}$. -/
def coordZero (n : ℕ) (z : Eℂ[n + 1]) : ℂ := z 0

/-- Evaluation of `coordZero`. -/
@[simp, grind =] theorem coordZero_apply (n : ℕ) (z : Eℂ[n + 1]) : coordZero n z = z 0 := by rfl

private noncomputable def coordZeroCLM (n : ℕ) : Eℂ[n + 1] →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (0 : Fin (n + 1))).comp
    (EuclideanSpace.equiv (Fin (n + 1)) ℂ).toContinuousLinearMap

private lemma coordZero_eq_clm (n : ℕ) : coordZero n = ⇑(coordZeroCLM n) := rfl

/-- `coordZero n` is holomorphic everywhere on $\mathbb{C}^{n+1}$. -/
theorem analyticOnNhd_coordZero (n : ℕ) : AnalyticOnNhd ℂ (coordZero n) univ :=
  fun z _ ↦ (coordZeroCLM n).analyticAt z

/-- The squared $0$-th complex coordinate function $z \mapsto z_0^2$ on $\mathbb{C}^{n+1}$. -/
def coordZeroSq (n : ℕ) (z : Eℂ[n + 1]) : ℂ := (z 0) ^ 2

/-- Evaluation of `coordZeroSq`. -/
@[simp, grind =] theorem coordZeroSq_apply (n : ℕ) (z : Eℂ[n + 1]) :
    coordZeroSq n z = (z 0) ^ 2 := by rfl

/-- `coordZeroSq n` is holomorphic everywhere on $\mathbb{C}^{n+1}$. -/
theorem analyticOnNhd_coordZeroSq (n : ℕ) : AnalyticOnNhd ℂ (coordZeroSq n) univ := by
  have heq : coordZeroSq n = fun z ↦ coordZero n z ^ 2 := by ext z; rfl
  exact heq ▸ fun z _ ↦ ((coordZeroCLM n).analyticAt z).pow 2

/-- The coordinate projection $z \mapsto z_0$ is nowhere locally constant on $\mathbb{C}^{n+1}$. -/
theorem isNowhereLocallyConstantOn_coordZero (n : ℕ) :
    IsNowhereLocallyConstantOn univ (coordZero n) := by
  refine ⟨analyticOnNhd_coordZero n, fun x _ hev ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let δ : ℝ := r / 2; have hδ : 0 < δ := half_pos hr
  let y : Eℂ[n + 1] := x + (δ : ℂ) • EuclideanSpace.single 0 1
  have hy : y ∈ Metric.ball x r := by
    rw [mem_ball, dist_eq_norm, show ‖y - x‖ = r / 2 by simp [y, δ, norm_smul, abs_of_pos hr]]
    exact half_lt_self hr
  have heq : y 0 = x 0 := hball y hy
  rw [show y 0 = x 0 + (δ : ℂ) by simp [y], add_eq_left, Complex.ofReal_eq_zero] at heq
  exact hδ.ne' heq

/-- The critical zero locus $\Sigma_{\mathrm{crit}}(z_0)$ on $\mathbb{C}^{n+1}$ is empty. -/
@[simp] theorem criticalZeroLocus_coordZero (n : ℕ) : criticalZeroLocus univ (coordZero n) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hfderiv : fderiv ℂ (coordZero n) x = 0 := (mem_criticalZeroLocus_iff.mp hx).2.2
  have h1 : fderiv ℂ (coordZero n) x (EuclideanSpace.single 0 1) = 1 := by
    rw [coordZero_eq_clm, ContinuousLinearMap.fderiv]
    simp [coordZeroCLM]
  have h0 : fderiv ℂ (coordZero n) x (EuclideanSpace.single 0 1) = 0 := by
    rw [hfderiv]; simp
  exact one_ne_zero (h1.symm.trans h0)

/-- The coordinate hyperplane $V_{\mathbb{C}^{n+1}}(z_0)$ is an $n$-dimensional complex analytic
submanifold of $\mathbb{C}^{n+1}$. -/
theorem isAnalyticSubmanifold_zeroLocus_coordZero (n : ℕ) :
    TauCeti.IsAnalyticSubmanifold n
      ((EuclideanSpace.equiv (Fin (n + 1)) ℂ) '' zeroLocus univ (coordZero n)) := by
  let e := EuclideanSpace.equiv (Fin (n + 1)) ℂ
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 (Fin.last n)
  have himg : e '' zeroLocus univ (coordZero n) = (fun v : Fin (n + 1) → ℂ ↦ v ∘ σ) ⁻¹'
      {y : Fin (n + 1) → ℂ | ∀ i : Fin (n + 1), n ≤ i.val → y i = 0} := by
    ext v; rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    simp only [mem_preimage, mem_zeroLocus_iff, mem_univ, true_and, coordZero_apply,
      mem_ofPred_eq, Function.comp_apply]
    change v 0 = 0 ↔ ∀ i : Fin (n + 1), n ≤ i.val → v (σ i) = 0
    refine ⟨fun hv0 i hi ↦ ?_, fun hall ↦ by simpa [σ] using hall (Fin.last n) le_rfl⟩
    have hilast : i = Fin.last n := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) hi)
    subst hilast; simpa [σ] using hv0
  exact himg ▸ (TauCeti.isAnalyticSubmanifold_coordSubspace (Nat.le_succ n)).preimage_comp_equiv σ

/-- The geometric singular locus of the hyperplane $V_{\mathbb{C}^{n+1}}(z_0)$ is empty. -/
@[simp] theorem analyticSingularLocus_zeroLocus_coordZero (n : ℕ) :
    analyticSingularLocus (zeroLocus univ (coordZero n)) = ∅ :=
  analyticSingularLocus_eq_empty_of_isAnalyticSubmanifold
    (isAnalyticSubmanifold_zeroLocus_coordZero n)

/-- The coordinate hyperplane $V_{\mathbb{C}^{n+1}}(z_0)$ has complex analytic dimension $n$. -/
@[simp] theorem complexAnalyticDim_zeroLocus_coordZero (n : ℕ) :
    complexAnalyticDim (zeroLocus univ (coordZero n)) = (n : WithBot ℕ) :=
  complexAnalyticDim_of_isAnalyticSubmanifold ⟨0, by simp [coordZero]⟩
    (isAnalyticSubmanifold_zeroLocus_coordZero n)

/-- The coordinate projection $z \mapsto z_0$ is reduced at every point of $\mathbb{C}^{n+1}$. -/
theorem isReducedAnalyticOn_coordZero (n : ℕ) : IsReducedAnalyticOn univ (coordZero n) := by
  refine ⟨analyticOnNhd_coordZero n, fun x _ ↦ ?_⟩
  let hf_x : AnalyticAt ℂ (coordZero n) x := (coordZeroCLM n).analyticAt x
  let f_germ := TauCeti.analyticGerms.ofAnalyticAt (coordZero n) hf_x
  by_cases hx0 : coordZero n x = 0
  · let e₀ : Eℂ[n + 1] := EuclideanSpace.single 0 1
    let π : Eℂ[n + 1] →L[ℂ] Eℂ[n + 1] :=
      ContinuousLinearMap.id ℂ Eℂ[n + 1] - (coordZeroCLM n).smulRight e₀
    have hπ_apply (z : Eℂ[n + 1]) : π z = z - (z 0) • e₀ := rfl
    have hπ_zero (z : Eℂ[n + 1]) : (π z) 0 = 0 := by simp [hπ_apply, e₀, PiLp.sub_apply]
    have hπx : π x = x := by have hx0' : x 0 = 0 := hx0; simp [hπ_apply, hx0']
    let Φ := TauCeti.analyticGerms.pullback π (π.analyticAt x) hπx
    suffices hspan : Ideal.span ({f_germ} : Set (TauCeti.analyticGerms ℂ x)) = RingHom.ker Φ by
      rw [hspan]; exact (RingHom.ker_isPrime Φ).isRadical
    refine le_antisymm (Ideal.span_le.mpr ?_) fun φ hφ ↦ ?_
    · rw [singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      change TauCeti.analyticGerms.pullback π (π.analyticAt x) hπx
        (TauCeti.analyticGerms.ofAnalyticAt (coordZero n) hf_x) = 0
      rw [TauCeti.analyticGerms.pullback_ofAnalyticAt,
        ← TauCeti.analyticGerms.ofAnalyticAt_zero (𝕜 := ℂ),
        TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
      exact .of_forall fun z ↦ hπ_zero z
    · obtain ⟨h, hh, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
      rw [RingHom.mem_ker] at hφ
      change TauCeti.analyticGerms.pullback π (π.analyticAt x) hπx
        (TauCeti.analyticGerms.ofAnalyticAt h hh) = 0 at hφ
      rw [TauCeti.analyticGerms.pullback_ofAnalyticAt,
        ← TauCeti.analyticGerms.ofAnalyticAt_zero (𝕜 := ℂ),
        TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff] at hφ
      let Φ_in : Eℂ[n + 1] × ℂ →L[ℂ] Eℂ[n + 1] :=
        π.comp (ContinuousLinearMap.fst ℂ Eℂ[n + 1] ℂ) +
          (ContinuousLinearMap.snd ℂ Eℂ[n + 1] ℂ).smulRight e₀
      let Φ_out : Eℂ[n + 1] →L[ℂ] Eℂ[n + 1] × ℂ := π.prod (coordZeroCLM n)
      have hΦ_in_x : Φ_in (x, 0) = x := by simp [Φ_in, hπx]
      have hΦ_out_x : Φ_out x = (x, 0) := Prod.ext hπx hx0
      have h_id (z : Eℂ[n + 1]) : Φ_in (Φ_out z) = z := by
        change π (π z) + (z 0) • e₀ = z
        have hππ : π (π z) = π z := by rw [hπ_apply, hπ_zero, zero_smul, sub_zero]
        rw [hππ, hπ_apply, sub_add_cancel]
      have hG_an : AnalyticAt ℂ (h ∘ Φ_in) (x, 0) := hh.comp_of_eq (Φ_in.analyticAt (x, 0)) hΦ_in_x
      obtain ⟨H, hH, hGH⟩ := hG_an.exists_eventuallyEq_sub_smul
        (hφ.mono fun w hw ↦ by simpa [Φ_in] using hw)
      have hq_an : AnalyticAt ℂ (H ∘ Φ_out) x := hH.comp_of_eq (Φ_out.analyticAt x) hΦ_out_x
      have htend : Tendsto Φ_out (𝓝 x) (𝓝 (x, 0)) :=
        hΦ_out_x ▸ Φ_out.continuous.continuousAt.tendsto
      rw [Ideal.mem_span_singleton]
      refine ⟨TauCeti.analyticGerms.ofAnalyticAt (H ∘ Φ_out) hq_an, ?_⟩
      change TauCeti.analyticGerms.ofAnalyticAt h hh =
        TauCeti.analyticGerms.ofAnalyticAt (coordZero n) hf_x *
          TauCeti.analyticGerms.ofAnalyticAt (H ∘ Φ_out) hq_an
      rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
      refine TauCeti.analyticGerms.ofAnalyticAt_congr ?_
      filter_upwards [htend.eventually hGH] with z hz
      have hz' : h (Φ_in (Φ_out z)) = ((Φ_out z).2 - 0) • H (Φ_out z) := hz
      rwa [h_id z, sub_zero, smul_eq_mul] at hz'
  · refine fun φ ⟨_, _⟩ ↦ ?_
    have hinv_an : AnalyticAt ℂ (fun z ↦ (coordZero n z)⁻¹) x := hf_x.inv hx0
    have h1 : (1 : TauCeti.analyticGerms ℂ x) ∈
        Ideal.span ({f_germ} : Set (TauCeti.analyticGerms ℂ x)) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨TauCeti.analyticGerms.ofAnalyticAt (fun z ↦ (coordZero n z)⁻¹) hinv_an, ?_⟩
      rw [← TauCeti.analyticGerms.ofAnalyticAt_one (𝕜 := ℂ)]
      change TauCeti.analyticGerms.ofAnalyticAt 1 analyticAt_const =
        TauCeti.analyticGerms.ofAnalyticAt (coordZero n) hf_x *
          TauCeti.analyticGerms.ofAnalyticAt (fun z ↦ (coordZero n z)⁻¹) hinv_an
      rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
      exact (TauCeti.analyticGerms.ofAnalyticAt_congr
        ((hf_x.continuousAt.eventually_ne hx0).mono fun _ hz ↦ mul_inv_cancel₀ hz)).symm
    simpa using (Ideal.span ({f_germ} : Set (TauCeti.analyticGerms ℂ x))).mul_mem_left φ h1

/-- The squared coordinate function $z \mapsto z_0^2$ is nowhere locally constant on
$\mathbb{C}^{n+1}$. -/
theorem isNowhereLocallyConstantOn_coordZeroSq (n : ℕ) :
    IsNowhereLocallyConstantOn univ (coordZeroSq n) := by
  refine ⟨analyticOnNhd_coordZeroSq n, fun x _ hev ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let δ : ℝ := r / 2; have hδ : 0 < δ := half_pos hr
  let e₀ : Eℂ[n + 1] := EuclideanSpace.single 0 1
  have hy_pos : x + (δ : ℂ) • e₀ ∈ Metric.ball x r := by
    rw [mem_ball, dist_eq_norm, show ‖x + (δ : ℂ) • e₀ - x‖ = r / 2 by
      simp [e₀, δ, norm_smul, abs_of_pos hr]]
    exact half_lt_self hr
  have hy_neg : x - (δ : ℂ) • e₀ ∈ Metric.ball x r := by
    rw [mem_ball, dist_eq_norm, show ‖x - (δ : ℂ) • e₀ - x‖ = r / 2 by
      simp [e₀, δ, norm_smul, abs_of_pos hr]]
    exact half_lt_self hr
  have h1 : (x 0 + (δ : ℂ)) ^ 2 = (x 0) ^ 2 := by
    simpa [coordZeroSq, e₀] using hball (x + (δ : ℂ) • e₀) hy_pos
  have h2 : (x 0 - (δ : ℂ)) ^ 2 = (x 0) ^ 2 := by
    simpa [coordZeroSq, e₀] using hball (x - (δ : ℂ) • e₀) hy_neg
  have hsq : (2 : ℂ) * (δ : ℂ) ^ 2 = 0 := by linear_combination h1 + h2
  exact hδ.ne' (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hsq).resolve_left two_ne_zero)))

/-- The squared coordinate function $z \mapsto z_0^2$ is not reduced on $\mathbb{C}^{n+1}$. -/
theorem not_isReducedAnalyticOn_coordZeroSq (n : ℕ) : ¬ IsReducedAnalyticOn univ (coordZeroSq n) :=
  fun ⟨hf, hrad⟩ ↦ by
    let hf0 : AnalyticAt ℂ (coordZero n) 0 := (coordZeroCLM n).analyticAt 0
    let φ₀ := TauCeti.analyticGerms.ofAnalyticAt (coordZero n) hf0
    let g₀ := TauCeti.analyticGerms.ofAnalyticAt (coordZeroSq n) (hf 0 (mem_univ 0))
    have hsq_mem : φ₀ ^ 2 ∈ Ideal.span ({g₀} : Set (TauCeti.analyticGerms ℂ (0 : Eℂ[n + 1]))) := by
      have heq : φ₀ ^ 2 = g₀ := by
        change TauCeti.analyticGerms.ofAnalyticAt (coordZero n) hf0 ^ 2 = _
        rw [sq, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun z ↦ (sq (z 0)).symm)
      rw [heq]; exact Ideal.subset_span (mem_singleton g₀)
    obtain ⟨ψ, hψ⟩ := Ideal.mem_span_singleton.mp (hrad 0 (mem_univ 0) ⟨2, hsq_mem⟩)
    obtain ⟨q, hq, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    have hev : coordZero n =ᶠ[𝓝 (0 : Eℂ[n + 1])] fun z ↦ (z 0) ^ 2 * q z := by
      change TauCeti.analyticGerms.ofAnalyticAt (coordZero n) hf0 =
        TauCeti.analyticGerms.ofAnalyticAt (coordZeroSq n) (hf 0 (mem_univ 0)) *
          TauCeti.analyticGerms.ofAnalyticAt q hq at hψ
      exact TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp
        (hψ.trans (TauCeti.analyticGerms.ofAnalyticAt_mul _ _ _ _).symm)
    let ι₀ : ℂ →L[ℂ] Eℂ[n + 1] :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 1)
    have htend : Tendsto ι₀ (𝓝 0) (𝓝 (0 : Eℂ[n + 1])) :=
      map_zero ι₀ ▸ ι₀.continuous.continuousAt.tendsto
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (htend.eventually hev)
    have hqtend : Tendsto (fun t : ℂ ↦ t * q (ι₀ t)) (𝓝 0) (𝓝 0) := by
      simpa using continuousAt_id.tendsto.mul
        ((hq.comp_of_eq (ι₀.analyticAt 0) (map_zero ι₀)).continuousAt.tendsto)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hqtend 1 zero_lt_one
    let s : ℝ := min (r / 2) (δ / 2); have hs_pos : 0 < s := lt_min (half_pos hr) (half_pos hδ)
    have hs_r : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hs_δ : dist (s : ℂ) 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have heq_s : (s : ℂ) = (s : ℂ) ^ 2 * q (ι₀ (s : ℂ)) := by
      simpa [coordZero, ι₀] using hball (s : ℂ) hs_r
    have hmul_one : (s : ℂ) * q (ι₀ (s : ℂ)) = 1 :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne') (by linear_combination -heq_s)
    have hlt1 := hδ_lt hs_δ; rw [hmul_one, dist_zero_right, norm_one] at hlt1
    exact lt_irrefl 1 hlt1

end IrreducibilityAndCoordinateGerms

end PaperLib.ComplexAnalytic
