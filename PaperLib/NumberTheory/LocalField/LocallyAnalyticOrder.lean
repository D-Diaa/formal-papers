/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.ResidueDiscAnalytic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Restricted
import TauCeti.RingTheory.PowerSeries.Restricted.Taylor

/-!
# Spaces of Locally $K$-Analytic Functions of Fixed Order

For a prime $p$, a finite intermediate extension $K / \mathbb{Q}_p$ inside `PadicAlgCl p`
with ring of integers $\mathcal{O}_K$, an element $\pi \in \mathcal{O}_K$, and a level
$N \in \mathbb{N}$, this module develops:

1. **Locally $K$-analytic functions of order $N$**: the space
   `LocalField.LocallyAnalyticOfOrder p K π N` ($LA_N(\mathcal{O}_K, \mathbb{C}_p)$) of functions
   $f : \mathcal{O}_K \to \mathbb{C}_p$ whose restriction `LocallyAnalyticOfOrder.restrictToDisc`
   to every residue disc $a + \pi^N \mathcal{O}_K$ lies in `LocalField.AnalyticOnDisc p K π a N`.
2. **Supremum disc norm and $\mathbb{C}_p$-Banach structure**: coset invariance of disc norms
   `LocallyAnalyticOfOrder.norm_restrictToDisc_eq_of_mem`, finiteness of the set of disc norms
   `LocallyAnalyticOfOrder.finite_range_norm_restrictToDisc`, attainment of the supremum norm
   `LocallyAnalyticOfOrder.exists_norm_restrictToDisc_eq_norm`, pointwise norm bounds
   `LocallyAnalyticOfOrder.norm_apply_le`, and complete ultrametric $\mathbb{C}_p$-Banach space
   instances when $(\pi : K) \ne 0$.
3. **Polynomial embedding and exact norm computation**: the $\mathbb{C}_p$-linear embedding
   `LocallyAnalyticOfOrder.ofPolynomial` of $\mathbb{C}_p[X]$ into
   `LocalField.LocallyAnalyticOfOrder p K π N`, its Taylor series on each residue disc, and the
   exact supremum-coefficient norm formula `LocallyAnalyticOfOrder.norm_ofPolynomial_eq`.

## Main declarations

* `LocalField.IsLocallyAnalyticOfOrder`, `LocalField.LocallyAnalyticOfOrder`,
  `LocalField.LocallyAnalyticOfOrder.restrictToDisc`: locally $K$-analytic functions of order $N$
  and restriction to residue discs.
* `LocalField.LocallyAnalyticOfOrder.taylorSeries_restrictToDisc_of_eq`,
  `LocalField.LocallyAnalyticOfOrder.norm_restrictToDisc_eq_of_mem`,
  `LocalField.LocallyAnalyticOfOrder.finite_range_norm_restrictToDisc`,
  `LocalField.LocallyAnalyticOfOrder.exists_norm_restrictToDisc_eq_norm`,
  `LocalField.LocallyAnalyticOfOrder.norm_restrictToDisc_le`,
  `LocalField.LocallyAnalyticOfOrder.norm_le_iff`,
  `LocalField.LocallyAnalyticOfOrder.norm_apply_le`: coset invariance, attained supremum norm,
  and ultrametric $\mathbb{C}_p$-Banach structure when $(\pi : K) \ne 0$.
* `LocalField.LocallyAnalyticOfOrder.ofPolynomial`,
  `LocalField.LocallyAnalyticOfOrder.ofPolynomialLinearMap`,
  `LocalField.LocallyAnalyticOfOrder.taylorSeries_ofPolynomial_eq`,
  `LocalField.LocallyAnalyticOfOrder.coeff_taylorSeries_ofPolynomial`,
  `LocalField.LocallyAnalyticOfOrder.norm_restrictToDisc_ofPolynomial_eq`,
  `LocalField.LocallyAnalyticOfOrder.taylorSeries_restrictToDisc_ofPolynomial_eq_of_eval`,
  `LocalField.LocallyAnalyticOfOrder.norm_ofPolynomial_eq`: polynomial embedding and exact norm
  computation.
-/

public section

open Filter Topology ValuativeRel
open scoped Topology

namespace LocalField

/-- Local valuative relation on a finite intermediate field of `PadicAlgCl p / ℚ_[p]`. -/
@[reducible]
noncomputable local instance instValuativeRelFiniteIntermediateFieldOrder
    (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [Module.Finite ℚ_[p] K] : ValuativeRel K :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) K

private lemma tendsto_coeff_zero_iff_isRestricted (p : ℕ) [Fact p.Prime] (g : PowerSeries ℂ_[p]) :
    Filter.Tendsto (fun n ↦ PowerSeries.coeff n g) Filter.atTop (nhds 0) ↔
      PowerSeries.IsRestricted (1 : ℝ) g := by
  rw [PowerSeries.isRestricted_iff', tendsto_zero_iff_norm_tendsto_zero]
  simp only [one_pow, mul_one]

section LocallyAnalyticOrder

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [Module.Finite ℚ_[p] K] (π : 𝒪[K]) (N : ℕ)

/-- A function `f : 𝒪[K] → ℂ_[p]` is locally $K$-analytic of order `N` if its restriction to
every residue disc `ResidueDisc p K π a N` is analytic on that disc. -/
@[expose]
def IsLocallyAnalyticOfOrder (f : 𝒪[K] → ℂ_[p]) : Prop :=
  ∀ a : 𝒪[K], IsAnalyticOnDisc p K π a N (fun y ↦ f y.1)

/-- Definitional characterization of `IsLocallyAnalyticOfOrder`. -/
theorem isLocallyAnalyticOfOrder_def (f : 𝒪[K] → ℂ_[p]) :
    IsLocallyAnalyticOfOrder p K π N f ↔
      ∀ a : 𝒪[K], IsAnalyticOnDisc p K π a N (fun y ↦ f y.1) :=
  Iff.rfl

/-- Unfolding equivalence for `IsLocallyAnalyticOfOrder`. -/
@[simp, grind =]
theorem isLocallyAnalyticOfOrder_iff (f : 𝒪[K] → ℂ_[p]) :
    IsLocallyAnalyticOfOrder p K π N f ↔
      ∀ a : 𝒪[K], IsAnalyticOnDisc p K π a N (fun y ↦ f y.1) :=
  Iff.rfl

/-- The `ℂ_[p]`-Banach space `LocallyAnalyticOfOrder p K π N` ($LA_N(\mathcal{O}_K, \mathbb{C}_p)$)
of locally $K$-analytic functions of order `N` on `𝒪[K]`. -/
@[expose]
def LocallyAnalyticOfOrder : Type _ :=
  { f : 𝒪[K] → ℂ_[p] // IsLocallyAnalyticOfOrder p K π N f }

variable {p K π N}

/-- `DFunLike` instance on `LocallyAnalyticOfOrder p K π N`. -/
instance instDFunLikeLocallyAnalyticOfOrder :
    DFunLike (LocallyAnalyticOfOrder p K π N) 𝒪[K] (fun _ ↦ ℂ_[p]) where
  coe f := f.1
  coe_injective := Subtype.coe_injective

/-- Extensionality for `LocallyAnalyticOfOrder p K π N`. -/
@[ext]
theorem LocallyAnalyticOfOrder.ext {f g : LocallyAnalyticOfOrder p K π N}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The `ℂ_[p]`-submodule of functions `𝒪[K] → ℂ_[p]` that are locally $K$-analytic of order
`N`. -/
@[expose]
noncomputable def locallyAnalyticSubmodule :
    Submodule ℂ_[p] (𝒪[K] → ℂ_[p]) where
  carrier := { f | IsLocallyAnalyticOfOrder p K π N f }
  zero_mem' _ := isAnalyticOnDisc_zero
  add_mem' := @fun _ _ hf hg a ↦ isAnalyticOnDisc_add (hf a) (hg a)
  smul_mem' := @fun c _ hf a ↦ isAnalyticOnDisc_smul c (hf a)

/-- Additive commutative group structure on `LocallyAnalyticOfOrder p K π N`. -/
noncomputable instance instAddCommGroupLocallyAnalyticOfOrder :
    AddCommGroup (LocallyAnalyticOfOrder p K π N) :=
  inferInstanceAs (AddCommGroup (locallyAnalyticSubmodule (p := p) (K := K) (π := π) (N := N)))

/-- `ℂ_[p]`-module structure on `LocallyAnalyticOfOrder p K π N`. -/
noncomputable instance instModuleLocallyAnalyticOfOrder :
    Module ℂ_[p] (LocallyAnalyticOfOrder p K π N) :=
  inferInstanceAs (Module ℂ_[p] (locallyAnalyticSubmodule (p := p) (K := K) (π := π) (N := N)))

namespace LocallyAnalyticOfOrder

theorem coe_zero : ((0 : LocallyAnalyticOfOrder p K π N) : 𝒪[K] → ℂ_[p]) = 0 := rfl

@[simp]
theorem zero_apply (x : 𝒪[K]) : (0 : LocallyAnalyticOfOrder p K π N) x = 0 := rfl

@[simp, grind =]
theorem coe_add (f g : LocallyAnalyticOfOrder p K π N) :
    ((f + g : LocallyAnalyticOfOrder p K π N) : 𝒪[K] → ℂ_[p]) = f + g := rfl

@[simp, grind =]
theorem add_apply (f g : LocallyAnalyticOfOrder p K π N) (x : 𝒪[K]) : (f + g) x = f x + g x := rfl

@[simp, grind =]
theorem coe_neg (f : LocallyAnalyticOfOrder p K π N) :
    ((-f : LocallyAnalyticOfOrder p K π N) : 𝒪[K] → ℂ_[p]) = -f := rfl

@[simp, grind =]
theorem neg_apply (f : LocallyAnalyticOfOrder p K π N) (x : 𝒪[K]) : (-f) x = -f x := rfl

@[simp, grind =]
theorem coe_sub (f g : LocallyAnalyticOfOrder p K π N) :
    ((f - g : LocallyAnalyticOfOrder p K π N) : 𝒪[K] → ℂ_[p]) = f - g := rfl

@[simp, grind =]
theorem sub_apply (f g : LocallyAnalyticOfOrder p K π N) (x : 𝒪[K]) : (f - g) x = f x - g x := rfl

@[simp, grind =]
theorem coe_smul (c : ℂ_[p]) (f : LocallyAnalyticOfOrder p K π N) :
    ((c • f : LocallyAnalyticOfOrder p K π N) : 𝒪[K] → ℂ_[p]) = c • ⇑f := rfl

@[simp, grind =]
theorem smul_apply (c : ℂ_[p]) (f : LocallyAnalyticOfOrder p K π N) (x : 𝒪[K]) :
    (c • f) x = c * f x := rfl

/-- Restrict `f : LocallyAnalyticOfOrder p K π N` to the residue disc `ResidueDisc p K π a N`. -/
@[expose]
def restrictToDisc (f : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K]) :
    AnalyticOnDisc p K π a N :=
  ⟨fun y ↦ f y.1, f.2 a⟩

/-- Definitional formula for `LocallyAnalyticOfOrder.restrictToDisc`. -/
theorem restrictToDisc_def (f : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K]) :
    f.restrictToDisc a = ⟨fun y ↦ f y.1, f.2 a⟩ :=
  rfl

/-- Applying `f.restrictToDisc a` to `y : ResidueDisc p K π a N` evaluates `f y.1`. -/
@[simp, grind =]
theorem restrictToDisc_apply (f : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K])
    (y : ResidueDisc p K π a N) :
    f.restrictToDisc a y = f y.1 :=
  rfl

@[simp]
theorem restrictToDisc_zero (a : 𝒪[K]) :
    (0 : LocallyAnalyticOfOrder p K π N).restrictToDisc a = 0 :=
  rfl

@[simp]
theorem restrictToDisc_add (f g : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K]) :
    (f + g).restrictToDisc a = f.restrictToDisc a + g.restrictToDisc a :=
  rfl

@[simp]
theorem restrictToDisc_neg (f : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K]) :
    (-f).restrictToDisc a = -f.restrictToDisc a :=
  rfl

@[simp]
theorem restrictToDisc_sub (f g : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K]) :
    (f - g).restrictToDisc a = f.restrictToDisc a - g.restrictToDisc a :=
  rfl

@[simp]
theorem restrictToDisc_smul (c : ℂ_[p]) (f : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K]) :
    (c • f).restrictToDisc a = c • f.restrictToDisc a :=
  rfl

/-- When `b = a + π ^ N * x₀`, the Taylor series of `f.restrictToDisc b` is the Taylor
translate of `(f.restrictToDisc a).taylorSeries` by `intermediateFieldToPadicComplex p K x₀`. -/
theorem taylorSeries_restrictToDisc_of_eq (f : LocallyAnalyticOfOrder p K π N) {a b x₀ : 𝒪[K]}
    (hb : b = a + π ^ N * x₀) :
    (f.restrictToDisc b).taylorSeries =
      PowerSeries.taylor (intermediateFieldToPadicComplex p K (x₀ : K))
        (f.restrictToDisc a).taylorSeries := by
  set z₀ := intermediateFieldToPadicComplex p K (x₀ : K)
  have hz₀ : ‖z₀‖ ≤ 1 := norm_intermediateFieldToPadicComplex_coe_le_one x₀
  have hga : PowerSeries.IsRestricted (1 : ℝ) (f.restrictToDisc a).taylorSeries :=
    (f.restrictToDisc a).isRestricted_taylorSeries
  have hgb : PowerSeries.IsRestricted (1 : ℝ)
      (PowerSeries.taylor z₀ (f.restrictToDisc a).taylorSeries) :=
    hga.taylor hz₀
  refine AnalyticOnDisc.taylorSeries_eq_of_tsum_eq
    ((tendsto_coeff_zero_iff_isRestricted p _).mpr hgb) fun y ↦ ?_
  set z := intermediateFieldToPadicComplex p K (y : K)
  have hz : ‖z‖ ≤ 1 := norm_intermediateFieldToPadicComplex_coe_le_one y
  have hshift : (residueDiscMap p K π b N y : 𝒪[K]) =
      (residueDiscMap p K π a N (x₀ + y) : 𝒪[K]) := by
    simp only [coe_residueDiscMap, hb, mul_add, add_assoc]
  have hzz₀ : intermediateFieldToPadicComplex p K ((x₀ + y : 𝒪[K]) : K) = z + z₀ := by
    simp only [Subring.coe_add, map_add, z, z₀, add_comm]
  rw [restrictToDisc_apply, hshift, ← restrictToDisc_apply,
    ← (f.restrictToDisc a).tsum_taylorSeries (x₀ + y), hzz₀]
  have hev := hga.evalAt_taylor hz₀ hz
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def] at hev
  simpa only [smul_eq_mul] using hev.symm

/-- **Coset invariance of disc norms**: if `b ∈ ResidueDisc p K π a N`, then
`‖f.restrictToDisc b‖ = ‖f.restrictToDisc a‖`. -/
theorem norm_restrictToDisc_eq_of_mem (f : LocallyAnalyticOfOrder p K π N) {a b : 𝒪[K]}
    (hb : b ∈ ResidueDisc p K π a N) :
    ‖f.restrictToDisc b‖ = ‖f.restrictToDisc a‖ := by
  obtain ⟨x₀, rfl⟩ := hb
  rw [AnalyticOnDisc.norm_eq_gaussNorm, AnalyticOnDisc.norm_eq_gaussNorm,
    f.taylorSeries_restrictToDisc_of_eq rfl]
  exact (f.restrictToDisc a).isRestricted_taylorSeries.gaussNorm_taylor
    (norm_intermediateFieldToPadicComplex_coe_le_one x₀)

/-- **Finiteness of disc norms**: when `(π : K) ≠ 0`, the set of disc norms
`{ ‖f.restrictToDisc a‖ | a : 𝒪[K] }` is finite. -/
theorem finite_range_norm_restrictToDisc (hπ : (π : K) ≠ 0)
    (f : LocallyAnalyticOfOrder p K π N) :
    (Set.range fun a : 𝒪[K] ↦ ‖f.restrictToDisc a‖).Finite := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_cover_residueDisc (p := p) (K := K) hπ N
  refine (s.image fun a ↦ ‖f.restrictToDisc a‖).finite_toSet.subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha, hxa⟩ := hs x
  rw [Finset.coe_image, Set.mem_image]
  exact ⟨a, ha, (f.norm_restrictToDisc_eq_of_mem hxa).symm⟩

/-- When `(π : K) ≠ 0`, the range `{ ‖f.restrictToDisc a‖ | a : 𝒪[K] }` is bounded above. -/
theorem bddAbove_range_norm_restrictToDisc (hπ : (π : K) ≠ 0)
    (f : LocallyAnalyticOfOrder p K π N) :
    BddAbove (Set.range fun a : 𝒪[K] ↦ ‖f.restrictToDisc a‖) :=
  (f.finite_range_norm_restrictToDisc hπ).bddAbove

/-- Supremum disc norm on `LocallyAnalyticOfOrder p K π N`. -/
noncomputable instance instNormLocallyAnalyticOfOrder : Norm (LocallyAnalyticOfOrder p K π N) where
  norm f := ⨆ a : 𝒪[K], ‖f.restrictToDisc a‖

/-- Definitional formula for the supremum norm on `LocallyAnalyticOfOrder p K π N`. -/
theorem norm_def (f : LocallyAnalyticOfOrder p K π N) :
    ‖f‖ = ⨆ a : 𝒪[K], ‖f.restrictToDisc a‖ :=
  rfl

/-- When `(π : K) ≠ 0`, the supremum norm on `LocallyAnalyticOfOrder p K π N` is attained on
some residue disc `a : 𝒪[K]`. -/
theorem exists_norm_restrictToDisc_eq_norm (hπ : (π : K) ≠ 0)
    (f : LocallyAnalyticOfOrder p K π N) :
    ∃ a : 𝒪[K], ‖f.restrictToDisc a‖ = ‖f‖ := by
  classical
  have hfin := f.finite_range_norm_restrictToDisc hπ
  have hne : hfin.toFinset.Nonempty :=
    ⟨‖f.restrictToDisc 0‖, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := hfin.toFinset.exists_max_image id hne
  obtain ⟨a, rfl⟩ := hfin.mem_toFinset.mp hm_mem
  refine ⟨a, le_antisymm (le_ciSup (f.bddAbove_range_norm_restrictToDisc hπ) a)
    (ciSup_le fun b ↦ hm_max _ (hfin.mem_toFinset.mpr ⟨b, rfl⟩))⟩

/-- When `(π : K) ≠ 0`, each disc norm `‖f.restrictToDisc a‖` is bounded above by `‖f‖`. -/
theorem norm_restrictToDisc_le (hπ : (π : K) ≠ 0)
    (f : LocallyAnalyticOfOrder p K π N) (a : 𝒪[K]) :
    ‖f.restrictToDisc a‖ ≤ ‖f‖ :=
  le_ciSup (f.bddAbove_range_norm_restrictToDisc hπ) a

/-- Characterization of `‖f‖ ≤ r` on `LocallyAnalyticOfOrder p K π N` when `(π : K) ≠ 0`. -/
theorem norm_le_iff (hπ : (π : K) ≠ 0) (f : LocallyAnalyticOfOrder p K π N) {r : ℝ} :
    ‖f‖ ≤ r ↔ ∀ a : 𝒪[K], ‖f.restrictToDisc a‖ ≤ r :=
  ⟨fun h a ↦ (f.norm_restrictToDisc_le hπ a).trans h, fun h ↦ ciSup_le h⟩

/-- Pointwise values of `f : LocallyAnalyticOfOrder p K π N` satisfy `‖f x‖ ≤ ‖f‖` when
`(π : K) ≠ 0`. -/
theorem norm_apply_le (hπ : (π : K) ≠ 0) (f : LocallyAnalyticOfOrder p K π N) (x : 𝒪[K]) :
    ‖f x‖ ≤ ‖f‖ := by
  have hx : f x = f.restrictToDisc x (residueDiscMap p K π x N 0) := by
    simp
  rw [hx]
  exact ((f.restrictToDisc x).norm_apply_le _).trans (f.norm_restrictToDisc_le hπ x)

/-- Ultrametric inequality on `LocallyAnalyticOfOrder p K π N` when `(π : K) ≠ 0`. -/
theorem norm_add_le_max_of_ne_zero (hπ : (π : K) ≠ 0)
    (f g : LocallyAnalyticOfOrder p K π N) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ := by
  rw [norm_le_iff hπ]
  intro a
  rw [restrictToDisc_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (f.norm_restrictToDisc_le hπ a) (g.norm_restrictToDisc_le hπ a))

/-- Norm zero characterization on `LocallyAnalyticOfOrder p K π N` when `(π : K) ≠ 0`. -/
theorem norm_eq_zero_iff_of_ne_zero (hπ : (π : K) ≠ 0)
    (f : LocallyAnalyticOfOrder p K π N) :
    ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ LocallyAnalyticOfOrder.ext fun x ↦ norm_eq_zero.mp ?_, fun h ↦ ?_⟩
  · exact le_antisymm ((f.norm_apply_le hπ x).trans_eq h) (norm_nonneg _)
  · subst h
    simp [norm_def]

/-- Scalar homogeneity of the norm on `LocallyAnalyticOfOrder p K π N`. -/
theorem norm_smul_eq (c : ℂ_[p]) (f : LocallyAnalyticOfOrder p K π N) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [norm_def]
  simp only [restrictToDisc_smul, AnalyticOnDisc.norm_smul_eq]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg c) (fun a ↦ ‖f.restrictToDisc a‖)).symm

private lemma locallyAnalytic_norm_add_le (hπ : (π : K) ≠ 0)
    (f g : LocallyAnalyticOfOrder p K π N) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (norm_add_le_max_of_ne_zero hπ f g).trans (max_le_add_of_nonneg
    ((norm_nonneg _).trans (f.norm_restrictToDisc_le hπ 0))
    ((norm_nonneg _).trans (g.norm_restrictToDisc_le hπ 0)))

private lemma locallyAnalytic_norm_neg (f : LocallyAnalyticOfOrder p K π N) : ‖-f‖ = ‖f‖ := by
  simp [norm_def]

/-- Normed additive commutative group structure on `LocallyAnalyticOfOrder p K π N` when
`(π : K) ≠ 0`. -/
noncomputable instance instNormedAddCommGroup [Fact ((π : K) ≠ 0)] :
    NormedAddCommGroup (LocallyAnalyticOfOrder p K π N) where
  dist f g := ‖-f + g‖
  dist_self f := by
    rw [neg_add_cancel]
    exact (norm_eq_zero_iff_of_ne_zero Fact.out 0).mpr rfl
  dist_comm f g := by
    rw [← locallyAnalytic_norm_neg (-f + g), neg_add_rev, neg_neg, add_comm]
  dist_triangle f g h := by
    have hsplit : -f + h = (-f + g) + (-g + h) := by abel
    rw [hsplit]
    exact locallyAnalytic_norm_add_le Fact.out (-f + g) (-g + h)
  eq_of_dist_eq_zero {f g} h :=
    neg_add_eq_zero.mp ((norm_eq_zero_iff_of_ne_zero Fact.out (-f + g)).mp h)
  dist_eq _ _ := rfl

/-- Normed `ℂ_[p]`-vector space structure on `LocallyAnalyticOfOrder p K π N` when
`(π : K) ≠ 0`. -/
noncomputable instance instNormedSpace [Fact ((π : K) ≠ 0)] :
    NormedSpace ℂ_[p] (LocallyAnalyticOfOrder p K π N) where
  norm_smul_le c f := (norm_smul_eq c f).le

/-- Ultrametric distance property on `LocallyAnalyticOfOrder p K π N` when `(π : K) ≠ 0`. -/
instance instIsUltrametricDist [Fact ((π : K) ≠ 0)] :
    IsUltrametricDist (LocallyAnalyticOfOrder p K π N) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (norm_add_le_max_of_ne_zero Fact.out)

/-- Completeness of `LocallyAnalyticOfOrder p K π N` when `(π : K) ≠ 0`. -/
instance instCompleteSpace [Fact ((π : K) ≠ 0)] :
    CompleteSpace (LocallyAnalyticOfOrder p K π N) := by
  have hπ : (π : K) ≠ 0 := Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_disc : ∀ a : 𝒪[K], CauchySeq (fun k ↦ (u k).restrictToDisc a) := by
    intro a
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := hu ε hε
    refine ⟨K₀, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm, ← restrictToDisc_sub]
    exact ((u k - u m).norm_restrictToDisc_le hπ a).trans_lt
      (by simpa [dist_eq_norm] using hK₀ k hk m hm)
  choose F hF using fun a : 𝒪[K] ↦ cauchySeq_tendsto_of_complete (hu_disc a)
  let f₀ : 𝒪[K] → ℂ_[p] := fun x ↦ F x (residueDiscMap p K π x N 0)
  have hF_agree : ∀ a : 𝒪[K], ∀ y : ResidueDisc p K π a N, F a y = f₀ y.1 := by
    intro a y
    have ht1 : Filter.Tendsto (fun k ↦ (u k).restrictToDisc a y) Filter.atTop (nhds (F a y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (hF a) ε hε
      refine ⟨K₀, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, ← AnalyticOnDisc.sub_apply]
      exact ((u k).restrictToDisc a - F a).norm_apply_le y |>.trans_lt
        (by simpa [dist_eq_norm] using hK₀ k hk)
    have ht2 : Filter.Tendsto
        (fun k ↦ (u k).restrictToDisc y.1 (residueDiscMap p K π y.1 N 0))
        Filter.atTop (nhds (f₀ y.1)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (hF y.1) ε hε
      refine ⟨K₀, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, ← AnalyticOnDisc.sub_apply]
      exact ((u k).restrictToDisc y.1 - F y.1).norm_apply_le _ |>.trans_lt
        (by simpa [dist_eq_norm] using hK₀ k hk)
    have heq_seq : (fun k ↦ (u k).restrictToDisc a y) =
        (fun k ↦ (u k).restrictToDisc y.1 (residueDiscMap p K π y.1 N 0)) := by
      ext k
      simp
    rw [heq_seq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hf₀_loc : IsLocallyAnalyticOfOrder p K π N f₀ := by
    intro a
    have hfun : (fun y : ResidueDisc p K π a N ↦ f₀ y.1) = F a :=
      funext fun y ↦ (hF_agree a y).symm
    rw [hfun]
    exact (F a).2
  let f_lim : LocallyAnalyticOfOrder p K π N := ⟨f₀, hf₀_loc⟩
  have hf_lim_disc : ∀ a : 𝒪[K], f_lim.restrictToDisc a = F a := fun a ↦
    AnalyticOnDisc.ext fun y ↦ (hF_agree a y).symm
  refine ⟨f_lim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((norm_le_iff hπ _).mpr fun a ↦ ?_) (half_lt_self hε)
  rw [restrictToDisc_sub, hf_lim_disc a]
  have hle_m : ∀ m ≥ K₀, ‖(u k).restrictToDisc a - (u m).restrictToDisc a‖ ≤ ε / 2 := by
    intro m hm
    rw [← restrictToDisc_sub]
    exact ((u k - u m).norm_restrictToDisc_le hπ a).trans
      (by simpa [dist_eq_norm] using (hK₀ k hk m hm).le)
  have htend : Filter.Tendsto (fun m ↦ ‖(u k).restrictToDisc a - (u m).restrictToDisc a‖)
      Filter.atTop (nhds ‖(u k).restrictToDisc a - F a‖) :=
    (continuous_const.sub continuous_id).norm.tendsto (F a) |>.comp (hF a)
  exact le_of_tendsto htend (Filter.eventually_ge_atTop K₀ |>.mono hle_m)

/-! ### Polynomial Embedding and Exact Norm Computation -/

private lemma polynomial_tendsto_coeff_zero (P : Polynomial ℂ_[p]) :
    Filter.Tendsto (fun n ↦ PowerSeries.coeff n (P : PowerSeries ℂ_[p])) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (P.natDegree + 1)] with n hn
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma polynomial_tsum_eq_eval (P : Polynomial ℂ_[p]) (z : ℂ_[p]) :
    (∑' n : ℕ, PowerSeries.coeff n (P : PowerSeries ℂ_[p]) * z ^ n) = P.eval z := by
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1)), Polynomial.eval_eq_sum_range]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.coeff_coe]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- Embed a polynomial `Q : Polynomial ℂ_[p]` into `LocallyAnalyticOfOrder p K π N` via
`x ↦ Q.eval (intermediateFieldToPadicComplex p K (x : K))`. -/
@[expose]
noncomputable def ofPolynomial (Q : Polynomial ℂ_[p]) : LocallyAnalyticOfOrder p K π N where
  val x := Q.eval (intermediateFieldToPadicComplex p K (x : K))
  property a := by
    let ι := intermediateFieldToPadicComplex p K
    let P : Polynomial ℂ_[p] :=
      Q.comp (Polynomial.C (ι (a : K)) + Polynomial.C (ι ((π ^ N : 𝒪[K]) : K)) * Polynomial.X)
    refine ⟨(P : PowerSeries ℂ_[p]), polynomial_tendsto_coeff_zero P, fun x ↦ ?_⟩
    dsimp only
    rw [coe_residueDiscMap, polynomial_tsum_eq_eval]
    simp only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    congr 1
    simp only [ι, Subring.coe_add, Subring.coe_mul, map_add, map_mul]

/-- Evaluating `LocallyAnalyticOfOrder.ofPolynomial Q` at `x : 𝒪[K]` gives
`Q.eval (intermediateFieldToPadicComplex p K (x : K))`. -/
@[simp, grind =]
theorem ofPolynomial_apply (Q : Polynomial ℂ_[p]) (x : 𝒪[K]) :
    ofPolynomial (p := p) (K := K) (π := π) (N := N) Q x =
      Q.eval (intermediateFieldToPadicComplex p K (x : K)) :=
  rfl

@[simp]
theorem ofPolynomial_zero :
    ofPolynomial (p := p) (K := K) (π := π) (N := N) 0 = 0 := by
  ext x
  simp [zero_apply]

@[simp]
theorem ofPolynomial_add (Q₁ Q₂ : Polynomial ℂ_[p]) :
    ofPolynomial (p := p) (K := K) (π := π) (N := N) (Q₁ + Q₂) =
      ofPolynomial Q₁ + ofPolynomial Q₂ := by
  ext x
  simp

@[simp]
theorem ofPolynomial_neg (Q : Polynomial ℂ_[p]) :
    ofPolynomial (p := p) (K := K) (π := π) (N := N) (-Q) = -ofPolynomial Q := by
  ext x
  simp

@[simp]
theorem ofPolynomial_sub (Q₁ Q₂ : Polynomial ℂ_[p]) :
    ofPolynomial (p := p) (K := K) (π := π) (N := N) (Q₁ - Q₂) =
      ofPolynomial Q₁ - ofPolynomial Q₂ := by
  ext x
  simp

@[simp]
theorem ofPolynomial_smul (c : ℂ_[p]) (Q : Polynomial ℂ_[p]) :
    ofPolynomial (p := p) (K := K) (π := π) (N := N) (c • Q) = c • ofPolynomial Q := by
  ext x
  simp

/-- `LocallyAnalyticOfOrder.ofPolynomial` as a `ℂ_[p]`-linear map. -/
@[expose]
noncomputable def ofPolynomialLinearMap :
    Polynomial ℂ_[p] →ₗ[ℂ_[p]] LocallyAnalyticOfOrder p K π N where
  toFun := ofPolynomial
  map_add' := ofPolynomial_add
  map_smul' := ofPolynomial_smul

/-- The Taylor series of `(ofPolynomial Q).restrictToDisc a` is the rescaled Taylor polynomial
`Q(ι(a) + ι(π^N) X)` viewed as a power series. -/
theorem taylorSeries_ofPolynomial_eq (Q : Polynomial ℂ_[p]) (a : 𝒪[K]) :
    ((ofPolynomial (p := p) (K := K) (π := π) (N := N) Q).restrictToDisc a).taylorSeries =
      ((Q.comp (Polynomial.C (intermediateFieldToPadicComplex p K (a : K)) +
        Polynomial.C (intermediateFieldToPadicComplex p K ((π ^ N : 𝒪[K]) : K)) *
          Polynomial.X) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
  let P : Polynomial ℂ_[p] := Q.comp (Polynomial.C (intermediateFieldToPadicComplex p K (a : K)) +
    Polynomial.C (intermediateFieldToPadicComplex p K ((π ^ N : 𝒪[K]) : K)) * Polynomial.X)
  refine AnalyticOnDisc.taylorSeries_eq_of_tsum_eq
    (polynomial_tendsto_coeff_zero P) fun x ↦ ?_
  rw [restrictToDisc_apply, coe_residueDiscMap, ofPolynomial_apply, polynomial_tsum_eq_eval]
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  congr 1
  simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul]

/-- The `d`-th Taylor coefficient of `(ofPolynomial Q).restrictToDisc a` is
`(Polynomial.hasseDeriv d Q).eval (ι a) * ι (π ^ N) ^ d`. -/
theorem coeff_taylorSeries_ofPolynomial (Q : Polynomial ℂ_[p]) (a : 𝒪[K]) (d : ℕ) :
    PowerSeries.coeff d
        ((ofPolynomial (p := p) (K := K) (π := π) (N := N) Q).restrictToDisc a).taylorSeries =
      (Polynomial.hasseDeriv d Q).eval (intermediateFieldToPadicComplex p K (a : K)) *
        intermediateFieldToPadicComplex p K ((π ^ N : 𝒪[K]) : K) ^ d := by
  rw [taylorSeries_ofPolynomial_eq, Polynomial.coeff_coe]
  set u := intermediateFieldToPadicComplex p K (a : K)
  set v := intermediateFieldToPadicComplex p K ((π ^ N : 𝒪[K]) : K)
  have hcomp : Q.comp (Polynomial.C u + Polynomial.C v * Polynomial.X) =
      (Polynomial.taylor u Q).comp (Polynomial.C v * Polynomial.X) := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
    congr 1
    simp [add_comm]
  rw [hcomp]
  have hcv : ∀ P : Polynomial ℂ_[p],
      (P.comp (Polynomial.C v * Polynomial.X)).coeff d = P.coeff d * v ^ d := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ => simp [Polynomial.add_comp, h₁, h₂, add_mul]
    | monomial n c =>
      rcases eq_or_ne n d with rfl | hnd
      · simp only [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte,
          mul_one]
      · simp only [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_monomial, Finsupp.single_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnd h.symm),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hnd h), mul_zero, mul_zero, zero_mul]
  rw [hcv (Polynomial.taylor u Q), Polynomial.taylor_coeff]

/-- The disc norm `‖(ofPolynomial Q).restrictToDisc a‖` is the supremum of coefficient norms of
the rescaled Taylor polynomial `Q(ι(a) + ι(π^N) X)`. -/
theorem norm_restrictToDisc_ofPolynomial_eq (Q : Polynomial ℂ_[p]) (a : 𝒪[K]) :
    ‖(ofPolynomial (p := p) (K := K) (π := π) (N := N) Q).restrictToDisc a‖ =
      ⨆ d : ℕ, ‖(Q.comp (Polynomial.C (intermediateFieldToPadicComplex p K (a : K)) +
        Polynomial.C (intermediateFieldToPadicComplex p K ((π ^ N : 𝒪[K]) : K)) *
          Polynomial.X)).coeff d‖ := by
  rw [AnalyticOnDisc.norm_def, taylorSeries_ofPolynomial_eq]
  simp only [Polynomial.coeff_coe]

/-- If `R : Polynomial ℂ_[p]` agrees with `y ↦ Q(ι(a + π^N y))` on `𝒪[K]`, then the Taylor
series of `(ofPolynomial Q).restrictToDisc a` is `(R : PowerSeries ℂ_[p])`. -/
theorem taylorSeries_restrictToDisc_ofPolynomial_eq_of_eval (Q R : Polynomial ℂ_[p])
    (a : 𝒪[K])
    (hR : ∀ y : 𝒪[K],
      Q.eval (intermediateFieldToPadicComplex p K ((a + π ^ N * y : 𝒪[K]) : K)) =
        R.eval (intermediateFieldToPadicComplex p K (y : K))) :
    ((ofPolynomial (p := p) (K := K) (π := π) (N := N) Q).restrictToDisc a).taylorSeries =
      (R : PowerSeries ℂ_[p]) := by
  refine AnalyticOnDisc.taylorSeries_eq_of_tsum_eq
    (polynomial_tendsto_coeff_zero R) fun y ↦ ?_
  rw [restrictToDisc_apply, coe_residueDiscMap, ofPolynomial_apply,
    polynomial_tsum_eq_eval, hR y]

/-- Exact norm computation for `ofPolynomial Q`: if `R : 𝒪[K] → Polynomial ℂ_[p]` satisfies
`Q(ι(a + π^N y)) = (R a)(ι(y))` for all `a, y : 𝒪[K]`, then
`‖ofPolynomial Q‖ = ⨆ a : 𝒪[K], ⨆ d : ℕ, ‖(R a).coeff d‖`. -/
theorem norm_ofPolynomial_eq (Q : Polynomial ℂ_[p]) (R : 𝒪[K] → Polynomial ℂ_[p])
    (hR : ∀ a : 𝒪[K], ∀ y : 𝒪[K],
      Q.eval (intermediateFieldToPadicComplex p K ((a + π ^ N * y : 𝒪[K]) : K)) =
        (R a).eval (intermediateFieldToPadicComplex p K (y : K))) :
    ‖ofPolynomial (p := p) (K := K) (π := π) (N := N) Q‖ =
      ⨆ a : 𝒪[K], ⨆ d : ℕ, ‖(R a).coeff d‖ := by
  rw [norm_def]
  refine iSup_congr fun a ↦ ?_
  rw [AnalyticOnDisc.norm_def,
    taylorSeries_restrictToDisc_ofPolynomial_eq_of_eval Q (R a) a (hR a)]
  simp only [Polynomial.coeff_coe]

end LocallyAnalyticOfOrder

end LocallyAnalyticOrder

end LocalField
