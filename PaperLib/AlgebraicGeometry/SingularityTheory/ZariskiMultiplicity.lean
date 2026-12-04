/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Analytic.Complexification
public import PaperLib.Analysis.Analytic.TaylorHadamard
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.RingTheory.Ideal.Order

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Embedded Topological Equivalence and the Zariski Multiplicity Conjecture

This module develops local embedded topological equivalence
(`SingularityTheory.HasSameTopologicalType`) of complex hypersurface germs in $(\mathbb{C}^n, 0)$,
local multiplicity at the origin for multivariate polynomials (`mvPolynomialMultiplicity`),
holomorphic germs (`germMultiplicity`), and analytic functions (`analyticMultiplicity`), and the
open **Zariski multiplicity conjecture** (`SingularityTheory.ZariskiMultiplicityConjectureAt`,
`SingularityTheory.ZariskiMultiplicityConjecture`), together with unconditional low-dimensional,
`C^1` smooth-germ, and reducedness-sharpness theorems.

## Main declarations
- `SingularityTheory.HasSameTopologicalType`, `SingularityTheory.hasSameTopologicalType_def`,
  `SingularityTheory.hasSameTopologicalType_iff`,
  `SingularityTheory.hasSameTopologicalType_iff_source_mem_nhds`,
  `SingularityTheory.hasSameTopologicalType_iff_openPartialHomeomorph`,
  `SingularityTheory.hasSameTopologicalType_iff_eventually`,
  `SingularityTheory.HasSameTopologicalType.refl`, `symm`, `trans`, `mul_unit`: local embedded
  topological equivalence of hypersurface germs via `PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)`.
- `SingularityTheory.mvPolynomialMultiplicity`, `SingularityTheory.mvPolynomialToGerm`,
  `SingularityTheory.germMultiplicity`, `SingularityTheory.analyticMultiplicity`,
  `SingularityTheory.germMultiplicity_mvPolynomialToGerm`,
  `SingularityTheory.analyticMultiplicity_eval_mvPolynomial`,
  `SingularityTheory.germMultiplicity_mul`,
  `SingularityTheory.HasFPowerSeriesAt.natCast_le_analyticMultiplicity_iff`: canonical polynomial,
  formal power series, and analytic germ multiplicities and their exact comparison and additivity.
- `SingularityTheory.ZariskiMultiplicityConjectureAt`,
  `SingularityTheory.ZariskiMultiplicityConjecture`,
  `SingularityTheory.mvPolynomialMultiplicity_eq_of_zariskiMultiplicityConjectureAt`,
  `SingularityTheory.equimultiplicity_family_of_zariskiMultiplicityConjectureAt`: proved under
  standard Lean axioms, `Prop`
  predicates for Zariski's multiplicity conjecture and conditional equimultiplicity corollaries.
- `SingularityTheory.hasSameTopologicalType_sq_cube_and_multiplicity_ne`,
  `SingularityTheory.hasSameTopologicalType_sq_cube_dim_one`,
  `SingularityTheory.analyticMultiplicity_eq_one_iff_of_c1_contact`,
  `SingularityTheory.analyticMultiplicity_eq_one_iff_of_c1_diffeomorph`,
  `SingularityTheory.univariate_squarefree_coeff_one_ne_zero_and_eq`,
  `SingularityTheory.zariskiMultiplicityConjectureAt_zero`,
  `SingularityTheory.zariskiMultiplicityConjectureAt_one`,
  `SingularityTheory.smoothGermPoly_multiplicity_and_squarefree`,
  `SingularityTheory.ordinaryNodePoly_multiplicity_and_squarefree`,
  `SingularityTheory.ordinaryCuspPoly_multiplicity_and_squarefree`: unconditional theorems under
  standard Lean axioms, sharpness counterexamples, and `[Nontrivial]` singularity witnesses.
-/

public section

open Filter Function Metric Set Topology TauCeti TauCeti.analyticGerms

namespace SingularityTheory

/-! ### 1. Local Embedded Topological Equivalence of Hypersurface Germs -/

section TopologicalEquivalence

private def partialHomeomorphTrans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : PartialHomeomorph X Y) (e' : PartialHomeomorph Y Z) :
    PartialHomeomorph X Z where
  toPartialEquiv := e.toPartialEquiv.trans e'.toPartialEquiv
  continuousOn_toFun := e'.continuousOn.comp (e.continuousOn.mono inter_subset_left) fun _ hx ↦ hx.2
  continuousOn_invFun := e.continuousOn_symm.comp (e'.continuousOn_symm.mono inter_subset_left)
    fun _ hx ↦ hx.2

private def partialHomeomorphRestr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : PartialHomeomorph X Y) (s : Set X) : PartialHomeomorph X Y where
  toFun := e
  invFun := e.symm
  source := e.source ∩ s
  target := e.target ∩ e.symm ⁻¹' s
  map_source' _ hx := ⟨e.map_source hx.1, by rw [mem_preimage, e.left_inv hx.1]; exact hx.2⟩
  map_target' _ hy := ⟨e.map_target hy.1, hy.2⟩
  left_inv' _ hx := e.left_inv hx.1
  right_inv' _ hy := e.right_inv hy.1
  continuousOn_toFun := e.continuousOn.mono inter_subset_left
  continuousOn_invFun := e.continuousOn_symm.mono inter_subset_left

private lemma target_mem_nhds_of_source_mem_nhds {n : ℕ}
    {Φ : PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)}
    (hs : Φ.source ∈ 𝓝 (0 : Fin n → ℂ)) (h0 : Φ 0 = 0) :
    Φ.target ∈ 𝓝 (0 : Fin n → ℂ) := by
  have h0int : (0 : Fin n → ℂ) ∈ interior Φ.source := mem_interior_iff_mem_nhds.mpr hs
  have hopen : IsOpen (Φ '' interior Φ.source) :=
    isOpen_interior.image_of_continuousOn_of_injOn (E := Fin n → ℂ) (F := Fin n → ℂ)
      (Φ.continuousOn.mono interior_subset) (Φ.injOn.mono interior_subset) rfl
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨0, h0int, h0⟩)
    ((image_mono interior_subset).trans (subset_of_eq Φ.image_source_eq_target))

/-- **Local embedded topological equivalence** of complex hypersurface germs
$f, g \colon (\mathbb{C}^n, 0) \to \mathbb{C}$: there exists a `PartialHomeomorph`
$\Phi \colon \mathbb{C}^n \to \mathbb{C}^n$ defined on neighborhoods of $0$ with $\Phi(0) = 0$
such that $f(x) = 0 \iff g(\Phi(x)) = 0$ for all $x \in \Phi.\mathrm{source}$. -/
def HasSameTopologicalType {n : ℕ} (f g : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ Φ : PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
    Φ.source ∈ 𝓝 0 ∧ Φ.target ∈ 𝓝 0 ∧ Φ 0 = 0 ∧ ∀ x ∈ Φ.source, f x = 0 ↔ g (Φ x) = 0

/-- Definitional unfolding of `HasSameTopologicalType`. -/
theorem hasSameTopologicalType_def {n : ℕ} (f g : (Fin n → ℂ) → ℂ) :
    HasSameTopologicalType f g =
      ∃ Φ : PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
        Φ.source ∈ 𝓝 0 ∧ Φ.target ∈ 𝓝 0 ∧ Φ 0 = 0 ∧
          ∀ x ∈ Φ.source, f x = 0 ↔ g (Φ x) = 0 := by rfl

/-- Characterization of `HasSameTopologicalType` via `PartialHomeomorph` neighborhoods of `0`. -/
@[grind =]
theorem hasSameTopologicalType_iff {n : ℕ} {f g : (Fin n → ℂ) → ℂ} :
    HasSameTopologicalType f g ↔
      ∃ Φ : PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
        Φ.source ∈ 𝓝 0 ∧ Φ.target ∈ 𝓝 0 ∧ Φ 0 = 0 ∧
          ∀ x ∈ Φ.source, f x = 0 ↔ g (Φ x) = 0 := Iff.rfl

/-- By Brouwer's invariance of domain in $\mathbb{C}^n$, `Φ.source ∈ 𝓝 0` (which implies
`0 ∈ Φ.source`) and `Φ 0 = 0` automatically yield `Φ.target ∈ 𝓝 0`. -/
theorem hasSameTopologicalType_iff_source_mem_nhds {n : ℕ} {f g : (Fin n → ℂ) → ℂ} :
    HasSameTopologicalType f g ↔
      ∃ Φ : PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
        Φ.source ∈ 𝓝 0 ∧ Φ 0 = 0 ∧ ∀ x ∈ Φ.source, f x = 0 ↔ g (Φ x) = 0 :=
  ⟨fun ⟨Φ, hs, _, h0, hfg⟩ ↦ ⟨Φ, hs, h0, hfg⟩,
    fun ⟨Φ, hs, h0, hfg⟩ ↦ ⟨Φ, hs, target_mem_nhds_of_source_mem_nhds hs h0, h0, hfg⟩⟩

/-- Characterization of `HasSameTopologicalType` via `OpenPartialHomeomorph`s fixing `0`. -/
theorem hasSameTopologicalType_iff_openPartialHomeomorph {n : ℕ} {f g : (Fin n → ℂ) → ℂ} :
    HasSameTopologicalType f g ↔
      ∃ Φ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
        0 ∈ Φ.source ∧ Φ 0 = 0 ∧ ∀ x ∈ Φ.source, f x = 0 ↔ g (Φ x) = 0 := by
  refine ⟨fun ⟨Φ, hs, _, h0, hfg⟩ ↦ ?_, fun ⟨Φ, h0s, h0, hfg⟩ ↦ ?_⟩
  · set U := interior Φ.source
    have hVo : IsOpen (Φ '' U) := isOpen_interior.image_of_continuousOn_of_injOn (E := Fin n → ℂ)
      (F := Fin n → ℂ) (Φ.continuousOn.mono interior_subset) (Φ.injOn.mono interior_subset) rfl
    have heq : Φ '' U = Φ.target ∩ Φ.symm ⁻¹' U :=
      Φ.image_eq_target_inter_inv_preimage interior_subset
    refine ⟨{ toPartialHomeomorph := partialHomeomorphRestr Φ U
              open_source := by
                change IsOpen (Φ.source ∩ U)
                rw [inter_eq_self_of_subset_right interior_subset]; exact isOpen_interior
              open_target := by change IsOpen (Φ.target ∩ Φ.symm ⁻¹' U); rwa [← heq] },
      ⟨mem_of_mem_nhds hs, mem_interior_iff_mem_nhds.mpr hs⟩, h0, fun x hx ↦ hfg x hx.1⟩
  · exact hasSameTopologicalType_iff_source_mem_nhds.mpr
      ⟨Φ.toPartialHomeomorph, Φ.open_source.mem_nhds h0s, h0, hfg⟩

/-- Filter-germ characterization of `HasSameTopologicalType`. -/
theorem hasSameTopologicalType_iff_eventually {n : ℕ} {f g : (Fin n → ℂ) → ℂ} :
    HasSameTopologicalType f g ↔
      ∃ Φ : PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
        Φ.source ∈ 𝓝 0 ∧ Φ 0 = 0 ∧ ∀ᶠ x in 𝓝 0, (f x = 0 ↔ g (Φ x) = 0) := by
  refine ⟨fun ⟨Φ, hs, _, h0, hfg⟩ ↦ ⟨Φ, hs, h0, Filter.eventually_of_mem hs hfg⟩, ?_⟩
  rintro ⟨Φ, hs, h0, hev⟩
  exact hasSameTopologicalType_iff_source_mem_nhds.mpr
    ⟨partialHomeomorphRestr Φ {x | f x = 0 ↔ g (Φ x) = 0}, Filter.inter_mem hs hev, h0,
      fun _ hx ↦ hx.2⟩

/-- Reflexivity of `HasSameTopologicalType` via `PartialHomeomorph.refl`. -/
@[refl]
theorem HasSameTopologicalType.refl {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    HasSameTopologicalType f f :=
  ⟨PartialHomeomorph.refl _, univ_mem, univ_mem, rfl, fun _ _ ↦ Iff.rfl⟩

/-- Symmetry of `HasSameTopologicalType` via `PartialHomeomorph.symm`. -/
@[symm]
theorem HasSameTopologicalType.symm {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (h : HasSameTopologicalType f g) : HasSameTopologicalType g f := by
  obtain ⟨Φ, hs, ht, h0, hfg⟩ := h
  refine ⟨Φ.symm, ht, hs, by simpa [h0] using Φ.left_inv (mem_of_mem_nhds hs), fun y hy ↦ ?_⟩
  rw [hfg (Φ.symm y) (Φ.map_target hy), Φ.right_inv hy]

/-- Transitivity of `HasSameTopologicalType` via local composition of `PartialHomeomorph`s. -/
@[trans]
theorem HasSameTopologicalType.trans {n : ℕ} {f g h : (Fin n → ℂ) → ℂ}
    (hfg : HasSameTopologicalType f g) (hgh : HasSameTopologicalType g h) :
    HasSameTopologicalType f h := by
  obtain ⟨Φ, hΦs, _, hΦ0, h₁⟩ := hfg
  obtain ⟨Ψ, hΨs, _, hΨ0, h₂⟩ := hgh
  have hpre : Φ ⁻¹' Ψ.source ∈ 𝓝 (0 : Fin n → ℂ) :=
    (Φ.continuousOn.continuousAt hΦs).preimage_mem_nhds (hΦ0.symm ▸ hΨs)
  exact hasSameTopologicalType_iff_source_mem_nhds.mpr
    ⟨partialHomeomorphTrans Φ Ψ, Filter.inter_mem hΦs hpre,
      show Ψ (Φ 0) = 0 by rw [hΦ0, hΨ0], fun x hx ↦ (h₁ x hx.1).trans (h₂ (Φ x) hx.2)⟩

/-- `HasSameTopologicalType` is an equivalence relation on `(Fin n → ℂ) → ℂ`. -/
theorem hasSameTopologicalType_equivalence (n : ℕ) :
    Equivalence (HasSameTopologicalType (n := n)) :=
  ⟨HasSameTopologicalType.refl, HasSameTopologicalType.symm, HasSameTopologicalType.trans⟩

/-- `HasSameTopologicalType` respects eventual equality of functions at `0`. -/
theorem HasSameTopologicalType.congr {n : ℕ} {f₁ f₂ g₁ g₂ : (Fin n → ℂ) → ℂ}
    (hf : f₁ =ᶠ[𝓝 0] f₂) (hg : g₁ =ᶠ[𝓝 0] g₂) (h : HasSameTopologicalType f₁ g₁) :
    HasSameTopologicalType f₂ g₂ := by
  obtain ⟨Φ, hs, h0, hev⟩ := hasSameTopologicalType_iff_eventually.mp h
  have hgΦ := (Φ.continuousOn.continuousAt hs).tendsto.eventually (h0.symm ▸ hg)
  refine hasSameTopologicalType_iff_eventually.mpr ⟨Φ, hs, h0, ?_⟩
  filter_upwards [hev, hf, hgΦ] with x hx hfx hgx
  rw [← hfx, hx, hgx]

/-- Precomposing with a `PartialHomeomorph` fixing `0` preserves topological type. -/
theorem HasSameTopologicalType.comp_partialHomeomorph {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (Φ : PartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)) (hs : Φ.source ∈ 𝓝 0) (h0 : Φ 0 = 0) :
    HasSameTopologicalType (f ∘ Φ) f :=
  hasSameTopologicalType_iff_source_mem_nhds.mpr ⟨Φ, hs, h0, fun _ _ ↦ Iff.rfl⟩

/-- Precomposing with a global `Homeomorph` fixing `0` preserves topological type. -/
theorem HasSameTopologicalType.comp_homeomorph {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (Φ : (Fin n → ℂ) ≃ₜ (Fin n → ℂ)) (h0 : Φ 0 = 0) :
    HasSameTopologicalType (f ∘ Φ) f :=
  HasSameTopologicalType.comp_partialHomeomorph f Φ.toPartialHomeomorph univ_mem h0

/-- Multiplying on the left by a function eventually nonvanishing near `0` preserves topological
type. -/
theorem HasSameTopologicalType.mul_left_of_eventually_ne_zero {n : ℕ}
    {u f : (Fin n → ℂ) → ℂ} (hu : ∀ᶠ x in 𝓝 0, u x ≠ 0) :
    HasSameTopologicalType (u * f) f := by
  refine hasSameTopologicalType_iff_eventually.mpr ⟨PartialHomeomorph.refl _, univ_mem, rfl, ?_⟩
  filter_upwards [hu] with x hux using mul_eq_zero.trans (or_iff_right hux)

/-- Multiplying `f` and `g` by locally nonvanishing functions (units in the local germ ring)
preserves `HasSameTopologicalType`. -/
theorem HasSameTopologicalType.mul_unit {n : ℕ} {u v f g : (Fin n → ℂ) → ℂ}
    (hu : ∀ᶠ x in 𝓝 0, u x ≠ 0) (hv : ∀ᶠ x in 𝓝 0, v x ≠ 0) (h : HasSameTopologicalType f g) :
    HasSameTopologicalType (u * f) (v * g) :=
  (HasSameTopologicalType.mul_left_of_eventually_ne_zero hu).trans
    (h.trans (HasSameTopologicalType.mul_left_of_eventually_ne_zero hv).symm)

/-- Nonzero scalar multiplication preserves embedded topological type. -/
@[simp]
theorem hasSameTopologicalType_const_mul_iff {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    {f g : (Fin n → ℂ) → ℂ} :
    HasSameTopologicalType (fun x ↦ c * f x) g ↔ HasSameTopologicalType f g := by
  have hmul : HasSameTopologicalType (fun x ↦ c * f x) f :=
    HasSameTopologicalType.mul_left_of_eventually_ne_zero (u := fun _ ↦ c) (.of_forall fun _ ↦ hc)
  exact ⟨hmul.symm.trans, hmul.trans⟩

/-- Vanishing at the origin is invariant under `HasSameTopologicalType`. -/
theorem HasSameTopologicalType.eval_zero_iff {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (h : HasSameTopologicalType f g) : f 0 = 0 ↔ g 0 = 0 := by
  obtain ⟨Φ, hs, _, h0, hfg⟩ := h
  simpa [h0] using hfg 0 (mem_of_mem_nhds hs)

/-- Identical vanishing near `0` is invariant under `HasSameTopologicalType`. -/
theorem HasSameTopologicalType.eventuallyEq_zero_iff {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (h : HasSameTopologicalType f g) : (f =ᶠ[𝓝 0] 0) ↔ (g =ᶠ[𝓝 0] 0) := by
  have haux {a b : (Fin n → ℂ) → ℂ} (hab : HasSameTopologicalType a b) (hb : b =ᶠ[𝓝 0] 0) :
      a =ᶠ[𝓝 0] 0 := by
    obtain ⟨Φ, hs, _, h0, hfg⟩ := hab
    filter_upwards [hs, (Φ.continuousOn.continuousAt hs).tendsto.eventually (h0.symm ▸ hb)]
      with x hx hbx using (hfg x hx).mpr hbx
  exact ⟨haux h.symm, haux h⟩

end TopologicalEquivalence

/-! ### 2. Polynomial, Power Series, and Analytic Germ Multiplicity at `0` -/

section Multiplicity

/-- The **local multiplicity at `0`** of $P \in \mathbb{C}[z_0, \dots, z_{n-1}]$, defined via
`MvPolynomial.toMvPowerSeries` and `MvPowerSeries.order` (`⊤` iff `P = 0`). -/
noncomputable def mvPolynomialMultiplicity {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : ℕ∞ :=
  (P : MvPowerSeries (Fin n) ℂ).order

/-- Definitional unfolding of `mvPolynomialMultiplicity` via `MvPolynomial.toMvPowerSeries`. -/
theorem mvPolynomialMultiplicity_def {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    mvPolynomialMultiplicity P = P.toMvPowerSeries.order := by rfl

/-- The zero polynomial has local multiplicity `⊤`. -/
@[simp]
theorem mvPolynomialMultiplicity_zero (n : ℕ) :
    mvPolynomialMultiplicity (0 : MvPolynomial (Fin n) ℂ) = ⊤ := by simp [mvPolynomialMultiplicity]

/-- Guarded `⊤` characterization: `mvPolynomialMultiplicity P = ⊤` if and only if `P = 0`. -/
@[simp, grind =]
theorem mvPolynomialMultiplicity_eq_top_iff {n : ℕ} {P : MvPolynomial (Fin n) ℂ} :
    mvPolynomialMultiplicity P = ⊤ ↔ P = 0 := by
  rw [mvPolynomialMultiplicity, MvPowerSeries.order_eq_top_iff, MvPolynomial.coe_eq_zero_iff]

/-- Equivalently, `mvPolynomialMultiplicity P ≠ ⊤` if and only if `P ≠ 0`. -/
theorem mvPolynomialMultiplicity_ne_top_iff {n : ℕ} {P : MvPolynomial (Fin n) ℂ} :
    mvPolynomialMultiplicity P ≠ ⊤ ↔ P ≠ 0 := mvPolynomialMultiplicity_eq_top_iff.not

/-- The constant polynomial `1` has multiplicity `0` at the origin. -/
@[simp]
theorem mvPolynomialMultiplicity_one (n : ℕ) :
    mvPolynomialMultiplicity (1 : MvPolynomial (Fin n) ℂ) = 0 := by
  rw [mvPolynomialMultiplicity, MvPolynomial.coe_one]; exact MvPowerSeries.weightedOrder_one _

/-- A nonzero constant `C c` (`c ≠ 0`) has multiplicity `0` at the origin. -/
theorem mvPolynomialMultiplicity_C_of_ne_zero {n : ℕ} {c : ℂ} (hc : c ≠ 0) :
    mvPolynomialMultiplicity (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) = 0 := by
  rw [mvPolynomialMultiplicity, ← MvPolynomial.monomial_zero', MvPolynomial.coe_monomial,
    MvPowerSeries.order_monomial_of_ne_zero hc, map_zero, Nat.cast_zero]

/-- Each coordinate variable `X i` has multiplicity `1` at the origin. -/
@[simp]
theorem mvPolynomialMultiplicity_X {n : ℕ} (i : Fin n) :
    mvPolynomialMultiplicity (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) = 1 := by
  rw [mvPolynomialMultiplicity, MvPolynomial.X, MvPolynomial.coe_monomial,
    MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single, Nat.cast_one]

/-- Multiplicativity of polynomial multiplicity at the origin. -/
@[simp]
theorem mvPolynomialMultiplicity_mul {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) :
    mvPolynomialMultiplicity (P * Q) =
      mvPolynomialMultiplicity P + mvPolynomialMultiplicity Q := by
  rw [mvPolynomialMultiplicity, MvPolynomial.coe_mul, MvPowerSeries.order_mul]; rfl

/-- Power law for polynomial multiplicity at the origin. -/
@[simp]
theorem mvPolynomialMultiplicity_pow {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    mvPolynomialMultiplicity (P ^ k) = k • mvPolynomialMultiplicity P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mvPolynomialMultiplicity_mul, ih, succ_nsmul']

/-- Positive polynomial multiplicity at `0` is equivalent to vanishing at `0`. -/
@[simp, grind =]
theorem one_le_mvPolynomialMultiplicity_iff {n : ℕ} {P : MvPolynomial (Fin n) ℂ} :
    1 ≤ mvPolynomialMultiplicity P ↔ MvPolynomial.eval 0 P = 0 := by
  rw [mvPolynomialMultiplicity, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

/-- Polynomial evaluation `(z : Fin n → ℂ) ↦ MvPolynomial.eval z P` is holomorphic at every `c`. -/
theorem analyticAt_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (c : Fin n → ℂ) : AnalyticAt ℂ (fun z ↦ MvPolynomial.eval z P) c := by
  apply P.induction_on (fun a ↦ ?_) (fun p q hp hq ↦ ?_) fun p i hp ↦ ?_
  · simp_rw [MvPolynomial.eval_C]; exact analyticAt_const
  · simp_rw [map_add]; exact hp.add hq
  · simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt c)

/-- Canonical `ℂ`-algebra homomorphism sending `MvPolynomial (Fin n) ℂ` to `analyticGerms ℂ 0`. -/
noncomputable def mvPolynomialToGerm (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ) where
  toFun P := ofAnalyticAt (fun z ↦ MvPolynomial.eval z P) (analyticAt_eval_mvPolynomial P 0)
  map_zero' := Subtype.ext <| by
    rw [coe_ofAnalyticAt, Subring.coe_zero]; exact Germ.coe_eq.2 (.of_forall fun _ ↦ by simp)
  map_one' := Subtype.ext <| by
    rw [coe_ofAnalyticAt, Subring.coe_one]; exact Germ.coe_eq.2 (.of_forall fun _ ↦ by simp)
  map_add' P Q := Subtype.ext <| by
    rw [coe_ofAnalyticAt, Subring.coe_add, coe_ofAnalyticAt, coe_ofAnalyticAt, ← Germ.coe_add]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ map_add _ P Q)
  map_mul' P Q := Subtype.ext <| by
    rw [coe_ofAnalyticAt, Subring.coe_mul, coe_ofAnalyticAt, coe_ofAnalyticAt, ← Germ.coe_mul]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ map_mul _ P Q)
  commutes' c := Subtype.ext <| by
    rw [coe_ofAnalyticAt, coe_algebraMap]; exact Germ.coe_eq.2 (.of_forall fun _ ↦ by simp)

/-- Unfolding of `mvPolynomialToGerm`. -/
theorem mvPolynomialToGerm_apply {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    mvPolynomialToGerm n P = ofAnalyticAt (fun z ↦ MvPolynomial.eval z P)
      (analyticAt_eval_mvPolynomial P 0) := by rfl

/-- Evaluating `mvPolynomialToGerm n P` at `0` agrees with `MvPolynomial.eval 0 P`. -/
@[simp]
theorem eval_mvPolynomialToGerm {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    eval 0 (mvPolynomialToGerm n P) = MvPolynomial.eval 0 P := by
  rw [mvPolynomialToGerm_apply, eval_ofAnalyticAt]

/-- The **local multiplicity** of an analytic germ $\varphi \in \mathcal{O}_{\mathbb{C}^n, 0}$,
defined as `(Ideal.span {φ}).localOrder` in `ℕ∞` (`⊤` iff $\varphi = 0$). -/
noncomputable def germMultiplicity {n : ℕ} (φ : analyticGerms ℂ (0 : Fin n → ℂ)) : ℕ∞ :=
  (Ideal.span {φ}).localOrder

/-- Definitional unfolding of `germMultiplicity`. -/
theorem germMultiplicity_def {n : ℕ} (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    germMultiplicity φ = (Ideal.span {φ}).localOrder := by rfl

/-- The **local multiplicity at `0`** of $f \colon \mathbb{C}^n \to \mathbb{C}$, defined as
`germMultiplicity [f]_0` when `AnalyticAt ℂ f 0` and `0` otherwise. -/
noncomputable def analyticMultiplicity {n : ℕ} (f : (Fin n → ℂ) → ℂ) : ℕ∞ :=
  @dite _ (AnalyticAt ℂ f 0) (Classical.propDecidable _)
    (fun hf ↦ germMultiplicity (ofAnalyticAt f hf)) (fun _ ↦ 0)

/-- Unfolding of `analyticMultiplicity` under `AnalyticAt ℂ f 0`. -/
@[simp, grind =]
theorem analyticMultiplicity_of_analyticAt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    analyticMultiplicity f = germMultiplicity (ofAnalyticAt f hf) := by
  simp [analyticMultiplicity, hf]

/-- Guarded fallback of `analyticMultiplicity` when `¬ AnalyticAt ℂ f 0`. -/
@[simp]
theorem analyticMultiplicity_of_not_analyticAt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : ¬ AnalyticAt ℂ f 0) : analyticMultiplicity f = 0 := by
  simp [analyticMultiplicity, hf]

/-- `germMultiplicity 0 = ⊤`. -/
@[simp]
theorem germMultiplicity_zero (n : ℕ) :
    germMultiplicity (0 : analyticGerms ℂ (0 : Fin n → ℂ)) = ⊤ := by simp [germMultiplicity]

/-- Guarded `⊤` characterization on germs: `germMultiplicity φ = ⊤` iff `φ = 0`. -/
@[simp, grind =]
theorem germMultiplicity_eq_top_iff {n : ℕ} {φ : analyticGerms ℂ (0 : Fin n → ℂ)} :
    germMultiplicity φ = ⊤ ↔ φ = 0 := by
  rw [germMultiplicity, Ideal.localOrder_eq_top_iff_eq_bot, Ideal.span_singleton_eq_bot]

/-- Threshold characterization of `germMultiplicity`: `(k : ℕ∞) ≤ germMultiplicity φ` iff
`φ ∈ maximalIdeal ^ k`. -/
@[simp, grind =]
theorem natCast_le_germMultiplicity_iff {n : ℕ} {φ : analyticGerms ℂ (0 : Fin n → ℂ)} (k : ℕ) :
    (k : ℕ∞) ≤ germMultiplicity φ ↔
      φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k := by
  rw [germMultiplicity, Ideal.natCast_le_localOrder_iff, Ideal.span_singleton_le_iff_mem]

/-- A germ has multiplicity `0` iff it is a unit (`eval 0 φ ≠ 0`). -/
@[simp, grind =]
theorem germMultiplicity_eq_zero_iff {n : ℕ} {φ : analyticGerms ℂ (0 : Fin n → ℂ)} :
    germMultiplicity φ = 0 ↔ eval 0 φ ≠ 0 := by
  rw [germMultiplicity, Ideal.localOrder_eq_zero_iff, Ideal.span_singleton_eq_top,
    analyticGerms.isUnit_iff]

/-- Positive germ multiplicity is equivalent to vanishing at `0` (`φ ∈ maximalIdeal`). -/
@[simp, grind =]
theorem one_le_germMultiplicity_iff {n : ℕ} {φ : analyticGerms ℂ (0 : Fin n → ℂ)} :
    1 ≤ germMultiplicity φ ↔ eval 0 φ = 0 := by
  rw [← Nat.cast_one, natCast_le_germMultiplicity_iff, pow_one, mem_maximalIdeal_iff]

/-- Exact finite-value characterization of `germMultiplicity`. -/
theorem germMultiplicity_eq_natCast_iff {n : ℕ} {φ : analyticGerms ℂ (0 : Fin n → ℂ)} {k : ℕ} :
    germMultiplicity φ = (k : ℕ∞) ↔
      φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k ∧
        φ ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ (k + 1) := by
  rw [← natCast_le_germMultiplicity_iff, ← natCast_le_germMultiplicity_iff]
  refine ⟨fun h ↦ ⟨h ▸ le_rfl, ?_⟩, fun ⟨hle, hnot⟩ ↦ le_antisymm ?_ hle⟩
  · rw [h, Nat.cast_le]; omega
  · contrapose! hnot; exact Order.add_one_le_of_lt hnot

/-- Jet characterization of `analyticMultiplicity` via `iteratedFDeriv ℂ` at `0`. -/
theorem analyticMultiplicity_eq_natCast_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) {k : ℕ} :
    analyticMultiplicity f = (k : ℕ∞) ↔
      (∀ j < k, iteratedFDeriv ℂ j f 0 = 0) ∧ iteratedFDeriv ℂ k f 0 ≠ 0 := by
  rw [analyticMultiplicity_of_analyticAt hf, germMultiplicity_eq_natCast_iff,
    hf.ofAnalyticAt_mem_maximalIdeal_pow_iff k, hf.ofAnalyticAt_mem_maximalIdeal_pow_iff (k + 1)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hk ↦ h2 fun j hj ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun hall ↦ h2 (hall k (Nat.lt_succ_self k))⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact h1 j hlt
  · exact hk

/-- Guarded `⊤` characterization of `analyticMultiplicity` under `AnalyticAt ℂ f 0`. -/
theorem analyticMultiplicity_eq_top_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticMultiplicity f = ⊤ ↔ f =ᶠ[𝓝 0] 0 := by
  rw [analyticMultiplicity_of_analyticAt hf, germMultiplicity_eq_top_iff, ← ofAnalyticAt_zero,
    ofAnalyticAt_eq_ofAnalyticAt_iff]

/-- Multiplicity `1` characterization for holomorphic germs (`eval 0 φ = 0` and
`germFDeriv 0 φ ≠ 0`). -/
theorem germMultiplicity_eq_one_iff {n : ℕ} {φ : analyticGerms ℂ (0 : Fin n → ℂ)} :
    germMultiplicity φ = 1 ↔ eval 0 φ = 0 ∧ germFDeriv 0 φ ≠ 0 := by
  rw [← Nat.cast_one, germMultiplicity_eq_natCast_iff, pow_one, mem_maximalIdeal_iff,
    mem_maximalIdeal_sq_iff, not_and]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1 h0⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, fun _ ↦ h1⟩⟩

/-- Multiplicity `1` characterization for functions analytic at `0` (`f 0 = 0` and `fderiv ≠ 0`). -/
theorem analyticMultiplicity_eq_one_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticMultiplicity f = 1 ↔ f 0 = 0 ∧ fderiv ℂ f 0 ≠ 0 := by
  rw [analyticMultiplicity_of_analyticAt hf, germMultiplicity_eq_one_iff, eval_ofAnalyticAt,
    germFDeriv_ofAnalyticAt]

/-- Eventual congruence invariance of `analyticMultiplicity`. -/
theorem analyticMultiplicity_congr {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (h : f =ᶠ[𝓝 0] g) :
    analyticMultiplicity f = analyticMultiplicity g := by
  by_cases hf : AnalyticAt ℂ f 0
  · rw [analyticMultiplicity_of_analyticAt hf, analyticMultiplicity_of_analyticAt (hf.congr h),
      ofAnalyticAt_congr h]
  · rw [analyticMultiplicity_of_not_analyticAt hf,
      analyticMultiplicity_of_not_analyticAt fun hg ↦ hf (hg.congr h.symm)]

/-- `HasFPowerSeriesAt` characterization of `analyticMultiplicity` via homogeneous terms. -/
theorem HasFPowerSeriesAt.natCast_le_analyticMultiplicity_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0) (k : ℕ) :
    (k : ℕ∞) ≤ analyticMultiplicity f ↔ ∀ j < k, ∀ v : Fin n → ℂ, p j (fun _ ↦ v) = 0 := by
  have hf : AnalyticAt ℂ f 0 := ⟨p, hp⟩
  rw [analyticMultiplicity_of_analyticAt hf, natCast_le_germMultiplicity_iff,
    hf.ofAnalyticAt_mem_maximalIdeal_pow_iff]
  rcases hp with ⟨r, hball⟩
  refine ⟨fun h j hj v ↦ ?_, fun h j hj ↦ ?_⟩
  · have hfac := hball.factorial_smul v j
    rw [h j hj, zero_apply, ← Nat.cast_smul_eq_nsmul ℂ] at hfac
    exact (smul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  · ext v
    rw [hball.iteratedFDeriv_eq_sum_of_completeSpace v,
      ← (p j).iteratedFDeriv_comp_diagonal 0 v, show (fun x ↦ p j (fun _ ↦ x)) = 0 from
        funext (h j hj)]
    simp

private lemma mvPolynomial_monomial_mem_maximalIdeal_pow {n : ℕ} (d : Fin n →₀ ℕ) (c : ℂ) :
    mvPolynomialToGerm n (MvPolynomial.monomial d c) ∈
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ d.degree := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.degree_apply, Finsupp.prod, map_prod]
  refine Ideal.mul_mem_left _ _ ?_
  change _ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ ∑ i ∈ d.support, d i
  induction d.support using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, map_pow]
    refine Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ (d i)) ih
    rw [mem_maximalIdeal_iff, eval_mvPolynomialToGerm, MvPolynomial.eval_X]; rfl

private lemma mvPolynomial_mem_maximalIdeal_pow_of_le_order {n m : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (h : (m : ℕ∞) ≤ mvPolynomialMultiplicity P) :
    mvPolynomialToGerm n P ∈
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ m := by
  classical
  rw [P.as_sum, map_sum]
  refine sum_mem fun d hd ↦ ?_
  have hne : MvPowerSeries.coeff d (P : MvPowerSeries (Fin n) ℂ) ≠ 0 := by
    rwa [MvPolynomial.coeff_coe, ← MvPolynomial.mem_support_iff]
  exact Ideal.pow_le_pow_right (by exact_mod_cast h.trans (MvPowerSeries.order_le hne))
    (mvPolynomial_monomial_mem_maximalIdeal_pow d (P.coeff d))

private lemma degree_eq_of_isHomogeneous {n m : ℕ} {H : MvPolynomial (Fin n) ℂ}
    (hH : H.IsHomogeneous m) {d : Fin n →₀ ℕ} (hd : H.coeff d ≠ 0) : d.degree = m := by
  rw [Finsupp.degree_eq_weight_one]; exact hH hd

private lemma mvPolynomial_isHomogeneous_eval_smul {n m : ℕ} {H : MvPolynomial (Fin n) ℂ}
    (hH : H.IsHomogeneous m) (v : Fin n → ℂ) (ξ : ℂ) :
    MvPolynomial.eval (ξ • v) H = ξ ^ m * MvPolynomial.eval v H := by
  classical
  rw [H.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.degree = m := degree_eq_of_isHomogeneous hH (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  rw [Finsupp.degree_apply] at hdeg
  change H.coeff d * ∏ i ∈ d.support, (ξ * v i) ^ d i =
    ξ ^ m * (H.coeff d * ∏ i ∈ d.support, v i ^ d i)
  have hprod : ∏ i ∈ d.support, (ξ * v i) ^ d i =
      (∏ i ∈ d.support, ξ ^ d i) * ∏ i ∈ d.support, v i ^ d i := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _
  have hξ : ∏ i ∈ d.support, ξ ^ d i = ξ ^ m := by rw [Finset.prod_pow_eq_pow_sum]; congr 1
  rw [hprod, hξ]; ring

private lemma iteratedFDeriv_homogeneous_eval_zero {n m : ℕ} {H : MvPolynomial (Fin n) ℂ}
    (hH : H.IsHomogeneous m) (v : Fin n → ℂ) :
    iteratedFDeriv ℂ m (fun z ↦ MvPolynomial.eval z H) 0 (fun _ ↦ v) =
      (m.factorial : ℂ) • MvPolynomial.eval v H := by
  rcases analyticAt_eval_mvPolynomial H 0 with ⟨p, r, hball⟩
  set u : ℂ →L[ℂ] (Fin n → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h0 : HasFPowerSeriesAt (fun z ↦ MvPolynomial.eval z H) p (u 0) := by
    rw [map_zero]; exact hball.hasFPowerSeriesAt
  have hline : HasFPowerSeriesAt (fun ξ : ℂ ↦ MvPolynomial.eval (ξ • v) H)
      (p.compContinuousLinearMap u) 0 := h0.compContinuousLinearMap
  have hgeq : (fun ξ : ℂ ↦ MvPolynomial.eval (ξ • v) H) = fun ξ ↦ ξ ^ m * MvPolynomial.eval v H :=
    funext (mvPolynomial_isHomogeneous_eval_smul hH v)
  let q := FormalMultilinearSeries.ofScalars ℂ fun k ↦ if k = m then MvPolynomial.eval v H else 0
  have hq_rad : q.radius = ⊤ := q.radius_eq_top_of_eventually_eq_zero <|
    Filter.eventually_atTop.mpr ⟨m + 1, fun k hk ↦ by
      have hne : k ≠ m := by omega
      ext; simp [q, hne]⟩
  have hmon : HasFPowerSeriesAt (fun ξ : ℂ ↦ ξ ^ m * MvPolynomial.eval v H) q 0 := by
    refine ⟨1, ⟨hq_rad ▸ le_top, zero_lt_one, fun {y} _ ↦ ?_⟩⟩
    rw [zero_add]
    refine (hasSum_ite_eq m (y ^ m * MvPolynomial.eval v H)).congr_fun fun k ↦ ?_
    simp only [q, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    split_ifs with hkm
    · subst hkm; simp [mul_comm]
    · simp
  have hcoeff := congrArg (fun s ↦ s m (fun _ ↦ 1)) (hline.eq_formalMultilinearSeries (hgeq ▸ hmon))
  have hlhs : (p.compContinuousLinearMap u) m (fun _ ↦ 1) = p m (fun _ ↦ v) := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]; congr 1; ext; simp [u]
  have hrhs : q m (fun _ ↦ 1) = MvPolynomial.eval v H := by
    dsimp [q]; simp [FormalMultilinearSeries.ofScalars]
  rw [hlhs, hrhs] at hcoeff
  rw [← hball.factorial_smul v m, hcoeff, Nat.cast_smul_eq_nsmul]

/-- Exact equality between polynomial formal-series multiplicity and analytic germ multiplicity. -/
@[simp, grind =]
theorem germMultiplicity_mvPolynomialToGerm {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    germMultiplicity (mvPolynomialToGerm n P) = mvPolynomialMultiplicity P := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hfin : mvPolynomialMultiplicity P ≠ ⊤ := mvPolynomialMultiplicity_ne_top_iff.mpr hP
    set m := (mvPolynomialMultiplicity P).toNat
    have hm : mvPolynomialMultiplicity P = (m : ℕ∞) := (ENat.natCast_toNat hfin).symm
    rw [hm, germMultiplicity_eq_natCast_iff]
    refine ⟨mvPolynomial_mem_maximalIdeal_pow_of_le_order (hm ▸ le_rfl), fun hP_mem ↦ ?_⟩
    let H : MvPolynomial (Fin n) ℂ := MvPolynomial.homogeneousComponent m P
    let R : MvPolynomial (Fin n) ℂ := P - H
    have hH_hom : H.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m P
    have hH_ne : H ≠ 0 := by
      obtain ⟨⟨d, hd_ne, hd_deg⟩, _⟩ := MvPowerSeries.order_eq_nat.mp hm
      intro hH0; apply hd_ne; rw [MvPolynomial.coeff_coe]
      simpa [H, MvPolynomial.coeff_homogeneousComponent, hd_deg] using
        congrArg (fun Q : MvPolynomial (Fin n) ℂ ↦ Q.coeff d) hH0
    have hR_ord : ((m + 1 : ℕ) : ℕ∞) ≤ mvPolynomialMultiplicity R := by
      refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | hdeg
      · have hlt' : (d.degree : ℕ∞) < (P : MvPowerSeries (Fin n) ℂ).order := by
          change (d.degree : ℕ∞) < mvPolynomialMultiplicity P; rw [hm]; exact Nat.cast_lt.mpr hlt
        have h0 := MvPowerSeries.coeff_of_lt_order hlt'
        rw [MvPolynomial.coeff_coe] at h0; simp [h0, hlt.ne]
      · simp [hdeg]
    have hH_mem : mvPolynomialToGerm n H ∈
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ (m + 1) := by
      have hsub : H = P - R := by simp [R]
      rw [hsub, map_sub]
      exact sub_mem hP_mem (mvPolynomial_mem_maximalIdeal_pow_of_le_order hR_ord)
    have hderiv0 := (((analyticAt_eval_mvPolynomial H 0).ofAnalyticAt_mem_maximalIdeal_pow_iff
      (m + 1)).mp hH_mem) m (Nat.lt_succ_self m)
    refine hH_ne (hH_hom.eq_zero_of_forall_eval_eq_zero fun v ↦ ?_)
    have hdiag := iteratedFDeriv_homogeneous_eval_zero hH_hom v
    rw [hderiv0, zero_apply] at hdiag
    exact (smul_eq_zero.mp hdiag.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- Evaluating a multivariate polynomial as a holomorphic map has `analyticMultiplicity` equal to
its formal-series order `mvPolynomialMultiplicity`. -/
@[simp]
theorem analyticMultiplicity_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    analyticMultiplicity (fun z ↦ MvPolynomial.eval z P) = mvPolynomialMultiplicity P := by
  rw [analyticMultiplicity_of_analyticAt (analyticAt_eval_mvPolynomial P 0),
    ← mvPolynomialToGerm_apply, germMultiplicity_mvPolynomialToGerm]

/-- The evaluation map `mvPolynomialToGerm n : MvPolynomial (Fin n) ℂ →ₐ[ℂ] analyticGerms ℂ 0` is
injective. -/
theorem mvPolynomialToGerm_injective (n : ℕ) :
    Function.Injective (mvPolynomialToGerm n) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  rw [← mvPolynomialMultiplicity_eq_top_iff, ← germMultiplicity_mvPolynomialToGerm, hP,
    germMultiplicity_zero]

private lemma exists_homogeneous_jet_mvPolynomial {n k : ℕ}
    {φ : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hk : φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k) :
    ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous k ∧
      φ - mvPolynomialToGerm n P ∈
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ (k + 1) := by
  induction k generalizing φ with
  | zero =>
    refine ⟨MvPolynomial.C (eval 0 φ), MvPolynomial.isHomogeneous_C _ _, ?_⟩
    rw [zero_add, pow_one, mem_maximalIdeal_iff, map_sub, eval_mvPolynomialToGerm,
      MvPolynomial.eval_C, sub_self]
  | succ k ih =>
    rw [pow_succ'] at hk
    refine Submodule.mul_induction_on hk (fun m hm ψ hψ ↦ ?_)
      (fun x y ⟨Px, hPx_hom, hPx_rem⟩ ⟨Py, hPy_hom, hPy_rem⟩ ↦
        ⟨Px + Py, hPx_hom.add hPy_hom, by
          have hsub : x + y - mvPolynomialToGerm n (Px + Py) =
              (x - mvPolynomialToGerm n Px) + (y - mvPolynomialToGerm n Py) := by
            rw [map_add]; ring
          rw [hsub]; exact add_mem hPx_rem hPy_rem⟩)
    let b := Pi.basisFun ℂ (Fin n)
    have hm_span : m ∈ Ideal.span (Set.range fun i : Fin n ↦
        coordGerm 0 (LinearMap.toContinuousLinearMap (b.coord i))) := by
      rwa [← maximalIdeal_eq_span_coordGerm b 0]
    obtain ⟨Pψ, hPψ_hom, hPψ_rem⟩ := ih hψ
    refine Submodule.span_induction (p := fun m _ ↦ ∃ P : MvPolynomial (Fin n) ℂ,
        P.IsHomogeneous (k + 1) ∧ m * ψ - mvPolynomialToGerm n P ∈
          IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ (k + 2))
      (fun x hx ↦ ?_) ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
      (fun x y _ _ ⟨Px, hPx, hrx⟩ ⟨Py, hPy, hry⟩ ↦
        ⟨Px + Py, hPx.add hPy, by
          have hsub : (x + y) * ψ - mvPolynomialToGerm n (Px + Py) =
              (x * ψ - mvPolynomialToGerm n Px) + (y * ψ - mvPolynomialToGerm n Py) := by
            rw [map_add]; ring
          rw [hsub]; exact add_mem hrx hry⟩)
      (fun a x hx_span ⟨Px, hPx, hrx⟩ ↦ ?_) hm_span
    · obtain ⟨i, rfl⟩ := hx
      have hcoord : coordGerm (0 : Fin n → ℂ) (LinearMap.toContinuousLinearMap (b.coord i)) =
          mvPolynomialToGerm n (MvPolynomial.X i) := Subtype.ext <| by
        rw [coe_coordGerm, mvPolynomialToGerm_apply, coe_ofAnalyticAt]
        exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp [b])
      refine ⟨MvPolynomial.X i * Pψ, ?_, ?_⟩
      · simpa [add_comm 1 k] using (MvPolynomial.isHomogeneous_X ℂ i).mul hPψ_hom
      · dsimp only; rw [hcoord, map_mul, ← mul_sub, pow_succ']
        refine Ideal.mul_mem_mul ?_ hPψ_rem
        rw [mem_maximalIdeal_iff, eval_mvPolynomialToGerm, MvPolynomial.eval_X]; rfl
    · refine ⟨MvPolynomial.C (eval 0 a) * Px,
        by simpa using (MvPolynomial.isHomogeneous_C (Fin n) (eval 0 a)).mul hPx, ?_⟩
      rw [smul_eq_mul]
      have ha_sub : a - algebraMap ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (eval 0 a) ∈
          IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
        rw [mem_maximalIdeal_iff, map_sub, eval_algebraMap, sub_self]
      have hC : mvPolynomialToGerm n (MvPolynomial.C (eval 0 a)) =
          algebraMap ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (eval 0 a) :=
        (mvPolynomialToGerm n).commutes (eval 0 a)
      have hdecomp : a * x * ψ - mvPolynomialToGerm n (MvPolynomial.C (eval 0 a) * Px) =
          (a - algebraMap ℂ _ (eval 0 a)) * (x * ψ) +
            algebraMap ℂ _ (eval 0 a) * (x * ψ - mvPolynomialToGerm n Px) := by
        rw [map_mul, hC]; ring
      rw [hdecomp]
      refine add_mem ?_ (Ideal.mul_mem_left _ _ hrx)
      rw [pow_succ']
      refine Ideal.mul_mem_mul ha_sub ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul ((maximalIdeal_eq_span_coordGerm b 0).symm ▸ hx_span) hψ

/-- Multiplicativity of `germMultiplicity` on the integral domain `analyticGerms ℂ 0`. -/
@[simp]
theorem germMultiplicity_mul {n : ℕ} (φ ψ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    germMultiplicity (φ * ψ) = germMultiplicity φ + germMultiplicity ψ := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  by_cases hψ : ψ = 0
  · subst hψ; simp
  have hφ_fin : germMultiplicity φ ≠ ⊤ := germMultiplicity_eq_top_iff.not.mpr hφ
  have hψ_fin : germMultiplicity ψ ≠ ⊤ := germMultiplicity_eq_top_iff.not.mpr hψ
  set k := (germMultiplicity φ).toNat
  set l := (germMultiplicity ψ).toNat
  have hk : germMultiplicity φ = (k : ℕ∞) := (ENat.natCast_toNat hφ_fin).symm
  have hl : germMultiplicity ψ = (l : ℕ∞) := (ENat.natCast_toNat hψ_fin).symm
  rw [hk, hl, ← Nat.cast_add, germMultiplicity_eq_natCast_iff]
  obtain ⟨hφk, hφk1⟩ := germMultiplicity_eq_natCast_iff.mp hk
  obtain ⟨hψl, hψl1⟩ := germMultiplicity_eq_natCast_iff.mp hl
  refine ⟨pow_add (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))) k l ▸
    Ideal.mul_mem_mul hφk hψl, fun hmul ↦ ?_⟩
  obtain ⟨P, hP_hom, hP_rem⟩ := exists_homogeneous_jet_mvPolynomial hφk
  obtain ⟨Q, hQ_hom, hQ_rem⟩ := exists_homogeneous_jet_mvPolynomial hψl
  have hPQ_ne : P * Q ≠ 0 := mul_ne_zero (fun h0 ↦ hφk1 (by simpa [h0] using hP_rem))
    (fun h0 ↦ hψl1 (by simpa [h0] using hQ_rem))
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  have hPk : mvPolynomialToGerm n P ∈ 𝔪 ^ k := by
    have h := sub_mem hφk (Ideal.pow_le_pow_right (Nat.le_succ k) hP_rem)
    rwa [show φ - (φ - mvPolynomialToGerm n P) = mvPolynomialToGerm n P by ring] at h
  have hdiff : φ * ψ - mvPolynomialToGerm n (P * Q) ∈ 𝔪 ^ (k + l + 1) := by
    rw [show φ * ψ - mvPolynomialToGerm n (P * Q) = (φ - mvPolynomialToGerm n P) * ψ +
      mvPolynomialToGerm n P * (ψ - mvPolynomialToGerm n Q) by rw [map_mul]; ring]
    refine add_mem ?_ ?_
    · rw [show k + l + 1 = (k + 1) + l by omega, pow_add]; exact Ideal.mul_mem_mul hP_rem hψl
    · rw [show k + l + 1 = k + (l + 1) by omega, pow_add]; exact Ideal.mul_mem_mul hPk hQ_rem
  have hPQ_mem : mvPolynomialToGerm n (P * Q) ∈ 𝔪 ^ (k + l + 1) := by
    have h := sub_mem hmul hdiff
    rwa [show φ * ψ - (φ * ψ - mvPolynomialToGerm n (P * Q)) =
      mvPolynomialToGerm n (P * Q) by ring] at h
  have hle : ((k + l + 1 : ℕ) : ℕ∞) ≤ mvPolynomialMultiplicity (P * Q) := by
    rw [← germMultiplicity_mvPolynomialToGerm]
    exact (natCast_le_germMultiplicity_iff (k + l + 1)).mpr hPQ_mem
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hPQ_ne
  have hd_deg : d.degree = k + l :=
    degree_eq_of_isHomogeneous (hP_hom.mul hQ_hom) (MvPolynomial.mem_support_iff.mp hd)
  have hbad := hle.trans (hd_deg ▸ MvPowerSeries.order_le
    (by rwa [MvPolynomial.coeff_coe, ← MvPolynomial.mem_support_iff]))
  norm_cast at hbad; omega

/-- Multiplicativity of `analyticMultiplicity` for functions analytic at `0`. -/
theorem analyticMultiplicity_mul {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticMultiplicity (f * g) = analyticMultiplicity f + analyticMultiplicity g := by
  rw [analyticMultiplicity_of_analyticAt (hf.mul hg), ofAnalyticAt_mul, germMultiplicity_mul,
    analyticMultiplicity_of_analyticAt hf, analyticMultiplicity_of_analyticAt hg]

/-- Multiplying an analytic function by a locally nonvanishing analytic unit at `0` leaves
`analyticMultiplicity` unchanged. -/
theorem analyticMultiplicity_mul_of_ne_zero {n : ℕ} {u f : (Fin n → ℂ) → ℂ}
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) (hf : AnalyticAt ℂ f 0) :
    analyticMultiplicity (u * f) = analyticMultiplicity f := by
  rw [analyticMultiplicity_mul hu hf, analyticMultiplicity_of_analyticAt hu,
    germMultiplicity_eq_zero_iff.mpr (by rwa [eval_ofAnalyticAt]), zero_add]

end Multiplicity

/-! ### 3. The Open Zariski Multiplicity Conjecture and Conditional Consequences -/

section Conjecture

/-- **Zariski's Multiplicity Conjecture in dimension `n`**: any two reduced
(`Squarefree` in `analyticGerms ℂ 0`) holomorphic germs $f, g \colon (\mathbb{C}^n, 0) \to
(\mathbb{C}, 0)$ with the same embedded topological type (`HasSameTopologicalType f g`) have equal
multiplicity at the origin (`analyticMultiplicity f = analyticMultiplicity g`). -/
def ZariskiMultiplicityConjectureAt (n : ℕ) : Prop :=
  ∀ (f g : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0),
    Squarefree (ofAnalyticAt f hf) → Squarefree (ofAnalyticAt g hg) →
      f 0 = 0 → g 0 = 0 → HasSameTopologicalType f g →
        analyticMultiplicity f = analyticMultiplicity g

/-- Definitional unfolding of `ZariskiMultiplicityConjectureAt`. -/
theorem zariskiMultiplicityConjectureAt_def (n : ℕ) :
    ZariskiMultiplicityConjectureAt n =
      ∀ (f g : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0),
        Squarefree (ofAnalyticAt f hf) → Squarefree (ofAnalyticAt g hg) →
          f 0 = 0 → g 0 = 0 → HasSameTopologicalType f g →
            analyticMultiplicity f = analyticMultiplicity g := by rfl

/-- Characterization of `ZariskiMultiplicityConjectureAt n` in terms of `germMultiplicity`. -/
@[grind =]
theorem zariskiMultiplicityConjectureAt_iff {n : ℕ} :
    ZariskiMultiplicityConjectureAt n ↔
      ∀ (f g : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0),
        Squarefree (ofAnalyticAt f hf) → Squarefree (ofAnalyticAt g hg) →
          f 0 = 0 → g 0 = 0 → HasSameTopologicalType f g →
            germMultiplicity (ofAnalyticAt f hf) = germMultiplicity (ofAnalyticAt g hg) := by
  refine ⟨fun h f g hf hg hfs hgs hf0 hg0 htop ↦ ?_,
    fun h f g hf hg hfs hgs hf0 hg0 htop ↦ ?_⟩
  · rw [← analyticMultiplicity_of_analyticAt hf, ← analyticMultiplicity_of_analyticAt hg]
    exact h f g hf hg hfs hgs hf0 hg0 htop
  · rw [analyticMultiplicity_of_analyticAt hf, analyticMultiplicity_of_analyticAt hg]
    exact h f g hf hg hfs hgs hf0 hg0 htop

/-- **Global Zariski Multiplicity Conjecture** across all complex dimensions $n \in \mathbb{N}$:
every complex dimension satisfies `ZariskiMultiplicityConjectureAt n`. -/
def ZariskiMultiplicityConjecture : Prop :=
  ∀ n : ℕ, ZariskiMultiplicityConjectureAt n

/-- Definitional unfolding of `ZariskiMultiplicityConjecture`. -/
theorem zariskiMultiplicityConjecture_def :
    ZariskiMultiplicityConjecture = ∀ n : ℕ, ZariskiMultiplicityConjectureAt n := by rfl

/-- Characterization of `ZariskiMultiplicityConjecture`. -/
@[grind =]
theorem zariskiMultiplicityConjecture_iff :
    ZariskiMultiplicityConjecture ↔ ∀ n : ℕ, ZariskiMultiplicityConjectureAt n := Iff.rfl

/-- Conditional polynomial specialization of `ZariskiMultiplicityConjectureAt n`. -/
theorem mvPolynomialMultiplicity_eq_of_zariskiMultiplicityConjectureAt {n : ℕ}
    (hZ : ZariskiMultiplicityConjectureAt n) {P Q : MvPolynomial (Fin n) ℂ}
    (hP_sq : Squarefree (mvPolynomialToGerm n P)) (hQ_sq : Squarefree (mvPolynomialToGerm n Q))
    (hP0 : MvPolynomial.eval 0 P = 0) (hQ0 : MvPolynomial.eval 0 Q = 0)
    (htop : HasSameTopologicalType (fun z ↦ MvPolynomial.eval z P)
      (fun z ↦ MvPolynomial.eval z Q)) :
    mvPolynomialMultiplicity P = mvPolynomialMultiplicity Q := by
  rw [← analyticMultiplicity_eval_mvPolynomial P, ← analyticMultiplicity_eval_mvPolynomial Q]
  exact hZ _ _ (analyticAt_eval_mvPolynomial P 0) (analyticAt_eval_mvPolynomial Q 0)
    hP_sq hQ_sq hP0 hQ0 htop

/-- Conditional family equimultiplicity: assuming `ZariskiMultiplicityConjectureAt n`, any
indexed family of reduced holomorphic germs vanishing at `0` with pairwise constant embedded
topological type has constant multiplicity. -/
theorem equimultiplicity_family_of_zariskiMultiplicityConjectureAt {n : ℕ} {ι : Type*}
    (hZ : ZariskiMultiplicityConjectureAt n) {F : ι → (Fin n → ℂ) → ℂ}
    (hF_an : ∀ t, AnalyticAt ℂ (F t) 0) (hF_sq : ∀ t, Squarefree (ofAnalyticAt (F t) (hF_an t)))
    (hF0 : ∀ t, F t 0 = 0) (htop : ∀ s t, HasSameTopologicalType (F s) (F t)) (s t : ι) :
    analyticMultiplicity (F s) = analyticMultiplicity (F t) :=
  hZ (F s) (F t) (hF_an s) (hF_an t) (hF_sq s) (hF_sq t) (hF0 s) (hF0 t) (htop s t)

end Conjecture

/-! ### 4. Unconditional Low-Dimensional, Smooth/`C^1`, and Sharpness Theorems -/

section UnconditionalAndSharpness

/-- **Sharpness of reducedness (`Squarefree`) in dimension `n ≥ 1`**: the monomials
$z \mapsto (z_0)^2$ and $z \mapsto (z_0)^3$ vanish at `0` and satisfy `HasSameTopologicalType` via
`PartialHomeomorph.refl`, yet their multiplicities are $2 \ne 3$. -/
theorem hasSameTopologicalType_sq_cube_and_multiplicity_ne {n : ℕ} [NeZero n] :
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let P : MvPolynomial (Fin n) ℂ := MvPolynomial.X i₀ ^ 2
    let Q : MvPolynomial (Fin n) ℂ := MvPolynomial.X i₀ ^ 3
    MvPolynomial.eval 0 P = 0 ∧ MvPolynomial.eval 0 Q = 0 ∧
      HasSameTopologicalType (fun z ↦ MvPolynomial.eval z P) (fun z ↦ MvPolynomial.eval z Q) ∧
      mvPolynomialMultiplicity P = 2 ∧ mvPolynomialMultiplicity Q = 3 ∧
      analyticMultiplicity (fun z ↦ MvPolynomial.eval z P) ≠
        analyticMultiplicity (fun z ↦ MvPolynomial.eval z Q) := by
  intro i₀ P Q
  have hP_mult : mvPolynomialMultiplicity P = 2 := by
    simp [P, mvPolynomialMultiplicity_pow, mvPolynomialMultiplicity_X]
  have hQ_mult : mvPolynomialMultiplicity Q = 3 := by
    rw [mvPolynomialMultiplicity_pow, mvPolynomialMultiplicity_X]; rfl
  refine ⟨by simp [P], by simp [Q],
    ⟨PartialHomeomorph.refl _, univ_mem, univ_mem, rfl, fun z _ ↦ by simp [P, Q, pow_eq_zero_iff]⟩,
    hP_mult, hQ_mult, ?_⟩
  rw [analyticMultiplicity_eval_mvPolynomial, analyticMultiplicity_eval_mvPolynomial,
    hP_mult, hQ_mult]; decide

/-- Dimension-`1` instance of the non-reduced counterexample: $z_0^2$ and $z_0^3$ on $\mathbb{C}^1$
satisfy `HasSameTopologicalType` via `PartialHomeomorph.refl` while having multiplicities
$2 \ne 3$. -/
theorem hasSameTopologicalType_sq_cube_dim_one :
    HasSameTopologicalType (fun z : Fin 1 → ℂ ↦ (z 0) ^ 2) (fun z : Fin 1 → ℂ ↦ (z 0) ^ 3) ∧
      analyticMultiplicity (fun z : Fin 1 → ℂ ↦ (z 0) ^ 2) = 2 ∧
      analyticMultiplicity (fun z : Fin 1 → ℂ ↦ (z 0) ^ 3) = 3 ∧
      analyticMultiplicity (fun z : Fin 1 → ℂ ↦ (z 0) ^ 2) ≠
        analyticMultiplicity (fun z : Fin 1 → ℂ ↦ (z 0) ^ 3) := by
  obtain ⟨_, _, htop, hP, hQ, hne⟩ := hasSameTopologicalType_sq_cube_and_multiplicity_ne (n := 1)
  have hev2 : (fun z : Fin 1 → ℂ ↦ MvPolynomial.eval z (MvPolynomial.X 0 ^ 2)) =
      fun z ↦ (z 0) ^ 2 := by ext z; simp
  have hev3 : (fun z : Fin 1 → ℂ ↦ MvPolynomial.eval z (MvPolynomial.X 0 ^ 3)) =
      fun z ↦ (z 0) ^ 3 := by ext z; simp
  exact ⟨hev2 ▸ hev3 ▸ htop, hev2 ▸ (analyticMultiplicity_eval_mvPolynomial _).trans hP,
    hev3 ▸ (analyticMultiplicity_eval_mvPolynomial _).trans hQ, hev2 ▸ hev3 ▸ hne⟩

private lemma fderiv_complex_ne_zero_iff_real {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableAt ℂ f 0) : fderiv ℂ f 0 ≠ 0 ↔ fderiv ℝ f 0 ≠ 0 := by
  rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
  exact ⟨fun h h0 ↦ h (ContinuousLinearMap.ext fun v ↦ congrFun (congrArg DFunLike.coe h0) v),
    fun h h0 ↦ h (by rw [h0]; rfl)⟩

/-- **Unconditional `C^1` local diffeomorphism invariance of multiplicity `1` (smooth germs)**:
if $f, g \colon \mathbb{C}^n \to \mathbb{C}$ are holomorphic at `0` with $f(0) = g(0) = 0$, and
$\Phi \colon \mathbb{C}^n \to \mathbb{C}^n$ fixes `0`, has invertible real Fréchet derivative
$D\Phi_0 \in (\mathbb{C}^n) \simeq_{L[\mathbb{R}]} (\mathbb{C}^n)$ at `0`, and satisfies
$g(\Phi(x)) = u(x) f(x)$ near `0` with $u$ real-differentiable at `0` and $u(0) \ne 0$, then
`analyticMultiplicity f = 1 ↔ analyticMultiplicity g = 1`. -/
theorem analyticMultiplicity_eq_one_iff_of_c1_contact {n : ℕ} {f g u : (Fin n → ℂ) → ℂ}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {DΦ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)}
    {Du : (Fin n → ℂ) →L[ℝ] ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hΦ0 : Φ 0 = 0)
    (hΦ : HasFDerivAt Φ (DΦ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) 0)
    (hu : HasFDerivAt u Du 0) (hu0 : u 0 ≠ 0) (hrel : (g ∘ Φ) =ᶠ[𝓝 0] u * f) :
    analyticMultiplicity f = 1 ↔ analyticMultiplicity g = 1 := by
  rw [analyticMultiplicity_eq_one_iff hf, analyticMultiplicity_eq_one_iff hg,
    and_iff_right hf0, and_iff_right hg0,
    fderiv_complex_ne_zero_iff_real hf.differentiableAt,
    fderiv_complex_ne_zero_iff_real hg.differentiableAt]
  have hg_real : HasFDerivAt g (fderiv ℝ g 0) (Φ 0) := by
    rw [hΦ0]; exact (hg.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hcomp := hg_real.comp 0 hΦ
  have hprod : HasFDerivAt (u * f) (u 0 • fderiv ℝ f 0 + f 0 • Du) 0 := by
    simpa [Pi.mul_def] using hu.mul (hf.differentiableAt.restrictScalars ℝ).hasFDerivAt
  rw [hf0, zero_smul, add_zero] at hprod
  have heq : (fderiv ℝ g 0).comp (DΦ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) = u 0 • fderiv ℝ f 0 :=
    (hcomp.congr_of_eventuallyEq hrel.symm).unique hprod
  refine ⟨fun hdf hdg ↦ ?_, fun hdg hdf ↦ ?_⟩
  · rw [hdg, ContinuousLinearMap.zero_comp, eq_comm, smul_eq_zero] at heq
    exact hdf (heq.resolve_left hu0)
  · apply hdg; ext y
    simpa [hdf] using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L (DΦ.symm y)) heq

/-- Specialization of `C^1` invariance of multiplicity `1` to direct right composition
$g \circ \Phi = f$ near `0` (`u = 1`), via the Fréchet chain rule. -/
theorem analyticMultiplicity_eq_one_iff_of_c1_diffeomorph {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {DΦ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hΦ0 : Φ 0 = 0)
    (hΦ : HasFDerivAt Φ (DΦ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) 0) (hrel : (g ∘ Φ) =ᶠ[𝓝 0] f) :
    analyticMultiplicity f = 1 ↔ analyticMultiplicity g = 1 :=
  analyticMultiplicity_eq_one_iff_of_c1_contact hf hg hf0 hg0 hΦ0 hΦ (hasFDerivAt_const 1 0)
    one_ne_zero (hrel.trans (.of_forall fun x ↦ (one_mul (f x)).symm))

/-- **Unconditional `ZariskiMultiplicityConjectureAt 0`**: in dimension `0`, any function vanishing
at `0` is identically `0` and hence not `Squarefree`. -/
theorem zariskiMultiplicityConjectureAt_zero : ZariskiMultiplicityConjectureAt 0 := by
  intro f _ hf _ hf_sq _ hf0 _ _
  have hf_zero : ofAnalyticAt f hf = 0 := by
    rw [← ofAnalyticAt_zero, ofAnalyticAt_eq_ofAnalyticAt_iff]
    exact .of_forall fun z ↦ (Subsingleton.elim z 0).symm ▸ hf0
  exact False.elim (not_squarefree_zero (hf_zero ▸ hf_sq))

/-- In dimension `1`, every reduced (`Squarefree`) holomorphic germ vanishing at `0` has
`analyticMultiplicity` equal to `1`. -/
theorem analyticMultiplicity_eq_one_of_squarefree_dim_one {f : (Fin 1 → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hsq : Squarefree (ofAnalyticAt f hf)) (hf0 : f 0 = 0) :
    analyticMultiplicity f = 1 := by
  let b := Pi.basisFun ℂ (Fin 1)
  let x : analyticGerms ℂ (0 : Fin 1 → ℂ) :=
    coordGerm 0 (LinearMap.toContinuousLinearMap (b.coord 0))
  have hmax : IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 1 → ℂ)) = Ideal.span {x} := by
    rw [maximalIdeal_eq_span_coordGerm b 0]
    congr 1; ext φ; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
  have hmem : ofAnalyticAt f hf ∈ Ideal.span {x} := by
    rw [← hmax, mem_maximalIdeal_iff, eval_ofAnalyticAt]; exact hf0
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have hx_not_unit : ¬ IsUnit x := by
    rw [analyticGerms.isUnit_iff, eval_coordGerm]; exact not_not.mpr rfl
  have hu_unit : IsUnit u := by
    by_contra hu_nunit
    have hu_mem : u ∈ Ideal.span {x} := by
      rwa [← hmax, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hu_mem
    exact hx_not_unit (hsq x ⟨v, by rw [hu]; ring⟩)
  rw [analyticMultiplicity_of_analyticAt hf, hu, germMultiplicity_mul]
  have hx_eq : x = mvPolynomialToGerm 1 (MvPolynomial.X 0) := Subtype.ext <| by
    rw [coe_coordGerm, mvPolynomialToGerm_apply, coe_ofAnalyticAt]
    exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp [b])
  rw [hx_eq, germMultiplicity_mvPolynomialToGerm, mvPolynomialMultiplicity_X,
    germMultiplicity_eq_zero_iff.mpr (analyticGerms.isUnit_iff.mp hu_unit), add_zero]

/-- **Unconditional `ZariskiMultiplicityConjectureAt 1`**: any two reduced holomorphic germs in
$(\mathbb{C}^1, 0)$ vanishing at `0` have multiplicity `1`, hence equal multiplicity. -/
theorem zariskiMultiplicityConjectureAt_one : ZariskiMultiplicityConjectureAt 1 :=
  fun _ _ hf hg hf_sq hg_sq hf0 hg0 _ ↦
    (analyticMultiplicity_eq_one_of_squarefree_dim_one hf hf_sq hf0).trans
      (analyticMultiplicity_eq_one_of_squarefree_dim_one hg hg_sq hg0).symm

private lemma eval_aeval_X_zero (S : Polynomial ℂ) (z : Fin 1 → ℂ) :
    MvPolynomial.eval z (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) S) = S.eval (z 0) := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a => simp

/-- **Unconditional `n = 1` univariate polynomial theorem**: any two squarefree univariate
polynomials $P, Q \in \mathbb{C}[X]$ vanishing at `0` have `coeff 0 = 0`, `coeff 1 ≠ 0`, and equal
local multiplicity `1` at `0`. -/
theorem univariate_squarefree_coeff_one_ne_zero_and_eq {P Q : Polynomial ℂ}
    (hP : Squarefree P) (hQ : Squarefree Q) (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 0) :
    P.coeff 0 = 0 ∧ P.coeff 1 ≠ 0 ∧ Q.coeff 0 = 0 ∧ Q.coeff 1 ≠ 0 ∧
      analyticMultiplicity (fun z : Fin 1 → ℂ ↦ P.eval (z 0)) = 1 ∧
      analyticMultiplicity (fun z : Fin 1 → ℂ ↦ Q.eval (z 0)) = 1 ∧
      analyticMultiplicity (fun z : Fin 1 → ℂ ↦ P.eval (z 0)) =
        analyticMultiplicity (fun z : Fin 1 → ℂ ↦ Q.eval (z 0)) := by
  have haux : ∀ {R : Polynomial ℂ}, Squarefree R → R.eval 0 = 0 →
      R.coeff 0 = 0 ∧ R.coeff 1 ≠ 0 ∧
        analyticMultiplicity (fun z : Fin 1 → ℂ ↦ R.eval (z 0)) = 1 := by
    intro R hR hR0
    have hX_dvd : Polynomial.X ∣ R := by
      simpa using (Polynomial.dvd_iff_isRoot (a := (0 : ℂ)) (p := R)).mpr hR0
    obtain ⟨S, rfl⟩ := hX_dvd
    have hS0_eval : S.eval 0 ≠ 0 := fun hS0 ↦ by
      have hX_S : Polynomial.X ∣ S := by
        simpa using (Polynomial.dvd_iff_isRoot (a := (0 : ℂ)) (p := S)).mpr hS0
      obtain ⟨T, rfl⟩ := hX_S
      exact Polynomial.not_isUnit_X (hR Polynomial.X ⟨T, by ring⟩)
    have hS0 : S.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hanS : AnalyticAt ℂ (fun z : Fin 1 → ℂ ↦ S.eval (z 0)) 0 :=
      (analyticAt_eval_mvPolynomial (Polynomial.aeval (MvPolynomial.X 0) S) 0).congr
        (.of_forall (eval_aeval_X_zero S))
    have hanX : AnalyticAt ℂ (fun z : Fin 1 → ℂ ↦ z 0) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt 0
    have hfun : (fun z : Fin 1 → ℂ ↦ (Polynomial.X * S).eval (z 0)) =
        (fun z ↦ S.eval (z 0)) * (fun z ↦ z 0) := by
      ext z; simp [mul_comm]
    have hmult : analyticMultiplicity (fun z : Fin 1 → ℂ ↦ (Polynomial.X * S).eval (z 0)) = 1 := by
      rw [hfun, analyticMultiplicity_mul_of_ne_zero hanS (by simpa using hS0_eval) hanX]
      have hx_ev : (fun z : Fin 1 → ℂ ↦ z 0) =
          fun z ↦ MvPolynomial.eval z (MvPolynomial.X 0) := by ext z; simp
      rw [hx_ev, analyticMultiplicity_eval_mvPolynomial, mvPolynomialMultiplicity_X]
    exact ⟨Polynomial.coeff_X_mul_zero S, by simpa using hS0, hmult⟩
  obtain ⟨hP_c0, hP_c1, hP_m⟩ := haux hP hP0
  obtain ⟨hQ_c0, hQ_c1, hQ_m⟩ := haux hQ hQ0
  exact ⟨hP_c0, hP_c1, hQ_c0, hQ_c1, hP_m, hQ_m, hP_m.trans hQ_m.symm⟩

end UnconditionalAndSharpness

/-! ### 5. Concrete Singularity Germ Witnesses (Smooth, Ordinary Node, Ordinary Cusp) -/

section Witnesses

private lemma irreducible_of_germMultiplicity_eq_one {n : ℕ}
    {φ : analyticGerms ℂ (0 : Fin n → ℂ)} (hφ : germMultiplicity φ = 1) : Irreducible φ := by
  refine ⟨fun hu ↦ one_ne_zero (hφ ▸ germMultiplicity_eq_zero_iff.mpr
    (analyticGerms.isUnit_iff.mp hu)), fun a b hab ↦ ?_⟩
  have hm := congrArg germMultiplicity hab
  rw [hφ, germMultiplicity_mul] at hm
  by_cases ha : germMultiplicity a = 0
  · left; exact analyticGerms.isUnit_iff.mpr (germMultiplicity_eq_zero_iff.mp ha)
  · right
    have ha1 : 1 ≤ germMultiplicity a := Order.one_le_iff_ne_zero.mpr ha
    have hb0 : germMultiplicity b = 0 := by
      by_contra hb
      have h2 : (2 : ℕ∞) ≤ 1 := (add_le_add ha1 (Order.one_le_iff_ne_zero.mpr hb)).trans_eq hm.symm
      norm_num at h2
    exact analyticGerms.isUnit_iff.mpr (germMultiplicity_eq_zero_iff.mp hb0)

/-- The **smooth hyperplane polynomial** $z_0 \in \mathbb{C}[z_0, \dots, z_{n-1}]$ ($n \ge 1$). -/
noncomputable def smoothGermPoly (n : ℕ) [NeZero n] : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.X ⟨0, NeZero.pos n⟩

/-- Definitional unfolding of `smoothGermPoly`. -/
theorem smoothGermPoly_def (n : ℕ) [NeZero n] :
    smoothGermPoly n = MvPolynomial.X ⟨0, NeZero.pos n⟩ := by rfl

/-- The **ordinary plane node** ($A_1$) polynomial $z_0^2 + z_1^2 \in \mathbb{C}[z_0, z_1]$. -/
noncomputable def ordinaryNodePoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

/-- Definitional unfolding of `ordinaryNodePoly`. -/
theorem ordinaryNodePoly_def :
    ordinaryNodePoly = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by rfl

/-- The **ordinary plane cusp** ($A_2$) polynomial $z_0^2 - z_1^3 \in \mathbb{C}[z_0, z_1]$. -/
noncomputable def ordinaryCuspPoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

/-- Definitional unfolding of `ordinaryCuspPoly`. -/
theorem ordinaryCuspPoly_def :
    ordinaryCuspPoly = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3 := by rfl

/-- Concrete `[Nontrivial]` witness for `smoothGermPoly`: vanishes at `0`, has multiplicity `1`,
and is irreducible and `Squarefree` in `analyticGerms ℂ 0`. -/
theorem smoothGermPoly_multiplicity_and_squarefree (n : ℕ) [NeZero n] :
    MvPolynomial.eval 0 (smoothGermPoly n) = 0 ∧
      mvPolynomialMultiplicity (smoothGermPoly n) = 1 ∧
      Irreducible (mvPolynomialToGerm n (smoothGermPoly n)) ∧
      Squarefree (mvPolynomialToGerm n (smoothGermPoly n)) := by
  have hmult : mvPolynomialMultiplicity (smoothGermPoly n) = 1 := by simp [smoothGermPoly]
  have hirr : Irreducible (mvPolynomialToGerm n (smoothGermPoly n)) :=
    irreducible_of_germMultiplicity_eq_one (by rw [germMultiplicity_mvPolynomialToGerm, hmult])
  exact ⟨by simp [smoothGermPoly], hmult, hirr, hirr.squarefree⟩

/-- Concrete `[Nontrivial]` witness for `ordinaryNodePoly` ($z_0^2 + z_1^2$): vanishes at `0`, has
multiplicity `2`, and defines a reduced (`Squarefree`) analytic germ at `0`. -/
theorem ordinaryNodePoly_multiplicity_and_squarefree :
    MvPolynomial.eval 0 ordinaryNodePoly = 0 ∧
      mvPolynomialMultiplicity ordinaryNodePoly = 2 ∧
      Squarefree (mvPolynomialToGerm 2 ordinaryNodePoly) := by
  let L₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
  let L₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1
  have hfac : ordinaryNodePoly = L₁ * L₂ := by
    calc ordinaryNodePoly
        = MvPolynomial.X 0 ^ 2 - (MvPolynomial.C (Complex.I ^ 2) : MvPolynomial (Fin 2) ℂ) *
            MvPolynomial.X 1 ^ 2 := by rw [Complex.I_sq, map_neg, map_one]; simp [ordinaryNodePoly]
      _ = L₁ * L₂ := by rw [map_pow]; ring
  have hne10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have hL_mult (c : ℂ) :
      mvPolynomialMultiplicity
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c * MvPolynomial.X 1) = 1 := by
    let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1
    refine le_antisymm ?_ (one_le_mvPolynomialMultiplicity_iff.mpr (by simp))
    have hle := MvPowerSeries.order_le (f := (P : MvPowerSeries (Fin 2) ℂ))
      (d := Finsupp.single 0 1) (by
        rw [MvPolynomial.coeff_coe]
        dsimp [P]
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne10])
    rwa [Finsupp.degree_single, Nat.cast_one] at hle
  have hL₁_m : mvPolynomialMultiplicity L₁ = 1 := hL_mult Complex.I
  have hL₂_m : mvPolynomialMultiplicity L₂ = 1 := by
    simpa [L₂, sub_eq_add_neg] using hL_mult (-Complex.I)
  have hmult : mvPolynomialMultiplicity ordinaryNodePoly = 2 := by
    rw [hfac, mvPolynomialMultiplicity_mul, hL₁_m, hL₂_m]; rfl
  have hL₁_irr : Irreducible (mvPolynomialToGerm 2 L₁) :=
    irreducible_of_germMultiplicity_eq_one (by rw [germMultiplicity_mvPolynomialToGerm, hL₁_m])
  have hL₂_irr : Irreducible (mvPolynomialToGerm 2 L₂) :=
    irreducible_of_germMultiplicity_eq_one (by rw [germMultiplicity_mvPolynomialToGerm, hL₂_m])
  have hnot_assoc : ¬ Associated (mvPolynomialToGerm 2 L₁) (mvPolynomialToGerm 2 L₂) := by
    rintro ⟨u, hu⟩
    have hdf := congrArg (germFDeriv 0) hu
    rw [germFDeriv_mul, eval_mvPolynomialToGerm, show MvPolynomial.eval 0 L₁ = 0 by simp [L₁],
      zero_smul, zero_add] at hdf
    let dL₁ : (Fin 2 → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj 0 + Complex.I • ContinuousLinearMap.proj 1
    let dL₂ : (Fin 2 → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj 0 - Complex.I • ContinuousLinearMap.proj 1
    have hd₁ : germFDeriv 0 (mvPolynomialToGerm 2 L₁) = dL₁ := by
      have heq : mvPolynomialToGerm 2 L₁ = ofAnalyticAt dL₁ (dL₁.analyticAt 0) := Subtype.ext <| by
        rw [mvPolynomialToGerm_apply, coe_ofAnalyticAt, coe_ofAnalyticAt]
        exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp [L₁, dL₁])
      rw [heq, germFDeriv_ofAnalyticAt]; exact dL₁.hasFDerivAt.fderiv
    have hd₂ : germFDeriv 0 (mvPolynomialToGerm 2 L₂) = dL₂ := by
      have heq : mvPolynomialToGerm 2 L₂ = ofAnalyticAt dL₂ (dL₂.analyticAt 0) := Subtype.ext <| by
        rw [mvPolynomialToGerm_apply, coe_ofAnalyticAt, coe_ofAnalyticAt]
        exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp [L₂, dL₂])
      rw [heq, germFDeriv_ofAnalyticAt]; exact dL₂.hasFDerivAt.fderiv
    rw [hd₁, hd₂] at hdf
    have h0 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ ↦ L (Pi.single 0 1)) hdf
    have h1 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ ↦ L (Pi.single 1 1)) hdf
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [dL₁, dL₂, smul_apply, add_apply, sub_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm, smul_eq_mul,
      mul_zero, add_zero, sub_zero, zero_add, zero_sub, mul_one] at h0 h1
    rw [h0, one_mul] at h1
    have him := congrArg Complex.im h1; norm_num at him
  refine ⟨by simp [ordinaryNodePoly], hmult, ?_⟩
  rw [hfac, map_mul]
  intro r hr
  by_contra hr_nunit
  obtain ⟨p, hp_irr, hp_dvd_r⟩ := WfDvdMonoid.exists_irreducible_factor hr_nunit
    (fun hr0 ↦ mul_ne_zero hL₁_irr.ne_zero hL₂_irr.ne_zero
      (eq_zero_of_zero_dvd (by rwa [hr0, zero_mul] at hr)))
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp_sq : p * p ∣ mvPolynomialToGerm 2 L₁ * mvPolynomialToGerm 2 L₂ :=
    (mul_dvd_mul hp_dvd_r hp_dvd_r).trans hr
  have hcancel {x y : analyticGerms ℂ (0 : Fin 2 → ℂ)} (hx : Irreducible x) (hy : Irreducible y)
      (hsq_xy : p * p ∣ x * y) (hpx : p ∣ x) : Associated x y := by
    have ha1 : Associated p x := hp_irr.associated_of_dvd hx hpx
    rcases ha1 with ⟨v, hv⟩
    have hmul_eq : x * y = p * (↑v * y) := by rw [← hv]; ring
    rw [hmul_eq] at hsq_xy
    have hdv : p ∣ ↑v * y := (mul_dvd_mul_iff_left hp_irr.ne_zero).mp hsq_xy
    have hpy : p ∣ y := (hp_prime.dvd_or_dvd hdv).resolve_left fun hpv ↦
      hp_irr.not_isUnit (isUnit_of_dvd_unit hpv v.isUnit)
    exact Associated.trans (Associated.symm ⟨v, hv⟩) (hp_irr.associated_of_dvd hy hpy)
  rcases hp_prime.dvd_or_dvd (dvd_of_mul_left_dvd hp_sq) with hp1 | hp2
  · exact hnot_assoc (hcancel hL₁_irr hL₂_irr hp_sq hp1)
  · exact hnot_assoc (Associated.symm (hcancel hL₂_irr hL₁_irr
      (mul_comm (mvPolynomialToGerm 2 L₁) _ ▸ hp_sq) hp2))

/-- Concrete `[Nontrivial]` witness for `ordinaryCuspPoly` ($z_0^2 - z_1^3$): vanishes at `0`, has
multiplicity `2`, and is locally irreducible and `Squarefree` in `analyticGerms ℂ 0`. -/
theorem ordinaryCuspPoly_multiplicity_and_squarefree :
    MvPolynomial.eval 0 ordinaryCuspPoly = 0 ∧
      mvPolynomialMultiplicity ordinaryCuspPoly = 2 ∧
      Irreducible (mvPolynomialToGerm 2 ordinaryCuspPoly) ∧
      Squarefree (mvPolynomialToGerm 2 ordinaryCuspPoly) := by
  have hev : MvPolynomial.eval 0 ordinaryCuspPoly = 0 := by simp [ordinaryCuspPoly]
  have hm0 : mvPolynomialMultiplicity (MvPolynomial.X (0 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) ℂ) = 2 := by simp [mvPolynomialMultiplicity_pow]
  have hm1 : mvPolynomialMultiplicity (-(MvPolynomial.X (1 : Fin 2) ^ 3) :
      MvPolynomial (Fin 2) ℂ) = 3 := by
    have hneg : ((-(MvPolynomial.X (1 : Fin 2) ^ 3) : MvPolynomial (Fin 2) ℂ) :
        MvPowerSeries (Fin 2) ℂ) = -((MvPolynomial.X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℂ) :
        MvPowerSeries (Fin 2) ℂ) :=
      MvPowerSeries.ext fun d ↦ by
        rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_neg, map_neg, MvPolynomial.coeff_coe]
    rw [mvPolynomialMultiplicity, hneg, MvPowerSeries.order_neg]
    change mvPolynomialMultiplicity (MvPolynomial.X (1 : Fin 2) ^ 3) = 3
    rw [mvPolynomialMultiplicity_pow, mvPolynomialMultiplicity_X]; rfl
  have hmult : mvPolynomialMultiplicity ordinaryCuspPoly = 2 := by
    have hne_ord : ((MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ) :
        MvPowerSeries (Fin 2) ℂ).order ≠
        ((-(MvPolynomial.X (1 : Fin 2) ^ 3) : MvPolynomial (Fin 2) ℂ) :
          MvPowerSeries (Fin 2) ℂ).order := by
      change mvPolynomialMultiplicity _ ≠ mvPolynomialMultiplicity _; rw [hm0, hm1]; decide
    rw [ordinaryCuspPoly_def, sub_eq_add_neg, mvPolynomialMultiplicity, MvPolynomial.coe_add,
      MvPowerSeries.order_add_of_order_ne hne_ord]
    exact (congrArg₂ min hm0 hm1).trans rfl
  let e0 : ℂ →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) 0
  let e1 : ℂ →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) 1
  let pr0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
  let γ : (Fin 1 → ℂ) → (Fin 2 → ℂ) := fun t ↦ e0 (t 0 ^ 3) + e1 (t 0 ^ 2)
  have hγ_an : AnalyticAt ℂ γ 0 := by
    refine AnalyticAt.add ?_ ?_
    · exact AnalyticAt.comp (e0.analyticAt (0 ^ 3)) ((pr0.analyticAt 0).pow 3)
    · exact AnalyticAt.comp (e1.analyticAt (0 ^ 2)) ((pr0.analyticAt 0).pow 2)
  have hγ0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ, e0, e1]
  let 𝔪₁ := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 1 → ℂ))
  have hnot1 : ∀ {φ : analyticGerms ℂ (0 : Fin 2 → ℂ)},
      germMultiplicity φ = 1 → pullback γ hγ_an hγ0 φ ≠ 0 := by
    intro φ hφ_m hφ_pull
    have hφ1 : (1 : ℕ∞) ≤ germMultiplicity φ := by rw [hφ_m]
    obtain ⟨L, hL_hom, hL_rem⟩ :=
      exists_homogeneous_jet_mvPolynomial ((natCast_le_germMultiplicity_iff 1).mp hφ1)
    have hpull_m : ∀ m ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ)),
        pullback γ hγ_an hγ0 m ∈ 𝔪₁ ^ 2 := by
      intro m hm
      let b2 := Pi.basisFun ℂ (Fin 2)
      rw [maximalIdeal_eq_span_coordGerm b2 0] at hm
      refine Submodule.span_induction
        (p := fun m _ ↦ pullback γ hγ_an hγ0 m ∈ 𝔪₁ ^ 2)
        (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx) hm
      rcases hx with ⟨i, rfl⟩; fin_cases i
      · change pullback γ hγ_an hγ0
          (coordGerm 0 (LinearMap.toContinuousLinearMap (b2.coord 0))) ∈ 𝔪₁ ^ 2
        have hp0 : pullback γ hγ_an hγ0
            (coordGerm 0 (LinearMap.toContinuousLinearMap (b2.coord 0))) =
            mvPolynomialToGerm 1 (MvPolynomial.X 0 ^ 3) := Subtype.ext <| by
          rw [coe_pullback, coe_coordGerm, mvPolynomialToGerm_apply, coe_ofAnalyticAt,
            Germ.coe_compTendsto]; exact Germ.coe_eq.2 (.of_forall fun t ↦ by simp [b2, γ, e0, e1])
        rw [hp0, ← natCast_le_germMultiplicity_iff 2,
          germMultiplicity_mvPolynomialToGerm, mvPolynomialMultiplicity_pow,
          mvPolynomialMultiplicity_X]; decide
      · change pullback γ hγ_an hγ0
          (coordGerm 0 (LinearMap.toContinuousLinearMap (b2.coord 1))) ∈ 𝔪₁ ^ 2
        have hp1 : pullback γ hγ_an hγ0
            (coordGerm 0 (LinearMap.toContinuousLinearMap (b2.coord 1))) =
            mvPolynomialToGerm 1 (MvPolynomial.X 0 ^ 2) := Subtype.ext <| by
          rw [coe_pullback, coe_coordGerm, mvPolynomialToGerm_apply, coe_ofAnalyticAt,
            Germ.coe_compTendsto]; exact Germ.coe_eq.2 (.of_forall fun t ↦ by simp [b2, γ, e0, e1])
        rw [hp1, ← natCast_le_germMultiplicity_iff 2,
          germMultiplicity_mvPolynomialToGerm, mvPolynomialMultiplicity_pow,
          mvPolynomialMultiplicity_X]; decide
    have hrem_pull : pullback γ hγ_an hγ0 (φ - mvPolynomialToGerm 2 L) ∈ 𝔪₁ ^ 4 := by
      rw [sq] at hL_rem
      refine Submodule.mul_induction_on hL_rem
        (fun m₁ hm₁ m₂ hm₂ ↦ by
          rw [map_mul, show (4 : ℕ) = 2 + 2 by rfl, pow_add]
          exact Ideal.mul_mem_mul (hpull_m m₁ hm₁) (hpull_m m₂ hm₂))
        (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    have hL_supp : ∀ d : Fin 2 →₀ ℕ, L.coeff d ≠ 0 →
        d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := fun d hne ↦ by
      have hdeg := degree_eq_of_isHomogeneous hL_hom hne
      have hsub : d.support.sum (fun i ↦ d i) = d 0 + d 1 :=
        (Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦ by simpa using h).trans
          (Fin.sum_univ_two d)
      rw [Finsupp.degree_apply, hsub] at hdeg
      rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · right; have h1 : d 1 = 1 := by omega
        ext i; fin_cases i <;> simp [h0, h1]
      · left; have h0' : d 0 = 1 := by omega
        have h1 : d 1 = 0 := by omega
        ext i; fin_cases i <;> simp [h0', h1]
    have hL_decomp : L = MvPolynomial.C (L.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (L.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 := by
      ext d
      rw [← MvPolynomial.coeff_coe, ← MvPolynomial.coeff_coe, MvPolynomial.coe_add, map_add,
        MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X]
      have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      by_cases hd0 : d = Finsupp.single 0 1
      · subst hd0; rw [ite_eq_left rfl, ite_eq_right hne01.symm, mul_one, mul_zero, add_zero]
      by_cases hd1 : d = Finsupp.single 1 1
      · subst hd1; rw [ite_eq_right hne01, ite_eq_left rfl, mul_zero, mul_one, zero_add]
      have hc0 : L.coeff d = 0 := by
        by_contra hne; exact (hL_supp d hne).elim hd0 hd1
      rw [hc0, ite_eq_right (Ne.symm hd0), ite_eq_right (Ne.symm hd1), mul_zero, mul_zero,
        add_zero]
    let Q1 : MvPolynomial (Fin 1) ℂ :=
      MvPolynomial.C (L.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (L.coeff (Finsupp.single 1 1)) * MvPolynomial.X 0 ^ 2
    have hL_pull_poly : pullback γ hγ_an hγ0 (mvPolynomialToGerm 2 L) =
        mvPolynomialToGerm 1 Q1 := Subtype.ext <| by
      rw [hL_decomp, mvPolynomialToGerm_apply, coe_pullback, coe_ofAnalyticAt,
        mvPolynomialToGerm_apply, coe_ofAnalyticAt, Germ.coe_compTendsto]
      exact Germ.coe_eq.2 (.of_forall fun t ↦ by simp [Q1, γ, e0, e1])
    have hL_pull_eq : pullback γ hγ_an hγ0 (mvPolynomialToGerm 2 L) =
        -pullback γ hγ_an hγ0 (φ - mvPolynomialToGerm 2 L) := by
      rw [map_sub, hφ_pull, zero_sub, neg_neg]
    have h4 : ((4 : ℕ) : ℕ∞) ≤ mvPolynomialMultiplicity Q1 := by
      rw [← germMultiplicity_mvPolynomialToGerm, natCast_le_germMultiplicity_iff,
        ← hL_pull_poly, hL_pull_eq]
      exact neg_mem hrem_pull
    have hc1_zero : L.coeff (Finsupp.single 1 1) = 0 := by
      have h := MvPowerSeries.coeff_of_lt_order (d := Finsupp.single (0 : Fin 1) 2)
        (f := (Q1 : MvPowerSeries (Fin 1) ℂ))
        (by rw [Finsupp.degree_single]; exact lt_of_lt_of_le (by norm_num) h4)
      rw [MvPolynomial.coeff_coe] at h
      simpa [Q1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial] using h
    have hc0_zero : L.coeff (Finsupp.single 0 1) = 0 := by
      have h := MvPowerSeries.coeff_of_lt_order (d := Finsupp.single (0 : Fin 1) 3)
        (f := (Q1 : MvPowerSeries (Fin 1) ℂ))
        (by rw [Finsupp.degree_single]; exact lt_of_lt_of_le (by norm_num) h4)
      rw [MvPolynomial.coeff_coe] at h
      simpa [Q1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial] using h
    have hL0 : L = 0 := by rw [hL_decomp, hc0_zero, hc1_zero]; simp
    have h2 : ((2 : ℕ) : ℕ∞) ≤ germMultiplicity φ :=
      (natCast_le_germMultiplicity_iff 2).mpr (by simpa [hL0] using hL_rem)
    rw [hφ_m] at h2; norm_num at h2
  have hirr : Irreducible (mvPolynomialToGerm 2 ordinaryCuspPoly) := by
    refine ⟨by rw [analyticGerms.isUnit_iff, eval_mvPolynomialToGerm, hev]; exact not_not.mpr rfl,
      fun a b hab ↦ ?_⟩
    by_cases ha : germMultiplicity a = 0
    · left; exact analyticGerms.isUnit_iff.mpr (germMultiplicity_eq_zero_iff.mp ha)
    by_cases hb : germMultiplicity b = 0
    · right; exact analyticGerms.isUnit_iff.mpr (germMultiplicity_eq_zero_iff.mp hb)
    exfalso
    have hm_ab := congrArg germMultiplicity hab
    rw [germMultiplicity_mvPolynomialToGerm, hmult, germMultiplicity_mul] at hm_ab
    have ha_ge : 1 ≤ germMultiplicity a := Order.one_le_iff_ne_zero.mpr ha
    have hb_ge : 1 ≤ germMultiplicity b := Order.one_le_iff_ne_zero.mpr hb
    have ha1 : germMultiplicity a = 1 := le_antisymm
      (by by_contra hgt; have h3 : (3 : ℕ∞) ≤ 2 :=
            (add_le_add (Order.add_one_le_of_lt (lt_of_not_ge hgt)) hb_ge).trans_eq hm_ab.symm
          norm_num at h3) ha_ge
    have hb1 : germMultiplicity b = 1 := le_antisymm
      (by by_contra hgt; have h3 : (3 : ℕ∞) ≤ 2 :=
            (add_le_add ha_ge (Order.add_one_le_of_lt (lt_of_not_ge hgt))).trans_eq hm_ab.symm
          norm_num at h3) hb_ge
    have hpull0 : pullback γ hγ_an hγ0 (mvPolynomialToGerm 2 ordinaryCuspPoly) = 0 := by
      rw [mvPolynomialToGerm_apply, pullback_ofAnalyticAt, ← ofAnalyticAt_zero,
        ofAnalyticAt_eq_ofAnalyticAt_iff]
      exact .of_forall fun t ↦ by simp [ordinaryCuspPoly, γ, e0, e1]; ring
    have hmul0 : pullback γ hγ_an hγ0 a * pullback γ hγ_an hγ0 b = 0 := by
      rw [← map_mul, ← hab, hpull0]
    exact (mul_eq_zero.mp hmul0).elim (hnot1 ha1) (hnot1 hb1)
  exact ⟨hev, hmult, hirr, hirr.squarefree⟩

end Witnesses

end SingularityTheory
