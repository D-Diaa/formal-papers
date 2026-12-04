module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Spaces of Uniformly Continuous Representatives in $L^p$ and Completeness Obstructions

This module defines the canonical subspace `PaperLib.MeasureTheory.unifContLpSet` ($\mathrm{UC}(X)$)
consisting of real $L^p$-equivalence classes on a pseudometric measure space $(X, d, \mu)$ that
admit a uniformly continuous representative, develops its algebraic, convexity, and
measure-preserving isometric invariance API, and proves topological obstructions under standard Lean
axioms for countably infinite powers of $\ell_2^f$, the $L^\infty$ endpoint $p = \infty$, and
discrete counting-measure spaces:

1. **Canonical subspace `PaperLib.MeasureTheory.unifContLpSet` and linear/isometric API**:
   `PaperLib.MeasureTheory.unifContLpSet` ($\{f \in L^p(X, \mu) \mid \exists g : X \to \mathbb{R},\;
   \text{UniformContinuous } g \wedge f =^{\mathrm{a.e.}}_{\mu} g\}$), bundled as an $\mathbb{R}$-
   submodule `PaperLib.MeasureTheory.unifContLpSubmodule`, with zero, addition, negation,
   subtraction, scalar multiplication, $\mathbb{R}$-convexity, and measure-preserving
   bi-uniformly-continuous transport `PaperLib.MeasureTheory.homeomorphUnifContLpSet`;
2. **Baire-category non-complete-metrizability of $\ell_2^f$ and $(\ell_2^f)^{\mathbb{N}}$**:
   `PaperLib.TopologicalSpace.not_isCompletelyMetrizableSpace_pi_nat_finiteSupportL2` shows that
   $(\ell_2^f)^{\mathbb{N}}$ admits no complete compatible metric via closed coordinate-slice
   embedding of $\ell_2^f$ (building on `PaperLib` and `TauCeti`);
3. **Closedness and complete metrizability at $p = \infty$ under `Measure.IsOpenPosMeasure`**:
   `PaperLib.MeasureTheory.isClosed_unifContLpSet_top` and
   `PaperLib.MeasureTheory.isCompletelyMetrizableSpace_unifContLpSet_top` prove that when every
   nonempty open subset of $X$ has positive $\mu$-measure, $\mathrm{UC}(X)$ is norm-closed in
   $L^\infty(X, \mu)$ and hence completely metrizable;
4. **Full-space identity on $(\mathbb{Z}, \mathrm{count})$**:
   `PaperLib.MeasureTheory.unifContLpSet_int_count_eq_univ` and
   `PaperLib.MeasureTheory.isCompletelyMetrizableSpace_unifContLpSet_int_count` show that on
   $\mathbb{Z}$ with counting measure (where every point is an atom and every function is uniformly
   continuous), $\mathrm{UC}(\mathbb{Z}) = L^p(\mathbb{Z}, \mathrm{count})$ is completely metrizable
   for every $1 \le p \le \infty$.

## Main definitions

- `PaperLib.MeasureTheory.unifContLpSet`, `PaperLib.MeasureTheory.unifContLpSubmodule`: canonical
  subspace and $\mathbb{R}$-submodule of $L^p(X, \mu)$ classes admitting uniformly continuous
  representatives.
- `PaperLib.MeasureTheory.homeomorphUnifContLpSet`: transport homeomorphism on
  `PaperLib.MeasureTheory.unifContLpSet` along measure-preserving bi-uniformly-continuous
  equivalences.

## Main results

- `PaperLib.MeasureTheory.unifContLpSet_def`, `PaperLib.MeasureTheory.mem_unifContLpSet_iff`,
  `PaperLib.MeasureTheory.coe_unifContLpSubmodule`,
  `PaperLib.MeasureTheory.mem_unifContLpSubmodule_iff`: definitional, coercion, and membership API
  for `PaperLib.MeasureTheory.unifContLpSet` and `PaperLib.MeasureTheory.unifContLpSubmodule`.
- `PaperLib.MeasureTheory.zero_mem_unifContLpSet`, `PaperLib.MeasureTheory.unifContLpSet_add_mem`,
  `PaperLib.MeasureTheory.unifContLpSet_neg_mem`, `PaperLib.MeasureTheory.unifContLpSet_sub_mem`,
  `PaperLib.MeasureTheory.unifContLpSet_smul_mem`, `PaperLib.MeasureTheory.convex_unifContLpSet`:
  algebraic closure and $\mathbb{R}$-convexity of `PaperLib.MeasureTheory.unifContLpSet`.
- `PaperLib.MeasureTheory.compMeasurePreserving_mem_unifContLpSet`,
  `PaperLib.MeasureTheory.coe_homeomorphUnifContLpSet_apply`,
  `PaperLib.MeasureTheory.homeomorphUnifContLpSet_symm`,
  `PaperLib.MeasureTheory.coe_homeomorphUnifContLpSet_symm_apply`,
  `PaperLib.MeasureTheory.homeomorphUnifContLpSet_refl`: precomposition preservation and
  `@[simp]` API for `PaperLib.MeasureTheory.homeomorphUnifContLpSet`.
- `PaperLib.TopologicalSpace.not_isCompletelyMetrizableSpace_pi_nat_finiteSupportL2`:
  Baire-category obstruction showing $(\ell_2^f)^{\mathbb{N}}$ is not completely metrizable.
- `PaperLib.MeasureTheory.isClosed_unifContLpSet_top`,
  `PaperLib.MeasureTheory.isCompletelyMetrizableSpace_unifContLpSet_top`: norm-closedness and
  complete metrizability of `PaperLib.MeasureTheory.unifContLpSet μ ∞` under
  `Measure.IsOpenPosMeasure μ`.
- `PaperLib.MeasureTheory.unifContLpSet_int_count_eq_univ`,
  `PaperLib.MeasureTheory.isCompletelyMetrizableSpace_unifContLpSet_int_count`: identity
  $\mathrm{UC}(\mathbb{Z}) = L^p(\mathbb{Z}, \mathrm{count})$ and complete metrizability on
  $(\mathbb{Z}, \mathrm{count})$.

## References

- K. Koshino, *The space consisting of uniformly continuous functions on a metric measure space with
  the $L^p$ norm*, Topology Appl. 282 (2020), 107303, DOI `10.1016/j.topol.2020.107303`.
- R. Cauty, *Les fonctions continues et les fonctions intégrables au sens de Riemann comme
  sous-espaces de $\mathcal{L}_1$*, Fund. Math. 139 (1991), no. 1, 23–36,
  DOI `10.4064/fm-139-1-23-36`.
- K. Sakai, *Topology of Infinite-Dimensional Manifolds*, Springer Monographs in Mathematics,
  Springer, 2020, DOI `10.1007/978-981-15-7575-4`.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib

namespace MeasureTheory

section Basic

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The subspace $\mathrm{UC}(X) \subseteq L^p(X, \mu)$ of $L^p$-equivalence classes admitting a
uniformly continuous real-valued representative on $X$. -/
@[expose]
def unifContLpSet (μ : Measure X) (p : ℝ≥0∞) : Set (Lp ℝ p μ) :=
  {f : Lp ℝ p μ | ∃ g : X → ℝ, UniformContinuous g ∧ (f : X → ℝ) =ᵐ[μ] g}

/-- Definitional unfolding of `PaperLib.MeasureTheory.unifContLpSet`. -/
lemma unifContLpSet_def (μ : Measure X) (p : ℝ≥0∞) :
    unifContLpSet μ p =
      {f : Lp ℝ p μ | ∃ g : X → ℝ, UniformContinuous g ∧ (f : X → ℝ) =ᵐ[μ] g} := rfl

/-- Membership characterization for `PaperLib.MeasureTheory.unifContLpSet`. -/
@[grind =]
lemma mem_unifContLpSet_iff {μ : Measure X} {p : ℝ≥0∞} {f : Lp ℝ p μ} :
    f ∈ unifContLpSet μ p ↔ ∃ g : X → ℝ, UniformContinuous g ∧ (f : X → ℝ) =ᵐ[μ] g := Iff.rfl

/-- The zero $L^p$-class belongs to `PaperLib.MeasureTheory.unifContLpSet`. -/
theorem zero_mem_unifContLpSet (μ : Measure X) (p : ℝ≥0∞) :
    (0 : Lp ℝ p μ) ∈ unifContLpSet μ p :=
  ⟨0, uniformContinuous_const, Lp.coeFn_zero ℝ p μ⟩

/-- `PaperLib.MeasureTheory.unifContLpSet` is closed under addition. -/
theorem unifContLpSet_add_mem {μ : Measure X} {p : ℝ≥0∞} {f₁ f₂ : Lp ℝ p μ}
    (hf₁ : f₁ ∈ unifContLpSet μ p) (hf₂ : f₂ ∈ unifContLpSet μ p) :
    f₁ + f₂ ∈ unifContLpSet μ p := by
  obtain ⟨g₁, hg₁, hae₁⟩ := hf₁
  obtain ⟨g₂, hg₂, hae₂⟩ := hf₂
  exact ⟨g₁ + g₂, hg₁.add hg₂, (Lp.coeFn_add f₁ f₂).trans (hae₁.add hae₂)⟩

/-- `PaperLib.MeasureTheory.unifContLpSet` is closed under real scalar multiplication. -/
theorem unifContLpSet_smul_mem {μ : Measure X} {p : ℝ≥0∞} (c : ℝ) {f : Lp ℝ p μ}
    (hf : f ∈ unifContLpSet μ p) :
    c • f ∈ unifContLpSet μ p := by
  obtain ⟨g, hg, hae⟩ := hf
  exact ⟨c • g, hg.const_smul c,
    (Lp.coeFn_smul c f).trans (hae.mono fun _ hx ↦ congrArg (c • ·) hx)⟩

/-- `PaperLib.MeasureTheory.unifContLpSet` is closed under negation. -/
theorem unifContLpSet_neg_mem {μ : Measure X} {p : ℝ≥0∞} {f : Lp ℝ p μ}
    (hf : f ∈ unifContLpSet μ p) :
    -f ∈ unifContLpSet μ p := by
  simpa only [neg_one_smul] using unifContLpSet_smul_mem (-1 : ℝ) hf

/-- `PaperLib.MeasureTheory.unifContLpSet` is closed under subtraction. -/
theorem unifContLpSet_sub_mem {μ : Measure X} {p : ℝ≥0∞} {f₁ f₂ : Lp ℝ p μ}
    (hf₁ : f₁ ∈ unifContLpSet μ p) (hf₂ : f₂ ∈ unifContLpSet μ p) :
    f₁ - f₂ ∈ unifContLpSet μ p := by
  rw [sub_eq_add_neg]
  exact unifContLpSet_add_mem hf₁ (unifContLpSet_neg_mem hf₂)

/-- `PaperLib.MeasureTheory.unifContLpSet` bundled as an $\mathbb{R}$-submodule of `Lp ℝ p μ`. -/
@[expose]
def unifContLpSubmodule (μ : Measure X) (p : ℝ≥0∞) : Submodule ℝ (Lp ℝ p μ) where
  carrier := unifContLpSet μ p
  zero_mem' := zero_mem_unifContLpSet μ p
  add_mem' := unifContLpSet_add_mem
  smul_mem' := unifContLpSet_smul_mem

/-- The underlying carrier of `PaperLib.MeasureTheory.unifContLpSubmodule` is
`PaperLib.MeasureTheory.unifContLpSet`. -/
@[simp]
lemma coe_unifContLpSubmodule (μ : Measure X) (p : ℝ≥0∞) :
    (unifContLpSubmodule μ p : Set (Lp ℝ p μ)) = unifContLpSet μ p := rfl

/-- Membership in `PaperLib.MeasureTheory.unifContLpSubmodule` agrees with membership in
`PaperLib.MeasureTheory.unifContLpSet`. -/
@[simp, grind =]
lemma mem_unifContLpSubmodule_iff {μ : Measure X} {p : ℝ≥0∞} {f : Lp ℝ p μ} :
    f ∈ unifContLpSubmodule μ p ↔ f ∈ unifContLpSet μ p := Iff.rfl

/-- `PaperLib.MeasureTheory.unifContLpSet` is convex over $\mathbb{R}$. -/
theorem convex_unifContLpSet (μ : Measure X) (p : ℝ≥0∞) :
    Convex ℝ (unifContLpSet μ p) :=
  (unifContLpSubmodule μ p).convex

end Basic

section Transport

/-- Precomposition with a uniformly continuous measure-preserving map sends
`PaperLib.MeasureTheory.unifContLpSet` into `PaperLib.MeasureTheory.unifContLpSet`. -/
theorem compMeasurePreserving_mem_unifContLpSet
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {p : ℝ≥0∞}
    {φ : X → Y} (hφ_mp : MeasurePreserving φ μ ν) (hφ_uc : UniformContinuous φ)
    {g : Lp ℝ p ν} (hg : g ∈ unifContLpSet ν p) :
    Lp.compMeasurePreserving φ hφ_mp g ∈ unifContLpSet μ p := by
  obtain ⟨u, hu_uc, hu_ae⟩ := hg
  refine ⟨u ∘ φ, hu_uc.comp hφ_uc, ?_⟩
  exact (Lp.coeFn_compMeasurePreserving g hφ_mp).trans
    (hφ_mp.quasiMeasurePreserving.ae_eq_comp hu_ae)

/-- Homeomorphism `↥(unifContLpSet ν p) ≃ₜ ↥(unifContLpSet μ p)` induced by a bijection `e : X ≃ Y`
such that both `e` and `e.symm` are measure-preserving and uniformly continuous (`1 ≤ p`). -/
@[expose]
noncomputable def homeomorphUnifContLpSet
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : X ≃ Y)
    (he_mp : MeasurePreserving e μ ν) (hsym_mp : MeasurePreserving e.symm ν μ)
    (he_uc : UniformContinuous e) (hsym_uc : UniformContinuous e.symm) :
    ↥(unifContLpSet ν p) ≃ₜ ↥(unifContLpSet μ p) where
  toFun g := ⟨Lp.compMeasurePreserving e he_mp g.1,
    compMeasurePreserving_mem_unifContLpSet he_mp he_uc g.2⟩
  invFun f := ⟨Lp.compMeasurePreserving e.symm hsym_mp f.1,
    compMeasurePreserving_mem_unifContLpSet hsym_mp hsym_uc f.2⟩
  left_inv g := by
    ext1
    dsimp only
    rw [← Lp.compMeasurePreserving_comp_apply g.1 he_mp hsym_mp]
    have hcomp : (e : X → Y) ∘ (e.symm : Y → X) = id := funext e.apply_symm_apply
    have hid : Lp.compMeasurePreserving ((e : X → Y) ∘ e.symm) (he_mp.comp hsym_mp) g.1 =
        Lp.compMeasurePreserving id (MeasurePreserving.id ν) g.1 := by
      congr!
    exact hid.trans (Lp.compMeasurePreserving_id_apply g.1)
  right_inv f := by
    ext1
    dsimp only
    rw [← Lp.compMeasurePreserving_comp_apply f.1 hsym_mp he_mp]
    have hcomp : (e.symm : Y → X) ∘ (e : X → Y) = id := funext e.symm_apply_apply
    have hid : Lp.compMeasurePreserving ((e.symm : Y → X) ∘ e) (hsym_mp.comp he_mp) f.1 =
        Lp.compMeasurePreserving id (MeasurePreserving.id μ) f.1 := by
      congr!
    exact hid.trans (Lp.compMeasurePreserving_id_apply f.1)
  continuous_toFun :=
    ((Lp.isometry_compMeasurePreserving he_mp).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((Lp.isometry_compMeasurePreserving hsym_mp).continuous.comp
      continuous_subtype_val).subtype_mk _

/-- Ambient $L^p$ evaluation of `PaperLib.MeasureTheory.homeomorphUnifContLpSet`. -/
@[simp]
lemma coe_homeomorphUnifContLpSet_apply
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : X ≃ Y)
    (he_mp : MeasurePreserving e μ ν) (hsym_mp : MeasurePreserving e.symm ν μ)
    (he_uc : UniformContinuous e) (hsym_uc : UniformContinuous e.symm)
    (g : ↥(unifContLpSet ν p)) :
    (homeomorphUnifContLpSet p e he_mp hsym_mp he_uc hsym_uc g : Lp ℝ p μ) =
      Lp.compMeasurePreserving e he_mp g.1 := rfl

/-- Symmetry of `PaperLib.MeasureTheory.homeomorphUnifContLpSet` swaps `e` and `e.symm`. -/
@[simp]
lemma homeomorphUnifContLpSet_symm
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : X ≃ Y)
    (he_mp : MeasurePreserving e μ ν) (hsym_mp : MeasurePreserving e.symm ν μ)
    (he_uc : UniformContinuous e) (hsym_uc : UniformContinuous e.symm) :
    (homeomorphUnifContLpSet p e he_mp hsym_mp he_uc hsym_uc).symm =
      homeomorphUnifContLpSet p e.symm hsym_mp he_mp hsym_uc he_uc := rfl

/-- Ambient $L^p$ evaluation of `(PaperLib.MeasureTheory.homeomorphUnifContLpSet ...).symm`. -/
@[simp]
lemma coe_homeomorphUnifContLpSet_symm_apply
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : X ≃ Y)
    (he_mp : MeasurePreserving e μ ν) (hsym_mp : MeasurePreserving e.symm ν μ)
    (he_uc : UniformContinuous e) (hsym_uc : UniformContinuous e.symm)
    (f : ↥(unifContLpSet μ p)) :
    ((homeomorphUnifContLpSet p e he_mp hsym_mp he_uc hsym_uc).symm f : Lp ℝ p ν) =
      Lp.compMeasurePreserving e.symm hsym_mp f.1 := rfl

/-- On the identity equivalence `Equiv.refl X`,
`PaperLib.MeasureTheory.homeomorphUnifContLpSet` is the identity homeomorphism. -/
@[simp]
lemma homeomorphUnifContLpSet_refl
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    homeomorphUnifContLpSet p (Equiv.refl X) (MeasurePreserving.id μ) (MeasurePreserving.id μ)
      uniformContinuous_id uniformContinuous_id = Homeomorph.refl ↥(unifContLpSet μ p) := by
  ext f : 2
  exact Lp.compMeasurePreserving_id_apply f.1

end Transport

end MeasureTheory

namespace TopologicalSpace

private lemma not_isCompletelyMetrizableSpace_finiteSupportL2_aux :
    ¬ IsCompletelyMetrizableSpace ↥(TauCeti.finiteSupportL2 ℝ) := by
  intro hCM
  let F : ℕ → Set ↥(TauCeti.finiteSupportL2 ℝ) := fun N ↦ {x | ∀ k : ℕ, N ≤ k → x.1 k = 0}
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := fun N ↦ by
    have heq : F N = ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x | x.1 k = 0} := by
      ext x; simp only [F, Set.mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp continuous_subtype_val)
        continuous_const
  let G : ℕ → Set ↥(TauCeti.finiteSupportL2 ℝ) := fun N ↦ (F N)ᶜ
  have hG_open : ∀ N : ℕ, IsOpen (G N) := fun N ↦ (hF_closed N).isOpen_compl
  have hG_dense : ∀ N : ℕ, Dense (G N) := fun N x ↦ by
    by_cases hxN : x.1 N = 0
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let e : ↥(TauCeti.finiteSupportL2 ℝ) :=
        ⟨lp.single 2 N (ε / 2), single_mem_finiteSupportL2 N (ε / 2)⟩
      refine ⟨x + e, fun hmem ↦ ?_, ?_⟩
      · have hval : (x + e).1 N = 0 := hmem N le_rfl
        have hcalc : (x + e).1 N = ε / 2 := by
          rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, hxN, zero_add]
          change (lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (ε / 2)) N = ε / 2
          rw [lp.single_apply, Pi.single_eq_same]
        linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, ← Submodule.norm_coe]
        change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (ε / 2)‖ < ε
        rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by positivity)]
        linarith
    · exact subset_closure fun hmem ↦ hxN (hmem N le_rfl)
  have hd : Dense (⋂ N : ℕ, G N) := dense_iInter_of_isOpen_nat hG_open hG_dense
  have : Nonempty ↥(TauCeti.finiteSupportL2 ℝ) := ⟨0⟩
  obtain ⟨z, hz⟩ := hd.nonempty
  obtain ⟨N, hN⟩ := mem_finiteSupportL2_iff_exists_forall_ge_eq_zero.mp z.2
  exact mem_iInter.mp hz N hN

/-- Baire-category obstruction: the countable product $(\ell_2^f)^{\mathbb{N}}$
(`ℕ → ↥(TauCeti.finiteSupportL2 ℝ)`) admits no complete compatible metric. -/
theorem not_isCompletelyMetrizableSpace_pi_nat_finiteSupportL2 :
    ¬ IsCompletelyMetrizableSpace (ℕ → ↥(TauCeti.finiteSupportL2 ℝ)) := by
  intro hCM
  let ι : ↥(TauCeti.finiteSupportL2 ℝ) → (ℕ → ↥(TauCeti.finiteSupportL2 ℝ)) :=
    fun x n ↦ if n = 0 then x else 0
  have hleft : Function.LeftInverse (fun f : ℕ → ↥(TauCeti.finiteSupportL2 ℝ) ↦ f 0) ι :=
    fun _ ↦ rfl
  have hcont : Continuous ι := continuous_pi fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      have heq : (fun x : ↥(TauCeti.finiteSupportL2 ℝ) ↦ ι x 0) = id := rfl
      exact heq ▸ continuous_id
    · have heq : (fun x : ↥(TauCeti.finiteSupportL2 ℝ) ↦ ι x n) = fun _ ↦ 0 :=
        funext fun _ ↦ ite_eq_right hn
      exact heq ▸ continuous_const
  have hclosed : Topology.IsClosedEmbedding ι :=
    hleft.isClosedEmbedding (continuous_apply 0) hcont
  exact not_isCompletelyMetrizableSpace_finiteSupportL2_aux hclosed.IsCompletelyMetrizableSpace

end TopologicalSpace

namespace MeasureTheory

section EndpointAndDiscreteObstructions

private lemma abs_sub_le_norm_of_continuous_ae_eq_top
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {f₁ f₂ : Lp ℝ ∞ μ} {g₁ g₂ : X → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hae₁ : (f₁ : X → ℝ) =ᵐ[μ] g₁) (hae₂ : (f₂ : X → ℝ) =ᵐ[μ] g₂) (x : X) :
    |g₁ x - g₂ x| ≤ ‖f₁ - f₂‖ := by
  have hae_diff : ((f₁ - f₂ : Lp ℝ ∞ μ) : X → ℝ) =ᵐ[μ] fun y ↦ g₁ y - g₂ y :=
    (Lp.coeFn_sub f₁ f₂).trans (hae₁.sub hae₂)
  have hae_bound : ∀ᵐ y ∂μ, |g₁ y - g₂ y| ≤ ‖f₁ - f₂‖ := by
    filter_upwards [hae_diff, ae_le_eLpNormEssSup (f := (f₁ - f₂ : Lp ℝ ∞ μ)) (μ := μ)]
      with y hy hb
    have hb' : ‖(f₁ - f₂ : Lp ℝ ∞ μ) y‖ₑ ≤ eLpNorm (f₁ - f₂ : Lp ℝ ∞ μ) ∞ μ :=
      hb.trans eLpNormEssSup_le_eLpNorm_top
    rw [hy, Real.eNorm_eq_ofReal_abs] at hb'
    have hfin : eLpNorm (f₁ - f₂ : Lp ℝ ∞ μ) ∞ μ ≠ ∞ := Lp.eLpNorm_ne_top (f₁ - f₂)
    rw [Lp.norm_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hb'
  by_contra hlt
  push Not at hlt
  let U : Set X := {y | ‖f₁ - f₂‖ < |g₁ y - g₂ y|}
  have hU_open : IsOpen U := isOpen_lt continuous_const (hg₁.sub hg₂).abs
  have hU_ne : U.Nonempty := ⟨x, hlt⟩
  have hU_null : μ U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_bound] with y hy hyU
    exact not_lt_of_ge hy hyU
  exact hU_open.measure_ne_zero μ hU_ne hU_null

/-- Under `Measure.IsOpenPosMeasure μ`, the subspace `PaperLib.MeasureTheory.unifContLpSet μ ∞`
of $L^\infty(X, \mu)$ is norm-closed. -/
theorem isClosed_unifContLpSet_top
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] :
    IsClosed (unifContLpSet μ ∞) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  have hrep : ∀ n : ℕ, ∃ g : X → ℝ, UniformContinuous g ∧ (u n : X → ℝ) =ᵐ[μ] g :=
    fun n ↦ mem_unifContLpSet_iff.mp (hu n)
  choose g hg_uc hg_ae using hrep
  have hcauchy_u : CauchySeq u := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy_u
  have hcauchy_pt : ∀ x : X, CauchySeq (fun n : ℕ ↦ g n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_u ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt
      (abs_sub_le_norm_of_continuous_ae_eq_top (hg_uc m).continuous (hg_uc n).continuous
        (hg_ae m) (hg_ae n) x) ?_
    simpa only [dist_eq_norm] using hN m hm n hn
  let gLim : X → ℝ := fun x ↦ limUnder atTop (fun n : ℕ ↦ g n x)
  have htend_pt : ∀ x : X, Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 (gLim x)) :=
    fun x ↦ (hcauchy_pt x).tendsto_limUnder
  have hunif_lim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : X, |g n x - gLim x| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_u (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hle_m : ∀ᶠ m in atTop, |g n x - g m x| ≤ ε / 2 := by
      filter_upwards [eventually_ge_atTop N] with m hm
      refine (abs_sub_le_norm_of_continuous_ae_eq_top (hg_uc n).continuous (hg_uc m).continuous
        (hg_ae n) (hg_ae m) x).trans ?_
      exact (le_of_lt (by simpa only [dist_eq_norm] using hN n hn m hm))
    have htend_abs : Tendsto (fun m : ℕ ↦ |g n x - g m x|) atTop (𝓝 |g n x - gLim x|) :=
      (tendsto_const_nhds.sub (htend_pt x)).abs
    exact (le_of_tendsto htend_abs hle_m).trans (by linarith)
  have hgLim_uc : UniformContinuous gLim := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif_lim (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hN_uc⟩ := Metric.uniformContinuous_iff.mp (hg_uc N) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hN N le_rfl x
    have h2 := hN N le_rfl y
    have h3 : |g N x - g N y| < ε / 3 := by simpa only [Real.dist_eq] using hN_uc hxy
    have htri : |gLim x - gLim y| ≤ |g N x - gLim x| + |g N x - g N y| + |g N y - gLim y| := by
      calc |gLim x - gLim y|
          = |(gLim x - g N x) + (g N x - g N y) + (g N y - gLim y)| := by ring_nf
        _ ≤ |gLim x - g N x + (g N x - g N y)| + |g N y - gLim y| := abs_add_le _ _
        _ ≤ |gLim x - g N x| + |g N x - g N y| + |g N y - gLim y| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |g N x - gLim x| + |g N x - g N y| + |g N y - gLim y| := by rw [abs_sub_comm]
    linarith
  have hae_lim : (f : X → ℝ) =ᵐ[μ] gLim := by
    have hae_step : ∀ k : ℕ, ∀ᵐ x ∂μ, |(f : X → ℝ) x - gLim x| ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
      set η : ℝ := 1 / (2 * ((k : ℝ) + 1))
      have hη : 0 < η := by positivity
      obtain ⟨N₁, hN₁⟩ := hunif_lim η hη
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim η hη
      let m := max N₁ N₂
      have hm₁ : N₁ ≤ m := le_max_left _ _
      have hm₂ : N₂ ≤ m := le_max_right _ _
      have hnorm_m : ‖u m - f‖ < η := by simpa only [dist_eq_norm] using hN₂ m hm₂
      have hae_diff : ((u m - f : Lp ℝ ∞ μ) : X → ℝ) =ᵐ[μ] fun x ↦ g m x - (f : X → ℝ) x :=
        (Lp.coeFn_sub (u m) f).trans ((hg_ae m).sub EventuallyEq.rfl)
      filter_upwards [hae_diff, ae_le_eLpNormEssSup (f := (u m - f : Lp ℝ ∞ μ)) (μ := μ)]
        with x hx hb
      have hb' : ‖(u m - f : Lp ℝ ∞ μ) x‖ₑ ≤ eLpNorm (u m - f : Lp ℝ ∞ μ) ∞ μ :=
        hb.trans eLpNormEssSup_le_eLpNorm_top
      rw [hx, Real.eNorm_eq_ofReal_abs] at hb'
      have hfin : eLpNorm (u m - f : Lp ℝ ∞ μ) ∞ μ ≠ ∞ := Lp.eLpNorm_ne_top (u m - f)
      have h_um_f : |g m x - (f : X → ℝ) x| ≤ ‖u m - f‖ := by
        rw [Lp.norm_def]
        exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hb'
      have h_um_lim : |g m x - gLim x| ≤ η := hN₁ m hm₁ x
      have hsum : |(f : X → ℝ) x - gLim x| ≤ 2 * η := by
        calc |(f : X → ℝ) x - gLim x|
            = |((f : X → ℝ) x - g m x) + (g m x - gLim x)| := by ring_nf
          _ ≤ |(f : X → ℝ) x - g m x| + |g m x - gLim x| := abs_add_le _ _
          _ = |g m x - (f : X → ℝ) x| + |g m x - gLim x| := by rw [abs_sub_comm]
          _ ≤ η + η := add_le_add (h_um_f.trans hnorm_m.le) h_um_lim
          _ = 2 * η := by ring
      have htwo_η : 2 * η = 1 / ((k : ℝ) + 1) := by
        dsimp only [η]
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk]
      exact htwo_η ▸ hsum
    filter_upwards [ae_all_iff.mpr hae_step] with x hx
    have h0 : |(f : X → ℝ) x - gLim x| ≤ 0 := by
      refine le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds ?_ hx
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        Tendsto.inv_tendsto_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      simpa only [one_div] using hinv
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  exact ⟨gLim, hgLim_uc, hae_lim⟩

/-- Under `Measure.IsOpenPosMeasure μ`, `↥(PaperLib.MeasureTheory.unifContLpSet μ ∞)` is
completely metrizable. -/
theorem isCompletelyMetrizableSpace_unifContLpSet_top
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] :
    IsCompletelyMetrizableSpace ↥(unifContLpSet μ ∞) :=
  (isClosed_unifContLpSet_top μ).isCompletelyMetrizableSpace

/-- On $\mathbb{Z}$ with counting measure `Measure.count`, every $L^p$-class belongs to
`PaperLib.MeasureTheory.unifContLpSet`, so `unifContLpSet Measure.count p = Set.univ`. -/
@[simp]
theorem unifContLpSet_int_count_eq_univ (p : ℝ≥0∞) :
    unifContLpSet (Measure.count : Measure ℤ) p = Set.univ := by
  ext f
  simp only [mem_unifContLpSet_iff, mem_univ, iff_true]
  refine ⟨(f : ℤ → ℝ), ?_, EventuallyEq.rfl⟩
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨1 / 2, by norm_num, fun {a b} hab ↦ ?_⟩
  have hab_eq : a = b := by
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hab
    have h0 : |a - b| < (1 : ℤ) := by
      exact_mod_cast hab.trans (by norm_num : (1 / 2 : ℝ) < ((1 : ℤ) : ℝ))
    have hnonneg : (0 : ℤ) ≤ |a - b| := abs_nonneg (a - b)
    have hzero : |a - b| = 0 := by omega
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  subst hab_eq
  simpa using hε

/-- On $\mathbb{Z}$ with counting measure `Measure.count`, `↥(unifContLpSet Measure.count p)` is
completely metrizable for every $1 \le p \le \infty$. -/
theorem isCompletelyMetrizableSpace_unifContLpSet_int_count (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsCompletelyMetrizableSpace ↥(unifContLpSet (Measure.count : Measure ℤ) p) := by
  have hclosed : IsClosed (unifContLpSet (Measure.count : Measure ℤ) p) := by
    rw [unifContLpSet_int_count_eq_univ]
    exact isClosed_univ
  exact hclosed.isCompletelyMetrizableSpace

end EndpointAndDiscreteObstructions

end MeasureTheory

end PaperLib
