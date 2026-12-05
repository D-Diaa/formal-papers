/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.ExpSchwartzKernel
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.ModulatedLCA
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Exponentially Decaying Schwartz Space $\mathcal{S}_E(G)$ and Isotypic Projections

Develops the canonical Haar measure, exponentially decaying Schwartz space $\mathcal{S}_E(G)$,
and compact isotypic projection $\Phi_{\chi|_{G_1}}$ on an $\mathbb{R}_{>0}$-modulated LCA group
$(G, |\cdot|_G, \tau)$:

1. **Canonical Haar measure $\mu_G$ on $G$
   (`PaperLib.PeriodicSchauder.ModulatedLCA.haarMeasure`)**:
   pushforward of $\mu_1 \otimes \mathrm{Leb}_{\mathbb{R}}$ along
   $G_1 \times \mathbb{R} \xrightarrow{\sim} G$, $(k, u) \mapsto k \cdot \tau(e^u)$, where
   $\mu_1 = \mathrm{haarProb}(G_1)$ is the normalized Haar probability measure on the compact
   norm-one subgroup $G_1$. We prove $\mu_G$ is a genuine left-invariant Haar measure on $G$
   (`PaperLib.PeriodicSchauder.ModulatedLCA.isHaarMeasure_haarMeasure`) and establish its Fubini
   disintegration formula (`PaperLib.PeriodicSchauder.ModulatedLCA.integral_haarMeasure_eq`).
2. **Exponentially decaying Schwartz space $\mathcal{S}_E(G)$ (`ExpSchwartzModulated M`)**:
   functions $\varphi : G \to \mathbb{C}$ whose slices $u \mapsto \varphi(k \cdot \tau(e^u))$ are
   smooth in $u$, jointly continuous on $G_1 \times \mathbb{R}$ for every $\partial_u^n$, and
   satisfy uniform super-exponential decay
   $\sup_{(k, u)} e^{m |u|} \|\partial_u^n \varphi(k \tau(e^u))\| < \infty$.
   Equipped with the canonical countable Fréchet seminorm family (`ExpSchwartzModulated.seminorm`).
3. **Isotypic projection $\Phi_{\chi|_{G_1}}$ and identification with $\mathcal{S}_E(\mathbb{R})$**:
   - `ExpSchwartzModulated.isotypicProjCLM`: continuous idempotent endomorphism
     $(\Phi_{\chi|_{G_1}} \varphi)(g) = \int_{G_1} \overline{\chi(k)}\,\varphi(k g)\,d\mu_1(k)$
     whose range is the closed $\chi|_{G_1}$-homogeneous subspace
     $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ (`range_isotypicProjCLM_eq_isotypicSubspace`).
   - `ExpSchwartzModulated.isotypicEquivReal`: topological linear isomorphism
     $H^0(\chi|_{G_1}, \mathcal{S}_E(G)) \simeq_L \mathcal{S}_E(\mathbb{R})$ via pullback along
     $\tau(e^{\cdot})$.

## Main declarations

- `PaperLib.PeriodicSchauder.ModulatedLCA.haarMeasure`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.isHaarMeasure_haarMeasure`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.integral_haarMeasure_eq`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.integrable_haarMeasure_iff`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.slice`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.expSeminorm`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.seminorm`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.translateCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.diffOpCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isotypicSubspace`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isotypicProjCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isotypicProjCLM_idempotent`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.range_isotypicProjCLM_eq_isotypicSubspace`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isClosed_range_isotypicProjCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isotypicEquivReal`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal

/-! ### 1. Canonical Haar measure on an $\mathbb{R}_{>0}$-modulated LCA group -/

namespace PaperLib.PeriodicSchauder.ModulatedLCA

section HaarMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The canonical Haar measure $\mu_G$ on an $\mathbb{R}_{>0}$-modulated LCA group $G$, obtained
by pushing forward $\mathrm{haarProb}(G_1) \otimes \mathrm{Leb}_{\mathbb{R}}$ along
$(k, u) \mapsto k \cdot \tau(e^u)$. -/
noncomputable def haarMeasure (M : ModulatedLCA G) : Measure G :=
  Measure.map M.prodRealEquiv.symm
    ((TauCeti.haarProb M.normOne).prod (volume : Measure ℝ))

theorem haarMeasure_def (M : ModulatedLCA G) :
    M.haarMeasure =
      Measure.map M.prodRealEquiv.symm
        ((TauCeti.haarProb M.normOne).prod (volume : Measure ℝ)) := rfl

/-- `M.haarMeasure` is a left-invariant measure on `G`. -/
instance isMulLeftInvariant_haarMeasure (M : ModulatedLCA G) :
    M.haarMeasure.IsMulLeftInvariant := by
  constructor
  intro g
  set k₀ : M.normOne := M.projNormOne g
  set u₀ : ℝ := M.logNorm g
  have hg_eq : g = (k₀ : G) * M.expSection u₀ := M.eq_projNormOne_mul_expSection g
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  let μp : Measure (M.normOne × ℝ) := μ₁.prod (volume : Measure ℝ)
  let L : M.normOne × ℝ → M.normOne × ℝ := fun p ↦ (k₀ * p.1, u₀ + p.2)
  have hL_meas : Measurable L :=
    ((continuous_const.mul continuous_fst).prodMk (continuous_const.add continuous_snd)).measurable
  have hcomp : ((fun x : G ↦ g * x) ∘ M.prodRealEquiv.symm) =
      M.prodRealEquiv.symm ∘ L := by
    ext ⟨k, u⟩
    simp only [Function.comp_apply, L]
    rw [M.prodRealEquiv_symm_mul k₀ k u₀ u]
    simp [hg_eq]
  have hmp_L : MeasurePreserving L μp μp :=
    (measurePreserving_mul_left μ₁ k₀).prod (measurePreserving_add_left (volume : Measure ℝ) u₀)
  have hg_meas : Measurable (fun x : G ↦ g * x) := (continuous_const.mul continuous_id).measurable
  rw [haarMeasure_def, Measure.map_map hg_meas
    M.prodRealEquiv.symm.continuous.measurable, hcomp,
    ← Measure.map_map M.prodRealEquiv.symm.continuous.measurable hL_meas, hmp_L.map_eq]

/-- `M.haarMeasure` is a genuine Haar measure on `G`. -/
instance isHaarMeasure_haarMeasure (M : ModulatedLCA G) :
    M.haarMeasure.IsHaarMeasure := by
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  let μp : Measure (M.normOne × ℝ) := μ₁.prod (volume : Measure ℝ)
  have hopen : Measure.IsOpenPosMeasure μp := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    obtain ⟨⟨k, u⟩, hku⟩ := hUne
    rw [isOpen_prod_iff] at hU
    obtain ⟨V, W, hV, hW, hkV, huW, hsub⟩ := hU k u hku
    have hpos : 0 < μp (V ×ˢ W) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hV.measure_ne_zero μ₁ ⟨k, hkV⟩)
        (hW.measure_ne_zero volume ⟨u, huW⟩)
    exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))
  have hfin : IsFiniteMeasureOnCompacts μp := by
    refine ⟨fun K hK ↦ ?_⟩
    have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hsub : K ⊆ Set.univ ×ˢ (Prod.snd '' K) := fun p hp ↦ ⟨Set.mem_univ _, ⟨p, hp, rfl⟩⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top μ₁ _) hK2.measure_lt_top
  refine
    { lt_top_of_isCompact := fun K hK ↦ by
        rw [haarMeasure_def,
          Measure.map_apply M.prodRealEquiv.symm.continuous.measurable hK.measurableSet]
        have hcomp_pre : IsCompact (M.prodRealEquiv.symm ⁻¹' K) := by
          have heq : M.prodRealEquiv.symm ⁻¹' K = M.prodRealEquiv '' K := by
            ext p
            constructor
            · intro hp
              exact ⟨M.prodRealEquiv.symm p, hp, M.prodRealEquiv.apply_symm_apply p⟩
            · rintro ⟨x, hx, rfl⟩
              rw [Set.mem_preimage, M.prodRealEquiv.symm_apply_apply]
              exact hx
          rw [heq]
          exact hK.image M.prodRealEquiv.continuous
        exact hcomp_pre.measure_lt_top
      open_pos := fun U hU hUne ↦ by
        rw [haarMeasure_def,
          Measure.map_apply M.prodRealEquiv.symm.continuous.measurable hU.measurableSet]
        have hopen_pre : IsOpen (M.prodRealEquiv.symm ⁻¹' U) :=
          hU.preimage M.prodRealEquiv.symm.continuous
        have hne_pre : (M.prodRealEquiv.symm ⁻¹' U).Nonempty := by
          obtain ⟨g, hg⟩ := hUne
          exact ⟨M.prodRealEquiv g, by
            rw [Set.mem_preimage, M.prodRealEquiv.symm_apply_apply]
            exact hg⟩
        exact hopen_pre.measure_ne_zero μp hne_pre }

/-- Disintegration / Fubini formula for integration against `M.haarMeasure`:
`∫ g, f g ∂M.haarMeasure = ∫ k, (∫ u, f (k * τ(exp u))) ∂haarProb G₁`. -/
theorem integral_haarMeasure_eq (M : ModulatedLCA G) {f : G → ℂ}
    (hf : Integrable (fun p : M.normOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2))
      ((TauCeti.haarProb M.normOne).prod (volume : Measure ℝ))) :
    ∫ g, f g ∂M.haarMeasure =
      ∫ k : M.normOne, (∫ u : ℝ, f ((k : G) * M.expSection u)) ∂TauCeti.haarProb M.normOne := by
  rw [haarMeasure_def]
  change ∫ g, f g ∂Measure.map M.prodRealEquiv.symm.toMeasurableEquiv
      ((TauCeti.haarProb M.normOne).prod (volume : Measure ℝ)) = _
  rw [integral_map_equiv M.prodRealEquiv.symm.toMeasurableEquiv f]
  exact integral_prod (fun p : M.normOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2)) hf

/-- Integrability of `f : G → ℂ` with respect to `M.haarMeasure` is equivalent to product
integrability of `(k, u) ↦ f (k * τ(exp u))`. -/
theorem integrable_haarMeasure_iff (M : ModulatedLCA G) (f : G → ℂ) :
    Integrable f M.haarMeasure ↔
      Integrable (fun p : M.normOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2))
        ((TauCeti.haarProb M.normOne).prod (volume : Measure ℝ)) := by
  rw [haarMeasure_def]
  exact M.prodRealEquiv.symm.toMeasurableEquiv.measurableEmbedding.integrable_map_iff

end HaarMeasure

end PaperLib.PeriodicSchauder.ModulatedLCA

namespace PeriodicSchauder.Monogenic

open PaperLib.PeriodicSchauder

/-! ### 2. Exponentially decaying Schwartz space $\mathcal{S}_E(G)$ -/

section ExpSchwartzModulatedSpace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- The **exponentially decaying Schwartz–Bruhat space** $\mathcal{S}_E(G)$ on an
$\mathbb{R}_{>0}$-modulated LCA group `G`: functions $\varphi : G \to \mathbb{C}$ whose slices
$u \mapsto \varphi(k \cdot \tau(e^u))$ are $C^\infty$, have jointly continuous derivatives
$(k, u) \mapsto \partial_u^n \varphi(k \cdot \tau(e^u))$ on $G_1 \times \mathbb{R}$, and satisfy
uniform super-exponential decay
$\sup_{(k, u)} e^{m |u|} \|\partial_u^n \varphi(k \tau(e^u))\| < \infty$. -/
@[ext]
structure ExpSchwartzModulated (M : ModulatedLCA G) where
  /-- The underlying function `G → ℂ`. -/
  toFun : G → ℂ
  /-- Every `G₁`-slice `u ↦ toFun (k * τ(exp u))` is `C^∞`. -/
  smoothSlice' : ∀ k : M.normOne, ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ toFun ((k : G) * M.expSection u))
  /-- Joint continuity of every `u`-derivative on `G₁ × ℝ`. -/
  continuous_iteratedDerivSlice' : ∀ n : ℕ, Continuous (fun p : M.normOne × ℝ ↦
    iteratedDeriv n (fun u : ℝ ↦ toFun ((p.1 : G) * M.expSection u)) p.2)
  /-- Uniform super-exponential decay in `u` across `G₁`. -/
  decay' : ∀ (m n : ℕ), ∃ C : ℝ, ∀ (k : M.normOne) (u : ℝ),
    Real.exp ((m : ℝ) * |u|) *
      ‖iteratedDeriv n (fun v : ℝ ↦ toFun ((k : G) * M.expSection v)) u‖ ≤ C

namespace ExpSchwartzModulated

variable {M : ModulatedLCA G}

instance : FunLike (ExpSchwartzModulated M) G ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : G → ℂ)
    (hs : ∀ k : M.normOne, ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ f ((k : G) * M.expSection u)))
    (hc : ∀ n : ℕ, Continuous (fun p : M.normOne × ℝ ↦
      iteratedDeriv n (fun u : ℝ ↦ f ((p.1 : G) * M.expSection u)) p.2))
    (hd : ∀ (m n : ℕ), ∃ C : ℝ, ∀ (k : M.normOne) (u : ℝ),
      Real.exp ((m : ℝ) * |u|) *
        ‖iteratedDeriv n (fun v : ℝ ↦ f ((k : G) * M.expSection v)) u‖ ≤ C) :
    ⇑(mk f hs hc hd) = f := rfl

/-- The `k`-slice `u ↦ φ (k * τ(exp u))` of `φ : ExpSchwartzModulated M` as an element of
`ExpSchwartzReal`. -/
noncomputable def slice (φ : ExpSchwartzModulated M) (k : M.normOne) : ExpSchwartzReal where
  toFun u := φ ((k : G) * M.expSection u)
  smooth' := φ.smoothSlice' k
  decay' m n := by
    obtain ⟨C, hC⟩ := φ.decay' m n
    exact ⟨C, fun u ↦ hC k u⟩

@[simp, grind =]
theorem slice_apply (φ : ExpSchwartzModulated M) (k : M.normOne) (u : ℝ) :
    φ.slice k u = φ ((k : G) * M.expSection u) := rfl

@[fun_prop]
theorem continuous (φ : ExpSchwartzModulated M) : Continuous φ := by
  have h0 : Continuous (fun p : M.normOne × ℝ ↦ φ ((p.1 : G) * M.expSection p.2)) := by
    have hc := φ.continuous_iteratedDerivSlice' 0
    have heq : (fun p : M.normOne × ℝ ↦
        iteratedDeriv 0 (fun u : ℝ ↦ φ.toFun ((p.1 : G) * M.expSection u)) p.2) =
        fun p : M.normOne × ℝ ↦ φ ((p.1 : G) * M.expSection p.2) := by
      ext p
      exact congr_fun (iteratedDeriv_zero (𝕜 := ℝ)
        (f := fun u : ℝ ↦ φ.toFun ((p.1 : G) * M.expSection u))) p.2
    rwa [heq] at hc
  have hcomp : (⇑φ : G → ℂ) =
      (fun p : M.normOne × ℝ ↦ φ ((p.1 : G) * M.expSection p.2)) ∘ M.prodRealEquiv := by
    ext g
    simp only [Function.comp_apply, ModulatedLCA.prodRealEquiv_apply]
    exact congr_arg φ (M.eq_projNormOne_mul_expSection g)
  rw [hcomp]
  exact h0.comp M.prodRealEquiv.continuous

theorem bddAbove_exp_mul_norm_iteratedDeriv (φ : ExpSchwartzModulated M) (m n : ℕ) :
    BddAbove (Set.range fun p : M.normOne × ℝ ↦
      Real.exp ((m : ℝ) * |p.2|) * ‖iteratedDeriv n (φ.slice p.1) p.2‖) := by
  obtain ⟨C, hC⟩ := φ.decay' m n
  exact ⟨C, by rintro _ ⟨⟨k, u⟩, rfl⟩; exact hC k u⟩

instance : Zero (ExpSchwartzModulated M) where
  zero :=
    ⟨fun _ ↦ 0, fun _ ↦ contDiff_const, fun n ↦ by
      have : (fun p : M.normOne × ℝ ↦ iteratedDeriv n (fun _ : ℝ ↦ (0 : ℂ)) p.2) = fun _ ↦ 0 := by
        ext p; exact iteratedDeriv_const_zero
      rw [this]; exact continuous_const,
      fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩

instance : Add (ExpSchwartzModulated M) where
  add φ ψ :=
    ⟨fun g ↦ φ g + ψ g,
      fun k ↦ (φ.smoothSlice' k).add (ψ.smoothSlice' k),
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ φ ((p.1 : G) * M.expSection u) +
                ψ ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ φ ((p.1 : G) * M.expSection u)) p.2 +
              iteratedDeriv n (fun u : ℝ ↦ ψ ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩
          exact iteratedDeriv_add ((φ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
            ((ψ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
        rw [heq]
        exact (φ.continuous_iteratedDerivSlice' n).add (ψ.continuous_iteratedDerivSlice' n),
      fun m n ↦ by
        obtain ⟨C₁, hC₁⟩ := φ.decay' m n
        obtain ⟨C₂, hC₂⟩ := ψ.decay' m n
        refine ⟨C₁ + C₂, fun k u ↦ ?_⟩
        have hadd : iteratedDeriv n
            (fun v : ℝ ↦ φ ((k : G) * M.expSection v) + ψ ((k : G) * M.expSection v)) u =
            iteratedDeriv n (fun v : ℝ ↦ φ ((k : G) * M.expSection v)) u +
            iteratedDeriv n (fun v : ℝ ↦ ψ ((k : G) * M.expSection v)) u :=
          iteratedDeriv_add ((φ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
            ((ψ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
        rw [hadd]
        calc Real.exp ((m : ℝ) * |u|) *
              ‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u +
                iteratedDeriv n (fun v ↦ ψ ((k : G) * M.expSection v)) u‖
            ≤ Real.exp ((m : ℝ) * |u|) *
                (‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u‖ +
                  ‖iteratedDeriv n (fun v ↦ ψ ((k : G) * M.expSection v)) u‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * |u|) *
                ‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u‖ +
              Real.exp ((m : ℝ) * |u|) *
                ‖iteratedDeriv n (fun v ↦ ψ ((k : G) * M.expSection v)) u‖ := by ring
          _ ≤ C₁ + C₂ := add_le_add (hC₁ k u) (hC₂ k u)⟩

instance : Neg (ExpSchwartzModulated M) where
  neg φ :=
    ⟨fun g ↦ -φ g,
      fun k ↦ (φ.smoothSlice' k).neg,
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ -φ ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              -iteratedDeriv n (fun u : ℝ ↦ φ ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩; exact iteratedDeriv_neg n _ u
        rw [heq]; exact (φ.continuous_iteratedDerivSlice' n).neg,
      fun m n ↦ by
        obtain ⟨C, hC⟩ := φ.decay' m n
        refine ⟨C, fun k u ↦ ?_⟩
        have hneg : iteratedDeriv n (fun v : ℝ ↦ -φ ((k : G) * M.expSection v)) u =
            -iteratedDeriv n (fun v : ℝ ↦ φ ((k : G) * M.expSection v)) u :=
          iteratedDeriv_neg n _ u
        rw [hneg, norm_neg]
        exact hC k u⟩

instance : Sub (ExpSchwartzModulated M) where
  sub φ ψ :=
    ⟨fun g ↦ φ g - ψ g,
      fun k ↦ (φ.smoothSlice' k).sub (ψ.smoothSlice' k),
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ φ ((p.1 : G) * M.expSection u) -
                ψ ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ φ ((p.1 : G) * M.expSection u)) p.2 -
              iteratedDeriv n (fun u : ℝ ↦ ψ ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩
          exact iteratedDeriv_sub ((φ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
            ((ψ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
        rw [heq]
        exact (φ.continuous_iteratedDerivSlice' n).sub (ψ.continuous_iteratedDerivSlice' n),
      fun m n ↦ by
        obtain ⟨C₁, hC₁⟩ := φ.decay' m n
        obtain ⟨C₂, hC₂⟩ := ψ.decay' m n
        refine ⟨C₁ + C₂, fun k u ↦ ?_⟩
        have hsub : iteratedDeriv n
            (fun v : ℝ ↦ φ ((k : G) * M.expSection v) - ψ ((k : G) * M.expSection v)) u =
            iteratedDeriv n (fun v : ℝ ↦ φ ((k : G) * M.expSection v)) u -
            iteratedDeriv n (fun v : ℝ ↦ ψ ((k : G) * M.expSection v)) u :=
          iteratedDeriv_sub ((φ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
            ((ψ.smoothSlice' k).contDiffAt.of_le (mod_cast le_top))
        rw [hsub]
        calc Real.exp ((m : ℝ) * |u|) *
              ‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u -
                iteratedDeriv n (fun v ↦ ψ ((k : G) * M.expSection v)) u‖
            ≤ Real.exp ((m : ℝ) * |u|) *
                (‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u‖ +
                  ‖iteratedDeriv n (fun v ↦ ψ ((k : G) * M.expSection v)) u‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * |u|) *
                ‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u‖ +
              Real.exp ((m : ℝ) * |u|) *
                ‖iteratedDeriv n (fun v ↦ ψ ((k : G) * M.expSection v)) u‖ := by ring
          _ ≤ C₁ + C₂ := add_le_add (hC₁ k u) (hC₂ k u)⟩

instance : SMul ℂ (ExpSchwartzModulated M) where
  smul c φ :=
    ⟨fun g ↦ c * φ g,
      fun k ↦ contDiff_const.mul (φ.smoothSlice' k),
      fun n ↦ by
        have heq : (fun p : M.normOne × ℝ ↦
              iteratedDeriv n (fun u : ℝ ↦ c * φ ((p.1 : G) * M.expSection u)) p.2) =
            fun p : M.normOne × ℝ ↦
              c * iteratedDeriv n (fun u : ℝ ↦ φ ((p.1 : G) * M.expSection u)) p.2 := by
          ext ⟨k, u⟩
          exact iteratedDeriv_const_smul_field c (f := fun v ↦ φ ((k : G) * M.expSection v))
        rw [heq]; exact continuous_const.mul (φ.continuous_iteratedDerivSlice' n),
      fun m n ↦ by
        obtain ⟨C, hC⟩ := φ.decay' m n
        refine ⟨‖c‖ * max C 0, fun k u ↦ ?_⟩
        have hsm : iteratedDeriv n (fun v : ℝ ↦ c * φ ((k : G) * M.expSection v)) u =
            c * iteratedDeriv n (fun v : ℝ ↦ φ ((k : G) * M.expSection v)) u :=
          iteratedDeriv_const_smul_field c (f := fun v ↦ φ ((k : G) * M.expSection v))
        rw [hsm, norm_mul]
        calc Real.exp ((m : ℝ) * |u|) *
              (‖c‖ * ‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u‖)
            = ‖c‖ * (Real.exp ((m : ℝ) * |u|) *
                ‖iteratedDeriv n (fun v ↦ φ ((k : G) * M.expSection v)) u‖) := by ring
          _ ≤ ‖c‖ * max C 0 :=
              mul_le_mul_of_nonneg_left ((hC k u).trans (le_max_left C 0)) (norm_nonneg c)⟩

instance : SMul ℝ (ExpSchwartzModulated M) where smul r φ := (r : ℂ) • φ

instance : SMul ℕ (ExpSchwartzModulated M) where smul n φ := (n : ℂ) • φ

instance : SMul ℤ (ExpSchwartzModulated M) where smul z φ := (z : ℂ) • φ

@[simp] theorem coe_zero : ⇑(0 : ExpSchwartzModulated M) = 0 := rfl

@[simp] theorem coe_add (φ ψ : ExpSchwartzModulated M) : ⇑(φ + ψ) = ⇑φ + ⇑ψ := rfl

@[simp] theorem coe_neg (φ : ExpSchwartzModulated M) : ⇑(-φ) = -⇑φ := rfl

@[simp] theorem coe_sub (φ ψ : ExpSchwartzModulated M) : ⇑(φ - ψ) = ⇑φ - ⇑ψ := rfl

@[simp] theorem coe_smul (c : ℂ) (φ : ExpSchwartzModulated M) :
    ⇑(c • φ) = fun g ↦ c * φ g := rfl

@[simp] theorem coe_real_smul (r : ℝ) (φ : ExpSchwartzModulated M) :
    ⇑(r • φ) = fun g ↦ (r : ℂ) * φ g := rfl

instance : AddCommGroup (ExpSchwartzModulated M) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun φ n ↦ by ext g; change (n : ℂ) * φ g = (n • (⇑φ : G → ℂ)) g; simp [nsmul_eq_mul])
    (fun φ z ↦ by ext g; change (z : ℂ) * φ g = (z • (⇑φ : G → ℂ)) g; simp [zsmul_eq_mul])

instance : Module ℂ (ExpSchwartzModulated M) :=
  DFunLike.coe_injective.module ℂ
    { toFun := fun φ ↦ (φ : G → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (ExpSchwartzModulated M) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun φ ↦ (φ : G → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun r φ ↦ by ext g; change (r : ℂ) * φ g = r • φ g; rw [Complex.real_smul])

instance : IsScalarTower ℝ ℂ (ExpSchwartzModulated M) where
  smul_assoc r c φ := by ext g; change ((r : ℂ) * c) * φ g = (r : ℂ) * (c * φ g); ring

/-- The `(m, n)`-th exponential-weight seminorm on `ExpSchwartzModulated M`. -/
noncomputable def expSeminorm (M : ModulatedLCA G) (m n : ℕ) :
    Seminorm ℂ (ExpSchwartzModulated M) where
  toFun φ := ⨆ p : M.normOne × ℝ, Real.exp ((m : ℝ) * |p.2|) * ‖iteratedDeriv n (φ.slice p.1) p.2‖
  map_zero' := by
    have hpt : ∀ p : M.normOne × ℝ,
        Real.exp ((m : ℝ) * |p.2|) *
          ‖iteratedDeriv n ((0 : ExpSchwartzModulated M).slice p.1) p.2‖ = 0 := fun p ↦ by
      have hz : iteratedDeriv n ((0 : ExpSchwartzModulated M).slice p.1) p.2 = 0 := by
        change iteratedDeriv n (0 : ℝ → ℂ) p.2 = 0
        exact iteratedDeriv_const_zero
      rw [hz, norm_zero, mul_zero]
    simp_rw [hpt]
    exact ciSup_const
  add_le' φ ψ := by
    refine ciSup_le fun p ↦ ?_
    have hadd : iteratedDeriv n ((φ + ψ).slice p.1) p.2 =
        iteratedDeriv n (φ.slice p.1) p.2 + iteratedDeriv n (ψ.slice p.1) p.2 :=
      iteratedDeriv_add ((φ.smoothSlice' p.1).contDiffAt.of_le (mod_cast le_top))
        ((ψ.smoothSlice' p.1).contDiffAt.of_le (mod_cast le_top))
    rw [hadd]
    calc Real.exp ((m : ℝ) * |p.2|) *
          ‖iteratedDeriv n (φ.slice p.1) p.2 + iteratedDeriv n (ψ.slice p.1) p.2‖
        ≤ Real.exp ((m : ℝ) * |p.2|) *
            (‖iteratedDeriv n (φ.slice p.1) p.2‖ + ‖iteratedDeriv n (ψ.slice p.1) p.2‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos ((m : ℝ) * |p.2|)).le
      _ = Real.exp ((m : ℝ) * |p.2|) * ‖iteratedDeriv n (φ.slice p.1) p.2‖ +
          Real.exp ((m : ℝ) * |p.2|) * ‖iteratedDeriv n (ψ.slice p.1) p.2‖ := by ring
      _ ≤ (⨆ q : M.normOne × ℝ, Real.exp ((m : ℝ) * |q.2|) * ‖iteratedDeriv n (φ.slice q.1) q.2‖) +
          (⨆ q : M.normOne × ℝ, Real.exp ((m : ℝ) * |q.2|) * ‖iteratedDeriv n (ψ.slice q.1) q.2‖) :=
          add_le_add (le_ciSup (φ.bddAbove_exp_mul_norm_iteratedDeriv m n) p)
            (le_ciSup (ψ.bddAbove_exp_mul_norm_iteratedDeriv m n) p)
  neg' φ := by
    congr 1; ext p
    have hneg : iteratedDeriv n ((-φ).slice p.1) p.2 = -iteratedDeriv n (φ.slice p.1) p.2 :=
      iteratedDeriv_neg n (φ.slice p.1) p.2
    rw [hneg, norm_neg]
  smul' c φ := by
    have hsmul : ∀ p : M.normOne × ℝ,
        Real.exp ((m : ℝ) * |p.2|) * ‖iteratedDeriv n ((c • φ).slice p.1) p.2‖ =
          ‖c‖ * (Real.exp ((m : ℝ) * |p.2|) * ‖iteratedDeriv n (φ.slice p.1) p.2‖) := fun p ↦ by
      have h : iteratedDeriv n ((c • φ).slice p.1) p.2 = c * iteratedDeriv n (φ.slice p.1) p.2 :=
        iteratedDeriv_const_smul_field c (f := ⇑(φ.slice p.1)) (n := n) (x := p.2)
      rw [h, norm_mul]; ring
    simp_rw [hsmul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem exp_mul_norm_iteratedDeriv_le (m n : ℕ) (φ : ExpSchwartzModulated M)
    (k : M.normOne) (u : ℝ) :
    Real.exp ((m : ℝ) * |u|) * ‖iteratedDeriv n (φ.slice k) u‖ ≤ expSeminorm M m n φ :=
  le_ciSup (φ.bddAbove_exp_mul_norm_iteratedDeriv m n) (k, u)

theorem norm_iteratedDeriv_le_exp_neg (m n : ℕ) (φ : ExpSchwartzModulated M)
    (k : M.normOne) (u : ℝ) :
    ‖iteratedDeriv n (φ.slice k) u‖ ≤ expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|)) := by
  have h := exp_mul_norm_iteratedDeriv_le m n φ k u
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_comm (Real.exp ((m : ℝ) * |u|)) ‖iteratedDeriv n (φ.slice k) u‖]

theorem expSeminorm_le_of_forall (m n : ℕ) (φ : ExpSchwartzModulated M) {C : ℝ}
    (h : ∀ (k : M.normOne) (u : ℝ),
      Real.exp ((m : ℝ) * |u|) * ‖iteratedDeriv n (φ.slice k) u‖ ≤ C) :
    expSeminorm M m n φ ≤ C :=
  ciSup_le fun p ↦ h p.1 p.2

theorem expSeminorm_slice_le (m n : ℕ) (φ : ExpSchwartzModulated M) (k : M.normOne) :
    ExpSchwartzReal.expSeminorm m n (φ.slice k) ≤ expSeminorm M m n φ :=
  ExpSchwartzReal.expSeminorm_le_of_forall m n (φ.slice k) fun u ↦
    exp_mul_norm_iteratedDeriv_le m n φ k u

/-- Monotone countable seminorm family on `ExpSchwartzModulated M`. -/
noncomputable def seminorm (M : ModulatedLCA G) (r : ℕ) :
    Seminorm ℂ (ExpSchwartzModulated M) :=
  ∑ m ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1), expSeminorm M m n

private lemma finset_sum_seminorm_apply {ι : Type*} (s : Finset ι)
    (p : ι → Seminorm ℂ (ExpSchwartzModulated M)) (φ : ExpSchwartzModulated M) :
    (∑ i ∈ s, p i) φ = ∑ i ∈ s, p i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem seminorm_apply (r : ℕ) (φ : ExpSchwartzModulated M) :
    seminorm M r φ =
      ∑ m ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1), expSeminorm M m n φ := by
  rw [seminorm, finset_sum_seminorm_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact finset_sum_seminorm_apply (Finset.range (r + 1)) (expSeminorm M m) φ

theorem expSeminorm_le_seminorm {m n r : ℕ} (hm : m ≤ r) (hn : n ≤ r)
    (φ : ExpSchwartzModulated M) :
    expSeminorm M m n φ ≤ seminorm M r φ := by
  rw [seminorm_apply]
  have hinner : expSeminorm M m n φ ≤ ∑ j ∈ Finset.range (r + 1), expSeminorm M m j φ :=
    Finset.single_le_sum (fun j _ ↦ apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact hinner.trans (Finset.single_le_sum
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

theorem seminorm_slice_le (r : ℕ) (φ : ExpSchwartzModulated M) (k : M.normOne) :
    ExpSchwartzReal.seminorm r (φ.slice k) ≤ seminorm M r φ := by
  rw [ExpSchwartzReal.seminorm_apply, seminorm_apply]
  exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ expSeminorm_slice_le m n φ k

/-- Canonical uniform space structure on `ExpSchwartzModulated M`. -/
noncomputable instance instUniformSpace : UniformSpace (ExpSchwartzModulated M) :=
  (SeminormFamily.moduleFilterBasis (seminorm M)).toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (ExpSchwartzModulated M) :=
  (SeminormFamily.moduleFilterBasis (seminorm M)).toAddGroupFilterBasis.isUniformAddGroup

theorem withSeminorms : WithSeminorms (seminorm M) := ⟨rfl⟩

instance instContinuousSMul : ContinuousSMul ℂ (ExpSchwartzModulated M) :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (ExpSchwartzModulated M) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ExpSchwartzModulated M) :=
  withSeminorms.toLocallyConvexSpace

theorem norm_apply_le_expSeminorm (φ : ExpSchwartzModulated M) (g : G) :
    ‖φ g‖ ≤ expSeminorm M 0 0 φ := by
  have hraw := exp_mul_norm_iteratedDeriv_le 0 0 φ (M.projNormOne g) (M.logNorm g)
  rw [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, iteratedDeriv_zero, slice_apply,
    ← M.eq_projNormOne_mul_expSection g] at hraw
  exact hraw

instance instT2Space : T2Space (ExpSchwartzModulated M) := by
  have _ : T1Space (ExpSchwartzModulated M) := withSeminorms.T1_of_separating fun φ hφ ↦ by
    have hex : ∃ g : G, φ g ≠ 0 := by
      by_contra! hall
      exact hφ (by ext g; exact hall g)
    obtain ⟨g, hg⟩ := hex
    refine ⟨0, ne_of_gt ?_⟩
    exact (norm_pos_iff.mpr hg).trans_le
      ((norm_apply_le_expSeminorm φ g).trans (expSeminorm_le_seminorm le_rfl le_rfl φ))
  infer_instance

/-- Underlying function of left translation by `a : G` on `ExpSchwartzModulated M`. -/
noncomputable def translateFun (a : G) (φ : ExpSchwartzModulated M) :
    ExpSchwartzModulated M :=
  let ka : M.normOne := M.projNormOne a
  let ua : ℝ := M.logNorm a
  have ha_eq : ∀ (k : M.normOne) (u : ℝ),
      a * ((k : G) * M.expSection u) = ((ka * k : M.normOne) : G) * M.expSection (u + ua) := by
    intro k u
    have h1 : a = (ka : G) * M.expSection ua := M.eq_projNormOne_mul_expSection a
    rw [h1, Subgroup.coe_mul, M.expSection_add]
    ac_rfl
  ⟨fun g ↦ φ (a * g),
    fun k ↦ by
      have hfun : (fun u : ℝ ↦ φ (a * ((k : G) * M.expSection u))) =
          fun u : ℝ ↦ φ (((ka * k : M.normOne) : G) * M.expSection (u + ua)) :=
        funext fun u ↦ congr_arg φ (ha_eq k u)
      rw [hfun]
      exact (φ.smoothSlice' (ka * k)).comp (contDiff_id.add contDiff_const),
    fun n ↦ by
      have hfun : (fun p : M.normOne × ℝ ↦
            iteratedDeriv n (fun u : ℝ ↦ φ (a * ((p.1 : G) * M.expSection u))) p.2) =
          fun p : M.normOne × ℝ ↦
            iteratedDeriv n (fun u : ℝ ↦ φ (((ka * p.1 : M.normOne) : G) * M.expSection u))
              (p.2 + ua) := by
        ext ⟨k, u⟩
        have hslice : (fun v : ℝ ↦ φ (a * ((k : G) * M.expSection v))) =
            fun v : ℝ ↦ (fun w ↦ φ (((ka * k : M.normOne) : G) * M.expSection w)) (v + ua) :=
          funext fun v ↦ congr_arg φ (ha_eq k v)
        rw [hslice]
        exact iteratedDeriv_comp_add_right n
          (fun v ↦ φ (((ka * k : M.normOne) : G) * M.expSection v)) ua u
      rw [hfun]
      exact (φ.continuous_iteratedDerivSlice' n).comp
        ((continuous_const.mul continuous_fst).prodMk (continuous_snd.add continuous_const)),
    fun m n ↦ by
      obtain ⟨C, hC⟩ := φ.decay' m n
      refine ⟨Real.exp ((m : ℝ) * |ua|) * max C 0, fun k u ↦ ?_⟩
      have hslice : (fun v : ℝ ↦ φ (a * ((k : G) * M.expSection v))) =
          fun v : ℝ ↦ (fun w ↦ φ (((ka * k : M.normOne) : G) * M.expSection w)) (v + ua) :=
        funext fun v ↦ congr_arg φ (ha_eq k v)
      rw [hslice]
      have hcomp := iteratedDeriv_comp_add_right n
        (fun w ↦ φ (((ka * k : M.normOne) : G) * M.expSection w)) ua u
      rw [hcomp]
      have htri : |u| ≤ |u + ua| + |ua| := by simpa using abs_add_le (u + ua) (-ua)
      calc Real.exp ((m : ℝ) * |u|) *
            ‖iteratedDeriv n (fun v ↦ φ (((ka * k : M.normOne) : G) * M.expSection v))
              (u + ua)‖
          ≤ Real.exp ((m : ℝ) * (|u + ua| + |ua|)) *
              ‖iteratedDeriv n (fun v ↦ φ (((ka * k : M.normOne) : G) * M.expSection v))
                (u + ua)‖ := by gcongr
        _ = Real.exp ((m : ℝ) * |ua|) *
              (Real.exp ((m : ℝ) * |u + ua|) *
                ‖iteratedDeriv n (fun v ↦ φ (((ka * k : M.normOne) : G) * M.expSection v))
                  (u + ua)‖) := by rw [mul_add, Real.exp_add]; ring
        _ ≤ Real.exp ((m : ℝ) * |ua|) * max C 0 :=
            mul_le_mul_of_nonneg_left ((hC (ka * k) (u + ua)).trans (le_max_left C 0))
              (Real.exp_pos _).le⟩

/-- Left translation by `a : G` on `ExpSchwartzModulated M`: `(translateCLM a φ)(g) = φ (a * g)`. -/
noncomputable def translateCLM (a : G) :
    ExpSchwartzModulated M →L[ℂ] ExpSchwartzModulated M :=
  let ka : M.normOne := M.projNormOne a
  let ua : ℝ := M.logNorm a
  have ha_eq : ∀ (k : M.normOne) (u : ℝ),
      a * ((k : G) * M.expSection u) = ((ka * k : M.normOne) : G) * M.expSection (u + ua) := by
    intro k u
    have h1 : a = (ka : G) * M.expSection ua := M.eq_projNormOne_mul_expSection a
    rw [h1, Subgroup.coe_mul, M.expSection_add]
    ac_rfl
  let toLin : ExpSchwartzModulated M →ₗ[ℂ] ExpSchwartzModulated M :=
    { toFun := translateFun a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded withSeminorms toLin fun r ↦ by
      set C : ℝ := Real.exp ((r : ℝ) * |ua|)
      refine ⟨{r}, ⟨C, (Real.exp_pos _).le⟩, fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      change seminorm M r (translateFun a φ) ≤ C * seminorm M r φ
      rw [seminorm_apply, seminorm_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine expSeminorm_le_of_forall m n (translateFun a φ) fun k u ↦ ?_
      have hslice : (⇑((translateFun a φ).slice k) : ℝ → ℂ) =
          fun v ↦ (φ.slice (ka * k)) (v + ua) :=
        funext fun v ↦ congr_arg φ (ha_eq k v)
      rw [hslice, iteratedDeriv_comp_add_right]
      have htri : |u| ≤ |u + ua| + |ua| := by simpa using abs_add_le (u + ua) (-ua)
      calc Real.exp ((m : ℝ) * |u|) * ‖iteratedDeriv n (φ.slice (ka * k)) (u + ua)‖
          ≤ Real.exp ((m : ℝ) * |ua|) *
              (Real.exp ((m : ℝ) * |u + ua|) * ‖iteratedDeriv n (φ.slice (ka * k)) (u + ua)‖) := by
            rw [← mul_assoc, ← Real.exp_add, ← mul_add]; gcongr; linarith
        _ ≤ C * expSeminorm M m n φ := by
            refine mul_le_mul ?_ (exp_mul_norm_iteratedDeriv_le m n φ (ka * k) (u + ua))
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.exp_pos _).le
            dsimp only [C]; gcongr }

@[simp, grind =]
theorem translateCLM_apply (a : G) (φ : ExpSchwartzModulated M) (g : G) :
    translateCLM (M := M) a φ g = φ (a * g) := rfl

/-- The difference operator `id - translateCLM γ` on `ExpSchwartzModulated M`:
`φ ↦ (g ↦ φ g - φ (γ * g))`. -/
noncomputable def diffOpCLM (γ : G) :
    ExpSchwartzModulated M →L[ℂ] ExpSchwartzModulated M :=
  ContinuousLinearMap.id ℂ (ExpSchwartzModulated M) - translateCLM (M := M) γ

@[simp, grind =]
theorem diffOpCLM_apply (γ : G) (φ : ExpSchwartzModulated M) (g : G) :
    diffOpCLM (M := M) γ φ g = φ g - φ (γ * g) := rfl

end ExpSchwartzModulated

end ExpSchwartzModulatedSpace

/-! ### 3. Isotypic projection $\Phi_{\chi|_{G_1}}$ and identification with
$\mathcal{S}_E(\mathbb{R})$ -/

section ExpSchwartzIsotypic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

namespace ExpSchwartzModulated

variable {M : ModulatedLCA G}

/-- The **$\chi|_{G_1}$-homogeneous subspace**
$H^0(\chi|_{G_1}, \mathcal{S}_E(G)) = \{\varphi \in \mathcal{S}_E(G) \mid \forall k \in G_1,\
\forall g \in G,\ \varphi(k g) = \chi(k) \varphi(g)\}$. -/
def isotypicSubspace (M : ModulatedLCA G) (χ : PontryaginDual G) :
    Submodule ℂ (ExpSchwartzModulated M) where
  carrier := {φ : ExpSchwartzModulated M |
    ∀ (k : M.normOne) (g : G), φ ((k : G) * g) = (χ (k : G) : ℂ) * φ g}
  add_mem' {φ ψ} hφ hψ k g := by
    change φ ((k : G) * g) + ψ ((k : G) * g) = (χ (k : G) : ℂ) * (φ g + ψ g)
    rw [hφ k g, hψ k g]; ring
  zero_mem' k g := by simp
  smul_mem' c {φ} hφ k g := by
    change c * φ ((k : G) * g) = (χ (k : G) : ℂ) * (c * φ g)
    rw [hφ k g]; ring

@[simp, grind =]
theorem mem_isotypicSubspace_iff (χ : PontryaginDual G) (φ : ExpSchwartzModulated M) :
    φ ∈ isotypicSubspace M χ ↔
      ∀ (k : M.normOne) (g : G), φ ((k : G) * g) = (χ (k : G) : ℂ) * φ g := Iff.rfl

/-- Point evaluation `φ ↦ φ h` is continuous on `ExpSchwartzModulated M`. -/
theorem continuous_eval (h : G) : Continuous (fun φ : ExpSchwartzModulated M ↦ φ h) := by
  let ev : ExpSchwartzModulated M →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ h
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact withSeminorms.continuous_of_isBounded (norm_withSeminorms ℂ ℂ) ev fun _ ↦
    ⟨{0}, 1, fun φ ↦ by
      simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
      exact (norm_apply_le_expSeminorm φ h).trans (expSeminorm_le_seminorm le_rfl le_rfl φ)⟩

/-- `isotypicSubspace M χ` is a closed subspace of `ExpSchwartzModulated M`. -/
theorem isClosed_isotypicSubspace (χ : PontryaginDual G) :
    IsClosed (isotypicSubspace M χ : Set (ExpSchwartzModulated M)) := by
  have heq : (isotypicSubspace M χ : Set (ExpSchwartzModulated M)) =
      ⋂ (k : M.normOne), ⋂ (g : G),
        {φ : ExpSchwartzModulated M | φ ((k : G) * g) - (χ (k : G) : ℂ) * φ g = 0} := by
    ext φ
    simp [Set.mem_iInter, sub_eq_zero]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun g ↦
    isClosed_singleton.preimage
      ((continuous_eval (M := M) ((k : G) * g)).sub
        (continuous_const.mul (continuous_eval (M := M) g)))

/-- Lifting `f : ExpSchwartzReal` to a $\chi|_{G_1}$-homogeneous function on $G$:
`liftIsotypic M χ f (k * τ(exp u)) = χ(k) * f(u)`. -/
noncomputable def liftIsotypic (M : ModulatedLCA G) (χ : PontryaginDual G)
    (f : ExpSchwartzReal) : ExpSchwartzModulated M where
  toFun g := (χ (M.projNormOne g : G) : ℂ) * f (M.logNorm g)
  smoothSlice' k := by
    have hfun : (fun u : ℝ ↦ (χ (M.projNormOne ((k : G) * M.expSection u) : G) : ℂ) *
          f (M.logNorm ((k : G) * M.expSection u))) =
        fun u : ℝ ↦ (χ (k : G) : ℂ) * f u := by
      ext u
      have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
      simp [hk_log]
    rw [hfun]
    exact contDiff_const.mul f.smooth
  continuous_iteratedDerivSlice' n := by
    have hfun : (fun p : M.normOne × ℝ ↦
          iteratedDeriv n (fun u : ℝ ↦ (χ (M.projNormOne ((p.1 : G) * M.expSection u) : G) : ℂ) *
            f (M.logNorm ((p.1 : G) * M.expSection u))) p.2) =
        fun p : M.normOne × ℝ ↦ (χ (p.1 : G) : ℂ) * iteratedDeriv n f p.2 := by
      ext ⟨k, u⟩
      have hs : (fun v : ℝ ↦ (χ (M.projNormOne ((k : G) * M.expSection v) : G) : ℂ) *
            f (M.logNorm ((k : G) * M.expSection v))) =
          fun v : ℝ ↦ (χ (k : G) : ℂ) * f v := by
        ext v
        have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
        simp [hk_log]
      rw [hs]
      exact iteratedDeriv_const_smul_field (χ (k : G) : ℂ) (f := ⇑f) (n := n) (x := u)
    rw [hfun]
    exact (continuous_subtype_val.comp
      (χ.continuous.comp (continuous_subtype_val.comp continuous_fst))).mul
      ((f.continuous_iteratedDeriv n).comp continuous_snd)
  decay' m n := by
    obtain ⟨C, hC⟩ := f.decay' m n
    refine ⟨C, fun k u ↦ ?_⟩
    have hs : (fun v : ℝ ↦ (χ (M.projNormOne ((k : G) * M.expSection v) : G) : ℂ) *
          f (M.logNorm ((k : G) * M.expSection v))) =
        fun v : ℝ ↦ (χ (k : G) : ℂ) * f v := by
      ext v
      have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
      simp [hk_log]
    rw [hs]
    have hsm : iteratedDeriv n (fun v : ℝ ↦ (χ (k : G) : ℂ) * f v) u =
        (χ (k : G) : ℂ) * iteratedDeriv n f u :=
      iteratedDeriv_const_smul_field (χ (k : G) : ℂ) (f := ⇑f) (n := n) (x := u)
    rw [hsm, norm_mul, Circle.norm_coe, one_mul]
    exact hC u

@[simp, grind =]
theorem liftIsotypic_apply (χ : PontryaginDual G) (f : ExpSchwartzReal) (g : G) :
    liftIsotypic M χ f g = (χ (M.projNormOne g : G) : ℂ) * f (M.logNorm g) := rfl

theorem liftIsotypic_mem_isotypicSubspace (χ : PontryaginDual G) (f : ExpSchwartzReal) :
    liftIsotypic M χ f ∈ isotypicSubspace M χ := by
  intro k g
  simp only [liftIsotypic_apply, ModulatedLCA.projNormOne_mul, ModulatedLCA.projNormOne_coe,
    ModulatedLCA.logNorm_mul]
  have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
  rw [hk_log, zero_add, Subgroup.coe_mul, map_mul, Circle.coe_mul, mul_assoc]

/-- **Topological linear isomorphism**
$H^0(\chi|_{G_1}, \mathcal{S}_E(G)) \simeq_L \mathcal{S}_E(\mathbb{R})$
induced by pullback along the exponential section $u \mapsto \tau(e^u)$. -/
noncomputable def isotypicEquivReal (M : ModulatedLCA G) (χ : PontryaginDual G) :
    isotypicSubspace M χ ≃L[ℂ] ExpSchwartzReal :=
  let toLin : isotypicSubspace M χ →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun φ ↦ φ.1.slice 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invLin : ExpSchwartzReal →ₗ[ℂ] isotypicSubspace M χ :=
    { toFun := fun f ↦ ⟨liftIsotypic M χ f, liftIsotypic_mem_isotypicSubspace χ f⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext; ext x; change _ * (f _ + g _) = _ * f _ + _ * g _; ring
      map_smul' := fun c f ↦ by
        apply Subtype.ext; ext x; change _ * (c * f _) = c * (_ * f _); ring }
  have hleft : ∀ φ : isotypicSubspace M χ, invLin (toLin φ) = φ := fun ⟨φ, hφ⟩ ↦ by
    apply Subtype.ext; ext g
    change (χ (M.projNormOne g : G) : ℂ) * φ ((1 : G) * M.expSection (M.logNorm g)) = φ g
    rw [one_mul, ← hφ (M.projNormOne g) (M.expSection (M.logNorm g)),
      ← M.eq_projNormOne_mul_expSection g]
  have hright : ∀ f : ExpSchwartzReal, toLin (invLin f) = f := fun f ↦ by
    ext u
    change (χ (M.projNormOne ((1 : G) * M.expSection u) : G) : ℂ) *
      f (M.logNorm ((1 : G) * M.expSection u)) = f u
    simp
  have hws_sub := Topology.IsInducing.withSeminorms (withSeminorms (M := M))
    (f := (isotypicSubspace M χ).subtype) IsInducing.subtypeVal
  have hcont_to : Continuous toLin :=
    hws_sub.continuous_of_isBounded ExpSchwartzReal.withSeminorms toLin fun r ↦
      ⟨{r}, 1, fun φ ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        exact seminorm_slice_le r φ.1 1⟩
  have hcont_inv : Continuous invLin :=
    ExpSchwartzReal.withSeminorms.continuous_of_isBounded hws_sub invLin fun r ↦
      ⟨{r}, 1, fun f ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        change seminorm M r (liftIsotypic M χ f) ≤ ExpSchwartzReal.seminorm r f
        rw [seminorm_apply, ExpSchwartzReal.seminorm_apply]
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        refine expSeminorm_le_of_forall m n (liftIsotypic M χ f) fun k u ↦ ?_
        have hs : (⇑((liftIsotypic M χ f).slice k) : ℝ → ℂ) =
            fun v : ℝ ↦ (χ (k : G) : ℂ) * f v := by
          ext v
          have hk_log : M.logNorm (k : G) = 0 := M.logNorm_coe k
          simp [slice_apply, liftIsotypic_apply, hk_log]
        rw [hs]
        have hsm : iteratedDeriv n (fun v : ℝ ↦ (χ (k : G) : ℂ) * f v) u =
            (χ (k : G) : ℂ) * iteratedDeriv n f u :=
          iteratedDeriv_const_smul_field (χ (k : G) : ℂ) (f := ⇑f) (n := n) (x := u)
        rw [hsm, norm_mul, Circle.norm_coe, one_mul]
        exact ExpSchwartzReal.exp_mul_norm_iteratedDeriv_le m n f u⟩
  { toLinearEquiv := LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext hright) (LinearMap.ext hleft)
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

@[simp, grind =]
theorem isotypicEquivReal_apply (χ : PontryaginDual G) (φ : isotypicSubspace M χ) (u : ℝ) :
    isotypicEquivReal M χ φ u = φ.1 (M.expSection u) := by
  change φ.1 ((1 : G) * M.expSection u) = φ.1 (M.expSection u)
  rw [one_mul]

@[simp, grind =]
theorem isotypicEquivReal_symm_apply (χ : PontryaginDual G) (f : ExpSchwartzReal) (g : G) :
    ((isotypicEquivReal M χ).symm f : ExpSchwartzModulated M) g =
      (χ (M.projNormOne g : G) : ℂ) * f (M.logNorm g) := rfl

section Projection

variable [MeasurableSpace G] [BorelSpace G]

private lemma hasDerivAt_integral_isotypic (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (n : ℕ) (k₀ : M.normOne) (u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) v ∂TauCeti.haarProb M.normOne)
      (∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * iteratedDeriv (n + 1) (φ.slice (h * k₀)) u
          ∂TauCeti.haarProb M.normOne) u := by
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  let F : ℝ → M.normOne → ℂ := fun v h ↦
    (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) v
  let F' : ℝ → M.normOne → ℂ := fun v h ↦
    (star (χ (h : G) : ℂ)) * iteratedDeriv (n + 1) (φ.slice (h * k₀)) v
  have hcont_star : Continuous (fun h : M.normOne ↦ star (χ (h : G) : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val))
  have hF_meas : ∀ v : ℝ, AEStronglyMeasurable (F v) μ₁ := fun v ↦
    (hcont_star.mul ((φ.continuous_iteratedDerivSlice' n).comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' u) μ₁ :=
    (hcont_star.mul ((φ.continuous_iteratedDerivSlice' (n + 1)).comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (F u) μ₁ := by
    have hcontF : Continuous (F u) := hcont_star.mul ((φ.continuous_iteratedDerivSlice' n).comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))
    exact hcontF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : ∀ (v : ℝ) (h : M.normOne), ‖F' v h‖ ≤ expSeminorm M 0 (n + 1) φ := fun v h ↦ by
    dsimp only [F']
    rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
    have hraw := exp_mul_norm_iteratedDeriv_le 0 (n + 1) φ (h * k₀) v
    simpa using hraw
  have hdiff : ∀ (h : M.normOne) (v : ℝ), HasDerivAt (fun w ↦ F w h) (F' v h) v := fun h v ↦ by
    dsimp only [F, F']
    rw [iteratedDeriv_succ]
    exact ((φ.slice (h * k₀)).differentiable_iteratedDeriv n v).hasDerivAt.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall fun h v _ ↦ hbound v h)
    (integrable_const _)
    (Filter.Eventually.of_forall fun h v _ ↦ hdiff h v)).2

private lemma iteratedDeriv_integral_isotypic (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) (k₀ : M.normOne) (n : ℕ) :
    iteratedDeriv n (fun v : ℝ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * φ (((h * k₀ : M.normOne) : G) * M.expSection v)
          ∂TauCeti.haarProb M.normOne) =
      fun v : ℝ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) v
          ∂TauCeti.haarProb M.normOne := by
  induction n with
  | zero => ext v; simp [iteratedDeriv_zero, slice_apply]
  | succ n ih =>
    ext v
    rw [iteratedDeriv_succ, ih]
    exact (hasDerivAt_integral_isotypic χ φ n k₀ v).deriv

variable [SecondCountableTopology G]

/-- Underlying function of the isotypic projection $\Phi_{\chi|_{G_1}}$ on
`ExpSchwartzModulated M`. -/
noncomputable def isotypicProjFun (M : ModulatedLCA G) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) : ExpSchwartzModulated M where
  toFun g := ∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * g) ∂TauCeti.haarProb M.normOne
  smoothSlice' k₀ := by
    have hrew : (fun v : ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * φ ((h : G) * ((k₀ : G) * M.expSection v))
            ∂TauCeti.haarProb M.normOne) =
        fun v : ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * φ (((h * k₀ : M.normOne) : G) * M.expSection v)
            ∂TauCeti.haarProb M.normOne := by
      ext v; congr 1; ext h; rw [Subgroup.coe_mul, mul_assoc]
    rw [hrew]
    refine contDiff_top_of_forall_differentiable_iteratedDeriv fun n ↦ ?_
    rw [iteratedDeriv_integral_isotypic χ φ k₀ n]
    exact fun u ↦ (hasDerivAt_integral_isotypic χ φ n k₀ u).differentiableAt
  continuous_iteratedDerivSlice' n := by
    have hsc : SecondCountableTopology M.normOne :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    have _ : FirstCountableTopology (M.normOne × ℝ) := inferInstance
    have hcont_star : Continuous (fun h : M.normOne ↦ star (χ (h : G) : ℂ)) :=
      continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val))
    have hrew : (fun p : M.normOne × ℝ ↦
          iteratedDeriv n (fun v : ℝ ↦ ∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * φ ((h : G) * ((p.1 : G) * M.expSection v))
              ∂TauCeti.haarProb M.normOne) p.2) =
        fun p : M.normOne × ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * p.1)) p.2
            ∂TauCeti.haarProb M.normOne := by
      ext ⟨k₀, u⟩
      have hs : (fun v : ℝ ↦ ∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * φ ((h : G) * ((k₀ : G) * M.expSection v))
              ∂TauCeti.haarProb M.normOne) =
          fun v : ℝ ↦ ∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * φ (((h * k₀ : M.normOne) : G) * M.expSection v)
              ∂TauCeti.haarProb M.normOne := by
        ext v; congr 1; ext h; rw [Subgroup.coe_mul, mul_assoc]
      rw [hs, iteratedDeriv_integral_isotypic χ φ k₀ n]
    rw [hrew]
    refine continuous_of_dominated (bound := fun _ ↦ expSeminorm M 0 n φ) ?_ ?_
      (integrable_const _) ?_
    · intro p
      exact (hcont_star.mul ((φ.continuous_iteratedDerivSlice' n).comp
        ((continuous_id.mul continuous_const).prodMk continuous_const))).aestronglyMeasurable
    · intro p
      refine Filter.Eventually.of_forall fun h ↦ ?_
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
      simpa using exp_mul_norm_iteratedDeriv_le 0 n φ (h * p.1) p.2
    · refine Filter.Eventually.of_forall fun h ↦ ?_
      exact continuous_const.mul ((φ.continuous_iteratedDerivSlice' n).comp
        ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  decay' m n := ⟨expSeminorm M m n φ, fun k₀ u ↦ by
    have hs : (fun v : ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * φ ((h : G) * ((k₀ : G) * M.expSection v))
            ∂TauCeti.haarProb M.normOne) =
        fun v : ℝ ↦ ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * φ (((h * k₀ : M.normOne) : G) * M.expSection v)
            ∂TauCeti.haarProb M.normOne := by
      ext v; congr 1; ext h; rw [Subgroup.coe_mul, mul_assoc]
    rw [hs, iteratedDeriv_integral_isotypic χ φ k₀ n]
    have hle : ‖∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u
            ∂TauCeti.haarProb M.normOne‖ ≤
        expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|)) := by
      calc ‖∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u
              ∂TauCeti.haarProb M.normOne‖
          ≤ ∫ h : M.normOne,
              ‖(star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u‖
                ∂TauCeti.haarProb M.normOne := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : M.normOne, expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|))
              ∂TauCeti.haarProb M.normOne := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun h ↦ ?_)
            dsimp only
            rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
            exact norm_iteratedDeriv_le_exp_neg m n φ (h * k₀) u
        _ = expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|)) := by
            rw [integral_const, probReal_univ, one_smul]
    calc Real.exp ((m : ℝ) * |u|) *
          ‖∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u
              ∂TauCeti.haarProb M.normOne‖
        ≤ Real.exp ((m : ℝ) * |u|) * (expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|))) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = expSeminorm M m n φ := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']⟩

/-- The **isotypic projection** $\Phi_{\chi|_{G_1}} : \mathcal{S}_E(G) \to \mathcal{S}_E(G)$,
$(\Phi_{\chi|_{G_1}} \varphi)(g) = \int_{G_1} \overline{\chi(h)}\,\varphi(h g)\,d\mu_1(h)$. -/
noncomputable def isotypicProjCLM (M : ModulatedLCA G) (χ : PontryaginDual G) :
    ExpSchwartzModulated M →L[ℂ] ExpSchwartzModulated M :=
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  have hcont_star : Continuous (fun h : M.normOne ↦ star (χ (h : G) : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val))
  let toLin : ExpSchwartzModulated M →ₗ[ℂ] ExpSchwartzModulated M :=
    { toFun := isotypicProjFun M χ
      map_add' := fun φ ψ ↦ by
        ext g
        change (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * (φ ((h : G) * g) + ψ ((h : G) * g)) ∂μ₁) =
          (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * g) ∂μ₁) +
          (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * ψ ((h : G) * g) ∂μ₁)
        have h1 : Integrable (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * φ ((h : G) * g)) μ₁ :=
          (hcont_star.mul (φ.continuous.comp
            (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * ψ ((h : G) * g)) μ₁ :=
          (hcont_star.mul (ψ.continuous.comp
            (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp_rw [mul_add]
        exact integral_add h1 h2
      map_smul' := fun c φ ↦ by
        ext g
        change (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * (c * φ ((h : G) * g)) ∂μ₁) =
          c * ∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * g) ∂μ₁
        have hfun : (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * (c * φ ((h : G) * g))) =
            fun h : M.normOne ↦ c * ((star (χ (h : G) : ℂ)) * φ ((h : G) * g)) := by
          ext h; ring
        rw [hfun, integral_const_mul] }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded withSeminorms toLin fun r ↦ by
      refine ⟨{r}, 1, fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
      change seminorm M r (isotypicProjFun M χ φ) ≤ seminorm M r φ
      rw [seminorm_apply, seminorm_apply]
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
      refine expSeminorm_le_of_forall m n (isotypicProjFun M χ φ) fun k₀ u ↦ ?_
      have hs : (⇑((isotypicProjFun M χ φ).slice k₀) : ℝ → ℂ) =
          fun v : ℝ ↦ ∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * φ (((h * k₀ : M.normOne) : G) * M.expSection v) ∂μ₁ := by
        ext v; change ∫ h : M.normOne, _ ∂μ₁ = _; congr 1; ext h; rw [Subgroup.coe_mul, mul_assoc]
      rw [hs, iteratedDeriv_integral_isotypic χ φ k₀ n]
      have hle : ‖∫ h : M.normOne,
            (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u ∂μ₁‖ ≤
          expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|)) := by
        calc ‖∫ h : M.normOne,
              (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u ∂μ₁‖
            ≤ ∫ h : M.normOne,
                ‖(star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u‖ ∂μ₁ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : M.normOne, expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|)) ∂μ₁ := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun h ↦ ?_)
              dsimp only
              rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
              exact norm_iteratedDeriv_le_exp_neg m n φ (h * k₀) u
          _ = expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|)) := by
              rw [integral_const, probReal_univ, one_smul]
      calc Real.exp ((m : ℝ) * |u|) *
            ‖∫ h : M.normOne,
              (star (χ (h : G) : ℂ)) * iteratedDeriv n (φ.slice (h * k₀)) u ∂μ₁‖
          ≤ Real.exp ((m : ℝ) * |u|) * (expSeminorm M m n φ * Real.exp (-((m : ℝ) * |u|))) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = expSeminorm M m n φ := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne'] }

@[simp, grind =]
theorem isotypicProjCLM_apply (χ : PontryaginDual G) (φ : ExpSchwartzModulated M) (g : G) :
    isotypicProjCLM M χ φ g =
      ∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * g) ∂TauCeti.haarProb M.normOne := rfl

/-- `isotypicProjCLM M χ φ` lies in `isotypicSubspace M χ`. -/
theorem isotypicProjCLM_mem_isotypicSubspace (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) :
    isotypicProjCLM M χ φ ∈ isotypicSubspace M χ := by
  intro k g
  rw [isotypicProjCLM_apply, isotypicProjCLM_apply]
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  have hshift := integral_mul_right_eq_self (μ := μ₁)
    (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * φ ((h : G) * g)) k
  rw [← hshift, ← integral_const_mul]
  congr 1; ext h
  have hchar : (χ (k : G) : ℂ) * star (χ ((h * k : M.normOne) : G) : ℂ) =
      star (χ (h : G) : ℂ) := by
    rw [Subgroup.coe_mul, map_mul, Circle.coe_mul, star_mul']
    have hunit : (χ (k : G) : ℂ) * star (χ (k : G) : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one]
    calc (χ (k : G) : ℂ) * (star (χ (h : G) : ℂ) * star (χ (k : G) : ℂ))
        = ((χ (k : G) : ℂ) * star (χ (k : G) : ℂ)) * star (χ (h : G) : ℂ) := by ring
      _ = star (χ (h : G) : ℂ) := by rw [hunit, one_mul]
  calc (star (χ (h : G) : ℂ)) * φ ((h : G) * ((k : G) * g))
      = ((χ (k : G) : ℂ) * star (χ ((h * k : M.normOne) : G) : ℂ)) *
          φ (((h * k : M.normOne) : G) * g) := by
        rw [hchar, Subgroup.coe_mul, mul_assoc]
    _ = (χ (k : G) : ℂ) * (star (χ ((h * k : M.normOne) : G) : ℂ) *
          φ (((h * k : M.normOne) : G) * g)) := by ring

/-- `isotypicProjCLM M χ` fixes every element of `isotypicSubspace M χ`. -/
theorem isotypicProjCLM_eq_self_of_mem (χ : PontryaginDual G) {φ : ExpSchwartzModulated M}
    (hφ : φ ∈ isotypicSubspace M χ) :
    isotypicProjCLM M χ φ = φ := by
  ext g
  change isotypicProjCLM M χ φ g = φ g
  rw [isotypicProjCLM_apply]
  have hpt : ∀ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * g) = φ g := fun h ↦ by
    rw [hφ h g, ← mul_assoc]
    have hunit : star (χ (h : G) : ℂ) * (χ (h : G) : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    rw [hunit, one_mul]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

/-- **Idempotence** of the isotypic projection $\Phi_{\chi|_{G_1}}^2 = \Phi_{\chi|_{G_1}}$. -/
theorem isotypicProjCLM_idempotent (χ : PontryaginDual G) (φ : ExpSchwartzModulated M) :
    isotypicProjCLM M χ (isotypicProjCLM M χ φ) = isotypicProjCLM M χ φ :=
  isotypicProjCLM_eq_self_of_mem χ (isotypicProjCLM_mem_isotypicSubspace χ φ)

/-- The range of `isotypicProjCLM M χ` is precisely `isotypicSubspace M χ`. -/
theorem range_isotypicProjCLM_eq_isotypicSubspace (χ : PontryaginDual G) :
    LinearMap.range (isotypicProjCLM M χ).toLinearMap = isotypicSubspace M χ := by
  ext φ
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ isotypicProjCLM_mem_isotypicSubspace χ ψ,
    fun hφ ↦ ⟨φ, isotypicProjCLM_eq_self_of_mem χ hφ⟩⟩

/-- `isotypicProjCLM M χ` has closed range in `ExpSchwartzModulated M`. -/
theorem isClosed_range_isotypicProjCLM (χ : PontryaginDual G) :
    IsClosed (Set.range (isotypicProjCLM M χ)) := by
  have heq : Set.range (isotypicProjCLM M χ) =
      (isotypicSubspace M χ : Set (ExpSchwartzModulated M)) := by
    rw [← range_isotypicProjCLM_eq_isotypicSubspace χ]
    rfl
  rw [heq]
  exact isClosed_isotypicSubspace χ

/-- `isotypicProjCLM M χ` is relatively open onto its range (any continuous idempotent linear map
is open onto its range). -/
theorem isOpenMap_rangeRestrict_isotypicProjCLM (χ : PontryaginDual G) :
    IsOpenMap (isotypicProjCLM M χ).toLinearMap.rangeRestrict := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, hy⟩ ⟨x, hxU, hxy⟩
  have hyeq : y = isotypicProjCLM M χ x := (congr_arg Subtype.val hxy).symm
  let S : LinearMap.range (isotypicProjCLM M χ).toLinearMap → ExpSchwartzModulated M :=
    fun z ↦ (z : ExpSchwartzModulated M) - y + x
  have hS_cont : Continuous S :=
    (continuous_subtype_val.sub continuous_const).add continuous_const
  have hS_y : S ⟨y, hy⟩ = x := by simp [S]
  have hmem : S ⁻¹' U ∈ 𝓝 (⟨y, hy⟩ : LinearMap.range (isotypicProjCLM M χ).toLinearMap) :=
    hS_cont.continuousAt.preimage_mem_nhds (by rw [hS_y]; exact hU.mem_nhds hxU)
  refine Filter.mem_of_superset hmem fun z hz ↦ ⟨S z, hz, Subtype.ext ?_⟩
  change isotypicProjCLM M χ ((z : ExpSchwartzModulated M) - y + x) = z.1
  obtain ⟨w, hw⟩ := z.2
  have hzfix : isotypicProjCLM M χ z.1 = z.1 := by rw [← hw]; exact isotypicProjCLM_idempotent χ w
  have hyfix : isotypicProjCLM M χ y = y := by rw [hyeq]; exact isotypicProjCLM_idempotent χ x
  rw [map_add, map_sub, hzfix, hyfix, ← hyeq, sub_add_cancel]

end Projection

end ExpSchwartzModulated

end ExpSchwartzIsotypic

end PeriodicSchauder.Monogenic
