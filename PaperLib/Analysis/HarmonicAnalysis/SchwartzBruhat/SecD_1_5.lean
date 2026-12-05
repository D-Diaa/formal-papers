/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_5.Elementary
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_5.StrictLF
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_5.StructuralPairs

import Mathlib.Analysis.LocallyConvex.Bounded

/-!
# Schwartz–Bruhat Space of a Hausdorff Locally Compact Abelian Group

This module assembles the foundations for the Schwartz–Bruhat space $\mathcal{S}(G)$ of a
Hausdorff locally compact abelian group $G$, building on:

1. **Good compact subgroups and structural pairs** (`SecD_1_5.StructuralPairs`):
   `TopologicalGroup.IsGoodSubgroup`, `TopologicalGroup.StructuralPair` with its partial order
   `p₁ ≤ p₂ ↔ Γ₁ ≤ Γ₂ ∧ K₂ ≤ K₁`, quotient compact generation, directedness, dual structural
   pairs `(Γ^⊥, K^⊥)`, and the Fourier support/invariance duality on `PontryaginDual G`.
2. **Schwartz–Bruhat spaces on elementary abelian Lie groups** (`SecD_1_5.Elementary`):
   `SchwartzBruhat.ElementaryAbelian`, `SchwartzBruhat.ElementarySchwartz`, completeness, Fréchet
   structure, unconditional Hermite–Fourier–Kronecker basis expansion, nuclearity, Schwartz/Montel
   compactness, and equivalence with `𝓢(EuclideanSpace ℝ (Fin a), ℂ)` when `b = c = 0, F = PUnit`.
3. **Strict LF-spaces and Vogt–Palamodov topological exactness** (`SecD_1_5.StrictLF`):
   inf-convolution seminorm extension, Dieudonné–Schwartz step embeddings, closed step ranges,
   Hausdorffness, regularity, Montel compactness, sequential completeness, countable locally convex
   direct sums, and topological exactness of `0 → ⨁ E_m —σ→ ⨁ E_m —q→ L → 0`.
4. **Structural-pair spaces `S(k, Γ)` and the global Schwartz–Bruhat space `S(G)`**:
   For a structural pair `p = (k, Γ)` equipped with an elementary Lie identification
   `e : (Γ ⧸ k) ≃ₜ* Multiplicative (ElementaryAbelian a b c F)`, `SchwartzBruhat.PairSpace G p e`
   is the nuclear Fréchet space of complex-valued functions on `G` supported on `Γ` and
   `k`-invariant that descend along `e` to `ElementarySchwartz a b c F`. For a cofinal strict
   sequence of structural pairs `(k_m, Γ_m)` on a Hausdorff LCA group `G`, the global
   Schwartz–Bruhat space `SchwartzBruhat.ExhaustingTower.Space` is equipped with the strict LF
   topology, yielding Hausdorffness, closed nuclear-Fréchet step embeddings, Dieudonné–Schwartz
   regularity, Montel compactness, sequential completeness, bornological and barrelled permanence,
   and the topologically exact resolution sequence
   `0 → ⨁ S(k_m, Γ_m) —σ→ ⨁ S(k_m, Γ_m) —q→ S(G) → 0`.

## Main declarations

- `SchwartzBruhat.ElementaryIdentification`: topological group isomorphism between the quotient
  `Γ ⧸ K` of a structural pair `(K, Γ)` and `Multiplicative (ElementaryAbelian a b c F)`.
- `SchwartzBruhat.PairSpace`: the Schwartz–Bruhat step space $\mathcal{S}(K, \Gamma)$ attached to
  a structural pair `p` and elementary identification `e`, with `toFun`, `support_subset`,
  `mul_left_invariant`, `equivElementary`, `isFrechetSpace`, `isNuclearSpace`, `isSchwartzSpace`,
  `isCompact_of_isClosed_isVonNBounded`, `l1FourierTransform_invariant_and_support`, and
  `nontrivial`.
- `SchwartzBruhat.ExhaustingTower`: a strict increasing sequence of structural pairs
  `p : ℕ → StructuralPair G` with elementary identifications `e m`, closed topological transition
  embeddings `PairSpace G (p m) (e m) →L[ℂ] PairSpace G (p (m + 1)) (e (m + 1))`, and the global
  Schwartz–Bruhat space `ExhaustingTower.Space` equipped with the strict LF topology
  `ExhaustingTower.lfTopology`.
- `SchwartzBruhat.ExhaustingTower.t2Space`,
  `SchwartzBruhat.ExhaustingTower.isEmbedding_stepIncl`,
  `SchwartzBruhat.ExhaustingTower.isClosed_range_stepIncl`,
  `SchwartzBruhat.ExhaustingTower.isVonNBounded_iff`,
  `SchwartzBruhat.ExhaustingTower.isCompact_of_isClosed_isVonNBounded`,
  `SchwartzBruhat.ExhaustingTower.exists_step_and_tendsto_of_cauchySeq`,
  `SchwartzBruhat.ExhaustingTower.bornologicalSpace`,
  `SchwartzBruhat.ExhaustingTower.barrelledSpace`,
  `SchwartzBruhat.ExhaustingTower.topologicallyExact_resolution`,
  `SchwartzBruhat.ExhaustingTower.shiftEquivKer`:
  complete strict-LF, Montel, regularity, completeness, and Vogt–Palamodov exact-sequence
  properties of $\mathcal{S}(G)$.
- `SchwartzBruhat.circleBotIdent`, `SchwartzBruhat.intBotIdent`, `SchwartzBruhat.circleTower`,
  `SchwartzBruhat.intTower`, `SchwartzBruhat.circleTower_properties`,
  `SchwartzBruhat.intTower_properties`, `SchwartzBruhat.discreteFinsuppTower`,
  `SchwartzBruhat.discreteFinsuppTower_strictlyIncreasing`,
  `SchwartzBruhat.discreteFinsuppTower_properties`:
  concrete nontrivial intended-domain instantiations on `Circle`, `Multiplicative ℤ`, and an
  infinite strictly growing discrete-group exhausting tower on `Multiplicative (ℕ →₀ ℤ)` (where
  `Γ_m = {f | ∀ k ≥ m + 1, f k = 0} ≃ ℤ^(m + 1)` and `K_m = ⊥`).

## Source correspondence

- Schwartz–Bruhat spaces on Hausdorff locally compact abelian groups (Bruhat, Bull. Soc. Math.
  France 89, 1961, §9; Section D.1.5):
  - Definition D.1.5.1 & Lemma D.1.5.2: `SecD_1_5.StructuralPairs`.
  - Elementary abelian Lie Schwartz spaces: `SecD_1_5.Elementary`.
  - Step spaces $\mathcal{S}(k, \Gamma)$, strict LF topology on $\mathcal{S}(G)$, acyclicity,
    regularity, Montel compactness, and topological exactness of `(D.1.5.5)`–`(D.1.5.6)`:
    `SecD_1_5.StrictLF` and this module.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function LocallyConvex MeasureTheory Set TopologicalGroup Topology
open scoped ComplexOrder DirectSum ENNReal NNReal Pointwise SchwartzMap Uniformity

namespace SchwartzBruhat

/-! ### 1. Structural-Pair Quotients and Elementary Abelian Identifications -/

section PairSpaceLift

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The quotient group `Γ ⧸ K` attached to a structural pair `p = (K, Γ)` of `G`. -/
abbrev pairQuotient (p : StructuralPair G) : Type _ :=
  p.openSubgroup ⧸ p.compactSubgroup.subgroupOf p.openSubgroup.toSubgroup

/-- An elementary abelian Lie identification of the quotient `Γ ⧸ K` of a structural pair
`p = (K, Γ)` with a canonical elementary abelian Lie group
`Multiplicative (ElementaryAbelian a b c F)`. -/
structure ElementaryIdentification (p : StructuralPair G) where
  /-- Dimension of the Euclidean factor `ℝᵃ`. -/
  realDim : ℕ
  /-- Dimension of the torus factor `(ℝ / ℤ)ᵇ`. -/
  torusDim : ℕ
  /-- Rank of the free discrete factor `ℤᶜ`. -/
  intRank : ℕ
  /-- Finite discrete abelian factor `F`. -/
  finiteFactor : Type
  /-- Additive commutative group structure on `F`. -/
  [addCommGroup : AddCommGroup finiteFactor]
  /-- Finiteness of `F`. -/
  [finite : Finite finiteFactor]
  /-- Topology on `F`. -/
  [topologicalSpace : TopologicalSpace finiteFactor]
  /-- Discreteness of `F`. -/
  [discreteTopology : DiscreteTopology finiteFactor]
  /-- Topological group isomorphism `Γ ⧸ K ≃ₜ* Multiplicative (ℝᵃ × (ℝ/ℤ)ᵇ × ℤᶜ × F)`. -/
  equiv : pairQuotient p ≃ₜ*
    Multiplicative (ElementaryAbelian realDim torusDim intRank finiteFactor)

attribute [instance] ElementaryIdentification.addCommGroup ElementaryIdentification.finite
  ElementaryIdentification.topologicalSpace ElementaryIdentification.discreteTopology

/-- The canonical elementary Schwartz space associated to an `ElementaryIdentification`. -/
abbrev ElementaryIdentification.TargetSchwartz {p : StructuralPair G}
    (e : ElementaryIdentification p) : Type _ :=
  ElementarySchwartz e.realDim e.torusDim e.intRank e.finiteFactor

/-- Push forward a function `f : ElementarySchwartz` on the elementary model along `e` to a
function `G → ℂ` supported on `p.openSubgroup` and left-invariant under `p.compactSubgroup`. -/
def liftFromElementary {p : StructuralPair G} (e : ElementaryIdentification p)
    (φ : e.TargetSchwartz) : G → ℂ := by
  classical
  exact fun g ↦
    if hg : g ∈ p.openSubgroup then
      φ (Multiplicative.toAdd (e.equiv (QuotientGroup.mk ⟨g, hg⟩)))
    else 0

/-- Definitional unfolding of `liftFromElementary`. -/
theorem liftFromElementary_def {p : StructuralPair G} (e : ElementaryIdentification p)
    (φ : e.TargetSchwartz) :
    liftFromElementary e φ = by
      classical
      exact fun g ↦
        if hg : g ∈ p.openSubgroup then
          φ (Multiplicative.toAdd (e.equiv (QuotientGroup.mk ⟨g, hg⟩)))
        else 0 :=
  rfl

/-- Evaluation of `liftFromElementary` inside `p.openSubgroup`. -/
@[simp, grind =]
theorem liftFromElementary_of_mem {p : StructuralPair G} (e : ElementaryIdentification p)
    (φ : e.TargetSchwartz) {g : G} (hg : g ∈ p.openSubgroup) :
    liftFromElementary e φ g = φ (Multiplicative.toAdd (e.equiv (QuotientGroup.mk ⟨g, hg⟩))) := by
  classical
  simp [liftFromElementary, hg]

/-- Evaluation of `liftFromElementary` outside `p.openSubgroup`. -/
@[simp, grind =]
theorem liftFromElementary_of_notMem {p : StructuralPair G} (e : ElementaryIdentification p)
    (φ : e.TargetSchwartz) {g : G} (hg : g ∉ p.openSubgroup) :
    liftFromElementary e φ g = 0 := by
  classical
  simp [liftFromElementary, hg]

/-- Support of `liftFromElementary e φ` is contained in `p.openSubgroup`. -/
theorem support_liftFromElementary_subset {p : StructuralPair G} (e : ElementaryIdentification p)
    (φ : e.TargetSchwartz) :
    Function.support (liftFromElementary e φ) ⊆ (p.openSubgroup : Set G) := by
  intro g hg
  by_contra hnot
  exact hg (liftFromElementary_of_notMem e φ hnot)

/-- `liftFromElementary e φ` is invariant under left translation by `p.compactSubgroup`. -/
theorem liftFromElementary_mul_left_invariant {p : StructuralPair G}
    (e : ElementaryIdentification p) (φ : e.TargetSchwartz) {k : G}
    (hk : k ∈ p.compactSubgroup) (g : G) :
    liftFromElementary e φ (k * g) = liftFromElementary e φ g := by
  have hkΓ : k ∈ p.openSubgroup := p.le hk
  by_cases hg : g ∈ p.openSubgroup
  · have hkg : k * g ∈ p.openSubgroup := p.openSubgroup.mul_mem hkΓ hg
    rw [liftFromElementary_of_mem e φ hkg, liftFromElementary_of_mem e φ hg]
    congr 3
    apply QuotientGroup.eq.mpr
    change (⟨k * g, hkg⟩⁻¹ * ⟨g, hg⟩ : p.openSubgroup).1 ∈ p.compactSubgroup
    have hval : ((⟨k * g, hkg⟩⁻¹ * ⟨g, hg⟩ : p.openSubgroup) : G) = k⁻¹ := by
      change (k * g)⁻¹ * g = k⁻¹
      rw [mul_inv_rev, mul_comm g⁻¹ k⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rw [hval]
    exact p.compactSubgroup.inv_mem hk
  · have hkg : k * g ∉ p.openSubgroup := fun hmem ↦ hg <| by
      simpa using p.openSubgroup.mul_mem (p.openSubgroup.inv_mem hkΓ) hmem
    rw [liftFromElementary_of_notMem e φ hkg, liftFromElementary_of_notMem e φ hg]

/-- `liftFromElementary` is continuous on `G` (since `p.openSubgroup` is clopen and `φ` is
continuous). -/
theorem continuous_liftFromElementary [IsTopologicalGroup G] {p : StructuralPair G}
    (e : ElementaryIdentification p) (φ : e.TargetSchwartz) :
    Continuous (liftFromElementary e φ) := by
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ p.openSubgroup
  · have hcont_sub : Continuous (fun x : p.openSubgroup ↦
        φ (Multiplicative.toAdd (e.equiv (QuotientGroup.mk x)))) :=
      φ.continuous.comp (e.equiv.continuous.comp QuotientGroup.continuous_mk)
    have hcont_at : ContinuousAt (liftFromElementary e φ) g := by
      rw [ContinuousAt,
        ← p.openSubgroup.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨g, hg⟩ : p.openSubgroup),
        Filter.tendsto_map'_iff, liftFromElementary_of_mem e φ hg]
      refine Filter.Tendsto.congr (fun x ↦ (liftFromElementary_of_mem e φ x.2).symm)
        hcont_sub.continuousAt
    exact hcont_at
  · have hopen : (p.openSubgroup : Set G)ᶜ ∈ 𝓝 g :=
      p.openSubgroup.isClosed.isOpen_compl.mem_nhds hg
    have hev : liftFromElementary e φ =ᶠ[𝓝 g] fun _ ↦ (0 : ℂ) :=
      Filter.mem_of_superset hopen fun x hx ↦ liftFromElementary_of_notMem e φ hx
    exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm

/-- `liftFromElementary` is injective: distinct elementary Schwartz functions lift to distinct
functions on `G`. -/
theorem liftFromElementary_injective {p : StructuralPair G} (e : ElementaryIdentification p) :
    Injective (liftFromElementary e) := by
  intro φ₁ φ₂ h
  ext z
  obtain ⟨q, hq⟩ := e.equiv.surjective (Multiplicative.ofAdd z)
  obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
  have hg_eq := congrFun h g
  rw [liftFromElementary_of_mem e φ₁ hg, liftFromElementary_of_mem e φ₂ hg, hq,
    toAdd_ofAdd] at hg_eq
  exact hg_eq

/-- `liftFromElementary` preserves `0`. -/
theorem liftFromElementary_zero {p : StructuralPair G} (e : ElementaryIdentification p) :
    liftFromElementary e 0 = 0 := by
  ext g
  by_cases hg : g ∈ p.openSubgroup <;> simp [hg]

/-- `liftFromElementary` preserves addition. -/
theorem liftFromElementary_add {p : StructuralPair G} (e : ElementaryIdentification p)
    (φ₁ φ₂ : e.TargetSchwartz) :
    liftFromElementary e (φ₁ + φ₂) = liftFromElementary e φ₁ + liftFromElementary e φ₂ := by
  ext g
  by_cases hg : g ∈ p.openSubgroup <;> simp [hg]

/-- `liftFromElementary` preserves complex scalar multiplication. -/
theorem liftFromElementary_smul {p : StructuralPair G} (e : ElementaryIdentification p)
    (c : ℂ) (φ : e.TargetSchwartz) :
    liftFromElementary e (c • φ) = c • liftFromElementary e φ := by
  ext g
  by_cases hg : g ∈ p.openSubgroup <;> simp [hg]

end PairSpaceLift

/-- The **Schwartz–Bruhat step space** $\mathcal{S}(K, \Gamma)$ attached to a structural pair
`p = (K, Γ)` of `G` and an elementary abelian Lie identification `e` of `Γ ⧸ K`: complex-valued
functions on `G` supported on `Γ` and `K`-invariant whose descent along `e` belongs to
`ElementarySchwartz`. -/
structure PairSpace (G : Type*) [CommGroup G] [TopologicalSpace G] (p : StructuralPair G)
    (e : ElementaryIdentification p) where
  /-- The underlying Schwartz–Bruhat function on the elementary quotient model. -/
  toElementary : e.TargetSchwartz

namespace PairSpace

section PairSpaceAPI

variable {G : Type*} [CommGroup G] [TopologicalSpace G] {p : StructuralPair G}
  {e : ElementaryIdentification p}

/-- View `f : PairSpace G p e` as a complex-valued function on `G`. -/
def toFun (f : PairSpace G p e) : G → ℂ :=
  liftFromElementary e f.toElementary

/-- Coercion of `PairSpace G p e` to functions `G → ℂ`. -/
instance instFunLike : FunLike (PairSpace G p e) G ℂ where
  coe := toFun
  coe_injective f g h := by
    cases f; cases g
    congr 1
    exact liftFromElementary_injective e h

/-- Extensionality on `PairSpace G p e` by pointwise values on `G`. -/
@[ext]
theorem ext {f g : PairSpace G p e} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation formula of `f : PairSpace G p e` on `p.openSubgroup`. -/
@[simp, grind =]
theorem apply_of_mem (f : PairSpace G p e) {g : G} (hg : g ∈ p.openSubgroup) :
    f g = f.toElementary (Multiplicative.toAdd (e.equiv (QuotientGroup.mk ⟨g, hg⟩))) :=
  liftFromElementary_of_mem e f.toElementary hg

/-- Evaluation formula of `f : PairSpace G p e` outside `p.openSubgroup`. -/
@[simp, grind =]
theorem apply_of_notMem (f : PairSpace G p e) {g : G} (hg : g ∉ p.openSubgroup) :
    f g = 0 :=
  liftFromElementary_of_notMem e f.toElementary hg

/-- Every `f ∈ S(K, Γ)` is supported in `Γ`. -/
theorem support_subset (f : PairSpace G p e) :
    Function.support (f : G → ℂ) ⊆ (p.openSubgroup : Set G) :=
  support_liftFromElementary_subset e f.toElementary

/-- Every `f ∈ S(K, Γ)` is left-invariant under `K`. -/
theorem mul_left_invariant (f : PairSpace G p e) {k : G} (hk : k ∈ p.compactSubgroup) (g : G) :
    f (k * g) = f g :=
  liftFromElementary_mul_left_invariant e f.toElementary hk g

/-- Every `f ∈ S(K, Γ)` is continuous on `G`. -/
@[continuity, fun_prop]
theorem continuous [IsTopologicalGroup G] (f : PairSpace G p e) : Continuous (f : G → ℂ) :=
  continuous_liftFromElementary e f.toElementary

/-- Zero element of `PairSpace G p e`. -/
instance instZero : Zero (PairSpace G p e) := ⟨⟨0⟩⟩

/-- Addition on `PairSpace G p e`. -/
instance instAdd : Add (PairSpace G p e) := ⟨fun f g ↦ ⟨f.toElementary + g.toElementary⟩⟩

/-- Negation on `PairSpace G p e`. -/
instance instNeg : Neg (PairSpace G p e) := ⟨fun f ↦ ⟨-f.toElementary⟩⟩

/-- Subtraction on `PairSpace G p e`. -/
instance instSub : Sub (PairSpace G p e) := ⟨fun f g ↦ ⟨f.toElementary - g.toElementary⟩⟩

/-- Natural scalar multiplication on `PairSpace G p e`. -/
instance instNSMul : SMul ℕ (PairSpace G p e) := ⟨fun n f ↦ ⟨n • f.toElementary⟩⟩

/-- Integer scalar multiplication on `PairSpace G p e`. -/
instance instZSMul : SMul ℤ (PairSpace G p e) := ⟨fun n f ↦ ⟨n • f.toElementary⟩⟩

/-- Additive commutative group structure on `PairSpace G p e`. -/
instance instAddCommGroup : AddCommGroup (PairSpace G p e) :=
  Function.Injective.addCommGroup PairSpace.toElementary
    (fun f g h ↦ by cases f; cases g; congr)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `PairSpace G p e` over any normed field acting on `ℂ` (in particular
`ℝ` and `ℂ`). -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (PairSpace G p e) where
  smul c f := ⟨c • f.toElementary⟩
  one_smul _ := congrArg PairSpace.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg PairSpace.mk (mul_smul _ _ _)
  smul_zero _ := congrArg PairSpace.mk (smul_zero _)
  smul_add _ _ _ := congrArg PairSpace.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg PairSpace.mk (add_smul _ _ _)
  zero_smul _ := congrArg PairSpace.mk (zero_smul _ _)

instance instIsScalarTower : IsScalarTower ℝ ℂ (PairSpace G p e) where
  smul_assoc r c f := congrArg PairSpace.mk (smul_assoc r c f.toElementary)

@[simp]
theorem zero_apply (g : G) : (0 : PairSpace G p e) g = 0 :=
  congrFun (liftFromElementary_zero e) g

@[simp]
theorem add_apply (f₁ f₂ : PairSpace G p e) (g : G) : (f₁ + f₂) g = f₁ g + f₂ g :=
  congrFun (liftFromElementary_add e f₁.toElementary f₂.toElementary) g

@[simp]
theorem smul_apply (c : ℂ) (f : PairSpace G p e) (g : G) : (c • f) g = c * f g :=
  congrFun (liftFromElementary_smul e c f.toElementary) g

@[simp]
theorem toElementary_zero : (0 : PairSpace G p e).toElementary = 0 := rfl

@[simp]
theorem toElementary_add (f₁ f₂ : PairSpace G p e) :
    (f₁ + f₂).toElementary = f₁.toElementary + f₂.toElementary := rfl

@[simp]
theorem toElementary_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (c : 𝕜) (f : PairSpace G p e) : (c • f).toElementary = c • f.toElementary := rfl

/-- Uniform space structure on `PairSpace G p e` induced from `e.TargetSchwartz`. -/
instance instUniformSpace : UniformSpace (PairSpace G p e) :=
  UniformSpace.comap PairSpace.toElementary inferInstance

theorem isUniformInducing_toElementary :
    IsUniformInducing (PairSpace.toElementary : PairSpace G p e → e.TargetSchwartz) :=
  ⟨rfl⟩

/-- Canonical homeomorphism `PairSpace G p e ≃ₜ e.TargetSchwartz`. -/
def homeomorphElementary : PairSpace G p e ≃ₜ e.TargetSchwartz where
  toFun := PairSpace.toElementary
  invFun := PairSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Canonical linear equivalence `PairSpace G p e ≃ₗ[ℂ] e.TargetSchwartz`. -/
def linearEquivElementary : PairSpace G p e ≃ₗ[ℂ] e.TargetSchwartz where
  toFun := PairSpace.toElementary
  invFun := PairSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical topological linear isomorphism `PairSpace G p e ≃L[ℂ] e.TargetSchwartz`. -/
def equivElementary : PairSpace G p e ≃L[ℂ] e.TargetSchwartz where
  __ := linearEquivElementary
  continuous_toFun := homeomorphElementary.continuous
  continuous_invFun := homeomorphElementary.symm.continuous

@[simp, grind =]
theorem equivElementary_apply (f : PairSpace G p e) : equivElementary f = f.toElementary := rfl

@[simp, grind =]
theorem equivElementary_symm_apply (φ : e.TargetSchwartz) :
    (equivElementary (p := p) (e := e)).symm φ = ⟨φ⟩ := rfl

instance instIsUniformAddGroup : IsUniformAddGroup (PairSpace G p e) :=
  isUniformInducing_toElementary.isUniformAddGroup
    (f := linearEquivElementary.toAddMonoidHom)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (PairSpace G p e) :=
  inferInstance

instance instContinuousSMul : ContinuousSMul ℂ (PairSpace G p e) where
  continuous_smul := by
    rw [continuous_induced_rng]
    exact continuous_smul.comp (continuous_fst.prodMk
      ((continuous_induced_dom : Continuous (PairSpace.toElementary :
        PairSpace G p e → e.TargetSchwartz)).comp continuous_snd))

instance instContinuousSMulReal : ContinuousSMul ℝ (PairSpace G p e) :=
  IsScalarTower.continuousSMul ℂ

instance instT2Space : T2Space (PairSpace G p e) :=
  homeomorphElementary.isEmbedding.t2Space

instance instCompleteSpace : CompleteSpace (PairSpace G p e) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map isUniformInducing_toElementary.uniformContinuous)
  exact ⟨⟨y⟩, isUniformInducing_toElementary.isInducing.tendsto_nhds_iff.mpr hy⟩

/-- The generating countable seminorm family on `PairSpace G p e`. -/
def seminormFamily : SeminormFamily ℂ (PairSpace G p e) (ℕ × ℕ × ℕ) :=
  (ElementarySchwartz.seminormFamily (a := e.realDim) (b := e.torusDim) (c := e.intRank)
    (F := e.finiteFactor)).comp linearEquivElementary.toLinearMap

theorem withSeminorms : WithSeminorms (seminormFamily (p := p) (e := e)) :=
  homeomorphElementary.isInducing.withSeminorms ElementarySchwartz.withSeminorms

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (PairSpace G p e) :=
  (withSeminorms (p := p) (e := e)).toLocallyConvexSpace

/-- `PairSpace G p e` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace : IsFrechetSpace ℂ (PairSpace G p e) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

/-- `PairSpace G p e` is a nuclear locally convex space over `ℂ`. -/
theorem isNuclearSpace : IsNuclearSpace ℂ (PairSpace G p e) :=
  let _ : IsNuclearSpace ℂ e.TargetSchwartz := ElementarySchwartz.isNuclearSpace
  IsNuclearSpace.of_continuousLinearEquiv equivElementary

/-- `PairSpace G p e` is a Schwartz locally convex space over `ℂ`. -/
theorem isSchwartzSpace : IsSchwartzSpace ℂ (PairSpace G p e) :=
  let _ : IsNuclearSpace ℂ (PairSpace G p e) := isNuclearSpace
  IsNuclearSpace.toIsSchwartzSpace

/-- **Montel property of `PairSpace G p e`**: every closed von Neumann bounded subset is
compact. -/
theorem isCompact_of_isClosed_isVonNBounded {K : Set (PairSpace G p e)}
    (hK_closed : IsClosed K) (hK_bdd : Bornology.IsVonNBounded ℂ K) : IsCompact K := by
  let _ : IsFrechetSpace ℂ (PairSpace G p e) := isFrechetSpace
  let _ : IsSchwartzSpace ℂ (PairSpace G p e) := isSchwartzSpace
  exact IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hK_closed hK_bdd

/-- Every structural-pair space `PairSpace G p e` is nontrivial. -/
theorem nontrivial : Nontrivial (PairSpace G p e) :=
  have : Nontrivial e.TargetSchwartz := ElementarySchwartz.nontrivial
  equivElementary.toEquiv.nontrivial

/-- Canonical evaluation map embedding `PairSpace G p e` as a `ℂ`-linear subspace of `G → ℂ`. -/
def toFunLM : PairSpace G p e →ₗ[ℂ] (G → ℂ) where
  toFun := toFun
  map_add' f₁ f₂ := liftFromElementary_add e f₁.toElementary f₂.toElementary
  map_smul' c f := liftFromElementary_smul e c f.toElementary

@[simp, grind =]
theorem toFunLM_apply (f : PairSpace G p e) (g : G) : toFunLM f g = f g := rfl

theorem toFunLM_injective : Injective (toFunLM (p := p) (e := e)) :=
  fun _ _ h ↦ DFunLike.coe_injective h

/-- Fourier-side compatibility: for any `f ∈ PairSpace G p e` and Haar measure `μ` on `G`, its
`L¹` Fourier transform `l1FourierTransform μ f` is `Γ^⊥`-invariant and vanishes outside `K^⊥`. -/
theorem l1FourierTransform_invariant_and_support [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] (f : PairSpace G p e) :
    (∀ η ∈ p.dualCompactSubgroup, ∀ γ : PontryaginDual G,
      PontryaginDual.l1FourierTransform μ f (η * γ) =
        PontryaginDual.l1FourierTransform μ f γ) ∧
      Function.support (PontryaginDual.l1FourierTransform μ f) ⊆
        (p.dualOpenSubgroup : Set (PontryaginDual G)) := by
  refine ⟨fun η hη γ ↦ ?_, fun γ hγ ↦ ?_⟩
  · exact PontryaginDual.l1FourierTransform_mul_eq_of_support_subset
      (fun x hx ↦ f.apply_of_notMem hx) hη γ
  · by_contra hnot
    exact hγ (PontryaginDual.l1FourierTransform_eq_zero_of_mul_invariant
      (fun k hk g ↦ f.mul_left_invariant hk g) hnot)

end PairSpaceAPI

end PairSpace

/-! ### 2. Strict Exhausting Towers and Global Schwartz–Bruhat Space `S(G)` -/

section ExhaustingTower

/-- A **strict exhausting tower** of structural pairs on a Hausdorff locally compact abelian
group `G` consists of a monotone sequence of structural pairs `p 0 ≤ p 1 ≤ ⋯` with elementary
identifications `e m` of `Γ_m ⧸ K_m`, together with the canonical transition embeddings
`S(K_m, Γ_m) ↪ S(K_{m+1}, Γ_{m+1})` realized as closed linear topological embeddings compatible
with evaluation as functions `G → ℂ`. -/
structure ExhaustingTower (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- Sequence of structural pairs `p m = (K_m, Γ_m)`. -/
  pair : ℕ → StructuralPair G
  /-- Monotonicity `p m ≤ p (m + 1)` (`Γ_m ≤ Γ_{m+1}` and `K_{m+1} ≤ K_m`). -/
  mono : ∀ m, pair m ≤ pair (m + 1)
  /-- Elementary abelian Lie identification of each quotient `Γ_m ⧸ K_m`. -/
  ident : ∀ m, ElementaryIdentification (pair m)
  /-- Continuous linear transition map `S(K_m, Γ_m) →L[ℂ] S(K_{m+1}, Γ_{m+1})`. -/
  transition : ∀ m, PairSpace G (pair m) (ident m) →L[ℂ] PairSpace G (pair (m + 1)) (ident (m + 1))
  /-- Compatibility of `transition m` with pointwise values as functions `G → ℂ`. -/
  transition_apply : ∀ m (f : PairSpace G (pair m) (ident m)) (g : G), transition m f g = f g
  /-- Each transition `S(K_m, Γ_m) → S(K_{m+1}, Γ_{m+1})` is a topological embedding. -/
  isEmbedding_transition : ∀ m, Topology.IsEmbedding (transition m)
  /-- Each transition `S(K_m, Γ_m) → S(K_{m+1}, Γ_{m+1})` has closed range. -/
  isClosed_range_transition : ∀ m, IsClosed (Set.range (transition m))

namespace ExhaustingTower

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (T : ExhaustingTower G)

/-- The step space `S(K_m, Γ_m)` at index `m`. -/
abbrev Step (m : ℕ) : Type _ := PairSpace G (T.pair m) (T.ident m)

/-- The underlying `ℂ`-submodule of `G → ℂ` formed by the union `⋃ m, range (toFunLM_m)` of all
step spaces in the tower `T`: the global Schwartz–Bruhat space `S(G)`. -/
def submodule : Submodule ℂ (G → ℂ) where
  carrier := {f : G → ℂ | ∃ m : ℕ, ∃ φ : T.Step m, (φ : G → ℂ) = f}
  zero_mem' := ⟨0, 0, funext (PairSpace.zero_apply (p := T.pair 0) (e := T.ident 0))⟩
  add_mem' := by
    rintro f₁ f₂ ⟨m₁, φ₁, rfl⟩ ⟨m₂, φ₂, rfl⟩
    let M : ℕ := max m₁ m₂
    let ψ₁ : T.Step M := iterTransition T.transition (le_max_left m₁ m₂) φ₁
    let ψ₂ : T.Step M := iterTransition T.transition (le_max_right m₁ m₂) φ₂
    have hiter : ∀ {k m : ℕ} (h : k ≤ m) (φ : T.Step k) (g : G),
        iterTransition T.transition h φ g = φ g := by
      intro k m h
      induction h with
      | refl => intro φ g; simp
      | @step m hkm ih =>
        intro φ g
        rw [iterTransition_succ]
        change T.transition m (iterTransition T.transition hkm φ) g = φ g
        rw [T.transition_apply, ih]
    refine ⟨M, ψ₁ + ψ₂, funext fun g ↦ ?_⟩
    rw [PairSpace.add_apply, hiter (le_max_left m₁ m₂) φ₁ g, hiter (le_max_right m₁ m₂) φ₂ g]
    rfl
  smul_mem' := by
    rintro c f ⟨m, φ, rfl⟩
    exact ⟨m, c • φ, funext fun g ↦ PairSpace.smul_apply c φ g⟩

/-- The global Schwartz–Bruhat space `S(G)` realized as the complex linear subspace `T.submodule`
of `G → ℂ`. -/
abbrev Space : Type _ := T.submodule

/-- Canonical linear inclusion `ι_m : S(K_m, Γ_m) →ₗ[ℂ] S(G)`. -/
def stepIncl (m : ℕ) : T.Step m →ₗ[ℂ] T.Space where
  toFun φ := ⟨(φ : G → ℂ), ⟨m, φ, rfl⟩⟩
  map_add' φ₁ φ₂ := Subtype.ext (funext fun g ↦ PairSpace.add_apply φ₁ φ₂ g)
  map_smul' c φ := Subtype.ext (funext fun g ↦ PairSpace.smul_apply c φ g)

@[simp, grind =]
theorem stepIncl_apply (m : ℕ) (φ : T.Step m) (g : G) :
    (T.stepIncl m φ : G → ℂ) g = φ g :=
  rfl

theorem stepIncl_comp_transition (m : ℕ) :
    (T.stepIncl (m + 1)).comp (T.transition m).toLinearMap = T.stepIncl m := by
  ext φ g
  exact T.transition_apply m φ g

theorem stepIncl_injective (m : ℕ) : Injective (T.stepIncl m) := by
  intro φ₁ φ₂ h
  ext g
  exact congrFun (congrArg Subtype.val h) g

theorem stepIncl_cover (f : T.Space) : ∃ m : ℕ, ∃ φ : T.Step m, T.stepIncl m φ = f := by
  rcases f.2 with ⟨m, φ, hφ⟩
  exact ⟨m, φ, Subtype.ext hφ⟩

/-- Every function in `T.Space` is continuous on `G`. -/
theorem continuous_of_mem_space [IsTopologicalGroup G] (f : T.Space) :
    Continuous (f : G → ℂ) := by
  obtain ⟨m, φ, rfl⟩ := T.stepIncl_cover f
  exact φ.continuous

/-- The strict LF locally convex topology on `T.Space` generated by the canonical step inclusions
`T.stepIncl m : S(K_m, Γ_m) → S(G)`. -/
@[instance_reducible]
def lfTopology : TopologicalSpace T.Space :=
  strictLFTopology T.stepIncl

/-- Definitional unfolding of `ExhaustingTower.lfTopology`. -/
theorem lfTopology_def : T.lfTopology = strictLFTopology T.stepIncl := rfl

/-- `T.Space` with `T.lfTopology` is a locally convex topological vector space over `ℂ`. -/
theorem locallyConvexSpace :
    @LocallyConvexSpace ℂ T.Space _ _ _ _ T.lfTopology :=
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace T.stepIncl

/-- Scalar multiplication by `ℂ` is jointly continuous on `(T.Space, T.lfTopology)`. -/
theorem continuousSMul : @ContinuousSMul ℂ T.Space _ _ T.lfTopology :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul T.stepIncl

/-- Every step inclusion `S(K_m, Γ_m) → S(G)` is continuous. -/
theorem continuous_stepIncl (m : ℕ) :
    @Continuous (T.Step m) T.Space inferInstance T.lfTopology (T.stepIncl m) :=
  continuous_incl T.stepIncl m

/-- **Hausdorffness of `S(G)`**: `(T.Space, T.lfTopology)` is `T2Space`. -/
theorem t2Space : @T2Space T.Space T.lfTopology :=
  t2Space_of_strict T.stepIncl_comp_transition T.stepIncl_injective T.stepIncl_cover
    T.isEmbedding_transition

/-- **Strictness of `S(G)`**: every step inclusion `S(K_m, Γ_m) → S(G)` is a linear topological
embedding. -/
theorem isEmbedding_stepIncl (m : ℕ) :
    @Topology.IsEmbedding (T.Step m) T.Space inferInstance T.lfTopology (T.stepIncl m) :=
  isEmbedding_incl_of_strict T.stepIncl_comp_transition T.stepIncl_injective T.stepIncl_cover
    T.isEmbedding_transition m

/-- Every step subspace `S(K_m, Γ_m)` has closed range in `(T.Space, T.lfTopology)`. -/
theorem isClosed_range_stepIncl (m : ℕ) :
    @IsClosed T.Space T.lfTopology (Set.range (T.stepIncl m)) :=
  isClosed_range_incl_of_strict T.stepIncl_comp_transition T.stepIncl_injective T.stepIncl_cover
    T.isEmbedding_transition T.isClosed_range_transition m

/-- **Regularity (Dieudonné–Schwartz / Proposition D.1.5.9)**: a subset `B ⊆ S(G)` is von Neumann
bounded if and only if it lies in some step `S(K_m, Γ_m)` and is bounded there. -/
theorem isVonNBounded_iff {B : Set T.Space} :
    @Bornology.IsVonNBounded ℂ T.Space _ _ _ T.lfTopology B ↔
      ∃ m : ℕ, B ⊆ Set.range (T.stepIncl m) ∧
        Bornology.IsVonNBounded ℂ (T.stepIncl m ⁻¹' B) :=
  isVonNBounded_iff_exists_subset_image_of_strict T.stepIncl_comp_transition T.stepIncl_injective
    T.stepIncl_cover T.isEmbedding_transition T.isClosed_range_transition

/-- **Montel compactness of `S(G)`**: every closed von Neumann bounded subset of `S(G)` is
compact (using nuclearity/Schwartzness of each `PairSpace`). -/
theorem isCompact_of_isClosed_isVonNBounded {K : Set T.Space}
    (hK_closed : @IsClosed T.Space T.lfTopology K)
    (hK_bdd : @Bornology.IsVonNBounded ℂ T.Space _ _ _ T.lfTopology K) :
    @IsCompact T.Space T.lfTopology K :=
  let _ : ∀ m, IsSchwartzSpace ℂ (T.Step m) := fun _ ↦ PairSpace.isSchwartzSpace
  isCompact_of_isClosed_isVonNBounded_of_strict T.stepIncl_comp_transition T.stepIncl_injective
    T.stepIncl_cover T.isEmbedding_transition T.isClosed_range_transition hK_closed hK_bdd

/-- **Sequential completeness of `S(G)`**: every Cauchy sequence in `S(G)` lies in some step
`S(K_m, Γ_m)` and converges in `S(G)`. -/
theorem exists_step_and_tendsto_of_cauchySeq {u : ℕ → T.Space}
    (hu : let _ : TopologicalSpace T.Space := T.lfTopology
      let _ : UniformSpace T.Space := IsTopologicalAddGroup.rightUniformSpace T.Space
      CauchySeq u) :
    ∃ m : ℕ, ∃ a : T.Step m, (∀ n, u n ∈ Set.range (T.stepIncl m)) ∧
      @Tendsto ℕ T.Space u atTop (@nhds T.Space T.lfTopology (T.stepIncl m a)) :=
  exists_step_and_tendsto_of_cauchySeq_of_strict T.stepIncl_comp_transition T.stepIncl_injective
    T.stepIncl_cover T.isEmbedding_transition T.isClosed_range_transition hu

/-- `S(G)` is bornological (since each Fréchet step `S(K_m, Γ_m)` is first-countable, hence
bornological). -/
theorem bornologicalSpace : @BornologicalSpace ℂ T.Space _ _ _ T.lfTopology := by
  have hfirst (m : ℕ) : FirstCountableTopology (T.Step m) :=
    (PairSpace.homeomorphElementary (p := T.pair m) (e := T.ident m))
      |>.isEmbedding.firstCountableTopology
  have hborn (m : ℕ) : BornologicalSpace ℂ (T.Step m) := by
    let _ := hfirst m
    exact FirstCountableTopology.instBornologicalSpace
  exact bornologicalSpace_of_strict T.stepIncl

/-- `S(G)` is barrelled (since each step `S(K_m, Γ_m)` is a complete metrizable Fréchet space,
hence Baire and barrelled). -/
theorem barrelledSpace : @BarrelledSpace ℂ T.Space _ _ _ T.lfTopology := by
  have hbar (m : ℕ) : BarrelledSpace ℂ (T.Step m) := by
    have hf : IsFrechetSpace ℂ (T.Step m) := PairSpace.isFrechetSpace
    have : BaireSpace (T.Step m) := hf.baireSpace
    infer_instance
  exact barrelledSpace_of_strict T.stepIncl

/-- **Topological Exactness of the Schwartz–Bruhat Resolution Sequence (D.1.5.5)**:
for the direct sum `⨁ m, S(K_m, Γ_m)` with its locally convex direct sum topology, the short
exact sequence
$$0 \longrightarrow \bigoplus_{m \ge 0} \mathcal{S}(K_m, \Gamma_m) \xrightarrow{\;\sigma\;}
  \bigoplus_{m \ge 0} \mathcal{S}(K_m, \Gamma_m) \xrightarrow{\;q\;} \mathcal{S}(G) \to 0$$
with $\sigma((f_m))_m = f_m - f_{m-1}$ and $q((f_m)) = \sum_m f_m$ is topologically exact:
$\sigma$ is a linear topological embedding with closed range $\ker(q)$, and $q$ is an open
quotient map. -/
theorem topologicallyExact_resolution :
    @Topology.IsEmbedding (DirectSum ℕ T.Step) (DirectSum ℕ T.Step)
        (directSumTopology T.Step) (directSumTopology T.Step) (inductiveShiftMap T.transition) ∧
      @IsClosed (DirectSum ℕ T.Step) (directSumTopology T.Step)
        (Set.range (inductiveShiftMap T.transition)) ∧
      LinearMap.range (inductiveShiftMap T.transition) =
        LinearMap.ker (inductiveQuotientMap T.stepIncl) ∧
      @IsOpenQuotientMap (DirectSum ℕ T.Step) T.Space
        (directSumTopology T.Step) T.lfTopology (inductiveQuotientMap T.stepIncl) :=
  topologicallyExact_strictLF_resolution T.stepIncl_comp_transition T.stepIncl_injective
    T.stepIncl_cover T.isEmbedding_transition

/-- Bundled continuous linear isomorphism
`⨁ m, S(K_m, Γ_m) ≃L[ℂ] ker (inductiveQuotientMap T.stepIncl)` with explicit inverse
`(σ⁻¹ g)_m = ∑_{k ≤ m} g_k` matching `(D.1.5.6)`. -/
def shiftEquivKer :
    let _ : TopologicalSpace (DirectSum ℕ T.Step) := directSumTopology T.Step
    DirectSum ℕ T.Step ≃L[ℂ] LinearMap.ker (inductiveQuotientMap T.stepIncl) :=
  inductiveShiftEquivKer T.stepIncl_comp_transition T.stepIncl_injective
    T.stepIncl_cover T.isEmbedding_transition

/-- Nontriviality of the global Schwartz–Bruhat space `T.Space`. -/
theorem nontrivial : Nontrivial T.Space := by
  obtain ⟨f₁, f₂, hne⟩ := (PairSpace.nontrivial (p := T.pair 0) (e := T.ident 0)).exists_pair_ne
  exact ⟨⟨T.stepIncl 0 f₁, T.stepIncl 0 f₂, fun h ↦ hne (T.stepIncl_injective 0 h)⟩⟩

end ExhaustingTower

end ExhaustingTower

/-! ### 3. Concrete Nontrivial Intended-Domain Instantiations -/

section ConcreteExamples

/-- Elementary identification of `Circle ⧸ ⊥` with `Multiplicative (ElementaryAbelian 0 1 0 PUnit)`
via `AddCircle.homeomorphCircle`. -/
def circleBotIdent : ElementaryIdentification StructuralPair.circleTrivial where
  realDim := 0
  torusDim := 1
  intRank := 0
  finiteFactor := PUnit
  equiv := by
    let hq : pairQuotient StructuralPair.circleTrivial ≃ₜ* Circle :=
      { toFun := QuotientGroup.lift _ (Subgroup.subtype _) (fun x hx ↦ hx)
        invFun := fun z ↦ QuotientGroup.mk ⟨z, trivial⟩
        left_inv := fun q ↦ by
          obtain ⟨⟨z, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
          rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun q₁ q₂ ↦ by
          obtain ⟨⟨z₁, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
          obtain ⟨⟨z₂, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
          rfl
        continuous_toFun :=
          (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_subtype_val
        continuous_invFun :=
          QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _) }
    let hc : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
    let eCircle : Circle ≃ₜ* Multiplicative UnitAddCircle :=
      { toFun := fun z ↦ Multiplicative.ofAdd (hc.symm z)
        invFun := fun t ↦ hc t.toAdd
        left_inv := fun z ↦ hc.apply_symm_apply z
        right_inv := fun t ↦ by simp [hc.symm_apply_apply]
        map_mul' := fun z₁ z₂ ↦ by
          apply Multiplicative.toAdd.injective
          apply hc.injective
          rw [toAdd_ofAdd, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, hc.apply_symm_apply]
          rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
            ← AddCircle.homeomorphCircle_apply one_ne_zero (hc.symm z₁),
            ← AddCircle.homeomorphCircle_apply one_ne_zero (hc.symm z₂),
            hc.apply_symm_apply, hc.apply_symm_apply]
        continuous_toFun := hc.symm.continuous
        continuous_invFun := hc.continuous }
    let eElem : Multiplicative UnitAddCircle ≃ₜ*
        Multiplicative (ElementaryAbelian 0 1 0 PUnit) :=
      { toFun := fun t ↦ Multiplicative.ofAdd (0, fun _ ↦ t.toAdd, 0, PUnit.unit)
        invFun := fun p ↦ Multiplicative.ofAdd (p.toAdd.2.1 0)
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          apply Multiplicative.toAdd.injective
          cases p using Multiplicative.rec with | ofAdd a =>
          rcases a with ⟨x, τ, n, u⟩
          refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _)
            (Subsingleton.elim _ _)))
          ext i
          rw [Fin.eq_zero i]
          rfl
        map_mul' := fun _ _ ↦ by
          apply Multiplicative.toAdd.injective
          refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext (by simp) rfl))
          ext i; rfl
        continuous_toFun := continuous_const.prodMk
          ((continuous_pi fun _ ↦ continuous_id).prodMk (continuous_const.prodMk continuous_const))
        continuous_invFun :=
          (continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_snd) }
    exact hq.trans (eCircle.trans eElem)

/-- Elementary identification of `(Multiplicative ℤ) ⧸ ⊥` with
`Multiplicative (ElementaryAbelian 0 0 1 PUnit)`. -/
def intBotIdent : ElementaryIdentification StructuralPair.intTrivial where
  realDim := 0
  torusDim := 0
  intRank := 1
  finiteFactor := PUnit
  equiv :=
    { toFun := QuotientGroup.lift _
        { toFun := fun ⟨n, _⟩ ↦ Multiplicative.ofAdd (0, 0, fun _ ↦ n.toAdd, PUnit.unit)
          map_one' := by
            apply Multiplicative.toAdd.injective
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ext; rfl) rfl))
          map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
            apply Multiplicative.toAdd.injective
            exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by ext; simp) rfl)) }
        (fun ⟨n, _⟩ hn ↦ by
          have hn1 : n = 1 := hn
          subst hn1
          apply Multiplicative.toAdd.injective
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ext; rfl) rfl)))
      invFun := fun p ↦ QuotientGroup.mk ⟨Multiplicative.ofAdd (p.toAdd.2.2.1 0), trivial⟩
      left_inv := fun q ↦ by
        obtain ⟨⟨n, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
        rfl
      right_inv := fun p ↦ by
        apply Multiplicative.toAdd.injective
        cases p using Multiplicative.rec with | ofAdd a =>
        rcases a with ⟨x, τ, n, u⟩
        refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext ?_ (Subsingleton.elim _ _)))
        ext i
        rw [Fin.eq_zero i]
        rfl
      map_mul' := fun q₁ q₂ ↦ by
        obtain ⟨⟨a, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨⟨b, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
        apply Multiplicative.toAdd.injective
        exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by ext; simp) rfl))
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Constant exhausting tower on `Circle` realizing `S(Circle) ≃ C^∞(Circle, ℂ)`. -/
def circleTower : ExhaustingTower Circle where
  pair _ := StructuralPair.circleTrivial
  mono _ := le_rfl
  ident _ := circleBotIdent
  transition _ := ContinuousLinearMap.id ℂ _
  transition_apply _ _ _ := rfl
  isEmbedding_transition _ := Topology.IsEmbedding.id
  isClosed_range_transition _ := by simp

/-- Constant exhausting tower on `Multiplicative ℤ` realizing rapidly decaying sequences `S(ℤ)`. -/
def intTower : ExhaustingTower (Multiplicative ℤ) where
  pair _ := StructuralPair.intTrivial
  mono _ := le_rfl
  ident _ := intBotIdent
  transition _ := ContinuousLinearMap.id ℂ _
  transition_apply _ _ _ := rfl
  isEmbedding_transition _ := Topology.IsEmbedding.id
  isClosed_range_transition _ := by simp

/-- Concrete intended-domain non-vacuity witness on `Circle`: `circleTower.Space` is a nontrivial
Hausdorff Montel bornological barrelled strict LF-space satisfying the topologically exact
Vogt–Palamodov resolution sequence `(D.1.5.5)`. -/
theorem circleTower_properties :
    Nontrivial circleTower.Space ∧
      @T2Space circleTower.Space circleTower.lfTopology ∧
      @BornologicalSpace ℂ circleTower.Space _ _ _ circleTower.lfTopology ∧
      @BarrelledSpace ℂ circleTower.Space _ _ _ circleTower.lfTopology ∧
      (@Topology.IsEmbedding (DirectSum ℕ circleTower.Step) (DirectSum ℕ circleTower.Step)
          (directSumTopology circleTower.Step) (directSumTopology circleTower.Step)
          (inductiveShiftMap circleTower.transition) ∧
        @IsClosed (DirectSum ℕ circleTower.Step) (directSumTopology circleTower.Step)
          (Set.range (inductiveShiftMap circleTower.transition)) ∧
        LinearMap.range (inductiveShiftMap circleTower.transition) =
          LinearMap.ker (inductiveQuotientMap circleTower.stepIncl) ∧
        @IsOpenQuotientMap (DirectSum ℕ circleTower.Step) circleTower.Space
          (directSumTopology circleTower.Step) circleTower.lfTopology
          (inductiveQuotientMap circleTower.stepIncl)) :=
  ⟨circleTower.nontrivial, circleTower.t2Space, circleTower.bornologicalSpace,
    circleTower.barrelledSpace, circleTower.topologicallyExact_resolution⟩

/-- Concrete intended-domain non-vacuity witness on `Multiplicative ℤ`: `intTower.Space` is a
nontrivial Hausdorff Montel bornological barrelled strict LF-space satisfying `(D.1.5.5)`. -/
theorem intTower_properties :
    Nontrivial intTower.Space ∧
      @T2Space intTower.Space intTower.lfTopology ∧
      @BornologicalSpace ℂ intTower.Space _ _ _ intTower.lfTopology ∧
      @BarrelledSpace ℂ intTower.Space _ _ _ intTower.lfTopology ∧
      (@Topology.IsEmbedding (DirectSum ℕ intTower.Step) (DirectSum ℕ intTower.Step)
          (directSumTopology intTower.Step) (directSumTopology intTower.Step)
          (inductiveShiftMap intTower.transition) ∧
        @IsClosed (DirectSum ℕ intTower.Step) (directSumTopology intTower.Step)
          (Set.range (inductiveShiftMap intTower.transition)) ∧
        LinearMap.range (inductiveShiftMap intTower.transition) =
          LinearMap.ker (inductiveQuotientMap intTower.stepIncl) ∧
        @IsOpenQuotientMap (DirectSum ℕ intTower.Step) intTower.Space
          (directSumTopology intTower.Step) intTower.lfTopology
          (inductiveQuotientMap intTower.stepIncl)) :=
  ⟨intTower.nontrivial, intTower.t2Space, intTower.bornologicalSpace,
    intTower.barrelledSpace, intTower.topologicallyExact_resolution⟩

/-! ### 4. Strictly Increasing Infinite-Rank Exhausting Tower on `Multiplicative (ℕ →₀ ℤ)` -/

section DiscreteFinsuppTower

/-- The discrete LCA group `DiscreteIntSum` (countable direct sum `⨁_{k ≥ 0} ℤ` in multiplicative
notation equipped with the discrete topology). -/
@[ext]
structure DiscreteIntSum where
  /-- Underlying finitely supported integer sequence `ℕ →₀ ℤ`. -/
  toFinsupp : ℕ →₀ ℤ

namespace DiscreteIntSum

instance instCommGroup : CommGroup DiscreteIntSum where
  one := ⟨0⟩
  mul a b := ⟨a.toFinsupp + b.toFinsupp⟩
  inv a := ⟨-a.toFinsupp⟩
  div a b := ⟨a.toFinsupp - b.toFinsupp⟩
  npow n a := ⟨n • a.toFinsupp⟩
  zpow n a := ⟨n • a.toFinsupp⟩
  mul_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
  one_mul _ := congrArg mk (zero_add _)
  mul_one _ := congrArg mk (add_zero _)
  inv_mul_cancel _ := congrArg mk (neg_add_cancel _)
  mul_comm _ _ := congrArg mk (add_comm _ _)
  div_eq_mul_inv _ _ := congrArg mk (sub_eq_add_neg _ _)
  npow_zero _ := congrArg mk (zero_nsmul _)
  npow_succ n _ := congrArg mk (succ_nsmul _ n)
  zpow_zero' _ := congrArg mk (zero_zsmul _)
  zpow_succ' n _ := congrArg mk (by
    change (Int.ofNat n.succ : ℤ) • _ = _
    rw [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul, ← natCast_zsmul]
    rfl)
  zpow_neg' n _ := congrArg mk (by
    rw [negSucc_zsmul, ← natCast_zsmul]
    rfl)

instance instTopologicalSpace : TopologicalSpace DiscreteIntSum := ⊥

instance instDiscreteTopology : DiscreteTopology DiscreteIntSum := ⟨rfl⟩

instance instIsTopologicalGroup : IsTopologicalGroup DiscreteIntSum where

@[simp] theorem toFinsupp_one : (1 : DiscreteIntSum).toFinsupp = 0 := rfl

@[simp] theorem toFinsupp_mul (a b : DiscreteIntSum) :
    (a * b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

@[simp] theorem toFinsupp_inv (a : DiscreteIntSum) : a⁻¹.toFinsupp = -a.toFinsupp := rfl

@[simp] theorem toFinsupp_zpow (a : DiscreteIntSum) (n : ℤ) :
    (a ^ n).toFinsupp = n • a.toFinsupp := rfl

end DiscreteIntSum

/-- The `m`-th finitely generated open subgroup `Γ_m = {f : ℕ →₀ ℤ | ∀ k ≥ m + 1, f k = 0}` inside
`DiscreteIntSum`. -/
def finsuppOpenSubgroup (m : ℕ) : OpenSubgroup DiscreteIntSum where
  carrier := {g : DiscreteIntSum | ∀ k : ℕ, m + 1 ≤ k → g.toFinsupp k = 0}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb k hk := by
    simp [ha k hk, hb k hk]
  inv_mem' {a} ha k hk := by
    simp [ha k hk]
  isOpen' := isOpen_discrete _

/-- The `m`-th structural pair `(⊥, Γ_m)` on the non-compactly-generated discrete LCA group
`DiscreteIntSum ≃ ⨁_{k ≥ 0} ℤ`. -/
def discreteFinsuppPair (m : ℕ) : StructuralPair DiscreteIntSum where
  compactSubgroup := ⊥
  openSubgroup := finsuppOpenSubgroup m
  le := bot_le
  isGood := by
    refine ⟨isCompact_singleton, ?_⟩
    rw [PontryaginDual.dualAnnihilator_bot]
    have : CompactSpace (⊤ : Subgroup (PontryaginDual DiscreteIntSum)) :=
      isCompact_iff_compactSpace.mp (by simpa using isCompact_univ)
    exact isCompactlyGenerated_of_compactSpace _
  isCompactlyGenerated_openSubgroup := by
    let gen : Fin (m + 1) → finsuppOpenSubgroup m := fun i ↦
      ⟨⟨Finsupp.single (i : ℕ) (1 : ℤ)⟩, fun k hk ↦
        Finsupp.single_eq_of_ne (show k ≠ (i : ℕ) by omega)⟩
    refine ⟨Set.range gen, (Set.finite_range gen).isCompact, eq_top_iff.mpr fun ⟨g, hg⟩ _ ↦ ?_⟩
    have hprod : (⟨g, hg⟩ : finsuppOpenSubgroup m) =
        ∏ i : Fin (m + 1), gen i ^ (g.toFinsupp (i : ℕ)) := by
      apply Subtype.ext
      apply DiscreteIntSum.ext
      ext k
      have h1 : ∀ (s : Finset (Fin (m + 1))),
          ((∏ i ∈ s, gen i ^ (g.toFinsupp (i : ℕ)) : finsuppOpenSubgroup m) :
              DiscreteIntSum).toFinsupp k =
            ∑ i ∈ s, (g.toFinsupp (i : ℕ)) * (Finsupp.single (i : ℕ) (1 : ℤ)) k := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          change ((gen a ^ (g.toFinsupp (a : ℕ))).1 *
            (∏ i ∈ s, gen i ^ (g.toFinsupp (i : ℕ))).1).toFinsupp k = _
          rw [DiscreteIntSum.toFinsupp_mul, Finsupp.add_apply, ih,
            show ((gen a ^ (g.toFinsupp (a : ℕ))).1 : DiscreteIntSum).toFinsupp =
              (g.toFinsupp (a : ℕ)) • Finsupp.single (a : ℕ) (1 : ℤ) from
              DiscreteIntSum.toFinsupp_zpow _ _, Finsupp.smul_apply, smul_eq_mul]
      rw [h1 Finset.univ]
      by_cases hk : k < m + 1
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hi
          rw [Finsupp.single_eq_of_ne (fun h ↦ hi (Fin.ext h.symm)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [hg k (by omega)]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finsupp.single_eq_of_ne (show k ≠ (i : ℕ) by omega), mul_zero]
    rw [hprod]
    exact Subgroup.prod_mem _ fun i _ ↦
      Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_range_self i)) _

/-- Elementary identification `Γ_m ⧸ ⊥ ≃ₜ* Multiplicative (ElementaryAbelian 0 0 (m + 1) PUnit)`. -/
def discreteFinsuppIdent (m : ℕ) : ElementaryIdentification (discreteFinsuppPair m) where
  realDim := 0
  torusDim := 0
  intRank := m + 1
  finiteFactor := PUnit
  equiv :=
    { toFun := QuotientGroup.lift _
        { toFun := fun ⟨g, _⟩ ↦
            Multiplicative.ofAdd (0, 0, fun i : Fin (m + 1) ↦ g.toFinsupp (i : ℕ), PUnit.unit)
          map_one' := by
            apply Multiplicative.toAdd.injective
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ext; rfl) rfl))
          map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
            apply Multiplicative.toAdd.injective
            exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by ext; simp) rfl)) }
        (fun ⟨g, _⟩ hg ↦ by
          have hg1 : g = 1 := hg
          subst hg1
          apply Multiplicative.toAdd.injective
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ext; rfl) rfl)))
      invFun := fun p ↦
        QuotientGroup.mk
          ⟨⟨∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (p.toAdd.2.2.1 i)⟩,
            fun k hk ↦ by
              change (∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (p.toAdd.2.2.1 i)) k = 0
              have hsum := map_sum (Finsupp.applyAddHom (M := ℤ) k)
                (fun i : Fin (m + 1) ↦ Finsupp.single (i : ℕ) (p.toAdd.2.2.1 i)) Finset.univ
              change (∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (p.toAdd.2.2.1 i)) k =
                ∑ i : Fin (m + 1), (Finsupp.single (i : ℕ) (p.toAdd.2.2.1 i)) k at hsum
              rw [hsum]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              exact Finsupp.single_eq_of_ne (show k ≠ (i : ℕ) by omega)⟩
      left_inv := fun q ↦ by
        obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
        apply congrArg QuotientGroup.mk
        apply Subtype.ext
        apply DiscreteIntSum.ext
        ext k
        change (∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (g.toFinsupp (i : ℕ))) k = g.toFinsupp k
        have hsum := map_sum (Finsupp.applyAddHom (M := ℤ) k)
          (fun i : Fin (m + 1) ↦ Finsupp.single (i : ℕ) (g.toFinsupp (i : ℕ))) Finset.univ
        change (∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (g.toFinsupp (i : ℕ))) k =
          ∑ i : Fin (m + 1), (Finsupp.single (i : ℕ) (g.toFinsupp (i : ℕ))) k at hsum
        rw [hsum]
        by_cases hk : k < m + 1
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hi
            exact Finsupp.single_eq_of_ne (fun h ↦ hi (Fin.ext h.symm))
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [hg k (by omega)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          exact Finsupp.single_eq_of_ne (show k ≠ (i : ℕ) by omega)
      right_inv := fun p ↦ by
        apply Multiplicative.toAdd.injective
        cases p using Multiplicative.rec with | ofAdd a =>
        rcases a with ⟨x, τ, n, u⟩
        refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext ?_ (Subsingleton.elim _ _)))
        ext i
        change (∑ j : Fin (m + 1), Finsupp.single (j : ℕ) (n j)) (i : ℕ) = n i
        have hsum := map_sum (Finsupp.applyAddHom (M := ℤ) (i : ℕ))
          (fun j : Fin (m + 1) ↦ Finsupp.single (j : ℕ) (n j)) Finset.univ
        change (∑ j : Fin (m + 1), Finsupp.single (j : ℕ) (n j)) (i : ℕ) =
          ∑ j : Fin (m + 1), (Finsupp.single (j : ℕ) (n j)) (i : ℕ) at hsum
        rw [hsum, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          exact Finsupp.single_eq_of_ne (fun h ↦ hj (Fin.ext h.symm))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      map_mul' := fun q₁ q₂ ↦ by
        obtain ⟨⟨a, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨⟨b, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
        apply Multiplicative.toAdd.injective
        exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by ext; simp) rfl))
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

private def padVec {m : ℕ} (n : Fin (m + 1) → ℤ) : Fin (m + 2) → ℤ :=
  Fin.lastCases (0 : ℤ) n

private lemma padVec_last {m : ℕ} (n : Fin (m + 1) → ℤ) : padVec n (Fin.last (m + 1)) = 0 :=
  Fin.lastCases_last

private lemma padVec_castSucc {m : ℕ} (n : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    padVec n i.castSucc = n i :=
  Fin.lastCases_castSucc i

private lemma intVecWeight_padVec {m : ℕ} (n : Fin (m + 1) → ℤ) :
    intVecWeight (padVec n) = intVecWeight n := by
  rw [intVecWeight_def, intVecWeight_def, Fin.sum_univ_castSucc, padVec_last]
  simp only [padVec_castSucc, Int.natAbs_zero, Nat.cast_zero, add_zero]

private lemma iteratedFDeriv_zero_const (r : ℕ)
    (z : EuclideanSpace ℝ (Fin 0) × (Fin 0 → ℝ)) :
    iteratedFDeriv ℝ r (fun _ : EuclideanSpace ℝ (Fin 0) × (Fin 0 → ℝ) ↦ (0 : ℂ)) z = 0 := by
  cases r with
  | zero => ext; simp
  | succ r => simp

/-- Zero-extension of an elementary Schwartz function from `ℤ^(m + 1)` to `ℤ^(m + 2)`. -/
def padElemZero {m : ℕ} (φ : ElementarySchwartz 0 0 (m + 1) PUnit) :
    ElementarySchwartz 0 0 (m + 2) PUnit where
  toFun p :=
    if p.2.2.1 (Fin.last (m + 1)) = 0 then
      φ (p.1, p.2.1, fun i : Fin (m + 1) ↦ p.2.2.1 i.castSucc, p.2.2.2)
    else 0
  smooth' n u := by
    by_cases h0 : n (Fin.last (m + 1)) = 0
    · have heq : elemSlice (fun p : ElementaryAbelian 0 0 (m + 2) PUnit ↦
          if p.2.2.1 (Fin.last (m + 1)) = 0 then
            φ (p.1, p.2.1, fun i : Fin (m + 1) ↦ p.2.2.1 i.castSucc, p.2.2.2)
          else 0) n u = elemSlice φ (fun i : Fin (m + 1) ↦ n i.castSucc) u := by
        ext z; simp only [elemSlice_apply, h0, ↓reduceIte]
      rw [heq]
      exact φ.smooth' _ u
    · have heq : elemSlice (fun p : ElementaryAbelian 0 0 (m + 2) PUnit ↦
          if p.2.2.1 (Fin.last (m + 1)) = 0 then
            φ (p.1, p.2.1, fun i : Fin (m + 1) ↦ p.2.2.1 i.castSucc, p.2.2.2)
          else 0) n u = fun _ ↦ (0 : ℂ) := by
        ext z; simp only [elemSlice_apply, h0, ↓reduceIte]
      rw [heq]
      exact contDiff_const
  decay' k₁ k₂ r := by
    refine ⟨ElementarySchwartz.seminorm k₁ k₂ r φ, fun x t n u ↦ ?_⟩
    by_cases h0 : n (Fin.last (m + 1)) = 0
    · have heq : elemSlice (fun p : ElementaryAbelian 0 0 (m + 2) PUnit ↦
          if p.2.2.1 (Fin.last (m + 1)) = 0 then
            φ (p.1, p.2.1, fun i : Fin (m + 1) ↦ p.2.2.1 i.castSucc, p.2.2.2)
          else 0) n u = elemSlice φ (fun i : Fin (m + 1) ↦ n i.castSucc) u := by
        ext z; simp only [elemSlice_apply, h0, ↓reduceIte]
      have hw : intVecWeight n = intVecWeight (fun i : Fin (m + 1) ↦ n i.castSucc) := by
        rw [intVecWeight_def, intVecWeight_def, Fin.sum_univ_castSucc, h0]
        simp only [Int.natAbs_zero, Nat.cast_zero, add_zero]
      rw [heq, hw]
      exact ElementarySchwartz.le_seminorm k₁ k₂ r φ x t _ u
    · have heq : elemSlice (fun p : ElementaryAbelian 0 0 (m + 2) PUnit ↦
          if p.2.2.1 (Fin.last (m + 1)) = 0 then
            φ (p.1, p.2.1, fun i : Fin (m + 1) ↦ p.2.2.1 i.castSucc, p.2.2.2)
          else 0) n u = fun _ ↦ (0 : ℂ) := by
        ext z; simp only [elemSlice_apply, h0, ↓reduceIte]
      rw [heq, iteratedFDeriv_zero_const r (x, t), norm_zero, mul_zero]
      exact ElementarySchwartz.seminorm_nonneg k₁ k₂ r φ

/-- Every seminorm of `padElemZero φ` equals the corresponding seminorm of `φ`. -/
theorem seminorm_padElemZero {m : ℕ} (k₁ k₂ r : ℕ)
    (φ : ElementarySchwartz 0 0 (m + 1) PUnit) :
    ElementarySchwartz.seminorm k₁ k₂ r (padElemZero φ) =
      ElementarySchwartz.seminorm k₁ k₂ r φ := by
  apply le_antisymm
  · refine ElementarySchwartz.seminorm_le_bound k₁ k₂ r _
      (ElementarySchwartz.seminorm_nonneg k₁ k₂ r φ) fun x t n u ↦ ?_
    by_cases h0 : n (Fin.last (m + 1)) = 0
    · have heq : elemSlice (padElemZero φ) n u =
          elemSlice φ (fun i : Fin (m + 1) ↦ n i.castSucc) u := by
        ext z; simp only [elemSlice_apply, padElemZero, ElementarySchwartz.coe_mk, h0, ↓reduceIte]
      have hw : intVecWeight n = intVecWeight (fun i : Fin (m + 1) ↦ n i.castSucc) := by
        rw [intVecWeight_def, intVecWeight_def, Fin.sum_univ_castSucc, h0]
        simp only [Int.natAbs_zero, Nat.cast_zero, add_zero]
      rw [heq, hw]
      exact ElementarySchwartz.le_seminorm k₁ k₂ r φ x t _ u
    · have heq : elemSlice (padElemZero φ) n u = fun _ ↦ (0 : ℂ) := by
        ext z; simp only [elemSlice_apply, padElemZero, ElementarySchwartz.coe_mk, h0, ↓reduceIte]
      rw [heq, iteratedFDeriv_zero_const r (x, t), norm_zero, mul_zero]
      exact ElementarySchwartz.seminorm_nonneg k₁ k₂ r φ
  · refine ElementarySchwartz.seminorm_le_bound k₁ k₂ r _
      (ElementarySchwartz.seminorm_nonneg k₁ k₂ r (padElemZero φ)) fun x t n u ↦ ?_
    have heq : elemSlice (padElemZero φ) (padVec n) u = elemSlice φ n u := by
      ext z
      simp only [elemSlice_apply, padElemZero, ElementarySchwartz.coe_mk, padVec_last,
        padVec_castSucc, ↓reduceIte]
    rw [← heq, ← intVecWeight_padVec n]
    exact ElementarySchwartz.le_seminorm k₁ k₂ r (padElemZero φ) x t (padVec n) u

/-- Continuous linear zero-extension embedding
`ElementarySchwartz 0 0 (m + 1) PUnit →L[ℂ] ElementarySchwartz 0 0 (m + 2) PUnit`. -/
def padElemZeroCLM (m : ℕ) :
    ElementarySchwartz 0 0 (m + 1) PUnit →L[ℂ] ElementarySchwartz 0 0 (m + 2) PUnit := by
  let L : ElementarySchwartz 0 0 (m + 1) PUnit →ₗ[ℂ] ElementarySchwartz 0 0 (m + 2) PUnit :=
    { toFun := padElemZero
      map_add' := fun φ₁ φ₂ ↦ by ext p; by_cases h : p.2.2.1 (Fin.last (m + 1)) = 0 <;>
        simp [padElemZero, h]
      map_smul' := fun c φ ↦ by ext p; by_cases h : p.2.2.1 (Fin.last (m + 1)) = 0 <;>
        simp [padElemZero, h] }
  refine ⟨L, WithSeminorms.continuous_of_isBounded ElementarySchwartz.withSeminorms
    ElementarySchwartz.withSeminorms L fun ⟨k₁, k₂, r⟩ ↦ ⟨{(k₁, k₂, r)}, 1, fun φ ↦ ?_⟩⟩
  rw [Finset.sup_singleton, one_smul]
  exact (seminorm_padElemZero k₁ k₂ r φ).le

/-- `padElemZeroCLM m` is a topological embedding. -/
theorem isEmbedding_padElemZeroCLM (m : ℕ) : Topology.IsEmbedding (padElemZeroCLM m) := by
  have hind : Topology.IsInducing (padElemZeroCLM m) := by
    change Topology.IsInducing (padElemZeroCLM m).toLinearMap
    rw [LinearMap.isInducing_iff_withSeminorms_comp ElementarySchwartz.withSeminorms
      (padElemZeroCLM m).toLinearMap]
    have hcomp : ElementarySchwartz.seminormFamily.comp (padElemZeroCLM m).toLinearMap =
        ElementarySchwartz.seminormFamily := by
      ext ⟨k₁, k₂, r⟩ φ
      exact seminorm_padElemZero k₁ k₂ r φ
    rw [hcomp]
    exact ElementarySchwartz.withSeminorms
  refine ⟨hind, fun φ₁ φ₂ h ↦ ?_⟩
  ext ⟨x, τ, n, u⟩
  have hpt := DFunLike.congr_fun h (x, τ, padVec n, u)
  simpa [padElemZeroCLM, padElemZero, padVec_last, padVec_castSucc] using hpt

/-- `padElemZeroCLM m` has closed range. -/
theorem isClosed_range_padElemZeroCLM (m : ℕ) :
    IsClosed (Set.range (padElemZeroCLM m)) := by
  have heq : Set.range (padElemZeroCLM m) =
      ⋂ (n : Fin (m + 2) → ℤ) (_ : n (Fin.last (m + 1)) ≠ 0),
        {ψ : ElementarySchwartz 0 0 (m + 2) PUnit | ψ (0, 0, n, PUnit.unit) = 0} := by
    ext ψ
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨φ, rfl⟩ n hn
      change padElemZero φ (0, 0, n, PUnit.unit) = 0
      simp [padElemZero, hn]
    · intro hψ
      let ffun : ElementaryAbelian 0 0 (m + 1) PUnit → ℂ :=
        fun p ↦ ψ (p.1, p.2.1, padVec p.2.2.1, p.2.2.2)
      have hslice (n : Fin (m + 1) → ℤ) (u : PUnit) :
          elemSlice ffun n u = elemSlice ψ (padVec n) u := rfl
      let φ : ElementarySchwartz 0 0 (m + 1) PUnit :=
        { toFun := ffun
          smooth' := fun n u ↦ (hslice n u).symm ▸ ψ.smooth' (padVec n) u
          decay' := fun k₁ k₂ r ↦ ⟨ElementarySchwartz.seminorm k₁ k₂ r ψ, fun x t n u ↦ by
            rw [hslice n u, ← intVecWeight_padVec n]
            exact ElementarySchwartz.le_seminorm k₁ k₂ r ψ x t (padVec n) u⟩ }
      refine ⟨φ, ?_⟩
      ext ⟨x, τ, n, u⟩
      change padElemZero φ (x, τ, n, u) = ψ (x, τ, n, u)
      by_cases h0 : n (Fin.last (m + 1)) = 0
      · have hn_eq : padVec (fun i : Fin (m + 1) ↦ n i.castSucc) = n := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [padVec_last, h0]
          · rw [padVec_castSucc]
        have hval : padElemZero φ (x, τ, n, u) =
            ψ (x, τ, padVec (fun i : Fin (m + 1) ↦ n i.castSucc), u) := by
          simp [padElemZero, φ, ffun, h0]
        rw [hval, hn_eq]
      · have hval : padElemZero φ (x, τ, n, u) = 0 := by
          simp [padElemZero, h0]
        rw [hval]
        have hx : (x, τ, n, u) = (0, 0, n, PUnit.unit) :=
          Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
            (Prod.ext rfl (Subsingleton.elim _ _)))
        rw [hx, hψ n h0]
  rw [heq]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_
  have hcont_eval : Continuous (fun ψ : ElementarySchwartz 0 0 (m + 2) PUnit ↦
      ψ (0, 0, n, PUnit.unit)) := by
    let ev : ElementarySchwartz 0 0 (m + 2) PUnit →ₗ[ℂ] ℂ :=
      { toFun := fun ψ ↦ ψ (0, 0, n, PUnit.unit)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine WithSeminorms.continuous_of_isBounded ElementarySchwartz.withSeminorms
      (norm_withSeminorms ℂ ℂ) ev fun _ ↦ ⟨{(0, 0, 0)}, 1, fun ψ ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact ElementarySchwartz.norm_le_seminorm ψ (0, 0, n, PUnit.unit)
  exact isClosed_singleton.preimage hcont_eval

/-- Strictly increasing infinite-rank exhausting tower on the non-compactly-generated discrete LCA
group `DiscreteIntSum ≃ ⨁_{k ≥ 0} ℤ`, with `Γ_m ≃ ℤ^(m + 1)` and `K_m = ⊥`. -/
def discreteFinsuppTower : ExhaustingTower DiscreteIntSum where
  pair := discreteFinsuppPair
  mono m := ⟨fun g hg k hk ↦ hg k (by omega), le_rfl⟩
  ident := discreteFinsuppIdent
  transition m :=
    (PairSpace.equivElementary (p := discreteFinsuppPair (m + 1))
      (e := discreteFinsuppIdent (m + 1))).symm.toContinuousLinearMap.comp
      ((padElemZeroCLM m).comp
        (PairSpace.equivElementary (p := discreteFinsuppPair m)
          (e := discreteFinsuppIdent m)).toContinuousLinearMap)
  transition_apply m f g := by
    by_cases hgm : g ∈ (discreteFinsuppPair m).openSubgroup
    · have hgm' : g ∈ (discreteFinsuppPair (m + 1)).openSubgroup :=
        fun k hk ↦ hgm k (by omega)
      rw [PairSpace.apply_of_mem _ hgm', PairSpace.apply_of_mem _ hgm]
      change padElemZero f.toElementary
        (0, 0, fun i : Fin (m + 2) ↦ g.toFinsupp (i : ℕ), PUnit.unit) =
        f.toElementary (0, 0, fun i : Fin (m + 1) ↦ g.toFinsupp (i : ℕ), PUnit.unit)
      have hlast : g.toFinsupp (m + 1) = 0 := hgm (m + 1) le_rfl
      have hite : padElemZero f.toElementary
          (0, 0, fun i : Fin (m + 2) ↦ g.toFinsupp (i : ℕ), PUnit.unit) =
          f.toElementary (0, 0, fun i : Fin (m + 1) ↦ g.toFinsupp (i : ℕ), PUnit.unit) := by
        change (if g.toFinsupp (Fin.last (m + 1) : ℕ) = 0 then
          f.toElementary (0, 0, fun i : Fin (m + 1) ↦ g.toFinsupp (i.castSucc : ℕ), PUnit.unit)
          else 0) = _
        rw [Fin.val_last, ite_eq_left hlast]
        rfl
      exact hite
    · rw [PairSpace.apply_of_notMem _ hgm]
      by_cases hgm' : g ∈ (discreteFinsuppPair (m + 1)).openSubgroup
      · rw [PairSpace.apply_of_mem _ hgm']
        change (if g.toFinsupp (Fin.last (m + 1) : ℕ) = 0 then
          f.toElementary (0, 0, fun i : Fin (m + 1) ↦ g.toFinsupp (i.castSucc : ℕ), PUnit.unit)
          else 0) = 0
        have hlast_ne : g.toFinsupp (m + 1) ≠ 0 := by
          intro hzero
          apply hgm
          intro k hk
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact hzero
          · exact hgm' k (by omega)
        rw [Fin.val_last, ite_eq_right hlast_ne]
      · exact PairSpace.apply_of_notMem _ hgm'
  isEmbedding_transition m :=
    (PairSpace.equivElementary (p := discreteFinsuppPair (m + 1))
      (e := discreteFinsuppIdent (m + 1))).symm.toHomeomorph.isEmbedding.comp
      ((isEmbedding_padElemZeroCLM m).comp
        (PairSpace.equivElementary (p := discreteFinsuppPair m)
          (e := discreteFinsuppIdent m)).toHomeomorph.isEmbedding)
  isClosed_range_transition m := by
    let e₁ := (PairSpace.equivElementary (p := discreteFinsuppPair m)
      (e := discreteFinsuppIdent m)).toHomeomorph
    let e₂ := (PairSpace.equivElementary (p := discreteFinsuppPair (m + 1))
      (e := discreteFinsuppIdent (m + 1))).symm.toHomeomorph
    have hr : Set.range (fun x ↦ e₂ (padElemZeroCLM m (e₁ x))) =
        e₂ '' Set.range (padElemZeroCLM m) := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨padElemZeroCLM m (e₁ x), ⟨e₁ x, rfl⟩, hx⟩, ?_⟩
      rintro ⟨_, ⟨u, rfl⟩, hy⟩
      exact ⟨⟨u⟩, hy⟩
    change IsClosed (Set.range (fun x ↦ e₂ (padElemZeroCLM m (e₁ x))))
    rw [hr]
    exact e₂.isClosed_image.mpr (isClosed_range_padElemZeroCLM m)

/-- The tower `discreteFinsuppTower` is strictly increasing: at every stage `m`, there is a
Schwartz–Bruhat function in step `m + 1` not belonging to step `m`. -/
theorem discreteFinsuppTower_strictlyIncreasing (m : ℕ) :
    ∃ f : discreteFinsuppTower.Step (m + 1),
      discreteFinsuppTower.stepIncl (m + 1) f ∉
        Set.range (discreteFinsuppTower.stepIncl m) := by
  let δ : Fin (m + 2) → ℤ := Pi.single (Fin.last (m + 1)) 1
  let f : discreteFinsuppTower.Step (m + 1) :=
    ⟨ElementarySchwartz.basisElem (a := 0) (b := 0) (c := m + 2) (F := PUnit) 0 0 δ PUnit.unit⟩
  refine ⟨f, ?_⟩
  rintro ⟨φ, hφ⟩
  let g : DiscreteIntSum := ⟨Finsupp.single (m + 1) (1 : ℤ)⟩
  have hval := congrFun (congrArg Subtype.val hφ) g
  have hnot : g ∉ (discreteFinsuppTower.pair m).openSubgroup := by
    intro hmem
    have h0 := hmem (m + 1) le_rfl
    simp [g] at h0
  have hmem : g ∈ (discreteFinsuppTower.pair (m + 1)).openSubgroup := by
    intro k hk
    exact Finsupp.single_eq_of_ne (show k ≠ m + 1 by omega)
  have hleft : (discreteFinsuppTower.stepIncl m φ : DiscreteIntSum → ℂ) g = 0 :=
    PairSpace.apply_of_notMem φ hnot
  have hright : (discreteFinsuppTower.stepIncl (m + 1) f : DiscreteIntSum → ℂ) g = 1 := by
    rw [ExhaustingTower.stepIncl_apply, PairSpace.apply_of_mem f hmem]
    have hδ : (fun i : Fin (m + 2) ↦ g.toFinsupp (i : ℕ)) = δ := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [g, δ]
      · dsimp only [g, δ]
        rw [Fin.val_castSucc, Finsupp.single_eq_of_ne (show (j : ℕ) ≠ m + 1 by omega),
          Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
    change ElementarySchwartz.basisElem (a := 0) (b := 0) (c := m + 2) (F := PUnit) 0 0 δ PUnit.unit
      (0, 0, fun i : Fin (m + 2) ↦ g.toFinsupp (i : ℕ), PUnit.unit) = 1
    rw [hδ, ElementarySchwartz.basisElem_apply_self, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply, mul_one, SchwartzMap.hermitePiSchwartz_apply]
    simp
  exact zero_ne_one (hleft.symm.trans (hval.trans hright))

/-- Complete non-vacuity and topological exactness witness on the strictly increasing infinite-rank
LCA group `DiscreteIntSum ≃ ⨁_{k ≥ 0} ℤ`: `discreteFinsuppTower.Space` is a nontrivial Hausdorff
Montel bornological barrelled strict LF-space with strictly growing nuclear Fréchet steps and
topologically exact Vogt–Palamodov resolution `(D.1.5.5)`. -/
theorem discreteFinsuppTower_properties :
    Nontrivial discreteFinsuppTower.Space ∧
      @T2Space discreteFinsuppTower.Space discreteFinsuppTower.lfTopology ∧
      @BornologicalSpace ℂ discreteFinsuppTower.Space _ _ _ discreteFinsuppTower.lfTopology ∧
      @BarrelledSpace ℂ discreteFinsuppTower.Space _ _ _ discreteFinsuppTower.lfTopology ∧
      (∀ m, ∃ f : discreteFinsuppTower.Step (m + 1),
        discreteFinsuppTower.stepIncl (m + 1) f ∉
          Set.range (discreteFinsuppTower.stepIncl m)) ∧
      (@Topology.IsEmbedding (DirectSum ℕ discreteFinsuppTower.Step)
          (DirectSum ℕ discreteFinsuppTower.Step)
          (directSumTopology discreteFinsuppTower.Step)
          (directSumTopology discreteFinsuppTower.Step)
          (inductiveShiftMap discreteFinsuppTower.transition) ∧
        @IsClosed (DirectSum ℕ discreteFinsuppTower.Step)
          (directSumTopology discreteFinsuppTower.Step)
          (Set.range (inductiveShiftMap discreteFinsuppTower.transition)) ∧
        LinearMap.range (inductiveShiftMap discreteFinsuppTower.transition) =
          LinearMap.ker (inductiveQuotientMap discreteFinsuppTower.stepIncl) ∧
        @IsOpenQuotientMap (DirectSum ℕ discreteFinsuppTower.Step) discreteFinsuppTower.Space
          (directSumTopology discreteFinsuppTower.Step) discreteFinsuppTower.lfTopology
          (inductiveQuotientMap discreteFinsuppTower.stepIncl)) :=
  ⟨discreteFinsuppTower.nontrivial, discreteFinsuppTower.t2Space,
    discreteFinsuppTower.bornologicalSpace, discreteFinsuppTower.barrelledSpace,
    discreteFinsuppTower_strictlyIncreasing, discreteFinsuppTower.topologicallyExact_resolution⟩

end DiscreteFinsuppTower

end ConcreteExamples

end SchwartzBruhat
