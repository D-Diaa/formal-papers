module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.ElementaryStructure
public import Mathlib.Topology.Algebra.OpenSubgroup

import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Structural Pairs and Countable Exhaustions for Locally Compact Abelian Groups

This module defines structural pairs `(K, Γ)` on a Hausdorff locally compact abelian group `G`:
a compact subgroup `K ≤ Γ` inside a compactly generated open subgroup `Γ ≤ G` together with a
topological isomorphism from `Γ ⧸ K` onto a canonical model `ElementaryAbelianGroup sig`.

We establish:

1. **Order and directedness**: ordering `(K₁, Γ₁) ≤ (K₂, Γ₂)` by `Γ₁ ≤ Γ₂` and `K₂ ≤ K₁`,
   existence of an initial structural pair (`Nonempty` / `Inhabited`), and directedness
   (`IsDirected (StructuralPair G) (· ≤ ·)`).
2. **Countable cofinal exhaustion**: under `[SecondCountableTopology G]`, a monotone sequence
   `P : ℕ → StructuralPair G` exhausting `G`, cofinal in `(StructuralPair G, ≤)`, and eventually
   absorbing every compact subset `S ⊆ G` inside `(P n).Γ`.
3. **Concrete nontrivial witness**: an explicit structural pair on `Multiplicative ℝ`.

## Main declarations

- `SchwartzBruhat.IsStructuralPair`: predicate characterizing a structural pair `(K, Γ)` with
  compact `K ≤ Γ`, compactly generated open `Γ`, and elementary abelian Lie quotient `Γ ⧸ K`.
- `SchwartzBruhat.StructuralPair`: bundled structural pair `(sig, pair)` with `Preorder`, `@[simp]`
  order characterization `StructuralPair.le_iff`, `Nonempty`, `Inhabited`, and `IsDirected`.
- `SchwartzBruhat.StructuralPair.exists_compactExhaustion_seq`: countable cofinal monotone
  sequence of structural pairs under `[SecondCountableTopology G]`.
- `SchwartzBruhat.StructuralPair.multiplicativeReal`: explicit witness on `Multiplicative ℝ`.

## Source correspondence

- Section D.1.9 (countable directed system of structural pairs `(k_n, Γ_n)` in the proof of
  Proposition D.1.9.2).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace SchwartzBruhat

/-! ### Part 1: Compactly generated open subgroups and elementary Lie quotients -/

section Helpers

/-- Predicate asserting that `K` is a compact subgroup contained in an open subgroup `Γ` which is
compactly generated, and that `Γ ⧸ K.subgroupOf Γ.toSubgroup` is topologically isomorphic to
`Multiplicative (ElementaryAbelianGroup sig)`. -/
def IsStructuralPair {G : Type*} [CommGroup G] [TopologicalSpace G]
    (K : Subgroup G) (Γ : OpenSubgroup G) (sig : ElementaryLieSignature) : Prop :=
  IsCompact (K : Set G) ∧
  K ≤ Γ.toSubgroup ∧
  (∃ S : Set Γ, IsCompact S ∧ Subgroup.closure S = ⊤) ∧
  Nonempty ((Γ ⧸ K.subgroupOf Γ.toSubgroup) ≃ₜ* Multiplicative (ElementaryAbelianGroup sig))

/-- Definitional unfolding of `IsStructuralPair`. -/
theorem isStructuralPair_def {G : Type*} [CommGroup G] [TopologicalSpace G]
    (K : Subgroup G) (Γ : OpenSubgroup G) (sig : ElementaryLieSignature) :
    IsStructuralPair K Γ sig =
      (IsCompact (K : Set G) ∧
        K ≤ Γ.toSubgroup ∧
        (∃ S : Set Γ, IsCompact S ∧ Subgroup.closure S = ⊤) ∧
        Nonempty
          ((Γ ⧸ K.subgroupOf Γ.toSubgroup) ≃ₜ* Multiplicative (ElementaryAbelianGroup sig))) :=
  rfl

/-- Characterization of `IsStructuralPair`. -/
@[simp, grind =]
theorem isStructuralPair_iff {G : Type*} [CommGroup G] [TopologicalSpace G]
    (K : Subgroup G) (Γ : OpenSubgroup G) (sig : ElementaryLieSignature) :
    IsStructuralPair K Γ sig ↔
      IsCompact (K : Set G) ∧
      K ≤ Γ.toSubgroup ∧
      (∃ S : Set Γ, IsCompact S ∧ Subgroup.closure S = ⊤) ∧
      Nonempty ((Γ ⧸ K.subgroupOf Γ.toSubgroup) ≃ₜ* Multiplicative (ElementaryAbelianGroup sig)) :=
  Iff.rfl

private lemma exists_compact_generated_openSubgroup_of_compact {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] (C : Set G)
    (hC : IsCompact C) :
    ∃ (Γ : OpenSubgroup G) (S : Set Γ), C ⊆ Γ ∧ IsCompact S ∧ Subgroup.closure S = ⊤ := by
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let K₀ : Set G := C ∪ V
  have hK₀ : IsCompact K₀ := hC.union hV_comp
  let Γ : OpenSubgroup G :=
    ⟨Subgroup.closure K₀, (Subgroup.closure K₀).isOpen_of_mem_nhds
      (Filter.mem_of_superset hV_nhds (subset_union_right.trans Subgroup.subset_closure))⟩
  let S : Set Γ := Subtype.val ⁻¹' K₀
  have hS_comp : IsCompact S := by
    have himg : Subtype.val '' S = K₀ := by
      ext g
      simp only [S, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hg⟩ ↦ hg, fun hg ↦ ⟨Subgroup.subset_closure hg, hg⟩⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hK₀)
  have hS_gen : Subgroup.closure S = ⊤ := by
    refine eq_top_iff.mpr fun ⟨g, hg⟩ _ ↦ ?_
    have hcl : ∀ x, x ∈ Subgroup.closure K₀ → ∀ hx : x ∈ Γ, (⟨x, hx⟩ : Γ) ∈ Subgroup.closure S := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy => intro hyΓ; exact Subgroup.subset_closure hy
      | one => intro _; exact Subgroup.one_mem _
      | mul y z hy hz ihy ihz =>
        intro hyzΓ
        exact Subgroup.mul_mem _ (ihy hy) (ihz hz)
      | inv y hy ihy =>
        intro hyiΓ
        exact Subgroup.inv_mem _ (ihy hy)
    exact hcl g hg hg
  exact ⟨Γ, S, subset_union_left.trans Subgroup.subset_closure, hS_comp, hS_gen⟩

private lemma compact_generated_openSubgroup_sup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Γ₁ Γ₂ : OpenSubgroup G}
    (h₁ : ∃ S₁ : Set Γ₁, IsCompact S₁ ∧ Subgroup.closure S₁ = ⊤)
    (h₂ : ∃ S₂ : Set Γ₂, IsCompact S₂ ∧ Subgroup.closure S₂ = ⊤) :
    ∃ S : Set (Γ₁ ⊔ Γ₂ : OpenSubgroup G), IsCompact S ∧ Subgroup.closure S = ⊤ := by
  obtain ⟨S₁, hS₁_comp, hS₁_gen⟩ := h₁
  obtain ⟨S₂, hS₂_comp, hS₂_gen⟩ := h₂
  let Γ : OpenSubgroup G := Γ₁ ⊔ Γ₂
  let ι₁ : Γ₁ →* Γ := Subgroup.inclusion (le_sup_left : Γ₁ ≤ Γ)
  let ι₂ : Γ₂ →* Γ := Subgroup.inclusion (le_sup_right : Γ₂ ≤ Γ)
  have hι₁_cont : Continuous ι₁ := continuous_subtype_val.subtype_mk _
  have hι₂_cont : Continuous ι₂ := continuous_subtype_val.subtype_mk _
  let S : Set Γ := ι₁ '' S₁ ∪ ι₂ '' S₂
  refine ⟨S, (hS₁_comp.image hι₁_cont).union (hS₂_comp.image hι₂_cont), eq_top_iff.mpr ?_⟩
  rintro ⟨g, hg⟩ _
  have himg₁ : ∀ x : Γ₁, x ∈ Subgroup.closure S₁ → ι₁ x ∈ Subgroup.closure S := fun x hx ↦ by
    induction hx using Subgroup.closure_induction with
    | mem z hz => exact Subgroup.subset_closure (Or.inl ⟨z, hz, rfl⟩)
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha => rw [map_inv]; exact Subgroup.inv_mem _ iha
  have himg₂ : ∀ x : Γ₂, x ∈ Subgroup.closure S₂ → ι₂ x ∈ Subgroup.closure S := fun x hx ↦ by
    induction hx using Subgroup.closure_induction with
    | mem z hz => exact Subgroup.subset_closure (Or.inr ⟨z, hz, rfl⟩)
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha => rw [map_inv]; exact Subgroup.inv_mem _ iha
  have hcl : ∀ x, x ∈ Subgroup.closure ((Γ₁ : Set G) ∪ (Γ₂ : Set G)) →
      ∀ hx : x ∈ Γ, (⟨x, hx⟩ : Γ) ∈ Subgroup.closure S := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      intro hyΓ
      rcases hy with hy₁ | hy₂
      · exact himg₁ ⟨y, hy₁⟩ (hS₁_gen ▸ Subgroup.mem_top _)
      · exact himg₂ ⟨y, hy₂⟩ (hS₂_gen ▸ Subgroup.mem_top _)
    | one => intro _; exact Subgroup.one_mem _
    | mul y z hy hz ihy ihz =>
      intro _
      have hyΓ : y ∈ Γ := by
        change y ∈ (Γ.toSubgroup : Subgroup G)
        rw [OpenSubgroup.toSubgroup_sup, Subgroup.sup_eq_closure]
        exact hy
      have hzΓ : z ∈ Γ := by
        change z ∈ (Γ.toSubgroup : Subgroup G)
        rw [OpenSubgroup.toSubgroup_sup, Subgroup.sup_eq_closure]
        exact hz
      exact Subgroup.mul_mem _ (ihy hyΓ) (ihz hzΓ)
    | inv y hy ihy =>
      intro _
      have hyΓ : y ∈ Γ := by
        change y ∈ (Γ.toSubgroup : Subgroup G)
        rw [OpenSubgroup.toSubgroup_sup, Subgroup.sup_eq_closure]
        exact hy
      exact Subgroup.inv_mem _ (ihy hyΓ)
  have hg_cl : g ∈ Subgroup.closure ((Γ₁ : Set G) ∪ (Γ₂ : Set G)) := by
    change g ∈ Subgroup.closure ((Γ₁.toSubgroup : Set G) ∪ (Γ₂.toSubgroup : Set G))
    rw [← Subgroup.sup_eq_closure, ← OpenSubgroup.toSubgroup_sup Γ₁ Γ₂]
    exact hg
  exact hcl g hg_cl hg

private lemma exists_structuralPair_above_in_openSubgroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (Γ : OpenSubgroup G) (hfg : ∃ S : Set Γ, IsCompact S ∧ Subgroup.closure S = ⊤)
    {U : Set Γ} (hU : U ∈ 𝓝 (1 : Γ)) :
    ∃ (K : Subgroup G) (sig : ElementaryLieSignature),
      IsStructuralPair K Γ sig ∧ (K : Set G) ⊆ Subtype.val '' U := by
  have : T2Space Γ := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨K₀, sig, hK₀_comp, hK₀_sub, ⟨e⟩⟩ :=
    exists_compact_ker_continuousMulEquiv_elementaryAbelianGroup hfg hU
  let K : Subgroup G := K₀.map Γ.toSubgroup.subtype
  have hK_comp : IsCompact (K : Set G) := by
    change IsCompact (Subtype.val '' (K₀ : Set Γ))
    exact hK₀_comp.image continuous_subtype_val
  have hK_le : K ≤ Γ.toSubgroup := Subgroup.map_subtype_le K₀
  have hK_of : K.subgroupOf Γ.toSubgroup = K₀ := by
    ext x
    simp only [K, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let e_eq : (Γ ⧸ K.subgroupOf Γ.toSubgroup) ≃ₜ* (Γ ⧸ K₀) :=
    Subgroup.quotientContinuousMulEquivOfEq hK_of
  refine ⟨K, sig, ⟨hK_comp, hK_le, hfg, ⟨e_eq.trans e⟩⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hK₀_sub hx, rfl⟩

private lemma exists_nss_nhds_one_of_elementaryQuot {G : Type*} [CommGroup G]
    [TopologicalSpace G]
    {K : Subgroup G} {Γ : OpenSubgroup G} {sig : ElementaryLieSignature}
    (e : (Γ ⧸ K.subgroupOf Γ.toSubgroup) ≃ₜ* Multiplicative (ElementaryAbelianGroup sig)) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U ⊆ (Γ : Set G) ∧
      ∀ H : Subgroup G, (H : Set G) ⊆ U → H ≤ K := by
  obtain ⟨W₀, hW₀_open, h0W₀, hW₀_triv⟩ := exists_open_nhds_zero_trivial_subgroup sig
  let W : Set (Multiplicative (ElementaryAbelianGroup sig)) := Multiplicative.toAdd ⁻¹' W₀
  have hW_open : IsOpen W := hW₀_open.preimage continuous_toAdd
  have h1W : (1 : Multiplicative (ElementaryAbelianGroup sig)) ∈ W := by simpa [W] using h0W₀
  let q : Γ →* (Γ ⧸ K.subgroupOf Γ.toSubgroup) := QuotientGroup.mk' (K.subgroupOf Γ.toSubgroup)
  let U₀ : Set Γ := (e ∘ q) ⁻¹' W
  have hU₀_open : IsOpen U₀ := hW_open.preimage (e.continuous.comp QuotientGroup.continuous_mk)
  have h1U₀ : (1 : Γ) ∈ U₀ := by simp [U₀, q, h1W]
  let U : Set G := Subtype.val '' U₀
  have hU_open : IsOpen U := Γ.isOpen.isOpenMap_subtype_val U₀ hU₀_open
  have h1U : (1 : G) ∈ U := ⟨1, h1U₀, rfl⟩
  have hU_sub : U ⊆ (Γ : Set G) := Subtype.coe_image_subset (Γ : Set G) U₀
  refine ⟨U, hU_open, h1U, hU_sub, fun H hHU ↦ ?_⟩
  let H_in_Γ : Subgroup Γ := H.subgroupOf Γ.toSubgroup
  let H_quot : Subgroup (Multiplicative (ElementaryAbelianGroup sig)) :=
    H_in_Γ.map (e.toMulEquiv.toMonoidHom.comp q)
  let H_add : AddSubgroup (ElementaryAbelianGroup sig) := Subgroup.toAddSubgroup H_quot
  have hH_add_sub : (H_add : Set (ElementaryAbelianGroup sig)) ⊆ W₀ := by
    rintro a ⟨x, hxH, rfl⟩
    have hxU : (x : G) ∈ U := hHU hxH
    rcases hxU with ⟨x', hx', hxx'⟩
    have hxeq : x' = x := Subtype.ext hxx'
    subst hxeq
    exact hx'
  have hH_bot : H_add = ⊥ := hW₀_triv H_add hH_add_sub
  intro h hh
  have hhΓ : h ∈ Γ.toSubgroup := hU_sub (hHU hh)
  have hmem0 : Multiplicative.toAdd (e (q ⟨h, hhΓ⟩)) ∈ H_add := ⟨⟨h, hhΓ⟩, hh, rfl⟩
  rw [hH_bot, AddSubgroup.mem_bot] at hmem0
  have he1 : e (q ⟨h, hhΓ⟩) = 1 := toAdd_eq_zero.mp hmem0
  have hq1 : q ⟨h, hhΓ⟩ = 1 := e.injective (he1.trans (map_one e).symm)
  exact (QuotientGroup.eq_one_iff (⟨h, hhΓ⟩ : Γ)).mp hq1

end Helpers

/-! ### Part 2: `StructuralPair` structure, order, directedness, and exhaustion -/

/-- A *structural pair* on a Hausdorff locally compact abelian group `G` consists of a signature
`sig` together with a compact subgroup `K` contained in a compactly generated open subgroup `Γ`
satisfying `IsStructuralPair K Γ sig`. -/
structure StructuralPair (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- Elementary Lie signature of $\Gamma / K$. -/
  sig : ElementaryLieSignature
  /-- Pair `(K, Γ)` satisfying `IsStructuralPair K Γ sig`. -/
  pair : { p : Subgroup G × OpenSubgroup G // IsStructuralPair p.1 p.2 sig }

namespace StructuralPair

section OrderAndBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Construct a `StructuralPair G` from `(K, Γ, sig)` and a proof of `IsStructuralPair K Γ sig`.
-/
def mkOfSpec {K : Subgroup G} {Γ : OpenSubgroup G} {sig : ElementaryLieSignature}
    (h : IsStructuralPair K Γ sig) : StructuralPair G :=
  ⟨sig, ⟨(K, Γ), h⟩⟩

/-- Compact subgroup $K$ of a structural pair. -/
def K (p : StructuralPair G) : Subgroup G := p.pair.1.1

/-- Compactly generated open subgroup $\Gamma$ of a structural pair. -/
def Γ (p : StructuralPair G) : OpenSubgroup G := p.pair.1.2

@[simp, grind =]
theorem K_mkOfSpec {K : Subgroup G} {Γ : OpenSubgroup G} {sig : ElementaryLieSignature}
    (h : IsStructuralPair K Γ sig) :
    (mkOfSpec h).K = K := rfl

@[simp, grind =]
theorem Γ_mkOfSpec {K : Subgroup G} {Γ : OpenSubgroup G} {sig : ElementaryLieSignature}
    (h : IsStructuralPair K Γ sig) :
    (mkOfSpec h).Γ = Γ := rfl

@[simp, grind =]
theorem sig_mkOfSpec {K : Subgroup G} {Γ : OpenSubgroup G} {sig : ElementaryLieSignature}
    (h : IsStructuralPair K Γ sig) :
    (mkOfSpec h).sig = sig := rfl

/-- Compactness of `(p.K : Set G)` extracted from `p.pair.2`. -/
theorem isCompact_K (p : StructuralPair G) : IsCompact (p.K : Set G) := p.pair.2.1

/-- Inclusion `p.K ≤ p.Γ.toSubgroup` extracted from `p.pair.2`. -/
theorem K_le_Γ (p : StructuralPair G) : p.K ≤ p.Γ.toSubgroup := p.pair.2.2.1

/-- Compact generation of `p.Γ` extracted from `p.pair.2`. -/
theorem compactlyGenerated_Γ (p : StructuralPair G) :
    ∃ S : Set p.Γ, IsCompact S ∧ Subgroup.closure S = ⊤ := p.pair.2.2.2.1

/-- Existence of the elementary Lie quotient isomorphism for `p`. -/
theorem nonempty_quotientMulEquiv (p : StructuralPair G) :
    Nonempty ((p.Γ ⧸ p.K.subgroupOf p.Γ.toSubgroup) ≃ₜ*
      Multiplicative (ElementaryAbelianGroup p.sig)) := p.pair.2.2.2.2

/-- Noncomputable quotient topological isomorphism
`p.Γ ⧸ p.K ≃ₜ* Multiplicative (ElementaryAbelianGroup p.sig)`. -/
def quotientMulEquiv (p : StructuralPair G) :
    (p.Γ ⧸ p.K.subgroupOf p.Γ.toSubgroup) ≃ₜ* Multiplicative (ElementaryAbelianGroup p.sig) :=
  Classical.choice p.nonempty_quotientMulEquiv

/-- Surjective open continuous homomorphism `p.Γ →ₜ* Multiplicative (ElementaryAbelianGroup p.sig)`
with kernel `p.K.subgroupOf p.Γ.toSubgroup`. -/
def quotientHom (p : StructuralPair G) :
    p.Γ →ₜ* Multiplicative (ElementaryAbelianGroup p.sig) where
  toFun a := p.quotientMulEquiv (QuotientGroup.mk' (p.K.subgroupOf p.Γ.toSubgroup) a)
  map_one' := by simp
  map_mul' a b := by simp
  continuous_toFun := p.quotientMulEquiv.continuous.comp QuotientGroup.continuous_mk

@[simp, grind =]
theorem quotientHom_apply (p : StructuralPair G) (a : p.Γ) :
    p.quotientHom a = p.quotientMulEquiv (a : p.Γ ⧸ p.K.subgroupOf p.Γ.toSubgroup) := rfl

/-- The quotient homomorphism `p.quotientHom` is surjective. -/
theorem surjective_quotientHom (p : StructuralPair G) : Function.Surjective p.quotientHom :=
  p.quotientMulEquiv.surjective.comp (QuotientGroup.mk'_surjective _)

/-- The quotient homomorphism `p.quotientHom` is an open map. -/
theorem isOpenMap_quotientHom [IsTopologicalGroup G] (p : StructuralPair G) :
    IsOpenMap p.quotientHom :=
  p.quotientMulEquiv.toHomeomorph.isOpenMap.comp fun _ hU ↦ QuotientGroup.isOpenMap_coe _ hU

/-- The kernel of `p.quotientHom` equals `p.K.subgroupOf p.Γ.toSubgroup`. -/
@[simp, grind =]
theorem ker_quotientHom (p : StructuralPair G) :
    (p.quotientHom : p.Γ →* Multiplicative (ElementaryAbelianGroup p.sig)).ker =
      p.K.subgroupOf p.Γ.toSubgroup := by
  ext ⟨a, ha⟩
  change p.quotientMulEquiv (QuotientGroup.mk ⟨a, ha⟩) = 1 ↔
    ⟨a, ha⟩ ∈ p.K.subgroupOf p.Γ.toSubgroup
  rw [map_eq_one_iff p.quotientMulEquiv p.quotientMulEquiv.injective]
  exact QuotientGroup.eq_one_iff (⟨a, ha⟩ : p.Γ)

/-- Order on `StructuralPair G`: `(K₁, Γ₁) ≤ (K₂, Γ₂)` iff `Γ₁ ≤ Γ₂` and `K₂ ≤ K₁`. -/
instance instLE : LE (StructuralPair G) where
  le p₁ p₂ := p₁.Γ ≤ p₂.Γ ∧ p₂.K ≤ p₁.K

/-- Characterization of `≤` on `StructuralPair G`. -/
@[simp, grind =]
theorem le_iff {p₁ p₂ : StructuralPair G} :
    p₁ ≤ p₂ ↔ p₁.Γ ≤ p₂.Γ ∧ p₂.K ≤ p₁.K := Iff.rfl

/-- Preorder on `StructuralPair G` induced by `Γ₁ ≤ Γ₂` and `K₂ ≤ K₁`. -/
instance instPreorder : Preorder (StructuralPair G) where
  le := (· ≤ ·)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

end OrderAndBasic

section DirectedAndExhaustion

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Every Hausdorff locally compact abelian group admits a structural pair (`Nonempty`). -/
instance instNonempty : Nonempty (StructuralPair G) := by
  obtain ⟨Γ, S, _, hS_comp, hS_gen⟩ :=
    exists_compact_generated_openSubgroup_of_compact (∅ : Set G) isCompact_empty
  obtain ⟨K, sig, hspec, _⟩ :=
    exists_structuralPair_above_in_openSubgroup Γ ⟨S, hS_comp, hS_gen⟩ Filter.univ_mem
  exact ⟨mkOfSpec hspec⟩

/-- Canonical arbitrary initial structural pair on `G`. -/
noncomputable instance instInhabited : Inhabited (StructuralPair G) :=
  ⟨Classical.arbitrary (StructuralPair G)⟩

/-- For any compact `C ⊆ G` and any identity neighborhood `U ∈ 𝓝 (1 : G)`, there exists a
structural pair `p` with `C ⊆ p.Γ` and `(p.K : Set G) ⊆ U`. -/
theorem exists_above_compact_and_subset_nhds_one (C : Set G) (hC : IsCompact C)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ p : StructuralPair G, C ⊆ p.Γ ∧ (p.K : Set G) ⊆ U := by
  obtain ⟨Γ, S, hCΓ, hS_comp, hS_gen⟩ := exists_compact_generated_openSubgroup_of_compact C hC
  have hUΓ : (Subtype.val ⁻¹' U : Set Γ) ∈ 𝓝 (1 : Γ) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨K, sig, hspec, hKU⟩ :=
    exists_structuralPair_above_in_openSubgroup Γ ⟨S, hS_comp, hS_gen⟩ hUΓ
  refine ⟨mkOfSpec hspec, hCΓ, fun x hx ↦ ?_⟩
  rcases hKU hx with ⟨y, hy, rfl⟩
  exact hy

/-- Any two structural pairs `p₁, p₂` admit a common upper bound `p` covering an additional
compact set `C` and shrinking `p.K` inside a given `1`-neighborhood `U`. -/
theorem exists_upper_bound_with_compact_and_nhds_one (p₁ p₂ : StructuralPair G)
    (C : Set G) (hC : IsCompact C) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ p : StructuralPair G, p₁ ≤ p ∧ p₂ ≤ p ∧ C ⊆ p.Γ ∧ (p.K : Set G) ⊆ U := by
  obtain ⟨W₁, hW₁_open, h1W₁, -, hW₁_nss⟩ :=
    exists_nss_nhds_one_of_elementaryQuot p₁.quotientMulEquiv
  obtain ⟨W₂, hW₂_open, h1W₂, -, hW₂_nss⟩ :=
    exists_nss_nhds_one_of_elementaryQuot p₂.quotientMulEquiv
  obtain ⟨ΓC, SC, hCΓ, hSC_comp, hSC_gen⟩ := exists_compact_generated_openSubgroup_of_compact C hC
  let Γ : OpenSubgroup G := (p₁.Γ ⊔ p₂.Γ) ⊔ ΓC
  have hΓ_fg : ∃ S : Set Γ, IsCompact S ∧ Subgroup.closure S = ⊤ :=
    compact_generated_openSubgroup_sup
      (compact_generated_openSubgroup_sup p₁.compactlyGenerated_Γ p₂.compactlyGenerated_Γ)
      ⟨SC, hSC_comp, hSC_gen⟩
  let V : Set G := (U ∩ W₁) ∩ W₂
  have hV_nhds : V ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (Filter.inter_mem hU (hW₁_open.mem_nhds h1W₁)) (hW₂_open.mem_nhds h1W₂)
  have hVΓ : (Subtype.val ⁻¹' V : Set Γ) ∈ 𝓝 (1 : Γ) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV_nhds
  obtain ⟨K, sig, hspec, hKV⟩ := exists_structuralPair_above_in_openSubgroup Γ hΓ_fg hVΓ
  have hKV_sub : (K : Set G) ⊆ V := fun x hx ↦ by
    rcases hKV hx with ⟨y, hy, rfl⟩; exact hy
  refine ⟨mkOfSpec hspec,
    ⟨le_sup_left.trans le_sup_left,
      hW₁_nss K (hKV_sub.trans (Set.inter_subset_left.trans Set.inter_subset_right))⟩,
    ⟨le_sup_right.trans le_sup_left, hW₂_nss K (hKV_sub.trans Set.inter_subset_right)⟩,
    hCΓ.trans (OpenSubgroup.toSubgroup_le.mpr le_sup_right),
    hKV_sub.trans (Set.inter_subset_left.trans Set.inter_subset_left)⟩

/-- `StructuralPair G` is directed upward (`p₁ ≤ p` and `p₂ ≤ p`). -/
instance instIsDirected : IsDirected (StructuralPair G) (· ≤ ·) :=
  ⟨fun p₁ p₂ ↦ by
    obtain ⟨p, hp₁, hp₂, -, -⟩ :=
      exists_upper_bound_with_compact_and_nhds_one p₁ p₂ ∅ isCompact_empty Filter.univ_mem
    exact ⟨p, hp₁, hp₂⟩⟩

/-- **Countable cofinal exhaustion of structural pairs**: when `G` is second-countable, there exists
a monotone sequence `P : ℕ → StructuralPair G` whose open subgroups cover every compact subset
of `G` (and every point of `G`) and which is cofinal in `(StructuralPair G, ≤)`. -/
theorem exists_compactExhaustion_seq [SecondCountableTopology G] :
    ∃ P : ℕ → StructuralPair G,
      Monotone P ∧
      (∀ g : G, ∃ n, g ∈ (P n).Γ) ∧
      (∀ p : StructuralPair G, ∃ n, p ≤ P n) ∧
      (∀ S : Set G, IsCompact S → ∃ n, S ⊆ (P n).Γ) := by
  have : SigmaCompactSpace G := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C : CompactExhaustion G := CompactExhaustion.choice G
  obtain ⟨U, hU_open, hU_anti⟩ := (nhds_basis_opens (1 : G)).exists_antitone_subbasis
  let p₀ : StructuralPair G := Classical.arbitrary (StructuralPair G)
  have hstep : ∀ (p : StructuralPair G) (n : ℕ),
      ∃ p' : StructuralPair G, p ≤ p' ∧ C n ⊆ p'.Γ ∧ (p'.K : Set G) ⊆ U n := fun p n ↦ by
    obtain ⟨p', hp', _, hCn, hUn⟩ :=
      exists_upper_bound_with_compact_and_nhds_one p p (C n) (C.isCompact n)
        ((hU_open n).2.mem_nhds (hU_open n).1)
    exact ⟨p', hp', hCn, hUn⟩
  let next : ℕ → StructuralPair G → StructuralPair G := fun n p ↦ (hstep p n).choose
  let P : ℕ → StructuralPair G := fun n ↦ Nat.recOn n p₀ next
  have hP_succ :
      ∀ n : ℕ, P n ≤ P (n + 1) ∧ C n ⊆ (P (n + 1)).Γ ∧ ((P (n + 1)).K : Set G) ⊆ U n :=
    fun n ↦ (hstep (P n) n).choose_spec
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ (hP_succ n).1
  have hC_sub : ∀ n : ℕ, C n ⊆ (P (n + 1)).Γ := fun n ↦ (hP_succ n).2.1
  have hK_sub : ∀ n : ℕ, ((P (n + 1)).K : Set G) ⊆ U n := fun n ↦ (hP_succ n).2.2
  have hS_cov : ∀ S : Set G, IsCompact S → ∃ n, S ⊆ (P n).Γ := fun S hS ↦ by
    obtain ⟨m, hm⟩ := C.exists_superset_of_isCompact hS
    exact ⟨m + 1, hm.trans (hC_sub m)⟩
  have hg_cov : ∀ g : G, ∃ n, g ∈ (P n).Γ := fun g ↦ by
    obtain ⟨n, hn⟩ := C.exists_mem g
    exact ⟨n + 1, hC_sub n hn⟩
  have hcofinal : ∀ p : StructuralPair G, ∃ n, p ≤ P n := fun p ↦ by
    obtain ⟨W, hW_open, h1W, -, hW_nss⟩ :=
      exists_nss_nhds_one_of_elementaryQuot p.quotientMulEquiv
    obtain ⟨m, hmW⟩ := hU_anti.mem_iff.mp (hW_open.mem_nhds h1W)
    obtain ⟨S, hS_comp, hS_gen⟩ := p.compactlyGenerated_Γ
    have hS_compG : IsCompact (Subtype.val '' S) := hS_comp.image continuous_subtype_val
    obtain ⟨k, hkS⟩ := hS_cov (Subtype.val '' S) hS_compG
    let n : ℕ := max (m + 1) k
    have hΓ_le : p.Γ ≤ (P n).Γ := by
      intro g hg
      have hgen : ∀ x : p.Γ, x ∈ Subgroup.closure S → (x : G) ∈ (P n).Γ := by
        intro x hx
        induction hx using Subgroup.closure_induction with
        | mem y hy => exact (hP_mono (le_max_right (m + 1) k)).1 (hkS ⟨y, hy, rfl⟩)
        | one => exact (P n).Γ.one_mem
        | mul y z _ _ ihy ihz => exact (P n).Γ.mul_mem ihy ihz
        | inv y _ ihy => exact (P n).Γ.inv_mem ihy
      exact hgen ⟨g, hg⟩ (hS_gen ▸ Subgroup.mem_top _)
    have hK_le : (P n).K ≤ p.K := by
      have hm_le : m + 1 ≤ n := le_max_left (m + 1) k
      have hKn_le : ((P n).K : Set G) ⊆ ((P (m + 1)).K : Set G) := (hP_mono hm_le).2
      exact hW_nss (P n).K (hKn_le.trans ((hK_sub m).trans hmW))
    exact ⟨n, hΓ_le, hK_le⟩
  exact ⟨P, hP_mono, hg_cov, hcofinal, hS_cov⟩

end DirectedAndExhaustion

/-! ### Part 3: Concrete nontrivial structural pair witness on `Multiplicative ℝ` -/

section ConcreteWitness

/-- Verification that `(⊥, ⊤)` with signature `.euclidean 1` is a structural pair on
`Multiplicative ℝ`. -/
theorem multiplicativeReal_isStructuralPair :
    IsStructuralPair (⊥ : Subgroup (Multiplicative ℝ)) (⊤ : OpenSubgroup (Multiplicative ℝ))
      (.euclidean 1) := by
  refine ⟨by simp, bot_le, ?_, ?_⟩
  · obtain ⟨K₀, hK₀_comp, hK₀_gen⟩ := exists_compact_closure_eq_top (.euclidean 1)
    let φ : ElementaryAbelianGroup (.euclidean 1) ≃ₜ+ ℝ :=
      { toFun a := a.1 (0 : Fin 1)
        invFun r := ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r), 0, 0)
        left_inv a := by
          ext i
          · change _ = a.1 i
            simp [Fin.eq_zero i]
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · exact Fin.elim0 i
        right_inv r := by simp
        map_add' _ _ := rfl
        continuous_toFun :=
          (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
        continuous_invFun :=
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.continuous.comp
            (continuous_pi fun _ ↦ continuous_id)).prodMk
            (continuous_const.prodMk continuous_const) }
    let eR : Multiplicative (ElementaryAbelianGroup (.euclidean 1)) ≃ₜ*
        (⊤ : OpenSubgroup (Multiplicative ℝ)) :=
      { toFun a := ⟨Multiplicative.ofAdd (φ (Multiplicative.toAdd a)), trivial⟩
        invFun g := Multiplicative.ofAdd (φ.symm (Multiplicative.toAdd (g : Multiplicative ℝ)))
        left_inv a := by simp
        right_inv g := by ext; simp
        map_mul' a b := by
          ext
          change Multiplicative.ofAdd (φ (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
            Multiplicative.ofAdd (φ (Multiplicative.toAdd a)) *
              Multiplicative.ofAdd (φ (Multiplicative.toAdd b))
          rw [map_add, ofAdd_add]
        continuous_toFun :=
          (continuous_ofAdd.comp (φ.continuous.comp continuous_toAdd)).subtype_mk _
        continuous_invFun := continuous_ofAdd.comp
          (φ.symm.continuous.comp (continuous_toAdd.comp continuous_subtype_val)) }
    let K_mult : Set (Multiplicative (ElementaryAbelianGroup (.euclidean 1))) :=
      Multiplicative.ofAdd '' K₀
    have hK_mult_comp : IsCompact K_mult := hK₀_comp.image continuous_ofAdd
    refine ⟨eR '' K_mult, hK_mult_comp.image eR.continuous, eq_top_iff.mpr ?_⟩
    rintro g -
    have ha : Multiplicative.toAdd (eR.symm g) ∈ AddSubgroup.closure K₀ :=
      hK₀_gen ▸ AddSubgroup.mem_top _
    have hmem : ∀ a ∈ AddSubgroup.closure K₀,
        eR (Multiplicative.ofAdd a) ∈ Subgroup.closure (eR '' K_mult) := fun a ha ↦ by
      induction ha using AddSubgroup.closure_induction with
      | mem x hx => exact Subgroup.subset_closure ⟨Multiplicative.ofAdd x, ⟨x, hx, rfl⟩, rfl⟩
      | zero =>
        change eR 1 ∈ _
        rw [map_one]; exact Subgroup.one_mem _
      | add x y _ _ ihx ihy =>
        change eR (Multiplicative.ofAdd x * Multiplicative.ofAdd y) ∈ _
        rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
      | neg x _ ihx =>
        change eR (Multiplicative.ofAdd x)⁻¹ ∈ _
        rw [map_inv]; exact Subgroup.inv_mem _ ihx
    simpa using hmem (Multiplicative.toAdd (eR.symm g)) ha
  · let liftHom : (⊤ : OpenSubgroup (Multiplicative ℝ)) →* Multiplicative ℝ :=
      (⊤ : OpenSubgroup (Multiplicative ℝ)).toSubgroup.subtype
    let eq1 : ((⊤ : OpenSubgroup (Multiplicative ℝ)) ⧸
        (⊥ : Subgroup (Multiplicative ℝ)).subgroupOf
          (⊤ : OpenSubgroup (Multiplicative ℝ)).toSubgroup) ≃ₜ*
        Multiplicative ℝ :=
      { toFun := QuotientGroup.lift _ liftHom
          (fun g hg ↦ by
            have hg1 : (g : Multiplicative ℝ) = 1 := by simpa [Subgroup.mem_subgroupOf] using hg
            exact hg1)
        invFun x := QuotientGroup.mk ⟨x, trivial⟩
        left_inv q := by
          obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
          rfl
        right_inv x := rfl
        map_mul' q₁ q₂ := by
          obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
          obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
          rfl
        continuous_toFun :=
          (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_subtype_val
        continuous_invFun := QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _) }
    let eq2 : Multiplicative ℝ ≃ₜ* Multiplicative (ElementaryAbelianGroup (.euclidean 1)) :=
      { toFun x := Multiplicative.ofAdd
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ Multiplicative.toAdd x), 0, 0)
        invFun a := Multiplicative.ofAdd ((Multiplicative.toAdd a).1 (0 : Fin 1))
        left_inv x := by
          change Multiplicative.ofAdd (((EuclideanSpace.equiv (Fin 1) ℝ).symm
            (fun _ ↦ Multiplicative.toAdd x)) (0 : Fin 1)) = x
          simp
        right_inv a := by
          apply Multiplicative.toAdd.injective
          ext i
          · change ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ _)) i = _
            simp [Fin.eq_zero i]
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · exact Fin.elim0 i
        map_mul' x y := by
          apply Multiplicative.toAdd.injective
          ext i
          · change ((EuclideanSpace.equiv (Fin 1) ℝ).symm
              (fun _ ↦ Multiplicative.toAdd (x * y))) i =
              ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ Multiplicative.toAdd x)) i +
                ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ Multiplicative.toAdd y)) i
            simp [toAdd_mul]
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · exact Fin.elim0 i
        continuous_toFun := continuous_ofAdd.comp
          (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.continuous.comp
            (continuous_pi fun _ ↦ continuous_toAdd)).prodMk
            (continuous_const.prodMk continuous_const))
        continuous_invFun := continuous_ofAdd.comp
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
            (continuous_fst.comp continuous_toAdd)) }
    exact ⟨eq1.trans eq2⟩

/-- Explicit nontrivial structural pair on `Multiplicative ℝ` with `K = ⊥`, `Γ = ⊤`, and signature
`ElementaryLieSignature.euclidean 1`. -/
def multiplicativeReal : StructuralPair (Multiplicative ℝ) :=
  mkOfSpec multiplicativeReal_isStructuralPair

@[simp]
theorem multiplicativeReal_K :
    multiplicativeReal.K = (⊥ : Subgroup (Multiplicative ℝ)) := rfl

@[simp]
theorem multiplicativeReal_Γ :
    multiplicativeReal.Γ = (⊤ : OpenSubgroup (Multiplicative ℝ)) := rfl

@[simp]
theorem multiplicativeReal_sig :
    multiplicativeReal.sig = .euclidean 1 := rfl

end ConcreteWitness

end StructuralPair

end SchwartzBruhat

end
