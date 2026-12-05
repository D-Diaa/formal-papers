module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.ModularCharacter

import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Partial Left Actions, Homogeneous Local $G$-Spaces, and Canonical Local Measures

Following Bowen and Burton (2023) and Bowen (2024, Section 2), this module develops homogeneous
local $G$-spaces (`PartialLeftAction`, `PartialLeftAction.Chart`,
`PartialLeftAction.IsHomogeneous`), canonical Borel volumes (`PartialLeftAction.canonicalVol`),
the bundled carrier `LocalGSpace`, and positive/negative witnesses.

## Main declarations

- `PartialLeftAction`, `PartialLeftAction.sliceDom`, `PartialLeftAction.sliceHomeomorph`,
  `PartialLeftAction.ofMulAction`, `PartialLeftAction.restrictOpen`,
  `PartialLeftAction.act_restrictOpen_coe`, `PartialLeftAction.Chart`,
  `PartialLeftAction.Chart.restrict`, `PartialLeftAction.IsHomogeneous`,
  `PartialLeftAction.isHomogeneous_iff`, `PartialLeftAction.IsHomogeneous.locallyCompactSpace`,
  `PartialLeftAction.isHomogeneous_ofMulAction_self`, `PartialLeftAction.chartMeasure`,
  `PartialLeftAction.canonicalVol`, `PartialLeftAction.canonicalVol_chart_apply`,
  `PartialLeftAction.canonicalVol_chart_apply_act`, `PartialLeftAction.eq_canonicalVol_of_chart_eq`,
  `PartialLeftAction.canonicalVol_smul`, `PartialLeftAction.isFiniteMeasureOnCompacts_canonicalVol`,
  `PartialLeftAction.canonicalVol_univ_pos_of_nonempty`,
  `PartialLeftAction.canonicalVol_singleton_eq_zero`, `PartialLeftAction.isAtomless_canonicalVol`,
  `PartialLeftAction.canonicalVol_act_image_eq_smul`, `PartialLeftAction.canonicalVol_act_image`,
  `PartialLeftAction.canonicalVol_ofMulAction_self`, `LocalGSpace`, `LocalGSpace.dom`,
  `LocalGSpace.act`, `LocalGSpace.sliceDom`, `LocalGSpace.vol`, `LocalGSpace.vol_univ_pos`,
  `LocalGSpace.isAtomless_vol`, `LocalGSpace.vol_act_image`, `LocalGSpace.ofGroup`,
  `PartialLeftAction.unitIntervalPartialAction`,
  `PartialLeftAction.isHomogeneous_unitIntervalPartialAction`,
  `PartialLeftAction.not_global_unitIntervalPartialAction`, `PartialLeftAction.trivialCircleAction`,
  `PartialLeftAction.not_isHomogeneous_trivialCircleAction`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Partial Left Actions -/

/-- A *partial left-action* of a topological group `G` on a topological space `M` is a map
`act : G → M → M` jointly continuous on an open domain `dom ⊆ G × M` satisfying identity,
inversion, and Bowen–Burton's weak partial associativity axiom. -/
@[ext]
structure PartialLeftAction (G M : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace M] where
  /-- The open domain of definition `dom ⊆ G × M`. -/
  dom : Set (G × M)
  /-- Openness of `dom` in `G × M`. -/
  isOpen_dom : IsOpen dom
  /-- The partial action map `(g, p) ↦ act g p` (totalized outside `dom`). -/
  act : G → M → M
  /-- Joint continuity of `(g, p) ↦ act g p` on `dom`. -/
  continuousOn_act : ContinuousOn (fun p : G × M ↦ act p.1 p.2) dom
  /-- Every point `p : M` has `(1, p) ∈ dom`. -/
  dom_one : ∀ p : M, (1, p) ∈ dom
  /-- The identity `1 : G` fixes every `p : M`. -/
  act_one : ∀ p : M, act 1 p = p
  /-- Inversion preserves `dom` via `(g, p) ∈ dom → (g⁻¹, act g p) ∈ dom`. -/
  dom_inv : ∀ {g : G} {p : M}, (g, p) ∈ dom → (g⁻¹, act g p) ∈ dom
  /-- Partial inversion law `act g⁻¹ (act g p) = p` on `dom`. -/
  act_inv : ∀ {g : G} {p : M}, (g, p) ∈ dom → act g⁻¹ (act g p) = p
  /-- Weak partial associativity on `dom`. -/
  act_mul : ∀ {g h : G} {p : M},
    (h, p) ∈ dom → (g, act h p) ∈ dom → (g * h, p) ∈ dom → act g (act h p) = act (g * h) p

namespace PartialLeftAction
section SliceAPI
variable {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  (α : PartialLeftAction G M)

/-- The slice domain `{p : M | (g, p) ∈ α.dom}` of points on which `g : G` acts. -/
def sliceDom (g : G) : Set M := {p : M | (g, p) ∈ α.dom}

/-- Definitional unfolding of `PartialLeftAction.sliceDom`. -/
theorem sliceDom_def (g : G) : α.sliceDom g = {p : M | (g, p) ∈ α.dom} := rfl

@[simp, grind =] theorem mem_sliceDom {g : G} {p : M} : p ∈ α.sliceDom g ↔ (g, p) ∈ α.dom := Iff.rfl

/-- Each slice domain `α.sliceDom g` is open in `M`. -/
theorem isOpen_sliceDom (g : G) : IsOpen (α.sliceDom g) :=
  α.isOpen_dom.preimage (continuous_const.prodMk continuous_id)

@[simp, grind =] theorem sliceDom_one : α.sliceDom 1 = univ := eq_univ_iff_forall.mpr α.dom_one

/-- Fixing `g : G`, `α.act g` is continuous on `α.sliceDom g`. -/
theorem continuousOn_act_sliceDom (g : G) : ContinuousOn (α.act g) (α.sliceDom g) :=
  α.continuousOn_act.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hp ↦ hp

/-- On `α.sliceDom g`, `α.act g` is injective. -/
theorem act_injOn_sliceDom (g : G) : InjOn (α.act g) (α.sliceDom g) := fun _ hp _ hq hEq ↦ by
  rw [← α.act_inv hp, hEq, α.act_inv hq]

/-- The image of `α.sliceDom g` under `α.act g` equals `α.sliceDom g⁻¹`. -/
theorem image_act_sliceDom (g : G) : α.act g '' α.sliceDom g = α.sliceDom g⁻¹ := Set.ext fun q ↦
  ⟨by rintro ⟨p, hp, rfl⟩; exact α.dom_inv hp, fun hq ↦
    ⟨α.act g⁻¹ q, by simpa only [mem_sliceDom, inv_inv] using α.dom_inv hq,
      by simpa only [inv_inv] using α.act_inv hq⟩⟩

/-- Preimage of `s` under `α.act g⁻¹` on `α.sliceDom g⁻¹` equals `α.act g '' (α.sliceDom g ∩ s)`. -/
theorem preimage_act_sliceDom (g : G) (s : Set M) :
    α.sliceDom g⁻¹ ∩ α.act g⁻¹ ⁻¹' s = α.act g '' (α.sliceDom g ∩ s) := Set.ext fun q ↦
  ⟨fun ⟨hq, hqs⟩ ↦ ⟨α.act g⁻¹ q, ⟨by simpa only [mem_sliceDom, inv_inv] using α.dom_inv hq, hqs⟩,
      by simpa only [inv_inv] using α.act_inv hq⟩,
    by rintro ⟨p, ⟨hp, hps⟩, rfl⟩; exact ⟨α.dom_inv hp, by simpa [α.act_inv hp] using hps⟩⟩

/-- The slice homeomorphism `α.sliceDom g ≃ₜ α.sliceDom g⁻¹`. -/
def sliceHomeomorph (g : G) : α.sliceDom g ≃ₜ α.sliceDom g⁻¹ where
  toFun p := ⟨α.act g p.1, α.mem_sliceDom.mpr (α.dom_inv p.2)⟩
  invFun q := ⟨α.act g⁻¹ q.1, α.mem_sliceDom.mpr (by simpa only [inv_inv] using α.dom_inv q.2)⟩
  left_inv p := Subtype.ext (α.act_inv p.2)
  right_inv q := Subtype.ext (by simpa only [inv_inv] using α.act_inv q.2)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp (α.continuousOn_act_sliceDom g)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.mp (α.continuousOn_act_sliceDom g⁻¹)).subtype_mk _
end SliceAPI

section OfMulAction
variable (G M : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace M]
  [MulAction G M] [ContinuousSMul G M]
/-- Any jointly continuous global `MulAction G M` induces a `PartialLeftAction G M`. -/
def ofMulAction : PartialLeftAction G M :=
  { dom := univ, isOpen_dom := isOpen_univ, act := (· • ·)
    continuousOn_act := continuous_smul.continuousOn
    dom_one := fun _ ↦ mem_univ _, act_one := one_smul G
    dom_inv := fun _ ↦ mem_univ _, act_inv := fun {_ _} _ ↦ inv_smul_smul _ _
    act_mul := fun {_ _ _} _ _ _ ↦ (mul_smul _ _ _).symm }

@[simp, grind =] theorem dom_ofMulAction : (ofMulAction G M).dom = univ := rfl

@[simp, grind =] theorem act_ofMulAction (g : G) (p : M) : (ofMulAction G M).act g p = g • p := rfl

@[simp, grind =] theorem sliceDom_ofMulAction (g : G) : (ofMulAction G M).sliceDom g = univ := rfl
end OfMulAction

section RestrictOpen
variable {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  (α : PartialLeftAction G M)

/-- Restrict a `PartialLeftAction G M` to an open subset `U ⊆ M`. -/
noncomputable def restrictOpen {U : Set M} (hU : IsOpen U) : PartialLeftAction G U :=
  let actU : G → U → U := fun g p ↦
    @dite U ((g, (p : M)) ∈ α.dom ∧ α.act g p ∈ U) (Classical.propDecidable _)
      (fun h ↦ ⟨α.act g p, h.2⟩) (fun _ ↦ p)
  have hcoe : ∀ {g : G} {p : U} (hp : (g, (p : M)) ∈ α.dom ∧ α.act g p ∈ U),
      (actU g p : M) = α.act g p := fun hp ↦ by
    dsimp only [actU]; rw [dite_eq_left_of_eq_true (eq_true hp)]
  have hf : Continuous (Prod.map (id : G → G) (Subtype.val : U → M)) :=
    continuous_id.prodMap continuous_subtype_val
  have hinv_dom : ∀ {g : G} {p : U}, (g, (p : M)) ∈ α.dom ∧ α.act g p ∈ U →
      (g⁻¹, (actU g p : M)) ∈ α.dom ∧ α.act g⁻¹ (actU g p) ∈ U := fun {_ p} hp ↦ by
    rw [hcoe hp]; exact ⟨α.dom_inv hp.1, by rw [α.act_inv hp.1]; exact p.2⟩
  { dom := {p : G × U | (p.1, (p.2 : M)) ∈ α.dom ∧ α.act p.1 p.2 ∈ U}
    act := actU, dom_inv := hinv_dom
    isOpen_dom := (α.continuousOn_act.comp hf.continuousOn fun _ hp ↦ hp).isOpen_inter_preimage
      (α.isOpen_dom.preimage hf) hU
    continuousOn_act := by
      let D : Set (G × U) := {p : G × U | (p.1, (p.2 : M)) ∈ α.dom ∧ α.act p.1 p.2 ∈ U}
      rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
      exact ((continuousOn_iff_continuous_domRestrict.mp α.continuousOn_act).comp
        ((hf.comp continuous_subtype_val).subtype_mk fun p : D ↦ p.2.1)).congr
        fun p : D ↦ (hcoe p.2).symm
    dom_one := fun p ↦ ⟨α.dom_one p.1, by simpa only [α.act_one] using p.2⟩
    act_one := fun p ↦ Subtype.ext <| by
      rw [hcoe ⟨α.dom_one p.1, by simpa only [α.act_one] using p.2⟩, α.act_one p.1]
    act_inv := fun hp ↦ Subtype.ext (by rw [hcoe (hinv_dom hp), hcoe hp, α.act_inv hp.1])
    act_mul := fun hh hg hgh ↦ Subtype.ext <| by
      simp only [mem_ofPred_eq] at hh hg hgh
      rw [hcoe hg, hcoe hh, hcoe hgh]; rw [hcoe hh] at hg; exact α.act_mul hh.1 hg.1 hgh.1 }

@[simp, grind =] theorem dom_restrictOpen {U : Set M} (hU : IsOpen U) :
    (α.restrictOpen hU).dom = {p : G × U | (p.1, (p.2 : M)) ∈ α.dom ∧ α.act p.1 p.2 ∈ U} := rfl

/-- Coercion rule for `(α.restrictOpen hU).act` on elements of the restricted domain. -/
@[simp, grind =] theorem act_restrictOpen_coe {U : Set M} (hU : IsOpen U) {g : G} {p : U}
    (hp : (g, (p : M)) ∈ α.dom ∧ α.act g p ∈ U) :
    ((α.restrictOpen hU).act g p : M) = α.act g p := by
  dsimp only [restrictOpen]; rw [dite_eq_left_of_eq_true (eq_true hp)]
end RestrictOpen

/-! ### 2. Charts and Homogeneous Partial Left Actions -/

section Charts
variable {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]

/-- A *chart centered at `p : M`* for `α` is a homeomorphism `dom ≃ₜ rng` between open
neighborhoods of `p` in `M` and `1` in `G` whose inverse is `g ↦ α.act g p`. -/
structure Chart (α : PartialLeftAction G M) (p : M) where
  /-- The open neighborhood of `p` in `M` forming the chart domain. -/
  dom : Set M
  /-- The open neighborhood of `1 : G` forming the chart range. -/
  rng : Set G
  /-- The chart homeomorphism `dom ≃ₜ rng`. -/
  toHomeomorph : dom ≃ₜ rng
  /-- `dom` is open in `M`. -/
  isOpen_dom : IsOpen dom
  /-- `rng` is open in `G`. -/
  isOpen_rng : IsOpen rng
  /-- The base point `p` belongs to `dom`. -/
  mem_dom : p ∈ dom
  /-- The identity `1 : G` belongs to `rng`. -/
  one_mem_rng : (1 : G) ∈ rng
  /-- Every group element in `rng` acts on `p`. -/
  act_mem : ∀ g ∈ rng, (g, p) ∈ α.dom
  /-- The inverse homeomorphism sends `g ∈ rng` to `α.act g p`. -/
  symm_eq : ∀ (g : G) (hg : g ∈ rng), (toHomeomorph.symm ⟨g, hg⟩ : M) = α.act g p

namespace Chart
variable {α : PartialLeftAction G M} {p : M} (c : α.Chart p)
/-- For every `g ∈ c.rng`, the image `α.act g p` belongs to `c.dom`. -/
theorem act_mem_dom {g : G} (hg : g ∈ c.rng) : α.act g p ∈ c.dom := by
  rw [← c.symm_eq g hg]; exact (c.toHomeomorph.symm ⟨g, hg⟩).2

@[simp, grind =] theorem apply_act_eq {g : G} (hg : g ∈ c.rng) :
    (c.toHomeomorph ⟨α.act g p, c.act_mem_dom hg⟩ : G) = g := by
  rw [show (⟨α.act g p, c.act_mem_dom hg⟩ : c.dom) = c.toHomeomorph.symm ⟨g, hg⟩ from
    Subtype.ext (c.symm_eq g hg).symm, c.toHomeomorph.apply_symm_apply]

private theorem act_apply_toHomeomorph (x : c.dom) : α.act (c.toHomeomorph x : G) p = x.1 := by
  rw [← c.symm_eq (c.toHomeomorph x).1 (c.toHomeomorph x).2]
  exact congrArg Subtype.val (c.toHomeomorph.symm_apply_apply x)

private theorem injOn_act_rng : InjOn (fun g ↦ α.act g p) c.rng := fun _ hg₁ _ hg₂ hEq ↦ by
  rw [← c.apply_act_eq hg₁, ← c.apply_act_eq hg₂]; congr 2; exact Subtype.ext hEq

/-- The image `(fun g ↦ α.act g p) '' W` of an open subset `W ⊆ c.rng` is open in `M`. -/
theorem isOpen_image_act {W : Set G} (hW_open : IsOpen W) (hW_sub : W ⊆ c.rng) :
    IsOpen ((fun g ↦ α.act g p) '' W) := by
  rw [show (fun g ↦ α.act g p) '' W = Subtype.val '' (c.toHomeomorph.symm '' (Subtype.val ⁻¹' W))
    from Set.ext fun _ ↦ ⟨by rintro ⟨g, hgW, rfl⟩; exact ⟨⟨α.act g p, c.act_mem_dom (hW_sub hgW)⟩,
      ⟨⟨g, hW_sub hgW⟩, hgW, Subtype.ext (c.symm_eq g (hW_sub hgW))⟩, rfl⟩,
      by rintro ⟨_, ⟨g, hgW, rfl⟩, rfl⟩; exact ⟨g.1, hgW, (c.symm_eq g.1 g.2).symm⟩⟩]
  exact c.isOpen_dom.isOpenMap_subtype_val _
    (c.toHomeomorph.symm.isOpenMap _ (hW_open.preimage continuous_subtype_val))

/-- Restrict a chart `c : α.Chart p` to an open sub-neighborhood `V ⊆ c.rng` of `1 : G`. -/
def restrict {V : Set G} (hV_open : IsOpen V) (h1V : (1 : G) ∈ V) (hV_sub : V ⊆ c.rng) :
    α.Chart p :=
  let hx_dom : ∀ x : (fun g ↦ α.act g p) '' V, x.1 ∈ c.dom := fun x ↦ by
    rcases x.2 with ⟨g, hgV, hg_eq⟩; exact hg_eq ▸ c.act_mem_dom (hV_sub hgV)
  { dom := (fun g ↦ α.act g p) '' V, rng := V
    isOpen_dom := c.isOpen_image_act hV_open hV_sub, isOpen_rng := hV_open
    mem_dom := ⟨1, h1V, α.act_one p⟩, one_mem_rng := h1V
    act_mem := fun g hg ↦ c.act_mem g (hV_sub hg), symm_eq := fun _ _ ↦ rfl
    toHomeomorph :=
      { toFun := fun x ↦ ⟨(c.toHomeomorph ⟨x.1, hx_dom x⟩).1, by
          rcases x.2 with ⟨g, hgV, hg_eq⟩
          rw [show (⟨x.1, hx_dom x⟩ : c.dom) = ⟨α.act g p, c.act_mem_dom (hV_sub hgV)⟩ from
            Subtype.ext hg_eq.symm, c.apply_act_eq (hV_sub hgV)]; exact hgV⟩
        invFun := fun g ↦ ⟨α.act g.1 p, ⟨g.1, g.2, rfl⟩⟩
        left_inv := fun ⟨_, g, hgV, rfl⟩ ↦ Subtype.ext (by simp [c.apply_act_eq (hV_sub hgV)])
        right_inv := fun g ↦ Subtype.ext (c.apply_act_eq (hV_sub g.2))
        continuous_toFun := continuous_induced_rng.mpr <|
          (continuous_subtype_val.comp c.toHomeomorph.continuous).comp
            (continuous_subtype_val.subtype_mk hx_dom)
        continuous_invFun := continuous_induced_rng.mpr <|
          (continuous_subtype_val.comp (c.toHomeomorph.symm.continuous.comp
            (continuous_subtype_val.subtype_mk _))).congr fun g ↦ c.symm_eq g.1 (hV_sub g.2) } }

@[simp, grind =] theorem restrict_dom {V : Set G} (hV_open : IsOpen V) (h1V : (1 : G) ∈ V)
    (hV_sub : V ⊆ c.rng) : (c.restrict hV_open h1V hV_sub).dom = (fun g ↦ α.act g p) '' V := rfl

@[simp, grind =] theorem restrict_rng {V : Set G} (hV_open : IsOpen V) (h1V : (1 : G) ∈ V)
    (hV_sub : V ⊆ c.rng) : (c.restrict hV_open h1V hV_sub).rng = V := rfl
end Chart

/-- A partial left-action `α` is *homogeneous* if every `p : M` admits a chart centered at `p`. -/
def IsHomogeneous (α : PartialLeftAction G M) : Prop := ∀ p : M, Nonempty (α.Chart p)

/-- Definitional unfolding of `PartialLeftAction.IsHomogeneous`. -/
theorem isHomogeneous_def (α : PartialLeftAction G M) :
    α.IsHomogeneous ↔ ∀ p : M, Nonempty (α.Chart p) := Iff.rfl

/-- Equivalence between `α.IsHomogeneous` and Bowen–Burton's local homeomorphism axiom. -/
theorem isHomogeneous_iff (α : PartialLeftAction G M) :
    α.IsHomogeneous ↔ ∀ p : M, ∃ (O : Set G) (U : Set M) (e : O ≃ₜ U),
      IsOpen O ∧ (1 : G) ∈ O ∧ IsOpen U ∧ p ∈ U ∧
        (∀ g ∈ O, (g, p) ∈ α.dom) ∧ ∀ (g : G) (hg : g ∈ O), (e ⟨g, hg⟩ : M) = α.act g p :=
  ⟨fun hα p ↦ let ⟨c⟩ := hα p; ⟨c.rng, c.dom, c.toHomeomorph.symm, c.isOpen_rng,
      c.one_mem_rng, c.isOpen_dom, c.mem_dom, c.act_mem, c.symm_eq⟩,
    fun h p ↦ let ⟨O, U, e, hO, h1O, hU, hpU, hact, he⟩ := h p
      ⟨⟨U, O, e.symm, hU, hO, hpU, h1O, hact, he⟩⟩⟩

/-- Every homogeneous partial left-action of a locally compact group makes `M` locally compact. -/
theorem IsHomogeneous.locallyCompactSpace [LocallyCompactSpace G]
    {α : PartialLeftAction G M} (hα : α.IsHomogeneous) : LocallyCompactSpace M := by
  refine ⟨fun p n hn ↦ ?_⟩; obtain ⟨c⟩ := hα p
  have : LocallyCompactSpace c.rng := c.isOpen_rng.locallyCompactSpace
  have : LocallyCompactSpace c.dom := c.toHomeomorph.symm.locallyCompactSpace_iff.mp inferInstance
  obtain ⟨K₀, hK₀_nhds, hK₀_sub, hK₀_comp⟩ := local_compact_nhds (x := (⟨p, c.mem_dom⟩ : c.dom))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Filter.inter_mem hn (c.isOpen_dom.mem_nhds c.mem_dom)))
  exact ⟨Subtype.val '' K₀, c.isOpen_dom.isOpenMap_subtype_val.image_mem_nhds hK₀_nhds,
    fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ (hK₀_sub hx).1, hK₀_comp.image continuous_subtype_val⟩
end Charts

/-- Left translation `ofMulAction G G` of a topological group on itself is homogeneous. -/
theorem isHomogeneous_ofMulAction_self (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : (ofMulAction G G).IsHomogeneous := fun p ↦
  ⟨{ dom := univ, rng := univ, isOpen_dom := isOpen_univ, isOpen_rng := isOpen_univ
     toHomeomorph := (Homeomorph.Set.univ G).trans
       ((Homeomorph.mulRight p).symm.trans (Homeomorph.Set.univ G).symm)
     mem_dom := mem_univ p, one_mem_rng := mem_univ 1
     act_mem := fun _ _ ↦ mem_univ _, symm_eq := fun _ _ ↦ rfl }⟩

/-! ### 3. Canonical Measure and Local Measure Preservation -/

section CanonicalMeasure
private theorem exists_countable_subcover {M ι : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] {U : Set M} (hU_ne : U.Nonempty) (V : ι → Set M)
    (hV_open : ∀ i, IsOpen (V i)) (hiUnion : (⋃ i, V i) = U) :
    ∃ f : ℕ → ι, (⋃ n : ℕ, V (f n)) = U := by
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  obtain ⟨f, hf⟩ := hTc.exists_eq_range (nonempty_iff_ne_empty.mpr fun hTe ↦ by
    have hTU := hT.trans hiUnion; simp [hTe] at hTU; exact hU_ne.ne_empty hTU.symm)
  exact ⟨f, by rw [← biUnion_range (f := f) (g := V), ← hf, hT, hiUnion]⟩

private theorem measure_eq_of_disjointed_cover {M : Type*} [MeasurableSpace M]
    {B : ℕ → Set M} (hB_meas : ∀ n, MeasurableSet (B n)) {U : Set M} (hB_union : (⋃ n, B n) = U)
    {μ₁ μ₂ : Measure M} {S : Set M} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (heq : ∀ n, μ₁ (S ∩ disjointed B n) = μ₂ (S ∩ disjointed B n)) : μ₁ S = μ₂ S := by
  let D := disjointed B
  have hS_eq : S = ⋃ n : ℕ, S ∩ D n := by
    rw [← inter_iUnion, iUnion_disjointed.trans hB_union, inter_eq_left.mpr hSU]
  have hdisj : Pairwise fun i j ↦ Disjoint (S ∩ D i) (S ∩ D j) :=
    fun i j hij ↦ (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  have hm : ∀ n : ℕ, MeasurableSet (S ∩ D n) := fun n ↦ hS.inter (.disjointed hB_meas n)
  rw [hS_eq, measure_iUnion hdisj hm, measure_iUnion hdisj hm]; exact tsum_congr heq

section ChartMeasure
variable {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MeasurableSpace G]
  [MeasurableSpace M] {α : PartialLeftAction G M} {p : M} (c : α.Chart p) (μR : Measure G)
/-- Borel measure on `M` supported on `c.dom` pushed forward from `μR` via `c.toHomeomorph.symm`. -/
noncomputable def chartMeasure : Measure M :=
  ((μR.comap (Subtype.val : c.rng → G)).map c.toHomeomorph.symm).map Subtype.val

/-- Definitional unfolding of `PartialLeftAction.chartMeasure`. -/
theorem chartMeasure_def : chartMeasure c μR =
    ((μR.comap (Subtype.val : c.rng → G)).map c.toHomeomorph.symm).map Subtype.val := rfl
variable [BorelSpace G] [BorelSpace M]
/-- Evaluation of `PartialLeftAction.chartMeasure` on an arbitrary subset `S ⊆ M`. -/
theorem chartMeasure_apply (S : Set M) :
    chartMeasure c μR S = μR (Subtype.val '' (c.toHomeomorph '' (Subtype.val ⁻¹' S))) := by
  have hemb_dom := MeasurableEmbedding.subtype_coe c.isOpen_dom.measurableSet
  have hemb_rng := MeasurableEmbedding.subtype_coe c.isOpen_rng.measurableSet
  dsimp only [chartMeasure]; rw [hemb_dom.map_apply]
  change (Measure.map c.toHomeomorph.symm.toMeasurableEquiv _) _ = _
  rw [MeasurableEquiv.map_apply, hemb_rng.comap_apply]; congr 1; ext g
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨c.toHomeomorph.symm y, hy,
      c.toHomeomorph.apply_symm_apply y⟩, rfl⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨c.toHomeomorph x, by simp [hx], rfl⟩⟩

private theorem chartMeasure_apply_subset {S : Set M} (hS : S ⊆ c.dom) :
    chartMeasure c μR S = μR {g : G | g ∈ c.rng ∧ α.act g p ∈ S} := by
  rw [chartMeasure_apply]; congr 1; ext g; simp only [mem_image, mem_preimage, mem_ofPred_eq]
  exact ⟨by rintro ⟨⟨g', hg'⟩, ⟨_, hx, hEq⟩, rfl⟩
            have h := congrArg (fun z : c.rng ↦ (c.toHomeomorph.symm z : M)) hEq
            simp only [Homeomorph.symm_apply_apply, c.symm_eq g' hg'] at h; exact ⟨hg', h ▸ hx⟩,
    fun ⟨hg, hact⟩ ↦ ⟨⟨g, hg⟩, ⟨⟨α.act g p, hS hact⟩, hact, Subtype.ext (c.apply_act_eq hg)⟩, rfl⟩⟩
end ChartMeasure
private theorem measure_image_mul_right_eq_self {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μR : Measure G) [μR.IsMulRightInvariant]
    (E : Set G) (k : G) : μR ((· * k) '' E) = μR E := by
  rw [show (· * k) '' E = (· * k⁻¹) ⁻¹' E from Set.ext fun x ↦
    ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨x * k⁻¹, hx, by simp⟩⟩,
    measure_preimage_mul_right]

private theorem chartMeasure_restrict_inter_eq {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace M] [BorelSpace M] {α : PartialLeftAction G M} {p₁ p₂ : M}
    (c₁ : α.Chart p₁) (c₂ : α.Chart p₂) (μR : Measure G) [μR.IsMulRightInvariant] :
    (chartMeasure c₁ μR).restrict (c₁.dom ∩ c₂.dom) =
      (chartMeasure c₂ μR).restrict (c₁.dom ∩ c₂.dom) := by
  let U : Set M := c₁.dom ∩ c₂.dom
  rcases Set.eq_empty_or_nonempty U with hU_empty | hU_ne
  · simp [U, hU_empty]
  have hloc : ∀ x ∈ U, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ S : Set M, S ⊆ V → chartMeasure c₁ μR S = chartMeasure c₂ μR S := fun x hx ↦ by
    set g₁ : G := (c₁.toHomeomorph ⟨x, hx.1⟩).1; set g₂ : G := (c₂.toHomeomorph ⟨x, hx.2⟩).1
    have hg₁ : g₁ ∈ c₁.rng := (c₁.toHomeomorph ⟨x, hx.1⟩).2
    have hg₂ : g₂ ∈ c₂.rng := (c₂.toHomeomorph ⟨x, hx.2⟩).2
    have hx₁ : α.act g₁ p₁ = x := c₁.act_apply_toHomeomorph ⟨x, hx.1⟩
    have hx₂ : α.act g₂ p₂ = x := c₂.act_apply_toHomeomorph ⟨x, hx.2⟩
    let W : Set G := {u : G | (u, x) ∈ α.dom} ∩ ((· * g₁) ⁻¹' c₁.rng ∩ (· * g₂) ⁻¹' c₂.rng)
    have hW_open : IsOpen W := (α.isOpen_dom.preimage (continuous_id.prodMk continuous_const)).inter
      ((c₁.isOpen_rng.preimage (continuous_mul_const g₁)).inter
        (c₂.isOpen_rng.preimage (continuous_mul_const g₂)))
    have hW₁ : ∀ u ∈ W, α.act (u * g₁) p₁ = α.act u x := fun u hu ↦ by
      simpa only [hx₁] using (α.act_mul (c₁.act_mem g₁ hg₁) (hx₁ ▸ hu.1) (c₁.act_mem _ hu.2.1)).symm
    have hW₂ : ∀ u ∈ W, α.act (u * g₂) p₂ = α.act u x := fun u hu ↦ by
      simpa only [hx₂] using (α.act_mul (c₂.act_mem g₂ hg₂) (hx₂ ▸ hu.1) (c₂.act_mem _ hu.2.2)).symm
    let V : Set M := (fun u ↦ α.act u x) '' W
    have hV_eq₁ : V = (fun g ↦ α.act g p₁) '' ((· * g₁) '' W) := Set.ext fun _ ↦
      ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u * g₁, ⟨u, hu, rfl⟩, hW₁ u hu⟩,
       by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (hW₁ u hu).symm⟩⟩
    have hVU : V ⊆ U := by
      rintro _ ⟨u, hu, rfl⟩; dsimp only
      exact ⟨hW₁ u hu ▸ c₁.act_mem_dom hu.2.1, hW₂ u hu ▸ c₂.act_mem_dom hu.2.2⟩
    have horb : ∀ {p : M} (c : α.Chart p) {k : G}, (∀ u ∈ W, u * k ∈ c.rng) →
        (∀ u ∈ W, α.act (u * k) p = α.act u x) → ∀ S ⊆ V,
        {g : G | g ∈ c.rng ∧ α.act g p ∈ S} = (· * k) '' {u : G | u ∈ W ∧ α.act u x ∈ S} := by
      intro p c k hk_rng hk_act S hSV; ext g; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨hg, hgs⟩ ↦ let ⟨u, huW, hu_eq⟩ := hSV hgs
        ⟨u, ⟨huW, by dsimp only at hu_eq; rwa [hu_eq]⟩,
          (c.injOn_act_rng hg (hk_rng u huW) (hu_eq.symm.trans (hk_act u huW).symm)).symm⟩,
        by rintro ⟨u, ⟨huW, huS⟩, rfl⟩; exact ⟨hk_rng u huW, by rwa [hk_act u huW]⟩⟩
    refine ⟨V, hV_eq₁ ▸ c₁.isOpen_image_act ((Homeomorph.mulRight g₁).isOpenMap W hW_open)
        (fun _ ⟨_, hu, hEq⟩ ↦ hEq ▸ hu.2.1),
      ⟨1, ⟨α.dom_one x, by simpa using hg₁, by simpa using hg₂⟩, α.act_one x⟩, hVU, fun S hSV ↦ ?_⟩
    rw [chartMeasure_apply_subset c₁ μR (hSV.trans (hVU.trans Set.inter_subset_left)),
      chartMeasure_apply_subset c₂ μR (hSV.trans (hVU.trans Set.inter_subset_right)),
      horb c₁ (fun _ hu ↦ hu.2.1) hW₁ S hSV, horb c₂ (fun _ hu ↦ hu.2.2) hW₂ S hSV,
      measure_image_mul_right_eq_self, measure_image_mul_right_eq_self]
  choose V hV_open hxV hVU hV_eq using fun x : U ↦ hloc x.1 x.2
  obtain ⟨f, hf⟩ := exists_countable_subcover hU_ne V hV_open
    (Set.Subset.antisymm (Set.iUnion_subset hVU) fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV _⟩)
  ext S hS; rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  exact measure_eq_of_disjointed_cover (fun n ↦ (hV_open (f n)).measurableSet) hf
    (hS.inter (c₁.isOpen_dom.inter c₂.isOpen_dom).measurableSet) Set.inter_subset_right fun n ↦
    hV_eq (f n) _ (Set.inter_subset_right.trans (disjointed_subset _ n))

/-- Every nonempty second-countable homogeneous local `G`-space admits a countable chart cover. -/
theorem exists_countable_chart_cover {G M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [SecondCountableTopology M]
    (α : PartialLeftAction G M) (hα : α.IsHomogeneous) (hM : Nonempty M) :
    ∃ (p : ℕ → M) (c : ∀ n : ℕ, α.Chart (p n)), (⋃ n : ℕ, (c n).dom) = Set.univ := by
  choose c₀ _ using fun q : M ↦ show ∃ c : α.Chart q, True from let ⟨c⟩ := hα q; ⟨c, trivial⟩
  obtain ⟨p, hp⟩ := exists_countable_subcover (hM.elim fun m₀ ↦ ⟨m₀, Set.mem_univ m₀⟩)
    (fun q ↦ (c₀ q).dom) (fun q ↦ (c₀ q).isOpen_dom)
    (Set.eq_univ_iff_forall.mpr fun q ↦ Set.mem_iUnion.mpr ⟨q, (c₀ q).mem_dom⟩)
  exact ⟨p, fun n ↦ c₀ (p n), hp⟩
section CanonicalVolCore
variable {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
/-- The canonical Borel volume measure on a second-countable homogeneous local $G$-space `(M, α)`
induced by a right-Haar measure `μR` on `G`. -/
noncomputable def canonicalVol (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) : Measure M :=
  @dite (Measure M) (Nonempty M) (Classical.propDecidable _)
    (fun hM ↦ let c := (exists_countable_chart_cover α hα hM).choose_spec.choose
      Measure.sum fun n : ℕ ↦ (chartMeasure (c n) μR).restrict (disjointed (fun k ↦ (c k).dom) n))
    (fun _ ↦ 0)
variable [IsTopologicalGroup G] [BorelSpace G]
private theorem canonicalVol_restrict_chart_dom (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] {p : M} (c : α.Chart p) :
    (α.canonicalVol hα μR).restrict c.dom = (chartMeasure c μR).restrict c.dom := by
  have hM : Nonempty M := ⟨p⟩; have hcov := exists_countable_chart_cover α hα hM
  let c₀ := hcov.choose_spec.choose; let A := disjointed fun k ↦ (c₀ k).dom
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := .disjointed fun k ↦ (c₀ k).isOpen_dom.measurableSet
  ext S hS; rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  refine measure_eq_of_disjointed_cover (fun k ↦ (c₀ k).isOpen_dom.measurableSet)
    hcov.choose_spec.choose_spec (hS.inter c.isOpen_dom.measurableSet) (subset_univ _) fun n ↦ ?_
  let T := (S ∩ c.dom) ∩ A n
  have hT_meas : MeasurableSet T := (hS.inter c.isOpen_dom.measurableSet).inter (hA_meas n)
  have hvol : α.canonicalVol hα μR T = chartMeasure (c₀ n) μR T := by
    dsimp only [canonicalVol]
    rw [dite_eq_left_of_eq_true (eq_true hM), Measure.sum_apply _ hT_meas,
      tsum_eq_single n fun m hmn ↦ by
        rw [Measure.restrict_apply hT_meas, Set.disjoint_iff_inter_eq_empty.mp
          ((disjoint_disjointed _ hmn.symm).mono Set.inter_subset_right le_rfl), measure_empty],
      Measure.restrict_apply hT_meas, Set.inter_eq_left.mpr Set.inter_subset_right]
  have hsub : T ⊆ (c₀ n).dom ∩ c.dom :=
    fun _ hx ↦ ⟨disjointed_subset (fun k ↦ (c₀ k).dom) n hx.2, hx.1.2⟩
  have heq := congrArg (fun ν : Measure M ↦ ν T) (chartMeasure_restrict_inter_eq (c₀ n) c μR)
  rw [Measure.restrict_apply hT_meas, Measure.restrict_apply hT_meas,
    Set.inter_eq_left.mpr hsub] at heq
  exact hvol.trans heq

/-- On `K ⊆ c.dom`, `canonicalVol` agrees with the chart pullback of `μR`. -/
theorem canonicalVol_chart_apply (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] {p : M} (c : α.Chart p) {K : Set M} (hK : K ⊆ c.dom) :
    α.canonicalVol hα μR K = μR (Subtype.val '' (c.toHomeomorph '' (Subtype.val ⁻¹' K))) := by
  rw [← Measure.restrict_apply' c.isOpen_dom.measurableSet |>.trans
      (congrArg _ (inter_eq_left.mpr hK)), canonicalVol_restrict_chart_dom α hα μR c,
    Measure.restrict_apply' c.isOpen_dom.measurableSet, inter_eq_left.mpr hK, chartMeasure_apply]

/-- Orbit-preimage form of `canonicalVol_chart_apply` on `K ⊆ c.dom`. -/
theorem canonicalVol_chart_apply_act (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] {p : M} (c : α.Chart p) {K : Set M} (hK : K ⊆ c.dom) :
    α.canonicalVol hα μR K = μR {g : G | g ∈ c.rng ∧ α.act g p ∈ K} := by
  rw [canonicalVol_chart_apply α hα μR c hK, ← chartMeasure_apply,
    chartMeasure_apply_subset c μR hK]

/-- Uniqueness of `canonicalVol`: any Borel measure agreeing with `μR` via charts equals it. -/
theorem eq_canonicalVol_of_chart_eq (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] (ν : Measure M)
    (hν : ∀ (p : M) (c : α.Chart p) (K : Set M), K ⊆ c.dom → MeasurableSet K →
      ν K = μR (Subtype.val '' (c.toHomeomorph '' (Subtype.val ⁻¹' K)))) :
    ν = α.canonicalVol hα μR := by
  by_cases hM : Nonempty M
  · obtain ⟨p, c, huniv⟩ := exists_countable_chart_cover α hα hM; ext S hS
    refine measure_eq_of_disjointed_cover (fun k ↦ (c k).isOpen_dom.measurableSet) huniv hS
      (subset_univ S) fun n ↦ ?_
    have hsub : S ∩ disjointed (fun k ↦ (c k).dom) n ⊆ (c n).dom :=
      inter_subset_right.trans (disjointed_subset _ n)
    rw [hν (p n) (c n) _ hsub (hS.inter (.disjointed (fun k ↦ (c k).isOpen_dom.measurableSet) n)),
      canonicalVol_chart_apply α hα μR (c n) hsub]
  · have : IsEmpty M := not_nonempty_iff.mp hM; ext S _; simp [eq_empty_of_isEmpty S]

/-- Scaling the right-Haar measure `μR` by `c : ℝ≥0` scales `canonicalVol` by `c`. -/
@[simp, grind =] theorem canonicalVol_smul (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] (c : ℝ≥0) :
    α.canonicalVol hα (c • μR) = c • α.canonicalVol hα μR :=
  (eq_canonicalVol_of_chart_eq α hα (c • μR) (c • α.canonicalVol hα μR) fun _ ch K hK _ ↦ by
    simp [canonicalVol_chart_apply α hα μR ch hK]).symm

/-- When `M` is nonempty and `μR` is open-positive, `α.canonicalVol hα μR Set.univ > 0`. -/
theorem canonicalVol_univ_pos_of_nonempty (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR] [Nonempty M] :
    0 < α.canonicalVol hα μR univ := by
  obtain ⟨p⟩ := ‹Nonempty M›; obtain ⟨c⟩ := hα p
  refine lt_of_lt_of_le ?_ (measure_mono (subset_univ c.dom))
  rw [canonicalVol_chart_apply_act α hα μR c Subset.rfl,
    show {g : G | g ∈ c.rng ∧ α.act g p ∈ c.dom} = c.rng from
      Set.ext fun _ ↦ ⟨And.left, fun hg ↦ ⟨hg, c.act_mem_dom hg⟩⟩]
  exact c.isOpen_rng.measure_pos μR ⟨1, c.one_mem_rng⟩
end CanonicalVolCore
/-- For `G` acting on itself by left multiplication, `canonicalVol` recovers `μR`. -/
@[simp, grind =] theorem canonicalVol_ofMulAction_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μR : Measure G) [μR.IsMulRightInvariant] :
    (ofMulAction G G).canonicalVol (isHomogeneous_ofMulAction_self G) μR = μR := by
  refine (eq_canonicalVol_of_chart_eq (ofMulAction G G) (isHomogeneous_ofMulAction_self G)
    μR μR fun p c K hK _ ↦ ?_).symm
  rw [← chartMeasure_apply, chartMeasure_apply_subset c μR hK,
    show {g : G | g ∈ c.rng ∧ (ofMulAction G G).act g p ∈ K} = (· * p) ⁻¹' K from Set.ext fun g ↦
      ⟨And.right, fun hgp ↦ ⟨by
        have hact := c.act_apply_toHomeomorph ⟨g * p, hK hgp⟩
        simp only [act_ofMulAction, smul_eq_mul] at hact
        exact (mul_right_cancel hact) ▸ (c.toHomeomorph ⟨g * p, hK hgp⟩).2, hgp⟩⟩,
    measure_preimage_mul_right]
section CanonicalVolLocallyCompact
variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
/-- The canonical measure `α.canonicalVol hα μR` is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_canonicalVol (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μR] :
    IsFiniteMeasureOnCompacts (α.canonicalVol hα μR) where
  lt_top_of_isCompact K hK := by
    have hchart : ∀ p : M, ∃ c' : α.Chart p, α.canonicalVol hα μR c'.dom < ⊤ := fun p ↦ by
      obtain ⟨c⟩ := hα p
      obtain ⟨KG, hKG_comp, h1KG, hKG_sub⟩ := exists_compact_subset c.isOpen_rng c.one_mem_rng
      let c' := c.restrict isOpen_interior h1KG (interior_subset.trans hKG_sub)
      refine ⟨c', ?_⟩; rw [canonicalVol_chart_apply_act α hα μR c' Subset.rfl]
      exact (measure_mono (s := {g : G | g ∈ c'.rng ∧ α.act g p ∈ c'.dom}) (t := KG)
        fun _ h ↦ interior_subset h.1).trans_lt hKG_comp.measure_lt_top
    choose c' hc' using hchart
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p ↦ (c' p).dom) (fun p ↦ (c' p).isOpen_dom)
      fun p _ ↦ mem_iUnion.mpr ⟨p, (c' p).mem_dom⟩
    exact (measure_mono ht).trans_lt
      ((measure_biUnion_finset_le t _).trans_lt (ENNReal.sum_lt_top.mpr fun p _ ↦ hc' p))

/-- If `G` is non-discrete, then the canonical volume of every singleton in `M` is zero. -/
theorem canonicalVol_singleton_eq_zero [T2Space G] (hnd : ¬ DiscreteTopology G)
    (α : PartialLeftAction G M) (hα : α.IsHomogeneous) (μR : Measure G)
    [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR] [IsFiniteMeasureOnCompacts μR]
    (p : M) : α.canonicalVol hα μR {p} = 0 := by
  have hne : (𝓝[≠] (1 : G)).NeBot := by
    rw [nhdsWithin_neBot]; intro s hs; by_contra h; rw [not_nonempty_iff_eq_empty] at h
    have hopen : IsOpen {(1 : G)} := isOpen_iff_mem_nhds.mpr <| by
      rintro _ rfl; exact Filter.mem_of_superset hs fun y hy ↦ by_contra fun hy1 ↦
        notMem_empty y (h ▸ ⟨hy, hy1⟩)
    exact hnd (discreteTopology_iff_isOpen_singleton.mpr fun g ↦ by
      rw [show ({g} : Set G) = (g⁻¹ * ·) ⁻¹' {(1 : G)} by ext; simp [eq_comm]]
      exact hopen.preimage (continuous_const_mul g⁻¹))
  have : μR.inv.IsHaarMeasure := {}; obtain ⟨c⟩ := hα p
  rw [canonicalVol_chart_apply_act α hα μR c (singleton_subset_iff.mpr c.mem_dom),
    show {g : G | g ∈ c.rng ∧ α.act g p ∈ ({p} : Set M)} = {1} from Set.ext fun g ↦
      ⟨fun ⟨hg, hgp⟩ ↦ c.injOn_act_rng hg c.one_mem_rng
        ((mem_singleton_iff.mp hgp).trans (α.act_one p).symm),
       fun hg ↦ hg ▸ ⟨c.one_mem_rng, α.act_one p⟩⟩]
  simpa only [Measure.inv_apply, inv_singleton, inv_one] using measure_singleton (μ := μR.inv) 1

/-- Under non-discrete `G`, `α.canonicalVol hα μR` is atomless (`MeasureTheory.IsAtomless`). -/
theorem isAtomless_canonicalVol [T2Space G] [T2Space M] (hnd : ¬ DiscreteTopology G)
    (α : PartialLeftAction G M) (hα : α.IsHomogeneous) (μR : Measure G)
    [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR] [IsFiniteMeasureOnCompacts μR] :
    IsAtomless (α.canonicalVol hα μR) := by
  let μ := α.canonicalVol hα μR; have : LocallyCompactSpace M := hα.locallyCompactSpace
  refine isAtomless_iff_forall_not_isAtom.mpr fun A hA ↦ ?_
  obtain ⟨E, hEm, hEA, hEpos, hEfin⟩ :=
    Measure.exists_subset_measure_lt_top hA.measurableSet hA.pos
  have hAE : μ E = μ A := (hA.measure_eq_zero_or_eq hEA).resolve_left hEpos.ne'
  let B := TopologicalSpace.countableBasis M
  have : Countable B := (TopologicalSpace.countable_countableBasis M).to_subtype
  let D : B → Set M := fun b ↦
    @ite (Set M) (μ (E ∩ b.1) = 0) (Classical.propDecidable _) (E ∩ b.1) (E \ b.1)
  have hU0 : μ (⋃ b : B, D b) = 0 := measure_iUnion_null fun b ↦ by
    have hbm := (TopologicalSpace.isOpen_of_mem_countableBasis b.2).measurableSet
    dsimp only [D]; split_ifs with h0
    · exact h0
    · rw [show E \ b.1 = E \ (E ∩ b.1) by ext; simp,
        measure_sdiff inter_subset_left (hEm.inter hbm).nullMeasurableSet
          ((measure_mono inter_subset_left).trans_lt hEfin).ne,
        ((hA.measure_eq_zero_or_eq (inter_subset_left.trans hEA)).resolve_left h0).trans hAE.symm,
        tsub_self]
  let S : Set M := E \ ⋃ b : B, D b
  have hS_pos : 0 < μ S := by
    have hle : μ E ≤ μ S + μ (⋃ b : B, D b) :=
      (measure_mono (subset_sdiff_union E _)).trans (measure_union_le S _)
    rw [hU0, add_zero] at hle; exact hEpos.trans_le hle
  obtain ⟨x, hx⟩ := (nonempty_iff_ne_empty (s := S)).mpr fun h0 ↦ by simp [h0] at hS_pos
  have hS_sub : S ⊆ {x} := fun y hy ↦ by_contra fun hyx ↦ by
    obtain ⟨U₀, hU₀B, hxU₀, hU₀_sub⟩ :=
      (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open
        (fun h ↦ hyx (mem_singleton_iff.mp h).symm) isOpen_compl_singleton
    let b : B := ⟨U₀, hU₀B⟩
    have hxD : x ∉ D b := fun h ↦ hx.2 (mem_iUnion.mpr ⟨b, h⟩)
    have hyD : y ∉ D b := fun h ↦ hy.2 (mem_iUnion.mpr ⟨b, h⟩)
    dsimp only [D] at hxD hyD; split_ifs at hxD hyD
    · exact hxD ⟨hx.1, hxU₀⟩
    · exact hyD ⟨hy.1, fun hyU₀ ↦ hU₀_sub hyU₀ rfl⟩
  exact hS_pos.not_ge
    ((measure_mono hS_sub).trans_eq (α.canonicalVol_singleton_eq_zero hnd hα μR x))
end CanonicalVolLocallyCompact
section LocalMeasurePreservation
variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
private theorem rightHaar_image_conj (μR : Measure G) [μR.IsMulRightInvariant]
    [Measure.IsOpenPosMeasure μR] [IsFiniteMeasureOnCompacts μR] (g : G) (E : Set G) :
    μR ((fun u ↦ g * u * g⁻¹) '' E) = (Measure.modularCharacter g : ℝ≥0∞) * μR E := by
  rw [show (fun u ↦ g * u * g⁻¹) '' E = (· * g⁻¹) '' ((g * ·) '' E) from Set.ext fun _ ↦
    ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨g * u, ⟨u, hu, rfl⟩, rfl⟩,
     by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩⟩,
    measure_image_mul_right_eq_self μR _ g⁻¹]
  let ν : Measure G := μR.inv; have : ν.IsHaarMeasure := {}; have : ν.Regular := inferInstance
  rw [show μR ((g * ·) '' E) = ν ((g * ·) '' E)⁻¹ by simp [ν],
    show ((g * ·) '' E)⁻¹ = (· * g) ⁻¹' E⁻¹ from Set.ext fun y ↦
      ⟨by rintro ⟨x, hx, hEq⟩; have h := congrArg Inv.inv hEq; simp only [mul_inv_rev, inv_inv] at h
          simpa [show y * g = x⁻¹ by rw [← h, mul_assoc, inv_mul_cancel, mul_one]] using hx,
       fun hy ↦ ⟨g⁻¹ * y⁻¹, by simpa using hy, by simp [mul_inv_cancel_left]⟩⟩,
    Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular ν g E⁻¹,
    show ν E⁻¹ = μR E by simp [ν]]
variable [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
private theorem exists_local_conj_vol_nbhd (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
    [IsFiniteMeasureOnCompacts μR] (g : G) {x : M} (hx : x ∈ α.sliceDom g) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ α.sliceDom g ∧ ∀ S : Set M, S ⊆ V →
      α.canonicalVol hα μR (α.act g '' S) =
        (Measure.modularCharacter g : ℝ≥0∞) * α.canonicalVol hα μR S := by
  let y : M := α.act g x; obtain ⟨c₁⟩ := hα x; obtain ⟨c₂⟩ := hα y; let conj := fun u ↦ g * u * g⁻¹
  let W₃ := {u : G | (g, α.act u x) ∈ α.dom}; let W₄ := {u : G | (g * u, x) ∈ α.dom}
  have hW₃_open : IsOpen (c₁.rng ∩ W₃) := by
    rw [show c₁.rng ∩ W₃ =
        Subtype.val '' ((fun u : c₁.rng ↦ (g, (c₁.toHomeomorph.symm u : M))) ⁻¹' α.dom) from
      Set.ext fun u ↦ ⟨fun hu ↦ ⟨⟨u, hu.1⟩, show (g, (c₁.toHomeomorph.symm ⟨u, hu.1⟩ : M)) ∈ α.dom
        by rw [c₁.symm_eq u hu.1]; exact hu.2, rfl⟩,
        by rintro ⟨u', hu'', rfl⟩; exact ⟨u'.2, show (g, α.act u'.1 x) ∈ α.dom by
          rw [← c₁.symm_eq u'.1 u'.2]; exact hu''⟩⟩]
    exact c₁.isOpen_rng.isOpenMap_subtype_val _ (α.isOpen_dom.preimage ((continuous_const
      (y := g)).prodMk (continuous_subtype_val.comp c₁.toHomeomorph.symm.continuous)))
  let W : Set G := (c₁.rng ∩ W₃) ∩ (conj ⁻¹' c₂.rng ∩ W₄)
  have hW_open : IsOpen W := hW₃_open.inter
    ((c₂.isOpen_rng.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter
      (α.isOpen_dom.preimage ((continuous_const_mul g).prodMk continuous_const)))
  have hgx : (g, x) ∈ α.dom := hx
  have h1W : (1 : G) ∈ W :=
    ⟨⟨c₁.one_mem_rng, by simpa only [W₃, mem_ofPred_eq, α.act_one] using hgx⟩,
      by simpa only [conj, mem_preimage, mul_one, mul_inv_cancel] using c₂.one_mem_rng,
      by simpa only [W₄, mem_ofPred_eq, mul_one] using hgx⟩
  have hW_conj : ∀ u ∈ W, α.act g (α.act u x) = α.act (conj u) y := fun u huW ↦ by
    have hgu : conj u * g = g * u := by simp [conj, mul_assoc]
    have h2 := α.act_mul hx (c₂.act_mem _ huW.2.1) (hgu.symm ▸ huW.2.2)
    rw [hgu] at h2; exact (α.act_mul (c₁.act_mem u huW.1.1) huW.1.2 huW.2.2).trans h2.symm
  refine ⟨(fun u ↦ α.act u x) '' W, c₁.isOpen_image_act hW_open fun _ huW ↦ huW.1.1,
    ⟨1, h1W, α.act_one x⟩, fun _ ⟨u, huW, hEq⟩ ↦ hEq ▸ huW.1.2, fun S hSV ↦ ?_⟩
  let E : Set G := {u : G | u ∈ W ∧ α.act u x ∈ S}
  have h1_set : {u : G | u ∈ c₁.rng ∧ α.act u x ∈ S} = E := Set.ext fun u ↦
    ⟨fun ⟨hu₁, huS⟩ ↦ by obtain ⟨v, hvW, hv_eq⟩ := hSV huS
                         exact ⟨(c₁.injOn_act_rng hu₁ hvW.1.1 hv_eq.symm) ▸ hvW, huS⟩,
     fun ⟨huW, huS⟩ ↦ ⟨huW.1.1, huS⟩⟩
  have h2_set : {v : G | v ∈ c₂.rng ∧ α.act v y ∈ α.act g '' S} = conj '' E := Set.ext fun v ↦
    ⟨by rintro ⟨hv₂, z, hzS, hzv⟩; obtain ⟨u, huW, rfl⟩ := hSV hzS; dsimp only at hzv
        exact ⟨u, ⟨huW, hzS⟩, (c₂.injOn_act_rng hv₂ huW.2.1 (hzv.symm.trans (hW_conj u huW))).symm⟩,
     by rintro ⟨u, ⟨huW, huS⟩, rfl⟩; exact ⟨huW.2.1, α.act u x, huS, hW_conj u huW⟩⟩
  have hS₁ : S ⊆ c₁.dom := fun _ hz ↦ by obtain ⟨_, h, rfl⟩ := hSV hz; exact c₁.act_mem_dom h.1.1
  have hS₂ : α.act g '' S ⊆ c₂.dom := by
    rintro _ ⟨_, hzS, rfl⟩; obtain ⟨u, h, rfl⟩ := hSV hzS
    dsimp only; exact hW_conj u h ▸ c₂.act_mem_dom h.2.1
  rw [canonicalVol_chart_apply_act α hα μR c₁ hS₁, canonicalVol_chart_apply_act α hα μR c₂ hS₂,
    h1_set, h2_set, rightHaar_image_conj]

/-- For `K ⊆ α.sliceDom g`, acting by `g` scales `canonicalVol` by `Measure.modularCharacter g`. -/
theorem canonicalVol_act_image_eq_smul (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
    [IsFiniteMeasureOnCompacts μR] (g : G) {K : Set M} (hK : K ⊆ α.sliceDom g) :
    α.canonicalVol hα μR (α.act g '' K) =
      (Measure.modularCharacter g : ℝ≥0∞) * α.canonicalVol hα μR K := by
  let U : Set M := α.sliceDom g; rcases eq_empty_or_nonempty U with hU_empty | hU_ne
  · simp [eq_empty_of_subset hK hU_empty]
  let μ := α.canonicalVol hα μR
  have hemb₁ := MeasurableEmbedding.subtype_coe (α.isOpen_sliceDom g).measurableSet
  have hemb₂ : MeasurableEmbedding ((α.act g) ∘ (Subtype.val : U → M)) :=
    (MeasurableEmbedding.subtype_coe (α.isOpen_sliceDom g⁻¹).measurableSet).comp
      (α.sliceHomeomorph g).toMeasurableEquiv.measurableEmbedding
  let ν₁ : Measure U := μ.comap ((α.act g) ∘ Subtype.val)
  let ν₂ : Measure U := Measure.modularCharacter g • μ.comap Subtype.val
  choose V hV_open hxV _ hV_eq using fun x : U ↦ exists_local_conj_vol_nbhd α hα μR g x.2
  obtain ⟨f, hf⟩ := exists_countable_subcover
    (hU_ne.to_subtype.elim fun x ↦ ⟨x, mem_univ x⟩) (fun x : U ↦ Subtype.val ⁻¹' V x)
    (fun x ↦ (hV_open x).preimage continuous_subtype_val)
    (eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  have hν_eq : ν₁ = ν₂ := by
    ext S hS; refine measure_eq_of_disjointed_cover
      (fun n ↦ ((hV_open (f n)).preimage continuous_subtype_val).measurableSet) hf hS
      (subset_univ S) fun n ↦ ?_
    dsimp only [ν₁, ν₂]; rw [hemb₂.comap_apply, image_comp, smul_apply, ENNReal.smul_def,
      smul_eq_mul, hemb₁.comap_apply]
    exact hV_eq (f n) _ (by rintro _ ⟨x, hx, rfl⟩; exact disjointed_subset _ n hx.2)
  have hval := congrArg (fun ν : Measure U ↦ ν (Subtype.val ⁻¹' K)) hν_eq
  dsimp only [ν₁, ν₂] at hval; rw [hemb₂.comap_apply, image_comp, smul_apply, ENNReal.smul_def,
    smul_eq_mul, hemb₁.comap_apply, Subtype.image_preimage_coe, inter_eq_right.mpr hK] at hval
  exact hval

/-- Local measure preservation: if `Measure.modularCharacter g = 1`, `α.act g` preserves volume. -/
theorem canonicalVol_act_image (α : PartialLeftAction G M) (hα : α.IsHomogeneous)
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
    [IsFiniteMeasureOnCompacts μR] {g : G} (hg : Measure.modularCharacter g = 1)
    {K : Set M} (hK : K ⊆ α.sliceDom g) :
    α.canonicalVol hα μR (α.act g '' K) = α.canonicalVol hα μR K := by
  rw [canonicalVol_act_image_eq_smul α hα μR g hK, hg, ENNReal.coe_one, one_mul]
end LocalMeasurePreservation
end CanonicalMeasure
end PartialLeftAction

/-! ### 4. Bundled Homogeneous Local $G$-Spaces -/

section BundledLocalGSpace
universe u v

/-- A bundled nonempty second-countable Hausdorff Borel space `carrier` equipped with a
homogeneous partial left-action of a topological group `G`. -/
structure LocalGSpace (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The underlying point carrier of the local `G`-space. -/
  carrier : Type v
  /-- Topological structure on `carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- Hausdorff separation on `carrier`. -/
  [t2Space : T2Space carrier]
  /-- Second-countable topology on `carrier`. -/
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- Measurable structure on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Borel compatibility on `carrier`. -/
  [borelSpace : BorelSpace carrier]
  /-- The partial left-action of `G` on `carrier`. -/
  action : PartialLeftAction G carrier
  /-- Homogeneity of `action` (every point admits a centered chart). -/
  isHomogeneous : action.IsHomogeneous
  /-- Nonemptiness of `carrier`. -/
  nonempty : Nonempty carrier

attribute [instance] LocalGSpace.topologicalSpace LocalGSpace.t2Space
  LocalGSpace.secondCountableTopology LocalGSpace.measurableSpace LocalGSpace.borelSpace
  LocalGSpace.nonempty
/-- Coercion from a `LocalGSpace G` to its underlying carrier type. -/
instance instCoeSortLocalGSpace {G : Type u} [Group G] [TopologicalSpace G] :
    CoeSort (LocalGSpace.{u, v} G) (Type v) := ⟨LocalGSpace.carrier⟩

namespace LocalGSpace
section BasicAPI
variable {G : Type u} [Group G] [TopologicalSpace G] (M : LocalGSpace.{u, v} G)
/-- Every `LocalGSpace G` over a locally compact group `G` is locally compact. -/
instance instLocallyCompactSpace [LocallyCompactSpace G] : LocallyCompactSpace M :=
  M.isHomogeneous.locallyCompactSpace

/-- The open domain `M.dom ⊆ G × M` of the partial action on `M`. -/
def dom : Set (G × M) := M.action.dom

/-- Definitional unfolding of `LocalGSpace.dom`. -/
theorem dom_def : M.dom = M.action.dom := rfl

/-- The partial action map `G → M → M` of `M`. -/
def act : G → M → M := M.action.act

/-- Definitional unfolding of `LocalGSpace.act`. -/
theorem act_def : M.act = M.action.act := rfl

@[simp, grind =] theorem act_one (p : M) : M.act 1 p = p := M.action.act_one p

/-- The open slice domain `{p : M | (g, p) ∈ M.dom}` of points on which `g` acts. -/
def sliceDom (g : G) : Set M := M.action.sliceDom g

/-- Definitional unfolding of `LocalGSpace.sliceDom`. -/
theorem sliceDom_def (g : G) : M.sliceDom g = M.action.sliceDom g := rfl

@[simp, grind =] theorem mem_sliceDom {g : G} {p : M} : p ∈ M.sliceDom g ↔ (g, p) ∈ M.dom := Iff.rfl

/-- Each slice domain `M.sliceDom g` is open in `M`. -/
theorem isOpen_sliceDom (g : G) : IsOpen (M.sliceDom g) := M.action.isOpen_sliceDom g

@[simp, grind =] theorem sliceDom_one : M.sliceDom 1 = univ := M.action.sliceDom_one
end BasicAPI

section VolumeAPI
variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] (M : LocalGSpace.{u, v} G)
/-- The canonical Borel volume measure on `M` induced by a right-Haar measure `μR` on `G`. -/
noncomputable def vol (μR : Measure G) : Measure M := M.action.canonicalVol M.isHomogeneous μR

/-- Definitional unfolding of `LocalGSpace.vol`. -/
theorem vol_def (μR : Measure G) : M.vol μR = M.action.canonicalVol M.isHomogeneous μR := rfl
variable [IsTopologicalGroup G] [BorelSpace G]
/-- The total canonical volume `M.vol μR Set.univ` of any `LocalGSpace` is strictly positive. -/
theorem vol_univ_pos (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR] :
    0 < M.vol μR univ := M.action.canonicalVol_univ_pos_of_nonempty M.isHomogeneous μR

/-- For locally compact `G`, `M.vol μR` is finite on compact subsets of `M`. -/
instance isFiniteMeasureOnCompacts_vol [LocallyCompactSpace G] (μR : Measure G)
    [μR.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μR] :
    IsFiniteMeasureOnCompacts (M.vol μR) :=
  M.action.isFiniteMeasureOnCompacts_canonicalVol M.isHomogeneous μR

/-- When `G` is locally compact, Hausdorff, and non-discrete, `M.vol μR` is atomless. -/
theorem isAtomless_vol [LocallyCompactSpace G] [T2Space G] (hnd : ¬ DiscreteTopology G)
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
    [IsFiniteMeasureOnCompacts μR] : IsAtomless (M.vol μR) :=
  M.action.isAtomless_canonicalVol hnd M.isHomogeneous μR

/-- Acting by `g` on `K ⊆ M.sliceDom g` scales `M.vol μR` by `Measure.modularCharacter g`. -/
theorem vol_act_image_eq_smul [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
    [IsFiniteMeasureOnCompacts μR] (g : G) {K : Set M} (hK : K ⊆ M.sliceDom g) :
    M.vol μR (M.act g '' K) = (Measure.modularCharacter g : ℝ≥0∞) * M.vol μR K :=
  M.action.canonicalVol_act_image_eq_smul M.isHomogeneous μR g hK

/-- Local measure preservation: if `Measure.modularCharacter g = 1`, `M.act g` preserves `M.vol`. -/
theorem vol_act_image [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
    [IsFiniteMeasureOnCompacts μR] {g : G} (hg : Measure.modularCharacter g = 1)
    {K : Set M} (hK : K ⊆ M.sliceDom g) : M.vol μR (M.act g '' K) = M.vol μR K :=
  M.action.canonicalVol_act_image M.isHomogeneous μR hg hK
end VolumeAPI

section OfGroup
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
/-- Any second-countable Hausdorff Borel topological group `G` forms a `LocalGSpace.{u, u} G`
via left multiplication `PartialLeftAction.ofMulAction G G`. -/
def ofGroup : LocalGSpace.{u, u} G :=
  { carrier := G, action := PartialLeftAction.ofMulAction G G
    isHomogeneous := PartialLeftAction.isHomogeneous_ofMulAction_self G, nonempty := ⟨1⟩ }

@[simp, grind =] theorem action_ofGroup : (ofGroup G).action = PartialLeftAction.ofMulAction G G :=
  rfl

@[simp, grind =] theorem dom_ofGroup : (ofGroup G).dom = univ := rfl

@[simp, grind =] theorem act_ofGroup (g x : G) : (ofGroup G).act g x = g * x := rfl

@[simp, grind =] theorem sliceDom_ofGroup (g : G) : (ofGroup G).sliceDom g = univ := rfl

@[simp, grind =] theorem vol_ofGroup (μR : Measure G) [μR.IsMulRightInvariant] :
    (ofGroup G).vol μR = μR := PartialLeftAction.canonicalVol_ofMulAction_self μR
end OfGroup
end LocalGSpace
end BundledLocalGSpace

/-! ### 5. Positive and Negative Witnesses for Partial Left Actions and Homogeneity -/

noncomputable section PartialActionWitnesses
namespace PartialLeftAction
/-- Global additive translation of `Multiplicative ℝ` on `ℝ` as a `PartialLeftAction`. -/
def realAddAction : PartialLeftAction (Multiplicative ℝ) ℝ :=
  { dom := univ, isOpen_dom := isOpen_univ, act := fun g x ↦ g.toAdd + x
    continuousOn_act := ((continuous_toAdd.comp continuous_fst).add continuous_snd).continuousOn
    dom_one := fun _ ↦ mem_univ _, act_one := fun _ ↦ by simp
    dom_inv := fun _ ↦ mem_univ _, act_inv := fun {_ _} _ ↦ by simp
    act_mul := fun {_ _ _} _ _ _ ↦ by simp [add_assoc] }

/-- Non-global homogeneous partial left-action restricting `realAddAction` to `(0, 1)`. -/
def unitIntervalPartialAction : PartialLeftAction (Multiplicative ℝ) (Ioo (0 : ℝ) 1) :=
  realAddAction.restrictOpen isOpen_Ioo

@[simp, grind =] theorem dom_unitIntervalPartialAction : unitIntervalPartialAction.dom =
    {p : Multiplicative ℝ × Ioo (0 : ℝ) 1 | p.1.toAdd + (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  ext; simp [unitIntervalPartialAction, realAddAction]

@[simp, grind =] theorem act_unitIntervalPartialAction_coe {g : Multiplicative ℝ}
    {p : Ioo (0 : ℝ) 1} (hp : g.toAdd + (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (unitIntervalPartialAction.act g p : ℝ) = g.toAdd + (p : ℝ) := by
  rw [unitIntervalPartialAction, act_restrictOpen_coe _ isOpen_Ioo ⟨mem_univ _, hp⟩]; rfl

/-- `unitIntervalPartialAction` is homogeneous on `(0, 1)`. -/
theorem isHomogeneous_unitIntervalPartialAction : unitIntervalPartialAction.IsHomogeneous := by
  intro p; let O : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Ioo (-p.1) (1 - p.1)
  have hmem_O : ∀ q : Ioo (0 : ℝ) 1, Multiplicative.ofAdd (q.1 - p.1) ∈ O := fun q ↦
    ⟨by simp [q.2.1], by simp [q.2.2]⟩
  have hact_mem : ∀ g ∈ O, (g, p) ∈ unitIntervalPartialAction.dom := fun g hg ↦ by
    simp only [dom_unitIntervalPartialAction, mem_ofPred_eq, mem_Ioo]
    exact ⟨by linarith [hg.1], by linarith [hg.2]⟩
  have hact_val : ∀ g : O, (unitIntervalPartialAction.act g.1 p : ℝ) = g.1.toAdd + p.1 := fun g ↦ by
    have h := hact_mem g.1 g.2; rw [dom_unitIntervalPartialAction, mem_ofPred_eq] at h
    exact act_unitIntervalPartialAction_coe h
  refine ⟨⟨univ, O,
    { toFun := fun q ↦ ⟨Multiplicative.ofAdd (q.1.1 - p.1), hmem_O q.1⟩
      invFun := fun g ↦ ⟨unitIntervalPartialAction.act g.1 p, mem_univ _⟩
      left_inv := fun q ↦ Subtype.ext <| Subtype.ext <| by
        dsimp only; rw [hact_val ⟨Multiplicative.ofAdd (q.1.1 - p.1), hmem_O q.1⟩]; simp
      right_inv := fun g ↦ Subtype.ext (by dsimp only; rw [hact_val g]; simp)
      continuous_toFun := continuous_induced_rng.mpr <| continuous_ofAdd.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
      continuous_invFun := continuous_induced_rng.mpr <|
        Continuous.subtype_mk (f := fun g : O ↦ (unitIntervalPartialAction.act g.1 p : ℝ))
          (by rw [funext hact_val]
              exact (continuous_toAdd.comp continuous_subtype_val).add continuous_const)
          fun g ↦ (unitIntervalPartialAction.act g.1 p).2 },
    isOpen_univ, isOpen_Ioo.preimage continuous_toAdd, mem_univ p,
    ⟨by simp [p.2.1], by simp [p.2.2]⟩, hact_mem, fun _ _ ↦ rfl⟩⟩

/-- `unitIntervalPartialAction` is genuinely partial (not global). -/
theorem not_global_unitIntervalPartialAction :
    ∃ (g : Multiplicative ℝ) (p : Ioo (0 : ℝ) 1), (g, p) ∉ unitIntervalPartialAction.dom := by
  refine ⟨Multiplicative.ofAdd 1, ⟨1 / 2, by norm_num⟩, ?_⟩
  simp only [dom_unitIntervalPartialAction, mem_ofPred_eq, toAdd_ofAdd, mem_Ioo]; norm_num

/-- Trivial global action of `Circle` on itself, witnessing failure of homogeneity. -/
def trivialCircleAction : PartialLeftAction Circle Circle :=
  { dom := univ, isOpen_dom := isOpen_univ, act := fun _ p ↦ p
    continuousOn_act := continuous_snd.continuousOn, dom_one := fun _ ↦ mem_univ _
    act_one := fun _ ↦ rfl, dom_inv := fun _ ↦ mem_univ _, act_inv := fun _ ↦ rfl
    act_mul := fun _ _ _ ↦ rfl }

/-- `trivialCircleAction` is not homogeneous. -/
theorem not_isHomogeneous_trivialCircleAction : ¬ trivialCircleAction.IsHomogeneous := by
  intro hα; obtain ⟨c⟩ := hα 1
  have hsub : c.rng = {1} := Subset.antisymm
    (fun g hg ↦ mem_singleton_iff.mpr (c.injOn_act_rng hg c.one_mem_rng rfl))
    (singleton_subset_iff.mpr c.one_mem_rng)
  have hcl : IsClopen (Circle.exp ⁻¹' {(1 : Circle)}) :=
    ⟨isClosed_singleton.preimage Circle.exp.continuous,
      (hsub ▸ c.isOpen_rng).preimage Circle.exp.continuous⟩
  exact Circle.exp_pi_ne_one (mem_singleton_iff.mp
    (show Real.pi ∈ Circle.exp ⁻¹' {(1 : Circle)} by rw [hcl.eq_univ ⟨0, by simp⟩]; trivial))
end PartialLeftAction
end PartialActionWitnesses

end
