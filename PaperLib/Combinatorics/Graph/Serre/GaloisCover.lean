module

public import PaperLib.Combinatorics.Graph.Serre.Cover
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.DerivedCovering
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.OrbitRigidity.QuotientGain
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.GroupTheory.GraphOfGroups.PathGroup

import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Deck Transformations, Galois Covers, and Voltage Connectedness of Serre Graphs

This module develops deck transformation groups, Galois coverings, intermediate orbit-quotient
subcovers, normal subgroup Galois descent, voltage realization of arbitrary Galois covers,
antisymmetric orientation voltage extension, group pushforward functoriality of derived voltage
graphs, and monodromy / spanning-tree chord connectedness criteria for Serre graphs
(`TauCeti.SerreGraph`).

## Main declarations

* **Deck transformations, Galois covers, normal subcover descent, and voltage realization**:
  `TauCeti.SerreGraph.Hom.deckSubgroup`, `TauCeti.SerreGraph.Hom.IsGaloisCover`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.existsUnique_deck_of_mapV_eq`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.card_deckSubgroup_eq_degree`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.subcoverGraph`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.subcoverTopHom`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.subcoverBotHom`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.subcoverTopDeckMulEquiv`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.subcoverBotDeckMulEquiv`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.exists_derivedGraph_iso`.
* **Orientation voltage extension, functoriality, and voltage connectedness**:
  `TauCeti.SerreGraph.extendVoltage`, `TauCeti.SerreGraph.isGainAssignment_extendVoltage`,
  `TauCeti.SerreGraph.isCover_derivedProj`, `TauCeti.SerreGraph.isGaloisCover_derivedProj`,
  `TauCeti.SerreGraph.derivedDeckMulEquiv`, `TauCeti.SerreGraph.derivedMapHom`,
  `TauCeti.SerreGraph.isCover_derivedMapHom`, `TauCeti.SerreGraph.isGaloisCover_derivedMapHom`,
  `TauCeti.SerreGraph.derivedMapKerDeckMulEquiv`,
  `TauCeti.SerreGraph.derivedGraph_connected_iff_surjective_lift`,
  `TauCeti.SerreGraph.closure_range_lift_loop_eq_top_iff_connected`.
-/

@[expose] public section

universe u v w x z

namespace TauCeti.SerreGraph

/-! ### Part A: Deck transformations, Galois covers, normal subcover descent, and realization -/

section GaloisCover

variable {Y : SerreGraph.{u, v}} {X : SerreGraph.{w, x}}

/-- The subgroup `Aut_f(Y/X) ≤ Y.Aut` of deck transformations commuting with `f : Y.Hom X`. -/
def Hom.deckSubgroup (f : Y.Hom X) : Subgroup Y.Aut where
  carrier := {σ : Y.Aut | Hom.comp f σ.toHom = f}
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    have hmul : (σ₁ * σ₂).toHom = Hom.comp σ₁.toHom σ₂.toHom := Iso.trans_toHom σ₂ σ₁
    change Hom.comp f (σ₁ * σ₂).toHom = f
    rw [hmul, Hom.comp_assoc, h₁, h₂]
  one_mem' := by
    have hone : (1 : Y.Aut).toHom = Hom.id Y := Iso.refl_toHom Y
    change Hom.comp f (1 : Y.Aut).toHom = f
    rw [hone, Hom.comp_id]
  inv_mem' {σ} hσ := by
    change Hom.comp f σ⁻¹.toHom = f
    have hinv : Hom.comp σ.toHom σ⁻¹.toHom = Hom.id Y := Iso.toHom_comp_symm_toHom σ
    calc
      Hom.comp f σ⁻¹.toHom = Hom.comp (Hom.comp f σ.toHom) σ⁻¹.toHom := by rw [hσ]
      _ = Hom.comp f (Hom.comp σ.toHom σ⁻¹.toHom) := (Hom.comp_assoc Y σ⁻¹.toHom σ.toHom f).symm
      _ = f := by rw [hinv, Hom.comp_id]

@[simp, grind =]
theorem Hom.mem_deckSubgroup_iff {f : Y.Hom X} {σ : Y.Aut} :
    σ ∈ f.deckSubgroup ↔ Hom.comp f σ.toHom = f := Iff.rfl

theorem Hom.mapV_smul_of_mem_deckSubgroup {f : Y.Hom X} {σ : Y.Aut} (hσ : σ ∈ f.deckSubgroup)
    (w : Y.V) : f.mapV (σ • w) = f.mapV w := by
  simpa only [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV, ← Aut.smul_vertex_def] using
    congrFun (congrArg Hom.mapV hσ) w

theorem Hom.mapE_smul_of_mem_deckSubgroup {f : Y.Hom X} {σ : Y.Aut} (hσ : σ ∈ f.deckSubgroup)
    (e : Y.E) : f.mapE (σ • e) = f.mapE e := by
  simpa only [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE, ← Aut.smul_dart_def] using
    congrFun (congrArg Hom.mapE hσ) e

/-- For a connected cover `f : Y.Hom X`, `f.deckSubgroup` acts freely on `Y.V`. -/
theorem Hom.IsCover.eq_one_of_mem_deckSubgroup_of_smul_eq {f : Y.Hom X} (hf : f.IsCover)
    (hY : Y.Connected) {σ : Y.Aut} (hσ : σ ∈ f.deckSubgroup) {w : Y.V} (hw : σ • w = w) :
    σ = 1 :=
  hf.aut_eq_of_comp_eq_of_smul_eq hY (hσ.trans f.deckSubgroup.one_mem.symm)
    (hw.trans (one_smul Y.Aut w).symm)

/-- No deck transformation of a cover inverts a dart (`σ • e ≠ Y.rev e`). -/
theorem Hom.IsCover.smul_ne_rev_of_mem_deckSubgroup {f : Y.Hom X} (_hf : f.IsCover)
    {σ : Y.Aut} (hσ : σ ∈ f.deckSubgroup) (e : Y.E) : σ • e ≠ Y.rev e := by
  intro heq
  have hmap := f.mapE_smul_of_mem_deckSubgroup hσ e
  rw [heq, f.map_rev] at hmap
  exact X.rev_ne (f.mapE e) hmap

/-- A morphism `f : Y.Hom X` is a Galois cover if it is a cover, `Y` is connected, and
`f.deckSubgroup` acts transitively on every vertex fiber of `f`. -/
def Hom.IsGaloisCover (f : Y.Hom X) : Prop :=
  f.IsCover ∧ Y.Connected ∧
    ∀ ⦃w₁ w₂ : Y.V⦄, f.mapV w₁ = f.mapV w₂ → ∃ σ ∈ f.deckSubgroup, σ • w₁ = w₂

/-- Definitional unfolding of `TauCeti.SerreGraph.Hom.IsGaloisCover`. -/
theorem Hom.isGaloisCover_def (f : Y.Hom X) :
    f.IsGaloisCover = (f.IsCover ∧ Y.Connected ∧
      ∀ ⦃w₁ w₂ : Y.V⦄, f.mapV w₁ = f.mapV w₂ → ∃ σ ∈ f.deckSubgroup, σ • w₁ = w₂) := rfl

@[simp, grind =]
theorem Hom.isGaloisCover_iff (f : Y.Hom X) :
    f.IsGaloisCover ↔ f.IsCover ∧ Y.Connected ∧
      ∀ ⦃w₁ w₂ : Y.V⦄, f.mapV w₁ = f.mapV w₂ → ∃ σ ∈ f.deckSubgroup, σ • w₁ = w₂ := Iff.rfl

/-- Every Galois cover is a cover. -/
theorem Hom.IsGaloisCover.isCover {f : Y.Hom X} (hf : f.IsGaloisCover) : f.IsCover := hf.1

/-- The covering graph of a Galois cover is connected. -/
theorem Hom.IsGaloisCover.connected {f : Y.Hom X} (hf : f.IsGaloisCover) : Y.Connected := hf.2.1

/-- The base graph of a Galois cover is connected. -/
theorem Hom.IsGaloisCover.connected_base {f : Y.Hom X} (hf : f.IsGaloisCover) : X.Connected :=
  hf.isCover.connected_of_connected hf.connected

/-- Simple transitivity of the deck group on vertex fibers of a Galois cover. -/
theorem Hom.IsGaloisCover.existsUnique_deck_of_mapV_eq {f : Y.Hom X} (hf : f.IsGaloisCover)
    {w₁ w₂ : Y.V} (hw : f.mapV w₁ = f.mapV w₂) :
    ∃! σ : f.deckSubgroup, σ.1 • w₁ = w₂ := by
  obtain ⟨σ, hσ, hsmul⟩ := hf.2.2 hw
  refine ⟨⟨σ, hσ⟩, hsmul, fun τ hτ_smul ↦ Subtype.ext ?_⟩
  have hτ' : τ.1 • w₁ = w₂ := hτ_smul
  have hfix : (σ⁻¹ * τ.1) • w₁ = w₁ := by rw [mul_smul, hτ', ← hsmul, inv_smul_smul]
  exact eq_of_inv_mul_eq_one (hf.isCover.eq_one_of_mem_deckSubgroup_of_smul_eq hf.connected
    (f.deckSubgroup.mul_mem (f.deckSubgroup.inv_mem hσ) τ.2) hfix) |>.symm

/-- For a Galois cover `f : Y.Hom X`, `Nat.card f.deckSubgroup = f.degree`. -/
theorem Hom.IsGaloisCover.card_deckSubgroup_eq_degree {f : Y.Hom X} (hf : f.IsGaloisCover) :
    Nat.card f.deckSubgroup = f.degree := by
  obtain ⟨⟨v₀⟩, hXpre⟩ := (X.connected_iff).mp hf.connected_base
  obtain ⟨w₀, hw₀⟩ := hf.isCover.mapV_surjective v₀
  rw [← hf.isCover.natCard_fiber_eq_degree hXpre v₀]
  let eqv : f.deckSubgroup ≃ (f.mapV ⁻¹' {v₀}) :=
    Equiv.ofBijective
      (fun σ ↦ ⟨σ.1 • w₀, (f.mapV_smul_of_mem_deckSubgroup σ.2 w₀).trans hw₀⟩)
      ⟨fun σ₁ σ₂ h ↦ by
        have hsmul : σ₁.1 • w₀ = σ₂.1 • w₀ := congrArg Subtype.val h
        exact (hf.existsUnique_deck_of_mapV_eq
          (f.mapV_smul_of_mem_deckSubgroup σ₁.2 w₀).symm).unique rfl hsmul.symm,
      fun ⟨w, hw⟩ ↦ by
        obtain ⟨σ, hσ, _⟩ := hf.existsUnique_deck_of_mapV_eq (hw₀.trans hw.symm)
        exact ⟨σ, Subtype.ext hσ⟩⟩
  exact Nat.card_congr eqv

/-- Action homomorphism `H →* Y.Aut` of a subgroup `H ≤ f.deckSubgroup`. -/
def Hom.deckSubgroupHom (f : Y.Hom X) (H : Subgroup f.deckSubgroup) : H →* Y.Aut :=
  f.deckSubgroup.subtype.comp H.subtype

/-- No element of `H ≤ f.deckSubgroup` inverts a dart of `Y`. -/
theorem Hom.IsGaloisCover.subcover_noInv {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) (h : H) (e : Y.E) :
    f.deckSubgroupHom H h • e ≠ Y.rev e :=
  hf.isCover.smul_ne_rev_of_mem_deckSubgroup h.1.2 e

/-- Freeness of `H ≤ f.deckSubgroup` on `Y.V`. -/
theorem Hom.IsGaloisCover.subcover_free {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) (h : H) (w : Y.V)
    (hw : f.deckSubgroupHom H h • w = w) : h = 1 :=
  Subtype.ext (Subtype.ext (hf.isCover.eq_one_of_mem_deckSubgroup_of_smul_eq hf.connected
    h.1.2 hw))

/-- Intermediate orbit-quotient Serre graph `H \ Y` associated to a subgroup `H ≤ f.deckSubgroup`
of a Galois cover `f : Y.Hom X`. -/
def Hom.IsGaloisCover.subcoverGraph {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) : SerreGraph.{u, v} :=
  Y.orbitQuotientGraph (f.deckSubgroupHom H) (hf.subcover_noInv H)

/-- Upper quotient morphism `q₁ : Y → H \ Y` of an intermediate subcover. -/
def Hom.IsGaloisCover.subcoverTopHom {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) : Y.Hom (hf.subcoverGraph H) :=
  Y.quotientProj (f.deckSubgroupHom H) (hf.subcover_noInv H)

/-- Lower descended morphism `q₂ : H \ Y → X` of an intermediate subcover. -/
def Hom.IsGaloisCover.subcoverBotHom {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) : (hf.subcoverGraph H).Hom X where
  mapV := Quotient.lift f.mapV fun _ _ ⟨h, hh⟩ ↦ by
    rw [← hh]; exact (f.mapV_smul_of_mem_deckSubgroup h.1.2 _).symm
  mapE := Quotient.lift f.mapE fun _ _ ⟨h, hh⟩ ↦ by
    rw [← hh]; exact (f.mapE_smul_of_mem_deckSubgroup h.1.2 _).symm
  map_src := Quotient.ind fun e ↦ f.map_src e
  map_rev := Quotient.ind fun e ↦ f.map_rev e

@[simp, grind =]
theorem Hom.IsGaloisCover.subcoverBotHom_comp_subcoverTopHom {f : Y.Hom X}
    (hf : f.IsGaloisCover) (H : Subgroup f.deckSubgroup) :
    Hom.comp (hf.subcoverBotHom H) (hf.subcoverTopHom H) = f := by
  apply Hom.ext
  · ext w; rw [Hom.comp_mapV, Function.comp_apply]; rfl
  · ext e; rw [Hom.comp_mapE, Function.comp_apply]; rfl

/-- Every element of `H ≤ f.deckSubgroup` acts as a deck transformation of `q₁ : Y → H \ Y`. -/
theorem Hom.IsGaloisCover.mem_subcoverTopHom_deckSubgroup {f : Y.Hom X}
    (hf : f.IsGaloisCover) (H : Subgroup f.deckSubgroup) (h : H) :
    f.deckSubgroupHom H h ∈ (hf.subcoverTopHom H).deckSubgroup := by
  rw [Hom.mem_deckSubgroup_iff]
  apply Hom.ext
  · ext w
    rw [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV, ← Aut.smul_vertex_def,
      Hom.IsGaloisCover.subcoverTopHom, Y.quotientProj_mapV_smul]
  · ext e
    rw [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE, ← Aut.smul_dart_def,
      Hom.IsGaloisCover.subcoverTopHom, Y.quotientProj_mapE_smul]

/-- The upper quotient projection `q₁ : Y → H \ Y` is a Galois cover. -/
theorem Hom.IsGaloisCover.isGaloisCover_subcoverTopHom {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) : (hf.subcoverTopHom H).IsGaloisCover := by
  refine ⟨⟨Y.quotientProj_mapV_surjective _ _, fun w ↦ ⟨fun d hd ↦ ?_, ?_, ?_⟩⟩,
    hf.connected, fun w₁ w₂ hw ↦ ?_⟩
  · exact ((hf.subcoverTopHom H).map_src d).trans (congrArg (hf.subcoverTopHom H).mapV hd)
  · intro d₁ (hd₁ : Y.src d₁ = w) d₂ (hd₂ : Y.src d₂ = w) heq
    obtain ⟨h, hh⟩ := Quotient.exact heq
    have hfix : f.deckSubgroupHom H h • w = w := by
      have hsrc : Y.src (f.deckSubgroupHom H h • d₁) = Y.src d₂ := congrArg Y.src hh
      rwa [Aut.src_smul, hd₁, hd₂] at hsrc
    rw [hf.subcover_free H h w hfix, map_one, one_smul] at hh; exact hh
  · intro e₀ he₀
    obtain ⟨d, rfl⟩ := Y.quotientProj_mapE_surjective _ _ e₀
    obtain ⟨h, hh⟩ := Quotient.exact he₀
    exact ⟨f.deckSubgroupHom H h • d, (Aut.src_smul _ d).trans hh,
      Y.quotientProj_mapE_smul _ _ h d⟩
  · obtain ⟨h, hh⟩ := Quotient.exact hw
    exact ⟨f.deckSubgroupHom H h, hf.mem_subcoverTopHom_deckSubgroup H h, hh⟩

/-- Canonical homomorphism `H →* (hf.subcoverTopHom H).deckSubgroup`. -/
def Hom.IsGaloisCover.subcoverTopDeckHom {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) : H →* (hf.subcoverTopHom H).deckSubgroup where
  toFun h := ⟨f.deckSubgroupHom H h, hf.mem_subcoverTopHom_deckSubgroup H h⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Group isomorphism `H ≃* (hf.subcoverTopHom H).deckSubgroup` for the upper Galois cover. -/
noncomputable def Hom.IsGaloisCover.subcoverTopDeckMulEquiv {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) : H ≃* (hf.subcoverTopHom H).deckSubgroup :=
  MulEquiv.ofBijective (hf.subcoverTopDeckHom H)
    ⟨fun h₁ h₂ hh ↦ by
      obtain ⟨⟨w₀⟩, _⟩ := (Y.connected_iff).mp hf.connected
      have heq_aut : ((hf.subcoverTopDeckHom H h₁) : Y.Aut) =
          ((hf.subcoverTopDeckHom H h₂) : Y.Aut) := congrArg Subtype.val hh
      have hsmul : f.deckSubgroupHom H (h₂⁻¹ * h₁) • w₀ = w₀ := by
        rw [map_mul, map_inv, mul_smul]
        change (f.deckSubgroupHom H h₂)⁻¹ • ((hf.subcoverTopDeckHom H h₁ : Y.Aut) • w₀) = w₀
        rw [heq_aut]; exact inv_smul_smul (f.deckSubgroupHom H h₂) w₀
      exact eq_of_inv_mul_eq_one (hf.subcover_free H _ w₀ hsmul) |>.symm,
    fun ⟨τ, hτ⟩ ↦ by
      obtain ⟨⟨w₀⟩, _⟩ := (Y.connected_iff).mp hf.connected
      have hproj := (hf.subcoverTopHom H).mapV_smul_of_mem_deckSubgroup hτ w₀
      obtain ⟨h, hh⟩ := Quotient.exact hproj.symm
      refine ⟨h, Subtype.ext ?_⟩
      exact (hf.isGaloisCover_subcoverTopHom H).isCover.aut_eq_of_comp_eq_of_smul_eq hf.connected
        ((hf.mem_subcoverTopHom_deckSubgroup H h).trans hτ.symm) hh⟩

/-- For any subgroup `H ≤ f.deckSubgroup`, the descended morphism `q₂ : H \ Y → X` is a cover. -/
theorem Hom.IsGaloisCover.isCover_subcoverBotHom {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) : (hf.subcoverBotHom H).IsCover := by
  have hq₁ := (hf.isGaloisCover_subcoverTopHom H).isCover
  refine ⟨fun v ↦ by
    obtain ⟨w, rfl⟩ := hf.isCover.mapV_surjective v
    exact ⟨(hf.subcoverTopHom H).mapV w, rfl⟩, ?_⟩
  refine Quotient.ind fun w ↦ ⟨fun e₀ he₀ ↦
    ((hf.subcoverBotHom H).map_src e₀).trans (congrArg (hf.subcoverBotHom H).mapV he₀), ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨d₁, hd₁_mem, rfl⟩ := (hq₁.bijOn_outDarts w).surjOn he₁
    obtain ⟨d₂, hd₂_mem, rfl⟩ := (hq₁.bijOn_outDarts w).surjOn he₂
    exact congrArg (hf.subcoverTopHom H).mapE
      ((hf.isCover.bijOn_outDarts w).injOn hd₁_mem hd₂_mem heq)
  · intro e he
    obtain ⟨d, hd_mem, rfl⟩ := (hf.isCover.bijOn_outDarts w).surjOn he
    exact ⟨(hf.subcoverTopHom H).mapE d, (hq₁.bijOn_outDarts w).mapsTo hd_mem, rfl⟩

/-- Descended automorphism of `H \ Y` induced by `σ ∈ f.deckSubgroup` when `H` is normal. -/
def Hom.IsGaloisCover.subcoverBotAut {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) [hN : H.Normal] (σ : f.deckSubgroup) :
    (hf.subcoverGraph H).Aut where
  equivV :=
    { toFun := Quotient.lift (fun w ↦ (hf.subcoverTopHom H).mapV (σ.1 • w)) fun w₁ _ ⟨h, hh⟩ ↦ by
        rw [← hh]
        refine Quotient.sound ⟨⟨σ * h.1 * σ⁻¹, hN.conj_mem h.1 h.2 σ⟩, ?_⟩
        change ((σ.1 * h.1.1 * σ.1⁻¹) * σ.1) • w₁ = (σ.1 * h.1.1) • w₁
        rw [inv_mul_cancel_right]
      invFun := Quotient.lift (fun w ↦ (hf.subcoverTopHom H).mapV (σ.1⁻¹ • w))
        fun w₁ _ ⟨h, hh⟩ ↦ by
          rw [← hh]
          refine Quotient.sound ⟨⟨σ⁻¹ * h.1 * (σ⁻¹)⁻¹, hN.conj_mem h.1 h.2 σ⁻¹⟩, ?_⟩
          change ((σ.1⁻¹ * h.1.1 * (σ.1⁻¹)⁻¹) * σ.1⁻¹) • w₁ = (σ.1⁻¹ * h.1.1) • w₁
          rw [inv_inv, mul_inv_cancel_right]
      left_inv := Quotient.ind fun w ↦ congrArg (hf.subcoverTopHom H).mapV (inv_smul_smul σ.1 w)
      right_inv := Quotient.ind fun w ↦ congrArg (hf.subcoverTopHom H).mapV (smul_inv_smul σ.1 w) }
  equivE :=
    { toFun := Quotient.lift (fun e ↦ (hf.subcoverTopHom H).mapE (σ.1 • e)) fun e₁ _ ⟨h, hh⟩ ↦ by
        rw [← hh]
        refine Quotient.sound ⟨⟨σ * h.1 * σ⁻¹, hN.conj_mem h.1 h.2 σ⟩, ?_⟩
        change ((σ.1 * h.1.1 * σ.1⁻¹) * σ.1) • e₁ = (σ.1 * h.1.1) • e₁
        rw [inv_mul_cancel_right]
      invFun := Quotient.lift (fun e ↦ (hf.subcoverTopHom H).mapE (σ.1⁻¹ • e))
        fun e₁ _ ⟨h, hh⟩ ↦ by
          rw [← hh]
          refine Quotient.sound ⟨⟨σ⁻¹ * h.1 * (σ⁻¹)⁻¹, hN.conj_mem h.1 h.2 σ⁻¹⟩, ?_⟩
          change ((σ.1⁻¹ * h.1.1 * (σ.1⁻¹)⁻¹) * σ.1⁻¹) • e₁ = (σ.1⁻¹ * h.1.1) • e₁
          rw [inv_inv, mul_inv_cancel_right]
      left_inv := Quotient.ind fun e ↦ congrArg (hf.subcoverTopHom H).mapE (inv_smul_smul σ.1 e)
      right_inv := Quotient.ind fun e ↦ congrArg (hf.subcoverTopHom H).mapE (smul_inv_smul σ.1 e) }
  map_src := Quotient.ind fun e ↦ congrArg (hf.subcoverTopHom H).mapV (Aut.src_smul σ.1 e)
  map_rev := Quotient.ind fun e ↦ congrArg (hf.subcoverTopHom H).mapE (Aut.rev_smul σ.1 e).symm

/-- Canonical homomorphism `f.deckSubgroup →* (hf.subcoverBotHom H).deckSubgroup` descending deck
automorphisms to `H \ Y` when `H` is normal. -/
def Hom.IsGaloisCover.subcoverBotDeckHom {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) [H.Normal] :
    f.deckSubgroup →* (hf.subcoverBotHom H).deckSubgroup where
  toFun σ := ⟨hf.subcoverBotAut H σ, by
    rw [Hom.mem_deckSubgroup_iff]
    apply Hom.ext
    · ext z; rw [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV]
      exact Quotient.inductionOn z fun w ↦ f.mapV_smul_of_mem_deckSubgroup σ.2 w
    · ext z; rw [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE]
      exact Quotient.inductionOn z fun e ↦ f.mapE_smul_of_mem_deckSubgroup σ.2 e⟩
  map_one' := Subtype.ext <| Iso.ext
    (Quotient.ind fun w ↦ congrArg (hf.subcoverTopHom H).mapV (one_smul Y.Aut w))
    (Quotient.ind fun e ↦ congrArg (hf.subcoverTopHom H).mapE (one_smul Y.Aut e))
  map_mul' σ₁ σ₂ := Subtype.ext <| Iso.ext
    (Quotient.ind fun w ↦ congrArg (hf.subcoverTopHom H).mapV (mul_smul σ₁.1 σ₂.1 w))
    (Quotient.ind fun e ↦ congrArg (hf.subcoverTopHom H).mapE (mul_smul σ₁.1 σ₂.1 e))

/-- **Normal subgroup intermediate Galois descent**: when `H ≤ f.deckSubgroup` is normal, the
descended morphism `q₂ : H \ Y → X` is a Galois cover. -/
theorem Hom.IsGaloisCover.isGaloisCover_subcoverBotHom {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) [H.Normal] : (hf.subcoverBotHom H).IsGaloisCover := by
  refine ⟨hf.isCover_subcoverBotHom H,
    (hf.isGaloisCover_subcoverTopHom H).connected_base, fun z₁ z₂ hz ↦ ?_⟩
  obtain ⟨w₁, rfl⟩ := Quotient.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := Quotient.exists_rep z₂
  obtain ⟨σ, hσ⟩ := (hf.existsUnique_deck_of_mapV_eq hz).exists
  exact ⟨(hf.subcoverBotDeckHom H σ).1, (hf.subcoverBotDeckHom H σ).2, congrArg _ hσ⟩

/-- **Quotient Galois group isomorphism**: when `H ≤ f.deckSubgroup` is normal, descending the
`f.deckSubgroup` action yields `(f.deckSubgroup ⧸ H) ≃* (hf.subcoverBotHom H).deckSubgroup`. -/
noncomputable def Hom.IsGaloisCover.subcoverBotDeckMulEquiv {f : Y.Hom X} (hf : f.IsGaloisCover)
    (H : Subgroup f.deckSubgroup) [H.Normal] :
    (f.deckSubgroup ⧸ H) ≃* (hf.subcoverBotHom H).deckSubgroup :=
  QuotientGroup.liftEquiv (φ := hf.subcoverBotDeckHom H) H
    (fun ⟨τ, hτ⟩ ↦ by
      obtain ⟨⟨w₀⟩, _⟩ := (Y.connected_iff).mp hf.connected
      let z₀ := (hf.subcoverTopHom H).mapV w₀
      obtain ⟨w₁, hw₁⟩ := Quotient.exists_rep (τ • z₀)
      have hf_eq : f.mapV w₀ = f.mapV w₁ := by
        change (hf.subcoverBotHom H).mapV z₀ = (hf.subcoverBotHom H).mapV ⟦w₁⟧
        rw [hw₁, (hf.subcoverBotHom H).mapV_smul_of_mem_deckSubgroup hτ z₀]
      obtain ⟨σ, hσ⟩ := (hf.existsUnique_deck_of_mapV_eq hf_eq).exists
      refine ⟨σ, Subtype.ext ?_⟩
      apply (hf.isCover_subcoverBotHom H).aut_eq_of_comp_eq_of_smul_eq
        (hf.isGaloisCover_subcoverTopHom H).connected_base (w₀ := z₀)
      · exact (hf.subcoverBotDeckHom H σ).2.trans hτ.symm
      · change (hf.subcoverTopHom H).mapV (σ.1 • w₀) = τ • z₀
        rw [hσ]; exact hw₁)
    (by
      ext σ
      rw [MonoidHom.mem_ker]
      refine ⟨fun hH ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨⟨w₀⟩, _⟩ := (Y.connected_iff).mp hf.connected
        let z₀ := (hf.subcoverTopHom H).mapV w₀
        apply Subtype.ext
        apply (hf.isCover_subcoverBotHom H).aut_eq_of_comp_eq_of_smul_eq
          (hf.isGaloisCover_subcoverTopHom H).connected_base (w₀ := z₀)
        · exact (hf.subcoverBotDeckHom H σ).2.trans
            (hf.subcoverBotHom H).deckSubgroup.one_mem.symm
        · change (hf.subcoverTopHom H).mapV (σ.1 • w₀) = (1 : (hf.subcoverGraph H).Aut) • z₀
          rw [one_smul]
          exact Y.quotientProj_mapV_smul (f.deckSubgroupHom H) (hf.subcover_noInv H) ⟨σ, hH⟩ w₀
      · obtain ⟨⟨w₀⟩, _⟩ := (Y.connected_iff).mp hf.connected
        have h_aut : ((hf.subcoverBotDeckHom H σ) : (hf.subcoverGraph H).Aut) = 1 :=
          congrArg Subtype.val h
        have hev : (hf.subcoverBotDeckHom H σ).1 • (hf.subcoverTopHom H).mapV w₀ =
            (hf.subcoverTopHom H).mapV w₀ := by rw [h_aut, one_smul]
        obtain ⟨h₀, hh₀⟩ := Quotient.exact hev
        have hsmul : h₀.1.1⁻¹ • w₀ = σ.1 • w₀ := by
          have hh₀' : h₀.1.1 • (σ.1 • w₀) = w₀ := hh₀
          calc
            h₀.1.1⁻¹ • w₀ = h₀.1.1⁻¹ • (h₀.1.1 • (σ.1 • w₀)) := congrArg (h₀.1.1⁻¹ • ·) hh₀'.symm
            _ = σ.1 • w₀ := inv_smul_smul h₀.1.1 (σ.1 • w₀)
        have heq : σ.1 = h₀.1.1⁻¹ := hf.isCover.aut_eq_of_comp_eq_of_smul_eq hf.connected
          (σ.2.trans (f.deckSubgroup.inv_mem h₀.1.2).symm) hsmul.symm
        have hsub : σ = h₀.1⁻¹ := Subtype.ext heq
        exact hsub ▸ H.inv_mem h₀.2)

/-- Transport of derived voltage graphs across an isomorphism of base Serre graphs. -/
def Iso.derivedGraphIso {G : Type*} [Group G] (φ : X.Iso Y) {ψ : Y.E → G}
    (hψ : Y.IsGainAssignment ψ) :
    (X.derivedGraph (ψ ∘ φ.toHom.mapE) (hψ.comp_hom φ.toHom)).Iso (Y.derivedGraph ψ hψ) where
  equivV := Equiv.prodCongr (Equiv.refl G) φ.equivV
  equivE := Equiv.prodCongr (Equiv.refl G) φ.equivE
  map_src := fun ⟨_, e⟩ ↦ Prod.ext rfl (φ.map_src e)
  map_rev := fun ⟨_, e⟩ ↦ Prod.ext rfl (φ.map_rev e)

/-- **Voltage realization of any Galois cover**: every Galois cover `f : Y.Hom X` is isomorphic as
a `f.deckSubgroup`-cover over `X` to a derived voltage graph `(X.derivedGraph β hβ)`. -/
theorem Hom.IsGaloisCover.exists_derivedGraph_iso {f : Y.Hom X} (hf : f.IsGaloisCover) :
    ∃ (β : X.E → f.deckSubgroup) (hβ : X.IsGainAssignment β)
      (φ : (X.derivedGraph β hβ).Iso Y),
      Hom.comp f φ.toHom = X.derivedProj hβ ∧
      (∀ (σ : f.deckSubgroup) (gv : (X.derivedGraph β hβ).V),
        φ.equivV ((X.derivedDeckHom hβ σ) • gv) = σ.1 • φ.equivV gv) ∧
      (∀ (σ : f.deckSubgroup) (ge : (X.derivedGraph β hβ).E),
        φ.equivE ((X.derivedDeckHom hβ σ) • ge) = σ.1 • φ.equivE ge) := by
  let q₂ := hf.subcoverBotHom ⊤
  have hq₂_cov : q₂.IsCover := hf.isCover_subcoverBotHom ⊤
  have hq₂_V_bij : Function.Bijective q₂.mapV :=
    ⟨Quotient.ind₂ fun w₁ w₂ h ↦ by
      obtain ⟨σ, hσ⟩ := (hf.existsUnique_deck_of_mapV_eq h).exists
      exact Quotient.sound ⟨⟨σ, Subgroup.mem_top σ⟩, hσ⟩, hq₂_cov.mapV_surjective⟩
  have hq₂_E_bij : Function.Bijective q₂.mapE :=
    ⟨fun e₁ e₂ he ↦ by
      have hsrc : (hf.subcoverGraph ⊤).src e₁ = (hf.subcoverGraph ⊤).src e₂ :=
        hq₂_V_bij.1 ((q₂.map_src e₁).symm.trans ((congrArg X.src he).trans (q₂.map_src e₂)))
      exact (hq₂_cov.bijOn_outDarts _).injOn rfl hsrc.symm he, hq₂_cov.mapE_surjective⟩
  let isoZX : (hf.subcoverGraph ⊤).Iso X :=
    { equivV := Equiv.ofBijective q₂.mapV hq₂_V_bij
      equivE := Equiv.ofBijective q₂.mapE hq₂_E_bij
      map_src := q₂.map_src, map_rev := q₂.map_rev }
  let α : f.deckSubgroup →* Y.Aut := f.deckSubgroup.subtype
  have hnoInv : ∀ (g : f.deckSubgroup) (e : Y.E), α g • e ≠ Y.rev e :=
    fun g e ↦ hf.isCover.smul_ne_rev_of_mem_deckSubgroup g.2 e
  have hfree : ∀ (g : f.deckSubgroup) (w : Y.V), α g • w = w → g = 1 :=
    fun g w hw ↦ Subtype.ext (hf.isCover.eq_one_of_mem_deckSubgroup_of_smul_eq hf.connected g.2 hw)
  let Q := Y.orbitQuotientGraph α hnoInv
  let isoZQ : (hf.subcoverGraph ⊤).Iso Q :=
    { equivV :=
        { toFun := Quotient.lift (Quotient.mk _) fun _ _ ⟨h, hh⟩ ↦ Quotient.sound ⟨h.1, hh⟩
          invFun := Quotient.lift (Quotient.mk _) fun _ _ ⟨g, hg⟩ ↦
            Quotient.sound ⟨⟨g, Subgroup.mem_top g⟩, hg⟩
          left_inv := Quotient.ind fun _ ↦ rfl, right_inv := Quotient.ind fun _ ↦ rfl }
      equivE :=
        { toFun := Quotient.lift (Quotient.mk _) fun _ _ ⟨h, hh⟩ ↦ Quotient.sound ⟨h.1, hh⟩
          invFun := Quotient.lift (Quotient.mk _) fun _ _ ⟨g, hg⟩ ↦
            Quotient.sound ⟨⟨g, Subgroup.mem_top g⟩, hg⟩
          left_inv := Quotient.ind fun _ ↦ rfl, right_inv := Quotient.ind fun _ ↦ rfl }
      map_src := Quotient.ind fun _ ↦ rfl, map_rev := Quotient.ind fun _ ↦ rfl }
  let isoXQ : X.Iso Q := isoZX.symm.trans isoZQ
  let s : Q.V → Y.V := fun v₀ ↦ Classical.choose (Y.quotientProj_mapV_surjective α hnoInv v₀)
  have hs : ∀ v₀, (Y.quotientProj α hnoInv).mapV (s v₀) = v₀ := fun v₀ ↦
    Classical.choose_spec (Y.quotientProj_mapV_surjective α hnoInv v₀)
  let ψQ := Y.quotientGain α hfree hnoInv s hs
  let hψQ := Y.isGainAssignment_quotientGain α hfree hnoInv s hs
  let β : X.E → f.deckSubgroup := ψQ ∘ isoXQ.toHom.mapE
  let hβ : X.IsGainAssignment β := hψQ.comp_hom isoXQ.toHom
  let φ₁ := Iso.derivedGraphIso isoXQ hψQ
  let φ₂ := Y.derivedQuotientIso α hfree hnoInv s hs
  refine ⟨β, hβ, φ₁.trans φ₂, ?_, ?_, ?_⟩
  · apply Hom.ext
    · ext ⟨g, v⟩
      rw [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV, Iso.trans_equivV, Equiv.trans_apply,
        X.derivedProj_mapV]
      change f.mapV (g.1 • s (isoXQ.equivV v)) = v
      rw [f.mapV_smul_of_mem_deckSubgroup g.2]
      have hproj : isoZX.equivV (isoZQ.symm.equivV ((Y.quotientProj α hnoInv).mapV
          (s (isoXQ.equivV v)))) = f.mapV (s (isoXQ.equivV v)) := rfl
      rw [← hproj, hs]
      change isoZX.equivV (isoZQ.equivV.symm (isoZQ.equivV (isoZX.equivV.symm v))) = v
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · ext ⟨g, e⟩
      rw [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE, Iso.trans_equivE, Equiv.trans_apply,
        X.derivedProj_mapE]
      change f.mapE (g.1 • Y.sectionDartLift α hfree hnoInv s hs (isoXQ.equivE e)) = e
      rw [f.mapE_smul_of_mem_deckSubgroup g.2]
      have hproj : isoZX.equivE (isoZQ.symm.equivE ((Y.quotientProj α hnoInv).mapE
          (Y.sectionDartLift α hfree hnoInv s hs (isoXQ.equivE e)))) =
          f.mapE (Y.sectionDartLift α hfree hnoInv s hs (isoXQ.equivE e)) := rfl
      rw [← hproj, Y.quotientProj_mapE_sectionDartLift]
      change isoZX.equivE (isoZQ.equivE.symm (isoZQ.equivE (isoZX.equivE.symm e))) = e
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · intro σ ⟨g, v⟩
    exact Y.derivedQuotientIso_equivV_deck α hfree hnoInv s hs σ (g, isoXQ.equivV v)
  · intro σ ⟨g, e⟩
    exact Y.derivedQuotientIso_equivE_deck α hfree hnoInv s hs σ (g, isoXQ.equivE e)

end GaloisCover

/-! ### Part B: Orientation voltage extension, functoriality, and voltage connectedness -/

section VoltageConnectedness

variable (X : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- Antisymmetric extension of a voltage function `α₀ : O → G` defined on an orientation `O` of `X`
to all darts `X.E → G`, sending `e ∈ O` to `α₀ ⟨e, he⟩` and `e ∉ O` to `(α₀ ⟨X.rev e, _⟩)⁻¹`. -/
noncomputable def extendVoltage {O : Set X.E} (hO : X.IsOrientation O) (α₀ : O → G) (e : X.E) :
    G := by
  classical
  exact if he : e ∈ O then α₀ ⟨e, he⟩ else (α₀ ⟨X.rev e, (hO.mem_rev_iff X e).mpr he⟩)⁻¹

/-- Definitional unfolding of `TauCeti.SerreGraph.extendVoltage`. -/
theorem extendVoltage_def {O : Set X.E} (hO : X.IsOrientation O) (α₀ : O → G) (e : X.E) :
    X.extendVoltage hO α₀ e =
      @dite _ (e ∈ O) (Classical.propDecidable _) (fun he ↦ α₀ ⟨e, he⟩)
        (fun he ↦ (α₀ ⟨X.rev e, (hO.mem_rev_iff X e).mpr he⟩)⁻¹) := rfl

@[simp, grind =]
theorem extendVoltage_of_mem {O : Set X.E} (hO : X.IsOrientation O) (α₀ : O → G)
    {e : X.E} (he : e ∈ O) : X.extendVoltage hO α₀ e = α₀ ⟨e, he⟩ := by
  rw [extendVoltage_def, dite_eq_left_of_eq_true (eq_true he)]

@[simp, grind =]
theorem extendVoltage_of_notMem {O : Set X.E} (hO : X.IsOrientation O) (α₀ : O → G)
    {e : X.E} (he : e ∉ O) :
    X.extendVoltage hO α₀ e = (α₀ ⟨X.rev e, (hO.mem_rev_iff X e).mpr he⟩)⁻¹ := by
  rw [extendVoltage_def, dite_eq_right_of_eq_false (eq_false he)]

@[simp, grind =]
theorem extendVoltage_rev_of_mem {O : Set X.E} (hO : X.IsOrientation O) (α₀ : O → G)
    {e : X.E} (he : e ∈ O) : X.extendVoltage hO α₀ (X.rev e) = (α₀ ⟨e, he⟩)⁻¹ := by
  rw [X.extendVoltage_of_notMem hO α₀ (hO.rev_notMem_of_mem X e he)]
  congr 2
  exact Subtype.ext (X.rev_rev e)

/-- Extending any function `α₀ : O → G` from an orientation `O` yields a `G`-gain assignment. -/
theorem isGainAssignment_extendVoltage {O : Set X.E} (hO : X.IsOrientation O) (α₀ : O → G) :
    X.IsGainAssignment (X.extendVoltage hO α₀) := by
  intro e
  by_cases he : e ∈ O
  · rw [X.extendVoltage_of_mem hO α₀ he, X.extendVoltage_rev_of_mem hO α₀ he]
  · have hrev : X.rev e ∈ O := (hO.mem_rev_iff X e).mpr he
    rw [X.extendVoltage_of_notMem hO α₀ he, X.extendVoltage_of_mem hO α₀ hrev, inv_inv]

/-- For every gain assignment `ψ : X.E → G`, `(X.derivedProj hψ)` is an unramified cover. -/
theorem isCover_derivedProj {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    (X.derivedProj hψ).IsCover :=
  ⟨fun v ↦ ⟨(1, v), rfl⟩, fun ⟨g, _⟩ ↦
    ⟨fun ⟨_, _⟩ h ↦ congrArg Prod.snd h,
      fun ⟨_, _⟩ hg₁ ⟨_, _⟩ hg₂ he ↦
        Prod.ext ((congrArg Prod.fst hg₁).trans (congrArg Prod.fst hg₂).symm) he,
      fun e he ↦ ⟨(g, e), Prod.ext rfl he, rfl⟩⟩⟩

/-- Canonical group homomorphism `G →* (X.derivedProj hψ).deckSubgroup` induced by left deck
multiplication. -/
def derivedDeckSubgroupHom {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    G →* (X.derivedProj hψ).deckSubgroup where
  toFun g := ⟨X.derivedDeckHom hψ g, X.derivedProj_comp_derivedDeckHom hψ g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp, grind =]
theorem derivedDeckSubgroupHom_coe {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) (g : G) :
    ((X.derivedDeckSubgroupHom hψ g) : (X.derivedGraph ψ hψ).Aut) = X.derivedDeckHom hψ g := rfl

/-- When `X.V` is nonempty, `X.derivedDeckSubgroupHom hψ` is injective (`G ↪ Aut_p(X(G, ψ)/X)`). -/
theorem derivedDeckSubgroupHom_injective [Nonempty X.V] {ψ : X.E → G}
    (hψ : X.IsGainAssignment ψ) : Function.Injective (X.derivedDeckSubgroupHom hψ) := by
  intro g₁ g₂ h
  obtain ⟨v₀⟩ := ‹Nonempty X.V›
  let x₀ : (X.derivedGraph ψ hψ).V := (1, v₀)
  have heq : X.derivedDeckHom hψ g₁ = X.derivedDeckHom hψ g₂ := congrArg Subtype.val h
  have hsmul : X.derivedDeckHom hψ (g₂⁻¹ * g₁) • x₀ = x₀ := by
    rw [map_mul, map_inv, mul_smul, heq, inv_smul_smul]
  exact eq_of_inv_mul_eq_one (X.eq_one_of_derivedDeckHom_smul_vertex_eq hψ hsmul) |>.symm

/-- When `X.derivedGraph ψ hψ` is connected, `X.derivedProj hψ` is a Galois cover. -/
theorem isGaloisCover_derivedProj {ψ : X.E → G} (hψ : X.IsGainAssignment ψ)
    (hconn : (X.derivedGraph ψ hψ).Connected) : (X.derivedProj hψ).IsGaloisCover :=
  ⟨X.isCover_derivedProj hψ, hconn, fun w₁ w₂ hw ↦ by
    obtain ⟨g, hg⟩ := (X.derivedProj_mapV_eq_iff_exists_deck hψ w₁ w₂).mp hw
    exact ⟨X.derivedDeckHom hψ g, X.derivedProj_comp_derivedDeckHom hψ g, hg⟩⟩

/-- When `X.derivedGraph ψ hψ` is connected, left deck multiplication induces a group isomorphism
`G ≃* (X.derivedProj hψ).deckSubgroup`. -/
noncomputable def derivedDeckMulEquiv {ψ : X.E → G} (hψ : X.IsGainAssignment ψ)
    (hconn : (X.derivedGraph ψ hψ).Connected) : G ≃* (X.derivedProj hψ).deckSubgroup := by
  have hX : X.Connected := (X.isCover_derivedProj hψ).connected_of_connected hconn
  have hne : Nonempty X.V := (X.connected_iff.mp hX).1
  let v₀ : X.V := Classical.choice hne
  let x₀ : (X.derivedGraph ψ hψ).V := (1, v₀)
  refine MulEquiv.ofBijective (X.derivedDeckSubgroupHom hψ)
    ⟨@derivedDeckSubgroupHom_injective X G _ hne ψ hψ, fun ⟨τ, hτ⟩ ↦ ?_⟩
  have hproj := (X.derivedProj hψ).mapV_smul_of_mem_deckSubgroup hτ x₀
  obtain ⟨g, hg⟩ := (X.derivedProj_mapV_eq_iff_exists_deck hψ x₀ (τ • x₀)).mp hproj.symm
  refine ⟨g, Subtype.ext ?_⟩
  exact (X.isCover_derivedProj hψ).aut_eq_of_comp_eq_of_smul_eq hconn
    ((X.derivedProj_comp_derivedDeckHom hψ g).trans hτ.symm) hg

/-- Pushforward Serre-graph morphism `(X.derivedGraph ψ hψ) → (X.derivedGraph (φ ∘ ψ) ...)` along
a group homomorphism `φ : G →* G₁`. -/
def derivedMapHom {G₁ : Type z} [Group G₁] {ψ : X.E → G} (hψ : X.IsGainAssignment ψ)
    (φ : G →* G₁) :
    (X.derivedGraph ψ hψ).Hom (X.derivedGraph (φ ∘ ψ) (hψ.comp_monoidHom φ)) where
  mapV gv := (φ gv.1, gv.2)
  mapE ge := (φ ge.1, ge.2)
  map_src _ := rfl
  map_rev := fun ⟨g, e⟩ ↦ Prod.ext (map_mul φ g (ψ e)) rfl

@[simp, grind =]
theorem derivedMapHom_mapV {G₁ : Type z} [Group G₁] {ψ : X.E → G} (hψ : X.IsGainAssignment ψ)
    (φ : G →* G₁) (gv : G × X.V) : (X.derivedMapHom hψ φ).mapV gv = (φ gv.1, gv.2) := rfl

@[simp, grind =]
theorem derivedMapHom_mapE {G₁ : Type z} [Group G₁] {ψ : X.E → G} (hψ : X.IsGainAssignment ψ)
    (φ : G →* G₁) (ge : G × X.E) : (X.derivedMapHom hψ φ).mapE ge = (φ ge.1, ge.2) := rfl

@[simp, grind =]
theorem derivedProj_comp_derivedMapHom {G₁ : Type z} [Group G₁] {ψ : X.E → G}
    (hψ : X.IsGainAssignment ψ) (φ : G →* G₁) :
    Hom.comp (X.derivedProj (hψ.comp_monoidHom φ)) (X.derivedMapHom hψ φ) = X.derivedProj hψ := by
  apply Hom.ext <;> ext a <;> simp [Hom.comp_mapV, Hom.comp_mapE]

/-- When `φ : G →* G₁` is surjective, `X.derivedMapHom hψ φ` is a cover. -/
theorem isCover_derivedMapHom {G₁ : Type z} [Group G₁] {ψ : X.E → G} (hψ : X.IsGainAssignment ψ)
    {φ : G →* G₁} (hφ : Function.Surjective φ) : (X.derivedMapHom hψ φ).IsCover := by
  refine ⟨fun ⟨g₁, v⟩ ↦ let ⟨g, hg⟩ := hφ g₁; ⟨(g, v), Prod.ext hg rfl⟩,
    fun ⟨g, v⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨g', e⟩ h
    exact Prod.ext (congrArg φ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · rintro ⟨g₁', e₁⟩ h₁ ⟨g₂', e₂⟩ h₂ heq
    exact Prod.ext ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm) (Prod.mk.inj heq).2
  · rintro ⟨g₁', e⟩ h
    exact ⟨(g, e), Prod.ext rfl (Prod.mk.inj h).2, Prod.ext (Prod.mk.inj h).1.symm rfl⟩

/-- Canonical group homomorphism `φ.ker →* (X.derivedMapHom hψ φ).deckSubgroup`. -/
def derivedMapKerDeckHom {G₁ : Type z} [Group G₁] {ψ : X.E → G} (hψ : X.IsGainAssignment ψ)
    (φ : G →* G₁) : φ.ker →* (X.derivedMapHom hψ φ).deckSubgroup where
  toFun k := ⟨X.derivedDeckHom hψ k.1, by
    rw [Hom.mem_deckSubgroup_iff]
    apply Hom.ext
    · ext ⟨g, a⟩
      rw [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV, ← Aut.smul_vertex_def,
        X.derivedDeckHom_smul_vertex, X.derivedMapHom_mapV, X.derivedMapHom_mapV, map_mul,
        MonoidHom.mem_ker.mp k.2, one_mul]
    · ext ⟨g, a⟩
      rw [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE, ← Aut.smul_dart_def,
        X.derivedDeckHom_smul_dart, X.derivedMapHom_mapE, X.derivedMapHom_mapE, map_mul,
        MonoidHom.mem_ker.mp k.2, one_mul]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- When `X.V` is nonempty, `X.derivedMapKerDeckHom hψ φ` is injective. -/
theorem derivedMapKerDeckHom_injective [Nonempty X.V] {G₁ : Type z} [Group G₁] {ψ : X.E → G}
    (hψ : X.IsGainAssignment ψ) (φ : G →* G₁) :
    Function.Injective (X.derivedMapKerDeckHom hψ φ) := by
  intro k₁ k₂ h
  apply Subtype.ext
  have heq : X.derivedDeckHom hψ k₁.1 = X.derivedDeckHom hψ k₂.1 := congrArg Subtype.val h
  exact X.derivedDeckSubgroupHom_injective hψ (Subtype.ext heq)

/-- When `φ : G →* G₁` is surjective and `X.derivedGraph ψ hψ` is connected, `X.derivedMapHom hψ φ`
is a Galois cover. -/
theorem isGaloisCover_derivedMapHom {G₁ : Type z} [Group G₁] {ψ : X.E → G}
    (hψ : X.IsGainAssignment ψ) {φ : G →* G₁} (hφ : Function.Surjective φ)
    (hconn : (X.derivedGraph ψ hψ).Connected) : (X.derivedMapHom hψ φ).IsGaloisCover :=
  ⟨X.isCover_derivedMapHom hψ hφ, hconn, fun ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ hw ↦ by
    have hv : v₁ = v₂ := congrArg Prod.snd hw
    subst hv
    have hg_eq : φ g₁ = φ g₂ := congrArg Prod.fst hw
    have hk : g₂ * g₁⁻¹ ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hg_eq, mul_inv_cancel]
    exact ⟨(X.derivedMapKerDeckHom hψ φ ⟨g₂ * g₁⁻¹, hk⟩).1,
      (X.derivedMapKerDeckHom hψ φ ⟨g₂ * g₁⁻¹, hk⟩).2,
      Prod.ext (inv_mul_cancel_right g₂ g₁) rfl⟩⟩

/-- When `φ : G →* G₁` is surjective and `X.derivedGraph ψ hψ` is connected, restricting left deck
multiplication yields a group isomorphism `φ.ker ≃* (X.derivedMapHom hψ φ).deckSubgroup`. -/
noncomputable def derivedMapKerDeckMulEquiv {G₁ : Type z} [Group G₁] {ψ : X.E → G}
    (hψ : X.IsGainAssignment ψ) {φ : G →* G₁} (hφ : Function.Surjective φ)
    (hconn : (X.derivedGraph ψ hψ).Connected) :
    φ.ker ≃* (X.derivedMapHom hψ φ).deckSubgroup := by
  have hX : X.Connected := (X.isCover_derivedProj hψ).connected_of_connected hconn
  have hne : Nonempty X.V := (X.connected_iff.mp hX).1
  let v₀ : X.V := Classical.choice hne
  let x₀ : (X.derivedGraph ψ hψ).V := (1, v₀)
  refine MulEquiv.ofBijective (X.derivedMapKerDeckHom hψ φ)
    ⟨@derivedMapKerDeckHom_injective X G _ hne G₁ _ ψ hψ φ, fun ⟨τ, hτ⟩ ↦ ?_⟩
  have hproj := (X.derivedMapHom hψ φ).mapV_smul_of_mem_deckSubgroup hτ x₀
  let w := τ • x₀
  have hw₂ : w.2 = v₀ := congrArg Prod.snd hproj
  have hk : w.1 ∈ φ.ker := by
    have h1 : φ w.1 = φ 1 := congrArg Prod.fst hproj
    rwa [map_one] at h1
  refine ⟨⟨w.1, hk⟩, Subtype.ext ?_⟩
  apply (X.isCover_derivedMapHom hψ hφ).aut_eq_of_comp_eq_of_smul_eq hconn
    ((X.derivedMapKerDeckHom hψ φ ⟨w.1, hk⟩).2.trans hτ.symm) (w₀ := x₀)
  change X.derivedDeckHom hψ w.1 • x₀ = w
  rw [X.derivedDeckHom_smul_vertex hψ w.1 x₀]
  exact Prod.ext (mul_one w.1) hw₂.symm

/-- **Monodromy criterion for connectedness of derived voltage graphs**: over a connected base `X`
with base vertex `v₀`, `X.derivedGraph ψ hψ` is connected if and only if reduced-path monodromy
`PathGroup.lift ψ hψ.apply_rev : X.PathGroup v₀ →* G` is surjective. -/
theorem derivedGraph_connected_iff_surjective_lift (hX : X.Connected) (v₀ : X.V)
    {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    (X.derivedGraph ψ hψ).Connected ↔
      Function.Surjective (PathGroup.lift ψ hψ.apply_rev : X.PathGroup v₀ →* G) := by
  refine ⟨fun hconn g ↦ ?_, fun hsurj ↦ ?_⟩
  · obtain ⟨_, hpre⟩ := ((X.derivedGraph ψ hψ).connected_iff).mp hconn
    obtain ⟨q⟩ := ((X.derivedGraph ψ hψ).preconnected_iff).mp hpre (1, v₀) (g, v₀)
    let c : X.Path v₀ v₀ := (X.derivedProj hψ).toPrefunctor.mapPath q
    have heq := X.eq_liftPath_of_derivedProj_mapPath hψ 1 c q rfl rfl
    refine ⟨PathGroup.ofPath c, ?_⟩
    rw [PathGroup.lift_ofPath]
    have hsheet : g = 1 * X.pathGain ψ c := congrArg (fun s ↦ s.1.1) heq
    simpa only [one_mul, pathGain_def] using hsheet.symm
  · refine ((X.derivedGraph ψ hψ).connected_iff).mpr
      ⟨⟨(1, v₀)⟩, (X.derivedGraph ψ hψ).preconnected_of_forall_nonempty_path (1, v₀)
        fun ⟨g, v⟩ ↦ ?_⟩
    obtain ⟨_, hXpre⟩ := (X.connected_iff).mp hX
    obtain ⟨p⟩ := (X.preconnected_iff).mp hXpre v₀ v
    obtain ⟨γ, hγ⟩ := hsurj (g * (X.pathGain ψ p)⁻¹)
    let path_base := X.liftPath hψ 1 (γ.toPath.comp p)
    have hsheet : 1 * X.pathGain ψ (γ.toPath.comp p) = g := by
      rw [one_mul, X.pathGain_comp, ← hψ.pathGroupHom_apply v₀ γ]
      have hlift : hψ.pathGroupHom v₀ γ = PathGroup.lift ψ hψ.apply_rev γ := rfl
      rw [hlift, hγ, inv_mul_cancel_right]
    have htarget : ((1 * X.pathGain ψ (γ.toPath.comp p), v) : (X.derivedGraph ψ hψ).V) =
        ((g, v) : (X.derivedGraph ψ hψ).V) := Prod.ext hsheet rfl
    exact ⟨@Quiver.Path.cast (X.derivedGraph ψ hψ).V (X.derivedGraph ψ hψ).toQuiver
      (1, v₀) (1 * X.pathGain ψ (γ.toPath.comp p), v) (1, v₀) (g, v) rfl htarget path_base⟩

/-- **Spanning-tree chord generation criterion for voltage connectedness**: given a spanning tree
`T` and orientation `O` of `X`, the fundamental chord loops `T.loop v₀ e.1` (`e ∈ O \ T.darts`)
generate `G` under `PathGroup.lift ψ hψ.apply_rev` if and only if `X.derivedGraph ψ hψ` is
connected. -/
theorem closure_range_lift_loop_eq_top_iff_connected (T : X.SpanningTree) {O : Set X.E}
    (hO : X.IsOrientation O) (v₀ : X.V) {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    Subgroup.closure
        (Set.range fun e : ↥(O \ T.darts) ↦ PathGroup.lift ψ hψ.apply_rev (T.loop v₀ e.1)) = ⊤ ↔
      (X.derivedGraph ψ hψ).Connected := by
  have hX : X.Connected := X.nonempty_spanningTree_iff.mp ⟨T⟩
  rw [X.derivedGraph_connected_iff_surjective_lift hX v₀ hψ, ← MonoidHom.range_eq_top]
  let φ : FreeGroup ↥(O \ T.darts) →* G :=
    (PathGroup.lift ψ hψ.apply_rev).comp (T.pathGroupEquivFreeGroup v₀ hO).symm.toMonoidHom
  have hrange : (PathGroup.lift ψ hψ.apply_rev : X.PathGroup v₀ →* G).range = φ.range := by
    ext g
    simp only [MonoidHom.mem_range, φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨γ, hγ⟩ ↦
        ⟨T.pathGroupEquivFreeGroup v₀ hO γ, by rw [MulEquiv.symm_apply_apply, hγ]⟩,
      fun ⟨x, hx⟩ ↦ ⟨(T.pathGroupEquivFreeGroup v₀ hO).symm x, hx⟩⟩
  have hφ_eq : φ = FreeGroup.lift
      (fun e : ↥(O \ T.darts) ↦ PathGroup.lift ψ hψ.apply_rev (T.loop v₀ e.1)) := by
    apply FreeGroup.ext_hom
    intro e
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      SpanningTree.pathGroupEquivFreeGroup_symm_of, FreeGroup.lift_apply_of]
  rw [hrange, hφ_eq, FreeGroup.range_lift_eq_closure]

end VoltageConnectedness

end TauCeti.SerreGraph
