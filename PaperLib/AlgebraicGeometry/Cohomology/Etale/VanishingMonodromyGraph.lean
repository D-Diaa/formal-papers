/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeVanishingCycle
public import PaperLib.AlgebraicGeometry.VanishingCycles.PicardLefschetz.MilnorLatticeMonodromy
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.PicardLefschetz
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.SymplecticTransvection
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.WeylSemisimple

import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Vanishing-Cycle Monodromy Graphs, Full Symplectic Generation, and Tensor Semisimplicity

Deligne's vanishing-cycle monodromy graph theory and symplectic Lie semisimplicity over `PaperLib`
under standard Lean axioms (*Weil I*, *SGA 7 II* XVIII, Artin, Humphreys, Katz, Brown–Humphries):
reduced vanishing space `E_red`, quotient homomorphism, `V^{G_geo} = E^⊥`, connected `nonOrthoGraph`
and single-`±`-orbit equivalences, vanishing-subspace dichotomy, irreducibility, full `Sp(E_red)`
generation, `vanishingLieSubalgebra` semisimplicity and Weyl complete reducibility on `E_red^{⊗ 2k}`
and tensor products, plus closed `0`-binder ground realizations and five drop-one sharpness results.
-/
public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory PaperLib.AlgebraicGeometry.PicardLefschetz
open LinearMap (BilinForm)
open NumberTheory.GaloisRepresentations.PicardLefschetz
open NumberTheory.GaloisRepresentations.SymplecticTransvection
open scoped BigOperators TensorProduct

private lemma exists_bilin_ne_zero_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ω : BilinForm K V} (hN : ω.Nondegenerate) {x : V} (hx : x ≠ 0) : ∃ y, ω x y ≠ 0 := by
  by_contra! h; exact hx (hN.1 x h)
private lemma plSign_cast_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (plSign n : K) ≠ 0 := fun h0 ↦ by
  have hsq : ((plSign n : K)) ^ 2 = 1 := by exact_mod_cast plSign_sq n
  exact one_ne_zero (by linear_combination -hsq + (plSign n : K) * h0)
private lemma reducedSymplecticForm_eval {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) (x y : vanishingSubspace K S) :
    svcReducedSymplecticForm ω hAlt S (vanishingQuotMap ω S x)
      (vanishingQuotMap ω S y) = ω x.1 y.1 :=
  rfl
private lemma mem_vanishingMonodromyGroup_gen {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) {S : Set V} {δ : V} (hδ : δ ∈ S) (c : K) :
    spTransvection ω hAlt δ c ∈ vanishingMonodromyGroup ω hAlt S c :=
  Subgroup.subset_closure (⟨δ, hδ, rfl⟩ : _ ∈ {t | ∃ δ ∈ S, t = spTransvection ω hAlt δ c})

/-! ### Section 1: Reduced Vanishing Space, Quotient Homomorphism & Fixed Submodule -/
section ReducedVanishingSpace
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- The induced alternating form `svcReducedSymplecticForm` is nondegenerate on `E_red`. -/
theorem nondegenerate_reducedSymplecticForm (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) :
    (svcReducedSymplecticForm ω hAlt S).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (svcReducedSymplecticForm ω hAlt S) := fun z hz ↦ by
    induction z using Submodule.Quotient.induction_on with | H x =>
      exact (Submodule.Quotient.mk_eq_zero _).mpr <| BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
        hAlt.isRefl _ _ (hz (vanishingQuotMap ω S ⟨w, hw⟩))
  exact ⟨hl, fun z hz ↦ hl z fun w ↦ (svcReducedSymplecticForm_isAlt ω hAlt S).isRefl _ _ (hz w)⟩
private lemma nontrivial_vanishingReduced_of_nonOrtho (ω : BilinForm K V) (hAlt : ω.IsAlt)
    {S : Set V} (h : ∃ u ∈ S, ∃ v ∈ S, ω u v ≠ 0) : Nontrivial (VanishingReduced K ω S) := by
  obtain ⟨u, hu, v, hv, huv⟩ := h
  refine ⟨⟨vanishingQuotMap ω S ⟨u, Submodule.subset_span hu⟩, 0, fun heq ↦ huv ?_⟩⟩
  simpa [reducedSymplecticForm_eval] using congrArg
    (svcReducedSymplecticForm ω hAlt S · (vanishingQuotMap ω S ⟨v, Submodule.subset_span hv⟩)) heq
/-- Quotient action homomorphism `stabilizingSymplecticSubgroup ω E →* SymplecticAut ω_red`. -/
@[expose] def stabilizingToReduced (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) :
    stabilizingSymplecticSubgroup ω (vanishingSubspace K S) →*
      SymplecticAut (svcReducedSymplecticForm ω hAlt S) where
  toFun g :=
    let E := vanishingSubspace K S; let R₀ := vanishingSubmoduleRadical ω S
    let rest (a : stabilizingSymplecticSubgroup ω E) : E →ₗ[K] E :=
      { toFun := fun x ↦ ⟨(a.1 : V ≃ₗ[K] V) x.1, (a.2 x.1).mpr x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add (a.1 : V ≃ₗ[K] V) _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul (a.1 : V ≃ₗ[K] V) _ _) }
    let hp : ∀ a x, x ∈ R₀ → rest a x ∈ R₀ := fun a x hx ↦
      BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
        have h0 : ω ((a⁻¹.1 : V ≃ₗ[K] V) w) x.1 = 0 :=
          BilinForm.mem_orthogonal_iff.mp hx _ ((a⁻¹.2 w).mpr hw)
        have hpr := symplecticAut_preserve a.1 ((a⁻¹.1 : V ≃ₗ[K] V) w) x.1
        rwa [show (a.1 : V ≃ₗ[K] V) ((a⁻¹.1 : V ≃ₗ[K] V) w) = w from
          congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) w) (mul_inv_cancel a.1), h0] at hpr
    ⟨LinearEquiv.ofLinearMap (R₀.mapQ R₀ (rest g) (hp g)) (R₀.mapQ R₀ (rest g⁻¹) (hp g⁻¹))
      (by ext x; exact congrArg (vanishingQuotMap ω S) <| Subtype.ext <|
        congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) x.1) (mul_inv_cancel g.1))
      (by ext x; exact congrArg (vanishingQuotMap ω S) <| Subtype.ext <|
        congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) x.1) (inv_mul_cancel g.1)),
      fun u v ↦ Submodule.Quotient.induction_on _ u fun x ↦
        Submodule.Quotient.induction_on _ v fun y ↦ symplecticAut_preserve g.1 x.1 y.1⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun u ↦ Submodule.Quotient.induction_on _ u fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| LinearEquiv.ext fun u ↦
    Submodule.Quotient.induction_on _ u fun _ ↦ rfl
/-- Image finset `Δ_red` of a finite vanishing-cycle set `S` in `E_red`. -/
@[expose] def reducedCycleFinset (ω : BilinForm K V) (S : Finset V)
    [DecidableEq (VanishingReduced K ω (S : Set V))] :
    Finset (VanishingReduced K ω (S : Set V)) :=
  S.attach.image fun δ ↦ vanishingQuotMap ω (S : Set V) ⟨δ.1, Submodule.subset_span δ.2⟩
/-- `reducedCycleFinset ω S` spans `E_red`. -/
theorem span_reducedCycleFinset_eq_top (ω : BilinForm K V) (S : Finset V)
    [DecidableEq (VanishingReduced K ω (S : Set V))] :
    Submodule.span K (reducedCycleFinset ω S : Set (VanishingReduced K ω (S : Set V))) = ⊤ :=
  eq_top_iff.mpr fun z _ ↦ Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ ↦ by
    change vanishingQuotMap ω ↑S ⟨y, hy⟩ ∈ Submodule.span K (reducedCycleFinset ω S : Set _)
    induction hy using Submodule.span_induction with
    | mem δ hδ => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨δ, hδ⟩, Finset.mem_attach S _, rfl⟩))
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb =>
      exact (map_add (vanishingQuotMap ω ↑S) ⟨_, _⟩ ⟨_, _⟩) ▸ Submodule.add_mem _ ha hb
    | smul r _ _ ih =>
      exact (map_smul (vanishingQuotMap ω ↑S) r ⟨_, _⟩) ▸ Submodule.smul_mem _ r ih
/-- Image subgroup of `G_geo` inside `SymplecticAut ω_red`. -/
@[expose] def reducedMonodromyImage (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Finset V) (c : K)
    [DecidableEq (VanishingReduced K ω (S : Set V))] :
    Subgroup (SymplecticAut (svcReducedSymplecticForm ω hAlt (S : Set V))) :=
  vanishingMonodromyGroup (svcReducedSymplecticForm ω hAlt (S : Set V))
    (svcReducedSymplecticForm_isAlt ω hAlt (S : Set V)) (reducedCycleFinset ω S) c
/-- `stabilizingToReduced` maps `G_geo` onto `reducedMonodromyImage`. -/
theorem map_vanishingMonodromyGroup_eq_reducedMonodromyImage (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (S : Finset V) (c : K) [DecidableEq (VanishingReduced K ω (S : Set V))] :
    Subgroup.map (stabilizingToReduced ω hAlt (S : Set V))
        ((vanishingMonodromyGroup ω hAlt (S : Set V) c).comap
          (stabilizingSymplecticSubgroup ω (vanishingSubspace K (S : Set V))).subtype) =
      reducedMonodromyImage ω hAlt S c := by
  let ωr := svcReducedSymplecticForm ω hAlt (S : Set V)
  let hAltr := svcReducedSymplecticForm_isAlt ω hAlt (S : Set V)
  have hst := vanishingMonodromyGroup_le_stabilizing ω hAlt (S : Set V) c
  have hst' : Subgroup.closure {t | ∃ δ ∈ (S : Set V), t = spTransvection ω hAlt δ c} ≤
      stabilizingSymplecticSubgroup ω (vanishingSubspace K (S : Set V)) := hst
  have htr : ∀ {δ : V} (hδ : δ ∈ (S : Set V)), stabilizingToReduced ω hAlt (S : Set V)
      ⟨spTransvection ω hAlt δ c, hst (mem_vanishingMonodromyGroup_gen ω hAlt hδ c)⟩ =
        spTransvection ωr hAltr
          (vanishingQuotMap ω (S : Set V) ⟨δ, Submodule.subset_span hδ⟩) c := fun {δ} hδ ↦
    Subtype.ext <| LinearEquiv.ext fun u ↦ Submodule.Quotient.induction_on _ u fun x ↦ by
      have h1 : vanishingQuotMap ω ↑S ⟨(spTransvection ω hAlt δ c : V ≃ₗ[K] V) x.1,
          ((hst (mem_vanishingMonodromyGroup_gen ω hAlt hδ c)) x.1).mpr x.2⟩ =
          vanishingQuotMap ω ↑S (x + c • (ω x.1 δ • ⟨δ, Submodule.subset_span hδ⟩)) :=
        congrArg (vanishingQuotMap ω ↑S) (Subtype.ext (spTransvection_apply ω hAlt δ c x.1))
      change vanishingQuotMap ω ↑S ⟨(spTransvection ω hAlt δ c : V ≃ₗ[K] V) x.1, _⟩ =
        (spTransvection ωr hAltr (vanishingQuotMap ω ↑S ⟨δ, Submodule.subset_span hδ⟩) c :
          _ ≃ₗ[K] _) (vanishingQuotMap ω ↑S x)
      rw [h1, map_add, map_smul, map_smul, spTransvection_apply, reducedSymplecticForm_eval]
  refine le_antisymm ?_ (by
    change Subgroup.closure {t | ∃ δr ∈ (reducedCycleFinset ω S : Set _),
      t = spTransvection ωr hAltr δr c} ≤ _
    rw [Subgroup.closure_le]; rintro _ ⟨δr, hδr, rfl⟩
    simp only [Finset.mem_coe, reducedCycleFinset, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hδr
    obtain ⟨δ, hδ, rfl⟩ := hδr
    exact ⟨⟨_, hst (mem_vanishingMonodromyGroup_gen ω hAlt hδ c)⟩,
      mem_vanishingMonodromyGroup_gen ω hAlt hδ c, htr hδ⟩)
  rintro _ ⟨⟨g, hgS⟩, hg, rfl⟩
  change g ∈ Subgroup.closure {t | ∃ δ ∈ (S : Set V), t = spTransvection ω hAlt δ c} at hg
  refine Subgroup.closure_induction (k := {t | ∃ δ ∈ (S : Set V), t = spTransvection ω hAlt δ c})
    (p := fun x _ ↦ ∀ hxS : x ∈ stabilizingSymplecticSubgroup ω (vanishingSubspace K (S : Set V)),
      stabilizingToReduced ω hAlt ↑S ⟨x, hxS⟩ ∈ reducedMonodromyImage ω hAlt S c)
    (fun _ ⟨δ, hδ, h⟩ _ ↦ by
      subst h; rw [htr hδ, reducedMonodromyImage]
      have hmem : vanishingQuotMap ω ↑S ⟨δ, Submodule.subset_span hδ⟩ ∈
          (reducedCycleFinset ω S : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨δ, hδ⟩, Finset.mem_attach S _, rfl⟩)
      exact mem_vanishingMonodromyGroup_gen ωr hAltr hmem c)
    (fun hx ↦ by rw [show (⟨1, hx⟩ : stabilizingSymplecticSubgroup ω _) = 1 from rfl, map_one]
                 exact Subgroup.one_mem _)
    (fun a b ha hb iha ihb _ ↦ by
      rw [show (⟨a * b, _⟩ : stabilizingSymplecticSubgroup ω _) = ⟨a, hst' ha⟩ * ⟨b, hst' hb⟩
        from rfl, map_mul]; exact Subgroup.mul_mem _ (iha (hst' ha)) (ihb (hst' hb)))
    (fun a ha iha _ ↦ by
      rw [show (⟨a⁻¹, _⟩ : stabilizingSymplecticSubgroup ω _) = (⟨a, hst' ha⟩)⁻¹ from rfl, map_inv]
      exact Subgroup.inv_mem _ (iha (hst' ha))) hg hgS
/-- Fixed submodule `V^H` of a subgroup `H ≤ SymplecticAut ω`. -/
@[expose] def fixedSubmodule {ω : BilinForm K V} (H : Subgroup (SymplecticAut ω)) :
    Submodule K V where
  carrier := {v | ∀ g ∈ H, (g : V ≃ₗ[K] V) v = v}
  zero_mem' g _ := map_zero (g : V ≃ₗ[K] V)
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  smul_mem' _ _ hx g hg := by rw [map_smul, hx g hg]
/-- Membership characterization for `fixedSubmodule H`. -/
@[simp] theorem mem_fixedSubmodule {ω : BilinForm K V} {H : Subgroup (SymplecticAut ω)} {v : V} :
    v ∈ fixedSubmodule H ↔ ∀ g ∈ H, (g : V ≃ₗ[K] V) v = v := Iff.rfl
/-- `stabilizingToReduced` acts on cosets by the restricted symplectic automorphism. -/
@[simp] theorem stabilizingToReduced_apply_mk (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V)
    (g : stabilizingSymplecticSubgroup ω (vanishingSubspace K S)) (x : vanishingSubspace K S) :
    (stabilizingToReduced ω hAlt S g : VanishingReduced K ω S ≃ₗ[K] VanishingReduced K ω S)
      (vanishingQuotMap ω S x) = vanishingQuotMap ω S ⟨(g.1 : V ≃ₗ[K] V) x.1, (g.2 x.1).mpr x.2⟩ :=
  rfl
/-- `V^{G_geo} = E^⊥`, together with triviality of `G_geo` on `E_rad` and `V ⧸ E`. -/
theorem fixedSubmodule_vanishingMonodromyGroup_eq_orthogonal (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (S : Set V) {c : K} (hc : c ≠ 0) :
    fixedSubmodule (vanishingMonodromyGroup ω hAlt S c) = ω.orthogonal (vanishingSubspace K S) ∧
    (∀ x ∈ svcVanishingRadical ω S, ∀ g ∈ vanishingMonodromyGroup ω hAlt S c,
      (g : V ≃ₗ[K] V) x = x) ∧
    (∀ v : V, ∀ g ∈ vanishingMonodromyGroup ω hAlt S c,
      (g : V ≃ₗ[K] V) v - v ∈ vanishingSubspace K S) := by
  have hfix : fixedSubmodule (vanishingMonodromyGroup ω hAlt S c) =
      ω.orthogonal (vanishingSubspace K S) := by
    ext v; rw [mem_fixedSubmodule, BilinForm.mem_orthogonal_iff]
    refine ⟨fun hv ↦ ?_, fun hv g hg ↦ ?_⟩
    · refine (Submodule.span_le.mpr fun δ hδ ↦ ((ker_and_range_spTransvection_sub_id ω hAlt δ hc).1
        ▸ (by rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.id_apply, hv _ (mem_vanishingMonodromyGroup_gen ω hAlt hδ c), sub_self] :
          v ∈ LinearMap.ker (((spTransvection ω hAlt δ c : SymplecticAut ω) :
            V ≃ₗ[K] V).toLinearMap - LinearMap.id)) :
        v ∈ ω.orthogonal (K ∙ δ)) δ (Submodule.mem_span_singleton_self δ) :
        vanishingSubspace K S ≤ LinearMap.ker (ω.flip v))
    · exact Subgroup.closure_induction (k := {t | ∃ δ ∈ S, t = spTransvection ω hAlt δ c})
        (fun _ ⟨δ, hδ, h⟩ ↦ by
          subst h; rw [spTransvection_apply, hAlt.isRefl _ _ (hv δ (Submodule.subset_span hδ)),
            zero_smul, smul_zero, add_zero]) rfl
        (fun a b _ _ ha hb ↦ by change (a : V ≃ₗ[K] V) ((b : V ≃ₗ[K] V) v) = v; rw [hb, ha])
        (fun a _ ha ↦ (LinearEquiv.symm_apply_eq (a : V ≃ₗ[K] V)).mpr ha.symm) hg
  refine ⟨hfix, fun x hx g hg ↦ (hfix ▸ hx.2 : x ∈ fixedSubmodule _) g hg, fun v g hg ↦ ?_⟩
  exact Subgroup.closure_induction (k := {t | ∃ δ ∈ S, t = spTransvection ω hAlt δ c})
    (fun _ ⟨δ, hδ, h⟩ ↦ by
      subst h; rw [spTransvection_apply, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span hδ))) (by simp)
    (fun a b ha _ ihA ihB ↦ (show ((a * b : SymplecticAut ω) : V ≃ₗ[K] V) v - v =
        (a : V ≃ₗ[K] V) ((b : V ≃ₗ[K] V) v - v) + ((a : V ≃ₗ[K] V) v - v) by
          change (a : V ≃ₗ[K] V) ((b : V ≃ₗ[K] V) v) - v = _; rw [map_sub]; abel) ▸
      (vanishingSubspace K S).add_mem
        ((vanishingMonodromyGroup_le_stabilizing ω hAlt S c ha _).mpr ihB) ihA)
    (fun a ha ih ↦ (vanishingMonodromyGroup_le_stabilizing ω hAlt S c ha _).mp (by
      rw [map_sub, show (a : V ≃ₗ[K] V) (((a⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) v) = v from
        congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) v) (mul_inv_cancel a)]
      simpa using (vanishingSubspace K S).neg_mem ih)) hg
end ReducedVanishingSpace
/-! ### Section 2: Connected Graph, Dichotomy, Single `±`-Orbit Equivalence & Irreducibility -/
section ConnectedGraphAndSingleOrbit
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma span_le_of_transvection_invariant {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} (hConn : (nonOrthoGraph ω hAlt S).Connected) {c : K} (hc : c ≠ 0)
    {W : Submodule K V} (hstep_inv : ∀ δ ∈ S,
      W.map ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap ≤ W)
    {w₀ : V} (hw₀W : w₀ ∈ W) {δ₀ : V} (hδ₀S : δ₀ ∈ S) (hw₀δ₀ : ω w₀ δ₀ ≠ 0) :
    Submodule.span K (S : Set V) ≤ W := by
  have hstep : ∀ {u δ : V}, u ∈ W → δ ∈ S → ω u δ ≠ 0 → δ ∈ W := fun {u δ} huW hδS huδ ↦ by
    have htuW := hstep_inv δ hδS (Submodule.mem_map_of_mem huW)
    change u + c • (ω u δ • δ) ∈ W at htuW
    have hinv := W.smul_mem (c * ω u δ)⁻¹ (by simpa [← mul_smul] using W.sub_mem htuW huW)
    rwa [← mul_smul, inv_mul_cancel₀ (mul_ne_zero hc huδ), one_smul] at hinv
  refine Submodule.span_le.mpr fun s hs ↦ ?_; obtain ⟨p⟩ := hConn ⟨δ₀, hδ₀S⟩ ⟨s, hs⟩
  have hwalk : ∀ {a b : S}, (nonOrthoGraph ω hAlt S).Walk a b → a.1 ∈ W → b.1 ∈ W := fun pw ↦ by
    induction pw with
    | nil => exact id | @cons _ m _ hadj _ ih => exact fun haW ↦ ih (hstep haW m.2 hadj)
  exact hwalk p (hstep hw₀W hδ₀S hw₀δ₀)
/-- Generalized connected root-graph irreducibility criterion for any nonzero parameter `c`. -/
theorem actsIrreducibly_of_connected_nonOrthoGraph_param [Nontrivial V] {ω : BilinForm K V}
    (hAlt : ω.IsAlt) (hN : ω.Nondegenerate) {S : Finset V}
    (hSpan : Submodule.span K (S : Set V) = ⊤) (hConn : (nonOrthoGraph ω hAlt S).Connected)
    {H : Subgroup (SymplecticAut ω)} {c : K} (hc : c ≠ 0)
    (hTransv : ∀ δ ∈ S, spTransvection ω hAlt δ c ∈ H) : ActsIrreducibly H := by
  refine ⟨inferInstance, fun W hW ↦ (eq_or_ne W ⊥).imp_right fun hWb ↦ top_le_iff.mp ?_⟩
  obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWb
  obtain ⟨x, hx⟩ := exists_bilin_ne_zero_left hN hw₀_ne
  obtain ⟨δ₀, hδ₀S, hw₀δ₀⟩ : ∃ δ₀ ∈ S, ω w₀ δ₀ ≠ 0 := by
    by_contra! hall
    exact hx ((hSpan ▸ Submodule.span_le.mpr hall : _ ≤ LinearMap.ker _) Submodule.mem_top)
  exact hSpan ▸ span_le_of_transvection_invariant hAlt hConn hc (fun δ hδ ↦ hW _ (hTransv δ hδ))
    hw₀W hδ₀S hw₀δ₀
/-- Deligne dichotomy: for connected `S`, every `G_geo`-invariant `W ≤ V` has `E ≤ W ∨ W ≤ E^⊥`. -/
theorem vanishingSubspace_dichotomy_of_connected_nonOrthoGraph {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} (hConn : (nonOrthoGraph ω hAlt S).Connected) {c : K} (hc : c ≠ 0)
    {W : Submodule K V}
    (hW : ∀ g ∈ vanishingMonodromyGroup ω hAlt (S : Set V) c,
      W.map (g : V ≃ₗ[K] V).toLinearMap ≤ W) :
    vanishingSubspace K (S : Set V) ≤ W ∨ W ≤ ω.orthogonal (vanishingSubspace K (S : Set V)) := by
  by_cases hWo : W ≤ ω.orthogonal (vanishingSubspace K (S : Set V)); · exact Or.inr hWo
  left; rw [IsConcreteLE.le_iff] at hWo; push Not at hWo; obtain ⟨w₀, hw₀W, hnot⟩ := hWo
  rw [BilinForm.mem_orthogonal_iff] at hnot; push Not at hnot; obtain ⟨u, huE, huw₀⟩ := hnot
  obtain ⟨δ₀, hδ₀S, hw₀δ₀⟩ : ∃ δ₀ ∈ S, ω w₀ δ₀ ≠ 0 := by
    by_contra! hall; exact huw₀ ((Submodule.span_le.mpr fun s hs ↦
      hAlt.isRefl _ _ (hall s hs) : vanishingSubspace K _ ≤ LinearMap.ker (ω.flip w₀)) huE)
  exact span_le_of_transvection_invariant hAlt hConn hc
    (fun δ hδ ↦ hW _ (mem_vanishingMonodromyGroup_gen ω hAlt hδ c)) hw₀W hδ₀S hw₀δ₀
/-- All-parameter transvection subgroup `spTransvectionSubgroupOn ω hAlt S` stabilizes `E`. -/
theorem spTransvectionSubgroupOn_le_stabilizing (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) :
    spTransvectionSubgroupOn ω hAlt S ≤
      stabilizingSymplecticSubgroup ω (vanishingSubspace K S) := by
  change Subgroup.closure {t | ∃ δ ∈ S, ∃ c : K, t = spTransvection ω hAlt δ c} ≤ _
  rw [Subgroup.closure_le]; rintro _ ⟨δ, hδ, c, rfl⟩ x
  have hm := Submodule.smul_mem (vanishingSubspace K S) c
    (Submodule.smul_mem _ (ω x δ) (Submodule.subset_span hδ))
  exact ⟨fun hx ↦ by
      rw [spTransvection_apply] at hx; simpa using (vanishingSubspace K S).sub_mem hx hm,
    fun hx ↦ by rw [spTransvection_apply]; exact (vanishingSubspace K S).add_mem hx hm⟩
/-- Single `±`-orbit under `H ≤ spTransvectionSubgroupOn` implies `S ∩ E_rad = ∅` and connected
`nonOrthoGraph` on `S` and `Δ_red`. -/
theorem connected_nonOrthoGraph_of_single_pm_orbit_le_spTransvectionSubgroupOn {ω : BilinForm K V}
    (hAlt : ω.IsAlt) {S : Finset V} {H : Subgroup (SymplecticAut ω)}
    (hH : H ≤ spTransvectionSubgroupOn ω hAlt (S : Set V))
    (hNontriv : ∃ x ∈ S, ∃ y ∈ S, ω x y ≠ 0)
    (hOrbit : ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ H, (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ) :
    (∀ σ ∈ S, σ ∉ svcVanishingRadical ω (S : Set V)) ∧ (nonOrthoGraph ω hAlt S).Connected ∧
    (∀ [DecidableEq (VanishingReduced K ω (S : Set V))],
      (nonOrthoGraph (svcReducedSymplecticForm ω hAlt (S : Set V))
        (svcReducedSymplecticForm_isAlt ω hAlt (S : Set V))
          (reducedCycleFinset ω S)).Connected) := by
  obtain ⟨δ₀, hδ₀S, hδ₀orb⟩ := hOrbit; obtain ⟨x₀, hx₀S, y₀, hy₀S, hx₀y₀⟩ := hNontriv
  have hst := spTransvectionSubgroupOn_le_stabilizing ω hAlt (S : Set V)
  have hg_orth : ∀ g ∈ spTransvectionSubgroupOn ω hAlt (S : Set V),
      ∀ u ∈ ω.orthogonal (vanishingSubspace K (S : Set V)),
        (g : V ≃ₗ[K] V) u ∈ ω.orthogonal (vanishingSubspace K (S : Set V)) := fun g hg u hu ↦
    BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
      have hw' : w = (g : V ≃ₗ[K] V) (((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) w) :=
        congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) w) (mul_inv_cancel g).symm
      conv_lhs => rw [hw']
      rw [symplecticAut_preserve g]
      exact BilinForm.mem_orthogonal_iff.mp hu _ ((hst (Subgroup.inv_mem _ hg) w).mpr hw)
  have hδ₀_nrad : δ₀ ∉ ω.orthogonal (vanishingSubspace K (S : Set V)) := fun hmem ↦ by
    obtain ⟨g, hg, hgx⟩ := hδ₀orb x₀ hx₀S
    have hx₀ : x₀ ∈ ω.orthogonal (vanishingSubspace K (S : Set V)) := hgx.elim
      (fun h ↦ h ▸ hg_orth g (hH hg) δ₀ hmem)
      (fun h ↦ (neg_eq_iff_eq_neg.mp h.symm) ▸ (ω.orthogonal _).neg_mem (hg_orth g (hH hg) δ₀ hmem))
    exact hx₀y₀ (hAlt.isRefl _ _
      (BilinForm.mem_orthogonal_iff.mp hx₀ y₀ (Submodule.subset_span hy₀S)))
  have hnot_rad : ∀ σ ∈ S, σ ∉ svcVanishingRadical ω (S : Set V) := fun σ hσS hσrad ↦ by
    obtain ⟨g, hg, hgσ⟩ := hδ₀orb σ hσS
    have hgσ_o : (g : V ≃ₗ[K] V) δ₀ ∈ ω.orthogonal (vanishingSubspace K (S : Set V)) :=
      hgσ.elim (fun h ↦ h ▸ hσrad.2) (fun h ↦ h ▸ (ω.orthogonal _).neg_mem hσrad.2)
    have hδeq : ((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) ((g : V ≃ₗ[K] V) δ₀) = δ₀ :=
      congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) δ₀) (inv_mul_cancel g)
    exact hδ₀_nrad (hδeq ▸ hg_orth g⁻¹ (Subgroup.inv_mem _ (hH hg)) _ hgσ_o)
  let P : S → Prop := fun σ ↦ (nonOrthoGraph ω hAlt S).Reachable ⟨δ₀, hδ₀S⟩ σ
  let W : Submodule K V := Submodule.span K {v : V | ∃ σ : S, P σ ∧ σ.1 = v}
  have hW_orth : ∀ σ : S, ¬ P σ → ∀ u ∈ W, ω u σ.1 = 0 := fun σ hnot u hu ↦
    (Submodule.span_le.mpr (by rintro _ ⟨a, haP, rfl⟩; change ω a.1 σ.1 = 0; by_contra hadj
                               exact hnot (haP.trans (SimpleGraph.Adj.reachable hadj))) :
      W ≤ LinearMap.ker (ω.flip σ.1)) hu
  have hG_inv : ∀ g ∈ spTransvectionSubgroupOn ω hAlt (S : Set V),
      (∀ u ∈ W, (g : V ≃ₗ[K] V) u ∈ W) ∧ (∀ u ∈ W, ((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) u ∈ W) :=
    fun g hg ↦ Subgroup.closure_induction (fun _ ⟨μ, hμ, _, h⟩ ↦ h ▸ by
      rw [spTransvection_inv]; by_cases hPμ : P ⟨μ, hμ⟩
      · have hμW : μ ∈ W := Submodule.subset_span ⟨⟨μ, hμ⟩, hPμ, rfl⟩
        exact ⟨fun _ hu ↦ W.add_mem hu (W.smul_mem _ (W.smul_mem _ hμW)),
          fun _ hu ↦ W.add_mem hu (W.smul_mem _ (W.smul_mem _ hμW))⟩
      · refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
          · rw [spTransvection_apply, hW_orth ⟨μ, hμ⟩ hPμ u hu, zero_smul, smul_zero, add_zero]
            exact hu) ⟨fun _ h ↦ h, fun _ h ↦ h⟩
      (fun a b _ _ ha hb ↦ ⟨fun u hu ↦ ha.1 _ (hb.1 u hu), fun u hu ↦ by
        change (((b⁻¹ * a⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) u) ∈ W; exact hb.2 _ (ha.2 u hu)⟩)
      (fun _ _ h ↦ ⟨h.2, h.1⟩) hg
  have hW_eq_E : vanishingSubspace K (S : Set V) ≤ W := Submodule.span_le.mpr fun σ hσS ↦ by
    obtain ⟨g, hg, hgx⟩ := hδ₀orb σ hσS
    have hgW := (hG_inv g (hH hg)).1 δ₀
      (Submodule.subset_span ⟨⟨δ₀, hδ₀S⟩, SimpleGraph.Reachable.refl _, rfl⟩)
    exact hgx.elim (fun h ↦ h ▸ hgW) (fun h ↦ (neg_eq_iff_eq_neg.mp h.symm) ▸ W.neg_mem hgW)
  have hallP : ∀ σ : S, P σ := fun σ ↦ by
    by_contra hnot
    exact hnot_rad σ.1 σ.2 ⟨Submodule.subset_span σ.2,
      BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ hW_orth σ hnot w (hW_eq_E hw)⟩
  have hConn : (nonOrthoGraph ω hAlt S).Connected :=
    { preconnected := fun u v ↦ (hallP u).symm.trans (hallP v), nonempty := ⟨⟨δ₀, hδ₀S⟩⟩ }
  refine ⟨hnot_rad, hConn, fun {_} ↦ ?_⟩
  let φ : nonOrthoGraph ω hAlt S →g nonOrthoGraph (svcReducedSymplecticForm ω hAlt (S : Set V))
      (svcReducedSymplecticForm_isAlt ω hAlt (S : Set V)) (reducedCycleFinset ω S) :=
    ⟨fun x ↦ ⟨vanishingQuotMap ω ↑S ⟨x.1, Submodule.subset_span x.2⟩,
      Finset.mem_image.mpr ⟨x, Finset.mem_attach S _, rfl⟩⟩,
     fun h ↦ by rw [nonOrthoGraph_adj_iff, reducedSymplecticForm_eval]; exact h⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨φ ⟨δ₀, hδ₀S⟩⟩ }
  obtain ⟨a, haS, haeq⟩ := by simpa [reducedCycleFinset] using u.2
  obtain ⟨b, hbS, hbeq⟩ := by simpa [reducedCycleFinset] using v.2
  obtain ⟨p⟩ := hConn ⟨a, haS⟩ ⟨b, hbS⟩
  exact (Subtype.ext haeq : φ ⟨a, haS⟩ = u) ▸ (Subtype.ext hbeq : φ ⟨b, hbS⟩ = v) ▸ ⟨p.map φ⟩
/-- Single `±`-orbit connectedness theorem (*Weil I* Lem 5.3 / *SGA 7 II* XVIII). -/
theorem connected_nonOrthoGraph_of_single_pm_orbit {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} {c : K} (hNontriv : ∃ x ∈ S, ∃ y ∈ S, ω x y ≠ 0)
    (hOrbit : ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set V) c,
      (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ) :
    (∀ σ ∈ S, σ ∉ svcVanishingRadical ω (S : Set V)) ∧ (nonOrthoGraph ω hAlt S).Connected ∧
    (∀ [DecidableEq (VanishingReduced K ω (S : Set V))],
      (nonOrthoGraph (svcReducedSymplecticForm ω hAlt (S : Set V))
        (svcReducedSymplecticForm_isAlt ω hAlt (S : Set V)) (reducedCycleFinset ω S)).Connected) :=
  connected_nonOrthoGraph_of_single_pm_orbit_le_spTransvectionSubgroupOn hAlt
    (Subgroup.closure_mono
      (show {t | ∃ δ ∈ (S : Set V), t = spTransvection ω hAlt δ c} ⊆
          {t | ∃ δ ∈ (S : Set V), ∃ c : K, t = spTransvection ω hAlt δ c} from
        fun _ ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, c, h⟩)) hNontriv hOrbit
private lemma edge_transvection_transport {ω : BilinForm K V} (hAlt : ω.IsAlt) {x y : V} {t : K}
    (ht : t * ω x y = 1) :
    ((spTransvection ω hAlt x t * spTransvection ω hAlt y t : SymplecticAut ω) :
      V ≃ₗ[K] V) x = y := by
  have h1 : ((spTransvection ω hAlt y t : SymplecticAut ω) : V ≃ₗ[K] V) x = x + y := by
    rw [spTransvection_apply, ← mul_smul, ht, one_smul]
  change ((spTransvection ω hAlt x t : SymplecticAut ω) : V ≃ₗ[K] V)
    (((spTransvection ω hAlt y t : SymplecticAut ω) : V ≃ₗ[K] V) x) = y
  rw [h1, spTransvection_apply, ω.add_left, hAlt.self_eq_zero x, zero_add, ← mul_smul,
    ← hAlt.neg_eq x y, mul_neg, ht, neg_one_smul]; abel
private lemma single_orbit_of_connected_edge_step {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} {H : Subgroup (SymplecticAut ω)}
    (hConn : (nonOrthoGraph ω hAlt S).Connected)
    (hedge : ∀ a ∈ S, ∀ b ∈ S, ω a b ≠ 0 → ∃ g ∈ H, (g : V ≃ₗ[K] V) a = b) :
    ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ H, (g : V ≃ₗ[K] V) δ₀ = σ := by
  obtain ⟨⟨δ₀, hδ₀S⟩⟩ := hConn.nonempty
  refine ⟨δ₀, hδ₀S, fun σ hσS ↦ ?_⟩; obtain ⟨p⟩ := hConn ⟨δ₀, hδ₀S⟩ ⟨σ, hσS⟩
  have hwalk : ∀ {a b : S}, (nonOrthoGraph ω hAlt S).Walk a b →
      ∃ g ∈ H, (g : V ≃ₗ[K] V) a.1 = b.1 := fun pw ↦ by
    induction pw with
    | nil => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | @cons a m b hadj _ ih =>
      obtain ⟨g₂, hg₂, hg₂m⟩ := ih; obtain ⟨g₁, hg₁, hg₁a⟩ := hedge a.1 a.2 m.1 m.2 hadj
      exact ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ hg₁, by
        change (g₂ : V ≃ₗ[K] V) ((g₁ : V ≃ₗ[K] V) a.1) = b.1; rw [hg₁a, hg₂m]⟩
  exact hwalk p
/-- Connected `nonOrthoGraph ω hAlt S` implies `S` is a single `spTransvectionSubgroupOn` orbit. -/
theorem single_orbit_of_connected_nonOrthoGraph {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} (hConn : (nonOrthoGraph ω hAlt S).Connected) :
    ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ spTransvectionSubgroupOn ω hAlt (S : Set V),
      (g : V ≃ₗ[K] V) δ₀ = σ :=
  single_orbit_of_connected_edge_step hAlt hConn fun a ha b hb hab ↦
    ⟨spTransvection ω hAlt a (ω a b)⁻¹ * spTransvection ω hAlt b (ω a b)⁻¹,
      Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, ha, (ω a b)⁻¹, rfl⟩)
        (Subgroup.subset_closure ⟨b, hb, (ω a b)⁻¹, rfl⟩),
      edge_transvection_transport hAlt (inv_mul_cancel₀ hab)⟩
/-- Connectedness of `nonOrthoGraph ω hAlt S` iff `S` is a single `±`-orbit of
`spTransvectionSubgroupOn ω hAlt S`. -/
theorem connected_nonOrthoGraph_iff_single_pm_orbit {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} (hNontriv : ∃ x ∈ S, ∃ y ∈ S, ω x y ≠ 0) :
    (nonOrthoGraph ω hAlt S).Connected ↔
      ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ spTransvectionSubgroupOn ω hAlt (S : Set V),
        (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ :=
  ⟨fun hConn ↦ let ⟨δ₀, hδ₀, h⟩ := single_orbit_of_connected_nonOrthoGraph hAlt hConn
     ⟨δ₀, hδ₀, fun σ hσ ↦ let ⟨g, hg, hgx⟩ := h σ hσ; ⟨g, hg, Or.inl hgx⟩⟩,
   fun hOrb ↦ (connected_nonOrthoGraph_of_single_pm_orbit_le_spTransvectionSubgroupOn hAlt le_rfl
     hNontriv hOrb).2.1⟩
/-- Unimodular (`c * ω x y = ±1`) connectedness iff single `±`-orbit under `G_geo`. -/
theorem connected_nonOrthoGraph_iff_single_pm_orbit_unimodular {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} {c : K} (hNontriv : ∃ x ∈ S, ∃ y ∈ S, ω x y ≠ 0)
    (hUnim : ∀ x ∈ S, ∀ y ∈ S, ω x y ≠ 0 → c * ω x y = 1 ∨ c * ω x y = -1) :
    (nonOrthoGraph ω hAlt S).Connected ↔
      ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set V) c,
        (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ := by
  refine ⟨fun hConn ↦ ?_, fun hOrb ↦
    (connected_nonOrthoGraph_of_single_pm_orbit hAlt hNontriv hOrb).2.1⟩
  obtain ⟨δ₀, hδ₀, h⟩ := single_orbit_of_connected_edge_step hAlt hConn fun a ha b hb hab ↦
    (hUnim a ha b hb hab).elim
      (fun h1 ↦ ⟨spTransvection ω hAlt a c * spTransvection ω hAlt b c,
        Subgroup.mul_mem _ (mem_vanishingMonodromyGroup_gen ω hAlt ha c)
          (mem_vanishingMonodromyGroup_gen ω hAlt hb c), edge_transvection_transport hAlt h1⟩)
      (fun hm1 ↦ ⟨(spTransvection ω hAlt a c)⁻¹ * (spTransvection ω hAlt b c)⁻¹,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem_vanishingMonodromyGroup_gen ω hAlt ha c))
          (Subgroup.inv_mem _ (mem_vanishingMonodromyGroup_gen ω hAlt hb c)), by
          simp only [spTransvection_inv]
          exact edge_transvection_transport hAlt (by rw [neg_mul, hm1, neg_neg])⟩)
  exact ⟨δ₀, hδ₀, fun σ hσ ↦ let ⟨g, hg, hgx⟩ := h σ hσ; ⟨g, hg, Or.inl hgx⟩⟩
/-- Combined single-`±`-orbit package (*Weil I* Lem 5.3 & Prop 5.4 / *SGA 7 II* XVIII Thm 6.6). -/
theorem deligne_single_orbit_dichotomy_and_irreducibility {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {S : Finset V} {c : K} (hc : c ≠ 0) (hNontriv : ∃ x ∈ S, ∃ y ∈ S, ω x y ≠ 0)
    (hOrbit : ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set V) c,
      (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ)
    [DecidableEq (VanishingReduced K ω (S : Set V))] :
    (∀ σ ∈ S, σ ∉ svcVanishingRadical ω (S : Set V)) ∧ (nonOrthoGraph ω hAlt S).Connected ∧
    ActsIrreducibly (reducedMonodromyImage ω hAlt S c) ∧
    (∀ W : Submodule K V, (∀ g ∈ vanishingMonodromyGroup ω hAlt (S : Set V) c,
        W.map (g : V ≃ₗ[K] V).toLinearMap ≤ W) →
      vanishingSubspace K (S : Set V) ≤ W ∨ W ≤ ω.orthogonal (vanishingSubspace K (S : Set V))) ∧
    fixedSubmodule (vanishingMonodromyGroup ω hAlt (S : Set V) c) =
      ω.orthogonal (vanishingSubspace K (S : Set V)) := by
  obtain ⟨hnotrad, hConn, hConnRed⟩ :=
    connected_nonOrthoGraph_of_single_pm_orbit hAlt hNontriv hOrbit
  have _ := nontrivial_vanishingReduced_of_nonOrtho ω hAlt hNontriv
  exact ⟨hnotrad, hConn, actsIrreducibly_of_connected_nonOrthoGraph_param
    (svcReducedSymplecticForm_isAlt ω hAlt _) (nondegenerate_reducedSymplecticForm ω hAlt _)
    (span_reducedCycleFinset_eq_top ω S) hConnRed hc
    (fun _ h ↦ mem_vanishingMonodromyGroup_gen _ _ h c),
    fun _ hW ↦ vanishingSubspace_dichotomy_of_connected_nonOrthoGraph hAlt hConn hc hW,
    (fixedSubmodule_vanishingMonodromyGroup_eq_orthogonal ω hAlt _ hc).1⟩
end ConnectedGraphAndSingleOrbit
/-! ### Section 3: Full `Sp(E_red)` Monodromy Closure & Tensor-Power Lie Semisimplicity -/
section FullSymplecticAndTensorSemisimplicity
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
private theorem spTransvectionSubgroupOn_rootSubset_add [CharZero K]
    {ω : BilinForm K U} (hAlt : ω.IsAlt) (hN : ω.Nondegenerate) {S : Finset U}
    (hSpan : Submodule.span K (S : Set U) = ⊤) (hConn : (nonOrthoGraph ω hAlt S).Connected) :
    ∀ x ∈ {u : U | ∀ c : K, spTransvection ω hAlt u c ∈ spTransvectionSubgroupOn ω hAlt ↑S},
    ∀ y ∈ {u : U | ∀ c : K, spTransvection ω hAlt u c ∈ spTransvectionSubgroupOn ω hAlt ↑S},
      x + y ∈
        {u : U | ∀ c : K, spTransvection ω hAlt u c ∈ spTransvectionSubgroupOn ω hAlt ↑S} := by
  let H := spTransvectionSubgroupOn ω hAlt (S : Set U)
  let O : Set U := {u : U | ∀ c : K, spTransvection ω hAlt u c ∈ H}
  have hS_sub : (S : Set U) ⊆ O := fun δ hδ c ↦ Subgroup.subset_closure ⟨δ, hδ, c, rfl⟩
  have hsmul : ∀ (a : K) {x : U}, x ∈ O → a • x ∈ O := fun a _ hx c ↦
    (spTransvection_smul_vec ω hAlt _ _ _).symm ▸ hx (c * a ^ 2)
  have hneg : ∀ {x : U}, x ∈ O → -x ∈ O := fun hx ↦ by simpa using hsmul (-1) hx
  have hadj : ∀ {x y : U}, x ∈ O → y ∈ O → ω x y ≠ 0 → x + y ∈ O := fun {x y} hx hy hxy ↦ by
    have h := fun c ↦ (conj_spTransvection ω hAlt (spTransvection ω hAlt y (ω x y)⁻¹) x c) ▸
      H.mul_mem (H.mul_mem (hy (ω x y)⁻¹) (hx c)) (H.inv_mem (hy (ω x y)⁻¹))
    simpa [O, spTransvection_apply, ← mul_smul, inv_mul_cancel₀ hxy] using h
  have hpg : ∀ {x y z : U}, x ∈ O → y ∈ O → ω x y = 0 → z ∈ O →
      ω x z ≠ 0 → ω y z ≠ 0 → ω x z + ω y z ≠ 0 → x + y ∈ O :=
    fun {x y z} hx hy hxy hz hxz hyz hs ↦ by
      simpa [add_assoc, add_left_comm] using hadj (hadj (hadj hx hz hxz) hy (by
        rw [ω.add_left, hxy, zero_add]; exact fun h ↦ hyz (hAlt.isRefl _ _ h))) (hneg hz) (by
          rw [ω.neg_right, ω.add_left, ω.add_left, hAlt.self_eq_zero z, add_zero, neg_ne_zero]
          exact hs)
  have hexS : ∀ {u : U}, u ≠ 0 → ∃ s ∈ S, ω u s ≠ 0 := fun {u} hu0 ↦ by
    obtain ⟨v, hv⟩ := exists_bilin_ne_zero_left hN hu0; by_contra! h
    exact hv ((hSpan ▸ Submodule.span_le.mpr h : _ ≤ LinearMap.ker _) Submodule.mem_top)
  have hpair : ∀ {x y z : U}, x ∈ O → y ∈ O → ω x y = 0 → z ∈ O →
      ω x z ≠ 0 → ω y z ≠ 0 → x + y ∈ O := fun {x y z} hx hy hxy hz hxz hyz ↦ by
    by_cases hs : ω x z + ω y z ≠ 0; · exact hpg hx hy hxy hz hxz hyz hs
    push Not at hs
    by_cases hxy0 : x + y = 0
    · exact hxy0.symm ▸ fun c ↦ by rw [spTransvection_zero_left]; exact H.one_mem
    obtain ⟨w, hwS, hxyw⟩ := hexS hxy0
    have hs2 : ∀ {a b : U}, a ∈ O → b ∈ O → ω a b = 0 → ω a z ≠ 0 → ω b z ≠ 0 →
        ω a z + ω b z = 0 → ω a w = 0 → ω b w ≠ 0 → a + b ∈ O :=
      fun {a b} ha hb hab haz hbz hsz haw hbw ↦ by
        have h2 := hpg ha (hsmul 2 hb) (by rw [ω.smul_right, hab, mul_zero]) hz haz
          (by rw [ω.smul_left]; exact mul_ne_zero (by norm_num) hbz)
          (by rw [ω.smul_left]; intro h0; exact hbz (by linear_combination h0 - hsz))
        simpa [two_smul, add_assoc] using hpg h2 (hneg hb)
          (by rw [ω.neg_right, ω.add_left, ω.smul_left, hab, hAlt.self_eq_zero b, mul_zero]; ring)
          (hS_sub hwS)
          (by rw [ω.add_left, ω.smul_left, haw, zero_add]; exact mul_ne_zero (by norm_num) hbw)
          (by simpa [ω.neg_left] using hbw) (fun h0 ↦ hbw (by
            rw [ω.add_left, ω.smul_left, ω.neg_left, haw, zero_add] at h0; linear_combination h0))
    by_cases hxw : ω x w = 0
    · exact hs2 hx hy hxy hxz hyz hs hxw (by simpa [ω.add_left, hxw] using hxyw)
    · by_cases hyw : ω y w = 0
      · exact add_comm y x ▸ hs2 hy hx (hAlt.isRefl _ _ hxy) hyz hxz
          (by linear_combination hs) hyw hxw
      · exact hpg hx hy hxy (hS_sub hwS) hxw hyw (by rwa [ω.add_left] at hxyw)
  intro x hx y hy; by_cases hx0 : x = 0; · simpa [hx0] using hy
  by_cases hy0 : y = 0; · simpa [hy0] using hx
  by_cases hxy : ω x y ≠ 0; · exact hadj hx hy hxy
  push Not at hxy; obtain ⟨a₀, ha₀S, hxa₀⟩ := hexS hx0; obtain ⟨b₀, hb₀S, hyb₀⟩ := hexS hy0
  obtain ⟨p⟩ := hConn ⟨a₀, ha₀S⟩ ⟨b₀, hb₀S⟩
  have hwalk : ∀ {m b : S}, (nonOrthoGraph ω hAlt S).Walk m b → ∀ a ∈ O,
      ω a m.1 ≠ 0 → ω x a ≠ 0 → ω y b.1 ≠ 0 → x + y ∈ O := fun pw ↦ by
    induction pw with
    | @nil m =>
      intro a ha ham hxa hym
      by_cases hya : ω y a ≠ 0; · exact hpair hx hy hxy ha hxa hya
      by_cases hxm : ω x m.1 ≠ 0; · exact hpair hx hy hxy (hS_sub m.2) hxm hym
      push Not at hya hxm
      exact hpair hx hy hxy (hadj ha (hS_sub m.2) ham)
        (by rwa [ω.add_right, hxm, add_zero]) (by rwa [ω.add_right, hya, zero_add])
    | @cons m n b hmn _ ih =>
      intro a ha ham hxa hyb
      by_cases hxm : ω x m.1 ≠ 0; · exact ih m.1 (hS_sub m.2) hmn hxm hyb
      by_cases han : ω a n.1 ≠ 0; · exact ih a ha han hxa hyb
      push Not at hxm han
      exact ih (a + m.1) (hadj ha (hS_sub m.2) ham)
        (by rwa [ω.add_left, han, zero_add]) (by rwa [ω.add_right, hxm, add_zero]) hyb
  match p with
  | .nil => exact hpair hx hy hxy (hS_sub ha₀S) hxa₀ hyb₀
  | .cons h0 q => exact hwalk q a₀ (hS_sub ha₀S) h0 hxa₀ hyb₀
/-- Over char 0, a connected spanning set `S` generates all of `SymplecticAut ω`. -/
theorem spTransvectionSubgroupOn_eq_top_of_connected_span [CharZero K] [Module.Finite K U]
    {ω : BilinForm K U} (hAlt : ω.IsAlt) (hN : ω.Nondegenerate) {S : Finset U}
    (hSpan : Submodule.span K (S : Set U) = ⊤) (hConn : (nonOrthoGraph ω hAlt S).Connected) :
    spTransvectionSubgroupOn ω hAlt (S : Set U) = spTransvectionSubgroup ω hAlt ∧
    spTransvectionSubgroupOn ω hAlt (S : Set U) = ⊤ := by
  have hS : spTransvectionSubgroupOn ω hAlt (S : Set U) = spTransvectionSubgroup ω hAlt := by
    let H := spTransvectionSubgroupOn ω hAlt (S : Set U)
    refine le_antisymm (Subgroup.closure_mono fun _ ⟨δ, _, c, h⟩ ↦ ⟨δ, c, h⟩) ?_
    change Subgroup.closure _ ≤ H; rw [Subgroup.closure_le]
    let O : Submodule K U :=
      { carrier := {x : U | ∀ c : K, spTransvection ω hAlt x c ∈ H}
        zero_mem' := fun c ↦ by rw [spTransvection_zero_left]; exact H.one_mem
        add_mem' := fun ha hb ↦
          spTransvectionSubgroupOn_rootSubset_add hAlt hN hSpan hConn _ ha _ hb
        smul_mem' := fun a _ hx c ↦ by rw [spTransvection_smul_vec]; exact hx (c * a ^ 2) }
    exact fun _ ⟨_, c, h⟩ ↦ h ▸ (hSpan ▸ Submodule.span_le.mpr fun δ hδ c ↦
      Subgroup.subset_closure ⟨δ, hδ, c, rfl⟩ : (⊤ : Submodule K U) ≤ O) Submodule.mem_top c
  exact ⟨hS, hS.trans (spTransvectionSubgroup_eq_top hAlt hN)⟩
/-- Lie subalgebra generated by `{symplecticPLVariation ω δ 1 | δ ∈ S}`. -/
@[expose] def vanishingLieSubalgebra (ω : BilinForm K U) (S : Set U) :
    LieSubalgebra K (Module.End K U) :=
  LieSubalgebra.lieSpan K (Module.End K U) {X | ∃ δ ∈ S, X = symplecticPLVariation ω δ 1}
/-- `vanishingLieSubalgebra ω S` lies inside Mathlib's `skewAdjointLieSubalgebra ω`. -/
theorem vanishingLieSubalgebra_le_skewAdjoint (ω : BilinForm K U) (hAlt : ω.IsAlt) (S : Set U) :
    vanishingLieSubalgebra ω S ≤ skewAdjointLieSubalgebra ω :=
  LieSubalgebra.lieSpan_le.mpr fun _ ⟨δ, _, h⟩ ↦ h ▸ by
    change symplecticPLVariation ω δ 1 ∈ LinearMap.skewAdjointSubmodule ω
    rw [LinearMap.mem_skewAdjointSubmodule]; intro u v
    change ω (symplecticPLVariation ω δ 1 u) v = ω u (-(symplecticPLVariation ω δ 1 v))
    rw [ω.neg_right, symplecticPLVariation_apply, symplecticPLVariation_apply, one_smul,
      one_smul, ω.smul_left, ω.smul_right, ← hAlt.neg_eq v δ]; ring
private lemma spTransvection_conj_lie [CharZero K] (ω : BilinForm K U) (hAlt : ω.IsAlt)
    (μ : U) (t : K) (X : Module.End K U) :
    ((spTransvection ω hAlt μ t : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ∘ₗ X ∘ₗ
        (((spTransvection ω hAlt μ t)⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap =
      X + t • ⁅symplecticPLVariation ω μ 1, X⁆ +
        (t ^ 2 / 2) • ⁅symplecticPLVariation ω μ 1, ⁅symplecticPLVariation ω μ 1, X⁆⁆ := by
  ext v; let N := symplecticPLVariation ω μ 1
  have hN2 : ∀ w : U, N (N w) = 0 := fun w ↦
    LinearMap.congr_fun (symplecticPLVariation_comp_eq_zero ω hAlt μ 1 1) w
  have hv : ∀ (s : K) w, ((spTransvection ω hAlt μ s : SymplecticAut ω) : U ≃ₗ[K] U) w =
      w + s • N w := fun s w ↦ by simp [N, spTransvection_apply, symplecticPLVariation_apply]
  have h1 : (((spTransvection ω hAlt μ t : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ∘ₗ X ∘ₗ
      (((spTransvection ω hAlt μ t)⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap) v =
      X v - t • X (N v) + t • N (X v) - (t ^ 2) • N (X (N v)) := by
    change ((spTransvection ω hAlt μ t : SymplecticAut ω) : U ≃ₗ[K] U)
      (X ((((spTransvection ω hAlt μ t)⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U) v)) = _
    rw [spTransvection_inv, hv (-t), map_add, map_smul, hv t, map_add, map_smul, smul_add,
      smul_smul, neg_smul, mul_neg, ← sq]; module
  have hbr2 : ⁅N, ⁅N, X⁆⁆ v = (-2 : K) • N (X (N v)) := by
    change N (N (X v) - X (N v)) - (N (X (N v)) - X (N (N v))) = _
    rw [map_sub, hN2, hN2, zero_sub, map_zero, sub_zero]; module
  change _ = X v + t • (N (X v) - X (N v)) + (t ^ 2 / 2) • (⁅N, ⁅N, X⁆⁆ v)
  rw [h1, hbr2, smul_smul, show t ^ 2 / 2 * (-2 : K) = -(t ^ 2) by field_simp]; module
private lemma spTransvection_conj_var (ω : BilinForm K U) (g : SymplecticAut ω) (u : U) :
    (g : U ≃ₗ[K] U).toLinearMap ∘ₗ symplecticPLVariation ω u 1 ∘ₗ
        ((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap =
      symplecticPLVariation ω ((g : U ≃ₗ[K] U) u) 1 := by
  ext v; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    symplecticPLVariation_apply, one_smul, map_smul]
  have h := symplecticAut_preserve g (((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U) v) u
  rw [show (g : U ≃ₗ[K] U) (((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U) v) = v from
    congrArg (fun k : SymplecticAut ω ↦ (k : U ≃ₗ[K] U) v) (mul_inv_cancel g)] at h; rw [h]
private lemma spTransvection_closure_conj [CharZero K] (ω : BilinForm K U) (hAlt : ω.IsAlt)
    (S₀ : Set U) (M : Submodule K (Module.End K U))
    (hbr : ∀ μ ∈ S₀, ∀ X ∈ M, ⁅symplecticPLVariation ω μ 1, X⁆ ∈ M)
    {g : SymplecticAut ω} (hg : g ∈ spTransvectionSubgroupOn ω hAlt S₀) :
    (∀ X ∈ M, (g : U ≃ₗ[K] U).toLinearMap ∘ₗ X ∘ₗ
      ((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ∈ M) ∧
    (∀ X ∈ M, ((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ∘ₗ X ∘ₗ
      (g : U ≃ₗ[K] U).toLinearMap ∈ M) := by
  have hc : ∀ x y : SymplecticAut ω, (((x * y : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap) =
      (x : U ≃ₗ[K] U).toLinearMap ∘ₗ (y : U ≃ₗ[K] U).toLinearMap := fun _ _ ↦ rfl
  have hgen : ∀ μ ∈ S₀, ∀ t₀ : K, ∀ X ∈ M,
      ((spTransvection ω hAlt μ t₀ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ∘ₗ X ∘ₗ
        (((spTransvection ω hAlt μ t₀)⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ∈ M :=
    fun μ hμ t₀ X hX ↦ by
      rw [spTransvection_conj_lie ω hAlt μ t₀ X]
      exact M.add_mem (M.add_mem hX (M.smul_mem t₀ (hbr μ hμ X hX)))
        (M.smul_mem (t₀ ^ 2 / 2) (hbr μ hμ _ (hbr μ hμ X hX)))
  refine Subgroup.closure_induction (fun _ ⟨μ, hμ, t₀, h⟩ ↦ h ▸ ⟨hgen μ hμ t₀, fun X hX ↦ by
      simpa [spTransvection_inv] using hgen μ hμ (-t₀) X hX⟩)
    ⟨fun _ h ↦ by simpa using h, fun _ h ↦ by simpa using h⟩
    (fun _ _ _ _ ha hb ↦ ⟨fun X hX ↦ by
        rw [hc, _root_.mul_inv_rev, hc]; simp only [LinearMap.comp_assoc]; exact ha.1 _ (hb.1 X hX),
      fun X hX ↦ by
        rw [_root_.mul_inv_rev, hc, hc]; simp only [LinearMap.comp_assoc]
        exact hb.2 _ (ha.2 X hX)⟩) (fun _ _ h ↦ ⟨h.2, h.1⟩) hg
/-- Semisimplicity of `vanishingLieSubalgebra` and Weyl complete reducibility on `U^{⊗(m+1)}`. -/
theorem vanishingLieSubalgebra_semisimple_and_tensorPower_complete_reducible [CharZero K]
    [Module.Finite K U] [Nontrivial U] {ω : BilinForm K U} (hAlt : ω.IsAlt)
    (hN : ω.Nondegenerate) {S : Finset U} (hSpan : Submodule.span K (S : Set U) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S).Connected) :
    LieModule.IsIrreducible K (vanishingLieSubalgebra ω (S : Set U)) U ∧
    LieAlgebra.HasTrivialRadical K (vanishingLieSubalgebra ω (S : Set U)) ∧
    (∀ m : ℕ, Dwork.IsLieSemisimple K (vanishingLieSubalgebra ω (S : Set U))
      (TensorSuccPower K U m)) := by
  let L := vanishingLieSubalgebra ω (S : Set U)
  have hL_irr : LieModule.IsIrreducible K L U := by
    have hirr := actsIrreducibly_of_connected_nonOrthoGraph_param
      (H := vanishingMonodromyGroup ω hAlt (S : Set U) 1) hAlt hN hSpan hConn
      one_ne_zero fun _ h ↦ mem_vanishingMonodromyGroup_gen ω hAlt h 1
    refine LieModule.IsIrreducible.mk fun P hPne ↦ ?_
    have hinv : ∀ g ∈ vanishingMonodromyGroup ω hAlt (S : Set U) 1,
        P.toSubmodule.map (g : U ≃ₗ[K] U).toLinearMap ≤ P.toSubmodule := fun g hg ↦ by
      suffices P.toSubmodule.map (g : U ≃ₗ[K] U).toLinearMap ≤ P.toSubmodule ∧
          P.toSubmodule.map ((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ≤ P.toSubmodule from
        this.1
      refine Subgroup.closure_induction
        (k := {t | ∃ δ ∈ (S : Set U), t = spTransvection ω hAlt δ 1})
        (fun _ ⟨δ, hδ, h⟩ ↦ h ▸ ⟨fun _ ⟨v, hv, e⟩ ↦ e ▸ by
          rw [LinearEquiv.coe_toLinearMap, spTransvection_apply]
          exact P.add_mem hv (P.lie_mem (x := ⟨_, LieSubalgebra.subset_lieSpan ⟨δ, hδ, rfl⟩⟩) hv),
          fun _ ⟨v, hv, e⟩ ↦ e ▸ by
          rw [spTransvection_inv, LinearEquiv.coe_toLinearMap, spTransvection_apply, neg_smul]
          exact P.add_mem hv (P.neg_mem
            (P.lie_mem (x := ⟨_, LieSubalgebra.subset_lieSpan ⟨δ, hδ, rfl⟩⟩) hv))⟩)
        ⟨fun _ ⟨_, hv, h⟩ ↦ h ▸ hv, fun _ ⟨_, hv, h⟩ ↦ h ▸ hv⟩
        (fun _ _ _ _ ha hb ↦ ⟨fun _ ⟨_, hv, h⟩ ↦ h ▸ ha.1 (Submodule.mem_map_of_mem
            (hb.1 (Submodule.mem_map_of_mem hv))),
          fun _ ⟨_, hv, h⟩ ↦ h ▸ hb.2 (Submodule.mem_map_of_mem
            (ha.2 (Submodule.mem_map_of_mem hv)))⟩)
        (fun _ _ h ↦ ⟨h.2, h.1⟩) hg
    exact (hirr.2 P.toSubmodule hinv).elim
      (fun hbot ↦ absurd (SetLike.ext fun v ↦ SetLike.ext_iff.mp hbot v : P = ⊥) hPne)
      (fun htop ↦ SetLike.ext fun v ↦ SetLike.ext_iff.mp htop v)
  have h_sp := (spTransvectionSubgroupOn_eq_top_of_connected_span hAlt hN hSpan hConn).2
  have hN_all : ∀ x : U, symplecticPLVariation ω x 1 ∈ L := fun x ↦ by
    by_cases hx0 : x = 0; · rw [hx0, symplecticPLVariation_zero_cycle]; exact L.zero_mem
    obtain ⟨δ₀, hδ₀S, hδ₀ne⟩ : ∃ δ₀ ∈ S, δ₀ ≠ 0 := by
      by_contra! hall; exact bot_ne_top (top_le_iff.mp (hSpan ▸ Submodule.span_le.mpr
        fun s hs ↦ by simp [hall s hs]))
    obtain ⟨g, _, hgx⟩ := exists_spTransvectionSubgroup_apply_eq hAlt hN hδ₀ne hx0
    rw [← hgx, ← spTransvection_conj_var ω g δ₀]
    exact (spTransvection_closure_conj ω hAlt ↑S L.toSubmodule
      (fun μ hμ _ hX ↦ L.lie_mem (LieSubalgebra.subset_lieSpan ⟨μ, hμ, rfl⟩) hX)
      (h_sp ▸ Subgroup.mem_top g)).1 _ (LieSubalgebra.subset_lieSpan ⟨δ₀, hδ₀S, rfl⟩)
  have htriv : LieAlgebra.HasTrivialRadical K L := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    intro I hIab; rw [eq_bot_iff]; intro A hAI; rw [LieSubmodule.mem_bot]; by_contra hAne
    have hAs : (A : Module.End K U) ∈ LinearMap.skewAdjointSubmodule ω :=
      vanishingLieSubalgebra_le_skewAdjoint ω hAlt ↑S A.2
    rw [LinearMap.mem_skewAdjointSubmodule] at hAs
    have hQ : ∀ u v : U, ω ((A : Module.End K U) u) v = ω ((A : Module.End K U) v) u :=
      fun u v ↦ by have h1 := hAs u v; rwa [Pi.neg_apply, ω.neg_right, hAlt.neg_eq] at h1
    obtain ⟨x, hx⟩ : ∃ x : U, ω ((A : Module.End K U) x) x ≠ 0 := by
      by_contra! hd; apply fun h0 ↦ hAne (Subtype.ext h0); ext u; apply hN.1; intro v
      have huv : (2 : K) * ω (A.1 u) v = ω (A.1 (u + v)) (u + v) - ω (A.1 u) u - ω (A.1 v) v := by
        rw [map_add A.1 u v, ω.add_left, ω.add_right, ω.add_right, hQ v u]; ring
      rw [hd (u + v), hd u, hd v] at huv
      exact (mul_eq_zero.mp (by linear_combination huv : (2 : K) * ω (A.1 u) v = 0)).resolve_left
        (by norm_num)
    let Nx : L := ⟨symplecticPLVariation ω x 1, hN_all x⟩
    have hbr : ⁅Nx, ⁅Nx, A⁆⁆ = (-(2 * ω ((A : Module.End K U) x) x)) • Nx := Subtype.ext <| by
      ext v
      have hNx2 : ∀ w : U, Nx.1 (Nx.1 w) = 0 := fun w ↦
        LinearMap.congr_fun (symplecticPLVariation_comp_eq_zero ω hAlt x 1 1) w
      change Nx.1 (Nx.1 (A.1 v) - A.1 (Nx.1 v)) - (Nx.1 (A.1 (Nx.1 v)) - A.1 (Nx.1 (Nx.1 v))) =
        (-(2 * ω (A.1 x) x)) • symplecticPLVariation ω x 1 v
      rw [map_sub, hNx2, hNx2, zero_sub, map_zero, sub_zero]
      simp only [Nx, symplecticPLVariation_apply, one_smul, map_smul A.1, ω.smul_left]; module
    have hNxI : Nx ∈ I := by
      have hm := I.smul_mem (-(2 * ω ((A : Module.End K U) x) x))⁻¹
        (hbr ▸ I.lie_mem (I.lie_mem hAI))
      rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hx)), one_smul]
        at hm
    have hNI : ∀ y : U, (⟨symplecticPLVariation ω y 1, hN_all y⟩ : L) ∈ I := fun y ↦ by
      by_cases hy0 : y = 0
      · cases hy0; exact (Subtype.ext (symplecticPLVariation_zero_cycle ω 1) :
          (⟨symplecticPLVariation ω 0 1, hN_all 0⟩ : L) = 0).symm ▸ I.zero_mem
      · obtain ⟨g, _, hgy⟩ := exists_spTransvectionSubgroup_apply_eq hAlt hN (u := x)
          (fun hx0 ↦ hx (by simp [hx0])) hy0
        obtain ⟨B, hBI, hBeq⟩ := (spTransvection_closure_conj ω hAlt Set.univ
          (I.toSubmodule.map L.subtype) (fun μ _ _ ⟨C, hCI, hCX⟩ ↦
            ⟨⁅⟨symplecticPLVariation ω μ 1, hN_all μ⟩, C⁆, I.lie_mem hCI, hCX ▸ rfl⟩)
          (by rw [spTransvectionSubgroupOn_univ, spTransvectionSubgroup_eq_top hAlt hN]
              exact Subgroup.mem_top g)).1 Nx.1 ⟨Nx, hNxI, rfl⟩
        exact (Subtype.ext (by
          rw [show (B : Module.End K U) = _ from hBeq, spTransvection_conj_var ω g x, hgy]) :
          B = ⟨symplecticPLVariation ω y 1, hN_all y⟩) ▸ hBI
    obtain ⟨e, he⟩ := exists_ne (0 : U); obtain ⟨v₀, hv₀⟩ := exists_bilin_ne_zero_left hN he
    let f := (ω e v₀)⁻¹ • v₀
    have hef : ω e f = 1 := by rw [ω.smul_right, inv_mul_cancel₀ hv₀]
    have hfe : ω f e = -1 := (hAlt.neg_eq e f).symm.trans (congrArg Neg.neg hef)
    have hval := congrArg (fun z : I ↦ ((z.1 : L) : Module.End K U) e)
      (hIab.trivial ⟨⟨symplecticPLVariation ω e 1, hN_all e⟩, hNI e⟩
        ⟨⟨symplecticPLVariation ω f 1, hN_all f⟩, hNI f⟩)
    change symplecticPLVariation ω e 1 (symplecticPLVariation ω f 1 e) -
        symplecticPLVariation ω f 1 (symplecticPLVariation ω e 1 e) = 0 at hval
    simp only [symplecticPLVariation_apply, one_smul, hAlt.self_eq_zero e, zero_smul,
      map_zero, sub_zero, hef, hfe, neg_one_smul] at hval
    exact he (neg_eq_zero.mp hval)
  exact ⟨hL_irr, htriv, fun _ ↦ Dwork.weyl_complete_reducibility⟩
/-- Tensor products of semisimple `vanishingLieSubalgebra`-modules over alg-closed char 0. -/
theorem vanishingLieSubalgebra_tensorProduct_semisimple [CharZero K] [IsAlgClosed K]
    [Module.Finite K U] [Nontrivial U] {ω : BilinForm K U} (hAlt : ω.IsAlt) (hN : ω.Nondegenerate)
    {S : Finset U} (hSpan : Submodule.span K (S : Set U) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S).Connected) {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [LieRingModule (vanishingLieSubalgebra ω ↑S) M₁] [LieModule K (vanishingLieSubalgebra ω ↑S) M₁]
    [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    [LieRingModule (vanishingLieSubalgebra ω ↑S) M₂] [LieModule K (vanishingLieSubalgebra ω ↑S) M₂]
    (h₁ : Dwork.IsLieSemisimple K (vanishingLieSubalgebra ω ↑S) M₁)
    (h₂ : Dwork.IsLieSemisimple K (vanishingLieSubalgebra ω ↑S) M₂) :
    Dwork.IsLieSemisimple K (vanishingLieSubalgebra ω ↑S) (M₁ ⊗[K] M₂) :=
  have hU : Dwork.IsLieSemisimple K (vanishingLieSubalgebra ω (S : Set U)) U :=
    (vanishingLieSubalgebra_semisimple_and_tensorPower_complete_reducible hAlt hN hSpan hConn).2.2 0
  Dwork.isLieSemisimple_tensorProduct_of_faithful (V := U)
    (fun _ hx ↦ Subtype.ext (LinearMap.ext fun v ↦ hx v)) hU h₁ h₂
/-- Single-`±`-orbit full `Sp(E_red)` generation and `E_red^{⊗ 2k}` Lie semisimplicity. -/
theorem singleOrbit_full_sp_and_tensor_semisimple [CharZero K] [Module.Finite K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Finset V) {c : K} (hc : c ≠ 0)
    (hNontriv : ∃ x ∈ S, ∃ y ∈ S, ω x y ≠ 0)
    (hOrbit : ∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set V) c,
        (g : V ≃ₗ[K] V) δ₀ = σ ∨ (g : V ≃ₗ[K] V) δ₀ = -σ)
    [DecidableEq (VanishingReduced K ω (S : Set V))] :
    (nonOrthoGraph ω hAlt S).Connected ∧ ActsIrreducibly (reducedMonodromyImage ω hAlt S c) ∧
    spTransvectionSubgroupOn (svcReducedSymplecticForm ω hAlt (S : Set V))
      (svcReducedSymplecticForm_isAlt ω hAlt (S : Set V)) (reducedCycleFinset ω S : Set _) = ⊤ ∧
    (∀ k : ℕ, 1 ≤ k →
      Dwork.IsLieSemisimple K (vanishingLieSubalgebra (svcReducedSymplecticForm ω hAlt (S : Set V))
        (reducedCycleFinset ω S : Set _))
        (TensorSuccPower K (VanishingReduced K ω (S : Set V)) (2 * k - 1))) := by
  obtain ⟨_, hConn, hirr, _, _⟩ :=
    deligne_single_orbit_dichotomy_and_irreducibility hAlt hc hNontriv hOrbit
  have hCR := (connected_nonOrthoGraph_of_single_pm_orbit hAlt hNontriv hOrbit).2.2
  have _ := nontrivial_vanishingReduced_of_nonOrtho ω hAlt hNontriv
  exact ⟨hConn, hirr,
    (spTransvectionSubgroupOn_eq_top_of_connected_span (svcReducedSymplecticForm_isAlt ω hAlt _)
      (nondegenerate_reducedSymplecticForm ω hAlt _) (span_reducedCycleFinset_eq_top ω S) hCR).2,
    fun k _ ↦ (vanishingLieSubalgebra_semisimple_and_tensorPower_complete_reducible
      (svcReducedSymplecticForm_isAlt ω hAlt _) (nondegenerate_reducedSymplecticForm ω hAlt _)
      (span_reducedCycleFinset_eq_top ω S) hCR).2.2 (2 * k - 1)⟩
end FullSymplecticAndTensorSemisimplicity
/-! ### Section 4: Closed `0`-Binder Ground Realizations & Drop-One Sharpness -/
section GroundRealizationsAndSharpness
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma stdSymp1_pair {K : Type*} [Field K] :
    stdSymplecticForm 1 K (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1) = -1 := by
  rw [stdSymplecticForm_apply]; simp [Matrix.J, dotProduct, Fintype.sum_sum_type]
private lemma stdSymp2_apply {K : Type*} [Field K] (u v : (Fin 2 ⊕ Fin 2) → K) :
    stdSymplecticForm 2 K u v =
      u (Sum.inr 0) * v (Sum.inl 0) + u (Sum.inr 1) * v (Sum.inl 1) -
        u (Sum.inl 0) * v (Sum.inr 0) - u (Sum.inl 1) * v (Sum.inr 1) := by
  rw [stdSymplecticForm_apply]
  simp [Matrix.J, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mulVec]; ring
private lemma stdSymp1_span_and_connected {K : Type*} [Field K] [DecidableEq K] :
    let S : Finset ((Fin 1 ⊕ Fin 1) → K) := {Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1}
    Submodule.span K (S : Set ((Fin 1 ⊕ Fin 1) → K)) = ⊤ ∧
    (nonOrthoGraph (stdSymplecticForm 1 K) (stdSymplecticForm_isAlt 1 K) S).Connected := by
  let V := (Fin 1 ⊕ Fin 1) → K; let e₀ : V := Pi.single (Sum.inl 0) 1
  let f₀ : V := Pi.single (Sum.inr 0) 1; let S : Finset V := {e₀, f₀}
  have he₀S : e₀ ∈ S := Finset.mem_insert_self e₀ {f₀}
  have hf₀S : f₀ ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self f₀)
  have hspan : Submodule.span K (S : Set V) = ⊤ := eq_top_iff.mpr fun v _ ↦
    (funext fun i ↦ by rcases i with j | j <;> (fin_cases j; simp [V, e₀, f₀]) :
        v = v (Sum.inl 0) • e₀ + v (Sum.inr 0) • f₀) ▸
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span he₀S))
        (Submodule.smul_mem _ _ (Submodule.subset_span hf₀S))
  have hadj : (nonOrthoGraph (stdSymplecticForm 1 K) (stdSymplecticForm_isAlt 1 K) S).Adj
      ⟨e₀, he₀S⟩ ⟨f₀, hf₀S⟩ := by
    rw [nonOrthoGraph_adj_iff, stdSymp1_pair]; exact neg_ne_zero.mpr one_ne_zero
  have hreach : ∀ x : S, (nonOrthoGraph (stdSymplecticForm 1 K) (stdSymplecticForm_isAlt 1 K)
      S).Reachable ⟨e₀, he₀S⟩ x := fun x ↦ (Finset.mem_insert.mp x.2).elim
    (fun hx ↦ (Subtype.ext hx.symm : (⟨e₀, he₀S⟩ : S) = x) ▸ SimpleGraph.Reachable.refl _)
    (fun hx ↦ (Subtype.ext (Finset.mem_singleton.mp hx).symm : (⟨f₀, hf₀S⟩ : S) = x) ▸
      hadj.reachable)
  exact ⟨hspan, { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b),
                  nonempty := ⟨⟨e₀, he₀S⟩⟩ }⟩
/-- Genus-1 pencil realization over any char-0 field `K`: connected `nonOrthoGraph`, `V^{G_geo}=⊥`,
`E_rad=⊥`, `E_red ≃ₗ K²`, full `Sp₂`, and `E_red^{⊗ 2k}` Lie semisimplicity. -/
theorem ground_genus1_pencil_over_field (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    let e₀ : (Fin 1 ⊕ Fin 1) → K := Pi.single (Sum.inl 0) 1
    let f₀ : (Fin 1 ⊕ Fin 1) → K := Pi.single (Sum.inr 0) 1
    let S : Finset ((Fin 1 ⊕ Fin 1) → K) := {e₀, f₀}
    let Sset : Set ((Fin 1 ⊕ Fin 1) → K) := {e₀, f₀}
    let ω := stdSymplecticForm 1 K; let hAlt := stdSymplecticForm_isAlt 1 K
    ω e₀ f₀ = -1 ∧ (nonOrthoGraph ω hAlt S).Connected ∧
    fixedSubmodule (vanishingMonodromyGroup ω hAlt Sset 1) = ⊥ ∧ svcVanishingRadical ω Sset = ⊥ ∧
    Nonempty (VanishingReduced K ω Sset ≃ₗ[K] ((Fin 1 ⊕ Fin 1) → K)) ∧
    spTransvectionSubgroupOn ω hAlt Sset = ⊤ ∧ (∀ k : ℕ, 1 ≤ k →
      Dwork.IsLieSemisimple K (vanishingLieSubalgebra ω Sset)
        (TensorSuccPower K ((Fin 1 ⊕ Fin 1) → K) (2 * k - 1))) := by
  let S : Finset ((Fin 1 ⊕ Fin 1) → K) := {Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1}
  let ω := stdSymplecticForm 1 K; let hAlt := stdSymplecticForm_isAlt 1 K
  let hN := stdSymplecticForm_nondegenerate 1 K
  obtain ⟨hspan, hConn⟩ := stdSymp1_span_and_connected (K := K)
  have horth : ω.orthogonal (vanishingSubspace K (S : Set ((Fin 1 ⊕ Fin 1) → K))) = ⊥ := by
    change ω.orthogonal (Submodule.span K (S : Set ((Fin 1 ⊕ Fin 1) → K))) = ⊥
    rw [hspan, eq_bot_iff]
    exact fun x hx ↦ hN.2 x fun y ↦ BilinForm.mem_orthogonal_iff.mp hx y Submodule.mem_top
  have hrad : svcVanishingRadical ω (S : Set ((Fin 1 ⊕ Fin 1) → K)) = ⊥ := by
    change vanishingSubspace K _ ⊓ ω.orthogonal (vanishingSubspace K _) = ⊥
    rw [horth, inf_bot_eq]
  have hq : Function.Bijective (vanishingQuotMap ω (S : Set ((Fin 1 ⊕ Fin 1) → K))) :=
    ⟨LinearMap.ker_eq_bot.mp (by
        change LinearMap.ker (vanishingSubmoduleRadical ω (S : Set _)).mkQ = ⊥
        rw [Submodule.ker_mkQ, eq_bot_iff]
        exact fun x hx ↦ Subtype.ext ((Submodule.mem_bot K).mp (hrad ▸ ⟨x.2, hx⟩))),
     Submodule.mkQ_surjective _⟩
  dsimp only; rw [show ({Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1} :
      Set ((Fin 1 ⊕ Fin 1) → K)) = (S : Set ((Fin 1 ⊕ Fin 1) → K)) by simp [S]]
  exact ⟨stdSymp1_pair, hConn,
    (fixedSubmodule_vanishingMonodromyGroup_eq_orthogonal _ hAlt _ one_ne_zero).1.trans horth,
    hrad, ⟨(LinearEquiv.ofBijective _ hq).symm.trans (LinearEquiv.ofTop _ hspan)⟩,
    (spTransvectionSubgroupOn_eq_top_of_connected_span hAlt hN hspan hConn).2,
    fun k _ ↦ (vanishingLieSubalgebra_semisimple_and_tensorPower_complete_reducible hAlt hN hspan
      hConn).2.2 (2 * k - 1)⟩
private def a4ChainFinset (K : Type*) [Field K] [DecidableEq K] : Finset ((Fin 2 ⊕ Fin 2) → K) :=
  {Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1,
   Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inl 1) 1, Pi.single (Sum.inr 1) 1}
private lemma a4Chain_span_and_connected (K : Type*) [Field K] [DecidableEq K] :
    Submodule.span K (a4ChainFinset K : Set ((Fin 2 ⊕ Fin 2) → K)) = ⊤ ∧
    (nonOrthoGraph (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
      (a4ChainFinset K)).Connected := by
  let V := (Fin 2 ⊕ Fin 2) → K
  let e₀ : V := Pi.single (Sum.inl 0) 1; let f₀ : V := Pi.single (Sum.inr 0) 1
  let e₁ : V := Pi.single (Sum.inl 1) 1; let f₁ : V := Pi.single (Sum.inr 1) 1
  let δ₃ : V := e₀ + e₁; let S := a4ChainFinset K
  have hS4 : e₀ ∈ S ∧ f₀ ∈ S ∧ δ₃ ∈ S ∧ f₁ ∈ S := by simp [S, a4ChainFinset, δ₃, e₀, f₀, e₁, f₁]
  have hspan : Submodule.span K (S : Set V) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have he₁M : e₁ ∈ Submodule.span K (S : Set V) := (show δ₃ - e₀ = e₁ by simp [δ₃]) ▸
      Submodule.sub_mem _ (Submodule.subset_span hS4.2.2.1) (Submodule.subset_span hS4.1)
    exact (funext fun idx ↦ by rcases idx with i | i <;> fin_cases i <;> simp [V, e₀, f₀, e₁, f₁] :
        v = v (Sum.inl 0) • e₀ + v (Sum.inr 0) • f₀ + v (Sum.inl 1) • e₁ + v (Sum.inr 1) • f₁) ▸
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span hS4.1))
        (Submodule.smul_mem _ _ (Submodule.subset_span hS4.2.1)))
        (Submodule.smul_mem _ _ he₁M)) (Submodule.smul_mem _ _ (Submodule.subset_span hS4.2.2.2))
  let G := nonOrthoGraph (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K) S
  have ha12 : G.Adj ⟨e₀, hS4.1⟩ ⟨f₀, hS4.2.1⟩ := by
    rw [nonOrthoGraph_adj_iff, stdSymp2_apply]; simp [V, e₀, f₀]
  have ha23 : G.Adj ⟨f₀, hS4.2.1⟩ ⟨δ₃, hS4.2.2.1⟩ := by
    rw [nonOrthoGraph_adj_iff, stdSymp2_apply]; simp [V, f₀, δ₃, e₀, e₁]
  have ha34 : G.Adj ⟨δ₃, hS4.2.2.1⟩ ⟨f₁, hS4.2.2.2⟩ := by
    rw [nonOrthoGraph_adj_iff, stdSymp2_apply]; simp [V, δ₃, e₀, e₁, f₁]
  have hreach : ∀ x : S, G.Reachable ⟨e₀, hS4.1⟩ x := fun x ↦ by
    have hx := x.2; simp only [S, a4ChainFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · exact (Subtype.ext h.symm : (⟨e₀, hS4.1⟩ : S) = x) ▸ SimpleGraph.Reachable.refl _
    · exact (Subtype.ext h.symm : (⟨f₀, hS4.2.1⟩ : S) = x) ▸ ha12.reachable
    · exact (Subtype.ext h.symm : (⟨δ₃, hS4.2.2.1⟩ : S) = x) ▸ ha12.reachable.trans ha23.reachable
    · exact (Subtype.ext h.symm : (⟨f₁, hS4.2.2.2⟩ : S) = x) ▸
        (ha12.reachable.trans ha23.reachable).trans ha34.reachable
  exact ⟨hspan, { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b),
                  nonempty := ⟨⟨e₀, hS4.1⟩⟩ }⟩
/-- Closed `0`-binder genus-2 `A₄`-chain realization over `ℚ`: single `±`-orbit, irreducible,
full `Sp₄(ℚ)`, and Lie semisimplicity on `(ℚ⁴)^{⊗ 2k}`. -/
theorem ground_genus2_chain_singleOrbit_full_sp :
    let ω := stdSymplecticForm 2 ℚ; let hAlt := stdSymplecticForm_isAlt 2 ℚ
    let S : Finset ((Fin 2 ⊕ Fin 2) → ℚ) :=
      {Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1,
       Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inl 1) 1, Pi.single (Sum.inr 1) 1}
    (nonOrthoGraph ω hAlt S).Connected ∧
    (∃ δ₀ ∈ S, ∀ σ ∈ S, ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set _) (1 : ℚ),
      (g : _ ≃ₗ[ℚ] _) δ₀ = σ ∨ (g : _ ≃ₗ[ℚ] _) δ₀ = -σ) ∧
    ActsIrreducibly (vanishingMonodromyGroup ω hAlt (S : Set _) (1 : ℚ)) ∧
    spTransvectionSubgroupOn ω hAlt (S : Set _) = ⊤ ∧ (∀ k : ℕ, 1 ≤ k →
      Dwork.IsLieSemisimple ℚ (vanishingLieSubalgebra ω (S : Set _))
        (TensorSuccPower ℚ ((Fin 2 ⊕ Fin 2) → ℚ) (2 * k - 1))) := by
  let ω := stdSymplecticForm 2 ℚ; let hAlt := stdSymplecticForm_isAlt 2 ℚ
  let hN := stdSymplecticForm_nondegenerate 2 ℚ
  obtain ⟨hspan, hConn⟩ := a4Chain_span_and_connected ℚ
  have hNontriv : ∃ x ∈ a4ChainFinset ℚ, ∃ y ∈ a4ChainFinset ℚ, ω x y ≠ 0 :=
    ⟨Pi.single (Sum.inl 0) 1, by simp [a4ChainFinset], Pi.single (Sum.inr 0) 1,
      by simp [a4ChainFinset], by rw [stdSymp2_apply]; simp⟩
  have hUnim : ∀ x ∈ a4ChainFinset ℚ, ∀ y ∈ a4ChainFinset ℚ, ω x y ≠ 0 →
      (1 : ℚ) * ω x y = 1 ∨ (1 : ℚ) * ω x y = -1 := fun x hx y hy hxy ↦ by
    simp only [a4ChainFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [ω, stdSymp2_apply] at hxy ⊢
  have _ : Nontrivial ((Fin 2 ⊕ Fin 2) → ℚ) :=
    ⟨0, Pi.single (Sum.inl 0) 1, fun h ↦ by simpa using congrFun h (Sum.inl 0)⟩
  exact ⟨hConn,
    (connected_nonOrthoGraph_iff_single_pm_orbit_unimodular hAlt hNontriv hUnim).mp hConn,
    actsIrreducibly_of_connected_nonOrthoGraph_param hAlt hN hspan hConn one_ne_zero
      (fun _ h ↦ mem_vanishingMonodromyGroup_gen ω hAlt h 1),
    (spTransvectionSubgroupOn_eq_top_of_connected_span hAlt hN hspan hConn).2,
    fun k _ ↦ (vanishingLieSubalgebra_semisimple_and_tensorPower_complete_reducible hAlt hN hspan
      hConn).2.2 (2 * k - 1)⟩
/-- Drop-one sharpness (a): disconnected `nonOrthoGraph` breaks single `±`-orbit, `Sp₄`, and
irreducibility on `ℚ⁴`. -/
theorem sharpness_disconnected_nonOrthoGraph_breaks_singleOrbit :
    let ω := stdSymplecticForm 2 ℚ; let hAlt := stdSymplecticForm_isAlt 2 ℚ
    let S := disconnectedBasisFinset ℚ
    Submodule.span ℚ (S : Set (Fin 2 ⊕ Fin 2 → ℚ)) = ⊤ ∧ ¬ (nonOrthoGraph ω hAlt S).Connected ∧
    ¬ (∃ δ₀ ∈ S, ∀ σ ∈ S,
        ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set (Fin 2 ⊕ Fin 2 → ℚ)) (1 : ℚ),
          (g : _ ≃ₗ[ℚ] _) δ₀ = σ ∨ (g : _ ≃ₗ[ℚ] _) δ₀ = -σ) ∧
    spTransvectionSubgroupOn ω hAlt (S : Set (Fin 2 ⊕ Fin 2 → ℚ)) ≠ ⊤ ∧
    ¬ ActsIrreducibly (spTransvectionSubgroupOn ω hAlt (S : Set (Fin 2 ⊕ Fin 2 → ℚ))) := by
  obtain ⟨hsp, _, hnc, hntop, hnirr⟩ := disconnectedBasisFinset_strict_subgroup_and_reducible ℚ
  exact ⟨hsp, hnc, fun hOrb ↦ hnc (connected_nonOrthoGraph_of_single_pm_orbit
    (stdSymplecticForm_isAlt 2 ℚ) ⟨Pi.single (Sum.inl 0) 1, Finset.mem_insert_self _ _,
      Pi.single (Sum.inr 0) 1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      by rw [stdSymp2_apply]; simp⟩ hOrb).2.1, hntop, hnirr⟩
/-- Drop-one sharpness (d): dropping nontrivial pairing breaks connectedness and irreducibility. -/
theorem sharpness_drop_nontrivial_pairing_breaks_connectedness :
    let ω := stdSymplecticForm 1 ℚ; let hAlt := stdSymplecticForm_isAlt 1 ℚ
    let e₀ : (Fin 1 ⊕ Fin 1) → ℚ := Pi.single (Sum.inl 0) 1
    let S : Finset ((Fin 1 ⊕ Fin 1) → ℚ) := {e₀, -e₀}
    (∃ δ₀ ∈ S, ∀ σ ∈ S,
      ∃ g ∈ vanishingMonodromyGroup ω hAlt (S : Set ((Fin 1 ⊕ Fin 1) → ℚ)) (1 : ℚ),
        (g : _ ≃ₗ[ℚ] _) δ₀ = σ ∨ (g : _ ≃ₗ[ℚ] _) δ₀ = -σ) ∧
    (∀ x ∈ S, ∀ y ∈ S, ω x y = 0) ∧ e₀ ∈ svcVanishingRadical ω (S : Set _) ∧
    ¬ (nonOrthoGraph ω hAlt S).Connected ∧ Subsingleton (VanishingReduced ℚ ω (S : Set _)) ∧
    ∀ [DecidableEq (VanishingReduced ℚ ω (S : Set _))],
      ¬ ActsIrreducibly (reducedMonodromyImage ω hAlt S (1 : ℚ)) := by
  intro ω hAlt e₀ S; let R := vanishingSubmoduleRadical ω (S : Set _)
  have hS2 : e₀ ∈ S ∧ -e₀ ∈ S :=
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hzero : ∀ x ∈ S, ∀ y ∈ S, ω x y = 0 := fun x hx y hy ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hAlt e₀
    · rw [Finset.mem_singleton.mp hy', ω.neg_right, hAlt e₀, neg_zero]
    · rw [Finset.mem_singleton.mp hx', ω.neg_left, hAlt e₀, neg_zero]
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy', hAlt (-e₀)]
  have hE_orth : vanishingSubspace ℚ (S : Set _) ≤ ω.orthogonal (vanishingSubspace ℚ (S : Set _)) :=
    Submodule.span_le.mpr fun x hx ↦ BilinForm.mem_orthogonal_iff.mpr fun y hy ↦
      (Submodule.span_le.mpr fun z hz ↦ hzero z hz x hx :
        vanishingSubspace ℚ (S : Set _) ≤ LinearMap.ker (ω.flip x)) hy
  have hsub : Subsingleton (VanishingReduced ℚ ω (S : Set _)) := ⟨fun u v ↦ by
    induction u using Submodule.Quotient.induction_on with | H x =>
    induction v using Submodule.Quotient.induction_on with | H y =>
    exact ((Submodule.Quotient.mk_eq_zero R).mpr (hE_orth x.2)).trans
      ((Submodule.Quotient.mk_eq_zero R).mpr (hE_orth y.2)).symm⟩
  have hnc : ¬ (nonOrthoGraph ω hAlt S).Connected := fun hConn ↦ by
    obtain ⟨p⟩ := hConn ⟨e₀, hS2.1⟩ ⟨-e₀, hS2.2⟩
    generalize hb : (⟨-e₀, hS2.2⟩ : S) = b at p
    cases p with
    | nil => exact absurd (by simpa [e₀] using congrFun (congrArg Subtype.val hb) (Sum.inl 0) :
        (-1 : ℚ) = 1) (by norm_num)
    | @cons _ w _ hadj _ => exact hadj (hzero _ hS2.1 w.1 w.2)
  exact ⟨⟨e₀, hS2.1, fun σ hσ ↦ by
      rcases Finset.mem_insert.mp hσ with rfl | hσ'
      · exact ⟨1, Subgroup.one_mem _, Or.inl rfl⟩
      · rw [Finset.mem_singleton.mp hσ']; exact ⟨1, Subgroup.one_mem _, Or.inr (neg_neg e₀).symm⟩⟩,
    hzero, ⟨Submodule.subset_span hS2.1, hE_orth (Submodule.subset_span hS2.1)⟩, hnc,
    hsub, fun {_} hirr ↦ let ⟨a, b, hab⟩ := hirr.1; hab (hsub.elim a b)⟩
/-- Drop-one sharpness (e): non-alternating symmetric form breaks transvection invariance. -/
theorem sharpness_nonAlt_symmForm_breaks_transvection_invariance :
    let B : BilinForm ℚ (Fin 2 → ℚ) := Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ)
    let e₀ : Fin 2 → ℚ := Pi.single 0 1
    B.IsSymm ∧ B.Nondegenerate ∧ ¬ B.IsAlt ∧
    B (symplecticPLTransvection B e₀ 1 e₀) (symplecticPLTransvection B e₀ 1 e₀) ≠ B e₀ e₀ := by
  let B : BilinForm ℚ (Fin 2 → ℚ) := Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ)
  let e₀ : Fin 2 → ℚ := Pi.single 0 1
  have hB : ∀ u v : Fin 2 → ℚ, B u v = u 0 * v 0 + u 1 * v 1 := fun _ _ ↦ by
    simp [B, Matrix.toBilin'_apply, Fin.sum_univ_two]
  have hSymm : B.IsSymm := ⟨fun _ _ ↦ by rw [hB, hB]; ring⟩
  have hL : LinearMap.SeparatingLeft B := fun _ hx ↦ funext fun i ↦ by
    fin_cases i; · simpa [hB] using hx (Pi.single 0 1)
    · simpa [hB] using hx (Pi.single 1 1)
  exact ⟨hSymm, ⟨hL, fun y hy ↦ hL y fun x ↦ (hSymm.eq y x).trans (hy x)⟩,
    fun hA ↦ by have h0 := hA e₀; rw [hB] at h0; simp [e₀] at h0,
    by rw [hB, hB]; simp [symplecticPLTransvection_apply]; norm_num⟩
end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
