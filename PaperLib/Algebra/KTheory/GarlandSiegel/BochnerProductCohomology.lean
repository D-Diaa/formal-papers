/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Lyndon–Hochschild–Serre Product Vanishing and Eckmann–Shapiro Descent

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`BochnerCocycleSmooth` and `TauCeti.RepresentationTheory.Continuous.InvariantComplement`,
factor-by-factor vanishing of continuous Hilbert `1`- and `2`-cohomology across finite products of
semisimple groups and its Borel Eckmann–Shapiro descent to `congElem F₀ N`:

1. **Factor Cohomology Vanishing Package (`HasFactorVanish`)**:
   defines `HasFactorVanish` and establishes `unit_factor_vanish` and `equiv_factor_vanish`.
2. **Lyndon–Hochschild–Serre Binary and Finite `Pi` Product Vanishing**:
   proves `prod_factor_vanish` and `pi_factor_vanish` by orthogonal decomposition
   `W = W^A ⊕ (W^A)ᗮ`, affine group extensions `AffExt`, compact Kazhdan displacement continuity via
   `generalized_tube_lemma`, and central commutator elimination.
3. **Archimedean Product Vanishing and Congruence Descent (`12 ≤ N`)**:
   proves `arch_factor_vanish`, `arch_rep_vanish`, `shapiro_rep_vanish`, and `ground_bochner_prod`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology

/-! ### 1. Factor-Level Cohomology Vanishing Package -/

/-- Factor-level cohomology vanishing package on `G₀ : Type`: abelian homomorphism triviality,
Kazhdan compact displacement bound plus continuous `1`-cocycle vanishing on invariant-free Hilbert
representations, and continuous normalized `2`-cocycle vanishing on all unitary strongly continuous
second-countable Hilbert representations (`\label{def:gs-bpc-factor}`). -/
structure HasFactorVanish (G₀ : Type) [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] : Prop where
  /-- Every group homomorphism from `G₀` into an abelian group is trivial. -/
  homTrivial :
    ∀ {E : Type} [AddCommGroup E] (φ : G₀ →* Multiplicative E) (g : G₀), φ g = 1
  /-- Kazhdan compact displacement bound and continuous `1`-cocycle vanishing whenever
  `ρ.invariants = ⊥`. -/
  firstVanish :
    ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
      [SecondCountableTopology W] (ρ : ContRepresentation ℝ G₀ W),
      ρ.IsUnitary → ρ.IsJointlyContinuous → ρ.invariants = ⊥ →
      (∃ (K : Set G₀) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
        ∀ (w : W) (M : ℝ), 0 ≤ M → (∀ g ∈ K, ‖ρ g w - w‖ ≤ M) → ‖w‖ ≤ C * M) ∧
      (∀ u : G₀ → W, Continuous u → IsCrossedHom ρ u →
        ∃ w : W, ∀ g : G₀, u g = ρ g w - w)
  /-- Every continuous normalized unitary Hilbert `2`-cocycle on `G₀` is the coboundary of a
  continuous `1`-cochain. -/
  secondVanish :
    ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
      [SecondCountableTopology W] (ρ : ContRepresentation ℝ G₀ W),
      ρ.IsUnitary → ρ.IsJointlyContinuous →
      ∀ γ : G₀ × G₀ → W, Continuous γ → IsRepCocycle ρ γ → γ (1, 1) = 0 →
        ∃ Φ : G₀ → W, Continuous Φ ∧ ∀ g h : G₀, γ (g, h) = repCobdry ρ Φ (g, h)

/-- `Unit` satisfies `HasFactorVanish` (`\label{prop:gs-bpc-unit}`). -/
theorem unit_factor_vanish : HasFactorVanish Unit where
  homTrivial φ g := by
    rw [Subsingleton.elim g 1]
    exact φ.map_one
  firstVanish {W} _ _ _ _ ρ _ _ hinv := by
    have hall_zero : ∀ w : W, w = 0 := fun w ↦ by
      have hmem : w ∈ ρ.invariants := fun g ↦ by
        rw [Subsingleton.elim g 1, rep_one_apply]
      rwa [hinv, Submodule.mem_bot] at hmem
    refine ⟨⟨{1}, 0, isCompact_singleton, le_rfl, fun w M _ _ ↦ ?_⟩, fun u _ hu ↦ ⟨0, fun g ↦ ?_⟩⟩
    · rw [hall_zero w, norm_zero, zero_mul]
    · rw [Subsingleton.elim g 1, crossedHom_one hu, map_zero, sub_zero]
  secondVanish ρ _ _ γ _ _ h11 := by
    refine ⟨fun _ ↦ 0, continuous_const, fun g h ↦ ?_⟩
    rw [Subsingleton.elim g 1, Subsingleton.elim h 1, h11, repCobdry_apply, map_zero]
    abel

/-- Transport of `HasFactorVanish` across a topological group isomorphism `e : G₁ ≃* G₂`
(`\label{prop:gs-bpc-unit}`). -/
theorem equiv_factor_vanish {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (h1 : HasFactorVanish G₁) (e : G₁ ≃* G₂) (he : Continuous e)
    (he_symm : Continuous e.symm) :
    HasFactorVanish G₂ where
  homTrivial φ g := by
    have h := h1.homTrivial (φ.comp e.toMonoidHom) (e.symm g)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply] using h
  firstVanish ρ hunit hsc hinv := by
    let eHom : G₁ →ₜ* G₂ := ⟨e.toMonoidHom, he⟩
    let ρ₁ := ρ.restrict e.toMonoidHom
    have hinv₁ : ρ₁.invariants = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      have hw₂ : w ∈ ρ.invariants := fun g ↦ by
        have hx := hw (e.symm g)
        simpa only [ρ₁, ContRepresentation.restrict_apply_apply, MulEquiv.coe_toMonoidHom,
          e.apply_symm_apply] using hx
      rwa [hinv] at hw₂
    obtain ⟨⟨K₁, C₁, hK₁, hC₁, hKaz⟩, hCoc⟩ :=
      h1.firstVanish ρ₁ (hunit.restrict _) (hsc.restrict eHom) hinv₁
    refine ⟨⟨e '' K₁, C₁, hK₁.image he, hC₁, fun w M hM hle ↦ ?_⟩, fun u hu_cont hu_coc ↦ ?_⟩
    · exact hKaz w M hM fun x hx ↦ hle (e x) (Set.mem_image_of_mem e hx)
    · have hu₁_coc : IsCrossedHom ρ₁ (u ∘ e) := fun x y ↦ by
        dsimp only [Function.comp_apply, ρ₁, ContRepresentation.restrict_apply_apply,
          MulEquiv.coe_toMonoidHom]
        rw [map_mul, hu_coc (e x) (e y)]
      obtain ⟨w, hw⟩ := hCoc (u ∘ e) (hu_cont.comp he) hu₁_coc
      refine ⟨w, fun g ↦ ?_⟩
      have hx := hw (e.symm g)
      simpa only [Function.comp_apply, ρ₁, ContRepresentation.restrict_apply_apply,
        MulEquiv.coe_toMonoidHom, e.apply_symm_apply] using hx
  secondVanish ρ hunit hsc γ hγ_cont hγ_coc hγ_one := by
    let eHom : G₁ →ₜ* G₂ := ⟨e.toMonoidHom, he⟩
    let ρ₁ := ρ.restrict e.toMonoidHom
    let γ₁ : G₁ × G₁ → _ := fun p ↦ γ (e p.1, e p.2)
    have hγ₁_cont : Continuous γ₁ := hγ_cont.comp (he.prodMap he)
    have hγ₁_coc : IsRepCocycle ρ₁ γ₁ := fun x y z ↦ by
      dsimp only [γ₁, ρ₁, ContRepresentation.restrict_apply_apply, MulEquiv.coe_toMonoidHom]
      rw [map_mul, map_mul]
      exact hγ_coc (e x) (e y) (e z)
    have hγ₁_one : γ₁ (1, 1) = 0 := by
      dsimp only [γ₁]
      rw [map_one, hγ_one]
    obtain ⟨Φ₁, hΦ₁_cont, hΦ₁⟩ :=
      h1.secondVanish ρ₁ (hunit.restrict _) (hsc.restrict eHom) γ₁ hγ₁_cont hγ₁_coc hγ₁_one
    refine ⟨Φ₁ ∘ e.symm, hΦ₁_cont.comp he_symm, fun g h ↦ ?_⟩
    have hx := hΦ₁ (e.symm g) (e.symm h)
    simp only [γ₁, ρ₁, repCobdry_apply, Function.comp_apply,
      ContRepresentation.restrict_apply_apply, MulEquiv.coe_toMonoidHom] at hx ⊢
    rwa [e.apply_symm_apply, e.apply_symm_apply, ← map_mul e.symm g h] at hx

/-! ### 2. Lyndon–Hochschild–Serre Binary and Finite `Pi` Product Vanishing -/

private theorem closed_inv_set {G V : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π : ContRepresentation ℝ G V) :
    IsClosed (π.invariants : Set V) := by
  have heq : (π.invariants : Set V) = ⋂ g : G, { v : V | π g v = v } := by
    ext v
    simp [ContRepresentation.mem_invariants]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_eq (π g).continuous continuous_id

private structure AffExt {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (γ : G × G → V) where
  base : G
  vec : V

private instance instGroupAff {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (γ : G × G → V)
    [hγ : Fact (IsRepCocycle π γ ∧ γ (1, 1) = 0)] :
    Group (AffExt π γ) where
  mul x y := ⟨x.base * y.base, x.vec + π x.base y.vec + γ (x.base, y.base)⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.base⁻¹, -π x.base⁻¹ x.vec - π x.base⁻¹ (γ (x.base, x.base⁻¹))⟩
  mul_assoc x y z := by
    rcases x with ⟨g, u⟩
    rcases y with ⟨h, v⟩
    rcases z with ⟨k, w⟩
    have hcoc := hγ.out.1 g h k
    change AffExt.mk ((g * h) * k)
        ((u + π g v + γ (g, h)) + π (g * h) w + γ (g * h, k)) =
      AffExt.mk (g * (h * k))
        (u + π g (v + π h w + γ (h, k)) + γ (g, h * k))
    congr 1
    · exact mul_assoc g h k
    · rw [rep_mul_apply, map_add, map_add]
      calc (u + π g v + γ (g, h)) + π g (π h w) + γ (g * h, k)
          = (u + (π g v + π g (π h w) + π g (γ (h, k))) + γ (g, h * k)) -
            (π g (γ (h, k)) - γ (g * h, k) + γ (g, h * k) - γ (g, h)) := by abel
        _ = u + (π g v + π g (π h w) + π g (γ (h, k))) + γ (g, h * k) := by rw [hcoc, sub_zero]
  one_mul x := by
    rcases x with ⟨g, u⟩
    have h1 := (repCocycle_unit hγ.out.1 hγ.out.2 g).1
    change AffExt.mk (1 * g) (0 + π 1 u + γ (1, g)) = AffExt.mk g u
    congr 1
    · exact one_mul g
    · rw [rep_one_apply, h1, zero_add, add_zero]
  mul_one x := by
    rcases x with ⟨g, u⟩
    have h2 := (repCocycle_unit hγ.out.1 hγ.out.2 g).2
    change AffExt.mk (g * 1) (u + π g 0 + γ (g, 1)) = AffExt.mk g u
    congr 1
    · exact mul_one g
    · rw [map_zero, h2, add_zero, add_zero]
  inv_mul_cancel x := by
    rcases x with ⟨g, u⟩
    have hcoc := hγ.out.1 g⁻¹ g g⁻¹
    rw [inv_mul_cancel, mul_inv_cancel,
      (repCocycle_unit hγ.out.1 hγ.out.2 g⁻¹).1,
      (repCocycle_unit hγ.out.1 hγ.out.2 g⁻¹).2] at hcoc
    change AffExt.mk (g⁻¹ * g)
        ((-π g⁻¹ u - π g⁻¹ (γ (g, g⁻¹))) + π g⁻¹ u + γ (g⁻¹, g)) = AffExt.mk 1 0
    congr 1
    · exact inv_mul_cancel g
    · calc (-π g⁻¹ u - π g⁻¹ (γ (g, g⁻¹))) + π g⁻¹ u + γ (g⁻¹, g)
          = -(π g⁻¹ (γ (g, g⁻¹)) - 0 + 0 - γ (g⁻¹, g)) := by abel
        _ = 0 := by rw [hcoc, neg_zero]

private def affVec {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (γ : G × G → V) (v : V) : AffExt π γ :=
  ⟨1, v⟩

private def affSec {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (γ : G × G → V) (g : G) : AffExt π γ :=
  ⟨g, 0⟩

private theorem affVec_mul {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (γ : G × G → V)
    [hγ : Fact (IsRepCocycle π γ ∧ γ (1, 1) = 0)] (v w : V) :
    affVec π γ v * affVec π γ w = affVec π γ (v + w) := by
  change AffExt.mk (1 * 1) (v + π 1 w + γ (1, 1)) = AffExt.mk 1 (v + w)
  rw [one_mul, rep_one_apply, hγ.out.2, add_zero]

private theorem affConj_vec {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (γ : G × G → V)
    [hγ : Fact (IsRepCocycle π γ ∧ γ (1, 1) = 0)] (g : G) (v : V) :
    affSec π γ g * affVec π γ v = affVec π γ (π g v) * affSec π γ g := by
  have h1 := (repCocycle_unit hγ.out.1 hγ.out.2 g).1
  have h2 := (repCocycle_unit hγ.out.1 hγ.out.2 g).2
  change AffExt.mk (g * 1) (0 + π g v + γ (g, 1)) =
    AffExt.mk (1 * g) (π g v + π 1 0 + γ (1, g))
  rw [mul_one, one_mul, h1, h2, map_zero, zero_add, add_zero, add_zero]

private theorem prod_first_vanish {A B W : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (hA : HasFactorVanish A) (hB : HasFactorVanish B)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] (ρ : ContRepresentation ℝ (A × B) W)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥) :
    (∃ (K : Set (A × B)) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
      ∀ (w : W) (M : ℝ), 0 ≤ M → (∀ g ∈ K, ‖ρ g w - w‖ ≤ M) → ‖w‖ ≤ C * M) ∧
    (∀ u : A × B → W, Continuous u → IsCrossedHom ρ u →
      ∃ w : W, ∀ g : A × B, u g = ρ g w - w) := by
  let inl : A →ₜ* A × B := ⟨MonoidHom.inl A B, continuous_id.prodMk continuous_const⟩
  let inr : B →ₜ* A × B := ⟨MonoidHom.inr A B, continuous_const.prodMk continuous_id⟩
  let ρA : ContRepresentation ℝ A W := ρ.restrict (inl : A →* A × B)
  let WA : Submodule ℝ W := ρA.invariants
  have _ : CompleteSpace ↥WA := (closed_inv_set ρA).completeSpace_coe
  have _ : CompleteSpace ↥WAᗮ := (Submodule.isClosed_orthogonal WA).completeSpace_coe
  have hWA_inv : ∀ g : A × B, ∀ w ∈ WA, ρ g w ∈ WA := fun ⟨a, b⟩ w hw a' ↦ by
    have hcomm : ((a', (1 : B)) : A × B) * (a, b) = (a, b) * (a⁻¹ * a' * a, 1) := by
      refine Prod.ext ?_ ?_
      · change a' * a = a * (a⁻¹ * a' * a)
        group
      · change (1 : B) * b = b * 1
        group
    have hwa : ρ (a⁻¹ * a' * a, 1) w = w := hw (a⁻¹ * a' * a)
    change ρ (a', 1) (ρ (a, b) w) = ρ (a, b) w
    rw [← rep_mul_apply, hcomm, rep_mul_apply, hwa]
  have hWA_orth_inv : ∀ g : A × B, ∀ w ∈ WAᗮ, ρ g w ∈ WAᗮ :=
    fun g _ hw ↦ hunit.apply_mem_orthogonal hWA_inv g hw
  let ρ₁ : ContRepresentation ℝ (A × B) ↥WA := ρ.subrepresentation WA hWA_inv
  let ρ₂ : ContRepresentation ℝ (A × B) ↥WAᗮ := ρ.subrepresentation WAᗮ hWA_orth_inv
  let σB : ContRepresentation ℝ B ↥WA := ρ₁.restrict (inr : B →* A × B)
  let σA : ContRepresentation ℝ A ↥WAᗮ := (hunit.restrict (inl : A →* A × B)).invariantsOrthogonal
  have hσB_bot : σB.invariants = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have hw_all : (w : W) ∈ ρ.invariants := fun ⟨a, b⟩ ↦ by
      have ha : ρ (a, 1) (w : W) = (w : W) := w.2 a
      have hb : ρ (1, b) (w : W) = (w : W) := by
        have hbw := congrArg Subtype.val (hw b)
        rwa [ContRepresentation.restrict_apply_apply,
          ContRepresentation.coe_subrepresentation_apply] at hbw
      have hprod : ((a, b) : A × B) = (1, b) * (a, 1) := Prod.ext (one_mul a).symm (mul_one b).symm
      rw [hprod, rep_mul_apply, ha, hb]
    rw [hinv, Submodule.mem_bot] at hw_all
    exact Subtype.ext hw_all
  have hσA_sc : σA.IsJointlyContinuous := by
    rw [ContRepresentation.isJointlyContinuous_iff, Topology.IsInducing.subtypeVal.continuous_iff]
    exact ((hsc.restrict inl).continuous_comp continuous_fst
      (continuous_subtype_val.comp continuous_snd)).congr fun p ↦
        (ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply _ p.1 p.2).symm
  have hσB_sc : σB.IsJointlyContinuous :=
    (hsc.subrepresentation WA hWA_inv).restrict inr
  obtain ⟨⟨KA, CA, hKA, hCA, hKazA⟩, hCocA⟩ :=
    hA.firstVanish σA (hunit.restrict _).isUnitary_invariantsOrthogonal hσA_sc
      (hunit.restrict _).invariants_invariantsOrthogonal
  obtain ⟨⟨KB, CB, hKB, hCB, hKazB⟩, hCocB⟩ :=
    hB.firstVanish σB ((hunit.subrepresentation hWA_inv).restrict _) hσB_sc hσB_bot
  let P₁ : W →L[ℝ] W := WA.starProjection
  have hP₁_comm : ∀ g : A × B, ∀ v : W, P₁ (ρ g v) = ρ g (P₁ v) :=
    fun g v ↦ hunit.starProjection_apply_comm hWA_inv g v
  have hP₁_norm : ∀ v : W, ‖P₁ v‖ ≤ ‖v‖ ∧ ‖v - P₁ v‖ ≤ ‖v‖ := fun v ↦ by
    have horth : ⟪P₁ v, v - P₁ v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal WA (v - P₁ v)).mp
        (WA.sub_starProjection_mem_orthogonal v) (P₁ v) (WA.starProjection_apply_mem v)
    have hsum : P₁ v + (v - P₁ v) = v := add_sub_cancel _ _
    have hpyth : ‖v‖ ^ 2 = ‖P₁ v‖ ^ 2 + ‖v - P₁ v‖ ^ 2 := by
      have hsq := norm_add_sq_real (P₁ v) (v - P₁ v)
      rw [hsum, horth] at hsq
      linarith
    constructor
    · nlinarith [sq_nonneg ‖v - P₁ v‖, norm_nonneg (P₁ v), norm_nonneg v]
    · nlinarith [sq_nonneg ‖P₁ v‖, norm_nonneg (v - P₁ v), norm_nonneg v]
  constructor
  · refine ⟨(KA ∪ {1}) ×ˢ (KB ∪ {1}), CA + CB,
      (hKA.union isCompact_singleton).prod (hKB.union isCompact_singleton),
      add_nonneg hCA hCB, fun w M hM hle ↦ ?_⟩
    let w₁ : ↥WA := ⟨P₁ w, WA.starProjection_apply_mem w⟩
    let w₂ : ↥WAᗮ := ⟨w - P₁ w, WA.sub_starProjection_mem_orthogonal w⟩
    have hw₁_le : ‖w₁‖ ≤ CB * M := by
      refine hKazB w₁ M hM fun b hb ↦ ?_
      have hmem : ((1 : A), b) ∈ (KA ∪ {1}) ×ˢ (KB ∪ {1}) :=
        ⟨Or.inr (Set.mem_singleton 1), Or.inl hb⟩
      have heq : ((σB b w₁ - w₁ : ↥WA) : W) = P₁ (ρ (1, b) w - w) := by
        rw [Submodule.coe_sub, ContRepresentation.restrict_apply_apply,
          ContRepresentation.coe_subrepresentation_apply]
        change ρ (1, b) (P₁ w) - P₁ w = P₁ (ρ (1, b) w - w)
        rw [map_sub, hP₁_comm]
      have hnorm_sub : ‖σB b w₁ - w₁‖ = ‖((σB b w₁ - w₁ : ↥WA) : W)‖ := rfl
      rw [hnorm_sub, heq]
      exact (hP₁_norm (ρ (1, b) w - w)).1.trans (hle (1, b) hmem)
    have hw₂_le : ‖w₂‖ ≤ CA * M := by
      refine hKazA w₂ M hM fun a ha ↦ ?_
      have hmem : (a, (1 : B)) ∈ (KA ∪ {1}) ×ˢ (KB ∪ {1}) :=
        ⟨Or.inl ha, Or.inr (Set.mem_singleton 1)⟩
      have heq : ((σA a w₂ - w₂ : ↥WAᗮ) : W) = (ρ (a, 1) w - w) - P₁ (ρ (a, 1) w - w) := by
        rw [Submodule.coe_sub, ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply]
        change ρ (a, 1) (w - P₁ w) - (w - P₁ w) = (ρ (a, 1) w - w) - P₁ (ρ (a, 1) w - w)
        rw [map_sub, map_sub, hP₁_comm]
        abel
      have hnorm_sub : ‖σA a w₂ - w₂‖ = ‖((σA a w₂ - w₂ : ↥WAᗮ) : W)‖ := rfl
      rw [hnorm_sub, heq]
      exact (hP₁_norm (ρ (a, 1) w - w)).2.trans (hle (a, 1) hmem)
    have hw_sum : w = (w₁ : W) + (w₂ : W) := (add_sub_cancel (P₁ w) w).symm
    rw [hw_sum]
    calc ‖(w₁ : W) + (w₂ : W)‖
        ≤ ‖(w₁ : W)‖ + ‖(w₂ : W)‖ := norm_add_le _ _
      _ = ‖w₁‖ + ‖w₂‖ := rfl
      _ ≤ CB * M + CA * M := add_le_add hw₁_le hw₂_le
      _ = (CA + CB) * M := by ring
  · intro u hu_cont hu_coc
    let u₁ (g : A × B) : ↥WA := ⟨P₁ (u g), WA.starProjection_apply_mem (u g)⟩
    let u₂ (g : A × B) : ↥WAᗮ := ⟨u g - P₁ (u g), WA.sub_starProjection_mem_orthogonal (u g)⟩
    have hu₁_cont : Continuous u₁ := (P₁.continuous.comp hu_cont).subtype_mk _
    have hu₂_cont : Continuous u₂ := (hu_cont.sub (P₁.continuous.comp hu_cont)).subtype_mk _
    have hu₁_coc : IsCrossedHom ρ₁ u₁ := fun g h ↦ Subtype.ext (by
      rw [Submodule.coe_add, ContRepresentation.coe_subrepresentation_apply]
      change P₁ (u (g * h)) = P₁ (u g) + ρ g (P₁ (u h))
      rw [hu_coc g h, map_add, hP₁_comm])
    have hu₂_coc : IsCrossedHom ρ₂ u₂ := fun g h ↦ Subtype.ext (by
      rw [Submodule.coe_add, ContRepresentation.coe_subrepresentation_apply]
      change u (g * h) - P₁ (u (g * h)) = (u g - P₁ (u g)) + ρ g (u h - P₁ (u h))
      rw [hu_coc g h, map_add, map_sub, hP₁_comm]
      abel)
    have hu₁_A : ∀ a : A, u₁ (a, 1) = 0 := fun a ↦ by
      let φ : A →* Multiplicative ↥WA :=
        { toFun := fun x ↦ Multiplicative.ofAdd (u₁ (x, 1))
          map_one' := congrArg Multiplicative.ofAdd (crossedHom_one hu₁_coc)
          map_mul' := fun x y ↦ by
            have hxy := hu₁_coc (x, 1) (y, 1)
            have hfix : ρ₁ (x, 1) (u₁ (y, 1)) = u₁ (y, 1) := Subtype.ext (by
              rw [ContRepresentation.coe_subrepresentation_apply]
              exact (u₁ (y, 1)).2 x)
            have hprod : ((x * y, (1 : B)) : A × B) = (x, 1) * (y, 1) :=
              Prod.ext rfl (mul_one 1).symm
            rw [hprod, hxy, hfix]
            rfl }
      exact Multiplicative.ofAdd.injective (hA.homTrivial φ a)
    have hu₁_B_coc : IsCrossedHom σB (fun b ↦ u₁ (1, b)) := fun b₁ b₂ ↦ by
      dsimp only
      have hprod : (((1 : A), b₁ * b₂) : A × B) = (1, b₁) * (1, b₂) :=
        Prod.ext (mul_one 1).symm rfl
      rw [hprod]
      exact hu₁_coc (1, b₁) (1, b₂)
    obtain ⟨w₁, hw₁⟩ := hCocB (fun b ↦ u₁ (1, b)) (hu₁_cont.comp inr.continuous) hu₁_B_coc
    have hu₁_all : ∀ g : A × B, u₁ g = ρ₁ g w₁ - w₁ := fun ⟨a, b⟩ ↦ by
      have hprod : ((a, b) : A × B) = (a, 1) * (1, b) := Prod.ext (mul_one a).symm (one_mul b).symm
      have hfix_u : ρ₁ (a, 1) (u₁ (1, b)) = u₁ (1, b) := Subtype.ext (by
        rw [ContRepresentation.coe_subrepresentation_apply]
        exact (u₁ (1, b)).2 a)
      have hfix_w : ρ₁ (a, 1) w₁ = w₁ := Subtype.ext (by
        rw [ContRepresentation.coe_subrepresentation_apply]
        exact w₁.2 a)
      rw [hprod, hu₁_coc (a, 1) (1, b), hu₁_A a, zero_add, hfix_u, hw₁ b]
      change σB b w₁ - w₁ = ρ₁ ((a, 1) * (1, b)) w₁ - w₁
      have hcomm : ((a, (1 : B)) : A × B) * (1, b) = (1, b) * (a, 1) := by
        refine Prod.ext ?_ ?_
        · change a * 1 = 1 * a
          group
        · change (1 : B) * b = b * 1
          group
      rw [hcomm, rep_mul_apply, hfix_w]
      rfl
    have hu₂_A_coc : IsCrossedHom σA (fun a ↦ u₂ (a, 1)) := fun a₁ a₂ ↦ by
      dsimp only
      have hprod : ((a₁ * a₂, (1 : B)) : A × B) = (a₁, 1) * (a₂, 1) := Prod.ext rfl (mul_one 1).symm
      have h2 := hu₂_coc (a₁, 1) (a₂, 1)
      rw [← hprod] at h2
      refine Subtype.ext ?_
      have hv := congrArg Subtype.val h2
      rw [Submodule.coe_add, ContRepresentation.coe_subrepresentation_apply] at hv
      rw [Submodule.coe_add, ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply]
      exact hv
    obtain ⟨w₂, hw₂⟩ := hCocA (fun a ↦ u₂ (a, 1)) (hu₂_cont.comp inl.continuous) hu₂_A_coc
    let v₂ (g : A × B) : ↥WAᗮ := u₂ g - (ρ₂ g w₂ - w₂)
    have hv₂_coc : IsCrossedHom ρ₂ v₂ := fun g h ↦ by
      dsimp only [v₂]
      have hcb := crossedHom_cobdry ρ₂ w₂ g h
      dsimp only at hcb
      rw [hu₂_coc g h, hcb]
      simp only [map_sub]
      abel
    have hv₂_A : ∀ a : A, v₂ (a, 1) = 0 := fun a ↦ by
      refine sub_eq_zero.mpr (Subtype.ext ?_)
      have hv := congrArg Subtype.val (hw₂ a)
      rw [Submodule.coe_sub, ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply] at hv
      rw [Submodule.coe_sub, ContRepresentation.coe_subrepresentation_apply]
      exact hv
    have hv₂_B : ∀ b : B, v₂ (1, b) = 0 := fun b ↦ by
      have hmem_WA : ((v₂ (1, b) : ↥WAᗮ) : W) ∈ WA := fun a ↦ by
        have h1 := hv₂_coc (a, 1) (1, b)
        have h2 := hv₂_coc (1, b) (a, 1)
        have hcomm : ((a, (1 : B)) : A × B) * (1, b) = (1, b) * (a, 1) := by
          refine Prod.ext ?_ ?_
          · change a * 1 = 1 * a
            group
          · change (1 : B) * b = b * 1
            group
        rw [hv₂_A a, zero_add] at h1
        rw [hv₂_A a, map_zero, add_zero, ← hcomm] at h2
        have hv := congrArg Subtype.val (h1.symm.trans h2)
        rwa [ContRepresentation.coe_subrepresentation_apply] at hv
      exact Subtype.ext
        ((Submodule.disjoint_def.mp WA.orthogonal_disjoint) _ hmem_WA (v₂ (1, b)).2)
    have hu₂_all : ∀ g : A × B, u₂ g = ρ₂ g w₂ - w₂ := fun ⟨a, b⟩ ↦ by
      have hprod : ((a, b) : A × B) = (a, 1) * (1, b) := Prod.ext (mul_one a).symm (one_mul b).symm
      have hv0 : v₂ (a, b) = 0 := by
        rw [hprod, hv₂_coc (a, 1) (1, b), hv₂_A a, hv₂_B b, map_zero, add_zero]
      exact sub_eq_zero.mp hv0
    refine ⟨(w₁ : W) + (w₂ : W), fun g ↦ ?_⟩
    have hsum : u g = (u₁ g : W) + (u₂ g : W) := (add_sub_cancel (P₁ (u g)) (u g)).symm
    rw [hsum, hu₁_all g, hu₂_all g, Submodule.coe_sub, Submodule.coe_sub,
      ContRepresentation.coe_subrepresentation_apply,
      ContRepresentation.coe_subrepresentation_apply, map_add]
    abel

private theorem triv_second_vanish {A B V : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (hA : HasFactorVanish A) (hB : HasFactorVanish B)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] (ρ : ContRepresentation ℝ (A × B) V)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (htriv : ∀ (a : A) (v : V), ρ (a, 1) v = v)
    (γ : (A × B) × (A × B) → V) (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (hγ_one : γ (1, 1) = 0) :
    ∃ Φ : A × B → V, Continuous Φ ∧ ∀ g h : A × B, γ (g, h) = repCobdry ρ Φ (g, h) := by
  let inl : A →ₜ* A × B := ⟨MonoidHom.inl A B, continuous_id.prodMk continuous_const⟩
  let inr : B →ₜ* A × B := ⟨MonoidHom.inr A B, continuous_const.prodMk continuous_id⟩
  have hact_eq : ∀ (a : A) (b : B) (v : V), ρ (a, b) v = ρ (1, b) v := fun a b v ↦ by
    have hprod : ((a, b) : A × B) = (1, b) * (a, 1) := Prod.ext (one_mul a).symm (mul_one b).symm
    rw [hprod, rep_mul_apply, htriv a v]
  let ρA := ρ.restrict (inl : A →* A × B)
  let γA (p : A × A) : V := γ ((p.1, 1), (p.2, 1))
  have hγA_cont : Continuous γA := hγ_cont.comp (inl.continuous.prodMap inl.continuous)
  have hγA_coc : IsRepCocycle ρA γA := fun a₁ a₂ a₃ ↦ by
    have h12 : ((a₁ * a₂, (1 : B)) : A × B) = (a₁, 1) * (a₂, 1) := Prod.ext rfl (mul_one 1).symm
    have h23 : ((a₂ * a₃, (1 : B)) : A × B) = (a₂, 1) * (a₃, 1) := Prod.ext rfl (mul_one 1).symm
    dsimp only [γA, ρA, ContRepresentation.restrict_apply_apply]
    change ρ (a₁, 1) (γ ((a₂, 1), (a₃, 1))) - γ ((a₁ * a₂, 1), (a₃, 1)) +
      γ ((a₁, 1), (a₂ * a₃, 1)) - γ ((a₁, 1), (a₂, 1)) = 0
    rw [h12, h23]
    exact hγ_coc (a₁, 1) (a₂, 1) (a₃, 1)
  have hγA_one : γA (1, 1) = 0 := hγ_one
  obtain ⟨ψA, hψA_cont, hψA⟩ :=
    hA.secondVanish ρA (hunit.restrict _) (hsc.restrict inl) γA hγA_cont hγA_coc hγA_one
  have hψA_one : ψA 1 = 0 := by
    have h1 := hψA 1 1
    rw [hγA_one, repCobdry_apply, rep_one_apply, one_mul] at h1
    have hsimp : ψA 1 - ψA 1 + ψA 1 = ψA 1 := by abel
    rw [hsimp] at h1
    exact h1.symm
  let FA (g : A × B) : V := ψA g.1
  let δ (p : (A × B) × (A × B)) : V := γ p - repCobdry ρ FA p
  have hδ_cont : Continuous δ :=
    hγ_cont.sub
      (((hsc.continuous_comp continuous_fst
        (hψA_cont.comp (continuous_fst.comp continuous_snd))).sub
        (hψA_cont.comp (continuous_fst.comp (continuous_fst.mul continuous_snd)))).add
        (hψA_cont.comp (continuous_fst.comp continuous_fst)))
  have hδ_coc : IsRepCocycle ρ δ := cocycle_sub_cobdry hγ_coc FA
  have hδ_one : δ (1, 1) = 0 := by
    dsimp only [δ, FA]
    rw [repCobdry_apply]
    change γ (1, 1) - (ρ 1 (ψA 1) - ψA (1 * 1) + ψA 1) = 0
    rw [hγ_one, hψA_one, mul_one, hψA_one, map_zero]
    abel
  have hδ_A : ∀ a₁ a₂ : A, δ ((a₁, 1), (a₂, 1)) = 0 := fun a₁ a₂ ↦ by
    dsimp only [δ, FA]
    rw [repCobdry_apply]
    exact sub_eq_zero.mpr (hψA a₁ a₂)
  let _ : Fact (IsRepCocycle ρ δ ∧ δ (1, 1) = 0) := ⟨⟨hδ_coc, hδ_one⟩⟩
  let sA : A →* AffExt ρ δ :=
    { toFun := fun a ↦ affSec ρ δ (a, 1)
      map_one' := rfl
      map_mul' := fun a₁ a₂ ↦ by
        change AffExt.mk (a₁ * a₂, 1) 0 =
          AffExt.mk ((a₁, 1) * (a₂, 1)) (0 + ρ (a₁, 1) 0 + δ ((a₁, 1), (a₂, 1)))
        rw [hδ_A a₁ a₂, map_zero, zero_add, add_zero]
        exact congrArg (fun g ↦ AffExt.mk g 0) (Prod.ext rfl (mul_one 1).symm) }
  have hcomm_sec : ∀ (a : A) (b : B),
      affSec ρ δ (1, b) * sA a = sA a * affSec ρ δ (1, b) := fun a b ↦ by
    let conjHom : A →* AffExt ρ δ :=
      { toFun := fun x ↦ affSec ρ δ (1, b) * sA x * (affSec ρ δ (1, b))⁻¹
        map_one' := by rw [map_one, mul_one, mul_inv_cancel]
        map_mul' := fun x y ↦ by
          rw [map_mul]
          group }
    have hbase : ∀ x : A, (conjHom x).base = (x, 1) := fun x ↦ by
      change (((1, b) : A × B) * (x, 1)) * (1, b)⁻¹ = (x, 1)
      refine Prod.ext ?_ ?_
      · change 1 * x * 1⁻¹ = x
        group
      · change b * 1 * b⁻¹ = 1
        group
    have hconj_eq : ∀ x : A, conjHom x = affVec ρ δ (conjHom x).vec * sA x := fun x ↦ by
      have h1 : (affVec ρ δ (conjHom x).vec * sA x).base = (x, 1) := one_mul (x, 1)
      have h2 : (affVec ρ δ (conjHom x).vec * sA x).vec = (conjHom x).vec := by
        change (conjHom x).vec + ρ 1 0 + δ (1, (x, 1)) = (conjHom x).vec
        rw [map_zero, (repCocycle_unit hδ_coc hδ_one (x, 1)).1, add_zero, add_zero]
      cases hc : conjHom x with
      | mk b₀ v₀ =>
        have hb₀ : b₀ = (x, 1) := by
          have hb := hbase x
          rwa [hc] at hb
        subst hb₀
        cases hm : affVec ρ δ v₀ * sA x with
        | mk b₁ v₁ =>
          have hb₁ : b₁ = (x, 1) := by
            have h1' := h1
            rwa [hc, hm] at h1'
          have hv₁ : v₁ = v₀ := by
            have h2' := h2
            rwa [hc, hm] at h2'
          subst hb₁ hv₁
          rfl
    let φ : A →* Multiplicative V :=
      { toFun := fun x ↦ Multiplicative.ofAdd (conjHom x).vec
        map_one' := by
          rw [map_one]
          rfl
        map_mul' := fun x y ↦ by
          have hm := conjHom.map_mul x y
          rw [hconj_eq (x * y), hconj_eq x, hconj_eq y, sA.map_mul] at hm
          have hmid : sA x * (affVec ρ δ (conjHom y).vec * sA y) =
              affVec ρ δ (conjHom y).vec * (sA x * sA y) := by
            have hc := affConj_vec ρ δ (x, 1) (conjHom y).vec
            rw [htriv x _] at hc
            change sA x * affVec ρ δ (conjHom y).vec = affVec ρ δ (conjHom y).vec * sA x at hc
            rw [← mul_assoc, hc, mul_assoc]
          have hrhs : (affVec ρ δ (conjHom x).vec * sA x) *
              (affVec ρ δ (conjHom y).vec * sA y) =
              affVec ρ δ ((conjHom x).vec + (conjHom y).vec) * (sA x * sA y) := by
            rw [mul_assoc, hmid, ← mul_assoc, affVec_mul]
          rw [hrhs] at hm
          have hvec_eq : (conjHom (x * y)).vec = (conjHom x).vec + (conjHom y).vec :=
            congrArg AffExt.vec (mul_right_cancel hm)
          rw [hvec_eq, ofAdd_add] }
    have hv0 : (conjHom a).vec = 0 := Multiplicative.ofAdd.injective (hA.homTrivial φ a)
    have hconj_a := hconj_eq a
    rw [hv0] at hconj_a
    have hone : affVec ρ δ (0 : V) = 1 := rfl
    rw [hone, one_mul] at hconj_a
    exact (eq_mul_inv_iff_mul_eq.mp hconj_a.symm).symm
  let c₁ (g : A × B) : V := δ ((g.1, 1), (1, g.2))
  have hc₁_cont : Continuous c₁ :=
    hδ_cont.comp ((inl.continuous.comp continuous_fst).prodMk
      (inr.continuous.comp continuous_snd))
  have hδ_red : ∀ g h : A × B,
      δ (g, h) + repCobdry ρ c₁ (g, h) = δ ((1, g.2), (1, h.2)) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
    let σ (x : A × B) : AffExt ρ δ := sA x.1 * affSec ρ δ (1, x.2)
    have hσ_eq : ∀ x : A × B, σ x = ⟨x, c₁ x⟩ := fun ⟨a, b⟩ ↦ by
      change AffExt.mk ((a, 1) * (1, b)) (0 + ρ (a, 1) 0 + δ ((a, 1), (1, b))) =
        AffExt.mk (a, b) (δ ((a, 1), (1, b)))
      rw [map_zero, zero_add, zero_add]
      exact congrArg (fun p ↦ AffExt.mk p _) (Prod.ext (mul_one a) (one_mul b))
    have hprod_lhs : σ (a₁, b₁) * σ (a₂, b₂) =
        ⟨(a₁ * a₂, b₁ * b₂),
          c₁ (a₁, b₁) + ρ (a₁, b₁) (c₁ (a₂, b₂)) + δ ((a₁, b₁), (a₂, b₂))⟩ := by
      rw [hσ_eq (a₁, b₁), hσ_eq (a₂, b₂)]
      rfl
    have hprod_rhs : σ (a₁, b₁) * σ (a₂, b₂) =
        ⟨(a₁ * a₂, b₁ * b₂), δ ((1, b₁), (1, b₂)) + c₁ (a₁ * a₂, b₁ * b₂)⟩ := by
      dsimp only [σ]
      have hrearr : (sA a₁ * affSec ρ δ (1, b₁)) * (sA a₂ * affSec ρ δ (1, b₂)) =
          (sA a₁ * sA a₂) * (affSec ρ δ (1, b₁) * affSec ρ δ (1, b₂)) := by
        rw [mul_assoc (sA a₁), ← mul_assoc (affSec ρ δ (1, b₁)), hcomm_sec a₂ b₁]
        group
      rw [hrearr, ← sA.map_mul]
      change affSec ρ δ (a₁ * a₂, 1) *
          AffExt.mk ((1, b₁) * (1, b₂)) (0 + ρ (1, b₁) 0 + δ ((1, b₁), (1, b₂))) = _
      rw [map_zero, zero_add, zero_add]
      have hb_eq : ((1 : A), b₁) * (1, b₂) = (1, b₁ * b₂) := Prod.ext (mul_one 1) rfl
      rw [hb_eq]
      change AffExt.mk ((a₁ * a₂, 1) * (1, b₁ * b₂))
          (0 + ρ (a₁ * a₂, 1) (δ ((1, b₁), (1, b₂))) + δ ((a₁ * a₂, 1), (1, b₁ * b₂))) = _
      rw [htriv (a₁ * a₂) _, zero_add]
      exact congrArg (fun p ↦ AffExt.mk p _) (Prod.ext (mul_one _) (one_mul _))
    have hvec : c₁ (a₁, b₁) + ρ (a₁, b₁) (c₁ (a₂, b₂)) + δ ((a₁, b₁), (a₂, b₂)) =
        δ ((1, b₁), (1, b₂)) + c₁ (a₁ * a₂, b₁ * b₂) :=
      congrArg AffExt.vec (hprod_lhs.symm.trans hprod_rhs)
    rw [repCobdry_apply]
    change δ ((a₁, b₁), (a₂, b₂)) +
        (ρ (a₁, b₁) (c₁ (a₂, b₂)) - c₁ (a₁ * a₂, b₁ * b₂) + c₁ (a₁, b₁)) = δ ((1, b₁), (1, b₂))
    have hδ_val : δ ((a₁, b₁), (a₂, b₂)) =
        δ ((1, b₁), (1, b₂)) + c₁ (a₁ * a₂, b₁ * b₂) -
          c₁ (a₁, b₁) - ρ (a₁, b₁) (c₁ (a₂, b₂)) := by
      rw [← hvec]
      abel
    rw [hδ_val]
    abel
  let ρB := ρ.restrict (inr : B →* A × B)
  let δB (p : B × B) : V := δ ((1, p.1), (1, p.2))
  have hδB_cont : Continuous δB := hδ_cont.comp (inr.continuous.prodMap inr.continuous)
  have hδB_coc : IsRepCocycle ρB δB := fun b₁ b₂ b₃ ↦ by
    have h12 : (((1 : A), b₁ * b₂) : A × B) = (1, b₁) * (1, b₂) := Prod.ext (mul_one 1).symm rfl
    have h23 : (((1 : A), b₂ * b₃) : A × B) = (1, b₂) * (1, b₃) := Prod.ext (mul_one 1).symm rfl
    dsimp only [δB, ρB, ContRepresentation.restrict_apply_apply]
    change ρ (1, b₁) (δ ((1, b₂), (1, b₃))) - δ ((1, b₁ * b₂), (1, b₃)) +
      δ ((1, b₁), (1, b₂ * b₃)) - δ ((1, b₁), (1, b₂)) = 0
    rw [h12, h23]
    exact hδ_coc (1, b₁) (1, b₂) (1, b₃)
  obtain ⟨ψB, hψB_cont, hψB⟩ :=
    hB.secondVanish ρB (hunit.restrict _) (hsc.restrict inr) δB hδB_cont hδB_coc hδ_one
  refine ⟨fun g ↦ FA g - c₁ g + ψB g.2,
    ((hψA_cont.comp continuous_fst).sub hc₁_cont).add (hψB_cont.comp continuous_snd),
    fun g h ↦ ?_⟩
  have hred : γ (g, h) - (ρ g (FA h) - FA (g * h) + FA g) +
      (ρ g (c₁ h) - c₁ (g * h) + c₁ g) = δ ((1, g.2), (1, h.2)) := by
    have hr := hδ_red g h
    rw [repCobdry_apply] at hr
    change γ (g, h) - repCobdry ρ FA (g, h) +
      (ρ g (c₁ h) - c₁ (g * h) + c₁ g) = δ ((1, g.2), (1, h.2)) at hr
    rwa [repCobdry_apply] at hr
  have hb_cob := hψB g.2 h.2
  simp only [δB, ρB, repCobdry_apply, ContRepresentation.restrict_apply_apply] at hb_cob
  change δ ((1, g.2), (1, h.2)) = ρ (1, g.2) (ψB h.2) - ψB (g.2 * h.2) + ψB g.2 at hb_cob
  rw [← hact_eq g.1 g.2 (ψB h.2)] at hb_cob
  rw [repCobdry_apply]
  rw [map_add, map_sub]
  calc γ (g, h)
      = (γ (g, h) - (ρ g (FA h) - FA (g * h) + FA g) +
          (ρ g (c₁ h) - c₁ (g * h) + c₁ g)) +
          (ρ g (FA h) - FA (g * h) + FA g) -
          (ρ g (c₁ h) - c₁ (g * h) + c₁ g) := by abel
    _ = δ ((1, g.2), (1, h.2)) + (ρ g (FA h) - FA (g * h) + FA g) -
          (ρ g (c₁ h) - c₁ (g * h) + c₁ g) := by rw [hred]
    _ = ρ g (FA h) - ρ g (c₁ h) + ρ g (ψB h.2) -
          (FA (g * h) - c₁ (g * h) + ψB (g * h).2) +
          (FA g - c₁ g + ψB g.2) := by
        rw [hb_cob]
        change (ρ g (ψB h.2) - ψB (g.2 * h.2) + ψB g.2) +
          (ρ g (FA h) - FA (g * h) + FA g) -
          (ρ g (c₁ h) - c₁ (g * h) + c₁ g) =
          ρ g (FA h) - ρ g (c₁ h) + ρ g (ψB h.2) -
            (FA (g * h) - c₁ (g * h) + ψB (g.2 * h.2)) +
            (FA g - c₁ g + ψB g.2)
        abel

private theorem orth_second_vanish {A B V : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (hA : HasFactorVanish A)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] (ρ : ContRepresentation ℝ (A × B) V)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hbot : (ρ.restrict (MonoidHom.inl A B)).invariants = ⊥)
    (γ : (A × B) × (A × B) → V) (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (hγ_one : γ (1, 1) = 0) :
    ∃ Φ : A × B → V, Continuous Φ ∧ ∀ g h : A × B, γ (g, h) = repCobdry ρ Φ (g, h) := by
  let inl : A →ₜ* A × B := ⟨MonoidHom.inl A B, continuous_id.prodMk continuous_const⟩
  let inr : B →ₜ* A × B := ⟨MonoidHom.inr A B, continuous_const.prodMk continuous_id⟩
  let ρA := ρ.restrict (inl : A →* A × B)
  let γA (p : A × A) : V := γ ((p.1, 1), (p.2, 1))
  have hγA_cont : Continuous γA := hγ_cont.comp (inl.continuous.prodMap inl.continuous)
  have hγA_coc : IsRepCocycle ρA γA := fun a₁ a₂ a₃ ↦ by
    have h12 : ((a₁ * a₂, (1 : B)) : A × B) = (a₁, 1) * (a₂, 1) := Prod.ext rfl (mul_one 1).symm
    have h23 : ((a₂ * a₃, (1 : B)) : A × B) = (a₂, 1) * (a₃, 1) := Prod.ext rfl (mul_one 1).symm
    dsimp only [γA, ρA, ContRepresentation.restrict_apply_apply]
    change ρ (a₁, 1) (γ ((a₂, 1), (a₃, 1))) - γ ((a₁ * a₂, 1), (a₃, 1)) +
      γ ((a₁, 1), (a₂ * a₃, 1)) - γ ((a₁, 1), (a₂, 1)) = 0
    rw [h12, h23]
    exact hγ_coc (a₁, 1) (a₂, 1) (a₃, 1)
  obtain ⟨ψA, hψA_cont, hψA⟩ :=
    hA.secondVanish ρA (hunit.restrict _) (hsc.restrict inl) γA hγA_cont hγA_coc hγ_one
  have hψA_one : ψA 1 = 0 := by
    have h1 := hψA 1 1
    rw [show γA (1, 1) = 0 from hγ_one, repCobdry_apply, rep_one_apply, one_mul] at h1
    have hsimp : ψA 1 - ψA 1 + ψA 1 = ψA 1 := by abel
    rw [hsimp] at h1
    exact h1.symm
  let FA (g : A × B) : V := ψA g.1
  let δ (p : (A × B) × (A × B)) : V := γ p - repCobdry ρ FA p
  have hδ_cont : Continuous δ :=
    hγ_cont.sub
      (((hsc.continuous_comp continuous_fst
        (hψA_cont.comp (continuous_fst.comp continuous_snd))).sub
        (hψA_cont.comp (continuous_fst.comp (continuous_fst.mul continuous_snd)))).add
        (hψA_cont.comp (continuous_fst.comp continuous_fst)))
  have hδ_coc : IsRepCocycle ρ δ := cocycle_sub_cobdry hγ_coc FA
  have hδ_one : δ (1, 1) = 0 := by
    dsimp only [δ, FA]
    rw [repCobdry_apply]
    change γ (1, 1) - (ρ 1 (ψA 1) - ψA (1 * 1) + ψA 1) = 0
    rw [hγ_one, hψA_one, mul_one, hψA_one, map_zero]
    abel
  have hδ_A : ∀ a₁ a₂ : A, δ ((a₁, 1), (a₂, 1)) = 0 := fun a₁ a₂ ↦
    sub_eq_zero.mpr (hψA a₁ a₂)
  let _ : Fact (IsRepCocycle ρ δ ∧ δ (1, 1) = 0) := ⟨⟨hδ_coc, hδ_one⟩⟩
  let sA : A →* AffExt ρ δ :=
    { toFun := fun a ↦ affSec ρ δ (a, 1)
      map_one' := rfl
      map_mul' := fun a₁ a₂ ↦ by
        change AffExt.mk (a₁ * a₂, 1) 0 =
          AffExt.mk ((a₁, 1) * (a₂, 1)) (0 + ρ (a₁, 1) 0 + δ ((a₁, 1), (a₂, 1)))
        rw [hδ_A a₁ a₂, map_zero, zero_add, add_zero]
        exact congrArg (fun g ↦ AffExt.mk g 0) (Prod.ext rfl (mul_one 1).symm) }
  let conjFn (b : B) (a : A) : AffExt ρ δ :=
    affSec ρ δ (1, b) * sA a * (affSec ρ δ (1, b))⁻¹
  let uFn (p : B × A) : V := (conjFn p.1 p.2).vec
  have huFn_eq : ∀ (b : B) (a : A),
      uFn (b, a) = δ ((1, b), (a, 1)) -
        ρ (a, 1) (δ ((1, b), (1, b⁻¹))) + δ ((a, b), (1, b⁻¹)) := fun b a ↦ by
    have hb_inv : ((1 : A), b)⁻¹ = (1, b⁻¹) := Prod.ext inv_one rfl
    have hmul_ab : ((1 : A), b) * (a, 1) = (a, b) := Prod.ext (one_mul a) (mul_one b)
    have hmul_tot : ((a, b) : A × B) * (1, b⁻¹) = (a, 1) :=
      Prod.ext (mul_one a) (mul_inv_cancel b)
    have h1 : affSec ρ δ (1, b) * sA a = ⟨(a, b), δ ((1, b), (a, 1))⟩ := by
      change AffExt.mk ((1, b) * (a, 1)) (0 + ρ (1, b) 0 + δ ((1, b), (a, 1))) = _
      rw [hmul_ab, map_zero, zero_add, zero_add]
    have h2 : (affSec ρ δ (1, b))⁻¹ = ⟨(1, b⁻¹), -ρ (1, b⁻¹) (δ ((1, b), (1, b⁻¹)))⟩ := by
      change AffExt.mk (1, b)⁻¹ (-ρ (1, b)⁻¹ 0 - ρ (1, b)⁻¹ (δ ((1, b), (1, b)⁻¹))) = _
      rw [hb_inv, map_zero, neg_zero, zero_sub]
    dsimp only [uFn, conjFn]
    rw [h1, h2]
    change (AffExt.mk ((a, b) * (1, b⁻¹))
      (δ ((1, b), (a, 1)) + ρ (a, b) (-ρ (1, b⁻¹) (δ ((1, b), (1, b⁻¹)))) +
        δ ((a, b), (1, b⁻¹)))).vec = _
    dsimp only
    rw [map_neg, ← rep_mul_apply, hmul_tot]
    abel
  have huFn_cont : Continuous uFn := by
    have hfun : uFn = fun p : B × A ↦
        δ ((1, p.1), (p.2, 1)) -
          ρ (p.2, 1) (δ ((1, p.1), (1, p.1⁻¹))) +
          δ ((p.2, p.1), (1, p.1⁻¹)) :=
      funext fun ⟨b, a⟩ ↦ huFn_eq b a
    rw [hfun]
    have hc1 : Continuous fun p : B × A ↦ δ ((1, p.1), (p.2, 1)) :=
      hδ_cont.comp ((inr.continuous.comp continuous_fst).prodMk
        (inl.continuous.comp continuous_snd))
    have hc2 : Continuous fun p : B × A ↦ ρ (p.2, 1) (δ ((1, p.1), (1, p.1⁻¹))) :=
      hsc.continuous_comp (inl.continuous.comp continuous_snd)
        (hδ_cont.comp ((inr.continuous.comp continuous_fst).prodMk
          (inr.continuous.comp continuous_fst.inv)))
    have hc3 : Continuous fun p : B × A ↦ δ ((p.2, p.1), (1, p.1⁻¹)) :=
      hδ_cont.comp ((continuous_snd.prodMk continuous_fst).prodMk
        (inr.continuous.comp continuous_fst.inv))
    exact (hc1.sub hc2).add hc3
  have hconj_decomp : ∀ (b : B) (a : A),
      conjFn b a = affVec ρ δ (uFn (b, a)) * sA a := fun b a ↦ by
    have hbase : (conjFn b a).base = (a, 1) := by
      change (((1, b) : A × B) * (a, 1)) * (1, b)⁻¹ = (a, 1)
      refine Prod.ext ?_ ?_
      · change 1 * a * 1⁻¹ = a
        group
      · change b * 1 * b⁻¹ = 1
        group
    cases hc : conjFn b a with
    | mk g₀ v₀ =>
      have hg₀ : g₀ = (a, 1) := by
        have hb := hbase
        rwa [hc] at hb
      subst hg₀
      have hv₀ : uFn (b, a) = v₀ := by
        dsimp only [uFn]
        rw [hc]
      rw [hv₀]
      change AffExt.mk (a, 1) v₀ =
        AffExt.mk (1 * (a, 1)) (v₀ + ρ 1 0 + δ (1, (a, 1)))
      rw [one_mul, map_zero, (repCocycle_unit hδ_coc hδ_one (a, 1)).1, add_zero, add_zero]
  have huFn_coc : ∀ b : B, IsCrossedHom ρA (fun a ↦ uFn (b, a)) := fun b a₁ a₂ ↦ by
    have hmul_hom : conjFn b (a₁ * a₂) = conjFn b a₁ * conjFn b a₂ := by
      dsimp only [conjFn]
      rw [map_mul]
      group
    rw [hconj_decomp b (a₁ * a₂), hconj_decomp b a₁, hconj_decomp b a₂, sA.map_mul] at hmul_hom
    have hmid : sA a₁ * (affVec ρ δ (uFn (b, a₂)) * sA a₂) =
        affVec ρ δ (ρ (a₁, 1) (uFn (b, a₂))) * (sA a₁ * sA a₂) := by
      have hc := affConj_vec ρ δ (a₁, 1) (uFn (b, a₂))
      change sA a₁ * affVec ρ δ (uFn (b, a₂)) =
        affVec ρ δ (ρ (a₁, 1) (uFn (b, a₂))) * sA a₁ at hc
      rw [← mul_assoc, hc, mul_assoc]
    rw [mul_assoc (affVec ρ δ (uFn (b, a₁))) (sA a₁), hmid,
      ← mul_assoc (affVec ρ δ (uFn (b, a₁))), affVec_mul] at hmul_hom
    exact congrArg AffExt.vec (mul_right_cancel hmul_hom)
  obtain ⟨⟨KA, CA, hKA, hCA, hKazA⟩, hCocA⟩ :=
    hA.firstVanish ρA (hunit.restrict _) (hsc.restrict inl) hbot
  have hz_ex : ∀ b : B, ∃ z : V, ∀ a : A, uFn (b, a) = ρA a z - z :=
    fun b ↦ hCocA (fun a ↦ uFn (b, a)) (huFn_cont.comp (continuous_const.prodMk continuous_id))
      (huFn_coc b)
  let zFn (b : B) : V := (hz_ex b).choose
  have hzFn_spec : ∀ (b : B) (a : A), uFn (b, a) = ρ (a, 1) (zFn b) - zFn b :=
    fun b a ↦ (hz_ex b).choose_spec a
  have hzFn_cont : Continuous zFn := by
    rw [continuous_iff_continuousAt]
    intro b₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hCA1 : 0 < CA + 1 := by linarith
    let η : ℝ := ε / (CA + 1)
    have hη : 0 < η := div_pos hε hCA1
    let S : Set (B × A) := { p : B × A | ‖uFn p - uFn (b₀, p.2)‖ < η }
    have hS_open : IsOpen S :=
      isOpen_lt (continuous_norm.comp
        (huFn_cont.sub (huFn_cont.comp (continuous_const.prodMk continuous_snd))))
        continuous_const
    have hsub : ({b₀} : Set B) ×ˢ KA ⊆ S := by
      rintro ⟨b', a⟩ ⟨rfl, _⟩
      change ‖uFn (b', a) - uFn (b', a)‖ < η
      rw [sub_self, norm_zero]
      exact hη
    obtain ⟨U, V_open, hU_open, _, hb₀U, hKAV, hUV_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hKA hS_open hsub
    filter_upwards [hU_open.mem_nhds (hb₀U (Set.mem_singleton b₀))] with b' hb'U
    have hle_KA : ∀ a ∈ KA, ‖ρA a (zFn b' - zFn b₀) - (zFn b' - zFn b₀)‖ ≤ η := fun a ha ↦ by
      have hmem : (b', a) ∈ S := hUV_sub ⟨hb'U, hKAV ha⟩
      have heq : ρA a (zFn b' - zFn b₀) - (zFn b' - zFn b₀) = uFn (b', a) - uFn (b₀, a) := by
        change ρ (a, 1) (zFn b' - zFn b₀) - (zFn b' - zFn b₀) = _
        rw [map_sub, hzFn_spec b' a, hzFn_spec b₀ a]
        abel
      rw [heq]
      exact le_of_lt hmem
    have hnorm_le : ‖zFn b' - zFn b₀‖ ≤ CA * η := hKazA (zFn b' - zFn b₀) η hη.le hle_KA
    rw [dist_eq_norm]
    calc ‖zFn b' - zFn b₀‖
        ≤ CA * η := hnorm_le
      _ < (CA + 1) * η := mul_lt_mul_of_pos_right (lt_add_one CA) hη
      _ = ε := mul_div_cancel₀ ε hCA1.ne'
  let τ (b : B) : AffExt ρ δ := affVec ρ δ (zFn b) * affSec ρ δ (1, b)
  have hτ_comm : ∀ (b : B) (a : A), τ b * sA a = sA a * τ b := fun b a ↦ by
    have hlhs : τ b * sA a = affVec ρ δ (zFn b + uFn (b, a)) * sA a * affSec ρ δ (1, b) := by
      dsimp only [τ]
      have heq1 : affSec ρ δ (1, b) * sA a = conjFn b a * affSec ρ δ (1, b) := by
        dsimp only [conjFn]
        group
      rw [mul_assoc, heq1, hconj_decomp b a, ← mul_assoc, ← mul_assoc, affVec_mul]
    have hrhs : sA a * τ b = affVec ρ δ (ρ (a, 1) (zFn b)) * sA a * affSec ρ δ (1, b) := by
      dsimp only [τ]
      have hc := affConj_vec ρ δ (a, 1) (zFn b)
      change sA a * affVec ρ δ (zFn b) = affVec ρ δ (ρ (a, 1) (zFn b)) * sA a at hc
      rw [← mul_assoc, hc]
    have hsum : zFn b + uFn (b, a) = ρ (a, 1) (zFn b) := by
      rw [hzFn_spec b a]
      abel
    rw [hlhs, hrhs, hsum]
  have hτ_mul : ∀ b₁ b₂ : B, τ b₁ * τ b₂ = τ (b₁ * b₂) := fun b₁ b₂ ↦ by
    let err : AffExt ρ δ := (τ b₁ * τ b₂) * (τ (b₁ * b₂))⁻¹
    have herr_base : err.base = 1 := by
      have hbτ : ∀ b : B, (τ b).base = (1, b) := fun b ↦ one_mul (1, b)
      change (((τ b₁).base * (τ b₂).base) * (τ (b₁ * b₂)).base⁻¹) = 1
      rw [hbτ b₁, hbτ b₂, hbτ (b₁ * b₂)]
      refine Prod.ext ?_ ?_
      · change 1 * 1 * 1⁻¹ = (1 : A)
        group
      · change b₁ * b₂ * (b₁ * b₂)⁻¹ = 1
        group
    have herr_eq : err = affVec ρ δ err.vec := by
      cases he : err with
      | mk g₀ v₀ =>
        have hg₀ : g₀ = 1 := by
          have hb := herr_base
          rwa [he] at hb
        subst hg₀
        rfl
    have herr_comm : ∀ a : A, sA a * err = err * sA a := fun a ↦ by
      have hc1 := hτ_comm b₁ a
      have hc2 := hτ_comm b₂ a
      have hc12 := hτ_comm (b₁ * b₂) a
      have hinv_c : sA a * (τ (b₁ * b₂))⁻¹ = (τ (b₁ * b₂))⁻¹ * sA a := by
        apply mul_left_cancel (a := τ (b₁ * b₂))
        rw [← mul_assoc, hc12, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      dsimp only [err]
      calc sA a * (τ b₁ * τ b₂ * (τ (b₁ * b₂))⁻¹)
          = (sA a * τ b₁) * τ b₂ * (τ (b₁ * b₂))⁻¹ := by group
        _ = (τ b₁ * sA a) * τ b₂ * (τ (b₁ * b₂))⁻¹ := by rw [← hc1]
        _ = τ b₁ * (sA a * τ b₂) * (τ (b₁ * b₂))⁻¹ := by group
        _ = τ b₁ * (τ b₂ * sA a) * (τ (b₁ * b₂))⁻¹ := by rw [← hc2]
        _ = (τ b₁ * τ b₂) * (sA a * (τ (b₁ * b₂))⁻¹) := by group
        _ = (τ b₁ * τ b₂) * ((τ (b₁ * b₂))⁻¹ * sA a) := by rw [hinv_c]
        _ = (τ b₁ * τ b₂ * (τ (b₁ * b₂))⁻¹) * sA a := by group
    have herr_inv : err.vec ∈ ρA.invariants := fun a ↦ by
      have hc := herr_comm a
      rw [herr_eq] at hc
      have hconj := affConj_vec ρ δ (a, 1) err.vec
      change sA a * affVec ρ δ err.vec = affVec ρ δ (ρ (a, 1) err.vec) * sA a at hconj
      rw [hc] at hconj
      exact (congrArg AffExt.vec (mul_right_cancel hconj)).symm
    change err.vec ∈ (ρ.restrict (MonoidHom.inl A B)).invariants at herr_inv
    rw [hbot, Submodule.mem_bot] at herr_inv
    rw [herr_inv] at herr_eq
    have hone : affVec ρ δ (0 : V) = 1 := rfl
    rw [hone] at herr_eq
    exact mul_inv_eq_one.mp herr_eq
  let σ₂ (g : A × B) : AffExt ρ δ := sA g.1 * τ g.2
  have hσ₂_mul : ∀ g h : A × B, σ₂ (g * h) = σ₂ g * σ₂ h := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
    change sA (a₁ * a₂) * τ (b₁ * b₂) = (sA a₁ * τ b₁) * (sA a₂ * τ b₂)
    calc sA (a₁ * a₂) * τ (b₁ * b₂)
        = (sA a₁ * sA a₂) * (τ b₁ * τ b₂) := by rw [sA.map_mul, ← hτ_mul b₁ b₂]
      _ = sA a₁ * (sA a₂ * τ b₁) * τ b₂ := by group
      _ = sA a₁ * (τ b₁ * sA a₂) * τ b₂ := by rw [← hτ_comm b₁ a₂]
      _ = (sA a₁ * τ b₁) * (sA a₂ * τ b₂) := by group
  let c₂ (g : A × B) : V := ρ (g.1, 1) (zFn g.2) + δ ((g.1, 1), (1, g.2))
  have hc₂_cont : Continuous c₂ :=
    (hsc.continuous_comp (inl.continuous.comp continuous_fst)
      (hzFn_cont.comp continuous_snd)).add
      (hδ_cont.comp ((inl.continuous.comp continuous_fst).prodMk
        (inr.continuous.comp continuous_snd)))
  have hσ₂_eq : ∀ g : A × B, σ₂ g = ⟨g, c₂ g⟩ := fun ⟨a, b⟩ ↦ by
    have hτ_val : τ b = ⟨(1, b), zFn b⟩ := by
      change AffExt.mk (1 * (1, b)) (zFn b + ρ 1 0 + δ (1, (1, b))) = _
      rw [one_mul, map_zero, (repCocycle_unit hδ_coc hδ_one (1, b)).1, add_zero, add_zero]
    dsimp only [σ₂]
    rw [hτ_val]
    change AffExt.mk ((a, 1) * (1, b)) (0 + ρ (a, 1) (zFn b) + δ ((a, 1), (1, b))) =
      AffExt.mk (a, b) (c₂ (a, b))
    rw [zero_add]
    exact congrArg (fun p ↦ AffExt.mk p _) (Prod.ext (mul_one a) (one_mul b))
  refine ⟨fun g ↦ FA g - c₂ g, (hψA_cont.comp continuous_fst).sub hc₂_cont, fun g h ↦ ?_⟩
  have hm := hσ₂_mul g h
  rw [hσ₂_eq (g * h), hσ₂_eq g, hσ₂_eq h] at hm
  have hvec : c₂ (g * h) = c₂ g + ρ g (c₂ h) + δ (g, h) := congrArg AffExt.vec hm
  dsimp only [δ] at hvec
  rw [repCobdry_apply] at hvec
  rw [repCobdry_apply]
  rw [map_sub]
  calc γ (g, h)
      = (c₂ (g * h) - c₂ g - ρ g (c₂ h)) + (ρ g (FA h) - FA (g * h) + FA g) := by
          have hd : γ (g, h) - (ρ g (FA h) - FA (g * h) + FA g) =
              c₂ (g * h) - c₂ g - ρ g (c₂ h) := by
            rw [hvec]
            abel
          rw [← hd]
          abel
    _ = ρ g (FA h) - ρ g (c₂ h) - (FA (g * h) - c₂ (g * h)) + (FA g - c₂ g) := by abel

/-- **Lyndon–Hochschild–Serre Binary Product Vanishing (`prod_factor_vanish`)**: if `A` and `B`
satisfy `HasFactorVanish`, then `A × B` satisfies `HasFactorVanish`
(`\label{thm:gs-bpc-prod}`). -/
theorem prod_factor_vanish {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (hA : HasFactorVanish A) (hB : HasFactorVanish B) :
    HasFactorVanish (A × B) where
  homTrivial φ g := by
    rcases g with ⟨a, b⟩
    have hprod : ((a, b) : A × B) = MonoidHom.inl A B a * MonoidHom.inr A B b :=
      Prod.ext (mul_one a).symm (one_mul b).symm
    rw [hprod, map_mul]
    change (φ.comp (MonoidHom.inl A B)) a * (φ.comp (MonoidHom.inr A B)) b = 1
    rw [hA.homTrivial (φ.comp (MonoidHom.inl A B)) a,
      hB.homTrivial (φ.comp (MonoidHom.inr A B)) b, mul_one]
  firstVanish ρ hunit hsc hinv := prod_first_vanish hA hB ρ hunit hsc hinv
  secondVanish ρ hunit hsc γ hγ_cont hγ_coc hγ_one := by
    let inl : A →* A × B := MonoidHom.inl A B
    let WA : Submodule ℝ _ := (ρ.restrict inl).invariants
    have _ : CompleteSpace ↥WA := (closed_inv_set (ρ.restrict inl)).completeSpace_coe
    have _ : CompleteSpace ↥WAᗮ := (Submodule.isClosed_orthogonal WA).completeSpace_coe
    have hWA_inv : ∀ g : A × B, ∀ w ∈ WA, ρ g w ∈ WA := fun ⟨a, b⟩ w hw a' ↦ by
      have hcomm : ((a', (1 : B)) : A × B) * (a, b) = (a, b) * (a⁻¹ * a' * a, 1) := by
        refine Prod.ext ?_ ?_
        · change a' * a = a * (a⁻¹ * a' * a)
          group
        · change 1 * b = b * 1
          group
      change ρ (a', 1) (ρ (a, b) w) = ρ (a, b) w
      have hwa : ρ (a⁻¹ * a' * a, 1) w = w := hw (a⁻¹ * a' * a)
      rw [← rep_mul_apply, hcomm, rep_mul_apply, hwa]
    have hWA_orth_inv : ∀ g : A × B, ∀ w ∈ WAᗮ, ρ g w ∈ WAᗮ :=
      fun g _ hw ↦ hunit.apply_mem_orthogonal hWA_inv g hw
    let ρ₁ := ρ.subrepresentation WA hWA_inv
    let ρ₂ := ρ.subrepresentation WAᗮ hWA_orth_inv
    let P₁ : _ →L[ℝ] _ := WA.starProjection
    have hP₁_comm : ∀ g : A × B, ∀ v, P₁ (ρ g v) = ρ g (P₁ v) :=
      fun g v ↦ hunit.starProjection_apply_comm hWA_inv g v
    let γ₁ (p : (A × B) × (A × B)) : ↥WA := ⟨P₁ (γ p), WA.starProjection_apply_mem (γ p)⟩
    let γ₂ (p : (A × B) × (A × B)) : ↥WAᗮ :=
      ⟨γ p - P₁ (γ p), WA.sub_starProjection_mem_orthogonal (γ p)⟩
    have hγ₁_coc : IsRepCocycle ρ₁ γ₁ := fun g h k ↦ Subtype.ext (by
      rw [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sub,
        ContRepresentation.coe_subrepresentation_apply, Submodule.coe_zero]
      change ρ g (P₁ (γ (h, k))) - P₁ (γ (g * h, k)) + P₁ (γ (g, h * k)) - P₁ (γ (g, h)) = 0
      rw [← hP₁_comm]
      have h0 := congrArg P₁ (hγ_coc g h k)
      simpa only [map_sub, map_add, map_zero] using h0)
    have hγ₂_coc : IsRepCocycle ρ₂ γ₂ := fun g h k ↦ Subtype.ext (by
      rw [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sub,
        ContRepresentation.coe_subrepresentation_apply, Submodule.coe_zero]
      change (ρ g (γ (h, k) - P₁ (γ (h, k)))) - (γ (g * h, k) - P₁ (γ (g * h, k))) +
        (γ (g, h * k) - P₁ (γ (g, h * k))) - (γ (g, h) - P₁ (γ (g, h))) = 0
      rw [map_sub, ← hP₁_comm]
      have h0 := hγ_coc g h k
      have h0P := congrArg P₁ h0
      rw [map_sub, map_add, map_sub, map_zero] at h0P
      calc ρ g (γ (h, k)) - P₁ (ρ g (γ (h, k))) - (γ (g * h, k) - P₁ (γ (g * h, k))) +
            (γ (g, h * k) - P₁ (γ (g, h * k))) - (γ (g, h) - P₁ (γ (g, h)))
          = (ρ g (γ (h, k)) - γ (g * h, k) + γ (g, h * k) - γ (g, h)) -
            (P₁ (ρ g (γ (h, k))) - P₁ (γ (g * h, k)) +
              P₁ (γ (g, h * k)) - P₁ (γ (g, h))) := by abel
        _ = 0 := by rw [h0, h0P, sub_zero])
    have hγ₁_one : γ₁ (1, 1) = 0 := Subtype.ext (by
      change P₁ (γ (1, 1)) = 0
      rw [hγ_one, map_zero])
    have hγ₂_one : γ₂ (1, 1) = 0 := Subtype.ext (by
      change γ (1, 1) - P₁ (γ (1, 1)) = 0
      rw [hγ_one, map_zero, sub_zero])
    have htriv₁ : ∀ (a : A) (v : ↥WA), ρ₁ (a, 1) v = v := fun a v ↦ Subtype.ext (by
      rw [ContRepresentation.coe_subrepresentation_apply]
      exact v.2 a)
    have hbot₂ : (ρ₂.restrict inl).invariants = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have hv_WA : v.1 ∈ WA := fun a ↦ by
        have h := congrArg Subtype.val (hv a)
        rwa [ContRepresentation.restrict_apply_apply,
          ContRepresentation.coe_subrepresentation_apply] at h
      exact Subtype.ext
        ((Submodule.disjoint_def.mp WA.orthogonal_disjoint) _ hv_WA v.2)
    obtain ⟨Φ₁, hΦ₁_cont, hΦ₁⟩ :=
      triv_second_vanish hA hB ρ₁ (hunit.subrepresentation hWA_inv)
        (hsc.subrepresentation WA hWA_inv) htriv₁ γ₁
        ((P₁.continuous.comp hγ_cont).subtype_mk _) hγ₁_coc hγ₁_one
    obtain ⟨Φ₂, hΦ₂_cont, hΦ₂⟩ :=
      orth_second_vanish hA ρ₂ (hunit.subrepresentation hWA_orth_inv)
        (hsc.subrepresentation WAᗮ hWA_orth_inv) hbot₂ γ₂
        ((hγ_cont.sub (P₁.continuous.comp hγ_cont)).subtype_mk _) hγ₂_coc hγ₂_one
    refine ⟨fun g ↦ (Φ₁ g : _) + (Φ₂ g : _),
      (continuous_subtype_val.comp hΦ₁_cont).add (continuous_subtype_val.comp hΦ₂_cont),
      fun g h ↦ ?_⟩
    have h1 := congrArg Subtype.val (hΦ₁ g h)
    have h2 := congrArg Subtype.val (hΦ₂ g h)
    rw [repCobdry_apply, Submodule.coe_add, Submodule.coe_sub,
      ContRepresentation.coe_subrepresentation_apply] at h1 h2
    change P₁ (γ (g, h)) = ρ g (Φ₁ h) - Φ₁ (g * h) + Φ₁ g at h1
    change γ (g, h) - P₁ (γ (g, h)) = ρ g (Φ₂ h) - Φ₂ (g * h) + Φ₂ g at h2
    rw [repCobdry_apply]
    rw [map_add]
    calc γ (g, h)
        = P₁ (γ (g, h)) + (γ (g, h) - P₁ (γ (g, h))) := (add_sub_cancel _ _).symm
      _ = ρ g (Φ₁ h) + ρ g (Φ₂ h) - ((Φ₁ (g * h) : _) + (Φ₂ (g * h) : _)) +
            ((Φ₁ g : _) + (Φ₂ g : _)) := by
          rw [h2, h1]
          abel

/-- Finite-indexed product `∀ i : I, G i` inherits `HasFactorVanish` from its factors
(`\label{thm:gs-bpc-prod}`). -/
theorem pi_factor_vanish {I : Type} [Finite I] {G : I → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (hG : ∀ i : I, HasFactorVanish (G i)) :
    HasFactorVanish (∀ i : I, G i) := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  have hind : ∀ n : ℕ, ∀ {J : Type} [Fintype J], Fintype.card J = n →
      ∀ {H : J → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
        [∀ j, IsTopologicalGroup (H j)],
      (∀ j : J, HasFactorVanish (H j)) → HasFactorVanish (∀ j : J, H j) := by
    intro n
    induction n with
    | zero =>
        intro J _ hcard H _ _ _ _
        have hempty : IsEmpty J := Fintype.card_eq_zero_iff.mp hcard
        let e : Unit ≃* (∀ j : J, H j) :=
          { toFun := fun _ _ ↦ 1
            invFun := fun _ ↦ ()
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ funext fun j ↦ hempty.elim j
            map_mul' := fun _ _ ↦ funext fun j ↦ hempty.elim j }
        exact equiv_factor_vanish unit_factor_vanish e
          (continuous_pi fun j ↦ hempty.elim j) continuous_const
    | succ m ih =>
        intro J _ hcard H _ _ _ hH
        have hpos : 0 < Fintype.card J := by omega
        obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hpos
        let K := { j : J // j ≠ j₀ }
        have hcard_K : Fintype.card K = m := by
          have hcompl := Fintype.card_subtype_compl (fun j : J ↦ j = j₀)
          have hsing : Fintype.card { j : J // j = j₀ } = 1 := Fintype.card_unique
          change Fintype.card { j : J // ¬ j = j₀ } = m
          omega
        have hK_van : HasFactorVanish (∀ k : K, H k.1) := ih hcard_K fun k ↦ hH k.1
        have hprod_van : HasFactorVanish (H j₀ × (∀ k : K, H k.1)) :=
          prod_factor_vanish (hH j₀) hK_van
        let e : (H j₀ × (∀ k : K, H k.1)) ≃* (∀ j : J, H j) :=
          { toFun := fun p j ↦ if hj : j = j₀ then hj ▸ p.1 else p.2 ⟨j, hj⟩
            invFun := fun f ↦ (f j₀, fun k ↦ f k.1)
            left_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])
            right_inv := fun f ↦ funext fun j ↦ by
              by_cases hj : j = j₀
              · subst hj
                simp
              · simp [hj]
            map_mul' := fun p q ↦ funext fun j ↦ by
              change (if hj : j = j₀ then hj ▸ (p.1 * q.1) else p.2 ⟨j, hj⟩ * q.2 ⟨j, hj⟩) =
                (if hj : j = j₀ then hj ▸ p.1 else p.2 ⟨j, hj⟩) *
                  (if hj : j = j₀ then hj ▸ q.1 else q.2 ⟨j, hj⟩)
              by_cases hj : j = j₀
              · subst hj
                simp
              · simp [hj] }
        have he_cont : Continuous e := by
          refine continuous_pi fun j ↦ ?_
          by_cases hj : j = j₀
          · subst hj
            simpa [e] using continuous_fst
          · change Continuous fun p : H j₀ × (∀ k : K, H k.1) ↦
              if h : j = j₀ then h ▸ p.1 else p.2 ⟨j, h⟩
            simp only [hj, ↓reduceDIte]
            exact (continuous_apply (⟨j, hj⟩ : K)).comp continuous_snd
        have he_symm : Continuous e.symm :=
          (continuous_apply j₀).prodMk (continuous_pi fun k ↦ continuous_apply k.1)
        exact equiv_factor_vanish hprod_van e he_cont he_symm
  exact hind (Fintype.card I) rfl hG

/-! ### 3. Archimedean Product Vanishing and Congruence Descent (`12 ≤ N`) -/

/-- `ArchProd F₀ N` inherits `HasFactorVanish` from `SL_N(ℝ)` and `SL_N(ℂ)`
(`\label{thm:gs-bpc-arch}`). -/
theorem arch_factor_vanish (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hR : HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (hC : HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℂ)) :
    HasFactorVanish (ArchProd F₀ N) :=
  prod_factor_vanish (pi_factor_vanish fun _ ↦ hR) (pi_factor_vanish fun _ ↦ hC)

/-- Measurable locally compactly bounded unitary `2`-cocycle trivialization on `ArchProd F₀ N`
(`5 ≤ N`) from factor vanishing of `SL_N(ℝ)` and `SL_N(ℂ)` (`\label{thm:gs-bpc-arch}`). -/
theorem arch_rep_vanish {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (hR : HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (hC : HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W]
    {π : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {β : ArchProd F₀ N × ArchProd F₀ N → W}
    (hβ_meas : StronglyMeasurable β) (hβ_coc : IsRepCocycle π β)
    (hβ_bdd : ∀ {Ω : Set (ArchProd F₀ N)}, IsCompact Ω → ∃ M : ℝ, 0 ≤ M ∧
      ∀ {g₁ g₂ : ArchProd F₀ N}, g₁ ∈ Ω → g₂ ∈ Ω → ‖β (g₁, g₂)‖ ≤ M) :
    ∃ Ψ : ArchProd F₀ N → W, StronglyMeasurable Ψ ∧
      ∀ g₁ g₂ : ArchProd F₀ N, β (g₁, g₂) = repCobdry π Ψ (g₁, g₂) := by
  obtain ⟨F, γ, hF_meas, hγ_cont, hγ_coc, hγ_one, hcohom⟩ :=
    smooth_rep_cocycle μ (inv_haar_arch hN μ) hunit hsc hβ_meas hβ_coc hβ_bdd
  obtain ⟨Φ, hΦ_cont, hΦ⟩ :=
    (arch_factor_vanish F₀ hR hC).secondVanish π hunit hsc γ hγ_cont hγ_coc hγ_one
  refine ⟨fun g ↦ F g + Φ g, hF_meas.add hΦ_cont.stronglyMeasurable, fun g₁ g₂ ↦ ?_⟩
  have hc := hcohom g₁ g₂
  have hγ_eq := hΦ g₁ g₂
  rw [repCobdry_apply] at hc hγ_eq ⊢
  rw [map_add]
  calc β (g₁, g₂)
      = (β (g₁, g₂) - γ (g₁, g₂)) + γ (g₁, g₂) := (sub_add_cancel _ _).symm
    _ = π g₁ (F g₂) + π g₁ (Φ g₂) - (F (g₁ * g₂) + Φ (g₁ * g₂)) + (F g₁ + Φ g₁) := by
        rw [hc, hγ_eq]
        abel

/-- **Eckmann–Shapiro Congruence `2`-Cocycle Trivialization (`12 ≤ N`)**: once `SL_N(ℝ)` and
`SL_N(ℂ)` satisfy `HasFactorVanish`, every normalized `2`-cocycle `α` on `congElem F₀ N` is an
inhomogeneous `2`-coboundary (`\label{thm:gs-bpc-arch}`). -/
theorem shapiro_rep_vanish
    (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    (hR : HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (hC : HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℂ))
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)] :
    IsCoboundary (congElem F₀ N) α := by
  let hN' : 5 ≤ N := le_trans (by norm_num : 5 ≤ 12) hN
  let _ : MeasurableSpace (ArchProd F₀ N) := borel (ArchProd F₀ N)
  have _ : BorelSpace (ArchProd F₀ N) := ⟨rfl⟩
  let μ : Measure (ArchProd F₀ N) := Measure.haar
  let C := congCover F₀ hN'
  let ν := μ.restrict C.fundDom
  have _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact haar_cong_fund hN μ C⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨Ψ, hΨ_meas, hΨ_cob⟩ :=
    arch_rep_vanish hN' μ hR hC (unitary_fundKoopman hN' μ C) (cont_fundKoopman hN μ C)
      (meas_shapiroCocycle hN μ C α)
      (shapiro_cocycle_eq hN μ C α)
      (fun hΩ ↦ bound_shapiroCocycle hN μ C α hΩ)
  exact coboundary_of_shapiro hN μ C α hΨ_meas hΨ_cob

/-! ### 4. Concrete Ground Realization -/

/-- Ground witness exercising `HasFactorVanish`, `unit_factor_vanish`, `prod_factor_vanish`, and
`pi_factor_vanish` (`\label{prop:gs-bpc-ground}`). -/
theorem ground_bochner_prod :
    HasFactorVanish Unit ∧
      HasFactorVanish (Unit × (Fin 2 → Unit)) :=
  ⟨unit_factor_vanish,
    prod_factor_vanish unit_factor_vanish (pi_factor_vanish fun _ ↦ unit_factor_vanish)⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
