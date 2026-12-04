module

public import PaperLib.Combinatorics.OrderPolytope.TwinnedChain

import PaperLib.AlgebraicGeometry.CalabiYau.FacetBound
import PaperLib.Order.UpperLower.Dilworth

/-!
# Polar Polytope, Reflexivity, and Tsuchiya's Facet Formula for Twinned Chain Polytopes

This module proves the polar description, Ohsugi–Hibi reflexivity, Tsuchiya's facet-count formula,
and low-dimensional benchmark/sharpness witnesses for twinned chain polytopes:

1. **Signed polar vertices and polar convex-hull description** (`Order.twinnedPolarVertex`,
   `Order.twinnedChainPolytopeL2`, `Order.oneSidedPolar_twinnedChainPolytopeL2`,
   `Order.extremePoints_oneSidedPolar_twinnedChainPolytopeL2`): using Dilworth's chain-partition
   theorem on weighted poset blow-ups, the one-sided upper polar of $\Gamma(P, Q)$ is the convex
   hull of the signed indicator vectors $v(A, B) = \mathbf{1}_A - \mathbf{1}_{e^{-1}(B)}$ over
   `Order.twinnedMaxChains e`, and these vectors are precisely its extreme points.
2. **Ohsugi–Hibi reflexivity and Tsuchiya's facet formula**
   (`Order.isReflexivePolytope_euclideanTwinnedChainPolytope`,
   `Order.card_facets_euclideanTwinnedChainPolytope`,
   `Order.faceCount_euclideanTwinnedChainPolytope_facets`): every Euclidean twinned chain polytope
   is a reflexive lattice polytope whose facet count for `1 ≤ d` equals
   `(Order.twinnedMaxChains (p.symm.trans q)).card`.
3. **Boundary sharpness and low-dimensional witnesses** (`Order.card_twinnedMaxChains_isEmpty`,
   `Order.card_facets_euclideanTwinnedChainPolytope_zero`,
   `Order.card_facets_euclideanTwinnedChainPolytope_fin_one`,
   `Order.card_facets_euclideanTwinnedChainPolytope_discreteTwo`,
   `Order.card_facets_euclideanTwinnedChainPolytope_discreteTwo_finTwo`): sharpness of `1 ≤ d` at
   `d = 0`, `[-1, 1]` at `d = 1`, the $6$-facet del Pezzo hexagon
   $\Gamma(\mathbf{I}_2, \mathbf{I}_2)$, and the non-centrally symmetric $5$-facet pentagon
   $\Gamma(\mathbf{I}_2, \mathbf{C}_2)$.

## Main declarations

- `Order.twinnedPolarVertex`, `Order.twinnedPolarVertex_apply`,
  `Order.twinnedChainPolytopeL2`, `Order.twinnedChainPolytopeL2_def`,
  `Order.oneSidedPolar_twinnedChainPolytopeL2`,
  `Order.extremePoints_oneSidedPolar_twinnedChainPolytopeL2`.
- `Order.isReflexivePolytope_euclideanTwinnedChainPolytope`,
  `Order.card_facets_euclideanTwinnedChainPolytope`,
  `Order.faceCount_euclideanTwinnedChainPolytope_facets`.
- `Order.card_twinnedMaxChains_isEmpty`,
  `Order.card_facets_euclideanTwinnedChainPolytope_zero`,
  `Order.card_facets_euclideanTwinnedChainPolytope_fin_one`,
  `Order.card_facets_euclideanTwinnedChainPolytope_discreteTwo`,
  `Order.card_facets_euclideanTwinnedChainPolytope_discreteTwo_finTwo`.
-/

@[expose] public section

open Set Finset Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Order

/-! ### 1. Polar polytope, Dilworth decomposition, reflexivity, and Tsuchiya's formula -/

section PolarAndReflexivity

/-- Signed vertex indicator `v(A, B) = 1_A - 1_{e⁻¹(B)} ∈ {-1, 0, 1}^P ⊂ EuclideanSpace ℝ P`. -/
noncomputable def twinnedPolarVertex {P Q : Type*} (e : P ≃ Q)
    (A : Finset P) (B : Finset Q) : EuclideanSpace ℝ P := by
  classical
  exact WithLp.toLp 2 fun p ↦ (if p ∈ A then (1 : ℝ) else 0) - if e p ∈ B then 1 else 0

@[simp, grind =]
theorem twinnedPolarVertex_apply {P Q : Type*} (e : P ≃ Q)
    (A : Finset P) (B : Finset Q) (p : P) :
    twinnedPolarVertex e A B p =
      (by classical exact (if p ∈ A then (1 : ℝ) else 0) - if e p ∈ B then 1 else 0) := rfl

private lemma twinnedPolarVertex_eq_one_iff {P Q : Type*} (e : P ≃ Q)
    {A : Finset P} {B : Finset Q} (hdisj : ∀ p : P, ¬ (p ∈ A ∧ e p ∈ B)) (p : P) :
    twinnedPolarVertex e A B p = 1 ↔ p ∈ A := by
  classical
  rw [twinnedPolarVertex_apply]
  by_cases hpA : p ∈ A <;> by_cases hpB : e p ∈ B
  · exact False.elim (hdisj p ⟨hpA, hpB⟩)
  · simp [hpA, hpB]
  · simp [hpA, hpB]; norm_num
  · simp [hpA, hpB]

private lemma twinnedPolarVertex_eq_neg_one_iff {P Q : Type*} (e : P ≃ Q)
    {A : Finset P} {B : Finset Q} (hdisj : ∀ p : P, ¬ (p ∈ A ∧ e p ∈ B)) (p : P) :
    twinnedPolarVertex e A B p = -1 ↔ e p ∈ B := by
  classical
  rw [twinnedPolarVertex_apply]
  by_cases hpA : p ∈ A <;> by_cases hpB : e p ∈ B
  · exact False.elim (hdisj p ⟨hpA, hpB⟩)
  · simp [hpA, hpB]; norm_num
  · simp [hpA, hpB]
  · simp [hpA, hpB]

/-- Euclidean `L²` realization of `Order.twinnedChainPolytope e` inside `EuclideanSpace ℝ P`. -/
noncomputable def twinnedChainPolytopeL2 {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃ Q) : Set (EuclideanSpace ℝ P) :=
  (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm '' twinnedChainPolytope e

/-- Definitional unfolding of `Order.twinnedChainPolytopeL2`. -/
theorem twinnedChainPolytopeL2_def {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃ Q) :
    twinnedChainPolytopeL2 e =
      (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm '' twinnedChainPolytope e := rfl

private lemma inner_charVec_twinnedPolarVertex {P Q : Type*} [PartialOrder P]
    [Fintype P] (e : P ≃ Q) {A : Finset P} {B : Finset Q}
    (hA : IsChain (· ≤ ·) (A : Set P)) (A' : Antichain P) :
    inner ℝ (WithLp.toLp 2 A'.charVec) (twinnedPolarVertex e A B) ≤ 1 := by
  classical
  rw [PiLp.inner_apply]
  have hle : ∑ p : P, A'.charVec p * twinnedPolarVertex e A B p ≤
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ A' ∧ p ∈ A), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hpA' : p ∈ A' <;> by_cases hpA : p ∈ A <;> by_cases hpB : e p ∈ B <;>
      simp [hpA', hpA, hpB]
  have hcard : (Finset.univ.filter (fun p : P ↦ p ∈ A' ∧ p ∈ A)).card ≤ 1 :=
    Finset.card_le_one.mpr fun p₁ h₁ p₂ h₂ ↦ by
      have hp₁ := (Finset.mem_filter.mp h₁).2; have hp₂ := (Finset.mem_filter.mp h₂).2
      by_contra hne
      exact (hA hp₁.2 hp₂.2 hne).elim (A'.isAntichain hp₁.1 hp₂.1 hne)
        (A'.isAntichain hp₂.1 hp₁.1 (Ne.symm hne))
  calc
    ∑ p : P, twinnedPolarVertex e A B p * A'.charVec p
        = ∑ p : P, A'.charVec p * twinnedPolarVertex e A B p :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    _ ≤ ∑ _ ∈ Finset.univ.filter (fun p : P ↦ p ∈ A' ∧ p ∈ A), (1 : ℝ) := hle
    _ = ((Finset.univ.filter (fun p : P ↦ p ∈ A' ∧ p ∈ A)).card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

private lemma inner_neg_charVec_twinnedPolarVertex {P Q : Type*} [PartialOrder Q]
    [Fintype P] (e : P ≃ Q) {A : Finset P} {B : Finset Q}
    (hB : IsChain (· ≤ ·) (B : Set Q)) (B' : Antichain Q) :
    inner ℝ (-WithLp.toLp 2 (fun p ↦ B'.charVec (e p))) (twinnedPolarVertex e A B) ≤ 1 := by
  classical
  rw [PiLp.inner_apply]
  have hle : ∑ p : P, (-B'.charVec (e p)) * twinnedPolarVertex e A B p ≤
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ e p ∈ B' ∧ e p ∈ B), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hpB' : e p ∈ B' <;> by_cases hpA : p ∈ A <;> by_cases hpB : e p ∈ B <;>
      simp [hpB', hpA, hpB]
  have hcard : (Finset.univ.filter (fun p : P ↦ e p ∈ B' ∧ e p ∈ B)).card ≤ 1 :=
    Finset.card_le_one.mpr fun p₁ h₁ p₂ h₂ ↦ by
      have hp₁ := (Finset.mem_filter.mp h₁).2; have hp₂ := (Finset.mem_filter.mp h₂).2
      by_contra hne
      have hne' := e.injective.ne hne
      exact (hB hp₁.2 hp₂.2 hne').elim (B'.isAntichain hp₁.1 hp₂.1 hne')
        (B'.isAntichain hp₂.1 hp₁.1 (Ne.symm hne'))
  calc
    ∑ p : P, twinnedPolarVertex e A B p * (-B'.charVec (e p))
        = ∑ p : P, (-B'.charVec (e p)) * twinnedPolarVertex e A B p :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    _ ≤ ∑ _ ∈ Finset.univ.filter (fun p : P ↦ e p ∈ B' ∧ e p ∈ B), (1 : ℝ) := hle
    _ = ((Finset.univ.filter (fun p : P ↦ e p ∈ B' ∧ e p ∈ B)).card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

private lemma twinnedPolarVertex_mem_oneSidedPolar {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Finite Q] (e : P ≃ Q) {A : Finset P} {B : Finset Q}
    (hA : IsChain (· ≤ ·) (A : Set P)) (hB : IsChain (· ≤ ·) (B : Set Q)) :
    twinnedPolarVertex e A B ∈ InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e) := by
  let L := (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm.toLinearMap
  have hconv_P : L '' chainPolytope P =
      convexHull ℝ (Set.range fun A' : Antichain P ↦ WithLp.toLp 2 A'.charVec) := by
    rw [chainPolytope_eq_convexHull, L.image_convexHull, ← Set.range_comp]
    rfl
  have hQ_hull : ((fun y p ↦ y (e p)) '' chainPolytope Q) =
      convexHull ℝ (Set.range fun B' : Antichain Q ↦ fun p ↦ B'.charVec (e p)) := by
    let R : (Q → ℝ) →ₗ[ℝ] (P → ℝ) :=
      { toFun := fun y p ↦ y (e p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change R '' chainPolytope Q = _
    rw [chainPolytope_eq_convexHull, R.image_convexHull, ← Set.range_comp]; rfl
  have hconv_Q : -(L '' ((fun y p ↦ y (e p)) '' chainPolytope Q)) =
      convexHull ℝ
        (Set.range fun B' : Antichain Q ↦ -WithLp.toLp 2 (fun p ↦ B'.charVec (e p))) := by
    let negL := (-LinearMap.id : EuclideanSpace ℝ P →ₗ[ℝ] EuclideanSpace ℝ P)
    have himg : ∀ U : Set (EuclideanSpace ℝ P), negL '' U = -U := fun U ↦ by ext; simp [negL]
    rw [hQ_hull, L.image_convexHull, ← himg, negL.image_convexHull, ← Set.range_comp,
      ← Set.range_comp]
    rfl
  rw [twinnedChainPolytopeL2_def, twinnedChainPolytope_def, Convex.twinnedPolytope_def]
  change twinnedPolarVertex e A B ∈ InnerProductSpace.oneSidedPolar
    (L '' convexHull ℝ (chainPolytope P ∪ -((fun y p ↦ y (e p)) '' chainPolytope Q)))
  rw [L.image_convexHull, InnerProductSpace.oneSidedPolar_convexHull, Set.image_union,
    InnerProductSpace.oneSidedPolar_union]
  refine ⟨?_, ?_⟩
  · rw [hconv_P, InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
    rintro _ ⟨A', rfl⟩
    exact inner_charVec_twinnedPolarVertex e hA A'
  · rw [Set.image_neg, hconv_Q, InnerProductSpace.oneSidedPolar_convexHull,
      InnerProductSpace.mem_oneSidedPolar]
    rintro _ ⟨B', rfl⟩
    exact inner_neg_charVec_twinnedPolarVertex e hB B'

private structure BlowupPt (P : Type*) (w : P → ℕ) where
  fst : P
  snd : Fin (w fst)
  deriving DecidableEq

private instance {P : Type*} {w : P → ℕ} [Finite P] : Finite (BlowupPt P w) :=
  Finite.of_injective (fun x ↦ (⟨x.fst, x.snd⟩ : (p : P) × Fin (w p))) fun a b h ↦ by
    cases a; cases b; cases h; rfl

private instance {P : Type*} {w : P → ℕ} [PartialOrder P] : PartialOrder (BlowupPt P w) where
  le x y := x = y ∨ x.fst < y.fst
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := hxy.elim (· ▸ hyz) fun h1 ↦
    hyz.elim (fun h ↦ h ▸ Or.inr h1) fun h2 ↦ Or.inr (h1.trans h2)
  le_antisymm _ _ hxy hyx := hxy.elim id fun h1 ↦
    hyx.elim Eq.symm fun h2 ↦ (lt_asymm h1 h2).elim

private lemma exists_chains_of_weight_bound {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P]
    {w : P → ℕ} {N : ℕ}
    (hbound : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → ∑ p ∈ A, w p ≤ N) :
    ∃ A_ch : Fin N → Finset P, (∀ j, IsChain (· ≤ ·) (A_ch j : Set P)) ∧
      ∀ p : P, ∑ j : Fin N, (if p ∈ A_ch j then (1 : ℕ) else 0) = w p := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have hwid : HasBoundedAntichainWidth (BlowupPt P w) N := by
    intro S hS
    let A : Finset P := S.image BlowupPt.fst
    have hA_anti : IsAntichain (· ≤ ·) (A : Set P) := by
      rintro p₁ hp₁ p₂ hp₂ hne hle
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      exact hS hx₁ hx₂ (fun e ↦ hne (congrArg BlowupPt.fst e))
        (Or.inr (lt_of_le_of_ne hle hne))
    let f : S → Σ p : A, Fin (w p.1) := fun ⟨x, hx⟩ ↦
      ⟨⟨x.fst, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)⟩, x.snd⟩
    have hf : Function.Injective f := fun ⟨⟨p₁, k₁⟩, _⟩ ⟨⟨p₂, k₂⟩, _⟩ h ↦ by
      have hp : p₁ = p₂ := congrArg (fun z ↦ z.1.1) h
      subst hp
      have hk : k₁ = k₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst hk; rfl
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_sigma] at hcard
    simp only [Fintype.card_fin] at hcard
    rw [Finset.univ_eq_attach, Finset.sum_attach A (fun p ↦ w p)] at hcard
    exact hcard.trans (hbound A hA_anti)
  obtain ⟨𝒞, h𝒞_card, h𝒞_part⟩ := exists_chain_partition_of_hasBoundedAntichainWidth hwid
  let e𝒞 : 𝒞 ↪ Fin N := ⟨fun C ↦ Fin.castLE h𝒞_card (𝒞.equivFin C),
    fun a b h ↦ 𝒞.equivFin.injective (Fin.castLE_injective h𝒞_card h)⟩
  let C_fin : Fin N → Finset (BlowupPt P w) := fun j ↦
    if h : ∃ C : 𝒞, e𝒞 C = j then h.choose.1 else ∅
  have hC_ch : ∀ j, IsChain (· ≤ ·) (C_fin j : Set (BlowupPt P w)) := fun j ↦ by
    dsimp [C_fin]; split_ifs with h
    · exact (h𝒞_part.1 h.choose h.choose.2).2
    · simp
  have hC_unique : ∀ x : BlowupPt P w, ∃! j : Fin N, x ∈ C_fin j := fun x ↦ by
    obtain ⟨C, hC𝒞, hxC⟩ := h𝒞_part.2.2 x
    refine ⟨e𝒞 ⟨C, hC𝒞⟩, ?_, fun j hj ↦ ?_⟩
    · have hex : ∃ C' : 𝒞, e𝒞 C' = e𝒞 ⟨C, hC𝒞⟩ := ⟨⟨C, hC𝒞⟩, rfl⟩
      have hch : ∀ h : ∃ C' : 𝒞, e𝒞 C' = e𝒞 ⟨C, hC𝒞⟩, h.choose = ⟨C, hC𝒞⟩ :=
        fun h ↦ e𝒞.injective h.choose_spec
      dsimp only [C_fin]
      rw [dite_eq_left_of_eq_true (eq_true hex), hch _]
      exact hxC
    · dsimp [C_fin] at hj; split_ifs at hj with h
      · have hx1 : x ∈ h.choose.1 := hj
        have hEq : h.choose.1 = C := by
          by_contra hne
          exact Finset.disjoint_left.mp (h𝒞_part.2.1 h.choose.2 hC𝒞 hne) hx1 hxC
        rw [← h.choose_spec]; congr 1; exact Subtype.ext hEq
      · exact False.elim (Finset.notMem_empty _ hj)
  refine ⟨fun j ↦ (C_fin j).image BlowupPt.fst, fun j ↦ ?_, fun p ↦ ?_⟩
  · rintro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
    rcases hC_ch j hx₁ hx₂ (fun e ↦ hne (congrArg BlowupPt.fst e)) with h | h
    · exact Or.inl (h.elim (fun e ↦ False.elim (hne (congrArg BlowupPt.fst e))) le_of_lt)
    · exact Or.inr (h.elim (fun e ↦ False.elim (hne (congrArg BlowupPt.fst e).symm)) le_of_lt)
  · have hbij : ∑ j : Fin N, (if p ∈ (C_fin j).image BlowupPt.fst then (1 : ℕ) else 0) =
        ∑ k : Fin (w p), 1 := by
      have huniq_k : ∀ k : Fin (w p), ∃! j : Fin N, p ∈ (C_fin j).image BlowupPt.fst ∧
          (⟨p, k⟩ : BlowupPt P w) ∈ C_fin j := fun k ↦ by
        obtain ⟨j, hj, hj_u⟩ := hC_unique ⟨p, k⟩
        exact ⟨j, ⟨Finset.mem_image_of_mem _ hj, hj⟩, fun j' ⟨_, hj'⟩ ↦ hj_u j' hj'⟩
      have hinj_j : ∀ j : Fin N, p ∈ (C_fin j).image BlowupPt.fst →
          ∃! k : Fin (w p), (⟨p, k⟩ : BlowupPt P w) ∈ C_fin j := fun j hj ↦ by
        obtain ⟨⟨p', k⟩, hmem, rfl⟩ := Finset.mem_image.mp hj
        refine ⟨k, hmem, fun k' hk' ↦ ?_⟩
        by_contra hne
        rcases hC_ch j hmem hk' (fun e ↦ hne (by cases e; rfl)) with h | h
        · exact h.elim (fun e ↦ hne (by cases e; rfl)) (fun hl ↦ lt_irrefl _ hl)
        · exact h.elim (fun e ↦ hne (by cases e; rfl)) (fun hl ↦ lt_irrefl _ hl)
      rw [← Finset.card_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, ← Fintype.card_fin (w p), ← Finset.card_univ]
      refine Finset.card_bij (fun j hj ↦ (hinj_j j (Finset.mem_filter.mp hj).2).choose)
        (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ hk ↦ ?_) (fun k _ ↦ ?_)
      · obtain ⟨_, _, hj_u⟩ := hC_unique ⟨p, (hinj_j j₁ (Finset.mem_filter.mp hj₁).2).choose⟩
        have h1 := (hinj_j j₁ (Finset.mem_filter.mp hj₁).2).choose_spec.1
        have h2 : (⟨p, (hinj_j j₁ (Finset.mem_filter.mp hj₁).2).choose⟩ : BlowupPt P w) ∈
            C_fin j₂ := hk ▸ (hinj_j j₂ (Finset.mem_filter.mp hj₂).2).choose_spec.1
        exact (hj_u j₁ h1).trans (hj_u j₂ h2).symm
      · obtain ⟨j, ⟨hjL, hj_mem⟩, _⟩ := huniq_k k
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL⟩, ?_⟩
        exact ((hinj_j j hjL).choose_spec.2 k hj_mem).symm
    simpa using hbij

private lemma twinnedPolarVertex_mem_convexHull_maxChains {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] [Fintype P] [Finite Q] (e : P ≃ Q) :
    ∀ (k : ℕ) (A : Finset P) (B : Finset Q),
      Fintype.card P - (A.card + B.card) = k →
      IsChain (· ≤ ·) (A : Set P) → IsChain (· ≤ ·) (B : Set Q) →
      (∀ p : P, ¬ (p ∈ A ∧ e p ∈ B)) →
      twinnedPolarVertex e A B ∈ convexHull ℝ
        ((fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M)) ''
          (twinnedMaxChains e : Set (Finset (P ⊕ Q)))) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A B hk hA hB hdisj
    let M : Finset (P ⊕ Q) := A.image Sum.inl ∪ B.image Sum.inr
    have hML : twinnedLeft M = A := by ext p; simp [M, mem_twinnedLeft]
    have hMR : twinnedRight M = B := by ext q; simp [M, mem_twinnedRight]
    by_cases hM_max : M ∈ twinnedMaxChains e
    · exact subset_convexHull ℝ _ ⟨M, hM_max, by dsimp only; rw [hML, hMR]⟩
    · rw [mem_twinnedMaxChains_iff, hML, hMR] at hM_max
      have hfree : ∃ p : P, p ∉ A ∧ e p ∉ B ∧
          IsChain (· ≤ ·) (insert p (A : Set P)) ∧
          IsChain (· ≤ ·) (insert (e p) (B : Set Q)) := by
        by_contra hno; push Not at hno
        exact hM_max ⟨hA, hB, hdisj, fun p hpA hpB hch ↦ hno p hpA hpB hch.1 hch.2⟩
      obtain ⟨p, hpA, hpB, hAp, hBp⟩ := hfree
      have hcard_lt : A.card + B.card < Fintype.card P := by
        have hdisj_sub : Disjoint A (B.image e.symm) := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
          obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hxB
          exact hdisj (e.symm q) ⟨hxA, by simpa using hqB⟩
        have hnot : p ∉ A ∪ B.image e.symm := fun h ↦ by
          rcases Finset.mem_union.mp h with h | h
          · exact hpA h
          · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp h
            exact hpB (by rw [← hqe, e.apply_symm_apply]; exact hq)
        have hle := Finset.card_le_univ (insert p (A ∪ B.image e.symm))
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_union_of_disjoint hdisj_sub,
          Finset.card_image_of_injective _ e.symm.injective] at hle
        omega
      have hk1 : Fintype.card P - ((insert p A).card + B.card) < k := by
        rw [Finset.card_insert_of_notMem hpA]; omega
      have hk2 : Fintype.card P - (A.card + (insert (e p) B).card) < k := by
        rw [Finset.card_insert_of_notMem hpB]; omega
      have hv1 := ih _ hk1 (insert p A) B rfl (by simpa using hAp) hB fun r ⟨hrA, hrB⟩ ↦ by
        rcases Finset.mem_insert.mp hrA with rfl | hrA'
        · exact hpB hrB
        · exact hdisj r ⟨hrA', hrB⟩
      have hv2 := ih _ hk2 A (insert (e p) B) rfl hA (by simpa using hBp) fun r ⟨hrA, hrB⟩ ↦ by
        rcases Finset.mem_insert.mp hrB with hre | hrB'
        · exact hpA (e.injective hre.symm ▸ hrA)
        · exact hdisj r ⟨hrA, hrB'⟩
      have hmid : (1 / 2 : ℝ) • twinnedPolarVertex e (insert p A) B +
          (1 / 2 : ℝ) • twinnedPolarVertex e A (insert (e p) B) = twinnedPolarVertex e A B := by
        apply WithLp.ofLp_injective 2; ext r
        by_cases hrp : r = p
        · subst hrp; simp [hpA, hpB]
        · simp [hrp, e.injective.ne hrp]; ring
      rw [← hmid]
      exact (convex_convexHull ℝ _) hv1 hv2 (by norm_num) (by norm_num) (by norm_num)

private lemma smul_mem_interior_of_zero_mem_int {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hconv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {y : E} (hy : y ∈ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : t • y ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨(1 - t) * r, mul_pos (sub_pos.mpr ht1) hr, fun z hz ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hz; have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hw : (1 - t)⁻¹ • (z - t • y) ∈ K := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    calc (1 - t)⁻¹ * ‖z - t • y‖ < (1 - t)⁻¹ * ((1 - t) * r) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr h1t)
      _ = r := by field_simp [h1t.ne']
  exact (by rw [smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, sub_add_cancel] :
    (1 - t) • ((1 - t)⁻¹ • (z - t • y)) + t • y = z) ▸
      hconv hw hy h1t.le ht0.le (sub_add_cancel 1 t)

private lemma oneSidedPolar_rat_mem_convexHull {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Finite Q] (e : P ≃ Q) (q : P → ℚ)
    (hq : WithLp.toLp 2 (fun p ↦ (q p : ℝ)) ∈
      InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e)) :
    WithLp.toLp 2 (fun p ↦ (q p : ℝ)) ∈ convexHull ℝ
      ((fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M)) ''
        (twinnedMaxChains e : Set (Finset (P ⊕ Q)))) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let N : ℕ := ∏ p : P, (q p).den
  have hN_pos : 0 < N := Finset.prod_pos fun p _ ↦ Nat.pos_of_ne_zero (q p).den_nz
  let z : P → ℤ := fun p ↦ ((N : ℚ) * q p).num
  have hz_eq : ∀ p : P, ((z p : ℤ) : ℝ) = (N : ℝ) * (q p : ℝ) := fun p ↦ by
    have hdiv : ((q p).den : ℕ) ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    rcases hdiv with ⟨k, hk⟩
    have hmul : (N : ℚ) * q p = (((k : ℤ) * (q p).num : ℤ) : ℚ) := by
      rw [hk, Nat.cast_mul, mul_comm ((q p).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
        Int.cast_mul, Int.cast_natCast]
    have hz_val : z p = (k : ℤ) * (q p).num := by
      dsimp only [z]; rw [hmul]; exact Rat.num_intCast _
    have hq_eq : (z p : ℚ) = (N : ℚ) * q p := by rw [hz_val, hmul]
    exact_mod_cast hq_eq
  let wP : P → ℕ := fun p ↦ (z p).toNat
  let wQ : Q → ℕ := fun r ↦ (-z (e.symm r)).toNat
  have hwP_bound : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → ∑ p ∈ A, wP p ≤ N := by
    intro A hA
    let Apos : Finset P := A.filter fun p ↦ 0 < z p
    have hApos_anti : IsAntichain (· ≤ ·) (Apos : Set P) :=
      hA.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    let AA : Antichain P := ⟨Apos, hApos_anti⟩
    have hmem : WithLp.toLp 2 AA.charVec ∈ twinnedChainPolytopeL2 e :=
      ⟨AA.charVec, Convex.subset_twinnedPolytope_left _ _ AA.charVec_mem_chainPolytope, rfl⟩
    have hle1 : ∑ p : P, (q p : ℝ) * AA.charVec p ≤ 1 := by
      have h := (InnerProductSpace.mem_oneSidedPolar.mp hq) _ hmem
      rw [PiLp.inner_apply] at h
      simpa [RCLike.inner_apply, conj_trivial] using h
    have hsum_eq : ∑ p ∈ A, (wP p : ℝ) = (N : ℝ) * ∑ p : P, (q p : ℝ) * AA.charVec p := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hpA ↦ by
        have hnz : p ∉ AA := fun h ↦ hpA (Finset.mem_filter.mp h).1
        simp [AA.charVec_apply_of_notMem hnz]]
      refine Finset.sum_congr rfl fun p hpA ↦ ?_
      by_cases hpz : 0 < z p
      · have hzp : p ∈ AA := Finset.mem_filter.mpr ⟨hpA, hpz⟩
        rw [AA.charVec_apply_of_mem hzp, mul_one, ← hz_eq p]
        dsimp only [wP]; exact_mod_cast Int.toNat_of_nonneg hpz.le
      · have hzp : p ∉ AA := fun h ↦ hpz (Finset.mem_filter.mp h).2
        rw [AA.charVec_apply_of_notMem hzp, mul_zero, mul_zero]
        simp [wP, Int.toNat_of_nonpos (not_lt.mp hpz)]
    have : (∑ p ∈ A, wP p : ℝ) ≤ (N : ℝ) := by
      rw [hsum_eq]; nlinarith [show (0 : ℝ) ≤ N from by exact_mod_cast hN_pos.le]
    exact_mod_cast this
  have hwQ_bound : ∀ B : Finset Q, IsAntichain (· ≤ ·) (B : Set Q) → ∑ r ∈ B, wQ r ≤ N := by
    intro B hB
    let Bpos : Finset Q := B.filter fun r ↦ 0 < -z (e.symm r)
    have hBpos_anti : IsAntichain (· ≤ ·) (Bpos : Set Q) :=
      hB.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    let BB : Antichain Q := ⟨Bpos, hBpos_anti⟩
    have hmem : -WithLp.toLp 2 (fun p ↦ BB.charVec (e p)) ∈ twinnedChainPolytopeL2 e := by
      refine ⟨-(fun p ↦ BB.charVec (e p)), Convex.neg_subset_twinnedPolytope_right _ _ ?_, ?_⟩
      · rw [Set.mem_neg]; exact ⟨BB.charVec, BB.charVec_mem_chainPolytope, by ext r; simp⟩
      · apply WithLp.ofLp_injective 2; rfl
    have hle1 : ∑ p : P, (q p : ℝ) * (-WithLp.toLp 2 (fun p ↦ BB.charVec (e p))) p ≤ 1 := by
      have h := (InnerProductSpace.mem_oneSidedPolar.mp hq) _ hmem
      rw [PiLp.inner_apply] at h
      simpa [RCLike.inner_apply, conj_trivial] using h
    have hsum_eq : ∑ r ∈ B, (wQ r : ℝ) =
        (N : ℝ) * ∑ p : P, (q p : ℝ) * (-WithLp.toLp 2 (fun p ↦ BB.charVec (e p))) p := by
      rw [Finset.mul_sum, ← Equiv.sum_comp e.symm]
      rw [← Finset.sum_subset (Finset.subset_univ B) fun r _ hrB ↦ by
        have hnb : r ∉ BB := fun h ↦ hrB (Finset.mem_filter.mp h).1
        simp [PiLp.neg_apply, e.apply_symm_apply, BB.charVec_apply_of_notMem hnb]]
      refine Finset.sum_congr rfl fun r hrB ↦ ?_
      by_cases hpz : 0 < -z (e.symm r)
      · have hbp : r ∈ BB := Finset.mem_filter.mpr ⟨hrB, hpz⟩
        simp only [PiLp.neg_apply, e.apply_symm_apply, BB.charVec_apply_of_mem hbp]
        rw [mul_neg, mul_one, mul_neg, ← hz_eq (e.symm r), ← Int.cast_neg]
        dsimp only [wQ]; exact_mod_cast Int.toNat_of_nonneg hpz.le
      · have hbp : r ∉ BB := fun h ↦ hpz (Finset.mem_filter.mp h).2
        simp only [PiLp.neg_apply, e.apply_symm_apply,
          BB.charVec_apply_of_notMem hbp, neg_zero, mul_zero]
        simp [wQ, Int.toNat_of_nonpos (not_lt.mp hpz)]
    have : (∑ r ∈ B, wQ r : ℝ) ≤ (N : ℝ) := by
      rw [hsum_eq]; nlinarith [show (0 : ℝ) ≤ N from by exact_mod_cast hN_pos.le]
    exact_mod_cast this
  obtain ⟨A_ch, hA_ch, hA_sum⟩ := exists_chains_of_weight_bound hwP_bound
  obtain ⟨B_ch, hB_ch, hB_sum⟩ := exists_chains_of_weight_bound hwQ_bound
  let A_pos : Fin N → Finset P := fun j ↦ (A_ch j).filter fun p ↦ 0 < wP p
  let B_pos : Fin N → Finset Q := fun j ↦ (B_ch j).filter fun r ↦ 0 < wQ r
  have hdisj : ∀ j : Fin N, ∀ p : P, ¬ (p ∈ A_pos j ∧ e p ∈ B_pos j) := fun j p ⟨hpA, hpB⟩ ↦ by
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    simp only [wP, wQ, e.symm_apply_apply] at h1 h2; omega
  have hsum_q : (∑ j : Fin N, ((N : ℝ)⁻¹) • twinnedPolarVertex e (A_pos j) (B_pos j)) =
      WithLp.toLp 2 (fun p ↦ (q p : ℝ)) := by
    ext p
    have hcoord_sum : (∑ j : Fin N, ((N : ℝ)⁻¹) • twinnedPolarVertex e (A_pos j) (B_pos j)) p =
        (N : ℝ)⁻¹ * ∑ j : Fin N,
          ((if p ∈ A_pos j then (1 : ℝ) else 0) - if e p ∈ B_pos j then 1 else 0) := by
      have hmap : ∀ S : Fin N → EuclideanSpace ℝ P,
          (∑ j : Fin N, S j) p = ∑ j : Fin N, (S j) p := fun S ↦ by
        change (WithLp.ofLp (∑ j : Fin N, S j)) p = _
        have hlin : (WithLp.linearEquiv 2 ℝ (P → ℝ)) (∑ j : Fin N, S j) =
            ∑ j : Fin N, (WithLp.linearEquiv 2 ℝ (P → ℝ)) (S j) := map_sum _ _ _
        rw [show WithLp.ofLp (∑ j : Fin N, S j) =
          (WithLp.linearEquiv 2 ℝ (P → ℝ)) (∑ j : Fin N, S j) from rfl, hlin, Finset.sum_apply]
        rfl
      rw [hmap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, twinnedPolarVertex_apply]
    rw [hcoord_sum, Finset.sum_sub_distrib]
    have hs1 : ∑ j : Fin N, (if p ∈ A_pos j then (1 : ℝ) else 0) = (wP p : ℝ) := by
      have : ∑ j : Fin N, (if p ∈ A_pos j then (1 : ℕ) else 0) = wP p := by
        by_cases hw : 0 < wP p
        · simpa [A_pos, hw] using hA_sum p
        · simp [A_pos, hw]; omega
      exact_mod_cast this
    have hs2 : ∑ j : Fin N, (if e p ∈ B_pos j then (1 : ℝ) else 0) = (wQ (e p) : ℝ) := by
      have : ∑ j : Fin N, (if e p ∈ B_pos j then (1 : ℕ) else 0) = wQ (e p) := by
        by_cases hw : 0 < wQ (e p)
        · simpa [B_pos, hw] using hB_sum (e p)
        · simp [B_pos, hw]; omega
      exact_mod_cast this
    rw [hs1, hs2]
    have hzp_int : ((wP p : ℤ) - (wQ (e p) : ℤ)) = z p := by
      dsimp [wP, wQ]; rw [e.symm_apply_apply]
      rcases le_or_gt 0 (z p) with hpz | hpz
      · rw [Int.toNat_of_nonneg hpz, Int.toNat_of_nonpos (neg_nonpos.mpr hpz)]; ring
      · rw [Int.toNat_of_nonpos hpz.le, Int.toNat_of_nonneg (neg_nonneg.mpr hpz.le)]; ring
    have hzp : (wP p : ℝ) - (wQ (e p) : ℝ) = (z p : ℝ) := by exact_mod_cast hzp_int
    rw [hzp, hz_eq p, inv_mul_cancel_left₀ (by exact_mod_cast hN_pos.ne')]
  rw [← hsum_q]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast hN_pos.ne')]) fun j _ ↦ ?_
  exact twinnedPolarVertex_mem_convexHull_maxChains e _ (A_pos j) (B_pos j) rfl
    ((hA_ch j).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    ((hB_ch j).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    (hdisj j)

private lemma exists_rat_approx_dist_lt {P : Type*} [Fintype P] (z : EuclideanSpace ℝ P)
    {r : ℝ} (hr : 0 < r) :
    ∃ q : P → ℚ, dist z (WithLp.toLp 2 fun p ↦ (q p : ℝ)) < r := by
  obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt (show (0 : ℝ) < r / (Fintype.card P + 1) by positivity)
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  let q : P → ℚ := fun p ↦ (Int.floor (z p * M) : ℚ) / (M : ℚ)
  let w : EuclideanSpace ℝ P := WithLp.toLp 2 fun p ↦ (q p : ℝ)
  have hcoord : ∀ p : P, |w p - z p| ≤ 1 / (M : ℝ) := fun p ↦ by
    have hfl := Int.floor_le (z p * M)
    have hlt := Int.lt_floor_add_one (z p * M)
    have hqw : w p = (Int.floor (z p * M) : ℝ) / M := by simp [w, q]
    have h1 : z p - 1 / (M : ℝ) = (z p * M - 1) / M := by field_simp [hM_pos.ne']
    have h2 : (z p * M) / M = z p := by field_simp [hM_pos.ne']
    have hinv : (0 : ℝ) ≤ 1 / M := div_nonneg zero_le_one hM_pos.le
    rw [hqw, abs_le]; constructor
    · have : (z p * M - 1) / M < (Int.floor (z p * M) : ℝ) / M :=
        div_lt_div_of_pos_right (by linarith) hM_pos
      linarith
    · have : (Int.floor (z p * M) : ℝ) / M ≤ (z p * M) / M :=
        div_le_div_of_nonneg_right hfl hM_pos.le
      linarith
  refine ⟨q, ?_⟩
  change dist z w < r
  rw [dist_comm, dist_eq_norm]
  have hsq : ‖w - z‖ ^ 2 ≤ ((Fintype.card P : ℝ) / M) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord_sq : ∀ p : P, (w - z) p ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := fun p ↦ by
      have hc := abs_le.mp (hcoord p)
      rw [PiLp.sub_apply]
      exact sq_le_sq' hc.1 hc.2
    have hcard_sq : (Fintype.card P : ℝ) ≤ (Fintype.card P : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos (Fintype.card P) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ Fintype.card P := by exact_mod_cast hpos
        nlinarith
    calc
      ∑ p : P, (w - z) p ^ 2 ≤ ∑ _p : P, (1 / (M : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ hcoord_sq p
      _ = (Fintype.card P : ℝ) * (1 / (M : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card P : ℝ) ^ 2 * (1 / (M : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg _)
      _ = ((Fintype.card P : ℝ) / M) ^ 2 := by ring
  have hlt_r : (Fintype.card P : ℝ) / M < r := by
    have hm' : (1 : ℝ) / (M : ℝ) < r / (Fintype.card P + 1 : ℝ) := by
      simpa [M, Nat.cast_add, Nat.cast_one] using hm_lt
    have hpos_den : (0 : ℝ) < r / (Fintype.card P + 1 : ℝ) := by positivity
    calc
      (Fintype.card P : ℝ) / M = (Fintype.card P : ℝ) * (1 / (M : ℝ)) :=
        div_eq_mul_one_div _ _
      _ ≤ (Fintype.card P : ℝ) * (r / (Fintype.card P + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hm'.le (Nat.cast_nonneg _)
      _ < (Fintype.card P + 1 : ℝ) * (r / (Fintype.card P + 1 : ℝ)) :=
        mul_lt_mul_of_pos_right (by linarith) hpos_den
      _ = r := by field_simp
  have hle : ‖w - z‖ ≤ (Fintype.card P : ℝ) / M := by
    have hnonneg : (0 : ℝ) ≤ (Fintype.card P : ℝ) / M := by positivity
    nlinarith [norm_nonneg (w - z)]
  exact lt_of_le_of_lt hle hlt_r

/-- Exact convex-hull description of the one-sided upper polar of `twinnedChainPolytopeL2 e`. -/
theorem oneSidedPolar_twinnedChainPolytopeL2 {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Finite Q] (e : P ≃ Q) :
    InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e) = convexHull ℝ
      ((fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M)) ''
        (twinnedMaxChains e : Set (Finset (P ⊕ Q)))) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let H : Set (EuclideanSpace ℝ P) := convexHull ℝ
    ((fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M)) ''
      (twinnedMaxChains e : Set (Finset (P ⊕ Q))))
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (convexHull_min ?_
    (InnerProductSpace.convex_oneSidedPolar _))
  · have hH_closed : IsClosed H :=
      ((twinnedMaxChains e).finite_toSet.image _).isCompact_convexHull ℝ |>.isClosed
    have hbnd_euc : Bornology.IsBounded (twinnedChainPolytopeL2 e) := by
      have hc : IsCompact (twinnedChainPolytope e) :=
        (isPolytope_twinnedChainPolytope e).isCompact
      let eL := (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm.toContinuousLinearEquiv
      exact (hc.image eL.continuous).isBounded
    have h0_int : (0 : EuclideanSpace ℝ P) ∈
        interior (InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e)) := by
      obtain ⟨R, hR_pos, hR_sub⟩ := hbnd_euc.exists_pos_norm_le
      have hball : Metric.closedBall (0 : EuclideanSpace ℝ P) R⁻¹ ⊆
          InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e) := by
        rw [← InnerProductSpace.oneSidedPolar_closedBall hR_pos]
        exact InnerProductSpace.oneSidedPolar_antitone fun x hx ↦
          Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR_sub x hx)
      exact interior_mono hball
        (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hR_pos)))
    have hint_in_H :
        ∀ z ∈ interior (InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e)), z ∈ H := by
      intro z hz
      rw [← hH_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
      obtain ⟨q, hdist⟩ := exists_rat_approx_dist_lt z (lt_min (half_pos hε) (half_pos hδ))
      let w : EuclideanSpace ℝ P := WithLp.toLp 2 fun p ↦ (q p : ℝ)
      have hw_ball : w ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, dist_comm]
        exact (hdist.trans_le (min_le_right _ _)).trans (half_lt_self hδ)
      have hw_K : w ∈ InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e) :=
        hball hw_ball
      exact ⟨w, oneSidedPolar_rat_mem_convexHull e q hw_K,
        (hdist.trans_le (min_le_left _ _)).trans (half_lt_self hε)⟩
    have ht_lim : Tendsto (fun t : ℝ ↦ t • y) (𝓝[<] (1 : ℝ)) (𝓝 y) := by
      have hcont : Continuous (fun t : ℝ ↦ t • y) := continuous_id.smul continuous_const
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    refine hH_closed.mem_of_tendsto ht_lim ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin]
      with t ht
    exact hint_in_H _ (smul_mem_interior_of_zero_mem_int
      (InnerProductSpace.convex_oneSidedPolar _) h0_int hy ht.1 ht.2)
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨hcP, hcQ, _, _⟩ := (mem_twinnedMaxChains_iff e).mp hM
    exact twinnedPolarVertex_mem_oneSidedPolar e hcP hcQ

/-- Extreme-point characterization and injectivity for
`oneSidedPolar (twinnedChainPolytopeL2 e)`. -/
theorem extremePoints_oneSidedPolar_twinnedChainPolytopeL2 {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] [Fintype P] [Finite Q] (e : P ≃ Q) :
    (InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e)).extremePoints ℝ =
      ((fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M)) ''
        (twinnedMaxChains e : Set (Finset (P ⊕ Q)))) ∧
    Set.InjOn (fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M))
      (twinnedMaxChains e : Set (Finset (P ⊕ Q))) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rw [oneSidedPolar_twinnedChainPolytopeL2 e]; exact extremePoints_convexHull_subset
  · rintro _ ⟨M, hM, rfl⟩
    have hM_spec := (mem_twinnedMaxChains_iff e).mp hM
    refine ⟨twinnedPolarVertex_mem_oneSidedPolar e hM_spec.1 hM_spec.2.1,
      fun y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hbd : ∀ w ∈ InnerProductSpace.oneSidedPolar (twinnedChainPolytopeL2 e), ∀ p : P,
        -1 ≤ w p ∧ w p ≤ 1 := fun w hw p ↦ by
      let Ap : Antichain P := Antichain.singleton p
      let Bq : Antichain Q := Antichain.singleton (e p)
      have hp_mem : WithLp.toLp 2 Ap.charVec ∈ twinnedChainPolytopeL2 e :=
        ⟨Ap.charVec, Convex.subset_twinnedPolytope_left _ _ Ap.charVec_mem_chainPolytope, rfl⟩
      have hq_mem : -WithLp.toLp 2 (fun r ↦ Bq.charVec (e r)) ∈ twinnedChainPolytopeL2 e :=
        ⟨-(fun r ↦ Bq.charVec (e r)), Convex.neg_subset_twinnedPolytope_right _ _
          (Set.mem_neg.mpr ⟨Bq.charVec, Bq.charVec_mem_chainPolytope, by ext r; simp⟩),
          by apply WithLp.ofLp_injective 2; rfl⟩
      have h1 := (InnerProductSpace.mem_oneSidedPolar.mp hw) _ hp_mem
      have h2 := (InnerProductSpace.mem_oneSidedPolar.mp hw) _ hq_mem
      rw [PiLp.inner_apply, Finset.sum_eq_single p (fun r _ hrp ↦ by simp [Ap, hrp]) (by simp)]
        at h1
      rw [PiLp.inner_apply, Finset.sum_eq_single p
        (fun r _ hrp ↦ by simp [Bq, e.injective.ne hrp]) (by simp)] at h2
      simp only [Ap, Antichain.charVec_apply_of_mem (Antichain.mem_singleton_iff.mpr rfl),
        RCLike.inner_apply, conj_trivial, mul_one] at h1
      simp only [PiLp.neg_apply,
        Bq.charVec_apply_of_mem (Antichain.mem_singleton_iff.mpr rfl),
        RCLike.inner_apply, conj_trivial] at h2
      exact ⟨by linarith, by linarith⟩
    have hy_coord : ∀ p : P, y p = twinnedPolarVertex e (twinnedLeft M) (twinnedRight M) p := by
      intro p
      have hcomb_p : a * y p + b * z p =
          twinnedPolarVertex e (twinnedLeft M) (twinnedRight M) p := by
        simpa using congrArg (fun w : EuclideanSpace ℝ P ↦ w p) hcomb
      have hyb := hbd y hy p; have hzb := hbd z hz p
      by_cases hpA : p ∈ twinnedLeft M
      · have hpB : e p ∉ twinnedRight M := fun h ↦ hM_spec.2.2.1 p ⟨hpA, h⟩
        simp only [twinnedPolarVertex_apply, hpA, ↓reduceIte, hpB, sub_zero] at hcomb_p ⊢
        nlinarith
      · by_cases hpB : e p ∈ twinnedRight M
        · simp only [twinnedPolarVertex_apply, hpA, ↓reduceIte, hpB, zero_sub] at hcomb_p ⊢
          nlinarith
        · simp only [twinnedPolarVertex_apply, hpA, ↓reduceIte, hpB, sub_self] at hcomb_p ⊢
          have hnot := hM_spec.2.2.2 p hpA hpB
          by_cases hcP : IsChain (· ≤ ·) (insert p (twinnedLeft M : Set P))
          · have hnotQ : ¬ IsChain (· ≤ ·) (insert (e p) (twinnedRight M : Set Q)) :=
              fun hcQ ↦ hnot ⟨hcP, hcQ⟩
            have hex_q : ∃ q' ∈ twinnedRight M, ¬ (e p ≤ q' ∨ q' ≤ e p) := by
              by_contra hno; push Not at hno
              refine hnotQ fun u hu v hv huv ↦ ?_
              rcases hu with rfl | hu <;> rcases hv with rfl | hv
              · exact (huv rfl).elim
              · exact hno v hv
              · exact (hno u hu).symm
              · exact hM_spec.2.1 hu hv huv
            obtain ⟨q', hq', hinc⟩ := hex_q
            let B' : Antichain Q := ⟨{e p, q'}, fun u hu v hv huv ↦ by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact (huv rfl).elim
              · exact fun h ↦ hinc (Or.inl h)
              · exact fun h ↦ hinc (Or.inr h)
              · exact (huv rfl).elim⟩
            have hq_mem :
                -WithLp.toLp 2 (fun r ↦ B'.charVec (e r)) ∈ twinnedChainPolytopeL2 e :=
              ⟨-(fun r ↦ B'.charVec (e r)), Convex.neg_subset_twinnedPolytope_right _ _
                (Set.mem_neg.mpr ⟨B'.charVec, B'.charVec_mem_chainPolytope, by ext r; simp⟩),
                by apply WithLp.ofLp_injective 2; rfl⟩
            have hne_pq : p ≠ e.symm q' := fun heq ↦ hpB (heq ▸ by simpa using hq')
            have hy_sum := (InnerProductSpace.mem_oneSidedPolar.mp hy) _ hq_mem
            have hz_sum := (InnerProductSpace.mem_oneSidedPolar.mp hz) _ hq_mem
            have hsum_val : ∀ w : EuclideanSpace ℝ P,
                inner ℝ (-WithLp.toLp 2 (fun r ↦ B'.charVec (e r))) w =
                  -w p - w (e.symm q') := fun w ↦ by
              rw [PiLp.inner_apply]
              have hS : ∀ r : P, r ≠ p → r ≠ e.symm q' →
                  w r * (-WithLp.toLp 2 (fun s ↦ B'.charVec (e s))) r = 0 := fun r hr1 hr2 ↦ by
                have hnotB : e r ∉ B' := by
                  change e r ∉ ({e p, q'} : Set Q)
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  exact ⟨e.injective.ne hr1,
                    fun h ↦ hr2 (e.injective (by rw [e.apply_symm_apply, h]))⟩
                simp [B'.charVec_apply_of_notMem hnotB]
              have hpB' : e p ∈ B' := Set.mem_insert _ _
              have hqB' : q' ∈ B' := Set.mem_insert_of_mem _ rfl
              rw [Finset.sum_eq_add p (e.symm q') hne_pq (fun r _ hne ↦ by
                simpa [PiLp.inner_apply, real_inner_eq_re_inner, mul_comm] using hS r hne.1 hne.2)
                (by simp) (by simp)]
              simp only [RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
                e.apply_symm_apply, B'.charVec_apply_of_mem hpB', B'.charVec_apply_of_mem hqB']
              ring
            rw [hsum_val] at hy_sum hz_sum
            have hcomb_q : a * y (e.symm q') + b * z (e.symm q') = -1 := by
              have h := congrArg (fun w : EuclideanSpace ℝ P ↦ w (e.symm q')) hcomb
              have hnq' : e.symm q' ∉ twinnedLeft M := fun ha' ↦
                hM_spec.2.2.1 (e.symm q') ⟨ha', by simpa using hq'⟩
              simpa [twinnedPolarVertex_apply, hnq', hq'] using h
            have hyqb := hbd y hy (e.symm q'); have hzqb := hbd z hz (e.symm q')
            have hyq1 : y (e.symm q') = -1 := by nlinarith
            have hzq1 : z (e.symm q') = -1 := by nlinarith
            nlinarith
          · have hex_p : ∃ p' ∈ twinnedLeft M, ¬ (p ≤ p' ∨ p' ≤ p) := by
              by_contra hno; push Not at hno
              refine hcP fun u hu v hv huv ↦ ?_
              rcases hu with rfl | hu <;> rcases hv with rfl | hv
              · exact (huv rfl).elim
              · exact hno v hv
              · exact (hno u hu).symm
              · exact hM_spec.1 hu hv huv
            obtain ⟨p', hp', hinc⟩ := hex_p
            let A' : Antichain P := ⟨{p, p'}, fun u hu v hv huv ↦ by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact (huv rfl).elim
              · exact fun h ↦ hinc (Or.inl h)
              · exact fun h ↦ hinc (Or.inr h)
              · exact (huv rfl).elim⟩
            have hp_mem : WithLp.toLp 2 A'.charVec ∈ twinnedChainPolytopeL2 e :=
              ⟨A'.charVec, Convex.subset_twinnedPolytope_left _ _ A'.charVec_mem_chainPolytope, rfl⟩
            have hne_pp : p ≠ p' := fun heq ↦ hpA (heq ▸ hp')
            have hy_sum := (InnerProductSpace.mem_oneSidedPolar.mp hy) _ hp_mem
            have hz_sum := (InnerProductSpace.mem_oneSidedPolar.mp hz) _ hp_mem
            have hsum_val : ∀ w : EuclideanSpace ℝ P,
                inner ℝ (WithLp.toLp 2 A'.charVec) w = w p + w p' := fun w ↦ by
              rw [PiLp.inner_apply]
              have hpA' : p ∈ A' := Set.mem_insert _ _
              have hp'A' : p' ∈ A' := Set.mem_insert_of_mem _ rfl
              rw [Finset.sum_eq_add p p' hne_pp (fun r _ hne ↦ by
                have hnotA : r ∉ A' := by
                  change r ∉ ({p, p'} : Set P)
                  simp [hne.1, hne.2]
                simp [A'.charVec_apply_of_notMem hnotA]) (by simp) (by simp)]
              simp [A'.charVec_apply_of_mem hpA', A'.charVec_apply_of_mem hp'A']
            rw [hsum_val] at hy_sum hz_sum
            have hcomb_p' : a * y p' + b * z p' = 1 := by
              have h := congrArg (fun w : EuclideanSpace ℝ P ↦ w p') hcomb
              have hp'B : e p' ∉ twinnedRight M := fun hb' ↦ hM_spec.2.2.1 p' ⟨hp', hb'⟩
              simpa [twinnedPolarVertex_apply, hp', hp'B] using h
            have hypb := hbd y hy p'; have hzpb := hbd z hz p'
            have hyp1 : y p' = 1 := by nlinarith
            have hzp1 : z p' = 1 := by nlinarith
            nlinarith
    apply WithLp.ofLp_injective 2; funext p; exact hy_coord p
  · intro M₁ hM₁ M₂ hM₂ hEq
    dsimp only at hEq
    have h1 := (mem_twinnedMaxChains_iff e).mp hM₁
    have h2 := (mem_twinnedMaxChains_iff e).mp hM₂
    refine twinnedLeft_twinnedRight_ext ?_ ?_
    · ext p
      rw [← twinnedPolarVertex_eq_one_iff e h1.2.2.1,
        ← twinnedPolarVertex_eq_one_iff e h2.2.2.1, hEq]
    · ext q; rw [← e.apply_symm_apply q]
      rw [← twinnedPolarVertex_eq_neg_one_iff e h1.2.2.1,
        ← twinnedPolarVertex_eq_neg_one_iff e h2.2.2.1, hEq]

private noncomputable def eucEquivIso {d : ℕ} {P : Type*} [Fintype P] (p : Fin d ≃ P) :
    EuclideanSpace ℝ P ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 fun i ↦ z (p i)
  invFun w := WithLp.toLp 2 fun r ↦ w (p.symm r)
  left_inv z := by apply WithLp.ofLp_injective 2; funext r; simp
  right_inv w := by apply WithLp.ofLp_injective 2; funext i; simp
  map_add' _ _ := by apply WithLp.ofLp_injective 2; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp p (fun r ↦ (z r) ^ 2)

private lemma isLatticePolytope_image_chainPolytope {d : ℕ} {R : Type*}
    [PartialOrder R] [Finite R] (r : Fin d ≃ R) :
    AlgebraicGeometry.IsLatticePolytope
      ((fun x : R → ℝ ↦ WithLp.toLp 2 fun i ↦ x (r i)) '' chainPolytope R) := by
  classical
  have : Fintype R := Fintype.ofFinite R
  refine ⟨((Finset.univ : Finset (Finset R)).filter
      fun S : Finset R ↦ IsAntichain (· ≤ ·) (S : Set R)).image
      (fun S i ↦ if r i ∈ S then (1 : ℤ) else 0), ?_⟩
  rw [AlgebraicGeometry.latticePolytope_def, chainPolytope_eq_convexHull, Finset.coe_image]
  let L : (R → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x (r i)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; rfl
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; rfl }
  change L '' _ = convexHull ℝ _
  rw [L.image_convexHull]
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
    let S : Finset R := Finset.univ.filter (· ∈ A)
    have hS_anti : IsAntichain (· ≤ ·) (S : Set R) := by
      simpa [S] using A.isAntichain
    refine subset_convexHull ℝ _ ⟨_, ⟨S, Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_anti⟩), rfl⟩, ?_⟩
    apply WithLp.ofLp_injective 2; funext i
    by_cases hi : r i ∈ A
    · simp [L, S, hi]
    · simp [L, S, hi]
  · rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    have hS_anti : IsAntichain (· ≤ ·) (S : Set R) := (Finset.mem_filter.mp hS).2
    let A : Antichain R := ⟨S, hS_anti⟩
    refine subset_convexHull ℝ _ ⟨A.charVec, ⟨A, rfl⟩, ?_⟩
    apply WithLp.ofLp_injective 2; funext i
    by_cases hi : r i ∈ S
    · simp [L, A, hi]
    · simp [L, A, hi]

/-- **Ohsugi–Hibi Reflexivity Theorem**: for any finite posets `P, Q` indexed by `p : Fin d ≃ P`
and `q : Fin d ≃ Q`, `Order.euclideanTwinnedChainPolytope p q` is a reflexive lattice polytope. -/
theorem isReflexivePolytope_euclideanTwinnedChainPolytope {d : ℕ} {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) :
    AlgebraicGeometry.IsReflexivePolytope (euclideanTwinnedChainPolytope p q) := by
  classical
  have : Fintype P := Fintype.ofEquiv (Fin d) p
  have : Fintype Q := Fintype.ofEquiv (Fin d) q
  let e := p.symm.trans q
  refine ⟨AlgebraicGeometry.isLatticePolytope_twinnedPolytope
      (isLatticePolytope_image_chainPolytope p) (isLatticePolytope_image_chainPolytope q),
    zero_mem_interior_euclideanTwinnedChainPolytope p q, ?_⟩
  let negIso : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := -LinearMap.id
  have hpol_img :
      euclideanTwinnedChainPolytope p q = (eucEquivIso p) '' twinnedChainPolytopeL2 e := by
    rw [← image_piToEuclideanEquiv_twinnedChainPolytope p q, twinnedChainPolytopeL2_def,
      Set.image_image]
    congr 1
  rw [hpol_img, AlgebraicGeometry.batyrevPolar_image_linearIsometryEquiv,
    AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar, oneSidedPolar_twinnedChainPolytopeL2 e]
  let S : Finset (Fin d → ℤ) := (twinnedMaxChains e).image fun M i ↦
    -(if p i ∈ twinnedLeft M then (1 : ℤ) else 0) + if q i ∈ twinnedRight M then 1 else 0
  refine ⟨S, ?_⟩
  rw [AlgebraicGeometry.latticePolytope_def]
  have himg : (eucEquivIso p) '' (-(convexHull ℝ
      ((fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M)) ''
        (twinnedMaxChains e : Set (Finset (P ⊕ Q)))))) =
      negIso '' ((eucEquivIso p).toLinearMap '' convexHull ℝ
        ((fun M : Finset (P ⊕ Q) ↦ twinnedPolarVertex e (twinnedLeft M) (twinnedRight M)) ''
          (twinnedMaxChains e : Set (Finset (P ⊕ Q))))) := by
    ext x; simp only [negIso, Set.mem_image, Set.mem_neg, LinearMap.neg_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-(eucEquivIso p z), ⟨-z, hz, map_neg _ _⟩, neg_neg _⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨-z, by simpa using hz, map_neg _ _⟩
  rw [himg, (eucEquivIso p).toLinearMap.image_convexHull, negIso.image_convexHull, Set.image_image,
    Set.image_image]
  congr 1; rw [Finset.coe_image]; ext x; simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨_, ⟨M, hM, rfl⟩, ?_⟩
    apply WithLp.ofLp_injective 2; funext i
    simp [negIso, eucEquivIso, twinnedPolarVertex_apply, e]; ring
  · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    refine ⟨M, hM, ?_⟩
    apply WithLp.ofLp_injective 2; funext i
    simp [negIso, eucEquivIso, twinnedPolarVertex_apply, e]; ring

/-- **Tsuchiya's Facet Formula**: for `1 ≤ d`, the number of facets of
`Order.euclideanTwinnedChainPolytope p q` equals
`(Order.twinnedMaxChains (p.symm.trans q)).card`. -/
theorem card_facets_euclideanTwinnedChainPolytope {d : ℕ} (hd : 1 ≤ d) {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) :
    let _ : Finite P := Finite.of_equiv (Fin d) p
    let _ : Finite Q := Finite.of_equiv (Fin d) q
    Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) //
      Convex.IsFacet (euclideanTwinnedChainPolytope p q) F} =
      (twinnedMaxChains (p.symm.trans q)).card := by
  have : Finite P := Finite.of_equiv (Fin d) p
  have : Finite Q := Finite.of_equiv (Fin d) q
  have : Fintype P := Fintype.ofFinite P
  have : Fintype Q := Fintype.ofFinite Q
  have : Nonempty P := ⟨p ⟨0, hd⟩⟩
  let e := p.symm.trans q
  have himg :
      euclideanTwinnedChainPolytope p q = (eucEquivIso p) '' twinnedChainPolytopeL2 e := by
    rw [← image_piToEuclideanEquiv_twinnedChainPolytope p q, twinnedChainPolytopeL2_def,
      Set.image_image]
    congr 1
  have hrefl := isReflexivePolytope_euclideanTwinnedChainPolytope p q
  have hpoly_euc : Convex.IsPolytope (twinnedChainPolytopeL2 e) := by
    have hp := hrefl.isPolytope
    rw [himg] at hp
    have hinv : (eucEquivIso p).symm.toLinearMap '' ((eucEquivIso p) '' twinnedChainPolytopeL2 e) =
        twinnedChainPolytopeL2 e := by
      ext z; simp [Set.mem_image]
    rw [← hinv]
    exact hp.image_linearMap (eucEquivIso p).symm.toLinearMap
  have h0_euc : (0 : EuclideanSpace ℝ P) ∈ interior (twinnedChainPolytopeL2 e) := by
    have h0 := hrefl.zero_mem_interior
    rw [himg, show ((eucEquivIso p) '' twinnedChainPolytopeL2 e) =
      (eucEquivIso p).toHomeomorph '' twinnedChainPolytopeL2 e from rfl,
      ← (eucEquivIso p).toHomeomorph.image_interior] at h0
    obtain ⟨w, hw, hweq⟩ := h0
    have hw0 : w = 0 := (eucEquivIso p).injective (hweq.trans (map_zero (eucEquivIso p)).symm)
    exact hw0 ▸ hw
  have hf_euc : Nat.card {F : Set (EuclideanSpace ℝ P) //
      Convex.IsFacet (twinnedChainPolytopeL2 e) F} = (twinnedMaxChains e).card := by
    have heq_fac : {F : Set (EuclideanSpace ℝ P) // Convex.IsFacet (twinnedChainPolytopeL2 e) F} ≃
        {F : Set (EuclideanSpace ℝ P) //
          Convex.IsKFace (twinnedChainPolytopeL2 e) (Module.finrank ℝ (EuclideanSpace ℝ P) - 1)
            F} :=
      Equiv.subtypeEquivRight fun F ↦ by
        have hdim : Convex.affineDim (twinnedChainPolytopeL2 e) =
            Module.finrank ℝ (EuclideanSpace ℝ P) := by
          have htop : affineSpan ℝ (twinnedChainPolytopeL2 e) = ⊤ := eq_top_iff.mpr
            ((isOpen_interior.affineSpan_eq_top ⟨0, h0_euc⟩).symm.le.trans
              (affineSpan_mono ℝ interior_subset))
          rw [Convex.affineDim_def, ← direction_affineSpan, htop, AffineSubspace.direction_top,
            finrank_top]
        have hpos : 1 ≤ Convex.affineDim (twinnedChainPolytopeL2 e) := by
          rw [hdim, finrank_euclideanSpace]; exact Fintype.card_pos
        exact (Convex.isFacet_iff_isKFace_sub_one hpos).trans (by rw [hdim])
    rw [Nat.card_congr heq_fac, ← Convex.faceCount_def,
      Convex.faceCount_facets_eq_ncard_extremePoints_oneSidedPolar hpoly_euc h0_euc]
    obtain ⟨hext, hinj⟩ := extremePoints_oneSidedPolar_twinnedChainPolytopeL2 e
    rw [hext, hinj.ncard_image, Set.ncard_coe_finset]
  rw [himg, AlgebraicGeometry.card_facets_image_linearIsometryEquiv (eucEquivIso p), hf_euc]

/-- **`(d - 1)`-face count form of Tsuchiya's facet formula**: for `1 ≤ d`,
`Convex.faceCount (euclideanTwinnedChainPolytope p q) (d - 1) =
(twinnedMaxChains (p.symm.trans q)).card`. -/
theorem faceCount_euclideanTwinnedChainPolytope_facets {d : ℕ} (hd : 1 ≤ d) {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] (p : Fin d ≃ P) (q : Fin d ≃ Q) :
    let _ : Finite P := Finite.of_equiv (Fin d) p
    let _ : Finite Q := Finite.of_equiv (Fin d) q
    Convex.faceCount (euclideanTwinnedChainPolytope p q) (d - 1) =
      (twinnedMaxChains (p.symm.trans q)).card := by
  have : Finite P := Finite.of_equiv (Fin d) p
  have : Finite Q := Finite.of_equiv (Fin d) q
  rw [← (isReflexivePolytope_euclideanTwinnedChainPolytope p q).card_facets_eq_faceCount hd,
    card_facets_euclideanTwinnedChainPolytope hd p q]

end PolarAndReflexivity

/-! ### 2. Boundary dimension zero sharpness and low-dimensional witnesses -/

section Witnesses

/-- At `d = 0` (`IsEmpty P`, `IsEmpty Q`), `twinnedMaxChains e` is the singleton `{∅}`, of
cardinality `1`. -/
theorem card_twinnedMaxChains_isEmpty {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [IsEmpty P] [IsEmpty Q] (e : P ≃ Q) : (twinnedMaxChains e).card = 1 := by
  have hsub : twinnedMaxChains e = {∅} := by
    ext M; rw [mem_twinnedMaxChains_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ Finset.eq_empty_of_forall_notMem fun x _ ↦
        (x.elim isEmptyElim isEmptyElim),
      fun h ↦ h ▸ ⟨fun a _ _ _ _ ↦ isEmptyElim a, fun b _ _ _ _ ↦ isEmptyElim b,
        fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p⟩⟩
  rw [hsub, Finset.card_singleton]

/-- Sharpness of `1 ≤ d` in Tsuchiya's facet formula: at `d = 0`,
`euclideanTwinnedChainPolytope` is a `0`-dimensional reflexive polytope with `0` facets while
`(twinnedMaxChains _).card = 1`. -/
theorem card_facets_euclideanTwinnedChainPolytope_zero :
    AlgebraicGeometry.IsReflexivePolytope
        (euclideanTwinnedChainPolytope (Equiv.refl (Fin 0)) (Equiv.refl (Fin 0))) ∧
      Nat.card {F : Set (EuclideanSpace ℝ (Fin 0)) //
        Convex.IsFacet
          (euclideanTwinnedChainPolytope (Equiv.refl (Fin 0)) (Equiv.refl (Fin 0))) F} = 0 ∧
      (twinnedMaxChains (Equiv.refl (Fin 0))).card = 1 := by
  refine ⟨isReflexivePolytope_euclideanTwinnedChainPolytope _ _, ?_,
    card_twinnedMaxChains_isEmpty _⟩
  exact @Nat.card_of_isEmpty _ ⟨fun ⟨_, hF⟩ ↦ by
    have hdim := hF.finrank_vectorSpan
    have h0 : Module.finrank ℝ (vectorSpan ℝ
        (euclideanTwinnedChainPolytope (Equiv.refl (Fin 0)) (Equiv.refl (Fin 0)))) = 0 :=
      Submodule.finrank_eq_zero.mpr (by
        rw [eq_bot_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    omega⟩

/-- Concrete `d = 1` witness: `Γ(Fin 1, Fin 1)` is reflexive with `2` facets. -/
theorem card_facets_euclideanTwinnedChainPolytope_fin_one :
    Nat.card {F : Set (EuclideanSpace ℝ (Fin 1)) //
      Convex.IsFacet
        (euclideanTwinnedChainPolytope (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1))) F} = 2 := by
  rw [card_facets_euclideanTwinnedChainPolytope le_rfl (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1))]
  simp only [Equiv.refl_symm, Equiv.refl_trans]
  have hset : twinnedMaxChains (Equiv.refl (Fin 1)) = {{Sum.inl 0}, {Sum.inr 0}} := by
    ext M; rw [mem_twinnedMaxChains_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [Equiv.refl_apply]
    constructor
    · rintro ⟨_, _, hdisj, hmax⟩
      by_cases h0L : (0 : Fin 1) ∈ twinnedLeft M
      · have h0R : (0 : Fin 1) ∉ twinnedRight M := fun h ↦ hdisj 0 ⟨h0L, h⟩
        left; exact twinnedLeft_twinnedRight_ext
          (by ext x; fin_cases x; simp [h0L])
          (by ext x; fin_cases x; simp [h0R])
      · by_cases h0R : (0 : Fin 1) ∈ twinnedRight M
        · right; exact twinnedLeft_twinnedRight_ext
            (by ext x; fin_cases x; simp [h0L])
            (by ext x; fin_cases x; simp [h0R])
        · exact False.elim (hmax 0 h0L h0R
            ⟨fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim,
             fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩)
    · rintro (rfl | rfl)
      · refine ⟨fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim,
          fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim,
          fun p ⟨_, hpR⟩ ↦ by simp at hpR, fun p hpL _ ↦ ?_⟩
        exact False.elim (hpL (by simp [Subsingleton.elim p 0]))
      · refine ⟨fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim,
          fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim,
          fun p ⟨hpL, _⟩ ↦ by simp at hpL, fun p _ hpR ↦ ?_⟩
        exact False.elim (hpR (by simp [Subsingleton.elim p 0]))
  rw [hset, Finset.card_pair (by decide)]

private lemma not_isChain_discreteTwo_of_mem {s : Set Antichain.DiscreteTwo}
    (h0 : .t0 ∈ s) (h1 : .t1 ∈ s) (hc : IsChain (· ≤ ·) s) : False :=
  (hc h0 h1 (by decide)).elim (fun h ↦ by simp [Antichain.DiscreteTwo.le_iff] at h)
    (fun h ↦ by simp [Antichain.DiscreteTwo.le_iff] at h)

/-- Concrete `d = 2` del Pezzo witness: `Γ(I₂, I₂)` has `6` facets. -/
theorem card_facets_euclideanTwinnedChainPolytope_discreteTwo :
    let e : Fin 2 ≃ Antichain.DiscreteTwo :=
      { toFun := fun i ↦ if i = 0 then .t0 else .t1
        invFun := fun t ↦ match t with | .t0 => 0 | .t1 => 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun t ↦ by cases t <;> rfl }
    Nat.card {F : Set (EuclideanSpace ℝ (Fin 2)) //
      Convex.IsFacet (euclideanTwinnedChainPolytope e e) F} = 6 := by
  intro e
  rw [card_facets_euclideanTwinnedChainPolytope (by decide : 1 ≤ 2) e e]
  have heq : e.symm.trans e = Equiv.refl Antichain.DiscreteTwo := by
    ext x; cases x <;> rfl
  rw [heq]
  let s0 : Finset (Antichain.DiscreteTwo ⊕ Antichain.DiscreteTwo) := {Sum.inl .t0}
  let s1 : Finset (Antichain.DiscreteTwo ⊕ Antichain.DiscreteTwo) := {Sum.inl .t1}
  let s2 : Finset (Antichain.DiscreteTwo ⊕ Antichain.DiscreteTwo) := {Sum.inr .t0}
  let s3 : Finset (Antichain.DiscreteTwo ⊕ Antichain.DiscreteTwo) := {Sum.inr .t1}
  let s4 : Finset (Antichain.DiscreteTwo ⊕ Antichain.DiscreteTwo) := {Sum.inl .t0, Sum.inr .t1}
  let s5 : Finset (Antichain.DiscreteTwo ⊕ Antichain.DiscreteTwo) := {Sum.inl .t1, Sum.inr .t0}
  have hset : twinnedMaxChains (Equiv.refl Antichain.DiscreteTwo) = {s0, s1, s2, s3, s4, s5} := by
    ext M
    rw [mem_twinnedMaxChains_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcL, hcR, hdisj, hmax⟩
      by_cases a0 : .t0 ∈ twinnedLeft M <;> by_cases a1 : .t1 ∈ twinnedLeft M <;>
        by_cases b0 : .t0 ∈ twinnedRight M <;> by_cases b1 : .t1 ∈ twinnedRight M
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (hdisj .t0 ⟨a0, b0⟩).elim
      · exact (hdisj .t0 ⟨a0, b0⟩).elim
      · right; right; right; right; left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s4, a0, a1])
          (by ext x; cases x <;> simp [s4, b0, b1])
      · left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s0, a0, a1])
          (by ext x; cases x <;> simp [s0, b0, b1])
      · exact (hdisj .t1 ⟨a1, b1⟩).elim
      · right; right; right; right; right
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s5, a0, a1])
          (by ext x; cases x <;> simp [s5, b0, b1])
      · exact (hdisj .t1 ⟨a1, b1⟩).elim
      · right; left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s1, a0, a1])
          (by ext x; cases x <;> simp [s1, b0, b1])
      · exact (not_isChain_discreteTwo_of_mem b0 b1 hcR).elim
      · right; right; left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s2, a0, a1])
          (by ext x; cases x <;> simp [s2, b0, b1])
      · right; right; right; left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s3, a0, a1])
          (by ext x; cases x <;> simp [s3, b0, b1])
      · have hL0 : twinnedLeft M = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          cases x <;> [exact a0 hx; exact a1 hx]
        have hR0 : twinnedRight M = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          cases x <;> [exact b0 hx; exact b1 hx]
        exact False.elim (hmax .t0 a0 b0 ⟨by simp [hL0], by simp [hR0]⟩)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s0],
          fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s0],
          fun p h ↦ by cases p <;> simp [s0] at h, fun p hpL hpR ⟨hc, _⟩ ↦ ?_⟩
        cases p
        · exact hpL (by simp [s0])
        · exact not_isChain_discreteTwo_of_mem (by simp [s0]) (Set.mem_insert _ _) hc
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s1],
          fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s1],
          fun p h ↦ by cases p <;> simp [s1] at h, fun p hpL hpR ⟨hc, _⟩ ↦ ?_⟩
        cases p
        · exact not_isChain_discreteTwo_of_mem (Set.mem_insert _ _) (by simp [s1]) hc
        · exact hpL (by simp [s1])
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s2],
          fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s2],
          fun p h ↦ by cases p <;> simp [s2] at h, fun p hpL hpR ⟨_, hc⟩ ↦ ?_⟩
        cases p
        · exact hpR (by simp [s2])
        · exact not_isChain_discreteTwo_of_mem (by simp [s2]) (Set.mem_insert _ _) hc
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s3],
          fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s3],
          fun p h ↦ by cases p <;> simp [s3] at h, fun p hpL hpR ⟨_, hc⟩ ↦ ?_⟩
        cases p
        · exact not_isChain_discreteTwo_of_mem (Set.mem_insert _ _) (by simp [s3]) hc
        · exact hpR (by simp [s3])
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s4],
          fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s4],
          fun p h ↦ by cases p <;> simp [s4] at h, fun p hpL hpR _ ↦ ?_⟩
        cases p
        · exact hpL (by simp [s4])
        · exact hpR (by simp [s4])
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s5],
          fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s5],
          fun p h ↦ by cases p <;> simp [s5] at h, fun p hpL hpR _ ↦ ?_⟩
        cases p
        · exact hpR (by simp [s5])
        · exact hpL (by simp [s5])
  rw [hset]
  repeat' rw [Finset.card_insert_of_notMem (by decide)]
  rw [Finset.card_singleton]

/-- Concrete non-centrally symmetric `d = 2` witness: `Γ(I₂, C₂)` has `5` facets. -/
theorem card_facets_euclideanTwinnedChainPolytope_discreteTwo_finTwo :
    let e : Fin 2 ≃ Antichain.DiscreteTwo :=
      { toFun := fun i ↦ if i = 0 then .t0 else .t1
        invFun := fun t ↦ match t with | .t0 => 0 | .t1 => 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun t ↦ by cases t <;> rfl }
    Nat.card {F : Set (EuclideanSpace ℝ (Fin 2)) //
      Convex.IsFacet (euclideanTwinnedChainPolytope e (Equiv.refl (Fin 2))) F} = 5 := by
  intro e
  rw [card_facets_euclideanTwinnedChainPolytope (by decide : 1 ≤ 2) e (Equiv.refl (Fin 2))]
  have heq : e.symm.trans (Equiv.refl (Fin 2)) = e.symm := Equiv.trans_refl _
  rw [heq]
  have hfin2_chain : ∀ s : Set (Fin 2), IsChain (· ≤ ·) s := fun s a _ b _ _ ↦ le_total a b
  let s0 : Finset (Antichain.DiscreteTwo ⊕ Fin 2) := {Sum.inl .t0}
  let s1 : Finset (Antichain.DiscreteTwo ⊕ Fin 2) := {Sum.inl .t1}
  let s2 : Finset (Antichain.DiscreteTwo ⊕ Fin 2) := {Sum.inl .t0, Sum.inr 1}
  let s3 : Finset (Antichain.DiscreteTwo ⊕ Fin 2) := {Sum.inl .t1, Sum.inr 0}
  let s4 : Finset (Antichain.DiscreteTwo ⊕ Fin 2) := {Sum.inr 0, Sum.inr 1}
  have hset : twinnedMaxChains e.symm = {s0, s1, s2, s3, s4} := by
    ext M
    rw [mem_twinnedMaxChains_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcL, _, hdisj, hmax⟩
      by_cases a0 : .t0 ∈ twinnedLeft M <;> by_cases a1 : .t1 ∈ twinnedLeft M <;>
        by_cases b0 : (0 : Fin 2) ∈ twinnedRight M <;> by_cases b1 : (1 : Fin 2) ∈ twinnedRight M
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (not_isChain_discreteTwo_of_mem a0 a1 hcL).elim
      · exact (hdisj .t0 ⟨a0, b0⟩).elim
      · exact (hdisj .t0 ⟨a0, b0⟩).elim
      · right; right; left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s2, a0, a1])
          (by ext x; fin_cases x <;> simp [s2, b0, b1])
      · left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s0, a0, a1])
          (by ext x; fin_cases x <;> simp [s0, b0, b1])
      · exact (hdisj .t1 ⟨a1, b1⟩).elim
      · right; right; right; left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s3, a0, a1])
          (by ext x; fin_cases x <;> simp [s3, b0, b1])
      · exact (hdisj .t1 ⟨a1, b1⟩).elim
      · right; left
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s1, a0, a1])
          (by ext x; fin_cases x <;> simp [s1, b0, b1])
      · right; right; right; right
        exact twinnedLeft_twinnedRight_ext (by ext x; cases x <;> simp [s4, a0, a1])
          (by ext x; fin_cases x <;> simp [s4, b0, b1])
      · have hL0 : twinnedLeft M = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          cases x <;> [exact a0 hx; exact a1 hx]
        exact False.elim (hmax .t1 a1 b1 ⟨by simp [hL0], hfin2_chain _⟩)
      · have hL0 : twinnedLeft M = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          cases x <;> [exact a0 hx; exact a1 hx]
        exact False.elim (hmax .t0 a0 b0 ⟨by simp [hL0], hfin2_chain _⟩)
      · have hL0 : twinnedLeft M = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          cases x <;> [exact a0 hx; exact a1 hx]
        exact False.elim (hmax .t0 a0 b0 ⟨by simp [hL0], hfin2_chain _⟩)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s0], hfin2_chain _,
          fun p h ↦ by cases p <;> simp [s0, e] at h, fun p hpL _ ⟨hc, _⟩ ↦ ?_⟩
        cases p
        · exact hpL (by simp [s0])
        · exact not_isChain_discreteTwo_of_mem (by simp [s0]) (Set.mem_insert _ _) hc
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s1], hfin2_chain _,
          fun p h ↦ by cases p <;> simp [s1, e] at h, fun p hpL _ ⟨hc, _⟩ ↦ ?_⟩
        cases p
        · exact not_isChain_discreteTwo_of_mem (Set.mem_insert _ _) (by simp [s1]) hc
        · exact hpL (by simp [s1])
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s2], hfin2_chain _,
          fun p h ↦ by cases p <;> simp [s2, e] at h, fun p hpL hpR _ ↦ ?_⟩
        cases p
        · exact hpL (by simp [s2])
        · exact hpR (by simp [s2, e])
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s3], hfin2_chain _,
          fun p h ↦ by cases p <;> simp [s3, e] at h, fun p hpL hpR _ ↦ ?_⟩
        cases p
        · exact hpR (by simp [s3, e])
        · exact hpL (by simp [s3])
      · refine ⟨fun x hx y hy hxy ↦ by cases x <;> cases y <;> simp_all [s4], hfin2_chain _,
          fun p h ↦ by cases p <;> simp [s4, e] at h, fun p _ hpR _ ↦ ?_⟩
        cases p
        · exact hpR (by simp [s4, e])
        · exact hpR (by simp [s4, e])
  rw [hset]
  repeat' rw [Finset.card_insert_of_notMem (by decide)]
  rw [Finset.card_singleton]

end Witnesses

end Order
