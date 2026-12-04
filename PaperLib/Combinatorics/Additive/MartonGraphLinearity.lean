module

public import PaperLib.Combinatorics.Additive.WeakIntPFR
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.SchoenBSG
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Graph Coset Linearization and Approximate Homomorphisms from Marton's PFR

This module proves the Balog–Szemerédi–Gowers–Marton graph-linearity theorem over characteristic-`2`
vector spaces `Fin n → ZMod 2` (Gowers, *Geom. Funct. Anal.* **8** (1998), 529–551; Samorodnitsky,
*Proc. 39th ACM STOC* (2007), 506–515; Green–Tao, *Math. Proc. Cambridge Philos. Soc.* **149**
(2010), 1–19; Lovett, *Combinatorica* **32** (2012), 607–618), proved under standard Lean axioms:

1. **Unconditional subspace-coset graph linearization**: if `W` is a `ZMod 2`-linear subspace of
   `(Fin n → ZMod 2) × (Fin n → ZMod 2)` of cardinality at most `2 ^ n` and `A''` is a subset of
   `Fin n → ZMod 2` of density at least `δ > 0` whose graph `{(h, φ h) : h ∈ A''}` lies in a single
   coset `(hStar, φ hStar) + W`, then projecting `W` to the first factor, constructing a linear
   section over its image, and pigeonholing over the kernel yields an affine-linear map
   `h ↦ L h + c₀` agreeing with `φ` on a subset `A₁ ⊆ A''` of density at least `δ ^ 2`.
2. **Graph linearity from additive energy under Marton's PFR**: under `ZMod.IsMartonPFRExponent C`,
   if `A ⊆ Fin n → ZMod 2` has density at least `α > 0` and the graph `Γ = {(h, φ h) : h ∈ A}`
   satisfies `(#Γ) ^ 3 / K₁ ≤ E[Γ]` (`1 ≤ K₁`), applying Schoen's Balog–Szemerédi–Gowers sumset
   theorem, Marton's subspace-coset covering, and coset graph linearization yields `L`, `c₀`, and
   `A₁ ⊆ A` of density at least `(α / (8 * K₁ * ((4096 * K₁ ^ 4) ^ 2) ^ C)) ^ 2` on which
   `φ h = L h + c₀`.

## Main declarations

* `Finset.exists_affine_agreement_of_coset_subset`: unconditional extraction of an affine-linear
  map agreeing with `φ` on density `δ ^ 2` from a subspace-coset graph cover.
* `ZMod.IsMartonPFRExponent.exists_affine_agreement_of_graph_addEnergy`: polynomial graph-linearity
  theorem deduced from `ZMod.IsMartonPFRExponent C` and Schoen's BSG theorem.
* `Finset.exists_affine_agreement_of_coset_subset_fin_two_witness`: concrete unconditional
  non-vacuity witness on `Fin 2 → ZMod 2`.
-/

public section

open Finset
open scoped BigOperators Pointwise Combinatorics.Additive

section Helpers

private lemma add_self_zmod2_mgl {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc
    x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul (ZMod 2) x

private lemma sub_eq_add_zmod2_mgl {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (add_self_zmod2_mgl y)]

private def prodPiLinearEquiv (n : ℕ) :
    ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := funext fun j ↦
    Fin.addCases
      (fun i ↦ by
        change Fin.append (p.1 + q.1) (p.2 + q.2) (Fin.castAdd n i) =
          Fin.append p.1 p.2 (Fin.castAdd n i) + Fin.append q.1 q.2 (Fin.castAdd n i)
        rw [Fin.append_left, Fin.append_left, Fin.append_left]; rfl)
      (fun i ↦ by
        change Fin.append (p.1 + q.1) (p.2 + q.2) (Fin.natAdd n i) =
          Fin.append p.1 p.2 (Fin.natAdd n i) + Fin.append q.1 q.2 (Fin.natAdd n i)
        rw [Fin.append_right, Fin.append_right, Fin.append_right]; rfl) j
  map_smul' c p := funext fun j ↦
    Fin.addCases
      (fun i ↦ by
        change Fin.append (c • p.1) (c • p.2) (Fin.castAdd n i) =
          c • Fin.append p.1 p.2 (Fin.castAdd n i)
        rw [Fin.append_left, Fin.append_left]; rfl)
      (fun i ↦ by
        change Fin.append (c • p.1) (c • p.2) (Fin.natAdd n i) =
          c • Fin.append p.1 p.2 (Fin.natAdd n i)
        rw [Fin.append_right, Fin.append_right]; rfl) j
  invFun x := (fun i ↦ x (Fin.castAdd n i), fun i ↦ x (Fin.natAdd n i))
  left_inv p := by
    ext i
    · dsimp; rw [Fin.append_left]
    · dsimp; rw [Fin.append_right]
  right_inv x := funext fun j ↦
    Fin.addCases (fun i ↦ by dsimp; rw [Fin.append_left])
      (fun i ↦ by dsimp; rw [Fin.append_right]) j

end Helpers

namespace Finset

/-- **Subspace-coset graph linearization over $\mathbb{F}_2^n$**: if `W` is a `ZMod 2`-subspace of
`(Fin n → ZMod 2) × (Fin n → ZMod 2)` with `Nat.card W ≤ Fintype.card (Fin n → ZMod 2)` and
`A'' ⊆ Fin n → ZMod 2` satisfies `δ * Fintype.card (Fin n → ZMod 2) ≤ #A''` (`0 < δ`) and
`(h - hStar, φ h - φ hStar) ∈ W` for all `h ∈ A''`, then there exist a linear map `L`, a vector
`c₀`, and a subset `A₁ ⊆ A''` with `δ ^ 2 * Fintype.card (Fin n → ZMod 2) ≤ #A₁` such that
`φ h = L h + c₀` for all `h ∈ A₁`, proved under standard Lean axioms. -/
theorem exists_affine_agreement_of_coset_subset {n : ℕ}
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) {A'' : Finset (Fin n → ZMod 2)}
    (W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hW_card : Nat.card W ≤ Fintype.card (Fin n → ZMod 2))
    (hStar : Fin n → ZMod 2) {δ : ℝ} (hδ : 0 < δ)
    (hA''_card : δ * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#A'' : ℝ))
    (hcoset : ∀ h ∈ A'', (h - hStar, φ h - φ hStar) ∈ W) :
    ∃ (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
      (c₀ : Fin n → ZMod 2) (A₁ : Finset (Fin n → ZMod 2)),
      A₁ ⊆ A'' ∧ δ ^ 2 * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#A₁ : ℝ) ∧
      ∀ h ∈ A₁, φ h = L h + c₀ := by
  classical
  let π₁ : W →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun w ↦ w.1.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range π₁
  have hU_card : (#A'' : ℝ) ≤ (Nat.card U : ℝ) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
      (fun h ↦ if hh : h ∈ A'' then
          (⟨h - hStar, ⟨⟨(h - hStar, φ h - φ hStar), hcoset h hh⟩, rfl⟩⟩ : U)
        else 0)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_)
    intro h₁ hh₁ h₂ hh₂ heq
    have hh₁' : h₁ ∈ A'' := Finset.mem_coe.mp hh₁
    have hh₂' : h₂ ∈ A'' := Finset.mem_coe.mp hh₂
    simp only [hh₁', hh₂', ↓reduceDIte] at heq
    exact sub_left_injective (congrArg Subtype.val heq)
  have hker_le : (Nat.card (LinearMap.ker π₁) : ℝ) ≤ δ⁻¹ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π₁
    have hW_c : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
    have hU_c : Nat.card U = 2 ^ Module.finrank (ZMod 2) U := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
    have hK_c : Nat.card (LinearMap.ker π₁) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker π₁) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
    have hW_pow : Nat.card W = Nat.card U * Nat.card (LinearMap.ker π₁) := by
      rw [hW_c, hU_c, hK_c, ← pow_add, hrn]
    have hprod_le : (Nat.card U : ℝ) * (Nat.card (LinearMap.ker π₁) : ℝ) ≤
        (Fintype.card (Fin n → ZMod 2) : ℝ) := by
      exact_mod_cast hW_pow ▸ hW_card
    have hmul : (δ * (Fintype.card (Fin n → ZMod 2) : ℝ)) * (Nat.card (LinearMap.ker π₁) : ℝ) ≤
        (Fintype.card (Fin n → ZMod 2) : ℝ) :=
      (mul_le_mul_of_nonneg_right (hA''_card.trans hU_card) (Nat.cast_nonneg _)).trans hprod_le
    have hV_pos : (0 : ℝ) < (Fintype.card (Fin n → ZMod 2) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hδ_ker : δ * (Nat.card (LinearMap.ker π₁) : ℝ) ≤ 1 :=
      le_of_mul_le_mul_right (by linarith) hV_pos
    have hmul_inv := mul_le_mul_of_nonneg_left hδ_ker (inv_nonneg.mpr hδ.le)
    rwa [inv_mul_cancel_left₀ hδ.ne', mul_one] at hmul_inv
  let d := Module.finrank (ZMod 2) U
  let bU : Module.Basis (Fin d) (ZMod 2) U := Module.finBasis (ZMod 2) U
  let wVec : Fin d → W := fun r ↦ Classical.choose (bU r).2
  have hwVec : ∀ r : Fin d, π₁ (wVec r) = (bU r).1 := fun r ↦ Classical.choose_spec (bU r).2
  let σU : U →ₗ[ZMod 2] W :=
    { toFun := fun u ↦ ∑ r : Fin d, bU.repr u r • wVec r
      map_add' := fun u₁ u₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_smul, Finset.smul_sum] }
  have hσU_sec : ∀ u : U, π₁ (σU u) = u.1 := fun u ↦ by
    dsimp [σU]; rw [map_sum]; simp_rw [map_smul, hwVec]
    have hsub := congrArg Subtype.val (bU.sum_repr u)
    rwa [Submodule.coe_sum] at hsub
  obtain ⟨Uc, hComplU⟩ := Submodule.exists_isCompl U
  let σ : (Fin n → ZMod 2) →ₗ[ZMod 2] W := σU.comp (U.projectionOnto Uc hComplU)
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun v ↦ (σ v).1.2
      map_add' := fun v₁ v₂ ↦ by simp [map_add]
      map_smul' := fun c v ↦ by simp [map_smul] }
  let Kset : Finset (Fin n → ZMod 2) :=
    (Finset.univ : Finset (LinearMap.ker π₁)).image fun k ↦ k.1.1.2 + (φ hStar + L hStar)
  have hKset_le : (#Kset : ℝ) ≤ δ⁻¹ :=
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by rw [Finset.card_univ]))).trans
      (by rwa [← Nat.card_eq_fintype_card])
  have hmem_Kset : ∀ h ∈ A'', φ h + L h ∈ Kset := fun h hh ↦ by
    let w_h : W := ⟨(h - hStar, φ h - φ hStar), hcoset h hh⟩
    have hu_mem : h - hStar ∈ U := ⟨w_h, rfl⟩
    have hproj_u : U.projectionOnto Uc hComplU (h - hStar) = ⟨h - hStar, hu_mem⟩ :=
      Submodule.projectionOnto_apply_left hComplU ⟨h - hStar, hu_mem⟩
    have hπ₁_eq : π₁ (σ (h - hStar)) = h - hStar := by
      dsimp [σ]; rw [hproj_u, hσU_sec]
    have hk_ker : w_h - σ (h - hStar) ∈ LinearMap.ker π₁ := by
      rw [LinearMap.mem_ker, map_sub, hπ₁_eq]; exact sub_self (h - hStar)
    refine Finset.mem_image.mpr ⟨⟨w_h - σ (h - hStar), hk_ker⟩, Finset.mem_univ _, ?_⟩
    change ((h - hStar, φ h - φ hStar).2 - L (h - hStar)) + (φ hStar + L hStar) = φ h + L h
    simp only [sub_eq_add_zmod2_mgl, map_add]
    calc
      (φ h + φ hStar + (L h + L hStar)) + (φ hStar + L hStar)
        = φ h + L h + (φ hStar + φ hStar) + (L hStar + L hStar) := by abel
      _ = φ h + L h := by rw [add_self_zmod2_mgl, add_self_zmod2_mgl, add_zero, add_zero]
  have hA''_ne : A''.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)) hA''_card
  have hKset_ne : Kset.Nonempty := by
    obtain ⟨h₀, hh₀⟩ := hA''_ne; exact ⟨φ h₀ + L h₀, hmem_Kset h₀ hh₀⟩
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_mem_eq_sup' hKset_ne
    (fun c ↦ #(A''.filter fun h ↦ φ h + L h = c))
  let A₁ := A''.filter fun h ↦ φ h + L h = c₀
  have hA₁_card : δ ^ 2 * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#A₁ : ℝ) := by
    have hbi : A'' ⊆ Kset.biUnion (fun c ↦ A''.filter fun h ↦ φ h + L h = c) := fun h hh ↦
      Finset.mem_biUnion.mpr ⟨φ h + L h, hmem_Kset h hh, Finset.mem_filter.mpr ⟨hh, rfl⟩⟩
    have hsum_nat : #A'' ≤ #Kset * #A₁ := calc
      #A'' ≤ #(Kset.biUnion fun c ↦ A''.filter fun h ↦ φ h + L h = c) := Finset.card_le_card hbi
      _ ≤ ∑ c ∈ Kset, #(A''.filter fun h ↦ φ h + L h = c) := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Kset, #A₁ := Finset.sum_le_sum fun c hc ↦ by
            dsimp [A₁]; rw [← hc₀_max]
            exact Finset.le_sup' (fun c' ↦ #(A''.filter fun h ↦ φ h + L h = c')) hc
      _ = #Kset * #A₁ := by rw [Finset.sum_const, smul_eq_mul]
    have hmul_real : (#A'' : ℝ) ≤ δ⁻¹ * (#A₁ : ℝ) :=
      (Nat.cast_le.mpr hsum_nat).trans (by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hKset_le (Nat.cast_nonneg _))
    have hm := mul_le_mul_of_nonneg_left (hA''_card.trans hmul_real) hδ.le
    rw [mul_inv_cancel_left₀ hδ.ne'] at hm
    calc
      δ ^ 2 * (Fintype.card (Fin n → ZMod 2) : ℝ)
        = δ * (δ * (Fintype.card (Fin n → ZMod 2) : ℝ)) := by ring
      _ ≤ (#A₁ : ℝ) := hm
  refine ⟨L, c₀, A₁, Finset.filter_subset _ _, hA₁_card, fun h hh ↦ ?_⟩
  have hsum_c₀ : φ h + L h = c₀ := (Finset.mem_filter.mp hh).2
  calc
    φ h = φ h + (L h + L h) := by rw [add_self_zmod2_mgl, add_zero]
    _ = L h + (φ h + L h) := by abel
    _ = L h + c₀ := by rw [hsum_c₀]

/-- Concrete unconditional non-vacuity witness on `Fin 2 → ZMod 2`: for the shifted identity map
`φ h = h + ![1, 0]` and the diagonal subspace `W = {(v, v) : v ∈ Fin 2 → ZMod 2}`,
`exists_affine_agreement_of_coset_subset` recovers a `4`-element subset on which `φ` agrees with an
affine-linear map `L h + c₀`, proved under standard Lean axioms. -/
theorem exists_affine_agreement_of_coset_subset_fin_two_witness :
    let φ : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) := fun h ↦ h + ![1, 0]
    ∃ (L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))
      (c₀ : Fin 2 → ZMod 2) (A₁ : Finset (Fin 2 → ZMod 2)),
      #A₁ = 4 ∧ ∀ h ∈ A₁, φ h = L h + c₀ := by
  intro φ
  let diagMap : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
    { toFun := fun v ↦ (v, v)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let W := LinearMap.range diagMap
  have hW_card : Nat.card W ≤ Fintype.card (Fin 2 → ZMod 2) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun w : W ↦ w.1.1) fun w₁ w₂ h ↦ by
      rcases w₁.2 with ⟨v₁, hv₁⟩
      rcases w₂.2 with ⟨v₂, hv₂⟩
      apply Subtype.ext
      have hv12 : v₁ = v₂ := by
        have h1 : w₁.1.1 = v₁ := congrArg Prod.fst hv₁.symm
        have h2 : w₂.1.1 = v₂ := congrArg Prod.fst hv₂.symm
        exact h1.symm.trans (h.trans h2)
      rw [← hv₁, ← hv₂, hv12]
  have hcard4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
  have hcoset : ∀ h ∈ (Finset.univ : Finset (Fin 2 → ZMod 2)),
      (h - 0, φ h - φ 0) ∈ W := fun h _ ↦ by
    have h2 : φ h - φ 0 = h := by dsimp [φ]; rw [zero_add, add_sub_cancel_right]
    exact ⟨h, Prod.ext (sub_zero h).symm h2.symm⟩
  obtain ⟨L, c₀, A₁, hA₁_sub, hA₁_lb, hA₁_eq⟩ :=
    exists_affine_agreement_of_coset_subset φ W hW_card 0 zero_lt_one
      (by simp) hcoset
  have hge4 : 4 ≤ #A₁ := by
    rw [one_pow, one_mul, hcard4] at hA₁_lb
    exact_mod_cast hA₁_lb
  have hle4 : #A₁ ≤ 4 := (Finset.card_le_univ A₁).trans_eq hcard4
  exact ⟨L, c₀, A₁, le_antisymm hle4 hge4, hA₁_eq⟩

end Finset

namespace ZMod

/-- **Balog–Szemerédi–Gowers–Marton Graph Linearity Theorem**: if `C` is a Marton polynomial
Freiman–Ruzsa exponent (`ZMod.IsMartonPFRExponent C`), `A ⊆ Fin n → ZMod 2` satisfies
`α * Fintype.card (Fin n → ZMod 2) ≤ #A` (`0 < α`), and the graph `Γ = {(h, φ h) : h ∈ A}`
satisfies `(#Γ) ^ 3 / K₁ ≤ E[Γ]` (`1 ≤ K₁`), then there exist a linear map `L`, a shift `c₀`, and
`A₁ ⊆ A` of density at least `(α / (8 * K₁ * ((4096 * K₁ ^ 4) ^ 2) ^ C)) ^ 2` such that
`φ h = L h + c₀` for all `h ∈ A₁`, proved under standard Lean axioms. -/
theorem IsMartonPFRExponent.exists_affine_agreement_of_graph_addEnergy {C : ℝ}
    (hPFR : ZMod.IsMartonPFRExponent C) {n : ℕ}
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (A : Finset (Fin n → ZMod 2))
    {α K₁ : ℝ} (hα : 0 < α) (hK₁ : 1 ≤ K₁)
    (hA_card : α * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#A : ℝ))
    (hE_Γ : (#(A.image (fun h ↦ (h, φ h))) : ℝ) ^ 3 / K₁ ≤
      (E[A.image (fun h ↦ (h, φ h))] : ℝ)) :
    let K₂ : ℝ := (4096 * K₁ ^ 4) ^ 2
    let δ : ℝ := α / (8 * K₁ * K₂ ^ C)
    ∃ (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
      (c₀ : Fin n → ZMod 2) (A₁ : Finset (Fin n → ZMod 2)),
      A₁ ⊆ A ∧ δ ^ 2 * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#A₁ : ℝ) ∧
      ∀ h ∈ A₁, φ h = L h + c₀ := by
  classical
  intro K₂ δ
  have hK₁_pos : 0 < K₁ := by linarith
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hδ_pos : 0 < δ :=
    div_pos hα (mul_pos (by positivity) (Real.rpow_pos_of_pos hK₂_pos C))
  let Γ := A.image (fun h ↦ (h, φ h))
  have hinj_gr : Function.Injective (fun h : Fin n → ZMod 2 ↦ (h, φ h)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  have hΓ_card : #Γ = #A := Finset.card_image_of_injective A hinj_gr
  have hA_pos : (0 : ℝ) < (#A : ℝ) :=
    lt_of_lt_of_le (mul_pos hα (Nat.cast_pos.mpr Fintype.card_pos)) hA_card
  have hΓ_ne : Γ.Nonempty := Finset.card_pos.mp (hΓ_card ▸ Nat.cast_pos.mp hA_pos)
  obtain ⟨Γ', hΓ'_sub, hΓ'_lb, hΓ'_add⟩ :=
    Finset.schoen_balog_szemeredi_gowers_add hK₁ hΓ_ne hE_Γ
  have hΓ'_lb' : (α / (4 * K₁)) * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#Γ' : ℝ) := by
    have h1 : (α * (Fintype.card (Fin n → ZMod 2) : ℝ)) / (4 * K₁) ≤ (#Γ' : ℝ) :=
      (div_le_div_of_nonneg_right (by rwa [hΓ_card]) (by positivity)).trans hΓ'_lb
    rwa [mul_div_right_comm] at h1
  have hΓ'_ne : Γ'.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos)) hΓ'_lb'
  let e := prodPiLinearEquiv n
  let S : Finset (Fin (n + n) → ZMod 2) := Γ'.image e
  have hS_card : #S = #Γ' := Finset.card_image_of_injective _ e.injective
  have hSS_eq : S + S = (Γ' + Γ').image e := by
    ext y; dsimp only [S]; simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, rfl⟩
      exact ⟨p₁ + p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, map_add e p₁ p₂⟩
    · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, rfl⟩
      exact ⟨e p₁, ⟨p₁, hp₁, rfl⟩, e p₂, ⟨p₂, hp₂, rfl⟩, (map_add e p₁ p₂).symm⟩
  have hS_add : (#(S + S) : ℝ) ≤ K₂ * (#S : ℝ) := by
    rw [hSS_eq, Finset.card_image_of_injective _ e.injective, hS_card]
    exact hΓ'_add
  obtain ⟨H₀, T₀, hH₀_card, hT₀_card, hS_cov⟩ :=
    (ZMod.isMartonPFRExponent_iff.mp hPFR) (hΓ'_ne.image e) hS_add
  let W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := H₀.comap e.toLinearMap
  have hW_card : Nat.card W ≤ Fintype.card (Fin n → ZMod 2) := by
    have heq : Nat.card W = Nat.card H₀ := Nat.card_congr
      { toFun := fun w ↦ ⟨e w.1, w.2⟩
        invFun := fun h ↦ ⟨e.symm h.1, by simp [W, h.2]⟩
        left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
        right_inv := fun h ↦ Subtype.ext (e.apply_symm_apply h.1) }
    exact heq.trans_le
      (hH₀_card.trans ((hS_card.le.trans (Finset.card_le_card hΓ'_sub)).trans
        (hΓ_card.le.trans (Finset.card_le_univ A))))
  let T : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := T₀.image e.symm
  have hT_card : (#T : ℝ) ≤ 2 * K₂ ^ C := by
    rwa [Finset.card_image_of_injective _ e.symm.injective]
  have hcov_W : ∀ p ∈ Γ', ∃ t ∈ T, p - t ∈ W := fun p hp ↦ by
    have hep : e p ∈ (T₀ : Set (Fin (n + n) → ZMod 2)) + (H₀ : Set (Fin (n + n) → ZMod 2)) :=
      hS_cov (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hp))
    rcases Set.mem_add.mp hep with ⟨t₀, ht₀, h₀, hh₀, heq⟩
    refine ⟨e.symm t₀, Finset.mem_image_of_mem _ (Finset.mem_coe.mp ht₀), ?_⟩
    change e (p - e.symm t₀) ∈ H₀
    have hdiff : e (p - e.symm t₀) = h₀ := by
      rw [map_sub, e.apply_symm_apply, ← heq, add_sub_cancel_left]
    rw [hdiff]; exact hh₀
  have hT_ne : T.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hΓ'_ne; obtain ⟨t, ht, _⟩ := hcov_W p₀ hp₀; exact ⟨t, ht⟩
  obtain ⟨t₀, _, ht₀_max⟩ := Finset.exists_mem_eq_sup' hT_ne
    (fun t ↦ #(Γ'.filter fun q ↦ q - t ∈ W))
  let Γ'' := Γ'.filter fun q ↦ q - t₀ ∈ W
  have hΓ''_lb : δ * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#Γ'' : ℝ) := by
    have hbi : Γ' ⊆ T.biUnion (fun t ↦ Γ'.filter fun q ↦ q - t ∈ W) := fun q hq ↦ by
      obtain ⟨t, ht, hqt⟩ := hcov_W q hq
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hq, hqt⟩⟩
    have hsum_nat : #Γ' ≤ #T * #Γ'' := calc
      #Γ' ≤ #(T.biUnion fun t ↦ Γ'.filter fun q ↦ q - t ∈ W) := Finset.card_le_card hbi
      _ ≤ ∑ t ∈ T, #(Γ'.filter fun q ↦ q - t ∈ W) := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, #Γ'' := Finset.sum_le_sum fun t ht ↦ by
            dsimp [Γ'']; rw [← ht₀_max]
            exact Finset.le_sup' (fun t' ↦ #(Γ'.filter fun q ↦ q - t' ∈ W)) ht
      _ = #T * #Γ'' := by rw [Finset.sum_const, smul_eq_mul]
    have hmul_real : (#Γ' : ℝ) ≤ (2 * K₂ ^ C) * (#Γ'' : ℝ) :=
      (Nat.cast_le.mpr hsum_nat).trans (by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hT_card (Nat.cast_nonneg _))
    have h2K_pos : 0 < 2 * K₂ ^ C := mul_pos two_pos (Real.rpow_pos_of_pos hK₂_pos C)
    have hdiv := (div_le_iff₀' h2K_pos).mpr (hΓ'_lb'.trans hmul_real)
    refine (le_of_eq ?_).trans hdiv
    dsimp [δ]; field_simp; ring
  have hΓ''_ne : Γ''.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (mul_pos hδ_pos (Nat.cast_pos.mpr Fintype.card_pos)) hΓ''_lb
  obtain ⟨pStar, hpStar⟩ := hΓ''_ne
  obtain ⟨hStar, _, hpStar_eq⟩ :=
    Finset.mem_image.mp (hΓ'_sub (Finset.mem_filter.mp hpStar).1)
  let A'' := A.filter fun h ↦ (h, φ h) ∈ Γ''
  have hΓ''_img : A''.image (fun h ↦ (h, φ h)) = Γ'' := by
    ext q; simp only [A'', Finset.mem_image, Finset.mem_filter]
    refine ⟨by rintro ⟨h, ⟨_, hq⟩, rfl⟩; exact hq, fun hq ↦ ?_⟩
    obtain ⟨h, hhA, rfl⟩ := Finset.mem_image.mp (hΓ'_sub (Finset.mem_filter.mp hq).1)
    exact ⟨h, ⟨hhA, hq⟩, rfl⟩
  have hA''_card : δ * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (#A'' : ℝ) := by
    have heq : #A'' = #Γ'' := by rw [← hΓ''_img, Finset.card_image_of_injective _ hinj_gr]
    exact heq ▸ hΓ''_lb
  have hcoset : ∀ h ∈ A'', (h - hStar, φ h - φ hStar) ∈ W := fun h hh ↦ by
    have hqW : (h, φ h) - t₀ ∈ W := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).2).2
    have hpW : (hStar, φ hStar) - t₀ ∈ W := by
      rw [hpStar_eq]; exact (Finset.mem_filter.mp hpStar).2
    have hsub := W.sub_mem hqW hpW
    rwa [sub_sub_sub_cancel_right] at hsub
  obtain ⟨L, c₀, A₁, hA₁_sub, hA₁_card, hA₁_eq⟩ :=
    Finset.exists_affine_agreement_of_coset_subset φ W hW_card hStar hδ_pos hA''_card hcoset
  exact ⟨L, c₀, A₁, hA₁_sub.trans (Finset.filter_subset _ _), hA₁_card, hA₁_eq⟩

end ZMod
