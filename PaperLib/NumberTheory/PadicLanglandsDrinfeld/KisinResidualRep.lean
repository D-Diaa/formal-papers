/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.MatrixReconstruction
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Residual `GL₂` Reconstruction for Geometrically Irreducible Pseudorepresentations

This module constructs a surjective `k`-algebra homomorphism `k[G] ↠ M₂(k)` and a locally
constant residual representation `ρ₀ : G →* GL₂(k)` realizing any locally constant
geometrically irreducible `2`-dimensional pseudorepresentation `P₀` over a finite field `k`
of odd characteristic (`exists_surj_gl2_of_geomIrreducible`).
-/

public section

open scoped MatrixGroups

namespace PadicLanglands

section FiniteFieldSumSq

private lemma exists_sum_sq_eq_one {k : Type*} [Field k] [Finite k]
    {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : k, a * x ^ 2 + b * y ^ 2 = 1 := by
  let _ : Fintype k := Fintype.ofFinite k
  let _ : DecidableEq k := Classical.decEq k
  set S₁ : Finset k := Finset.univ.image (fun x : k ↦ a * x ^ 2)
  set S₂ : Finset k := Finset.univ.image (fun y : k ↦ 1 - b * y ^ 2)
  have hcard₁ : Fintype.card k + 1 ≤ 2 * S₁.card := by
    have h0 : (0 : k) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hpart : Fintype.card k =
        ∑ z ∈ S₁, (Finset.univ.filter (fun x : k ↦ a * x ^ 2 = z)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨a * x ^ 2, Finset.mem_image_of_mem _ (Finset.mem_univ x), rfl⟩
      · intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
    have hfiber0 : (Finset.univ.filter (fun x : k ↦ a * x ^ 2 = 0)).card = 1 := by
      have hsub : Finset.univ.filter (fun x : k ↦ a * x ^ 2 = 0) = {0} := by
        ext x
        simp [ha]
      rw [hsub, Finset.card_singleton]
    have hfiber_le (z : k) : (Finset.univ.filter (fun x : k ↦ a * x ^ 2 = z)).card ≤ 2 := by
      by_cases hne : (Finset.univ.filter (fun x : k ↦ a * x ^ 2 = z)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        rw [Finset.mem_filter] at hx₀
        have hsub : Finset.univ.filter (fun x : k ↦ a * x ^ 2 = z) ⊆ {x₀, -x₀} := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hsq : x ^ 2 = x₀ ^ 2 := mul_left_cancel₀ ha (hx.2.trans hx₀.2.symm)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le 2
    have hsum :
        ∑ z ∈ S₁, (Finset.univ.filter (fun x : k ↦ a * x ^ 2 = z)).card ≤
          1 + 2 * (S₁.card - 1) := by
      rw [← Finset.add_sum_erase _ _ h0, hfiber0]
      have hle := Finset.sum_le_sum (s := S₁.erase 0) fun z _ ↦ hfiber_le z
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0, mul_comm] at hle
      omega
    have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  have hcard₂ : Fintype.card k + 1 ≤ 2 * S₂.card := by
    have h1 : (1 : k) ∈ S₂ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hpart : Fintype.card k =
        ∑ z ∈ S₂, (Finset.univ.filter (fun y : k ↦ 1 - b * y ^ 2 = z)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨1 - b * y ^ 2, Finset.mem_image_of_mem _ (Finset.mem_univ y), rfl⟩
      · intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rw [Finset.mem_filter] at hy₁ hy₂
        exact hne (hy₁.2.symm.trans hy₂.2)
    have hfiber1 : (Finset.univ.filter (fun y : k ↦ 1 - b * y ^ 2 = 1)).card = 1 := by
      have hsub : Finset.univ.filter (fun y : k ↦ 1 - b * y ^ 2 = 1) = {0} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have hb0 : b * y ^ 2 = 0 := by linear_combination -h
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hb0).resolve_left hb)
        · rintro rfl; simp
      rw [hsub, Finset.card_singleton]
    have hfiber_le (z : k) : (Finset.univ.filter (fun y : k ↦ 1 - b * y ^ 2 = z)).card ≤ 2 := by
      by_cases hne : (Finset.univ.filter (fun y : k ↦ 1 - b * y ^ 2 = z)).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        rw [Finset.mem_filter] at hy₀
        have hsub : Finset.univ.filter (fun y : k ↦ 1 - b * y ^ 2 = z) ⊆ {y₀, -y₀} := by
          intro y hy
          rw [Finset.mem_filter] at hy
          have hby : b * y ^ 2 = b * y₀ ^ 2 := by linear_combination hy₀.2 - hy.2
          have hsq : y ^ 2 = y₀ ^ 2 := mul_left_cancel₀ hb hby
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le 2
    have hsum :
        ∑ z ∈ S₂, (Finset.univ.filter (fun y : k ↦ 1 - b * y ^ 2 = z)).card ≤
          1 + 2 * (S₂.card - 1) := by
      rw [← Finset.add_sum_erase _ _ h1, hfiber1]
      have hle := Finset.sum_le_sum (s := S₂.erase 1) fun z _ ↦ hfiber_le z
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h1, mul_comm] at hle
      omega
    have hpos : 1 ≤ S₂.card := Finset.card_pos.mpr ⟨1, h1⟩
    omega
  have hle_univ : (S₁ ∪ S₂).card ≤ Fintype.card k := Finset.card_le_univ _
  have hinter_pos : 0 < (S₁ ∩ S₂).card := by
    have hu := Finset.card_union_add_card_inter S₁ S₂
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hz
  obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := hz
  refine ⟨x, y, ?_⟩
  linear_combination hx - hy

end FiniteFieldSumSq

section IrreducibleReconstruction

private def radicalCon {G k : Type*} [Group G] [Field k]
    (P₀ : GaloisDeformation.Pseudorep G k) : RingCon (MonoidAlgebra k G) where
  r x y := ∀ z, P₀.traceLinearMap ((x - y) * z) = 0
  iseqv :=
    { refl := fun x z ↦ by simp
      symm := fun {x y} h z ↦ by
        have h1 := h z
        rw [← neg_sub y x, neg_mul, map_neg, neg_eq_zero] at h1
        exact h1
      trans := fun {x y z} h₁ h₂ w ↦ by
        have hsplit : x - z = (x - y) + (y - z) := by abel
        rw [hsplit, add_mul, map_add, h₁ w, h₂ w, add_zero] }
  add' := fun {a₁ a₂ b₁ b₂} h₁ h₂ z ↦ by
    have hsplit : (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := by abel
    rw [hsplit, add_mul, map_add, h₁ z, h₂ z, add_zero]
  mul' := fun {a₁ a₂ b₁ b₂} h₁ h₂ z ↦ by
    have hT₀ := P₀.isCayleyHamiltonTraceForm_traceLinearMap
    have hsplit : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
      noncomm_ring
    rw [hsplit, add_mul, map_add, mul_assoc, h₁ (b₁ * z), zero_add,
      mul_assoc, hT₀.map_mul_comm a₂ ((b₁ - b₂) * z), mul_assoc, h₂ (z * a₂)]

/-- Given a locally constant geometrically irreducible pseudorepresentation `P₀ : Pseudorep G k`
over a finite field `k` with `2 ≠ 0`, reconstruct a surjective algebra homomorphism
`φ : MonoidAlgebra k G →ₐ[k] Matrix (Fin 2) (Fin 2) k` and a locally constant representation
`ρ₀ : G →* GL (Fin 2) k` satisfying `ofGL2 ρ₀ = P₀` and `φ (of g) = ρ₀ g`. -/
theorem exists_surj_gl2_of_geomIrreducible
    {G k : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [Finite k] (h2 : (2 : k) ≠ 0)
    (P₀ : GaloisDeformation.Pseudorep G k)
    (hP₀_loc : IsLocallyConstant P₀.trace)
    (hP₀_irred : ¬ ∃ χ₁ χ₂ : G →* (AlgebraicClosure k)ˣ,
      P₀.map (algebraMap k (AlgebraicClosure k)) =
        GaloisDeformation.Pseudorep.ofCharacters
          ((Units.coeHom (AlgebraicClosure k)).comp χ₁)
          ((Units.coeHom (AlgebraicClosure k)).comp χ₂)) :
    ∃ (φ : MonoidAlgebra k G →ₐ[k] Matrix (Fin 2) (Fin 2) k)
      (ρ₀ : G →* GL (Fin 2) k),
      Function.Surjective φ ∧
      IsLocallyConstant ρ₀ ∧
      (∀ g : G, φ (MonoidAlgebra.of k G g) = (ρ₀ g : Matrix (Fin 2) (Fin 2) k)) ∧
      GaloisDeformation.Pseudorep.ofGL2 ρ₀ = P₀ := by
  have hT₀ := P₀.isCayleyHamiltonTraceForm_traceLinearMap
  let c := radicalCon P₀
  let A := c.Quotient
  let π : MonoidAlgebra k G →ₐ[k] A := c.mkₐ k
  have hπ_surj : Function.Surjective π := c.mkₐ_surjective
  -- Descend `P₀.traceLinearMap` to a nondegenerate Cayley-Hamilton trace form on `A`.
  have hT_wd (x y : MonoidAlgebra k G) (h : c x y) :
      P₀.traceLinearMap x = P₀.traceLinearMap y := by
    have h1 := h 1
    rw [mul_one, map_sub, sub_eq_zero] at h1
    exact h1
  let T : A →ₗ[k] k :=
    { toFun := Quotient.lift P₀.traceLinearMap hT_wd
      map_add' := fun a b ↦ by
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        exact map_add P₀.traceLinearMap _ _
      map_smul' := fun r a ↦ by
        induction a using Quotient.inductionOn with
        | h x =>
          change P₀.traceLinearMap (r • x) = r * P₀.traceLinearMap x
          rw [map_smul, smul_eq_mul] }
  have hTπ (x : MonoidAlgebra k G) : T (π x) = P₀.traceLinearMap x := rfl
  have hT_nondeg (a : A) (ha : ∀ b : A, T (a * b) = 0) : a = 0 := by
    induction a using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      intro z
      rw [sub_zero]
      exact ha (π z)
  have hT : GaloisDeformation.IsCayleyHamiltonTraceForm k T :=
    { map_one := hT₀.map_one
      map_mul_comm := fun a b ↦ by
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        exact hT₀.map_mul_comm _ _
      map_trilinear := fun a b d ↦ by
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        induction d using Quotient.inductionOn
        exact hT₀.map_trilinear _ _ _ }
  -- Quadratic Cayley-Hamilton identity in `A`.
  have hCH (x : A) :
      x * x - T x • x + ((2 : k)⁻¹ * (T x ^ 2 - T (x * x))) • (1 : A) = 0 := by
    apply hT_nondeg
    intro z
    have htri := hT.map_trilinear x x z
    have hcyc : T (x * z * x) = T (x * x * z) := by
      rw [hT.map_mul_comm (x * z) x, ← mul_assoc]
    rw [hcyc] at htri
    simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, map_add, map_sub, LinearMap.map_smul,
      smul_eq_mul]
    have h2' : (2 : k) * (T (x * x * z) - T x * T (x * z) +
        (2 : k)⁻¹ * (T x ^ 2 - T (x * x)) * T z) = 0 := by
      have hinv : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
      calc (2 : k) * (T (x * x * z) - T x * T (x * z) +
            (2 : k)⁻¹ * (T x ^ 2 - T (x * x)) * T z)
          = 2 * T (x * x * z) - 2 * T x * T (x * z) +
              ((2 : k) * (2 : k)⁻¹) * (T x ^ 2 - T (x * x)) * T z := by ring
        _ = 2 * T (x * x * z) - 2 * T x * T (x * z) + (T x ^ 2 - T (x * x)) * T z := by
              rw [hinv, one_mul]
        _ = 0 := by linear_combination htri
    exact (mul_eq_zero.mp h2').resolve_left h2
  have hsq_ker (u : A) (hu : T u = 0) : u * u = ((2 : k)⁻¹ * T (u * u)) • (1 : A) := by
    have h := hCH u
    rw [hu, zero_smul, sub_zero, zero_pow two_ne_zero, zero_sub, mul_neg, neg_smul,
      ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have hanticomm_ker (u v : A) (hu : T u = 0) (hv : T v = 0) :
      u * v + v * u = T (u * v) • (1 : A) := by
    have huv : T (u + v) = 0 := by rw [map_add, hu, hv, add_zero]
    have h1 := hsq_ker (u + v) huv
    have h2u := hsq_ker u hu
    have h2v := hsq_ker v hv
    have hmul : (u + v) * (u + v) = u * u + v * v + (u * v + v * u) := by noncomm_ring
    have hTmul : T ((u + v) * (u + v)) = T (u * u) + T (v * v) + 2 * T (u * v) := by
      rw [hmul, map_add, map_add, map_add, hT.map_mul_comm v u]; ring
    have hsc :
        (2 : k)⁻¹ * (T (u * u) + T (v * v) + 2 * T (u * v)) =
          (2 : k)⁻¹ * T (u * u) + (2 : k)⁻¹ * T (v * v) + T (u * v) := by
      have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      calc (2 : k)⁻¹ * (T (u * u) + T (v * v) + 2 * T (u * v))
          = (2 : k)⁻¹ * T (u * u) + (2 : k)⁻¹ * T (v * v) +
              ((2 : k)⁻¹ * 2) * T (u * v) := by ring
        _ = (2 : k)⁻¹ * T (u * u) + (2 : k)⁻¹ * T (v * v) + T (u * v) := by rw [hinv, one_mul]
    conv_lhs at h1 => rw [hmul, h2u, h2v]
    conv_rhs at h1 => rw [hTmul, hsc, add_smul, add_smul]
    have hsub := congrArg (fun x ↦ x - (((2 : k)⁻¹ * T (u * u)) • (1 : A) +
      ((2 : k)⁻¹ * T (v * v)) • (1 : A))) h1
    simpa [add_sub_cancel_left] using hsub
  -- Show `A` is noncommutative on `ker T`.
  have hnoncomm : ∃ u v : A, T u = 0 ∧ T v = 0 ∧ u * v ≠ v * u := by
    by_contra hcomm
    push Not at hcomm
    -- First check whether `ker T = 0`.
    by_cases hker0 : ∀ u : A, T u = 0 → u = 0
    · have hsc (x : A) : x = ((2 : k)⁻¹ * T x) • (1 : A) := by
        have h0 : T (x - ((2 : k)⁻¹ * T x) • (1 : A)) = 0 := by
          rw [map_sub, map_smul, hT.map_one, smul_eq_mul]
          have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
          calc T x - (2 : k)⁻¹ * T x * 2 = T x - ((2 : k)⁻¹ * 2) * T x := by ring
            _ = 0 := by rw [hinv, one_mul, sub_self]
        exact sub_eq_zero.mp (hker0 _ h0)
      have h1ne : (1 : A) ≠ 0 := fun h ↦ h2 (by rw [← hT.map_one, h, map_zero])
      let χ : G →* (AlgebraicClosure k)ˣ :=
        MonoidHom.toHomUnits
          { toFun := fun g ↦ algebraMap k (AlgebraicClosure k) ((2 : k)⁻¹ * P₀.trace g)
            map_one' := by
              rw [P₀.trace_one, inv_mul_cancel₀ h2, map_one]
            map_mul' := fun g h ↦ by
              rw [← map_mul]
              congr 1
              have hprod :
                  π (MonoidAlgebra.of k G (g * h)) =
                    π (MonoidAlgebra.of k G g) * π (MonoidAlgebra.of k G h) := by
                rw [map_mul, map_mul]
              rw [hsc (π (MonoidAlgebra.of k G (g * h))), hsc (π (MonoidAlgebra.of k G g)),
                hsc (π (MonoidAlgebra.of k G h)), smul_mul_smul_comm, one_mul] at hprod
              have hdiff := congrArg T hprod
              simp only [map_smul, hT.map_one, smul_eq_mul, hTπ, P₀.traceLinearMap_of] at hdiff
              exact mul_right_cancel₀ h2 hdiff }
      apply hP₀_irred
      refine ⟨χ, χ, ?_⟩
      refine GaloisDeformation.Pseudorep.ext (funext fun g ↦ ?_) (MonoidHom.ext fun g ↦ ?_)
      · change algebraMap k (AlgebraicClosure k) (P₀.trace g) =
          algebraMap k (AlgebraicClosure k) ((2 : k)⁻¹ * P₀.trace g) +
            algebraMap k (AlgebraicClosure k) ((2 : k)⁻¹ * P₀.trace g)
        rw [← map_add]
        congr 1
        have hinv : 2 * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
        calc P₀.trace g = (2 * (2 : k)⁻¹) * P₀.trace g := by rw [hinv, one_mul]
          _ = (2 : k)⁻¹ * P₀.trace g + (2 : k)⁻¹ * P₀.trace g := by ring
      · change algebraMap k (AlgebraicClosure k) (P₀.det g) =
          algebraMap k (AlgebraicClosure k) ((2 : k)⁻¹ * P₀.trace g) *
            algebraMap k (AlgebraicClosure k) ((2 : k)⁻¹ * P₀.trace g)
        rw [← map_mul]
        congr 1
        have hsq_g : P₀.trace (g * g) = (2 : k)⁻¹ * P₀.trace g ^ 2 := by
          have hm : π (MonoidAlgebra.of k G (g * g)) =
              (((2 : k)⁻¹ * P₀.trace g) * ((2 : k)⁻¹ * P₀.trace g)) • (1 : A) := by
            rw [map_mul, map_mul]
            conv_lhs =>
              rw [hsc (π (MonoidAlgebra.of k G g)), hTπ, P₀.traceLinearMap_of]
            rw [smul_mul_smul_comm, one_mul]
          have h1 := congrArg T hm
          simp only [map_smul, hT.map_one, smul_eq_mul, hTπ, P₀.traceLinearMap_of] at h1
          have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
          calc P₀.trace (g * g)
              = (2 : k)⁻¹ * P₀.trace g * ((2 : k)⁻¹ * P₀.trace g) * 2 := h1
            _ = ((2 : k)⁻¹ * 2) * ((2 : k)⁻¹ * P₀.trace g ^ 2) := by ring
            _ = (2 : k)⁻¹ * P₀.trace g ^ 2 := by rw [hinv, one_mul]
        have hdet := P₀.two_mul_det g
        rw [pow_two g, hsq_g] at hdet
        have h2eq : (2 : k) * P₀.det g =
            (2 : k) * (((2 : k)⁻¹ * P₀.trace g) * ((2 : k)⁻¹ * P₀.trace g)) := by
          have hinv : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
          calc (2 : k) * P₀.det g = P₀.trace g ^ 2 - (2 : k)⁻¹ * P₀.trace g ^ 2 := hdet
            _ = (1 - (2 : k)⁻¹) * P₀.trace g ^ 2 := by ring
            _ = ((2 : k) * (2 : k)⁻¹ - (2 : k)⁻¹) * P₀.trace g ^ 2 := by rw [hinv]
            _ = (2 : k)⁻¹ * P₀.trace g ^ 2 := by ring
            _ = ((2 : k) * (2 : k)⁻¹) * ((2 : k)⁻¹ * P₀.trace g ^ 2) := by
              rw [hinv, one_mul]
            _ = (2 : k) * (((2 : k)⁻¹ * P₀.trace g) * ((2 : k)⁻¹ * P₀.trace g)) := by ring
        exact mul_left_cancel₀ h2 h2eq
    · -- `ker T ≠ 0` and commutative: `A = k·1 ⊕ k·u` splits over `AlgebraicClosure k`.
      push Not at hker0
      obtain ⟨u₀, hu₀T, hu₀ne⟩ := hker0
      -- Find `u ∈ ker T` with `T (u * u) ≠ 0`.
      have hu_ex : ∃ u : A, T u = 0 ∧ T (u * u) ≠ 0 := by
        have hy_ex : ∃ y : A, T (u₀ * y) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hu₀ne (hT_nondeg u₀ hall)
        obtain ⟨y, hy⟩ := hy_ex
        set v := y - ((2 : k)⁻¹ * T y) • (1 : A)
        have hvT : T v = 0 := by
          simp only [v, map_sub, map_smul, hT.map_one, smul_eq_mul]
          have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
          calc T y - (2 : k)⁻¹ * T y * 2 = T y - ((2 : k)⁻¹ * 2) * T y := by ring
            _ = 0 := by rw [hinv, one_mul, sub_self]
        have huv : T (u₀ * v) ≠ 0 := by
          simp only [v, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, hu₀T, smul_zero,
            sub_zero]
          exact hy
        by_cases h1 : T (u₀ * u₀) ≠ 0
        · exact ⟨u₀, hu₀T, h1⟩
        · by_cases h2' : T (v * v) ≠ 0
          · exact ⟨v, hvT, h2'⟩
          · push Not at h1 h2'
            refine ⟨u₀ + v, by rw [map_add, hu₀T, hvT, add_zero], ?_⟩
            have hsum : T ((u₀ + v) * (u₀ + v)) = 2 * T (u₀ * v) := by
              rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, h1, h2',
                hT.map_mul_comm v u₀]
              ring
            rw [hsum]
            exact mul_ne_zero h2 huv
      obtain ⟨u, huT, hu2⟩ := hu_ex
      set c₀ : k := (2 : k)⁻¹ * T (u * u)
      have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero h2) hu2
      have husq : u * u = c₀ • (1 : A) := hsq_ker u huT
      -- Every `x : A` lies in `k·1 + k·u`.
      have hspan (x : A) :
          x = ((2 : k)⁻¹ * T x) • (1 : A) + ((2 * c₀)⁻¹ * T (x * u)) • u := by
        set w := x - ((2 : k)⁻¹ * T x) • (1 : A) - ((2 * c₀)⁻¹ * T (x * u)) • u
        have hwT : T w = 0 := by
          simp only [w, map_sub, map_smul, hT.map_one, huT, smul_eq_mul, mul_zero, sub_zero]
          have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
          calc T x - (2 : k)⁻¹ * T x * 2 = T x - ((2 : k)⁻¹ * 2) * T x := by ring
            _ = 0 := by rw [hinv, one_mul, sub_self]
        have hwu : T (w * u) = 0 := by
          simp only [w, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, huT, smul_eq_mul,
            mul_zero, sub_zero]
          have hTu2 : T (u * u) = 2 * c₀ := by
            simp only [c₀]
            rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
          rw [hTu2]
          have h2c : 2 * c₀ ≠ 0 := mul_ne_zero h2 hc₀
          have hinv : (2 * c₀)⁻¹ * (2 * c₀) = 1 := inv_mul_cancel₀ h2c
          calc T (x * u) - (2 * c₀)⁻¹ * T (x * u) * (2 * c₀)
              = T (x * u) - ((2 * c₀)⁻¹ * (2 * c₀)) * T (x * u) := by ring
            _ = 0 := by rw [hinv, one_mul, sub_self]
        have huw0 : u * w = 0 := by
          have hanti := hanticomm_ker u w huT hwT
          rw [← hcomm u w huT hwT, hT.map_mul_comm u w, hwu, zero_smul, ← two_smul k] at hanti
          have h2inv := congrArg ((2 : k)⁻¹ • ·) hanti
          simpa [smul_smul, inv_mul_cancel₀ h2] using h2inv
        have hw0 : w = 0 := by
          have hcw : c₀ • w = 0 := by
            calc c₀ • w = (c₀ • (1 : A)) * w := by rw [smul_mul_assoc, one_mul]
              _ = (u * u) * w := by rw [husq]
              _ = u * (u * w) := by rw [mul_assoc]
              _ = 0 := by rw [huw0, mul_zero]
          have hinv := congrArg (c₀⁻¹ • ·) hcw
          simpa [smul_smul, inv_mul_cancel₀ hc₀] using hinv
        have hsub :
            x - (((2 : k)⁻¹ * T x) • (1 : A) + ((2 * c₀)⁻¹ * T (x * u)) • u) = 0 := by
          have :
              x - (((2 : k)⁻¹ * T x) • (1 : A) + ((2 * c₀)⁻¹ * T (x * u)) • u) = w := by
            simp only [w]; abel
          rw [this, hw0]
        exact sub_eq_zero.mp hsub
      -- Split `X^2 - c₀` in `AlgebraicClosure k`.
      set K := AlgebraicClosure k
      have hroot : ∃ α : K, α ^ 2 = algebraMap k K c₀ := by
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 -
          Polynomial.C (algebraMap k K c₀)) (by
            rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]
            exact ne_of_gt (by decide : (0 : WithBot ℕ) < 2))
        refine ⟨α, ?_⟩
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hα
        exact hα
      obtain ⟨α, hα⟩ := hroot
      have hmul_coord (x y : A) :
          (2 : k)⁻¹ * T (x * y) =
            ((2 : k)⁻¹ * T x) * ((2 : k)⁻¹ * T y) +
              c₀ * (((2 * c₀)⁻¹ * T (x * u)) * ((2 * c₀)⁻¹ * T (y * u))) ∧
          (2 * c₀)⁻¹ * T ((x * y) * u) =
            ((2 : k)⁻¹ * T x) * ((2 * c₀)⁻¹ * T (y * u)) +
              ((2 * c₀)⁻¹ * T (x * u)) * ((2 : k)⁻¹ * T y) := by
        set ax := (2 : k)⁻¹ * T x
        set bx := (2 * c₀)⁻¹ * T (x * u)
        set ay := (2 : k)⁻¹ * T y
        set by' := (2 * c₀)⁻¹ * T (y * u)
        have hxy : x * y = (ax * ay + c₀ * (bx * by')) • (1 : A) +
            (ax * by' + bx * ay) • u := by
          conv_lhs => rw [hspan x, hspan y]
          simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, husq, smul_smul]
          rw [mul_comm (bx * by') c₀, add_smul, add_smul]
          abel
        have h1 : T (x * y) = 2 * (ax * ay + c₀ * (bx * by')) := by
          rw [hxy, map_add, map_smul, map_smul, hT.map_one, huT, smul_eq_mul, smul_eq_mul,
            mul_zero, add_zero]
          ring
        have h2u : T ((x * y) * u) = (2 * c₀) * (ax * by' + bx * ay) := by
          rw [hxy, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, husq, smul_smul,
            map_add, map_smul, map_smul, huT, hT.map_one, smul_eq_mul, smul_eq_mul, mul_zero,
            zero_add]
          ring
        have h2c : 2 * c₀ ≠ 0 := mul_ne_zero h2 hc₀
        exact ⟨by rw [h1, ← mul_assoc, inv_mul_cancel₀ h2, one_mul],
          by rw [h2u, ← mul_assoc, inv_mul_cancel₀ h2c, one_mul]⟩
      let ψ₁ : A →* K :=
        { toFun := fun x ↦ algebraMap k K ((2 : k)⁻¹ * T x) +
            algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) * α
          map_one' := by
            rw [hT.map_one, one_mul, huT, mul_zero, inv_mul_cancel₀ h2, map_one, map_zero,
              zero_mul, add_zero]
          map_mul' := fun x y ↦ by
            obtain ⟨hm1, hm2⟩ := hmul_coord x y
            have h1 : algebraMap k K ((2 : k)⁻¹ * T (x * y)) =
                algebraMap k K ((2 : k)⁻¹ * T x) * algebraMap k K ((2 : k)⁻¹ * T y) +
                algebraMap k K c₀ * algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) *
                  algebraMap k K ((2 * c₀)⁻¹ * T (y * u)) := by
              simp only [hm1, map_add, map_mul]; ring
            have h2' : algebraMap k K ((2 * c₀)⁻¹ * T (x * y * u)) =
                algebraMap k K ((2 : k)⁻¹ * T x) * algebraMap k K ((2 * c₀)⁻¹ * T (y * u)) +
                algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) *
                  algebraMap k K ((2 : k)⁻¹ * T y) := by
              simp only [hm2, map_add, map_mul]
            rw [h1, h2']
            linear_combination
              -(algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) *
                algebraMap k K ((2 * c₀)⁻¹ * T (y * u))) * hα }
      let ψ₂ : A →* K :=
        { toFun := fun x ↦ algebraMap k K ((2 : k)⁻¹ * T x) -
            algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) * α
          map_one' := by
            rw [hT.map_one, one_mul, huT, mul_zero, inv_mul_cancel₀ h2, map_one, map_zero,
              zero_mul, sub_zero]
          map_mul' := fun x y ↦ by
            obtain ⟨hm1, hm2⟩ := hmul_coord x y
            have h1 : algebraMap k K ((2 : k)⁻¹ * T (x * y)) =
                algebraMap k K ((2 : k)⁻¹ * T x) * algebraMap k K ((2 : k)⁻¹ * T y) +
                algebraMap k K c₀ * algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) *
                  algebraMap k K ((2 * c₀)⁻¹ * T (y * u)) := by
              simp only [hm1, map_add, map_mul]; ring
            have h2' : algebraMap k K ((2 * c₀)⁻¹ * T (x * y * u)) =
                algebraMap k K ((2 : k)⁻¹ * T x) * algebraMap k K ((2 * c₀)⁻¹ * T (y * u)) +
                algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) *
                  algebraMap k K ((2 : k)⁻¹ * T y) := by
              simp only [hm2, map_add, map_mul]
            rw [h1, h2']
            linear_combination
              -(algebraMap k K ((2 * c₀)⁻¹ * T (x * u)) *
                algebraMap k K ((2 * c₀)⁻¹ * T (y * u))) * hα }
      let χ₁ : G →* Kˣ :=
        (ψ₁.comp (π.toRingHom.toMonoidHom.comp (MonoidAlgebra.of k G))).toHomUnits
      let χ₂ : G →* Kˣ :=
        (ψ₂.comp (π.toRingHom.toMonoidHom.comp (MonoidAlgebra.of k G))).toHomUnits
      apply hP₀_irred
      refine ⟨χ₁, χ₂, ?_⟩
      refine GaloisDeformation.Pseudorep.ext (funext fun g ↦ ?_) (MonoidHom.ext fun g ↦ ?_)
      · change algebraMap k K (P₀.trace g) =
          (algebraMap k K ((2 : k)⁻¹ * T (π (MonoidAlgebra.of k G g))) +
              algebraMap k K ((2 * c₀)⁻¹ * T (π (MonoidAlgebra.of k G g) * u)) * α) +
            (algebraMap k K ((2 : k)⁻¹ * T (π (MonoidAlgebra.of k G g))) -
              algebraMap k K ((2 * c₀)⁻¹ * T (π (MonoidAlgebra.of k G g) * u)) * α)
        rw [hTπ, P₀.traceLinearMap_of]
        have hinv : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
        have hsum : algebraMap k K ((2 : k)⁻¹ * P₀.trace g) +
            algebraMap k K ((2 : k)⁻¹ * P₀.trace g) = algebraMap k K (P₀.trace g) := by
          rw [← map_add]
          congr 1
          calc (2 : k)⁻¹ * P₀.trace g + (2 : k)⁻¹ * P₀.trace g
              = ((2 : k) * (2 : k)⁻¹) * P₀.trace g := by ring
            _ = P₀.trace g := by rw [hinv, one_mul]
        linear_combination -hsum
      · set xg := π (MonoidAlgebra.of k G g)
        change algebraMap k K (P₀.det g) =
          (algebraMap k K ((2 : k)⁻¹ * T xg) +
              algebraMap k K ((2 * c₀)⁻¹ * T (xg * u)) * α) *
            (algebraMap k K ((2 : k)⁻¹ * T xg) -
              algebraMap k K ((2 * c₀)⁻¹ * T (xg * u)) * α)
        have hsq_coord := (hmul_coord xg xg).1
        have hTxg : T xg = P₀.trace g := P₀.traceLinearMap_of g
        have hTxg2 : T (xg * xg) = P₀.trace (g ^ 2) := by
          rw [sq, ← map_mul, ← map_mul, hTπ, P₀.traceLinearMap_of]
        have hdet := P₀.two_mul_det g
        have hdet_eq : P₀.det g =
            ((2 : k)⁻¹ * T xg) ^ 2 - c₀ * ((2 * c₀)⁻¹ * T (xg * u)) ^ 2 := by
          have h2eq : (2 : k) * P₀.det g =
              (2 : k) *
                (((2 : k)⁻¹ * T xg) ^ 2 - c₀ * ((2 * c₀)⁻¹ * T (xg * u)) ^ 2) := by
            have hinv : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
            have h2sq : T (xg * xg) = 2 * (((2 : k)⁻¹ * T xg) ^ 2 +
                c₀ * ((2 * c₀)⁻¹ * T (xg * u)) ^ 2) := by
              have h1 := congrArg (2 * ·) hsq_coord
              rw [← mul_assoc, hinv, one_mul] at h1
              simpa [sq] using h1
            rw [hdet, ← hTxg, ← hTxg2, h2sq]
            calc T xg ^ 2 -
                  2 * (((2 : k)⁻¹ * T xg) ^ 2 + c₀ * ((2 * c₀)⁻¹ * T (xg * u)) ^ 2)
                = ((2 : k) * (2 : k)⁻¹) ^ 2 * T xg ^ 2 -
                    2 * ((2 : k)⁻¹ * T xg) ^ 2 -
                    2 * (c₀ * ((2 * c₀)⁻¹ * T (xg * u)) ^ 2) := by
                  rw [hinv, one_pow, one_mul]; ring
              _ = 2 * (((2 : k)⁻¹ * T xg) ^ 2 -
                    c₀ * ((2 * c₀)⁻¹ * T (xg * u)) ^ 2) := by ring
          exact mul_left_cancel₀ h2 h2eq
        have hdet_K : algebraMap k K (P₀.det g) =
            algebraMap k K ((2 : k)⁻¹ * T xg) ^ 2 -
            algebraMap k K c₀ * algebraMap k K ((2 * c₀)⁻¹ * T (xg * u)) ^ 2 := by
          simp only [hdet_eq, map_sub, map_pow, map_mul]
        rw [hdet_K]
        linear_combination algebraMap k K ((2 * c₀)⁻¹ * T (xg * u)) ^ 2 * hα
  -- Now `A` is noncommutative; find anticommuting `u, v ∈ ker T` with `u² = a·1, v² = b·1`.
  obtain ⟨u₁, v₁, hu₁T, hv₁T, hne_comm⟩ := hnoncomm
  have hu_ex : ∃ u : A, T u = 0 ∧ T (u * u) ≠ 0 := by
    have hu₁ne : u₁ ≠ 0 := fun h ↦ hne_comm (by simp [h])
    have hy_ex : ∃ y : A, T (u₁ * y) ≠ 0 := by
      by_contra hall; push Not at hall; exact hu₁ne (hT_nondeg u₁ hall)
    obtain ⟨y, hy⟩ := hy_ex
    set w := y - ((2 : k)⁻¹ * T y) • (1 : A)
    have hwT : T w = 0 := by
      simp only [w, map_sub, map_smul, hT.map_one, smul_eq_mul]
      have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      calc T y - (2 : k)⁻¹ * T y * 2 = T y - ((2 : k)⁻¹ * 2) * T y := by ring
        _ = 0 := by rw [hinv, one_mul, sub_self]
    have huw : T (u₁ * w) ≠ 0 := by
      simpa only [w, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, hu₁T, smul_zero,
        sub_zero] using hy
    by_cases h1 : T (u₁ * u₁) ≠ 0
    · exact ⟨u₁, hu₁T, h1⟩
    · by_cases h2' : T (w * w) ≠ 0
      · exact ⟨w, hwT, h2'⟩
      · push Not at h1 h2'
        refine ⟨u₁ + w, by rw [map_add, hu₁T, hwT, add_zero], ?_⟩
        have hsum : T ((u₁ + w) * (u₁ + w)) = 2 * T (u₁ * w) := by
          rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, h1, h2',
            hT.map_mul_comm w u₁]; ring
        rw [hsum]
        exact mul_ne_zero h2 huw
  obtain ⟨u, huT, hu2⟩ := hu_ex
  set a : k := (2 : k)⁻¹ * T (u * u)
  have ha : a ≠ 0 := mul_ne_zero (inv_ne_zero h2) hu2
  have husq : u * u = a • (1 : A) := hsq_ker u huT
  have hTu2 : T (u * u) = 2 * a := by
    simp only [a]; rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  -- Find `v₀ ≠ 0` in `ker T` orthogonal to `u`.
  have hv₀_ex : ∃ v₀ : A, T v₀ = 0 ∧ T (u * v₀) = 0 ∧ v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmult (x : A) (hx : T x = 0) : x = ((2 * a)⁻¹ * T (u * x)) • u := by
      set r := x - ((2 * a)⁻¹ * T (u * x)) • u
      have hrT : T r = 0 := by simp [r, hx, huT]
      have hru : T (u * r) = 0 := by
        simp only [r, mul_sub, mul_smul_comm, map_sub, map_smul, hTu2, smul_eq_mul]
        have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
        have hinv : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ h2a
        calc T (u * x) - (2 * a)⁻¹ * T (u * x) * (2 * a)
            = T (u * x) - ((2 * a)⁻¹ * (2 * a)) * T (u * x) := by ring
          _ = 0 := by rw [hinv, one_mul, sub_self]
      exact sub_eq_zero.mp (hall r hrT hru)
    apply hne_comm
    rw [hmult u₁ hu₁T, hmult v₁ hv₁T, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]
  obtain ⟨v₀, hv₀T, hv₀u, hv₀ne⟩ := hv₀_ex
  -- Find `v ∈ ker T` orthogonal to `u` with `T (v * v) ≠ 0`.
  have hv_ex : ∃ v : A, T v = 0 ∧ T (u * v) = 0 ∧ T (v * v) ≠ 0 := by
    have hy_ex : ∃ y : A, T (v₀ * y) ≠ 0 := by
      by_contra hall; push Not at hall; exact hv₀ne (hT_nondeg v₀ hall)
    obtain ⟨y, hy⟩ := hy_ex
    set y' := y - ((2 : k)⁻¹ * T y) • (1 : A) - ((2 * a)⁻¹ * T (u * y)) • u
    have hy'T : T y' = 0 := by
      simp only [y', map_sub, map_smul, hT.map_one, huT, smul_eq_mul, mul_zero, sub_zero]
      have hinv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      calc T y - (2 : k)⁻¹ * T y * 2 = T y - ((2 : k)⁻¹ * 2) * T y := by ring
        _ = 0 := by rw [hinv, one_mul, sub_self]
    have hy'u : T (u * y') = 0 := by
      simp only [y', mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, huT, hTu2, smul_eq_mul,
        mul_zero, sub_zero]
      have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
      have hinv : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ h2a
      calc T (u * y) - (2 * a)⁻¹ * T (u * y) * (2 * a)
          = T (u * y) - ((2 * a)⁻¹ * (2 * a)) * T (u * y) := by ring
        _ = 0 := by rw [hinv, one_mul, sub_self]
    have hv₀y' : T (v₀ * y') ≠ 0 := by
      simp only [y', mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, hv₀T,
        hT.map_mul_comm v₀ u, hv₀u, smul_zero, sub_zero]
      exact hy
    by_cases h1 : T (v₀ * v₀) ≠ 0
    · exact ⟨v₀, hv₀T, hv₀u, h1⟩
    · by_cases h2' : T (y' * y') ≠ 0
      · exact ⟨y', hy'T, hy'u, h2'⟩
      · push Not at h1 h2'
        refine ⟨v₀ + y', by rw [map_add, hv₀T, hy'T, add_zero],
          by rw [mul_add, map_add, hv₀u, hy'u, add_zero], ?_⟩
        have hsum : T ((v₀ + y') * (v₀ + y')) = 2 * T (v₀ * y') := by
          rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, h1, h2',
            hT.map_mul_comm y' v₀]; ring
        rw [hsum]
        exact mul_ne_zero h2 hv₀y'
  obtain ⟨v, hvT, hvu, hv2⟩ := hv_ex
  set b : k := (2 : k)⁻¹ * T (v * v)
  have hb : b ≠ 0 := mul_ne_zero (inv_ne_zero h2) hv2
  have hvsq : v * v = b • (1 : A) := hsq_ker v hvT
  have huv_anti : u * v = -(v * u) := by
    have h := hanticomm_ker u v huT hvT
    rw [hvu, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  -- Solve `a * x^2 + b * y^2 = 1` over the finite field `k`.
  obtain ⟨x, y, hxy⟩ := exists_sum_sq_eq_one ha hb
  set z : A := x • u + y • v
  have hzT : T z = 0 := by simp [z, huT, hvT]
  have hzsq : z * z = 1 := by
    have hcalc :
        z * z = (x * x) • (u * u) + (y * y) • (v * v) + (x * y) • (u * v + v * u) := by
      simp only [z, add_mul, mul_add, smul_mul_smul_comm, smul_add]
      rw [mul_comm y x]
      abel
    rw [hcalc, husq, hvsq, hanticomm_ker u v huT hvT, hvu, zero_smul, smul_zero, add_zero,
      smul_smul, smul_smul, ← add_smul]
    have hcoeff : x * x * a + y * y * b = 1 := by linear_combination hxy
    rw [hcoeff, one_smul]
  set e : A := (2 : k)⁻¹ • (1 + z)
  have he : IsIdempotentElem e := by
    rw [isIdempotentElem_iff]
    simp only [e, smul_mul_smul_comm]
    have h1z : (1 + z) * (1 + z) = (2 : k) • (1 + z) := by
      calc (1 + z) * (1 + z) = 1 + z + z + z * z := by noncomm_ring
        _ = 1 + z + z + 1 := by rw [hzsq]
        _ = (1 + z) + (1 + z) := by abel
        _ = (2 : k) • (1 + z) := by rw [two_smul]
    rw [h1z, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have he1 : T e = 1 := by
    simp only [e, map_smul, map_add, hT.map_one, hzT, add_zero, smul_eq_mul, inv_mul_cancel₀ h2]
  -- `w := u * v` anticommutes with `z` and gives `cornerPairing T e w w = -(a * b) ≠ 0`.
  set w : A := u * v
  have hzw : z * w = -(w * z) := by
    have h1 : u * (u * v) = a • v := by rw [← mul_assoc, husq, smul_mul_assoc, one_mul]
    have hvu : v * u = -(u * v) := by
      calc v * u = -(-(v * u)) := (neg_neg _).symm
        _ = -(u * v) := congrArg Neg.neg huv_anti.symm
    have hv_left : v * (u * v) = -(b • u) := by
      rw [← mul_assoc, hvu, neg_mul, mul_assoc, hvsq, mul_smul_comm, mul_one]
    have hv_right : (u * v) * v = b • u := by rw [mul_assoc, hvsq, mul_smul_comm, mul_one]
    have h2'' : (u * v) * u = -(a • v) := by
      rw [mul_assoc, hvu, mul_neg, ← mul_assoc, husq, smul_mul_assoc, one_mul]
    calc z * w = x • (u * (u * v)) + y • (v * (u * v)) := by
          simp only [z, w, add_mul, smul_mul_assoc]
      _ = x • (a • v) + y • (-(b • u)) := by rw [h1, hv_left]
      _ = -(x • (-(a • v)) + y • (b • u)) := by simp only [smul_neg]; abel
      _ = -(x • ((u * v) * u) + y • ((u * v) * v)) := by rw [h2'', hv_right]
      _ = -(w * z) := by simp only [z, w, mul_add, mul_smul_comm]
  have hwsq : w * w = (-(a * b)) • (1 : A) := by
    have hvu : v * u = -(u * v) := by
      calc v * u = -(-(v * u)) := (neg_neg _).symm
        _ = -(u * v) := congrArg Neg.neg huv_anti.symm
    calc w * w = u * (v * u) * v := by simp only [w, mul_assoc]
      _ = u * (-(u * v)) * v := by rw [hvu]
      _ = -((u * u) * (v * v)) := by noncomm_ring
      _ = -((a • (1 : A)) * (b • (1 : A))) := by rw [husq, hvsq]
      _ = (-(a * b)) • (1 : A) := by rw [smul_mul_smul_comm, one_mul, neg_smul]
  have hwe : w * (1 - e) = e * w := by
    have h1e : 1 - e = (2 : k)⁻¹ • (1 - z) := by
      have h1 : (1 : A) = (2 : k)⁻¹ • ((1 : A) + 1) := by
        rw [← two_smul k (1 : A), smul_smul, inv_mul_cancel₀ h2, one_smul]
      nth_rw 1 [h1]
      rw [← smul_sub]
      congr 1
      abel
    rw [h1e, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_sub, add_mul, mul_one, one_mul, hzw]
    abel
  have hpair : GaloisDeformation.cornerPairing T e w w = -(a * b) := by
    rw [GaloisDeformation.cornerPairing_apply]
    have hprod : e * w * (1 - e) * w = (e * e) * (w * w) := by
      calc e * w * (1 - e) * w = e * (w * (1 - e)) * w := by noncomm_ring
        _ = e * (e * w) * w := by rw [hwe]
        _ = (e * e) * (w * w) := by noncomm_ring
    rw [hprod, he.eq, hwsq, mul_smul_comm, mul_one, map_smul, he1, smul_eq_mul, mul_one]
  have hu₀ : IsUnit (GaloisDeformation.cornerPairing T e w w) := by
    rw [hpair]
    exact (neg_ne_zero.mpr (mul_ne_zero ha hb)).isUnit
  -- Build the matrix algebra hom `Φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k`.
  set Φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
    GaloisDeformation.idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀
  set φ : MonoidAlgebra k G →ₐ[k] Matrix (Fin 2) (Fin 2) k := Φ.comp π
  -- Check surjectivity of `Φ` (hence `φ`) by hitting the 4 standard matrix units.
  have hΦ_e : Φ e = Matrix.single 0 0 1 :=
    GaloisDeformation.idempotentMatrixAlgHomOfIsUnit_idem hT he he1 hu₀
  have hΦ_1e : Φ (1 - e) = Matrix.single 1 1 1 := by
    rw [map_sub, map_one, hΦ_e]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hΦ_01 : Φ (e * w * (1 - e)) = Matrix.single 0 1 (-(a * b) * ↑hu₀.unit⁻¹) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Φ, GaloisDeformation.idempotentMatrixAlgHomOfIsUnit_apply, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.single_apply, Fin.zero_eta, Fin.mk_one,
        and_self, and_false, false_and]
    · rw [GaloisDeformation.cornerDiagLeft_apply]
      have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      have hassoc : e * (e * w * (1 - e)) * e = e * e * w * ((1 - e) * e) := by noncomm_ring
      rw [hassoc, h0, mul_zero, map_zero]
    · rw [GaloisDeformation.cornerPairing_apply]
      have he2 : e * (e * w * (1 - e)) * (1 - e) * w = e * w * (1 - e) * w := by
        have h1 : e * (e * w * (1 - e)) = e * w * (1 - e) := by
          rw [← mul_assoc, ← mul_assoc, he.eq]
        rw [h1, mul_assoc (e * w), he.one_sub.eq]
      rw [he2]
      congr 1
      rw [← GaloisDeformation.cornerPairing_apply, hpair]
    · rw [GaloisDeformation.cornerPairing_apply]
      have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      have hassoc : e * w * (1 - e) * (e * w * (1 - e)) =
          e * w * ((1 - e) * e) * w * (1 - e) := by noncomm_ring
      rw [hassoc, h0, mul_zero, zero_mul, zero_mul, map_zero]
    · rw [GaloisDeformation.cornerDiagRight_apply]
      have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      have hassoc : (1 - e) * (e * w * (1 - e)) * (1 - e) =
          ((1 - e) * e) * w * (1 - e) * (1 - e) := by noncomm_ring
      rw [hassoc, h0, zero_mul, zero_mul, zero_mul, map_zero]
  have hΦ_10 : Φ ((1 - e) * w * e) = Matrix.single 1 0 (-(a * b)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Φ, GaloisDeformation.idempotentMatrixAlgHomOfIsUnit_apply, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.single_apply, Fin.zero_eta, Fin.mk_one,
        and_self, and_false, false_and]
    · rw [GaloisDeformation.cornerDiagLeft_apply]
      have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      have hassoc : e * ((1 - e) * w * e) * e = (e * (1 - e)) * w * e * e := by noncomm_ring
      rw [hassoc, h0, zero_mul, zero_mul, zero_mul, map_zero]
    · rw [GaloisDeformation.cornerPairing_apply]
      have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      have hassoc : e * ((1 - e) * w * e) * (1 - e) * w =
          (e * (1 - e)) * w * e * (1 - e) * w := by noncomm_ring
      rw [hassoc, h0, zero_mul, zero_mul, zero_mul, zero_mul, map_zero, zero_mul]
    · rw [GaloisDeformation.cornerPairing_apply]
      have h1 : e * w * (1 - e) * ((1 - e) * w * e) = e * w * (1 - e) * w * e := by
        have h' : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
        calc e * w * (1 - e) * ((1 - e) * w * e)
            = e * w * ((1 - e) * (1 - e)) * w * e := by noncomm_ring
          _ = e * w * (1 - e) * w * e := by rw [h']
      have h2' : e * (e * w * (1 - e) * w) = e * w * (1 - e) * w := by
        calc e * (e * w * (1 - e) * w) = (e * e) * w * (1 - e) * w := by noncomm_ring
          _ = e * w * (1 - e) * w := by rw [he.eq]
      rw [h1, hT.map_mul_comm _ e, h2', ← GaloisDeformation.cornerPairing_apply]
      exact hpair
    · rw [GaloisDeformation.cornerDiagRight_apply]
      have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      have hassoc : (1 - e) * ((1 - e) * w * e) * (1 - e) =
          (1 - e) * (1 - e) * w * (e * (1 - e)) := by noncomm_ring
      rw [hassoc, h0, mul_zero, map_zero]
  have hΦ_surj : Function.Surjective Φ := by
    intro M
    have hcoeff01 : -(a * b) * (↑hu₀.unit⁻¹ : k) = 1 := by
      have hu_eq : (↑hu₀.unit : k) = -(a * b) := hu₀.unit_spec.trans hpair
      rw [← hu_eq]
      exact Units.mul_inv hu₀.unit
    refine ⟨M 0 0 • e + M 0 1 • (e * w * (1 - e)) +
      (M 1 0 * (-(a * b))⁻¹) • ((1 - e) * w * e) + M 1 1 • (1 - e), ?_⟩
    simp only [map_add, map_smul, hΦ_e, hΦ_1e, hΦ_01, hΦ_10, hcoeff01]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp; field_simp [ha, hb]
    · simp
  have hφ_surj : Function.Surjective φ := hΦ_surj.comp hπ_surj
  -- Define `ρ₀ : G →* GL (Fin 2) k` and check `ofGL2 ρ₀ = P₀` and local constancy.
  let ρ₀ : G →* GL (Fin 2) k :=
    (φ.toRingHom.toMonoidHom.comp (MonoidAlgebra.of k G)).toHomUnits
  have hφ_of (g : G) : φ (MonoidAlgebra.of k G g) = (ρ₀ g : Matrix (Fin 2) (Fin 2) k) := rfl
  have hofGL2 : GaloisDeformation.Pseudorep.ofGL2 ρ₀ = P₀ := by
    refine GaloisDeformation.Pseudorep.ext (funext fun g ↦ ?_) (MonoidHom.ext fun g ↦ ?_)
    · change (Φ (π (MonoidAlgebra.of k G g))).trace = P₀.trace g
      rw [GaloisDeformation.trace_idempotentMatrixAlgHomOfIsUnit, hTπ, P₀.traceLinearMap_of]
    · have htr (h : G) : (ρ₀ h : Matrix (Fin 2) (Fin 2) k).trace = P₀.trace h := by
        change (Φ (π (MonoidAlgebra.of k G h))).trace = P₀.trace h
        rw [GaloisDeformation.trace_idempotentMatrixAlgHomOfIsUnit, hTπ, P₀.traceLinearMap_of]
      have hdet_mat := (GaloisDeformation.Pseudorep.ofGL2 ρ₀).two_mul_det g
      have hdet_P₀ := P₀.two_mul_det g
      change (GaloisDeformation.Pseudorep.ofGL2 ρ₀).det g = P₀.det g
      have h2eq :
          (2 : k) * (GaloisDeformation.Pseudorep.ofGL2 ρ₀).det g = (2 : k) * P₀.det g := by
        rw [hdet_mat, hdet_P₀]
        simp only [GaloisDeformation.Pseudorep.ofGL2_trace, htr]
      exact mul_left_cancel₀ h2 h2eq
  -- Local constancy of `ρ₀`: each entry of `Φ(π(of g))` is a finite sum of translates.
  have hρ₀_loc : IsLocallyConstant ρ₀ := by
    obtain ⟨eLift, heLift⟩ := hπ_surj e
    obtain ⟨wLift, hwLift⟩ := hπ_surj w
    have hloc_lin (L₀ R₀ : MonoidAlgebra k G) :
        IsLocallyConstant
          (fun g : G ↦ P₀.traceLinearMap (L₀ * MonoidAlgebra.of k G g * R₀)) := by
      induction L₀ using MonoidAlgebra.induction_on with
      | of l =>
        induction R₀ using MonoidAlgebra.induction_on with
        | of r =>
          have hfun : (fun g : G ↦ P₀.traceLinearMap
              (MonoidAlgebra.of k G l * MonoidAlgebra.of k G g * MonoidAlgebra.of k G r)) =
              (fun g : G ↦ P₀.trace (l * g * r)) := funext fun g ↦ by
            rw [← map_mul, ← map_mul, P₀.traceLinearMap_of]
          rw [hfun]
          exact hP₀_loc.comp_continuous
            ((continuous_const.mul continuous_id).mul continuous_const)
        | add R₁ R₂ hR₁ hR₂ =>
          have hfun : (fun g : G ↦ P₀.traceLinearMap
              (MonoidAlgebra.of k G l * MonoidAlgebra.of k G g * (R₁ + R₂))) =
              (fun g : G ↦
                P₀.traceLinearMap (MonoidAlgebra.of k G l * MonoidAlgebra.of k G g * R₁) +
                P₀.traceLinearMap (MonoidAlgebra.of k G l * MonoidAlgebra.of k G g * R₂)) :=
            funext fun g ↦ by rw [mul_add, map_add]
          rw [hfun]
          exact hR₁.add hR₂
        | smul c R₁ hR₁ =>
          have hfun : (fun g : G ↦ P₀.traceLinearMap
              (MonoidAlgebra.of k G l * MonoidAlgebra.of k G g * (c • R₁))) =
              (fun g : G ↦ c * P₀.traceLinearMap
                (MonoidAlgebra.of k G l * MonoidAlgebra.of k G g * R₁)) :=
            funext fun g ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul]
          rw [hfun]
          exact hR₁.comp (c * ·)
      | add L₁ L₂ hL₁ hL₂ =>
        have hfun :
            (fun g : G ↦ P₀.traceLinearMap ((L₁ + L₂) * MonoidAlgebra.of k G g * R₀)) =
            (fun g : G ↦ P₀.traceLinearMap (L₁ * MonoidAlgebra.of k G g * R₀) +
              P₀.traceLinearMap (L₂ * MonoidAlgebra.of k G g * R₀)) :=
          funext fun g ↦ by rw [add_mul, add_mul, map_add]
        rw [hfun]
        exact hL₁.add hL₂
      | smul c L₁ hL₁ =>
        have hfun :
            (fun g : G ↦ P₀.traceLinearMap ((c • L₁) * MonoidAlgebra.of k G g * R₀)) =
            (fun g : G ↦ c * P₀.traceLinearMap (L₁ * MonoidAlgebra.of k G g * R₀)) :=
          funext fun g ↦ by rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
        rw [hfun]
        exact hL₁.comp (c * ·)
    have hentry_loc (i j : Fin 2) :
        IsLocallyConstant (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) i j) := by
      fin_cases i <;> fin_cases j
      · change IsLocallyConstant (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 0)
        have heq : (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 0) =
            (fun g : G ↦ P₀.traceLinearMap (eLift * MonoidAlgebra.of k G g * eLift)) :=
          funext fun g ↦ by
            rw [← hφ_of]
            change Φ (π (MonoidAlgebra.of k G g)) 0 0 = _
            simp only [Φ, GaloisDeformation.idempotentMatrixAlgHomOfIsUnit_apply, Fin.isValue,
              ↓reduceIte, GaloisDeformation.cornerDiagLeft_apply]
            rw [← heLift, ← map_mul, ← map_mul, hTπ]
        rw [heq]; exact hloc_lin eLift eLift
      · change IsLocallyConstant (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 1)
        have heq : (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 1) =
            (fun g : G ↦
              P₀.traceLinearMap (eLift * MonoidAlgebra.of k G g * ((1 - eLift) * wLift)) *
              (↑hu₀.unit⁻¹ : k)) := funext fun g ↦ by
          rw [← hφ_of]
          change Φ (π (MonoidAlgebra.of k G g)) 0 1 = _
          simp only [Φ, GaloisDeformation.idempotentMatrixAlgHomOfIsUnit_apply, Fin.isValue,
            ↓reduceIte, one_ne_zero, GaloisDeformation.cornerPairing_apply]
          congr 1
          rw [mul_assoc (e * π (MonoidAlgebra.of k G g)), ← heLift, ← hwLift,
            ← map_one π, ← map_sub, ← map_mul, ← map_mul, ← map_mul, hTπ]
        rw [heq]; exact (hloc_lin eLift ((1 - eLift) * wLift)).comp (· * (↑hu₀.unit⁻¹ : k))
      · change IsLocallyConstant (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 0)
        have heq : (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 0) =
            (fun g : G ↦ P₀.traceLinearMap ((eLift * wLift * (1 - eLift)) *
              MonoidAlgebra.of k G g * 1)) :=
          funext fun g ↦ by
            rw [← hφ_of]
            change Φ (π (MonoidAlgebra.of k G g)) 1 0 = _
            simp only [Φ, GaloisDeformation.idempotentMatrixAlgHomOfIsUnit_apply, Fin.isValue,
              ↓reduceIte, one_ne_zero, GaloisDeformation.cornerPairing_apply]
            rw [mul_one, ← heLift, ← hwLift, ← map_one π, ← map_sub, ← map_mul,
              ← map_mul, ← map_mul, hTπ]
        rw [heq]; exact hloc_lin (eLift * wLift * (1 - eLift)) 1
      · change IsLocallyConstant (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 1)
        have heq : (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 1) =
            (fun g : G ↦
              P₀.traceLinearMap ((1 - eLift) * MonoidAlgebra.of k G g * (1 - eLift))) :=
          funext fun g ↦ by
            rw [← hφ_of]
            change Φ (π (MonoidAlgebra.of k G g)) 1 1 = _
            simp only [Φ, GaloisDeformation.idempotentMatrixAlgHomOfIsUnit_apply, Fin.isValue,
              ↓reduceIte, one_ne_zero, GaloisDeformation.cornerDiagRight_apply]
            rw [← heLift, ← map_one π, ← map_sub, ← map_mul, ← map_mul, hTπ]
        rw [heq]; exact hloc_lin (1 - eLift) (1 - eLift)
    have hmat_loc : IsLocallyConstant (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k)) := by
      have h4 : IsLocallyConstant (fun g : G ↦
          (((ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 0, (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 1),
           ((ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 0, (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 1))) :=
        ((hentry_loc 0 0).prodMk (hentry_loc 0 1)).prodMk ((hentry_loc 1 0).prodMk (hentry_loc 1 1))
      have heq_mat : (fun g : G ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) k)) =
          (fun q : (k × k) × (k × k) ↦ Matrix.of ![![q.1.1, q.1.2], ![q.2.1, q.2.2]]) ∘
            (fun g : G ↦
              (((ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 0,
                (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 0 1),
               ((ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 0,
                (ρ₀ g : Matrix (Fin 2) (Fin 2) k) 1 1))) :=
        funext fun g ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [heq_mat]
      exact h4.comp (fun q ↦ Matrix.of ![![q.1.1, q.1.2], ![q.2.1, q.2.2]])
    refine (IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun g ↦ ?_)
    have hpre : ρ₀ ⁻¹' {ρ₀ g} =
        (fun x : G ↦ (ρ₀ x : Matrix (Fin 2) (Fin 2) k)) ⁻¹'
          {(ρ₀ g : Matrix (Fin 2) (Fin 2) k)} := by
      ext x
      simp [Units.ext_iff]
    rw [hpre]
    exact hmat_loc.isOpen_fiber _
  exact ⟨φ, ρ₀, hφ_surj, hρ₀_loc, hφ_of, hofGL2⟩

end IrreducibleReconstruction


end PadicLanglands
