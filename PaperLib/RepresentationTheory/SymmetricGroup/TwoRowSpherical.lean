/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteHahn
public import PaperLib.RepresentationTheory.SymmetricGroup.TwoRowGelfand

import PaperLib.RepresentationTheory.Symmetric.Alternating
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Two-Row Symmetric Group Spherical Functions and Hahn Polynomials

This module proves block-size symmetry for the Gelfand-pair Hahn polynomials $Q_h(X; l, k)$,
establishes orthogonality of distinct two-row spherical functions on $(S_{k+l}, S_k \times S_l)$,
and proves the Ceccherini-Silberstein–Scarabotti–Tolli formula identifying the two-row spherical
functions with $Q_h(k - \mathrm{finBlockOverlap}(g); l, k)$ unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), complemented by concrete evaluations on $S_4$
and $S_3$.

## Main results

* `Polynomial.hahnQ_symm`: symmetry $Q_h(X; l, k) = Q_h(X; k, l)$ over any field $K$.
* `Equiv.Perm.sum_sphericalFunction_twoRow_mul_eq_zero_of_ne`: $S_{k+l}$-orthogonality of distinct
  two-row `finBlockSubgroup k l`-spherical functions for `h₁ ≠ h₂` with `h₁, h₂ ≤ min k l`.
* `Equiv.Perm.sphericalFunction_finBlockSubgroup_twoRow`,
  `Equiv.Perm.avg_finSumPerm_spechtChar_twoRow`: Ceccherini-Silberstein–Scarabotti–Tolli Hahn
  polynomial formula for two-row spherical functions over any characteristic-zero field `K`, in both
  subgroup-averaged and double-sum `finSumPerm` forms.
* `Equiv.Perm.sphericalFunction_finBlockSubgroup_two_two_witness`,
  `Equiv.Perm.sum_finBlockSubgroup_two_one_ones_witness`: concrete $(2, 2)$ spherical function
  evaluations on $S_4$ and $(2, 1)$ sign-character vanishing and Schur dimension evaluations on
  $S_3$.

## References

* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups:
  Representation Theory, Gelfand Pairs and Markov Chains*, Cambridge Studies in Advanced Mathematics
  **108**, Cambridge University Press, 2008, `doi:10.1017/cbo9780511619823`.
* C. F. Dunkl, *Hahn polynomials, discrete harmonics, and $t$-designs*, SIAM J. Appl. Math.
  **34** (1978), 143–156, `doi:10.1137/0134012`.
* D. Stanton, *Orthogonal polynomials and Chevalley groups*, in *Special Functions: Group
  Theoretical Aspects and Applications*, D. Reidel, Dordrecht, 1984, 87–128,
  `doi:10.1007/978-94-010-9787-1_2`.
* R. Koekoek, P. A. Lesky, and R. F. Swarttouw, *Hypergeometric Orthogonal Polynomials and Their
  $q$-Analogues*, Springer-Verlag, Berlin, 2010, `doi:10.1007/978-3-642-05014-5`.
* P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph
  Series **11**, Institute of Mathematical Statistics, 1988, `doi:10.1214/lnms/1215467407`.

## Tags

symmetric group, Gelfand pair, spherical functions, Hahn polynomials, Specht modules
-/

public section

open Finset
open scoped BigOperators Nat

/-! ### 1. Block-Size Symmetry of Gelfand-Pair Hahn Polynomials -/

namespace Polynomial

/-- The Gelfand-pair Hahn polynomial $Q_h(X; l, k)$ is symmetric in the block sizes $l$ and $k$. -/
theorem hahnQ_symm (K : Type*) [Field K] (h l k : ℕ) :
    Polynomial.hahnQ K h l k = Polynomial.hahnQ K h k l := by
  rw [hahnQ_def, hahnQ_def, hahnPoly_def, hahnPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnum : (h : K) + (-(l : K) - 1) + (-(k : K) - 1) + 1 =
      (h : K) + (-(k : K) - 1) + (-(l : K) - 1) + 1 := by ring
  have hl : -(l : K) - 1 + 1 = -(l : K) := by ring
  have hk : -(k : K) - 1 + 1 = -(k : K) := by ring
  rw [hnum, hl, hk, mul_right_comm ((j ! : K))]

end Polynomial

/-! ### 2. Orthogonality and Hahn Formula for Two-Row Spherical Functions -/

section FinsetHelpers

private lemma finset_map_perm_one {m : ℕ} (S : Finset (Fin m)) :
    S.map (1 : Equiv.Perm (Fin m)).toEmbedding = S := by
  ext x; rw [Finset.mem_map_equiv]; rfl

private lemma finset_map_perm_eq_iff {m : ℕ} (A B : Finset (Fin m)) (w : Equiv.Perm (Fin m)) :
    A.map w.toEmbedding = B ↔ ∀ x : Fin m, w x ∈ B ↔ x ∈ A := by
  refine ⟨fun h x ↦ by rw [← h, Finset.mem_map_equiv]; simp, fun h ↦ ?_⟩
  ext y; rw [Finset.mem_map_equiv]
  exact ⟨fun hy ↦ by simpa using (h (w.symm y)).mpr hy,
    fun hy ↦ (h (w.symm y)).mp (by simpa using hy)⟩

private lemma finset_map_perm_comp {m : ℕ} (u v : Equiv.Perm (Fin m)) (S : Finset (Fin m)) :
    (S.map v.toEmbedding).map u.toEmbedding = S.map (u * v).toEmbedding := by
  rw [Finset.map_map]; rfl

private lemma card_inter_compl_add {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) :
    (S ∩ T).card + (S ∩ Tᶜ).card = S.card := by
  rw [← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff]

private lemma card_powerset_union_filter {α : Type*} [DecidableEq α] (U V : Finset α)
    (hUV : Disjoint U V) (p q : Finset α → Prop) [DecidablePred p] [DecidablePred q] :
    ((U ∪ V).powerset.filter fun A ↦ p (A ∩ U) ∧ q (A ∩ V)).card =
      (U.powerset.filter p).card * (V.powerset.filter q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun A _ ↦ (A ∩ U, A ∩ V)) (fun A hA ↦ ?_)
    (fun A₁ h₁ A₂ h₂ heq ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨_, hpA, hqA⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hpA⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hqA⟩⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj heq
    rw [← Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1),
      Finset.inter_union_distrib_left, e₁, e₂, ← Finset.inter_union_distrib_left,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1)]
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hb
    obtain ⟨hs₁, hB₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hs₂, hB₂⟩ := Finset.mem_filter.mp hp₂
    rw [Finset.mem_powerset] at hs₁ hs₂
    have hiU : (b.1 ∪ b.2) ∩ U = b.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hUV.symm.mono_left hs₂), Finset.union_empty]
    have hiV : (b.1 ∪ b.2) ∩ V = b.2 := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hUV.mono_left hs₁),
        Finset.inter_eq_left.mpr hs₂, Finset.empty_union]
    exact ⟨b.1 ∪ b.2, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset_union hs₁ hs₂),
       hiU.symm ▸ hB₁, hiV.symm ▸ hB₂⟩, Prod.ext hiU hiV⟩

private lemma card_powerset_split {α : Type*} [DecidableEq α] (U V : Finset α)
    (hUV : Disjoint U V) (c₁ c₂ : ℕ) :
    ((U ∪ V).powerset.filter fun A ↦ (A ∩ U).card = c₁ ∧ (A ∩ V).card = c₂).card =
      U.card.choose c₁ * V.card.choose c₂ := by
  rw [card_powerset_union_filter U V hUV (fun B ↦ B.card = c₁) (fun B ↦ B.card = c₂),
    ← Finset.powersetCard_eq_filter, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_powersetCard]

end FinsetHelpers

namespace Equiv.Perm

section PrivateHelpers

private lemma spechtChar_inv {n : ℕ} (μ : n.Partition) (σ : Perm (Fin n)) :
    TauCeti.spechtChar μ σ⁻¹ = TauCeti.spechtChar μ σ :=
  TauCeti.spechtChar_eq_of_partition_eq μ (Nat.Partition.ext (parts_partition_inv σ))

private def firstBlockFinset (k l : ℕ) : Finset (Fin (k + l)) :=
  Finset.univ.map ⟨Fin.castAdd l, Fin.castAdd_injective k l⟩

private lemma mem_firstBlockFinset_iff {k l : ℕ} {x : Fin (k + l)} :
    x ∈ firstBlockFinset k l ↔ x.1 < k := by
  rw [firstBlockFinset, Finset.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ i.isLt, fun hx ↦ ⟨⟨x.1, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩⟩

private lemma card_firstBlockFinset (k l : ℕ) : (firstBlockFinset k l).card = k := by
  simp [firstBlockFinset]

private lemma finBlockOverlap_eq_card_inter {k l : ℕ} (g : Perm (Fin (k + l))) :
    finBlockOverlap g = ((firstBlockFinset k l).map g.toEmbedding ∩ firstBlockFinset k l).card := by
  rw [finBlockOverlap_def]
  refine Finset.card_bij (fun i _ ↦ g (Fin.castAdd l i)) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castAdd_injective k l (g.injective h)) (fun y hy ↦ ?_)
  · rw [Finset.mem_inter, Finset.mem_map_equiv, g.symm_apply_apply]
    exact ⟨mem_firstBlockFinset_iff.mpr i.isLt,
      mem_firstBlockFinset_iff.mpr (Finset.mem_filter.mp hi).2⟩
  · obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy; rw [Finset.mem_map_equiv] at hy1
    have hlt1 : (g⁻¹ y).1 < k := mem_firstBlockFinset_iff.mp hy1
    have hcast : Fin.castAdd l ⟨(g⁻¹ y).1, hlt1⟩ = g⁻¹ y := Fin.ext rfl
    refine ⟨⟨(g⁻¹ y).1, hlt1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
      rw [hcast, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    exact mem_firstBlockFinset_iff.mp hy2

private lemma sum_spechtChar_inv_mul_spechtChar_of_ne {n : ℕ} {μ ν : n.Partition} (hμν : μ ≠ ν)
    (w : Perm (Fin n)) :
    ∑ g : Perm (Fin n),
      (TauCeti.spechtChar μ g⁻¹ : ℚ) * (TauCeti.spechtChar ν (w * g) : ℚ) = 0 := by
  classical
  let V := TauCeti.spechtModule (R := ℚ) μ
  let W := TauCeti.spechtModule (R := ℚ) ν
  let ρVW := Representation.tprod (Representation.dual V.ρ) W.ρ
  let invCard : Invertible (Fintype.card (Perm (Fin n)) : ℚ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hinv_fr : Module.finrank ℚ (Representation.invariants ρVW) = 0 := by
    rw [((Representation.Equiv.dualTensorHom V.ρ W.ρ).invariantsLinearEquiv.trans
      (Representation.linHom.invariantsEquivFDRepHom V W)).finrank_eq,
      TauCeti.finrank_hom_spechtModule μ ν, ite_eq_right_iff.mpr fun h ↦ absurd h hμν]
  have hP0 : ρVW.averageMap = 0 := LinearMap.ext fun v ↦ by
    have hv := ρVW.averageMap_invariant v
    rw [Submodule.finrank_eq_zero.mp hinv_fr, Submodule.mem_bot] at hv; exact hv
  let Lw : TensorProduct ℚ (Module.Dual ℚ V) W →ₗ[ℚ] TensorProduct ℚ (Module.Dual ℚ V) W :=
    TensorProduct.map LinearMap.id (W.ρ w)
  have htr0 : LinearMap.trace ℚ _ (Lw ∘ₗ ρVW.averageMap) = 0 := by
    rw [hP0, LinearMap.comp_zero, map_zero]
  have hexp : Lw ∘ₗ ρVW.averageMap = (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ •
      ∑ g : Perm (Fin n), Lw ∘ₗ ρVW g := by
    have havg : ρVW.averageMap =
        (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ • ∑ g : Perm (Fin n), ρVW g := by
      refine LinearMap.ext fun v ↦ ?_
      rw [Representation.averageMap_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        invOf_eq_inv]
    rw [havg, LinearMap.comp_smul, ← Module.End.mul_eq_comp, Finset.mul_sum]; rfl
  rw [hexp, map_smul, smul_eq_mul, map_sum] at htr0
  have hsum0 := (mul_eq_zero.mp htr0).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  rw [← hsum0]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hwg : W.ρ w ∘ₗ W.ρ g = W.ρ (w * g) := by rw [map_mul]; rfl
  have hmap : Lw ∘ₗ ρVW g =
      TensorProduct.map (Module.Dual.transpose (V.ρ g⁻¹)) (W.ρ (w * g)) := by
    change TensorProduct.map LinearMap.id (W.ρ w) ∘ₗ
      TensorProduct.map (Module.Dual.transpose (V.ρ g⁻¹)) (W.ρ g) = _
    rw [← TensorProduct.map_comp, LinearMap.id_comp, hwg]
  rw [hmap, LinearMap.trace_tensorProduct', LinearMap.trace_transpose',
    show LinearMap.trace ℚ V (V.ρ g⁻¹) = (TauCeti.spechtChar μ g⁻¹ : ℚ) from
      (TauCeti.spechtChar_cast μ g⁻¹).symm,
    show LinearMap.trace ℚ W (W.ρ (w * g)) = (TauCeti.spechtChar ν (w * g) : ℚ) from
      (TauCeti.spechtChar_cast ν (w * g)).symm]

end PrivateHelpers

/-- Orthogonality of distinct two-row `finBlockSubgroup k l`-spherical functions on `S_{k+l}` for
`h₁ ≠ h₂` with `h₁, h₂ ≤ min k l`. -/
theorem sum_sphericalFunction_twoRow_mul_eq_zero_of_ne {k l h₁ h₂ : ℕ}
    (hh₁ : h₁ ≤ min k l) (hh₂ : h₂ ≤ min k l) (hne : h₁ ≠ h₂) :
    ∑ g : Perm (Fin (k + l)),
      (finBlockSubgroup k l).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) h₁ (by omega)) σ : ℚ)) g *
      (finBlockSubgroup k l).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) h₂ (by omega)) σ : ℚ)) g =
      0 := by
  let μ₁ := Nat.Partition.twoRow (k + l) h₁ (by omega)
  let μ₂ := Nat.Partition.twoRow (k + l) h₂ (by omega)
  have hμ_ne : μ₁ ≠ μ₂ := fun h ↦ hne (Nat.Partition.twoRow_inj h)
  have : Fintype (finBlockSubgroup k l) := Fintype.ofFinite _
  simp_rw [Subgroup.sphericalFunction_apply, finsum_eq_sum_of_fintype]
  have hrew : ∀ g : Perm (Fin (k + l)),
      ((Nat.card (finBlockSubgroup k l) : ℚ)⁻¹ *
        ∑ u₁ : finBlockSubgroup k l,
          (TauCeti.spechtChar μ₁ (g⁻¹ * (u₁ : Perm (Fin (k + l)))) : ℚ)) *
      ((Nat.card (finBlockSubgroup k l) : ℚ)⁻¹ *
        ∑ u₂ : finBlockSubgroup k l,
          (TauCeti.spechtChar μ₂ (g⁻¹ * (u₂ : Perm (Fin (k + l)))) : ℚ)) =
      (Nat.card (finBlockSubgroup k l) : ℚ)⁻¹ ^ 2 *
        ∑ u₁ : finBlockSubgroup k l, ∑ u₂ : finBlockSubgroup k l,
          (TauCeti.spechtChar μ₁ (g⁻¹ * (u₁ : Perm (Fin (k + l)))) : ℚ) *
            (TauCeti.spechtChar μ₂ (g⁻¹ * (u₂ : Perm (Fin (k + l)))) : ℚ) := fun g ↦ by
    rw [mul_mul_mul_comm, ← sq, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun g _ ↦ hrew g, ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u₂ _ ↦ ?_
  have hbij : (∑ g : Perm (Fin (k + l)),
        (TauCeti.spechtChar μ₁ (g⁻¹ * (u₁ : Perm (Fin (k + l)))) : ℚ) *
        (TauCeti.spechtChar μ₂ (g⁻¹ * (u₂ : Perm (Fin (k + l)))) : ℚ)) =
      ∑ q : Perm (Fin (k + l)), (TauCeti.spechtChar μ₁ q⁻¹ : ℚ) *
        (TauCeti.spechtChar μ₂
          (((u₂ : Perm (Fin (k + l)))⁻¹ * (u₁ : Perm (Fin (k + l)))) * q) : ℚ) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (u₁ : Perm (Fin (k + l)))⁻¹) _ _ fun g ↦ ?_
    change _ = (TauCeti.spechtChar μ₁ ((u₁ : Perm (Fin (k + l)))⁻¹ * g)⁻¹ : ℚ) *
      (TauCeti.spechtChar μ₂ (((u₂ : Perm (Fin (k + l)))⁻¹ * (u₁ : Perm (Fin (k + l)))) *
        ((u₁ : Perm (Fin (k + l)))⁻¹ * g)) : ℚ)
    rw [show ((u₁ : Perm (Fin (k + l)))⁻¹ * g)⁻¹ = g⁻¹ * (u₁ : Perm (Fin (k + l))) by group,
      show ((u₂ : Perm (Fin (k + l)))⁻¹ * (u₁ : Perm (Fin (k + l)))) *
        ((u₁ : Perm (Fin (k + l)))⁻¹ * g) = (g⁻¹ * (u₂ : Perm (Fin (k + l))))⁻¹ by group,
      spechtChar_inv]
  rw [hbij, sum_spechtChar_inv_mul_spechtChar_of_ne hμ_ne]

section HahnSphericalProof

private noncomputable def binomPoly (c : ℕ) : Polynomial ℚ :=
  Polynomial.C ((c.factorial : ℚ)⁻¹) * descPochhammer ℚ c

private lemma eval_binomPoly_nat (c m : ℕ) : (binomPoly c).eval (m : ℚ) = (m.choose c : ℚ) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos c).ne'), one_mul]

private lemma natDegree_binomPoly (c : ℕ) : (binomPoly c).natDegree = c := by
  rw [binomPoly, Polynomial.natDegree_C_mul
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos c).ne')), descPochhammer_natDegree]

private lemma binomPoly_ne_zero (c : ℕ) : binomPoly c ≠ 0 := fun h0 ↦ by
  have h1 := eval_binomPoly_nat c c
  rw [h0, Polynomial.eval_zero, Nat.choose_self, Nat.cast_one] at h1
  exact zero_ne_one h1

private noncomputable def cumSphericalPoly (k l r : ℕ) : Polynomial ℚ :=
  ∑ a ∈ Finset.range (r + 1),
    Polynomial.C (((k.choose a * l.choose (r - a) : ℕ) : ℚ)⁻¹) *
      ∑ s ∈ Finset.range (min a (r - a) + 1),
        (binomPoly (a - s)).comp (Polynomial.C (k : ℚ) - Polynomial.X) *
          binomPoly s * binomPoly s *
          (binomPoly (r - a - s)).comp (Polynomial.C (l : ℚ) - Polynomial.X)

private lemma natDegree_cumSphericalPoly_le (k l r : ℕ) :
    (cumSphericalPoly k l r).natDegree ≤ r := by
  have hcomp : ∀ c m : ℕ,
      ((binomPoly c).comp (Polynomial.C (m : ℚ) - Polynomial.X)).natDegree ≤ c :=
    fun c m ↦ Polynomial.natDegree_comp_le.trans <| by
      rw [natDegree_binomPoly]
      exact (Nat.mul_le_mul_left _ ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) Polynomial.natDegree_X_le))).trans_eq (Nat.mul_one _)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_)
  rw [Finset.mem_range] at ha hs
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hcomp _ k)
        (natDegree_binomPoly s).le)) (natDegree_binomPoly s).le)) (hcomp _ l) |>.trans ?_)
  omega

private lemma card_finSumPerm_map_eq {k l : ℕ} (S T : Finset (Fin (k + l))) :
    (Finset.univ.filter fun p : Perm (Fin k) × Perm (Fin l) ↦
      S.map (finSumPerm p.1 p.2).toEmbedding = T).card =
    let S₁ := Finset.univ.filter fun i : Fin k ↦ Fin.castAdd l i ∈ S
    let T₁ := Finset.univ.filter fun i : Fin k ↦ Fin.castAdd l i ∈ T
    let S₂ := Finset.univ.filter fun j : Fin l ↦ Fin.natAdd k j ∈ S
    let T₂ := Finset.univ.filter fun j : Fin l ↦ Fin.natAdd k j ∈ T
    if S₁.card = T₁.card ∧ S₂.card = T₂.card then
      T₁.card.factorial * (k - T₁.card).factorial *
        (T₂.card.factorial * (l - T₂.card).factorial)
    else 0 := by
  dsimp only
  let S₁ := Finset.univ.filter fun i : Fin k ↦ Fin.castAdd l i ∈ S
  let T₁ := Finset.univ.filter fun i : Fin k ↦ Fin.castAdd l i ∈ T
  let S₂ := Finset.univ.filter fun j : Fin l ↦ Fin.natAdd k j ∈ S
  let T₂ := Finset.univ.filter fun j : Fin l ↦ Fin.natAdd k j ∈ T
  have hprod : (Finset.univ.filter fun p : Perm (Fin k) × Perm (Fin l) ↦
      S.map (finSumPerm p.1 p.2).toEmbedding = T) =
      (Finset.univ.filter fun σ : Perm (Fin k) ↦ S₁.map σ.toEmbedding = T₁) ×ˢ
      (Finset.univ.filter fun τ : Perm (Fin l) ↦ S₂.map τ.toEmbedding = T₂) := by
    ext ⟨σ, τ⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      finset_map_perm_eq_iff]
    refine ⟨fun h ↦ ⟨fun i ↦ by simpa [S₁, T₁] using h (Fin.castAdd l i),
      fun j ↦ by simpa [S₂, T₂] using h (Fin.natAdd k j)⟩, fun ⟨h1, h2⟩ x ↦ ?_⟩
    induction x using Fin.addCases with
    | left i => simpa [S₁, T₁] using h1 i
    | right j => simpa [S₂, T₂] using h2 j
  rw [hprod, Finset.card_product, card_filter_map_eq S₁ T₁, card_filter_map_eq S₂ T₂]
  by_cases h1 : S₁.card = T₁.card <;> by_cases h2 : S₂.card = T₂.card <;>
    simp [h1, h2, S₁, T₁, S₂, T₂]

private lemma card_filter_castAdd {k l : ℕ} (S : Finset (Fin (k + l))) :
    (Finset.univ.filter fun i : Fin k ↦ Fin.castAdd l i ∈ S).card =
      (S ∩ firstBlockFinset k l).card := by
  refine Finset.card_bij (fun i _ ↦ Fin.castAdd l i)
    (fun i hi ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,
      mem_firstBlockFinset_iff.mpr i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castAdd_injective k l h) fun z hz ↦ ?_
  obtain ⟨hzS, hzI⟩ := Finset.mem_inter.mp hz
  have hlt := mem_firstBlockFinset_iff.mp hzI
  exact ⟨⟨z.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS⟩, Fin.ext rfl⟩

private lemma card_filter_natAdd {k l : ℕ} (S : Finset (Fin (k + l))) :
    (Finset.univ.filter fun j : Fin l ↦ Fin.natAdd k j ∈ S).card =
      (S ∩ (firstBlockFinset k l)ᶜ).card := by
  refine Finset.card_bij (fun j _ ↦ Fin.natAdd k j)
    (fun j hj ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
      Finset.mem_compl.mpr fun hI ↦ by have := mem_firstBlockFinset_iff.mp hI; simp at this⟩)
    (fun _ _ _ _ h ↦ Fin.natAdd_injective l k h) fun z hz ↦ ?_
  obtain ⟨hzS, hzJ⟩ := Finset.mem_inter.mp hz
  have hge : k ≤ z.1 := Nat.not_lt.mp fun hlt ↦
    Finset.mem_compl.mp hzJ (mem_firstBlockFinset_iff.mpr hlt)
  have hlt' : z.1 - k < l := by have := z.isLt; omega
  have hcast : Fin.natAdd k ⟨z.1 - k, hlt'⟩ = z := Fin.ext (by simp; omega)
  exact ⟨⟨z.1 - k, hlt'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast.symm ▸ hzS⟩, hcast⟩

private lemma card_map_inv_inter {m : ℕ} (A B : Finset (Fin m)) (g : Perm (Fin m)) :
    (A.map g⁻¹.toEmbedding ∩ B).card = (A ∩ B.map g.toEmbedding).card := by
  refine Finset.card_bij (fun y _ ↦ g y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ g.injective h)
    fun z hz ↦ ?_
  · obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
    obtain ⟨a, haA, rfl⟩ := Finset.mem_map.mp hyA
    exact Finset.mem_inter.mpr ⟨by simpa using haA, Finset.mem_map.mpr ⟨g⁻¹ a, hyB, rfl⟩⟩
  · obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_map.mp hzB
    exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨g b, hzA, by simp⟩, hbB⟩, rfl⟩

private lemma sum_sphericalFunction_twoRow_eq_avg_fixed_subsets {k l r : ℕ}
    (hr : r ≤ min k l) (g : Perm (Fin (k + l))) :
    ∑ j : Fin (r + 1),
        (finBlockSubgroup k l).sphericalFunction
          (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) j.1 (by omega)) σ : ℚ)) g =
      (Nat.card (finBlockSubgroup k l) : ℚ)⁻¹ *
        ∑ A ∈ Finset.univ.powersetCard r,
          ((Finset.univ.filter fun p : Perm (Fin k) × Perm (Fin l) ↦
            (A.map g⁻¹.toEmbedding).map (finSumPerm p.1 p.2).toEmbedding = A).card : ℚ) := by
  classical
  simp_rw [Subgroup.sphericalFunction_apply, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1
  simp_rw [← Nat.Partition.card_fixed_subsets_eq_sum_spechtChar_twoRow (n := k + l)
    (r := r) (by omega)]
  have heq_u : (∑ u : finBlockSubgroup k l, (((Finset.univ.powersetCard r).filter
        fun B ↦ B.map (g⁻¹ * (u : Perm (Fin (k + l)))).toEmbedding = B).card : ℚ)) =
      ∑ p : Perm (Fin k) × Perm (Fin l), (((Finset.univ.powersetCard r).filter
          fun B ↦ B.map (g⁻¹ * finSumPerm p.1 p.2).toEmbedding = B).card : ℚ) := by
    refine Fintype.sum_equiv (finSumPermRangeEquiv k l).symm.toEquiv _ _ fun u ↦ ?_
    change (((Finset.univ.powersetCard r).filter _).card : ℚ) =
      (((Finset.univ.powersetCard r).filter
        fun B ↦ B.map (g⁻¹ * finSumPerm ((finSumPermRangeEquiv k l).symm u).1
          ((finSumPermRangeEquiv k l).symm u).2).toEmbedding = B).card : ℚ)
    rw [coe_finSumPermRangeEquiv_symm_apply]
  rw [heq_u]
  have hswap : ∀ p : Perm (Fin k) × Perm (Fin l),
      (((Finset.univ.powersetCard r).filter
        fun B ↦ B.map (g⁻¹ * finSumPerm p.1 p.2).toEmbedding = B).card : ℚ) =
      ∑ A ∈ Finset.univ.powersetCard r,
        if (A.map g⁻¹.toEmbedding).map (finSumPerm p.1 p.2).toEmbedding = A
        then (1 : ℚ) else 0 := fun p ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_bij (fun B _ ↦ B.map g.toEmbedding)
      (fun B hB ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hB).2⟩)
      (fun B₁ _ B₂ _ h ↦ by
        have h' := congrArg (Finset.map g⁻¹.toEmbedding) h
        rwa [finset_map_perm_comp, finset_map_perm_comp, inv_mul_cancel, finset_map_perm_one,
          finset_map_perm_one] at h')
      (fun A hA ↦ ⟨A.map g⁻¹.toEmbedding, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hA).2⟩,
        by rw [finset_map_perm_comp, mul_inv_cancel, finset_map_perm_one]⟩) fun B _ ↦ ?_
    have hiff : B.map (g⁻¹ * finSumPerm p.1 p.2).toEmbedding = B ↔
        ((B.map g.toEmbedding).map g⁻¹.toEmbedding).map (finSumPerm p.1 p.2).toEmbedding =
          B.map g.toEmbedding := by
      rw [finset_map_perm_comp g⁻¹ g B, inv_mul_cancel, finset_map_perm_one]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h' := congrArg (Finset.map g.toEmbedding) h
        rwa [finset_map_perm_comp, ← mul_assoc, mul_inv_cancel, one_mul] at h'
      · rw [← finset_map_perm_comp, h, finset_map_perm_comp, inv_mul_cancel,
          finset_map_perm_one]
    split_ifs with h1 h2 h2 <;> simp_all
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

private lemma sum_card_finSumPerm_powersetCard {k l r : ℕ} (g : Perm (Fin (k + l))) :
    (∑ A ∈ Finset.univ.powersetCard r,
        ((Finset.univ.filter fun p : Perm (Fin k) × Perm (Fin l) ↦
          (A.map g⁻¹.toEmbedding).map (finSumPerm p.1 p.2).toEmbedding = A).card : ℚ)) =
      ∑ a ∈ Finset.range (r + 1),
        ((a.factorial * (k - a).factorial *
          ((r - a).factorial * (l - (r - a)).factorial) : ℕ) : ℚ) *
        ∑ s ∈ Finset.range (min a (r - a) + 1),
          (((k - (k - finBlockOverlap g)).choose (a - s) * (k - finBlockOverlap g).choose s *
            ((k - finBlockOverlap g).choose s *
              (l - (k - finBlockOverlap g)).choose (r - a - s)) : ℕ) : ℚ) := by
  classical
  set x := k - finBlockOverlap g
  -- Step 1: Partition `Fin (k + l)` into the four overlap cells `P₀₀, P₀₁, P₁₀, P₁₁`.
  let I₀ := firstBlockFinset k l
  let J₀ : Finset (Fin (k + l)) := I₀ᶜ
  let P₀₀ := I₀ ∩ I₀.map g.toEmbedding
  let P₀₁ := I₀ ∩ (I₀.map g.toEmbedding)ᶜ
  let P₁₀ := J₀ ∩ I₀.map g.toEmbedding
  let P₁₁ := J₀ ∩ (I₀.map g.toEmbedding)ᶜ
  have hI₀c : I₀.card = k := card_firstBlockFinset k l
  have hJ₀c : J₀.card = l := by
    rw [Finset.card_compl, Fintype.card_fin, hI₀c, Nat.add_sub_cancel_left]
  have huI : P₀₀ ∪ P₀₁ = I₀ := by
    rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
  have huJ : P₁₀ ∪ P₁₁ = J₀ := by
    rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
  have hdI : _root_.Disjoint P₀₀ P₀₁ :=
    _root_.Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  have hdJ : _root_.Disjoint P₁₀ P₁₁ :=
    _root_.Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  have hP₀₀c : P₀₀.card = k - x := by
    have hov : finBlockOverlap g = P₀₀.card := by
      rw [finBlockOverlap_eq_card_inter g, Finset.inter_comm]
    have hle := finBlockOverlap_le_left g; omega
  have hP₀₁c : P₀₁.card = x := by
    have hp := card_inter_compl_add I₀ (I₀.map g.toEmbedding)
    change P₀₀.card + P₀₁.card = I₀.card at hp; omega
  have hP₁₀c : P₁₀.card = x := by
    have hp := card_inter_compl_add (I₀.map g.toEmbedding) I₀
    rw [Finset.card_map, hI₀c, Finset.inter_comm (I₀.map g.toEmbedding) I₀,
      Finset.inter_comm (I₀.map g.toEmbedding) I₀ᶜ] at hp
    change P₀₀.card + P₁₀.card = k at hp; omega
  have hP₁₁c : P₁₁.card = l - x := by
    have hp := card_inter_compl_add J₀ (I₀.map g.toEmbedding)
    change P₁₀.card + P₁₁.card = J₀.card at hp; omega
  have hsplit4 : ∀ A : Finset (Fin (k + l)),
      (A ∩ I₀).card = (A ∩ P₀₀).card + (A ∩ P₀₁).card ∧
      (A ∩ J₀).card = (A ∩ P₁₀).card + (A ∩ P₁₁).card ∧
      (A ∩ I₀.map g.toEmbedding).card = (A ∩ P₀₀).card + (A ∩ P₁₀).card ∧
      A.card = (A ∩ P₀₀).card + (A ∩ P₀₁).card + (A ∩ P₁₀).card + (A ∩ P₁₁).card := fun A ↦ by
    have h1 := card_inter_compl_add (A ∩ I₀) (I₀.map g.toEmbedding)
    have h2 := card_inter_compl_add (A ∩ J₀) (I₀.map g.toEmbedding)
    have h3 := card_inter_compl_add (A ∩ I₀.map g.toEmbedding) I₀
    have h4 := card_inter_compl_add A I₀
    simp only [Finset.inter_assoc] at h1 h2 h3
    rw [Finset.inter_comm (I₀.map g.toEmbedding) I₀,
      Finset.inter_comm (I₀.map g.toEmbedding) I₀ᶜ] at h3
    change (A ∩ P₀₀).card + (A ∩ P₀₁).card = (A ∩ I₀).card at h1
    change (A ∩ P₁₀).card + (A ∩ P₁₁).card = (A ∩ J₀).card at h2
    change (A ∩ P₀₀).card + (A ∩ P₁₀).card = (A ∩ I₀.map g.toEmbedding).card at h3
    change (A ∩ I₀).card + (A ∩ J₀).card = A.card at h4
    exact ⟨h1.symm, h2.symm, h3.symm, by omega⟩
  -- Step 2: Evaluate the stabilizing `S_k × S_l` fiber count for each `r`-subset `A`.
  have htermA : ∀ A ∈ Finset.univ.powersetCard r,
      ((Finset.univ.filter fun p : Perm (Fin k) × Perm (Fin l) ↦
        (A.map g⁻¹.toEmbedding).map (finSumPerm p.1 p.2).toEmbedding = A).card : ℚ) =
      if (A ∩ P₀₁).card = (A ∩ P₁₀).card then
        (let a := (A ∩ P₀₀).card + (A ∩ P₀₁).card
         ((a.factorial * (k - a).factorial *
           ((r - a).factorial * (l - (r - a)).factorial) : ℕ) : ℚ))
      else 0 := fun A hA ↦ by
    have hAc : A.card = r := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨hI, hJ, hM, _⟩ := hsplit4 A
    have hI' := card_inter_compl_add A I₀
    have hM' := card_inter_compl_add (A.map g⁻¹.toEmbedding) I₀
    rw [card_finSumPerm_map_eq]; dsimp only
    rw [card_filter_castAdd, card_filter_castAdd, card_filter_natAdd, card_filter_natAdd,
      card_map_inv_inter]
    rw [card_map_inv_inter, Finset.card_map, hAc] at hM'
    rw [hI, hAc] at hI'
    rw [hI, hM]
    change _ = _ at hM'
    by_cases heq : (A ∩ P₀₁).card = (A ∩ P₁₀).card
    · have h1 : (A ∩ P₀₀).card + (A ∩ P₁₀).card = (A ∩ P₀₀).card + (A ∩ P₀₁).card := by omega
      have h2 : (A.map g⁻¹.toEmbedding ∩ J₀).card = (A ∩ J₀).card := by
        change (A.map g⁻¹.toEmbedding ∩ I₀ᶜ).card = (A ∩ I₀ᶜ).card
        rw [hM] at hM'; omega
      have hr2 : (A ∩ J₀).card = r - ((A ∩ P₀₀).card + (A ∩ P₀₁).card) := by
        change (A ∩ I₀ᶜ).card = _; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd heq h]; exact congrArg Nat.cast (by rw [hr2])
    · simp [heq, Ne.symm heq]
  -- Step 3: Group subsets by `(a, s) = (|A ∩ I₀|, |A ∩ P₀₁|)` and count each cell split.
  rw [Finset.sum_congr rfl htermA, ← Finset.sum_filter]
  let domAS := (Finset.range (r + 1)).sigma fun a ↦ Finset.range (min a (r - a) + 1)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun A ↦ (⟨(A ∩ P₀₀).card + (A ∩ P₀₁).card, (A ∩ P₀₁).card⟩ : Σ _ : ℕ, ℕ))
    (t := domAS)
    (fun A hA ↦ by
      obtain ⟨hAr, heq⟩ := Finset.mem_filter.mp hA
      have hAc := (Finset.mem_powersetCard.mp hAr).2
      have hc4 := (hsplit4 A).2.2.2
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega),
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at ha hs
  have hfib_eq : (((Finset.univ.powersetCard r).filter
      fun A ↦ (A ∩ P₀₁).card = (A ∩ P₁₀).card).filter
      fun A ↦ (⟨(A ∩ P₀₀).card + (A ∩ P₀₁).card, (A ∩ P₀₁).card⟩ : Σ _ : ℕ, ℕ) = ⟨a, s⟩) =
      (I₀ ∪ J₀).powerset.filter fun A ↦
        (((A ∩ I₀) ∩ P₀₀).card = a - s ∧ ((A ∩ I₀) ∩ P₀₁).card = s) ∧
          (((A ∩ J₀) ∩ P₁₀).card = s ∧ ((A ∩ J₀) ∩ P₁₁).card = r - a - s) := by
    rw [Finset.union_compl]; ext A
    have hsub : ∀ {U V : Finset (Fin (k + l))}, V ⊆ U → (A ∩ U) ∩ V = A ∩ V := fun hVU ↦ by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hVU]
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset,
      Finset.subset_univ, true_and, Sigma.mk.inj_iff, heq_eq_eq]
    rw [hsub (V := P₀₀) Finset.inter_subset_left, hsub (V := P₀₁) Finset.inter_subset_left,
      hsub (V := P₁₀) Finset.inter_subset_left, hsub (V := P₁₁) Finset.inter_subset_left]
    have hc4 := (hsplit4 A).2.2.2; omega
  have hfib_card : ((I₀ ∪ J₀).powerset.filter fun A ↦
      (((A ∩ I₀) ∩ P₀₀).card = a - s ∧ ((A ∩ I₀) ∩ P₀₁).card = s) ∧
        (((A ∩ J₀) ∩ P₁₀).card = s ∧ ((A ∩ J₀) ∩ P₁₁).card = r - a - s)).card =
      (k - x).choose (a - s) * x.choose s * (x.choose s * (l - x).choose (r - a - s)) := by
    rw [card_powerset_union_filter I₀ J₀ disjoint_compl_right
      (fun A₁ ↦ (A₁ ∩ P₀₀).card = a - s ∧ (A₁ ∩ P₀₁).card = s)
      (fun A₂ ↦ (A₂ ∩ P₁₀).card = s ∧ (A₂ ∩ P₁₁).card = r - a - s),
      ← huI, ← huJ, card_powerset_split P₀₀ P₀₁ hdI, card_powerset_split P₁₀ P₁₁ hdJ,
      hP₀₀c, hP₀₁c, hP₁₀c, hP₁₁c]
  have hconst : ∀ A ∈ (((Finset.univ.powersetCard r).filter
      fun A ↦ (A ∩ P₀₁).card = (A ∩ P₁₀).card).filter
      fun A ↦ (⟨(A ∩ P₀₀).card + (A ∩ P₀₁).card, (A ∩ P₀₁).card⟩ : Σ _ : ℕ, ℕ) = ⟨a, s⟩),
      (let a' := (A ∩ P₀₀).card + (A ∩ P₀₁).card
       ((a'.factorial * (k - a').factorial *
         ((r - a').factorial * (l - (r - a')).factorial) : ℕ) : ℚ)) =
      ((a.factorial * (k - a).factorial *
        ((r - a).factorial * (l - (r - a)).factorial) : ℕ) : ℚ) := fun A hA ↦ by
    have ha' := (Sigma.mk.inj_iff.mp (Finset.mem_filter.mp hA).2).1
    dsimp only; rw [ha']
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_eq, hfib_card, nsmul_eq_mul, mul_comm]

private lemma eval_cumSphericalPoly {k l r : ℕ} (hr : r ≤ min k l) (g : Perm (Fin (k + l))) :
    (cumSphericalPoly k l r).eval ((k - finBlockOverlap g : ℕ) : ℚ) =
      ∑ j : Fin (r + 1),
        (finBlockSubgroup k l).sphericalFunction
          (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) j.1 (by omega)) σ : ℚ)) g := by
  set x := k - finBlockOverlap g
  have hxk : x ≤ k := Nat.sub_le _ _
  have hxl : x ≤ l := finBlockOverlap_le_right g
  rw [sum_sphericalFunction_twoRow_eq_avg_fixed_subsets hr g, natCard_finBlockSubgroup,
    sum_card_finSumPerm_powersetCard g, Finset.mul_sum, cumSphericalPoly,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  have hak : a ≤ k := (Nat.le_of_lt_succ ha).trans (hr.trans (min_le_left k l))
  have hral : r - a ≤ l := (Nat.sub_le r a).trans (hr.trans (min_le_right k l))
  have hfac_ratio : ((k.factorial * l.factorial : ℕ) : ℚ)⁻¹ *
      ((a.factorial * (k - a).factorial *
        ((r - a).factorial * (l - (r - a)).factorial) : ℕ) : ℚ) =
      ((k.choose a * l.choose (r - a) : ℕ) : ℚ)⁻¹ := by
    have hca_ne : (k.choose a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hak).ne'
    have hcl_ne : (l.choose (r - a) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hral).ne'
    have hfk : (k.factorial : ℚ) =
        (k.choose a : ℚ) * (a.factorial : ℚ) * ((k - a).factorial : ℚ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hak).symm
    have hfl : (l.factorial : ℚ) =
        (l.choose (r - a) : ℚ) * ((r - a).factorial : ℚ) * ((l - (r - a)).factorial : ℚ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hral).symm
    have hne : ∀ m : ℕ, (m.factorial : ℚ) ≠ 0 :=
      fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have := hne a; have := hne (k - a); have := hne (r - a); have := hne (l - (r - a))
    push_cast; rw [hfk, hfl]; field_simp
  rw [← mul_assoc, hfac_ratio, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, ← Nat.cast_sub hxk,
    ← Nat.cast_sub hxl, eval_binomPoly_nat]
  push_cast; ring

private noncomputable def sphericalPoly (k l h : ℕ) : Polynomial ℚ :=
  if h = 0 then 1 else cumSphericalPoly k l h - cumSphericalPoly k l (h - 1)

private lemma natDegree_sphericalPoly_le (k l h : ℕ) :
    (sphericalPoly k l h).natDegree ≤ h := by
  dsimp only [sphericalPoly]; split_ifs with hh0
  · simp [hh0]
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_cumSphericalPoly_le k l h)
        ((natDegree_cumSphericalPoly_le k l (h - 1)).trans (Nat.sub_le h 1)))

private lemma eval_sphericalPoly {k l h : ℕ} (hh : h ≤ min k l) (g : Perm (Fin (k + l))) :
    (sphericalPoly k l h).eval ((k - finBlockOverlap g : ℕ) : ℚ) =
      (finBlockSubgroup k l).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) h (by omega)) σ : ℚ)) g := by
  rcases h with _ | m
  · simp only [sphericalPoly, ↓reduceIte, Polynomial.eval_one]
    simp_rw [Nat.Partition.twoRow_zero, TauCeti.spechtChar_indiscrete, Int.cast_one]
    exact ((finBlockSubgroup k l).sphericalFunction_const (1 : ℚ) g).symm
  · have h1 := eval_cumSphericalPoly hh g
    have h2 := eval_cumSphericalPoly (k := k) (l := l) (r := m) (by omega) g
    rw [Fin.sum_univ_castSucc] at h1
    change _ = (∑ i : Fin (m + 1), (finBlockSubgroup k l).sphericalFunction
      (fun σ ↦
        (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) i.1 (by omega)) σ : ℚ)) g) + _ at h1
    rw [← h2] at h1
    simp only [sphericalPoly, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Polynomial.eval_sub, Fin.val_last] at h1 ⊢
    linarith

private lemma eval_sphericalPoly_zero {k l h : ℕ} (hh : h ≤ min k l) :
    (sphericalPoly k l h).eval 0 = 1 := by
  have hev := eval_sphericalPoly hh (1 : Perm (Fin (k + l)))
  rw [finBlockOverlap_one, Nat.sub_self, Nat.cast_zero] at hev
  rw [hev, sphericalFunction_finBlockSubgroup_one]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨h, hh, rfl⟩ hnot

private lemma choose_mul_sub_choose_comm (A B C : ℕ) :
    A.choose B * (A - B).choose C = A.choose C * (A - C).choose B := by
  by_cases hBC : B + C ≤ A
  · have h1 := Nat.choose_mul (n := A) (k := B + C) (s := B) (Nat.le_add_right B C)
    have h2 := Nat.choose_mul (n := A) (k := B + C) (s := C) (Nat.le_add_left C B)
    rw [Nat.add_sub_cancel_left] at h1; rw [Nat.add_sub_cancel] at h2
    rw [← h1, ← h2, ← Nat.choose_symm (Nat.le_add_left C B), Nat.add_sub_cancel]
  · have hL : A.choose B * (A - B).choose C = 0 := by
      by_cases hAB : B ≤ A
      · rw [Nat.choose_eq_zero_of_lt (by omega : A - B < C), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hAB), zero_mul]
    have hR : A.choose C * (A - C).choose B = 0 := by
      by_cases hAC : C ≤ A
      · rw [Nat.choose_eq_zero_of_lt (by omega : A - C < B), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hAC), zero_mul]
    rw [hL, hR]

private lemma choose_vandermonde_cancel (p l j a : ℕ) (hjl : j ≤ l) (ha : a ≤ p + l) :
    (p + j).choose j * (p + l - a).choose (l - j) * (p + l).choose a =
      l.choose j * (p + l).choose l * (p + j).choose a := by
  by_cases hpj : a ≤ p + j
  · have hsym1 : (p + l - a).choose (l - j) = (p + l - a).choose (p + j - a) := by
      rw [← show (p + l - a) - (l - j) = p + j - a by omega]
      exact (Nat.choose_symm (by omega : l - j ≤ p + l - a)).symm
    have hm1 := Nat.choose_mul (n := p + l) (k := p + j) (s := a) hpj
    have hm2 := Nat.choose_mul (n := p + l) (k := p + j) (s := p) (Nat.le_add_right p j)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      show (p + j).choose p = (p + j).choose j by
        simpa using (Nat.choose_symm (Nat.le_add_right p j)).symm,
      show (p + l).choose p = (p + l).choose l by
        simpa using Nat.choose_symm (Nat.le_add_left l p)] at hm2
    calc
      (p + j).choose j * (p + l - a).choose (l - j) * (p + l).choose a
          = (p + j).choose j * ((p + l).choose a * (p + l - a).choose (p + j - a)) := by
            rw [hsym1]; ring
      _ = ((p + l).choose (p + j) * (p + j).choose j) * (p + j).choose a := by
            rw [← hm1]; ring
      _ = l.choose j * (p + l).choose l * (p + j).choose a := by rw [hm2]; ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hpj),
      Nat.choose_eq_zero_of_lt (by omega : p + l - a < l - j)]
    simp

private lemma alternating_sum_choose_add_eq_zero {h a : ℕ} (hah : a < h) (p : ℕ) :
    ∑ j ∈ Finset.range (h + 1),
      (-1 : ℚ) ^ j * (h.choose j : ℚ) * ((p + j).choose a : ℚ) = 0 := by
  have hexp : ∀ j : ℕ, ((p + j).choose a : ℚ) =
      ∑ b ∈ Finset.range (a + 1), (j.choose b : ℚ) * (p.choose (a - b) : ℚ) := fun j ↦ by
    rw [add_comm p j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ j.choose x * p.choose y) a]
    push_cast; rfl
  simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hbh : b < h := (Finset.mem_range_succ_iff.mp hb).trans_lt hah
  rw [show (∑ j ∈ Finset.range (h + 1),
      (-1 : ℚ) ^ j * (h.choose j : ℚ) * ((j.choose b : ℚ) * (p.choose (a - b) : ℚ))) =
      (p.choose (a - b) : ℚ) * ∑ j ∈ Finset.range (h + 1),
        (-1 : ℚ) ^ j * ((h.choose j * j.choose b : ℕ) : ℚ) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring]
  have hIcc : (∑ j ∈ Finset.range (h + 1),
      (-1 : ℚ) ^ j * ((h.choose j * j.choose b : ℕ) : ℚ)) =
      ∑ j ∈ Finset.Icc b h, (-1 : ℚ) ^ j * ((h.choose j * j.choose b : ℕ) : ℚ) := by
    symm; refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) fun j hj hnot ↦ ?_
    have hjh := Finset.mem_range_succ_iff.mp hj
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun hge ↦ hnot (Finset.mem_Icc.mpr ⟨hge, hjh⟩))]
    simp
  rw [hIcc, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show h + 1 - b = (h - b) + 1 by omega]
  have hterm : ∀ m ∈ Finset.range ((h - b) + 1),
      (-1 : ℚ) ^ (b + m) * ((h.choose (b + m) * (b + m).choose b : ℕ) : ℚ) =
        ((-1 : ℚ) ^ b * (h.choose b : ℚ)) * ((-1 : ℚ) ^ m * ((h - b).choose m : ℚ)) := fun m _ ↦ by
    have hm := Nat.choose_mul (n := h) (k := b + m) (s := b) (Nat.le_add_right b m)
    rw [Nat.add_sub_cancel_left] at hm; rw [hm, pow_add]; push_cast; ring
  have halt := congrArg (Int.cast : ℤ → ℚ)
    (Int.alternating_sum_range_choose_of_ne (n := h - b) (by omega))
  push_cast at halt
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, halt, mul_zero, mul_zero]

private lemma sum_choose_hahn_nat {k l h a j : ℕ}
    (hh : h ≤ min k l) (hah : a < h) (hjh : j ≤ h) :
    ∑ x ∈ Finset.range (min k l + 1),
      k.choose x * (k - x).choose (h - j) * x.choose j * (l.choose x * x.choose a) =
    k.choose h * h.choose j * l.choose a * (k - h + l - a).choose (l - j) := by
  set M := min k l
  have hhl : h ≤ l := hh.trans (min_le_right k l)
  have hal : a ≤ l := hah.le.trans hhl
  have hjM : j ≤ M := hjh.trans hh
  have hIcc : (∑ x ∈ Finset.range (M + 1),
      k.choose x * (k - x).choose (h - j) * x.choose j * (l.choose x * x.choose a)) =
      ∑ x ∈ Finset.Icc j M,
        k.choose x * (k - x).choose (h - j) * x.choose j * (l.choose x * x.choose a) := by
    symm; refine Finset.sum_subset (fun x hx ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2)) fun x hx hnot ↦ ?_
    have hxM := Finset.mem_range_succ_iff.mp hx
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun hge ↦
      hnot (Finset.mem_Icc.mpr ⟨hge, hxM⟩))]; simp
  rw [hIcc, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show M + 1 - j = (M - j) + 1 by omega]
  have hterm_y : ∀ y ∈ Finset.range ((M - j) + 1),
      k.choose (j + y) * (k - (j + y)).choose (h - j) * (j + y).choose j *
        (l.choose (j + y) * (j + y).choose a) =
      (k.choose h * h.choose j * l.choose a) *
        ((k - h).choose y * (l - a).choose ((l - j) - y)) := fun y hy ↦ by
    have hyM := Finset.mem_range_succ_iff.mp hy
    have hjyl : j + y ≤ l := by have := min_le_right k l; omega
    have hk1 := Nat.choose_mul (n := k) (k := j + y) (s := j) (Nat.le_add_right j y)
    rw [Nat.add_sub_cancel_left] at hk1
    have hk2 := choose_mul_sub_choose_comm (k - j) y (h - j)
    rw [show k - j - (h - j) = k - h by omega] at hk2
    have hk3 := (Nat.choose_mul (n := k) (k := h) (s := j) hjh).symm
    have hleft : k.choose (j + y) * (k - (j + y)).choose (h - j) * (j + y).choose j =
        k.choose h * h.choose j * (k - h).choose y := by
      rw [show k - (j + y) = k - j - y by omega]
      calc
        k.choose (j + y) * (k - j - y).choose (h - j) * (j + y).choose j
            = (k.choose (j + y) * (j + y).choose j) * (k - j - y).choose (h - j) := by ring
        _ = k.choose j * ((k - j).choose y * (k - j - y).choose (h - j)) := by rw [hk1]; ring
        _ = (k.choose j * (k - j).choose (h - j)) * (k - h).choose y := by rw [hk2]; ring
        _ = k.choose h * h.choose j * (k - h).choose y := by rw [hk3]
    have hright : l.choose (j + y) * (j + y).choose a =
        l.choose a * (l - a).choose ((l - j) - y) := by
      by_cases hay : a ≤ j + y
      · rw [Nat.choose_mul (n := l) (k := j + y) (s := a) hay,
          show (l - a).choose (j + y - a) = (l - a).choose ((l - j) - y) from by
            rw [show (l - j) - y = (l - a) - (j + y - a) by omega]
            exact (Nat.choose_symm (by omega : j + y - a ≤ l - a)).symm]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hay),
          Nat.choose_eq_zero_of_lt (by omega : l - a < (l - j) - y), mul_zero, mul_zero]
    rw [hleft, hright]; ring
  rw [Finset.sum_congr rfl hterm_y, ← Finset.mul_sum]
  have hext_y : (∑ y ∈ Finset.range ((M - j) + 1),
      (k - h).choose y * (l - a).choose ((l - j) - y)) =
      ∑ y ∈ Finset.range ((l - j) + 1), (k - h).choose y * (l - a).choose ((l - j) - y) := by
    refine Finset.sum_subset (Finset.range_mono (by have := min_le_right k l; omega))
      fun y hy hnot ↦ ?_
    have hgt := Nat.lt_of_not_ge fun hle ↦ hnot (Finset.mem_range_succ_iff.mpr hle)
    have hyl := Finset.mem_range_succ_iff.mp hy
    have hMk : M = k := by
      rcases le_total k l with hkl | hlk
      · exact min_eq_left hkl
      · exfalso; have := min_eq_right hlk; omega
    rw [Nat.choose_eq_zero_of_lt (by omega : k - h < y), zero_mul]
  rw [hext_y, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ (k - h).choose x * (l - a).choose y) (l - j), ← Nat.add_choose_eq,
    show k - h + (l - a) = k - h + l - a by omega]

private lemma sum_weight_hahnQ_mul_eval_binomPoly_eq_zero {k l h a : ℕ}
    (hh : h ≤ min k l) (hah : a < h) :
    ∑ x ∈ Finset.range (min k l + 1),
      (k.choose x : ℚ) * (l.choose x : ℚ) *
        (Polynomial.hahnQ ℚ h l k).eval (x : ℚ) * (binomPoly a).eval (x : ℚ) = 0 := by
  set M := min k l
  have hhk : h ≤ k := hh.trans (min_le_left k l)
  have hhl : h ≤ l := hh.trans (min_le_right k l)
  have hexp_x : ∀ x ∈ Finset.range (M + 1),
      (k.choose x : ℚ) * (l.choose x : ℚ) *
        (Polynomial.hahnQ ℚ h l k).eval (x : ℚ) * (binomPoly a).eval (x : ℚ) =
      (k.choose h : ℚ)⁻¹ * ∑ j ∈ Finset.range (h + 1),
        (-1 : ℚ) ^ j * (((k - h + j).choose j : ℚ) / (l.choose j : ℚ)) *
          ((k.choose x * (k - x).choose (h - j) * x.choose j *
            (l.choose x * x.choose a) : ℕ) : ℚ) := fun x hx ↦ by
    rw [eval_binomPoly_nat, Polynomial.eval_hahnQ_eq_binom_sum ℚ hhk hhl
      ((Finset.mem_range_succ_iff.mp hx).trans (min_le_left k l)),
      ← mul_assoc, mul_comm ((k.choose x : ℚ) * (l.choose x : ℚ)), mul_assoc, mul_assoc,
      Finset.sum_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [Finset.sum_congr rfl hexp_x, ← Finset.mul_sum, Finset.sum_comm]
  have hterm_j : ∀ j ∈ Finset.range (h + 1),
      (∑ x ∈ Finset.range (M + 1),
        (-1 : ℚ) ^ j * (((k - h + j).choose j : ℚ) / (l.choose j : ℚ)) *
          ((k.choose x * (k - x).choose (h - j) * x.choose j *
            (l.choose x * x.choose a) : ℕ) : ℚ)) =
      (((k.choose h : ℚ) * (l.choose a : ℚ) * ((k - h + l).choose l : ℚ)) /
        ((k - h + l).choose a : ℚ)) *
        ((-1 : ℚ) ^ j * (h.choose j : ℚ) * ((k - h + j).choose a : ℚ)) := fun j hj ↦ by
    have hjh := Finset.mem_range_succ_iff.mp hj
    have hjl := hjh.trans hhl
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_choose_hahn_nat hh hah hjh]
    have hlj_ne : (l.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjl).ne'
    have hkla_ne : ((k - h + l).choose a : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : a ≤ k - h + l)).ne'
    have hvc : (((k - h + j).choose j : ℚ) * ((k - h + l - a).choose (l - j) : ℚ) *
        ((k - h + l).choose a : ℚ)) =
        (l.choose j : ℚ) * ((k - h + l).choose l : ℚ) * ((k - h + j).choose a : ℚ) := by
      exact_mod_cast choose_vandermonde_cancel (k - h) l j a hjl (by omega)
    have hdiv : (((k - h + j).choose j : ℚ) / (l.choose j : ℚ)) *
        ((k - h + l - a).choose (l - j) : ℚ) =
        (((k - h + l).choose l : ℚ) / ((k - h + l).choose a : ℚ)) *
          ((k - h + j).choose a : ℚ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hlj_ne hkla_ne]
      linear_combination hvc
    push_cast
    linear_combination (-1 : ℚ) ^ j * (k.choose h : ℚ) * (h.choose j : ℚ) *
      (l.choose a : ℚ) * hdiv
  rw [Finset.sum_congr rfl hterm_j, ← Finset.mul_sum,
    alternating_sum_choose_add_eq_zero hah (k - h), mul_zero, mul_zero]

private lemma sum_weight_eval_mul_eq_zero_of_basis (M h : ℕ) (w : ℕ → ℚ) (Q : Polynomial ℚ)
    (B : ℕ → Polynomial ℚ)
    (hB : ∀ j < h, (B j).natDegree = j ∧ B j ≠ 0 ∧
      ∑ x ∈ Finset.range (M + 1), w x * Q.eval (x : ℚ) * (B j).eval (x : ℚ) = 0)
    (D : Polynomial ℚ) (hD : D = 0 ∨ D.natDegree < h) :
    ∑ x ∈ Finset.range (M + 1), w x * Q.eval (x : ℚ) * D.eval (x : ℚ) = 0 := by
  induction hn : D.natDegree using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases hD0 : D = 0
    · simp [hD0]
    · have hn_lt : n < h := by
        rcases hD with rfl | hlt
        · exact absurd rfl hD0
        · omega
      obtain ⟨hdegB, hneB, horthB⟩ := hB n hn_lt
      let c : ℚ := D.leadingCoeff / (B n).leadingCoeff
      let D' : Polynomial ℚ := D - Polynomial.C c * B n
      have hdeg_le : D'.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans
        (max_le hn.le ((Polynomial.natDegree_C_mul_le _ _).trans hdegB.le))
      have hcoeff_n : D'.coeff n = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          show D.coeff n = D.leadingCoeff by rw [← hn, Polynomial.leadingCoeff],
          show (B n).coeff n = (B n).leadingCoeff by rw [Polynomial.leadingCoeff, hdegB],
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hneB), sub_self]
      have hD'_orth : ∑ x ∈ Finset.range (M + 1), w x * Q.eval (x : ℚ) * D'.eval (x : ℚ) = 0 := by
        by_cases hD'0 : D' = 0
        · simp [hD'0]
        · have hlt : D'.natDegree < n := lt_of_le_of_ne hdeg_le fun heq ↦
            Polynomial.leadingCoeff_ne_zero.mpr hD'0
              (by rw [Polynomial.leadingCoeff, heq, hcoeff_n])
          exact ih D'.natDegree hlt D' (Or.inr (hlt.trans hn_lt)) rfl
      have hsplit : (∑ x ∈ Finset.range (M + 1), w x * Q.eval (x : ℚ) * D.eval (x : ℚ)) =
          (∑ x ∈ Finset.range (M + 1), w x * Q.eval (x : ℚ) * D'.eval (x : ℚ)) +
          c * ∑ x ∈ Finset.range (M + 1), w x * Q.eval (x : ℚ) * (B n).eval (x : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hev : D'.eval (x : ℚ) = D.eval (x : ℚ) - c * (B n).eval (x : ℚ) := by simp [D']
        rw [hev]; ring
      rw [hsplit, hD'_orth, horthB, mul_zero, add_zero]

private lemma eval_sphericalPoly_eq_hahnQ {k l h : ℕ} (hh : h ≤ min k l) :
    ∀ x ≤ min k l,
      (sphericalPoly k l h).eval (x : ℚ) = (Polynomial.hahnQ ℚ h l k).eval (x : ℚ) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    set M := min k l
    have hhk : h ≤ k := hh.trans (min_le_left k l)
    have hhl : h ≤ l := hh.trans (min_le_right k l)
    let w : ℕ → ℚ := fun x ↦ (k.choose x : ℚ) * (l.choose x : ℚ)
    let P := sphericalPoly k l h
    let Q := Polynomial.hahnQ ℚ h l k
    -- Step 1: Deduce orthogonality of `P` to `Q_j` for all `j < h` by strong induction.
    have horth_PQj : ∀ j < h,
        ∑ x ∈ Finset.range (M + 1), w x * P.eval (x : ℚ) *
          (Polynomial.hahnQ ℚ j l k).eval (x : ℚ) = 0 := fun j hj ↦ by
      have hgrp := sum_sphericalFunction_twoRow_mul_eq_zero_of_ne hh (hj.le.trans hh) hj.ne'
      simp_rw [← eval_sphericalPoly hh, ← eval_sphericalPoly (hj.le.trans hh)] at hgrp
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun g : Perm (Fin (k + l)) ↦ k - finBlockOverlap g)
        (t := Finset.range (M + 1)) (fun g _ ↦ Finset.mem_range_succ_iff.mpr
          (sub_finBlockOverlap_le_min g))] at hgrp
      have hfib : ∀ x ∈ Finset.range (M + 1),
          (∑ g ∈ Finset.univ.filter (fun g : Perm (Fin (k + l)) ↦ k - finBlockOverlap g = x),
            (sphericalPoly k l h).eval ((k - finBlockOverlap g : ℕ) : ℚ) *
              (sphericalPoly k l j).eval ((k - finBlockOverlap g : ℕ) : ℚ)) =
          ((k.factorial * l.factorial : ℕ) : ℚ) *
            (w x * P.eval (x : ℚ) * (Polynomial.hahnQ ℚ j l k).eval (x : ℚ)) := fun x hx ↦ by
        have hxM := Finset.mem_range_succ_iff.mp hx
        have hcongr : ∀ g ∈ Finset.univ.filter
            (fun g : Perm (Fin (k + l)) ↦ k - finBlockOverlap g = x),
            (sphericalPoly k l h).eval ((k - finBlockOverlap g : ℕ) : ℚ) *
              (sphericalPoly k l j).eval ((k - finBlockOverlap g : ℕ) : ℚ) =
            P.eval (x : ℚ) * (Polynomial.hahnQ ℚ j l k).eval (x : ℚ) := fun g hg ↦ by
          rw [(Finset.mem_filter.mp hg).2, ih j hj (hj.le.trans hh) x hxM]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_sub_finBlockOverlap_eq hxM,
          nsmul_eq_mul]
        dsimp only [w, P]; push_cast; ring
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum] at hgrp
      exact (mul_eq_zero.mp hgrp).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne')
    -- Step 2: Subtract the degree-`h` leading term to form `D = P - α Q` of degree `< h`.
    let α : ℚ := P.coeff h / Q.leadingCoeff
    let D : Polynomial ℚ := P - Polynomial.C α * Q
    have hQ_deg : Q.natDegree = h := Polynomial.natDegree_hahnQ ℚ hhk hhl
    have hQ_ne : Q ≠ 0 := Polynomial.hahnQ_ne_zero ℚ h l k
    have hD_deg_le : D.natDegree ≤ h := (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_sphericalPoly_le k l h)
        ((Polynomial.natDegree_C_mul_le _ _).trans hQ_deg.le))
    have hD_coeff : D.coeff h = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        show Q.coeff h = Q.leadingCoeff by rw [← hQ_deg, Polynomial.leadingCoeff],
        div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne), sub_self]
    have hD_lt : D = 0 ∨ D.natDegree < h := by
      by_cases hD0 : D = 0
      · exact Or.inl hD0
      · exact Or.inr (lt_of_le_of_ne hD_deg_le fun heq ↦
          Polynomial.leadingCoeff_ne_zero.mpr hD0 (by rw [Polynomial.leadingCoeff, heq, hD_coeff]))
    -- Step 3: Orthogonality of both `P` and `Q` to degree `< h` forces `∑ w(x) D(x)^2 = 0`.
    have horth_PD :=
      sum_weight_eval_mul_eq_zero_of_basis M h w P (fun j ↦ Polynomial.hahnQ ℚ j l k)
        (fun j hj ↦ ⟨Polynomial.natDegree_hahnQ ℚ (hj.le.trans hhk) (hj.le.trans hhl),
          Polynomial.hahnQ_ne_zero ℚ j l k, horth_PQj j hj⟩) D hD_lt
    have horth_QD := sum_weight_eval_mul_eq_zero_of_basis M h w Q binomPoly
      (fun j hj ↦ ⟨natDegree_binomPoly j, binomPoly_ne_zero j,
        sum_weight_hahnQ_mul_eval_binomPoly_eq_zero hh hj⟩) D hD_lt
    have hsq_sum : ∑ x ∈ Finset.range (M + 1), w x * (D.eval (x : ℚ)) ^ 2 = 0 := by
      have hcomb : (∑ x ∈ Finset.range (M + 1), w x * (D.eval (x : ℚ)) ^ 2) =
          (∑ x ∈ Finset.range (M + 1), w x * P.eval (x : ℚ) * D.eval (x : ℚ)) -
          α * ∑ x ∈ Finset.range (M + 1), w x * Q.eval (x : ℚ) * D.eval (x : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hev : D.eval (x : ℚ) = P.eval (x : ℚ) - α * Q.eval (x : ℚ) := by simp [D]
        rw [sq, hev]; ring
      rw [hcomb, horth_PD, horth_QD, mul_zero, sub_zero]
    have hw_pos : ∀ x ∈ Finset.range (M + 1), 0 < w x := fun x hx ↦ by
      have hxM := Finset.mem_range_succ_iff.mp hx
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (hxM.trans (min_le_left k l))))
        (Nat.cast_pos.mpr (Nat.choose_pos (hxM.trans (min_le_right k l))))
    have hD_eval_zero : ∀ x ∈ Finset.range (M + 1), D.eval (x : ℚ) = 0 := fun x hx ↦
      sq_eq_zero_iff.mp (((Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
        mul_nonneg (hw_pos y hy).le (sq_nonneg _)).mp hsq_sum x hx |> mul_eq_zero.mp).resolve_left
        (hw_pos x hx).ne')
    -- Step 4: Positivity of `w(x)` implies `D(x) = 0` on `{0, ..., M}`, and `x = 0` gives `α = 1`.
    have hα1 : α = 1 := by
      have h0 := hD_eval_zero 0 (Finset.mem_range.mpr (Nat.zero_lt_succ M))
      simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Nat.cast_zero] at h0
      rw [eval_sphericalPoly_zero hh, Polynomial.eval_hahnQ_zero] at h0
      linarith
    intro x hxM
    have hx0 := hD_eval_zero x (Finset.mem_range_succ_iff.mpr hxM)
    simp only [D, hα1, map_one, one_mul, Polynomial.eval_sub] at hx0
    exact sub_eq_zero.mp hx0

end HahnSphericalProof

/-- **Ceccherini-Silberstein–Scarabotti–Tolli Hahn formula for two-row spherical functions**:
over any field `K` of characteristic zero, for `h ≤ min k l` and `g : Equiv.Perm (Fin (k + l))`,
the `finBlockSubgroup k l`-spherical function attached to the two-row Specht character
`Nat.Partition.twoRow (k + l) h` evaluates to `Q_h(k - finBlockOverlap g; l, k)`. -/
theorem sphericalFunction_finBlockSubgroup_twoRow (K : Type*) [Field K] [CharZero K]
    {k l h : ℕ} (hh : h ≤ min k l) (g : Equiv.Perm (Fin (k + l))) :
    (Equiv.Perm.finBlockSubgroup k l).sphericalFunction
      (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) h (by omega)) σ : K)) g =
      (Polynomial.hahnQ K h l k).eval ((k - Equiv.Perm.finBlockOverlap g : ℕ) : K) := by
  have : Fintype (finBlockSubgroup k l) := Fintype.ofFinite _
  have hrat := (eval_sphericalPoly hh g).symm.trans
    (eval_sphericalPoly_eq_hahnQ hh (k - finBlockOverlap g) (sub_finBlockOverlap_le_min g))
  have hK := congrArg (algebraMap ℚ K) hrat
  have hLHS : (algebraMap ℚ K)
      ((finBlockSubgroup k l).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) h (by omega)) σ : ℚ)) g) =
      (finBlockSubgroup k l).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) h (by omega)) σ : K)) g := by
    simp only [Subgroup.sphericalFunction_apply, finsum_eq_sum_of_fintype, map_mul, map_inv₀,
      map_natCast, map_sum, map_intCast]
  have hRHS : (algebraMap ℚ K)
      ((Polynomial.hahnQ ℚ h l k).eval ((k - finBlockOverlap g : ℕ) : ℚ)) =
      (Polynomial.hahnQ K h l k).eval ((k - finBlockOverlap g : ℕ) : K) := by
    rw [← Polynomial.eval_map_apply, Polynomial.map_hahnQ, map_natCast]
  rwa [hLHS, hRHS] at hK

/-- Double-sum `finSumPerm` form of `sphericalFunction_finBlockSubgroup_twoRow` for
`g * Equiv.Perm.finSumPerm σ τ`. -/
theorem avg_finSumPerm_spechtChar_twoRow (K : Type*) [Field K] [CharZero K]
    {k l h : ℕ} (hh : h ≤ min k l) (g : Equiv.Perm (Fin (k + l))) :
    ((k.factorial * l.factorial : ℕ) : K)⁻¹ *
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin l),
        (TauCeti.spechtChar (Nat.Partition.twoRow (k + l) h (by omega))
          (g * Equiv.Perm.finSumPerm σ τ) : K) =
      (Polynomial.hahnQ K h l k).eval ((k - Equiv.Perm.finBlockOverlap g : ℕ) : K) := by
  have : Fintype (finBlockSubgroup k l) := Fintype.ofFinite _
  have hmain := sphericalFunction_finBlockSubgroup_twoRow K hh g⁻¹
  rw [finBlockOverlap_inv, Subgroup.sphericalFunction_apply, finsum_eq_sum_of_fintype,
    natCard_finBlockSubgroup, inv_inv] at hmain
  rw [← hmain]; congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finSumPermRangeEquiv k l).toEquiv _ _ fun p ↦ ?_
  change (TauCeti.spechtChar _ (g * finSumPerm p.1 p.2) : K) =
    (TauCeti.spechtChar _ (g * (finSumPermRangeEquiv k l p : Perm (Fin (k + l)))) : K)
  rw [coe_finSumPermRangeEquiv_apply]

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Concrete `(k, l) = (2, 2)` witness on `S_4`: evaluates the two-row spherical functions for
`h = 0, 1, 2` across all three double cosets (`1`, `swap 0 2`, and `swap 0 2 * swap 1 3`). -/
theorem sphericalFunction_finBlockSubgroup_two_two_witness :
    let ω (h : ℕ) (hh : h ≤ min 2 2) := (finBlockSubgroup 2 2).sphericalFunction
      (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow 4 h (by omega)) σ : ℚ))
    let g₁ : Perm (Fin 4) := Equiv.swap 0 2
    let g₂ : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    ω 0 (by decide) 1 = 1 ∧ ω 1 (by decide) 1 = 1 ∧ ω 2 (by decide) 1 = 1 ∧
      ω 0 (by decide) g₁ = 1 ∧ ω 1 (by decide) g₁ = 0 ∧ ω 2 (by decide) g₁ = -1 / 2 ∧
      ω 0 (by decide) g₂ = 1 ∧ ω 1 (by decide) g₂ = -1 ∧ ω 2 (by decide) g₂ = 1 := by
  dsimp only
  have hov0 : finBlockOverlap (k := 2) (l := 2) 1 = 2 := finBlockOverlap_one
  have hov1 : finBlockOverlap (k := 2) (l := 2) (Equiv.swap 0 2) = 1 := by
    rw [finBlockOverlap_def]; decide
  have hov2 : finBlockOverlap (k := 2) (l := 2) (Equiv.swap 0 2 * Equiv.swap 1 3) = 0 := by
    rw [finBlockOverlap_def]; decide
  have h1 := sphericalFunction_finBlockSubgroup_twoRow ℚ (k := 2) (l := 2) (h := 1) (by decide)
  have h2 := sphericalFunction_finBlockSubgroup_twoRow ℚ (k := 2) (l := 2) (h := 2) (by decide)
  have h0 : ∀ g : Perm (Fin 4),
      (finBlockSubgroup 2 2).sphericalFunction
        (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow 4 0 (by omega)) σ : ℚ)) g = 1 :=
    fun g ↦ by
      rw [sphericalFunction_finBlockSubgroup_twoRow ℚ (k := 2) (l := 2) (h := 0) (by decide),
        Polynomial.hahnQ_zero, Polynomial.eval_one]
  refine ⟨h0 1, ?_, ?_, h0 _, ?_, ?_, h0 _, ?_, ?_⟩
  · rw [h1, hov0]; norm_num [Polynomial.eval_hahnQ_zero]
  · rw [h2, hov0]; norm_num [Polynomial.eval_hahnQ_zero]
  · rw [h1, hov1]; norm_num [Polynomial.hahnQ_witness_one.2.2.1]
  · rw [h2, hov1]; norm_num [Polynomial.hahnQ_witness_two.2.2.1]
  · rw [h1, hov2]; norm_num [Polynomial.hahnQ_witness_one.2.2.2.1]
  · rw [h2, hov2]; norm_num [Polynomial.hahnQ_witness_two.2.2.2]

/-- Concrete `(k, l) = (2, 1)` vanishing witness for the sign partition `ones 3` on `S_3`,
paired with non-vanishing for `twoRow 3 1` and two-column Schur dimension evaluations. -/
theorem sum_finBlockSubgroup_two_one_ones_witness :
    (∀ g : Perm (Fin 3),
      ∑ᶠ u : finBlockSubgroup 2 1,
        TauCeti.spechtChar (TauCeti.Nat.Partition.ones 3) (g⁻¹ * (u : Perm (Fin 3))) = 0) ∧
    (finBlockSubgroup 2 1).sphericalFunction
      (fun σ ↦ (TauCeti.spechtChar (Nat.Partition.twoRow 3 1 (by decide)) σ : ℚ))
      (Equiv.swap 0 2) = -1 / 2 ∧
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow 4 2 (by decide))) = 2 ∧
    MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : ℕ))
      (TauCeti.schurPoly (Fin 3) ℕ (Nat.Partition.twoRow 4 2 (by decide)).conjugate) = 6 := by
  refine ⟨fun g ↦ sum_finBlockSubgroup_spechtChar_eq_zero_of_not_twoRow (k := 2) (l := 1) ?_ g,
    ?_, ?_, ?_⟩
  · rintro ⟨h, hh, heq⟩
    have hcard := congrArg (fun p : (3 : ℕ).Partition ↦ (p.parts.sort (· ≥ ·)).length) heq
    rw [Multiset.length_sort, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate,
      Nat.Partition.sort_parts_twoRow] at hcard
    split_ifs at hcard <;> simp at hcard
  · have hov : finBlockOverlap (k := 2) (l := 1) (Equiv.swap 0 2) = 1 := by
      rw [finBlockOverlap_def]; decide
    rw [sphericalFunction_finBlockSubgroup_twoRow ℚ (k := 2) (l := 1) (h := 1) (by decide),
      hov, Polynomial.hahnQ_one]
    norm_num
  · rw [Nat.Partition.finrank_spechtModule_twoRow (by decide)]; decide
  · rw [Nat.Partition.eval_one_schurPoly_twoRow_conjugate (by decide), Fintype.card_fin]; decide

end Equiv.Perm
