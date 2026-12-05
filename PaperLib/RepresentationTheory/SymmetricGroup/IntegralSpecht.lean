module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.Dominance
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.Symmetric.Specht.Garnir
public import TauCeti.RepresentationTheory.Symmetric.Specht.SelfDual
public import TauCeti.RepresentationTheory.Symmetric.Vanishing

import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.BigOperators.Finset.Swap
import TauCeti.Algebra.Order.BigOperators.Sum.LtSum
import TauCeti.Combinatorics.Young.StandardTableau.Order
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Symmetric.Dominance
import TauCeti.RepresentationTheory.Symmetric.Factorization
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Integral Specht Modules, Arbitrary-Ring Standard Basis, Base Change, and Modular Submodule Theory

This module develops the integral and arbitrary-characteristic theory of Specht modules
$S_R^\mu \subseteq M_R^\mu$ over any commutative ring $R$ and any field $k$ (including
characteristic $2$), following G. D. James, *The Representation Theory of the Symmetric Groups*,
Chapters 4, 7, and 8:

1. **Integral Garnir straightening and standard basis**: grouping the integral Garnir relation by
   left cosets of $H = G_X \cap C(t)$ and cancelling $\lvert H \rvert > 0$ in $M_{\mathbb{Z}}^\mu$
   yields $e_t = -\sum_{c \neq 1H} \mathrm{sgn}(\bar{c})\, e_{\bar{c} t}$ over $\mathbb{Z}$ and
   every commutative ring $R$. Together with dominance-order triangularity, this produces an
   explicit standard polytabloid $R$-basis of $S_R^\mu$, proving freeness and rank $f^\mu$.
2. **Base change, quotient reduction, and characteristic-zero absolute simplicity**: for any
   commutative algebra $R \to S$, we construct canonical $\mathfrak{S}_n$-equivariant isomorphisms
   $S \otimes_R S_R^\mu \simeq S_S^\mu$ and
   $S[\mathfrak{S}_n] \otimes_{R[\mathfrak{S}_n]} S_R^\mu \simeq S_S^\mu$ sending
   $1 \otimes e_t^R \mapsto e_t^S$, deduce quotient reductions $S_R^\mu / I S_R^\mu \simeq S_k^\mu$,
   and show that $S_K^\mu$ is simple with scalar endomorphism algebra over any field $K$ of
   characteristic zero.
3. **Arbitrary-characteristic James Lemma, Submodule Theorem, simple head $D_k^\mu$, and Dominance
   Lemma**: transferring integral antisymmetrizer vanishing along $\mathbb{Z} \to R$ avoids
   dividing by $2$ and gives $b_t \cdot v = \langle e_t, v \rangle e_t$ over any commutative ring
   $R$, yielding James's submodule theorem, the unique maximal submodule $\mathrm{rad}(S_k^\mu)$
   and simple head $D_k^\mu = S_k^\mu / \mathrm{rad}(S_k^\mu)$ over any field $k$, and James's
   dominance lemma over any commutative ring.

## Main declarations (`namespace RepresentationTheory.SymmetricGroup`)

* Garnir & basis: `asAlgebraHom_antisymmetrizerOn_polytabloid_int_eq_zero`,
  `garnirCosetPolytabloid`, `sum_garnirCosetPolytabloid_eq_zero`,
  `polytabloid_eq_neg_sum_garnirCoset`, `polytabloid_mem_span_polytabloid_standard_ring`,
  `spechtSubrepresentation_eq_span_standard_ring`, `linearIndependent_polytabloid_ring`,
  `standardPolytabloidBasisRing`, `spechtModuleStandardBasisRing`, `moduleFree_spechtModule`,
  `finrank_spechtModule_ring`.
* Base change & char-zero simplicity: `spechtSubrepresentationBaseChangeEquiv`,
  `spechtModuleBaseChangeRepEquiv`, `spechtModuleBaseChangeEquiv`, `spechtModuleBaseChangeFDRepIso`,
  `spechtModuleBalancedExtensionEquiv`, `spechtModuleQuotientRepEquiv`, `spechtModuleQuotientEquiv`,
  `spechtModuleQuotSMulTopEquiv`, `isSimpleModule_spechtModule_of_charZero`,
  `exists_eq_smul_id_end_spechtModule_of_charZero`.
* Arbitrary-characteristic James theory & witnesses:
  `asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring`,
  `asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid`, `spechtModuleRadical`,
  `spechtSubrepresentation_le_or_le_orthogonal_field`, `le_spechtModuleRadical_of_lt_top`,
  `eq_spechtModuleRadical_of_isCoatom`, `spechtHead`, `isSimpleModule_spechtHead`,
  `asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates_ring`,
  `finrank_spechtModule_two_one_int`, `finrank_spechtModule_two_one_zmodTwo`,
  `spechtModuleRadical_two_one_zmodTwo_ne_top`, `isSimpleModule_spechtHead_two_one_zmodTwo`.
-/

public section

open CategoryTheory TauCeti TauCeti.YoungTableau
open scoped BigOperators MonoidAlgebra Pointwise TensorProduct

namespace RepresentationTheory.SymmetricGroup

universe u v

/-! ### Private Scalar-Transport and Torsion-Freeness Helpers -/

section Helpers
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

private theorem nsmul_right_injective_monoidAlgebra_int {X : Type*} {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun w : MonoidAlgebra ℤ X ↦ k • w) := fun v w h ↦ by
  ext x; have hx := congrArg (fun u : MonoidAlgebra ℤ X ↦ u.coeff x) h
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, nsmul_eq_mul] at hx
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) hx

private noncomputable def permModuleScalarMap {n : ℕ} (μ : n.Partition) :
    (permutationModule (R := R) μ).V →ₗ[R] (permutationModule (R := S) μ).V :=
  ((baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin n))
    (Equiv.Perm (Fin n) ⧸ youngSubgroup μ)).toLinearMap.restrictScalars R).comp
    (TensorProduct.mk R S (permutationModule (R := R) μ).V 1)

private theorem permModuleScalarMap_single {n : ℕ} (μ : n.Partition)
    (q : Equiv.Perm (Fin n) ⧸ youngSubgroup μ) (r : R) :
    permModuleScalarMap R S μ (MonoidAlgebra.single q r) =
      MonoidAlgebra.single q (algebraMap R S r) := by
  simp [permModuleScalarMap, Algebra.smul_def]

private theorem permModuleScalarMap_rho {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n))
    (v : (permutationModule (R := R) μ).V) :
    permModuleScalarMap R S μ ((permutationModule (R := R) μ).ρ σ v) =
      (permutationModule (R := S) μ).ρ σ (permModuleScalarMap R S μ v) := by
  have h := LinearMap.congr_fun ((baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin n))
    (Equiv.Perm (Fin n) ⧸ youngSubgroup μ)).isIntertwining' σ) (1 ⊗ₜ[R] v)
  simpa only [permModuleScalarMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, _root_.Representation.Equiv.coe_toLinearMap,
    _root_.Representation.baseChange_apply, LinearMap.baseChange_tmul] using h

private theorem permModuleScalarMap_polytabloid {μ : YoungDiagram} (t : YoungTableau μ) :
    permModuleScalarMap R S (shapePartition μ) (polytabloid (R := R) t) =
      polytabloid (R := S) t := by
  classical
  rw [polytabloid_eq_sum, polytabloid_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [map_smul, permModuleScalarMap_single, map_one, ← algebraMap_smul S, map_intCast]

private theorem baseChangeOfMulActionEquiv_tmul_polytabloid {μ : YoungDiagram} (a : S)
    (t : YoungTableau μ) :
    baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
        (a ⊗ₜ[R] polytabloid (R := R) t) = a • polytabloid (R := S) t := by
  have ht : a ⊗ₜ[R] polytabloid (R := R) t = a • (1 ⊗ₜ[R] polytabloid (R := R) t) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul]; exact congrArg (a • ·) (permModuleScalarMap_polytabloid R S t)

private theorem permModuleScalarMap_asAlgebraHom_columnAntisymmetrizer {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) (v : (permutationModule (R := R) μ).V) :
    permModuleScalarMap R S μ
        ((permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) v) =
      (permutationModule (R := S) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := S) t)
        (permModuleScalarMap R S μ v) := by
  classical
  rw [asAlgebraHom_columnAntisymmetrizer_apply, asAlgebraHom_columnAntisymmetrizer_apply, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [map_smul, permModuleScalarMap_rho, ← algebraMap_smul S, map_intCast]

end Helpers

/-! ### Part 1: Integral Garnir Relations, Straightening, and Arbitrary-Ring Standard Basis -/

section IntegralGarnir
variable {μ : YoungDiagram}

/-- **Integral Garnir relation.** If every label of `X` lies in a column of `μ` of length at most
`r` and `r < X.card`, then `antisymmetrizerOn ℤ X` annihilates `polytabloid (R := ℤ) t`. -/
theorem asAlgebraHom_antisymmetrizerOn_polytabloid_int_eq_zero (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) :
    (permutationModule (R := ℤ) (shapePartition μ)).ρ.asAlgebraHom (antisymmetrizerOn ℤ X)
        (polytabloid (R := ℤ) t) = 0 := by
  classical
  rw [polytabloid_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [map_smul]
  suffices h0 : (permutationModule (R := ℤ) (shapePartition μ)).ρ.asAlgebraHom
      (antisymmetrizerOn ℤ X) (MonoidAlgebra.single (q.1 • tabloid t) (1 : ℤ)) = 0 by
    rw [h0, smul_zero]
  obtain ⟨x, hx, y, hy, hxy, hrow⟩ := exists_ne_rowIndex_relabel_eq t hX hcard q.2
  refine asAlgebraHom_antisymmetrizerOn_apply_eq_zero
    (nsmul_right_injective_monoidAlgebra_int two_ne_zero) _
    (fun k hk ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ hx)) fun h ↦ hk (h ▸ hy))
    (Equiv.Perm.sign_swap hxy) ?_
  rw [Representation.ofMulAction_single, ← tabloid_relabel]
  exact congrArg (MonoidAlgebra.single · (1 : ℤ))
    (smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hrow))

/-- **Integral Garnir relation as a signed sum of polytabloids.** -/
theorem sum_sign_smul_polytabloid_relabel_int_eq_zero (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) [DecidablePred fun σ : Equiv.Perm (Fin μ.card) ↦ ∀ k ∉ X, σ k = k] :
    ∑ σ ∈ ({σ : Equiv.Perm (Fin μ.card) | ∀ k ∉ X, σ k = k} : Finset (Equiv.Perm (Fin μ.card))),
        (Equiv.Perm.sign σ : ℤ) • polytabloid (R := ℤ) (relabel σ t) = 0 := by
  have h := asAlgebraHom_antisymmetrizerOn_polytabloid_int_eq_zero t hX hcard
  rw [asAlgebraHom_antisymmetrizerOn_apply] at h; simpa only [polytabloid_relabel, Int.cast_id]

/-- The subgroup of permutations of `Fin μ.card` supported on a subset `X`. -/
abbrev garnirSupportSubgroup (X : Finset (Fin μ.card)) : Subgroup (Equiv.Perm (Fin μ.card)) :=
  fixingSubgroup (Equiv.Perm (Fin μ.card)) ((X : Set (Fin μ.card))ᶜ)

/-- The internal subgroup `H = G_X ∩ colSubgroup t` inside `garnirSupportSubgroup X`. -/
abbrev garnirInternalSubgroup (t : YoungTableau μ) (X : Finset (Fin μ.card)) :
    Subgroup (garnirSupportSubgroup X) :=
  (colSubgroup t).subgroupOf (garnirSupportSubgroup X)

/-- Signed polytabloid `sgn(σ) • e_{σ t}` descends to left cosets `G_X ⧸ (G_X ∩ C(t))`. -/
noncomputable def garnirCosetPolytabloid (R : Type u) [CommRing R] (t : YoungTableau μ)
    (X : Finset (Fin μ.card)) (c : garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X) :
    (permutationModule (R := R) (shapePartition μ)).V :=
  Quotient.liftOn' c
    (fun σ : garnirSupportSubgroup X ↦
      ((Equiv.Perm.sign σ.1 : ℤ) : R) • polytabloid (R := R) (relabel σ.1 t))
    (fun σ₁ σ₂ hrel ↦ by
      have hmem : (σ₁⁻¹ * σ₂ : garnirSupportSubgroup X).1 ∈ colSubgroup t :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
      set h : Equiv.Perm (Fin μ.card) := (σ₁⁻¹ * σ₂ : garnirSupportSubgroup X).1
      have hσ₂ : σ₂.1 = σ₁.1 * h := by simp [h]
      have hsq : ((Equiv.Perm.sign h : ℤ) : R) * ((Equiv.Perm.sign h : ℤ) : R) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hs | hs <;> simp [hs]
      rw [hσ₂, map_mul, Units.val_mul, Int.cast_mul]
      conv_rhs =>
        rw [polytabloid_relabel, map_mul, mul_apply_eq_comp, ← polytabloid_relabel,
          polytabloid_relabel_of_mem_colSubgroup hmem, map_smul, ← polytabloid_relabel]
      rw [smul_smul, mul_assoc, hsq, mul_one])

/-- Evaluation of `garnirCosetPolytabloid` on a coset representative. -/
@[simp]
theorem garnirCosetPolytabloid_mk (R : Type u) [CommRing R] (t : YoungTableau μ)
    (X : Finset (Fin μ.card)) (σ : garnirSupportSubgroup X) :
    garnirCosetPolytabloid R t X (σ : garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X) =
      ((Equiv.Perm.sign σ.1 : ℤ) : R) • polytabloid (R := R) (relabel σ.1 t) :=
  (rfl)

/-- At the identity coset `1H`, `garnirCosetPolytabloid` evaluates to `polytabloid t`. -/
theorem garnirCosetPolytabloid_one (R : Type u) [CommRing R] (t : YoungTableau μ)
    (X : Finset (Fin μ.card)) :
    garnirCosetPolytabloid R t X
        ((1 : garnirSupportSubgroup X) : garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X) =
      polytabloid (R := R) t := by
  rw [garnirCosetPolytabloid_mk]; simp

private theorem sum_garnirCosetPolytabloid_int_eq_zero (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) [Fintype (garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X)] :
    ∑ c : garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X,
      garnirCosetPolytabloid ℤ t X c = 0 := by
  classical
  let G := garnirSupportSubgroup X; let H := garnirInternalSubgroup t X
  let : Fintype G := Fintype.ofFinite _; let : Fintype H := Fintype.ofFinite _
  let f : G → (permutationModule (R := ℤ) (shapePartition μ)).V := fun σ ↦
    (Equiv.Perm.sign σ.1 : ℤ) • polytabloid (R := ℤ) (relabel σ.1 t)
  have hsum_zero : ∑ σ : G, f σ = 0 :=
    ((Finset.sum_subtype _ (p := (· ∈ G))
      (fun σ ↦ by simp [G, garnirSupportSubgroup, mem_fixingSubgroup_iff])
      (fun σ ↦ (Equiv.Perm.sign σ : ℤ) • polytabloid (R := ℤ) (relabel σ t))).symm).trans
      (sum_sign_smul_polytabloid_relabel_int_eq_zero t hX hcard)
  have hfib : ∑ σ : G, f σ =
      ∑ c : G ⧸ H, ∑ σ ∈ Finset.univ.filter (fun σ : G ↦ (σ : G ⧸ H) = c), f σ := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
      (t := (Finset.univ : Finset (G ⧸ H))) (g := fun σ : G ↦ (σ : G ⧸ H))
      (fun _ _ ↦ Finset.mem_univ _) f).symm
  have hconst : ∀ c : G ⧸ H,
      ∑ σ ∈ Finset.univ.filter (fun σ : G ↦ (σ : G ⧸ H) = c), f σ =
        Fintype.card H • garnirCosetPolytabloid ℤ t X c := fun c ↦ by
    have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : G ↦ (σ : G ⧸ H) = c),
        f σ = garnirCosetPolytabloid ℤ t X c := fun σ hσ ↦ by
      rw [← (Finset.mem_filter.mp hσ).2, garnirCosetPolytabloid_mk]; simp [f]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]; congr 1
    obtain ⟨σ₀, rfl⟩ := QuotientGroup.mk_surjective c
    exact Finset.card_bij
      (fun σ hσ ↦ (⟨σ₀⁻¹ * σ, QuotientGroup.eq.mp (Finset.mem_filter.mp hσ).2.symm⟩ : H))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_left_cancel (congrArg Subtype.val h))
      (fun h _ ↦ ⟨σ₀ * h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        QuotientGroup.eq.mpr (by simp [h.2])⟩, by ext; simp⟩)
  exact nsmul_right_injective_monoidAlgebra_int Fintype.card_pos.ne' <|
    (by rw [Finset.smul_sum]; simpa only [← hconst, ← hfib] using hsum_zero :
      Fintype.card H • ∑ c : G ⧸ H, garnirCosetPolytabloid ℤ t X c = 0).trans (smul_zero _).symm

/-- **Arbitrary-ring Garnir element identity.** -/
theorem sum_garnirCosetPolytabloid_eq_zero (R : Type u) [CommRing R] (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) [Fintype (garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X)] :
    ∑ c : garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X,
      garnirCosetPolytabloid R t X c = 0 := by
  have hmap := congrArg (permModuleScalarMap ℤ R (shapePartition μ))
    (sum_garnirCosetPolytabloid_int_eq_zero t hX hcard)
  rw [map_sum, map_zero] at hmap; rw [← hmap]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective c
  rw [garnirCosetPolytabloid_mk, garnirCosetPolytabloid_mk, map_smul,
    permModuleScalarMap_polytabloid, ← Int.cast_smul_eq_zsmul R, Int.cast_id]

/-- **Division-free Garnir rewriting formula over any commutative ring `R`.** -/
theorem polytabloid_eq_neg_sum_garnirCoset (R : Type u) [CommRing R] (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) [Fintype (garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X)]
    [DecidableEq (garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X)] :
    polytabloid (R := R) t =
      - ∑ c ∈ Finset.univ.erase
          ((1 : garnirSupportSubgroup X) : garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X),
          garnirCosetPolytabloid R t X c := by
  have hsum := sum_garnirCosetPolytabloid_eq_zero R t hX hcard
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _), garnirCosetPolytabloid_one] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- **Abstract straightening step over any commutative ring `R`.** -/
theorem polytabloid_mem_span_polytabloid_relabel_ring (R : Type u) [CommRing R] (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) :
    polytabloid (R := R) t ∈ Submodule.span R
      ((fun σ ↦ polytabloid (R := R) (relabel σ t)) ''
        {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∉ colSubgroup t}) := by
  classical
  let : Fintype (garnirSupportSubgroup X ⧸ garnirInternalSubgroup t X) := Fintype.ofFinite _
  rw [polytabloid_eq_neg_sum_garnirCoset R t hX hcard]
  refine neg_mem (Submodule.sum_mem _ fun c hc ↦ ?_)
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective c
  rw [garnirCosetPolytabloid_mk]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.1,
    ⟨fun k hk ↦ (mem_fixingSubgroup_iff _).mp σ.2 k (by simpa using hk), fun hcol ↦
      (Finset.mem_erase.mp hc).1 (QuotientGroup.eq.mpr <| by
        change (σ⁻¹ * 1 : garnirSupportSubgroup X).1 ∈ colSubgroup t
        simpa only [mul_one, Subgroup.coe_inv] using inv_mem hcol)⟩, rfl⟩)

/-- **Garnir straightening step at a Garnir set over any commutative ring `R`.** -/
theorem polytabloid_mem_span_polytabloid_relabel_garnirSet_ring (R : Type u) [CommRing R]
    (t : YoungTableau μ) {i j : ℕ} (h : (i, j + 1) ∈ μ) :
    polytabloid (R := R) t ∈ Submodule.span R
      ((fun σ ↦ polytabloid (R := R) (relabel σ t)) ''
        {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ garnirSet t i j, σ k = k) ∧
          (garnirSetLeft t i j).image σ ≠ garnirSetLeft t i j}) := by
  have hindex : {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ garnirSet t i j, σ k = k) ∧
        σ ∉ colSubgroup t} =
      {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ garnirSet t i j, σ k = k) ∧
        (garnirSetLeft t i j).image σ ≠ garnirSetLeft t i j} := by
    ext σ; exact and_congr_right fun hσ ↦ not_congr (mem_colSubgroup_iff_image_garnirSetLeft_eq hσ)
  rw [← hindex]
  exact polytabloid_mem_span_polytabloid_relabel_ring R t
    (fun _ hk ↦ colLen_colIndex_le_colLen_of_mem_garnirSet hk)
    (by rw [card_garnirSet t h]; exact Nat.lt_succ_self _)

/-! #### Straightening Measure and Induction -/

private def colMoment (t : YoungTableau μ) : ℕ := ∑ k : Fin μ.card, colIndex t k * (k : ℕ)

private def rowMoment (t : YoungTableau μ) : ℕ := ∑ k : Fin μ.card, rowIndex t k * (k : ℕ)

private def straightWeight (t : YoungTableau μ) : ℕ := (μ.card ^ 3 + 1) * colMoment t + rowMoment t

private def straightBound (μ : YoungDiagram) : ℕ := (μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3

private theorem moment_le (f : Fin μ.card → ℕ) (hf : ∀ k, f k ≤ μ.card) :
    ∑ k : Fin μ.card, f k * (k : ℕ) ≤ μ.card ^ 3 :=
  calc ∑ k : Fin μ.card, f k * (k : ℕ) ≤ ∑ _k : Fin μ.card, μ.card * μ.card :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul (hf k) (le_of_lt k.isLt)
    _ = μ.card ^ 3 := by simp [pow_three]

private theorem colMoment_le (t : YoungTableau μ) : colMoment t ≤ μ.card ^ 3 :=
  moment_le _ fun k ↦ le_of_lt <| (colIndex_lt_rowLen t k).trans_le <| by
    rw [YoungDiagram.rowLen_eq_card]; exact Finset.card_le_card (Finset.filter_subset ..)

private theorem rowMoment_le (t : YoungTableau μ) : rowMoment t ≤ μ.card ^ 3 :=
  moment_le _ fun k ↦ le_of_lt <| (rowIndex_lt_colLen_zero t k).trans_le <| by
    rw [YoungDiagram.colLen_eq_card]; exact Finset.card_le_card (Finset.filter_subset ..)

private theorem straightWeight_le (t : YoungTableau μ) : straightWeight t ≤ straightBound μ :=
  Nat.add_le_add (Nat.mul_le_mul le_rfl (colMoment_le t)) (rowMoment_le t)

private theorem moment_relabel (f : Fin μ.card → ℕ) (σ : Equiv.Perm (Fin μ.card)) :
    ∑ k : Fin μ.card, f (σ⁻¹ k) * (k : ℕ) = ∑ k : Fin μ.card, f k * ((σ k : Fin μ.card) : ℕ) := by
  rw [← Equiv.sum_comp σ fun k ↦ f (σ⁻¹ k) * (k : ℕ)]; simp

private theorem straightWeight_lt_of_colMoment_lt {t t' : YoungTableau μ}
    (h : colMoment t < colMoment t') : straightWeight t < straightWeight t' :=
  calc straightWeight t < (μ.card ^ 3 + 1) * colMoment t + (μ.card ^ 3 + 1) :=
        Nat.add_lt_add_left (Nat.lt_succ_of_le (rowMoment_le t)) _
    _ = (μ.card ^ 3 + 1) * (colMoment t + 1) := (Nat.mul_succ _ _).symm
    _ ≤ (μ.card ^ 3 + 1) * colMoment t' := Nat.mul_le_mul le_rfl h
    _ ≤ straightWeight t' := Nat.le_add_right _ _

private theorem straightWeight_lt_of_swap {t : YoungTableau μ} {x y : Fin μ.card}
    (hcol : colIndex t x = colIndex t y) (hrow : rowIndex t x < rowIndex t y) (hyx : y < x) :
    straightWeight t < straightWeight (relabel (Equiv.swap x y) t) := by
  have hc := sum_swap_apply_add (fun k l ↦ colIndex t k * (l : ℕ)) (Finset.mem_univ x)
    (Finset.mem_univ y)
  have hr := sum_swap_apply_add (fun k l ↦ rowIndex t k * (l : ℕ)) (Finset.mem_univ x)
    (Finset.mem_univ y)
  rw [hcol] at hc
  have hcol' : colMoment (relabel (Equiv.swap x y) t) = colMoment t := by
    rw [colMoment, colMoment]; simp only [colIndex_relabel]; rw [moment_relabel]
    exact Nat.add_right_cancel (m := colIndex t y * (x : ℕ) + colIndex t y * (y : ℕ))
      (by rw [hc]; ring)
  have hrow' : rowMoment t < rowMoment (relabel (Equiv.swap x y) t) := by
    rw [rowMoment, rowMoment]; simp only [rowIndex_relabel]; rw [moment_relabel]
    have hstep := Nat.add_lt_add_left (mul_add_mul_lt_mul_add_mul hrow (Fin.lt_def.mp hyx))
      (rowMoment t)
    rw [rowMoment, ← hr] at hstep; exact lt_of_add_lt_add_right hstep
  rw [straightWeight, straightWeight, hcol']; exact Nat.add_lt_add_left hrow' _

private theorem lt_of_mem_garnirSet {t : YoungTableau μ} {i j : ℕ} {x y : Fin μ.card}
    (hinc : ∀ p q : Fin μ.card, colIndex t p = colIndex t q → rowIndex t p < rowIndex t q → p < q)
    (hxr : rowIndex t x = i) (hxc : colIndex t x = j) (hyr : rowIndex t y = i)
    (hyc : colIndex t y = j + 1) (hyx : y < x) {a b : Fin μ.card}
    (ha : a ∈ garnirSetLeft t i j) (hb : b ∈ garnirSet t i j \ garnirSetLeft t i j) : b < a := by
  obtain ⟨hac, hai⟩ := mem_garnirSetLeft.mp ha; obtain ⟨hbmem, hbnot⟩ := Finset.mem_sdiff.mp hb
  have hbc := colIndex_eq_of_mem_garnirSet_of_notMem_garnirSetLeft hbmem hbnot
  have hbi : rowIndex t b ≤ i := by rcases mem_garnirSet.mp hbmem with h | h <;> [omega; exact h.2]
  have hxa : x ≤ a := (eq_or_lt_of_le hai).elim
    (fun h ↦ le_of_eq (rowIndex_colIndex_injective t (Prod.ext (hxr.trans h) (hxc.trans hac.symm))))
    (fun h ↦ le_of_lt (hinc x a (by rw [hxc, hac]) (by omega)))
  have hby : b ≤ y := (eq_or_lt_of_le hbi).elim
    (fun h ↦ le_of_eq <|
      rowIndex_colIndex_injective t (Prod.ext (h.trans hyr.symm) (hbc.trans hyc.symm)))
    (fun h ↦ le_of_lt (hinc b y (by rw [hbc, hyc]) (by omega)))
  exact lt_of_le_of_lt hby (lt_of_lt_of_le hyx hxa)

private theorem sum_colIndex_garnirSet (t : YoungTableau μ) (i j : ℕ) (g : Fin μ.card → ℕ) :
    ∑ k ∈ garnirSet t i j, colIndex t k * g k =
      j * (∑ k ∈ garnirSet t i j, g k) + ∑ k ∈ garnirSet t i j \ garnirSetLeft t i j, g k := by
  classical
  have hAX := garnirSetLeft_subset_garnirSet t i j
  have hBc : ∀ k ∈ garnirSet t i j \ garnirSetLeft t i j, colIndex t k * g k = (j + 1) * g k :=
    fun k hk ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hk
      rw [colIndex_eq_of_mem_garnirSet_of_notMem_garnirSetLeft h1 h2]
  have hAc : ∀ k ∈ garnirSetLeft t i j, colIndex t k * g k = j * g k :=
    fun k hk ↦ by rw [(mem_garnirSetLeft.mp hk).1]
  rw [← Finset.sum_sdiff hAX, ← Finset.sum_sdiff (f := g) hAX, Finset.sum_congr rfl hBc,
    Finset.sum_congr rfl hAc, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private theorem colMoment_lt_of_garnir {t : YoungTableau μ} {i j : ℕ} {σ : Equiv.Perm (Fin μ.card)}
    (hfix : ∀ k ∉ garnirSet t i j, σ k = k)
    (himg : (garnirSetLeft t i j).image σ ≠ garnirSetLeft t i j)
    (hlt : ∀ a ∈ garnirSetLeft t i j, ∀ b ∈ garnirSet t i j \ garnirSetLeft t i j,
      (b : ℕ) < (a : ℕ)) : colMoment t < colMoment (relabel σ t) := by
  classical
  have hAX := garnirSetLeft_subset_garnirSet t i j
  have hXimg : (garnirSet t i j).image σ = garnirSet t i j :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      by_contra hnot; have heq := σ.injective (hfix _ hnot); rw [heq] at hnot; exact hnot hk)
      (le_of_eq (Finset.card_image_of_injective _ σ.injective).symm)
  have hout : ∀ k ∈ (garnirSet t i j)ᶜ,
      colIndex t k * ((σ k : Fin μ.card) : ℕ) = colIndex t k * (k : ℕ) :=
    fun k hk ↦ by rw [hfix k (Finset.mem_compl.mp hk)]
  have hsum (g : Fin μ.card → ℕ) : ∑ k : Fin μ.card, colIndex t k * g k =
      (∑ k ∈ garnirSet t i j, colIndex t k * g k) +
        ∑ k ∈ (garnirSet t i j)ᶜ, colIndex t k * g k := (Finset.sum_add_sum_compl _ _).symm
  have himage : ∑ k ∈ garnirSet t i j \ garnirSetLeft t i j, ((σ k : Fin μ.card) : ℕ) =
      ∑ z ∈ (garnirSet t i j \ garnirSetLeft t i j).image σ, (z : ℕ) :=
    (Finset.sum_image fun _ _ _ _ hxy ↦ σ.injective hxy).symm
  have hfull : ∑ k ∈ garnirSet t i j, ((σ k : Fin μ.card) : ℕ) =
      ∑ k ∈ garnirSet t i j, (k : ℕ) := by
    have h := Finset.sum_image (f := fun z : Fin μ.card ↦ (z : ℕ)) (s := garnirSet t i j) (g := σ)
      (fun _ _ _ _ hxy ↦ σ.injective hxy)
    rw [hXimg] at h; exact h.symm
  have hkey := sum_lt_sum_image_sdiff Fin.val hAX hXimg himg hlt
  rw [colMoment, colMoment]; simp only [colIndex_relabel]
  rw [moment_relabel, hsum fun k ↦ ((σ k : Fin μ.card) : ℕ), hsum fun k ↦ (k : ℕ),
    Finset.sum_congr rfl hout, sum_colIndex_garnirSet t i j fun k ↦ ((σ k : Fin μ.card) : ℕ),
    sum_colIndex_garnirSet t i j fun k ↦ (k : ℕ), hfull, himage]; omega

private theorem exists_adjacent_row_inversion (t : YoungTableau μ) :
    ∀ (n : ℕ) (x y : Fin μ.card), colIndex t y - colIndex t x ≤ n →
      rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → y < x →
      ∃ u v : Fin μ.card,
        rowIndex t u = rowIndex t v ∧ colIndex t v = colIndex t u + 1 ∧ v < u := by
  intro n; induction n with
  | zero => intro x y hn _ hcol _; omega
  | succ n ih =>
    intro x y hn hrow hcol hyx
    by_cases hadj : colIndex t y = colIndex t x + 1
    · exact ⟨x, y, hrow, hadj, hyx⟩
    · have hle : colIndex t x + 1 ≤ colIndex t y := by omega
      obtain ⟨z, hzr, hzc⟩ := exists_rowIndex_colIndex t
        (μ.up_left_mem (le_refl (rowIndex t x)) hle (by rw [hrow]; exact rowIndex_colIndex_mem t y))
      rcases lt_trichotomy z x with hzx | rfl | hzx
      · exact ⟨x, z, hzr.symm, hzc, hzx⟩
      · omega
      · exact ih z y (by omega) (by rw [hzr, hrow]) (by omega) (hyx.trans hzx)

private theorem polytabloid_mem_span_of_lt_ring (R : Type u) [CommRing R] (t : YoungTableau μ)
    (hns : ¬ ((∀ x y : Fin μ.card,
          colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y) ∧
        ∀ x y : Fin μ.card, rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → x < y)) :
    polytabloid (R := R) t ∈ Submodule.span R
      {v | ∃ t' : YoungTableau μ,
        straightWeight t < straightWeight t' ∧ v = polytabloid (R := R) t'} := by
  classical
  by_cases hinc : ∀ x y : Fin μ.card,
      colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y
  · have hrowfail : ¬ ∀ x y : Fin μ.card,
        rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → x < y := fun h ↦ hns ⟨hinc, h⟩
    push Not at hrowfail; obtain ⟨x, y, hrow, hcol, hyx⟩ := hrowfail
    obtain ⟨u, v, huv, hadj, hvu⟩ := exists_adjacent_row_inversion t _ x y le_rfl hrow hcol
      (lt_of_le_of_ne hyx fun h ↦ absurd (congrArg (colIndex t) h.symm) hcol.ne)
    have hcell : (rowIndex t u, colIndex t u + 1) ∈ μ := by
      have h := rowIndex_colIndex_mem t v; rwa [← huv, hadj] at h
    refine (Submodule.span_le.mpr ?_)
      (polytabloid_mem_span_polytabloid_relabel_garnirSet_ring R t hcell)
    rintro _ ⟨σ, ⟨hfix, himg⟩, rfl⟩
    exact Submodule.subset_span ⟨relabel σ t,
      straightWeight_lt_of_colMoment_lt (colMoment_lt_of_garnir hfix himg fun a ha b hb ↦
        Fin.lt_def.mp (lt_of_mem_garnirSet hinc rfl rfl huv.symm hadj hvu ha hb)), rfl⟩
  · push Not at hinc; obtain ⟨x, y, hcol, hrow, hyx⟩ := hinc
    have hne : x ≠ y := fun h ↦ absurd (congrArg (rowIndex t) h) hrow.ne
    have hsign : polytabloid (R := R) (relabel (Equiv.swap x y) t) = -polytabloid (R := R) t := by
      rw [polytabloid_relabel_of_mem_colSubgroup (swap_mem_colSubgroup hcol),
        Equiv.Perm.sign_swap hne]; simp
    have hmem := Submodule.subset_span (R := R)
      (s := {v | ∃ t' : YoungTableau μ,
        straightWeight t < straightWeight t' ∧ v = polytabloid (R := R) t'})
      ⟨_, straightWeight_lt_of_swap hcol hrow (lt_of_le_of_ne hyx hne.symm), rfl⟩
    rw [hsign] at hmem; simpa using neg_mem hmem

/-- **Integral and arbitrary-ring straightening algorithm.** Every polytabloid lies in the
`R`-linear span of the standard polytabloids. -/
theorem polytabloid_mem_span_polytabloid_standard_ring (R : Type u) [CommRing R]
    (t : YoungTableau μ) :
    polytabloid (R := R) t ∈ Submodule.span R
      (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) := by
  classical
  suffices H : ∀ (N : ℕ) (t : YoungTableau μ), straightBound μ - straightWeight t ≤ N →
      polytabloid (R := R) t ∈ Submodule.span R
        (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) from
    H _ t le_rfl
  intro N; induction N using Nat.strong_induction_on with | _ N ih =>
  intro t ht
  by_cases hstd : (∀ x y : Fin μ.card,
        colIndex t x = colIndex t y → rowIndex t x < rowIndex t y → x < y) ∧
      ∀ x y : Fin μ.card, rowIndex t x = rowIndex t y → colIndex t x < colIndex t y → x < y
  · obtain ⟨T, rfl⟩ := (exists_standardYoungTableau_toTableau_eq_iff t).mpr hstd
    exact Submodule.subset_span ⟨T, rfl⟩
  · refine (Submodule.span_le.mpr ?_) (polytabloid_mem_span_of_lt_ring R t hstd)
    rintro _ ⟨t', hlt, rfl⟩
    exact ih (straightBound μ - straightWeight t')
      (lt_of_lt_of_le (Nat.sub_lt_sub_left (lt_of_lt_of_le hlt (straightWeight_le t')) hlt) ht)
      t' le_rfl

end IntegralGarnir

/-! ### Standard Basis, Freeness, Finiteness, and Rank over Any Commutative Ring -/

section StandardBasisRing
variable (R : Type u) [CommRing R]

private theorem exists_maximal_tabloidDominates {μ : YoungDiagram}
    (s : Finset (StandardYoungTableau μ)) (hs : s.Nonempty) :
    ∃ T₀ ∈ s, ∀ T ∈ s, TabloidDominates T.toTableau T₀.toTableau → T = T₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun _ hT _ ↦ Finset.mem_singleton.mp hT⟩
    · obtain ⟨m, hm, hmax⟩ := ih ht
      by_cases ham : TabloidDominates a.toTableau m.toTableau
      · refine ⟨a, Finset.mem_insert_self a t, fun T hT hTa ↦ (Finset.mem_insert.mp hT).elim id
          fun hTt ↦ absurd (StandardYoungTableau.rowIndex_injective μ
            (tabloid_eq_iff_rowIndex_eq.mp (ham.antisymm (hmax T hTt (hTa.trans ham) ▸ hTa))) ▸ hm)
            ha⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun T hT hTm ↦
          (Finset.mem_insert.mp hT).elim (fun h ↦ absurd (h ▸ hTm) ham) (fun h ↦ hmax T h hTm)⟩

/-- **Standard polytabloids span the Specht module over any commutative ring `R`.** -/
theorem spechtSubrepresentation_eq_span_standard_ring (μ : YoungDiagram) :
    (spechtSubrepresentation (R := R) μ).toSubmodule =
      Submodule.span R
        (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨T, hT⟩ ↦
    hT ▸ polytabloid_mem_spechtSubrepresentation _)
  rw [spechtSubrepresentation_toSubmodule, Submodule.span_le]
  rintro _ ⟨t, rfl⟩; exact polytabloid_mem_span_polytabloid_standard_ring R t

/-- **Standard polytabloids are `R`-linearly independent over any commutative ring `R`.** -/
theorem linearIndependent_polytabloid_ring (μ : YoungDiagram) :
    LinearIndependent R fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau := by
  classical
  rw [linearIndependent_iff']; intro s g hsum T₁ hT₁; by_contra hg
  obtain ⟨T₀, hT₀, hmax⟩ := exists_maximal_tabloidDominates (s.filter fun T ↦ g T ≠ 0)
    ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, hg⟩⟩
  obtain ⟨hT₀s, hg₀⟩ := Finset.mem_filter.mp hT₀
  have hzero : ∀ T ∈ s, T ≠ T₀ →
      (g T • polytabloid (R := R) T.toTableau).coeff (tabloid T₀.toTableau) = 0 := fun T hTs hTne ↦
    (eq_or_ne (g T) 0).elim (fun h0 ↦ by simp [h0]) fun h0 ↦ by
      simp [polytabloid_coeff_eq_zero_of_forall_ne (R := R) T.toTableau fun q hq hcontra ↦ hTne <|
        hmax T (Finset.mem_filter.mpr ⟨hTs, h0⟩)
          ((tabloidDominates_congr rfl (by rw [tabloid_relabel, hcontra])).mp
            (tabloidDominates_relabel_of_mem_colSubgroup T hq))]
  have hcoeff : (∑ T ∈ s, g T • polytabloid (R := R) T.toTableau).coeff
      (tabloid T₀.toTableau) = 0 := by rw [hsum]; simp
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem T₀ hT₀s hzero] at hcoeff
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, polytabloid_coeff_tabloid,
    smul_eq_mul, mul_one] at hcoeff
  exact hg₀ hcoeff

/-- **Standard polytabloid `R`-basis** of `spechtSubrepresentation (R := R) μ`. -/
noncomputable def standardPolytabloidBasisRing (μ : YoungDiagram) :
    Module.Basis (StandardYoungTableau μ) R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  (Module.Basis.span (linearIndependent_polytabloid_ring R μ)).map
    (LinearEquiv.ofEq _ _ (spechtSubrepresentation_eq_span_standard_ring R μ).symm)

/-- The basis element `standardPolytabloidBasisRing R μ T` is the polytabloid of `T`. -/
@[simp]
theorem coe_standardPolytabloidBasisRing (μ : YoungDiagram) (T : StandardYoungTableau μ) :
    (dsimp% only
      (standardPolytabloidBasisRing R μ T : (permutationModule (R := R) (shapePartition μ)).V)) =
      polytabloid (R := R) T.toTableau := by
  simp [standardPolytabloidBasisRing]

/-- **Standard polytabloid `R`-basis** of `spechtModule (R := R) μ` over any ring `R`. -/
noncomputable def spechtModuleStandardBasisRing {n : ℕ} (μ : n.Partition) :
    Module.Basis (StandardYoungTableau (YoungDiagram.ofPartition μ)) R (spechtModule (R := R) μ) :=
  standardPolytabloidBasisRing R (YoungDiagram.ofPartition μ)

/-- The basis element `spechtModuleStandardBasisRing R μ T` is the polytabloid of `T`. -/
@[simp]
theorem coe_spechtModuleStandardBasisRing {n : ℕ} (μ : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (dsimp% only [FGModuleCat.of_carrier]
      (spechtModuleStandardBasisRing R μ T :
        (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition μ))).V)) =
      polytabloid (R := R) T.toTableau :=
  coe_standardPolytabloidBasisRing R (YoungDiagram.ofPartition μ) T

/-- The diagram-indexed Specht subrepresentation is a free `R`-module. -/
theorem moduleFree_spechtSubrepresentation (μ : YoungDiagram) :
    Module.Free R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  Module.Free.of_basis (standardPolytabloidBasisRing R μ)

/-- The partition-indexed Specht module is a free `R`-module. -/
theorem moduleFree_spechtModule {n : ℕ} (μ : n.Partition) :
    Module.Free R (spechtModule (R := R) μ) :=
  Module.Free.of_basis (spechtModuleStandardBasisRing R μ)

/-- The partition-indexed Specht module is finitely generated over `R`. -/
theorem moduleFinite_spechtModule {n : ℕ} (μ : n.Partition) :
    Module.Finite R (spechtModule (R := R) μ) :=
  Module.Finite.of_basis (spechtModuleStandardBasisRing R μ)

/-- Over any `StrongRankCondition` ring `R`, the rank of `spechtSubrepresentation μ` is `f^μ`. -/
theorem finrank_spechtSubrepresentation_ring [StrongRankCondition R] (μ : YoungDiagram) :
    Module.finrank R (spechtSubrepresentation (R := R) μ).toSubmodule = standardCount μ := by
  rw [standardCount_def]; exact Module.finrank_eq_card_basis (standardPolytabloidBasisRing R μ)

/-- Over any `StrongRankCondition` ring `R`, the rank of `spechtModule μ` is `f^μ`. -/
theorem finrank_spechtModule_ring [StrongRankCondition R] {n : ℕ} (μ : n.Partition) :
    Module.finrank R (spechtModule (R := R) μ) = standardCount (YoungDiagram.ofPartition μ) :=
  finrank_spechtSubrepresentation_ring R (YoungDiagram.ofPartition μ)

end StandardBasisRing

/-! ### Part 2: Base Change, Balanced Extension, Quotients, and Char-Zero Simplicity -/

section BaseChange
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def spechtBaseChangeAmbient (μ : YoungDiagram) :
    _root_.Representation.IntertwiningMap
      (_root_.Representation.baseChange S (spechtSubrepresentation (R := R) μ).toRepresentation)
      (permutationModule (R := S) (shapePartition μ)).ρ :=
  (baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
      (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))).toIntertwiningMap.comp
    ((spechtSubrepresentation (R := R) μ).subtype.baseChange S)

private theorem spechtBaseChangeAmbient_apply (μ : YoungDiagram)
    (x : S ⊗[R] (spechtSubrepresentation (R := R) μ).toSubmodule) :
    spechtBaseChangeAmbient R S μ x =
      baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
        ((spechtSubrepresentation (R := R) μ).toSubmodule.subtype.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [spechtBaseChangeAmbient, _root_.Representation.IntertwiningMap.comp_apply,
      _root_.Representation.IntertwiningMap.baseChange_tmul, LinearMap.baseChange_tmul,
      _root_.Representation.Equiv.coe_toIntertwiningMap, Subrepresentation.coe_subtype,
      Submodule.coe_subtype]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem spechtBaseChange_basis_compat (μ : YoungDiagram) :
    (spechtSubrepresentation (R := S) μ).toSubmodule.subtype.comp
        (((standardPolytabloidBasisRing R μ).baseChange S).equiv
          (standardPolytabloidBasisRing S μ) (Equiv.refl _)).toLinearMap =
      (spechtBaseChangeAmbient R S μ).toLinearMap := by
  let b := (standardPolytabloidBasisRing R μ).baseChange S
  refine b.ext fun T ↦ ?_
  have h1 : (b.equiv (standardPolytabloidBasisRing S μ) (Equiv.refl _))
      (1 ⊗ₜ[R] standardPolytabloidBasisRing R μ T) = standardPolytabloidBasisRing S μ T := by
    simpa only [b, Module.Basis.baseChange_apply, Equiv.refl_apply] using
      b.equiv_apply T (standardPolytabloidBasisRing S μ) (Equiv.refl _)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.baseChange_apply, h1,
    Submodule.coe_subtype, coe_standardPolytabloidBasisRing,
    _root_.Representation.IntertwiningMap.coe_toLinearMap, spechtBaseChangeAmbient_apply,
    LinearMap.baseChange_tmul, Submodule.coe_subtype, coe_standardPolytabloidBasisRing,
    baseChangeOfMulActionEquiv_tmul_polytabloid, one_smul]

/-- **Canonical `S_n`-equivariant base-change equivalence on diagram-indexed Specht modules**:
`S ⊗[R] S_R^μ ≃ S_S^μ`, sending `1 ⊗ₜ e_t^R ↦ e_t^S` for every tableau `t`. -/
noncomputable def spechtSubrepresentationBaseChangeEquiv (μ : YoungDiagram) :
    _root_.Representation.Equiv
      (_root_.Representation.baseChange S (spechtSubrepresentation (R := R) μ).toRepresentation)
      (spechtSubrepresentation (R := S) μ).toRepresentation :=
  _root_.Representation.Equiv.mk
    (((standardPolytabloidBasisRing R μ).baseChange S).equiv
      (standardPolytabloidBasisRing S μ) (Equiv.refl _))
    fun σ ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      have hcompat := fun y ↦ LinearMap.congr_fun (spechtBaseChange_basis_compat R S μ) y
      have hinter := LinearMap.congr_fun ((spechtBaseChangeAmbient R S μ).isIntertwining' σ) x
      exact (hcompat ((_root_.Representation.baseChange S
          (spechtSubrepresentation (R := R) μ).toRepresentation σ) x)).trans <|
        hinter.trans <| congrArg ((permutationModule (R := S) (shapePartition μ)).ρ σ)
          (hcompat x).symm

/-- Ambient formula for `spechtSubrepresentationBaseChangeEquiv` in `M_S^μ`. -/
theorem coe_spechtSubrepresentationBaseChangeEquiv (μ : YoungDiagram)
    (x : S ⊗[R] (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (spechtSubrepresentationBaseChangeEquiv R S μ x :
        (permutationModule (R := S) (shapePartition μ)).V) =
      baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
        ((spechtSubrepresentation (R := R) μ).toSubmodule.subtype.baseChange S x) :=
  (LinearMap.congr_fun (spechtBaseChange_basis_compat R S μ) x).trans
    (spechtBaseChangeAmbient_apply R S μ x)

/-- For every tableau `t`, `spechtSubrepresentationBaseChangeEquiv` maps `a ⊗ₜ e_t^R` to
`a • e_t^S`. -/
@[simp]
theorem spechtSubrepresentationBaseChangeEquiv_tmul_polytabloid {μ : YoungDiagram} (a : S)
    (t : YoungTableau μ) :
    spechtSubrepresentationBaseChangeEquiv R S μ
        (a ⊗ₜ[R] ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩) =
      a • ⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ := by
  apply Subtype.ext; rw [coe_spechtSubrepresentationBaseChangeEquiv]
  simpa only [LinearMap.baseChange_tmul, Submodule.coe_subtype, SetLike.val_smul] using
    baseChangeOfMulActionEquiv_tmul_polytabloid R S a t

/-- **Canonical `S_n`-equivariant base-change equivalence on `spechtModule μ`**. -/
noncomputable def spechtModuleBaseChangeRepEquiv {n : ℕ} (μ : n.Partition) :
    _root_.Representation.Equiv (_root_.Representation.baseChange S (spechtModule (R := R) μ).ρ)
      (spechtModule (R := S) μ).ρ :=
  _root_.Representation.Equiv.mk
    (spechtSubrepresentationBaseChangeEquiv R S (YoungDiagram.ofPartition μ)).toLinearEquiv
    fun σ ↦ by
      have h := (spechtSubrepresentationBaseChangeEquiv R S
        (YoungDiagram.ofPartition μ)).isIntertwining'
        ((finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom σ)
      simpa only [FDRep.of_ρ', _root_.Representation.baseChange_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom] using h

/-- For every tableau `t`, `spechtModuleBaseChangeRepEquiv` sends `a ⊗ₜ e_t^R` to `a • e_t^S`. -/
@[simp]
theorem spechtModuleBaseChangeRepEquiv_tmul_polytabloid {n : ℕ} (μ : n.Partition) (a : S)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleBaseChangeRepEquiv R S μ
        (a ⊗ₜ[R] (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
          (spechtModule (R := R) μ).V)) =
      a • (⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ :
        (spechtModule (R := S) μ).V) :=
  spechtSubrepresentationBaseChangeEquiv_tmul_polytabloid R S a t

/-- **Canonical `S[S_n]`-linear base-change isomorphism** `(S ⊗[R] S_R^μ) ≃ₗ[S[S_n]] S_S^μ`. -/
noncomputable def spechtModuleBaseChangeEquiv {n : ℕ} (μ : n.Partition) :
    _root_.Representation.asModule
        (_root_.Representation.baseChange S (spechtModule (R := R) μ).ρ)
      ≃ₗ[S[Equiv.Perm (Fin n)]] _root_.Representation.asModule (spechtModule (R := S) μ).ρ :=
  TauCeti.Representation.asModuleLinearEquivOfEquiv (spechtModuleBaseChangeRepEquiv R S μ)

/-- `spechtModuleBaseChangeEquiv` sends `a ⊗ₜ e_t^R` to `a • e_t^S` for every tableau `t`. -/
theorem spechtModuleBaseChangeEquiv_tmul_polytabloid {n : ℕ} (μ : n.Partition) (a : S)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleBaseChangeEquiv R S μ
        ((_root_.Representation.asModuleEquiv
            (_root_.Representation.baseChange S (spechtModule (R := R) μ).ρ)).symm
          (a ⊗ₜ[R] (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
            (spechtModule (R := R) μ).V))) =
      (_root_.Representation.asModuleEquiv (spechtModule (R := S) μ).ρ).symm
        (a • (⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ :
          (spechtModule (R := S) μ).V)) := by
  rw [spechtModuleBaseChangeEquiv, TauCeti.Representation.asModuleLinearEquivOfEquiv_apply,
    LinearEquiv.apply_symm_apply, spechtModuleBaseChangeRepEquiv_tmul_polytabloid]

/-! #### Balanced-Extension Compatibility (`S[S_n] ⊗_{R[S_n]} S_R^μ ≃ S_S^μ`) -/

private theorem algebraMap_monoidAlgebra_eq_single (A : Type*) [CommSemiring A] {G : Type*}
    [Monoid G] (a : A) : algebraMap A A[G] a = MonoidAlgebra.single (1 : G) a := by
  rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]

private noncomputable def balancedExtensionAsModuleEquivBaseChange {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module R V] (ρ : _root_.Representation R G V) :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap R S)) ρ.asModule
      ≃ₗ[S[G]] (_root_.Representation.baseChange S ρ).asModule := by
  let φ : R[G] →+* S[G] := MonoidAlgebra.mapRingHom G (algebraMap R S)
  let ρS := _root_.Representation.baseChange S ρ
  have hφ_alg (r : R) : φ (algebraMap R R[G] r) = algebraMap S S[G] (algebraMap R S r) := by
    rw [algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.mapRingHom_single,
      algebraMap_monoidAlgebra_eq_single]
  let gSem : ρ.asModule →ₛₗ[φ] ρS.asModule :=
    { toFun := fun v ↦ ρS.asModuleEquiv.symm (1 ⊗ₜ[R] ρ.asModuleEquiv v)
      map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add, map_add]
      map_smul' := fun a v ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero => rw [zero_smul, map_zero, map_zero, TensorProduct.tmul_zero, map_zero, zero_smul]
        | add _ _ hx hy =>
          rw [add_smul, map_add, TensorProduct.tmul_add, map_add, hx, hy, map_add, add_smul]
        | single g r =>
          apply ρS.asModuleEquiv.injective
          rw [LinearEquiv.apply_symm_apply, _root_.Representation.asModuleEquiv_map_smul,
            _root_.Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
            MonoidAlgebra.mapRingHom_single, _root_.Representation.asAlgebraHom_single,
            _root_.Representation.asAlgebraHom_single, _root_.Representation.baseChange_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  let fwd : BalancedExtension φ ρ.asModule →ₗ[S[G]] ρS.asModule := BalancedExtension.lift gSem
  let : Module R (BalancedExtension φ ρ.asModule) :=
    Module.compHom _ ((algebraMap S S[G]).comp (algebraMap R S))
  have hsymm_smul (r : R) (v : V) :
      ρ.asModuleEquiv.symm (r • v) = algebraMap R R[G] r • ρ.asModuleEquiv.symm v :=
    ρ.asModuleEquiv.injective <| by
      rw [LinearEquiv.apply_symm_apply, _root_.Representation.asModuleEquiv_map_smul,
        LinearEquiv.apply_symm_apply, AlgHom.commutes, Module.algebraMap_end_apply]
  let invR : (S ⊗[R] V) →ₗ[R] BalancedExtension φ ρ.asModule := TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun v ↦ BalancedExtension.tmul φ (algebraMap S S[G] s) (ρ.asModuleEquiv.symm v)
          map_add' := fun _ _ ↦ by rw [map_add, BalancedExtension.tmul_add]
          map_smul' := fun r v ↦ by
            rw [hsymm_smul, BalancedExtension.tmul_smul, hφ_alg, ← map_mul, mul_comm, map_mul,
              ← BalancedExtension.smul_tmul]; rfl }
      map_add' := fun s₁ s₂ ↦ LinearMap.ext fun _ ↦ by
        change BalancedExtension.tmul φ (algebraMap S S[G] (s₁ + s₂)) _ = _
        rw [map_add, BalancedExtension.add_tmul]; rfl
      map_smul' := fun r s ↦ LinearMap.ext fun _ ↦ by
        change BalancedExtension.tmul φ (algebraMap S S[G] (r • s)) _ =
          algebraMap S S[G] (algebraMap R S r) • _
        rw [Algebra.smul_def, map_mul, ← BalancedExtension.smul_tmul]; rfl }
  let inv : ρS.asModule →ₗ[S[G]] BalancedExtension φ ρ.asModule :=
    { toFun := fun x ↦ invR (ρS.asModuleEquiv x)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero => rw [RingHom.id_apply, zero_smul, map_zero, map_zero, zero_smul]
        | add _ _ h₁ h₂ =>
          rw [RingHom.id_apply, add_smul, map_add, map_add, h₁, h₂, RingHom.id_apply,
            RingHom.id_apply, add_smul]
        | single g s =>
          rw [RingHom.id_apply, _root_.Representation.asModuleEquiv_map_smul]
          induction ρS.asModuleEquiv x using TensorProduct.inductionOn with
          | tmul s' v =>
            simp only [ρS, _root_.Representation.asAlgebraHom_single, LinearMap.smul_apply,
              _root_.Representation.baseChange_apply, LinearMap.baseChange_tmul,
              TensorProduct.smul_tmul', smul_eq_mul, invR, TensorProduct.lift.tmul,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [_root_.Representation.asModuleEquiv_symm_map_rho, BalancedExtension.tmul_smul,
              BalancedExtension.smul_tmul, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single,
              map_one, algebraMap_monoidAlgebra_eq_single, algebraMap_monoidAlgebra_eq_single,
              MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
              mul_one]
          | add _ _ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, map_add, smul_add] }
  have hinv_tmul (s : S) (v : V) : inv (ρS.asModuleEquiv.symm (s ⊗ₜ[R] v)) =
      BalancedExtension.tmul φ (algebraMap S S[G] s) (ρ.asModuleEquiv.symm v) := by
    change invR (ρS.asModuleEquiv (ρS.asModuleEquiv.symm (s ⊗ₜ[R] v))) = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun x ↦ ρS.asModuleEquiv.injective ?_)
    (BalancedExtension.hom_ext fun v ↦ ?_)
  · generalize hy : ρS.asModuleEquiv x = y
    rw [show x = ρS.asModuleEquiv.symm y by rw [← hy, LinearEquiv.symm_apply_apply]]; clear hy x
    induction y using TensorProduct.inductionOn with
    | tmul s v =>
      rw [LinearMap.comp_apply, hinv_tmul]
      change ρS.asModuleEquiv (BalancedExtension.lift gSem _) = _
      rw [BalancedExtension.lift_tmul, _root_.Representation.asModuleEquiv_map_smul,
        AlgHom.commutes]
      change s • ρS.asModuleEquiv (ρS.asModuleEquiv.symm
        (1 ⊗ₜ[R] ρ.asModuleEquiv (ρ.asModuleEquiv.symm v))) = _
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  · rw [LinearMap.comp_apply, LinearMap.id_apply]
    change inv (BalancedExtension.lift gSem (BalancedExtension.tmul φ 1 v)) = _
    rw [BalancedExtension.lift_tmul, one_smul]
    change inv (ρS.asModuleEquiv.symm (1 ⊗ₜ[R] ρ.asModuleEquiv v)) = _
    rw [hinv_tmul, map_one, LinearEquiv.symm_apply_apply]

private theorem balancedExtensionAsModuleEquivBaseChange_tmul_one {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module R V] (ρ : _root_.Representation R G V) (v : ρ.asModule) :
    balancedExtensionAsModuleEquivBaseChange R S ρ
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap R S)) 1 v) =
      (_root_.Representation.baseChange S ρ).asModuleEquiv.symm (1 ⊗ₜ[R] ρ.asModuleEquiv v) := by
  change BalancedExtension.lift _ (BalancedExtension.tmul _ 1 v) = _
  rw [BalancedExtension.lift_tmul, one_smul]; rfl

/-- **Balanced-extension base-change isomorphism** `S[S_n] ⊗_{R[S_n]} S_R^μ ≃ₗ[S[S_n]] S_S^μ`. -/
noncomputable def spechtModuleBalancedExtensionEquiv {n : ℕ} (μ : n.Partition) :
    BalancedExtension (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (algebraMap R S))
        (_root_.Representation.asModule (spechtModule (R := R) μ).ρ)
      ≃ₗ[S[Equiv.Perm (Fin n)]] _root_.Representation.asModule (spechtModule (R := S) μ).ρ :=
  (balancedExtensionAsModuleEquivBaseChange R S (spechtModule (R := R) μ).ρ).trans
    (spechtModuleBaseChangeEquiv R S μ)

/-- `spechtModuleBalancedExtensionEquiv` maps `1 ⊗ e_t^R` to `e_t^S` for every tableau `t`. -/
theorem spechtModuleBalancedExtensionEquiv_tmul_polytabloid {n : ℕ} (μ : n.Partition)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleBalancedExtensionEquiv R S μ
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (algebraMap R S)) 1
          ((_root_.Representation.asModuleEquiv (spechtModule (R := R) μ).ρ).symm
            ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩)) =
      (_root_.Representation.asModuleEquiv (spechtModule (R := S) μ).ρ).symm
        ⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ := by
  rw [spechtModuleBalancedExtensionEquiv, LinearEquiv.trans_apply,
    balancedExtensionAsModuleEquivBaseChange_tmul_one, LinearEquiv.apply_symm_apply,
    spechtModuleBaseChangeEquiv_tmul_polytabloid, one_smul]

end BaseChange

/-- Categorical `FDRep` base-change isomorphism `(baseChangeFDRep S).obj S_R^μ ≅ S_S^μ`. -/
noncomputable def spechtModuleBaseChangeFDRepIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} (μ : n.Partition) :
    (baseChangeFDRep S).obj (spechtModule (R := R) μ) ≅ spechtModule (R := S) μ :=
  (spechtModuleBaseChangeRepEquiv R S μ).toLinearEquiv.toFDRepIso fun g x ↦ by
    have h := LinearMap.congr_fun ((spechtModuleBaseChangeRepEquiv R S μ).isIntertwining' g) x
    have hρ : ((baseChangeFDRep S).obj (spechtModule (R := R) μ)).ρ =
        _root_.Representation.baseChange S (spechtModule (R := R) μ).ρ := FDRep.of_ρ' _
    rw [hρ]; exact h

/-! #### Quotient Reduction Isomorphism (`S_R^μ ⧸ (I • ⊤) ≃ S_k^μ`) -/

section QuotientReduction

/-- The quotient representation of `S_n` on `S_R^μ ⧸ (I • ⊤)` for an ideal `I : Ideal R`. -/
noncomputable def spechtModuleQuotientRep (R : Type u) [CommRing R] {n : ℕ} (μ : n.Partition)
    (I : Ideal R) :
    _root_.Representation R (Equiv.Perm (Fin n))
      ((spechtModule (R := R) μ).V ⧸ (I • (⊤ : Submodule R (spechtModule (R := R) μ).V))) :=
  _root_.Representation.quotient (spechtModule (R := R) μ).ρ (I • ⊤) fun g ↦
    Submodule.smul_top_le_comap_smul_top I ((spechtModule (R := R) μ).ρ g)

variable (R : Type u) (k : Type v) [CommRing R] [CommRing k] [Algebra R k]

/-- **Quotient reduction isomorphism (`Representation.Equiv` form)**: when `algebraMap R k` is
surjective with kernel `I`, `S_R^μ ⧸ (I • ⊤)` is equivariantly isomorphic to `S_k^μ`. -/
noncomputable def spechtModuleQuotientRepEquiv {n : ℕ} (μ : n.Partition) (I : Ideal R)
    (hsurj : Function.Surjective (algebraMap R k)) (hker : RingHom.ker (algebraMap R k) = I) :
    _root_.Representation.Equiv (spechtModuleQuotientRep R μ I)
      (_root_.Representation.restrictScalars R (spechtModule (R := k) μ).ρ) := by
  let V := (spechtModule (R := R) μ).V
  let eRk : (R ⧸ I) ≃ₐ[R] k := (Ideal.quotientEquivAlgOfEq R hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) hsurj)
  let e : (V ⧸ (I • (⊤ : Submodule R V))) ≃ₗ[R] (spechtModule (R := k) μ).V :=
    (TensorProduct.quotTensorEquivQuotSMul V I).symm ≪≫ₗ
      TensorProduct.congr eRk.toLinearEquiv (LinearEquiv.refl R V) ≪≫ₗ
      (spechtModuleBaseChangeRepEquiv R k μ).toLinearEquiv.restrictScalars R
  have he_mk (y : V) :
      e (Submodule.Quotient.mk y) = spechtModuleBaseChangeRepEquiv R k μ (1 ⊗ₜ[R] y) := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
      TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv, map_one, LinearEquiv.refl_apply,
      LinearEquiv.restrictScalars_apply, _root_.Representation.Equiv.toLinearEquiv_apply,
      _root_.Representation.Equiv.coe_toIntertwiningMap]
  refine _root_.Representation.Equiv.mk e fun σ ↦ LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x =>
  have h := LinearMap.congr_fun ((spechtModuleBaseChangeRepEquiv R k μ).isIntertwining' σ)
    (1 ⊗ₜ[R] x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    _root_.Representation.Equiv.coe_toLinearMap, _root_.Representation.baseChange_apply,
    LinearMap.baseChange_tmul, _root_.Representation.restrictScalars_apply,
    LinearMap.restrictScalars_apply, spechtModuleQuotientRep,
    _root_.Representation.quotient_apply, Submodule.mapQ_apply, he_mk] using h

/-- `spechtModuleQuotientRepEquiv` sends the class of `polytabloid_R t` to `polytabloid_k t`. -/
@[simp]
theorem spechtModuleQuotientRepEquiv_mk_polytabloid {n : ℕ} (μ : n.Partition) (I : Ideal R)
    (hsurj : Function.Surjective (algebraMap R k)) (hker : RingHom.ker (algebraMap R k) = I)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleQuotientRepEquiv R k μ I hsurj hker
        (Submodule.Quotient.mk
          (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
            (spechtModule (R := R) μ).V)) =
      (⟨polytabloid (R := k) t, polytabloid_mem_spechtSubrepresentation t⟩ :
        (spechtModule (R := k) μ).V) := by
  simp only [spechtModuleQuotientRepEquiv, _root_.Representation.Equiv.mk_apply,
    LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv, map_one, LinearEquiv.refl_apply,
    LinearEquiv.restrictScalars_apply, _root_.Representation.Equiv.toLinearEquiv_apply,
    _root_.Representation.Equiv.coe_toIntertwiningMap]
  exact (spechtModuleBaseChangeRepEquiv_tmul_polytabloid R k μ 1 t).trans (one_smul _ _)

/-- **Quotient reduction isomorphism (`R[S_n]`-module form)**. -/
noncomputable def spechtModuleQuotientEquiv {n : ℕ} (μ : n.Partition) (I : Ideal R)
    (hsurj : Function.Surjective (algebraMap R k)) (hker : RingHom.ker (algebraMap R k) = I) :
    _root_.Representation.asModule (spechtModuleQuotientRep R μ I) ≃ₗ[R[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule
        (_root_.Representation.restrictScalars R (spechtModule (R := k) μ).ρ) :=
  TauCeti.Representation.asModuleLinearEquivOfEquiv
    (spechtModuleQuotientRepEquiv R k μ I hsurj hker)

/-- **Principal-ideal quotient reduction isomorphism** (`QuotSMulTop r`). -/
noncomputable def spechtModuleQuotSMulTopEquiv {n : ℕ} (μ : n.Partition) {r : R}
    (hsurj : Function.Surjective (algebraMap R k))
    (hker : RingHom.ker (algebraMap R k) = Ideal.span {r}) :
    _root_.Representation.Equiv (_root_.Representation.quotSMulTop (spechtModule (R := R) μ).ρ r)
      (_root_.Representation.restrictScalars R (spechtModule (R := k) μ).ρ) :=
  (_root_.Representation.Equiv.mk
    (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul r ⊤).symm)
    fun σ ↦ LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H x =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        _root_.Representation.quotSMulTop_apply_mk, spechtModuleQuotientRep,
        Submodule.quotEquivOfEq_mk]; rfl).trans
    (spechtModuleQuotientRepEquiv R k μ (Ideal.span {r}) hsurj hker)

end QuotientReduction

/-! #### Absolute Simplicity over Any Field of Characteristic Zero -/

section CharZeroSimple
variable (K : Type u) [Field K] [CharZero K]

/-- Over any characteristic-zero field `K`, `End_{K[S_n]}(S_K^μ)` is one-dimensional. -/
theorem finrank_intertwiningMap_spechtModule_of_charZero {n : ℕ} (μ : n.Partition) :
    Module.finrank K
        (_root_.Representation.IntertwiningMap (spechtModule (R := K) μ).ρ
          (spechtModule (R := K) μ).ρ) = 1 := by
  let e := spechtModuleBaseChangeRepEquiv ℚ K μ
  let eHom : _root_.Representation.IntertwiningMap
        (_root_.Representation.baseChange K (spechtModule (R := ℚ) μ).ρ)
        (_root_.Representation.baseChange K (spechtModule (R := ℚ) μ).ρ) ≃ₗ[K]
      _root_.Representation.IntertwiningMap (spechtModule (R := K) μ).ρ
        (spechtModule (R := K) μ).ρ :=
    { toFun := fun f ↦ (e.toIntertwiningMap.comp f).comp e.symm.toIntertwiningMap
      invFun := fun f ↦ (e.symm.toIntertwiningMap.comp f).comp e.toIntertwiningMap
      map_add' := fun f g ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
        map_add e (f (e.symm x)) (g (e.symm x)))
      map_smul' := fun c f ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
        map_smul e c (f (e.symm x)))
      left_inv := fun _ ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by
        simp only [_root_.Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
          _root_.Representation.IntertwiningMap.coe_toLinearMap,
          _root_.Representation.Equiv.coe_toIntertwiningMap,
          _root_.Representation.Equiv.symm_apply_apply])
      right_inv := fun _ ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by
        simp only [_root_.Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
          _root_.Representation.IntertwiningMap.coe_toLinearMap,
          _root_.Representation.Equiv.coe_toIntertwiningMap,
          _root_.Representation.Equiv.apply_symm_apply]) }
  rw [← eHom.finrank_eq, _root_.Representation.finrank_intertwiningMap_baseChange,
    (spechtModuleIntertwiningEndAlgEquiv μ).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- Over any field `K` of characteristic zero, `spechtModule (R := K) μ` is irreducible. -/
theorem isIrreducible_spechtModule_of_charZero {n : ℕ} (μ : n.Partition) :
    _root_.Representation.IsIrreducible (spechtModule (R := K) μ).ρ := by
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact _root_.Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (finrank_intertwiningMap_spechtModule_of_charZero K μ)

/-- Over any field `K` of characteristic zero, `S_K^μ` is a simple `K[S_n]`-module. -/
theorem isSimpleModule_spechtModule_of_charZero {n : ℕ} (μ : n.Partition) :
    IsSimpleModule K[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := K) μ).ρ) :=
  (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mp
    (isIrreducible_spechtModule_of_charZero K μ)

/-- **Absolute simplicity**: over any characteristic-zero field `K`, every `K[S_n]`-linear
endomorphism of `spechtModule (R := K) μ` is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_end_spechtModule_of_charZero {n : ℕ} (μ : n.Partition)
    (f : _root_.Representation.asModule (spechtModule (R := K) μ).ρ →ₗ[K[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (spechtModule (R := K) μ).ρ) :
    ∃ c : K, f = c • LinearMap.id := by
  have hfin : Module.finrank K (Module.End K[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := K) μ).ρ)) = 1 := by
    rw [← (_root_.Representation.IntertwiningMap.equivAlgEnd
      (ρ := (spechtModule (R := K) μ).ρ)).toLinearEquiv.finrank_eq]
    exact finrank_intertwiningMap_spechtModule_of_charZero K μ
  have : Nontrivial (_root_.Representation.asModule (spechtModule (R := K) μ).ρ) :=
    (isSimpleModule_spechtModule_of_charZero K μ).nontrivial
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (LinearMap.id : Module.End K[Equiv.Perm (Fin n)] _) fun h0 ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : _root_.Representation.asModule (spechtModule (R := K) μ).ρ)
      exact hx (congrArg (fun g : Module.End _ _ ↦ g x) h0)).mp hfin f
  exact ⟨c, hc.symm⟩

end CharZeroSimple

/-! ### Part 3: Arbitrary-Characteristic James Lemma, Submodule Theorem, Simple Head, Dominance -/

section ArbitraryCharJames

section RingJames
variable (R : Type u) [CommRing R]

/-- **Arbitrary-ring column-antisymmetrizer vanishing** (including characteristic `2`). -/
theorem asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition)
    (q : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ) {p : Equiv.Perm (Fin lam.card)}
    (hp : p ∈ colSubgroup t) (hsign : Equiv.Perm.sign p = -1) (hfix : p • q = q) :
    (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t)
      (MonoidAlgebra.single q (1 : R)) = 0 := by
  classical
  have hmap := congrArg (permModuleScalarMap ℤ R μ) (by
    rw [columnAntisymmetrizer_eq_subgroupCharSum]
    exact asAlgebraHom_subgroupCharSum_apply_eq_zero _ _
      (nsmul_right_injective_monoidAlgebra_int two_ne_zero) _ hp (by simp [hsign])
      (by rw [Representation.ofMulAction_single, hfix]) :
    (permutationModule (R := ℤ) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := ℤ) t)
      (MonoidAlgebra.single q (1 : ℤ)) = 0)
  rw [permModuleScalarMap_asAlgebraHom_columnAntisymmetrizer, permModuleScalarMap_single, map_one,
    map_zero] at hmap; exact hmap

/-- **Row-meets-column-twice vanishing over any commutative ring `R`** (including char `2`). -/
theorem asAlgebraHom_columnAntisymmetrizer_single_eq_zero_of_rowMeetsColumnTwice {μ : YoungDiagram}
    (s t : YoungTableau μ) (h : RowMeetsColumnTwice s t) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single (tabloid s) (1 : R)) = 0 := by
  obtain ⟨x, y, hxy, hrow, hcol⟩ := (rowMeetsColumnTwice_def _ _).mp h
  exact asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring R t (shapePartition μ) (tabloid s)
    (swap_mem_colSubgroup hcol) (Equiv.Perm.sign_swap hxy)
    (smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hrow))

/-- **Exact James Lemma 4.6 on a tabloid over any commutative ring `R`** (including char `2`):
`b_t • {s} = ⟨e_t, {s}⟩ • e_t`. -/
theorem asAlgebraHom_columnAntisymmetrizer_single_eq_tabloidForm_smul_polytabloid {μ : YoungDiagram}
    (t : YoungTableau μ) (X : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single X (1 : R)) =
      tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t)
          (MonoidAlgebra.single X (1 : R)) • polytabloid (R := R) t := by
  classical
  obtain ⟨s, rfl⟩ := tabloid_surjective X
  by_cases h : RowMeetsColumnTwice s t
  · rw [asAlgebraHom_columnAntisymmetrizer_single_eq_zero_of_rowMeetsColumnTwice R s t h]
    have hcoeff : (polytabloid (R := R) t).coeff (tabloid s) = 0 :=
      polytabloid_coeff_eq_zero_of_forall_ne t fun q hq hqtab ↦ by
        obtain ⟨x, y, hxy, hrow, hcol⟩ := (rowMeetsColumnTwice_def _ _).mp h
        have hri : rowIndex (relabel q t) = rowIndex s :=
          tabloid_eq_iff_rowIndex_eq.mp (by rw [tabloid_relabel, hqtab])
        have hrx : rowIndex t (q⁻¹ x) = rowIndex t (q⁻¹ y) := by
          have hx := congrFun hri x; have hy := congrFun hri y
          rw [rowIndex_relabel] at hx hy; exact hx.trans (hrow.trans hy.symm)
        have hqinv := mem_colSubgroup.mp (inv_mem hq)
        exact hxy (q⁻¹.injective (rowIndex_colIndex_injective t
          (Prod.ext hrx ((hqinv x).trans (hcol.trans (hqinv y).symm)))))
    rw [tabloidForm, permutationForm_single_right, hcoeff, zero_mul, zero_smul]
  · obtain ⟨σ, rfl⟩ := exists_relabel_eq t s
    rw [rowMeetsColumnTwice_relabel_left_iff] at h
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.mp (mem_mul_of_not_rowMeetsColumnTwice h)
    have htab : tabloid (relabel σ t) = q⁻¹ • tabloid t := by
      rw [tabloid_relabel, show σ = q⁻¹ * p⁻¹ by rw [← mul_inv_rev, hpq, inv_inv], mul_smul,
        smul_tabloid_eq_self_iff.mpr (inv_mem (SetLike.mem_coe.mp hp))]
    have hqinv : q⁻¹ ∈ colSubgroup t := inv_mem (SetLike.mem_coe.mp hq)
    rw [htab, tabloidForm, permutationForm_single_right, mul_one,
      polytabloid_coeff_smul_tabloid (R := R) t ⟨q⁻¹, hqinv⟩,
      ← Representation.ofMulAction_single (k := R) q⁻¹ (tabloid t) (1 : R),
      ← _root_.Representation.asAlgebraHom_single_one
        (permutationModule (R := R) (shapePartition μ)).ρ,
      ← mul_apply_eq_comp, ← map_mul, mul_columnAntisymmetrizer_right t ⟨q⁻¹, hqinv⟩,
      map_smul, LinearMap.smul_apply, ← polytabloid_def]

/-- **Exact James Lemma 4.6 over any commutative ring `R`** (including char `2`):
`b_t • v = ⟨e_t, v⟩ • e_t` for every vector `v ∈ M_R^μ`. -/
theorem asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid {μ : YoungDiagram}
    (t : YoungTableau μ) (v : (permutationModule (R := R) (shapePartition μ)).V) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t) v =
      tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t) v •
        polytabloid (R := R) t := by
  have hv : v ∈ Submodule.span R (Set.range (permutationModuleBasis (R := R) (shapePartition μ))) :=
    by rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨X, rfl⟩ := hw; rw [MonoidAlgebra.basis_apply]
    exact asAlgebraHom_columnAntisymmetrizer_single_eq_tabloidForm_smul_polytabloid R t X
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, add_smul, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, smul_eq_mul, mul_smul, hx]

/-- Existential form of James's Lemma 4.6 over any commutative ring `R`. -/
theorem exists_eq_smul_polytabloid_ring {μ : YoungDiagram} (t : YoungTableau μ)
    (v : (permutationModule (R := R) (shapePartition μ)).V) :
    ∃ c : R,
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := R) t) v = c • polytabloid (R := R) t :=
  ⟨tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t) v,
    asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid R t v⟩

/-- **The radical subrepresentation** `rad(S_R^μ) = S_R^μ ∩ (S_R^μ)ᗮ`. -/
noncomputable def spechtModuleRadical {n : ℕ} (μ : n.Partition) :
    Subrepresentation (spechtModule (R := R) μ).ρ where
  toSubmodule := (spechtModuleForm (R := R) μ).orthogonal ⊤
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢; intro w _
    have hinv := (isInvariantForm_spechtModuleForm (R := R) μ).apply g
      ((spechtModule (R := R) μ).ρ g⁻¹ w) v
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at hinv
    rw [hinv]; exact hv _ Submodule.mem_top

/-- Membership in `spechtModuleRadical R μ` is orthogonality to every vector of `S_R^μ`. -/
@[simp]
theorem mem_spechtModuleRadical_iff {n : ℕ} (μ : n.Partition) (v : spechtModule (R := R) μ) :
    v ∈ spechtModuleRadical R μ ↔ ∀ w : spechtModule (R := R) μ, spechtModuleForm μ w v = 0 := by
  change v ∈ (spechtModuleForm (R := R) μ).orthogonal ⊤ ↔ _
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; simp

/-- The radical of `S_R^μ` is proper iff some pair of polytabloids pairs non-trivially. -/
theorem spechtModuleRadical_ne_top_iff_exists_tabloidForm_ne_zero {n : ℕ} (μ : n.Partition) :
    spechtModuleRadical R μ ≠ ⊤ ↔
      ∃ t₁ t₂ : YoungTableau (YoungDiagram.ofPartition μ),
        tabloidForm (R := R) (shapePartition (YoungDiagram.ofPartition μ))
          (polytabloid (R := R) t₁) (polytabloid (R := R) t₂) ≠ 0 := by
  let D := YoungDiagram.ofPartition μ
  constructor
  · intro hne; by_contra hzero; push Not at hzero; apply hne
    have hbilin : ∀ x ∈ Submodule.span R (Set.range (polytabloid (R := R) (μ := D))),
        ∀ y ∈ Submodule.span R (Set.range (polytabloid (R := R) (μ := D))),
        tabloidForm (R := R) (shapePartition D) x y = 0 := fun x hx y hy ↦ by
      induction hx using Submodule.span_induction with
      | mem _ hx' =>
        obtain ⟨t₁, rfl⟩ := hx'
        induction hy using Submodule.span_induction with
        | mem _ hy' => obtain ⟨t₂, rfl⟩ := hy'; exact hzero t₁ t₂
        | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h => simp [h]
      | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h => simp [h]
    refine Subrepresentation.toSubmodule_injective ?_
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]; intro v _
    rw [Subrepresentation.mem_toSubmodule, mem_spechtModuleRadical_iff]; intro w
    rw [spechtModuleForm_apply]
    exact hbilin w.1 (by rw [← spechtSubrepresentation_toSubmodule]; exact w.2) v.1
      (by rw [← spechtSubrepresentation_toSubmodule]; exact v.2)
  · rintro ⟨t₁, t₂, hne⟩ htop
    have h0 := (mem_spechtModuleRadical_iff R μ
      ⟨polytabloid (R := R) t₂, polytabloid_mem_spechtSubrepresentation t₂⟩).mp
      (htop.symm ▸ Submodule.mem_top)
      ⟨polytabloid (R := R) t₁, polytabloid_mem_spechtSubrepresentation t₁⟩
    rw [spechtModuleForm_apply] at h0; exact hne h0

/-- **Arbitrary-ring James Dominance Lemma (tabloid form)** (including char `2`). -/
theorem dominates_of_asAlgebraHom_columnAntisymmetrizer_single_ne_zero_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition)
    (q : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ)
    (h : (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t)
      (MonoidAlgebra.single q (1 : R)) ≠ 0) :
    (shapePartition lam).Dominates μ :=
  dominates_of_forall_swap_smul_ne t μ q fun _ _ hxy hcol hfix ↦
    h (asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring R t μ q
      (swap_mem_colSubgroup hcol) (Equiv.Perm.sign_swap hxy) hfix)

/-- **Arbitrary-ring James Dominance Lemma**: if `shapePartition lam` does not dominate `μ`, then
`b_t` annihilates `M_R^μ` over any commutative ring `R` (including char `2`). -/
theorem asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) (h : ¬ (shapePartition lam).Dominates μ)
    (v : (permutationModule (R := R) μ).V) :
    (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) v = 0 := by
  have hv : v ∈ Submodule.span R (Set.range (permutationModuleBasis (R := R) μ)) := by
    rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨q, rfl⟩ := hw; rw [MonoidAlgebra.basis_apply]
    exact by_contra fun hne ↦
      h (dominates_of_asAlgebraHom_columnAntisymmetrizer_single_ne_zero_ring R t μ q hne)
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

/-- Contrapositive of the arbitrary-ring James Dominance Lemma for any vector in `M_R^μ`. -/
theorem dominates_of_asAlgebraHom_columnAntisymmetrizer_apply_ne_zero_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) {v : (permutationModule (R := R) μ).V}
    (hv : (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) v ≠ 0) :
    (shapePartition lam).Dominates μ :=
  by_contra fun h ↦
    hv (asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates_ring R t μ h v)

end RingJames

section FieldJames
variable (k : Type u) [Field k]

/-- **James's Submodule Theorem over an arbitrary field `k`** (including characteristic `2`):
every subrepresentation `U` of `M_k^μ` satisfies either `S_k^μ ≤ U` or `U ≤ (S_k^μ)ᗮ`. -/
theorem spechtSubrepresentation_le_or_le_orthogonal_field (μ : YoungDiagram)
    (U : Subrepresentation (permutationModule (R := k) (shapePartition μ)).ρ) :
    spechtSubrepresentation (R := k) μ ≤ U ∨
      U ≤ orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ) := by
  by_cases horth : U ≤ orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ)
  · exact Or.inr horth
  · refine Or.inl ?_
    obtain ⟨t, v, hvU, hne⟩ : ∃ (t : YoungTableau μ)
        (v : (permutationModule (R := k) (shapePartition μ)).V), v ∈ U.toSubmodule ∧
        tabloidForm (R := k) (shapePartition μ) (polytabloid (R := k) t) v ≠ 0 := by
      by_contra hnone; push Not at hnone; apply horth
      rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation]
      intro v hv; rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro w hw
      rw [spechtSubrepresentation_toSubmodule] at hw
      induction hw using Submodule.span_induction with
      | mem _ hx => obtain ⟨t, rfl⟩ := hx; exact hnone t v hv
      | zero => simp | add _ _ _ _ hx hy => simp [hx, hy] | smul _ _ _ hx => simp [hx]
    set c : k := tabloidForm (R := k) (shapePartition μ) (polytabloid (R := k) t) v
    have hmem : polytabloid (R := k) t ∈ U.toSubmodule := by
      have hsmul : c • polytabloid (R := k) t ∈ U.toSubmodule := by
        rw [← asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid k t v]
        exact _root_.Representation.asAlgebraHom_mem_of_forall_mem _ U.toSubmodule
          (fun g _ hv ↦ U.apply_mem_toSubmodule g hv) v hvU (columnAntisymmetrizer (R := k) t)
      have hinv := U.toSubmodule.smul_mem c⁻¹ hsmul
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, spechtSubrepresentation_eq_span_orbit t,
      Submodule.span_le]
    rintro _ ⟨σ, rfl⟩; exact U.apply_mem_toSubmodule σ hmem

/-- **Every proper subrepresentation of `spechtModule (R := k) μ` lies in the radical**. -/
theorem le_spechtModuleRadical_of_lt_top {n : ℕ} (μ : n.Partition)
    {U : Subrepresentation (spechtModule (R := k) μ).ρ} (hU : U < ⊤) :
    U ≤ spechtModuleRadical k μ := by
  let D := YoungDiagram.ofPartition μ
  let eG := (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom
  let Uamb : Subrepresentation (permutationModule (R := k) (shapePartition D)).ρ :=
    { toSubmodule := U.toSubmodule.map (spechtSubrepresentation (R := k) D).toSubmodule.subtype
      apply_mem_toSubmodule g v hv := by
        obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
        refine Submodule.mem_map.mpr ⟨(spechtModule (R := k) μ).ρ (eG.symm g) u,
          U.apply_mem_toSubmodule (eG.symm g) hu, ?_⟩
        change ((spechtSubrepresentation (R := k) D).toRepresentation (eG (eG.symm g)) u :
            (permutationModule (R := k) (shapePartition D)).V) = _
        rw [MulEquiv.apply_symm_apply]; rfl }
  rcases spechtSubrepresentation_le_or_le_orthogonal_field k D Uamb with hle | horth
  · exfalso; apply hU.ne; apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]; intro x _
    obtain ⟨u, hu, hux⟩ := Submodule.mem_map.mp (hle x.2); exact Subtype.ext hux ▸ hu
  · intro u hu; rw [mem_spechtModuleRadical_iff]; intro w
    have hu' := horth (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [← Subrepresentation.mem_toSubmodule, toSubmodule_orthogonalSubrepresentation,
      LinearMap.BilinForm.mem_orthogonal_iff] at hu'
    rw [spechtModuleForm_apply]; exact hu' w.1 w.2

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, the radical is a coatom of `spechtModule (R := k) μ`. -/
theorem isCoatom_spechtModuleRadical_of_ne_top {n : ℕ} (μ : n.Partition)
    (hne : spechtModuleRadical k μ ≠ ⊤) : IsCoatom (spechtModuleRadical k μ) :=
  ⟨hne, fun _ hgt ↦ by_contra fun htop ↦
    not_le_of_gt hgt (le_spechtModuleRadical_of_lt_top k μ (lt_top_iff_ne_top.mpr htop))⟩

/-- **Unique maximal subrepresentation**: whenever `rad(S_k^μ) ≠ S_k^μ`, `spechtModuleRadical k μ`
is the unique maximal proper subrepresentation of `spechtModule (R := k) μ`. -/
theorem eq_spechtModuleRadical_of_isCoatom {n : ℕ} (μ : n.Partition)
    (hne : spechtModuleRadical k μ ≠ ⊤) {U : Subrepresentation (spechtModule (R := k) μ).ρ}
    (hU : IsCoatom U) : U = spechtModuleRadical k μ :=
  eq_of_le_of_not_lt (le_spechtModuleRadical_of_lt_top k μ (lt_top_iff_ne_top.mpr hU.1)) fun hlt ↦
    hne (hU.2 _ hlt)

/-- **James's head representation** `D_k^μ = S_k^μ ⧸ rad(S_k^μ)`. -/
noncomputable def spechtHead {n : ℕ} (μ : n.Partition) :
    _root_.Representation k (Equiv.Perm (Fin n))
      ((spechtModule (R := k) μ).V ⧸ (spechtModuleRadical k μ).toSubmodule) :=
  _root_.Representation.quotient (spechtModule (R := k) μ).ρ (spechtModuleRadical k μ).toSubmodule
    fun g _ hv ↦ (spechtModuleRadical k μ).apply_mem_toSubmodule g hv

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, the quotient `k[S_n]`-module `S_k^μ ⧸ rad(S_k^μ)` is simple. -/
theorem isSimpleModule_spechtModule_quotient_radical {n : ℕ} (μ : n.Partition)
    (hne : spechtModuleRadical k μ ≠ ⊤) :
    IsSimpleModule k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ ⧸
        (spechtModuleRadical k μ).asSubmodule) :=
  isSimpleModule_iff_isCoatom.mpr <|
    (Subrepresentation.subrepresentationSubmoduleOrderIso.isCoatom_iff _).mpr
      (isCoatom_spechtModuleRadical_of_ne_top k μ hne)

private noncomputable def spechtHeadAsModuleEquivQuotient {n : ℕ} (μ : n.Partition) :
    _root_.Representation.asModule (spechtHead k μ) ≃ₗ[k[Equiv.Perm (Fin n)]]
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ ⧸
        (spechtModuleRadical k μ).asSubmodule) := by
  let ρ : _root_.Representation k (Equiv.Perm (Fin n)) (spechtModule (R := k) μ).V :=
    (spechtModule (R := k) μ).ρ
  let S := spechtModuleRadical k μ; let ρq := spechtHead k μ
  let π : ρ.asModule →ₗ[k[Equiv.Perm (Fin n)]] ρq.asModule :=
    { toFun := fun x ↦ ρq.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x))
      map_add' := fun _ _ ↦ by rw [map_add, Submodule.Quotient.mk_add, map_add]
      map_smul' := fun a x ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          rw [RingHom.id_apply, zero_smul, map_zero, Submodule.Quotient.mk_zero, map_zero,
            zero_smul]
        | add _ _ h₁ h₂ =>
          rw [RingHom.id_apply, add_smul, map_add, Submodule.Quotient.mk_add, map_add, h₁, h₂,
            RingHom.id_apply, RingHom.id_apply, add_smul]
        | single g c =>
          apply ρq.asModuleEquiv.injective
          rw [RingHom.id_apply, LinearEquiv.apply_symm_apply,
            _root_.Representation.asModuleEquiv_map_smul,
            _root_.Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
            _root_.Representation.asAlgebraHom_single, _root_.Representation.asAlgebraHom_single,
            LinearMap.smul_apply, LinearMap.smul_apply, Submodule.Quotient.mk_smul]; rfl }
  refine ((Submodule.quotEquivOfEq _ _ (by
    ext x; rw [LinearMap.mem_ker]
    change ρq.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x)) = 0 ↔
      ρ.asModuleEquiv x ∈ S.toSubmodule
    rw [map_eq_zero_iff _ ρq.asModuleEquiv.symm.injective, Submodule.Quotient.mk_eq_zero] :
      LinearMap.ker π = S.asSubmodule)).symm.trans
    (LinearMap.quotKerEquivOfSurjective π fun y ↦ by
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective S.toSubmodule (ρq.asModuleEquiv y)
      refine ⟨ρ.asModuleEquiv.symm v, ρq.asModuleEquiv.injective ?_⟩
      change ρq.asModuleEquiv (ρq.asModuleEquiv.symm
        (Submodule.Quotient.mk (ρ.asModuleEquiv (ρ.asModuleEquiv.symm v)))) = _
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hv])).symm

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, `spechtHead k μ` carries a simple `k[S_n]`-module. -/
theorem isSimpleModule_spechtHead {n : ℕ} (μ : n.Partition) (hne : spechtModuleRadical k μ ≠ ⊤) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (_root_.Representation.asModule (spechtHead k μ)) :=
  (spechtHeadAsModuleEquivQuotient k μ).isSimpleModule_iff.mpr
    (isSimpleModule_spechtModule_quotient_radical k μ hne)

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, `spechtHead k μ` is an irreducible representation. -/
theorem isIrreducible_spechtHead {n : ℕ} (μ : n.Partition) (hne : spechtModuleRadical k μ ≠ ⊤) :
    _root_.Representation.IsIrreducible (spechtHead k μ) :=
  (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    (isSimpleModule_spechtHead k μ hne)

end FieldJames
end ArbitraryCharJames

/-! ### Concrete Non-Vacuity Witnesses on `μ = (2, 1) ⊢ 3` over `ℤ` and `ZMod 2` -/

section NonVacuity

private theorem polytabloid_eq_single_sub_single_ring (R : Type u) [CommRing R] {μ : YoungDiagram}
    (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ) :
    polytabloid (R := R) t = MonoidAlgebra.single (tabloid t) (1 : R) -
      MonoidAlgebra.single
        (Equiv.swap (firstColumnLabel h1 t) (secondRowLabel h1 t) • tabloid t) (1 : R) := by
  classical
  set a := firstColumnLabel h1 t; set c := secondRowLabel h1 t
  have hac : a ≠ c := (secondRowLabel_ne_firstColumnLabel h1 t).symm
  have hswap : Equiv.swap a c ∈ colSubgroup t := (mem_colSubgroup_iff h1 h2 t).mpr (Or.inr rfl)
  have hq1 : (⟨Equiv.swap a c, hswap⟩ : colSubgroup t) ≠ 1 := fun h ↦
    hac.symm (by simpa using congrArg (fun p : colSubgroup t ↦ p.1 a) h)
  have huniv : (Finset.univ : Finset (colSubgroup t)) = {1, ⟨Equiv.swap a c, hswap⟩} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff]; exact (mem_colSubgroup_iff h1 h2 t).mp q.2
  rw [polytabloid_eq_sum, huniv, Finset.sum_pair hq1.symm]
  simp [Equiv.Perm.sign_swap hac, sub_eq_add_neg]

/-- Concrete witness: the integral Specht module `S_ℤ^{(2,1)}` has rank `2`. -/
theorem finrank_spechtModule_two_one_int :
    Module.finrank ℤ (spechtModule (R := ℤ) (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 := by
  rw [finrank_spechtModule_ring, ← finrank_spechtModule, finrank_spechtModule_singletonSecondRow]

/-- Concrete witness in characteristic `2`: `S_{ZMod 2}^{(2,1)}` has dimension `2`. -/
theorem finrank_spechtModule_two_one_zmodTwo :
    Module.finrank (ZMod 2)
      (spechtModule (R := ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 := by
  rw [finrank_spechtModule_ring, ← finrank_spechtModule, finrank_spechtModule_singletonSecondRow]

/-- Concrete witness in characteristic `2`: although every polytabloid of shape `(2, 1)` is
self-orthogonal mod `2`, two distinct polytabloids pair to `1`, so `rad(S_{ZMod 2}^{(2,1)}) ≠ ⊤`. -/
theorem spechtModuleRadical_two_one_zmodTwo_ne_top :
    spechtModuleRadical (ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1) ≠ ⊤ := by
  classical
  let μ := TauCeti.Nat.Partition.singletonSecondRow 1; let D := YoungDiagram.ofPartition μ
  have h1 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_one 1
  have h2 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_two 1
  obtain ⟨t⟩ := YoungTableau.nonempty D
  set a := firstColumnLabel h1 t with ha_def; set c := secondRowLabel h1 t with hc_def
  have hca : c ≠ a := secondRowLabel_ne_firstColumnLabel h1 t
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, c} : Finset (Fin D.card))) (t := Finset.univ)
    (by rw [Finset.card_pair hca.symm, Finset.card_univ, Fintype.card_fin,
      YoungDiagram.card_ofPartition μ]; omega)
  have hba : b ≠ a := fun h ↦ hb (by simp [h])
  have hbc : b ≠ c := fun h ↦ hb (by simp [h])
  let t' : YoungTableau D := relabel (Equiv.swap b c) t
  have hfc' : firstColumnLabel h1 t' = a := by
    rw [firstColumnLabel_relabel, Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm]
  have hsr' : secondRowLabel h1 t' = b := by rw [secondRowLabel_relabel, Equiv.swap_apply_right]
  have hne1 : tabloid t' ≠ tabloid t := fun h ↦
    hbc (by simpa [hsr'] using (tabloid_eq_iff_secondRowLabel_eq h1 h2).mp h)
  have hne2 : Equiv.swap a b • tabloid t' ≠ tabloid t := fun h ↦ by
    rw [← tabloid_relabel, tabloid_eq_iff_secondRowLabel_eq h1 h2, secondRowLabel_relabel, hsr',
      Equiv.swap_apply_right] at h; exact hca.symm h
  have hne3 : tabloid t' ≠ Equiv.swap a c • tabloid t := fun h ↦ by
    rw [← tabloid_relabel, tabloid_eq_iff_secondRowLabel_eq h1 h2, hsr', secondRowLabel_relabel,
      Equiv.swap_apply_right] at h; exact hba h
  have heq4 : Equiv.swap a b • tabloid t' = Equiv.swap a c • tabloid t := by
    rw [← tabloid_relabel, ← tabloid_relabel, tabloid_eq_iff_secondRowLabel_eq h1 h2,
      secondRowLabel_relabel, secondRowLabel_relabel, secondRowLabel_relabel,
      Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
  refine (spechtModuleRadical_ne_top_iff_exists_tabloidForm_ne_zero (ZMod 2) μ).mpr ⟨t, t', ?_⟩
  rw [polytabloid_eq_single_sub_single_ring (ZMod 2) h1 h2 t,
    polytabloid_eq_single_sub_single_ring (ZMod 2) h1 h2 t', hfc', hsr', ← ha_def, ← hc_def]
  simp only [map_sub, LinearMap.sub_apply, tabloidForm, permutationForm_single_left,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne1, ite_eq_right hne2,
    ite_eq_right hne3, ite_eq_left heq4, mul_zero, mul_one, sub_zero, zero_sub, neg_neg]
  decide

/-- Concrete witness in characteristic `2`: `D_{ZMod 2}^{(2,1)}` is a simple
`(ZMod 2)[S_3]`-module. -/
theorem isSimpleModule_spechtHead_two_one_zmodTwo :
    IsSimpleModule (ZMod 2)[Equiv.Perm (Fin 3)]
      (_root_.Representation.asModule
        (spechtHead (ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1))) :=
  isSimpleModule_spechtHead (ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1)
    spechtModuleRadical_two_one_zmodTwo_ne_top

end NonVacuity

end RepresentationTheory.SymmetricGroup
