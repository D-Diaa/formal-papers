module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Explicit Group Homology and Induced Maps for the Klein Four-Group

Explicit tensor-product free resolution `Q = P ⊠ P` of the Klein four-group `V₄ ≅ C₂ × C₂` over an
arbitrary commutative ring `k`, explicit computation of `H_q(V₄; 𝔽₂)` and `H_q(V₄; ℤ)` in every
degree, Schwermer–Vogtmann injectivity of order-2 subgroup inclusions (`\label{inducedMaps}`,
item 3), and Rahm's Lemma 32 (`\label{D2blocks}`) on the linear independence of the three order-2
subgroups in `H_q(V₄; ℤ)` for odd `q ≥ 3` (together with its sharpness at `q = 1`).

## Main declarations

* `groupHomology.KleinFourProd`, `groupHomology.CyclicTwo`,
  `groupHomology.kleinFourIncl₁`, `groupHomology.kleinFourIncl₂`, `groupHomology.kleinFourIncl₃`.
* `groupHomology.kleinFourProdZModTwoLinearEquiv`, `groupHomology.finrank_kleinFour_zmodTwo`.
* `groupHomology.kleinFourProdIntLinearEquivOdd`, `groupHomology.kleinFourProdIntLinearEquivEven`,
  `groupHomology.two_smul_kleinFour_int`.
* `groupHomology.map_injective_of_card_two_kleinFour`.
* `groupHomology.kleinFour_three_inclusions_sum_injective`,
  `groupHomology.kleinFour_three_inclusions_sum_not_injective_one`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep Representation

namespace groupHomology

section KleinFourGroup

/-- Canonical product carrier `C₂ × C₂` for the Klein four-group. -/
abbrev KleinFourProd : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- Canonical order-2 cyclic carrier `C₂`. -/
abbrev CyclicTwo : Type := Multiplicative (ZMod 2)

private abbrev v4g₁ : KleinFourProd := Multiplicative.ofAdd (1, 0)

private abbrev v4g₂ : KleinFourProd := Multiplicative.ofAdd (0, 1)

private abbrev v4g₃ : KleinFourProd := Multiplicative.ofAdd (1, 1)

private abbrev v4c : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)

/-- First canonical inclusion `C₂ →* V₄`, `a ↦ (a, 0)`. -/
def kleinFourIncl₁ : CyclicTwo →* KleinFourProd :=
  (AddMonoidHom.inl (ZMod 2) (ZMod 2)).toMultiplicative

@[simp, grind =]
theorem kleinFourIncl₁_apply (a : CyclicTwo) :
    kleinFourIncl₁ a = Multiplicative.ofAdd (Multiplicative.toAdd a, (0 : ZMod 2)) := by rfl

/-- Second canonical inclusion `C₂ →* V₄`, `a ↦ (0, a)`. -/
def kleinFourIncl₂ : CyclicTwo →* KleinFourProd :=
  (AddMonoidHom.inr (ZMod 2) (ZMod 2)).toMultiplicative

@[simp, grind =]
theorem kleinFourIncl₂_apply (a : CyclicTwo) :
    kleinFourIncl₂ a = Multiplicative.ofAdd ((0 : ZMod 2), Multiplicative.toAdd a) := by rfl

/-- Third (diagonal) canonical inclusion `C₂ →* V₄`, `a ↦ (a, a)`. -/
def kleinFourIncl₃ : CyclicTwo →* KleinFourProd :=
  (AddMonoidHom.prod (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2))).toMultiplicative

@[simp, grind =]
theorem kleinFourIncl₃_apply (a : CyclicTwo) :
    kleinFourIncl₃ a = Multiplicative.ofAdd (Multiplicative.toAdd a, Multiplicative.toAdd a) := by
  rfl

private abbrev v4TrivialHom {k H G : Type} [CommRing k] [Group H] [Group G] (f : H →* G)
    (A : Type) [AddCommGroup A] [Module k A] :
    Rep.trivial k H A ⟶ Rep.res f (Rep.trivial k G A) :=
  Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }

private def mulEquivHomologyEquiv {k H G : Type} [CommRing k] [Group H] [Group G] (e : H ≃* G)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology (Rep.trivial k H A) q ≃ₗ[k] groupHomology (Rep.trivial k G A) q :=
  (groupHomology.mapIso (A := Rep.trivial k H A) (B := Rep.trivial k G A) e (LinearEquiv.refl k A)
    (fun _ ↦ rfl) q).toLinearEquiv

private theorem map_injective_of_retraction {k H G : Type} [CommRing k] [Group H] [Group G]
    (i : H →* G) (r : G →* H) (hri : r.comp i = MonoidHom.id H)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    Function.Injective (groupHomology.map i (v4TrivialHom (k := k) i A) q) := by
  have hcomp : groupHomology.map i (v4TrivialHom (k := k) i A) q ≫
      groupHomology.map r (v4TrivialHom (k := k) r A) q =
      𝟙 (groupHomology (Rep.trivial k H A) q) := by
    rw [← groupHomology.map_comp]
    exact (groupHomology.map_congr (B := Rep.trivial k H A) hri (LinearMap.ext fun _ ↦ rfl) q).trans
      (groupHomology.map_id (A := Rep.trivial k H A) (n := q))
  exact Function.LeftInverse.injective (g := groupHomology.map r (v4TrivialHom (k := k) r A) q)
    fun x ↦ by simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using ConcreteCategory.congr_hom hcomp x

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; interval_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Group-ring differential factor `g + (-1)^m • 1` in `k[V₄]`. -/
private def v4Edge (k : Type) [CommRing k] (g : KleinFourProd) (m : ℕ) :
    MonoidAlgebra k KleinFourProd :=
  MonoidAlgebra.single g 1 + (if Even m then (1 : k) else -1) • MonoidAlgebra.single 1 1

private theorem v4Edge_mul_succ (k : Type) [CommRing k] (g : KleinFourProd) (m : ℕ) :
    v4Edge k g m * v4Edge k g (m + 1) = 0 := by
  have hg : g * g = 1 := IsKleinFour.mul_self g
  dsimp only [v4Edge]
  by_cases hm : Even m
  · have hm' : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
    simp only [hm, hm', ite_true, ite_false, one_smul, neg_smul, add_mul, mul_add, mul_neg,
      MonoidAlgebra.single_mul_single, hg, mul_one, one_mul]; abel
  · have hm' : Even (m + 1) := by rwa [Nat.even_add_one]
    simp only [hm, hm', ite_true, ite_false, one_smul, neg_smul, add_mul, mul_add, neg_mul,
      MonoidAlgebra.single_mul_single, hg, mul_one, one_mul]; abel

/-- Generator image for `v4Diff k n` on `Fin (n + 2)`. -/
private def v4DiffGen (k : Type) [CommRing k] (n : ℕ) (i : Fin (n + 2)) :
    Rep.free k KleinFourProd (Fin (n + 1)) :=
  (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩ (v4Edge k v4g₁ i.1) else 0) +
  (if hj : i.1 < n + 1 then
    (-1 : k) ^ i.1 • Finsupp.single ⟨i.1, hj⟩ (v4Edge k v4g₂ (n + 1 - i.1)) else 0)

/-- Differential `dₙ : Q_{n+1} ⟶ Qₙ` of the tensor-product free resolution `Q = P ⊠ P` of `V₄`. -/
private def v4Diff (k : Type) [CommRing k] (n : ℕ) :
    Rep.free k KleinFourProd (Fin (n + 2)) ⟶ Rep.free k KleinFourProd (Fin (n + 1)) :=
  Rep.freeLift k KleinFourProd _ (v4DiffGen k n)

private theorem v4Free_ρ_single (k : Type) [CommRing k] {α : Type} (g : KleinFourProd)
    (i : α) (x : MonoidAlgebra k KleinFourProd) :
    (Rep.free k KleinFourProd α).ρ g (Finsupp.single i x) =
      Finsupp.single i (MonoidAlgebra.single g 1 * x) := by
  let L : MonoidAlgebra k KleinFourProd →ₗ[k] Rep.free k KleinFourProd α :=
    (Rep.free k KleinFourProd α).ρ g ∘ₗ Finsupp.lsingle i
  let R : MonoidAlgebra k KleinFourProd →ₗ[k] Rep.free k KleinFourProd α :=
    Finsupp.lsingle i ∘ₗ LinearMap.mulLeft k (MonoidAlgebra.single g 1)
  have hLR : L = R := MonoidAlgebra.lhom_ext' fun h ↦ LinearMap.ext_ring <| by
    simp [L, R, Rep.free, Representation.free, Representation.finsupp,
      Representation.ofMulAction_single, MonoidAlgebra.single_mul_single]
  exact LinearMap.congr_fun hLR x

private theorem v4Diff_single (k : Type) [CommRing k] (n : ℕ) (i : Fin (n + 2))
    (g : KleinFourProd) :
    (v4Diff k n).hom (Finsupp.single i (MonoidAlgebra.single g 1)) =
      (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩
          (MonoidAlgebra.single g 1 * v4Edge k v4g₁ i.1) else 0) +
      (if hj : i.1 < n + 1 then (-1 : k) ^ i.1 • Finsupp.single ⟨i.1, hj⟩
          (MonoidAlgebra.single g 1 * v4Edge k v4g₂ (n + 1 - i.1)) else 0) := by
  have hfl : (v4Diff k n).hom (Finsupp.single i (MonoidAlgebra.single g 1)) =
      (1 : k) • (Rep.free k KleinFourProd (Fin (n + 1))).ρ g (v4DiffGen k n i) :=
    Representation.freeLift_single_single (Rep.free k KleinFourProd (Fin (n + 1))).ρ
      i g 1 (v4DiffGen k n)
  rw [hfl, one_smul]; dsimp only [v4DiffGen]; rw [map_add]; congr 1
  · split_ifs with hi
    · exact v4Free_ρ_single k g _ _
    · exact map_zero _
  · split_ifs with hj
    · rw [map_smul, v4Free_ρ_single]
    · exact map_zero _

private theorem v4Diff_single_mul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n + 2))
    (x : MonoidAlgebra k KleinFourProd) :
    (v4Diff k n).hom (Finsupp.single i x) =
      (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩ (x * v4Edge k v4g₁ i.1) else 0) +
      (if hj : i.1 < n + 1 then
        (-1 : k) ^ i.1 • Finsupp.single ⟨i.1, hj⟩ (x * v4Edge k v4g₂ (n + 1 - i.1)) else 0) := by
  let L : MonoidAlgebra k KleinFourProd →ₗ[k] Rep.free k KleinFourProd (Fin (n + 1)) :=
    (v4Diff k n).hom.toLinearMap ∘ₗ Finsupp.lsingle i
  let R : MonoidAlgebra k KleinFourProd →ₗ[k] Rep.free k KleinFourProd (Fin (n + 1)) :=
    (if hi : 0 < i.1 then Finsupp.lsingle ⟨i.1 - 1, by omega⟩ ∘ₗ
        LinearMap.mulRight k (v4Edge k v4g₁ i.1) else 0) +
    (if hj : i.1 < n + 1 then (-1 : k) ^ i.1 • (Finsupp.lsingle ⟨i.1, hj⟩ ∘ₗ
        LinearMap.mulRight k (v4Edge k v4g₂ (n + 1 - i.1))) else 0)
  have hR (y : MonoidAlgebra k KleinFourProd) : R y =
      (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩ (y * v4Edge k v4g₁ i.1) else 0) +
      (if hj : i.1 < n + 1 then
        (-1 : k) ^ i.1 • Finsupp.single ⟨i.1, hj⟩ (y * v4Edge k v4g₂ (n + 1 - i.1)) else 0) := by
    dsimp only [R, LinearMap.add_apply]; congr 1 <;> split_ifs <;> simp
  have hLR : L = R := MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
    change (v4Diff k n).hom (Finsupp.single i (MonoidAlgebra.single g 1)) = R _
    rw [hR]; exact v4Diff_single k n i g
  exact (LinearMap.congr_fun hLR x).trans (hR x)

private theorem v4Diff_comp (k : Type) [CommRing k] (n : ℕ) :
    v4Diff k (n + 1) ≫ v4Diff k n = 0 := by
  refine Rep.free_ext k KleinFourProd _ _ _ fun i ↦ ?_
  change (v4Diff k n).hom ((v4Diff k (n + 1)).hom (Finsupp.single i (MonoidAlgebra.single 1 1))) = 0
  rw [v4Diff_single, map_add]
  have hone : MonoidAlgebra.single (1 : KleinFourProd) (1 : k) = 1 := rfl
  have hL : (v4Diff k n).hom (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩
      (MonoidAlgebra.single 1 1 * v4Edge k v4g₁ i.1) else 0) =
      if hmid : 0 < i.1 ∧ i.1 < n + 2 then (-1 : k) ^ (i.1 - 1) • Finsupp.single ⟨i.1 - 1, by omega⟩
        (v4Edge k v4g₁ i.1 * v4Edge k v4g₂ (n + 2 - i.1)) else 0 := by
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi, hone, one_mul, v4Diff_single_mul]
      have hz1 : (if hi2 : 0 < i.1 - 1 then Finsupp.single (⟨i.1 - 1 - 1, by omega⟩ : Fin (n + 1))
          (v4Edge k v4g₁ i.1 * v4Edge k v4g₁ (i.1 - 1)) else 0) = 0 := by
        split_ifs with hi2
        · rw [mul_comm, show v4Edge k v4g₁ i.1 = v4Edge k v4g₁ ((i.1 - 1) + 1) by congr 1; omega,
            v4Edge_mul_succ, Finsupp.single_zero]
        · rfl
      rw [hz1, zero_add]
      by_cases hj : i.1 < n + 2
      · rw [dite_eq_left (show i.1 - 1 < n + 1 by omega), dite_eq_left ⟨hi, hj⟩,
          show n + 1 - (i.1 - 1) = n + 2 - i.1 by omega]
      · rw [dite_eq_right (show ¬ i.1 - 1 < n + 1 by omega), dite_eq_right (by tauto)]
    · rw [dite_eq_right hi, map_zero, dite_eq_right (by tauto)]
  have hR : (v4Diff k n).hom (if hj : i.1 < n + 2 then (-1 : k) ^ i.1 • Finsupp.single ⟨i.1, hj⟩
      (MonoidAlgebra.single 1 1 * v4Edge k v4g₂ (n + 2 - i.1)) else 0) =
      if hmid : 0 < i.1 ∧ i.1 < n + 2 then (-1 : k) ^ i.1 • Finsupp.single ⟨i.1 - 1, by omega⟩
        (v4Edge k v4g₂ (n + 2 - i.1) * v4Edge k v4g₁ i.1) else 0 := by
    by_cases hj : i.1 < n + 2
    · rw [dite_eq_left hj, hone, one_mul, map_smul, v4Diff_single_mul, smul_add]
      have hz2 : (-1 : k) ^ i.1 • (if hj2 : i.1 < n + 1 then
          (-1 : k) ^ i.1 • Finsupp.single (⟨i.1, hj2⟩ : Fin (n + 1))
            (v4Edge k v4g₂ (n + 2 - i.1) * v4Edge k v4g₂ (n + 1 - i.1)) else 0) = 0 := by
        split_ifs with hj2
        · rw [mul_comm, show v4Edge k v4g₂ (n + 2 - i.1) = v4Edge k v4g₂ ((n + 1 - i.1) + 1) by
              congr 1; omega, v4Edge_mul_succ, Finsupp.single_zero, smul_zero, smul_zero]
        · exact smul_zero _
      rw [hz2, add_zero]
      by_cases hi : 0 < i.1
      · rw [dite_eq_left hi, dite_eq_left ⟨hi, hj⟩]
      · rw [dite_eq_right hi, smul_zero, dite_eq_right (by tauto)]
    · rw [dite_eq_right hj, map_zero, dite_eq_right (by tauto)]
  rw [hL, hR]; split_ifs with hmid
  · rw [mul_comm (v4Edge k v4g₂ _), ← add_smul, show (-1 : k) ^ (i.1 - 1) + (-1 : k) ^ i.1 = 0 by
      conv_lhs => rhs; rw [show i.1 = (i.1 - 1) + 1 by omega, pow_succ]
      ring, zero_smul]
  · simp

/-- The explicit free `k[V₄]`-resolution complex `Q = P ⊠ P`. -/
private abbrev kleinFourComplex (k : Type) [CommRing k] : ChainComplex (Rep k KleinFourProd) ℕ :=
  ChainComplex.of (fun n ↦ Rep.free k KleinFourProd (Fin (n + 1))) (v4Diff k) (v4Diff_comp k)

private theorem kleinFourComplex_d (k : Type) [CommRing k] (n : ℕ) :
    (kleinFourComplex k).d (n + 1) n = v4Diff k n := by
  dsimp only [kleinFourComplex]; exact ChainComplex.of_d _ _ n

/-- Augmentation `ε : Q₀ = k[V₄] ⟶ k` sending `g ↦ 1`. -/
private def v4Aug (k : Type) [CommRing k] :
    Rep.free k KleinFourProd (Fin 1) ⟶ Rep.trivial k KleinFourProd k :=
  Rep.freeLift k KleinFourProd _ fun _ ↦ (1 : k)

private theorem v4Aug_single (k : Type) [CommRing k] (g : KleinFourProd) (r : k) :
    (v4Aug k).hom (Finsupp.single (0 : Fin 1) (MonoidAlgebra.single g r)) = r := by
  change (Representation.freeLift _ _) (Finsupp.single 0 (MonoidAlgebra.single g r)) = r
  rw [Representation.freeLift_single_single]; simp

private theorem v4Diff_zero_comp_aug (k : Type) [CommRing k] : v4Diff k 0 ≫ v4Aug k = 0 := by
  refine Rep.free_ext k KleinFourProd _ _ _ fun i ↦ ?_
  change (v4Aug k).hom ((v4Diff k 0).hom (Finsupp.single i (MonoidAlgebra.single 1 1))) = 0
  rw [v4Diff_single, map_add]
  have h1 (g : KleinFourProd) : (v4Aug k).hom (Finsupp.single (0 : Fin 1)
      (MonoidAlgebra.single 1 1 * (MonoidAlgebra.single g 1 + -MonoidAlgebra.single 1 1))) = 0 := by
    rw [mul_add, mul_neg, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      Finsupp.single_add, Finsupp.single_neg, map_add, map_neg, v4Aug_single, v4Aug_single,
      add_neg_cancel]
  fin_cases i <;> simp [v4Edge, h1]

/-- `k`-linear contracting homotopy `Hₙ : Qₙ →ₗ[k] Q_{n+1}` on `kleinFourComplex k`. -/
private def v4Homotopy (k : Type) [CommRing k] (n : ℕ) :
    (Rep.free k KleinFourProd (Fin (n + 1))) →ₗ[k] (Rep.free k KleinFourProd (Fin (n + 2))) :=
  Finsupp.linearCombination k (fun x : Fin (n + 1) × KleinFourProd ↦
    let p := Multiplicative.toAdd x.2
    (if p.1 = 1 then
      Finsupp.single x.1.succ (MonoidAlgebra.single (Multiplicative.ofAdd (0, p.2)) 1)
    else 0) +
    (if x.1.1 = 0 ∧ p.2 = 1 then Finsupp.single 0 (MonoidAlgebra.single 1 1) else 0)) ∘ₗ
    (Finsupp.curryLinearEquiv k).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (MonoidAlgebra.coeffLinearEquiv _).toLinearMap

private theorem v4Homotopy_single (k : Type) [CommRing k] (n : ℕ) (i : Fin (n + 1))
    (g : KleinFourProd) :
    v4Homotopy k n (Finsupp.single i (MonoidAlgebra.single g 1)) =
      (if (Multiplicative.toAdd g).1 = 1 then
        Finsupp.single i.succ
          (MonoidAlgebra.single (Multiplicative.ofAdd (0, (Multiplicative.toAdd g).2)) 1)
      else 0) +
      (if i.1 = 0 ∧ (Multiplicative.toAdd g).2 = 1 then
        Finsupp.single 0 (MonoidAlgebra.single 1 1) else 0) := by
  simp [v4Homotopy]

private theorem v4Homotopy_zero (k : Type) [CommRing k]
    (x : Fin 1 →₀ MonoidAlgebra k KleinFourProd) :
    (v4Diff k 0).hom (v4Homotopy k 0 x) +
        (v4Aug k).hom x • Finsupp.single (0 : Fin 1) (MonoidAlgebra.single 1 1) = x := by
  let LHS : (Fin 1 →₀ MonoidAlgebra k KleinFourProd) →ₗ[k]
      (Fin 1 →₀ MonoidAlgebra k KleinFourProd) :=
    (v4Diff k 0).hom.toLinearMap.comp (v4Homotopy k 0) +
      LinearMap.toSpanSingleton k _ (Finsupp.single (0 : Fin 1) (MonoidAlgebra.single 1 1)) ∘ₗ
        (v4Aug k).hom.toLinearMap
  have hEq : LHS = LinearMap.id :=
    Finsupp.lhom_ext' fun i ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
      have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
      rcases h : Multiplicative.toAdd g with ⟨a, b⟩
      rw [hg, h]; fin_cases i
      change (v4Diff k 0).hom (v4Homotopy k 0 (Finsupp.single 0 (MonoidAlgebra.single _ 1))) +
          (v4Aug k).hom (Finsupp.single 0 (MonoidAlgebra.single _ 1)) •
            Finsupp.single 0 (MonoidAlgebra.single 1 1) =
        Finsupp.single 0 (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1)
      rw [v4Homotopy_single, v4Aug_single, one_smul]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have hone0 : (1 : KleinFourProd) = Multiplicative.ofAdd (0, 0) := rfl
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · simp [h01, hone0]
      · simp only [toAdd_ofAdd, h01, ↓reduceIte, zero_add, Fin.val_zero, and_self]
        rw [v4Diff_single]
        simp [v4Edge, v4g₂, mul_add, MonoidAlgebra.single_mul_single, Finsupp.single_add]
      · simp only [toAdd_ofAdd, ↓reduceIte, Fin.val_zero, h01, and_false, add_zero]
        rw [v4Diff_single]
        simp [hone0, v4Edge, v4g₁, mul_add, MonoidAlgebra.single_mul_single, ← ofAdd_add,
          Finsupp.single_add]
      · simp only [toAdd_ofAdd, ↓reduceIte, Fin.val_zero, and_self, map_add]
        rw [v4Diff_single, v4Diff_single]
        simp [v4Edge, v4g₁, v4g₂, mul_add, MonoidAlgebra.single_mul_single, ← ofAdd_add,
          Finsupp.single_add]
  exact LinearMap.congr_fun hEq x

private theorem v4Homotopy_succ (k : Type) [CommRing k] (n : ℕ)
    (x : Fin (n + 2) →₀ MonoidAlgebra k KleinFourProd) :
    (v4Diff k (n + 1)).hom (v4Homotopy k (n + 1) x) +
        v4Homotopy k n ((v4Diff k n).hom x) = x := by
  let LHS : (Fin (n + 2) →₀ MonoidAlgebra k KleinFourProd) →ₗ[k]
      (Fin (n + 2) →₀ MonoidAlgebra k KleinFourProd) :=
    (v4Diff k (n + 1)).hom.toLinearMap.comp (v4Homotopy k (n + 1)) +
      (v4Homotopy k n).comp (v4Diff k n).hom.toLinearMap
  have hEq : LHS = LinearMap.id :=
    Finsupp.lhom_ext' fun i ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
      have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
      rcases h : Multiplicative.toAdd g with ⟨a, b⟩
      rw [hg, h]
      change (v4Diff k (n + 1)).hom (v4Homotopy k (n + 1)
          (Finsupp.single i (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1))) +
        v4Homotopy k n ((v4Diff k n).hom
          (Finsupp.single i (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1))) =
        Finsupp.single i (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1)
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hone0 : (1 : KleinFourProd) = Multiplicative.ofAdd (0, 0) := rfl
      have hmul₁ (x y : ZMod 2) (m : ℕ) :
          MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) (1 : k) * v4Edge k v4g₁ m =
            MonoidAlgebra.single (Multiplicative.ofAdd (x + 1, y)) 1 +
            (if Even m then (1 : k) else -1) •
              MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) 1 := by
        simp [v4Edge, mul_add, MonoidAlgebra.single_mul_single, v4g₁, ← ofAdd_add]
      have hmul₂ (x y : ZMod 2) (m : ℕ) :
          MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) (1 : k) * v4Edge k v4g₂ m =
            MonoidAlgebra.single (Multiplicative.ofAdd (x, y + 1)) 1 +
            (if Even m then (1 : k) else -1) •
              MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) 1 := by
        simp [v4Edge, mul_add, MonoidAlgebra.single_mul_single, v4g₂, ← ofAdd_add]
      rw [v4Homotopy_single, v4Diff_single]
      rcases i with ⟨iv, hiv⟩; rcases iv with _ | _ | iv'
      · have h0lt : (0 : ℕ) < n + 1 := Nat.zero_lt_succ n
        have h1lt : (1 : ℕ) < n + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ n)
        simp only [Nat.not_lt_zero, ↓reduceDIte, zero_add, h0lt, pow_zero, one_smul,
          Nat.sub_zero, toAdd_ofAdd, true_and]
        rw [map_add, hmul₂, Finsupp.single_add, ← Finsupp.smul_single, map_add, map_smul,
          v4Homotopy_single, v4Homotopy_single]
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
        · by_cases hn : Even (n + 1) <;> simp [h01, hone0, hn]
        · simp only [toAdd_ofAdd, h01, h11, ↓reduceIte, zero_add, map_zero, hone0]
          rw [v4Diff_single]
          by_cases hn : Even (n + 1) <;> simp [hmul₂, hn, Nat.even_add_one, Finsupp.single_add]
        · simp only [toAdd_ofAdd, h01, ↓reduceIte, zero_add, add_zero, map_zero, hone0]
          rw [v4Diff_single]
          by_cases hn : Even (n + 1) <;>
            simp [h1lt, hmul₁, hmul₂, hn, Nat.even_add_one, Finsupp.single_add] <;> abel
        · simp only [toAdd_ofAdd, h01, h11, ↓reduceIte, hone0]
          rw [v4Diff_single, v4Diff_single]
          by_cases hn : Even (n + 1) <;>
            simp [h1lt, hmul₁, hmul₂, hn, Nat.even_add_one, Finsupp.single_add, h11] <;> abel
      · have h1pos : (0 : ℕ) < 1 := Nat.one_pos; have h2pos : (0 : ℕ) < 2 := by decide
        simp only [h1pos, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
          ↓reduceIte, add_zero, toAdd_ofAdd, Nat.sub_self]
        by_cases hj : (1 : ℕ) < n + 1
        · have hj' : (2 : ℕ) < n + 2 := by omega
          simp only [hj, ↓reduceDIte, zero_add, pow_one, neg_smul, one_smul]
          rw [map_add, map_neg, hmul₁, hmul₂, Finsupp.single_add, ← Finsupp.smul_single,
            Finsupp.single_add, ← Finsupp.smul_single, map_add, map_smul, map_add, map_smul,
            v4Homotopy_single, v4Homotopy_single, v4Homotopy_single, v4Homotopy_single]
          rcases zmod2_cases a with rfl | rfl
          · by_cases hne : Even n <;> rcases zmod2_cases b with rfl | rfl <;> simp [h01, hne]
          · simp only [↓reduceIte]; rw [v4Diff_single]
            have hmod : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
            by_cases hne : Even n <;> rcases zmod2_cases b with rfl | rfl <;>
              simp [h01, h11, hmod, h2pos, hj', hmul₁, hmul₂, hne, Finsupp.single_add] <;> abel
        · obtain rfl : n = 0 := by omega
          rw [dite_eq_right (lt_irrefl 1), add_zero, hmul₁, Finsupp.single_add,
            ← Finsupp.smul_single, map_add, map_smul, v4Homotopy_single, v4Homotopy_single]
          rcases zmod2_cases a with rfl | rfl
          · rcases zmod2_cases b with rfl | rfl <;> simp [h01]
          · simp only [↓reduceIte]; rw [v4Diff_single]
            rcases zmod2_cases b with rfl | rfl <;>
              simp [h01, h11, h2pos, hmul₁, Finsupp.single_add]
      · have hpos : 0 < iv' + 2 := Nat.succ_pos _; have hpos3 : 0 < iv' + 3 := Nat.succ_pos _
        have hne0 : iv' + 2 ≠ 0 := Nat.succ_ne_zero _
        simp only [hpos, ↓reduceDIte, hne0, false_and, ↓reduceIte, add_zero, toAdd_ofAdd]
        by_cases hj : iv' + 2 < n + 1
        · have hj' : iv' + 3 < n + 2 := by omega
          have hsub : n + 2 - (iv' + 3) = n + 1 - (iv' + 2) := by omega
          have hpow : (-1 : k) ^ (iv' + 3) = -((-1 : k) ^ (iv' + 2)) := by rw [pow_succ]; ring
          have hpe : (-1 : k) ^ (iv' + 2) = if Even iv' then 1 else -1 := by
            by_cases he : Even iv'
            · simp [he, pow_add, he.neg_one_pow]
            · simp [he, pow_add, (Nat.not_even_iff_odd.1 he).neg_one_pow]
          simp only [hj, ↓reduceDIte]
          rw [map_add, map_smul, hmul₁, hmul₂, Finsupp.single_add, ← Finsupp.smul_single,
            Finsupp.single_add, ← Finsupp.smul_single, map_add, map_smul, map_add, map_smul,
            v4Homotopy_single, v4Homotopy_single, v4Homotopy_single, v4Homotopy_single]
          rcases zmod2_cases a with rfl | rfl
          · by_cases he : Even iv' <;> simp [h01, he, Nat.even_add_one, Fin.succ_mk]
          · simp only [↓reduceIte]; rw [v4Diff_single]
            by_cases he : Even iv' <;> by_cases hne : Even (n - (iv' + 1)) <;>
              simp [h01, h11, hpos3, hj', hsub, hmul₁, hmul₂, he, hne, Nat.even_add_one,
                hpow, hpe, Fin.succ_mk, Finsupp.single_add] <;> abel
        · have hj' : ¬ (iv' + 3 < n + 2) := by omega
          rw [dite_eq_right hj, add_zero, hmul₁, Finsupp.single_add,
            ← Finsupp.smul_single, map_add, map_smul, v4Homotopy_single, v4Homotopy_single]
          rcases zmod2_cases a with rfl | rfl
          · by_cases he : Even iv' <;> simp [h01, he, Nat.even_add_one, Fin.succ_mk]
          · simp only [↓reduceIte]; rw [v4Diff_single]
            by_cases he : Even iv' <;>
              simp [h01, h11, hpos3, hj', hmul₁, he, Nat.even_add_one,
                Fin.succ_mk, Finsupp.single_add]
  exact LinearMap.congr_fun hEq x

/-- The tensor-product projective resolution of `k` as a trivial `k[V₄]`-representation. -/
private def kleinFourResolution (k : Type) [CommRing k] :
    ProjectiveResolution (Rep.trivial k KleinFourProd k) where
  complex := kleinFourComplex k
  projective n := (inferInstance : Projective (Rep.free k KleinFourProd (Fin (n + 1))))
  π := ((kleinFourComplex k).toSingle₀Equiv _).symm ⟨v4Aug k, v4Diff_zero_comp_aug k⟩
  quasiIso := {
    quasiIsoAt := fun m ↦ by
      rcases m with _ | m
      · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
        constructor
        · apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx; refine ⟨v4Homotopy k 0 x, ?_⟩
          have h := v4Homotopy_zero k x
          rw [(show (v4Aug k).hom x = 0 from hx), zero_smul, add_zero] at h
          exact (congrArg (fun f ↦ f.hom (v4Homotopy k 0 x)) (kleinFourComplex_d k 0)).trans h
        · rw [Rep.epi_iff_surjective]
          exact fun r ↦ ⟨Finsupp.single 0 (MonoidAlgebra.single 1 r), v4Aug_single k 1 r⟩
      · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
        apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx; refine ⟨v4Homotopy k (m + 1) x, ?_⟩
        have h := v4Homotopy_succ k m x
        have hx' : (v4Diff k m).hom x = 0 :=
          (congrArg (fun f ↦ f.hom x) (kleinFourComplex_d k m)).symm.trans hx
        rw [hx', map_zero, add_zero] at h
        exact (congrArg (fun f ↦ f.hom (v4Homotopy k (m + 1) x))
          (kleinFourComplex_d k (m + 1))).trans h }

/-- Coinvariant differential `δₙ : (Fin (n + 2) → k) →ₗ[k] (Fin (n + 1) → k)` of `V₄`. -/
private def v4CoinvDiff (k : Type) [CommRing k] (n : ℕ) :
    (Fin (n + 2) → k) →ₗ[k] (Fin (n + 1) → k) where
  toFun v i :=
    (if Even (i.1 + 1) then (2 : k) * v i.succ else 0) +
    (if Even (n + 1 - i.1) then (-1 : k) ^ i.1 * 2 * v i.castSucc else 0)
  map_add' _ _ := by ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private theorem v4CoinvDiff_comp (k : Type) [CommRing k] (n : ℕ) :
    ModuleCat.ofHom (v4CoinvDiff k (n + 1)) ≫ ModuleCat.ofHom (v4CoinvDiff k n) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_)
  change (v4CoinvDiff k n (v4CoinvDiff k (n + 1) v)) i = 0
  dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
  have h3 : n + 2 - (i.1 + 1) = n + 1 - i.1 := by omega
  have h4 : i.succ.castSucc = i.castSucc.succ := by ext; rfl
  by_cases he1 : Even (i.1 + 1) <;> by_cases he2 : Even (n + 1 - i.1)
  · have hne1 : ¬ Even (i.1 + 1 + 1) := by rwa [Nat.even_add_one, not_not]
    have hne2 : ¬ Even (n + 2 - i.1) := by
      rw [show n + 2 - i.1 = (n + 1 - i.1) + 1 by omega, Nat.even_add_one]; exact not_not.2 he2
    simp only [he1, he2, Fin.val_succ, Fin.val_castSucc, h3, hne1, hne2, h4, ↓reduceIte,
      zero_add, add_zero, pow_succ]; ring
  · simp [he1, he2, h3, Nat.even_add_one]
  · simp [he1, he2, show n + 2 - i.1 = (n + 1 - i.1) + 1 by omega, Nat.even_add_one]
  · simp [he1, he2]

/-- Explicit chain complex `(Fin (n + 1) → k)` computing `H_*(V₄; k)`. -/
private abbrev kleinFourCoinvComplex (k : Type) [CommRing k] : ChainComplex (ModuleCat k) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of k (Fin (n + 1) → k))
    (fun n ↦ ModuleCat.ofHom (v4CoinvDiff k n)) (v4CoinvDiff_comp k)

private theorem kleinFourCoinvComplex_d (k : Type) [CommRing k] (n : ℕ) :
    (kleinFourCoinvComplex k).d (n + 1) n = ModuleCat.ofHom (v4CoinvDiff k n) := by
  dsimp only [kleinFourCoinvComplex]; exact ChainComplex.of_d _ _ n

private def v4CoinvEquiv (k : Type) [CommRing k] (n : ℕ) :
    ((kleinFourComplex k).coinvariantsTensorObj (Rep.trivial k KleinFourProd k)).X n ≃ₗ[k]
      (Fin (n + 1) → k) :=
  (Rep.coinvariantsTensorFreeLEquiv (Rep.trivial k KleinFourProd k) (Fin (n + 1))).trans
    (Finsupp.linearEquivFunOnFinite k k (Fin (n + 1)))

private theorem v4CoinvEquiv_mk (k : Type) [CommRing k] (n : ℕ) (a : k) (j : Fin (n + 1))
    (g : KleinFourProd) (r : k) :
    v4CoinvEquiv k n (Rep.coinvariantsTensorMk (Rep.trivial k KleinFourProd k)
      (Rep.free k KleinFourProd (Fin (n + 1))) a (Finsupp.single j (MonoidAlgebra.single g r))) =
      Pi.single j (r * a) := by
  ext i
  have h := congrArg (fun f ↦ f i)
    (Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single (Rep.trivial k KleinFourProd k) a j g r)
  change ((Rep.trivial k KleinFourProd k).coinvariantsTensorFreeToFinsupp (Fin (n + 1))
      (Representation.Coinvariants.mk ((Rep.trivial k KleinFourProd k).ρ.tprod
          (Representation.free k KleinFourProd (Fin (n + 1))))
        (a ⊗ₜ[k] Finsupp.single j (MonoidAlgebra.single g r)))) i =
    (Pi.single j (r * a) : Fin (n + 1) → k) i
  rw [h, Finsupp.single_apply, Pi.single_apply]
  by_cases hij : j = i <;> simp [hij, eq_comm]

private def kleinFourCoinvIso (k : Type) [CommRing k] :
    (kleinFourComplex k).coinvariantsTensorObj (Rep.trivial k KleinFourProd k) ≅
      kleinFourCoinvComplex k :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (v4CoinvEquiv k n).toModuleIso) <| by
    rintro i n ⟨rfl⟩
    refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext fun a ↦
      Finsupp.lhom_ext' fun j ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_)
    have hR : ((kleinFourCoinvComplex k).d (n + 1) n).hom = v4CoinvDiff k n :=
      congrArg ModuleCat.Hom.hom (kleinFourCoinvComplex_d k n)
    let T := Rep.trivial k KleinFourProd k
    let F (m : ℕ) := Rep.free k KleinFourProd (Fin (m + 1))
    let x0 : F (n + 1) := Finsupp.single j (MonoidAlgebra.single g 1)
    change ((kleinFourCoinvComplex k).d (n + 1) n).hom
        (v4CoinvEquiv k (n + 1) (Rep.coinvariantsTensorMk T (F (n + 1)) a x0)) =
      v4CoinvEquiv k n ((((kleinFourComplex k).coinvariantsTensorObj T).d (n + 1) n).hom
        (Rep.coinvariantsTensorMk T (F (n + 1)) a x0))
    rw [hR]; symm
    have hd : (((kleinFourComplex k).coinvariantsTensorObj T).d (n + 1) n).hom
        (Rep.coinvariantsTensorMk T (F (n + 1)) a x0) =
        Rep.coinvariantsTensorMk T (F n) a ((v4Diff k n).hom x0) := by
      simp [HomologicalComplex.coinvariantsTensorObj, kleinFourComplex, F]
    rw [hd]; dsimp only [x0]; rw [v4Diff_single, map_add, map_add, v4CoinvEquiv_mk, one_mul]
    ext idx
    have hedge (h : KleinFourProd) (m : ℕ) (idx' : Fin (n + 1)) :
        v4CoinvEquiv k n (Rep.coinvariantsTensorMk T (F n) a
          (Finsupp.single idx' (MonoidAlgebra.single g 1 * v4Edge k h m))) =
          Pi.single idx' ((if Even m then (2 : k) else 0) * a) := by
      dsimp only [v4Edge]
      rw [mul_add, MonoidAlgebra.single_mul_single, mul_smul_comm,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_add, map_add, map_add, v4CoinvEquiv_mk, v4CoinvEquiv_mk]
      ext t; by_cases ht : t = idx' <;> by_cases hm : Even m <;> simp [ht, hm]; ring
    dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
    refine congrArg₂ (fun x y : k ↦ x + y) ?_ ?_
    · split_ifs with hi he
      · rw [hedge]; by_cases hEq : idx = ⟨j.1 - 1, by omega⟩
        · have hje : Even j.1 := by simpa [hEq, Nat.sub_add_cancel hi] using he
          rw [show idx.succ = j by ext; simp [hEq]; omega, Pi.single_eq_same, hEq,
            Pi.single_eq_same]; simp [hje]
        · rw [Pi.single_eq_of_ne hEq, Pi.single_eq_of_ne (fun h ↦ hEq (by ext; simp [← h])),
            mul_zero]
      · rw [hedge]; by_cases hEq : idx = ⟨j.1 - 1, by omega⟩
        · rw [hEq, Pi.single_eq_same]
          simp [show ¬ Even j.1 by simpa [hEq, Nat.sub_add_cancel hi] using he]
        · exact Pi.single_eq_of_ne hEq _
      · rw [map_zero, map_zero, Pi.zero_apply,
          Pi.single_eq_of_ne (fun h ↦ hi (by simp [← h])), mul_zero]
      · rw [map_zero, map_zero, Pi.zero_apply]
    · split_ifs with hj he
      · rw [map_smul, map_smul, Pi.smul_apply, hedge]; by_cases hEq : idx = ⟨j.1, hj⟩
        · have hje : Even (n + 1 - j.1) := by simpa [hEq] using he
          rw [show idx.castSucc = j by ext; simp [hEq], Pi.single_eq_same, hEq,
            Pi.single_eq_same]; simp [hje, mul_assoc]
        · rw [Pi.single_eq_of_ne hEq, smul_zero,
            Pi.single_eq_of_ne (fun h ↦ hEq (by ext; simp [← h])), mul_zero]
      · rw [map_smul, map_smul, Pi.smul_apply, hedge]; by_cases hEq : idx = ⟨j.1, hj⟩
        · rw [hEq, Pi.single_eq_same]; simp [show ¬ Even (n + 1 - j.1) by simpa [hEq] using he]
        · rw [Pi.single_eq_of_ne hEq, smul_zero]
      · rw [map_zero, map_zero, Pi.zero_apply,
          Pi.single_eq_of_ne (fun h ↦ hj (by rw [← h]; exact idx.2)), mul_zero]
      · rw [map_zero, map_zero, Pi.zero_apply]

/-- Helper identifying `S.homology ≃ₗ[k] N` from a surjective linear map `φ : ker S.g →ₗ[k] N`
whose kernel equals `range S.moduleCatToCycles`. -/
private def moduleCatHomologyEquivOfSurj {k : Type} [CommRing k]
    {S : ShortComplex (ModuleCat k)} {N : Type} [AddCommGroup N] [Module k N]
    (φ : LinearMap.ker S.g.hom →ₗ[k] N) (hsurj : Function.Surjective φ)
    (hker : LinearMap.ker φ = LinearMap.range S.moduleCatToCycles) : S.homology ≃ₗ[k] N :=
  S.moduleCatHomologyIso.toLinearEquiv.trans ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj))

private theorem moduleCatHomologyEquivOfSurj_apply {k : Type} [CommRing k]
    {S : ShortComplex (ModuleCat k)} {N : Type} [AddCommGroup N] [Module k N]
    (φ : LinearMap.ker S.g.hom →ₗ[k] N) (hsurj : Function.Surjective φ)
    (hker : LinearMap.ker φ = LinearMap.range S.moduleCatToCycles)
    (x : S.homology) (v : LinearMap.ker S.g.hom)
    (hx : S.moduleCatHomologyIso.hom x = Submodule.Quotient.mk v) :
    moduleCatHomologyEquivOfSurj φ hsurj hker x = φ v := by
  change (LinearMap.quotKerEquivOfSurjective φ hsurj)
    ((Submodule.quotEquivOfEq _ _ hker.symm) (S.moduleCatHomologyIso.hom x)) = φ v
  rw [hx]; rfl

private theorem moduleCatHomologyMap_mkQ {k : Type} [CommRing k]
    {S T : ShortComplex (ModuleCat k)} (ψ : S ⟶ T) (v : LinearMap.ker S.g.hom) :
    T.moduleCatHomologyIso.hom
        (ShortComplex.homologyMap ψ (S.moduleCatHomologyIso.inv (Submodule.Quotient.mk v))) =
      Submodule.Quotient.mk ⟨ψ.τ₂.hom v.1, by
        have h := ConcreteCategory.congr_hom ψ.comm₂₃ v.1
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
        rw [LinearMap.mem_ker, h, LinearMap.mem_ker.1 v.2, map_zero]⟩ := by
  let v' : S.moduleCatLeftHomologyData.K := v
  rw [← ShortComplex.moduleCatCyclesIso_inv_π_apply S v']
  have h2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ)
    (S.moduleCatCyclesIso.inv v')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [h2, ShortComplex.π_moduleCatCyclesIso_hom_apply]
  congr 1; apply Subtype.ext
  change (T.moduleCatCyclesIso.hom ≫ T.moduleCatLeftHomologyData.i)
      (ShortComplex.cyclesMap ψ (S.moduleCatCyclesIso.inv v')) = _
  rw [ShortComplex.moduleCatCyclesIso_hom_i]
  have hc := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) (S.moduleCatCyclesIso.inv v')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  exact hc.trans (congrArg ψ.τ₂.hom (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply S v'))

private theorem down_prev_nat (q : ℕ) : (ComplexShape.down ℕ).prev q = q + 1 :=
  (ComplexShape.down ℕ).prev_eq' rfl

private theorem down_next_nat : ∀ q : ℕ, (ComplexShape.down ℕ).next q = q - 1
  | 0 => (ComplexShape.down ℕ).next_eq_self' 0 fun _ hk ↦ by simp at hk
  | _ + 1 => (ComplexShape.down ℕ).next_eq' rfl

/-- Explicit `𝔽₂`-linear isomorphism `H_q(V₄; 𝔽₂) ≃ (Fin (q + 1) → 𝔽₂)` for all `q : ℕ`. -/
def kleinFourProdZModTwoLinearEquiv (q : ℕ) :
    groupHomology (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) q ≃ₗ[ZMod 2]
      (Fin (q + 1) → ZMod 2) := by
  let C := kleinFourCoinvComplex (ZMod 2); let S := C.sc' (q + 1) q (q - 1)
  have hdiff0 (n : ℕ) : v4CoinvDiff (ZMod 2) n = 0 := by
    ext v i; dsimp [v4CoinvDiff]; simp [show (2 : ZMod 2) = 0 from rfl]
  have hg0 : S.g = 0 := by
    rcases q with _ | q
    · exact C.shape 0 0 (by decide)
    · exact (kleinFourCoinvComplex_d (ZMod 2) q).trans (by rw [hdiff0]; rfl)
  have hf0 : S.f = 0 := (kleinFourCoinvComplex_d (ZMod 2) q).trans (by rw [hdiff0]; rfl)
  refine ((groupHomologyIso (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) q
      (kleinFourResolution (ZMod 2)) ≪≫
      HomologicalComplex.homologyMapIso (kleinFourCoinvIso (ZMod 2)) q ≪≫
      C.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q)).toLinearEquiv).trans
    (moduleCatHomologyEquivOfSurj (Submodule.subtype _) (fun v ↦ ⟨⟨v, by rw [hg0]; rfl⟩, rfl⟩) ?_)
  ext ⟨v, hv⟩; refine ⟨fun h ↦ ⟨0, Subtype.ext ((map_zero _).trans (show v = 0 from h).symm)⟩, ?_⟩
  rintro ⟨w, hw⟩; change v = 0; rw [show v = S.f.hom w from (congrArg Subtype.val hw).symm, hf0]
  rfl

/-- For any Klein four-group `V`, `dim_{𝔽₂} H_q(V; 𝔽₂) = q + 1` for every `q : ℕ`. -/
theorem finrank_kleinFour_zmodTwo {V : Type} [Group V] [IsKleinFour V] (q : ℕ) :
    Module.finrank (ZMod 2) (groupHomology (Rep.trivial (ZMod 2) V (ZMod 2)) q) = q + 1 := by
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := V) (G₂ := KleinFourProd)
  exact (((mulEquivHomologyEquiv (k := ZMod 2) e (ZMod 2) q).trans
    (kleinFourProdZModTwoLinearEquiv q)).finrank_eq).trans (by simp)

/-- Coordinate index selecting the `m + 2` free `ℤ/2`-generators in `H_{2m+1}(V₄; ℤ)`. -/
private def v4OddIdx (m : ℕ) (a : Fin (m + 2)) : Fin (2 * m + 2) :=
  if ha : a.1 = m + 1 then ⟨2 * m + 1, by omega⟩ else ⟨2 * a.1, by omega⟩

private def v4IntOddCoord (m : ℕ) :
    LinearMap.ker (((kleinFourCoinvComplex ℤ).sc' (2 * m + 2) (2 * m + 1) (2 * m)).g).hom →ₗ[ℤ]
      (Fin (m + 2) → ZMod 2) where
  toFun v a := ((v.1 : Fin (2 * m + 2) → ℤ) (v4OddIdx m a) : ZMod 2)
  map_add' _ _ := funext fun _ ↦ Int.cast_add _ _
  map_smul' r v := funext fun a ↦ by
    let vf : Fin (2 * m + 2) → ℤ := v.1
    change ((r • vf) (v4OddIdx m a) : ZMod 2) = r • ((vf (v4OddIdx m a) : ℤ) : ZMod 2)
    simp [zsmul_eq_mul]

private theorem v4IntOddCoord_surj (m : ℕ) : Function.Surjective (v4IntOddCoord m) := by
  let S := (kleinFourCoinvComplex ℤ).sc' (2 * m + 2) (2 * m + 1) (2 * m)
  have hSg : S.g.hom = v4CoinvDiff ℤ (2 * m) :=
    congrArg ModuleCat.Hom.hom (kleinFourCoinvComplex_d ℤ (2 * m))
  intro c
  let lift (i : Fin (2 * m + 2)) : ℤ :=
    if i.1 = 0 then (c 0).val
    else if i.1 = 2 * m + 1 then (c ⟨m + 1, by omega⟩).val
    else (c ⟨(i.1 + 1) / 2, by omega⟩).val
  have hlift : lift ∈ LinearMap.ker S.g.hom := by
    change S.g.hom lift = 0; rw [hSg]; funext ⟨i, hi⟩
    change (v4CoinvDiff ℤ (2 * m) lift) ⟨i, hi⟩ = 0
    dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases he : Even i
    · simp [show ¬ Even (i + 1) by rwa [Nat.even_add_one, not_not],
        show ¬ Even (2 * m + 1 - i) by obtain ⟨t, rfl⟩ := he; rw [Nat.even_iff]; omega]
    · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.1 he
      simp only [show Even (i + 1) from ⟨a + 1, by omega⟩,
        show Even (2 * m + 1 - i) from ⟨m - a, by omega⟩, ↓reduceIte,
        show (-1 : ℤ) ^ i = -1 by rw [ha]; simp [pow_succ]]
      have h1 : (⟨i, hi⟩ : Fin (2 * m + 1)).succ = ⟨2 * a + 2, by omega⟩ := by ext; simp; omega
      have h2 : (⟨i, hi⟩ : Fin (2 * m + 1)).castSucc = ⟨2 * a + 1, by omega⟩ := by ext; simp; omega
      have hl : lift ⟨2 * a + 2, by omega⟩ = lift ⟨2 * a + 1, by omega⟩ := by
        simp only [lift, show 2 * a + 2 ≠ 0 by omega, show 2 * a + 1 ≠ 0 by omega,
          show 2 * a + 2 ≠ 2 * m + 1 by omega, show 2 * a + 1 ≠ 2 * m + 1 by omega, ↓reduceIte]
        rw [show (⟨(2 * a + 2 + 1) / 2, by omega⟩ : Fin (m + 2)) =
          ⟨(2 * a + 1 + 1) / 2, by omega⟩ by ext; dsimp; omega]
      rw [h1, h2, hl]; ring
  refine ⟨⟨lift, hlift⟩, funext fun ⟨a, ha⟩ ↦ ?_⟩
  change ((lift (v4OddIdx m ⟨a, ha⟩) : ℤ) : ZMod 2) = c ⟨a, ha⟩
  have hcast (z : ZMod 2) : ((z.val : ℤ) : ZMod 2) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  dsimp only [v4OddIdx, lift]
  by_cases hlast : a = m + 1
  · subst hlast; simp only [↓reduceDIte, show 2 * m + 1 ≠ 0 by omega, ↓reduceIte]; exact hcast _
  · by_cases h0 : a = 0
    · subst h0; simp only [hlast, ↓reduceDIte, mul_zero, ↓reduceIte]; exact hcast (c 0)
    · simp only [hlast, ↓reduceDIte, show 2 * a ≠ 0 by omega, show 2 * a ≠ 2 * m + 1 by omega,
        ↓reduceIte]
      exact (hcast _).trans (congrArg c (by ext; dsimp; omega))

private theorem v4IntOddCoord_ker (m : ℕ) :
    LinearMap.ker (v4IntOddCoord m) =
      LinearMap.range
        (((kleinFourCoinvComplex ℤ).sc' (2 * m + 2) (2 * m + 1) (2 * m)).moduleCatToCycles) := by
  let S := (kleinFourCoinvComplex ℤ).sc' (2 * m + 2) (2 * m + 1) (2 * m)
  have hSg : S.g.hom = v4CoinvDiff ℤ (2 * m) :=
    congrArg ModuleCat.Hom.hom (kleinFourCoinvComplex_d ℤ (2 * m))
  have hSf : S.f.hom = v4CoinvDiff ℤ (2 * m + 1) :=
    congrArg ModuleCat.Hom.hom (kleinFourCoinvComplex_d ℤ (2 * m + 1))
  ext ⟨v, hv⟩
  have hveq (a : Fin m) :
      (v : Fin (2 * m + 2) → ℤ) ⟨2 * a.1 + 2, by omega⟩ =
        (v : Fin (2 * m + 2) → ℤ) ⟨2 * a.1 + 1, by omega⟩ := by
    have h0 : (v4CoinvDiff ℤ (2 * m) v) ⟨2 * a.1 + 1, by omega⟩ = 0 := by
      have hv' : S.g.hom v = 0 := hv; rw [hSg] at hv'; exact congrFun hv' _
    simp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk,
      show Even (2 * a.1 + 1 + 1) from ⟨a.1 + 1, by omega⟩,
      show Even (2 * m + 1 - (2 * a.1 + 1)) from ⟨m - a.1, by omega⟩, ↓reduceIte,
      show (-1 : ℤ) ^ (2 * a.1 + 1) = -1 by simp [pow_succ]] at h0
    change 2 * v ⟨2 * a.1 + 2, by omega⟩ + -1 * 2 * v ⟨2 * a.1 + 1, by omega⟩ = 0 at h0; linarith
  constructor
  · intro hφ
    let w : Fin (2 * m + 3) → ℤ := fun j ↦
      if hj : j.1 = 2 * m + 2 then (v : Fin (2 * m + 2) → ℤ) ⟨2 * m + 1, by omega⟩ / 2
      else if Even j.1 then (v : Fin (2 * m + 2) → ℤ) ⟨j.1, by omega⟩ / 2 else 0
    refine ⟨w, Subtype.ext ?_⟩
    change S.f.hom w = v; rw [hSf]; funext ⟨i, hi⟩
    dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
    have hdiv (a : Fin (m + 2)) :
        2 * ((v : Fin (2 * m + 2) → ℤ) (v4OddIdx m a) / 2) =
          (v : Fin (2 * m + 2) → ℤ) (v4OddIdx m a) :=
      Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun hφ a))
    by_cases hlast : i = 2 * m + 1
    · subst hlast
      simp only [show Even (2 * m + 1 + 1) from ⟨m + 1, by omega⟩,
        show ¬ Even (2 * m + 2 - (2 * m + 1)) by simp, ↓reduceIte, add_zero, w, Fin.val_succ,
        ↓reduceDIte]
      simpa [v4OddIdx] using hdiv ⟨m + 1, by omega⟩
    · by_cases he : Even i
      · obtain ⟨a, rfl⟩ := he
        simp only [show ¬ Even (a + a + 1) by rw [Nat.even_iff]; omega,
          show Even (2 * m + 1 + 1 - (a + a)) from ⟨m + 1 - a, by omega⟩, ↓reduceIte, zero_add,
          show (-1 : ℤ) ^ (a + a) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul, w,
          Fin.val_castSucc, show a + a ≠ 2 * m + 2 by omega, ↓reduceDIte,
          show Even (a + a) from ⟨a, rfl⟩]
        simpa [v4OddIdx, show a ≠ m + 1 by omega, two_mul] using hdiv ⟨a, by omega⟩
      · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.1 he
        simp only [show Even (i + 1) from ⟨a + 1, by omega⟩,
          show ¬ Even (2 * m + 1 + 1 - i) by rw [Nat.even_iff]; omega, ↓reduceIte, add_zero, w,
          Fin.val_succ, show i + 1 ≠ 2 * m + 2 by omega, ↓reduceDIte]
        have h0 := hdiv ⟨a + 1, by omega⟩
        rw [show v4OddIdx m ⟨a + 1, by omega⟩ = ⟨i + 1, by omega⟩ by
          dsimp only [v4OddIdx]; rw [dite_eq_right (show a + 1 ≠ m + 1 by omega)]
          ext; dsimp; omega] at h0
        rw [h0, show (⟨i + 1, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * a + 2, by omega⟩ by
          ext; dsimp; omega,
          show (⟨i, hi⟩ : Fin (2 * m + 2)) = ⟨2 * a + 1, by omega⟩ by ext; dsimp; omega,
          hveq ⟨a, by omega⟩]
  · rintro ⟨w, hw⟩
    have hvw : (v : Fin (2 * m + 2) → ℤ) = v4CoinvDiff ℤ (2 * m + 1) w := by
      have h1 : S.f.hom w = v := congrArg Subtype.val hw; rwa [hSf, eq_comm] at h1
    ext a; change (((v : Fin (2 * m + 2) → ℤ) (v4OddIdx m a) : ℤ) : ZMod 2) = 0
    rw [hvw]; dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : (2 : ZMod 2) = 0 := rfl; split_ifs <;> simp [h2]

/-- Odd-degree integral homology of `V₄`: `H_{2m+1}(V₄; ℤ) ≃ (Fin (m + 2) → ℤ/2)`. -/
def kleinFourProdIntLinearEquivOdd (m : ℕ) :
    groupHomology (Rep.trivial ℤ KleinFourProd ℤ) (2 * m + 1) ≃ₗ[ℤ] (Fin (m + 2) → ZMod 2) :=
  ((groupHomologyIso (Rep.trivial ℤ KleinFourProd ℤ) (2 * m + 1) (kleinFourResolution ℤ) ≪≫
      HomologicalComplex.homologyMapIso (kleinFourCoinvIso ℤ) (2 * m + 1) ≪≫
      (kleinFourCoinvComplex ℤ).homologyIsoSc' (2 * m + 2) (2 * m + 1) (2 * m) (down_prev_nat _)
        (down_next_nat _)).toLinearEquiv).trans
    (moduleCatHomologyEquivOfSurj (v4IntOddCoord m) (v4IntOddCoord_surj m) (v4IntOddCoord_ker m))

/-- Positive even-degree integral homology of `V₄`: `H_{2(m+1)}(V₄; ℤ) ≃ (Fin (m + 1) → ℤ/2)`. -/
def kleinFourProdIntLinearEquivEven (m : ℕ) :
    groupHomology (Rep.trivial ℤ KleinFourProd ℤ) (2 * m + 2) ≃ₗ[ℤ] (Fin (m + 1) → ZMod 2) := by
  let C := kleinFourCoinvComplex ℤ
  let e1 := (groupHomologyIso (Rep.trivial ℤ KleinFourProd ℤ) (2 * m + 2) (kleinFourResolution ℤ)
    ≪≫ HomologicalComplex.homologyMapIso (kleinFourCoinvIso ℤ) (2 * m + 2) ≪≫
    C.homologyIsoSc' (2 * m + 3) (2 * m + 2) (2 * m + 1) (down_prev_nat _)
      (down_next_nat _)).toLinearEquiv
  let S := C.sc' (2 * m + 3) (2 * m + 2) (2 * m + 1)
  have hSg : S.g.hom = v4CoinvDiff ℤ (2 * m + 1) :=
    congrArg ModuleCat.Hom.hom (kleinFourCoinvComplex_d ℤ (2 * m + 1))
  have hSf : S.f.hom = v4CoinvDiff ℤ (2 * m + 2) :=
    congrArg ModuleCat.Hom.hom (kleinFourCoinvComplex_d ℤ (2 * m + 2))
  have hkerS (w : Fin (2 * m + 3) → ℤ) :
      w ∈ LinearMap.ker S.g.hom ↔ ∀ a : Fin (m + 2), w ⟨2 * a.1, by omega⟩ = 0 := by
    change S.g.hom w = 0 ↔ _; rw [hSg]
    constructor
    · intro hw ⟨a, ha⟩
      by_cases hlast : a = m + 1
      · subst hlast
        have h0 : (v4CoinvDiff ℤ (2 * m + 1) w) ⟨2 * m + 1, by omega⟩ = 0 := congrFun hw _
        simp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk,
          show Even (2 * m + 1 + 1) from ⟨m + 1, by omega⟩,
          show ¬ Even (2 * m + 1 + 1 - (2 * m + 1)) by simp, ↓reduceIte, add_zero] at h0
        rw [show (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)).succ = ⟨2 * (m + 1), by omega⟩ by
          ext; simp; omega] at h0; linarith
      · have h0 : (v4CoinvDiff ℤ (2 * m + 1) w) ⟨2 * a, by omega⟩ = 0 := congrFun hw _
        simp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk,
          show ¬ Even (2 * a + 1) by rw [Nat.even_iff]; omega,
          show Even (2 * m + 1 + 1 - 2 * a) from ⟨m + 1 - a, by omega⟩, ↓reduceIte, zero_add,
          show (-1 : ℤ) ^ (2 * a) = 1 by rw [pow_mul]; norm_num, one_mul] at h0
        change 2 * w ⟨2 * a, by omega⟩ = 0 at h0; linarith
    · intro h; funext ⟨i, hi⟩
      change (v4CoinvDiff ℤ (2 * m + 1) w) ⟨i, hi⟩ = 0
      dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases he : Even i
      · obtain ⟨a, rfl⟩ := he
        simp [show ¬ Even (a + a + 1) by rw [Nat.even_iff]; omega,
          show (⟨a + a, hi⟩ : Fin (2 * m + 2)).castSucc = ⟨2 * a, by omega⟩ by ext; dsimp; omega,
          h ⟨a, by omega⟩]
      · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.1 he
        simp [show ¬ Even (2 * m + 1 + 1 - i) by rw [Nat.even_iff]; omega,
          show (⟨i, hi⟩ : Fin (2 * m + 2)).succ = ⟨2 * (a + 1), by omega⟩ by ext; dsimp; omega,
          h ⟨a + 1, by omega⟩]
  let φ : LinearMap.ker S.g.hom →ₗ[ℤ] (Fin (m + 1) → ZMod 2) :=
    { toFun := fun w a ↦ ((w.1 : Fin (2 * m + 3) → ℤ) ⟨2 * a.1 + 1, by omega⟩ : ZMod 2)
      map_add' := fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _
      map_smul' := fun r w ↦ funext fun a ↦ by
        let wf : Fin (2 * m + 3) → ℤ := w.1
        change ((r • wf) ⟨2 * a.1 + 1, by omega⟩ : ZMod 2) =
          r • ((wf ⟨2 * a.1 + 1, by omega⟩ : ℤ) : ZMod 2)
        simp [zsmul_eq_mul] }
  refine e1.trans (moduleCatHomologyEquivOfSurj φ ?_ ?_)
  · intro c
    let lift (j : Fin (2 * m + 3)) : ℤ :=
      if hj : Even j.1 then 0 else (c ⟨j.1 / 2, by by_contra hge; exact hj ⟨m + 1, by omega⟩⟩).val
    refine ⟨⟨lift, (hkerS lift).2 fun a ↦ by simp [lift]⟩, ?_⟩
    ext a; change ((lift ⟨2 * a.1 + 1, by omega⟩ : ℤ) : ZMod 2) = c a
    simp only [lift, show ¬ Even (2 * a.1 + 1) by rw [Nat.even_iff]; omega, ↓reduceDIte]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact congrArg c (by ext; dsimp; omega)
  · ext ⟨w, hw⟩; have hwev := (hkerS w).1 hw; constructor
    · intro hφ
      let u : Fin (2 * m + 4) → ℤ := fun j ↦
        if 0 < j.1 ∧ Even j.1 then (w : Fin (2 * m + 3) → ℤ) ⟨j.1 - 1, by omega⟩ / 2 else 0
      refine ⟨u, Subtype.ext ?_⟩
      change S.f.hom u = w; rw [hSf]; funext ⟨i, hi⟩
      dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases he : Even i
      · obtain ⟨a, rfl⟩ := he
        simp only [show ¬ Even (a + a + 1) by rw [Nat.even_iff]; omega,
          show ¬ Even (2 * m + 2 + 1 - (a + a)) by rw [Nat.even_iff]; omega, ↓reduceIte, add_zero]
        rw [show (⟨a + a, hi⟩ : Fin (2 * m + 3)) = ⟨2 * a, by omega⟩ by ext; dsimp; omega]
        exact (hwev ⟨a, by omega⟩).symm
      · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.1 he
        simp only [show Even (i + 1) from ⟨a + 1, by omega⟩,
          show Even (2 * m + 2 + 1 - i) from ⟨m + 1 - a, by omega⟩, ↓reduceIte,
          show (-1 : ℤ) ^ i = -1 by rw [ha]; simp [pow_succ], u, Fin.val_succ, Fin.val_castSucc,
          show 0 < i + 1 by omega, he, and_false, mul_zero, add_zero, Nat.add_sub_cancel]
        exact Int.mul_ediv_cancel' (by
          rw [show (⟨i, hi⟩ : Fin (2 * m + 3)) = ⟨2 * a + 1, by omega⟩ by ext; dsimp; omega]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun hφ ⟨a, by omega⟩))
    · rintro ⟨u, hu⟩
      have hwu : (w : Fin (2 * m + 3) → ℤ) = v4CoinvDiff ℤ (2 * m + 2) u := by
        have h1 : S.f.hom u = w := congrArg Subtype.val hu; rwa [hSf, eq_comm] at h1
      ext a; change (((w : Fin (2 * m + 3) → ℤ) ⟨2 * a.1 + 1, by omega⟩ : ℤ) : ZMod 2) = 0
      rw [hwu]; dsimp only [v4CoinvDiff, LinearMap.coe_mk, AddHom.coe_mk]
      have h2 : (2 : ZMod 2) = 0 := rfl; split_ifs <;> simp [h2]

/-- Positive-degree integral homology of any Klein four-group is 2-torsion. -/
theorem two_smul_kleinFour_int {V : Type} [Group V] [IsKleinFour V]
    (q : ℕ) (hq : 0 < q) (x : groupHomology (Rep.trivial ℤ V ℤ) q) :
    (2 : ℤ) • x = 0 := by
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := V) (G₂ := KleinFourProd)
  have h2 : (2 : ZMod 2) = 0 := rfl
  apply (mulEquivHomologyEquiv (k := ℤ) e ℤ q).injective; rw [map_zsmul, map_zero]
  rcases Nat.even_or_odd q with ⟨_ | m, hm⟩ | ⟨m, hm⟩
  · omega
  · obtain rfl : q = 2 * m + 2 := by omega
    apply (kleinFourProdIntLinearEquivEven m).injective; rw [map_zsmul, map_zero]; ext a; simp [h2]
  · obtain rfl : q = 2 * m + 1 := by omega
    apply (kleinFourProdIntLinearEquivOdd m).injective; rw [map_zsmul, map_zero]; ext a; simp [h2]

private theorem cyclicTwo_cases (x : CyclicTwo) : x = 1 ∨ x = v4c := by
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rcases zmod2_cases (Multiplicative.toAdd x) with h | h
  · exact Or.inl (hx.trans (h ▸ rfl))
  · exact Or.inr (hx.trans (h ▸ rfl))

private def mulEquivCyclicTwoOfCardTwo {C : Type} [Group C] (hC : Nat.card C = 2) :
    CyclicTwo ≃* C := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega); have : Fintype C := Fintype.ofFinite C
  have hCcard : Fintype.card C = 2 := by simpa [Nat.card_eq_fintype_card] using hC
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  let c : C := Classical.choose (exists_ne (1 : C))
  have hc : c ≠ 1 := Classical.choose_spec (exists_ne (1 : C))
  have hc_univ : ({c, (1 : C)} : Finset C) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hc, hCcard])
  have hc_mul : c * c = 1 := by
    rcases Finset.mem_insert.1 (hc_univ.symm ▸ Finset.mem_univ (c * c)) with h | h
    · exact absurd (mul_left_cancel (h.trans (mul_one c).symm)) hc
    · exact Finset.mem_singleton.1 h
  exact {
    toFun := fun x ↦ if x = 1 then 1 else c
    invFun := fun x ↦ if x = 1 then 1 else v4c
    left_inv := fun x ↦ by rcases cyclicTwo_cases x with rfl | rfl <;> simp [hc, v4c]
    right_inv := fun x ↦ by
      have hx : x ∈ ({c, (1 : C)} : Finset C) := hc_univ.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hc, v4c]
    map_mul' := fun x y ↦ by
      rcases cyclicTwo_cases x with rfl | rfl <;> rcases cyclicTwo_cases y with rfl | rfl <;>
        simp [hc_mul, show v4c * v4c = 1 by decide] }

/-- **Lemma `\ref{inducedMaps}` item 3 (Schwermer/Vogtmann):** any injective homomorphism from an
order-2 group into a Klein four-group induces an injection on group homology with arbitrary trivial
coefficients in every degree. -/
theorem map_injective_of_card_two_kleinFour {k : Type} [CommRing k]
    {C V : Type} [Group C] [Group V] [IsKleinFour V]
    (hC : Nat.card C = 2) (i : C →* V) (hi : Function.Injective i)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    Function.Injective (groupHomology.map i
      (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
        Rep.trivial k C A ⟶ Rep.res i (Rep.trivial k V A)) q) := by
  classical
  let eC := mulEquivCyclicTwoOfCardTwo hC
  obtain ⟨eV⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := V) (G₂ := KleinFourProd)
  let j : CyclicTwo →* KleinFourProd := eV.toMonoidHom.comp (i.comp eC.toMonoidHom)
  have hj1 : j v4c ≠ 1 := fun h ↦ absurd (eC.injective
    ((hi ((eV.injective (h.trans (map_one eV).symm)).trans (map_one i).symm)).trans
      (map_one eC).symm)) (by decide)
  let proj : KleinFourProd →* CyclicTwo :=
    if (Multiplicative.toAdd (j v4c)).1 = 1 then
      (AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative
    else (AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative
  refine map_injective_of_retraction (k := k) i (eC.toMonoidHom.comp (proj.comp eV.toMonoidHom))
    ?_ A q
  ext g
  have h1 : proj (j v4c) = v4c := by
    have hj_eq : j v4c = Multiplicative.ofAdd (Multiplicative.toAdd (j v4c)) := rfl
    rcases hp : Multiplicative.toAdd (j v4c) with ⟨a, b⟩
    have hne : (a, b) ≠ (0, 0) := fun h ↦ hj1 (hj_eq.trans (hp ▸ congrArg Multiplicative.ofAdd h))
    dsimp only [proj]; rw [hj_eq, hp]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      first | rfl | exact absurd rfl hne
  rcases cyclicTwo_cases (eC.symm g) with h | h
  · simp [show g = 1 by simpa using congrArg eC h]
  · rw [show g = eC v4c by simpa using congrArg eC h]; change eC (proj (j v4c)) = eC v4c; rw [h1]

private theorem v4c_gen : ∀ x : CyclicTwo, x ∈ Subgroup.zpowers v4c := fun x ↦ by
  rcases cyclicTwo_cases x with rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

/-- Indexed family of the three canonical order-2 inclusions `C₂ →* V₄`. -/
private abbrev v4Incl (r : Fin 3) : CyclicTwo →* KleinFourProd :=
  match r with | 0 => kleinFourIncl₁ | 1 => kleinFourIncl₂ | 2 => kleinFourIncl₃

/-- Differential of the periodic resolution of `C₂` on `1 ∈ k[C₂]`. -/
private theorem cyclicTwoRes_d_one (k : Type) [CommRing k] (n : ℕ) :
    ((Rep.FiniteCyclicGroup.resolution k v4c v4c_gen).complex.d (n + 1) n).hom
        (MonoidAlgebra.single (1 : CyclicTwo) (1 : k) : Rep.leftRegular k CyclicTwo) =
      (MonoidAlgebra.single v4c (1 : k) +
        (if Even (n + 1) then (1 : k) else -1) • MonoidAlgebra.single 1 (1 : k) :
          Rep.leftRegular k CyclicTwo) := by
  let P := Rep.FiniteCyclicGroup.resolution k v4c v4c_gen
  by_cases he : Even (n + 1)
  · have hd : P.complex.d (n + 1) n = (Rep.leftRegular k CyclicTwo).norm.asHom := by
      change ((Rep.FiniteCyclicGroup.chainComplexFunctor k v4c).obj _).d (n + 1) n = _
      simp only [Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, ite_true, he]; rfl
    change (P.complex.d (n + 1) n).hom (MonoidAlgebra.single 1 1) = _
    rw [hd]; simp only [he, ↓reduceIte, one_smul]
    change (∑ x : CyclicTwo,
        (Representation.ofMulAction k CyclicTwo CyclicTwo) x (MonoidAlgebra.single 1 1)) = _
    rw [show (Finset.univ : Finset CyclicTwo) = {1, v4c} by decide, Finset.sum_pair (by decide)]
    simp only [Representation.ofMulAction_single]; exact add_comm _ _
  · have hd : P.complex.d (n + 1) n =
        Rep.applyAsHom (Rep.leftRegular k CyclicTwo) v4c - 𝟙 (Rep.leftRegular k CyclicTwo) := by
      change ((Rep.FiniteCyclicGroup.chainComplexFunctor k v4c).obj _).d (n + 1) n = _
      simp only [Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, ite_true, he, ite_false]; rfl
    change (P.complex.d (n + 1) n).hom (MonoidAlgebra.single 1 1) = _
    rw [hd]; simp only [he, ↓reduceIte]
    change (Representation.ofMulAction k CyclicTwo CyclicTwo v4c) (MonoidAlgebra.single 1 1) -
        MonoidAlgebra.single 1 1 = _
    simp [Representation.ofMulAction_single, sub_eq_add_neg]

private def v4InclGen (k : Type) [CommRing k] (r : Fin 3) (n : ℕ) :
    Rep.free k KleinFourProd (Fin (n + 1)) :=
  match r with
  | 0 => Finsupp.single ⟨n, by omega⟩ (MonoidAlgebra.single 1 1)
  | 1 => Finsupp.single ⟨0, by omega⟩ (MonoidAlgebra.single 1 1)
  | 2 => ∑ i : Fin (n + 1),
      Finsupp.single i (MonoidAlgebra.single (if Even i.1 then (1 : KleinFourProd) else v4g₂) 1)

/-- Chain map `P_{C₂} ⟶ Res(v4Incl r)(Q)` for `r = 0, 1, 2` (diagonal approximation for `r = 2`). -/
private def v4InclChainMap (k : Type) [CommRing k] (r : Fin 3) :
    (Rep.FiniteCyclicGroup.resolution k v4c v4c_gen).complex ⟶
      ((Rep.resFunctor (v4Incl r)).mapHomologicalComplex _).obj (kleinFourComplex k) where
  f n := (Rep.leftRegularHomEquiv _).symm (v4InclGen k r n)
  comm' := by
    rintro m n ⟨rfl⟩
    let P := Rep.FiniteCyclicGroup.resolution k v4c v4c_gen
    refine (Rep.leftRegularHomEquiv _).injective ?_
    let fn : Rep.leftRegular k CyclicTwo ⟶
        Rep.res (v4Incl r) (Rep.free k KleinFourProd (Fin (n + 1))) :=
      (Rep.leftRegularHomEquiv _).symm (v4InclGen k r n)
    let fn1 : Rep.leftRegular k CyclicTwo ⟶
        Rep.res (v4Incl r) (Rep.free k KleinFourProd (Fin (n + 2))) :=
      (Rep.leftRegularHomEquiv _).symm (v4InclGen k r (n + 1))
    have hL_apply : fn.hom ((P.complex.d (n + 1) n).hom
        (MonoidAlgebra.single 1 1 : Rep.leftRegular k CyclicTwo)) =
        ((Rep.free k KleinFourProd (Fin (n + 1))).ρ (v4Incl r v4c)
          (fn.hom (MonoidAlgebra.single 1 1))) +
          (if Even (n + 1) then (1 : k) else -1) • (fn.hom (MonoidAlgebra.single 1 1)) := by
      rw [cyclicTwoRes_d_one k n, map_add, map_smul,
        show (MonoidAlgebra.single v4c (1 : k) : Rep.leftRegular k CyclicTwo) =
          (Rep.leftRegular k CyclicTwo).ρ v4c (MonoidAlgebra.single 1 1) by
          simp [Rep.leftRegular, Representation.ofMulAction_single]]
      exact congrArg (· + _) (LinearMap.congr_fun (fn.hom.isIntertwining' v4c) _)
    have hfn_one : fn.hom (MonoidAlgebra.single 1 1) = v4InclGen k r n := by
      dsimp only [fn]; rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
    have hfn1_one : fn1.hom (MonoidAlgebra.single 1 1) = v4InclGen k r (n + 1) := by
      dsimp only [fn1]; rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
    change (((kleinFourComplex k).d (n + 1) n).hom) (fn1.hom (MonoidAlgebra.single 1 1)) =
      fn.hom ((P.complex.d (n + 1) n).hom (MonoidAlgebra.single 1 1 : Rep.leftRegular k CyclicTwo))
    rw [kleinFourComplex_d k n, hL_apply, hfn_one, hfn1_one]
    rcases r with ⟨rv, hrv⟩; interval_cases rv
    · change (v4Diff k n).hom (Finsupp.single ⟨n + 1, by omega⟩ (MonoidAlgebra.single 1 1)) =
        (Rep.free k KleinFourProd (Fin (n + 1))).ρ v4g₁ (Finsupp.single ⟨n, by omega⟩ _) +
        (if Even (n + 1) then (1 : k) else -1) • Finsupp.single ⟨n, by omega⟩ _
      rw [v4Diff_single, v4Free_ρ_single]
      simp only [v4Edge, Finsupp.single_add, mul_add, mul_smul_comm, ← Finsupp.smul_single, one_mul,
        Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, lt_self_iff_false, add_zero,
        MonoidAlgebra.single_mul_single, mul_one]
    · change (v4Diff k n).hom (Finsupp.single ⟨0, by omega⟩ (MonoidAlgebra.single 1 1)) =
        (Rep.free k KleinFourProd (Fin (n + 1))).ρ v4g₂ (Finsupp.single ⟨0, by omega⟩ _) +
        (if Even (n + 1) then (1 : k) else -1) • Finsupp.single ⟨0, by omega⟩ _
      rw [v4Diff_single, v4Free_ρ_single]
      simp only [v4Edge, Finsupp.single_add, mul_add, mul_smul_comm, ← Finsupp.smul_single, one_mul,
        lt_self_iff_false, ↓reduceDIte, zero_add, Nat.zero_lt_succ, pow_zero, one_smul,
        Nat.sub_zero, MonoidAlgebra.single_mul_single, mul_one]
    · change (v4Diff k n).hom (∑ i : Fin (n + 2), Finsupp.single i
          (MonoidAlgebra.single (if Even i.1 then (1 : KleinFourProd) else v4g₂) 1)) =
        (Rep.free k KleinFourProd (Fin (n + 1))).ρ v4g₃ (∑ i : Fin (n + 1), Finsupp.single i
          (MonoidAlgebra.single (if Even i.1 then (1 : KleinFourProd) else v4g₂) 1)) +
        (if Even (n + 1) then (1 : k) else -1) • ∑ i : Fin (n + 1), Finsupp.single i
          (MonoidAlgebra.single (if Even i.1 then (1 : KleinFourProd) else v4g₂) 1)
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finsupp.ext fun idx ↦ ?_
      have hsum {ι : Type} (s : Finset ι) (f : ι → Fin (n + 1) →₀ MonoidAlgebra k KleinFourProd) :
          (∑ x ∈ s, f x) idx = ∑ x ∈ s, f x idx := map_sum (Finsupp.applyAddHom idx) f s
      rw [Finsupp.add_apply, hsum, hsum, hsum,
        Finset.sum_congr rfl (fun x _ ↦ congrArg (fun f ↦ f idx) (v4Diff_single k n x _)),
        Finset.sum_congr rfl (fun x _ ↦ congrArg (fun f ↦ f idx) (v4Free_ρ_single k v4g₃ x _))]
      have hLHS : (∑ i : Fin (n + 2),
          (((if hi : 0 < i.1 then Finsupp.single (⟨i.1 - 1, by omega⟩ : Fin (n + 1))
                (MonoidAlgebra.single (if Even i.1 then 1 else v4g₂) 1 * v4Edge k v4g₁ i.1)
            else 0) +
           (if hj : i.1 < n + 1 then (-1 : k) ^ i.1 • Finsupp.single (⟨i.1, hj⟩ : Fin (n + 1))
                (MonoidAlgebra.single (if Even i.1 then 1 else v4g₂) 1 *
                  v4Edge k v4g₂ (n + 1 - i.1)) else 0)) :
            Fin (n + 1) →₀ MonoidAlgebra k KleinFourProd) idx) =
          MonoidAlgebra.single (if Even (idx.1 + 1) then 1 else v4g₂) 1 *
            v4Edge k v4g₁ (idx.1 + 1) +
          (-1 : k) ^ idx.1 • (MonoidAlgebra.single (if Even idx.1 then 1 else v4g₂) 1 *
            v4Edge k v4g₂ (n + 1 - idx.1)) := by
        simp only [Finsupp.add_apply]; rw [Finset.sum_add_distrib]; congr 1
        · rw [Finset.sum_eq_single idx.succ]
          · simp
          · intro b _ hb; by_cases hpos : 0 < b.1
            · rw [dite_eq_left hpos]
              exact Finsupp.single_eq_of_ne fun h ↦ hb (Fin.ext (by
                have hv := congrArg Fin.val h; simp at hv ⊢; omega))
            · rw [dite_eq_right hpos]; rfl
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single idx.castSucc]
          · simp [idx.2]
          · intro b _ hb; by_cases hlt : b.1 < n + 1
            · rw [dite_eq_left hlt, Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h ↦
                hb (Fin.ext (by have hv := congrArg Fin.val h; exact hv.symm))), smul_zero]
            · rw [dite_eq_right hlt]; rfl
          · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hRHS : (∑ i : Fin (n + 1), (Finsupp.single i (MonoidAlgebra.single v4g₃ (1 : k) *
            MonoidAlgebra.single (if Even i.1 then 1 else v4g₂) 1)) idx) +
          (∑ i : Fin (n + 1), ((if Even (n + 1) then (1 : k) else -1) • Finsupp.single i
            (MonoidAlgebra.single (if Even i.1 then 1 else v4g₂) (1 : k))) idx) =
          MonoidAlgebra.single v4g₃ (1 : k) *
            MonoidAlgebra.single (if Even idx.1 then 1 else v4g₂) 1 +
          (if Even (n + 1) then (1 : k) else -1) •
            MonoidAlgebra.single (if Even idx.1 then 1 else v4g₂) 1 := by
        congr 1
        · simp [Finsupp.single_apply]
        · by_cases hn : Even (n + 1) <;> simp [hn, Finsupp.single_apply]
      rw [hRHS, hLHS]
      have hadd1 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) := by decide
      have hadd3 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) := by decide
      have hadd4 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) := by decide
      have hone0 : (1 : KleinFourProd) = Multiplicative.ofAdd (0, 0) := rfl
      by_cases he : Even idx.1 <;> by_cases hn : Even (n + 1)
      · simp [he, show ¬ Even (idx.1 + 1) by rwa [Nat.even_add_one, not_not], hn,
          show Even (n + 1 - idx.1) by rw [Nat.even_iff] at he hn ⊢; omega, he.neg_one_pow,
          v4Edge, mul_add, MonoidAlgebra.single_mul_single, v4g₁, v4g₂, v4g₃, ← ofAdd_add, hadd1]
      · simp [he, show ¬ Even (idx.1 + 1) by rwa [Nat.even_add_one, not_not], hn,
          show ¬ Even (n + 1 - idx.1) by rw [Nat.even_iff] at he hn ⊢; omega, he.neg_one_pow,
          v4Edge, mul_add, MonoidAlgebra.single_mul_single, v4g₁, v4g₂, v4g₃, ← ofAdd_add, hadd1]
      · simp [he, show Even (idx.1 + 1) by rwa [Nat.even_add_one], hn,
          show ¬ Even (n + 1 - idx.1) by rw [Nat.even_iff] at he hn ⊢; omega,
          (Nat.not_even_iff_odd.1 he).neg_one_pow, v4Edge, mul_add, MonoidAlgebra.single_mul_single,
          v4g₁, v4g₂, v4g₃, ← ofAdd_add, hadd3, hadd4, hone0]
      · simp [he, show Even (idx.1 + 1) by rwa [Nat.even_add_one], hn,
          show Even (n + 1 - idx.1) by rw [Nat.even_iff] at he hn ⊢; omega,
          (Nat.not_even_iff_odd.1 he).neg_one_pow, v4Edge, mul_add, MonoidAlgebra.single_mul_single,
          v4g₁, v4g₂, v4g₃, ← ofAdd_add, hadd3, hadd4, hone0]

private theorem v4InclChainMap_aug (k : Type) [CommRing k] (r : Fin 3) :
    (v4InclChainMap k r).f 0 ≫ ((Rep.resFunctor (v4Incl r)).map ((kleinFourResolution k).π.f 0)) =
      (Rep.FiniteCyclicGroup.resolution k v4c v4c_gen).π.f 0 ≫
        v4TrivialHom (k := k) (v4Incl r) k := by
  refine (Rep.leftRegularHomEquiv _).injective ?_
  have hR : (Rep.leftRegularHomEquiv _) ((Rep.FiniteCyclicGroup.resolution k v4c v4c_gen).π.f 0 ≫
      v4TrivialHom (k := k) (v4Incl r) k) = (1 : k) := by
    change ((Rep.trivial k CyclicTwo k).leftRegularHom (1 : k)).hom (MonoidAlgebra.single 1 1) = 1
    simp
  have h1 : (((v4InclChainMap k r).f 0).hom
      (MonoidAlgebra.single 1 1 : Rep.leftRegular k CyclicTwo)) = v4InclGen k r 0 := by
    change ((Rep.leftRegularHomEquiv
        (Rep.res (v4Incl r) (Rep.free k KleinFourProd (Fin 1)))).symm (v4InclGen k r 0)).hom
      (MonoidAlgebra.single 1 1) = _
    rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
  refine (congrArg (v4Aug k).hom h1).trans (Eq.trans ?_ hR.symm)
  rcases r with ⟨rv, hrv⟩; interval_cases rv
  · exact v4Aug_single k 1 1
  · exact v4Aug_single k 1 1
  · dsimp only [v4InclGen]; rw [Fin.sum_univ_one]; exact v4Aug_single k 1 1

private theorem v4CoinvEquiv_inclGen (k : Type) [CommRing k] (r : Fin 3) (q : ℕ) :
    v4CoinvEquiv k q (Rep.coinvariantsTensorMk (Rep.trivial k KleinFourProd k)
        (Rep.free k KleinFourProd (Fin (q + 1))) 1 (v4InclGen k r q)) =
      match r with
      | 0 => Pi.single ⟨q, by omega⟩ (1 : k)
      | 1 => Pi.single ⟨0, by omega⟩ (1 : k)
      | 2 => fun _ ↦ (1 : k) := by
  rcases r with ⟨rv, hrv⟩; interval_cases rv
  · dsimp only [v4InclGen]; rw [v4CoinvEquiv_mk, mul_one]
  · dsimp only [v4InclGen]; rw [v4CoinvEquiv_mk, mul_one]
  · dsimp only [v4InclGen]; rw [map_sum, map_sum]; ext i; simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [v4CoinvEquiv_mk, mul_one, Pi.single_eq_same]
    · intro b _ hb; rw [v4CoinvEquiv_mk, mul_one, Pi.single_eq_of_ne hb.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Explicit formula for `(v4Incl r)_*` on the coinvariant homology quotient of
`kleinFourCoinvComplex k` (using `sc' (q + 1) q (q - 1)`) in odd degree `q`. -/
private theorem v4Incl_coinv_class (k : Type) [CommRing k] (r : Fin 3) (q : ℕ) (hq : Odd q) :
    let v : Fin (q + 1) → k := match r with
      | 0 => Pi.single ⟨q, by omega⟩ (1 : k)
      | 1 => Pi.single ⟨0, by omega⟩ (1 : k)
      | 2 => fun _ ↦ (1 : k)
    let C := kleinFourCoinvComplex k
    let S := C.sc' (q + 1) q (q - 1)
    ∃ (x₀ : groupHomology (Rep.trivial k CyclicTwo k) q) (hv : v ∈ LinearMap.ker S.g.hom),
      S.moduleCatHomologyIso.hom
          ((C.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q)).hom
            ((HomologicalComplex.homologyMapIso (kleinFourCoinvIso k) q).hom
              ((groupHomologyIso (Rep.trivial k KleinFourProd k) q (kleinFourResolution k)).hom
                (groupHomology.map (v4Incl r) (v4TrivialHom (k := k) (v4Incl r) k) q x₀)))) =
        Submodule.Quotient.mk ⟨v, hv⟩ := by
  intro v C S
  let P := Rep.FiniteCyclicGroup.resolution k v4c v4c_gen
  let PC := P.complex.coinvariantsTensorObj (Rep.trivial k CyclicTwo k)
  let SP := PC.sc' (q + 1) q (q - 1)
  let α := v4InclChainMap k r
  let ψ0 := (v4Incl r).coinvariantsTensorChainMap (v4TrivialHom (k := k) (v4Incl r) k) α
  let ψ : PC ⟶ C := ψ0 ≫ (kleinFourCoinvIso k).hom
  let c0 : PC.X q := Rep.coinvariantsTensorMk (Rep.trivial k CyclicTwo k) (P.complex.X q) 1
    (MonoidAlgebra.single 1 1 : P.complex.X q)
  have hc0 : c0 ∈ LinearMap.ker SP.g.hom := by
    rcases q with _ | q
    · exact absurd hq (by decide)
    · change Rep.coinvariantsTensorMk (Rep.trivial k CyclicTwo k) (Rep.leftRegular k CyclicTwo) 1
          ((P.complex.d (q + 1) q).hom
            (MonoidAlgebra.single 1 1 : Rep.leftRegular k CyclicTwo)) = 0
      have hmk : Rep.coinvariantsTensorMk (Rep.trivial k CyclicTwo k)
          (Rep.leftRegular k CyclicTwo) 1 (MonoidAlgebra.single v4c 1) =
          Rep.coinvariantsTensorMk (Rep.trivial k CyclicTwo k) (Rep.leftRegular k CyclicTwo) 1
            (MonoidAlgebra.single 1 1) := by
        rw [Rep.coinvariantsTensorMk_apply, Rep.coinvariantsTensorMk_apply,
          show (1 : k) ⊗ₜ[k] MonoidAlgebra.single v4c 1 =
            (Rep.trivial k CyclicTwo k ⊗ Rep.leftRegular k CyclicTwo).ρ v4c
              (1 ⊗ₜ[k] MonoidAlgebra.single 1 1) by
            simp [Rep.leftRegular, Representation.ofMulAction_single]]
        exact Representation.Coinvariants.mk_self_apply _ v4c _
      rw [cyclicTwoRes_d_one k q, map_add, map_smul, hmk]; simp [Nat.not_even_iff_odd.2 hq]
  have hψ : (ψ.f q).hom c0 = v := by
    have h1 : (ψ.f q).hom c0 = v4CoinvEquiv k q (Rep.coinvariantsTensorMk
        (Rep.trivial k KleinFourProd k) ((kleinFourComplex k).X q) 1
        ((α.f q).hom (MonoidAlgebra.single 1 1 : P.complex.X q))) :=
      congrArg (v4CoinvEquiv k q) (MonoidHom.coinvariantsTensorChainMap_f_mk (v4Incl r)
        (v4TrivialHom (k := k) (v4Incl r) k) α q 1 (MonoidAlgebra.single 1 1 : P.complex.X q))
    have hmap : (α.f q).hom (MonoidAlgebra.single 1 1 : P.complex.X q) = v4InclGen k r q := by
      change ((Rep.leftRegularHomEquiv
          (Rep.res (v4Incl r) (Rep.free k KleinFourProd (Fin (q + 1))))).symm
        (v4InclGen k r q)).hom (MonoidAlgebra.single 1 1) = _
      rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
    rw [h1, hmap]; exact v4CoinvEquiv_inclGen k r q
  let ψsc : SP ⟶ S := (HomologicalComplex.shortComplexFunctor' _ _ (q + 1) q (q - 1)).map ψ
  have hv : v ∈ LinearMap.ker S.g.hom := by
    rw [← hψ]; change S.g.hom ((ψ.f q).hom c0) = 0
    have h' : S.g.hom ((ψ.f q).hom c0) = ψsc.τ₃.hom (SP.g.hom c0) :=
      ConcreteCategory.congr_hom ψsc.comm₂₃ c0
    rw [h', LinearMap.mem_ker.1 hc0, map_zero]
  let sP := PC.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q)
  let sC := C.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q)
  let x₀ := (groupHomologyIso (Rep.trivial k CyclicTwo k) q P).inv
    (sP.inv (SP.moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨c0, hc0⟩)))
  refine ⟨x₀, hv, ?_⟩
  have hnat := ConcreteCategory.congr_hom ((v4Incl r).groupHomologyIso_hom_naturality
    (v4TrivialHom (k := k) (v4Incl r) k) P (kleinFourResolution k) α (v4InclChainMap_aug k r) q) x₀
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  have hx0 : (groupHomologyIso (Rep.trivial k CyclicTwo k) q P).hom x₀ =
      sP.inv (SP.moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨c0, hc0⟩)) :=
    ConcreteCategory.congr_hom (groupHomologyIso (Rep.trivial k CyclicTwo k) q P).inv_hom_id _
  have hsq : sP.inv ≫ HomologicalComplex.homologyMap ψ0 q ≫
      (HomologicalComplex.homologyMapIso (kleinFourCoinvIso k) q).hom ≫ sC.hom =
      ShortComplex.homologyMap ψsc := by
    dsimp only [HomologicalComplex.homologyMapIso]
    rw [← Category.assoc (HomologicalComplex.homologyMap ψ0 q),
      ← HomologicalComplex.homologyMap_comp]
    change _ ≫ HomologicalComplex.homologyMap ψ q ≫ _ = _
    rw [HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom, Iso.inv_hom_id_assoc]
  have hfull := ConcreteCategory.congr_hom hsq
    (SP.moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨c0, hc0⟩))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hfull; rw [hnat, hx0]
  change S.moduleCatHomologyIso.hom (sC.hom ((HomologicalComplex.homologyMapIso
    (kleinFourCoinvIso k) q).hom ((HomologicalComplex.homologyMap ψ0 q).hom
      (sP.inv (SP.moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨c0, hc0⟩)))))) = _
  rw [hfull, moduleCatHomologyMap_mkQ ψsc ⟨c0, hc0⟩]; congr 1; exact Subtype.ext hψ

/-- Formula for `(v4Incl r)_*` on odd integral homology `H_{2m+1}(V₄; ℤ) ≃ (ZMod 2)^{m+2}`. -/
private theorem kleinFourProdIntOdd_map_incl (r : Fin 3) (m : ℕ) :
    ∃ x₀ : groupHomology (Rep.trivial ℤ CyclicTwo ℤ) (2 * m + 1),
      kleinFourProdIntLinearEquivOdd m
          (groupHomology.map (v4Incl r) (v4TrivialHom (k := ℤ) (v4Incl r) ℤ) (2 * m + 1) x₀) =
        match r with
        | 0 => Pi.single ⟨m + 1, by omega⟩ (1 : ZMod 2)
        | 1 => Pi.single ⟨0, by omega⟩ (1 : ZMod 2)
        | 2 => fun _ ↦ (1 : ZMod 2) := by
  obtain ⟨x₀, hv, hstep⟩ := v4Incl_coinv_class ℤ r (2 * m + 1) ⟨m, rfl⟩
  refine ⟨x₀, ?_⟩
  have hval := moduleCatHomologyEquivOfSurj_apply (v4IntOddCoord m) (v4IntOddCoord_surj m)
    (v4IntOddCoord_ker m) _ ⟨_, hv⟩ hstep
  rw [show kleinFourProdIntLinearEquivOdd m
      (groupHomology.map (v4Incl r) (v4TrivialHom (k := ℤ) (v4Incl r) ℤ) (2 * m + 1) x₀) =
      v4IntOddCoord m ⟨_, hv⟩ from hval]
  ext a
  change (((match r with
    | 0 => (Pi.single ⟨2 * m + 1, by omega⟩ (1 : ℤ) : Fin (2 * m + 2) → ℤ)
    | 1 => Pi.single ⟨0, by omega⟩ (1 : ℤ)
    | 2 => fun _ ↦ (1 : ℤ)) (v4OddIdx m a) : ℤ) : ZMod 2) = _
  clear hval hstep hv x₀
  rcases r with ⟨rv, hrv⟩; interval_cases rv
  · by_cases ha : a.1 = m + 1
    · rw [show a = ⟨m + 1, by omega⟩ from Fin.ext ha]; simp [v4OddIdx]
    · have hne1 : v4OddIdx m a ≠ ⟨2 * m + 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; simp [v4OddIdx, ha] at hv; omega
      have hne2 : a ≠ ⟨m + 1, by omega⟩ := fun h ↦ ha (congrArg Fin.val h)
      simp [hne1, hne2]
  · by_cases ha : a.1 = 0
    · rw [show a = ⟨0, by omega⟩ from Fin.ext ha]; simp [v4OddIdx]
    · have hne1 : v4OddIdx m a ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h; by_cases h1 : a.1 = m + 1
        · simp [v4OddIdx, h1] at hv
        · dsimp only [v4OddIdx] at hv; rw [dite_eq_right h1] at hv
          simp only [Fin.val_zero] at hv; omega
      have hne2 : a ≠ 0 := fun h ↦ ha (by simp [h])
      simp [hne1, hne2]
  · exact Int.cast_one

private theorem kleinFourProd_cases (g : KleinFourProd) :
    g = 1 ∨ g = v4g₁ ∨ g = v4g₂ ∨ g = v4g₃ := by
  have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
  rcases h : Multiplicative.toAdd g with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · exact Or.inl (hg.trans (h ▸ rfl))
  · exact Or.inr (Or.inr (Or.inl (hg.trans (h ▸ rfl))))
  · exact Or.inr (Or.inl (hg.trans (h ▸ rfl)))
  · exact Or.inr (Or.inr (Or.inr (hg.trans (h ▸ rfl))))

/-- **Lemma `\ref{D2blocks}` (Rahm Lemma 32):** For any odd degree `q ≥ 3`, any Klein four-group
`V`, any order-2 group `C`, and any three injective homomorphisms `f₀, f₁, f₂ : C →* V` with
pairwise distinct images, the sum map `⊕_{r : Fin 3} H_q(C; ℤ) → H_q(V; ℤ)` is injective (the
images of the three order-2 subgroups in `H_q(V; ℤ)` are linearly independent). -/
theorem kleinFour_three_inclusions_sum_injective {C V : Type} [Group C] [Group V] [IsKleinFour V]
    (hC : Nat.card C = 2) (f : Fin 3 → (C →* V)) (hf_inj : ∀ r, Function.Injective (f r))
    (hf_dist : Pairwise fun r s ↦ (f r).range ≠ (f s).range)
    (q : ℕ) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    Function.Injective (fun v : Fin 3 → groupHomology (Rep.trivial ℤ C ℤ) q ↦
      ∑ r : Fin 3, groupHomology.map (f r)
        (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
          Rep.trivial ℤ C ℤ ⟶ Rep.res (f r) (Rep.trivial ℤ V ℤ)) q (v r)) := by
  classical
  have : Finite V := IsKleinFour.instFinite; have : Fintype V := Fintype.ofFinite V
  let eC := mulEquivCyclicTwoOfCardTwo hC; let c := eC v4c
  have hc : c ≠ 1 := fun h ↦ absurd (eC.injective (h.trans (map_one eC).symm)) (by decide)
  have hne1 (r : Fin 3) : f r c ≠ 1 := fun h ↦ hc (hf_inj r (h.trans (map_one _).symm))
  have hdist_c : Pairwise fun r s ↦ f r c ≠ f s c := fun r s hrs heq ↦ hf_dist hrs <| by
    ext v; simp only [MonoidHom.mem_range]
    have hcase (g : C) : g = 1 ∨ g = c := by
      rcases cyclicTwo_cases (eC.symm g) with h | h
      · exact Or.inl (eC.symm.injective (h.trans (map_one eC.symm).symm))
      · exact Or.inr (eC.symm.injective (by simp [c, h]))
    constructor <;> rintro ⟨g, rfl⟩ <;> rcases hcase g with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨c, heq.symm⟩
    · exact ⟨1, by simp⟩
    · exact ⟨c, heq⟩
  have h2eq : f 2 c = f 0 c * f 1 c :=
    IsKleinFour.eq_mul_of_ne_all (hne1 0) (hne1 1) (hdist_c (by decide))
      (hne1 2) (hdist_c (by decide)) (hdist_c (by decide))
  have hVuniv : ({f 0 c * f 1 c, f 0 c, f 1 c, (1 : V)} : Finset V) = Finset.univ :=
    IsKleinFour.eq_finset_univ (hne1 0) (hne1 1) (hdist_c (by decide))
  have h10 : f 1 c ≠ f 0 c := hdist_c (by decide)
  have h20 : f 2 c ≠ f 0 c := hdist_c (by decide)
  have h21 : f 2 c ≠ f 1 c := hdist_c (by decide)
  let eV : V ≃* KleinFourProd := IsKleinFour.mulEquiv
    { toFun := fun v ↦
        if v = 1 then 1 else if v = f 0 c then v4g₁ else if v = f 1 c then v4g₂ else v4g₃
      invFun := fun g ↦
        if g = 1 then 1 else if g = v4g₁ then f 0 c else if g = v4g₂ then f 1 c else f 2 c
      left_inv := fun v ↦ by
        have hv := hVuniv.symm ▸ Finset.mem_univ v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rw [← h2eq]; simp [hne1 2, h20, h21, show v4g₃ ≠ 1 by decide,
            show v4g₃ ≠ v4g₁ by decide, show v4g₃ ≠ v4g₂ by decide]
        · simp [hne1 0, show v4g₁ ≠ 1 by decide]
        · simp [hne1 1, h10, show v4g₂ ≠ 1 by decide, show v4g₂ ≠ v4g₁ by decide]
        · simp
      right_inv := fun g ↦ by
        rcases kleinFourProd_cases g with rfl | rfl | rfl | rfl
        · simp
        · simp [show v4g₁ ≠ 1 by decide, hne1 0]
        · simp [show v4g₂ ≠ 1 by decide, show v4g₂ ≠ v4g₁ by decide, hne1 1, h10]
        · simp [show v4g₃ ≠ 1 by decide, show v4g₃ ≠ v4g₁ by decide, show v4g₃ ≠ v4g₂ by decide,
            hne1 2, h20, h21] } (by simp)
  have hconj (r : Fin 3) : eV.toMonoidHom.comp ((f r).comp eC.toMonoidHom) = v4Incl r := by
    refine MonoidHom.ext fun x ↦ ?_
    rcases cyclicTwo_cases x with rfl | rfl
    · simp
    · rcases r with ⟨rv, hrv⟩; interval_cases rv
      · change (if f 0 c = 1 then 1 else if f 0 c = f 0 c then v4g₁ else _) = v4g₁; simp [hne1 0]
      · change (if f 1 c = 1 then 1 else if f 1 c = f 0 c then v4g₁
          else if f 1 c = f 1 c then v4g₂ else v4g₃) = v4g₂; simp [hne1 1, h10]
      · change (if f 2 c = 1 then 1 else if f 2 c = f 0 c then v4g₁
          else if f 2 c = f 1 c then v4g₂ else v4g₃) = v4g₃; simp [hne1 2, h20, h21]
  obtain ⟨m, rfl⟩ := hq_odd; have hm0 : m ≠ 0 := by omega
  let mapC := groupHomology.map eC.symm.toMonoidHom (v4TrivialHom (k := ℤ) eC.symm.toMonoidHom ℤ)
    (2 * m + 1)
  have hmapC_inj : Function.Injective mapC :=
    map_injective_of_retraction (k := ℤ) eC.symm.toMonoidHom eC.toMonoidHom (by ext x; simp) ℤ _
  have hcard2 : Nat.card (groupHomology (Rep.trivial ℤ CyclicTwo ℤ) (2 * m + 1)) = 2 := by
    rw [Nat.card_congr (Rep.FiniteCyclicGroup.groupHomologyTrivialIntLinearEquivOdd
      v4c v4c_gen (2 * m + 1) ⟨m, rfl⟩).toEquiv,
      show Nat.card CyclicTwo = 2 by rw [Nat.card_eq_fintype_card]; decide]; simp
  obtain ⟨x₀, hx₀⟩ := kleinFourProdIntOdd_map_incl 0 m
  obtain ⟨x₁, hx₁⟩ := kleinFourProdIntOdd_map_incl 1 m
  obtain ⟨x₂, hx₂⟩ := kleinFourProdIntOdd_map_incl 2 m
  have hne_gen : x₀ ≠ 0 := fun h ↦ by
    have := congrFun (by simpa [h] using hx₀) (⟨m + 1, by omega⟩ : Fin (m + 2)); simp at this
  have hpair_H (y : groupHomology (Rep.trivial ℤ CyclicTwo ℤ) (2 * m + 1)) : y = 0 ∨ y = x₀ := by
    have : Finite (groupHomology (Rep.trivial ℤ CyclicTwo ℤ) (2 * m + 1)) :=
      Nat.finite_of_card_ne_zero (by omega)
    have : Fintype (groupHomology (Rep.trivial ℤ CyclicTwo ℤ) (2 * m + 1)) := Fintype.ofFinite _
    have huniv : ({0, x₀} : Finset _) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair hne_gen.symm, ← Nat.card_eq_fintype_card, hcard2])
    have hmem : y ∈ ({0, x₀} : Finset _) := huniv.symm ▸ Finset.mem_univ y
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hx₁eq : x₁ = x₀ := (hpair_H x₁).resolve_left fun h ↦ by
    have := congrFun (by simpa [h] using hx₁) (⟨0, by omega⟩ : Fin (m + 2)); simp at this
  have hx₂eq : x₂ = x₀ := (hpair_H x₂).resolve_left fun h ↦ by
    have := congrFun (by simpa [h] using hx₂) (⟨0, by omega⟩ : Fin (m + 2)); simp at this
  rw [hx₁eq] at hx₁; rw [hx₂eq] at hx₂
  have hlin_sum (v : Fin 3 → groupHomology (Rep.trivial ℤ C ℤ) (2 * m + 1))
      (hv : ∑ r : Fin 3,
        groupHomology.map (f r) (v4TrivialHom (k := ℤ) (f r) ℤ) (2 * m + 1) (v r) = 0) :
      v = 0 := by
    have hev : ∑ r : Fin 3, kleinFourProdIntLinearEquivOdd m (groupHomology.map (v4Incl r)
        (v4TrivialHom (k := ℤ) (v4Incl r) ℤ) (2 * m + 1) (mapC (v r))) = 0 := by
      have h1 := congrArg (fun z ↦ kleinFourProdIntLinearEquivOdd m (groupHomology.map
        eV.toMonoidHom (v4TrivialHom (k := ℤ) eV.toMonoidHom ℤ) (2 * m + 1) z)) hv
      rw [map_sum, map_sum, map_zero, map_zero] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
      have hcmp : groupHomology.map eC.symm.toMonoidHom
            (v4TrivialHom (k := ℤ) eC.symm.toMonoidHom ℤ) (2 * m + 1) ≫
            groupHomology.map (v4Incl r) (v4TrivialHom (k := ℤ) (v4Incl r) ℤ) (2 * m + 1) =
          groupHomology.map (f r) (v4TrivialHom (k := ℤ) (f r) ℤ) (2 * m + 1) ≫
            groupHomology.map eV.toMonoidHom
              (v4TrivialHom (k := ℤ) eV.toMonoidHom ℤ) (2 * m + 1) := by
        rw [← groupHomology.map_comp, ← groupHomology.map_comp]
        apply groupHomology.map_congr
        · refine MonoidHom.ext fun x ↦ ?_
          have := DFunLike.congr_fun (hconj r) (eC.symm x); simpa using this.symm
        · exact LinearMap.ext fun _ ↦ rfl
      exact ConcreteCategory.congr_hom hcmp (v r)
    rw [Fin.sum_univ_three] at hev
    have hv0 := hpair_H (mapC (v 0)); have hv1 := hpair_H (mapC (v 1))
    have hv2 := hpair_H (mapC (v 2))
    have hc2 : mapC (v 2) = 0 := hv2.resolve_right fun h2 ↦ by
      have hmid := congrFun hev ⟨1, by omega⟩; rw [h2, hx₂] at hmid
      rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1
      · simp [h0, h1] at hmid
      · simp [h0, h1, hx₁] at hmid
      · simp [h0, h1, hx₀, hm0] at hmid
      · simp [h0, h1, hx₀, hx₁, hm0] at hmid
    have hc1 : mapC (v 1) = 0 := hv1.resolve_right fun h1 ↦ by
      have hmid := congrFun hev ⟨0, by omega⟩; rw [h1, hc2, hx₁] at hmid
      rcases hv0 with h0 | h0 <;> simp [h0, hx₀] at hmid
    have hc0 : mapC (v 0) = 0 := hv0.resolve_right fun h0 ↦ by
      have hmid := congrFun hev ⟨m + 1, by omega⟩; rw [h0, hc1, hc2, hx₀] at hmid; simp at hmid
    ext r; fin_cases r
    · exact hmapC_inj (by simpa using hc0)
    · exact hmapC_inj (by simpa using hc1)
    · exact hmapC_inj (by simpa using hc2)
  intro v w hvw
  exact sub_eq_zero.1 <| hlin_sum (v - w) (by
    simpa [Finset.sum_sub_distrib, map_sub] using sub_eq_zero.2 hvw)

/-- Sharpness of Lemma `\ref{D2blocks}`: at `q = 1`, the sum map of the three order-2 inclusions
into `V₄` is NOT injective (since `H₁(V₄; ℤ) ≅ (ℤ/2)²` has rank `2 < 3`). -/
theorem kleinFour_three_inclusions_sum_not_injective_one :
    ¬ Function.Injective (fun v : Fin 3 → groupHomology (Rep.trivial ℤ CyclicTwo ℤ) 1 ↦
      groupHomology.map kleinFourIncl₁
        (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
          Rep.trivial ℤ CyclicTwo ℤ ⟶ Rep.res kleinFourIncl₁ (Rep.trivial ℤ KleinFourProd ℤ)) 1
          (v 0) +
      groupHomology.map kleinFourIncl₂
        (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
          Rep.trivial ℤ CyclicTwo ℤ ⟶ Rep.res kleinFourIncl₂ (Rep.trivial ℤ KleinFourProd ℤ)) 1
          (v 1) +
      groupHomology.map kleinFourIncl₃
        (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
          Rep.trivial ℤ CyclicTwo ℤ ⟶ Rep.res kleinFourIncl₃ (Rep.trivial ℤ KleinFourProd ℤ)) 1
          (v 2)) := by
  obtain ⟨x₀, hx₀⟩ := kleinFourProdIntOdd_map_incl 0 0
  obtain ⟨x₁, hx₁⟩ := kleinFourProdIntOdd_map_incl 1 0
  obtain ⟨x₂, hx₂⟩ := kleinFourProdIntOdd_map_incl 2 0
  have hne : x₀ ≠ 0 := fun h ↦ by
    have := congrFun (by simpa [h] using hx₀) (⟨1, by omega⟩ : Fin 2); simp at this
  intro hinj
  have hsum : groupHomology.map kleinFourIncl₁ (v4TrivialHom (k := ℤ) kleinFourIncl₁ ℤ) 1 x₀ +
      groupHomology.map kleinFourIncl₂ (v4TrivialHom (k := ℤ) kleinFourIncl₂ ℤ) 1 x₁ +
      groupHomology.map kleinFourIncl₃ (v4TrivialHom (k := ℤ) kleinFourIncl₃ ℤ) 1 x₂ = 0 := by
    apply (kleinFourProdIntLinearEquivOdd 0).injective
    rw [map_add, map_add, map_zero, hx₀, hx₁, hx₂]; ext i; fin_cases i <;> decide
  exact hne (congrFun (hinj (by simpa [map_zero] using hsum) :
    (fun r : Fin 3 ↦ match r with | 0 => x₀ | 1 => x₁ | 2 => x₂) = 0) 0)

end KleinFourGroup

end groupHomology
