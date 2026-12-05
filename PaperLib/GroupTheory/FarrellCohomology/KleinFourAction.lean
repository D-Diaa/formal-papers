module

public import PaperLib.GroupTheory.FarrellCohomology.KleinFourHomology
public import PaperLib.GroupTheory.FarrellCohomology.SmallGroupHomology
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Mod-2 Projective Resolution and `C₃`-Action on the Homology of the Klein Four-Group

Explicit minimal free resolution of the trivial `𝔽₂[V₄]`-module (`v4F2Resolution`), explicit
order-3 automorphism `v4SigmaAut` of `V₄ ≅ C₂ × C₂`, chain-level lifts of `v4SigmaAut` and of the
canonical inclusion `C₂ ↪ V₄` (`v4SigmaChainMap`, `v4Incl₁F2ChainMap`), the resulting binomial
matrix action `v4SigmaMatrix` of `C₃` on `H_q(V₄; 𝔽₂) ≅ 𝔽₂^{q+1}`, and the explicit image of
`kleinFourIncl₁` in `H_q(V₄; 𝔽₂)`.

## Main declarations

* `groupHomology.v4SigmaAut`: order-3 automorphism `(a, b) ↦ (b, a + b)` of `KleinFourProd`.
* `groupHomology.v4F2Resolution`: explicit free resolution of `Rep.trivial (ZMod 2) KleinFourProd
  (ZMod 2)` with `n`-th term `Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))`.
* `groupHomology.v4SigmaChainMap`: chain map lifting `v4SigmaAut` on `v4F2Resolution`.
* `groupHomology.v4SigmaMatrix`: `(q + 1) × (q + 1)` matrix over `ZMod 2` representing the induced
  action of `v4SigmaAut` on `H_q(V₄; 𝔽₂)`.
* `groupHomology.v4F2HomologyEquiv`, `groupHomology.v4F2HomologyEquiv_sigma`: explicit
  identification `H_q(V₄; 𝔽₂) ≃ₗ[ZMod 2] (Fin (q + 1) → ZMod 2)` intertwining `v4SigmaAut` with
  `v4SigmaMatrix q`.
* `groupHomology.cyclicTwo_mem_zpowers`, `groupHomology.v4Incl₁F2ChainMap`,
  `groupHomology.map_kleinFourIncl₁_f2`: chain map lifting `kleinFourIncl₁ : C₂ →* V₄` and proof
  that its induced map hits the top basis vector `Pi.single ⟨q, _⟩ 1` in `H_q(V₄; 𝔽₂)`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep Representation

namespace groupHomology

section KleinFourCycleAction

private abbrev v4g₁' : KleinFourProd := Multiplicative.ofAdd (1, 0)

private abbrev v4g₂' : KleinFourProd := Multiplicative.ofAdd (0, 1)

private abbrev v4g₃' : KleinFourProd := Multiplicative.ofAdd (1, 1)

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; interval_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem cyclicTwo_eq_one_or (x : CyclicTwo) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rcases zmod2_cases (Multiplicative.toAdd x) with h | h
  · exact Or.inl (hx.trans (h ▸ rfl))
  · exact Or.inr (hx.trans (h ▸ rfl))

private theorem kleinFourProd_val_cases (g : KleinFourProd) :
    g = 1 ∨ g = Multiplicative.ofAdd (1, 0) ∨
      g = Multiplicative.ofAdd (0, 1) ∨ g = Multiplicative.ofAdd (1, 1) := by
  have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
  rcases h : Multiplicative.toAdd g with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  interval_cases a <;> interval_cases b
  · exact Or.inl (hg.trans (h ▸ rfl))
  · exact Or.inr (Or.inr (Or.inl (hg.trans (h ▸ rfl))))
  · exact Or.inr (Or.inl (hg.trans (h ▸ rfl)))
  · exact Or.inr (Or.inr (Or.inr (hg.trans (h ▸ rfl))))

private theorem zmod2_add_self {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (u : M) :
    u + u = 0 := by
  rw [← one_smul (ZMod 2) u, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

/-- Order-3 automorphism `(a, b) ↦ (b, a + b)` of `KleinFourProd ≅ C₂ × C₂`, modeling conjugation
by a 3-cycle in `A₄` on `V₄ ◁ A₄`. -/
def v4SigmaAut : KleinFourProd ≃* KleinFourProd where
  toFun g := let p := Multiplicative.toAdd g; Multiplicative.ofAdd (p.2, p.1 + p.2)
  invFun g := let p := Multiplicative.toAdd g; Multiplicative.ofAdd (p.1 + p.2, p.1)
  left_inv g := by rcases kleinFourProd_val_cases g with rfl | rfl | rfl | rfl <;> decide
  right_inv g := by rcases kleinFourProd_val_cases g with rfl | rfl | rfl | rfl <;> decide
  map_mul' a b := by
    rcases kleinFourProd_val_cases a with rfl | rfl | rfl | rfl <;>
      rcases kleinFourProd_val_cases b with rfl | rfl | rfl | rfl <;> decide

theorem v4SigmaAut_def (g : KleinFourProd) :
    v4SigmaAut g =
      Multiplicative.ofAdd ((Multiplicative.toAdd g).2,
        (Multiplicative.toAdd g).1 + (Multiplicative.toAdd g).2) := by rfl

@[simp, grind =]
theorem v4SigmaAut_apply (a b : ZMod 2) :
    v4SigmaAut (Multiplicative.ofAdd (a, b)) = Multiplicative.ofAdd (b, a + b) := by rfl

private def v4F2DiffGen (n : ℕ) (i : Fin (n + 2)) :
    Rep.free (ZMod 2) KleinFourProd (Fin (n + 1)) :=
  (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩
    (MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1) else 0) +
  (if hj : i.1 < n + 1 then Finsupp.single ⟨i.1, hj⟩
    (MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1) else 0)

private def v4F2Diff (n : ℕ) :
    Rep.free (ZMod 2) KleinFourProd (Fin (n + 2)) ⟶
      Rep.free (ZMod 2) KleinFourProd (Fin (n + 1)) :=
  Rep.freeLift (ZMod 2) KleinFourProd (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1)))
    (v4F2DiffGen n)

private theorem v4F2Free_ρ_single {α : Type} (g : KleinFourProd) (i : α)
    (x : MonoidAlgebra (ZMod 2) KleinFourProd) :
    (Rep.free (ZMod 2) KleinFourProd α).ρ g (Finsupp.single i x) =
      Finsupp.single i (MonoidAlgebra.single g 1 * x) := by
  let L : MonoidAlgebra (ZMod 2) KleinFourProd →ₗ[ZMod 2] Rep.free (ZMod 2) KleinFourProd α :=
    (Rep.free (ZMod 2) KleinFourProd α).ρ g ∘ₗ Finsupp.lsingle i
  let R : MonoidAlgebra (ZMod 2) KleinFourProd →ₗ[ZMod 2] Rep.free (ZMod 2) KleinFourProd α :=
    Finsupp.lsingle i ∘ₗ LinearMap.mulLeft (ZMod 2) (MonoidAlgebra.single g 1)
  have hLR : L = R := MonoidAlgebra.lhom_ext' fun h ↦ LinearMap.ext_ring <| by
    simp [L, R, Rep.free, Representation.free, Representation.finsupp,
      Representation.ofMulAction_single, MonoidAlgebra.single_mul_single]
  exact LinearMap.congr_fun hLR x

private theorem v4F2Diff_single (n : ℕ) (i : Fin (n + 2)) (g : KleinFourProd) :
    (v4F2Diff n).hom (Finsupp.single i (MonoidAlgebra.single g 1)) =
      (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩
        (MonoidAlgebra.single g 1 *
          (MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1)) else 0) +
      (if hj : i.1 < n + 1 then Finsupp.single ⟨i.1, hj⟩
        (MonoidAlgebra.single g 1 *
          (MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1)) else 0) := by
  have hfl : (v4F2Diff n).hom (Finsupp.single i (MonoidAlgebra.single g 1)) =
      (1 : ZMod 2) • (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ g (v4F2DiffGen n i) :=
    Representation.freeLift_single_single
      (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ i g 1 (v4F2DiffGen n)
  rw [hfl, one_smul]; dsimp only [v4F2DiffGen]; rw [map_add]; congr 1
  · split_ifs
    · exact v4F2Free_ρ_single g _ _
    · exact map_zero ((Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ g)
  · split_ifs
    · exact v4F2Free_ρ_single g _ _
    · exact map_zero ((Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ g)

private theorem v4F2Diff_single_mul (n : ℕ) (i : Fin (n + 2))
    (x : MonoidAlgebra (ZMod 2) KleinFourProd) :
    (v4F2Diff n).hom (Finsupp.single i x) =
      (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩
        (x * (MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1)) else 0) +
      (if hj : i.1 < n + 1 then Finsupp.single ⟨i.1, hj⟩
        (x * (MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1)) else 0) := by
  let e1 : MonoidAlgebra (ZMod 2) KleinFourProd :=
    MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1
  let e2 : MonoidAlgebra (ZMod 2) KleinFourProd :=
    MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1
  let L : MonoidAlgebra (ZMod 2) KleinFourProd →ₗ[ZMod 2]
      Rep.free (ZMod 2) KleinFourProd (Fin (n + 1)) :=
    (v4F2Diff n).hom.toLinearMap ∘ₗ Finsupp.lsingle i
  let R : MonoidAlgebra (ZMod 2) KleinFourProd →ₗ[ZMod 2]
      Rep.free (ZMod 2) KleinFourProd (Fin (n + 1)) :=
    (if hi : 0 < i.1 then Finsupp.lsingle ⟨i.1 - 1, by omega⟩ ∘ₗ
        LinearMap.mulRight (ZMod 2) e1 else 0) +
    (if hj : i.1 < n + 1 then Finsupp.lsingle ⟨i.1, hj⟩ ∘ₗ
        LinearMap.mulRight (ZMod 2) e2 else 0)
  have hR (y : MonoidAlgebra (ZMod 2) KleinFourProd) : R y =
      (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩ (y * e1) else 0) +
      (if hj : i.1 < n + 1 then Finsupp.single ⟨i.1, hj⟩ (y * e2) else 0) := by
    dsimp only [R, LinearMap.add_apply]; congr 1 <;> split_ifs <;> simp
  have hLR : L = R := MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
    change (v4F2Diff n).hom (Finsupp.single i (MonoidAlgebra.single g 1)) = R _
    rw [hR]; exact v4F2Diff_single n i g
  exact (LinearMap.congr_fun hLR x).trans (hR x)

private theorem v4F2Edge_sq (g : KleinFourProd) :
    (MonoidAlgebra.single g (1 : ZMod 2) + MonoidAlgebra.single 1 1) *
      (MonoidAlgebra.single g 1 + MonoidAlgebra.single 1 1) = 0 := by
  have hg : g * g = 1 := IsKleinFour.mul_self g
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, hg, mul_one, one_mul]
  rw [add_assoc, ← add_assoc (MonoidAlgebra.single g 1), ← MonoidAlgebra.single_add, h11,
    MonoidAlgebra.single_zero, zero_add, ← MonoidAlgebra.single_add, h11, MonoidAlgebra.single_zero]

private theorem v4F2Diff_comp (n : ℕ) : v4F2Diff (n + 1) ≫ v4F2Diff n = 0 := by
  refine Rep.free_ext (ZMod 2) KleinFourProd _ _ _ fun i ↦ ?_
  change (v4F2Diff n).hom ((v4F2Diff (n + 1)).hom (Finsupp.single i (MonoidAlgebra.single 1 1))) = 0
  have hone : MonoidAlgebra.single (1 : KleinFourProd) (1 : ZMod 2) = 1 := rfl
  let e1 : MonoidAlgebra (ZMod 2) KleinFourProd :=
    MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1
  let e2 : MonoidAlgebra (ZMod 2) KleinFourProd :=
    MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1
  rw [hone, v4F2Diff_single_mul, one_mul, one_mul, map_add]
  have hL : (v4F2Diff n).hom (if hi : 0 < i.1 then Finsupp.single ⟨i.1 - 1, by omega⟩ e1 else 0) =
      if hmid : 0 < i.1 ∧ i.1 < n + 2 then Finsupp.single ⟨i.1 - 1, by omega⟩ (e1 * e2) else 0 := by
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi, v4F2Diff_single_mul]
      have hz : (if hi2 : 0 < i.1 - 1 then
          Finsupp.single (⟨i.1 - 1 - 1, by omega⟩ : Fin (n + 1)) (e1 * e1) else 0) = 0 := by
        split_ifs
        · rw [v4F2Edge_sq, Finsupp.single_zero]
        · rfl
      rw [hz, zero_add]
      by_cases hj : i.1 < n + 2
      · rw [dite_eq_left (show i.1 - 1 < n + 1 by omega), dite_eq_left ⟨hi, hj⟩]
      · rw [dite_eq_right (show ¬ i.1 - 1 < n + 1 by omega), dite_eq_right (by tauto)]
    · rw [dite_eq_right hi, map_zero, dite_eq_right (by tauto)]
  have hR : (v4F2Diff n).hom (if hj : i.1 < n + 2 then Finsupp.single ⟨i.1, hj⟩ e2 else 0) =
      if hmid : 0 < i.1 ∧ i.1 < n + 2 then Finsupp.single ⟨i.1 - 1, by omega⟩ (e2 * e1) else 0 := by
    by_cases hj : i.1 < n + 2
    · rw [dite_eq_left hj, v4F2Diff_single_mul]
      have hz : (if hj2 : i.1 < n + 1 then
          Finsupp.single (⟨i.1, hj2⟩ : Fin (n + 1)) (e2 * e2) else 0) = 0 := by
        split_ifs
        · rw [v4F2Edge_sq, Finsupp.single_zero]
        · rfl
      rw [hz, add_zero]
      by_cases hi : 0 < i.1
      · rw [dite_eq_left hi, dite_eq_left ⟨hi, hj⟩]
      · rw [dite_eq_right hi, dite_eq_right (by tauto)]
    · rw [dite_eq_right hj, map_zero, dite_eq_right (by tauto)]
  rw [hL, hR]; split_ifs with hmid
  · rw [mul_comm e2 e1, ← Finsupp.single_add, zmod2_add_self, Finsupp.single_zero]
  · simp

private abbrev v4F2Complex : ChainComplex (Rep (ZMod 2) KleinFourProd) ℕ :=
  ChainComplex.of (fun n ↦ Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))) v4F2Diff v4F2Diff_comp

private theorem v4F2Complex_d (n : ℕ) : v4F2Complex.d (n + 1) n = v4F2Diff n := by
  dsimp only [v4F2Complex]; exact ChainComplex.of_d _ _ n

private def v4F2Aug :
    Rep.free (ZMod 2) KleinFourProd (Fin 1) ⟶ Rep.trivial (ZMod 2) KleinFourProd (ZMod 2) :=
  Rep.freeLift (ZMod 2) KleinFourProd (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2))
    fun _ ↦ (1 : ZMod 2)

private theorem v4F2Aug_single (g : KleinFourProd) (r : ZMod 2) :
    v4F2Aug.hom (Finsupp.single (0 : Fin 1) (MonoidAlgebra.single g r)) = r := by
  have h := Representation.freeLift_single_single
    (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)).ρ (0 : Fin 1) g r (fun _ : Fin 1 ↦ (1 : ZMod 2))
  simp [v4F2Aug] at h ⊢

private theorem v4F2Diff_zero_comp_aug : v4F2Diff 0 ≫ v4F2Aug = 0 := by
  refine Rep.free_ext (ZMod 2) KleinFourProd _ _ _ fun i ↦ ?_
  change v4F2Aug.hom ((v4F2Diff 0).hom (Finsupp.single i (MonoidAlgebra.single 1 1))) = 0
  have hone : MonoidAlgebra.single (1 : KleinFourProd) (1 : ZMod 2) = 1 := rfl
  rw [hone, v4F2Diff_single_mul, one_mul, one_mul, map_add]
  have h1 (g : KleinFourProd) : v4F2Aug.hom (Finsupp.single (0 : Fin 1)
      (MonoidAlgebra.single g 1 + MonoidAlgebra.single 1 1)) = 0 := by
    rw [Finsupp.single_add, map_add, v4F2Aug_single, v4F2Aug_single]; decide
  fin_cases i
  · dsimp; rw [map_zero, zero_add]; exact h1 v4g₂'
  · dsimp; rw [map_zero, add_zero]; exact h1 v4g₁'

private def v4F2Homotopy (n : ℕ) :
    (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))) →ₗ[ZMod 2]
      (Rep.free (ZMod 2) KleinFourProd (Fin (n + 2))) :=
  Finsupp.linearCombination (ZMod 2) (fun x : Fin (n + 1) × KleinFourProd ↦
    let p := Multiplicative.toAdd x.2
    (if p.1 = 1 then
      Finsupp.single x.1.succ (MonoidAlgebra.single (Multiplicative.ofAdd (0, p.2)) 1)
    else 0) +
    (if x.1.1 = 0 ∧ p.2 = 1 then Finsupp.single 0 (MonoidAlgebra.single 1 1) else 0)) ∘ₗ
    (Finsupp.curryLinearEquiv (ZMod 2)).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (MonoidAlgebra.coeffLinearEquiv _).toLinearMap

private theorem v4F2Homotopy_single (n : ℕ) (i : Fin (n + 1)) (g : KleinFourProd) :
    v4F2Homotopy n (Finsupp.single i (MonoidAlgebra.single g 1)) =
      (if (Multiplicative.toAdd g).1 = 1 then
        Finsupp.single i.succ
          (MonoidAlgebra.single (Multiplicative.ofAdd (0, (Multiplicative.toAdd g).2)) 1)
      else 0) +
      (if i.1 = 0 ∧ (Multiplicative.toAdd g).2 = 1 then
        Finsupp.single 0 (MonoidAlgebra.single 1 1) else 0) := by
  simp [v4F2Homotopy]

private theorem v4F2Mul_e1 (x y : ZMod 2) :
    MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) (1 : ZMod 2) *
        (MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (x + 1, y)) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) 1 := by
  simp [mul_add, MonoidAlgebra.single_mul_single, v4g₁', ← ofAdd_add]

private theorem v4F2Mul_e2 (x y : ZMod 2) :
    MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) (1 : ZMod 2) *
        (MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (x, y + 1)) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd (x, y)) 1 := by
  simp [mul_add, MonoidAlgebra.single_mul_single, v4g₂', ← ofAdd_add]

private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

private theorem v4F2Homotopy_zero (x : Fin 1 →₀ MonoidAlgebra (ZMod 2) KleinFourProd) :
    (v4F2Diff 0).hom (v4F2Homotopy 0 x) +
        v4F2Aug.hom x • Finsupp.single (0 : Fin 1) (MonoidAlgebra.single 1 1) = x := by
  let LHS : (Fin 1 →₀ MonoidAlgebra (ZMod 2) KleinFourProd) →ₗ[ZMod 2]
      (Fin 1 →₀ MonoidAlgebra (ZMod 2) KleinFourProd) :=
    (v4F2Diff 0).hom.toLinearMap.comp (v4F2Homotopy 0) +
      LinearMap.toSpanSingleton (ZMod 2) _ (Finsupp.single (0 : Fin 1) (MonoidAlgebra.single 1 1))
        ∘ₗ v4F2Aug.hom.toLinearMap
  have hEq : LHS = LinearMap.id :=
    Finsupp.lhom_ext' fun i ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
      have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
      rcases h : Multiplicative.toAdd g with ⟨a, b⟩; rw [hg, h]; fin_cases i
      change (v4F2Diff 0).hom (v4F2Homotopy 0 (Finsupp.single 0 (MonoidAlgebra.single _ 1))) +
          v4F2Aug.hom (Finsupp.single 0 (MonoidAlgebra.single _ 1)) •
            Finsupp.single 0 (MonoidAlgebra.single 1 1) =
        Finsupp.single 0 (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1)
      rw [v4F2Homotopy_single, v4F2Aug_single, one_smul]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have hone0 : (1 : KleinFourProd) = Multiplicative.ofAdd (0, 0) := rfl
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · simp [h01, hone0]
      · simp only [toAdd_ofAdd, h01, ↓reduceIte, zero_add, Fin.val_zero, and_self]
        rw [hone0, v4F2Diff_single]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Nat.zero_lt_one,
          v4F2Mul_e2, Finsupp.single_add, Fin.zero_eta]
        rw [add_assoc, zmod2_add_self, add_zero]
      · simp only [toAdd_ofAdd, ↓reduceIte, Fin.val_zero, h01, and_false, add_zero]
        rw [hone0, v4F2Diff_single]
        simp only [Fin.val_succ, Fin.val_zero, zero_add, Nat.zero_lt_one, ↓reduceDIte, tsub_self,
          lt_self_iff_false, add_zero, v4F2Mul_e1, Finsupp.single_add, Fin.zero_eta]
        rw [add_assoc, zmod2_add_self, add_zero]
      · simp only [toAdd_ofAdd, ↓reduceIte, Fin.val_zero, and_self, map_add]
        rw [hone0, v4F2Diff_single, v4F2Diff_single]
        simp only [Fin.val_succ, Fin.val_zero, zero_add, Nat.zero_lt_one, ↓reduceDIte, tsub_self,
          lt_self_iff_false, add_zero, v4F2Mul_e1, v4F2Mul_e2, Finsupp.single_add, Fin.zero_eta]
        abel_nf; simp [zmod2_two_eq_zero]
  exact LinearMap.congr_fun hEq x

private theorem v4F2Homotopy_succ (n : ℕ)
    (x : Fin (n + 2) →₀ MonoidAlgebra (ZMod 2) KleinFourProd) :
    (v4F2Diff (n + 1)).hom (v4F2Homotopy (n + 1) x) +
        v4F2Homotopy n ((v4F2Diff n).hom x) = x := by
  let LHS : (Fin (n + 2) →₀ MonoidAlgebra (ZMod 2) KleinFourProd) →ₗ[ZMod 2]
      (Fin (n + 2) →₀ MonoidAlgebra (ZMod 2) KleinFourProd) :=
    (v4F2Diff (n + 1)).hom.toLinearMap.comp (v4F2Homotopy (n + 1)) +
      (v4F2Homotopy n).comp (v4F2Diff n).hom.toLinearMap
  have hEq : LHS = LinearMap.id :=
    Finsupp.lhom_ext' fun i ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
      have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
      rcases h : Multiplicative.toAdd g with ⟨a, b⟩; rw [hg, h]
      change (v4F2Diff (n + 1)).hom (v4F2Homotopy (n + 1)
          (Finsupp.single i (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1))) +
        v4F2Homotopy n ((v4F2Diff n).hom
          (Finsupp.single i (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1))) =
        Finsupp.single i (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1)
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hone0 : (1 : KleinFourProd) = Multiplicative.ofAdd (0, 0) := rfl
      rw [v4F2Homotopy_single, v4F2Diff_single]
      rcases i with ⟨iv, hiv⟩; rcases iv with _ | iv'
      · have h0lt : (0 : ℕ) < n + 1 := Nat.zero_lt_succ n
        have h1lt : (1 : ℕ) < n + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ n)
        have hfin0 : (⟨0, hiv⟩ : Fin (n + 2)) = 0 := rfl
        rw [hfin0]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, h0lt, toAdd_ofAdd,
          true_and]
        rw [map_add, v4F2Mul_e2, Finsupp.single_add, map_add, v4F2Homotopy_single,
          v4F2Homotopy_single]
        have hsucc0_2 : (0 : Fin (n + 2)).succ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (n + 1))⟩ :=
          rfl
        have hsucc0_1 : (⟨0, h0lt⟩ : Fin (n + 1)).succ = ⟨1, h1lt⟩ := rfl
        have h0_eq : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = 0 := rfl
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
        · simp [h01, hone0]
        · simp only [toAdd_ofAdd, h01, h11, ↓reduceIte, zero_add, map_zero]
          rw [hone0, v4F2Diff_single]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Nat.zero_lt_succ,
            and_false, and_self, ↓reduceIte]
          rw [v4F2Mul_e2, Finsupp.single_add, h0_eq]
          abel_nf; simp [zmod2_two_eq_zero]
        · simp only [toAdd_ofAdd, h01, ↓reduceIte, zero_add, add_zero, map_zero, and_self,
            and_false]
          rw [hsucc0_2, hsucc0_1, v4F2Diff_single]
          simp only [Nat.zero_lt_one, ↓reduceDIte, tsub_self, h1lt]
          rw [v4F2Mul_e1, v4F2Mul_e2, Finsupp.single_add, Finsupp.single_add, hone0, h0_eq]
          abel_nf; simp [zmod2_two_eq_zero]
        · simp only [toAdd_ofAdd, h01, h11, ↓reduceIte, and_false, and_self, add_zero]
          rw [hsucc0_2, hsucc0_1, hone0, v4F2Diff_single, v4F2Diff_single]
          simp only [Fin.val_zero, ↓reduceDIte, tsub_self, h1lt, lt_self_iff_false,
            Nat.zero_lt_succ, zero_add]
          rw [v4F2Mul_e1, v4F2Mul_e2, v4F2Mul_e2, h11, Finsupp.single_add, Finsupp.single_add,
            Finsupp.single_add, h0_eq]
          abel_nf; simp [zmod2_two_eq_zero]
      · have hpos : 0 < iv' + 1 := Nat.succ_pos _
        have hpos2 : 0 < iv' + 2 := Nat.succ_pos _
        have hne0 : iv' + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [hpos, ↓reduceDIte, hne0, false_and, ↓reduceIte, add_zero, toAdd_ofAdd,
          Nat.add_sub_cancel]
        by_cases hj : iv' + 1 < n + 1
        · have hj' : iv' + 2 < n + 2 := by omega
          simp only [hj, ↓reduceDIte]
          rw [v4F2Mul_e1, v4F2Mul_e2, Finsupp.single_add, Finsupp.single_add, map_add, map_add,
            map_add, v4F2Homotopy_single, v4F2Homotopy_single, v4F2Homotopy_single,
            v4F2Homotopy_single]
          rcases zmod2_cases a with rfl | rfl
          · simp only [toAdd_ofAdd, h01, ↓reduceIte, zero_add, map_zero, Fin.succ_mk]
            by_cases hcond : iv' = 0 ∧ b = 1 <;>
              (simp only [hcond, ↓reduceIte, add_zero, zero_add]; abel_nf; simp [zmod2_two_eq_zero])
          · simp only [toAdd_ofAdd, h01, h11, ↓reduceIte, zero_add, Fin.succ_mk]
            rw [v4F2Diff_single]
            simp only [hpos2, ↓reduceDIte, Nat.add_sub_cancel, hj', v4F2Mul_e1, v4F2Mul_e2,
              zero_add, Finsupp.single_add]
            by_cases hcond : iv' = 0 ∧ b = 1 <;>
              (simp only [hcond, ↓reduceIte, add_zero, zero_add]; abel_nf; simp [zmod2_two_eq_zero])
        · have hj' : ¬ (iv' + 2 < n + 2) := by omega
          rw [dite_eq_right hj, add_zero, v4F2Mul_e1, Finsupp.single_add, map_add,
            v4F2Homotopy_single, v4F2Homotopy_single]
          rcases zmod2_cases a with rfl | rfl
          · simp only [toAdd_ofAdd, h01, ↓reduceIte, zero_add, map_zero, Fin.succ_mk]
            by_cases hcond : iv' = 0 ∧ b = 1
            · simp only [hcond, add_assoc, zmod2_add_self, add_zero]
            · simp [hcond]
          · simp only [toAdd_ofAdd, h01, h11, ↓reduceIte, zero_add, Fin.succ_mk]
            rw [v4F2Diff_single]
            simp only [hpos2, ↓reduceDIte, Nat.add_sub_cancel, hj', add_zero, v4F2Mul_e1, zero_add,
              Finsupp.single_add]
            by_cases hcond : iv' = 0 ∧ b = 1 <;>
              (simp only [hcond, ↓reduceIte, add_zero, zero_add]; abel_nf; simp [zmod2_two_eq_zero])
  exact LinearMap.congr_fun hEq x

/-- Explicit minimal free resolution of the trivial `𝔽₂[V₄]`-module with `n`-th term
`Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))`. -/
def v4F2Resolution :
    ProjectiveResolution (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) where
  complex := v4F2Complex
  projective n := (inferInstance : Projective (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))))
  π := (v4F2Complex.toSingle₀Equiv _).symm ⟨v4F2Aug, v4F2Diff_zero_comp_aug⟩
  quasiIso := {
    quasiIsoAt := fun m ↦ by
      rcases m with _ | m
      · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
        refine ⟨?_, (Rep.epi_iff_surjective _).2 fun r ↦
          ⟨Finsupp.single 0 (MonoidAlgebra.single 1 r), v4F2Aug_single 1 r⟩⟩
        apply (forget₂ _ (ModuleCat (ZMod 2))).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]; intro x hx; refine ⟨v4F2Homotopy 0 x, ?_⟩
        have h := v4F2Homotopy_zero x
        rw [(show v4F2Aug.hom x = 0 from hx), zero_smul, add_zero] at h
        exact (congrArg (fun f ↦ f.hom (v4F2Homotopy 0 x)) (v4F2Complex_d 0)).trans h
      · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
        apply (forget₂ _ (ModuleCat (ZMod 2))).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]; intro x hx; refine ⟨v4F2Homotopy (m + 1) x, ?_⟩
        have h := v4F2Homotopy_succ m x
        rw [(congrArg (fun f ↦ f.hom x) (v4F2Complex_d m)).symm.trans hx, map_zero, add_zero] at h
        exact (congrArg (fun f ↦ f.hom (v4F2Homotopy (m + 1) x)) (v4F2Complex_d (m + 1))).trans h }

private theorem v4F2Resolution_π_zero : v4F2Resolution.π.f 0 = v4F2Aug := rfl

private abbrev v4F2ZeroComplex : ChainComplex (ModuleCat (ZMod 2)) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of (ZMod 2) (Fin (n + 1) → ZMod 2)) (fun _ ↦ 0)
    (fun _ ↦ Limits.comp_zero)

private theorem v4F2ZeroComplex_d (n : ℕ) : v4F2ZeroComplex.d (n + 1) n = 0 := by
  dsimp only [v4F2ZeroComplex]; exact ChainComplex.of_d _ _ n

private def v4F2CoinvEquiv (n : ℕ) :
    (v4F2Complex.coinvariantsTensorObj
      (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2))).X n ≃ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
  (Rep.coinvariantsTensorFreeLEquiv
    (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) (Fin (n + 1))).trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin (n + 1)))

private theorem v4F2CoinvEquiv_mk (n : ℕ) (a : ZMod 2) (j : Fin (n + 1))
    (g : KleinFourProd) (r : ZMod 2) :
    v4F2CoinvEquiv n (Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2))
      (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))) a
      (Finsupp.single j (MonoidAlgebra.single g r))) = Pi.single j (r * a) := by
  ext i
  have h := congrArg (fun f ↦ f i)
    (Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single
      (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) a j g r)
  change ((Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)).coinvariantsTensorFreeToFinsupp
      (Fin (n + 1)) (Representation.Coinvariants.mk
        ((Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)).ρ.tprod
          (Representation.free (ZMod 2) KleinFourProd (Fin (n + 1))))
        (a ⊗ₜ[ZMod 2] Finsupp.single j (MonoidAlgebra.single g r)))) i =
    (Pi.single j (r * a) : Fin (n + 1) → ZMod 2) i
  rw [h, Finsupp.single_apply, Pi.single_apply]
  by_cases hij : j = i <;> simp [hij, eq_comm]

private def v4F2CoinvIso :
    v4F2Complex.coinvariantsTensorObj (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) ≅
      v4F2ZeroComplex :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (v4F2CoinvEquiv n).toModuleIso) <| by
    rintro i n ⟨rfl⟩
    refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext fun a ↦
      Finsupp.lhom_ext' fun j ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_)
    have hR : (v4F2ZeroComplex.d (n + 1) n).hom = 0 :=
      congrArg ModuleCat.Hom.hom (v4F2ZeroComplex_d n)
    let T := Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)
    let F (m : ℕ) := Rep.free (ZMod 2) KleinFourProd (Fin (m + 1))
    let x0 : F (n + 1) := Finsupp.single j (MonoidAlgebra.single g 1)
    change (v4F2ZeroComplex.d (n + 1) n).hom
        (v4F2CoinvEquiv (n + 1) (Rep.coinvariantsTensorMk T (F (n + 1)) a x0)) =
      v4F2CoinvEquiv n (((v4F2Complex.coinvariantsTensorObj T).d (n + 1) n).hom
        (Rep.coinvariantsTensorMk T (F (n + 1)) a x0))
    rw [hR, LinearMap.zero_apply]; symm
    have hd : ((v4F2Complex.coinvariantsTensorObj T).d (n + 1) n).hom
        (Rep.coinvariantsTensorMk T (F (n + 1)) a x0) =
        Rep.coinvariantsTensorMk T (F n) a ((v4F2Diff n).hom x0) := by
      simp [HomologicalComplex.coinvariantsTensorObj, v4F2Complex, F]
    rw [hd]; dsimp only [x0]; rw [v4F2Diff_single_mul, map_add, map_add]
    have hedge (h : KleinFourProd) (idx' : Fin (n + 1)) :
        v4F2CoinvEquiv n (Rep.coinvariantsTensorMk T (F n) a
          (Finsupp.single idx' (MonoidAlgebra.single g 1 *
            (MonoidAlgebra.single h 1 + MonoidAlgebra.single 1 1)))) = 0 := by
      rw [mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        Finsupp.single_add, map_add, map_add, v4F2CoinvEquiv_mk, v4F2CoinvEquiv_mk]
      ext t; simp only [Pi.add_apply, Pi.zero_apply, one_mul]
      exact zmod2_add_self _
    have hL0 : v4F2CoinvEquiv n (Rep.coinvariantsTensorMk T (F n) a
        (if hi : 0 < j.1 then Finsupp.single ⟨j.1 - 1, by omega⟩
          (MonoidAlgebra.single g 1 *
            (MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1)) else 0)) = 0 := by
      split_ifs
      · exact hedge _ _
      · rw [map_zero, map_zero]
    have hR0 : v4F2CoinvEquiv n (Rep.coinvariantsTensorMk T (F n) a
        (if hj : j.1 < n + 1 then Finsupp.single ⟨j.1, hj⟩
          (MonoidAlgebra.single g 1 *
            (MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1)) else 0)) = 0 := by
      split_ifs
      · exact hedge _ _
      · rw [map_zero, map_zero]
    rw [hL0, hR0, add_zero]

private theorem down_prev_nat (q : ℕ) : (ComplexShape.down ℕ).prev q = q + 1 :=
  (ComplexShape.down ℕ).prev_eq' rfl

private theorem down_next_nat : ∀ q : ℕ, (ComplexShape.down ℕ).next q = q - 1
  | 0 => (ComplexShape.down ℕ).next_eq_self' 0 fun _ hk ↦ by simp at hk
  | _ + 1 => (ComplexShape.down ℕ).next_eq' rfl

private theorem zeroComplex_sc_f (q : ℕ) : (v4F2ZeroComplex.sc' (q + 1) q (q - 1)).f = 0 :=
  v4F2ZeroComplex_d q

private theorem zeroComplex_sc_g : ∀ q : ℕ, (v4F2ZeroComplex.sc' (q + 1) q (q - 1)).g = 0
  | 0 => v4F2ZeroComplex.shape 0 0 (by decide)
  | q + 1 => v4F2ZeroComplex_d q

private def zeroComplexHomologyIso (q : ℕ) :
    v4F2ZeroComplex.homology q ≅ v4F2ZeroComplex.X q :=
  v4F2ZeroComplex.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros _ (zeroComplex_sc_f q) (zeroComplex_sc_g q)).homologyIso

private theorem zeroComplexHomologyIso_naturality {C : ChainComplex (ModuleCat (ZMod 2)) ℕ}
    {q : ℕ} (hfC : (C.sc' (q + 1) q (q - 1)).f = 0) (hgC : (C.sc' (q + 1) q (q - 1)).g = 0)
    (ψ : C ⟶ v4F2ZeroComplex) :
    HomologicalComplex.homologyMap ψ q ≫ (zeroComplexHomologyIso q).hom =
      (C.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q) ≪≫
        (ShortComplex.LeftHomologyData.ofZeros _ hfC hgC).homologyIso).hom ≫ ψ.f q := by
  let φ := (HomologicalComplex.shortComplexFunctor' _ _ (q + 1) q (q - 1)).map ψ
  let iZ1 := (v4F2ZeroComplex.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q)
    (down_next_nat q)).hom
  let iZ2 : (v4F2ZeroComplex.sc' (q + 1) q (q - 1)).homology ⟶ v4F2ZeroComplex.X q :=
    (ShortComplex.LeftHomologyData.ofZeros _ (zeroComplex_sc_f q)
      (zeroComplex_sc_g q)).homologyIso.hom
  let iC1 := (C.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q)).hom
  let iC2 : (C.sc' (q + 1) q (q - 1)).homology ⟶ C.X q :=
    (ShortComplex.LeftHomologyData.ofZeros _ hfC hgC).homologyIso.hom
  have h1 : HomologicalComplex.homologyMap ψ q ≫ iZ1 = iC1 ≫ ShortComplex.homologyMap φ :=
    HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom ψ (q + 1) q (q - 1)
      (down_prev_nat q) (down_next_nat q)
  have hcomm : ShortComplex.homologyMap φ ≫ iZ2 = iC2 ≫ ψ.f q :=
    (ShortComplex.LeftHomologyMapData.ofZeros φ hfC hgC
      (zeroComplex_sc_f q) (zeroComplex_sc_g q)).homologyMap_comm
  change HomologicalComplex.homologyMap ψ q ≫ (iZ1 ≫ iZ2) = (iC1 ≫ iC2) ≫ ψ.f q
  rw [← Category.assoc, h1, Category.assoc, hcomm, Category.assoc]

private def v4SigmaGen (n : ℕ) (i : Fin (n + 1)) :
    Rep.free (ZMod 2) KleinFourProd (Fin (n + 1)) :=
  ∑ j : Fin (n + 1),
    if i.1 + j.1 ≤ n then
      (Nat.choose (n - j.1) i.1 : ZMod 2) •
        Finsupp.single j (MonoidAlgebra.single (if Even j.1 then 1 else v4g₂') 1)
    else 0

private def v4SigmaLin (n : ℕ) :
    (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))) →ₗ[ZMod 2]
      (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))) :=
  Finsupp.linearCombination (ZMod 2) (fun x : Fin (n + 1) × KleinFourProd ↦
    (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ (v4SigmaAut x.2) (v4SigmaGen n x.1)) ∘ₗ
    (Finsupp.curryLinearEquiv (ZMod 2)).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (MonoidAlgebra.coeffLinearEquiv _).toLinearMap

private theorem v4SigmaLin_single (n : ℕ) (idx : Fin (n + 1)) (g : KleinFourProd) :
    v4SigmaLin n (Finsupp.single idx (MonoidAlgebra.single g 1)) =
      (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ (v4SigmaAut g) (v4SigmaGen n idx) := by
  simp [v4SigmaLin]

private def v4SigmaComp (n : ℕ) :
    Rep.free (ZMod 2) KleinFourProd (Fin (n + 1)) ⟶
      Rep.res v4SigmaAut.toMonoidHom (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))) :=
  Rep.ofHom
    { toLinearMap := v4SigmaLin n
      isIntertwining' := fun h ↦
        Finsupp.lhom_ext' fun idx ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
          let F := Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))
          have h1 : (F.ρ h) (Finsupp.single idx (MonoidAlgebra.single g 1)) =
              Finsupp.single idx (MonoidAlgebra.single (h * g) 1) := by
            rw [v4F2Free_ρ_single, MonoidAlgebra.single_mul_single, mul_one]
          change v4SigmaLin n (F.ρ h (Finsupp.single idx (MonoidAlgebra.single g 1))) =
            F.ρ (v4SigmaAut h) (v4SigmaLin n (Finsupp.single idx (MonoidAlgebra.single g 1)))
          rw [h1, v4SigmaLin_single, v4SigmaLin_single, map_mul, map_mul]; rfl }

private theorem v4SigmaComp_single (m : ℕ) (idx : Fin (m + 1)) (g : KleinFourProd) :
    (v4SigmaComp m).hom (Finsupp.single idx (MonoidAlgebra.single g 1)) =
      (Rep.free (ZMod 2) KleinFourProd (Fin (m + 1))).ρ (v4SigmaAut g) (v4SigmaGen m idx) :=
  v4SigmaLin_single m idx g

private theorem v4SigmaChainMap_comm (n : ℕ) :
    v4SigmaComp (n + 1) ≫ (Rep.resFunctor v4SigmaAut.toMonoidHom).map (v4F2Diff n) =
      v4F2Diff n ≫ v4SigmaComp n := by
  refine Rep.free_ext (ZMod 2) KleinFourProd _ _ _ fun i ↦ ?_
  let F (m : ℕ) := Rep.free (ZMod 2) KleinFourProd (Fin (m + 1))
  change (v4F2Diff n).hom ((v4SigmaComp (n + 1)).hom
      (Finsupp.single i (MonoidAlgebra.single 1 1))) =
    (v4SigmaComp n).hom ((v4F2Diff n).hom (Finsupp.single i (MonoidAlgebra.single 1 1)))
  rw [v4SigmaComp_single, map_one, show (F (n + 1)).ρ 1 (v4SigmaGen (n + 1) i) =
    v4SigmaGen (n + 1) i by simp [F], v4F2Diff_single]
  let e1 : MonoidAlgebra (ZMod 2) KleinFourProd :=
    MonoidAlgebra.single v4g₁' 1 + MonoidAlgebra.single 1 1
  let e2 : MonoidAlgebra (ZMod 2) KleinFourProd :=
    MonoidAlgebra.single v4g₂' 1 + MonoidAlgebra.single 1 1
  let e3 : MonoidAlgebra (ZMod 2) KleinFourProd :=
    MonoidAlgebra.single v4g₃' 1 + MonoidAlgebra.single 1 1
  let u (m : ℕ) : KleinFourProd := if Even m then 1 else v4g₂'
  have h1mul (x : MonoidAlgebra (ZMod 2) KleinFourProd) :
      MonoidAlgebra.single (1 : KleinFourProd) (1 : ZMod 2) * x = x := one_mul x
  rw [h1mul, h1mul, map_add]; dsimp only [v4SigmaGen]; rw [map_sum]
  have hRHS_part (idx : Fin (n + 1)) (g : KleinFourProd) :
      (v4SigmaComp n).hom (Finsupp.single idx
          (MonoidAlgebra.single g 1 + MonoidAlgebra.single 1 1)) =
        ∑ m : Fin (n + 1), if idx.1 + m.1 ≤ n then
          (Nat.choose (n - m.1) idx.1 : ZMod 2) • Finsupp.single m
            ((MonoidAlgebra.single (v4SigmaAut g) 1 + MonoidAlgebra.single 1 1) *
              MonoidAlgebra.single (u m.1) 1) else 0 := by
    rw [Finsupp.single_add, map_add, v4SigmaComp_single, v4SigmaComp_single, map_one,
      show (F n).ρ 1 (v4SigmaGen n idx) = v4SigmaGen n idx by simp [F]]
    dsimp only [v4SigmaGen]; rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hle : idx.1 + m.1 ≤ n
    · simp only [hle, ↓reduceIte, map_smul]
      rw [v4F2Free_ρ_single, ← smul_add, ← Finsupp.single_add, add_mul, h1mul]
    · simp only [hle, ↓reduceIte, map_zero, add_zero]
  refine Finsupp.ext fun m ↦ ?_
  have hsum_app {ι : Type} (f : ι → Fin (n + 1) →₀ MonoidAlgebra (ZMod 2) KleinFourProd)
      (s : Finset ι) : (∑ x ∈ s, f x) m = ∑ x ∈ s, f x m :=
    map_sum (Finsupp.applyAddHom m) f s
  rw [hsum_app, Finsupp.add_apply]
  have hLHS_m : (∑ j : Fin (n + 2), ((v4F2Diff n).hom (if i.1 + j.1 ≤ n + 1 then
      (Nat.choose (n + 1 - j.1) i.1 : ZMod 2) •
        Finsupp.single j (MonoidAlgebra.single (u j.1) 1) else 0)) m) =
      (if i.1 + (m.1 + 1) ≤ n + 1 then
        (Nat.choose (n - m.1) i.1 : ZMod 2) • (MonoidAlgebra.single (u (m.1 + 1)) 1 * e1) else 0) +
      (if i.1 + m.1 ≤ n + 1 then
        (Nat.choose (n + 1 - m.1) i.1 : ZMod 2) •
          (MonoidAlgebra.single (u m.1) 1 * e2) else 0) := by
    have hterm (j : Fin (n + 2)) :
        ((v4F2Diff n).hom (if i.1 + j.1 ≤ n + 1 then (Nat.choose (n + 1 - j.1) i.1 : ZMod 2) •
            Finsupp.single j (MonoidAlgebra.single (u j.1) 1) else 0)) m =
        (if i.1 + j.1 ≤ n + 1 ∧ 0 < j.1 ∧ j.1 - 1 = m.1 then
          (Nat.choose (n + 1 - j.1) i.1 : ZMod 2) • (MonoidAlgebra.single (u j.1) 1 * e1) else 0) +
        (if i.1 + j.1 ≤ n + 1 ∧ j.1 < n + 1 ∧ j.1 = m.1 then
          (Nat.choose (n + 1 - j.1) i.1 : ZMod 2) •
            (MonoidAlgebra.single (u j.1) 1 * e2) else 0) := by
      by_cases hij : i.1 + j.1 ≤ n + 1
      · rw [ite_eq_left hij, map_smul, v4F2Diff_single_mul, smul_add, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.smul_apply]; congr 1
        · by_cases hpos : 0 < j.1
          · rw [dite_eq_left hpos]; by_cases hm : j.1 - 1 = m.1
            · rw [ite_eq_left ⟨hij, hpos, hm⟩,
                show (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) = m by ext; exact hm,
                Finsupp.single_eq_same]
            · rw [ite_eq_right (by tauto),
                Finsupp.single_eq_of_ne fun h ↦ hm (congrArg Fin.val h).symm, smul_zero]
          · rw [dite_eq_right hpos, ite_eq_right (by tauto)]; simp
        · by_cases hlt : j.1 < n + 1
          · rw [dite_eq_left hlt]; by_cases hm : j.1 = m.1
            · rw [ite_eq_left ⟨hij, hlt, hm⟩,
                show (⟨j.1, hlt⟩ : Fin (n + 1)) = m by ext; exact hm, Finsupp.single_eq_same]
            · rw [ite_eq_right (by tauto),
                Finsupp.single_eq_of_ne fun h ↦ hm (congrArg Fin.val h).symm, smul_zero]
          · rw [dite_eq_right hlt, ite_eq_right (by tauto)]; simp
      · rw [ite_eq_right hij, map_zero, Finsupp.zero_apply, ite_eq_right (by tauto),
          ite_eq_right (by tauto), add_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single m.succ]
      · simp
      · intro b _ hb; rw [ite_eq_right]; rintro ⟨_, _, hbm⟩; exact hb (Fin.ext (by simp; omega))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single m.castSucc]
      · simp [m.2]
      · intro b _ hb; rw [ite_eq_right]; rintro ⟨_, _, hbm⟩; exact hb (Fin.ext hbm)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hLHS_m]
  have hsg1 : v4SigmaAut v4g₁' = v4g₂' := by decide
  have hsg2 : v4SigmaAut v4g₂' = v4g₃' := by decide
  have hR1 : ((v4SigmaComp n).hom (if hi : 0 < i.1 then
      Finsupp.single ⟨i.1 - 1, by omega⟩ e1 else 0)) m =
      if 0 < i.1 ∧ i.1 - 1 + m.1 ≤ n then
        (Nat.choose (n - m.1) (i.1 - 1) : ZMod 2) •
          (e2 * MonoidAlgebra.single (u m.1) 1) else 0 := by
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi]; dsimp only [e1]; rw [hRHS_part, hsg1, hsum_app, Finset.sum_eq_single m]
      · by_cases hle : i.1 - 1 + m.1 ≤ n <;> simp [hi, hle, e2]
      · intro b _ hb; split_ifs
        · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hb.symm, smul_zero]
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hi, map_zero, Finsupp.zero_apply, ite_eq_right (by tauto)]
  have hR2 : ((v4SigmaComp n).hom (if hj : i.1 < n + 1 then
      Finsupp.single ⟨i.1, hj⟩ e2 else 0)) m =
      if i.1 < n + 1 ∧ i.1 + m.1 ≤ n then
        (Nat.choose (n - m.1) i.1 : ZMod 2) • (e3 * MonoidAlgebra.single (u m.1) 1) else 0 := by
    by_cases hj : i.1 < n + 1
    · rw [dite_eq_left hj]; dsimp only [e2]; rw [hRHS_part, hsg2, hsum_app, Finset.sum_eq_single m]
      · by_cases hle : i.1 + m.1 ≤ n <;> simp [hj, hle, e3]
      · intro b _ hb; split_ifs
        · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hb.symm, smul_zero]
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj, map_zero, Finsupp.zero_apply, ite_eq_right (by tauto)]
  rw [hR1, hR2]
  have hu_e12 : MonoidAlgebra.single (u (m.1 + 1)) 1 * e1 +
      MonoidAlgebra.single (u m.1) 1 * e2 = e3 * MonoidAlgebra.single (u m.1) 1 := by
    have h12 : v4g₂' * v4g₁' = v4g₃' := by decide
    have h22 : v4g₂' * v4g₂' = 1 := by decide
    have h32 : v4g₃' * v4g₂' = v4g₁' := by decide
    have h2zero : (2 : ZMod 2) = 0 := rfl
    by_cases hm_ev : Even m.1
    · have hm_succ : ¬ Even (m.1 + 1) := by rwa [Nat.even_add_one, not_not]
      dsimp only [u, e1, e2, e3]; rw [ite_eq_left hm_ev, ite_eq_right hm_succ]
      simp only [mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul, h12]
      abel_nf; simp [h2zero]
    · have hm_succ : Even (m.1 + 1) := by rwa [Nat.even_add_one]
      dsimp only [u, e1, e2, e3]; rw [ite_eq_right hm_ev, ite_eq_left hm_succ]
      simp only [mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul, h22, h32]
      abel_nf; simp [h2zero]
  have hu_e2_comm : MonoidAlgebra.single (u m.1) 1 * e2 = e2 * MonoidAlgebra.single (u m.1) 1 :=
    mul_comm _ _
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi_pos
  · have hi0' : i.1 = 0 := hi0.symm
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨by omega, by omega⟩, zero_add, hi0', Nat.choose_zero_right,
      Nat.choose_zero_right, Nat.cast_one, one_smul, one_smul, one_smul]
    exact hu_e12
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = k + 1 := ⟨i.1 - 1, by omega⟩
    by_cases hgt : n + 1 < i.1 + m.1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), add_zero]
    · by_cases heq : i.1 + m.1 = n + 1
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left ⟨hi_pos, by omega⟩,
          ite_eq_right (by omega), zero_add, add_zero, hk, Nat.add_sub_cancel,
          show n + 1 - m.1 = k + 1 by omega, show n - m.1 = k by omega, Nat.choose_self,
          Nat.choose_self, Nat.cast_one, one_smul, one_smul, hu_e2_comm]
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left ⟨hi_pos, by omega⟩,
          ite_eq_left ⟨by omega, by omega⟩, hk, Nat.add_sub_cancel,
          show (Nat.choose (n + 1 - m.1) (k + 1) : ZMod 2) =
            (Nat.choose (n - m.1) k : ZMod 2) + (Nat.choose (n - m.1) (k + 1) : ZMod 2) by
            rw [show n + 1 - m.1 = (n - m.1) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add],
          add_smul, add_left_comm, ← smul_add, hu_e12, hu_e2_comm, add_comm]

/-- Explicit chain map on `v4F2Resolution` lifting the order-3 automorphism `v4SigmaAut` of
`KleinFourProd`. -/
def v4SigmaChainMap :
    v4F2Resolution.complex ⟶
      ((Rep.resFunctor v4SigmaAut.toMonoidHom).mapHomologicalComplex _).obj
        v4F2Resolution.complex where
  f := v4SigmaComp
  comm' := by
    rintro m n ⟨rfl⟩
    change v4SigmaComp (n + 1) ≫
        (Rep.resFunctor v4SigmaAut.toMonoidHom).map (v4F2Complex.d (n + 1) n) =
      v4F2Complex.d (n + 1) n ≫ v4SigmaComp n
    rw [v4F2Complex_d]; exact v4SigmaChainMap_comm n

private theorem v4SigmaChainMap_aug :
    v4SigmaChainMap.f 0 ≫ (Rep.resFunctor v4SigmaAut.toMonoidHom).map (v4F2Resolution.π.f 0) =
      v4F2Resolution.π.f 0 := by
  refine Rep.free_ext (ZMod 2) KleinFourProd _ _ _ fun i ↦ ?_
  fin_cases i
  change (v4F2Resolution.π.f 0).hom ((v4SigmaComp 0).hom
      (Finsupp.single 0 (MonoidAlgebra.single 1 1))) =
    (v4F2Resolution.π.f 0).hom (Finsupp.single 0 (MonoidAlgebra.single 1 1))
  rw [v4SigmaComp_single, map_one,
    show (Rep.free (ZMod 2) KleinFourProd (Fin 1)).ρ 1 (v4SigmaGen 0 0) =
      Finsupp.single 0 (MonoidAlgebra.single 1 1) by simp [v4SigmaGen]]

/-- The `(q + 1) × (q + 1)` matrix over `𝔽₂` giving the action of `v4SigmaAut` on `H_q(V₄; 𝔽₂)` in
the resolution basis, with `(j, i)`-entry `C(q - j, i) mod 2` for `i + j ≤ q` and `0` otherwise. -/
def v4SigmaMatrix (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) (ZMod 2) :=
  Matrix.of fun j i ↦ if i.1 + j.1 ≤ q then (Nat.choose (q - j.1) i.1 : ZMod 2) else 0

theorem v4SigmaMatrix_def (q : ℕ) :
    v4SigmaMatrix q =
      Matrix.of fun j i ↦ if i.1 + j.1 ≤ q then (Nat.choose (q - j.1) i.1 : ZMod 2) else 0 := by
  rfl

@[simp, grind =]
theorem v4SigmaMatrix_apply (q : ℕ) (j i : Fin (q + 1)) :
    v4SigmaMatrix q j i = if i.1 + j.1 ≤ q then (Nat.choose (q - j.1) i.1 : ZMod 2) else 0 := by
  rfl

/-- Explicit `𝔽₂`-linear isomorphism `H_q(V₄; 𝔽₂) ≃ₗ[ZMod 2] (Fin (q + 1) → ZMod 2)` induced by
`v4F2Resolution`. -/
def v4F2HomologyEquiv (q : ℕ) :
    groupHomology (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) q ≃ₗ[ZMod 2]
      (Fin (q + 1) → ZMod 2) :=
  (groupHomologyIso (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) q v4F2Resolution ≪≫
    HomologicalComplex.homologyMapIso v4F2CoinvIso q ≪≫
    zeroComplexHomologyIso q).toLinearEquiv

/-- Under `v4F2HomologyEquiv q`, the induced action of the order-3 automorphism `v4SigmaAut` on
`H_q(V₄; 𝔽₂)` is left multiplication by `v4SigmaMatrix q`. -/
theorem v4F2HomologyEquiv_sigma (q : ℕ)
    (x : groupHomology (Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)) q) :
    v4F2HomologyEquiv q
        ((groupHomology.map v4SigmaAut.toMonoidHom
          (trivialResHom (k := ZMod 2) v4SigmaAut.toMonoidHom (ZMod 2)) q) x) =
      (v4SigmaMatrix q).mulVecLin (v4F2HomologyEquiv q x) := by
  let T := Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)
  let φ := trivialResHom (k := ZMod 2) v4SigmaAut.toMonoidHom (ZMod 2)
  let ψ0 : v4F2Resolution.complex.coinvariantsTensorObj T ⟶
      v4F2Resolution.complex.coinvariantsTensorObj T :=
    v4SigmaAut.toMonoidHom.coinvariantsTensorChainMap φ v4SigmaChainMap
  let cIso : v4F2Resolution.complex.coinvariantsTensorObj T ≅ v4F2ZeroComplex := v4F2CoinvIso
  let ψ : v4F2ZeroComplex ⟶ v4F2ZeroComplex := cIso.inv ≫ ψ0 ≫ cIso.hom
  have hnat1 := MonoidHom.groupHomologyIso_hom_naturality v4SigmaAut.toMonoidHom φ
    v4F2Resolution v4F2Resolution v4SigmaChainMap v4SigmaChainMap_aug q
  have hnat2 : HomologicalComplex.homologyMap ψ0 q ≫
      HomologicalComplex.homologyMap cIso.hom q =
      HomologicalComplex.homologyMap cIso.hom q ≫ HomologicalComplex.homologyMap ψ q := by
    change (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) _ q).map ψ0 ≫
        (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) _ q).map cIso.hom =
      (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) _ q).map cIso.hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) _ q).map ψ
    rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    simp [ψ]
  have hnat3 := zeroComplexHomologyIso_naturality (zeroComplex_sc_f q) (zeroComplex_sc_g q) ψ
  have hψf : (ψ.f q).hom = (v4SigmaMatrix q).mulVecLin := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    have hv : v = ∑ i : Fin (q + 1), v i • Pi.single i (1 : ZMod 2) := by
      ext m; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]; congr 1
    let Fq := Rep.free (ZMod 2) KleinFourProd (Fin (q + 1))
    have hinv_mk : (cIso.inv.f q).hom (Pi.single i (1 : ZMod 2)) =
        Rep.coinvariantsTensorMk T Fq 1 (Finsupp.single i (MonoidAlgebra.single 1 1)) := by
      apply (v4F2CoinvEquiv q).injective
      have happ : v4F2CoinvEquiv q ((cIso.inv.f q).hom (Pi.single i (1 : ZMod 2))) =
          Pi.single i (1 : ZMod 2) := (v4F2CoinvEquiv q).apply_symm_apply _
      rw [happ, v4F2CoinvEquiv_mk, mul_one]
    have hRHS_ij : (v4SigmaMatrix q).mulVecLin (Pi.single i (1 : ZMod 2)) j =
        v4SigmaMatrix q j i := by
      change (∑ b : Fin (q + 1), v4SigmaMatrix q j b *
        (Pi.single i (1 : ZMod 2) : Fin (q + 1) → ZMod 2) b) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hRHS_ij]
    change (v4F2CoinvEquiv q ((ψ0.f q).hom ((cIso.inv.f q).hom (Pi.single i 1)))) j = _
    rw [hinv_mk]
    have hψ0_mk : (ψ0.f q).hom
        (Rep.coinvariantsTensorMk T Fq 1
          (Finsupp.single i (MonoidAlgebra.single 1 1))) =
        Rep.coinvariantsTensorMk T Fq (φ.hom 1)
          ((v4SigmaComp q).hom (Finsupp.single i (MonoidAlgebra.single 1 1))) :=
      MonoidHom.coinvariantsTensorChainMap_f_mk v4SigmaAut.toMonoidHom φ v4SigmaChainMap q 1 _
    rw [hψ0_mk, show φ.hom (1 : ZMod 2) = 1 from trivialResHom_hom_apply _ (ZMod 2) 1,
      show ((v4SigmaComp q).hom (Finsupp.single i (MonoidAlgebra.single 1 1)) : Fq) =
        ∑ m : Fin (q + 1),
          if i.1 + m.1 ≤ q then
            (Nat.choose (q - m.1) i.1 : ZMod 2) •
              (Finsupp.single m (MonoidAlgebra.single (if Even m.1 then 1 else v4g₂') 1) : Fq)
          else 0 by
        rw [v4SigmaComp_single, map_one]
        simp [v4SigmaGen]]
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · by_cases hle : i.1 + j.1 ≤ q
      · rw [ite_eq_left hle, map_smul, map_smul, v4F2CoinvEquiv_mk, mul_one, Pi.smul_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one]; simp [v4SigmaMatrix, hle]
      · rw [ite_eq_right hle, map_zero, map_zero, Pi.zero_apply]; simp [v4SigmaMatrix, hle]
    · intro b _ hb; by_cases hle : i.1 + b.1 ≤ q
      · rw [ite_eq_left hle, map_smul, map_smul, v4F2CoinvEquiv_mk, mul_one, Pi.smul_apply,
          Pi.single_eq_of_ne hb.symm, smul_zero]
      · rw [ite_eq_right hle, map_zero, map_zero, Pi.zero_apply]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let hIso := (groupHomologyIso T q v4F2Resolution ≪≫
    HomologicalComplex.homologyMapIso cIso q ≪≫ zeroComplexHomologyIso q).hom
  have htot : groupHomology.map v4SigmaAut.toMonoidHom φ q ≫ hIso = hIso ≫ ψ.f q := by
    let g1 := (groupHomologyIso T q v4F2Resolution).hom
    let g2 : (v4F2Resolution.complex.coinvariantsTensorObj T).homology q ⟶
        v4F2ZeroComplex.homology q := HomologicalComplex.homologyMap cIso.hom q
    let g3 := (zeroComplexHomologyIso q).hom
    change groupHomology.map v4SigmaAut.toMonoidHom φ q ≫ (g1 ≫ g2 ≫ g3) =
      (g1 ≫ g2 ≫ g3) ≫ ψ.f q
    rw [← Category.assoc (groupHomology.map v4SigmaAut.toMonoidHom φ q) g1, hnat1,
      Category.assoc g1, ← Category.assoc (HomologicalComplex.homologyMap ψ0 q) g2 g3,
      hnat2, Category.assoc g2, hnat3]
    simp only [Category.assoc]; rfl
  have happ := ConcreteCategory.congr_hom htot x
  have hlhs : v4F2HomologyEquiv q ((groupHomology.map v4SigmaAut.toMonoidHom φ q) x) =
      (groupHomology.map v4SigmaAut.toMonoidHom φ q ≫ hIso) x := rfl
  have hrhs : (v4SigmaMatrix q).mulVecLin (v4F2HomologyEquiv q x) = (hIso ≫ ψ.f q) x := by
    rw [← hψf]; rfl
  exact hlhs.trans (happ.trans hrhs.symm)

/-- Every element of `CyclicTwo` lies in the cyclic subgroup generated by
`Multiplicative.ofAdd (1 : ZMod 2)`. -/
theorem cyclicTwo_mem_zpowers : ∀ x : CyclicTwo,
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2)) := fun x ↦ by
  rcases cyclicTwo_eq_one_or x with rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

private theorem cyclicTwoResF2_d_one (n : ℕ) :
    ((Rep.FiniteCyclicGroup.resolution (ZMod 2)
        (Multiplicative.ofAdd (1 : ZMod 2)) cyclicTwo_mem_zpowers).complex.d (n + 1) n).hom
      (MonoidAlgebra.single (1 : CyclicTwo) (1 : ZMod 2) :
        Rep.leftRegular (ZMod 2) CyclicTwo) =
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 2) +
      MonoidAlgebra.single 1 1 : Rep.leftRegular (ZMod 2) CyclicTwo) := by
  let c2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
  let P := Rep.FiniteCyclicGroup.resolution (ZMod 2) c2 cyclicTwo_mem_zpowers
  by_cases he : Even (n + 1)
  · have hd : P.complex.d (n + 1) n = (Rep.leftRegular (ZMod 2) CyclicTwo).norm.asHom := by
      change ((Rep.FiniteCyclicGroup.chainComplexFunctor (ZMod 2) c2).obj _).d (n + 1) n = _
      simp only [Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, ite_true, he]; rfl
    change (P.complex.d (n + 1) n).hom (MonoidAlgebra.single 1 1) = _; rw [hd]
    change (∑ x : CyclicTwo,
        (Representation.ofMulAction (ZMod 2) CyclicTwo CyclicTwo) x (MonoidAlgebra.single 1 1)) = _
    rw [show (Finset.univ : Finset CyclicTwo) = {1, c2} by decide, Finset.sum_pair (by decide)]
    simp only [Representation.ofMulAction_single, smul_eq_mul, mul_one]; exact add_comm _ _
  · have hd : P.complex.d (n + 1) n =
        Rep.applyAsHom (Rep.leftRegular (ZMod 2) CyclicTwo) c2 -
          𝟙 (Rep.leftRegular (ZMod 2) CyclicTwo) := by
      change ((Rep.FiniteCyclicGroup.chainComplexFunctor (ZMod 2) c2).obj _).d (n + 1) n = _
      simp only [Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, ite_true, he, ite_false]; rfl
    change (P.complex.d (n + 1) n).hom (MonoidAlgebra.single 1 1) = _; rw [hd]
    change (Representation.ofMulAction (ZMod 2) CyclicTwo CyclicTwo c2)
        (MonoidAlgebra.single 1 1) - MonoidAlgebra.single 1 1 = _
    rw [Representation.ofMulAction_single, smul_eq_mul, mul_one, sub_eq_add_neg]; congr 1
    exact (eq_neg_iff_add_eq_zero.2
      (zmod2_add_self (MonoidAlgebra.single (1 : CyclicTwo) (1 : ZMod 2)))).symm

/-- Explicit chain map from the periodic `𝔽₂[C₂]`-resolution to `v4F2Resolution` lifting the
canonical inclusion `kleinFourIncl₁ : C₂ →* V₄`. -/
def v4Incl₁F2ChainMap :
    (Rep.FiniteCyclicGroup.resolution (ZMod 2)
      (Multiplicative.ofAdd (1 : ZMod 2)) cyclicTwo_mem_zpowers).complex ⟶
      ((Rep.resFunctor kleinFourIncl₁).mapHomologicalComplex _).obj v4F2Resolution.complex where
  f n := (Rep.leftRegularHomEquiv _).symm (Finsupp.single ⟨n, by omega⟩ (MonoidAlgebra.single 1 1))
  comm' := by
    rintro m n ⟨rfl⟩
    let c2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
    let P := Rep.FiniteCyclicGroup.resolution (ZMod 2) c2 cyclicTwo_mem_zpowers
    refine (Rep.leftRegularHomEquiv _).injective ?_
    let fn : Rep.leftRegular (ZMod 2) CyclicTwo ⟶
        Rep.res kleinFourIncl₁ (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))) :=
      (Rep.leftRegularHomEquiv _).symm (Finsupp.single ⟨n, by omega⟩ (MonoidAlgebra.single 1 1))
    let fn1 : Rep.leftRegular (ZMod 2) CyclicTwo ⟶
        Rep.res kleinFourIncl₁ (Rep.free (ZMod 2) KleinFourProd (Fin (n + 2))) :=
      (Rep.leftRegularHomEquiv _).symm (Finsupp.single ⟨n + 1, by omega⟩ (MonoidAlgebra.single 1 1))
    have h1 : (MonoidAlgebra.single c2 (1 : ZMod 2) : Rep.leftRegular (ZMod 2) CyclicTwo) =
        (Rep.leftRegular (ZMod 2) CyclicTwo).ρ c2 (MonoidAlgebra.single 1 1) := by
      simp [Rep.leftRegular, Representation.ofMulAction_single]
    have hinter : fn.hom ((Rep.leftRegular (ZMod 2) CyclicTwo).ρ c2 (MonoidAlgebra.single 1 1)) =
        (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ v4g₁'
          (fn.hom (MonoidAlgebra.single 1 1)) := by
      simpa [kleinFourIncl₁_apply, v4g₁', c2] using
        Rep.hom_comm_apply fn c2 (MonoidAlgebra.single 1 1 : Rep.leftRegular (ZMod 2) CyclicTwo)
    have hL_apply : fn.hom ((P.complex.d (n + 1) n).hom
        (MonoidAlgebra.single 1 1 : Rep.leftRegular (ZMod 2) CyclicTwo)) =
        (Rep.free (ZMod 2) KleinFourProd (Fin (n + 1))).ρ v4g₁'
          (fn.hom (MonoidAlgebra.single 1 1)) + fn.hom (MonoidAlgebra.single 1 1) := by
      rw [cyclicTwoResF2_d_one n, map_add, h1, hinter]
    have hfn_one : fn.hom (MonoidAlgebra.single 1 1) =
        Finsupp.single ⟨n, by omega⟩ (MonoidAlgebra.single 1 1) := by
      dsimp only [fn]; rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
    have hfn1_one : fn1.hom (MonoidAlgebra.single 1 1) =
        Finsupp.single ⟨n + 1, by omega⟩ (MonoidAlgebra.single 1 1) := by
      dsimp only [fn1]; rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
    change ((v4F2Complex.d (n + 1) n).hom) (fn1.hom (MonoidAlgebra.single 1 1)) =
      fn.hom ((P.complex.d (n + 1) n).hom
        (MonoidAlgebra.single 1 1 : Rep.leftRegular (ZMod 2) CyclicTwo))
    rw [v4F2Complex_d, hL_apply, hfn_one, hfn1_one, v4F2Diff_single, v4F2Free_ρ_single]
    simp [Finsupp.single_add, mul_add, MonoidAlgebra.single_mul_single]

private theorem v4Incl₁F2ChainMap_aug :
    v4Incl₁F2ChainMap.f 0 ≫ (Rep.resFunctor kleinFourIncl₁).map (v4F2Resolution.π.f 0) =
      (Rep.FiniteCyclicGroup.resolution (ZMod 2)
        (Multiplicative.ofAdd (1 : ZMod 2)) cyclicTwo_mem_zpowers).π.f 0 := by
  refine (Rep.leftRegularHomEquiv _).injective ?_
  have hR : (Rep.leftRegularHomEquiv _)
      ((Rep.FiniteCyclicGroup.resolution (ZMod 2)
        (Multiplicative.ofAdd (1 : ZMod 2)) cyclicTwo_mem_zpowers).π.f 0) = (1 : ZMod 2) := by
    change ((Rep.trivial (ZMod 2) CyclicTwo (ZMod 2)).leftRegularHom (1 : ZMod 2)).hom
      (MonoidAlgebra.single 1 1) = 1; simp
  have h1 : ((v4Incl₁F2ChainMap.f 0).hom
      (MonoidAlgebra.single 1 1 : Rep.leftRegular (ZMod 2) CyclicTwo)) =
      Finsupp.single 0 (MonoidAlgebra.single 1 1) := by
    change ((Rep.leftRegularHomEquiv
        (Rep.res kleinFourIncl₁ (Rep.free (ZMod 2) KleinFourProd (Fin 1)))).symm
      (Finsupp.single 0 (MonoidAlgebra.single 1 1))).hom (MonoidAlgebra.single 1 1) = _
    rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
  have hL : (Rep.leftRegularHomEquiv _)
      (v4Incl₁F2ChainMap.f 0 ≫ (Rep.resFunctor kleinFourIncl₁).map (v4F2Resolution.π.f 0)) =
      v4F2Aug.hom ((v4Incl₁F2ChainMap.f 0).hom
        (MonoidAlgebra.single 1 1 : Rep.leftRegular (ZMod 2) CyclicTwo)) := by
    rw [v4F2Resolution_π_zero]; rfl
  exact hL.trans ((congrArg v4F2Aug.hom h1).trans ((v4F2Aug_single 1 1).trans hR.symm))

private theorem cyclicTwoCoinvF2_d (m : ℕ) :
    (((Rep.FiniteCyclicGroup.resolution (ZMod 2)
        (Multiplicative.ofAdd (1 : ZMod 2)) cyclicTwo_mem_zpowers).complex).coinvariantsTensorObj
      (Rep.trivial (ZMod 2) CyclicTwo (ZMod 2))).d (m + 1) m = 0 := by
  let c2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
  let P := Rep.FiniteCyclicGroup.resolution (ZMod 2) c2 cyclicTwo_mem_zpowers
  let T_c2 := Rep.trivial (ZMod 2) CyclicTwo (ZMod 2)
  let L := Rep.leftRegular (ZMod 2) CyclicTwo
  refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext fun a ↦
    MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_)
  have hmk (h : CyclicTwo) : Rep.coinvariantsTensorMk T_c2 L a (MonoidAlgebra.single h 1) =
      Rep.coinvariantsTensorMk T_c2 L a (MonoidAlgebra.single 1 1) := by
    rw [Rep.coinvariantsTensorMk_apply, Rep.coinvariantsTensorMk_apply,
      show a ⊗ₜ[ZMod 2] MonoidAlgebra.single h 1 =
        (T_c2 ⊗ L).ρ h (a ⊗ₜ[ZMod 2] MonoidAlgebra.single 1 1) by
        simp [T_c2, L, Rep.leftRegular, Representation.ofMulAction_single]]
    exact Representation.Coinvariants.mk_self_apply _ h _
  have hd_g : (P.complex.d (m + 1) m).hom (MonoidAlgebra.single g (1 : ZMod 2) : L) =
      (MonoidAlgebra.single (g * c2) 1 + MonoidAlgebra.single g 1 : L) := by
    have hsg : (MonoidAlgebra.single g (1 : ZMod 2) : L) = L.ρ g (MonoidAlgebra.single 1 1) := by
      simp [L, Rep.leftRegular, Representation.ofMulAction_single]
    have hinter := Rep.hom_comm_apply (P.complex.d (m + 1) m) g (MonoidAlgebra.single 1 1 : L)
    change (P.complex.d (m + 1) m).hom (MonoidAlgebra.single g 1 : L) = _
    rw [hsg]; refine hinter.trans ?_
    change L.ρ g ((P.complex.d (m + 1) m).hom (MonoidAlgebra.single 1 1 : L)) = _
    rw [cyclicTwoResF2_d_one m, map_add]
    simp [L, c2, Rep.leftRegular, Representation.ofMulAction_single]
  change Rep.coinvariantsTensorMk T_c2 L a
      ((P.complex.d (m + 1) m).hom (MonoidAlgebra.single g 1 : L)) = 0
  rw [hd_g, LinearMap.map_add, hmk (g * c2), hmk g]
  exact zmod2_add_self _

/-- In every degree `q`, the map on mod-2 homology induced by `kleinFourIncl₁ : C₂ →* V₄` hits the
top basis vector `Pi.single ⟨q, _⟩ 1` under `v4F2HomologyEquiv q`. -/
theorem map_kleinFourIncl₁_f2 (q : ℕ) :
    ∃ x₀ : groupHomology (Rep.trivial (ZMod 2) CyclicTwo (ZMod 2)) q,
      v4F2HomologyEquiv q
          (groupHomology.map kleinFourIncl₁
            (trivialResHom (k := ZMod 2) kleinFourIncl₁ (ZMod 2)) q x₀) =
        Pi.single ⟨q, Nat.lt_succ_self q⟩ (1 : ZMod 2) := by
  let P := Rep.FiniteCyclicGroup.resolution (ZMod 2)
    (Multiplicative.ofAdd (1 : ZMod 2)) cyclicTwo_mem_zpowers
  let T_c2 := Rep.trivial (ZMod 2) CyclicTwo (ZMod 2)
  let T_v4 := Rep.trivial (ZMod 2) KleinFourProd (ZMod 2)
  let φ := trivialResHom (k := ZMod 2) kleinFourIncl₁ (ZMod 2)
  let PC := P.complex.coinvariantsTensorObj T_c2
  let cIso : v4F2Resolution.complex.coinvariantsTensorObj T_v4 ≅ v4F2ZeroComplex := v4F2CoinvIso
  let ψ0 : PC ⟶ v4F2Resolution.complex.coinvariantsTensorObj T_v4 :=
    kleinFourIncl₁.coinvariantsTensorChainMap φ v4Incl₁F2ChainMap
  let ψ : PC ⟶ v4F2ZeroComplex := ψ0 ≫ cIso.hom
  let c0 : PC.X q := Rep.coinvariantsTensorMk T_c2 (P.complex.X q) 1
    (MonoidAlgebra.single 1 1 : P.complex.X q)
  have hfP : (PC.sc' (q + 1) q (q - 1)).f = 0 := cyclicTwoCoinvF2_d q
  have hgP : (PC.sc' (q + 1) q (q - 1)).g = 0 := by
    rcases q with _ | q
    · exact PC.shape 0 0 (by decide)
    · exact cyclicTwoCoinvF2_d q
  let isoP : PC.homology q ≅ PC.X q :=
    PC.homologyIsoSc' (q + 1) q (q - 1) (down_prev_nat q) (down_next_nat q) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros _ hfP hgP).homologyIso
  let x₀ : groupHomology T_c2 q := (groupHomologyIso T_c2 q P).inv (isoP.inv c0)
  refine ⟨x₀, ?_⟩
  have hnat1 := MonoidHom.groupHomologyIso_hom_naturality kleinFourIncl₁ φ
    P v4F2Resolution v4Incl₁F2ChainMap v4Incl₁F2ChainMap_aug q
  have hnat2 : HomologicalComplex.homologyMap ψ0 q ≫
      HomologicalComplex.homologyMap cIso.hom q =
      HomologicalComplex.homologyMap ψ q := by
    change (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) _ q).map ψ0 ≫
        (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) _ q).map cIso.hom =
      (HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) _ q).map (ψ0 ≫ cIso.hom)
    rw [Functor.map_comp]
  have hnat_sc := zeroComplexHomologyIso_naturality hfP hgP ψ
  let hIso := (groupHomologyIso T_v4 q v4F2Resolution ≪≫
    HomologicalComplex.homologyMapIso cIso q ≪≫ zeroComplexHomologyIso q).hom
  have htot : groupHomology.map kleinFourIncl₁ φ q ≫ hIso =
      (groupHomologyIso T_c2 q P).hom ≫ isoP.hom ≫ ψ.f q := by
    let g1 := (groupHomologyIso T_v4 q v4F2Resolution).hom
    let g2 : (v4F2Resolution.complex.coinvariantsTensorObj T_v4).homology q ⟶
        v4F2ZeroComplex.homology q := HomologicalComplex.homologyMap cIso.hom q
    let g3 := (zeroComplexHomologyIso q).hom
    change groupHomology.map kleinFourIncl₁ φ q ≫ (g1 ≫ g2 ≫ g3) =
      (groupHomologyIso T_c2 q P).hom ≫ isoP.hom ≫ ψ.f q
    rw [← Category.assoc (groupHomology.map kleinFourIncl₁ φ q) g1, hnat1,
      Category.assoc (groupHomologyIso T_c2 q P).hom,
      ← Category.assoc (HomologicalComplex.homologyMap ψ0 q) g2 g3, hnat2, hnat_sc]
  have happ := ConcreteCategory.congr_hom htot x₀
  have hlhs : v4F2HomologyEquiv q ((groupHomology.map kleinFourIncl₁ φ q) x₀) =
      (groupHomology.map kleinFourIncl₁ φ q ≫ hIso) x₀ := rfl
  have hrhs : ((groupHomologyIso T_c2 q P).hom ≫ isoP.hom ≫ ψ.f q) x₀ =
      (ψ.f q).hom c0 := by
    simp [x₀]
  have hcalc : v4F2HomologyEquiv q (groupHomology.map kleinFourIncl₁ φ q x₀) =
      (ψ.f q).hom c0 := hlhs.trans (happ.trans hrhs)
  rw [hcalc]; change v4F2CoinvEquiv q ((ψ0.f q).hom c0) = _
  have hψ0 : (ψ0.f q).hom c0 =
      Rep.coinvariantsTensorMk T_v4 (Rep.free (ZMod 2) KleinFourProd (Fin (q + 1)))
        (φ.hom 1) ((v4Incl₁F2ChainMap.f q).hom (MonoidAlgebra.single 1 1 : P.complex.X q)) :=
    MonoidHom.coinvariantsTensorChainMap_f_mk kleinFourIncl₁ φ v4Incl₁F2ChainMap q 1 _
  have hα1 : (v4Incl₁F2ChainMap.f q).hom
      (MonoidAlgebra.single 1 1 : Rep.leftRegular (ZMod 2) CyclicTwo) =
      Finsupp.single ⟨q, Nat.lt_succ_self q⟩ (MonoidAlgebra.single 1 1) := by
    change ((Rep.leftRegularHomEquiv
        (Rep.res kleinFourIncl₁ (v4F2Complex.X q))).symm
      (Finsupp.single ⟨q, Nat.lt_succ_self q⟩ (MonoidAlgebra.single 1 1))).hom
        (MonoidAlgebra.single 1 1) = _
    rw [Rep.leftRegularHomEquiv_symm_single, map_one]; rfl
  rw [hψ0, show φ.hom (1 : ZMod 2) = 1 from trivialResHom_hom_apply _ (ZMod 2) 1]
  exact (congrArg (fun u ↦ v4F2CoinvEquiv q (Rep.coinvariantsTensorMk T_v4 _ 1 u)) hα1).trans
    (by rw [v4F2CoinvEquiv_mk, mul_one])

end KleinFourCycleAction

end groupHomology
