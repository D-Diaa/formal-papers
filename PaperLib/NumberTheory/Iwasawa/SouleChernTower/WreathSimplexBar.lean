/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Periodic Cyclic Diagonal and Simplex-to-Bar Evaluation

Constructs the two combinatorial and homological building blocks for the equivariant wreath
diagonal chain map `diagToWreath`:

1. **Cartan–Eilenberg Periodic Diagonal (`wDiagElem`)**:
   explicit `MonoidAlgebra k (Cyc p × Cyc p)` coefficients for `Δ_W : W_• → W_• ⊗ W_•` satisfying
   the exact boundary equations over `ℤ` (hence over every `CommRing k`), with augmentation `1`
   whenever `u` or `v` is even and `p(p - 1)/2` when both are odd.
2. **Simplex-to-Bar Evaluation (`evalBar`)**:
   maps `p`-fold simplex tensor chains `CubeChains a p` evaluated on an inhomogeneous bar tuple
   `h : Fin a → H` into `B_m(H)^{⊗ p}`, intertwining `dTensor` with `tensorBarDiff`, `cyclicShift`
   with the Koszul-signed cyclic shift `cycShiftBar` on `B_m(H)^{⊗ p}`, and simplicial cofaces
   `faceMap i` with the bar differential faces on `h`, while sending `(neUniv a)^p` to `h^{⊗ p}`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Chapter XII.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Ann. of Math. Studies **50**,
  Princeton Univ. Press, 1962, Chapter VII.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology Finset
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathSimplexBar

/-! ### Section 1: Cartan–Eilenberg Periodic Diagonal `Δ_W : W_• → W_• ⊗ W_•` -/

section PeriodicDiagonalMaps

variable (k : Type) [CommRing k] (p : ℕ)

/-- Left `Cyc p`-algebra embedding `k[Cyc p] →ₐ[k] k[Cyc p × Cyc p]`. -/
@[expose] def cycLeftMA : MonoidAlgebra k (Cyc p) →ₐ[k] MonoidAlgebra k (Cyc p × Cyc p) :=
  MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inl (Cyc p) (Cyc p))

/-- Right `Cyc p`-algebra embedding `k[Cyc p] →ₐ[k] k[Cyc p × Cyc p]`. -/
@[expose] def cycRightMA : MonoidAlgebra k (Cyc p) →ₐ[k] MonoidAlgebra k (Cyc p × Cyc p) :=
  MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inr (Cyc p) (Cyc p))

/-- Diagonal `Cyc p`-algebra embedding `k[Cyc p] →ₐ[k] k[Cyc p × Cyc p]`. -/
@[expose] def cycDiagMA : MonoidAlgebra k (Cyc p) →ₐ[k] MonoidAlgebra k (Cyc p × Cyc p) :=
  MonoidAlgebra.mapDomainAlgHom k k
    (MonoidHom.prod (MonoidHom.id (Cyc p)) (MonoidHom.id (Cyc p)))

lemma cycLeftMA_single (c : Cyc p) (r : k) :
    cycLeftMA k p (MonoidAlgebra.single c r) = MonoidAlgebra.single (c, (1 : Cyc p)) r := by
  simp [cycLeftMA, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

lemma cycRightMA_single (c : Cyc p) (r : k) :
    cycRightMA k p (MonoidAlgebra.single c r) = MonoidAlgebra.single ((1 : Cyc p), c) r := by
  simp [cycRightMA, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

lemma cycDiagMA_single (c : Cyc p) (r : k) :
    cycDiagMA k p (MonoidAlgebra.single c r) = MonoidAlgebra.single (c, c) r := by
  simp [cycDiagMA, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

/-- Augmentation `ε : k[Cyc p × Cyc p] →ₗ[k] k` summing coefficients. -/
@[expose] def cycPairAug : MonoidAlgebra k (Cyc p × Cyc p) →ₗ[k] k :=
  (Finsupp.lsum k fun _ : Cyc p × Cyc p ↦ LinearMap.id) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] lemma cycPairAug_single (a b : Cyc p) (r : k) :
    cycPairAug k p (MonoidAlgebra.single (a, b) r) = r := by
  simp [cycPairAug]

lemma single_one_pair :
    MonoidAlgebra.single ((1 : Cyc p), (1 : Cyc p)) (1 : k) = 1 :=
  rfl

/-- The Cartan–Eilenberg periodic diagonal coefficient `wDiagElem k p u v ∈ k[Cyc p × Cyc p]`
for the `(e_u ⊗ e_v)` component of `Δ_W(e_{u + v})` (`\label{def:sct-wsb-wdiag}`). -/
@[expose] def wDiagElem (u v : ℕ) : MonoidAlgebra k (Cyc p × Cyc p) :=
  if Odd u then
    if Odd v then
      ∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p,
        MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)
    else
      MonoidAlgebra.single ((1 : Cyc p), cycGen p) 1
  else
    MonoidAlgebra.single ((1 : Cyc p), (1 : Cyc p)) 1

@[simp] theorem wDiagElem_zero_left (v : ℕ) :
    wDiagElem k p 0 v = MonoidAlgebra.single ((1 : Cyc p), (1 : Cyc p)) 1 := by
  simp [wDiagElem]

@[simp] theorem wDiagElem_zero_right (u : ℕ) :
    wDiagElem k p u 0 = MonoidAlgebra.single ((1 : Cyc p), if Odd u then cycGen p else 1) 1 := by
  simp [wDiagElem]; split_ifs <;> rfl

lemma cycPairAug_wDiagElem_of_even_right {u v : ℕ} (hv : Even v) :
    cycPairAug k p (wDiagElem k p u v) = 1 := by
  have hno : ¬ Odd v := Nat.not_odd_iff_even.mpr hv
  unfold wDiagElem
  simp only [hno, ↓reduceIte]
  split_ifs <;> simp

lemma cycPairAug_wDiagElem_of_even_left {u v : ℕ} (hu : Even u) :
    cycPairAug k p (wDiagElem k p u v) = 1 := by
  have hno : ¬ Odd u := Nat.not_odd_iff_even.mpr hu
  unfold wDiagElem; simp [hno]

lemma cycPairAug_wDiagElem_odd_odd {u v : ℕ} (hu : Odd u) (hv : Odd v) :
    cycPairAug k p (wDiagElem k p u v) = ((p * (p - 1) / 2 : ℕ) : k) := by
  unfold wDiagElem; simp only [hu, hv, ↓reduceIte, map_sum, cycPairAug_single]
  have hcard :
      ∑ s ∈ Finset.range p, ∑ _t ∈ Finset.Ico (s + 1) p, (1 : ℕ) = p * (p - 1) / 2 := by
    have hsum : ∀ n : ℕ, ∑ s ∈ Finset.range n, (n - (s + 1)) = n * (n - 1) / 2 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.sub_self, add_zero]
        have hstep : ∑ s ∈ Finset.range n, (n + 1 - (s + 1)) =
            ∑ s ∈ Finset.range n, (n - (s + 1) + 1) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hlt : s < n := Finset.mem_range.1 hs; omega
        rw [hstep, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one, Nat.add_sub_cancel]
        have h2 : 2 ∣ n * (n - 1) := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (2 * m - 1), by rw [← two_mul, mul_assoc]⟩
          · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
        have h2' : 2 ∣ (n + 1) * n := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(2 * m + 1) * m, by ring⟩
          · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
        have heq : 2 * (n * (n - 1) / 2 + n) = 2 * ((n + 1) * n / 2) := by
          rw [mul_add, Nat.mul_div_cancel' h2, Nat.mul_div_cancel' h2']
          cases n with
          | zero => simp
          | succ m => rw [Nat.add_sub_cancel]; ring
        omega
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    exact hsum p
  rw [← hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.cast_sum]; simp

end PeriodicDiagonalMaps

section PeriodicDiagonal

/-- Over `ZMod p` for any prime `p`, the augmentation of `wDiagElem (ZMod p) p u ((p - 1) * q)` is
always `1` (`\label{lem:sct-wsb-aug}`). -/
lemma cycPairAug_wDiagElem_top {p : ℕ} [NeZero p] (hp : p.Prime) (u q : ℕ) :
    cycPairAug (ZMod p) p (wDiagElem (ZMod p) p u ((p - 1) * q)) = 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases Nat.even_or_odd u with hu | hu
    · exact cycPairAug_wDiagElem_of_even_left (ZMod 2) 2 hu
    · rcases Nat.even_or_odd ((2 - 1) * q) with hv | hv
      · exact cycPairAug_wDiagElem_of_even_right (ZMod 2) 2 hv
      · rw [cycPairAug_wDiagElem_odd_odd (ZMod 2) 2 hu hv]; norm_num
  · obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    have hev : Even ((p - 1) * q) := ⟨m * q, by rw [hm, Nat.add_sub_cancel]; ring⟩
    exact cycPairAug_wDiagElem_of_even_right (ZMod p) p hev

variable (k : Type) [CommRing k] (p : ℕ) [NeZero p]

private lemma cycGen_pow_p : cycGen p ^ p = 1 :=
  (congrArg (cycGen p ^ ·) (orderOf_cycGen p).symm).trans (pow_orderOf_eq_one _)

private lemma sum_cyc_eq_range {M : Type*} [AddCommMonoid M] (f : Cyc p → M) :
    ∑ c : Cyc p, f c = ∑ l ∈ Finset.range p, f (cycGen p ^ l) := by
  refine Finset.sum_nbij' (fun c ↦ (Multiplicative.toAdd c).val) (fun l ↦ cycGen p ^ l)
    (fun c _ ↦ Finset.mem_range.2 (ZMod.val_lt _)) (fun _ _ ↦ Finset.mem_univ _)
    (fun c _ ↦ by
      apply Multiplicative.toAdd.injective; rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val])
    (fun l hl ↦ by
      rw [cycGen_pow_toAdd, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hl)])
    (fun c _ ↦ by
      congr 1; apply Multiplicative.toAdd.injective
      rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val])

lemma cyc_norm_eq_range :
    (∑ c : Cyc p, MonoidAlgebra.single c (1 : k)) =
      ∑ l ∈ Finset.range p, MonoidAlgebra.single (cycGen p ^ l) (1 : k) :=
  sum_cyc_eq_range p fun c ↦ MonoidAlgebra.single c (1 : k)

private lemma cycGen_mul_norm :
    MonoidAlgebra.single (cycGen p) (1 : k) * (∑ c : Cyc p, MonoidAlgebra.single c (1 : k)) =
      ∑ c : Cyc p, MonoidAlgebra.single c (1 : k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun c ↦ cycGen p * c) (fun c ↦ (cycGen p)⁻¹ * c)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun c _ ↦ by group) (fun c _ ↦ by group) fun c _ ↦ by
    rw [MonoidAlgebra.single_mul_single, one_mul]

/-- Odd-odd telescoping identity for `Δ_W`:
`(σ ⊗ σ - 1 ⊗ 1) * (∑_{s < t} σ^s ⊗ σ^t) = N ⊗ 1 - 1 ⊗ N` (`\label{lem:sct-wsb-bdy}`). -/
private lemma diag_sub_one_mul_odd_odd :
    cycDiagMA k p (MonoidAlgebra.single (cycGen p) 1 - MonoidAlgebra.single 1 1) *
        (∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) =
      cycLeftMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) -
        cycRightMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) := by
  have hp1 : 1 ≤ p := NeZero.pos p
  rw [map_sub, cycDiagMA_single, cycDiagMA_single, sub_mul, single_one_pair, one_mul,
    Finset.mul_sum]
  have hmul : ∀ s ∈ Finset.range p,
      MonoidAlgebra.single (cycGen p, cycGen p) (1 : k) *
          (∑ t ∈ Finset.Ico (s + 1) p, MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) 1) =
        ∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ (s + 1), cycGen p ^ (t + 1)) 1 := fun s _ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul, Prod.mk_mul_mk, pow_succ', pow_succ']
  rw [Finset.sum_congr rfl hmul]
  have h1 : ∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p,
        MonoidAlgebra.single (cycGen p ^ (s + 1), cycGen p ^ (t + 1)) (1 : k) =
      (∑ s ∈ Finset.range (p - 1), MonoidAlgebra.single (cycGen p ^ (s + 1), (1 : Cyc p)) 1) +
      (∑ u ∈ Finset.Ico 1 p, ∑ v ∈ Finset.Ico (u + 1) p,
        MonoidAlgebra.single (cycGen p ^ u, cycGen p ^ v) 1) := by
    have hsplit : ∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ (s + 1), cycGen p ^ (t + 1)) (1 : k) =
        ∑ s ∈ Finset.range (p - 1),
          (MonoidAlgebra.single (cycGen p ^ (s + 1), (1 : Cyc p)) 1 +
            ∑ t ∈ Finset.Ico (s + 1) (p - 1),
              MonoidAlgebra.single (cycGen p ^ (s + 1), cycGen p ^ (t + 1)) 1) := by
      have hrange : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
        ext s; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hlast : Finset.Ico (p - 1 + 1) p = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hlast, Finset.sum_empty, zero_add]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hslt : s + 1 ≤ p - 1 := by have := Finset.mem_range.1 hs; omega
      have hico : Finset.Ico (s + 1) p =
          insert (p - 1) (Finset.Ico (s + 1) (p - 1)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), show p - 1 + 1 = p by omega, cycGen_pow_p]
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_nbij' (fun s ↦ s + 1) (fun u ↦ u - 1)
      (fun s hs ↦ Finset.mem_Ico.2 ⟨by omega, by have := Finset.mem_range.1 hs; omega⟩)
      (fun u hu ↦ Finset.mem_range.2 (by have := Finset.mem_Ico.1 hu; omega))
      (fun _ _ ↦ by omega)
      (fun u hu ↦ by have := Finset.mem_Ico.1 hu; omega)
      (fun s _ ↦ ?_)
    refine Finset.sum_nbij' (fun t ↦ t + 1) (fun v ↦ v - 1)
      (fun t ht ↦ Finset.mem_Ico.2 ⟨by have := Finset.mem_Ico.1 ht; omega,
        by have := Finset.mem_Ico.1 ht; omega⟩)
      (fun v hv ↦ Finset.mem_Ico.2 ⟨by have := Finset.mem_Ico.1 hv; omega,
        by have := Finset.mem_Ico.1 hv; omega⟩)
      (fun _ _ ↦ by omega)
      (fun v hv ↦ by have := Finset.mem_Ico.1 hv; omega)
      (fun _ _ ↦ rfl)
  have h2 : ∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p,
        MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k) =
      (∑ t ∈ Finset.Ico 1 p, MonoidAlgebra.single ((1 : Cyc p), cycGen p ^ t) 1) +
      (∑ u ∈ Finset.Ico 1 p, ∑ v ∈ Finset.Ico (u + 1) p,
        MonoidAlgebra.single (cycGen p ^ u, cycGen p ^ v) 1) := by
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero]
  rw [h1, h2]
  have hL : cycLeftMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) =
      MonoidAlgebra.single ((1 : Cyc p), (1 : Cyc p)) 1 +
        ∑ s ∈ Finset.range (p - 1), MonoidAlgebra.single (cycGen p ^ (s + 1), (1 : Cyc p)) 1 := by
    rw [cyc_norm_eq_range, map_sum]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero, cycLeftMA_single]
    congr 1
    refine Finset.sum_nbij' (fun u ↦ u - 1) (fun s ↦ s + 1)
      (fun u hu ↦ Finset.mem_range.2 (by have := Finset.mem_Ico.1 hu; omega))
      (fun s hs ↦ Finset.mem_Ico.2 ⟨by omega, by have := Finset.mem_range.1 hs; omega⟩)
      (fun u hu ↦ by have := Finset.mem_Ico.1 hu; omega)
      (fun _ _ ↦ by omega)
      (fun u hu ↦ by
        rw [cycLeftMA_single, show u - 1 + 1 = u by have := Finset.mem_Ico.1 hu; omega])
  have hR : cycRightMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) =
      MonoidAlgebra.single ((1 : Cyc p), (1 : Cyc p)) 1 +
        ∑ t ∈ Finset.Ico 1 p, MonoidAlgebra.single ((1 : Cyc p), cycGen p ^ t) 1 := by
    rw [cyc_norm_eq_range, map_sum]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero, cycRightMA_single]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ cycRightMA_single k p _ _
  rw [hL, hR]; abel

/-- First even-boundary identity for `Δ_W`:
`1 ⊗ N + (∑_{s < t} σ^s ⊗ σ^t) * ((σ - 1) ⊗ 1) = ∑_c c ⊗ c` (`\label{lem:sct-wsb-bdy}`). -/
private lemma odd_odd_mul_left_sub_one :
    cycRightMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) +
      (∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) *
        cycLeftMA k p (MonoidAlgebra.single (cycGen p) 1 - MonoidAlgebra.single 1 1) =
      cycDiagMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) := by
  rw [map_sub, cycLeftMA_single, cycLeftMA_single, mul_sub, single_one_pair, mul_one,
    Finset.sum_mul]
  have hmul : ∀ s ∈ Finset.range p,
      (∑ t ∈ Finset.Ico (s + 1) p, MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) *
          MonoidAlgebra.single (cycGen p, 1) 1 =
        ∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ (s + 1), cycGen p ^ t) 1 := fun s _ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul, Prod.mk_mul_mk, pow_succ, mul_one]
  rw [Finset.sum_congr rfl hmul, ← Finset.sum_sub_distrib]
  have hswap : ∀ (F : ℕ → ℕ → MonoidAlgebra k (Cyc p × Cyc p)),
      ∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p, F s t =
        ∑ t ∈ Finset.range p, ∑ s ∈ Finset.range t, F s t := fun F ↦ by
    have h1 : ∀ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p, F s t =
        ∑ t ∈ Finset.range p, if s < t then F s t else 0 := fun s _ ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    have h2 : ∀ t ∈ Finset.range p, ∑ s ∈ Finset.range t, F s t =
        ∑ s ∈ Finset.range p, if s < t then F s t else 0 := fun t ht ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      have htlt := Finset.mem_range.1 ht
      ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
  have hsub : ∑ s ∈ Finset.range p,
        ((∑ t ∈ Finset.Ico (s + 1) p,
            MonoidAlgebra.single (cycGen p ^ (s + 1), cycGen p ^ t) (1 : k)) -
         (∑ t ∈ Finset.Ico (s + 1) p,
            MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k))) =
      ∑ t ∈ Finset.range p,
        (MonoidAlgebra.single (cycGen p ^ t, cycGen p ^ t) 1 -
          MonoidAlgebra.single ((1 : Cyc p), cycGen p ^ t) 1) := by
    simp_rw [← Finset.sum_sub_distrib]
    rw [hswap]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_range_sub (fun s ↦
      MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) t, pow_zero]
  rw [hsub, Finset.sum_sub_distrib, cyc_norm_eq_range, map_sum, map_sum]
  simp only [cycRightMA_single, cycDiagMA_single]; abel

/-- Second even-boundary identity for `Δ_W`:
`N ⊗ 1 - (∑_{s < t} σ^s ⊗ σ^t) * (1 ⊗ (σ - 1)) = (∑_c c ⊗ c) * (1 ⊗ σ)`
(`\label{lem:sct-wsb-bdy}`). -/
private lemma odd_odd_mul_right_sub_one :
    cycLeftMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) -
      (∑ s ∈ Finset.range p, ∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) *
        cycRightMA k p (MonoidAlgebra.single (cycGen p) 1 - MonoidAlgebra.single 1 1) =
      cycDiagMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) *
        MonoidAlgebra.single ((1 : Cyc p), cycGen p) 1 := by
  rw [map_sub, cycRightMA_single, cycRightMA_single, mul_sub, single_one_pair, mul_one,
    Finset.sum_mul]
  have hmul : ∀ s ∈ Finset.range p,
      (∑ t ∈ Finset.Ico (s + 1) p, MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) *
          MonoidAlgebra.single (1, cycGen p) 1 =
        ∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ (t + 1)) 1 := fun s _ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul, Prod.mk_mul_mk, mul_one, pow_succ]
  rw [Finset.sum_congr rfl hmul, ← Finset.sum_sub_distrib]
  have htele : ∀ s ∈ Finset.range p,
      (∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ (t + 1)) (1 : k)) -
      (∑ t ∈ Finset.Ico (s + 1) p,
          MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) =
      MonoidAlgebra.single (cycGen p ^ s, (1 : Cyc p)) 1 -
        MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ (s + 1)) 1 := fun s hs ↦ by
    have hslt : s + 1 ≤ p := Finset.mem_range.1 hs
    rw [← Finset.sum_sub_distrib]
    have hsub := Finset.sum_Ico_sub
      (fun t ↦ MonoidAlgebra.single (cycGen p ^ s, cycGen p ^ t) (1 : k)) hslt
    rw [cycGen_pow_p] at hsub
    exact hsub
  rw [Finset.sum_congr rfl htele, Finset.sum_sub_distrib, cyc_norm_eq_range, map_sum, map_sum,
    Finset.sum_mul]
  simp only [cycLeftMA_single, cycDiagMA_single, MonoidAlgebra.single_mul_single,
    Prod.mk_mul_mk, mul_one, pow_succ]
  abel

/-- **Exact boundary law for `wDiagElem`** (`\label{thm:sct-wsb-wdiag}`):
for every `u, v : ℕ` with `u + v = n`:
`cycDiagMA (perDiffElem (n + 1)) * wDiagElem u v =`
`  wDiagElem (u + 1) v * cycLeftMA (perDiffElem (u + 1)) +`
`  (-1)^u • wDiagElem u (v + 1) * cycRightMA (perDiffElem (v + 1))`. -/
theorem wDiagElem_boundary (u v : ℕ) :
    cycDiagMA k p (perDiffElem k (cycGen p) (u + v + 1)) * wDiagElem k p u v =
      wDiagElem k p (u + 1) v * cycLeftMA k p (perDiffElem k (cycGen p) (u + 1)) +
      (-1 : k) ^ u •
        (wDiagElem k p u (v + 1) * cycRightMA k p (perDiffElem k (cycGen p) (v + 1))) := by
  rcases Nat.even_or_odd u with hu | hu <;> rcases Nat.even_or_odd v with hv | hv
  · have hnu : ¬ Odd u := Nat.not_odd_iff_even.mpr hu
    have hnv : ¬ Odd v := Nat.not_odd_iff_even.mpr hv
    have hu1 : Odd (u + 1) := hu.add_one
    have hv1 : Odd (v + 1) := hv.add_one
    have huv1 : Odd (u + v + 1) := (hu.add hv).add_one
    simp only [wDiagElem, hnu, hnv, hu1, ↓reduceIte,
      perDiffElem_of_odd k (cycGen p) huv1, perDiffElem_of_odd k (cycGen p) hu1,
      perDiffElem_of_odd k (cycGen p) hv1, hu.neg_one_pow, one_smul]
    simp only [map_sub, cycDiagMA_single, cycLeftMA_single, cycRightMA_single,
      single_one_pair, mul_one, one_mul, mul_sub, MonoidAlgebra.single_mul_single,
      Prod.mk_mul_mk]
    abel
  · have hnu : ¬ Odd u := Nat.not_odd_iff_even.mpr hu
    have hu1 : Odd (u + 1) := hu.add_one
    have hnv1 : ¬ Odd (v + 1) := Nat.not_odd_iff_even.mpr hv.add_one
    have hnuv1 : ¬ Odd (u + v + 1) := Nat.not_odd_iff_even.mpr ((hu.add_odd hv).add_one)
    simp only [wDiagElem, hnu, hv, hu1, ↓reduceIte,
      perDiffElem_of_even k (cycGen p) hnuv1, perDiffElem_of_odd k (cycGen p) hu1,
      perDiffElem_of_even k (cycGen p) hnv1, hu.neg_one_pow, one_smul]
    rw [single_one_pair, mul_one, one_mul, add_comm]
    exact (odd_odd_mul_left_sub_one k p).symm
  · have hnv : ¬ Odd v := Nat.not_odd_iff_even.mpr hv
    have hnu1 : ¬ Odd (u + 1) := Nat.not_odd_iff_even.mpr hu.add_one
    have hv1 : Odd (v + 1) := hv.add_one
    have hnuv1 : ¬ Odd (u + v + 1) := Nat.not_odd_iff_even.mpr ((hu.add_even hv).add_one)
    simp only [wDiagElem, hu, hnv, hnu1, hv1, ↓reduceIte,
      perDiffElem_of_even k (cycGen p) hnuv1, perDiffElem_of_even k (cycGen p) hnu1,
      perDiffElem_of_odd k (cycGen p) hv1, hu.neg_one_pow, neg_smul, one_smul, ← sub_eq_add_neg]
    rw [single_one_pair, one_mul]
    exact (odd_odd_mul_right_sub_one k p).symm
  · have hnu1 : ¬ Odd (u + 1) := Nat.not_odd_iff_even.mpr hu.add_one
    have hnv1 : ¬ Odd (v + 1) := Nat.not_odd_iff_even.mpr hv.add_one
    have huv1 : Odd (u + v + 1) := (hu.add_odd hv).add_one
    simp only [wDiagElem, hu, hv, hnu1, hnv1, ↓reduceIte,
      perDiffElem_of_odd k (cycGen p) huv1, perDiffElem_of_even k (cycGen p) hnu1,
      perDiffElem_of_even k (cycGen p) hnv1, hu.neg_one_pow, neg_smul, one_smul, ← sub_eq_add_neg]
    rw [single_one_pair, one_mul]
    have hsigN : MonoidAlgebra.single ((1 : Cyc p), cycGen p) (1 : k) *
        cycRightMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) =
        cycRightMA k p (∑ c : Cyc p, MonoidAlgebra.single c 1) := by
      rw [← cycRightMA_single, ← map_mul, cycGen_mul_norm]
    rw [hsigN]
    exact diag_sub_one_mul_odd_odd k p

end PeriodicDiagonal

/-! ### Section 2: Simplex-to-Bar Evaluation `evalBar : CubeChains a p → B_m(H)^{⊗ p}` -/

section SimplexToBar

variable {H : Type} [Group H]

lemma card_eq_neDeg_add_one {a : ℕ} (s : NEFinset a) : s.1.card = neDeg s + 1 := by
  have hpos := s.2.card_pos; rw [neDeg_eq]; omega

private lemma neDeg_neUniv_eq (a : ℕ) : neDeg (neUniv a) = a := by
  rw [neDeg_eq, neUniv_val, Finset.card_univ, Fintype.card_fin]; omega

/-- Sorted vertex embedding `Fin (neDeg s + 1) ↪o Fin (a + 1)` for `s : NEFinset a`. -/
@[expose] def faceEmb {a : ℕ} (s : NEFinset a) : Fin (neDeg s + 1) ↪o Fin (a + 1) :=
  s.1.orderEmbOfFin (card_eq_neDeg_add_one s)

lemma faceEmb_mem {a : ℕ} (s : NEFinset a) (j : Fin (neDeg s + 1)) : faceEmb s j ∈ s.1 :=
  Finset.orderEmbOfFin_mem s.1 (card_eq_neDeg_add_one s) j

lemma rankIn_faceEmb {a : ℕ} (s : NEFinset a) (j : Fin (neDeg s + 1)) :
    rankIn s.1 (faceEmb s j) = j.val := by
  rw [rankIn_eq]
  have hcard : (Finset.univ.filter (fun l : Fin (neDeg s + 1) ↦ l < j)).card = j.val := by
    rw [← Fin.card_Iio j]; congr 1; ext l; simp
  rw [← hcard]
  refine (Finset.card_bij (fun (l : Fin (neDeg s + 1)) _ ↦ faceEmb s l) ?_ ?_ ?_).symm
  · intro l hl
    have hlj : l < j := (Finset.mem_filter.1 hl).2
    exact Finset.mem_filter.2 ⟨faceEmb_mem s l, (faceEmb s).strictMono hlj⟩
  · intro l₁ _ l₂ _ h; exact (faceEmb s).injective h
  · intro x hx
    rcases Finset.mem_filter.1 hx with ⟨hxs, hxj⟩
    have hmem : x ∈ Set.range (faceEmb s) := by
      rw [faceEmb, Finset.range_orderEmbOfFin]; exact hxs
    rcases hmem with ⟨l, rfl⟩
    exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, (faceEmb s).lt_iff_lt.1 hxj⟩, rfl⟩

lemma faceEmb_neErase {a : ℕ} (s : NEFinset a) (h2 : 2 ≤ s.1.card) {n : ℕ}
    (hn : neDeg s = n + 1) (r : Fin (n + 2)) (l : Fin (n + 1)) :
    faceEmb (neErase s (faceEmb s (r.cast (by omega))) h2)
        (l.cast (by
          have := Finset.card_erase_of_mem (faceEmb_mem s (r.cast (by omega)))
          rw [neDeg_eq, neErase_val, this, card_eq_neDeg_add_one, hn]; omega)) =
      faceEmb s ((r.succAbove l).cast (by omega)) := by
  let s' := neErase s (faceEmb s (r.cast (by omega))) h2
  have hc' : s'.1.card = n + 1 := by
    have := Finset.card_erase_of_mem (faceEmb_mem s (r.cast (by omega)))
    simp only [s', neErase_val, this, card_eq_neDeg_add_one, hn]; omega
  have hdeg' : n + 1 = neDeg s' + 1 := by rw [neDeg_eq, hc']; omega
  let e1 : Fin (n + 1) ↪o Fin (a + 1) :=
    (Fin.castOrderIso hdeg').toOrderEmbedding.trans (faceEmb s')
  let e2 : Fin (n + 1) ↪o Fin (a + 1) :=
    ((Fin.succAboveOrderEmb r).trans
      (Fin.castOrderIso (by omega : n + 2 = neDeg s + 1)).toOrderEmbedding).trans (faceEmb s)
  have h1 : ∀ j : Fin (n + 1), e1 j ∈ s'.1 := fun j ↦ faceEmb_mem s' _
  have h2_mem : ∀ j : Fin (n + 1), e2 j ∈ s'.1 := fun j ↦ by
    simp only [s', neErase_val, Finset.mem_erase, e2, RelEmbedding.trans_apply,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Fin.succAboveOrderEmb_apply]
    refine ⟨fun heq ↦ Fin.succAbove_ne r j ?_, faceEmb_mem s _⟩
    have h := (faceEmb s).injective heq
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have heq : e1 = e2 :=
    (Finset.orderEmbOfFin_unique' hc' h1).trans (Finset.orderEmbOfFin_unique' hc' h2_mem).symm
  exact congrArg (fun f : Fin (n + 1) ↪o Fin (a + 1) ↦ f l) heq

lemma faceEmb_neCoface {a : ℕ} (i : Fin (a + 2)) (s : NEFinset a) (j : Fin (neDeg s + 1)) :
    faceEmb (neCoface i s) (j.cast (by rw [neDeg_neCoface])) = cofaceMap i (faceEmb s j) := by
  have hc : (neCoface i s).1.card = neDeg s + 1 := by
    rw [card_eq_neDeg_add_one, neDeg_neCoface]
  let e1 : Fin (neDeg s + 1) ↪o Fin (a + 2) :=
    (Fin.castOrderIso (by rw [neDeg_neCoface])).toOrderEmbedding.trans (faceEmb (neCoface i s))
  let e2 : Fin (neDeg s + 1) ↪o Fin (a + 2) := (faceEmb s).trans (cofaceMap i)
  have h1 : ∀ l, e1 l ∈ (neCoface i s).1 := fun l ↦ faceEmb_mem (neCoface i s) _
  have h2 : ∀ l, e2 l ∈ (neCoface i s).1 := fun l ↦ by
    rw [neCoface_val]
    exact Finset.mem_map.2 ⟨faceEmb s l, faceEmb_mem s l, rfl⟩
  have heq : e1 = e2 :=
    (Finset.orderEmbOfFin_unique' hc h1).trans (Finset.orderEmbOfFin_unique' hc h2).symm
  exact congrArg (fun f : Fin (neDeg s + 1) ↪o Fin (a + 2) ↦ f j) heq

lemma faceEmb_neUniv (a : ℕ) (j : Fin (neDeg (neUniv a) + 1)) :
    (faceEmb (neUniv a) j).val = j.val := by
  have hc : (neUniv a).1.card = a + 1 := by
    rw [neUniv_val, Finset.card_univ, Fintype.card_fin]
  have hdeg : a + 1 = neDeg (neUniv a) + 1 := by rw [neDeg_neUniv_eq]
  let e1 : Fin (a + 1) ↪o Fin (a + 1) :=
    (Fin.castOrderIso hdeg).toOrderEmbedding.trans (faceEmb (neUniv a))
  have heq : e1 = RelEmbedding.refl (· ≤ ·) :=
    (Finset.orderEmbOfFin_unique' hc (fun _ ↦ by rw [neUniv_val]; exact Finset.mem_univ _)).trans
      (Finset.orderEmbOfFin_unique' hc (fun _ ↦ by rw [neUniv_val]; exact Finset.mem_univ _)).symm
  have h := congrArg
    (fun f : Fin (a + 1) ↪o Fin (a + 1) ↦ (f ⟨j.val, by have := j.isLt; omega⟩).val) heq
  simpa [e1] using h

/-- Leading group element `prefixProd (min s) h` associated to a nonempty face `s` of `Δ^a`
evaluated on `h : Fin a → H` (`\label{def:sct-wsb-evalbar}`). -/
@[expose] def evalBarFaceHead {a : ℕ} (h : Fin a → H) (s : NEFinset a) : H :=
  prefixProd (faceEmb s 0).val h

/-- Bar `neDeg s`-tuple `(v_{j}^{-1} v_{j+1})` associated to a nonempty face `s` of `Δ^a`
evaluated on `h : Fin a → H` (`\label{def:sct-wsb-evalbar}`). -/
@[expose] def evalBarFaceTuple {a : ℕ} (h : Fin a → H) (s : NEFinset a) : Fin (neDeg s) → H :=
  fun j ↦ (prefixProd (faceEmb s j.castSucc).val h)⁻¹ * prefixProd (faceEmb s j.succ).val h

/-- `TensorBarIdx H p m` associated to `w : CubeBasis a p` of total degree `m` evaluated on `h`. -/
@[expose] def evalBarIdx {a p m : ℕ} (h : Fin a → H) (w : CubeBasis a p) (hw : totDeg w = m) :
    TensorBarIdx H p m where
  deg i := neDeg (w i)
  sum_deg := (totDeg_eq w).symm.trans hw
  tuple i := evalBarFaceTuple h (w i)

@[simp] theorem evalBarFaceHead_eq {a : ℕ} (h : Fin a → H) (s : NEFinset a) :
    evalBarFaceHead h s = prefixProd (faceEmb s 0).val h := rfl

@[simp] theorem evalBarIdx_deg {a p m : ℕ} (h : Fin a → H) (w : CubeBasis a p)
    (hw : totDeg w = m) (i : Fin p) : (evalBarIdx h w hw).deg i = neDeg (w i) := rfl

@[simp] theorem evalBarIdx_tuple {a p m : ℕ} (h : Fin a → H) (w : CubeBasis a p)
    (hw : totDeg w = m) (i : Fin p) : (evalBarIdx h w hw).tuple i = evalBarFaceTuple h (w i) := rfl

/-- Group element `Fin p → H` associated to `w : CubeBasis a p` evaluated on `h`. -/
@[expose] def evalBarHead {a p : ℕ} (h : Fin a → H) (w : CubeBasis a p) : Fin p → H :=
  fun i ↦ evalBarFaceHead h (w i)

@[simp] theorem evalBarHead_apply {a p : ℕ} (h : Fin a → H) (w : CubeBasis a p) (i : Fin p) :
    evalBarHead h w i = evalBarFaceHead h (w i) := rfl

/-- Simplex-to-bar evaluation `evalBar : CubeChains a p →ₗ[ℤ] B_m(H)^{⊗ p}` at total degree `m`
(`\label{def:sct-wsb-evalbar}`). -/
@[expose] def evalBar (k : Type) [CommRing k] (G : Type) [Group G] (p a m : ℕ) (h : Fin a → G) :
    CubeChains a p →ₗ[ℤ] (free k (Fin p → G) (TensorBarIdx G p m)).V :=
  Finsupp.lsum ℤ fun w ↦
    zScale <|
      if hw : totDeg w = m then
        Finsupp.single (evalBarIdx h w hw) (MonoidAlgebra.single (evalBarHead h w) (1 : k))
      else 0

lemma zSign_cast_eq (k : Type) [CommRing k] (n : ℕ) : (zSign n : k) = (-1 : k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [zSign_succ, Int.cast_neg, ih, pow_succ, mul_neg_one]

lemma evalBar_single (k : Type) [CommRing k] (p a m : ℕ) (h : Fin a → H) (w : CubeBasis a p)
    (c : ℤ) :
    evalBar k H p a m h (Finsupp.single w c) =
      if hw : totDeg w = m then
        Finsupp.single (evalBarIdx h w hw) (MonoidAlgebra.single (evalBarHead h w) (c : k))
      else 0 := by
  simp only [evalBar, Finsupp.lsum_single, zScale_apply]
  split_ifs
  · rw [Finsupp.smul_single, MonoidAlgebra.smul_single, ← Int.cast_smul_eq_zsmul k,
      smul_eq_mul, mul_one]
  · simp

private lemma prefixProd_coface_zero {a : ℕ} (h : Fin (a + 1) → H) (v : Fin (a + 1)) :
    prefixProd (cofaceMap 0 v).val h = h 0 * prefixProd v.val (fun j ↦ h j.succ) := by
  have hv : (cofaceMap 0 v).val = v.val + 1 := by simp [cofaceMap_apply]
  rw [hv]
  have hstep : ∀ (r : ℕ) (hr : r ≤ a),
      prefixProd (r + 1) h = h 0 * prefixProd r (fun j ↦ h j.succ) := by
    intro r; induction r with
    | zero =>
      intro _
      rw [prefixProd_succ_of_lt (Nat.zero_lt_succ a), prefixProd_zero, prefixProd_zero,
        one_mul, mul_one]
      rfl
    | succ r ih =>
      intro hr
      rw [prefixProd_succ_of_lt (Nat.succ_lt_succ hr), ih (Nat.le_of_lt hr),
        prefixProd_succ_of_lt hr, mul_assoc]
      rfl
  exact hstep v.val (Nat.le_of_lt_succ v.isLt)

private lemma prefixProd_coface_succ {a : ℕ} (h : Fin (a + 1) → H) (j : Fin (a + 1))
    (v : Fin (a + 1)) :
    prefixProd (cofaceMap j.succ v).val h = prefixProd v.val (j.contractNth (· * ·) h) := by
  have hv_le : v.val ≤ a := Nat.le_of_lt_succ v.isLt
  by_cases hlt : v.val ≤ j.val
  · have hcf : (cofaceMap j.succ v).val = v.val := by
      rw [cofaceMap_apply, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
      rfl
    rw [hcf]
    exact (prefixProd_congr hv_le (Nat.le_succ_of_le hv_le) fun l hl₁ _ hl ↦
      Fin.contractNth_apply_of_lt j (· * ·) h ⟨l, hl₁⟩ (by dsimp only; omega)).symm
  · have hcf : (cofaceMap j.succ v).val = v.val + 1 := by
      rw [cofaceMap_apply, Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      rfl
    rw [hcf]
    have hstep : ∀ (r : ℕ) (hr : r ≤ a) (hjr : j.val < r),
        prefixProd r (j.contractNth (· * ·) h) = prefixProd (r + 1) h := by
      intro r; induction r with
      | zero => intro _ h0; omega
      | succ r ih =>
        intro hr hjr
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjr) with hlt' | heq
        · rw [prefixProd_succ_of_lt hr, ih (Nat.le_of_lt hr) hlt',
            prefixProd_succ_of_lt (Nat.succ_lt_succ hr)]
          exact congrArg _ (Fin.contractNth_apply_of_gt j (· * ·) h ⟨r, hr⟩ hlt')
        · rw [prefixProd_succ_of_lt hr, prefixProd_succ_of_lt (Nat.succ_lt_succ hr),
            prefixProd_succ_of_lt (Nat.lt_succ_of_lt hr), mul_assoc]
          exact congrArg₂ (· * ·)
            (prefixProd_congr (Nat.le_of_lt hr) (Nat.le_of_lt (Nat.lt_succ_of_lt hr))
              fun l hl₁ _ hl ↦ Fin.contractNth_apply_of_lt j (· * ·) h ⟨l, hl₁⟩ (heq ▸ hl))
            (Fin.contractNth_apply_of_eq j (· * ·) h ⟨r, hr⟩ heq.symm)
    exact (hstep v.val hv_le (by omega)).symm

/-- `evalBar` intertwines `dTensor` with `tensorBarDiff` (`\label{thm:sct-wsb-evalbar}`). -/
theorem evalBar_dTensor (k : Type) [CommRing k] (p a m : ℕ) (h : Fin a → H) (v : CubeChains a p) :
    (tensorBarDiff k H p m).hom (evalBar k H p a (m + 1) h v) =
      evalBar k H p a m h (dTensor v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w c =>
    rw [evalBar_single, dTensor_single, map_zsmul, map_sum]
    have hpush : ∀ i : Fin p,
        evalBar k H p a m h
          (if h2 : 2 ≤ (w i).1.card then
            ∑ x ∈ (w i).1,
              Finsupp.single (Function.update w i (neErase (w i) x h2))
                (zSign (prefixDeg w i + rankIn (w i).1 x))
          else 0) =
        if h2 : 2 ≤ (w i).1.card then
          ∑ x ∈ (w i).1,
            evalBar k H p a m h
              (Finsupp.single (Function.update w i (neErase (w i) x h2))
                (zSign (prefixDeg w i + rankIn (w i).1 x)))
        else 0 := fun i ↦ by split_ifs <;> simp [map_sum]
    simp_rw [hpush]
    by_cases hw : totDeg w = m + 1
    · simp only [hw, ↓reduceDIte]
      rw [map_free_single_mul_gen, tensorBarDiff_single, mapRange_mulLeft_finset_sum]
      have hz_smul : (c : k) • ∑ i : Fin p,
          (if h2 : 2 ≤ (w i).1.card then
            ∑ x ∈ (w i).1,
              evalBar k H p a m h (Finsupp.single (Function.update w i (neErase (w i) x h2))
                (zSign (prefixDeg w i + rankIn (w i).1 x)))
          else 0) =
        ∑ i : Fin p,
          (if h2 : 2 ≤ (w i).1.card then
            ∑ x ∈ (w i).1,
              evalBar k H p a m h (Finsupp.single (Function.update w i (neErase (w i) x h2))
                (c * zSign (prefixDeg w i + rankIn (w i).1 x)))
          else 0) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h2
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [evalBar_single, evalBar_single]
          split_ifs
          · rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, Int.cast_mul]
          · simp
        · simp
      rw [show (c : ℤ) • ∑ i : Fin p, _ = (c : k) • ∑ i : Fin p, _ from
        (Int.cast_smul_eq_zsmul k c _).symm, hz_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hpos : 0 < (evalBarIdx h w hw).deg i
      · have h2 : 2 ≤ (w i).1.card := by
          change 0 < neDeg (w i) at hpos; rw [neDeg_eq] at hpos; omega
        simp only [hpos, h2, ↓reduceDIte]
        set n := (evalBarIdx h w hw).deg i - 1
        have hn : neDeg (w i) = n + 1 := by simp only [n, evalBarIdx] at hpos ⊢; omega
        have htot_er : ∀ x ∈ (w i).1, totDeg (Function.update w i (neErase (w i) x h2)) = m := by
          intro x hx
          have h1 := Finset.add_sum_erase _ (fun l ↦ neDeg (w l)) (Finset.mem_univ i)
          have h2' := Finset.add_sum_erase _
            (fun l ↦ neDeg (Function.update w i (neErase (w i) x h2) l)) (Finset.mem_univ i)
          rw [Function.update_self] at h2'
          have hrest : ∑ l ∈ Finset.univ.erase i,
                neDeg (Function.update w i (neErase (w i) x h2) l) =
              ∑ l ∈ Finset.univ.erase i, neDeg (w l) :=
            Finset.sum_congr rfl fun l hl ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.1 hl).1]
          rw [hrest] at h2'
          have hcard := Finset.card_erase_of_mem hx
          have hdeg_er : neDeg (neErase (w i) x h2) + 1 = neDeg (w i) := by
            rw [neDeg_eq, neDeg_eq, neErase_val, hcard]; omega
          rw [totDeg_eq] at hw ⊢; omega
        have hsum_r : ∑ x ∈ (w i).1,
              evalBar k H p a m h (Finsupp.single (Function.update w i (neErase (w i) x h2))
                (c * zSign (prefixDeg w i + rankIn (w i).1 x))) =
            ∑ r : Fin (n + 2),
              let x := faceEmb (w i) (r.cast (by omega))
              Finsupp.single (evalBarIdx h (Function.update w i (neErase (w i) x h2))
                  (htot_er x (faceEmb_mem (w i) _)))
                (MonoidAlgebra.single (evalBarHead h (Function.update w i (neErase (w i) x h2)))
                  ((c * zSign (prefixDeg w i + r.val) : ℤ) : k)) := by
          refine Finset.sum_nbij'
            (fun x ↦ if hmem : x ∈ (w i).1 then
              ⟨rankIn (w i).1 x, by
                have hle : (w i).1.filter (· < x) ⊆ (w i).1 := Finset.filter_subset _ _
                have hlt : ((w i).1.filter (· < x)).card < (w i).1.card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hle, fun heq ↦ by
                    rw [← heq] at hmem; exact lt_irrefl x (Finset.mem_filter.1 hmem).2⟩)
                rw [rankIn_eq]; have := card_eq_neDeg_add_one (w i); omega⟩
              else 0)
            (fun r ↦ faceEmb (w i) (r.cast (by omega)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun r _ ↦ faceEmb_mem (w i) _)
            (fun x hx ↦ by
              simp only [hx, ↓reduceDIte]
              have hmem : x ∈ Set.range (faceEmb (w i)) := by
                rw [faceEmb, Finset.range_orderEmbOfFin]; exact hx
              rcases hmem with ⟨j, rfl⟩
              exact congrArg (faceEmb (w i)) (Fin.ext (by simp [rankIn_faceEmb])))
            (fun r _ ↦ by
              simp only [faceEmb_mem (w i) _, ↓reduceDIte]
              apply Fin.ext; dsimp only; rw [rankIn_faceEmb]; rfl)
            (fun x hx ↦ by
              simp only [hx, ↓reduceDIte]
              have hmem : x ∈ Set.range (faceEmb (w i)) := by
                rw [faceEmb, Finset.range_orderEmbOfFin]; exact hx
              rcases hmem with ⟨j, rfl⟩
              rw [evalBar_single, dite_eq_left_of_eq_true (eq_true (htot_er _ hx))]
              have harg : faceEmb (w i) (Fin.cast (by omega)
                  (⟨rankIn (w i).1 (faceEmb (w i) j), by
                    have hle : (w i).1.filter (· < faceEmb (w i) j) ⊆ (w i).1 :=
                      Finset.filter_subset _ _
                    have hlt : ((w i).1.filter (· < faceEmb (w i) j)).card < (w i).1.card :=
                      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hle, fun heq ↦ by
                        rw [← heq] at hx; exact lt_irrefl _ (Finset.mem_filter.1 hx).2⟩)
                    rw [rankIn_eq]; have := card_eq_neDeg_add_one (w i); omega⟩ : Fin (n + 2))) =
                  faceEmb (w i) j :=
                congrArg (faceEmb (w i)) (Fin.ext (by simp [rankIn_faceEmb]))
              have hcongr : ∀ (x₁ x₂ : Fin (a + 1)) (hx₁ : x₁ ∈ (w i).1) (hx₂ : x₂ ∈ (w i).1),
                  x₁ = x₂ →
                  Finsupp.single (evalBarIdx h (Function.update w i (neErase (w i) x₁ h2))
                      (htot_er x₁ hx₁))
                    (MonoidAlgebra.single
                      (evalBarHead h (Function.update w i (neErase (w i) x₁ h2)))
                      ((c * zSign (prefixDeg w i + rankIn (w i).1 (faceEmb (w i) j)) : ℤ) : k)) =
                  Finsupp.single (evalBarIdx h (Function.update w i (neErase (w i) x₂ h2))
                      (htot_er x₂ hx₂))
                    (MonoidAlgebra.single
                      (evalBarHead h (Function.update w i (neErase (w i) x₂ h2)))
                      ((c * zSign (prefixDeg w i +
                        rankIn (w i).1 (faceEmb (w i) j)) : ℤ) : k)) := by
                rintro _ _ hx₁ hx₂ rfl; rfl
              exact hcongr _ _ hx (faceEmb_mem (w i) _) harg.symm)
        rw [hsum_r, mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _),
          Finsupp.mapRange_single, mapRange_mulLeft_finset_sum]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Finsupp.mapRange_single, MonoidAlgebra.single_mul_single, smul_add,
          Finset.smul_sum, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have hpd : degPrefix (evalBarIdx h w hw).deg i = prefixDeg w i :=
          (prefixDeg_eq w i).symm
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
        · refine congrArg₂ Finsupp.single ?_ ?_
          · refine (TensorBarIdx.ext_iff' _ _).2 ⟨?_, ?_⟩
            · funext l; by_cases hli : l = i
              · subst hli
                simp only [updateBarIdx_deg, evalBarIdx, Function.update_self]
                conv_rhs =>
                  rw [neDeg_eq, neErase_val, Finset.card_erase_of_mem (faceEmb_mem (w l) _),
                    card_eq_neDeg_add_one]
                omega
              · simp [updateBarIdx_deg, evalBarIdx, Function.update_of_ne hli]
            · refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
              obtain rfl : l₁ = l₂ := eq_of_heq hl
              by_cases hli : l₁ = i
              · subst hli
                let x0 := faceEmb (w l₁) ((0 : Fin (n + 2)).cast (by omega))
                have hlen : Function.update (evalBarIdx h w hw).deg l₁ n l₁ =
                    neDeg (Function.update w l₁ (neErase (w l₁) x0 h2) l₁) := by
                  rw [Function.update_self, Function.update_self]
                  conv_rhs =>
                    rw [neDeg_eq, neErase_val, Finset.card_erase_of_mem
                      (faceEmb_mem (w l₁) ((0 : Fin (n + 2)).cast (by omega))),
                      card_eq_neDeg_add_one]
                  omega
                refine Function.hfunext (congrArg Fin hlen) fun a₁ a₂ ha ↦ ?_
                have hav := fin_heq_val hlen ha
                refine heq_of_eq ?_
                have ha1 : a₁.val < n :=
                  lt_of_lt_of_eq a₁.isLt (by rw [updateBarIdx_deg, Function.update_self])
                let a₂' : Fin (neDeg (neErase (w l₁) x0 h2)) :=
                  a₂.cast (by dsimp only [evalBarIdx]; rw [Function.update_self])
                have heft : ∀ (s₁ s₂ : NEFinset a) (hs : s₁ = s₂)
                    (k₁ : Fin (neDeg s₁)) (k₂ : Fin (neDeg s₂)), k₁.val = k₂.val →
                    evalBarFaceTuple h s₁ k₁ = evalBarFaceTuple h s₂ k₂ := by
                  rintro s _ rfl k₁ k₂ hk; exact congrArg (evalBarFaceTuple h s) (Fin.ext hk)
                have hrhs : evalBarFaceTuple h
                      (Function.update w l₁ (neErase (w l₁) x0 h2) l₁) a₂ =
                    evalBarFaceTuple h (neErase (w l₁) x0 h2) a₂' :=
                  heft _ _ (Function.update_self l₁ _ w) _ _ rfl
                rw [updateBarIdx_tuple_self]
                simp only [evalBarIdx]
                rw [hrhs]
                dsimp only [Function.comp_apply, evalBarFaceTuple]
                have h1 := faceEmb_neErase (w l₁) h2 hn 0 ⟨a₁.val, by omega⟩
                have h2'' := faceEmb_neErase (w l₁) h2 hn 0 ⟨a₁.val + 1, by omega⟩
                have hc1 : Fin.cast (by
                    have := Finset.card_erase_of_mem
                      (faceEmb_mem (w l₁) ((0 : Fin (n + 2)).cast (by omega)))
                    rw [neDeg_eq, neErase_val, this, card_eq_neDeg_add_one, hn]; omega)
                    (⟨a₁.val, by omega⟩ : Fin (n + 1)) = a₂'.castSucc :=
                  Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, a₂']; omega)
                have hc2 : Fin.cast (by
                    have := Finset.card_erase_of_mem
                      (faceEmb_mem (w l₁) ((0 : Fin (n + 2)).cast (by omega)))
                    rw [neDeg_eq, neErase_val, this, card_eq_neDeg_add_one, hn]; omega)
                    (⟨a₁.val + 1, by omega⟩ : Fin (n + 1)) = a₂'.succ :=
                  Fin.ext (by simp only [Fin.val_cast, Fin.val_succ, a₂']; omega)
                rw [hc1] at h1; rw [hc2] at h2''; rw [h1, h2'']
                exact congrArg₂
                  (fun x y : Fin (a + 1) ↦ (prefixProd x.val h)⁻¹ * prefixProd y.val h)
                  (congrArg (faceEmb (w l₁)) (Fin.ext (by
                    dsimp only [Fin.cast]; simp [Fin.succAbove])))
                  (congrArg (faceEmb (w l₁)) (Fin.ext (by
                    dsimp only [Fin.cast]; simp [Fin.succAbove])))
              · let x0 := faceEmb (w i) ((0 : Fin (n + 2)).cast (by omega))
                have hlen : Function.update (evalBarIdx h w hw).deg i n l₁ =
                    neDeg (Function.update w i (neErase (w i) x0 h2) l₁) := by
                  simp [Function.update_of_ne hli, evalBarIdx]
                refine Function.hfunext (congrArg Fin hlen) fun a₁ a₂ ha ↦ ?_
                have hav := fin_heq_val hlen ha
                have heft : ∀ (s₁ s₂ : NEFinset a) (hs : s₁ = s₂)
                    (k₁ : Fin (neDeg s₁)) (k₂ : Fin (neDeg s₂)), k₁.val = k₂.val →
                    evalBarFaceTuple h s₁ k₁ = evalBarFaceTuple h s₂ k₂ := by
                  rintro s _ rfl k₁ k₂ hk; exact congrArg (evalBarFaceTuple h s) (Fin.ext hk)
                rw [updateBarIdx_tuple_of_ne _ _ _ _ hli]
                simp only [evalBarIdx, Function.comp_apply]
                exact heq_of_eq (heft _ _ (Function.update_of_ne hli _ w).symm _ _ hav)
          · refine congrArg₂ MonoidAlgebra.single ?_ ?_
            · funext l; by_cases hli : l = i
              · subst hli
                simp only [Pi.mul_apply, Pi.mulSingle_eq_same, evalBarHead,
                  evalBarFaceHead, evalBarIdx]
                let x0 := faceEmb (w l) ((0 : Fin (n + 2)).cast (by omega))
                have h1 := faceEmb_neErase (w l) h2 hn 0 0
                have hc0 : Fin.cast (by
                    have := Finset.card_erase_of_mem
                      (faceEmb_mem (w l) ((0 : Fin (n + 2)).cast (by omega)))
                    rw [neDeg_eq, neErase_val, this, card_eq_neDeg_add_one, hn]; omega)
                    (0 : Fin (n + 1)) = (0 : Fin (neDeg (neErase (w l) x0 h2) + 1)) :=
                  Fin.ext rfl
                rw [hc0] at h1
                change prefixProd (faceEmb (w l) 0).val h *
                    evalBarFaceTuple h (w l) (Fin.cast (by omega) (0 : Fin (n + 1))) =
                  prefixProd (faceEmb (Function.update w l (neErase (w l) x0 h2) l) 0).val h
                rw [Function.update_self, h1]
                dsimp only [evalBarFaceTuple]
                have h01 : (faceEmb (w l) (Fin.cast (by omega)
                      ((0 : Fin (n + 2)).succAbove 0))).val =
                    (faceEmb (w l) (Fin.succ (Fin.cast (by omega) (0 : Fin (n + 1))))).val :=
                  congrArg Fin.val (congrArg (faceEmb (w l)) (Fin.ext (by simp [Fin.succAbove])))
                have h00' : (faceEmb (w l) (Fin.castSucc (Fin.cast (by omega)
                      (0 : Fin (n + 1))))).val =
                    (faceEmb (w l) 0).val :=
                  congrArg Fin.val (congrArg (faceEmb (w l)) (Fin.ext rfl))
                rw [h01, h00', mul_inv_cancel_left]
              · simp [Pi.mul_apply, Pi.mulSingle_eq_of_ne hli, evalBarHead,
                  Function.update_of_ne hli]
            · rw [hpd, Fin.val_zero, add_zero, Int.cast_mul, mul_comm]
        · refine congrArg₂ Finsupp.single ?_ ?_
          · refine (TensorBarIdx.ext_iff' _ _).2 ⟨?_, ?_⟩
            · funext l; by_cases hli : l = i
              · subst hli
                simp only [updateBarIdx_deg, evalBarIdx, Function.update_self]
                conv_rhs =>
                  rw [neDeg_eq, neErase_val, Finset.card_erase_of_mem (faceEmb_mem (w l) _),
                    card_eq_neDeg_add_one]
                omega
              · simp [updateBarIdx_deg, evalBarIdx, Function.update_of_ne hli]
            · refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
              obtain rfl : l₁ = l₂ := eq_of_heq hl
              by_cases hli : l₁ = i
              · subst hli
                let xj := faceEmb (w l₁) (j.succ.cast (by omega : n + 2 = neDeg (w l₁) + 1))
                have hlen : Function.update (evalBarIdx h w hw).deg l₁ n l₁ =
                    neDeg (Function.update w l₁ (neErase (w l₁) xj h2) l₁) := by
                  rw [Function.update_self, Function.update_self]
                  conv_rhs =>
                    rw [neDeg_eq, neErase_val, Finset.card_erase_of_mem
                      (faceEmb_mem (w l₁) (j.succ.cast (by omega : n + 2 = neDeg (w l₁) + 1))),
                      card_eq_neDeg_add_one]
                  omega
                refine Function.hfunext (congrArg Fin hlen) fun a₁ a₂ ha ↦ ?_
                have hav := fin_heq_val hlen ha
                refine heq_of_eq ?_
                have ha1 : a₁.val < n :=
                  lt_of_lt_of_eq a₁.isLt (by rw [updateBarIdx_deg, Function.update_self])
                let a₂' : Fin (neDeg (neErase (w l₁) xj h2)) :=
                  a₂.cast (by dsimp only [evalBarIdx]; rw [Function.update_self])
                have heft : ∀ (s₁ s₂ : NEFinset a) (hs : s₁ = s₂)
                    (k₁ : Fin (neDeg s₁)) (k₂ : Fin (neDeg s₂)), k₁.val = k₂.val →
                    evalBarFaceTuple h s₁ k₁ = evalBarFaceTuple h s₂ k₂ := by
                  rintro s _ rfl k₁ k₂ hk; exact congrArg (evalBarFaceTuple h s) (Fin.ext hk)
                have hrhs : evalBarFaceTuple h
                      (Function.update w l₁ (neErase (w l₁) xj h2) l₁) a₂ =
                    evalBarFaceTuple h (neErase (w l₁) xj h2) a₂' :=
                  heft _ _ (Function.update_self l₁ _ w) _ _ rfl
                rw [updateBarIdx_tuple_self]
                simp only [evalBarIdx]
                rw [hrhs]
                dsimp only [evalBarFaceTuple]
                have h1 := faceEmb_neErase (w l₁) h2 hn j.succ ⟨a₁.val, by omega⟩
                have h2'' := faceEmb_neErase (w l₁) h2 hn j.succ ⟨a₁.val + 1, by omega⟩
                have hc1 : Fin.cast (by
                    have := Finset.card_erase_of_mem
                      (faceEmb_mem (w l₁) (j.succ.cast (by omega : n + 2 = neDeg (w l₁) + 1)))
                    rw [neDeg_eq, neErase_val, this, card_eq_neDeg_add_one, hn]; omega)
                    (⟨a₁.val, by omega⟩ : Fin (n + 1)) = a₂'.castSucc :=
                  Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, a₂']; omega)
                have hc2 : Fin.cast (by
                    have := Finset.card_erase_of_mem
                      (faceEmb_mem (w l₁) (j.succ.cast (by omega : n + 2 = neDeg (w l₁) + 1)))
                    rw [neDeg_eq, neErase_val, this, card_eq_neDeg_add_one, hn]; omega)
                    (⟨a₁.val + 1, by omega⟩ : Fin (n + 1)) = a₂'.succ :=
                  Fin.ext (by simp only [Fin.val_cast, Fin.val_succ, a₂']; omega)
                rw [hc1] at h1; rw [hc2] at h2''; rw [h1, h2'']
                let a₁' : Fin n := ⟨a₁.val, ha1⟩
                change j.contractNth (· * ·) (evalBarFaceTuple h (w l₁) ∘
                    Fin.cast (by omega : n + 1 = neDeg (w l₁))) a₁' = _
                rcases lt_trichotomy a₁.val j.val with hlt | heq | hgt
                · rw [Fin.contractNth_apply_of_lt j _ _ a₁' hlt]
                  simp only [Function.comp_apply, evalBarFaceTuple]
                  exact congrArg₂
                    (fun x y : Fin (a + 1) ↦ (prefixProd x.val h)⁻¹ * prefixProd y.val h)
                    (congrArg (faceEmb (w l₁)) (Fin.ext (by
                      simp only [Fin.val_cast, Fin.val_castSucc, Fin.succAbove, Fin.lt_def,
                        Fin.val_succ, a₁']
                      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
                    (congrArg (faceEmb (w l₁)) (Fin.ext (by
                      simp only [Fin.val_cast, Fin.val_succ, Fin.succAbove, Fin.lt_def,
                        Fin.val_castSucc, a₁']
                      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
                · rw [Fin.contractNth_apply_of_eq j _ _ a₁' heq]
                  simp only [Function.comp_apply, evalBarFaceTuple]
                  have he1 : faceEmb (w l₁) (Fin.cast (by omega)
                        (j.succ.succAbove ⟨a₁.val, by omega⟩)) =
                      faceEmb (w l₁) (Fin.castSucc (Fin.cast (by omega) a₁'.castSucc)) :=
                    congrArg (faceEmb (w l₁)) (Fin.ext (by
                      simp only [Fin.val_cast, Fin.val_castSucc, Fin.succAbove, Fin.lt_def,
                        Fin.val_succ, a₁']
                      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega))
                  have he2 : faceEmb (w l₁) (Fin.cast (by omega)
                        (j.succ.succAbove ⟨a₁.val + 1, by omega⟩)) =
                      faceEmb (w l₁) (Fin.succ (Fin.cast (by omega) a₁'.succ)) :=
                    congrArg (faceEmb (w l₁)) (Fin.ext (by
                      simp only [Fin.val_cast, Fin.val_succ, Fin.succAbove, Fin.lt_def,
                        Fin.val_castSucc, a₁']
                      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega))
                  have hmid : faceEmb (w l₁) (Fin.succ (Fin.cast (by omega) a₁'.castSucc)) =
                      faceEmb (w l₁) (Fin.castSucc (Fin.cast (by omega) a₁'.succ)) :=
                    congrArg (faceEmb (w l₁)) (Fin.ext (by simp))
                  rw [he1, he2, hmid]; group
                · rw [Fin.contractNth_apply_of_gt j _ _ a₁' hgt]
                  simp only [Function.comp_apply, evalBarFaceTuple]
                  exact congrArg₂
                    (fun x y : Fin (a + 1) ↦ (prefixProd x.val h)⁻¹ * prefixProd y.val h)
                    (congrArg (faceEmb (w l₁)) (Fin.ext (by
                      simp only [Fin.val_cast, Fin.val_castSucc, Fin.succAbove, Fin.lt_def,
                        Fin.val_succ, a₁']
                      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
                    (congrArg (faceEmb (w l₁)) (Fin.ext (by
                      simp only [Fin.val_cast, Fin.val_succ, Fin.succAbove, Fin.lt_def,
                        Fin.val_castSucc, a₁']
                      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
              · let xj := faceEmb (w i) (j.succ.cast (by omega : n + 2 = neDeg (w i) + 1))
                have hlen : Function.update (evalBarIdx h w hw).deg i n l₁ =
                    neDeg (Function.update w i (neErase (w i) xj h2) l₁) := by
                  simp [Function.update_of_ne hli, evalBarIdx]
                refine Function.hfunext (congrArg Fin hlen) fun a₁ a₂ ha ↦ ?_
                have hav := fin_heq_val hlen ha
                have heft : ∀ (s₁ s₂ : NEFinset a) (hs : s₁ = s₂)
                    (k₁ : Fin (neDeg s₁)) (k₂ : Fin (neDeg s₂)), k₁.val = k₂.val →
                    evalBarFaceTuple h s₁ k₁ = evalBarFaceTuple h s₂ k₂ := by
                  rintro s _ rfl k₁ k₂ hk; exact congrArg (evalBarFaceTuple h s) (Fin.ext hk)
                rw [updateBarIdx_tuple_of_ne _ _ _ _ hli]
                simp only [evalBarIdx]
                exact heq_of_eq (heft _ _ (Function.update_of_ne hli _ w).symm _ _ hav)
          · refine congrArg₂ MonoidAlgebra.single ?_ ?_
            · funext l; by_cases hli : l = i
              · subst hli
                simp only [evalBarHead, evalBarFaceHead]
                let xj := faceEmb (w l) (j.succ.cast (by omega : n + 2 = neDeg (w l) + 1))
                have h1 := faceEmb_neErase (w l) h2 hn j.succ 0
                have hc0 : Fin.cast (by
                    have := Finset.card_erase_of_mem
                      (faceEmb_mem (w l) (j.succ.cast (by omega : n + 2 = neDeg (w l) + 1)))
                    rw [neDeg_eq, neErase_val, this, card_eq_neDeg_add_one, hn]; omega)
                    (0 : Fin (n + 1)) = (0 : Fin (neDeg (neErase (w l) xj h2) + 1)) :=
                  Fin.ext rfl
                rw [hc0] at h1
                change prefixProd (faceEmb (w l) 0).val h =
                  prefixProd (faceEmb (Function.update w l (neErase (w l) xj h2) l) 0).val h
                rw [Function.update_self, h1]
                exact congrArg (fun v : Fin (a + 1) ↦ prefixProd v.val h)
                  (congrArg (faceEmb (w l)) (Fin.ext (by
                    rw [Fin.val_cast, Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]
                    rfl)))
              · simp [evalBarHead, Function.update_of_ne hli]
            · rw [hpd, zSign_add, Int.cast_mul, Int.cast_mul, Fin.val_succ,
                zSign_cast_eq k (j.val + 1)]
              ring
      · have hn2 : ¬ 2 ≤ (w i).1.card := by
          change ¬ 0 < neDeg (w i) at hpos; rw [neDeg_eq] at hpos; omega
        simp only [hpos, hn2, ↓reduceDIte, Finsupp.mapRange_zero]
    · simp only [hw, ↓reduceDIte, map_zero]
      symm
      have hsum0 : ∑ i : Fin p,
          (if h2 : 2 ≤ (w i).1.card then
            ∑ x ∈ (w i).1,
              evalBar k H p a m h (Finsupp.single (Function.update w i (neErase (w i) x h2))
                (zSign (prefixDeg w i + rankIn (w i).1 x)))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with h2
        · refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [evalBar_single]
          have hne : totDeg (Function.update w i (neErase (w i) x h2)) ≠ m := by
            intro hEq; apply hw
            have h1 := Finset.add_sum_erase _ (fun l ↦ neDeg (w l)) (Finset.mem_univ i)
            have h2' := Finset.add_sum_erase _
              (fun l ↦ neDeg (Function.update w i (neErase (w i) x h2) l)) (Finset.mem_univ i)
            rw [Function.update_self] at h2'
            have hrest : ∑ l ∈ Finset.univ.erase i,
                  neDeg (Function.update w i (neErase (w i) x h2) l) =
                ∑ l ∈ Finset.univ.erase i, neDeg (w l) :=
              Finset.sum_congr rfl fun l hl ↦ by
                rw [Function.update_of_ne (Finset.mem_erase.1 hl).1]
            rw [hrest] at h2'
            have hcard := Finset.card_erase_of_mem hx
            have hdeg_er : neDeg (neErase (w i) x h2) + 1 = neDeg (w i) := by
              rw [neDeg_eq, neDeg_eq, neErase_val, hcard]; omega
            rw [totDeg_eq] at hEq ⊢; omega
          simp [hne]
        · rfl
      rw [hsum0, smul_zero]

/-- `evalBar` intertwines `faceMap 0` with diagonal left multiplication by `h 0`
(`\label{thm:sct-wsb-evalbar}`). -/
theorem evalBar_faceMap_zero (k : Type) [CommRing k] (p a m : ℕ) (h : Fin (a + 1) → H)
    (v : CubeChains a p) :
    evalBar k H p (a + 1) m h (faceMap 0 v) =
      (free k (Fin p → H) (TensorBarIdx H p m)).ρ (fun _ ↦ h 0)
        (evalBar k H p a m (fun j ↦ h j.succ) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w c =>
    rw [faceMap_single, evalBar_single, evalBar_single]
    have htot : totDeg (basisCoface 0 w) = totDeg w := by
      simp [totDeg_eq, basisCoface_apply, neDeg_neCoface]
    by_cases hw : totDeg w = m
    · have hw' : totDeg (basisCoface 0 w) = m := htot.trans hw
      have hrho : (free k (Fin p → H) (TensorBarIdx H p m)).ρ (fun _ ↦ h 0)
            (Finsupp.single (evalBarIdx (fun j ↦ h j.succ) w hw)
              (MonoidAlgebra.single (evalBarHead (fun j ↦ h j.succ) w) (c : k))) =
          Finsupp.single (evalBarIdx (fun j ↦ h j.succ) w hw)
            (MonoidAlgebra.single ((fun _ ↦ h 0) * evalBarHead (fun j ↦ h j.succ) w) (c : k)) := by
        simp [Rep.free, Representation.ofMulAction_single]
      rw [dite_eq_left_of_eq_true (eq_true hw'), dite_eq_left_of_eq_true (eq_true hw), hrho]
      refine congrArg₂ Finsupp.single ?_ ?_
      · refine (TensorBarIdx.ext_iff' _ _).2
          ⟨by funext i; simp [evalBarIdx, neDeg_neCoface], ?_⟩
        refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
        obtain rfl : i₁ = i₂ := eq_of_heq hi
        have hdeg : (evalBarIdx h (basisCoface 0 w) hw').deg i₁ =
            (evalBarIdx (fun j ↦ h j.succ) w hw).deg i₁ := by
          dsimp only [evalBarIdx]; rw [basisCoface_apply, neDeg_neCoface]
        refine Function.hfunext (congrArg Fin hdeg) fun j₁ j₂ hj ↦ ?_
        have hjv := fin_heq_val hdeg hj
        refine heq_of_eq ?_
        let j₁' : Fin (neDeg (basisCoface 0 w i₁)) := j₁
        let j₂' : Fin (neDeg (w i₁)) := j₂
        change evalBarFaceTuple h (basisCoface 0 w i₁) j₁' =
          evalBarFaceTuple (fun j ↦ h j.succ) (w i₁) j₂'
        dsimp only [evalBarFaceTuple]
        have hfe : ∀ (s₁ s₂ : NEFinset (a + 1)) (hs : s₁ = s₂)
            (k₁ : Fin (neDeg s₁ + 1)) (k₂ : Fin (neDeg s₂ + 1)), k₁.val = k₂.val →
            faceEmb s₁ k₁ = faceEmb s₂ k₂ := by
          rintro s _ rfl k₁ k₂ hk; exact congrArg (faceEmb s) (Fin.ext hk)
        have hb1 : faceEmb (basisCoface 0 w i₁) j₁'.castSucc =
            faceEmb (neCoface 0 (w i₁)) (j₂'.castSucc.cast (by rw [neDeg_neCoface])) :=
          hfe _ _ (basisCoface_apply 0 w i₁) _ _ hjv
        have hb2 : faceEmb (basisCoface 0 w i₁) j₁'.succ =
            faceEmb (neCoface 0 (w i₁)) (j₂'.succ.cast (by rw [neDeg_neCoface])) :=
          hfe _ _ (basisCoface_apply 0 w i₁) _ _ (congrArg (· + 1) hjv)
        rw [hb1, hb2, faceEmb_neCoface, faceEmb_neCoface, prefixProd_coface_zero,
          prefixProd_coface_zero]
        group
      · congr 1; funext i
        simp only [evalBarHead, evalBarFaceHead, Pi.mul_apply]
        have hfe : ∀ (s₁ s₂ : NEFinset (a + 1)) (hs : s₁ = s₂)
            (k₁ : Fin (neDeg s₁ + 1)) (k₂ : Fin (neDeg s₂ + 1)), k₁.val = k₂.val →
            faceEmb s₁ k₁ = faceEmb s₂ k₂ := by
          rintro s _ rfl k₁ k₂ hk; exact congrArg (faceEmb s) (Fin.ext hk)
        have hb0 : faceEmb (basisCoface 0 w i) 0 =
            faceEmb (neCoface 0 (w i))
              ((0 : Fin (neDeg (w i) + 1)).cast (by rw [neDeg_neCoface])) :=
          hfe _ _ (basisCoface_apply 0 w i) _ _ rfl
        rw [hb0, faceEmb_neCoface, prefixProd_coface_zero]
    · have hw' : totDeg (basisCoface 0 w) ≠ m := by omega
      simp [hw, hw']

/-- `evalBar` intertwines `faceMap j.succ` with bar contraction `j.contractNth (· * ·) h`
(`\label{thm:sct-wsb-evalbar}`). -/
theorem evalBar_faceMap_succ (k : Type) [CommRing k] (p a m : ℕ) (h : Fin (a + 1) → H)
    (j : Fin (a + 1)) (v : CubeChains a p) :
    evalBar k H p (a + 1) m h (faceMap j.succ v) =
      evalBar k H p a m (j.contractNth (· * ·) h) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w c =>
    rw [faceMap_single, evalBar_single, evalBar_single]
    have htot : totDeg (basisCoface j.succ w) = totDeg w := by
      simp [totDeg_eq, basisCoface_apply, neDeg_neCoface]
    by_cases hw : totDeg w = m
    · have hw' : totDeg (basisCoface j.succ w) = m := htot.trans hw
      rw [dite_eq_left_of_eq_true (eq_true hw'), dite_eq_left_of_eq_true (eq_true hw)]
      refine congrArg₂ Finsupp.single ?_ ?_
      · refine (TensorBarIdx.ext_iff' _ _).2
          ⟨by funext i; simp [evalBarIdx, neDeg_neCoface], ?_⟩
        refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
        obtain rfl : i₁ = i₂ := eq_of_heq hi
        have hdeg : (evalBarIdx h (basisCoface j.succ w) hw').deg i₁ =
            (evalBarIdx (j.contractNth (· * ·) h) w hw).deg i₁ := by
          dsimp only [evalBarIdx]; rw [basisCoface_apply, neDeg_neCoface]
        refine Function.hfunext (congrArg Fin hdeg) fun j₁ j₂ hj ↦ ?_
        have hjv := fin_heq_val hdeg hj
        refine heq_of_eq ?_
        let j₁' : Fin (neDeg (basisCoface j.succ w i₁)) := j₁
        let j₂' : Fin (neDeg (w i₁)) := j₂
        change evalBarFaceTuple h (basisCoface j.succ w i₁) j₁' =
          evalBarFaceTuple (j.contractNth (· * ·) h) (w i₁) j₂'
        dsimp only [evalBarFaceTuple]
        have hfe : ∀ (s₁ s₂ : NEFinset (a + 1)) (hs : s₁ = s₂)
            (k₁ : Fin (neDeg s₁ + 1)) (k₂ : Fin (neDeg s₂ + 1)), k₁.val = k₂.val →
            faceEmb s₁ k₁ = faceEmb s₂ k₂ := by
          rintro s _ rfl k₁ k₂ hk; exact congrArg (faceEmb s) (Fin.ext hk)
        have hb1 : faceEmb (basisCoface j.succ w i₁) j₁'.castSucc =
            faceEmb (neCoface j.succ (w i₁)) (j₂'.castSucc.cast (by rw [neDeg_neCoface])) :=
          hfe _ _ (basisCoface_apply j.succ w i₁) _ _ hjv
        have hb2 : faceEmb (basisCoface j.succ w i₁) j₁'.succ =
            faceEmb (neCoface j.succ (w i₁)) (j₂'.succ.cast (by rw [neDeg_neCoface])) :=
          hfe _ _ (basisCoface_apply j.succ w i₁) _ _ (congrArg (· + 1) hjv)
        rw [hb1, hb2, faceEmb_neCoface, faceEmb_neCoface, prefixProd_coface_succ,
          prefixProd_coface_succ]
      · congr 1; funext i
        simp only [evalBarHead, evalBarFaceHead]
        have hfe : ∀ (s₁ s₂ : NEFinset (a + 1)) (hs : s₁ = s₂)
            (k₁ : Fin (neDeg s₁ + 1)) (k₂ : Fin (neDeg s₂ + 1)), k₁.val = k₂.val →
            faceEmb s₁ k₁ = faceEmb s₂ k₂ := by
          rintro s _ rfl k₁ k₂ hk; exact congrArg (faceEmb s) (Fin.ext hk)
        have hb0 : faceEmb (basisCoface j.succ w i) 0 =
            faceEmb (neCoface j.succ (w i))
              ((0 : Fin (neDeg (w i) + 1)).cast (by rw [neDeg_neCoface])) :=
          hfe _ _ (basisCoface_apply j.succ w i) _ _ rfl
        rw [hb0, faceEmb_neCoface, prefixProd_coface_succ]
    · have hw' : totDeg (basisCoface j.succ w) ≠ m := by omega
      simp [hw, hw']

/-- Koszul-signed cyclic shift action of `c : Cyc p` on `free k (Fin p → H) (TensorBarIdx H p m)`
(`\label{def:sct-wsb-evalbar}`). -/
@[expose] def cycShiftBar (k : Type) [CommRing k] (G : Type) [Group G] (p m : ℕ) [NeZero p]
    (c : Cyc p) :
    (free k (Fin p → G) (TensorBarIdx G p m)).V →ₗ[k]
      (free k (Fin p → G) (TensorBarIdx G p m)).V :=
  Finsupp.lsum k fun x ↦
    (Finsupp.lsum k fun g : Fin p → G ↦
      LinearMap.toSpanSingleton k _
        (Finsupp.single (cycActBar c x)
          (MonoidAlgebra.single (fun i ↦ g (c⁻¹ • i)) (cycActSign c x.deg : k)))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma cycShiftBar_single (k : Type) [CommRing k] (p m : ℕ) [NeZero p] (c : Cyc p)
    (x : TensorBarIdx H p m) (g : Fin p → H) (r : k) :
    cycShiftBar k H p m c (Finsupp.single x (MonoidAlgebra.single g r)) =
      Finsupp.single (cycActBar c x)
        (MonoidAlgebra.single (fun i ↦ g (c⁻¹ • i)) (r * (cycActSign c x.deg : k))) := by
  simp [cycShiftBar, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul]

lemma cycShiftBar_one (k : Type) [CommRing k] (p m : ℕ) [NeZero p]
    (v : (free k (Fin p → H) (TensorBarIdx H p m)).V) :
    cycShiftBar k H p m 1 v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x a =>
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, cycShiftBar_single, cycActBar_one, cycActSign_one, Int.cast_one,
        mul_one]
      simp
    | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
    | smul _ _ ha => rw [← Finsupp.smul_single, map_smul, ha]

lemma cycShiftBar_mul (k : Type) [CommRing k] (p m : ℕ) [NeZero p] (c₁ c₂ : Cyc p)
    (v : (free k (Fin p → H) (TensorBarIdx H p m)).V) :
    cycShiftBar k H p m (c₁ * c₂) v = cycShiftBar k H p m c₁ (cycShiftBar k H p m c₂ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x a =>
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, cycShiftBar_single, cycShiftBar_single, cycShiftBar_single,
        cycActBar_mul, cycActSign_mul, cycActBar_deg, Int.cast_mul]
      refine congrArg₂ Finsupp.single rfl (congrArg₂ MonoidAlgebra.single ?_ ?_)
      · funext i; rw [mul_inv_rev, mul_smul]
      · ring
    | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
    | smul _ _ ha => rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, ha]

/-- `evalBar` intertwines `cyclicShift` with `cycShiftBar (cycGen p)`
(`\label{thm:sct-wsb-evalbar}`). -/
theorem evalBar_cyclicShift (k : Type) [CommRing k] (p a m : ℕ) [NeZero p] (h : Fin a → H)
    (v : CubeChains a p) :
    evalBar k H p a m h (cyclicShift (NeZero.pos p) v) =
      cycShiftBar k H p m (cycGen p) (evalBar k H p a m h v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w c =>
    rw [cyclicShift_single, evalBar_single, evalBar_single]
    have htot : totDeg (cyclicPerm (NeZero.pos p) w) = totDeg w := by
      rw [totDeg_eq, totDeg_eq]
      exact Fintype.sum_equiv ⟨shiftIdx (NeZero.pos p), shiftIdxInv (NeZero.pos p),
        shiftIdxInv_inv (NeZero.pos p), shiftIdx_inv (NeZero.pos p)⟩ _ _ fun x ↦
        congrArg neDeg (cyclicPerm_apply (NeZero.pos p) w x)
    by_cases hw : totDeg w = m
    · have hw' : totDeg (cyclicPerm (NeZero.pos p) w) = m := htot.trans hw
      rw [dite_eq_left_of_eq_true (eq_true hw'), dite_eq_left_of_eq_true (eq_true hw),
        cycShiftBar_single, cycActBar_cycGen, cycActSign_cycGen]
      refine congrArg₂ Finsupp.single ?_ ?_
      · refine (TensorBarIdx.ext_iff' _ _).2
          ⟨by funext i; simp only [evalBarIdx, shiftBarIdx_deg, shiftDeg_apply, cyclicPerm_apply],
            ?_⟩
        refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
        obtain rfl : i₁ = i₂ := eq_of_heq hi
        have hdeg : (evalBarIdx h (cyclicPerm (NeZero.pos p) w) hw').deg i₁ =
            (shiftBarIdx (NeZero.pos p) (evalBarIdx h w hw)).deg i₁ := by
          simp only [evalBarIdx, shiftBarIdx_deg, shiftDeg_apply, cyclicPerm_apply]
        refine Function.hfunext (congrArg Fin hdeg) fun j₁ j₂ hj ↦ ?_
        have hjv := fin_heq_val hdeg hj
        refine heq_of_eq ?_
        rw [shiftBarIdx_tuple]; dsimp only [evalBarIdx]
        have hcp : cyclicPerm (NeZero.pos p) w i₁ = w (shiftIdx (NeZero.pos p) i₁) :=
          cyclicPerm_apply (NeZero.pos p) w i₁
        have hval : ∀ (s₁ s₂ : NEFinset a) (hs : s₁ = s₂)
            (k₁ : Fin (neDeg s₁)) (k₂ : Fin (neDeg s₂)), k₁.val = k₂.val →
            evalBarFaceTuple h s₁ k₁ = evalBarFaceTuple h s₂ k₂ := by
          rintro s _ rfl k₁ k₂ hk; exact congrArg (evalBarFaceTuple h s) (Fin.ext hk)
        exact hval _ _ hcp j₁ j₂ hjv
      · refine congrArg₂ MonoidAlgebra.single ?_ ?_
        · funext i; simp only [evalBarHead, cyclicPerm_apply, cycGen_inv_smul]
        · rw [Int.cast_mul]; congr 1
          rw [cyclicSign_eq, shiftDegSign_eq_zSign, degPrefix_eq_sum]
          simp only [evalBarIdx, prefixDeg_eq]
    · have hw' : totDeg (cyclicPerm (NeZero.pos p) w) ≠ m := by omega
      simp [hw, hw']

lemma evalBar_cyclicShift_pow (k : Type) [CommRing k] (p a m : ℕ) [NeZero p] (h : Fin a → H)
    (t : ℕ) (v : CubeChains a p) :
    evalBar k H p a m h (((cyclicShift (NeZero.pos p)) ^ t) v) =
      cycShiftBar k H p m (cycGen p ^ t) (evalBar k H p a m h v) := by
  induction t with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, cycShiftBar_one]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, evalBar_cyclicShift, ih, pow_succ', cycShiftBar_mul]

/-- Top-face evaluation of `evalBar` on `fun _ ↦ neUniv a`: yields `h^{⊗ p}` with group element `1`
(`\label{lem:sct-wsb-top-eval}`). -/
theorem evalBar_single_neUniv (k : Type) [CommRing k] (p a : ℕ) (h : Fin a → H) (c : ℤ) :
    evalBar k H p a (p * a) h (Finsupp.single (fun _ : Fin p ↦ neUniv a) c) =
      Finsupp.single
        ({ deg := fun _ ↦ a
           sum_deg := by simp
           tuple := fun _ ↦ h } : TensorBarIdx H p (p * a))
        (MonoidAlgebra.single 1 (c : k)) := by
  have hdeg : neDeg (neUniv a) = a := neDeg_neUniv_eq a
  have htot : totDeg (fun _ : Fin p ↦ neUniv a) = p * a := by
    simp [totDeg_eq, hdeg]
  rw [evalBar_single, dite_eq_left_of_eq_true (eq_true htot)]
  refine congrArg₂ Finsupp.single ?_ ?_
  · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by funext _; simp [evalBarIdx, hdeg], ?_⟩
    refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
    obtain rfl : i₁ = i₂ := eq_of_heq hi
    refine Function.hfunext (congrArg Fin hdeg) fun j₁ j₂ hj ↦ ?_
    have hjv := fin_heq_val hdeg hj
    refine heq_of_eq ?_
    let j₁' : Fin (neDeg (neUniv a)) := j₁
    change evalBarFaceTuple h (neUniv a) j₁' = h j₂
    dsimp only [evalBarFaceTuple]
    rw [faceEmb_neUniv, faceEmb_neUniv, Fin.val_castSucc, Fin.val_succ,
      prefixProd_succ_of_lt (by have := j₁'.isLt; omega : j₁'.val < a), inv_mul_cancel_left]
    exact congrArg h (Fin.ext hjv)
  · congr 1; funext i
    simp only [evalBarHead, evalBarFaceHead, Pi.one_apply]
    rw [faceEmb_neUniv, Fin.val_zero, prefixProd_zero]

end SimplexToBar

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathSimplexBar`:
`cycPairAug_wDiagElem_top` equals `1` at `(p, u, q) = (2, 1, 1)` and `(3, 1, 2)`, and
`evalBar_single_neUniv` evaluates `neUniv 1` on `Cyc 2` as `h^{⊗ 2}`. -/
theorem ground_and_sharpness_wreathSimplexBar :
    cycPairAug (ZMod 2) 2 (wDiagElem (ZMod 2) 2 1 ((2 - 1) * 1)) = 1 ∧
      cycPairAug (ZMod 3) 3 (wDiagElem (ZMod 3) 3 1 ((3 - 1) * 2)) = 1 ∧
      evalBar (ZMod 2) (Cyc 2) 2 1 (2 * 1) (fun _ ↦ cycGen 2)
          (Finsupp.single (fun _ : Fin 2 ↦ neUniv 1) 1) =
        Finsupp.single
          ({ deg := fun _ ↦ 1
             sum_deg := by simp
             tuple := fun _ _ ↦ cycGen 2 } : TensorBarIdx (Cyc 2) 2 (2 * 1))
          (MonoidAlgebra.single 1 1) :=
  ⟨cycPairAug_wDiagElem_top Nat.prime_two 1 1,
    cycPairAug_wDiagElem_top Nat.prime_three 1 2,
    evalBar_single_neUniv (ZMod 2) 2 1 (fun _ ↦ cycGen 2) 1⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathSimplexBar
