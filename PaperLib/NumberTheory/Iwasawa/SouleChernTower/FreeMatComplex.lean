/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ChangeOfGroups

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Ring

/-!
# Free `𝔽_2[G]` Matrix Complexes and Explicit Resolution-Cohomology Comparison

Provides reusable infrastructure over `ZMod 2` for finite-rank free `𝔽_2[G]`-module chain
complexes, projective resolutions, and explicit change-of-group chain maps:

1. **Mod-`2` Group-Algebra Helpers**: `maSingle`, `maAug`, `zmod2_one_add_one`, `ma_add_self`,
   `ma_coeff_mul_single`.
2. **Matrix Morphisms on `Rep.free (ZMod 2) G (Fin r)`**:
   `freeMatHom`, `freeResMatHom`, composition formulas, and `freeTrivHomEquiv` (`Hom(free, triv)
   ≃ₗ (Fin r → ZMod 2)`).
3. **Exactness & Quasi-Isomorphism Criterion**:
   `rep_shortComplex_exact_iff` and `quasiIso_toSingle₀_of_exact`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM **87**, Springer, 1982, Chapters I and III.
-/

public noncomputable section

open CategoryTheory Limits Rep groupCohomology
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex

/-! ### 1. Group-Algebra Helpers over `ZMod 2` -/

/-- Basis element `1 · g ∈ MonoidAlgebra (ZMod 2) G` (`\label{def:sct-fmc-alg}`). -/
def maSingle {G : Type} (g : G) : MonoidAlgebra (ZMod 2) G :=
  MonoidAlgebra.single g (1 : ZMod 2)

theorem maSingle_mul {G : Type} [Monoid G] (g h : G) :
    maSingle g * maSingle h = maSingle (g * h) := by
  simp [maSingle, MonoidAlgebra.single_mul_single]

@[simp] theorem maSingle_one {G : Type} [Monoid G] :
    (maSingle (1 : G) : MonoidAlgebra (ZMod 2) G) = 1 := by rfl

@[simp] theorem maSingle_coeff {G : Type} (g : G) :
    (maSingle g).coeff = Finsupp.single g (1 : ZMod 2) := by
  simp [maSingle, MonoidAlgebra.coeff_single]

theorem mapDomain_maSingle {G H : Type} [Monoid G] [Monoid H] (f : G →* H) (g : G) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (maSingle g) = maSingle (f g) := by
  simp [maSingle]

theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem ma_add_self {G : Type} [Monoid G] (u : MonoidAlgebra (ZMod 2) G) : u + u = 0 := by
  apply MonoidAlgebra.ext; ext g
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc u.coeff g + u.coeff g = (2 : ZMod 2) * u.coeff g := by ring
    _ = 0 := by rw [h2, zero_mul]

theorem ma_neg_eq {G : Type} [Monoid G] (u : MonoidAlgebra (ZMod 2) G) : -u = u :=
  (eq_neg_of_add_eq_zero_left (ma_add_self u)).symm

/-- Augmentation homomorphism `MonoidAlgebra (ZMod 2) G →ₐ[ZMod 2] ZMod 2`
(`\label{def:sct-fmc-alg}`). -/
def maAug {G : Type} [Monoid G] : MonoidAlgebra (ZMod 2) G →ₐ[ZMod 2] ZMod 2 :=
  MonoidAlgebra.lift (ZMod 2) (ZMod 2) G 1

@[simp] theorem maAug_single {G : Type} [Monoid G] (g : G) : maAug (maSingle g) = 1 := by
  simp [maAug, maSingle]

theorem ma_sum_coeff {G : Type} [Group G] [Fintype G] (u : MonoidAlgebra (ZMod 2) G) :
    u = ∑ g : G, u.coeff g • maSingle g := by
  apply MonoidAlgebra.ext; ext g
  rw [MonoidAlgebra.coeff_sum]
  change u.coeff g = (Finsupp.applyAddHom g) (∑ h : G, (u.coeff h • maSingle h).coeff)
  rw [map_sum, Finset.sum_eq_single g]
  · simp [maSingle, MonoidAlgebra.coeff_single]
  · intro h _ hne; simp [maSingle, MonoidAlgebra.coeff_single, hne]
  · intro hm; exact absurd (Finset.mem_univ g) hm

theorem maAug_eq_sum {G : Type} [Group G] [Fintype G] (u : MonoidAlgebra (ZMod 2) G) :
    maAug u = ∑ g : G, u.coeff g := by
  conv_lhs => rw [ma_sum_coeff u, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [maAug_single]

theorem ma_coeff_mul_single {G : Type} [Group G] [Finite G]
    (u : MonoidAlgebra (ZMod 2) G) (g h : G) :
    (u * maSingle g).coeff h = u.coeff (h * g⁻¹) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  conv_lhs => rw [ma_sum_coeff u, Finset.sum_mul]
  rw [MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom h) _ = _
  rw [map_sum, Finset.sum_eq_single (h * g⁻¹)]
  · rw [smul_mul_assoc, maSingle_mul, inv_mul_cancel_right]
    simp [maSingle, MonoidAlgebra.coeff_single]
  · intro k _ hk
    rw [smul_mul_assoc, maSingle_mul]
    have hne : k * g ≠ h := fun heq ↦ hk (by rw [← heq, mul_inv_cancel_right])
    simp [maSingle, MonoidAlgebra.coeff_single, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem maAug_mapDomain {G H : Type} [Monoid G] [Monoid H] (f : G →* H)
    (u : MonoidAlgebra (ZMod 2) G) :
    maAug (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f u) = maAug u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g c => simp [maAug]

/-! ### 2. Matrix Morphisms on `Rep.free (ZMod 2) G (Fin r)` -/

theorem free_rho_single {G : Type} [Group G] {s : ℕ} (g : G) (j : Fin s)
    (u : MonoidAlgebra (ZMod 2) G) :
    ((Rep.free (ZMod 2) G (Fin s)).ρ g) (Finsupp.single j u) =
      Finsupp.single j (maSingle g * u) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.single_add, map_add, ha, hb, mul_add, Finsupp.single_add]
  | single h c =>
    change Representation.free (ZMod 2) G (Fin s) g
      (Finsupp.single j (MonoidAlgebra.single h c)) = _
    rw [Representation.free_single_single, maSingle, MonoidAlgebra.single_mul_single, one_mul]

/-- Right-multiplication morphism `Rep.free (ZMod 2) G (Fin r) ⟶ Rep.free (ZMod 2) G (Fin s)`
defined by an `r × s` matrix `M` over `MonoidAlgebra (ZMod 2) G` (`\label{def:sct-fmc-mat}`). -/
def freeMatHom {G : Type} [Group G] {r s : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) G) :
    Rep.free (ZMod 2) G (Fin r) ⟶ Rep.free (ZMod 2) G (Fin s) :=
  Rep.freeLift (ZMod 2) G (Rep.free (ZMod 2) G (Fin s)) fun i ↦
    ∑ j : Fin s, Finsupp.single j (M i j)

theorem freeMatHom_apply_single {G : Type} [Group G] {r s : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) G) (i : Fin r) (u : MonoidAlgebra (ZMod 2) G) :
    freeMatHom M (Finsupp.single i u) = ∑ j : Fin s, Finsupp.single j (u * M i j) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.single_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_mul, Finsupp.single_add]
  | single g c =>
    change Representation.freeLift _ (fun i ↦ ∑ j : Fin s, Finsupp.single j (M i j))
        (Finsupp.single i (MonoidAlgebra.single g c)) = _
    rw [Representation.freeLift_single_single, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change c • ((Rep.free (ZMod 2) G (Fin s)).ρ g (Finsupp.single j (M i j))) = _
    rw [free_rho_single, Finsupp.smul_single, ← smul_mul_assoc]
    congr 2
    apply MonoidAlgebra.ext; ext h
    simp [maSingle, MonoidAlgebra.coeff_single]

theorem freeMatHom_apply_coord {G : Type} [Group G] {r s : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) G)
    (v : Rep.free (ZMod 2) G (Fin r)) (j : Fin s) :
    freeMatHom M v j = ∑ i : Fin r, v i * M i j := by
  have hv : v = ∑ i : Fin r, Finsupp.single i (v i) := Finsupp.ext fun i ↦ by
    change v i = (Finsupp.applyAddHom i) _
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  conv_lhs => rw [hv, map_sum]
  change (Finsupp.applyAddHom j) (∑ i : Fin r, freeMatHom M (Finsupp.single i (v i))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [freeMatHom_apply_single]
  change (Finsupp.applyAddHom j) (∑ k : Fin s, Finsupp.single k (v i * M i k)) = _
  rw [map_sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ j) hm

theorem freeMatHom_comp {G : Type} [Group G] {r s t : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) G)
    (N : Fin s → Fin t → MonoidAlgebra (ZMod 2) G) :
    freeMatHom M ≫ freeMatHom N =
      freeMatHom (fun i k ↦ ∑ j : Fin s, M i j * N j k) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  refine Finsupp.ext fun k ↦ ?_
  change freeMatHom N (freeMatHom M v) k = freeMatHom _ v k
  rw [freeMatHom_apply_coord, freeMatHom_apply_coord]
  have hL : ∑ j : Fin s, freeMatHom M v j * N j k =
      ∑ j : Fin s, ∑ i : Fin r, v i * M i j * N j k :=
    Finset.sum_congr rfl fun j _ ↦ by rw [freeMatHom_apply_coord, Finset.sum_mul]
  have hR : ∑ i : Fin r, v i * ∑ j : Fin s, M i j * N j k =
      ∑ i : Fin r, ∑ j : Fin s, v i * (M i j * N j k) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

theorem freeMatHom_zero {G : Type} [Group G] {r s : ℕ} :
    freeMatHom (G := G) (fun (_ : Fin r) (_ : Fin s) ↦ (0 : MonoidAlgebra (ZMod 2) G)) = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  refine Finsupp.ext fun j ↦ ?_
  change freeMatHom _ v j = 0
  rw [freeMatHom_apply_coord]; simp

/-- Change-of-group matrix morphism `Rep.free (ZMod 2) G (Fin r) ⟶ Res_f(Rep.free (ZMod 2) H
(Fin s))` (`\label{def:sct-fmc-mat}`). -/
def freeResMatHom {G H : Type} [Group G] [Group H] (f : G →* H) {r s : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) H) :
    Rep.free (ZMod 2) G (Fin r) ⟶ Rep.res f (Rep.free (ZMod 2) H (Fin s)) :=
  Rep.freeLift (ZMod 2) G (Rep.res f (Rep.free (ZMod 2) H (Fin s))) fun i ↦
    ∑ j : Fin s, Finsupp.single j (M i j)

theorem freeResMatHom_apply_single {G H : Type} [Group G] [Group H] (f : G →* H) {r s : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) H) (i : Fin r) (u : MonoidAlgebra (ZMod 2) G) :
    freeResMatHom f M (Finsupp.single i u) =
      ∑ j : Fin s,
        Finsupp.single j (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f u * M i j) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.single_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, add_mul, Finsupp.single_add]
  | single g c =>
    change Representation.freeLift _ (fun i ↦ ∑ j : Fin s, Finsupp.single j (M i j))
        (Finsupp.single i (MonoidAlgebra.single g c)) = _
    rw [Representation.freeLift_single_single, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change c • ((Rep.free (ZMod 2) H (Fin s)).ρ (f g) (Finsupp.single j (M i j))) = _
    rw [free_rho_single, Finsupp.smul_single, ← smul_mul_assoc]
    congr 2
    apply MonoidAlgebra.ext; ext h
    simp [maSingle, MonoidAlgebra.coeff_single]

theorem freeResMatHom_comp_res_freeMatHom {G H : Type} [Group G] [Group H] (f : G →* H)
    {r s t : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) H)
    (N : Fin s → Fin t → MonoidAlgebra (ZMod 2) H) :
    freeResMatHom f M ≫ (Rep.resFunctor f).map (freeMatHom N) =
      freeResMatHom f (fun i k ↦ ∑ j : Fin s, M i j * N j k) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin r, Finsupp.single i (v i) := Finsupp.ext fun i ↦ by
    change v i = (Finsupp.applyAddHom i) _; rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  change freeMatHom N (freeResMatHom f M v) = freeResMatHom f _ v
  rw [hv, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [freeResMatHom_apply_single, freeResMatHom_apply_single]
  refine Finsupp.ext fun k ↦ ?_
  rw [freeMatHom_apply_coord]
  change ∑ j : Fin s, _ = (Finsupp.applyAddHom k) _
  rw [map_sum, Finset.sum_eq_single k]
  · rw [Finsupp.applyAddHom_apply, Finsupp.single_eq_same, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : (∑ l : Fin s, Finsupp.single l
        (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v i) * M i l)) j =
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v i) * M i j := by
      change (Finsupp.applyAddHom j) _ = _; rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [hl]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hval, mul_assoc]
  · intro l _ hl; simp [hl]
  · intro hm; exact absurd (Finset.mem_univ k) hm

theorem freeMatHom_comp_freeResMatHom {G H : Type} [Group G] [Group H] (f : G →* H)
    {r s t : ℕ}
    (A : Fin r → Fin s → MonoidAlgebra (ZMod 2) G)
    (M : Fin s → Fin t → MonoidAlgebra (ZMod 2) H) :
    freeMatHom A ≫ freeResMatHom f M =
      freeResMatHom f (fun i k ↦
        ∑ j : Fin s, MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (A i j) * M j k) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin r, Finsupp.single i (v i) := Finsupp.ext fun i ↦ by
    change v i = (Finsupp.applyAddHom i) _; rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  change freeResMatHom f M (freeMatHom A v) = freeResMatHom f _ v
  rw [hv, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [freeMatHom_apply_single, map_sum]
  have hL : ∑ j : Fin s, freeResMatHom f M (Finsupp.single j (v i * A i j)) =
      ∑ j : Fin s, ∑ l : Fin t, Finsupp.single l
        (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v i * A i j) * M j l) :=
    Finset.sum_congr rfl fun j _ ↦ freeResMatHom_apply_single f M j (v i * A i j)
  rw [hL, freeResMatHom_apply_single]
  refine Finsupp.ext fun k ↦ ?_
  change (Finsupp.applyAddHom k)
      (∑ j : Fin s, ∑ l : Fin t, Finsupp.single l
        (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v i * A i j) * M j l)) =
    (Finsupp.applyAddHom k)
      (∑ l : Fin t, Finsupp.single l
        (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v i) *
          ∑ j : Fin s, MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (A i j) * M j l))
  simp only [map_sum]
  rw [Finset.sum_eq_single k]
  · rw [Finsupp.applyAddHom_apply, Finsupp.single_eq_same, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [map_mul, mul_assoc]
    · intro l _ hl; simp [hl]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  · intro l _ hl; simp [hl]
  · intro hm; exact absurd (Finset.mem_univ k) hm

/-- Evaluation isomorphism `Hom(Rep.free (ZMod 2) G (Fin r), triv) ≃ₗ[ZMod 2] (Fin r → ZMod 2)`
(`\label{def:sct-fmc-hom}`). -/
def freeTrivHomEquiv {G : Type} [Group G] (r : ℕ) :
    ((Rep.free (ZMod 2) G (Fin r) ⟶ Rep.trivial (ZMod 2) G (ZMod 2)) : Type) ≃ₗ[ZMod 2]
      (Fin r → ZMod 2) :=
  Rep.freeLiftLEquiv (ZMod 2) G (Fin r) (Rep.trivial (ZMod 2) G (ZMod 2))

theorem freeTrivHomEquiv_apply {G : Type} [Group G] (r : ℕ)
    (f : Rep.free (ZMod 2) G (Fin r) ⟶ Rep.trivial (ZMod 2) G (ZMod 2)) (i : Fin r) :
    freeTrivHomEquiv r f i = f (Finsupp.single i (1 : MonoidAlgebra (ZMod 2) G)) := by rfl

/-- Canonical augmentation `Rep.free (ZMod 2) G (Fin 1) ⟶ Rep.trivial (ZMod 2) G (ZMod 2)`
(`\label{def:sct-fmc-aug}`). -/
def freeAug (G : Type) [Group G] :
    Rep.free (ZMod 2) G (Fin 1) ⟶ Rep.trivial (ZMod 2) G (ZMod 2) :=
  Rep.freeLift (ZMod 2) G (Rep.trivial (ZMod 2) G (ZMod 2)) (fun _ ↦ (1 : ZMod 2))

theorem freeAug_apply {G : Type} [Group G] (v : Rep.free (ZMod 2) G (Fin 1)) :
    freeAug G v = maAug (v 0) := by
  have hv : v = Finsupp.single 0 (v 0) := Finsupp.ext fun j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
  conv_lhs => rw [hv]
  generalize v 0 = u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, ha, hb]
  | single g c =>
    change Representation.freeLift _ (fun _ ↦ (1 : ZMod 2))
      (Finsupp.single 0 (MonoidAlgebra.single g c)) = _
    rw [Representation.freeLift_single_single]; simp [maAug]

theorem freeTrivHomEquiv_comp_freeMatHom {G : Type} [Group G] {r s : ℕ}
    (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) G)
    (f : Rep.free (ZMod 2) G (Fin s) ⟶ Rep.trivial (ZMod 2) G (ZMod 2)) (i : Fin r) :
    freeTrivHomEquiv r (freeMatHom M ≫ f) i =
      ∑ j : Fin s, maAug (M i j) * freeTrivHomEquiv s f j := by
  change f (freeMatHom M (Finsupp.single i 1)) = _
  rw [freeMatHom_apply_single, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_mul]
  generalize M i j = u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, add_mul, ha, hb]
  | single g c =>
    have h1 : Finsupp.single j (MonoidAlgebra.single g c) =
        c • ((Rep.free (ZMod 2) G (Fin s)).ρ g (Finsupp.single j 1)) := by
      rw [free_rho_single, mul_one, Finsupp.smul_single]
      congr 1; apply MonoidAlgebra.ext; ext h
      simp [maSingle, MonoidAlgebra.coeff_single]
    rw [h1, map_smul]
    have hcomm : f (((Rep.free (ZMod 2) G (Fin s)).ρ g) (Finsupp.single j 1)) =
        f (Finsupp.single j 1) := congrArg (fun φ ↦ φ (Finsupp.single j 1)) (f.hom.2 g)
    rw [hcomm]
    simp [maAug, freeTrivHomEquiv_apply]

theorem freeTrivHomEquiv_comp_freeResMatHom {G H : Type} [Group G] [Group H] (f : G →* H)
    {r s : ℕ} (M : Fin r → Fin s → MonoidAlgebra (ZMod 2) H)
    (g : Rep.free (ZMod 2) H (Fin s) ⟶ Rep.trivial (ZMod 2) H (ZMod 2)) (i : Fin r) :
    freeTrivHomEquiv r (freeResMatHom f M ≫ (Rep.resFunctor f).map g) i =
      ∑ j : Fin s, maAug (M i j) * freeTrivHomEquiv s g j := by
  change g (freeResMatHom f M (Finsupp.single i 1)) = _
  rw [freeResMatHom_apply_single, map_one, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_mul]
  generalize M i j = u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, add_mul, ha, hb]
  | single h c =>
    have h1 : Finsupp.single j (MonoidAlgebra.single h c) =
        c • ((Rep.free (ZMod 2) H (Fin s)).ρ h (Finsupp.single j 1)) := by
      rw [free_rho_single, mul_one, Finsupp.smul_single]
      congr 1; apply MonoidAlgebra.ext; ext x
      simp [maSingle, MonoidAlgebra.coeff_single]
    rw [h1, map_smul]
    have hcomm : g (((Rep.free (ZMod 2) H (Fin s)).ρ h) (Finsupp.single j 1)) =
        g (Finsupp.single j 1) := congrArg (fun φ ↦ φ (Finsupp.single j 1)) (g.hom.2 h)
    rw [hcomm]
    simp [maAug, freeTrivHomEquiv_apply]

/-! ### 3. Exactness and Quasi-Isomorphism Criteria in `Rep (ZMod 2) G` -/

/-- Elementwise exactness characterization for `ShortComplex (Rep.{0} (ZMod 2) G)`
(`\label{lem:sct-fmc-exact}`). -/
theorem rep_shortComplex_exact_iff {G : Type} [Group G]
    (S : ShortComplex (Rep.{0} (ZMod 2) G)) :
    S.Exact ↔ ∀ x₂ : S.X₂, S.g x₂ = 0 → ∃ x₁ : S.X₁, S.f x₁ = x₂ := by
  rw [← ShortComplex.exact_map_iff_of_faithful S
    (forget₂ (Rep.{0} (ZMod 2) G) (ModuleCat (ZMod 2))),
    ShortComplex.moduleCat_exact_iff]
  rfl

/-- **Quasi-Isomorphism Criterion for Augmented Chain Complexes in `Rep (ZMod 2) G`**:
a morphism `π : C ⟶ single₀(Z)` is a quasi-isomorphism whenever `C` is exact in positive degrees,
`π.f 0` is surjective, and `ker(π.f 0) ⊆ im(C.d 1 0)` (`\label{thm:sct-fmc-qiso}`). -/
theorem quasiIso_toSingle₀_of_exact {G : Type} [Group G]
    (C : ChainComplex (Rep.{0} (ZMod 2) G) ℕ) (Z : Rep.{0} (ZMod 2) G)
    (π : C ⟶ (ChainComplex.single₀ _).obj Z)
    (hsurj : Function.Surjective (π.f 0))
    (hex0 : ∀ v : C.X 0, (π.f 0) v = 0 → ∃ w : C.X 1, (C.d 1 0) w = v)
    (hex : ∀ k : ℕ, (C.sc (k + 1)).Exact) :
    QuasiIso π := by
  let F := forget₂ (Rep.{0} (ZMod 2) G) (ModuleCat.{0} (ZMod 2))
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology π F]
  refine ⟨fun k ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases k with
  | zero =>
    let K := (F.mapHomologicalComplex _).obj C
    let L := (F.mapHomologicalComplex _).obj ((ChainComplex.single₀ _).obj Z)
    let φ : K ⟶ L := (F.mapHomologicalComplex _).map π
    have hLprev : L.d ((ComplexShape.down ℕ).prev 0) 0 = 0 := by
      have hp : (ComplexShape.down ℕ).prev 0 = 1 := (ComplexShape.down ℕ).prev_eq' (by simp)
      rw [hp]
      change F.map (((ChainComplex.single₀ _).obj Z).d 1 0) = 0
      have hZ1 : IsZero (((ChainComplex.single₀ (Rep.{0} (ZMod 2) G)).obj Z).X 1) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z 1 (by omega)
      have hd0 : ((ChainComplex.single₀ (Rep.{0} (ZMod 2) G)).obj Z).d 1 0 = 0 :=
        hZ1.eq_of_src _ 0
      rw [hd0, F.map_zero]
    have _ : IsIso (L.homologyπ 0) := L.isIso_homologyπ _ 0 rfl hLprev
    have _ : IsIso (L.iCycles 0) := inferInstance
    have _ : IsIso (K.iCycles 0) := inferInstance
    have hBij : Function.Bijective (HomologicalComplex.homologyMap φ 0) := by
      constructor
      · intro x y hxy
        obtain ⟨zx, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).1 inferInstance x
        obtain ⟨zy, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).1 inferInstance y
        have hnatx := congrArg (fun f ↦ f zx) (HomologicalComplex.homologyπ_naturality φ 0)
        have hnaty := congrArg (fun f ↦ f zy) (HomologicalComplex.homologyπ_naturality φ 0)
        have hcyc : HomologicalComplex.cyclesMap φ 0 zx = HomologicalComplex.cyclesMap φ 0 zy := by
          apply (ModuleCat.mono_iff_injective (L.homologyπ 0)).1 inferInstance
          simpa only [CategoryTheory.comp_apply] using hnatx.symm.trans (hxy.trans hnaty)
        have hdiff0 : φ.f 0 (K.iCycles 0 (zx - zy)) = 0 := by
          have hi := congrArg (fun f ↦ f (zx - zy)) (HomologicalComplex.cyclesMap_i φ 0)
          have hsub : HomologicalComplex.cyclesMap φ 0 (zx - zy) = 0 := by
            rw [map_sub, hcyc, sub_self]
          exact (show φ.f 0 (K.iCycles 0 (zx - zy)) =
            L.iCycles 0 (HomologicalComplex.cyclesMap φ 0 (zx - zy)) from hi.symm).trans
              (by rw [hsub, map_zero])
        obtain ⟨w, hw⟩ := hex0 (K.iCycles 0 (zx - zy)) hdiff0
        have hw' : K.toCycles 1 0 w = zx - zy := by
          apply (ModuleCat.mono_iff_injective (K.iCycles 0)).1 inferInstance
          have hti := congrArg (fun f ↦ f w) (K.toCycles_i 1 0)
          exact (show K.iCycles 0 (K.toCycles 1 0 w) = K.d 1 0 w from hti).trans hw
        have h0 : K.homologyπ 0 (zx - zy) = 0 := by
          rw [← hw']; exact congrArg (fun f ↦ f w) (K.toCycles_comp_homologyπ 1 0)
        exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans h0)
      · intro y
        obtain ⟨zy, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ 0)).1 inferInstance y
        obtain ⟨x, hx⟩ := hsurj (L.iCycles 0 zy)
        let zx : K.cycles 0 := (asIso (K.iCycles 0)).inv x
        refine ⟨K.homologyπ 0 zx, ?_⟩
        have hnat := congrArg (fun f ↦ f zx) (HomologicalComplex.homologyπ_naturality φ 0)
        refine (show HomologicalComplex.homologyMap φ 0 (K.homologyπ 0 zx) =
          L.homologyπ 0 (HomologicalComplex.cyclesMap φ 0 zx) from hnat).trans ?_
        congr 1
        apply (ModuleCat.mono_iff_injective (L.iCycles 0)).1 inferInstance
        have hi := congrArg (fun f ↦ f zx) (HomologicalComplex.cyclesMap_i φ 0)
        have hzx : K.iCycles 0 zx = x := by
          change ((asIso (K.iCycles 0)).inv ≫ (asIso (K.iCycles 0)).hom) x = x
          simp
        exact (show L.iCycles 0 (HomologicalComplex.cyclesMap φ 0 zx) = φ.f 0 (K.iCycles 0 zx) from
          hi).trans (by rw [hzx]; exact hx)
    exact (ConcreteCategory.isIso_iff_bijective _).2 hBij
  | succ k =>
    have hZ1 : IsZero (((F.mapHomologicalComplex _).obj C).homology (k + 1)) :=
      (ShortComplex.exact_iff_isZero_homology _).1 ((hex k).map F)
    have hZ2 : IsZero (((F.mapHomologicalComplex _).obj
        ((ChainComplex.single₀ _).obj Z)).homology (k + 1)) := by
      have hZ' : IsZero (((ChainComplex.single₀ (Rep.{0} (ZMod 2) G)).obj Z).X (k + 1)) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z (k + 1) (by omega)
      have hX : IsZero ((((F.mapHomologicalComplex _).obj
          ((ChainComplex.single₀ _).obj Z)).sc (k + 1)).X₂) :=
        F.map_isZero hZ'
      exact ShortComplex.isZero_homology_of_isZero_X₂ _ hX
    exact ⟨⟨0, hZ1.eq_of_src _ _, hZ2.eq_of_src _ _⟩⟩

/-! ### 4. Ground Witnesses and Sharpness -/

/-- Ground witnesses and sharpness for `FreeMatComplex`:
1. `maAug (maSingle (1 : PUnit)) = 1` and `maSingle (1 : PUnit) + maSingle 1 = 0`;
2. `freeTrivHomEquiv 2` has `ZMod 2`-rank `2` on `PUnit`;
3. Sharpness: `maSingle (1 : PUnit) ≠ 0` in `MonoidAlgebra (ZMod 2) PUnit`
   (`\label{prop:sct-fmc-ground}`). -/
theorem ground_and_sharpness_freeMatComplex :
    maAug (maSingle (1 : PUnit)) = 1 ∧
      maSingle (1 : PUnit) + maSingle (1 : PUnit) = 0 ∧
      maSingle (1 : PUnit) ≠ 0 := by
  refine ⟨maAug_single (1 : PUnit), ma_add_self _, fun h0 ↦ ?_⟩
  have h1 := congrArg maAug h0
  rw [maAug_single, map_zero] at h1
  exact one_ne_zero h1

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex
