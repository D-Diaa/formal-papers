/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.DoubleCoset
public import PaperLib.RepresentationTheory.HeckeAlgebra.YoungPermutation

import Mathlib.Tactic.Group

/-!
# Double-Coset Eigen-Sums in Type-A Hecke Algebras

This module defines minimal double-coset representatives `DoubleCosetRep lam mu` for Young
parabolic subgroups `S_lam \ S_r / S_mu` and the Dipper–James double-coset sums
`doubleCosetEigenSum q d = ∑_{w ∈ S_lam d S_mu} q ^ (ℓ(w) - ℓ(d)) • T_w`, proving via the
Howlett–Mackay decomposition and Kilmoyer's bijection that `doubleCosetEigenSum q d` lies in
`rightPermutationModule F q lam` and is a `q`-eigenvector under right multiplication by every
generator `T q j` with `j ∈ youngParabolicSet mu`.
-/

public section

namespace HeckeAlgebra

open CoxeterSystem TauCeti TauCeti.TypeAHeckeAlgebra

section DoubleCosetEigenSum

/-- Minimal double-coset representatives for
`youngSubgroup lam \ Equiv.Perm (Fin r) / youngSubgroup mu`. -/
abbrev DoubleCosetRep {n r : ℕ} (lam mu : WeakComposition n r) : Type :=
  {d : Equiv.Perm (Fin r) //
    (permCoxeterSystem r).IsMinimalDoubleCosetRep
      (youngParabolicSet lam) (youngParabolicSet mu) d}

/-- Finset of elements in the parabolic double coset `W_I * d * W_J`. -/
noncomputable def doubleCosetFinset {B W : Type*} [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (I J : Set B) (d : W) : Finset W :=
  let _ := Classical.decPred (· ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J))
  Finset.univ.filter (· ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J))

@[simp]
theorem mem_doubleCosetFinset {B W : Type*} [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (I J : Set B) (d w : W) :
    w ∈ doubleCosetFinset cs I J d ↔
      w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J) := by
  classical
  simp [doubleCosetFinset]

/-- The Dipper–James double-coset element
`T_{S_lam d S_mu} = ∑_{w ∈ S_lam d S_mu} q ^ (ℓ(w) - ℓ(d)) • T_w`. -/
noncomputable def doubleCosetEigenSum {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu : WeakComposition n r} (d : DoubleCosetRep lam mu) : TypeAHeckeAlgebra F q r :=
  ∑ w ∈ doubleCosetFinset (permCoxeterSystem r) (youngParabolicSet lam) (youngParabolicSet mu) d.1,
    (q : F) ^ ((permCoxeterSystem r).length w - (permCoxeterSystem r).length d.1) •
      Tw q (permCoxeterSystem r) w

theorem doubleCosetEigenSum_def {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu : WeakComposition n r} (d : DoubleCosetRep lam mu) :
    doubleCosetEigenSum q d =
      ∑ w ∈ doubleCosetFinset (permCoxeterSystem r) (youngParabolicSet lam)
        (youngParabolicSet mu) d.1,
        (q : F) ^ ((permCoxeterSystem r).length w - (permCoxeterSystem r).length d.1) •
          Tw q (permCoxeterSystem r) w := by
  unfold doubleCosetEigenSum
  rfl

@[simp]
theorem basisTw_repr_doubleCosetEigenSum {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu : WeakComposition n r} (d : DoubleCosetRep lam mu) (w : Equiv.Perm (Fin r))
    [Decidable (w ∈ DoubleCoset.doubleCoset d.1
      ((permCoxeterSystem r).parabolic (youngParabolicSet lam))
      ((permCoxeterSystem r).parabolic (youngParabolicSet mu)))] :
    (basisTw q (permCoxeterSystem r)).repr (doubleCosetEigenSum q d) w =
      if w ∈ DoubleCoset.doubleCoset d.1
          ((permCoxeterSystem r).parabolic (youngParabolicSet lam))
          ((permCoxeterSystem r).parabolic (youngParabolicSet mu))
        then (q : F) ^ ((permCoxeterSystem r).length w - (permCoxeterSystem r).length d.1)
        else 0 := by
  classical
  let cs := permCoxeterSystem r
  let I := youngParabolicSet lam
  let J := youngParabolicSet mu
  rw [doubleCosetEigenSum_def, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    ← coe_basisTw, Module.Basis.repr_self_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hw : w ∈ DoubleCoset.doubleCoset d.1 (cs.parabolic I) (cs.parabolic J)
  · rw [ite_eq_left hw, Finset.sum_eq_single w]
    · simp
    · intro v _ hvw
      exact ite_eq_right hvw
    · intro hnot
      exact absurd ((mem_doubleCosetFinset cs I J d.1 w).mpr hw) hnot
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [mem_doubleCosetFinset] at hv
    exact ite_eq_right fun (hvw : v = w) ↦ hw (hvw ▸ hv)

private theorem doubleCosetEigenSum_eq_howlettMackay_sum {F : Type*} [CommRing F] (q : Fˣ)
    {n r : ℕ} {lam mu : WeakComposition n r} (d : DoubleCosetRep lam mu) :
    let cs := permCoxeterSystem r
    let I := youngParabolicSet lam
    let J := youngParabolicSet mu
    let K := cs.kilmoyerSet I J d.1
    let _ := Fintype.ofFinite (cs.parabolic J)
    let _ := Fintype.ofFinite {u : Equiv.Perm (Fin r) // u ∈ cs.parabolic I ∧
      cs.IsMinimalCosetRep K u}
    doubleCosetEigenSum q d =
      (∑ u : {u : Equiv.Perm (Fin r) // u ∈ cs.parabolic I ∧ cs.IsMinimalCosetRep K u},
        (q : F) ^ cs.length u.1 • Tw q cs u.1) *
      Tw q cs d.1 *
      parabolicEigenSum cs J (q : F) := by
  classical
  intro cs I J K _ _
  let D := doubleCosetFinset cs I J d.1
  let e1 : D ≃ DoubleCoset.doubleCoset d.1 (cs.parabolic I) (cs.parabolic J) :=
    Equiv.subtypeEquivRight (mem_doubleCosetFinset cs I J d.1)
  have hsum1 : doubleCosetEigenSum q d =
      ∑ p : {u : Equiv.Perm (Fin r) // u ∈ cs.parabolic I ∧ cs.IsMinimalCosetRep K u} ×
          cs.parabolic J,
        (q : F) ^ (cs.length p.1.1 + cs.length p.2.1) •
          (Tw q cs p.1.1 * Tw q cs d.1 * Tw q cs p.2.1) := by
    rw [doubleCosetEigenSum_def, ← Finset.sum_coe_sort D]
    refine Fintype.sum_equiv (e1.trans (cs.doubleCosetTripleEquiv d.2).symm) _ _ fun w ↦ ?_
    have hw : w.1 ∈ DoubleCoset.doubleCoset d.1 (cs.parabolic I) (cs.parabolic J) :=
      (mem_doubleCosetFinset cs I J d.1 w.1).mp w.2
    obtain ⟨⟨u, v⟩, ⟨huI, huK, hvJ, hu_eq⟩, -⟩ :=
      cs.existsUnique_mem_parabolic_isMinimalCosetRep_mul d.2 hw
    have hp : (cs.doubleCosetTripleEquiv d.2).symm (e1 w) = (⟨u, huI, huK⟩, ⟨v, hvJ⟩) := by
      rw [Equiv.symm_apply_eq]
      refine Subtype.ext ?_
      rw [cs.doubleCosetTripleEquiv_apply_coe d.2]
      exact hu_eq
    rw [Equiv.trans_apply, hp]
    dsimp only
    have hlen_udv : cs.length (u * d.1 * v) = cs.length u + cs.length d.1 + cs.length v :=
      cs.length_mul_mul_of_isMinimalDoubleCosetRep d.2 huI huK hvJ
    have hlen_ud : cs.length (u * d.1) = cs.length u + cs.length d.1 :=
      cs.length_mul_of_isMinimalDoubleCosetRep d.2 huI
    have hlen_udv' : cs.length ((u * d.1) * v) = cs.length (u * d.1) + cs.length v := by
      rw [hlen_udv, hlen_ud]
    have hsub : cs.length (u * d.1 * v) - cs.length d.1 = cs.length u + cs.length v := by omega
    rw [hu_eq, hsub, ← Tw_mul_Tw cs hlen_udv', ← Tw_mul_Tw cs hlen_ud]
  rw [hsum1, Fintype.sum_prod_type, parabolicEigenSum_eq_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, add_comm (cs.length v.1)]

private theorem parabolicEigenSum_eq_coset_sum_mul {F : Type*} [CommRing F] (q : Fˣ)
    {n : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
    {K I : Set (Fin (n - 1))} (hKI : K ⊆ I)
    [Finite (cs.parabolic I)] [Finite (cs.parabolic K)]
    [Fintype {u : W // u ∈ cs.parabolic I ∧ cs.IsMinimalCosetRep K u}] :
    parabolicEigenSum cs I (q : F) =
      (∑ u : {u : W // u ∈ cs.parabolic I ∧ cs.IsMinimalCosetRep K u},
        (q : F) ^ cs.length u.1 • Tw q cs u.1) *
      parabolicEigenSum cs K (q : F) := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic I)
  let _ := Fintype.ofFinite (cs.parabolic K)
  let P := {u : W // u ∈ cs.parabolic I ∧ cs.IsMinimalCosetRep K u} × cs.parabolic K
  let e : cs.parabolic I ≃ P :=
    { toFun := fun x ↦
        let p := (cs.minimalCosetRepProdParabolicEquiv K).symm x.1
        have hp : p.1.1 * p.2.1 = x.1 := by
          have h := (cs.minimalCosetRepProdParabolicEquiv K).apply_symm_apply x.1
          rwa [CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply] at h
        have huI : p.1.1 ∈ cs.parabolic I := by
          have : p.1.1 = x.1 * p.2.1⁻¹ := by rw [← hp, mul_inv_cancel_right]
          exact this ▸ mul_mem x.2 (inv_mem (cs.parabolic_mono hKI p.2.2))
        (⟨p.1.1, huI, p.1.2⟩, p.2)
      invFun := fun p ↦ ⟨p.1.1 * p.2.1, mul_mem p.1.2.1 (cs.parabolic_mono hKI p.2.2)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have h := (cs.minimalCosetRepProdParabolicEquiv K).apply_symm_apply x.1
        rwa [CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply] at h
      right_inv := fun ⟨u, k⟩ ↦ by
        have hp : (cs.minimalCosetRepProdParabolicEquiv K).symm (u.1 * k.1) =
            (⟨u.1, u.2.2⟩, k) := by
          rw [Equiv.symm_apply_eq, CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply]
        dsimp only
        have h1 : ((cs.minimalCosetRepProdParabolicEquiv K).symm (u.1 * k.1)).1.1 = u.1 :=
          congrArg (fun p ↦ p.1.1) hp
        have h2 : ((cs.minimalCosetRepProdParabolicEquiv K).symm (u.1 * k.1)).2 = k :=
          congrArg Prod.snd hp
        exact Prod.ext (Subtype.ext h1) h2 }
  rw [parabolicEigenSum_eq_sum]
  have hsum : (∑ x : cs.parabolic I, (q : F) ^ cs.length x.1 • Tw q cs x.1) =
      ∑ p : P, (q : F) ^ (cs.length p.1.1 + cs.length p.2.1) •
        (Tw q cs p.1.1 * Tw q cs p.2.1) := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    let p := (cs.minimalCosetRepProdParabolicEquiv K).symm x.1
    have hp : p.1.1 * p.2.1 = x.1 := by
      have h := (cs.minimalCosetRepProdParabolicEquiv K).apply_symm_apply x.1
      rwa [CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply] at h
    have hlen := cs.length_mul_of_isMinimalCosetRep p.1.2 p.2.2
    change (q : F) ^ cs.length x.1 • Tw q cs x.1 =
      (q : F) ^ (cs.length p.1.1 + cs.length p.2.1) • (Tw q cs p.1.1 * Tw q cs p.2.1)
    rw [← hp, hlen, Tw_mul_Tw cs hlen]
  rw [hsum, Fintype.sum_prod_type, parabolicEigenSum_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]

private theorem parabolicEigenSum_eq_mul_right_coset_sum {F : Type*} [CommRing F] (q : Fˣ)
    {n : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
    {K J : Set (Fin (n - 1))} (hKJ : K ⊆ J)
    [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
    [Fintype {v : W // v ∈ cs.parabolic J ∧ ∀ i ∈ K, ¬ cs.IsLeftDescent v i}] :
    parabolicEigenSum cs J (q : F) =
      parabolicEigenSum cs K (q : F) *
      (∑ v : {v : W // v ∈ cs.parabolic J ∧ ∀ i ∈ K, ¬ cs.IsLeftDescent v i},
        (q : F) ^ cs.length v.1 • Tw q cs v.1) := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofFinite (cs.parabolic K)
  let Q := cs.parabolic K × {v : W // v ∈ cs.parabolic J ∧ ∀ i ∈ K, ¬ cs.IsLeftDescent v i}
  let e : cs.parabolic J ≃ Q :=
    { toFun := fun x ↦
        let p := (cs.parabolicProdEquiv K).symm x.1
        have hp : p.1.1 * p.2.1 = x.1 := by
          have h := (cs.parabolicProdEquiv K).apply_symm_apply x.1
          rwa [CoxeterSystem.parabolicProdEquiv_apply] at h
        have hvJ : p.2.1 ∈ cs.parabolic J := by
          have : p.2.1 = p.1.1⁻¹ * x.1 := by rw [← hp, inv_mul_cancel_left]
          exact this ▸ mul_mem (inv_mem (cs.parabolic_mono hKJ p.1.2)) x.2
        (p.1, ⟨p.2.1, hvJ, p.2.2⟩)
      invFun := fun p ↦ ⟨p.1.1 * p.2.1, mul_mem (cs.parabolic_mono hKJ p.1.2) p.2.2.1⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have h := (cs.parabolicProdEquiv K).apply_symm_apply x.1
        rwa [CoxeterSystem.parabolicProdEquiv_apply] at h
      right_inv := fun ⟨k, v⟩ ↦ by
        have hp : (cs.parabolicProdEquiv K).symm (k.1 * v.1) = (k, ⟨v.1, v.2.2⟩) := by
          rw [Equiv.symm_apply_eq, CoxeterSystem.parabolicProdEquiv_apply]
        dsimp only
        have h1 : ((cs.parabolicProdEquiv K).symm (k.1 * v.1)).1 = k := congrArg Prod.fst hp
        have h2 : ((cs.parabolicProdEquiv K).symm (k.1 * v.1)).2.1 = v.1 :=
          congrArg (fun p ↦ p.2.1) hp
        exact Prod.ext h1 (Subtype.ext h2) }
  rw [parabolicEigenSum_eq_sum]
  have hsum : (∑ x : cs.parabolic J, (q : F) ^ cs.length x.1 • Tw q cs x.1) =
      ∑ p : Q, (q : F) ^ (cs.length p.1.1 + cs.length p.2.1) •
        (Tw q cs p.1.1 * Tw q cs p.2.1) := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    let p := (cs.parabolicProdEquiv K).symm x.1
    have hp : p.1.1 * p.2.1 = x.1 := by
      have h := (cs.parabolicProdEquiv K).apply_symm_apply x.1
      rwa [CoxeterSystem.parabolicProdEquiv_apply] at h
    have hlen := cs.length_mul_of_forall_not_isLeftDescent p.1.2 p.2.2
    change (q : F) ^ cs.length x.1 • Tw q cs x.1 =
      (q : F) ^ (cs.length p.1.1 + cs.length p.2.1) • (Tw q cs p.1.1 * Tw q cs p.2.1)
    rw [← hp, hlen, Tw_mul_Tw cs hlen]
  rw [hsum, Fintype.sum_prod_type, parabolicEigenSum_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]

private theorem Tw_simple_conj_of_mem_kilmoyerSet {F : Type*} [CommRing F] (q : Fˣ)
    {n : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
    {I J : Set (Fin (n - 1))} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    (k : cs.kilmoyerSet I J d) :
    Tw q cs (cs.simple k.1) * Tw q cs d =
      Tw q cs d * Tw q cs (cs.simple (cs.kilmoyerEquiv hd k).1) := by
  have heq : cs.simple k.1 * d = d * cs.simple (cs.kilmoyerEquiv hd k).1 := by
    rw [cs.simple_kilmoyerEquiv_apply hd k]
    group
  have hkI : k.1 ∈ I := (cs.mem_kilmoyerSet.mp k.2).1
  have hkJ : (cs.kilmoyerEquiv hd k).1 ∈ J := (cs.mem_kilmoyerSet.mp (cs.kilmoyerEquiv hd k).2).1
  have h1 : cs.length (cs.simple k.1 * d) = cs.length (cs.simple k.1) + cs.length d := by
    rw [cs.not_isLeftDescent_iff.mp ((cs.isMinimalDoubleCosetRep_iff.mp hd).1 k.1 hkI),
      cs.length_simple, add_comm]
  have h2 : cs.length (d * cs.simple (cs.kilmoyerEquiv hd k).1) =
      cs.length d + cs.length (cs.simple (cs.kilmoyerEquiv hd k).1) := by
    rw [cs.not_isRightDescent_iff.mp ((cs.isMinimalDoubleCosetRep_iff.mp hd).2 _ hkJ),
      cs.length_simple]
  calc Tw q cs (cs.simple k.1) * Tw q cs d
      = Tw q cs (cs.simple k.1 * d) := Tw_mul_Tw cs h1
    _ = Tw q cs (d * cs.simple (cs.kilmoyerEquiv hd k).1) := by rw [heq]
    _ = Tw q cs d * Tw q cs (cs.simple (cs.kilmoyerEquiv hd k).1) := (Tw_mul_Tw cs h2).symm

private theorem conj_wordProd_kilmoyerEquiv {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    (ω : List B) (hωK : ∀ i ∈ ω, i ∈ cs.kilmoyerSet I J d) :
    let K₁ := cs.kilmoyerSet I J d
    d⁻¹ * cs.wordProd ω * d =
      cs.wordProd (let _ := Classical.decPred (· ∈ K₁)
        ω.map fun i ↦ if hi : i ∈ K₁ then (cs.kilmoyerEquiv hd ⟨i, hi⟩).1 else i) := by
  classical
  intro K₁
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hi : i ∈ K₁ := hωK i (by simp)
    have hconj : d⁻¹ * cs.simple i * d =
        cs.simple (if hi : i ∈ K₁ then (cs.kilmoyerEquiv hd ⟨i, hi⟩).1 else i) := by
      rw [dite_eq_left hi, cs.simple_kilmoyerEquiv_apply]
    simp only [List.map_cons, wordProd_cons]
    rw [← ih (fun j hj ↦ hωK j (by simp [hj])), ← hconj]
    group

private theorem parabolicEigenSum_kilmoyer_mul_Tw {F : Type*} [CommRing F] (q : Fˣ)
    {n : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
    {I J : Set (Fin (n - 1))} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d)
    [Finite (cs.parabolic (cs.kilmoyerSet I J d))]
    [Finite (cs.parabolic (cs.kilmoyerSet J I d⁻¹))] :
    parabolicEigenSum cs (cs.kilmoyerSet I J d) (q : F) * Tw q cs d =
      Tw q cs d * parabolicEigenSum cs (cs.kilmoyerSet J I d⁻¹) (q : F) := by
  classical
  let K₁ := cs.kilmoyerSet I J d
  let K₂ := cs.kilmoyerSet J I d⁻¹
  let _ := Fintype.ofFinite (cs.parabolic K₁)
  let _ := Fintype.ofFinite (cs.parabolic K₂)
  rw [parabolicEigenSum_eq_sum, parabolicEigenSum_eq_sum, Finset.sum_mul, Finset.mul_sum]
  have hTw : ∀ v : W, v ∈ cs.parabolic K₁ →
      d⁻¹ * v * d ∈ cs.parabolic K₂ ∧
      cs.length (d⁻¹ * v * d) = cs.length v ∧
      Tw q cs v * Tw q cs d = Tw q cs d * Tw q cs (d⁻¹ * v * d) := by
    intro v hv
    obtain ⟨ω, hω, hωK, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hv
    let ω₂ := ω.map fun i ↦ if hi : i ∈ K₁ then (cs.kilmoyerEquiv hd ⟨i, hi⟩).1 else i
    have hprod_conj : d⁻¹ * cs.wordProd ω * d = cs.wordProd ω₂ :=
      conj_wordProd_kilmoyerEquiv cs hd ω hωK
    have hω₂K : ∀ j ∈ ω₂, j ∈ K₂ := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      rw [dite_eq_left (hωK i hi)]
      exact (cs.kilmoyerEquiv hd ⟨i, hωK i hi⟩).2
    have hmem₂ : d⁻¹ * cs.wordProd ω * d ∈ cs.parabolic K₂ :=
      hprod_conj ▸ cs.wordProd_mem_parabolic hω₂K
    have hlen_le₁ : cs.length (d⁻¹ * cs.wordProd ω * d) ≤ cs.length (cs.wordProd ω) := by
      rw [hprod_conj, hω.eq]
      exact (cs.length_wordProd_le _).trans (by simp [ω₂])
    have hlen_le₂ : cs.length (cs.wordProd ω) ≤ cs.length (d⁻¹ * cs.wordProd ω * d) := by
      obtain ⟨ω', hω', hω'K, hω'eq⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hmem₂
      have hd' := cs.isMinimalDoubleCosetRep_inv_iff.mpr hd
      have hprod_conj' := conj_wordProd_kilmoyerEquiv cs hd' ω' hω'K
      let ω₁ := ω'.map fun j ↦
        if hj : j ∈ K₂ then (cs.kilmoyerEquiv hd' ⟨j, hj⟩).1 else j
      have hback_eq : cs.wordProd ω = cs.wordProd ω₁ := by
        calc cs.wordProd ω
            = (d⁻¹)⁻¹ * (d⁻¹ * cs.wordProd ω * d) * d⁻¹ := by group
          _ = (d⁻¹)⁻¹ * cs.wordProd ω' * d⁻¹ := by rw [hω'eq]
          _ = cs.wordProd ω₁ := hprod_conj'
      calc cs.length (cs.wordProd ω)
          = cs.length (cs.wordProd ω₁) := by rw [hback_eq]
        _ ≤ ω₁.length := cs.length_wordProd_le _
        _ = ω'.length := List.length_map _
        _ = cs.length (cs.wordProd ω') := hω'.eq.symm
        _ = cs.length (d⁻¹ * cs.wordProd ω * d) := by rw [hω'eq]
    have hlen_eq : cs.length (d⁻¹ * cs.wordProd ω * d) = cs.length (cs.wordProd ω) :=
      le_antisymm hlen_le₁ hlen_le₂
    have hTw_eq : Tw q cs (cs.wordProd ω) * Tw q cs d =
        Tw q cs d * Tw q cs (d⁻¹ * cs.wordProd ω * d) := by
      have hred₂ : cs.IsReduced ω₂ := by
        rw [CoxeterSystem.IsReduced, ← hprod_conj, hlen_eq, hω.eq, List.length_map]
      rw [Tw_wordProd cs hω, hprod_conj, Tw_wordProd cs hred₂]
      clear hred₂ hprod_conj hlen_eq hlen_le₁ hlen_le₂ hmem₂ hω₂K hω hv
      induction ω with
      | nil => simp [ω₂]
      | cons i ω ih =>
        simp only [ω₂, List.map_cons, List.prod_cons, mul_assoc]
        rw [ih (fun j hj ↦ hωK j (by simp [hj])), ← mul_assoc (T q i), ← Tw_simple cs,
          dite_eq_left (hωK i (by simp)),
          Tw_simple_conj_of_mem_kilmoyerSet q cs hd ⟨i, hωK i (by simp)⟩,
          mul_assoc (Tw q cs d), Tw_simple cs]
    exact ⟨hmem₂, hlen_eq, hTw_eq⟩
  refine Finset.sum_bij (fun v _ ↦ ⟨d⁻¹ * v.1 * d, (hTw v.1 v.2).1⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ v _ huv ↦ Subtype.ext (by
      have h := Subtype.ext_iff.mp huv
      have h' : d * (d⁻¹ * u.1 * d) * d⁻¹ = d * (d⁻¹ * v.1 * d) * d⁻¹ :=
        congrArg (fun x ↦ d * x * d⁻¹) h
      simpa [mul_assoc] using h'))
    (fun w _ ↦ by
      have hd' := cs.isMinimalDoubleCosetRep_inv_iff.mpr hd
      have hback : d * w.1 * d⁻¹ ∈ cs.parabolic K₁ := by
        obtain ⟨ω, hω, hωK, hweq⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic w.2
        have hconj := conj_wordProd_kilmoyerEquiv cs hd' ω hωK
        have h1 : d * w.1 * d⁻¹ =
            cs.wordProd (ω.map fun j ↦
              if hj : j ∈ K₂ then (cs.kilmoyerEquiv hd' ⟨j, hj⟩).1 else j) := by
          rw [← hconj, ← hweq]
          group
        rw [h1]
        refine cs.wordProd_mem_parabolic fun i hi ↦ ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        rw [dite_eq_left (hωK j hj)]
        have hmem := (cs.kilmoyerEquiv hd' ⟨j, hωK j hj⟩).2
        simpa [K₁] using hmem
      refine ⟨⟨d * w.1 * d⁻¹, hback⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      group)
    (fun v _ ↦ by
      rcases hTw v.1 v.2 with ⟨_, hlen, htw⟩
      dsimp only
      rw [smul_mul_assoc, mul_smul_comm, hlen, htw])

/-- `doubleCosetEigenSum q d` belongs to `rightPermutationModule F q lam`. -/
theorem doubleCosetEigenSum_mem_rightPermutationModule {F : Type*} [CommRing F] (q : Fˣ)
    {n r : ℕ} {lam mu : WeakComposition n r} (d : DoubleCosetRep lam mu) :
    doubleCosetEigenSum q d ∈ rightPermutationModule F q lam := by
  classical
  let cs := permCoxeterSystem r
  let I := youngParabolicSet lam
  let J := youngParabolicSet mu
  let K₁ := cs.kilmoyerSet I J d.1
  let K₂ := cs.kilmoyerSet J I d.1⁻¹
  let _ := Fintype.ofFinite (cs.parabolic I)
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofFinite (cs.parabolic K₁)
  let _ := Fintype.ofFinite (cs.parabolic K₂)
  let _ := Fintype.ofFinite {u : Equiv.Perm (Fin r) // u ∈ cs.parabolic I ∧
    cs.IsMinimalCosetRep K₁ u}
  let _ := Fintype.ofFinite {v : Equiv.Perm (Fin r) // v ∈ cs.parabolic J ∧
    ∀ i ∈ K₂, ¬ cs.IsLeftDescent v i}
  have h1 := doubleCosetEigenSum_eq_howlettMackay_sum q d
  have hJ := parabolicEigenSum_eq_mul_right_coset_sum q cs (cs.kilmoyerSet_subset_left J I d.1⁻¹)
  have hK := parabolicEigenSum_kilmoyer_mul_Tw q cs d.2
  have hI := parabolicEigenSum_eq_coset_sum_mul q cs (cs.kilmoyerSet_subset_left I J d.1)
  have hmain : doubleCosetEigenSum q d =
      youngSymmetrizer q lam *
        (Tw q cs d.1 *
          (∑ v : {v : Equiv.Perm (Fin r) // v ∈ cs.parabolic J ∧ ∀ i ∈ K₂, ¬ cs.IsLeftDescent v i},
            (q : F) ^ cs.length v.1 • Tw q cs v.1)) := by
    rw [h1, hJ, youngSymmetrizer_def, hI]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (Tw q cs d.1), ← hK, mul_assoc (parabolicEigenSum cs K₁ (q : F))]
  rw [hmain]
  exact (mem_rightPermutationModule_iff F q lam _).mpr ⟨_, rfl⟩

/-- Right multiplication by a parabolic generator `T q j` (`j ∈ youngParabolicSet mu`) scales
`doubleCosetEigenSum q d` by `q`. -/
theorem doubleCosetEigenSum_mul_T {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu : WeakComposition n r} (d : DoubleCosetRep lam mu) {j : Fin (r - 1)}
    (hj : j ∈ youngParabolicSet mu) :
    doubleCosetEigenSum q d * T q j = (q : F) • doubleCosetEigenSum q d := by
  classical
  let cs := permCoxeterSystem r
  let I := youngParabolicSet lam
  let J := youngParabolicSet mu
  let K := cs.kilmoyerSet I J d.1
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofFinite {u : Equiv.Perm (Fin r) // u ∈ cs.parabolic I ∧
    cs.IsMinimalCosetRep K u}
  rw [doubleCosetEigenSum_eq_howlettMackay_sum q d, mul_assoc, mul_assoc,
    parabolicEigenSum_mul_T cs J (by simp [sub_mul]) hj, mul_smul_comm, mul_smul_comm,
    ← mul_assoc]

end DoubleCosetEigenSum

end HeckeAlgebra
