/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.LocalRing.Module

/-!
# Finitely Generated Torsion-Free Modules over Valuation Domains

This module proves that every finitely generated torsion-free module over a valuation domain is
free.

## Main results

- `PaperLib.ValuationRing.exists_dvd_forall_mem`: every nonempty finite family of elements in a
  valuation domain admits a divisibility-minimal member.
- `PaperLib.ValuationRing.free_of_fg_torsionFree_valuationRing`: every finitely generated
  torsion-free module over a valuation domain is free.

All results are proved under standard Lean axioms.

## References

- Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics,
  vol. 8, Cambridge University Press, 1987, Theorem 10.1 / §10 (Valuation rings).
  DOI: `10.1017/cbo9781139171762`.
-/

public section

namespace PaperLib.ValuationRing

/-- Every nonempty finite family of elements in a valuation domain admits a divisibility-minimal
element dividing every member of the family. -/
theorem exists_dvd_forall_mem {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → V) :
    ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]⟩
  | cons a s ha hs' ih =>
    obtain ⟨i₀, hi₀, h_dvd⟩ := ih
    rcases ValuationRing.dvd_total (f a) (f i₀) with h | h
    · refine ⟨a, Finset.mem_cons_self a s, fun j hj ↦ ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj'
      · exact dvd_refl _
      · exact h.trans (h_dvd j hj')
    · refine ⟨i₀, Finset.mem_cons_of_mem hi₀, fun j hj ↦ ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj'
      · exact h
      · exact h_dvd j hj'

/-- Every finitely generated torsion-free module over a valuation domain is free. -/
theorem free_of_fg_torsionFree_valuationRing (V M : Type*) [CommRing V] [IsDomain V]
    [ValuationRing V] [AddCommGroup M] [Module V M] [Module.Finite V M]
    [Module.IsTorsionFree V M] : Module.Free V M := by
  classical
  let k := IsLocalRing.ResidueField V
  let e := Module.Basis.ofVectorSpace k (TensorProduct V k M)
  have h_surj : ∀ z : TensorProduct V k M, ∃ m : M, TensorProduct.tmul V (1 : k) m = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r m =>
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      refine ⟨a • m, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨mx, rfl⟩ := hx
      obtain ⟨my, rfl⟩ := hy
      exact ⟨mx + my, by rw [TensorProduct.tmul_add]⟩
  choose b hb using fun i ↦ h_surj (e i)
  have h_span : Submodule.span V (Set.range b) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis b e hb
  have h_lin : LinearIndependent V b := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    by_contra hci
    let S := s.filter fun j ↦ c j ≠ 0
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, hci⟩
    have h_sum_S : ∑ j ∈ S, c j • b j = 0 := by
      rw [← hc]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjS ↦ ?_
      have hcj : c j = 0 := by
        by_contra hne
        exact hjS (Finset.mem_filter.mpr ⟨hj, hne⟩)
      rw [hcj, zero_smul]
    obtain ⟨i₀, hi₀S, h_dvd⟩ := exists_dvd_forall_mem S ⟨i, hiS⟩ c
    obtain ⟨-, hci₀⟩ := Finset.mem_filter.mp hi₀S
    let w : _ → V := fun j ↦
      if hj : j = i₀ then 1 else if hjS : j ∈ S then (h_dvd j hjS).choose else 0
    have hw_i₀ : w i₀ = 1 := by dsimp only [w]; split_ifs <;> [rfl; contradiction]
    have h_factor : ∀ j ∈ S, c j = c i₀ * w j := by
      intro j hjS
      dsimp only [w]
      split_ifs with hji₀
      · subst hji₀; exact (mul_one _).symm
      · exact (h_dvd j hjS).choose_spec
    have h_mul_sum : c i₀ • ∑ j ∈ S, w j • b j = 0 := by
      rw [Finset.smul_sum]
      calc
        ∑ j ∈ S, c i₀ • (w j • b j) = ∑ j ∈ S, (c i₀ * w j) • b j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul]
        _ = ∑ j ∈ S, c j • b j := by
          refine Finset.sum_congr rfl fun j hjS ↦ ?_
          rw [← h_factor j hjS]
        _ = 0 := h_sum_S
    have h_sum_w : ∑ j ∈ S, w j • b j = 0 :=
      (smul_eq_zero.mp h_mul_sum).resolve_left hci₀
    let φ : M →ₗ[V] TensorProduct V k M := TensorProduct.mk V k M 1
    have h_phi_sum : ∑ j ∈ S, (algebraMap V k (w j)) • e j = 0 := by
      calc
        ∑ j ∈ S, (algebraMap V k (w j)) • e j
            = ∑ j ∈ S, w j • φ (b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hb j, algebraMap_smul]
          rfl
        _ = φ (∑ j ∈ S, w j • b j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
        _ = 0 := by rw [h_sum_w, map_zero]
    have h_w_zero := linearIndependent_iff'.mp e.linearIndependent S
      (fun j ↦ algebraMap V k (w j)) h_phi_sum i₀ hi₀S
    rw [hw_i₀, map_one] at h_w_zero
    exact one_ne_zero h_w_zero
  exact Module.Free.of_basis (Module.Basis.mk h_lin h_span.ge)

end PaperLib.ValuationRing
