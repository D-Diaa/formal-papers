/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial-Bundle Stabilization and Adams `buStep` Homotopy Compatibility

Combines the exterior-power Pascal embedding from `GrassmannTensorEmbed` with the symmetric
polynomial identity `shiftAlgHom (newtonPoly q) = newtonPoly q + 1` and stable
orthogonal-complement cancellation to prove `homotopic_adamsSubOne_buStep`:
`adamsSubOneGrassmann q ∘ buStep n ≃ adamsSubOneGrassmann q` in `complexBU` for all `q ≥ 1, n ≥ 0`.
-/

public noncomputable section

open Module Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
open scoped BigOperators Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift

/-! ### 1. Polynomial Shift and Homotopy Stabilization of `adamsSubOneGrassmann` -/

section PolyBundleStabilization

/-- Shifted monomial expansion obtained by substituting `x_i ↦ x_i + 1` on a list of exponents. -/
def shiftMonom : List ℕ → List (List ℕ)
  | [] => [[]]
  | 0 :: ks => shiftMonom ks
  | 1 :: ks =>
      let tail := shiftMonom ks
      tail.map (fun b ↦ 1 :: b) ++ tail
  | (m + 2) :: ks =>
      let tail := shiftMonom ks
      tail.map (fun b ↦ (m + 2) :: b) ++ tail.map (fun b ↦ (m + 1) :: b)

/-- Polynomial shift of a sum of exterior-power monomials (`\label{def:sct-apm-shift}`). -/
def shiftList (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap shiftMonom

private lemma grassmannEquiv_polyBundle_append {r N : ℕ} (L₁ L₂ : List (List ℕ)) :
    GrassmannEquiv (fun V : finiteGrassmannian ℂ r N ↦
        blockSum (polyBundleGrassmann L₁ V) (polyBundleGrassmann L₂ V))
      (polyBundleGrassmann (r := r) (N := N) (L₁ ++ L₂)) := by
  induction L₁ with
  | nil =>
    exact ((grassmannEquiv_blockSum_zero_right (polyBundleGrassmann (r := r) (N := N) L₂)
      (fun _ ↦ ⟨⊥, by simp⟩)).trans (grassmannEquiv_blockSum_comm _ _)).symm
  | cons a L₁ ih =>
    exact (grassmannEquiv_blockSum_assoc (extMonomGrassmann a) (polyBundleGrassmann L₁)
      (polyBundleGrassmann L₂)).trans
      ((GrassmannEquiv.refl (extMonomGrassmann a)).blockSum ih)

private lemma grassmannEquiv_polyBundle_map_cons {r N : ℕ} (k : ℕ) (L : List (List ℕ)) :
    GrassmannEquiv (polyBundleGrassmann (r := r) (N := N) (L.map fun b ↦ k :: b))
      (fun V ↦ tensorGrassmann (extPowerGrassmann k V) (polyBundleGrassmann L V)) := by
  induction L with
  | nil =>
    have h0' : N.choose k * polyBundleAmb N [] = 0 := by change N.choose k * 0 = 0; exact mul_zero _
    have _ : IsEmpty (Fin (polyBundleAmb N (List.map (fun b ↦ k :: b) []))) := by
      change IsEmpty (Fin 0); infer_instance
    have _ : IsEmpty (Fin (N.choose k * polyBundleAmb N [])) := by rw [h0']; infer_instance
    refine ⟨Equiv.equivOfIsEmpty _ _, fun V ↦ Submodule.ext fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ isEmptyElim i
    subst hv; simp
  | cons a L ih =>
    exact ((GrassmannEquiv.refl (fun V ↦ extMonomGrassmann (k :: a) V)).blockSum ih).trans
      (grassmannEquiv_tensor_blockSum_right (extPowerGrassmann k) (extMonomGrassmann a)
        (polyBundleGrassmann L))

private lemma grassmannEquiv_tensor_one_left_of_eq {X : Type*} {a' M' a M : ℕ}
    (ha' : a' = 1) (hM' : M' = 1) (u : X → finiteGrassmannian ℂ a' M')
    (g : X → finiteGrassmannian ℂ a M) :
    GrassmannEquiv g (fun x ↦ tensorGrassmann (u x) (g x)) := by
  subst ha'; subst hM'
  exact grassmannEquiv_tensor_one_left u g

private lemma grassmannEquiv_tensor_extZero_left {X : Type*} {r N a M : ℕ}
    (f : X → finiteGrassmannian ℂ r N) (g : X → finiteGrassmannian ℂ a M) :
    GrassmannEquiv g (fun x ↦ tensorGrassmann (extPowerGrassmann 0 (f x)) (g x)) :=
  grassmannEquiv_tensor_one_left_of_eq (Nat.choose_zero_right r) (Nat.choose_zero_right N)
    (fun x ↦ extPowerGrassmann 0 (f x)) g

private lemma grassmannEmbed_polyBundle_shiftMonom (n : ℕ) (a : List ℕ) :
    GrassmannEmbed (polyBundleGrassmann (r := n) (N := 2 * n) (shiftMonom a))
      (fun V : buStage n ↦ extMonomGrassmann a (buStep n V)) := by
  induction a with
  | nil =>
    exact (grassmannEquiv_blockSum_zero_right
      (fun _ : buStage n ↦ (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 1 1))
      (fun _ ↦ ⟨⊥, by simp⟩)).symm.toEmbed
  | cons k ks ih =>
    match k with
    | 0 =>
      simp only [shiftMonom, extMonomGrassmann_cons]
      exact ih.trans (grassmannEquiv_tensor_extZero_left (buStep n)
        (fun V ↦ extMonomGrassmann ks (buStep n V))).toEmbed
    | 1 =>
      simp only [shiftMonom, extMonomGrassmann_cons]
      have h1 := (grassmannEquiv_polyBundle_append (r := n) (N := 2 * n)
        ((shiftMonom ks).map fun b ↦ 1 :: b) (shiftMonom ks)).symm
      have h2 :=
        (grassmannEquiv_polyBundle_map_cons (r := n) (N := 2 * n) 1 (shiftMonom ks)).blockSum
        (grassmannEquiv_tensor_extZero_left (id : buStage n → buStage n)
          (polyBundleGrassmann (shiftMonom ks)))
      have h3 := grassmannEquiv_tensor_blockSum_left (extPowerGrassmann 1 (r := n) (N := 2 * n))
        (extPowerGrassmann 0 (r := n) (N := 2 * n)) (polyBundleGrassmann (shiftMonom ks))
      have h4 := GrassmannEmbed.tensor (grassmannEmbed_extPower_buStep 0 n) ih
      exact ((h1.trans (h2.trans h3)).toEmbed).trans h4
    | m + 2 =>
      simp only [shiftMonom, extMonomGrassmann_cons]
      have h1 := (grassmannEquiv_polyBundle_append (r := n) (N := 2 * n)
        ((shiftMonom ks).map fun b ↦ (m + 2) :: b)
        ((shiftMonom ks).map fun b ↦ (m + 1) :: b)).symm
      have h2 := (grassmannEquiv_polyBundle_map_cons (r := n) (N := 2 * n) (m + 2)
        (shiftMonom ks)).blockSum
        (grassmannEquiv_polyBundle_map_cons (r := n) (N := 2 * n) (m + 1) (shiftMonom ks))
      have h3 := grassmannEquiv_tensor_blockSum_left
        (extPowerGrassmann (m + 2) (r := n) (N := 2 * n))
        (extPowerGrassmann (m + 1) (r := n) (N := 2 * n)) (polyBundleGrassmann (shiftMonom ks))
      have h4 := GrassmannEmbed.tensor (grassmannEmbed_extPower_buStep (m + 1) n) ih
      exact ((h1.trans (h2.trans h3)).toEmbed).trans h4

private lemma grassmannEmbed_polyBundle_shiftList (n : ℕ) (L : List (List ℕ)) :
    GrassmannEmbed (polyBundleGrassmann (r := n) (N := 2 * n) (shiftList L))
      (fun V : buStage n ↦ polyBundleGrassmann L (buStep n V)) := by
  induction L with
  | nil => exact GrassmannEmbed.refl _
  | cons a L ih =>
    change GrassmannEmbed (polyBundleGrassmann (r := n) (N := 2 * n) (shiftMonom a ++ shiftList L))
      (fun V : buStage n ↦
        blockSum (extMonomGrassmann a (buStep n V)) (polyBundleGrassmann L (buStep n V)))
    exact (grassmannEquiv_polyBundle_append (r := n) (N := 2 * n)
      (shiftMonom a) (shiftList L)).symm.toEmbed.trans
      (GrassmannEmbed.blockSum (grassmannEmbed_polyBundle_shiftMonom n a) ih)

/-- Algebra endomorphism on `MvPolynomial ℕ ℤ` realizing `e_k ↦ e_k + e_{k-1}`
(`\label{def:sct-pbs-shift}`). -/
def shiftAlgHom : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ :=
  MvPolynomial.aeval fun k ↦
    match k with
    | 0 => 1
    | 1 => MvPolynomial.X 1 + 1
    | m + 2 => MvPolynomial.X (m + 2) + MvPolynomial.X (m + 1)

private lemma listToMvPoly_append (L₁ L₂ : List (List ℕ)) :
    listToMvPoly (L₁ ++ L₂) = listToMvPoly L₁ + listToMvPoly L₂ :=
  listToMvPoly_append_eq L₁ L₂

private lemma listToMvPoly_map_cons (k : ℕ) (L : List (List ℕ)) :
    listToMvPoly (L.map fun b ↦ k :: b) = MvPolynomial.X k * listToMvPoly L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, listToMvPoly_cons_eq, List.prod_cons] at ih ⊢
    rw [ih, mul_add]

private lemma listToMvPoly_shiftMonom (a : List ℕ) :
    listToMvPoly (shiftMonom a) =
      shiftAlgHom (a.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod := by
  induction a with
  | nil => simp [shiftMonom]
  | cons k ks ih =>
    match k with
    | 0 => simp [shiftMonom, shiftAlgHom, ih]
    | 1 =>
      simp only [shiftMonom, listToMvPoly_append, listToMvPoly_map_cons, ih, List.map_cons,
        List.prod_cons, map_mul, shiftAlgHom, MvPolynomial.aeval_X]
      ring
    | m + 2 =>
      simp only [shiftMonom, listToMvPoly_append, listToMvPoly_map_cons, ih, List.map_cons,
        List.prod_cons, map_mul, shiftAlgHom, MvPolynomial.aeval_X]
      ring

private lemma listToMvPoly_shiftList (L : List (List ℕ)) :
    listToMvPoly (shiftList L) = shiftAlgHom (listToMvPoly L) := by
  induction L with
  | nil => simp [shiftList]
  | cons a L ih =>
    change listToMvPoly (shiftMonom a ++ shiftList L) = _
    rw [listToMvPoly_append, listToMvPoly_shiftMonom, ih]
    simp only [listToMvPoly_cons_eq, map_add]

private lemma shiftAlgHom_support_bounds {q : ℕ} {p : MvPolynomial ℕ ℤ}
    (hp : ∀ μ ∈ p.support, ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q) :
    ∀ μ ∈ (shiftAlgHom p).support, ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q := by
  have hMon (μ : ℕ →₀ ℕ) (hμ : ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q) :
      ∀ ν ∈ (shiftAlgHom (MvPolynomial.monomial μ 1)).support, ∀ k, ν k ≠ 0 → 1 ≤ k ∧ k ≤ q := by
    induction μ using Finsupp.induction with
    | zero =>
      intro ν hν k hk
      simp only [MvPolynomial.monomial_zero', map_one, MvPolynomial.support_one,
        Finset.mem_singleton] at hν
      subst hν; simp at hk
    | single_add a b f ha hb ih =>
      have haB : 1 ≤ a ∧ a ≤ q := hμ a (by simp [Finsupp.add_apply, hb])
      have hfB : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ q := fun k hk ↦
        hμ k (by
          by_cases hka : k = a
          · subst hka; simp [Finsupp.add_apply, hb]
          · simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hka, hk])
      have hX (c : ℕ) (hc1 : 1 ≤ c) (hcq : c ≤ q) :
          ∀ ν ∈ (shiftAlgHom (MvPolynomial.X c)).support, ∀ k, ν k ≠ 0 → 1 ≤ k ∧ k ≤ q := by
        intro ν hν k hk
        match c with
        | 0 => omega
        | 1 =>
          simp only [shiftAlgHom, MvPolynomial.aeval_X] at hν
          rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h1
          · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1
            subst h1; by_cases hk1 : k = 1
            · subst hk1; exact ⟨le_rfl, hcq⟩
            · exact absurd (Finsupp.single_eq_of_ne hk1) hk
          · rw [MvPolynomial.support_one, Finset.mem_singleton] at h1
            subst h1; simp at hk
        | m + 2 =>
          simp only [shiftAlgHom, MvPolynomial.aeval_X] at hν
          rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h1
          · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1
            subst h1
            by_cases hke : k = m + 2
            · subst hke; omega
            · exact absurd (Finsupp.single_eq_of_ne hke) hk
          · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1
            subst h1
            by_cases hke : k = m + 1
            · subst hke; omega
            · exact absurd (Finsupp.single_eq_of_ne hke) hk
      have hPow : ∀ n : ℕ, ∀ ν ∈ ((shiftAlgHom (MvPolynomial.X a)) ^ n).support,
          ∀ k, ν k ≠ 0 → 1 ≤ k ∧ k ≤ q := fun n ↦ by
        induction n with
        | zero =>
          intro ν hν k hk
          rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hν
          subst hν; simp at hk
        | succ n ihn =>
          intro ν hν k hk
          rw [pow_succ] at hν
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
          by_cases huk : u k = 0
          · exact hX a haB.1 haB.2 v hv k (by intro hvk; exact hk (by simp [huk, hvk]))
          · exact ihn u hu k huk
      intro ν hν k hk
      have hEq : MvPolynomial.monomial (Finsupp.single a b + f) (1 : ℤ) =
          (MvPolynomial.X a) ^ b * MvPolynomial.monomial f 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hEq, map_mul, map_pow] at hν
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
      by_cases huk : u k = 0
      · exact ih hfB v hv k (by intro hvk; exact hk (by simp [huk, hvk]))
      · exact hPow b u hu k huk
  intro ν hν k hk
  rw [MvPolynomial.as_sum p, map_sum] at hν
  obtain ⟨μ, hμ, hνμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  have hsm : shiftAlgHom (MvPolynomial.monomial μ (p.coeff μ)) =
      MvPolynomial.C (p.coeff μ) * shiftAlgHom (MvPolynomial.monomial μ 1) := by
    calc shiftAlgHom (MvPolynomial.monomial μ (p.coeff μ))
        = shiftAlgHom (MvPolynomial.C (p.coeff μ) * MvPolynomial.monomial μ 1) := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
      _ = MvPolynomial.C (p.coeff μ) * shiftAlgHom (MvPolynomial.monomial μ 1) := by
            rw [map_mul, shiftAlgHom, MvPolynomial.aeval_C]; rfl
  rw [hsm] at hνμ
  have hν' : ν ∈ (shiftAlgHom (MvPolynomial.monomial μ 1)).support :=
    MvPolynomial.mem_support_iff.mpr fun h0 ↦
      MvPolynomial.mem_support_iff.mp hνμ (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact hMon μ (hp μ hμ) ν hν' k hk

/-- **Newton-Polynomial Shift Identity**: `shiftAlgHom (newtonPoly q) = newtonPoly q + 1` for all
`q ≥ 1` (`\label{lem:sct-apm-newton-shift}`). -/
@[simp] theorem shiftMonom_nil : shiftMonom [] = [[]] := by unfold shiftMonom; rfl
@[simp] theorem shiftList_nil : shiftList [] = [] := by unfold shiftList; rfl

theorem shiftAlgHom_newtonPoly {q : ℕ} (hq : 1 ≤ q) :
    shiftAlgHom (newtonPoly q) = newtonPoly q + 1 := by
  let ev : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (Fin q) ℤ :=
    MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Fin q) ℤ k)
  let evPlus : MvPolynomial (Option (Fin q)) ℤ →ₐ[ℤ] MvPolynomial (Fin q) ℤ :=
    MvPolynomial.aeval (Option.elim' 1 MvPolynomial.X)
  have hPascal (k : ℕ) :
      evPlus (MvPolynomial.esymm (Option (Fin q)) ℤ k) =
        ev (shiftAlgHom (MvPolynomial.X k)) := by
    match k with
    | 0 => simp [ev, evPlus, shiftAlgHom]
    | 1 =>
      simp only [ev, evPlus, shiftAlgHom, MvPolynomial.aeval_X, map_add, map_one,
        MvPolynomial.esymm_one]
      rw [map_sum, Fintype.sum_option]
      simp [add_comm]
    | m + 2 =>
      simp only [ev, evPlus, shiftAlgHom, MvPolynomial.aeval_X, map_add]
      rw [MvPolynomial.esymm, MvPolynomial.esymm, MvPolynomial.esymm, map_sum]
      let S := Finset.powersetCard (m + 2) (Finset.univ : Finset (Option (Fin q)))
      let S_with := S.filter (fun s ↦ (none : Option (Fin q)) ∈ s)
      let S_without := S.filter (fun s ↦ (none : Option (Fin q)) ∉ s)
      rw [← Finset.sum_filter_add_sum_filter_not S (fun s ↦ (none : Option (Fin q)) ∈ s), add_comm]
      congr 1
      · refine Finset.sum_nbij'
          (fun s ↦ s.preimage Option.some (fun _ _ _ _ h ↦ Option.some_injective _ h))
          (fun t ↦ t.map ⟨Option.some, Option.some_injective _⟩) ?_ ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hmap :
              (s.preimage Option.some (fun _ _ _ _ h ↦ Option.some_injective _ h)).map
              ⟨Option.some, Option.some_injective _⟩ = s := by
            ext x; cases x with
            | none => simp [hs.2]
            | some i =>
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
                exists_eq_right]
              exact Finset.mem_preimage
          have := congrArg Finset.card hmap
          rwa [Finset.card_map, hs.1.2] at this
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩, by simp⟩
        · intro s hs
          rw [Finset.mem_filter] at hs
          ext x; cases x with
          | none => simp [hs.2]
          | some i =>
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
              exists_eq_right]
            exact Finset.mem_preimage
        · intro t _; ext i
          exact Finset.mem_preimage.trans (by simp)
        · intro s hs
          rw [Finset.mem_filter] at hs
          have hmap :
              (s.preimage Option.some (fun _ _ _ _ h ↦ Option.some_injective _ h)).map
              ⟨Option.some, Option.some_injective _⟩ = s := by
            ext x; cases x with
            | none => simp [hs.2]
            | some i =>
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
                exists_eq_right]
              exact Finset.mem_preimage
          conv_lhs => rw [← hmap, Finset.prod_map]
          simp
      · refine Finset.sum_nbij'
          (fun s ↦ s.preimage Option.some (fun _ _ _ _ h ↦ Option.some_injective _ h))
          (fun t ↦ insert none (t.map ⟨Option.some, Option.some_injective _⟩)) ?_ ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hmap : insert none ((s.preimage Option.some
              (by intro a _ b _ h; exact Option.some_injective _ h)).map
              ⟨Option.some, Option.some_injective _⟩) = s := by
            ext x; cases x with
            | none => simp [hs.2]
            | some i =>
              simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_map,
                Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right, false_or]
              exact Finset.mem_preimage
          have := congrArg Finset.card hmap
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hs.1.2] at this
          omega
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, ht.2]⟩, by simp⟩
        · intro s hs
          rw [Finset.mem_filter] at hs
          ext x; cases x with
          | none => simp [hs.2]
          | some i =>
            simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_map,
              Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right, false_or]
            exact Finset.mem_preimage
        · intro t _; ext i
          exact Finset.mem_preimage.trans (by simp)
        · intro s hs
          rw [Finset.mem_filter] at hs
          have hmap : insert none ((s.preimage Option.some
              (by intro a _ b _ h; exact Option.some_injective _ h)).map
              ⟨Option.some, Option.some_injective _⟩) = s := by
            ext x; cases x with
            | none => simp [hs.2]
            | some i =>
              simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_map,
                Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right, false_or]
              exact Finset.mem_preimage
          conv_lhs => rw [← hmap, Finset.prod_insert (by simp), Finset.prod_map]
          simp
  have hComp : ev.comp shiftAlgHom =
      evPlus.comp (MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Option (Fin q)) ℤ k)) := by
    apply MvPolynomial.algHom_ext; intro k
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using (hPascal k).symm
  have hEvEq : ev (shiftAlgHom (newtonPoly q)) = ev (newtonPoly q + 1) := by
    have h1 := AlgHom.congr_fun hComp (newtonPoly q)
    simp only [AlgHom.comp_apply, aeval_esymm_newtonPoly (by omega : 0 < q)] at h1
    rw [h1, map_add, map_one, aeval_esymm_newtonPoly (by omega : 0 < q),
      MvPolynomial.psum, MvPolynomial.psum, map_sum, Fintype.sum_option]
    simp [evPlus, add_comm]
  -- Pull both sides back to `MvPolynomial (Fin q) ℤ` and use injectivity of `esymmAlgEquiv`.
  let inc : MvPolynomial (Fin q) ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ :=
    MvPolynomial.aeval (fun i : Fin q ↦ MvPolynomial.X (i.1 + 1))
  have hLift (p : MvPolynomial ℕ ℤ) (hp : ∀ μ ∈ p.support, ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q) :
      ∃ P : MvPolynomial (Fin q) ℤ, inc P = p := by
    refine ⟨∑ μ ∈ p.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i : Fin q ↦ μ (i.1 + 1)) (p.coeff μ), ?_⟩
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod]
    have h1 : ∏ x ∈ (Finsupp.equivFunOnFinite.symm fun i : Fin q ↦ μ (i.1 + 1)).support,
          (MvPolynomial.X (x.1 + 1) : MvPolynomial ℕ ℤ) ^ μ (x.1 + 1) =
        ∏ x : Fin q, (MvPolynomial.X (x.1 + 1) : MvPolynomial ℕ ℤ) ^ μ (x.1 + 1) :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff] at hi
        change μ (i.1 + 1) = 0 at hi; rw [hi, pow_zero]
    have hval (a : Fin q) :
        (Finsupp.equivFunOnFinite.symm fun i : Fin q ↦ μ (i.1 + 1)) a = μ (a.1 + 1) := rfl
    simp_rw [hval]
    rw [h1]
    let emb : Fin q ↪ ℕ := ⟨fun i ↦ i.1 + 1, fun _ _ h ↦ Fin.ext (by dsimp at h; omega)⟩
    have hsub : μ.support ⊆ Finset.univ.map emb := by
      intro k hk
      have ⟨h1k, hkq⟩ := hp μ hμ k (Finsupp.mem_support_iff.mp hk)
      exact Finset.mem_map.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by
        change (k - 1) + 1 = k; omega⟩
    have h2 : ∏ k ∈ μ.support, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ μ k =
        ∏ k ∈ Finset.univ.map emb, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ μ k :=
      Finset.prod_subset hsub fun k _ hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
    rw [h2, Finset.prod_map]; rfl
  have hB1 : ∀ μ ∈ (shiftAlgHom (newtonPoly q)).support, ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q :=
    shiftAlgHom_support_bounds fun μ hμ k hk ↦ newtonPoly_support_bounds hμ hk
  have hB2 : ∀ μ ∈ (newtonPoly q + 1).support, ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q := by
    intro μ hμ k hk
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h1
    · exact newtonPoly_support_bounds h1 hk
    · rw [MvPolynomial.support_one, Finset.mem_singleton] at h1; subst h1; simp at hk
  obtain ⟨P₁, hP₁⟩ := hLift _ hB1
  obtain ⟨P₂, hP₂⟩ := hLift _ hB2
  rw [← hP₁, ← hP₂] at hEvEq ⊢
  let eSymm := MvPolynomial.esymmAlgEquiv (Fin q) ℤ (Fintype.card_fin q)
  have hEvInc (P : MvPolynomial (Fin q) ℤ) : ev (inc P) = (eSymm P).1 := by
    have hC : ev.comp inc = (Subalgebra.val _).comp eSymm.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i
      simp [ev, inc, eSymm, MvPolynomial.esymmAlgHom]
    exact AlgHom.congr_fun hC P
  rw [hEvInc, hEvInc] at hEvEq
  exact congrArg inc (eSymm.injective (Subtype.ext hEvEq))

private lemma grassmannEquiv_extMonom_of_perm {r N : ℕ} {a b : List ℕ} (h : a.Perm b) :
    GrassmannEquiv (extMonomGrassmann (r := r) (N := N) a)
      (extMonomGrassmann (r := r) (N := N) b) := by
  induction h with
  | nil => exact GrassmannEquiv.refl _
  | cons x _ ih =>
    exact (GrassmannEquiv.refl (extPowerGrassmann x (r := r) (N := N))).tensor ih
  | swap x y l =>
    exact (grassmannEquiv_tensor_assoc (extPowerGrassmann y) (extPowerGrassmann x)
      (extMonomGrassmann l)).symm.trans
      (((grassmannEquiv_tensor_comm (extPowerGrassmann y) (extPowerGrassmann x)).tensor
        (GrassmannEquiv.refl (extMonomGrassmann l))).trans
        (grassmannEquiv_tensor_assoc (extPowerGrassmann x) (extPowerGrassmann y)
          (extMonomGrassmann l)))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def monomFinsupp : List ℕ → (ℕ →₀ ℕ)
  | [] => 0
  | k :: ks => Finsupp.single k 1 + monomFinsupp ks

private lemma prod_X_eq_monomial_monomFinsupp (a : List ℕ) :
    (a.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod =
      MvPolynomial.monomial (monomFinsupp a) 1 := by
  induction a with
  | nil => simp [monomFinsupp]
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons, ih, monomFinsupp, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma monomFinsupp_apply_eq_count (a : List ℕ) (k : ℕ) :
    monomFinsupp a k = a.count k := by
  induction a with
  | nil => simp [monomFinsupp]
  | cons x xs ih =>
    simp only [monomFinsupp, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : x = k
    · subst h; simp [Nat.add_comm]
    · simp [h]

private lemma perm_of_monomFinsupp_eq {a b : List ℕ} (h : monomFinsupp a = monomFinsupp b) :
    a.Perm b := by
  rw [List.perm_iff_count]; intro k
  have hk := congrArg (fun f : ℕ →₀ ℕ ↦ f k) h
  rwa [monomFinsupp_apply_eq_count, monomFinsupp_apply_eq_count] at hk

private lemma coeff_add_apply (p q : MvPolynomial ℕ ℤ) (μ : ℕ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ :=
  (congrArg (fun f : (ℕ →₀ ℕ) →₀ ℤ ↦ f μ)
    (AddMonoidAlgebra.coeff_add (R := ℤ) (M := ℕ →₀ ℕ) p q)).trans (Finsupp.add_apply _ _ _)

private lemma listToMvPoly_cons (a : List ℕ) (L : List (List ℕ)) :
    listToMvPoly (a :: L) = MvPolynomial.monomial (monomFinsupp a) 1 + listToMvPoly L := by
  simp only [listToMvPoly_cons_eq, prod_X_eq_monomial_monomFinsupp]

private lemma coeff_listToMvPoly_nonneg (L : List (List ℕ)) (μ : ℕ →₀ ℕ) :
    0 ≤ (listToMvPoly L).coeff μ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [listToMvPoly_cons, coeff_add_apply, MvPolynomial.coeff_monomial]
    split_ifs <;> omega

private lemma exists_mem_of_coeff_listToMvPoly_pos {L : List (List ℕ)} {μ : ℕ →₀ ℕ}
    (h : 0 < (listToMvPoly L).coeff μ) : ∃ b ∈ L, monomFinsupp b = μ := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [listToMvPoly_cons, coeff_add_apply, MvPolynomial.coeff_monomial] at h
    by_cases ha : monomFinsupp a = μ
    · exact ⟨a, List.mem_cons_self, ha⟩
    · simp only [ha, ↓reduceIte, zero_add] at h
      obtain ⟨b, hb, hbm⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem a hb, hbm⟩

private lemma grassmannEquiv_polyBundle_of_listToMvPoly_eq {r N : ℕ}
    {L₁ L₂ : List (List ℕ)} (h : listToMvPoly L₁ = listToMvPoly L₂) :
    GrassmannEquiv (polyBundleGrassmann (r := r) (N := N) L₁)
      (polyBundleGrassmann (r := r) (N := N) L₂) := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact GrassmannEquiv.refl _
    | cons b L₂' =>
      exfalso
      have hpos : 0 < (listToMvPoly (b :: L₂')).coeff (monomFinsupp b) := by
        rw [listToMvPoly_cons, coeff_add_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        have := coeff_listToMvPoly_nonneg L₂' (monomFinsupp b)
        omega
      rw [← h] at hpos; simp at hpos
  | cons a L₁ ih =>
    have hpos : 0 < (listToMvPoly L₂).coeff (monomFinsupp a) := by
      rw [← h, listToMvPoly_cons, coeff_add_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      have := coeff_listToMvPoly_nonneg L₁ (monomFinsupp a)
      omega
    obtain ⟨b, hbL₂, hbm⟩ := exists_mem_of_coeff_listToMvPoly_pos hpos
    obtain ⟨L₂a, L₂b, rfl⟩ := List.append_of_mem hbL₂
    have hPerm : a.Perm b := perm_of_monomFinsupp_eq hbm.symm
    have hRest : listToMvPoly L₁ = listToMvPoly (L₂a ++ L₂b) := by
      have hL : listToMvPoly (a :: L₁) =
          MvPolynomial.monomial (monomFinsupp a) 1 + listToMvPoly L₁ := listToMvPoly_cons a L₁
      have hR : listToMvPoly (L₂a ++ b :: L₂b) =
          MvPolynomial.monomial (monomFinsupp a) 1 + listToMvPoly (L₂a ++ L₂b) := by
        rw [listToMvPoly_append, listToMvPoly_cons, listToMvPoly_append, hbm]
        abel
      rw [hL, hR] at h
      exact add_left_cancel h
    have hIH := ih hRest
    have hAB := (grassmannEquiv_extMonom_of_perm (r := r) (N := N) hPerm).blockSum hIH
    have hRearr : GrassmannEquiv
        (fun V : finiteGrassmannian ℂ r N ↦
          blockSum (extMonomGrassmann b V) (polyBundleGrassmann (L₂a ++ L₂b) V))
        (polyBundleGrassmann (r := r) (N := N) (L₂a ++ b :: L₂b)) :=
      ((GrassmannEquiv.refl _).blockSum
        (grassmannEquiv_polyBundle_append (r := r) (N := N) L₂a L₂b).symm).trans
        ((grassmannEquiv_blockSum_assoc _ _ _).symm.trans
          (((grassmannEquiv_blockSum_comm _ _).blockSum (GrassmannEquiv.refl _)).trans
            ((grassmannEquiv_blockSum_assoc _ _ _).trans
              (grassmannEquiv_polyBundle_append (r := r) (N := N) L₂a (b :: L₂b)))))
    exact hAB.trans hRearr

private lemma extMonomRank_le_amb {r N : ℕ} (h : r ≤ N) :
    ∀ a : List ℕ, extMonomRank r a ≤ extMonomAmb N a
  | [] => le_rfl
  | k :: ks => Nat.mul_le_mul (Nat.choose_le_choose k h) (extMonomRank_le_amb h ks)

theorem polyBundleRank_le_amb {r N : ℕ} (h : r ≤ N) :
    ∀ L : List (List ℕ), polyBundleRank r L ≤ polyBundleAmb N L
  | [] => le_rfl
  | a :: L => Nat.add_le_add (extMonomRank_le_amb h a) (polyBundleRank_le_amb h L)

private lemma homotopic_bu_blockSum_self_orth {X : Type*} [TopologicalSpace X]
    {a M b N : ℕ} (ha : a ≤ M) (hb : b ≤ N)
    (f : C(X, finiteGrassmannian ℂ a M)) (g : C(X, finiteGrassmannian ℂ b N)) :
    let gO : C(X, finiteGrassmannian ℂ (b + (N - b)) (N + N)) :=
      ⟨fun x ↦ blockSum (g x) (orthoComplement (g x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (g.continuous.prodMk ((continuous_orthoComplement b N).comp g.continuous))⟩
    let fgO : C(X, finiteGrassmannian ℂ (a + (b + (N - b))) (M + (N + N))) :=
      ⟨fun x ↦ blockSum (f x) (gO x),
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk gO.continuous)⟩
    ((grassmannToComplexBU (by omega : a + (b + (N - b)) ≤ M + (N + N))).comp fgO).Homotopic
      ((grassmannToComplexBU ha).comp f) := by
  intro gO fgO
  obtain ⟨Wc, ⟨Hg⟩⟩ := exists_const_homotopic_blockSum_orthoComplement hb g
  have h1 : fgO.Homotopic ⟨fun x ↦ blockSum (f x) Wc,
      (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk continuous_const)⟩ :=
    ⟨{ toFun := fun p ↦ blockSum (f p.2) (Hg p)
       continuous_toFun := (continuous_blockSum (𝕜 := ℂ)).comp
         ((f.continuous.comp continuous_snd).prodMk Hg.continuous)
       map_zero_left := fun x ↦ by simp [fgO, gO, Hg.apply_zero]
       map_one_left := fun x ↦ by simp [Hg.apply_one] }⟩
  exact ((ContinuousMap.Homotopic.refl _).comp h1).trans
    (homotopic_grassmannToComplexBU_blockSum_const ha (by omega) f Wc)

/-- **Homotopy Stabilization of `adamsSubOneGrassmann q`** along `buStep n`:
for every `q ≥ 1` and `n : ℕ`, `adamsSubOneGrassmann q ∘ buStep n` and `adamsSubOneGrassmann q`
induce homotopic maps `buStage n → complexBU` (`\label{thm:sct-apm-buStep}`). -/
theorem homotopic_adamsSubOne_buStep (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    let r1 := polyBundleRank (n + 1) (adamsPosList q) +
      ((polyBundleAmb (2 * (n + 1)) (adamsNegList q) - polyBundleRank (n + 1) (adamsNegList q)) +
        (2 * (n + 1) - (n + 1)))
    let N1 := polyBundleAmb (2 * (n + 1)) (adamsPosList q) +
      (polyBundleAmb (2 * (n + 1)) (adamsNegList q) + 2 * (n + 1))
    let r0 := polyBundleRank n (adamsPosList q) +
      ((polyBundleAmb (2 * n) (adamsNegList q) - polyBundleRank n (adamsNegList q)) +
        (2 * n - n))
    let N0 := polyBundleAmb (2 * n) (adamsPosList q) +
      (polyBundleAmb (2 * n) (adamsNegList q) + 2 * n)
    have h1 : r1 ≤ N1 := by
      have := polyBundleRank_le_amb (by omega : n + 1 ≤ 2 * (n + 1)) (adamsPosList q)
      have := polyBundleRank_le_amb (by omega : n + 1 ≤ 2 * (n + 1)) (adamsNegList q)
      omega
    have h0 : r0 ≤ N0 := by
      have := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsPosList q)
      have := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsNegList q)
      omega
    ((grassmannToComplexBU h1).comp
        ⟨fun V ↦ adamsSubOneGrassmann q (buStep n V),
          (continuous_adamsSubOneGrassmann q (n + 1) (2 * (n + 1))).comp
            (continuous_buStep n)⟩).Homotopic
      ((grassmannToComplexBU h0).comp
        ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q n (2 * n)⟩) := by
  intro r1 N1 r0 N0 h1 h0
  -- Name the 6 constituent bundles on `buStage n`.
  let P1 : C(buStage n, _) :=
    ⟨fun V ↦ adamsPosGrassmann q (buStep n V),
      (continuous_adamsPosGrassmann q _ _).comp (continuous_buStep n)⟩
  let Q1 : C(buStage n, _) :=
    ⟨fun V ↦ adamsNegGrassmann q (buStep n V),
      (continuous_adamsNegGrassmann q _ _).comp (continuous_buStep n)⟩
  let S1 : C(buStage n, buStage (n + 1)) := ⟨buStep n, continuous_buStep n⟩
  let P0 : C(buStage n, _) := ⟨adamsPosGrassmann q, continuous_adamsPosGrassmann q n (2 * n)⟩
  let Q0 : C(buStage n, _) := ⟨adamsNegGrassmann q, continuous_adamsNegGrassmann q n (2 * n)⟩
  let S0 : C(buStage n, buStage n) := ContinuousMap.id (buStage n)
  let Q1O : C(buStage n, _) := ⟨fun V ↦ orthoComplement (Q1 V),
    (continuous_orthoComplement _ _).comp Q1.continuous⟩
  let S1O : C(buStage n, _) := ⟨fun V ↦ orthoComplement (S1 V),
    (continuous_orthoComplement _ _).comp S1.continuous⟩
  let Q0O : C(buStage n, _) := ⟨fun V ↦ orthoComplement (Q0 V),
    (continuous_orthoComplement _ _).comp Q0.continuous⟩
  let S0O : C(buStage n, _) := ⟨fun V ↦ orthoComplement (S0 V),
    (continuous_orthoComplement _ _).comp S0.continuous⟩
  let f : C(buStage n, finiteGrassmannian ℂ r1 N1) :=
    ⟨fun V ↦ adamsSubOneGrassmann q (buStep n V),
      (continuous_adamsSubOneGrassmann q (n + 1) (2 * (n + 1))).comp (continuous_buStep n)⟩
  let g : C(buStage n, finiteGrassmannian ℂ r0 N0) :=
    ⟨adamsSubOneGrassmann q, continuous_adamsSubOneGrassmann q n (2 * n)⟩
  let H1 : C(buStage n, _) := ⟨fun V ↦ blockSum (Q1 V) (S1 V),
    (continuous_blockSum (𝕜 := ℂ)).comp (Q1.continuous.prodMk S1.continuous)⟩
  let H0 : C(buStage n, _) := ⟨fun V ↦ blockSum (Q0 V) (S0 V),
    (continuous_blockSum (𝕜 := ℂ)).comp (Q0.continuous.prodMk S0.continuous)⟩
  let H : C(buStage n, _) := ⟨fun V ↦ blockSum (H1 V) (H0 V),
    (continuous_blockSum (𝕜 := ℂ)).comp (H1.continuous.prodMk H0.continuous)⟩
  let HO : C(buStage n, _) := ⟨fun V ↦ orthoComplement (H V),
    (continuous_orthoComplement _ _).comp H.continuous⟩
  let LHS : C(buStage n, _) := ⟨fun V ↦ blockSum (P1 V) (H0 V),
    (continuous_blockSum (𝕜 := ℂ)).comp (P1.continuous.prodMk H0.continuous)⟩
  let RHS : C(buStage n, _) := ⟨fun V ↦ blockSum (P0 V) (H1 V),
    (continuous_blockSum (𝕜 := ℂ)).comp (P0.continuous.prodMk H1.continuous)⟩
  let LHSH : C(buStage n, _) := ⟨fun V ↦ blockSum (LHS V) (HO V),
    (continuous_blockSum (𝕜 := ℂ)).comp (LHS.continuous.prodMk HO.continuous)⟩
  let RHSH : C(buStage n, _) := ⟨fun V ↦ blockSum (RHS V) (HO V),
    (continuous_blockSum (𝕜 := ℂ)).comp (RHS.continuous.prodMk HO.continuous)⟩
  have hP1le := polyBundleRank_le_amb (by omega : n + 1 ≤ 2 * (n + 1)) (adamsPosList q)
  have hQ1le := polyBundleRank_le_amb (by omega : n + 1 ≤ 2 * (n + 1)) (adamsNegList q)
  have hP0le := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsPosList q)
  have hQ0le := polyBundleRank_le_amb (by omega : n ≤ 2 * n) (adamsNegList q)
  have hS1le : n + 1 ≤ 2 * (n + 1) := by omega
  have hS0le : n ≤ 2 * n := by omega
  have hHle : (polyBundleRank (n + 1) (adamsNegList q) + (n + 1)) +
      (polyBundleRank n (adamsNegList q) + n) ≤
      (polyBundleAmb (2 * (n + 1)) (adamsNegList q) + 2 * (n + 1)) +
      (polyBundleAmb (2 * n) (adamsNegList q) + 2 * n) := by omega
  -- Step 1: `f ≃ f ⊕ (H ⊕ Hᗮ) ≃ ((LHS ⊕ Hᗮ) ⊕ (Q1 ⊕ Q1ᗮ)) ⊕ (S1 ⊕ S1ᗮ) ≃ LHS ⊕ Hᗮ`.
  have hf_to_LHS : ((grassmannToComplexBU h1).comp f).Homotopic
      ((grassmannToComplexBU (by omega)).comp LHSH) := by
    let Q1pair : C(buStage n, _) := ⟨fun V ↦ blockSum (Q1 V) (Q1O V),
      (continuous_blockSum (𝕜 := ℂ)).comp (Q1.continuous.prodMk Q1O.continuous)⟩
    let S1pair : C(buStage n, _) := ⟨fun V ↦ blockSum (S1 V) (S1O V),
      (continuous_blockSum (𝕜 := ℂ)).comp (S1.continuous.prodMk S1O.continuous)⟩
    let stepA : C(buStage n, _) := ⟨fun V ↦ blockSum (LHSH V) (Q1pair V),
      (continuous_blockSum (𝕜 := ℂ)).comp (LHSH.continuous.prodMk Q1pair.continuous)⟩
    let stepB : C(buStage n, _) := ⟨fun V ↦ blockSum (stepA V) (S1pair V),
      (continuous_blockSum (𝕜 := ℂ)).comp (stepA.continuous.prodMk S1pair.continuous)⟩
    let fH : C(buStage n, _) := ⟨fun V ↦ blockSum (f V) (blockSum (H V) (HO V)),
      (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk
        ((continuous_blockSum (𝕜 := ℂ)).comp (H.continuous.prodMk HO.continuous)))⟩
    -- Coordinate bijection `fH ↔ stepB` rearranging the 7 summands!
    have hPerm : GrassmannEquiv fH stepB := by
      -- Rearrange `((P1 ⊕ (Q1O ⊕ S1O)) ⊕ (((Q1 ⊕ S1) ⊕ H0) ⊕ HO))` to
      -- `((((P1 ⊕ H0) ⊕ HO) ⊕ (Q1 ⊕ Q1O)) ⊕ (S1 ⊕ S1O))`.
      have hA1 : GrassmannEquiv fH
          (fun V ↦ blockSum (blockSum (P1 V) (blockSum (Q1O V) (S1O V)))
            (blockSum (blockSum (H0 V) (HO V)) (blockSum (Q1 V) (S1 V)))) :=
        (GrassmannEquiv.refl f).blockSum
          ((grassmannEquiv_blockSum_assoc H1 H0 HO).trans
            (grassmannEquiv_blockSum_comm H1 _))
      have hA2 : GrassmannEquiv
          (fun V ↦ blockSum (blockSum (P1 V) (blockSum (Q1O V) (S1O V)))
            (blockSum (blockSum (H0 V) (HO V)) (blockSum (Q1 V) (S1 V))))
          (fun V ↦ blockSum (blockSum (P1 V) (blockSum (H0 V) (HO V)))
            (blockSum (blockSum (Q1O V) (S1O V)) (blockSum (Q1 V) (S1 V)))) :=
        (grassmannEquiv_blockSum_assoc _ _ _).trans
          (((GrassmannEquiv.refl _).blockSum
            ((grassmannEquiv_blockSum_assoc _ _ _).symm.trans
              (((grassmannEquiv_blockSum_comm _ _).blockSum (GrassmannEquiv.refl _)).trans
                (grassmannEquiv_blockSum_assoc _ _ _)))).trans
            (grassmannEquiv_blockSum_assoc _ _ _).symm)
      have hA3 : GrassmannEquiv
          (fun V ↦ blockSum (P1 V) (blockSum (H0 V) (HO V))) LHSH :=
        (grassmannEquiv_blockSum_assoc P1 H0 HO).symm
      have hA4 : GrassmannEquiv
          (fun V ↦ blockSum (blockSum (Q1O V) (S1O V)) (blockSum (Q1 V) (S1 V)))
          (fun V ↦ blockSum (Q1pair V) (S1pair V)) :=
        ((grassmannEquiv_blockSum_assoc _ _ _).trans
          (((GrassmannEquiv.refl _).blockSum
            ((grassmannEquiv_blockSum_assoc _ _ _).symm.trans
              (((grassmannEquiv_blockSum_comm _ _).blockSum (GrassmannEquiv.refl _)).trans
                (grassmannEquiv_blockSum_assoc _ _ _)))).trans
            (grassmannEquiv_blockSum_assoc _ _ _).symm)).trans
          ((grassmannEquiv_blockSum_comm Q1O Q1).blockSum (grassmannEquiv_blockSum_comm S1O S1))
      exact hA1.trans (hA2.trans ((hA3.blockSum hA4).trans
        (grassmannEquiv_blockSum_assoc LHSH Q1pair S1pair).symm))
    exact (homotopic_bu_blockSum_self_orth h1 hHle f H).symm.trans
      ((homotopic_grassmannToComplexBU_of_embed _ _ fH stepB hPerm.toEmbed).trans
        ((homotopic_bu_blockSum_self_orth (by omega) hS1le stepA S1).trans
          (homotopic_bu_blockSum_self_orth (by omega) hQ1le LHSH Q1)))
  -- Step 2: symmetrically `g ≃ g ⊕ (H ⊕ Hᗮ) ≃ ((RHS ⊕ Hᗮ) ⊕ (Q0 ⊕ Q0ᗮ)) ⊕ (S0 ⊕ S0ᗮ) ≃ RHS ⊕ Hᗮ`.
  have hg_to_RHS : ((grassmannToComplexBU h0).comp g).Homotopic
      ((grassmannToComplexBU (by omega)).comp RHSH) := by
    let Q0pair : C(buStage n, _) := ⟨fun V ↦ blockSum (Q0 V) (Q0O V),
      (continuous_blockSum (𝕜 := ℂ)).comp (Q0.continuous.prodMk Q0O.continuous)⟩
    let S0pair : C(buStage n, _) := ⟨fun V ↦ blockSum (S0 V) (S0O V),
      (continuous_blockSum (𝕜 := ℂ)).comp (S0.continuous.prodMk S0O.continuous)⟩
    let stepA : C(buStage n, _) := ⟨fun V ↦ blockSum (RHSH V) (Q0pair V),
      (continuous_blockSum (𝕜 := ℂ)).comp (RHSH.continuous.prodMk Q0pair.continuous)⟩
    let stepB : C(buStage n, _) := ⟨fun V ↦ blockSum (stepA V) (S0pair V),
      (continuous_blockSum (𝕜 := ℂ)).comp (stepA.continuous.prodMk S0pair.continuous)⟩
    let gH : C(buStage n, _) := ⟨fun V ↦ blockSum (g V) (blockSum (H V) (HO V)),
      (continuous_blockSum (𝕜 := ℂ)).comp (g.continuous.prodMk
        ((continuous_blockSum (𝕜 := ℂ)).comp (H.continuous.prodMk HO.continuous)))⟩
    have hPerm : GrassmannEquiv gH stepB := by
      have hA1 : GrassmannEquiv gH
          (fun V ↦ blockSum (blockSum (P0 V) (blockSum (Q0O V) (S0O V)))
            (blockSum (blockSum (H1 V) (HO V)) (blockSum (Q0 V) (S0 V)))) :=
        (GrassmannEquiv.refl g).blockSum
          ((((grassmannEquiv_blockSum_comm H1 H0).blockSum (GrassmannEquiv.refl HO)).trans
            (grassmannEquiv_blockSum_assoc H0 H1 HO)).trans
            (grassmannEquiv_blockSum_comm H0 _))
      have hA2 : GrassmannEquiv
          (fun V ↦ blockSum (blockSum (P0 V) (blockSum (Q0O V) (S0O V)))
            (blockSum (blockSum (H1 V) (HO V)) (blockSum (Q0 V) (S0 V))))
          (fun V ↦ blockSum (blockSum (P0 V) (blockSum (H1 V) (HO V)))
            (blockSum (blockSum (Q0O V) (S0O V)) (blockSum (Q0 V) (S0 V)))) :=
        (grassmannEquiv_blockSum_assoc _ _ _).trans
          (((GrassmannEquiv.refl _).blockSum
            ((grassmannEquiv_blockSum_assoc _ _ _).symm.trans
              (((grassmannEquiv_blockSum_comm _ _).blockSum (GrassmannEquiv.refl _)).trans
                (grassmannEquiv_blockSum_assoc _ _ _)))).trans
            (grassmannEquiv_blockSum_assoc _ _ _).symm)
      have hA3 : GrassmannEquiv
          (fun V ↦ blockSum (P0 V) (blockSum (H1 V) (HO V))) RHSH :=
        (grassmannEquiv_blockSum_assoc P0 H1 HO).symm
      have hA4 : GrassmannEquiv
          (fun V ↦ blockSum (blockSum (Q0O V) (S0O V)) (blockSum (Q0 V) (S0 V)))
          (fun V ↦ blockSum (Q0pair V) (S0pair V)) :=
        ((grassmannEquiv_blockSum_assoc _ _ _).trans
          (((GrassmannEquiv.refl _).blockSum
            ((grassmannEquiv_blockSum_assoc _ _ _).symm.trans
              (((grassmannEquiv_blockSum_comm _ _).blockSum (GrassmannEquiv.refl _)).trans
                (grassmannEquiv_blockSum_assoc _ _ _)))).trans
            (grassmannEquiv_blockSum_assoc _ _ _).symm)).trans
          ((grassmannEquiv_blockSum_comm Q0O Q0).blockSum (grassmannEquiv_blockSum_comm S0O S0))
      exact hA1.trans (hA2.trans ((hA3.blockSum hA4).trans
        (grassmannEquiv_blockSum_assoc RHSH Q0pair S0pair).symm))
    exact (homotopic_bu_blockSum_self_orth h0 hHle g H).symm.trans
      ((homotopic_grassmannToComplexBU_of_embed _ _ gH stepB hPerm.toEmbed).trans
        ((homotopic_bu_blockSum_self_orth (by omega) hS0le stepA S0).trans
          (homotopic_bu_blockSum_self_orth (by omega) hQ0le RHSH Q0)))
  -- Step 3: connect `LHS ⊕ Hᗮ` and `RHS ⊕ Hᗮ` through the polynomial bundles `LHS_list, RHS_list`.
  let L_lhs : List (List ℕ) := shiftList (adamsPosList q) ++ (adamsNegList q ++ [[1]])
  let L_rhs : List (List ℕ) := adamsPosList q ++ (shiftList (adamsNegList q) ++ [[1], []])
  let M1 : C(buStage n, _) :=
    ⟨polyBundleGrassmann L_lhs, continuous_polyBundleGrassmann n (2 * n) L_lhs⟩
  let M2 : C(buStage n, _) :=
    ⟨polyBundleGrassmann L_rhs, continuous_polyBundleGrassmann n (2 * n) L_rhs⟩
  let M1H : C(buStage n, _) := ⟨fun V ↦ blockSum (M1 V) (HO V),
    (continuous_blockSum (𝕜 := ℂ)).comp (M1.continuous.prodMk HO.continuous)⟩
  let M2H : C(buStage n, _) := ⟨fun V ↦ blockSum (M2 V) (HO V),
    (continuous_blockSum (𝕜 := ℂ)).comp (M2.continuous.prodMk HO.continuous)⟩
  have hM1le := polyBundleRank_le_amb (by omega : n ≤ 2 * n) L_lhs
  have hM2le := polyBundleRank_le_amb (by omega : n ≤ 2 * n) L_rhs
  have hPolyEq : listToMvPoly L_lhs = listToMvPoly L_rhs := by
    simp only [L_lhs, L_rhs, listToMvPoly_append, listToMvPoly_shiftList]
    have h1 : listToMvPoly [[1]] = MvPolynomial.X 1 := by simp
    have h2 : listToMvPoly [[1], []] = MvPolynomial.X 1 + 1 := by simp
    rw [h1, h2]
    have hD := congrArg shiftAlgHom (listToMvPoly_adamsPos_sub_adamsNeg q)
    rw [map_sub, shiftAlgHom_newtonPoly hq, ← listToMvPoly_adamsPos_sub_adamsNeg q] at hD
    linear_combination hD
  have hM12 : GrassmannEmbed M1H M2H :=
    ((grassmannEquiv_polyBundle_of_listToMvPoly_eq hPolyEq).blockSum
      (GrassmannEquiv.refl HO)).toEmbed
  have hExt1 : GrassmannEquiv (extMonomGrassmann (r := n) (N := 2 * n) [1]) S0 :=
    (grassmannEquiv_tensor_one_right (extPowerGrassmann 1 (r := n) (N := 2 * n))
      (extMonomGrassmann (r := n) (N := 2 * n) [])).symm.trans grassmannEquiv_extPower_one.symm
  have hOne1 : GrassmannEquiv (polyBundleGrassmann (r := n) (N := 2 * n) [[1]]) S0 :=
    (grassmannEquiv_blockSum_zero_right _ _).symm.trans hExt1
  have hM1_LHS : GrassmannEmbed M1 LHS :=
    ((grassmannEquiv_polyBundle_append _ _).symm.trans
      ((GrassmannEquiv.refl _).blockSum
        ((grassmannEquiv_polyBundle_append _ _).symm.trans
          ((GrassmannEquiv.refl _).blockSum hOne1)))).toEmbed.trans
      (GrassmannEmbed.blockSum (grassmannEmbed_polyBundle_shiftList n (adamsPosList q))
        (GrassmannEmbed.refl H0))
  have hOne2 : GrassmannEmbed (polyBundleGrassmann (r := n) (N := 2 * n) [[1], []]) S1 := by
    have hEq1 : GrassmannEquiv (polyBundleGrassmann (r := n) (N := 2 * n) [[1], []])
        (fun V ↦ blockSum (extMonomGrassmann [1] V) (extMonomGrassmann [] V)) :=
      (GrassmannEquiv.refl _).blockSum (grassmannEquiv_blockSum_zero_right _ _).symm
    exact (hEq1.trans (hExt1.blockSum (GrassmannEquiv.refl _))).toEmbed.trans
      (grassmannEmbed_buStep_blockSum_one n)
  have hM2_RHS : GrassmannEmbed M2 RHS :=
    ((grassmannEquiv_polyBundle_append _ _).symm.trans
      ((GrassmannEquiv.refl _).blockSum
        (grassmannEquiv_polyBundle_append _ _).symm)).toEmbed.trans
      (GrassmannEmbed.blockSum (GrassmannEmbed.refl P0)
        (GrassmannEmbed.blockSum (grassmannEmbed_polyBundle_shiftList n (adamsNegList q)) hOne2))
  have hMid1 := homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) M1H LHSH
    (GrassmannEmbed.blockSum hM1_LHS (GrassmannEmbed.refl HO))
  have hMid2 := homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) M1H M2H hM12
  have hMid3 := homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) M2H RHSH
    (GrassmannEmbed.blockSum hM2_RHS (GrassmannEmbed.refl HO))
  exact hf_to_LHS.trans (hMid1.symm.trans (hMid2.trans (hMid3.trans hg_to_RHS.symm)))

end PolyBundleStabilization

/-! ### 2. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `PolyBundleShift`:
1. `shiftAlgHom (newtonPoly q) = newtonPoly q + 1` at `q = 2` and `q = 3`;
2. Sharpness: at `q = 0`, `newtonPoly 0 = 0`, so `shiftAlgHom (newtonPoly 0) = 0 ≠ newtonPoly 0 + 1`
(`\label{prop:sct-pbs-ground}`). -/
theorem ground_and_sharpness_polyBundleShift :
    shiftAlgHom (newtonPoly 2) = newtonPoly 2 + 1 ∧
      shiftAlgHom (newtonPoly 3) = newtonPoly 3 + 1 ∧
      shiftAlgHom (newtonPoly 0) ≠ newtonPoly 0 + 1 := by
  refine ⟨shiftAlgHom_newtonPoly (by omega), shiftAlgHom_newtonPoly (by omega), fun h ↦ ?_⟩
  rw [newtonPoly_zero, map_zero, zero_add] at h
  exact zero_ne_one h

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
