/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WhitneyExtSum

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.WhitneyExtSum
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bivariate Polynomial Bundles and Adams Additivity on Finite Grassmannians

Combines the Whitney exterior-power direct sum from `WhitneyExtSum` with bivariate symmetric
polynomial theory to prove:

1. **Bivariate Polynomial Bundles `biPolyGrassmann`**: formal direct sums of mixed exterior-power
   monomials on `Gr_a(ℂ^M) × Gr_b(ℂ^N)`, rigid up to `GrassmannEquiv` under `biListToMvPoly`.
2. **Bivariate Newton Additivity `sumAlgHom_newtonPoly`**: proves
   `sumAlgHom (newtonPoly q) = rename inl (newtonPoly q) + rename inr (newtonPoly q)` for all
   `q ≥ 1` via `MvPolynomial.sumRingEquiv` and `MvPolynomial.esymmAlgEquiv`.
3. **Universal Grassmannian Adams Additivity**: proves `grassmannHomotopic_adams_blockSum`:
   `P_q^+(f ⊕ g) ⊕ (P_q^-(f) ⊕ P_q^-(g))` and `(P_q^+(f) ⊕ P_q^+(g)) ⊕ P_q^-(f ⊕ g)` are
   `GrassmannHomotopic`.
-/

public noncomputable section

open Module Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WhitneyExtSum
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BivariateNewtonSum

/-! ### 1. Bivariate Polynomial Bundles and Permutation Rigidity -/

section BivariateBundles

/-- Rank of a bivariate exterior-power monomial over `ℕ ⊕ ℕ`. -/
@[expose] def biMonomRank (a b : ℕ) : List (ℕ ⊕ ℕ) → ℕ
  | [] => 1
  | Sum.inl k :: ks => a.choose k * biMonomRank a b ks
  | Sum.inr k :: ks => b.choose k * biMonomRank a b ks

/-- Ambient dimension of a bivariate exterior-power monomial over `ℕ ⊕ ℕ`. -/
@[expose] def biMonomAmb (M N : ℕ) : List (ℕ ⊕ ℕ) → ℕ
  | [] => 1
  | Sum.inl k :: ks => M.choose k * biMonomAmb M N ks
  | Sum.inr k :: ks => N.choose k * biMonomAmb M N ks

/-- Bivariate exterior-power monomial on `Gr_a(ℂ^M) × Gr_b(ℂ^N)` (`\label{def:sct-bns-bi}`). -/
def biMonomGrassmann {a M b N : ℕ} :
    (s : List (ℕ ⊕ ℕ)) → finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N →
      finiteGrassmannian ℂ (biMonomRank a b s) (biMonomAmb M N s)
  | [], _ => ⟨⊤, by change finrank ℂ (⊤ : Submodule ℂ (Fin 1 → ℂ)) = 1; simp⟩
  | Sum.inl k :: ks, p => tensorGrassmann (extPowerGrassmann k p.1) (biMonomGrassmann ks p)
  | Sum.inr k :: ks, p => tensorGrassmann (extPowerGrassmann k p.2) (biMonomGrassmann ks p)

/-- Rank of a bivariate formal sum of exterior-power monomials. -/
@[expose] def biPolyRank (a b : ℕ) : List (List (ℕ ⊕ ℕ)) → ℕ
  | [] => 0
  | s :: L => biMonomRank a b s + biPolyRank a b L

/-- Ambient dimension of a bivariate formal sum of exterior-power monomials. -/
@[expose] def biPolyAmb (M N : ℕ) : List (List (ℕ ⊕ ℕ)) → ℕ
  | [] => 0
  | s :: L => biMonomAmb M N s + biPolyAmb M N L

/-- Bivariate polynomial bundle on `Gr_a(ℂ^M) × Gr_b(ℂ^N)` (`\label{def:sct-bns-bi}`). -/
def biPolyGrassmann {a M b N : ℕ} :
    (L : List (List (ℕ ⊕ ℕ))) → finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N →
      finiteGrassmannian ℂ (biPolyRank a b L) (biPolyAmb M N L)
  | [], _ => ⟨⊥, by simp [biPolyRank]⟩
  | s :: L, p => blockSum (biMonomGrassmann s p) (biPolyGrassmann L p)

/-- Formal bivariate polynomial in `MvPolynomial (ℕ ⊕ ℕ) ℤ` encoded by `L`. -/
@[expose] def biListToMvPoly (L : List (List (ℕ ⊕ ℕ))) : MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  (L.map fun s ↦ (s.map fun x ↦ MvPolynomial.X x).prod).sum

@[simp] theorem biMonomRank_nil (a b : ℕ) : biMonomRank a b [] = 1 := rfl
@[simp] theorem biMonomAmb_nil (M N : ℕ) : biMonomAmb M N [] = 1 := rfl
@[simp] theorem biPolyRank_nil (a b : ℕ) : biPolyRank a b [] = 0 := rfl
@[simp] theorem biPolyAmb_nil (M N : ℕ) : biPolyAmb M N [] = 0 := rfl
@[simp] theorem biListToMvPoly_nil : biListToMvPoly [] = 0 := rfl

private lemma grassmannEquiv_biPoly_append {a M b N : ℕ} (L₁ L₂ : List (List (ℕ ⊕ ℕ))) :
    GrassmannEquiv (fun p : finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N ↦
        blockSum (biPolyGrassmann L₁ p) (biPolyGrassmann L₂ p))
      (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (L₁ ++ L₂)) := by
  induction L₁ with
  | nil =>
    exact ((grassmannEquiv_blockSum_zero_right
      (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) L₂)
      (fun _ ↦ ⟨⊥, by simp⟩)).trans (grassmannEquiv_blockSum_comm _ _)).symm
  | cons s L₁ ih =>
    exact (grassmannEquiv_blockSum_assoc (biMonomGrassmann s) (biPolyGrassmann L₁)
      (biPolyGrassmann L₂)).trans
      ((GrassmannEquiv.refl (biMonomGrassmann s)).blockSum ih)

private lemma grassmannEquiv_tensor_extZero_left {X : Type*} {r N a M : ℕ}
    (f : X → finiteGrassmannian ℂ r N) (g : X → finiteGrassmannian ℂ a M) :
    GrassmannEquiv g (fun x ↦ tensorGrassmann (extPowerGrassmann 0 (f x)) (g x)) := by
  have h1 : ∀ {a' M' : ℕ} (ha' : a' = 1) (hM' : M' = 1) (u : X → finiteGrassmannian ℂ a' M'),
      GrassmannEquiv g (fun x ↦ tensorGrassmann (u x) (g x)) := by
    rintro _ _ rfl rfl u; exact grassmannEquiv_tensor_one_left u g
  exact h1 (Nat.choose_zero_right r) (Nat.choose_zero_right N) (fun x ↦ extPowerGrassmann 0 (f x))

private lemma grassmannEquiv_biPoly_map_cons_inl {a M b N : ℕ} (k : ℕ)
    (L : List (List (ℕ ⊕ ℕ))) :
    GrassmannEquiv
      (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (L.map fun s ↦ Sum.inl k :: s))
      (fun p ↦ tensorGrassmann (extPowerGrassmann k p.1) (biPolyGrassmann L p)) := by
  let P := finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N
  let f : P → finiteGrassmannian ℂ (a.choose k) (M.choose k) := fun p ↦ extPowerGrassmann k p.1
  induction L with
  | nil =>
    have h0 : M.choose k * biPolyAmb M N [] = 0 := by change M.choose k * 0 = 0; exact mul_zero _
    have _ : IsEmpty (Fin (biPolyAmb M N (List.map (fun s ↦ Sum.inl k :: s) []))) := by
      change IsEmpty (Fin 0); infer_instance
    have _ : IsEmpty (Fin (M.choose k * biPolyAmb M N [])) := by rw [h0]; infer_instance
    refine ⟨Equiv.equivOfIsEmpty _ _, fun _ ↦ Submodule.ext fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ isEmptyElim i
    subst hv
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  | cons s L ih =>
    let g : P → finiteGrassmannian ℂ (biMonomRank a b s) (biMonomAmb M N s) := biMonomGrassmann s
    let h : P → finiteGrassmannian ℂ (biPolyRank a b L) (biPolyAmb M N L) := biPolyGrassmann L
    have hL : GrassmannEquiv
        (fun p : P ↦ blockSum (tensorGrassmann (f p) (g p))
          (biPolyGrassmann (L.map fun t ↦ Sum.inl k :: t) p))
        (fun p : P ↦ blockSum (tensorGrassmann (f p) (g p)) (tensorGrassmann (f p) (h p))) :=
      (GrassmannEquiv.refl (fun p : P ↦ tensorGrassmann (f p) (g p))).blockSum ih
    exact hL.trans (grassmannEquiv_tensor_blockSum_right f g h)

private lemma grassmannEquiv_biPoly_map_cons_inr {a M b N : ℕ} (k : ℕ)
    (L : List (List (ℕ ⊕ ℕ))) :
    GrassmannEquiv
      (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (L.map fun s ↦ Sum.inr k :: s))
      (fun p ↦ tensorGrassmann (extPowerGrassmann k p.2) (biPolyGrassmann L p)) := by
  let P := finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N
  let f : P → finiteGrassmannian ℂ (b.choose k) (N.choose k) := fun p ↦ extPowerGrassmann k p.2
  induction L with
  | nil =>
    have h0 : N.choose k * biPolyAmb M N [] = 0 := by change N.choose k * 0 = 0; exact mul_zero _
    have _ : IsEmpty (Fin (biPolyAmb M N (List.map (fun s ↦ Sum.inr k :: s) []))) := by
      change IsEmpty (Fin 0); infer_instance
    have _ : IsEmpty (Fin (N.choose k * biPolyAmb M N [])) := by rw [h0]; infer_instance
    refine ⟨Equiv.equivOfIsEmpty _ _, fun _ ↦ Submodule.ext fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ isEmptyElim i
    subst hv
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  | cons s L ih =>
    let g : P → finiteGrassmannian ℂ (biMonomRank a b s) (biMonomAmb M N s) := biMonomGrassmann s
    let h : P → finiteGrassmannian ℂ (biPolyRank a b L) (biPolyAmb M N L) := biPolyGrassmann L
    have hL : GrassmannEquiv
        (fun p : P ↦ blockSum (tensorGrassmann (f p) (g p))
          (biPolyGrassmann (L.map fun t ↦ Sum.inr k :: t) p))
        (fun p : P ↦ blockSum (tensorGrassmann (f p) (g p)) (tensorGrassmann (f p) (h p))) :=
      (GrassmannEquiv.refl (fun p : P ↦ tensorGrassmann (f p) (g p))).blockSum ih
    exact hL.trans (grassmannEquiv_tensor_blockSum_right f g h)

private lemma grassmannEquiv_tensor_swap_left {X : Type*} {r₁ N₁ r₂ N₂ r₃ N₃ : ℕ}
    (f : X → finiteGrassmannian ℂ r₁ N₁) (g : X → finiteGrassmannian ℂ r₂ N₂)
    (h : X → finiteGrassmannian ℂ r₃ N₃) :
    GrassmannEquiv (fun x ↦ tensorGrassmann (f x) (tensorGrassmann (g x) (h x)))
      (fun x ↦ tensorGrassmann (g x) (tensorGrassmann (f x) (h x))) :=
  (grassmannEquiv_tensor_assoc f g h).symm.trans
    (((grassmannEquiv_tensor_comm f g).tensor (GrassmannEquiv.refl h)).trans
      (grassmannEquiv_tensor_assoc g f h))

private lemma grassmannEquiv_biMonom_of_perm {a M b N : ℕ} {s t : List (ℕ ⊕ ℕ)} (h : s.Perm t) :
    GrassmannEquiv (biMonomGrassmann (a := a) (M := M) (b := b) (N := N) s)
      (biMonomGrassmann (a := a) (M := M) (b := b) (N := N) t) := by
  let P := finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N
  induction h with
  | nil => exact GrassmannEquiv.refl _
  | cons x _ ih =>
    cases x with
    | inl k =>
      exact (GrassmannEquiv.refl (fun p : P ↦ extPowerGrassmann k p.1)).tensor ih
    | inr k =>
      exact (GrassmannEquiv.refl (fun p : P ↦ extPowerGrassmann k p.2)).tensor ih
  | swap x y l =>
    cases x with
    | inl kx =>
      cases y with
      | inl ky =>
        exact grassmannEquiv_tensor_swap_left (fun p : P ↦ extPowerGrassmann ky p.1)
          (fun p : P ↦ extPowerGrassmann kx p.1) (biMonomGrassmann l)
      | inr ky =>
        exact grassmannEquiv_tensor_swap_left (fun p : P ↦ extPowerGrassmann ky p.2)
          (fun p : P ↦ extPowerGrassmann kx p.1) (biMonomGrassmann l)
    | inr kx =>
      cases y with
      | inl ky =>
        exact grassmannEquiv_tensor_swap_left (fun p : P ↦ extPowerGrassmann ky p.1)
          (fun p : P ↦ extPowerGrassmann kx p.2) (biMonomGrassmann l)
      | inr ky =>
        exact grassmannEquiv_tensor_swap_left (fun p : P ↦ extPowerGrassmann ky p.2)
          (fun p : P ↦ extPowerGrassmann kx p.2) (biMonomGrassmann l)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def biMonomFinsupp : List (ℕ ⊕ ℕ) → ((ℕ ⊕ ℕ) →₀ ℕ)
  | [] => 0
  | x :: xs => Finsupp.single x 1 + biMonomFinsupp xs

private lemma biProd_X_eq_monomial (s : List (ℕ ⊕ ℕ)) :
    (s.map fun x ↦ (MvPolynomial.X x : MvPolynomial (ℕ ⊕ ℕ) ℤ)).prod =
      MvPolynomial.monomial (biMonomFinsupp s) 1 := by
  induction s with
  | nil => simp [biMonomFinsupp]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, biMonomFinsupp, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma biMonomFinsupp_apply (s : List (ℕ ⊕ ℕ)) (x : ℕ ⊕ ℕ) :
    biMonomFinsupp s x = s.count x := by
  induction s with
  | nil => simp [biMonomFinsupp]
  | cons y ys ih =>
    simp only [biMonomFinsupp, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : y = x
    · subst h; simp [Nat.add_comm]
    · simp [h]

private lemma biListToMvPoly_cons (s : List (ℕ ⊕ ℕ)) (L : List (List (ℕ ⊕ ℕ))) :
    biListToMvPoly (s :: L) = MvPolynomial.monomial (biMonomFinsupp s) 1 + biListToMvPoly L := by
  simp only [biListToMvPoly, List.map_cons, List.sum_cons, biProd_X_eq_monomial]

private lemma biCoeff_add (p q : MvPolynomial (ℕ ⊕ ℕ) ℤ) (μ : (ℕ ⊕ ℕ) →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ :=
  (congrArg (fun f : ((ℕ ⊕ ℕ) →₀ ℕ) →₀ ℤ ↦ f μ)
    (AddMonoidAlgebra.coeff_add (R := ℤ) (M := (ℕ ⊕ ℕ) →₀ ℕ) p q)).trans (Finsupp.add_apply _ _ _)

private lemma coeff_biListToMvPoly_nonneg (L : List (List (ℕ ⊕ ℕ))) (μ : (ℕ ⊕ ℕ) →₀ ℕ) :
    0 ≤ (biListToMvPoly L).coeff μ := by
  induction L with
  | nil => simp [biListToMvPoly]
  | cons s L ih =>
    rw [biListToMvPoly_cons, biCoeff_add, MvPolynomial.coeff_monomial]; split_ifs <;> omega

private lemma exists_mem_of_coeff_biListToMvPoly_pos {L : List (List (ℕ ⊕ ℕ))} {μ : (ℕ ⊕ ℕ) →₀ ℕ}
    (h : 0 < (biListToMvPoly L).coeff μ) : ∃ t ∈ L, biMonomFinsupp t = μ := by
  induction L with
  | nil => simp [biListToMvPoly] at h
  | cons s L ih =>
    rw [biListToMvPoly_cons, biCoeff_add, MvPolynomial.coeff_monomial] at h
    by_cases hs : biMonomFinsupp s = μ
    · exact ⟨s, List.mem_cons_self, hs⟩
    · simp only [hs, ↓reduceIte, zero_add] at h
      obtain ⟨t, ht, htm⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem s ht, htm⟩

private lemma grassmannEquiv_biPoly_of_biListToMvPoly_eq {a M b N : ℕ}
    {L₁ L₂ : List (List (ℕ ⊕ ℕ))} (h : biListToMvPoly L₁ = biListToMvPoly L₂) :
    GrassmannEquiv (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) L₁)
      (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) L₂) := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact GrassmannEquiv.refl _
    | cons t L₂' =>
      exfalso
      have hpos : 0 < (biListToMvPoly (t :: L₂')).coeff (biMonomFinsupp t) := by
        rw [biListToMvPoly_cons, biCoeff_add, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        have := coeff_biListToMvPoly_nonneg L₂' (biMonomFinsupp t); omega
      rw [← h] at hpos; simp [biListToMvPoly] at hpos
  | cons s L₁ ih =>
    have hpos : 0 < (biListToMvPoly L₂).coeff (biMonomFinsupp s) := by
      rw [← h, biListToMvPoly_cons, biCoeff_add, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      have := coeff_biListToMvPoly_nonneg L₁ (biMonomFinsupp s); omega
    obtain ⟨t, htL₂, htm⟩ := exists_mem_of_coeff_biListToMvPoly_pos hpos
    obtain ⟨L₂a, L₂b, rfl⟩ := List.append_of_mem htL₂
    have hPerm : s.Perm t := by
      rw [List.perm_iff_count]; intro x
      have hx := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℕ ↦ f x) htm.symm
      rwa [biMonomFinsupp_apply, biMonomFinsupp_apply] at hx
    have hRest : biListToMvPoly L₁ = biListToMvPoly (L₂a ++ L₂b) := by
      have hL := biListToMvPoly_cons s L₁
      have hR : biListToMvPoly (L₂a ++ t :: L₂b) =
          MvPolynomial.monomial (biMonomFinsupp s) 1 + biListToMvPoly (L₂a ++ L₂b) := by
        simp only [biListToMvPoly, List.map_append, List.sum_append] at *
        rw [List.map_cons, List.sum_cons, biProd_X_eq_monomial, htm]; abel
      rw [hL, hR] at h; exact add_left_cancel h
    have hIH := ih hRest
    have hAB :=
      (grassmannEquiv_biMonom_of_perm (a := a) (M := M) (b := b) (N := N) hPerm).blockSum hIH
    have hRearr : GrassmannEquiv
        (fun p : finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N ↦
          blockSum (biMonomGrassmann t p) (biPolyGrassmann (L₂a ++ L₂b) p))
        (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (L₂a ++ t :: L₂b)) :=
      ((GrassmannEquiv.refl _).blockSum (grassmannEquiv_biPoly_append L₂a L₂b).symm).trans
        ((grassmannEquiv_blockSum_assoc _ _ _).symm.trans
          (((grassmannEquiv_blockSum_comm _ _).blockSum (GrassmannEquiv.refl _)).trans
            ((grassmannEquiv_blockSum_assoc _ _ _).trans
              (grassmannEquiv_biPoly_append L₂a (t :: L₂b)))))
    exact hAB.trans hRearr

private def splitPiece (k m : ℕ) (tail : List (List (ℕ ⊕ ℕ))) : List (List (ℕ ⊕ ℕ)) :=
  if m = 0 then
    if k - m = 0 then tail else tail.map fun s ↦ Sum.inr (k - m) :: s
  else if k - m = 0 then
    tail.map fun s ↦ Sum.inl m :: s
  else
    tail.map fun s ↦ Sum.inl m :: Sum.inr (k - m) :: s

private def splitFactor (k : ℕ) (tail : List (List (ℕ ⊕ ℕ))) : ℕ → List (List (ℕ ⊕ ℕ))
  | 0 => []
  | m + 1 => splitPiece k m tail ++ splitFactor k tail m

private def splitMonom : List ℕ → List (List (ℕ ⊕ ℕ))
  | [] => [[]]
  | 0 :: ks => splitMonom ks
  | (k + 1) :: ks => splitFactor (k + 1) (splitMonom ks) (k + 2)

private def splitList (L : List (List ℕ)) : List (List (ℕ ⊕ ℕ)) :=
  L.flatMap splitMonom

private lemma grassmannEquiv_biPoly_splitPiece {a M b N : ℕ} (k m : ℕ)
    (tail : List (List (ℕ ⊕ ℕ))) :
    GrassmannEquiv (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (splitPiece k m tail))
      (fun p ↦ tensorGrassmann (tensorGrassmann (extPowerGrassmann m p.1)
        (extPowerGrassmann (k - m) p.2)) (biPolyGrassmann tail p)) := by
  let P := finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N
  let p1 : P → finiteGrassmannian ℂ a M := Prod.fst
  let p2 : P → finiteGrassmannian ℂ b N := Prod.snd
  let T : P → finiteGrassmannian ℂ (biPolyRank a b tail) (biPolyAmb M N tail) :=
    biPolyGrassmann tail
  unfold splitPiece
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hk0 : k - 0 = 0
    · rw [ite_eq_left rfl, ite_eq_left hk0]
      let f2 : P → finiteGrassmannian ℂ (b.choose (k - 0)) (N.choose (k - 0)) :=
        fun p ↦ extPowerGrassmann (k - 0) p.2
      have hStep : GrassmannEquiv T (fun p : P ↦ tensorGrassmann (f2 p) (T p)) := by
        dsimp only [f2]; rw [hk0]; exact grassmannEquiv_tensor_extZero_left p2 T
      exact hStep.trans
        ((grassmannEquiv_tensor_extZero_left p1 (fun p : P ↦ tensorGrassmann (f2 p) (T p))).trans
          (grassmannEquiv_tensor_assoc (fun p : P ↦ extPowerGrassmann 0 p.1) f2 T).symm)
    · rw [ite_eq_left rfl, ite_eq_right hk0]
      let f2 : P → finiteGrassmannian ℂ (b.choose (k - 0)) (N.choose (k - 0)) :=
        fun p ↦ extPowerGrassmann (k - 0) p.2
      exact (grassmannEquiv_biPoly_map_cons_inr (k - 0) tail).trans
        ((grassmannEquiv_tensor_extZero_left p1 (fun p : P ↦ tensorGrassmann (f2 p) (T p))).trans
          (grassmannEquiv_tensor_assoc (fun p : P ↦ extPowerGrassmann 0 p.1) f2 T).symm)
  · rw [ite_eq_right hm0]
    let f1 : P → finiteGrassmannian ℂ (a.choose m) (M.choose m) :=
      fun p ↦ extPowerGrassmann m p.1
    let f2 : P → finiteGrassmannian ℂ (b.choose (k - m)) (N.choose (k - m)) :=
      fun p ↦ extPowerGrassmann (k - m) p.2
    by_cases hkm : k - m = 0
    · rw [ite_eq_left hkm]
      have hStep : GrassmannEquiv (fun p : P ↦ tensorGrassmann (f1 p) (T p))
          (fun p : P ↦ tensorGrassmann (f1 p) (tensorGrassmann (f2 p) (T p))) := by
        dsimp only [f2]; rw [hkm]
        exact (GrassmannEquiv.refl f1).tensor (grassmannEquiv_tensor_extZero_left p2 T)
      exact (grassmannEquiv_biPoly_map_cons_inl m tail).trans
        (hStep.trans (grassmannEquiv_tensor_assoc f1 f2 T).symm)
    · rw [ite_eq_right hkm]
      have hMap : (tail.map fun s ↦ Sum.inl m :: Sum.inr (k - m) :: s) =
          (tail.map fun s ↦ Sum.inr (k - m) :: s).map fun s ↦ Sum.inl m :: s := by
        simp [List.map_map]
      rw [hMap]
      exact (grassmannEquiv_biPoly_map_cons_inl m _).trans
        (((GrassmannEquiv.refl f1).tensor
          (grassmannEquiv_biPoly_map_cons_inr (k - m) tail)).trans
          (grassmannEquiv_tensor_assoc f1 f2 T).symm)

private lemma grassmannEquiv_biPoly_splitFactor {a M b N : ℕ} (k : ℕ)
    (tail : List (List (ℕ ⊕ ℕ))) (m : ℕ) :
    GrassmannEquiv (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (splitFactor k tail m))
      (fun p ↦ tensorGrassmann (extSplitGrassmann k m p.1 p.2) (biPolyGrassmann tail p)) := by
  let P := finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N
  induction m with
  | zero =>
    have h0 : extSplitAmb M N k 0 * biPolyAmb M N tail = 0 := zero_mul _
    have _ : IsEmpty (Fin (biPolyAmb M N (splitFactor k tail 0))) := by
      change IsEmpty (Fin 0); infer_instance
    have _ : IsEmpty (Fin (extSplitAmb M N k 0 * biPolyAmb M N tail)) := by rw [h0]; infer_instance
    refine ⟨Equiv.equivOfIsEmpty _ _, fun _ ↦ Submodule.ext fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ isEmptyElim i
    subst hv
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  | succ m ih =>
    let f1 : P → _ := fun p ↦
      tensorGrassmann (extPowerGrassmann m p.1) (extPowerGrassmann (k - m) p.2)
    let f2 : P → _ := fun p ↦ extSplitGrassmann k m p.1 p.2
    let T : P → _ := biPolyGrassmann tail
    exact (grassmannEquiv_biPoly_append _ _).symm.trans
      (((grassmannEquiv_biPoly_splitPiece k m tail).blockSum ih).trans
        (grassmannEquiv_tensor_blockSum_left f1 f2 T))

private lemma grassmannEmbed_biPoly_splitMonom (a M b N : ℕ) (s : List ℕ) :
    GrassmannEmbed (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (splitMonom s))
      (fun p ↦ extMonomGrassmann s (blockSum p.1 p.2)) := by
  induction s with
  | nil =>
    exact (grassmannEquiv_blockSum_zero_right
      (fun _ : finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N ↦
        (⟨⊤, by simp⟩ : finiteGrassmannian ℂ 1 1))
      (fun _ ↦ ⟨⊥, by simp⟩)).symm.toEmbed
  | cons k ks ih =>
    match k with
    | 0 =>
      exact ih.trans (grassmannEquiv_tensor_extZero_left
        (fun p : finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N ↦ blockSum p.1 p.2)
        (fun p ↦ extMonomGrassmann ks (blockSum p.1 p.2))).toEmbed
    | k + 1 =>
      exact (grassmannEquiv_biPoly_splitFactor (k + 1) (splitMonom ks) (k + 2)).toEmbed.trans
        (GrassmannEmbed.tensor (grassmannEmbed_extPower_blockSum a M b N (k + 1)) ih)

private lemma grassmannEmbed_biPoly_splitList (a M b N : ℕ) (L : List (List ℕ)) :
    GrassmannEmbed (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (splitList L))
      (fun p ↦ polyBundleGrassmann L (blockSum p.1 p.2)) := by
  induction L with
  | nil => exact GrassmannEmbed.refl _
  | cons s L ih =>
    change GrassmannEmbed (biPolyGrassmann (splitMonom s ++ splitList L))
      (fun p ↦ blockSum (extMonomGrassmann s (blockSum p.1 p.2))
        (polyBundleGrassmann L (blockSum p.1 p.2)))
    exact (grassmannEquiv_biPoly_append _ _).symm.toEmbed.trans
      (GrassmannEmbed.blockSum (grassmannEmbed_biPoly_splitMonom a M b N s) ih)

end BivariateBundles

/-! ### 2. Bivariate Newton-Polynomial Additivity and Adams Block-Sum Congruence -/

section BivariateNewtonAdd

/-- Algebra homomorphism `MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (ℕ ⊕ ℕ) ℤ` realizing the Whitney
sum formula `e_k ↦ ∑_{i=0}^k e_i^(1) e_{k-i}^(2)` (`\label{def:sct-bns-sumhom}`). -/
def sumAlgHom : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  MvPolynomial.aeval fun k ↦
    match k with
    | 0 => 1
    | k + 1 => ∑ i ∈ Finset.range (k + 2),
        (if i = 0 then (1 : MvPolynomial (ℕ ⊕ ℕ) ℤ) else MvPolynomial.X (Sum.inl i)) *
        (if k + 1 - i = 0 then (1 : MvPolynomial (ℕ ⊕ ℕ) ℤ)
          else MvPolynomial.X (Sum.inr (k + 1 - i)))

private lemma biListToMvPoly_append (L₁ L₂ : List (List (ℕ ⊕ ℕ))) :
    biListToMvPoly (L₁ ++ L₂) = biListToMvPoly L₁ + biListToMvPoly L₂ := by
  simp [biListToMvPoly]

private lemma biListToMvPoly_map_cons (x : ℕ ⊕ ℕ) (L : List (List (ℕ ⊕ ℕ))) :
    biListToMvPoly (L.map fun s ↦ x :: s) = MvPolynomial.X x * biListToMvPoly L := by
  induction L with
  | nil => simp [biListToMvPoly]
  | cons s L ih =>
    simp only [List.map_cons, biListToMvPoly, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih, mul_add]

private lemma biListToMvPoly_splitFactor (k : ℕ) (tail : List (List (ℕ ⊕ ℕ))) (m : ℕ) :
    biListToMvPoly (splitFactor k tail m) =
      (∑ i ∈ Finset.range m,
        (if i = 0 then (1 : MvPolynomial (ℕ ⊕ ℕ) ℤ) else MvPolynomial.X (Sum.inl i)) *
        (if k - i = 0 then (1 : MvPolynomial (ℕ ⊕ ℕ) ℤ) else MvPolynomial.X (Sum.inr (k - i)))) *
      biListToMvPoly tail := by
  induction m with
  | zero => simp [splitFactor, biListToMvPoly]
  | succ m ih =>
    rw [splitFactor, biListToMvPoly_append, ih, Finset.sum_range_succ, add_mul, add_comm]
    congr 1; unfold splitPiece
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte, Nat.sub_zero, one_mul]
      by_cases hk : k = 0 <;> simp [hk, biListToMvPoly_map_cons]
    · simp only [hm, ↓reduceIte]
      by_cases hkm : k - m = 0
      · simp [hkm, biListToMvPoly_map_cons]
      · have hMap : (tail.map fun s ↦ Sum.inl m :: Sum.inr (k - m) :: s) =
            (tail.map fun s ↦ Sum.inr (k - m) :: s).map fun s ↦ Sum.inl m :: s := by
          simp [List.map_map]
        simp only [hkm, ↓reduceIte]
        rw [hMap, biListToMvPoly_map_cons, biListToMvPoly_map_cons, mul_assoc]

private lemma biListToMvPoly_splitList (L : List (List ℕ)) :
    biListToMvPoly (splitList L) = sumAlgHom (listToMvPoly L) := by
  have hMon : ∀ s : List ℕ,
      biListToMvPoly (splitMonom s) =
        sumAlgHom (s.map fun k ↦ (MvPolynomial.X k : MvPolynomial ℕ ℤ)).prod := by
    intro s; induction s with
    | nil => simp [splitMonom, biListToMvPoly]
    | cons k ks ih =>
      match k with
      | 0 => simp [splitMonom, sumAlgHom, ih]
      | k + 1 =>
        simp only [splitMonom, biListToMvPoly_splitFactor, ih, List.map_cons, List.prod_cons,
          map_mul, sumAlgHom, MvPolynomial.aeval_X]
  induction L with
  | nil => simp [splitList, biListToMvPoly]
  | cons s L ih =>
    change biListToMvPoly (splitMonom s ++ splitList L) = _
    rw [biListToMvPoly_append, hMon, ih]
    simp only [listToMvPoly_cons_eq, map_add]

private lemma sumAlgHom_support_bounds {q : ℕ} {p : MvPolynomial ℕ ℤ}
    (hp : ∀ μ ∈ p.support, ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q) :
    ∀ μ ∈ (sumAlgHom p).support, ∀ x : ℕ ⊕ ℕ, μ x ≠ 0 →
      match x with
      | Sum.inl k => 1 ≤ k ∧ k ≤ q
      | Sum.inr k => 1 ≤ k ∧ k ≤ q := by
  have hX (c : ℕ) (hc1 : 1 ≤ c) (hcq : c ≤ q) :
      ∀ ν ∈ (sumAlgHom (MvPolynomial.X c)).support, ∀ x, ν x ≠ 0 →
        match x with | Sum.inl k => 1 ≤ k ∧ k ≤ q | Sum.inr k => 1 ≤ k ∧ k ≤ q := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    intro ν hν x hx
    simp only [sumAlgHom, MvPolynomial.aeval_X] at hν
    obtain ⟨i, hi, hνi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
    have hiLe : i ≤ c' + 1 := by have := Finset.mem_range.mp hi; omega
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hνi)
    by_cases hux : u x = 0
    · have hvx : v x ≠ 0 := fun h0 ↦ hx (by simp [hux, h0])
      by_cases hc0 : c' + 1 - i = 0
      · simp only [hc0, ↓reduceIte, MvPolynomial.support_one, Finset.mem_singleton] at hv
        subst hv; simp at hvx
      · simp only [hc0, ↓reduceIte, MvPolynomial.support_X, Finset.mem_singleton] at hv
        subst hv
        by_cases hxe : x = Sum.inr (c' + 1 - i)
        · subst hxe; omega
        · exact absurd (Finsupp.single_eq_of_ne hxe) hvx
    · by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte, MvPolynomial.support_one, Finset.mem_singleton] at hu
        subst hu; simp at hux
      · simp only [hi0, ↓reduceIte, MvPolynomial.support_X, Finset.mem_singleton] at hu
        subst hu
        by_cases hxe : x = Sum.inl i
        · subst hxe; omega
        · exact absurd (Finsupp.single_eq_of_ne hxe) hux
  have hMon (μ : ℕ →₀ ℕ) (hμ : ∀ k, μ k ≠ 0 → 1 ≤ k ∧ k ≤ q) :
      ∀ ν ∈ (sumAlgHom (MvPolynomial.monomial μ 1)).support, ∀ x, ν x ≠ 0 →
        match x with | Sum.inl k => 1 ≤ k ∧ k ≤ q | Sum.inr k => 1 ≤ k ∧ k ≤ q := by
    induction μ using Finsupp.induction with
    | zero =>
      intro ν hν x hx
      simp only [MvPolynomial.monomial_zero', map_one, MvPolynomial.support_one,
        Finset.mem_singleton] at hν
      subst hν; simp at hx
    | single_add a b f ha hb ih =>
      have haB : 1 ≤ a ∧ a ≤ q := hμ a (by simp [Finsupp.add_apply, hb])
      have hfB : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ q := fun k hk ↦
        hμ k (by
          by_cases hka : k = a
          · subst hka; simp [Finsupp.add_apply, hb]
          · simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hka, hk])
      have hPow : ∀ n : ℕ, ∀ ν ∈ ((sumAlgHom (MvPolynomial.X a)) ^ n).support, ∀ x, ν x ≠ 0 →
          match x with | Sum.inl k => 1 ≤ k ∧ k ≤ q | Sum.inr k => 1 ≤ k ∧ k ≤ q := fun n ↦ by
        induction n with
        | zero =>
          intro ν hν x hx
          rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hν
          subst hν; simp at hx
        | succ n ihn =>
          intro ν hν x hx
          rw [pow_succ] at hν
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
          by_cases hux : u x = 0
          · exact hX a haB.1 haB.2 v hv x (fun hvx ↦ hx (by simp [hux, hvx]))
          · exact ihn u hu x hux
      intro ν hν x hx
      have hEq : MvPolynomial.monomial (Finsupp.single a b + f) (1 : ℤ) =
          (MvPolynomial.X a) ^ b * MvPolynomial.monomial f 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hEq, map_mul, map_pow] at hν
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
      by_cases hux : u x = 0
      · exact ih hfB v hv x (fun hvx ↦ hx (by simp [hux, hvx]))
      · exact hPow b u hu x hux
  intro ν hν x hx
  rw [MvPolynomial.as_sum p, map_sum] at hν
  obtain ⟨μ, hμ, hνμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  have hsm : sumAlgHom (MvPolynomial.monomial μ (p.coeff μ)) =
      MvPolynomial.C (p.coeff μ) * sumAlgHom (MvPolynomial.monomial μ 1) := by
    conv_lhs => rw [← mul_one (p.coeff μ), ← MvPolynomial.C_mul_monomial]
    rw [map_mul, sumAlgHom, MvPolynomial.aeval_C]
    rfl
  rw [hsm] at hνμ
  have hν' : ν ∈ (sumAlgHom (MvPolynomial.monomial μ 1)).support :=
    MvPolynomial.mem_support_iff.mpr fun h0 ↦
      MvPolynomial.mem_support_iff.mp hνμ (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact hMon μ (hp μ hμ) ν hν' x hx

/-- **Bivariate Newton-Polynomial Additivity**: for all `q ≥ 1`,
`sumAlgHom (newtonPoly q) = rename inl (newtonPoly q) + rename inr (newtonPoly q)`
(`\label{thm:sct-bns-newton-add}`). -/
theorem sumAlgHom_newtonPoly {q : ℕ} (hq : 1 ≤ q) :
    sumAlgHom (newtonPoly q) =
      MvPolynomial.rename Sum.inl (newtonPoly q) + MvPolynomial.rename Sum.inr (newtonPoly q) := by
  let ev : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] MvPolynomial (Fin q ⊕ Fin q) ℤ :=
    MvPolynomial.aeval fun x ↦ match x with
      | Sum.inl k => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin q) ℤ k)
      | Sum.inr k => MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin q) ℤ k)
  have hWhitney (k : ℕ) :
      ev (sumAlgHom (MvPolynomial.X k)) = MvPolynomial.esymm (Fin q ⊕ Fin q) ℤ k := by
    cases k with
    | zero => simp [ev, sumAlgHom]
    | succ k =>
      simp only [sumAlgHom, MvPolynomial.aeval_X, map_sum, map_mul]
      have hterm (i : ℕ) :
          ev (if i = 0 then 1 else MvPolynomial.X (Sum.inl i)) *
            ev (if k + 1 - i = 0 then 1 else MvPolynomial.X (Sum.inr (k + 1 - i))) =
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin q) ℤ i) *
            MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin q) ℤ (k + 1 - i)) := by
        by_cases hi : i = 0 <;> by_cases hki : k + 1 - i = 0 <;> simp [ev, hi, hki]
      simp_rw [hterm]
      rw [MvPolynomial.esymm]
      have hExpand (i : ℕ) :
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin q) ℤ i) *
            MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin q) ℤ (k + 1 - i)) =
          ∑ p ∈ Finset.powersetCard i (Finset.univ : Finset (Fin q)) ×ˢ
              Finset.powersetCard (k + 1 - i) (Finset.univ : Finset (Fin q)),
            ∏ x ∈ p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩,
              (MvPolynomial.X x : MvPolynomial (Fin q ⊕ Fin q) ℤ) := by
        rw [MvPolynomial.esymm, MvPolynomial.esymm, map_sum, map_sum, Finset.sum_mul_sum,
          ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hDisj : Disjoint (p.1.map ⟨Sum.inl, Sum.inl_injective⟩)
            (p.2.map ⟨Sum.inr, Sum.inr_injective⟩) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
            cases h
        rw [Finset.prod_union hDisj, Finset.prod_map, Finset.prod_map, map_prod, map_prod]
        simp
      simp_rw [hExpand]
      have hSig := (Finset.sum_sigma' (Finset.range (k + 2))
        (fun i ↦ Finset.powersetCard i (Finset.univ : Finset (Fin q)) ×ˢ
          Finset.powersetCard (k + 1 - i) (Finset.univ : Finset (Fin q)))
        (fun _ p ↦ ∏ x ∈ p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          p.2.map ⟨Sum.inr, Sum.inr_injective⟩,
            (MvPolynomial.X x : MvPolynomial (Fin q ⊕ Fin q) ℤ))).symm
      rw [← hSig]
      refine Finset.sum_nbij'
        (fun p ↦ p.2.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.2.map ⟨Sum.inr, Sum.inr_injective⟩)
        (fun s ↦
          let sL := s.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl_injective h)
          let sR := s.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr_injective h)
          ⟨sL.card, (sL, sR)⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨i, s₁, s₂⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
          Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
        have hDisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
            (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
            cases h
        rw [Finset.card_union_of_disjoint hDisj, Finset.card_map, Finset.card_map, hp.2.1, hp.2.2]
        omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        set sL := s.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl_injective h)
        set sR := s.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr_injective h)
        have hun : sL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            sR.map ⟨Sum.inr, Sum.inr_injective⟩ = s := by
          ext x; cases x with | inl a => simp [sL, sR] | inr b => simp [sL, sR]
        have hDisj : Disjoint (sL.map ⟨Sum.inl, Sum.inl_injective⟩)
            (sR.map ⟨Sum.inr, Sum.inr_injective⟩) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
            cases h
        have hsum : sL.card + sR.card = k + 1 := by
          have h := congrArg Finset.card hun
          rw [Finset.card_union_of_disjoint hDisj, Finset.card_map, Finset.card_map, hs.2] at h
          exact h
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by omega, by omega⟩
      · rintro ⟨i, s₁, s₂⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
          Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        have hpreL : (s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            s₂.map ⟨Sum.inr, Sum.inr_injective⟩).preimage
            Sum.inl (fun _ _ _ _ h ↦ Sum.inl_injective h) = s₁ := by ext a; simp
        have hpreR : (s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            s₂.map ⟨Sum.inr, Sum.inr_injective⟩).preimage
            Sum.inr (fun _ _ _ _ h ↦ Sum.inr_injective h) = s₂ := by ext b; simp
        simp only [hpreL, hpreR]
        refine Sigma.ext hp.2.1 (heq_of_eq rfl)
      · intro s _; ext x; cases x with | inl a => simp | inr b => simp
      · intro _ _; rfl
  have hComp : ev.comp sumAlgHom =
      MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Fin q ⊕ Fin q) ℤ k) := by
    apply MvPolynomial.algHom_ext; intro k
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using hWhitney k
  have hEvEq : ev (sumAlgHom (newtonPoly q)) =
      ev (MvPolynomial.rename Sum.inl (newtonPoly q) +
        MvPolynomial.rename Sum.inr (newtonPoly q)) := by
    have hL := AlgHom.congr_fun hComp (newtonPoly q)
    simp only [AlgHom.comp_apply, aeval_esymm_newtonPoly (by omega : 0 < q)] at hL
    have hInl : ev.comp (MvPolynomial.rename Sum.inl) =
        (MvPolynomial.rename Sum.inl).comp
          (MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Fin q) ℤ k)) := by
      apply MvPolynomial.algHom_ext; intro k; simp [ev]
    have hInr : ev.comp (MvPolynomial.rename Sum.inr) =
        (MvPolynomial.rename Sum.inr).comp
          (MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm (Fin q) ℤ k)) := by
      apply MvPolynomial.algHom_ext; intro k; simp [ev]
    have hR1 := AlgHom.congr_fun hInl (newtonPoly q)
    have hR2 := AlgHom.congr_fun hInr (newtonPoly q)
    simp only [AlgHom.comp_apply] at hR1 hR2
    rw [hL, map_add, hR1, hR2,
      aeval_esymm_newtonPoly (by omega : 0 < q),
      MvPolynomial.psum, MvPolynomial.psum, map_sum, map_sum, Fintype.sum_sum_type]
    simp
  let inc : MvPolynomial (Fin q ⊕ Fin q) ℤ →ₐ[ℤ] MvPolynomial (ℕ ⊕ ℕ) ℤ :=
    MvPolynomial.aeval fun x ↦ match x with
      | Sum.inl i => MvPolynomial.X (Sum.inl (i.1 + 1))
      | Sum.inr i => MvPolynomial.X (Sum.inr (i.1 + 1))
  have hLift (p : MvPolynomial (ℕ ⊕ ℕ) ℤ)
      (hp : ∀ μ ∈ p.support, ∀ x, μ x ≠ 0 →
        match x with | Sum.inl k => 1 ≤ k ∧ k ≤ q | Sum.inr k => 1 ≤ k ∧ k ≤ q) :
      ∃ P : MvPolynomial (Fin q ⊕ Fin q) ℤ, inc P = p := by
    refine ⟨∑ μ ∈ p.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun x : Fin q ⊕ Fin q ↦ match x with
          | Sum.inl i => μ (Sum.inl (i.1 + 1))
          | Sum.inr i => μ (Sum.inr (i.1 + 1))) (p.coeff μ), ?_⟩
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod, MvPolynomial.monomial_eq]
    congr 1; rw [Finsupp.prod]
    let fVar : (Fin q ⊕ Fin q) ↪ (ℕ ⊕ ℕ) :=
      ⟨fun x ↦ match x with | Sum.inl i => Sum.inl (i.1 + 1) | Sum.inr i => Sum.inr (i.1 + 1), by
        rintro (i₁ | i₁) (i₂ | i₂) h <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · exact congrArg Sum.inr (Fin.ext (by omega))⟩
    have h1 : ∏ x ∈ (Finsupp.equivFunOnFinite.symm fun x : Fin q ⊕ Fin q ↦ μ (fVar x)).support,
          (MvPolynomial.X (fVar x) : MvPolynomial (ℕ ⊕ ℕ) ℤ) ^ μ (fVar x) =
        ∏ x : Fin q ⊕ Fin q, (MvPolynomial.X (fVar x) : MvPolynomial (ℕ ⊕ ℕ) ℤ) ^ μ (fVar x) :=
      Finset.prod_subset (Finset.subset_univ _) fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff] at hx
        change μ (fVar x) = 0 at hx; rw [hx, pow_zero]
    have hval (x : Fin q ⊕ Fin q) :
        (Finsupp.equivFunOnFinite.symm fun y : Fin q ⊕ Fin q ↦ match y with
          | Sum.inl i => μ (Sum.inl (i.1 + 1))
          | Sum.inr i => μ (Sum.inr (i.1 + 1))) x = μ (fVar x) := by cases x <;> rfl
    have hAE (x : Fin q ⊕ Fin q) : (match x with
        | Sum.inl i => (MvPolynomial.X (Sum.inl (i.1 + 1)) : MvPolynomial (ℕ ⊕ ℕ) ℤ)
        | Sum.inr i => MvPolynomial.X (Sum.inr (i.1 + 1))) = MvPolynomial.X (fVar x) := by
      cases x <;> rfl
    simp_rw [hval, hAE]
    have hsub : μ.support ⊆ Finset.univ.map fVar := by
      intro y hy
      have hb := hp μ hμ y (Finsupp.mem_support_iff.mp hy)
      cases y with
      | inl k =>
        exact Finset.mem_map.mpr ⟨Sum.inl ⟨k - 1, by omega⟩, Finset.mem_univ _,
          show Sum.inl (k - 1 + 1) = Sum.inl k from congrArg Sum.inl (by omega)⟩
      | inr k =>
        exact Finset.mem_map.mpr ⟨Sum.inr ⟨k - 1, by omega⟩, Finset.mem_univ _,
          show Sum.inr (k - 1 + 1) = Sum.inr k from congrArg Sum.inr (by omega)⟩
    have h2 : ∏ y ∈ μ.support, (MvPolynomial.X y : MvPolynomial (ℕ ⊕ ℕ) ℤ) ^ μ y =
        ∏ y ∈ Finset.univ.map fVar, (MvPolynomial.X y : MvPolynomial (ℕ ⊕ ℕ) ℤ) ^ μ y :=
      Finset.prod_subset hsub fun y _ hy ↦ by rw [Finsupp.notMem_support_iff.mp hy, pow_zero]
    have hEqF : (fun x : Fin q ⊕ Fin q ↦ match x with
          | Sum.inl i => μ (Sum.inl (i.1 + 1))
          | Sum.inr i => μ (Sum.inr (i.1 + 1))) = (fun x ↦ μ (fVar x)) :=
      funext fun x ↦ by cases x <;> rfl
    rw [h2, Finset.prod_map, hEqF]
    exact h1
  have hB1 := sumAlgHom_support_bounds (q := q) (p := newtonPoly q)
    (fun μ hμ k hk ↦ newtonPoly_support_bounds hμ hk)
  have hB2 : ∀ μ ∈ (MvPolynomial.rename Sum.inl (newtonPoly q) +
      MvPolynomial.rename Sum.inr (newtonPoly q)).support, ∀ x, μ x ≠ 0 →
      match x with | Sum.inl k => 1 ≤ k ∧ k ≤ q | Sum.inr k => 1 ≤ k ∧ k ≤ q := by
    intro μ hμ x hx
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h1
    · rw [MvPolynomial.support_rename_of_injective Sum.inl_injective] at h1
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp h1
      cases x with
      | inl k =>
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hx
        exact newtonPoly_support_bounds hν hx
      | inr k =>
        exfalso; apply hx
        exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
    · rw [MvPolynomial.support_rename_of_injective Sum.inr_injective] at h1
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp h1
      cases x with
      | inl k =>
        exfalso; apply hx
        exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
      | inr k =>
        rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hx
        exact newtonPoly_support_bounds hν hx
  obtain ⟨P₁, hP₁⟩ := hLift _ hB1
  obtain ⟨P₂, hP₂⟩ := hLift _ hB2
  rw [← hP₁, ← hP₂] at hEvEq ⊢
  let S := MvPolynomial.sumRingEquiv ℤ (Fin q) (Fin q)
  let eZ : MvPolynomial (Fin q) ℤ →+* MvPolynomial (Fin q) ℤ :=
    ((Subalgebra.val _).comp
      (MvPolynomial.esymmAlgEquiv (Fin q) ℤ (Fintype.card_fin q)).toAlgHom).toRingHom
  let eR : MvPolynomial (Fin q) (MvPolynomial (Fin q) ℤ) →+*
      MvPolynomial (Fin q) (MvPolynomial (Fin q) ℤ) :=
    ((Subalgebra.val _).comp (MvPolynomial.esymmAlgEquiv (Fin q) (MvPolynomial (Fin q) ℤ)
      (Fintype.card_fin q)).toAlgHom).toRingHom
  have hInjZ : Function.Injective eZ :=
    Subtype.val_injective.comp (MvPolynomial.esymmAlgEquiv (Fin q) ℤ (Fintype.card_fin q)).injective
  have hInjR : Function.Injective eR :=
    Subtype.val_injective.comp (MvPolynomial.esymmAlgEquiv (Fin q) (MvPolynomial (Fin q) ℤ)
      (Fintype.card_fin q)).injective
  have hFactor : S.toRingHom.comp (ev.comp inc).toRingHom =
      (eR.comp (MvPolynomial.map eZ)).comp S.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [S, eR, eZ, ev, inc]
    · rintro (i | i)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, AlgHom.comp_apply, inc, ev, MvPolynomial.aeval_X, S,
          MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X, eR, Subalgebra.coe_val,
          AlgEquiv.coe_toAlgHom, MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom]
        change MvPolynomial.sumRingEquiv ℤ (Fin q) (Fin q)
            (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin q) ℤ (i.1 + 1))) =
          MvPolynomial.esymm (Fin q) (MvPolynomial (Fin q) ℤ) (i.1 + 1)
        rw [MvPolynomial.esymm, MvPolynomial.esymm, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [map_prod, map_prod]; refine Finset.prod_congr rfl fun j _ ↦ by simp
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, AlgHom.comp_apply, inc, ev, MvPolynomial.aeval_X, S,
          MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C, eR, eZ, Subalgebra.coe_val,
          AlgEquiv.coe_toAlgHom, MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom,
          MvPolynomial.aeval_C]
        change MvPolynomial.sumRingEquiv ℤ (Fin q) (Fin q)
            (MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin q) ℤ (i.1 + 1))) =
          MvPolynomial.C (MvPolynomial.esymm (Fin q) ℤ (i.1 + 1))
        rw [MvPolynomial.esymm, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [map_prod, map_prod, map_prod]; refine Finset.prod_congr rfl fun j _ ↦ by simp
  have hS_eq : (eR.comp (MvPolynomial.map eZ)) (S P₁) = (eR.comp (MvPolynomial.map eZ)) (S P₂) := by
    have h1 := RingHom.congr_fun hFactor P₁
    have h2 := RingHom.congr_fun hFactor P₂
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.comp_apply] at h1 h2
    change eR (MvPolynomial.map eZ (S P₁)) = eR (MvPolynomial.map eZ (S P₂))
    rw [← h1, ← h2, hEvEq]
  have hPeq : P₁ = P₂ :=
    S.injective ((MvPolynomial.map_injective eZ hInjZ) (hInjR hS_eq))
  rw [hPeq]

private lemma grassmannEquiv_biPoly_map_inl {a M b N : ℕ} (L : List (List ℕ)) :
    GrassmannEquiv
      (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (L.map fun s ↦ s.map Sum.inl))
      (fun p ↦ polyBundleGrassmann L p.1) := by
  have hMon (s : List ℕ) :
      GrassmannEquiv
        (biMonomGrassmann (a := a) (M := M) (b := b) (N := N) (s.map Sum.inl))
        (fun p ↦ extMonomGrassmann s p.1) := by
    induction s with
    | nil => exact GrassmannEquiv.refl _
    | cons k ks ih => exact (GrassmannEquiv.refl _).tensor ih
  induction L with
  | nil => exact GrassmannEquiv.refl _
  | cons s L ih => exact (hMon s).blockSum ih

private lemma grassmannEquiv_biPoly_map_inr {a M b N : ℕ} (L : List (List ℕ)) :
    GrassmannEquiv
      (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) (L.map fun s ↦ s.map Sum.inr))
      (fun p ↦ polyBundleGrassmann L p.2) := by
  have hMon (s : List ℕ) :
      GrassmannEquiv
        (biMonomGrassmann (a := a) (M := M) (b := b) (N := N) (s.map Sum.inr))
        (fun p ↦ extMonomGrassmann s p.2) := by
    induction s with
    | nil => exact GrassmannEquiv.refl _
    | cons k ks ih => exact (GrassmannEquiv.refl _).tensor ih
  induction L with
  | nil => exact GrassmannEquiv.refl _
  | cons s L ih => exact (hMon s).blockSum ih

private lemma biListToMvPoly_map_inl (L : List (List ℕ)) :
    biListToMvPoly (L.map fun s ↦ s.map Sum.inl) =
      MvPolynomial.rename Sum.inl (listToMvPoly L) := by
  induction L with
  | nil => simp [biListToMvPoly]
  | cons s L ih =>
    simp only [List.map_cons, biListToMvPoly, listToMvPoly_cons_eq, List.sum_cons, map_add] at ih ⊢
    rw [ih]; congr 1
    induction s with
    | nil => simp
    | cons k ks ihs =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul,
        MvPolynomial.rename_X, ihs]

private lemma biListToMvPoly_map_inr (L : List (List ℕ)) :
    biListToMvPoly (L.map fun s ↦ s.map Sum.inr) =
      MvPolynomial.rename Sum.inr (listToMvPoly L) := by
  induction L with
  | nil => simp [biListToMvPoly]
  | cons s L ih =>
    simp only [List.map_cons, biListToMvPoly, listToMvPoly_cons_eq, List.sum_cons, map_add] at ih ⊢
    rw [ih]; congr 1
    induction s with
    | nil => simp
    | cons k ks ihs =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul,
        MvPolynomial.rename_X, ihs]

/-- **Universal Grassmannian Adams Additivity**: for all `q ≥ 1` and continuous maps
`f : C(B, Gr_a(ℂ^M))`, `g : C(B, Gr_b(ℂ^N))`:
`P_q^+(f ⊕ g) ⊕ (P_q^-(f) ⊕ P_q^-(g))` and `(P_q^+(f) ⊕ P_q^+(g)) ⊕ P_q^-(f ⊕ g)` are
`GrassmannHomotopic` (`\label{thm:sct-bns-adams-add}`). -/
theorem grassmannHomotopic_adams_blockSum {B : Type*} [TopologicalSpace B] {a M b N : ℕ}
    (q : ℕ) (hq : 1 ≤ q)
    (f : C(B, finiteGrassmannian ℂ a M)) (g : C(B, finiteGrassmannian ℂ b N)) :
    let fg : C(B, finiteGrassmannian ℂ (a + b) (M + N)) :=
      ⟨fun x ↦ blockSum (f x) (g x),
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk g.continuous)⟩
    GrassmannHomotopic
      (⟨fun x ↦ blockSum (adamsPosGrassmann q (fg x))
          (blockSum (adamsNegGrassmann q (f x)) (adamsNegGrassmann q (g x))),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (((continuous_adamsPosGrassmann q _ _).comp fg.continuous).prodMk
            ((continuous_blockSum (𝕜 := ℂ)).comp
              (((continuous_adamsNegGrassmann q a M).comp f.continuous).prodMk
                ((continuous_adamsNegGrassmann q b N).comp g.continuous))))⟩ : C(B, _))
      (⟨fun x ↦ blockSum (blockSum (adamsPosGrassmann q (f x)) (adamsPosGrassmann q (g x)))
          (adamsNegGrassmann q (fg x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (((continuous_blockSum (𝕜 := ℂ)).comp
              (((continuous_adamsPosGrassmann q a M).comp f.continuous).prodMk
                ((continuous_adamsPosGrassmann q b N).comp g.continuous))).prodMk
            ((continuous_adamsNegGrassmann q _ _).comp fg.continuous))⟩ : C(B, _)) := by
  intro fg
  let L₁ : List (List (ℕ ⊕ ℕ)) :=
    splitList (adamsPosList q) ++
      ((adamsNegList q).map (fun s ↦ s.map Sum.inl) ++
        (adamsNegList q).map (fun s ↦ s.map Sum.inr))
  let L₂ : List (List (ℕ ⊕ ℕ)) :=
    ((adamsPosList q).map (fun s ↦ s.map Sum.inl) ++
      (adamsPosList q).map (fun s ↦ s.map Sum.inr)) ++
      splitList (adamsNegList q)
  have hPolyEq : biListToMvPoly L₁ = biListToMvPoly L₂ := by
    simp only [L₁, L₂, biListToMvPoly_append, biListToMvPoly_splitList,
      biListToMvPoly_map_inl, biListToMvPoly_map_inr]
    have hD := congrArg sumAlgHom (listToMvPoly_adamsPos_sub_adamsNeg q)
    rw [map_sub, sumAlgHom_newtonPoly hq, ← listToMvPoly_adamsPos_sub_adamsNeg q,
      map_sub, map_sub] at hD
    linear_combination hD
  let fgP : C(B, finiteGrassmannian ℂ a M × finiteGrassmannian ℂ b N) :=
    ⟨fun x ↦ (f x, g x), f.continuous.prodMk g.continuous⟩
  have hContBi : ∀ L : List (List (ℕ ⊕ ℕ)),
      Continuous (biPolyGrassmann (a := a) (M := M) (b := b) (N := N) L) := by
    have hM : ∀ s : List (ℕ ⊕ ℕ),
        Continuous (biMonomGrassmann (a := a) (M := M) (b := b) (N := N) s) := by
      intro s; induction s with
      | nil => exact continuous_const
      | cons x xs ih =>
        cases x with
        | inl k =>
          exact (continuous_tensorGrassmann _ _ _ _).comp
            (((continuous_extPowerGrassmann k a M).comp continuous_fst).prodMk ih)
        | inr k =>
          exact (continuous_tensorGrassmann _ _ _ _).comp
            (((continuous_extPowerGrassmann k b N).comp continuous_snd).prodMk ih)
    intro L; induction L with
    | nil => exact continuous_const
    | cons s L ih => exact (continuous_blockSum (𝕜 := ℂ)).comp ((hM s).prodMk ih)
  let M1 : C(B, finiteGrassmannian ℂ (biPolyRank a b L₁) (biPolyAmb M N L₁)) :=
    ⟨fun x ↦ biPolyGrassmann L₁ (fgP x), (hContBi L₁).comp fgP.continuous⟩
  let M2 : C(B, finiteGrassmannian ℂ (biPolyRank a b L₂) (biPolyAmb M N L₂)) :=
    ⟨fun x ↦ biPolyGrassmann L₂ (fgP x), (hContBi L₂).comp fgP.continuous⟩
  have hE1 : GrassmannEmbed M1
      (fun x ↦ blockSum (adamsPosGrassmann q (fg x))
        (blockSum (adamsNegGrassmann q (f x)) (adamsNegGrassmann q (g x)))) := by
    have h := ((grassmannEquiv_biPoly_append (a := a) (M := M) (b := b) (N := N)
        (splitList (adamsPosList q))
        ((adamsNegList q).map (fun s ↦ s.map Sum.inl) ++
          (adamsNegList q).map (fun s ↦ s.map Sum.inr))).symm.trans
      ((GrassmannEquiv.refl _).blockSum
        ((grassmannEquiv_biPoly_append _ _).symm.trans
          ((grassmannEquiv_biPoly_map_inl (adamsNegList q)).blockSum
            (grassmannEquiv_biPoly_map_inr (adamsNegList q)))))).toEmbed.trans
      (GrassmannEmbed.blockSum (grassmannEmbed_biPoly_splitList a M b N (adamsPosList q))
        (GrassmannEmbed.refl _))
    obtain ⟨ι, hι⟩ := h
    exact ⟨ι, fun x ↦ hι (fgP x)⟩
  have hE2 : GrassmannEmbed M2
      (fun x ↦ blockSum (blockSum (adamsPosGrassmann q (f x)) (adamsPosGrassmann q (g x)))
        (adamsNegGrassmann q (fg x))) := by
    have h := ((grassmannEquiv_biPoly_append (a := a) (M := M) (b := b) (N := N)
        ((adamsPosList q).map (fun s ↦ s.map Sum.inl) ++
          (adamsPosList q).map (fun s ↦ s.map Sum.inr))
        (splitList (adamsNegList q))).symm.trans
      (((grassmannEquiv_biPoly_append _ _).symm.trans
        ((grassmannEquiv_biPoly_map_inl (adamsPosList q)).blockSum
          (grassmannEquiv_biPoly_map_inr (adamsPosList q)))).blockSum
        (GrassmannEquiv.refl _))).toEmbed.trans
      (GrassmannEmbed.blockSum (GrassmannEmbed.refl _)
        (grassmannEmbed_biPoly_splitList a M b N (adamsNegList q)))
    obtain ⟨ι, hι⟩ := h
    exact ⟨ι, fun x ↦ hι (fgP x)⟩
  have h12 : GrassmannEquiv M1 M2 := by
    obtain ⟨e, he⟩ := grassmannEquiv_biPoly_of_biListToMvPoly_eq (a := a) (M := M) (b := b) (N := N)
      hPolyEq
    exact ⟨e, fun x ↦ he (fgP x)⟩
  exact (GrassmannHomotopic.of_embed hE1).symm.trans
    ((GrassmannHomotopic.of_equiv h12).trans (GrassmannHomotopic.of_embed hE2))

end BivariateNewtonAdd

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `BivariateNewtonSum`:
1. `sumAlgHom (newtonPoly 2) = rename inl (newtonPoly 2) + rename inr (newtonPoly 2)`;
2. `sumAlgHom (newtonPoly 3) = rename inl (newtonPoly 3) + rename inr (newtonPoly 3)`
(`\label{prop:sct-bns-ground}`). -/
theorem ground_and_sharpness_bivariateNewtonSum :
    sumAlgHom (newtonPoly 2) =
        MvPolynomial.rename Sum.inl (newtonPoly 2) + MvPolynomial.rename Sum.inr (newtonPoly 2) ∧
      sumAlgHom (newtonPoly 3) =
        MvPolynomial.rename Sum.inl (newtonPoly 3) + MvPolynomial.rename Sum.inr (newtonPoly 3) :=
  ⟨sumAlgHom_newtonPoly (by omega), sumAlgHom_newtonPoly (by omega)⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BivariateNewtonSum
