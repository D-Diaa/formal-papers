/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.CategoryTheory.Monoidal.Tor
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homotopic
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.Functoriality

import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.CategoryTheory.Abelian.LeftDerived
import TauCeti.CategoryTheory.Monoidal.Tor
import TauCeti.Topology.CWComplex.Abstract.Classical
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

/-!
# Whitehead Tower Power-Weight Induction for Homotopy-Commutative H-Spaces

Formalizes Whitehead tower power-weight induction (Arlettaz 1992, Milnor–Moore 1965) under
standard Lean axioms: tensor/`Tor`/UCT eigenweight products (`HasWeightRange`), Whitehead step
projections and power-map lifts (`whiteheadStepProj`, `powerMapCover`), equivariant spectral
sequence edge criteria (`EquivariantBaseEdgeSS`), direct power-weight annihilation on
`ker(H_{m+2}(nConnectedCoverProj (m + 1)))` and `ker(hurewiczIntLinearMap)`, prime-cut and
rational Milnor–Moore Hurewicz corollaries, ground witnesses, and weight-1 sharpness.
References: D. Arlettaz, K-Theory **6** (1992), 347–361, CMH **67** (1992), 137–149; J. W. Milnor
& J. C. Moore, Ann. of Math. **81** (1965), 211–264; J.-P. Serre, Ann. of Math. **54** (1951),
425–505, **58** (1953), 258–294; G. W. Whitehead, Springer 1978; A. Hatcher, CUP 2002, §§4.2–4.3.
-/

public noncomputable section
open AlgebraicTopology CategoryTheory Limits MonoidalCategory Polynomial TauCeti
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
open scoped BigOperators TensorProduct Topology Topology.Homotopy
namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
universe u v
/-! ### 1. Generalized Weight-Range Annihilation, Tensor Product, and `Tor` Weight Products -/

/-- The eigenweight annihilator polynomial `∏_{w ∈ [a, b]} (X - k^w) ∈ ℤ[X]`. -/
@[expose] def weightPoly (k : ℤ) (a b : ℕ) : Polynomial ℤ :=
  ∏ w ∈ Finset.Icc a b, (Polynomial.X - Polynomial.C (k ^ w))
/-- On `[2, n + 1]`, `weightPoly` coincides identically with `higherWeightPoly`. -/
theorem weightPoly_two_succ (k : ℤ) (n : ℕ) :
    weightPoly k 2 (n + 1) = higherWeightPoly k n := by rfl
/-- `ψ : End_ℤ(M)` has power-weight range `[a, b]` at `k` if `(weightPoly k a b)(ψ)^m = 0`. -/
@[expose]
def HasWeightRange {M : Type u} [AddCommGroup M] {_ : Module ℤ M} (ψ : Module.End ℤ M)
    (k : ℤ) (a b : ℕ) : Prop :=
  ∃ m : ℕ, ∀ x : M, ((Polynomial.aeval ψ (weightPoly k a b)) ^ m) x = 0
/-- Weight range `[2, n + 1]` is identical to `HasPowerWeightAnnihilation · k n`. -/
theorem hasWeightRange_two_succ_iff (M : Type u) [AddCommGroup M] [Module ℤ M]
    (ψ : Module.End ℤ M) (k : ℤ) (n : ℕ) :
    HasWeightRange ψ k 2 (n + 1) ↔ HasPowerWeightAnnihilation ψ k n := by rfl
/-- Restriction of an equivariant endomorphism `ψA` to `LinearMap.ker f`. -/
def restrictKer {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} (f : A →ₗ[ℤ] B)
    (hf : f.comp ψA = ψB.comp f) : Module.End ℤ (LinearMap.ker f) where
  toFun x := ⟨ψA x.1, by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hf, LinearMap.comp_apply,
      LinearMap.mem_ker.mp x.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (ψA.map_add _ _)
  map_smul' c x := Subtype.ext (map_zsmul ψA c x.1)
/-- Coercion of `restrictKer f hf x` agrees with `ψA x`. -/
@[simp] theorem restrictKer_coe {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B]
    [Module ℤ B] {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} (f : A →ₗ[ℤ] B)
    (hf : f.comp ψA = ψB.comp f) (x : LinearMap.ker f) :
    (restrictKer f hf x : A) = ψA x.1 := by rfl
private def kerValHom {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) : LinearMap.ker f →ₗ[ℤ] A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := by
    obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
    rfl

section WeightAlgebra
variable {M A B C : Type*} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
private theorem aeval_pow_eq_zero_of_dvd {_ : Module ℤ M} {ψ : Module.End ℤ M} {P Q : Polynomial ℤ}
    (hdvd : P ∣ Q) {m : ℕ} (hm : ∀ x : M, ((Polynomial.aeval ψ P) ^ m) x = 0) (x : M) :
    ((Polynomial.aeval ψ Q) ^ m) x = 0 := by
  obtain ⟨R, rfl⟩ := hdvd
  rw [← map_pow, mul_pow, mul_comm (P ^ m) (R ^ m), map_mul, mul_apply_eq_comp, map_pow, map_pow,
    hm x, map_zero]
/-- `HasWeightRange` is monotone in the weight interval `[a, b]`. -/
theorem HasWeightRange.mono {_ : Module ℤ M} {ψ : Module.End ℤ M} {k : ℤ} {a a' b b' : ℕ}
    (ha : a' ≤ a) (hb : b ≤ b') (h : HasWeightRange ψ k a b) : HasWeightRange ψ k a' b' :=
  let ⟨m, hm⟩ := h
  ⟨m, aeval_pow_eq_zero_of_dvd (Finset.prod_dvd_prod_of_subset (Finset.Icc a b) (Finset.Icc a' b')
    _ (Finset.Icc_subset_Icc ha hb)) hm⟩
/-- Any weight range `[a, b] ⊆ [2, n + 1]` implies `HasPowerWeightAnnihilation · k n`. -/
theorem HasWeightRange.to_hasPowerWeightAnnihilation [Module ℤ M] {ψ : Module.End ℤ M} {k : ℤ}
    {a b n : ℕ} (ha : 2 ≤ a) (hb : b ≤ n + 1) (h : HasWeightRange ψ k a b) :
    HasPowerWeightAnnihilation ψ k n :=
  (hasWeightRange_two_succ_iff M ψ k n).mp (h.mono ha hb)
/-- Every subsingleton module has any weight range. -/
theorem HasWeightRange.of_subsingleton {_ : Module ℤ M} [Subsingleton M] (ψ : Module.End ℤ M)
    (k : ℤ) (a b : ℕ) : HasWeightRange ψ k a b := ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
/-- Scalar multiplication by `k ^ w` has pure weight `[w, w]`. -/
theorem HasWeightRange.of_smul_pow {_ : Module ℤ M} (k : ℤ) {a b w : ℕ} (ha : a ≤ w) (hb : w ≤ b) :
    HasWeightRange ((k ^ w) • (LinearMap.id : Module.End ℤ M)) k a b := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  refine ⟨1, fun x ↦ ?_⟩
  rw [pow_one, aeval_zsmul_id, weightPoly, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_eq_zero (i := w) (Finset.mem_Icc.mpr ⟨ha, hb⟩) (sub_self _), zero_smul]
/-- Weight-range annihilation is closed under equivariant exact sequences `A → B → C`. -/
theorem HasWeightRange.of_exact {_ : Module ℤ A} {_ : Module ℤ B} {_ : Module ℤ C}
    {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} {ψC : Module.End ℤ C} {k : ℤ} {a b : ℕ}
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hex : Function.Exact f g)
    (hf : f.comp ψA = ψB.comp f) (hg : g.comp ψB = ψC.comp g)
    (hA : HasWeightRange ψA k a b) (hC : HasWeightRange ψC k a b) : HasWeightRange ψB k a b :=
  let ⟨mA, hmA⟩ := hA
  let ⟨mC, hmC⟩ := hC
  ⟨mA + mC, fun x ↦ by
    have hg' := LinearMap.congr_fun (comp_aeval_eq_aeval_comp g hg ((weightPoly k a b) ^ mC)) x
    simp only [map_pow, LinearMap.comp_apply] at hg'
    obtain ⟨y, hy⟩ := (hex _).mp (by rw [hg', hmC (g x)])
    have hf' := LinearMap.congr_fun (comp_aeval_eq_aeval_comp f hf ((weightPoly k a b) ^ mA)) y
    simp only [map_pow, LinearMap.comp_apply] at hf'
    rw [pow_add, mul_apply_eq_comp, ← hy, ← hf', hmA y, map_zero]⟩
private def linProdPoly (L : List ℤ) : Polynomial ℤ :=
  (L.map fun α ↦ Polynomial.X - Polynomial.C α).prod
private theorem aeval_linProdPoly_cons {_ : Module ℤ M} (C : Module.End ℤ M) (γ : ℤ) (L : List ℤ) :
    Polynomial.aeval C (linProdPoly (γ :: L)) =
      (C - (γ : Module.End ℤ M)) * Polynomial.aeval C (linProdPoly L) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  simp [linProdPoly]
private theorem linProdPoly_append (L₁ L₂ : List ℤ) :
    linProdPoly (L₁ ++ L₂) = linProdPoly L₁ * linProdPoly L₂ := by
  simp [linProdPoly, List.map_append, List.prod_append]
private theorem commute_aeval_end {_ : Module ℤ M} {A B : Module.End ℤ M} (hAB : Commute A B)
    (P : Polynomial ℤ) : Commute (Polynomial.aeval A P) B :=
  Polynomial.induction_on' P
    (fun p q hp hq ↦ (map_add (Polynomial.aeval A) p q).symm ▸ hp.add_left hq)
    (fun d c ↦ (@Polynomial.aeval_monomial _ _ _ _ _ A d c).symm ▸
      (Commute.intCast_left (n := c)).mul_left (hAB.pow_left d))
private theorem aeval_mul_commute_single {_ : Module ℤ M} {A B : Module.End ℤ M}
    (hAB : Commute A B) (α : ℤ) (L₂ : List ℤ) :
    ∀ x : M, (A - (α : Module.End ℤ M)) x = 0 → Polynomial.aeval B (linProdPoly L₂) x = 0 →
      Polynomial.aeval (A * B) (linProdPoly (L₂.map (α * ·))) x = 0 := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  have hcast : ∀ (γ : ℤ) (y : M), ((γ : Module.End ℤ M)) y = γ • y := fun γ y ↦ by
    rw [show (γ : Module.End ℤ M) = algebraMap ℤ (Module.End ℤ M) γ from rfl,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  induction L₂ with
  | nil => exact fun _ _ h2 ↦ by simpa [linProdPoly] using h2
  | cons β L₂ ih =>
    intro x hA hB
    have hsplit : (A * B - ((α * β : ℤ) : Module.End ℤ M)) x =
        B ((A - (α : Module.End ℤ M)) x) + α • (B - (β : Module.End ℤ M)) x := by
      simp only [LinearMap.sub_apply, hcast, LinearMap.congr_fun hAB.eq x, mul_apply_eq_comp,
        map_sub, map_zsmul, smul_sub, mul_smul]
      abel
    rw [List.map_cons, aeval_linProdPoly_cons, ← ((commute_aeval_end (Commute.refl (A * B))
      (linProdPoly (L₂.map (α * ·)))).sub_right (Commute.intCast_right (n := α * β))).eq,
      mul_apply_eq_comp, hsplit, hA, map_zero, zero_add, map_zsmul]
    refine (congrArg (α • ·) (ih _ ?_ ?_)).trans (smul_zero α)
    · have h := LinearMap.congr_fun ((hAB.sub_right (Commute.intCast_right (n := β))).sub_left
        ((Commute.intCast_left (n := α)).sub_right (Commute.intCast_left (n := α)))).eq x
      simp only [mul_apply_eq_comp] at h
      rw [h, hA, map_zero]
    · rw [aeval_linProdPoly_cons, mul_apply_eq_comp] at hB
      simpa only [mul_apply_eq_comp, hB] using LinearMap.congr_fun ((commute_aeval_end
        (Commute.refl B) (linProdPoly L₂)).sub_right (Commute.intCast_right (n := β))).eq x
private def prodRoots (L₁ L₂ : List ℤ) : List ℤ := L₁.flatMap fun α ↦ L₂.map (α * ·)
private theorem aeval_mul_commute_list {_ : Module ℤ M} {A B : Module.End ℤ M}
    (hAB : Commute A B) (L₁ L₂ : List ℤ) :
    ∀ x : M, Polynomial.aeval A (linProdPoly L₁) x = 0 → Polynomial.aeval B (linProdPoly L₂) x = 0 →
      Polynomial.aeval (A * B) (linProdPoly (prodRoots L₁ L₂)) x = 0 := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  induction L₁ with
  | nil => exact fun _ h1 _ ↦ by simpa [prodRoots, linProdPoly] using h1
  | cons α L₁ ih =>
    intro x hA hB
    change Polynomial.aeval (A * B) (linProdPoly (L₂.map (α * ·) ++ prodRoots L₁ L₂)) x = 0
    rw [linProdPoly_append, map_mul, mul_apply_eq_comp]
    refine aeval_mul_commute_single hAB α L₂ _ ?_ (by
      have h := LinearMap.congr_fun (commute_aeval_end (commute_aeval_end (hAB.mul_left
        (Commute.refl B)) (linProdPoly (prodRoots L₁ L₂))).symm (linProdPoly L₂)).eq x
      simp only [mul_apply_eq_comp] at h
      rw [h, hB, map_zero])
    have h := LinearMap.congr_fun ((commute_aeval_end ((Commute.refl A).mul_left hAB.symm)
      (linProdPoly (prodRoots L₁ L₂))).sub_right (Commute.intCast_right (n := α))).symm.eq x
    simp only [mul_apply_eq_comp] at h
    rw [h]
    refine ih ((A - (α : Module.End ℤ M)) x) ?_ (by
      have h2 := LinearMap.congr_fun (commute_aeval_end
        (hAB.symm.sub_right (Commute.intCast_right (n := α))) (linProdPoly L₂)).eq x
      simp only [mul_apply_eq_comp] at h2
      rw [h2, hB, map_zero])
    rw [aeval_linProdPoly_cons, mul_apply_eq_comp] at hA
    simpa only [mul_apply_eq_comp, hA] using LinearMap.congr_fun ((commute_aeval_end
      (Commute.refl A) (linProdPoly L₁)).sub_right (Commute.intCast_right (n := α))).eq x
/-- **Commuting-Endomorphism Weight-Product Theorem.** Commuting `A, B : End_ℤ(M)` with weight
ranges `[a₁, b₁]` and `[a₂, b₂]` have product `A * B` in range `[a₁ + a₂, b₁ + b₂]`. -/
theorem HasWeightRange.of_commuting_mul {_ : Module ℤ M} {A B : Module.End ℤ M}
    (hAB : Commute A B) {k : ℤ} {a₁ b₁ a₂ b₂ : ℕ}
    (hA : HasWeightRange A k a₁ b₁) (hB : HasWeightRange B k a₂ b₂) :
    HasWeightRange (A * B) k (a₁ + a₂) (b₁ + b₂) :=
  let ⟨m₁, hm₁⟩ := hA
  let ⟨m₂, hm₂⟩ := hB
  let rep a b m := (List.replicate m ((Finset.Icc a b).toList.map (k ^ ·))).flatten
  let L₁ := rep a₁ b₁ m₁
  let L₂ := rep a₂ b₂ m₂
  have hpowL : ∀ (a b m : ℕ), linProdPoly (rep a b m) = (weightPoly k a b) ^ m := fun a b ↦
    Nat.rec (by simp [rep, linProdPoly]) fun m ih ↦ by
      rw [show rep a b (m + 1) = (Finset.Icc a b).toList.map (k ^ ·) ++ rep a b m from
        List.flatten_cons .., linProdPoly_append, ih, pow_succ']
      congr 1
      simp only [linProdPoly, List.map_map, weightPoly]
      rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
      rfl
  have hmem : ∀ {a b m : ℕ} {γ : ℤ}, γ ∈ rep a b m → ∃ w ∈ Finset.Icc a b, γ = k ^ w := fun hγ ↦ by
    obtain ⟨l, hl, hγl⟩ := List.mem_flatten.mp hγ
    rw [(List.mem_replicate.mp hl).2, List.mem_map] at hγl
    obtain ⟨w, hw, rfl⟩ := hγl
    exact ⟨w, Finset.mem_toList.mp hw, rfl⟩
  have hdvdL : ∀ (L : List ℤ), (∀ γ ∈ L, ∃ w ∈ Finset.Icc (a₁ + a₂) (b₁ + b₂), γ = k ^ w) →
      linProdPoly L ∣ (weightPoly k (a₁ + a₂) (b₁ + b₂)) ^ L.length := fun L ↦ by
    induction L with
    | nil => exact fun _ ↦ by simp [linProdPoly]
    | cons γ L ih =>
      intro hL
      obtain ⟨w, hw, rfl⟩ := hL γ List.mem_cons_self
      rw [List.length_cons, pow_succ', show linProdPoly (k ^ w :: L) =
        (Polynomial.X - Polynomial.C (k ^ w)) * linProdPoly L by simp [linProdPoly]]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ hw)
        (ih fun γ' hγ' ↦ hL γ' (List.mem_cons_of_mem _ hγ'))
  ⟨(prodRoots L₁ L₂).length, fun x ↦ by
    simpa only [pow_one, map_pow] using aeval_pow_eq_zero_of_dvd (m := 1)
      (hdvdL (prodRoots L₁ L₂) fun γ hγ ↦ by
        simp only [prodRoots, List.mem_flatMap, List.mem_map] at hγ
        obtain ⟨_, hα, _, hβ, rfl⟩ := hγ
        obtain ⟨u, hu, rfl⟩ := hmem hα
        obtain ⟨v, hv, rfl⟩ := hmem hβ
        rw [Finset.mem_Icc] at hu hv
        exact ⟨u + v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (pow_add k u v).symm⟩)
      (fun y ↦ by
        rw [pow_one]
        exact aeval_mul_commute_list hAB L₁ L₂ y
          (by simpa only [L₁, hpowL, map_pow] using hm₁ y)
          (by simpa only [L₂, hpowL, map_pow] using hm₂ y)) x⟩
private theorem hasWeightRange_of_add_mul {_ : Module ℤ A} {_ : Module ℤ B}
    (Φ : Module.End ℤ A → Module.End ℤ B) (hadd : ∀ f g, Φ (f + g) = Φ f + Φ g)
    (hpow : ∀ (f : Module.End ℤ A) (d : ℕ), Φ (f ^ d) = (Φ f) ^ d)
    {f : Module.End ℤ A} {k : ℤ} {a b : ℕ} (hf : HasWeightRange f k a b) :
    HasWeightRange (Φ f) k a b := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  obtain rfl := Subsingleton.elim ‹Module ℤ B› (AddCommGroup.toIntModule B)
  let Φa : Module.End ℤ A →+ Module.End ℤ B :=
    { toFun := Φ, map_add' := hadd
      map_zero' := add_left_cancel ((hadd 0 0).symm.trans (by rw [add_zero, add_zero])) }
  have haeval : ∀ P : Polynomial ℤ, Polynomial.aeval (Φ f) P = Φ (Polynomial.aeval f P) := fun P ↦
    Polynomial.induction_on' P
      (fun _ _ hp hq ↦ by rw [map_add, map_add, hadd, hp, hq])
      (fun d c ↦ by
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul]
        rw [← hpow]
        exact (map_zsmul Φa c (f ^ d)).symm)
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, fun x ↦ ?_⟩
  rw [← map_pow, haeval, show Polynomial.aeval f ((weightPoly k a b) ^ m) = 0 from
    (map_pow (Polynomial.aeval f) (weightPoly k a b) m).trans (LinearMap.ext hm)]
  exact congrFun (congrArg DFunLike.coe Φa.map_zero) x
private theorem endMap_pow_of_mul {_ : Module ℤ A} {_ : Module ℤ B}
    (Φ : Module.End ℤ A → Module.End ℤ B) (h1 : Φ 1 = 1) (hmul : ∀ u v, Φ (u * v) = Φ u * Φ v)
    (u : Module.End ℤ A) : ∀ d : ℕ, Φ (u ^ d) = (Φ u) ^ d
  | 0 => by simpa using h1
  | d + 1 => by rw [pow_succ, pow_succ, hmul, endMap_pow_of_mul Φ h1 hmul u d]
private theorem tensorEnd_ext [Module ℤ A] [Module ℤ B]
    {u v : @Module.End ℤ (A ⊗[ℤ] B) _ _ TensorProduct.instModule}
    (h : ∀ a b, u (a ⊗ₜ[ℤ] b) = v (a ⊗ₜ[ℤ] b)) : u = v :=
  DFunLike.ext u v fun x ↦
    TensorProduct.inductionOn x h (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
/-- **Tensor-Product Power-Weight Product Theorem.** Weights `[a₁, b₁]` on `f` and `[a₂, b₂]` on
`g` yield weights `[a₁ + a₂, b₁ + b₂]` on `f ⊗ g`. -/
theorem hasWeightRange_tensorProduct_map [Module ℤ A] [Module ℤ B]
    {f : Module.End ℤ A} {g : Module.End ℤ B} {k : ℤ} {a₁ b₁ a₂ b₂ : ℕ}
    (hf : HasWeightRange f k a₁ b₁) (hg : HasWeightRange g k a₂ b₂) :
    HasWeightRange (TensorProduct.map f g) k (a₁ + a₂) (b₁ + b₂) := by
  let ΦL (u : Module.End ℤ A) := TensorProduct.map u (LinearMap.id : Module.End ℤ B)
  let ΦR (v : Module.End ℤ B) := TensorProduct.map (LinearMap.id : Module.End ℤ A) v
  have hAB : ΦL f * ΦR g = TensorProduct.map f g := tensorEnd_ext fun _ _ ↦ rfl
  have hBA : ΦR g * ΦL f = TensorProduct.map f g := tensorEnd_ext fun _ _ ↦ rfl
  rw [← hAB]
  exact HasWeightRange.of_commuting_mul (hAB.trans hBA.symm)
    (hasWeightRange_of_add_mul ΦL (fun _ _ ↦ tensorEnd_ext fun _ _ ↦ by
        simp [ΦL, TensorProduct.add_tmul])
      (endMap_pow_of_mul ΦL (tensorEnd_ext fun _ _ ↦ rfl) fun _ _ ↦ tensorEnd_ext fun _ _ ↦ rfl) hf)
    (hasWeightRange_of_add_mul ΦR (fun _ _ ↦ tensorEnd_ext fun _ _ ↦ by
        simp [ΦR, TensorProduct.tmul_add])
      (endMap_pow_of_mul ΦR (tensorEnd_ext fun _ _ ↦ rfl) fun _ _ ↦ tensorEnd_ext fun _ _ ↦ rfl) hg)

end WeightAlgebra
/-- The endomorphism `Tor_r^ℤ(f, g)` induced on `((Tor (ModuleCat.{0} ℤ) r).obj M).obj N`. -/
@[expose] def torEnd (r : ℕ) {M N : ModuleCat.{0} ℤ} (f : M ⟶ M) (g : N ⟶ N) :
    Module.End ℤ (((Tor (ModuleCat.{0} ℤ) r).obj M).obj N) :=
  ((((Tor (ModuleCat.{0} ℤ) r).map f).app N) ≫ (((Tor (ModuleCat.{0} ℤ) r).obj M).map g)).hom
/-- **`Tor` Power-Weight Product Theorem (all `r : ℕ`).** Weights `[a₁, b₁]` on `f` and `[a₂, b₂]`
on `g` yield weights `[a₁ + a₂, b₁ + b₂]` on `Tor_r^ℤ(f, g)`. -/
theorem hasWeightRange_tor_map (r : ℕ) {M N : ModuleCat.{0} ℤ} (f : M ⟶ M) (g : N ⟶ N)
    {k : ℤ} {a₁ b₁ a₂ b₂ : ℕ} (hf : HasWeightRange f.hom k a₁ b₁)
    (hg : HasWeightRange g.hom k a₂ b₂) :
    HasWeightRange (torEnd r f g) k (a₁ + a₂) (b₁ + b₂) := by
  let T := Tor (ModuleCat.{0} ℤ) r
  let Q := (T.obj M).obj N
  let Φ₁ (u : Module.End ℤ M) : Module.End ℤ Q := ((T.map (ModuleCat.ofHom u)).app N).hom
  let Φ₂ (u : Module.End ℤ N) : Module.End ℤ Q := ((T.obj M).map (ModuleCat.ofHom u)).hom
  have hAB : Φ₁ f.hom * Φ₂ g.hom = torEnd r f g :=
    congrArg ModuleCat.Hom.hom ((T.map f).naturality g)
  rw [← hAB]
  refine HasWeightRange.of_commuting_mul (hAB.trans rfl)
    (hasWeightRange_of_add_mul Φ₁ (fun u v ↦ congrArg ModuleCat.Hom.hom (by
      change (NatTrans.leftDerived ((tensoringLeft (ModuleCat.{0} ℤ)).map
          (ModuleCat.ofHom (u + v))) r).app N = _
      rw [show (tensoringLeft (ModuleCat.{0} ℤ)).map (ModuleCat.ofHom (u + v)) =
          (tensoringLeft (ModuleCat.{0} ℤ)).map (ModuleCat.ofHom u) +
            (tensoringLeft (ModuleCat.{0} ℤ)).map (ModuleCat.ofHom v) from
        NatTrans.ext (funext fun _ ↦ MonoidalPreadditive.add_whiskerRight _ _),
        NatTrans.leftDerived_add, NatTrans.app_add]
      rfl))
      (endMap_pow_of_mul Φ₁ (by
        change ((T.map (𝟙 M)).app N).hom = LinearMap.id
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, ModuleCat.hom_id]) fun u v ↦
        congrArg (fun t ↦ (t.app N).hom)
          (CategoryTheory.Functor.map_comp T (ModuleCat.ofHom v : M ⟶ M) (ModuleCat.ofHom u))) hf)
    (hasWeightRange_of_add_mul Φ₂ (fun u v ↦
      let F := (tensoringLeft (ModuleCat.{0} ℤ)).obj M
      let P := projectiveResolution N
      let g₁ := ProjectiveResolution.lift (ModuleCat.ofHom u) P P
      let g₂ := ProjectiveResolution.lift (ModuleCat.ofHom v) P P
      congrArg ModuleCat.Hom.hom (by
        change (F.leftDerived r).map (ModuleCat.ofHom u + ModuleCat.ofHom v) =
          (F.leftDerived r).map (ModuleCat.ofHom u) + (F.leftDerived r).map (ModuleCat.ofHom v)
        rw [Functor.leftDerived_map_eq F r _ (g₁ + g₂) (by
              rw [Preadditive.add_comp, ProjectiveResolution.lift_commutes,
                ProjectiveResolution.lift_commutes, Functor.map_add, Preadditive.comp_add]),
          Functor.leftDerived_map_eq F r _ g₁ (ProjectiveResolution.lift_commutes ..),
          Functor.leftDerived_map_eq F r _ g₂ (ProjectiveResolution.lift_commutes ..),
          Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]))
      (endMap_pow_of_mul Φ₂ (by
        change ((T.obj M).map (𝟙 N)).hom = LinearMap.id
        rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id]) fun u v ↦
        congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_comp (T.obj M)
          (ModuleCat.ofHom v : N ⟶ N) (ModuleCat.ofHom u))) hg)
/-- **Universal Coefficient `E²_{p, q}` Weight Theorem.** Base weights `[1, p]` and fiber weights
`[1, q]` in an equivariant UCT sequence give weights `[2, p + q]` on the middle term `E`. -/
theorem hasWeightRange_of_uct_shortExact {Bp Bprev Fq E : ModuleCat.{0} ℤ}
    {fB : Bp ⟶ Bp} {fBprev : Bprev ⟶ Bprev} {gF : Fq ⟶ Fq} {ψE : Module.End ℤ E}
    (ι : (Bp ⊗ Fq) ⟶ E) (π : E ⟶ (((Tor (ModuleCat.{0} ℤ) 1).obj Bprev).obj Fq))
    (hex : Function.Exact ι.hom π.hom)
    (hι : ι.hom.comp (fB ⊗ₘ gF).hom = ψE.comp ι.hom)
    (hπ : π.hom.comp ψE = (torEnd 1 fBprev gF).comp π.hom)
    {k : ℤ} {p p' q : ℕ} (hp' : p' ≤ p)
    (hBp : HasWeightRange fB.hom k 1 p) (hFq : HasWeightRange gF.hom k 1 q)
    (hprev : Subsingleton (((Tor (ModuleCat.{0} ℤ) 1).obj Bprev).obj Fq) ∨
      HasWeightRange fBprev.hom k 1 p') : HasWeightRange ψE k 2 (p + q) :=
  HasWeightRange.of_exact ι.hom π.hom hex hι hπ (hasWeightRange_tensorProduct_map hBp hFq)
    (hprev.elim (fun _ ↦ HasWeightRange.of_subsingleton _ k 2 (p + q))
      (fun hBprev ↦ (hasWeightRange_tor_map 1 fBprev gF hBprev hFq).mono le_rfl (by omega)))

/-! ### 2. Whitehead Step Factorization of `nConnectedCoverProj` and Canonical Power-Map Lifts -/
private theorem singularHomologyIntMap_eq (d : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularHomologyIntMap d f =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map f).hom := rfl
/-- Functoriality of `singularHomologyIntMap` on identities. -/
@[simp] theorem singularHomologyIntMap_id (d : ℕ) (X : TopCat.{0}) :
    singularHomologyIntMap d (𝟙 X) = LinearMap.id :=
  congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_id _ X)
/-- Functoriality of `singularHomologyIntMap` on composites. -/
theorem singularHomologyIntMap_comp (d : ℕ) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularHomologyIntMap d (f ≫ g) =
      (singularHomologyIntMap d g).comp (singularHomologyIntMap d f) :=
  congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_comp _ f g)
/-- Homotopy invariance of `singularHomologyIntMap`. -/
theorem singularHomologyIntMap_congr_homotopic (d : ℕ) {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) : singularHomologyIntMap d f = singularHomologyIntMap d g :=
  let ⟨H⟩ := h
  congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H (ModuleCat.of ℤ ℤ) d)
private theorem nConnectedCoverProj_apply (j : ℕ) (X : TopCat.{u}) (x : X)
    (p : nConnectedCover j X x) : nConnectedCoverProj j X x p = p.val.1 :=
  TopCat.Hom.homotopyFiberProj_apply _ x p
private theorem nConnectedCoverBasepoint_val (j : ℕ) (X : TopCat.{u}) (x : X) :
    (nConnectedCoverBasepoint j X x).val =
      (x, ContinuousMap.const _ (killHomotopyGroupsIncl (j + 1) X x x)) :=
  TopCat.Hom.homotopyFiberBasepoint_val _ x
private theorem mappingPathFiber_map_comp_nConnectedCoverProj {j₁ j₂ : ℕ} {X₁ X₂ : TopCat.{u}}
    {x₁ : X₁} {x₂ : X₂} (f : X₁ ⟶ X₂)
    (g : killHomotopyGroups (j₁ + 1) X₁ x₁ ⟶ killHomotopyGroups (j₂ + 1) X₂ x₂)
    (hsq : g.hom.comp (killHomotopyGroupsIncl (j₁ + 1) X₁ x₁).hom =
      (killHomotopyGroupsIncl (j₂ + 1) X₂ x₂).hom.comp f.hom)
    (hbp : g.hom (killHomotopyGroupsIncl (j₁ + 1) X₁ x₁ x₁) =
      killHomotopyGroupsIncl (j₂ + 1) X₂ x₂ x₂) :
    TopCat.ofHom (MappingPathFiber.map f.hom g.hom hsq hbp) ≫ nConnectedCoverProj j₂ X₂ x₂ =
      nConnectedCoverProj j₁ X₁ x₁ ≫ f := by
  ext p
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, nConnectedCoverProj_apply,
    nConnectedCoverProj_apply]
  exact congrArg Prod.fst (MappingPathFiber.map_val f.hom g.hom hsq hbp p)
private theorem mappingPathFiber_map_nConnectedCoverBasepoint {j₁ j₂ : ℕ} {X₁ X₂ : TopCat.{u}}
    {x₁ : X₁} {x₂ : X₂} (f : C(X₁, X₂))
    (g : C(killHomotopyGroups (j₁ + 1) X₁ x₁, killHomotopyGroups (j₂ + 1) X₂ x₂))
    (hsq : g.comp (killHomotopyGroupsIncl (j₁ + 1) X₁ x₁).hom =
      (killHomotopyGroupsIncl (j₂ + 1) X₂ x₂).hom.comp f)
    (hbp : g (killHomotopyGroupsIncl (j₁ + 1) X₁ x₁ x₁) =
      killHomotopyGroupsIncl (j₂ + 1) X₂ x₂ x₂) (hf : f x₁ = x₂) :
    MappingPathFiber.map f g hsq hbp (nConnectedCoverBasepoint j₁ X₁ x₁) =
      nConnectedCoverBasepoint j₂ X₂ x₂ := by
  apply Subtype.ext
  rw [MappingPathFiber.map_val, nConnectedCoverBasepoint_val, nConnectedCoverBasepoint_val]
  exact Prod.ext hf (ContinuousMap.ext fun _ ↦ hbp)
/-- Relative homotopy sets of `Δ ⊆ Y × Y` vanish in degrees `r ≥ n - 1` when `π_k(Y) = 0`. -/
theorem subsingleton_relHomotopyGroup_diagonal_of_ge {Y : Type v} [TopologicalSpace Y] {n : ℕ}
    (hY : ∀ (y : Y) (k : ℕ), n ≤ k → Subsingleton (π_ k Y y)) {r : ℕ} (hr : n ≤ r + 1)
    (b : Set.diagonal Y) :
    Subsingleton (RelHomotopyGroup (Fin r)
      ⟨TopPair.ofSubset (X := TopCat.of (Y × Y)) (Set.diagonal Y), b⟩) := by
  let ret : C(Y × Y, Set.diagonal Y) := ⟨fun p ↦ ⟨(p.1, p.1), rfl⟩, by fun_prop⟩
  have hret : ret (b : Y × Y) = b := Subtype.ext (Prod.ext rfl b.2)
  have hretι : ret.comp (ContinuousMap.subtypeVal (Set.diagonal Y)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext (Prod.ext rfl hp)
  have hY' (y : Y) : Subsingleton (HomotopyGroup (Option (Fin r)) Y y) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv r)).subsingleton_congr.1 (hY y (r + 1) hr)
  have hYY : Subsingleton (HomotopyGroup (Option (Fin r)) (Y × Y) (b : Y × Y)) :=
    (HomotopyGroup.prodEquiv (b : Y × Y).1 (b : Y × Y).2).subsingleton_congr.2 inferInstance
  exact RelHomotopyGroup.subsingleton_of_injective_of_surjective
    (Function.LeftInverse.injective (g := HomotopyGroup.map ret hret)
      (HomotopyGroup.map_map_of_comp_eq_id ret _ rfl hret hretι))
    (@Function.surjective_to_subsingleton _ _ _ hYY _)
/-- **Relative-CW Homotopy Uniqueness on `killHomotopyGroups`.** Maps `P_{n-1} X → Z` (with
`π_k(Z) = 0` for `k ≥ n`) agreeing on `X` are homotopic rel `X`. -/
theorem homotopicRel_killHomotopyGroups_of_comp_eq {n : ℕ} [NeZero n] {X Z : TopCat.{u}}
    [T2Space X] [PathConnectedSpace Z] {x : X} {z : Z}
    (hZ : ∀ k, n ≤ k → Subsingleton (π_ k Z z)) {F₁ F₂ : killHomotopyGroups n X x ⟶ Z}
    (heq : killHomotopyGroupsIncl n X x ≫ F₁ = killHomotopyGroupsIncl n X x ≫ F₂) :
    F₁.hom.HomotopicRel F₂.hom (Set.range (killHomotopyGroupsIncl n X x)) := by
  let c := killHomotopyGroupsRelativeCWComplex n X x
  let _ : Topology.RelCWComplex (Set.univ : Set (killHomotopyGroups n X x))
      (Set.range (killHomotopyGroupsIncl n X x)) := c.toRelCWComplex
  have hZall : ∀ (y : Z) (k : ℕ), n ≤ k → Subsingleton (π_ k Z y) := fun y k hk ↦ by
    have := hZ k hk
    exact (homotopyGroupEquivOfPath (PathConnectedSpace.somePath z y)).subsingleton_congr.mp
      inferInstance
  let e : C((Set.univ : Set (killHomotopyGroups n X x)), killHomotopyGroups n X x) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let e' : C(killHomotopyGroups n X x, (Set.univ : Set (killHomotopyGroups n X x))) :=
    ⟨fun y ↦ ⟨y, Set.mem_univ y⟩, by fun_prop⟩
  obtain ⟨G, hG, hGΔ⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := (Set.univ : Set (killHomotopyGroups n X x)))
    (D := Set.range (killHomotopyGroupsIncl n X x)) (Y := TopCat.of (Z × Z)) (B := Set.diagonal Z)
    (fun h ↦ (((c.toRelCWComplexCellEquiv 0).isEmpty_congr.2
      (isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι n X x (Nat.zero_le n))).false
      h.some).elim)
    (fun r hr b ↦ subsingleton_relHomotopyGroup_diagonal_of_ge hZall (by
      by_contra hlt
      exact ((c.toRelCWComplexCellEquiv (r + 1)).isEmpty_congr.2
        (isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι n X x (by omega))).false
        hr.some) b)
    ((F₁.hom.comp e).prodMk (F₂.hom.comp e)) fun y ⟨w, hw⟩ ↦ by
      change F₁ y.1 = F₂ y.1
      rw [← hw]
      exact ConcreteCategory.congr_hom heq w
  have h₁ := hG.comp_continuousMap ContinuousMap.fst
  rw [show ContinuousMap.fst.comp G = ContinuousMap.snd.comp G from
    ContinuousMap.ext fun y ↦ hGΔ ⟨y, rfl⟩] at h₁
  simpa only [ContinuousMap.comp_assoc, show e.comp e' = ContinuousMap.id _ from rfl,
    ContinuousMap.comp_id, show e' ⁻¹' {y : (Set.univ : Set (killHomotopyGroups n X x)) |
      (y : killHomotopyGroups n X x) ∈ Set.range (killHomotopyGroupsIncl n X x)} =
      Set.range (killHomotopyGroupsIncl n X x) from Set.ext fun _ ↦ Iff.rfl,
    show ContinuousMap.fst.comp ((F₁.hom.comp e).prodMk (F₂.hom.comp e)) = F₁.hom.comp e from
      ContinuousMap.ext fun _ ↦ rfl,
    show ContinuousMap.snd.comp ((F₁.hom.comp e).prodMk (F₂.hom.comp e)) = F₂.hom.comp e from
      ContinuousMap.ext fun _ ↦ rfl] using
    (h₁.trans (hG.comp_continuousMap ContinuousMap.snd).symm).precomp e'
private theorem exists_postnikovStepProj (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    ∃ F, killHomotopyGroupsIncl (j + 2) X x ≫ F = killHomotopyGroupsIncl (j + 1) X x :=
  (killHomotopyGroupsIncl (j + 1) X x).exists_killHomotopyGroupsIncl_comp_eq (n := j + 2)
    fun _ hk ↦ subsingleton_homotopyGroup_killHomotopyGroups (j + 1) X x (by omega)
/-- The Postnikov step projection `P_{j+1} X ⟶ P_j X` extending `killHomotopyGroupsIncl (j + 1)`. -/
def postnikovStepProj (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    killHomotopyGroups (j + 2) X x ⟶ killHomotopyGroups (j + 1) X x :=
  (exists_postnikovStepProj j X x).choose
/-- `postnikovStepProj j` strictly intertwines the Postnikov inclusions. -/
@[reassoc (attr := simp)]
theorem killHomotopyGroupsIncl_comp_postnikovStepProj (j : ℕ) (X : TopCat.{u}) [T2Space X]
    (x : X) : killHomotopyGroupsIncl (j + 2) X x ≫ postnikovStepProj j X x =
      killHomotopyGroupsIncl (j + 1) X x := (exists_postnikovStepProj j X x).choose_spec
/-- `postnikovStepProj j` sends the basepoint of `P_{j+1} X` to the basepoint of `P_j X`. -/
@[simp] theorem postnikovStepProj_basepoint (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    postnikovStepProj j X x (killHomotopyGroupsIncl (j + 2) X x x) =
      killHomotopyGroupsIncl (j + 1) X x x :=
  ConcreteCategory.congr_hom (killHomotopyGroupsIncl_comp_postnikovStepProj j X x) x
/-- The `j`-th **Whitehead tower step projection** `X⟨j + 1⟩ ⟶ X⟨j⟩`. -/
def whiteheadStepProj (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    nConnectedCover (j + 1) X x ⟶ nConnectedCover j X x :=
  TopCat.ofHom (MappingPathFiber.map (ContinuousMap.id X) (postnikovStepProj j X x).hom
    (ContinuousMap.ext fun z ↦
      ConcreteCategory.congr_hom (killHomotopyGroupsIncl_comp_postnikovStepProj j X x) z)
    (postnikovStepProj_basepoint j X x))
/-- **Single-Step Factorization.** `whiteheadStepProj j ≫ nConnectedCoverProj j =
nConnectedCoverProj (j + 1)` strictly. -/
@[reassoc (attr := simp)]
theorem whiteheadStepProj_comp_nConnectedCoverProj (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    whiteheadStepProj j X x ≫ nConnectedCoverProj j X x = nConnectedCoverProj (j + 1) X x :=
  (mappingPathFiber_map_comp_nConnectedCoverProj (𝟙 X) (postnikovStepProj j X x) _ _).trans
    (Category.comp_id _)
/-- `whiteheadStepProj j` preserves the connected-cover basepoint strictly. -/
@[simp] theorem whiteheadStepProj_basepoint (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    whiteheadStepProj j X x (nConnectedCoverBasepoint (j + 1) X x) =
      nConnectedCoverBasepoint j X x :=
  mappingPathFiber_map_nConnectedCoverBasepoint _ (postnikovStepProj j X x).hom _ _ rfl
/-- The `1`-based Whitehead tower projection `X⟨m + 1⟩ ⟶ X⟨1⟩`. -/
def whiteheadTowerProjFromOne : (m : ℕ) → (X : TopCat.{u}) → [T2Space X] → (x : X) →
    nConnectedCover (m + 1) X x ⟶ nConnectedCover 1 X x
  | 0, X, _, x => 𝟙 (nConnectedCover 1 X x)
  | m + 1, X, _, x => whiteheadStepProj (m + 1) X x ≫ whiteheadTowerProjFromOne m X x
/-- `whiteheadTowerProjFromOne m ≫ nConnectedCoverProj 1 = nConnectedCoverProj (m + 1)`. -/
@[reassoc (attr := simp)]
theorem whiteheadTowerProjFromOne_comp_nConnectedCoverProj : (m : ℕ) → (X : TopCat.{u}) →
    [T2Space X] → (x : X) →
    whiteheadTowerProjFromOne m X x ≫ nConnectedCoverProj 1 X x = nConnectedCoverProj (m + 1) X x
  | 0, _, _, _ => Category.id_comp _
  | m + 1, X, _, x => by
    rw [whiteheadTowerProjFromOne, Category.assoc,
      whiteheadTowerProjFromOne_comp_nConnectedCoverProj m X x,
      whiteheadStepProj_comp_nConnectedCoverProj]
/-- For simply-connected Hausdorff `X`, `nConnectedCoverProj 1 : X⟨1⟩ ⟶ X` is a weak equivalence. -/
theorem isWeakHomotopyEquivalence_nConnectedCoverProj_one (X : TopCat.{u}) [T2Space X]
    [PathConnectedSpace X] (x : X) (hπ₁ : Subsingleton (π_ 1 X x)) :
    (nConnectedCoverProj 1 X x).hom.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ
    (nConnectedCoverProj_nConnectedCoverBasepoint 1 X x) fun
    | 0 =>
      have := subsingleton_homotopyGroup_nConnectedCover 1 X x one_ne_zero le_rfl
      Function.bijective_of_subsingleton' _
    | n + 1 => bijective_homotopyGroupMap_nConnectedCoverProj 1 X x (nConnectedCoverBasepoint 1 X x)
        (nConnectedCoverProj_nConnectedCoverBasepoint 1 X x) (k := n + 2) (by omega)
/-- For simply-connected `X`, `ker(H_d(nConnectedCoverProj (m + 1)))` equals
`ker(H_d(whiteheadTowerProjFromOne m))`. -/
theorem ker_nConnectedCoverProj_eq_ker_whiteheadTowerProjFromOne (X : TopCat.{0}) [T2Space X]
    [PathConnectedSpace X] (x : X) (hπ₁ : Subsingleton (π_ 1 X x)) (m d : ℕ) :
    LinearMap.ker (singularHomologyIntMap d (nConnectedCoverProj (m + 1) X x)) =
      LinearMap.ker (singularHomologyIntMap d (whiteheadTowerProjFromOne m X x)) := by
  have hfac : singularHomologyIntMap d (nConnectedCoverProj (m + 1) X x) =
      (singularHomologyIntMap d (nConnectedCoverProj 1 X x)).comp
        (singularHomologyIntMap d (whiteheadTowerProjFromOne m X x)) := by
    rw [← whiteheadTowerProjFromOne_comp_nConnectedCoverProj m X x, singularHomologyIntMap_comp]
  have := (isWeakHomotopyEquivalence_nConnectedCoverProj_one X x hπ₁).isIso_singularHomologyMap
    (ModuleCat.of ℤ ℤ) d
  have hinj := (ModuleCat.mono_iff_injective
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map
      (nConnectedCoverProj 1 X x))).1 inferInstance
  ext z
  simp only [LinearMap.mem_ker, hfac, LinearMap.comp_apply]
  exact ⟨fun hz ↦ hinj (hz.trans (map_zero _).symm), fun hz ↦ by rw [hz, map_zero]⟩
private theorem bijective_homotopyGroupMap_of_comp {A B C : TopCat.{u}} {a : A} {b : B} {c : C}
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (hf : f a = b) (hg : g b = c) (hh : h a = c)
    (hcomp : f ≫ g = h) (n : ℕ)
    (hbg : Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) g.hom hg))
    (hbh : Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) h.hom hh)) :
    Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) f.hom hf) := by
  have heq : HomotopyGroup.map (N := Fin (n + 1)) g.hom hg ∘
      HomotopyGroup.map (N := Fin (n + 1)) f.hom hf =
      HomotopyGroup.map (N := Fin (n + 1)) h.hom hh := funext fun x ↦
    (HomotopyGroup.map_comp_apply g.hom hg f.hom hf x).trans
      (HomotopyGroup.map_congr (congrArg TopCat.Hom.hom hcomp) _ _ x)
  exact (Function.Bijective.of_comp_iff' hbg _).mp (heq.symm ▸ hbh)
private theorem exists_whiteheadIterPostnikov (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    ∃ F : killHomotopyGroups (j + 2) (nConnectedCover j X x) (nConnectedCoverBasepoint j X x) ⟶
        killHomotopyGroups (j + 2) X x,
      killHomotopyGroupsIncl (j + 2) (nConnectedCover j X x) (nConnectedCoverBasepoint j X x) ≫ F =
        nConnectedCoverProj j X x ≫ killHomotopyGroupsIncl (j + 2) X x :=
  (nConnectedCoverProj j X x ≫
    killHomotopyGroupsIncl (j + 2) X x).exists_killHomotopyGroupsIncl_comp_eq (n := j + 2)
      (x := nConnectedCoverBasepoint j X x) fun _ hk ↦ by
        rw [ConcreteCategory.comp_apply, nConnectedCoverProj_nConnectedCoverBasepoint]
        exact subsingleton_homotopyGroup_killHomotopyGroups (j + 2) X x hk
/-- Comparison map `(X⟨j⟩)⟨j + 1⟩ ⟶ X⟨j + 1⟩` between the iterated step fibration and `X⟨j + 1⟩`. -/
def whiteheadIterCompare (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    nConnectedCover (j + 1) (nConnectedCover j X x) (nConnectedCoverBasepoint j X x) ⟶
      nConnectedCover (j + 1) X x :=
  TopCat.ofHom (MappingPathFiber.map (nConnectedCoverProj j X x).hom
    (exists_whiteheadIterPostnikov j X x).choose.hom
    (ContinuousMap.ext fun z ↦
      ConcreteCategory.congr_hom (exists_whiteheadIterPostnikov j X x).choose_spec z)
    (by
      change (exists_whiteheadIterPostnikov j X x).choose _ = _
      rw [← ConcreteCategory.comp_apply, (exists_whiteheadIterPostnikov j X x).choose_spec,
        ConcreteCategory.comp_apply, nConnectedCoverProj_nConnectedCoverBasepoint]))
/-- `whiteheadIterCompare j` strictly intertwines the projections to `X`. -/
@[reassoc (attr := simp)]
theorem whiteheadIterCompare_comp_nConnectedCoverProj (j : ℕ) (X : TopCat.{u}) [T2Space X]
    (x : X) :
    whiteheadIterCompare j X x ≫ nConnectedCoverProj (j + 1) X x =
      nConnectedCoverProj (j + 1) (nConnectedCover j X x) (nConnectedCoverBasepoint j X x) ≫
        nConnectedCoverProj j X x :=
  mappingPathFiber_map_comp_nConnectedCoverProj (nConnectedCoverProj j X x)
    (exists_whiteheadIterPostnikov j X x).choose _ _
/-- `whiteheadIterCompare j` preserves the connected-cover basepoint. -/
@[simp] theorem whiteheadIterCompare_basepoint (j : ℕ) (X : TopCat.{u}) [T2Space X] (x : X) :
    whiteheadIterCompare j X x
        (nConnectedCoverBasepoint (j + 1) (nConnectedCover j X x)
          (nConnectedCoverBasepoint j X x)) =
      nConnectedCoverBasepoint (j + 1) X x :=
  mappingPathFiber_map_nConnectedCoverBasepoint (nConnectedCoverProj j X x).hom
    (exists_whiteheadIterPostnikov j X x).choose.hom _ _
    (nConnectedCoverProj_nConnectedCoverBasepoint j X x)
/-- **`whiteheadIterCompare j` is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_whiteheadIterCompare (j : ℕ) (X : TopCat.{u}) [T2Space X]
    [PathConnectedSpace X] (x : X) :
    (whiteheadIterCompare j X x).hom.IsWeakHomotopyEquivalence := by
  let Y := nConnectedCover j X x
  let y := nConnectedCoverBasepoint j X x
  have : T2Space Y :=
    (inferInstance : T2Space (MappingPathFiber (killHomotopyGroupsIncl (j + 1) X x).hom _))
  have := pathConnectedSpace_nConnectedCover j X x
  have := pathConnectedSpace_nConnectedCover (j + 1) Y y
  have := pathConnectedSpace_nConnectedCover (j + 1) X x
  refine ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ
    (whiteheadIterCompare_basepoint j X x) fun n ↦ ?_
  by_cases hle : n + 1 ≤ j + 1
  · have := subsingleton_homotopyGroup_nConnectedCover (j + 1) Y y (Nat.succ_ne_zero n) hle
    have := subsingleton_homotopyGroup_nConnectedCover (j + 1) X x (Nat.succ_ne_zero n) hle
    exact Function.bijective_of_subsingleton' _
  · exact bijective_homotopyGroupMap_of_comp (whiteheadIterCompare_basepoint j X x)
      (nConnectedCoverProj_nConnectedCoverBasepoint (j + 1) X x)
      (by rw [ConcreteCategory.comp_apply, nConnectedCoverProj_nConnectedCoverBasepoint,
        nConnectedCoverProj_nConnectedCoverBasepoint])
      (whiteheadIterCompare_comp_nConnectedCoverProj j X x) n
      (bijective_homotopyGroupMap_nConnectedCoverProj (j + 1) X x
        (nConnectedCoverBasepoint (j + 1) X x)
        (nConnectedCoverProj_nConnectedCoverBasepoint (j + 1) X x) (k := n + 1) (by omega))
      (by
        have h1 := bijective_homotopyGroupMap_nConnectedCoverProj (j + 1) Y y
          (nConnectedCoverBasepoint (j + 1) Y y)
          (nConnectedCoverProj_nConnectedCoverBasepoint (j + 1) Y y) (k := n + 1) (by omega)
        have h2 := bijective_homotopyGroupMap_nConnectedCoverProj j X x y
          (nConnectedCoverProj_nConnectedCoverBasepoint j X x) (k := n + 1) (by omega)
        convert h2.comp h1 using 1
        funext a
        rw [Function.comp_apply, HomotopyGroup.map_comp_apply]
        rfl)
/-- Every fiber of `(X⟨j + 1⟩)⟨j + 2⟩ ⟶ X⟨j + 1⟩` is `K(π_{j+2}(X, x), j + 1)`. -/
theorem isEilenbergMacLaneSpace_fiber_whiteheadIterProj (j : ℕ) (X : TopCat.{u}) [T2Space X]
    [PathConnectedSpace X] (x : X) (b : nConnectedCover (j + 1) X x) :
    ∃ y, IsEilenbergMacLaneSpace (π_ (j + 2) X x) (j + 1)
      ((nConnectedCoverProj (j + 2) (nConnectedCover (j + 1) X x)
        (nConnectedCoverBasepoint (j + 1) X x)).fiber b) y := by
  have : T2Space (nConnectedCover (j + 1) X x) :=
    (inferInstance : T2Space (MappingPathFiber (killHomotopyGroupsIncl (j + 2) X x).hom _))
  obtain ⟨y, hy⟩ := isEilenbergMacLaneSpace_fiber_nConnectedCoverProj
    (X := nConnectedCover (j + 1) X x) (x := nConnectedCoverBasepoint (j + 1) X x) j
    (fun k hk0 hk ↦ subsingleton_homotopyGroup_nConnectedCover (j + 1) X x hk0 (by omega)) b
  exact ⟨y, hy.of_mulEquiv (nConnectedCoverHomotopyGroupMulEquiv (j + 1) X x (j + 2) (by omega))⟩

section CoverMaps
variable {X : TopCat.{u}} [T2Space X] {x : X}
private theorem exists_postnikovMap (j : ℕ) (φ : X ⟶ X) (hφ : φ x = x) :
    ∃ F, killHomotopyGroupsIncl (j + 1) X x ≫ F = φ ≫ killHomotopyGroupsIncl (j + 1) X x :=
  (φ ≫ killHomotopyGroupsIncl (j + 1) X x).exists_killHomotopyGroupsIncl_comp_eq (n := j + 1)
    fun _ hk ↦ by
      rw [ConcreteCategory.comp_apply, hφ]
      exact subsingleton_homotopyGroup_killHomotopyGroups (j + 1) X x hk
/-- Lift of a pointed self-map `φ : (X, x) ⟶ (X, x)` to `killHomotopyGroups (j + 1) X x`. -/
def postnikovMap (j : ℕ) (φ : X ⟶ X) (hφ : φ x = x) :
    killHomotopyGroups (j + 1) X x ⟶ killHomotopyGroups (j + 1) X x :=
  (exists_postnikovMap j φ hφ).choose
/-- `postnikovMap j φ hφ` strictly intertwines `killHomotopyGroupsIncl (j + 1) X x` with `φ`. -/
@[reassoc (attr := simp)]
theorem killHomotopyGroupsIncl_comp_postnikovMap (j : ℕ) (φ : X ⟶ X) (hφ : φ x = x) :
    killHomotopyGroupsIncl (j + 1) X x ≫ postnikovMap j φ hφ =
      φ ≫ killHomotopyGroupsIncl (j + 1) X x := (exists_postnikovMap j φ hφ).choose_spec
/-- `postnikovMap j φ hφ` fixes the basepoint of `killHomotopyGroups (j + 1) X x`. -/
@[simp] theorem postnikovMap_basepoint (j : ℕ) (φ : X ⟶ X) (hφ : φ x = x) :
    postnikovMap j φ hφ (killHomotopyGroupsIncl (j + 1) X x x) =
      killHomotopyGroupsIncl (j + 1) X x x := by
  simpa only [ConcreteCategory.comp_apply, hφ] using
    ConcreteCategory.congr_hom (killHomotopyGroupsIncl_comp_postnikovMap j φ hφ) x
/-- Canonical lift of a pointed self-map `φ : (X, x) ⟶ (X, x)` to `nConnectedCover j X x`. -/
def nConnectedCoverMap (j : ℕ) (φ : X ⟶ X) (hφ : φ x = x) :
    nConnectedCover j X x ⟶ nConnectedCover j X x :=
  TopCat.ofHom (MappingPathFiber.map φ.hom (postnikovMap j φ hφ).hom
    (ContinuousMap.ext fun z ↦
      ConcreteCategory.congr_hom (killHomotopyGroupsIncl_comp_postnikovMap j φ hφ) z)
    (postnikovMap_basepoint j φ hφ))
/-- `nConnectedCoverMap j φ hφ` strictly commutes with `nConnectedCoverProj j X x`. -/
@[reassoc (attr := simp)]
theorem nConnectedCoverMap_comp_proj (j : ℕ) (φ : X ⟶ X) (hφ : φ x = x) :
    nConnectedCoverMap j φ hφ ≫ nConnectedCoverProj j X x = nConnectedCoverProj j X x ≫ φ :=
  mappingPathFiber_map_comp_nConnectedCoverProj φ (postnikovMap j φ hφ) _ _
/-- `nConnectedCoverMap j φ hφ` preserves the basepoint of `nConnectedCover j X x` strictly. -/
@[simp] theorem nConnectedCoverMap_basepoint (j : ℕ) (φ : X ⟶ X) (hφ : φ x = x) :
    nConnectedCoverMap j φ hφ (nConnectedCoverBasepoint j X x) = nConnectedCoverBasepoint j X x :=
  mappingPathFiber_map_nConnectedCoverBasepoint φ.hom (postnikovMap j φ hφ).hom _ _ hφ
/-- **Homotopy Compatibility with Whitehead Step Projections.** `nConnectedCoverMap (j + 1) φ`
and `nConnectedCoverMap j φ` commute with `whiteheadStepProj j` up to homotopy over `X`. -/
theorem nConnectedCoverMap_comp_whiteheadStepProj_homotopic (j : ℕ) [PathConnectedSpace X]
    (φ : X ⟶ X) (hφ : φ x = x) :
    (nConnectedCoverMap (j + 1) φ hφ ≫ whiteheadStepProj j X x).hom.Homotopic
      (whiteheadStepProj j X x ≫ nConnectedCoverMap j φ hφ).hom := by
  obtain ⟨H⟩ := homotopicRel_killHomotopyGroups_of_comp_eq (n := j + 2)
    (Z := killHomotopyGroups (j + 1) X x) (z := killHomotopyGroupsIncl (j + 1) X x x)
    (F₁ := postnikovMap (j + 1) φ hφ ≫ postnikovStepProj j X x)
    (F₂ := postnikovStepProj j X x ≫ postnikovMap j φ hφ)
    (fun _ hk ↦ subsingleton_homotopyGroup_killHomotopyGroups (j + 1) X x (by omega))
    (by rw [killHomotopyGroupsIncl_comp_postnikovMap_assoc,
      killHomotopyGroupsIncl_comp_postnikovStepProj,
      killHomotopyGroupsIncl_comp_postnikovStepProj_assoc,
      killHomotopyGroupsIncl_comp_postnikovMap])
  have hsq1 : (postnikovMap (j + 1) φ hφ ≫ postnikovStepProj j X x).hom.comp
      (killHomotopyGroupsIncl (j + 2) X x).hom =
      (killHomotopyGroupsIncl (j + 1) X x).hom.comp φ.hom := ContinuousMap.ext fun z ↦
    (congrArg (postnikovStepProj j X x) (ConcreteCategory.congr_hom
      (killHomotopyGroupsIncl_comp_postnikovMap (j + 1) φ hφ) z)).trans
      (ConcreteCategory.congr_hom (killHomotopyGroupsIncl_comp_postnikovStepProj j X x) (φ z))
  have hsq2 : (postnikovStepProj j X x ≫ postnikovMap j φ hφ).hom.comp
      (killHomotopyGroupsIncl (j + 2) X x).hom =
      (killHomotopyGroupsIncl (j + 1) X x).hom.comp φ.hom := ContinuousMap.ext fun z ↦
    (congrArg (postnikovMap j φ hφ) (ConcreteCategory.congr_hom
      (killHomotopyGroupsIncl_comp_postnikovStepProj j X x) z)).trans
      (ConcreteCategory.congr_hom (killHomotopyGroupsIncl_comp_postnikovMap j φ hφ) z)
  have hbp1 : (postnikovMap (j + 1) φ hφ ≫ postnikovStepProj j X x).hom
      (killHomotopyGroupsIncl (j + 2) X x x) = killHomotopyGroupsIncl (j + 1) X x x := by
    simp [postnikovMap_basepoint, postnikovStepProj_basepoint]
  have hbp2 : (postnikovStepProj j X x ≫ postnikovMap j φ hφ).hom
      (killHomotopyGroupsIncl (j + 2) X x x) = killHomotopyGroupsIncl (j + 1) X x x := by
    simp [postnikovStepProj_basepoint, postnikovMap_basepoint]
  have hL : (nConnectedCoverMap (j + 1) φ hφ ≫ whiteheadStepProj j X x).hom =
      MappingPathFiber.map φ.hom (postnikovMap (j + 1) φ hφ ≫ postnikovStepProj j X x).hom
        hsq1 hbp1 := by
    ext p : 2
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply, whiteheadStepProj, nConnectedCoverMap,
      TopCat.hom_ofHom, MappingPathFiber.map_val]
    rfl
  have hR : (whiteheadStepProj j X x ≫ nConnectedCoverMap j φ hφ).hom =
      MappingPathFiber.map φ.hom (postnikovStepProj j X x ≫ postnikovMap j φ hφ).hom hsq2 hbp2 := by
    ext p : 2
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply, whiteheadStepProj, nConnectedCoverMap,
      TopCat.hom_ofHom, MappingPathFiber.map_val]
    rfl
  rw [hL, hR]
  exact ⟨MappingPathFiber.mapHomotopy (ContinuousMap.Homotopy.refl φ.hom) H.toHomotopy
    (fun t z ↦ (H.eq_fst t ⟨z, rfl⟩).trans (ContinuousMap.congr_fun hsq1 z))
    (fun t ↦ (H.eq_fst t ⟨x, rfl⟩).trans hbp1)⟩

end CoverMaps
/-- On integral singular homology, `nConnectedCoverMap` strictly intertwines `whiteheadStepProj`. -/
theorem singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap (j d : ℕ)
    {X : TopCat.{0}} [T2Space X] [PathConnectedSpace X] {x : X} (φ : X ⟶ X) (hφ : φ x = x) :
    (singularHomologyIntMap d (whiteheadStepProj j X x)).comp
        (singularHomologyIntMap d (nConnectedCoverMap (j + 1) φ hφ)) =
      (singularHomologyIntMap d (nConnectedCoverMap j φ hφ)).comp
        (singularHomologyIntMap d (whiteheadStepProj j X x)) := by
  rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp]
  exact singularHomologyIntMap_congr_homotopic d
    (nConnectedCoverMap_comp_whiteheadStepProj_homotopic j φ hφ)
/-- On integral singular homology, `nConnectedCoverMap` intertwines `nConnectedCoverProj`. -/
theorem singularHomologyIntMap_nConnectedCoverProj_comp_nConnectedCoverMap (j d : ℕ)
    {X : TopCat.{0}} [T2Space X] {x : X} (φ : X ⟶ X) (hφ : φ x = x) :
    (singularHomologyIntMap d (nConnectedCoverProj j X x)).comp
        (singularHomologyIntMap d (nConnectedCoverMap j φ hφ)) =
      (singularHomologyIntMap d φ).comp (singularHomologyIntMap d (nConnectedCoverProj j X x)) := by
  rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp, nConnectedCoverMap_comp_proj]
/-- On integral singular homology, `nConnectedCoverMap` intertwines `whiteheadTowerProjFromOne`. -/
theorem singularHomologyIntMap_whiteheadTowerProjFromOne_comp_nConnectedCoverMap :
    ∀ (m d : ℕ) {X : TopCat.{0}} [T2Space X] [PathConnectedSpace X] {x : X}
      (φ : X ⟶ X) (hφ : φ x = x),
      (singularHomologyIntMap d (whiteheadTowerProjFromOne m X x)).comp
          (singularHomologyIntMap d (nConnectedCoverMap (m + 1) φ hφ)) =
        (singularHomologyIntMap d (nConnectedCoverMap 1 φ hφ)).comp
          (singularHomologyIntMap d (whiteheadTowerProjFromOne m X x))
  | 0, _, _, _, _, _, _, _ => by simp [whiteheadTowerProjFromOne]
  | m + 1, d, _, _, _, _, φ, hφ => by
    rw [whiteheadTowerProjFromOne, singularHomologyIntMap_comp, LinearMap.comp_assoc,
      singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap (m + 1) d φ hφ,
      ← LinearMap.comp_assoc,
      singularHomologyIntMap_whiteheadTowerProjFromOne_comp_nConnectedCoverMap m d φ hφ,
      LinearMap.comp_assoc]
/-- Canonical lift of the H-space `k`-th power map `[k] : X ⟶ X` to `nConnectedCover j X e`. -/
def powerMapCover {X : TopCat.{u}} [T2Space X] (H : HomotopyCommHSpace X) (j k : ℕ) :
    nConnectedCover j X H.basepoint ⟶ nConnectedCover j X H.basepoint :=
  nConnectedCoverMap j (H.powerMap k) (H.powerMap_basepoint k)
/-- `powerMapCover H j k` fixes the connected-cover basepoint strictly. -/
@[simp] theorem powerMapCover_basepoint {X : TopCat.{u}} [T2Space X] (H : HomotopyCommHSpace X)
    (j k : ℕ) :
    powerMapCover H j k (nConnectedCoverBasepoint j X H.basepoint) =
      nConnectedCoverBasepoint j X H.basepoint :=
  nConnectedCoverMap_basepoint j (H.powerMap k) (H.powerMap_basepoint k)
/-- **Power-Map Action on Connected-Cover Homotopy Groups.** `powerMapCover H j k` acts as
`a ↦ a ^ k` on `π_d(X⟨j⟩)` for `d > j`. -/
theorem homotopyGroupMap_powerMapCover {X : TopCat.{u}} [T2Space X] (H : HomotopyCommHSpace X)
    {j d : ℕ} [NeZero d] (hd : j < d) (k : ℕ)
    (a : π_ d (nConnectedCover j X H.basepoint) (nConnectedCoverBasepoint j X H.basepoint)) :
    HomotopyGroup.map (powerMapCover H j k).hom (powerMapCover_basepoint H j k) a = a ^ k := by
  apply (nConnectedCoverHomotopyGroupMulEquiv j X H.basepoint d hd).injective
  rw [map_pow, nConnectedCoverHomotopyGroupMulEquiv_apply,
    nConnectedCoverHomotopyGroupMulEquiv_apply, ← H.homotopyGroupMap_powerMap k,
    HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom
    (nConnectedCoverMap_comp_proj j (H.powerMap k) (H.powerMap_basepoint k))) _ _ a
/-- **Bottom Homology Weight-1 Action on Connected Covers.** `powerMapCover H (i+1) k` acts as
multiplication by `k` on `H_{i+2}(X⟨i + 1⟩; ℤ)`. -/
theorem singularHomologyIntMap_powerMapCover_bottom {X : TopCat.{0}} [T2Space X]
    [PathConnectedSpace X] (H : HomotopyCommHSpace X) (i k : ℕ) :
    singularHomologyIntMap (i + 2) (powerMapCover H (i + 1) k) =
      (k : ℤ) • (LinearMap.id : Module.End ℤ
        (singularHomologyInt (i + 2) (nConnectedCover (i + 1) X H.basepoint))) := by
  let C := nConnectedCover (i + 1) X H.basepoint
  let c₀ := nConnectedCoverBasepoint (i + 1) X H.basepoint
  let eH := HomotopyGroup.hurewiczAddEquiv (X := C) (x := c₀) (n := i) fun _ hr ↦
    subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (i + 1) X H.basepoint _
      (by omega)
  ext y
  obtain ⟨a, rfl⟩ := eH.surjective y
  induction a using Additive.rec with | ofMul a =>
    change singularHomologyIntMap (i + 2) (powerMapCover H (i + 1) k) (eH (Additive.ofMul a)) =
      (k : ℤ) • (eH (Additive.ofMul a))
    rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom, singularHomologyIntMap_eq]
    have hnat : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (i + 2)).obj (ModuleCat.of ℤ ℤ)).map
          (powerMapCover H (i + 1) k)).hom (HomotopyGroup.hurewiczIntHom C c₀ (i + 1)
            (Additive.ofMul a)) =
        HomotopyGroup.hurewiczIntHom C c₀ (i + 1) (Additive.ofMul (HomotopyGroup.map
          (powerMapCover H (i + 1) k).hom (powerMapCover_basepoint H (i + 1) k) a)) :=
      (HomotopyGroup.hurewiczIntHom_map (powerMapCover H (i + 1) k).hom
        (powerMapCover_basepoint H (i + 1) k) (n := i + 1) a).symm
    rw [hnat, homotopyGroupMap_powerMapCover H (by omega) k a,
      show Additive.ofMul (a ^ k) = (k : ℤ) • Additive.ofMul a from (natCast_zsmul _ k).symm,
      map_zsmul]

/-! ### 3. Equivariant Homological Spectral Sequences and Single-Step Edge Kernel Criterion -/

/-- The `ℤ`-linear endomorphism of a `ℤ[X]`-module given by multiplication by `X`. -/
def polyXEnd {M : Type u} [AddCommGroup M] [Module (Polynomial ℤ) M] : Module.End ℤ M where
  toFun x := (Polynomial.X : Polynomial ℤ) • x
  map_add' x y := smul_add _ x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have hc : ∀ (z : ℤ) (v : M), z • v = (Polynomial.C z : Polynomial ℤ) • v := fun z v ↦ by
      rw [show (Polynomial.C z : Polynomial ℤ) = (z : Polynomial ℤ) from map_intCast _ z,
        Int.cast_smul_eq_zsmul]
    rw [hc c x, hc c ((Polynomial.X : Polynomial ℤ) • x), smul_smul, smul_smul, mul_comm]
/-- Evaluating any `P ∈ ℤ[X]` at `polyXEnd` recovers scalar multiplication by `P`. -/
theorem aeval_polyXEnd {M : Type u} [AddCommGroup M] [Module (Polynomial ℤ) M]
    (P : Polynomial ℤ) (x : M) : Polynomial.aeval (polyXEnd (M := M)) P x = P • x := by
  have hpow : ∀ (r : ℕ) (y : M), ((polyXEnd (M := M)) ^ r) y =
      (Polynomial.X ^ r : Polynomial ℤ) • y :=
    Nat.rec (fun _ ↦ by simp) fun r ih y ↦
      (by rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, mul_smul]
          rfl)
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial d c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, hpow, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul,
      show (Polynomial.C c : Polynomial ℤ) = (c : Polynomial ℤ) from map_intCast _ c,
      Int.cast_smul_eq_zsmul]
/-- `isKilledByPolyPower (weightPoly k a b)` on a `ℤ[X]`-module coincides with `HasWeightRange`. -/
theorem isKilledByPolyPower_iff_hasWeightRange (M : ModuleCat.{u} (Polynomial ℤ))
    (k : ℤ) (a b : ℕ) :
    isKilledByPolyPower (weightPoly k a b) M ↔ HasWeightRange (polyXEnd (M := M)) k a b :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun x ↦ by simpa only [← map_pow, aeval_polyXEnd] using hm x⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, fun x ↦ by simpa only [← map_pow, aeval_polyXEnd] using hm x⟩⟩
/-- Package a `ℤ`-module `A` with endomorphism `ψ` as an object of `ModuleCat (Polynomial ℤ)`. -/
abbrev aevalModuleObj {A : Type u} [AddCommGroup A] [Module ℤ A] (ψ : Module.End ℤ A) :
    ModuleCat.{u} (Polynomial ℤ) :=
  ModuleCat.of (Polynomial ℤ) (Module.AEval' ψ)
private theorem aeval_of_symm_smul {A : Type u} [AddCommGroup A] [Module ℤ A] (ψ : Module.End ℤ A)
    (P : Polynomial ℤ) (x : Module.AEval' ψ) :
    (Module.AEval'.of ψ).symm (P • x) = Polynomial.aeval ψ P ((Module.AEval'.of ψ).symm x) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  have hpow : ∀ (r : ℕ) (y : Module.AEval' ψ), (Module.AEval'.of ψ).symm
      ((Polynomial.X ^ r : Polynomial ℤ) • y) = (ψ ^ r) ((Module.AEval'.of ψ).symm y) :=
    Nat.rec (fun _ ↦ by simp) fun r ih y ↦
      (by rw [pow_succ', pow_succ', mul_smul, Module.AEval'.of_symm_X_smul, ih]
          rfl)
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [add_smul, map_add, LinearMap.add_apply, hp, hq]
  | monomial d c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, Module.AEval.C_smul,
      map_smul, hpow]
/-- Package an equivariant `ℤ`-linear map `f : A →ₗ[ℤ] B` as a `ModuleCat (Polynomial ℤ)` map. -/
@[expose]
def aevalModuleHom {A B : Type u} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} (f : A →ₗ[ℤ] B)
    (hf : f.comp ψA = ψB.comp f) : aevalModuleObj ψA ⟶ aevalModuleObj ψB :=
  ModuleCat.ofHom
    { toFun := fun x ↦ Module.AEval'.of ψB (f ((Module.AEval'.of ψA).symm x))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun P x ↦ by
        apply (Module.AEval'.of ψB).symm.injective
        simp only [LinearEquiv.symm_apply_apply, RingHom.id_apply]
        rw [aeval_of_symm_smul ψA, aeval_of_symm_smul ψB, LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun (comp_aeval_eq_aeval_comp f hf P)
          ((Module.AEval'.of ψA).symm x) }
/-- If `ker (aevalModuleHom f hf)` lies in `isKilledByPolyPower (higherWeightPoly k n)`, then
`restrictKer f hf` satisfies `HasPowerWeightAnnihilation`. -/
theorem hasPowerWeightAnnihilation_ker_of_isKilledByPolyPower {A B : Type u} [AddCommGroup A]
    [Module ℤ A] [AddCommGroup B] [Module ℤ B] {ψA : Module.End ℤ A} {ψB : Module.End ℤ B}
    (f : A →ₗ[ℤ] B) (hf : f.comp ψA = ψB.comp f) {k : ℤ} {n : ℕ}
    (hker : isKilledByPolyPower (higherWeightPoly k n)
      (ModuleCat.of (Polynomial ℤ) (LinearMap.ker (aevalModuleHom f hf).hom))) :
    HasPowerWeightAnnihilation (restrictKer f hf) k n :=
  let ⟨m, hm⟩ := hker
  ⟨m, fun x ↦ Subtype.ext (by
    let y : LinearMap.ker (aevalModuleHom f hf).hom := ⟨Module.AEval'.of ψA x.1, by
      change (Module.AEval'.of ψB) (f x.1) = 0
      rw [LinearMap.mem_ker.mp x.2, map_zero]⟩
    have hy := congrArg (fun z ↦ (Module.AEval'.of ψA).symm z.1) (hm y)
    simp only [Submodule.coe_smul, ZeroMemClass.coe_zero, map_zero] at hy
    rw [aeval_of_symm_smul ψA, LinearEquiv.symm_apply_apply] at hy
    have hcomp := LinearMap.congr_fun (comp_aeval_eq_aeval_comp (ψA := restrictKer f hf) (ψB := ψA)
      (kerValHom f) (LinearMap.ext fun w ↦ restrictKer_coe f hf w) ((higherWeightPoly k n) ^ m)) x
    rw [← map_pow]
    exact hcomp.trans hy)⟩
/-- Page-`r` complex shape `d_r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}`. -/
@[expose] def homologicalSSShape (r : ℤ) : ComplexShape (ℤ × ℤ) :=
  ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)
/-- **First-Quadrant Fiber-Edge Kernel Annihilation.** Incoming sources in `isKilledByPolyPower P`
yield an epimorphism `E^2_{0, n} ↠ E^{r'}_{0, n}` with kernel in `isKilledByPolyPower P`. -/
theorem homologicalSpectralSequence_fiberEdge_ker_isKilledByPolyPower
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) homologicalSSShape 2) (P : Polynomial ℤ)
    (hQ1 : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2 le_rfl).X (p, q)))
    (n : ℕ) (r' : ℤ) (hr' : 2 ≤ r')
    (hin : ∀ s : ℤ, 2 ≤ s → s < r' →
      isKilledByPolyPower P ((E.page 2 le_rfl).X (s, (n : ℤ) - s + 1))) :
    ∃ π : (E.page 2 le_rfl).X (0, n) ⟶ (E.page r' hr').X (0, n),
      Epi π ∧ isKilledByPolyPower P (ModuleCat.of (Polynomial ℤ) (LinearMap.ker π.hom)) := by
  refine spectralSequence_edge_ker_isKilledByPolyPower E P le_rfl (0, n) r' hr'
    (fun s hs _ ↦ ?_) (fun s hs hlt hrel ↦ ?_)
  · by_cases hrel : (homologicalSSShape s).Rel (0, n) ((homologicalSSShape s).next (0, n))
    · have hnext : ((homologicalSSShape s).next (0, n)).1 < 0 := by
        simp only [homologicalSSShape, ComplexShape.up'_Rel, Prod.ext_iff, Prod.fst_add,
          Prod.snd_add] at hrel ⊢
        omega
      exact (E.prop_page_X_of_le IsZero le_rfl (hQ1 _ _ (Or.inl hnext)) s hs).eq_of_tgt _ _
    · exact (E.page s hs).shape _ _ hrel
  · rw [show (homologicalSSShape s).prev (0, n) = (s, (n : ℤ) - s + 1) by
      dsimp only [homologicalSSShape] at hrel ⊢
      rw [ComplexShape.up'_Rel, Prod.ext_iff] at hrel
      dsimp at hrel
      exact Prod.ext (by omega) (by omega)]
    exact hin s hs hlt
/-- **Equivariant First-Quadrant Homological Spectral Sequence with Base-Edge Convergence.** -/
structure EquivariantBaseEdgeSS (n : ℕ) {A B : ModuleCat.{u} (Polynomial ℤ)} (π : A ⟶ B) where
  /-- The homological spectral sequence starting at page `E^2`. -/
  ss : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) homologicalSSShape 2
  /-- First-quadrant vanishing on the `E^2` page. -/
  firstQuadrant : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((ss.page 2 le_rfl).X (p, q))
  /-- Stabilization page `rInf ≥ 2`. -/
  rInf : ℤ
  /-- The stabilization page is at least `2`. -/
  two_le_rInf : 2 ≤ rInf
  /-- Ascending `ℤ[X]`-submodule filtration of `A` (`F 0 = ⊥`, `F (n + 1) = ⊤`). -/
  filtration : ℕ → Submodule (Polynomial ℤ) A
  /-- Filtration starts at `⊥`. -/
  filtration_zero : filtration 0 = ⊥
  /-- Filtration is monotone along `0, …, n`. -/
  filtration_mono : ∀ p ≤ n, filtration p ≤ filtration (p + 1)
  /-- Filtration exhausts `A` at `n + 1`. -/
  filtration_top : filtration (n + 1) = ⊤
  /-- Off-bottom-row graded piece identifications `F (p + 1) / F p ↪ E^{rInf}_{p, n - p}`. -/
  gradedQuotIso : ∀ p < n,
    ∃ (q : ModuleCat.of (Polynomial ℤ) (filtration (p + 1)) ⟶
        (ss.page rInf two_le_rInf).X (p, (n : ℤ) - p)),
      ∀ x : filtration (p + 1), q x = 0 → (x : A) ∈ filtration p
  /-- Base-edge factorization `π` through `E^{rInf}_{n, 0} ↪ E^2_{n, 0} ≅ B` with kernel `F n`. -/
  edgeFactor : ∃ (edgeTop : A ⟶ (ss.page rInf two_le_rInf).X (n, 0))
      (edgeMono : (ss.page rInf two_le_rInf).X (n, 0) ⟶ (ss.page 2 le_rfl).X (n, 0))
      (baseIso : (ss.page 2 le_rfl).X (n, 0) ≅ B),
      Mono edgeMono ∧ π = edgeTop ≫ edgeMono ≫ baseIso.hom ∧
      LinearMap.ker edgeTop.hom = filtration n
/-- **Base-Edge Kernel Identification.** In any `EquivariantBaseEdgeSS`, `ker π = F n`. -/
theorem EquivariantBaseEdgeSS.ker_eq_filtration {n : ℕ} {A B : ModuleCat.{u} (Polynomial ℤ)}
    {π : A ⟶ B} (S : EquivariantBaseEdgeSS n π) : LinearMap.ker π.hom = S.filtration n := by
  obtain ⟨edgeTop, edgeMono, baseIso, hmono, hfac, hker⟩ := S.edgeFactor
  have hinj1 := (ModuleCat.mono_iff_injective edgeMono).1 hmono
  have hinj2 := (ModuleCat.mono_iff_injective baseIso.hom).1 inferInstance
  rw [← hker]
  ext x
  simp only [LinearMap.mem_ker, hfac, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact ⟨fun hx ↦ hinj1 (hinj2 (hx.trans (map_zero _).symm) |>.trans (map_zero _).symm),
    fun hx ↦ by rw [hx, map_zero, map_zero]⟩
/-- **Single-Step Homological Spectral-Sequence Edge Kernel Annihilation.** Off-bottom-row `E²`
annihilation by `higherWeightPoly k d` implies `ker π` is killed by a power of it. -/
theorem homologicalSpectralSequence_baseEdge_ker_isKilledByPolyPower {n d : ℕ} {k : ℤ}
    {A B : ModuleCat.{u} (Polynomial ℤ)} {π : A ⟶ B} (S : EquivariantBaseEdgeSS n π)
    (hE2 : ∀ p < n,
      isKilledByPolyPower (higherWeightPoly k d) ((S.ss.page 2 le_rfl).X (p, (n : ℤ) - p))) :
    isKilledByPolyPower (higherWeightPoly k d)
      (ModuleCat.of (Polynomial ℤ) (LinearMap.ker π.hom)) := by
  have hpw : HasPowerWeightAnnihilation (polyXEnd (M := LinearMap.ker π.hom)) k d :=
    HasPowerWeightAnnihilation.of_filtration (polyXEnd (M := LinearMap.ker π.hom)) k d n
      (fun p ↦ ((S.filtration p).restrictScalars ℤ).comap
        ((Submodule.subtype (LinearMap.ker π.hom)).restrictScalars ℤ))
      (Submodule.ext fun x ↦ by simp [S.filtration_zero])
      (Submodule.ext fun x ↦ by simp [← S.ker_eq_filtration, x.2])
      fun p hp ↦ by
        obtain ⟨m, hm⟩ := spectralSequence_page_isKilledByPolyPower_of_le S.ss k d le_rfl
          (hE2 p hp) S.rInf S.two_le_rInf
        obtain ⟨q, hq⟩ := S.gradedQuotIso p hp
        refine ⟨m, fun x hx ↦ ?_⟩
        change (((Polynomial.aeval (polyXEnd (M := LinearMap.ker π.hom))
          (higherWeightPoly k d)) ^ m) x : A) ∈ S.filtration p
        rw [← map_pow, aeval_polyXEnd]
        exact hq ⟨((higherWeightPoly k d) ^ m) • x.1, (S.filtration (p + 1)).smul_mem _ hx⟩
          (by rw [show (⟨((higherWeightPoly k d) ^ m) • x.1, _⟩ : S.filtration (p + 1)) =
            ((higherWeightPoly k d) ^ m) • (⟨x.1, hx⟩ : S.filtration (p + 1)) from rfl,
            map_smul, hm])
  rw [← weightPoly_two_succ, isKilledByPolyPower_iff_hasWeightRange]
  exact (hasWeightRange_two_succ_iff _ _ _ _).mpr hpw
private def homologyCast {X : TopCat.{0}} (x : X) (d : ℕ) {a b : ℕ} :
    a = b → singularHomologyInt d (nConnectedCover a X x) ≃ₗ[ℤ]
      singularHomologyInt d (nConnectedCover b X x)
  | rfl => LinearEquiv.refl ℤ _
private theorem homologyCast_comm {X : TopCat.{0}} [T2Space X] (H : HomotopyCommHSpace X)
    (d k : ℕ) {a b : ℕ} : (h : a = b) →
    (homologyCast H.basepoint d h).toLinearMap.comp
        (singularHomologyIntMap d (powerMapCover H a k)) =
      (singularHomologyIntMap d (powerMapCover H b k)).comp
        (homologyCast H.basepoint d h).toLinearMap
  | rfl => rfl

section TowerInduction
variable {X : TopCat.{0}} [T2Space X] [PathConnectedSpace X]
/-- The lifted `[k]_*` endomorphism restricted to `ker(H_{m+2}(whiteheadStepProj j))`. -/
abbrev whiteheadStepKerEnd (H : HomotopyCommHSpace X) (m j k : ℕ) :=
  restrictKer (singularHomologyIntMap (m + 2) (whiteheadStepProj j X H.basepoint))
    (singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap j (m + 2)
      (H.powerMap k) (H.powerMap_basepoint k))
/-- **Single Whitehead Step Power-Weight Criterion.** -/
theorem whiteheadStep_ker_hasPowerWeightAnnihilation_of_serreSS (H : HomotopyCommHSpace X)
    (m j k : ℕ)
    (S : EquivariantBaseEdgeSS (m + 2)
      (aevalModuleHom (singularHomologyIntMap (m + 2) (whiteheadStepProj j X H.basepoint))
        (singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap j (m + 2) (H.powerMap k)
          (H.powerMap_basepoint k))))
    (hE2 : ∀ p < m + 2, isKilledByPolyPower (higherWeightPoly k (m + 2))
      ((S.ss.page 2 le_rfl).X (p, (m + 2 : ℤ) - p))) :
    HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j k) k (m + 2) :=
  hasPowerWeightAnnihilation_ker_of_isKilledByPolyPower _ _
    (homologicalSpectralSequence_baseEdge_ker_isKilledByPolyPower S hE2)
/-- **UCT-Factored Single Whitehead Step Criterion.** Combines fiber weights `[2, m + 3]` on
`E²_{0, m+2}` with UCT decompositions of `E²_{p, m+2-p}` (`1 ≤ p < m + 2`). -/
theorem whiteheadStep_ker_hasPowerWeightAnnihilation_of_uct (H : HomotopyCommHSpace X) (m j k : ℕ)
    (S : EquivariantBaseEdgeSS (m + 2)
      (aevalModuleHom (singularHomologyIntMap (m + 2) (whiteheadStepProj j X H.basepoint))
        (singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap j (m + 2) (H.powerMap k)
          (H.powerMap_basepoint k))))
    (hfib : HasWeightRange (polyXEnd (M := (S.ss.page 2 le_rfl).X (0, (m + 2 : ℤ)))) k 2 (m + 3))
    (huct : ∀ p, 1 ≤ p → p < m + 2 →
      ∃ (Bp Bprev Fq : ModuleCat.{0} ℤ) (fB : Bp ⟶ Bp) (fBprev : Bprev ⟶ Bprev) (gF : Fq ⟶ Fq)
        (ι : (Bp ⊗ Fq) ⟶ ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (p, (m + 2 : ℤ) - p)))
        (π : ModuleCat.of ℤ ((S.ss.page 2 le_rfl).X (p, (m + 2 : ℤ) - p)) ⟶
          (((Tor (ModuleCat.{0} ℤ) 1).obj Bprev).obj Fq)),
        Function.Exact ι.hom π.hom ∧ ι.hom.comp (fB ⊗ₘ gF).hom = (polyXEnd (M := _)).comp ι.hom ∧
        π.hom.comp (polyXEnd (M := _)) = (torEnd 1 fBprev gF).comp π.hom ∧
        HasWeightRange fB.hom k 1 p ∧ HasWeightRange gF.hom k 1 (m + 2 - p) ∧
        (Subsingleton (((Tor (ModuleCat.{0} ℤ) 1).obj Bprev).obj Fq) ∨
          HasWeightRange fBprev.hom k 1 (p - 1))) :
    HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j k) k (m + 2) := by
  refine whiteheadStep_ker_hasPowerWeightAnnihilation_of_serreSS H m j k S fun p hp ↦ ?_
  rw [← weightPoly_two_succ, isKilledByPolyPower_iff_hasWeightRange]
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · simpa only [Nat.cast_zero, sub_zero] using hfib
  · obtain ⟨_, _, _, _, _, _, ι, π, hex, hι, hπ, hBp, hFq, hprev⟩ := huct p hpos hp
    exact (hasWeightRange_of_uct_shortExact ι π hex hι hπ (Nat.sub_le p 1) hBp hFq hprev).mono
      le_rfl (by omega)

/-! ### 4. Full Whitehead Tower Induction Theorem and Top-Level Hurewicz Corollaries -/

private def stepMapEq (x : X) (d : ℕ) {a b : ℕ} (ha : a = b + 1) :
    singularHomologyInt d (nConnectedCover a X x) →ₗ[ℤ]
      singularHomologyInt d (nConnectedCover b X x) := by
  subst ha
  exact singularHomologyIntMap d (whiteheadStepProj b X x)
private theorem stepMapEq_comm (H : HomotopyCommHSpace X) (d k : ℕ) {a b : ℕ} (ha : a = b + 1) :
    (stepMapEq H.basepoint d ha).comp (singularHomologyIntMap d (powerMapCover H a k)) =
      (singularHomologyIntMap d (powerMapCover H b k)).comp (stepMapEq H.basepoint d ha) := by
  subst ha
  exact singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap b d
    (H.powerMap k) (H.powerMap_basepoint k)
private theorem stepMapEq_ker_ann (H : HomotopyCommHSpace X) (m k : ℕ) {a b : ℕ} (ha : a = b + 1)
    {f : singularHomologyInt (m + 2) (nConnectedCover a X H.basepoint) →ₗ[ℤ]
      singularHomologyInt (m + 2) (nConnectedCover b X H.basepoint)}
    (hfeq : f = stepMapEq H.basepoint (m + 2) ha)
    (hf : f.comp (singularHomologyIntMap (m + 2) (powerMapCover H a k)) =
      (singularHomologyIntMap (m + 2) (powerMapCover H b k)).comp f)
    (h : HasPowerWeightAnnihilation (whiteheadStepKerEnd H m b k) k (m + 2)) :
    HasPowerWeightAnnihilation (restrictKer f hf) k (m + 2) := by
  subst hfeq
  subst ha
  exact h
/-- **Whitehead Exact-Chain Annihilation** via `ker_comp_hasPowerWeightAnnihilation_of_exactChain`
on `H_{m+2}(X⟨m+1⟩; ℤ) → … → H_{m+2}(X⟨1⟩; ℤ)`. -/
theorem exists_whiteheadExactChain_ker_annihilation (H : HomotopyCommHSpace X) (m k : ℕ)
    (hsteps : ∀ j, 1 ≤ j → j ≤ m →
      HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j k) k (m + 2)) :
    ∃ (comp : singularHomologyInt (m + 2) (nConnectedCover (m + 1) X H.basepoint) →ₗ[ℤ]
        singularHomologyInt (m + 2) (nConnectedCover 1 X H.basepoint)),
      comp.comp (singularHomologyIntMap (m + 2) (powerMapCover H (m + 1) k)) =
        (singularHomologyIntMap (m + 2) (powerMapCover H 1 k)).comp comp ∧
      ∃ e : ℕ, ∀ x ∈ LinearMap.ker comp,
        ((Polynomial.aeval (singularHomologyIntMap (m + 2) (powerMapCover H (m + 1) k))
          (higherWeightPoly k (m + 2))) ^ e) x = 0 := by
  let A i := singularHomologyInt (m + 2) (nConnectedCover (m - i + 1) X H.basepoint)
  let ψ i := singularHomologyIntMap (m + 2) (powerMapCover H (m - i + 1) k)
  let stepMap : ∀ i, A i →ₗ[ℤ] A (i + 1) := fun i ↦
    if h : i < m then stepMapEq H.basepoint (m + 2) (by omega) else 0
  have hstep_comm : ∀ i < m, (stepMap i).comp (ψ i) = (ψ (i + 1)).comp (stepMap i) := fun i hi ↦ by
    simpa only [stepMap, hi, ↓reduceDIte] using stepMapEq_comm H (m + 2) k (by omega)
  let D i := LinearMap.ker (stepMap i)
  let ψD : ∀ i, Module.End ℤ (D i) := fun i ↦
    if h : i < m then restrictKer (stepMap i) (hstep_comm i h) else 0
  obtain ⟨comp, hcomp, e, he⟩ := ker_comp_hasPowerWeightAnnihilation_of_exactChain (fun i ↦ A i) ψ
    stepMap hstep_comm (fun i ↦ D i) ψD (fun i ↦ kerValHom (stepMap i))
    (fun i hi ↦ LinearMap.ext fun x ↦ by
      simp only [ψD, LinearMap.comp_apply, hi, ↓reduceDIte]
      exact restrictKer_coe (stepMap i) (hstep_comm i hi) x)
    (fun _ _ x hx ↦ ⟨⟨x, hx⟩, rfl⟩) k (m + 2)
    (fun i hi ↦ by
      simpa only [ψD, hi, ↓reduceDIte] using stepMapEq_ker_ann H m k
        (by omega) (by simp [stepMap, hi]) (hstep_comm i hi)
        (hsteps (m - (i + 1) + 1) (by omega) (by omega)))
  let em := homologyCast H.basepoint (m + 2) (by omega : m - m + 1 = 1)
  exact ⟨em.toLinearMap.comp comp, by
    change (em.toLinearMap.comp comp).comp (ψ 0) = _
    rw [LinearMap.comp_assoc, hcomp, ← LinearMap.comp_assoc, homologyCast_comm,
      LinearMap.comp_assoc],
    e, fun x hx ↦ he x (em.injective ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm))⟩
/-- **Whitehead Tower Chain Annihilation.** Step annihilation for `1 ≤ j ≤ m` implies weight-1
power-weight annihilation on `ker(H_{m+2}(whiteheadTowerProjFromOne m))`. -/
theorem ker_whiteheadTowerProjFromOne_hasPowerWeightAnnihilation (H : HomotopyCommHSpace X)
    (m k : ℕ)
    (hsteps : ∀ j, 1 ≤ j → j ≤ m →
      HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j k) k (m + 2)) :
    HasPowerWeightAnnihilation
      ((k : ℤ) • (LinearMap.id : Module.End ℤ
        (LinearMap.ker (singularHomologyIntMap (m + 2)
          (whiteheadTowerProjFromOne m X H.basepoint)))))
      k (m + 2) := by
  let w d := singularHomologyIntMap (m + 2) (whiteheadTowerProjFromOne d X H.basepoint)
  let hw d := singularHomologyIntMap_whiteheadTowerProjFromOne_comp_nConnectedCoverMap d (m + 2)
    (H.powerMap k) (H.powerMap_basepoint k)
  have hstep_ind : ∀ d ≤ m, HasPowerWeightAnnihilation (restrictKer (w d) (hw d)) k (m + 2) :=
    Nat.rec (fun _ ↦ ⟨0, fun x ↦ Subtype.ext (by
        have hx : x.1 = 0 := by simpa [w, whiteheadTowerProjFromOne] using LinearMap.mem_ker.mp x.2
        simp [hx])⟩)
      fun d ih hd ↦
      let s := singularHomologyIntMap (m + 2) (whiteheadStepProj (d + 1) X H.basepoint)
      have hct : w (d + 1) = (w d).comp s := by
        simp only [w, s, whiteheadTowerProjFromOne, singularHomologyIntMap_comp]
      let ι : LinearMap.ker s →ₗ[ℤ] LinearMap.ker (w (d + 1)) :=
        { toFun := fun x ↦ ⟨x.1, by rw [LinearMap.mem_ker, hct, LinearMap.comp_apply,
            LinearMap.mem_ker.mp x.2, map_zero]⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let π : LinearMap.ker (w (d + 1)) →ₗ[ℤ] LinearMap.ker (w d) :=
        { toFun := fun x ↦ ⟨s x.1, (LinearMap.congr_fun hct x.1).symm.trans x.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (s.map_add _ _)
          map_smul' := fun c x ↦ Subtype.ext (map_zsmul s c x.1) }
      HasPowerWeightAnnihilation.of_exact ι π (fun x ↦
          ⟨fun hx ↦ ⟨⟨x.1, congrArg Subtype.val hx⟩, Subtype.ext rfl⟩,
            fun ⟨y, hy⟩ ↦ hy ▸ Subtype.ext (LinearMap.mem_ker.mp y.2)⟩)
        (LinearMap.ext fun _ ↦ Subtype.ext rfl)
        (LinearMap.ext fun x ↦ Subtype.ext (by
          change s (restrictKer (w (d + 1)) (hw (d + 1)) x).1 = (restrictKer (w d) (hw d) (π x)).1
          rw [restrictKer_coe, restrictKer_coe]
          exact LinearMap.congr_fun
            (singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap (d + 1) (m + 2)
              (H.powerMap k) (H.powerMap_basepoint k)) x.1))
        (hsteps (d + 1) (by omega) (by omega)) (ih (Nat.le_of_succ_le hd))
  have hm := hstep_ind m le_rfl
  rwa [show restrictKer (w m) (hw m) = (k : ℤ) • (LinearMap.id : Module.End ℤ (LinearMap.ker (w m)))
    from LinearMap.ext fun x ↦ Subtype.ext (by
      rw [restrictKer_coe]
      exact LinearMap.congr_fun (singularHomologyIntMap_powerMapCover_bottom H m k) x.1)] at hm
/-- **Full Whitehead Tower Power-Weight Induction Theorem.** Step annihilation for `1 ≤ j ≤ m`
directly implies power-weight annihilation on `ker(H_{m+2}(nConnectedCoverProj (m + 1)))`. -/
theorem ker_nConnectedCoverProj_hasPowerWeightAnnihilation_of_whiteheadSteps
    (H : HomotopyCommHSpace X) (hπ₁ : Subsingleton (π_ 1 X H.basepoint)) (m k : ℕ)
    (hsteps : ∀ j, 1 ≤ j → j ≤ m →
      HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j k) k (m + 2)) :
    HasPowerWeightAnnihilation
      ((k : ℤ) • (LinearMap.id : Module.End ℤ
        (LinearMap.ker (singularHomologyIntMap (m + 2)
          (nConnectedCoverProj (m + 1) X H.basepoint)))))
      k (m + 2) :=
  let hker := ker_nConnectedCoverProj_eq_ker_whiteheadTowerProjFromOne X H.basepoint hπ₁ m (m + 2)
  (ker_whiteheadTowerProjFromOne_hasPowerWeightAnnihilation H m k hsteps).of_surjective
    { toFun := fun x ↦ ⟨x.1, hker.symm.le x.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun y ↦ ⟨⟨y.1, hker.le y.2⟩, rfl⟩) (LinearMap.ext fun _ ↦ rfl)
/-- **Hurewicz-Kernel Power-Weight Induction Theorem.** Transports power-weight annihilation from
`ker(H_{m+2}(nConnectedCoverProj (m + 1)))` to `ker(hurewiczIntLinearMap)` via
`kerHurewiczEquivKerCoverProj`. -/
theorem ker_hurewiczIntLinearMap_hasPowerWeightAnnihilation_of_whiteheadSteps
    (H : HomotopyCommHSpace X) (hπ₁ : Subsingleton (π_ 1 X H.basepoint)) (m k : ℕ)
    (hsteps : ∀ j, 1 ≤ j → j ≤ m →
      HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j k) k (m + 2)) :
    HasPowerWeightAnnihilation
      ((k : ℤ) • (LinearMap.id : Module.End ℤ
        (LinearMap.ker (hurewiczIntLinearMap X H.basepoint m))))
      k (m + 2) :=
  (ker_nConnectedCoverProj_hasPowerWeightAnnihilation_of_whiteheadSteps H hπ₁ m k
    hsteps).of_surjective
    (kerHurewiczEquivKerCoverProj X H.basepoint m).symm.toLinearMap
    (kerHurewiczEquivKerCoverProj X H.basepoint m).symm.surjective
    (LinearMap.ext fun x ↦ (kerHurewiczEquivKerCoverProj X H.basepoint m).symm.map_smul (k : ℤ) x)
/-- **End-to-End Serre Spectral Sequence Whitehead Tower Theorem.** -/
theorem ker_nConnectedCoverProj_hasPowerWeightAnnihilation_of_serreSS
    (H : HomotopyCommHSpace X) (hπ₁ : Subsingleton (π_ 1 X H.basepoint)) (m k : ℕ)
    (hSS : ∀ j, 1 ≤ j → j ≤ m →
      ∃ S : EquivariantBaseEdgeSS (m + 2)
        (aevalModuleHom (singularHomologyIntMap (m + 2) (whiteheadStepProj j X H.basepoint))
          (singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap j (m + 2)
            (H.powerMap k) (H.powerMap_basepoint k))),
        ∀ p < m + 2, isKilledByPolyPower (higherWeightPoly k (m + 2))
          ((S.ss.page 2 le_rfl).X (p, (m + 2 : ℤ) - p))) :
    HasPowerWeightAnnihilation
      ((k : ℤ) • (LinearMap.id : Module.End ℤ
        (LinearMap.ker (singularHomologyIntMap (m + 2)
          (nConnectedCoverProj (m + 1) X H.basepoint)))))
      k (m + 2) :=
  ker_nConnectedCoverProj_hasPowerWeightAnnihilation_of_whiteheadSteps H hπ₁ m k fun j hj1 hjm ↦
    let ⟨S, hE2⟩ := hSS j hj1 hjm
    whiteheadStep_ker_hasPowerWeightAnnihilation_of_serreSS H m j k S hE2
/-- **Prime-Cut Hurewicz Embedding via Whitehead Steps.** -/
theorem largePrimeHurewiczEmbedding_injective_of_whiteheadSteps (H : HomotopyCommHSpace X)
    (hπ₁ : Subsingleton (π_ 1 X H.basepoint)) (m : ℕ) [Finite (π_ (m + 2) X H.basepoint)]
    (hsteps : ∀ r : ℕ, r.Prime → m + 3 < r → ∀ k : ℕ, 1 ≤ k → k < r →
      ∀ j, 1 ≤ j → j ≤ m → HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j k) k (m + 2)) :
    Function.Injective (largePrimeHurewiczEmbedding H m) := by
  have : Finite (Additive (π_ (m + 2) X H.basepoint)) :=
    Finite.of_equiv (π_ (m + 2) X H.basepoint) Additive.ofMul
  refine (largePrimeEmbeddingOfCoprimeKer_injective
    (HomotopyGroup.hurewiczIntHom X H.basepoint (m + 1)) (m + 3) fun r hr hgt ↦ ?_).comp
      (largePrimeQuotientEquiv (Additive (π_ (m + 2) X H.basepoint)) (m + 3)).symm.injective
  have : Fact r.Prime := ⟨hr⟩
  exact (injective_baseChange_localized_of_powerWeight (hurewiczIntLinearMap X H.basepoint m)
    (r := r) (n := m + 2) hgt fun k hk1 hkr ↦
      ker_hurewiczIntLinearMap_hasPowerWeightAnnihilation_of_whiteheadSteps H hπ₁ m k
        (hsteps r hr hgt k hk1 hkr)).1
/-- **Rational Milnor–Moore Hurewicz Injectivity via Whitehead Steps.** -/
theorem rational_milnorMoore_hurewicz_of_whiteheadSteps (H : HomotopyCommHSpace X)
    (hπ₁ : Subsingleton (π_ 1 X H.basepoint)) (m : ℕ)
    (hsteps : ∀ j, 1 ≤ j → j ≤ m →
      HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j 2) 2 (m + 2)) :
    Function.Injective ((hurewiczIntLinearMap X H.basepoint m).baseChange ℚ) ∧
      LinearMap.range ((hurewiczIntLinearMap X H.basepoint m).baseChange ℚ) ≤
        rationalWeightOneEigenspace (singularHomologyIntMap (m + 2) (H.powerMap 2)) :=
  ⟨(injective_baseChange_rat_of_powerWeight (hurewiczIntLinearMap X H.basepoint m) (m + 2)
      (ker_hurewiczIntLinearMap_hasPowerWeightAnnihilation_of_whiteheadSteps H hπ₁ m 2 hsteps)).2,
    range_baseChange_rat_le_weightOneEigenspace (hurewiczIntLinearMap X H.basepoint m)
      (singularHomologyIntMap (m + 2) (H.powerMap 2))
      (singularHomologyIntMap_powerMap_hurewiczIntHom H m 2)⟩
/-- **Finiteness of `π_{m+2}(X)` via Whitehead Steps and Weight-1 Vanishing.** -/
theorem finite_homotopyGroup_of_whiteheadSteps_and_weightOne_bot (H : HomotopyCommHSpace X)
    (hπ₁ : Subsingleton (π_ 1 X H.basepoint)) (m : ℕ)
    [AddGroup.FG (Additive (π_ (m + 2) X H.basepoint))]
    (hsteps : ∀ j, 1 ≤ j → j ≤ m →
      HasPowerWeightAnnihilation (whiteheadStepKerEnd H m j 2) 2 (m + 2))
    (hzero : rationalWeightOneEigenspace (singularHomologyIntMap (m + 2) (H.powerMap 2)) = ⊥) :
    Finite (π_ (m + 2) X H.basepoint) :=
  @Finite.of_equiv _ _
    (finite_of_fg_of_rationalWeightOneEigenspace_eq_bot (hurewiczIntLinearMap X H.basepoint m)
      (singularHomologyIntMap (m + 2) (H.powerMap 2))
      (rational_milnorMoore_hurewicz_of_whiteheadSteps H hπ₁ m hsteps).1
      (singularHomologyIntMap_powerMap_hurewiczIntHom H m 2) hzero)
    Additive.toMul

end TowerInduction
/-! ### 5. Non-Vacuous Ground Witnesses and Sharpness Counterexamples -/
/-- **Ground Tensor Weight-Product Witness.** `ℤ ⊗[ℤ] ℤ` is nontrivial and `(k·id) ⊗ (k·id)` has
pure weight `2`. -/
theorem tensorProduct_weightOne_killed_by_sq (k : ℤ) :
    let f : Module.End ℤ ℤ := k • LinearMap.id
    Nontrivial (ℤ ⊗[ℤ] ℤ) ∧ HasWeightRange (TensorProduct.map f f) k 2 2 ∧
      HasPowerWeightAnnihilation (TensorProduct.map f f) k 1 := by
  intro f
  have hf : HasWeightRange f k 1 1 := by
    simpa only [pow_one] using HasWeightRange.of_smul_pow (M := ℤ) k (w := 1) le_rfl le_rfl
  have hten := hasWeightRange_tensorProduct_map hf hf
  exact ⟨⟨⟨(1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ), 0, fun h ↦ by
    have h1 := congrArg (TensorProduct.rid ℤ ℤ) h
    simp at h1⟩⟩,
    hten, hten.to_hasPowerWeightAnnihilation le_rfl (by omega)⟩
/-- **Ground `Tor_1^ℤ` Weight-Product Witness.** `Tor_1^ℤ(ℤ/5, ℤ/5)` is nontrivial and
`Tor_1^ℤ(k·id, k·id)` has pure weight `2`. -/
theorem torOne_weightOne_zmod_killed_by_sq (k : ℤ) :
    let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 5)
    let f : M ⟶ M := ModuleCat.ofHom (k • (LinearMap.id : Module.End ℤ (ZMod 5)))
    Nontrivial (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj M) ∧
      HasWeightRange (torEnd 1 f f) k 2 2 ∧ HasPowerWeightAnnihilation (torEnd 1 f f) k 1 := by
  intro M f
  have : Nontrivial (ZMod 5) := ZMod.nontrivial_iff.mpr (by norm_num)
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let mul5 : Z ⟶ Z := ModuleCat.ofHom ((5 : ℤ) • LinearMap.id)
  let q5 : Z ⟶ M := ModuleCat.ofHom (Int.castAddHom (ZMod 5)).toIntLinearMap
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk mul5 q5 (ModuleCat.hom_ext
    (LinearMap.ext fun a ↦ by
      change ((5 * (a : ℤ) : ℤ) : ZMod 5) = 0
      rw [Int.cast_mul, show ((5 : ℤ) : ZMod 5) = 0 from rfl, zero_mul]))
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff S).2 fun a ha ↦
      let ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha
      ⟨b, hb.symm⟩)
    ((ModuleCat.mono_iff_injective mul5).2 fun _ _ h ↦ mul_left_cancel₀ (by norm_num) h)
    ((ModuleCat.epi_iff_surjective q5).2 fun y ↦
      let y' : ZMod 5 := y
      ⟨y'.val, by
        change ((y'.val : ℤ) : ZMod 5) = y'
        simp⟩)
  have hzero : M ◁ mul5 = 0 := ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ by
    change a ⊗ₜ[ℤ] ((5 : ℤ) • b) = 0
    rw [← TensorProduct.smul_tmul,
      show (5 : ℤ) • a = 0 by simp [zsmul_eq_mul, show (5 : ZMod 5) = 0 from rfl],
      TensorProduct.zero_tmul])
  have : Nontrivial ((M ⊗ Z : ModuleCat.{0} ℤ)) := ⟨⟨(1 : ZMod 5) ⊗ₜ[ℤ] (1 : ℤ), 0,
    fun h ↦ one_ne_zero (by simpa using congrArg (TensorProduct.rid ℤ (ZMod 5)) h :
      (1 : ZMod 5) = 0)⟩⟩
  have hiso : ((Tor (ModuleCat.{0} ℤ) 1).obj M).obj M ≅ (M ⊗ Z : ModuleCat.{0} ℤ) :=
    hS.torOneIsoKernel M ≪≫ (by
      rw [hzero]
      exact kernelZeroIsoSource)
  have hf : HasWeightRange f.hom k 1 1 := by
    simpa only [f, ModuleCat.hom_ofHom, pow_one] using
      HasWeightRange.of_smul_pow (M := M) k (w := 1) le_rfl le_rfl
  have htor := hasWeightRange_tor_map 1 f f hf hf
  exact ⟨hiso.toLinearEquiv.toEquiv.nontrivial, htor,
    htor.to_hasPowerWeightAnnihilation le_rfl (by omega)⟩
/-- **Non-Trivial Two-Step Whitehead Filtration Witness.** -/
theorem ground_twoStep_whiteheadFiltration (k : ℤ) :
    let A0 := ℤ × ZMod 5 × ZMod 7
    let A1 := ℤ × ZMod 7
    let ψ0 : Module.End ℤ A0 :=
      (k • LinearMap.id).prodMap (((k ^ 2) • LinearMap.id).prodMap ((k ^ 3) • LinearMap.id))
    let ψ1 : Module.End ℤ A1 := (k • LinearMap.id).prodMap ((k ^ 3) • LinearMap.id)
    let ψ2 : Module.End ℤ ℤ := k • LinearMap.id
    let f0 : A0 →ₗ[ℤ] A1 :=
      { toFun := fun x ↦ (x.1, x.2.2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let f1 : A1 →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ (ZMod 7)
    Nontrivial (LinearMap.ker f0) ∧ Nontrivial (LinearMap.ker f1) ∧
      f0.comp ψ0 = ψ1.comp f0 ∧ f1.comp ψ1 = ψ2.comp f1 ∧
      HasPowerWeightAnnihilation
        (restrictKer (ψA := ψ0) (ψB := ψ2) (f1.comp f0) (LinearMap.ext fun ⟨_, _, _⟩ ↦ rfl))
        k 2 := by
  intro A0 A1 ψ0 ψ1 ψ2 f0 f1
  have : Nontrivial (ZMod 5) := ZMod.nontrivial_iff.mpr (by norm_num)
  have : Nontrivial (ZMod 7) := ZMod.nontrivial_iff.mpr (by norm_num)
  let ι : ZMod 5 →ₗ[ℤ] LinearMap.ker (f1.comp f0) :=
    { toFun := fun b ↦ ⟨(0, b, 0), rfl⟩
      map_add' := fun _ _ ↦
        Subtype.ext (Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm))
      map_smul' := fun c _ ↦
        Subtype.ext (Prod.ext (smul_zero c).symm (Prod.ext rfl (smul_zero c).symm)) }
  refine ⟨⟨⟨⟨(0, 1, 0), rfl⟩, ⟨(0, 0, 0), rfl⟩, fun h ↦
      one_ne_zero (congrArg (fun z ↦ z.1.2.1) h : (1 : ZMod 5) = 0)⟩⟩,
    ⟨⟨⟨(0, 1), rfl⟩, ⟨(0, 0), rfl⟩, fun h ↦
      one_ne_zero (congrArg (fun z ↦ z.1.2) h : (1 : ZMod 7) = 0)⟩⟩,
    LinearMap.ext fun ⟨_, _, _⟩ ↦ rfl, LinearMap.ext fun ⟨_, _⟩ ↦ rfl,
    HasPowerWeightAnnihilation.of_exact ι
      { toFun := fun x ↦ x.1.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun ⟨⟨_, b, c⟩, (hx : _ = (0 : ℤ))⟩ ↦ ⟨fun hc ↦ ⟨b, Subtype.ext (Prod.ext hx.symm
          (Prod.ext rfl hc.symm))⟩, fun ⟨_, hb'⟩ ↦ (congrArg (fun z ↦ z.1.2.2) hb').symm⟩)
      (LinearMap.ext fun b ↦ Subtype.ext (Prod.ext (smul_zero k).symm
        (Prod.ext rfl (smul_zero (k ^ 3)).symm)))
      (LinearMap.ext fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl)
      ((HasWeightRange.of_smul_pow (M := ZMod 5) k (a := 2) (b := 3) (w := 2)
        le_rfl (by omega)).to_hasPowerWeightAnnihilation le_rfl le_rfl)
      ((HasWeightRange.of_smul_pow (M := ZMod 7) k (a := 2) (b := 3) (w := 3)
        (by omega) le_rfl).to_hasPowerWeightAnnihilation le_rfl le_rfl)⟩
/-- **Simply-Connected Eilenberg–MacLane Whitehead Tower Model.** -/
theorem ground_eilenbergMacLane_whiteheadTower (A : Type) [AddCommGroup A] (m : ℕ) :
    ∃ (X : TopCat.{0}) (_ : T2Space X) (_ : PathConnectedSpace X) (x : X),
      IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x ∧ Subsingleton (π_ 1 X x) ∧
      (nConnectedCoverProj 1 X x).hom.IsWeakHomotopyEquivalence ∧
      ∀ j, 1 ≤ j → j ≤ m →
        (whiteheadStepProj j X x).hom.IsWeakHomotopyEquivalence ∧
        LinearMap.ker (singularHomologyIntMap (m + 2) (whiteheadStepProj j X x)) = ⊥ := by
  obtain ⟨X0, _, x, hT2, hK⟩ := exists_isEilenbergMacLaneSpace A m
  let X : TopCat.{0} := TopCat.of X0
  have : T2Space X := hT2
  have : PathConnectedSpace X := hK.pathConnectedSpace
  have hπ₁ : Subsingleton (π_ 1 X x) := hK.subsingleton_homotopyGroup (by omega)
  refine ⟨X, hT2, hK.pathConnectedSpace, x, hK, hπ₁,
    isWeakHomotopyEquivalence_nConnectedCoverProj_one X x hπ₁, fun j _ hjm ↦ ?_⟩
  have := pathConnectedSpace_nConnectedCover (j + 1) X x
  have := pathConnectedSpace_nConnectedCover j X x
  have hw_step : (whiteheadStepProj j X x).hom.IsWeakHomotopyEquivalence :=
    ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ
      (whiteheadStepProj_basepoint j X x) fun n ↦ by
      by_cases hle : n + 1 ≤ j + 1
      · have := subsingleton_homotopyGroup_nConnectedCover (j + 1) X x (Nat.succ_ne_zero n) hle
        have : Subsingleton (π_ (n + 1) (nConnectedCover j X x) (nConnectedCoverBasepoint j X x)) :=
          if hj : n + 1 ≤ j then subsingleton_homotopyGroup_nConnectedCover j X x
            (Nat.succ_ne_zero n) hj
          else (nConnectedCoverHomotopyGroupMulEquiv j X x (n + 1)
            (by omega)).toEquiv.subsingleton_congr.mpr (hK.subsingleton_homotopyGroup (by omega))
        exact Function.bijective_of_subsingleton' _
      · exact bijective_homotopyGroupMap_of_comp (whiteheadStepProj_basepoint j X x)
          (nConnectedCoverProj_nConnectedCoverBasepoint j X x)
          (nConnectedCoverProj_nConnectedCoverBasepoint (j + 1) X x)
          (whiteheadStepProj_comp_nConnectedCoverProj j X x) n
          (bijective_homotopyGroupMap_nConnectedCoverProj j X x _ _ (k := n + 1) (by omega))
          (bijective_homotopyGroupMap_nConnectedCoverProj (j + 1) X x _ _ (k := n + 1) (by omega))
  have := hw_step.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) (m + 2)
  exact ⟨hw_step, LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj (ModuleCat.of ℤ ℤ)).map
      (whiteheadStepProj j X x))).1 inferInstance)⟩
/-- **Sharpness Counterexample (`j = m + 2`).** Weight-1 classes on `ℤ` (`k = 2`) or `ZMod r`
(`r > m + 3` prime, primitive root `k`) cannot satisfy `HasPowerWeightAnnihilation · k (m + 2)`. -/
theorem sharpness_weightOne_not_killed_by_higherWeightPoly (m : ℕ) :
    ¬ HasPowerWeightAnnihilation ((2 : ℤ) • (LinearMap.id : Module.End ℤ ℤ)) 2 (m + 2) ∧
      ∀ (r : ℕ) [Fact r.Prime], m + 3 < r → ∃ k : ℕ, 1 ≤ k ∧ k < r ∧
        ¬ HasPowerWeightAnnihilation
          ((k : ℤ) • (LinearMap.id : Module.End ℤ (ZMod r))) k (m + 2) :=
  ⟨fun h ↦ let ⟨e, he, _⟩ := isKilledBySomePower_of_weightOne h
      pow_ne_zero e (eigenweightDiscriminant_two_ne_zero (m + 2)) (by simpa using he (1 : ℤ)),
    fun r _ hgt ↦
      let ⟨k, hk1, hkr, _, hu, _⟩ := exists_isCoprime_eigenweightDiscriminant (r := r) hgt
      ⟨k, hk1, hkr, fun h ↦ let ⟨e, he, _⟩ := isKilledBySomePower_of_weightOne h
        not_isUnit_zero ((show ((eigenweightDiscriminant k (m + 2) : ℤ) : ZMod r) ^ e = 0 by
          simpa only [zsmul_eq_mul, mul_one, Int.cast_pow] using he (1 : ZMod r)) ▸ hu.pow e)⟩⟩
end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
