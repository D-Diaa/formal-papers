/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Module.AEval
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.CategoryTheory.Monoidal.Tor

/-!
# Quantitative Power-Weight Algebra and Equivariant Serre Spectral Sequences

Develops the quantitative nilpotency-exponent algebra for eigenweight polynomials `weightPoly`,
explicit bottom-edge and kernel transfer in first-quadrant `ℤ[X]`-equivariant homological
spectral sequences, the `EquivariantSerreSS` data interface, and unconditional low-degree
homology vanishing and bottom-degree `K(G, n)` power-weight results.

## Main definitions

* `HasWeightRangeExp`: quantitative polynomial-power annihilation `(weightPoly k a b)(ψ) ^ e = 0`.
* `isKilledByPolyPowerExp`, `baseEdgeStepMono`, `fiberEndMap`, `EquivariantSerreSS`.

## Main results

* `HasWeightRangeExp.of_commuting_mul`, `hasWeightRangeExp_tensorProduct_map`,
  `hasWeightRangeExp_tor_map`, `hasWeightRangeExp_of_uct_shortExact`,
  `hasWeightRangeExp_of_uct_shortExact_of_subsingleton`,
  `subsingleton_torOne_singularHomologyInt_zero`.
* `baseEdgeMono_isKilledByPolyPowerExp`, `EquivariantSerreSS.ker_hasWeightRangeExp`,
  `EquivariantSerreSS.base_hasWeightRangeExp`.
* `subsingleton_singularHomologyInt_of_connected`, `singularHomologyIntMap_eilenbergMacLane_bottom`.

## References

* D. Arlettaz, K-Theory **6** (1992), 347–361; Comment. Math. Helv. **67** (1992), 137–149.
* J.-P. Serre, Ann. of Math. (2) **54** (1951), 425–505; **58** (1953), 258–294.
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer, 1978.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory Polynomial TauCeti
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
open scoped BigOperators TensorProduct Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerrePowerWeight

universe u

private def kerValHom {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) : LinearMap.ker f →ₗ[ℤ] A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := by
    obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
    rfl

private def linProdPoly (L : List ℤ) : Polynomial ℤ :=
  (L.map fun α ↦ Polynomial.X - Polynomial.C α).prod

private theorem aeval_linProdPoly_cons {M : Type*} [AddCommGroup M] {_ : Module ℤ M}
    (C : Module.End ℤ M) (γ : ℤ) (L : List ℤ) :
    Polynomial.aeval C (linProdPoly (γ :: L)) =
      (C - (γ : Module.End ℤ M)) * Polynomial.aeval C (linProdPoly L) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  simp [linProdPoly]

private theorem linProdPoly_append (L₁ L₂ : List ℤ) :
    linProdPoly (L₁ ++ L₂) = linProdPoly L₁ * linProdPoly L₂ := by
  simp [linProdPoly, List.map_append, List.prod_append]

private theorem commute_aeval_end {M : Type*} [AddCommGroup M] {_ : Module ℤ M}
    {A B : Module.End ℤ M} (hAB : Commute A B) (P : Polynomial ℤ) :
    Commute (Polynomial.aeval A P) B :=
  Polynomial.induction_on' P
    (fun p q hp hq ↦ (map_add (Polynomial.aeval A) p q).symm ▸ hp.add_left hq)
    (fun d c ↦ (@Polynomial.aeval_monomial _ _ _ _ _ A d c).symm ▸
      (Commute.intCast_left (n := c)).mul_left (hAB.pow_left d))

private theorem endMap_pow_of_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {_ : Module ℤ A} {_ : Module ℤ B} (Φ : Module.End ℤ A → Module.End ℤ B)
    (h1 : Φ 1 = 1) (hmul : ∀ u v, Φ (u * v) = Φ u * Φ v) (u : Module.End ℤ A) :
    ∀ d : ℕ, Φ (u ^ d) = (Φ u) ^ d
  | 0 => by simpa using h1
  | d + 1 => by rw [pow_succ, pow_succ, hmul, endMap_pow_of_mul Φ h1 hmul u d]

private theorem tensorEnd_ext {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B]
    {u v : @Module.End ℤ (A ⊗[ℤ] B) _ _ TensorProduct.instModule}
    (h : ∀ a b, u (a ⊗ₜ[ℤ] b) = v (a ⊗ₜ[ℤ] b)) : u = v :=
  DFunLike.ext u v fun x ↦
    TensorProduct.inductionOn x h (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])

private theorem aeval_of_symm_smul {A : Type u} [AddCommGroup A] [Module ℤ A] (ψ : Module.End ℤ A)
    (P : Polynomial ℤ) (x : Module.AEval' ψ) :
    (Module.AEval'.of ψ).symm (P • x) = Polynomial.aeval ψ P ((Module.AEval'.of ψ).symm x) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  have hpow : ∀ (r : ℕ) (y : Module.AEval' ψ), (Module.AEval'.of ψ).symm
      ((Polynomial.X ^ r : Polynomial ℤ) • y) = (ψ ^ r) ((Module.AEval'.of ψ).symm y) :=
    Nat.rec (fun _ ↦ by simp) fun r ih y ↦ by
      rw [pow_succ', pow_succ', mul_smul, Module.AEval'.of_symm_X_smul, ih]
      rfl
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [add_smul, map_add, LinearMap.add_apply, hp, hq]
  | monomial d c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, Module.AEval.C_smul,
      map_smul, hpow]

private theorem singularHomologyIntMap_eq (d : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularHomologyIntMap d f =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).map f).hom := rfl

/-! ### 1. Quantitative Power-Weight Algebra and Commuting-Product Theorem -/

/-- Quantitative weight-range annihilation: `(weightPoly k a b)(ψ)^e = 0` on `M`. -/
@[expose] def HasWeightRangeExp {M : Type u} [AddCommGroup M] {_ : Module ℤ M}
    (ψ : Module.End ℤ M) (k : ℤ) (a b e : ℕ) : Prop :=
  ∀ x : M, ((Polynomial.aeval ψ (weightPoly k a b)) ^ e) x = 0

section QuantitativeWeightAlgebra

variable {M A B C : Type*} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Quantitative weight-range annihilation implies qualitative `HasWeightRange`. -/
theorem HasWeightRangeExp.to_hasWeightRange {_ : Module ℤ M} {ψ : Module.End ℤ M} {k : ℤ}
    {a b e : ℕ} (h : HasWeightRangeExp ψ k a b e) : HasWeightRange ψ k a b := ⟨e, h⟩

/-- Monotonicity of `HasWeightRangeExp` in both the weight interval and nilpotency exponent. -/
theorem HasWeightRangeExp.mono {_ : Module ℤ M} {ψ : Module.End ℤ M} {k : ℤ}
    {a a' b b' e e' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') (he : e ≤ e')
    (h : HasWeightRangeExp ψ k a b e) : HasWeightRangeExp ψ k a' b' e' := fun x ↦ by
  have hdvd : weightPoly k a b ∣ weightPoly k a' b' :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc ha hb)
  obtain ⟨R, hR⟩ := (pow_dvd_pow_of_dvd hdvd e).trans (pow_dvd_pow _ he)
  rw [← map_pow, hR, mul_comm, map_mul, mul_apply_eq_comp, map_pow, h x, map_zero]

/-- Every subsingleton module has exponent `0` for any weight range. -/
theorem HasWeightRangeExp.of_subsingleton {_ : Module ℤ M} [Subsingleton M]
    (ψ : Module.End ℤ M) (k : ℤ) (a b : ℕ) : HasWeightRangeExp ψ k a b 0 :=
  fun _ ↦ Subsingleton.elim _ _

/-- Scalar multiplication by `k ^ w` has pure weight `[w, w]` with exponent `1`. -/
theorem HasWeightRangeExp.of_smul_pow {_ : Module ℤ M} (k : ℤ) {a b w : ℕ} (ha : a ≤ w)
    (hb : w ≤ b) : HasWeightRangeExp ((k ^ w) • (LinearMap.id : Module.End ℤ M)) k a b 1 := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  intro x
  rw [pow_one, aeval_zsmul_id]
  change (Polynomial.eval (k ^ w) (∏ i ∈ Finset.Icc a b, (Polynomial.X - Polynomial.C (k ^ i)))) •
    x = 0
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_eq_zero (i := w) (Finset.mem_Icc.mpr ⟨ha, hb⟩) (sub_self _), zero_smul]

/-- Quantitative weight-range annihilation descends along equivariant surjections. -/
theorem HasWeightRangeExp.of_surjective {_ : Module ℤ A} {_ : Module ℤ B}
    {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} {k : ℤ} {a b e : ℕ}
    (hA : HasWeightRangeExp ψA k a b e) (f : A →ₗ[ℤ] B) (hsurj : Function.Surjective f)
    (hf : f.comp ψA = ψB.comp f) : HasWeightRangeExp ψB k a b e := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  obtain rfl := Subsingleton.elim ‹Module ℤ B› (AddCommGroup.toIntModule B)
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have hx := LinearMap.congr_fun (comp_aeval_eq_aeval_comp f hf ((weightPoly k a b) ^ e)) x
  simp only [map_pow, LinearMap.comp_apply] at hx
  rw [← hx, hA x, map_zero]

/-- Quantitative weight-range annihilation pulls back along equivariant injections. -/
theorem HasWeightRangeExp.of_injective {_ : Module ℤ A} {_ : Module ℤ B}
    {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} {k : ℤ} {a b e : ℕ}
    (hB : HasWeightRangeExp ψB k a b e) (f : A →ₗ[ℤ] B) (hinj : Function.Injective f)
    (hf : f.comp ψA = ψB.comp f) : HasWeightRangeExp ψA k a b e := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  obtain rfl := Subsingleton.elim ‹Module ℤ B› (AddCommGroup.toIntModule B)
  intro x
  apply hinj
  have hx := LinearMap.congr_fun (comp_aeval_eq_aeval_comp f hf ((weightPoly k a b) ^ e)) x
  simp only [map_pow, LinearMap.comp_apply] at hx
  rw [hx, hB (f x), map_zero]

/-- Quantitative weight-range annihilation is additive on exact sequences `A → B → C`. -/
theorem HasWeightRangeExp.of_exact {_ : Module ℤ A} {_ : Module ℤ B} {_ : Module ℤ C}
    {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} {ψC : Module.End ℤ C} {k : ℤ}
    {a b eA eC : ℕ} (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hex : Function.Exact f g)
    (hf : f.comp ψA = ψB.comp f) (hg : g.comp ψB = ψC.comp g)
    (hA : HasWeightRangeExp ψA k a b eA) (hC : HasWeightRangeExp ψC k a b eC) :
    HasWeightRangeExp ψB k a b (eA + eC) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  obtain rfl := Subsingleton.elim ‹Module ℤ B› (AddCommGroup.toIntModule B)
  obtain rfl := Subsingleton.elim ‹Module ℤ C› (AddCommGroup.toIntModule C)
  intro x
  have hg' := LinearMap.congr_fun (comp_aeval_eq_aeval_comp g hg ((weightPoly k a b) ^ eC)) x
  simp only [map_pow, LinearMap.comp_apply] at hg'
  obtain ⟨y, hy⟩ := (hex _).mp (by rw [hg', hC (g x)])
  have hf' := LinearMap.congr_fun (comp_aeval_eq_aeval_comp f hf ((weightPoly k a b) ^ eA)) y
  simp only [map_pow, LinearMap.comp_apply] at hf'
  rw [pow_add, mul_apply_eq_comp, ← hy, ← hf', hA y, map_zero]

/-- Quantitative filtered annihilation with step exponents `e j`. -/
theorem HasWeightRangeExp.of_filtration {_ : Module ℤ A} (ψ : Module.End ℤ A) (k : ℤ)
    (a b L : ℕ) (F : ℕ → Submodule ℤ A) (e : ℕ → ℕ) (hF0 : F 0 = ⊥)
    (hFL : F L = ⊤) (hstep : ∀ j < L, ∀ x ∈ F (j + 1),
      ((Polynomial.aeval ψ (weightPoly k a b)) ^ e j) x ∈ F j) :
    HasWeightRangeExp ψ k a b (∑ j ∈ Finset.range L, e j) := by
  suffices h : ∀ i ≤ L, ∀ x ∈ F i,
      ((Polynomial.aeval ψ (weightPoly k a b)) ^ (∑ j ∈ Finset.range i, e j)) x = 0 from
    fun x ↦ h L le_rfl x (hFL.symm ▸ trivial)
  intro i
  induction i with
  | zero =>
    intro _ x hx
    rw [hF0, Submodule.mem_bot] at hx
    simp [hx]
  | succ i ih =>
    intro hi x hx
    rw [Finset.sum_range_succ, pow_add, mul_apply_eq_comp]
    exact ih (Nat.le_of_succ_le hi) _ (hstep i hi x hx)

/-- **Quantitative Commuting-Product Weight Theorem.** Commuting `A, B : End_ℤ(M)` with
ranges `[a₁, b₁]` (`e₁`) and `[a₂, b₂]` (`e₂`) give `A * B` in `[a₁ + a₂, b₁ + b₂]` with
exponent `e₁ * (b₁ + 1 - a₁) + e₂ * (b₂ + 1 - a₂)` for all `k : ℤ`. -/
theorem HasWeightRangeExp.of_commuting_mul {_ : Module ℤ M} {A B : Module.End ℤ M}
    (hAB : Commute A B) {k : ℤ} {a₁ b₁ a₂ b₂ e₁ e₂ : ℕ}
    (hA : HasWeightRangeExp A k a₁ b₁ e₁) (hB : HasWeightRangeExp B k a₂ b₂ e₂) :
    HasWeightRangeExp (A * B) k (a₁ + a₂) (b₁ + b₂)
      (e₁ * (b₁ + 1 - a₁) + e₂ * (b₂ + 1 - a₂)) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  have hcast : ∀ (γ : ℤ) (y : M), ((γ : Module.End ℤ M)) y = γ • y := fun γ y ↦ by
    rw [show (γ : Module.End ℤ M) = algebraMap ℤ (Module.End ℤ M) γ from rfl,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  have hcomm1 : ∀ (C T : Module.End ℤ M) (P : Polynomial ℤ) (y : M), Commute T C →
      Polynomial.aeval C P y = 0 → Polynomial.aeval C P (T y) = 0 := fun C T P y hTC h0 ↦ by
    have h := LinearMap.congr_fun (commute_aeval_end hTC.symm P).eq y
    simp only [mul_apply_eq_comp] at h
    rw [h, h0, map_zero]
  have hkill : ∀ (C : Module.End ℤ M) (γ : ℤ) (L : List ℤ) (y : M),
      Polynomial.aeval C (linProdPoly (γ :: L)) y = 0 →
      Polynomial.aeval C (linProdPoly L) ((C - (γ : Module.End ℤ M)) y) = 0 :=
    fun C γ L y hy ↦ by
      rw [aeval_linProdPoly_cons, mul_apply_eq_comp] at hy
      simpa only [mul_apply_eq_comp, hy] using LinearMap.congr_fun ((commute_aeval_end
        (Commute.refl C) (linProdPoly L)).sub_right (Commute.intCast_right (n := γ))).eq y
  let W := weightPoly k (a₁ + a₂) (b₁ + b₂)
  have hlen : ∀ (n : ℕ) (L₁ L₂ : List ℤ), L₁.length + L₂.length = n →
      (∀ α ∈ L₁, ∃ u ∈ Finset.Icc a₁ b₁, α = k ^ u) →
      (∀ β ∈ L₂, ∃ v ∈ Finset.Icc a₂ b₂, β = k ^ v) →
      ∀ x : M, Polynomial.aeval A (linProdPoly L₁) x = 0 →
        Polynomial.aeval B (linProdPoly L₂) x = 0 →
        ((Polynomial.aeval (A * B) W) ^ n) x = 0 := by
    intro n
    induction n with
    | zero =>
      intro L₁ _ hlen _ _ x hx _
      rw [List.eq_nil_of_length_eq_zero (by omega : L₁.length = 0)] at hx
      simpa [linProdPoly] using hx
    | succ n ih =>
      intro L₁ L₂ hlen h₁ h₂ x hxA hxB
      rcases L₁ with _ | ⟨α, L₁⟩
      · rw [show x = 0 by simpa [linProdPoly] using hxA, map_zero]
      rcases L₂ with _ | ⟨β, L₂⟩
      · rw [show x = 0 by simpa [linProdPoly] using hxB, map_zero]
      obtain ⟨u, hu, rfl⟩ := h₁ α List.mem_cons_self
      obtain ⟨v, hv, rfl⟩ := h₂ β List.mem_cons_self
      have huv : u + v ∈ Finset.Icc (a₁ + a₂) (b₁ + b₂) := by
        rw [Finset.mem_Icc] at hu hv ⊢
        omega
      obtain ⟨R, hR⟩ :=
        Finset.dvd_prod_of_mem (fun w ↦ Polynomial.X - Polynomial.C (k ^ w)) huv
      have hstep : Polynomial.aeval (A * B) W x =
          Polynomial.aeval (A * B) R (B ((A - ((k ^ u : ℤ) : Module.End ℤ M)) x)) +
            (k ^ u) • Polynomial.aeval (A * B) R
              ((B - ((k ^ v : ℤ) : Module.End ℤ M)) x) := by
        have hW : Polynomial.aeval (A * B) W =
            Polynomial.aeval (A * B) R * (A * B - ((k ^ (u + v) : ℤ) : Module.End ℤ M)) := by
          change Polynomial.aeval (A * B) (∏ w ∈ Finset.Icc (a₁ + a₂) (b₁ + b₂), _) = _
          rw [hR, mul_comm, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          rfl
        have hBA : (A * B) x = B (A x) := LinearMap.congr_fun hAB.eq x
        have hsplit : (A * B - ((k ^ (u + v) : ℤ) : Module.End ℤ M)) x =
            B ((A - ((k ^ u : ℤ) : Module.End ℤ M)) x) +
              (k ^ u) • (B - ((k ^ v : ℤ) : Module.End ℤ M)) x := by
          simp only [LinearMap.sub_apply, hcast, hBA, pow_add, map_sub, map_zsmul, smul_sub,
            mul_smul]
          abel
        rw [hW, mul_apply_eq_comp, hsplit, map_add, map_zsmul]
      have hcAR := commute_aeval_end ((Commute.refl A).mul_left hAB.symm) R
      have hcBR := commute_aeval_end (hAB.mul_left (Commute.refl B)) R
      have hlen1 : L₁.length + (k ^ v :: L₂).length = n := by
        simp only [List.length_cons] at hlen ⊢
        omega
      have hlen2 : (k ^ u :: L₁).length + L₂.length = n := by
        simp only [List.length_cons] at hlen ⊢
        omega
      have hz1 : ((Polynomial.aeval (A * B) W) ^ n)
          (Polynomial.aeval (A * B) R (B ((A - ((k ^ u : ℤ) : Module.End ℤ M)) x))) = 0 :=
        ih L₁ (k ^ v :: L₂) hlen1
          (fun _ h ↦ h₁ _ (List.mem_cons_of_mem _ h)) h₂ _
          (hcomm1 A (Polynomial.aeval (A * B) R * B) _ _
            (hcAR.mul_left hAB.symm) (hkill A _ L₁ x hxA))
          (hcomm1 B (Polynomial.aeval (A * B) R * B * (A - ((k ^ u : ℤ) : Module.End ℤ M))) _ x
            ((hcBR.mul_left (Commute.refl B)).mul_left
              (hAB.sub_left (Commute.intCast_left (n := k ^ u)))) hxB)
      have hz2 : ((Polynomial.aeval (A * B) W) ^ n)
          (Polynomial.aeval (A * B) R ((B - ((k ^ v : ℤ) : Module.End ℤ M)) x)) = 0 :=
        ih (k ^ u :: L₁) L₂ hlen2 h₁
          (fun _ h ↦ h₂ _ (List.mem_cons_of_mem _ h)) _
          (hcomm1 A (Polynomial.aeval (A * B) R * (B - ((k ^ v : ℤ) : Module.End ℤ M))) _ x
            (hcAR.mul_left (hAB.symm.sub_left (Commute.intCast_left (n := k ^ v)))) hxA)
          (hcomm1 B (Polynomial.aeval (A * B) R) _ _ hcBR (hkill B _ L₂ x hxB))
      rw [pow_succ, mul_apply_eq_comp, hstep, map_add, map_zsmul, hz1, hz2, smul_zero, add_zero]
  let L₁ := (List.replicate e₁ ((Finset.Icc a₁ b₁).toList.map (k ^ ·))).flatten
  let L₂ := (List.replicate e₂ ((Finset.Icc a₂ b₂).toList.map (k ^ ·))).flatten
  have hpowL : ∀ a b m, linProdPoly ((List.replicate m
      ((Finset.Icc a b).toList.map (k ^ ·))).flatten) = (weightPoly k a b) ^ m := fun a b m ↦ by
    induction m with
    | zero => simp [linProdPoly]
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, linProdPoly_append, ih, pow_succ']
      congr 1
      change linProdPoly ((Finset.Icc a b).toList.map (k ^ ·)) =
        ∏ w ∈ Finset.Icc a b, (Polynomial.X - Polynomial.C (k ^ w))
      simp only [linProdPoly, List.map_map]
      rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
      rfl
  have hmem : ∀ {a b m : ℕ} (γ : ℤ),
      γ ∈ (List.replicate m ((Finset.Icc a b).toList.map (k ^ ·))).flatten →
      ∃ w ∈ Finset.Icc a b, γ = k ^ w := fun _ hγ ↦ by
    obtain ⟨l, hl, hγl⟩ := List.mem_flatten.mp hγ
    rw [(List.mem_replicate.mp hl).2, List.mem_map] at hγl
    obtain ⟨w, hw, rfl⟩ := hγl
    exact ⟨w, Finset.mem_toList.mp hw, rfl⟩
  exact fun x ↦ hlen _ L₁ L₂
    (by simp [L₁, L₂, List.length_flatten, Finset.length_toList, Nat.card_Icc])
    hmem hmem x
    (by
      rw [hpowL, map_pow]
      exact hA x)
    (by
      rw [hpowL, map_pow]
      exact hB x)

private theorem hasWeightRangeExp_of_add_mul {_ : Module ℤ A} {_ : Module ℤ B}
    (Φ : Module.End ℤ A → Module.End ℤ B) (hadd : ∀ f g, Φ (f + g) = Φ f + Φ g)
    (hpow : ∀ (f : Module.End ℤ A) (d : ℕ), Φ (f ^ d) = (Φ f) ^ d)
    {f : Module.End ℤ A} {k : ℤ} {a b e : ℕ} (hf : HasWeightRangeExp f k a b e) :
    HasWeightRangeExp (Φ f) k a b e := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  obtain rfl := Subsingleton.elim ‹Module ℤ B› (AddCommGroup.toIntModule B)
  let Φa : Module.End ℤ A →+ Module.End ℤ B :=
    ⟨⟨Φ, add_left_cancel ((hadd 0 0).symm.trans (by rw [add_zero, add_zero]))⟩, hadd⟩
  have haeval : ∀ P : Polynomial ℤ, Polynomial.aeval (Φ f) P = Φ (Polynomial.aeval f P) :=
    fun P ↦ Polynomial.induction_on' P (fun _ _ hp hq ↦ by rw [map_add, map_add, hadd, hp, hq])
      fun d c ↦ by
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul]
        rw [← hpow]
        exact (map_zsmul Φa c (f ^ d)).symm
  have hf0 : Polynomial.aeval f ((weightPoly k a b) ^ e) = 0 := by
    rw [map_pow]
    exact LinearMap.ext hf
  intro x
  rw [← map_pow, haeval, hf0]
  exact congrFun (congrArg DFunLike.coe Φa.map_zero) x

/-- **Quantitative Tensor-Product Weight Theorem.** -/
theorem hasWeightRangeExp_tensorProduct_map {_ : Module ℤ A} {_ : Module ℤ B}
    {f : Module.End ℤ A} {g : Module.End ℤ B} {k : ℤ} {a₁ b₁ a₂ b₂ e₁ e₂ : ℕ}
    (hf : HasWeightRangeExp f k a₁ b₁ e₁) (hg : HasWeightRangeExp g k a₂ b₂ e₂) :
    HasWeightRangeExp (TensorProduct.map f g) k (a₁ + a₂) (b₁ + b₂)
      (e₁ * (b₁ + 1 - a₁) + e₂ * (b₂ + 1 - a₂)) := by
  let ΦL (u : Module.End ℤ A) := TensorProduct.map u (LinearMap.id : Module.End ℤ B)
  let ΦR (v : Module.End ℤ B) := TensorProduct.map (LinearMap.id : Module.End ℤ A) v
  have hAB : ΦL f * ΦR g = TensorProduct.map f g := tensorEnd_ext fun _ _ ↦ rfl
  have hBA : ΦR g * ΦL f = TensorProduct.map f g := tensorEnd_ext fun _ _ ↦ rfl
  rw [← hAB]
  exact HasWeightRangeExp.of_commuting_mul (hAB.trans hBA.symm)
    (hasWeightRangeExp_of_add_mul ΦL (fun _ _ ↦ tensorEnd_ext fun _ _ ↦ by
        simp [ΦL, TensorProduct.add_tmul])
      (endMap_pow_of_mul ΦL (tensorEnd_ext fun _ _ ↦ rfl)
        fun _ _ ↦ tensorEnd_ext fun _ _ ↦ rfl) hf)
    (hasWeightRangeExp_of_add_mul ΦR (fun _ _ ↦ tensorEnd_ext fun _ _ ↦ by
        simp [ΦR, TensorProduct.tmul_add])
      (endMap_pow_of_mul ΦR (tensorEnd_ext fun _ _ ↦ rfl)
        fun _ _ ↦ tensorEnd_ext fun _ _ ↦ rfl) hg)

end QuantitativeWeightAlgebra

/-- **Quantitative `Tor` Weight Theorem.** -/
theorem hasWeightRangeExp_tor_map (r : ℕ) {M N : ModuleCat.{0} ℤ} (f : M ⟶ M) (g : N ⟶ N)
    {k : ℤ} {a₁ b₁ a₂ b₂ e₁ e₂ : ℕ} (hf : HasWeightRangeExp f.hom k a₁ b₁ e₁)
    (hg : HasWeightRangeExp g.hom k a₂ b₂ e₂) :
    HasWeightRangeExp (torEnd r f g) k (a₁ + a₂) (b₁ + b₂)
      (e₁ * (b₁ + 1 - a₁) + e₂ * (b₂ + 1 - a₂)) := by
  let T := Tor (ModuleCat.{0} ℤ) r
  let Q := (T.obj M).obj N
  let Φ₁ (u : Module.End ℤ M) : Module.End ℤ Q := ((T.map (ModuleCat.ofHom u)).app N).hom
  let Φ₂ (u : Module.End ℤ N) : Module.End ℤ Q := ((T.obj M).map (ModuleCat.ofHom u)).hom
  have hAB : Φ₁ f.hom * Φ₂ g.hom = torEnd r f g := by
    change (((T.obj M).map g) ≫ ((T.map f).app N)).hom = torEnd r f g
    rw [(T.map f).naturality g]
    rfl
  rw [← hAB]
  refine HasWeightRangeExp.of_commuting_mul (hAB.trans rfl)
    (hasWeightRangeExp_of_add_mul Φ₁ (fun u v ↦ congrArg ModuleCat.Hom.hom <| by
      have hnt : (tensoringLeft (ModuleCat.{0} ℤ)).map (ModuleCat.ofHom (u + v)) =
          (tensoringLeft (ModuleCat.{0} ℤ)).map (ModuleCat.ofHom u) +
            (tensoringLeft (ModuleCat.{0} ℤ)).map (ModuleCat.ofHom v) :=
        NatTrans.ext (funext fun _ ↦ MonoidalPreadditive.add_whiskerRight _ _)
      change (NatTrans.leftDerived ((tensoringLeft (ModuleCat.{0} ℤ)).map
          (ModuleCat.ofHom (u + v))) r).app N = _
      rw [hnt, NatTrans.leftDerived_add, NatTrans.app_add]
      rfl)
      (endMap_pow_of_mul Φ₁ (by
        change ((T.map (𝟙 M)).app N).hom = LinearMap.id
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, ModuleCat.hom_id]) fun u v ↦ by
        change ((T.map ((ModuleCat.ofHom v : M ⟶ M) ≫ ModuleCat.ofHom u)).app N).hom = _
        rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app]
        rfl) hf)
    (hasWeightRangeExp_of_add_mul Φ₂ (fun u v ↦ by
      let F := (tensoringLeft (ModuleCat.{0} ℤ)).obj M
      let P := projectiveResolution N
      let g₁ := ProjectiveResolution.lift (ModuleCat.ofHom u) P P
      let g₂ := ProjectiveResolution.lift (ModuleCat.ofHom v) P P
      have hw₁ := ProjectiveResolution.lift_commutes (ModuleCat.ofHom u) P P
      have hw₂ := ProjectiveResolution.lift_commutes (ModuleCat.ofHom v) P P
      exact congrArg ModuleCat.Hom.hom <| by
        change (F.leftDerived r).map (ModuleCat.ofHom u + ModuleCat.ofHom v) =
          (F.leftDerived r).map (ModuleCat.ofHom u) + (F.leftDerived r).map (ModuleCat.ofHom v)
        rw [CategoryTheory.Functor.leftDerived_map_eq F r _ (g₁ + g₂) (by
              rw [Preadditive.add_comp, hw₁, hw₂, CategoryTheory.Functor.map_add,
                Preadditive.comp_add]),
          CategoryTheory.Functor.leftDerived_map_eq F r _ g₁ hw₁,
          CategoryTheory.Functor.leftDerived_map_eq F r _ g₂ hw₂,
          CategoryTheory.Functor.map_add, Preadditive.add_comp, Preadditive.comp_add])
      (endMap_pow_of_mul Φ₂ (by
        change ((T.obj M).map (𝟙 N)).hom = LinearMap.id
        rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id]) fun u v ↦ by
        change ((T.obj M).map ((ModuleCat.ofHom v : N ⟶ N) ≫ ModuleCat.ofHom u)).hom = _
        rw [CategoryTheory.Functor.map_comp]
        rfl) hg)

/-- **Quantitative UCT Exact-Sequence Weight Theorem.** -/
theorem hasWeightRangeExp_of_uct_shortExact {Bp Bprev Fq E : ModuleCat.{0} ℤ}
    {fB : Bp ⟶ Bp} {fBprev : Bprev ⟶ Bprev} {gF : Fq ⟶ Fq} {ψE : Module.End ℤ E}
    (ι : (Bp ⊗ Fq) ⟶ E) (π : E ⟶ (((Tor (ModuleCat.{0} ℤ) 1).obj Bprev).obj Fq))
    (hex : Function.Exact ι.hom π.hom)
    (hι : ι.hom.comp (fB ⊗ₘ gF).hom = ψE.comp ι.hom)
    (hπ : π.hom.comp ψE = (torEnd 1 fBprev gF).comp π.hom)
    {k : ℤ} {aB bB aB' bB' aF bF eB eBprev eF : ℕ}
    (hBp : HasWeightRangeExp fB.hom k aB bB eB)
    (hBprev : HasWeightRangeExp fBprev.hom k aB' bB' eBprev)
    (hFq : HasWeightRangeExp gF.hom k aF bF eF) :
    HasWeightRangeExp ψE k (min (aB + aF) (aB' + aF)) (max (bB + bF) (bB' + bF))
      (eB * (bB + 1 - aB) + eF * (bF + 1 - aF) +
        (eBprev * (bB' + 1 - aB') + eF * (bF + 1 - aF))) :=
  HasWeightRangeExp.of_exact ι.hom π.hom hex hι hπ
    ((hasWeightRangeExp_tensorProduct_map hBp hFq).mono
      (Nat.min_le_left _ _) (Nat.le_max_left _ _) le_rfl)
    ((hasWeightRangeExp_tor_map 1 fBprev gF hBprev hFq).mono
      (Nat.min_le_right _ _) (Nat.le_max_right _ _) le_rfl)

/-- **Quantitative UCT Exact-Sequence Weight Theorem (`Tor₁` vanishing case).** -/
theorem hasWeightRangeExp_of_uct_shortExact_of_subsingleton
    {Bp Bprev Fq E : ModuleCat.{0} ℤ}
    {fB : Bp ⟶ Bp} {gF : Fq ⟶ Fq} {ψE : Module.End ℤ E}
    (ι : (Bp ⊗ Fq) ⟶ E) (π : E ⟶ (((Tor (ModuleCat.{0} ℤ) 1).obj Bprev).obj Fq))
    (hex : Function.Exact ι.hom π.hom)
    (hι : ι.hom.comp (fB ⊗ₘ gF).hom = ψE.comp ι.hom)
    (hsub : Subsingleton (((Tor (ModuleCat.{0} ℤ) 1).obj Bprev).obj Fq))
    {k : ℤ} {aB bB aF bF eB eF : ℕ}
    (hBp : HasWeightRangeExp fB.hom k aB bB eB)
    (hFq : HasWeightRangeExp gF.hom k aF bF eF) :
    HasWeightRangeExp ψE k (aB + aF) (bB + bF)
      (eB * (bB + 1 - aB) + eF * (bF + 1 - aF)) :=
  HasWeightRangeExp.of_surjective (hasWeightRangeExp_tensorProduct_map hBp hFq) ι.hom
    (fun y ↦ (hex y).mp (Subsingleton.elim _ _)) hι

/-- For path-connected `B`, `H₀(B; ℤ) ≅ ℤ` is flat, so `Tor₁^ℤ(H₀(B; ℤ), M)`
vanishes. -/
theorem subsingleton_torOne_singularHomologyInt_zero (B : TopCat.{0}) [PathConnectedSpace B]
    (M : ModuleCat.{0} ℤ) :
    Subsingleton (((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt 0 B)).obj M) := by
  have : ((tensoringLeft (ModuleCat.{0} ℤ)).obj (𝟙_ (ModuleCat.{0} ℤ))).PreservesHomology :=
    CategoryTheory.Functor.preservesHomology_of_map_exact _ fun S hS ↦
      ShortComplex.exact_of_iso (S.mapNatIso (leftUnitorNatIso (ModuleCat.{0} ℤ))).symm hS
  let b₀ : B := Nonempty.some inferInstance
  let eB : singularHomologyInt 0 B ≅ 𝟙_ (ModuleCat.{0} ℤ) :=
    ⟨B.singularHomology₀ε _, singularHomology₀Section _ b₀,
     singularHomology₀ε_singularHomology₀Section _ b₀,
     singularHomology₀Section_singularHomology₀ε _ b₀⟩
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((CategoryTheory.Functor.isZero_leftDerived_succ _ M 0).of_iso
      (((Tor (ModuleCat.{0} ℤ) 1).mapIso eB).app M))

/-! ### 2. Quantitative Spectral-Sequence Edge Transfer and Equivariant Serre Interface -/

/-- `ObjectProperty` on `ModuleCat ℤ[X]` of modules killed by a fixed power `P ^ e`. -/
@[expose] def isKilledByPolyPowerExp (P : Polynomial ℤ) (e : ℕ) :
    ObjectProperty (ModuleCat.{u} (Polynomial ℤ)) :=
  fun M ↦ ∀ x : M, (P ^ e) • x = 0

/-- `isKilledByPolyPowerExp P e` is closed under subobjects. -/
instance isClosedUnderSubobjects_isKilledByPolyPowerExp (P : Polynomial ℤ) (e : ℕ) :
    (isKilledByPolyPowerExp.{u} P e).IsClosedUnderSubobjects where
  prop_of_mono {M N} f hf hN x :=
    (ModuleCat.mono_iff_injective f).1 hf (by rw [map_smul, hN, map_zero])

/-- `isKilledByPolyPowerExp P e` is closed under quotients. -/
instance isClosedUnderQuotients_isKilledByPolyPowerExp (P : Polynomial ℤ) (e : ℕ) :
    (isKilledByPolyPowerExp.{u} P e).IsClosedUnderQuotients where
  prop_of_epi {M N} f hf hM y := by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 hf y
    rw [← map_smul, hM, map_zero]

/-- On `ModuleCat ℤ[X]`, `isKilledByPolyPowerExp (weightPoly k a b) e` matches
`HasWeightRangeExp`. -/
theorem isKilledByPolyPowerExp_iff_hasWeightRangeExp (M : ModuleCat.{u} (Polynomial ℤ))
    (k : ℤ) (a b e : ℕ) :
    isKilledByPolyPowerExp (weightPoly k a b) e M ↔
      HasWeightRangeExp (polyXEnd (M := M)) k a b e :=
  ⟨fun h x ↦ by
      rw [← map_pow, aeval_polyXEnd]
      exact h x,
   fun h x ↦ by
      have hx := h x
      rwa [← map_pow, aeval_polyXEnd] at hx⟩

/-- Quantitative weight-range annihilation lifts to `isKilledByPolyPowerExp` on `aevalModuleObj`. -/
theorem aevalModuleObj_isKilledByPolyPowerExp {A : Type u} [AddCommGroup A] {_ : Module ℤ A}
    {ψ : Module.End ℤ A} {k : ℤ} {a b e : ℕ} (h : HasWeightRangeExp ψ k a b e) :
    isKilledByPolyPowerExp (weightPoly k a b) e (aevalModuleObj ψ) := fun x ↦ by
  apply (Module.AEval'.of ψ).symm.injective
  rw [aeval_of_symm_smul ψ, map_pow, map_zero]
  exact h _

/-- Quantitative page persistence: `isKilledByPolyPowerExp P e` keeps exact exponent `e`. -/
theorem spectralSequence_page_isKilledByPolyPowerExp_of_le {κ : Type*}
    {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) c r₀) (P : Polynomial ℤ) (e : ℕ)
    {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : isKilledByPolyPowerExp P e ((E.page r).X pq)) (r' : ℤ) (hrr' : r ≤ r') :
    isKilledByPolyPowerExp P e ((E.page r' (hr.trans hrr')).X pq) :=
  E.prop_page_X_of_le (isKilledByPolyPowerExp P e) hr h r' hrr'

private theorem baseEdge_incoming_zero
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) homologicalSSShape 2)
    (hQ1 : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2 le_rfl).X (p, q))) (n : ℕ)
    {s : ℤ} (hs : 2 ≤ s) : ((E.page s hs).sc ((n : ℤ), 0)).f = 0 := by
  by_cases hrel : (homologicalSSShape s).Rel ((homologicalSSShape s).prev (n, 0)) (n, 0)
  · have hneg : ((homologicalSSShape s).prev (n, 0)).2 < 0 := by
      change (ComplexShape.up' (-s, s - 1)).Rel ((homologicalSSShape s).prev (n, 0)) (n, 0) at hrel
      rw [ComplexShape.up'_Rel, Prod.ext_iff] at hrel
      dsimp at hrel
      omega
    exact (E.prop_page_X_of_le IsZero le_rfl (hQ1 _ _ (Or.inr hneg)) s hs).eq_of_src _ _
  · exact (E.page s hs).shape _ _ hrel

/-- Canonical single-page bottom-edge monomorphism `E^{s+1}_{n, 0} ↪ E^s_{n, 0}`. -/
def baseEdgeStepMono (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) homologicalSSShape 2)
    (hQ1 : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2 le_rfl).X (p, q))) (n : ℕ)
    {s : ℤ} (hs : 2 ≤ s) :
    (E.page (s + 1) (hs.trans (Int.le_add_one le_rfl))).X (n, 0) ⟶ (E.page s hs).X (n, 0) :=
  have : IsIso ((E.page s hs).sc ((n : ℤ), 0)).homologyπ :=
    ((E.page s hs).sc ((n : ℤ), 0)).isIso_homologyπ (baseEdge_incoming_zero E hQ1 n hs)
  (E.iso s (s + 1) (n, 0) rfl hs).inv ≫ inv ((E.page s hs).sc ((n : ℤ), 0)).homologyπ ≫
    ((E.page s hs).sc ((n : ℤ), 0)).iCycles

/-- The canonical single-page bottom-edge morphism `baseEdgeStepMono` is a monomorphism. -/
instance mono_baseEdgeStepMono
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) homologicalSSShape 2)
    (hQ1 : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2 le_rfl).X (p, q))) (n : ℕ)
    {s : ℤ} (hs : 2 ≤ s) : Mono (baseEdgeStepMono E hQ1 n hs) := by
  have : IsIso ((E.page s hs).sc ((n : ℤ), 0)).homologyπ :=
    ((E.page s hs).sc ((n : ℤ), 0)).isIso_homologyπ (baseEdge_incoming_zero E hQ1 n hs)
  dsimp only [baseEdgeStepMono]
  infer_instance

private theorem baseEdgeStepMono_exact_g
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) homologicalSSShape 2)
    (hQ1 : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2 le_rfl).X (p, q))) (n : ℕ)
    {s : ℤ} (hs : 2 ≤ s) :
    Function.Exact (baseEdgeStepMono E hQ1 n hs).hom
      (((E.page s hs).sc ((n : ℤ), 0)).g).hom := by
  let S := (E.page s hs).sc ((n : ℤ), 0)
  have : IsIso S.homologyπ := S.isIso_homologyπ (baseEdge_incoming_zero E hQ1 n hs)
  refine fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ by
    have h0 : baseEdgeStepMono E hQ1 n hs ≫ S.g = 0 := by
      dsimp only [baseEdgeStepMono, S]
      rw [Category.assoc, Category.assoc, S.iCycles_g, Limits.comp_zero, Limits.comp_zero]
    rw [← hy]
    exact congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom h0)) y⟩
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff (ShortComplex.mk S.iCycles S.g
    S.iCycles_g)).1 (ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel) x hx
  refine ⟨(E.iso s (s + 1) (n, 0) rfl hs).hom (S.homologyπ z), ?_⟩
  change ((E.iso s (s + 1) (n, 0) rfl hs).hom ≫ (E.iso s (s + 1) (n, 0) rfl hs).inv ≫
    inv S.homologyπ ≫ S.iCycles) (S.homologyπ z) = x
  rw [Iso.hom_inv_id_assoc]
  change (S.homologyπ ≫ inv S.homologyπ ≫ S.iCycles) z = x
  rw [IsIso.hom_inv_id_assoc]
  exact hz

/-- **Quantitative Bottom-Edge Transfer Theorem.** In a first-quadrant homological spectral
sequence, `P ^ eInf` killing `E^{r'}_{n, 0}` and `P ^ (eOut s)` killing `E²_{n - s, s - 1}`
(`2 ≤ s ≤ n`) imply `P ^ (eInf + ∑ s ∈ Icc 2 n, eOut s)` kills `E²_{n, 0}`. -/
theorem baseEdgeMono_isKilledByPolyPowerExp
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) homologicalSSShape 2)
    (hQ1 : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((E.page 2 le_rfl).X (p, q)))
    (P : Polynomial ℤ) (n : ℕ) (r' : ℤ) (hr' : 2 ≤ r') (eInf : ℕ) (eOut : ℕ → ℕ)
    (hInf : isKilledByPolyPowerExp P eInf ((E.page r' hr').X (n, 0)))
    (hOut : ∀ s ∈ Finset.Icc 2 n, isKilledByPolyPowerExp P (eOut s)
      ((E.page 2 le_rfl).X (((n - s : ℕ) : ℤ), ((s - 1 : ℕ) : ℤ)))) :
    isKilledByPolyPowerExp P (eInf + ∑ s ∈ Finset.Icc 2 n, eOut s)
      ((E.page 2 le_rfl).X (n, 0)) := by
  have hcast : ∀ {r₁ r₂ : ℤ} {h₁ : 2 ≤ r₁} {h₂ : 2 ≤ r₂} {e : ℕ},
      r₁ = r₂ → isKilledByPolyPowerExp P e ((E.page r₁ h₁).X (n, 0)) →
      isKilledByPolyPowerExp P e ((E.page r₂ h₂).X (n, 0)) := by
    rintro r₁ _ _ _ _ rfl h
    exact h
  suffices h : ∀ (k eR : ℕ),
      isKilledByPolyPowerExp P eR ((E.page (2 + k) (by omega)).X (n, 0)) →
      isKilledByPolyPowerExp P
        (eR + ∑ t ∈ Finset.range k, if 2 + t ≤ n then eOut (2 + t) else 0)
        ((E.page 2 le_rfl).X (n, 0)) by
    obtain ⟨k, rfl⟩ := Int.le.dest hr'
    have hle : eInf + ∑ t ∈ Finset.range k, (if 2 + t ≤ n then eOut (2 + t) else 0) ≤
        eInf + ∑ s ∈ Finset.Icc 2 n, eOut s := by
      refine Nat.add_le_add_left ?_ eInf
      rw [← Finset.sum_filter,
        ← Finset.sum_image (g := (2 + ·)) fun _ _ _ _ h ↦ by
          dsimp at h
          omega]
      exact Finset.sum_le_sum_of_subset fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_Icc]
        omega
    intro x
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, h k eInf hInf x, smul_zero]
  intro k
  induction k with
  | zero =>
    intro eR heR
    simpa using hcast (by omega) heR
  | succ k ih =>
    intro eR heR
    let s : ℤ := 2 + k
    have hs : 2 ≤ s := by omega
    let S := (E.page s hs).sc ((n : ℤ), 0)
    have hex := baseEdgeStepMono_exact_g E hQ1 n hs
    have heR' : isKilledByPolyPowerExp P eR
        ((E.page (s + 1) (hs.trans (Int.le_add_one le_rfl))).X (n, 0)) :=
      hcast (show (2 + ((k + 1 : ℕ) : ℤ)) = s + 1 by omega) heR
    rw [Finset.sum_range_succ, ← add_assoc]
    by_cases hsn : 2 + k ≤ n
    · simp only [hsn, ↓reduceIte]
      rw [add_right_comm]
      have hT : isKilledByPolyPowerExp P (eOut (2 + k)) S.X₃ := by
        have hnext : (homologicalSSShape s).next (n, 0) =
            (((n - (2 + k) : ℕ) : ℤ), (((2 + k) - 1 : ℕ) : ℤ)) :=
          ComplexShape.next_eq' _ (show (ComplexShape.up' (-s, s - 1)).Rel (n, 0) _ by
            rw [ComplexShape.up'_Rel, Prod.ext_iff]
            dsimp [s]
            omega)
        change isKilledByPolyPowerExp P _ ((E.page s hs).X ((homologicalSSShape s).next (n, 0)))
        rw [hnext]
        exact spectralSequence_page_isKilledByPolyPowerExp_of_le E P _ le_rfl
          (hOut (2 + k) (Finset.mem_Icc.mpr ⟨by omega, hsn⟩)) s hs
      exact ih (eR + eOut (2 + k)) fun x ↦ by
        obtain ⟨y, hy⟩ := (hex ((P ^ eOut (2 + k)) • x)).mp (by rw [map_smul, hT (S.g x)])
        rw [pow_add, mul_smul, ← hy, ← map_smul, heR' y, map_zero]
    · simp only [hsn, ↓reduceIte, add_zero]
      have hg0 : S.g = 0 := by
        by_cases hrel : (homologicalSSShape s).Rel (n, 0) ((homologicalSSShape s).next (n, 0))
        · have hneg : ((homologicalSSShape s).next (n, 0)).1 < 0 := by
            change (ComplexShape.up' (-s, s - 1)).Rel (n, 0) _ at hrel
            rw [ComplexShape.up'_Rel, Prod.ext_iff] at hrel
            dsimp [s] at hrel ⊢
            omega
          exact (E.prop_page_X_of_le IsZero le_rfl (hQ1 _ _ (Or.inl hneg)) s hs).eq_of_tgt _ _
        · exact (E.page s hs).shape _ _ hrel
      exact ih eR fun x ↦ by
        obtain ⟨y, hy⟩ := (hex x).mp (hg0.symm ▸ rfl)
        rw [← hy, ← map_smul, heR' y, map_zero]

/-- Strict fiber endomorphism `p.fiber b₀ ⟶ p.fiber b₀` induced by commuting `(φE, φB)`. -/
@[expose] def fiberEndMap {E B : TopCat.{u}} (p : E ⟶ B) (b₀ : B) (φE : E ⟶ E)
    (φB : B ⟶ B) (hcomm : φE ≫ p = p ≫ φB) (hfix : φB b₀ = b₀) : p.fiber b₀ ⟶ p.fiber b₀ :=
  TopCat.ofHom
    ⟨fun z ↦ ⟨φE z.1, by
        change p (φE z.1) = b₀
        rw [← ConcreteCategory.comp_apply, hcomm, ConcreteCategory.comp_apply,
          show p z.1 = b₀ from z.2, hfix]⟩,
     (φE.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Underlying point action of `fiberEndMap`. -/
@[simp] theorem fiberEndMap_coe {E B : TopCat.{u}} (p : E ⟶ B) (b₀ : B) (φE : E ⟶ E)
    (φB : B ⟶ B) (hcomm : φE ≫ p = p ≫ φB) (hfix : φB b₀ = b₀) (z : p.fiber b₀) :
    (fiberEndMap p b₀ φE φB hcomm hfix z : E) = φE z.1 := rfl

/-- Equivariance of `singularHomologyIntMap d p` from a strictly commuting square. -/
theorem singularHomologyIntMap_comm {E B : TopCat.{0}} {p : E ⟶ B} {φE : E ⟶ E} {φB : B ⟶ B}
    (hcomm : φE ≫ p = p ≫ φB) (d : ℕ) :
    (singularHomologyIntMap d p).comp (singularHomologyIntMap d φE) =
      (singularHomologyIntMap d φB).comp (singularHomologyIntMap d p) := by
  rw [← singularHomologyIntMap_comp, ← singularHomologyIntMap_comp, hcomm]

/-- **Equivariant Homological Serre Spectral Sequence** data for a continuous map `p : E ⟶ B`,
basepoint `b₀ : B`, and strictly commuting endomorphisms `(φE, φB)` fixing `b₀`. -/
structure EquivariantSerreSS {E B : TopCat.{0}} (p : E ⟶ B) (b₀ : B) (φE : E ⟶ E)
    (φB : B ⟶ B) (hcomm : φE ≫ p = p ≫ φB) (hfix : φB b₀ = b₀) where
  /-- The `ℤ[X]`-equivariant homological spectral sequence starting at `E²`. -/
  ss : SpectralSequence (ModuleCat.{0} (Polynomial ℤ)) homologicalSSShape 2
  /-- First-quadrant vanishing on `E²`. -/
  firstQuadrant : ∀ r q : ℤ, r < 0 ∨ q < 0 → IsZero ((ss.page 2 le_rfl).X (r, q))
  /-- Stabilization page `rInf d ≥ 2` in total degree `d`. -/
  rInf : ℕ → ℤ
  /-- Stabilization page lower bound. -/
  two_le_rInf : ∀ d : ℕ, 2 ≤ rInf d
  /-- Ascending `ℤ[X]`-submodule filtration on `H_d(E; ℤ)`. -/
  filtration : ∀ d : ℕ,
    ℕ → Submodule (Polynomial ℤ) (aevalModuleObj (singularHomologyIntMap d φE))
  /-- Filtration starts at `⊥`. -/
  filtration_zero : ∀ d : ℕ, filtration d 0 = ⊥
  /-- Filtration monotonicity. -/
  filtration_mono : ∀ d r, r ≤ d → filtration d r ≤ filtration d (r + 1)
  /-- Filtration exhaustiveness. -/
  filtration_top : ∀ d : ℕ, filtration d (d + 1) = ⊤
  /-- Off-bottom-row graded piece injections `F_{r+1}/F_r ↪ E^{rInf}_{r, d - r}`. -/
  gradedQuotIso : ∀ d r, r < d →
    ∃ q : ModuleCat.of (Polynomial ℤ) (filtration d (r + 1)) ⟶
        (ss.page (rInf d) (two_le_rInf d)).X (r, (d : ℤ) - r),
      ∀ x : filtration d (r + 1),
        q x = 0 ↔ (x : aevalModuleObj (singularHomologyIntMap d φE)) ∈ filtration d r
  /-- Bottom-edge factorization `H_d(E) ↠ E^{rInf}_{d, 0} ↪ E²_{d, 0} ≅ H_d(B)`. -/
  edgeFactor : ∀ d : ℕ,
    ∃ (edgeTop : aevalModuleObj (singularHomologyIntMap d φE) ⟶
        (ss.page (rInf d) (two_le_rInf d)).X (d, 0))
      (edgeMono : (ss.page (rInf d) (two_le_rInf d)).X (d, 0) ⟶
        (ss.page 2 le_rfl).X (d, 0))
      (baseIso : (ss.page 2 le_rfl).X (d, 0) ≅ aevalModuleObj (singularHomologyIntMap d φB)),
      Epi edgeTop ∧ Mono edgeMono ∧
      aevalModuleHom (singularHomologyIntMap d p) (singularHomologyIntMap_comm hcomm d) =
        edgeTop ≫ edgeMono ≫ baseIso.hom ∧
      LinearMap.ker edgeTop.hom = filtration d d
  /-- Fiber-edge `ℤ[X]`-isomorphism `E²_{0, q} ≅ H_q(F; ℤ)`. -/
  fiberEdgeIso : ∀ q : ℕ, (ss.page 2 le_rfl).X (0, q) ≅
    aevalModuleObj (singularHomologyIntMap q (fiberEndMap p b₀ φE φB hcomm hfix))
  /-- Equivariant UCT exact sequence identifying `E²_{r, q}` for `r ≥ 1`. -/
  uctExact : ∀ (r q : ℕ), 1 ≤ r →
    ∃ (ι : ((singularHomologyInt r B ⊗ singularHomologyInt q (p.fiber b₀)) :
          ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)))
      (π : ModuleCat.of ℤ ((ss.page 2 le_rfl).X (r, q)) ⟶
        (((Tor (ModuleCat.{0} ℤ) 1).obj (singularHomologyInt (r - 1) B)).obj
          (singularHomologyInt q (p.fiber b₀)))),
      Function.Exact ι.hom π.hom ∧
      ι.hom.comp ((ModuleCat.ofHom (singularHomologyIntMap r φB)) ⊗ₘ
        (ModuleCat.ofHom (singularHomologyIntMap q (fiberEndMap p b₀ φE φB hcomm hfix)))).hom =
        (polyXEnd (M := _)).comp ι.hom ∧
      π.hom.comp (polyXEnd (M := _)) =
        (torEnd 1 (ModuleCat.ofHom (singularHomologyIntMap (r - 1) φB))
          (ModuleCat.ofHom (singularHomologyIntMap q
            (fiberEndMap p b₀ φE φB hcomm hfix)))).comp π.hom

/-- Degree-`d` slice of `EquivariantSerreSS` as an `EquivariantBaseEdgeSS`. -/
@[expose] def EquivariantSerreSS.toBaseEdgeSS {E B : TopCat.{0}} {p : E ⟶ B} {b₀ : B}
    {φE : E ⟶ E} {φB : B ⟶ B} {hcomm : φE ≫ p = p ≫ φB} {hfix : φB b₀ = b₀}
    (S : EquivariantSerreSS p b₀ φE φB hcomm hfix) (d : ℕ) :
    EquivariantBaseEdgeSS d
      (aevalModuleHom (singularHomologyIntMap d p) (singularHomologyIntMap_comm hcomm d)) :=
  ⟨S.ss, S.firstQuadrant, S.rInf d, S.two_le_rInf d, S.filtration d, S.filtration_zero d,
   S.filtration_mono d, S.filtration_top d,
   (fun r hr ↦ let ⟨q, hq⟩ := S.gradedQuotIso d r hr; ⟨q, fun x hx ↦ (hq x).mp hx⟩),
   let ⟨a, b, c, _, d, e, f⟩ := S.edgeFactor d
   ⟨a, b, c, d, e, f⟩⟩

/-- Underlying spectral sequence of `EquivariantSerreSS.toBaseEdgeSS`. -/
@[simp] theorem EquivariantSerreSS.toBaseEdgeSS_ss {E B : TopCat.{0}} {p : E ⟶ B} {b₀ : B}
    {φE : E ⟶ E} {φB : B ⟶ B} {hcomm : φE ≫ p = p ≫ φB} {hfix : φB b₀ = b₀}
    (S : EquivariantSerreSS p b₀ φE φB hcomm hfix) (d : ℕ) :
    (S.toBaseEdgeSS d).ss = S.ss := rfl

/-- Quantitative kernel annihilation in `EquivariantSerreSS`. -/
theorem EquivariantSerreSS.ker_hasWeightRangeExp {E B : TopCat.{0}} {p : E ⟶ B} {b₀ : B}
    {φE : E ⟶ E} {φB : B ⟶ B} {hcomm : φE ≫ p = p ≫ φB} {hfix : φB b₀ = b₀}
    (S : EquivariantSerreSS p b₀ φE φB hcomm hfix) (d : ℕ) {k : ℤ} {a b : ℕ}
    (eRow : ℕ → ℕ) (hE2 : ∀ r < d, isKilledByPolyPowerExp (weightPoly k a b) (eRow r)
      ((S.ss.page 2 le_rfl).X (r, (d : ℤ) - r))) :
    HasWeightRangeExp (restrictKer (singularHomologyIntMap d p)
        (singularHomologyIntMap_comm hcomm d)) k a b (∑ r ∈ Finset.range d, eRow r) := by
  let hp := singularHomologyIntMap_comm hcomm d
  let π := aevalModuleHom (singularHomologyIntMap d p) hp
  have hker_eq : LinearMap.ker π.hom = S.filtration d d := (S.toBaseEdgeSS d).ker_eq_filtration
  have hker_poly : HasWeightRangeExp (polyXEnd (M := LinearMap.ker π.hom)) k a b
      (∑ r ∈ Finset.range d, eRow r) :=
    HasWeightRangeExp.of_filtration _ k a b d
      (fun r ↦ ((S.filtration d r).restrictScalars ℤ).comap
        ((Submodule.subtype (LinearMap.ker π.hom)).restrictScalars ℤ)) eRow
      (by
        ext x
        simp [S.filtration_zero])
      (by
        ext x
        simp [← hker_eq, x.2]) fun r hr x hx ↦ by
        have hpage := spectralSequence_page_isKilledByPolyPowerExp_of_le S.ss (weightPoly k a b)
          (eRow r) le_rfl (hE2 r hr) (S.rInf d) (S.two_le_rInf d)
        obtain ⟨q, hq⟩ := S.gradedQuotIso d r hr
        change ((((Polynomial.aeval (polyXEnd (M := LinearMap.ker π.hom))
          (weightPoly k a b)) ^ eRow r) x).1 : _) ∈ S.filtration d r
        rw [← map_pow, aeval_polyXEnd]
        exact (hq ⟨_, (S.filtration d (r + 1)).smul_mem _ hx⟩).mp
          (by change q (((weightPoly k a b) ^ eRow r) •
                (⟨x.1, hx⟩ : S.filtration d (r + 1))) = 0
              rw [map_smul, hpage])
  intro x
  apply Subtype.ext
  let y : LinearMap.ker π.hom := ⟨Module.AEval'.of (singularHomologyIntMap d φE) x.1, by
    change Module.AEval'.of (singularHomologyIntMap d φB) (singularHomologyIntMap d p x.1) = 0
    rw [LinearMap.mem_ker.mp x.2, map_zero]⟩
  have hy := congrArg (fun z : LinearMap.ker π.hom ↦
    (Module.AEval'.of (singularHomologyIntMap d φE)).symm z.1) (hker_poly y)
  rw [← map_pow, aeval_polyXEnd, Submodule.coe_smul, ZeroMemClass.coe_zero, map_zero,
    aeval_of_symm_smul (singularHomologyIntMap d φE), LinearEquiv.symm_apply_apply] at hy
  rw [← map_pow]
  exact (LinearMap.congr_fun (comp_aeval_eq_aeval_comp
    (ψA := restrictKer (singularHomologyIntMap d p) hp) (ψB := singularHomologyIntMap d φE)
    (kerValHom (singularHomologyIntMap d p)) (LinearMap.ext fun w ↦ restrictKer_coe _ hp w)
    ((weightPoly k a b) ^ (∑ r ∈ Finset.range d, eRow r))) x).trans hy

/-- Quantitative bottom-edge transfer in `EquivariantSerreSS`. -/
theorem EquivariantSerreSS.base_hasWeightRangeExp {E B : TopCat.{0}} {p : E ⟶ B} {b₀ : B}
    {φE : E ⟶ E} {φB : B ⟶ B} {hcomm : φE ≫ p = p ≫ φB} {hfix : φB b₀ = b₀}
    (S : EquivariantSerreSS p b₀ φE φB hcomm hfix) (d : ℕ) {k : ℤ} {a b eE : ℕ}
    (eOut : ℕ → ℕ) (hE : HasWeightRangeExp (singularHomologyIntMap d φE) k a b eE)
    (hOut : ∀ s ∈ Finset.Icc 2 d, isKilledByPolyPowerExp (weightPoly k a b) (eOut s)
      ((S.ss.page 2 le_rfl).X (((d - s : ℕ) : ℤ), ((s - 1 : ℕ) : ℤ)))) :
    HasWeightRangeExp (singularHomologyIntMap d φB) k a b
      (eE + ∑ s ∈ Finset.Icc 2 d, eOut s) := by
  obtain ⟨edgeTop, _, baseIso, _, _, _, _⟩ := S.edgeFactor d
  have hB_poly := (isKilledByPolyPowerExp (weightPoly k a b) _).prop_of_iso baseIso
    (baseEdgeMono_isKilledByPolyPowerExp S.ss S.firstQuadrant (weightPoly k a b) d
      (S.rInf d) (S.two_le_rInf d) eE eOut ((isKilledByPolyPowerExp (weightPoly k a b)
      eE).prop_of_epi edgeTop (aevalModuleObj_isKilledByPolyPowerExp hE)) hOut)
  intro x
  have hx := congrArg (Module.AEval'.of (singularHomologyIntMap d φB)).symm
    (hB_poly (Module.AEval'.of (singularHomologyIntMap d φB) x))
  rwa [aeval_of_symm_smul (singularHomologyIntMap d φB), LinearEquiv.symm_apply_apply,
    map_pow, map_zero] at hx

/-- Unconditional vanishing of `H_q(X; ℤ)` below connectivity `n` (`1 ≤ q < n`). -/
theorem subsingleton_singularHomologyInt_of_connected {X : TopCat.{0}} [PathConnectedSpace X]
    (x₀ : X) {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q < n)
    (hconn : ∀ k < n, Subsingleton (π_ k X x₀)) : Subsingleton (singularHomologyInt q X) := by
  let c : TopCat.of PUnit.{1} ⟶ X := TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀)
  have hc : c.hom.IsNConnected (n - 1) :=
    ⟨fun y ↦ ⟨PUnit.unit, PathConnectedSpace.joined x₀ y⟩,
     fun _ _ _ ↦ Function.injective_of_subsingleton _,
     fun k hk _ ↦ @Function.surjective_to_subsingleton _ _ _ (hconn k (by omega)) _⟩
  have hpt : Subsingleton (singularHomologyInt q (TopCat.of PUnit.{1})) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) _ (by omega))
  exact @Function.Surjective.subsingleton _ _ _ hpt
    ((ModuleCat.epi_iff_surjective _).1 (hc.epi_singularHomologyMap ℤ (m := q) (by omega)))

private theorem mapOfEq_eq_pi1Map {X Y : TopCat.{0}} (f : X ⟶ Y) {x : X} {y : Y} (hf : f x = y)
    (g : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f.hom hf g =
      HomotopyGroup.pi1MulEquivFundamentalGroup
        (HomotopyGroup.map f.hom hf (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)) := by
  subst hf
  rw [FundamentalGroup.mapOfEq_rfl]
  obtain ⟨γ⟩ := g
  induction γ using Path.Homotopic.Quotient.ind with | mk p =>
  let q0 : Ω^ (Fin 1) X x := (genLoopEquivOfUnique (Fin 1)).symm p
  let a0 : π_ 1 X x := ⟦q0⟧
  have hq0 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
      HomotopyGroup.pi1MulEquivFundamentalGroup a0 := by
    change _ = FundamentalGroup.fromPath (.mk (genLoopEquivOfUnique (Fin 1) q0))
    simp [q0]
  change FundamentalGroup.map f.hom x (FundamentalGroup.fromPath (.mk p)) =
    HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map f.hom rfl
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath (.mk p))))
  rw [FundamentalGroup.map_fromPath f.hom x p, hq0, MulEquiv.symm_apply_apply]
  change _ = HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map f.hom rfl ⟦q0⟧)
  rw [HomotopyGroup.map_mk]
  change _ = FundamentalGroup.fromPath (.mk (genLoopEquivOfUnique (Fin 1) _))
  congr 2
  ext t
  change f.hom (p t) = (GenLoop.map f.hom rfl q0) (fun _ ↦ t)
  rw [GenLoop.map_apply]
  exact congrArg f.hom
    (congrFun (congrArg DFunLike.coe ((genLoopEquivOfUnique (Fin 1)).apply_symm_apply p)) t).symm

/-- Unconditional bottom-degree weight-1 action `[k]_* = k • id` on `H_n(K(G, n); ℤ)`
(`n ≥ 1`, `k : ℤ`). -/
theorem singularHomologyIntMap_eilenbergMacLane_bottom {n : ℕ} [NeZero n]
    {G : Type u} [CommGroup G] {F : TopCat.{0}} {y₀ : F}
    (hK : IsEilenbergMacLaneSpace G n F y₀) {φ : F ⟶ F} (hφ : φ y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ n F y₀, HomotopyGroup.map φ.hom hφ a = a ^ k) :
    singularHomologyIntMap n φ =
      k • (LinearMap.id : Module.End ℤ (singularHomologyInt n F)) := by
  have : PathConnectedSpace F := hK.pathConnectedSpace
  rcases n with _ | _ | m
  · exact (NeZero.ne 0 rfl).elim
  · let eH := TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := F) y₀
    ext z
    obtain ⟨a, rfl⟩ := eH.surjective z
    induction a using Additive.rec with | ofMul a =>
    induction a using Quot.ind with | mk g =>
    have hg : FundamentalGroup.mapOfEq φ.hom hφ g = g ^ k := by
      rw [mapOfEq_eq_pi1Map φ hφ g, hact, map_zpow, MulEquiv.apply_symm_apply]
    dsimp only [eH]
    rw [Group.Abelianization.mk_eq_of]
    change (HomologicalComplex.homologyMap ((singularChains ℤ).map φ) 1).hom _ = _
    have hpow : Additive.ofMul ((Group.Abelianization.of g) ^ k) =
        k • Additive.ofMul (Group.Abelianization.of g) := ofMul_zpow k _
    rw [TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv_mapOfEq φ hφ
        (Additive.ofMul (Group.Abelianization.of g)), toMul_ofMul, Group.Abelianization.map_of,
      hg, map_zpow, hpow, map_zsmul]
    rfl
  · let eH := HomotopyGroup.hurewiczAddEquiv (X := F) (x := y₀) (n := m)
      fun _ hr ↦ hK.subsingleton_homotopyGroup (by omega)
    ext z
    obtain ⟨a, rfl⟩ := eH.surjective z
    induction a using Additive.rec with | ofMul a =>
    change singularHomologyIntMap (m + 2) φ (eH (Additive.ofMul a)) =
      k • eH (Additive.ofMul a)
    dsimp only [eH]
    rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom, singularHomologyIntMap_eq]
    have hnat : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj
          (ModuleCat.of ℤ ℤ)).map φ).hom
          (HomotopyGroup.hurewiczIntHom F y₀ (m + 1) (Additive.ofMul a)) =
        HomotopyGroup.hurewiczIntHom F y₀ (m + 1)
          (Additive.ofMul (HomotopyGroup.map φ.hom hφ a)) :=
      (HomotopyGroup.hurewiczIntHom_map φ.hom hφ (n := m + 1) a).symm
    have hpow : Additive.ofMul (a ^ k) = k • Additive.ofMul a := ofMul_zpow k a
    rw [hnat, hact a, hpow, map_zsmul]

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerrePowerWeight

end
