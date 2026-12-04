/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Shuffles
public import PaperLib.Algebra.Homology.LinearContraction

import Mathlib.Algebra.BigOperators.Fin

/-!
# Homotopy Transfer of Lie Algebra Modules Along a Contraction

Proves the characteristic-free homotopy transfer theorem for Lie algebra modules acting on an
internally $\mathbb{Z}$-graded cochain complex along a `TauCeti.LinearContraction`:

1. **Planar tree operators and alternatized brackets** (`DifferentialGraded.htOp`,
   `DifferentialGraded.homotopyTransferMultilinear`,
   `DifferentialGraded.homotopyTransferBracket`): builds the multilinear alternating action maps
   `T_{p+1}` by alternatizing `p ∘ ρ(x₀) ∘ h ∘ ρ(x₁) ∘ ⋯ ∘ h ∘ ρ(x_p) ∘ i`.
2. **Homotopy transfer theorem** (`DifferentialGraded.isLInfinityModule_homotopyTransfer`):
   establishes all $L_\infty$-module identities via an exact telescoping identity for `[d_M, htOp]`
   combined with the unshuffle and Chevalley–Eilenberg permutation bijections.
3. **Bounded-degree truncation** (`DifferentialGraded.homotopyTransferBracket_eq_zero_of_bounded`):
   if the retract grading `𝒩` is supported in degrees `[a, b]`, then `T_p = 0` for
   `(p : ℤ) > b - a`.

## Main declarations

* `DifferentialGraded.htOp`, `DifferentialGraded.homotopyTransferMultilinear`,
  `DifferentialGraded.homotopyTransferBracket`.
* `DifferentialGraded.isLInfinityModule_homotopyTransfer`,
  `DifferentialGraded.homotopyTransferBracket_eq_zero_of_bounded`.
-/

@[expose] public section

namespace DifferentialGraded

open TauCeti

section HomotopyTransfer

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

private lemma linearMap_sum_comp {ι P Q S : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] [AddCommMonoid S] [Module R S]
    (s : Finset ι) (f : ι → (P →ₗ[R] Q)) (g : S →ₗ[R] P) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, (f i ∘ₗ g) := by
  ext x
  simp [LinearMap.sum_apply]

private lemma linearMap_comp_sum {ι P Q S : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] [AddCommMonoid S] [Module R S]
    (g : Q →ₗ[R] S) (s : Finset ι) (f : ι → (P →ₗ[R] Q)) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, (g ∘ₗ f i) := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

/-- Unalternatized tree operator `ρ (x 0) ∘ h ∘ ρ (x 1) ∘ ⋯ ∘ h ∘ ρ (x p)` on `M`. -/
def htOp (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) :
    ∀ p : ℕ, (Fin (p + 1) → L) → (M →ₗ[R] M)
  | 0, x => ρ (x 0)
  | p + 1, x => ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOp c ρ p (Fin.tail x)

@[simp, grind =]
theorem htOp_zero (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    (x : Fin 1 → L) : htOp c ρ 0 x = ρ (x 0) := rfl

@[simp, grind =]
theorem htOp_succ (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) (p : ℕ)
    (x : Fin (p + 2) → L) :
    htOp c ρ (p + 1) x = ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOp c ρ p (Fin.tail x) := rfl

private lemma htOp_map_update_add (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) :
    ∀ (p : ℕ) (x : Fin (p + 1) → L) (i : Fin (p + 1)) (u v : L),
      htOp c ρ p (Function.update x i (u + v)) =
        htOp c ρ p (Function.update x i u) + htOp c ρ p (Function.update x i v)
  | 0, x, i, u, v => by
    fin_cases i
    simp [map_add]
  | p + 1, x, i, u, v => by
    cases i using Fin.cases with
    | zero =>
      simp only [htOp_succ, Function.update_self, Fin.tail_update_zero, map_add,
        LinearMap.add_comp]
    | succ i' =>
      simp only [htOp_succ, Function.update_of_ne (Fin.succ_ne_zero i').symm, Fin.tail_update_succ,
        htOp_map_update_add c ρ p (Fin.tail x) i' u v, LinearMap.comp_add]

private lemma htOp_map_update_smul (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) :
    ∀ (p : ℕ) (x : Fin (p + 1) → L) (i : Fin (p + 1)) (a : R) (u : L),
      htOp c ρ p (Function.update x i (a • u)) = a • htOp c ρ p (Function.update x i u)
  | 0, x, i, a, u => by
    fin_cases i
    simp [map_smul]
  | p + 1, x, i, a, u => by
    cases i using Fin.cases with
    | zero =>
      simp only [htOp_succ, Function.update_self, Fin.tail_update_zero, map_smul,
        LinearMap.smul_comp]
    | succ i' =>
      simp only [htOp_succ, Function.update_of_ne (Fin.succ_ne_zero i').symm, Fin.tail_update_succ,
        htOp_map_update_smul c ρ p (Fin.tail x) i' a u, LinearMap.comp_smul]

private lemma htOp_map_update_add' (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    (p : ℕ) (d : DecidableEq (Fin (p + 1))) (x : Fin (p + 1) → L) (i : Fin (p + 1)) (u v : L) :
    htOp c ρ p (@Function.update _ (fun _ ↦ L) d x i (u + v)) =
      htOp c ρ p (@Function.update _ (fun _ ↦ L) d x i u) +
        htOp c ρ p (@Function.update _ (fun _ ↦ L) d x i v) := by
  have h := htOp_map_update_add c ρ p x i u v
  have hcongr : ∀ w : L,
      @Function.update _ (fun _ ↦ L) d x i w =
        @Function.update _ (fun _ ↦ L) (instDecidableEqFin (p + 1)) x i w := by
    intro w
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  simpa only [hcongr] using h

private lemma htOp_map_update_smul' (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    (p : ℕ) (d : DecidableEq (Fin (p + 1))) (x : Fin (p + 1) → L) (i : Fin (p + 1)) (a : R)
    (u : L) :
    htOp c ρ p (@Function.update _ (fun _ ↦ L) d x i (a • u)) =
      a • htOp c ρ p (@Function.update _ (fun _ ↦ L) d x i u) := by
  have h := htOp_map_update_smul c ρ p x i a u
  have hcongr : ∀ w : L,
      @Function.update _ (fun _ ↦ L) d x i w =
        @Function.update _ (fun _ ↦ L) (instDecidableEqFin (p + 1)) x i w := by
    intro w
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  simpa only [hcongr] using h

/-- Raw multilinear homotopy-transfer map `x ↦ c.proj ∘ htOp c ρ p x ∘ c.incl`. -/
def homotopyTransferMultilinear (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    (p : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin (p + 1) ↦ L) (N →ₗ[R] N) where
  toFun x := c.proj ∘ₗ htOp c ρ p x ∘ₗ c.incl
  map_update_add' := fun {hdec} x i u v ↦ by
    rw [htOp_map_update_add' c ρ p hdec x i u v, LinearMap.add_comp, LinearMap.comp_add]
  map_update_smul' := fun {hdec} x i a u ↦ by
    rw [htOp_map_update_smul' c ρ p hdec x i a u, RingHom.id_apply, LinearMap.smul_comp,
      LinearMap.comp_smul]

@[simp, grind =]
theorem homotopyTransferMultilinear_apply (c : LinearContraction dM dN)
    (ρ : L →ₗ⁅R⁆ Module.End R M) (p : ℕ) (x : Fin (p + 1) → L) :
    homotopyTransferMultilinear c ρ p x = c.proj ∘ₗ htOp c ρ p x ∘ₗ c.incl := rfl

/-- The **transferred $L_\infty$-module brackets** `T_{p+1} : ⋀^{p+1} L → End_R(N)` obtained by
alternatizing `homotopyTransferMultilinear c ρ p`. -/
def homotopyTransferBracket (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    (p : ℕ) : AlternatingMap R L (N →ₗ[R] N) (Fin (p + 1)) :=
  (homotopyTransferMultilinear c ρ p).alternatization

/-- Definitional formula for `homotopyTransferBracket`. -/
theorem homotopyTransferBracket_def (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    (p : ℕ) :
    homotopyTransferBracket c ρ p = (homotopyTransferMultilinear c ρ p).alternatization := rfl

/-- Pointwise sum formula for `homotopyTransferBracket`. -/
theorem homotopyTransferBracket_apply (c : LinearContraction dM dN)
    (ρ : L →ₗ⁅R⁆ Module.End R M) (p : ℕ) (x : Fin (p + 1) → L) :
    homotopyTransferBracket c ρ p x =
      ∑ σ : Equiv.Perm (Fin (p + 1)),
        Equiv.Perm.sign σ • (c.proj ∘ₗ htOp c ρ p (x ∘ σ) ∘ₗ c.incl) := by
  rw [homotopyTransferBracket_def]
  simp [MultilinearMap.alternatization_apply, Function.comp_def]

/-- Arity-`1` evaluation of `homotopyTransferBracket`. -/
@[simp]
theorem homotopyTransferBracket_zero_apply (c : LinearContraction dM dN)
    (ρ : L →ₗ⁅R⁆ Module.End R M) (x : Fin 1 → L) :
    homotopyTransferBracket c ρ 0 x = c.proj ∘ₗ ρ (x 0) ∘ₗ c.incl := by
  rw [homotopyTransferBracket_apply]
  simp

private lemma htOp_congr (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    {p q : ℕ} (hpq : p = q) (x : Fin (p + 1) → L) (y : Fin (q + 1) → L)
    (hxy : ∀ i : Fin (p + 1), x i = y ⟨i.val, by omega⟩) :
    htOp c ρ p x = htOp c ρ q y := by
  subst hpq
  congr 1
  ext i
  exact hxy i

private def htOpMerged (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) :
    ∀ (n : ℕ), Fin (n + 1) → (Fin (n + 2) → L) → (M →ₗ[R] M)
  | 0, _, x => ρ (x 0) ∘ₗ ρ (x 1)
  | n + 1, j, x =>
    Fin.cases (ρ (x 0) ∘ₗ htOp c ρ (n + 1) (Fin.tail x))
      (fun j' ↦ ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOpMerged c ρ n j' (Fin.tail x)) j

private def htOpSplit (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) (n : ℕ)
    (j : Fin (n + 1)) (x : Fin (n + 2) → L) : M →ₗ[R] M :=
  htOp c ρ j.val (fun k ↦ x (Fin.castLE (by omega) k)) ∘ₗ c.incl ∘ₗ c.proj ∘ₗ
    htOp c ρ (n - j.val) (fun k ↦ x ⟨j.val + 1 + k.val, by omega⟩)

private lemma dM_comp_htOp_sub (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M)
    (hcomm : ∀ l : L, dM ∘ₗ ρ l = ρ l ∘ₗ dM) :
    ∀ (n : ℕ) (x : Fin (n + 2) → L),
      dM ∘ₗ htOp c ρ (n + 1) x - (-1 : ℤ) ^ (n + 1) • (htOp c ρ (n + 1) x ∘ₗ dM) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          (htOpMerged c ρ n j x - htOpSplit c ρ n j x)
  | 0, x => by
    have htl : Fin.tail x 0 = x 1 := rfl
    rw [Fin.sum_univ_one]
    simp only [htOp_succ, htOp_zero, htl, zero_add, pow_one, neg_smul, one_smul, sub_neg_eq_add,
      Fin.val_zero, pow_zero, htOpMerged, htOpSplit, Nat.sub_zero]
    have h1' : dM ∘ₗ ρ (x 0) ∘ₗ c.homotopy ∘ₗ ρ (x 1) =
        ρ (x 0) ∘ₗ dM ∘ₗ c.homotopy ∘ₗ ρ (x 1) := by
      simp only [← LinearMap.comp_assoc, hcomm (x 0)]
    have h2' : (ρ (x 0) ∘ₗ c.homotopy ∘ₗ ρ (x 1)) ∘ₗ dM =
        ρ (x 0) ∘ₗ c.homotopy ∘ₗ dM ∘ₗ ρ (x 1) := by
      simp only [LinearMap.comp_assoc, hcomm (x 1)]
    have hcomp : dM ∘ₗ (ρ (x 0) ∘ₗ c.homotopy ∘ₗ ρ (x 1)) +
        (ρ (x 0) ∘ₗ c.homotopy ∘ₗ ρ (x 1)) ∘ₗ dM =
        ρ (x 0) ∘ₗ (dM ∘ₗ c.homotopy + c.homotopy ∘ₗ dM) ∘ₗ ρ (x 1) := by
      rw [h1', h2']
      simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_assoc]
    rw [hcomp, c.dM_comp_homotopy_add_homotopy_comp_dM, LinearMap.sub_comp, LinearMap.id_comp,
      LinearMap.comp_sub]
    have h0 : x (Fin.castLE (by omega) (0 : Fin 1)) = x 0 := rfl
    have h1 : x ⟨1 + 0, by omega⟩ = x 1 := rfl
    rw [h0, h1]
    simp only [LinearMap.comp_assoc]
  | n + 1, x => by
    have ih := dM_comp_htOp_sub c ρ hcomm n (Fin.tail x)
    have h0 : dM ∘ₗ (ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOp c ρ (n + 1) (Fin.tail x)) =
        ρ (x 0) ∘ₗ (LinearMap.id - c.incl ∘ₗ c.proj) ∘ₗ htOp c ρ (n + 1) (Fin.tail x) -
          ρ (x 0) ∘ₗ c.homotopy ∘ₗ (dM ∘ₗ htOp c ρ (n + 1) (Fin.tail x)) := by
      have hdmh : dM ∘ₗ c.homotopy = LinearMap.id - c.incl ∘ₗ c.proj - c.homotopy ∘ₗ dM :=
        eq_sub_of_add_eq c.dM_comp_homotopy_add_homotopy_comp_dM
      calc dM ∘ₗ (ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOp c ρ (n + 1) (Fin.tail x))
          = ρ (x 0) ∘ₗ (dM ∘ₗ c.homotopy) ∘ₗ htOp c ρ (n + 1) (Fin.tail x) := by
              simp only [← LinearMap.comp_assoc, hcomm (x 0)]
        _ = ρ (x 0) ∘ₗ (LinearMap.id - c.incl ∘ₗ c.proj) ∘ₗ htOp c ρ (n + 1) (Fin.tail x) -
              ρ (x 0) ∘ₗ c.homotopy ∘ₗ (dM ∘ₗ htOp c ρ (n + 1) (Fin.tail x)) := by
              rw [hdmh]
              simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
    have h1 : dM ∘ₗ htOp c ρ (n + 1) (Fin.tail x) =
        (-1 : ℤ) ^ (n + 1) • (htOp c ρ (n + 1) (Fin.tail x) ∘ₗ dM) +
          ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
            (htOpMerged c ρ n j (Fin.tail x) - htOpSplit c ρ n j (Fin.tail x)) :=
      eq_add_of_sub_eq' ih
    have h2 : (-1 : ℤ) ^ (n + 1 + 1) • (htOp c ρ (n + 1 + 1) x ∘ₗ dM) =
        -(ρ (x 0) ∘ₗ c.homotopy ∘ₗ
          ((-1 : ℤ) ^ (n + 1) • (htOp c ρ (n + 1) (Fin.tail x) ∘ₗ dM))) := by
      calc (-1 : ℤ) ^ (n + 1 + 1) • (htOp c ρ (n + 1 + 1) x ∘ₗ dM)
          = -((-1 : ℤ) ^ (n + 1) •
              ((ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOp c ρ (n + 1) (Fin.tail x)) ∘ₗ dM)) := by
            rw [htOp_succ, pow_succ, mul_neg_one, neg_zsmul]
        _ = -(ρ (x 0) ∘ₗ c.homotopy ∘ₗ
              ((-1 : ℤ) ^ (n + 1) • (htOp c ρ (n + 1) (Fin.tail x) ∘ₗ dM))) := by
            simp only [LinearMap.comp_smul, LinearMap.comp_assoc]
    rw [h2, htOp_succ, h0, h1, LinearMap.comp_add, LinearMap.comp_add, sub_add_eq_sub_sub,
      sub_neg_eq_add, sub_right_comm, sub_add_cancel]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hsplit0 : htOpSplit c ρ (n + 1) 0 x =
        ρ (x 0) ∘ₗ (c.incl ∘ₗ c.proj) ∘ₗ htOp c ρ (n + 1) (Fin.tail x) := by
      rw [htOpSplit]
      simp only [Fin.val_zero, Nat.sub_zero]
      have hl : (fun k : Fin 1 ↦ x (Fin.castLE (by omega) k)) = ![x 0] := by
        ext k; fin_cases k; rfl
      have hr : (fun k : Fin (n + 2) ↦ x ⟨0 + 1 + k.val, by omega⟩) = Fin.tail x := by
        ext k; exact congrArg x (Fin.ext (by dsimp [Fin.tail]; omega))
      rw [hl, hr, htOp_zero, Matrix.cons_val_zero]
      simp only [LinearMap.comp_assoc]
    have hhead : ρ (x 0) ∘ₗ (LinearMap.id - c.incl ∘ₗ c.proj) ∘ₗ htOp c ρ (n + 1) (Fin.tail x) =
        (-1 : ℤ) ^ (0 : Fin (n + 2)).val •
          (htOpMerged c ρ (n + 1) 0 x - htOpSplit c ρ (n + 1) 0 x) := by
      rw [Fin.val_zero, pow_zero, one_zsmul, htOpMerged, Fin.cases_zero, hsplit0,
        LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub]
    have htail : -(ρ (x 0) ∘ₗ c.homotopy ∘ₗ
          ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
            (htOpMerged c ρ n j (Fin.tail x) - htOpSplit c ρ n j (Fin.tail x))) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.succ.val •
          (htOpMerged c ρ (n + 1) j.succ x - htOpSplit c ρ (n + 1) j.succ x) := by
      rw [linearMap_comp_sum, linearMap_comp_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_sub, LinearMap.comp_sub,
        htOpMerged, Fin.cases_succ, ← neg_zsmul, Fin.val_succ, pow_succ, mul_neg_one]
      congr 2
      rw [htOpSplit, htOpSplit]
      have hl : htOp c ρ j.succ.val (fun k ↦ x (Fin.castLE (by omega) k)) =
          ρ (x 0) ∘ₗ c.homotopy ∘ₗ
            htOp c ρ j.val (fun k ↦ Fin.tail x (Fin.castLE (by omega) k)) := by
        calc htOp c ρ j.succ.val (fun k ↦ x (Fin.castLE (by omega) k))
            = htOp c ρ (j.val + 1) (fun k ↦ x (Fin.castLE (by omega) k)) :=
              htOp_congr c ρ (Fin.val_succ j) _ _ fun i ↦ congrArg x (Fin.ext rfl)
          _ = ρ (x 0) ∘ₗ c.homotopy ∘ₗ
                htOp c ρ j.val (fun k ↦ Fin.tail x (Fin.castLE (by omega) k)) := by
              rw [htOp_succ]; rfl
      have hr : htOp c ρ (n - j.val) (fun k ↦ Fin.tail x ⟨j.val + 1 + k.val, by omega⟩) =
          htOp c ρ (n + 1 - j.succ.val) (fun k ↦ x ⟨j.succ.val + 1 + k.val, by omega⟩) :=
        htOp_congr c ρ (by rw [Fin.val_succ]; omega) _ _ fun i ↦
          congrArg x (Fin.ext (by dsimp [Fin.tail]; omega))
      rw [hl, ← hr]
      simp only [LinearMap.comp_assoc]
    rw [hhead, sub_eq_add_neg, htail]

private lemma dN_comp_homotopyTransferMultilinear_sub (c : LinearContraction dM dN)
    (ρ : L →ₗ⁅R⁆ Module.End R M) (hcomm : ∀ l : L, dM ∘ₗ ρ l = ρ l ∘ₗ dM) (n : ℕ)
    (x : Fin (n + 2) → L) :
    dN ∘ₗ homotopyTransferMultilinear c ρ (n + 1) x -
        (-1 : ℤ) ^ (n + 1) • (homotopyTransferMultilinear c ρ (n + 1) x ∘ₗ dN) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        (c.proj ∘ₗ htOpMerged c ρ n j x ∘ₗ c.incl -
          (homotopyTransferMultilinear c ρ j.val (fun k ↦ x (Fin.castLE (by omega) k)) ∘ₗ
            homotopyTransferMultilinear c ρ (n - j.val)
              (fun k ↦ x ⟨j.val + 1 + k.val, by omega⟩))) := by
  have hL : dN ∘ₗ homotopyTransferMultilinear c ρ (n + 1) x -
      (-1 : ℤ) ^ (n + 1) • (homotopyTransferMultilinear c ρ (n + 1) x ∘ₗ dN) =
      c.proj ∘ₗ (dM ∘ₗ htOp c ρ (n + 1) x -
        (-1 : ℤ) ^ (n + 1) • (htOp c ρ (n + 1) x ∘ₗ dM)) ∘ₗ c.incl := by
    rw [homotopyTransferMultilinear_apply]
    calc dN ∘ₗ (c.proj ∘ₗ htOp c ρ (n + 1) x ∘ₗ c.incl) -
          (-1 : ℤ) ^ (n + 1) • ((c.proj ∘ₗ htOp c ρ (n + 1) x ∘ₗ c.incl) ∘ₗ dN)
        = (dN ∘ₗ c.proj) ∘ₗ htOp c ρ (n + 1) x ∘ₗ c.incl -
            (-1 : ℤ) ^ (n + 1) • (c.proj ∘ₗ htOp c ρ (n + 1) x ∘ₗ (c.incl ∘ₗ dN)) := by
          simp only [LinearMap.comp_assoc]
      _ = (c.proj ∘ₗ dM) ∘ₗ htOp c ρ (n + 1) x ∘ₗ c.incl -
            (-1 : ℤ) ^ (n + 1) • (c.proj ∘ₗ htOp c ρ (n + 1) x ∘ₗ (dM ∘ₗ c.incl)) := by
          rw [← c.proj_comp_dM, ← c.dM_comp_incl]
      _ = c.proj ∘ₗ (dM ∘ₗ htOp c ρ (n + 1) x -
            (-1 : ℤ) ^ (n + 1) • (htOp c ρ (n + 1) x ∘ₗ dM)) ∘ₗ c.incl := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp,
            LinearMap.comp_smul, LinearMap.comp_assoc]
  rw [hL, dM_comp_htOp_sub c ρ hcomm n x, linearMap_sum_comp, linearMap_comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.comp_sub]
  refine congrArg ((-1 : ℤ) ^ (j : ℕ) • ·)
    (congrArg (c.proj ∘ₗ htOpMerged c ρ n j x ∘ₗ c.incl - ·) ?_)
  rw [htOpSplit, homotopyTransferMultilinear_apply, homotopyTransferMultilinear_apply]
  simp only [LinearMap.comp_assoc]

private lemma htOpMerged_sub_swap (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) :
    ∀ (n : ℕ) (j : Fin (n + 1)) (x : Fin (n + 2) → L),
      htOpMerged c ρ n j x - htOpMerged c ρ n j (x ∘ Equiv.swap j.castSucc j.succ) =
        htOp c ρ n (Function.update (j.succ.removeNth x) ⟨j.val, by omega⟩
          ⁅x j.castSucc, x j.succ⁆)
  | 0, j, x => by
    fin_cases j
    have h0 : (x ∘ Equiv.swap (0 : Fin 2) 1) 0 = x 1 := by simp
    have h1 : (x ∘ Equiv.swap (0 : Fin 2) 1) 1 = x 0 := by simp
    dsimp only [htOpMerged, htOp_zero]
    change ρ (x 0) ∘ₗ ρ (x 1) -
        ρ ((x ∘ Equiv.swap (0 : Fin 2) 1) 0) ∘ₗ ρ ((x ∘ Equiv.swap (0 : Fin 2) 1) 1) =
      ρ ⁅x 0, x 1⁆
    rw [h0, h1, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      ← LieRing.of_associative_ring_bracket, ← ρ.map_lie]
  | n + 1, j, x => by
    cases j using Fin.cases with
    | zero =>
      simp only [htOpMerged, Fin.cases_zero]
      have hswap0 : x (Equiv.swap (0 : Fin (n + 3)) 1 0) = x 1 := by simp
      cases n with
      | zero =>
        have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
        have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        have htail0 : Fin.tail x 0 = x 1 := rfl
        have htail2 : Fin.tail (Fin.tail x) 0 = x 2 := rfl
        have htails0 : Fin.tail (x ∘ Equiv.swap (0 : Fin 3) 1) 0 = x 0 := by
          simp [Fin.tail, h1]
        have htails2 : Fin.tail (Fin.tail (x ∘ Equiv.swap (0 : Fin 3) 1)) 0 = x 2 := by
          simp [Fin.tail, h2]
        have hupd0 : (Function.update ((0 : Fin 2).succ.removeNth x) ⟨0, by omega⟩
            ⁅x (0 : Fin 2).castSucc, x (0 : Fin 2).succ⁆) 0 = ⁅x 0, x 1⁆ := by
          simp
        have htailu : Fin.tail (Function.update ((0 : Fin 2).succ.removeNth x) ⟨0, by omega⟩
            ⁅x (0 : Fin 2).castSucc, x (0 : Fin 2).succ⁆) 0 = x 2 := by
          simp [Fin.tail, Fin.removeNth, Function.update_of_ne]
        have hsub : ρ (x 0) ∘ₗ ρ (x 1) - ρ (x 1) ∘ₗ ρ (x 0) = ρ ⁅x 0, x 1⁆ := by
          rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
            ← LieRing.of_associative_ring_bracket, ← ρ.map_lie]
        change ρ (x 0) ∘ₗ htOp c ρ 1 (Fin.tail x) -
            ρ (x (Equiv.swap (0 : Fin 3) 1 0)) ∘ₗ
              htOp c ρ 1 (Fin.tail (x ∘ Equiv.swap (0 : Fin 3) 1)) =
          htOp c ρ 1 (Function.update ((0 : Fin 2).succ.removeNth x) ⟨0, by omega⟩
            ⁅x (0 : Fin 2).castSucc, x (0 : Fin 2).succ⁆)
        rw [htOp_succ, htOp_succ, htOp_succ, htOp_zero, htOp_zero, htOp_zero, h0, htail0,
          htails0, htail2, htails2, hupd0, htailu]
        calc ρ (x 0) ∘ₗ (ρ (x 1) ∘ₗ c.homotopy ∘ₗ ρ (x 2)) -
              ρ (x 1) ∘ₗ (ρ (x 0) ∘ₗ c.homotopy ∘ₗ ρ (x 2))
            = (ρ (x 0) ∘ₗ ρ (x 1) - ρ (x 1) ∘ₗ ρ (x 0)) ∘ₗ (c.homotopy ∘ₗ ρ (x 2)) := by
              simp only [LinearMap.sub_comp, LinearMap.comp_assoc]
          _ = ρ ⁅x 0, x 1⁆ ∘ₗ c.homotopy ∘ₗ ρ (x 2) := by rw [hsub]
      | succ m =>
        have hht_eq : htOp c ρ (m + 2) (Fin.tail x) =
            ρ (x 1) ∘ₗ c.homotopy ∘ₗ htOp c ρ (m + 1) (Fin.tail (Fin.tail x)) := by
          rw [htOp_succ]; rfl
        have hht_swap : htOp c ρ (m + 2) (Fin.tail (x ∘ Equiv.swap (0 : Fin (m + 4)) 1)) =
            ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOp c ρ (m + 1) (Fin.tail (Fin.tail x)) := by
          rw [htOp_succ]
          have h0' : Fin.tail (x ∘ Equiv.swap (0 : Fin (m + 4)) 1) 0 = x 0 := by
            simp [Fin.tail]
          have htl' : Fin.tail (Fin.tail (x ∘ Equiv.swap (0 : Fin (m + 4)) 1)) =
              Fin.tail (Fin.tail x) := by
            ext k
            simp only [Fin.tail, Function.comp_apply]
            have hne0 : k.succ.succ ≠ (0 : Fin (m + 4)) := Fin.succ_ne_zero _
            have hne1 : k.succ.succ ≠ (1 : Fin (m + 4)) :=
              fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          rw [h0', htl']
        have hsub : ρ (x 0) ∘ₗ ρ (x 1) - ρ (x 1) ∘ₗ ρ (x 0) = ρ ⁅x 0, x 1⁆ := by
          rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
            ← LieRing.of_associative_ring_bracket, ← ρ.map_lie]
        change ρ (x 0) ∘ₗ htOp c ρ (m + 2) (Fin.tail x) -
            ρ ((x ∘ Equiv.swap (0 : Fin (m + 4)) 1) 0) ∘ₗ
              htOp c ρ (m + 2) (Fin.tail (x ∘ Equiv.swap (0 : Fin (m + 4)) 1)) =
          htOp c ρ (m + 2) (Function.update ((0 : Fin (m + 3)).succ.removeNth x) 0
            ⁅x 0, x 1⁆)
        rw [Function.comp_apply, hswap0, hht_eq, hht_swap]
        have hft : Fin.tail (Function.update ((0 : Fin (m + 3)).succ.removeNth x) 0
            ⁅x 0, x 1⁆) = Fin.tail (Fin.tail x) := by
          ext k
          simp [Fin.tail, Fin.removeNth]
        calc ρ (x 0) ∘ₗ (ρ (x 1) ∘ₗ c.homotopy ∘ₗ htOp c ρ (m + 1) (Fin.tail (Fin.tail x))) -
              ρ (x 1) ∘ₗ (ρ (x 0) ∘ₗ c.homotopy ∘ₗ htOp c ρ (m + 1) (Fin.tail (Fin.tail x)))
            = (ρ (x 0) ∘ₗ ρ (x 1) - ρ (x 1) ∘ₗ ρ (x 0)) ∘ₗ
                (c.homotopy ∘ₗ htOp c ρ (m + 1) (Fin.tail (Fin.tail x))) := by
              simp only [LinearMap.sub_comp, LinearMap.comp_assoc]
          _ = htOp c ρ (m + 2) (Function.update ((0 : Fin (m + 3)).succ.removeNth x) 0
                ⁅x 0, x 1⁆) := by
              conv_rhs => rw [htOp_succ]
              rw [hsub, hft]
              simp only [Function.update_self]
    | succ j' =>
      simp only [htOpMerged, Fin.cases_succ]
      have h0 : (x ∘ Equiv.swap j'.succ.castSucc j'.succ.succ) 0 = x 0 := by
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
        · exact Fin.succ_castSucc j' ▸ (Fin.succ_ne_zero _).symm
        · exact (Fin.succ_ne_zero _).symm
      have htail : Fin.tail (x ∘ Equiv.swap j'.succ.castSucc j'.succ.succ) =
          Fin.tail x ∘ Equiv.swap j'.castSucc j'.succ := by
        ext k
        simp only [Fin.tail, Function.comp_apply]
        congr 1
        by_cases hk1 : k = j'.castSucc
        · subst hk1
          rw [Fin.succ_castSucc, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hk2 : k = j'.succ
          · subst hk2
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Fin.succ_castSucc]
          · rw [Equiv.swap_apply_of_ne_of_ne
                (Fin.succ_castSucc j' ▸ (Fin.succ_injective _).ne hk1)
                ((Fin.succ_injective _).ne hk2),
              Equiv.swap_apply_of_ne_of_ne hk1 hk2]
      rw [h0, htail, ← LinearMap.comp_sub, ← LinearMap.comp_sub,
        htOpMerged_sub_swap c ρ n j' (Fin.tail x), htOp_succ]
      have hupd0 : Function.update (j'.succ.succ.removeNth x) ⟨j'.succ.val, by omega⟩
          ⁅x j'.succ.castSucc, x j'.succ.succ⁆ 0 = x 0 := by
        simp [Function.update_of_ne, Fin.removeNth]
      have hupdtail : Fin.tail (Function.update (j'.succ.succ.removeNth x)
          ⟨j'.succ.val, by omega⟩ ⁅x j'.succ.castSucc, x j'.succ.succ⁆) =
          Function.update (j'.succ.removeNth (Fin.tail x)) ⟨j'.val, by omega⟩
            ⁅Fin.tail x j'.castSucc, Fin.tail x j'.succ⁆ := by
        ext k
        by_cases hk : k = ⟨j'.val, by omega⟩
        · subst hk
          change Function.update (j'.succ.succ.removeNth x) ⟨j'.succ.val, by omega⟩
              ⁅x j'.succ.castSucc, x j'.succ.succ⁆ (⟨j'.val, by omega⟩ : Fin (n + 1)).succ =
            Function.update (j'.succ.removeNth (Fin.tail x)) ⟨j'.val, by omega⟩
              ⁅Fin.tail x j'.castSucc, Fin.tail x j'.succ⁆ ⟨j'.val, by omega⟩
          rw [Function.update_self, Function.update_apply]
          split_ifs with heq
          · dsimp only [Fin.tail]; rw [Fin.succ_castSucc]
          · exact False.elim (heq (Fin.ext rfl))
        · have hk' : k.succ ≠ ⟨j'.succ.val, by omega⟩ := fun h ↦
            hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp only [Fin.tail, Function.update_of_ne hk, Function.update_of_ne hk',
            Fin.removeNth, Fin.succ_succAbove_succ]
      rw [hupd0, hupdtail]

private lemma sum_subtype_eq_sum_dite {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : {a : α // p a} → β) :
    ∑ x : {a : α // p a}, f x = ∑ a : α, if h : p a then f ⟨a, h⟩ else 0 := by
  let g : α → β := fun a ↦ if h : p a then f ⟨a, h⟩ else 0
  have he : ∑ x : {a : α // p a}, f x = ∑ x : ↥(Finset.univ.filter p), g x.1 := by
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun a ↦ by simp) _ _ fun x ↦ ?_
    simp only [Equiv.subtypeEquivRight_apply, g, x.2, ↓reduceDIte]
  rw [he, Finset.sum_coe_sort (Finset.univ.filter p) g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a
  · simp [g, ha]
  · simp [g, ha]

private lemma orderEmbOfFin_val_congr {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (hm : m₁ = m₂) (h1 : S.card = m₁) (h2 : S.card = m₂) (i₁ : Fin m₁) (i₂ : Fin m₂)
    (hi : i₁.val = i₂.val) : S.orderEmbOfFin h1 i₁ = S.orderEmbOfFin h2 i₂ := by
  subst hm
  congr 1
  exact Fin.ext hi

private lemma unshuffle_alternatization_eq (c : LinearContraction dM dN)
    (ρ : L →ₗ⁅R⁆ Module.End R M) (n : ℕ) (x : Fin (n + 2) → L) :
    (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          (homotopyTransferMultilinear c ρ j.val
              (fun k ↦ (x ∘ σ) (Fin.castLE (by omega) k)) ∘ₗ
            homotopyTransferMultilinear c ρ (n - j.val)
              (fun k ↦ (x ∘ σ) ⟨j.val + 1 + k.val, by omega⟩))) =
      linfUnshuffleTerm (homotopyTransferBracket c ρ) n x := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, linfUnshuffleTerm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [smul_comm _ ((-1 : ℤ) ^ (j : ℕ))]
  rw [← Finset.smul_sum]
  congr 1
  rw [← (unshuffleDecompEquiv j).sum_comp, Fintype.sum_sigma, sum_subtype_eq_sum_dite]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with hI
  · have hIc : Iᶜ.card = n - j.val + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    rw [Fintype.sum_prod_type]
    have hR : unshuffleSign I hI •
        (homotopyTransferBracket c ρ j.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
          homotopyTransferBracket c ρ (n - j.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k))) =
        ∑ σ₁ : Equiv.Perm (Fin (j.val + 1)), ∑ σ₂ : Equiv.Perm (Fin (n - j.val + 1)),
          unshuffleSign I hI • (Equiv.Perm.sign σ₁ • Equiv.Perm.sign σ₂ •
            ((c.proj ∘ₗ htOp c ρ j.val ((fun k ↦ x (I.orderEmbOfFin hI k)) ∘ σ₁) ∘ₗ c.incl) ∘ₗ
              (c.proj ∘ₗ htOp c ρ (n - j.val) ((fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)) ∘ σ₂) ∘ₗ
                c.incl))) := by
      rw [homotopyTransferBracket_apply, homotopyTransferBracket_apply, linearMap_sum_comp,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      rw [LinearMap.smul_comp, linearMap_comp_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
      rw [LinearMap.comp_smul]
    rw [hR]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [unshuffleDecompEquiv_apply, Equiv.Perm.sign_mul, sign_blockPerm, unshuffleSign_def,
      smul_smul, smul_smul, mul_assoc]
    dsimp only
    congr 1
    · rw [homotopyTransferMultilinear_apply, homotopyTransferMultilinear_apply]
      have hle : (fun k : Fin (j.val + 1) ↦ (x ∘ ⇑(unshufflePerm I hI * blockPerm j σ₁ σ₂))
          (Fin.castLE (by omega) k)) =
          (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ σ₁ := by
        ext k
        simp [blockPerm_castLE, unshufflePerm_castLE]
      have hre : (fun k : Fin (n - j.val + 1) ↦
          (x ∘ ⇑(unshufflePerm I hI * blockPerm j σ₁ σ₂)) ⟨j.val + 1 + k.val, by omega⟩) =
          (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)) ∘ σ₂ := by
        ext k
        rw [Function.comp_apply, Function.comp_apply, Equiv.Perm.mul_apply, blockPerm_add_right]
        let k' : Fin (n + 2 - (j.val + 1)) := ⟨(σ₂ k).val, by omega⟩
        have hk' : (⟨j.val + 1 + (σ₂ k).val, by omega⟩ : Fin (n + 2)) =
            ⟨j.val + 1 + k'.val, by omega⟩ := rfl
        rw [hk', unshufflePerm_add_right]
        exact congrArg x (orderEmbOfFin_val_congr Iᶜ (by omega) _ hIc k' (σ₂ k) rfl)
      rw [hle, hre]
  · rfl

private lemma chevalley_alternatization_eq (c : LinearContraction dM dN)
    (ρ : L →ₗ⁅R⁆ Module.End R M) (n : ℕ) (x : Fin (n + 2) → L) :
    (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          (c.proj ∘ₗ htOpMerged c ρ n j (x ∘ σ) ∘ₗ c.incl)) =
      linfChevalleyTerm (homotopyTransferBracket c ρ) n x := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsplit : (∑ j : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 2)),
      Equiv.Perm.sign σ • ((-1 : ℤ) ^ (j : ℕ) •
        (c.proj ∘ₗ htOpMerged c ρ n j (x ∘ σ) ∘ₗ c.incl))) =
      ∑ p : { p : Fin (n + 1) × Equiv.Perm (Fin (n + 2)) // p.2 p.1.castSucc < p.2 p.1.succ },
        (-1 : ℤ) ^ (p.1.1 : ℕ) • Equiv.Perm.sign p.1.2 •
          (c.proj ∘ₗ htOp c ρ n (Function.update (p.1.1.succ.removeNth (x ∘ p.1.2))
            ⟨p.1.1.val, by omega⟩ ⁅(x ∘ p.1.2) p.1.1.castSucc, (x ∘ p.1.2) p.1.1.succ⁆) ∘ₗ
              c.incl) := by
    have hhalf : ∀ j : Fin (n + 1),
        (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ • ((-1 : ℤ) ^ (j : ℕ) •
          (c.proj ∘ₗ htOpMerged c ρ n j (x ∘ σ) ∘ₗ c.incl))) =
          ∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 2)) ↦
            σ j.castSucc < σ j.succ,
            (-1 : ℤ) ^ (j : ℕ) • Equiv.Perm.sign σ •
              (c.proj ∘ₗ htOp c ρ n (Function.update (j.succ.removeNth (x ∘ σ))
                ⟨j.val, by omega⟩ ⁅(x ∘ σ) j.castSucc, (x ∘ σ) j.succ⁆) ∘ₗ c.incl) := by
      intro j
      let S := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ j.castSucc < σ j.succ
      let s := Equiv.swap j.castSucc j.succ
      have hdisj : Disjoint S (S.map (Equiv.mulRight s)) := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rw [Finset.mem_map] at h2
        obtain ⟨σ', hσ', rfl⟩ := h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at h1 hσ'
        have h1' : σ' j.succ < σ' j.castSucc := by
          simpa only [Equiv.coe_toEmbedding, Equiv.coe_mulRight, Equiv.Perm.mul_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right, s] using h1
        exact lt_asymm h1' hσ'
      have hunion : S ∪ S.map (Equiv.mulRight s) = Finset.univ := by
        ext σ
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          S, iff_true]
        rcases lt_trichotomy (σ j.castSucc) (σ j.succ) with h | h | h
        · exact Or.inl h
        · exact False.elim (Fin.ne_of_lt j.castSucc_lt_succ (σ.injective h))
        · refine Or.inr ⟨σ * s, ?_, ?_⟩
          · simpa [Equiv.Perm.mul_apply, s] using h
          · ext k; simp [s]
      conv_lhs => rw [← hunion, Finset.sum_union hdisj, Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, Equiv.coe_mulRight]
      have hneg : ∑ σ ∈ S, Equiv.Perm.sign (σ * s) • ((-1 : ℤ) ^ (j : ℕ) •
          (c.proj ∘ₗ htOpMerged c ρ n j (x ∘ ⇑(σ * s)) ∘ₗ c.incl)) =
          -∑ σ ∈ S, Equiv.Perm.sign σ • ((-1 : ℤ) ^ (j : ℕ) •
            (c.proj ∘ₗ htOpMerged c ρ n j ((x ∘ ⇑σ) ∘ ⇑s) ∘ₗ c.incl)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hs : Equiv.Perm.sign s = -1 :=
          Equiv.Perm.sign_swap (Fin.ne_of_lt j.castSucc_lt_succ)
        have hcomp : x ∘ ⇑(σ * s) = (x ∘ ⇑σ) ∘ ⇑s := by
          ext k
          simp
        rw [Equiv.Perm.sign_mul, hs, mul_neg_one, Units.neg_smul, hcomp]
      rw [hneg, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [smul_comm _ ((-1 : ℤ) ^ (j : ℕ)), smul_comm _ ((-1 : ℤ) ^ (j : ℕ)), ← smul_sub,
        ← smul_sub, ← LinearMap.comp_sub, ← LinearMap.sub_comp, htOpMerged_sub_swap c ρ n j (x ∘ σ)]
    simp_rw [hhalf, Finset.sum_filter]
    rw [sum_subtype_eq_sum_dite, Fintype.sum_prod_type]
    rfl
  rw [hsplit, ← (chevalleyPairEquiv n).symm.sum_comp, Fintype.sum_sigma, linfChevalleyTerm_def,
    sum_subtype_eq_sum_dite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hab
  · rw [homotopyTransferBracket_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let d := insertAtEquiv τ⁻¹
    let j := d.1
    let τ' := d.2⁻¹
    let σ := pairFrontPerm a b hab τ' * (pairAdjUnshuffle j)⁻¹
    have hsymm : ((chevalleyPairEquiv n).symm ⟨⟨(a, b), hab⟩, τ⟩).1 = (j, σ) :=
      chevalleyPairEquiv_symm_apply n ⟨(a, b), hab⟩ τ
    have hσ_a : σ j.castSucc = a := by
      have hj : (pairAdjUnshuffle j)⁻¹ j.castSucc = 0 := by
        rw [Equiv.Perm.inv_eq_iff_eq, pairAdjUnshuffle_zero]
      simp [σ, Equiv.Perm.mul_apply, hj, pairFrontPerm_zero]
    have hσ_b : σ j.succ = b := by
      have hj : (pairAdjUnshuffle j)⁻¹ j.succ = 1 := by
        rw [Equiv.Perm.inv_eq_iff_eq, pairAdjUnshuffle_one]
      simp [σ, Equiv.Perm.mul_apply, hj, pairFrontPerm_one]
    have htup : Function.update (j.succ.removeNth (x ∘ σ)) ⟨j.val, by omega⟩
        ⁅(x ∘ σ) j.castSucc, (x ∘ σ) j.succ⁆ = linfPairTuple x a b hab ∘ τ := by
      ext k
      simp only [Function.comp_apply]
      by_cases hk : k = j
      · subst hk
        have hτj : τ j = 0 := by
          have hj0 : j = τ⁻¹ 0 := insertAtEquiv_fst τ⁻¹
          rw [hj0]
          exact τ.apply_symm_apply 0
        simp [Function.update_self, hσ_a, hσ_b, hτj]
      · rw [Function.update_of_ne hk]
        obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hk
        rw [← hm']
        have hτk : τ (j.succAbove m') = (τ' m').succ := by
          have hinv : τ⁻¹ ((τ' m').succ) = j.succAbove m' := by
            have hdec := insertAtEquiv_succAbove_snd τ⁻¹ (τ' m')
            have hinvτ : d.2 (τ' m') = m' := by simp [τ']
            rw [hinvτ] at hdec
            exact hdec.symm
          rw [← hinv]
          exact τ.apply_symm_apply _
        rw [hτk, linfPairTuple_def]
        simp only [Fin.cons_succ, Fin.removeNth, Function.comp_apply]
        have hpadj : j.succ.succAbove (j.succAbove m') =
            pairAdjUnshuffle j ⟨2 + m'.val, by omega⟩ := by
          rw [pairAdjUnshuffle_tail]
        have hinv : (pairAdjUnshuffle j)⁻¹ (pairAdjUnshuffle j ⟨2 + m'.val, by omega⟩) =
            ⟨2 + m'.val, by omega⟩ := (pairAdjUnshuffle j).symm_apply_apply _
        rw [hpadj, show σ (pairAdjUnshuffle j ⟨2 + m'.val, by omega⟩) =
            pairFrontPerm a b hab τ' ⟨2 + m'.val, by omega⟩ by
              dsimp only [σ]; rw [Equiv.Perm.mul_apply, hinv],
          pairFrontPerm_tail hab τ' m']
    have hsign' : (-1 : ℤ) ^ (j : ℕ) • Equiv.Perm.sign σ •
        (c.proj ∘ₗ htOp c ρ n (linfPairTuple x a b hab ∘ τ) ∘ₗ c.incl) =
        (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ) - 1) • Equiv.Perm.sign τ •
          (c.proj ∘ₗ htOp c ρ n (linfPairTuple x a b hab ∘ τ) ∘ₗ c.incl) := by
      have hs1 : Equiv.Perm.sign σ =
          (-1 : ℤˣ) ^ ((a : ℕ) + (b : ℕ) - 1) * Equiv.Perm.sign τ' := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, sign_pairAdjUnshuffle, mul_one,
          sign_pairFrontPerm]
      have hs2 : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (j : ℕ) * Equiv.Perm.sign τ' := by
        have hτ : τ⁻¹ = insertAtPerm j d.2 := by
          rw [← insertAtEquiv_symm_apply]
          exact (insertAtEquiv.symm_apply_apply τ⁻¹).symm
        rw [← Equiv.Perm.sign_inv τ, hτ, sign_insertAtPerm, Equiv.Perm.sign_inv]
      rw [hs1, hs2, mul_smul, mul_smul,
        Units.smul_def ((-1 : ℤˣ) ^ ((a : ℕ) + (b : ℕ) - 1)),
        Units.smul_def ((-1 : ℤˣ) ^ (j : ℕ)), smul_smul, smul_smul]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      ring
    have hlt : σ j.castSucc < σ j.succ := by
      rw [hσ_a, hσ_b]
      exact hab
    have hterm : ∀ (p q : { p : Fin (n + 1) × Equiv.Perm (Fin (n + 2)) //
          p.2 p.1.castSucc < p.2 p.1.succ }), p.1 = q.1 →
        (-1 : ℤ) ^ (p.1.1 : ℕ) • Equiv.Perm.sign p.1.2 •
          (c.proj ∘ₗ htOp c ρ n (Function.update (p.1.1.succ.removeNth (x ∘ p.1.2))
            ⟨p.1.1.val, by omega⟩ ⁅(x ∘ p.1.2) p.1.1.castSucc, (x ∘ p.1.2) p.1.1.succ⁆) ∘ₗ
              c.incl) =
        (-1 : ℤ) ^ (q.1.1 : ℕ) • Equiv.Perm.sign q.1.2 •
          (c.proj ∘ₗ htOp c ρ n (Function.update (q.1.1.succ.removeNth (x ∘ q.1.2))
            ⟨q.1.1.val, by omega⟩ ⁅(x ∘ q.1.2) q.1.1.castSucc, (x ∘ q.1.2) q.1.1.succ⁆) ∘ₗ
              c.incl) := by
      intro p q hpq
      obtain rfl := Subtype.ext hpq
      rfl
    rw [hterm _ ⟨(j, σ), hlt⟩ hsymm]
    dsimp only
    rw [htup, hsign']
  · rfl

/-- **Homotopy transfer theorem for Lie algebra modules**: given a contraction
`c : LinearContraction dM dN` compatible with `ℤ`-gradings `ℳ` and `𝒩` (`incl`, `proj` of
degree `0` and `homotopy` of degree `-1`) and a degree-`0` Lie representation
`ρ : L →ₗ⁅R⁆ Module.End R M` commuting with `dM`, the transferred brackets
`homotopyTransferBracket c ρ` endow `(N, 𝒩, dN)` with an $L_\infty$-module structure over `L`. -/
theorem isLInfinityModule_homotopyTransfer (c : LinearContraction dM dN)
    (hdM_sq : dM ∘ₗ dM = 0) (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N)
    (hdN_mem : ∀ ⦃q : ℤ⦄ ⦃y : N⦄, y ∈ 𝒩 q → dN y ∈ 𝒩 (q + 1))
    (hincl : ∀ ⦃q : ℤ⦄ ⦃y : N⦄, y ∈ 𝒩 q → c.incl y ∈ ℳ q)
    (hproj : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → c.proj m ∈ 𝒩 q)
    (hhom : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → c.homotopy m ∈ ℳ (q - 1))
    (ρ : L →ₗ⁅R⁆ Module.End R M)
    (hρ_mem : ∀ (l : L) ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → ρ l m ∈ ℳ q)
    (hρ_comm : ∀ l : L, dM ∘ₗ ρ l = ρ l ∘ₗ dM) :
    IsLInfinityModule 𝒩 dN (homotopyTransferBracket c ρ) := by
  have hdeg_ht : ∀ (p : ℕ) (x : Fin (p + 1) → L) ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q →
      htOp c ρ p x m ∈ ℳ (q - (p : ℤ)) := by
    intro p
    induction p with
    | zero =>
      intro x q m hm
      simpa using hρ_mem (x 0) hm
    | succ p ih =>
      intro x q m hm
      have h1 : htOp c ρ p (Fin.tail x) m ∈ ℳ (q - (p : ℤ)) := ih (Fin.tail x) hm
      have h2 : c.homotopy (htOp c ρ p (Fin.tail x) m) ∈ ℳ (q - (p : ℤ) - 1) := hhom h1
      have h3 : ρ (x 0) (c.homotopy (htOp c ρ p (Fin.tail x) m)) ∈ ℳ (q - (p : ℤ) - 1) :=
        hρ_mem (x 0) h2
      simpa only [htOp_succ, LinearMap.comp_apply, Nat.cast_succ, sub_sub] using h3
  refine
    { d_mem := hdN_mem
      d_sq_zero := c.dN_comp_dN_eq_zero hdM_sq
      bracket_mem := fun p q x y hy ↦ ?_
      rel_zero := fun l ↦ ?_
      rel_succ := fun n x ↦ ?_ }
  · rw [homotopyTransferBracket_apply, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun σ _ ↦ zsmul_mem (hproj (hdeg_ht p (x ∘ σ) (hincl hy))) _
  · rw [homotopyTransferBracket_zero_apply]
    change dN ∘ₗ (c.proj ∘ₗ ρ l ∘ₗ c.incl) = (c.proj ∘ₗ ρ l ∘ₗ c.incl) ∘ₗ dN
    calc dN ∘ₗ (c.proj ∘ₗ ρ l ∘ₗ c.incl)
        = (dN ∘ₗ c.proj) ∘ₗ ρ l ∘ₗ c.incl := by simp only [LinearMap.comp_assoc]
      _ = (c.proj ∘ₗ dM) ∘ₗ ρ l ∘ₗ c.incl := by rw [← c.proj_comp_dM]
      _ = c.proj ∘ₗ (dM ∘ₗ ρ l) ∘ₗ c.incl := by simp only [LinearMap.comp_assoc]
      _ = c.proj ∘ₗ (ρ l ∘ₗ dM) ∘ₗ c.incl := by rw [hρ_comm l]
      _ = (c.proj ∘ₗ ρ l ∘ₗ c.incl) ∘ₗ dN := by
          simp only [LinearMap.comp_assoc, c.dM_comp_incl]
  · rw [homotopyTransferBracket_apply, linearMap_comp_sum, linearMap_sum_comp, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    simp_rw [← homotopyTransferMultilinear_apply]
    have hL : (∑ σ : Equiv.Perm (Fin (n + 2)),
        (dN ∘ₗ (Equiv.Perm.sign σ • homotopyTransferMultilinear c ρ (n + 1) (x ∘ σ)) -
          (-1 : ℤ) ^ (n + 1) •
            ((Equiv.Perm.sign σ • homotopyTransferMultilinear c ρ (n + 1) (x ∘ σ)) ∘ₗ dN))) =
        ∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
          (dN ∘ₗ homotopyTransferMultilinear c ρ (n + 1) (x ∘ σ) -
            (-1 : ℤ) ^ (n + 1) • (homotopyTransferMultilinear c ρ (n + 1) (x ∘ σ) ∘ₗ dN)) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_comm ((-1 : ℤ) ^ (n + 1)), ← smul_sub]
    rw [hL]
    simp_rw [dN_comp_homotopyTransferMultilinear_sub c ρ hρ_comm n]
    have hsep : (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          (c.proj ∘ₗ htOpMerged c ρ n j (x ∘ σ) ∘ₗ c.incl -
            (homotopyTransferMultilinear c ρ j.val
                (fun k ↦ (x ∘ σ) (Fin.castLE (by omega) k)) ∘ₗ
              homotopyTransferMultilinear c ρ (n - j.val)
                (fun k ↦ (x ∘ σ) ⟨j.val + 1 + k.val, by omega⟩)))) =
        (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
          ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
            (c.proj ∘ₗ htOpMerged c ρ n j (x ∘ σ) ∘ₗ c.incl)) -
        (∑ σ : Equiv.Perm (Fin (n + 2)), Equiv.Perm.sign σ •
          ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
            (homotopyTransferMultilinear c ρ j.val
                (fun k ↦ (x ∘ σ) (Fin.castLE (by omega) k)) ∘ₗ
              homotopyTransferMultilinear c ρ (n - j.val)
                (fun k ↦ (x ∘ σ) ⟨j.val + 1 + k.val, by omega⟩))) := by
      simp_rw [smul_sub]
      simp_rw [Finset.sum_sub_distrib]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib]
    rw [hsep, chevalley_alternatization_eq, unshuffle_alternatization_eq]

/-- **Bounded-degree truncation**: if `𝒩` is supported in degrees `[a, b]` and spans `N` via
`DirectSum.Decomposition 𝒩`, then every transferred bracket `T p` (`p + 1` inputs, degree `-p`)
vanishes identically whenever `(p : ℤ) > b - a`. -/
theorem homotopyTransferBracket_eq_zero_of_bounded
    (c : LinearContraction dM dN) (hdM_sq : dM ∘ₗ dM = 0)
    (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N) [DirectSum.Decomposition 𝒩]
    (hdN_mem : ∀ ⦃q : ℤ⦄ ⦃y : N⦄, y ∈ 𝒩 q → dN y ∈ 𝒩 (q + 1))
    (hincl : ∀ ⦃q : ℤ⦄ ⦃y : N⦄, y ∈ 𝒩 q → c.incl y ∈ ℳ q)
    (hproj : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → c.proj m ∈ 𝒩 q)
    (hhom : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → c.homotopy m ∈ ℳ (q - 1))
    (ρ : L →ₗ⁅R⁆ Module.End R M)
    (hρ_mem : ∀ (l : L) ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → ρ l m ∈ ℳ q)
    (hρ_comm : ∀ l : L, dM ∘ₗ ρ l = ρ l ∘ₗ dM)
    {a b : ℤ} (hsupp : ∀ q : ℤ, q < a ∨ b < q → 𝒩 q = ⊥)
    {p : ℕ} (hp : b - a < (p : ℤ)) :
    homotopyTransferBracket c ρ p = 0 := by
  have hinf := isLInfinityModule_homotopyTransfer c hdM_sq ℳ 𝒩 hdN_mem hincl hproj hhom ρ
    hρ_mem hρ_comm
  ext x y
  rw [zero_apply, LinearMap.zero_apply]
  induction y using DirectSum.Decomposition.inductionOn 𝒩 with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, hy₁, hy₂, add_zero]
  | @homogeneous q y =>
    have hmem : homotopyTransferBracket c ρ p x (y : N) ∈ 𝒩 (q - (p : ℤ)) :=
      hinf.bracket_mem p x y.2
    by_cases hqa : q < a ∨ b < q
    · have hy0 : (y : N) = 0 := by
        have hybot : (y : N) ∈ (⊥ : Submodule R N) := by
          rw [← hsupp q hqa]
          exact y.2
        rwa [Submodule.mem_bot] at hybot
      rw [hy0, map_zero]
    · push Not at hqa
      have hlo : q - (p : ℤ) < a := by omega
      have hbot := hsupp (q - (p : ℤ)) (Or.inl hlo)
      rwa [hbot, Submodule.mem_bot] at hmem

end HomotopyTransfer

end DifferentialGraded
