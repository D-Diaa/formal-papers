/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.TwistedGroupoid.TorusBundle

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Topology.ContinuousMap.Ideals
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Continuous Fiber Norms, Bundle Separation, and ELPW Path-Independence

Proves density of $C(X)$-trigonometric polynomials, fiber norm separation on compact Hausdorff
bases (via irreducible GNS representations and Schur lemma), continuity of fiber norms
$x \mapsto \|\mathrm{ev}_x(b)\|$ (upper semicontinuity via fiber quotients and lower
semicontinuity via finitely supported $\ell^2$-vectors), the `IsNoncommutativeTorusBundle`
structure over $[0, 1]$, and path-independence of ELPW parallel transport between any two
continuous alternating paths with matching endpoints.

## Main declarations

- `CStarAlgebra.TwistedTorusBundle.eq_zero_of_eval_eq_zero`,
  `CStarAlgebra.TwistedTorusBundle.continuous_norm_eval`,
  `CStarAlgebra.twistedTorusBundle_isNoncommutativeTorusBundle`,
  `CStarAlgebra.elpwParallelTransport_eq_of_endpoints`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

section TwistedTorusBundleContinuity

namespace TwistedTorusBundle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  {θ : X → Matrix (Fin n) (Fin n) ℝ}

/-- Every element of `TwistedTorusBundle hθ halt` is in the norm-closure of the $\mathbb{C}$-span
of `centerIncl f * (weyl k : _)`, i.e., $C(X)$-trigonometric polynomials are dense. -/
theorem span_center_weyl_dense (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) :
    Dense (Submodule.span ℂ
      {b : TwistedTorusBundle hθ halt |
        ∃ (f : C(X, ℂ)) (k : Fin n → ℤ), b = centerIncl hθ halt f * (weyl hθ halt k : _)} :
      Set (TwistedTorusBundle hθ halt)) := by
  let B := TwistedTorusBundle hθ halt
  let S : Set B := {b | ∃ (f : C(X, ℂ)) (k : Fin n → ℤ),
    b = centerIncl hθ halt f * (weyl hθ halt k : B)}
  let ph (i j : Fin n) : unitary C(X, ℂ) :=
    ⟨twistedBundlePhase hθ i j, twistedBundlePhase_star_mul hθ i j,
      twistedBundlePhase_mul_star hθ i j⟩
  have hgen_inv : ∀ (i j : Fin n),
      (gen hθ halt i : B) * (((gen hθ halt j)⁻¹ : unitary B) : B) =
        centerIncl hθ halt (star (twistedBundlePhase hθ i j)) *
          ((((gen hθ halt j)⁻¹ : unitary B) : B) * (gen hθ halt i : B)) := fun i j ↦ by
    have h1 := gen_twist hθ halt j i
    rw [twistedBundlePhase_swap hθ halt i j] at h1
    have hL : (((gen hθ halt j)⁻¹ : unitary B) : B) * (gen hθ halt j : B) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    have hR : (gen hθ halt j : B) * (((gen hθ halt j)⁻¹ : unitary B) : B) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    calc (gen hθ halt i : B) * (((gen hθ halt j)⁻¹ : unitary B) : B)
        = (((gen hθ halt j)⁻¹ : unitary B) : B) * ((gen hθ halt j : B) * (gen hθ halt i : B)) *
            (((gen hθ halt j)⁻¹ : unitary B) : B) := by
          rw [← mul_assoc _ (gen hθ halt j : B), hL, one_mul]
      _ = (((gen hθ halt j)⁻¹ : unitary B) : B) *
            (centerIncl hθ halt (star (twistedBundlePhase hθ i j)) *
              ((gen hθ halt i : B) * (gen hθ halt j : B))) *
            (((gen hθ halt j)⁻¹ : unitary B) : B) := by rw [h1]
      _ = centerIncl hθ halt (star (twistedBundlePhase hθ i j)) *
            ((((gen hθ halt j)⁻¹ : unitary B) : B) * (gen hθ halt i : B)) := by
          rw [← mul_assoc _ (centerIncl hθ halt _), ← centerIncl_comm, mul_assoc, mul_assoc,
            mul_assoc (gen hθ halt i : B), hR, mul_one, ← mul_assoc]
  have hgen_zpow_r : ∀ (i j : Fin n) (m : ℤ),
      (gen hθ halt i : B) * ((gen hθ halt j ^ m : unitary B) : B) =
        centerIncl hθ halt ((ph i j ^ m : unitary C(X, ℂ)) : C(X, ℂ)) *
          (((gen hθ halt j ^ m : unitary B) : B) * (gen hθ halt i : B)) := fun i j m ↦ by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add, zpow_one, zpow_add, zpow_one, Submonoid.coe_mul, Submonoid.coe_mul,
        ← mul_assoc, ih, mul_assoc (centerIncl hθ halt _), mul_assoc, gen_twist hθ halt i j,
        ← mul_assoc _ (centerIncl hθ halt _), ← centerIncl_comm, ← mul_assoc,
        ← mul_assoc (centerIncl hθ halt _), ← map_mul]
      simp only [mul_assoc, ph]
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        Submonoid.coe_mul, Submonoid.coe_mul, ← mul_assoc, ih, mul_assoc (centerIncl hθ halt _),
        mul_assoc, hgen_inv i j, ← mul_assoc _ (centerIncl hθ halt _), ← centerIncl_comm,
        ← mul_assoc, ← mul_assoc (centerIncl hθ halt _), ← map_mul]
      have hinv_ph : (((ph i j)⁻¹ : unitary C(X, ℂ)) : C(X, ℂ)) =
          star (twistedBundlePhase hθ i j) := rfl
      rw [hinv_ph]
      simp only [mul_assoc]
  have hgen_zpow_comm : ∀ (i j : Fin n) (a b : ℤ),
      ∃ f : C(X, ℂ), ((gen hθ halt i ^ a : unitary B) : B) * ((gen hθ halt j ^ b : unitary B) : B) =
        centerIncl hθ halt f * (((gen hθ halt j ^ b : unitary B) : B) *
          ((gen hθ halt i ^ a : unitary B) : B)) := fun i j a b ↦ by
    induction a using Int.induction_on with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      rcases ih with ⟨f, hf⟩
      refine ⟨f * ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)), ?_⟩
      rw [zpow_add, zpow_one, Submonoid.coe_mul, mul_assoc, hgen_zpow_r i j b,
        ← mul_assoc _ (centerIncl hθ halt _), ← centerIncl_comm, mul_assoc (centerIncl hθ halt _),
        ← mul_assoc ((gen hθ halt i ^ (k : ℤ) : unitary B) : B), hf,
        ← mul_assoc (centerIncl hθ halt _), ← mul_assoc (centerIncl hθ halt _), ← map_mul,
        mul_comm _ f]
      simp only [mul_assoc]
    | pred k ih =>
      rcases ih with ⟨f, hf⟩
      have hinv_b : (((gen hθ halt i)⁻¹ : unitary B) : B) * ((gen hθ halt j ^ b : unitary B) : B) =
          centerIncl hθ halt (star ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ))) *
            (((gen hθ halt j ^ b : unitary B) : B) * (((gen hθ halt i)⁻¹ : unitary B) : B)) := by
        have h1 := hgen_zpow_r i j b
        have hL : (((gen hθ halt i)⁻¹ : unitary B) : B) * (gen hθ halt i : B) = 1 := by
          rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
        have hR : (gen hθ halt i : B) * (((gen hθ halt i)⁻¹ : unitary B) : B) = 1 := by
          rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
        have hps : star ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)) *
            ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)) = 1 := (ph i j ^ b).2.1
        calc (((gen hθ halt i)⁻¹ : unitary B) : B) * ((gen hθ halt j ^ b : unitary B) : B)
            = centerIncl hθ halt (star ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ))) *
                centerIncl hθ halt ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)) *
                ((((gen hθ halt i)⁻¹ : unitary B) : B) *
                  ((gen hθ halt j ^ b : unitary B) : B)) := by
              rw [← map_mul, hps, map_one, one_mul]
          _ = centerIncl hθ halt (star ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ))) *
                ((((gen hθ halt i)⁻¹ : unitary B) : B) *
                  (centerIncl hθ halt ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)) *
                    (((gen hθ halt j ^ b : unitary B) : B) * (gen hθ halt i : B))) *
                  (((gen hθ halt i)⁻¹ : unitary B) : B)) := by
              have hmid : centerIncl hθ halt ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)) *
                    ((((gen hθ halt i)⁻¹ : unitary B) : B) *
                      ((gen hθ halt j ^ b : unitary B) : B)) =
                  (((gen hθ halt i)⁻¹ : unitary B) : B) *
                    (centerIncl hθ halt ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)) *
                      (((gen hθ halt j ^ b : unitary B) : B) * (gen hθ halt i : B))) *
                    (((gen hθ halt i)⁻¹ : unitary B) : B) := by
                rw [← mul_assoc _ (centerIncl hθ halt ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ))),
                  ← centerIncl_comm, mul_assoc (centerIncl hθ halt _),
                  mul_assoc (centerIncl hθ halt _),
                  mul_assoc (((gen hθ halt i)⁻¹ : unitary B) : B),
                  mul_assoc ((gen hθ halt j ^ b : unitary B) : B), hR, mul_one]
              rw [mul_assoc, hmid]
          _ = centerIncl hθ halt (star ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ))) *
                ((((gen hθ halt i)⁻¹ : unitary B) : B) *
                  ((gen hθ halt i : B) * ((gen hθ halt j ^ b : unitary B) : B)) *
                  (((gen hθ halt i)⁻¹ : unitary B) : B)) := by rw [← h1]
          _ = _ := by rw [← mul_assoc _ (gen hθ halt i : B), hL, one_mul]
      refine ⟨f * star ((ph i j ^ b : unitary C(X, ℂ)) : C(X, ℂ)), ?_⟩
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Submonoid.coe_mul, mul_assoc, hinv_b,
        ← mul_assoc _ (centerIncl hθ halt _), ← centerIncl_comm, mul_assoc (centerIncl hθ halt _),
        ← mul_assoc ((gen hθ halt i ^ (-(k : ℤ)) : unitary B) : B), hf,
        ← mul_assoc (centerIncl hθ halt _), ← mul_assoc (centerIncl hθ halt _), ← map_mul,
        mul_comm _ f]
      simp only [mul_assoc]
  -- Product of any list of generator powers reorders to `centerIncl f * weyl k`
  have hweyl_mul_gen : ∀ (k : Fin n → ℤ) (i : Fin n) (a : ℤ),
      ∃ f : C(X, ℂ), (weyl hθ halt k : B) * ((gen hθ halt i ^ a : unitary B) : B) =
        centerIncl hθ halt f * (weyl hθ halt (k + Pi.single i a) : B) := by
    intro k i a
    have hsplit : ∀ {m : ℕ} (v : Fin m → unitary B) (j : Fin m) (u : unitary B),
        (∀ l, ∃ f : C(X, ℂ), (v l : B) * (u : B) = centerIncl hθ halt f * ((u : B) * (v l : B))) →
        ∃ f : C(X, ℂ), ((List.ofFn v).prod : B) * (u : B) =
          centerIncl hθ halt f *
            ((List.ofFn (Function.update v j (v j * u))).prod : B) := by
      intro m
      induction m with
      | zero => intro _ j; exact j.elim0
      | succ m ih =>
        intro v j u hcomm
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · have htail : ∀ l : List (unitary B),
              (∀ w ∈ l, ∃ f : C(X, ℂ), (w : B) * (u : B) =
                centerIncl hθ halt f * ((u : B) * (w : B))) →
              ∃ f : C(X, ℂ), (l.prod : B) * (u : B) =
                centerIncl hθ halt f * ((u : B) * (l.prod : B)) := by
            intro l
            induction l with
            | nil => intro _; exact ⟨1, by simp⟩
            | cons w t iht =>
              intro hw
              rcases hw w (List.mem_cons_self ..) with ⟨f₁, hf₁⟩
              rcases iht (fun x hx ↦ hw x (List.mem_cons_of_mem w hx)) with ⟨f₂, hf₂⟩
              refine ⟨f₂ * f₁, ?_⟩
              calc ((w :: t).prod : B) * (u : B)
                  = (w : B) * ((t.prod : B) * (u : B)) := by
                    rw [List.prod_cons, Submonoid.coe_mul, mul_assoc]
                _ = (w : B) * (centerIncl hθ halt f₂ * ((u : B) * (t.prod : B))) := by rw [hf₂]
                _ = centerIncl hθ halt f₂ * (((w : B) * (u : B)) * (t.prod : B)) := by
                    rw [← mul_assoc, ← centerIncl_comm, mul_assoc, mul_assoc]
                _ = centerIncl hθ halt f₂ *
                      ((centerIncl hθ halt f₁ * ((u : B) * (w : B))) * (t.prod : B)) := by
                    rw [hf₁]
                _ = centerIncl hθ halt (f₂ * f₁) * ((u : B) * ((w :: t).prod : B)) := by
                    rw [List.prod_cons, Submonoid.coe_mul, map_mul]
                    simp only [mul_assoc]
          rcases htail (List.ofFn fun l : Fin m ↦ v l.succ) (fun w hw ↦ by
            rcases List.mem_ofFn.mp hw with ⟨l, rfl⟩; exact hcomm l.succ) with ⟨f, hf⟩
          refine ⟨f, ?_⟩
          rw [List.ofFn_succ, List.prod_cons, Submonoid.coe_mul, mul_assoc, hf,
            ← mul_assoc _ (centerIncl hθ halt _), ← centerIncl_comm, mul_assoc,
            List.ofFn_succ, List.prod_cons, Submonoid.coe_mul]
          simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
            Submonoid.coe_mul, mul_assoc]
        · rcases ih (fun l ↦ v l.succ) j' u (fun l ↦ hcomm l.succ) with ⟨f, hf⟩
          refine ⟨f, ?_⟩
          rw [List.ofFn_succ, List.prod_cons, Submonoid.coe_mul, mul_assoc, hf,
            ← mul_assoc _ (centerIncl hθ halt _), ← centerIncl_comm, mul_assoc,
            List.ofFn_succ, List.prod_cons, Submonoid.coe_mul]
          have hupd : (Function.update (fun l : Fin m ↦ v l.succ) j' (v j'.succ * u)) =
              fun l : Fin m ↦ Function.update v j'.succ (v j'.succ * u) l.succ := by
            funext l
            by_cases hlj : l = j'
            · subst hlj; simp [Function.update_self]
            · have hne : l.succ ≠ j'.succ := fun h ↦ hlj (Fin.succ_injective m h)
              simp [Function.update_of_ne hlj, Function.update_of_ne hne]
          rw [hupd, Function.update_of_ne (Fin.succ_ne_zero _).symm]
    rcases hsplit (fun j : Fin n ↦ (gen hθ halt j ^ k j : unitary B)) i
        (gen hθ halt i ^ a) (fun l ↦ hgen_zpow_comm l i (k l) a) with ⟨f, hf⟩
    refine ⟨f, hf.trans (congrArg (centerIncl hθ halt f * ·) ?_)⟩
    have hfun : Function.update (fun j : Fin n ↦ (gen hθ halt j ^ k j : unitary B)) i
          (gen hθ halt i ^ k i * gen hθ halt i ^ a) =
        fun j : Fin n ↦ (gen hθ halt j ^ ((k + Pi.single i a : Fin n → ℤ) j) : unitary B) := by
      funext j; by_cases hj : j = i
      · subst hj; simp [Function.update_self, Pi.single_eq_same, zpow_add]
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    exact congrArg (fun g : Fin n → unitary B ↦ ((List.ofFn g).prod : B)) hfun
  have hweyl_mul : ∀ k l : Fin n → ℤ,
      ∃ f : C(X, ℂ), (weyl hθ halt k : B) * (weyl hθ halt l : B) =
        centerIncl hθ halt f * (weyl hθ halt (k + l) : B) := by
    intro k l
    have hfold : ∀ (m : ℕ) (hm : m ≤ n),
        ∃ f : C(X, ℂ),
          (weyl hθ halt k : B) *
            ((List.ofFn fun j : Fin m ↦ (gen hθ halt ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ^
              l ⟨j.1, lt_of_lt_of_le j.2 hm⟩ : unitary B)).prod : B) =
            centerIncl hθ halt f *
              (weyl hθ halt (fun j ↦ k j + if j.1 < m then l j else 0) : B) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨1, by simp⟩
      | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_succ_le hm) with ⟨f₁, hf₁⟩
        let idx : Fin n := ⟨m, hm⟩
        rcases hweyl_mul_gen (fun j ↦ k j + if j.1 < m then l j else 0) idx (l idx) with ⟨f₂, hf₂⟩
        refine ⟨f₁ * f₂, ?_⟩
        have hlist : (List.ofFn fun j : Fin (m + 1) ↦
              (gen hθ halt ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ^
                l ⟨j.1, lt_of_lt_of_le j.2 hm⟩ : unitary B)) =
            (List.ofFn fun j : Fin m ↦
              (gen hθ halt ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ ^
                l ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩ : unitary B)) ++
              [(gen hθ halt idx ^ l idx : unitary B)] := by
          rw [List.ofFn_succ', List.concat_eq_append]; rfl
        rw [hlist, List.prod_append, List.prod_singleton, Submonoid.coe_mul, ← mul_assoc, hf₁,
          mul_assoc, hf₂, ← mul_assoc, ← map_mul]
        have hexp : ((fun j : Fin n ↦ k j + if j.1 < m then l j else 0) +
              Pi.single idx (l idx)) =
            fun j : Fin n ↦ k j + if j.1 < m + 1 then l j else 0 := by
          funext j
          by_cases hjm : j.1 < m
          · have hne : j ≠ idx := fun h ↦ by subst h; exact Nat.lt_irrefl m hjm
            simp [hjm, Nat.lt_succ_of_lt hjm, Pi.single_eq_of_ne hne]
          · by_cases hje : j.1 = m
            · have heq : j = idx := Fin.ext hje
              subst heq; simp [idx]
            · have hne : j ≠ idx := fun h ↦ hje (congrArg Fin.val h)
              have hnot : ¬ j.1 < m + 1 := by omega
              simp [hjm, hnot, Pi.single_eq_of_ne hne]
        rw [hexp]
    rcases hfold n le_rfl with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    have hfun : (fun j : Fin n ↦ k j + if j.1 < n then l j else 0) = k + l :=
      funext fun j ↦ by simp [j.2]
    rw [hfun] at hf
    exact hf
  have hweyl_star : ∀ k : Fin n → ℤ,
      ∃ f : C(X, ℂ),
        star (weyl hθ halt k : B) = centerIncl hθ halt f * (weyl hθ halt (-k) : B) := by
    intro k
    rcases hweyl_mul k (-k) with ⟨f, hf⟩
    have h0 : weyl hθ halt (k + -k) = 1 := by
      rw [add_neg_cancel, weyl_zero]
    rw [h0, OneMemClass.coe_one, mul_one] at hf
    have hinv : star (weyl hθ halt k : B) * (weyl hθ halt k : B) = 1 := (weyl hθ halt k).2.1
    refine ⟨star f, ?_⟩
    have hmul := congrArg (fun z ↦ star (weyl hθ halt k : B) * z) hf
    rw [← mul_assoc, hinv, one_mul] at hmul
    have hstar := congrArg star hmul
    rw [star_mul, star_star, ← map_star] at hstar
    calc star (weyl hθ halt k : B)
        = star (weyl hθ halt k : B) * 1 := (mul_one _).symm
      _ = star (weyl hθ halt k : B) *
            (star (weyl hθ halt (-k) : B) * (weyl hθ halt (-k) : B)) := by
          rw [(weyl hθ halt (-k)).2.1]
      _ = star (weyl hθ halt k : B) *
            ((centerIncl hθ halt (star f) * (weyl hθ halt k : B)) * (weyl hθ halt (-k) : B)) := by
          rw [hstar]
      _ = centerIncl hθ halt (star f) *
            ((star (weyl hθ halt k : B) * (weyl hθ halt k : B)) * (weyl hθ halt (-k) : B)) := by
          rw [← mul_assoc, ← mul_assoc, ← centerIncl_comm, mul_assoc, mul_assoc, mul_assoc]
      _ = centerIncl hθ halt (star f) * (weyl hθ halt (-k) : B) := by rw [hinv, one_mul]
  -- Now `closure (Submodule.span ℂ S)` is a closed `StarSubalgebra` containing `centerIncl`, `gen`
  let A₀ : StarSubalgebra ℂ B :=
    { carrier := (Submodule.span ℂ S : Set B)
      add_mem' := fun ha hb ↦ add_mem ha hb
      one_mem' := Submodule.subset_span ⟨1, 0, by
        rw [map_one, weyl_zero, OneMemClass.coe_one, mul_one]⟩
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h) ha
        rcases hx with ⟨f₁, k₁, rfl⟩
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h) hb
        rcases hy with ⟨f₂, k₂, rfl⟩
        rcases hweyl_mul k₁ k₂ with ⟨g, hg⟩
        refine Submodule.subset_span ⟨f₁ * f₂ * g, k₁ + k₂, ?_⟩
        rw [mul_assoc, ← mul_assoc (weyl hθ halt k₁ : B), ← centerIncl_comm, mul_assoc, hg,
          ← mul_assoc (centerIncl hθ halt f₂), ← mul_assoc, ← map_mul, ← map_mul, mul_assoc]
      algebraMap_mem' := fun c ↦ by
        refine Submodule.subset_span ⟨ContinuousMap.const X c, 0, ?_⟩
        rw [weyl_zero, OneMemClass.coe_one, mul_one]
        exact ((centerIncl hθ halt).commutes c).symm
      star_mem' := fun {a} ha ↦ by
        refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [star_add]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [star_smul]; exact Submodule.smul_mem _ _ h) ha
        rcases hx with ⟨f, k, rfl⟩
        rcases hweyl_star k with ⟨g, hg⟩
        refine Submodule.subset_span ⟨g * star f, -k, ?_⟩
        calc star (centerIncl hθ halt f * (weyl hθ halt k : B))
            = star (weyl hθ halt k : B) * centerIncl hθ halt (star f) := by
              rw [star_mul, map_star]
          _ = centerIncl hθ halt g * ((weyl hθ halt (-k) : B) * centerIncl hθ halt (star f)) := by
              rw [hg, mul_assoc]
          _ = centerIncl hθ halt (g * star f) * (weyl hθ halt (-k) : B) := by
              rw [← centerIncl_comm, ← mul_assoc, map_mul] }
  let Abar := A₀.topologicalClosure
  have hAbar_closed : IsClosed (Abar : Set B) := A₀.isClosed_topologicalClosure
  let _ : CStarAlgebra Abar := StarSubalgebra.cstarAlgebra Abar (h_closed := hAbar_closed)
  have hι_mem : ∀ f : C(X, ℂ), centerIncl hθ halt f ∈ Abar := fun f ↦
    A₀.le_topologicalClosure (Submodule.subset_span ⟨f, 0, by
      rw [weyl_zero, OneMemClass.coe_one, mul_one]⟩)
  have hgen_mem : ∀ j : Fin n, (gen hθ halt j : B) ∈ Abar := fun j ↦
    A₀.le_topologicalClosure (Submodule.subset_span ⟨1, Pi.single j (1 : ℤ), by
      rw [map_one, one_mul]
      have hprod : (List.ofFn fun l : Fin n ↦
          (gen hθ halt l ^ ((Pi.single j (1 : ℤ) : Fin n → ℤ) l) : unitary B)).prod =
            gen hθ halt j := by
        have hgeneral : ∀ {m : ℕ} (v : Fin m → unitary B) (j : Fin m),
            (List.ofFn fun l : Fin m ↦ if l = j then v j else 1).prod = v j := by
          intro m
          induction m with
          | zero => intro _ j; exact j.elim0
          | succ m ih =>
            intro v j
            refine Fin.cases ?_ (fun j' ↦ ?_) j
            · rw [List.ofFn_succ, List.prod_cons, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
              have htail : (List.ofFn fun l : Fin m ↦
                  if l.succ = (0 : Fin (m + 1)) then v 0 else 1) =
                  List.replicate m (1 : unitary B) := by
                simp only [Fin.succ_ne_zero, ↓reduceIte, List.ofFn_const]
              rw [htail, List.prod_replicate, one_pow, mul_one]
            · rw [List.ofFn_succ, List.prod_cons,
                ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j'), one_mul]
              simpa [Fin.succ_inj] using ih (fun l ↦ v l.succ) j'
        have heq : (fun l : Fin n ↦
              (gen hθ halt l ^ ((Pi.single j (1 : ℤ) : Fin n → ℤ) l) : unitary B)) =
            (fun l : Fin n ↦ if l = j then gen hθ halt j else 1) := by
          funext l; by_cases hlj : l = j
          · subst hlj; simp [Pi.single_eq_same]
          · simp [hlj]
        rw [heq]; exact hgeneral (gen hθ halt) j
      exact congrArg Subtype.val hprod.symm⟩)
  let ιbar : C(X, ℂ) →⋆ₐ[ℂ] Abar :=
    { toFun := fun f ↦ ⟨centerIncl hθ halt f, hι_mem f⟩,
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _),
      commutes' := fun c ↦ Subtype.ext ((centerIncl hθ halt).commutes c),
      map_star' := fun _ ↦ Subtype.ext (map_star _ _) }
  let Ubar : Fin n → unitary Abar := fun j ↦
    ⟨⟨(gen hθ halt j : B), hgen_mem j⟩,
      Subtype.ext (gen hθ halt j).2.1, Subtype.ext (gen hθ halt j).2.2⟩
  obtain ⟨Φ, ⟨hΦι, hΦU⟩, _⟩ := existsUnique_lift hθ halt (D := Abar) ιbar Ubar
    (fun f b ↦ Subtype.ext (centerIncl_comm hθ halt f b.1))
    (fun j l ↦ Subtype.ext (gen_twist hθ halt j l))
  have hcomp : Abar.subtype.comp Φ = StarAlgHom.id ℂ B := by
    obtain ⟨_, _, hu⟩ := existsUnique_lift hθ halt (centerIncl hθ halt) (gen hθ halt)
      (centerIncl_comm hθ halt) (gen_twist hθ halt)
    exact (hu (Abar.subtype.comp Φ) ⟨fun f ↦ congrArg Subtype.val (hΦι f),
      fun j ↦ congrArg Subtype.val (hΦU j)⟩).trans
      (hu (StarAlgHom.id ℂ B) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
  intro b
  have hb : b ∈ (Abar : Set B) := by
    have hmem : (Φ b : B) ∈ Abar := (Φ b).2
    rwa [show (Φ b : B) = b from DFunLike.congr_fun hcomp b] at hmem
  exact hb

/-- Uniqueness principle for unital `$*$`-homomorphisms out of `TwistedTorusBundle hθ halt`: two
homomorphisms agreeing on `centerIncl` and `gen` are equal. -/
private lemma starAlgHom_ext_of_centerIncl_gen {D : Type} [CStarAlgebra D]
    (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    {Φ₁ Φ₂ : TwistedTorusBundle hθ halt →⋆ₐ[ℂ] D}
    (hι : ∀ f : C(X, ℂ), Φ₁ (centerIncl hθ halt f) = Φ₂ (centerIncl hθ halt f))
    (hU : ∀ j : Fin n, Φ₁ (gen hθ halt j : TwistedTorusBundle hθ halt) =
      Φ₂ (gen hθ halt j : TwistedTorusBundle hθ halt)) : Φ₁ = Φ₂ := by
  let B := TwistedTorusBundle hθ halt
  let S := {b : B | ∃ (f : C(X, ℂ)) (k : Fin n → ℤ),
    b = centerIncl hθ halt f * (weyl hθ halt k : B)}
  have hweyl : ∀ k : Fin n → ℤ, Φ₁ (weyl hθ halt k : B) = Φ₂ (weyl hθ halt k : B) := fun k ↦ by
    have hpow : ∀ (j : Fin n) (m : ℤ),
        Φ₁ ((gen hθ halt j ^ m : unitary B) : B) = Φ₂ ((gen hθ halt j ^ m : unitary B) : B) := by
      intro j m
      induction m using Int.induction_on with
      | zero => simp
      | succ a ih =>
        rw [zpow_add, zpow_one, Submonoid.coe_mul, map_mul, map_mul, ih, hU j]
      | pred a ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Submonoid.coe_mul, map_mul, map_mul, ih]
        have hinv : (((gen hθ halt j)⁻¹ : unitary B) : B) = star (gen hθ halt j : B) := rfl
        rw [hinv, map_star, map_star, hU j]
    have hlist : ∀ l : List (Fin n),
        Φ₁ ((l.map fun j ↦ (gen hθ halt j ^ k j : unitary B)).prod : B) =
          Φ₂ ((l.map fun j ↦ (gen hθ halt j ^ k j : unitary B)).prod : B) := by
      intro l
      induction l with
      | nil => simp
      | cons j t ih =>
        rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul, map_mul, hpow j (k j), ih]
    change Φ₁ ((List.ofFn fun j : Fin n ↦ (gen hθ halt j ^ k j : unitary B)).prod : B) =
      Φ₂ ((List.ofFn fun j : Fin n ↦ (gen hθ halt j ^ k j : unitary B)).prod : B)
    rw [List.ofFn_eq_map]
    exact hlist (List.finRange n)
  have hspan : ∀ b ∈ Submodule.span ℂ S, Φ₁ b = Φ₂ b := fun b hb ↦ by
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      (fun _ _ _ h ↦ by rw [map_smul, map_smul, h]) hb
    rcases hu with ⟨f, k, rfl⟩
    rw [map_mul, map_mul, hι f, hweyl k]
  have hcont₁ : Continuous Φ₁ := AddMonoidHomClass.continuous_of_bound Φ₁ 1 fun b ↦ by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le Φ₁.toNonUnitalStarAlgHom b
  have hcont₂ : Continuous Φ₂ := AddMonoidHomClass.continuous_of_bound Φ₂ 1 fun b ↦ by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le Φ₂.toNonUnitalStarAlgHom b
  have hclosed : IsClosed {b : B | Φ₁ b = Φ₂ b} := isClosed_eq hcont₁ hcont₂
  ext b
  exact hclosed.closure_subset_iff.mpr hspan (span_center_weyl_dense hθ halt b)

/-- Every irreducible representation of `TwistedTorusBundle hθ halt` on a Hilbert space `H`
factors through some fiber evaluation `eval hθ halt x₀`. -/
private lemma exists_factor_eval_of_isIrreducible [T2Space X]
    (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : TwistedTorusBundle hθ halt →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : π.IsIrreducible) :
    ∃ (x₀ : X)
      (ρ : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x₀)) →⋆ₐ[ℂ]
        (H →L[ℂ] H)),
      ρ.comp (eval hθ halt x₀) = π := by
  let B := TwistedTorusBundle hθ halt
  have hcomm_bot : π.toNonUnitalStarAlgHom.commutant = ⊥ :=
    (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp hirr).2
  have hnt_H : Nontrivial H :=
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot.mp
      hirr).1
  have hscal : ∀ f : C(X, ℂ), ∃ c : ℂ, π (centerIncl hθ halt f) = c • (1 : H →L[ℂ] H) := by
    intro f
    have hmem : π (centerIncl hθ halt f) ∈ π.toNonUnitalStarAlgHom.commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]
      intro a; change π (centerIncl hθ halt f) * π a = π a * π (centerIncl hθ halt f)
      rw [← map_mul, ← map_mul, centerIncl_comm]
    rw [hcomm_bot, VonNeumannAlgebra.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  have hscal_inj : Function.Injective (fun c : ℂ ↦ c • (1 : H →L[ℂ] H)) := by
    intro c₁ c₂ h
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
    exact smul_left_injective ℂ hξ (by simpa using congr($h ξ))
  let χfun : C(X, ℂ) → ℂ := fun f ↦ Classical.choose (hscal f)
  have hχfun : ∀ f : C(X, ℂ), π (centerIncl hθ halt f) = χfun f • (1 : H →L[ℂ] H) :=
    fun f ↦ Classical.choose_spec (hscal f)
  have hχ_add : ∀ f g : C(X, ℂ), χfun (f + g) = χfun f + χfun g := fun f g ↦ hscal_inj (by
    change χfun (f + g) • (1 : H →L[ℂ] H) = (χfun f + χfun g) • (1 : H →L[ℂ] H)
    rw [add_smul, ← hχfun, ← hχfun, ← hχfun, map_add, map_add])
  have hχ_smul : ∀ (c : ℂ) (f : C(X, ℂ)), χfun (c • f) = c * χfun f := fun c f ↦ hscal_inj (by
    change χfun (c • f) • (1 : H →L[ℂ] H) = (c * χfun f) • (1 : H →L[ℂ] H)
    rw [mul_smul, ← hχfun, ← hχfun, map_smul, map_smul])
  have hχ_one : χfun 1 = 1 := hscal_inj (by
    change χfun 1 • (1 : H →L[ℂ] H) = (1 : ℂ) • (1 : H →L[ℂ] H)
    rw [← hχfun, map_one, map_one, one_smul])
  have hχ_mul : ∀ f g : C(X, ℂ), χfun (f * g) = χfun f * χfun g := fun f g ↦ hscal_inj (by
    change χfun (f * g) • (1 : H →L[ℂ] H) = (χfun f * χfun g) • (1 : H →L[ℂ] H)
    rw [← hχfun, map_mul, map_mul, hχfun, hχfun, smul_mul_smul_comm, mul_one])
  let χlm : C(X, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := χfun, map_add' := hχ_add, map_smul' := fun c f ↦ hχ_smul c f }
  have hχ_bound : ∀ f : C(X, ℂ), ‖χlm f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    rw [one_mul]
    have hnorm1 : ‖(1 : H →L[ℂ] H)‖ = 1 := ContinuousLinearMap.norm_id
    have h1 : ‖χfun f‖ = ‖π (centerIncl hθ halt f)‖ := by
      rw [hχfun f, norm_smul, hnorm1, mul_one]
    have h2 : ‖π (centerIncl hθ halt f)‖ ≤ ‖centerIncl hθ halt f‖ :=
      NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _
    have h3 : ‖centerIncl hθ halt f‖ ≤ ‖f‖ :=
      NonUnitalStarAlgHom.norm_apply_le (centerIncl hθ halt).toNonUnitalStarAlgHom f
    exact h1.trans_le (h2.trans h3)
  let χclm : C(X, ℂ) →L[ℂ] ℂ := χlm.mkContinuous 1 hχ_bound
  let χ : WeakDual.characterSpace ℂ C(X, ℂ) :=
    ⟨χclm, by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      exact ⟨hχ_one, hχ_mul⟩⟩
  obtain ⟨x₀, hx₀⟩ := (WeakDual.CharacterSpace.continuousMapEval_bijective X ℂ).2 χ
  have hπ_cent : ∀ f : C(X, ℂ), π (centerIncl hθ halt f) = f x₀ • (1 : H →L[ℂ] H) := by
    intro f
    have hfx : χfun f = f x₀ :=
      (congrArg (fun ψ : WeakDual.characterSpace ℂ C(X, ℂ) ↦ ψ f) hx₀).symm
    rw [hχfun f, hfx]
  let v : Fin n → unitary (H →L[ℂ] H) := fun j ↦ Unitary.mapStarAlgHom π (gen hθ halt j)
  have hv : IsTwistedUnitaryFamily (θ x₀) v := fun j l ↦ by
    change π (gen hθ halt j : B) * π (gen hθ halt l : B) = _
    rw [← map_mul, gen_twist hθ halt j l, map_mul, hπ_cent, map_mul, smul_mul_assoc, one_mul,
      twistedBundlePhase_apply]; rfl
  obtain ⟨ρ, hρ, _⟩ := twistedGroupCStar_torus_existsUnique_lift (halt x₀) v hv
  refine ⟨x₀, ρ, starAlgHom_ext_of_centerIncl_gen hθ halt
    (fun f ↦ by rw [StarAlgHom.comp_apply, eval_centerIncl, map_smul, map_one, hπ_cent f])
    (fun j ↦ by rw [StarAlgHom.comp_apply, eval_gen, hρ j]; rfl)⟩

/-- **Fiber norm attainment & separation** on a compact Hausdorff base `X`: for every element `b`
of `TwistedTorusBundle hθ halt`, `(∀ x, eval hθ halt x b = 0) → b = 0`. -/
theorem eq_zero_of_eval_eq_zero [T2Space X] (hθ : Continuous θ)
    (halt : ∀ x, (θ x).IsAlternating) {b : TwistedTorusBundle hθ halt}
    (hb : ∀ x : X, eval hθ halt x b = 0) : b = 0 := by
  let B := TwistedTorusBundle hθ halt
  by_contra hb0
  have _ : Nontrivial B := ⟨⟨b, 0, hb0⟩⟩
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨φ, hφ_ext, hφ_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self b
  let ω : B →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap φ hφ_ext.1
  have hirr : ω.gnsStarAlgHom.IsIrreducible :=
    (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ_ext.1).mp hφ_ext
  obtain ⟨x₀, ρ, hfac⟩ := exists_factor_eval_of_isIrreducible hθ halt ω.gnsStarAlgHom hirr
  have hπb : ω.gnsStarAlgHom b = 0 := by
    have := DFunLike.congr_fun hfac b
    rw [StarAlgHom.comp_apply, hb x₀, map_zero] at this
    exact this.symm
  have hnorm0 : (‖b‖ : ℂ) ^ 2 = 0 := by
    have hin : ⟪ω.gnsStarAlgHom b ω.gnsVector, ω.gnsStarAlgHom b ω.gnsVector⟫_ℂ =
        ω (star b * b) := ω.inner_gnsStarAlgHom_gnsVector b b
    rw [hπb, zero_apply, inner_zero_left] at hin
    exact hφ_val.symm.trans hin.symm
  have hsq : (‖b‖ : ℂ) = 0 := by simpa [sq] using hnorm0
  exact hb0 (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hsq))

/-- Factoring a unital `$*$`-homomorphism out of `TwistedTorusBundle hθ halt` that sends
`centerIncl f` to `f x₀ • 1` through the fiber evaluation `eval hθ halt x₀`. -/
private lemma exists_factor_eval_of_centerIncl {D : Type} [CStarAlgebra D]
    (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) (x₀ : X)
    (q : TwistedTorusBundle hθ halt →⋆ₐ[ℂ] D)
    (hq_cent : ∀ f : C(X, ℂ), q (centerIncl hθ halt f) = f x₀ • (1 : D)) :
    ∃ ψ : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x₀)) →⋆ₐ[ℂ] D,
      ψ.comp (eval hθ halt x₀) = q := by
  let B := TwistedTorusBundle hθ halt
  let vq : Fin n → unitary D := fun j ↦ Unitary.mapStarAlgHom q (gen hθ halt j)
  have hvq : IsTwistedUnitaryFamily (θ x₀) vq := fun j l ↦ by
    change q (gen hθ halt j : B) * q (gen hθ halt l : B) = _
    rw [← map_mul, gen_twist hθ halt j l, map_mul, hq_cent, map_mul, smul_mul_assoc, one_mul,
      twistedBundlePhase_apply]; rfl
  obtain ⟨ψ, hψ, _⟩ := twistedGroupCStar_torus_existsUnique_lift (halt x₀) vq hvq
  exact ⟨ψ, starAlgHom_ext_of_centerIncl_gen hθ halt
    (fun f ↦ by rw [StarAlgHom.comp_apply, eval_centerIncl, map_smul, map_one, hq_cent f])
    (fun j ↦ by rw [StarAlgHom.comp_apply, eval_gen, hψ j]; rfl)⟩

/-- Upper semicontinuity of $x \mapsto \|\mathrm{ev}_x(b)\|$ via the fiber ideal $I_{x_0}$. -/
private lemma upperSemicontinuous_norm_eval (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (b : TwistedTorusBundle hθ halt) (x₀ : X) {r : ℝ} (hr : ‖eval hθ halt x₀ b‖ < r) :
    ∀ᶠ x in 𝓝 x₀, ‖eval hθ halt x b‖ < r := by
  let B := TwistedTorusBundle hθ halt
  let S₀ : Set B := {z | ∃ (f : C(X, ℂ)) (c : B), f x₀ = 0 ∧ z = centerIncl hθ halt f * c}
  let I₀ : TwoSidedIdeal B :=
    TwoSidedIdeal.mk' (Submodule.span ℂ S₀ : Set B) (Submodule.zero_mem _)
      (fun ha hb ↦ add_mem ha hb) (fun ha ↦ neg_mem ha)
      (fun {a y} hy ↦ by
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h) hy
        rcases hz with ⟨f, c, hfx, rfl⟩
        exact Submodule.subset_span ⟨f, a * c, hfx, by
          rw [← mul_assoc, ← centerIncl_comm, mul_assoc]⟩)
      (fun {y a} hy ↦ by
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h) hy
        rcases hz with ⟨f, c, hfx, rfl⟩
        exact Submodule.subset_span ⟨f, c * a, hfx, by rw [mul_assoc]⟩)
  let Ibar : TwoSidedIdeal B :=
    TwoSidedIdeal.mk' (closure (I₀ : Set B)) (subset_closure I₀.zero_mem)
      (fun {x y} hx hy ↦ by
        have hpair : (x, y) ∈ closure ((I₀ : Set B) ×ˢ (I₀ : Set B)) := by
          rw [closure_prod_eq]; exact ⟨hx, hy⟩
        have hsub : (fun p : B × B ↦ p.1 + p.2) '' closure ((I₀ : Set B) ×ˢ (I₀ : Set B)) ⊆
            closure ((fun p : B × B ↦ p.1 + p.2) '' ((I₀ : Set B) ×ˢ (I₀ : Set B))) :=
          image_closure_subset_closure_image continuous_add
        refine closure_mono ?_ (hsub ⟨(x, y), hpair, rfl⟩)
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact I₀.add_mem hu hv)
      (fun {x} hx ↦ by
        have hsub : Neg.neg '' closure (I₀ : Set B) ⊆ closure (Neg.neg '' (I₀ : Set B)) :=
          image_closure_subset_closure_image continuous_neg
        refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
        rintro _ ⟨u, hu, rfl⟩
        exact I₀.neg_mem hu)
      (fun {a y} hy ↦ by
        have hsub : (a * ·) '' closure (I₀ : Set B) ⊆ closure ((a * ·) '' (I₀ : Set B)) :=
          image_closure_subset_closure_image (continuous_const.mul continuous_id)
        refine closure_mono ?_ (hsub ⟨y, hy, rfl⟩)
        rintro _ ⟨u, hu, rfl⟩
        exact I₀.mul_mem_left a u hu)
      (fun {y a} hy ↦ by
        have hsub : (· * a) '' closure (I₀ : Set B) ⊆ closure ((· * a) '' (I₀ : Set B)) :=
          image_closure_subset_closure_image (continuous_id.mul continuous_const)
        refine closure_mono ?_ (hsub ⟨y, hy, rfl⟩)
        rintro _ ⟨u, hu, rfl⟩
        exact I₀.mul_mem_right u a hu)
  have hIbar_coe : (Ibar : Set B) = closure (I₀ : Set B) := TwoSidedIdeal.coe_mk' ..
  have hI0_coe : (I₀ : Set B) = (Submodule.span ℂ S₀ : Set B) := TwoSidedIdeal.coe_mk' ..
  have hIbar_closed : IsClosed (Ibar : Set B) := by
    rw [hIbar_coe]; exact isClosed_closure
  have _ : IsClosed (Ibar : Set B) := hIbar_closed
  -- Build the quotient homomorphism explicitly using the `CStarAlgebra` instance on `B ⧸ Ibar`
  have hmk1 : TwoSidedIdeal.Quotient.mk Ibar (1 : B) = 1 := by
    have h := map_one (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom Ibar)
    rwa [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply] at h
  let q : B →⋆ₐ[ℂ] B ⧸ Ibar :=
    { toFun := fun a ↦ TwoSidedIdeal.Quotient.mk Ibar a
      map_one' := hmk1
      map_mul' := fun x y ↦ map_mul (TwoSidedIdeal.Quotient.mk Ibar) x y
      map_zero' := map_zero (TwoSidedIdeal.Quotient.mk Ibar)
      map_add' := fun x y ↦ map_add (TwoSidedIdeal.Quotient.mk Ibar) x y
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        have h := map_smul (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom Ibar) c (1 : B)
        rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
          TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, hmk1] at h
        exact h
      map_star' := fun x ↦ by
        have h := map_star (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom Ibar) x
        rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
          TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply] at h
        exact h }
  have hq_cent : ∀ f : C(X, ℂ), q (centerIncl hθ halt f) = f x₀ • (1 : B ⧸ Ibar) := fun f ↦ by
    have hdiff : centerIncl hθ halt (f - ContinuousMap.const X (f x₀)) ∈ Ibar := by
      have h0 : (f - ContinuousMap.const X (f x₀)) x₀ = 0 := sub_self (f x₀)
      have hmem0 : centerIncl hθ halt (f - ContinuousMap.const X (f x₀)) ∈ I₀ :=
        (TwoSidedIdeal.mem_mk' ..).mpr
          (Submodule.subset_span ⟨f - ContinuousMap.const X (f x₀), 1, h0, (mul_one _).symm⟩)
      exact (TwoSidedIdeal.mem_mk' ..).mpr (subset_closure hmem0)
    have hq0 : q (centerIncl hθ halt (f - ContinuousMap.const X (f x₀))) = 0 :=
      (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr hdiff
    have hc : centerIncl hθ halt (ContinuousMap.const X (f x₀)) = f x₀ • (1 : B) := by
      have hcom := (centerIncl hθ halt).commutes (f x₀)
      have hconst : algebraMap ℂ C(X, ℂ) (f x₀) = ContinuousMap.const X (f x₀) := rfl
      rw [hconst, Algebra.algebraMap_eq_smul_one] at hcom
      exact hcom
    rw [map_sub, hc, map_sub, map_smul, map_one, sub_eq_zero] at hq0
    exact hq0
  obtain ⟨ψ, hψ_comp⟩ := exists_factor_eval_of_centerIncl hθ halt x₀ q hq_cent
  -- Hence `‖q b‖ = ‖eval x₀ b‖ < r`
  have hqb_le : ‖TwoSidedIdeal.Quotient.mk Ibar b‖ < r := by
    have hle : ‖q b‖ ≤ ‖eval hθ halt x₀ b‖ := by
      have hqb : q b = ψ (eval hθ halt x₀ b) := (DFunLike.congr_fun hψ_comp b).symm
      rw [hqb]
      exact NonUnitalStarAlgHom.norm_apply_le ψ.toNonUnitalStarAlgHom _
    exact lt_of_le_of_lt hle hr
  -- Find `z ∈ I₀` with `‖b + z‖ < r`
  set ε := (r - ‖TwoSidedIdeal.Quotient.mk Ibar b‖) / 2 with hε_def
  have hε : 0 < ε := half_pos (sub_pos.mpr hqb_le)
  obtain ⟨a, ha_mk, ha_norm⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt
    (TwoSidedIdeal.Quotient.mk Ibar b) hε
  have hmem_bar : a - b ∈ closure (I₀ : Set B) := by
    have : TwoSidedIdeal.Quotient.mk Ibar (a - b) = 0 := by rw [map_sub, ha_mk, sub_self]
    exact (TwoSidedIdeal.mem_mk' ..).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp this)
  obtain ⟨z, hz_I0, hz_dist⟩ := Metric.mem_closure_iff.mp hmem_bar (ε / 2) (half_pos hε)
  have hbz_lt : ‖b + z‖ < r - ε / 2 := by
    have htri : ‖b + z‖ ≤ ‖a‖ + ‖z - (a - b)‖ := by
      have : b + z = a + (z - (a - b)) := by abel
      rw [this]; exact norm_add_le _ _
    rw [dist_comm, dist_eq_norm] at hz_dist
    linarith
  -- Every element `w ∈ Submodule.span ℂ S₀` has `‖eval x w‖ → 0` as `x → x₀`
  have hz_span : z ∈ Submodule.span ℂ S₀ := by rwa [hI0_coe] at hz_I0
  have hvan : ∀ w ∈ Submodule.span ℂ S₀,
      ContinuousAt (fun x : X ↦ ‖eval hθ halt x w‖) x₀ ∧ eval hθ halt x₀ w = 0 := by
    intro w hw
    refine Submodule.span_induction (fun u hu ↦ ?_)
      ⟨by simp only [map_zero, norm_zero]; exact continuousAt_const, map_zero _⟩
      (fun u v _ _ hu hv ↦ ?_) (fun c u _ hu ↦ ?_) hw
    · rcases hu with ⟨f, d, hfx, rfl⟩
      refine ⟨?_, by rw [map_mul, eval_centerIncl, hfx, zero_smul, zero_mul]⟩
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro δ hδ
      have hfx0 : ‖eval hθ halt x₀ (centerIncl hθ halt f * d)‖ = 0 := by
        rw [map_mul, eval_centerIncl, hfx, zero_smul, zero_mul, norm_zero]
      have hfcont : Filter.Tendsto f (𝓝 x₀) (𝓝 (f x₀)) := f.continuous.continuousAt
      rw [Metric.tendsto_nhds] at hfcont
      have hd1 : 0 < ‖d‖ + 1 := by positivity
      filter_upwards [hfcont (δ / (‖d‖ + 1)) (div_pos hδ hd1)] with x hx
      rw [Real.dist_eq, hfx0, sub_zero, abs_of_nonneg (norm_nonneg _), map_mul, eval_centerIncl,
        smul_mul_assoc, one_mul, norm_smul]
      rw [dist_eq_norm, hfx, sub_zero] at hx
      have hnd : ‖eval hθ halt x d‖ ≤ ‖d‖ :=
        NonUnitalStarAlgHom.norm_apply_le (eval hθ halt x).toNonUnitalStarAlgHom d
      have h1 : ‖f x‖ * ‖eval hθ halt x d‖ ≤ ‖f x‖ * ‖d‖ :=
        mul_le_mul_of_nonneg_left hnd (norm_nonneg _)
      have h2 : ‖f x‖ * ‖d‖ < δ / (‖d‖ + 1) * (‖d‖ + 1) := by
        have : ‖f x‖ * ‖d‖ ≤ ‖f x‖ * (‖d‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        exact lt_of_le_of_lt this (mul_lt_mul_of_pos_right hx hd1)
      rw [div_mul_cancel₀ _ hd1.ne'] at h2
      exact lt_of_le_of_lt h1 h2
    · refine ⟨?_, by rw [map_add, hu.2, hv.2, add_zero]⟩
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro δ hδ
      have h0u := hu.2; have h0v := hv.2
      have h1 := Metric.tendsto_nhds.mp hu.1 (δ / 2) (half_pos hδ)
      have h2 := Metric.tendsto_nhds.mp hv.1 (δ / 2) (half_pos hδ)
      filter_upwards [h1, h2] with x hx1 hx2
      rw [Real.dist_eq, h0u, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hx1
      rw [Real.dist_eq, h0v, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hx2
      have h0uv : eval hθ halt x₀ (u + v) = 0 := by rw [map_add, h0u, h0v, add_zero]
      rw [Real.dist_eq, h0uv, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _), map_add]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    · refine ⟨?_, by rw [map_smul, hu.2, smul_zero]⟩
      have hfn : (fun x : X ↦ ‖eval hθ halt x (c • u)‖) =
          fun x : X ↦ ‖c‖ * ‖eval hθ halt x u‖ :=
        funext fun x ↦ by rw [map_smul, norm_smul]
      rw [hfn]; exact continuousAt_const.mul hu.1
  have hz_nhds := Metric.tendsto_nhds.mp (hvan z hz_span).1 (ε / 2) (half_pos hε)
  have hz0 : eval hθ halt x₀ z = 0 := (hvan z hz_span).2
  filter_upwards [hz_nhds] with x hx
  rw [Real.dist_eq, hz0, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hx
  have hle : ‖eval hθ halt x b‖ ≤ ‖eval hθ halt x (b + z)‖ + ‖eval hθ halt x z‖ := by
    have : eval hθ halt x b = eval hθ halt x (b + z) - eval hθ halt x z := by
      rw [map_add, add_sub_cancel_right]
    rw [this]; exact norm_sub_le _ _
  have hbz_x : ‖eval hθ halt x (b + z)‖ ≤ ‖b + z‖ :=
    NonUnitalStarAlgHom.norm_apply_le (eval hθ halt x).toNonUnitalStarAlgHom (b + z)
  linarith

/-- Continuity of the phase scalar relating `eval hθ halt x (weyl hθ halt k)` to
`twistedLeftRegular (torusCocycle (θ x)) (Multiplicative.ofAdd k)`. -/
private lemma exists_continuous_weyl_phase (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (k : Fin n → ℤ) :
    ∃ c : C(X, ℂ), ∀ x : X,
      eval hθ halt x (weyl hθ halt k : TwistedTorusBundle hθ halt) =
        c x • (twistedLeftRegular (torusCocycle (θ x)) (Multiplicative.ofAdd k) : _) := by
  let G := Multiplicative (Fin n → ℤ)
  have hcoc_cont : ∀ g h : G, Continuous fun x : X ↦ ((torusCocycle (θ x) g h : Circle) : ℂ) :=
    fun g h ↦ by
      have hfun : (fun x : X ↦ ((torusCocycle (θ x) g h : Circle) : ℂ)) =
          fun x : X ↦ Complex.exp ((Real.pi * skewForm (θ x) (Multiplicative.toAdd g)
            (Multiplicative.toAdd h) : ℝ) * Complex.I) := funext fun x ↦ by
        rw [torusCocycle_apply, Circle.coe_exp]
      rw [hfun]
      refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul ?_)).mul continuous_const)
      change Continuous fun x : X ↦ ∑ i : Fin n, ∑ j : Fin n,
        ((Multiplicative.toAdd g i : ℤ) : ℝ) * ((θ x i j - θ x j i) / 2) *
          ((Multiplicative.toAdd h j : ℤ) : ℝ)
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const.mul ((?_: Continuous fun x : X ↦ θ x i j - θ x j i).div_const 2)).mul
          continuous_const
      exact ((continuous_apply j).comp ((continuous_apply i).comp hθ)).sub
        ((continuous_apply i).comp ((continuous_apply j).comp hθ))
  have hzpow : ∀ (g : G) (m : ℤ), ∃ c : C(X, ℂ), ∀ x : X,
      ((twistedLeftRegular (torusCocycle (θ x)) g ^ m :
          unitary (TwistedGroupCStar G (torusCocycle (θ x)))) :
            TwistedGroupCStar G (torusCocycle (θ x))) =
        c x • (twistedLeftRegular (torusCocycle (θ x)) (g ^ m) :
            TwistedGroupCStar G (torusCocycle (θ x))) := fun g m ↦ by
    induction m using Int.induction_on with
    | zero => exact ⟨1, fun x ↦ by simp⟩
    | succ a ih =>
      rcases ih with ⟨c, hc⟩
      refine ⟨⟨fun x ↦ c x * ((torusCocycle (θ x) (g ^ (a : ℤ)) g : Circle) : ℂ),
          c.continuous.mul (hcoc_cont (g ^ (a : ℤ)) g)⟩, fun x ↦ ?_⟩
      rw [zpow_add, zpow_one, zpow_add, zpow_one, Submonoid.coe_mul, hc x, smul_mul_assoc,
        twistedLeftRegular_mul, smul_smul]; rfl
    | pred a ih =>
      rcases ih with ⟨c, hc⟩
      have hinv : ∀ x : X,
          (((twistedLeftRegular (torusCocycle (θ x)) g)⁻¹ :
              unitary (TwistedGroupCStar G (torusCocycle (θ x)))) :
              TwistedGroupCStar G (torusCocycle (θ x))) =
            (((torusCocycle (θ x) g g⁻¹)⁻¹ : Circle) : ℂ) •
              (twistedLeftRegular (torusCocycle (θ x)) g⁻¹ :
                TwistedGroupCStar G (torusCocycle (θ x))) := fun x ↦ by
        change star (twistedLeftRegular (torusCocycle (θ x)) g :
            TwistedGroupCStar G (torusCocycle (θ x))) = _
        exact star_twistedLeftRegular (torusCocycle (θ x)) g
      have hinv_cont : Continuous fun x : X ↦ (((torusCocycle (θ x) g g⁻¹)⁻¹ : Circle) : ℂ) := by
        have hfn : (fun x : X ↦ (((torusCocycle (θ x) g g⁻¹)⁻¹ : Circle) : ℂ)) =
            fun x : X ↦ (starRingEnd ℂ) ((torusCocycle (θ x) g g⁻¹ : Circle) : ℂ) :=
          funext fun x ↦ Circle.coe_inv_eq_conj _
        rw [hfn]
        exact Complex.continuous_conj.comp (hcoc_cont g g⁻¹)
      refine ⟨⟨fun x ↦ c x * (((torusCocycle (θ x) g g⁻¹)⁻¹ : Circle) : ℂ) *
            ((torusCocycle (θ x) (g ^ (-(a : ℤ))) g⁻¹ : Circle) : ℂ),
          (c.continuous.mul hinv_cont).mul (hcoc_cont (g ^ (-(a : ℤ))) g⁻¹)⟩, fun x ↦ ?_⟩
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, Submonoid.coe_mul,
        hc x, hinv x, smul_mul_smul_comm, twistedLeftRegular_mul, smul_smul]; rfl
  have hlist : ∀ l : List (Fin n), ∃ c : C(X, ℂ), ∀ x : X,
      ((l.map fun j ↦ (twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j) ^ k j :
          unitary (TwistedGroupCStar G (torusCocycle (θ x))))).prod :
            TwistedGroupCStar G (torusCocycle (θ x))) =
        c x • (twistedLeftRegular (torusCocycle (θ x))
          ((l.map fun j ↦ torusLatticeGen j ^ k j).prod) :
            TwistedGroupCStar G (torusCocycle (θ x))) := by
    intro l
    induction l with
    | nil => exact ⟨1, fun x ↦ by simp⟩
    | cons j t ih =>
      rcases hzpow (torusLatticeGen j) (k j) with ⟨c₁, hc₁⟩
      rcases ih with ⟨c₂, hc₂⟩
      let g₁ := torusLatticeGen j ^ k j
      let g₂ := (t.map fun i ↦ torusLatticeGen i ^ k i).prod
      refine ⟨⟨fun x ↦ c₁ x * c₂ x * ((torusCocycle (θ x) g₁ g₂ : Circle) : ℂ),
          (c₁.continuous.mul c₂.continuous).mul (hcoc_cont g₁ g₂)⟩, fun x ↦ ?_⟩
      rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, hc₁ x, hc₂ x, smul_mul_smul_comm,
        twistedLeftRegular_mul, smul_smul, List.map_cons, List.prod_cons]; rfl
  rcases hlist (List.finRange n) with ⟨c, hc⟩
  refine ⟨c, fun x ↦ ?_⟩
  rw [eval_weyl, ← list_prod_torusLatticeGen k]
  simpa only [List.ofFn_eq_map] using hc x

/-- Continuity of $x \mapsto \|\mathrm{ev}_x(P)\xi\|$ for any $C(X)$-trigonometric polynomial $P$
and any finitely supported vector $\xi \in \ell^2(\mathbb{Z}^n)$. -/
private lemma continuous_norm_eval_poly_apply (hθ : Continuous θ)
    (halt : ∀ x, (θ x).IsAlternating)
    {P : TwistedTorusBundle hθ halt}
    (hP : P ∈ Submodule.span ℂ
      {b : TwistedTorusBundle hθ halt |
        ∃ (f : C(X, ℂ)) (k : Fin n → ℤ), b = centerIncl hθ halt f * (weyl hθ halt k : _)})
    (ξ : lp (fun _ : Multiplicative (Fin n → ℤ) ↦ ℂ) 2)
    (hξ_fin : ∃ s : Finset (Multiplicative (Fin n → ℤ)), ∀ y ∉ s, ξ y = 0) :
    Continuous fun x : X ↦ ‖(eval hθ halt x P).1 ξ‖ := by
  classical
  let G := Multiplicative (Fin n → ℤ)
  -- Express `(eval x P).1 ξ` as a finite sum of `g_i(x) • lp.single 2 y_i 1`
  have hrep : ∀ w ∈ Submodule.span ℂ
      {b : TwistedTorusBundle hθ halt |
        ∃ (f : C(X, ℂ)) (k : Fin n → ℤ), b = centerIncl hθ halt f * (weyl hθ halt k : _)},
      ∃ (F : Finset G) (coeff : G → C(X, ℂ)), ∀ x : X,
        (eval hθ halt x w).1 ξ = ∑ y ∈ F, lp.single (E := fun _ : G ↦ ℂ) 2 y (coeff y x) := by
    intro w hw
    refine Submodule.span_induction (fun u hu ↦ ?_)
      ⟨∅, fun _ ↦ 0, fun x ↦ by rw [map_zero, Finset.sum_empty]; exact zero_apply ξ⟩
      (fun u v _ _ hu hv ↦ ?_) (fun c u _ hu ↦ ?_) hw
    · rcases hu with ⟨f, k, rfl⟩
      rcases exists_continuous_weyl_phase hθ halt k with ⟨c, hc⟩
      rcases hξ_fin with ⟨s, hs⟩
      let g : G := Multiplicative.ofAdd k
      refine ⟨s.image (g * ·), fun y ↦
        ⟨fun x ↦ f x * c x * ((torusCocycle (θ x) g (g⁻¹ * y) : Circle) : ℂ) * ξ (g⁻¹ * y), by
          have hcoc : Continuous fun x : X ↦
              ((torusCocycle (θ x) g (g⁻¹ * y) : Circle) : ℂ) := by
            have hfun : (fun x : X ↦ ((torusCocycle (θ x) g (g⁻¹ * y) : Circle) : ℂ)) =
                fun x : X ↦ Complex.exp ((Real.pi * skewForm (θ x) (Multiplicative.toAdd g)
                  (Multiplicative.toAdd (g⁻¹ * y)) : ℝ) * Complex.I) := funext fun x ↦ by
              rw [torusCocycle_apply, Circle.coe_exp]
            rw [hfun]
            refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul ?_)).mul continuous_const)
            change Continuous fun x : X ↦ ∑ i : Fin n, ∑ j : Fin n,
              ((Multiplicative.toAdd g i : ℤ) : ℝ) * ((θ x i j - θ x j i) / 2) *
                ((Multiplicative.toAdd (g⁻¹ * y) j : ℤ) : ℝ)
            refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
              (continuous_const.mul
                ((?_: Continuous fun x : X ↦ θ x i j - θ x j i).div_const 2)).mul continuous_const
            exact ((continuous_apply j).comp ((continuous_apply i).comp hθ)).sub
              ((continuous_apply i).comp ((continuous_apply j).comp hθ))
          exact ((f.continuous.mul c.continuous).mul hcoc).mul continuous_const⟩, fun x ↦ ?_⟩
      ext y
      rw [map_mul, eval_centerIncl, smul_mul_assoc, one_mul, hc x, smul_smul]
      change ((f x * c x) • twistedLeftRegularCLM (torusCocycle (θ x)) g) ξ y =
        (∑ z ∈ s.image (g * ·), lp.single (E := fun _ : G ↦ ℂ) 2 z _) y
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp_rw [lp.single_apply, Pi.single_apply]
      rw [Finset.sum_ite_eq]
      change (f x * c x) * (((torusCocycle (θ x) g (g⁻¹ * y) : Circle) : ℂ) * ξ (g⁻¹ * y)) = _
      split_ifs with hy
      · change (f x * c x) * (((torusCocycle (θ x) g (g⁻¹ * y) : Circle) : ℂ) * ξ (g⁻¹ * y)) =
          f x * c x * ((torusCocycle (θ x) g (g⁻¹ * y) : Circle) : ℂ) * ξ (g⁻¹ * y)
        ring
      · have hnot : g⁻¹ * y ∉ s := fun hmem ↦ hy (Finset.mem_image.mpr ⟨g⁻¹ * y, hmem, by simp⟩)
        rw [hs (g⁻¹ * y) hnot, mul_zero, mul_zero]
    · rcases hu with ⟨F₁, coeff₁, h₁⟩
      rcases hv with ⟨F₂, coeff₂, h₂⟩
      refine ⟨F₁ ∪ F₂, fun y ↦ (if y ∈ F₁ then coeff₁ y else 0) + (if y ∈ F₂ then coeff₂ y else 0),
        fun x ↦ ?_⟩
      rw [map_add]; change (eval hθ halt x u).1 ξ + (eval hθ halt x v).1 ξ = _
      rw [h₁ x, h₂ x]
      ext y
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, lp.single_apply,
        Pi.single_apply]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases hy1 : y ∈ F₁ <;> by_cases hy2 : y ∈ F₂ <;> simp [hy1, hy2]
    · rcases hu with ⟨F, coeff, h⟩
      refine ⟨F, fun y ↦ c • coeff y, fun x ↦ ?_⟩
      rw [map_smul]; change c • (eval hθ halt x u).1 ξ = _
      rw [h x, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← lp.single_smul]; rfl
  rcases hrep P hP with ⟨F, coeff, hcoeff⟩
  have hnorm_sq : ∀ x : X,
      ‖(eval hθ halt x P).1 ξ‖ = Real.sqrt (∑ y ∈ F, ‖coeff y x‖ ^ (2 : ℝ)) := fun x ↦ by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hpow := lp.norm_sum_single (E := fun _ : G ↦ ℂ) h2 (fun y ↦ coeff y x) F
    rw [← hcoeff x] at hpow
    have h2val : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2val] at hpow
    have hsq : ‖(eval hθ halt x P).1 ξ‖ ^ 2 = ∑ y ∈ F, ‖coeff y x‖ ^ (2 : ℝ) := by
      simpa only [Real.rpow_two] using hpow
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm_sq]
  exact Real.continuous_sqrt.comp (continuous_finsetSum F fun y _ ↦
    ((coeff y).continuous.norm).rpow_const fun _ ↦ Or.inr (by norm_num))

/-- Lower semicontinuity of $x \mapsto \|\mathrm{ev}_x(b)\|$. -/
private lemma lowerSemicontinuous_norm_eval (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (b : TwistedTorusBundle hθ halt) (x₀ : X) {r : ℝ} (hr : r < ‖eval hθ halt x₀ b‖) :
    ∀ᶠ x in 𝓝 x₀, r < ‖eval hθ halt x b‖ := by
  classical
  by_cases hr0 : r < 0
  · exact Filter.Eventually.of_forall fun x ↦ lt_of_lt_of_le hr0 (norm_nonneg _)
  push Not at hr0
  let G := Multiplicative (Fin n → ℤ)
  set ε := (‖eval hθ halt x₀ b‖ - r) / 4 with hε_def
  have hε : 0 < ε := by linarith
  -- Approximate `b` within `ε` by a C(X)-trigonometric polynomial `P`
  obtain ⟨P, hP, hPb⟩ := Metric.mem_closure_iff.mp (span_center_weyl_dense hθ halt b) ε hε
  rw [dist_eq_norm] at hPb
  -- `‖eval x₀ P‖ > r + 3ε`
  have hP0_gt : r + 3 * ε < ‖eval hθ halt x₀ P‖ := by
    have h1 : ‖eval hθ halt x₀ b‖ - ‖eval hθ halt x₀ P‖ ≤ ‖eval hθ halt x₀ (b - P)‖ := by
      rw [map_sub]; exact norm_sub_norm_le _ _
    have h2 : ‖eval hθ halt x₀ (b - P)‖ ≤ ‖b - P‖ :=
      NonUnitalStarAlgHom.norm_apply_le (eval hθ halt x₀).toNonUnitalStarAlgHom (b - P)
    linarith
  -- Pick `η ∈ lp 2` with `‖η‖ ≤ 1` and `‖(eval x₀ P).1 η‖ > r + 2ε`
  have hpos_P0 : 0 < ‖eval hθ halt x₀ P‖ := by linarith
  obtain ⟨η, hη_le, hη_gt⟩ :
      ∃ η : lp (fun _ : G ↦ ℂ) 2, ‖η‖ ≤ 1 ∧ r + 2 * ε < ‖(eval hθ halt x₀ P).1 η‖ := by
    by_contra hnone
    push Not at hnone
    have hle : ‖(eval hθ halt x₀ P).1‖ ≤ max (r + 2 * ε) 0 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : lp (fun _ : G ↦ ℂ) 2 := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        have hinv_norm : ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ = ‖v‖⁻¹ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le)]
        have hu : ‖u‖ ≤ 1 := by
          rw [norm_smul, hinv_norm, inv_mul_cancel₀ hvn.ne']
        have h1 : ‖(eval hθ halt x₀ P).1 u‖ ≤ max (r + 2 * ε) 0 :=
          (hnone u hu).trans (le_max_left (r + 2 * ε) 0)
        rw [map_smul, norm_smul, hinv_norm] at h1
        have := mul_le_mul_of_nonneg_left h1 hvn.le
        rwa [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul, mul_comm] at this
    rcases max_cases (r + 2 * ε) 0 with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax] at hle; exact not_lt_of_ge hle (lt_trans (by linarith) hP0_gt)
    · rw [hmax] at hle; exact not_lt_of_ge hle hpos_P0
  -- Approximate `η` by a finitely supported truncation `ξ` with `‖ξ‖ ≤ ‖η‖ ≤ 1`
  have hsum := lp.hasSum_single (E := fun _ : G ↦ ℂ) (p := 2) (by norm_num) η
  have htend : Filter.Tendsto
      (fun s : Finset G ↦
        ‖(eval hθ halt x₀ P).1 (∑ y ∈ s, lp.single (E := fun _ : G ↦ ℂ) 2 y (η y))‖)
      Filter.atTop (𝓝 ‖(eval hθ halt x₀ P).1 η‖) :=
    ((eval hθ halt x₀ P).1.continuous.norm).continuousAt.tendsto.comp hsum
  obtain ⟨s, hs⟩ := ((tendsto_order.mp htend).1 (r + 2 * ε) hη_gt).exists
  let ξ : lp (fun _ : G ↦ ℂ) 2 := ∑ y ∈ s, lp.single (E := fun _ : G ↦ ℂ) 2 y (η y)
  have hξ_norm : ‖ξ‖ ≤ 1 := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hsub := lp.norm_compl_sum_single h2 η s
    have hξp := lp.norm_sum_single h2 (fun y ↦ η y) s
    have hnonneg : 0 ≤ ‖η - ξ‖ ^ (2 : ENNReal).toReal := Real.rpow_nonneg (norm_nonneg _) _
    have hle_p : ‖ξ‖ ^ (2 : ENNReal).toReal ≤ ‖η‖ ^ (2 : ENNReal).toReal := by linarith
    have hle_η : ‖ξ‖ ≤ ‖η‖ := (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2).mp hle_p
    exact hle_η.trans hη_le
  have hξ_fin : ∃ t : Finset G, ∀ y ∉ t, ξ y = 0 := ⟨s, fun y hy ↦ by
    change (∑ z ∈ s, lp.single (E := fun _ : G ↦ ℂ) 2 z (η z)) y = 0
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [lp.single_apply, Pi.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hz) hy⟩
  have hcont := continuous_norm_eval_poly_apply hθ halt hP ξ hξ_fin
  have hnhds : ∀ᶠ x in 𝓝 x₀, r + ε < ‖(eval hθ halt x P).1 ξ‖ :=
    hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hnhds] with x hx
  have hPx_ge : ‖(eval hθ halt x P).1 ξ‖ ≤ ‖eval hθ halt x P‖ := by
    have h1 := ((eval hθ halt x P).1).le_opNorm ξ
    have h2 : ‖(eval hθ halt x P).1‖ * ‖ξ‖ ≤ ‖(eval hθ halt x P).1‖ * 1 :=
      mul_le_mul_of_nonneg_left hξ_norm (norm_nonneg _)
    rw [mul_one] at h2
    exact h1.trans h2
  have hdiff : ‖eval hθ halt x P‖ - ‖eval hθ halt x b‖ ≤ ‖b - P‖ := by
    have h1 : ‖eval hθ halt x P‖ - ‖eval hθ halt x b‖ ≤ ‖eval hθ halt x (P - b)‖ := by
      rw [map_sub]; exact norm_sub_norm_le _ _
    have h2 : ‖eval hθ halt x (P - b)‖ ≤ ‖P - b‖ :=
      NonUnitalStarAlgHom.norm_apply_le (eval hθ halt x).toNonUnitalStarAlgHom (P - b)
    rw [norm_sub_rev] at h2
    exact h1.trans h2
  linarith

/-- **Continuity of fiber norms**: for every element `b` of `TwistedTorusBundle hθ halt`, the map
$x \mapsto \|\mathrm{ev}_x(b)\|$ is continuous on $X$. -/
theorem continuous_norm_eval (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (b : TwistedTorusBundle hθ halt) :
    Continuous fun x : X ↦ ‖eval hθ halt x b‖ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hup :=
    upperSemicontinuous_norm_eval hθ halt b x₀ (r := ‖eval hθ halt x₀ b‖ + ε) (by linarith)
  have hlo :=
    lowerSemicontinuous_norm_eval hθ halt b x₀ (r := ‖eval hθ halt x₀ b‖ - ε) (by linarith)
  filter_upwards [hup, hlo] with x hx_up hx_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end TwistedTorusBundle

/-- Over `unitInterval`, `TwistedTorusBundle hθ halt` with fiber evaluations
`TwistedTorusBundle.eval hθ halt` satisfies `IsNoncommutativeTorusBundle`. -/
theorem twistedTorusBundle_isNoncommutativeTorusBundle {n : ℕ}
    {θ : unitInterval → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ t, (θ t).IsAlternating) :
    IsNoncommutativeTorusBundle θ (TwistedTorusBundle hθ halt)
      (fun t ↦ TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ t)))
      (TwistedTorusBundle.eval hθ halt) := by
  refine ⟨hθ, halt, fun t ↦ (twistedGroupCStar_torus_isNoncommutativeTorus (halt t)).1,
    fun t ↦ TwistedTorusBundle.eval_surjective hθ halt t,
    fun b ↦ TwistedTorusBundle.continuous_norm_eval hθ halt b,
    fun b hb ↦ TwistedTorusBundle.eq_zero_of_eval_eq_zero hθ halt hb,
    TwistedTorusBundle.centerIncl hθ halt, TwistedTorusBundle.gen hθ halt,
    TwistedTorusBundle.centerIncl_comm hθ halt,
    fun t f ↦ TwistedTorusBundle.eval_centerIncl hθ halt t f,
    fun j k ↦ by
      have hp : twistedBundlePhase hθ j k = torusBundlePhase hθ j k := rfl
      rw [← hp]; exact TwistedTorusBundle.gen_twist hθ halt j k,
    fun D _ ι' V hcent hrel ↦ TwistedTorusBundle.existsUnique_lift hθ halt ι' V hcent hrel,
    fun t D _ v hv ↦ by
      obtain ⟨φ, hφ, hu⟩ := twistedGroupCStar_torus_existsUnique_lift (halt t) v hv
      refine ⟨φ, fun j ↦ ?_, fun ψ hψ ↦ hu ψ fun j ↦ ?_⟩
      · rw [TwistedTorusBundle.eval_gen]; exact hφ j
      · simpa only [TwistedTorusBundle.eval_gen] using hψ j⟩

end TwistedTorusBundleContinuity

end CStarAlgebra

