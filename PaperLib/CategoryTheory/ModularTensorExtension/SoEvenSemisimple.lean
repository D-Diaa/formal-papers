/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenLaurent

/-!
# Submodules, Quotients, Complete Reducibility at Small $t$, and Multiplicity-Free Pieri Bounds

Develops the submodule/quotient theory of `SoEvenMod r hr t ht`, cyclic highest-weight submodules,
simplicity and Schur's lemma, quantum $\mathfrak{sl}_2$ chains proving highest-weight dominance at
small $t > 0$, strict monotonicity of twist exponents on dominant weights, and complete
reducibility of every finite-dimensional `SoEvenMod` at small $t > 0$.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory

namespace SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

/-! ### Submodules, Submodule Objects, and Quotient Objects -/

/-- A $U_q(\mathfrak{so}_{2r})$-submodule of `X : SoEvenMod r hr t ht`. -/
structure SoEvenSubmod (X : SoEvenMod r hr t ht) where
  /-- Underlying `ℂ`-linear subspace of `X.carrier`. -/
  toSubmodule : Submodule ℂ X.carrier
  /-- Closure under every weight-space projection `X.wtProj w`. -/
  wtProj_mem :
    ∀ (w : SoEvenWt r) {x : X.carrier}, x ∈ toSubmodule → X.wtProj w x ∈ toSubmodule
  /-- Closure under every raising generator `X.opE i`. -/
  opE_mem : ∀ (i : Fin r) {x : X.carrier}, x ∈ toSubmodule → X.opE i x ∈ toSubmodule
  /-- Closure under every lowering generator `X.opF i`. -/
  opF_mem : ∀ (i : Fin r) {x : X.carrier}, x ∈ toSubmodule → X.opF i x ∈ toSubmodule

namespace SoEvenSubmod

lemma ext {X : SoEvenMod r hr t ht} {U V : SoEvenSubmod X}
    (h : U.toSubmodule = V.toSubmodule) : U = V := by
  cases U; cases V; cases h; rfl

/-- The zero submodule `⊥` of `X`. -/
def bot (X : SoEvenMod r hr t ht) : SoEvenSubmod X where
  toSubmodule := ⊥
  wtProj_mem _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  opE_mem _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  opF_mem _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The full submodule `⊤` of `X`. -/
def top (X : SoEvenMod r hr t ht) : SoEvenSubmod X where
  toSubmodule := ⊤
  wtProj_mem _ _ _ := Submodule.mem_top
  opE_mem _ _ _ := Submodule.mem_top
  opF_mem _ _ _ := Submodule.mem_top

/-- Intersection of two submodules. -/
def inf {X : SoEvenMod r hr t ht} (U V : SoEvenSubmod X) : SoEvenSubmod X where
  toSubmodule := U.toSubmodule ⊓ V.toSubmodule
  wtProj_mem w _ hx := ⟨U.wtProj_mem w hx.1, V.wtProj_mem w hx.2⟩
  opE_mem i _ hx := ⟨U.opE_mem i hx.1, V.opE_mem i hx.2⟩
  opF_mem i _ hx := ⟨U.opF_mem i hx.1, V.opF_mem i hx.2⟩

/-- Sum of two submodules. -/
def sup {X : SoEvenMod r hr t ht} (U V : SoEvenSubmod X) : SoEvenSubmod X where
  toSubmodule := U.toSubmodule ⊔ V.toSubmodule
  wtProj_mem w _ hx := by
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (U.wtProj_mem w hu) (V.wtProj_mem w hv)
  opE_mem i _ hx := by
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (U.opE_mem i hu) (V.opE_mem i hv)
  opF_mem i _ hx := by
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (U.opF_mem i hu) (V.opF_mem i hv)

lemma wtDiag_mem {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) (f : SoEvenWt r → ℂ)
    {x : X.carrier} (hx : x ∈ U.toSubmodule) : X.wtDiag f x ∈ U.toSubmodule := by
  rw [wtDiag_def, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun w _ ↦ U.toSubmodule.smul_mem (f w) (U.wtProj_mem w hx)

lemma opK_mem {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) (i : Fin r)
    {x : X.carrier} (hx : x ∈ U.toSubmodule) : X.opK i x ∈ U.toSubmodule :=
  U.wtDiag_mem _ hx

lemma opKInv_mem {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) (i : Fin r)
    {x : X.carrier} (hx : x ∈ U.toSubmodule) : X.opKInv i x ∈ U.toSubmodule :=
  U.wtDiag_mem _ hx

lemma wordOp_opE_mem {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) (xs : List (Fin r))
    {x : X.carrier} (hx : x ∈ U.toSubmodule) : wordOp X.opE xs x ∈ U.toSubmodule := by
  induction xs with
  | nil => simpa using hx
  | cons i xs ih => exact U.opE_mem i ih

lemma wordOp_opF_mem {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) (xs : List (Fin r))
    {x : X.carrier} (hx : x ∈ U.toSubmodule) : wordOp X.opF xs x ∈ U.toSubmodule := by
  induction xs with
  | nil => simpa using hx
  | cons i xs ih => exact U.opF_mem i ih

/-- Kernel submodule of a `SoEvenMod` morphism. -/
def kerSubmod {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) : SoEvenSubmod X where
  toSubmodule := LinearMap.ker f.toLinearMap
  wtProj_mem w x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_wtProj w)
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]
  opE_mem i x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opE i)
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]
  opF_mem i x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opF i)
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]

/-- Image submodule of a `SoEvenMod` morphism. -/
def rangeSubmod {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) : SoEvenSubmod Y where
  toSubmodule := LinearMap.range f.toLinearMap
  wtProj_mem w _ := by
    rintro ⟨x, rfl⟩
    refine ⟨X.wtProj w x, ?_⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_wtProj w)
  opE_mem i _ := by
    rintro ⟨x, rfl⟩
    refine ⟨X.opE i x, ?_⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opE i)
  opF_mem i _ := by
    rintro ⟨x, rfl⟩
    refine ⟨X.opF i x, ?_⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opF i)

/-- Preimage of a submodule along a `SoEvenMod` morphism. -/
def comapSubmod {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) (V : SoEvenSubmod Y) :
    SoEvenSubmod X where
  toSubmodule := V.toSubmodule.comap f.toLinearMap
  wtProj_mem w x hx := by
    change f.toLinearMap (X.wtProj w x) ∈ V.toSubmodule
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_wtProj w)
    simp only [LinearMap.comp_apply] at h
    rw [h]
    exact V.wtProj_mem w hx
  opE_mem i x hx := by
    change f.toLinearMap (X.opE i x) ∈ V.toSubmodule
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opE i)
    simp only [LinearMap.comp_apply] at h
    rw [h]
    exact V.opE_mem i hx
  opF_mem i x hx := by
    change f.toLinearMap (X.opF i x) ∈ V.toSubmodule
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opF i)
    simp only [LinearMap.comp_apply] at h
    rw [h]
    exact V.opF_mem i hx

/-- Direct image of a submodule along a `SoEvenMod` morphism. -/
def mapSubmod {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) (U : SoEvenSubmod X) :
    SoEvenSubmod Y where
  toSubmodule := U.toSubmodule.map f.toLinearMap
  wtProj_mem w _ := by
    rintro ⟨x, hx, rfl⟩
    refine ⟨X.wtProj w x, U.wtProj_mem w hx, ?_⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_wtProj w)
  opE_mem i _ := by
    rintro ⟨x, hx, rfl⟩
    refine ⟨X.opE i x, U.opE_mem i hx, ?_⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opE i)
  opF_mem i _ := by
    rintro ⟨x, hx, rfl⟩
    refine ⟨X.opF i x, U.opF_mem i hx, ?_⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ g x) (f.map_opF i)

/-- Restrict a `SoEvenSubmod X` to an object of `SoEvenMod r hr t ht` with the same `wtSupp`. -/
def toSubMod {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) : SoEvenMod r hr t ht where
  carrier := U.toSubmodule
  wtSupp := X.wtSupp
  wtProj w := (X.wtProj w).restrict (fun _ hx ↦ U.wtProj_mem w hx)
  wtProj_idem w := by
    ext ⟨x, hx⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.wtProj_idem w)
  wtProj_orth w₁ w₂ hne := by
    ext ⟨x, hx⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.wtProj_orth w₁ w₂ hne)
  wtProj_eq_zero_of_notMem w hw := by
    ext ⟨x, hx⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x)
      (X.wtProj_eq_zero_of_notMem w hw)
  sum_wtProj := by
    ext ⟨x, hx⟩
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) X.sum_wtProj
    simpa [LinearMap.sum_apply, Submodule.coe_sum] using h
  opE i := (X.opE i).restrict (fun _ hx ↦ U.opE_mem i hx)
  opF i := (X.opF i).restrict (fun _ hx ↦ U.opF_mem i hx)
  opE_wtProj i w := by
    ext ⟨x, hx⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.opE_wtProj i w)
  opF_wtProj i w := by
    ext ⟨x, hx⟩
    exact congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.opF_wtProj i w)
  comm_EF i j := by
    ext ⟨x, hx⟩
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.comm_EF i j)
    split_ifs at h ⊢
    · simpa [LinearMap.sum_apply, Submodule.coe_sum] using h
    · simpa using h
  radE_zero ν f hf := by
    have hword : ∀ (xs : List (Fin r)) (y : U.toSubmodule),
        (wordOp (fun i ↦ (X.opE i).restrict (fun _ hx ↦ U.opE_mem i hx)) xs y : X.carrier) =
          wordOp X.opE xs y.1 := by
      intro xs; induction xs with
      | nil => intro y; rfl
      | cons i xs ih => intro y; exact congrArg (X.opE i) (ih y)
    ext ⟨x, hx⟩
    have h0 := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.radE_zero ν f hf)
    simp only [wordEval_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      at h0 ⊢
    simpa [Submodule.coe_sum, hword] using h0
  radF_zero ν f hf := by
    have hword : ∀ (xs : List (Fin r)) (y : U.toSubmodule),
        (wordOp (fun i ↦ (X.opF i).restrict (fun _ hx ↦ U.opF_mem i hx)) xs y : X.carrier) =
          wordOp X.opF xs y.1 := by
      intro xs; induction xs with
      | nil => intro y; rfl
      | cons i xs ih => intro y; exact congrArg (X.opF i) (ih y)
    ext ⟨x, hx⟩
    have h0 := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (X.radF_zero ν f hf)
    simp only [wordEval_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      at h0 ⊢
    simpa [Submodule.coe_sum, hword] using h0

/-- Canonical inclusion morphism `U.toSubMod ⟶ X`. -/
def subtypeHom {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) : U.toSubMod ⟶ X where
  toLinearMap := U.toSubmodule.subtype
  map_wtProj _ := rfl
  map_opE _ := rfl
  map_opF _ := rfl

@[simp] lemma subtypeHom_apply {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X)
    (x : U.toSubMod.carrier) : U.subtypeHom.toLinearMap x = x.1 := rfl

@[simp] lemma toSubMod_wtSupp {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) :
    U.toSubMod.wtSupp = X.wtSupp := rfl

/-- Quotient object `X ⧸ U` in `SoEvenMod r hr t ht` with the same `wtSupp`. -/
def toQuotMod {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) : SoEvenMod r hr t ht where
  carrier := X.carrier ⧸ U.toSubmodule
  wtSupp := X.wtSupp
  wtProj w := Submodule.mapQ U.toSubmodule U.toSubmodule (X.wtProj w)
    (fun _ hx ↦ U.wtProj_mem w hx)
  wtProj_idem w := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    change Submodule.Quotient.mk ((X.wtProj w ∘ₗ X.wtProj w) x) =
      Submodule.Quotient.mk (X.wtProj w x)
    rw [X.wtProj_idem w]
  wtProj_orth w₁ w₂ hne := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    change Submodule.Quotient.mk ((X.wtProj w₁ ∘ₗ X.wtProj w₂) x) = 0
    rw [X.wtProj_orth w₁ w₂ hne, LinearMap.zero_apply]; rfl
  wtProj_eq_zero_of_notMem w hw := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    change Submodule.Quotient.mk (X.wtProj w x) = 0
    rw [X.wtProj_eq_zero_of_notMem w hw, LinearMap.zero_apply]; rfl
  sum_wtProj := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.id_apply]
    have hsum : (∑ w ∈ X.wtSupp,
          Submodule.mapQ U.toSubmodule U.toSubmodule (X.wtProj w) (fun _ hx ↦ U.wtProj_mem w hx)
            (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk (∑ w ∈ X.wtSupp, X.wtProj w x) := by
      conv_rhs => rw [← U.toSubmodule.mkQ_apply, map_sum]
      rfl
    rw [hsum, ← LinearMap.sum_apply, X.sum_wtProj, LinearMap.id_apply]
  opE i := Submodule.mapQ U.toSubmodule U.toSubmodule (X.opE i) (fun _ hx ↦ U.opE_mem i hx)
  opF i := Submodule.mapQ U.toSubmodule U.toSubmodule (X.opF i) (fun _ hx ↦ U.opF_mem i hx)
  opE_wtProj i w := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    change Submodule.Quotient.mk ((X.wtProj (w + soEvenSimpleRoot r i) ∘ₗ X.opE i) x) =
      Submodule.Quotient.mk ((X.opE i ∘ₗ X.wtProj w) x)
    rw [X.opE_wtProj i w]
  opF_wtProj i w := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    change Submodule.Quotient.mk ((X.wtProj (w - soEvenSimpleRoot r i) ∘ₗ X.opF i) x) =
      Submodule.Quotient.mk ((X.opF i ∘ₗ X.wtProj w) x)
    rw [X.opF_wtProj i w]
  comm_EF i j := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ U.toSubmodule.mkQ (g x))
      (X.comm_EF i j)
    split_ifs at h ⊢
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, map_sub, map_smul, map_sum] at h ⊢
      exact h
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        map_sub, map_zero] at h ⊢
      exact h
  radE_zero ν f hf := by
    have hword : ∀ (xs : List (Fin r)) (x : X.carrier),
        wordOp (fun i ↦ Submodule.mapQ U.toSubmodule U.toSubmodule (X.opE i)
            (fun _ hx ↦ U.opE_mem i hx)) xs (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (wordOp X.opE xs x) := by
      intro xs; induction xs with
      | nil => intro x; rfl
      | cons i xs ih => intro x; rw [wordOp_cons, LinearMap.comp_apply, ih]; rfl
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    have h0 := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ U.toSubmodule.mkQ (g x))
      (X.radE_zero ν f hf)
    simp only [wordEval_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      map_sum, map_smul, map_zero, Submodule.mkQ_apply] at h0 ⊢
    simpa only [hword] using h0
  radF_zero ν f hf := by
    have hword : ∀ (xs : List (Fin r)) (x : X.carrier),
        wordOp (fun i ↦ Submodule.mapQ U.toSubmodule U.toSubmodule (X.opF i)
            (fun _ hx ↦ U.opF_mem i hx)) xs (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (wordOp X.opF xs x) := by
      intro xs; induction xs with
      | nil => intro x; rfl
      | cons i xs ih => intro x; rw [wordOp_cons, LinearMap.comp_apply, ih]; rfl
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on U.toSubmodule q fun x ↦ ?_
    have h0 := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ U.toSubmodule.mkQ (g x))
      (X.radF_zero ν f hf)
    simp only [wordEval_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      map_sum, map_smul, map_zero, Submodule.mkQ_apply] at h0 ⊢
    simpa only [hword] using h0

/-- Canonical quotient projection morphism `X ⟶ U.toQuotMod`. -/
def mkQHom {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) : X ⟶ U.toQuotMod where
  toLinearMap := U.toSubmodule.mkQ
  map_wtProj _ := rfl
  map_opE _ := rfl
  map_opF _ := rfl

@[simp] lemma mkQHom_apply {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) (x : X.carrier) :
    U.mkQHom.toLinearMap x = U.toSubmodule.mkQ x := rfl

@[simp] lemma toQuotMod_wtSupp {X : SoEvenMod r hr t ht} (U : SoEvenSubmod X) :
    U.toQuotMod.wtSupp = X.wtSupp := rfl

end SoEvenSubmod

/-! ### Cyclic Highest-Weight Submodules -/

lemma opK_sub_opKInv_apply_wtProj (X : SoEvenMod r hr t ht) (i : Fin r)
    {w : SoEvenWt r} {x : X.carrier} (hx : X.wtProj w x = x) :
    (X.opK i - X.opKInv i) x =
      (qParam t ^ soEvenCartanPair r w i - qParam t ^ (-soEvenCartanPair r w i)) • x := by
  rw [LinearMap.sub_apply, opK_def, opKInv_def, wtDiag_apply_of_wtProj X _ hx,
    wtDiag_apply_of_wtProj X _ hx, ← sub_smul]

/-- Cyclic $U_q(\mathfrak{so}_{2r})$-submodule generated by a highest-weight vector `x` of
weight `w`, spanned by all lowering words `wordOp X.opF xs x`. -/
def genSub (X : SoEvenMod r hr t ht) {w : SoEvenWt r} {x : X.carrier}
    (hx : X.wtProj w x = x) (hE : ∀ i : Fin r, X.opE i x = 0) : SoEvenSubmod X where
  toSubmodule := Submodule.span ℂ (Set.range fun xs : List (Fin r) ↦ wordOp X.opF xs x)
  wtProj_mem u y hy := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
    rintro _ ⟨xs, rfl⟩
    have hwt : X.wtProj (w - degWt r (wordDeg xs)) (wordOp X.opF xs x) = wordOp X.opF xs x := by
      have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x)
        (wordOp_opF_wtProj X xs w)
      simpa only [LinearMap.comp_apply, hx] using h
    by_cases hu : u = w - degWt r (wordDeg xs)
    · subst hu
      rw [hwt]
      exact Submodule.subset_span ⟨xs, rfl⟩
    · have h0 : X.wtProj u (wordOp X.opF xs x) = 0 := by
        calc X.wtProj u (wordOp X.opF xs x)
            = (X.wtProj u ∘ₗ X.wtProj (w - degWt r (wordDeg xs))) (wordOp X.opF xs x) := by
                rw [LinearMap.comp_apply, hwt]
          _ = 0 := by rw [X.wtProj_orth u _ hu, LinearMap.zero_apply]
      rw [h0]
      exact Submodule.zero_mem _
  opF_mem i y hy := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
    rintro _ ⟨xs, rfl⟩
    exact Submodule.subset_span ⟨i :: xs, rfl⟩
  opE_mem i y hy := by
    have hopF : ∀ j z,
        z ∈ Submodule.span ℂ (Set.range fun xs : List (Fin r) ↦ wordOp X.opF xs x) →
        X.opF j z ∈ Submodule.span ℂ
          (Set.range fun xs : List (Fin r) ↦ wordOp X.opF xs x) := by
      intro j z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hz
      rintro _ ⟨xs, rfl⟩
      exact Submodule.subset_span ⟨j :: xs, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
    rintro _ ⟨xs, rfl⟩
    induction xs with
    | nil =>
      simp only [wordOp_nil, LinearMap.id_apply, hE i]
      exact Submodule.zero_mem _
    | cons j ys ih =>
      have hcomm := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g (wordOp X.opF ys x))
        (comm_EF_eq X i j)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
      have heq : X.opE i (wordOp X.opF (j :: ys) x) =
          X.opF j (X.opE i (wordOp X.opF ys x)) +
            (if i = j then (qDiff t)⁻¹ • (X.opK i - X.opKInv i) (wordOp X.opF ys x)
              else 0) := by
        rw [wordOp_cons, LinearMap.comp_apply]
        have := (eq_add_of_sub_eq hcomm).trans (add_comm _ _)
        split_ifs at this ⊢
        · simpa only [LinearMap.smul_apply] using this
        · simpa only [LinearMap.zero_apply] using this
      rw [heq]
      refine Submodule.add_mem _ (hopF j _ ih) ?_
      split_ifs with hij
      · have hwt : X.wtProj (w - degWt r (wordDeg ys)) (wordOp X.opF ys x) =
            wordOp X.opF ys x := by
          have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x)
            (wordOp_opF_wtProj X ys w)
          simpa only [LinearMap.comp_apply, hx] using h
        rw [opK_sub_opKInv_apply_wtProj X i hwt, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ys, rfl⟩)
      · exact Submodule.zero_mem _

lemma self_mem_genSub {X : SoEvenMod r hr t ht} {w : SoEvenWt r} {x : X.carrier}
    (hx : X.wtProj w x = x) (hE : ∀ i : Fin r, X.opE i x = 0) :
    x ∈ (genSub X hx hE).toSubmodule :=
  Submodule.subset_span ⟨[], rfl⟩

lemma genSub_wt_le {X : SoEvenMod r hr t ht} {w u : SoEvenWt r} {x y : X.carrier}
    (hx : X.wtProj w x = x) (hE : ∀ i : Fin r, X.opE i x = 0)
    (hy : y ∈ (genSub X hx hE).toSubmodule) (hyu : X.wtProj u y = y) (hy0 : y ≠ 0) :
    ∃ ν : Fin r → ℕ, u = w - degWt r ν := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ z ∈ (genSub X hx hE).toSubmodule, X.wtProj u z = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
    rintro _ ⟨xs, rfl⟩
    have hwt : X.wtProj (w - degWt r (wordDeg xs)) (wordOp X.opF xs x) = wordOp X.opF xs x := by
      have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x)
        (wordOp_opF_wtProj X xs w)
      simpa only [LinearMap.comp_apply, hx] using h
    calc X.wtProj u (wordOp X.opF xs x)
        = (X.wtProj u ∘ₗ X.wtProj (w - degWt r (wordDeg xs))) (wordOp X.opF xs x) := by
            rw [LinearMap.comp_apply, hwt]
      _ = 0 := by rw [X.wtProj_orth u _ (hnone (wordDeg xs)), LinearMap.zero_apply]
  exact hy0 (by rw [← hyu, hzero y hy])

lemma genSub_top_wt_span {X : SoEvenMod r hr t ht} {w : SoEvenWt r} {x y : X.carrier}
    (hx : X.wtProj w x = x) (hE : ∀ i : Fin r, X.opE i x = 0)
    (hy : y ∈ (genSub X hx hE).toSubmodule) (hyw : X.wtProj w y = y) :
    ∃ c : ℂ, y = c • x := by
  have hmem : ∀ z ∈ (genSub X hx hE).toSubmodule,
      X.wtProj w z ∈ Submodule.span ℂ ({x} : Set _) := by
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hz
    rintro _ ⟨xs, rfl⟩
    cases xs with
    | nil =>
      simp only [wordOp_nil, LinearMap.id_apply, hx]
      exact Submodule.subset_span (Set.mem_singleton x)
    | cons i ys =>
      have hwt : X.wtProj (w - degWt r (wordDeg (i :: ys))) (wordOp X.opF (i :: ys) x) =
          wordOp X.opF (i :: ys) x := by
        have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x)
          (wordOp_opF_wtProj X (i :: ys) w)
        simpa only [LinearMap.comp_apply, hx] using h
      have hne : w ≠ w - degWt r (wordDeg (i :: ys)) := by
        intro heq
        have hval := congrArg (fun u : SoEvenWt r ↦ soEvenInner4 u.1 (soEvenFourRho r).1) heq
        have hlen : (∑ j : Fin r, (wordDeg (i :: ys) j : ℤ)) = ((i :: ys).length : ℤ) := by
          rw [length_eq_sum_wordDeg]; simp
        rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left, soEvenInner4_neg_left,
          soEvenInner4_degWt_fourRho hr, hlen] at hval
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hval
        omega
      have h0 : X.wtProj w (wordOp X.opF (i :: ys) x) = 0 := by
        calc X.wtProj w (wordOp X.opF (i :: ys) x)
            = (X.wtProj w ∘ₗ X.wtProj (w - degWt r (wordDeg (i :: ys))))
                (wordOp X.opF (i :: ys) x) := by
                rw [LinearMap.comp_apply, hwt]
          _ = 0 := by rw [X.wtProj_orth w _ hne, LinearMap.zero_apply]
      rw [h0]
      exact Submodule.zero_mem _
  have hy_span : y ∈ Submodule.span ℂ ({x} : Set _) := by
    rw [← hyw]; exact hmem y hy
  rcases Submodule.mem_span_singleton.mp hy_span with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-! ### Simplicity, Unique Highest Weight, and Schur's Lemma -/

/-- A `SoEvenMod` is simple if it is nontrivial and has no proper nonzero submodules. -/
def IsSimpleSoEvenMod (X : SoEvenMod r hr t ht) : Prop :=
  Nontrivial X.carrier ∧
    ∀ U : SoEvenSubmod X, U.toSubmodule = ⊥ ∨ U.toSubmodule = ⊤

namespace IsSimpleSoEvenMod

lemma of_iso {X Y : SoEvenMod r hr t ht} (e : X ≅ Y) (hX : IsSimpleSoEvenMod X) :
    IsSimpleSoEvenMod Y := by
  refine ⟨?_, fun V ↦ ?_⟩
  · rcases hX.1 with ⟨x₁, x₂, hne⟩
    refine ⟨e.hom.toLinearMap x₁, e.hom.toLinearMap x₂, fun h ↦ hne ?_⟩
    have hinv := congrArg e.inv.toLinearMap h
    have h1 := congrArg (fun g : X ⟶ X ↦ g.toLinearMap x₁) e.hom_inv_id
    have h2 := congrArg (fun g : X ⟶ X ↦ g.toLinearMap x₂) e.hom_inv_id
    simp only [comp_toLinearMap, id_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply]
      at h1 h2
    rw [← h1, ← h2, hinv]
  · rcases hX.2 (SoEvenSubmod.comapSubmod e.hom V) with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro y hy
      have hmem : e.inv.toLinearMap y ∈ (SoEvenSubmod.comapSubmod e.hom V).toSubmodule := by
        change e.hom.toLinearMap (e.inv.toLinearMap y) ∈ V.toSubmodule
        have h := congrArg (fun g : Y ⟶ Y ↦ g.toLinearMap y) e.inv_hom_id
        simp only [comp_toLinearMap, id_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [h]; exact hy
      rw [hbot, Submodule.mem_bot] at hmem
      have h := congrArg (fun g : Y ⟶ Y ↦ g.toLinearMap y) e.inv_hom_id
      simp only [comp_toLinearMap, id_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [← h, hmem, map_zero]
    · right
      rw [Submodule.eq_top_iff']
      intro y
      have hmem : e.inv.toLinearMap y ∈ (SoEvenSubmod.comapSubmod e.hom V).toSubmodule := by
        rw [htop]; trivial
      change e.hom.toLinearMap (e.inv.toLinearMap y) ∈ V.toSubmodule at hmem
      have h := congrArg (fun g : Y ⟶ Y ↦ g.toLinearMap y) e.inv_hom_id
      simp only [comp_toLinearMap, id_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply] at h
      rwa [h] at hmem

lemma hom_eq_zero_or_bijective {X Y : SoEvenMod r hr t ht}
    (hX : IsSimpleSoEvenMod X) (hY : IsSimpleSoEvenMod Y) (f : X ⟶ Y) :
    f = 0 ∨ Function.Bijective f.toLinearMap := by
  rcases hX.2 (SoEvenSubmod.kerSubmod f) with hker | hker
  · right
    have hinj : Function.Injective f.toLinearMap := LinearMap.ker_eq_bot.mp hker
    have hrange_ne : (SoEvenSubmod.rangeSubmod f).toSubmodule ≠ ⊥ := by
      intro hbot
      rcases hX.1 with ⟨x₁, x₂, hne⟩
      apply hne
      have hf1 : f.toLinearMap x₁ = 0 :=
        (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self f.toLinearMap x₁)
      have hf2 : f.toLinearMap x₂ = 0 :=
        (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self f.toLinearMap x₂)
      exact hinj (hf1.trans hf2.symm)
    have htop := (hY.2 (SoEvenSubmod.rangeSubmod f)).resolve_left hrange_ne
    exact ⟨hinj, LinearMap.range_eq_top.mp htop⟩
  · left
    apply SoEvenModHom.ext; apply LinearMap.ext; intro x
    have hmem : x ∈ LinearMap.ker f.toLinearMap := by
      rw [show LinearMap.ker f.toLinearMap = ⊤ from hker]; trivial
    exact LinearMap.mem_ker.mp hmem

/-- Every simple `SoEvenMod` has a unique highest weight `w` with a 1-dimensional `w`-weight
space, and all its weights lie below `w` in the root poset. -/
theorem exists_unique_hw {X : SoEvenMod r hr t ht} (hX : IsSimpleSoEvenMod X) :
    ∃ (w : SoEvenWt r) (x₀ : X.carrier),
      w ∈ X.wtSupp ∧ x₀ ≠ 0 ∧ X.wtProj w x₀ = x₀ ∧
      (∀ i : Fin r, X.opE i x₀ = 0) ∧
      (∀ y : X.carrier, X.wtProj w y = y → ∃ c : ℂ, y = c • x₀) ∧
      (∀ u : SoEvenWt r, ∀ y : X.carrier, X.wtProj u y = y → y ≠ 0 →
        ∃ ν : Fin r → ℕ, u = w - degWt r ν) ∧
      (∀ u : SoEvenWt r, u ≠ w → ∀ y : X.carrier, X.wtProj u y = y →
        (∀ i : Fin r, X.opE i y = 0) → y = 0) := by
  have htop_ne : (⊤ : Submodule ℂ X.carrier) ≠ ⊥ := by
    rcases hX.1 with ⟨x₁, x₂, hne⟩
    intro hbot
    apply hne
    have h1 : x₁ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_top)
    have h2 : x₂ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_top)
    exact h1.trans h2.symm
  obtain ⟨w, hwSupp, x₀, _, hx₀0, hx₀wt, hx₀E⟩ :=
    exists_hw_of_submodule_ne_bot X ⊤ (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) htop_ne
  have hgen_top : (genSub X hx₀wt hx₀E).toSubmodule = ⊤ := by
    refine (hX.2 (genSub X hx₀wt hx₀E)).resolve_left fun hbot ↦ hx₀0 ?_
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ self_mem_genSub hx₀wt hx₀E)
  refine ⟨w, x₀, hwSupp, hx₀0, hx₀wt, hx₀E, ?_, ?_, ?_⟩
  · intro y hyw
    exact genSub_top_wt_span hx₀wt hx₀E (hgen_top.symm ▸ Submodule.mem_top) hyw
  · intro u y hyu hy0
    exact genSub_wt_le hx₀wt hx₀E (hgen_top.symm ▸ Submodule.mem_top) hyu hy0
  · intro u huw y hyu hyE
    by_contra hy0
    have hgenY_top : (genSub X hyu hyE).toSubmodule = ⊤ := by
      refine (hX.2 (genSub X hyu hyE)).resolve_left fun hbot ↦ hy0 ?_
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ self_mem_genSub hyu hyE)
    obtain ⟨ν₁, hν₁⟩ :=
      genSub_wt_le hx₀wt hx₀E (hgen_top.symm ▸ Submodule.mem_top) hyu hy0
    obtain ⟨ν₂, hν₂⟩ :=
      genSub_wt_le hyu hyE (hgenY_top.symm ▸ Submodule.mem_top) hx₀wt hx₀0
    have h1 := congrArg (fun z : SoEvenWt r ↦ soEvenInner4 z.1 (soEvenFourRho r).1) hν₁
    have h2 := congrArg (fun z : SoEvenWt r ↦ soEvenInner4 z.1 (soEvenFourRho r).1) hν₂
    rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left, soEvenInner4_neg_left,
      soEvenInner4_degWt_fourRho hr] at h1 h2
    have hsum0 : ∑ i : Fin r, (ν₁ i : ℤ) = 0 := by
      have hge1 : (0 : ℤ) ≤ ∑ i : Fin r, (ν₁ i : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
      have hge2 : (0 : ℤ) ≤ ∑ i : Fin r, (ν₂ i : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
      omega
    have hν₁0 : ν₁ = 0 := by
      funext i
      have hge : (0 : ℤ) ≤ (ν₁ i : ℤ) := Int.natCast_nonneg _
      have hle : (ν₁ i : ℤ) ≤ ∑ j : Fin r, (ν₁ j : ℤ) :=
        Finset.single_le_sum (fun j _ ↦ Int.natCast_nonneg (ν₁ j)) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    rw [hν₁0, degWt_zero, sub_zero] at hν₁
    exact huw hν₁

/-- Schur's lemma: every endomorphism of a simple `SoEvenMod` is a scalar multiple of the
identity. -/
theorem end_eq_smul {X : SoEvenMod r hr t ht} (hX : IsSimpleSoEvenMod X) (f : X ⟶ X) :
    ∃ c : ℂ, f = c • 𝟙 X := by
  obtain ⟨w, x₀, _, _, hx₀wt, _, hspan, _, huniq⟩ := hX.exists_unique_hw
  exact end_eq_smul_of_unique_hw hx₀wt hspan (fun u _ hu y hyu hyE ↦ huniq u hu y hyu hyE) f

/-- On a simple `SoEvenMod` with highest weight `w`, the balanced twist acts by `twistVal r w t`. -/
theorem twist_eq_smul {X : SoEvenMod r hr t ht} (hX : IsSimpleSoEvenMod X) {w : SoEvenWt r}
    {x₀ : X.carrier} (hx₀0 : x₀ ≠ 0) (hx₀wt : X.wtProj w x₀ = x₀)
    (hx₀E : ∀ i : Fin r, X.opE i x₀ = 0) :
    TauCeti.BalancedCategory.twist.hom.app X = twistVal r w t • 𝟙 X := by
  obtain ⟨c, hc⟩ := hX.end_eq_smul (TauCeti.BalancedCategory.twist.hom.app X)
  have h1 := congrArg (fun g : X ⟶ X ↦ g.toLinearMap x₀) hc
  simp only [smul_toLinearMap, id_toLinearMap, LinearMap.smul_apply, LinearMap.id_apply] at h1
  rw [twist_hom_apply_hw hx₀wt hx₀E] at h1
  have hce : c = twistVal r w t := smul_left_injective ℂ hx₀0 h1.symm
  rw [hc, hce]

end IsSimpleSoEvenMod

/-! ### Quantum $\mathfrak{sl}_2$ Chains and Highest-Weight Dominance at Small $t$ -/

/-- Quantum integer $[n]_q = (v^n - v^{-n}) / (v - v^{-1})$ at $v = e^{\pi i t}$. -/
noncomputable def qInt (t : ℝ) (n : ℤ) : ℂ :=
  (qParam t ^ n - qParam t ^ (-n)) / qDiff t

@[simp] lemma qInt_zero (t : ℝ) : qInt t 0 = 0 := by
  simp [qInt]

lemma qInt_one {t : ℝ} (ht : qDiff t ≠ 0) : qInt t 1 = 1 := by
  have h : qParam t ^ (1 : ℤ) - qParam t ^ (-1 : ℤ) = qDiff t := by
    simp only [zpow_one, zpow_neg_one]; rfl
  rw [qInt, h, div_self ht]

lemma qInt_recurrence {t : ℝ} (ht : qDiff t ≠ 0) (n c : ℤ) :
    qInt t (n + 1) * qInt t (c - n) + qInt t (c - 2 * n - 2) =
      qInt t (n + 2) * qInt t (c - n - 1) := by
  have hne : qParam t ≠ 0 := qParam_ne_zero t
  have hd : qDiff t = qParam t ^ (1 : ℤ) - qParam t ^ (-1 : ℤ) := by
    simp only [zpow_one, zpow_neg_one]; rfl
  simp only [qInt]
  field_simp [ht]
  rw [hd]
  have hmul : ∀ a b : ℤ, qParam t ^ a * qParam t ^ b = qParam t ^ (a + b) :=
    fun a b ↦ (zpow_add₀ hne a b).symm
  have h1 : (qParam t ^ (n + 1) - qParam t ^ (-(n + 1))) *
      (qParam t ^ (c - n) - qParam t ^ (-(c - n))) =
      qParam t ^ (c + 1) - qParam t ^ (2 * n + 1 - c) -
      qParam t ^ (c - 2 * n - 1) + qParam t ^ (-c - 1) := by
    ring_nf
    simp only [hmul]
    congr 1
    · congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  have h2 : (qParam t ^ (1 : ℤ) - qParam t ^ (-1 : ℤ)) *
      (qParam t ^ (c - 2 * n - 2) - qParam t ^ (-(c - 2 * n - 2))) =
      qParam t ^ (c - 2 * n - 1) - qParam t ^ (2 * n + 3 - c) -
      qParam t ^ (c - 2 * n - 3) + qParam t ^ (2 * n + 1 - c) := by
    ring_nf
    simp only [hmul]
    congr 1
    · congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  have h3 : (qParam t ^ (n + 2) - qParam t ^ (-(n + 2))) *
      (qParam t ^ (c - n - 1) - qParam t ^ (-(c - n - 1))) =
      qParam t ^ (c + 1) - qParam t ^ (2 * n + 3 - c) -
      qParam t ^ (c - 2 * n - 3) + qParam t ^ (-c - 1) := by
    ring_nf
    simp only [hmul]
    congr 1
    · congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  rw [h1, h2, h3]
  ring

lemma qInt_ne_zero_of_abs_mul_lt_one {t : ℝ} (ht : qDiff t ≠ 0) (ht0 : 0 < t)
    {n : ℤ} (hn0 : n ≠ 0) (hbd : (n.natAbs : ℝ) * t < 1) : qInt t n ≠ 0 := by
  rw [qInt, div_ne_zero_iff]
  refine ⟨?_, ht⟩
  rw [qParam_zpow_sub_inv_eq_sin]
  refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  rw [ne_eq, Complex.ofReal_eq_zero]
  by_cases hpos : 0 < n
  · have hna : (n.natAbs : ℝ) = (n : ℝ) := by
      have h : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (le_of_lt hpos)
      rw [← Int.cast_natCast (R := ℝ), h]
    have h1 : 0 < (n : ℝ) * Real.pi * t := by
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
      positivity
    have h2 : (n : ℝ) * Real.pi * t < Real.pi := by
      rw [hna] at hbd
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  · have hneg : n < 0 := lt_of_le_of_ne (not_lt.mp hpos) hn0
    have hna : (n.natAbs : ℝ) = -(n : ℝ) := by
      have h : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      rw [← Int.cast_natCast (R := ℝ), h, Int.cast_neg]
    have h1 : 0 < (-(n : ℝ)) * Real.pi * t := by
      have hn' : (0 : ℝ) < -(n : ℝ) := by
        have : (n : ℝ) < 0 := by exact_mod_cast hneg
        linarith
      positivity
    have h2 : (-(n : ℝ)) * Real.pi * t < Real.pi := by
      rw [hna] at hbd
      nlinarith [Real.pi_pos]
    have hsin := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1 h2)
    have hneg_sin : Real.sin ((n : ℝ) * Real.pi * t) =
        -Real.sin ((-(n : ℝ)) * Real.pi * t) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hneg_sin]
    exact neg_ne_zero.mpr hsin

lemma comm_EF_self_apply_wtProj (X : SoEvenMod r hr t ht) (i : Fin r)
    {w : SoEvenWt r} {x : X.carrier} (hx : X.wtProj w x = x) :
    X.opE i (X.opF i x) - X.opF i (X.opE i x) = qInt t (soEvenCartanPair r w i) • x := by
  have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (comm_EF_eq X i i)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, ↓reduceIte, LinearMap.smul_apply] at h
  rw [h, ← LinearMap.sub_apply, opK_sub_opKInv_apply_wtProj X i hx, smul_smul, qInt,
    div_eq_inv_mul]

/-- Quantum $\mathfrak{sl}_2$ raising formula on a lowering chain $F_i^n x$ from a highest-weight
vector `x` of weight `w`. -/
lemma opE_wordOp_replicate_opF (X : SoEvenMod r hr t ht) (i : Fin r)
    {w : SoEvenWt r} {x : X.carrier} (hx : X.wtProj w x = x) (hE : X.opE i x = 0) (n : ℕ) :
    X.opE i (wordOp X.opF (List.replicate (n + 1) i) x) =
      (qInt t ((n : ℤ) + 1) * qInt t (soEvenCartanPair r w i - (n : ℤ))) •
        wordOp X.opF (List.replicate n i) x := by
  have hdeg : ∀ m : ℕ,
      degWt r (wordDeg (List.replicate m i)) = (m : ℤ) • soEvenSimpleRoot r i := by
    intro m
    induction m with
    | zero => simp [wordDeg_nil, degWt_zero]
    | succ m ih =>
      rw [List.replicate_succ, wordDeg_cons, degWt_add, degWt_single, ih]
      push_cast; rw [add_zsmul, one_zsmul, add_comm]
  have hwt : ∀ m : ℕ,
      X.wtProj (w - (m : ℤ) • soEvenSimpleRoot r i) (wordOp X.opF (List.replicate m i) x) =
        wordOp X.opF (List.replicate m i) x := by
    intro m
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x)
      (wordOp_opF_wtProj X (List.replicate m i) w)
    simp only [LinearMap.comp_apply, hx] at h
    rwa [hdeg m] at h
  induction n with
  | zero =>
    simp only [List.replicate_succ, List.replicate_zero, wordOp_cons, wordOp_nil,
      LinearMap.comp_apply, LinearMap.id_apply, Nat.cast_zero, zero_add, sub_zero, qInt_one ht,
      one_mul]
    have hcomm := comm_EF_self_apply_wtProj X i hx
    rw [hE, map_zero, sub_zero] at hcomm
    exact hcomm
  | succ m ih =>
    rw [List.replicate_succ (n := m + 1), wordOp_cons, LinearMap.comp_apply]
    have hcomm := comm_EF_self_apply_wtProj X i (hwt (m + 1))
    have hstep : X.opE i (X.opF i (wordOp X.opF (List.replicate (m + 1) i) x)) =
        X.opF i (X.opE i (wordOp X.opF (List.replicate (m + 1) i) x)) +
          qInt t (soEvenCartanPair r (w - ((m + 1 : ℕ) : ℤ) • soEvenSimpleRoot r i) i) •
            wordOp X.opF (List.replicate (m + 1) i) x :=
      (eq_add_of_sub_eq hcomm).trans (add_comm _ _)
    rw [hstep, ih, map_smul]
    have hrep : X.opF i (wordOp X.opF (List.replicate m i) x) =
        wordOp X.opF (List.replicate (m + 1) i) x := rfl
    rw [hrep, ← add_smul]
    have hpair : soEvenCartanPair r (w - ((m + 1 : ℕ) : ℤ) • soEvenSimpleRoot r i) i =
        soEvenCartanPair r w i - 2 * (m : ℤ) - 2 := by
      rw [soEvenCartanPair_sub, soEvenCartanPair_zsmul]
      have h2 : soEvenCartanPair r (soEvenSimpleRoot r i) i = 2 := by
        change soEvenCartanMat r i i = 2
        exact soEvenCartanMat_diag hr i
      rw [h2]; push_cast; ring
    rw [hpair, qInt_recurrence ht (m : ℤ) (soEvenCartanPair r w i)]
    refine congrArg (· • _) ?_
    exact congrArg₂ (· * ·) (congrArg (qInt t) (by push_cast; ring))
      (congrArg (qInt t) (by push_cast; ring))

/-- Scale parameter computed solely from a finite weight support `S`, giving an explicit small-$t$
threshold for dominance and complete reducibility. -/
def wtSuppScale {r : ℕ} (S : Finset (SoEvenWt r)) : ℕ :=
  (∑ w ∈ S, (soEvenInner4 w.1 (soEvenFourRho r).1).natAbs * 2) +
    (∑ w ∈ S, (soEvenInner4 w.1 (w + soEvenFourRho r).1).natAbs) +
    (∑ w ∈ S, ∑ i : Fin r, (soEvenCartanPair r w i).natAbs) + 1

/-- Explicit positive small-$t$ threshold determined by a finite weight support `S`. -/
noncomputable def wtSuppSmallTBound {r : ℕ} (S : Finset (SoEvenWt r)) : ℝ :=
  1 / (4 * (wtSuppScale S : ℝ) + 8)

lemma wtSuppSmallTBound_pos {r : ℕ} (S : Finset (SoEvenWt r)) : 0 < wtSuppSmallTBound S := by
  rw [wtSuppSmallTBound]
  have : (0 : ℝ) < 4 * (wtSuppScale S : ℝ) + 8 := by positivity
  exact one_div_pos.mpr this

lemma wtHeightBound_le_wtSuppScale (X : SoEvenMod r hr t ht) :
    X.wtHeightBound ≤ wtSuppScale X.wtSupp := by
  change X.wtHeightBound ≤ X.wtHeightBound + _ + _ + 1
  omega

lemma cartanPair_natAbs_le_wtSuppScale {r : ℕ} {S : Finset (SoEvenWt r)}
    {w : SoEvenWt r} (hw : w ∈ S) (i : Fin r) :
    (soEvenCartanPair r w i).natAbs ≤ wtSuppScale S := by
  have h1 : (soEvenCartanPair r w i).natAbs ≤ ∑ j : Fin r, (soEvenCartanPair r w j).natAbs :=
    Finset.single_le_sum (f := fun j ↦ (soEvenCartanPair r w j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (∑ j : Fin r, (soEvenCartanPair r w j).natAbs) ≤
      ∑ u ∈ S, ∑ j : Fin r, (soEvenCartanPair r u j).natAbs :=
    Finset.single_le_sum (f := fun u ↦ ∑ j : Fin r, (soEvenCartanPair r u j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) hw
  rw [wtSuppScale]; omega

lemma twistExp_natAbs_le_wtSuppScale {r : ℕ} {S : Finset (SoEvenWt r)}
    {w : SoEvenWt r} (hw : w ∈ S) :
    (soEvenInner4 w.1 (w + soEvenFourRho r).1).natAbs ≤ wtSuppScale S := by
  have h1 : (soEvenInner4 w.1 (w + soEvenFourRho r).1).natAbs ≤
      ∑ u ∈ S, (soEvenInner4 u.1 (u + soEvenFourRho r).1).natAbs :=
    Finset.single_le_sum (f := fun u ↦ (soEvenInner4 u.1 (u + soEvenFourRho r).1).natAbs)
      (fun _ _ ↦ Nat.zero_le _) hw
  rw [wtSuppScale]; omega

/-- At small $t > 0$, every nonzero highest-weight vector in `X` has dominant weight. -/
theorem hw_dominant_of_small_t (X : SoEvenMod r hr t ht)
    (ht0 : 0 < t) (ht_small : t < wtSuppSmallTBound X.wtSupp)
    {w : SoEvenWt r} {x : X.carrier} (hx0 : x ≠ 0)
    (hxwt : X.wtProj w x = x) (hxE : ∀ i : Fin r, X.opE i x = 0) :
    soEvenDominant r w := by
  have hwSupp : w ∈ X.wtSupp := by
    by_contra hnot
    rw [X.wtProj_eq_zero_of_notMem w hnot, LinearMap.zero_apply] at hxwt
    exact hx0 hxwt.symm
  intro i
  let fPow : ℕ → X.carrier := fun n ↦ wordOp X.opF (List.replicate n i) x
  have hzero_H : fPow (X.wtHeightBound + 1) = 0 := by
    have h := X.wordOp_opF_eq_zero_of_gt_wtHeightBound
      (xs := List.replicate (X.wtHeightBound + 1) i) (by simp)
    change wordOp X.opF (List.replicate (X.wtHeightBound + 1) i) x = 0
    rw [h, LinearMap.zero_apply]
  have hex : ∃ n : ℕ, fPow n = 0 := ⟨X.wtHeightBound + 1, hzero_H⟩
  classical
  let m := Nat.find hex
  have hm0 : fPow m = 0 := Nat.find_spec hex
  have hm_le : m ≤ X.wtHeightBound + 1 := Nat.find_min' hex hzero_H
  have hm_pos : 0 < m := by
    by_contra h0
    have hm_eq : m = 0 := by omega
    rw [hm_eq] at hm0
    exact hx0 (by simpa [fPow] using hm0)
  let N := m - 1
  have hN_succ : N + 1 = m := by omega
  have hN_le : N ≤ X.wtHeightBound := by omega
  have hN_ne : fPow N ≠ 0 := Nat.find_min hex (by omega)
  have hN1_zero : fPow (N + 1) = 0 := by rwa [hN_succ]
  have hchain := opE_wordOp_replicate_opF X i hxwt (hxE i) N
  change X.opE i (fPow (N + 1)) = _ at hchain
  rw [hN1_zero, map_zero] at hchain
  have hmul0 : qInt t ((N : ℤ) + 1) * qInt t (soEvenCartanPair r w i - (N : ℤ)) = 0 := by
    by_contra hne
    exact hN_ne ((smul_eq_zero.mp hchain.symm).resolve_left hne)
  have hscale_pos : (0 : ℝ) < 4 * (wtSuppScale X.wtSupp : ℝ) + 8 := by positivity
  have ht_mul : (4 * (wtSuppScale X.wtSupp : ℝ) + 8) * t < 1 := by
    have hlt := mul_lt_mul_of_pos_left ht_small hscale_pos
    rw [wtSuppSmallTBound, mul_one_div_cancel (ne_of_gt hscale_pos)] at hlt
    exact hlt
  have hH_le : X.wtHeightBound ≤ wtSuppScale X.wtSupp := wtHeightBound_le_wtSuppScale X
  have hc_le : (soEvenCartanPair r w i).natAbs ≤ wtSuppScale X.wtSupp :=
    cartanPair_natAbs_le_wtSuppScale hwSupp i
  have hqN : qInt t ((N : ℤ) + 1) ≠ 0 := by
    refine qInt_ne_zero_of_abs_mul_lt_one ht ht0 (by omega) ?_
    have hna : (((N : ℤ) + 1).natAbs : ℝ) ≤ (wtSuppScale X.wtSupp : ℝ) + 1 := by
      have : ((N : ℤ) + 1).natAbs ≤ wtSuppScale X.wtSupp + 1 := by omega
      exact_mod_cast this
    nlinarith
  have hqc0 : qInt t (soEvenCartanPair r w i - (N : ℤ)) = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left hqN
  have hdiff0 : soEvenCartanPair r w i - (N : ℤ) = 0 := by
    by_contra hne
    apply qInt_ne_zero_of_abs_mul_lt_one ht ht0 hne _ hqc0
    have hna : ((soEvenCartanPair r w i - (N : ℤ)).natAbs : ℝ) ≤
        2 * (wtSuppScale X.wtSupp : ℝ) := by
      have hnat :
          (soEvenCartanPair r w i - (N : ℤ)).natAbs ≤ 2 * wtSuppScale X.wtSupp := by omega
      exact_mod_cast hnat
    nlinarith
  omega

/-! ### Strict Twist Monotonicity and Complete Reducibility at Small $t$ -/

/-- If `u` and `w` are dominant weights with $w - u = \sum_i \nu_i \alpha_i$ ($\nu \neq 0$), then
$\langle u, u + 4\rho \rangle_4 < \langle w, w + 4\rho \rangle_4$. -/
theorem inner4_fourRho_lt_of_dominant_sub (hr : 2 ≤ r) {u w : SoEvenWt r}
    (hu : soEvenDominant r u) (hw : soEvenDominant r w)
    {ν : Fin r → ℕ} (hν : ν ≠ 0) (hsub : w - u = degWt r ν) :
    soEvenInner4 u.1 (u + soEvenFourRho r).1 < soEvenInner4 w.1 (w + soEvenFourRho r).1 := by
  have hdiff : soEvenInner4 w.1 (w + soEvenFourRho r).1 -
        soEvenInner4 u.1 (u + soEvenFourRho r).1 =
      soEvenInner4 (w - u).1 (w + u + soEvenFourRho r).1 := by
    have hsub_eq : (w - u).1 = w.1 + (-u.1) := by rw [AddSubgroup.coe_sub, sub_eq_add_neg]
    rw [hsub_eq]
    simp only [AddSubgroup.coe_add, soEvenInner4_add_left, soEvenInner4_add_right,
      soEvenInner4_neg_left]
    rw [soEvenInner4_comm u.1 w.1]
    ring
  rw [← sub_pos, hdiff, hsub, soEvenInner4_comm, soEvenInner4_degWt hr]
  have hterm : ∀ i : Fin r,
      (0 : ℤ) ≤ (ν i : ℤ) * soEvenCartanPair r (w + u + soEvenFourRho r) i := by
    intro i
    have hp : 2 ≤ soEvenCartanPair r (w + u + soEvenFourRho r) i := by
      rw [soEvenCartanPair_add, soEvenCartanPair_add, soEvenCartanPair_fourRho hr i]
      have h1 := hw i
      have h2 := hu i
      omega
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hex : ∃ i : Fin r, ν i ≠ 0 := by
    by_contra h
    push Not at h
    exact hν (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hpos_i₀ : 0 < (ν i₀ : ℤ) * soEvenCartanPair r (w + u + soEvenFourRho r) i₀ := by
    have hp : 2 ≤ soEvenCartanPair r (w + u + soEvenFourRho r) i₀ := by
      rw [soEvenCartanPair_add, soEvenCartanPair_add, soEvenCartanPair_fourRho hr i₀]
      have h1 := hw i₀
      have h2 := hu i₀
      omega
    have hνpos : (0 : ℤ) < (ν i₀ : ℤ) := by omega
    nlinarith
  have hsum_pos :
      0 < ∑ i : Fin r, (ν i : ℤ) * soEvenCartanPair r (w + u + soEvenFourRho r) i :=
    lt_of_lt_of_le hpos_i₀ (Finset.single_le_sum (fun i _ ↦ hterm i) (Finset.mem_univ i₀))
  omega

/-- At small $t > 0$, strictly comparable dominant weights in `S` have distinct twist scalars. -/
theorem twistVal_ne_of_dominant_sub (hr : 2 ≤ r) {S : Finset (SoEvenWt r)}
    {t : ℝ} (ht0 : 0 < t) (ht_small : t < wtSuppSmallTBound S)
    {u w : SoEvenWt r} (huS : u ∈ S) (hwS : w ∈ S)
    (hu : soEvenDominant r u) (hw : soEvenDominant r w)
    {ν : Fin r → ℕ} (hν : ν ≠ 0) (hsub : w - u = degWt r ν) :
    twistVal r u t ≠ twistVal r w t := by
  intro heq
  let d : ℤ := soEvenInner4 w.1 (w + soEvenFourRho r).1 - soEvenInner4 u.1 (u + soEvenFourRho r).1
  have hd_pos : 0 < d := sub_pos.mpr (inner4_fourRho_lt_of_dominant_sub hr hu hw hν hsub)
  have hq1 : qZeta t ^ d = 1 := by
    change qZeta t ^ soEvenInner4 u.1 (u + soEvenFourRho r).1 =
      qZeta t ^ soEvenInner4 w.1 (w + soEvenFourRho r).1 at heq
    have hmul := congrArg (· * qZeta t ^ (-soEvenInner4 u.1 (u + soEvenFourRho r).1)) heq
    rw [← zpow_add₀ (qZeta_ne_zero t), ← zpow_add₀ (qZeta_ne_zero t), add_neg_cancel,
      zpow_zero] at hmul
    simpa only [d, sub_eq_add_neg] using hmul.symm
  rw [qZeta_zpow_eq_exp, Complex.exp_eq_one_iff] at hq1
  rcases hq1 with ⟨k, hk⟩
  have hne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hdiv : ((d : ℝ) * t : ℂ) = ((8 * k : ℤ) : ℂ) := by
    apply mul_right_cancel₀ hne
    push_cast
    linear_combination 4 * hk
  have hreal : (d : ℝ) * t = 8 * (k : ℝ) := by
    have hdiv' : (((d : ℝ) * t : ℝ) : ℂ) = ((8 * (k : ℝ) : ℝ) : ℂ) := by
      push_cast at hdiv ⊢
      exact hdiv
    exact Complex.ofReal_injective hdiv'
  have hscale_pos : (0 : ℝ) < 4 * (wtSuppScale S : ℝ) + 8 := by positivity
  have ht_mul : (4 * (wtSuppScale S : ℝ) + 8) * t < 1 := by
    have hlt := mul_lt_mul_of_pos_left ht_small hscale_pos
    rw [wtSuppSmallTBound, mul_one_div_cancel (ne_of_gt hscale_pos)] at hlt
    exact hlt
  have hd_le : (d : ℝ) ≤ 2 * (wtSuppScale S : ℝ) := by
    have h1 := twistExp_natAbs_le_wtSuppScale hwS
    have h2 := twistExp_natAbs_le_wtSuppScale huS
    have h3 : d ≤ 2 * (wtSuppScale S : ℤ) := by omega
    exact_mod_cast h3
  have hdt_pos : 0 < (d : ℝ) * t := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    positivity
  have hdt_lt : (d : ℝ) * t < 8 := by nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_lt : (k : ℝ) < 1 := by linarith
  have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- Every short exact sequence `0 → S → Y → Y ⧸ S → 0` of simple modules at small $t > 0$
splits. -/
theorem split_simple_simple {Y : SoEvenMod r hr t ht} (S : SoEvenSubmod Y)
    (ht0 : 0 < t) (ht_small : t < wtSuppSmallTBound Y.wtSupp)
    (hS : IsSimpleSoEvenMod S.toSubMod) (hQ : IsSimpleSoEvenMod S.toQuotMod) :
    ∃ T : SoEvenSubmod Y,
      S.toSubmodule ⊓ T.toSubmodule = ⊥ ∧ S.toSubmodule ⊔ T.toSubmodule = ⊤ := by
  let Q := S.toQuotMod
  obtain ⟨u, s₀, huSupp, hs₀0, hs₀wt, hs₀E, _, hs_le, _⟩ := hS.exists_unique_hw
  obtain ⟨w, q₀, hwSupp, hq₀0, hq₀wt, hq₀E, _, _, _⟩ := hQ.exists_unique_hw
  have hu_dom : soEvenDominant r u :=
    hw_dominant_of_small_t S.toSubMod ht0 ht_small hs₀0 hs₀wt hs₀E
  have hw_dom : soEvenDominant r w := hw_dominant_of_small_t Q ht0 ht_small hq₀0 hq₀wt hq₀E
  by_cases htw : twistVal r u t ≠ twistVal r w t
  · let θ : Y ⟶ Y := TauCeti.BalancedCategory.twist.hom.app Y
    have hθS : S.subtypeHom ≫ θ = twistVal r u t • S.subtypeHom := by
      have hnat := TauCeti.BalancedCategory.twist.hom.naturality S.subtypeHom
      dsimp only [Functor.id_obj, Functor.id_map] at hnat
      rw [hS.twist_eq_smul hs₀0 hs₀wt hs₀E, Linear.smul_comp, Category.id_comp] at hnat
      exact hnat
    have hθQ : θ ≫ S.mkQHom = twistVal r w t • S.mkQHom := by
      have hnat := TauCeti.BalancedCategory.twist.hom.naturality S.mkQHom
      dsimp only [Functor.id_obj, Functor.id_map] at hnat
      rw [hQ.twist_eq_smul hq₀0 hq₀wt hq₀E, Linear.comp_smul, Category.comp_id] at hnat
      exact hnat.symm
    let c : ℂ := (twistVal r w t - twistVal r u t)⁻¹
    have hdiff_ne : twistVal r w t - twistVal r u t ≠ 0 := sub_ne_zero.mpr htw.symm
    let φ : Y ⟶ Y := c • (θ - twistVal r u t • 𝟙 Y)
    have hφ_S : ∀ y ∈ S.toSubmodule, φ.toLinearMap y = 0 := by
      intro y hy
      have h1 := congrArg (fun g : S.toSubMod ⟶ Y ↦ g.toLinearMap ⟨y, hy⟩) hθS
      change θ.toLinearMap y = twistVal r u t • y at h1
      change c • (θ.toLinearMap y - twistVal r u t • y) = 0
      rw [h1, sub_self, smul_zero]
    have hφ_Q : ∀ y : Y.carrier,
        S.mkQHom.toLinearMap (φ.toLinearMap y) = S.mkQHom.toLinearMap y := by
      intro y
      have h1 := congrArg (fun g : Y ⟶ Q ↦ g.toLinearMap y) hθQ
      change S.mkQHom.toLinearMap (θ.toLinearMap y) =
        twistVal r w t • S.mkQHom.toLinearMap y at h1
      change S.mkQHom.toLinearMap (c • (θ.toLinearMap y - twistVal r u t • y)) = _
      rw [map_smul, map_sub, map_smul, h1, ← sub_smul, smul_smul, inv_mul_cancel₀ hdiff_ne,
        one_smul]
    refine ⟨SoEvenSubmod.rangeSubmod φ, ?_, ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro y ⟨hyS, ⟨z, rfl⟩⟩
      have hmkz : S.toSubmodule.mkQ z = 0 := by
        change S.mkQHom.toLinearMap z = 0
        rw [← hφ_Q z]
        change S.toSubmodule.mkQ (φ.toLinearMap z) = 0
        exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr hyS
      have hzS : z ∈ S.toSubmodule := (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp hmkz
      exact hφ_S z hzS
    · rw [Submodule.eq_top_iff']
      intro y
      have hsubS : y - φ.toLinearMap y ∈ S.toSubmodule := by
        have h0 : S.toSubmodule.mkQ (y - φ.toLinearMap y) = 0 := by
          change S.mkQHom.toLinearMap (y - φ.toLinearMap y) = 0
          rw [map_sub]
          exact sub_eq_zero.mpr (hφ_Q y).symm
        exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp h0
      have hy_eq : y = (y - φ.toLinearMap y) + φ.toLinearMap y := by abel
      rw [hy_eq]
      exact Submodule.add_mem_sup hsubS ⟨y, rfl⟩
  · push Not at htw
    have hnot_lt_w : ∀ ν : Fin r → ℕ, ν ≠ 0 → w - u ≠ degWt r ν :=
      fun ν hν hsub ↦
        twistVal_ne_of_dominant_sub hr ht0 ht_small huSupp hwSupp hu_dom hw_dom hν hsub htw
    have hnot_lt_u : ∀ ν : Fin r → ℕ, ν ≠ 0 → u - w ≠ degWt r ν :=
      fun ν hν hsub ↦
        twistVal_ne_of_dominant_sub hr ht0 ht_small hwSupp huSupp hw_dom hu_dom hν hsub htw.symm
    obtain ⟨y₀, hy₀⟩ := S.toSubmodule.mkQ_surjective q₀
    let x₀ : Y.carrier := Y.wtProj w y₀
    have hx₀_wt : Y.wtProj w x₀ = x₀ := wtProj_eq_self_of_wtProj Y w y₀
    have hx₀_mk : S.mkQHom.toLinearMap x₀ = q₀ := by
      have h := congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g y₀)
        (S.mkQHom.map_wtProj w)
      simp only [LinearMap.comp_apply, SoEvenSubmod.mkQHom_apply, hy₀] at h
      exact h.trans hq₀wt
    have hx₀_E : ∀ i : Fin r, Y.opE i x₀ = 0 := by
      intro i
      have hmemS : Y.opE i x₀ ∈ S.toSubmodule := by
        have h := congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g x₀) (S.mkQHom.map_opE i)
        simp only [LinearMap.comp_apply, hx₀_mk, hq₀E i] at h
        exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp h
      by_contra hne0
      let zS : S.toSubMod.carrier := ⟨Y.opE i x₀, hmemS⟩
      have hzS0 : zS ≠ 0 := fun h ↦ hne0 (congrArg Subtype.val h)
      have hzSwt : S.toSubMod.wtProj (w + soEvenSimpleRoot r i) zS = zS := by
        apply Subtype.ext
        change Y.wtProj (w + soEvenSimpleRoot r i) (Y.opE i x₀) = Y.opE i x₀
        have h := congrArg (fun g : Y.carrier →ₗ[ℂ] Y.carrier ↦ g x₀) (Y.opE_wtProj i w)
        simpa only [LinearMap.comp_apply, hx₀_wt] using h
      obtain ⟨ν, hνeq⟩ := hs_le (w + soEvenSimpleRoot r i) zS hzSwt hzS0
      have hνne : ν + Pi.single i 1 ≠ 0 := by
        intro h0
        have hi := congrFun h0 i
        simp at hi
      have hsub : u - w = degWt r (ν + Pi.single i 1) := by
        rw [degWt_add, degWt_single]
        have : w + soEvenSimpleRoot r i + degWt r ν = u := by rw [hνeq]; abel
        rw [← this]; abel
      exact hnot_lt_u (ν + Pi.single i 1) hνne hsub
    let T : SoEvenSubmod Y := genSub Y hx₀_wt hx₀_E
    refine ⟨T, ?_, ?_⟩
    · let I : SoEvenSubmod S.toSubMod := SoEvenSubmod.comapSubmod S.subtypeHom T
      rcases hS.2 I with hbot | htop
      · rw [Submodule.eq_bot_iff]
        rintro y ⟨hyS, hyT⟩
        have hmem : (⟨y, hyS⟩ : S.toSubMod.carrier) ∈ I.toSubmodule := hyT
        have hzero : (⟨y, hyS⟩ : S.toSubMod.carrier) = 0 :=
          (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
        exact congrArg Subtype.val hzero
      · exfalso
        have hs₀T : s₀.1 ∈ T.toSubmodule := by
          have : s₀ ∈ I.toSubmodule := by rw [htop]; trivial
          exact this
        have hs₀_wtY : Y.wtProj u s₀.1 = s₀.1 := congrArg Subtype.val hs₀wt
        have hs₀_neY : s₀.1 ≠ 0 := fun h ↦ hs₀0 (Subtype.ext h)
        obtain ⟨ν, hνeq⟩ := genSub_wt_le hx₀_wt hx₀_E hs₀T hs₀_wtY hs₀_neY
        have hν0 : ν = 0 := by
          by_contra hne
          have hsub : w - u = degWt r ν := by rw [hνeq]; abel
          exact hnot_lt_w ν hne hsub
        have huw : u = w := by rw [hνeq, hν0, degWt_zero, sub_zero]
        subst huw
        obtain ⟨c, hc⟩ := genSub_top_wt_span hx₀_wt hx₀_E hs₀T hs₀_wtY
        have hc0 : c ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hc; exact hs₀_neY hc
        have hx₀S : x₀ ∈ S.toSubmodule := by
          have : x₀ = c⁻¹ • s₀.1 := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          rw [this]
          exact S.toSubmodule.smul_mem c⁻¹ s₀.2
        have hq0 : q₀ = 0 := by
          rw [← hx₀_mk]
          change S.toSubmodule.mkQ x₀ = 0
          exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr hx₀S
        exact hq₀0 hq0
    · have hmap_ne : (SoEvenSubmod.mapSubmod S.mkQHom T).toSubmodule ≠ ⊥ := by
        intro hbot
        have hmem : q₀ ∈ (SoEvenSubmod.mapSubmod S.mkQHom T).toSubmodule :=
          ⟨x₀, self_mem_genSub hx₀_wt hx₀_E, hx₀_mk⟩
        exact hq₀0 ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
      have hmap_top := (hQ.2 (SoEvenSubmod.mapSubmod S.mkQHom T)).resolve_left hmap_ne
      rw [Submodule.eq_top_iff']
      intro y
      have hmem : S.mkQHom.toLinearMap y ∈ (SoEvenSubmod.mapSubmod S.mkQHom T).toSubmodule := by
        rw [hmap_top]; trivial
      rcases hmem with ⟨z, hzT, hzmk⟩
      have hsubS : y - z ∈ S.toSubmodule := by
        have h0 : S.toSubmodule.mkQ (y - z) = 0 := by
          change S.mkQHom.toLinearMap (y - z) = 0
          rw [map_sub]
          exact sub_eq_zero.mpr hzmk.symm
        exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp h0
      have hy_eq : y = (y - z) + z := by abel
      rw [hy_eq]
      exact Submodule.add_mem_sup hsubS hzT

/-- Internal direct-sum decomposition of `X` into submodules `S : Fin n → SoEvenSubmod X`. -/
def IsInternalSubmodDecomp {X : SoEvenMod r hr t ht} {n : ℕ}
    (S : Fin n → SoEvenSubmod X) : Prop :=
  (∀ x : X.carrier, ∃ v : Fin n → X.carrier,
    (∀ j, v j ∈ (S j).toSubmodule) ∧ x = ∑ j : Fin n, v j) ∧
  (∀ v : Fin n → X.carrier,
    (∀ j, v j ∈ (S j).toSubmodule) → (∑ j : Fin n, v j = 0) → ∀ j, v j = 0)

/-- Every finite-dimensional `SoEvenMod` at small $t > 0$ decomposes as an internal direct sum of
simple submodules. -/
theorem complete_reducibility_small_t {X : SoEvenMod r hr t ht}
    (ht0 : 0 < t) (ht_small : t < wtSuppSmallTBound X.wtSupp) :
    ∃ (n : ℕ) (S : Fin n → SoEvenSubmod X),
      (∀ j, IsSimpleSoEvenMod (S j).toSubMod) ∧ IsInternalSubmodDecomp S := by
  suffices h : ∀ d : ℕ, ∀ (Y : SoEvenMod r hr t ht),
      Module.finrank ℂ Y.carrier = d → t < wtSuppSmallTBound Y.wtSupp →
      ∃ (n : ℕ) (S : Fin n → SoEvenSubmod Y),
        (∀ j, IsSimpleSoEvenMod (S j).toSubMod) ∧ IsInternalSubmodDecomp S from
    h (Module.finrank ℂ X.carrier) X rfl ht_small
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Y hd hY_small
    by_cases hd0 : d = 0
    · refine ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, ?_, ?_⟩
      · intro y
        refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
        have hsub : Subsingleton Y.carrier :=
          (Module.finrank_zero_iff (R := ℂ)).mp (hd.trans hd0)
        simp [Subsingleton.elim y 0]
      · intro _ _ _ j; exact Fin.elim0 j
    · have hY_nontriv : Nontrivial Y.carrier := by
        by_contra hnot
        have hsub : Subsingleton Y.carrier := not_nontrivial_iff_subsingleton.mp hnot
        exact hd0 (hd.symm.trans Module.finrank_zero_of_subsingleton)
      have htop_ne : (⊤ : Submodule ℂ Y.carrier) ≠ ⊥ := by
        rcases hY_nontriv with ⟨y₁, y₂, hne⟩
        intro hbot
        apply hne
        have h1 : y₁ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_top)
        have h2 : y₂ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_top)
        exact h1.trans h2.symm
      have hex_k : ∃ k : ℕ, ∃ U : SoEvenSubmod Y,
          U.toSubmodule ≠ ⊥ ∧ Module.finrank ℂ U.toSubmodule = k :=
        ⟨Module.finrank ℂ (⊤ : Submodule ℂ Y.carrier), SoEvenSubmod.top Y, htop_ne, rfl⟩
      classical
      let k₀ := Nat.find hex_k
      obtain ⟨S₀, hS₀_ne, hS₀_dim⟩ := Nat.find_spec hex_k
      have hS₀_simple : IsSimpleSoEvenMod S₀.toSubMod := by
        refine ⟨?_, fun V ↦ ?_⟩
        · by_contra hnot
          have hsub : Subsingleton S₀.toSubmodule := not_nontrivial_iff_subsingleton.mp hnot
          apply hS₀_ne; rw [Submodule.eq_bot_iff]
          intro y hy
          exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : S₀.toSubmodule) 0)
        · let W : SoEvenSubmod Y := SoEvenSubmod.mapSubmod S₀.subtypeHom V
          by_cases hW0 : W.toSubmodule = ⊥
          · left
            rw [Submodule.eq_bot_iff]
            intro v hv
            have hmem : v.1 ∈ W.toSubmodule := ⟨v, hv, rfl⟩
            exact Subtype.ext ((Submodule.mem_bot ℂ).mp (hW0 ▸ hmem))
          · right
            have hle_dim : k₀ ≤ Module.finrank ℂ W.toSubmodule :=
              Nat.find_min' hex_k ⟨W, hW0, rfl⟩
            have hW_le : W.toSubmodule ≤ S₀.toSubmodule := by
              rintro _ ⟨v, _, rfl⟩; exact v.2
            have hW_eq : W.toSubmodule = S₀.toSubmodule :=
              Submodule.eq_of_le_of_finrank_eq hW_le
                (le_antisymm (Submodule.finrank_mono hW_le) (hS₀_dim.symm ▸ hle_dim))
            rw [Submodule.eq_top_iff']
            intro v
            have hmem : v.1 ∈ W.toSubmodule := hW_eq.symm ▸ v.2
            rcases hmem with ⟨u, huV, huv⟩
            have : u = v := Subtype.ext huv
            rwa [← this]
      let Q := S₀.toQuotMod
      have hS₀_pos : 0 < Module.finrank ℂ S₀.toSubmodule := by
        by_contra h0
        have hsub : Subsingleton S₀.toSubmodule :=
          (Module.finrank_zero_iff (R := ℂ)).mp (by omega)
        apply hS₀_ne; rw [Submodule.eq_bot_iff]
        intro y hy
        exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : S₀.toSubmodule) 0)
      have hQ_dim : Module.finrank ℂ Q.carrier < d := by
        have hadd := Submodule.finrank_quotient_add_finrank S₀.toSubmodule
        have hQ_eq : Module.finrank ℂ Q.carrier =
            Module.finrank ℂ (Y.carrier ⧸ S₀.toSubmodule) := rfl
        omega
      obtain ⟨m, Qsub, hQsub_simple, hQsub_span, hQsub_indep⟩ :=
        ih (Module.finrank ℂ Q.carrier) hQ_dim Q rfl hY_small
      have hlift : ∀ j : Fin m, ∃ T : SoEvenSubmod Y,
          IsSimpleSoEvenMod T.toSubMod ∧
          S₀.toSubmodule ⊓ T.toSubmodule = ⊥ ∧
          (∀ y ∈ T.toSubmodule, S₀.mkQHom.toLinearMap y ∈ (Qsub j).toSubmodule) ∧
          (∀ q ∈ (Qsub j).toSubmodule,
            ∃ y ∈ T.toSubmodule, S₀.mkQHom.toLinearMap y = q) := by
        intro j
        let Xj : SoEvenSubmod Y := SoEvenSubmod.comapSubmod S₀.mkQHom (Qsub j)
        have hS₀_le_Xj : S₀.toSubmodule ≤ Xj.toSubmodule := by
          intro y hy
          change S₀.toSubmodule.mkQ y ∈ (Qsub j).toSubmodule
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mpr hy]
          exact Submodule.zero_mem _
        let S₀j : SoEvenSubmod Xj.toSubMod := SoEvenSubmod.comapSubmod Xj.subtypeHom S₀
        have hS₀j_iso : S₀j.toSubMod ≅ S₀.toSubMod := by
          refine isoOfBijective ⟨?_, ?_, ?_, ?_⟩ ?_
          · exact
              { toFun := fun v ↦ ⟨v.1.1, v.2⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
          · intro w; rfl
          · intro i; rfl
          · intro i; rfl
          · refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
            · change (⟨a.1.1, a.2⟩ : S₀.toSubMod.carrier) = ⟨b.1.1, b.2⟩ at hab
              have hval : a.1.1 = b.1.1 := congrArg (Subtype.val : S₀.toSubMod.carrier → _) hab
              exact Subtype.ext (Subtype.ext hval)
            · exact ⟨⟨⟨b.1, hS₀_le_Xj b.2⟩, b.2⟩, rfl⟩
        have hS₀j_simple : IsSimpleSoEvenMod S₀j.toSubMod :=
          hS₀_simple.of_iso hS₀j_iso.symm
        let qMap : Xj.toSubMod.carrier →ₗ[ℂ] (Qsub j).toSubMod.carrier :=
          { toFun := fun v ↦ ⟨S₀.mkQHom.toLinearMap v.1, v.2⟩
            map_add' := fun a b ↦ Subtype.ext (map_add S₀.mkQHom.toLinearMap a.1 b.1)
            map_smul' := fun c a ↦ Subtype.ext (map_smul S₀.mkQHom.toLinearMap c a.1) }
        have hqMap_ker : S₀j.toSubmodule ≤ LinearMap.ker qMap := by
          intro v hv
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          change S₀.toSubmodule.mkQ v.1 = 0
          exact (Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mpr hv
        let qLift : S₀j.toQuotMod ⟶ (Qsub j).toSubMod :=
          { toLinearMap := S₀j.toSubmodule.liftQ qMap hqMap_ker
            map_wtProj := fun w ↦ by
              apply LinearMap.ext; intro q
              refine Submodule.Quotient.induction_on S₀j.toSubmodule q fun v ↦ ?_
              apply Subtype.ext
              exact congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g v.1)
                (S₀.mkQHom.map_wtProj w)
            map_opE := fun i ↦ by
              apply LinearMap.ext; intro q
              refine Submodule.Quotient.induction_on S₀j.toSubmodule q fun v ↦ ?_
              apply Subtype.ext
              exact congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g v.1)
                (S₀.mkQHom.map_opE i)
            map_opF := fun i ↦ by
              apply LinearMap.ext; intro q
              refine Submodule.Quotient.induction_on S₀j.toSubmodule q fun v ↦ ?_
              apply Subtype.ext
              exact congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g v.1)
                (S₀.mkQHom.map_opF i) }
        have hqLift_bij : Function.Bijective qLift.toLinearMap := by
          constructor
          · intro a b hab
            obtain ⟨u, rfl⟩ := S₀j.toSubmodule.mkQ_surjective a
            obtain ⟨v, rfl⟩ := S₀j.toSubmodule.mkQ_surjective b
            change (Submodule.Quotient.mk u : Xj.toSubMod.carrier ⧸ S₀j.toSubmodule) =
              Submodule.Quotient.mk v
            rw [Submodule.Quotient.eq]
            change u.1 - v.1 ∈ S₀.toSubmodule
            have hsub : S₀.toSubmodule.mkQ (u.1 - v.1) = 0 := by
              rw [map_sub, sub_eq_zero]
              exact congrArg Subtype.val hab
            exact (Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mp hsub
          · rintro ⟨q, hq⟩
            obtain ⟨y, rfl⟩ := S₀.toSubmodule.mkQ_surjective q
            exact ⟨Submodule.Quotient.mk ⟨y, hq⟩, rfl⟩
        have hQ_j_simple : IsSimpleSoEvenMod S₀j.toQuotMod :=
          (hQsub_simple j).of_iso (isoOfBijective qLift hqLift_bij).symm
        obtain ⟨Tj', hTj'_inf, hTj'_sup⟩ :=
          split_simple_simple S₀j ht0 hY_small hS₀j_simple hQ_j_simple
        let Tj : SoEvenSubmod Y := SoEvenSubmod.mapSubmod Xj.subtypeHom Tj'
        have hTj_surj : ∀ (q : Q.carrier) (_ : q ∈ (Qsub j).toSubmodule),
            ∃ y ∈ Tj.toSubmodule, S₀.mkQHom.toLinearMap y = q := by
          intro q hq
          obtain ⟨y, rfl⟩ := S₀.toSubmodule.mkQ_surjective q
          have hy_in :
              (⟨y, hq⟩ : Xj.toSubMod.carrier) ∈ S₀j.toSubmodule ⊔ Tj'.toSubmodule := by
            rw [hTj'_sup]; trivial
          have hsup :=
            (Submodule.mem_sup (R := ℂ) (M := Xj.toSubMod.carrier)
              (p := S₀j.toSubmodule) (p' := Tj'.toSubmodule) (x := ⟨y, hq⟩)).mp hy_in
          rcases hsup with ⟨us, hus, ut, hut, heq⟩
          refine ⟨ut.1, ⟨ut, hut, rfl⟩, ?_⟩
          have hy_eq : y = us.1 + ut.1 := (congrArg Subtype.val heq).symm
          have husS : us.1 ∈ S₀.toSubmodule := hus
          change S₀.toSubmodule.mkQ ut.1 = S₀.toSubmodule.mkQ y
          rw [hy_eq, map_add]
          simp only [Submodule.mkQ_apply]
          rw [(Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mpr husS, zero_add]
        have hTj_iso : Tj.toSubMod ≅ (Qsub j).toSubMod := by
          have hmemQ : ∀ v : Tj.toSubMod.carrier,
              S₀.mkQHom.toLinearMap v.1 ∈ (Qsub j).toSubmodule := by
            rintro ⟨y, u, _, rfl⟩; exact u.2
          refine isoOfBijective ⟨?_, ?_, ?_, ?_⟩ ?_
          · exact
              { toFun := fun v ↦ ⟨S₀.mkQHom.toLinearMap v.1, hmemQ v⟩
                map_add' := fun a b ↦ Subtype.ext (map_add S₀.mkQHom.toLinearMap a.1 b.1)
                map_smul' := fun c a ↦ Subtype.ext (map_smul S₀.mkQHom.toLinearMap c a.1) }
          · intro w
            apply LinearMap.ext; intro v; apply Subtype.ext
            exact congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g v.1)
              (S₀.mkQHom.map_wtProj w)
          · intro i
            apply LinearMap.ext; intro v; apply Subtype.ext
            exact congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g v.1)
              (S₀.mkQHom.map_opE i)
          · intro i
            apply LinearMap.ext; intro v; apply Subtype.ext
            exact congrArg (fun g : Y.carrier →ₗ[ℂ] Q.carrier ↦ g v.1)
              (S₀.mkQHom.map_opF i)
          · constructor
            · intro a b hab
              apply Subtype.ext
              have hsubS : a.1 - b.1 ∈ S₀.toSubmodule := by
                have h0 : S₀.toSubmodule.mkQ (a.1 - b.1) = 0 := by
                  rw [map_sub, sub_eq_zero]
                  exact congrArg Subtype.val hab
                exact (Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mp h0
              rcases a.2 with ⟨ua, hua, haeq⟩
              rcases b.2 with ⟨ub, hub, hbeq⟩
              rw [SoEvenSubmod.subtypeHom_apply] at haeq hbeq
              have hdiff_in : ua - ub ∈ S₀j.toSubmodule ⊓ Tj'.toSubmodule := by
                refine ⟨?_, Tj'.toSubmodule.sub_mem hua hub⟩
                change ua.1 - ub.1 ∈ S₀.toSubmodule
                rwa [haeq, hbeq]
              have hzero : ua - ub = 0 := (Submodule.mem_bot ℂ).mp (hTj'_inf ▸ hdiff_in)
              have : ua = ub := sub_eq_zero.mp hzero
              rw [← haeq, ← hbeq, this]
            · rintro ⟨q, hq⟩
              obtain ⟨y, hyTj, hymk⟩ := hTj_surj q hq
              exact ⟨⟨y, hyTj⟩, Subtype.ext hymk⟩
        refine ⟨Tj, (hQsub_simple j).of_iso hTj_iso.symm, ?_, ?_, hTj_surj⟩
        · rw [Submodule.eq_bot_iff]
          rintro y ⟨hyS, ⟨u, huTj', rfl⟩⟩
          have hmem : u ∈ S₀j.toSubmodule ⊓ Tj'.toSubmodule := ⟨hyS, huTj'⟩
          have hzero : u = 0 := (Submodule.mem_bot ℂ).mp (hTj'_inf ▸ hmem)
          exact congrArg Subtype.val hzero
        · rintro y ⟨u, _, rfl⟩; exact u.2
      choose T hT_simple hT_inf hT_map hT_surj using hlift
      let S : Fin (m + 1) → SoEvenSubmod Y := Fin.cons S₀ T
      refine ⟨m + 1, S, fun j ↦ ?_, ?_, ?_⟩
      · refine Fin.cases hS₀_simple hT_simple j
      · intro y
        obtain ⟨q, hq_mem, hq_sum⟩ := hQsub_span (S₀.mkQHom.toLinearMap y)
        have hpick : ∀ j : Fin m, ∃ z : Y.carrier,
            z ∈ (T j).toSubmodule ∧ S₀.mkQHom.toLinearMap z = q j :=
          fun j ↦ hT_surj j (q j) (hq_mem j)
        choose z hz_mem hz_mk using hpick
        let s : Y.carrier := y - ∑ j : Fin m, z j
        have hs_mem : s ∈ S₀.toSubmodule := by
          have h0 : S₀.toSubmodule.mkQ s = 0 := by
            change S₀.mkQHom.toLinearMap (y - ∑ j : Fin m, z j) = 0
            rw [map_sub, map_sum, hq_sum]
            have : ∑ j : Fin m, S₀.mkQHom.toLinearMap (z j) = ∑ j : Fin m, q j :=
              Finset.sum_congr rfl fun j _ ↦ hz_mk j
            rw [this, sub_self]
          exact (Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mp h0
        refine ⟨Fin.cons s z, fun j ↦ Fin.cases hs_mem hz_mem j, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, s]
        abel
      · intro v hv_mem hv_sum
        have hq0 : ∑ j : Fin m, S₀.mkQHom.toLinearMap (v j.succ) = 0 := by
          have h := congrArg S₀.mkQHom.toLinearMap hv_sum
          rw [Fin.sum_univ_succ, map_add, map_sum, map_zero] at h
          have hv0 : S₀.mkQHom.toLinearMap (v 0) = 0 :=
            (Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mpr (hv_mem 0)
          rwa [hv0, zero_add] at h
        have hqj0 : ∀ j : Fin m, S₀.mkQHom.toLinearMap (v j.succ) = 0 :=
          hQsub_indep (fun j ↦ S₀.mkQHom.toLinearMap (v j.succ))
            (fun j ↦ hT_map j (v j.succ) (hv_mem j.succ)) hq0
        have hv_succ0 : ∀ j : Fin m, v j.succ = 0 := by
          intro j
          have hvS : v j.succ ∈ S₀.toSubmodule :=
            (Submodule.Quotient.mk_eq_zero S₀.toSubmodule).mp (hqj0 j)
          have hmem : v j.succ ∈ S₀.toSubmodule ⊓ (T j).toSubmodule :=
            ⟨hvS, hv_mem j.succ⟩
          exact (Submodule.mem_bot ℂ).mp (hT_inf j ▸ hmem)
        have hv00 : v 0 = 0 := by
          rw [Fin.sum_univ_succ] at hv_sum
          have : ∑ j : Fin m, v j.succ = 0 := Finset.sum_eq_zero fun j _ ↦ hv_succ0 j
          rwa [this, add_zero] at hv_sum
        exact fun j ↦ Fin.cases hv00 hv_succ0 j

end SoEvenMod

end CategoryTheory
