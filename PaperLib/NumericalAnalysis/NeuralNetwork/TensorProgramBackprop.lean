/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.TensorProgram

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Reverse-Mode Backpropagation for Tensor Programs

Reverse-mode automatic differentiation extensions (`backpropTail`, `backpropProgram`) of tensor
programs (`NeuralNetwork.NexorTProgram`), preserving the `NetsorT` fragment, pseudo-Lipschitz
nonlinearity regularity (from `HasPseudoLipschitzDerivNonlins`), and polynomial smoothness (from
`HasPolySmoothNonlins`), together with a concrete width-2 differentiation witness on
`twoStepNetsorT`.
-/

public section

noncomputable section

open scoped Matrix

namespace NeuralNetwork

/-! ### 1. Public Reverse-Mode Backpropagation Builders -/

section Builders

/-- Bundled backpropagation extension of `P` tracking the adjoint index for every vector/scalar. -/
structure BackpropProgram (P : NexorTProgram) where
  /-- Extended program containing forward and adjoint computations. -/ prog : NexorTProgram
  /-- Index of vector adjoint for each output vector. -/ dVec : Fin P.outVecs → Fin prog.outVecs
  /-- Index of scalar adjoint for each output scalar. -/
  dScalar : Fin P.outScalars → Fin prog.outScalars

/-- Backpropagation tail `d^{target} P` starting at extended register counts `(curNv, curNs)`. -/
structure BackpropTail (P : NexorTProgram) (curNv curNs : ℕ) where
  /-- Final vector register count. -/ nv : ℕ
  /-- Final scalar register count. -/ ns : ℕ
  /-- Vector count monotonicity. -/ hnv : curNv ≤ nv
  /-- Scalar count monotonicity. -/ hns : curNs ≤ ns
  /-- Appended reverse-mode instructions. -/
  body : NexorTBody P.header.numInitMats curNv curNs nv ns
  /-- Adjoint vector index for each output vector of `P`. -/ dVec : Fin P.outVecs → Fin nv
  /-- Adjoint scalar index for each output scalar of `P`. -/ dScalar : Fin P.outScalars → Fin ns

/-- Output of initializing `k` vector adjoint registers starting at `(curNv, curNs)`. -/
structure BackpropInitVecsResult (numMats curNv curNs k : ℕ) where
  /-- Final vector register count. -/ nv : ℕ
  /-- Vector count monotonicity. -/ hnv : curNv ≤ nv
  /-- Initialization instruction body. -/ body : NexorTBody numMats curNv curNs nv curNs
  /-- Initialized adjoint vector indices. -/ dVec : Fin k → Fin nv

/-- Initialize `k` vector adjoints to `1` at `tgt` and `0` elsewhere. -/
def backpropInitVecs (numMats curNv curNs nv : ℕ) (tgt : Fin nv) :
    (k : ℕ) → k ≤ nv → BackpropInitVecsResult numMats curNv curNs k
  | 0, _ => ⟨curNv, le_rfl, .nil, Fin.elim0⟩
  | k + 1, hk =>
      let p := backpropInitVecs numMats curNv curNs nv tgt k (Nat.le_of_succ_le hk)
      ⟨p.nv + 1, Nat.le_succ_of_le p.hnv,
        p.body.append (.outerNonlin 0 (fun _ _ ↦ if (⟨k, hk⟩ : Fin nv) = tgt then 1 else 0) .nil),
        Fin.snoc (fun i ↦ (p.dVec i).castSucc) ⟨p.nv, Nat.lt_succ_self _⟩⟩

@[simp] theorem backpropInitVecs_zero (numMats curNv curNs nv : ℕ) (tgt : Fin nv) :
    backpropInitVecs numMats curNv curNs nv tgt 0 (Nat.zero_le _) =
      ⟨curNv, le_rfl, .nil, Fin.elim0⟩ := by rfl

@[simp] theorem backpropInitVecs_succ (numMats curNv curNs nv : ℕ) (tgt : Fin nv) (k : ℕ)
    (hk : k + 1 ≤ nv) :
    backpropInitVecs numMats curNv curNs nv tgt (k + 1) hk =
      let p := backpropInitVecs numMats curNv curNs nv tgt k (Nat.le_of_succ_le hk)
      ⟨p.nv + 1, Nat.le_succ_of_le p.hnv,
        p.body.append (.outerNonlin 0 (fun _ _ ↦ if (⟨k, hk⟩ : Fin nv) = tgt then 1 else 0) .nil),
        Fin.snoc (fun i ↦ (p.dVec i).castSucc) ⟨p.nv, Nat.lt_succ_self _⟩⟩ := by rfl

/-- Output of initializing `k` scalar adjoint registers starting at `(curNv, curNs)`. -/
structure BackpropInitScalarsResult (numMats curNv curNs k : ℕ) where
  /-- Final vector register count. -/ nv : ℕ
  /-- Final scalar register count. -/ ns : ℕ
  /-- Vector count monotonicity. -/ hnv : curNv ≤ nv
  /-- Scalar count monotonicity. -/ hns : curNs ≤ ns
  /-- Initialization instruction body. -/ body : NexorTBody numMats curNv curNs nv ns
  /-- Initialized adjoint scalar indices. -/ dScalar : Fin k → Fin ns

/-- Initialize `k` zero scalar adjoints via constant `0` vector + `avg`. -/
def backpropInitScalars (numMats : ℕ) :
    (k curNv curNs : ℕ) → BackpropInitScalarsResult numMats curNv curNs k
  | 0, curNv, curNs => ⟨curNv, curNs, le_rfl, le_rfl, .nil, Fin.elim0⟩
  | k + 1, curNv, curNs =>
      let p := backpropInitScalars numMats k curNv curNs
      let st : NexorTBody numMats p.nv p.ns (p.nv + 1) (p.ns + 1) :=
        .outerNonlin 0 (fun _ _ ↦ 0) (.avg ⟨p.nv, Nat.lt_succ_self _⟩ .nil)
      ⟨p.nv + 1, p.ns + 1, Nat.le_succ_of_le p.hnv, Nat.le_succ_of_le p.hns, p.body.append st,
        Fin.snoc (fun i ↦ (p.dScalar i).castSucc) ⟨p.ns, Nat.lt_succ_self _⟩⟩

@[simp] theorem backpropInitScalars_zero (numMats curNv curNs : ℕ) :
    backpropInitScalars numMats 0 curNv curNs = ⟨curNv, curNs, le_rfl, le_rfl, .nil, Fin.elim0⟩ :=
  by rfl

@[simp] theorem backpropInitScalars_succ (numMats k curNv curNs : ℕ) :
    backpropInitScalars numMats (k + 1) curNv curNs =
      let p := backpropInitScalars numMats k curNv curNs
      let st : NexorTBody numMats p.nv p.ns (p.nv + 1) (p.ns + 1) :=
        .outerNonlin 0 (fun _ _ ↦ 0) (.avg ⟨p.nv, Nat.lt_succ_self _⟩ .nil)
      ⟨p.nv + 1, p.ns + 1, Nat.le_succ_of_le p.hnv, Nat.le_succ_of_le p.hns, p.body.append st,
        Fin.snoc (fun i ↦ (p.dScalar i).castSucc) ⟨p.ns, Nat.lt_succ_self _⟩⟩ := by rfl

/-- Output of backpropagating an `outerNonlin` instruction into vector adjoints. -/
structure BackpropOuterVecsResult (numMats curNv curNs origNv : ℕ) where
  /-- Final vector register count. -/ nv : ℕ
  /-- Vector count monotonicity. -/ hnv : curNv ≤ nv
  /-- Appended reverse-mode vector update instructions. -/
  body : NexorTBody numMats curNv curNs nv curNs
  /-- Updated adjoint vector indices. -/ dVec : Fin origNv → Fin nv

/-- Backpropagate an `outerNonlin` instruction into vector adjoints `0, ..., k - 1`. -/
def backpropOuterVecs {numMats nv ns order : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) :
    (k : ℕ) → k ≤ nv → ∀ {curNv curNs : ℕ}, (Fin nv → Fin curNv) → (Fin ns → Fin curNs) →
      Fin curNv → (Fin nv → Fin curNv) → BackpropOuterVecsResult numMats curNv curNs nv
  | 0, _, curNv, _, _, _, _, dVec => ⟨curNv, le_rfl, .nil, dVec⟩
  | k + 1, hk, curNv, _, fwdV, fwdS, dyIdx, dVec =>
      let u : Fin nv := ⟨k, hk⟩
      let sψ : (Fin (order + 1) → Fin curNv → ℝ) → (Fin _ → ℝ) → ℝ := fun rows sc ↦
        rows 0 (dVec u) + ∑ i : Fin (order + 1),
          rows (if _ : i.1 = 0 then 0 else ⟨1, by have := i.isLt; omega⟩) dyIdx *
            fderiv ℝ (fun v ↦ ψ v fun c ↦ sc (fwdS c))
              (Fin.insertNth i (fun v ↦ rows 0 (fwdV v)) (fun p v ↦ rows p.succ (fwdV v)))
              (Pi.single i (Pi.single u 1))
      let t := backpropOuterVecs ψ k (Nat.le_of_succ_le hk) (fun v ↦ (fwdV v).castSucc) fwdS
        dyIdx.castSucc (Function.update (fun v ↦ (dVec v).castSucc) u ⟨curNv, Nat.lt_succ_self _⟩)
      ⟨t.nv, le_trans (Nat.le_succ curNv) t.hnv,
        (NexorTBody.outerNonlin order sψ .nil).append t.body, t.dVec⟩

@[simp] theorem backpropOuterVecs_zero {numMats nv ns order curNv curNs : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) (fwdV : Fin nv → Fin curNv)
    (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dVec : Fin nv → Fin curNv) :
    backpropOuterVecs (numMats := numMats) ψ 0 (Nat.zero_le _) fwdV fwdS dyIdx dVec =
      ⟨curNv, le_rfl, .nil, dVec⟩ := by rfl

@[simp] theorem backpropOuterVecs_succ {numMats nv ns order curNv curNs : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) (k : ℕ) (hk : k + 1 ≤ nv)
    (fwdV : Fin nv → Fin curNv) (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv)
    (dVec : Fin nv → Fin curNv) :
    backpropOuterVecs (numMats := numMats) ψ (k + 1) hk fwdV fwdS dyIdx dVec =
      let u : Fin nv := ⟨k, hk⟩
      let sψ : (Fin (order + 1) → Fin curNv → ℝ) → (Fin curNs → ℝ) → ℝ := fun rows sc ↦
        rows 0 (dVec u) + ∑ i : Fin (order + 1),
          rows (if _ : i.1 = 0 then 0 else ⟨1, by have := i.isLt; omega⟩) dyIdx *
            fderiv ℝ (fun v ↦ ψ v fun c ↦ sc (fwdS c))
              (Fin.insertNth i (fun v ↦ rows 0 (fwdV v)) (fun p v ↦ rows p.succ (fwdV v)))
              (Pi.single i (Pi.single u 1))
      let t := backpropOuterVecs ψ k (Nat.le_of_succ_le hk) (fun v ↦ (fwdV v).castSucc) fwdS
        dyIdx.castSucc (Function.update (fun v ↦ (dVec v).castSucc) u ⟨curNv, Nat.lt_succ_self _⟩)
      ⟨t.nv, le_trans (Nat.le_succ curNv) t.hnv,
        (NexorTBody.outerNonlin order sψ .nil).append t.body, t.dVec⟩ := by rfl

/-- Output of backpropagating an `outerNonlin` instruction into scalar adjoints. -/
structure BackpropOuterScalarsResult (numMats curNv curNs origNs : ℕ) where
  /-- Final vector register count. -/ nv : ℕ
  /-- Final scalar register count. -/ ns : ℕ
  /-- Vector count monotonicity. -/ hnv : curNv ≤ nv
  /-- Scalar count monotonicity. -/ hns : curNs ≤ ns
  /-- Appended reverse-mode scalar update instructions. -/
  body : NexorTBody numMats curNv curNs nv ns
  /-- Updated adjoint scalar indices. -/ dScalar : Fin origNs → Fin ns

/-- Backpropagate an `outerNonlin` instruction into scalar adjoints `0, ..., k - 1`. -/
def backpropOuterScalars {numMats nv ns order : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) :
    (k : ℕ) → k ≤ ns → ∀ {curNv curNs : ℕ}, (Fin nv → Fin curNv) → (Fin ns → Fin curNs) →
      Fin curNv → (Fin ns → Fin curNs) → BackpropOuterScalarsResult numMats curNv curNs ns
  | 0, _, curNv, curNs, _, _, _, dSc => ⟨curNv, curNs, le_rfl, le_rfl, .nil, dSc⟩
  | k + 1, hk, curNv, curNs, fwdV, fwdS, dyIdx, dSc =>
      let c : Fin ns := ⟨k, hk⟩
      let sψ : (Fin (order + 1) → Fin curNv → ℝ) → (Fin curNs → ℝ) → ℝ := fun rows sc ↦
        rows 0 dyIdx * fderiv ℝ (fun sc' ↦ ψ (fun j v ↦ rows j (fwdV v)) sc')
          (fun j ↦ sc (fwdS j)) (Pi.single c 1)
      let addB : NexorTBody numMats curNv curNs (curNv + 2) (curNs + 2) := .outerNonlin order sψ
        (.avg ⟨curNv, Nat.lt_succ_self _⟩ (.outerNonlin 0 (fun _ sc ↦ sc (dSc c).castSucc +
          sc ⟨curNs, Nat.lt_succ_self _⟩) (.avg ⟨curNv + 1, Nat.lt_succ_self _⟩ .nil)))
      let t := backpropOuterScalars ψ k (Nat.le_of_succ_le hk)
        (fun v ↦ (fwdV v).castSucc.castSucc) (fun j ↦ (fwdS j).castSucc.castSucc)
        dyIdx.castSucc.castSucc
        (Function.update (fun j ↦ (dSc j).castSucc.castSucc) c ⟨curNs + 1, Nat.lt_succ_self _⟩)
      ⟨t.nv, t.ns, le_trans (Nat.le_add_right curNv 2) t.hnv,
        le_trans (Nat.le_add_right curNs 2) t.hns, addB.append t.body, t.dScalar⟩

@[simp] theorem backpropOuterScalars_zero {numMats nv ns order curNv curNs : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) (fwdV : Fin nv → Fin curNv)
    (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dSc : Fin ns → Fin curNs) :
    backpropOuterScalars (numMats := numMats) ψ 0 (Nat.zero_le _) fwdV fwdS dyIdx dSc =
      ⟨curNv, curNs, le_rfl, le_rfl, .nil, dSc⟩ := by rfl

@[simp] theorem backpropOuterScalars_succ {numMats nv ns order curNv curNs : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) (k : ℕ) (hk : k + 1 ≤ ns)
    (fwdV : Fin nv → Fin curNv) (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv)
    (dSc : Fin ns → Fin curNs) :
    backpropOuterScalars (numMats := numMats) ψ (k + 1) hk fwdV fwdS dyIdx dSc =
      let c : Fin ns := ⟨k, hk⟩
      let sψ : (Fin (order + 1) → Fin curNv → ℝ) → (Fin curNs → ℝ) → ℝ := fun rows sc ↦
        rows 0 dyIdx * fderiv ℝ (fun sc' ↦ ψ (fun j v ↦ rows j (fwdV v)) sc')
          (fun j ↦ sc (fwdS j)) (Pi.single c 1)
      let addB : NexorTBody numMats curNv curNs (curNv + 2) (curNs + 2) := .outerNonlin order sψ
        (.avg ⟨curNv, Nat.lt_succ_self _⟩ (.outerNonlin 0 (fun _ sc ↦ sc (dSc c).castSucc +
          sc ⟨curNs, Nat.lt_succ_self _⟩) (.avg ⟨curNv + 1, Nat.lt_succ_self _⟩ .nil)))
      let t := backpropOuterScalars ψ k (Nat.le_of_succ_le hk)
        (fun v ↦ (fwdV v).castSucc.castSucc) (fun j ↦ (fwdS j).castSucc.castSucc)
        dyIdx.castSucc.castSucc
        (Function.update (fun j ↦ (dSc j).castSucc.castSucc) c ⟨curNs + 1, Nat.lt_succ_self _⟩)
      ⟨t.nv, t.ns, le_trans (Nat.le_add_right curNv 2) t.hnv,
        le_trans (Nat.le_add_right curNs 2) t.hns, addB.append t.body, t.dScalar⟩ := by rfl

/-- Output of reverse-mode differentiation of a `NexorTBody`. -/
structure BackpropBodyResult (numMats curNv curNs nv' ns' : ℕ) where
  /-- Final vector register count. -/ nv : ℕ
  /-- Final scalar register count. -/ ns : ℕ
  /-- Vector count monotonicity. -/ hnv : curNv ≤ nv
  /-- Scalar count monotonicity. -/ hns : curNs ≤ ns
  /-- Reverse-mode instruction body. -/ body : NexorTBody numMats curNv curNs nv ns
  /-- Final adjoint vector indices. -/ dVec : Fin nv' → Fin nv
  /-- Final adjoint scalar indices. -/ dScalar : Fin ns' → Fin ns

/-- Reverse-mode differentiation of a `NexorTBody` from initialized adjoint register maps. -/
def backpropBody {numMats nv ns nv' ns' : ℕ} :
    (b : NexorTBody numMats nv ns nv' ns') → ∀ {curNv curNs : ℕ},
      nv' ≤ curNv → ns' ≤ curNs → (Fin nv' → Fin curNv) → (Fin ns' → Fin curNs) →
      BackpropBodyResult numMats curNv curNs nv' ns'
  | .nil, curNv, curNs, _, _, dVec, dSc => ⟨curNv, curNs, le_rfl, le_rfl, .nil, dVec, dSc⟩
  | .avg vIdx rest, _, _, hnv, hns, dVec, dSc =>
      let t := backpropBody rest hnv hns dVec dSc
      let vTgt : Fin nv' := vIdx.castLE rest.nv_le
      ⟨t.nv + 1, t.ns, Nat.le_succ_of_le t.hnv, t.hns,
        t.body.append (.outerNonlin 0 (fun rows sc ↦
          rows 0 (t.dVec vTgt) + sc (t.dScalar ((Fin.last ns).castLE rest.ns_le))) .nil),
        Function.update (fun i ↦ (t.dVec i).castSucc) vTgt ⟨t.nv, Nat.lt_succ_self _⟩, t.dScalar⟩
  | .matMul tr mIdx vIdx rest, _, _, hnv, hns, dVec, dSc =>
      let t := backpropBody rest hnv hns dVec dSc
      let vTgt : Fin nv' := vIdx.castSucc.castLE rest.nv_le
      ⟨t.nv + 2, t.ns, le_trans t.hnv (Nat.le_add_right _ 2), t.hns,
        t.body.append (.matMul (!tr) mIdx (t.dVec ((Fin.last nv).castLE rest.nv_le))
          (.outerNonlin 0 (fun rows _ ↦ rows 0 (t.dVec vTgt).castSucc +
            rows 0 ⟨t.nv, Nat.lt_succ_self _⟩) .nil)),
        Function.update (fun i ↦ (t.dVec i).castSucc.castSucc) vTgt ⟨t.nv + 1, Nat.lt_succ_self _⟩,
        t.dScalar⟩
  | .outerNonlin _ ψ rest, _, _, hnv, hns, dVec, dSc =>
      let t := backpropBody rest hnv hns dVec dSc
      let fwdV : Fin nv → Fin t.nv :=
        fun v ↦ v.castSucc.castLE (le_trans rest.nv_le (le_trans hnv t.hnv))
      let fwdS : Fin ns → Fin t.ns := fun c ↦ c.castLE (le_trans rest.ns_le (le_trans hns t.hns))
      let dy : Fin t.nv := t.dVec ((Fin.last nv).castLE rest.nv_le)
      let vR := backpropOuterVecs ψ nv le_rfl fwdV fwdS dy
        (fun i ↦ t.dVec (i.castSucc.castLE rest.nv_le))
      let sR := backpropOuterScalars ψ ns le_rfl (fun v ↦ (fwdV v).castLE vR.hnv) fwdS
        (dy.castLE vR.hnv) (fun c ↦ t.dScalar (c.castLE rest.ns_le))
      ⟨sR.nv, sR.ns, le_trans t.hnv (le_trans vR.hnv sR.hnv), le_trans t.hns sR.hns,
        t.body.append (vR.body.append sR.body),
        fun w ↦ if hw : w.1 < nv then (vR.dVec ⟨w.1, hw⟩).castLE sR.hnv
          else ((t.dVec w).castLE vR.hnv).castLE sR.hnv,
        fun c ↦ if hc : c.1 < ns then sR.dScalar ⟨c.1, hc⟩
          else (t.dScalar c).castLE sR.hns⟩

@[simp] theorem backpropBody_nil {numMats nv ns curNv curNs : ℕ} (hnv : nv ≤ curNv)
    (hns : ns ≤ curNs) (dVec : Fin nv → Fin curNv) (dSc : Fin ns → Fin curNs) :
    backpropBody (NexorTBody.nil : NexorTBody numMats nv ns nv ns) hnv hns dVec dSc =
      ⟨curNv, curNs, le_rfl, le_rfl, .nil, dVec, dSc⟩ := by rfl

@[simp] theorem backpropBody_avg {numMats nv ns nv' ns' curNv curNs : ℕ} (vIdx : Fin nv)
    (rest : NexorTBody numMats nv (ns + 1) nv' ns') (hnv : nv' ≤ curNv) (hns : ns' ≤ curNs)
    (dVec : Fin nv' → Fin curNv) (dSc : Fin ns' → Fin curNs) :
    backpropBody (NexorTBody.avg vIdx rest) hnv hns dVec dSc =
      let t := backpropBody rest hnv hns dVec dSc
      let vTgt : Fin nv' := vIdx.castLE rest.nv_le
      ⟨t.nv + 1, t.ns, Nat.le_succ_of_le t.hnv, t.hns,
        t.body.append (.outerNonlin 0 (fun rows sc ↦
          rows 0 (t.dVec vTgt) + sc (t.dScalar ((Fin.last ns).castLE rest.ns_le))) .nil),
        Function.update (fun i ↦ (t.dVec i).castSucc) vTgt ⟨t.nv, Nat.lt_succ_self _⟩,
        t.dScalar⟩ := by rfl

@[simp] theorem backpropBody_matMul {numMats nv ns nv' ns' curNv curNs : ℕ} (tr : Bool)
    (mIdx : Fin numMats) (vIdx : Fin nv) (rest : NexorTBody numMats (nv + 1) ns nv' ns')
    (hnv : nv' ≤ curNv) (hns : ns' ≤ curNs) (dVec : Fin nv' → Fin curNv)
    (dSc : Fin ns' → Fin curNs) :
    backpropBody (NexorTBody.matMul tr mIdx vIdx rest) hnv hns dVec dSc =
      let t := backpropBody rest hnv hns dVec dSc
      let vTgt : Fin nv' := vIdx.castSucc.castLE rest.nv_le
      ⟨t.nv + 2, t.ns, le_trans t.hnv (Nat.le_add_right _ 2), t.hns,
        t.body.append (.matMul (!tr) mIdx (t.dVec ((Fin.last nv).castLE rest.nv_le))
          (.outerNonlin 0 (fun rows _ ↦ rows 0 (t.dVec vTgt).castSucc +
            rows 0 ⟨t.nv, Nat.lt_succ_self _⟩) .nil)),
        Function.update (fun i ↦ (t.dVec i).castSucc.castSucc) vTgt ⟨t.nv + 1, Nat.lt_succ_self _⟩,
        t.dScalar⟩ := by rfl

@[simp] theorem backpropBody_outerNonlin {numMats nv ns nv' ns' curNv curNs : ℕ} (order : ℕ)
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (rest : NexorTBody numMats (nv + 1) ns nv' ns') (hnv : nv' ≤ curNv) (hns : ns' ≤ curNs)
    (dVec : Fin nv' → Fin curNv) (dSc : Fin ns' → Fin curNs) :
    backpropBody (NexorTBody.outerNonlin order ψ rest) hnv hns dVec dSc =
      let t := backpropBody rest hnv hns dVec dSc
      let fwdV : Fin nv → Fin t.nv :=
        fun v ↦ v.castSucc.castLE (le_trans rest.nv_le (le_trans hnv t.hnv))
      let fwdS : Fin ns → Fin t.ns := fun c ↦ c.castLE (le_trans rest.ns_le (le_trans hns t.hns))
      let dy : Fin t.nv := t.dVec ((Fin.last nv).castLE rest.nv_le)
      let vR := backpropOuterVecs ψ nv le_rfl fwdV fwdS dy
        (fun i ↦ t.dVec (i.castSucc.castLE rest.nv_le))
      let sR := backpropOuterScalars ψ ns le_rfl (fun v ↦ (fwdV v).castLE vR.hnv) fwdS
        (dy.castLE vR.hnv) (fun c ↦ t.dScalar (c.castLE rest.ns_le))
      ⟨sR.nv, sR.ns, le_trans t.hnv (le_trans vR.hnv sR.hnv), le_trans t.hns sR.hns,
        t.body.append (vR.body.append sR.body),
        fun w ↦ if hw : w.1 < nv then (vR.dVec ⟨w.1, hw⟩).castLE sR.hnv
          else ((t.dVec w).castLE vR.hnv).castLE sR.hnv,
        fun c ↦ if hc : c.1 < ns then sR.dScalar ⟨c.1, hc⟩
          else (t.dScalar c).castLE sR.hns⟩ := by rfl

/-- Construct the backpropagation tail of `P` w.r.t. `target` from `(curNv, curNs)`. -/
def backpropTail (P : NexorTProgram) (target : Fin P.outVecs) (curNv curNs : ℕ)
    (hnv : P.outVecs ≤ curNv) (hns : P.outScalars ≤ curNs) : BackpropTail P curNv curNs :=
  let iV := backpropInitVecs P.header.numInitMats curNv curNs P.outVecs target P.outVecs le_rfl
  let iS := backpropInitScalars P.header.numInitMats P.outScalars iV.nv curNs
  let bB := backpropBody P.body (le_trans hnv (le_trans iV.hnv iS.hnv)) (le_trans hns iS.hns)
    (fun i ↦ (iV.dVec i).castLE iS.hnv) iS.dScalar
  ⟨bB.nv, bB.ns, le_trans iV.hnv (le_trans iS.hnv bB.hnv), le_trans iS.hns bB.hns,
    (iV.body.append iS.body).append bB.body, bB.dVec, bB.dScalar⟩

theorem backpropTail_def (P : NexorTProgram) (target : Fin P.outVecs) (curNv curNs : ℕ)
    (hnv : P.outVecs ≤ curNv) (hns : P.outScalars ≤ curNs) :
    backpropTail P target curNv curNs hnv hns =
      let iV := backpropInitVecs P.header.numInitMats curNv curNs P.outVecs target P.outVecs le_rfl
      let iS := backpropInitScalars P.header.numInitMats P.outScalars iV.nv curNs
      let bB := backpropBody P.body (le_trans hnv (le_trans iV.hnv iS.hnv)) (le_trans hns iS.hns)
        (fun i ↦ (iV.dVec i).castLE iS.hnv) iS.dScalar
      ⟨bB.nv, bB.ns, le_trans iV.hnv (le_trans iS.hnv bB.hnv), le_trans iS.hns bB.hns,
        (iV.body.append iS.body).append bB.body, bB.dVec, bB.dScalar⟩ := by rfl

/-- Construct the backpropagation program of `P` with respect to vector `target`. -/
@[expose] def backpropProgram (P : NexorTProgram) (target : Fin P.outVecs) : BackpropProgram P :=
  let t := backpropTail P target P.outVecs P.outScalars le_rfl le_rfl
  ⟨P.extend t.body, t.dVec, t.dScalar⟩

section
variable (P : NexorTProgram) (target : Fin P.outVecs)
@[simp] theorem backpropProgram_prog_header : (backpropProgram P target).prog.header = P.header :=
  rfl

@[simp] theorem backpropProgram_prog_outVecs : (backpropProgram P target).prog.outVecs =
    (backpropTail P target P.outVecs P.outScalars le_rfl le_rfl).nv := rfl

@[simp] theorem backpropProgram_prog_outScalars : (backpropProgram P target).prog.outScalars =
    (backpropTail P target P.outVecs P.outScalars le_rfl le_rfl).ns := rfl

@[simp] theorem backpropProgram_prog_body : (backpropProgram P target).prog.body =
    P.body.append (backpropTail P target P.outVecs P.outScalars le_rfl le_rfl).body := rfl

@[simp] theorem backpropProgram_dVec : (backpropProgram P target).dVec =
    (backpropTail P target P.outVecs P.outScalars le_rfl le_rfl).dVec := rfl

@[simp] theorem backpropProgram_dScalar : (backpropProgram P target).dScalar =
    (backpropTail P target P.outVecs P.outScalars le_rfl le_rfl).dScalar := rfl
end

end Builders

/-! ### 2. Prefix Preservation and `NetsorT` Closure -/

section PrefixAndNetsorT

/-- Evaluating a backpropagation tail preserves every previously computed vector and scalar. -/
theorem eval_backpropTail_prefix {n : ℕ} (P : NexorTProgram) (target : Fin P.outVecs)
    (curNv curNs : ℕ) (hnv : P.outVecs ≤ curNv) (hns : P.outScalars ≤ curNs)
    (mats : Fin P.header.numInitMats → Matrix (Fin n) (Fin n) ℝ)
    (st : NexorTExecState curNv curNs n) :
    let t := backpropTail P target curNv curNs hnv hns
    (∀ v : Fin curNv, (t.body.eval mats st).vecs (v.castLE t.hnv) = st.vecs v) ∧
    (∀ c : Fin curNs, (t.body.eval mats st).scalars (c.castLE t.hns) = st.scalars c) := by
  simpa using (backpropTail P target curNv curNs hnv hns).body.eval_prefix mats st

private lemma isNetsorTBody_backpropInitVecs (numMats curNv curNs nv : ℕ) (tgt : Fin nv)
    (k : ℕ) (hk : k ≤ nv) :
    IsNetsorTBody (backpropInitVecs numMats curNv curNs nv tgt k hk).body := by
  induction k with
  | zero => exact isNetsorTBody_nil
  | succ k ih =>
      exact .append (ih _) ((isNetsorTBody_outerNonlin _ _ _).mpr ⟨rfl, isNetsorTBody_nil⟩)

private lemma isNetsorTBody_backpropInitScalars (numMats k curNv curNs : ℕ) :
    IsNetsorTBody (backpropInitScalars numMats k curNv curNs).body := by
  induction k with
  | zero => exact isNetsorTBody_nil
  | succ k ih =>
      exact .append ih ((isNetsorTBody_outerNonlin _ _ _).mpr
        ⟨rfl, (isNetsorTBody_avg _ _).mpr isNetsorTBody_nil⟩)

private lemma isNetsorTBody_backpropOuterVecs {numMats nv ns order : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) (h0 : order = 0) :
    ∀ (k : ℕ) (hk : k ≤ nv) {curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
      (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dVec : Fin nv → Fin curNv),
      IsNetsorTBody (backpropOuterVecs (numMats := numMats) ψ k hk fwdV fwdS dyIdx dVec).body
  | 0, _, _, _, _, _, _, _ => isNetsorTBody_nil
  | k + 1, _, _, _, _, _, _, _ =>
      .append ((isNetsorTBody_outerNonlin _ _ _).mpr ⟨h0, isNetsorTBody_nil⟩)
        (isNetsorTBody_backpropOuterVecs ψ h0 k _ _ _ _ _)

private lemma isNetsorTBody_backpropOuterScalars {numMats nv ns order : ℕ}
    (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ) (h0 : order = 0) :
    ∀ (k : ℕ) (hk : k ≤ ns) {curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
      (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dSc : Fin ns → Fin curNs),
      IsNetsorTBody (backpropOuterScalars (numMats := numMats) ψ k hk fwdV fwdS dyIdx dSc).body
  | 0, _, _, _, _, _, _, _ => isNetsorTBody_nil
  | k + 1, _, _, _, _, _, _, _ =>
      .append ((isNetsorTBody_outerNonlin _ _ _).mpr ⟨h0,
        (isNetsorTBody_avg _ _).mpr ((isNetsorTBody_outerNonlin _ _ _).mpr
          ⟨rfl, (isNetsorTBody_avg _ _).mpr isNetsorTBody_nil⟩)⟩)
        (isNetsorTBody_backpropOuterScalars ψ h0 k _ _ _ _ _)

private lemma isNetsorTBody_backpropBody {numMats nv ns nv' ns' : ℕ}
    (b : NexorTBody numMats nv ns nv' ns') (hb : IsNetsorTBody b) :
    ∀ {curNv curNs : ℕ} (hnv : nv' ≤ curNv) (hns : ns' ≤ curNs)
      (dVec : Fin nv' → Fin curNv) (dSc : Fin ns' → Fin curNs),
      IsNetsorTBody (backpropBody b hnv hns dVec dSc).body := by
  induction b with
  | nil => intros; exact isNetsorTBody_nil
  | avg _ _ ih =>
      intro curNv curNs hnv hns dVec dSc
      exact .append (ih ((isNetsorTBody_avg _ _).mp hb) hnv hns dVec dSc)
        ((isNetsorTBody_outerNonlin _ _ _).mpr ⟨rfl, isNetsorTBody_nil⟩)
  | matMul _ _ _ _ ih =>
      intro curNv curNs hnv hns dVec dSc
      exact .append (ih ((isNetsorTBody_matMul _ _ _ _).mp hb) hnv hns dVec dSc)
        ((isNetsorTBody_matMul _ _ _ _).mpr
          ((isNetsorTBody_outerNonlin _ _ _).mpr ⟨rfl, isNetsorTBody_nil⟩))
  | outerNonlin order ψ rest ih =>
      intro curNv curNs hnv hns dVec dSc
      obtain ⟨h0, hrest⟩ := (isNetsorTBody_outerNonlin _ _ _).mp hb
      exact .append (ih hrest hnv hns dVec dSc)
        (.append (isNetsorTBody_backpropOuterVecs ψ h0 _ _ _ _ _ _)
          (isNetsorTBody_backpropOuterScalars ψ h0 _ _ _ _ _ _))

/-- Backpropagation tail of a `NetsorT` program lies in the `NetsorT` fragment. -/
theorem isNetsorTBody_backpropTail {P : NexorTProgram} (hP : IsNetsorT P)
    (target : Fin P.outVecs) (curNv curNs : ℕ) (hnv : P.outVecs ≤ curNv)
    (hns : P.outScalars ≤ curNs) :
    IsNetsorTBody (backpropTail P target curNv curNs hnv hns).body := by
  rw [backpropTail_def]
  rw [isNetsorT_def] at hP
  exact .append (.append (isNetsorTBody_backpropInitVecs _ _ _ _ _ _ _)
    (isNetsorTBody_backpropInitScalars _ _ _ _))
    (isNetsorTBody_backpropBody P.body hP _ _ _ _)

/-- Backpropagation program of a `NetsorT` program lies in the `NetsorT` fragment. -/
theorem isNetsorT_backpropProgram {P : NexorTProgram} (hP : IsNetsorT P) (target : Fin P.outVecs) :
    IsNetsorT (backpropProgram P target).prog := by
  rw [backpropProgram]; exact hP.of_append (isNetsorTBody_backpropTail hP target _ _ le_rfl le_rfl)

end PrefixAndNetsorT

/-! ### 3. Regularity Preservation (`HasPseudoLipschitzNonlins` and `HasPolySmoothNonlins`) -/

section Regularity

private lemma fderiv_uncurry_inl {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E₁ → E₂ → F} (hψ : Differentiable ℝ (Function.uncurry ψ)) (x : E₁) (y : E₂) (dx : E₁) :
    fderiv ℝ (fun v ↦ ψ v y) x dx =
      fderiv ℝ (Function.uncurry ψ) (x, y) (dx, 0) := by
  let g : E₁ → E₁ × E₂ := fun v ↦ (v, y)
  have hg : HasFDerivAt g (ContinuousLinearMap.inl ℝ E₁ E₂) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hf : HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) (x, y)) (g x) :=
    (hψ (x, y)).hasFDerivAt
  have hcomp : HasFDerivAt (fun v ↦ ψ v y)
      ((fderiv ℝ (Function.uncurry ψ) (x, y)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) x :=
    hf.comp x hg
  rw [hcomp.fderiv]; rfl

private lemma fderiv_uncurry_inr {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E₁ → E₂ → F} (hψ : Differentiable ℝ (Function.uncurry ψ)) (x : E₁) (y : E₂) (dy : E₂) :
    fderiv ℝ (fun w ↦ ψ x w) y dy =
      fderiv ℝ (Function.uncurry ψ) (x, y) (0, dy) := by
  let g : E₂ → E₁ × E₂ := fun w ↦ (x, w)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ E₁ E₂) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hf : HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) (x, y)) (g y) :=
    (hψ (x, y)).hasFDerivAt
  have hcomp : HasFDerivAt (fun w ↦ ψ x w)
      ((fderiv ℝ (Function.uncurry ψ) (x, y)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) y :=
    hf.comp y hg
  rw [hcomp.fderiv]; rfl

private def rowsCoordCLM {order curNv curNs : ℕ} (p : Fin (order + 1)) (v : Fin curNv) :
    ((Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ)) →L[ℝ] ℝ :=
  let prV : (Fin curNv → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) v
  let prP : (Fin (order + 1) → Fin curNv → ℝ) →L[ℝ] (Fin curNv → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) p
  prV.comp (prP.comp (ContinuousLinearMap.fst ℝ (Fin (order + 1) → Fin curNv → ℝ) (Fin curNs → ℝ)))

private def scalarCoordCLM {order curNv curNs : ℕ} (c : Fin curNs) :
    ((Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ)) →L[ℝ] ℝ :=
  let prC : (Fin curNs → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) c
  prC.comp (ContinuousLinearMap.snd ℝ (Fin (order + 1) → Fin curNv → ℝ) (Fin curNs → ℝ))

private def outerVecArgCLM {order nv ns curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
    (fwdS : Fin ns → Fin curNs) (i : Fin (order + 1)) :
    ((Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ)) →L[ℝ]
      (Fin (order + 1) → Fin nv → ℝ) × (Fin ns → ℝ) :=
  (ContinuousLinearMap.pi fun j : Fin (order + 1) ↦
      ContinuousLinearMap.pi fun v : Fin nv ↦
        if hj : j = i then rowsCoordCLM 0 (fwdV v)
        else
          let p : Fin order :=
            if hlt : j < i then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩
          rowsCoordCLM p.succ (fwdV v)).prod
    (ContinuousLinearMap.pi fun c ↦ scalarCoordCLM (fwdS c))

private lemma outerVecArgCLM_apply {order nv ns curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
    (fwdS : Fin ns → Fin curNs) (i : Fin (order + 1))
    (z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ)) :
    outerVecArgCLM fwdV fwdS i z =
      (Fin.insertNth i (fun v ↦ z.1 0 (fwdV v)) (fun p v ↦ z.1 p.succ (fwdV v)),
        fun c ↦ z.2 (fwdS c)) := by
  apply Prod.ext
  · funext j v
    dsimp only [outerVecArgCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    by_cases hj : j = i
    · subst hj; simp [rowsCoordCLM]
    · simp only [hj, ↓reduceDIte]
      by_cases hlt : j < i
      · simp only [hlt, ↓reduceDIte]
        have hlt' : (⟨j.1, by omega⟩ : Fin order).castSucc < i := hlt
        have hsucc : Fin.succAbove i ⟨j.1, by omega⟩ = j := by
          ext; simp only [Fin.succAbove, hlt', ↓reduceIte, Fin.val_castSucc]
        conv_rhs => rw [← hsucc, Fin.insertNth_apply_succAbove]
        rfl
      · simp only [hlt, ↓reduceDIte]
        have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hj)
        have hsucc : Fin.succAbove i ⟨j.1 - 1, by omega⟩ = j := by
          ext
          have hnotlt : ¬ (⟨j.1 - 1, by omega⟩ : Fin order).castSucc < i := by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega
          simp only [Fin.succAbove, hnotlt, ↓reduceIte, Fin.val_succ]
          omega
        conv_rhs => rw [← hsucc, Fin.insertNth_apply_succAbove]
        rfl
  · funext c; rfl

private def outerScalarArgCLM {order nv ns curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
    (fwdS : Fin ns → Fin curNs) :
    ((Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ)) →L[ℝ]
      (Fin (order + 1) → Fin nv → ℝ) × (Fin ns → ℝ) :=
  (ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.pi fun v ↦ rowsCoordCLM j (fwdV v)).prod
    (ContinuousLinearMap.pi fun c ↦ scalarCoordCLM (fwdS c))

private lemma outerScalarArgCLM_apply {order nv ns curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
    (fwdS : Fin ns → Fin curNs) (z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ)) :
    outerScalarArgCLM fwdV fwdS z =
      (fun j v ↦ z.1 j (fwdV v), fun c ↦ z.2 (fwdS c)) := by
  rfl

private lemma hasPseudoLipschitzNonlins_backpropInitVecs (numMats curNv curNs nv : ℕ)
    (tgt : Fin nv) (k : ℕ) (hk : k ≤ nv) :
    (backpropInitVecs numMats curNv curNs nv tgt k hk).body.HasPseudoLipschitzNonlins := by
  induction k with
  | zero => exact NexorTBody.hasPseudoLipschitzNonlins_nil
  | succ k ih =>
      exact (ih _).append ((NexorTBody.hasPseudoLipschitzNonlins_outerNonlin _ _ _).mpr
        ⟨MeasureTheory.isPseudoLipschitzFiniteOrder_const _,
          NexorTBody.hasPseudoLipschitzNonlins_nil⟩)

private lemma hasPseudoLipschitzNonlins_backpropInitScalars (numMats k curNv curNs : ℕ) :
    (backpropInitScalars numMats k curNv curNs).body.HasPseudoLipschitzNonlins := by
  induction k with
  | zero => exact NexorTBody.hasPseudoLipschitzNonlins_nil
  | succ k ih =>
      exact ih.append ((NexorTBody.hasPseudoLipschitzNonlins_outerNonlin _ _ _).mpr
        ⟨MeasureTheory.isPseudoLipschitzFiniteOrder_const _,
          (NexorTBody.hasPseudoLipschitzNonlins_avg _ _).mpr
            NexorTBody.hasPseudoLipschitzNonlins_nil⟩)

private lemma hasPseudoLipschitzNonlins_backpropOuterVecs {numMats nv ns order : ℕ}
    {ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ}
    (hdiff : Differentiable ℝ (Function.uncurry ψ))
    (hdf : MeasureTheory.IsPseudoLipschitzFiniteOrder (fderiv ℝ (Function.uncurry ψ))) :
    ∀ (k : ℕ) (hk : k ≤ nv) {curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
      (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dVec : Fin nv → Fin curNv),
      NexorTBody.HasPseudoLipschitzNonlins
        (backpropOuterVecs (numMats := numMats) ψ k hk fwdV fwdS dyIdx dVec).body
  | 0, _, _, _, _, _, _, _ => NexorTBody.hasPseudoLipschitzNonlins_nil
  | k + 1, hk, curNv, curNs, fwdV, fwdS, dyIdx, dVec => by
      refine .append ((NexorTBody.hasPseudoLipschitzNonlins_outerNonlin _ _ _).mpr
        ⟨?_, NexorTBody.hasPseudoLipschitzNonlins_nil⟩)
        (hasPseudoLipschitzNonlins_backpropOuterVecs hdiff hdf k _ _ _ _ _)
      let u : Fin nv := ⟨k, hk⟩
      have hfst : MeasureTheory.IsPseudoLipschitzFiniteOrder
          (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦ z.1 0 (dVec u)) :=
        MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
          (rowsCoordCLM (order := order) (curNs := curNs) 0 (dVec u))
      refine hfst.add
        (MeasureTheory.IsPseudoLipschitzFiniteOrder.finsetSum Finset.univ fun i _ ↦ ?_)
      let rowIdx : Fin (order + 1) := if _ : i.1 = 0 then 0 else ⟨1, by have := i.isLt; omega⟩
      have hdy : MeasureTheory.IsPseudoLipschitzFiniteOrder
          (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦ z.1 rowIdx dyIdx) :=
        MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
          (rowsCoordCLM (order := order) (curNs := curNs) rowIdx dyIdx)
      let ev : (((Fin (order + 1) → Fin nv → ℝ) × (Fin ns → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ((Pi.single i (Pi.single u 1), 0))
      have hpart : MeasureTheory.IsPseudoLipschitzFiniteOrder
          (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
            fderiv ℝ (fun v ↦ ψ v fun c ↦ z.2 (fwdS c))
              (Fin.insertNth i (fun v ↦ z.1 0 (fwdV v)) (fun p v ↦ z.1 p.succ (fwdV v)))
              (Pi.single i (Pi.single u 1))) := by
        have hcomp : MeasureTheory.IsPseudoLipschitzFiniteOrder
            (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
              ev (fderiv ℝ (Function.uncurry ψ) (outerVecArgCLM fwdV fwdS i z))) :=
          (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder ev).comp
            (hdf.comp (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
              (outerVecArgCLM fwdV fwdS i)))
        refine hcomp.congr fun z ↦ ?_
        rw [fderiv_uncurry_inl hdiff, outerVecArgCLM_apply]; rfl
      exact hdy.mul hpart

private lemma hasPseudoLipschitzNonlins_backpropOuterScalars {numMats nv ns order : ℕ}
    {ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ}
    (hdiff : Differentiable ℝ (Function.uncurry ψ))
    (hdf : MeasureTheory.IsPseudoLipschitzFiniteOrder (fderiv ℝ (Function.uncurry ψ))) :
    ∀ (k : ℕ) (hk : k ≤ ns) {curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
      (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dSc : Fin ns → Fin curNs),
      NexorTBody.HasPseudoLipschitzNonlins
        (backpropOuterScalars (numMats := numMats) ψ k hk fwdV fwdS dyIdx dSc).body
  | 0, _, _, _, _, _, _, _ => NexorTBody.hasPseudoLipschitzNonlins_nil
  | k + 1, hk, curNv, curNs, fwdV, fwdS, dyIdx, dSc => by
      refine .append ((NexorTBody.hasPseudoLipschitzNonlins_outerNonlin _ _ _).mpr ⟨?_,
        (NexorTBody.hasPseudoLipschitzNonlins_avg _ _).mpr
          ((NexorTBody.hasPseudoLipschitzNonlins_outerNonlin _ _ _).mpr ⟨?_,
            (NexorTBody.hasPseudoLipschitzNonlins_avg _ _).mpr
              NexorTBody.hasPseudoLipschitzNonlins_nil⟩)⟩)
        (hasPseudoLipschitzNonlins_backpropOuterScalars hdiff hdf k _ _ _ _ _)
      · let c : Fin ns := ⟨k, hk⟩
        have hdy : MeasureTheory.IsPseudoLipschitzFiniteOrder
            (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦ z.1 0 dyIdx) :=
          MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
            (rowsCoordCLM (order := order) (curNs := curNs) 0 dyIdx)
        let ev : (((Fin (order + 1) → Fin nv → ℝ) × (Fin ns → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ ((0, Pi.single c 1))
        have hpart : MeasureTheory.IsPseudoLipschitzFiniteOrder
            (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
              fderiv ℝ (fun sc' ↦ ψ (fun j v ↦ z.1 j (fwdV v)) sc')
                (fun j ↦ z.2 (fwdS j)) (Pi.single c 1)) := by
          have hcomp : MeasureTheory.IsPseudoLipschitzFiniteOrder
              (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
                ev (fderiv ℝ (Function.uncurry ψ) (outerScalarArgCLM fwdV fwdS z))) :=
            (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder ev).comp
              (hdf.comp (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
                (outerScalarArgCLM fwdV fwdS)))
          refine hcomp.congr fun z ↦ ?_
          rw [fderiv_uncurry_inr hdiff, outerScalarArgCLM_apply]; rfl
        exact hdy.mul hpart
      · exact (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
          (scalarCoordCLM (order := 0) (curNv := curNv + 1) (dSc ⟨k, hk⟩).castSucc)).add
            (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
              (scalarCoordCLM (order := 0) (curNv := curNv + 1) ⟨curNs, Nat.lt_succ_self _⟩))

private lemma hasPseudoLipschitzNonlins_backpropBody {numMats nv ns nv' ns' : ℕ}
    (b : NexorTBody numMats nv ns nv' ns') (hb : b.HasPseudoLipschitzDerivNonlins) :
    ∀ {curNv curNs : ℕ} (hnv : nv' ≤ curNv) (hns : ns' ≤ curNs)
      (dVec : Fin nv' → Fin curNv) (dSc : Fin ns' → Fin curNs),
      (backpropBody b hnv hns dVec dSc).body.HasPseudoLipschitzNonlins := by
  induction b with
  | nil => intros; exact NexorTBody.hasPseudoLipschitzNonlins_nil
  | avg vIdx rest ih =>
      intro curNv curNs hnv hns dVec dSc
      refine (ih ((NexorTBody.hasPseudoLipschitzDerivNonlins_avg _ _).mp hb)
        hnv hns dVec dSc).append
        ((NexorTBody.hasPseudoLipschitzNonlins_outerNonlin _ _ _).mpr
          ⟨?_, NexorTBody.hasPseudoLipschitzNonlins_nil⟩)
      exact (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
        (rowsCoordCLM 0 _)).add
        (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder (scalarCoordCLM _))
  | matMul tr mIdx vIdx rest ih =>
      intro curNv curNs hnv hns dVec dSc
      refine (ih ((NexorTBody.hasPseudoLipschitzDerivNonlins_matMul _ _ _ _).mp hb)
        hnv hns dVec dSc).append
        ((NexorTBody.hasPseudoLipschitzNonlins_matMul _ _ _ _).mpr
          ((NexorTBody.hasPseudoLipschitzNonlins_outerNonlin _ _ _).mpr
            ⟨?_, NexorTBody.hasPseudoLipschitzNonlins_nil⟩))
      exact (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder
        (rowsCoordCLM 0 _)).add
        (MeasureTheory.ContinuousLinearMap.isPseudoLipschitzFiniteOrder (rowsCoordCLM 0 _))
  | outerNonlin order ψ rest ih =>
      intro curNv curNs hnv hns dVec dSc
      obtain ⟨hdiff, hdf, hrest⟩ :=
        (NexorTBody.hasPseudoLipschitzDerivNonlins_outerNonlin _ _ _).mp hb
      exact (ih hrest hnv hns dVec dSc).append
        ((hasPseudoLipschitzNonlins_backpropOuterVecs hdiff hdf _ _ _ _ _ _).append
          (hasPseudoLipschitzNonlins_backpropOuterScalars hdiff hdf _ _ _ _ _ _))

/-- If `P.body` has differentiable nonlinearities with pseudo-Lipschitz Fréchet derivatives,
then every nonlinearity in `backpropTail P ...` is pseudo-Lipschitz. -/
theorem hasPseudoLipschitzNonlins_backpropTail {P : NexorTProgram}
    (hP : P.body.HasPseudoLipschitzDerivNonlins) (target : Fin P.outVecs) (curNv curNs : ℕ)
    (hnv : P.outVecs ≤ curNv) (hns : P.outScalars ≤ curNs) :
    (backpropTail P target curNv curNs hnv hns).body.HasPseudoLipschitzNonlins := by
  rw [backpropTail_def]
  exact ((hasPseudoLipschitzNonlins_backpropInitVecs _ _ _ _ _ _ _).append
    (hasPseudoLipschitzNonlins_backpropInitScalars _ _ _ _)).append
    (hasPseudoLipschitzNonlins_backpropBody P.body hP _ _ _ _)

/-- If `P.body` has differentiable nonlinearities with pseudo-Lipschitz Fréchet derivatives,
then `backpropProgram P target` has pseudo-Lipschitz nonlinearities. -/
theorem hasPseudoLipschitzNonlins_backpropProgram {P : NexorTProgram}
    (hP : P.body.HasPseudoLipschitzDerivNonlins) (target : Fin P.outVecs) :
    (backpropProgram P target).prog.body.HasPseudoLipschitzNonlins := by
  rw [backpropProgram_prog_body]
  exact hP.hasPseudoLipschitzNonlins.append
    (hasPseudoLipschitzNonlins_backpropTail hP target _ _ le_rfl le_rfl)

private lemma hasPolySmoothNonlins_backpropInitVecs (numMats curNv curNs nv : ℕ) (tgt : Fin nv)
    (k : ℕ) (hk : k ≤ nv) :
    (backpropInitVecs numMats curNv curNs nv tgt k hk).body.HasPolySmoothNonlins := by
  induction k with
  | zero => exact NexorTBody.hasPolySmoothNonlins_nil
  | succ k ih =>
      exact (ih _).append ((NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mpr
        ⟨IsPolySmooth.const _, NexorTBody.hasPolySmoothNonlins_nil⟩)

private lemma hasPolySmoothNonlins_backpropInitScalars (numMats k curNv curNs : ℕ) :
    (backpropInitScalars numMats k curNv curNs).body.HasPolySmoothNonlins := by
  induction k with
  | zero => exact NexorTBody.hasPolySmoothNonlins_nil
  | succ k ih =>
      exact ih.append ((NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mpr
        ⟨IsPolySmooth.const _,
          (NexorTBody.hasPolySmoothNonlins_avg _ _).mpr NexorTBody.hasPolySmoothNonlins_nil⟩)

private lemma hasPolySmoothNonlins_backpropOuterVecs {numMats nv ns order : ℕ}
    {ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ}
    (hψ : IsPolySmooth (Function.uncurry ψ)) :
    ∀ (k : ℕ) (hk : k ≤ nv) {curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
      (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dVec : Fin nv → Fin curNv),
      NexorTBody.HasPolySmoothNonlins
        (backpropOuterVecs (numMats := numMats) ψ k hk fwdV fwdS dyIdx dVec).body
  | 0, _, _, _, _, _, _, _ => NexorTBody.hasPolySmoothNonlins_nil
  | k + 1, hk, curNv, curNs, fwdV, fwdS, dyIdx, dVec => by
      refine .append ((NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mpr
        ⟨?_, NexorTBody.hasPolySmoothNonlins_nil⟩)
        (hasPolySmoothNonlins_backpropOuterVecs hψ k _ _ _ _ _)
      let u : Fin nv := ⟨k, hk⟩
      have hfst : IsPolySmooth
          (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦ z.1 0 (dVec u)) :=
        IsPolySmooth.clm (rowsCoordCLM (order := order) (curNs := curNs) 0 (dVec u))
      refine hfst.add (IsPolySmooth.finsetSum Finset.univ fun i _ ↦ ?_)
      let rowIdx : Fin (order + 1) := if _ : i.1 = 0 then 0 else ⟨1, by have := i.isLt; omega⟩
      have hdy : IsPolySmooth
          (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦ z.1 rowIdx dyIdx) :=
        IsPolySmooth.clm (rowsCoordCLM (order := order) (curNs := curNs) rowIdx dyIdx)
      let ev : (((Fin (order + 1) → Fin nv → ℝ) × (Fin ns → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ((Pi.single i (Pi.single u 1), 0))
      have hpart : IsPolySmooth
          (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
            fderiv ℝ (fun v ↦ ψ v fun c ↦ z.2 (fwdS c))
              (Fin.insertNth i (fun v ↦ z.1 0 (fwdV v)) (fun p v ↦ z.1 p.succ (fwdV v)))
              (Pi.single i (Pi.single u 1))) := by
        have hcomp : IsPolySmooth
            (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
              ev (fderiv ℝ (Function.uncurry ψ) (outerVecArgCLM fwdV fwdS i z))) :=
          IsPolySmooth.clm_comp ev (hψ.fderiv.comp_clm (outerVecArgCLM fwdV fwdS i))
        have heq : (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
              ev (fderiv ℝ (Function.uncurry ψ) (outerVecArgCLM fwdV fwdS i z))) =
            fun z ↦ fderiv ℝ (fun v ↦ ψ v fun c ↦ z.2 (fwdS c))
              (Fin.insertNth i (fun v ↦ z.1 0 (fwdV v)) (fun p v ↦ z.1 p.succ (fwdV v)))
              (Pi.single i (Pi.single u 1)) := by
          funext z; rw [fderiv_uncurry_inl hψ.differentiable, outerVecArgCLM_apply]; rfl
        exact heq ▸ hcomp
      exact hdy.mul hpart

private lemma hasPolySmoothNonlins_backpropOuterScalars {numMats nv ns order : ℕ}
    {ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ}
    (hψ : IsPolySmooth (Function.uncurry ψ)) :
    ∀ (k : ℕ) (hk : k ≤ ns) {curNv curNs : ℕ} (fwdV : Fin nv → Fin curNv)
      (fwdS : Fin ns → Fin curNs) (dyIdx : Fin curNv) (dSc : Fin ns → Fin curNs),
      NexorTBody.HasPolySmoothNonlins
        (backpropOuterScalars (numMats := numMats) ψ k hk fwdV fwdS dyIdx dSc).body
  | 0, _, _, _, _, _, _, _ => NexorTBody.hasPolySmoothNonlins_nil
  | k + 1, hk, curNv, curNs, fwdV, fwdS, dyIdx, dSc => by
      refine .append ((NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mpr ⟨?_,
        (NexorTBody.hasPolySmoothNonlins_avg _ _).mpr
          ((NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mpr ⟨?_,
            (NexorTBody.hasPolySmoothNonlins_avg _ _).mpr
              NexorTBody.hasPolySmoothNonlins_nil⟩)⟩)
        (hasPolySmoothNonlins_backpropOuterScalars hψ k _ _ _ _ _)
      · let c : Fin ns := ⟨k, hk⟩
        have hdy : IsPolySmooth
            (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦ z.1 0 dyIdx) :=
          IsPolySmooth.clm (rowsCoordCLM (order := order) (curNs := curNs) 0 dyIdx)
        let ev : (((Fin (order + 1) → Fin nv → ℝ) × (Fin ns → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ ((0, Pi.single c 1))
        have hpart : IsPolySmooth
            (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
              fderiv ℝ (fun sc' ↦ ψ (fun j v ↦ z.1 j (fwdV v)) sc')
                (fun j ↦ z.2 (fwdS j)) (Pi.single c 1)) := by
          have hcomp : IsPolySmooth
              (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
                ev (fderiv ℝ (Function.uncurry ψ) (outerScalarArgCLM fwdV fwdS z))) :=
            IsPolySmooth.clm_comp ev (hψ.fderiv.comp_clm (outerScalarArgCLM fwdV fwdS))
          have heq : (fun z : (Fin (order + 1) → Fin curNv → ℝ) × (Fin curNs → ℝ) ↦
                ev (fderiv ℝ (Function.uncurry ψ) (outerScalarArgCLM fwdV fwdS z))) =
              fun z ↦ fderiv ℝ (fun sc' ↦ ψ (fun j v ↦ z.1 j (fwdV v)) sc')
                (fun j ↦ z.2 (fwdS j)) (Pi.single c 1) := by
            funext z; rw [fderiv_uncurry_inr hψ.differentiable, outerScalarArgCLM_apply]; rfl
          exact heq ▸ hcomp
        exact hdy.mul hpart
      · exact (IsPolySmooth.clm (scalarCoordCLM (order := 0) (curNv := curNv + 1)
          (dSc ⟨k, hk⟩).castSucc)).add
            (IsPolySmooth.clm (scalarCoordCLM (order := 0) (curNv := curNv + 1)
              ⟨curNs, Nat.lt_succ_self _⟩))

private lemma hasPolySmoothNonlins_backpropBody {numMats nv ns nv' ns' : ℕ}
    (b : NexorTBody numMats nv ns nv' ns') (hb : b.HasPolySmoothNonlins) :
    ∀ {curNv curNs : ℕ} (hnv : nv' ≤ curNv) (hns : ns' ≤ curNs)
      (dVec : Fin nv' → Fin curNv) (dSc : Fin ns' → Fin curNs),
      (backpropBody b hnv hns dVec dSc).body.HasPolySmoothNonlins := by
  induction b with
  | nil => intros; exact NexorTBody.hasPolySmoothNonlins_nil
  | avg vIdx rest ih =>
      intro curNv curNs hnv hns dVec dSc
      refine (ih ((NexorTBody.hasPolySmoothNonlins_avg _ _).mp hb) hnv hns dVec dSc).append
        ((NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mpr
          ⟨?_, NexorTBody.hasPolySmoothNonlins_nil⟩)
      exact (IsPolySmooth.clm (rowsCoordCLM 0 _)).add (IsPolySmooth.clm (scalarCoordCLM _))
  | matMul tr mIdx vIdx rest ih =>
      intro curNv curNs hnv hns dVec dSc
      refine (ih ((NexorTBody.hasPolySmoothNonlins_matMul _ _ _ _).mp hb) hnv hns dVec dSc).append
        ((NexorTBody.hasPolySmoothNonlins_matMul _ _ _ _).mpr
          ((NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mpr
            ⟨?_, NexorTBody.hasPolySmoothNonlins_nil⟩))
      exact (IsPolySmooth.clm (rowsCoordCLM 0 _)).add (IsPolySmooth.clm (rowsCoordCLM 0 _))
  | outerNonlin order ψ rest ih =>
      intro curNv curNs hnv hns dVec dSc
      obtain ⟨hψ, hrest⟩ := (NexorTBody.hasPolySmoothNonlins_outerNonlin _ _ _).mp hb
      exact (ih hrest hnv hns dVec dSc).append
        ((hasPolySmoothNonlins_backpropOuterVecs hψ _ _ _ _ _ _).append
          (hasPolySmoothNonlins_backpropOuterScalars hψ _ _ _ _ _ _))

/-- Backpropagation tail of a polynomially smooth tensor program is polynomially smooth. -/
theorem hasPolySmoothNonlins_backpropTail {P : NexorTProgram} (hP : P.body.HasPolySmoothNonlins)
    (target : Fin P.outVecs) (curNv curNs : ℕ) (hnv : P.outVecs ≤ curNv)
    (hns : P.outScalars ≤ curNs) :
    (backpropTail P target curNv curNs hnv hns).body.HasPolySmoothNonlins := by
  rw [backpropTail_def]
  exact ((hasPolySmoothNonlins_backpropInitVecs _ _ _ _ _ _ _).append
    (hasPolySmoothNonlins_backpropInitScalars _ _ _ _)).append
    (hasPolySmoothNonlins_backpropBody P.body hP _ _ _ _)

/-- Backpropagation program of a polynomially smooth tensor program is polynomially smooth. -/
theorem hasPolySmoothNonlins_backpropProgram {P : NexorTProgram} (hP : P.body.HasPolySmoothNonlins)
    (target : Fin P.outVecs) :
    (backpropProgram P target).prog.body.HasPolySmoothNonlins := by
  rw [backpropProgram_prog_body]
  exact hP.append (hasPolySmoothNonlins_backpropTail hP target _ _ le_rfl le_rfl)

end Regularity

/-! ### 4. Concrete Finite-Width Backpropagation Witness -/

section Witness

/-- Width-`2` backpropagation witness on `twoStepNetsorT`: differentiating the squared vector
`y_α = x_α^2` (register `1`) with respect to the input vector `x` (register `0`) evaluates
`dVec 0` to `2 * x`. -/
theorem twoStepBackprop_eval_two (x : Fin 2 → ℝ) (α : Fin 2) :
    let bp := backpropProgram twoStepNetsorT ⟨1, Nat.lt_succ_self 1⟩
    bp.prog.evalVecs ⟨Fin.elim0, fun _ ↦ x, Fin.elim0⟩ (bp.dVec ⟨0, Nat.zero_lt_two⟩) α =
      2 * x α := by
  have hderiv : ∀ a : ℝ,
      fderiv ℝ (fun v : Fin 1 → Fin 1 → ℝ ↦ (v 0 0) ^ 2) (fun _ _ ↦ a)
        (Pi.single 0 (Pi.single 0 1)) = 2 * a := by
    intro a
    let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    let pr0' : (Fin 1 → Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    let L : (Fin 1 → Fin 1 → ℝ) →L[ℝ] ℝ := pr0.comp pr0'
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * a) a := by
      simpa [pow_one] using hasDerivAt_pow 2 a
    have hcomp : HasFDerivAt (fun v : Fin 1 → Fin 1 → ℝ ↦ (v 0 0) ^ 2)
        ((2 * a) • L) (fun _ _ ↦ a) := by
      simpa [L, pr0, pr0', Function.comp_def] using
        hsq.comp_hasFDerivAt (fun _ _ ↦ a) L.hasFDerivAt
    rw [hcomp.fderiv]; simp [L, pr0, pr0']
  let P : NexorTProgram :=
    ⟨⟨0, 1, 0⟩, 2, 1, .outerNonlin 0 (fun r _ ↦ (r 0 0) ^ 2) (.avg ⟨1, Nat.lt_succ_self 1⟩ .nil)⟩
  change (backpropProgram P ⟨1, Nat.lt_succ_self 1⟩).prog.evalVecs
      ⟨Fin.elim0, fun _ ↦ x, Fin.elim0⟩
      ((backpropProgram P ⟨1, Nat.lt_succ_self 1⟩).dVec ⟨0, Nat.zero_lt_two⟩) α = 2 * x α
  let init : NexorTInit ⟨0, 1, 0⟩ 2 := ⟨Fin.elim0, fun _ ↦ x, Fin.elim0⟩
  let st0 : NexorTExecState 2 1 2 := P.body.eval init.initMats init.toExecState
  have hst0_0 : st0.vecs ⟨0, Nat.zero_lt_two⟩ = x := by
    simp [st0, P, init, Fin.snoc]
  let iV := backpropInitVecs 0 2 1 2 ⟨1, Nat.lt_succ_self 1⟩ 2 le_rfl
  let iS := backpropInitScalars 0 1 iV.nv 1
  let bB := backpropBody P.body (le_trans le_rfl (le_trans iV.hnv iS.hnv))
    (le_trans le_rfl iS.hns) (fun i ↦ (iV.dVec i).castLE iS.hnv) iS.dScalar
  rw [NexorTProgram.evalVecs_apply, NexorTProgram.eval_apply]
  change ((P.body.append ((iV.body.append iS.body).append bB.body)).eval
      init.initMats init.toExecState).vecs (bB.dVec ⟨0, Nat.zero_lt_two⟩) α = 2 * x α
  rw [NexorTBody.eval_append, NexorTBody.eval_append, NexorTBody.eval_append]
  set st1 := iV.body.eval init.initMats st0
  set st2 := iS.body.eval init.initMats st1
  have hst1_2 : st1.vecs (⟨2, by decide⟩ : Fin iV.nv) = fun _ ↦ 0 := by
    dsimp only [st1, iV, backpropInitVecs]
    simp [Fin.snoc]
  have hst1_3 : st1.vecs (⟨3, by decide⟩ : Fin iV.nv) = fun _ ↦ 1 := by
    dsimp only [st1, iV, backpropInitVecs]
    simp [Fin.snoc]
  have hst2_0 : st2.vecs (⟨0, by decide⟩ : Fin iS.nv) = x :=
    ((iS.body.eval_prefix init.initMats st1).1 (⟨0, by decide⟩ : Fin iV.nv)).trans
      (((iV.body.eval_prefix init.initMats st0).1 ⟨0, Nat.zero_lt_two⟩).trans hst0_0)
  have hst2_2 : st2.vecs (⟨2, by decide⟩ : Fin iS.nv) = fun _ ↦ 0 :=
    ((iS.body.eval_prefix init.initMats st1).1 (⟨2, by decide⟩ : Fin iV.nv)).trans hst1_2
  have hst2_3 : st2.vecs (⟨3, by decide⟩ : Fin iS.nv) = fun _ ↦ 1 :=
    ((iS.body.eval_prefix init.initMats st1).1 (⟨3, by decide⟩ : Fin iV.nv)).trans hst1_3
  have hst2_s1 : st2.scalars (⟨1, by decide⟩ : Fin iS.ns) = 0 := by
    dsimp only [st2, iS, backpropInitScalars]
    simp [Fin.snoc]
  have hIdx0 : (iV.dVec ⟨0, Nat.zero_lt_two⟩).1 = 2 := rfl
  have hIdx1 : (iV.dVec ⟨1, Nat.lt_succ_self 1⟩).1 = 3 := rfl
  have hIdxS0 : iS.dScalar ⟨0, Nat.one_pos⟩ = (⟨1, by decide⟩ : Fin iS.ns) := by ext; rfl
  have hiSnv : iS.nv = 5 := rfl
  dsimp only [bB, P, backpropBody, backpropOuterVecs, backpropOuterScalars]
  simp only [NexorTBody.eval_append, NexorTBody.eval_nil, NexorTBody.eval_outerNonlin,
    pow_zero, div_one, one_mul, Fintype.sum_unique, Fin.cons_zero, Fin.isValue,
    Function.update, hIdxS0, Fin.snoc, Fin.castSucc, Fin.castLE, Fin.castLT, Fin.last,
    Nat.reduceAdd, ↓reduceDIte, hst2_s1, add_zero]
  simp only [Fin.castAdd, Fin.val_mk, Fin.val_castLE, cast_eq, hIdx0, hIdx1, hiSnv,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceAdd, Fin.default_eq_zero, Fin.val_zero, Fin.cons_zero,
    Fin.isValue, show ¬ (⟨0, Nat.zero_lt_two⟩ : Fin 2) = ⟨1, Nat.lt_succ_self 1⟩ by decide,
    show ¬ (5 : ℕ) < 5 by decide, show ¬ (6 : ℕ) < 6 by decide, hst2_2, hst2_3, zero_add, one_mul]
  rw [← hderiv (x α)]
  congr 1
  · congr 1
    funext i j
    fin_cases i; fin_cases j
    simp [Fin.insertNth, Fin.succAboveCases, hst2_0]

end Witness

end NeuralNetwork
