/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Holder.PseudoLipschitz
public import PaperLib.Probability.Concentration.EntrywiseAsymptotics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Tensor Programs with Nonlinear Outer Products

Syntax, finite-width evaluation semantics, uniformization, stochastic setups, ket limit
realizations, outer product operators, and Master Theorem / `abcd`-parameterization interfaces.
Reverse-mode backpropagation extensions live in
`PaperLib.NumericalAnalysis.NeuralNetwork.TensorProgramBackprop`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal

namespace NeuralNetwork

/-! ### 1. Program Syntax and Finite-Width Semantics -/

section SyntaxAndEval
variable {numMats n : ℕ}
/-- Dimension signature of a tensor program: initial scalars, vectors, and square matrices. -/
@[ext] structure NexorTHeader where
  /-- Number of initial scalars. -/ numInitScalars : ℕ
  /-- Number of initial vectors. -/ numInitVecs : ℕ
  /-- Number of initial square matrices. -/ numInitMats : ℕ

/-- Statically bounds-checked tensor program body transforming `(nv, ns)` to `(nv', ns')`. -/
inductive NexorTBody (numMats : ℕ) : ℕ → ℕ → ℕ → ℕ → Type where
  | nil {nv ns : ℕ} : NexorTBody numMats nv ns nv ns
  | avg {nv ns nv' ns' : ℕ} (vIdx : Fin nv)
      (rest : NexorTBody numMats nv (ns + 1) nv' ns') : NexorTBody numMats nv ns nv' ns'
  | matMul {nv ns nv' ns' : ℕ} (tr : Bool) (mIdx : Fin numMats) (vIdx : Fin nv)
      (rest : NexorTBody numMats (nv + 1) ns nv' ns') : NexorTBody numMats nv ns nv' ns'
  | outerNonlin {nv ns nv' ns' : ℕ} (order : ℕ)
      (ψ : (Fin (order + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
      (rest : NexorTBody numMats (nv + 1) ns nv' ns') : NexorTBody numMats nv ns nv' ns'

/-- Initial finite-width scalars, vectors, and square matrices at width `n`. -/
@[ext] structure NexorTInit (hdr : NexorTHeader) (n : ℕ) where
  /-- Initial scalar values. -/ initScalars : Fin hdr.numInitScalars → ℝ
  /-- Initial vector values in `ℝ^n`. -/ initVecs : Fin hdr.numInitVecs → Fin n → ℝ
  /-- Initial `n × n` matrices. -/ initMats : Fin hdr.numInitMats → Matrix (Fin n) (Fin n) ℝ

/-- Execution state storing `nv` vectors of length `n` and `ns` scalars. -/
@[ext] structure NexorTExecState (nv ns n : ℕ) where
  /-- Current vector registers. -/ vecs : Fin nv → Fin n → ℝ
  /-- Current scalar registers. -/ scalars : Fin ns → ℝ

/-- Convert initial inputs into an initial execution state. -/
@[expose] def NexorTInit.toExecState {hdr : NexorTHeader} (init : NexorTInit hdr n) :
    NexorTExecState hdr.numInitVecs hdr.numInitScalars n := ⟨init.initVecs, init.initScalars⟩

@[simp] theorem NexorTInit.toExecState_vecs {hdr : NexorTHeader} (init : NexorTInit hdr n) :
    init.toExecState.vecs = init.initVecs := by rfl

@[simp] theorem NexorTInit.toExecState_scalars {hdr : NexorTHeader} (init : NexorTInit hdr n) :
    init.toExecState.scalars = init.initScalars := by rfl

namespace NexorTBody
/-- Concatenation of compatible tensor program bodies. -/
def append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ} : NexorTBody numMats nv₁ ns₁ nv₂ ns₂ →
    NexorTBody numMats nv₂ ns₂ nv₃ ns₃ → NexorTBody numMats nv₁ ns₁ nv₃ ns₃
  | .nil, b₂ => b₂ | .avg v r, b₂ => .avg v (r.append b₂)
  | .matMul tr m v r, b₂ => .matMul tr m v (r.append b₂)
  | .outerNonlin ord ψ r, b₂ => .outerNonlin ord ψ (r.append b₂)
section
variable {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
@[simp] theorem nil_append (b₂ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂) :
    (nil : NexorTBody numMats nv₁ ns₁ nv₁ ns₁).append b₂ = b₂ := by rfl

@[simp] theorem avg_append (v : Fin nv₁) (r : NexorTBody numMats nv₁ (ns₁ + 1) nv₂ ns₂)
    (b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃) : (avg v r).append b₂ = avg v (r.append b₂) := by rfl

@[simp] theorem matMul_append (tr : Bool) (m : Fin numMats) (v : Fin nv₁)
    (r : NexorTBody numMats (nv₁ + 1) ns₁ nv₂ ns₂) (b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃) :
    (matMul tr m v r).append b₂ = matMul tr m v (r.append b₂) := by rfl

@[simp] theorem outerNonlin_append (ord : ℕ) (ψ : (Fin (ord + 1) → Fin nv₁ → ℝ) → (Fin ns₁ → ℝ) → ℝ)
    (r : NexorTBody numMats (nv₁ + 1) ns₁ nv₂ ns₂) (b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃) :
    (outerNonlin ord ψ r).append b₂ = outerNonlin ord ψ (r.append b₂) := by rfl

@[simp] theorem append_nil (b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂) :
    b₁.append nil = b₁ := by induction b₁ <;> simp [*]
end
/-- Vector and scalar counts are non-decreasing across a tensor program body. -/
theorem nv_le {nv ns nv' ns' : ℕ} (b : NexorTBody numMats nv ns nv' ns') : nv ≤ nv' := by
  induction b <;> first | exact le_rfl | exact ‹_› | exact (Nat.le_succ _).trans ‹_›

theorem ns_le {nv ns nv' ns' : ℕ} (b : NexorTBody numMats nv ns nv' ns') : ns ≤ ns' := by
  induction b <;> first | exact le_rfl | exact (Nat.le_succ _).trans ‹_› | exact ‹_›

/-- Number of `matMul` instructions in a tensor program body. -/
def numMatMuls {nv ns nv' ns' : ℕ} : NexorTBody numMats nv ns nv' ns' → ℕ
  | .nil => 0 | .avg _ r | .outerNonlin _ _ r => r.numMatMuls | .matMul _ _ _ r => r.numMatMuls + 1

/-- Finite-width evaluation of a tensor program body at width `n`. -/
def eval {nv ns nv' ns' : ℕ} (mats : Fin numMats → Matrix (Fin n) (Fin n) ℝ) :
    NexorTBody numMats nv ns nv' ns' → NexorTExecState nv ns n → NexorTExecState nv' ns' n
  | .nil => fun st ↦ st
  | .avg v rest => fun st ↦
      rest.eval mats ⟨st.vecs, Fin.snoc st.scalars ((1 / (n : ℝ)) * ∑ α : Fin n, st.vecs v α)⟩
  | .matMul tr m v rest => fun st ↦ rest.eval mats
      ⟨Fin.snoc st.vecs ((if tr then (mats m)ᵀ else mats m) *ᵥ st.vecs v), st.scalars⟩
  | .outerNonlin ord ψ rest => fun st ↦ rest.eval mats ⟨Fin.snoc st.vecs fun α ↦
      (1 / (n : ℝ) ^ ord) * ∑ β : Fin ord → Fin n,
        ψ (Fin.cons (fun i ↦ st.vecs i α) (fun j i ↦ st.vecs i (β j))) st.scalars, st.scalars⟩
section
variable {nv ns nv' ns' : ℕ} (mats : Fin numMats → Matrix (Fin n) (Fin n) ℝ)
@[simp] theorem numMatMuls_nil : (nil : NexorTBody numMats nv ns nv ns).numMatMuls = 0 := by rfl

@[simp] theorem numMatMuls_avg (v : Fin nv) (r : NexorTBody numMats nv (ns + 1) nv' ns') :
    (avg v r).numMatMuls = r.numMatMuls := by rfl

@[simp] theorem numMatMuls_matMul (tr : Bool) (m : Fin numMats) (v : Fin nv)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    (matMul tr m v r).numMatMuls = r.numMatMuls + 1 := by rfl

@[simp] theorem numMatMuls_outerNonlin (ord : ℕ)
    (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    (outerNonlin ord ψ r).numMatMuls = r.numMatMuls := by rfl

@[simp] theorem eval_nil (st : NexorTExecState nv ns n) :
    (nil : NexorTBody numMats nv ns nv ns).eval mats st = st := by rfl

@[simp] theorem eval_avg (v : Fin nv) (r : NexorTBody numMats nv (ns + 1) nv' ns')
    (st : NexorTExecState nv ns n) : (avg v r).eval mats st =
      r.eval mats ⟨st.vecs, Fin.snoc st.scalars ((1 / (n : ℝ)) * ∑ α, st.vecs v α)⟩ := by rfl

@[simp] theorem eval_matMul (tr : Bool) (m : Fin numMats) (v : Fin nv)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') (st : NexorTExecState nv ns n) :
    (matMul tr m v r).eval mats st = r.eval mats
      ⟨Fin.snoc st.vecs ((if tr then (mats m)ᵀ else mats m) *ᵥ st.vecs v), st.scalars⟩ := by rfl

@[simp] theorem eval_outerNonlin (ord : ℕ) (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') (st : NexorTExecState nv ns n) :
    (outerNonlin ord ψ r).eval mats st = r.eval mats ⟨Fin.snoc st.vecs fun α ↦
      (1 / (n : ℝ) ^ ord) * ∑ β : Fin ord → Fin n,
        ψ (Fin.cons (fun i ↦ st.vecs i α) (fun j i ↦ st.vecs i (β j))) st.scalars, st.scalars⟩ :=
  by rfl
end
/-- Concatenation of tensor program bodies is associative. -/
theorem append_assoc {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ nv₄ ns₄ : ℕ}
    (b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂) (b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃)
    (b₃ : NexorTBody numMats nv₃ ns₃ nv₄ ns₄) :
    (b₁.append b₂).append b₃ = b₁.append (b₂.append b₃) := by induction b₁ <;> simp [*]

@[simp] theorem numMatMuls_append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    (b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂) (b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃) :
    (b₁.append b₂).numMatMuls = b₁.numMatMuls + b₂.numMatMuls := by
  induction b₁ <;> simp [*, Nat.add_right_comm]

/-- Evaluation of concatenated bodies factors as sequential state composition. -/
@[simp] theorem eval_append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    (mats : Fin numMats → Matrix (Fin n) (Fin n) ℝ) (b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂)
    (b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃) (st : NexorTExecState nv₁ ns₁ n) :
    (b₁.append b₂).eval mats st = b₂.eval mats (b₁.eval mats st) := by induction b₁ <;> simp [*]

/-- Appending a program body preserves all previously computed vector and scalar registers. -/
theorem eval_prefix {nv₁ ns₁ nv₂ ns₂ : ℕ} (mats : Fin numMats → Matrix (Fin n) (Fin n) ℝ)
    (b : NexorTBody numMats nv₁ ns₁ nv₂ ns₂) (st : NexorTExecState nv₁ ns₁ n) :
    (∀ v : Fin nv₁, (b.eval mats st).vecs (v.castLE b.nv_le) = st.vecs v) ∧
    (∀ c : Fin ns₁, (b.eval mats st).scalars (c.castLE b.ns_le) = st.scalars c) := by
  induction b with
  | nil => simp
  | avg _ _ ih =>
    obtain ⟨ihV, ihS⟩ := ih ⟨st.vecs, Fin.snoc st.scalars _⟩
    exact ⟨fun v ↦ by simpa using ihV v, fun c ↦ by simpa [Fin.snoc_castSucc] using ihS c.castSucc⟩
  | matMul _ _ _ _ ih | outerNonlin _ _ _ ih =>
    obtain ⟨ihV, ihS⟩ := ih ⟨Fin.snoc st.vecs _, st.scalars⟩
    exact ⟨fun v ↦ by simpa [Fin.snoc_castSucc] using ihV v.castSucc, fun c ↦ by simpa using ihS c⟩
end NexorTBody

/-- Bundled tensor program with header, output counts, and statically typed body. -/
structure NexorTProgram where
  /-- Input dimension header. -/ header : NexorTHeader
  /-- Total number of output vectors. -/ outVecs : ℕ
  /-- Total number of output scalars. -/ outScalars : ℕ
  /-- Instruction sequence. -/
  body : NexorTBody header.numInitMats header.numInitVecs header.numInitScalars outVecs outScalars
namespace NexorTProgram
/-- Extend a `NexorTProgram` by appending a compatible instruction tail. -/
@[expose] def extend {nv' ns' : ℕ} (P : NexorTProgram)
    (b : NexorTBody P.header.numInitMats P.outVecs P.outScalars nv' ns') : NexorTProgram :=
  ⟨P.header, nv', ns', P.body.append b⟩
section
variable {nv' ns' : ℕ} (P : NexorTProgram)
  (b : NexorTBody P.header.numInitMats P.outVecs P.outScalars nv' ns')
@[simp] theorem extend_header : (P.extend b).header = P.header := rfl

@[simp] theorem extend_outVecs : (P.extend b).outVecs = nv' := rfl

@[simp] theorem extend_outScalars : (P.extend b).outScalars = ns' := rfl

@[simp] theorem extend_body : (P.extend b).body = P.body.append b := rfl
end
section
variable (P : NexorTProgram) (init : NexorTInit P.header n)
/-- Full execution state of `P` on `init`. -/
def eval : NexorTExecState P.outVecs P.outScalars n := P.body.eval init.initMats init.toExecState

@[simp] theorem eval_apply : P.eval init = P.body.eval init.initMats init.toExecState := by rfl

/-- Output vectors produced by `P` on `init`. -/
def evalVecs : Fin P.outVecs → Fin n → ℝ := (P.eval init).vecs

@[simp] theorem evalVecs_apply : P.evalVecs init = (P.eval init).vecs := by rfl

/-- Output scalars produced by `P` on `init`. -/
def evalScalars : Fin P.outScalars → ℝ := (P.eval init).scalars

@[simp] theorem evalScalars_apply : P.evalScalars init = (P.eval init).scalars := by rfl

theorem eval_extend {nv' ns' : ℕ}
    (b : NexorTBody P.header.numInitMats P.outVecs P.outScalars nv' ns') :
    (P.extend b).eval init = b.eval init.initMats (P.eval init) := by simp [extend]

theorem evalVecs_extend_castLE {nv' ns' : ℕ}
    (b : NexorTBody P.header.numInitMats P.outVecs P.outScalars nv' ns') (v : Fin P.outVecs) :
    (P.extend b).evalVecs init (v.castLE b.nv_le) = P.evalVecs init v := by
  change ((P.extend b).eval init).vecs (v.castLE b.nv_le) = (P.eval init).vecs v
  rw [eval_extend]; exact (b.eval_prefix init.initMats (P.eval init)).1 v

theorem evalScalars_extend_castLE {nv' ns' : ℕ}
    (b : NexorTBody P.header.numInitMats P.outVecs P.outScalars nv' ns') (c : Fin P.outScalars) :
    (P.extend b).evalScalars init (c.castLE b.ns_le) = P.evalScalars init c := by
  change ((P.extend b).eval init).scalars (c.castLE b.ns_le) = (P.eval init).scalars c
  rw [eval_extend]; exact (b.eval_prefix init.initMats (P.eval init)).2 c
end
/-- Random vector tensor sequence produced by output vector `v` of `P`. -/
def outVecSeq {Ω : Type*} (P : NexorTProgram) (init : (n : ℕ) → Ω → NexorTInit P.header n)
    (v : Fin P.outVecs) : RandomTensorSeq Ω ℝ 1 := vecSeqOf fun n x ↦ P.evalVecs (init n x) v

@[simp] theorem outVecSeq_apply {Ω : Type*} (P : NexorTProgram)
    (init : (n : ℕ) → Ω → NexorTInit P.header n) (v : Fin P.outVecs) (n : ℕ) (x : Ω)
    (α : Fin 1 → Fin n) : P.outVecSeq init v n x α = P.evalVecs (init n x) v (α 0) := by
  simp [outVecSeq]

/-- Random matrix tensor sequence for initial matrix `m`. -/
def initMatSeq {Ω : Type*} (hdr : NexorTHeader) (init : (n : ℕ) → Ω → NexorTInit hdr n)
    (m : Fin hdr.numInitMats) : RandomTensorSeq Ω ℝ 2 := matSeqOf fun n x ↦ (init n x).initMats m

@[simp] theorem initMatSeq_apply {Ω : Type*} (hdr : NexorTHeader)
    (init : (n : ℕ) → Ω → NexorTInit hdr n) (m : Fin hdr.numInitMats) (n : ℕ) (x : Ω)
    (α : Fin 2 → Fin n) : initMatSeq hdr init m n x α = (init n x).initMats m (α 0) (α 1) :=
  matSeqOf_apply _ n x α

/-- Random scalar tensor sequence produced by output scalar `c` of `P`. -/
def outScalarSeq {Ω : Type*} (P : NexorTProgram) (init : (n : ℕ) → Ω → NexorTInit P.header n)
    (c : Fin P.outScalars) : RandomTensorSeq Ω ℝ 0 :=
  scalarSeqOf fun n x ↦ P.evalScalars (init n x) c

@[simp] theorem outScalarSeq_apply {Ω : Type*} (P : NexorTProgram)
    (init : (n : ℕ) → Ω → NexorTInit P.header n) (c : Fin P.outScalars) (n : ℕ) (x : Ω)
    (α : Fin 0 → Fin n) : P.outScalarSeq init c n x α = P.evalScalars (init n x) c := by
  simp [outScalarSeq]
end NexorTProgram

/-- Predicate characterizing `NetsorT` bodies (every `outerNonlin` has tensor order `0`). -/
def IsNetsorTBody {nv ns nv' ns' : ℕ} : NexorTBody numMats nv ns nv' ns' → Prop
  | .nil => True | .avg _ r | .matMul _ _ _ r => IsNetsorTBody r
  | .outerNonlin ord _ r => ord = 0 ∧ IsNetsorTBody r
section
variable {nv ns nv' ns' : ℕ}
@[simp] theorem isNetsorTBody_nil :
    IsNetsorTBody (NexorTBody.nil : NexorTBody numMats nv ns nv ns) := trivial

@[simp] theorem isNetsorTBody_avg (v : Fin nv) (r : NexorTBody numMats nv (ns + 1) nv' ns') :
    IsNetsorTBody (NexorTBody.avg v r) ↔ IsNetsorTBody r := Iff.rfl

@[simp] theorem isNetsorTBody_matMul (tr : Bool) (m : Fin numMats) (v : Fin nv)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    IsNetsorTBody (NexorTBody.matMul tr m v r) ↔ IsNetsorTBody r := Iff.rfl

@[simp] theorem isNetsorTBody_outerNonlin (ord : ℕ)
    (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    IsNetsorTBody (NexorTBody.outerNonlin ord ψ r) ↔ ord = 0 ∧ IsNetsorTBody r := Iff.rfl
end
@[simp] theorem IsNetsorTBody.append_iff {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃} :
    IsNetsorTBody (b₁.append b₂) ↔ IsNetsorTBody b₁ ∧ IsNetsorTBody b₂ := by
  induction b₁ <;> simp [*, and_assoc]

theorem IsNetsorTBody.append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃}
    (h₁ : IsNetsorTBody b₁) (h₂ : IsNetsorTBody b₂) : IsNetsorTBody (b₁.append b₂) :=
  IsNetsorTBody.append_iff.mpr ⟨h₁, h₂⟩

/-- Predicate characterizing `NetsorT` programs (all nonlinearities have order `0`). -/
def IsNetsorT (P : NexorTProgram) : Prop := IsNetsorTBody P.body

theorem isNetsorT_def (P : NexorTProgram) : IsNetsorT P = IsNetsorTBody P.body := by rfl

theorem IsNetsorT.of_append {P : NexorTProgram} {nv' ns' : ℕ}
    {b : NexorTBody P.header.numInitMats P.outVecs P.outScalars nv' ns'}
    (hP : IsNetsorT P) (hb : IsNetsorTBody b) : IsNetsorT (P.extend b) := by
  rw [isNetsorT_def, NexorTProgram.extend_body]; exact IsNetsorTBody.append hP hb

/-- Two-instruction gadget introducing `ψ(scalars)` as a new scalar via `outerNonlin 0` + `avg`. -/
def transformScalarsBody {nv ns : ℕ} (ψ : (Fin ns → ℝ) → ℝ) :
    NexorTBody numMats nv ns (nv + 1) (ns + 1) :=
  .outerNonlin 0 (fun _ c ↦ ψ c) (.avg (Fin.last nv) .nil)

theorem transformScalarsBody_def {nv ns : ℕ} (ψ : (Fin ns → ℝ) → ℝ) :
    (transformScalarsBody (numMats := numMats) (nv := nv) ψ) =
      .outerNonlin 0 (fun _ c ↦ ψ c) (.avg (Fin.last nv) .nil) := by rfl

theorem isNetsorTBody_transformScalarsBody {nv ns : ℕ} (ψ : (Fin ns → ℝ) → ℝ) :
    IsNetsorTBody (transformScalarsBody (numMats := numMats) (nv := nv) ψ) := by
  rw [transformScalarsBody_def]; simp

/-- Program obtained by appending `transformScalarsBody ψ` to `P`. -/
@[expose] def transformScalarsProgram (P : NexorTProgram) (ψ : (Fin P.outScalars → ℝ) → ℝ) :
    NexorTProgram := P.extend (transformScalarsBody ψ)

theorem transformScalarsProgram_def (P : NexorTProgram) (ψ : (Fin P.outScalars → ℝ) → ℝ) :
    transformScalarsProgram P ψ = P.extend (transformScalarsBody ψ) := rfl

theorem IsNetsorT.transformScalarsProgram {P : NexorTProgram} (hP : IsNetsorT P)
    (ψ : (Fin P.outScalars → ℝ) → ℝ) : IsNetsorT (NeuralNetwork.transformScalarsProgram P ψ) :=
  hP.of_append (isNetsorTBody_transformScalarsBody ψ)

/-- Exact finite-width scalar evaluation of `transformScalarsProgram` for `n ≥ 1`. -/
theorem transformScalarsProgram_eval (P : NexorTProgram) (ψ : (Fin P.outScalars → ℝ) → ℝ)
    (hn : 1 ≤ n) (init : NexorTInit P.header n) : (transformScalarsProgram P ψ).evalScalars init =
      Fin.snoc (P.evalScalars init) (ψ (P.evalScalars init)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp only [transformScalarsProgram, NexorTProgram.extend, NexorTProgram.evalScalars_apply,
    NexorTProgram.eval_apply, NexorTBody.eval_append, transformScalarsBody_def,
    NexorTBody.eval_outerNonlin, NexorTBody.eval_avg, NexorTBody.eval_nil]
  congr 1; simp [Finset.sum_const, hn0]

/-- Uniformized `NetsorT` program alternating order-`0` nonlinearities with
matrix multiplications. -/
structure UniformizedNetsorTProgram where
  /-- Number of initial matrices. -/ numMats : ℕ
  /-- Number of initial vectors. -/ numInitVecs : ℕ
  /-- Number of initial scalars. -/ numInitScalars : ℕ
  /-- Number of alternating steps. -/ numSteps : ℕ
  /-- Transpose flag at each step. -/ matTr : Fin numSteps → Bool
  /-- Matrix index at each step. -/ matIdx : Fin numSteps → Fin numMats
  /-- Nonlinearity at step `t`. -/
  nonlin : (t : Fin numSteps) → (Fin (numInitVecs + t.1) → ℝ) → (Fin numInitScalars → ℝ) → ℝ

/-- Uniformized `NexorT` program alternating outer nonlinearities, averages, and matrix products. -/
structure UniformizedNexorTProgram where
  /-- Number of initial matrices. -/ numMats : ℕ
  /-- Number of initial vectors. -/ numInitVecs : ℕ
  /-- Number of initial scalars. -/ numInitScalars : ℕ
  /-- Number of alternating steps. -/ numSteps : ℕ
  /-- Tensor order at each step. -/ order : Fin numSteps → ℕ
  /-- Transpose flag at each step. -/ matTr : Fin numSteps → Bool
  /-- Matrix index at each step. -/ matIdx : Fin numSteps → Fin numMats
  /-- Outer nonlinearity at step `t`. -/ nonlin : (t : Fin numSteps) →
    (Fin (order t + 1) → Fin (numInitVecs + t.1) → ℝ) → (Fin (numInitScalars + t.1) → ℝ) → ℝ

/-- Map step-indexed vector registers `(initVecs, G₁, ..., Gₜ)` into compiled register indices. -/
@[expose] def uniformizedGIndex (numInitVecs : ℕ) {t : ℕ} (j : Fin (numInitVecs + t)) :
    Fin (numInitVecs + 2 * t) :=
  if _ : j.1 < numInitVecs then ⟨j.1, by omega⟩
  else ⟨numInitVecs + 2 * (j.1 - numInitVecs) + 1, by omega⟩

@[simp] theorem uniformizedGIndex_lt (numInitVecs : ℕ) {t : ℕ} (j : Fin (numInitVecs + t))
    (hj : j.1 < numInitVecs) : uniformizedGIndex numInitVecs j = ⟨j.1, by omega⟩ := by
  simp [uniformizedGIndex, hj]

@[simp] theorem uniformizedGIndex_ge (numInitVecs : ℕ) {t : ℕ} (j : Fin (numInitVecs + t))
    (hj : numInitVecs ≤ j.1) :
    uniformizedGIndex numInitVecs j = ⟨numInitVecs + 2 * (j.1 - numInitVecs) + 1, by omega⟩ := by
  simp [uniformizedGIndex, not_lt.mpr hj]

/-- Compiled suffix body of a `UniformizedNetsorTProgram` starting at step `t`. -/
def uniformizedNetsorTBody (U : UniformizedNetsorTProgram) : (t : ℕ) → t ≤ U.numSteps →
    NexorTBody U.numMats (U.numInitVecs + 2 * t) U.numInitScalars
      (U.numInitVecs + 2 * U.numSteps) U.numInitScalars
  | t, _ => if hlt : t < U.numSteps then
      let s : Fin U.numSteps := ⟨t, hlt⟩
      .outerNonlin 0 (fun r sc ↦ U.nonlin s (fun j ↦ r 0 (uniformizedGIndex U.numInitVecs j)) sc)
        (.matMul (U.matTr s) (U.matIdx s) ⟨U.numInitVecs + 2 * t, Nat.lt_succ_self _⟩
          (uniformizedNetsorTBody U (t + 1) hlt))
    else (show t = U.numSteps by omega) ▸ .nil
termination_by t => U.numSteps - t

theorem uniformizedNetsorTBody_lt (U : UniformizedNetsorTProgram) {t : ℕ} (hlt : t < U.numSteps) :
    uniformizedNetsorTBody U t hlt.le = .outerNonlin 0
      (fun r sc ↦ U.nonlin ⟨t, hlt⟩ (fun j ↦ r 0 (uniformizedGIndex U.numInitVecs j)) sc)
      (.matMul (U.matTr ⟨t, hlt⟩) (U.matIdx ⟨t, hlt⟩) ⟨U.numInitVecs + 2 * t, Nat.lt_succ_self _⟩
        (uniformizedNetsorTBody U (t + 1) hlt)) := by
  conv_lhs => unfold uniformizedNetsorTBody; simp only [hlt, ↓reduceDIte]

@[simp] theorem uniformizedNetsorTBody_eq (U : UniformizedNetsorTProgram) :
    uniformizedNetsorTBody U U.numSteps le_rfl = .nil := by
  conv_lhs => unfold uniformizedNetsorTBody; simp

theorem isNetsorTBody_uniformizedNetsorTBody (U : UniformizedNetsorTProgram)
    (t : ℕ) (ht : t ≤ U.numSteps) : IsNetsorTBody (uniformizedNetsorTBody U t ht) := by
  unfold uniformizedNetsorTBody; split_ifs with hlt
  · exact (isNetsorTBody_outerNonlin _ _ _).mpr ⟨rfl,
      (isNetsorTBody_matMul _ _ _ _).mpr (isNetsorTBody_uniformizedNetsorTBody U (t + 1) hlt)⟩
  · obtain rfl : t = U.numSteps := by omega
    exact isNetsorTBody_nil
termination_by U.numSteps - t
namespace UniformizedNetsorTProgram
/-- Compile a `UniformizedNetsorTProgram` into a canonical `NexorTProgram`. -/
@[expose] def toNexorTProgram (U : UniformizedNetsorTProgram) : NexorTProgram :=
  ⟨⟨U.numInitScalars, U.numInitVecs, U.numMats⟩, U.numInitVecs + 2 * U.numSteps,
    U.numInitScalars, uniformizedNetsorTBody U 0 (Nat.zero_le _)⟩

@[simp] theorem toNexorTProgram_header (U : UniformizedNetsorTProgram) :
    U.toNexorTProgram.header = ⟨U.numInitScalars, U.numInitVecs, U.numMats⟩ := rfl

@[simp] theorem toNexorTProgram_outVecs (U : UniformizedNetsorTProgram) :
    U.toNexorTProgram.outVecs = U.numInitVecs + 2 * U.numSteps := rfl

@[simp] theorem toNexorTProgram_outScalars (U : UniformizedNetsorTProgram) :
    U.toNexorTProgram.outScalars = U.numInitScalars := rfl

@[simp] theorem toNexorTProgram_body (U : UniformizedNetsorTProgram) :
    U.toNexorTProgram.body = uniformizedNetsorTBody U 0 (Nat.zero_le _) := rfl
end UniformizedNetsorTProgram
theorem isNetsorT_uniformizedNetsorTProgram (U : UniformizedNetsorTProgram) :
    IsNetsorT U.toNexorTProgram := isNetsorTBody_uniformizedNetsorTBody U 0 (Nat.zero_le _)

/-- Compiled suffix body of a `UniformizedNexorTProgram` starting at step `t`. -/
def uniformizedNexorTBody (U : UniformizedNexorTProgram) : (t : ℕ) → t ≤ U.numSteps →
    NexorTBody U.numMats (U.numInitVecs + 2 * t) (U.numInitScalars + t)
      (U.numInitVecs + 2 * U.numSteps) (U.numInitScalars + U.numSteps)
  | t, _ => if hlt : t < U.numSteps then
      let s : Fin U.numSteps := ⟨t, hlt⟩
      let xIdx : Fin (U.numInitVecs + 2 * t + 1) := ⟨U.numInitVecs + 2 * t, Nat.lt_succ_self _⟩
      .outerNonlin (U.order s)
        (fun r sc ↦ U.nonlin s (fun p j ↦ r p (uniformizedGIndex U.numInitVecs j)) sc)
        (.avg xIdx (.matMul (U.matTr s) (U.matIdx s) xIdx (uniformizedNexorTBody U (t + 1) hlt)))
    else (show t = U.numSteps by omega) ▸ .nil
termination_by t => U.numSteps - t

theorem uniformizedNexorTBody_lt (U : UniformizedNexorTProgram) {t : ℕ} (hlt : t < U.numSteps) :
    uniformizedNexorTBody U t hlt.le = let s : Fin U.numSteps := ⟨t, hlt⟩
      let xIdx : Fin (U.numInitVecs + 2 * t + 1) := ⟨U.numInitVecs + 2 * t, Nat.lt_succ_self _⟩
      .outerNonlin (U.order s)
        (fun r sc ↦ U.nonlin s (fun p j ↦ r p (uniformizedGIndex U.numInitVecs j)) sc)
        (.avg xIdx (.matMul (U.matTr s) (U.matIdx s) xIdx (uniformizedNexorTBody U (t + 1) hlt))) :=
  by conv_lhs => unfold uniformizedNexorTBody; simp only [hlt, ↓reduceDIte]

@[simp] theorem uniformizedNexorTBody_eq (U : UniformizedNexorTProgram) :
    uniformizedNexorTBody U U.numSteps le_rfl = .nil := by
  conv_lhs => unfold uniformizedNexorTBody; simp
namespace UniformizedNexorTProgram
/-- Compile a `UniformizedNexorTProgram` into a canonical `NexorTProgram`. -/
@[expose] def toNexorTProgram (U : UniformizedNexorTProgram) : NexorTProgram :=
  ⟨⟨U.numInitScalars, U.numInitVecs, U.numMats⟩, U.numInitVecs + 2 * U.numSteps,
    U.numInitScalars + U.numSteps, uniformizedNexorTBody U 0 (Nat.zero_le _)⟩

@[simp] theorem toNexorTProgram_header (U : UniformizedNexorTProgram) :
    U.toNexorTProgram.header = ⟨U.numInitScalars, U.numInitVecs, U.numMats⟩ := rfl

@[simp] theorem toNexorTProgram_outVecs (U : UniformizedNexorTProgram) :
    U.toNexorTProgram.outVecs = U.numInitVecs + 2 * U.numSteps := rfl

@[simp] theorem toNexorTProgram_outScalars (U : UniformizedNexorTProgram) :
    U.toNexorTProgram.outScalars = U.numInitScalars + U.numSteps := rfl

@[simp] theorem toNexorTProgram_body (U : UniformizedNexorTProgram) :
    U.toNexorTProgram.body = uniformizedNexorTBody U 0 (Nat.zero_le _) := rfl
end UniformizedNexorTProgram
end SyntaxAndEval

/-! ### 2. Regularity and Stochastic Program Setups -/

section Setups
variable {numMats : ℕ}

namespace NexorTBody
/-- All nonlinearities in a tensor program body are pseudo-Lipschitz. -/
def HasPseudoLipschitzNonlins {nv ns nv' ns' : ℕ} : NexorTBody numMats nv ns nv' ns' → Prop
  | .nil => True | .avg _ r | .matMul _ _ _ r => r.HasPseudoLipschitzNonlins
  | .outerNonlin _ ψ r =>
      IsPseudoLipschitzFiniteOrder (Function.uncurry ψ) ∧ r.HasPseudoLipschitzNonlins
section
variable {nv ns nv' ns' : ℕ}
@[simp] theorem hasPseudoLipschitzNonlins_nil :
    (nil : NexorTBody numMats nv ns nv ns).HasPseudoLipschitzNonlins := trivial

@[simp] theorem hasPseudoLipschitzNonlins_avg (v : Fin nv)
    (r : NexorTBody numMats nv (ns + 1) nv' ns') :
    (avg v r).HasPseudoLipschitzNonlins ↔ r.HasPseudoLipschitzNonlins := Iff.rfl

@[simp] theorem hasPseudoLipschitzNonlins_matMul (tr : Bool) (m : Fin numMats) (v : Fin nv)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    (matMul tr m v r).HasPseudoLipschitzNonlins ↔ r.HasPseudoLipschitzNonlins := Iff.rfl

@[simp] theorem hasPseudoLipschitzNonlins_outerNonlin (ord : ℕ)
    (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') : (outerNonlin ord ψ r).HasPseudoLipschitzNonlins ↔
      IsPseudoLipschitzFiniteOrder (Function.uncurry ψ) ∧ r.HasPseudoLipschitzNonlins := Iff.rfl

@[simp] theorem hasPseudoLipschitzNonlins_append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃} :
    (b₁.append b₂).HasPseudoLipschitzNonlins ↔
      b₁.HasPseudoLipschitzNonlins ∧ b₂.HasPseudoLipschitzNonlins := by
  induction b₁ <;> simp [*, and_assoc]

theorem HasPseudoLipschitzNonlins.append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃}
    (h₁ : b₁.HasPseudoLipschitzNonlins) (h₂ : b₂.HasPseudoLipschitzNonlins) :
    (b₁.append b₂).HasPseudoLipschitzNonlins := hasPseudoLipschitzNonlins_append.mpr ⟨h₁, h₂⟩
end
end NexorTBody
private lemma hasPolynomialGrowth_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → F}
    (hf : HasPolynomialGrowth f) (T : E →L[ℝ] G) : HasPolynomialGrowth (fun x ↦ f (T x)) := by
  obtain ⟨C, k, hC, hk⟩ := (hasPolynomialGrowth_iff f).mp hf
  refine (hasPolynomialGrowth_iff _).mpr ⟨C * (1 + ‖T‖ ^ k), k, by positivity, fun x ↦ ?_⟩
  have h1 : ‖T x‖ ^ k ≤ ‖T‖ ^ k * ‖x‖ ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) k
  have h2 : 1 + ‖T‖ ^ k * ‖x‖ ^ k ≤ (1 + ‖T‖ ^ k) * (1 + ‖x‖ ^ k) := by
    nlinarith [pow_nonneg (norm_nonneg T) k, pow_nonneg (norm_nonneg x) k]
  calc ‖f (T x)‖ ≤ C * (1 + ‖T x‖ ^ k) := hk (T x)
    _ ≤ C * ((1 + ‖T‖ ^ k) * (1 + ‖x‖ ^ k)) := by gcongr; linarith
    _ = C * (1 + ‖T‖ ^ k) * (1 + ‖x‖ ^ k) := by ring

section
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- A map `f : E → F` is polynomially smooth if `C^∞` with polynomial-growth derivatives. -/
def IsPolySmooth (f : E → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k : ℕ, HasPolynomialGrowth (iteratedFDeriv ℝ k f)

theorem isPolySmooth_def (f : E → F) : IsPolySmooth f =
    (ContDiff ℝ ∞ f ∧ ∀ k, HasPolynomialGrowth (iteratedFDeriv ℝ k f)) := by rfl

theorem IsPolySmooth.contDiff {f : E → F} (hf : IsPolySmooth f) : ContDiff ℝ ∞ f := hf.1

theorem IsPolySmooth.differentiable {f : E → F} (hf : IsPolySmooth f) : Differentiable ℝ f :=
  hf.1.differentiable (by simp)

theorem IsPolySmooth.fderiv {f : E → F} (hf : IsPolySmooth f) : IsPolySmooth (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp), fun k ↦ ?_⟩
  obtain ⟨C, m, hC, hm⟩ := (hasPolynomialGrowth_iff _).mp (hf.2 (k + 1))
  exact (hasPolynomialGrowth_iff _).mpr
    ⟨C, m, hC, fun x ↦ by simpa only [norm_iteratedFDeriv_fderiv] using hm x⟩

theorem IsPolySmooth.const (c : F) : IsPolySmooth (fun _ : E ↦ c) := by
  refine ⟨contDiff_const, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hasPolynomialGrowth_iff _).mpr ⟨‖c‖, 0, norm_nonneg c, fun _ ↦ by
      simpa only [norm_iteratedFDeriv_zero, pow_zero] using
        le_mul_of_one_le_right (norm_nonneg c) (by norm_num)⟩
  | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) c]; exact hasPolynomialGrowth_const 0

theorem IsPolySmooth.clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G) :
    IsPolySmooth T := by
  refine ⟨T.contDiff, fun k ↦ ?_⟩
  rcases k with _ | _ | k
  · exact (hasPolynomialGrowth_iff _).mpr ⟨‖T‖, 1, norm_nonneg T, fun x ↦ by
      rw [norm_iteratedFDeriv_zero, pow_one]
      exact (T.le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg T))⟩
  · exact (hasPolynomialGrowth_iff _).mpr ⟨‖T‖, 0, norm_nonneg T, fun _ ↦ by
      rw [norm_iteratedFDeriv_one, T.fderiv, pow_zero]
      exact le_mul_of_one_le_right (norm_nonneg T) (by norm_num)⟩
  · refine (hasPolynomialGrowth_iff _).mpr ⟨0, 0, le_rfl, fun x ↦ ?_⟩
    have hf : _root_.fderiv ℝ (⇑T) = fun _ ↦ T := funext fun _ ↦ T.fderiv
    have h0 : ‖iteratedFDeriv ℝ (k + 2) T x‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv, hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) T]
      simp
    simp [h0]

theorem IsPolySmooth.comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → F}
    (hf : IsPolySmooth f) (T : E →L[ℝ] G) : IsPolySmooth (fun x ↦ f (T x)) := by
  refine ⟨hf.1.comp T.contDiff, fun k ↦ ?_⟩
  obtain ⟨C, m, hC, hm⟩ := (hasPolynomialGrowth_iff _).mp (hasPolynomialGrowth_comp_clm (hf.2 k) T)
  refine (hasPolynomialGrowth_iff _).mpr ⟨‖T‖ ^ k * C, m, by positivity, fun x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ k (f ∘ T) x‖ ≤ ‖T‖ ^ k * C * (1 + ‖x‖ ^ m)
  rw [T.iteratedFDeriv_comp_right hf.1 x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_fin, mul_comm _ (‖T‖ ^ k), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm x) (by positivity)

theorem IsPolySmooth.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G)
    {f : E → F} (hf : IsPolySmooth f) : IsPolySmooth (fun x ↦ T (f x)) := by
  refine ⟨T.contDiff.comp hf.1, fun k ↦ ?_⟩
  obtain ⟨C, m, hC, hm⟩ := (hasPolynomialGrowth_iff _).mp (hf.2 k)
  refine (hasPolynomialGrowth_iff _).mpr ⟨‖T‖ * C, m, by positivity, fun x ↦ ?_⟩
  exact (T.norm_iteratedFDeriv_comp_left hf.1.contDiffAt (by simp)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hm x) (norm_nonneg T))

theorem IsPolySmooth.add {f g : E → F} (hf : IsPolySmooth f) (hg : IsPolySmooth g) :
    IsPolySmooth (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun k ↦ ?_⟩
  change HasPolynomialGrowth (iteratedFDeriv ℝ k (f + g))
  rw [iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (hf.2 k).add (hg.2 k)

theorem IsPolySmooth.finsetSum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, IsPolySmooth (f i)) : IsPolySmooth (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨ContDiff.sum fun i hi ↦ (hf i hi).1, fun k ↦ ?_⟩
  have heq : iteratedFDeriv ℝ k (fun x ↦ ∑ i ∈ s, f i x) =
      fun x ↦ ∑ i ∈ s, iteratedFDeriv ℝ k (f i) x :=
    funext fun x ↦ iteratedFDeriv_fun_sum_apply fun i hi ↦ ((hf i hi).1.of_le (by simp)).contDiffAt
  exact heq ▸ HasPolynomialGrowth.finsetSum s fun i hi ↦ (hf i hi).2 k

theorem IsPolySmooth.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A}
    (hf : IsPolySmooth f) (hg : IsPolySmooth g) : IsPolySmooth (fun x ↦ f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun k ↦ (hasPolynomialGrowth_norm_iff _).mp ?_⟩
  exact (HasPolynomialGrowth.finsetSum (Finset.range (k + 1)) fun i _ ↦
    (((hasPolynomialGrowth_norm_iff _).mpr (hf.2 i)).const_mul _).mul
      ((hasPolynomialGrowth_norm_iff _).mpr (hg.2 (k - i)))).of_le fun x ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]; exact norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by simp)

theorem IsPolySmooth.comp_add_right (a : E) {f : E → F} (hf : IsPolySmooth f) :
    IsPolySmooth (fun x ↦ f (x + a)) := by
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const), fun k ↦ ?_⟩
  have heq : iteratedFDeriv ℝ k (fun x ↦ f (x + a)) = fun x ↦ iteratedFDeriv ℝ k f (x + a) :=
    funext fun x ↦ iteratedFDeriv_comp_add_right k a x
  exact heq ▸ (hf.2 k).comp_add_right a

theorem IsPolySmooth.isPseudoLipschitzFiniteOrder {f : E → F} (hf : IsPolySmooth f) :
    IsPseudoLipschitzFiniteOrder f := by
  obtain ⟨C, k, hC, hk⟩ := (hasPolynomialGrowth_iff _).mp (hf.2 1)
  exact hasFDerivAt_isPseudoLipschitzFiniteOrder_of_hasPolynomialGrowth
    (fun z ↦ (hf.1.differentiable (by simp) z).hasFDerivAt)
    ((hasPolynomialGrowth_iff _).mpr
      ⟨C, k, hC, fun z ↦ by simpa only [norm_iteratedFDeriv_one] using hk z⟩)
end

namespace NexorTBody
/-- All nonlinearities in a tensor program body are polynomially smooth. -/
def HasPolySmoothNonlins {nv ns nv' ns' : ℕ} : NexorTBody numMats nv ns nv' ns' → Prop
  | .nil => True | .avg _ r | .matMul _ _ _ r => r.HasPolySmoothNonlins
  | .outerNonlin _ ψ r => IsPolySmooth (Function.uncurry ψ) ∧ r.HasPolySmoothNonlins
section
variable {nv ns nv' ns' : ℕ}
@[simp] theorem hasPolySmoothNonlins_nil :
    (nil : NexorTBody numMats nv ns nv ns).HasPolySmoothNonlins := trivial

@[simp] theorem hasPolySmoothNonlins_avg (v : Fin nv) (r : NexorTBody numMats nv (ns + 1) nv' ns') :
    (avg v r).HasPolySmoothNonlins ↔ r.HasPolySmoothNonlins := Iff.rfl

@[simp] theorem hasPolySmoothNonlins_matMul (tr : Bool) (m : Fin numMats) (v : Fin nv)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    (matMul tr m v r).HasPolySmoothNonlins ↔ r.HasPolySmoothNonlins := Iff.rfl

@[simp] theorem hasPolySmoothNonlins_outerNonlin (ord : ℕ)
    (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') : (outerNonlin ord ψ r).HasPolySmoothNonlins ↔
      IsPolySmooth (Function.uncurry ψ) ∧ r.HasPolySmoothNonlins := Iff.rfl

@[simp] theorem hasPolySmoothNonlins_append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃} :
    (b₁.append b₂).HasPolySmoothNonlins ↔ b₁.HasPolySmoothNonlins ∧ b₂.HasPolySmoothNonlins := by
  induction b₁ <;> simp [*, and_assoc]

theorem HasPolySmoothNonlins.append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃}
    (h₁ : b₁.HasPolySmoothNonlins) (h₂ : b₂.HasPolySmoothNonlins) :
    (b₁.append b₂).HasPolySmoothNonlins := hasPolySmoothNonlins_append.mpr ⟨h₁, h₂⟩

theorem HasPolySmoothNonlins.hasPseudoLipschitzNonlins
    {b : NexorTBody numMats nv ns nv' ns'} (hb : b.HasPolySmoothNonlins) :
    b.HasPseudoLipschitzNonlins := by
  induction b with
  | nil => exact hasPseudoLipschitzNonlins_nil
  | avg _ _ ih | matMul _ _ _ _ ih => exact ih hb
  | outerNonlin _ _ _ ih => exact ⟨hb.1.isPseudoLipschitzFiniteOrder, ih hb.2⟩
end
/-- All nonlinearities in a tensor program body are differentiable with pseudo-Lipschitz Fréchet
derivative. -/
def HasPseudoLipschitzDerivNonlins {nv ns nv' ns' : ℕ} : NexorTBody numMats nv ns nv' ns' → Prop
  | .nil => True | .avg _ r | .matMul _ _ _ r => r.HasPseudoLipschitzDerivNonlins
  | .outerNonlin _ ψ r => Differentiable ℝ (Function.uncurry ψ) ∧
      IsPseudoLipschitzFiniteOrder (fderiv ℝ (Function.uncurry ψ)) ∧
      r.HasPseudoLipschitzDerivNonlins
section
variable {nv ns nv' ns' : ℕ}
@[simp] theorem hasPseudoLipschitzDerivNonlins_nil :
    (nil : NexorTBody numMats nv ns nv ns).HasPseudoLipschitzDerivNonlins := trivial

@[simp] theorem hasPseudoLipschitzDerivNonlins_avg (v : Fin nv)
    (r : NexorTBody numMats nv (ns + 1) nv' ns') :
    (avg v r).HasPseudoLipschitzDerivNonlins ↔ r.HasPseudoLipschitzDerivNonlins := Iff.rfl

@[simp] theorem hasPseudoLipschitzDerivNonlins_matMul (tr : Bool) (m : Fin numMats) (v : Fin nv)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    (matMul tr m v r).HasPseudoLipschitzDerivNonlins ↔ r.HasPseudoLipschitzDerivNonlins := Iff.rfl

@[simp] theorem hasPseudoLipschitzDerivNonlins_outerNonlin (ord : ℕ)
    (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') :
    (outerNonlin ord ψ r).HasPseudoLipschitzDerivNonlins ↔ Differentiable ℝ (Function.uncurry ψ) ∧
      IsPseudoLipschitzFiniteOrder (fderiv ℝ (Function.uncurry ψ)) ∧
      r.HasPseudoLipschitzDerivNonlins := Iff.rfl

@[simp] theorem hasPseudoLipschitzDerivNonlins_append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃} :
    (b₁.append b₂).HasPseudoLipschitzDerivNonlins ↔
      b₁.HasPseudoLipschitzDerivNonlins ∧ b₂.HasPseudoLipschitzDerivNonlins := by
  induction b₁ <;> simp [*, and_assoc]

theorem HasPseudoLipschitzDerivNonlins.append {nv₁ ns₁ nv₂ ns₂ nv₃ ns₃ : ℕ}
    {b₁ : NexorTBody numMats nv₁ ns₁ nv₂ ns₂} {b₂ : NexorTBody numMats nv₂ ns₂ nv₃ ns₃}
    (h₁ : b₁.HasPseudoLipschitzDerivNonlins) (h₂ : b₂.HasPseudoLipschitzDerivNonlins) :
    (b₁.append b₂).HasPseudoLipschitzDerivNonlins :=
  hasPseudoLipschitzDerivNonlins_append.mpr ⟨h₁, h₂⟩

theorem HasPseudoLipschitzDerivNonlins.hasPseudoLipschitzNonlins
    {b : NexorTBody numMats nv ns nv' ns'} (hb : b.HasPseudoLipschitzDerivNonlins) :
    b.HasPseudoLipschitzNonlins := by
  induction b with
  | nil => exact hasPseudoLipschitzNonlins_nil
  | avg _ _ ih | matMul _ _ _ _ ih => exact ih hb
  | outerNonlin _ _ _ ih =>
      exact ⟨hasFDerivAt_isPseudoLipschitzFiniteOrder_of_hasPolynomialGrowth
        (fun z ↦ (hb.1 z).hasFDerivAt) hb.2.1.hasPolynomialGrowth, ih hb.2.2⟩

theorem HasPolySmoothNonlins.hasPseudoLipschitzDerivNonlins
    {b : NexorTBody numMats nv ns nv' ns'} (hb : b.HasPolySmoothNonlins) :
    b.HasPseudoLipschitzDerivNonlins := by
  induction b with
  | nil => exact hasPseudoLipschitzDerivNonlins_nil
  | avg _ _ ih | matMul _ _ _ _ ih => exact ih hb
  | outerNonlin _ _ _ ih =>
      exact ⟨hb.1.differentiable, hb.1.fderiv.isPseudoLipschitzFiniteOrder, ih hb.2⟩
end
end NexorTBody
/-- Combined index type for all initial matrix and vector entries at width `n`. -/
abbrev InitEntryIndex (hdr : NexorTHeader) (n : ℕ) : Type :=
  (Fin hdr.numInitMats × Fin n × Fin n) ⊕ (Fin hdr.numInitVecs × Fin n)

/-- Real-valued entry extractor indexed by `InitEntryIndex`. -/
def nexorTInitEntry {Ω : Type*} {hdr : NexorTHeader}
    (init : (n : ℕ) → Ω → NexorTInit hdr n) (n : ℕ) : InitEntryIndex hdr n → Ω → ℝ
  | .inl (m, i, j) => fun x ↦ (init n x).initMats m i j
  | .inr (v, i) => fun x ↦ (init n x).initVecs v i
section
variable {Ω : Type*} {hdr : NexorTHeader} (init : (n : ℕ) → Ω → NexorTInit hdr n) (n : ℕ)
theorem nexorTInitEntry_def : nexorTInitEntry init n = fun
    | .inl (m, i, j) => fun x ↦ (init n x).initMats m i j
    | .inr (v, i) => fun x ↦ (init n x).initVecs v i := by rfl

@[simp] theorem nexorTInitEntry_inl (m : Fin hdr.numInitMats) (i j : Fin n) (x : Ω) :
    nexorTInitEntry init n (.inl (m, i, j)) x = (init n x).initMats m i j := by rfl

@[simp] theorem nexorTInitEntry_inr (v : Fin hdr.numInitVecs) (i : Fin n) (x : Ω) :
    nexorTInitEntry init n (.inr (v, i)) x = (init n x).initVecs v i := by rfl
end
variable {Ω : Type*} [MeasurableSpace Ω]
section
variable (μ : Measure Ω) (hdr : NexorTHeader) (init : (n : ℕ) → Ω → NexorTInit hdr n)
/-- Independent initial matrix/vector entries with standard normal initial vector entries. -/
def HasStandardInitVecs : Prop := (∀ n, iIndepFun (nexorTInitEntry init n) μ) ∧
  (∀ n v i, HasLaw (fun x ↦ (init n x).initVecs v i) (gaussianReal 0 1) μ) ∧
  ∀ n c, AEMeasurable (fun x ↦ (init n x).initScalars c) μ

theorem hasStandardInitVecs_def : HasStandardInitVecs μ hdr init = ((∀ n, iIndepFun
    (nexorTInitEntry init n) μ) ∧ (∀ n v i, HasLaw (fun x ↦ (init n x).initVecs v i)
    (gaussianReal 0 1) μ) ∧ ∀ n c, AEMeasurable (fun x ↦ (init n x).initScalars c) μ) := by rfl

/-- Initial matrix entries are centered Gaussians with variance `1 / n`. -/
def HasGaussianInitMats : Prop := ∀ n, 1 ≤ n → ∀ m i j,
  HasLaw (fun x ↦ (init n x).initMats m i j) (gaussianReal 0 ⟨(n : ℝ)⁻¹, by positivity⟩) μ

theorem hasGaussianInitMats_def : HasGaussianInitMats μ hdr init = (∀ n, 1 ≤ n → ∀ m i j,
    HasLaw (fun x ↦ (init n x).initMats m i j)
      (gaussianReal 0 ⟨(n : ℝ)⁻¹, by positivity⟩) μ) := by rfl

/-- Initial scalars vanish almost surely and have uniformly bounded `L^p` moments. -/
def HasInitScalarMoments : Prop :=
  (∀ c, ∀ᵐ x ∂μ, Tendsto (fun n ↦ (init n x).initScalars c) atTop (nhds 0)) ∧
  ∀ c p, 1 ≤ p → ∃ C : ℝ, ∀ n, 1 ≤ n → Integrable (fun x ↦ |(init n x).initScalars c| ^ p) μ ∧
    ∫ x, |(init n x).initScalars c| ^ p ∂μ ≤ C

theorem hasInitScalarMoments_def : HasInitScalarMoments μ hdr init = ((∀ c, ∀ᵐ x ∂μ,
    Tendsto (fun n ↦ (init n x).initScalars c) atTop (nhds 0)) ∧ ∀ c p, 1 ≤ p → ∃ C : ℝ, ∀ n,
    1 ≤ n → Integrable (fun x ↦ |(init n x).initScalars c| ^ p) μ ∧
    ∫ x, |(init n x).initScalars c| ^ p ∂μ ≤ C) := by rfl

/-- Non-Gaussian matrix-entry moment regularity parameterized by exact vs bounded variance. -/
def HasNonGaussianMatMoments (exactVar : Bool) : Prop :=
  ∃ ν : ℕ → ℝ, (∀ k, 0 < ν k) ∧ ∀ n, 1 ≤ n → ∀ m i j,
    AEMeasurable (fun x ↦ (init n x).initMats m i j) μ ∧
    MemLp (fun x ↦ (init n x).initMats m i j) 2 μ ∧ (∫ x, (init n x).initMats m i j ∂μ = 0) ∧
    (if exactVar then variance (fun x ↦ (init n x).initMats m i j) μ = (n : ℝ)⁻¹
     else variance (fun x ↦ (init n x).initMats m i j) μ ≤ ν 2 * (n : ℝ)⁻¹) ∧
    ∀ k, 3 ≤ k → Integrable (fun x ↦ |(init n x).initMats m i j| ^ k) μ ∧
      ∫ x, |(init n x).initMats m i j| ^ k ∂μ ≤ ν k * (n : ℝ) ^ (-(k : ℝ) / 2)

theorem hasNonGaussianMatMoments_def (exactVar : Bool) :
    HasNonGaussianMatMoments μ hdr init exactVar = (∃ ν : ℕ → ℝ, (∀ k, 0 < ν k) ∧ ∀ n, 1 ≤ n →
    ∀ m i j, AEMeasurable (fun x ↦ (init n x).initMats m i j) μ ∧
    MemLp (fun x ↦ (init n x).initMats m i j) 2 μ ∧ (∫ x, (init n x).initMats m i j ∂μ = 0) ∧
    (if exactVar then variance (fun x ↦ (init n x).initMats m i j) μ = (n : ℝ)⁻¹
     else variance (fun x ↦ (init n x).initMats m i j) μ ≤ ν 2 * (n : ℝ)⁻¹) ∧ ∀ k, 3 ≤ k →
    Integrable (fun x ↦ |(init n x).initMats m i j| ^ k) μ ∧
    ∫ x, |(init n x).initMats m i j| ^ k ∂μ ≤ ν k * (n : ℝ) ^ (-(k : ℝ) / 2)) := by rfl
end
section
variable (μ : Measure Ω) (P : NexorTProgram) (init : (n : ℕ) → Ω → NexorTInit P.header n)
/-- Gaussian initial setup with vanishing initial scalars and pseudo-Lipschitz nonlinearities. -/
def HasGaussianInitials : Prop := HasStandardInitVecs μ P.header init ∧
  HasGaussianInitMats μ P.header init ∧
  (∀ c, ∀ᵐ x ∂μ, Tendsto (fun n ↦ (init n x).initScalars c) atTop (nhds 0)) ∧
  P.body.HasPseudoLipschitzNonlins

theorem hasGaussianInitials_def : HasGaussianInitials μ P init =
    (HasStandardInitVecs μ P.header init
    ∧ HasGaussianInitMats μ P.header init ∧ (∀ c, ∀ᵐ x ∂μ, Tendsto (fun n ↦
    (init n x).initScalars c) atTop (nhds 0)) ∧ P.body.HasPseudoLipschitzNonlins) := by rfl

/-- Gaussian initial setup with `õ(n^{-1/2})` initial scalars. -/
def HasUniformizedInitials : Prop := HasStandardInitVecs μ P.header init ∧
  HasGaussianInitMats μ P.header init ∧
  (∀ c, IsRandomScalarLittleOTilde μ (-1 / 2) (fun n x ↦ (init n x).initScalars c)) ∧
  P.body.HasPseudoLipschitzNonlins

theorem hasUniformizedInitials_def : HasUniformizedInitials μ P init = (HasStandardInitVecs μ
    P.header init ∧ HasGaussianInitMats μ P.header init ∧ (∀ c, IsRandomScalarLittleOTilde μ
    (-1 / 2) (fun n x ↦ (init n x).initScalars c)) ∧ P.body.HasPseudoLipschitzNonlins) := by rfl

/-- Non-Gaussian initial setup with exact `1 / n` matrix entry variance and smooth maps. -/
def HasNonGaussianInitials : Prop :=
  HasStandardInitVecs μ P.header init ∧ HasNonGaussianMatMoments μ P.header init true ∧
  HasInitScalarMoments μ P.header init ∧ P.body.HasPolySmoothNonlins

theorem hasNonGaussianInitials_def : HasNonGaussianInitials μ P init = (HasStandardInitVecs μ
    P.header init ∧ HasNonGaussianMatMoments μ P.header init true ∧
    HasInitScalarMoments μ P.header init ∧ P.body.HasPolySmoothNonlins) := by rfl

/-- Lax non-Gaussian setup with upper-bounded `O(1 / n)` matrix entry variance. -/
def HasLaxNonGaussianInitials : Prop :=
  HasStandardInitVecs μ P.header init ∧ HasNonGaussianMatMoments μ P.header init false ∧
  HasInitScalarMoments μ P.header init ∧ P.body.HasPolySmoothNonlins

theorem hasLaxNonGaussianInitials_def : HasLaxNonGaussianInitials μ P init = (HasStandardInitVecs μ
    P.header init ∧ HasNonGaussianMatMoments μ P.header init false ∧
    HasInitScalarMoments μ P.header init ∧ P.body.HasPolySmoothNonlins) := by rfl

/-- Every output vector of `P` has entrywise bounded moments of all orders. -/
def NexorTProgram.HasMomentBoundedVecs : Prop :=
  ∀ v : Fin P.outVecs, HasEntrywiseBoundedMoments μ (P.outVecSeq init v)

theorem NexorTProgram.hasMomentBoundedVecs_def : P.HasMomentBoundedVecs μ init =
    (∀ v : Fin P.outVecs, HasEntrywiseBoundedMoments μ (P.outVecSeq init v)) := by rfl
end
theorem HasUniformizedInitials.hasGaussianInitials {μ : Measure Ω} {P : NexorTProgram}
    {init : (n : ℕ) → Ω → NexorTInit P.header n} (h : HasUniformizedInitials μ P init) :
    HasGaussianInitials μ P init := by
  refine ⟨h.1, h.2.1, fun c ↦ ?_, h.2.2.2⟩
  filter_upwards [(isRandomScalarLittleOTilde_iff _ _ _).mp (h.2.2.1 c) (1 / 2) (by norm_num)]
    with x hx
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| hx.congr' <| (eventually_ge_atTop 1).mono
    fun n _ ↦ by rw [show (-(-1 / 2 : ℝ) - 1 / 2) = 0 by norm_num, Real.rpow_zero, one_mul]

theorem HasNonGaussianInitials.hasLaxNonGaussianInitials {μ : Measure Ω} {P : NexorTProgram}
    {init : (n : ℕ) → Ω → NexorTInit P.header n} (h : HasNonGaussianInitials μ P init) :
    HasLaxNonGaussianInitials μ P init := by
  rcases h with ⟨hStd, ⟨ν, hνpos, hMat⟩, hSc, hPoly⟩
  refine ⟨hStd, ⟨fun k ↦ if k = 2 then 1 else ν k,
    fun k ↦ by dsimp only; split_ifs <;> simp [hνpos k], fun n hn m i j ↦ ?_⟩, hSc, hPoly⟩
  obtain ⟨hm, h2, h0, hvar, hk⟩ := hMat n hn m i j; simp only [↓reduceIte] at hvar ⊢
  exact ⟨hm, h2, h0, by simp [hvar], fun k hk3 ↦ by simpa [show k ≠ 2 by omega] using hk k hk3⟩
end Setups

/-! ### 3. Limit Objects, Bra-Ket Operators, and Integrated Programs -/

section LimitObjects
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Metadata recorded at each `matMul` instruction in ket evaluation. -/
structure MatMulRecord (numMats nv₀ K : ℕ) where
  /-- Whether matrix is transposed. -/ tr : Bool
  /-- Matrix index. -/ mIdx : Fin numMats
  /-- Functional expression of the multiplier argument. -/ argFn : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ

/-- Output of structural ket evaluation: vector functionals, limit scalars, and hat/dot data. -/
structure KetEvalResult (numMats nv₀ nv ns K : ℕ) where
  /-- Vector ket representations. -/ vecFns : Fin nv → (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ
  /-- Deterministic scalar limits. -/ mathringScalars : Fin ns → ℝ
  /-- Recorded matrix-multiplication calls. -/ matMuls : Fin K → Option (MatMulRecord numMats nv₀ K)
  /-- Hat-ket coordinate projections. -/ hatFns : Fin K → (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ
  /-- Directional dot-ket functionals. -/ dotFns : Fin K → (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ
section
variable (μ : Measure Ω)
/-- Directional Stein expansion `dotket` associated with a matrix multiplier `(tr, mIdx)`. -/
def dotKetOfFn {numMats nv₀ K : ℕ} (initKets : Fin nv₀ → Ω → ℝ) (hatKets : Fin K → Ω → ℝ)
    (matMuls : Fin K → Option (MatMulRecord numMats nv₀ K)) (offset : ℕ) (tr : Bool)
    (mIdx : Fin numMats) (argFn : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ) :
    (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ :=
  fun z h ↦ ∑ j : Fin K, match matMuls j with
    | none => 0
    | some rj => if j.1 < offset ∧ rj.tr = !tr ∧ rj.mIdx = mIdx then rj.argFn z h *
        ∫ x, coordPartial j (fun h' ↦ argFn (fun i ↦ initKets i x) h') (fun k ↦ hatKets k x) ∂μ
      else 0

theorem dotKetOfFn_apply {numMats nv₀ K : ℕ} (zK : Fin nv₀ → Ω → ℝ) (hK : Fin K → Ω → ℝ)
    (mm : Fin K → Option (MatMulRecord numMats nv₀ K)) (off : ℕ) (tr : Bool) (m : Fin numMats)
    (af : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ) (z h) : dotKetOfFn μ zK hK mm off tr m af z h =
      ∑ j : Fin K, match mm j with
        | none => 0
        | some rj => if j.1 < off ∧ rj.tr = !tr ∧ rj.mIdx = m then rj.argFn z h *
            ∫ x, coordPartial j (fun h' ↦ af (fun i ↦ zK i x) h') (fun k ↦ hK k x) ∂μ
          else 0 := by rfl

/-- Structural construction of ket functions, hat/dot decompositions, and scalar limits. -/
def evalKetBody {numMats nv₀ nv ns nv' ns' K : ℕ} (initKets : Fin nv₀ → Ω → ℝ)
    (hatKets : Fin K → Ω → ℝ) : (b : NexorTBody numMats nv ns nv' ns') → (offset : ℕ) →
      offset + b.numMatMuls ≤ K → (Fin nv → (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ) → (Fin ns → ℝ) →
      (Fin K → Option (MatMulRecord numMats nv₀ K)) →
      (Fin K → (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ) →
      (Fin K → (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ) → KetEvalResult numMats nv₀ nv' ns' K
  | .nil, _, _, vecFns, mathringScalars, matMuls, hatFns, dotFns =>
      ⟨vecFns, mathringScalars, matMuls, hatFns, dotFns⟩
  | .avg vIdx rest, offset, hK, vecFns, mathringScalars, matMuls, hatFns, dotFns =>
      evalKetBody initKets hatKets rest offset (by simpa using hK) vecFns (Fin.snoc mathringScalars
        (∫ x, vecFns vIdx (fun i ↦ initKets i x) (fun k ↦ hatKets k x) ∂μ)) matMuls hatFns dotFns
  | .matMul tr mIdx vIdx rest, offset, hK, vecFns, mathringScalars, matMuls, hatFns, dotFns =>
      let idx : Fin K := ⟨offset, by rw [NexorTBody.numMatMuls_matMul] at hK; omega⟩
      let hatFn : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ := fun _ h ↦ h idx
      let dotFn := dotKetOfFn μ initKets hatKets matMuls offset tr mIdx (vecFns vIdx)
      evalKetBody initKets hatKets rest (offset + 1)
        (by rw [NexorTBody.numMatMuls_matMul] at hK; omega)
        (Fin.snoc vecFns fun z h ↦ hatFn z h + dotFn z h) mathringScalars
        (Function.update matMuls idx (some ⟨tr, mIdx, vecFns vIdx⟩))
        (Function.update hatFns idx hatFn) (Function.update dotFns idx dotFn)
  | .outerNonlin order ψ rest, offset, hK, vecFns, mathringScalars, matMuls, hatFns, dotFns =>
      let newFn : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ := fun z h ↦ ∫ xs : Fin order → Ω,
        ψ (Fin.cons (fun i ↦ vecFns i z h) (fun j i ↦ vecFns i (fun r ↦ initKets r (xs j))
          (fun k ↦ hatKets k (xs j)))) mathringScalars ∂(Measure.pi fun _ : Fin order ↦ μ)
      evalKetBody initKets hatKets rest offset (by simpa using hK)
        (Fin.snoc vecFns newFn) mathringScalars matMuls hatFns dotFns
section
variable {numMats nv₀ nv ns nv' ns' K : ℕ} (zK : Fin nv₀ → Ω → ℝ) (hK' : Fin K → Ω → ℝ)
@[simp] theorem evalKetBody_nil (off : ℕ)
    (hK : off + (NexorTBody.nil : NexorTBody numMats nv ns nv ns).numMatMuls ≤ K) (vf sc mm hf df) :
    evalKetBody μ zK hK' .nil off hK vf sc mm hf df = ⟨vf, sc, mm, hf, df⟩ := by rfl

@[simp] theorem evalKetBody_avg (v : Fin nv) (r : NexorTBody numMats nv (ns + 1) nv' ns')
    (off : ℕ) (hK : off + (NexorTBody.avg v r).numMatMuls ≤ K) (vf sc mm hf df) :
    evalKetBody μ zK hK' (.avg v r) off hK vf sc mm hf df = evalKetBody μ zK hK' r off
      (by simpa using hK) vf (Fin.snoc sc (∫ x, vf v (fun i ↦ zK i x) (fun k ↦ hK' k x) ∂μ))
      mm hf df := by rfl

@[simp] theorem evalKetBody_matMul (tr : Bool) (m : Fin numMats) (v : Fin nv)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') (off : ℕ)
    (hK : off + (NexorTBody.matMul tr m v r).numMatMuls ≤ K) (vf sc mm hf df) :
    evalKetBody μ zK hK' (.matMul tr m v r) off hK vf sc mm hf df =
      let idx : Fin K := ⟨off, by rw [NexorTBody.numMatMuls_matMul] at hK; omega⟩
      let hf' : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ := fun _ h ↦ h idx
      let df' := dotKetOfFn μ zK hK' mm off tr m (vf v)
      evalKetBody μ zK hK' r (off + 1) (by rw [NexorTBody.numMatMuls_matMul] at hK; omega)
        (Fin.snoc vf fun z h ↦ hf' z h + df' z h) sc
        (Function.update mm idx (some ⟨tr, m, vf v⟩))
        (Function.update hf idx hf') (Function.update df idx df') := by rfl

@[simp] theorem evalKetBody_outerNonlin (ord : ℕ)
    (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody numMats (nv + 1) ns nv' ns') (off : ℕ)
    (hK : off + (NexorTBody.outerNonlin ord ψ r).numMatMuls ≤ K) (vf sc mm hf df) :
    evalKetBody μ zK hK' (.outerNonlin ord ψ r) off hK vf sc mm hf df =
      evalKetBody μ zK hK' r off (by simpa using hK) (Fin.snoc vf fun z h ↦
        ∫ xs : Fin ord → Ω, ψ (Fin.cons (fun i ↦ vf i z h)
          (fun j i ↦ vf i (fun q ↦ zK q (xs j)) (fun k ↦ hK' k (xs j)))) sc
          ∂(Measure.pi fun _ : Fin ord ↦ μ)) sc mm hf df := by rfl
end
/-- Structural ket evaluation starting from initial kets and zero initial scalars. -/
def evalKetProgram (P : NexorTProgram) (initKets : Fin P.header.numInitVecs → Ω → ℝ)
    (hatKets : Fin P.body.numMatMuls → Ω → ℝ) : KetEvalResult
      P.header.numInitMats P.header.numInitVecs P.outVecs P.outScalars P.body.numMatMuls :=
  evalKetBody μ initKets hatKets P.body 0 (Nat.zero_add _).le
    (fun i z _ ↦ z i) (fun _ ↦ 0) (fun _ ↦ none) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)

theorem evalKetProgram_def (P : NexorTProgram) (zK : Fin P.header.numInitVecs → Ω → ℝ)
    (hK : Fin P.body.numMatMuls → Ω → ℝ) : evalKetProgram μ P zK hK =
    evalKetBody μ zK hK P.body 0 (Nat.zero_add _).le (fun i z _ ↦ z i) (fun _ ↦ 0)
      (fun _ ↦ none) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := by rfl

/-- Inner product `⟨x|y⟩ = E[ket_x ket_y]` on `(Ω, μ)`. -/
def ketInner (x y : Ω → ℝ) : ℝ := ∫ t, x t * y t ∂μ

theorem ketInner_def (x y : Ω → ℝ) : ketInner μ x y = ∫ t, x t * y t ∂μ := by rfl

/-- Gram matrix `⟨x|y⟩` for finite tuples of kets on `(Ω, μ)`. -/
def multiKetInner {k l : ℕ} (x : Fin k → Ω → ℝ) (y : Fin l → Ω → ℝ) : Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun i j ↦ ketInner μ (x i) (y j)

theorem multiKetInner_def {k l : ℕ} (x : Fin k → Ω → ℝ) (y : Fin l → Ω → ℝ) :
    multiKetInner μ x y = Matrix.of fun i j ↦ ketInner μ (x i) (y j) := by rfl

/-- Hat-ket covariance `𝟙(W = U) ⟨x|y⟩` across matrix-multiplication steps. -/
def hatCov {numMats nv₀ nv ns K : ℕ} (initKets : Fin nv₀ → Ω → ℝ) (hatKets : Fin K → Ω → ℝ)
    (res : KetEvalResult numMats nv₀ nv ns K) (j k : Fin K) : ℝ :=
  match res.matMuls j, res.matMuls k with
  | some rj, some rk => if rj.tr = rk.tr ∧ rj.mIdx = rk.mIdx then
      ketInner μ (fun x ↦ rj.argFn (fun i ↦ initKets i x) (fun r ↦ hatKets r x))
        (fun x ↦ rk.argFn (fun i ↦ initKets i x) (fun r ↦ hatKets r x)) else 0
  | _, _ => 0

theorem hatCov_def {numMats nv₀ nv ns K : ℕ} (zK : Fin nv₀ → Ω → ℝ) (hK : Fin K → Ω → ℝ)
    (res : KetEvalResult numMats nv₀ nv ns K) (j k : Fin K) : hatCov μ zK hK res j k =
      match res.matMuls j, res.matMuls k with
      | some rj, some rk => if rj.tr = rk.tr ∧ rj.mIdx = rk.mIdx then
          ketInner μ (fun x ↦ rj.argFn (fun i ↦ zK i x) (fun r ↦ hK r x))
            (fun x ↦ rk.argFn (fun i ↦ zK i x) (fun r ↦ hK r x)) else 0
      | _, _ => 0 := by rfl

/-- Jointly centered Gaussian family of random variables. -/
def IsJointCenteredGaussian {ι : Type*} (X : ι → Ω → ℝ) : Prop :=
  ∀ (s : Finset ι) (c : ι → ℝ),
    ∃ v : ℝ≥0, HasLaw (fun x ↦ ∑ i ∈ s, c i * X i x) (gaussianReal 0 v) μ

theorem isJointCenteredGaussian_def {ι : Type*} (X : ι → Ω → ℝ) : IsJointCenteredGaussian μ X =
    (∀ (s : Finset ι) (c : ι → ℝ),
      ∃ v : ℝ≥0, HasLaw (fun x ↦ ∑ i ∈ s, c i * X i x) (gaussianReal 0 v) μ) := by rfl

/-- Consistency predicate for a ket probability realization `(μ, initKets, hatKets)` of `P`. -/
def IsKetRealization (P : NexorTProgram) (initKets : Fin P.header.numInitVecs → Ω → ℝ)
    (hatKets : Fin P.body.numMatMuls → Ω → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ iIndepFun initKets μ ∧ (∀ i, HasLaw (initKets i) (gaussianReal 0 1) μ) ∧
  IndepFun (fun x i ↦ initKets i x) (fun x k ↦ hatKets k x) μ ∧ IsJointCenteredGaussian μ hatKets ∧
  (∀ j k, ketInner μ (hatKets j) (hatKets k) =
    hatCov μ initKets hatKets (evalKetProgram μ P initKets hatKets) j k)

theorem isKetRealization_def (P : NexorTProgram) (zK : Fin P.header.numInitVecs → Ω → ℝ)
    (hK : Fin P.body.numMatMuls → Ω → ℝ) : IsKetRealization μ P zK hK = (IsProbabilityMeasure μ ∧
      iIndepFun zK μ ∧ (∀ i, HasLaw (zK i) (gaussianReal 0 1) μ) ∧
      IndepFun (fun x i ↦ zK i x) (fun x k ↦ hK k x) μ ∧ IsJointCenteredGaussian μ hK ∧
      ∀ j k, ketInner μ (hK j) (hK k) = hatCov μ zK hK (evalKetProgram μ P zK hK) j k) := by rfl

/-- Initial matrix operator `opLim W` acting on `argFn` via `newHat + dotKet`. -/
def opLim {numMats nv₀ K : ℕ} (initKets : Fin nv₀ → Ω → ℝ) (hatKets : Fin K → Ω → ℝ)
    (matMuls : Fin K → Option (MatMulRecord numMats nv₀ K)) (offset : ℕ) (tr : Bool)
    (mIdx : Fin numMats) (argFn : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ) (newHat : Ω → ℝ) : Ω → ℝ :=
  fun x ↦ newHat x + dotKetOfFn μ initKets hatKets matMuls offset tr mIdx argFn
    (fun i ↦ initKets i x) (fun k ↦ hatKets k x)

theorem opLim_def {numMats nv₀ K : ℕ} (zK : Fin nv₀ → Ω → ℝ) (hK : Fin K → Ω → ℝ)
    (mm : Fin K → Option (MatMulRecord numMats nv₀ K)) (off : ℕ) (tr : Bool) (m : Fin numMats)
    (af : (Fin nv₀ → ℝ) → (Fin K → ℝ) → ℝ) (nh : Ω → ℝ) : opLim μ zK hK mm off tr m af nh =
      fun x ↦ nh x + dotKetOfFn μ zK hK mm off tr m af (fun i ↦ zK i x) (fun k ↦ hK k x) := by rfl

/-- Ket outer product operator `(|x⟩⟨y|_χ)|z⟩`. -/
def ketOuterProd {k : ℕ} (x y : Fin k → Ω → ℝ) (χ : Fin k → ℝ) (z : Ω → ℝ) : Ω → ℝ :=
  fun t ↦ ∑ i : Fin k, χ i * ketInner μ (y i) z * x i t

theorem ketOuterProd_def {k : ℕ} (x y : Fin k → Ω → ℝ) (χ : Fin k → ℝ) (z : Ω → ℝ) :
    ketOuterProd μ x y χ z = fun t ↦ ∑ i : Fin k, χ i * ketInner μ (y i) z * x i t := by rfl

@[simp] theorem ketOuterProd_apply {k : ℕ} (x y : Fin k → Ω → ℝ) (χ : Fin k → ℝ) (z : Ω → ℝ)
    (t : Ω) : ketOuterProd μ x y χ z t = ∑ i : Fin k, χ i * ketInner μ (y i) z * x i t := by rfl

/-- Nonlinear outer product integral operator `ϕ(|x⟩⟨y|_χ)|z⟩`. -/
def nonlinearOuterOp {k t : ℕ} (ϕ : (Fin t → ℝ) → ℝ) (x y : Fin t → Fin k → Ω → ℝ)
    (χ : Fin t → Fin k → ℝ) (z : Ω → ℝ) : Ω → ℝ :=
  fun s ↦ ∫ s' : Ω, ϕ (fun a ↦ ∑ i : Fin k, χ a i * x a i s * y a i s') * z s' ∂μ

theorem nonlinearOuterOp_def {k t : ℕ} (ϕ : (Fin t → ℝ) → ℝ) (x y : Fin t → Fin k → Ω → ℝ)
    (χ : Fin t → Fin k → ℝ) (z : Ω → ℝ) : nonlinearOuterOp μ ϕ x y χ z = fun s ↦
      ∫ s' : Ω, ϕ (fun a ↦ ∑ i : Fin k, χ a i * x a i s * y a i s') * z s' ∂μ := by rfl

@[simp] theorem nonlinearOuterOp_apply {k t : ℕ} (ϕ : (Fin t → ℝ) → ℝ)
    (x y : Fin t → Fin k → Ω → ℝ) (χ : Fin t → Fin k → ℝ) (z : Ω → ℝ) (s : Ω) :
    nonlinearOuterOp μ ϕ x y χ z s =
      ∫ s' : Ω, ϕ (fun a ↦ ∑ i : Fin k, χ a i * x a i s * y a i s') * z s' ∂μ := by rfl

theorem nonlinearOuterOp_id_eq_ketOuterProd {k : ℕ} (x y : Fin k → Ω → ℝ) (χ : Fin k → ℝ)
    (z : Ω → ℝ) (hint : ∀ i : Fin k, Integrable (fun s' ↦ y i s' * z s') μ) :
    nonlinearOuterOp μ (fun v : Fin 1 → ℝ ↦ v 0) (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ χ) z =
      ketOuterProd μ x y χ z := by
  funext s; simp only [nonlinearOuterOp_apply, ketOuterProd_apply, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun i _ ↦ ((hint i).const_mul (x i s)).const_mul (χ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, ketInner_def]; ring
end
/-- Assignment of operators, initial kets, and initial scalars for ∞-width evaluation. -/
structure KetAssignment (Ω : Type*) (hdr : NexorTHeader) where
  /-- Operator assigned to each initial matrix and transpose bit. -/
  assignMat : Bool → Fin hdr.numInitMats → (Ω → ℝ) → (Ω → ℝ)
  /-- Ket assigned to each initial vector. -/ assignVec : Fin hdr.numInitVecs → Ω → ℝ
  /-- Limit scalar assigned to each initial scalar. -/ assignScalar : Fin hdr.numInitScalars → ℝ
namespace KetAssignment
/-- Recursive evaluation of a program body under a `KetAssignment`. -/
def evalBody (μ : Measure Ω) {hdr : NexorTHeader} (Θ : KetAssignment Ω hdr)
    {nv ns nv' ns' : ℕ} : NexorTBody hdr.numInitMats nv ns nv' ns' →
      (Fin nv → Ω → ℝ) → (Fin ns → ℝ) → (Fin nv' → Ω → ℝ) × (Fin ns' → ℝ)
  | .nil, vs, sc => (vs, sc)
  | .avg vIdx rest, vs, sc => evalBody μ Θ rest vs (Fin.snoc sc (∫ t, vs vIdx t ∂μ))
  | .matMul tr mIdx vIdx rest, vs, sc =>
      evalBody μ Θ rest (Fin.snoc vs (Θ.assignMat tr mIdx (vs vIdx))) sc
  | .outerNonlin order ψ rest, vs, sc => evalBody μ Θ rest (Fin.snoc vs fun t ↦
      ∫ ts : Fin order → Ω, ψ (Fin.cons (fun i ↦ vs i t) (fun j i ↦ vs i (ts j))) sc
        ∂(Measure.pi fun _ : Fin order ↦ μ)) sc
section
variable (μ : Measure Ω) {hdr : NexorTHeader} (Θ : KetAssignment Ω hdr) {nv ns nv' ns' : ℕ}
  (vs : Fin nv → Ω → ℝ) (sc : Fin ns → ℝ)
@[simp] theorem evalBody_nil : Θ.evalBody μ .nil vs sc = (vs, sc) := by rfl

@[simp] theorem evalBody_avg (v : Fin nv) (r : NexorTBody hdr.numInitMats nv (ns + 1) nv' ns') :
    Θ.evalBody μ (.avg v r) vs sc = Θ.evalBody μ r vs (Fin.snoc sc (∫ t, vs v t ∂μ)) := by rfl

@[simp] theorem evalBody_matMul (tr : Bool) (m : Fin hdr.numInitMats) (v : Fin nv)
    (r : NexorTBody hdr.numInitMats (nv + 1) ns nv' ns') : Θ.evalBody μ (.matMul tr m v r) vs sc =
      Θ.evalBody μ r (Fin.snoc vs (Θ.assignMat tr m (vs v))) sc := by rfl

@[simp] theorem evalBody_outerNonlin (ord : ℕ)
    (ψ : (Fin (ord + 1) → Fin nv → ℝ) → (Fin ns → ℝ) → ℝ)
    (r : NexorTBody hdr.numInitMats (nv + 1) ns nv' ns') :
    Θ.evalBody μ (.outerNonlin ord ψ r) vs sc = Θ.evalBody μ r (Fin.snoc vs fun t ↦
      ∫ ts : Fin ord → Ω, ψ (Fin.cons (fun i ↦ vs i t) (fun j i ↦ vs i (ts j))) sc
        ∂(Measure.pi fun _ : Fin ord ↦ μ)) sc := by rfl
end
/-- Infinite-width output kets and scalars assigned by `Θ` to `P`. -/
def eval (μ : Measure Ω) (P : NexorTProgram) (Θ : KetAssignment Ω P.header) :
    (Fin P.outVecs → Ω → ℝ) × (Fin P.outScalars → ℝ) :=
  evalBody μ Θ P.body Θ.assignVec Θ.assignScalar

theorem eval_def (μ : Measure Ω) (P : NexorTProgram) (Θ : KetAssignment Ω P.header) :
    Θ.eval μ P = evalBody μ Θ P.body Θ.assignVec Θ.assignScalar := by rfl
end KetAssignment
namespace UniformizedNexorTProgram
/-- Construct the integrated `UniformizedNetsorTProgram` of a `UniformizedNexorTProgram`. -/
@[expose] def integratedProgram (μ : Measure Ω) (U : UniformizedNexorTProgram)
    (initKets : Fin U.numInitVecs → Ω → ℝ)
    (hatKets : Fin U.toNexorTProgram.body.numMatMuls → Ω → ℝ) : UniformizedNetsorTProgram :=
  let P := U.toNexorTProgram; let res := evalKetProgram μ P initKets hatKets
  { numMats := U.numMats, numInitVecs := U.numInitVecs, numInitScalars := U.numInitScalars
    numSteps := U.numSteps, matTr := U.matTr, matIdx := U.matIdx
    nonlin := fun t x _ ↦ ∫ xs : Fin (U.order t) → Ω,
      U.nonlin t (Fin.cons x fun p (j : Fin (U.numInitVecs + t.1)) ↦
          let idx : Fin P.outVecs := ⟨(uniformizedGIndex U.numInitVecs j).1, by
            have h := (uniformizedGIndex U.numInitVecs j).isLt; simp only [P]; simp; omega⟩
          res.vecFns idx (fun i ↦ initKets i (xs p)) (fun k ↦ hatKets k (xs p)))
        (fun c : Fin (U.numInitScalars + t.1) ↦
          res.mathringScalars ⟨c.1, by simp only [P]; simp; omega⟩)
        ∂(Measure.pi fun _ : Fin (U.order t) ↦ μ) }
section
variable (μ : Measure Ω) (U : UniformizedNexorTProgram) (zK : Fin U.numInitVecs → Ω → ℝ)
  (hK : Fin U.toNexorTProgram.body.numMatMuls → Ω → ℝ)
@[simp] theorem integratedProgram_numMats : (U.integratedProgram μ zK hK).numMats = U.numMats := rfl

@[simp] theorem integratedProgram_numInitVecs :
    (U.integratedProgram μ zK hK).numInitVecs = U.numInitVecs := rfl

@[simp] theorem integratedProgram_numInitScalars :
    (U.integratedProgram μ zK hK).numInitScalars = U.numInitScalars := rfl

@[simp] theorem integratedProgram_numSteps :
    (U.integratedProgram μ zK hK).numSteps = U.numSteps := rfl

@[simp] theorem integratedProgram_matTr : (U.integratedProgram μ zK hK).matTr = U.matTr := rfl

@[simp] theorem integratedProgram_matIdx : (U.integratedProgram μ zK hK).matIdx = U.matIdx := rfl

@[simp] theorem integratedProgram_nonlin (t : Fin U.numSteps)
    (x : Fin (U.numInitVecs + t.1) → ℝ) (sc : Fin U.numInitScalars → ℝ) :
    (U.integratedProgram μ zK hK).nonlin t x sc = let P := U.toNexorTProgram
      let res := evalKetProgram μ P zK hK; ∫ xs : Fin (U.order t) → Ω,
        U.nonlin t (Fin.cons x fun p (j : Fin (U.numInitVecs + t.1)) ↦
            res.vecFns ⟨(uniformizedGIndex U.numInitVecs j).1, by
              have h := (uniformizedGIndex U.numInitVecs j).isLt; simp only [P]; simp; omega⟩
              (fun i ↦ zK i (xs p)) (fun k ↦ hK k (xs p)))
          (fun c : Fin (U.numInitScalars + t.1) ↦
            res.mathringScalars ⟨c.1, by simp only [P]; simp; omega⟩)
        ∂(Measure.pi fun _ : Fin (U.order t) ↦ μ) := rfl
end
end UniformizedNexorTProgram
theorem isNetsorT_integratedProgram (μ : Measure Ω) (U : UniformizedNexorTProgram)
    (zK : Fin U.numInitVecs → Ω → ℝ) (hK : Fin U.toNexorTProgram.body.numMatMuls → Ω → ℝ) :
    IsNetsorT (U.integratedProgram μ zK hK).toNexorTProgram :=
  isNetsorT_uniformizedNetsorTProgram _
end LimitObjects

/-! ### 4. Master Theorem Statement and abcd-Parameterization Exponents -/

section MasterTheoremAndABCD
section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : NexorTProgram)
  (init : (n : ℕ) → Ω → NexorTInit P.header n) (mathringScalars : Fin P.outScalars → ℝ)
/-- Almost-sure convergence of output scalars of `P` to `mathringScalars`. -/
abbrev OutputScalarsASTendsto : Prop :=
  ∀ c, ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.evalScalars (init n x) c) atTop (nhds (mathringScalars c))

/-- Almost-sure `õ(n^{-1/2})` error rate for output scalars of `P`. -/
abbrev OutputScalarsLittleOTilde : Prop := ∀ c,
  IsRandomScalarLittleOTilde μ (-1 / 2) (fun n x ↦ P.evalScalars (init n x) c - mathringScalars c)

/-- `L^p` convergence of output scalars of `P` to `mathringScalars` for all `p ≥ 1`. -/
abbrev OutputScalarsLpTendsto : Prop := ∀ (c : Fin P.outScalars) (p : ℝ), 1 ≤ p →
  Tendsto (fun n ↦ ∫ x, |P.evalScalars (init n x) c - mathringScalars c| ^ p ∂μ) atTop (nhds 0)
end
/-- Asymptotic limit property for `NexorT` programs: under either Gaussian or non-Gaussian
initializations and a ket realization, program scalars converge almost surely to `mathringScalars`
(and in `L^p` for all `p ≥ 1` in the non-Gaussian setup), upgrading to `õ(n^{-1/2})` when initial
scalars are `õ(n^{-1/2})`. -/
def NexorTMasterLimit.{v, w} : Prop := ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : NexorTProgram) (init : (n : ℕ) → Ω → NexorTInit P.header n)
    {Ω_ket : Type w} [MeasurableSpace Ω_ket] (μ_ket : Measure Ω_ket)
    (zK : Fin P.header.numInitVecs → Ω_ket → ℝ) (hK : Fin P.body.numMatMuls → Ω_ket → ℝ),
    IsKetRealization μ_ket P zK hK → let res := evalKetProgram μ_ket P zK hK
    (HasGaussianInitials μ P init → OutputScalarsASTendsto μ P init res.mathringScalars ∧
      ((∀ c₀, IsRandomScalarLittleOTilde μ (-1 / 2) (fun n x ↦ (init n x).initScalars c₀)) →
        OutputScalarsLittleOTilde μ P init res.mathringScalars)) ∧
    (HasNonGaussianInitials μ P init → OutputScalarsASTendsto μ P init res.mathringScalars ∧
      OutputScalarsLpTendsto μ P init res.mathringScalars ∧ ((∀ c₀, IsRandomScalarLittleOTilde μ
        (-1 / 2) (fun n x ↦ (init n x).initScalars c₀)) →
        OutputScalarsLittleOTilde μ P init res.mathringScalars))

@[simp] theorem nexorTMasterLimit_def.{v, w} : NexorTMasterLimit.{v, w} =
    (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : NexorTProgram)
    (init : (n : ℕ) → Ω → NexorTInit P.header n) {Ω_ket : Type w} [MeasurableSpace Ω_ket]
    (μ_ket : Measure Ω_ket) (zK : Fin P.header.numInitVecs → Ω_ket → ℝ)
    (hK : Fin P.body.numMatMuls → Ω_ket → ℝ), IsKetRealization μ_ket P zK hK →
    let res := evalKetProgram μ_ket P zK hK
    (HasGaussianInitials μ P init → OutputScalarsASTendsto μ P init res.mathringScalars ∧
      ((∀ c₀, IsRandomScalarLittleOTilde μ (-1 / 2) (fun n x ↦ (init n x).initScalars c₀)) →
        OutputScalarsLittleOTilde μ P init res.mathringScalars)) ∧
    (HasNonGaussianInitials μ P init → OutputScalarsASTendsto μ P init res.mathringScalars ∧
      OutputScalarsLpTendsto μ P init res.mathringScalars ∧ ((∀ c₀, IsRandomScalarLittleOTilde μ
        (-1 / 2) (fun n x ↦ (init n x).initScalars c₀)) →
        OutputScalarsLittleOTilde μ P init res.mathringScalars))) := by rfl

/-- Width-scaling exponent tuple `(a_l, b_l, c_l, d_l)_{l=0}^L` for `L`-layer MLPs. -/
@[ext] structure ABCDParam (L : ℕ) where
  /-- Weight-multiplier exponent `a_l`. -/ a : Fin (L + 1) → ℝ
  /-- Initialization std-dev exponent `b_l`. -/ b : Fin (L + 1) → ℝ
  /-- Learning-rate exponent `c_l`. -/ c : Fin (L + 1) → ℝ
  /-- Output-scaling exponent `d_l`. -/ d : Fin (L + 1) → ℝ

/-- Layer update exponent `r_l`. -/
def abcdLayerScale {L : ℕ} (p : ABCDParam L) (l : Fin (L + 1)) : ℝ :=
  if l.1 = 0 then p.c l + p.a l else p.c l + p.a l - 1

theorem abcdLayerScale_def {L : ℕ} (p : ABCDParam L) (l : Fin (L + 1)) :
    abcdLayerScale p l = if l.1 = 0 then p.c l + p.a l else p.c l + p.a l - 1 := by rfl

/-- Minimal feature-update exponent `r = min_{l < L} r_l`. -/
def abcdFeatureScale {L : ℕ} (p : ABCDParam L) : ℝ := if h : 0 < L then
  Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun l : Fin L ↦ abcdLayerScale p l.castSucc) else 0

theorem abcdFeatureScale_def {L : ℕ} (p : ABCDParam L) : abcdFeatureScale p = if h : 0 < L then
    Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun l : Fin L ↦ abcdLayerScale p l.castSucc)
  else 0 := by rfl

/-- Deterministic equicontinuity transfer on `Metric.ball c₀ r`. -/
theorem tendsto_of_uniform_lipschitzOn_ball {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (θ : ℕ → Ω → (Fin m → ℝ) → ℝ) (c : ℕ → Ω → (Fin m → ℝ)) (c₀ : Fin m → ℝ)
    (L : ℝ) {r : ℝ} (hr : 0 < r)
    (hLip : ∀ᵐ x ∂μ, ∃ K : ℝ≥0, ∀ n : ℕ, LipschitzOnWith K (θ n x) (Metric.ball c₀ r))
    (hAt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ θ n x c₀) atTop (nhds L))
    (hArg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ c n x) atTop (nhds c₀)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ θ n x (c n x)) atTop (nhds L) := by
  filter_upwards [hLip, hAt, hArg] with x ⟨K, hK⟩ hx_at hx_arg
  suffices hd : Tendsto (fun n ↦ θ n x (c n x) -
    θ n x c₀) atTop (nhds 0) by simpa using hd.add hx_at
  rw [Metric.tendsto_atTop]; intro ε hε; have hKp : 0 < (K : ℝ) + 1 := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hx_arg.eventually (Metric.ball_mem_nhds c₀ hr))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hx_arg (ε / ((K : ℝ) + 1)) (div_pos hε hKp)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := (hK n).dist_le_mul (c n x) (hN₁ n (le_of_max_le_left hn)) c₀ (Metric.mem_ball_self hr)
  have h2 := mul_le_mul_of_nonneg_left (hN₂ n (le_of_max_le_right hn)).le K.2
  rw [Real.dist_eq, sub_zero]; rw [Real.dist_eq] at h1
  exact h1.trans_lt (h2.trans_lt (by
    rw [mul_div_left_comm]; exact mul_lt_of_lt_one_right hε ((div_lt_one hKp).mpr (lt_add_one _))))
end MasterTheoremAndABCD

/-! ### 5. Concrete Finite-Width Evaluations and Non-Vacuity Witnesses -/
section Witnesses
/-- Concrete `2`-instruction `NetsorT` program averaging squares. -/
@[expose] def twoStepNetsorT : NexorTProgram :=
  ⟨⟨0, 1, 0⟩, 2, 1, .outerNonlin 0 (fun r _ ↦ (r 0 0) ^ 2) (.avg ⟨1, Nat.lt_succ_self 1⟩ .nil)⟩

theorem isNetsorT_twoStepNetsorT : IsNetsorT twoStepNetsorT := by
  rw [isNetsorT_def]; dsimp only [twoStepNetsorT]; simp

theorem twoStepNetsorT_eval_two (x : Fin 2 → ℝ) :
    twoStepNetsorT.evalScalars ⟨Fin.elim0, fun _ ↦ x, Fin.elim0⟩ ⟨0, Nat.one_pos⟩ =
      ((x 0) ^ 2 + (x 1) ^ 2) / 2 := by
  simp only [twoStepNetsorT, NexorTProgram.evalScalars_apply, NexorTProgram.eval_apply,
    NexorTBody.eval_outerNonlin, NexorTBody.eval_avg, NexorTBody.eval_nil,
    NexorTInit.toExecState_vecs, NexorTInit.toExecState_scalars, pow_zero, div_one, one_mul,
    Fintype.sum_unique, Fin.cons_zero, Fin.sum_univ_two, Fin.isValue]
  rw [show (⟨0, Nat.one_pos⟩ : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last,
    show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; ring

/-- Concrete `2`-instruction strict `NexorT` (`order = 1`) program computing `(avg x)^2`. -/
@[expose] def twoStepNexorT : NexorTProgram :=
  ⟨⟨0, 1, 0⟩, 2, 1, .outerNonlin 1 (fun r _ ↦ r 0 0 * r 1 0) (.avg ⟨1, Nat.lt_succ_self 1⟩ .nil)⟩

theorem not_isNetsorT_twoStepNexorT : ¬ IsNetsorT twoStepNexorT := by
  rw [isNetsorT_def]; dsimp only [twoStepNexorT]; simp

theorem twoStepNexorT_eval_two (x : Fin 2 → ℝ) :
    twoStepNexorT.evalScalars ⟨Fin.elim0, fun _ ↦ x, Fin.elim0⟩ ⟨0, Nat.one_pos⟩ =
      ((x 0 + x 1) / 2) ^ 2 := by
  simp only [twoStepNexorT, NexorTProgram.evalScalars_apply, NexorTProgram.eval_apply,
    NexorTBody.eval_outerNonlin, NexorTBody.eval_avg, NexorTBody.eval_nil,
    NexorTInit.toExecState_vecs, NexorTInit.toExecState_scalars, pow_one, Nat.reduceAdd,
    Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one, Fin.isValue]
  rw [show (⟨0, Nat.one_pos⟩ : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last,
    show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  have hs (a : Fin 2) : ∑ β : Fin 1 → Fin 2, x a * x (β 0) = x a * (x 0 + x 1) := by
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]; simp [Fin.sum_univ_two]; ring
  simp only [hs]; ring

/-- Infinite i.i.d. standard Gaussian product probability measure on `ℕ → ℝ`. -/
def stdGaussianInfinitePi : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

theorem stdGaussianInfinitePi_def :
    stdGaussianInfinitePi = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdGaussianInfinitePi :
    IsProbabilityMeasure stdGaussianInfinitePi :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private def rademacherMeasure : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

private lemma isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure :=
  ⟨by simp only [rademacherMeasure, smul_apply, add_apply, measure_univ, smul_eq_mul]
      rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private lemma integral_rademacherMeasure (f : ℝ → ℝ) :
    ∫ u, f u ∂rademacherMeasure = (2 : ℝ)⁻¹ * (f 1 + f (-1)) := by
  rw [rademacherMeasure, integral_smul_measure,
    integral_add_measure (integrable_dirac (by norm_num)) (integrable_dirac (by norm_num)),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma rademacher_hasLaw_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : HasLaw g rademacherMeasure μ) {n : ℕ} (hn : 1 ≤ n) :
    let f := fun x ↦ (Real.sqrt n)⁻¹ * g x
    AEMeasurable f μ ∧ MemLp f 2 μ ∧ (∫ x, f x ∂μ = 0) ∧ variance f μ = (n : ℝ)⁻¹ ∧
    ∀ k : ℕ, 3 ≤ k → Integrable (fun x ↦ |f x| ^ k) μ ∧
      ∫ x, |f x| ^ k ∂μ ≤ 1 * (n : ℝ) ^ (-(k : ℝ) / 2) := by
  have hm : AEMeasurable (fun x ↦ (Real.sqrt n)⁻¹ * g x) μ := hg.aemeasurable.const_mul _
  have hs : MeasurableSet {u : ℝ | |u| ≠ 1} := by measurability
  have hae1 : ∀ᵐ x ∂μ, |g x| = 1 := ae_of_ae_map hg.aemeasurable <| by
    rw [hg.map_eq, ae_iff, rademacherMeasure, smul_apply, add_apply,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]; simp
  have hbd : ∀ᵐ x ∂μ, ‖(Real.sqrt n)⁻¹ * g x‖ ≤ 1 := hae1.mono fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_mul, hx, mul_one, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have _ := isProbabilityMeasure_rademacherMeasure
  refine ⟨hm, (memLp_top_of_bound hm.aestronglyMeasurable 1 hbd).mono_exponent le_top,
    by rw [integral_const_mul, hg.integral_eq, integral_rademacherMeasure]; norm_num,
    by rw [variance_const_mul, hg.variance_eq, variance_of_integral_eq_zero aemeasurable_id
         (by rw [integral_rademacherMeasure]; norm_num), integral_rademacherMeasure]
       norm_num [inv_pow, Real.sq_sqrt n.cast_nonneg], fun k _ ↦ ?_⟩
  have hae : ∀ᵐ x ∂μ, |(Real.sqrt n)⁻¹ * g x| ^ k = (n : ℝ) ^ (-(k : ℝ) / 2) :=
    hae1.mono fun x hx ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity), hx, mul_one, Real.sqrt_eq_rpow,
        ← Real.rpow_neg n.cast_nonneg, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]
      congr 1; ring
  exact ⟨(integrable_const _).congr (hae.mono fun _ h ↦ h.symm),
    by rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def, measure_univ]; simp⟩

private lemma infinitePi_proj_law_and_indep {ι : Type*} [Fintype ι] {X : ℕ → Type*}
    [∀ k, MeasurableSpace (X k)] {ν : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (ν k)]
    {n : ℕ} {π : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (π i)] (proj : X n → ι → ℝ)
    (hm : Measurable proj) (hmap : (ν n).map proj = Measure.pi π) :
    (∀ i, HasLaw (fun x : ∀ k, X k ↦ proj (x n) i) (π i) (Measure.infinitePi ν)) ∧
    ∀ (e : ι → ℝ → ℝ), (∀ i, Measurable (e i)) →
      iIndepFun (fun i (x : ∀ k, X k) ↦ e i (proj (x n) i)) (Measure.infinitePi ν) := by
  classical
  have hJ : (Measure.infinitePi ν).map (proj ∘ Function.eval n) = Measure.pi π := by
    rw [← Measure.map_map hm (measurable_pi_apply n), Measure.infinitePi_map_eval, hmap]
  have hL (i) : HasLaw (fun x : ∀ k, X k ↦ proj (x n) i) (π i) (Measure.infinitePi ν) :=
    ⟨((measurable_pi_apply i).comp (hm.comp (measurable_pi_apply n))).aemeasurable, by
      change (Measure.infinitePi ν).map (Function.eval i ∘ (proj ∘ Function.eval n)) = π i
      rw [← Measure.map_map (measurable_pi_apply i) (hm.comp (measurable_pi_apply n)), hJ,
        Measure.pi_map_eval]; simp⟩
  exact ⟨hL, fun e he ↦ ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hL i).aemeasurable).mpr <| by
    change (Measure.infinitePi ν).map (proj ∘ Function.eval n) = _
    rw [hJ]; congr 1; funext i; exact (hL i).map_eq.symm).comp e he⟩

/-- Non-vacuity witness: nontrivial `NexorTProgram` supporting Gaussian & non-Gaussian setups. -/
theorem exists_gaussian_nongaussian_init_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : NexorTProgram) (initG initNG : (n : ℕ) → Ω → NexorTInit P.header n),
      0 < P.header.numInitMats ∧ 0 < P.header.numInitVecs ∧ 0 < P.header.numInitScalars ∧
      HasUniformizedInitials μ P initG ∧ HasGaussianInitials μ P initG ∧
      HasNonGaussianInitials μ P initNG ∧ HasLaxNonGaussianInitials μ P initNG := by
  let hdr : NexorTHeader := ⟨1, 1, 1⟩
  let P : NexorTProgram := ⟨hdr, 2, 2, .matMul false 0 0 (.avg ⟨1, Nat.lt_succ_self 1⟩ .nil)⟩
  let Ω := (n : ℕ) → (InitEntryIndex hdr n → ℝ) × (InitEntryIndex hdr n → ℝ)
  let μNG (n : ℕ) : InitEntryIndex hdr n → Measure ℝ
    | .inl _ => rademacherMeasure | .inr _ => gaussianReal 0 1
  have _ (n : ℕ) (e : InitEntryIndex hdr n) : IsProbabilityMeasure (μNG n e) := by
    cases e <;> [exact isProbabilityMeasure_rademacherMeasure; infer_instance]
  let ν (n : ℕ) :=
    (Measure.pi fun _ : InitEntryIndex hdr n ↦ gaussianReal 0 1).prod (Measure.pi (μNG n))
  let μ : Measure Ω := Measure.infinitePi ν
  let mkI (n : ℕ) (s : InitEntryIndex hdr n → ℝ) : NexorTInit hdr n :=
    ⟨fun _ ↦ 0, fun v i ↦ s (.inr (v, i)),
     fun m ↦ Matrix.of fun i j ↦ (Real.sqrt n)⁻¹ * s (.inl (m, i, j))⟩
  let initG (n : ℕ) (x : Ω) := mkI n (x n).1; let initNG (n : ℕ) (x : Ω) := mkI n (x n).2
  have hG (n : ℕ) := infinitePi_proj_law_and_indep (ν := ν) Prod.fst measurable_fst
    (by simp [ν] : (ν n).map Prod.fst = Measure.pi fun _ ↦ gaussianReal 0 1)
  have hNGP (n : ℕ) := infinitePi_proj_law_and_indep (ν := ν) Prod.snd measurable_snd
    (by simp [ν] : (ν n).map Prod.snd = Measure.pi (μNG n))
  let e (n : ℕ) : InitEntryIndex hdr n → ℝ → ℝ
    | .inl _ => ((Real.sqrt n)⁻¹ * ·) | .inr _ => id
  have he (n) (i : InitEntryIndex hdr n) : Measurable (e n i) := by cases i <;> fun_prop
  have hIG (n) : iIndepFun (nexorTInitEntry initG n) μ := ((hG n).2 (e n) (he n)).congr
    fun i ↦ Eventually.of_forall fun _ ↦ by rcases i with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl
  have hING (n) : iIndepFun (nexorTInitEntry initNG n) μ := ((hNGP n).2 (e n) (he n)).congr
    fun i ↦ Eventually.of_forall fun _ ↦ by rcases i with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl
  have hU : HasUniformizedInitials μ P initG :=
    ⟨⟨hIG, fun n v i ↦ (hG n).1 (.inr (v, i)), fun _ _ ↦ aemeasurable_const⟩,
      fun n _ m i j ↦ ⟨((hG n).1 (.inl (m, i, j))).aemeasurable.const_mul _, by
        dsimp only [initG, mkI, Matrix.of_apply]
        rw [(gaussianReal_const_mul ((hG n).1 (.inl (m, i, j))) (Real.sqrt n)⁻¹).map_eq, mul_zero]
        exact congrArg (gaussianReal 0) <|
          Subtype.ext (by simp [inv_pow, Real.sq_sqrt n.cast_nonneg])⟩,
      fun _ ↦ isRandomScalarLittleOTilde_zero μ (-1 / 2), by simp [P]⟩
  have hNG : HasNonGaussianInitials μ P initNG :=
    ⟨⟨hING, fun n v i ↦ (hNGP n).1 (.inr (v, i)), fun _ _ ↦ aemeasurable_const⟩,
      ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun n hn m i j ↦ by
        simpa [initNG, mkI] using rademacher_hasLaw_moments ((hNGP n).1 (.inl (m, i, j))) hn⟩,
      ⟨fun _ ↦ Eventually.of_forall fun _ ↦ tendsto_const_nhds, fun _ p hp ↦ ⟨1, fun _ _ ↦
        ⟨by simp [initNG, mkI], by simp [initNG, mkI, show p ≠ 0 by omega]⟩⟩⟩, by simp [P]⟩
  exact ⟨Ω, inferInstance, μ, inferInstance, P, initG, initNG, by decide, by decide, by decide,
    hU, hU.hasGaussianInitials, hNG, hNG.hasLaxNonGaussianInitials⟩

/-- Non-vacuity witness: there exists an `IsKetRealization` with `0 < numMatMuls`. -/
theorem exists_ketRealization_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (P : NexorTProgram)
      (initKets : Fin P.header.numInitVecs → Ω → ℝ) (hatKets : Fin P.body.numMatMuls → Ω → ℝ),
      0 < P.body.numMatMuls ∧ 0 < P.outVecs ∧ 0 < P.outScalars ∧
      IsKetRealization μ P initKets hatKets := by
  let P : NexorTProgram := ⟨⟨0, 1, 1⟩, 2, 1, .matMul false 0 0 (.avg ⟨1, Nat.lt_succ_self 1⟩ .nil)⟩
  let Ω := Fin 2 → ℝ; let μ : Measure Ω := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let zK : Fin P.header.numInitVecs → Ω → ℝ := fun _ x ↦ x 0
  let hK : Fin P.body.numMatMuls → Ω → ℝ := fun _ x ↦ x 1
  have hpi : iIndepFun (fun i (x : Ω) ↦ x i) μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hLaw (j : Fin 2) : HasLaw (fun x : Ω ↦ x j) (gaussianReal 0 1) μ :=
    ⟨(measurable_pi_apply j).aemeasurable,
      by simpa using Measure.pi_map_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) j⟩
  let j₀ : Fin P.body.numMatMuls := ⟨0, by dsimp [P]; decide⟩
  have hj₀ (a : Fin P.body.numMatMuls) : a = j₀ :=
    Fin.ext (by have := a.isLt; simp [P, j₀, NexorTBody.numMatMuls] at *; omega)
  refine ⟨Ω, inferInstance, μ, P, zK, hK, by decide, by decide, by decide, inferInstance,
    hpi.precomp (g := fun _ : Fin P.header.numInitVecs ↦ (0 : Fin 2))
      (fun a b _ ↦ Fin.ext (by have := a.isLt; have := b.isLt; dsimp [P] at *; omega)),
    fun _ ↦ hLaw 0, (hpi.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
      (Measurable.of_eval fun _ ↦ measurable_id) (Measurable.of_eval fun _ ↦ measurable_id), ?_, ?_⟩
  · intro s c; by_cases hs : j₀ ∈ s
    · have hs' : (fun x : Ω ↦ ∑ i ∈ s, c i * hK i x) = fun x ↦ c j₀ * x 1 := funext fun x ↦
        Finset.sum_eq_single j₀ (fun b _ hb ↦ absurd (hj₀ b) hb) fun h ↦ absurd hs h
      exact ⟨_, by simpa [hs', mul_zero, mul_one] using gaussianReal_const_mul (hLaw 1) (c j₀)⟩
    · have hs' : (fun x : Ω ↦ ∑ i ∈ s, c i * hK i x) = fun _ ↦ 0 :=
        funext fun x ↦ Finset.sum_eq_zero fun b hb ↦ absurd (hj₀ b ▸ hb) hs
      exact ⟨0, by rw [hs']; exact ⟨aemeasurable_const, by simp [Measure.map_const, measure_univ]⟩⟩
  · intro j k; rw [hj₀ j, hj₀ k]
    have hE : (evalKetProgram μ P zK hK).matMuls j₀ = some ⟨false, 0, fun z _ ↦ z 0⟩ := by
      simp [evalKetProgram, evalKetBody, P, j₀]
    simp only [hatCov, hE, ketInner_def, true_and, ↓reduceIte]; dsimp only [hK, zK]
    have h (r : Fin 2) : ∫ u : ℝ, u * u ∂(gaussianReal 0 1) = ∫ t : Ω, t r * t r ∂μ := by
      rw [← (hLaw r).map_eq, integral_map (hLaw r).aemeasurable
        (by rw [(hLaw r).map_eq]; exact (continuous_id.mul continuous_id).aestronglyMeasurable)]
    exact (h 1).symm.trans (h 0)
end Witnesses
end NeuralNetwork
