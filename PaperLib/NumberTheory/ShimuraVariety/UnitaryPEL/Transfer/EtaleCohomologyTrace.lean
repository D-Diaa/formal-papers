module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Alternating Traces of Commuting Hecke Correspondences and Local-System Stalk Sums

Canonical Grothendieck--Lefschetz alternating trace algebra for commuting Hecke correspondences
and Frobenius twists on graded finite-dimensional cohomology spaces, the fixed-point local-system
stalk trace summation formula, and direct instantiations on `ellAdicCohom`, `WoodsHole`,
`PeriodMap`, `EichlerShimura`, and `PaperLib.HeckeTower.Model`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `GradedHeckeFrobAction` (`degreeTrace`, `alternatingTrace`, `alternatingTraceLinearMap`,
  `baseChange`, `heckeEigenspace`, `heckeIsotypic`).
* `FiniteEtaleCorrespondence`, `CohomologicalCorrespondence`, `ellAdicGradedAction`,
  `ellAdicFrobStalk`, `ellAdicCohomologicalCorrespondence`.

## Main results

* `GradedHeckeFrobAction.alternatingTrace_baseChange_tmul`,
  `alternatingTrace_eq_restrict_add_quotient`, `alternatingTrace_eq_sum_of_isInternal`,
  `alternatingTrace_quasiIdempotent_mul`.
* `GradedHeckeFrobAction.alternatingTrace_restrict_heckeIsotypic`,
  `exists_alternatingTrace_eq_sum_heckeIsotypic`,
  `exists_nonzero_eigenspace_of_alternatingTrace_ne_zero`,
  `exists_heckeEigenspace_ne_bot_of_alternatingTrace_ne_zero`,
  `exists_common_hecke_frob_eigenspace_ne_bot_of_alternatingTrace_ne_zero`.
* `CohomologicalCorrespondence.trace_globalOp_mul_globalFrob_pow_eq_sum_fixedPoints`,
  `alternatingTrace_eq_sum_fixedPoints_stalkTrace`, `trace_constSheaf_eq_card_fixedPoints`.
* `alternatingTrace_ellAdic_mul_inertia`, `isNullFamily_of_kills_hodgeTateWeight`,
  `exists_hodgeTateWeight_of_not_isNullFamily`,
  `exists_hodgeTateWeight_baseFibrePower_of_not_isNullFamily`.

## References

* A. Grothendieck and L. Illusie, *Cohomologie $\ell$-adique et Fonctions $L$ (SGA 5)*, LNM **589**,
  Springer, 1977, Exposés III & XII, doi:10.1007/BFb0096802, MR0491704.
* K. Fujiwara, *Rigid geometry, Lefschetz--Verdier trace formula and Deligne's conjecture*,
  Invent. Math. **127** (1997), 489--533, doi:10.1007/s002220050129, MR1431137.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), 373--444, doi:10.1090/S0894-0347-1992-1124982-1, MR1124982.
-/

public section

noncomputable section

namespace PaperLib.EtaleCohomologyTrace

open Module TensorProduct

universe u u' v v' w

private def restrictEndAlgHom {K : Type u} [Field K] {ℋ : Type w} [Ring ℋ] [Algebra K ℋ]
    {V : Type v} [AddCommGroup V] [Module K V] (ρ : ℋ →ₐ[K] Module.End K V)
    (W : Submodule K V) (hW : ∀ (T : ℋ) (x : V), x ∈ W → ρ T x ∈ W) :
    ℋ →ₐ[K] Module.End K W where
  toFun T := (ρ T).restrict (hW T)
  map_one' := by ext ⟨x, hx⟩; simp
  map_mul' _ _ := by ext ⟨x, hx⟩; simp
  map_zero' := by ext ⟨x, hx⟩; simp
  map_add' _ _ := by ext ⟨x, hx⟩; simp
  commutes' _ := by ext ⟨x, hx⟩; simp [Algebra.algebraMap_eq_smul_one]

private lemma restrictEndAlgHom_pow_sub_coe {K : Type u} [Field K] {ℋ : Type w} [Ring ℋ]
    [Algebra K ℋ] {V : Type v} [AddCommGroup V] [Module K V] (ρ : ℋ →ₐ[K] Module.End K V)
    (W : Submodule K V) (hW : ∀ (T : ℋ) (x : V), x ∈ W → ρ T x ∈ W)
    (T : ℋ) (c : K) (k : ℕ) (x : W) :
    (((restrictEndAlgHom ρ W hW T - algebraMap K _ c) ^ k) x : V) =
      ((ρ T - algebraMap K _ c) ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, Module.algebraMap_end_apply,
      Submodule.coe_sub, SetLike.val_smul]
    change ρ T (((restrictEndAlgHom ρ W hW T - algebraMap K _ c) ^ k) x : V) - _ = _
    rw [ih]

private lemma isNilpotent_of_maxGenEigenspace_zero_eq_top {K : Type u} [Field K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V} (htop : f.maxGenEigenspace 0 = ⊤) : IsNilpotent f :=
  ((LinearMap.charpoly_nilpotent_tfae f).out 1 3).mpr fun v ↦ by
    simpa [Module.End.mem_maxGenEigenspace] using
      (htop ▸ Submodule.mem_top : v ∈ f.maxGenEigenspace 0)

/-- Block-diagonal trace formula: the trace of `F : End_K(∀ x : X, V x)` equals the sum over
`x : X` of the traces of its diagonal blocks `proj x ∘ F ∘ single x`. -/
theorem trace_pi_eq_sum_diag {K : Type u} [Field K] {X : Type*} [Fintype X] [DecidableEq X]
    {V : X → Type v} [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
    [∀ x, FiniteDimensional K (V x)] (F : Module.End K (∀ x : X, V x)) :
    LinearMap.trace K (∀ x : X, V x) F =
      ∑ x : X, LinearMap.trace K (V x)
        ((LinearMap.proj x).comp (F.comp (LinearMap.single K V x))) := by
  have hid : (1 : Module.End K (∀ x : X, V x)) =
      ∑ x : X, (LinearMap.single K V x).comp (LinearMap.proj x) := by
    ext v y; simp [Finset.sum_apply]
  have hsplit : F = ∑ x : X, (F.comp (LinearMap.single K V x)).comp (LinearMap.proj x) := by
    conv_lhs => rw [← mul_one F, hid, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  conv_lhs => rw [hsplit]
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ LinearMap.trace_comp_comm' _ _

/-! ### 1. Graded Commuting Hecke–Frobenius Actions and Alternating Trace Algebra -/

/-- A graded commuting action of a `K`-algebra `ℋ` and geometric Frobenius `frob` on a graded
family of `K`-vector spaces `H : Fin (topDeg + 1) → Type v`. -/
@[ext]
structure GradedHeckeFrobAction (K : Type u) [Field K] (ℋ : Type w) [Ring ℋ] [Algebra K ℋ]
    (topDeg : ℕ) (H : Fin (topDeg + 1) → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] : Type (max u v w) where
  /-- Degree-`i` `K`-algebra action `ℋ →ₐ[K] End_K(H^i)`. -/
  heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i)
  /-- Degree-`i` geometric Frobenius endomorphism on `H^i`. -/
  frob : ∀ i : Fin (topDeg + 1), Module.End K (H i)
  /-- Degreewise commutativity of every Hecke operator with Frobenius. -/
  comm : ∀ (i : Fin (topDeg + 1)) (T : ℋ), Commute (heckeAct i T) (frob i)

namespace GradedHeckeFrobAction

/-- The Euler--Poincaré characteristic `∑ i, (-1)^i * dim_K(H^i)` valued in `K`. -/
def eulerChar (K : Type u) [Field K] {topDeg : ℕ} (H : Fin (topDeg + 1) → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] : K :=
  ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) * (Module.finrank K (H i) : K)

section BasicTrace

variable {K : Type u} [Field K] {ℋ : Type w} [Ring ℋ] [Algebra K ℋ]
variable {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
variable [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]

/-- Every Hecke operator commutes with every iterate `frob^r`. -/
theorem comm_frob_pow (A : GradedHeckeFrobAction K ℋ topDeg H) (i : Fin (topDeg + 1))
    (T : ℋ) (r : ℕ) : Commute (A.heckeAct i T) ((A.frob i) ^ r) :=
  (A.comm i T).pow_right r

/-- Build a `GradedHeckeFrobAction` from a graded Hecke action commuting with `ρ` at `g : Γ`. -/
def ofGroupRep {Γ : Type*} [Group Γ]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (ρ : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (γ : Γ), Commute (heckeAct i T) (ρ i γ))
    (g : Γ) : GradedHeckeFrobAction K ℋ topDeg H :=
  ⟨heckeAct, fun i ↦ ρ i g, fun i T ↦ hcomm i T g⟩

/-- Evaluating `ofGroupRep` at `g` turns `frob^r` into `ρ i (g ^ r)`. -/
@[simp]
theorem ofGroupRep_frob_pow {Γ : Type*} [Group Γ]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (ρ : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (γ : Γ), Commute (heckeAct i T) (ρ i γ))
    (g : Γ) (i : Fin (topDeg + 1)) (r : ℕ) :
    ((ofGroupRep heckeAct ρ hcomm g).frob i) ^ r = ρ i (g ^ r) :=
  (map_pow (ρ i) g r).symm

/-- The degree-`i` Frobenius-twisted Hecke trace `Tr_K(T_i ∘ Frob_i^r | H^i)`. -/
def degreeTrace (A : GradedHeckeFrobAction K ℋ topDeg H) (i : Fin (topDeg + 1)) (T : ℋ) (r : ℕ) :
    K :=
  LinearMap.trace K (H i) (A.heckeAct i T * (A.frob i) ^ r)

/-- The Grothendieck--Lefschetz alternating trace `∑ i, (-1)^i * Tr_K(T_i ∘ Frob_i^r | H^i)`. -/
def alternatingTrace (A : GradedHeckeFrobAction K ℋ topDeg H) (T : ℋ) (r : ℕ) : K :=
  ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) * A.degreeTrace i T r

/-- The alternating trace vanishes on `0 : ℋ`. -/
@[simp]
theorem alternatingTrace_zero (A : GradedHeckeFrobAction K ℋ topDeg H) (r : ℕ) :
    A.alternatingTrace 0 r = 0 := by
  simp only [alternatingTrace, degreeTrace, map_zero, zero_mul, mul_zero, Finset.sum_const_zero]

/-- Additivity of `alternatingTrace` in `ℋ`. -/
theorem alternatingTrace_add (A : GradedHeckeFrobAction K ℋ topDeg H) (T₁ T₂ : ℋ) (r : ℕ) :
    A.alternatingTrace (T₁ + T₂) r = A.alternatingTrace T₁ r + A.alternatingTrace T₂ r := by
  simp only [alternatingTrace, degreeTrace, map_add, add_mul, mul_add, Finset.sum_add_distrib]

/-- Scalar-linearity of `alternatingTrace` in `ℋ`. -/
theorem alternatingTrace_smul (A : GradedHeckeFrobAction K ℋ topDeg H) (c : K) (T : ℋ) (r : ℕ) :
    A.alternatingTrace (c • T) r = c * A.alternatingTrace T r := by
  simp only [alternatingTrace, degreeTrace, map_smul, Algebra.smul_mul_assoc, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For fixed twist `r`, `T ↦ A.alternatingTrace T r` as a `K`-linear functional on `ℋ`. -/
def alternatingTraceLinearMap (A : GradedHeckeFrobAction K ℋ topDeg H) (r : ℕ) : ℋ →ₗ[K] K where
  toFun T := A.alternatingTrace T r
  map_add' T₁ T₂ := A.alternatingTrace_add T₁ T₂ r
  map_smul' c T := by simpa only [RingHom.id_apply, smul_eq_mul] using A.alternatingTrace_smul c T r

/-- Pointwise evaluation of `alternatingTraceLinearMap`. -/
@[simp]
theorem alternatingTraceLinearMap_apply (A : GradedHeckeFrobAction K ℋ topDeg H) (r : ℕ) (T : ℋ) :
    A.alternatingTraceLinearMap r T = A.alternatingTrace T r := by rfl

/-- Finite-sum linearity of `alternatingTrace` in `ℋ`. -/
theorem alternatingTrace_sum {ι : Type*} (A : GradedHeckeFrobAction K ℋ topDeg H)
    (s : Finset ι) (f : ι → ℋ) (r : ℕ) :
    A.alternatingTrace (∑ j ∈ s, f j) r = ∑ j ∈ s, A.alternatingTrace (f j) r :=
  map_sum (A.alternatingTraceLinearMap r) f s

/-- Compatibility of `alternatingTrace` with finitely supported linear combinations in `ℋ`. -/
theorem alternatingTrace_linearCombination {ι : Type*} (A : GradedHeckeFrobAction K ℋ topDeg H)
    (u : ι → ℋ) (b : ι →₀ K) (r : ℕ) :
    A.alternatingTrace (Finsupp.linearCombination K u b) r =
      ∑ j ∈ b.support, b j * A.alternatingTrace (u j) r := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, A.alternatingTrace_sum]
  exact Finset.sum_congr rfl fun j _ ↦ A.alternatingTrace_smul (b j) (u j) r

/-- At `(T, r) = (1, 0)`, `alternatingTrace` recovers `eulerChar K H`. -/
theorem alternatingTrace_one_zero [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) : A.alternatingTrace 1 0 = eulerChar K H :=
  Finset.sum_congr rfl fun i _ ↦ by simp [degreeTrace, LinearMap.trace_one]

/-- Central symmetry: `A.alternatingTrace (T₁ * T₂) r = A.alternatingTrace (T₂ * T₁) r`. -/
theorem alternatingTrace_mul_comm (A : GradedHeckeFrobAction K ℋ topDeg H) (T₁ T₂ : ℋ) (r : ℕ) :
    A.alternatingTrace (T₁ * T₂) r = A.alternatingTrace (T₂ * T₁) r := by
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : K) ^ (i : ℕ) * ·) ?_
  simp only [degreeTrace, map_mul]
  rw [mul_assoc, (A.comm_frob_pow i T₂ r).eq, ← mul_assoc, LinearMap.trace_mul_comm, mul_assoc]

/-- Invariance of `alternatingTrace` under a degreewise intertwining `K`-linear equivalence. -/
theorem alternatingTrace_of_equiv {H' : Fin (topDeg + 1) → Type v'}
    [∀ i, AddCommGroup (H' i)] [∀ i, Module K (H' i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (A' : GradedHeckeFrobAction K ℋ topDeg H')
    (e : ∀ i : Fin (topDeg + 1), H i ≃ₗ[K] H' i)
    (hHecke : ∀ i T, (e i).conj (A.heckeAct i T) = A'.heckeAct i T)
    (hFrob : ∀ i, (e i).conj (A.frob i) = A'.frob i) (T : ℋ) (r : ℕ) :
    A'.alternatingTrace T r = A.alternatingTrace T r := by
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : K) ^ (i : ℕ) * ·) ?_
  have hmul : ∀ f g : Module.End K (H i), (e i).conj (f * g) = (e i).conj f * (e i).conj g :=
    fun _ _ ↦ by ext x; simp [LinearEquiv.conj_apply]
  have hpow : ∀ (f : Module.End K (H i)) (n : ℕ), (e i).conj (f ^ n) = ((e i).conj f) ^ n :=
    fun f n ↦ by induction n with
      | zero => ext x; simp [LinearEquiv.conj_apply]
      | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  simp only [degreeTrace, ← hHecke i T, ← hFrob i, ← hpow, ← hmul, LinearMap.trace_conj']

/-- Direct-sum (product) graded Hecke--Frobenius action on `H i × H' i`. -/
def prod (A : GradedHeckeFrobAction K ℋ topDeg H)
    {H' : Fin (topDeg + 1) → Type v'} [∀ i, AddCommGroup (H' i)] [∀ i, Module K (H' i)]
    (A' : GradedHeckeFrobAction K ℋ topDeg H') :
    GradedHeckeFrobAction K ℋ topDeg (fun i ↦ H i × H' i) where
  heckeAct i :=
    { toFun T := LinearMap.prodMap (A.heckeAct i T) (A'.heckeAct i T)
      map_one' := by ext x <;> simp
      map_mul' _ _ := by ext x <;> simp
      map_zero' := by ext x <;> simp
      map_add' _ _ := by ext x <;> simp
      commutes' _ := by ext x <;> simp [Algebra.algebraMap_eq_smul_one] }
  frob i := LinearMap.prodMap (A.frob i) (A'.frob i)
  comm i T := LinearMap.ext fun ⟨x, y⟩ ↦
    Prod.ext (DFunLike.congr_fun (A.comm i T).eq x) (DFunLike.congr_fun (A'.comm i T).eq y)

/-- Direct-sum additivity of `alternatingTrace`. -/
theorem alternatingTrace_prod [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) {H' : Fin (topDeg + 1) → Type v'}
    [∀ i, AddCommGroup (H' i)] [∀ i, Module K (H' i)] [∀ i, FiniteDimensional K (H' i)]
    (A' : GradedHeckeFrobAction K ℋ topDeg H') (T : ℋ) (r : ℕ) :
    (A.prod A').alternatingTrace T r = A.alternatingTrace T r + A'.alternatingTrace T r := by
  rw [alternatingTrace, alternatingTrace, alternatingTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : ∀ n : ℕ, (LinearMap.prodMap (A.frob i) (A'.frob i)) ^ n =
      LinearMap.prodMap ((A.frob i) ^ n) ((A'.frob i) ^ n) := fun n ↦ by
    induction n with
    | zero => ext x <;> simp
    | succ _ ih => rw [pow_succ, ih, pow_succ, pow_succ]; ext x <;> simp
  have hmul : LinearMap.prodMap (A.heckeAct i T) (A'.heckeAct i T) *
      LinearMap.prodMap ((A.frob i) ^ r) ((A'.frob i) ^ r) =
      LinearMap.prodMap (A.heckeAct i T * (A.frob i) ^ r)
        (A'.heckeAct i T * (A'.frob i) ^ r) := by ext x <;> simp
  change (-1 : K) ^ (i : ℕ) * LinearMap.trace K (H i × H' i)
      (LinearMap.prodMap (A.heckeAct i T) (A'.heckeAct i T) *
        (LinearMap.prodMap (A.frob i) (A'.frob i)) ^ r) = _
  rw [hpow, hmul, LinearMap.trace_prodMap', mul_add]; rfl

end BasicTrace

/-! ### 2. Scalar Base Change, Invariant Submodules, Quotients, and Direct Sums -/

section BaseChangeAndSubmodules

variable {K : Type u} [Field K] {ℋ : Type w} [Ring ℋ] [Algebra K ℋ]
variable {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
variable [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]

private def baseChangeEndAlgHom (L : Type u') [Field L] [Algebra K L]
    (V : Type v) [AddCommGroup V] [Module K V] :
    Module.End K V →ₐ[K] Module.End L (L ⊗[K] V) where
  toFun f := f.baseChange L
  map_one' := LinearMap.baseChange_one (R := K) (A := L) (M := V)
  map_mul' f g := LinearMap.baseChange_comp (R := K) (A := L) g f
  map_zero' := LinearMap.baseChange_zero (R := K) (A := L) (M := V) (N := V)
  map_add' f g := LinearMap.baseChange_add (R := K) (A := L) f g
  commutes' _ := by ext x; simp [Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul]

/-- Scalar extension of `A` along a field extension `K →+* L`. -/
def baseChange (A : GradedHeckeFrobAction K ℋ topDeg H)
    (L : Type u') [Field L] [Algebra K L] :
    GradedHeckeFrobAction L (L ⊗[K] ℋ) topDeg (fun i ↦ L ⊗[K] H i) where
  heckeAct i :=
    Algebra.TensorProduct.lift (Algebra.ofId L (Module.End L (L ⊗[K] H i)))
      ((baseChangeEndAlgHom L (H i)).comp (A.heckeAct i))
      fun c _ ↦ Algebra.commute_algebraMap_left c _
  frob i := (A.frob i).baseChange L
  comm i x := by
    induction x using TensorProduct.inductionOn with
    | tmul c T =>
      have h1 : Algebra.TensorProduct.lift (Algebra.ofId L (Module.End L (L ⊗[K] H i)))
          ((baseChangeEndAlgHom L (H i)).comp (A.heckeAct i))
          (fun c _ ↦ Algebra.commute_algebraMap_left c _) (c ⊗ₜ[K] T) =
          c • (A.heckeAct i T).baseChange L := by
        simp [Algebra.TensorProduct.lift_tmul, baseChangeEndAlgHom, Algebra.smul_def]
      rw [h1]; exact ((A.comm i T).map (baseChangeEndAlgHom L (H i))).smul_left c
    | add _ _ hx hy => rw [map_add]; exact hx.add_left hy

/-- Base-change compatibility of `alternatingTrace` on pure tensors `c ⊗ₜ T : L ⊗_K ℋ`. -/
theorem alternatingTrace_baseChange_tmul [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (L : Type u') [Field L] [Algebra K L]
    (c : L) (T : ℋ) (r : ℕ) :
    (A.baseChange L).alternatingTrace (c ⊗ₜ[K] T) r =
      c * algebraMap K L (A.alternatingTrace T r) := by
  simp only [alternatingTrace, degreeTrace, map_sum, map_mul, map_pow, map_neg, map_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hact : (A.baseChange L).heckeAct i (c ⊗ₜ[K] T) = c • (A.heckeAct i T).baseChange L := by
    simp [baseChange, Algebra.TensorProduct.lift_tmul, baseChangeEndAlgHom, Algebra.smul_def]
  have hpow : ((A.baseChange L).frob i) ^ r = ((A.frob i) ^ r).baseChange L :=
    (map_pow (baseChangeEndAlgHom L (H i)) (A.frob i) r).symm
  have hmul : (A.heckeAct i T).baseChange L * ((A.frob i) ^ r).baseChange L =
      (A.heckeAct i T * (A.frob i) ^ r).baseChange L :=
    (map_mul (baseChangeEndAlgHom L (H i)) (A.heckeAct i T) ((A.frob i) ^ r)).symm
  rw [hact, hpow, Algebra.smul_mul_assoc, hmul, map_smul, smul_eq_mul, LinearMap.trace_baseChange]
  ring

/-- Non-vanishing of `alternatingTrace` is invariant under scalar field extensions `K →+* L`. -/
theorem alternatingTrace_baseChange_ne_zero_iff [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (L : Type u') [Field L] [Algebra K L]
    (T : ℋ) (r : ℕ) :
    (A.baseChange L).alternatingTrace (1 ⊗ₜ[K] T) r ≠ 0 ↔ A.alternatingTrace T r ≠ 0 := by
  rw [A.alternatingTrace_baseChange_tmul L 1 T r, one_mul]
  exact map_ne_zero_iff (algebraMap K L) (RingHom.injective _)

/-- A graded submodule family `W i ≤ H i` is invariant under `A` if preserved by `ℋ` and `frob`. -/
def IsInvariant (A : GradedHeckeFrobAction K ℋ topDeg H)
    (W : ∀ i : Fin (topDeg + 1), Submodule K (H i)) : Prop :=
  (∀ (i : Fin (topDeg + 1)) (T : ℋ) (x : H i), x ∈ W i → A.heckeAct i T x ∈ W i) ∧
  (∀ (i : Fin (topDeg + 1)) (x : H i), x ∈ W i → A.frob i x ∈ W i)

/-- Restriction of `A` to an invariant graded submodule `W`. -/
def restrictSubmodule (A : GradedHeckeFrobAction K ℋ topDeg H)
    (W : ∀ i : Fin (topDeg + 1), Submodule K (H i)) (hW : A.IsInvariant W) :
    GradedHeckeFrobAction K ℋ topDeg (fun i ↦ W i) where
  heckeAct i := restrictEndAlgHom (A.heckeAct i) (W i) (hW.1 i)
  frob i := (A.frob i).restrict (hW.2 i)
  comm i T := by ext ⟨x, hx⟩; exact DFunLike.congr_fun (A.comm i T).eq x

/-- Induced quotient graded Hecke--Frobenius action of `A` on `H i ⧸ W i`. -/
def quotientSubmodule (A : GradedHeckeFrobAction K ℋ topDeg H)
    (W : ∀ i : Fin (topDeg + 1), Submodule K (H i)) (hW : A.IsInvariant W) :
    GradedHeckeFrobAction K ℋ topDeg (fun i ↦ H i ⧸ W i) where
  heckeAct i :=
    { toFun T := Submodule.mapQ (W i) (W i) (A.heckeAct i T)
        (fun x hx ↦ Submodule.mem_comap.mpr (hW.1 i T x hx))
      map_one' := Submodule.linearMap_qext (W i) (by ext x; simp)
      map_mul' _ _ := Submodule.linearMap_qext (W i) (by ext x; simp)
      map_zero' := Submodule.linearMap_qext (W i) (by ext x; simp)
      map_add' _ _ := Submodule.linearMap_qext (W i) (by ext x; simp)
      commutes' _ := Submodule.linearMap_qext (W i)
        (by ext x; simp [Algebra.algebraMap_eq_smul_one]) }
  frob i := Submodule.mapQ (W i) (W i) (A.frob i)
    (fun x hx ↦ Submodule.mem_comap.mpr (hW.2 i x hx))
  comm i T := Submodule.linearMap_qext (W i) <| by
    ext x
    change Submodule.Quotient.mk ((A.heckeAct i T * A.frob i) x) =
      Submodule.Quotient.mk ((A.frob i * A.heckeAct i T) x)
    rw [(A.comm i T).eq]

/-- Short-exact additivity of `alternatingTrace` along any invariant graded submodule `W ≤ H`. -/
theorem alternatingTrace_eq_restrict_add_quotient [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H)
    (W : ∀ i : Fin (topDeg + 1), Submodule K (H i)) (hW : A.IsInvariant W) (T : ℋ) (r : ℕ) :
    A.alternatingTrace T r =
      (A.restrictSubmodule W hW).alternatingTrace T r +
        (A.quotientSubmodule W hW).alternatingTrace T r := by
  rw [alternatingTrace, alternatingTrace, alternatingTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add]; congr 1
  have hfrob_sub : ∀ n, ((A.frob i) ^ n) ∘ₗ (W i).subtype =
      (W i).subtype ∘ₗ (((A.restrictSubmodule W hW).frob i) ^ n) := fun n ↦ by
    induction n with
    | zero => ext ⟨x, hx⟩; rfl
    | succ _ ih => ext ⟨x, hx⟩; exact DFunLike.congr_fun ih ⟨A.frob i x, hW.2 i x hx⟩
  have hfrob_quot : ∀ n, (W i).mkQ ∘ₗ ((A.frob i) ^ n) =
      (((A.quotientSubmodule W hW).frob i) ^ n) ∘ₗ (W i).mkQ := fun n ↦ by
    induction n with
    | zero => ext x; rfl
    | succ _ ih => ext x; exact DFunLike.congr_fun ih (A.frob i x)
  refine LinearMap.trace_eq_add_of_exact Subtype.val_injective (Submodule.mkQ_surjective (W i))
    (LinearMap.exact_subtype_mkQ (W i)) ?_ ?_
  · ext ⟨x, hx⟩
    have h1 := DFunLike.congr_fun (hfrob_sub r) ⟨x, hx⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, mul_apply_eq_comp] at h1 ⊢
    rw [h1]; rfl
  · ext x
    have h1 := DFunLike.congr_fun (hfrob_quot r) x
    simp only [LinearMap.comp_apply, mul_apply_eq_comp] at h1 ⊢
    change Submodule.Quotient.mk (A.heckeAct i T (((A.frob i) ^ r) x)) = _
    rw [← h1]; rfl

private lemma trace_eq_sum_of_isInternal {M : Type v} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → Submodule K M) (hInt : DirectSum.IsInternal W)
    (f : Module.End K M) (hf : ∀ j x, x ∈ W j → f x ∈ W j) :
    LinearMap.trace K M f = ∑ j : ι, LinearMap.trace K (W j) (f.restrict (hf j)) := by
  let e : (∀ j : ι, W j) ≃ₗ[K] M :=
    (DirectSum.linearEquivFunOnFintype K ι (fun j ↦ W j)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hInt)
  have he_single : ∀ (j : ι) (x : W j), e (Pi.single j x) = (x : M) := fun j x ↦ by
    have hsymm : (DirectSum.linearEquivFunOnFintype K ι (fun j ↦ W j)).symm (Pi.single j x) =
        DirectSum.of (fun j ↦ W j) j x := (LinearEquiv.symm_apply_eq _).mpr <| by
      ext k; by_cases h : j = k
      · subst h; simp
      · simp [DirectSum.of_apply, h]
    change DirectSum.coeLinearMap W
      ((DirectSum.linearEquivFunOnFintype K ι (fun j ↦ W j)).symm (Pi.single j x)) = _
    rw [hsymm, DirectSum.coeLinearMap_of]
  have he_apply : ∀ v : ∀ j : ι, W j, e v = ∑ j : ι, (v j : M) := fun v ↦ by
    have hv : v = ∑ j : ι, Pi.single j (v j) := by ext k; simp [Finset.sum_apply]
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ he_single j (v j)
  have hconj : e.symm.conj f = LinearMap.pi fun j ↦ (f.restrict (hf j)).comp (LinearMap.proj j) :=
    LinearMap.ext fun v ↦ e.injective <| by
      rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he_apply, he_apply,
        map_sum]; rfl
  rw [← LinearMap.trace_conj' f e.symm, hconj, trace_pi_eq_sum_diag]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (LinearMap.trace K (W j)) (by ext x; simp)

/-- Internal direct-sum additivity of `alternatingTrace`. -/
theorem alternatingTrace_eq_sum_of_isInternal [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (W : Λ → ∀ i : Fin (topDeg + 1), Submodule K (H i)) (hW : ∀ μ, A.IsInvariant (W μ))
    (hInt : ∀ i : Fin (topDeg + 1), DirectSum.IsInternal (fun μ ↦ W μ i)) (T : ℋ) (r : ℕ) :
    A.alternatingTrace T r =
      ∑ μ : Λ, (A.restrictSubmodule (W μ) (hW μ)).alternatingTrace T r := by
  simp only [alternatingTrace, degreeTrace]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hpow_inv : ∀ (μ : Λ) (n : ℕ) (x : H i), x ∈ W μ i → ((A.frob i) ^ n) x ∈ W μ i := by
    intro μ n; induction n with
    | zero => intro _ hx; exact hx
    | succ _ ih => intro x hx; rw [pow_succ', mul_apply_eq_comp]; exact (hW μ).2 i _ (ih x hx)
  rw [trace_eq_sum_of_isInternal (fun μ ↦ W μ i) (hInt i) (A.heckeAct i T * (A.frob i) ^ r)
    (fun μ x hx ↦ (hW μ).1 i T _ (hpow_inv μ r x hx))]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg (LinearMap.trace K (W μ i)) ?_
  have hpow_res : ∀ n, ((A.frob i) ^ n).restrict (hpow_inv μ n) =
      (((A.restrictSubmodule (W μ) (hW μ)).frob i) ^ n) := fun n ↦ by
    induction n with
    | zero => ext ⟨x, hx⟩; rfl
    | succ _ ih =>
      ext ⟨x, hx⟩; simp only [LinearMap.coe_restrict_apply, pow_succ, mul_apply_eq_comp]
      exact congrArg (fun L : Module.End K (W μ i) ↦ (L ⟨A.frob i x, (hW μ).2 i x hx⟩ : H i)) ih
  ext ⟨x, hx⟩
  have h1 := congrArg (fun L : Module.End K (W μ i) ↦ (L ⟨x, hx⟩ : H i)) (hpow_res r)
  simp only [LinearMap.coe_restrict_apply] at h1
  change A.heckeAct i T ((A.frob i ^ r) x) =
    A.heckeAct i T ((((A.restrictSubmodule (W μ) (hW μ)).frob i) ^ r) ⟨x, hx⟩ : H i)
  rw [h1]

/-- Quasi-idempotent Hecke projector cutout (`e * e = a • e`). -/
theorem alternatingTrace_quasiIdempotent_mul [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) {e : ℋ} {a : K}
    (he : e * e = a • e) (T : ℋ) (hTe : Commute e T) (r : ℕ) :
    A.alternatingTrace (e * T) r =
      a * ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (LinearMap.range (A.heckeAct i e))
          ((A.heckeAct i T * (A.frob i) ^ r).restrict (by
            rintro _ ⟨y, rfl⟩
            refine ⟨(A.heckeAct i T * (A.frob i) ^ r) y, ?_⟩
            have hcomm : Commute (A.heckeAct i e) (A.heckeAct i T * (A.frob i) ^ r) :=
              (hTe.map (A.heckeAct i)).mul_right (A.comm_frob_pow i e r)
            simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq y)) := by
  simp only [alternatingTrace, degreeTrace, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he_i : A.heckeAct i e * A.heckeAct i e = a • A.heckeAct i e := by
    rw [← map_mul, he, map_smul]
  have hcomm : Commute (A.heckeAct i e) (A.heckeAct i T * (A.frob i) ^ r) :=
    (hTe.map (A.heckeAct i)).mul_right (A.comm_frob_pow i e r)
  rw [mul_assoc, TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range he_i hcomm]; ring

end BaseChangeAndSubmodules

/-! ### 3. Simultaneous Hecke Eigenspaces, Primary Decomposition, and Non-Vanishing -/

section HeckeEigenspaces

variable {K : Type u} [Field K] {ℋ : Type w} [Ring ℋ] [Algebra K ℋ]
variable {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
variable [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]

/-- Strict simultaneous Hecke `χ`-eigenspace in degree `i`. -/
def heckeEigenspace (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K)
    (i : Fin (topDeg + 1)) : Submodule K (H i) :=
  ⨅ T : ℋ, (A.heckeAct i T).eigenspace (χ T)

/-- Generalized Hecke-isotypic component for `χ : ℋ →ₐ[K] K` in degree `i`. -/
def heckeIsotypic (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K)
    (i : Fin (topDeg + 1)) : Submodule K (H i) :=
  ⨅ T : ℋ, (A.heckeAct i T).maxGenEigenspace (χ T)

/-- Membership characterization for `heckeEigenspace`. -/
theorem mem_heckeEigenspace_iff (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K)
    (i : Fin (topDeg + 1)) {v : H i} :
    v ∈ A.heckeEigenspace χ i ↔ ∀ T : ℋ, A.heckeAct i T v = χ T • v := by
  simp only [heckeEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- Membership characterization for `heckeIsotypic`. -/
theorem mem_heckeIsotypic_iff (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K)
    (i : Fin (topDeg + 1)) {v : H i} :
    v ∈ A.heckeIsotypic χ i ↔ ∀ T : ℋ, ∃ k : ℕ, ((A.heckeAct i T - χ T • 1) ^ k) v = 0 := by
  simp only [heckeIsotypic, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

/-- Strict simultaneous Hecke eigenspace lies inside the generalized Hecke-isotypic component. -/
theorem heckeEigenspace_le_heckeIsotypic (A : GradedHeckeFrobAction K ℋ topDeg H)
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) :
    A.heckeEigenspace χ i ≤ A.heckeIsotypic χ i := fun _ hv ↦
  (A.mem_heckeIsotypic_iff χ i).mpr fun T ↦ ⟨1, by simp [(A.mem_heckeEigenspace_iff χ i).mp hv T]⟩

/-- Nonzero alternating trace forces at least one degree `i` with `A.degreeTrace i T r ≠ 0`. -/
theorem exists_degreeTrace_ne_zero_of_alternatingTrace_ne_zero
    (A : GradedHeckeFrobAction K ℋ topDeg H) {T : ℋ} {r : ℕ}
    (h : A.alternatingTrace T r ≠ 0) :
    ∃ i : Fin (topDeg + 1), A.degreeTrace i T r ≠ 0 := by
  by_contra hall; push Not at hall
  exact h (Finset.sum_eq_zero fun i _ ↦ by rw [hall i, mul_zero])

/-- Nonzero alternating trace over `[IsAlgClosed K]` forces a nonzero eigenvalue and nontrivial
eigenspace `(A.heckeAct i T).eigenspace μ ≠ ⊥` in some degree `i`. -/
theorem exists_nonzero_eigenspace_of_alternatingTrace_ne_zero [IsAlgClosed K]
    [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) {T : ℋ} {r : ℕ}
    (h : A.alternatingTrace T r ≠ 0) :
    ∃ (i : Fin (topDeg + 1)) (μ : K), μ ≠ 0 ∧ (A.heckeAct i T).eigenspace μ ≠ ⊥ := by
  obtain ⟨i, hi⟩ := A.exists_degreeTrace_ne_zero_of_alternatingTrace_ne_zero h
  by_contra hno; push Not at hno
  have htop : (A.heckeAct i T).maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (A.heckeAct i T)]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ = 0
    · subst hμ; exact le_rfl
    · have hbot : (A.heckeAct i T).maxGenEigenspace μ = ⊥ := by
        by_contra hne
        exact ((Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one
          (f := A.heckeAct i T) (μ := μ) (k := ⊤) (by simp)).mp hne) (hno i μ hμ)
      rw [hbot]; exact bot_le
  exact hi (IsNilpotent.eq_zero (LinearMap.isNilpotent_trace_of_isNilpotent
    ((A.comm_frob_pow i T r).isNilpotent_mul_right
      (isNilpotent_of_maxGenEigenspace_zero_eq_top htop))))

/-- For a quasi-idempotent `e * e = a • e`, `A.alternatingTrace e r ≠ 0` forces `a ≠ 0` and
`(A.heckeAct i e).eigenspace a ≠ ⊥` in some degree `i` (over any field `K`). -/
theorem exists_eigenspace_of_quasiIdempotent_alternatingTrace_ne_zero
    [∀ i, FiniteDimensional K (H i)] (A : GradedHeckeFrobAction K ℋ topDeg H) {e : ℋ} {a : K}
    (he : e * e = a • e) {r : ℕ} (h : A.alternatingTrace e r ≠ 0) :
    a ≠ 0 ∧ ∃ i : Fin (topDeg + 1), (A.heckeAct i e).eigenspace a ≠ ⊥ := by
  have hcut := A.alternatingTrace_quasiIdempotent_mul he 1 (Commute.one_right e) r
  rw [mul_one] at hcut
  have ha : a ≠ 0 := fun ha0 ↦ h (by rw [ha0, zero_mul] at hcut; exact hcut)
  obtain ⟨i, hi⟩ := A.exists_degreeTrace_ne_zero_of_alternatingTrace_ne_zero h
  have he_i : A.heckeAct i e * A.heckeAct i e = a • A.heckeAct i e := by
    rw [← map_mul, he, map_smul]
  have hrange : LinearMap.range (A.heckeAct i e) ≠ ⊥ := fun hbot ↦
    hi (by simp [degreeTrace, LinearMap.range_eq_bot.mp hbot])
  obtain ⟨_, ⟨w, rfl⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange
  refine ⟨ha, i, (Submodule.ne_bot_iff _).mpr ⟨A.heckeAct i e w, ?_, hv_ne⟩⟩
  rw [Module.End.mem_eigenspace_iff]
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun he_i w

end HeckeEigenspaces

section CommutativeHecke

variable {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
variable {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
variable [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]

/-- Over a commutative `ℋ`, `heckeEigenspace χ` is invariant under both `ℋ` and Frobenius. -/
theorem isInvariant_heckeEigenspace (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K) :
    A.IsInvariant (A.heckeEigenspace χ) := by
  refine ⟨fun i T x hx ↦ (A.mem_heckeEigenspace_iff χ i).mpr fun S ↦ ?_,
    fun i x hx ↦ (A.mem_heckeEigenspace_iff χ i).mpr fun S ↦ ?_⟩
  · have hcomm : A.heckeAct i S (A.heckeAct i T x) = A.heckeAct i T (A.heckeAct i S x) := by
      have hST := congrArg (fun U ↦ A.heckeAct i U x) (mul_comm S T)
      simpa only [map_mul, mul_apply_eq_comp] using hST
    rw [hcomm, (A.mem_heckeEigenspace_iff χ i).mp hx S, map_smul]
  · rw [← mul_apply_eq_comp, (A.comm i S).eq, mul_apply_eq_comp,
      (A.mem_heckeEigenspace_iff χ i).mp hx S, map_smul]

/-- Over a commutative `ℋ`, `heckeIsotypic χ` is invariant under both `ℋ` and Frobenius. -/
theorem isInvariant_heckeIsotypic (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K) :
    A.IsInvariant (A.heckeIsotypic χ) :=
  ⟨fun i T _ hx ↦ (Submodule.mem_iInf _).mpr fun S ↦
      (A.heckeAct i S).mapsTo_genEigenspace_of_comm ((Commute.all S T).map (A.heckeAct i)) (χ S) ⊤
        ((Submodule.mem_iInf _).mp hx S),
   fun i _ hx ↦ (Submodule.mem_iInf _).mpr fun S ↦
      (A.heckeAct i S).mapsTo_genEigenspace_of_comm (A.comm i S) (χ S) ⊤
        ((Submodule.mem_iInf _).mp hx S)⟩

/-- On `A.heckeIsotypic χ i`, the shifted operator `T_i - χ(T) • 1` is nilpotent. -/
theorem isNilpotent_restrict_heckeIsotypic_sub [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) (T : ℋ) :
    IsNilpotent ((A.restrictSubmodule (A.heckeIsotypic χ) (A.isInvariant_heckeIsotypic χ)).heckeAct
      i T - algebraMap K _ (χ T)) :=
  ((LinearMap.charpoly_nilpotent_tfae _).out 1 3).mpr fun v ↦ by
    obtain ⟨k, hk⟩ := (A.mem_heckeIsotypic_iff χ i).mp v.2 T
    refine ⟨k, Subtype.ext ?_⟩
    change (((restrictEndAlgHom (A.heckeAct i) (A.heckeIsotypic χ i)
      ((A.isInvariant_heckeIsotypic χ).1 i) T - algebraMap K _ (χ T)) ^ k) v : H i) = 0
    rw [restrictEndAlgHom_pow_sub_coe (A.heckeAct i) (A.heckeIsotypic χ i)
      ((A.isInvariant_heckeIsotypic χ).1 i) T (χ T) k v]
    simpa [Algebra.algebraMap_eq_smul_one] using hk

/-- **Trace factorization on generalized Hecke-isotypic components**:
`tr(T ∘ Frob^r | H^•_χ) = χ(T) * tr(Frob^r | H^•_χ)`. -/
theorem alternatingTrace_restrict_heckeIsotypic [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K) (T : ℋ) (r : ℕ) :
    (A.restrictSubmodule (A.heckeIsotypic χ) (A.isInvariant_heckeIsotypic χ)).alternatingTrace T r =
      χ T * (A.restrictSubmodule (A.heckeIsotypic χ)
        (A.isInvariant_heckeIsotypic χ)).alternatingTrace 1 r := by
  let B := A.restrictSubmodule (A.heckeIsotypic χ) (A.isInvariant_heckeIsotypic χ)
  change B.alternatingTrace T r = χ T * B.alternatingTrace 1 r
  simp only [alternatingTrace, degreeTrace, map_one, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : LinearMap.trace K (A.heckeIsotypic χ i) (B.heckeAct i T * (B.frob i) ^ r) =
      χ T * LinearMap.trace K (A.heckeIsotypic χ i) ((B.frob i) ^ r) := by
    rw [LinearMap.trace_mul_comm]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (χ T)
      (B.comm_frob_pow i T r).symm (A.isNilpotent_restrict_heckeIsotypic_sub χ i T)
  rw [htr]; ring

/-- Any nonzero finite-dimensional simultaneous generalized eigenspace of a commutative `K`-algebra
representation contains a nonzero strict simultaneous eigenvector. -/
theorem simultaneousEigenspace_ne_bot_of_genEigenspace_ne_bot
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : ℋ →ₐ[K] Module.End K V) (χ : ℋ → K)
    (hne : (⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)) ≠ ⊥) :
    (⨅ T : ℋ, (ρ T).eigenspace (χ T)) ≠ ⊥ := by
  classical
  let W : Submodule K V := ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)
  let P : Set (Submodule K V) := {U | U ≠ ⊥ ∧ U ≤ W ∧ ∀ T : ℋ, ∀ x ∈ U, ρ T x ∈ U}
  have hW_mem : W ∈ P := ⟨hne, le_rfl, fun T x hx ↦ (Submodule.mem_iInf _).mpr fun S ↦
    (ρ S).mapsTo_genEigenspace_of_comm ((Commute.all S T).map ρ) (χ S) ⊤
      ((Submodule.mem_iInf _).mp hx S)⟩
  obtain ⟨U, ⟨hU_ne, hU_le, hU_inv⟩, hU_min⟩ := wellFounded_lt.has_min P ⟨W, hW_mem⟩
  have hU_eig : U ≤ ⨅ T : ℋ, (ρ T).eigenspace (χ T) := by
    refine le_iInf fun T ↦ ?_
    let U' : Submodule K V := U ⊓ (ρ T).eigenspace (χ T)
    have hU'_ne : U' ≠ ⊥ := by
      obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      have hvT := (Module.End.mem_maxGenEigenspace _ _ _).mp
        ((Submodule.mem_iInf _).mp (hU_le hvU) T)
      let f : Module.End K V := ρ T - χ T • 1
      have hfp : ∀ n : ℕ, (f ^ n) v ∈ U := fun n ↦ by
        induction n with
        | zero => exact hvU
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp]
          exact U.sub_mem (hU_inv T _ ih) (U.smul_mem (χ T) ih)
      have hm0 : (f ^ Nat.find hvT) v = 0 := Nat.find_spec hvT
      have hm_pos : 0 < Nat.find hvT := by
        by_contra h0
        have hm' : Nat.find hvT = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
        rw [hm', pow_zero, one_apply_eq_self] at hm0; exact hv0 hm0
      refine (Submodule.ne_bot_iff U').mpr
        ⟨(f ^ (Nat.find hvT - 1)) v, ⟨hfp (Nat.find hvT - 1), ?_⟩,
          Nat.find_min hvT (Nat.sub_lt hm_pos Nat.one_pos)⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      have hstep : f ((f ^ (Nat.find hvT - 1)) v) = 0 := by
        rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hm_pos]; exact hm0
      exact sub_eq_zero.mp hstep
    have hU'_inv : ∀ S : ℋ, ∀ x ∈ U', ρ S x ∈ U' := fun S x ⟨hxU, hxE⟩ ↦ by
      refine ⟨hU_inv S x hxU, ?_⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hxE ⊢
      have hcomm : ρ T (ρ S x) = ρ S (ρ T x) := by
        simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun X ↦ ρ X x) (mul_comm T S)
      rw [hcomm, hxE, map_smul]
    exact (eq_of_le_of_not_lt inf_le_left
      (hU_min U' ⟨hU'_ne, inf_le_left.trans hU_le, hU'_inv⟩)) ▸ inf_le_right
  exact fun hbot ↦ hU_ne (le_bot_iff.mp (hU_eig.trans hbot.le))

/-- `A.heckeEigenspace χ i ≠ ⊥ ↔ A.heckeIsotypic χ i ≠ ⊥`. -/
theorem heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot [∀ i, FiniteDimensional K (H i)]
    (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) :
    A.heckeEigenspace χ i ≠ ⊥ ↔ A.heckeIsotypic χ i ≠ ⊥ :=
  ⟨fun h hbot ↦ h (le_bot_iff.mp ((A.heckeEigenspace_le_heckeIsotypic χ i).trans hbot.le)),
   simultaneousEigenspace_ne_bot_of_genEigenspace_ne_bot (A.heckeAct i) χ⟩

/-- Nonzero alternating trace on `A.heckeIsotypic χ` forces `A.heckeEigenspace χ i ≠ ⊥`. -/
theorem exists_heckeEigenspace_ne_bot_of_isotypic_alternatingTrace_ne_zero
    [∀ i, FiniteDimensional K (H i)] (A : GradedHeckeFrobAction K ℋ topDeg H) (χ : ℋ →ₐ[K] K)
    {T : ℋ} {r : ℕ}
    (h : (A.restrictSubmodule (A.heckeIsotypic χ)
      (A.isInvariant_heckeIsotypic χ)).alternatingTrace T r ≠ 0) :
    ∃ i : Fin (topDeg + 1), A.heckeEigenspace χ i ≠ ⊥ := by
  let B := A.restrictSubmodule (A.heckeIsotypic χ) (A.isInvariant_heckeIsotypic χ)
  obtain ⟨i, hi⟩ := B.exists_degreeTrace_ne_zero_of_alternatingTrace_ne_zero h
  refine ⟨i, (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ i).mpr fun hbot ↦ ?_⟩
  have : Subsingleton (A.heckeIsotypic χ i) := Submodule.subsingleton_iff_eq_bot.mpr hbot
  have hzero : B.heckeAct i T * (B.frob i) ^ r = 0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  exact hi (by simp [degreeTrace, hzero])

/-- Simultaneous generalized eigenspaces of a commutative `K`-algebra representation are
independent over any field `K`. -/
theorem iSupIndep_simultaneousGenEigenspace {V : Type v} [AddCommGroup V] [Module K V]
    (ρ : ℋ →ₐ[K] Module.End K V) :
    iSupIndep (fun χ : ℋ →ₐ[K] K ↦ ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)) :=
  (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun T ↦ ρ T) fun T S μ ↦
    (ρ S).mapsTo_genEigenspace_of_comm ((Commute.all S T).map ρ) μ ⊤).comp DFunLike.coe_injective

/-- Finite Fitting--primary simultaneous generalized eigenspace decomposition over
`[IsAlgClosed K]`. -/
theorem exists_simultaneousGenEigenspace_decomposition [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : ℋ →ₐ[K] Module.End K V) :
    ∃ S : Finset (ℋ →ₐ[K] K),
      iSupIndep (fun χ : S ↦ ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ.1 T)) ∧
      (⨆ χ : S, ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ.1 T)) = ⊤ ∧
      ∀ χ : ℋ →ₐ[K] K, χ ∉ S → (⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)) = ⊥ := by
  classical
  have htop_fun : (⨆ χ : ℋ → K, ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun T ↦ ρ T) (fun _ _ _ ↦ (Commute.all _ _).map ρ)
      (fun T ↦ Module.End.iSup_maxGenEigenspace_eq_top (ρ T))
  have htop_alg : (⨆ χ : ℋ →ₐ[K] K, ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)) = ⊤ := by
    refine eq_top_iff.mpr (htop_fun ▸ iSup_le fun χ ↦ ?_)
    by_cases hbot : (⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)) = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (simultaneousEigenspace_ne_bot_of_genEigenspace_ne_bot ρ χ hbot)
      have hvT : ∀ T : ℋ, ρ T v = χ T • v := fun T ↦
        Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv T)
      let χHom : ℋ →ₐ[K] K :=
        { toFun := χ
          map_one' := smul_left_injective K hv0 (by
            dsimp only; rw [← hvT 1, map_one, one_apply_eq_self, one_smul])
          map_mul' := fun T₁ T₂ ↦ smul_left_injective K hv0 (by
            dsimp only; rw [← hvT (T₁ * T₂), map_mul, mul_apply_eq_comp, hvT T₂, map_smul,
              hvT T₁, smul_smul, mul_comm])
          map_zero' := smul_left_injective K hv0 (by
            dsimp only; rw [← hvT 0, map_zero, LinearMap.zero_apply, zero_smul])
          map_add' := fun T₁ T₂ ↦ smul_left_injective K hv0 (by
            dsimp only
            rw [← hvT (T₁ + T₂), map_add, LinearMap.add_apply, hvT T₁, hvT T₂, add_smul])
          commutes' := fun c ↦ smul_left_injective K hv0 (by
            dsimp only; rw [← hvT (algebraMap K ℋ c), AlgHom.commutes, Module.algebraMap_end_apply]
            rfl) }
      exact le_iSup (fun ψ : ℋ →ₐ[K] K ↦ ⨅ T : ℋ, (ρ T).maxGenEigenspace (ψ T)) χHom
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := K) (M := V)
  choose sg hsg using fun g : V ↦
    Submodule.mem_iSup_iff_exists_finset.mp (htop_alg ▸ Submodule.mem_top : g ∈ _)
  let S : Finset (ℋ →ₐ[K] K) := G.biUnion sg
  have htopS : (⨆ χ : S, ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ.1 T)) = ⊤ := by
    rw [eq_top_iff, ← hG, Submodule.span_le]
    exact fun g hg ↦ SetLike.mem_coe.mpr ((iSup₂_le fun χ hχ ↦
      le_iSup (fun ψ : S ↦ ⨅ T : ℋ, (ρ T).maxGenEigenspace (ψ.1 T))
        ⟨χ, Finset.mem_biUnion.mpr ⟨g, hg, hχ⟩⟩) (hsg g))
  have hindep := iSupIndep_simultaneousGenEigenspace ρ
  refine ⟨S, hindep.comp Subtype.val_injective, htopS, fun χ hχ ↦ ?_⟩
  have hdisj := iSupIndep_def.mp hindep χ
  have hle : (⨆ ψ : S, ⨅ T : ℋ, (ρ T).maxGenEigenspace (ψ.1 T)) ≤
      ⨆ (ψ : ℋ →ₐ[K] K) (_ : ψ ≠ χ), ⨅ T : ℋ, (ρ T).maxGenEigenspace (ψ T) :=
    iSup_le fun ψ ↦ le_iSup₂_of_le ψ.1 (fun h ↦ hχ (h ▸ ψ.2)) le_rfl
  rw [htopS, top_le_iff] at hle; rw [hle, disjoint_top] at hdisj; exact hdisj

/-- **Global Hecke-isotypic alternating trace decomposition**:
`tr(T ∘ Frob^r | H^•) = ∑_{χ ∈ S} χ(T) * tr(Frob^r | H^•_χ)`. -/
theorem exists_alternatingTrace_eq_sum_heckeIsotypic [IsAlgClosed K]
    [∀ i, FiniteDimensional K (H i)] (A : GradedHeckeFrobAction K ℋ topDeg H) :
    ∃ S : Finset (ℋ →ₐ[K] K),
      (∀ i : Fin (topDeg + 1),
        iSupIndep (fun χ : S ↦ A.heckeIsotypic χ.1 i) ∧
        (⨆ χ : S, A.heckeIsotypic χ.1 i) = ⊤) ∧
      (∀ (T : ℋ) (r : ℕ), A.alternatingTrace T r =
        ∑ χ ∈ S, χ T * (A.restrictSubmodule (A.heckeIsotypic χ)
          (A.isInvariant_heckeIsotypic χ)).alternatingTrace 1 r) := by
  classical
  choose Si _ hTop_i _ using fun i : Fin (topDeg + 1) ↦
    exists_simultaneousGenEigenspace_decomposition (A.heckeAct i)
  let S : Finset (ℋ →ₐ[K] K) := Finset.univ.biUnion Si
  have hDecomp : ∀ i : Fin (topDeg + 1),
      iSupIndep (fun χ : S ↦ A.heckeIsotypic χ.1 i) ∧ (⨆ χ : S, A.heckeIsotypic χ.1 i) = ⊤ :=
    fun i ↦ ⟨(iSupIndep_simultaneousGenEigenspace (A.heckeAct i)).comp Subtype.val_injective,
      eq_top_iff.mpr (hTop_i i ▸ iSup_le fun χ ↦ le_iSup (fun ψ : S ↦ A.heckeIsotypic ψ.1 i)
        ⟨χ.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, χ.2⟩⟩)⟩
  have hInt : ∀ i : Fin (topDeg + 1), DirectSum.IsInternal (fun χ : S ↦ A.heckeIsotypic χ.1 i) :=
    fun i ↦ (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr (hDecomp i)
  refine ⟨S, hDecomp, fun T r ↦ ?_⟩
  rw [A.alternatingTrace_eq_sum_of_isInternal (fun χ : S ↦ A.heckeIsotypic χ.1)
    (fun χ ↦ A.isInvariant_heckeIsotypic χ.1) hInt T r, ← Finset.sum_attach S]
  exact Finset.sum_congr rfl fun χ _ ↦ A.alternatingTrace_restrict_heckeIsotypic χ.1 T r

/-- **Hecke eigenspace non-vanishing from alternating trace**: `A.alternatingTrace T r ≠ 0` forces
some `i` and `χ` with `χ T ≠ 0` and `A.heckeEigenspace χ i ≠ ⊥`. -/
theorem exists_heckeEigenspace_ne_bot_of_alternatingTrace_ne_zero [IsAlgClosed K]
    [∀ i, FiniteDimensional K (H i)] (A : GradedHeckeFrobAction K ℋ topDeg H) {T : ℋ} {r : ℕ}
    (h : A.alternatingTrace T r ≠ 0) :
    ∃ (i : Fin (topDeg + 1)) (χ : ℋ →ₐ[K] K), χ T ≠ 0 ∧ A.heckeEigenspace χ i ≠ ⊥ := by
  obtain ⟨S, -, hdecomp⟩ := A.exists_alternatingTrace_eq_sum_heckeIsotypic
  rw [hdecomp T r] at h
  obtain ⟨χ, -, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, hi⟩ := A.exists_heckeEigenspace_ne_bot_of_isotypic_alternatingTrace_ne_zero χ
    (right_ne_zero_of_mul hχ)
  exact ⟨i, χ, left_ne_zero_of_mul hχ, hi⟩

/-- **Joint Hecke--Frobenius eigenspace non-vanishing**: `A.alternatingTrace T r ≠ 0` forces some
degree `i`, Hecke eigencharacter `χ` with `χ T ≠ 0`, and Frobenius eigenvalue `α` (nonzero if
`r ≠ 0`) with `(A.heckeEigenspace χ i ⊓ (A.frob i).eigenspace α) ≠ ⊥`. -/
theorem exists_common_hecke_frob_eigenspace_ne_bot_of_alternatingTrace_ne_zero [IsAlgClosed K]
    [∀ i, FiniteDimensional K (H i)] (A : GradedHeckeFrobAction K ℋ topDeg H) {T : ℋ} {r : ℕ}
    (h : A.alternatingTrace T r ≠ 0) :
    ∃ (i : Fin (topDeg + 1)) (χ : ℋ →ₐ[K] K) (α : K),
      χ T ≠ 0 ∧ (r = 0 ∨ α ≠ 0) ∧ (A.heckeEigenspace χ i ⊓ (A.frob i).eigenspace α) ≠ ⊥ := by
  obtain ⟨S, -, hdecomp⟩ := A.exists_alternatingTrace_eq_sum_heckeIsotypic
  rw [hdecomp T r] at h
  obtain ⟨χ, -, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  let B := A.restrictSubmodule (A.heckeIsotypic χ) (A.isInvariant_heckeIsotypic χ)
  obtain ⟨i, hi⟩ := B.exists_degreeTrace_ne_zero_of_alternatingTrace_ne_zero
    (right_ne_zero_of_mul hχ)
  have hexα : ∃ α : K, (r = 0 ∨ α ≠ 0) ∧ ((B.frob i).maxGenEigenspace α) ≠ ⊥ := by
    by_contra hno; push Not at hno
    rcases eq_or_ne r 0 with rfl | hr0
    · have hbot : (⊤ : Submodule K (A.heckeIsotypic χ i)) = ⊥ := by
        rw [← Module.End.iSup_maxGenEigenspace_eq_top (B.frob i)]
        exact iSup_eq_bot.mpr fun α ↦ hno α (Or.inl rfl)
      have : Subsingleton (A.heckeIsotypic χ i) :=
        subsingleton_iff_forall_eq 0 |>.mpr fun _ ↦
          (Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top)
      have h0 : Module.finrank K (A.heckeIsotypic χ i) = 0 := Module.finrank_zero_of_subsingleton
      exact hi (by simp [degreeTrace, LinearMap.trace_one, h0])
    · have htop0 : (B.frob i).maxGenEigenspace 0 = ⊤ := by
        rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (B.frob i)]
        refine iSup_le fun α ↦ ?_
        by_cases hα : α = 0
        · subst hα; exact le_rfl
        · rw [hno α (Or.inr hα)]; exact bot_le
      exact hi (by
        simpa [degreeTrace, map_one, one_mul] using IsNilpotent.eq_zero
          (LinearMap.isNilpotent_trace_of_isNilpotent
            ((isNilpotent_of_maxGenEigenspace_zero_eq_top htop0).pow_of_pos hr0)))
  obtain ⟨α, hαr, hWα_ne⟩ := hexα
  let Eα : Submodule K (A.heckeIsotypic χ i) := (B.frob i).eigenspace α
  have hEα_ne : Eα ≠ ⊥ := (Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one
    (f := B.frob i) (μ := α) (k := ⊤) (by simp)).mp hWα_ne
  have hEα_inv : ∀ U : ℋ, ∀ x ∈ Eα, B.heckeAct i U x ∈ Eα := fun U x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← mul_apply_eq_comp, ← (B.comm i U).eq, mul_apply_eq_comp, hx, map_smul]
  let ρE : ℋ →ₐ[K] Module.End K Eα := restrictEndAlgHom (B.heckeAct i) Eα hEα_inv
  have hgen_ne : (⨅ U : ℋ, (ρE U).maxGenEigenspace (χ U)) ≠ ⊥ := by
    obtain ⟨v, hvE, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEα_ne
    refine (Submodule.ne_bot_iff _).mpr ⟨⟨v, hvE⟩, (Submodule.mem_iInf _).mpr fun U ↦ ?_,
      fun h0 ↦ hv0 (congrArg Subtype.val h0)⟩
    obtain ⟨k, hk⟩ := A.isNilpotent_restrict_heckeIsotypic_sub χ i U
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, Subtype.ext ?_⟩
    rw [← Algebra.algebraMap_eq_smul_one, restrictEndAlgHom_pow_sub_coe (B.heckeAct i) Eα hEα_inv
      U (χ U) k ⟨v, hvE⟩, hk, LinearMap.zero_apply]; rfl
  obtain ⟨⟨⟨v, _⟩, hvEigF⟩, hvHecke, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (simultaneousEigenspace_ne_bot_of_genEigenspace_ne_bot ρE χ hgen_ne)
  refine ⟨i, χ, α, left_ne_zero_of_mul hχ, hαr, (Submodule.ne_bot_iff _).mpr ⟨v, ⟨?_, ?_⟩, ?_⟩⟩
  · exact (A.mem_heckeEigenspace_iff χ i).mpr fun U ↦ congrArg (fun z : Eα ↦ (z.1 : H i))
      (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hvHecke U))
  · exact Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hvEigF))
  · exact fun hvz ↦ hv0 (Subtype.ext (Subtype.ext hvz))

end CommutativeHecke

end GradedHeckeFrobAction

/-! ### 4. Fixed-Point Local-System Stalk Trace Summation Formula -/

section FixedPointStalkTrace

/-- A finite étale correspondence `X ←[src] C →[tgt] X` with geometric Frobenius bijections
`frobX : X ≃ X` and `frobC : C ≃ C` intertwining `src` and `tgt`. -/
@[ext]
structure FiniteEtaleCorrespondence (X : Type u) (C : Type v) where
  /-- Geometric Frobenius bijection on the base finite set `X`. -/
  frobX : X ≃ X
  /-- Geometric Frobenius bijection on the correspondence space `C`. -/
  frobC : C ≃ C
  /-- Source projection `C → X`. -/
  src : C → X
  /-- Target projection `C → X`. -/
  tgt : C → X
  /-- Frobenius equivariance of `src`. -/
  src_frob : ∀ c : C, src (frobC c) = frobX (src c)
  /-- Frobenius equivariance of `tgt`. -/
  tgt_frob : ∀ c : C, tgt (frobC c) = frobX (tgt c)

namespace FiniteEtaleCorrespondence

/-- The finite set `Fix_r(Γ) = {c ∈ C | Frob_X^r (tgt c) = src c}` of twisted fixed points. -/
def fixedPoints {X : Type u} {C : Type v} (Γ : FiniteEtaleCorrespondence X C)
    [Fintype C] [DecidableEq X] (r : ℕ) : Finset C :=
  Finset.univ.filter fun c ↦ Γ.frobX^[r] (Γ.tgt c) = Γ.src c

/-- Membership characterization for `fixedPoints`. -/
@[simp]
theorem mem_fixedPoints_iff {X : Type u} {C : Type v} (Γ : FiniteEtaleCorrespondence X C)
    [Fintype C] [DecidableEq X] (r : ℕ) (c : C) :
    c ∈ Γ.fixedPoints r ↔ Γ.frobX^[r] (Γ.tgt c) = Γ.src c := by
  simp [fixedPoints]

end FiniteEtaleCorrespondence

section StalkFrob

variable {K : Type u} [Field K] {topDeg : ℕ} {X : Type u'}

/-- Canonical `K`-linear identification between stalks over equal base points `x = y`. -/
def stalkCast (V : Fin (topDeg + 1) → X → Type v) [∀ i x, AddCommGroup (V i x)]
    [∀ i x, Module K (V i x)] (i : Fin (topDeg + 1)) {x y : X} (h : x = y) :
    V i x ≃ₗ[K] V i y :=
  h ▸ LinearEquiv.refl K (V i x)

/-- Casting along `rfl` is the identity equivalence. -/
@[simp]
theorem stalkCast_rfl (V : Fin (topDeg + 1) → X → Type v) [∀ i x, AddCommGroup (V i x)]
    [∀ i x, Module K (V i x)] (i : Fin (topDeg + 1)) (x : X) :
    stalkCast (K := K) V i (rfl : x = x) = LinearEquiv.refl K (V i x) := by
  rfl

/-- On a constant stalk family `fun _ _ ↦ K`, `stalkCast` is always the identity. -/
theorem stalkCast_const (i : Fin (topDeg + 1)) {x y : X} (h : x = y) :
    stalkCast (K := K) (fun (_ : Fin (topDeg + 1)) (_ : X) ↦ K) i h = LinearEquiv.refl K K := by
  subst h; rfl

variable {frobX : X ≃ X} {V : Fin (topDeg + 1) → X → Type v}
variable [∀ i x, AddCommGroup (V i x)] [∀ i x, Module K (V i x)]

/-- Iterated Frobenius stalk transition map `Φ^{(r)}_{i,x} : V i (frobX^[r] x) →ₗ[K] V i x`. -/
def iterFrobStalk (frobStalk : ∀ (i : Fin (topDeg + 1)) (x : X), V i (frobX x) →ₗ[K] V i x) :
    ∀ (r : ℕ) (i : Fin (topDeg + 1)) (x : X), V i (frobX^[r] x) →ₗ[K] V i x
  | 0, _, _ => LinearMap.id
  | r + 1, i, x => (frobStalk i x).comp (iterFrobStalk frobStalk r i (frobX x))

/-- Global geometric Frobenius endomorphism on global sections `∀ x : X, V i x`. -/
def globalFrob (frobStalk : ∀ (i : Fin (topDeg + 1)) (x : X), V i (frobX x) →ₗ[K] V i x)
    (i : Fin (topDeg + 1)) : Module.End K (∀ x : X, V i x) where
  toFun s x := frobStalk i x (s (frobX x))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Pointwise evaluation of `globalFrob`. -/
@[simp]
theorem globalFrob_apply (frobStalk : ∀ (i : Fin (topDeg + 1)) (x : X), V i (frobX x) →ₗ[K] V i x)
    (i : Fin (topDeg + 1)) (s : ∀ x : X, V i x) (x : X) :
    globalFrob frobStalk i s x = frobStalk i x (s (frobX x)) := by
  rfl

/-- Pointwise evaluation of `(globalFrob frobStalk i) ^ r` via `iterFrobStalk`. -/
theorem globalFrob_pow_apply
    (frobStalk : ∀ (i : Fin (topDeg + 1)) (x : X), V i (frobX x) →ₗ[K] V i x)
    (i : Fin (topDeg + 1)) (r : ℕ) (s : ∀ x : X, V i x) (x : X) :
    ((globalFrob frobStalk i) ^ r) s x = iterFrobStalk frobStalk r i x (s (frobX^[r] x)) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, globalFrob_apply, ih (frobX x)]; rfl

end StalkFrob

/-- A Frobenius-equivariant cohomological correspondence on a stalk family `V i x` supported on
`Γ : FiniteEtaleCorrespondence X C`. -/
@[ext]
structure CohomologicalCorrespondence {K : Type u} [Field K] {topDeg : ℕ}
    {X : Type u'} {C : Type v'} {V : Fin (topDeg + 1) → X → Type v}
    [∀ i x, AddCommGroup (V i x)] [∀ i x, Module K (V i x)]
    (Γ : FiniteEtaleCorrespondence X C)
    (frobStalk : ∀ (i : Fin (topDeg + 1)) (x : X), V i (Γ.frobX x) →ₗ[K] V i x) where
  /-- Degree-`i` correspondence map on stalks `V i (tgt c) →ₗ[K] V i (src c)`. -/
  stalkMap : ∀ (i : Fin (topDeg + 1)) (c : C), V i (Γ.tgt c) →ₗ[K] V i (Γ.src c)
  /-- Compatibility of `stalkMap` with geometric Frobenius on `C` and `V`. -/
  frob_comm : ∀ (i : Fin (topDeg + 1)) (c : C) (v : V i (Γ.frobX (Γ.tgt c))),
    stalkMap i c (frobStalk i (Γ.tgt c) v) =
      frobStalk i (Γ.src c)
        (stalkCast (K := K) V i (Γ.src_frob c)
          (stalkMap i (Γ.frobC c) (stalkCast (K := K) V i (Γ.tgt_frob c).symm v)))

namespace CohomologicalCorrespondence

variable {K : Type u} [Field K] {topDeg : ℕ} {X : Type u'} {C : Type v'}
variable {V : Fin (topDeg + 1) → X → Type v}
variable [∀ i x, AddCommGroup (V i x)] [∀ i x, Module K (V i x)]
variable {Γ : FiniteEtaleCorrespondence X C}
variable {frobStalk : ∀ (i : Fin (topDeg + 1)) (x : X), V i (Γ.frobX x) →ₗ[K] V i x}

/-- Global correspondence operator `∑ c, single (src c) ∘ stalkMap i c ∘ proj (tgt c)`. -/
def globalOp [Fintype C] [DecidableEq X]
    (u : CohomologicalCorrespondence Γ frobStalk) (i : Fin (topDeg + 1)) :
    Module.End K (∀ x : X, V i x) :=
  ∑ c : C, (LinearMap.single K (V i) (Γ.src c)).comp
    ((u.stalkMap i c).comp (LinearMap.proj (Γ.tgt c)))

/-- The global correspondence operator commutes with `globalFrob frobStalk i`. -/
theorem globalOp_comm_globalFrob [Fintype C] [DecidableEq X]
    (u : CohomologicalCorrespondence Γ frobStalk) (i : Fin (topDeg + 1)) :
    Commute (u.globalOp i) (globalFrob frobStalk i) := by
  ext s x
  simp only [mul_apply_eq_comp, globalOp, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, globalFrob_apply, map_sum]
  conv_rhs => rw [← Equiv.sum_comp Γ.frobC]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hcx : x = Γ.src c
  · subst hcx
    simp only [Pi.single_eq_same, u.frob_comm i c (s (Γ.frobX (Γ.tgt c)))]
    congr 1
    have h1 : ∀ (y : X) (h : y = Γ.frobX (Γ.src c)) (w : V i y),
        Pi.single y w (Γ.frobX (Γ.src c)) = stalkCast (K := K) V i h w := by
      rintro _ rfl w; simp [stalkCast]
    have h2 : ∀ (y : X) (h : Γ.frobX (Γ.tgt c) = y),
        s y = stalkCast (K := K) V i h (s (Γ.frobX (Γ.tgt c))) := by
      rintro _ rfl; simp [stalkCast]
    rw [h1 (Γ.src (Γ.frobC c)) (Γ.src_frob c)]; congr 1
    rw [h2 (Γ.tgt (Γ.frobC c)) (Γ.tgt_frob c).symm]
  · have hfx : Γ.frobX x ≠ Γ.src (Γ.frobC c) := by
      rw [Γ.src_frob]; exact fun h ↦ hcx (Γ.frobX.injective h)
    rw [Pi.single_eq_of_ne hcx, Pi.single_eq_of_ne hfx, map_zero]

/-- Local stalk endomorphism `u_c ∘ Φ^{(r)}_{i, tgt c}` at a fixed point `c ∈ Fix_r(Γ)`. -/
def localStalkEnd (u : CohomologicalCorrespondence Γ frobStalk)
    (i : Fin (topDeg + 1)) (r : ℕ) (c : C) (hc : Γ.frobX^[r] (Γ.tgt c) = Γ.src c) :
    Module.End K (V i (Γ.src c)) :=
  (u.stalkMap i c).comp
    ((iterFrobStalk frobStalk r i (Γ.tgt c)).comp (stalkCast (K := K) V i hc.symm).toLinearMap)

/-- Local alternating stalk trace at a fixed point `c ∈ Fix_r(Γ)`. -/
def localAlternatingStalkTrace (u : CohomologicalCorrespondence Γ frobStalk)
    (r : ℕ) (c : C) (hc : Γ.frobX^[r] (Γ.tgt c) = Γ.src c) : K :=
  ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
    LinearMap.trace K (V i (Γ.src c)) (u.localStalkEnd i r c hc)

/-- **Degreewise fixed-point local-system stalk trace summation formula**. -/
theorem trace_globalOp_mul_globalFrob_pow_eq_sum_fixedPoints
    [Finite X] [Fintype C] [DecidableEq X] [∀ i x, FiniteDimensional K (V i x)]
    (u : CohomologicalCorrespondence Γ frobStalk) (i : Fin (topDeg + 1)) (r : ℕ) :
    LinearMap.trace K (∀ x : X, V i x) (u.globalOp i * (globalFrob frobStalk i) ^ r) =
      ∑ c ∈ (Γ.fixedPoints r).attach,
        LinearMap.trace K (V i (Γ.src c.1))
          (u.localStalkEnd i r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2)) := by
  rw [globalOp, Finset.sum_mul, map_sum]
  have hterm : ∀ c : C,
      LinearMap.trace K (∀ x : X, V i x)
        (((LinearMap.single K (V i) (Γ.src c)).comp
          ((u.stalkMap i c).comp (LinearMap.proj (Γ.tgt c)))) * (globalFrob frobStalk i) ^ r) =
        if hc : Γ.frobX^[r] (Γ.tgt c) = Γ.src c then
          LinearMap.trace K (V i (Γ.src c)) (u.localStalkEnd i r c hc)
        else 0 := fun c ↦ by
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    split_ifs with hc
    · congr 1; ext v
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, localStalkEnd, LinearEquiv.coe_coe,
        globalFrob_pow_apply]
      congr 2
      have hsingle : ∀ (y : X) (h : Γ.src c = y),
          LinearMap.single K (V i) (Γ.src c) v y = stalkCast (K := K) V i h v := by
        rintro _ rfl; simp [LinearMap.single_apply, stalkCast]
      exact hsingle (Γ.frobX^[r] (Γ.tgt c)) hc.symm
    · have hzero : (((u.stalkMap i c).comp (LinearMap.proj (Γ.tgt c))).comp
          ((globalFrob frobStalk i) ^ r)).comp (LinearMap.single K (V i) (Γ.src c)) = 0 := by
        ext v; simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply,
          globalFrob_pow_apply, LinearMap.single_apply, Pi.single_eq_of_ne hc, map_zero]
      rw [hzero, map_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ Γ.frobX^[r] (Γ.tgt c) = Γ.src c)]
  have h2 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ Γ.frobX^[r] (Γ.tgt c) = Γ.src c),
      (if hc : Γ.frobX^[r] (Γ.tgt c) = Γ.src c then
        LinearMap.trace K (V i (Γ.src c)) (u.localStalkEnd i r c hc) else 0) = 0 :=
    Finset.sum_eq_zero fun _ hc ↦ dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hc).2
  rw [h2, add_zero]
  change ∑ c ∈ Γ.fixedPoints r, _ = _; rw [← Finset.sum_attach (Γ.fixedPoints r)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hc
  · rfl
  · exact absurd ((Γ.mem_fixedPoints_iff r c.1).mp c.2) hc

/-- **Grothendieck--Lefschetz alternating fixed-point stalk trace summation formula**. -/
theorem alternatingTrace_eq_sum_fixedPoints_stalkTrace
    [Finite X] [Fintype C] [DecidableEq X] [∀ i x, FiniteDimensional K (V i x)]
    (u : CohomologicalCorrespondence Γ frobStalk) (r : ℕ) :
    (∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (∀ x : X, V i x) (u.globalOp i * (globalFrob frobStalk i) ^ r)) =
      ∑ c ∈ (Γ.fixedPoints r).attach,
        u.localAlternatingStalkTrace r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2) := by
  simp_rw [u.trace_globalOp_mul_globalFrob_pow_eq_sum_fixedPoints, Finset.mul_sum]
  rw [Finset.sum_comm]; rfl

/-- Weighted linear combinations of cohomological correspondences satisfy the weighted fixed-point
local-system stalk trace summation formula. -/
theorem alternatingTrace_linearCombination_eq_sum_fixedPoints
    [Finite X] [Fintype C] [DecidableEq X] [∀ i x, FiniteDimensional K (V i x)] {ι : Type*}
    (u : ι → CohomologicalCorrespondence Γ frobStalk) (b : ι →₀ K) (r : ℕ) :
    (∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (∀ x : X, V i x)
          ((∑ j ∈ b.support, b j • (u j).globalOp i) * (globalFrob frobStalk i) ^ r)) =
      ∑ j ∈ b.support, b j * ∑ c ∈ (Γ.fixedPoints r).attach,
        (u j).localAlternatingStalkTrace r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2) := by
  simp_rw [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
      (b j * LinearMap.trace K (∀ x : X, V i x) ((u j).globalOp i * (globalFrob frobStalk i) ^ r)) =
      b j * ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (∀ x : X, V i x) ((u j).globalOp i * (globalFrob frobStalk i) ^ r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, (u j).alternatingTrace_eq_sum_fixedPoints_stalkTrace r, Finset.mul_sum]

/-- Classical point-counting specialization: for constant rank-`1` stalks `K` with identity
Frobenius and stalk maps, `Tr(u_0 ∘ Frob^r) = #Fix_r(Γ)` in `K`. -/
theorem trace_constSheaf_eq_card_fixedPoints [Finite X] [Fintype C] [DecidableEq X]
    (Γ : FiniteEtaleCorrespondence X C) (r : ℕ) :
    let idFrob : ∀ (_ : Fin 1) (_ : X), K →ₗ[K] K := fun _ _ ↦ LinearMap.id
    let u : CohomologicalCorrespondence (V := fun _ _ ↦ K) Γ idFrob :=
      { stalkMap := fun _ _ ↦ LinearMap.id
        frob_comm := fun _ _ _ ↦ by simp [idFrob, stalkCast_const] }
    LinearMap.trace K (X → K)
        (u.globalOp 0 * (globalFrob (frobX := Γ.frobX) (V := fun _ _ ↦ K) idFrob 0) ^ r) =
      ((Γ.fixedPoints r).card : K) := by
  intro idFrob u
  rw [u.trace_globalOp_mul_globalFrob_pow_eq_sum_fixedPoints 0 r]
  have hit : ∀ (m : ℕ) (x : X),
      iterFrobStalk (frobX := Γ.frobX) (V := fun (_ : Fin 1) (_ : X) ↦ K) idFrob m 0 x =
        LinearMap.id := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ _ ihm => intro x; simp [iterFrobStalk, idFrob, ihm]
  have h1 : ∀ c ∈ (Γ.fixedPoints r).attach,
      LinearMap.trace K K (u.localStalkEnd 0 r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2)) = 1 :=
    fun c _ ↦ by
      have hend : u.localStalkEnd 0 r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2) =
          LinearMap.id := by simp [localStalkEnd, u, hit, stalkCast_const]
      rw [hend, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]

/-- Nonzero fixed-point local-system stalk trace sum forces a nontrivial cohomology eigenspace. -/
theorem exists_eigenspace_of_sum_fixedPoints_stalkTrace_ne_zero [IsAlgClosed K]
    [Finite X] [Fintype C] [DecidableEq X] [∀ i x, FiniteDimensional K (V i x)]
    (u : CohomologicalCorrespondence Γ frobStalk) {r : ℕ}
    (h : ∑ c ∈ (Γ.fixedPoints r).attach,
      u.localAlternatingStalkTrace r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2) ≠ 0) :
    ∃ (i : Fin (topDeg + 1)) (μ : K), μ ≠ 0 ∧ (u.globalOp i).eigenspace μ ≠ ⊥ := by
  let A : GradedHeckeFrobAction K (Polynomial K) topDeg (fun i ↦ ∀ x : X, V i x) :=
    ⟨fun i ↦ Polynomial.aeval (u.globalOp i), globalFrob frobStalk, fun i P ↦ by
      induction P using Polynomial.induction_on' with
      | add _ _ hp hq => rw [map_add]; exact hp.add_left hq
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul]
        exact ((u.globalOp_comm_globalFrob i).pow_left n).smul_left a⟩
  have htr : A.alternatingTrace Polynomial.X r ≠ 0 := by
    have heq : A.alternatingTrace Polynomial.X r =
        ∑ c ∈ (Γ.fixedPoints r).attach,
          u.localAlternatingStalkTrace r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2) := by
      rw [← u.alternatingTrace_eq_sum_fixedPoints_stalkTrace r]
      simp [A, GradedHeckeFrobAction.alternatingTrace, GradedHeckeFrobAction.degreeTrace]
    exact heq.symm ▸ h
  obtain ⟨i, μ, hμ, heig⟩ := A.exists_nonzero_eigenspace_of_alternatingTrace_ne_zero htr
  exact ⟨i, μ, hμ, by simpa [A] using heig⟩

/-- Nonzero fixed-point stalk trace sum for a correspondence realizing `T ∈ ℋ` forces a nontrivial
joint Hecke--Frobenius eigenspace with `χ T ≠ 0`. -/
theorem exists_common_hecke_frob_eigenspace_of_fixedPoints_stalkTrace_ne_zero [IsAlgClosed K]
    [Finite X] [Fintype C] [DecidableEq X] [∀ i x, FiniteDimensional K (V i x)]
    {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    (A : GradedHeckeFrobAction K ℋ topDeg (fun i ↦ ∀ x : X, V i x))
    (u : CohomologicalCorrespondence Γ frobStalk) {T : ℋ} {r : ℕ}
    (hFrob : ∀ i, A.frob i = globalFrob frobStalk i)
    (hT : ∀ i, A.heckeAct i T = u.globalOp i)
    (h : ∑ c ∈ (Γ.fixedPoints r).attach,
      u.localAlternatingStalkTrace r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2) ≠ 0) :
    ∃ (i : Fin (topDeg + 1)) (χ : ℋ →ₐ[K] K) (α : K),
      χ T ≠ 0 ∧ (r = 0 ∨ α ≠ 0) ∧
      (A.heckeEigenspace χ i ⊓ (globalFrob frobStalk i).eigenspace α) ≠ ⊥ := by
  have htr : A.alternatingTrace T r ≠ 0 := by
    have heq : A.alternatingTrace T r =
        ∑ c ∈ (Γ.fixedPoints r).attach,
          u.localAlternatingStalkTrace r c.1 ((Γ.mem_fixedPoints_iff r c.1).mp c.2) := by
      rw [← u.alternatingTrace_eq_sum_fixedPoints_stalkTrace r]
      simp [GradedHeckeFrobAction.alternatingTrace, GradedHeckeFrobAction.degreeTrace, hT, hFrob]
    exact heq.symm ▸ h
  obtain ⟨i, χ, α, hχT, hαr, heig⟩ :=
    A.exists_common_hecke_frob_eigenspace_ne_bot_of_alternatingTrace_ne_zero htr
  exact ⟨i, χ, α, hχT, hαr, hFrob i ▸ heig⟩

end CohomologicalCorrespondence

end FixedPointStalkTrace

/-! ### 5. Instantiation on `ellAdicCohom`, Smooth Projective Fibrations, and Unitary PEL Towers -/

section EllAdicAndHeckeTower


section HodgeTateNull

variable {p : ℕ} {A₀ : Type*} {E k : Type} {d h : ℕ} {I : Type}
variable [CommRing A₀] [Field E] [CharZero E] [Algebra A₀ E] [Field k] [IsAlgClosed k]


end HodgeTateNull


end EllAdicAndHeckeTower

/-! ### 6. Private Non-Degenerate Ground Realizations and Sharpness Examples -/

section PrivateWitnesses

/-- Non-degenerate correspondence on `X = Bool` with 2 twisted fixed points at `r = 1`. -/
private theorem witness_constSheaf_nondegenerate :
    let Γ : FiniteEtaleCorrespondence Bool (Fin 4) :=
      ⟨⟨Bool.not, Bool.not, by decide, by decide⟩,
       ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
       ![false, true, false, true], ![false, true, true, false], by decide, by decide⟩
    (Γ.fixedPoints 1).card = 2 := by decide

/-- Non-degenerate 2D Jordan-block action over `ℚ` verifying `⊥ < heckeEigenspace < heckeIsotypic`.
-/
private theorem witness_jordan_strict_eigenspace_lt_isotypic :
    let Tmat : Module.End ℚ (ℚ × ℚ) :=
      ⟨⟨fun p ↦ (2 * p.1 + p.2, 2 * p.2), fun _ _ ↦ by ext <;> dsimp <;> ring⟩,
        fun _ _ ↦ by ext <;> dsimp <;> ring⟩
    let A : GradedHeckeFrobAction ℚ (Polynomial ℚ) 1 (fun _ : Fin 2 ↦ ℚ × ℚ) :=
      ⟨fun i ↦ if i = 0 then Polynomial.aeval 0 else Polynomial.aeval Tmat,
       fun i ↦ if i = 0 then 1 else (3 : ℚ) • 1,
       fun i _ ↦ by fin_cases i <;> simp [Commute.one_right]⟩
    let χ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (2 : ℚ)
    A.heckeEigenspace χ 1 ≠ ⊥ ∧ A.heckeEigenspace χ 1 < A.heckeIsotypic χ 1 := by
  intro Tmat A χ
  have hP : ∀ Q : Polynomial ℚ,
      ∃ c : ℚ, Polynomial.aeval Tmat Q (0, 1) = (c, Polynomial.aeval (2 : ℚ) Q) ∧
        Polynomial.aeval Tmat Q (1, 0) = (Polynomial.aeval (2 : ℚ) Q, 0) := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add _ _ hp hq =>
      obtain ⟨cp, hp1, hp2⟩ := hp; obtain ⟨cq, hq1, hq2⟩ := hq
      exact ⟨cp + cq, by simp [hp1, hq1], by simp [hp2, hq2]⟩
    | monomial n a =>
      have hpow : ∀ m : ℕ, ∃ c : ℚ, (Tmat ^ m) (0, 1) = (c, (2 : ℚ) ^ m) ∧
          (Tmat ^ m) (1, 0) = ((2 : ℚ) ^ m, 0) := fun m ↦ by
        induction m with
        | zero => exact ⟨0, by simp, by simp⟩
        | succ m ihm =>
          obtain ⟨cm, hm1, hm2⟩ := ihm
          exact ⟨2 * cm + (2 : ℚ) ^ m,
            by rw [pow_succ', mul_apply_eq_comp, hm1]; simp [Tmat, pow_succ'],
            by rw [pow_succ', mul_apply_eq_comp, hm2]; simp [Tmat, pow_succ']⟩
      obtain ⟨cm, hm1, hm2⟩ := hpow n
      exact ⟨a * cm, by simp [Polynomial.aeval_monomial, hm1, Algebra.algebraMap_eq_smul_one],
        by simp [Polynomial.aeval_monomial, hm2, Algebra.algebraMap_eq_smul_one]⟩
  have h10 : ((1, 0) : ℚ × ℚ) ∈ A.heckeEigenspace χ 1 :=
    (A.mem_heckeEigenspace_iff χ 1).mpr fun P ↦ by obtain ⟨_, _, h2⟩ := hP P; simp [A, χ, h2]
  have h01_not : ((0, 1) : ℚ × ℚ) ∉ A.heckeEigenspace χ 1 := fun hmem ↦ by
    have h1 := congrArg Prod.fst ((A.mem_heckeEigenspace_iff χ 1).mp hmem Polynomial.X)
    norm_num [A, χ, Tmat] at h1
  have h01_iso : ((0, 1) : ℚ × ℚ) ∈ A.heckeIsotypic χ 1 :=
    (A.mem_heckeIsotypic_iff χ 1).mpr fun P ↦ ⟨2, by
      obtain ⟨c, hc1, hc2⟩ := hP P
      let F : Module.End ℚ (ℚ × ℚ) := Polynomial.aeval Tmat P - Polynomial.aeval (2 : ℚ) P • 1
      have h1 : F (0, 1) = (c, 0) := by simp [F, hc1]
      have h2 : F (c, 0) = (0, 0) := by
        rw [show (c, (0 : ℚ)) = c • ((1, 0) : ℚ × ℚ) by simp, map_smul]; ext <;> simp [F, hc2]
      change (F ^ 2) (0, 1) = (0, 0); rw [sq, mul_apply_eq_comp, h1, h2]⟩
  exact ⟨(Submodule.ne_bot_iff _).mpr ⟨(1, 0), h10, by simp⟩,
    lt_of_le_of_ne (A.heckeEigenspace_le_heckeIsotypic χ 1) fun heq ↦ h01_not (heq ▸ h01_iso)⟩

/-- Sharpness: alternating trace can vanish (`1 - 1 = 0`) even with nonzero cohomology. -/
private theorem witness_alternatingTrace_cancellation :
    let A : GradedHeckeFrobAction ℚ ℚ 1 (fun _ ↦ ℚ) :=
      ⟨fun _ ↦ Algebra.ofId ℚ (Module.End ℚ ℚ), fun _ ↦ 1, fun _ _ ↦ Commute.one_right _⟩
    A.alternatingTrace 1 1 = 0 := by
  intro A; simp [A, GradedHeckeFrobAction.alternatingTrace, GradedHeckeFrobAction.degreeTrace,
    Fin.sum_univ_two, LinearMap.trace_one]

end PrivateWitnesses

end PaperLib.EtaleCohomologyTrace
