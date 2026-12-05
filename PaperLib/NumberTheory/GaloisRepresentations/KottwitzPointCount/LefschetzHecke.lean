module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Trace.Exact
public import TauCeti.LinearAlgebra.Trace.Idempotent

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Alternating Frobenius–Hecke Traces and Quasi-Idempotent Cutouts

This file develops the linear-algebraic alternating-trace and Hecke-projector cutout formalism
isolating middle-degree Galois representations from Grothendieck–Lefschetz trace identities on
Shimura varieties over finite fields. Over a field `K` and degree bound `n : ℕ`, we formalize:
1. Finite-dimensional graded Frobenius cohomology `GradedHeckeCohomology K n`, the unital
   `K`-algebra `HeckeCorrespondence C` (isomorphic to `heckeSubalgebra C`), and the alternating
   Frobenius–Hecke trace `lefschetzTrace C T j`, proving Euler–Poincaré recovery at `(1, 0)`,
   `K`-linearity in `T`, graded-equivalence invariance, direct-sum additivity, and short-exact
   additivity via `LinearMap.trace_eq_add_of_exact`.
2. Quasi-idempotent (`e.op i * e.op i = a • e.op i`) and idempotent (`a = 1`) Hecke projector
   cutouts via `TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range`, together with the
   complementary kernel cutout via `TauCeti.LinearMap.trace_sub_mul_eq_mul_trace_restrict_ker`.
3. Matsushima–Shin middle-degree concentration (`∀ i ≠ d, e.op i = 0`, equivalent to range
   dimension vanishing and, in characteristic zero for `a ≠ 0`, trace vanishing) and parity sign
   elimination `(-1 : K) ^ (d : ℕ) * lefschetzTrace C e j = a * trace(((C.frob d).restrict _) ^ j)`.
4. Concrete zero-axiom cohomological models and sharpness counterexamples: curve cohomology in
   degrees `0..2`, unitary Shimura surface cohomology in degrees `0..4`, Eisenstein cancellation in
   degrees `0..1`, and a nilpotent shear model (`a = 0`) on `K × K`.

## Main declarations

* `LefschetzHeckeCutout.GradedHeckeCohomology`, `LefschetzHeckeCutout.HeckeCorrespondence`,
  `LefschetzHeckeCutout.lefschetzTrace`, `LefschetzHeckeCutout.lefschetzTrace_eq_add_of_exact`.
* `LefschetzHeckeCutout.trace_op_mul_frob_pow_eq_mul_trace_restrict_range`,
  `LefschetzHeckeCutout.lefschetzTrace_eq_mul_sum_restrict_range`.
* `LefschetzHeckeCutout.neg_one_pow_mul_lefschetzTrace_of_concentrated`,
  `LefschetzHeckeCutout.neg_one_pow_mul_lefschetzTrace_of_finrank_range_eq_zero`.
* `LefschetzHeckeCutout.curveCohomology`, `LefschetzHeckeCutout.shimuraSurfaceCohomology`,
  `LefschetzHeckeCutout.eisensteinCohomology`, `LefschetzHeckeCutout.nilpotentShearCohomology`.

## Source correspondence

* R. E. Kottwitz (1992), *Points on some Shimura varieties over finite fields*, J. Amer. Math.
  Soc. 5, 373–444, Section 19; S. W. Shin (2011), *Galois representations arising from some compact
  Shimura varieties*, Ann. of Math. (2) 173, 1645–1741, Sections 5.1–5.2.
-/

@[expose] public section

namespace LefschetzHeckeCutout

open Module

universe u v w z

/-! ### 1. Graded Frobenius Cohomology and the Algebra of Hecke Correspondences -/

/-- Finite-dimensional graded `K`-vector spaces `space i` in degrees `0..degBound` equipped with
geometric Frobenius endomorphisms `frob i : Module.End K (space i)`. -/
structure GradedHeckeCohomology (K : Type u) [Field K] (degBound : ℕ) :
    Type (max u (v + 1)) where
  /-- The degree-`i` cohomology `K`-vector space `H^i`. -/
  space : Fin (degBound + 1) → Type v
  /-- The additive abelian group structure on each graded cohomology space `space i`. -/
  [addCommGroup : ∀ i, AddCommGroup (space i)]
  /-- The `K`-vector space structure on each graded cohomology space `space i`. -/
  [module : ∀ i, Module K (space i)]
  /-- Finite-dimensionality of each graded cohomology space `space i` over `K`. -/
  [finiteDimensional : ∀ i, FiniteDimensional K (space i)]
  /-- The geometric Frobenius endomorphism acting on degree-`i` cohomology `space i`. -/
  frob : ∀ i, Module.End K (space i)

attribute [instance] GradedHeckeCohomology.addCommGroup
  GradedHeckeCohomology.module GradedHeckeCohomology.finiteDimensional

section GradedBasic

variable {K : Type u} [Field K] {n : ℕ}

/-- The Euler–Poincaré characteristic `∑ i, (-1)^i * dim_K H^i` valued in `K`. -/
noncomputable def eulerCharacteristic (C : GradedHeckeCohomology.{u, v} K n) : K :=
  ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) * (finrank K (C.space i) : K)

/-- A graded Hecke correspondence on `C : GradedHeckeCohomology K n` consists of a `K`-linear
endomorphism `op i` in each degree `i : Fin (n + 1)` commuting with `C.frob i`. -/
structure HeckeCorrespondence (C : GradedHeckeCohomology.{u, v} K n) : Type (max u v) where
  /-- The degree-`i` `K`-linear Hecke operator acting on `C.space i`. -/
  op : ∀ i : Fin (n + 1), Module.End K (C.space i)
  /-- Degreewise commutativity of the Hecke operator `op i` with Frobenius `C.frob i`. -/
  comm : ∀ i : Fin (n + 1), Commute (op i) (C.frob i)

namespace HeckeCorrespondence

variable {C : GradedHeckeCohomology.{u, v} K n}

/-- Two Hecke correspondences are equal if and only if their degreewise operators agree. -/
@[ext]
theorem ext {T S : HeckeCorrespondence C} (h : ∀ i : Fin (n + 1), T.op i = S.op i) : T = S := by
  cases T
  cases S
  congr
  exact funext h

/-- Injectivity of the degreewise operator family projection `HeckeCorrespondence.op`. -/
theorem op_injective : Function.Injective (op (C := C)) := fun _ _ h ↦ ext (congrFun h)

/-- The identity Hecke correspondence acting as `1` in every cohomological degree. -/
def id (C : GradedHeckeCohomology.{u, v} K n) : HeckeCorrespondence C :=
  ⟨1, fun i ↦ Commute.one_left (C.frob i)⟩

/-- Composition of two Hecke correspondences `(T.comp S).op i = T.op i * S.op i`. -/
def comp (T S : HeckeCorrespondence C) : HeckeCorrespondence C :=
  ⟨T.op * S.op, fun i ↦ (T.comm i).mul_left (S.comm i)⟩
end HeckeCorrespondence

section HeckeInstances
variable {C : GradedHeckeCohomology.{u, v} K n}
/-- The zero Hecke correspondence acting as `0` in every cohomological degree. -/
scoped instance instZeroHeckeCorrespondence : Zero (HeckeCorrespondence C) :=
  ⟨⟨0, fun i ↦ Commute.zero_left (C.frob i)⟩⟩

/-- The multiplicative identity Hecke correspondence `1 = id C`. -/
scoped instance instOneHeckeCorrespondence : One (HeckeCorrespondence C) :=
  ⟨HeckeCorrespondence.id C⟩

/-- Degreewise addition of Hecke correspondences. -/
scoped instance instAddHeckeCorrespondence : Add (HeckeCorrespondence C) :=
  ⟨fun T S ↦ ⟨T.op + S.op, fun i ↦ (T.comm i).add_left (S.comm i)⟩⟩

/-- Degreewise negation of a Hecke correspondence. -/
scoped instance instNegHeckeCorrespondence : Neg (HeckeCorrespondence C) :=
  ⟨fun T ↦ ⟨-T.op, fun i ↦ (T.comm i).neg_left⟩⟩

/-- Degreewise subtraction of Hecke correspondences. -/
scoped instance instSubHeckeCorrespondence : Sub (HeckeCorrespondence C) :=
  ⟨fun T S ↦ ⟨T.op - S.op, fun i ↦ (T.comm i).sub_left (S.comm i)⟩⟩

/-- Degreewise multiplication (composition) of Hecke correspondences. -/
scoped instance instMulHeckeCorrespondence : Mul (HeckeCorrespondence C) :=
  ⟨HeckeCorrespondence.comp⟩

/-- Scalar multiplication by `c : K` on Hecke correspondences. -/
scoped instance instSMulScalarHeckeCorrespondence : SMul K (HeckeCorrespondence C) :=
  ⟨fun c T ↦ ⟨c • T.op, fun i ↦ Commute.smul_left (T.comm i) c⟩⟩

/-- Natural-number scalar multiplication on Hecke correspondences. -/
scoped instance instSMulNatHeckeCorrespondence : SMul ℕ (HeckeCorrespondence C) :=
  ⟨fun m T ↦ ⟨m • T.op, fun i ↦ Commute.smul_left (T.comm i) m⟩⟩

/-- Integer scalar multiplication on Hecke correspondences. -/
scoped instance instSMulIntHeckeCorrespondence : SMul ℤ (HeckeCorrespondence C) :=
  ⟨fun m T ↦ ⟨m • T.op, fun i ↦ Commute.smul_left (T.comm i) m⟩⟩

/-- Natural-number cast into `HeckeCorrespondence C`. -/
scoped instance instNatCastHeckeCorrespondence : NatCast (HeckeCorrespondence C) :=
  ⟨fun m ↦ ⟨m, fun i ↦ Nat.cast_commute m (C.frob i)⟩⟩

/-- Integer cast into `HeckeCorrespondence C`. -/
scoped instance instIntCastHeckeCorrespondence : IntCast (HeckeCorrespondence C) :=
  ⟨fun m ↦ ⟨m, fun i ↦ Int.cast_commute m (C.frob i)⟩⟩

/-- Natural-number powers of a Hecke correspondence. -/
scoped instance instPowNatHeckeCorrespondence : Pow (HeckeCorrespondence C) ℕ :=
  ⟨fun T m ↦ ⟨T.op ^ m, fun i ↦ (T.comm i).pow_left m⟩⟩
end HeckeInstances

namespace HeckeCorrespondence
variable {C : GradedHeckeCohomology.{u, v} K n}

@[scoped simp] theorem zero_op (i : Fin (n + 1)) : (0 : HeckeCorrespondence C).op i = 0 := rfl

@[scoped simp] theorem one_op (i : Fin (n + 1)) : (1 : HeckeCorrespondence C).op i = 1 := rfl

@[scoped simp] theorem id_eq_one : (id C : HeckeCorrespondence C) = 1 := rfl

@[scoped simp] theorem add_op (T S : HeckeCorrespondence C) (i : Fin (n + 1)) :
    (T + S).op i = T.op i + S.op i := rfl

@[scoped simp] theorem neg_op (T : HeckeCorrespondence C) (i : Fin (n + 1)) :
    (-T).op i = -T.op i := rfl

@[scoped simp] theorem sub_op (T S : HeckeCorrespondence C) (i : Fin (n + 1)) :
    (T - S).op i = T.op i - S.op i := rfl

@[scoped simp] theorem mul_op (T S : HeckeCorrespondence C) (i : Fin (n + 1)) :
    (T * S).op i = T.op i * S.op i := rfl

@[scoped simp] theorem comp_eq_mul (T S : HeckeCorrespondence C) : T.comp S = T * S := rfl

@[scoped simp] theorem smul_op (c : K) (T : HeckeCorrespondence C) (i : Fin (n + 1)) :
    (c • T).op i = c • T.op i := rfl

@[scoped simp] theorem pow_op (T : HeckeCorrespondence C) (m : ℕ) (i : Fin (n + 1)) :
    (T ^ m).op i = (T.op i) ^ m := rfl
end HeckeCorrespondence

section HeckeAlgebraInstances
variable {C : GradedHeckeCohomology.{u, v} K n}
/-- Additive abelian group structure on `HeckeCorrespondence C`. -/
scoped instance instAddCommGroupHeckeCorrespondence : AddCommGroup (HeckeCorrespondence C) :=
  HeckeCorrespondence.op_injective.addCommGroup HeckeCorrespondence.op rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unital associative ring structure on `HeckeCorrespondence C` under degreewise composition. -/
scoped instance instRingHeckeCorrespondence : Ring (HeckeCorrespondence C) :=
  HeckeCorrespondence.op_injective.ring HeckeCorrespondence.op rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `K`-module structure on `HeckeCorrespondence C`. -/
scoped instance instModuleHeckeCorrespondence : Module K (HeckeCorrespondence C) :=
  Function.Injective.module K ⟨⟨HeckeCorrespondence.op, rfl⟩, fun _ _ ↦ rfl⟩
    HeckeCorrespondence.op_injective (fun _ _ ↦ rfl)

/-- Unital `K`-algebra structure on `HeckeCorrespondence C`. -/
scoped instance instAlgebraHeckeCorrespondence : Algebra K (HeckeCorrespondence C) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : HeckeCorrespondence C)
      map_one' := one_smul K (1 : HeckeCorrespondence C)
      map_mul' := fun a b ↦ HeckeCorrespondence.ext fun i ↦ by
        change (a * b) • (1 : Module.End K (C.space i)) =
          (a • (1 : Module.End K (C.space i))) * (b • (1 : Module.End K (C.space i)))
        rw [Algebra.smul_mul_assoc, one_mul, smul_smul]
      map_zero' := zero_smul K (1 : HeckeCorrespondence C)
      map_add' := fun a b ↦ add_smul a b (1 : HeckeCorrespondence C) }
  commutes' c T := HeckeCorrespondence.ext fun i ↦ by
    change (c • (1 : Module.End K (C.space i))) * T.op i =
      T.op i * (c • (1 : Module.End K (C.space i)))
    rw [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
  smul_def' c T := HeckeCorrespondence.ext fun i ↦ by
    change c • T.op i = (c • (1 : Module.End K (C.space i))) * T.op i
    rw [Algebra.smul_mul_assoc, one_mul]
end HeckeAlgebraInstances

namespace HeckeCorrespondence
variable {C : GradedHeckeCohomology.{u, v} K n}

@[scoped simp] theorem algebraMap_op (c : K) (i : Fin (n + 1)) :
    (algebraMap K (HeckeCorrespondence C) c).op i =
      algebraMap K (Module.End K (C.space i)) c := by
  change c • (1 : Module.End K (C.space i)) = algebraMap K (Module.End K (C.space i)) c
  rw [Algebra.smul_def, mul_one]

end HeckeCorrespondence

/-- The unital `K`-subalgebra of `∀ i, Module.End K (C.space i)` commuting with Frobenius. -/
def heckeSubalgebra (C : GradedHeckeCohomology.{u, v} K n) :
    Subalgebra K (∀ i : Fin (n + 1), Module.End K (C.space i)) where
  carrier := {f | ∀ i : Fin (n + 1), Commute (f i) (C.frob i)}
  mul_mem' hf hg i := (hf i).mul_left (hg i)
  one_mem' i := Commute.one_left (C.frob i)
  add_mem' hf hg i := (hf i).add_left (hg i)
  zero_mem' i := Commute.zero_left (C.frob i)
  algebraMap_mem' c i := Algebra.commute_algebraMap_left c (C.frob i)

/-- The `K`-submodule of `∀ i, Module.End K (C.space i)` underlying `heckeSubalgebra C`. -/
def heckeSubmodule (C : GradedHeckeCohomology.{u, v} K n) :
    Submodule K (∀ i : Fin (n + 1), Module.End K (C.space i)) :=
  (heckeSubalgebra C).toSubmodule

@[scoped simp] theorem mem_heckeSubalgebra_iff {C : GradedHeckeCohomology.{u, v} K n}
    {f : ∀ i : Fin (n + 1), Module.End K (C.space i)} :
    f ∈ heckeSubalgebra C ↔ ∀ i : Fin (n + 1), Commute (f i) (C.frob i) := Iff.rfl

@[scoped simp] theorem mem_heckeSubmodule_iff {C : GradedHeckeCohomology.{u, v} K n}
    {f : ∀ i : Fin (n + 1), Module.End K (C.space i)} :
    f ∈ heckeSubmodule C ↔ ∀ i : Fin (n + 1), Commute (f i) (C.frob i) := Iff.rfl

/-- Canonical `K`-algebra isomorphism between `HeckeCorrespondence C` and `heckeSubalgebra C`. -/
def heckeAlgEquiv (C : GradedHeckeCohomology.{u, v} K n) :
    HeckeCorrespondence C ≃ₐ[K] heckeSubalgebra C where
  toFun T := ⟨T.op, T.comm⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' c := Subtype.ext (funext fun i ↦ HeckeCorrespondence.algebraMap_op c i)

/-- Evaluation of `heckeAlgEquiv C` on `T` agrees degreewise with `T.op`. -/
theorem heckeAlgEquiv_apply_coe {C : GradedHeckeCohomology.{u, v} K n}
    (T : HeckeCorrespondence C) (i : Fin (n + 1)) :
    ((heckeAlgEquiv C T : heckeSubalgebra C) : ∀ k, Module.End K (C.space k)) i = T.op i := rfl

end GradedBasic

/-! ### 2. The Grothendieck–Lefschetz Alternating Frobenius–Hecke Trace -/

section LefschetzTrace

variable {K : Type u} [Field K] {n : ℕ}

/-- The Grothendieck–Lefschetz alternating Frobenius–Hecke trace. -/
noncomputable def lefschetzTrace (C : GradedHeckeCohomology.{u, v} K n)
    (T : HeckeCorrespondence C) (j : ℕ) : K :=
  ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (C.space i) (T.op i * (C.frob i) ^ j)

@[scoped simp] theorem lefschetzTrace_zero (C : GradedHeckeCohomology.{u, v} K n) (j : ℕ) :
    lefschetzTrace C 0 j = 0 := by
  simp only [lefschetzTrace, HeckeCorrespondence.zero_op, zero_mul, map_zero, mul_zero,
    Finset.sum_const_zero]

/-- Additivity of `lefschetzTrace` in the Hecke correspondence `T`. -/
theorem lefschetzTrace_add (C : GradedHeckeCohomology.{u, v} K n)
    (T₁ T₂ : HeckeCorrespondence C) (j : ℕ) :
    lefschetzTrace C (T₁ + T₂) j = lefschetzTrace C T₁ j + lefschetzTrace C T₂ j := by
  unfold lefschetzTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HeckeCorrespondence.add_op, add_mul, map_add, mul_add]

/-- Compatibility of `lefschetzTrace` with `K`-scalar multiplication on `T`. -/
theorem lefschetzTrace_smul (C : GradedHeckeCohomology.{u, v} K n)
    (c : K) (T : HeckeCorrespondence C) (j : ℕ) :
    lefschetzTrace C (c • T) j = c * lefschetzTrace C T j := by
  unfold lefschetzTrace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HeckeCorrespondence.smul_op, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- Negation linearity of `lefschetzTrace` in `T`. -/
theorem lefschetzTrace_neg (C : GradedHeckeCohomology.{u, v} K n)
    (T : HeckeCorrespondence C) (j : ℕ) : lefschetzTrace C (-T) j = -lefschetzTrace C T j := by
  simpa only [neg_one_smul, neg_one_mul] using lefschetzTrace_smul C (-1 : K) T j

/-- Subtraction linearity of `lefschetzTrace` in `T`. -/
theorem lefschetzTrace_sub (C : GradedHeckeCohomology.{u, v} K n)
    (T₁ T₂ : HeckeCorrespondence C) (j : ℕ) :
    lefschetzTrace C (T₁ - T₂) j = lefschetzTrace C T₁ j - lefschetzTrace C T₂ j := by
  rw [sub_eq_add_neg, lefschetzTrace_add, lefschetzTrace_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `lefschetzTrace` in `T`. -/
theorem lefschetzTrace_sum {ι : Type*} (C : GradedHeckeCohomology.{u, v} K n)
    (s : Finset ι) (f : ι → HeckeCorrespondence C) (j : ℕ) :
    lefschetzTrace C (∑ x ∈ s, f x) j = ∑ x ∈ s, lefschetzTrace C (f x) j := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, lefschetzTrace_zero, Finset.sum_empty]
  | @insert a s ha ih => rw [Finset.sum_insert ha, lefschetzTrace_add, ih, Finset.sum_insert ha]

/-- For fixed `j : ℕ`, `lefschetzTrace C · j` as a `K`-linear functional. -/
noncomputable def lefschetzTraceLinearMap (C : GradedHeckeCohomology.{u, v} K n) (j : ℕ) :
    HeckeCorrespondence C →ₗ[K] K where
  toFun T := lefschetzTrace C T j
  map_add' T₁ T₂ := lefschetzTrace_add C T₁ T₂ j
  map_smul' c T := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact lefschetzTrace_smul C c T j

@[scoped simp] theorem lefschetzTraceLinearMap_apply (C : GradedHeckeCohomology.{u, v} K n)
    (T : HeckeCorrespondence C) (j : ℕ) :
    lefschetzTraceLinearMap C j T = lefschetzTrace C T j := rfl

/-- At `j = 0`, `lefschetzTrace C T 0` reduces to the alternating trace of `T.op i`. -/
theorem lefschetzTrace_zero_exp (C : GradedHeckeCohomology.{u, v} K n)
    (T : HeckeCorrespondence C) : lefschetzTrace C T 0 =
      ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (C.space i) (T.op i) := by
  unfold lefschetzTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_zero, mul_one]

/-- At `T = 1`, `lefschetzTrace C 1 j` is the pure Grothendieck–Lefschetz Frobenius trace. -/
theorem lefschetzTrace_one_op (C : GradedHeckeCohomology.{u, v} K n) (j : ℕ) :
    lefschetzTrace C 1 j =
      ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) * LinearMap.trace K (C.space i) ((C.frob i) ^ j) := by
  unfold lefschetzTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HeckeCorrespondence.one_op, one_mul]

/-- At `(1, 0)`, `lefschetzTrace` recovers `∑ i, (-1)^i * finrank K (C.space i)`. -/
theorem lefschetzTrace_one_zero (C : GradedHeckeCohomology.{u, v} K n) :
    lefschetzTrace C 1 0 = ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) * (finrank K (C.space i) : K) := by
  rw [lefschetzTrace_zero_exp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HeckeCorrespondence.one_op, LinearMap.trace_one]

/-- At `(HeckeCorrespondence.id C, 0)`, `lefschetzTrace` equals `eulerCharacteristic C`. -/
theorem lefschetzTrace_id_zero (C : GradedHeckeCohomology.{u, v} K n) :
    lefschetzTrace C (HeckeCorrespondence.id C) 0 = eulerCharacteristic C :=
  lefschetzTrace_one_zero C

/-- Central symmetry of `lefschetzTrace` on the Hecke algebra. -/
theorem lefschetzTrace_mul_comm (C : GradedHeckeCohomology.{u, v} K n)
    (T₁ T₂ : HeckeCorrespondence C) (j : ℕ) :
    lefschetzTrace C (T₁ * T₂) j = lefschetzTrace C (T₂ * T₁) j := by
  unfold lefschetzTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hcomm : T₂.op i * (C.frob i) ^ j = (C.frob i) ^ j * T₂.op i :=
    ((T₂.comm i).pow_right j).eq
  rw [HeckeCorrespondence.mul_op, HeckeCorrespondence.mul_op, mul_assoc, hcomm, ← mul_assoc,
    LinearMap.trace_mul_comm, mul_assoc]

/-! ### 2a. Graded Linear Equivalences, Direct Sums, and Short Exact Sequences -/

/-- A Frobenius-equivariant graded `K`-linear equivalence between `C₁` and `C₂`. -/
structure GradedEquiv (C₁ : GradedHeckeCohomology.{u, v} K n)
    (C₂ : GradedHeckeCohomology.{u, w} K n) : Type (max u v w) where
  /-- Degreewise `K`-linear isomorphism `C₁.space i ≃ₗ[K] C₂.space i`. -/
  equiv : ∀ i : Fin (n + 1), C₁.space i ≃ₗ[K] C₂.space i
  /-- Compatibility of `equiv i` with Frobenius via `LinearEquiv.conj`. -/
  frob_conj : ∀ i : Fin (n + 1), (equiv i).conj (C₁.frob i) = C₂.frob i

namespace GradedEquiv

private lemma conj_mul {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) (f g : Module.End K M) : e.conj (f * g) = e.conj f * e.conj g := by
  ext x
  simp only [LinearEquiv.conj_apply, mul_apply_eq_comp, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private lemma conj_pow {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) (f : Module.End K M) (j : ℕ) : e.conj (f ^ j) = (e.conj f) ^ j := by
  induction j with
  | zero =>
    ext x
    simp only [pow_zero, one_apply_eq_self, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  | succ j ih => rw [pow_succ, conj_mul, ih, pow_succ]

/-- Pushforward of a Hecke correspondence along a `GradedEquiv` by degreewise conjugation. -/
def mapHecke {C₁ : GradedHeckeCohomology.{u, v} K n} {C₂ : GradedHeckeCohomology.{u, w} K n}
    (E : GradedEquiv C₁ C₂) (T : HeckeCorrespondence C₁) : HeckeCorrespondence C₂ where
  op := fun i ↦ (E.equiv i).conj (T.op i)
  comm := fun i ↦ by
    rw [Commute, SemiconjBy, ← E.frob_conj i, ← conj_mul, ← conj_mul, (T.comm i).eq]

@[scoped simp]
theorem mapHecke_op {C₁ : GradedHeckeCohomology.{u, v} K n}
    {C₂ : GradedHeckeCohomology.{u, w} K n}
    (E : GradedEquiv C₁ C₂) (T : HeckeCorrespondence C₁) (i : Fin (n + 1)) :
    (E.mapHecke T).op i = (E.equiv i).conj (T.op i) := rfl

/-- Invariance of `eulerCharacteristic` under a `GradedEquiv`. -/
theorem eulerCharacteristic_eq {C₁ : GradedHeckeCohomology.{u, v} K n}
    {C₂ : GradedHeckeCohomology.{u, w} K n} (E : GradedEquiv C₁ C₂) :
    eulerCharacteristic C₁ = eulerCharacteristic C₂ := by
  unfold eulerCharacteristic
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearEquiv.finrank_eq (E.equiv i)]

/-- Conjugation invariance of `lefschetzTrace` under a graded linear equivalence `E`. -/
theorem lefschetzTrace_mapHecke {C₁ : GradedHeckeCohomology.{u, v} K n}
    {C₂ : GradedHeckeCohomology.{u, w} K n} (E : GradedEquiv C₁ C₂)
    (T : HeckeCorrespondence C₁) (j : ℕ) :
    lefschetzTrace C₂ (E.mapHecke T) j = lefschetzTrace C₁ T j := by
  unfold lefschetzTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [mapHecke_op, ← E.frob_conj i, ← conj_pow, ← conj_mul, LinearMap.trace_conj']

end GradedEquiv

private lemma prodMap_mul_end {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f₁ f₂ : Module.End R M) (g₁ g₂ : Module.End R N) :
    LinearMap.prodMap f₁ g₁ * LinearMap.prodMap f₂ g₂ =
      LinearMap.prodMap (f₁ * f₂) (g₁ * g₂) :=
  LinearMap.ext fun _ ↦ Prod.ext rfl rfl

private lemma prodMap_pow_end {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : Module.End R M) (g : Module.End R N) (j : ℕ) :
    (LinearMap.prodMap f g) ^ j = LinearMap.prodMap (f ^ j) (g ^ j) := by
  induction j with
  | zero => exact LinearMap.ext fun _ ↦ Prod.ext rfl rfl
  | succ j ih => rw [pow_succ, ih, prodMap_mul_end, pow_succ, pow_succ]

/-- Degreewise direct sum `C₁ ⊕ C₂` of two graded Frobenius cohomologies of degree bound `n`. -/
def GradedHeckeCohomology.directSum (C₁ : GradedHeckeCohomology.{u, v} K n)
    (C₂ : GradedHeckeCohomology.{u, w} K n) : GradedHeckeCohomology.{u, max v w} K n where
  space := fun i ↦ C₁.space i × C₂.space i
  frob := fun i ↦ LinearMap.prodMap (C₁.frob i) (C₂.frob i)

/-- Diagonal direct sum `T₁ ⊕ T₂` of Hecke correspondences on `C₁.directSum C₂`. -/
def HeckeCorrespondence.directSum {C₁ : GradedHeckeCohomology.{u, v} K n}
    {C₂ : GradedHeckeCohomology.{u, w} K n}
    (T₁ : HeckeCorrespondence C₁) (T₂ : HeckeCorrespondence C₂) :
    HeckeCorrespondence (C₁.directSum C₂) where
  op := fun i ↦ LinearMap.prodMap (T₁.op i) (T₂.op i)
  comm := fun i ↦ by
    change LinearMap.prodMap (T₁.op i) (T₂.op i) * LinearMap.prodMap (C₁.frob i) (C₂.frob i) =
      LinearMap.prodMap (C₁.frob i) (C₂.frob i) * LinearMap.prodMap (T₁.op i) (T₂.op i)
    rw [prodMap_mul_end, prodMap_mul_end, (T₁.comm i).eq, (T₂.comm i).eq]

/-- Direct-sum additivity of `lefschetzTrace`. -/
theorem lefschetzTrace_directSum {C₁ : GradedHeckeCohomology.{u, v} K n}
    {C₂ : GradedHeckeCohomology.{u, w} K n}
    (T₁ : HeckeCorrespondence C₁) (T₂ : HeckeCorrespondence C₂) (j : ℕ) :
    lefschetzTrace (C₁.directSum C₂) (T₁.directSum T₂) j =
      lefschetzTrace C₁ T₁ j + lefschetzTrace C₂ T₂ j := by
  unfold lefschetzTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (-1 : K) ^ (i : ℕ) *
      LinearMap.trace K (C₁.space i × C₂.space i)
        (LinearMap.prodMap (T₁.op i) (T₂.op i) *
          (LinearMap.prodMap (C₁.frob i) (C₂.frob i)) ^ j) = _
  rw [prodMap_pow_end, prodMap_mul_end, LinearMap.trace_prodMap', mul_add]

/-- Direct-sum additivity of `eulerCharacteristic`. -/
theorem eulerCharacteristic_directSum (C₁ : GradedHeckeCohomology.{u, v} K n)
    (C₂ : GradedHeckeCohomology.{u, w} K n) :
    eulerCharacteristic (C₁.directSum C₂) =
      eulerCharacteristic C₁ + eulerCharacteristic C₂ := by
  have h1 : HeckeCorrespondence.id (C₁.directSum C₂) =
      HeckeCorrespondence.directSum (HeckeCorrespondence.id C₁) (HeckeCorrespondence.id C₂) :=
    HeckeCorrespondence.ext fun _ ↦ LinearMap.ext fun _ ↦ Prod.ext rfl rfl
  rw [← lefschetzTrace_id_zero, ← lefschetzTrace_id_zero C₁, ← lefschetzTrace_id_zero C₂, h1,
    lefschetzTrace_directSum]

/-- A Frobenius-equivariant short exact sequence `0 → C_sub → C_mid → C_quot → 0` of graded
Frobenius cohomologies in degrees `0, ..., n`. -/
structure GradedShortExactSeq (C_sub : GradedHeckeCohomology.{u, v} K n)
    (C_mid : GradedHeckeCohomology.{u, w} K n)
    (C_quot : GradedHeckeCohomology.{u, z} K n) : Type (max u v w z) where
  /-- Degreewise injective `K`-linear inclusion `C_sub.space i →ₗ[K] C_mid.space i`. -/
  inl : ∀ i : Fin (n + 1), C_sub.space i →ₗ[K] C_mid.space i
  /-- Degreewise surjective `K`-linear projection `C_mid.space i →ₗ[K] C_quot.space i`. -/
  proj : ∀ i : Fin (n + 1), C_mid.space i →ₗ[K] C_quot.space i
  /-- Injectivity of `inl i` in every degree `i`. -/
  injective_inl : ∀ i : Fin (n + 1), Function.Injective (inl i)
  /-- Surjectivity of `proj i` in every degree `i`. -/
  surjective_proj : ∀ i : Fin (n + 1), Function.Surjective (proj i)
  /-- Exactness of `inl i` and `proj i` at `C_mid.space i` in every degree `i`. -/
  exact : ∀ i : Fin (n + 1), Function.Exact (inl i) (proj i)
  /-- Frobenius equivariance of `inl i` in every degree `i`. -/
  frob_inl : ∀ i : Fin (n + 1), C_mid.frob i ∘ₗ inl i = inl i ∘ₗ C_sub.frob i
  /-- Frobenius equivariance of `proj i` in every degree `i`. -/
  proj_frob : ∀ i : Fin (n + 1), proj i ∘ₗ C_mid.frob i = C_quot.frob i ∘ₗ proj i

private lemma comp_pow_intertwine {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {g : M →ₗ[K] N} {fM : Module.End K M} {fN : Module.End K N}
    (h : fN ∘ₗ g = g ∘ₗ fM) (j : ℕ) : (fN ^ j) ∘ₗ g = g ∘ₗ (fM ^ j) := by
  induction j with
  | zero => exact LinearMap.ext fun _ ↦ rfl
  | succ j ih =>
    change ((fN ^ j) ∘ₗ fN) ∘ₗ g = g ∘ₗ ((fM ^ j) ∘ₗ fM)
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

/-- Additivity of `lefschetzTrace` along a Frobenius-equivariant graded short exact sequence
`0 → C_sub → C_mid → C_quot → 0` via `LinearMap.trace_eq_add_of_exact`. -/
theorem lefschetzTrace_eq_add_of_exact {C_sub : GradedHeckeCohomology.{u, v} K n}
    {C_mid : GradedHeckeCohomology.{u, w} K n} {C_quot : GradedHeckeCohomology.{u, z} K n}
    (S : GradedShortExactSeq C_sub C_mid C_quot)
    (T_sub : HeckeCorrespondence C_sub) (T_mid : HeckeCorrespondence C_mid)
    (T_quot : HeckeCorrespondence C_quot)
    (h_sub : ∀ i : Fin (n + 1), T_mid.op i ∘ₗ S.inl i = S.inl i ∘ₗ T_sub.op i)
    (h_quot : ∀ i : Fin (n + 1), S.proj i ∘ₗ T_mid.op i = T_quot.op i ∘ₗ S.proj i)
    (j : ℕ) :
    lefschetzTrace C_mid T_mid j =
      lefschetzTrace C_sub T_sub j + lefschetzTrace C_quot T_quot j := by
  unfold lefschetzTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf_sub : ((C_mid.frob i) ^ j) ∘ₗ S.inl i = S.inl i ∘ₗ ((C_sub.frob i) ^ j) :=
    comp_pow_intertwine (S.frob_inl i) j
  have hf_quot : S.proj i ∘ₗ ((C_mid.frob i) ^ j) = ((C_quot.frob i) ^ j) ∘ₗ S.proj i :=
    (comp_pow_intertwine (S.proj_frob i).symm j).symm
  have hT_sub : (T_mid.op i * (C_mid.frob i) ^ j) ∘ₗ S.inl i =
      S.inl i ∘ₗ (T_sub.op i * (C_sub.frob i) ^ j) := by
    change (T_mid.op i ∘ₗ (C_mid.frob i) ^ j) ∘ₗ S.inl i =
      S.inl i ∘ₗ (T_sub.op i ∘ₗ (C_sub.frob i) ^ j)
    rw [LinearMap.comp_assoc, hf_sub, ← LinearMap.comp_assoc, h_sub i, LinearMap.comp_assoc]
  have hT_quot : S.proj i ∘ₗ (T_mid.op i * (C_mid.frob i) ^ j) =
      (T_quot.op i * (C_quot.frob i) ^ j) ∘ₗ S.proj i := by
    change S.proj i ∘ₗ (T_mid.op i ∘ₗ (C_mid.frob i) ^ j) =
      (T_quot.op i ∘ₗ (C_quot.frob i) ^ j) ∘ₗ S.proj i
    rw [← LinearMap.comp_assoc, h_quot i, LinearMap.comp_assoc, hf_quot, ← LinearMap.comp_assoc]
  rw [LinearMap.trace_eq_add_of_exact (S.injective_inl i) (S.surjective_proj i)
    (S.exact i) hT_sub hT_quot, mul_add]

/-- Additivity of `eulerCharacteristic` along any `GradedShortExactSeq`. -/
theorem eulerCharacteristic_eq_add_of_exact {C_sub : GradedHeckeCohomology.{u, v} K n}
    {C_mid : GradedHeckeCohomology.{u, w} K n} {C_quot : GradedHeckeCohomology.{u, z} K n}
    (S : GradedShortExactSeq C_sub C_mid C_quot) :
    eulerCharacteristic C_mid = eulerCharacteristic C_sub + eulerCharacteristic C_quot := by
  rw [← lefschetzTrace_id_zero C_mid, ← lefschetzTrace_id_zero C_sub,
    ← lefschetzTrace_id_zero C_quot]
  exact lefschetzTrace_eq_add_of_exact S 1 1 1
    (fun _ ↦ (LinearMap.id_comp _).trans (LinearMap.comp_id _).symm)
    (fun _ ↦ (LinearMap.comp_id _).trans (LinearMap.id_comp _).symm) 0

end LefschetzTrace

/-! ### 3. Idempotent and Quasi-Idempotent Hecke Projector Cutouts -/

section ProjectorCutout

variable {K : Type u} [Field K] {n : ℕ}

/-- A Hecke correspondence `e` is quasi-idempotent with scalar `a : K` if
`e.op i * e.op i = a • e.op i` holds in every cohomological degree `i`. -/
def HeckeCorrespondence.IsQuasiIdempotent {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (a : K) : Prop :=
  ∀ i : Fin (n + 1), e.op i * e.op i = a • e.op i

/-- A Hecke correspondence `e` is idempotent if `IsIdempotentElem (e.op i)` holds in every
cohomological degree `i`. -/
def HeckeCorrespondence.IsIdempotent {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) : Prop :=
  ∀ i : Fin (n + 1), IsIdempotentElem (e.op i)

/-- Every idempotent Hecke correspondence is quasi-idempotent with scalar `a = 1`. -/
theorem HeckeCorrespondence.IsIdempotent.isQuasiIdempotent_one
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C}
    (he : e.IsIdempotent) : e.IsQuasiIdempotent 1 := fun i ↦ by
  rw [one_smul]
  exact (he i).eq

/-- Characterization of `IsQuasiIdempotent e a` as `e * e = a • e` in `HeckeCorrespondence C`. -/
theorem HeckeCorrespondence.isQuasiIdempotent_iff_mul_self
    {C : GradedHeckeCohomology.{u, v} K n} (e : HeckeCorrespondence C) (a : K) :
    e.IsQuasiIdempotent a ↔ e * e = a • e :=
  ⟨fun h ↦ HeckeCorrespondence.ext h,
    fun h i ↦ congrArg (fun T : HeckeCorrespondence C ↦ T.op i) h⟩

/-- Scaling a quasi-idempotent Hecke correspondence `e` with scalar `a` by `c : K` produces a
quasi-idempotent Hecke correspondence with scalar `c * a`. -/
theorem HeckeCorrespondence.IsQuasiIdempotent.smul {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} (he : e.IsQuasiIdempotent a) (c : K) :
    (c • e).IsQuasiIdempotent (c * a) := fun i ↦ by
  simp only [HeckeCorrespondence.smul_op, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he i,
    smul_smul]
  congr 1
  ring

/-- For a quasi-idempotent `e` with scalar `a`, `a • 1 - e` is also quasi-idempotent with scalar
`a`. -/
theorem HeckeCorrespondence.IsQuasiIdempotent.sub_from_smul_one
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K}
    (he : e.IsQuasiIdempotent a) :
    (a • (1 : HeckeCorrespondence C) - e).IsQuasiIdempotent a := fun i ↦ by
  simp only [HeckeCorrespondence.sub_op, HeckeCorrespondence.smul_op, HeckeCorrespondence.one_op]
  rw [mul_sub, sub_mul, sub_mul, he i, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
    mul_one, Algebra.smul_mul_assoc, one_mul, smul_sub, smul_smul]
  abel

/-- Every power `(C.frob i) ^ j` commutes with `e.op i` for any `e : HeckeCorrespondence C`. -/
theorem commute_frob_pow {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) (j : ℕ) :
    Commute (e.op i) ((C.frob i) ^ j) :=
  (e.comm i).pow_right j

/-- Geometric Frobenius `C.frob i` preserves `LinearMap.range (e.op i)`. -/
theorem frob_mem_range {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) :
    ∀ x ∈ LinearMap.range (e.op i), C.frob i x ∈ LinearMap.range (e.op i) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨C.frob i y, by rw [← mul_apply_eq_comp, (e.comm i).eq, mul_apply_eq_comp]⟩

/-- Every power `(C.frob i) ^ j` preserves `LinearMap.range (e.op i)`. -/
theorem frob_pow_mem_range {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) (j : ℕ) :
    ∀ x ∈ LinearMap.range (e.op i), ((C.frob i) ^ j) x ∈ LinearMap.range (e.op i) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨((C.frob i) ^ j) y,
    by rw [← mul_apply_eq_comp, (commute_frob_pow e i j).eq, mul_apply_eq_comp]⟩

/-- Geometric Frobenius `C.frob i` preserves `LinearMap.ker (e.op i)`. -/
theorem frob_mem_ker {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) :
    ∀ x ∈ LinearMap.ker (e.op i), C.frob i x ∈ LinearMap.ker (e.op i) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← mul_apply_eq_comp, (e.comm i).eq, mul_apply_eq_comp, hx, map_zero]

/-- Every power `(C.frob i) ^ j` preserves `LinearMap.ker (e.op i)`. -/
theorem frob_pow_mem_ker {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) (j : ℕ) :
    ∀ x ∈ LinearMap.ker (e.op i), ((C.frob i) ^ j) x ∈ LinearMap.ker (e.op i) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← mul_apply_eq_comp, (commute_frob_pow e i j).eq, mul_apply_eq_comp, hx, map_zero]

private lemma pow_mem_of_mem {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (p : Submodule K M) (hf : ∀ x ∈ p, f x ∈ p) (j : ℕ) :
    ∀ x ∈ p, (f ^ j) x ∈ p := by
  induction j with
  | zero => exact fun _ hx ↦ hx
  | succ k ih =>
    intro x hx
    rw [pow_succ', mul_apply_eq_comp]
    exact hf _ (ih x hx)

private lemma restrict_pow_eq_pow_restrict {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (p : Submodule K M) (hf : ∀ x ∈ p, f x ∈ p) (j : ℕ)
    (hfj : ∀ x ∈ p, (f ^ j) x ∈ p) : (f ^ j).restrict hfj = (f.restrict hf) ^ j := by
  induction j with
  | zero => exact LinearMap.ext fun _ ↦ rfl
  | succ j ih =>
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [LinearMap.coe_restrict_apply, pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
    have hstep := congrArg (fun L : Module.End K p ↦ (L (f.restrict hf x) : M))
      (ih (pow_mem_of_mem f p hf j))
    simpa only [LinearMap.coe_restrict_apply] using hstep

/-- Restricting `(C.frob i) ^ j` to `LinearMap.range (e.op i)` agrees with the `j`-th power of
`(C.frob i).restrict (frob_mem_range e i)`. -/
theorem restrict_frob_pow_eq_pow_restrict {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) (j : ℕ) :
    ((C.frob i) ^ j).restrict (frob_pow_mem_range e i j) =
      ((C.frob i).restrict (frob_mem_range e i)) ^ j :=
  restrict_pow_eq_pow_restrict (C.frob i) (LinearMap.range (e.op i)) (frob_mem_range e i) j
    (frob_pow_mem_range e i j)

/-- **Degreewise Quasi-Idempotent Hecke Projector Cutout**: if `e.op i * e.op i = a • e.op i`,
then `Tr(e.op i * (C.frob i) ^ j)` equals `a` times the trace of
`((C.frob i).restrict (frob_mem_range e i)) ^ j` on `LinearMap.range (e.op i)`. -/
theorem trace_op_mul_frob_pow_eq_mul_trace_restrict_range
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K}
    (he : e.IsQuasiIdempotent a) (i : Fin (n + 1)) (j : ℕ) :
    LinearMap.trace K (C.space i) (e.op i * (C.frob i) ^ j) =
      a * LinearMap.trace K (LinearMap.range (e.op i))
        (((C.frob i).restrict (frob_mem_range e i)) ^ j) := by
  have htr := TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range (he i)
    (commute_frob_pow e i j) (frob_pow_mem_range e i j)
  rwa [restrict_frob_pow_eq_pow_restrict e i j] at htr

/-- **Degreewise Idempotent Hecke Projector Cutout** (`a = 1`). -/
theorem trace_op_mul_frob_pow_eq_trace_restrict_range_of_isIdempotent
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C}
    (he : e.IsIdempotent) (i : Fin (n + 1)) (j : ℕ) :
    LinearMap.trace K (C.space i) (e.op i * (C.frob i) ^ j) =
      LinearMap.trace K (LinearMap.range (e.op i))
        (((C.frob i).restrict (frob_mem_range e i)) ^ j) := by
  simpa only [one_mul] using
    trace_op_mul_frob_pow_eq_mul_trace_restrict_range he.isQuasiIdempotent_one i j

/-- **Degreewise Complementary Kernel Cutout** via `trace_sub_mul_eq_mul_trace_restrict_ker`. -/
theorem trace_sub_op_mul_frob_pow_eq_mul_trace_restrict_ker
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K}
    (he : e.IsQuasiIdempotent a) (i : Fin (n + 1)) (j : ℕ) :
    LinearMap.trace K (C.space i) ((a • 1 - e.op i) * (C.frob i) ^ j) =
      a * LinearMap.trace K (LinearMap.ker (e.op i))
        (((C.frob i).restrict (frob_mem_ker e i)) ^ j) := by
  have htr := TauCeti.LinearMap.trace_sub_mul_eq_mul_trace_restrict_ker (he i)
    (commute_frob_pow e i j) (frob_pow_mem_ker e i j)
  rwa [restrict_pow_eq_pow_restrict (C.frob i) (LinearMap.ker (e.op i)) (frob_mem_ker e i) j
    (frob_pow_mem_ker e i j)] at htr

/-- The Hecke-isotypic cutout graded Frobenius cohomology `C.cutout e`. -/
def GradedHeckeCohomology.cutout (C : GradedHeckeCohomology.{u, v} K n)
    (e : HeckeCorrespondence C) : GradedHeckeCohomology.{u, v} K n where
  space := fun i ↦ LinearMap.range (e.op i)
  frob := fun i ↦ (C.frob i).restrict (frob_mem_range e i)

/-- The complementary kernel cutout graded Frobenius cohomology `C.kerCutout e`. -/
def GradedHeckeCohomology.kerCutout (C : GradedHeckeCohomology.{u, v} K n)
    (e : HeckeCorrespondence C) : GradedHeckeCohomology.{u, v} K n where
  space := fun i ↦ LinearMap.ker (e.op i)
  frob := fun i ↦ (C.frob i).restrict (frob_mem_ker e i)

@[scoped simp] theorem GradedHeckeCohomology.cutout_space (C : GradedHeckeCohomology.{u, v} K n)
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) :
    (C.cutout e).space i = LinearMap.range (e.op i) := rfl

@[scoped simp] theorem GradedHeckeCohomology.cutout_frob (C : GradedHeckeCohomology.{u, v} K n)
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) :
    (C.cutout e).frob i = (C.frob i).restrict (frob_mem_range e i) := rfl

/-- **Cutout Alternating Trace Formula (Explicit Sum Form)**. -/
theorem lefschetzTrace_eq_sum_restrict_range {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} (he : e.IsQuasiIdempotent a) (j : ℕ) :
    lefschetzTrace C e j = ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) *
      (a * LinearMap.trace K (LinearMap.range (e.op i))
        (((C.frob i).restrict (frob_mem_range e i)) ^ j)) := by
  unfold lefschetzTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_op_mul_frob_pow_eq_mul_trace_restrict_range he i j]

/-- **Cutout Alternating Trace Formula (Factored Scalar Form)**. -/
theorem lefschetzTrace_eq_mul_sum_restrict_range {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} (he : e.IsQuasiIdempotent a) (j : ℕ) :
    lefschetzTrace C e j = a * ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) *
      LinearMap.trace K (LinearMap.range (e.op i))
        (((C.frob i).restrict (frob_mem_range e i)) ^ j) := by
  rw [lefschetzTrace_eq_sum_restrict_range he j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- **Intrinsic Cutout Cohomology Trace Identity**. -/
theorem lefschetzTrace_eq_mul_cutout {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} (he : e.IsQuasiIdempotent a) (j : ℕ) :
    lefschetzTrace C e j = a * lefschetzTrace (C.cutout e) 1 j := by
  rw [lefschetzTrace_eq_mul_sum_restrict_range he j, lefschetzTrace_one_op]
  rfl

/-- Idempotent (`a = 1`) specialization of `lefschetzTrace_eq_mul_cutout`. -/
theorem lefschetzTrace_idempotent_eq_cutout {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} (he : e.IsIdempotent) (j : ℕ) :
    lefschetzTrace C e j = lefschetzTrace (C.cutout e) 1 j := by
  simpa only [one_mul] using lefschetzTrace_eq_mul_cutout he.isQuasiIdempotent_one j

/-- At `j = 0`, `lefschetzTrace C e 0` equals `a * eulerCharacteristic (C.cutout e)`. -/
theorem lefschetzTrace_quasiIdempotent_zero_exp {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} (he : e.IsQuasiIdempotent a) :
    lefschetzTrace C e 0 = a * eulerCharacteristic (C.cutout e) := by
  rw [lefschetzTrace_eq_mul_cutout he 0, lefschetzTrace_one_zero]
  rfl

/-- Range-plus-kernel decomposition of `a * lefschetzTrace C 1 j` into `C.cutout e` and
`C.kerCutout e`. -/
theorem mul_lefschetzTrace_one_eq_cutout_add_kerCutout
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K}
    (he : e.IsQuasiIdempotent a) (j : ℕ) :
    a * lefschetzTrace C 1 j =
      a * lefschetzTrace (C.cutout e) 1 j + a * lefschetzTrace (C.kerCutout e) 1 j := by
  have hker : lefschetzTrace C (a • 1 - e) j = a * lefschetzTrace (C.kerCutout e) 1 j := by
    unfold lefschetzTrace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [HeckeCorrespondence.sub_op, HeckeCorrespondence.smul_op, HeckeCorrespondence.one_op,
      one_mul]
    rw [trace_sub_op_mul_frob_pow_eq_mul_trace_restrict_ker he i j]
    change _ = a * ((-1 : K) ^ (i : ℕ) *
      LinearMap.trace K (LinearMap.ker (e.op i))
        (((C.frob i).restrict (frob_mem_ker e i)) ^ j))
    ring
  rw [← lefschetzTrace_smul, ← lefschetzTrace_eq_mul_cutout he j, ← hker, ← lefschetzTrace_add,
    add_sub_cancel]

end ProjectorCutout

/-! ### 4. Matsushima–Shin Middle-Degree Concentration and Sign Elimination -/

section MiddleDegreeConcentration

variable {K : Type u} [Field K] {n : ℕ}

/-- A Hecke correspondence `e` is concentrated in degree `d : Fin (n + 1)` if `e.op i = 0` for
every degree `i ≠ d`. -/
def HeckeCorrespondence.IsConcentratedAt {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (d : Fin (n + 1)) : Prop :=
  ∀ i : Fin (n + 1), i ≠ d → e.op i = 0

private lemma end_eq_zero_iff_finrank_range_eq_zero {M : Type v} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (f : Module.End K M) :
    f = 0 ↔ finrank K (LinearMap.range f) = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

/-- Equivalence between `∀ i ≠ d, e.op i = 0` and off-middle cutout dimension vanishing
`∀ i ≠ d, finrank K (LinearMap.range (e.op i)) = 0`. -/
theorem isConcentratedAt_iff_finrank_range_eq_zero {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (d : Fin (n + 1)) :
    e.IsConcentratedAt d ↔
      ∀ i : Fin (n + 1), i ≠ d → finrank K (LinearMap.range (e.op i)) = 0 :=
  ⟨fun h i hi ↦ (end_eq_zero_iff_finrank_range_eq_zero (e.op i)).mp (h i hi),
    fun h i hi ↦ (end_eq_zero_iff_finrank_range_eq_zero (e.op i)).mpr (h i hi)⟩

/-- Over a characteristic-zero field `K`, when `e.IsQuasiIdempotent a` with `a ≠ 0`,
`finrank K (LinearMap.range (e.op i)) = 0` is equivalent to `trace(e.op i) = 0`. -/
theorem finrank_range_eq_zero_iff_trace_eq_zero [CharZero K]
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K}
    (he : e.IsQuasiIdempotent a) (ha : a ≠ 0) (i : Fin (n + 1)) :
    finrank K (LinearMap.range (e.op i)) = 0 ↔
      LinearMap.trace K (C.space i) (e.op i) = 0 := by
  rw [TauCeti.LinearMap.trace_eq_mul_finrank_range (he i), mul_eq_zero, or_iff_right ha,
    Nat.cast_eq_zero]

/-- Over a characteristic-zero field `K`, when `e.IsQuasiIdempotent a` with `a ≠ 0`, concentration
outside degree `d` is equivalent to `∀ i ≠ d, LinearMap.trace K (C.space i) (e.op i) = 0`. -/
theorem isConcentratedAt_iff_trace_eq_zero [CharZero K]
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K}
    (he : e.IsQuasiIdempotent a) (ha : a ≠ 0) (d : Fin (n + 1)) :
    e.IsConcentratedAt d ↔
      ∀ i : Fin (n + 1), i ≠ d → LinearMap.trace K (C.space i) (e.op i) = 0 := by
  rw [isConcentratedAt_iff_finrank_range_eq_zero]
  exact ⟨fun h i hi ↦ (finrank_range_eq_zero_iff_trace_eq_zero he ha i).mp (h i hi),
    fun h i hi ↦ (finrank_range_eq_zero_iff_trace_eq_zero he ha i).mpr (h i hi)⟩

private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (d : ℕ) :
    (-1 : R) ^ d * (-1 : R) ^ d = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- When `e` vanishes outside degree `d`, all non-middle terms `i ≠ d` drop out of
`lefschetzTrace C e j`. -/
theorem lefschetzTrace_of_concentrated {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {d : Fin (n + 1)} (hconc : e.IsConcentratedAt d) (j : ℕ) :
    lefschetzTrace C e j =
      (-1 : K) ^ (d : ℕ) * LinearMap.trace K (C.space d) (e.op d * (C.frob d) ^ j) := by
  unfold lefschetzTrace
  refine Finset.sum_eq_single d (fun i _ hid ↦ ?_) (fun hd ↦ False.elim (hd (Finset.mem_univ d)))
  rw [hconc i hid, zero_mul, map_zero, mul_zero]

/-- **Matsushima–Shin Middle-Degree Quasi-Idempotent Cutout Formula**. -/
theorem lefschetzTrace_quasiIdempotent_of_concentrated {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)} (he : e.IsQuasiIdempotent a)
    (hconc : e.IsConcentratedAt d) (j : ℕ) :
    lefschetzTrace C e j = (-1 : K) ^ (d : ℕ) * a *
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) := by
  rw [lefschetzTrace_of_concentrated hconc j,
    trace_op_mul_frob_pow_eq_mul_trace_restrict_range he d j, mul_assoc]

/-- Dimension-vanishing formulation of `lefschetzTrace_quasiIdempotent_of_concentrated`. -/
theorem lefschetzTrace_quasiIdempotent_of_finrank_range_eq_zero
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)}
    (he : e.IsQuasiIdempotent a)
    (hdim : ∀ i : Fin (n + 1), i ≠ d → finrank K (LinearMap.range (e.op i)) = 0) (j : ℕ) :
    lefschetzTrace C e j = (-1 : K) ^ (d : ℕ) * a *
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) :=
  lefschetzTrace_quasiIdempotent_of_concentrated he
    ((isConcentratedAt_iff_finrank_range_eq_zero e d).mpr hdim) j

/-- **Matsushima–Shin Sign Elimination**: multiplying by `(-1)^d` cancels the parity sign. -/
theorem neg_one_pow_mul_lefschetzTrace_of_concentrated {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)} (he : e.IsQuasiIdempotent a)
    (hconc : e.IsConcentratedAt d) (j : ℕ) :
    (-1 : K) ^ (d : ℕ) * lefschetzTrace C e j = a *
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) := by
  rw [lefschetzTrace_quasiIdempotent_of_concentrated he hconc j, ← mul_assoc, ← mul_assoc,
    neg_one_pow_mul_self, one_mul]

/-- Sign-eliminated middle-degree cutout under `∀ i ≠ d, finrank K (LinearMap.range (e.op i)) = 0`.
-/
theorem neg_one_pow_mul_lefschetzTrace_of_finrank_range_eq_zero
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)}
    (he : e.IsQuasiIdempotent a)
    (hdim : ∀ i : Fin (n + 1), i ≠ d → finrank K (LinearMap.range (e.op i)) = 0) (j : ℕ) :
    (-1 : K) ^ (d : ℕ) * lefschetzTrace C e j = a *
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) :=
  neg_one_pow_mul_lefschetzTrace_of_concentrated he
    ((isConcentratedAt_iff_finrank_range_eq_zero e d).mpr hdim) j

/-- Characteristic-zero trace-vanishing formulation of sign-eliminated middle-degree cutout. -/
theorem neg_one_pow_mul_lefschetzTrace_of_trace_eq_zero [CharZero K]
    {C : GradedHeckeCohomology.{u, v} K n} {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)}
    (he : e.IsQuasiIdempotent a) (ha : a ≠ 0)
    (htr : ∀ i : Fin (n + 1), i ≠ d → LinearMap.trace K (C.space i) (e.op i) = 0) (j : ℕ) :
    (-1 : K) ^ (d : ℕ) * lefschetzTrace C e j = a *
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) :=
  neg_one_pow_mul_lefschetzTrace_of_concentrated he
    ((isConcentratedAt_iff_trace_eq_zero he ha d).mpr htr) j

/-- True-idempotent (`a = 1`) middle-degree sign-eliminated trace formula. -/
theorem neg_one_pow_mul_lefschetzTrace_of_isIdempotent {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {d : Fin (n + 1)} (he : e.IsIdempotent)
    (hconc : e.IsConcentratedAt d) (j : ℕ) :
    (-1 : K) ^ (d : ℕ) * lefschetzTrace C e j =
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) := by
  simpa only [one_mul] using
    neg_one_pow_mul_lefschetzTrace_of_concentrated he.isQuasiIdempotent_one hconc j

/-- Exact isolation of the middle-degree cutout Frobenius trace when `a ≠ 0` by dividing by `a`. -/
theorem inv_mul_neg_one_pow_mul_lefschetzTrace {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)} (he : e.IsQuasiIdempotent a) (ha : a ≠ 0)
    (hconc : e.IsConcentratedAt d) (j : ℕ) :
    a⁻¹ * ((-1 : K) ^ (d : ℕ) * lefschetzTrace C e j) =
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) := by
  rw [neg_one_pow_mul_lefschetzTrace_of_concentrated he hconc j, ← mul_assoc,
    inv_mul_cancel₀ ha, one_mul]

/-- In even middle degree `Even (d : ℕ)`, `lefschetzTrace C e j` needs no sign flip. -/
theorem lefschetzTrace_of_concentrated_even {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)} (he : e.IsQuasiIdempotent a)
    (hconc : e.IsConcentratedAt d) (hd : Even (d : ℕ)) (j : ℕ) :
    lefschetzTrace C e j = a *
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) := by
  rw [lefschetzTrace_quasiIdempotent_of_concentrated he hconc j, hd.neg_one_pow, one_mul]

/-- In odd middle degree `Odd (d : ℕ)`, `-lefschetzTrace C e j` equals the scaled cutout trace. -/
theorem neg_lefschetzTrace_of_concentrated_odd {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)} (he : e.IsQuasiIdempotent a)
    (hconc : e.IsConcentratedAt d) (hd : Odd (d : ℕ)) (j : ℕ) :
    -lefschetzTrace C e j = a *
      LinearMap.trace K (LinearMap.range (e.op d))
        (((C.frob d).restrict (frob_mem_range e d)) ^ j) := by
  have h := neg_one_pow_mul_lefschetzTrace_of_concentrated he hconc j
  rwa [hd.neg_one_pow, neg_one_mul] at h

/-- At `j = 0`, `(-1)^d * lefschetzTrace C e 0 = a * finrank K (LinearMap.range (e.op d))`. -/
theorem neg_one_pow_mul_lefschetzTrace_zero_of_concentrated {C : GradedHeckeCohomology.{u, v} K n}
    {e : HeckeCorrespondence C} {a : K} {d : Fin (n + 1)} (he : e.IsQuasiIdempotent a)
    (hconc : e.IsConcentratedAt d) :
    (-1 : K) ^ (d : ℕ) * lefschetzTrace C e 0 =
      a * (finrank K (LinearMap.range (e.op d)) : K) := by
  rw [neg_one_pow_mul_lefschetzTrace_of_concentrated he hconc 0, pow_zero, LinearMap.trace_one]

end MiddleDegreeConcentration

/-! ### 5. Concrete Ground Producers and Sharpness Counterexamples -/

section ConcreteRealizations

private lemma smul_one_pow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (c : K) (j : ℕ) : (c • (1 : Module.End K M)) ^ j = (c ^ j) • (1 : Module.End K M) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, one_smul]
  | succ j ih =>
    rw [pow_succ, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul,
      ← pow_succ]

private lemma trace_smul_one_pow_self {K : Type*} [Field K] (c : K) (j : ℕ) :
    LinearMap.trace K K ((c • (1 : Module.End K K)) ^ j) = c ^ j := by
  rw [smul_one_pow, map_smul, LinearMap.trace_one, finrank_self, Nat.cast_one, smul_eq_mul,
    mul_one]

/-- Diagonal `2 × 2` linear operator `(x, y) ↦ (α • x, β • y)` on `K × K`. -/
def diagTwo {K : Type u} [Field K] (α β : K) : Module.End K (K × K) :=
  LinearMap.prodMap (α • (1 : Module.End K K)) (β • (1 : Module.End K K))

/-- Trace of the `j`-th power of `diagTwo α β` on `K × K` equals `α ^ j + β ^ j`. -/
theorem trace_diagTwo_pow {K : Type u} [Field K] (α β : K) (j : ℕ) :
    LinearMap.trace K (K × K) ((diagTwo α β) ^ j) = α ^ j + β ^ j := by
  unfold diagTwo
  rw [prodMap_pow_end, LinearMap.trace_prodMap', trace_smul_one_pow_self, trace_smul_one_pow_self]

/-! #### Producer 1: Smooth Projective Curve Cohomology `(ℚ, ℚ × ℚ, ℚ)` in Degrees `0, 1, 2` -/

/-- Graded vector spaces `(ℚ, ℚ × ℚ, ℚ)` in degrees `0, 1, 2` modeling curve cohomology. -/
abbrev curveSpace : Fin 3 → Type
  | ⟨0, _⟩ | ⟨_ + 2, _⟩ => ℚ
  | ⟨1, _⟩ => ℚ × ℚ

/-- Additive group structure on each graded piece of `curveSpace`. -/
scoped instance curveAddCommGroup : ∀ i : Fin 3, AddCommGroup (curveSpace i)
  | ⟨0, _⟩ | ⟨_ + 2, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- `ℚ`-module structure on each graded piece of `curveSpace`. -/
scoped instance curveModule : ∀ i : Fin 3, Module ℚ (curveSpace i)
  | ⟨0, _⟩ | ⟨_ + 2, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- Finite-dimensionality of each graded piece of `curveSpace` over `ℚ`. -/
scoped instance curveFiniteDimensional : ∀ i : Fin 3, FiniteDimensional ℚ (curveSpace i)
  | ⟨0, _⟩ | ⟨_ + 2, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- Concrete degree-`2` curve Frobenius cohomology `(ℚ, ℚ × ℚ, ℚ)` with `(1, diag(α, β), q • 1)`. -/
def curveCohomology (α β q : ℚ) : GradedHeckeCohomology ℚ 2 where
  space := curveSpace
  frob | ⟨0, _⟩ => 1 | ⟨1, _⟩ => diagTwo α β | ⟨_ + 2, _⟩ => q • 1

/-- Full Grothendieck–Lefschetz Frobenius trace on `curveCohomology α β q`:
`lefschetzTrace (curveCohomology α β q) 1 j = 1 - (α ^ j + β ^ j) + q ^ j`. -/
theorem curveCohomology_lefschetzTrace_id (α β q : ℚ) (j : ℕ) :
    lefschetzTrace (curveCohomology α β q) 1 j = 1 - (α ^ j + β ^ j) + q ^ j := by
  rw [lefschetzTrace_one_op, Fin.sum_univ_three]
  have h0 : LinearMap.trace ℚ ((curveCohomology α β q).space 0)
      (((curveCohomology α β q).frob 0) ^ j) = 1 := by
    change LinearMap.trace ℚ ℚ ((1 : Module.End ℚ ℚ) ^ j) = 1
    rw [one_pow, LinearMap.trace_one, finrank_self, Nat.cast_one]
  rw [h0, show LinearMap.trace ℚ ((curveCohomology α β q).space 1)
      (((curveCohomology α β q).frob 1) ^ j) = α ^ j + β ^ j from trace_diagTwo_pow α β j,
    show LinearMap.trace ℚ ((curveCohomology α β q).space 2)
      (((curveCohomology α β q).frob 2) ^ j) = q ^ j from trace_smul_one_pow_self q j]
  norm_num
  ring

/-- The Euler–Poincaré characteristic of `curveCohomology α β q` vanishes (`1 - 2 + 1 = 0`). -/
theorem curveCohomology_eulerCharacteristic (α β q : ℚ) :
    eulerCharacteristic (curveCohomology α β q) = 0 := by
  rw [← lefschetzTrace_id_zero, HeckeCorrespondence.id_eq_one, curveCohomology_lefschetzTrace_id]
  norm_num

/-- Cuspidal Hecke projector `e = (0, 1, 0)` on `curveCohomology α β q` isolating `H^1`. -/
def curveCuspidalProjector (α β q : ℚ) : HeckeCorrespondence (curveCohomology α β q) where
  op | ⟨0, _⟩ | ⟨_ + 2, _⟩ => 0 | ⟨1, _⟩ => 1
  comm | ⟨0, _⟩ | ⟨_ + 2, _⟩ => Commute.zero_left _ | ⟨1, _⟩ => Commute.one_left _

/-- `curveCuspidalProjector α β q` is an idempotent Hecke correspondence. -/
theorem curveCuspidalProjector_isIdempotent (α β q : ℚ) :
    (curveCuspidalProjector α β q).IsIdempotent
  | ⟨0, _⟩ | ⟨_ + 2, _⟩ => IsIdempotentElem.zero
  | ⟨1, _⟩ => IsIdempotentElem.one

/-- `curveCuspidalProjector α β q` is concentrated in middle degree `1 : Fin 3`. -/
theorem curveCuspidalProjector_concentrated (α β q : ℚ) :
    (curveCuspidalProjector α β q).IsConcentratedAt 1 := by
  intro i hne
  match i with
  | ⟨0, _⟩ | ⟨_ + 2, _⟩ => rfl
  | ⟨1, _⟩ => exact False.elim (hne rfl)

/-- Alternating trace of `curveCuspidalProjector α β q` isolates `-(α ^ j + β ^ j)` in `d = 1`. -/
theorem curveCohomology_lefschetzTrace_cuspidal (α β q : ℚ) (j : ℕ) :
    lefschetzTrace (curveCohomology α β q) (curveCuspidalProjector α β q) j =
      -(α ^ j + β ^ j) := by
  rw [lefschetzTrace_of_concentrated (curveCuspidalProjector_concentrated α β q) j]
  have h1 : LinearMap.trace ℚ ((curveCohomology α β q).space 1)
      ((curveCuspidalProjector α β q).op 1 * ((curveCohomology α β q).frob 1) ^ j) =
      α ^ j + β ^ j := by
    change LinearMap.trace ℚ (ℚ × ℚ) (1 * (diagTwo α β) ^ j) = α ^ j + β ^ j
    rw [one_mul]
    exact trace_diagTwo_pow α β j
  rw [h1]
  norm_num

/-- Sign elimination on `curveCohomology α β q` recovers the cutout trace `α ^ j + β ^ j`. -/
theorem curveCohomology_cutout_trace_eq (α β q : ℚ) (j : ℕ) :
    LinearMap.trace ℚ (LinearMap.range ((curveCuspidalProjector α β q).op 1))
      ((((curveCohomology α β q).frob 1).restrict
        (frob_mem_range (curveCuspidalProjector α β q) 1)) ^ j) =
      α ^ j + β ^ j := by
  rw [← neg_one_pow_mul_lefschetzTrace_of_isIdempotent
    (curveCuspidalProjector_isIdempotent α β q) (curveCuspidalProjector_concentrated α β q) j,
    curveCohomology_lefschetzTrace_cuspidal]
  norm_num

/-! #### Producer 2: Unitary Shimura Surface Cohomology in Degrees `0..4` (`d = 2`) -/

/-- Graded vector spaces `(ℚ, 0, (ℚ × ℚ) × (ℚ × ℚ), 0, ℚ)` in degrees `0..4`. -/
abbrev shimuraSurfaceSpace : Fin 5 → Type
  | ⟨0, _⟩ | ⟨_ + 4, _⟩ => ℚ
  | ⟨1, _⟩ | ⟨3, _⟩ => Fin 0 → ℚ
  | ⟨2, _⟩ => (ℚ × ℚ) × (ℚ × ℚ)

/-- Additive group structure on each graded piece of `shimuraSurfaceSpace`. -/
scoped instance shimuraSurfaceAddCommGroup : ∀ i : Fin 5, AddCommGroup (shimuraSurfaceSpace i)
  | ⟨0, _⟩ | ⟨_ + 4, _⟩ => inferInstance
  | ⟨1, _⟩ | ⟨3, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance

/-- `ℚ`-module structure on each graded piece of `shimuraSurfaceSpace`. -/
scoped instance shimuraSurfaceModule : ∀ i : Fin 5, Module ℚ (shimuraSurfaceSpace i)
  | ⟨0, _⟩ | ⟨_ + 4, _⟩ => inferInstance
  | ⟨1, _⟩ | ⟨3, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance

/-- Finite-dimensionality of each graded piece of `shimuraSurfaceSpace` over `ℚ`. -/
scoped instance shimuraSurfaceFiniteDimensional :
    ∀ i : Fin 5, FiniteDimensional ℚ (shimuraSurfaceSpace i)
  | ⟨0, _⟩ | ⟨_ + 4, _⟩ => inferInstance
  | ⟨1, _⟩ | ⟨3, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance

/-- Concrete degree-`4` unitary Shimura surface cohomology over `ℚ` with Frobenius eigenvalues
`(γ₁, γ₂, δ₁, δ₂)` on `4`-dimensional `H^2`, `1` on `H^0`, and `q ^ 2` on `H^4`. -/
def shimuraSurfaceCohomology (γ₁ γ₂ δ₁ δ₂ q : ℚ) : GradedHeckeCohomology ℚ 4 where
  space := shimuraSurfaceSpace
  frob
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ | ⟨3, _⟩ => 0
    | ⟨2, _⟩ => LinearMap.prodMap (diagTwo γ₁ γ₂) (diagTwo δ₁ δ₂)
    | ⟨_ + 4, _⟩ => (q ^ 2) • 1

/-- Middle cohomology `H^2` of `shimuraSurfaceCohomology` has dimension `4` over `ℚ`. -/
theorem shimuraSurfaceCohomology_finrank_middle (γ₁ γ₂ δ₁ δ₂ q : ℚ) :
    finrank ℚ ((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).space 2) = 4 := by
  change finrank ℚ ((ℚ × ℚ) × (ℚ × ℚ)) = 4
  rw [Module.finrank_prod, Module.finrank_prod, finrank_self]

/-- Nontrivial rank-`2` Hecke projector on `shimuraSurfaceCohomology` projecting onto the first
`2`-dimensional summand inside `4`-dimensional `H^2` and vanishing outside degree `2`. -/
def shimuraSurfaceProjector (γ₁ γ₂ δ₁ δ₂ q : ℚ) :
    HeckeCorrespondence (shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q) where
  op
    | ⟨0, _⟩ | ⟨_ + 4, _⟩ => 0
    | ⟨1, _⟩ | ⟨3, _⟩ => 0
    | ⟨2, _⟩ => LinearMap.prodMap (1 : Module.End ℚ (ℚ × ℚ)) (0 : Module.End ℚ (ℚ × ℚ))
  comm
    | ⟨0, _⟩ | ⟨_ + 4, _⟩ => Commute.zero_left _
    | ⟨1, _⟩ | ⟨3, _⟩ => Commute.zero_left _
    | ⟨2, _⟩ => by
      have hc : Commute
          (LinearMap.prodMap (1 : Module.End ℚ (ℚ × ℚ)) (0 : Module.End ℚ (ℚ × ℚ)))
          (LinearMap.prodMap (diagTwo γ₁ γ₂) (diagTwo δ₁ δ₂)) := by
        rw [Commute, SemiconjBy, prodMap_mul_end, prodMap_mul_end, one_mul, mul_one, zero_mul,
          mul_zero]
      exact hc

/-- `shimuraSurfaceProjector` is an idempotent Hecke correspondence. -/
theorem shimuraSurfaceProjector_isIdempotent (γ₁ γ₂ δ₁ δ₂ q : ℚ) :
    (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).IsIdempotent
  | ⟨0, _⟩ | ⟨_ + 4, _⟩ => IsIdempotentElem.zero
  | ⟨1, _⟩ | ⟨3, _⟩ => IsIdempotentElem.zero
  | ⟨2, _⟩ => by
    have hi : IsIdempotentElem
        (LinearMap.prodMap (1 : Module.End ℚ (ℚ × ℚ)) (0 : Module.End ℚ (ℚ × ℚ))) := by
      rw [IsIdempotentElem, prodMap_mul_end, one_mul, zero_mul]
    exact hi

/-- `shimuraSurfaceProjector` is concentrated in middle degree `2 : Fin 5`. -/
theorem shimuraSurfaceProjector_concentrated (γ₁ γ₂ δ₁ δ₂ q : ℚ) :
    (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).IsConcentratedAt 2 := by
  intro i hne
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨_ + 4, _⟩ => rfl
  | ⟨2, _⟩ => exact False.elim (hne rfl)

/-- `(shimuraSurfaceProjector ...).op 2` is neither `0` nor `1` on `H^2` and has rank `2`. -/
theorem shimuraSurfaceProjector_rank_two_and_nontrivial (γ₁ γ₂ δ₁ δ₂ q : ℚ) :
    finrank ℚ (LinearMap.range ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2)) = 2 ∧
      (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2 ≠ 0 ∧
      (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2 ≠ 1 := by
  have hidem := shimuraSurfaceProjector_isIdempotent γ₁ γ₂ δ₁ δ₂ q 2
  have hsq : (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2 *
      (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2 =
      (1 : ℚ) • (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2 := by
    rw [one_smul]
    exact hidem.eq
  have htr_dim := TauCeti.LinearMap.trace_eq_mul_finrank_range hsq
  rw [one_mul] at htr_dim
  have htr_val : LinearMap.trace ℚ ((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).space 2)
      ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2) = 2 := by
    have ht : LinearMap.trace ℚ ((ℚ × ℚ) × (ℚ × ℚ))
        (LinearMap.prodMap (1 : Module.End ℚ (ℚ × ℚ)) (0 : Module.End ℚ (ℚ × ℚ))) = 2 := by
      rw [LinearMap.trace_prodMap', LinearMap.trace_one, map_zero, add_zero, Module.finrank_prod,
        finrank_self]
      norm_num
    exact ht
  have hrank : finrank ℚ (LinearMap.range ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2)) = 2 := by
    apply Nat.cast_injective (R := ℚ)
    rw [← htr_dim, htr_val]
    norm_num
  refine ⟨hrank, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have htr0 : LinearMap.trace ℚ ((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).space 2)
        ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2) = 0 := by rw [h0, map_zero]
    rw [htr_val] at htr0
    exact two_ne_zero htr0
  · have htr4 : LinearMap.trace ℚ ((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).space 2)
        ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2) = 4 := by
      rw [h1, LinearMap.trace_one, shimuraSurfaceCohomology_finrank_middle]
      norm_num
    rw [htr_val] at htr4
    norm_num at htr4

/-- On the unitary Shimura surface model, `(-1)^2 * lefschetzTrace C e j` equals the cutout
Frobenius trace on `H^2[e]` and evaluates explicitly to `γ₁ ^ j + γ₂ ^ j`. -/
theorem shimuraSurface_middle_cutout_trace (γ₁ γ₂ δ₁ δ₂ q : ℚ) (j : ℕ) :
    (-1 : ℚ) ^ ((2 : Fin 5) : ℕ) *
        lefschetzTrace (shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q)
          (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q) j =
      LinearMap.trace ℚ
        (LinearMap.range ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2))
        ((((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).frob 2).restrict
          (frob_mem_range (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q) 2)) ^ j) ∧
    LinearMap.trace ℚ
        (LinearMap.range ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2))
        ((((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).frob 2).restrict
          (frob_mem_range (shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q) 2)) ^ j) =
      γ₁ ^ j + γ₂ ^ j := by
  have hcut := neg_one_pow_mul_lefschetzTrace_of_isIdempotent
    (shimuraSurfaceProjector_isIdempotent γ₁ γ₂ δ₁ δ₂ q)
    (shimuraSurfaceProjector_concentrated γ₁ γ₂ δ₁ δ₂ q) j
  refine ⟨hcut, ?_⟩
  rw [← hcut,
    lefschetzTrace_of_concentrated (shimuraSurfaceProjector_concentrated γ₁ γ₂ δ₁ δ₂ q) j]
  have h2 : LinearMap.trace ℚ ((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).space 2)
      ((shimuraSurfaceProjector γ₁ γ₂ δ₁ δ₂ q).op 2 *
        ((shimuraSurfaceCohomology γ₁ γ₂ δ₁ δ₂ q).frob 2) ^ j) = γ₁ ^ j + γ₂ ^ j := by
    have hp : LinearMap.trace ℚ ((ℚ × ℚ) × (ℚ × ℚ))
        (LinearMap.prodMap (1 : Module.End ℚ (ℚ × ℚ)) (0 : Module.End ℚ (ℚ × ℚ)) *
          (LinearMap.prodMap (diagTwo γ₁ γ₂) (diagTwo δ₁ δ₂)) ^ j) = γ₁ ^ j + γ₂ ^ j := by
      rw [prodMap_pow_end, prodMap_mul_end, one_mul, zero_mul, LinearMap.trace_prodMap', map_zero,
        add_zero]
      exact trace_diagTwo_pow γ₁ γ₂ j
    exact hp
  rw [h2]
  norm_num

/-! #### Producer 3 & Sharpness Witnesses: Eisenstein Cancellation and Nilpotent Shear -/

/-- Non-cuspidal Eisenstein-like graded cohomology `(K, K)` in degrees `0` and `1` with scalar `μ`.
-/
def eisensteinCohomology (K : Type u) [Field K] (μ : K) : GradedHeckeCohomology.{u, u} K 1 where
  space := fun _ ↦ K
  frob := fun _ ↦ μ • (1 : Module.End K K)

/-- Identity Hecke correspondence `e = 1` on `eisensteinCohomology K μ`. -/
abbrev eisensteinId {K : Type u} [Field K] (μ : K) :
    HeckeCorrespondence (eisensteinCohomology K μ) := 1

/-- On `eisensteinCohomology K μ` with `e = 1`, `lefschetzTrace` vanishes (`μ ^ j - μ ^ j = 0`). -/
theorem eisensteinCohomology_lefschetzTrace_eq_zero {K : Type u} [Field K] (μ : K) (j : ℕ) :
    lefschetzTrace (eisensteinCohomology K μ) (eisensteinId μ) j = 0 := by
  rw [lefschetzTrace_one_op, Fin.sum_univ_two]
  have htr : ∀ i : Fin 2, LinearMap.trace K ((eisensteinCohomology K μ).space i)
      (((eisensteinCohomology K μ).frob i) ^ j) = μ ^ j := fun _ ↦ trace_smul_one_pow_self μ j
  rw [htr 0, htr 1, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  ring

/-- Despite `lefschetzTrace = 0`, `H^1[1]` has dimension `1` and cutout trace `μ ^ j`. -/
theorem eisensteinCohomology_degree_one_cutout {K : Type u} [Field K] (μ : K) (j : ℕ) :
    finrank K (LinearMap.range ((eisensteinId μ).op 1)) = 1 ∧
      LinearMap.trace K (LinearMap.range ((eisensteinId μ).op 1))
        ((((eisensteinCohomology K μ).frob 1).restrict
          (frob_mem_range (eisensteinId μ) 1)) ^ j) = μ ^ j := by
  have hidem : (eisensteinId μ).IsIdempotent := fun _ ↦ IsIdempotentElem.one
  have hcut := trace_op_mul_frob_pow_eq_trace_restrict_range_of_isIdempotent hidem 1 j
  have hamb : LinearMap.trace K ((eisensteinCohomology K μ).space 1)
      ((eisensteinId μ).op 1 * ((eisensteinCohomology K μ).frob 1) ^ j) = μ ^ j := by
    rw [HeckeCorrespondence.one_op, one_mul]
    exact trace_smul_one_pow_self μ j
  have hdim : finrank K (LinearMap.range ((eisensteinId μ).op 1)) = 1 := by
    change finrank K (LinearMap.range (1 : Module.End K K)) = 1
    rw [LinearMap.range_eq_top.mpr Function.surjective_id, finrank_top, finrank_self]
  exact ⟨hdim, hcut.symm.trans hamb⟩

/-- **Sharpness of Off-Middle-Degree Vanishing**: for `μ ≠ 0`, `(-1)^1 * lefschetzTrace ≠ μ ^ j`. -/
theorem eisensteinCohomology_cutout_ne_lefschetzTrace {K : Type u} [Field K] {μ : K}
    (hμ : μ ≠ 0) (j : ℕ) :
    (-1 : K) ^ ((1 : Fin 2) : ℕ) * lefschetzTrace (eisensteinCohomology K μ) (eisensteinId μ) j ≠
      LinearMap.trace K (LinearMap.range ((eisensteinId μ).op 1))
        ((((eisensteinCohomology K μ).frob 1).restrict
          (frob_mem_range (eisensteinId μ) 1)) ^ j) := by
  rw [eisensteinCohomology_lefschetzTrace_eq_zero, mul_zero,
    (eisensteinCohomology_degree_one_cutout μ j).2]
  exact (pow_ne_zero j hμ).symm

/-- **Spectral Indistinguishability Without Concentration**: for `μ₁ ≠ μ₂`, `eisensteinCohomology`
at `μ₁, μ₂` have equal `lefschetzTrace = 0` for all `j` yet distinct degree-`1` cutout traces. -/
theorem eisensteinCohomology_spectral_indistinguishability {K : Type u} [Field K] {μ₁ μ₂ : K}
    (hμ : μ₁ ≠ μ₂) :
    (∀ j : ℕ, lefschetzTrace (eisensteinCohomology K μ₁) (eisensteinId μ₁) j =
        lefschetzTrace (eisensteinCohomology K μ₂) (eisensteinId μ₂) j) ∧
      LinearMap.trace K (LinearMap.range ((eisensteinId μ₁).op 1))
        ((((eisensteinCohomology K μ₁).frob 1).restrict (frob_mem_range (eisensteinId μ₁) 1)) ^ 1) ≠
      LinearMap.trace K (LinearMap.range ((eisensteinId μ₂).op 1))
        ((((eisensteinCohomology K μ₂).frob 1).restrict
          (frob_mem_range (eisensteinId μ₂) 1)) ^ 1) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [eisensteinCohomology_lefschetzTrace_eq_zero, eisensteinCohomology_lefschetzTrace_eq_zero]
  · rw [(eisensteinCohomology_degree_one_cutout μ₁ 1).2,
      (eisensteinCohomology_degree_one_cutout μ₂ 1).2, pow_one, pow_one]
    exact hμ

/-- Single-degree graded cohomology `K × K` at degree `0` with scalar Frobenius `μ • 1`. -/
def nilpotentShearCohomology (K : Type u) [Field K] (μ : K) :
    GradedHeckeCohomology.{u, u} K 0 where
  space := fun _ ↦ K × K
  frob := fun _ ↦ μ • (1 : Module.End K (K × K))

/-- Nilpotent shear Hecke correspondence `e(x, y) = (y, 0)` on `nilpotentShearCohomology K μ`. -/
def nilpotentShearCorrespondence {K : Type u} [Field K] (μ : K) :
    HeckeCorrespondence (nilpotentShearCohomology K μ) where
  op := fun _ ↦ (LinearMap.inl K K K).comp (LinearMap.snd K K K)
  comm := fun _ ↦ by
    change (LinearMap.inl K K K).comp (LinearMap.snd K K K) * (μ • 1) =
      (μ • 1) * (LinearMap.inl K K K).comp (LinearMap.snd K K K)
    rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul]

/-- **Sharpness of `a ≠ 0`**: `nilpotentShearCorrespondence μ` has `a = 0`, rank-`1` cutout trace
`μ ^ j`, and `lefschetzTrace = 0` for all `j : ℕ`. -/
theorem nilpotentShear_sharpness {K : Type u} [Field K] (μ : K) (j : ℕ) :
    (nilpotentShearCorrespondence μ).IsQuasiIdempotent 0 ∧
      (nilpotentShearCorrespondence μ).IsConcentratedAt 0 ∧
      finrank K (LinearMap.range ((nilpotentShearCorrespondence μ).op 0)) = 1 ∧
      lefschetzTrace (nilpotentShearCohomology K μ) (nilpotentShearCorrespondence μ) j = 0 ∧
      LinearMap.trace K (LinearMap.range ((nilpotentShearCorrespondence μ).op 0))
        ((((nilpotentShearCohomology K μ).frob 0).restrict
          (frob_mem_range (nilpotentShearCorrespondence μ) 0)) ^ j) = μ ^ j := by
  have hquasi : (nilpotentShearCorrespondence μ).IsQuasiIdempotent 0 := fun _ ↦ by
    rw [zero_smul]
    exact LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
  have hconc : (nilpotentShearCorrespondence μ).IsConcentratedAt 0 :=
    fun i hi ↦ False.elim (hi (Fin.ext (Nat.lt_one_iff.mp i.isLt)))
  have hlef :
      lefschetzTrace (nilpotentShearCohomology K μ) (nilpotentShearCorrespondence μ) j = 0 := by
    rw [lefschetzTrace_quasiIdempotent_of_concentrated hquasi hconc j, mul_zero, zero_mul]
  have hdim : finrank K (LinearMap.range ((nilpotentShearCorrespondence μ).op 0)) = 1 := by
    have hd :
        finrank K (LinearMap.range ((LinearMap.inl K K K).comp (LinearMap.snd K K K))) = 1 := by
      have hrange_eq : LinearMap.range ((LinearMap.inl K K K).comp (LinearMap.snd K K K)) =
          LinearMap.range (LinearMap.inl K K K) := by
        ext z
        simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearMap.snd_apply]
        exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.2, hw⟩, fun ⟨x, hx⟩ ↦ ⟨(0, x), hx⟩⟩
      rw [hrange_eq, ← LinearEquiv.finrank_eq
        (LinearEquiv.ofInjective (LinearMap.inl K K K) LinearMap.inl_injective), finrank_self]
    exact hd
  have hres_eq : ((nilpotentShearCohomology K μ).frob 0).restrict
      (frob_mem_range (nilpotentShearCorrespondence μ) 0) =
      μ • (1 : Module.End K (LinearMap.range ((nilpotentShearCorrespondence μ).op 0))) :=
    LinearMap.ext fun _ ↦ rfl
  have hcut_tr : LinearMap.trace K (LinearMap.range ((nilpotentShearCorrespondence μ).op 0))
      ((((nilpotentShearCohomology K μ).frob 0).restrict
        (frob_mem_range (nilpotentShearCorrespondence μ) 0)) ^ j) = μ ^ j := by
    rw [hres_eq, smul_one_pow, map_smul, LinearMap.trace_one, hdim, Nat.cast_one, smul_eq_mul,
      mul_one]
  exact ⟨hquasi, hconc, hdim, hlef, hcut_tr⟩

end ConcreteRealizations

end LefschetzHeckeCutout
