module

public import PaperLib.Algebra.Vertex.HolomorphicC24.Defs
public import PaperLib.RepresentationTheory.QuantumVertex.VertexOperatorAlgebras
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.Defs

import all PaperLib.Algebra.Vertex.HolomorphicC24.Defs
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Vertex.Commutative

/-!
# Zhu's $C_2$-Algebra, Poisson Structure, Lisse VOAs, and $C_2$-Filtration

Develops Zhu's $C_2$-algebra theory for grading-restricted vertex operator algebras
`VertexOperatorAlgebra K V` over fields of characteristic zero, proved unconditionally under
standard Lean axioms:

1. **Grading-lift and weight-induction infrastructure**: `weightDecomp`, `weightDecomp_of_mem`,
   `weightLift`, `weightLift_def`, `weightLift_of_mem`, `weight_induction`, and
   `weight_induction₂`.
2. **Zhu's $C_2$-algebra $R_V = V / C_2(V)$ and Poisson structure**: stability of $C_2(V)$ under
   modes $n \le -2$, $T$, $L_0$, $(-1)$-mode associativity and commutativity modulo $C_2(V)$,
   $0$-mode skew-symmetry and Leibniz law modulo $C_2(V)$, the commutative $K$-algebra
   `C2Algebra A` with quotient map `c2Mk`, Poisson bracket `c2Bracket`, $L_0$-derivation `c2L0`,
   associated variety `associatedVariety`, and reduced $C_2$-algebra `reducedC2Algebra`.
3. **Lisse ($C_2$-cofinite) and quasi-lisse VOAs and $C_2$-filtration**: `IsLisse`,
   `IsQuasiLisse`, Artinian and Krull-dimension-zero theorems, nilpotency of nonzero-weight
   classes and $[\omega]$, singleton `associatedVariety` and field `reducedC2Algebra` for lisse
   CFT-type VOAs, and Zhu's $C_2$-filtration `c2Filtration` with Hausdorffness for CFT-type VOAs.
4. **Non-degenerate witnesses and conformal-class non-vanishing**: `zeroDerivationVOA` (with
   CFT-type, lisse, and vanishing-filtration proofs), `IsCFTType.conformalVec_not_mem_c2Submodule`
   and `IsCFTType.c2L0_ne_zero` (`A.centralCharge ≠ 0`), and `ratHeisenbergVOA_one_c2L0_ne_zero`.
-/

public section

noncomputable section

open Finset VertexOperator PaperLib.VertexOperatorAlgebra.HolomorphicC24
open scoped DirectSum TensorProduct VertexOperator

namespace VertexOperatorAlgebra

open PaperLib.Algebra.Vertex

section InternalHelpers

private lemma finsum_eq_sum_range_of_vanish {M : Type*} [AddCommGroup M] (f : ℕ → M) {K : ℕ}
    (hf : ∀ i : ℕ, K ≤ i → f i = 0) : ∑ᶠ i : ℕ, f i = ∑ i ∈ range K, f i :=
  finsum_eq_sum_of_support_subset f fun i hi ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hi (hf i hge)

private lemma smul_int_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) {x : V} (hx : x ∈ S) (n : ℤ) : n • x ∈ S := by
  rw [← Int.cast_smul_eq_zsmul K]; exact S.smul_mem _ hx

end InternalHelpers

/-! ### 1. Grading-lift and weight-induction infrastructure -/

section WeightLift

/-- Canonical grading decomposition $V \simeq_K \bigoplus_{n \in \mathbb{Z}} V_{(n)}$. -/
def weightDecomp {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (A : VertexOperatorAlgebra K V) : V ≃ₗ[K] ⨁ n : ℤ, A.weight n :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap A.weight)
    A.isGradingRestricted.isInternal).symm

/-- Evaluation of `weightDecomp A` on a homogeneous vector $v \in V_{(k)}$. -/
theorem weightDecomp_of_mem {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (A : VertexOperatorAlgebra K V) {k : ℤ} {v : V} (hv : v ∈ A.weight k) :
    weightDecomp A v = DirectSum.of (fun n : ℤ ↦ A.weight n) k ⟨v, hv⟩ :=
  (weightDecomp A).symm.injective (by
    rw [(weightDecomp A).symm_apply_apply, weightDecomp]
    exact (DirectSum.coeLinearMap_of _ k ⟨v, hv⟩).symm)

/-- Linear extension $V \to_K E$ of a family of $K$-linear maps $F_m : V_{(m)} \to_K E$. -/
def weightLift {K V E : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] (A : VertexOperatorAlgebra K V)
    (F : (m : ℤ) → A.weight m →ₗ[K] E) : V →ₗ[K] E :=
  (DirectSum.toModule K ℤ E F).comp (weightDecomp A).toLinearMap

/-- Definitional finite-sum expansion of `weightLift`. -/
lemma weightLift_def {K V E : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] (A : VertexOperatorAlgebra K V)
    (F : (m : ℤ) → A.weight m →ₗ[K] E) (a : V) : weightLift A F a = ∑ᶠ m : ℤ,
      F m (DirectSum.component K ℤ (fun n ↦ A.weight n) m (weightDecomp A a)) := by
  classical
  have hl : weightLift A F a = ∑ m ∈ (weightDecomp A a).support,
      F m (DirectSum.component K ℤ (fun n ↦ A.weight n) m (weightDecomp A a)) := by
    conv_lhs => rw [weightLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← DirectSum.sum_support_of (weightDecomp A a), map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← DirectSum.lof_eq_of (R := K), DirectSum.toModule_lof]; rfl
  rw [hl]; refine (finsum_eq_sum_of_support_subset _ (s := (weightDecomp A a).support)
    fun m hm ↦ ?_).symm
  rw [Finset.mem_coe, DFinsupp.mem_support_toFun]; by_contra h0
  exact hm (by change F m ((weightDecomp A a) m) = 0; simp [h0])

/-- Evaluation of `weightLift A F` on a homogeneous vector $a \in V_{(m)}$. -/
theorem weightLift_of_mem {K V E : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [AddCommGroup E] [Module K E] (A : VertexOperatorAlgebra K V)
    (F : (m : ℤ) → A.weight m →ₗ[K] E) {m : ℤ} {a : V} (ha : a ∈ A.weight m) :
    weightLift A F a = F m ⟨a, ha⟩ := by
  rw [weightLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, weightDecomp_of_mem A ha,
    ← DirectSum.lof_eq_of (R := K), DirectSum.toModule_lof]

/-- Induction principle on $V$ along the conformal weight grading $V = \bigoplus_m V_{(m)}$. -/
theorem weight_induction {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (A : VertexOperatorAlgebra K V) {P : V → Prop} (hzero : P 0)
    (hadd : ∀ u v, P u → P v → P (u + v))
    (hmem : ∀ (m : ℤ) (a : V), a ∈ A.weight m → P a) (v : V) : P v := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A.weight)
    A.isGradingRestricted.isInternal
  have hv_eq : DirectSum.coeLinearMap A.weight (e.symm v) = v := e.apply_symm_apply v
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at hv_eq
  rw [← hv_eq]; exact Finset.sum_induction _ P hadd hzero fun m _ ↦ hmem m _ (e.symm v m).2

/-- Double induction principle on $V \times V$ along the conformal weight grading. -/
theorem weight_induction₂ {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (A : VertexOperatorAlgebra K V) {P : V → V → Prop} (hzL : ∀ b, P 0 b) (hzR : ∀ a, P a 0)
    (haddL : ∀ u v b, P u b → P v b → P (u + v) b)
    (haddR : ∀ a u v, P a u → P a v → P a (u + v))
    (hmem : ∀ {m n : ℤ} {a b : V}, a ∈ A.weight m → b ∈ A.weight n → P a b)
    (a b : V) : P a b := by
  induction a using weight_induction A with
  | hzero => exact hzL b
  | hadd u v hu hv => exact haddL u v b hu hv
  | hmem m a ha =>
    induction b using weight_induction A with
    | hzero => exact hzR a
    | hadd u v hu hv => exact haddR a u v hu hv
    | hmem n b hb => exact hmem ha hb

end WeightLift

/-! ### 2. $C_2$-Algebra $R_V = V / C_2(V)$, Poisson Bracket, Variety & $C_2$-Filtration -/

section C2AlgebraSection

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebra K V)

private lemma L_zero_ncoeff_apply (n : ℤ) (a b : V) :
    A.L 0 (((A.va.field a)[[n]]) b) = ((A.va.field (A.L 0 a))[[n]]) b +
      ((A.va.field a)[[n]]) (A.L 0 b) - (n + 1) • ((A.va.field a)[[n]]) b := by
  have hc := LinearMap.congr_fun (A.va.lie_ncoeff_natCast A.conformalVec a 1 n) b
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self, one_smul,
    LinearMap.add_apply, Nat.cast_zero, Nat.cast_one] at hc
  have hT : ((A.va.field A.conformalVec)[[0]]) a = A.va.translation a := by
    rw [show (0 : ℤ) = -1 + 1 by decide, ← A.L_apply (-1), A.L_neg_one]
  rw [show (1 : ℤ) + n - 0 = n + 1 by omega, show (1 : ℤ) + n - 1 = n by omega, hT,
    A.va.ncoeff_field_translation, show ((A.va.field A.conformalVec)[[1]]) = A.L 0 by
      ext v; rw [A.L_apply, zero_add], LinearMap.smul_apply, add_sub_cancel_right,
    sub_eq_iff_eq_add] at hc
  rw [hc]
  simp only [add_smul, neg_smul, one_smul]
  abel

private lemma c2Submodule_stable (T : Module.End K V)
    (hT : ∀ a b, T (((A.va.field a)[[-2]]) b) ∈ c2Submodule A.va)
    {x : V} (hx : x ∈ c2Submodule A.va) : T x ∈ c2Submodule A.va := by
  change x ∈ Submodule.span K { x : V | ∃ a b : V, ((A.va.field a)[[-2]]) b = x } at hx
  induction hx using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨a, b, rfl⟩; exact hT a b
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact (c2Submodule A.va).add_mem h₁ h₂
  | smul r _ _ h => rw [map_smul]; exact (c2Submodule A.va).smul_mem r h

/-- Every $(-k-2)$-mode product $a_{(-k-2)} b$ ($k \in \mathbb{N}$) belongs to `c2Submodule A.va`.
-/
theorem ncoeff_neg_succ_two_mem_c2Submodule (k : ℕ) (a b : V) :
    ((A.va.field a)[[-(k : ℤ) - 2]]) b ∈ c2Submodule A.va := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have htr := LinearMap.congr_fun (A.va.ncoeff_field_translation a (-(k : ℤ) - 2)) b
    rw [LinearMap.smul_apply, show -(-(k : ℤ) - 2) = ((k + 2 : ℕ) : ℤ) by omega,
      show -(k : ℤ) - 2 - 1 = -((k + 1 : ℕ) : ℤ) - 2 by omega, natCast_zsmul] at htr
    have hm := (c2Submodule A.va).smul_mem ((k + 2 : ℕ) : K)⁻¹ (ih (A.va.translation a))
    rwa [htr, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))] at hm

/-- Every mode $a_{(n)} b$ with $n \le -2$ belongs to `c2Submodule A.va`. -/
theorem ncoeff_mem_c2Submodule_of_le_neg_two {n : ℤ} (hn : n ≤ -2) (a b : V) :
    ((A.va.field a)[[n]]) b ∈ c2Submodule A.va := by
  rw [show n = -((-n - 2).toNat : ℤ) - 2 by omega]
  exact ncoeff_neg_succ_two_mem_c2Submodule A (-n - 2).toNat a b

/-- The translation image $T(v) = v_{(-2)} \lvert 0 \rangle$ belongs to `c2Submodule A.va`. -/
theorem translation_mem_c2Submodule (v : V) : A.va.translation v ∈ c2Submodule A.va := by
  rw [A.va.translation_apply]; exact ncoeff_neg_two_mem_c2Submodule A.va v A.va.vacuum

/-- `c2Submodule A.va` is stable under $L_0 = \omega_{(1)}$. -/
theorem L_zero_mem_c2Submodule {x : V} (hx : x ∈ c2Submodule A.va) :
    A.L 0 x ∈ c2Submodule A.va :=
  c2Submodule_stable A (A.L 0) (fun a b ↦ by
    rw [L_zero_ncoeff_apply, show (-2 : ℤ) + 1 = -1 by decide, neg_one_zsmul, sub_neg_eq_add]
    exact (c2Submodule A.va).add_mem ((c2Submodule A.va).add_mem
      (ncoeff_neg_two_mem_c2Submodule A.va _ b) (ncoeff_neg_two_mem_c2Submodule A.va a _))
      (ncoeff_neg_two_mem_c2Submodule A.va a b)) hx

private lemma ncoeff_skew_tail_mem_c2Submodule (n : ℤ) (a b : V) :
    ((A.va.field a)[[n]]) b - ((n + 1).negOnePow : ℤ) • ((A.va.field b)[[n]]) a ∈
      c2Submodule A.va := by
  have hs := A.skew_symmetry a b n
  obtain ⟨N, hN⟩ := (A.va.field b).exists_forall_ncoeff_apply_eq_zero a
  rw [finsum_eq_sum_range_of_vanish (K := N + n.natAbs + 1) _ fun j hj ↦ by
      rw [hN (n + j) (by omega), map_zero, smul_zero, smul_zero], Finset.sum_range_succ'] at hs
  simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_apply_eq_self, one_smul] at hs
  rw [hs, add_sub_cancel_right]
  refine (c2Submodule A.va).sum_mem fun j _ ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]
  exact smul_int_mem _ ((c2Submodule A.va).smul_mem _ (translation_mem_c2Submodule A _)) _

/-- Commutativity of $(-1)$-mode multiplication modulo $C_2(V)$. -/
theorem ncoeff_neg_one_comm_sub_mem_c2Submodule (a b : V) :
    ((A.va.field a)[[-1]]) b - ((A.va.field b)[[-1]]) a ∈ c2Submodule A.va := by
  simpa using ncoeff_skew_tail_mem_c2Submodule A (-1) a b

private lemma ncoeff_neg_one_ncoeff_neg_mem_c2Submodule (a u v : V) {n : ℤ} (hn : n ≤ -1) :
    ((A.va.field (((A.va.field a)[[-1]]) u))[[n]]) v -
      ((A.va.field a)[[-1]]) (((A.va.field u)[[n]]) v) ∈ c2Submodule A.va := by
  obtain ⟨N₁, hN₁⟩ := (A.va.field u).exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨N₂, hN₂⟩ := (A.va.field a).exists_forall_ncoeff_apply_eq_zero v
  have hb := A.va.borcherds_iterate_eq_sum a u v (-1) n (M := N₁ + N₂ + n.natAbs + 2)
    (fun i hi ↦ hN₁ _ (by omega)) (fun i hi ↦ hN₂ _ (by omega))
  rw [Finset.sum_range_succ'] at hb
  simp only [Nat.cast_zero, pow_zero, Ring.choose_zero_right, one_smul, add_zero, sub_zero] at hb
  rw [hb, add_sub_assoc, sub_sub_cancel_left]
  exact (c2Submodule A.va).add_mem ((c2Submodule A.va).sum_mem fun _ _ ↦ smul_int_mem _
    (smul_int_mem _ ((c2Submodule A.va).sub_mem (ncoeff_mem_c2Submodule_of_le_neg_two A (by omega)
      a _) (smul_int_mem _ (ncoeff_mem_c2Submodule_of_le_neg_two A (by omega) u _) _)) _) _)
    ((c2Submodule A.va).neg_mem (smul_int_mem _
      (ncoeff_mem_c2Submodule_of_le_neg_two A (by omega) u _) _))

/-- Right absorption of $C_2(V)$ under $(-1)$-mode multiplication. -/
theorem ncoeff_neg_one_mem_c2Submodule_right (a : V) {y : V} (hy : y ∈ c2Submodule A.va) :
    ((A.va.field a)[[-1]]) y ∈ c2Submodule A.va :=
  c2Submodule_stable A ((A.va.field a)[[-1]]) (fun u v ↦ by
    have h2 := (c2Submodule A.va).sub_mem (ncoeff_neg_two_mem_c2Submodule A.va
      (((A.va.field a)[[-1]]) u) v)
      (ncoeff_neg_one_ncoeff_neg_mem_c2Submodule A a u v (n := -2) (by decide))
    rwa [sub_sub_cancel] at h2) hy

/-- Left absorption of $C_2(V)$ under $(-1)$-mode multiplication. -/
theorem ncoeff_neg_one_mem_c2Submodule_left {x : V} (hx : x ∈ c2Submodule A.va) (b : V) :
    ((A.va.field x)[[-1]]) b ∈ c2Submodule A.va := by
  rw [show ((A.va.field x)[[-1]]) b = ((A.va.field b)[[-1]]) x +
      (((A.va.field x)[[-1]]) b - ((A.va.field b)[[-1]]) x) by abel]
  exact (c2Submodule A.va).add_mem (ncoeff_neg_one_mem_c2Submodule_right A b hx)
    (ncoeff_neg_one_comm_sub_mem_c2Submodule A x b)

/-- Associativity of $(-1)$-mode multiplication modulo $C_2(V)$. -/
theorem ncoeff_neg_one_assoc_sub_mem_c2Submodule (a b c : V) :
    ((A.va.field (((A.va.field a)[[-1]]) b))[[-1]]) c -
      ((A.va.field a)[[-1]]) (((A.va.field b)[[-1]]) c) ∈ c2Submodule A.va :=
  ncoeff_neg_one_ncoeff_neg_mem_c2Submodule A a b c (le_refl (-1))

/-- Right absorption of $C_2(V)$ under $0$-mode multiplication $a_{(0)} (\cdot)$. -/
theorem ncoeff_zero_mem_c2Submodule_right (a : V) {y : V} (hy : y ∈ c2Submodule A.va) :
    ((A.va.field a)[[0]]) y ∈ c2Submodule A.va :=
  c2Submodule_stable A ((A.va.field a)[[0]]) (fun u v ↦ by
    rw [← PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field (R := K) A.va,
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A.va).ncoeff_zero_ncoeff_apply,
      PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field]
    exact (c2Submodule A.va).add_mem (ncoeff_neg_two_mem_c2Submodule A.va _ v)
      (ncoeff_neg_two_mem_c2Submodule A.va u _)) hy

/-- Skew-symmetry of $0$-mode multiplication modulo $C_2(V)$: $a_{(0)} b + b_{(0)} a \in C_2(V)$.
-/
theorem ncoeff_zero_add_swap_mem_c2Submodule (a b : V) :
    ((A.va.field a)[[0]]) b + ((A.va.field b)[[0]]) a ∈ c2Submodule A.va := by
  simpa [sub_neg_eq_add] using ncoeff_skew_tail_mem_c2Submodule A 0 a b

/-- Self-annihilation of $0$-mode multiplication modulo $C_2(V)$: $a_{(0)} a \in C_2(V)$. -/
theorem ncoeff_zero_self_mem_c2Submodule (a : V) :
    ((A.va.field a)[[0]]) a ∈ c2Submodule A.va := by
  have h := ncoeff_zero_add_swap_mem_c2Submodule A a a
  rw [← two_smul K (((A.va.field a)[[0]]) a)] at h
  simpa [inv_smul_smul₀ (two_ne_zero (α := K))] using (c2Submodule A.va).smul_mem (2 : K)⁻¹ h

/-- Left absorption of $C_2(V)$ under $0$-mode multiplication $(\cdot)_{(0)} b$. -/
theorem ncoeff_zero_mem_c2Submodule_left {x : V} (hx : x ∈ c2Submodule A.va) (b : V) :
    ((A.va.field x)[[0]]) b ∈ c2Submodule A.va := by
  rw [show ((A.va.field x)[[0]]) b =
      (((A.va.field x)[[0]]) b + ((A.va.field b)[[0]]) x) - ((A.va.field b)[[0]]) x by abel]
  exact (c2Submodule A.va).sub_mem (ncoeff_zero_add_swap_mem_c2Submodule A x b)
    (ncoeff_zero_mem_c2Submodule_right A b hx)

/-- **Zhu's $C_2$-algebra** $R_V = V / C_2(V)$ of a grading-restricted vertex operator algebra. -/
@[ext] structure C2Algebra (A : VertexOperatorAlgebra K V) where
  /-- The underlying coset in $V / C_2(V)$. -/
  val : V ⧸ c2Submodule A.va

instance instZeroC2Algebra : Zero (C2Algebra A) := ⟨⟨0⟩⟩

instance instAddC2Algebra : Add (C2Algebra A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNegC2Algebra : Neg (C2Algebra A) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSubC2Algebra : Sub (C2Algebra A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance instNSMulC2Algebra : SMul ℕ (C2Algebra A) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instZSMulC2Algebra : SMul ℤ (C2Algebra A) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instSMulC2Algebra : SMul K (C2Algebra A) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instAddCommGroupC2Algebra : AddCommGroup (C2Algebra A) :=
  Function.Injective.addCommGroup C2Algebra.val (fun _ _ h ↦ C2Algebra.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleC2Algebra : Module K (C2Algebra A) :=
  Function.Injective.module K
    { toFun := C2Algebra.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ C2Algebra.ext h) (fun _ _ ↦ rfl)

/-- The canonical $K$-linear quotient projection $V \to_K R_V$. -/
def c2Mk : V →ₗ[K] C2Algebra A where
  toFun v := ⟨Submodule.Quotient.mk v⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional unfolding of `c2Mk`. -/
lemma c2Mk_def (v : V) : c2Mk A v = ⟨Submodule.Quotient.mk v⟩ := by rw [c2Mk]; rfl

/-- Equality `c2Mk A v = 0` holds iff `v ∈ c2Submodule A.va`. -/
@[simp, grind =] theorem c2Mk_eq_zero_iff {v : V} : c2Mk A v = 0 ↔ v ∈ c2Submodule A.va := by
  rw [c2Mk_def, C2Algebra.ext_iff]; exact Submodule.Quotient.mk_eq_zero _

/-- Surjectivity of `c2Mk A`. -/
theorem c2Mk_surjective : Function.Surjective (c2Mk A) := fun ⟨q⟩ ↦
  Submodule.Quotient.induction_on _ q fun v ↦ ⟨v, (c2Mk_def A v).symm⟩

/-- Equality `c2Mk A u = c2Mk A v` holds iff `u - v ∈ c2Submodule A.va`. -/
theorem c2Mk_eq_iff {u v : V} : c2Mk A u = c2Mk A v ↔ u - v ∈ c2Submodule A.va := by
  rw [← sub_eq_zero, ← map_sub, c2Mk_eq_zero_iff]

/-- Every $T(v)$ vanishes in `C2Algebra A`. -/
@[simp] theorem c2Mk_translation (v : V) : c2Mk A (A.va.translation v) = 0 :=
  (c2Mk_eq_zero_iff A).mpr (translation_mem_c2Submodule A v)

/-- Bilinear multiplication map on $V / C_2(V)$ induced by $a_{(-1)} b$. -/
def c2MulAux :
    (V ⧸ c2Submodule A.va) →ₗ[K] (V ⧸ c2Submodule A.va) →ₗ[K] C2Algebra A :=
  (c2Submodule A.va).liftQ
    { toFun := fun x ↦ (c2Submodule A.va).liftQ
        { toFun := fun y ↦ c2Mk A (((A.va.field x)[[-1]]) y)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
        fun y hy ↦ LinearMap.mem_ker.mpr <|
          (c2Mk_eq_zero_iff A).mpr (ncoeff_neg_one_mem_c2Submodule_right A x hy)
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q
        fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q
        fun _ ↦ by simp }
    fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q
      fun y ↦ by simp [c2Mk_eq_zero_iff, ncoeff_neg_one_mem_c2Submodule_left A hx y]

private lemma c2MulAux_mk (a b : V) :
    c2MulAux A (c2Mk A a).val (c2Mk A b).val = c2Mk A (((A.va.field a)[[-1]]) b) := by
  rw [c2Mk_def A a, c2Mk_def A b, c2MulAux]; dsimp

instance instCommRingC2Algebra : CommRing (C2Algebra A) where
  __ := instAddCommGroupC2Algebra A
  mul x y := c2MulAux A x.val y.val
  mul_assoc x y z := by
    obtain ⟨a, rfl⟩ := c2Mk_surjective A x; obtain ⟨b, rfl⟩ := c2Mk_surjective A y
    obtain ⟨c, rfl⟩ := c2Mk_surjective A z
    change c2MulAux A (c2MulAux A (c2Mk A a).val (c2Mk A b).val).val (c2Mk A c).val =
      c2MulAux A (c2Mk A a).val (c2MulAux A (c2Mk A b).val (c2Mk A c).val).val
    simp only [c2MulAux_mk, c2Mk_eq_iff]
    exact ncoeff_neg_one_assoc_sub_mem_c2Submodule A a b c
  one := c2Mk A A.va.vacuum
  one_mul x := by
    obtain ⟨a, rfl⟩ := c2Mk_surjective A x
    change c2MulAux A (c2Mk A A.va.vacuum).val (c2Mk A a).val = c2Mk A a
    simp [c2MulAux_mk]
  mul_one x := by
    obtain ⟨a, rfl⟩ := c2Mk_surjective A x
    change c2MulAux A (c2Mk A a).val (c2Mk A A.va.vacuum).val = c2Mk A a
    simp [c2MulAux_mk]
  left_distrib x y z := (c2MulAux A x.val).map_add y.val z.val
  right_distrib x y z := LinearMap.congr_fun ((c2MulAux A).map_add x.val y.val) z.val
  zero_mul x := by change c2MulAux A 0 x.val = 0; simp
  mul_zero x := by change c2MulAux A x.val 0 = 0; simp
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := c2Mk_surjective A x; obtain ⟨b, rfl⟩ := c2Mk_surjective A y
    change c2MulAux A (c2Mk A a).val (c2Mk A b).val =
      c2MulAux A (c2Mk A b).val (c2Mk A a).val
    simp only [c2MulAux_mk, c2Mk_eq_iff]
    exact ncoeff_neg_one_comm_sub_mem_c2Submodule A a b

instance instAlgebraC2Algebra : Algebra K (C2Algebra A) := Algebra.ofModule'
  (fun r x ↦ by
    obtain ⟨a, rfl⟩ := c2Mk_surjective A x
    change (r • c2Mk A A.va.vacuum) * c2Mk A a = r • c2Mk A a
    rw [← map_smul, show c2Mk A (r • A.va.vacuum) * c2Mk A a =
      c2Mk A (((A.va.field (r • A.va.vacuum))[[-1]]) a) from (c2MulAux_mk A _ _).symm,
      map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
      A.va.ncoeff_neg_one_field_vacuum, one_apply_eq_self, map_smul])
  (fun r x ↦ by
    obtain ⟨a, rfl⟩ := c2Mk_surjective A x
    change c2Mk A a * (r • c2Mk A A.va.vacuum) = r • c2Mk A a
    rw [← map_smul, show c2Mk A a * c2Mk A (r • A.va.vacuum) =
      c2Mk A (((A.va.field a)[[-1]]) (r • A.va.vacuum)) from (c2MulAux_mk A _ _).symm,
      map_smul, A.va.ncoeff_neg_one_field_apply_vacuum, map_smul])

/-- Multiplication in `C2Algebra A`: $[a] \cdot [b] = [a_{(-1)} b]$. -/
@[simp, grind =] theorem c2Mk_ncoeff_neg_one (a b : V) :
    c2Mk A (((A.va.field a)[[-1]]) b) = c2Mk A a * c2Mk A b := (c2MulAux_mk A a b).symm

/-- Unit in `C2Algebra A`: $[\lvert 0 \rangle] = 1$. -/
@[simp, grind =] theorem c2Mk_vacuum : c2Mk A A.va.vacuum = 1 := rfl

private def c2BracketAux :
    (V ⧸ c2Submodule A.va) →ₗ[K] (V ⧸ c2Submodule A.va) →ₗ[K] C2Algebra A :=
  (c2Submodule A.va).liftQ
    { toFun := fun a ↦ (c2Submodule A.va).liftQ
        { toFun := fun b ↦ c2Mk A (((A.va.field a)[[0]]) b)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
        fun b hb ↦ LinearMap.mem_ker.mpr <|
          (c2Mk_eq_zero_iff A).mpr (ncoeff_zero_mem_c2Submodule_right A a hb)
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y
        fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y
        fun _ ↦ by simp }
    fun a ha ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y
      fun b ↦ by simp [c2Mk_eq_zero_iff, ncoeff_zero_mem_c2Submodule_left A ha b]

private lemma c2BracketAux_mk (a b : V) :
    c2BracketAux A (c2Mk A a).val (c2Mk A b).val = c2Mk A (((A.va.field a)[[0]]) b) := by
  rw [c2Mk_def A a, c2Mk_def A b, c2BracketAux]; dsimp

/-- The Poisson bracket on `C2Algebra A` induced by $0$-mode multiplication. -/
def c2Bracket : C2Algebra A →ₗ[K] C2Algebra A →ₗ[K] C2Algebra A :=
  let eV : C2Algebra A →ₗ[K] V ⧸ c2Submodule A.va :=
    { toFun := C2Algebra.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (((c2BracketAux A).comp eV).flip.comp eV).flip

/-- Definitional unfolding of `c2Bracket` on `c2Mk`. -/
lemma c2Bracket_def (a b : V) :
    c2Bracket A (c2Mk A a) (c2Mk A b) = c2Mk A (((A.va.field a)[[0]]) b) := by
  rw [c2Bracket]; dsimp; exact c2BracketAux_mk A a b

/-- Evaluation of `c2Bracket` on coset representatives. -/
@[simp, grind =] theorem c2Bracket_mk_mk (a b : V) :
    c2Bracket A (c2Mk A a) (c2Mk A b) = c2Mk A (((A.va.field a)[[0]]) b) := c2Bracket_def A a b

/-- Alternating property of `c2Bracket`: $\{x, x\} = 0$. -/
@[simp] theorem c2Bracket_self (x : C2Algebra A) : c2Bracket A x x = 0 := by
  obtain ⟨a, rfl⟩ := c2Mk_surjective A x
  rw [c2Bracket_mk_mk, c2Mk_eq_zero_iff]; exact ncoeff_zero_self_mem_c2Submodule A a

/-- Skew-symmetry of `c2Bracket`: $\{x, y\} = -\{y, x\}$. -/
theorem c2Bracket_skew (x y : C2Algebra A) : c2Bracket A x y = -c2Bracket A y x := by
  obtain ⟨a, rfl⟩ := c2Mk_surjective A x; obtain ⟨b, rfl⟩ := c2Mk_surjective A y
  rw [c2Bracket_mk_mk, c2Bracket_mk_mk, ← add_eq_zero_iff_eq_neg, ← map_add, c2Mk_eq_zero_iff]
  exact ncoeff_zero_add_swap_mem_c2Submodule A a b

/-- Jacobi identity for `c2Bracket`. -/
theorem c2Bracket_jacobi (x y z : C2Algebra A) :
    c2Bracket A x (c2Bracket A y z) + c2Bracket A y (c2Bracket A z x) +
      c2Bracket A z (c2Bracket A x y) = 0 := by
  obtain ⟨a, rfl⟩ := c2Mk_surjective A x; obtain ⟨b, rfl⟩ := c2Mk_surjective A y
  obtain ⟨c, rfl⟩ := c2Mk_surjective A z
  have h1 := congrArg (c2Mk A)
    ((PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A.va).ncoeff_zero_ncoeff_apply
      a b c 0)
  simp only [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field, map_add,
    ← c2Bracket_mk_mk] at h1
  rw [h1, c2Bracket_skew A (c2Bracket A (c2Mk A a) (c2Mk A b)) (c2Mk A c),
    c2Bracket_skew A (c2Mk A a) (c2Mk A c), map_neg]; abel

/-- Leibniz law for `c2Bracket`: $\{x, y \cdot z\} = \{x, y\} \cdot z + y \cdot \{x, z\}$. -/
theorem c2Bracket_leibniz (x y z : C2Algebra A) :
    c2Bracket A x (y * z) = c2Bracket A x y * z + y * c2Bracket A x z := by
  obtain ⟨a, rfl⟩ := c2Mk_surjective A x; obtain ⟨b, rfl⟩ := c2Mk_surjective A y
  obtain ⟨c, rfl⟩ := c2Mk_surjective A z
  rw [← c2Mk_ncoeff_neg_one, c2Bracket_mk_mk,
    ← PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field (R := K) A.va,
    (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A.va).ncoeff_zero_ncoeff_apply
      a b c (-1),
    PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field, map_add, c2Bracket_mk_mk,
    c2Bracket_mk_mk, ← c2Mk_ncoeff_neg_one, ← c2Mk_ncoeff_neg_one]

/-- The $K$-derivation on `C2Algebra A` induced by $L_0 = \omega_{(1)}$. -/
def c2L0 : Derivation K (C2Algebra A) (C2Algebra A) :=
  let L := (c2Submodule A.va).liftQ ((c2Mk A).comp (A.L 0)) fun _ hv ↦
    LinearMap.mem_ker.mpr ((c2Mk_eq_zero_iff A).mpr (L_zero_mem_c2Submodule A hv))
  let eV : C2Algebra A →ₗ[K] V ⧸ c2Submodule A.va :=
    { toFun := C2Algebra.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L.comp eV
    map_one_eq_zero' := by change c2Mk A (A.L 0 A.va.vacuum) = 0; simp
    leibniz' := fun x y ↦ by
      obtain ⟨a, rfl⟩ := c2Mk_surjective A x; obtain ⟨b, rfl⟩ := c2Mk_surjective A y
      change c2Mk A (A.L 0 (((A.va.field a)[[-1]]) b)) =
        c2Mk A a • c2Mk A (A.L 0 b) + c2Mk A b • c2Mk A (A.L 0 a)
      rw [L_zero_ncoeff_apply, neg_add_cancel, zero_smul, sub_zero, map_add, c2Mk_ncoeff_neg_one,
        c2Mk_ncoeff_neg_one, smul_eq_mul, smul_eq_mul, mul_comm (c2Mk A b), add_comm] }

/-- Definitional unfolding of `c2L0` on `c2Mk`. -/
lemma c2L0_def (a : V) : c2L0 A (c2Mk A a) = c2Mk A (A.L 0 a) := by
  change (c2L0 A).toLinearMap (c2Mk A a) = _
  rw [c2L0]; dsimp; rw [c2Mk_def, Submodule.liftQ_apply]; rfl

/-- Evaluation of `c2L0` on `c2Mk A a`. -/
@[simp, grind =] theorem c2L0_mk (a : V) : c2L0 A (c2Mk A a) = c2Mk A (A.L 0 a) := c2L0_def A a

/-- The **associated variety** $\mathrm{Spec}(R_V)$ of `A`. -/
abbrev associatedVariety (A : VertexOperatorAlgebra K V) : Type _ := PrimeSpectrum (C2Algebra A)

/-- The **reduced $C_2$-algebra** $R_V / \sqrt{0}$. -/
abbrev reducedC2Algebra (A : VertexOperatorAlgebra K V) : Type _ :=
  C2Algebra A ⧸ nilradical (C2Algebra A)

/-- `A` is **lisse** ($C_2$-cofinite) when $R_V = V / C_2(V)$ is finite-dimensional over $K$. -/
def IsLisse (A : VertexOperatorAlgebra K V) : Prop := IsC2Cofinite A.va

/-- Characterization of `IsLisse`. -/
@[simp, grind =] theorem isLisse_iff : IsLisse A ↔ IsC2Cofinite A.va := Iff.rfl

/-- `IsLisse A` is equivalent to `Module.Finite K (C2Algebra A)`. -/
theorem isLisse_iff_moduleFinite : IsLisse A ↔ Module.Finite K (C2Algebra A) := by
  let e : C2Algebra A ≃ₗ[K] V ⧸ c2Submodule A.va :=
    { toFun := C2Algebra.val, invFun := C2Algebra.mk, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [isLisse_iff, isC2Cofinite_iff]
  exact ⟨fun _ ↦ Module.Finite.equiv e.symm, fun _ ↦ Module.Finite.equiv e⟩

/-- For any lisse VOA, `C2Algebra A` is Artinian. -/
theorem IsLisse.isArtinianRing_c2Algebra {A : VertexOperatorAlgebra K V} (hL : IsLisse A) :
    IsArtinianRing (C2Algebra A) :=
  have := (isLisse_iff_moduleFinite A).mp hL; IsArtinianRing.of_finite K (C2Algebra A)

/-- For any lisse VOA, $\dim_{\mathrm{Krull}}(R_V) \le 0$. -/
theorem IsLisse.ringKrullDim_le_zero {A : VertexOperatorAlgebra K V} (hL : IsLisse A) :
    ringKrullDim (C2Algebra A) ≤ 0 :=
  have := hL.isArtinianRing_c2Algebra
  Ring.krullDimLE_iff.mp (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp inferInstance).2

/-- In any lisse VOA, homogeneous states of nonzero weight project to nilpotents in $R_V$. -/
theorem IsLisse.isNilpotent_c2Mk_of_mem_weight {A : VertexOperatorAlgebra K V} (hL : IsLisse A)
    {m : ℤ} (hm : m ≠ 0) {a : V} (ha : a ∈ A.weight m) : IsNilpotent (c2Mk A a) := by
  have : Module.Finite K (C2Algebra A) := (isLisse_iff_moduleFinite A).mp hL
  have hpow (k : ℕ) : c2L0 A (c2Mk A a ^ k) = ((k : K) * (m : K)) • (c2Mk A a ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, (c2L0 A).leibniz, ih, c2L0_mk, A.L_zero_apply_of_mem ha, map_smul,
        smul_eq_mul, smul_eq_mul, Nat.cast_succ, add_mul, one_mul, add_smul, mul_smul]
      simp [Algebra.smul_def]; ring
  by_contra hnot
  exact Module.Finite.not_linearIndependent_of_infinite (fun k : ℕ ↦ c2Mk A a ^ k)
    (Module.End.eigenvectors_linearIndependent' (c2L0 A).toLinearMap
      (fun k : ℕ ↦ (k : K) * (m : K))
      (fun j k hjk ↦ Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.mpr hm) hjk))
      (fun k ↦ c2Mk A a ^ k)
      fun k ↦ ⟨Module.End.mem_eigenspace_iff.mpr (hpow k), fun hk ↦ hnot ⟨k, hk⟩⟩)

/-- In any lisse VOA, the conformal class $[\omega] \in R_V$ is nilpotent. -/
theorem IsLisse.isNilpotent_c2Mk_conformalVec {A : VertexOperatorAlgebra K V} (hL : IsLisse A) :
    IsNilpotent (c2Mk A A.conformalVec) :=
  hL.isNilpotent_c2Mk_of_mem_weight (by decide) A.conformalVec_mem_weight_two

private lemma vacuum_ne_zero_of_isCFTType {A : VertexOperatorAlgebra K V} (hCFT : A.IsCFTType) :
    A.va.vacuum ≠ 0 := by
  intro hvac
  have h0 : A.weight 0 = ⊥ := by
    rw [hCFT.weight_zero_eq_span_vacuum, hvac, Submodule.span_singleton_eq_bot]
  have hfr : Module.finrank K (A.weight 0) = 0 := by rw [h0, finrank_bot]
  have h1 := (A.isCFTType_iff.mp hCFT).2
  omega

private lemma ncoeff_neg_two_mem_iSup_weight (hCFT : A.IsCFTType) {p : ℤ}
    {a b : V} (hb : b ∈ ⨆ n : {n : ℤ // p ≤ n}, A.weight n.1) :
    ((A.va.field a)[[-2]]) b ∈ ⨆ n : {n : ℤ // p + 2 ≤ n}, A.weight n.1 := by
  induction a using weight_induction A with
  | hzero => simp
  | hadd _ _ hu hv =>
    simp only [map_add, Pi.add_apply, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv
  | hmem m a ha =>
    by_cases hm0 : m ≤ 0
    · rcases lt_or_eq_of_le hm0 with hlt | rfl
      · rw [(A.isCFTType_iff.mp hCFT).1 m hlt, Submodule.mem_bot] at ha; simp [ha]
      · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hCFT.weight_zero_eq_span_vacuum ▸ ha)
        rw [← hr, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
          A.va.ncoeff_field_vacuum_of_ne (by decide), LinearMap.zero_apply, smul_zero]
        exact Submodule.zero_mem _
    · exact Submodule.iSup_induction _ hb
        (motive := fun y ↦ ((A.va.field a)[[-2]]) y ∈ ⨆ n : {n : ℤ // p + 2 ≤ n}, A.weight n.1)
        (fun n y hy ↦ Submodule.mem_iSup_of_mem ⟨m + n.1 + 1, by omega⟩ <| by
          have hm := A.ncoeff_mem_weight (-2) ha hy
          rwa [show m + n.1 - (-2 : ℤ) - 1 = m + n.1 + 1 by omega] at hm)
        (by simp : ((A.va.field a)[[-2]]) 0 ∈ _)
        fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy

private lemma mem_iSup_weight_nonneg (hCFT : A.IsCFTType) (b : V) :
    b ∈ ⨆ n : {n : ℤ // (0 : ℤ) ≤ n}, A.weight n.1 :=
  Submodule.iSup_induction _ (A.isGradingRestricted.isInternal.submodule_iSup_eq_top.symm ▸
      Submodule.mem_top : b ∈ ⨆ n : ℤ, A.weight n) (motive := fun z ↦ z ∈ _)
    (fun n z hz ↦ if hn : 0 ≤ n then Submodule.mem_iSup_of_mem ⟨n, hn⟩ hz
      else by
        rw [(A.isCFTType_iff.mp hCFT).1 n (not_le.mp hn), Submodule.mem_bot] at hz
        simp [hz])
    (Submodule.zero_mem _) fun _ _ ↦ Submodule.add_mem _

/-- In any CFT-type VOA, $C_2(V) \le \bigoplus_{k \ge 2} V_{(k)}$. -/
theorem c2Submodule_le_iSup_weight_ge_two_of_isCFTType (hCFT : A.IsCFTType) :
    c2Submodule A.va ≤ ⨆ k : {k : ℤ // 2 ≤ k}, A.weight k.1 := by
  change Submodule.span K { x : V | ∃ a b : V, ((A.va.field a)[[-2]]) b = x } ≤ _
  rw [Submodule.span_le]; rintro x ⟨a, b, rfl⟩
  simpa using ncoeff_neg_two_mem_iSup_weight A hCFT (mem_iSup_weight_nonneg A hCFT b)

/-- Every CFT-type VOA has a nontrivial $C_2$-algebra $R_V$. -/
theorem nontrivial_c2Algebra_of_isCFTType (hCFT : A.IsCFTType) : Nontrivial (C2Algebra A) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  rw [← c2Mk_vacuum, c2Mk_eq_zero_iff] at h
  have hdisj := (A.isGradingRestricted.isInternal.submodule_iSupIndep 0).mono_right
    (iSup_le fun k : {k : ℤ // 2 ≤ k} ↦ le_iSup₂_of_le k.1 (by omega) le_rfl)
  exact vacuum_ne_zero_of_isCFTType hCFT (Submodule.disjoint_def.mp hdisj _
    A.vacuum_mem_weight_zero (c2Submodule_le_iSup_weight_ge_two_of_isCFTType A hCFT h))

/-- For a lisse CFT-type VOA, `associatedVariety A` is a singleton and `reducedC2Algebra A` is a
field. -/
theorem IsLisse.unique_associatedVariety_and_isField_reduced {A : VertexOperatorAlgebra K V}
    (hL : IsLisse A) (hCFT : A.IsCFTType) :
    Nonempty (Unique (associatedVariety A)) ∧ IsField (reducedC2Algebra A) := by
  have hnt := nontrivial_c2Algebra_of_isCFTType A hCFT
  have hsplit : ∀ x : C2Algebra A, ∃ r : K,
      x - algebraMap K (C2Algebra A) r ∈ nilradical (C2Algebra A) := fun x ↦ by
    obtain ⟨v, rfl⟩ := c2Mk_surjective A x
    induction v using weight_induction A with
    | hzero => exact ⟨0, by simp⟩
    | hadd u v hu hv =>
      rcases hu with ⟨r₁, hr₁⟩; rcases hv with ⟨r₂, hr₂⟩
      exact ⟨r₁ + r₂, by
        rw [map_add, map_add, show c2Mk A u + c2Mk A v -
          (algebraMap K (C2Algebra A) r₁ + algebraMap K (C2Algebra A) r₂) =
          (c2Mk A u - algebraMap K (C2Algebra A) r₁) +
          (c2Mk A v - algebraMap K (C2Algebra A) r₂) by abel]
        exact (nilradical _).add_mem hr₁ hr₂⟩
    | hmem m a ha =>
      by_cases hm : m = 0
      · subst hm; obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
          (hCFT.weight_zero_eq_span_vacuum ▸ ha)
        refine ⟨r, ?_⟩
        rw [← hr, map_smul, Algebra.algebraMap_eq_smul_one, c2Mk_vacuum, sub_self]
        exact (nilradical _).zero_mem
      · exact ⟨0, by simpa using mem_nilradical.mpr (hL.isNilpotent_c2Mk_of_mem_weight hm ha)⟩
  have hmax : (nilradical (C2Algebra A)).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hqnt : Nontrivial (C2Algebra A ⧸ nilradical (C2Algebra A)) :=
      Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
        obtain ⟨n, hn⟩ := mem_nilradical.mp (htop ▸ (Submodule.mem_top : (1 : C2Algebra A) ∈ ⊤))
        rw [one_pow] at hn; exact one_ne_zero hn
    refine ⟨exists_pair_ne _, mul_comm, fun {q} hq ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q; obtain ⟨r, hr⟩ := hsplit x
    have hr0 : r ≠ 0 := fun h0 ↦ hq <|
      Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [h0] using hr)
    refine ⟨algebraMap K _ r⁻¹, ?_⟩
    rw [Ideal.Quotient.eq.mpr hr]
    change algebraMap K (C2Algebra A ⧸ nilradical (C2Algebra A)) r *
      algebraMap K (C2Algebra A ⧸ nilradical (C2Algebra A)) r⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
  have := IsLocalRing.of_isMaximal_nilradical (R := C2Algebra A)
  have : Ring.KrullDimLE 0 (C2Algebra A) := Ring.krullDimLE_iff.mpr hL.ringKrullDim_le_zero
  exact ⟨⟨PrimeSpectrum.unique_of_ringKrullDimLE_zero⟩,
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax⟩

/-- `A` is **quasi-lisse** when $R_V$ is Noetherian and `associatedVariety A` has finitely many
prime Poisson ideals. -/
def IsQuasiLisse (A : VertexOperatorAlgebra K V) : Prop :=
  IsNoetherianRing (C2Algebra A) ∧
    {P : PrimeSpectrum (C2Algebra A) | ∀ f : C2Algebra A, ∀ g ∈ P.asIdeal,
      c2Bracket A f g ∈ P.asIdeal}.Finite

/-- Characterization of `IsQuasiLisse`. -/
@[simp, grind =] theorem isQuasiLisse_iff :
    IsQuasiLisse A ↔ IsNoetherianRing (C2Algebra A) ∧
      {P : PrimeSpectrum (C2Algebra A) | ∀ f : C2Algebra A, ∀ g ∈ P.asIdeal,
        c2Bracket A f g ∈ P.asIdeal}.Finite := Iff.rfl

/-- Every lisse VOA is quasi-lisse. -/
theorem IsLisse.isQuasiLisse {A : VertexOperatorAlgebra K V} (hL : IsLisse A) :
    IsQuasiLisse A := by
  have := hL.isArtinianRing_c2Algebra; exact ⟨inferInstance, Set.toFinite _⟩

/-- **Zhu's $C_2$-filtration**
$F^p V = \mathrm{span}_K \{a_{(-2)} b \mid a \in V,\, b \in F^{p-1}\}$. -/
def c2Filtration (A : VertexOperatorAlgebra K V) : ℕ → Submodule K V
  | 0 => ⊤
  | p + 1 =>
    Submodule.span K {x : V | ∃ a : V, ∃ b ∈ c2Filtration A p, ((A.va.field a)[[-2]]) b = x}

/-- Base step of `c2Filtration`: $F^0 V = \top$. -/
@[simp, grind =] theorem c2Filtration_zero : c2Filtration A 0 = ⊤ := by rw [c2Filtration]

/-- Inductive step of `c2Filtration`. -/
theorem c2Filtration_succ (p : ℕ) :
    c2Filtration A (p + 1) = Submodule.span K
      {x : V | ∃ a : V, ∃ b ∈ c2Filtration A p, ((A.va.field a)[[-2]]) b = x} := by
  rw [c2Filtration]

/-- `c2Filtration A 1` equals `c2Submodule A.va`. -/
@[simp, grind =] theorem c2Filtration_one : c2Filtration A 1 = c2Submodule A.va := by
  rw [c2Filtration_succ, c2Filtration_zero]
  change Submodule.span K {x : V | ∃ a : V, ∃ b ∈ (⊤ : Submodule K V),
      ((A.va.field a)[[-2]]) b = x} =
    Submodule.span K { x : V | ∃ a b : V, ((A.va.field a)[[-2]]) b = x }
  simp

/-- Antitonicity of `c2Filtration`. -/
theorem c2Filtration_antitone : Antitone (c2Filtration A) :=
  antitone_nat_of_succ_le fun p ↦ by
    induction p with
    | zero => rw [c2Filtration_zero]; exact le_top
    | succ _ ih =>
      rw [c2Filtration_succ, c2Filtration_succ, Submodule.span_le]
      rintro x ⟨a, b, hb, rfl⟩; exact Submodule.subset_span ⟨a, b, ih hb, rfl⟩

/-- For a CFT-type VOA, `c2Filtration A` is Hausdorff ($\bigcap_p F^p V = \bot$). -/
theorem iInf_c2Filtration_eq_bot_of_isCFTType (hCFT : A.IsCFTType) :
    ⨅ p : ℕ, c2Filtration A p = ⊥ := by
  classical
  have hle : ∀ p : ℕ, c2Filtration A p ≤ ⨆ n : {n : ℤ // (p : ℤ) ≤ n}, A.weight n.1 := fun p ↦ by
    induction p with
    | zero => rw [c2Filtration_zero]; intro b _; exact mem_iSup_weight_nonneg A hCFT b
    | succ p ih =>
      rw [c2Filtration_succ, Submodule.span_le]; rintro x ⟨a, b, hb, rfl⟩
      exact Submodule.iSup_induction _ (ncoeff_neg_two_mem_iSup_weight A hCFT (ih hb))
        (motive := fun y ↦ y ∈ ⨆ n : {n : ℤ // ((p + 1 : ℕ) : ℤ) ≤ n}, A.weight n.1)
        (fun n y hy ↦ Submodule.mem_iSup_of_mem ⟨n.1, by omega⟩ hy)
        (Submodule.zero_mem _) fun _ _ ↦ Submodule.add_mem _
  let e := weightDecomp A
  rw [eq_bot_iff]; intro v hv
  let N := (e v).support.sup Int.toNat + 1
  have hv_lt : v ∈ ⨆ m ∈ {m : ℤ | m < N}, A.weight m := by
    have hsum : ∑ m ∈ (e v).support, (e v m).1 = v := by
      have h := e.symm_apply_apply v
      rwa [show e.symm (e v) = DirectSum.coeLinearMap A.weight (e v) from rfl,
        DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at h
    rw [← hsum]; refine Submodule.sum_mem _ fun m hm ↦ Submodule.mem_iSup_of_mem m ?_
    refine Submodule.mem_iSup_of_mem ?_ (e v m).2
    have := Finset.le_sup (f := Int.toNat) hm; simp only [Set.mem_ofPred_eq]
    by_cases hm0 : 0 ≤ m <;> omega
  have hv_ge : v ∈ ⨆ n ∈ {n : ℤ | (N : ℤ) ≤ n}, A.weight n :=
    Submodule.iSup_induction _ (hle N ((Submodule.mem_iInf _).mp hv N))
      (motive := fun y ↦ y ∈ ⨆ n ∈ {n : ℤ | (N : ℤ) ≤ n}, A.weight n)
      (fun n y hy ↦ Submodule.mem_iSup_of_mem n.1 (Submodule.mem_iSup_of_mem n.2 hy))
      (Submodule.zero_mem _) fun _ _ ↦ Submodule.add_mem _
  exact Submodule.disjoint_def.mp
    (A.isGradingRestricted.isInternal.submodule_iSupIndep.disjoint_biSup_biSup
      (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp only [Set.mem_ofPred_eq] at h₁ h₂; omega))
    _ hv_lt hv_ge

end C2AlgebraSection

/-! ### 3. Non-Degenerate Witnesses and Conformal-Class Non-Vanishing -/

section NonDegenerateWitnesses

/-- The $1$-dimensional commutative vertex operator algebra over a characteristic-zero field `K`,
built from the zero derivation on `K` with conformal vector `0`, central charge `0`, and weight
concentrated in degree `0`. -/
def zeroDerivationVOA (K : Type*) [Field K] [CharZero K] : VertexOperatorAlgebra K K where
  va := (0 : Derivation K K K).formalVertexAxioms
  conformalVec := 0
  centralCharge := 0
  weight n := if n = 0 then ⊤ else ⊥
  isConformal := by
    rw [TauCeti.FormalVertexAxioms.isConformalVector_iff_field]
    refine ⟨?_, ?_, ?_, ?_, fun j _ ↦ ?_⟩ <;> simp
  isGradingRestricted := by
    let wt : ℤ → Submodule K K := fun n ↦ if n = 0 then ⊤ else ⊥
    have hL0 : (0 : Derivation K K K).formalVertexAxioms.virasoroMode 0 0 = 0 := by
      ext; simp
    refine
      { isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top wt).mpr
          ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr (by simpa [wt] using le_iSup wt 0)⟩
        eigenspace := fun n v hv ↦ by
          rw [hL0, LinearMap.zero_apply]
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · simp [show v = 0 by simpa [wt, hn] using hv]
        lowerTrunc := ⟨0, fun n hn ↦ by simp [hn.ne]⟩
        finiteDim := fun n ↦ by
          rcases eq_or_ne n 0 with rfl | hn
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; infer_instance
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]; infer_instance
        vacuum_mem := by simp
        ncoeff_mem := fun {m n} k {u v} hu hv ↦ ?_ }
    · rcases eq_or_ne i 0 with rfl | hi
      · have hsup : (⨆ (j : ℤ) (_ : j ≠ 0), wt j) = ⊥ := by simp [wt]
        simp [hsup]
      · simp [wt, hi]
    · rcases eq_or_ne m 0 with rfl | hm; swap
      · simp [show u = 0 by simpa [hm] using hu]
      rcases eq_or_ne n 0 with rfl | hn; swap
      · simp [show v = 0 by simpa [hn] using hv]
      rcases eq_or_ne k (-1) with rfl | hk
      · simp
      · have hzero : (((0 : Derivation K K K).formalVertexAxioms.field u)[[k]]) = 0 := by
          rcases le_or_gt 0 k with hk0 | hk0
          · exact Derivation.ncoeff_formalVertexAxioms_field_of_nonneg 0 u hk0
          · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j + 1 : ℕ) - 1 := ⟨(-k - 2).toNat, by omega⟩
            rw [Derivation.ncoeff_formalVertexAxioms_field_neg 0 u (j + 1)]
            simp [pow_succ]
        rw [LinearMap.congr_fun hzero v]
        exact Submodule.zero_mem _

/-- The central charge of `zeroDerivationVOA K` is `0`. -/
@[simp, grind =] theorem zeroDerivationVOA_centralCharge (K : Type*) [Field K] [CharZero K] :
    (zeroDerivationVOA K).centralCharge = 0 := by rw [zeroDerivationVOA]

/-- `zeroDerivationVOA K` is of CFT type. -/
theorem isCFTType_zeroDerivationVOA (K : Type*) [Field K] [CharZero K] :
    (zeroDerivationVOA K).IsCFTType := by
  rw [isCFTType_iff]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · change (if n = 0 then (⊤ : Submodule K K) else ⊥) = ⊥
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne
  · change Module.finrank K ↥(if (0 : ℤ) = 0 then (⊤ : Submodule K K) else ⊥) = 1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, finrank_top, Module.finrank_self]

/-- `zeroDerivationVOA K` is lisse ($C_2$-cofinite). -/
theorem isLisse_zeroDerivationVOA (K : Type*) [Field K] [CharZero K] :
    IsLisse (zeroDerivationVOA K) := by
  rw [isLisse_iff, isC2Cofinite_iff]
  infer_instance

/-- Every positive step $p \ge 1$ of Zhu's $C_2$-filtration on `zeroDerivationVOA K` is `⊥`. -/
theorem c2Filtration_zeroDerivationVOA (K : Type*) [Field K] [CharZero K]
    (p : ℕ) (hp : 1 ≤ p) : c2Filtration (zeroDerivationVOA K) p = ⊥ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [c2Filtration_succ, Submodule.span_eq_bot]
  rintro x ⟨a, b, _, rfl⟩
  have hneg2 : (((0 : Derivation K K K).formalVertexAxioms.field a)[[-2]]) = 0 := by
    rw [show (-2 : ℤ) = -((1 : ℕ) : ℤ) - 1 by decide,
      Derivation.ncoeff_formalVertexAxioms_field_neg]
    simp
  change (((0 : Derivation K K K).formalVertexAxioms.field a)[[-2]]) b = 0
  rw [hneg2, LinearMap.zero_apply]

/-- In a CFT-type VOA of nonzero central charge, the conformal class $[\omega]$ does not vanish in
$R_V$, i.e. $\omega \notin C_2(V)$. -/
theorem IsCFTType.conformalVec_not_mem_c2Submodule {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : VertexOperatorAlgebra K V} (hCFT : A.IsCFTType)
    (hc : A.centralCharge ≠ 0) : A.conformalVec ∉ c2Submodule A.va := by
  intro hω
  let P₂ : V →ₗ[K] V := weightLift A fun m ↦ if m = 2 then (A.weight m).subtype else 0
  have hP₂_mem : ∀ a b : V, P₂ (((A.va.field a)[[-2]]) b) ∈ (A.weight 1).map A.va.translation :=
    weight_induction₂ A (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun u v b hu hv ↦ by simpa [map_add] using Submodule.add_mem _ hu hv)
      (fun a u v hu hv ↦ by simpa [map_add] using Submodule.add_mem _ hu hv)
      fun {m n a b} ha hb ↦ by
        by_cases hm : m < 0
        · rw [(A.isCFTType_iff.mp hCFT).1 m hm, Submodule.mem_bot] at ha
          simp [ha]
        · by_cases hn : n < 0
          · rw [(A.isCFTType_iff.mp hCFT).1 n hn, Submodule.mem_bot] at hb
            simp [hb]
          · have hwt : ((A.va.field a)[[-2]]) b ∈ A.weight (m + n + 1) := by
              rw [show m + n + 1 = m + n - (-2 : ℤ) - 1 by omega]
              exact A.ncoeff_mem_weight (-2) ha hb
            by_cases hsum : m + n + 1 = 2
            · have hmn : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) := by omega
              rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
                  (hCFT.weight_zero_eq_span_vacuum ▸ ha)
                rw [← hr, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
                  A.va.ncoeff_field_vacuum_of_ne (by decide), LinearMap.zero_apply, smul_zero,
                  map_zero]
                exact Submodule.zero_mem _
              · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
                  (hCFT.weight_zero_eq_span_vacuum ▸ hb)
                have hprod : ((A.va.field a)[[-2]]) b = A.va.translation (r • a) := by
                  rw [← hr, map_smul, map_smul, ← A.va.translation_apply]
                have htr_mem : A.va.translation (r • a) ∈ A.weight (1 + 1) :=
                  A.translation_mem_weight ((A.weight 1).smul_mem r ha)
                rw [hprod, weightLift_of_mem A _ htr_mem]
                simp only [show (1 + 1 : ℤ) = 2 by decide, ↓reduceIte, Submodule.coe_subtype]
                exact Submodule.mem_map_of_mem ((A.weight 1).smul_mem r ha)
            · rw [weightLift_of_mem A _ hwt, ite_eq_right_iff.mpr fun h ↦ absurd h hsum,
                LinearMap.zero_apply]
              exact Submodule.zero_mem _
  have hP₂_c2 : P₂ A.conformalVec ∈ (A.weight 1).map A.va.translation := by
    have hx_mem : ∀ x ∈ c2Submodule A.va, P₂ x ∈ (A.weight 1).map A.va.translation := by
      intro x hx
      change x ∈ Submodule.span K { x : V | ∃ a b : V, ((A.va.field a)[[-2]]) b = x } at hx
      induction hx using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨a, b, rfl⟩; exact hP₂_mem a b
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
    exact hx_mem A.conformalVec hω
  have hP₂_self : P₂ A.conformalVec = A.conformalVec := by
    rw [weightLift_of_mem A _ A.conformalVec_mem_weight_two]
    simp
  rw [hP₂_self] at hP₂_c2
  rcases hP₂_c2 with ⟨u, hu, huω⟩
  have hL1_ω : A.L 1 A.conformalVec = 0 := by
    rw [A.L_apply]; exact A.isConformal.ncoeff_two_apply_self
  have hlie := LinearMap.congr_fun (A.lie_L 1 (-1)) u
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, add_neg_cancel, ↓reduceIte,
    sub_neg_eq_add, show (1 : ℤ) + 1 = 2 by decide, Int.cast_one, one_pow, sub_self, zero_div,
    zero_mul, zero_smul, add_zero, LinearMap.smul_apply] at hlie
  have hL1u_wt0 : A.L 1 u ∈ A.weight 0 := by
    simpa using A.L_mem_weight 1 hu
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hCFT.weight_zero_eq_span_vacuum ▸ hL1u_wt0)
  have hT_L1u : A.va.translation (A.L 1 u) = 0 := by
    rw [← hs, map_smul, A.va.translation_vacuum, smul_zero]
  have hu_zero : (2 : K) • u = 0 := by
    have hL0u : A.L 0 u = u := by simpa using A.L_zero_apply_of_mem hu
    rw [A.L_neg_one, huω, hL1_ω, hT_L1u, sub_zero, hL0u] at hlie
    rw [← Int.cast_smul_eq_zsmul K, Int.cast_ofNat] at hlie
    exact hlie.symm
  have hu0 : u = 0 := (smul_eq_zero.mp hu_zero).resolve_left two_ne_zero
  have hω0 : A.conformalVec = 0 := by rw [← huω, hu0, map_zero]
  have hL2_ω : A.L 2 A.conformalVec = (A.centralCharge / 2) • A.va.vacuum := by
    rw [A.L_apply]; exact A.isConformal.ncoeff_three_apply_self_field
  have hL2_zero : A.L 2 A.conformalVec = 0 := by rw [hω0, map_zero]
  rw [hL2_zero] at hL2_ω
  rcases smul_eq_zero.mp hL2_ω.symm with hc2 | hvac
  · exact hc (div_eq_zero_iff.mp hc2 |>.resolve_right two_ne_zero)
  · exact vacuum_ne_zero_of_isCFTType hCFT hvac

/-- In a CFT-type VOA of nonzero central charge, the $L_0$-derivation `c2L0 A` is nonzero. -/
theorem IsCFTType.c2L0_ne_zero {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] {A : VertexOperatorAlgebra K V} (hCFT : A.IsCFTType)
    (hc : A.centralCharge ≠ 0) : c2L0 A ≠ 0 := by
  intro h0
  have h1 : c2L0 A (c2Mk A A.conformalVec) = 0 := by rw [h0, zero_apply]
  rw [c2L0_mk, A.L_zero_apply_of_mem A.conformalVec_mem_weight_two, map_smul,
    Int.cast_ofNat] at h1
  exact hCFT.conformalVec_not_mem_c2Submodule hc
    ((c2Mk_eq_zero_iff A).mp ((smul_eq_zero.mp h1).resolve_left two_ne_zero))

/-- The rank-$1$ rational Heisenberg VOA has nonzero $L_0$-derivation on its $C_2$-algebra. -/
theorem ratHeisenbergVOA_one_c2L0_ne_zero : c2L0 (ratHeisenbergVOA 1) ≠ 0 :=
  (ratHeisenbergVOA_centralCharge_and_cft 1).2.c2L0_ne_zero
    (by rw [(ratHeisenbergVOA_centralCharge_and_cft 1).1]; simp)

end NonDegenerateWitnesses

end VertexOperatorAlgebra
