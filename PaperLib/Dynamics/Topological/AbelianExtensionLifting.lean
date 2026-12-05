module

public import PaperLib.Dynamics.Topological.AbelianPeriodicDensity

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Cocycle Lifting of Periodic-Point Density Across Abelian Extensions

This module develops the abelian extension lifting theorem needed for the Kitchens--Schmidt
periodic-point density theorem (Kitchens--Schmidt 1989, Corollary 7.4; Schmidt 1995,
Theorem 5.7), proved unconditionally under standard Lean axioms:

1. **$M$-th power actions (`PowAction`)**: passing from a $\mathbb{Z}^d$-action to $g \mapsto g^M$
   preserves uniform expansivity and finite generation of the Pontryagin dual, and periodic points
   for the $M$-th power action are periodic for the original action.
2. **Finite-exponent abelian twist**: any $1$-cocycle $c : \mathbb{Z}^d \to A$ into a compact
   Hausdorff abelian group $A$ with finitely generated $R_d$-dual and $c(g)^K = 1$ admits a
   point $a \in A$ fixed by the twisted action on a finite-index subgroup $H \le \mathbb{Z}^d$.
3. **Abelian cocycle lifting**: periodic-point density lifts across any extension
   $1 \to A \to X \to Q \to 1$ of compact Hausdorff $\mathbb{Z}^d$-groups whose kernel $A$ is
   closed, normal, abelian, and uniformly expansive, by splitting via the characteristic divisible
   subgroup $B = \{a^D \mid a \in A\}$ and applying the Nakayama determinant trick.

## Main definitions

- `PaperLib.Dynamics.Topological.PowAction`: wrapper equipping `X` with the $M$-th power
  $\mathbb{Z}^d$-action $g \bullet_M x = g^M \cdot x$.

## Main results

- `PaperLib.Dynamics.Topological.PowAction.isPeriodicPt_of_powAction`
- `PaperLib.Dynamics.Topological.PowAction.isUniformlyExpansive_powAction`
- `PaperLib.Dynamics.Topological.PowAction.module_finite_dualChar_powAction`
- `PaperLib.Dynamics.Topological.dense_periodicPts_zd_of_quotient_abelian_expansive`

## References

- B. Kitchens and K. Schmidt, *Automorphisms of compact groups*, Ergodic Theory Dynam. Systems
  **9** (1989), no. 4, 691--735, Corollary 7.4, DOI: `10.1017/s0143385700005290`.
- K. Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995, Theorem 5.7, DOI: `10.1007/978-3-0348-0277-2`.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators Pointwise Uniformity

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: $M$-th Power Actions -/

/-- Wrapper equipping `X` with the $M$-th power $\mathbb{Z}^d$-action
$g \bullet_M x = g^M \cdot x$. -/
@[ext]
structure PowAction (d M : ℕ) (X : Type*) : Type _ where
  /-- Wrap a point of `X` into `PowAction d M X`. -/
  of ::
  /-- Unwrap a point of `PowAction d M X` to `X`. -/
  val : X

namespace PowAction

variable {d M : ℕ} {X : Type*}

@[simp] lemma val_of (x : X) : val (of (d := d) (M := M) x) = x := rfl

@[simp] lemma of_val (x : PowAction d M X) : of x.val = x := rfl

/-- The underlying equivalence `PowAction d M X ≃ X`. -/
def equiv : PowAction d M X ≃ X where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

instance instGroup [Group X] : Group (PowAction d M X) where
  one := of 1
  mul x y := of (x.val * y.val)
  inv x := of x.val⁻¹
  div x y := of (x.val / y.val)
  npow n x := of (x.val ^ n)
  zpow n x := of (x.val ^ n)
  mul_assoc a b c := PowAction.ext (mul_assoc _ _ _)
  one_mul a := PowAction.ext (one_mul _)
  mul_one a := PowAction.ext (mul_one _)
  inv_mul_cancel a := PowAction.ext (inv_mul_cancel _)
  div_eq_mul_inv a b := PowAction.ext (div_eq_mul_inv _ _)
  npow_zero a := PowAction.ext (pow_zero _)
  npow_succ n a := PowAction.ext (by
    change a.val ^ (n + 1) = a.val ^ n * a.val; rw [pow_succ])
  zpow_zero' a := PowAction.ext (zpow_zero _)
  zpow_succ' n a := PowAction.ext (by
    change a.val ^ ((n : ℤ) + 1) = a.val ^ (n : ℤ) * a.val; rw [zpow_add, zpow_one])
  zpow_neg' n a := PowAction.ext (by
    change a.val ^ Int.negSucc n = (a.val ^ (n.succ : ℤ))⁻¹
    rw [zpow_natCast]
    exact zpow_negSucc a.val n)

instance instCommGroup [CommGroup X] : CommGroup (PowAction d M X) :=
  { instGroup with
    mul_comm := fun a b ↦ PowAction.ext (by
      change a.val * b.val = b.val * a.val; exact mul_comm a.val b.val) }

instance instTopologicalSpace [TopologicalSpace X] : TopologicalSpace (PowAction d M X) :=
  TopologicalSpace.induced val inferInstance

instance instUniformSpace [UniformSpace X] : UniformSpace (PowAction d M X) :=
  UniformSpace.comap val inferInstance

/-- Homeomorphism `PowAction d M X ≃ₜ X`. -/
def homeomorph [TopologicalSpace X] : PowAction d M X ≃ₜ X where
  toEquiv := equiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] lemma val_one [Group X] : val (1 : PowAction d M X) = 1 := by
  change (of (1 : X)).val = 1; rfl

@[simp] lemma val_mul [Group X] (x y : PowAction d M X) : val (x * y) = val x * val y := by
  change (of (x.val * y.val)).val = x.val * y.val; rfl

@[simp] lemma val_inv [Group X] (x : PowAction d M X) : val x⁻¹ = (val x)⁻¹ := by
  change (of x.val⁻¹).val = x.val⁻¹; rfl

@[simp] lemma val_pow [Group X] (x : PowAction d M X) (n : ℕ) : val (x ^ n) = val x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, val_mul, ih]

@[simp] lemma val_zpow [Group X] (x : PowAction d M X) (n : ℤ) : val (x ^ n) = val x ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add, zpow_one, zpow_add, zpow_one, val_mul, ih]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, val_mul, val_inv, ih]

private lemma dual_zpow_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual G) (n : ℤ) (x : G) : (χ ^ n) x = (χ x) ^ n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, zpow_add_one, PontryaginDual.mul_apply, ih]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, PontryaginDual.mul_apply, PontryaginDual.inv_apply, ih]

/-- Topological group isomorphism `PowAction d M X ≃ₜ* X`. -/
def continuousMulEquiv [Group X] [TopologicalSpace X] : PowAction d M X ≃ₜ* X where
  toEquiv := equiv
  map_mul' _ _ := val_mul _ _
  continuous_toFun := homeomorph.continuous
  continuous_invFun := homeomorph.symm.continuous

instance instIsTopologicalGroup [Group X] [TopologicalSpace X] [IsTopologicalGroup X] :
    IsTopologicalGroup (PowAction d M X) where
  continuous_mul := continuous_induced_rng.mpr
    ((continuous_induced_dom.comp continuous_fst).mul
      (continuous_induced_dom.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr (by
    change Continuous (fun x : PowAction d M X ↦ (val x)⁻¹)
    exact continuous_induced_dom.inv)

instance instCompactSpace [TopologicalSpace X] [CompactSpace X] :
    CompactSpace (PowAction d M X) :=
  homeomorph.symm.compactSpace

instance instT2Space [TopologicalSpace X] [T2Space X] :
    T2Space (PowAction d M X) :=
  T2Space.of_injective_continuous (f := val) (fun _ _ h ↦ PowAction.ext h) continuous_induced_dom

instance instMulDistribMulAction [Group X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X] :
    MulDistribMulAction (Multiplicative (Fin d → ℤ)) (PowAction d M X) where
  smul g x := of ((g ^ M) • x.val)
  one_smul x := PowAction.ext (by change (1 ^ M) • x.val = x.val; simp)
  mul_smul g₁ g₂ x := PowAction.ext (by
    change ((g₁ * g₂) ^ M) • x.val = (g₁ ^ M) • ((g₂ ^ M) • x.val)
    rw [mul_pow, mul_smul])
  smul_mul g x y := PowAction.ext (by
    change (g ^ M) • (x.val * y.val) = (g ^ M) • x.val * (g ^ M) • y.val
    exact smul_mul' (g ^ M) x.val y.val)
  smul_one g := PowAction.ext (by
    change (g ^ M) • (1 : X) = 1
    exact smul_one (g ^ M))

@[simp] lemma val_smul [Group X] [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    (g : Multiplicative (Fin d → ℤ)) (x : PowAction d M X) :
    val (g • x) = (g ^ M) • val x := by
  change (of ((g ^ M) • x.val)).val = (g ^ M) • x.val; rfl

instance instContinuousConstSMul [Group X] [TopologicalSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X] :
    ContinuousConstSMul (Multiplicative (Fin d → ℤ)) (PowAction d M X) where
  continuous_const_smul g := continuous_induced_rng.mpr (by
    change Continuous (fun x : PowAction d M X ↦ (g ^ M) • val x)
    exact (continuous_const_smul (g ^ M)).comp continuous_induced_dom)

/-- Periodic points for the $M$-th power action ($M \ge 1$) are periodic for the original action. -/
theorem isPeriodicPt_of_powAction [Group X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X] (hM : 0 < M) {x : X}
    (hx : Dynamics.IsPeriodicPt (Multiplicative (Fin d → ℤ)) (of (d := d) (M := M) x)) :
    Dynamics.IsPeriodicPt (Multiplicative (Fin d → ℤ)) x := by
  rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hx ⊢
  obtain ⟨H, hH, hfix⟩ := hx
  let N : ℕ := H.index
  have hN_pos : 0 < N := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨powSubgroup d (M * N), finiteIndex_powSubgroup d (M * N) (Nat.mul_pos hM hN_pos),
    fun g hg ↦ ?_⟩
  let g₁ : Multiplicative (Fin d → ℤ) :=
    Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd g i / ((M * N : ℕ) : ℤ)
  have hg_eq : g = (g₁ ^ N) ^ M := by
    apply Multiplicative.toAdd.injective
    ext i
    rw [toAdd_pow, toAdd_pow, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
      toAdd_ofAdd, ← mul_assoc, ← Nat.cast_mul, mul_comm,
      Int.ediv_mul_cancel (mem_powSubgroup.mp hg i)]
  have hg₁N : g₁ ^ N ∈ H := by
    have : (QuotientGroup.mk g₁ : Multiplicative (Fin d → ℤ) ⧸ H) ^ N = 1 := by
      have : Finite (Multiplicative (Fin d → ℤ) ⧸ H) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hH
      let _ := Fintype.ofFinite (Multiplicative (Fin d → ℤ) ⧸ H)
      have hcard : Fintype.card (Multiplicative (Fin d → ℤ) ⧸ H) = N := by
        rw [← Nat.card_eq_fintype_card]; rfl
      rw [← hcard]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
    exact this
  rw [hg_eq]
  simpa only [val_smul, val_of] using congrArg val (hfix (g₁ ^ N) hg₁N)

/-- Uniform expansivity transfers to the $M$-th power action ($M \ge 1$). -/
theorem isUniformlyExpansive_powAction [Group X] [UniformSpace X] [CompactSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X] (hM : 0 < M)
    (hexp : Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X) :
    Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) (PowAction d M X) := by
  obtain ⟨U, hU, hsep⟩ := hexp
  let rep : (Fin d → Fin M) → Multiplicative (Fin d → ℤ) :=
    fun r ↦ Multiplicative.ofAdd fun i ↦ (r i : ℤ)
  let W : Set (PowAction d M X × PowAction d M X) :=
    ⋂ r : Fin d → Fin M, (fun p : PowAction d M X × PowAction d M X ↦
      (rep r • p.1.val, rep r • p.2.val)) ⁻¹' U
  have hW : W ∈ 𝓤 (PowAction d M X) := by
    refine Filter.iInter_mem.mpr fun r ↦ ?_
    have huc : UniformContinuous (fun x : PowAction d M X ↦ rep r • x.val) :=
      CompactSpace.uniformContinuous_of_continuous
        ((continuous_const_smul (rep r)).comp homeomorph.continuous)
    exact huc hU
  refine ⟨W, hW, fun x y hxy ↦ PowAction.ext (hsep x.val y.val fun g ↦ ?_)⟩
  let q : Multiplicative (Fin d → ℤ) :=
    Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd g i / (M : ℤ)
  let r : Fin d → Fin M := fun i ↦
    ⟨(Multiplicative.toAdd g i % (M : ℤ)).toNat, by
      have hlt := Int.emod_lt_of_pos (Multiplicative.toAdd g i) (Int.natCast_pos.mpr hM)
      have hnn := Int.emod_nonneg (Multiplicative.toAdd g i) (Int.natCast_ne_zero.mpr hM.ne')
      omega⟩
  have hg : g = rep r * q ^ M := by
    apply Multiplicative.toAdd.injective
    ext i
    have hnn : 0 ≤ Multiplicative.toAdd g i % (M : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM.ne')
    have hmod : (((Multiplicative.toAdd g i % (M : ℤ)).toNat : ℕ) : ℤ) =
        Multiplicative.toAdd g i % (M : ℤ) := Int.toNat_of_nonneg hnn
    rw [toAdd_mul, toAdd_pow, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, toAdd_ofAdd,
      toAdd_ofAdd, show (r i : ℤ) = Multiplicative.toAdd g i % (M : ℤ) from hmod]
    have := Int.mul_ediv_add_emod (Multiplicative.toAdd g i) (M : ℤ)
    linarith
  rw [hg, mul_smul, mul_smul]
  have hmem := Set.mem_iInter.mp (hxy q) r
  simpa only [Set.mem_preimage, val_smul] using hmem

/-- Finite generation of the Pontryagin dual over $R_d$ transfers to the $M$-th power action
($M \ge 1$). -/
theorem module_finite_dualChar_powAction [CommGroup X] [TopologicalSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X] (hM : 0 < M)
    [Module.Finite (LaurentPolynomialZ d) (DualChar d X)] :
    Module.Finite (LaurentPolynomialZ d) (DualChar d (PowAction d M X)) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := LaurentPolynomialZ d) (M := DualChar d X)
  let pull : PontryaginDual X → PontryaginDual (PowAction d M X) := fun χ ↦
    { toFun := fun x ↦ χ x.val
      map_one' := by rw [val_one, map_one]
      map_mul' := fun a b ↦ by rw [val_mul, map_mul]
      continuous_toFun := χ.continuous.comp homeomorph.continuous }
  let push : PontryaginDual (PowAction d M X) → PontryaginDual X := fun χ ↦
    { toFun := fun x ↦ χ (of x)
      map_one' := by
        have h1 : of (d := d) (M := M) (1 : X) = 1 := PowAction.ext val_one.symm
        rw [h1, map_one]
      map_mul' := fun a b ↦ by
        have hm : of (d := d) (M := M) (a * b) = of a * of b :=
          PowAction.ext (by rw [val_mul, val_of, val_of, val_of])
        rw [hm, map_mul]
      continuous_toFun := χ.continuous.comp homeomorph.symm.continuous }
  let shifts : Finset (Fin d → Fin M) := Finset.univ
  let gen : Finset (DualChar d (PowAction d M X)) :=
    (shifts ×ˢ s).image fun p ↦
      DualChar.ofChar (pull (PontryaginDual.laurentDualMul
        (LaurentPolynomialZ.uMonomial d fun i ↦ (p.1 i : ℤ)) (DualChar.toChar p.2)))
  refine ⟨⟨gen, eq_top_iff.mpr fun η _ ↦ ?_⟩⟩
  have hη : DualChar.ofChar (d := d) (push (DualChar.toChar η)) ∈
      Submodule.span (LaurentPolynomialZ d) (s : Set (DualChar d X)) := hs ▸ Submodule.mem_top
  rw [Submodule.mem_span_set] at hη
  obtain ⟨f, hf_supp, hfeq⟩ := hη
  have hchar_eq : push (DualChar.toChar η) =
      ∏ χ ∈ f.support, PontryaginDual.laurentDualMul (f χ) (DualChar.toChar χ) := by
    have := congrArg DualChar.toChar hfeq.symm
    rw [DualChar.toChar_ofChar] at this
    refine this.trans ?_
    change DualChar.toChar (∑ χ ∈ f.support, f χ • χ) = _
    clear this hfeq
    induction f.support using Finset.induction_on with
    | empty => exact DualChar.toChar_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, DualChar.toChar_add,
        DualChar.toChar_smul, ih]
  have hmon_mem : ∀ (χ : DualChar d X) (hχ : χ ∈ s) (m : Fin d → ℤ) (c : ℤ),
      DualChar.ofChar (d := d) (X := PowAction d M X)
        (pull (PontryaginDual.laurentDualMul
          (LaurentPolynomialZ.monomialZ d m c) (DualChar.toChar χ))) ∈
      Submodule.span (LaurentPolynomialZ d) (gen : Set (DualChar d (PowAction d M X))) := by
    intro χ hχ m c
    let q : Fin d → ℤ := fun i ↦ m i / (M : ℤ)
    let r : Fin d → Fin M := fun i ↦
      ⟨(m i % (M : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos (m i) (Int.natCast_pos.mpr hM)
        have hnn := Int.emod_nonneg (m i) (Int.natCast_ne_zero.mpr hM.ne')
        omega⟩
    have hm_eq : m = (fun i ↦ (M : ℤ) * q i) + (fun i ↦ (r i : ℤ)) := by
      ext i
      have hnn : 0 ≤ m i % (M : ℤ) := Int.emod_nonneg (m i) (Int.natCast_ne_zero.mpr hM.ne')
      have hmod : (((m i % (M : ℤ)).toNat : ℕ) : ℤ) = m i % (M : ℤ) := Int.toNat_of_nonneg hnn
      simp only [Pi.add_apply, q, r, hmod]
      exact (Int.mul_ediv_add_emod (m i) (M : ℤ)).symm
    let base : DualChar d (PowAction d M X) :=
      DualChar.ofChar (pull (PontryaginDual.laurentDualMul
        (LaurentPolynomialZ.uMonomial d fun i ↦ (r i : ℤ)) (DualChar.toChar χ)))
    have hbase : base ∈ gen :=
      Finset.mem_image.mpr ⟨(r, χ), Finset.mem_product.mpr ⟨Finset.mem_univ r, hχ⟩, rfl⟩
    have heq : DualChar.ofChar (d := d) (X := PowAction d M X)
        (pull (PontryaginDual.laurentDualMul
          (LaurentPolynomialZ.monomialZ d m c) (DualChar.toChar χ))) =
        (LaurentPolynomialZ.monomialZ d q c) • base := by
      apply DualChar.toChar_injective
      rw [DualChar.toChar_ofChar, DualChar.toChar_smul, PontryaginDual.laurentDualMul_monomialZ,
        PontryaginDual.laurentDualMul_monomialZ]
      dsimp only [base]
      rw [DualChar.toChar_ofChar, PontryaginDual.laurentDualMul_uMonomial]
      apply PontryaginDual.ext; intro x
      change (PontryaginDual.precompSMul (Multiplicative.ofAdd m) (DualChar.toChar χ) ^ c) x.val =
        (PontryaginDual.precompSMul (Multiplicative.ofAdd q)
          (pull (PontryaginDual.precompSMul (Multiplicative.ofAdd fun i ↦ (r i : ℤ))
            (DualChar.toChar χ))) ^ c) x
      rw [PowAction.dual_zpow_apply, PowAction.dual_zpow_apply]
      congr 1
      have hpull_apply : ∀ (ψ : PontryaginDual X) (y : PowAction d M X),
          pull ψ y = ψ y.val := fun _ _ ↦ rfl
      rw [PontryaginDual.precompSMul_apply, PontryaginDual.precompSMul_apply,
        hpull_apply, PontryaginDual.precompSMul_apply, val_smul]
      rw [← mul_smul]
      congr 2
      apply Multiplicative.toAdd.injective
      ext i
      simp only [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply,
        Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul, hm_eq]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hbase)
  have hpoly_mem : ∀ (χ : DualChar d X) (hχ : χ ∈ s) (p : LaurentPolynomialZ d),
      DualChar.ofChar (d := d) (X := PowAction d M X)
        (pull (PontryaginDual.laurentDualMul p (DualChar.toChar χ))) ∈
      Submodule.span (LaurentPolynomialZ d) (gen : Set (DualChar d (PowAction d M X))) := by
    intro χ hχ p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [PontryaginDual.laurentDualMul_zero]
      have h1 : pull 1 = 1 := PontryaginDual.ext fun _ ↦ rfl
      rw [h1, DualChar.ofChar_one]
      exact Submodule.zero_mem _
    | add p₁ p₂ ih₁ ih₂ =>
      rw [PontryaginDual.laurentDualMul_add]
      have hmul : ∀ α β : PontryaginDual X, pull (α * β) = pull α * pull β :=
        fun _ _ ↦ PontryaginDual.ext fun _ ↦ rfl
      rw [hmul, DualChar.ofChar_mul]
      exact Submodule.add_mem _ ih₁ ih₂
    | single m c => exact hmon_mem χ hχ m c
  have hη_eq : η = ∑ χ ∈ f.support,
      DualChar.ofChar (d := d) (X := PowAction d M X)
        (pull (PontryaginDual.laurentDualMul (f χ) (DualChar.toChar χ))) := by
    apply DualChar.toChar_injective
    have hpull_push : pull (push (DualChar.toChar η)) = DualChar.toChar η :=
      PontryaginDual.ext fun _ ↦ rfl
    rw [← hpull_push, hchar_eq]
    clear hchar_eq hfeq hpull_push
    induction f.support using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, DualChar.toChar_zero]
      exact PontryaginDual.ext fun _ ↦ rfl
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, DualChar.toChar_add,
        DualChar.toChar_ofChar, ← ih]
      exact PontryaginDual.ext fun _ ↦ rfl
  rw [hη_eq]
  refine Submodule.sum_mem _ fun χ hχ ↦ hpoly_mem χ (Finset.mem_coe.mp (hf_supp hχ)) (f χ)

end PowAction

/-! ### Section 2: Finite-Exponent Abelian Twist & Nakayama Determinant Trick -/

section AbelianTwistAndNakayama

/-- Finite-exponent abelian twist construction: if $A$ is a compact Hausdorff abelian group with
finitely generated $R_d$-dual, and $c : \mathbb{Z}^d \to A$ is a $1$-cocycle with $c(g)^K = 1$
($K \ge 1$) for all $g \in \mathbb{Z}^d$, then there exists $a \in A$ and a finite-index subgroup
$H \le \mathbb{Z}^d$ such that $c(h) \cdot (h \cdot a) = a$ for all $h \in H$. -/
private theorem exists_cocycle_periodic_of_pow_eq_one {d K : ℕ} (hK : 0 < K)
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) A]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) A]
    [Module.Finite (LaurentPolynomialZ d) (DualChar d A)]
    (c : Multiplicative (Fin d → ℤ) → A)
    (hc_one : c 1 = 1)
    (hc_mul : ∀ g₁ g₂, c (g₁ * g₂) = c g₁ * g₁ • c g₂)
    (hc_pow : ∀ g, c g ^ K = 1) :
    ∃ (a : A) (H : Subgroup (Multiplicative (Fin d → ℤ))),
      H.FiniteIndex ∧ ∀ h ∈ H, c h * h • a = a := by
  classical
  have : NeZero K := ⟨hK.ne'⟩
  let W := A × Multiplicative (ZMod K)
  have hzmod_pow : ∀ (a : A), a ^ K = 1 →
      ∀ n₁ n₂ : ℕ, (n₁ : ZMod K) = (n₂ : ZMod K) → a ^ n₁ = a ^ n₂ := fun a ha n₁ n₂ heq ↦ by
    have hdvd : (K : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (n₂ : ℤ) (n₁ : ℤ) K).mp (by simpa using heq.symm)
    obtain ⟨q, hq⟩ := hdvd
    have h1 : a ^ (n₁ : ℤ) = a ^ (n₂ : ℤ) := by
      have hdiff : (n₁ : ℤ) = (n₂ : ℤ) + (K : ℤ) * q := by linarith
      rw [hdiff, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, ha, one_zpow, mul_one,
        ← zpow_natCast]
    simpa only [zpow_natCast] using h1
  let act : MulDistribMulAction (Multiplicative (Fin d → ℤ)) W :=
    { smul := fun g p ↦ (g • p.1 * c g ^ (Multiplicative.toAdd p.2).val, p.2)
      one_smul := fun p ↦ Prod.ext (by
        change (1 : Multiplicative (Fin d → ℤ)) • p.1 *
          c 1 ^ (Multiplicative.toAdd p.2).val = p.1
        rw [one_smul, hc_one, one_pow, mul_one]) rfl
      mul_smul := fun g₁ g₂ p ↦ Prod.ext (by
        change (g₁ * g₂) • p.1 * c (g₁ * g₂) ^ (Multiplicative.toAdd p.2).val =
          g₁ • (g₂ • p.1 * c g₂ ^ (Multiplicative.toAdd p.2).val) *
            c g₁ ^ (Multiplicative.toAdd p.2).val
        have hsp : g₁ • (c g₂ ^ (Multiplicative.toAdd p.2).val) =
            (g₁ • c g₂) ^ (Multiplicative.toAdd p.2).val :=
          map_pow (MulDistribMulAction.toMonoidHom A g₁) (c g₂) _
        rw [mul_smul, smul_mul', hsp, hc_mul, mul_pow]
        ac_rfl) rfl
      smul_one := fun g ↦ Prod.ext (by
        change g • (1 : A) * c g ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod K))).val = 1
        rw [smul_one, toAdd_one, ZMod.val_zero, pow_zero, mul_one]) rfl
      smul_mul := fun g p q ↦ Prod.ext (by
        change g • (p.1 * q.1) *
            c g ^ (Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2).val =
          (g • p.1 * c g ^ (Multiplicative.toAdd p.2).val) *
            (g • q.1 * c g ^ (Multiplicative.toAdd q.2).val)
        have hpow : c g ^ (Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2).val =
            c g ^ ((Multiplicative.toAdd p.2).val + (Multiplicative.toAdd q.2).val) :=
          hzmod_pow (c g) (hc_pow g) _ _ (by simp [ZMod.natCast_val])
        rw [hpow, pow_add, smul_mul']
        ac_rfl) rfl }
  let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) W := act
  have _ : ContinuousConstSMul (Multiplicative (Fin d → ℤ)) W :=
    ⟨fun g ↦ by
      change Continuous (fun p : W ↦ (g • p.1 * c g ^ (Multiplicative.toAdd p.2).val, p.2))
      have hc2 : Continuous (fun t : Multiplicative (ZMod K) ↦
          c g ^ (Multiplicative.toAdd t).val) := continuous_of_discreteTopology
      exact (((continuous_const_smul g).comp continuous_fst).mul
        (hc2.comp continuous_snd)).prodMk continuous_snd⟩
  have hfg_W : Module.Finite (LaurentPolynomialZ d) (DualChar d W) := by
    let res : DualChar d W →ₗ[LaurentPolynomialZ d] DualChar d A :=
      { toFun := fun η ↦ DualChar.ofChar
          { toFun := fun a ↦ DualChar.toChar η (a, 1)
            map_one' := map_one _
            map_mul' := fun a b ↦ by
              have hmul : (a * b, (1 : Multiplicative (ZMod K))) = (a, 1) * (b, 1) :=
                Prod.ext rfl (mul_one 1).symm
              rw [hmul, map_mul]
            continuous_toFun := (DualChar.toChar η).continuous.comp
              (continuous_id.prodMk continuous_const) }
        map_add' := fun η₁ η₂ ↦ DualChar.toChar_injective (PontryaginDual.ext fun _ ↦ rfl)
        map_smul' := fun f η ↦ DualChar.toChar_injective (PontryaginDual.ext fun a ↦ by
          dsimp only [RingHom.id_apply]
          let ηA : PontryaginDual A :=
            { toFun := fun x ↦ DualChar.toChar η (x, 1)
              map_one' := map_one (DualChar.toChar η)
              map_mul' := fun a₁ a₂ ↦ by
                have hmul : (a₁ * a₂, (1 : Multiplicative (ZMod K))) = (a₁, 1) * (a₂, 1) :=
                  Prod.ext rfl (mul_one 1).symm
                rw [hmul, map_mul]
              continuous_toFun := (DualChar.toChar η).continuous.comp
                (continuous_id.prodMk continuous_const) }
          change (PontryaginDual.laurentDualMul f (DualChar.toChar η)) (a, 1) =
            (PontryaginDual.laurentDualMul f ηA) a
          induction f using AddMonoidAlgebra.induction_linear with
          | zero =>
            change (PontryaginDual.laurentDualMul (0 : LaurentPolynomialZ d) (DualChar.toChar η))
                (a, 1) =
              (PontryaginDual.laurentDualMul (0 : LaurentPolynomialZ d) ηA) a
            simp only [PontryaginDual.laurentDualMul_zero, PontryaginDual.one_apply]
          | add f₁ f₂ ih₁ ih₂ =>
            change (PontryaginDual.laurentDualMul ((f₁ : LaurentPolynomialZ d) + f₂)
                (DualChar.toChar η)) (a, 1) =
              (PontryaginDual.laurentDualMul ((f₁ : LaurentPolynomialZ d) + f₂) ηA) a
            simp only [PontryaginDual.laurentDualMul_add, PontryaginDual.mul_apply, ih₁, ih₂]
          | single m n =>
            change (PontryaginDual.laurentDualMul (LaurentPolynomialZ.monomialZ d m n)
                (DualChar.toChar η)) (a, 1) =
              (PontryaginDual.laurentDualMul (LaurentPolynomialZ.monomialZ d m n) ηA) a
            rw [PontryaginDual.laurentDualMul_monomialZ, PontryaginDual.laurentDualMul_monomialZ,
              PowAction.dual_zpow_apply, PowAction.dual_zpow_apply,
              PontryaginDual.precompSMul_apply, PontryaginDual.precompSMul_apply]
            have hact : (Multiplicative.ofAdd m)⁻¹ • (a, (1 : Multiplicative (ZMod K))) =
                ((Multiplicative.ofAdd m)⁻¹ • a, 1) := Prod.ext (by
              change (Multiplicative.ofAdd m)⁻¹ • a *
                c _ ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod K))).val = _
              rw [toAdd_one, ZMod.val_zero, pow_zero, mul_one]) rfl
            rw [hact]; rfl) }
    have hker_fin : Finite (LinearMap.ker res) := by
      let toZMod : LinearMap.ker res → PontryaginDual (Multiplicative (ZMod K)) :=
        fun x ↦
          { toFun := fun t ↦ DualChar.toChar x.1 (1, t)
            map_one' := map_one (DualChar.toChar x.1)
            map_mul' := fun t₁ t₂ ↦ by
              have hmul : ((1 : A), t₁ * t₂) = (1, t₁) * (1, t₂) :=
                Prod.ext (mul_one 1).symm rfl
              rw [hmul, map_mul]
            continuous_toFun := continuous_of_discreteTopology }
      have htoZMod_apply : ∀ (x : LinearMap.ker res) (t : Multiplicative (ZMod K)),
          toZMod x t = DualChar.toChar x.1 (1, t) := fun _ _ ↦ rfl
      have hinj : Function.Injective toZMod := by
        intro x₁ x₂ heq
        refine Subtype.ext (DualChar.toChar_injective (PontryaginDual.ext fun p ↦ ?_))
        have h1a : DualChar.toChar x₁.1 (p.1, 1) = 1 :=
          congrArg (fun c : DualChar d A ↦ DualChar.toChar c p.1) x₁.2
        have h2a : DualChar.toChar x₂.1 (p.1, 1) = 1 :=
          congrArg (fun c : DualChar d A ↦ DualChar.toChar c p.1) x₂.2
        have ht : DualChar.toChar x₁.1 (1, p.2) = DualChar.toChar x₂.1 (1, p.2) := by
          have h := congrArg (fun γ : PontryaginDual (Multiplicative (ZMod K)) ↦ γ p.2) heq
          simpa only [htoZMod_apply] using h
        have hsplit : p = (p.1, (1 : Multiplicative (ZMod K))) * (1, p.2) :=
          Prod.ext (mul_one p.1).symm (one_mul p.2).symm
        rw [hsplit, map_mul, map_mul, h1a, h2a, one_mul, one_mul, ht]
      have hfin_dual : Finite (PontryaginDual (Multiplicative (ZMod K))) := by
        let roots := {z : Circle // z ^ K = 1}
        have hroots_fin : Finite roots := by
          let embed : roots → {z : ℂ // z ^ K = 1} := fun z ↦ ⟨(z.1 : ℂ), by
            rw [← Circle.coe_pow, z.2, Circle.coe_one]⟩
          have hinj_e : Function.Injective embed := fun a b h ↦
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : {z : ℂ // z ^ K = 1} → ℂ) h))
          have hfin_c : Finite {z : ℂ // z ^ K = 1} := by
            have hpoly : (Polynomial.X ^ K - 1 : Polynomial ℂ) ≠ 0 := by
              intro h0
              have hcoeff : (Polynomial.X ^ K - 1 : Polynomial ℂ).coeff K = 1 := by
                simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hK.ne']
              rw [h0, Polynomial.coeff_zero] at hcoeff
              exact zero_ne_one hcoeff
            have hsub : {z : ℂ | z ^ K = 1} ⊆
                (Polynomial.X ^ K - 1 : Polynomial ℂ).roots.toFinset :=
              fun z hz ↦ by
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly,
                  Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                  Polynomial.eval_one, hz, sub_self]
            exact ((Polynomial.X ^ K - 1 : Polynomial ℂ).roots.toFinset.finite_toSet.subset
              hsub).to_subtype
          exact Finite.of_injective embed hinj_e
        let evalMap : PontryaginDual (Multiplicative (ZMod K)) →
            (Multiplicative (ZMod K) → roots) :=
          fun γ t ↦ ⟨γ t, by
            rw [← map_pow]
            have htK : t ^ K = 1 := by
              apply Multiplicative.toAdd.injective
              rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
            rw [htK, map_one]⟩
        have hinj_ev : Function.Injective evalMap := fun γ₁ γ₂ h ↦
          PontryaginDual.ext fun t ↦ congrArg Subtype.val (congrFun h t)
        exact Finite.of_injective evalMap hinj_ev
      exact Finite.of_injective toZMod hinj
    have hnoeth : IsNoetherianRing (LaurentPolynomialZ d) := LaurentPolynomialZ.isNoetherianRing d
    have _ : Module.Finite (LaurentPolynomialZ d) (LinearMap.ker res) :=
      Module.Finite.of_finite
    have _ : Module.Finite (LaurentPolynomialZ d) (LinearMap.range res) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have _ : Module.Finite (LaurentPolynomialZ d) (DualChar d W ⧸ LinearMap.ker res) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange res).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker res)
  have hdense := dense_periodicPts_zd_of_fg_dual d W
  let U : Set W := Set.univ ×ˢ {Multiplicative.ofAdd (1 : ZMod K)}
  have hU_open : IsOpen U := isOpen_univ.prod (isOpen_discrete _)
  have hU_ne : U.Nonempty := ⟨(1, Multiplicative.ofAdd (1 : ZMod K)), trivial, rfl⟩
  obtain ⟨⟨a, t⟩, ⟨_, ht⟩, hper⟩ := (dense_iff_inter_open.mp hdense) U hU_open hU_ne
  change t = Multiplicative.ofAdd (1 : ZMod K) at ht
  subst ht
  rw [Dynamics.mem_periodicPts, Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hper
  obtain ⟨H, hH, hfix⟩ := hper
  refine ⟨a, H, hH, fun h hh ↦ ?_⟩
  have h1 := congrArg Prod.fst (hfix h hh)
  change h • a * c h ^ (1 : ZMod K).val = a at h1
  have hpow1 : c h ^ (1 : ZMod K).val = c h := by
    have := hzmod_pow (c h) (hc_pow h) (1 : ZMod K).val 1 (by simp [ZMod.natCast_val])
    simpa using this
  rw [hpow1, mul_comm] at h1
  exact h1

/-- Nakayama determinant trick over any commutative ring: if $M$ is a finitely generated $R$-module,
$I \triangleleft R$, and $r \cdot M \subseteq I \cdot M$, then there exists $f \in R$ and
$s \in \mathbb{N}$ such that $f - r^s \in I$ and $f \cdot M = 0$. -/
private lemma exists_annihilator_sub_pow_mem {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (I : Ideal R) (r : R)
    (hr : ∀ x : M, r • x ∈ I • (⊤ : Submodule R M)) :
    ∃ (f : R) (s : ℕ), f - r ^ s ∈ I ∧ ∀ x : M, f • x = 0 := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  let n : ℕ := S.card
  let e : Fin n ≃ S := S.equivFin.symm
  let v : Fin n → M := fun i ↦ (e i).1
  have hv_span : Submodule.span R (Set.range v) = ⊤ := by
    rw [← hS]; congr 1; ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [v]⟩⟩
  have hrep : ∀ i : Fin n, ∃ b : Fin n → R, (∀ j, b j ∈ I) ∧ r • v i = ∑ j, b j • v j := by
    intro i
    have hi : r • v i ∈ I • Submodule.span R (Set.range v) := by rw [hv_span]; exact hr (v i)
    refine Submodule.smul_induction_on hi (fun a ha y hy ↦ ?_)
      (fun x₁ x₂ ⟨b₁, hb₁, h1⟩ ⟨b₂, hb₂, h2⟩ ↦ ?_)
    · rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
      obtain ⟨c, rfl⟩ := hy
      refine ⟨fun j ↦ a * c j, fun j ↦ I.mul_mem_right _ ha, ?_⟩
      rw [Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun _ ↦ zero_smul R _), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
    · exact ⟨fun j ↦ b₁ j + b₂ j, fun j ↦ I.add_mem (hb₁ j) (hb₂ j), by
        simp only [add_smul, Finset.sum_add_distrib, h1, h2]⟩
  let B : Matrix (Fin n) (Fin n) R := fun i j ↦ (hrep i).choose j
  have hB_mem : ∀ i j, B i j ∈ I := fun i j ↦ (hrep i).choose_spec.1 j
  have hB_eq : ∀ i, r • v i = ∑ j, B i j • v j := fun i ↦ (hrep i).choose_spec.2
  let A : Matrix (Fin n) (Fin n) R := Matrix.diagonal (fun _ ↦ r) - B
  have hAv : ∀ i, ∑ j, A i j • v j = 0 := fun i ↦ by
    simp only [A, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.diagonal_apply,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hB_eq i, sub_self]
  have hdet_v : ∀ k : Fin n, A.det • v k = 0 := fun k ↦ by
    have hmul : A.adjugate * A = A.det • (1 : Matrix (Fin n) (Fin n) R) := Matrix.adjugate_mul A
    have h1 : A.det • v k = ∑ j, (A.adjugate * A) k j • v j := by
      rw [hmul]
      simp [Matrix.one_apply, ite_smul]
    rw [h1]
    simp_rw [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hAv i, smul_zero]
  have hdet_all : ∀ x : M, A.det • x = 0 := fun x ↦ by
    have hx : x ∈ Submodule.span R (Set.range v) := hv_span ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun _ ↦ zero_smul R _), Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_comm, hdet_v k, smul_zero]
  refine ⟨A.det, n, ?_, hdet_all⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, RingHom.map_det]
  have hmapA : (Ideal.Quotient.mk I).mapMatrix A =
      Matrix.diagonal (fun _ : Fin n ↦ Ideal.Quotient.mk I r) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.sub_apply, map_sub,
      Matrix.diagonal_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hB_mem i j), sub_zero]
    split_ifs <;> simp
  rw [hmapA, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_self]

end AbelianTwistAndNakayama

/-! ### Section 3: Lifting Periodic-Point Density Across Abelian Expansive Extensions -/

section AbelianLifting

/-- Open-quotient lifting lemma: if periodic points are dense in $Y / K_0$, every periodic
coset $y K_0$ contains a periodic point $y a_0$, and periodic points are dense in $K_0$, then
periodic points are dense in $Y$. -/
theorem dense_periodicPts_of_quotient_and_coset_lift
    {d : ℕ} {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) Y]
    (K₀ : Subgroup Y) [K₀.Normal]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) (Y ⧸ K₀)]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) K₀]
    (hsub_smul : ∀ (g : Multiplicative (Fin d → ℤ)) (k : K₀), (g • k).1 = g • k.1)
    (hQ : Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) (Y ⧸ K₀)))
    (hcoset : ∀ y : Y,
      Dynamics.IsPeriodicPt (Multiplicative (Fin d → ℤ)) (QuotientGroup.mk y : Y ⧸ K₀) →
        ∃ a : K₀, Dynamics.IsPeriodicPt (Multiplicative (Fin d → ℤ)) (y * a.1))
    (hK₀_dense : Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) K₀)) :
    Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) Y) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x₀, hx₀⟩
  have hopen_q : IsOpen ((QuotientGroup.mk : Y → Y ⧸ K₀) '' U) :=
    QuotientGroup.isOpenMap_coe U hU
  obtain ⟨q, ⟨y, hyU, rfl⟩, hq_per⟩ :=
    (dense_iff_inter_open.mp hQ) _ hopen_q ⟨QuotientGroup.mk x₀, x₀, hx₀, rfl⟩
  obtain ⟨a₀, ha₀_per⟩ := hcoset y hq_per
  let V : Set K₀ := (fun k : K₀ ↦ (y * a₀.1) * k.1) ⁻¹' U
  have hV_open : IsOpen V :=
    hU.preimage (continuous_const.mul continuous_subtype_val)
  have hV_ne : V.Nonempty := ⟨a₀⁻¹, by
    change (y * a₀.1) * a₀.1⁻¹ ∈ U
    simpa using hyU⟩
  obtain ⟨k, hkV, hk_per⟩ := (dense_iff_inter_open.mp hK₀_dense) V hV_open hV_ne
  refine ⟨(y * a₀.1) * k.1, hkV, ?_⟩
  rw [Dynamics.mem_periodicPts] at hk_per ⊢
  rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at ha₀_per hk_per ⊢
  obtain ⟨H₁, hH₁, h1⟩ := ha₀_per
  obtain ⟨H₂, hH₂, h2⟩ := hk_per
  refine ⟨H₁ ⊓ H₂, inferInstance, fun g hg ↦ ?_⟩
  rw [smul_mul', h1 g hg.1, ← hsub_smul g k, h2 g hg.2]

/-- Lifting periodic-point density across a closed $\mathbb{Z}^d$-invariant abelian normal subgroup
$A \trianglelefteq X$ that is uniformly expansive (combining the finite-exponent quotient $A/B$
and the divisible kernel $B = D \cdot A$). -/
theorem dense_periodicPts_zd_of_quotient_abelian_expansive
    (d : ℕ) (X : Type*) [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (A : Subgroup X) [A.Normal] (hA_closed : IsClosed (A : Set X))
    (hA_inv : ∀ (g : Multiplicative (Fin d → ℤ)) (a : X), a ∈ A → g • a ∈ A)
    (hA_comm : ∀ a b : A, a * b = b * a)
    (hA_exp :
      let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) A :=
        { smul := fun g a ↦ ⟨g • a.1, hA_inv g a.1 a.2⟩
          one_smul := fun a ↦ Subtype.ext (one_smul _ a.1)
          mul_smul := fun g₁ g₂ a ↦ Subtype.ext (mul_smul g₁ g₂ a.1)
          smul_one := fun g ↦ Subtype.ext (smul_one g)
          smul_mul := fun g a b ↦ Subtype.ext (smul_mul' g a.1 b.1) }
      Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) A)
    (hQ_dense :
      let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) (X ⧸ A) :=
        { smul := fun g ↦ QuotientGroup.map A A
            { toFun := fun x ↦ g • x, map_one' := smul_one g, map_mul' := smul_mul' g }
            (fun a ha ↦ hA_inv g a ha)
          one_smul := fun q ↦ QuotientGroup.induction_on q fun x ↦
            congrArg QuotientGroup.mk (one_smul _ x)
          mul_smul := fun g₁ g₂ q ↦ QuotientGroup.induction_on q fun x ↦
            congrArg QuotientGroup.mk (mul_smul g₁ g₂ x)
          smul_one := fun g ↦ congrArg QuotientGroup.mk (smul_one g)
          smul_mul := fun g q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun x₁ ↦
            QuotientGroup.induction_on q₂ fun x₂ ↦
              congrArg QuotientGroup.mk (smul_mul' g x₁ x₂) }
      Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) (X ⧸ A))) :
    Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) X) := by
  classical
  let _ : CommGroup A := { Subgroup.toGroup A with mul_comm := hA_comm }
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA_closed.isCompact
  let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) A :=
    { smul := fun g a ↦ ⟨g • a.1, hA_inv g a.1 a.2⟩
      one_smul := fun a ↦ Subtype.ext (one_smul _ a.1)
      mul_smul := fun g₁ g₂ a ↦ Subtype.ext (mul_smul g₁ g₂ a.1)
      smul_one := fun g ↦ Subtype.ext (smul_one g)
      smul_mul := fun g a b ↦ Subtype.ext (smul_mul' g a.1 b.1) }
  have _ : ContinuousConstSMul (Multiplicative (Fin d → ℤ)) A :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) (X ⧸ A) :=
    { smul := fun g ↦ QuotientGroup.map A A
        { toFun := fun x ↦ g • x, map_one' := smul_one g, map_mul' := smul_mul' g }
        (fun a ha ↦ hA_inv g a ha)
      one_smul := fun q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (one_smul _ x)
      mul_smul := fun g₁ g₂ q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (mul_smul g₁ g₂ x)
      smul_one := fun g ↦ congrArg QuotientGroup.mk (smul_one g)
      smul_mul := fun g q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun x₁ ↦
        QuotientGroup.induction_on q₂ fun x₂ ↦
          congrArg QuotientGroup.mk (smul_mul' g x₁ x₂) }
  have hfg_A : Module.Finite (LaurentPolynomialZ d) (DualChar d A) :=
    fg_dual_of_isUniformlyExpansive d A hA_exp
  have hnoeth : IsNoetherianRing (LaurentPolynomialZ d) := LaurentPolynomialZ.isNoetherianRing d
  -- Step 1: Find D ≥ 1 killing the ℤ-torsion submodule of DualChar d A
  let T : Submodule (LaurentPolynomialZ d) (DualChar d A) :=
    { carrier := {χ | ∃ n : ℕ, 0 < n ∧ n • χ = 0}
      zero_mem' := ⟨1, Nat.one_pos, by simp⟩
      add_mem' := fun {a b} ⟨m, hm, hma⟩ ⟨n, hn, hnb⟩ ↦
        ⟨m * n, Nat.mul_pos hm hn, by
          rw [smul_add, mul_comm m n, mul_smul, hma, smul_zero, zero_add,
            mul_comm n m, mul_smul, hnb, smul_zero]⟩
      smul_mem' := fun f {a} ⟨m, hm, hma⟩ ↦
        ⟨m, hm, by rw [smul_comm, hma, smul_zero]⟩ }
  obtain ⟨sT, hsT⟩ := IsNoetherian.noetherian T
  have hsT_mem : ∀ x : sT, x.1 ∈ T := fun x ↦ hsT ▸ Submodule.subset_span x.2
  let ordOf : sT → ℕ := fun x ↦ (hsT_mem x).choose
  have hord_pos : ∀ x : sT, 0 < ordOf x := fun x ↦ (hsT_mem x).choose_spec.1
  have hord_zero : ∀ x : sT, ordOf x • x.1 = 0 := fun x ↦ (hsT_mem x).choose_spec.2
  let D : ℕ := ∏ x : sT, ordOf x
  have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ hord_pos x
  have hD_kill : ∀ χ ∈ T, D • χ = 0 := fun χ hχ ↦ by
    have hmem : χ ∈ Submodule.span (LaurentPolynomialZ d) (sT : Set (DualChar d A)) :=
      hsT.symm ▸ hχ
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨f, hf_supp, hfeq⟩ := hmem
    rw [← hfeq, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha_sT : a ∈ sT := Finset.mem_coe.mp (hf_supp ha)
    let a' : sT := ⟨a, ha_sT⟩
    have hdvd : ordOf a' ∣ D := Finset.dvd_prod_of_mem ordOf (Finset.mem_univ a')
    obtain ⟨q, hq⟩ := hdvd
    change D • (f a • a) = 0
    rw [hq, mul_comm (ordOf a') q, mul_smul, smul_comm (ordOf a') (f a), hord_zero a',
      smul_zero, smul_zero]
  -- Step 2: Characteristic subgroup B = {a ^ D | a ∈ A} ◁ X
  let powD : A →ₜ* A :=
    { toFun := fun a ↦ a ^ D
      map_one' := one_pow D
      map_mul' := fun a b ↦ mul_pow a b D
      continuous_toFun := continuous_pow D }
  let B_in_A : Subgroup A := powD.toMonoidHom.range
  let B : Subgroup X := B_in_A.map A.subtype
  have hB_le_A : B ≤ A := fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := hx; exact a.2
  have hB_normal : B.Normal := ⟨fun x hx g ↦ by
    obtain ⟨a, ⟨a₀, rfl⟩, rfl⟩ := hx
    have ha₀_conj : g * a₀.1 * g⁻¹ ∈ A := ‹A.Normal›.conj_mem _ a₀.2 g
    refine ⟨⟨g * (a₀.1 ^ D) * g⁻¹, ‹A.Normal›.conj_mem _ (A.pow_mem a₀.2 D) g⟩,
      ⟨⟨g * a₀.1 * g⁻¹, ha₀_conj⟩, Subtype.ext ?_⟩, rfl⟩
    change (g * a₀.1 * g⁻¹) ^ D = g * (a₀.1 ^ D) * g⁻¹
    exact conj_pow⟩
  have hB_closed : IsClosed (B : Set X) := by
    have hBrange : (B : Set X) = Set.range (Subtype.val ∘ powD) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨a, ⟨a₀, rfl⟩, rfl⟩; exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩; exact ⟨powD a₀, ⟨a₀, rfl⟩, rfl⟩
    rw [hBrange]
    exact (isCompact_range (continuous_subtype_val.comp powD.continuous)).isClosed
  have hB_inv : ∀ (g : Multiplicative (Fin d → ℤ)) (x : X), x ∈ B → g • x ∈ B := by
    intro g x hx
    obtain ⟨a, ⟨a₀, rfl⟩, rfl⟩ := hx
    refine ⟨⟨g • (a₀ ^ D).1, hA_inv g _ (a₀ ^ D).2⟩, ⟨g • a₀, ?_⟩, rfl⟩
    apply Subtype.ext
    change (g • a₀.1) ^ D = g • (a₀.1 ^ D)
    exact (map_pow (MulDistribMulAction.toMonoidHom X g) a₀.1 D).symm
  -- Divisibility of B: for any K > 0 and b ∈ B, ∃ a ∈ B, a ^ K = b
  have hB_div : ∀ (K : ℕ), 0 < K → ∀ b : B, ∃ a : B, a ^ K = b := by
    intro K hK
    let _ : CommGroup B :=
      { Subgroup.toGroup B with
        mul_comm := fun x y ↦ Subtype.ext (congrArg (Subtype.val : A → X)
          (hA_comm ⟨x.1, hB_le_A x.2⟩ ⟨y.1, hB_le_A y.2⟩)) }
    let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB_closed.isCompact
    let phiK : B →ₜ* B :=
      { toFun := fun x ↦ x ^ K
        map_one' := one_pow K
        map_mul' := fun x y ↦ mul_pow x y K
        continuous_toFun := continuous_pow K }
    let KB : Subgroup B := phiK.toMonoidHom.range
    have hKB_closed : IsClosed (KB : Set B) := (isCompact_range phiK.continuous).isClosed
    have hKB_top : KB = ⊤ := by
      by_contra hne
      obtain ⟨b₀, hb₀⟩ : ∃ b₀ : B, b₀ ∉ KB := by
        by_contra hall; push Not at hall
        exact hne (Subgroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
      have _ : T3Space (B ⧸ KB) := @QuotientGroup.instT3Space _ _ _ _ KB inferInstance hKB_closed
      obtain ⟨η, hη⟩ := PontryaginDual.exists_apply_ne_one
        (show (QuotientGroup.mk b₀ : B ⧸ KB) ≠ 1 from
          fun h ↦ hb₀ ((QuotientGroup.eq_one_iff b₀).mp h))
      let ψB : PontryaginDual B_in_A :=
        { toFun := fun b ↦ η (QuotientGroup.mk ⟨b.1.1, ⟨b.1, b.2, rfl⟩⟩)
          map_one' := map_one η
          map_mul' := fun x y ↦ by
            have hmul : (⟨(x * y).1.1, ⟨(x * y).1, (x * y).2, rfl⟩⟩ : B) =
                ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ * ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ := rfl
            rw [hmul, QuotientGroup.mk_mul, map_mul]
          continuous_toFun := η.continuous.comp (continuous_quot_mk.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)) }
      have hB_in_A_closed : IsClosed (B_in_A : Set A) := (isCompact_range powD.continuous).isClosed
      obtain ⟨χ, hχ⟩ := PontryaginDual.exists_restrict_eq_of_isClosed B_in_A hB_in_A_closed ψB
      have hχ_KD : (K * D) • DualChar.ofChar (d := d) χ = 0 := by
        apply DualChar.toChar_injective
        rw [DualChar.toChar_nsmul, DualChar.toChar_ofChar, DualChar.toChar_zero]
        ext a
        rw [PontryaginDual.pow_apply, PontryaginDual.one_apply, mul_comm K D, pow_mul]
        have haD : a ^ D ∈ B_in_A := ⟨a, rfl⟩
        have h1 := hχ ⟨a ^ D, haD⟩
        change χ (a ^ D) = η (QuotientGroup.mk ⟨(a ^ D).1, ⟨a ^ D, haD, rfl⟩⟩) at h1
        rw [← map_pow χ a D, h1, ← map_pow η, ← QuotientGroup.mk_pow]
        have hmemK : (⟨(a ^ D).1, ⟨a ^ D, haD, rfl⟩⟩ : B) ^ K ∈ KB :=
          ⟨⟨(a ^ D).1, ⟨a ^ D, haD, rfl⟩⟩, rfl⟩
        rw [(QuotientGroup.eq_one_iff _).mpr hmemK, map_one]
      have hχ_T : DualChar.ofChar (d := d) χ ∈ T := ⟨K * D, Nat.mul_pos hK hD_pos, hχ_KD⟩
      have hχ_D : D • DualChar.ofChar (d := d) χ = 0 := hD_kill _ hχ_T
      have hχ_D_eq : ∀ a : A, χ (a ^ D) = 1 := fun a ↦ by
        have h1 := congrArg (fun c : DualChar d A ↦ DualChar.toChar c a) hχ_D
        rw [DualChar.toChar_nsmul, DualChar.toChar_ofChar, DualChar.toChar_zero,
          PontryaginDual.pow_apply, PontryaginDual.one_apply] at h1
        rw [map_pow, h1]
      obtain ⟨a_b, ⟨a₀, ha₀⟩, hb_eq⟩ := b₀.2
      have hcontra : η (QuotientGroup.mk b₀) = 1 := by
        have h1 := hχ ⟨a_b, ⟨a₀, ha₀⟩⟩
        change χ a_b = η (QuotientGroup.mk ⟨a_b.1, ⟨a_b, ⟨a₀, ha₀⟩, rfl⟩⟩) at h1
        have hsub : (⟨a_b.1, ⟨a_b, ⟨a₀, ha₀⟩, rfl⟩⟩ : B) = b₀ := Subtype.ext hb_eq
        rw [hsub] at h1
        rw [← h1, ← ha₀]
        exact hχ_D_eq a₀
      exact hη hcontra
    intro b
    have hb : b ∈ KB := hKB_top ▸ Subgroup.mem_top b
    exact hb
  -- Step 3: Lift from X ⧸ A to X ⧸ B (kernel A ⧸ B has exponent D and fg dual)
  have _ : T3Space (X ⧸ B) := @QuotientGroup.instT3Space _ _ _ _ B hB_normal hB_closed
  let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) (X ⧸ B) :=
    { smul := fun g ↦ QuotientGroup.map B B
        { toFun := fun x ↦ g • x, map_one' := smul_one g, map_mul' := smul_mul' g }
        (fun a ha ↦ hB_inv g a ha)
      one_smul := fun q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (one_smul _ x)
      mul_smul := fun g₁ g₂ q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (mul_smul g₁ g₂ x)
      smul_one := fun g ↦ congrArg QuotientGroup.mk (smul_one g)
      smul_mul := fun g q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun x₁ ↦
        QuotientGroup.induction_on q₂ fun x₂ ↦
          congrArg QuotientGroup.mk (smul_mul' g x₁ x₂) }
  have _ : ContinuousConstSMul (Multiplicative (Fin d → ℤ)) (X ⧸ B) :=
    ⟨fun g ↦ (QuotientGroup.isQuotientMap_mk B).continuous_iff.mpr
      (continuous_quot_mk.comp (continuous_const_smul g))⟩
  let AB : Subgroup (X ⧸ B) := A.map (QuotientGroup.mk' B)
  have hAB_normal : AB.Normal := ⟨fun q hq g ↦ QuotientGroup.induction_on g fun x ↦ by
    obtain ⟨a, ha, rfl⟩ := hq
    exact ⟨x * a * x⁻¹, ‹A.Normal›.conj_mem _ ha x, rfl⟩⟩
  have hmkB_cont : Continuous (QuotientGroup.mk : X → X ⧸ B) := continuous_quot_mk
  have hAB_closed : IsClosed (AB : Set (X ⧸ B)) :=
    (hA_closed.isCompact.image hmkB_cont).isClosed
  have hAB_inv : ∀ (g : Multiplicative (Fin d → ℤ)) (q : X ⧸ B), q ∈ AB → g • q ∈ AB := by
    rintro g _ ⟨a, ha, rfl⟩
    exact ⟨g • a, hA_inv g a ha, rfl⟩
  let _ : CommGroup AB :=
    { Subgroup.toGroup AB with
      mul_comm := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ by
        obtain ⟨a₁, ha₁, rfl⟩ := hq₁
        obtain ⟨a₂, ha₂, rfl⟩ := hq₂
        refine Subtype.ext (congrArg QuotientGroup.mk (congrArg (Subtype.val : A → X)
          (hA_comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩))) }
  let _ : CompactSpace AB := isCompact_iff_compactSpace.mp hAB_closed.isCompact
  let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) AB :=
    { smul := fun g a ↦ ⟨g • a.1, hAB_inv g a.1 a.2⟩
      one_smul := fun a ↦ Subtype.ext (one_smul _ a.1)
      mul_smul := fun g₁ g₂ a ↦ Subtype.ext (mul_smul g₁ g₂ a.1)
      smul_one := fun g ↦ Subtype.ext (smul_one g)
      smul_mul := fun g a b ↦ Subtype.ext (smul_mul' g a.1 b.1) }
  have _ : ContinuousConstSMul (Multiplicative (Fin d → ℤ)) AB :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  have hfg_AB : Module.Finite (LaurentPolynomialZ d) (DualChar d AB) := by
    let projAB : A →ₜ* AB :=
      { toFun := fun a ↦ ⟨QuotientGroup.mk a.1, ⟨a.1, a.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk (hmkB_cont.comp continuous_subtype_val) _ }
    have hprojAB_surj : Function.Surjective projAB := fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ ⟨⟨a, ha⟩, rfl⟩
    let emb : DualChar d AB →ₗ[LaurentPolynomialZ d] DualChar d A :=
      { toFun := fun η ↦ DualChar.ofChar ((DualChar.toChar η).comp projAB)
        map_add' := fun _ _ ↦ DualChar.toChar_injective (PontryaginDual.ext fun _ ↦ rfl)
        map_smul' := fun f η ↦ DualChar.toChar_injective (PontryaginDual.ext fun a ↦ by
          dsimp only [RingHom.id_apply]
          let ηA : PontryaginDual A := (DualChar.toChar η).comp projAB
          change (PontryaginDual.laurentDualMul f (DualChar.toChar η)) (projAB a) =
            (PontryaginDual.laurentDualMul f ηA) a
          induction f using AddMonoidAlgebra.induction_linear with
          | zero =>
            change (PontryaginDual.laurentDualMul (0 : LaurentPolynomialZ d) (DualChar.toChar η))
                (projAB a) =
              (PontryaginDual.laurentDualMul (0 : LaurentPolynomialZ d) ηA) a
            simp only [PontryaginDual.laurentDualMul_zero, PontryaginDual.one_apply]
          | add f₁ f₂ ih₁ ih₂ =>
            change (PontryaginDual.laurentDualMul ((f₁ : LaurentPolynomialZ d) + f₂)
                (DualChar.toChar η)) (projAB a) =
              (PontryaginDual.laurentDualMul ((f₁ : LaurentPolynomialZ d) + f₂) ηA) a
            simp only [PontryaginDual.laurentDualMul_add, PontryaginDual.mul_apply, ih₁, ih₂]
          | single m n =>
            change (PontryaginDual.laurentDualMul (LaurentPolynomialZ.monomialZ d m n)
                (DualChar.toChar η)) (projAB a) =
              (PontryaginDual.laurentDualMul (LaurentPolynomialZ.monomialZ d m n) ηA) a
            rw [PontryaginDual.laurentDualMul_monomialZ, PontryaginDual.laurentDualMul_monomialZ,
              PowAction.dual_zpow_apply, PowAction.dual_zpow_apply,
              PontryaginDual.precompSMul_apply, PontryaginDual.precompSMul_apply]
            rfl) }
    have hemb_inj : Function.Injective emb := fun η₁ η₂ h ↦ by
      refine DualChar.toChar_injective (PontryaginDual.ext fun b ↦ ?_)
      obtain ⟨a, rfl⟩ := hprojAB_surj b
      exact congrArg (fun c : DualChar d A ↦ DualChar.toChar c a) h
    have _ : Module.Finite (LaurentPolynomialZ d) (LinearMap.range emb) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.equiv (LinearEquiv.ofInjective emb hemb_inj).symm
  have hAB_pow : ∀ a : AB, a ^ D = 1 := fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
    apply Subtype.ext
    change QuotientGroup.mk (a ^ D) = (1 : X ⧸ B)
    rw [QuotientGroup.eq_one_iff]
    exact ⟨⟨a ^ D, A.pow_mem ha D⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) ((X ⧸ B) ⧸ AB) :=
    { smul := fun g ↦ QuotientGroup.map AB AB
        { toFun := fun x ↦ g • x, map_one' := smul_one g, map_mul' := smul_mul' g }
        (fun a ha ↦ hAB_inv g a ha)
      one_smul := fun q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (one_smul _ x)
      mul_smul := fun g₁ g₂ q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (mul_smul g₁ g₂ x)
      smul_one := fun g ↦ congrArg QuotientGroup.mk (smul_one g)
      smul_mul := fun g q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun x₁ ↦
        QuotientGroup.induction_on q₂ fun x₂ ↦
          congrArg QuotientGroup.mk (smul_mul' g x₁ x₂) }
  have hQ_AB_dense :
      Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) ((X ⧸ B) ⧸ AB)) := by
    let e : (X ⧸ A) → ((X ⧸ B) ⧸ AB) :=
      QuotientGroup.lift A ((QuotientGroup.mk' AB).comp (QuotientGroup.mk' B))
        (fun a ha ↦ (QuotientGroup.eq_one_iff _).mpr ⟨a, ha, rfl⟩)
    have he_cont : Continuous e :=
      (QuotientGroup.isQuotientMap_mk A).continuous_iff.mpr
        (continuous_quot_mk.comp continuous_quot_mk)
    have he_surj : Function.Surjective e := fun q ↦ by
      obtain ⟨q', rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q'
      exact ⟨QuotientGroup.mk x, rfl⟩
    have he_equiv : Dynamics.IsEquivariant (Multiplicative (Fin d → ℤ)) e := fun g q ↦
      QuotientGroup.induction_on q fun _ ↦ rfl
    rw [dense_iff_inter_open]
    intro U hU ⟨q₀, hq₀⟩
    obtain ⟨p₀, rfl⟩ := he_surj q₀
    obtain ⟨p, hpU, hp_per⟩ :=
      (dense_iff_inter_open.mp hQ_dense) (e ⁻¹' U) (hU.preimage he_cont) ⟨p₀, hq₀⟩
    exact ⟨e p, hpU, hp_per.map he_equiv⟩
  have hXB_dense : Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) (X ⧸ B)) := by
    refine dense_periodicPts_of_quotient_and_coset_lift AB (fun _ _ ↦ rfl) hQ_AB_dense ?_
      (dense_periodicPts_zd_of_fg_dual d AB)
    intro y hy_per
    rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hy_per
    obtain ⟨H, hH, hfix⟩ := hy_per
    let M : ℕ := H.index
    have hM_pos : 0 < M := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hfixM : ∀ g : Multiplicative (Fin d → ℤ), g ^ M ∈ H := fun g ↦ by
      have : Finite (Multiplicative (Fin d → ℤ) ⧸ H) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hH
      let _ := Fintype.ofFinite (Multiplicative (Fin d → ℤ) ⧸ H)
      have hcard : Fintype.card (Multiplicative (Fin d → ℤ) ⧸ H) = M := by
        rw [← Nat.card_eq_fintype_card]; rfl
      have h1 : (QuotientGroup.mk g : Multiplicative (Fin d → ℤ) ⧸ H) ^ M = 1 :=
        hcard ▸ pow_card_eq_one
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
      exact h1
    let c : Multiplicative (Fin d → ℤ) → PowAction d M AB := fun g ↦
      PowAction.of ⟨y⁻¹ * ((g ^ M) • y), by
        have hq := hfix (g ^ M) (hfixM g)
        have hq' : (QuotientGroup.mk ((g ^ M) • y) : (X ⧸ B) ⧸ AB) = QuotientGroup.mk y := hq
        exact QuotientGroup.eq.mp hq'.symm⟩
    have hc_one : c 1 = 1 := PowAction.ext (Subtype.ext (by
      rw [PowAction.val_one]
      change y⁻¹ * ((1 : Multiplicative (Fin d → ℤ)) ^ M • y) = 1
      simp))
    have hc_mul : ∀ g₁ g₂, c (g₁ * g₂) = c g₁ * g₁ • c g₂ := fun g₁ g₂ ↦ by
      apply PowAction.ext; apply Subtype.ext
      rw [PowAction.val_mul, PowAction.val_smul]
      change y⁻¹ * ((g₁ * g₂) ^ M • y) =
        (y⁻¹ * (g₁ ^ M • y)) * (g₁ ^ M • (y⁻¹ * (g₂ ^ M • y)))
      rw [mul_pow, mul_smul, smul_mul', smul_inv', mul_assoc, mul_inv_cancel_left]
    have hc_pow : ∀ g, c g ^ D = 1 := fun g ↦ PowAction.ext (by
      rw [PowAction.val_pow, PowAction.val_one]
      exact hAB_pow (c g).val)
    have : Module.Finite (LaurentPolynomialZ d) (DualChar d (PowAction d M AB)) :=
      PowAction.module_finite_dualChar_powAction hM_pos
    obtain ⟨a, H', hH', ha_fix⟩ :=
      exists_cocycle_periodic_of_pow_eq_one hD_pos c hc_one hc_mul hc_pow
    refine ⟨a.val, PowAction.isPeriodicPt_of_powAction hM_pos ?_⟩
    rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
    refine ⟨H', hH', fun h hh ↦ ?_⟩
    apply PowAction.ext
    rw [PowAction.val_smul]
    change (h ^ M) • (y * a.val.1) = y * a.val.1
    have ha' := congrArg (fun z : PowAction d M AB ↦ z.val.1) (ha_fix h hh)
    rw [PowAction.val_mul, PowAction.val_smul] at ha'
    change (y⁻¹ * (h ^ M • y)) * (h ^ M • a.val.1) = a.val.1 at ha'
    have hmul := congrArg (y * ·) ha'
    simpa [smul_mul', mul_assoc] using hmul
  -- Step 4: Lift from X ⧸ B to X (kernel B is abelian, uniformly expansive, and divisible)
  let _ : CommGroup B :=
    { Subgroup.toGroup B with
      mul_comm := fun x y ↦ Subtype.ext (congrArg (Subtype.val : A → X)
        (hA_comm ⟨x.1, hB_le_A x.2⟩ ⟨y.1, hB_le_A y.2⟩)) }
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB_closed.isCompact
  let _ : MulDistribMulAction (Multiplicative (Fin d → ℤ)) B :=
    { smul := fun g b ↦ ⟨g • b.1, hB_inv g b.1 b.2⟩
      one_smul := fun b ↦ Subtype.ext (one_smul _ b.1)
      mul_smul := fun g₁ g₂ b ↦ Subtype.ext (mul_smul g₁ g₂ b.1)
      smul_one := fun g ↦ Subtype.ext (smul_one g)
      smul_mul := fun g b₁ b₂ ↦ Subtype.ext (smul_mul' g b₁.1 b₂.1) }
  have _ : ContinuousConstSMul (Multiplicative (Fin d → ℤ)) B :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  have hB_exp : Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) B := by
    let incl : B → A := fun b ↦ ⟨b.1, hB_le_A b.2⟩
    obtain ⟨U, hU, hsep⟩ := hA_exp
    refine ⟨(fun p : B × B ↦ (incl p.1, incl p.2)) ⁻¹' U,
      (UniformContinuous.subtype_mk uniformContinuous_subtype_val (fun b : B ↦ hB_le_A b.2)) hU,
      fun b₁ b₂ hb ↦ Subtype.ext (congrArg (Subtype.val : A → X)
        (hsep (incl b₁) (incl b₂) fun g ↦ hb g))⟩
  have : Module.Finite (LaurentPolynomialZ d) (DualChar d B) :=
    fg_dual_of_isUniformlyExpansive d B hB_exp
  refine dense_periodicPts_of_quotient_and_coset_lift B (fun _ _ ↦ rfl) hXB_dense ?_
    (dense_periodicPts_zd_of_fg_dual d B)
  intro y hy_per
  rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup] at hy_per
  obtain ⟨H, hH, hfix⟩ := hy_per
  let M : ℕ := H.index
  have hM_pos : 0 < M := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hfixM : ∀ g : Multiplicative (Fin d → ℤ), g ^ M ∈ H := fun g ↦ by
    have : Finite (Multiplicative (Fin d → ℤ) ⧸ H) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp hH
    let _ := Fintype.ofFinite (Multiplicative (Fin d → ℤ) ⧸ H)
    have hcard : Fintype.card (Multiplicative (Fin d → ℤ) ⧸ H) = M := by
      rw [← Nat.card_eq_fintype_card]; rfl
    have h1 : (QuotientGroup.mk g : Multiplicative (Fin d → ℤ) ⧸ H) ^ M = 1 :=
      hcard ▸ pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1
  let BM := PowAction d M B
  have hBM_exp : Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) BM :=
    PowAction.isUniformlyExpansive_powAction hM_pos hB_exp
  have : Module.Finite (LaurentPolynomialZ d) (DualChar d BM) :=
    fg_dual_of_isUniformlyExpansive d BM hBM_exp
  have _ : (powSubgroup d 1).FiniteIndex := finiteIndex_powSubgroup d 1 Nat.one_pos
  have hfix_fin : (Dynamics.fixedBySubgroup (powSubgroup d 1) BM).Finite :=
    Dynamics.finite_fixedBySubgroup_of_isUniformlyExpansive (powSubgroup d 1) hBM_exp
  have hQ_fin : Finite (DualChar d BM ⧸
      (powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM)))) := by
    let F := Dynamics.fixedBySubgroup (powSubgroup d 1) BM
    have : Finite F := hfix_fin.to_subtype
    let _ := Fintype.ofFinite F
    let nF : ℕ := Fintype.card F
    have hnF_pos : 0 < nF := Fintype.card_pos_iff.mpr ⟨⟨1, fun g _ ↦ smul_one g⟩⟩
    let roots := {z : Circle // z ^ nF = 1}
    have hroots_fin : Finite roots := by
      let embed : roots → {z : ℂ // z ^ nF = 1} := fun z ↦ ⟨(z.1 : ℂ), by
        rw [← Circle.coe_pow, z.2, Circle.coe_one]⟩
      have hinj_e : Function.Injective embed := fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : {z : ℂ // z ^ nF = 1} → ℂ) h))
      have hfin_c : Finite {z : ℂ // z ^ nF = 1} := by
        have hpoly : (Polynomial.X ^ nF - 1 : Polynomial ℂ) ≠ 0 := by
          intro h0
          have hcoeff : (Polynomial.X ^ nF - 1 : Polynomial ℂ).coeff nF = 1 := by
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hnF_pos.ne']
          rw [h0, Polynomial.coeff_zero] at hcoeff
          exact zero_ne_one hcoeff
        have hsub : {z : ℂ | z ^ nF = 1} ⊆
            (Polynomial.X ^ nF - 1 : Polynomial ℂ).roots.toFinset :=
          fun z hz ↦ by
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly,
              Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_one, hz, sub_self]
        exact ((Polynomial.X ^ nF - 1 : Polynomial ℂ).roots.toFinset.finite_toSet.subset
          hsub).to_subtype
      exact Finite.of_injective embed hinj_e
    let Fsub : Subgroup BM :=
      { carrier := F
        one_mem' := fun g _ ↦ smul_one g
        mul_mem' := fun {a b} ha hb g hg ↦ by rw [smul_mul', ha g hg, hb g hg]
        inv_mem' := fun {a} ha g hg ↦ by rw [smul_inv', ha g hg] }
    have hF_pow : ∀ x : F, x.1 ^ nF = 1 := fun x ↦ by
      let _ : Fintype Fsub := Fintype.ofFinite Fsub
      have hcard : Fintype.card Fsub = nF := Fintype.card_congr (Equiv.refl _)
      have h1 : (⟨x.1, x.2⟩ : Fsub) ^ nF = 1 := hcard ▸ pow_card_eq_one
      exact congrArg Subtype.val h1
    have hker_le : ∀ χ : DualChar d BM,
        χ ∈ powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM)) →
        ∀ x : F, DualChar.toChar χ x.1 = 1 := fun χ hχ ↦ by
      refine Submodule.smul_induction_on hχ (fun f hf η _ ↦ ?_) (fun a b ha hb x ↦ by
        rw [DualChar.toChar_add, PontryaginDual.mul_apply, ha x, hb x, mul_one])
      have hspan : ∀ p ∈ powIdeal d 1, ∀ (ψ : DualChar d BM) (x : F),
          DualChar.toChar (p • ψ) x.1 = 1 := fun p hp ↦ by
        rw [powIdeal_def] at hp
        refine Submodule.span_induction (fun _ ⟨i, hi⟩ ψ x ↦ ?_)
          (fun ψ x ↦ by simp) (fun p₁ p₂ _ _ ih₁ ih₂ ψ x ↦ by
            rw [add_smul, DualChar.toChar_add, PontryaginDual.mul_apply, ih₁, ih₂, mul_one])
          (fun r p₁ _ ih ψ x ↦ by
            rw [smul_eq_mul, mul_comm, mul_smul]
            exact ih (r • ψ) x) hp
        subst hi
        have hx_fix :
            (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (1 : ℤ)))⁻¹ • x.1 =
              x.1 := by
          have h1 := mem_fixedBySubgroup_powSubgroup_iff.mp x.2 i
          simp only [Nat.cast_one] at h1
          have h2 := congrArg
            ((Multiplicative.ofAdd (Pi.single (M := fun _ : Fin d ↦ ℤ) i (1 : ℤ)))⁻¹ • ·) h1
          rw [inv_smul_smul] at h2
          exact h2.symm
        rw [DualChar.toChar_smul]
        simp only [Nat.cast_one]
        rw [sub_eq_add_neg, PontryaginDual.laurentDualMul_add,
          PontryaginDual.laurentDualMul_uMonomial]
        have hneg1 : PontryaginDual.laurentDualMul (-1 : LaurentPolynomialZ d) (DualChar.toChar ψ) =
            (DualChar.toChar ψ)⁻¹ := by
          have h := PontryaginDual.laurentDualMul_add (1 : LaurentPolynomialZ d) (-1)
            (DualChar.toChar ψ)
          rw [add_neg_cancel, PontryaginDual.laurentDualMul_zero,
            PontryaginDual.laurentDualMul_one] at h
          exact eq_inv_of_mul_eq_one_right h.symm
        rw [hneg1, PontryaginDual.mul_apply, PontryaginDual.precompSMul_apply,
          PontryaginDual.inv_apply, hx_fix, mul_inv_cancel]
      exact hspan f hf η
    let toRoots :
        (DualChar d BM ⧸
          (powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM)))) →
        (F → roots) :=
      Quotient.lift
        (fun χ x ↦ ⟨DualChar.toChar χ x.1, by rw [← map_pow, hF_pow x, map_one]⟩)
        (fun χ₁ χ₂ hrel ↦ funext fun x ↦ Subtype.ext (by
          have hdiff : -χ₁ + χ₂ ∈
              powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM)) :=
            QuotientAddGroup.leftRel_apply.mp hrel
          have h1 := hker_le (-χ₁ + χ₂) hdiff x
          rw [DualChar.toChar_add, DualChar.toChar_neg, PontryaginDual.mul_apply,
            PontryaginDual.inv_apply] at h1
          exact inv_mul_eq_one.mp h1))
    have hinj : Function.Injective toRoots := fun q₁ q₂ heq ↦ by
      obtain ⟨χ₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨χ₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rw [Submodule.Quotient.eq]
      refine mem_powIdeal_smul_of_eq_one_on_fixed (χ₁ - χ₂) fun x hx ↦ ?_
      have h1 := congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
      change DualChar.toChar χ₁ x = DualChar.toChar χ₂ x at h1
      rw [DualChar.toChar_sub, PontryaginDual.div_apply, h1, div_self']
    exact Finite.of_injective toRoots hinj
  let _ := Fintype.ofFinite
    (DualChar d BM ⧸ (powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM))))
  let r : ℕ := Fintype.card
    (DualChar d BM ⧸ (powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM))))
  have hr_pos : 0 < r := Fintype.card_pos
  have hr_mem : ∀ χ : DualChar d BM, ((r : LaurentPolynomialZ d)) • χ ∈
      powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM)) := fun χ ↦ by
    have hq : r • (Submodule.Quotient.mk χ :
        DualChar d BM ⧸
          (powIdeal d 1 • (⊤ : Submodule (LaurentPolynomialZ d) (DualChar d BM)))) = 0 :=
      card_nsmul_eq_zero
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    simpa [Nat.cast_smul_eq_nsmul] using hq
  obtain ⟨f, s_exp, hf_sub, hf_ann⟩ :=
    exists_annihilator_sub_pow_mem (powIdeal d 1) (r : LaurentPolynomialZ d) hr_mem
  let K : ℕ := r ^ s_exp
  have hK_pos : 0 < K := pow_pos hr_pos s_exp
  -- Action of LaurentPolynomialZ d on BM compatible with DualChar
  let laurentAct (p : LaurentPolynomialZ d) (b : BM) : BM :=
    p.coeff.prod fun m k ↦ ((Multiplicative.ofAdd (-m)) • b) ^ k
  have hlaurentAct_char : ∀ (p : LaurentPolynomialZ d) (χ : PontryaginDual BM) (b : BM),
      χ (laurentAct p b) = PontryaginDual.laurentDualMul p χ b := fun p χ b ↦ by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp [laurentAct]
    | add p₁ p₂ ih₁ ih₂ =>
      have hmul : laurentAct (p₁ + p₂) b = laurentAct p₁ b * laurentAct p₂ b := by
        simp only [laurentAct, AddMonoidAlgebra.coeff_add]
        exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)
      rw [hmul, map_mul, ih₁, ih₂, PontryaginDual.laurentDualMul_add, PontryaginDual.mul_apply]
    | single m k =>
      change χ ((Finsupp.single m k).prod fun m k ↦ (Multiplicative.ofAdd (-m) • b) ^ k) =
        PontryaginDual.laurentDualMul (LaurentPolynomialZ.monomialZ d m k) χ b
      rw [Finsupp.prod_single_index (zpow_zero _), PontryaginDual.laurentDualMul_monomialZ,
        map_zpow, PowAction.dual_zpow_apply, PontryaginDual.precompSMul_apply, ofAdd_neg]
  have hf_kill_BM : ∀ b : BM, laurentAct f b = 1 := fun b ↦ by
    by_contra hne
    obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one hne
    rw [hlaurentAct_char] at hχ
    have h0 := congrArg (fun c : DualChar d BM ↦ DualChar.toChar c b) (hf_ann (DualChar.ofChar χ))
    rw [DualChar.toChar_smul, DualChar.toChar_ofChar, DualChar.toChar_zero] at h0
    exact hχ h0
  have hlaurentAct_add : ∀ p q b, laurentAct (p + q) b = laurentAct p b * laurentAct q b :=
    fun p q b ↦ by
      simp only [laurentAct, AddMonoidAlgebra.coeff_add]
      exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)
  have hlaurentAct_mul_right : ∀ p b₁ b₂,
      laurentAct p (b₁ * b₂) = laurentAct p b₁ * laurentAct p b₂ := fun p b₁ b₂ ↦ by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp [laurentAct]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [hlaurentAct_add, hlaurentAct_add, hlaurentAct_add, ih₁, ih₂]; ac_rfl
    | single m k =>
      change (Finsupp.single m k).prod (fun m k ↦ (Multiplicative.ofAdd (-m) • (b₁ * b₂)) ^ k) =
        ((Finsupp.single m k).prod fun m k ↦ (Multiplicative.ofAdd (-m) • b₁) ^ k) *
          (Finsupp.single m k).prod fun m k ↦ (Multiplicative.ofAdd (-m) • b₂) ^ k
      rw [Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _),
        Finsupp.prod_single_index (zpow_zero _), smul_mul', mul_zpow]
  have hlaurentAct_mul : ∀ p q b, laurentAct (p * q) b = laurentAct p (laurentAct q b) :=
    fun p q b ↦ by
      by_contra hne
      have hdiv : laurentAct (p * q) b * (laurentAct p (laurentAct q b))⁻¹ ≠ 1 :=
        fun h ↦ hne (mul_inv_eq_one.mp h)
      obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one hdiv
      rw [map_mul, map_inv, hlaurentAct_char, hlaurentAct_char, hlaurentAct_char,
        ← PontryaginDual.laurentDualMul_mul, mul_comm q p, mul_inv_cancel] at hχ
      exact hχ rfl
  have hlaurentAct_natCast : ∀ (n : ℕ) (b : BM), laurentAct (n : LaurentPolynomialZ d) b = b ^ n :=
    fun n b ↦ by
      induction n with
      | zero => simp [laurentAct]
      | succ n ih =>
        rw [Nat.cast_succ, hlaurentAct_add, ih, pow_succ]
        congr 1
        change laurentAct (LaurentPolynomialZ.monomialZ d 0 1) b = b
        simp [laurentAct, LaurentPolynomialZ.monomialZ_def]
  have hlaurentAct_uMonomial : ∀ (m : Fin d → ℤ) (b : BM),
      laurentAct (LaurentPolynomialZ.uMonomial d m) b = (Multiplicative.ofAdd (-m)) • b :=
    fun m b ↦ by
      simp [laurentAct, LaurentPolynomialZ.uMonomial_def, LaurentPolynomialZ.monomialZ_def]
  have hlaurentAct_one : ∀ b : BM, laurentAct 1 b = b := fun b ↦ by
    simpa using hlaurentAct_natCast 1 b
  have hsub_K : f - (K : LaurentPolynomialZ d) ∈ powIdeal d 1 := by
    simpa [K] using hf_sub
  rw [powIdeal_def, Finsupp.mem_span_range_iff_exists_finsupp] at hsub_K
  obtain ⟨gCoeff, hgCoeff⟩ := hsub_K
  let c : Multiplicative (Fin d → ℤ) → BM := fun g ↦
    PowAction.of ⟨y⁻¹ * ((g ^ M) • y), by
      have hq := hfix (g ^ M) (hfixM g)
      have hq' : (QuotientGroup.mk ((g ^ M) • y) : X ⧸ B) = QuotientGroup.mk y := hq
      exact QuotientGroup.eq.mp hq'.symm⟩
  have hc_one : c 1 = 1 := PowAction.ext (Subtype.ext (by
    rw [PowAction.val_one]
    change y⁻¹ * ((1 : Multiplicative (Fin d → ℤ)) ^ M • y) = 1
    simp))
  have hc_mul : ∀ g₁ g₂, c (g₁ * g₂) = c g₁ * g₁ • c g₂ := fun g₁ g₂ ↦ by
    apply PowAction.ext; apply Subtype.ext
    change y⁻¹ * ((g₁ * g₂) ^ M • y) =
      (y⁻¹ * (g₁ ^ M • y)) * (g₁ ^ M • (y⁻¹ * (g₂ ^ M • y)))
    rw [mul_pow, mul_smul, smul_mul', smul_inv', mul_assoc, mul_inv_cancel_left]
  have hc_symm : ∀ h₁ h₂ : Multiplicative (Fin d → ℤ),
      (h₁ • c h₂) * (c h₂)⁻¹ = (h₂ • c h₁) * (c h₁)⁻¹ := fun h₁ h₂ ↦ by
    have h12 : c h₁ * h₁ • c h₂ = c h₂ * h₂ • c h₁ := by
      rw [← hc_mul, ← hc_mul, mul_comm h₁ h₂]
    have h2 : (c h₁)⁻¹ * (c h₁ * h₁ • c h₂) * (c h₂)⁻¹ =
        (c h₁)⁻¹ * (c h₂ * h₂ • c h₁) * (c h₂)⁻¹ := by rw [h12]
    calc (h₁ • c h₂) * (c h₂)⁻¹
        = (c h₁)⁻¹ * (c h₁ * h₁ • c h₂) * (c h₂)⁻¹ := by rw [inv_mul_cancel_left]
      _ = (c h₁)⁻¹ * (c h₂ * h₂ • c h₁) * (c h₂)⁻¹ := h2
      _ = (h₂ • c h₁) * (c h₁)⁻¹ * (c h₂ * (c h₂)⁻¹) := by ac_rfl
      _ = (h₂ • c h₁) * (c h₁)⁻¹ := by rw [mul_inv_cancel, mul_one]
  let eNeg : Fin d → Multiplicative (Fin d → ℤ) := fun i ↦
    Multiplicative.ofAdd (-(Pi.single (M := fun _ : Fin d ↦ ℤ) i (1 : ℤ)))
  let b_elt : BM := ∏ i : Fin d, laurentAct (gCoeff i) (c (eNeg i))
  have hK_c : ∀ g : Multiplicative (Fin d → ℤ), c g ^ K * (g • b_elt * b_elt⁻¹) = 1 := by
    intro g
    have hf_eq : f = (K : LaurentPolynomialZ d) +
        ∑ i : Fin d, gCoeff i * (LaurentPolynomialZ.uMonomial d (Pi.single i (1 : ℤ)) - 1) := by
      apply sub_eq_iff_eq_add'.mp
      rw [← hgCoeff]
      simp only [Nat.cast_one]
      rw [Finsupp.sum_fintype gCoeff
        (fun i a ↦ a • (LaurentPolynomialZ.uMonomial d (Pi.single i (1 : ℤ)) - 1))
        (fun _ ↦ zero_smul _ _)]
      rfl
    have h0 := hf_kill_BM (c g)
    rw [hf_eq, hlaurentAct_add, hlaurentAct_natCast] at h0
    have hsum_act : laurentAct
        (∑ i : Fin d, gCoeff i * (LaurentPolynomialZ.uMonomial d (Pi.single i (1 : ℤ)) - 1))
        (c g) =
        ∏ i : Fin d, laurentAct (gCoeff i) ((eNeg i • c g) * (c g)⁻¹) := by
      have hfin : ∀ s : Finset (Fin d),
          laurentAct (∑ i ∈ s,
            gCoeff i * (LaurentPolynomialZ.uMonomial d (Pi.single i (1 : ℤ)) - 1)) (c g) =
          ∏ i ∈ s, laurentAct (gCoeff i) ((eNeg i • c g) * (c g)⁻¹) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [laurentAct]
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, hlaurentAct_add, ih]
          congr 1
          rw [hlaurentAct_mul]
          congr 1
          rw [sub_eq_add_neg, hlaurentAct_add, hlaurentAct_uMonomial]
          have hneg1 : laurentAct (-1 : LaurentPolynomialZ d) (c g) = (c g)⁻¹ := by
            have := hlaurentAct_add (1 : LaurentPolynomialZ d) (-1) (c g)
            rw [add_neg_cancel, hlaurentAct_one] at this
            have h0' : laurentAct (0 : LaurentPolynomialZ d) (c g) = 1 := by simp [laurentAct]
            rw [h0'] at this
            exact eq_inv_of_mul_eq_one_right this.symm
          rw [hneg1]
      exact hfin Finset.univ
    rw [hsum_act] at h0
    have hterm : ∀ i : Fin d,
        laurentAct (gCoeff i) ((eNeg i • c g) * (c g)⁻¹) =
        (g • laurentAct (gCoeff i) (c (eNeg i))) *
          (laurentAct (gCoeff i) (c (eNeg i)))⁻¹ := by
      intro i
      rw [hc_symm (eNeg i) g, hlaurentAct_mul_right]
      have hinv_act : ∀ (p : LaurentPolynomialZ d) (z : BM),
          laurentAct p (z⁻¹) = (laurentAct p z)⁻¹ := fun p z ↦ by
        have := hlaurentAct_mul_right p z z⁻¹
        rw [mul_inv_cancel] at this
        have h1 : laurentAct p (1 : BM) = 1 := by simp [laurentAct, smul_one]
        rw [h1] at this
        exact eq_inv_of_mul_eq_one_right this.symm
      have hsmul_act : ∀ (p : LaurentPolynomialZ d) (z : BM),
          laurentAct p (g • z) = g • laurentAct p z := fun p z ↦ by
        induction p using AddMonoidAlgebra.induction_linear with
        | zero => simp [laurentAct, smul_one]
        | add p₁ p₂ ih₁ ih₂ => rw [hlaurentAct_add, hlaurentAct_add, smul_mul', ih₁, ih₂]
        | single m k =>
          change (Finsupp.single m k).prod (fun m k ↦ (Multiplicative.ofAdd (-m) • g • z) ^ k) =
            g • (Finsupp.single m k).prod (fun m k ↦ (Multiplicative.ofAdd (-m) • z) ^ k)
          rw [Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _)]
          have hsz : g • ((Multiplicative.ofAdd (-m) • z) ^ k) =
              (g • (Multiplicative.ofAdd (-m) • z)) ^ k :=
            map_zpow (MulDistribMulAction.toMonoidHom BM g) _ k
          rw [hsz, ← mul_smul, ← mul_smul, mul_comm g]
      rw [hsmul_act, hinv_act]
    simp_rw [hterm] at h0
    have hprod_b : (∏ i : Fin d, (g • laurentAct (gCoeff i) (c (eNeg i))) *
        (laurentAct (gCoeff i) (c (eNeg i)))⁻¹) = g • b_elt * b_elt⁻¹ := by
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      congr 1
      have hsmul_prod : ∀ s : Finset (Fin d),
          ∏ i ∈ s, g • laurentAct (gCoeff i) (c (eNeg i)) =
          g • ∏ i ∈ s, laurentAct (gCoeff i) (c (eNeg i)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [smul_one]
        | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, smul_mul', ih]
      exact hsmul_prod Finset.univ
    rwa [hprod_b] at h0
  obtain ⟨a₀, ha₀⟩ := hB_div K hK_pos b_elt.val
  let a₀M : BM := PowAction.of a₀
  have ha₀M : a₀M ^ K = b_elt := PowAction.ext (by rw [PowAction.val_pow]; exact ha₀)
  let c₁ : Multiplicative (Fin d → ℤ) → BM := fun g ↦ c g * (g • a₀M) * a₀M⁻¹
  have hc₁_one : c₁ 1 = 1 := by simp [c₁, hc_one]
  have hc₁_mul : ∀ g₁ g₂, c₁ (g₁ * g₂) = c₁ g₁ * g₁ • c₁ g₂ := fun g₁ g₂ ↦ by
    dsimp only [c₁]
    rw [hc_mul, smul_mul', smul_mul', smul_inv', mul_smul]
    calc c g₁ * g₁ • c g₂ * (g₁ • g₂ • a₀M) * a₀M⁻¹
        = (c g₁ * (g₁ • c g₂) * (g₁ • g₂ • a₀M) * a₀M⁻¹) * (g₁ • a₀M * (g₁ • a₀M)⁻¹) := by
          rw [mul_inv_cancel, mul_one]
      _ = c g₁ * g₁ • a₀M * a₀M⁻¹ * (g₁ • c g₂ * g₁ • g₂ • a₀M * (g₁ • a₀M)⁻¹) := by ac_rfl
  have hc₁_pow : ∀ g, c₁ g ^ K = 1 := fun g ↦ by
    dsimp only [c₁]
    have hsp : (g • a₀M) ^ K = g • (a₀M ^ K) :=
      (map_pow (MulDistribMulAction.toMonoidHom BM g) a₀M K).symm
    rw [mul_pow, mul_pow, hsp, inv_pow, ha₀M, mul_assoc]
    exact hK_c g
  obtain ⟨a₁, H', hH', ha₁_fix⟩ :=
    exists_cocycle_periodic_of_pow_eq_one hK_pos c₁ hc₁_one hc₁_mul hc₁_pow
  refine ⟨(a₀M * a₁).val, PowAction.isPeriodicPt_of_powAction hM_pos ?_⟩
  rw [Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
  refine ⟨H', hH', fun h hh ↦ ?_⟩
  apply PowAction.ext
  change (h ^ M) • (y * (a₀M * a₁).val.1) = y * (a₀M * a₁).val.1
  have ha₁' := congrArg (fun z : BM ↦ z.val.1) (ha₁_fix h hh)
  change ((y⁻¹ * (h ^ M • y)) * (h ^ M • a₀M.val.1) * a₀M.val.1⁻¹) *
      (h ^ M • a₁.val.1) = a₁.val.1 at ha₁'
  have hcomm : a₀M.val.1⁻¹ * (h ^ M • a₁.val.1) = (h ^ M • a₁.val.1) * a₀M.val.1⁻¹ :=
    congrArg Subtype.val (hA_comm ⟨a₀M.val.1⁻¹, inv_mem (hB_le_A a₀M.val.2)⟩
      ⟨h ^ M • a₁.val.1, hA_inv _ _ (hB_le_A a₁.val.2)⟩)
  have hmul_eq : (y⁻¹ * (h ^ M • y)) * (h ^ M • (a₀M.val.1 * a₁.val.1)) =
      a₀M.val.1 * a₁.val.1 := by
    rw [smul_mul']
    have hstep : (y⁻¹ * (h ^ M • y)) * (h ^ M • a₀M.val.1) *
        (h ^ M • a₁.val.1) * a₀M.val.1⁻¹ = a₁.val.1 := by
      calc (y⁻¹ * (h ^ M • y)) * (h ^ M • a₀M.val.1) *
            (h ^ M • a₁.val.1) * a₀M.val.1⁻¹
          = (y⁻¹ * (h ^ M • y)) * (h ^ M • a₀M.val.1) *
              ((h ^ M • a₁.val.1) * a₀M.val.1⁻¹) := by group
        _ = (y⁻¹ * (h ^ M • y)) * (h ^ M • a₀M.val.1) *
              (a₀M.val.1⁻¹ * (h ^ M • a₁.val.1)) := by rw [hcomm]
        _ = a₁.val.1 := by simpa [mul_assoc] using ha₁'
    have hstep2 := congrArg (· * a₀M.val.1) hstep
    simp only [inv_mul_cancel_right] at hstep2
    have hcomm2 : a₁.val.1 * a₀M.val.1 = a₀M.val.1 * a₁.val.1 :=
      congrArg Subtype.val (hA_comm ⟨a₁.val.1, hB_le_A a₁.val.2⟩ ⟨a₀M.val.1, hB_le_A a₀M.val.2⟩)
    rw [hcomm2] at hstep2
    simpa [mul_assoc] using hstep2
  have hfinal := congrArg (y * ·) hmul_eq
  rw [PowAction.val_mul]
  simpa [Subgroup.coe_mul, smul_mul', mul_assoc] using hfinal

end AbelianLifting

end PaperLib.Dynamics.Topological
