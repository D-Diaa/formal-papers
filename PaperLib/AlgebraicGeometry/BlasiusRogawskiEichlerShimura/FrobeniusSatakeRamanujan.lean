module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.HeckeSatakeCharpoly
public import PaperLib.RepresentationTheory.Langlands.SatakeParameter
public import PaperLib.RepresentationTheory.Langlands.LFactor
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import PaperLib.AlgebraicGeometry.PerverseSheaves.FrobeniusWeight
public import PaperLib.NumberTheory.NumberField.CMConjugateSplitting
public import PaperLib.NumberTheory.AlgebraicIntegers.WeilNumber
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.RepresentationTheory.Character.Twist

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Frobenius–Satake Characteristic Polynomials, Tate Twists, and Ramanujan–Petersson Purity

Building on `HeckeSatakeCharpoly`, `SatakeParameter`, `LFactor`, `WeilDeligne`, `FrobeniusWeight`,
`CMConjugateSplitting`, and `WeilNumber`, this module connects the unramified automorphic Satake
formalism and the spherical Eichler–Shimura congruence polynomial with local Galois representations,
$p$-adic cyclotomic Tate twists, and Deligne $\iota$-punctual Frobenius weights:

1. **Weyl permutation uniqueness (`AlgebraicGeometry`)**:
   characterizes equality of `Multiset.ofList (List.ofFn x)` via `Equiv.Perm (Fin n)` and proves
   permutation uniqueness of roots of split monic products over integral domains.
2. **Unramified Frobenius–Satake characteristic polynomials (`HeckeCosetModule`)**:
   defines `unramifiedSatakeFrobCharpoly s χ μ = ∏ i : I, (X - C (s * (χ (μ i) : k)))`,
   establishes monicity, evaluation, degree, exact reflection correspondence with
   `satakeInvLPoly`, and Weyl permutation uniqueness over integral domains.
3. **Spherical Eichler–Shimura matching (`Matrix.GeneralLinearGroup`)**:
   defines the spherical Satake scaling character `sphericalSatakeScaledChar` and identifies
   the degree-$n$ reflection of `Representation.weilDeligneInvLFactor` for the associated
   unramified Satake representation with the specialized `sphericalEichlerShimuraPoly` and
   `sphericalDualEichlerShimuraPoly`.
4. **Cyclotomic Tate twists (`Representation`, `HeckeCosetModule`)**:
   defines `localCyclotomicPowChar` from `TauCeti.localCyclotomicCharacter` and proves
   inertia-kernel containment, reversed characteristic polynomial scaling, monodromy invariance,
   unramified submodule invariance, and `weilDeligneInvLFactor` / `unramifiedSatakeFrobCharpoly`
   twist formulas.
5. **Clozel–Harris–Taylor temperedness, weight shifts, and Weil trace bounds (`Module.End`)**:
   equates $\iota$-punctual purity of weight $n - 1 + w_\xi$ (both pointwise and universally over
   all embeddings $\iota : E \hookrightarrow \mathbb{C}$) with Satake temperedness, establishes
   `sqrtQ`-power weight shifts and Weil trace bounds, and proves dual-weight product cancellation.
6. **Quadratic Weil numbers and CM conjugate-place dual purity (`WeilNumber`,
   `NumberField.IsCMField`)**:
   bridges `IsWeilQNumber` roots to `IsIotaPunctuallyPure` and combines conjugate prime pairing
   over split primes in CM fields with contragredient dual purity and weight-shift cancellation.
7. **Nontrivial witnesses**:
   constructs a CM Satake purity witness on $\mathbb{Q}(i)$ at $\ell = 5$ over $\mathbb{Q}_5$ and
   a non-tempered Steinberg purity-obstruction witness over $\mathbb{Q}_2$.

All declarations are proved unconditionally from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset Polynomial

/-! ### Weyl permutation uniqueness for multisets and split characteristic polynomials -/

namespace AlgebraicGeometry

private lemma multiset_ofList_ofFn_eq_map_univ {α : Type*} {n : ℕ} (x : Fin n → α) :
    Multiset.ofList (List.ofFn x) = Finset.univ.val.map x := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe, Fin.univ_def]

private lemma multiset_ofList_ofFn_eq_cons {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) :
    Multiset.ofList (List.ofFn x) =
      x 0 ::ₘ Multiset.ofList (List.ofFn (fun i : Fin n ↦ x i.succ)) := by
  rw [List.ofFn_succ, Multiset.cons_coe]

private lemma map_univ_val_perm {α : Type*} {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    Finset.univ.val.map (fun i : Fin n ↦ x (τ i)) = Finset.univ.val.map x := by
  have hmap : Finset.univ.val.map τ = (Finset.univ : Finset (Fin n)).val := by
    have heq := congrArg Finset.val (Finset.map_univ_equiv τ)
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using heq
  calc
    Finset.univ.val.map (fun i : Fin n ↦ x (τ i))
        = (Finset.univ.val.map τ).map x := by rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map x := by rw [hmap]

private lemma exists_perm_of_multiset_ofList_ofFn_eq {α : Type*} :
    ∀ {n : ℕ} (x y : Fin n → α),
      Multiset.ofList (List.ofFn x) = Multiset.ofList (List.ofFn y) →
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x (σ i) = y i
  | 0, _, _, _ => ⟨1, fun i ↦ Fin.elim0 i⟩
  | n + 1, x, y, h => by
    have hy0_mem : y 0 ∈ Multiset.ofList (List.ofFn x) := by
      rw [h, multiset_ofList_ofFn_eq_cons]
      exact Multiset.mem_cons_self _ _
    rw [Multiset.mem_coe, List.mem_ofFn] at hy0_mem
    obtain ⟨j, hj⟩ := hy0_mem
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
    let x' : Fin (n + 1) → α := fun i ↦ x (τ i)
    have hx'0 : x' 0 = y 0 := by simp [x', τ, hj]
    have hx'_mult : Multiset.ofList (List.ofFn x') = Multiset.ofList (List.ofFn x) := by
      rw [multiset_ofList_ofFn_eq_map_univ, multiset_ofList_ofFn_eq_map_univ]
      exact map_univ_val_perm τ x
    have htail :
        Multiset.ofList (List.ofFn fun i : Fin n ↦ x' i.succ) =
          Multiset.ofList (List.ofFn fun i : Fin n ↦ y i.succ) := by
      have hcons :
          x' 0 ::ₘ Multiset.ofList (List.ofFn fun i : Fin n ↦ x' i.succ) =
            y 0 ::ₘ Multiset.ofList (List.ofFn fun i : Fin n ↦ y i.succ) := by
        rw [← multiset_ofList_ofFn_eq_cons, ← multiset_ofList_ofFn_eq_cons, hx'_mult, h]
      rw [hx'0] at hcons
      exact (Multiset.cons_inj_right (y 0)).mp hcons
    obtain ⟨σ', hσ'⟩ :=
      exists_perm_of_multiset_ofList_ofFn_eq (fun i ↦ x' i.succ) (fun i ↦ y i.succ) htail
    let ρ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (σ' i).succ)
        invFun := Fin.cases 0 (fun i ↦ (σ'.symm i).succ)
        left_inv i := by
          induction i using Fin.cases with
          | zero => rfl
          | succ i => simp
        right_inv i := by
          induction i using Fin.cases with
          | zero => rfl
          | succ i => simp }
    refine ⟨τ * ρ, fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero => simpa [Equiv.Perm.mul_apply, ρ, x'] using hx'0
    | succ i =>
      change x (τ (ρ i.succ)) = y i.succ
      simpa [ρ, x'] using hσ' i

/-- Equality of multisets generated by two finite tuples `x, y : Fin n → α` holds if and only if
`x` and `y` agree up to a permutation `σ : Equiv.Perm (Fin n)`. -/
theorem multiset_ofList_ofFn_eq_iff_exists_perm {α : Type*} {n : ℕ} (x y : Fin n → α) :
    Multiset.ofList (List.ofFn x) = Multiset.ofList (List.ofFn y) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x (σ i) = y i := by
  refine ⟨exists_perm_of_multiset_ofList_ofFn_eq x y, ?_⟩
  rintro ⟨σ, hσ⟩
  have hy : y = fun i ↦ x (σ i) := funext fun i ↦ (hσ i).symm
  rw [hy, multiset_ofList_ofFn_eq_map_univ, multiset_ofList_ofFn_eq_map_univ]
  exact (map_univ_val_perm σ x).symm

/-- **Weyl permutation uniqueness for split monic products**: over an integral domain `A`, if two
monic products `∏ i : Fin n, (X - C (x i))` and `∏ i : Fin n, (X - C (y i))` agree, then `x` and
`y` agree up to a permutation `σ : Equiv.Perm (Fin n)`. -/
theorem satakeParameters_perm_unique_of_charpoly_eq {A : Type*} [CommRing A] [IsDomain A]
    {n : ℕ} {x y : Fin n → A}
    (h : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (y i))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x (σ i) = y i := by
  have hxmap :
      Finset.univ.val.map (fun i : Fin n ↦ Polynomial.X - Polynomial.C (x i)) =
        (Finset.univ.val.map x).map (fun a : A ↦ Polynomial.X - Polynomial.C a) :=
    (Multiset.map_map (fun a : A ↦ Polynomial.X - Polynomial.C a) x Finset.univ.val).symm
  have hymap :
      Finset.univ.val.map (fun i : Fin n ↦ Polynomial.X - Polynomial.C (y i)) =
        (Finset.univ.val.map y).map (fun a : A ↦ Polynomial.X - Polynomial.C a) :=
    (Multiset.map_map (fun a : A ↦ Polynomial.X - Polynomial.C a) y Finset.univ.val).symm
  have hx :
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))).roots =
        Multiset.ofList (List.ofFn x) := by
    rw [Finset.prod_eq_multiset_prod, hxmap, Polynomial.roots_multiset_prod_X_sub_C,
      multiset_ofList_ofFn_eq_map_univ]
  have hy :
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (y i))).roots =
        Multiset.ofList (List.ofFn y) := by
    rw [Finset.prod_eq_multiset_prod, hymap, Polynomial.roots_multiset_prod_X_sub_C,
      multiset_ofList_ofFn_eq_map_univ]
  exact (multiset_ofList_ofFn_eq_iff_exists_perm x y).mp
    (by rw [← hx, ← hy, congrArg Polynomial.roots h])

end AlgebraicGeometry

/-! ### Unramified Frobenius–Satake characteristic polynomials -/

namespace HeckeCosetModule

section UnramifiedSatakeFrobCharpoly

/-- **Unramified Frobenius–Satake characteristic polynomial**
`P_{Frob}(s, χ, μ; X) = ∏_{i : I} (X - s χ(μ i)) ∈ k[X]` attached to a scalar `s : k`, a
dual-torus character `χ : Λ →* kˣ`, and a finite weight family `μ : I → Λ`. -/
@[expose] noncomputable def unramifiedSatakeFrobCharpoly {Λ k I : Type*} [Monoid Λ] [CommRing k]
    [Fintype I] (s : k) (χ : Λ →* kˣ) (μ : I → Λ) : k[X] :=
  ∏ i : I, (Polynomial.X - Polynomial.C (s * (χ (μ i) : k)))

/-- Unfolded definition of `HeckeCosetModule.unramifiedSatakeFrobCharpoly`. -/
theorem unramifiedSatakeFrobCharpoly_def {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (s : k) (χ : Λ →* kˣ) (μ : I → Λ) :
    unramifiedSatakeFrobCharpoly s χ μ =
      ∏ i : I, (Polynomial.X - Polynomial.C (s * (χ (μ i) : k))) :=
  rfl

/-- Over an empty index type, `unramifiedSatakeFrobCharpoly` equals `1`. -/
@[simp]
theorem unramifiedSatakeFrobCharpoly_empty {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    [IsEmpty I] (s : k) (χ : Λ →* kˣ) (μ : I → Λ) :
    unramifiedSatakeFrobCharpoly s χ μ = 1 := by
  simp [unramifiedSatakeFrobCharpoly_def]

/-- `unramifiedSatakeFrobCharpoly s χ μ` is monic over any commutative ring `k`. -/
theorem monic_unramifiedSatakeFrobCharpoly {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (s : k) (χ : Λ →* kˣ) (μ : I → Λ) :
    (unramifiedSatakeFrobCharpoly s χ μ).Monic := by
  rw [unramifiedSatakeFrobCharpoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _

/-- Evaluating `unramifiedSatakeFrobCharpoly s χ μ` at `t : k` yields `∏ i, (t - s * χ(μ i))`. -/
@[simp, grind =]
theorem eval_unramifiedSatakeFrobCharpoly {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (s : k) (χ : Λ →* kˣ) (μ : I → Λ) (t : k) :
    (unramifiedSatakeFrobCharpoly s χ μ).eval t = ∏ i : I, (t - s * (χ (μ i) : k)) := by
  simp [unramifiedSatakeFrobCharpoly_def, Polynomial.eval_prod]

/-- Over a nontrivial commutative ring `k`, `unramifiedSatakeFrobCharpoly s χ μ` has `natDegree`
equal to `Fintype.card I`. -/
@[simp]
theorem natDegree_unramifiedSatakeFrobCharpoly {Λ k I : Type*} [Monoid Λ] [CommRing k]
    [Nontrivial k] [Fintype I] (s : k) (χ : Λ →* kˣ) (μ : I → Λ) :
    (unramifiedSatakeFrobCharpoly s χ μ).natDegree = Fintype.card I := by
  rw [unramifiedSatakeFrobCharpoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact _root_.mul_one _

private lemma reflect_prod_of_natDegree_le_one {k I : Type*} [CommRing k] (S : Finset I)
    (f : I → k[X]) (hf : ∀ i ∈ S, (f i).natDegree ≤ 1) :
    (∏ i ∈ S, f i).reflect S.card = ∏ i ∈ S, (f i).reflect 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS_deg : (∏ i ∈ S, f i).natDegree ≤ S.card := by
      refine (Polynomial.natDegree_prod_le S f).trans ?_
      simpa using Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_comm, Polynomial.reflect_mul _ _ (hf a (Finset.mem_insert_self a S)) hS_deg,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma natDegree_one_sub_C_mul_X_le {k : Type*} [CommRing k] (a : k) :
    (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 ≠ m := by omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  simp [hm0, hm1]

private lemma reflect_one_sub_C_mul_X {k : Type*} [CommRing k] (a : k) :
    (1 - Polynomial.C a * Polynomial.X).reflect 1 = Polynomial.X - Polynomial.C a := by
  have h : (1 - Polynomial.C a * Polynomial.X : k[X]) = 1 - Polynomial.C a * Polynomial.X ^ 1 := by
    rw [pow_one]
  rw [h, Polynomial.reflect_sub, Polynomial.reflect_one, Polynomial.reflect_C_mul_X_pow, pow_one,
    Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, _root_.mul_one]

/-- **Reflection correspondence with `satakeInvLPoly`**: for any scalar `s : k`,
`unramifiedSatakeFrobCharpoly s χ μ` equals the `Fintype.card I`-reflection of
`(satakeInvLPoly χ μ).comp (C s * X)`. -/
theorem unramifiedSatakeFrobCharpoly_eq_reflect_satakeInvLPoly {Λ k I : Type*} [Monoid Λ]
    [CommRing k] [Fintype I] (s : k) (χ : Λ →* kˣ) (μ : I → Λ) :
    unramifiedSatakeFrobCharpoly s χ μ =
      ((satakeInvLPoly χ μ).comp (Polynomial.C s * Polynomial.X)).reflect (Fintype.card I) := by
  rw [satakeInvLPoly_def, Polynomial.prod_comp]
  have hcomp : ∀ i : I,
      (1 - Polynomial.C (χ (μ i) : k) * Polynomial.X).comp (Polynomial.C s * Polynomial.X) =
        1 - Polynomial.C (s * (χ (μ i) : k)) * Polynomial.X := fun i ↦ by
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.C_mul]
    ring
  simp_rw [hcomp]
  rw [← Finset.card_univ,
    reflect_prod_of_natDegree_le_one Finset.univ _ fun i _ ↦ natDegree_one_sub_C_mul_X_le _]
  rw [unramifiedSatakeFrobCharpoly_def]
  exact Finset.prod_congr rfl fun i _ ↦ (reflect_one_sub_C_mul_X _).symm

/-- At `s = 1`, the `Fintype.card I`-reflection of `satakeInvLPoly χ μ` equals
`unramifiedSatakeFrobCharpoly 1 χ μ`. -/
theorem reflect_satakeInvLPoly_eq_unramifiedSatakeFrobCharpoly_one {Λ k I : Type*} [Monoid Λ]
    [CommRing k] [Fintype I] (χ : Λ →* kˣ) (μ : I → Λ) :
    (satakeInvLPoly χ μ).reflect (Fintype.card I) = unramifiedSatakeFrobCharpoly 1 χ μ := by
  simpa using (unramifiedSatakeFrobCharpoly_eq_reflect_satakeInvLPoly 1 χ μ).symm

/-- **Satake parameter uniqueness from `unramifiedSatakeFrobCharpoly`**: over an integral domain `k`
and for a nonzero scale `s : k`, equality of unramified Frobenius–Satake characteristic polynomials
forces the unit values `χ₁ (μ₁ i)` and `χ₂ (μ₂ i)` to agree up to a permutation of `I`. -/
theorem satakeParameters_perm_unique_of_unramifiedSatakeFrobCharpoly_eq
    {Λ₁ Λ₂ k I : Type*} [Monoid Λ₁] [Monoid Λ₂] [CommRing k] [IsDomain k] [Fintype I]
    {s : k} (hs : s ≠ 0) {χ₁ : Λ₁ →* kˣ} {μ₁ : I → Λ₁} {χ₂ : Λ₂ →* kˣ} {μ₂ : I → Λ₂}
    (h : unramifiedSatakeFrobCharpoly s χ₁ μ₁ = unramifiedSatakeFrobCharpoly s χ₂ μ₂) :
    ∃ σ : Equiv.Perm I, ∀ i : I, χ₁ (μ₁ (σ i)) = χ₂ (μ₂ i) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have h1 :
      unramifiedSatakeFrobCharpoly s χ₁ μ₁ =
        ∏ j : Fin (Fintype.card I),
          (Polynomial.X - Polynomial.C (s * (χ₁ (μ₁ (e.symm j)) : k))) := by
    rw [unramifiedSatakeFrobCharpoly_def]
    exact Fintype.prod_equiv e _ _ fun i ↦ by simp
  have h2 :
      unramifiedSatakeFrobCharpoly s χ₂ μ₂ =
        ∏ j : Fin (Fintype.card I),
          (Polynomial.X - Polynomial.C (s * (χ₂ (μ₂ (e.symm j)) : k))) := by
    rw [unramifiedSatakeFrobCharpoly_def]
    exact Fintype.prod_equiv e _ _ fun i ↦ by simp
  rw [h1, h2] at h
  obtain ⟨τ, hτ⟩ := AlgebraicGeometry.satakeParameters_perm_unique_of_charpoly_eq h
  refine ⟨(e.trans τ).trans e.symm, fun i ↦ ?_⟩
  apply Units.ext
  have hval := hτ (e i)
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hval ⊢
  exact mul_left_cancel₀ hs hval

end UnramifiedSatakeFrobCharpoly

end HeckeCosetModule

/-! ### Spherical Eichler–Shimura matching with Weil–Deligne inverse L-factors -/

namespace Matrix.GeneralLinearGroup

open ValuativeRel IsNonarchimedeanLocalField
open scoped HeckeCosetModule

section SphericalWeilDeligneMatching

/-- The spherical Satake character scaled by `(sqrtQ) ^ ((n - 1) * ∑ i, λ_i)` on
`Multiplicative (Fin n → ℤ)`. -/
@[expose] noncomputable def sphericalSatakeScaledChar (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (n : ℕ) (sqrtQ : Rˣ) (χ : Multiplicative (Fin n → ℤ) →* Aˣ) :
    Multiplicative (Fin n → ℤ) →* Aˣ where
  toFun lam :=
    (Units.map (algebraMap R A).toMonoidHom sqrtQ) ^
      (((n - 1 : ℕ) : ℤ) * ∑ i : Fin n, Multiplicative.toAdd lam i) * χ lam
  map_one' := by simp
  map_mul' lam₁ lam₂ := by
    simp only [toAdd_mul, Pi.add_apply, Finset.sum_add_distrib, _root_.mul_add, _root_.zpow_add,
      map_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- Unfolded definition of `Matrix.GeneralLinearGroup.sphericalSatakeScaledChar`. -/
theorem sphericalSatakeScaledChar_def (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (sqrtQ : Rˣ) (χ : Multiplicative (Fin n → ℤ) →* Aˣ) :
    sphericalSatakeScaledChar R A n sqrtQ χ =
      { toFun := fun lam ↦
          (Units.map (algebraMap R A).toMonoidHom sqrtQ) ^
            (((n - 1 : ℕ) : ℤ) * ∑ i : Fin n, Multiplicative.toAdd lam i) * χ lam
        map_one' := by simp
        map_mul' := fun lam₁ lam₂ ↦ by
          simp only [toAdd_mul, Pi.add_apply, Finset.sum_add_distrib, _root_.mul_add,
            _root_.zpow_add, map_mul]
          exact mul_mul_mul_comm _ _ _ _ } :=
  rfl

/-- Evaluation of `sphericalSatakeScaledChar R A n sqrtQ χ` on `lam`. -/
@[simp, grind =]
theorem sphericalSatakeScaledChar_apply (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (sqrtQ : Rˣ) (χ : Multiplicative (Fin n → ℤ) →* Aˣ)
    (lam : Multiplicative (Fin n → ℤ)) :
    sphericalSatakeScaledChar R A n sqrtQ χ lam =
      (Units.map (algebraMap R A).toMonoidHom sqrtQ) ^
        (((n - 1 : ℕ) : ℤ) * ∑ i : Fin n, Multiplicative.toAdd lam i) * χ lam :=
  rfl

/-- Evaluating `sphericalSatakeScaledChar` on the `i`-th basis coweight
`Multiplicative.ofAdd (Pi.single i (1 : ℤ))` scales `χ` by `algebraMap R A ((sqrtQ : R) ^ (n - 1))`.
-/
@[grind =]
theorem coe_sphericalSatakeScaledChar_single (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (sqrtQ : Rˣ) (χ : Multiplicative (Fin n → ℤ) →* Aˣ) (i : Fin n) :
    (sphericalSatakeScaledChar R A n sqrtQ χ
        (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : A) =
      algebraMap R A ((sqrtQ : R) ^ (n - 1)) *
        (χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : A) := by
  rw [sphericalSatakeScaledChar_apply]
  have hsum :
      (∑ j : Fin n, Multiplicative.toAdd (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) j) = 1 := by
    simp
  rw [hsum, mul_one, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map]
  change (algebraMap R A (sqrtQ : R)) ^ (n - 1) * _ = _
  rw [map_pow]

/-- **Spherical Eichler–Shimura matching with Weil–Deligne inverse `L`-factors**:
for `μ i = Multiplicative.ofAdd (Pi.single i (1 : ℤ))` and
`χ' = sphericalSatakeScaledChar R A n sqrtQ χ`, the degree-`n` reflection of the Weil–Deligne
inverse local `L`-factor of `HeckeCosetModule.unramifiedSatakeRep χ' μ d` agrees with the
specialization of `sphericalEichlerShimuraPoly F R (n := n) ϖ` along `χ`. -/
theorem weilDeligneInvLFactor_eq_satakeInvLPoly_spherical (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    {Γ : Type*} [Group Γ] {I₀ : Subgroup Γ} [I₀.Normal]
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) {Φ : Γ}
    (hΦ : d Φ = Multiplicative.ofAdd 1)
    (χ : Multiplicative (Fin n → ℤ) →* Aˣ) (ω : Γ →* Aˣ) :
    let μ : Fin n → Multiplicative (Fin n → ℤ) :=
      fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
    let χ' := sphericalSatakeScaledChar R A n sqrtQ χ
    let ρ := HeckeCosetModule.unramifiedSatakeRep χ' μ d
    let _ : Module.Finite A (Representation.unramifiedMonodromySubmodule I₀ ρ 0) :=
      HeckeCosetModule.moduleFinite_unramifiedSatakeRep hI₀ χ' μ
    let _ : Module.Projective A (Representation.unramifiedMonodromySubmodule I₀ ρ 0) :=
      HeckeCosetModule.moduleProjective_unramifiedSatakeRep hI₀ χ' μ
    (Representation.weilDeligneInvLFactor I₀ (Representation.isMonodromy_zero ω ρ) Φ).reflect n =
      (sphericalEichlerShimuraPoly F R (n := n) ϖ).map
        ((MonoidAlgebra.lift R A (Multiplicative (Fin n → ℤ))
          ((Units.coeHom A).comp χ)).toRingHom.comp
          (glSphericalSatakeTransform F R n sqrtQ).toRingHom) := by
  let μ : Fin n → Multiplicative (Fin n → ℤ) := fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
  let χ' := sphericalSatakeScaledChar R A n sqrtQ χ
  let ρ := HeckeCosetModule.unramifiedSatakeRep χ' μ d
  let _ : Module.Finite A (Representation.unramifiedMonodromySubmodule I₀ ρ 0) :=
    HeckeCosetModule.moduleFinite_unramifiedSatakeRep hI₀ χ' μ
  let _ : Module.Projective A (Representation.unramifiedMonodromySubmodule I₀ ρ 0) :=
    HeckeCosetModule.moduleProjective_unramifiedSatakeRep hI₀ χ' μ
  have href := HeckeCosetModule.reflect_satakeInvLPoly_eq_unramifiedSatakeFrobCharpoly_one χ' μ
  rw [Fintype.card_fin] at href
  change (Representation.weilDeligneInvLFactor I₀ (Representation.isMonodromy_zero ω ρ) Φ).reflect
    n = _
  rw [HeckeCosetModule.weilDeligneInvLFactor_unramifiedSatakeRep hI₀ hΦ χ' μ ω, href,
    HeckeCosetModule.unramifiedSatakeFrobCharpoly_def,
    eval_satakeTransform_sphericalEichlerShimuraPoly F R A hϖ sqrtQ hsqrt χ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [χ', μ]

/-- **Dual spherical Eichler–Shimura matching with Weil–Deligne inverse `L`-factors**:
for `μ i = Multiplicative.ofAdd (Pi.single i (1 : ℤ))` and
`χDual = sphericalSatakeScaledChar R A n sqrtQ χ⁻¹`, the degree-`n` reflection of the
Weil–Deligne inverse local `L`-factor of `HeckeCosetModule.unramifiedSatakeRep χDual μ d`
agrees with the specialization of `sphericalDualEichlerShimuraPoly F R (n := n) ϖ` along `χ`. -/
theorem weilDeligneInvLFactor_eq_satakeInvLPoly_sphericalDual (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    {Γ : Type*} [Group Γ] {I₀ : Subgroup Γ} [I₀.Normal]
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) {Φ : Γ}
    (hΦ : d Φ = Multiplicative.ofAdd 1)
    (χ : Multiplicative (Fin n → ℤ) →* Aˣ) (ω : Γ →* Aˣ) :
    let μ : Fin n → Multiplicative (Fin n → ℤ) :=
      fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
    let χDual := sphericalSatakeScaledChar R A n sqrtQ χ⁻¹
    let ρDual := HeckeCosetModule.unramifiedSatakeRep χDual μ d
    let _ : Module.Finite A (Representation.unramifiedMonodromySubmodule I₀ ρDual 0) :=
      HeckeCosetModule.moduleFinite_unramifiedSatakeRep hI₀ χDual μ
    let _ : Module.Projective A (Representation.unramifiedMonodromySubmodule I₀ ρDual 0) :=
      HeckeCosetModule.moduleProjective_unramifiedSatakeRep hI₀ χDual μ
    (Representation.weilDeligneInvLFactor I₀
        (Representation.isMonodromy_zero ω ρDual) Φ).reflect n =
      (sphericalDualEichlerShimuraPoly F R (n := n) ϖ).map
        ((MonoidAlgebra.lift R A (Multiplicative (Fin n → ℤ))
          ((Units.coeHom A).comp χ)).toRingHom.comp
          (glSphericalSatakeTransform F R n sqrtQ).toRingHom) := by
  let μ : Fin n → Multiplicative (Fin n → ℤ) := fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
  let χDual := sphericalSatakeScaledChar R A n sqrtQ χ⁻¹
  let ρDual := HeckeCosetModule.unramifiedSatakeRep χDual μ d
  let _ : Module.Finite A (Representation.unramifiedMonodromySubmodule I₀ ρDual 0) :=
    HeckeCosetModule.moduleFinite_unramifiedSatakeRep hI₀ χDual μ
  let _ : Module.Projective A (Representation.unramifiedMonodromySubmodule I₀ ρDual 0) :=
    HeckeCosetModule.moduleProjective_unramifiedSatakeRep hI₀ χDual μ
  have href := HeckeCosetModule.reflect_satakeInvLPoly_eq_unramifiedSatakeFrobCharpoly_one χDual μ
  rw [Fintype.card_fin] at href
  change (Representation.weilDeligneInvLFactor I₀
    (Representation.isMonodromy_zero ω ρDual) Φ).reflect n = _
  rw [HeckeCosetModule.weilDeligneInvLFactor_unramifiedSatakeRep hI₀ hΦ χDual μ ω, href,
    HeckeCosetModule.unramifiedSatakeFrobCharpoly_def,
    eval_satakeTransform_sphericalDualEichlerShimuraPoly F R A hϖ sqrtQ hsqrt χ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [χDual, μ]

end SphericalWeilDeligneMatching

end Matrix.GeneralLinearGroup

/-! ### Cyclotomic Tate twists on Galois representations and unramified L-factors -/

namespace Representation

section CyclotomicTateTwist

/-- The `r`-th power of the `p`-adic cyclotomic character `TauCeti.localCyclotomicCharacter p K`
mapped into an arbitrary `ℤ_[p]`-algebra `A`. -/
@[expose] noncomputable def localCyclotomicPowChar (p : ℕ) [Fact p.Prime] (K A : Type*) [Field K]
    [CommRing A] [Algebra ℤ_[p] A] (r : ℤ) : Field.absoluteGaloisGroup K →* Aˣ where
  toFun σ :=
    (Units.map (algebraMap ℤ_[p] A).toMonoidHom (TauCeti.localCyclotomicCharacter p K σ)) ^ r
  map_one' := by rw [map_one, map_one, one_zpow]
  map_mul' σ τ := by rw [map_mul, map_mul, mul_zpow]

/-- Unfolded definition of `Representation.localCyclotomicPowChar`. -/
theorem localCyclotomicPowChar_def (p : ℕ) [Fact p.Prime] (K A : Type*) [Field K]
    [CommRing A] [Algebra ℤ_[p] A] (r : ℤ) :
    localCyclotomicPowChar p K A r =
      { toFun := fun σ ↦
          (Units.map (algebraMap ℤ_[p] A).toMonoidHom
            (TauCeti.localCyclotomicCharacter p K σ)) ^ r
        map_one' := by rw [map_one, map_one, one_zpow]
        map_mul' := fun σ τ ↦ by rw [map_mul, map_mul, mul_zpow] } :=
  rfl

/-- Evaluation of `localCyclotomicPowChar p K A r` at `σ`. -/
@[simp, grind =]
theorem localCyclotomicPowChar_apply (p : ℕ) [Fact p.Prime] (K A : Type*) [Field K]
    [CommRing A] [Algebra ℤ_[p] A] (r : ℤ) (σ : Field.absoluteGaloisGroup K) :
    localCyclotomicPowChar p K A r σ =
      (Units.map (algebraMap ℤ_[p] A).toMonoidHom
        (TauCeti.localCyclotomicCharacter p K σ)) ^ r :=
  rfl

/-- Any element in the kernel of `TauCeti.localCyclotomicCharacter p K` also lies in the kernel
of `localCyclotomicPowChar p K A r`. -/
theorem ker_localCyclotomicCharacter_le_ker_localCyclotomicPowChar (p : ℕ) [Fact p.Prime]
    (K A : Type*) [Field K] [CommRing A] [Algebra ℤ_[p] A] (r : ℤ) :
    (TauCeti.localCyclotomicCharacter p K).ker ≤ (localCyclotomicPowChar p K A r).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  simp [localCyclotomicPowChar_apply, hσ]

private lemma coeff_charpolyRev_smul_matrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (c : R) (M : Matrix ι ι R) (m : ℕ) :
    (c • M).charpolyRev.coeff m = c ^ m * M.charpolyRev.coeff m := by
  rw [Matrix.coeff_charpolyRev, Matrix.coeff_charpolyRev]
  have hsum :
      (∑ s ∈ Finset.univ.powersetCard m,
          ((c • M).submatrix (Subtype.val : s → ι) Subtype.val).det) =
        c ^ m * ∑ s ∈ Finset.univ.powersetCard m,
          (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.det_smul, Fintype.card_coe,
      (Finset.mem_powersetCard.mp hs).2]
  rw [hsum]; ring

private lemma coeff_comp_C_mul_X_local {A : Type*} [CommRing A] (H : A[X]) (c : A) (m : ℕ) :
    (H.comp (Polynomial.C c * Polynomial.X)).coeff m = H.coeff m * c ^ m := by
  nth_rw 1 [Polynomial.as_sum_support_C_mul_X_pow H]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ H.support,
      ((Polynomial.C (H.coeff j) * Polynomial.X ^ j).comp
        (Polynomial.C c * Polynomial.X)).coeff m =
        if j = m then H.coeff m * c ^ m else 0 := fun j _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm, Ne.symm hjm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ H.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h ↦ absurd hm h
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ m from fun h ↦ hm (h ▸ hj)]]
    rw [Polynomial.notMem_support_iff.mp hm, zero_mul]

private lemma projectiveCharpolyRev_smul {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] (c : A) (f : Module.End A M) :
    LinearMap.projectiveCharpolyRev (c • f) =
      (LinearMap.projectiveCharpolyRev f).comp (Polynomial.C c * Polynomial.X) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basisFun A (Fin n)) π σ h,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basisFun A (Fin n)) π σ h]
  have hcomp : σ ∘ₗ (c • f) ∘ₗ π = c • (σ ∘ₗ f ∘ₗ π) := by ext x; simp
  rw [hcomp, map_smul]
  ext m
  rw [coeff_charpolyRev_smul_matrix, coeff_comp_C_mul_X_local, mul_comm]

/-- Twisting a finite projective Galois representation `ρ` by `localCyclotomicPowChar p K A r`
rescales the variable of `LinearMap.projectiveCharpolyRev (ρ g)` by the cyclotomic value
`(localCyclotomicPowChar p K A r g : A)`. -/
theorem projectiveCharpolyRev_charTwist_localCyclotomic (p : ℕ) [Fact p.Prime] (K A : Type*)
    [Field K] [CommRing A] [Algebra ℤ_[p] A] (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module A V] [Module.Finite A V] [Module.Projective A V]
    (ρ : Representation A (Field.absoluteGaloisGroup K) V)
    (g : Field.absoluteGaloisGroup K) :
    LinearMap.projectiveCharpolyRev ((ρ.charTwist (localCyclotomicPowChar p K A r)) g) =
      (LinearMap.projectiveCharpolyRev (ρ g)).comp
        (Polynomial.C (localCyclotomicPowChar p K A r g : A) * Polynomial.X) := by
  rw [charTwist_apply]
  exact projectiveCharpolyRev_smul _ (ρ g)

/-- Twisting by `localCyclotomicPowChar p K A r` preserves `Representation.IsMonodromy`. -/
theorem isMonodromy_charTwist_localCyclotomic_iff (p : ℕ) [Fact p.Prime] (K A : Type*)
    [Field K] [CommRing A] [Algebra ℤ_[p] A] (r : ℤ)
    (ω : Field.absoluteGaloisGroup K →* Aˣ)
    {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) (N : Module.End A V) :
    (ρ.charTwist (localCyclotomicPowChar p K A r)).IsMonodromy ω N ↔ ρ.IsMonodromy ω N :=
  isMonodromy_charTwist_iff (localCyclotomicPowChar p K A r) ω ρ N

/-- When `I₀ ≤ (TauCeti.localCyclotomicCharacter p K).ker`, twisting by
`localCyclotomicPowChar p K A r` leaves the unramified monodromy submodule unchanged. -/
theorem unramifiedMonodromySubmodule_charTwist_localCyclotomic_eq (p : ℕ) [Fact p.Prime]
    (K A : Type*) [Field K] [CommRing A] [Algebra ℤ_[p] A] (r : ℤ)
    {I₀ : Subgroup (Field.absoluteGaloisGroup K)}
    (hI₀ : I₀ ≤ (TauCeti.localCyclotomicCharacter p K).ker)
    {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) (N : Module.End A V) :
    unramifiedMonodromySubmodule I₀ (ρ.charTwist (localCyclotomicPowChar p K A r)) N =
      unramifiedMonodromySubmodule I₀ ρ N := by
  ext v
  simp only [mem_unramifiedMonodromySubmodule_iff, charTwist_apply_apply]
  refine and_congr_left' ⟨fun h σ hσ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · have hker : localCyclotomicPowChar p K A r σ = 1 :=
      ker_localCyclotomicCharacter_le_ker_localCyclotomicPowChar p K A r (hI₀ hσ)
    simpa [hker] using h σ hσ
  · have hker : localCyclotomicPowChar p K A r σ = 1 :=
      ker_localCyclotomicCharacter_le_ker_localCyclotomicPowChar p K A r (hI₀ hσ)
    simpa [hker] using h σ hσ

/-- **Tate twist scaling of Weil–Deligne inverse local `L`-factors**: when
`I₀ ≤ (TauCeti.localCyclotomicCharacter p K).ker`, twisting `(ρ, N)` by `localCyclotomicPowChar`
composes `weilDeligneInvLFactor I₀ hN Φ` with `C (localCyclotomicPowChar p K A r Φ : A) * X`. -/
theorem weilDeligneInvLFactor_charTwist_localCyclotomic_unramified (p : ℕ) [Fact p.Prime]
    (K A : Type*) [Field K] [CommRing A] [Algebra ℤ_[p] A] (r : ℤ)
    {I₀ : Subgroup (Field.absoluteGaloisGroup K)} [I₀.Normal]
    (hI₀ : I₀ ≤ (TauCeti.localCyclotomicCharacter p K).ker)
    {ω : Field.absoluteGaloisGroup K →* Aˣ} {V : Type*} [AddCommGroup V] [Module A V]
    {ρ : Representation A (Field.absoluteGaloisGroup K) V} {N : Module.End A V}
    (hN : ρ.IsMonodromy ω N) (Φ : Field.absoluteGaloisGroup K)
    [Module.Finite A (unramifiedMonodromySubmodule I₀ ρ N)]
    [Module.Projective A (unramifiedMonodromySubmodule I₀ ρ N)]
    [Module.Finite A
      (unramifiedMonodromySubmodule I₀ (ρ.charTwist (localCyclotomicPowChar p K A r)) N)]
    [Module.Projective A
      (unramifiedMonodromySubmodule I₀ (ρ.charTwist (localCyclotomicPowChar p K A r)) N)] :
    weilDeligneInvLFactor I₀
        ((isMonodromy_charTwist_localCyclotomic_iff p K A r ω ρ N).mpr hN) Φ =
      (weilDeligneInvLFactor I₀ hN Φ).comp
        (Polynomial.C (localCyclotomicPowChar p K A r Φ : A) * Polynomial.X) := by
  let e := LinearEquiv.ofEq _ _
    (unramifiedMonodromySubmodule_charTwist_localCyclotomic_eq p K A r hI₀ ρ N)
  let hN' := (isMonodromy_charTwist_localCyclotomic_iff p K A r ω ρ N).mpr hN
  have hcomp : ∀ v :
      unramifiedMonodromySubmodule I₀ (ρ.charTwist (localCyclotomicPowChar p K A r)) N,
      ((localCyclotomicPowChar p K A r Φ : A) • frobeniusUnramifiedEndo I₀ hN Φ) (e v) =
        e (frobeniusUnramifiedEndo I₀ hN' Φ v) := by
    intro v
    apply Subtype.ext
    simp [e]
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (θ := RingHom.id A) (θ' := RingHom.id A) e
    (f := frobeniusUnramifiedEndo I₀ hN' Φ)
    (g := (localCyclotomicPowChar p K A r Φ : A) • frobeniusUnramifiedEndo I₀ hN Φ) hcomp
  rw [Polynomial.map_id] at hmap
  rw [weilDeligneInvLFactor_def, ← hmap, projectiveCharpolyRev_smul, ← weilDeligneInvLFactor_def]

end CyclotomicTateTwist

end Representation

namespace HeckeCosetModule

/-- **Tate twist matching for unramified Satake Frobenius characteristic polynomials**:
reflecting the twisted Weil–Deligne inverse `L`-factor of `(unramifiedSatakeRep χ μ d, 0)` at
`Fintype.card I` yields `unramifiedSatakeFrobCharpoly (localCyclotomicPowChar p K A r Φ : A) χ μ`.
-/
theorem reflect_weilDeligneInvLFactor_charTwist_localCyclotomic_unramifiedSatakeRep
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] {Λ A I : Type*} [Monoid Λ] [CommRing A]
    [Algebra ℤ_[p] A] [Fintype I] (r : ℤ)
    {I₀ : Subgroup (Field.absoluteGaloisGroup K)} [I₀.Normal]
    {d : Field.absoluteGaloisGroup K →* Multiplicative ℤ}
    (hI₀_d : I₀ ≤ d.ker) (hI₀_cyc : I₀ ≤ (TauCeti.localCyclotomicCharacter p K).ker)
    {Φ : Field.absoluteGaloisGroup K} (hΦ : d Φ = Multiplicative.ofAdd 1)
    (χ : Λ →* Aˣ) (μ : I → Λ) (ω : Field.absoluteGaloisGroup K →* Aˣ)
    [Module.Finite A (Representation.unramifiedMonodromySubmodule I₀
      (unramifiedSatakeRep χ μ d) 0)]
    [Module.Projective A (Representation.unramifiedMonodromySubmodule I₀
      (unramifiedSatakeRep χ μ d) 0)]
    [Module.Finite A (Representation.unramifiedMonodromySubmodule I₀
      ((unramifiedSatakeRep χ μ d).charTwist
        (Representation.localCyclotomicPowChar p K A r)) 0)]
    [Module.Projective A (Representation.unramifiedMonodromySubmodule I₀
      ((unramifiedSatakeRep χ μ d).charTwist
        (Representation.localCyclotomicPowChar p K A r)) 0)] :
    (Representation.weilDeligneInvLFactor I₀
        ((Representation.isMonodromy_charTwist_localCyclotomic_iff p K A r ω
          (unramifiedSatakeRep χ μ d) 0).mpr
          (Representation.isMonodromy_zero ω (unramifiedSatakeRep χ μ d))) Φ).reflect
        (Fintype.card I) =
      unramifiedSatakeFrobCharpoly
        (Representation.localCyclotomicPowChar p K A r Φ : A) χ μ := by
  rw [Representation.weilDeligneInvLFactor_charTwist_localCyclotomic_unramified p K A r hI₀_cyc
      (hN := Representation.isMonodromy_zero ω (unramifiedSatakeRep χ μ d)),
    weilDeligneInvLFactor_unramifiedSatakeRep hI₀_d hΦ χ μ ω,
    ← unramifiedSatakeFrobCharpoly_eq_reflect_satakeInvLPoly]

end HeckeCosetModule

/-! ### Clozel–Harris–Taylor temperedness, weight shifts, and Weil trace bounds -/

namespace Module.End

section TemperednessAndWeights

variable {E V I : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- **Clozel–Harris–Taylor temperedness equivalence (central weight `wξ`)**: for an operator `F`
whose eigenvalues are `{s * x i | i : I}` with `‖ι s‖ = q ^ ((n - 1 + wξ) / 2)` (`q > 0`),
$\iota$-punctual purity of weight `(n : ℤ) - 1 + wξ` holds iff `‖ι (x i)‖ = 1` for all `i`. -/
theorem isIotaPunctuallyPure_iff_satakeTempered_weight (ι : E →+* ℂ) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (wξ : ℤ) {s : E} {x : I → E}
    (hs : ‖ι s‖ = (q : ℝ) ^ (((n : ℝ) - 1 + (wξ : ℝ)) / 2))
    {F : V →ₗ[E] V} (heig : ∀ α : E, HasEigenvalue F α ↔ ∃ i : I, α = s * x i) :
    IsIotaPunctuallyPure ι q 1 ((n : ℤ) - 1 + wξ) F ↔ ∀ i : I, ‖ι (x i)‖ = 1 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let target : ℝ := (q : ℝ) ^ (((n : ℝ) - 1 + (wξ : ℝ)) / 2)
  have ht_pos : 0 < target := Real.rpow_pos_of_pos hq_pos _
  have hwt : (q : ℝ) ^ (((1 : ℕ) : ℝ) * (((n : ℤ) - 1 + wξ : ℤ) : ℝ) / 2) = target := by
    simp only [target]
    congr 1
    push_cast
    ring
  rw [isIotaPunctuallyPure_iff, hwt]
  constructor
  · intro hpure i
    have hval := hpure (s * x i) ((heig (s * x i)).mpr ⟨i, rfl⟩)
    rw [map_mul, norm_mul, hs] at hval
    exact mul_left_cancel₀ ht_pos.ne' (hval.trans (mul_one target).symm)
  · intro hnorm α hα
    obtain ⟨i, rfl⟩ := (heig α).mp hα
    rw [map_mul, norm_mul, hs, hnorm i, mul_one]

/-- **Clozel–Harris–Taylor temperedness equivalence (`wξ = 0`)**: $\iota$-punctual purity of
weight `(n : ℤ) - 1` holds iff `‖ι (x i)‖ = 1` for all `i : I`. -/
theorem isIotaPunctuallyPure_iff_satakeTempered (ι : E →+* ℂ) {q : ℕ} (hq : 0 < q) (n : ℕ)
    {s : E} {x : I → E} (hs : ‖ι s‖ = (q : ℝ) ^ (((n : ℝ) - 1) / 2))
    {F : V →ₗ[E] V} (heig : ∀ α : E, HasEigenvalue F α ↔ ∃ i : I, α = s * x i) :
    IsIotaPunctuallyPure ι q 1 ((n : ℤ) - 1) F ↔ ∀ i : I, ‖ι (x i)‖ = 1 := by
  simpa using isIotaPunctuallyPure_iff_satakeTempered_weight ι hq n 0 (by simpa using hs) heig

private lemma hasEigenvalue_iff_exists_of_charpoly_eq [FiniteDimensional E V] [Fintype I]
    {F : V →ₗ[E] V} {c : I → E}
    (hchar : F.charpoly = ∏ i : I, (Polynomial.X - Polynomial.C (c i))) (α : E) :
    HasEigenvalue F α ↔ ∃ i : I, α = c i := by
  rw [hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar, Polynomial.eval_prod]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- **Split characteristic polynomial temperedness equivalence**: when `F.charpoly` splits as
`∏ i : I, (X - C (s * x i))`, $\iota$-punctual purity of weight `(n : ℤ) - 1 + wξ` holds iff
`‖ι (x i)‖ = 1` for all `i`. -/
theorem isIotaPunctuallyPure_iff_satakeTempered_of_charpoly_eq [FiniteDimensional E V] [Fintype I]
    (ι : E →+* ℂ) {q : ℕ} (hq : 0 < q) (n : ℕ) (wξ : ℤ) {s : E} {x : I → E}
    (hs : ‖ι s‖ = (q : ℝ) ^ (((n : ℝ) - 1 + (wξ : ℝ)) / 2))
    {F : V →ₗ[E] V} (hchar : F.charpoly = ∏ i : I, (Polynomial.X - Polynomial.C (s * x i))) :
    IsIotaPunctuallyPure ι q 1 ((n : ℤ) - 1 + wξ) F ↔ ∀ i : I, ‖ι (x i)‖ = 1 :=
  isIotaPunctuallyPure_iff_satakeTempered_weight ι hq n wξ hs
    (hasEigenvalue_iff_exists_of_charpoly_eq hchar)

/-- **Universal Clozel–Harris–Taylor temperedness across all embeddings `ι : E →+* ℂ`**:
`F` is $\iota$-punctually pure of weight `(n : ℤ) - 1 + wξ` for every `ι : E →+* ℂ` iff
`‖ι (x i)‖ = 1` for every `ι : E →+* ℂ` and every `i : I`. -/
theorem forall_isIotaPunctuallyPure_iff_satakeTempered_weight {q : ℕ} (hq : 0 < q) (n : ℕ)
    (wξ : ℤ) {s : E} {x : I → E}
    (hs : ∀ ι : E →+* ℂ, ‖ι s‖ = (q : ℝ) ^ (((n : ℝ) - 1 + (wξ : ℝ)) / 2))
    {F : V →ₗ[E] V} (heig : ∀ α : E, HasEigenvalue F α ↔ ∃ i : I, α = s * x i) :
    (∀ ι : E →+* ℂ, IsIotaPunctuallyPure ι q 1 ((n : ℤ) - 1 + wξ) F) ↔
      ∀ (ι : E →+* ℂ) (i : I), ‖ι (x i)‖ = 1 :=
  forall_congr' fun ι ↦ isIotaPunctuallyPure_iff_satakeTempered_weight ι hq n wξ (hs ι) heig

/-- **Universal split-charpoly temperedness across all embeddings `ι : E →+* ℂ`**:
when `F.charpoly = ∏ i : I, (X - C (s * x i))`, `F` is $\iota$-punctually pure of weight
`(n : ℤ) - 1 + wξ` for every `ι : E →+* ℂ` iff `‖ι (x i)‖ = 1` for every `ι` and `i`. -/
theorem forall_isIotaPunctuallyPure_iff_satakeTempered_of_charpoly_eq [FiniteDimensional E V]
    [Fintype I] {q : ℕ} (hq : 0 < q) (n : ℕ) (wξ : ℤ) {s : E} {x : I → E}
    (hs : ∀ ι : E →+* ℂ, ‖ι s‖ = (q : ℝ) ^ (((n : ℝ) - 1 + (wξ : ℝ)) / 2))
    {F : V →ₗ[E] V} (hchar : F.charpoly = ∏ i : I, (Polynomial.X - Polynomial.C (s * x i))) :
    (∀ ι : E →+* ℂ, IsIotaPunctuallyPure ι q 1 ((n : ℤ) - 1 + wξ) F) ↔
      ∀ (ι : E →+* ℂ) (i : I), ‖ι (x i)‖ = 1 :=
  forall_congr' fun ι ↦
    isIotaPunctuallyPure_iff_satakeTempered_of_charpoly_eq ι hq n wξ (hs ι) hchar

private lemma norm_sqrtQ_eq (ι : E →+* ℂ) {q : ℕ} {sqrtQ : E} (hsq : sqrtQ ^ 2 = (q : E)) :
    ‖ι sqrtQ‖ = Real.sqrt (q : ℝ) := by
  have hnorm_sq : ‖ι sqrtQ‖ ^ 2 = (q : ℝ) := by
    rw [← norm_pow, ← map_pow, hsq, map_natCast, Complex.norm_natCast]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- When `sqrtQ ^ 2 = (q : E)` and `1 ≤ n`, `‖ι (sqrtQ ^ (n - 1))‖ = q ^ ((n - 1) / 2)`. -/
theorem norm_pow_sub_one_of_sq_eq (ι : E →+* ℂ) {q n : ℕ} (hn : 1 ≤ n) {sqrtQ : E}
    (hsq : sqrtQ ^ 2 = (q : E)) :
    ‖ι (sqrtQ ^ (n - 1))‖ = (q : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  rw [map_pow, norm_pow, norm_sqrtQ_eq ι hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  rw [Nat.cast_sub hn, Nat.cast_one]
  ring

private lemma hasEigenvalue_smul_iff_local {c : E} (hc : c ≠ 0) (F : V →ₗ[E] V) (β : E) :
    HasEigenvalue (c • F) β ↔ HasEigenvalue F (c⁻¹ * β) := by
  rw [hasEigenvalue_iff, Submodule.ne_bot_iff, hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hne⟩
    refine ⟨v, mem_eigenspace_iff.mpr ?_, hne⟩
    have hFv := mem_eigenspace_iff.mp hv
    rw [LinearMap.smul_apply] at hFv
    calc
      F v = c⁻¹ • (c • F v) := by rw [inv_smul_smul₀ hc]
      _ = c⁻¹ • (β • v) := by rw [hFv]
      _ = (c⁻¹ * β) • v := smul_smul _ _ _
  · rintro ⟨v, hv, hne⟩
    refine ⟨v, mem_eigenspace_iff.mpr ?_, hne⟩
    have hFv := mem_eigenspace_iff.mp hv
    rw [LinearMap.smul_apply, hFv, smul_smul, mul_inv_cancel_left₀ hc]

private lemma sqrtQ_ne_zero_of_sq_eq (ι : E →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {sqrtQ : E}
    (hsq : sqrtQ ^ 2 = (q : E)) : sqrtQ ≠ 0 := by
  intro h0
  have hqC : (q : ℂ) = 0 := by
    rw [← map_natCast ι, ← hsq, h0, zero_pow (by decide), map_zero]
  have hq0 : q = 0 := by exact_mod_cast hqC
  omega

/-- **Square-root Frobenius weight shift**: given `1 ≤ q` and `sqrtQ ^ 2 = (q : E)`, rescaling `F`
by `sqrtQ ^ (k * d)` shifts $\iota$-punctual purity of weight `w` to weight `w + k`. -/
theorem isIotaPunctuallyPure_pow_shift_weight (ι : E →+* ℂ) {q d : ℕ} (hq : 1 ≤ q)
    {sqrtQ : E} (hsq : sqrtQ ^ 2 = (q : E)) (w : ℤ) (k : ℕ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q d (w + (k : ℤ)) ((sqrtQ ^ (k * d)) • F) ↔
      IsIotaPunctuallyPure ι q d w F := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsqrt_ne : sqrtQ ≠ 0 := sqrtQ_ne_zero_of_sq_eq ι hq hsq
  have hc_ne : sqrtQ ^ (k * d) ≠ 0 := pow_ne_zero _ hsqrt_ne
  have hnorm_c : ‖ι (sqrtQ ^ (k * d))‖ = (q : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2) := by
    rw [map_pow, norm_pow, norm_sqrtQ_eq ι hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hq_pos.le]
    congr 1
    push_cast
    ring
  have hc_pos : 0 < ‖ι (sqrtQ ^ (k * d))‖ := by
    rw [hnorm_c]
    exact Real.rpow_pos_of_pos hq_pos _
  have hexp :
      (q : ℝ) ^ ((d : ℝ) * ((w + (k : ℤ) : ℤ) : ℝ) / 2) =
        (q : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2) * (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := by
    rw [← Real.rpow_add hq_pos]
    congr 1
    push_cast
    ring
  rw [isIotaPunctuallyPure_iff, isIotaPunctuallyPure_iff]
  constructor
  · intro h α hα
    have hβ : HasEigenvalue ((sqrtQ ^ (k * d)) • F) (sqrtQ ^ (k * d) * α) := by
      rw [hasEigenvalue_smul_iff_local hc_ne, inv_mul_cancel_left₀ hc_ne]
      exact hα
    have hval := h _ hβ
    rw [map_mul, norm_mul, hnorm_c, hexp] at hval
    exact mul_left_cancel₀ (by rw [← hnorm_c]; exact hc_pos.ne') hval
  · intro h β hβ
    have hα : HasEigenvalue F ((sqrtQ ^ (k * d))⁻¹ * β) :=
      (hasEigenvalue_smul_iff_local hc_ne F β).mp hβ
    have hmul : β = sqrtQ ^ (k * d) * ((sqrtQ ^ (k * d))⁻¹ * β) :=
      (mul_inv_cancel_left₀ hc_ne β).symm
    rw [hmul, map_mul, norm_mul, hnorm_c, hexp, h _ hα]

/-- **Zero-weight specialization of the square-root Frobenius weight shift**:
rescaling a weight-`0` operator `F` by `sqrtQ ^ (k * d)` gives an operator of weight `k`. -/
theorem isIotaPunctuallyPure_pow_shift_weight_zero (ι : E →+* ℂ) {q d : ℕ} (hq : 1 ≤ q)
    {sqrtQ : E} (hsq : sqrtQ ^ 2 = (q : E)) (k : ℕ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q d (k : ℤ) ((sqrtQ ^ (k * d)) • F) ↔
      IsIotaPunctuallyPure ι q d 0 F := by
  simpa using isIotaPunctuallyPure_pow_shift_weight ι hq hsq 0 k F

/-- **Weil trace bound (split characteristic polynomial)**: if `F.charpoly.Splits` and `F` is
$\iota$-punctually pure of weight `w` at `(q, d)`, then
`‖ι (LinearMap.trace E V F)‖ ≤ finrank E V * q ^ (d * w / 2)`. -/
theorem norm_trace_le_of_isIotaPunctuallyPure [FiniteDimensional E V] (ι : E →+* ℂ)
    {q d : ℕ} {w : ℤ} {F : V →ₗ[E] V} (hsplit : F.charpoly.Splits)
    (hpure : IsIotaPunctuallyPure ι q d w F) :
    ‖ι (LinearMap.trace E V F)‖ ≤
      (Module.finrank E V : ℝ) * (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := by
  rw [trace_eq_sum_roots_charpoly_of_splits hsplit, map_multiset_sum]
  have hle :
      ‖(F.charpoly.roots.map ι).sum‖ ≤ (F.charpoly.roots.map fun α ↦ ‖ι α‖).sum := by
    simpa [Multiset.map_map] using norm_multiset_sum_le (F.charpoly.roots.map ι)
  refine hle.trans ?_
  have hmap :
      (F.charpoly.roots.map fun α ↦ ‖ι α‖) =
        F.charpoly.roots.map fun _ ↦ (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) := by
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hroot : F.charpoly.IsRoot α :=
      (Polynomial.mem_roots (LinearMap.charpoly_monic F).ne_zero).mp hα
    exact hpure α ((hasEigenvalue_iff_isRoot_charpoly F α).mpr hroot)
  rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
    ← hsplit.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

/-- **Weil trace bound (algebraically closed coefficient field)**: over `[IsAlgClosed E]`, every
$\iota$-punctually pure endomorphism `F` of weight `w` at `(q, d)` satisfies
`‖ι (LinearMap.trace E V F)‖ ≤ finrank E V * q ^ (d * w / 2)`. -/
theorem norm_trace_le_of_isIotaPunctuallyPure_of_isAlgClosed [IsAlgClosed E]
    [FiniteDimensional E V] (ι : E →+* ℂ) {q d : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (hpure : IsIotaPunctuallyPure ι q d w F) :
    ‖ι (LinearMap.trace E V F)‖ ≤
      (Module.finrank E V : ℝ) * (q : ℝ) ^ ((d : ℝ) * (w : ℝ) / 2) :=
  norm_trace_le_of_isIotaPunctuallyPure ι (IsAlgClosed.splits F.charpoly) hpure

/-- **Dual-weight eigenvalue product cancellation**: if `F₁` is pure of weight `w` and `F₂` is
pure of weight `-w` at `(q, d)` (`q > 0`), then every product `α * β` of eigenvalues `α` of `F₁`
and `β` of `F₂` satisfies `‖ι (α * β)‖ = 1`. -/
theorem norm_mul_eq_one_of_isIotaPunctuallyPure_neg {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module E V₁] [AddCommGroup V₂] [Module E V₂] {ι : E →+* ℂ} {q d : ℕ} (hq : 0 < q)
    {w : ℤ} {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (h₁ : IsIotaPunctuallyPure ι q d w F₁) (h₂ : IsIotaPunctuallyPure ι q d (-w) F₂)
    {α β : E} (hα : HasEigenvalue F₁ α) (hβ : HasEigenvalue F₂ β) :
    ‖ι (α * β)‖ = 1 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [map_mul, norm_mul, h₁ α hα, h₂ β hβ, ← Real.rpow_add hq_pos]
  have hexp : (d : ℝ) * (w : ℝ) / 2 + (d : ℝ) * ((-w : ℤ) : ℝ) / 2 = 0 := by
    push_cast; ring
  rw [hexp, Real.rpow_zero]

/-- **Dual-to-primal weight shift**: given `1 ≤ q` and `ι q_E = q`, twisting an operator `F` of
dual weight `-w` by `q_E ^ (w * d)` produces an operator of weight `w`. -/
theorem isIotaPunctuallyPure_zpow_smul_neg_weight {ι : E →+* ℂ} {q d : ℕ} {q_E : E}
    (hq : 1 ≤ q) (hq_E : ι q_E = q) (w : ℤ) (F : V →ₗ[E] V) :
    IsIotaPunctuallyPure ι q d w ((q_E ^ (w * (d : ℤ))) • F) ↔
      IsIotaPunctuallyPure ι q d (-w) F := by
  have h := isIotaPunctuallyPure_zpow_smul_iff (ι := ι) (d := d) hq hq_E (-w) (-w) F
  have hw : (-w - 2 * (-w) : ℤ) = w := by ring
  have hexp : (-((-w) * (d : ℤ)) : ℤ) = w * (d : ℤ) := by ring
  rwa [hw, hexp] at h

end TemperednessAndWeights

end Module.End

/-! ### Quadratic Weil numbers and CM conjugate-place dual purity -/

namespace WeilNumber

/-- If `z : ℂ` is a quadratic Weil `q`-number and every eigenvalue `α` of `F : V →ₗ[E] V` satisfies
the quadratic Weil polynomial `(ι α) ^ 2 - (z + star z) * (ι α) + q = 0`, then `F` is
$\iota$-punctually pure of weight `1` at `(q, 1)`. -/
theorem isIotaPunctuallyPure_of_isWeilQNumber_root {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] (ι : E →+* ℂ) {q : ℕ} {z : ℂ} (hz : IsWeilQNumber q z) {F : V →ₗ[E] V}
    (hroot : ∀ α : E, Module.End.HasEigenvalue F α →
      (ι α) ^ 2 - (z + star z) * (ι α) + (q : ℂ) = 0) :
    Module.End.IsIotaPunctuallyPure ι q 1 1 F := by
  intro α hα
  have hquad : (ι α - z) * (ι α - star z) = 0 := by
    calc
      (ι α - z) * (ι α - star z)
          = (ι α) ^ 2 - (z + star z) * (ι α) + z * star z := by ring
      _ = (ι α) ^ 2 - (z + star z) * (ι α) + (q : ℂ) := by rw [hz.mul_star]
      _ = 0 := hroot α hα
  have hnorm : ‖ι α‖ = Real.sqrt (q : ℝ) := by
    rcases mul_eq_zero.mp hquad with h | h
    · rw [sub_eq_zero.mp h, hz.norm_eq_sqrt]
    · rw [sub_eq_zero.mp h, norm_star, hz.norm_eq_sqrt]
  rw [hnorm, Real.sqrt_eq_rpow]
  congr 1
  norm_num

end WeilNumber

namespace NumberField.IsCMField

open IsDedekindDomain

/-- **CM conjugate-place dual purity and weight-shift cancellation**:
over a rational prime `ℓ` splitting completely in a CM number field `K` of degree `2 * f`,
`primesOverNat K ℓ` partitions into `f` disjoint conjugate pairs `(p j, q j)` with
`q j = conjHeightOneSpectrum K (p j)`. Whenever a family of Frobenius equivalences
`F v : V v ≃ₗ[E] V v` is $\iota$-punctually pure of weight `w` at `(q₀, 1)` for all
`v ∈ primesOverNat K ℓ`:
1. `F (p j)` has weight `w` and the contragredient `(F (q j)).symm.toLinearMap.dualMap` has dual
   weight `-w`;
2. eigenvalues of `F (p j)` and `(F (q j)).symm.toLinearMap.dualMap` multiply to complex norm `1`;
3. twisting the contragredient by `q₀_E ^ w` restores weight `w` and makes eigenvalue products have
   complex norm `q₀ ^ w`. -/
theorem conjPlace_dual_purity_prod {K E : Type*} [Field K] [NumberField K] [IsCMField K]
    [Field E] {V : HeightOneSpectrum (𝓞 K) → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module E (V v)] [∀ v, FiniteDimensional E (V v)]
    {ℓ f q₀ : ℕ} (hℓ : ℓ.Prime) (hf : Module.finrank ℚ K = 2 * f)
    (hsplit : (primesOverNat K ℓ).card = Module.finrank ℚ K)
    (ι : E →+* ℂ) (hq₀ : 1 ≤ q₀) {q₀_E : E} (hq₀_E : ι q₀_E = q₀) (w : ℤ)
    (F : ∀ v : HeightOneSpectrum (𝓞 K), V v ≃ₗ[E] V v)
    (hF : ∀ v ∈ primesOverNat K ℓ,
      Module.End.IsIotaPunctuallyPure ι q₀ 1 w (F v).toLinearMap) :
    ∃ p q : Fin f → HeightOneSpectrum (𝓞 K),
      (∀ j, p j ∈ primesOverNat K ℓ) ∧
      (∀ j, q j = conjHeightOneSpectrum K (p j)) ∧
      Function.Injective p ∧
      Function.Injective q ∧
      (∀ i j, p i ≠ q j) ∧
      (∀ v ∈ primesOverNat K ℓ, (∃ j, p j = v) ∨ (∃ j, q j = v)) ∧
      (∀ j, Module.End.IsIotaPunctuallyPure ι q₀ 1 w (F (p j)).toLinearMap) ∧
      (∀ j, Module.End.IsIotaPunctuallyPure ι q₀ 1 (-w)
        (F (q j)).symm.toLinearMap.dualMap) ∧
      (∀ j (α β : E), Module.End.HasEigenvalue (F (p j)).toLinearMap α →
        Module.End.HasEigenvalue (F (q j)).symm.toLinearMap.dualMap β →
        ‖ι (α * β)‖ = 1) ∧
      (∀ j (α γ : E), Module.End.HasEigenvalue (F (p j)).toLinearMap α →
        Module.End.HasEigenvalue (q₀_E ^ w • (F (q j)).symm.toLinearMap.dualMap) γ →
        ‖ι (α * γ)‖ = (q₀ : ℝ) ^ w) ∧
      (∀ j, Module.End.IsIotaPunctuallyPure ι q₀ 1 w
        (q₀_E ^ w • (F (q j)).symm.toLinearMap.dualMap)) := by
  obtain ⟨p, q, hp_mem, hq_conj, hp_inj, hq_inj, hpq_ne, hcov⟩ :=
    exists_conj_pair_primesOverNat hℓ hf hsplit
  have hq_mem : ∀ j, q j ∈ primesOverNat K ℓ := fun j ↦ by
    rw [hq_conj j, conjHeightOneSpectrum_mem_primesOverNat_iff]
    exact hp_mem j
  have hp_pure : ∀ j, Module.End.IsIotaPunctuallyPure ι q₀ 1 w (F (p j)).toLinearMap :=
    fun j ↦ hF (p j) (hp_mem j)
  have hq_dual : ∀ j,
      Module.End.IsIotaPunctuallyPure ι q₀ 1 (-w) (F (q j)).symm.toLinearMap.dualMap :=
    fun j ↦ (Module.End.isIotaPunctuallyPure_dualMap_symm_iff hq₀ w (F (q j))).mpr
      (hF (q j) (hq_mem j))
  have hq_shift : ∀ j,
      Module.End.IsIotaPunctuallyPure ι q₀ 1 w
        (q₀_E ^ w • (F (q j)).symm.toLinearMap.dualMap) := fun j ↦ by
    have hs := (Module.End.isIotaPunctuallyPure_zpow_smul_neg_weight
      hq₀ hq₀_E w (F (q j)).symm.toLinearMap.dualMap).mpr (hq_dual j)
    simpa [mul_one] using hs
  refine ⟨p, q, hp_mem, hq_conj, hp_inj, hq_inj, hpq_ne, hcov, hp_pure, hq_dual, ?_, ?_,
    hq_shift⟩
  · intro j α β hα hβ
    exact Module.End.norm_mul_eq_one_of_isIotaPunctuallyPure_neg (Nat.cast_pos.mpr hq₀)
      (hp_pure j) (hq_dual j) hα hβ
  · intro j α γ hα hγ
    have hq_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀
    rw [map_mul, norm_mul, hp_pure j α hα, hq_shift j γ hγ, ← Real.rpow_add hq_pos]
    have hexp : ((1 : ℕ) : ℝ) * (w : ℝ) / 2 + ((1 : ℕ) : ℝ) * (w : ℝ) / 2 = (w : ℝ) := by
      simp only [Nat.cast_one, one_mul]; ring
    rw [hexp, Real.rpow_intCast]

end NumberField.IsCMField

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

namespace AlgebraicGeometry

open Matrix.GeneralLinearGroup ValuativeRel IsNonarchimedeanLocalField

private noncomputable def tupleSatakeCharComplex (u : Fin 2 → ℂˣ) :
    Multiplicative (Fin 2 → ℤ) →* ℂˣ where
  toFun lam := ∏ i : Fin 2, u i ^ Multiplicative.toAdd lam i
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply]
    simp_rw [_root_.zpow_add, Finset.prod_mul_distrib]

private lemma tupleSatakeCharComplex_single (u : Fin 2 → ℂˣ) (i : Fin 2) :
    tupleSatakeCharComplex u (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = u i := by
  simp only [tupleSatakeCharComplex, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **CM Satake purity witness on `CyclotomicField 4 ℚ` at `ℓ = 5` over `ℚ_[5]`**:
exhibits the non-trivial conjugate prime pair `{v₁, v₂}` above `5` in `ℚ(i)`, a tempered
Satake character `χ_norm : Multiplicative (Fin 2 → ℤ) →* ℂˣ` (`‖χ_norm (eᵢ)‖ = 1`), and its
`√5`-scaled Frobenius character `χ_frob = sphericalSatakeScaledChar ℂ ℂ 2 sqrt5 χ_norm`
evaluating to the quadratic Weil `5`-numbers `2 ± i`, matching `weilDeligneInvLFactor` with
`sphericalEichlerShimuraPoly ℚ_[5] ℂ` (`X ^ 2 - 4 X + 5`) and verifying weight-`1` purity. -/
theorem exists_cm_satake_purity_witness_cyclotomicField_four :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ϖ5 : ℚ_[5]ˣ :=
      Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
    let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) ℚ_[5]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
      isHeckeTriple_integralSubgroup (F := ℚ_[5]) 2
    ∃ (hcm : NumberField.IsCMField (CyclotomicField 4 ℚ))
      (v₁ v₂ : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers (CyclotomicField 4 ℚ)))
      (sqrt5 : ℂˣ) (χ_norm χ_frob : Multiplicative (Fin 2 → ℤ) →* ℂˣ),
      v₁ ∈ NumberField.primesOverNat (CyclotomicField 4 ℚ) 5 ∧
      v₂ = @NumberField.IsCMField.conjHeightOneSpectrum (CyclotomicField 4 ℚ) _ _ hcm v₁ ∧
      v₂ ≠ v₁ ∧
      (NumberField.primesOverNat (CyclotomicField 4 ℚ) 5).card = 2 ∧
      (sqrt5 : ℂ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℂ) ∧
      χ_frob = sphericalSatakeScaledChar ℂ ℂ 2 sqrt5 χ_norm ∧
      (∀ i : Fin 2,
        ‖(χ_norm (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : ℂ)‖ = 1) ∧
      WeilNumber.IsWeilQNumber 5
        (χ_frob (Multiplicative.ofAdd (Pi.single 0 (1 : ℤ))) : ℂ) ∧
      WeilNumber.IsWeilQNumber 5
        (χ_frob (Multiplicative.ofAdd (Pi.single 1 (1 : ℤ))) : ℂ) ∧
      (let μ : Fin 2 → Multiplicative (Fin 2 → ℤ) :=
         fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
       let ρ := HeckeCosetModule.unramifiedSatakeRep χ_frob μ
         (MonoidHom.id (Multiplicative ℤ))
       let _ : Module.Finite ℂ (Representation.unramifiedMonodromySubmodule
           (⊥ : Subgroup (Multiplicative ℤ)) ρ 0) :=
         HeckeCosetModule.moduleFinite_unramifiedSatakeRep bot_le χ_frob μ
       let _ : Module.Projective ℂ (Representation.unramifiedMonodromySubmodule
           (⊥ : Subgroup (Multiplicative ℤ)) ρ 0) :=
         HeckeCosetModule.moduleProjective_unramifiedSatakeRep bot_le χ_frob μ
       (Representation.weilDeligneInvLFactor (⊥ : Subgroup (Multiplicative ℤ))
           (Representation.isMonodromy_zero 1 ρ) (Multiplicative.ofAdd 1)).reflect 2 =
         (sphericalEichlerShimuraPoly ℚ_[5] ℂ (n := 2) ϖ5).map
           ((MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin 2 → ℤ))
             ((Units.coeHom ℂ).comp χ_norm)).toRingHom.comp
             (glSphericalSatakeTransform ℚ_[5] ℂ 2 sqrt5).toRingHom) ∧
       (Representation.weilDeligneInvLFactor (⊥ : Subgroup (Multiplicative ℤ))
           (Representation.isMonodromy_zero 1 ρ) (Multiplicative.ofAdd 1)).reflect 2 =
         Polynomial.X ^ 2 - Polynomial.C (4 : ℂ) * Polynomial.X + Polynomial.C (5 : ℂ) ∧
       Module.End.IsIotaPunctuallyPure (RingHom.id ℂ) 5 1 1 (ρ (Multiplicative.ofAdd 1))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ϖ5 : ℚ_[5]ˣ :=
    Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
  let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) ℚ_[5]))
      (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
      (integralSubgroup (Fin 2) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
    isHeckeTriple_integralSubgroup (F := ℚ_[5]) 2
  have hϖ5 : TauCeti.IsUniformizer ℚ_[5] ϖ5 :=
    @TauCeti.Padic.isUniformizer_natCast_self 5 ⟨by decide⟩
  obtain ⟨hcm, _, _, _, _, v₁, hv₁, hv₂_ne, hcard, _⟩ :=
    NumberField.IsCMField.exists_cm_splitting_witness_cyclotomicField_four
  let r5 : ℝ := Real.sqrt 5
  have hr5_pos : 0 < r5 := Real.sqrt_pos.mpr (by norm_num)
  have hr5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let sqrt5C : ℂ := (r5 : ℂ)
  have hsqrt5C_ne : sqrt5C ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_pos.ne'
  let sqrt5 : ℂˣ := Units.mk0 sqrt5C hsqrt5C_ne
  have hsqrt5 : (sqrt5 : ℂ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℂ) := by
    rw [Padic.natCard_residueField]
    change ((r5 : ℂ)) ^ 2 = (5 : ℂ)
    rw [← Complex.ofReal_pow, hr5_sq]
    norm_num
  let z₁ : ℂ := 2 + Complex.I
  let z₂ : ℂ := 2 - Complex.I
  have hz₁_norm : ‖z₁‖ = r5 := by
    rw [Complex.norm_def]
    have hns : Complex.normSq z₁ = 5 := by
      simp only [z₁, Complex.normSq_apply, Complex.add_re, Complex.re_ofNat, Complex.I_re,
        add_zero, Complex.add_im, Complex.im_ofNat, Complex.I_im, zero_add]
      norm_num
    rw [hns]
  have hz₂_norm : ‖z₂‖ = r5 := by
    rw [Complex.norm_def]
    have hns : Complex.normSq z₂ = 5 := by
      simp only [z₂, Complex.normSq_apply, Complex.sub_re, Complex.re_ofNat, Complex.I_re,
        sub_zero, Complex.sub_im, Complex.im_ofNat, Complex.I_im, zero_sub]
      norm_num
    rw [hns]
  have hsqrt_norm : ‖sqrt5C‖ = r5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr5_pos.le]
  let u₀ : ℂˣ := Units.mk0 (z₁ / sqrt5C) (div_ne_zero
    (fun h ↦ by rw [h, norm_zero] at hz₁_norm; exact hr5_pos.ne' hz₁_norm.symm) hsqrt5C_ne)
  let u₁ : ℂˣ := Units.mk0 (z₂ / sqrt5C) (div_ne_zero
    (fun h ↦ by rw [h, norm_zero] at hz₂_norm; exact hr5_pos.ne' hz₂_norm.symm) hsqrt5C_ne)
  let χ_norm := tupleSatakeCharComplex ![u₀, u₁]
  let χ_frob := sphericalSatakeScaledChar ℂ ℂ 2 sqrt5 χ_norm
  have hnorm_single : ∀ i : Fin 2,
      ‖(χ_norm (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : ℂ)‖ = 1 := fun i ↦ by
    rw [tupleSatakeCharComplex_single]
    fin_cases i
    · change ‖z₁ / sqrt5C‖ = 1
      rw [norm_div, hz₁_norm, hsqrt_norm, div_self hr5_pos.ne']
    · change ‖z₂ / sqrt5C‖ = 1
      rw [norm_div, hz₂_norm, hsqrt_norm, div_self hr5_pos.ne']
  have hfrob_0 : (χ_frob (Multiplicative.ofAdd (Pi.single 0 (1 : ℤ))) : ℂ) = z₁ := by
    rw [coe_sphericalSatakeScaledChar_single, tupleSatakeCharComplex_single]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.reduceSub, pow_one,
      Matrix.cons_val_zero, u₀, Units.val_mk0, sqrt5]
    exact mul_div_cancel₀ z₁ hsqrt5C_ne
  have hfrob_1 : (χ_frob (Multiplicative.ofAdd (Pi.single 1 (1 : ℤ))) : ℂ) = z₂ := by
    rw [coe_sphericalSatakeScaledChar_single, tupleSatakeCharComplex_single]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.reduceSub, pow_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, u₁, Units.val_mk0, sqrt5]
    exact mul_div_cancel₀ z₂ hsqrt5C_ne
  have hweil₁ : WeilNumber.IsWeilQNumber 5
      (χ_frob (Multiplicative.ofAdd (Pi.single 0 (1 : ℤ))) : ℂ) := by
    rw [hfrob_0, WeilNumber.isWeilQNumber_iff]
    refine ⟨by decide, ⟨4, ?_⟩, ?_⟩
    · simp only [z₁, Complex.star_def, map_add, map_ofNat, Complex.conj_I]
      ring
    · simp only [z₁, Complex.star_def, map_add, map_ofNat, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      norm_num
  have hweil₂ : WeilNumber.IsWeilQNumber 5
      (χ_frob (Multiplicative.ofAdd (Pi.single 1 (1 : ℤ))) : ℂ) := by
    rw [hfrob_1, WeilNumber.isWeilQNumber_iff]
    refine ⟨by decide, ⟨4, ?_⟩, ?_⟩
    · simp only [z₂, Complex.star_def, map_sub, map_ofNat, Complex.conj_I]
      ring
    · simp only [z₂, Complex.star_def, map_sub, map_ofNat, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      norm_num
  refine ⟨hcm, v₁, @NumberField.IsCMField.conjHeightOneSpectrum (CyclotomicField 4 ℚ) _ _ hcm v₁,
    sqrt5, χ_norm, χ_frob, hv₁, rfl, hv₂_ne, hcard, hsqrt5, rfl, hnorm_single, hweil₁, hweil₂,
    ?_⟩
  let μ : Fin 2 → Multiplicative (Fin 2 → ℤ) :=
    fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))
  let ρ := HeckeCosetModule.unramifiedSatakeRep χ_frob μ (MonoidHom.id (Multiplicative ℤ))
  let _ : Module.Finite ℂ (Representation.unramifiedMonodromySubmodule
      (⊥ : Subgroup (Multiplicative ℤ)) ρ 0) :=
    HeckeCosetModule.moduleFinite_unramifiedSatakeRep bot_le χ_frob μ
  let _ : Module.Projective ℂ (Representation.unramifiedMonodromySubmodule
      (⊥ : Subgroup (Multiplicative ℤ)) ρ 0) :=
    HeckeCosetModule.moduleProjective_unramifiedSatakeRep bot_le χ_frob μ
  have hmatch := weilDeligneInvLFactor_eq_satakeInvLPoly_spherical ℚ_[5] ℂ ℂ
    (n := 2) hϖ5 sqrt5 hsqrt5 (I₀ := ⊥) (d := MonoidHom.id _) bot_le
    (Φ := Multiplicative.ofAdd (1 : ℤ)) rfl χ_norm 1
  have hquad : (Representation.weilDeligneInvLFactor (⊥ : Subgroup (Multiplicative ℤ))
      (Representation.isMonodromy_zero 1 ρ) (Multiplicative.ofAdd 1)).reflect 2 =
      Polynomial.X ^ 2 - Polynomial.C (4 : ℂ) * Polynomial.X + Polynomial.C (5 : ℂ) := by
    rw [hmatch, eval_satakeTransform_sphericalEichlerShimuraPoly ℚ_[5] ℂ ℂ hϖ5 sqrt5 hsqrt5
      χ_norm, Fin.prod_univ_two]
    have hmul0 : (algebraMap ℂ ℂ ((sqrt5 : ℂ) ^ (2 - 1)) * (χ_norm (μ 0) : ℂ)) = z₁ := by
      simpa [χ_frob, μ, coe_sphericalSatakeScaledChar_single] using hfrob_0
    have hmul1 : (algebraMap ℂ ℂ ((sqrt5 : ℂ) ^ (2 - 1)) * (χ_norm (μ 1) : ℂ)) = z₂ := by
      simpa [χ_frob, μ, coe_sphericalSatakeScaledChar_single] using hfrob_1
    rw [hmul0, hmul1]
    have hpoly : (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) =
        Polynomial.X ^ 2 - Polynomial.C (4 : ℂ) * Polynomial.X + Polynomial.C (5 : ℂ) := by
      have hzadd : Polynomial.C z₁ + Polynomial.C z₂ = Polynomial.C (4 : ℂ) := by
        rw [← Polynomial.C_add]; congr 1; simp only [z₁, z₂]; ring
      have hzmul : Polynomial.C z₁ * Polynomial.C z₂ = Polynomial.C (5 : ℂ) := by
        rw [← Polynomial.C_mul]; congr 1; simp only [z₁, z₂]; ring_nf; rw [Complex.I_sq]; norm_num
      calc
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂)
            = Polynomial.X ^ 2 - (Polynomial.C z₁ + Polynomial.C z₂) * Polynomial.X +
                Polynomial.C z₁ * Polynomial.C z₂ := by ring
        _ = Polynomial.X ^ 2 - Polynomial.C (4 : ℂ) * Polynomial.X + Polynomial.C (5 : ℂ) := by
              rw [hzadd, hzmul]
    exact hpoly
  refine ⟨hmatch, hquad, ?_⟩
  have heig : ∀ α : ℂ, Module.End.HasEigenvalue (ρ (Multiplicative.ofAdd 1)) α ↔
      ∃ i : Fin 2, α = (sqrt5 : ℂ) * (χ_norm (μ i) : ℂ) := fun α ↦ by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    constructor
    · rintro ⟨v, hv_mem, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have hv_coord : ∃ i : Fin 2, v i ≠ 0 := by
        by_contra! h0
        exact hv_ne (funext h0)
      obtain ⟨i, hi⟩ := hv_coord
      have hcoord := congrFun hv_mem i
      simp only [ρ, HeckeCosetModule.unramifiedSatakeRep_apply, MonoidHom.id_apply, toAdd_ofAdd,
        zpow_one, Pi.smul_apply, smul_eq_mul] at hcoord
      have heq : α = (χ_frob (μ i) : ℂ) := mul_right_cancel₀ hi hcoord.symm
      refine ⟨i, ?_⟩
      rw [heq, show (χ_frob (μ i) : ℂ) = (sqrt5 : ℂ) * (χ_norm (μ i) : ℂ) by
        simp [χ_frob, μ]]
    · rintro ⟨i, rfl⟩
      refine ⟨Pi.single i (1 : ℂ), Module.End.mem_eigenspace_iff.mpr ?_,
        fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 i)⟩
      ext j
      by_cases hj : j = i
      · subst hj
        simp [ρ, χ_frob, μ]
      · simp [ρ, hj]
  refine (Module.End.isIotaPunctuallyPure_iff_satakeTempered (RingHom.id ℂ) (by decide) 2
    (s := (sqrt5 : ℂ)) (x := fun i ↦ (χ_norm (μ i) : ℂ)) ?_ heig).mpr hnorm_single
  change ‖sqrt5C‖ = (5 : ℝ) ^ (((2 : ℝ) - 1) / 2)
  rw [hsqrt_norm]; dsimp only [r5]; rw [Real.sqrt_eq_rpow]
  congr 1
  norm_num

end AlgebraicGeometry

namespace Module.End

/-- **Non-tempered Steinberg purity-obstruction witness**: on the `2`-dimensional Steinberg
representation `Representation.steinbergRep` over `ℚ` (at `q = 2`), `F = steinbergRep (ofAdd 1)`
has mixed eigenvalues `2` and `1`, so it fails `IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 w F`
for every integer weight `w : ℤ`; its `1`-dimensional monodromy kernel has weight `2` (not
`n - 1 = 1`), and its `√2`-normalized Satake parameters `x = ![√2, (√2)⁻¹]` are non-tempered. -/
theorem exists_nonTempered_steinberg_purity_obstruction_witness :
    let F := Representation.steinbergRep (Multiplicative.ofAdd (1 : ℤ))
    let F_unram := Representation.frobeniusUnramifiedEndo
      (⊥ : Subgroup (Multiplicative ℤ)) Representation.isMonodromy_steinbergRep
      (Multiplicative.ofAdd (1 : ℤ))
    HasEigenvalue F 2 ∧
    HasEigenvalue F 1 ∧
    (∀ w : ℤ, ¬ IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 w F) ∧
    IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 2 F_unram ∧
    ¬ IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 1 F_unram ∧
    ∃ x : Fin 2 → ℂ,
      F.charpoly.map (algebraMap ℚ ℂ) =
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C ((Real.sqrt 2 : ℂ) * x i)) ∧
      ‖x 0‖ ≠ 1 ∧ ‖x 1‖ ≠ 1 := by
  let F := Representation.steinbergRep (Multiplicative.ofAdd (1 : ℤ))
  let F_unram := Representation.frobeniusUnramifiedEndo
    (⊥ : Subgroup (Multiplicative ℤ)) Representation.isMonodromy_steinbergRep
    (Multiplicative.ofAdd (1 : ℤ))
  have h2 : HasEigenvalue F 2 := by
    rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨![1, 0], mem_eigenspace_iff.mpr (funext fun i ↦ ?_), by simp⟩
    fin_cases i <;> simp [F]
  have h1 : HasEigenvalue F 1 := by
    rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨![0, 1], mem_eigenspace_iff.mpr (funext fun i ↦ ?_), by simp⟩
    fin_cases i <;> simp [F]
  have hnot : ∀ w : ℤ, ¬ IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 w F := by
    intro w hw
    have hn2 := hw 2 h2
    have hn1 := hw 1 h1
    have heq : ‖algebraMap ℚ ℂ 2‖ = ‖algebraMap ℚ ℂ 1‖ := hn2.trans hn1.symm
    norm_num at heq
  have hcomp : ∀ c : ℚ,
      F_unram (Representation.steinbergUnramifiedLinearEquiv c) =
        Representation.steinbergUnramifiedLinearEquiv
          (((2 : ℚ) • (LinearMap.id : Module.End ℚ ℚ)) c) := fun c ↦
    Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [F_unram, smul_eq_mul]
  have heqv :
      (Representation.steinbergUnramifiedLinearEquiv.symm.toLinearMap).comp F_unram =
        ((2 : ℚ) • (LinearMap.id : Module.End ℚ ℚ)).comp
          Representation.steinbergUnramifiedLinearEquiv.symm.toLinearMap := by
    ext v
    have hc := congrArg Representation.steinbergUnramifiedLinearEquiv.symm
      (hcomp (Representation.steinbergUnramifiedLinearEquiv.symm v))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change Representation.steinbergUnramifiedLinearEquiv.symm (F_unram v) = _
    conv_lhs => rw [← Representation.steinbergUnramifiedLinearEquiv.apply_symm_apply v]
    rw [hc, LinearEquiv.symm_apply_apply]
  have h2id : IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 2
      ((2 : ℚ) • (LinearMap.id : Module.End ℚ ℚ)) := by
    intro α hα
    rw [hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
    obtain ⟨v, hv, hne⟩ := hα
    rw [mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      smul_eq_mul] at hv
    have hα2 : α = 2 := mul_right_cancel₀ hne hv.symm
    rw [hα2]
    norm_num
  have hpure2 : IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 2 F_unram :=
    (isIotaPunctuallyPure_iff_of_linearEquiv
      Representation.steinbergUnramifiedLinearEquiv.symm (algebraMap ℚ ℂ) 2 1 2 heqv).mpr h2id
  have hnot1 : ¬ IsIotaPunctuallyPure (algebraMap ℚ ℂ) 2 1 1 F_unram := by
    intro hpure1
    have heig2 : HasEigenvalue F_unram 2 := by
      rw [hasEigenvalue_iff, Submodule.ne_bot_iff]
      refine ⟨Representation.steinbergUnramifiedLinearEquiv 1, mem_eigenspace_iff.mpr ?_,
        fun h0 ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by
          simpa using congrArg Representation.steinbergUnramifiedLinearEquiv.symm h0)⟩
      rw [hcomp 1]
      change Representation.steinbergUnramifiedLinearEquiv ((2 : ℚ) • (1 : ℚ)) =
        (2 : ℚ) • Representation.steinbergUnramifiedLinearEquiv 1
      rw [map_smul]
    have hnorm := hpure1 2 heig2
    have hsq : ‖algebraMap ℚ ℂ 2‖ = 2 := by norm_num
    rw [hsq] at hnorm
    have hlt : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ) / 2) < 2 := by
      have h12 : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ) / 2) = Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow]; norm_num
      rw [h12]
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact hlt.ne' hnorm
  have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let x : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ), ((Real.sqrt 2 : ℂ))⁻¹]
  have hchar : F.charpoly = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) := by
    have hmat : LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) F =
        Matrix.diagonal ![2, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F]
    rw [← LinearMap.charpoly_toMatrix F (Pi.basisFun ℚ (Fin 2)), hmat,
      Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  refine ⟨h2, h1, hnot, hpure2, hnot1, x, ?_, ?_, ?_⟩
  · change F.charpoly.map (algebraMap ℚ ℂ) =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C ((Real.sqrt 2 : ℂ) * x i))
    rw [hchar, Fin.prod_univ_two]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have h0 : (Real.sqrt 2 : ℂ) * x 0 = (algebraMap ℚ ℂ 2) := by
      simp only [x, Matrix.cons_val_zero]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h1' : (Real.sqrt 2 : ℂ) * x 1 = (algebraMap ℚ ℂ 1) := by
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr2_pos.ne')]
      norm_num
    rw [h0, h1']
  · change ‖(Real.sqrt 2 : ℂ)‖ ≠ 1
    rw [Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    rw [Real.sq_sqrt (by norm_num), one_pow] at hsq
    norm_num at hsq
  · change ‖((Real.sqrt 2 : ℂ))⁻¹‖ ≠ 1
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
    intro h
    have hinv : Real.sqrt 2 = 1 := inv_eq_one.mp h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hinv
    rw [Real.sq_sqrt (by norm_num), one_pow] at hsq
    norm_num at hsq

end Module.End

end Witnesses
