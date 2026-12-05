module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Linearized Polynomials and Rank-Metric Codes

This module develops the algebraic and rank-metric foundations of $\sigma$-linearized polynomials
(Ore polynomials modulo $\sigma^n - 1$) over cyclic Galois extensions $L / K$ of degree
$n = [L : K]$:

1. **Cyclic Galois generators**: `IsGaloisGenerator K L σ`, order-degree equality, modular power
   reduction, fixed-field characterization, coprime-power criterion, `frobeniusAlgEquiv`, and
   extension-tower power order reduction `orderOf_zpow_extension`.
2. **Ring of $\sigma$-polynomials (`LinearizedPoly K L σ`)**: coefficient tuples
   `Fin [L : K] → L`, Frobenius monomials `frobMonomial k a`, twisted convolution multiplication,
   associativity when `σ` generates `Gal(L/K)`, and `Ring` / $K$-`Algebra` structures.
3. **Evaluation isomorphism and rank-metric codes**: evaluation `eval`, $L$-linear equivalence
   `evalLinearEquiv`, $K$-algebra isomorphism `evalAlgEquiv`, endomorphism/polynomial rank `endRk`
   and `rk`, minimum rank distance `minRankDist`, Singleton bound `singleton_bound`, and `IsMRD`.
4. **Formal adjoint, trace pairing, $\sigma$-support, and $\sigma$-degree**: `adjoint`,
   trace pairing `trace_eval_adjoint`, `rk_adjoint`, `sigmaSupp`, `univSigmaSupp`, and `sigmaDeg`.
5. **Concrete witnesses over $\mathbb{F}_4 / \mathbb{F}_2$**: positive and negative witnesses on
   `SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])`.

## Main declarations

* `LinearizedRankMetric.IsGaloisGenerator`, `LinearizedRankMetric.frobeniusAlgEquiv`,
  `LinearizedRankMetric.orderOf_zpow_extension`: cyclic Galois generators and Frobenius towers.
* `LinearizedRankMetric.LinearizedPoly`, `LinearizedRankMetric.frobMonomial`,
  `LinearizedRankMetric.instRing`, `LinearizedRankMetric.instAlgebra`: $\sigma$-polynomial algebra.
* `LinearizedRankMetric.eval`, `LinearizedRankMetric.evalLinearEquiv`,
  `LinearizedRankMetric.evalAlgEquiv`, `LinearizedRankMetric.endRk`, `LinearizedRankMetric.rk`,
  `LinearizedRankMetric.minRankDist`, `LinearizedRankMetric.singleton_bound`,
  `LinearizedRankMetric.IsMRD`, `LinearizedRankMetric.isMRD_submodule_iff`: evaluation and MRD API.
* `LinearizedRankMetric.adjoint`, `LinearizedRankMetric.trace_eval_adjoint`,
  `LinearizedRankMetric.rk_adjoint`, `LinearizedRankMetric.sigmaSupp`,
  `LinearizedRankMetric.univSigmaSupp`, `LinearizedRankMetric.sigmaDeg`: adjoint, support, degree.
-/

@[expose] public section

namespace LinearizedRankMetric

/-! ### 1. Cyclic Galois Generators and Finite-Field Frobenius Towers -/

section GaloisGenerators

/-- A $K$-automorphism $\sigma \in \mathrm{Gal}(L/K)$ is a *cyclic Galois generator* if its
integer powers generate the entire Galois group $\mathrm{Gal}(L/K)$. -/
def IsGaloisGenerator (K L : Type*) [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) : Prop :=
  Subgroup.zpowers σ = ⊤

/-- Unfolding characterization of `LinearizedRankMetric.IsGaloisGenerator`. -/
@[simp, grind =]
lemma isGaloisGenerator_iff {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) :
    IsGaloisGenerator K L σ ↔ Subgroup.zpowers σ = ⊤ :=
  Iff.rfl

section FiniteGalois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- For a finite Galois extension $L / K$, any generator $\sigma$ of $\mathrm{Gal}(L/K)$ has
order equal to $[L : K]$. -/
theorem orderOf_eq_finrank_of_isGaloisGenerator {σ : L ≃ₐ[K] L}
    (hσ : IsGaloisGenerator K L σ) :
    orderOf σ = Module.finrank K L := by
  rw [← Nat.card_zpowers, (isGaloisGenerator_iff σ).mp hσ, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank]

/-- Raising a generator $\sigma$ of $\mathrm{Gal}(L/K)$ to the power $[L : K]$ yields the
identity automorphism. -/
theorem pow_finrank_eq_one {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) :
    σ ^ Module.finrank K L = 1 := by
  rw [← orderOf_eq_finrank_of_isGaloisGenerator hσ, pow_orderOf_eq_one]

/-- Raising a generator $\sigma$ of $\mathrm{Gal}(L/K)$ to $([L : K] : \mathbb{Z})$
yields the identity automorphism. -/
theorem zpow_finrank_eq_one {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) :
    σ ^ (Module.finrank K L : ℤ) = 1 := by
  rw [zpow_natCast, pow_finrank_eq_one hσ]

/-- Integer powers of a generator $\sigma$ of $\mathrm{Gal}(L/K)$ reduce modulo $[L : K]$ via
`Int.natMod`. -/
theorem zpow_eq_pow_natMod {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) (m : ℤ) :
    σ ^ m = σ ^ (m.natMod (Module.finrank K L)) := by
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hnonneg : 0 ≤ m % (Module.finrank K L : ℤ) :=
    Int.emod_nonneg m (Int.natCast_ne_zero.mpr hpos.ne')
  have hdecomp : ((m.natMod (Module.finrank K L) : ℕ) : ℤ) +
      (Module.finrank K L : ℤ) * (m / (Module.finrank K L : ℤ)) = m := by
    rw [Int.natMod, Int.toNat_of_nonneg hnonneg, Int.emod_add_mul_ediv]
  conv_lhs => rw [← hdecomp]
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_finrank_eq_one hσ, one_zpow, mul_one]

/-- Natural number powers of a generator $\sigma$ of $\mathrm{Gal}(L/K)$ agree whenever their
exponents are congruent modulo $[L : K]$. -/
theorem pow_eq_pow_of_modEq {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) {a b : ℕ}
    (hab : a ≡ b [MOD Module.finrank K L]) :
    σ ^ a = σ ^ b := by
  rw [← orderOf_eq_finrank_of_isGaloisGenerator hσ] at hab
  exact pow_eq_pow_iff_modEq.mpr hab

/-- The powers $\sigma^0, \sigma^1, \dots, \sigma^{[L : K] - 1}$ of a generator $\sigma$ of
$\mathrm{Gal}(L/K)$ are pairwise distinct. -/
theorem pow_injOn_fin {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) :
    Function.Injective (fun i : Fin (Module.finrank K L) ↦ (σ ^ i.1 : L ≃ₐ[K] L)) := by
  intro i j hij
  have hmod : i.1 ≡ j.1 [MOD orderOf σ] := pow_eq_pow_iff_modEq.mp hij
  rw [orderOf_eq_finrank_of_isGaloisGenerator hσ] at hmod
  exact Fin.ext (hmod.eq_of_lt_of_lt i.isLt j.isLt)

/-- An element $x \in L$ is fixed by a generator $\sigma$ of $\mathrm{Gal}(L/K)$ if and only if
$x$ lies in the image of the base field $K$. -/
theorem fixed_iff_mem_range_algebraMap {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ)
    (x : L) :
    σ x = x ↔ x ∈ Set.range (algebraMap K L) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hstab : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) x :=
      Subgroup.zpowers_le.mpr hx
    rw [(isGaloisGenerator_iff σ).mp hσ, top_le_iff] at hstab
    have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro τ _
      have hτ : τ ∈ MulAction.stabilizer (L ≃ₐ[K] L) x := by
        rw [hstab]; exact Subgroup.mem_top τ
      exact hτ
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem
    exact hmem
  · rintro ⟨c, rfl⟩; exact σ.commutes c

/-- An integer power $\sigma^s$ of a generator $\sigma$ of $\mathrm{Gal}(L/K)$ is again a
generator if and only if $s$ is coprime to $[L : K]$. -/
theorem isGaloisGenerator_zpow_iff {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ) (s : ℤ) :
    IsGaloisGenerator K L (σ ^ s) ↔ IsCoprime s (Module.finrank K L : ℤ) := by
  refine ⟨fun hs ↦ ?_, fun ⟨u, v, huv⟩ ↦ ?_⟩
  · have hmem : σ ∈ Subgroup.zpowers (σ ^ s) := by
      rw [(isGaloisGenerator_iff _).mp hs]; exact Subgroup.mem_top σ
    obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← zpow_mul] at hu
    have hone : σ ^ (s * u - 1) = 1 := by rw [zpow_sub, zpow_one, hu, mul_inv_cancel]
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    have hmod_one : σ ^ ((s * u - 1).natMod (Module.finrank K L)) = 1 := by
      rw [← zpow_eq_pow_natMod hσ, hone]
    have hdvd_nat : Module.finrank K L ∣ (s * u - 1).natMod (Module.finrank K L) := by
      have hd := orderOf_dvd_of_pow_eq_one hmod_one
      rwa [orderOf_eq_finrank_of_isGaloisGenerator hσ] at hd
    obtain ⟨w, hw⟩ := hdvd_nat
    have hnonneg : 0 ≤ (s * u - 1) % (Module.finrank K L : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hpos.ne')
    have hdecomp : ((Module.finrank K L * w : ℕ) : ℤ) +
        (Module.finrank K L : ℤ) * ((s * u - 1) / (Module.finrank K L : ℤ)) = s * u - 1 := by
      rw [← hw, Int.natMod, Int.toNat_of_nonneg hnonneg, Int.emod_add_mul_ediv]
    refine ⟨u, -((w : ℤ) + (s * u - 1) / (Module.finrank K L : ℤ)), ?_⟩
    push_cast at hdecomp; linarith
  · rw [isGaloisGenerator_iff, eq_top_iff, ← (isGaloisGenerator_iff σ).mp hσ,
      Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
    refine ⟨u, ?_⟩
    rw [← zpow_mul]
    have h1 : s * u = 1 + (Module.finrank K L : ℤ) * (-v) := by linarith
    rw [h1, zpow_add, zpow_one, zpow_mul, zpow_finrank_eq_one hσ, one_zpow, mul_one]

end FiniteGalois

section FrobeniusTower

/-- The relative Frobenius $K$-algebra automorphism $x \mapsto x^{|K|}$ on an algebraic field
extension $L / K$ over a finite field $K$. -/
noncomputable def frobeniusAlgEquiv (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : L ≃ₐ[K] L :=
  let _ := Fintype.ofFinite K
  FiniteField.frobeniusAlgEquivOfAlgebraic K L

/-- Evaluating `LinearizedRankMetric.frobeniusAlgEquiv K L` at $x \in L$ raises $x$ to the
$|K|$-th power. -/
@[simp]
theorem frobeniusAlgEquiv_apply (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (x : L) :
    frobeniusAlgEquiv K L x = x ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simp [frobeniusAlgEquiv, Nat.card_eq_fintype_card]

/-- Over a finite base field $K$, the relative Frobenius automorphism `frobeniusAlgEquiv K L`
generates the Galois group $\mathrm{Gal}(L/K)$ for every finite extension field $L$. -/
theorem isGaloisGenerator_frobeniusAlgEquiv (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] [Finite L] :
    IsGaloisGenerator K L (frobeniusAlgEquiv K L) := by
  let _ := Fintype.ofFinite K
  rw [isGaloisGenerator_iff, eq_top_iff]
  intro g _
  obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 g
  exact Subgroup.mem_zpowers_iff.mpr ⟨(i.1 : ℤ), zpow_natCast _ _⟩

/-- In a tower of finite fields $K \to L \to M$ with $[L : K] = n$ and $[M : L] = s$, if
$\sigma \in \mathrm{Gal}(L/K)$ generates $\mathrm{Gal}(L/K)$, $\bar{\sigma} \in \mathrm{Gal}(M/K)$
restricts to $\sigma$ on $L$, and $\gcd(s, n) = 1$, then $\bar{\sigma}^s$ has order $n$, its
fixed field $F_s = M^{\langle \bar{\sigma}^s \rangle}$ satisfies $[M : F_s] = n$, and the
restriction of $\bar{\sigma}^s$ to $\mathrm{Gal}(M/F_s)$ is a cyclic Galois generator. -/
theorem orderOf_zpow_extension {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Finite M]
    {n s : ℕ} (hn : Module.finrank K L = n) (hs : Module.finrank L M = s)
    {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ)
    {σBar : M ≃ₐ[K] M} (hres : ∀ x : L, σBar (algebraMap L M x) = algebraMap L M (σ x))
    (hcop : IsCoprime (s : ℤ) n) :
    let H := Subgroup.zpowers (σBar ^ s)
    let F_s := IntermediateField.fixedField H
    orderOf (σBar ^ s) = n ∧
      Module.finrank F_s M = n ∧
      IsGaloisGenerator F_s M
        (IntermediateField.subgroupEquivAlgEquiv H ⟨σBar ^ s, Subgroup.mem_zpowers _⟩) := by
  intro H F_s
  have : Finite K := Finite.of_injective _ (algebraMap K M).injective
  have : Finite L := Finite.of_injective _ (algebraMap L M).injective
  have : FiniteDimensional K L := .of_finite
  have : FiniteDimensional K M := .of_finite
  have hn_pos : 0 < n := hn ▸ Module.finrank_pos
  have hs_pos : 0 < s := hs ▸ Module.finrank_pos
  have hKM : Module.finrank K M = n * s := by rw [← Module.finrank_mul_finrank K L M, hn, hs]
  have hd_dvd : orderOf σBar ∣ n * s := by
    rw [← hKM, ← IsGalois.card_aut_eq_finrank K M]
    let _ := Fintype.ofFinite (M ≃ₐ[K] M)
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hpow_res : ∀ (m : ℕ) (x : L),
      (σBar ^ m) (algebraMap L M x) = algebraMap L M ((σ ^ m) x) := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x; rw [pow_succ', AlgEquiv.mul_apply, ih, hres, pow_succ', AlgEquiv.mul_apply]
  have hn_dvd : n ∣ orderOf σBar := by
    rw [← hn, ← orderOf_eq_finrank_of_isGaloisGenerator hσ]
    refine orderOf_dvd_of_pow_eq_one (AlgEquiv.ext fun x ↦ (algebraMap L M).injective ?_)
    rw [← hpow_res, pow_orderOf_eq_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
  obtain ⟨k, hk⟩ := hn_dvd
  have hks : k ∣ s := Nat.dvd_of_mul_dvd_mul_left hn_pos (hk ▸ hd_dvd)
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hks hs_pos
  have hcop_ns : Nat.Coprime n s := (Nat.isCoprime_iff_coprime.mp hcop).symm
  have hgcd : Nat.gcd (orderOf σBar) s = k := by
    rw [hk, hcop_ns.gcd_mul_left_cancel k, Nat.gcd_eq_left hks]
  have hord : orderOf (σBar ^ s) = n := by
    rw [orderOf_pow, hgcd, hk, Nat.mul_div_cancel n hk_pos]
  refine ⟨hord, ?_, ?_⟩
  · rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord]
  · rw [isGaloisGenerator_iff, eq_top_iff]
    intro τ _
    set e := IntermediateField.subgroupEquivAlgEquiv H
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (e.symm τ).2
    refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
    apply e.symm.injective
    rw [map_zpow, e.symm_apply_apply]
    ext x
    simpa using DFunLike.congr_fun hm x

end FrobeniusTower

end GaloisGenerators

/-! ### 2. The Ring of $\sigma$-Polynomials `LinearizedPoly K L σ` -/

section LinearizedPolyDef

/-- A $\sigma$-linearized polynomial modulo $\sigma^{[L : K]} - 1$ over a field extension $L / K$
with $K$-automorphism $\sigma \in \mathrm{Gal}(L/K)$, represented by its coefficient vector
`(f_0, f_1, …, f_{[L : K] - 1}) ∈ L^{[L : K]}`. -/
@[ext]
structure LinearizedPoly (K L : Type*) [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) where
  /-- Coefficient function assigning to each exponent $i \in \{0, \dots, [L : K] - 1\}$ the
  coefficient $f_i \in L$ of $\sigma^i$. -/
  coeff : Fin (Module.finrank K L) → L

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : L ≃ₐ[K] L}

instance : Zero (LinearizedPoly K L σ) where zero := ⟨fun _ ↦ 0⟩

instance : Add (LinearizedPoly K L σ) where add f g := ⟨fun k ↦ f.coeff k + g.coeff k⟩

instance : Neg (LinearizedPoly K L σ) where neg f := ⟨fun k ↦ -f.coeff k⟩

instance : Sub (LinearizedPoly K L σ) where sub f g := ⟨fun k ↦ f.coeff k - g.coeff k⟩

/-- Coefficient of the zero $\sigma$-polynomial. -/
@[simp] theorem zero_coeff (k : Fin (Module.finrank K L)) :
    (0 : LinearizedPoly K L σ).coeff k = 0 := rfl

/-- Coefficient of a sum of $\sigma$-polynomials. -/
@[simp] theorem add_coeff (f g : LinearizedPoly K L σ) (k : Fin (Module.finrank K L)) :
    (f + g).coeff k = f.coeff k + g.coeff k := rfl

/-- Coefficient of the negation of a $\sigma$-polynomial. -/
@[simp] theorem neg_coeff (f : LinearizedPoly K L σ) (k : Fin (Module.finrank K L)) :
    (-f).coeff k = -f.coeff k := rfl

/-- Coefficient of a difference of $\sigma$-polynomials. -/
@[simp] theorem sub_coeff (f g : LinearizedPoly K L σ) (k : Fin (Module.finrank K L)) :
    (f - g).coeff k = f.coeff k - g.coeff k := rfl

instance : AddCommGroup (LinearizedPoly K L σ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := by ext k; simp [add_assoc]
  zero_add f := by ext k; simp
  add_zero f := by ext k; simp
  neg_add_cancel f := by ext k; simp
  add_comm f g := by ext k; simp [add_comm]
  sub_eq_add_neg f g := by ext k; simp [sub_eq_add_neg]

/-- Coefficient of a finite sum of $\sigma$-polynomials. -/
@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (g : ι → LinearizedPoly K L σ)
    (k : Fin (Module.finrank K L)) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_coeff, ih]

instance : SMul L (LinearizedPoly K L σ) where smul c f := ⟨fun k ↦ c * f.coeff k⟩

/-- Coefficient of an $L$-scalar multiple of a $\sigma$-polynomial. -/
@[simp] theorem smul_coeff (c : L) (f : LinearizedPoly K L σ) (k : Fin (Module.finrank K L)) :
    (c • f).coeff k = c * f.coeff k := rfl

instance instModuleL : Module L (LinearizedPoly K L σ) where
  one_smul f := by ext k; simp
  mul_smul c d f := by ext k; simp [mul_assoc]
  smul_zero c := by ext k; simp
  smul_add c f g := by ext k; simp [mul_add]
  add_smul c d f := by ext k; simp [add_mul]
  zero_smul f := by ext k; simp

instance : SMul K (LinearizedPoly K L σ) where smul r f := ⟨fun k ↦ algebraMap K L r * f.coeff k⟩

/-- Coefficient of a $K$-scalar multiple of a $\sigma$-polynomial. -/
@[simp] theorem algebra_smul_coeff (r : K) (f : LinearizedPoly K L σ)
    (k : Fin (Module.finrank K L)) :
    (r • f).coeff k = algebraMap K L r * f.coeff k := rfl

instance instModuleK : Module K (LinearizedPoly K L σ) where
  one_smul f := by ext k; simp
  mul_smul r s f := by ext k; simp [mul_assoc]
  smul_zero r := by ext k; simp
  smul_add r f g := by ext k; simp [mul_add]
  add_smul r s f := by ext k; simp [add_mul]
  zero_smul f := by ext k; simp

instance : IsScalarTower K L (LinearizedPoly K L σ) where
  smul_assoc r c f := by ext k; simp [Algebra.smul_def, mul_assoc]

noncomputable instance : One (LinearizedPoly K L σ) where
  one := ⟨fun k ↦ if k.1 = 0 then 1 else 0⟩

/-- Coefficient of the multiplicative identity $1$ in `LinearizedPoly K L σ`. -/
@[simp] theorem one_coeff (k : Fin (Module.finrank K L)) :
    (1 : LinearizedPoly K L σ).coeff k = if k.1 = 0 then 1 else 0 := rfl

noncomputable instance : Mul (LinearizedPoly K L σ) where
  mul f g := ⟨fun k ↦ ∑ i : Fin (Module.finrank K L), f.coeff i * (σ ^ i.1) (g.coeff (k - i))⟩

/-- Coefficient of a product in `LinearizedPoly K L σ` via $\sigma$-twisted convolution. -/
@[simp] theorem mul_coeff (f g : LinearizedPoly K L σ) (k : Fin (Module.finrank K L)) :
    (f * g).coeff k = ∑ i : Fin (Module.finrank K L), f.coeff i * (σ ^ i.1) (g.coeff (k - i)) :=
  rfl

noncomputable instance instNonAssocRing : NonAssocRing (LinearizedPoly K L σ) where
  toAddCommGroup := inferInstance
  one := 1
  mul := (· * ·)
  zero_mul f := by ext k; simp
  mul_zero f := by ext k; simp
  left_distrib f g h := by ext k; simp [mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by ext k; simp [add_mul, Finset.sum_add_distrib]
  one_mul f := by
    rcases Nat.eq_zero_or_pos (Module.finrank K L) with hn | hn
    · ext k; exact Fin.elim0 (k.cast hn)
    · have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
      ext k; simp only [mul_coeff, one_coeff, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hi0]
      · simp
  mul_one f := by
    rcases Nat.eq_zero_or_pos (Module.finrank K L) with hn | hn
    · ext k; exact Fin.elim0 (k.cast hn)
    · have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
      ext k; simp only [mul_coeff, one_coeff]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        have hki : (k - i).1 ≠ 0 := fun h ↦ hi (sub_eq_zero.mp (Fin.ext h)).symm
        simp [hki]
      · simp

/-- The Frobenius monomial $a \sigma^k \in \mathrm{LinearizedPoly}(K, L, \sigma)$ for
$k \in \mathbb{Z}$ and $a \in L$, supported at index $k \bmod [L : K]$. -/
noncomputable def frobMonomial (k : ℤ) (a : L) : LinearizedPoly K L σ where
  coeff i := if i.1 = k.natMod (Module.finrank K L) then a else 0

/-- Coefficient of `LinearizedRankMetric.frobMonomial k a` at index `i`. -/
@[simp] theorem coeff_frobMonomial (k : ℤ) (a : L) (i : Fin (Module.finrank K L)) :
    (frobMonomial (K := K) (L := L) (σ := σ) k a).coeff i =
      if i.1 = k.natMod (Module.finrank K L) then a else 0 := rfl

/-- The Frobenius monomial with coefficient $0$ is the zero $\sigma$-polynomial. -/
@[simp] theorem frobMonomial_zero (k : ℤ) :
    frobMonomial (K := K) (L := L) (σ := σ) k 0 = 0 := by ext i; simp

/-- Frobenius monomials are additive in their coefficient. -/
@[simp] theorem frobMonomial_add (k : ℤ) (a b : L) :
    frobMonomial (K := K) (L := L) (σ := σ) k (a + b) = frobMonomial k a + frobMonomial k b := by
  ext i; simp only [coeff_frobMonomial, add_coeff]; split_ifs <;> simp

/-- Left $L$-scalar multiplication on a Frobenius monomial scales its coefficient. -/
@[simp] theorem smul_frobMonomial (c : L) (k : ℤ) (a : L) :
    c • frobMonomial (K := K) (L := L) (σ := σ) k a = frobMonomial k (c * a) := by
  ext i; by_cases h : i.1 = k.natMod (Module.finrank K L) <;> simp [h]

/-- Reducing the integer exponent of `frobMonomial` via `Int.natMod` leaves it unchanged. -/
@[simp] theorem frobMonomial_natMod (k : ℤ) (a : L) :
    frobMonomial (K := K) (L := L) (σ := σ) (k.natMod (Module.finrank K L) : ℤ) a =
      frobMonomial k a := by
  ext i; simp only [coeff_frobMonomial]
  rcases Nat.eq_zero_or_pos (Module.finrank K L) with hn | hn
  · exact Fin.elim0 (i.cast hn)
  · have hnonneg : 0 ≤ k % (Module.finrank K L : ℤ) :=
      Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
    have hmod : ((k.natMod (Module.finrank K L) : ℕ) : ℤ).natMod (Module.finrank K L) =
        k.natMod (Module.finrank K L) := by
      rw [Int.natMod, Int.natMod, Int.toNat_of_nonneg hnonneg, Int.emod_emod]
    rw [hmod]

/-- Frobenius monomials with exponents congruent modulo $[L : K]$ are equal. -/
theorem frobMonomial_eq_of_modEq {k m : ℤ}
    (h : k ≡ m [ZMOD Module.finrank K L]) (a : L) :
    frobMonomial (K := K) (L := L) (σ := σ) k a = frobMonomial m a := by
  have hnat : k.natMod (Module.finrank K L) = m.natMod (Module.finrank K L) :=
    congrArg Int.toNat h
  ext i; simp only [coeff_frobMonomial, hnat]

/-- Every $\sigma$-polynomial decomposes as the finite sum of its Frobenius monomials. -/
@[simp] theorem sum_frobMonomial_coeff (f : LinearizedPoly K L σ) :
    ∑ i : Fin (Module.finrank K L), frobMonomial (i.1 : ℤ) (f.coeff i) = f := by
  ext j; simp only [sum_coeff, coeff_frobMonomial]
  rw [Finset.sum_eq_single j]
  · have hj : (j.1 : ℤ).natMod (Module.finrank K L) = j.1 := by
      rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt j.isLt]
    rw [hj]; simp
  · intro i _ hij
    have hi : (i.1 : ℤ).natMod (Module.finrank K L) = i.1 := by
      rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt i.isLt]
    rw [hi]
    split_ifs with h
    · exact (hij (Fin.ext h.symm)).elim
    · rfl
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- The multiplicative identity $1$ equals `frobMonomial 0 1`. -/
theorem one_eq_frobMonomial :
    (1 : LinearizedPoly K L σ) = frobMonomial 0 1 := by
  ext i; simp only [one_coeff, coeff_frobMonomial]; rfl

private noncomputable def finOfInt (n : ℕ) (hn : 0 < n) (k : ℤ) : Fin n :=
  ⟨k.natMod n, Int.natMod_lt hn.ne'⟩

private lemma finOfInt_add (n : ℕ) (hn : 0 < n) (k m : ℤ) :
    finOfInt n hn (k + m) = finOfInt n hn k + finOfInt n hn m := by
  ext; simp only [finOfInt, Fin.val_add]; apply Int.ofNat.inj
  have hk : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
  have hm : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn.ne')
  have hkm : 0 ≤ (k + m) % (n : ℤ) := Int.emod_nonneg (k + m) (Int.natCast_ne_zero.mpr hn.ne')
  rw [Int.natMod, Int.natMod, Int.natMod]
  change (((k + m) % (n : ℤ)).toNat : ℤ) =
    ((((k % (n : ℤ)).toNat + (m % (n : ℤ)).toNat) % n : ℕ) : ℤ)
  rw [Int.toNat_of_nonneg hkm, Int.natCast_emod, Nat.cast_add,
    Int.toNat_of_nonneg hk, Int.toNat_of_nonneg hm, Int.add_emod]

private lemma finOfInt_neg (n : ℕ) (hn : 0 < n) (k : ℤ) :
    finOfInt n hn (-k) = -finOfInt n hn k := by
  have : NeZero n := ⟨hn.ne'⟩
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← finOfInt_add, neg_add_cancel]
  ext; simp [finOfInt, Int.natMod]

section RingStructure

variable [FiniteDimensional K L] [IsGalois K L]

/-- Multiplication of two Frobenius monomials in `LinearizedPoly K L σ` when $\sigma$ generates
$\mathrm{Gal}(L/K)$: $(a \sigma^k)(b \sigma^m) = a \sigma^k(b) \sigma^{k + m}$. -/
theorem frobMonomial_mul (hσ : IsGaloisGenerator K L σ) (k m : ℤ) (a b : L) :
    frobMonomial (K := K) (L := L) (σ := σ) k a * frobMonomial m b =
      frobMonomial (k + m) (a * (σ ^ k) b) := by
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
  let k₀ := finOfInt (Module.finrank K L) hn k
  let m₀ := finOfInt (Module.finrank K L) hn m
  ext r; simp only [mul_coeff, coeff_frobMonomial]
  have hk_eq : ∀ i : Fin (Module.finrank K L),
      (i.1 = k.natMod (Module.finrank K L)) ↔ i = k₀ :=
    fun i ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  have hm_eq : ∀ i : Fin (Module.finrank K L),
      ((r - i).1 = m.natMod (Module.finrank K L)) ↔ r - i = m₀ :=
    fun i ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  have hkm_eq : (r.1 = (k + m).natMod (Module.finrank K L)) ↔ r = k₀ + m₀ := by
    rw [← finOfInt_add (Module.finrank K L) hn k m]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  simp_rw [hk_eq, hm_eq, hkm_eq]
  rw [Finset.sum_eq_single k₀]
  · have hzk : (σ ^ k₀.1) = σ ^ k := (zpow_eq_pow_natMod hσ k).symm
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hzk]
    by_cases hr : r = k₀ + m₀
    · subst hr; simp
    · have hr' : r - k₀ ≠ m₀ := fun h ↦ hr ((sub_eq_iff_eq_add.mp h).trans (add_comm m₀ k₀))
      simp [hr, hr']
  · intro i _ hi; rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), zero_mul]
  · simp

/-- Multiplication in `LinearizedPoly K L σ` is associative when $\sigma$ generates
$\mathrm{Gal}(L/K)$. -/
theorem mul_assoc_of_isGaloisGenerator (hσ : IsGaloisGenerator K L σ)
    (f g h : LinearizedPoly K L σ) :
    f * g * h = f * (g * h) := by
  conv_lhs =>
    rw [← sum_frobMonomial_coeff f, ← sum_frobMonomial_coeff g, ← sum_frobMonomial_coeff h]
  conv_rhs =>
    rw [← sum_frobMonomial_coeff f, ← sum_frobMonomial_coeff g, ← sum_frobMonomial_coeff h]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  rw [frobMonomial_mul hσ, frobMonomial_mul hσ, frobMonomial_mul hσ, frobMonomial_mul hσ]
  simp only [add_assoc, zpow_add, AlgEquiv.mul_apply, map_mul, mul_assoc]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Left multiplicative identity in `LinearizedPoly K L σ`. -/
theorem one_mul_of_isGaloisGenerator (_hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) : 1 * f = f := one_mul f

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Right multiplicative identity in `LinearizedPoly K L σ`. -/
theorem mul_one_of_isGaloisGenerator (_hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) : f * 1 = f := mul_one f

noncomputable instance instRing [hσ : Fact (IsGaloisGenerator K L σ)] :
    Ring (LinearizedPoly K L σ) where
  toAddCommGroup := inferInstance
  one := 1
  mul := (· * ·)
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := left_distrib
  right_distrib := right_distrib
  one_mul := one_mul
  mul_one := mul_one
  natCast := Nat.cast
  intCast := Int.cast
  natCast_zero := Nat.cast_zero
  natCast_succ := Nat.cast_succ
  intCast_ofNat := Int.cast_natCast
  intCast_negSucc := Int.cast_negSucc
  mul_assoc := mul_assoc_of_isGaloisGenerator hσ.out

private lemma fin_val_ne_zero_natMod {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    i.1 ≠ (0 : ℤ).natMod n :=
  fun h ↦ hi (Fin.ext h)

noncomputable instance instAlgebra [hσ : Fact (IsGaloisGenerator K L σ)] :
    Algebra K (LinearizedPoly K L σ) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun r ↦ frobMonomial 0 (algebraMap K L r)
      map_one' := by simp [one_eq_frobMonomial]
      map_mul' := fun r s ↦ by simp [frobMonomial_mul hσ.out]
      map_zero' := by simp
      map_add' := fun r s ↦ by simp [frobMonomial_add] }
  commutes' := fun r f ↦ by
    ext k
    have hn : 0 < Module.finrank K L := Module.finrank_pos
    have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
    have h0 : (0 : ℤ).natMod (Module.finrank K L) = 0 := rfl
    simp only [mul_coeff]
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single k]
    · simp [h0, mul_comm]
    · intro i _ hi; simp [fin_val_ne_zero_natMod (sub_ne_zero.mpr hi.symm)]
    · simp
    · intro i _ hi; simp [fin_val_ne_zero_natMod hi]
    · simp
  smul_def' := fun r f ↦ by
    ext k
    have hn : 0 < Module.finrank K L := Module.finrank_pos
    have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
    have h0 : (0 : ℤ).natMod (Module.finrank K L) = 0 := rfl
    simp only [algebra_smul_coeff, mul_coeff]
    rw [Finset.sum_eq_single 0]
    · simp [h0]
    · intro i _ hi; simp [fin_val_ne_zero_natMod hi]
    · simp

end RingStructure

end LinearizedPolyDef

/-! ### 3. Evaluation Isomorphism, Rank Metric, Singleton Bound, and MRD Codes -/

section EvaluationAndRank

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : L ≃ₐ[K] L}

/-- Evaluation of a $\sigma$-polynomial $f = \sum_{i=0}^{n-1} f_i \sigma^i$ as a $K$-linear
endomorphism $x \mapsto \sum_{i=0}^{n-1} f_i \sigma^i(x)$ of $L$. -/
noncomputable def eval (f : LinearizedPoly K L σ) : L →ₗ[K] L where
  toFun x := ∑ i : Fin (Module.finrank K L), f.coeff i * (σ ^ i.1) x
  map_add' x y := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Pointwise evaluation formula for `LinearizedRankMetric.eval`. -/
@[simp] theorem eval_apply (f : LinearizedPoly K L σ) (x : L) :
    eval f x = ∑ i : Fin (Module.finrank K L), f.coeff i * (σ ^ i.1) x := rfl

/-- Evaluation of $0$ is the zero endomorphism. -/
@[simp] theorem eval_zero : eval (0 : LinearizedPoly K L σ) = 0 := by ext x; simp

/-- Evaluation is additive. -/
@[simp] theorem eval_add (f g : LinearizedPoly K L σ) : eval (f + g) = eval f + eval g := by
  ext x; simp [add_mul, Finset.sum_add_distrib]

/-- Evaluation preserves negation. -/
@[simp] theorem eval_neg (f : LinearizedPoly K L σ) : eval (-f) = -eval f := by
  ext x; simp [Finset.sum_neg_distrib]

/-- Evaluation preserves subtraction. -/
@[simp] theorem eval_sub (f g : LinearizedPoly K L σ) : eval (f - g) = eval f - eval g := by
  ext x; simp [sub_mul, Finset.sum_sub_distrib]

/-- Evaluation is $L$-linear with respect to left $L$-multiplication on $\mathrm{End}_K(L)$. -/
@[simp] theorem eval_smul (c : L) (f : LinearizedPoly K L σ) : eval (c • f) = c • eval f := by
  ext x; simp [eval_apply, smul_coeff, Finset.mul_sum, mul_assoc]

/-- Evaluation of $1$ is the identity endomorphism when $L / K$ is finite-dimensional. -/
@[simp] theorem eval_one [FiniteDimensional K L] :
    eval (1 : LinearizedPoly K L σ) = 1 := by
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
  ext x; simp only [eval_apply, one_coeff, one_apply_eq_self]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · simp

private lemma eval_sum {ι : Type*} (s : Finset ι) (g : ι → LinearizedPoly K L σ) (x : L) :
    eval (∑ i ∈ s, g i) x = ∑ i ∈ s, eval (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, eval_add, LinearMap.add_apply, ih, Finset.sum_insert ha]

section GaloisEvaluation

variable [FiniteDimensional K L] [IsGalois K L]

/-- Evaluation of a Frobenius monomial `frobMonomial k a` at $x$ equals $a \sigma^k(x)$ when
$\sigma$ generates $\mathrm{Gal}(L/K)$. -/
theorem eval_frobMonomial (hσ : IsGaloisGenerator K L σ) (k : ℤ) (a x : L) :
    eval (frobMonomial (K := K) (L := L) (σ := σ) k a) x = a * (σ ^ k) x := by
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
  let k₀ := finOfInt (Module.finrank K L) hn k
  simp only [eval_apply, coeff_frobMonomial]
  have hk_eq : ∀ i : Fin (Module.finrank K L),
      (i.1 = k.natMod (Module.finrank K L)) ↔ i = k₀ :=
    fun i ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  simp_rw [hk_eq]
  rw [Finset.sum_eq_single k₀]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    exact congrArg (a * ·) (DFunLike.congr_fun (zpow_eq_pow_natMod hσ k).symm x)
  · intro i _ hi; rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), zero_mul]
  · simp

/-- Evaluation turns $\sigma$-polynomial multiplication into composition of $K$-linear
endomorphisms when $\sigma$ generates $\mathrm{Gal}(L/K)$. -/
theorem eval_mul (hσ : IsGaloisGenerator K L σ) (f g : LinearizedPoly K L σ) :
    eval (f * g) = eval f * eval g := by
  conv_lhs => rw [← sum_frobMonomial_coeff f, ← sum_frobMonomial_coeff g]
  conv_rhs => rw [← sum_frobMonomial_coeff f, ← sum_frobMonomial_coeff g]
  simp only [Finset.sum_mul, Finset.mul_sum]
  ext x; rw [eval_sum]
  simp only [mul_apply_eq_comp, eval_sum, frobMonomial_mul hσ, eval_frobMonomial hσ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zpow_add, AlgEquiv.mul_apply, map_mul, mul_assoc]

lemma eval_injective (hσ : IsGaloisGenerator K L σ) :
    Function.Injective (eval : LinearizedPoly K L σ → (L →ₗ[K] L)) := by
  intro f g hfg
  rw [← sub_eq_zero, ← eval_sub] at hfg
  have hli_all := linearIndependent_algHom_toLinearMap K L L
  let φ : Fin (Module.finrank K L) → (L →ₐ[K] L) := fun i ↦ (σ ^ i.1 : L ≃ₐ[K] L).toAlgHom
  have hφ_inj : Function.Injective φ := fun i j hij ↦
    pow_injOn_fin hσ (AlgEquiv.coe_toAlgHom_injective hij)
  have hli : LinearIndependent L (fun i : Fin (Module.finrank K L) ↦
      (σ ^ i.1 : L ≃ₐ[K] L).toLinearMap) := hli_all.comp φ hφ_inj
  have hsum : ∑ i : Fin (Module.finrank K L),
      (f - g).coeff i • (σ ^ i.1 : L ≃ₐ[K] L).toLinearMap = 0 := by
    ext x
    simpa [eval_apply, sub_coeff, sub_mul, Finset.sum_sub_distrib] using
      DFunLike.congr_fun hfg x
  have hcoeff := Fintype.linearIndependent_iff.mp hli (f - g).coeff hsum
  exact sub_eq_zero.mp (LinearizedPoly.ext (funext hcoeff))

/-- When $\sigma$ generates $\mathrm{Gal}(L/K)$, evaluation gives an $L$-linear isomorphism
$\mathrm{LinearizedPoly}(K, L, \sigma) \simeq_L \mathrm{End}_K(L)$. -/
noncomputable def evalLinearEquiv (hσ : IsGaloisGenerator K L σ) :
    LinearizedPoly K L σ ≃ₗ[L] (L →ₗ[K] L) := by
  let fL : LinearizedPoly K L σ →ₗ[L] (L →ₗ[K] L) :=
    { toFun := eval, map_add' := eval_add, map_smul' := eval_smul }
  refine LinearEquiv.ofBijective fL ⟨eval_injective hσ, ?_⟩
  let fK : LinearizedPoly K L σ →ₗ[K] (L →ₗ[K] L) := fL.restrictScalars K
  let eFun : LinearizedPoly K L σ ≃ₗ[K] (Fin (Module.finrank K L) → L) :=
    { toFun := LinearizedPoly.coeff
      invFun := fun c ↦ ⟨c⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ by ext k; simp [algebra_smul_coeff, Algebra.smul_def] }
  have hfin_dom : FiniteDimensional K (LinearizedPoly K L σ) := eFun.symm.finiteDimensional
  have hfin_eq : Module.finrank K (LinearizedPoly K L σ) = Module.finrank K (L →ₗ[K] L) := by
    rw [eFun.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, Module.finrank_linearMap]
  have hrange : LinearMap.range fK = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (eval_injective hσ), hfin_eq]
  intro T; exact LinearMap.range_eq_top.mp hrange T

/-- Applying `LinearizedRankMetric.evalLinearEquiv` returns `LinearizedRankMetric.eval`. -/
@[simp] theorem evalLinearEquiv_apply (hσ : IsGaloisGenerator K L σ) (f : LinearizedPoly K L σ) :
    evalLinearEquiv hσ f = eval f := rfl

/-- When $\sigma$ generates $\mathrm{Gal}(L/K)$, evaluation gives a $K$-algebra isomorphism
$\mathrm{LinearizedPoly}(K, L, \sigma) \simeq_K \mathrm{End}_K(L)$. -/
noncomputable def evalAlgEquiv [hσ : Fact (IsGaloisGenerator K L σ)] :
    LinearizedPoly K L σ ≃ₐ[K] (L →ₗ[K] L) :=
  AlgEquiv.ofRingEquiv
    (f :=
      { toEquiv := (evalLinearEquiv hσ.out).toEquiv
        map_mul' := eval_mul hσ.out
        map_add' := eval_add })
    (fun r ↦ by
      ext x
      change eval (frobMonomial 0 (algebraMap K L r)) x = (algebraMap K (L →ₗ[K] L) r) x
      rw [eval_frobMonomial hσ.out, zpow_zero, AlgEquiv.one_apply]
      simp [Algebra.smul_def])

/-- Applying `LinearizedRankMetric.evalAlgEquiv` returns `LinearizedRankMetric.eval`. -/
@[simp] theorem evalAlgEquiv_apply [Fact (IsGaloisGenerator K L σ)] (f : LinearizedPoly K L σ) :
    evalAlgEquiv f = eval f := rfl

end GaloisEvaluation

section RankMetricAndMRD

/-- The $K$-rank $\mathrm{rk}_K(T) = \dim_K(\mathrm{im}(T))$ of a $K$-linear endomorphism
$T \in \mathrm{End}_K(L)$. -/
noncomputable def endRk (T : L →ₗ[K] L) : ℕ := Module.finrank K (LinearMap.range T)

/-- Unfolding definition of `LinearizedRankMetric.endRk`. -/
theorem endRk_def (T : L →ₗ[K] L) : endRk T = Module.finrank K (LinearMap.range T) := rfl

/-- The rank $\mathrm{rk}(f) = \mathrm{rk}_K(\mathrm{eval}(f))$ of a $\sigma$-polynomial $f$. -/
noncomputable def rk (f : LinearizedPoly K L σ) : ℕ := endRk (eval f)

/-- Unfolding definition of `LinearizedRankMetric.rk`. -/
theorem rk_def (f : LinearizedPoly K L σ) : rk f = endRk (eval f) := rfl

/-- The minimum rank distance $d_{\mathrm{rk}}(C) = \inf \{ \mathrm{rk}_K(f - g) \mid f, g \in C,\,
f \ne g \}$ of a rank-metric code $C \subseteq \mathrm{End}_K(L)$
(defaulting to $0$ if $|C| \le 1$). -/
noncomputable def minRankDist (C : Set (L →ₗ[K] L)) : ℕ :=
  sInf { d : ℕ | ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ endRk (f - g) = d }

/-- Unfolding definition of `LinearizedRankMetric.minRankDist`. -/
theorem minRankDist_def (C : Set (L →ₗ[K] L)) :
    minRankDist C = sInf { d : ℕ | ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ endRk (f - g) = d } := rfl

/-- The minimum rank distance of $C$ is at most $\mathrm{rk}_K(f - g)$ for any distinct
$f, g \in C$. -/
theorem minRankDist_le {C : Set (L →ₗ[K] L)} {f g : L →ₗ[K] L}
    (hf : f ∈ C) (hg : g ∈ C) (hfg : f ≠ g) :
    minRankDist C ≤ endRk (f - g) :=
  Nat.sInf_le ⟨f, hf, g, hg, hfg, rfl⟩

/-- If $C$ contains at least two distinct elements and every distinct pair $f, g \in C$ satisfies
$d \le \mathrm{rk}_K(f - g)$, then $d \le d_{\mathrm{rk}}(C)$. -/
theorem le_minRankDist {C : Set (L →ₗ[K] L)} (hne : ∃ f ∈ C, ∃ g ∈ C, f ≠ g) {d : ℕ}
    (h : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → d ≤ endRk (f - g)) :
    d ≤ minRankDist C := by
  obtain ⟨f₀, hf₀, g₀, hg₀, hne₀⟩ := hne
  refine le_csInf ⟨endRk (f₀ - g₀), f₀, hf₀, g₀, hg₀, hne₀, rfl⟩ ?_
  rintro k ⟨f, hf, g, hg, hfg, rfl⟩; exact h f hf g hg hfg

/-- For any submodule $C \le \mathrm{End}_K(L)$, the minimum rank distance equals the minimum
nonzero rank in $C$. -/
theorem minRankDist_submodule_eq {R : Type*} [Ring R] [Module R (L →ₗ[K] L)]
    (C : Submodule R (L →ₗ[K] L)) :
    minRankDist (C : Set (L →ₗ[K] L)) =
      sInf { d : ℕ | ∃ T ∈ C, T ≠ 0 ∧ endRk T = d } := by
  rw [minRankDist_def]; congr 1; ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, g, hg, hfg, rfl⟩
    exact ⟨f - g, C.sub_mem hf hg, sub_ne_zero.mpr hfg, rfl⟩
  · rintro ⟨T, hT, hT0, rfl⟩
    exact ⟨T, hT, 0, C.zero_mem, hT0, by rw [sub_zero]⟩

private lemma one_le_endRk_of_ne_zero [FiniteDimensional K L] {T : L →ₗ[K] L} (hT : T ≠ 0) :
    1 ≤ endRk T := by
  by_contra! hlt
  have hbot : LinearMap.range T = ⊥ := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hlt)
  apply hT; ext x
  exact (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self T x)

private lemma endRk_le_finrank [FiniteDimensional K L] (T : L →ₗ[K] L) :
    endRk T ≤ Module.finrank K L := Submodule.finrank_le (LinearMap.range T)

/-- **Rank-metric Singleton bound**: for a finite extension field $L$ over $K$ of degree
$n = [L : K]$ and any code $C \subseteq \mathrm{End}_K(L)$ with $|C| \ge 2$,
$$|C| \le |K|^{n (n - d_{\mathrm{rk}}(C) + 1)}.$$ -/
theorem singleton_bound [Finite L] {C : Set (L →ₗ[K] L)} (hC : 2 ≤ Nat.card C) :
    Nat.card C ≤
      (Nat.card K) ^ (Module.finrank K L * (Module.finrank K L - minRankDist C + 1)) := by
  set n := Module.finrank K L
  set d := minRankDist C
  have hne : ∃ f ∈ C, ∃ g ∈ C, f ≠ g := by
    by_contra! hsub
    have : Subsingleton C := ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ Subtype.ext (hsub f hf g hg)⟩
    have hle : Nat.card C ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr ‹_›
    omega
  obtain ⟨f₀, hf₀, g₀, hg₀, hne₀⟩ := hne
  have hd_pos : 1 ≤ d := le_minRankDist ⟨f₀, hf₀, g₀, hg₀, hne₀⟩
    fun f _ g _ hfg ↦ one_le_endRk_of_ne_zero (sub_ne_zero.mpr hfg)
  have hd_le : d ≤ n := (minRankDist_le hf₀ hg₀ hne₀).trans (endRk_le_finrank (f₀ - g₀))
  set m := n - d + 1
  have hm_le : m ≤ n := by omega
  let b := Module.finBasis K L
  let Φ : (L →ₗ[K] L) → (Fin m → L) := fun T j ↦ T (b ⟨j.1, lt_of_lt_of_le j.isLt hm_le⟩)
  have hinj : Set.InjOn Φ C := by
    intro f hf g hg hfg; by_contra hne_fg
    have hd_fg : d ≤ endRk (f - g) := minRankDist_le hf hg hne_fg
    let ι : Fin m ↪ Fin n := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.isLt hm_le⟩,
      fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    have hli : LinearIndependent K (fun j : Fin m ↦ b (ι j)) :=
      b.linearIndependent.comp ι ι.injective
    have hker_le : Submodule.span K (Set.range (fun j : Fin m ↦ b (ι j))) ≤
        LinearMap.ker (f - g) := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      change (f - g) (b ⟨j.1, lt_of_lt_of_le j.isLt hm_le⟩) = 0
      rw [LinearMap.sub_apply, sub_eq_zero]; exact congrFun hfg j
    have hm_ker : m ≤ Module.finrank K (LinearMap.ker (f - g)) := by
      have hsp := finrank_span_eq_card hli
      rw [Fintype.card_fin] at hsp
      exact hsp ▸ Submodule.finrank_mono hker_le
    have hrk_null := LinearMap.finrank_range_add_finrank_ker (f - g)
    change endRk (f - g) + Module.finrank K (LinearMap.ker (f - g)) = n at hrk_null
    omega
  have hcard_le : Nat.card C ≤ Nat.card (Fin m → L) :=
    Nat.card_le_card_of_injective (fun x : C ↦ Φ x.1)
      (fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 hxy))
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K) (V := L), ← pow_mul]
    at hcard_le
  exact hcard_le

end RankMetricAndMRD

end EvaluationAndRank

/-- A rank-metric code $C \subseteq \mathrm{End}_K(L)$ is a *Maximum Rank Distance (MRD) code*
if $|C| \ge 2$ and $|C| = |K|^{n(n - d_{\mathrm{rk}}(C) + 1)}$ where $n = [L : K]$. -/
def IsMRD (K L : Type*) [Field K] [Field L] [Algebra K L] (C : Set (L →ₗ[K] L)) : Prop :=
  2 ≤ Nat.card C ∧
    Nat.card C = (Nat.card K) ^ (Module.finrank K L * (Module.finrank K L - minRankDist C + 1))

/-- Unfolding characterization of `LinearizedRankMetric.IsMRD`. -/
@[simp, grind =]
lemma isMRD_iff {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Set (L →ₗ[K] L)) :
    IsMRD K L C ↔ 2 ≤ Nat.card C ∧
      Nat.card C = (Nat.card K) ^ (Module.finrank K L * (Module.finrank K L - minRankDist C + 1)) :=
  Iff.rfl

section MRDCharacterization

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An $L$-linear rank-metric code $C \le \mathrm{End}_K(L)$ of $L$-dimension $k$
($1 \le k \le [L : K]$) over finite fields $K \subseteq L$ is MRD if and only if every nonzero
$T \in C$ has $\mathrm{rk}_K(T) \ge [L : K] - k + 1$. -/
theorem isMRD_submodule_iff [Finite K] [Finite L]
    (C : Submodule L (L →ₗ[K] L)) {k : ℕ} (hk : Module.finrank L C = k)
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank K L) :
    IsMRD K L (C : Set (L →ₗ[K] L)) ↔
      ∀ T ∈ C, T ≠ 0 → Module.finrank K L - k + 1 ≤ endRk T := by
  set n := Module.finrank K L
  have hn_pos : 0 < n := Module.finrank_pos
  have hK_gt : 1 < Nat.card K := Finite.one_lt_card
  have hcard_C : Nat.card (C : Set (L →ₗ[K] L)) = (Nat.card K) ^ (n * k) := by
    change Nat.card C = (Nat.card K) ^ (n * k)
    rw [Module.natCard_eq_pow_finrank (K := L) (V := C), hk,
      Module.natCard_eq_pow_finrank (K := K) (V := L), ← pow_mul]
  have hC_ge_two : 2 ≤ Nat.card (C : Set (L →ₗ[K] L)) := by
    rw [hcard_C]
    calc 2 ≤ Nat.card K := hK_gt
      _ = Nat.card K ^ 1 := (pow_one _).symm
      _ ≤ Nat.card K ^ (n * k) := Nat.pow_le_pow_right hK_gt.le (Nat.mul_pos hn_pos hk1)
  have hC_ne_bot : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  obtain ⟨T₀, hT₀_mem, hT₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne_bot
  have hd_le : minRankDist (C : Set (L →ₗ[K] L)) ≤ n := by
    have h1 := minRankDist_le hT₀_mem C.zero_mem hT₀_ne
    rw [sub_zero] at h1; exact h1.trans (endRk_le_finrank T₀)
  refine ⟨fun hMRD T hT hT0 ↦ ?_, fun hmin ↦ ⟨hC_ge_two, ?_⟩⟩
  · have hpow := hMRD.2; rw [hcard_C] at hpow
    have hk_eq : k = n - minRankDist (C : Set (L →ₗ[K] L)) + 1 :=
      Nat.eq_of_mul_eq_mul_left hn_pos (Nat.pow_right_injective hK_gt hpow)
    have hd_eq : minRankDist (C : Set (L →ₗ[K] L)) = n - k + 1 := by omega
    have hle := minRankDist_le hT C.zero_mem hT0
    rwa [sub_zero, hd_eq] at hle
  · apply le_antisymm (singleton_bound hC_ge_two)
    rw [hcard_C]
    refine Nat.pow_le_pow_right hK_gt.le (Nat.mul_le_mul_left n ?_)
    have hd_ge : n - k + 1 ≤ minRankDist (C : Set (L →ₗ[K] L)) := by
      rw [minRankDist_submodule_eq C]
      refine le_csInf ⟨endRk T₀, T₀, hT₀_mem, hT₀_ne, rfl⟩ ?_
      rintro d ⟨T, hT, hT0, rfl⟩; exact hmin T hT hT0
    omega

end MRDCharacterization

/-! ### 4. Formal Adjoint, Trace Pairing, $\sigma$-Support, and $\sigma$-Degree -/

section AdjointAndSupport

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : L ≃ₐ[K] L}

/-- The formal adjoint $f^* = \sum_{i=0}^{n-1} \sigma^i(f_{-i}) \sigma^i$ of a $\sigma$-polynomial
$f \in \mathrm{LinearizedPoly}(K, L, \sigma)$. -/
noncomputable def adjoint (f : LinearizedPoly K L σ) : LinearizedPoly K L σ where
  coeff i := (σ ^ i.1) (f.coeff (-i))

/-- Coefficient formula for the formal adjoint `LinearizedRankMetric.adjoint`. -/
@[simp] theorem adjoint_coeff (f : LinearizedPoly K L σ) (i : Fin (Module.finrank K L)) :
    (adjoint f).coeff i = (σ ^ i.1) (f.coeff (-i)) := rfl

/-- The formal adjoint of $0$ is $0$. -/
@[simp] theorem adjoint_zero : adjoint (0 : LinearizedPoly K L σ) = 0 := by ext i; simp

/-- The formal adjoint is additive. -/
@[simp] theorem adjoint_add (f g : LinearizedPoly K L σ) :
    adjoint (f + g) = adjoint f + adjoint g := by ext i; simp

/-- The formal adjoint preserves negation. -/
@[simp] theorem adjoint_neg (f : LinearizedPoly K L σ) :
    adjoint (-f) = -adjoint f := by ext i; simp

/-- The formal adjoint preserves subtraction. -/
@[simp] theorem adjoint_sub (f g : LinearizedPoly K L σ) :
    adjoint (f - g) = adjoint f - adjoint g := by ext i; simp

/-- The formal adjoint of $1$ is $1$. -/
@[simp] theorem adjoint_one : adjoint (1 : LinearizedPoly K L σ) = 1 := by
  rcases Nat.eq_zero_or_pos (Module.finrank K L) with hn | hn
  · ext i; exact Fin.elim0 (i.cast hn)
  · have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
    ext i; simp only [adjoint_coeff, one_coeff]
    by_cases hi : i = 0
    · subst hi; simp
    · have hni : (-i).1 ≠ 0 := fun h ↦ hi (neg_eq_zero.mp (Fin.ext h))
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hni, hi0]

private lemma adjoint_sum {ι : Type*} (s : Finset ι) (g : ι → LinearizedPoly K L σ) :
    adjoint (∑ i ∈ s, g i) = ∑ i ∈ s, adjoint (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, adjoint_add, ih, Finset.sum_insert ha]

section GaloisAdjoint

variable [FiniteDimensional K L] [IsGalois K L]

/-- The formal adjoint of a Frobenius monomial `frobMonomial k a` is
`frobMonomial (-k) ((σ ^ (-k)) a)`. -/
theorem adjoint_frobMonomial (hσ : IsGaloisGenerator K L σ) (k : ℤ) (a : L) :
    adjoint (frobMonomial (K := K) (L := L) (σ := σ) k a) =
      frobMonomial (-k) ((σ ^ (-k)) a) := by
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have : NeZero (Module.finrank K L) := ⟨hn.ne'⟩
  let k₀ := finOfInt (Module.finrank K L) hn k
  ext i; simp only [adjoint_coeff, coeff_frobMonomial]
  have hneg : ((-i).1 = k.natMod (Module.finrank K L)) ↔ i = -k₀ := by
    have h1 : ((-i).1 = k.natMod (Module.finrank K L)) ↔ -i = k₀ :=
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    rw [h1, neg_eq_iff_eq_neg]
  have hmk : (i.1 = (-k).natMod (Module.finrank K L)) ↔ i = -k₀ := by
    rw [← finOfInt_neg (Module.finrank K L) hn k]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  simp_rw [hneg, hmk]
  split_ifs with hi
  · subst hi
    have hval : (-k₀).1 = (-k).natMod (Module.finrank K L) :=
      congrArg Fin.val (finOfInt_neg (Module.finrank K L) hn k).symm
    rw [hval, ← zpow_eq_pow_natMod hσ (-k)]
  · simp

/-- The formal adjoint is an involution when $\sigma$ generates $\mathrm{Gal}(L/K)$:
$(f^*)^* = f$. -/
theorem adjoint_adjoint (hσ : IsGaloisGenerator K L σ) (f : LinearizedPoly K L σ) :
    adjoint (adjoint f) = f := by
  conv_lhs => rw [← sum_frobMonomial_coeff f]
  conv_rhs => rw [← sum_frobMonomial_coeff f]
  rw [adjoint_sum, adjoint_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoint_frobMonomial hσ, adjoint_frobMonomial hσ, neg_neg, ← AlgEquiv.mul_apply,
    ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply]

/-- The formal adjoint is anti-multiplicative when $\sigma$ generates $\mathrm{Gal}(L/K)$:
$(f g)^* = g^* f^*$. -/
theorem adjoint_mul (hσ : IsGaloisGenerator K L σ) (f g : LinearizedPoly K L σ) :
    adjoint (f * g) = adjoint g * adjoint f := by
  conv_lhs => rw [← sum_frobMonomial_coeff f, ← sum_frobMonomial_coeff g]
  conv_rhs => rw [← sum_frobMonomial_coeff f, ← sum_frobMonomial_coeff g]
  simp only [Finset.sum_mul, Finset.mul_sum, adjoint_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobMonomial_mul hσ, adjoint_frobMonomial hσ, adjoint_frobMonomial hσ,
    adjoint_frobMonomial hσ, frobMonomial_mul hσ, neg_add_rev, map_mul, zpow_add,
    AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply (σ ^ (-(j.1 : ℤ))),
    ← zpow_add, neg_add_cancel, zpow_zero, AlgEquiv.one_apply, mul_comm]

private lemma trace_algEquiv_apply (τ : L ≃ₐ[K] L) (z : L) :
    Algebra.trace K L (τ z) = Algebra.trace K L z := by
  apply (algebraMap K L).injective
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl

/-- Trace adjointness identity: for every $f \in \mathrm{LinearizedPoly}(K, L, \sigma)$ and
$x, y \in L$, $\mathrm{Tr}_{L/K}(\mathrm{eval}(f)(x) \cdot y) =
\mathrm{Tr}_{L/K}(x \cdot \mathrm{eval}(f^*)(y))$. -/
theorem trace_eval_adjoint (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (x y : L) :
    Algebra.trace K L (eval f x * y) = Algebra.trace K L (x * eval (adjoint f) y) := by
  conv_lhs => rw [← sum_frobMonomial_coeff f]
  conv_rhs => rw [← sum_frobMonomial_coeff f]
  rw [adjoint_sum, eval_sum, eval_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoint_frobMonomial hσ, eval_frobMonomial hσ, eval_frobMonomial hσ]
  have h1 : x * ((σ ^ (-(i.1 : ℤ))) (f.coeff i) * (σ ^ (-(i.1 : ℤ))) y) =
      (σ ^ (-(i.1 : ℤ))) ((σ ^ (i.1 : ℤ)) x * (f.coeff i * y)) := by
    rw [map_mul, map_mul, ← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      AlgEquiv.one_apply]
  rw [h1, trace_algEquiv_apply]; ring_nf

/-- Taking the formal adjoint preserves rank: $\mathrm{rk}(f^*) = \mathrm{rk}(f)$. -/
theorem rk_adjoint (hσ : IsGaloisGenerator K L σ) (f : LinearizedPoly K L σ) :
    rk (adjoint f) = rk f := by
  rw [rk_def, rk_def, endRk_def, endRk_def]
  have hker : LinearMap.ker (eval (adjoint f)) =
      (Algebra.traceForm K L).orthogonal (LinearMap.range (eval f)) := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, Algebra.traceForm_apply]
    refine ⟨fun hy x ↦ ?_, fun h ↦ ?_⟩
    · rw [trace_eval_adjoint hσ, hy, mul_zero, map_zero]
    · refine (traceForm_nondegenerate K L).1 (eval (adjoint f) y) fun x ↦ ?_
      rw [Algebra.traceForm_apply, mul_comm, ← trace_eval_adjoint hσ]; exact h x
  have hrn := LinearMap.finrank_range_add_finrank_ker (eval (adjoint f))
  have horth := LinearMap.BilinForm.finrank_orthogonal
    (traceForm_nondegenerate K L) (LinearMap.range (eval f))
  have hle : Module.finrank K (LinearMap.range (eval f)) ≤ Module.finrank K L :=
    Submodule.finrank_le _
  rw [hker, horth] at hrn; omega

end GaloisAdjoint

section SigmaSupportAndDegree

/-- The $\sigma$-support of a $\sigma$-polynomial $f$, consisting of all indices
$i \in \mathrm{Fin}([L : K])$ with $f_i \ne 0$. -/
noncomputable def sigmaSupp (f : LinearizedPoly K L σ) : Finset (Fin (Module.finrank K L)) :=
  let _ := Classical.decEq L
  Finset.univ.filter fun i ↦ f.coeff i ≠ 0

/-- Membership in `LinearizedRankMetric.sigmaSupp f`. -/
@[simp] theorem mem_sigmaSupp {f : LinearizedPoly K L σ} {i : Fin (Module.finrank K L)} :
    i ∈ sigmaSupp f ↔ f.coeff i ≠ 0 := by
  classical
  simp [sigmaSupp]

/-- The $\sigma$-support of $0$ is empty. -/
@[simp] theorem sigmaSupp_zero : sigmaSupp (0 : LinearizedPoly K L σ) = ∅ := by ext i; simp

/-- A $\sigma$-polynomial has empty $\sigma$-support if and only if it is $0$. -/
@[simp] theorem sigmaSupp_eq_empty_iff {f : LinearizedPoly K L σ} :
    sigmaSupp f = ∅ ↔ f = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem, LinearizedPoly.ext_iff, funext_iff]; simp

/-- The $\sigma$-support of a sum is contained in the union of the $\sigma$-supports. -/
theorem sigmaSupp_add_subset (f g : LinearizedPoly K L σ) :
    sigmaSupp (f + g) ⊆ sigmaSupp f ∪ sigmaSupp g := by
  intro i hi; simp only [mem_sigmaSupp, add_coeff, Finset.mem_union] at hi ⊢
  by_contra! h; exact hi (by rw [h.1, h.2, add_zero])

/-- Scaling on the left by $c \in L$ shrinks the $\sigma$-support. -/
theorem sigmaSupp_smul_subset (c : L) (f : LinearizedPoly K L σ) :
    sigmaSupp (c • f) ⊆ sigmaSupp f := by
  intro i hi; simp only [mem_sigmaSupp, smul_coeff] at hi ⊢
  exact right_ne_zero_of_mul hi

/-- The universal $\sigma$-support of a set $C \subseteq \mathrm{LinearizedPoly}(K, L, \sigma)$,
consisting of all indices $i$ where at least one member of $C$ has a nonzero coefficient. -/
noncomputable def univSigmaSupp (C : Set (LinearizedPoly K L σ)) :
    Finset (Fin (Module.finrank K L)) :=
  let _ := Classical.decPred fun i : Fin (Module.finrank K L) ↦ ∃ f ∈ C, f.coeff i ≠ 0
  Finset.univ.filter fun i ↦ ∃ f ∈ C, f.coeff i ≠ 0

/-- Membership in `LinearizedRankMetric.univSigmaSupp C`. -/
@[simp] theorem mem_univSigmaSupp {C : Set (LinearizedPoly K L σ)} {i : Fin (Module.finrank K L)} :
    i ∈ univSigmaSupp C ↔ ∃ f ∈ C, f.coeff i ≠ 0 := by
  classical
  simp [univSigmaSupp]

/-- Every member of $C$ has its $\sigma$-support contained in `univSigmaSupp C`. -/
theorem sigmaSupp_subset_univSigmaSupp {C : Set (LinearizedPoly K L σ)}
    {f : LinearizedPoly K L σ} (hf : f ∈ C) :
    sigmaSupp f ⊆ univSigmaSupp C := by
  intro i hi; rw [mem_univSigmaSupp]; exact ⟨f, hf, mem_sigmaSupp.mp hi⟩

/-- Every element of the $L$-span of $C$ has $\sigma$-support contained in `univSigmaSupp C`. -/
theorem sigmaSupp_subset_univSigmaSupp_of_mem_span {C : Set (LinearizedPoly K L σ)}
    {g : LinearizedPoly K L σ} (hg : g ∈ Submodule.span L C) :
    sigmaSupp g ⊆ univSigmaSupp C := by
  induction hg using Submodule.span_induction with
  | mem f hf => exact sigmaSupp_subset_univSigmaSupp hf
  | zero => simp
  | add f₁ f₂ _ _ hf₁ hf₂ =>
    exact (sigmaSupp_add_subset f₁ f₂).trans (Finset.union_subset hf₁ hf₂)
  | smul c f _ hf => exact (sigmaSupp_smul_subset c f).trans hf

/-- A family of nonzero $\sigma$-polynomials with pairwise disjoint $\sigma$-supports is
$L$-linearly independent. -/
theorem linearIndependent_of_pairwise_disjoint_sigmaSupp {ι : Type*}
    {f : ι → LinearizedPoly K L σ} (hne : ∀ j, f j ≠ 0)
    (hdisj : Pairwise fun j k ↦ Disjoint (sigmaSupp (f j)) (sigmaSupp (f k))) :
    LinearIndependent L f := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum j hj
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt sigmaSupp_eq_empty_iff.mp (hne j))
  have hcoeff_sum : ∑ k ∈ s, (c k • f k).coeff i = 0 := by
    rw [← sum_coeff, hsum, zero_coeff]
  rw [Finset.sum_eq_single j] at hcoeff_sum
  · rw [smul_coeff] at hcoeff_sum
    exact (mul_eq_zero.mp hcoeff_sum).resolve_right (mem_sigmaSupp.mp hi)
  · intro k _ hkj
    have hnot : i ∉ sigmaSupp (f k) := Finset.disjoint_left.mp (hdisj hkj.symm) hi
    rw [mem_sigmaSupp, not_not] at hnot
    rw [smul_coeff, hnot, mul_zero]
  · intro hj'; exact (hj' hj).elim

/-- If the $\sigma$-support of $g$ is not contained in `univSigmaSupp C`, then $g$ does not lie
in the $L$-span of $C$. -/
theorem notMem_span_of_not_sigmaSupp_subset {C : Set (LinearizedPoly K L σ)}
    {g : LinearizedPoly K L σ} (hnot : ¬ sigmaSupp g ⊆ univSigmaSupp C) :
    g ∉ Submodule.span L C :=
  fun hg ↦ hnot (sigmaSupp_subset_univSigmaSupp_of_mem_span hg)

/-- The $\sigma$-degree $\deg_\sigma(f)$ of a $\sigma$-polynomial $f$, defined as the maximum
index $i \in \{0, \dots, [L : K] - 1\}$ with $f_i \ne 0$, or $0$ if $f = 0$. -/
noncomputable def sigmaDeg (f : LinearizedPoly K L σ) : ℕ := (sigmaSupp f).sup Fin.val

/-- Unfolding definition of `LinearizedRankMetric.sigmaDeg`. -/
theorem sigmaDeg_def (f : LinearizedPoly K L σ) :
    sigmaDeg f = (sigmaSupp f).sup Fin.val := rfl

/-- The $\sigma$-degree of $0$ is $0$. -/
@[simp] theorem sigmaDeg_zero : sigmaDeg (0 : LinearizedPoly K L σ) = 0 := by simp [sigmaDeg]

/-- Every index $i$ with $f_i \ne 0$ satisfies $i \le \deg_\sigma(f)$. -/
theorem le_sigmaDeg_of_coeff_ne_zero {f : LinearizedPoly K L σ}
    {i : Fin (Module.finrank K L)} (hi : f.coeff i ≠ 0) :
    i.1 ≤ sigmaDeg f :=
  Finset.le_sup (f := Fin.val) (mem_sigmaSupp.mpr hi)

/-- For a finite-dimensional extension $L / K$, every $\sigma$-polynomial has $\sigma$-degree
strictly less than $[L : K]$. -/
theorem sigmaDeg_lt [FiniteDimensional K L] (f : LinearizedPoly K L σ) :
    sigmaDeg f < Module.finrank K L := by
  rw [sigmaDeg, Finset.sup_lt_iff Module.finrank_pos]
  intro i _; exact i.isLt

/-- For any nonzero $\sigma$-polynomial $f$, its coefficient at $\deg_\sigma(f)$ is nonzero. -/
theorem coeff_sigmaDeg_ne_zero [FiniteDimensional K L] {f : LinearizedPoly K L σ} (hf : f ≠ 0) :
    f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ ≠ 0 := by
  have hne : (sigmaSupp f).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt sigmaSupp_eq_empty_iff.mp hf)
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup (sigmaSupp f) hne Fin.val
  have hfin : (⟨sigmaDeg f, sigmaDeg_lt f⟩ : Fin (Module.finrank K L)) = i := Fin.ext hi_eq
  rw [hfin]; exact mem_sigmaSupp.mp hi_mem

/-- Every coefficient of $f$ at an index strictly exceeding $\deg_\sigma(f)$ is zero. -/
theorem coeff_eq_zero_of_sigmaDeg_lt {f : LinearizedPoly K L σ}
    {i : Fin (Module.finrank K L)} (hi : sigmaDeg f < i.1) :
    f.coeff i = 0 := by
  by_contra hne; exact (not_le_of_gt hi) (le_sigmaDeg_of_coeff_ne_zero hne)

end SigmaSupportAndDegree

end AdjointAndSupport

/-! ### 5. Concrete Witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ -/

section ConcreteWitnesses

open Polynomial

private noncomputable abbrev gf4Poly : (ZMod 2)[X] := X ^ 2 + X + 1

private instance : Finite (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  Module.finite_of_finite (ZMod 2)

private instance : IsGalois (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  inferInstance

private lemma gf4Poly_natDegree : gf4Poly.natDegree = 2 := by
  dsimp [gf4Poly]; rw [add_assoc]; compute_degree!

private lemma gf4Poly_monic : gf4Poly.Monic := by
  dsimp [gf4Poly]; rw [add_assoc]; monicity!

private lemma irreducible_gf4Poly : Irreducible gf4Poly := by
  have hdeg := gf4Poly_natDegree
  rw [gf4Poly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  rw [mem_roots gf4Poly_monic.ne_zero, IsRoot.def] at ha
  have h0 : Polynomial.eval a (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := ha
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h0
  fin_cases a <;> revert h0 <;> decide

private lemma gf4_char_two {F : Type*} [Field F] [Algebra (ZMod 2) F] : (1 : F) + 1 = 0 := by
  rw [← map_one (algebraMap (ZMod 2) F), ← map_add, show (1 : ZMod 2) + 1 = 0 from rfl, map_zero]

private lemma gf4_self_add {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) : x + x = 0 := by
  calc x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [gf4_char_two, zero_mul]

private lemma exists_root_gf4Poly : ∃ α : SplittingField gf4Poly, α ^ 2 = α + 1 := by
  let F4 := SplittingField gf4Poly
  have hsplits : Splits (gf4Poly.map (algebraMap (ZMod 2) F4)) := SplittingField.splits gf4Poly
  have hcard : (gf4Poly.map (algebraMap (ZMod 2) F4)).roots.card = 2 := by
    rw [← hsplits.natDegree_eq_card_roots, natDegree_map, gf4Poly_natDegree]
  have hpos : 0 < (gf4Poly.map (algebraMap (ZMod 2) F4)).roots.card := by omega
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
  rw [mem_roots (gf4Poly_monic.map _).ne_zero, IsRoot.def] at hα
  have h0 : α ^ 2 + α + 1 = 0 := by simpa using hα
  refine ⟨α, ?_⟩
  calc α ^ 2 = (α ^ 2 + α + 1) + (α + 1) - (α + α) - (1 + 1) := by ring
    _ = α + 1 := by rw [h0, gf4_self_add α, gf4_char_two]; ring

private lemma gf4_finrank : Module.finrank (ZMod 2) (SplittingField gf4Poly) = 2 := by
  let K4 := AdjoinRoot gf4Poly
  have : Fact (Irreducible gf4Poly) := ⟨irreducible_gf4Poly⟩
  let β := AdjoinRoot.root gf4Poly
  have hβ0 : β ^ 2 + β + 1 = 0 := by simpa using AdjoinRoot.eval₂_root gf4Poly
  have hsplits : Splits (gf4Poly.map (algebraMap (ZMod 2) K4)) := by
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; simpa using hβ0) :
      (X - C β) ∣ gf4Poly.map (algebraMap (ZMod 2) K4))
    have hq_ne : q ≠ 0 := by
      rintro rfl; rw [mul_zero] at hq
      exact (gf4Poly_monic.map (algebraMap (ZMod 2) K4)).ne_zero hq
    have hq_deg : q.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [natDegree_map, gf4Poly_natDegree, natDegree_mul (X_sub_C_ne_zero β) hq_ne,
        natDegree_X_sub_C] at h1
      omega
    rw [hq]; exact Splits.mul (Splits.X_sub_C β) (Splits.of_natDegree_le_one (by omega))
  have hadj : Algebra.adjoin (ZMod 2) (gf4Poly.rootSet K4) = ⊤ := by
    rw [eq_top_iff]; intro x hx; clear hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ ?_ n)
      exact Algebra.subset_adjoin ((mem_rootSet_of_ne gf4Poly_monic.ne_zero).mpr
        (by simpa [aeval_def] using hβ0))
  have his : IsSplittingField (ZMod 2) K4 gf4Poly := ⟨hsplits, hadj⟩
  let e : K4 ≃ₐ[ZMod 2] SplittingField gf4Poly := IsSplittingField.algEquiv K4 gf4Poly
  rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis gf4Poly_monic.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim gf4Poly_monic.ne_zero, gf4Poly_natDegree]

private lemma gf4_frob_root :
    ∃ α : SplittingField gf4Poly,
      frobeniusAlgEquiv (ZMod 2) (SplittingField gf4Poly) α = α + 1 := by
  obtain ⟨α, hα_sq⟩ := exists_root_gf4Poly
  exact ⟨α, by simp [frobeniusAlgEquiv_apply, hα_sq]⟩

/-- Positive Galois-generator witness over $\mathbb{F}_4 / \mathbb{F}_2$: the relative Frobenius
automorphism $x \mapsto x^2$ on $\mathrm{SplittingField}(X^2 + X + 1)$ over $\mathbb{F}_2$ is a
cyclic Galois generator. -/
theorem exists_isGaloisGenerator_gf4 :
    ∃ σ : SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) ≃ₐ[ZMod 2]
        SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]),
      IsGaloisGenerator (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) σ ∧
        orderOf σ = 2 := by
  let σ := frobeniusAlgEquiv (ZMod 2) (SplittingField gf4Poly)
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) (SplittingField gf4Poly)
  exact ⟨σ, hgen, by rw [orderOf_eq_finrank_of_isGaloisGenerator hgen, gf4_finrank]⟩

private lemma gf4_ne_add_one {F : Type*} [Field F] (x : F) : x + 1 ≠ x := fun h ↦
  one_ne_zero (by
    calc (1 : F) = (x + 1) - x := by ring
      _ = x - x := by rw [h]
      _ = 0 := sub_self x)

/-- Noncommutativity witness in `LinearizedPoly` over $\mathbb{F}_4 / \mathbb{F}_2$: for a root
$\alpha \in \mathbb{F}_4$ of $X^2 + X + 1$, $(\alpha \cdot 1) \cdot \sigma \ne \sigma \cdot
(\alpha \cdot 1)$. -/
theorem exists_noncomm_linearizedPoly_gf4 :
    ∃ (σ : SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) ≃ₐ[ZMod 2]
        SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))
      (f g : LinearizedPoly (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) σ),
      f * g ≠ g * f := by
  let F4 := SplittingField gf4Poly
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) F4
  obtain ⟨α, hσα⟩ := gf4_frob_root
  refine ⟨σ, frobMonomial 0 α, frobMonomial 1 1, fun heq ↦ ?_⟩
  rw [frobMonomial_mul hgen, frobMonomial_mul hgen, zero_add, add_zero, zpow_zero, zpow_one,
    AlgEquiv.one_apply, mul_one, one_mul, hσα] at heq
  have hcoeff := congrArg (fun p : LinearizedPoly (ZMod 2) F4 σ ↦
    p.coeff ⟨1, by rw [gf4_finrank]; norm_num⟩) heq
  have h1 : (1 : ℤ).natMod (Module.finrank (ZMod 2) F4) = 1 := by rw [gf4_finrank]; decide
  simp only [coeff_frobMonomial, h1, ↓reduceIte] at hcoeff
  exact gf4_ne_add_one α hcoeff.symm

/-- Evaluation algebra-isomorphism witness over $\mathbb{F}_4 / \mathbb{F}_2$: under `evalAlgEquiv`,
$\sigma^2 = 1$ in $\mathrm{End}_{\mathbb{F}_2}(\mathbb{F}_4)$ while $\sigma \ne 1$. -/
theorem exists_evalAlgEquiv_gf4 :
    ∃ (σ : SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) ≃ₐ[ZMod 2]
        SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))
      (_ : IsGalois (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])))
      (_ : Fact (IsGaloisGenerator (ZMod 2)
        (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) σ)),
      let e := evalAlgEquiv (K := ZMod 2)
        (L := SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) (σ := σ)
      e (frobMonomial 1 1) ≠ 1 ∧ e (frobMonomial 1 1 * frobMonomial 1 1) = 1 := by
  let F4 := SplittingField gf4Poly
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) F4
  refine ⟨σ, inferInstance, ⟨hgen⟩, ?_, ?_⟩
  · intro h1
    obtain ⟨α, hσα⟩ := gf4_frob_root
    have hval := DFunLike.congr_fun h1 α
    change eval (σ := σ) (frobMonomial 1 1) α = (1 : F4 →ₗ[ZMod 2] F4) α at hval
    rw [eval_frobMonomial hgen, zpow_one, one_mul, one_apply_eq_self, hσα] at hval
    exact gf4_ne_add_one α hval
  · rw [frobMonomial_mul hgen, one_mul, zpow_one, map_one]
    ext x
    simp only [evalAlgEquiv_apply, eval_frobMonomial hgen, one_mul, one_apply_eq_self]
    have hpow : σ ^ Module.finrank (ZMod 2) F4 = 1 := pow_finrank_eq_one hgen
    rw [gf4_finrank] at hpow
    exact DFunLike.congr_fun hpow x

/-- Positive MRD code witness over $\mathbb{F}_4 / \mathbb{F}_2$: the $1$-dimensional
$\mathbb{F}_4$-subspace spanned by $\mathrm{id}_{\mathbb{F}_4}$ is a $[2 \times 2, 1, 2]$ MRD code
of cardinality $4$ and minimum rank distance $2$. -/
theorem exists_isMRD_gf4 :
    ∃ C : Submodule (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))
        (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) →ₗ[ZMod 2]
          SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])),
      Module.finrank (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) C = 1 ∧
      IsMRD (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))
        (C : Set (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) →ₗ[ZMod 2]
          SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))) := by
  let F4 := SplittingField gf4Poly
  let C : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {(1 : F4 →ₗ[ZMod 2] F4)}
  have hk : Module.finrank F4 C = 1 := finrank_span_singleton one_ne_zero
  refine ⟨C, hk, ?_⟩
  rw [isMRD_submodule_iff C hk le_rfl (by rw [gf4_finrank]; norm_num)]
  intro T hT hT0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hT
  have hc : c ≠ 0 := by rintro rfl; exact hT0 (zero_smul F4 _)
  have hrange : LinearMap.range (c • (1 : F4 →ₗ[ZMod 2] F4)) = ⊤ := by
    rw [eq_top_iff]; intro y _; exact ⟨c⁻¹ * y, by simp [mul_inv_cancel_left₀ hc]⟩
  rw [endRk_def, hrange, finrank_top, gf4_finrank]

/-- Negative MRD code witness over $\mathbb{F}_4 / \mathbb{F}_2$: the $1$-dimensional
$\mathbb{F}_4$-subspace spanned by the trace map $x \mapsto x^2 + x$ has cardinality $4$ and
minimum rank distance $1 < 2$, so it is not MRD. -/
theorem exists_not_isMRD_gf4 :
    ∃ C : Submodule (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))
        (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) →ₗ[ZMod 2]
          SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])),
      Module.finrank (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) C = 1 ∧
      ¬ IsMRD (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))
        (C : Set (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) →ₗ[ZMod 2]
          SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))) := by
  let F4 := SplittingField gf4Poly
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) F4
  let T₀ : F4 →ₗ[ZMod 2] F4 := eval (σ := σ) (frobMonomial 1 1 + frobMonomial 0 1)
  obtain ⟨α, hσα⟩ := gf4_frob_root
  have hT₀_α : T₀ α = 1 := by
    simp only [T₀, eval_add, LinearMap.add_apply, eval_frobMonomial hgen, zpow_one, zpow_zero,
      AlgEquiv.one_apply, one_mul]
    change frobeniusAlgEquiv (ZMod 2) (SplittingField gf4Poly) α + α = 1
    rw [hσα, add_assoc, add_comm 1 α, ← add_assoc, gf4_self_add α, zero_add]
  have hT₀_ne : T₀ ≠ 0 := fun h0 ↦
    one_ne_zero (show (1 : F4) = 0 by rw [← hT₀_α, h0, LinearMap.zero_apply])
  let C : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {T₀}
  have hk : Module.finrank F4 C = 1 := finrank_span_singleton hT₀_ne
  refine ⟨C, hk, ?_⟩
  rw [isMRD_submodule_iff C hk le_rfl (by rw [gf4_finrank]; norm_num)]
  push Not
  refine ⟨T₀, Submodule.subset_span (Set.mem_singleton T₀), hT₀_ne, ?_⟩
  have hT₀_1 : T₀ 1 = 0 := by
    simpa [T₀, eval_frobMonomial hgen] using (gf4_char_two (F := F4))
  have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker T₀) := by
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {(1 : F4)}) = 1 :=
      finrank_span_singleton one_ne_zero
    exact h1 ▸ Submodule.finrank_mono
      (Submodule.span_le.mpr fun _ h ↦ by rcases h with rfl; exact hT₀_1)
  have hrn : endRk T₀ + Module.finrank (ZMod 2) (LinearMap.ker T₀) = Module.finrank (ZMod 2) F4 :=
    LinearMap.finrank_range_add_finrank_ker T₀
  rw [gf4_finrank] at hrn ⊢; omega

end ConcreteWitnesses

end LinearizedRankMetric
