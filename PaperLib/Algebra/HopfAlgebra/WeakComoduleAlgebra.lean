module

public import PaperLib.Algebra.HopfAlgebra.WeakHopf
public import PaperLib.Algebra.Coalgebra.LeftComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
public import PaperLib.Algebra.HopfAlgebra.BiGalois
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Weak Comodule, Bicomodule, and Multicomodule Algebras

Over a commutative semiring $R$, this module develops comodule-algebra structures over weak
bialgebras in the sense of Böhm–Nill–Szlachányi:

1. **Weak left comodule algebras**: `HopfAlgebra.WeakLeftComoduleAlgebra`, relaxing unitality of
   the left coaction $\beta : A \to W \otimes_R A$ to
   $(1 \otimes x)\beta(1) = (\varepsilon_R \otimes \mathrm{id}_A)(\beta(x))$, together with
   idempotence of $\beta(1)$, weak left coinvariants `weakLeftCoinvariants`, the canonical bridge
   from ordinary `Coalgebra.LeftComoduleAlgebra`, and the regular self-instance on any weak
   bialgebra $W$ (whose weak left coinvariants coincide with `HopfAlgebra.sourceSubalgebra`).
2. **Weak right comodule algebras**: `HopfAlgebra.WeakRightComoduleAlgebra`, with
   $\rho(1)(x \otimes 1) = (\mathrm{id}_A \otimes \varepsilon_L)(\rho(x))$, weak right
   coinvariants `weakRightCoinvariants`, the bridge from `TauCeti.ComoduleAlgebra`, and the
   regular self-instance on any weak bialgebra $W$ (whose weak right coinvariants coincide with
   `HopfAlgebra.targetSubalgebra`).
3. **Weak bicomodule algebras, homomorphisms, and equivalences**:
   `HopfAlgebra.WeakBicomoduleAlgebra`, `HopfAlgebra.WeakBicomoduleAlgHom`, and
   `HopfAlgebra.WeakBicomoduleAlgEquiv`.
4. **Weak multicomodule algebras**: `HopfAlgebra.WeakMulticomoduleAlgebra` for indexed families
   $\{W_i\}_{i \in I}$ and $\{W'_j\}_{j \in J}$ of weak bialgebras with pairwise commuting distinct
   left coactions ($i \neq k$), pairwise commuting distinct right coactions ($j \neq l$), and
   left-right bicomodule compatibility, together with the singleton specialization from
   `WeakBicomoduleAlgebra`, reindexing along injective maps, and concrete strictly non-Hopf
   witnesses over $R \times R$.

## Main declarations

- `HopfAlgebra.WeakLeftComoduleAlgebra`, `HopfAlgebra.WeakLeftComoduleAlgebra.weakLeftCoinvariants`,
  `HopfAlgebra.WeakLeftComoduleAlgebra.ofLeftComoduleAlgebra`,
  `HopfAlgebra.WeakLeftComoduleAlgebra.instSelf`.
- `HopfAlgebra.WeakRightComoduleAlgebra`,
  `HopfAlgebra.WeakRightComoduleAlgebra.weakRightCoinvariants`,
  `HopfAlgebra.WeakRightComoduleAlgebra.ofComoduleAlgebra`,
  `HopfAlgebra.WeakRightComoduleAlgebra.instSelf`.
- `HopfAlgebra.WeakBicomoduleAlgebra`, `HopfAlgebra.WeakBicomoduleAlgebra.instSelf`,
  `HopfAlgebra.WeakBicomoduleAlgebra.ofBicomoduleAlgebra`,
  `HopfAlgebra.WeakBicomoduleAlgHom`, `HopfAlgebra.WeakBicomoduleAlgEquiv`.
- `HopfAlgebra.WeakMulticomoduleAlgebra`,
  `HopfAlgebra.WeakMulticomoduleAlgebra.ofBicomoduleAlgebra`,
  `HopfAlgebra.WeakMulticomoduleAlgebra.reindex`,
  `HopfAlgebra.WeakMulticomoduleAlgebra.prodSelf`,
  `HopfAlgebra.WeakMulticomoduleAlgebra.prodSelfTwo`.
-/

public section

universe u uI uJ uI' uJ' v v₁ v₂ w w₁ w₂ w₃

open Coalgebra TensorProduct

namespace HopfAlgebra

/-! ### 1. Weak Left Comodule Algebras -/

/-- A weak left comodule algebra over a weak bialgebra $W$: an $R$-algebra $A$ equipped with a
left $W$-comodule structure whose coaction $\beta : A \to W \otimes_R A$ is multiplicative and
satisfies the weak unit law
$(1 \otimes x)\beta(1) = (\varepsilon_R \otimes \mathrm{id}_A)(\beta(x))$. -/
class WeakLeftComoduleAlgebra (R : Type u) (W : Type v) (A : Type w) [CommSemiring R]
    [Semiring W] [WeakBialgebra R W] [Semiring A] [Algebra R A]
    extends Coalgebra.LeftComodule R W A where
  /-- The left coaction preserves multiplication: $\beta(xy) = \beta(x)\beta(y)$. -/
  lcoact_mul (x y : A) :
    Coalgebra.LeftComodule.lcoact (R := R) (C := W) (x * y) =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) x *
        Coalgebra.LeftComodule.lcoact (R := R) (C := W) y
  /-- Weak unit compatibility:
  $(1 \otimes x)\beta(1) = (\varepsilon_R \otimes \mathrm{id}_A)(\beta(x))$. -/
  one_tmul_mul_lcoact_one (x : A) :
    ((1 : W) ⊗ₜ[R] x) * Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) =
      (counitalRight R W).rTensor A (Coalgebra.LeftComodule.lcoact (R := R) (C := W) x)

namespace WeakLeftComoduleAlgebra

attribute [simp] lcoact_mul

section Basic

variable {R : Type u} {W : Type v} {A : Type w} [CommSemiring R] [Semiring W]
  [WeakBialgebra R W] [Semiring A] [Algebra R A] [WeakLeftComoduleAlgebra R W A]

/-- In any weak left comodule algebra, $\beta(1)$ is an idempotent in $W \otimes_R A$. -/
theorem lcoact_one_mul_self :
    Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) *
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) := by
  rw [← lcoact_mul, one_mul]

/-- Right multiplication by $\beta(1)$ fixes every image $\beta(x)$. -/
@[simp]
theorem mul_lcoact_one_eq (x : A) :
    Coalgebra.LeftComodule.lcoact (R := R) (C := W) x *
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) x := by
  rw [← lcoact_mul, mul_one]

/-- Left multiplication by $\beta(1)$ fixes every image $\beta(x)$. -/
@[simp]
theorem lcoact_one_mul_eq (x : A) :
    Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) *
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) x =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) x := by
  rw [← lcoact_mul, one_mul]

/-- Applying $\varepsilon_R \otimes \mathrm{id}_A$ fixes $\beta(1)$. -/
@[simp]
theorem rTensor_counitalRight_lcoact_one :
    (counitalRight R W).rTensor A (Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A)) =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) := by
  rw [← one_tmul_mul_lcoact_one, ← Algebra.TensorProduct.one_def, one_mul]

/-- Scalar elements coact by scaling $\beta(1)$. -/
theorem lcoact_algebraMap (r : R) :
    Coalgebra.LeftComodule.lcoact (R := R) (C := W) (algebraMap R A r) =
      r • Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]

variable (R W A)

/-- The subalgebra of weak left coinvariants
${}^{\mathrm{co}\, W} A = \{a \in A \mid \beta(a) = (1 \otimes a)\beta(1)\}$. -/
def weakLeftCoinvariants : Subalgebra R A where
  carrier :=
    {a : A | Coalgebra.LeftComodule.lcoact (R := R) (C := W) a =
      ((1 : W) ⊗ₜ[R] a) * Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A)}
  mul_mem' {a b} ha hb := by
    change Coalgebra.LeftComodule.lcoact (R := R) (C := W) (a * b) = _
    rw [lcoact_mul, ha, mul_assoc, lcoact_one_mul_eq, hb, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by
    change Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) = _
    rw [← Algebra.TensorProduct.one_def, one_mul]
  add_mem' {a b} ha hb := by
    change Coalgebra.LeftComodule.lcoact (R := R) (C := W) (a + b) = _
    rw [map_add, ha, hb, TensorProduct.tmul_add, add_mul]
  zero_mem' := by
    change Coalgebra.LeftComodule.lcoact (R := R) (C := W) (0 : A) = _
    rw [map_zero, TensorProduct.tmul_zero, zero_mul]
  algebraMap_mem' r := by
    change Coalgebra.LeftComodule.lcoact (R := R) (C := W) (algebraMap R A r) = _
    rw [lcoact_algebraMap, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul]

/-- Definitional carrier characterization of `weakLeftCoinvariants`. -/
theorem weakLeftCoinvariants_def :
    (weakLeftCoinvariants R W A : Set A) =
      {a : A | Coalgebra.LeftComodule.lcoact (R := R) (C := W) a =
        ((1 : W) ⊗ₜ[R] a) * Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A)} := by
  rfl

variable {R W A}

/-- Membership characterization of weak left coinvariants. -/
@[simp]
theorem mem_weakLeftCoinvariants_iff {a : A} :
    a ∈ weakLeftCoinvariants R W A ↔
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) a =
        ((1 : W) ⊗ₜ[R] a) * Coalgebra.LeftComodule.lcoact (R := R) (C := W) (1 : A) := by
  rfl

/-- Equivalent characterization of weak left coinvariants via
$\varepsilon_R \otimes \mathrm{id}_A$. -/
theorem mem_weakLeftCoinvariants_iff_rTensor_counitalRight {a : A} :
    a ∈ weakLeftCoinvariants R W A ↔
      Coalgebra.LeftComodule.lcoact (R := R) (C := W) a =
        (counitalRight R W).rTensor A (Coalgebra.LeftComodule.lcoact (R := R) (C := W) a) := by
  rw [mem_weakLeftCoinvariants_iff, one_tmul_mul_lcoact_one]

end Basic

section Bridge

variable (R : Type u) (H : Type v) (A : Type w) [CommSemiring R] [Semiring H]
  [Bialgebra R H] [Semiring A] [Algebra R A]

/-- Every ordinary left comodule algebra over a bialgebra $H$ is canonically a weak left comodule
algebra over `WeakBialgebra.ofBialgebra R H`. -/
@[expose, instance_reducible]
def ofLeftComoduleAlgebra [Coalgebra.LeftComoduleAlgebra R H A] :
    let _ := WeakBialgebra.ofBialgebra R H
    WeakLeftComoduleAlgebra R H A := by
  let _ := WeakBialgebra.ofBialgebra R H
  exact
    { toLeftComodule := inferInstance
      lcoact_mul := Coalgebra.LeftComoduleAlgebra.lcoact_mul
      one_tmul_mul_lcoact_one := fun x => by
        rw [Coalgebra.LeftComoduleAlgebra.lcoact_one, mul_one]
        have hcr : counitalRight R H = Algebra.linearMap R H ∘ₗ counit (R := R) := by
          ext h; exact counitalRight_ofBialgebra R H h
        rw [hcr, LinearMap.rTensor_comp, LinearMap.comp_apply,
          Coalgebra.LeftComodule.lcounit_apply, LinearMap.rTensor_tmul,
          Algebra.linearMap_apply, map_one] }

/-- Definitional characterization of the underlying left comodule of
`WeakLeftComoduleAlgebra.ofLeftComoduleAlgebra`. -/
theorem ofLeftComoduleAlgebra_toLeftComodule [hA : Coalgebra.LeftComoduleAlgebra R H A] :
    let _ := WeakBialgebra.ofBialgebra R H
    (ofLeftComoduleAlgebra R H A).toLeftComodule = hA.toLeftComodule :=
  rfl

/-- Definitional unfolding of the left coaction on
`WeakLeftComoduleAlgebra.ofLeftComoduleAlgebra`. -/
theorem ofLeftComoduleAlgebra_def [hA : Coalgebra.LeftComoduleAlgebra R H A] :
    let _ := WeakBialgebra.ofBialgebra R H
    (ofLeftComoduleAlgebra R H A).toLeftComodule.lcoact = hA.toLeftComodule.lcoact :=
  rfl

end Bridge

section RegularSelf

variable (R : Type u) (W : Type v) [CommSemiring R] [Semiring W] [WeakBialgebra R W]

private def midContractL (a b : W) : W ⊗[R] (W ⊗[R] W) →ₗ[R] W ⊗[R] W :=
  (TensorProduct.lid R W).toLinearMap.lTensor W ∘ₗ
    (TensorProduct.map (counit (R := R) ∘ₗ LinearMap.mulLeft R a)
      (LinearMap.mulLeft R b)).lTensor W

private theorem midContractL_tmul (a b u v w : W) :
    midContractL R W a b (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
      u ⊗ₜ[R] (counit (R := R) (a * v) • (b * w)) := by
  simp [midContractL]

private theorem sum_midContractL_comul_lTensor (u x v : W) :
    ∑ i ∈ (ℛ R x).index,
        midContractL R W ((ℛ R x).left i) ((ℛ R x).right i)
          ((comul (R := R)).lTensor W (u ⊗ₜ[R] v)) =
      u ⊗ₜ[R] (x * v) := by
  have hcounit :
      TensorProduct.lid R W ((counit (R := R)).rTensor W (comul (R := R) (x * v))) = x * v := by
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  rw [← hcounit, WeakBialgebra.comul_mul, ← (ℛ R x).eq]
  simp only [LinearMap.lTensor_tmul]
  rw [← (ℛ R v).eq]
  simp only [TensorProduct.tmul_sum, map_sum, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    midContractL_tmul]
  rw [Finset.sum_comm]

private theorem one_tmul_mul_comul_one_eq (x : W) :
    ((1 : W) ⊗ₜ[R] x) * comul (R := R) (1 : W) =
      (counitalRight R W).rTensor W (comul (R := R) x) := by
  have h1 := WeakBialgebra.comul_one_right (R := R) (W := W)
  rw [Coalgebra.coassoc_apply] at h1
  have hsum := congr_arg
    (fun t => ∑ i ∈ (ℛ R x).index, midContractL R W ((ℛ R x).left i) ((ℛ R x).right i) t) h1
  have hlhs :
      ∑ i ∈ (ℛ R x).index,
          midContractL R W ((ℛ R x).left i) ((ℛ R x).right i)
            ((comul (R := R)).lTensor W (comul (R := R) (1 : W))) =
        ((1 : W) ⊗ₜ[R] x) * comul (R := R) (1 : W) := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [map_sum, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact sum_midContractL_comul_lTensor R W ((ℛ R (1 : W)).left j) x ((ℛ R (1 : W)).right j)
  have hrhs :
      ∑ i ∈ (ℛ R x).index,
          midContractL R W ((ℛ R x).left i) ((ℛ R x).right i)
            (((1 : W) ⊗ₜ[R] comul (R := R) (1 : W)) *
              TensorProduct.assoc R W W W (comul (R := R) (1 : W) ⊗ₜ[R] (1 : W))) =
        (counitalRight R W).rTensor W (comul (R := R) x) := by
    let φ (u v : W) : W ⊗[R] W →ₗ[R] W ⊗[R] W :=
      TensorProduct.map ((LinearMap.smulRight LinearMap.id u) ∘ₗ
        (counit (R := R) ∘ₗ LinearMap.mulRight R v)) LinearMap.id
    have hφ : ∀ u v a b : W, φ u v (a ⊗ₜ[R] b) = (counit (R := R) (a * v) • u) ⊗ₜ[R] b := by
      intro u v a b; simp [φ]
    have hmul : comul (R := R) x * comul (R := R) (1 : W) = comul (R := R) x := by
      rw [← WeakBialgebra.comul_mul, mul_one]
    have hstep :
        ∑ k ∈ (ℛ R (1 : W)).index,
            φ ((ℛ R (1 : W)).left k) ((ℛ R (1 : W)).right k)
              (comul (R := R) x * comul (R := R) (1 : W)) =
          (counitalRight R W).rTensor W (comul (R := R) x) := by
      rw [hmul, ← (ℛ R x).eq]
      simp only [map_sum, hφ, LinearMap.rTensor_tmul, counitalRight_eq_sum R W (ℛ R (1 : W)),
        TensorProduct.sum_tmul]
      rw [Finset.sum_comm]
    rw [← hstep]
    conv_rhs => rw [← (ℛ R x).eq, ← (ℛ R (1 : W)).eq]
    conv_lhs => rw [← (ℛ R (1 : W)).eq]
    simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_tmul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, midContractL_tmul, hφ,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Every weak bialgebra $W$ is a weak left comodule algebra over itself via comultiplication. -/
instance instSelf : WeakLeftComoduleAlgebra R W W where
  toLeftComodule := Coalgebra.LeftComodule.instSelf
  lcoact_mul := WeakBialgebra.comul_mul
  one_tmul_mul_lcoact_one x := by exact one_tmul_mul_comul_one_eq R W x

/-- The weak left coinvariants of a weak bialgebra $W$ over itself coincide with the source
subalgebra $W_R$. -/
@[simp]
theorem weakLeftCoinvariants_self :
    weakLeftCoinvariants R W W = sourceSubalgebra R W := by
  ext x
  rw [mem_weakLeftCoinvariants_iff, mem_sourceSubalgebra_iff, ← mem_sourceSubmodule_iff,
    mem_sourceSubmodule_iff_comul, Coalgebra.LeftComodule.lcoact_self]

end RegularSelf

end WeakLeftComoduleAlgebra

/-! ### 2. Weak Right Comodule Algebras -/

/-- A weak right comodule algebra over a weak bialgebra $W$: an $R$-algebra $A$ equipped with a
right $W$-comodule structure whose coaction $\rho : A \to A \otimes_R W$ is multiplicative and
satisfies the weak unit law
$\rho(1)(x \otimes 1) = (\mathrm{id}_A \otimes \varepsilon_L)(\rho(x))$. -/
class WeakRightComoduleAlgebra (R : Type u) (W : Type v) (A : Type w) [CommSemiring R]
    [Semiring W] [WeakBialgebra R W] [Semiring A] [Algebra R A]
    extends TauCeti.Comodule R W A where
  /-- The right coaction preserves multiplication: $\rho(xy) = \rho(x)\rho(y)$. -/
  coact_mul (x y : A) :
    TauCeti.Comodule.coact (R := R) (C := W) (x * y) =
      TauCeti.Comodule.coact (R := R) (C := W) x *
        TauCeti.Comodule.coact (R := R) (C := W) y
  /-- Weak unit compatibility:
  $\rho(1)(x \otimes 1) = (\mathrm{id}_A \otimes \varepsilon_L)(\rho(x))$. -/
  coact_one_mul_tmul_one (x : A) :
    TauCeti.Comodule.coact (R := R) (C := W) (1 : A) * (x ⊗ₜ[R] (1 : W)) =
      (counitalLeft R W).lTensor A (TauCeti.Comodule.coact (R := R) (C := W) x)

namespace WeakRightComoduleAlgebra

attribute [simp] coact_mul

section Basic

variable {R : Type u} {W : Type v} {A : Type w} [CommSemiring R] [Semiring W]
  [WeakBialgebra R W] [Semiring A] [Algebra R A] [WeakRightComoduleAlgebra R W A]

/-- In any weak right comodule algebra, $\rho(1)$ is an idempotent in $A \otimes_R W$. -/
theorem coact_one_mul_self :
    TauCeti.Comodule.coact (R := R) (C := W) (1 : A) *
      TauCeti.Comodule.coact (R := R) (C := W) (1 : A) =
      TauCeti.Comodule.coact (R := R) (C := W) (1 : A) := by
  rw [← coact_mul, one_mul]

/-- Right multiplication by $\rho(1)$ fixes every image $\rho(x)$. -/
@[simp]
theorem coact_mul_one (x : A) :
    TauCeti.Comodule.coact (R := R) (C := W) x *
      TauCeti.Comodule.coact (R := R) (C := W) (1 : A) =
      TauCeti.Comodule.coact (R := R) (C := W) x := by
  rw [← coact_mul, mul_one]

/-- Left multiplication by $\rho(1)$ fixes every image $\rho(x)$. -/
@[simp]
theorem coact_one_mul (x : A) :
    TauCeti.Comodule.coact (R := R) (C := W) (1 : A) *
      TauCeti.Comodule.coact (R := R) (C := W) x =
      TauCeti.Comodule.coact (R := R) (C := W) x := by
  rw [← coact_mul, one_mul]

/-- Applying $\mathrm{id}_A \otimes \varepsilon_L$ fixes $\rho(1)$. -/
@[simp]
theorem lTensor_counitalLeft_coact_one :
    (counitalLeft R W).lTensor A (TauCeti.Comodule.coact (R := R) (C := W) (1 : A)) =
      TauCeti.Comodule.coact (R := R) (C := W) (1 : A) := by
  rw [← coact_one_mul_tmul_one, ← Algebra.TensorProduct.one_def, mul_one]

/-- Scalar elements coact by scaling $\rho(1)$. -/
theorem coact_algebraMap (r : R) :
    TauCeti.Comodule.coact (R := R) (C := W) (algebraMap R A r) =
      r • TauCeti.Comodule.coact (R := R) (C := W) (1 : A) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]

variable (R W A)

/-- The subalgebra of weak right coinvariants
$A^{\mathrm{co}\, W} = \{a \in A \mid \rho(a) = \rho(1)(a \otimes 1)\}$. -/
def weakRightCoinvariants : Subalgebra R A where
  carrier :=
    {a : A | TauCeti.Comodule.coact (R := R) (C := W) a =
      TauCeti.Comodule.coact (R := R) (C := W) (1 : A) * (a ⊗ₜ[R] (1 : W))}
  mul_mem' {a b} ha hb := by
    change TauCeti.Comodule.coact (R := R) (C := W) (a * b) = _
    rw [coact_mul, hb, ← mul_assoc, coact_mul_one, ha, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by
    change TauCeti.Comodule.coact (R := R) (C := W) (1 : A) = _
    rw [← Algebra.TensorProduct.one_def, mul_one]
  add_mem' {a b} ha hb := by
    change TauCeti.Comodule.coact (R := R) (C := W) (a + b) = _
    rw [map_add, ha, hb, TensorProduct.add_tmul, mul_add]
  zero_mem' := by
    change TauCeti.Comodule.coact (R := R) (C := W) (0 : A) = _
    rw [map_zero, TensorProduct.zero_tmul, mul_zero]
  algebraMap_mem' r := by
    change TauCeti.Comodule.coact (R := R) (C := W) (algebraMap R A r) = _
    rw [coact_algebraMap, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
      mul_smul_comm, ← Algebra.TensorProduct.one_def, mul_one]

/-- Definitional carrier characterization of `weakRightCoinvariants`. -/
theorem weakRightCoinvariants_def :
    (weakRightCoinvariants R W A : Set A) =
      {a : A | TauCeti.Comodule.coact (R := R) (C := W) a =
        TauCeti.Comodule.coact (R := R) (C := W) (1 : A) * (a ⊗ₜ[R] (1 : W))} := by
  rfl

variable {R W A}

/-- Membership characterization of weak right coinvariants. -/
@[simp]
theorem mem_weakRightCoinvariants_iff {a : A} :
    a ∈ weakRightCoinvariants R W A ↔
      TauCeti.Comodule.coact (R := R) (C := W) a =
        TauCeti.Comodule.coact (R := R) (C := W) (1 : A) * (a ⊗ₜ[R] (1 : W)) := by
  rfl

/-- Equivalent characterization of weak right coinvariants via
$\mathrm{id}_A \otimes \varepsilon_L$. -/
theorem mem_weakRightCoinvariants_iff_lTensor_counitalLeft {a : A} :
    a ∈ weakRightCoinvariants R W A ↔
      TauCeti.Comodule.coact (R := R) (C := W) a =
        (counitalLeft R W).lTensor A (TauCeti.Comodule.coact (R := R) (C := W) a) := by
  rw [mem_weakRightCoinvariants_iff, coact_one_mul_tmul_one]

end Basic

section Bridge

variable (R : Type u) (H : Type v) (A : Type w) [CommSemiring R] [Semiring H]
  [Bialgebra R H] [Semiring A] [Algebra R A]

/-- Every ordinary right comodule algebra over a bialgebra $H$ is canonically a weak right
comodule algebra over `WeakBialgebra.ofBialgebra R H`. -/
@[expose, instance_reducible]
def ofComoduleAlgebra [TauCeti.ComoduleAlgebra R H A] :
    let _ := WeakBialgebra.ofBialgebra R H
    WeakRightComoduleAlgebra R H A := by
  let _ := WeakBialgebra.ofBialgebra R H
  exact
    { toComodule := inferInstance
      coact_mul := TauCeti.ComoduleAlgebra.coact_mul
      coact_one_mul_tmul_one := fun x => by
        rw [TauCeti.ComoduleAlgebra.coact_one, one_mul]
        have hcl : counitalLeft R H = Algebra.linearMap R H ∘ₗ counit (R := R) := by
          ext h; exact counitalLeft_ofBialgebra R H h
        rw [hcl, LinearMap.lTensor_comp, LinearMap.comp_apply,
          TauCeti.Comodule.lTensor_counit_coact, LinearMap.lTensor_tmul,
          Algebra.linearMap_apply, map_one] }

/-- Definitional characterization of the underlying right comodule of
`WeakRightComoduleAlgebra.ofComoduleAlgebra`. -/
theorem ofComoduleAlgebra_toComodule [hA : TauCeti.ComoduleAlgebra R H A] :
    let _ := WeakBialgebra.ofBialgebra R H
    (ofComoduleAlgebra R H A).toComodule = hA.toComodule :=
  rfl

/-- Definitional unfolding of the right coaction on
`WeakRightComoduleAlgebra.ofComoduleAlgebra`. -/
theorem ofComoduleAlgebra_def [hA : TauCeti.ComoduleAlgebra R H A] :
    let _ := WeakBialgebra.ofBialgebra R H
    (ofComoduleAlgebra R H A).toComodule.coact = hA.toComodule.coact :=
  rfl

end Bridge

section RegularSelf

variable (R : Type u) (W : Type v) [CommSemiring R] [Semiring W] [WeakBialgebra R W]

private def midContractR (a b : W) : W ⊗[R] (W ⊗[R] W) →ₗ[R] W ⊗[R] W :=
  (TensorProduct.rid R W).toLinearMap.rTensor W ∘ₗ
    (TensorProduct.assoc R W R W).symm.toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mulRight R a)
      (TensorProduct.map (counit (R := R) ∘ₗ LinearMap.mulRight R b) LinearMap.id)

private theorem midContractR_tmul (a b u v w : W) :
    midContractR R W a b (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
      (counit (R := R) (v * b) • (u * a)) ⊗ₜ[R] w := by
  simp [midContractR]

private theorem sum_midContractR_assoc_comul (x u v : W) :
    ∑ i ∈ (ℛ R x).index,
        midContractR R W ((ℛ R x).left i) ((ℛ R x).right i)
          (TensorProduct.assoc R W W W ((comul (R := R)).rTensor W (u ⊗ₜ[R] v))) =
      (u * x) ⊗ₜ[R] v := by
  have hcounit :
      TensorProduct.rid R W ((counit (R := R)).lTensor W (comul (R := R) (u * x))) = u * x := by
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  rw [← hcounit, WeakBialgebra.comul_mul, ← (ℛ R x).eq]
  simp only [LinearMap.rTensor_tmul]
  rw [← (ℛ R u).eq]
  simp only [TensorProduct.sum_tmul, map_sum, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, midContractR_tmul]

private theorem comul_one_mul_tmul_one_eq (x : W) :
    comul (R := R) (1 : W) * (x ⊗ₜ[R] (1 : W)) =
      (counitalLeft R W).lTensor W (comul (R := R) x) := by
  have h1 := WeakBialgebra.comul_one_right (R := R) (W := W)
  have hsum := congr_arg
    (fun t => ∑ i ∈ (ℛ R x).index, midContractR R W ((ℛ R x).left i) ((ℛ R x).right i) t) h1
  have hlhs :
      ∑ i ∈ (ℛ R x).index,
          midContractR R W ((ℛ R x).left i) ((ℛ R x).right i)
            (TensorProduct.assoc R W W W ((comul (R := R)).rTensor W (comul (R := R) (1 : W)))) =
        comul (R := R) (1 : W) * (x ⊗ₜ[R] (1 : W)) := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [map_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact sum_midContractR_assoc_comul R W x ((ℛ R (1 : W)).left j) ((ℛ R (1 : W)).right j)
  have hrhs :
      ∑ i ∈ (ℛ R x).index,
          midContractR R W ((ℛ R x).left i) ((ℛ R x).right i)
            (((1 : W) ⊗ₜ[R] comul (R := R) (1 : W)) *
              TensorProduct.assoc R W W W (comul (R := R) (1 : W) ⊗ₜ[R] (1 : W))) =
        (counitalLeft R W).lTensor W (comul (R := R) x) := by
    let ψ (u v : W) : W ⊗[R] W →ₗ[R] W ⊗[R] W :=
      TensorProduct.map LinearMap.id
        ((LinearMap.smulRight LinearMap.id v) ∘ₗ (counit (R := R) ∘ₗ LinearMap.mulLeft R u))
    have hψ : ∀ u v a b : W, ψ u v (a ⊗ₜ[R] b) = a ⊗ₜ[R] (counit (R := R) (u * b) • v) := by
      intro u v a b; simp [ψ]
    have hmul : comul (R := R) (1 : W) * comul (R := R) x = comul (R := R) x := by
      rw [← WeakBialgebra.comul_mul, one_mul]
    have hstep :
        ∑ k ∈ (ℛ R (1 : W)).index,
            ψ ((ℛ R (1 : W)).left k) ((ℛ R (1 : W)).right k)
              (comul (R := R) (1 : W) * comul (R := R) x) =
          (counitalLeft R W).lTensor W (comul (R := R) x) := by
      rw [hmul, ← (ℛ R x).eq]
      simp only [map_sum, hψ, LinearMap.lTensor_tmul, counitalLeft_eq_sum R W (ℛ R (1 : W)),
        TensorProduct.tmul_sum]
      rw [Finset.sum_comm]
    rw [← hstep]
    conv_rhs => rw [← (ℛ R x).eq, ← (ℛ R (1 : W)).eq]
    conv_lhs => rw [← (ℛ R (1 : W)).eq]
    simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_tmul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, midContractR_tmul, hψ,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_assoc]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Every weak bialgebra $W$ is a weak right comodule algebra over itself via comultiplication. -/
instance instSelf : WeakRightComoduleAlgebra R W W where
  toComodule := TauCeti.Comodule.instSelf R W
  coact_mul := WeakBialgebra.comul_mul
  coact_one_mul_tmul_one x := by exact comul_one_mul_tmul_one_eq R W x

/-- The weak right coinvariants of a weak bialgebra $W$ over itself coincide with the target
subalgebra $W_L$. -/
@[simp]
theorem weakRightCoinvariants_self :
    weakRightCoinvariants R W W = targetSubalgebra R W := by
  ext x
  rw [mem_weakRightCoinvariants_iff, mem_targetSubalgebra_iff, ← mem_targetSubmodule_iff,
    mem_targetSubmodule_iff_comul, TauCeti.Comodule.instSelf_coact]

end RegularSelf

end WeakRightComoduleAlgebra

/-! ### 3. Weak Bicomodule Algebras, Homomorphisms, and Equivalences -/

/-- A $(W_1, W_2)$-weak bicomodule algebra over weak bialgebras $W_1$ and $W_2$: an $R$-algebra
$A$ equipped with compatible weak left $W_1$-comodule algebra and weak right $W_2$-comodule
algebra structures. -/
class WeakBicomoduleAlgebra (R : Type u) (W₁ : Type v₁) (W₂ : Type v₂) (A : Type w)
    [CommSemiring R] [Semiring W₁] [WeakBialgebra R W₁] [Semiring W₂] [WeakBialgebra R W₂]
    [Semiring A] [Algebra R A] [WeakLeftComoduleAlgebra R W₁ A]
    [WeakRightComoduleAlgebra R W₂ A] : Prop
    extends Coalgebra.Bicomodule R W₁ W₂ A

namespace WeakBicomoduleAlgebra

/-- Every weak bialgebra $W$ is a $(W, W)$-weak bicomodule algebra over itself via
comultiplication. -/
instance instSelf (R : Type u) (W : Type v) [CommSemiring R] [Semiring W] [WeakBialgebra R W] :
    WeakBicomoduleAlgebra R W W W where
  bicomodule_compat := Coalgebra.coassoc

/-- Every ordinary $(H_1, H_2)$-bicomodule algebra over bialgebras $H_1$ and $H_2$ is canonically
a weak bicomodule algebra. -/
theorem ofBicomoduleAlgebra (R : Type u) (H₁ : Type v₁) (H₂ : Type v₂) (A : Type w)
    [CommSemiring R] [Semiring H₁] [Bialgebra R H₁] [Semiring H₂] [Bialgebra R H₂]
    [Semiring A] [Algebra R A] [Coalgebra.LeftComoduleAlgebra R H₁ A]
    [TauCeti.ComoduleAlgebra R H₂ A] [Coalgebra.BicomoduleAlgebra R H₁ H₂ A] :
    let _ := WeakBialgebra.ofBialgebra R H₁
    let _ := WeakBialgebra.ofBialgebra R H₂
    let _ := WeakLeftComoduleAlgebra.ofLeftComoduleAlgebra R H₁ A
    let _ := WeakRightComoduleAlgebra.ofComoduleAlgebra R H₂ A
    WeakBicomoduleAlgebra R H₁ H₂ A := by
  let _ := WeakBialgebra.ofBialgebra R H₁
  let _ := WeakBialgebra.ofBialgebra R H₂
  let _ := WeakLeftComoduleAlgebra.ofLeftComoduleAlgebra R H₁ A
  let _ := WeakRightComoduleAlgebra.ofComoduleAlgebra R H₂ A
  exact { bicomodule_compat := Coalgebra.Bicomodule.bicomodule_compat }

end WeakBicomoduleAlgebra

/-- A homomorphism of $(W_1, W_2)$-weak bicomodule algebras: an $R$-algebra homomorphism
intertwining both the left $W_1$-coaction and the right $W_2$-coaction. -/
structure WeakBicomoduleAlgHom (R : Type u) (W₁ : Type v₁) (W₂ : Type v₂)
    (A : Type w₁) (B : Type w₂) [CommSemiring R] [Semiring W₁] [WeakBialgebra R W₁]
    [Semiring W₂] [WeakBialgebra R W₂] [Semiring A] [Algebra R A]
    [WeakLeftComoduleAlgebra R W₁ A] [WeakRightComoduleAlgebra R W₂ A]
    [WeakBicomoduleAlgebra R W₁ W₂ A] [Semiring B] [Algebra R B]
    [WeakLeftComoduleAlgebra R W₁ B] [WeakRightComoduleAlgebra R W₂ B]
    [WeakBicomoduleAlgebra R W₁ W₂ B] extends A →ₐ[R] B where
  /-- Left $W_1$-colinearity: $(\mathrm{id}_{W_1} \otimes f) \circ \beta_A = \beta_B \circ f$. -/
  map_lcoact' :
    toAlgHom.toLinearMap.lTensor W₁ ∘ₗ
        Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := A) =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := B) ∘ₗ toAlgHom.toLinearMap
  /-- Right $W_2$-colinearity: $(f \otimes \mathrm{id}_{W_2}) \circ \rho_A = \rho_B \circ f$. -/
  map_coact' :
    toAlgHom.toLinearMap.rTensor W₂ ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := W₂) (M := A) =
      TauCeti.Comodule.coact (R := R) (C := W₂) (M := B) ∘ₗ toAlgHom.toLinearMap

namespace WeakBicomoduleAlgHom

/-- The identity homomorphism of a weak bicomodule algebra. -/
def id (R : Type u) (W₁ : Type v₁) (W₂ : Type v₂) (A : Type w₁) [CommSemiring R]
    [Semiring W₁] [WeakBialgebra R W₁] [Semiring W₂] [WeakBialgebra R W₂]
    [Semiring A] [Algebra R A] [WeakLeftComoduleAlgebra R W₁ A]
    [WeakRightComoduleAlgebra R W₂ A] [WeakBicomoduleAlgebra R W₁ W₂ A] :
    WeakBicomoduleAlgHom R W₁ W₂ A A where
  toAlgHom := AlgHom.id R A
  map_lcoact' := by simp
  map_coact' := by simp

section API

variable {R : Type u} {W₁ : Type v₁} {W₂ : Type v₂} {A : Type w₁} {B : Type w₂} {C : Type w₃}
  [CommSemiring R] [Semiring W₁] [WeakBialgebra R W₁] [Semiring W₂] [WeakBialgebra R W₂]
  [Semiring A] [Algebra R A] [WeakLeftComoduleAlgebra R W₁ A]
  [WeakRightComoduleAlgebra R W₂ A] [WeakBicomoduleAlgebra R W₁ W₂ A]
  [Semiring B] [Algebra R B] [WeakLeftComoduleAlgebra R W₁ B]
  [WeakRightComoduleAlgebra R W₂ B] [WeakBicomoduleAlgebra R W₁ W₂ B]
  [Semiring C] [Algebra R C] [WeakLeftComoduleAlgebra R W₁ C]
  [WeakRightComoduleAlgebra R W₂ C] [WeakBicomoduleAlgebra R W₁ W₂ C]

instance instFunLike : FunLike (WeakBicomoduleAlgHom R W₁ W₂ A B) A B where
  coe f := f.toAlgHom
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

instance instRingHomClass : RingHomClass (WeakBicomoduleAlgHom R W₁ W₂ A B) A B where
  map_mul f := f.toAlgHom.map_mul
  map_one f := f.toAlgHom.map_one
  map_add f := f.toAlgHom.map_add
  map_zero f := f.toAlgHom.map_zero

instance instAlgHomClass : AlgHomClass (WeakBicomoduleAlgHom R W₁ W₂ A B) R A B where
  commutes f := f.toAlgHom.commutes

@[simp]
theorem coe_toAlgHom (f : WeakBicomoduleAlgHom R W₁ W₂ A B) : ⇑f.toAlgHom = f := rfl

@[simp]
theorem toAlgHom_apply (f : WeakBicomoduleAlgHom R W₁ W₂ A B) (a : A) : f.toAlgHom a = f a := rfl

@[simp]
theorem coe_mk (f : A →ₐ[R] B) (hl hr) :
    ((⟨f, hl, hr⟩ : WeakBicomoduleAlgHom R W₁ W₂ A B) : A → B) = f := rfl

@[ext]
theorem ext {f g : WeakBicomoduleAlgHom R W₁ W₂ A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Pointwise left $W_1$-colinearity of a weak bicomodule algebra homomorphism. -/
theorem map_lcoact_apply (f : WeakBicomoduleAlgHom R W₁ W₂ A B) (a : A) :
    f.toAlgHom.toLinearMap.lTensor W₁
        (Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) a) =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (f a) :=
  LinearMap.congr_fun f.map_lcoact' a

/-- Pointwise right $W_2$-colinearity of a weak bicomodule algebra homomorphism. -/
theorem map_coact_apply (f : WeakBicomoduleAlgHom R W₁ W₂ A B) (a : A) :
    f.toAlgHom.toLinearMap.rTensor W₂
        (TauCeti.Comodule.coact (R := R) (C := W₂) a) =
      TauCeti.Comodule.coact (R := R) (C := W₂) (f a) :=
  LinearMap.congr_fun f.map_coact' a

@[simp]
theorem id_apply (a : A) : id R W₁ W₂ A a = a := by rfl

@[simp]
theorem toAlgHom_id : (id R W₁ W₂ A).toAlgHom = AlgHom.id R A := by rfl

/-- Composition of weak bicomodule algebra homomorphisms. -/
def comp (g : WeakBicomoduleAlgHom R W₁ W₂ B C) (f : WeakBicomoduleAlgHom R W₁ W₂ A B) :
    WeakBicomoduleAlgHom R W₁ W₂ A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_lcoact' := by
    ext a
    simp only [AlgHom.comp_toLinearMap, LinearMap.lTensor_comp, LinearMap.comp_apply]
    rw [f.map_lcoact_apply, g.map_lcoact_apply]
    rfl
  map_coact' := by
    ext a
    simp only [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply]
    rw [f.map_coact_apply, g.map_coact_apply]
    rfl

@[simp]
theorem comp_apply (g : WeakBicomoduleAlgHom R W₁ W₂ B C)
    (f : WeakBicomoduleAlgHom R W₁ W₂ A B) (a : A) : g.comp f a = g (f a) := by rfl

@[simp]
theorem toAlgHom_comp (g : WeakBicomoduleAlgHom R W₁ W₂ B C)
    (f : WeakBicomoduleAlgHom R W₁ W₂ A B) :
    (g.comp f).toAlgHom = g.toAlgHom.comp f.toAlgHom := by rfl

@[simp]
theorem id_comp (f : WeakBicomoduleAlgHom R W₁ W₂ A B) : (id R W₁ W₂ B).comp f = f := by
  ext a; rfl

@[simp]
theorem comp_id (f : WeakBicomoduleAlgHom R W₁ W₂ A B) : f.comp (id R W₁ W₂ A) = f := by
  ext a; rfl

theorem comp_assoc {D : Type*} [Semiring D] [Algebra R D] [WeakLeftComoduleAlgebra R W₁ D]
    [WeakRightComoduleAlgebra R W₂ D] [WeakBicomoduleAlgebra R W₁ W₂ D]
    (h : WeakBicomoduleAlgHom R W₁ W₂ C D) (g : WeakBicomoduleAlgHom R W₁ W₂ B C)
    (f : WeakBicomoduleAlgHom R W₁ W₂ A B) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext a; rfl

/-- A weak bicomodule algebra homomorphism preserves weak left coinvariants. -/
theorem mapsTo_weakLeftCoinvariants (f : WeakBicomoduleAlgHom R W₁ W₂ A B) {a : A}
    (ha : a ∈ WeakLeftComoduleAlgebra.weakLeftCoinvariants R W₁ A) :
    f a ∈ WeakLeftComoduleAlgebra.weakLeftCoinvariants R W₁ B := by
  rw [WeakLeftComoduleAlgebra.mem_weakLeftCoinvariants_iff_rTensor_counitalRight] at ha ⊢
  have hcomm :
      f.toAlgHom.toLinearMap.lTensor W₁ ∘ₗ (counitalRight R W₁).rTensor A =
        (counitalRight R W₁).rTensor B ∘ₗ f.toAlgHom.toLinearMap.lTensor W₁ := by
    apply TensorProduct.ext'; intro w x; simp
  calc
    Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (f a)
      = f.toAlgHom.toLinearMap.lTensor W₁
          (Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) a) := (f.map_lcoact_apply a).symm
    _ = f.toAlgHom.toLinearMap.lTensor W₁
          ((counitalRight R W₁).rTensor A
            (Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) a)) := congr_arg _ ha
    _ = (counitalRight R W₁).rTensor B
          (f.toAlgHom.toLinearMap.lTensor W₁
            (Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) a)) :=
        LinearMap.congr_fun hcomm _
    _ = (counitalRight R W₁).rTensor B
          (Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (f a)) := by
        rw [f.map_lcoact_apply]

/-- A weak bicomodule algebra homomorphism preserves weak right coinvariants. -/
theorem mapsTo_weakRightCoinvariants (f : WeakBicomoduleAlgHom R W₁ W₂ A B) {a : A}
    (ha : a ∈ WeakRightComoduleAlgebra.weakRightCoinvariants R W₂ A) :
    f a ∈ WeakRightComoduleAlgebra.weakRightCoinvariants R W₂ B := by
  rw [WeakRightComoduleAlgebra.mem_weakRightCoinvariants_iff_lTensor_counitalLeft] at ha ⊢
  have hcomm :
      f.toAlgHom.toLinearMap.rTensor W₂ ∘ₗ (counitalLeft R W₂).lTensor A =
        (counitalLeft R W₂).lTensor B ∘ₗ f.toAlgHom.toLinearMap.rTensor W₂ := by
    apply TensorProduct.ext'; intro x w; simp
  calc
    TauCeti.Comodule.coact (R := R) (C := W₂) (f a)
      = f.toAlgHom.toLinearMap.rTensor W₂
          (TauCeti.Comodule.coact (R := R) (C := W₂) a) := (f.map_coact_apply a).symm
    _ = f.toAlgHom.toLinearMap.rTensor W₂
          ((counitalLeft R W₂).lTensor A
            (TauCeti.Comodule.coact (R := R) (C := W₂) a)) := congr_arg _ ha
    _ = (counitalLeft R W₂).lTensor B
          (f.toAlgHom.toLinearMap.rTensor W₂
            (TauCeti.Comodule.coact (R := R) (C := W₂) a)) :=
        LinearMap.congr_fun hcomm _
    _ = (counitalLeft R W₂).lTensor B
          (TauCeti.Comodule.coact (R := R) (C := W₂) (f a)) := by
        rw [f.map_coact_apply]

end API

end WeakBicomoduleAlgHom

/-- An equivalence of $(W_1, W_2)$-weak bicomodule algebras: an $R$-algebra equivalence
intertwining both the left $W_1$-coaction and the right $W_2$-coaction. -/
structure WeakBicomoduleAlgEquiv (R : Type u) (W₁ : Type v₁) (W₂ : Type v₂)
    (A : Type w₁) (B : Type w₂) [CommSemiring R] [Semiring W₁] [WeakBialgebra R W₁]
    [Semiring W₂] [WeakBialgebra R W₂] [Semiring A] [Algebra R A]
    [WeakLeftComoduleAlgebra R W₁ A] [WeakRightComoduleAlgebra R W₂ A]
    [WeakBicomoduleAlgebra R W₁ W₂ A] [Semiring B] [Algebra R B]
    [WeakLeftComoduleAlgebra R W₁ B] [WeakRightComoduleAlgebra R W₂ B]
    [WeakBicomoduleAlgebra R W₁ W₂ B] extends A ≃ₐ[R] B where
  /-- Left $W_1$-colinearity of the equivalence. -/
  map_lcoact' :
    toAlgEquiv.toLinearMap.lTensor W₁ ∘ₗ
        Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := A) =
      Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := B) ∘ₗ toAlgEquiv.toLinearMap
  /-- Right $W_2$-colinearity of the equivalence. -/
  map_coact' :
    toAlgEquiv.toLinearMap.rTensor W₂ ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := W₂) (M := A) =
      TauCeti.Comodule.coact (R := R) (C := W₂) (M := B) ∘ₗ toAlgEquiv.toLinearMap

namespace WeakBicomoduleAlgEquiv

/-- The identity equivalence of a weak bicomodule algebra. -/
def refl (R : Type u) (W₁ : Type v₁) (W₂ : Type v₂) (A : Type w₁) [CommSemiring R]
    [Semiring W₁] [WeakBialgebra R W₁] [Semiring W₂] [WeakBialgebra R W₂]
    [Semiring A] [Algebra R A] [WeakLeftComoduleAlgebra R W₁ A]
    [WeakRightComoduleAlgebra R W₂ A] [WeakBicomoduleAlgebra R W₁ W₂ A] :
    WeakBicomoduleAlgEquiv R W₁ W₂ A A where
  toAlgEquiv := AlgEquiv.refl
  map_lcoact' := by
    have h : (AlgEquiv.refl : A ≃ₐ[R] A).toLinearMap = LinearMap.id := rfl
    rw [h, LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
  map_coact' := by
    have h : (AlgEquiv.refl : A ≃ₐ[R] A).toLinearMap = LinearMap.id := rfl
    rw [h, LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]

section API

variable {R : Type u} {W₁ : Type v₁} {W₂ : Type v₂} {A : Type w₁} {B : Type w₂} {C : Type w₃}
  [CommSemiring R] [Semiring W₁] [WeakBialgebra R W₁] [Semiring W₂] [WeakBialgebra R W₂]
  [Semiring A] [Algebra R A] [WeakLeftComoduleAlgebra R W₁ A]
  [WeakRightComoduleAlgebra R W₂ A] [WeakBicomoduleAlgebra R W₁ W₂ A]
  [Semiring B] [Algebra R B] [WeakLeftComoduleAlgebra R W₁ B]
  [WeakRightComoduleAlgebra R W₂ B] [WeakBicomoduleAlgebra R W₁ W₂ B]
  [Semiring C] [Algebra R C] [WeakLeftComoduleAlgebra R W₁ C]
  [WeakRightComoduleAlgebra R W₂ C] [WeakBicomoduleAlgebra R W₁ W₂ C]

instance instEquivLike : EquivLike (WeakBicomoduleAlgEquiv R W₁ W₂ A B) A B where
  coe e := e.toAlgEquiv
  inv e := e.toAlgEquiv.symm
  left_inv e := e.toAlgEquiv.left_inv
  right_inv e := e.toAlgEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

instance instRingEquivClass : RingEquivClass (WeakBicomoduleAlgEquiv R W₁ W₂ A B) A B where
  map_mul e := e.toAlgEquiv.map_mul
  map_add e := e.toAlgEquiv.map_add

instance instAlgEquivClass : AlgEquivClass (WeakBicomoduleAlgEquiv R W₁ W₂ A B) R A B where
  commutes e := e.toAlgEquiv.commutes

@[simp]
theorem coe_toAlgEquiv (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) : ⇑e.toAlgEquiv = e := rfl

@[simp]
theorem toAlgEquiv_apply (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) (a : A) :
    e.toAlgEquiv a = e a := rfl

@[ext]
theorem ext {e₁ e₂ : WeakBicomoduleAlgEquiv R W₁ W₂ A B} (h : ∀ a : A, e₁ a = e₂ a) :
    e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Forget invertibility to obtain a `WeakBicomoduleAlgHom`. -/
def toHom (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) : WeakBicomoduleAlgHom R W₁ W₂ A B where
  toAlgHom := e.toAlgEquiv.toAlgHom
  map_lcoact' := e.map_lcoact'
  map_coact' := e.map_coact'

@[simp]
theorem toHom_apply (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) (a : A) : e.toHom a = e a := by rfl

@[simp]
theorem toAlgHom_toHom (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) :
    e.toHom.toAlgHom = e.toAlgEquiv.toAlgHom := by rfl

@[simp]
theorem refl_apply (a : A) : refl R W₁ W₂ A a = a := by rfl

@[simp]
theorem toHom_refl : (refl R W₁ W₂ A).toHom = WeakBicomoduleAlgHom.id R W₁ W₂ A := by rfl

/-- Inverse of a weak bicomodule algebra equivalence. -/
def symm (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) : WeakBicomoduleAlgEquiv R W₁ W₂ B A where
  toAlgEquiv := e.toAlgEquiv.symm
  map_lcoact' := by
    have hlinL : e.toAlgEquiv.symm.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap = LinearMap.id := by
      ext a; exact e.toAlgEquiv.left_inv a
    have hlinR : e.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.symm.toLinearMap = LinearMap.id := by
      ext b; exact e.toAlgEquiv.right_inv b
    have hl :
        (e.toAlgEquiv.symm.toLinearMap.lTensor W₁) ∘ₗ (e.toAlgEquiv.toLinearMap.lTensor W₁) =
          LinearMap.id := by
      rw [← LinearMap.lTensor_comp, hlinL, LinearMap.lTensor_id]
    calc
      e.toAlgEquiv.symm.toLinearMap.lTensor W₁ ∘ₗ
          Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := B)
        = e.toAlgEquiv.symm.toLinearMap.lTensor W₁ ∘ₗ
            (Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := B) ∘ₗ
              e.toAlgEquiv.toLinearMap) ∘ₗ
            e.toAlgEquiv.symm.toLinearMap := by
            simp only [LinearMap.comp_assoc, hlinR, LinearMap.comp_id]
      _ = e.toAlgEquiv.symm.toLinearMap.lTensor W₁ ∘ₗ
            (e.toAlgEquiv.toLinearMap.lTensor W₁ ∘ₗ
              Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := A)) ∘ₗ
            e.toAlgEquiv.symm.toLinearMap := by rw [← e.map_lcoact']
      _ = Coalgebra.LeftComodule.lcoact (R := R) (C := W₁) (M := A) ∘ₗ
            e.toAlgEquiv.symm.toLinearMap := by
            simp only [← LinearMap.comp_assoc, hl, LinearMap.id_comp]
  map_coact' := by
    have hlinL : e.toAlgEquiv.symm.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap = LinearMap.id := by
      ext a; exact e.toAlgEquiv.left_inv a
    have hlinR : e.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.symm.toLinearMap = LinearMap.id := by
      ext b; exact e.toAlgEquiv.right_inv b
    have hr :
        (e.toAlgEquiv.symm.toLinearMap.rTensor W₂) ∘ₗ (e.toAlgEquiv.toLinearMap.rTensor W₂) =
          LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hlinL, LinearMap.rTensor_id]
    calc
      e.toAlgEquiv.symm.toLinearMap.rTensor W₂ ∘ₗ
          TauCeti.Comodule.coact (R := R) (C := W₂) (M := B)
        = e.toAlgEquiv.symm.toLinearMap.rTensor W₂ ∘ₗ
            (TauCeti.Comodule.coact (R := R) (C := W₂) (M := B) ∘ₗ
              e.toAlgEquiv.toLinearMap) ∘ₗ
            e.toAlgEquiv.symm.toLinearMap := by
            simp only [LinearMap.comp_assoc, hlinR, LinearMap.comp_id]
      _ = e.toAlgEquiv.symm.toLinearMap.rTensor W₂ ∘ₗ
            (e.toAlgEquiv.toLinearMap.rTensor W₂ ∘ₗ
              TauCeti.Comodule.coact (R := R) (C := W₂) (M := A)) ∘ₗ
            e.toAlgEquiv.symm.toLinearMap := by rw [← e.map_coact']
      _ = TauCeti.Comodule.coact (R := R) (C := W₂) (M := A) ∘ₗ
            e.toAlgEquiv.symm.toLinearMap := by
            simp only [← LinearMap.comp_assoc, hr, LinearMap.id_comp]

@[simp]
theorem toAlgEquiv_symm (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm := by rfl

@[simp]
theorem symm_apply_apply (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) (a : A) :
    e.symm (e a) = a := e.toAlgEquiv.left_inv a

@[simp]
theorem apply_symm_apply (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) (b : B) :
    e (e.symm b) = b := e.toAlgEquiv.right_inv b

@[simp]
theorem symm_symm (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) : e.symm.symm = e := by
  ext a; rfl

/-- Composition of weak bicomodule algebra equivalences. -/
def trans (e₁ : WeakBicomoduleAlgEquiv R W₁ W₂ A B)
    (e₂ : WeakBicomoduleAlgEquiv R W₁ W₂ B C) : WeakBicomoduleAlgEquiv R W₁ W₂ A C where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  map_lcoact' := (e₂.toHom.comp e₁.toHom).map_lcoact'
  map_coact' := (e₂.toHom.comp e₁.toHom).map_coact'

@[simp]
theorem trans_apply (e₁ : WeakBicomoduleAlgEquiv R W₁ W₂ A B)
    (e₂ : WeakBicomoduleAlgEquiv R W₁ W₂ B C) (a : A) : e₁.trans e₂ a = e₂ (e₁ a) := by rfl

@[simp]
theorem toHom_trans (e₁ : WeakBicomoduleAlgEquiv R W₁ W₂ A B)
    (e₂ : WeakBicomoduleAlgEquiv R W₁ W₂ B C) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

@[simp]
theorem refl_trans (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) :
    (refl R W₁ W₂ A).trans e = e := by ext a; rfl

@[simp]
theorem trans_refl (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) :
    e.trans (refl R W₁ W₂ B) = e := by ext a; rfl

@[simp]
theorem self_trans_symm (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) :
    e.trans e.symm = refl R W₁ W₂ A := by ext a; exact e.symm_apply_apply a

@[simp]
theorem symm_trans_self (e : WeakBicomoduleAlgEquiv R W₁ W₂ A B) :
    e.symm.trans e = refl R W₁ W₂ B := by ext b; exact e.apply_symm_apply b

/-- Construct a `WeakBicomoduleAlgEquiv` from mutually inverse `WeakBicomoduleAlgHom`s. -/
def ofHomInv (f : WeakBicomoduleAlgHom R W₁ W₂ A B) (g : WeakBicomoduleAlgHom R W₁ W₂ B A)
    (hfg : g.comp f = WeakBicomoduleAlgHom.id R W₁ W₂ A)
    (hgf : f.comp g = WeakBicomoduleAlgHom.id R W₁ W₂ B) :
    WeakBicomoduleAlgEquiv R W₁ W₂ A B where
  toAlgEquiv := AlgEquiv.ofAlgHom f.toAlgHom g.toAlgHom
    (by ext b; exact DFunLike.congr_fun hgf b)
    (by ext a; exact DFunLike.congr_fun hfg a)
  map_lcoact' := f.map_lcoact'
  map_coact' := f.map_coact'

@[simp]
theorem ofHomInv_apply (f : WeakBicomoduleAlgHom R W₁ W₂ A B)
    (g : WeakBicomoduleAlgHom R W₁ W₂ B A)
    (hfg : g.comp f = WeakBicomoduleAlgHom.id R W₁ W₂ A)
    (hgf : f.comp g = WeakBicomoduleAlgHom.id R W₁ W₂ B) (a : A) :
    ofHomInv f g hfg hgf a = f a := by rfl

@[simp]
theorem ofHomInv_symm_apply (f : WeakBicomoduleAlgHom R W₁ W₂ A B)
    (g : WeakBicomoduleAlgHom R W₁ W₂ B A)
    (hfg : g.comp f = WeakBicomoduleAlgHom.id R W₁ W₂ A)
    (hgf : f.comp g = WeakBicomoduleAlgHom.id R W₁ W₂ B) (b : B) :
    (ofHomInv f g hfg hgf).symm b = g b := by rfl

end API

end WeakBicomoduleAlgEquiv

/-! ### 4. Weak Multicomodule Algebras and Non-Hopf Witness on $R \times R$ -/

/-- A weak multicomodule algebra over indexed families $\{W_{\ell, i}\}_{i \in I}$ and
$\{W_{r, j}\}_{j \in J}$ of weak bialgebras: an $R$-algebra $A$ equipped with weak left
$W_{\ell, i}$-comodule algebra structures and weak right $W_{r, j}$-comodule algebra structures
such that distinct left coactions commute ($i \neq k$), distinct right coactions commute
($j \neq l$), and every left-right pair forms a weak bicomodule algebra. -/
structure WeakMulticomoduleAlgebra (R : Type u) (I : Type uI) (J : Type uJ)
    (Wₗ : I → Type v₁) (Wᵣ : J → Type v₂) (A : Type w) [CommSemiring R]
    [∀ i, Semiring (Wₗ i)] [∀ i, WeakBialgebra R (Wₗ i)]
    [∀ j, Semiring (Wᵣ j)] [∀ j, WeakBialgebra R (Wᵣ j)]
    [Semiring A] [Algebra R A] where
  /-- The weak left $W_{\ell, i}$-comodule algebra structure for each $i \in I$. -/
  leftComod (i : I) : WeakLeftComoduleAlgebra R (Wₗ i) A
  /-- The weak right $W_{r, j}$-comodule algebra structure for each $j \in J$. -/
  rightComod (j : J) : WeakRightComoduleAlgebra R (Wᵣ j) A
  /-- Distinct left coactions commute:
  $(\mathrm{id}_{W_{\ell, i}} \otimes \beta_k) \circ \beta_i
    = \mathrm{leftComm} \circ (\mathrm{id}_{W_{\ell, k}} \otimes \beta_i) \circ \beta_k$
  for $i \neq k$. -/
  left_comm {i k : I} (hik : i ≠ k) :
    (leftComod k).lcoact.lTensor (Wₗ i) ∘ₗ (leftComod i).lcoact =
      (TensorProduct.leftComm R (Wₗ k) (Wₗ i) A).toLinearMap ∘ₗ
        (leftComod i).lcoact.lTensor (Wₗ k) ∘ₗ (leftComod k).lcoact
  /-- Distinct right coactions commute:
  $(\rho_l \otimes \mathrm{id}_{W_{r, j}}) \circ \rho_j
    = \mathrm{rightComm} \circ (\rho_j \otimes \mathrm{id}_{W_{r, l}}) \circ \rho_l$
  for $j \neq l$. -/
  right_comm {j l : J} (hjl : j ≠ l) :
    (rightComod l).coact.rTensor (Wᵣ j) ∘ₗ (rightComod j).coact =
      (TensorProduct.rightComm R A (Wᵣ j) (Wᵣ l)).toLinearMap ∘ₗ
        (rightComod j).coact.rTensor (Wᵣ l) ∘ₗ (rightComod l).coact
  /-- Compatibility between every left coaction $i \in I$ and every right coaction $j \in J$. -/
  left_right_compat (i : I) (j : J) :
    let _ := leftComod i
    let _ := rightComod j
    WeakBicomoduleAlgebra R (Wₗ i) (Wᵣ j) A

namespace WeakMulticomoduleAlgebra

section API

variable {R : Type u} {I : Type uI} {J : Type uJ}
  {Wₗ : I → Type v₁} {Wᵣ : J → Type v₂} {A : Type w} [CommSemiring R]
  [∀ i, Semiring (Wₗ i)] [∀ i, WeakBialgebra R (Wₗ i)]
  [∀ j, Semiring (Wᵣ j)] [∀ j, WeakBialgebra R (Wᵣ j)]
  [Semiring A] [Algebra R A]

/-- Pointwise left-commutation law for distinct left indices $i \neq k$. -/
theorem left_comm_apply (M : WeakMulticomoduleAlgebra R I J Wₗ Wᵣ A) {i k : I}
    (hik : i ≠ k) (a : A) :
    (M.leftComod k).lcoact.lTensor (Wₗ i) ((M.leftComod i).lcoact a) =
      TensorProduct.leftComm R (Wₗ k) (Wₗ i) A
        ((M.leftComod i).lcoact.lTensor (Wₗ k) ((M.leftComod k).lcoact a)) :=
  LinearMap.congr_fun (M.left_comm hik) a

/-- Pointwise right-commutation law for distinct right indices $j \neq l$. -/
theorem right_comm_apply (M : WeakMulticomoduleAlgebra R I J Wₗ Wᵣ A) {j l : J}
    (hjl : j ≠ l) (a : A) :
    (M.rightComod l).coact.rTensor (Wᵣ j) ((M.rightComod j).coact a) =
      TensorProduct.rightComm R A (Wᵣ j) (Wᵣ l)
        ((M.rightComod j).coact.rTensor (Wᵣ l) ((M.rightComod l).coact a)) :=
  LinearMap.congr_fun (M.right_comm hjl) a

/-- Pull back a weak multicomodule algebra along injective reindexing maps on $I$ and $J$. -/
def reindex {I' : Type uI'} {J' : Type uJ'} (M : WeakMulticomoduleAlgebra R I J Wₗ Wᵣ A)
    (f : I' → I) (hf : Function.Injective f) (g : J' → J) (hg : Function.Injective g) :
    WeakMulticomoduleAlgebra R I' J' (fun i' => Wₗ (f i')) (fun j' => Wᵣ (g j')) A where
  leftComod i' := M.leftComod (f i')
  rightComod j' := M.rightComod (g j')
  left_comm hik := M.left_comm (hf.ne hik)
  right_comm hjl := M.right_comm (hg.ne hjl)
  left_right_compat i' j' := M.left_right_compat (f i') (g j')

@[simp]
theorem reindex_leftComod {I' : Type uI'} {J' : Type uJ'}
    (M : WeakMulticomoduleAlgebra R I J Wₗ Wᵣ A)
    (f : I' → I) (hf : Function.Injective f) (g : J' → J) (hg : Function.Injective g) (i' : I') :
    (M.reindex f hf g hg).leftComod i' = M.leftComod (f i') := by rfl

@[simp]
theorem reindex_rightComod {I' : Type uI'} {J' : Type uJ'}
    (M : WeakMulticomoduleAlgebra R I J Wₗ Wᵣ A)
    (f : I' → I) (hf : Function.Injective f) (g : J' → J) (hg : Function.Injective g) (j' : J') :
    (M.reindex f hf g hg).rightComod j' = M.rightComod (g j') := by rfl

end API

section Singleton

variable (R : Type u) (W₁ : Type v₁) (W₂ : Type v₂) (A : Type w) [CommSemiring R]
  [Semiring W₁] [WeakBialgebra R W₁] [Semiring W₂] [WeakBialgebra R W₂]
  [Semiring A] [Algebra R A] [hL : WeakLeftComoduleAlgebra R W₁ A]
  [hR : WeakRightComoduleAlgebra R W₂ A] [WeakBicomoduleAlgebra R W₁ W₂ A]

/-- Every $(W_1, W_2)$-weak bicomodule algebra is canonically a weak multicomodule algebra
indexed by singletons `PUnit` and `PUnit` (where the distinct-index conditions $i \neq k$ and
$j \neq l$ are vacuously satisfied even when $W_1, W_2$ are non-cocommutative). -/
def ofBicomoduleAlgebra :
    WeakMulticomoduleAlgebra R PUnit.{uI + 1} PUnit.{uJ + 1} (fun _ => W₁) (fun _ => W₂) A where
  leftComod _ := hL
  rightComod _ := hR
  left_comm {i k} hik := absurd (Subsingleton.elim i k) hik
  right_comm {j l} hjl := absurd (Subsingleton.elim j l) hjl
  left_right_compat _ _ := inferInstance

@[simp]
theorem ofBicomoduleAlgebra_leftComod (i : PUnit.{uI + 1}) :
    (ofBicomoduleAlgebra R W₁ W₂ A).leftComod i = hL := by rfl

@[simp]
theorem ofBicomoduleAlgebra_rightComod (j : PUnit.{uJ + 1}) :
    (ofBicomoduleAlgebra R W₁ W₂ A).rightComod j = hR := by rfl

end Singleton

section ProdWitness

variable (R : Type u) [CommSemiring R]

/-- Concrete singleton weak multicomodule algebra witness on $R \times R$ over the strictly
non-Hopf weak Hopf algebra `WeakHopfAlgebra.prodSelf R`. -/
@[expose]
def prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    WeakMulticomoduleAlgebra R PUnit.{uI + 1} PUnit.{uJ + 1}
      (fun _ => R × R) (fun _ => R × R) (R × R) := by
  let _ := WeakHopfAlgebra.prodSelf R
  exact ofBicomoduleAlgebra R (R × R) (R × R) (R × R)

/-- Definitional formula for `WeakMulticomoduleAlgebra.prodSelf`. -/
theorem prodSelf_def :
    let _ := WeakHopfAlgebra.prodSelf R
    prodSelf.{u, uI, uJ} R = ofBicomoduleAlgebra R (R × R) (R × R) (R × R) :=
  rfl

/-- Each left comodule component of `WeakMulticomoduleAlgebra.prodSelf` is the regular
self-coaction on `R × R`. -/
@[simp]
theorem prodSelf_leftComod (i : PUnit.{uI + 1}) :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf.{u, uI, uJ} R).leftComod i = WeakLeftComoduleAlgebra.instSelf R (R × R) := by
  rfl

/-- Each right comodule component of `WeakMulticomoduleAlgebra.prodSelf` is the regular
self-coaction on `R × R`. -/
@[simp]
theorem prodSelf_rightComod (j : PUnit.{uJ + 1}) :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelf.{u, uI, uJ} R).rightComod j = WeakRightComoduleAlgebra.instSelf R (R × R) := by
  rfl

/-- Concrete two-index (`Bool` × `Bool`) weak multicomodule algebra witness on $R \times R$
non-vacuously satisfying both `left_comm` ($i \neq k$) and `right_comm` ($j \neq l$). -/
@[expose]
def prodSelfTwo :
    let _ := WeakHopfAlgebra.prodSelf R
    WeakMulticomoduleAlgebra R Bool Bool (fun _ => R × R) (fun _ => R × R) (R × R) := by
  let _ := WeakHopfAlgebra.prodSelf R
  refine
    { leftComod := fun _ => inferInstance
      rightComod := fun _ => inferInstance
      left_comm := fun _ => ?_
      right_comm := fun _ => ?_
      left_right_compat := fun _ _ => inferInstance }
  · apply LinearMap.ext; rintro ⟨a, b⟩
    change (comul (R := R)).lTensor (R × R) (comul (R := R) (a, b)) =
      TensorProduct.leftComm R (R × R) (R × R) (R × R)
        ((comul (R := R)).lTensor (R × R) (comul (R := R) (a, b)))
    simp [Coalgebra.comul]
  · apply LinearMap.ext; rintro ⟨a, b⟩
    change (comul (R := R)).rTensor (R × R) (comul (R := R) (a, b)) =
      TensorProduct.rightComm R (R × R) (R × R) (R × R)
        ((comul (R := R)).rTensor (R × R) (comul (R := R) (a, b)))
    have ha : (a, (0 : R)) = a • ((1 : R), (0 : R)) := by ext <;> simp
    have hb : ((0 : R), b) = b • ((0 : R), (1 : R)) := by ext <;> simp
    simp only [comul, LinearMap.coprod_apply, LinearMap.coe_comp, Function.comp_apply, mk_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr, map_add, LinearMap.rTensor_tmul,
      map_zero, add_zero, zero_add, rightComm_tmul]
    rw [ha, hb]
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul]

/-- Each left comodule component of `WeakMulticomoduleAlgebra.prodSelfTwo` is the regular
self-coaction on `R × R`. -/
theorem prodSelfTwo_leftComod (i : Bool) :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelfTwo R).leftComod i = WeakLeftComoduleAlgebra.instSelf R (R × R) :=
  rfl

/-- Each right comodule component of `WeakMulticomoduleAlgebra.prodSelfTwo` is the regular
self-coaction on `R × R`. -/
theorem prodSelfTwo_rightComod (j : Bool) :
    let _ := WeakHopfAlgebra.prodSelf R
    (prodSelfTwo R).rightComod j = WeakRightComoduleAlgebra.instSelf R (R × R) :=
  rfl

/-- Definitional unfolding of `WeakMulticomoduleAlgebra.prodSelfTwo`: every left and right
comodule component is the regular self-coaction on `R × R`. -/
theorem prodSelfTwo_def :
    let _ := WeakHopfAlgebra.prodSelf R
    (∀ i : Bool, (prodSelfTwo R).leftComod i = WeakLeftComoduleAlgebra.instSelf R (R × R)) ∧
      (∀ j : Bool, (prodSelfTwo R).rightComod j = WeakRightComoduleAlgebra.instSelf R (R × R)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Over any nontrivial $R$, the left coaction on the $R \times R$ witness is strictly weak:
$\beta(1) \neq 1 \otimes 1$. -/
theorem lcoact_one_prodSelf_ne_one [Nontrivial R] :
    let _ := WeakHopfAlgebra.prodSelf R
    Coalgebra.LeftComodule.lcoact (R := R) (C := R × R) (1 : R × R) ≠
      (1 : (R × R) ⊗[R] (R × R)) := by
  dsimp only
  rw [Coalgebra.LeftComodule.lcoact_self]
  exact comul_one_prodSelf_ne_one R

/-- Over any nontrivial $R$, the right coaction on the $R \times R$ witness is strictly weak:
$\rho(1) \neq 1 \otimes 1$. -/
theorem coact_one_prodSelf_ne_one [Nontrivial R] :
    let _ := WeakHopfAlgebra.prodSelf R
    TauCeti.Comodule.coact (R := R) (C := R × R) (1 : R × R) ≠
      (1 : (R × R) ⊗[R] (R × R)) := by
  dsimp only
  rw [TauCeti.Comodule.instSelf_coact]
  exact comul_one_prodSelf_ne_one R

end ProdWitness

end WeakMulticomoduleAlgebra

end HopfAlgebra
