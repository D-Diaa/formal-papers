module

public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Weak Bialgebras and Weak Hopf Algebras

Over a commutative semiring $R$, this module develops the foundational theory of
Böhm–Nill–Szlachányi weak bialgebras and weak Hopf algebras:

1. **Weak bialgebras**: `HopfAlgebra.WeakBialgebra`, relaxing unitality of the comultiplication and
   multiplicativity of the counit to weak three-fold compatibility laws via
   `HopfAlgebra.counitMulPair` and `HopfAlgebra.counitMulPairSwap`.
2. **Target and source counital morphisms and subalgebras**: `HopfAlgebra.counitalLeft`
   ($\varepsilon_L$), `HopfAlgebra.counitalRight` ($\varepsilon_R$), and their bar variants
   `HopfAlgebra.counitalLeftBar` ($\bar{\varepsilon}_L$) and `HopfAlgebra.counitalRightBar`
   ($\bar{\varepsilon}_R$), proving idempotence, coalgebraic characterizations of the target and
   source submodules, subalgebra structures `HopfAlgebra.targetSubalgebra` ($W_L$) and
   `HopfAlgebra.sourceSubalgebra` ($W_R$), and pointwise commutativity of $W_L$ with $W_R$.
3. **Weak Hopf algebras**: `HopfAlgebra.WeakHopfAlgebra` with antipode $S$ satisfying the three
   weak antipode axioms, proving $S(1) = 1$ and reduced counital convolution identities.
4. **Canonical Hopf bridge and Haar integrals**: `HopfAlgebra.WeakBialgebra.ofBialgebra`,
   `HopfAlgebra.WeakHopfAlgebra.ofHopfAlgebra`, and `HopfAlgebra.IsHaarIntegral` (with uniqueness
   and idempotence of normalized two-sided integrals).
5. **Non-Hopf witness**: `HopfAlgebra.WeakHopfAlgebra.prodSelf` on $R \times R$, proving
   $\Delta(1) \neq 1 \otimes 1$ over any nontrivial $R$ together with the Haar integral $(1, 1)$.

## Main declarations

- `HopfAlgebra.counitMulPair`, `HopfAlgebra.counitMulPairSwap`, `HopfAlgebra.WeakBialgebra`.
- `HopfAlgebra.counitalLeft`, `HopfAlgebra.counitalRight`, `HopfAlgebra.counitalLeftBar`,
  `HopfAlgebra.counitalRightBar`, `HopfAlgebra.targetSubmodule`, `HopfAlgebra.sourceSubmodule`,
  `HopfAlgebra.targetSubalgebra`, `HopfAlgebra.sourceSubalgebra`,
  `HopfAlgebra.commute_of_mem_target_source`.
- `HopfAlgebra.WeakHopfAlgebra`, `HopfAlgebra.WeakHopfAlgebra.antipode_one`.
- `HopfAlgebra.WeakBialgebra.ofBialgebra`, `HopfAlgebra.WeakHopfAlgebra.ofHopfAlgebra`,
  `HopfAlgebra.IsHaarIntegral`, `HopfAlgebra.IsHaarIntegral.unique`,
  `HopfAlgebra.IsHaarIntegral.mul_self`.
- `HopfAlgebra.WeakHopfAlgebra.prodSelf`, `HopfAlgebra.comul_one_prodSelf_ne_one`,
  `HopfAlgebra.isHaarIntegral_one_prodSelf`.
-/

public section

universe u v

open Coalgebra TensorProduct

namespace HopfAlgebra

/-! ### 1. Weak Bialgebras -/

section WeakBialgebraDef

variable (R : Type u) {W : Type v} [CommSemiring R] [Semiring W] [Algebra R W] [Coalgebra R W]

/-- The $R$-linear map $W \otimes_R W \to R$ sending
$a \otimes b \mapsto \varepsilon(xa)\varepsilon(bz)$, used to state the left weak multiplicativity
of the counit. -/
def counitMulPair (x z : W) : W ⊗[R] W →ₗ[R] R :=
  (LinearMap.mul' R R).comp
    (TensorProduct.map (counit (R := R) ∘ₗ LinearMap.mulLeft R x)
      (counit (R := R) ∘ₗ LinearMap.mulRight R z))

theorem counitMulPair_def (x z : W) :
    counitMulPair R x z = (LinearMap.mul' R R).comp
      (TensorProduct.map (counit (R := R) ∘ₗ LinearMap.mulLeft R x)
        (counit (R := R) ∘ₗ LinearMap.mulRight R z)) := by rfl

@[simp]
theorem counitMulPair_tmul (x z a b : W) :
    counitMulPair R x z (a ⊗ₜ[R] b) = counit (R := R) (x * a) * counit (R := R) (b * z) := by rfl

/-- The $R$-linear map $W \otimes_R W \to R$ sending
$a \otimes b \mapsto \varepsilon(xb)\varepsilon(az)$, used to state the right weak multiplicativity
of the counit. -/
def counitMulPairSwap (x z : W) : W ⊗[R] W →ₗ[R] R :=
  (counitMulPair R x z).comp (TensorProduct.comm R W W).toLinearMap

theorem counitMulPairSwap_def (x z : W) :
    counitMulPairSwap R x z =
      (counitMulPair R x z).comp (TensorProduct.comm R W W).toLinearMap := by rfl

@[simp]
theorem counitMulPairSwap_tmul (x z a b : W) :
    counitMulPairSwap R x z (a ⊗ₜ[R] b) =
      counit (R := R) (x * b) * counit (R := R) (a * z) := by rfl

end WeakBialgebraDef

/-- A weak bialgebra over a commutative semiring $R$ (in the sense of Böhm–Nill–Szlachányi):
an $R$-algebra and $R$-coalgebra whose comultiplication is multiplicative, while unitality of
the comultiplication and multiplicativity of the counit satisfy weak three-fold laws. -/
class WeakBialgebra (R : Type u) (W : Type v) [CommSemiring R] [Semiring W] extends
    Algebra R W, Coalgebra R W where
  /-- Comultiplication preserves multiplication: $\Delta(xy) = \Delta(x)\Delta(y)$. -/
  comul_mul (x y : W) : comul (x * y) = comul x * comul y
  /-- Left weak comultiplicativity of the unit:
  $(\Delta \otimes \mathrm{id})(\Delta(1)) = (\Delta(1) \otimes 1)(1 \otimes \Delta(1))$. -/
  comul_one_left :
    TensorProduct.assoc R W W W (comul.rTensor W (comul (1 : W))) =
      TensorProduct.assoc R W W W (comul (1 : W) ⊗ₜ[R] (1 : W)) *
        ((1 : W) ⊗ₜ[R] comul (1 : W))
  /-- Right weak comultiplicativity of the unit:
  $(\Delta \otimes \mathrm{id})(\Delta(1)) = (1 \otimes \Delta(1))(\Delta(1) \otimes 1)$. -/
  comul_one_right :
    TensorProduct.assoc R W W W (comul.rTensor W (comul (1 : W))) =
      ((1 : W) ⊗ₜ[R] comul (1 : W)) *
        TensorProduct.assoc R W W W (comul (1 : W) ⊗ₜ[R] (1 : W))
  /-- Left weak multiplicativity of the counit:
  $\varepsilon(xyz) = \varepsilon(xy_{(1)})\varepsilon(y_{(2)}z)$. -/
  counit_mul_left (x y z : W) : counit (x * y * z) = counitMulPair R x z (comul y)
  /-- Right weak multiplicativity of the counit:
  $\varepsilon(xyz) = \varepsilon(xy_{(2)})\varepsilon(y_{(1)}z)$. -/
  counit_mul_right (x y z : W) : counit (x * y * z) = counitMulPairSwap R x z (comul y)

namespace WeakBialgebra

variable {R : Type u} {W : Type v} [CommSemiring R] [Semiring W] [WeakBialgebra R W]

attribute [simp] comul_mul

/-- In any weak bialgebra, $\Delta(1)$ is an idempotent in $W \otimes_R W$. -/
@[simp]
theorem comul_one_mul_self :
    comul (R := R) (1 : W) * comul (R := R) (1 : W) = comul (R := R) (1 : W) := by
  rw [← comul_mul, one_mul]

/-- Sweedler sum form of left weak multiplicativity of the counit. -/
theorem counit_mul_left_sum {ι : Type*} (x y z : W) (repr : Coalgebra.Repr R y ι) :
    counit (R := R) (x * y * z) =
      ∑ i ∈ repr.index,
        counit (R := R) (x * repr.left i) * counit (R := R) (repr.right i * z) := by
  rw [counit_mul_left, ← repr.eq, map_sum]; simp

/-- Sweedler sum form of right weak multiplicativity of the counit. -/
theorem counit_mul_right_sum {ι : Type*} (x y z : W) (repr : Coalgebra.Repr R y ι) :
    counit (R := R) (x * y * z) =
      ∑ i ∈ repr.index,
        counit (R := R) (x * repr.right i) * counit (R := R) (repr.left i * z) := by
  rw [counit_mul_right, ← repr.eq, map_sum]; simp

end WeakBialgebra

/-! ### 2. Target and Source Counital Morphisms and Subalgebras -/

section CounitalMorphisms

variable (R : Type u) (W : Type v) [CommSemiring R] [Semiring W] [Algebra R W] [Coalgebra R W]

/-- The target (left) counital morphism $\varepsilon_L(x) = \varepsilon(1_{(1)} x)\, 1_{(2)}$. -/
def counitalLeft : W →ₗ[R] W where
  toFun x :=
    TensorProduct.lid R W
      (((counit (R := R) ∘ₗ LinearMap.mulRight R x).rTensor W) (comul (R := R) (1 : W)))
  map_add' x y := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
      TensorProduct.lid_tmul, mul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [RingHom.id_apply, map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulRight_apply, TensorProduct.lid_tmul, mul_smul_comm, map_smul, smul_eq_mul,
      mul_smul, Finset.smul_sum]

/-- The source (right) counital morphism $\varepsilon_R(x) = \varepsilon(x\, 1_{(2)})\, 1_{(1)}$. -/
def counitalRight : W →ₗ[R] W where
  toFun x :=
    TensorProduct.rid R W
      (((counit (R := R) ∘ₗ LinearMap.mulLeft R x).lTensor W) (comul (R := R) (1 : W)))
  map_add' x y := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      TensorProduct.rid_tmul, add_mul, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [RingHom.id_apply, map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, TensorProduct.rid_tmul, smul_mul_assoc, map_smul, smul_eq_mul,
      mul_smul, Finset.smul_sum]

/-- The bar target counital morphism
$\bar{\varepsilon}_L(x) = \varepsilon(1_{(2)} x)\, 1_{(1)}$. -/
def counitalLeftBar : W →ₗ[R] W where
  toFun x :=
    TensorProduct.rid R W
      (((counit (R := R) ∘ₗ LinearMap.mulRight R x).lTensor W) (comul (R := R) (1 : W)))
  map_add' x y := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
      TensorProduct.rid_tmul, mul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [RingHom.id_apply, map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulRight_apply, TensorProduct.rid_tmul, mul_smul_comm, map_smul, smul_eq_mul,
      mul_smul, Finset.smul_sum]

/-- The bar source counital morphism
$\bar{\varepsilon}_R(x) = \varepsilon(x\, 1_{(1)})\, 1_{(2)}$. -/
def counitalRightBar : W →ₗ[R] W where
  toFun x :=
    TensorProduct.lid R W
      (((counit (R := R) ∘ₗ LinearMap.mulLeft R x).rTensor W) (comul (R := R) (1 : W)))
  map_add' x y := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      TensorProduct.lid_tmul, add_mul, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    rw [← (ℛ R (1 : W)).eq]
    simp only [RingHom.id_apply, map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, TensorProduct.lid_tmul, smul_mul_assoc, map_smul, smul_eq_mul,
      mul_smul, Finset.smul_sum]

theorem counitalLeft_apply (x : W) :
    counitalLeft R W x = TensorProduct.lid R W
      (((counit (R := R) ∘ₗ LinearMap.mulRight R x).rTensor W) (comul (R := R) (1 : W))) := by rfl

theorem counitalRight_apply (x : W) :
    counitalRight R W x = TensorProduct.rid R W
      (((counit (R := R) ∘ₗ LinearMap.mulLeft R x).lTensor W) (comul (R := R) (1 : W))) := by rfl

theorem counitalLeftBar_apply (x : W) :
    counitalLeftBar R W x = TensorProduct.rid R W
      (((counit (R := R) ∘ₗ LinearMap.mulRight R x).lTensor W) (comul (R := R) (1 : W))) := by rfl

theorem counitalRightBar_apply (x : W) :
    counitalRightBar R W x = TensorProduct.lid R W
      (((counit (R := R) ∘ₗ LinearMap.mulLeft R x).rTensor W) (comul (R := R) (1 : W))) := by rfl

theorem counitalLeft_eq_sum {ι : Type*} (repr : Coalgebra.Repr R (1 : W) ι) (x : W) :
    counitalLeft R W x =
      ∑ i ∈ repr.index, counit (R := R) (repr.left i * x) • repr.right i := by
  rw [counitalLeft_apply, ← repr.eq]; simp

theorem counitalRight_eq_sum {ι : Type*} (repr : Coalgebra.Repr R (1 : W) ι) (x : W) :
    counitalRight R W x =
      ∑ i ∈ repr.index, counit (R := R) (x * repr.right i) • repr.left i := by
  rw [counitalRight_apply, ← repr.eq]; simp

theorem counitalLeftBar_eq_sum {ι : Type*} (repr : Coalgebra.Repr R (1 : W) ι) (x : W) :
    counitalLeftBar R W x =
      ∑ i ∈ repr.index, counit (R := R) (repr.right i * x) • repr.left i := by
  rw [counitalLeftBar_apply, ← repr.eq]; simp

theorem counitalRightBar_eq_sum {ι : Type*} (repr : Coalgebra.Repr R (1 : W) ι) (x : W) :
    counitalRightBar R W x =
      ∑ i ∈ repr.index, counit (R := R) (x * repr.left i) • repr.right i := by
  rw [counitalRightBar_apply, ← repr.eq]; simp

@[simp]
theorem counitalLeft_one : counitalLeft R W (1 : W) = 1 := by
  rw [counitalLeft_eq_sum R W (ℛ R (1 : W))]
  simpa only [mul_one] using Coalgebra.sum_counit_smul (R := R) (ℛ R (1 : W))

@[simp]
theorem counitalRight_one : counitalRight R W (1 : W) = 1 := by
  rw [counitalRight_apply]
  have hmul : counit (R := R) ∘ₗ LinearMap.mulLeft R (1 : W) = counit (R := R) := by ext y; simp
  rw [hmul, Coalgebra.lTensor_counit_comul]; simp

@[simp]
theorem counitalLeftBar_one : counitalLeftBar R W (1 : W) = 1 := by
  rw [counitalLeftBar_apply]
  have hmul : counit (R := R) ∘ₗ LinearMap.mulRight R (1 : W) = counit (R := R) := by ext y; simp
  rw [hmul, Coalgebra.lTensor_counit_comul]; simp

@[simp]
theorem counitalRightBar_one : counitalRightBar R W (1 : W) = 1 := by
  rw [counitalRightBar_eq_sum R W (ℛ R (1 : W))]
  simpa only [one_mul] using Coalgebra.sum_counit_smul (R := R) (ℛ R (1 : W))

/-- The target submodule $W_L = \mathrm{im}(\varepsilon_L)$. -/
def targetSubmodule : Submodule R W := LinearMap.range (counitalLeft R W)

/-- The source submodule $W_R = \mathrm{im}(\varepsilon_R)$. -/
def sourceSubmodule : Submodule R W := LinearMap.range (counitalRight R W)

theorem targetSubmodule_def : targetSubmodule R W = LinearMap.range (counitalLeft R W) := by rfl

theorem sourceSubmodule_def : sourceSubmodule R W = LinearMap.range (counitalRight R W) := by rfl

end CounitalMorphisms

section WeakBialgebraProperties

variable {R : Type u} {W : Type v} [CommSemiring R] [Semiring W] [WeakBialgebra R W]

@[simp]
theorem counit_mul_counitalLeft (x y : W) :
    counit (R := R) (x * counitalLeft R W y) = counit (R := R) (x * y) := by
  have h := WeakBialgebra.counit_mul_right_sum (R := R) x 1 y (ℛ R (1 : W))
  rw [mul_one] at h
  rw [counitalLeft_eq_sum R W (ℛ R (1 : W)), Finset.mul_sum, map_sum, h]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

@[simp]
theorem counit_counitalRight_mul (x y : W) :
    counit (R := R) (counitalRight R W x * y) = counit (R := R) (x * y) := by
  have h := WeakBialgebra.counit_mul_right_sum (R := R) x 1 y (ℛ R (1 : W))
  rw [mul_one] at h
  rw [counitalRight_eq_sum R W (ℛ R (1 : W)), Finset.sum_mul, map_sum, h]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]

@[simp]
theorem counit_mul_counitalLeftBar (x y : W) :
    counit (R := R) (x * counitalLeftBar R W y) = counit (R := R) (x * y) := by
  have h := WeakBialgebra.counit_mul_left_sum (R := R) x 1 y (ℛ R (1 : W))
  rw [mul_one] at h
  rw [counitalLeftBar_eq_sum R W (ℛ R (1 : W)), Finset.mul_sum, map_sum, h]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

@[simp]
theorem counit_counitalRightBar_mul (x y : W) :
    counit (R := R) (counitalRightBar R W x * y) = counit (R := R) (x * y) := by
  have h := WeakBialgebra.counit_mul_left_sum (R := R) x 1 y (ℛ R (1 : W))
  rw [mul_one] at h
  rw [counitalRightBar_eq_sum R W (ℛ R (1 : W)), Finset.sum_mul, map_sum, h]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]

@[simp]
theorem counitalLeft_idemp (x : W) :
    counitalLeft R W (counitalLeft R W x) = counitalLeft R W x := by
  conv_lhs => rw [counitalLeft_eq_sum R W (ℛ R (1 : W))]
  conv_rhs => rw [counitalLeft_eq_sum R W (ℛ R (1 : W))]
  exact Finset.sum_congr rfl fun i _ => by rw [counit_mul_counitalLeft]

@[simp]
theorem counitalRight_idemp (x : W) :
    counitalRight R W (counitalRight R W x) = counitalRight R W x := by
  conv_lhs => rw [counitalRight_eq_sum R W (ℛ R (1 : W))]
  conv_rhs => rw [counitalRight_eq_sum R W (ℛ R (1 : W))]
  exact Finset.sum_congr rfl fun i _ => by rw [counit_counitalRight_mul]

@[simp]
theorem counitalLeftBar_idemp (x : W) :
    counitalLeftBar R W (counitalLeftBar R W x) = counitalLeftBar R W x := by
  conv_lhs => rw [counitalLeftBar_eq_sum R W (ℛ R (1 : W))]
  conv_rhs => rw [counitalLeftBar_eq_sum R W (ℛ R (1 : W))]
  exact Finset.sum_congr rfl fun i _ => by rw [counit_mul_counitalLeftBar]

@[simp]
theorem counitalRightBar_idemp (x : W) :
    counitalRightBar R W (counitalRightBar R W x) = counitalRightBar R W x := by
  conv_lhs => rw [counitalRightBar_eq_sum R W (ℛ R (1 : W))]
  conv_rhs => rw [counitalRightBar_eq_sum R W (ℛ R (1 : W))]
  exact Finset.sum_congr rfl fun i _ => by rw [counit_counitalRightBar_mul]

@[simp]
theorem counitalLeft_mul_counitalLeft (x y : W) :
    counitalLeft R W (x * counitalLeft R W y) = counitalLeft R W (x * y) := by
  conv_lhs => rw [counitalLeft_eq_sum R W (ℛ R (1 : W))]
  conv_rhs => rw [counitalLeft_eq_sum R W (ℛ R (1 : W))]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, counit_mul_counitalLeft, mul_assoc]

@[simp]
theorem counitalRight_counitalRight_mul (x y : W) :
    counitalRight R W (counitalRight R W x * y) = counitalRight R W (x * y) := by
  conv_lhs => rw [counitalRight_eq_sum R W (ℛ R (1 : W))]
  conv_rhs => rw [counitalRight_eq_sum R W (ℛ R (1 : W))]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, counit_counitalRight_mul, ← mul_assoc]

@[simp]
theorem mem_targetSubmodule_iff {x : W} :
    x ∈ targetSubmodule R W ↔ counitalLeft R W x = x := by
  rw [targetSubmodule_def]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ counitalLeft_idemp y, fun hx => ⟨x, hx⟩⟩

@[simp]
theorem mem_sourceSubmodule_iff {x : W} :
    x ∈ sourceSubmodule R W ↔ counitalRight R W x = x := by
  rw [sourceSubmodule_def]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ counitalRight_idemp y, fun hx => ⟨x, hx⟩⟩

variable (R) in
private def leftContract (x : W) : W ⊗[R] (W ⊗[R] W) →ₗ[R] W ⊗[R] W :=
  (TensorProduct.lid R (W ⊗[R] W)).toLinearMap ∘ₗ
    (counit (R := R) ∘ₗ LinearMap.mulRight R x).rTensor (W ⊗[R] W)

private theorem leftContract_tmul (x a : W) (t : W ⊗[R] W) :
    leftContract R x (a ⊗ₜ[R] t) = counit (R := R) (a * x) • t := by rfl

private theorem leftContract_comul_one (x : W) :
    leftContract R x ((comul (R := R)).lTensor W (comul (R := R) (1 : W))) =
      comul (R := R) (counitalLeft R W x) := by
  rw [counitalLeft_eq_sum R W (ℛ R (1 : W)), ← (ℛ R (1 : W)).eq, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [leftContract_tmul]

variable (R) in
private def rightContract (x : W) : W ⊗[R] (W ⊗[R] W) →ₗ[R] W ⊗[R] W :=
  (TensorProduct.rid R (W ⊗[R] W)).toLinearMap ∘ₗ
    (counit (R := R) ∘ₗ LinearMap.mulLeft R x).lTensor (W ⊗[R] W) ∘ₗ
      (TensorProduct.assoc R W W W).symm.toLinearMap

private theorem rightContract_tmul (x a b c : W) :
    rightContract R x (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = counit (R := R) (x * c) • (a ⊗ₜ[R] b) := by rfl

private theorem rightContract_comul_one (x : W) :
    rightContract R x
      (TensorProduct.assoc R W W W ((comul (R := R)).rTensor W (comul (R := R) (1 : W)))) =
      comul (R := R) (counitalRight R W x) := by
  simp only [rightContract, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [counitalRight_eq_sum R W (ℛ R (1 : W)), ← (ℛ R (1 : W)).eq,
    map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Comultiplication of a target element:
$\Delta(\varepsilon_L(x)) = (\varepsilon_L(x) \otimes 1)\Delta(1)$. -/
theorem comul_counitalLeft_eq_mul_comul_one (x : W) :
    comul (R := R) (counitalLeft R W x) =
      (counitalLeft R W x ⊗ₜ[R] (1 : W)) * comul (R := R) (1 : W) := by
  have h1 := congr_arg (leftContract R x) (WeakBialgebra.comul_one_left (R := R) (W := W))
  rw [Coalgebra.coassoc_apply, leftContract_comul_one] at h1
  rw [h1, counitalLeft_eq_sum R W (ℛ R (1 : W)), ← (ℛ R (1 : W)).eq]
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, TensorProduct.tmul_sum,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    leftContract_tmul, TensorProduct.smul_tmul', smul_mul_assoc]

/-- Comultiplication of a target element:
$\Delta(\varepsilon_L(x)) = \Delta(1)(\varepsilon_L(x) \otimes 1)$. -/
theorem comul_counitalLeft_eq_comul_one_mul (x : W) :
    comul (R := R) (counitalLeft R W x) =
      comul (R := R) (1 : W) * (counitalLeft R W x ⊗ₜ[R] (1 : W)) := by
  have h1 := congr_arg (leftContract R x) (WeakBialgebra.comul_one_right (R := R) (W := W))
  rw [Coalgebra.coassoc_apply, leftContract_comul_one] at h1
  rw [h1, counitalLeft_eq_sum R W (ℛ R (1 : W)), ← (ℛ R (1 : W)).eq]
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, TensorProduct.tmul_sum,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    leftContract_tmul, TensorProduct.smul_tmul', mul_smul_comm]

/-- Comultiplication of a source element:
$\Delta(\varepsilon_R(x)) = \Delta(1)(1 \otimes \varepsilon_R(x))$. -/
theorem comul_counitalRight_eq_comul_one_mul (x : W) :
    comul (R := R) (counitalRight R W x) =
      comul (R := R) (1 : W) * ((1 : W) ⊗ₜ[R] counitalRight R W x) := by
  have h1 := congr_arg (rightContract R x) (WeakBialgebra.comul_one_left (R := R) (W := W))
  rw [rightContract_comul_one] at h1
  rw [h1, counitalRight_eq_sum R W (ℛ R (1 : W)), ← (ℛ R (1 : W)).eq]
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, TensorProduct.tmul_sum,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    rightContract_tmul, mul_smul_comm, TensorProduct.tmul_smul, Finset.smul_sum]

/-- Comultiplication of a source element:
$\Delta(\varepsilon_R(x)) = (1 \otimes \varepsilon_R(x))\Delta(1)$. -/
theorem comul_counitalRight_eq_mul_comul_one (x : W) :
    comul (R := R) (counitalRight R W x) =
      ((1 : W) ⊗ₜ[R] counitalRight R W x) * comul (R := R) (1 : W) := by
  have h1 := congr_arg (rightContract R x) (WeakBialgebra.comul_one_right (R := R) (W := W))
  rw [rightContract_comul_one] at h1
  rw [h1, counitalRight_eq_sum R W (ℛ R (1 : W)), ← (ℛ R (1 : W)).eq]
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, TensorProduct.tmul_sum,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    rightContract_tmul, smul_mul_assoc, TensorProduct.tmul_smul]

/-- Characterization of the target submodule via comultiplication. -/
theorem mem_targetSubmodule_iff_comul {x : W} :
    x ∈ targetSubmodule R W ↔
      comul (R := R) x = comul (R := R) (1 : W) * (x ⊗ₜ[R] (1 : W)) := by
  rw [mem_targetSubmodule_iff]
  refine ⟨fun hx => ?_, fun h => ?_⟩
  · conv_lhs => rw [← hx]
    rw [comul_counitalLeft_eq_comul_one_mul, hx]
  · have hlid := congr_arg (fun t => TensorProduct.lid R W ((counit (R := R)).rTensor W t)) h
    simp only [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at hlid
    rw [counitalLeft_eq_sum R W (ℛ R (1 : W))]
    rw [← (ℛ R (1 : W)).eq] at hlid
    simpa [Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul] using hlid.symm

/-- Characterization of the source submodule via comultiplication. -/
theorem mem_sourceSubmodule_iff_comul {x : W} :
    x ∈ sourceSubmodule R W ↔
      comul (R := R) x = ((1 : W) ⊗ₜ[R] x) * comul (R := R) (1 : W) := by
  rw [mem_sourceSubmodule_iff]
  refine ⟨fun hx => ?_, fun h => ?_⟩
  · conv_lhs => rw [← hx]
    rw [comul_counitalRight_eq_mul_comul_one, hx]
  · have hrid := congr_arg (fun t => TensorProduct.rid R W ((counit (R := R)).lTensor W t)) h
    simp only [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at hrid
    rw [counitalRight_eq_sum R W (ℛ R (1 : W))]
    rw [← (ℛ R (1 : W)).eq] at hrid
    simpa [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul] using hrid.symm

variable (R W) in
/-- The target subalgebra $W_L = \mathrm{im}(\varepsilon_L)$ of a weak bialgebra. -/
def targetSubalgebra : Subalgebra R W where
  carrier := (targetSubmodule R W : Set W)
  add_mem' := (targetSubmodule R W).add_mem'
  one_mem' := by change (1 : W) ∈ targetSubmodule R W; simp
  mul_mem' {x y} hx hy := by
    change x ∈ targetSubmodule R W at hx
    change y ∈ targetSubmodule R W at hy
    change x * y ∈ targetSubmodule R W
    have hx' : counitalLeft R W x = x := mem_targetSubmodule_iff.mp hx
    rw [mem_targetSubmodule_iff_comul, WeakBialgebra.comul_mul,
      mem_targetSubmodule_iff_comul.mp hx, mem_targetSubmodule_iff_comul.mp hy]
    have hcomm : (x ⊗ₜ[R] (1 : W)) * comul (R := R) (1 : W) =
        comul (R := R) (1 : W) * (x ⊗ₜ[R] (1 : W)) := by
      rw [← hx', ← comul_counitalLeft_eq_mul_comul_one, comul_counitalLeft_eq_comul_one_mul]
    calc
      comul (R := R) (1 : W) * (x ⊗ₜ[R] (1 : W)) * (comul (R := R) (1 : W) * (y ⊗ₜ[R] (1 : W))) =
          comul (R := R) (1 : W) * ((x ⊗ₜ[R] (1 : W)) * comul (R := R) (1 : W)) *
            (y ⊗ₜ[R] (1 : W)) := by simp only [mul_assoc]
      _ = (comul (R := R) (1 : W) * comul (R := R) (1 : W)) *
            ((x ⊗ₜ[R] (1 : W)) * (y ⊗ₜ[R] (1 : W))) := by rw [hcomm]; simp only [mul_assoc]
      _ = comul (R := R) (1 : W) * ((x * y) ⊗ₜ[R] (1 : W)) := by
        rw [WeakBialgebra.comul_one_mul_self, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  algebraMap_mem' r := by
    change algebraMap R W r ∈ targetSubmodule R W
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (mem_targetSubmodule_iff.mpr (counitalLeft_one R W))

variable (R W) in
/-- The source subalgebra $W_R = \mathrm{im}(\varepsilon_R)$ of a weak bialgebra. -/
def sourceSubalgebra : Subalgebra R W where
  carrier := (sourceSubmodule R W : Set W)
  add_mem' := (sourceSubmodule R W).add_mem'
  one_mem' := by change (1 : W) ∈ sourceSubmodule R W; simp
  mul_mem' {x y} hx hy := by
    change x ∈ sourceSubmodule R W at hx
    change y ∈ sourceSubmodule R W at hy
    change x * y ∈ sourceSubmodule R W
    have hy' : counitalRight R W y = y := mem_sourceSubmodule_iff.mp hy
    rw [mem_sourceSubmodule_iff_comul, WeakBialgebra.comul_mul,
      mem_sourceSubmodule_iff_comul.mp hx, mem_sourceSubmodule_iff_comul.mp hy]
    have hcomm : comul (R := R) (1 : W) * ((1 : W) ⊗ₜ[R] y) =
        ((1 : W) ⊗ₜ[R] y) * comul (R := R) (1 : W) := by
      rw [← hy', ← comul_counitalRight_eq_comul_one_mul, comul_counitalRight_eq_mul_comul_one]
    calc
      ((1 : W) ⊗ₜ[R] x) * comul (R := R) (1 : W) * (((1 : W) ⊗ₜ[R] y) * comul (R := R) (1 : W)) =
          ((1 : W) ⊗ₜ[R] x) * (comul (R := R) (1 : W) * ((1 : W) ⊗ₜ[R] y)) *
            comul (R := R) (1 : W) := by simp only [mul_assoc]
      _ = (((1 : W) ⊗ₜ[R] x) * ((1 : W) ⊗ₜ[R] y)) *
            (comul (R := R) (1 : W) * comul (R := R) (1 : W)) := by
        rw [hcomm]; simp only [mul_assoc]
      _ = ((1 : W) ⊗ₜ[R] (x * y)) * comul (R := R) (1 : W) := by
        rw [WeakBialgebra.comul_one_mul_self, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  algebraMap_mem' r := by
    change algebraMap R W r ∈ sourceSubmodule R W
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (mem_sourceSubmodule_iff.mpr (counitalRight_one R W))

@[simp]
theorem mem_targetSubalgebra_iff {x : W} :
    x ∈ targetSubalgebra R W ↔ counitalLeft R W x = x :=
  mem_targetSubmodule_iff

@[simp]
theorem mem_sourceSubalgebra_iff {x : W} :
    x ∈ sourceSubalgebra R W ↔ counitalRight R W x = x :=
  mem_sourceSubmodule_iff

@[simp]
theorem toSubmodule_targetSubalgebra :
    (targetSubalgebra R W).toSubmodule = targetSubmodule R W := by
  ext x; exact mem_targetSubalgebra_iff.trans mem_targetSubmodule_iff.symm

@[simp]
theorem toSubmodule_sourceSubalgebra :
    (sourceSubalgebra R W).toSubmodule = sourceSubmodule R W := by
  ext x; exact mem_sourceSubalgebra_iff.trans mem_sourceSubmodule_iff.symm

/-- Definitional carrier characterization of `targetSubalgebra`. -/
theorem targetSubalgebra_def :
    (targetSubalgebra R W : Set W) = (targetSubmodule R W : Set W) := by
  ext x; exact mem_targetSubalgebra_iff.trans mem_targetSubmodule_iff.symm

/-- Definitional carrier characterization of `sourceSubalgebra`. -/
theorem sourceSubalgebra_def :
    (sourceSubalgebra R W : Set W) = (sourceSubmodule R W : Set W) := by
  ext x; exact mem_sourceSubalgebra_iff.trans mem_sourceSubmodule_iff.symm

/-- Elements of the target subalgebra $W_L$ commute with elements of the source subalgebra $W_R$. -/
theorem commute_of_mem_target_source {x y : W}
    (hx : x ∈ targetSubalgebra R W) (hy : y ∈ sourceSubalgebra R W) :
    Commute x y := by
  have hx' : counitalLeft R W x = x := (mem_targetSubalgebra_iff (R := R)).mp hx
  have hy' : counitalRight R W y = y := (mem_sourceSubalgebra_iff (R := R)).mp hy
  have hcx : comul (R := R) x = (x ⊗ₜ[R] (1 : W)) * comul (R := R) (1 : W) := by
    rw [← hx', comul_counitalLeft_eq_mul_comul_one]
  have hcx' : comul (R := R) (1 : W) * (x ⊗ₜ[R] (1 : W)) =
      (x ⊗ₜ[R] (1 : W)) * comul (R := R) (1 : W) := by
    rw [← hx', ← comul_counitalLeft_eq_comul_one_mul, comul_counitalLeft_eq_mul_comul_one]
  have hcy : comul (R := R) y = ((1 : W) ⊗ₜ[R] y) * comul (R := R) (1 : W) := by
    rw [← hy', comul_counitalRight_eq_mul_comul_one]
  have hcy' : comul (R := R) (1 : W) * ((1 : W) ⊗ₜ[R] y) =
      ((1 : W) ⊗ₜ[R] y) * comul (R := R) (1 : W) := by
    rw [← hy', ← comul_counitalRight_eq_comul_one_mul, comul_counitalRight_eq_mul_comul_one]
  have hxy : comul (R := R) (x * y) = comul (R := R) (y * x) := by
    have h1 : comul (R := R) (x * y) = (x ⊗ₜ[R] y) * comul (R := R) (1 : W) := by
      calc
        comul (R := R) (x * y) =
            (x ⊗ₜ[R] (1 : W)) * (comul (R := R) (1 : W) * ((1 : W) ⊗ₜ[R] y)) *
              comul (R := R) (1 : W) := by
          rw [WeakBialgebra.comul_mul, hcx, hcy]; simp only [mul_assoc]
        _ = ((x ⊗ₜ[R] (1 : W)) * ((1 : W) ⊗ₜ[R] y)) *
              (comul (R := R) (1 : W) * comul (R := R) (1 : W)) := by
          rw [hcy']; simp only [mul_assoc]
        _ = (x ⊗ₜ[R] y) * comul (R := R) (1 : W) := by
          rw [WeakBialgebra.comul_one_mul_self, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul]
    have h2 : comul (R := R) (y * x) = (x ⊗ₜ[R] y) * comul (R := R) (1 : W) := by
      calc
        comul (R := R) (y * x) =
            ((1 : W) ⊗ₜ[R] y) * (comul (R := R) (1 : W) * (x ⊗ₜ[R] (1 : W))) *
              comul (R := R) (1 : W) := by
          rw [WeakBialgebra.comul_mul, hcy, hcx]; simp only [mul_assoc]
        _ = (((1 : W) ⊗ₜ[R] y) * (x ⊗ₜ[R] (1 : W))) *
              (comul (R := R) (1 : W) * comul (R := R) (1 : W)) := by
          rw [hcx']; simp only [mul_assoc]
        _ = (x ⊗ₜ[R] y) * comul (R := R) (1 : W) := by
          rw [WeakBialgebra.comul_one_mul_self, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, mul_one]
    rw [h1, h2]
  have hlid := congr_arg (fun t => TensorProduct.lid R W ((counit (R := R)).rTensor W t)) hxy
  simp only [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at hlid
  exact hlid

end WeakBialgebraProperties

/-! ### 3. Weak Hopf Algebras -/

/-- A weak Hopf algebra over a commutative semiring $R$ (in the sense of Böhm–Nill–Szlachányi):
a weak bialgebra equipped with an $R$-linear antipode $S$ satisfying the three weak antipode
axioms $\sum x_{(1)} S(x_{(2)}) = \varepsilon_L(x)$, $\sum S(x_{(1)}) x_{(2)} = \varepsilon_R(x)$,
and $\sum S(x_{(1)}) x_{(2)} S(x_{(3)}) = S(x)$. -/
class WeakHopfAlgebra (R : Type u) (W : Type v) [CommSemiring R] [Semiring W] extends
    WeakBialgebra R W where
  /-- The antipode of the weak Hopf algebra. -/
  antipode (R) : W →ₗ[R] W
  /-- Target antipode axiom: $\sum x_{(1)} S(x_{(2)}) = \varepsilon_L(x)$. -/
  mul_antipode_lTensor_comul :
    LinearMap.mul' R W ∘ₗ antipode.lTensor W ∘ₗ comul = counitalLeft R W
  /-- Source antipode axiom: $\sum S(x_{(1)}) x_{(2)} = \varepsilon_R(x)$. -/
  mul_antipode_rTensor_comul :
    LinearMap.mul' R W ∘ₗ antipode.rTensor W ∘ₗ comul = counitalRight R W
  /-- Triple convolution antipode axiom: $\sum S(x_{(1)}) x_{(2)} S(x_{(3)}) = S(x)$. -/
  antipode_conv_id_conv_antipode :
    LinearMap.mul' R W ∘ₗ (LinearMap.mul' R W).lTensor W ∘ₗ
      TensorProduct.map antipode (TensorProduct.map LinearMap.id antipode) ∘ₗ
      comul.lTensor W ∘ₗ comul = antipode

namespace WeakHopfAlgebra

variable {R : Type u} {W : Type v} [CommSemiring R] [Semiring W] [WeakHopfAlgebra R W]

@[simp]
theorem mul_antipode_lTensor_comul_apply (x : W) :
    LinearMap.mul' R W ((antipode R).lTensor W (comul (R := R) x)) = counitalLeft R W x :=
  congr($(mul_antipode_lTensor_comul (R := R) (W := W)) x)

@[simp]
theorem mul_antipode_rTensor_comul_apply (x : W) :
    LinearMap.mul' R W ((antipode R).rTensor W (comul (R := R) x)) = counitalRight R W x :=
  congr($(mul_antipode_rTensor_comul (R := R) (W := W)) x)

theorem antipode_conv_id_conv_antipode_apply (x : W) :
    LinearMap.mul' R W
      ((LinearMap.mul' R W).lTensor W
        (TensorProduct.map (antipode R) (TensorProduct.map LinearMap.id (antipode R))
          ((comul (R := R)).lTensor W (comul (R := R) x)))) = antipode R x :=
  congr($(antipode_conv_id_conv_antipode (R := R) (W := W)) x)

/-- Sweedler sum form of $\sum x_{(1)} S(x_{(2)}) = \varepsilon_L(x)$. -/
theorem sum_mul_antipode_eq_counitalLeft {ι : Type*} {x : W} (repr : Coalgebra.Repr R x ι) :
    ∑ i ∈ repr.index, repr.left i * antipode R (repr.right i) = counitalLeft R W x := by
  simpa [← repr.eq, map_sum] using mul_antipode_lTensor_comul_apply (R := R) x

/-- Sweedler sum form of $\sum S(x_{(1)}) x_{(2)} = \varepsilon_R(x)$. -/
theorem sum_antipode_mul_eq_counitalRight {ι : Type*} {x : W} (repr : Coalgebra.Repr R x ι) :
    ∑ i ∈ repr.index, antipode R (repr.left i) * repr.right i = counitalRight R W x := by
  simpa [← repr.eq, map_sum] using mul_antipode_rTensor_comul_apply (R := R) x

/-- Reduced triple-antipode law: $\sum S(x_{(1)}) \varepsilon_L(x_{(2)}) = S(x)$. -/
@[simp]
theorem mul_antipode_counitalLeft_comul (x : W) :
    LinearMap.mul' R W (TensorProduct.map (antipode R) (counitalLeft R W) (comul (R := R) x)) =
      antipode R x := by
  have h := antipode_conv_id_conv_antipode_apply (R := R) x
  have hcomp :
      (LinearMap.mul' R W).lTensor W ∘ₗ
        TensorProduct.map (antipode R) (TensorProduct.map LinearMap.id (antipode R)) ∘ₗ
        (comul (R := R)).lTensor W =
      TensorProduct.map (antipode R) (counitalLeft R W) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    change antipode R a ⊗ₜ[R] LinearMap.mul' R W ((antipode R).lTensor W (comul (R := R) b)) =
      antipode R a ⊗ₜ[R] counitalLeft R W b
    rw [mul_antipode_lTensor_comul_apply]
  have h' := congr_arg (LinearMap.mul' R W) (congr($hcomp (comul (R := R) x)))
  simpa only [LinearMap.comp_apply] using h'.symm.trans h

/-- The antipode of any weak Hopf algebra preserves the unit: $S(1) = 1$. -/
@[simp]
theorem antipode_one : antipode R (1 : W) = 1 := by
  have h := antipode_conv_id_conv_antipode_apply (R := R) (1 : W)
  rw [← Coalgebra.coassoc_apply, WeakBialgebra.comul_one_left, ← (ℛ R (1 : W)).eq] at h
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, TensorProduct.tmul_sum,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at h
  rw [Finset.sum_comm] at h
  have hsum :
      (∑ i ∈ (ℛ R (1 : W)).index, ∑ j ∈ (ℛ R (1 : W)).index,
        antipode R ((ℛ R (1 : W)).left i) *
          (((ℛ R (1 : W)).right i * (ℛ R (1 : W)).left j) *
            antipode R ((ℛ R (1 : W)).right j))) =
      (∑ i ∈ (ℛ R (1 : W)).index,
        antipode R ((ℛ R (1 : W)).left i) * (ℛ R (1 : W)).right i) *
      (∑ j ∈ (ℛ R (1 : W)).index,
        (ℛ R (1 : W)).left j * antipode R ((ℛ R (1 : W)).right j)) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
  rw [hsum, sum_antipode_mul_eq_counitalRight, sum_mul_antipode_eq_counitalLeft,
    counitalRight_one, counitalLeft_one, mul_one] at h
  exact h.symm

end WeakHopfAlgebra

/-! ### 4. Canonical Bridge from Hopf Algebras and Haar Integrals -/

section Bridge

variable (R : Type u) (H : Type v) [CommSemiring R] [Semiring H]

/-- Every ordinary bialgebra is canonically a weak bialgebra. -/
@[expose, instance_reducible]
def WeakBialgebra.ofBialgebra [Bialgebra R H] : WeakBialgebra R H where
  comul_mul := Bialgebra.comul_mul
  comul_one_left := by simp [Algebra.TensorProduct.one_def]
  comul_one_right := by simp [Algebra.TensorProduct.one_def]
  counit_mul_left x y z := by
    rw [← (ℛ R y).eq, map_sum]
    simp only [counitMulPair_tmul, Bialgebra.counit_mul]
    have hsum :
        ∑ i ∈ (ℛ R y).index,
          counit (R := R) x * counit (R := R) ((ℛ R y).left i) *
            (counit (R := R) ((ℛ R y).right i) * counit (R := R) z) =
        counit (R := R) x *
          counit (R := R) (∑ i ∈ (ℛ R y).index,
            counit (R := R) ((ℛ R y).left i) • (ℛ R y).right i) * counit (R := R) z := by
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
    rw [hsum, Coalgebra.sum_counit_smul]
  counit_mul_right x y z := by
    rw [← (ℛ R y).eq, map_sum]
    simp only [counitMulPairSwap_tmul, Bialgebra.counit_mul]
    have hsum :
        ∑ i ∈ (ℛ R y).index,
          counit (R := R) x * counit (R := R) ((ℛ R y).right i) *
            (counit (R := R) ((ℛ R y).left i) * counit (R := R) z) =
        counit (R := R) x *
          counit (R := R) (∑ i ∈ (ℛ R y).index,
            counit (R := R) ((ℛ R y).left i) • (ℛ R y).right i) * counit (R := R) z := by
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
    rw [hsum, Coalgebra.sum_counit_smul]

/-- Definitional characterization of the underlying coalgebra of `WeakBialgebra.ofBialgebra`. -/
theorem WeakBialgebra.ofBialgebra_toCoalgebra [hB : Bialgebra R H] :
    (WeakBialgebra.ofBialgebra R H).toCoalgebra = hB.toCoalgebra :=
  rfl

/-- Definitional unfolding of `WeakBialgebra.ofBialgebra`: its underlying algebra and coalgebra
structures coincide with those of the given `Bialgebra R H`. -/
theorem WeakBialgebra.ofBialgebra_def [hB : Bialgebra R H] :
    (WeakBialgebra.ofBialgebra R H).toAlgebra = hB.toAlgebra ∧
      (WeakBialgebra.ofBialgebra R H).toCoalgebra = hB.toCoalgebra :=
  ⟨rfl, rfl⟩

@[simp]
theorem counitalLeft_ofBialgebra [Bialgebra R H] (x : H) :
    counitalLeft R H x = algebraMap R H (counit (R := R) x) := by
  rw [counitalLeft_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem counitalRight_ofBialgebra [Bialgebra R H] (x : H) :
    counitalRight R H x = algebraMap R H (counit (R := R) x) := by
  rw [counitalRight_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Every ordinary Hopf algebra is canonically a weak Hopf algebra. -/
@[expose, instance_reducible]
def WeakHopfAlgebra.ofHopfAlgebra [HopfAlgebra R H] : WeakHopfAlgebra R H where
  toWeakBialgebra := WeakBialgebra.ofBialgebra R H
  antipode := HopfAlgebra.antipode R
  mul_antipode_lTensor_comul := by ext x; simp [counitalLeft_ofBialgebra]
  mul_antipode_rTensor_comul := by ext x; simp [counitalRight_ofBialgebra]
  antipode_conv_id_conv_antipode := by
    ext x
    have hcomp :
        (LinearMap.mul' R H).lTensor H ∘ₗ
          TensorProduct.map (HopfAlgebra.antipode R)
            (TensorProduct.map LinearMap.id (HopfAlgebra.antipode R)) ∘ₗ
          (comul (R := R)).lTensor H =
        TensorProduct.map (HopfAlgebra.antipode R)
          (Algebra.linearMap R H ∘ₗ counit (R := R)) := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
      change HopfAlgebra.antipode R a ⊗ₜ[R]
          LinearMap.mul' R H ((HopfAlgebra.antipode R).lTensor H (comul (R := R) b)) =
        HopfAlgebra.antipode R a ⊗ₜ[R] algebraMap R H (counit (R := R) b)
      rw [HopfAlgebra.mul_antipode_lTensor_comul_apply]
    simp only [LinearMap.comp_apply]
    have h1 := congr_arg (LinearMap.mul' R H) (congr($hcomp (comul (R := R) x)))
    simp only [LinearMap.comp_apply] at h1
    rw [h1, ← (ℛ R x).eq, map_sum, map_sum]
    have hrid :=
      congr_arg (TensorProduct.rid R H) (Coalgebra.sum_map_tmul_counit_eq
        (R := R) (HopfAlgebra.antipode R) x (repr := ℛ R x))
    simp only [map_sum, TensorProduct.rid_tmul, one_smul] at hrid
    rw [← hrid]
    exact Finset.sum_congr rfl fun i _ => by simp [Algebra.algebraMap_eq_smul_one]

/-- The antipode of `WeakHopfAlgebra.ofHopfAlgebra R H` is the original Hopf antipode. -/
theorem WeakHopfAlgebra.ofHopfAlgebra_antipode [HopfAlgebra R H] :
    (WeakHopfAlgebra.ofHopfAlgebra R H).antipode = HopfAlgebra.antipode R :=
  rfl

/-- Definitional unfolding of `WeakHopfAlgebra.ofHopfAlgebra`: its underlying weak bialgebra is
`WeakBialgebra.ofBialgebra R H` and its antipode is `HopfAlgebra.antipode R`. -/
theorem WeakHopfAlgebra.ofHopfAlgebra_def [HopfAlgebra R H] :
    (WeakHopfAlgebra.ofHopfAlgebra R H).toWeakBialgebra = WeakBialgebra.ofBialgebra R H ∧
      (WeakHopfAlgebra.ofHopfAlgebra R H).antipode = HopfAlgebra.antipode R :=
  ⟨rfl, rfl⟩

theorem counitalLeft_ofHopfAlgebra [HopfAlgebra R H] (x : H) :
    counitalLeft R H x = algebraMap R H (counit (R := R) x) :=
  counitalLeft_ofBialgebra R H x

theorem counitalRight_ofHopfAlgebra [HopfAlgebra R H] (x : H) :
    counitalRight R H x = algebraMap R H (counit (R := R) x) :=
  counitalRight_ofBialgebra R H x

end Bridge

section HaarIntegral

variable (R : Type u) {W : Type v} [CommSemiring R] [Semiring W] [WeakBialgebra R W]

/-- A normalized two-sided (Haar) integral in a weak bialgebra $W$: an element $\lambda \in W$
satisfying $x\lambda = \varepsilon_L(x)\lambda$, $\lambda x = \lambda \varepsilon_R(x)$, and
$\varepsilon_L(\lambda) = \varepsilon_R(\lambda) = 1$. -/
structure IsHaarIntegral (lam : W) : Prop where
  /-- Left integral property: $x\lambda = \varepsilon_L(x)\lambda$. -/
  left_mul (x : W) : x * lam = counitalLeft R W x * lam
  /-- Right integral property: $\lambda x = \lambda\varepsilon_R(x)$. -/
  right_mul (x : W) : lam * x = lam * counitalRight R W x
  /-- Left normalization: $\varepsilon_L(\lambda) = 1$. -/
  counitalLeft_eq_one : counitalLeft R W lam = 1
  /-- Right normalization: $\varepsilon_R(\lambda) = 1$. -/
  counitalRight_eq_one : counitalRight R W lam = 1

variable {R}

theorem isHaarIntegral_iff (lam : W) :
    IsHaarIntegral R lam ↔
      (∀ x : W, x * lam = counitalLeft R W x * lam) ∧
      (∀ x : W, lam * x = lam * counitalRight R W x) ∧
      counitalLeft R W lam = 1 ∧
      counitalRight R W lam = 1 :=
  ⟨fun h => ⟨h.left_mul, h.right_mul, h.counitalLeft_eq_one, h.counitalRight_eq_one⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- A Haar integral in a weak bialgebra is idempotent: $\lambda^2 = \lambda$. -/
theorem IsHaarIntegral.mul_self {lam : W} (h : IsHaarIntegral R lam) : lam * lam = lam := by
  rw [h.left_mul lam, h.counitalLeft_eq_one, one_mul]

/-- Any two Haar integrals in a weak bialgebra are equal. -/
theorem IsHaarIntegral.unique {lam₁ lam₂ : W}
    (h₁ : IsHaarIntegral R lam₁) (h₂ : IsHaarIntegral R lam₂) : lam₁ = lam₂ := by
  calc
    lam₁ = lam₁ * counitalRight R W lam₂ := by rw [h₂.counitalRight_eq_one, mul_one]
    _ = lam₁ * lam₂ := (h₁.right_mul lam₂).symm
    _ = counitalLeft R W lam₁ * lam₂ := h₂.left_mul lam₁
    _ = lam₂ := by rw [h₁.counitalLeft_eq_one, one_mul]

end HaarIntegral

/-! ### 5. Non-Hopf Weak Hopf Algebra Witness on $R \times R$ -/

section ProdWitness

variable (R : Type u) [CommSemiring R]

private theorem comul_prodSelf (x : R × R) :
    comul (R := R) x =
      ((1 : R), (0 : R)) ⊗ₜ[R] (x.1, (0 : R)) + ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), x.2) := by rfl

/-- The canonical weak Hopf algebra structure on the product algebra $R \times R$, with
comultiplication $\Delta(a, b) = (1, 0) \otimes (a, 0) + (0, 1) \otimes (0, b)$,
counit $\varepsilon(a, b) = a + b$, and antipode $S = \mathrm{id}$. Over any nontrivial $R$,
this is strictly non-Hopf since $\Delta(1) \neq 1 \otimes 1$. -/
@[expose, instance_reducible]
def WeakHopfAlgebra.prodSelf : WeakHopfAlgebra R (R × R) where
  comul_mul x y := by
    simp only [comul_prodSelf, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Prod.mk_mul_mk, mul_zero, zero_mul, mul_one, Prod.fst_mul, Prod.snd_mul]
    simp only [show ((0 : R), (0 : R)) = (0 : R × R) from rfl,
      TensorProduct.tmul_zero, add_zero, zero_add]
  comul_one_left := by
    change TensorProduct.assoc R (R × R) (R × R) (R × R)
        ((comul (R := R)).rTensor (R × R) (comul (R := R) ((1 : R), (1 : R)))) =
      TensorProduct.assoc R (R × R) (R × R) (R × R)
        (comul (R := R) ((1 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (1 : R))) *
      (((1 : R), (1 : R)) ⊗ₜ[R] comul (R := R) ((1 : R), (1 : R)))
    simp only [comul_prodSelf, map_add, LinearMap.rTensor_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.assoc_tmul, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_mul_mk, mul_zero, mul_one]
  comul_one_right := by
    change TensorProduct.assoc R (R × R) (R × R) (R × R)
        ((comul (R := R)).rTensor (R × R) (comul (R := R) ((1 : R), (1 : R)))) =
      (((1 : R), (1 : R)) ⊗ₜ[R] comul (R := R) ((1 : R), (1 : R))) *
      TensorProduct.assoc R (R × R) (R × R) (R × R)
        (comul (R := R) ((1 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (1 : R)))
    simp only [comul_prodSelf, map_add, LinearMap.rTensor_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.assoc_tmul, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_mul_mk, mul_zero, mul_one]
    simp only [show ((0 : R), (0 : R)) = (0 : R × R) from rfl,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  counit_mul_left x y z := by simp [Prod.counit_apply, mul_assoc]
  counit_mul_right x y z := by simp [Prod.counit_apply, mul_assoc]
  antipode := LinearMap.id
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp [counitalLeft_apply, Prod.counit_apply]
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp [counitalRight_apply, Prod.counit_apply]
  antipode_conv_id_conv_antipode := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp

/-- The antipode of `WeakHopfAlgebra.prodSelf R` is the identity map. -/
theorem WeakHopfAlgebra.prodSelf_antipode :
    (WeakHopfAlgebra.prodSelf R).antipode = LinearMap.id :=
  rfl

/-- Definitional unfolding of `WeakHopfAlgebra.prodSelf R`: its underlying algebra and coalgebra
are the product structures on `R × R` and its antipode is `LinearMap.id`. -/
theorem WeakHopfAlgebra.prodSelf_def :
    (WeakHopfAlgebra.prodSelf R).toAlgebra = (inferInstance : Algebra R (R × R)) ∧
      (WeakHopfAlgebra.prodSelf R).toCoalgebra = (inferInstance : Coalgebra R (R × R)) ∧
      (WeakHopfAlgebra.prodSelf R).antipode = LinearMap.id :=
  ⟨rfl, rfl, rfl⟩

@[simp]
theorem counitalLeft_prodSelf (x : R × R) : counitalLeft R (R × R) x = x := by
  rcases x with ⟨a, b⟩
  simp [counitalLeft_apply, Prod.counit_apply]

@[simp]
theorem counitalRight_prodSelf (x : R × R) : counitalRight R (R × R) x = x := by
  rcases x with ⟨a, b⟩
  simp [counitalRight_apply, Prod.counit_apply]

/-- Over any nontrivial commutative semiring $R$, the weak Hopf algebra $R \times R$ is strictly
non-Hopf: $\Delta(1) \neq 1 \otimes 1$. -/
theorem comul_one_prodSelf_ne_one [Nontrivial R] :
    comul (R := R) (1 : R × R) ≠ (1 : (R × R) ⊗[R] (R × R)) := by
  intro h
  let f : (R × R) ⊗[R] (R × R) →ₗ[R] R :=
    (LinearMap.mul' R R).comp (TensorProduct.map (LinearMap.fst R R R) (LinearMap.snd R R R))
  have hf := congr_arg f h
  have hlhs : f (comul (R := R) (1 : R × R)) = 0 := by simp [f]
  have hrhs : f (1 : (R × R) ⊗[R] (R × R)) = 1 := by simp [f, Algebra.TensorProduct.one_def]
  rw [hlhs, hrhs] at hf
  exact zero_ne_one hf

/-- The unit $(1, 1)$ is a normalized Haar integral for the weak Hopf algebra $R \times R$. -/
theorem isHaarIntegral_one_prodSelf :
    let _ := WeakHopfAlgebra.prodSelf R
    IsHaarIntegral R (1 : R × R) := by
  let _ := WeakHopfAlgebra.prodSelf R
  exact ⟨fun x => by rw [counitalLeft_prodSelf], fun x => by rw [counitalRight_prodSelf],
    counitalLeft_prodSelf R 1, counitalRight_prodSelf R 1⟩

end ProdWitness

end HopfAlgebra
