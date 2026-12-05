module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Foundations of Finite-Field Paraboloid Fourier Restriction

Foundational definitions and analytic identities for Fourier restriction and extension on the
paraboloid $P_{m + 1} = \{(\xi, \xi \cdot \xi) : \xi \in F^m\} \subset F^m \times F$ over a finite
commutative ring $F$, equipped with counting measure on $F^m \times F$ and normalized surface
measure $d\sigma$ assigning weight $|F|^{-m}$ to each point of $P_{m + 1}$.

## Main declarations

* `FiniteFieldRestriction.dotProd`, `FiniteFieldRestriction.dotProdExt`,
  `FiniteFieldRestriction.coordSplitEquiv`: standard bilinear dot products on $F^m$ and
  $F^m \times F$ and the canonical coordinate-splitting equivalence $(F^m \times F) \simeq F^{m+1}$.
* `FiniteFieldRestriction.paraboloidLift`, `FiniteFieldRestriction.paraboloid`: the paraboloid
  graph map $\xi \mapsto (\xi, \xi \cdot \xi)$ and the finite paraboloid $P_{m + 1}$ of cardinality
  $|F|^m$.
* `FiniteFieldRestriction.ffFourier`, `FiniteFieldRestriction.ffConv`,
  `FiniteFieldRestriction.paraboloidExt`: discrete Fourier transform, additive convolution,
  Fourier-convolution identity, and the paraboloid Fourier extension operator $(f\,d\sigma)^\vee$.
* `FiniteFieldRestriction.ffLpNorm`, `FiniteFieldRestriction.paraboloidLpNorm`: counting-measure
  $L^r$ norms on finite types and normalized $L^r(P_{m + 1}, d\sigma)$ norms with homogeneity,
  Minkowski, Hölder, Cauchy--Schwarz, monotonicity, and support-bound APIs.
* `FiniteFieldRestriction.sliceAt`, `FiniteFieldRestriction.sliceEmbed`,
  `FiniteFieldRestriction.sliceSupport`, `FiniteFieldRestriction.paraboloidSliceLift`:
  horizontal slice restriction, embedding, support partition, and paraboloid lift.
* `FiniteFieldRestriction.sum_addChar_dotProdExt_eq_ite`,
  `FiniteFieldRestriction.sum_ffFourier_mul_star`,
  `FiniteFieldRestriction.sum_norm_ffFourier_sq`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le`: primitive character orthogonality,
  Plancherel/Parseval identities, and the Parseval $L^2 \to L^2$ restriction bound.
* `FiniteFieldRestriction.sum_paraboloidExt_mul_star_eq`,
  `FiniteFieldRestriction.ffFourier_bound_of_paraboloidExt_bound`,
  `FiniteFieldRestriction.paraboloidExt_bound_of_ffFourier_bound`,
  `FiniteFieldRestriction.paraboloidExt_bound_iff_ffFourier_bound`: exact adjoint identity and
  full extension--restriction duality for Hölder conjugate exponents.
-/

@[expose] public section

open scoped BigOperators

namespace FiniteFieldRestriction

/-! ### 1. Coordinates, Dot Products, and the Paraboloid `P_{m + 1}` -/

section DotProdSemiring

variable {F : Type*} [CommSemiring F] {m : ℕ}

/-- Standard coordinatewise dot product $\sum_{i = 1}^m x_i y_i$ on $F^m$. -/
def dotProd (x y : Fin m → F) : F := ∑ i : Fin m, x i * y i

theorem dotProd_def (x y : Fin m → F) : dotProd x y = ∑ i : Fin m, x i * y i := rfl

theorem dotProd_comm (x y : Fin m → F) : dotProd x y = dotProd y x := by
  simp only [dotProd, mul_comm]

@[simp, grind =] theorem dotProd_zero_left (y : Fin m → F) : dotProd (0 : Fin m → F) y = 0 := by
  simp [dotProd]

@[simp, grind =] theorem dotProd_zero_right (x : Fin m → F) : dotProd x (0 : Fin m → F) = 0 := by
  simp [dotProd]

@[simp] theorem dotProd_add_left (x y z : Fin m → F) :
    dotProd (x + y) z = dotProd x z + dotProd y z := by
  simp only [dotProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem dotProd_add_right (x y z : Fin m → F) :
    dotProd x (y + z) = dotProd x y + dotProd x z := by
  simp only [dotProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem dotProd_smul_left (a : F) (x y : Fin m → F) :
    dotProd (a • x) y = a * dotProd x y := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem dotProd_smul_right (a : F) (x y : Fin m → F) :
    dotProd x (a • y) = a * dotProd x y := by
  rw [dotProd_comm, dotProd_smul_left, dotProd_comm]

/-- Standard dot product $x_1 \cdot y_1 + x_2 y_2$ on the split ambient space $F^m \times F$. -/
def dotProdExt (x y : (Fin m → F) × F) : F := dotProd x.1 y.1 + x.2 * y.2

theorem dotProdExt_def (x y : (Fin m → F) × F) :
    dotProdExt x y = dotProd x.1 y.1 + x.2 * y.2 := rfl

@[simp, grind =] theorem dotProdExt_mk (u v : Fin m → F) (s t : F) :
    dotProdExt (u, s) (v, t) = dotProd u v + s * t := rfl

theorem dotProdExt_comm (x y : (Fin m → F) × F) : dotProdExt x y = dotProdExt y x := by
  simp only [dotProdExt, dotProd_comm, mul_comm]

@[simp, grind =] theorem dotProdExt_zero_left (y : (Fin m → F) × F) :
    dotProdExt (0 : (Fin m → F) × F) y = 0 := by simp [dotProdExt]

@[simp, grind =] theorem dotProdExt_zero_right (x : (Fin m → F) × F) :
    dotProdExt x (0 : (Fin m → F) × F) = 0 := by simp [dotProdExt]

@[simp] theorem dotProdExt_add_left (x y z : (Fin m → F) × F) :
    dotProdExt (x + y) z = dotProdExt x z + dotProdExt y z := by
  simp only [dotProdExt, Prod.fst_add, Prod.snd_add, dotProd_add_left, add_mul]; ring

@[simp] theorem dotProdExt_add_right (x y z : (Fin m → F) × F) :
    dotProdExt x (y + z) = dotProdExt x y + dotProdExt x z := by
  simp only [dotProdExt, Prod.fst_add, Prod.snd_add, dotProd_add_right, mul_add]; ring

@[simp] theorem dotProdExt_smul_left (a : F) (x y : (Fin m → F) × F) :
    dotProdExt (a • x) y = a * dotProdExt x y := by
  simp only [dotProdExt, Prod.smul_fst, Prod.smul_snd, dotProd_smul_left, smul_eq_mul]; ring

@[simp] theorem dotProdExt_smul_right (a : F) (x y : (Fin m → F) × F) :
    dotProdExt x (a • y) = a * dotProdExt x y := by
  rw [dotProdExt_comm, dotProdExt_smul_left, dotProdExt_comm]

end DotProdSemiring

section DotProdRing

variable {F : Type*} [CommRing F] {m : ℕ}

@[simp] theorem dotProd_neg_left (x y : Fin m → F) : dotProd (-x) y = -dotProd x y := by
  simp only [dotProd, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem dotProd_neg_right (x y : Fin m → F) : dotProd x (-y) = -dotProd x y := by
  simp only [dotProd, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp] theorem dotProd_sub_left (x y z : Fin m → F) :
    dotProd (x - y) z = dotProd x z - dotProd y z := by
  simp only [sub_eq_add_neg, dotProd_add_left, dotProd_neg_left]

@[simp] theorem dotProd_sub_right (x y z : Fin m → F) :
    dotProd x (y - z) = dotProd x y - dotProd x z := by
  simp only [sub_eq_add_neg, dotProd_add_right, dotProd_neg_right]

@[simp] theorem dotProdExt_neg_left (x y : (Fin m → F) × F) :
    dotProdExt (-x) y = -dotProdExt x y := by
  simp only [dotProdExt, Prod.fst_neg, Prod.snd_neg, dotProd_neg_left, neg_mul, neg_add]

@[simp] theorem dotProdExt_neg_right (x y : (Fin m → F) × F) :
    dotProdExt x (-y) = -dotProdExt x y := by
  simp only [dotProdExt, Prod.fst_neg, Prod.snd_neg, dotProd_neg_right, mul_neg, neg_add]

@[simp] theorem dotProdExt_sub_left (x y z : (Fin m → F) × F) :
    dotProdExt (x - y) z = dotProdExt x z - dotProdExt y z := by
  simp only [sub_eq_add_neg, dotProdExt_add_left, dotProdExt_neg_left]

@[simp] theorem dotProdExt_sub_right (x y z : (Fin m → F) × F) :
    dotProdExt x (y - z) = dotProdExt x y - dotProdExt x z := by
  simp only [sub_eq_add_neg, dotProdExt_add_right, dotProdExt_neg_right]

end DotProdRing

section CoordSplit

/-- Canonical coordinate-splitting equivalence $(F^m \times F) \simeq F^{m + 1}$ sending
$(v, t)$ to `Fin.snoc v t`. -/
def coordSplitEquiv (F : Type*) (m : ℕ) : ((Fin m → F) × F) ≃ (Fin (m + 1) → F) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (Fin.init x, x (Fin.last m))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv x := Fin.snoc_init_self x

@[simp, grind =] theorem coordSplitEquiv_apply {F : Type*} {m : ℕ} (p : (Fin m → F) × F) :
    coordSplitEquiv F m p = Fin.snoc p.1 p.2 := rfl

@[simp, grind =] theorem coordSplitEquiv_symm_apply {F : Type*} {m : ℕ} (x : Fin (m + 1) → F) :
    (coordSplitEquiv F m).symm x = (Fin.init x, x (Fin.last m)) := rfl

theorem dotProdExt_coordSplitEquiv_symm {F : Type*} [CommSemiring F] {m : ℕ}
    (x y : Fin (m + 1) → F) :
    dotProdExt ((coordSplitEquiv F m).symm x) ((coordSplitEquiv F m).symm y) = dotProd x y := by
  simp only [coordSplitEquiv_symm_apply, dotProdExt_mk, dotProd, Fin.init, Fin.sum_univ_castSucc]

theorem dotProd_coordSplitEquiv {F : Type*} [CommSemiring F] {m : ℕ}
    (x y : (Fin m → F) × F) :
    dotProd (coordSplitEquiv F m x) (coordSplitEquiv F m y) = dotProdExt x y := by
  simpa using (dotProdExt_coordSplitEquiv_symm (coordSplitEquiv F m x)
    (coordSplitEquiv F m y)).symm

end CoordSplit

section ParaboloidLift

variable {F : Type*} [CommSemiring F] {m : ℕ}

/-- The paraboloid lift $\xi \mapsto (\xi, \xi \cdot \xi)$ from $F^m$ into $F^m \times F$. -/
def paraboloidLift (ξ : Fin m → F) : (Fin m → F) × F := (ξ, dotProd ξ ξ)

theorem paraboloidLift_def (ξ : Fin m → F) : paraboloidLift ξ = (ξ, dotProd ξ ξ) := rfl

@[simp, grind =] theorem paraboloidLift_fst (ξ : Fin m → F) : (paraboloidLift ξ).1 = ξ := rfl

@[simp, grind =] theorem paraboloidLift_snd (ξ : Fin m → F) :
    (paraboloidLift ξ).2 = dotProd ξ ξ := rfl

theorem paraboloidLift_injective : Function.Injective (paraboloidLift (F := F) (m := m)) :=
  fun _ _ h ↦ by simpa using congrArg Prod.fst h

@[simp] theorem paraboloidLift_inj {ξ η : Fin m → F} :
    paraboloidLift ξ = paraboloidLift η ↔ ξ = η := paraboloidLift_injective.eq_iff

@[simp] theorem paraboloidLift_zero : paraboloidLift (0 : Fin m → F) = 0 := by
  ext <;> simp [paraboloidLift]

end ParaboloidLift

/-- The $(m + 1)$-dimensional paraboloid
$P_{m + 1} = \{(\xi, \xi \cdot \xi) : \xi \in F^m\} \subset F^m \times F$. -/
def paraboloid (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (m : ℕ) :
    Finset ((Fin m → F) × F) :=
  Finset.univ.image paraboloidLift

theorem paraboloid_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (m : ℕ) :
    paraboloid F m = Finset.univ.image paraboloidLift := rfl

section ParaboloidAPI

variable {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F] {m : ℕ}

@[simp, grind =] theorem mem_paraboloid_iff {ξ : (Fin m → F) × F} :
    ξ ∈ paraboloid F m ↔ ξ.2 = dotProd ξ.1 ξ.1 := by
  constructor
  · rintro h
    rcases Finset.mem_image.mp h with ⟨u, -, rfl⟩
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨ξ.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

theorem paraboloidLift_mem_paraboloid (u : Fin m → F) :
    paraboloidLift u ∈ paraboloid F m :=
  Finset.mem_image_of_mem paraboloidLift (Finset.mem_univ u)

theorem zero_mem_paraboloid : (0 : (Fin m → F) × F) ∈ paraboloid F m := by simp

/-- The paraboloid $P_{m + 1} \subset F^m \times F$ has cardinality $|F|^m$. -/
@[simp] theorem card_paraboloid : (paraboloid F m).card = Fintype.card F ^ m := by
  rw [paraboloid, Finset.card_image_of_injective _ paraboloidLift_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- Summing a function over the paraboloid $P_{m + 1}$ equals summing its pullback along
`paraboloidLift` over $F^m$. -/
theorem sum_paraboloid {M : Type*} [AddCommMonoid M] (g : (Fin m → F) × F → M) :
    ∑ ξ ∈ paraboloid F m, g ξ = ∑ u : Fin m → F, g (paraboloidLift u) := by
  rw [paraboloid, Finset.sum_image (fun _ _ _ _ h ↦ paraboloidLift_injective h)]

end ParaboloidAPI

/-! ### 2. Fourier Transform, Convolution, Extension Operator, and `L^r` Norms -/

section FourierAndConv

/-- Discrete Fourier transform $\widehat{g}(\xi) = \sum_{x \in F^m \times F} g(x)\,e(-x \cdot \xi)$
with respect to counting measure on $F^m \times F$. -/
def ffFourier {F : Type*} [CommRing F] [Fintype F] {m : ℕ} (e : AddChar F ℂ)
    (g : (Fin m → F) × F → ℂ) (ξ : (Fin m → F) × F) : ℂ :=
  ∑ x : (Fin m → F) × F, g x * e (-(dotProdExt x ξ))

section FourierAPI

variable {F : Type*} [CommRing F] [Fintype F] {m : ℕ}

theorem ffFourier_def (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) (ξ : (Fin m → F) × F) :
    ffFourier e g ξ = ∑ x : (Fin m → F) × F, g x * e (-(dotProdExt x ξ)) := rfl

@[simp] theorem ffFourier_zero (e : AddChar F ℂ) (ξ : (Fin m → F) × F) :
    ffFourier e (0 : (Fin m → F) × F → ℂ) ξ = 0 := by simp [ffFourier]

@[simp] theorem ffFourier_add (e : AddChar F ℂ) (f g : (Fin m → F) × F → ℂ)
    (ξ : (Fin m → F) × F) :
    ffFourier e (f + g) ξ = ffFourier e f ξ + ffFourier e g ξ := by
  simp only [ffFourier, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem ffFourier_sub (e : AddChar F ℂ) (f g : (Fin m → F) × F → ℂ)
    (ξ : (Fin m → F) × F) :
    ffFourier e (f - g) ξ = ffFourier e f ξ - ffFourier e g ξ := by
  simp only [ffFourier, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem ffFourier_neg (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ)
    (ξ : (Fin m → F) × F) :
    ffFourier e (-g) ξ = -ffFourier e g ξ := by
  simp only [ffFourier, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem ffFourier_smul (e : AddChar F ℂ) (c : ℂ) (g : (Fin m → F) × F → ℂ)
    (ξ : (Fin m → F) × F) :
    ffFourier e (c • g) ξ = c * ffFourier e g ξ := by
  simp only [ffFourier, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem ffFourier_sum {ι : Type*} (e : AddChar F ℂ) (s : Finset ι)
    (g : ι → (Fin m → F) × F → ℂ) (ξ : (Fin m → F) × F) :
    ffFourier e (∑ i ∈ s, g i) ξ = ∑ i ∈ s, ffFourier e (g i) ξ := by
  simp only [ffFourier, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

@[simp] theorem ffFourier_at_zero (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) :
    ffFourier e g 0 = ∑ x : (Fin m → F) × F, g x := by simp [ffFourier]

end FourierAPI

/-- Discrete additive convolution $(f * g)(x) = \sum_{y \in F^m \times F} f(y)\,g(x - y)$ with
respect to counting measure on $F^m \times F$. -/
def ffConv {F : Type*} [AddGroup F] [Fintype F] {m : ℕ}
    (f g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) : ℂ :=
  ∑ y : (Fin m → F) × F, f y * g (x - y)

section ConvAddGroup

variable {F : Type*} [AddGroup F] [Fintype F] {m : ℕ}

theorem ffConv_def (f g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv f g x = ∑ y : (Fin m → F) × F, f y * g (x - y) := rfl

@[simp] theorem ffConv_zero_left (g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv 0 g x = 0 := by simp [ffConv]

@[simp] theorem ffConv_zero_right (f : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv f 0 x = 0 := by simp [ffConv]

@[simp] theorem ffConv_add_left (f₁ f₂ g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv (f₁ + f₂) g x = ffConv f₁ g x + ffConv f₂ g x := by
  simp only [ffConv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem ffConv_add_right (f g₁ g₂ : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv f (g₁ + g₂) x = ffConv f g₁ x + ffConv f g₂ x := by
  simp only [ffConv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem ffConv_smul_left (c : ℂ) (f g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv (c • f) g x = c * ffConv f g x := by
  simp only [ffConv, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem ffConv_smul_right (c : ℂ) (f g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv f (c • g) x = c * ffConv f g x := by
  simp only [ffConv, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

theorem ffConv_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Fin m → F) × F → ℂ)
    (g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv (∑ i ∈ s, f i) g x = ∑ i ∈ s, ffConv (f i) g x := by
  simp only [ffConv, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

theorem ffConv_sum_right {ι : Type*} (s : Finset ι) (f : (Fin m → F) × F → ℂ)
    (g : ι → (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv f (∑ i ∈ s, g i) x = ∑ i ∈ s, ffConv f (g i) x := by
  simp only [ffConv, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

end ConvAddGroup

section ConvAddCommGroup

variable {F : Type*} [AddCommGroup F] [Fintype F] {m : ℕ}

theorem ffConv_eq_sum_sub (f g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv f g x = ∑ y : (Fin m → F) × F, f (x - y) * g y := by
  rw [ffConv]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

theorem ffConv_comm (f g : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    ffConv f g x = ffConv g f x := by
  rw [ffConv_eq_sum_sub, ffConv]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

end ConvAddCommGroup

/-- The discrete Fourier transform converts additive convolution into pointwise multiplication:
$\widehat{f * g}(\xi) = \widehat{f}(\xi)\,\widehat{g}(\xi)$. -/
theorem ffFourier_ffConv {F : Type*} [CommRing F] [Fintype F] {m : ℕ}
    (e : AddChar F ℂ) (f g : (Fin m → F) × F → ℂ) (ξ : (Fin m → F) × F) :
    ffFourier e (ffConv f g) ξ = ffFourier e f ξ * ffFourier e g ξ := by
  simp only [ffFourier, ffConv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply]
  have hdot : -(dotProdExt x ξ) = -(dotProdExt y ξ) + -(dotProdExt (x - y) ξ) := by
    rw [dotProdExt_sub_left]; ring
  rw [hdot, e.map_add_eq_mul]
  ring

/-- The Fourier extension operator $(f\,d\sigma)^\vee$ on the paraboloid $P_{m + 1}$:
$(f\,d\sigma)^\vee(x) = |F|^{-m} \sum_{\xi \in P_{m + 1}} f(\xi)\,e(x \cdot \xi)$. -/
noncomputable def paraboloidExt {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) (f : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) : ℂ :=
  (Fintype.card F : ℂ) ^ (-(m : ℤ)) * ∑ ξ ∈ paraboloid F m, f ξ * e (dotProdExt x ξ)

section ParaboloidExtAPI

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}

theorem paraboloidExt_def (e : AddChar F ℂ) (f : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    paraboloidExt e f x =
      (Fintype.card F : ℂ) ^ (-(m : ℤ)) * ∑ ξ ∈ paraboloid F m, f ξ * e (dotProdExt x ξ) := rfl

@[simp] theorem paraboloidExt_zero (e : AddChar F ℂ) (x : (Fin m → F) × F) :
    paraboloidExt e (0 : (Fin m → F) × F → ℂ) x = 0 := by simp [paraboloidExt]

@[simp] theorem paraboloidExt_add (e : AddChar F ℂ) (f g : (Fin m → F) × F → ℂ)
    (x : (Fin m → F) × F) :
    paraboloidExt e (f + g) x = paraboloidExt e f x + paraboloidExt e g x := by
  simp only [paraboloidExt, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem paraboloidExt_sub (e : AddChar F ℂ) (f g : (Fin m → F) × F → ℂ)
    (x : (Fin m → F) × F) :
    paraboloidExt e (f - g) x = paraboloidExt e f x - paraboloidExt e g x := by
  simp only [paraboloidExt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

@[simp] theorem paraboloidExt_neg (e : AddChar F ℂ) (f : (Fin m → F) × F → ℂ)
    (x : (Fin m → F) × F) :
    paraboloidExt e (-f) x = -paraboloidExt e f x := by
  simp only [paraboloidExt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

@[simp] theorem paraboloidExt_smul (e : AddChar F ℂ) (c : ℂ) (f : (Fin m → F) × F → ℂ)
    (x : (Fin m → F) × F) :
    paraboloidExt e (c • f) x = c * paraboloidExt e f x := by
  simp only [paraboloidExt, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem paraboloidExt_sum {ι : Type*} (e : AddChar F ℂ) (s : Finset ι)
    (f : ι → (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    paraboloidExt e (∑ i ∈ s, f i) x = ∑ i ∈ s, paraboloidExt e (f i) x := by
  simp only [paraboloidExt, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expression for `paraboloidExt` as an unconstrained sum over $u \in F^m$. -/
theorem paraboloidExt_eq_sum_univ (e : AddChar F ℂ) (f : (Fin m → F) × F → ℂ)
    (x : (Fin m → F) × F) :
    paraboloidExt e f x =
      (Fintype.card F : ℂ) ^ (-(m : ℤ)) *
        ∑ u : Fin m → F, f (paraboloidLift u) * e (dotProdExt x (paraboloidLift u)) := by
  rw [paraboloidExt, sum_paraboloid]

theorem paraboloidExt_congr_on_paraboloid (e : AddChar F ℂ) {f g : (Fin m → F) × F → ℂ}
    (h : ∀ ξ ∈ paraboloid F m, f ξ = g ξ) (x : (Fin m → F) × F) :
    paraboloidExt e f x = paraboloidExt e g x := by
  simp only [paraboloidExt]
  congr 1
  exact Finset.sum_congr rfl fun ξ hξ ↦ by rw [h ξ hξ]

end ParaboloidExtAPI

end FourierAndConv

section LpNorms

/-- Counting-measure $L^r$ norm
$\|f\|_{L^r(\alpha)} = \bigl(\sum_{x \in \alpha} |f(x)|^r\bigr)^{1/r}$ on a finite type $\alpha$. -/
noncomputable def ffLpNorm {α : Type*} [Fintype α] (r : ℝ) (f : α → ℂ) : ℝ :=
  (∑ x : α, ‖f x‖ ^ r) ^ (1 / r)

section FfLpNormAPI

variable {α : Type*} [Fintype α]

theorem ffLpNorm_def (r : ℝ) (f : α → ℂ) :
    ffLpNorm r f = (∑ x : α, ‖f x‖ ^ r) ^ (1 / r) := rfl

theorem ffLpNorm_nonneg (r : ℝ) (f : α → ℂ) : 0 ≤ ffLpNorm r f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

@[simp] theorem ffLpNorm_zero {r : ℝ} (hr : r ≠ 0) : ffLpNorm r (0 : α → ℂ) = 0 := by
  simp only [ffLpNorm, Pi.zero_apply, norm_zero, Real.zero_rpow hr, Finset.sum_const_zero,
    Real.zero_rpow (one_div_ne_zero hr)]

theorem ffLpNorm_rpow {r : ℝ} (hr : r ≠ 0) (f : α → ℂ) :
    ffLpNorm r f ^ r = ∑ x : α, ‖f x‖ ^ r := by
  rw [ffLpNorm, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr, Real.rpow_one]

theorem ffLpNorm_smul {r : ℝ} (hr : 0 < r) (c : ℂ) (f : α → ℂ) :
    ffLpNorm r (c • f) = ‖c‖ * ffLpNorm r f := by
  have hsum : ∑ x : α, ‖(c • f) x‖ ^ r = ‖c‖ ^ r * ∑ x : α, ‖f x‖ ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.mul_rpow (norm_nonneg c) (norm_nonneg (f x))]
  rw [ffLpNorm, hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr.ne', Real.rpow_one, ffLpNorm]

@[simp] theorem ffLpNorm_neg (r : ℝ) (f : α → ℂ) : ffLpNorm r (-f) = ffLpNorm r f := by
  simp [ffLpNorm]

theorem ffLpNorm_star (r : ℝ) (f : α → ℂ) :
    ffLpNorm r (fun x ↦ star (f x)) = ffLpNorm r f := by simp [ffLpNorm]

theorem ffLpNorm_one (f : α → ℂ) : ffLpNorm 1 f = ∑ x : α, ‖f x‖ := by simp [ffLpNorm]

theorem ffLpNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (f : α → ℂ) :
    ffLpNorm r f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hsum : ∑ x : α, ‖f x‖ ^ r = 0 := by
      rw [← ffLpNorm_rpow hr.ne', h, Real.zero_rpow hr.ne']
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) r)).mp hsum
    ext x
    have hx : ‖f x‖ ^ r = 0 := hterm x (Finset.mem_univ x)
    have hnx : ‖f x‖ = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) r).ne' hx
    exact norm_eq_zero.mp hnx
  · rintro rfl
    exact ffLpNorm_zero hr.ne'

/-- Monotonicity of `ffLpNorm` with respect to pointwise norm dominance for $r > 0$. -/
theorem ffLpNorm_mono_norm {r : ℝ} (hr : 0 < r) {f g : α → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    ffLpNorm r f ≤ ffLpNorm r g := by
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
    (by positivity)
  exact Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h x) hr.le

/-- Minkowski triangle inequality for `ffLpNorm` with exponent $r \ge 1$. -/
theorem ffLpNorm_add_le {r : ℝ} (hr : 1 ≤ r) (f g : α → ℂ) :
    ffLpNorm r (f + g) ≤ ffLpNorm r f + ffLpNorm r g := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hle : ∑ x : α, ‖(f + g) x‖ ^ r ≤ ∑ x : α, (‖f x‖ + ‖g x‖) ^ r :=
    Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (f x) (g x)) hrpos.le
  calc
    ffLpNorm r (f + g)
      ≤ (∑ x : α, (‖f x‖ + ‖g x‖) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
          (by positivity)
    _ ≤ ffLpNorm r f + ffLpNorm r g :=
        Real.Lp_add_le_of_nonneg Finset.univ hr (fun x _ ↦ norm_nonneg (f x))
          (fun x _ ↦ norm_nonneg (g x))

/-- Finite-sum Minkowski inequality for `ffLpNorm` with exponent $r \ge 1$. -/
theorem ffLpNorm_sum_le {ι : Type*} {r : ℝ} (hr : 1 ≤ r) (s : Finset ι) (f : ι → α → ℂ) :
    ffLpNorm r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ffLpNorm r (f i) := by
  classical
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  induction s using Finset.induction with
  | empty => simp [ffLpNorm_zero hr0]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (ffLpNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

/-- If $|f(x)| \le M$ on a finite set $S$ and $f = 0$ outside $S$, then
$\|f\|_{L^r} \le M |S|^{1/r}$ for $r > 0$. -/
theorem ffLpNorm_le_of_support_bound [DecidableEq α] {r : ℝ} (hr : 0 < r) {S : Finset α} {M : ℝ}
    (hM : 0 ≤ M) {f : α → ℂ} (hf : ∀ x, ‖f x‖ ≤ if x ∈ S then M else 0) :
    ffLpNorm r f ≤ M * (S.card : ℝ) ^ (1 / r) := by
  have hsum : ∑ x : α, ‖f x‖ ^ r ≤ (S.card : ℝ) * M ^ r := by
    calc
      ∑ x : α, ‖f x‖ ^ r
        ≤ ∑ x : α, (if x ∈ S then M else 0) ^ r :=
          Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hf x) hr.le
      _ = ∑ x : α, if x ∈ S then M ^ r else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp [Real.zero_rpow hr.ne']
      _ = ∑ _x ∈ S, M ^ r := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = (S.card : ℝ) * M ^ r := by simp [nsmul_eq_mul]
  calc
    ffLpNorm r f
      ≤ ((S.card : ℝ) * M ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum
          (by positivity)
    _ = (S.card : ℝ) ^ (1 / r) * (M ^ r) ^ (1 / r) :=
        Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _)
    _ = M * (S.card : ℝ) ^ (1 / r) := by
        rw [← Real.rpow_mul hM, mul_one_div_cancel hr.ne', Real.rpow_one, mul_comm]

/-- Pointwise dominance $|f(x)| \le \|f\|_{L^r}$ for counting-measure $L^r$ norms ($r > 0$). -/
theorem norm_le_ffLpNorm {r : ℝ} (hr : 0 < r) (f : α → ℂ) (x : α) :
    ‖f x‖ ≤ ffLpNorm r f := by
  have hsingle : ‖f x‖ ^ r ≤ ∑ y : α, ‖f y‖ ^ r :=
    Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (norm_nonneg (f y)) r) (Finset.mem_univ x)
  calc
    ‖f x‖ = (‖f x‖ ^ r) ^ (1 / r) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
    _ ≤ ffLpNorm r f := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hsingle
      (by positivity)

theorem ffLpNorm_two_sq (f : α → ℂ) : ffLpNorm 2 f ^ 2 = ∑ x : α, ‖f x‖ ^ 2 := by
  have h := ffLpNorm_rpow (r := (2 : ℝ)) (by norm_num) f
  simpa [Real.rpow_two] using h

theorem ffLpNorm_four_pow_four (f : α → ℂ) : ffLpNorm 4 f ^ 4 = ∑ x : α, ‖f x‖ ^ 4 := by
  have h := ffLpNorm_rpow (r := (4 : ℝ)) (by norm_num) f
  have hr4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x ↦ by
    rw [← Real.rpow_natCast]; norm_num
  simpa [hr4] using h

/-- Cauchy--Schwarz bound $\|f \cdot \overline{g}\|_{L^2} \le \|f\|_{L^4}\,\|g\|_{L^4}$. -/
theorem ffLpNorm_two_mul_star_le_ffLpNorm_four (f g : α → ℂ) :
    ffLpNorm 2 (fun x ↦ f x * star (g x)) ≤ ffLpNorm 4 f * ffLpNorm 4 g := by
  have h4 : ∀ u : α → ℂ,
      (∑ x : α, (‖u x‖ ^ 2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ffLpNorm 4 u ^ 2 := by
    intro u
    have hsum : ∑ x : α, (‖u x‖ ^ 2) ^ (2 : ℝ) = ffLpNorm 4 u ^ 4 := by
      rw [ffLpNorm_four_pow_four]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.rpow_two]; ring
    rw [hsum, show ffLpNorm 4 u ^ 4 = (ffLpNorm 4 u ^ 2) ^ 2 by ring,
      ← Real.rpow_two, ← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel (by norm_num),
      Real.rpow_one]
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ Real.HolderConjugate.two_two
    (fun x _ ↦ sq_nonneg ‖f x‖) (fun x _ ↦ sq_nonneg ‖g x‖)
  have hsq : ffLpNorm 2 (fun x ↦ f x * star (g x)) ^ 2 ≤ (ffLpNorm 4 f * ffLpNorm 4 g) ^ 2 := by
    rw [ffLpNorm_two_sq]
    calc
      ∑ x : α, ‖f x * star (g x)‖ ^ 2
        = ∑ x : α, ‖f x‖ ^ 2 * ‖g x‖ ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_star, mul_pow]
      _ ≤ (∑ x : α, (‖f x‖ ^ 2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑ x : α, (‖g x‖ ^ 2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
      _ = ffLpNorm 4 f ^ 2 * ffLpNorm 4 g ^ 2 := by rw [h4 f, h4 g]
      _ = (ffLpNorm 4 f * ffLpNorm 4 g) ^ 2 := by ring
  nlinarith [ffLpNorm_nonneg 2 (fun x ↦ f x * star (g x)),
    mul_nonneg (ffLpNorm_nonneg 4 f) (ffLpNorm_nonneg 4 g)]

/-- Discrete Hölder inequality
$\bigl|\sum_x f(x)\,\overline{g(x)}\bigr| \le \|f\|_{L^r}\,\|g\|_{L^{r'}}$ for Hölder conjugate
exponents $r, r'$. -/
theorem norm_sum_mul_star_le_ffLpNorm {r r' : ℝ} (hrr' : r.HolderConjugate r') (f g : α → ℂ) :
    ‖∑ x : α, f x * star (g x)‖ ≤ ffLpNorm r f * ffLpNorm r' g := by
  calc
    ‖∑ x : α, f x * star (g x)‖
      ≤ ∑ x : α, ‖f x * star (g x)‖ := norm_sum_le _ _
    _ = ∑ x : α, ‖f x‖ * ‖g x‖ :=
        Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_star]
    _ ≤ ffLpNorm r f * ffLpNorm r' g :=
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hrr' (fun x _ ↦ norm_nonneg (f x))
          (fun x _ ↦ norm_nonneg (g x))

end FfLpNormAPI

/-- Normalized $L^r(P_{m + 1}, d\sigma)$ norm on the paraboloid:
$\|f\|_{L^r(P_{m + 1}, d\sigma)} = \bigl(|F|^{-m} \sum_{\xi \in P_{m + 1}} |f(\xi)|^r\bigr)^{1/r}$.
-/
noncomputable def paraboloidLpNorm {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} (r : ℝ) (f : (Fin m → F) × F → ℂ) : ℝ :=
  ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ ξ ∈ paraboloid F m, ‖f ξ‖ ^ r) ^ (1 / r)

section ParaboloidLpNormAPI

variable {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F] {m : ℕ}

theorem paraboloidLpNorm_def (r : ℝ) (f : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm r f =
      ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ ξ ∈ paraboloid F m, ‖f ξ‖ ^ r) ^ (1 / r) := rfl

theorem paraboloidLpNorm_nonneg (r : ℝ) (f : (Fin m → F) × F → ℂ) :
    0 ≤ paraboloidLpNorm r f :=
  Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _

@[simp] theorem paraboloidLpNorm_zero {r : ℝ} (hr : r ≠ 0) :
    paraboloidLpNorm r (0 : (Fin m → F) × F → ℂ) = 0 := by
  simp only [paraboloidLpNorm, Pi.zero_apply, norm_zero, Real.zero_rpow hr,
    Finset.sum_const_zero, mul_zero, Real.zero_rpow (one_div_ne_zero hr)]

theorem paraboloidLpNorm_rpow {r : ℝ} (hr : r ≠ 0) (f : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm r f ^ r =
      (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ ξ ∈ paraboloid F m, ‖f ξ‖ ^ r := by
  rw [paraboloidLpNorm,
    ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel hr, Real.rpow_one]

/-- Identification of `paraboloidLpNorm r f` with a rescaled counting-measure $L^r$ norm over
$F^m$. -/
theorem paraboloidLpNorm_eq_scale_mul_ffLpNorm (r : ℝ) (f : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm r f =
      (Fintype.card F : ℝ) ^ (-(m : ℝ) / r) *
        ffLpNorm r (fun u : Fin m → F ↦ f (paraboloidLift u)) := by
  rw [paraboloidLpNorm, sum_paraboloid,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div, ffLpNorm]

theorem paraboloidLpNorm_smul {r : ℝ} (hr : 0 < r) (c : ℂ) (f : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm r (c • f) = ‖c‖ * paraboloidLpNorm r f := by
  rw [paraboloidLpNorm_eq_scale_mul_ffLpNorm, paraboloidLpNorm_eq_scale_mul_ffLpNorm]
  have hfun : (fun u : Fin m → F ↦ (c • f) (paraboloidLift u)) =
      c • fun u : Fin m → F ↦ f (paraboloidLift u) := rfl
  rw [hfun, ffLpNorm_smul hr]; ring

theorem paraboloidLpNorm_add_le {r : ℝ} (hr : 1 ≤ r) (f g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm r (f + g) ≤ paraboloidLpNorm r f + paraboloidLpNorm r g := by
  rw [paraboloidLpNorm_eq_scale_mul_ffLpNorm, paraboloidLpNorm_eq_scale_mul_ffLpNorm,
    paraboloidLpNorm_eq_scale_mul_ffLpNorm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ffLpNorm_add_le hr (fun u ↦ f (paraboloidLift u)) (fun u ↦ g (paraboloidLift u))

theorem paraboloidLpNorm_sum_le {ι : Type*} {r : ℝ} (hr : 1 ≤ r) (s : Finset ι)
    (f : ι → (Fin m → F) × F → ℂ) :
    paraboloidLpNorm r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, paraboloidLpNorm r (f i) := by
  classical
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  induction s using Finset.induction with
  | empty => simp [paraboloidLpNorm_zero hr0]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (paraboloidLpNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

theorem paraboloidLpNorm_two_sq (f : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 f ^ 2 =
      (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ ξ ∈ paraboloid F m, ‖f ξ‖ ^ 2 := by
  simpa [Real.rpow_two] using paraboloidLpNorm_rpow (r := (2 : ℝ)) (by norm_num) f

theorem paraboloidLpNorm_two_smul (c : ℂ) (f : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (c • f) = ‖c‖ * paraboloidLpNorm 2 f :=
  paraboloidLpNorm_smul (by norm_num) c f

theorem paraboloidLpNorm_two_add_le (f g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (f + g) ≤ paraboloidLpNorm 2 f + paraboloidLpNorm 2 g :=
  paraboloidLpNorm_add_le (by norm_num) f g

theorem paraboloidLpNorm_two_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, paraboloidLpNorm 2 (f i) :=
  paraboloidLpNorm_sum_le (by norm_num) s f

theorem paraboloidLpNorm_congr_on_paraboloid (r : ℝ) {f g : (Fin m → F) × F → ℂ}
    (h : ∀ ξ ∈ paraboloid F m, f ξ = g ξ) :
    paraboloidLpNorm r f = paraboloidLpNorm r g := by
  simp only [paraboloidLpNorm]; congr 2
  exact Finset.sum_congr rfl fun ξ hξ ↦ by rw [h ξ hξ]

/-- Cauchy--Schwarz inequality on the paraboloid $P_{m + 1}$ equipped with normalized surface
measure $d\sigma$. -/
theorem norm_paraboloid_inner_le_paraboloidLpNorm_two (f g : (Fin m → F) × F → ℂ) :
    ‖(Fintype.card F : ℂ) ^ (-(m : ℤ)) *
        ∑ ξ ∈ paraboloid F m, f ξ * star (g ξ)‖ ≤
      paraboloidLpNorm 2 f * paraboloidLpNorm 2 g := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_scale :
      ‖(Fintype.card F : ℂ) ^ (-(m : ℤ))‖ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) := by
    rw [norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast]; simp
  have hscale_split :
      (Fintype.card F : ℝ) ^ (-(m : ℝ)) =
        (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) * (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add hcard_pos]; congr 1; ring
  rw [norm_mul, hnorm_scale, sum_paraboloid, paraboloidLpNorm_eq_scale_mul_ffLpNorm,
    paraboloidLpNorm_eq_scale_mul_ffLpNorm]
  calc
    (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
        ‖∑ u : Fin m → F, f (paraboloidLift u) * star (g (paraboloidLift u))‖
      ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
          (ffLpNorm 2 (fun u ↦ f (paraboloidLift u)) *
            ffLpNorm 2 (fun u ↦ g (paraboloidLift u))) :=
        mul_le_mul_of_nonneg_left
          (norm_sum_mul_star_le_ffLpNorm Real.HolderConjugate.two_two _ _)
          (Real.rpow_nonneg hcard_pos.le _)
    _ = ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) * ffLpNorm 2 (fun u ↦ f (paraboloidLift u))) *
          ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) * ffLpNorm 2 (fun u ↦ g (paraboloidLift u))) := by
        rw [hscale_split]; ring

end ParaboloidLpNormAPI

end LpNorms

/-! ### 3. Horizontal Slices -/

section HorizontalSlices

variable {F : Type*} {m : ℕ}

/-- Restriction $h_z(u) = h(u, z)$ of a function $h : F^m \times F \to \mathbb{C}$ to the
horizontal slice at height $z \in F$. -/
def sliceAt (z : F) (h : (Fin m → F) × F → ℂ) (u : Fin m → F) : ℂ := h (u, z)

theorem sliceAt_def (z : F) (h : (Fin m → F) × F → ℂ) (u : Fin m → F) :
    sliceAt z h u = h (u, z) := rfl

@[simp, grind =] theorem sliceAt_apply (z : F) (h : (Fin m → F) × F → ℂ) (u : Fin m → F) :
    sliceAt z h u = h (u, z) := rfl

@[simp] theorem sliceAt_zero (z : F) (u : Fin m → F) :
    sliceAt z (0 : (Fin m → F) × F → ℂ) u = 0 := rfl

@[simp] theorem sliceAt_add (z : F) (h₁ h₂ : (Fin m → F) × F → ℂ) (u : Fin m → F) :
    sliceAt z (h₁ + h₂) u = sliceAt z h₁ u + sliceAt z h₂ u := rfl

@[simp] theorem sliceAt_smul (z : F) (c : ℂ) (h : (Fin m → F) × F → ℂ) (u : Fin m → F) :
    sliceAt z (c • h) u = c * sliceAt z h u := rfl

/-- Zero-extension of a slice function $g : F^m \to \mathbb{C}$ onto the hyperplane at height
$z \in F$ inside $F^m \times F$. -/
def sliceEmbed [DecidableEq F] (z : F) (g : (Fin m → F) → ℂ) (x : (Fin m → F) × F) : ℂ :=
  if x.2 = z then g x.1 else 0

theorem sliceEmbed_def [DecidableEq F] (z : F) (g : (Fin m → F) → ℂ) (x : (Fin m → F) × F) :
    sliceEmbed z g x = if x.2 = z then g x.1 else 0 := rfl

@[simp, grind =] theorem sliceEmbed_apply [DecidableEq F] (z : F) (g : (Fin m → F) → ℂ)
    (x : (Fin m → F) × F) : sliceEmbed z g x = if x.2 = z then g x.1 else 0 := rfl

theorem sliceEmbed_apply_same [DecidableEq F] (z : F) (g : (Fin m → F) → ℂ)
    (u : Fin m → F) : sliceEmbed z g (u, z) = g u := by simp [sliceEmbed]

theorem sliceEmbed_apply_of_ne [DecidableEq F] {z : F} (g : (Fin m → F) → ℂ)
    {x : (Fin m → F) × F} (hx : x.2 ≠ z) : sliceEmbed z g x = 0 := by simp [sliceEmbed, hx]

theorem sliceAt_sliceEmbed [DecidableEq F] (z : F) (g : (Fin m → F) → ℂ)
    (u : Fin m → F) : sliceAt z (sliceEmbed z g) u = g u := by simp [sliceAt, sliceEmbed]

/-- Decomposition of a function on $F^m \times F$ into the sum of its embedded horizontal slices. -/
theorem sum_sliceEmbed_sliceAt [Fintype F] [DecidableEq F] (h : (Fin m → F) × F → ℂ)
    (x : (Fin m → F) × F) :
    ∑ z : F, sliceEmbed z (sliceAt z h) x = h x := by
  simp [sliceEmbed, sliceAt]

/-- Horizontal slice support $B_z = \{u \in F^m : (u, z) \in B\}$ of a finite subset
$B \subset F^m \times F$. -/
def sliceSupport [DecidableEq F] (B : Finset ((Fin m → F) × F)) (z : F) : Finset (Fin m → F) :=
  (B.filter (fun x ↦ x.2 = z)).image Prod.fst

theorem sliceSupport_def [DecidableEq F] (B : Finset ((Fin m → F) × F)) (z : F) :
    sliceSupport B z = (B.filter (fun x ↦ x.2 = z)).image Prod.fst := rfl

@[simp, grind =] theorem mem_sliceSupport_iff [DecidableEq F] {B : Finset ((Fin m → F) × F)}
    {z : F} {u : Fin m → F} :
    u ∈ sliceSupport B z ↔ (u, z) ∈ B := by
  simp only [sliceSupport, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨v, w⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro hmem; exact ⟨(u, z), ⟨hmem, rfl⟩, rfl⟩

/-- The cardinalities of the horizontal slice supports partition $|B|$. -/
theorem sum_card_sliceSupport [Fintype F] [DecidableEq F] (B : Finset ((Fin m → F) × F)) :
    ∑ z : F, (sliceSupport B z).card = B.card := by
  have hcard : ∀ z : F, (sliceSupport B z).card = (B.filter (fun x ↦ x.2 = z)).card := by
    intro z
    rw [sliceSupport]
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact Prod.ext hxy (hx.2.trans hy.2.symm)
  simp_rw [hcard]
  simpa using Finset.sum_card_fiberwise_eq_card_filter B (Finset.univ : Finset F) Prod.snd

/-- Lifting a slice support along `paraboloidLift` preserves its cardinality. -/
theorem card_image_paraboloidLift_sliceSupport [CommSemiring F] [DecidableEq F]
    (B : Finset ((Fin m → F) × F)) (z : F) :
    ((sliceSupport B z).image paraboloidLift).card = (sliceSupport B z).card :=
  Finset.card_image_of_injective _ paraboloidLift_injective

/-- Pullback lift $\widetilde{g}(\xi_1, \xi_2) = g(\xi_1)$ of a slice function
$g : F^m \to \mathbb{C}$ to $F^m \times F$ (so $\widetilde{g}(u, u \cdot u) = g(u)$ on $P_{m + 1}$).
-/
def paraboloidSliceLift (g : (Fin m → F) → ℂ) (ξ : (Fin m → F) × F) : ℂ := g ξ.1

theorem paraboloidSliceLift_def (g : (Fin m → F) → ℂ) (ξ : (Fin m → F) × F) :
    paraboloidSliceLift g ξ = g ξ.1 := rfl

@[simp, grind =] theorem paraboloidSliceLift_apply (g : (Fin m → F) → ℂ) (ξ : (Fin m → F) × F) :
    paraboloidSliceLift g ξ = g ξ.1 := rfl

@[simp] theorem paraboloidSliceLift_paraboloidLift [CommSemiring F] (g : (Fin m → F) → ℂ)
    (u : Fin m → F) : paraboloidSliceLift g (paraboloidLift u) = g u := rfl

end HorizontalSlices

/-! ### 4. Character Orthogonality, Plancherel, and Extension--Restriction Duality -/

section CharacterOrthogonality

private lemma addChar_map_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (e : AddChar A M) (s : Finset ι) (f : ι → A) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, Finset.prod_insert hat, e.map_add_eq_mul, ih]

/-- Every complex-valued additive character on a finite additive group takes values on the unit
circle. -/
theorem norm_addChar_eq_one {A : Type*} [AddGroup A] [Finite A] (e : AddChar A ℂ) (a : A) :
    ‖e a‖ = 1 := by
  cases nonempty_fintype A
  have hpow : e a ^ Fintype.card A = 1 := by
    rw [← e.map_nsmul_eq_pow, card_nsmul_eq_zero, e.map_zero_eq_one]
  have hnorm : ‖e a‖ ^ Fintype.card A = 1 := by rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  have hle : ‖e a‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact (one_lt_pow₀ hgt hpos.ne').ne' hnorm
  have hge : 1 ≤ ‖e a‖ := by
    by_contra hlt
    push Not at hlt
    exact (pow_lt_one₀ (norm_nonneg _) hlt hpos.ne').ne hnorm
  exact le_antisymm hle hge

/-- Complex conjugation inverts any complex-valued additive character on a finite additive group:
$\overline{e(a)} = e(-a)$. -/
theorem star_addChar_eq_neg {A : Type*} [AddGroup A] [Finite A] (e : AddChar A ℂ) (a : A) :
    star (e a) = e (-a) := by
  have hinv : (e a)⁻¹ = star (e a) := Complex.inv_eq_conj (norm_addChar_eq_one e a)
  rw [← hinv, ← AddChar.map_neg_eq_inv]

/-- Character orthogonality on $F^m$ for a primitive additive character $e$ on a finite
commutative ring $F$. -/
theorem sum_addChar_dotProd_eq_ite {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) (y : Fin m → F) :
    ∑ x : Fin m → F, e (dotProd x y) = if y = 0 then (Fintype.card F : ℂ) ^ m else 0 := by
  have hfact : ∑ x : Fin m → F, e (dotProd x y) = ∏ i : Fin m, ∑ t : F, e (t * y i) := by
    calc
      ∑ x : Fin m → F, e (dotProd x y)
        = ∑ x : Fin m → F, ∏ i : Fin m, e (x i * y i) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [dotProd, addChar_map_sum_eq_prod]
      _ = ∏ i : Fin m, ∑ t : F, e (t * y i) :=
          (Fintype.prod_sum fun i t ↦ e (t * y i)).symm
  rw [hfact]
  simp_rw [AddChar.sum_mulShift _ he]
  by_cases hy : y = 0
  · subst hy; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hne : ∃ i : Fin m, y i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

/-- Character orthogonality on $F^m \times F$ for a primitive additive character $e$ on a finite
commutative ring $F$. -/
theorem sum_addChar_dotProdExt_eq_ite {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) (y : (Fin m → F) × F) :
    ∑ x : (Fin m → F) × F, e (dotProdExt x y) =
      if y = 0 then (Fintype.card F : ℂ) ^ (m + 1) else 0 := by
  have hfact :
      ∑ x : (Fin m → F) × F, e (dotProdExt x y) =
        (∑ u : Fin m → F, e (dotProd u y.1)) * ∑ t : F, e (t * y.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [dotProdExt_mk, e.map_add_eq_mul]
  rw [hfact, sum_addChar_dotProd_eq_ite he y.1, AddChar.sum_mulShift y.2 he]
  by_cases hy : y = 0
  · subst hy; simp [pow_succ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    by_cases h1 : y.1 = 0
    · have h2 : y.2 ≠ 0 := fun h2 ↦ hy (Prod.ext h1 h2)
      simp [h1, h2]
    · simp [h1]

end CharacterOrthogonality

section PlancherelAndDuality

variable {F : Type*} [CommRing F] [Fintype F] {m : ℕ}

/-- Discrete Plancherel identity on $F^m \times F$ for a primitive additive character $e$:
$\sum_\xi \widehat{f}(\xi)\,\overline{\widehat{g}(\xi)} = |F|^{m + 1} \sum_x f(x)\,\overline{g(x)}$.
-/
theorem sum_ffFourier_mul_star {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f g : (Fin m → F) × F → ℂ) :
    ∑ ξ : (Fin m → F) × F, ffFourier e f ξ * star (ffFourier e g ξ) =
      (Fintype.card F : ℂ) ^ (m + 1) * ∑ x : (Fin m → F) × F, f x * star (g x) := by
  classical
  have hexp : ∀ ξ : (Fin m → F) × F,
      ffFourier e f ξ * star (ffFourier e g ξ) =
        ∑ x : (Fin m → F) × F, ∑ y : (Fin m → F) × F,
          f x * star (g y) * e (dotProdExt ξ (y - x)) := by
    intro ξ
    rw [ffFourier, ffFourier, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul', star_addChar_eq_neg, neg_neg]
    have hdot : dotProdExt ξ (y - x) = -(dotProdExt x ξ) + dotProdExt y ξ := by
      rw [dotProdExt_comm, dotProdExt_sub_left]; ring
    rw [hdot, e.map_add_eq_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ x : (Fin m → F) × F,
      ∑ ξ : (Fin m → F) × F, ∑ y : (Fin m → F) × F,
        f x * star (g y) * e (dotProdExt ξ (y - x)) =
      (Fintype.card F : ℂ) ^ (m + 1) * (f x * star (g x)) := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : (Fin m → F) × F,
        ∑ ξ : (Fin m → F) × F, f x * star (g y) * e (dotProdExt ξ (y - x)) =
          if y = x then (Fintype.card F : ℂ) ^ (m + 1) * (f x * star (g y)) else 0 := by
      intro y
      rw [← Finset.mul_sum, sum_addChar_dotProdExt_eq_ite he (y - x)]
      by_cases hyx : y = x
      · simp [hyx, mul_comm]
      · simp [hyx, sub_ne_zero.mpr hyx]
    simp_rw [hinner]
    simp
  simp_rw [hswap, ← Finset.mul_sum]

/-- Discrete Parseval identity on $F^m \times F$ for a primitive additive character $e$:
$\sum_\xi |\widehat{g}(\xi)|^2 = |F|^{m + 1} \sum_x |g(x)|^2$. -/
theorem sum_norm_ffFourier_sq {e : AddChar F ℂ} (he : e.IsPrimitive)
    (g : (Fin m → F) × F → ℂ) :
    ∑ ξ : (Fin m → F) × F, ‖ffFourier e g ξ‖ ^ 2 =
      (Fintype.card F : ℝ) ^ (m + 1) * ∑ x : (Fin m → F) × F, ‖g x‖ ^ 2 := by
  have hC := sum_ffFourier_mul_star he g g
  have hterm : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [hterm] at hC
  exact_mod_cast hC

/-- Trivial Parseval $L^2 \to L^2$ restriction bound on the paraboloid $P_{m + 1}$:
$\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)} \le |F|^{1/2}\,\|g\|_{L^2(F^m \times F)}$. -/
theorem paraboloidLpNorm_two_ffFourier_le [DecidableEq F] {e : AddChar F ℂ} (he : e.IsPrimitive)
    (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤ (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ffLpNorm 2 g := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hsq :
      paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤
        ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ffLpNorm 2 g) ^ 2 := by
    rw [paraboloidLpNorm_two_sq, mul_pow, ← Real.rpow_two,
      ← Real.rpow_mul hcard_pos.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
      ffLpNorm_two_sq]
    calc
      (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ ξ ∈ paraboloid F m, ‖ffFourier e g ξ‖ ^ 2
        ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
            ∑ ξ : (Fin m → F) × F, ‖ffFourier e g ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hcard_pos.le _)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
            ((Fintype.card F : ℝ) ^ (m + 1) * ∑ x : (Fin m → F) × F, ‖g x‖ ^ 2) := by
          rw [sum_norm_ffFourier_sq he g]
      _ = (Fintype.card F : ℝ) * ∑ x : (Fin m → F) × F, ‖g x‖ ^ 2 := by
          rw [← mul_assoc]; congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_add hcard_pos]; simp
  nlinarith [paraboloidLpNorm_nonneg 2 (ffFourier e g),
    mul_nonneg (Real.rpow_nonneg hcard_pos.le (1 / 2 : ℝ)) (ffLpNorm_nonneg 2 g)]

/-- Exact adjoint identity relating the paraboloid Fourier extension operator $(f\,d\sigma)^\vee$
and the discrete Fourier transform $\widehat{g}$:
$\sum_x (f\,d\sigma)^\vee(x)\,\overline{g(x)} = |F|^{-m} \sum_{\xi \in P_{m + 1}}
f(\xi)\,\overline{\widehat{g}(\xi)}$. -/
theorem sum_paraboloidExt_mul_star_eq [DecidableEq F] (e : AddChar F ℂ)
    (f g : (Fin m → F) × F → ℂ) :
    ∑ x : (Fin m → F) × F, paraboloidExt e f x * star (g x) =
      (Fintype.card F : ℂ) ^ (-(m : ℤ)) *
        ∑ ξ ∈ paraboloid F m, f ξ * star (ffFourier e g ξ) := by
  simp only [paraboloidExt, ffFourier, star_sum, star_mul', star_addChar_eq_neg, neg_neg,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Forward extension-to-restriction duality: an $L^2(P_{m + 1}, d\sigma) \to L^r(F^m \times F)$
extension bound implies the dual $L^{r'}(F^m \times F) \to L^2(P_{m + 1}, d\sigma)$ restriction
bound with the same constant $C \ge 0$. -/
theorem ffFourier_bound_of_paraboloidExt_bound [DecidableEq F] (e : AddChar F ℂ)
    {r r' C : ℝ} (hrr' : r.HolderConjugate r') (hC : 0 ≤ C)
    (hExt : ∀ f : (Fin m → F) × F → ℂ,
      ffLpNorm r (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f)
    (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤ C * ffLpNorm r' g := by
  set f := ffFourier e g
  have hnorm_sq :
      paraboloidLpNorm 2 f ^ 2 =
        ‖(Fintype.card F : ℂ) ^ (-(m : ℤ)) *
          ∑ ξ ∈ paraboloid F m, f ξ * star (ffFourier e g ξ)‖ := by
    have hterm : ∀ ξ : (Fin m → F) × F, f ξ * star (f ξ) = ((‖f ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hscale :
        (((Fintype.card F : ℝ) ^ (-(m : ℝ)) : ℝ) : ℂ) = (Fintype.card F : ℂ) ^ (-(m : ℤ)) := by
      rw [show (-(m : ℝ)) = ((-(m : ℤ) : ℤ) : ℝ) by simp, Real.rpow_intCast,
        Complex.ofReal_zpow, Complex.ofReal_natCast]
    have hsum :
        (Fintype.card F : ℂ) ^ (-(m : ℤ)) * ∑ ξ ∈ paraboloid F m, f ξ * star (f ξ) =
          ((paraboloidLpNorm 2 f ^ 2 : ℝ) : ℂ) := by
      rw [paraboloidLpNorm_two_sq, Complex.ofReal_mul, hscale, Complex.ofReal_sum]
      congr 1
      exact Finset.sum_congr rfl fun ξ _ ↦ hterm ξ
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hle :
      paraboloidLpNorm 2 f ^ 2 ≤ paraboloidLpNorm 2 f * (C * ffLpNorm r' g) := by
    calc
      paraboloidLpNorm 2 f ^ 2
        = ‖∑ x : (Fin m → F) × F, paraboloidExt e f x * star (g x)‖ := by
          rw [hnorm_sq, sum_paraboloidExt_mul_star_eq e f g]
      _ ≤ ffLpNorm r (paraboloidExt e f) * ffLpNorm r' g :=
          norm_sum_mul_star_le_ffLpNorm hrr' _ _
      _ ≤ (C * paraboloidLpNorm 2 f) * ffLpNorm r' g :=
          mul_le_mul_of_nonneg_right (hExt f) (ffLpNorm_nonneg r' g)
      _ = paraboloidLpNorm 2 f * (C * ffLpNorm r' g) := by ring
  rcases eq_or_lt_of_le (paraboloidLpNorm_nonneg 2 f) with hzero | hpos
  · rw [← hzero]; exact mul_nonneg hC (ffLpNorm_nonneg r' g)
  · rw [sq] at hle; exact le_of_mul_le_mul_left hle hpos

/-- Converse restriction-to-extension duality: an $L^{r'}(F^m \times F) \to L^2(P_{m + 1}, d\sigma)$
restriction bound implies the dual $L^2(P_{m + 1}, d\sigma) \to L^r(F^m \times F)$ extension bound
with the same constant $C \ge 0$. -/
theorem paraboloidExt_bound_of_ffFourier_bound [DecidableEq F] (e : AddChar F ℂ)
    {r r' C : ℝ} (hrr' : r.HolderConjugate r') (hC : 0 ≤ C)
    (hRes : ∀ g : (Fin m → F) × F → ℂ,
      paraboloidLpNorm 2 (ffFourier e g) ≤ C * ffLpNorm r' g)
    (f : (Fin m → F) × F → ℂ) :
    ffLpNorm r (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f := by
  have hr1 : 1 < r := hrr'.lt
  have hrpos : 0 < r := hrr'.pos
  have hr'pos : 0 < r' := hrr'.symm.pos
  have hrsub : 0 < r - 1 := sub_pos.mpr hr1
  have hmul_conj : (r - 1) * r' = r := by
    have hinv := hrr'.inv_add_inv_eq_one
    have hr0 : r ≠ 0 := hrpos.ne'
    have hr'0 : r' ≠ 0 := hr'pos.ne'
    field_simp at hinv; linarith
  have hdiv_conj : r / r' = r - 1 := (div_eq_iff hr'pos.ne').mpr hmul_conj.symm
  set h := paraboloidExt e f
  let g : (Fin m → F) × F → ℂ := fun x ↦
    if h x = 0 then 0 else ((‖h x‖ ^ (r - 1) / ‖h x‖ : ℝ) : ℂ) * h x
  have hpair : ∀ x, h x * star (g x) = ((‖h x‖ ^ r : ℝ) : ℂ) := by
    intro x
    by_cases hx : h x = 0
    · simp [g, hx, Real.zero_rpow hrpos.ne']
    · have hnx : 0 < ‖h x‖ := norm_pos_iff.mpr hx
      simp only [g, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hhc : h x * (starRingEnd ℂ) (h x) = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc
        _ = (h x * (starRingEnd ℂ) (h x)) * ((‖h x‖ ^ (r - 1) / ‖h x‖ : ℝ) : ℂ) := by ring
        _ = ((‖h x‖ ^ 2 * (‖h x‖ ^ (r - 1) / ‖h x‖) : ℝ) : ℂ) := by
            rw [hhc, Complex.ofReal_mul]
        _ = ((‖h x‖ ^ r : ℝ) : ℂ) := by
            congr 1
            have h1 : ‖h x‖ ^ 2 * (‖h x‖ ^ (r - 1) / ‖h x‖) = ‖h x‖ ^ (r - 1) * ‖h x‖ := by
              field_simp [hnx.ne']
            rw [h1, ← Real.rpow_add_one hnx.ne', sub_add_cancel]
  have hgnorm : ∀ x, ‖g x‖ = ‖h x‖ ^ (r - 1) := by
    intro x
    by_cases hx : h x = 0
    · simp [g, hx, Real.zero_rpow hrsub.ne']
    · have hnx : 0 < ‖h x‖ := norm_pos_iff.mpr hx
      simp only [g, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hnx.le _) hnx.le)]
      exact div_mul_cancel₀ _ hnx.ne'
  have hgnorm_r' : ffLpNorm r' g = ffLpNorm r h ^ (r - 1) := by
    have hsum : ∑ x : (Fin m → F) × F, ‖g x‖ ^ r' = ffLpNorm r h ^ r := by
      rw [ffLpNorm_rpow hrpos.ne']
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [hgnorm x, ← Real.rpow_mul (norm_nonneg _), hmul_conj]
    rw [ffLpNorm, hsum, ← Real.rpow_mul (ffLpNorm_nonneg r h), mul_one_div, hdiv_conj]
  have hmain :
      ffLpNorm r h ^ r ≤ (C * paraboloidLpNorm 2 f) * ffLpNorm r h ^ (r - 1) := by
    have hnorm_inner :
        ffLpNorm r h ^ r = ‖∑ x : (Fin m → F) × F, h x * star (g x)‖ := by
      simp_rw [hpair]
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ffLpNorm_rpow hrpos.ne']
    calc
      ffLpNorm r h ^ r
        = ‖(Fintype.card F : ℂ) ^ (-(m : ℤ)) *
            ∑ ξ ∈ paraboloid F m, f ξ * star (ffFourier e g ξ)‖ := by
          rw [hnorm_inner, sum_paraboloidExt_mul_star_eq e f g]
      _ ≤ paraboloidLpNorm 2 f * paraboloidLpNorm 2 (ffFourier e g) :=
          norm_paraboloid_inner_le_paraboloidLpNorm_two f (ffFourier e g)
      _ ≤ paraboloidLpNorm 2 f * (C * ffLpNorm r' g) :=
          mul_le_mul_of_nonneg_left (hRes g) (paraboloidLpNorm_nonneg 2 f)
      _ = (C * paraboloidLpNorm 2 f) * ffLpNorm r h ^ (r - 1) := by rw [hgnorm_r']; ring
  rcases eq_or_lt_of_le (ffLpNorm_nonneg r h) with hzero | hpos
  · rw [← hzero]; exact mul_nonneg hC (paraboloidLpNorm_nonneg 2 f)
  · have hpow_split : ffLpNorm r h ^ r = ffLpNorm r h * ffLpNorm r h ^ (r - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hpos.ne', sub_add_cancel]
    rw [hpow_split] at hmain
    exact le_of_mul_le_mul_right hmain (Real.rpow_pos_of_pos hpos _)

/-- Full extension--restriction duality for the paraboloid $P_{m + 1}$: for Hölder conjugate
exponents $r, r'$ and any $C \ge 0$, the extension estimate $L^2(P_{m + 1}, d\sigma) \to L^r$
holds with constant $C$ if and only if the dual restriction estimate
$L^{r'} \to L^2(P_{m + 1}, d\sigma)$ holds with constant $C$. -/
theorem paraboloidExt_bound_iff_ffFourier_bound [DecidableEq F] (e : AddChar F ℂ)
    {r r' C : ℝ} (hrr' : r.HolderConjugate r') (hC : 0 ≤ C) :
    (∀ f : (Fin m → F) × F → ℂ,
      ffLpNorm r (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f) ↔
    (∀ g : (Fin m → F) × F → ℂ,
      paraboloidLpNorm 2 (ffFourier e g) ≤ C * ffLpNorm r' g) :=
  ⟨fun hExt g ↦ ffFourier_bound_of_paraboloidExt_bound e hrr' hC hExt g,
   fun hRes f ↦ paraboloidExt_bound_of_ffFourier_bound e hrr' hC hRes f⟩

end PlancherelAndDuality

/-! ### 5. Nontrivial Witnesses over `ZMod 3` -/

section Witnesses

/-- The 3-dimensional paraboloid over $\mathbb{F}_3$ has cardinality $9$. -/
theorem card_paraboloid_zmod3 : (paraboloid (ZMod 3) 2).card = 9 := by
  simp [ZMod.card]

/-- A non-paraboloid point in $\mathbb{F}_3^2 \times \mathbb{F}_3$, witnessing that $P_3$ is a
proper subset of the ambient space. -/
theorem not_mem_paraboloid_zmod3 :
    ((0 : Fin 2 → ZMod 3), (1 : ZMod 3)) ∉ paraboloid (ZMod 3) 2 := by
  simp

/-- The constant-one function on $\mathbb{F}_3^2 \times \mathbb{F}_3$ has strictly positive
counting-measure $L^2$ norm. -/
theorem ffLpNorm_two_const_one_zmod3_pos :
    0 < ffLpNorm 2 (fun _ : (Fin 2 → ZMod 3) × ZMod 3 ↦ (1 : ℂ)) := by
  have hne : ffLpNorm 2 (fun _ : (Fin 2 → ZMod 3) × ZMod 3 ↦ (1 : ℂ)) ≠ 0 := by
    rw [ne_eq, ffLpNorm_eq_zero_iff (by norm_num)]
    intro h
    have h0 := congrFun h 0
    simp at h0
  exact lt_of_le_of_ne (ffLpNorm_nonneg _ _) hne.symm

/-- The constant-one function on $P_3 \subset \mathbb{F}_3^2 \times \mathbb{F}_3$ has normalized
$L^2(P_3, d\sigma)$ norm equal to $1$. -/
theorem paraboloidLpNorm_two_const_one_zmod3 :
    paraboloidLpNorm 2 (fun _ : (Fin 2 → ZMod 3) × ZMod 3 ↦ (1 : ℂ)) = 1 := by
  have hsq : paraboloidLpNorm 2 (fun _ : (Fin 2 → ZMod 3) × ZMod 3 ↦ (1 : ℂ)) ^ 2 = 1 := by
    rw [paraboloidLpNorm_two_sq]
    simp [ZMod.card]
    norm_num
  nlinarith [paraboloidLpNorm_nonneg 2 (fun _ : (Fin 2 → ZMod 3) × ZMod 3 ↦ (1 : ℂ))]

/-- The Fourier extension of the constant-one function on $P_3$ over $\mathbb{F}_3$ with respect
to `ZMod.stdAddChar` evaluates to $1 \ne 0$ at the origin. -/
theorem paraboloidExt_const_one_zmod3_zero :
    paraboloidExt (ZMod.stdAddChar (N := 3))
      (fun _ : (Fin 2 → ZMod 3) × ZMod 3 ↦ (1 : ℂ)) 0 = 1 := by
  rw [paraboloidExt]
  simp only [dotProdExt_zero_left, AddChar.map_zero_eq_one, mul_one, Finset.sum_const,
    card_paraboloid_zmod3, ZMod.card, nsmul_eq_mul]
  norm_num

/-- Active witness for `paraboloidLpNorm_two_ffFourier_le` using `ZMod.stdAddChar` on
$\mathbb{F}_3$. -/
theorem paraboloidLpNorm_two_ffFourier_zmod3_le (g : (Fin 2 → ZMod 3) × ZMod 3 → ℂ) :
    paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) g) ≤
      (3 : ℝ) ^ (1 / 2 : ℝ) * ffLpNorm 2 g := by
  simpa [ZMod.card] using
    paraboloidLpNorm_two_ffFourier_le (m := 2) (ZMod.isPrimitive_stdAddChar 3) g

end Witnesses

end FiniteFieldRestriction
