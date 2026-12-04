module

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Bilinear Formal Sum Semirings and Commutative Kernels

This module constructs the formal sum algebra `PaperLib.FormalSum.FormalSumAlgebra R μ` (`R[G; μ]`)
on finitely supported functions `G →₀ R` equipped with the bilinear convolution product determined
by a multiplication kernel `μ : G → G → (G →₀ R)`:

1. **Commutative formal sum kernels**: `PaperLib.FormalSum.IsCommFormalSumKernel μ` axiomatizes
   symmetry (`μ g h = μ h g`), existence of a two-sided basis identity element `e : G`
   (`μ e g = Finsupp.single g 1` and `μ g e = Finsupp.single g 1`), and the four-index structure
   constant identity `(μ g h).sum (fun j c ↦ c * (μ j i) k) =
   (μ h i).sum (fun j c ↦ c * (μ j g) k)`, together with equivalence to the `∑ᶠ` formulation
   (`PaperLib.FormalSum.assoc_sum_iff_finsum_eq`,
   `PaperLib.FormalSum.IsCommFormalSumKernel.finsum_assoc`).
2. **Formal sum modules and bilinear multiplication**: `PaperLib.FormalSum.FormalSumAlgebra R μ`
   carries additive monoid (and group when `[Ring R]`), `R`-module, and bilinear multiplication
   structures with coordinate APIs (`coeff`, `ofFinsupp`, `single`, `support`), `sum` linearity
   lemmas, and the bidirectional equivalence between basis associativity
   `(single g * single h) * single i = single g * (single h * single i)` and the four-index sum
   identity when `μ` is symmetric.
3. **Commutative semiring and ring structures**: under
   `[PaperLib.FormalSum.IsCommFormalSumKernel μ]`, `PaperLib.FormalSum.FormalSumAlgebra R μ` is a
   `CommSemiring` (and a `CommRing` when `[CommRing R]`), and any basis index `e` satisfying
   `∀ g, μ e g = Finsupp.single g 1` satisfies `single e = 1` unconditionally (including when
   `Subsingleton R`).
4. **Monoid algebra specialization and scalar base change from `ℕ`**:
   `PaperLib.FormalSum.monoidFormalSumKernel` on a commutative monoid `G` satisfies
   `IsCommFormalSumKernel` and yields the ring isomorphism
   `PaperLib.FormalSum.formalSumAlgebraEquivMonoidAlgebra` onto `MonoidAlgebra R G`; pushing a
   natural-number kernel `μ₀` along `Nat.cast` via `PaperLib.FormalSum.mapNatKernel R μ₀` preserves
   `IsCommFormalSumKernel` and induces the canonical ring homomorphism
   `PaperLib.FormalSum.castNatFormalSumHom`.

## Main definitions

- `PaperLib.FormalSum.IsCommFormalSumKernel`: commutative formal sum kernel class.
- `PaperLib.FormalSum.FormalSumAlgebra`, `PaperLib.FormalSum.FormalSumAlgebra.coeff`,
  `PaperLib.FormalSum.FormalSumAlgebra.ofFinsupp`, `PaperLib.FormalSum.FormalSumAlgebra.single`,
  `PaperLib.FormalSum.FormalSumAlgebra.support`: carrier and coordinate API.
- `PaperLib.FormalSum.FormalSumAlgebra.instCommSemiring`,
  `PaperLib.FormalSum.FormalSumAlgebra.instCommRing`: commutative semiring and ring instances.
- `PaperLib.FormalSum.monoidFormalSumKernel`,
  `PaperLib.FormalSum.formalSumAlgebraEquivMonoidAlgebra`: specialization to `MonoidAlgebra R G`.
- `PaperLib.FormalSum.mapNatKernel`, `PaperLib.FormalSum.castNatFormalSumHom`: scalar base change
  from `ℕ` to any commutative semiring `R`.

## Main results

- `PaperLib.FormalSum.assoc_sum_iff_finsum_eq`,
  `PaperLib.FormalSum.IsCommFormalSumKernel.finsum_assoc`: equivalence between `Finsupp.sum` and
  `∑ᶠ` associativity formulations.
- `PaperLib.FormalSum.FormalSumAlgebra.single_mul_assoc_iff_assoc_sum`,
  `PaperLib.FormalSum.FormalSumAlgebra.single_mul_assoc_iff_finsum_eq`: basis associativity vs
  four-index sum identity.
- `PaperLib.FormalSum.FormalSumAlgebra.single_eq_one_of_forall_mul`: canonical basis identity
  characterization.
- `PaperLib.FormalSum.instIsCommFormalSumKernelMonoid`,
  `PaperLib.FormalSum.instIsCommFormalSumKernelMapNat`: kernel closure under commutative monoids
  and `Nat.cast` pushforward.

## References

- R. Gilmer, *Commutative Semigroup Rings*, University of Chicago Press, Chicago, 1984.
- N. Bourbaki, *Algebra I, Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
- J. S. Golan, *Semirings and their Applications*, Kluwer Academic Publishers, 1999,
  `doi:10.1007/978-94-015-9333-5`.

## Tags

formal sum algebra, monoid algebra, semigroup ring, bilinear convolution, semiring
-/

public section

namespace PaperLib.FormalSum

/-! ### Commutative formal sum kernels and `∑ᶠ` equivalence -/

section Kernel

private lemma finsupp_sum_mul_eq_finsum {R G : Type*} [Semiring R] (f : G →₀ R) (φ : G → R) :
    f.sum (fun j c ↦ c * φ j) = ∑ᶠ j : G, f j * φ j := by
  symm
  refine finsum_eq_sum_of_support_subset (fun j ↦ f j * φ j) (s := f.support) fun j hj ↦ ?_
  rw [Function.mem_support] at hj
  exact Finsupp.mem_support_iff.mpr fun h0 ↦ hj (by simp [h0])

/-- Equivalence between the `Finsupp.sum` and `∑ᶠ` formulations of the four-index associativity
identity for a multiplication kernel `μ : G → G → (G →₀ R)`. -/
theorem assoc_sum_iff_finsum_eq {R G : Type*} [Semiring R] (μ : G → G → (G →₀ R)) :
    (∀ g h i k : G,
      (μ g h).sum (fun j c ↦ c * (μ j i) k) = (μ h i).sum (fun j c ↦ c * (μ j g) k)) ↔
    ∀ g h i k : G, (∑ᶠ j : G, (μ g h) j * (μ j i) k) = ∑ᶠ j : G, (μ h i) j * (μ j g) k := by
  simp_rw [finsupp_sum_mul_eq_finsum]

/-- Kernel conditions on `μ : G → G → (G →₀ R)` ensuring that the formal sum module `R[G; μ]`
equipped with bilinear convolution forms a commutative semiring. -/
class IsCommFormalSumKernel {R G : Type*} [CommSemiring R] (μ : G → G → (G →₀ R)) : Prop where
  /-- Symmetry of the multiplication kernel on basis indices. -/
  comm : ∀ g h : G, μ g h = μ h g
  /-- Existence of a two-sided multiplicative identity basis index `e : G`. -/
  exists_id : ∃ e : G, ∀ g : G, μ e g = Finsupp.single g 1 ∧ μ g e = Finsupp.single g 1
  /-- Four-index structure-constant associativity identity. -/
  assoc_sum : ∀ g h i k : G,
    (μ g h).sum (fun j c ↦ c * (μ j i) k) = (μ h i).sum (fun j c ↦ c * (μ j g) k)

/-- The four-index associativity identity of `IsCommFormalSumKernel` written via `∑ᶠ`. -/
theorem IsCommFormalSumKernel.finsum_assoc {R G : Type*} [CommSemiring R]
    {μ : G → G → (G →₀ R)} [IsCommFormalSumKernel μ] (g h i k : G) :
    (∑ᶠ j : G, (μ g h) j * (μ j i) k) = ∑ᶠ j : G, (μ h i) j * (μ j g) k :=
  (assoc_sum_iff_finsum_eq μ).mp IsCommFormalSumKernel.assoc_sum g h i k

end Kernel

/-! ### Formal sum algebra carrier, module structure, and bilinear convolution -/

/-- The formal sum algebra `R[G; μ]` of finitely supported formal `R`-linear combinations of
elements of `G` with bilinear multiplication determined by `μ : G → G → (G →₀ R)`. -/
@[ext]
structure FormalSumAlgebra (R : Type*) {G : Type*} [Semiring R] (μ : G → G → (G →₀ R)) where
  /-- Underlying finitely supported coefficient function `G →₀ R`. -/
  toFinsupp : G →₀ R

namespace FormalSumAlgebra

section Semiring

variable {R G : Type*} [Semiring R] {μ : G → G → (G →₀ R)}

/-- Injectivity of `toFinsupp` on `FormalSumAlgebra R μ`. -/
theorem toFinsupp_injective : Function.Injective (toFinsupp (R := R) (μ := μ))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Coordinate of `x : FormalSumAlgebra R μ` at basis index `g : G`. -/
@[expose] def coeff (x : FormalSumAlgebra R μ) (g : G) : R :=
  x.toFinsupp g

lemma coeff_def (x : FormalSumAlgebra R μ) (g : G) : x.coeff g = x.toFinsupp g := rfl

/-- Two formal sums are equal iff all their `G`-coordinates agree. -/
theorem ext_coeff {x y : FormalSumAlgebra R μ} (h : ∀ g : G, x.coeff g = y.coeff g) : x = y :=
  toFinsupp_injective (Finsupp.ext h)

/-- Wrap a finitely supported function `G →₀ R` as an element of `FormalSumAlgebra R μ`. -/
@[expose] def ofFinsupp (f : G →₀ R) : FormalSumAlgebra R μ :=
  ⟨f⟩

lemma ofFinsupp_def (f : G →₀ R) : ofFinsupp (μ := μ) f = ⟨f⟩ := rfl

@[simp, grind =]
theorem toFinsupp_ofFinsupp (f : G →₀ R) : (ofFinsupp (μ := μ) f).toFinsupp = f := rfl

@[simp, grind =]
theorem ofFinsupp_toFinsupp (x : FormalSumAlgebra R μ) : ofFinsupp x.toFinsupp = x := rfl

@[simp, grind =]
theorem coeff_ofFinsupp (f : G →₀ R) (g : G) : (ofFinsupp (μ := μ) f).coeff g = f g := rfl

/-- Underlying equivalence between `FormalSumAlgebra R μ` and `G →₀ R`. -/
def toFinsuppEquiv : FormalSumAlgebra R μ ≃ (G →₀ R) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toFinsuppEquiv_apply (x : FormalSumAlgebra R μ) : toFinsuppEquiv x = x.toFinsupp := by rfl

@[simp, grind =]
theorem toFinsuppEquiv_symm_apply (f : G →₀ R) :
    (toFinsuppEquiv (R := R) (μ := μ)).symm f = ofFinsupp f := by rfl

/-- The unit basis element `1 · g` in `FormalSumAlgebra R μ`. -/
@[expose] noncomputable def single (g : G) : FormalSumAlgebra R μ :=
  ⟨Finsupp.single g 1⟩

lemma single_def (g : G) : single (R := R) (μ := μ) g = ⟨Finsupp.single g 1⟩ := rfl

@[simp, grind =]
theorem toFinsupp_single (g : G) :
    (single (R := R) (μ := μ) g).toFinsupp = Finsupp.single g 1 := rfl

@[simp, grind =]
theorem coeff_single_self (g : G) : (single (R := R) (μ := μ) g).coeff g = 1 :=
  Finsupp.single_eq_same

/-- Coordinate formula for `single g` at `h` under decidable equality on `G`. -/
@[simp, grind =]
theorem coeff_single [DecidableEq G] (g h : G) :
    (single (R := R) (μ := μ) g).coeff h = if g = h then 1 else 0 :=
  Finsupp.single_apply

theorem coeff_single_of_ne {g h : G} (hne : g ≠ h) :
    (single (R := R) (μ := μ) g).coeff h = 0 :=
  Finsupp.single_eq_of_ne hne.symm

/-- Finite support of an element of `FormalSumAlgebra R μ`. -/
@[expose] def support (x : FormalSumAlgebra R μ) : Finset G :=
  x.toFinsupp.support

lemma support_def (x : FormalSumAlgebra R μ) : x.support = x.toFinsupp.support := rfl

@[simp, grind =]
theorem mem_support_iff {x : FormalSumAlgebra R μ} {g : G} :
    g ∈ x.support ↔ x.coeff g ≠ 0 :=
  Finsupp.mem_support_iff

/-- Pointwise `AddCommMonoid` structure on `FormalSumAlgebra R μ`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (FormalSumAlgebra R μ) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc x y z := toFinsupp_injective (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := toFinsupp_injective (zero_add x.toFinsupp)
  add_zero x := toFinsupp_injective (add_zero x.toFinsupp)
  nsmul_zero x := toFinsupp_injective (zero_smul ℕ x.toFinsupp)
  nsmul_succ n x := toFinsupp_injective (succ_nsmul x.toFinsupp n)
  add_comm x y := toFinsupp_injective (add_comm x.toFinsupp y.toFinsupp)

@[simp, grind =]
theorem toFinsupp_zero : (0 : FormalSumAlgebra R μ).toFinsupp = 0 := rfl

@[simp, grind =]
theorem toFinsupp_add (x y : FormalSumAlgebra R μ) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp, grind =]
theorem toFinsupp_nsmul (n : ℕ) (x : FormalSumAlgebra R μ) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

@[simp, grind =]
theorem ofFinsupp_zero : ofFinsupp (μ := μ) (0 : G →₀ R) = 0 := rfl

@[simp, grind =]
theorem ofFinsupp_add (f₁ f₂ : G →₀ R) :
    ofFinsupp (μ := μ) (f₁ + f₂) = ofFinsupp f₁ + ofFinsupp f₂ := rfl

@[simp, grind =]
theorem coeff_zero (g : G) : (0 : FormalSumAlgebra R μ).coeff g = 0 := rfl

@[simp, grind =]
theorem coeff_add (x y : FormalSumAlgebra R μ) (g : G) :
    (x + y).coeff g = x.coeff g + y.coeff g := rfl

@[simp, grind =]
theorem coeff_nsmul (n : ℕ) (x : FormalSumAlgebra R μ) (g : G) :
    (n • x).coeff g = n • x.coeff g := rfl

@[simp, grind =]
theorem toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → FormalSumAlgebra R μ) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → FormalSumAlgebra R μ) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Left `R`-module structure on `FormalSumAlgebra R μ` given by coordinatewise scaling. -/
noncomputable instance instModule : Module R (FormalSumAlgebra R μ) where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul x := toFinsupp_injective (one_smul R x.toFinsupp)
  mul_smul r s x := toFinsupp_injective (mul_smul r s x.toFinsupp)
  smul_zero r := toFinsupp_injective (smul_zero r)
  smul_add r x y := toFinsupp_injective (smul_add r x.toFinsupp y.toFinsupp)
  add_smul r s x := toFinsupp_injective (add_smul r s x.toFinsupp)
  zero_smul x := toFinsupp_injective (zero_smul R x.toFinsupp)

@[simp, grind =]
theorem toFinsupp_smul (r : R) (x : FormalSumAlgebra R μ) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

@[simp, grind =]
theorem ofFinsupp_smul (r : R) (f : G →₀ R) :
    ofFinsupp (μ := μ) (r • f) = r • ofFinsupp f := rfl

@[simp, grind =]
theorem coeff_smul (r : R) (x : FormalSumAlgebra R μ) (g : G) :
    (r • x).coeff g = r * x.coeff g := rfl

/-- Canonical basis expansion `x = x.toFinsupp.sum (fun g c ↦ c • single g)`. -/
theorem finsupp_sum_smul_single (x : FormalSumAlgebra R μ) :
    x.toFinsupp.sum (fun g c ↦ c • single (R := R) (μ := μ) g) = x := by
  apply toFinsupp_injective
  rw [Finsupp.sum, toFinsupp_sum]
  simp_rw [toFinsupp_smul, toFinsupp_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact x.toFinsupp.sum_single

/-- Canonical finite-support expansion `∑ g ∈ x.support, x.coeff g • single g = x`. -/
@[simp, grind =]
theorem sum_support_smul_single (x : FormalSumAlgebra R μ) :
    ∑ g ∈ x.support, x.coeff g • single (R := R) (μ := μ) g = x :=
  finsupp_sum_smul_single x

/-- Bilinear convolution multiplication on `FormalSumAlgebra R μ` extending `single g * single h =
ofFinsupp (μ g h)`. -/
noncomputable instance instMul : Mul (FormalSumAlgebra R μ) where
  mul x y :=
    ⟨x.toFinsupp.sum fun g sg ↦ y.toFinsupp.sum fun h th ↦ (sg * th) • μ g h⟩

theorem mul_def (x y : FormalSumAlgebra R μ) :
    x * y = ⟨x.toFinsupp.sum fun g sg ↦ y.toFinsupp.sum fun h th ↦ (sg * th) • μ g h⟩ := rfl

@[simp, grind =]
theorem toFinsupp_mul (x y : FormalSumAlgebra R μ) :
    (x * y).toFinsupp =
      x.toFinsupp.sum fun g sg ↦ y.toFinsupp.sum fun h th ↦ (sg * th) • μ g h := rfl

@[simp, grind =]
theorem coeff_mul (x y : FormalSumAlgebra R μ) (k : G) :
    (x * y).coeff k =
      x.toFinsupp.sum fun g sg ↦ y.toFinsupp.sum fun h th ↦ sg * th * (μ g h) k := by
  rw [coeff_def, toFinsupp_mul, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  rw [Finsupp.sum_apply]
  rfl

/-- Multiplying two basis elements `single g` and `single h` produces `ofFinsupp (μ g h)`. -/
@[simp, grind =]
theorem single_mul_single (g h : G) :
    single (R := R) (μ := μ) g * single h = ofFinsupp (μ g h) := by
  apply ext_coeff
  intro k
  rw [coeff_mul, toFinsupp_single, toFinsupp_single]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

/-- `FormalSumAlgebra R μ` is a `NonUnitalNonAssocSemiring` for any kernel `μ`. -/
noncomputable instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (FormalSumAlgebra R μ) where
  __ := instAddCommMonoid
  __ := instMul
  left_distrib x y₁ y₂ := by
    apply toFinsupp_injective
    rw [toFinsupp_mul, toFinsupp_add, toFinsupp_add, toFinsupp_mul, toFinsupp_mul,
      ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun g _ ↦ ?_
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ t₁ t₂ ↦ ?_
    rw [mul_add, add_smul]
  right_distrib x₁ x₂ y := by
    apply toFinsupp_injective
    rw [toFinsupp_mul, toFinsupp_add, toFinsupp_add, toFinsupp_mul, toFinsupp_mul]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ s₁ s₂ ↦ ?_
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [add_mul, add_smul]
  zero_mul y := toFinsupp_injective (by simp)
  mul_zero x := toFinsupp_injective (by simp)

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` in `FormalSumAlgebra R μ`. -/
theorem smul_mul_assoc (r : R) (x y : FormalSumAlgebra R μ) :
    (r • x) * y = r • (x * y) := by
  apply toFinsupp_injective
  rw [toFinsupp_mul, toFinsupp_smul, toFinsupp_smul, toFinsupp_mul, Finsupp.smul_sum]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  refine Finsupp.sum_congr fun _ _ ↦ ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ ↦ ?_
  rw [smul_eq_mul, mul_assoc, mul_smul]

instance instIsScalarTower :
    IsScalarTower R (FormalSumAlgebra R μ) (FormalSumAlgebra R μ) where
  smul_assoc := smul_mul_assoc

/-- Left linearity of multiplication over `Finsupp.sum`. -/
theorem finsupp_sum_mul {α M : Type*} [Zero M] (f : α →₀ M)
    (φ : α → M → FormalSumAlgebra R μ) (y : FormalSumAlgebra R μ) :
    f.sum φ * y = f.sum (fun a m ↦ φ a m * y) := by
  rw [Finsupp.sum, Finset.sum_mul, Finsupp.sum]

/-- Right linearity of multiplication over `Finsupp.sum`. -/
theorem mul_finsupp_sum {α M : Type*} [Zero M] (x : FormalSumAlgebra R μ) (f : α →₀ M)
    (φ : α → M → FormalSumAlgebra R μ) :
    x * f.sum φ = f.sum (fun a m ↦ x * φ a m) := by
  rw [Finsupp.sum, Finset.mul_sum, Finsupp.sum]

end Semiring

section Ring

variable {R G : Type*} [Ring R] {μ : G → G → (G →₀ R)}

/-- Pointwise `AddCommGroup` structure on `FormalSumAlgebra R μ` when `R` is a ring. -/
noncomputable instance instAddCommGroup : AddCommGroup (FormalSumAlgebra R μ) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  sub_eq_add_neg x y := toFinsupp_injective (sub_eq_add_neg x.toFinsupp y.toFinsupp)
  zsmul_zero' x := toFinsupp_injective (zero_smul ℤ x.toFinsupp)
  zsmul_succ' n x := toFinsupp_injective (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := toFinsupp_injective (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := toFinsupp_injective (neg_add_cancel x.toFinsupp)

@[simp, grind =]
theorem toFinsupp_neg (x : FormalSumAlgebra R μ) : (-x).toFinsupp = -x.toFinsupp := rfl

@[simp, grind =]
theorem toFinsupp_sub (x y : FormalSumAlgebra R μ) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp, grind =]
theorem toFinsupp_zsmul (z : ℤ) (x : FormalSumAlgebra R μ) :
    (z • x).toFinsupp = z • x.toFinsupp := rfl

@[simp, grind =]
theorem coeff_neg (x : FormalSumAlgebra R μ) (g : G) : (-x).coeff g = -x.coeff g := rfl

@[simp, grind =]
theorem coeff_sub (x y : FormalSumAlgebra R μ) (g : G) :
    (x - y).coeff g = x.coeff g - y.coeff g := rfl

@[simp, grind =]
theorem coeff_zsmul (z : ℤ) (x : FormalSumAlgebra R μ) (g : G) :
    (z • x).coeff g = z • x.coeff g := rfl

/-- `FormalSumAlgebra R μ` is a `NonUnitalNonAssocRing` when `R` is a ring. -/
noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (FormalSumAlgebra R μ) where
  __ := instNonUnitalNonAssocSemiring
  __ := instAddCommGroup

end Ring

section CommSemiring

variable {R G : Type*} [CommSemiring R] {μ : G → G → (G →₀ R)}

/-- Right scalar compatibility `x * (r • y) = r • (x * y)` over a commutative semiring `R`. -/
theorem mul_smul_comm (r : R) (x y : FormalSumAlgebra R μ) :
    x * (r • y) = r • (x * y) := by
  apply toFinsupp_injective
  rw [toFinsupp_mul, toFinsupp_smul, toFinsupp_smul, toFinsupp_mul, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ ↦ ?_
  rw [smul_eq_mul, mul_left_comm, mul_smul]

instance instSMulCommClass :
    SMulCommClass R (FormalSumAlgebra R μ) (FormalSumAlgebra R μ) where
  smul_comm r x y := (mul_smul_comm r x y).symm

/-- Coordinate formula for `(single g * single h) * single i`. -/
theorem coeff_single_mul_single_mul_single (g h i k : G) :
    ((single (R := R) (μ := μ) g * single h) * single i).coeff k =
      (μ g h).sum (fun j c ↦ c * (μ j i) k) := by
  rw [single_mul_single, coeff_mul, toFinsupp_ofFinsupp, toFinsupp_single]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  rw [Finsupp.sum_single_index (by simp), mul_one]

/-- Coordinate formula for `single g * (single h * single i)` when `μ` is symmetric. -/
theorem coeff_single_mul_single_mul_single_right
    (hcomm : ∀ g h : G, μ g h = μ h g) (g h i k : G) :
    (single (R := R) (μ := μ) g * (single h * single i)).coeff k =
      (μ h i).sum (fun j c ↦ c * (μ j g) k) := by
  rw [single_mul_single, coeff_mul, toFinsupp_single, toFinsupp_ofFinsupp]
  rw [Finsupp.sum_single_index (by simp)]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  rw [one_mul, hcomm g j]

/-- When `μ` is symmetric, basis-triple associativity `(single g * single h) * single i =
single g * (single h * single i)` holds for all `g, h, i` if and only if the four-index sum
identity holds for all `g, h, i, k`. -/
theorem single_mul_assoc_iff_assoc_sum (hcomm : ∀ g h : G, μ g h = μ h g) :
    (∀ g h i : G,
      (single (R := R) (μ := μ) g * single h) * single i =
        single g * (single h * single i)) ↔
    ∀ g h i k : G,
      (μ g h).sum (fun j c ↦ c * (μ j i) k) = (μ h i).sum (fun j c ↦ c * (μ j g) k) := by
  refine ⟨fun H g h i k ↦ ?_, fun H g h i ↦ ext_coeff fun k ↦ ?_⟩
  · rw [← coeff_single_mul_single_mul_single, ← coeff_single_mul_single_mul_single_right hcomm,
      H g h i]
  · rw [coeff_single_mul_single_mul_single, coeff_single_mul_single_mul_single_right hcomm,
      H g h i k]

/-- Equivalence between basis-triple associativity and the `∑ᶠ` four-index identity when `μ` is
symmetric. -/
theorem single_mul_assoc_iff_finsum_eq (hcomm : ∀ g h : G, μ g h = μ h g) :
    (∀ g h i : G,
      (single (R := R) (μ := μ) g * single h) * single i =
        single g * (single h * single i)) ↔
    ∀ g h i k : G, (∑ᶠ j : G, (μ g h) j * (μ j i) k) = ∑ᶠ j : G, (μ h i) j * (μ j g) k :=
  (single_mul_assoc_iff_assoc_sum hcomm).trans (assoc_sum_iff_finsum_eq μ)

/-- If `μ e g = Finsupp.single g 1` for all `g`, then `single e` is a left identity on
`FormalSumAlgebra R μ`. -/
theorem single_mul_eq_self_of_forall_mul {e : G}
    (he : ∀ g : G, μ e g = Finsupp.single g 1) (x : FormalSumAlgebra R μ) :
    single (R := R) (μ := μ) e * x = x := by
  conv_lhs => rw [← finsupp_sum_smul_single x]
  rw [mul_finsupp_sum]
  conv_rhs => rw [← finsupp_sum_smul_single x]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  rw [mul_smul_comm, single_mul_single, he g]
  rfl

/-- Under `IsCommFormalSumKernel μ`, `FormalSumAlgebra R μ` is a commutative semiring. -/
noncomputable instance instCommSemiring [IsCommFormalSumKernel μ] :
    CommSemiring (FormalSumAlgebra R μ) where
  __ := instNonUnitalNonAssocSemiring
  one := single (IsCommFormalSumKernel.exists_id (μ := μ)).choose
  mul_assoc x y z := by
    have hbasis : ∀ g h i : G,
        (single (R := R) (μ := μ) g * single h) * single i = single g * (single h * single i) :=
      (single_mul_assoc_iff_assoc_sum (IsCommFormalSumKernel.comm (μ := μ))).mpr
        (IsCommFormalSumKernel.assoc_sum (μ := μ))
    conv_lhs => rw [← finsupp_sum_smul_single x]
    conv_rhs => rw [← finsupp_sum_smul_single x]
    rw [finsupp_sum_mul, finsupp_sum_mul, finsupp_sum_mul]
    refine Finsupp.sum_congr fun g _ ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    congr 1
    conv_lhs => rw [← finsupp_sum_smul_single y]
    conv_rhs => rw [← finsupp_sum_smul_single y]
    rw [mul_finsupp_sum, finsupp_sum_mul, finsupp_sum_mul, mul_finsupp_sum]
    refine Finsupp.sum_congr fun h _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    congr 1
    conv_lhs => rw [← finsupp_sum_smul_single z]
    conv_rhs => rw [← finsupp_sum_smul_single z]
    rw [mul_finsupp_sum, mul_finsupp_sum, mul_finsupp_sum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, hbasis g h i]
  mul_comm x y := by
    apply toFinsupp_injective
    rw [toFinsupp_mul, toFinsupp_mul, Finsupp.sum_comm]
    refine Finsupp.sum_congr fun h _ ↦ Finsupp.sum_congr fun g _ ↦ ?_
    rw [mul_comm, IsCommFormalSumKernel.comm (μ := μ) g h]
  one_mul := single_mul_eq_self_of_forall_mul fun g ↦
    ((IsCommFormalSumKernel.exists_id (μ := μ)).choose_spec g).1
  mul_one x := by
    have hcomm :
        x * single (R := R) (μ := μ) (IsCommFormalSumKernel.exists_id (μ := μ)).choose =
          single (IsCommFormalSumKernel.exists_id (μ := μ)).choose * x := by
      apply toFinsupp_injective
      rw [toFinsupp_mul, toFinsupp_mul, Finsupp.sum_comm]
      refine Finsupp.sum_congr fun h _ ↦ Finsupp.sum_congr fun g _ ↦ ?_
      rw [mul_comm, IsCommFormalSumKernel.comm (μ := μ) g h]
    exact hcomm.trans (single_mul_eq_self_of_forall_mul
      (fun g ↦ ((IsCommFormalSumKernel.exists_id (μ := μ)).choose_spec g).1) x)

/-- Every basis index `e : G` satisfying `∀ g, μ e g = Finsupp.single g 1` gives `single e = 1`
in `FormalSumAlgebra R μ` (unconditionally, including when `Subsingleton R`). -/
theorem single_eq_one_of_forall_mul [IsCommFormalSumKernel μ] {e : G}
    (he : ∀ g : G, μ e g = Finsupp.single g 1) :
    single (R := R) (μ := μ) e = 1 := by
  rw [← mul_one (single (R := R) (μ := μ) e), single_mul_eq_self_of_forall_mul he]

/-- Canonical `R`-algebra structure on `FormalSumAlgebra R μ` under `IsCommFormalSumKernel μ`. -/
noncomputable instance instAlgebra [IsCommFormalSumKernel μ] :
    Algebra R (FormalSumAlgebra R μ) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

end CommSemiring

section CommRing

variable {R G : Type*} [CommRing R] {μ : G → G → (G →₀ R)} [IsCommFormalSumKernel μ]

/-- Under `IsCommFormalSumKernel μ`, `FormalSumAlgebra R μ` is a commutative ring whenever `R` is
a commutative ring. -/
noncomputable instance instCommRing : CommRing (FormalSumAlgebra R μ) where
  __ := instCommSemiring
  __ := instAddCommGroup

end CommRing

end FormalSumAlgebra

/-! ### Specialization to commutative monoid algebras -/

section MonoidAlgebra

/-- The formal sum multiplication kernel `(g, h) ↦ Finsupp.single (g * h) 1` associated with a
multiplicative carrier `G`. -/
@[expose] noncomputable def monoidFormalSumKernel (R G : Type*) [Semiring R] [Mul G] :
    G → G → (G →₀ R) :=
  fun g h ↦ Finsupp.single (g * h) 1

lemma monoidFormalSumKernel_def (R G : Type*) [Semiring R] [Mul G] :
    monoidFormalSumKernel R G = fun g h ↦ Finsupp.single (g * h) 1 := rfl

@[simp, grind =]
theorem monoidFormalSumKernel_apply (R G : Type*) [Semiring R] [Mul G] (g h : G) :
    monoidFormalSumKernel R G g h = Finsupp.single (g * h) 1 := rfl

/-- For any commutative monoid `G` and commutative semiring `R`, `monoidFormalSumKernel R G`
satisfies `IsCommFormalSumKernel`. -/
instance instIsCommFormalSumKernelMonoid (R G : Type*) [CommSemiring R] [CommMonoid G] :
    IsCommFormalSumKernel (monoidFormalSumKernel R G) where
  comm g h := by simp [mul_comm]
  exists_id := ⟨1, fun g ↦ by simp⟩
  assoc_sum g h i k := by
    simp only [monoidFormalSumKernel_apply]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      mul_assoc, mul_comm g (h * i)]

/-- Canonical ring isomorphism between `FormalSumAlgebra R (monoidFormalSumKernel R G)` and
`MonoidAlgebra R G` for any commutative monoid `G` and commutative semiring `R`. -/
noncomputable def formalSumAlgebraEquivMonoidAlgebra (R G : Type*) [CommSemiring R]
    [CommMonoid G] :
    FormalSumAlgebra R (monoidFormalSumKernel R G) ≃+* MonoidAlgebra R G where
  toFun x := MonoidAlgebra.ofCoeff x.toFinsupp
  invFun y := ⟨y.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply MonoidAlgebra.coeff_inj.mp
    change x.toFinsupp.sum (fun g sg ↦ y.toFinsupp.sum fun h th ↦
        (sg * th) • monoidFormalSumKernel R G g h) =
      (MonoidAlgebra.ofCoeff x.toFinsupp * MonoidAlgebra.ofCoeff y.toFinsupp).coeff
    rw [MonoidAlgebra.mul_def]
    simp only [monoidFormalSumKernel_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact ((map_finsuppSum MonoidAlgebra.coeffAddEquiv x.toFinsupp _).trans
      (Finsupp.sum_congr fun _ _ ↦ map_finsuppSum MonoidAlgebra.coeffAddEquiv y.toFinsupp _)).symm

lemma formalSumAlgebraEquivMonoidAlgebra_def (R G : Type*) [CommSemiring R] [CommMonoid G]
    (x : FormalSumAlgebra R (monoidFormalSumKernel R G)) :
    formalSumAlgebraEquivMonoidAlgebra R G x = MonoidAlgebra.ofCoeff x.toFinsupp := by rfl

@[simp, grind =]
theorem coeff_formalSumAlgebraEquivMonoidAlgebra (R G : Type*) [CommSemiring R] [CommMonoid G]
    (x : FormalSumAlgebra R (monoidFormalSumKernel R G)) :
    (formalSumAlgebraEquivMonoidAlgebra R G x).coeff = x.toFinsupp := by rfl

@[simp, grind =]
theorem toFinsupp_formalSumAlgebraEquivMonoidAlgebra_symm (R G : Type*) [CommSemiring R]
    [CommMonoid G] (y : MonoidAlgebra R G) :
    ((formalSumAlgebraEquivMonoidAlgebra R G).symm y).toFinsupp = y.coeff := by rfl

@[simp, grind =]
theorem formalSumAlgebraEquivMonoidAlgebra_single (R G : Type*) [CommSemiring R] [CommMonoid G]
    (g : G) :
    formalSumAlgebraEquivMonoidAlgebra R G (FormalSumAlgebra.single g) =
      MonoidAlgebra.single g 1 := by rfl

end MonoidAlgebra

/-! ### Scalar base change from `ℕ`-valued kernels -/

section NatBaseChange

/-- Pushforward of an `ℕ`-valued multiplication kernel `μ₀ : G → G → (G →₀ ℕ)` to any commutative
semiring `R` along `Nat.castRingHom R`. -/
@[expose] noncomputable def mapNatKernel (R : Type*) {G : Type*} [CommSemiring R]
    (μ₀ : G → G → (G →₀ ℕ)) : G → G → (G →₀ R) :=
  fun g h ↦ (μ₀ g h).mapRange (Nat.castRingHom R) (map_zero _)

lemma mapNatKernel_def (R : Type*) {G : Type*} [CommSemiring R] (μ₀ : G → G → (G →₀ ℕ))
    (g h : G) :
    mapNatKernel R μ₀ g h = (μ₀ g h).mapRange (Nat.castRingHom R) (map_zero _) := rfl

@[simp, grind =]
theorem mapNatKernel_apply_apply (R : Type*) {G : Type*} [CommSemiring R]
    (μ₀ : G → G → (G →₀ ℕ)) (g h k : G) :
    mapNatKernel R μ₀ g h k = (μ₀ g h k : R) := by
  rw [mapNatKernel_def, Finsupp.mapRange_apply, eq_natCast]

/-- Pushing an `ℕ`-valued commutative formal sum kernel `μ₀` along `Nat.castRingHom R` yields a
commutative formal sum kernel over `R`. -/
instance instIsCommFormalSumKernelMapNat (R : Type*) {G : Type*} [CommSemiring R]
    (μ₀ : G → G → (G →₀ ℕ)) [IsCommFormalSumKernel μ₀] :
    IsCommFormalSumKernel (mapNatKernel R μ₀) where
  comm g h := by
    simp only [mapNatKernel_def, IsCommFormalSumKernel.comm (μ := μ₀) g h]
  exists_id := by
    obtain ⟨e, he⟩ := IsCommFormalSumKernel.exists_id (μ := μ₀)
    refine ⟨e, fun g ↦ ?_⟩
    simp only [mapNatKernel_def, (he g).1, (he g).2, Finsupp.mapRange_single, map_one, and_self]
  assoc_sum g h i k := by
    have hassoc := congrArg (Nat.cast : ℕ → R) (IsCommFormalSumKernel.assoc_sum (μ := μ₀) g h i k)
    simp only [mapNatKernel_def, Finsupp.mapRange_apply]
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp),
      Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp only [Finsupp.sum, eq_natCast] at hassoc ⊢
    push_cast at hassoc
    exact hassoc

/-- Canonical semiring homomorphism `ℕ[G; μ₀] →+* R[G; mapNatKernel R μ₀]` induced by
`Nat.castRingHom R`. -/
noncomputable def castNatFormalSumHom (R : Type*) {G : Type*} [CommSemiring R]
    (μ₀ : G → G → (G →₀ ℕ)) [IsCommFormalSumKernel μ₀] :
    FormalSumAlgebra ℕ μ₀ →+* FormalSumAlgebra R (mapNatKernel R μ₀) where
  toFun x := ⟨x.toFinsupp.mapRange (Nat.castRingHom R) (map_zero _)⟩
  map_one' := by
    obtain ⟨e, he⟩ := IsCommFormalSumKernel.exists_id (μ := μ₀)
    have he₀ : (1 : FormalSumAlgebra ℕ μ₀) = FormalSumAlgebra.single e :=
      (FormalSumAlgebra.single_eq_one_of_forall_mul fun g ↦ (he g).1).symm
    have heR : (1 : FormalSumAlgebra R (mapNatKernel R μ₀)) = FormalSumAlgebra.single e := by
      symm
      refine FormalSumAlgebra.single_eq_one_of_forall_mul fun g ↦ ?_
      simp [mapNatKernel_def, (he g).1]
    rw [he₀, heR]
    apply FormalSumAlgebra.toFinsupp_injective
    simp
  map_mul' x y := by
    apply FormalSumAlgebra.ext_coeff
    intro k
    change (x * y).toFinsupp.mapRange (Nat.castRingHom R) (map_zero _) k =
      (FormalSumAlgebra.ofFinsupp (x.toFinsupp.mapRange (Nat.castRingHom R) (map_zero _)) *
        FormalSumAlgebra.ofFinsupp (y.toFinsupp.mapRange (Nat.castRingHom R) (map_zero _))).coeff k
    rw [Finsupp.mapRange_apply, ← FormalSumAlgebra.coeff_def, FormalSumAlgebra.coeff_mul,
      FormalSumAlgebra.coeff_mul, FormalSumAlgebra.toFinsupp_ofFinsupp,
      FormalSumAlgebra.toFinsupp_ofFinsupp]
    have hrhs :
        (x.toFinsupp.mapRange (Nat.castRingHom R) (map_zero _)).sum
          (fun g sg ↦ (y.toFinsupp.mapRange (Nat.castRingHom R) (map_zero _)).sum
            fun h th ↦ sg * th * mapNatKernel R μ₀ g h k) =
        x.toFinsupp.sum (fun g sg ↦ y.toFinsupp.sum
          fun h th ↦ (sg : R) * (th : R) * (μ₀ g h k : R)) := by
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      refine Finsupp.sum_congr fun g _ ↦ ?_
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      refine Finsupp.sum_congr fun h _ ↦ ?_
      simp [mapNatKernel_apply_apply]
    rw [hrhs]
    simp only [Finsupp.sum, eq_natCast]
    push_cast
    rfl
  map_zero' := FormalSumAlgebra.toFinsupp_injective (by simp)
  map_add' x y := FormalSumAlgebra.ext_coeff fun g ↦ by
    change (x.toFinsupp + y.toFinsupp).mapRange (Nat.castRingHom R) (map_zero _) g = _
    simp [FormalSumAlgebra.coeff_def]

lemma castNatFormalSumHom_def (R : Type*) {G : Type*} [CommSemiring R]
    (μ₀ : G → G → (G →₀ ℕ)) [IsCommFormalSumKernel μ₀] (x : FormalSumAlgebra ℕ μ₀) :
    (castNatFormalSumHom R μ₀ x).toFinsupp =
      x.toFinsupp.mapRange (Nat.castRingHom R) (map_zero _) := by rfl

@[simp, grind =]
theorem coeff_castNatFormalSumHom (R : Type*) {G : Type*} [CommSemiring R]
    (μ₀ : G → G → (G →₀ ℕ)) [IsCommFormalSumKernel μ₀] (x : FormalSumAlgebra ℕ μ₀) (g : G) :
    (castNatFormalSumHom R μ₀ x).coeff g = (x.coeff g : R) := by
  rw [FormalSumAlgebra.coeff_def, castNatFormalSumHom_def, Finsupp.mapRange_apply, eq_natCast,
    FormalSumAlgebra.coeff_def]

@[simp, grind =]
theorem castNatFormalSumHom_single (R : Type*) {G : Type*} [CommSemiring R]
    (μ₀ : G → G → (G →₀ ℕ)) [IsCommFormalSumKernel μ₀] (g : G) :
    castNatFormalSumHom R μ₀ (FormalSumAlgebra.single g) = FormalSumAlgebra.single g := by
  apply FormalSumAlgebra.toFinsupp_injective
  rw [castNatFormalSumHom_def, FormalSumAlgebra.toFinsupp_single,
    FormalSumAlgebra.toFinsupp_single, Finsupp.mapRange_single, map_one]

end NatBaseChange

end PaperLib.FormalSum
