module

public import PaperLib.Combinatorics.DoubleSchubert.CauchyMolevSagan
public import Mathlib.RingTheory.Localization.Basic

/-!
# Formal Group Subtraction and Localized Grothendieck Coefficient Algebras

Multiplicative formal group subtraction $x \ominus_\beta y = (x - y)(1 + \beta y)^{-1}$ and the
localized equivariant coefficient algebras and polynomial rings underlying double Grothendieck
polynomials and their trivariate equivariant structure constants over an arbitrary commutative ring
$R$:

* **Multiplicative formal group subtraction**: `fglSub` ($x \ominus_\beta y$), clearing-denominator
  and uniqueness characterizations, ring-homomorphism functoriality `map_fglSub`, cancellation laws
  `fglSub_fglSub_right` and `fglSub_fglSub_left`, and inversion symmetry `fglSub_swap`.
* **Localized Grothendieck coefficient and polynomial algebras**: `DoubleGrothSingleCoeff R`
  ($\mathcal{A}_R = M_t^{-1} R[\beta][t]$) and `DoubleGrothSinglePoly R` ($\mathcal{A}_R[x]$) with
  `xSubTSingle` ($x_i \ominus_\beta t_j$) and `tSubTSingle` ($t_i \ominus_\beta t_j$), together
  with `DoubleGrothCoeff R` ($\mathcal{B}_R = M_{t, y}^{-1} R[\beta][t; y]$) and `DoubleGrothPoly R`
  ($\mathcal{B}_R[x]$) with `tSubY` ($t_j \ominus_\beta y_i$), `xSubTGroth`, and `xSubYGroth`.
* **Non-zero-divisor regularity and localization injectivity**: inclusion of `grothSingleSubmonoid`
  and `grothDoubleSubmonoid` in `nonZeroDivisors`, injectivity of localization maps, `Nontrivial`
  instances, and regularity of $t_i - t_j$, $y_i - y_j$, and $t_i \ominus_\beta t_j$ for $i \neq j$.
* **Specializations, inclusions, symmetries, and base change**: $\beta = 0$ specializations
  `betaZeroSingleHom`, `betaZeroSinglePolyHom`, `betaZeroCoeffHom`, `betaZeroPolyHom`, inclusions
  `inlSingleHom`, `inrSingleHom` and symmetry `swapTYEquiv`, retractions `yEqTHom`, `yZeroHom`,
  `tZeroSingleHom`, evaluations `evalPermSingleHom`, `evalDiagSingleHom`, `evalDiagPolyHom`,
  multiplicative specializations `kzjSingleCoeffHom`, `kzjSinglePolyHom`, and base change
  `mapSingleCoeff`, `mapDoubleCoeff`.

## Main declarations

* `fglSub`, `eq_fglSub_iff`, `map_fglSub`, `one_add_beta_mul_fglSub`,
  `isUnit_one_add_beta_mul_fglSub`, `fglSub_fglSub_right`, `fglSub_swap`, `fglSub_fglSub_left`.
* `GrothBase`, `GrothSinglePreCoeff`, `grothSingleSubmonoid`, `DoubleGrothSingleCoeff`,
  `DoubleGrothSinglePoly`, `xSubTSingle`, `tSubTSingle`, `GrothDoublePreCoeff`,
  `grothDoubleSubmonoid`, `DoubleGrothCoeff`, `DoubleGrothPoly`, `tSubY`, `xSubTGroth`,
  `xSubYGroth`.
* `grothSingleSubmonoid_le_nonZeroDivisors`, `grothDoubleSubmonoid_le_nonZeroDivisors`,
  `algebraMap_grothSingle_injective`, `algebraMap_grothDouble_injective`, `isRegular_tSingle_sub`,
  `isRegular_tCoeff_sub`, `isRegular_yCoeff_sub`, `isRegular_tSubTSingle`.
* `betaZeroSingleHom`, `betaZeroSinglePolyHom`, `betaZeroCoeffHom`, `betaZeroPolyHom`,
  `inlSingleHom`, `inrSingleHom`, `swapTYEquiv`, `yEqTHom`, `yZeroHom`, `tZeroSingleHom`,
  `evalPermSingleHom`, `evalDiagSingleHom`, `evalDiagPolyHom`, `kzjSingleCoeffHom`,
  `kzjSinglePolyHom`, `mapSingleCoeff`, `mapDoubleCoeff`.

## References

* William Fulton and Alain Lascoux, *A Pieri formula in the Grothendieck ring of a flag bundle*,
  Duke Mathematical Journal **76** (1994), no. 3, 711–729,
  DOI: `10.1215/s0012-7094-94-07627-8`.
* Anders Skovsted Buch, *A Littlewood-Richardson rule for the K-theory of Grassmannians*,
  Acta Mathematica **189** (2002), no. 1, 37–78, DOI: `10.1007/bf02392644`.
* Allen Knutson and Ezra Miller, *Gröbner geometry of Schubert polynomials*,
  Annals of Mathematics **161** (2005), no. 3, 1245–1318, DOI: `10.4007/annals.2005.161.1245`.
* Ezra Miller and Bernd Sturmfels, *Combinatorial Commutative Algebra*,
  Springer, 2005, DOI: `10.1007/b138602`.
* David Anderson and William Fulton, *Equivariant Cohomology in Algebraic Geometry*,
  Cambridge University Press, 2023, DOI: `10.1017/9781009349994`.
-/

public section

namespace PaperLib.Combinatorics.DoubleGrothendieck

open Combinatorics.DoubleSchubert

/-! ### Multiplicative formal group subtraction -/

section FormalGroupSub

variable {S : Type*} [CommRing S]

/-- Multiplicative formal group subtraction $x \ominus_\beta y = (x - y)(1 + \beta y)^{-1}$ in a
commutative ring $S$ when $1 + \beta y$ is invertible. -/
@[expose] noncomputable def fglSub (β x y : S) (hu : IsUnit (1 + β * y)) : S := (x - y) * ↑hu.unit⁻¹
lemma fglSub_def (β x y : S) (hu : IsUnit (1 + β * y)) : fglSub β x y hu = (x - y) * ↑hu.unit⁻¹ :=
  rfl

/-- Right clearing-denominator identity $(x \ominus_\beta y)(1 + \beta y) = x - y$. -/
@[simp, grind =] theorem fglSub_mul_one_add (β x y : S) (hu : IsUnit (1 + β * y)) :
    fglSub β x y hu * (1 + β * y) = x - y := by
  rw [fglSub_def, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- Left clearing-denominator identity $(1 + \beta y)(x \ominus_\beta y) = x - y$. -/
@[simp, grind =] theorem one_add_mul_fglSub (β x y : S) (hu : IsUnit (1 + β * y)) :
    (1 + β * y) * fglSub β x y hu = x - y := by rw [mul_comm, fglSub_mul_one_add]

/-- Uniqueness characterization of `fglSub` by clearing the unit factor $1 + \beta y$. -/
theorem eq_fglSub_iff {β x y z : S} (hu : IsUnit (1 + β * y)) :
    z = fglSub β x y hu ↔ z * (1 + β * y) = x - y :=
  ⟨fun h ↦ h ▸ fglSub_mul_one_add β x y hu,
    fun hz ↦ hu.isRegular.right (by beta_reduce; rw [hz, fglSub_mul_one_add])⟩

/-- Formal group addition recovery $x = y + (x \ominus_\beta y) + \beta y (x \ominus_\beta y)$. -/
theorem eq_add_fglSub_add_mul (β x y : S) (hu : IsUnit (1 + β * y)) :
    x = y + fglSub β x y hu + β * y * fglSub β x y hu := by
  linear_combination -(one_add_mul_fglSub β x y hu)

/-- Ring homomorphisms intertwine `fglSub`. -/
theorem map_fglSub {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] (φ : S₁ →+* S₂)
    (β x y : S₁) (hu : IsUnit (1 + β * y)) :
    φ (fglSub β x y hu) =
      fglSub (φ β) (φ x) (φ y) (by simpa only [map_add, map_one, map_mul] using hu.map φ) := by
  rw [eq_fglSub_iff]
  simpa only [map_mul, map_add, map_one, map_sub] using congrArg φ (fglSub_mul_one_add β x y hu)

/-- Self-cancellation $x \ominus_\beta x = 0$. -/
@[simp, grind =] theorem fglSub_self (β x : S) (hu : IsUnit (1 + β * x)) : fglSub β x x hu = 0 := by
  rw [fglSub_def, sub_self, zero_mul]

/-- At $\beta = 0$, formal group subtraction reduces to ordinary subtraction $x - y$. -/
@[simp, grind =] theorem fglSub_zero_beta (x y : S) (hu : IsUnit (1 + 0 * y)) :
    fglSub 0 x y hu = x - y := by symm; rw [eq_fglSub_iff, zero_mul, add_zero, mul_one]

/-- Subtracting $0$ via `fglSub` acts as the identity: $x \ominus_\beta 0 = x$. -/
@[simp, grind =] theorem fglSub_zero_right (β x : S) (hu : IsUnit (1 + β * 0)) :
    fglSub β x 0 hu = x := by symm; rw [eq_fglSub_iff, mul_zero, add_zero, mul_one, sub_zero]

/-- Cleared-denominator law $(1 + \beta(x \ominus_\beta y))(1 + \beta y) = 1 + \beta x$. -/
theorem one_add_beta_mul_fglSub_mul (β x y : S) (hu : IsUnit (1 + β * y)) :
    (1 + β * fglSub β x y hu) * (1 + β * y) = 1 + β * x := by
  calc (1 + β * fglSub β x y hu) * (1 + β * y)
      = (1 + β * y) + β * (fglSub β x y hu * (1 + β * y)) := by ring
    _ = (1 + β * y) + β * (x - y) := by rw [fglSub_mul_one_add]
    _ = 1 + β * x := by ring

/-- Multiplicative factor identity
$1 + \beta(x \ominus_\beta y) = (1 + \beta x)(1 + \beta y)^{-1}$. -/
theorem one_add_beta_mul_fglSub (β x y : S) (hu : IsUnit (1 + β * y)) :
    1 + β * fglSub β x y hu = (1 + β * x) * ↑hu.unit⁻¹ :=
  hu.isRegular.right <| by
    beta_reduce; rw [one_add_beta_mul_fglSub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- Invertibility of $1 + \beta(x \ominus_\beta y)$ when $1 + \beta x$ and $1 + \beta y$ are
units. -/
theorem isUnit_one_add_beta_mul_fglSub {β x y : S} (hx : IsUnit (1 + β * x))
    (hy : IsUnit (1 + β * y)) : IsUnit (1 + β * fglSub β x y hy) := by
  rw [one_add_beta_mul_fglSub]; exact hx.mul (Units.isUnit _)

/-- Common-right-operand difference
$(x \ominus_\beta z) - (y \ominus_\beta z) = (x - y)(1 + \beta z)^{-1}$. -/
theorem fglSub_sub_fglSub (β x y z : S) (hz : IsUnit (1 + β * z)) :
    fglSub β x z hz - fglSub β y z hz = (x - y) * ↑hz.unit⁻¹ := by
  rw [fglSub_def, fglSub_def, ← sub_mul, sub_sub_sub_cancel_right]

/-- Cross-multiplied Demazure difference
$(1 + \beta x_2)(x_1 \ominus_\beta y) - (1 + \beta x_1)(x_2 \ominus_\beta y) = x_1 - x_2$. -/
theorem one_add_mul_fglSub_sub (β x₁ x₂ y : S) (hy : IsUnit (1 + β * y)) :
    (1 + β * x₂) * fglSub β x₁ y hy - (1 + β * x₁) * fglSub β x₂ y hy = x₁ - x₂ :=
  hy.isRegular.right <| by
    beta_reduce
    calc ((1 + β * x₂) * fglSub β x₁ y hy - (1 + β * x₁) * fglSub β x₂ y hy) * (1 + β * y)
        = (1 + β * x₂) * (fglSub β x₁ y hy * (1 + β * y)) -
            (1 + β * x₁) * (fglSub β x₂ y hy * (1 + β * y)) := by ring
      _ = (1 + β * x₂) * (x₁ - y) - (1 + β * x₁) * (x₂ - y) := by
          rw [fglSub_mul_one_add, fglSub_mul_one_add]
      _ = (x₁ - x₂) * (1 + β * y) := by ring

/-- Right translation invariance
$(x \ominus_\beta z) \ominus_\beta (y \ominus_\beta z) = x \ominus_\beta y$. -/
theorem fglSub_fglSub_right (β x y z : S) (hy : IsUnit (1 + β * y)) (hz : IsUnit (1 + β * z)) :
    fglSub β (fglSub β x z hz) (fglSub β y z hz) (isUnit_one_add_beta_mul_fglSub hy hz) =
      fglSub β x y hy := by
  symm
  rw [eq_fglSub_iff, fglSub_sub_fglSub, one_add_beta_mul_fglSub, ← mul_assoc, fglSub_mul_one_add]

/-- Antisymmetry $y \ominus_\beta x = -(x \ominus_\beta y)(1 + \beta(x \ominus_\beta y))^{-1}$. -/
theorem fglSub_swap (β x y : S) (hx : IsUnit (1 + β * x)) (hy : IsUnit (1 + β * y)) :
    fglSub β y x hx = -fglSub β x y hy * ↑(isUnit_one_add_beta_mul_fglSub hx hy).unit⁻¹ :=
  (isUnit_one_add_beta_mul_fglSub hx hy).isRegular.right <| by
    beta_reduce
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one, one_add_beta_mul_fglSub, ← mul_assoc,
      fglSub_mul_one_add, fglSub_def]; ring

/-- Left cancellation
$(t \ominus_\beta y_2) \ominus_\beta (t \ominus_\beta y_1) = y_1 \ominus_\beta y_2$. -/
theorem fglSub_fglSub_left (β t y₁ y₂ : S) (ht : IsUnit (1 + β * t))
    (hy₁ : IsUnit (1 + β * y₁)) (hy₂ : IsUnit (1 + β * y₂)) :
    fglSub β (fglSub β t y₂ hy₂) (fglSub β t y₁ hy₁)
      (isUnit_one_add_beta_mul_fglSub ht hy₁) = fglSub β y₁ y₂ hy₂ := by
  symm; rw [eq_fglSub_iff]; refine (hy₂.mul hy₁).isRegular.right ?_; beta_reduce
  calc fglSub β y₁ y₂ hy₂ * (1 + β * fglSub β t y₁ hy₁) * ((1 + β * y₂) * (1 + β * y₁))
      = (fglSub β y₁ y₂ hy₂ * (1 + β * y₂)) *
          ((1 + β * fglSub β t y₁ hy₁) * (1 + β * y₁)) := by ring
    _ = (y₁ - y₂) * (1 + β * t) := by rw [fglSub_mul_one_add, one_add_beta_mul_fglSub_mul]
    _ = (t - y₂) * (1 + β * y₁) - (t - y₁) * (1 + β * y₂) := by ring
    _ = (fglSub β t y₂ hy₂ * (1 + β * y₂)) * (1 + β * y₁) -
          (fglSub β t y₁ hy₁ * (1 + β * y₁)) * (1 + β * y₂) := by
        rw [fglSub_mul_one_add, fglSub_mul_one_add]
    _ = (fglSub β t y₂ hy₂ - fglSub β t y₁ hy₁) * ((1 + β * y₂) * (1 + β * y₁)) := by ring

end FormalGroupSub

/-! ### Single-parameter and bivariate Grothendieck coefficient algebras and polynomial rings -/

/-- Univariate base polynomial ring $R[\beta]$ in the formal parameter $\beta = X$. -/
abbrev GrothBase (R : Type*) [CommRing R] : Type _ := Polynomial R

/-- Pre-localized single-parameter polynomial ring $R[\beta][t] = R[\beta][t_0, t_1, \dots]$. -/
abbrev GrothSinglePreCoeff (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial ℕ (Polynomial R)

/-- Multiplicative submonoid $M_t \subseteq R[\beta][t]$ generated by
$\{1 + \beta t_j \mid j \in \mathbb{N}\}$. -/
@[expose] noncomputable def grothSingleSubmonoid (R : Type*) [CommRing R] :
    Submonoid (GrothSinglePreCoeff R) :=
  Submonoid.closure (Set.range fun j : ℕ ↦ 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X j)
lemma grothSingleSubmonoid_def (R : Type*) [CommRing R] :
    grothSingleSubmonoid R =
      Submonoid.closure
        (Set.range fun j : ℕ ↦ 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X j) := rfl

/-- Each linear factor $1 + \beta t_j$ belongs to `grothSingleSubmonoid R`. -/
theorem one_add_beta_mul_X_mem_grothSingleSubmonoid {R : Type*} [CommRing R] (j : ℕ) :
    1 + MvPolynomial.C Polynomial.X * MvPolynomial.X j ∈ grothSingleSubmonoid R :=
  Submonoid.subset_closure ⟨j, rfl⟩

/-- Submonoid containment out of `grothSingleSubmonoid R` reduces to checking $1 + \beta t_j$. -/
theorem grothSingleSubmonoid_le_iff {R : Type*} [CommRing R]
    {M : Submonoid (GrothSinglePreCoeff R)} :
    grothSingleSubmonoid R ≤ M ↔
      ∀ j : ℕ, 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X j ∈ M := by
  rw [grothSingleSubmonoid_def, Submonoid.closure_le, Set.range_subset_iff]; rfl

/-- Lifting criterion: a ring homomorphism out of `GrothSinglePreCoeff R` maps every element of
`grothSingleSubmonoid R` to a unit if it maps every generator $1 + \beta t_j$ to a unit. -/
theorem isUnit_map_of_mem_grothSingleSubmonoid {R P : Type*} [CommRing R] [CommSemiring P]
    (g : GrothSinglePreCoeff R →+* P)
    (hg : ∀ j : ℕ,
      IsUnit (g (1 + MvPolynomial.C (Polynomial.X : Polynomial R) * MvPolynomial.X j)))
    (y : grothSingleSubmonoid R) : IsUnit (g y.1) :=
  Submonoid.closure_induction (by rintro _ ⟨j, rfl⟩; exact hg j)
    (by rw [map_one]; exact isUnit_one) (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact hx.mul hy) y.2

/-- Single-parameter Grothendieck coefficient algebra $\mathcal{A}_R = M_t^{-1} R[\beta][t]$. -/
abbrev DoubleGrothSingleCoeff (R : Type*) [CommRing R] : Type _ :=
  Localization (grothSingleSubmonoid R)

/-- Double Grothendieck polynomial ring $\mathcal{A}_R[x] = \mathcal{A}_R[x_0, x_1, \dots]$. -/
abbrev DoubleGrothSinglePoly (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial ℕ (DoubleGrothSingleCoeff R)

section SingleCoeffAndPoly

variable (R : Type*) [CommRing R]

/-- The formal parameter $\beta \in \mathcal{A}_R$. -/
@[expose] noncomputable def betaSingle : DoubleGrothSingleCoeff R :=
  algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R) (MvPolynomial.C Polynomial.X)
lemma betaSingle_def :
    betaSingle R =
      algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)
        (MvPolynomial.C Polynomial.X) := rfl

/-- The equivariant secondary variable $t_j \in \mathcal{A}_R$ ($j \in \mathbb{N}$). -/
@[expose] noncomputable def tSingle (j : ℕ) : DoubleGrothSingleCoeff R :=
  algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R) (MvPolynomial.X j)
lemma tSingle_def (j : ℕ) :
    tSingle R j =
      algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R) (MvPolynomial.X j) := rfl

/-- Primary outer variable $x_i \in \mathcal{A}_R[x]$ ($i \in \mathbb{N}$). -/
@[expose] noncomputable def xSinglePoly (i : ℕ) : DoubleGrothSinglePoly R := MvPolynomial.X i
lemma xSinglePoly_def (i : ℕ) : xSinglePoly R i = MvPolynomial.X i := rfl

/-- Constant-coefficient embedding of $t_j$ into $\mathcal{A}_R[x]$ ($j \in \mathbb{N}$). -/
@[expose] noncomputable def tSinglePoly (j : ℕ) : DoubleGrothSinglePoly R :=
  MvPolynomial.C (tSingle R j)
lemma tSinglePoly_def (j : ℕ) : tSinglePoly R j = MvPolynomial.C (tSingle R j) := rfl

/-- Constant-coefficient embedding of $\beta$ into $\mathcal{A}_R[x]$. -/
@[expose] noncomputable def betaSinglePoly : DoubleGrothSinglePoly R :=
  MvPolynomial.C (betaSingle R)
lemma betaSinglePoly_def : betaSinglePoly R = MvPolynomial.C (betaSingle R) := rfl

/-- Every factor $1 + \beta t_j$ is a unit in $\mathcal{A}_R$. -/
theorem isUnit_one_add_beta_mul_tSingle (j : ℕ) : IsUnit (1 + betaSingle R * tSingle R j) := by
  have heq : 1 + betaSingle R * tSingle R j =
      algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)
        (1 + MvPolynomial.C Polynomial.X * MvPolynomial.X j) := by
    simp [betaSingle_def, tSingle_def]
  rw [heq]
  exact IsLocalization.map_units (DoubleGrothSingleCoeff R)
    ⟨_, one_add_beta_mul_X_mem_grothSingleSubmonoid j⟩

/-- Every factor $1 + \beta t_j$ is a unit in $\mathcal{A}_R[x]$. -/
theorem isUnit_one_add_beta_mul_tSinglePoly (j : ℕ) :
    IsUnit (1 + betaSinglePoly R * tSinglePoly R j) := by
  simpa only [betaSinglePoly_def, tSinglePoly_def, map_add, map_one, map_mul] using
    (isUnit_one_add_beta_mul_tSingle R j).map MvPolynomial.C

/-- Formal group difference $x_i \ominus_\beta t_j \in \mathcal{A}_R[x]$. -/
@[expose] noncomputable def xSubTSingle (i j : ℕ) : DoubleGrothSinglePoly R :=
  fglSub (betaSinglePoly R) (xSinglePoly R i) (tSinglePoly R j)
    (isUnit_one_add_beta_mul_tSinglePoly R j)
lemma xSubTSingle_def (i j : ℕ) :
    xSubTSingle R i j =
      fglSub (betaSinglePoly R) (xSinglePoly R i) (tSinglePoly R j)
        (isUnit_one_add_beta_mul_tSinglePoly R j) := rfl

/-- Formal group difference $t_i \ominus_\beta t_j \in \mathcal{A}_R$. -/
@[expose] noncomputable def tSubTSingle (i j : ℕ) : DoubleGrothSingleCoeff R :=
  fglSub (betaSingle R) (tSingle R i) (tSingle R j) (isUnit_one_add_beta_mul_tSingle R j)
lemma tSubTSingle_def (i j : ℕ) :
    tSubTSingle R i j =
      fglSub (betaSingle R) (tSingle R i) (tSingle R j) (isUnit_one_add_beta_mul_tSingle R j) := rfl

end SingleCoeffAndPoly

section SingleCoeffSimp

variable {R : Type*} [CommRing R]

@[simp] lemma vars_tSinglePoly (j : ℕ) : (tSinglePoly R j).vars = ∅ := MvPolynomial.vars_C
@[simp] lemma vars_betaSinglePoly : (betaSinglePoly R).vars = ∅ := MvPolynomial.vars_C
@[simp, grind =] lemma rename_xSinglePoly (e : ℕ ≃ ℕ) (i : ℕ) :
    MvPolynomial.rename e (xSinglePoly R i) = xSinglePoly R (e i) := MvPolynomial.rename_X e i
@[simp, grind =] lemma rename_tSinglePoly (e : ℕ ≃ ℕ) (j : ℕ) :
    MvPolynomial.rename e (tSinglePoly R j) = tSinglePoly R j := MvPolynomial.rename_C e _
@[simp, grind =] lemma rename_betaSinglePoly (e : ℕ ≃ ℕ) :
    MvPolynomial.rename e (betaSinglePoly R) = betaSinglePoly R := MvPolynomial.rename_C e _
@[simp, grind =] lemma rename_xSubTSingle (e : ℕ ≃ ℕ) (i j : ℕ) :
    MvPolynomial.rename e (xSubTSingle R i j) = xSubTSingle R (e i) j := by
  rw [xSubTSingle_def, xSubTSingle_def]
  simpa using map_fglSub (MvPolynomial.rename e).toRingHom (betaSinglePoly R) (xSinglePoly R i)
    (tSinglePoly R j) (isUnit_one_add_beta_mul_tSinglePoly R j)

@[simp, grind =] theorem xSubTSingle_mul_one_add (i j : ℕ) :
    xSubTSingle R i j * (1 + betaSinglePoly R * tSinglePoly R j) =
      xSinglePoly R i - tSinglePoly R j := fglSub_mul_one_add _ _ _ _
@[simp, grind =] theorem one_add_mul_xSubTSingle (i j : ℕ) :
    (1 + betaSinglePoly R * tSinglePoly R j) * xSubTSingle R i j =
      xSinglePoly R i - tSinglePoly R j := one_add_mul_fglSub _ _ _ _
@[simp, grind =] theorem tSubTSingle_self (i : ℕ) : tSubTSingle R i i = 0 := fglSub_self _ _ _
@[simp, grind =] theorem tSubTSingle_mul_one_add (i j : ℕ) :
    tSubTSingle R i j * (1 + betaSingle R * tSingle R j) = tSingle R i - tSingle R j :=
  fglSub_mul_one_add _ _ _ _
@[simp, grind =] theorem one_add_mul_tSubTSingle (i j : ℕ) :
    (1 + betaSingle R * tSingle R j) * tSubTSingle R i j = tSingle R i - tSingle R j :=
  one_add_mul_fglSub _ _ _ _

/-- Two ring homomorphisms out of `DoubleGrothSingleCoeff R` agree iff they agree on $R$,
`betaSingle R`, and all `tSingle R j`. -/
theorem doubleGrothSingleCoeff_ringHom_ext {P : Type*} [CommSemiring P]
    {f g : DoubleGrothSingleCoeff R →+* P}
    (hR : ∀ r : R,
      f (algebraMap R (DoubleGrothSingleCoeff R) r) =
        g (algebraMap R (DoubleGrothSingleCoeff R) r))
    (hβ : f (betaSingle R) = g (betaSingle R))
    (ht : ∀ j : ℕ, f (tSingle R j) = g (tSingle R j)) : f = g :=
  IsLocalization.ringHom_ext (grothSingleSubmonoid R) <|
    MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext hR) hβ) ht

end SingleCoeffSimp

/-- Pre-localized bivariate equivariant polynomial ring
$R[\beta][t; y] = R[\beta][t_0, t_1, \dots, y_0, y_1, \dots]$ (`Sum.inl j` $= t_j$,
`Sum.inr i` $= y_i$). -/
abbrev GrothDoublePreCoeff (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial (ℕ ⊕ ℕ) (Polynomial R)

/-- Multiplicative submonoid $M_{t, y} \subseteq R[\beta][t; y]$ generated by
$\{1 + \beta t_j \mid j \in \mathbb{N}\} \cup \{1 + \beta y_i \mid i \in \mathbb{N}\}$. -/
@[expose] noncomputable def grothDoubleSubmonoid (R : Type*) [CommRing R] :
    Submonoid (GrothDoublePreCoeff R) :=
  Submonoid.closure
    ((Set.range fun j : ℕ ↦ 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl j)) ∪
      (Set.range fun i : ℕ ↦ 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr i)))
lemma grothDoubleSubmonoid_def (R : Type*) [CommRing R] :
    grothDoubleSubmonoid R =
      Submonoid.closure
        ((Set.range fun j : ℕ ↦ 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl j)) ∪
          (Set.range fun i : ℕ ↦ 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr i))) :=
  rfl

/-- Each factor $1 + \beta t_j$ (`Sum.inl j`) belongs to `grothDoubleSubmonoid R`. -/
theorem one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid {R : Type*} [CommRing R] (j : ℕ) :
    1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl j) ∈ grothDoubleSubmonoid R :=
  Submonoid.subset_closure (Or.inl ⟨j, rfl⟩)

/-- Each factor $1 + \beta y_i$ (`Sum.inr i`) belongs to `grothDoubleSubmonoid R`. -/
theorem one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid {R : Type*} [CommRing R] (i : ℕ) :
    1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr i) ∈ grothDoubleSubmonoid R :=
  Submonoid.subset_closure (Or.inr ⟨i, rfl⟩)

/-- Submonoid containment out of `grothDoubleSubmonoid R` reduces to checking both generator
families $1 + \beta t_j$ and $1 + \beta y_i$. -/
theorem grothDoubleSubmonoid_le_iff {R : Type*} [CommRing R]
    {M : Submonoid (GrothDoublePreCoeff R)} :
    grothDoubleSubmonoid R ≤ M ↔
      (∀ j : ℕ, 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl j) ∈ M) ∧
        (∀ i : ℕ, 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr i) ∈ M) := by
  rw [grothDoubleSubmonoid_def, Submonoid.closure_le, Set.union_subset_iff,
    Set.range_subset_iff, Set.range_subset_iff]; rfl

/-- Lifting criterion: a ring homomorphism out of `GrothDoublePreCoeff R` maps every element of
`grothDoubleSubmonoid R` to a unit if it maps all $1 + \beta t_j$ and $1 + \beta y_i$ to units. -/
theorem isUnit_map_of_mem_grothDoubleSubmonoid {R P : Type*} [CommRing R] [CommSemiring P]
    (g : GrothDoublePreCoeff R →+* P)
    (hgt : ∀ j : ℕ,
      IsUnit (g (1 + MvPolynomial.C (Polynomial.X : Polynomial R) * MvPolynomial.X (Sum.inl j))))
    (hgy : ∀ i : ℕ,
      IsUnit (g (1 + MvPolynomial.C (Polynomial.X : Polynomial R) * MvPolynomial.X (Sum.inr i))))
    (y : grothDoubleSubmonoid R) : IsUnit (g y.1) :=
  Submonoid.closure_induction (by rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩); exacts [hgt j, hgy i])
    (by rw [map_one]; exact isUnit_one) (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact hx.mul hy) y.2

/-- Bivariate Grothendieck coefficient algebra $\mathcal{B}_R = M_{t, y}^{-1} R[\beta][t; y]$. -/
abbrev DoubleGrothCoeff (R : Type*) [CommRing R] : Type _ :=
  Localization (grothDoubleSubmonoid R)

/-- Trivariate Grothendieck polynomial ring $\mathcal{B}_R[x] = \mathcal{B}_R[x_0, x_1, \dots]$. -/
abbrev DoubleGrothPoly (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial ℕ (DoubleGrothCoeff R)

section DoubleCoeffAndPoly

variable (R : Type*) [CommRing R]

/-- The formal parameter $\beta \in \mathcal{B}_R$. -/
@[expose] noncomputable def betaCoeff : DoubleGrothCoeff R :=
  algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) (MvPolynomial.C Polynomial.X)
lemma betaCoeff_def :
    betaCoeff R =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) (MvPolynomial.C Polynomial.X) := rfl

/-- Secondary variable $t_j \in \mathcal{B}_R$ ($j \in \mathbb{N}$). -/
@[expose] noncomputable def tCoeff (j : ℕ) : DoubleGrothCoeff R :=
  algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) (MvPolynomial.X (Sum.inl j))
lemma tCoeff_def (j : ℕ) :
    tCoeff R j =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) (MvPolynomial.X (Sum.inl j)) := rfl

/-- Secondary variable $y_i \in \mathcal{B}_R$ ($i \in \mathbb{N}$). -/
@[expose] noncomputable def yCoeff (i : ℕ) : DoubleGrothCoeff R :=
  algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) (MvPolynomial.X (Sum.inr i))
lemma yCoeff_def (i : ℕ) :
    yCoeff R i =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) (MvPolynomial.X (Sum.inr i)) := rfl

/-- Primary outer variable $x_i \in \mathcal{B}_R[x]$ ($i \in \mathbb{N}$). -/
@[expose] noncomputable def xGrothPoly (i : ℕ) : DoubleGrothPoly R := MvPolynomial.X i
lemma xGrothPoly_def (i : ℕ) : xGrothPoly R i = MvPolynomial.X i := rfl

/-- Constant-coefficient embedding of $t_j$ into $\mathcal{B}_R[x]$ ($j \in \mathbb{N}$). -/
@[expose] noncomputable def tGrothPoly (j : ℕ) : DoubleGrothPoly R := MvPolynomial.C (tCoeff R j)
lemma tGrothPoly_def (j : ℕ) : tGrothPoly R j = MvPolynomial.C (tCoeff R j) := rfl

/-- Constant-coefficient embedding of $y_i$ into $\mathcal{B}_R[x]$ ($i \in \mathbb{N}$). -/
@[expose] noncomputable def yGrothPoly (i : ℕ) : DoubleGrothPoly R := MvPolynomial.C (yCoeff R i)
lemma yGrothPoly_def (i : ℕ) : yGrothPoly R i = MvPolynomial.C (yCoeff R i) := rfl

/-- Constant-coefficient embedding of $\beta$ into $\mathcal{B}_R[x]$. -/
@[expose] noncomputable def betaGrothPoly : DoubleGrothPoly R := MvPolynomial.C (betaCoeff R)
lemma betaGrothPoly_def : betaGrothPoly R = MvPolynomial.C (betaCoeff R) := rfl

/-- Every factor $1 + \beta t_j$ is a unit in $\mathcal{B}_R$. -/
theorem isUnit_one_add_beta_mul_tCoeff (j : ℕ) : IsUnit (1 + betaCoeff R * tCoeff R j) := by
  have heq : 1 + betaCoeff R * tCoeff R j =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)
        (1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl j)) := by
    simp [betaCoeff_def, tCoeff_def]
  rw [heq]
  exact IsLocalization.map_units (DoubleGrothCoeff R)
    ⟨_, one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid j⟩

/-- Every factor $1 + \beta y_i$ is a unit in $\mathcal{B}_R$. -/
theorem isUnit_one_add_beta_mul_yCoeff (i : ℕ) : IsUnit (1 + betaCoeff R * yCoeff R i) := by
  have heq : 1 + betaCoeff R * yCoeff R i =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)
        (1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr i)) := by
    simp [betaCoeff_def, yCoeff_def]
  rw [heq]
  exact IsLocalization.map_units (DoubleGrothCoeff R)
    ⟨_, one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid i⟩

/-- Every factor $1 + \beta t_j$ is a unit in $\mathcal{B}_R[x]$. -/
theorem isUnit_one_add_beta_mul_tGrothPoly (j : ℕ) :
    IsUnit (1 + betaGrothPoly R * tGrothPoly R j) := by
  simpa only [betaGrothPoly_def, tGrothPoly_def, map_add, map_one, map_mul] using
    (isUnit_one_add_beta_mul_tCoeff R j).map MvPolynomial.C

/-- Every factor $1 + \beta y_i$ is a unit in $\mathcal{B}_R[x]$. -/
theorem isUnit_one_add_beta_mul_yGrothPoly (i : ℕ) :
    IsUnit (1 + betaGrothPoly R * yGrothPoly R i) := by
  simpa only [betaGrothPoly_def, yGrothPoly_def, map_add, map_one, map_mul] using
    (isUnit_one_add_beta_mul_yCoeff R i).map MvPolynomial.C

/-- Formal group difference $t_j \ominus_\beta y_i \in \mathcal{B}_R$ (first index $j$ is $t_j$,
second index $i$ is $y_i$). -/
@[expose] noncomputable def tSubY (j i : ℕ) : DoubleGrothCoeff R :=
  fglSub (betaCoeff R) (tCoeff R j) (yCoeff R i) (isUnit_one_add_beta_mul_yCoeff R i)
lemma tSubY_def (j i : ℕ) :
    tSubY R j i =
      fglSub (betaCoeff R) (tCoeff R j) (yCoeff R i) (isUnit_one_add_beta_mul_yCoeff R i) := rfl

/-- Formal group difference $x_i \ominus_\beta t_j \in \mathcal{B}_R[x]$. -/
@[expose] noncomputable def xSubTGroth (i j : ℕ) : DoubleGrothPoly R :=
  fglSub (betaGrothPoly R) (xGrothPoly R i) (tGrothPoly R j)
    (isUnit_one_add_beta_mul_tGrothPoly R j)
lemma xSubTGroth_def (i j : ℕ) :
    xSubTGroth R i j =
      fglSub (betaGrothPoly R) (xGrothPoly R i) (tGrothPoly R j)
        (isUnit_one_add_beta_mul_tGrothPoly R j) := rfl

/-- Formal group difference $x_i \ominus_\beta y_j \in \mathcal{B}_R[x]$. -/
@[expose] noncomputable def xSubYGroth (i j : ℕ) : DoubleGrothPoly R :=
  fglSub (betaGrothPoly R) (xGrothPoly R i) (yGrothPoly R j)
    (isUnit_one_add_beta_mul_yGrothPoly R j)
lemma xSubYGroth_def (i j : ℕ) :
    xSubYGroth R i j =
      fglSub (betaGrothPoly R) (xGrothPoly R i) (yGrothPoly R j)
        (isUnit_one_add_beta_mul_yGrothPoly R j) := rfl

end DoubleCoeffAndPoly

section DoubleCoeffSimp

variable {R : Type*} [CommRing R]

@[simp] lemma vars_tGrothPoly (j : ℕ) : (tGrothPoly R j).vars = ∅ := MvPolynomial.vars_C
@[simp] lemma vars_yGrothPoly (i : ℕ) : (yGrothPoly R i).vars = ∅ := MvPolynomial.vars_C
@[simp] lemma vars_betaGrothPoly : (betaGrothPoly R).vars = ∅ := MvPolynomial.vars_C
@[simp, grind =] lemma rename_xGrothPoly (e : ℕ ≃ ℕ) (i : ℕ) :
    MvPolynomial.rename e (xGrothPoly R i) = xGrothPoly R (e i) := MvPolynomial.rename_X e i
@[simp, grind =] lemma rename_tGrothPoly (e : ℕ ≃ ℕ) (j : ℕ) :
    MvPolynomial.rename e (tGrothPoly R j) = tGrothPoly R j := MvPolynomial.rename_C e _
@[simp, grind =] lemma rename_yGrothPoly (e : ℕ ≃ ℕ) (i : ℕ) :
    MvPolynomial.rename e (yGrothPoly R i) = yGrothPoly R i := MvPolynomial.rename_C e _
@[simp, grind =] lemma rename_betaGrothPoly (e : ℕ ≃ ℕ) :
    MvPolynomial.rename e (betaGrothPoly R) = betaGrothPoly R := MvPolynomial.rename_C e _
@[simp, grind =] lemma rename_xSubTGroth (e : ℕ ≃ ℕ) (i j : ℕ) :
    MvPolynomial.rename e (xSubTGroth R i j) = xSubTGroth R (e i) j := by
  rw [xSubTGroth_def, xSubTGroth_def]
  simpa using map_fglSub (MvPolynomial.rename e).toRingHom (betaGrothPoly R) (xGrothPoly R i)
    (tGrothPoly R j) (isUnit_one_add_beta_mul_tGrothPoly R j)
@[simp, grind =] lemma rename_xSubYGroth (e : ℕ ≃ ℕ) (i j : ℕ) :
    MvPolynomial.rename e (xSubYGroth R i j) = xSubYGroth R (e i) j := by
  rw [xSubYGroth_def, xSubYGroth_def]
  simpa using map_fglSub (MvPolynomial.rename e).toRingHom (betaGrothPoly R) (xGrothPoly R i)
    (yGrothPoly R j) (isUnit_one_add_beta_mul_yGrothPoly R j)

@[simp, grind =] theorem tSubY_mul_one_add (j i : ℕ) :
    tSubY R j i * (1 + betaCoeff R * yCoeff R i) = tCoeff R j - yCoeff R i :=
  fglSub_mul_one_add _ _ _ _
@[simp, grind =] theorem one_add_mul_tSubY (j i : ℕ) :
    (1 + betaCoeff R * yCoeff R i) * tSubY R j i = tCoeff R j - yCoeff R i :=
  one_add_mul_fglSub _ _ _ _
@[simp, grind =] theorem xSubTGroth_mul_one_add (i j : ℕ) :
    xSubTGroth R i j * (1 + betaGrothPoly R * tGrothPoly R j) =
      xGrothPoly R i - tGrothPoly R j := fglSub_mul_one_add _ _ _ _
@[simp, grind =] theorem one_add_mul_xSubTGroth (i j : ℕ) :
    (1 + betaGrothPoly R * tGrothPoly R j) * xSubTGroth R i j =
      xGrothPoly R i - tGrothPoly R j := one_add_mul_fglSub _ _ _ _
@[simp, grind =] theorem xSubYGroth_mul_one_add (i j : ℕ) :
    xSubYGroth R i j * (1 + betaGrothPoly R * yGrothPoly R j) =
      xGrothPoly R i - yGrothPoly R j := fglSub_mul_one_add _ _ _ _
@[simp, grind =] theorem one_add_mul_xSubYGroth (i j : ℕ) :
    (1 + betaGrothPoly R * yGrothPoly R j) * xSubYGroth R i j =
      xGrothPoly R i - yGrothPoly R j := one_add_mul_fglSub _ _ _ _

/-- Two ring homomorphisms out of `DoubleGrothCoeff R` agree iff they agree on $R$, `betaCoeff R`,
all `tCoeff R j`, and all `yCoeff R i`. -/
theorem doubleGrothCoeff_ringHom_ext {P : Type*} [CommSemiring P]
    {f g : DoubleGrothCoeff R →+* P}
    (hR : ∀ r : R,
      f (algebraMap R (DoubleGrothCoeff R) r) = g (algebraMap R (DoubleGrothCoeff R) r))
    (hβ : f (betaCoeff R) = g (betaCoeff R))
    (ht : ∀ j : ℕ, f (tCoeff R j) = g (tCoeff R j))
    (hy : ∀ i : ℕ, f (yCoeff R i) = g (yCoeff R i)) : f = g :=
  IsLocalization.ringHom_ext (grothDoubleSubmonoid R) <|
    MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext hR) hβ) (Sum.rec ht hy)

end DoubleCoeffSimp

/-! ### Non-zero-divisor regularity and injectivity of localization -/

section RegularityAndInjectivity

private lemma isRegular_one_add_C_mul_X {A : Type*} [CommRing A] (y : A) :
    IsRegular (1 + Polynomial.C y * Polynomial.X : Polynomial A) := by
  rw [← isLeftRegular_iff_isRegular]
  intro p q hpq; dsimp only at hpq
  set r : Polynomial A := p - q
  have hd : (1 + Polynomial.C y * Polynomial.X) * r = 0 := by rw [mul_sub, hpq, sub_self]
  have hr (k : ℕ) : r.coeff k = 0 := by
    induction k with
    | zero => simpa [add_mul, mul_assoc] using congrArg (fun f : Polynomial A ↦ f.coeff 0) hd
    | succ k ih =>
      simpa [add_mul, mul_assoc, Polynomial.coeff_X_mul, ih] using
        congrArg (fun f : Polynomial A ↦ f.coeff (k + 1)) hd
  have hr0 : r = 0 := by ext k; rw [hr k, Polynomial.coeff_zero]
  exact sub_eq_zero.mp hr0

private lemma mem_nonZeroDivisors_one_add_C_X_mul_X {R σ : Type*} [CommRing R] (s : σ) :
    (1 + MvPolynomial.C Polynomial.X * MvPolynomial.X s : MvPolynomial σ (Polynomial R)) ∈
      nonZeroDivisors (MvPolynomial σ (Polynomial R)) := by
  rw [← isRegular_iff_mem_nonZeroDivisors, ← isLeftRegular_iff_isRegular]
  let Φ : MvPolynomial σ (Polynomial R) ≃ₐ[R] Polynomial (MvPolynomial σ R) :=
    (MvPolynomial.optionEquivRight R σ).symm.trans (MvPolynomial.optionEquivLeft R σ)
  have hCX : (MvPolynomial.optionEquivRight R σ).symm (MvPolynomial.C Polynomial.X) =
      MvPolynomial.X none :=
    (MvPolynomial.optionEquivRight R σ).symm_apply_eq.mpr
      (MvPolynomial.optionEquivRight_X_none R σ).symm
  have hXs : (MvPolynomial.optionEquivRight R σ).symm (MvPolynomial.X s) =
      MvPolynomial.X (some s) :=
    (MvPolynomial.optionEquivRight R σ).symm_apply_eq.mpr
      (MvPolynomial.optionEquivRight_X_some R σ s).symm
  have hΦ : Φ (1 + MvPolynomial.C Polynomial.X * MvPolynomial.X s) =
      1 + Polynomial.C (MvPolynomial.X s) * Polynomial.X := by
    simp only [Φ, AlgEquiv.trans_apply, map_add, map_one, map_mul, hCX, hXs,
      MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some, mul_comm]
  have hreg : IsLeftRegular (Φ (1 + MvPolynomial.C Polynomial.X * MvPolynomial.X s)) :=
    hΦ ▸ (isRegular_one_add_C_mul_X (MvPolynomial.X s : MvPolynomial σ R)).left
  exact fun _ _ hpq ↦ Φ.injective (hreg (by simpa only [map_mul] using congrArg Φ hpq))

private lemma isRegular_algebraMap_X_sub_X {A σ : Type*} [CommRing A]
    (M : Submonoid (MvPolynomial σ A)) {a b : σ} (hab : a ≠ b) :
    IsRegular (algebraMap (MvPolynomial σ A) (Localization M) (MvPolynomial.X a) -
      algebraMap (MvPolynomial σ A) (Localization M) (MvPolynomial.X b)) := by
  rw [← map_sub]
  have hpre : (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial σ A) ∈
      nonZeroDivisors (MvPolynomial σ A) :=
    isRegular_iff_mem_nonZeroDivisors.mp
      (isLeftRegular_iff_isRegular.mp (MvPolynomial.isLeftRegular_X_sub_X hab))
  exact isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap M (Localization M) hpre)

private lemma isRegular_C_of_isRegular {A : Type*} [CommRing A] {c : A} (hc : IsRegular c) :
    IsRegular (MvPolynomial.C c : MvPolynomial ℕ A) := by
  rw [← isLeftRegular_iff_isRegular]
  intro p q hpq; dsimp only at hpq; ext m
  have hm := congrArg (fun r : MvPolynomial ℕ A ↦ r.coeff m) hpq
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hm
  exact hc.left hm

variable {R : Type*} [CommRing R]

/-- Every element of `grothSingleSubmonoid R` is a non-zero-divisor in $R[\beta][t]$. -/
theorem grothSingleSubmonoid_le_nonZeroDivisors :
    grothSingleSubmonoid R ≤ nonZeroDivisors (GrothSinglePreCoeff R) :=
  grothSingleSubmonoid_le_iff.mpr mem_nonZeroDivisors_one_add_C_X_mul_X

/-- Every element of `grothDoubleSubmonoid R` is a non-zero-divisor in $R[\beta][t; y]$. -/
theorem grothDoubleSubmonoid_le_nonZeroDivisors :
    grothDoubleSubmonoid R ≤ nonZeroDivisors (GrothDoublePreCoeff R) :=
  grothDoubleSubmonoid_le_iff.mpr
    ⟨fun j ↦ mem_nonZeroDivisors_one_add_C_X_mul_X (Sum.inl j),
      fun i ↦ mem_nonZeroDivisors_one_add_C_X_mul_X (Sum.inr i)⟩

/-- The localization map $R[\beta][t] \to \mathcal{A}_R$ is injective over every commutative ring
$R$. -/
theorem algebraMap_grothSingle_injective :
    Function.Injective (algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)) :=
  IsLocalization.injective (DoubleGrothSingleCoeff R) grothSingleSubmonoid_le_nonZeroDivisors

/-- The localization map $R[\beta][t; y] \to \mathcal{B}_R$ is injective over every commutative
ring $R$. -/
theorem algebraMap_grothDouble_injective :
    Function.Injective (algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)) :=
  IsLocalization.injective (DoubleGrothCoeff R) grothDoubleSubmonoid_le_nonZeroDivisors

/-- Over any nontrivial commutative ring $R$, the localized coefficient algebra $\mathcal{A}_R$ is
nontrivial. -/
@[expose] instance instNontrivialDoubleGrothSingleCoeff [Nontrivial R] :
    Nontrivial (DoubleGrothSingleCoeff R) :=
  (algebraMap_grothSingle_injective (R := R)).nontrivial

/-- Over any nontrivial commutative ring $R$, the localized bivariate coefficient algebra
$\mathcal{B}_R$ is nontrivial. -/
@[expose] instance instNontrivialDoubleGrothCoeff [Nontrivial R] :
    Nontrivial (DoubleGrothCoeff R) :=
  (algebraMap_grothDouble_injective (R := R)).nontrivial

/-- For $i \neq j$, the linear root difference $t_i - t_j$ is regular in $\mathcal{A}_R$. -/
theorem isRegular_tSingle_sub {i j : ℕ} (hij : i ≠ j) : IsRegular (tSingle R i - tSingle R j) :=
  isRegular_algebraMap_X_sub_X (grothSingleSubmonoid R) hij

/-- For $i \neq j$, the linear root difference $t_i - t_j$ is regular in $\mathcal{B}_R$. -/
theorem isRegular_tCoeff_sub {i j : ℕ} (hij : i ≠ j) : IsRegular (tCoeff R i - tCoeff R j) :=
  isRegular_algebraMap_X_sub_X (grothDoubleSubmonoid R) (Sum.inl_injective.ne hij)

/-- For $i \neq j$, the linear root difference $y_i - y_j$ is regular in $\mathcal{B}_R$. -/
theorem isRegular_yCoeff_sub {i j : ℕ} (hij : i ≠ j) : IsRegular (yCoeff R i - yCoeff R j) :=
  isRegular_algebraMap_X_sub_X (grothDoubleSubmonoid R) (Sum.inr_injective.ne hij)

/-- For $i \neq j$, the formal group difference $t_i \ominus_\beta t_j$ is regular in
$\mathcal{A}_R$. -/
theorem isRegular_tSubTSingle {i j : ℕ} (hij : i ≠ j) : IsRegular (tSubTSingle R i j) := by
  rw [tSubTSingle_def, fglSub_def]; exact (isRegular_tSingle_sub hij).mul (Units.isUnit _).isRegular

/-- For $i \neq j$, $t_i - t_j$ is regular in $\mathcal{A}_R[x]$. -/
theorem isRegular_tSinglePoly_sub {i j : ℕ} (hij : i ≠ j) :
    IsRegular (tSinglePoly R i - tSinglePoly R j) := by
  rw [tSinglePoly_def, tSinglePoly_def, ← map_sub]
  exact isRegular_C_of_isRegular (isRegular_tSingle_sub hij)

/-- For $i \neq j$, $t_i - t_j$ is regular in $\mathcal{B}_R[x]$. -/
theorem isRegular_tGrothPoly_sub {i j : ℕ} (hij : i ≠ j) :
    IsRegular (tGrothPoly R i - tGrothPoly R j) := by
  rw [tGrothPoly_def, tGrothPoly_def, ← map_sub]
  exact isRegular_C_of_isRegular (isRegular_tCoeff_sub hij)

/-- For $i \neq j$, $y_i - y_j$ is regular in $\mathcal{B}_R[x]$. -/
theorem isRegular_yGrothPoly_sub {i j : ℕ} (hij : i ≠ j) :
    IsRegular (yGrothPoly R i - yGrothPoly R j) := by
  rw [yGrothPoly_def, yGrothPoly_def, ← map_sub]
  exact isRegular_C_of_isRegular (isRegular_yCoeff_sub hij)

/-- Over a nontrivial ring $R$, $t_i - t_j \neq 0$ in $\mathcal{A}_R$ for $i \neq j$. -/
theorem tSingle_sub_ne_zero [Nontrivial R] {i j : ℕ} (hij : i ≠ j) :
    tSingle R i - tSingle R j ≠ 0 := (isRegular_tSingle_sub hij).ne_zero

/-- Over a nontrivial ring $R$, $t_i \ominus_\beta t_j \neq 0$ in $\mathcal{A}_R$ for $i \neq j$. -/
theorem tSubTSingle_ne_zero [Nontrivial R] {i j : ℕ} (hij : i ≠ j) :
    tSubTSingle R i j ≠ 0 := (isRegular_tSubTSingle hij).ne_zero

/-- Concrete vanishing witness over $\mathbb{Z}$: $t_0 \ominus_\beta t_0 = 0$. -/
theorem tSubTSingle_int_zero_zero : tSubTSingle ℤ 0 0 = 0 := tSubTSingle_self 0

/-- Concrete non-vanishing witness over $\mathbb{Z}$: $t_0 \ominus_\beta t_1 \neq 0$. -/
theorem tSubTSingle_int_zero_one_ne_zero : tSubTSingle ℤ 0 1 ≠ 0 := tSubTSingle_ne_zero (by decide)

/-- Positive regularity witness over $\mathbb{Z}$: $t_0 \ominus_\beta t_1$ is regular in
$\mathcal{A}_{\mathbb{Z}}$. -/
theorem isRegular_tSubTSingle_int_zero_one : IsRegular (tSubTSingle ℤ 0 1) :=
  isRegular_tSubTSingle (by decide)

/-- Negative regularity witness over $\mathbb{Z}$: $t_0 \ominus_\beta t_0$ is not regular in
$\mathcal{A}_{\mathbb{Z}}$. -/
theorem not_isRegular_tSubTSingle_int_zero_zero : ¬ IsRegular (tSubTSingle ℤ 0 0) := by
  rw [tSubTSingle_self]; exact not_isRegular_zero

end RegularityAndInjectivity

/-! ### Canonical specializations, inclusions, symmetries, and base change -/

section SpecializationsAndSymmetries

section Definitions

variable (R : Type*) [CommRing R]

/-- Cohomology specialization $\mathrm{ev}_{\beta = 0} : \mathcal{A}_R \to R[t]$ sending
$\beta \mapsto 0$ and $t_j \mapsto X_j$. -/
noncomputable def betaZeroSingleHom : DoubleGrothSingleCoeff R →+* MvPolynomial ℕ R :=
  IsLocalization.lift (M := grothSingleSubmonoid R)
    (g := MvPolynomial.map (Polynomial.evalRingHom (0 : R)))
    (isUnit_map_of_mem_grothSingleSubmonoid _ fun _ ↦ by simp)

/-- Coefficientwise cohomology specialization
$\mathrm{ev}_{\beta = 0} : \mathcal{A}_R[x] \to R[x; t]$ sending $x_i \mapsto x_i$,
$t_j \mapsto y_j$, and $x_i \ominus_\beta t_j \mapsto x_i - y_j$. -/
@[expose] noncomputable def betaZeroSinglePolyHom : DoubleGrothSinglePoly R →+* DoublePoly R :=
  MvPolynomial.map (betaZeroSingleHom R)
lemma betaZeroSinglePolyHom_def :
    betaZeroSinglePolyHom R = MvPolynomial.map (betaZeroSingleHom R) := rfl

/-- Bivariate cohomology specialization $\mathrm{ev}_{\beta = 0} : \mathcal{B}_R \to R[t; y]$
sending $\beta \mapsto 0$, $t_j \mapsto x_j$, and $y_i \mapsto y_i$. -/
noncomputable def betaZeroCoeffHom : DoubleGrothCoeff R →+* DoublePoly R :=
  IsLocalization.lift (M := grothDoubleSubmonoid R)
    (g := (MvPolynomial.sumAlgEquiv R ℕ ℕ).toRingHom.comp
      (MvPolynomial.map (Polynomial.evalRingHom (0 : R))))
    (isUnit_map_of_mem_grothDoubleSubmonoid _ (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Trivariate cohomology specialization
$\mathrm{ev}_{\beta = 0} : \mathcal{B}_R[x] \to (R[t; y])[x]$. -/
@[expose] noncomputable def betaZeroPolyHom : DoubleGrothPoly R →+* DoublePoly (MvPolynomial ℕ R) :=
  MvPolynomial.map (betaZeroCoeffHom R)
lemma betaZeroPolyHom_def : betaZeroPolyHom R = MvPolynomial.map (betaZeroCoeffHom R) := rfl

/-- Left secondary-variable inclusion $\iota_t : \mathcal{A}_R \to \mathcal{B}_R$ sending
$t_j \mapsto t_j$. -/
noncomputable def inlSingleHom : DoubleGrothSingleCoeff R →+* DoubleGrothCoeff R :=
  IsLocalization.map (M := grothSingleSubmonoid R) (T := grothDoubleSubmonoid R)
    (DoubleGrothCoeff R) (MvPolynomial.rename (R := Polynomial R) Sum.inl).toRingHom
    (grothSingleSubmonoid_le_iff.mpr fun j ↦ by
      simpa [Submonoid.mem_comap, map_add, map_mul] using
        one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid (R := R) j)

/-- Coefficientwise left secondary-variable inclusion
$\iota_t : \mathcal{A}_R[x] \to \mathcal{B}_R[x]$. -/
@[expose] noncomputable def inlSinglePolyHom : DoubleGrothSinglePoly R →+* DoubleGrothPoly R :=
  MvPolynomial.map (inlSingleHom R)
lemma inlSinglePolyHom_def : inlSinglePolyHom R = MvPolynomial.map (inlSingleHom R) := rfl

/-- Right secondary-variable inclusion $\iota_y : \mathcal{A}_R \to \mathcal{B}_R$ sending
$t_i \mapsto y_i$. -/
noncomputable def inrSingleHom : DoubleGrothSingleCoeff R →+* DoubleGrothCoeff R :=
  IsLocalization.map (M := grothSingleSubmonoid R) (T := grothDoubleSubmonoid R)
    (DoubleGrothCoeff R) (MvPolynomial.rename (R := Polynomial R) Sum.inr).toRingHom
    (grothSingleSubmonoid_le_iff.mpr fun i ↦ by
      simpa [Submonoid.mem_comap, map_add, map_mul] using
        one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid (R := R) i)

/-- Coefficientwise right secondary-variable inclusion
$\iota_y : \mathcal{A}_R[x] \to \mathcal{B}_R[x]$. -/
@[expose] noncomputable def inrSinglePolyHom : DoubleGrothSinglePoly R →+* DoubleGrothPoly R :=
  MvPolynomial.map (inrSingleHom R)
lemma inrSinglePolyHom_def : inrSinglePolyHom R = MvPolynomial.map (inrSingleHom R) := rfl

/-- Exchanging `Sum.inl` and `Sum.inr` via `Equiv.sumComm` preserves `grothDoubleSubmonoid R`. -/
theorem map_grothDoubleSubmonoid_sumComm :
    (grothDoubleSubmonoid R).map
      (MvPolynomial.renameEquiv (Polynomial R) (Equiv.sumComm ℕ ℕ)).toRingEquiv.toMonoidHom =
      grothDoubleSubmonoid R := by
  refine le_antisymm (Submonoid.map_le_iff_le_comap.mpr (grothDoubleSubmonoid_le_iff.mpr
    ⟨fun j ↦ by
      simpa [Submonoid.mem_comap, map_add, map_mul] using
        one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid (R := R) j,
     fun i ↦ by
      simpa [Submonoid.mem_comap, map_add, map_mul] using
        one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid (R := R) i⟩)) ?_
  refine grothDoubleSubmonoid_le_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · exact ⟨1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr j),
      one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid j, by simp [map_add, map_mul]⟩
  · exact ⟨1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl i),
      one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid i, by simp [map_add, map_mul]⟩

/-- Involutive symmetry $\tau_{t, y} : \mathcal{B}_R \simeq_{+\ast} \mathcal{B}_R$ exchanging
$t_k \leftrightarrow y_k$. -/
noncomputable def swapTYEquiv : DoubleGrothCoeff R ≃+* DoubleGrothCoeff R :=
  IsLocalization.ringEquivOfRingEquiv (DoubleGrothCoeff R) (DoubleGrothCoeff R)
    (MvPolynomial.renameEquiv (Polynomial R) (Equiv.sumComm ℕ ℕ)).toRingEquiv
    (map_grothDoubleSubmonoid_sumComm R)

/-- Diagonal secondary retraction $\mathrm{ev}_{y = t} : \mathcal{B}_R \to \mathcal{A}_R$
identifying $y_i \mapsto t_i$ and $t_j \mapsto t_j$. -/
noncomputable def yEqTHom : DoubleGrothCoeff R →+* DoubleGrothSingleCoeff R :=
  IsLocalization.map (M := grothDoubleSubmonoid R) (T := grothSingleSubmonoid R)
    (DoubleGrothSingleCoeff R)
    (MvPolynomial.rename (R := Polynomial R) (Sum.elim id id)).toRingHom
    (grothDoubleSubmonoid_le_iff.mpr
      ⟨fun j ↦ by
        simpa [Submonoid.mem_comap, map_add, map_mul] using
          one_add_beta_mul_X_mem_grothSingleSubmonoid (R := R) j,
       fun i ↦ by
        simpa [Submonoid.mem_comap, map_add, map_mul] using
          one_add_beta_mul_X_mem_grothSingleSubmonoid (R := R) i⟩)

/-- Specialization $\mathrm{ev}_{y = 0} : \mathcal{B}_R \to \mathcal{A}_R$ sending $t_j \mapsto t_j$
and $y_i \mapsto 0$. -/
noncomputable def yZeroHom : DoubleGrothCoeff R →+* DoubleGrothSingleCoeff R :=
  IsLocalization.lift (M := grothDoubleSubmonoid R)
    (g := (algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ ↦ 0))))
    (isUnit_map_of_mem_grothDoubleSubmonoid _
      (fun j ↦ by simpa [betaSingle_def, tSingle_def] using isUnit_one_add_beta_mul_tSingle R j)
      (fun _ ↦ by simp))

/-- Secondary-variable vanishing specialization $\mathrm{ev}_{t = 0} : \mathcal{A}_R \to R[\beta]$
sending $t_j \mapsto 0$ and $\beta \mapsto X$. -/
noncomputable def tZeroSingleHom : DoubleGrothSingleCoeff R →+* Polynomial R :=
  IsLocalization.lift (M := grothSingleSubmonoid R)
    (g := MvPolynomial.eval (fun _ ↦ (0 : Polynomial R)))
    (isUnit_map_of_mem_grothSingleSubmonoid _ fun _ ↦ by simp)

/-- Coefficientwise $t_j \mapsto 0$ specialization
$\mathrm{ev}_{t = 0} : \mathcal{A}_R[x] \to R[\beta][x]$. -/
@[expose] noncomputable def tZeroSinglePolyHom :
    DoubleGrothSinglePoly R →+* MvPolynomial ℕ (Polynomial R) :=
  MvPolynomial.map (tZeroSingleHom R)
lemma tZeroSinglePolyHom_def : tZeroSinglePolyHom R = MvPolynomial.map (tZeroSingleHom R) := rfl

/-- Permutation fixed-point evaluation $\mathrm{ev}_\sigma : \mathcal{A}_R[x] \to \mathcal{A}_R$
sending $x_i \mapsto t_{\sigma(i)}$. -/
@[expose] noncomputable def evalPermSingleHom (σ : Equiv.Perm ℕ) :
    DoubleGrothSinglePoly R →ₐ[DoubleGrothSingleCoeff R] DoubleGrothSingleCoeff R :=
  MvPolynomial.aeval (fun i : ℕ ↦ tSingle R (σ i))
lemma evalPermSingleHom_def (σ : Equiv.Perm ℕ) :
    evalPermSingleHom R σ = MvPolynomial.aeval (fun i : ℕ ↦ tSingle R (σ i)) := rfl

/-- Diagonal evaluation $\mathrm{diag}_t : \mathcal{A}_R[x] \to \mathcal{A}_R$ sending
$x_i \mapsto t_i$. -/
@[expose] noncomputable def evalDiagSingleHom :
    DoubleGrothSinglePoly R →ₐ[DoubleGrothSingleCoeff R] DoubleGrothSingleCoeff R :=
  MvPolynomial.aeval (tSingle R)
lemma evalDiagSingleHom_def : evalDiagSingleHom R = MvPolynomial.aeval (tSingle R) := rfl

/-- Diagonal evaluation $\mathrm{diag}_t : \mathcal{B}_R[x] \to \mathcal{B}_R$ sending
$x_i \mapsto t_i$. -/
@[expose] noncomputable def evalDiagPolyHom :
    DoubleGrothPoly R →ₐ[DoubleGrothCoeff R] DoubleGrothCoeff R :=
  MvPolynomial.aeval (tCoeff R)
lemma evalDiagPolyHom_def : evalDiagPolyHom R = MvPolynomial.aeval (tCoeff R) := rfl

/-- Multiplicative K-theoretic specialization $\mathcal{A}_R \to E$ over a commutative $R$-algebra
$E$ sending $\beta \mapsto -1$ and $t_j \mapsto 1 - T_j$ for units $T_j \in E^\times$. -/
noncomputable def kzjSingleCoeffHom {E : Type*} [CommRing E] [Algebra R E] (T : ℕ → Eˣ) :
    DoubleGrothSingleCoeff R →+* E :=
  IsLocalization.lift (M := grothSingleSubmonoid R)
    (g := MvPolynomial.eval₂Hom (Polynomial.aeval (-1 : E)).toRingHom
      (fun j : ℕ ↦ 1 - (T j : E)))
    (isUnit_map_of_mem_grothSingleSubmonoid _ fun j ↦ by convert (T j).isUnit using 1; simp)

/-- Multiplicative K-theoretic specialization $\mathcal{A}_R[x] \to E$ sending $\beta \mapsto -1$,
$x_i \mapsto 1 - X_i$, and $t_j \mapsto 1 - T_j$. -/
@[expose] noncomputable def kzjSinglePolyHom {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) : DoubleGrothSinglePoly R →+* E :=
  MvPolynomial.eval₂Hom (kzjSingleCoeffHom R T) (fun i : ℕ ↦ 1 - X i)
lemma kzjSinglePolyHom_def {E : Type*} [CommRing E] [Algebra R E] (X : ℕ → E) (T : ℕ → Eˣ) :
    kzjSinglePolyHom R X T = MvPolynomial.eval₂Hom (kzjSingleCoeffHom R T) (fun i : ℕ ↦ 1 - X i) :=
  rfl

end Definitions

section BaseChangeDefs

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Base change $\mathcal{A}_R \to \mathcal{A}_{R'}$ induced by $\varphi : R \to R'$. -/
noncomputable def mapSingleCoeff (φ : R →+* R') :
    DoubleGrothSingleCoeff R →+* DoubleGrothSingleCoeff R' :=
  IsLocalization.map (M := grothSingleSubmonoid R) (T := grothSingleSubmonoid R')
    (DoubleGrothSingleCoeff R') (MvPolynomial.map (Polynomial.mapRingHom φ))
    (grothSingleSubmonoid_le_iff.mpr fun j ↦ by
      simpa [Submonoid.mem_comap, map_add, map_mul] using
        one_add_beta_mul_X_mem_grothSingleSubmonoid (R := R') j)

/-- Base change $\mathcal{B}_R \to \mathcal{B}_{R'}$ induced by $\varphi : R \to R'$. -/
noncomputable def mapDoubleCoeff (φ : R →+* R') :
    DoubleGrothCoeff R →+* DoubleGrothCoeff R' :=
  IsLocalization.map (M := grothDoubleSubmonoid R) (T := grothDoubleSubmonoid R')
    (DoubleGrothCoeff R') (MvPolynomial.map (Polynomial.mapRingHom φ))
    (grothDoubleSubmonoid_le_iff.mpr
      ⟨fun j ↦ by
        simpa [Submonoid.mem_comap, map_add, map_mul] using
          one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid (R := R') j,
       fun i ↦ by
        simpa [Submonoid.mem_comap, map_add, map_mul] using
          one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid (R := R') i⟩)

end BaseChangeDefs

section EvaluationLemmas

variable {R : Type*} [CommRing R]

private lemma algebraMap_R_grothSingle_eq (r : R) :
    algebraMap R (DoubleGrothSingleCoeff R) r =
      algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)
        (MvPolynomial.C (Polynomial.C r)) := rfl
private lemma algebraMap_R_grothDouble_eq (r : R) :
    algebraMap R (DoubleGrothCoeff R) r =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)
        (MvPolynomial.C (Polynomial.C r)) := rfl

/-! #### `betaZeroSingleHom` and `betaZeroSinglePolyHom` -/

@[simp, grind =] lemma betaZeroSingleHom_algebraMap_R (r : R) :
    betaZeroSingleHom R (algebraMap R (DoubleGrothSingleCoeff R) r) = MvPolynomial.C r := by
  rw [algebraMap_R_grothSingle_eq, betaZeroSingleHom, IsLocalization.lift_eq]; simp
@[simp, grind =] lemma betaZeroSingleHom_betaSingle :
    betaZeroSingleHom R (betaSingle R) = 0 := by simp [betaZeroSingleHom, betaSingle_def]
@[simp, grind =] lemma betaZeroSingleHom_tSingle (j : ℕ) :
    betaZeroSingleHom R (tSingle R j) = MvPolynomial.X j := by simp [betaZeroSingleHom, tSingle_def]
@[simp, grind =] lemma betaZeroSingleHom_tSubTSingle (i j : ℕ) :
    betaZeroSingleHom R (tSubTSingle R i j) = MvPolynomial.X i - MvPolynomial.X j := by
  rw [tSubTSingle_def, map_fglSub]; simp

/-- The cohomology specialization $\mathrm{ev}_{\beta = 0} : \mathcal{A}_R \to R[t]$ is
surjective. -/
theorem betaZeroSingleHom_surjective : Function.Surjective (betaZeroSingleHom R) := fun p ↦ by
  have hid : (Polynomial.evalRingHom (0 : R)).comp Polynomial.C = RingHom.id R := by ext; simp
  refine ⟨algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)
    (MvPolynomial.map Polynomial.C p), ?_⟩
  rw [betaZeroSingleHom, IsLocalization.lift_eq, MvPolynomial.map_map, hid, MvPolynomial.map_id]

@[simp, grind =] lemma betaZeroSinglePolyHom_C (c : DoubleGrothSingleCoeff R) :
    betaZeroSinglePolyHom R (MvPolynomial.C c) = MvPolynomial.C (betaZeroSingleHom R c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] lemma betaZeroSinglePolyHom_betaSinglePoly :
    betaZeroSinglePolyHom R (betaSinglePoly R) = 0 := by
  simp [betaZeroSinglePolyHom_def, betaSinglePoly_def]
@[simp, grind =] lemma betaZeroSinglePolyHom_xSinglePoly (i : ℕ) :
    betaZeroSinglePolyHom R (xSinglePoly R i) = xPoly i := by
  simp [betaZeroSinglePolyHom_def, xSinglePoly_def, xPoly_def]
@[simp, grind =] lemma betaZeroSinglePolyHom_tSinglePoly (j : ℕ) :
    betaZeroSinglePolyHom R (tSinglePoly R j) = yPoly j := by
  simp [betaZeroSinglePolyHom_def, tSinglePoly_def, yPoly_def]
@[simp, grind =] lemma betaZeroSinglePolyHom_xSubTSingle (i j : ℕ) :
    betaZeroSinglePolyHom R (xSubTSingle R i j) = xPoly i - yPoly j := by
  rw [xSubTSingle_def, map_fglSub]; simp

/-- Coefficientwise $\beta = 0$ specialization $\mathcal{A}_R[x] \to R[x; t]$ is surjective. -/
theorem betaZeroSinglePolyHom_surjective : Function.Surjective (betaZeroSinglePolyHom R) :=
  MvPolynomial.map_surjective _ betaZeroSingleHom_surjective

/-! #### `betaZeroCoeffHom` and `betaZeroPolyHom` -/

@[simp, grind =] lemma betaZeroCoeffHom_algebraMap_R (r : R) :
    betaZeroCoeffHom R (algebraMap R (DoubleGrothCoeff R) r) = MvPolynomial.C (MvPolynomial.C r) :=
  by rw [algebraMap_R_grothDouble_eq, betaZeroCoeffHom, IsLocalization.lift_eq]; simp
@[simp, grind =] lemma betaZeroCoeffHom_betaCoeff :
    betaZeroCoeffHom R (betaCoeff R) = 0 := by simp [betaZeroCoeffHom, betaCoeff_def]
@[simp, grind =] lemma betaZeroCoeffHom_tCoeff (j : ℕ) :
    betaZeroCoeffHom R (tCoeff R j) = xPoly j := by simp [betaZeroCoeffHom, tCoeff_def, xPoly_def]
@[simp, grind =] lemma betaZeroCoeffHom_yCoeff (i : ℕ) :
    betaZeroCoeffHom R (yCoeff R i) = yPoly i := by simp [betaZeroCoeffHom, yCoeff_def, yPoly_def]
@[simp, grind =] lemma betaZeroCoeffHom_tSubY (j i : ℕ) :
    betaZeroCoeffHom R (tSubY R j i) = xPoly j - yPoly i := by rw [tSubY_def, map_fglSub]; simp

/-- The bivariate cohomology specialization $\mathrm{ev}_{\beta = 0} : \mathcal{B}_R \to R[t; y]$
is surjective. -/
theorem betaZeroCoeffHom_surjective : Function.Surjective (betaZeroCoeffHom R) := fun p ↦ by
  have hid : (Polynomial.evalRingHom (0 : R)).comp Polynomial.C = RingHom.id R := by ext; simp
  refine ⟨algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)
    (MvPolynomial.map Polynomial.C ((MvPolynomial.sumAlgEquiv R ℕ ℕ).symm p)), ?_⟩
  rw [betaZeroCoeffHom, IsLocalization.lift_eq, RingHom.comp_apply, MvPolynomial.map_map, hid,
    MvPolynomial.map_id]
  exact (MvPolynomial.sumAlgEquiv R ℕ ℕ).apply_symm_apply p

@[simp, grind =] lemma betaZeroPolyHom_C (c : DoubleGrothCoeff R) :
    betaZeroPolyHom R (MvPolynomial.C c) = MvPolynomial.C (betaZeroCoeffHom R c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] lemma betaZeroPolyHom_betaGrothPoly :
    betaZeroPolyHom R (betaGrothPoly R) = 0 := by simp [betaZeroPolyHom_def, betaGrothPoly_def]
@[simp, grind =] lemma betaZeroPolyHom_xGrothPoly (i : ℕ) :
    betaZeroPolyHom R (xGrothPoly R i) = xPoly i := by
  simp [betaZeroPolyHom_def, xGrothPoly_def, xPoly_def]
@[simp, grind =] lemma betaZeroPolyHom_tGrothPoly (j : ℕ) :
    betaZeroPolyHom R (tGrothPoly R j) = MvPolynomial.C (xPoly j) := by
  simp [betaZeroPolyHom_def, tGrothPoly_def]
@[simp, grind =] lemma betaZeroPolyHom_yGrothPoly (i : ℕ) :
    betaZeroPolyHom R (yGrothPoly R i) = MvPolynomial.C (yPoly i) := by
  simp [betaZeroPolyHom_def, yGrothPoly_def]
@[simp, grind =] lemma betaZeroPolyHom_xSubTGroth (i j : ℕ) :
    betaZeroPolyHom R (xSubTGroth R i j) = xPoly i - MvPolynomial.C (xPoly j) := by
  rw [xSubTGroth_def, map_fglSub]; simp
@[simp, grind =] lemma betaZeroPolyHom_xSubYGroth (i j : ℕ) :
    betaZeroPolyHom R (xSubYGroth R i j) = xPoly i - MvPolynomial.C (yPoly j) := by
  rw [xSubYGroth_def, map_fglSub]; simp

/-- Trivariate $\beta = 0$ specialization $\mathcal{B}_R[x] \to (R[t; y])[x]$ is surjective. -/
theorem betaZeroPolyHom_surjective : Function.Surjective (betaZeroPolyHom R) :=
  MvPolynomial.map_surjective _ betaZeroCoeffHom_surjective

/-! #### `inlSingleHom`, `inrSingleHom`, and `swapTYEquiv` -/

@[simp, grind =] lemma inlSingleHom_algebraMap_R (r : R) :
    inlSingleHom R (algebraMap R (DoubleGrothSingleCoeff R) r) =
      algebraMap R (DoubleGrothCoeff R) r := by
  rw [algebraMap_R_grothSingle_eq, algebraMap_R_grothDouble_eq, inlSingleHom,
    IsLocalization.map_eq]; simp
@[simp, grind =] lemma inlSingleHom_betaSingle : inlSingleHom R (betaSingle R) = betaCoeff R := by
  simp [inlSingleHom, betaSingle_def, betaCoeff_def]
@[simp, grind =] lemma inlSingleHom_tSingle (j : ℕ) :
    inlSingleHom R (tSingle R j) = tCoeff R j := by simp [inlSingleHom, tSingle_def, tCoeff_def]
@[simp, grind =] lemma inlSingleHom_tSubTSingle (i j : ℕ) :
    inlSingleHom R (tSubTSingle R i j) =
      fglSub (betaCoeff R) (tCoeff R i) (tCoeff R j) (isUnit_one_add_beta_mul_tCoeff R j) := by
  rw [tSubTSingle_def, map_fglSub]; simp

@[simp, grind =] lemma inlSinglePolyHom_C (c : DoubleGrothSingleCoeff R) :
    inlSinglePolyHom R (MvPolynomial.C c) = MvPolynomial.C (inlSingleHom R c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] lemma inlSinglePolyHom_betaSinglePoly :
    inlSinglePolyHom R (betaSinglePoly R) = betaGrothPoly R := by
  simp [inlSinglePolyHom_def, betaSinglePoly_def, betaGrothPoly_def]
@[simp, grind =] lemma inlSinglePolyHom_xSinglePoly (i : ℕ) :
    inlSinglePolyHom R (xSinglePoly R i) = xGrothPoly R i := by
  simp [inlSinglePolyHom_def, xSinglePoly_def, xGrothPoly_def]
@[simp, grind =] lemma inlSinglePolyHom_tSinglePoly (j : ℕ) :
    inlSinglePolyHom R (tSinglePoly R j) = tGrothPoly R j := by
  simp [inlSinglePolyHom_def, tSinglePoly_def, tGrothPoly_def]
@[simp, grind =] lemma inlSinglePolyHom_xSubTSingle (i j : ℕ) :
    inlSinglePolyHom R (xSubTSingle R i j) = xSubTGroth R i j := by
  rw [xSubTSingle_def, xSubTGroth_def, map_fglSub]; simp

@[simp, grind =] lemma inrSingleHom_algebraMap_R (r : R) :
    inrSingleHom R (algebraMap R (DoubleGrothSingleCoeff R) r) =
      algebraMap R (DoubleGrothCoeff R) r := by
  rw [algebraMap_R_grothSingle_eq, algebraMap_R_grothDouble_eq, inrSingleHom,
    IsLocalization.map_eq]; simp
@[simp, grind =] lemma inrSingleHom_betaSingle : inrSingleHom R (betaSingle R) = betaCoeff R := by
  simp [inrSingleHom, betaSingle_def, betaCoeff_def]
@[simp, grind =] lemma inrSingleHom_tSingle (i : ℕ) :
    inrSingleHom R (tSingle R i) = yCoeff R i := by simp [inrSingleHom, tSingle_def, yCoeff_def]
@[simp, grind =] lemma inrSingleHom_tSubTSingle (i j : ℕ) :
    inrSingleHom R (tSubTSingle R i j) =
      fglSub (betaCoeff R) (yCoeff R i) (yCoeff R j) (isUnit_one_add_beta_mul_yCoeff R j) := by
  rw [tSubTSingle_def, map_fglSub]; simp

@[simp, grind =] lemma inrSinglePolyHom_C (c : DoubleGrothSingleCoeff R) :
    inrSinglePolyHom R (MvPolynomial.C c) = MvPolynomial.C (inrSingleHom R c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] lemma inrSinglePolyHom_betaSinglePoly :
    inrSinglePolyHom R (betaSinglePoly R) = betaGrothPoly R := by
  simp [inrSinglePolyHom_def, betaSinglePoly_def, betaGrothPoly_def]
@[simp, grind =] lemma inrSinglePolyHom_xSinglePoly (i : ℕ) :
    inrSinglePolyHom R (xSinglePoly R i) = xGrothPoly R i := by
  simp [inrSinglePolyHom_def, xSinglePoly_def, xGrothPoly_def]
@[simp, grind =] lemma inrSinglePolyHom_tSinglePoly (j : ℕ) :
    inrSinglePolyHom R (tSinglePoly R j) = yGrothPoly R j := by
  simp [inrSinglePolyHom_def, tSinglePoly_def, yGrothPoly_def]
@[simp, grind =] lemma inrSinglePolyHom_xSubTSingle (i j : ℕ) :
    inrSinglePolyHom R (xSubTSingle R i j) = xSubYGroth R i j := by
  rw [xSubTSingle_def, xSubYGroth_def, map_fglSub]; simp

@[simp, grind =] lemma swapTYEquiv_algebraMap_R (r : R) :
    swapTYEquiv R (algebraMap R (DoubleGrothCoeff R) r) = algebraMap R (DoubleGrothCoeff R) r := by
  rw [algebraMap_R_grothDouble_eq, swapTYEquiv, IsLocalization.ringEquivOfRingEquiv_eq]; simp
@[simp, grind =] lemma swapTYEquiv_betaCoeff : swapTYEquiv R (betaCoeff R) = betaCoeff R := by
  simp [swapTYEquiv, betaCoeff_def]
@[simp, grind =] lemma swapTYEquiv_tCoeff (k : ℕ) : swapTYEquiv R (tCoeff R k) = yCoeff R k := by
  simp [swapTYEquiv, tCoeff_def, yCoeff_def]
@[simp, grind =] lemma swapTYEquiv_yCoeff (k : ℕ) : swapTYEquiv R (yCoeff R k) = tCoeff R k := by
  simp [swapTYEquiv, tCoeff_def, yCoeff_def]

/-- `swapTYEquiv R` is an involution on `DoubleGrothCoeff R`. -/
theorem swapTYEquiv_involutive : Function.Involutive (swapTYEquiv R) := fun c ↦ by
  have hcomp : ((swapTYEquiv R : DoubleGrothCoeff R →+* DoubleGrothCoeff R).comp
      (swapTYEquiv R : DoubleGrothCoeff R →+* DoubleGrothCoeff R)) = RingHom.id _ :=
    doubleGrothCoeff_ringHom_ext (by simp) (by simp) (by simp) (by simp)
  exact DFunLike.congr_fun hcomp c

@[simp, grind =] lemma swapTYEquiv_apply_apply (c : DoubleGrothCoeff R) :
    swapTYEquiv R (swapTYEquiv R c) = c := swapTYEquiv_involutive c
@[simp] lemma swapTYEquiv_symm : (swapTYEquiv R).symm = swapTYEquiv R :=
  RingEquiv.ext fun c ↦ (swapTYEquiv R).symm_apply_eq.mpr (swapTYEquiv_apply_apply c).symm

/-- Exchanging $t \leftrightarrow y$ after $\iota_t$ yields $\iota_y$. -/
theorem swapTYEquiv_comp_inlSingleHom :
    (swapTYEquiv R : DoubleGrothCoeff R →+* DoubleGrothCoeff R).comp (inlSingleHom R) =
      inrSingleHom R := doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp)

@[simp, grind =] lemma swapTYEquiv_inlSingleHom (c : DoubleGrothSingleCoeff R) :
    swapTYEquiv R (inlSingleHom R c) = inrSingleHom R c :=
  DFunLike.congr_fun swapTYEquiv_comp_inlSingleHom c

/-- Exchanging $t \leftrightarrow y$ after $\iota_y$ yields $\iota_t$. -/
theorem swapTYEquiv_comp_inrSingleHom :
    (swapTYEquiv R : DoubleGrothCoeff R →+* DoubleGrothCoeff R).comp (inrSingleHom R) =
      inlSingleHom R := doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp)

@[simp, grind =] lemma swapTYEquiv_inrSingleHom (c : DoubleGrothSingleCoeff R) :
    swapTYEquiv R (inrSingleHom R c) = inlSingleHom R c :=
  DFunLike.congr_fun swapTYEquiv_comp_inrSingleHom c

/-! #### `yEqTHom`, `yZeroHom`, `tZeroSingleHom`, and `tZeroSinglePolyHom` -/

@[simp, grind =] lemma yEqTHom_algebraMap_R (r : R) :
    yEqTHom R (algebraMap R (DoubleGrothCoeff R) r) =
      algebraMap R (DoubleGrothSingleCoeff R) r := by
  rw [algebraMap_R_grothDouble_eq, algebraMap_R_grothSingle_eq, yEqTHom,
    IsLocalization.map_eq]; simp
@[simp, grind =] lemma yEqTHom_betaCoeff : yEqTHom R (betaCoeff R) = betaSingle R := by
  simp [yEqTHom, betaCoeff_def, betaSingle_def]
@[simp, grind =] lemma yEqTHom_tCoeff (j : ℕ) : yEqTHom R (tCoeff R j) = tSingle R j := by
  simp [yEqTHom, tCoeff_def, tSingle_def]
@[simp, grind =] lemma yEqTHom_yCoeff (i : ℕ) : yEqTHom R (yCoeff R i) = tSingle R i := by
  simp [yEqTHom, yCoeff_def, tSingle_def]
@[simp, grind =] lemma yEqTHom_tSubY (j i : ℕ) : yEqTHom R (tSubY R j i) = tSubTSingle R j i := by
  rw [tSubY_def, tSubTSingle_def, map_fglSub]; simp

/-- Retraction law $\mathrm{ev}_{y = t} \circ \iota_t = \mathrm{id}_{\mathcal{A}_R}$. -/
theorem yEqTHom_comp_inlSingleHom :
    (yEqTHom R).comp (inlSingleHom R) = RingHom.id (DoubleGrothSingleCoeff R) :=
  doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp)
@[simp, grind =] lemma yEqTHom_inlSingleHom (c : DoubleGrothSingleCoeff R) :
    yEqTHom R (inlSingleHom R c) = c := DFunLike.congr_fun yEqTHom_comp_inlSingleHom c

/-- Retraction law $\mathrm{ev}_{y = t} \circ \iota_y = \mathrm{id}_{\mathcal{A}_R}$. -/
theorem yEqTHom_comp_inrSingleHom :
    (yEqTHom R).comp (inrSingleHom R) = RingHom.id (DoubleGrothSingleCoeff R) :=
  doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp)
@[simp, grind =] lemma yEqTHom_inrSingleHom (c : DoubleGrothSingleCoeff R) :
    yEqTHom R (inrSingleHom R c) = c := DFunLike.congr_fun yEqTHom_comp_inrSingleHom c

/-- The left secondary inclusion $\iota_t : \mathcal{A}_R \to \mathcal{B}_R$ is injective. -/
theorem inlSingleHom_injective : Function.Injective (inlSingleHom R) :=
  Function.LeftInverse.injective yEqTHom_inlSingleHom

/-- The right secondary inclusion $\iota_y : \mathcal{A}_R \to \mathcal{B}_R$ is injective. -/
theorem inrSingleHom_injective : Function.Injective (inrSingleHom R) :=
  Function.LeftInverse.injective yEqTHom_inrSingleHom

/-- The polynomial inclusion $\iota_t : \mathcal{A}_R[x] \to \mathcal{B}_R[x]$ is injective. -/
theorem inlSinglePolyHom_injective : Function.Injective (inlSinglePolyHom R) :=
  MvPolynomial.map_injective _ inlSingleHom_injective

/-- The polynomial inclusion $\iota_y : \mathcal{A}_R[x] \to \mathcal{B}_R[x]$ is injective. -/
theorem inrSinglePolyHom_injective : Function.Injective (inrSinglePolyHom R) :=
  MvPolynomial.map_injective _ inrSingleHom_injective

@[simp, grind =] lemma yZeroHom_algebraMap_R (r : R) :
    yZeroHom R (algebraMap R (DoubleGrothCoeff R) r) =
      algebraMap R (DoubleGrothSingleCoeff R) r := by
  rw [algebraMap_R_grothDouble_eq, algebraMap_R_grothSingle_eq, yZeroHom,
    IsLocalization.lift_eq]; simp
@[simp, grind =] lemma yZeroHom_betaCoeff : yZeroHom R (betaCoeff R) = betaSingle R := by
  simp [yZeroHom, betaCoeff_def, betaSingle_def]
@[simp, grind =] lemma yZeroHom_tCoeff (j : ℕ) : yZeroHom R (tCoeff R j) = tSingle R j := by
  simp [yZeroHom, tCoeff_def, tSingle_def]
@[simp, grind =] lemma yZeroHom_yCoeff (i : ℕ) : yZeroHom R (yCoeff R i) = 0 := by
  simp [yZeroHom, yCoeff_def]
@[simp, grind =] lemma yZeroHom_tSubY (j i : ℕ) : yZeroHom R (tSubY R j i) = tSingle R j := by
  rw [tSubY_def, map_fglSub]; simp
@[simp, grind =] lemma yZeroHom_inlSingleHom (c : DoubleGrothSingleCoeff R) :
    yZeroHom R (inlSingleHom R c) = c :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp) :
    (yZeroHom R).comp (inlSingleHom R) = RingHom.id _) c

@[simp, grind =] lemma tZeroSingleHom_algebraMap_R (r : R) :
    tZeroSingleHom R (algebraMap R (DoubleGrothSingleCoeff R) r) = Polynomial.C r := by
  rw [algebraMap_R_grothSingle_eq, tZeroSingleHom, IsLocalization.lift_eq]; simp
@[simp, grind =] lemma tZeroSingleHom_betaSingle : tZeroSingleHom R (betaSingle R) = Polynomial.X :=
  by simp [tZeroSingleHom, betaSingle_def]
@[simp, grind =] lemma tZeroSingleHom_tSingle (j : ℕ) : tZeroSingleHom R (tSingle R j) = 0 := by
  simp [tZeroSingleHom, tSingle_def]
@[simp, grind =] lemma tZeroSingleHom_tSubTSingle (i j : ℕ) :
    tZeroSingleHom R (tSubTSingle R i j) = 0 := by rw [tSubTSingle_def, map_fglSub]; simp

/-- The $t = 0$ specialization $\mathcal{A}_R \to R[\beta]$ is surjective. -/
theorem tZeroSingleHom_surjective : Function.Surjective (tZeroSingleHom R) := fun p ↦
  ⟨algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R) (MvPolynomial.C p),
    by simp [tZeroSingleHom]⟩

@[simp, grind =] lemma tZeroSinglePolyHom_C (c : DoubleGrothSingleCoeff R) :
    tZeroSinglePolyHom R (MvPolynomial.C c) = MvPolynomial.C (tZeroSingleHom R c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] lemma tZeroSinglePolyHom_betaSinglePoly :
    tZeroSinglePolyHom R (betaSinglePoly R) = MvPolynomial.C Polynomial.X := by
  simp [tZeroSinglePolyHom_def, betaSinglePoly_def]
@[simp, grind =] lemma tZeroSinglePolyHom_xSinglePoly (i : ℕ) :
    tZeroSinglePolyHom R (xSinglePoly R i) = MvPolynomial.X i := by
  simp [tZeroSinglePolyHom_def, xSinglePoly_def]
@[simp, grind =] lemma tZeroSinglePolyHom_tSinglePoly (j : ℕ) :
    tZeroSinglePolyHom R (tSinglePoly R j) = 0 := by simp [tZeroSinglePolyHom_def, tSinglePoly_def]
@[simp, grind =] lemma tZeroSinglePolyHom_xSubTSingle (i j : ℕ) :
    tZeroSinglePolyHom R (xSubTSingle R i j) = MvPolynomial.X i := by
  rw [xSubTSingle_def, map_fglSub]; simp

/-- Setting $\beta = 0$ then $t = 0$ commutes with setting $t = 0$ then $\beta = 0$ on
$\mathcal{A}_R$. -/
theorem eval_zero_comp_betaZeroSingleHom :
    (MvPolynomial.eval (fun _ ↦ (0 : R))).comp (betaZeroSingleHom R) =
      (Polynomial.evalRingHom 0).comp (tZeroSingleHom R) :=
  doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp)

/-- Pointwise compatibility of $\beta = 0$ and $t = 0$ specializations on $\mathcal{A}_R$. -/
theorem eval_zero_betaZeroSingleHom (c : DoubleGrothSingleCoeff R) :
    MvPolynomial.eval (fun _ ↦ (0 : R)) (betaZeroSingleHom R c) =
      Polynomial.eval 0 (tZeroSingleHom R c) :=
  DFunLike.congr_fun eval_zero_comp_betaZeroSingleHom c

/-! #### `evalPermSingleHom`, `evalDiagSingleHom`, and `evalDiagPolyHom` -/

@[simp] lemma evalPermSingleHom_one : evalPermSingleHom R 1 = evalDiagSingleHom R := rfl
/-- `evalPermSingleHom R σ` acts as the identity on coefficients $c \in \mathcal{A}_R$. -/
lemma evalPermSingleHom_C (σ : Equiv.Perm ℕ) (c : DoubleGrothSingleCoeff R) :
    evalPermSingleHom R σ (MvPolynomial.C c) = c := by simp [evalPermSingleHom_def]
@[simp, grind =] lemma evalPermSingleHom_betaSinglePoly (σ : Equiv.Perm ℕ) :
    evalPermSingleHom R σ (betaSinglePoly R) = betaSingle R := by
  simp [evalPermSingleHom_def, betaSinglePoly_def]
@[simp, grind =] lemma evalPermSingleHom_xSinglePoly (σ : Equiv.Perm ℕ) (i : ℕ) :
    evalPermSingleHom R σ (xSinglePoly R i) = tSingle R (σ i) := by
  simp [evalPermSingleHom_def, xSinglePoly_def]
@[simp, grind =] lemma evalPermSingleHom_tSinglePoly (σ : Equiv.Perm ℕ) (j : ℕ) :
    evalPermSingleHom R σ (tSinglePoly R j) = tSingle R j := by
  simp [evalPermSingleHom_def, tSinglePoly_def]
@[simp, grind =] lemma evalPermSingleHom_xSubTSingle (σ : Equiv.Perm ℕ) (i j : ℕ) :
    evalPermSingleHom R σ (xSubTSingle R i j) = tSubTSingle R (σ i) j := by
  rw [xSubTSingle_def, tSubTSingle_def]
  simpa using map_fglSub (evalPermSingleHom R σ).toRingHom (betaSinglePoly R) (xSinglePoly R i)
    (tSinglePoly R j) (isUnit_one_add_beta_mul_tSinglePoly R j)

/-- Evaluating after permuting outer variables by $\tau$ shifts the evaluation point to
$\sigma \tau$. -/
theorem evalPermSingleHom_rename (σ τ : Equiv.Perm ℕ) (P : DoubleGrothSinglePoly R) :
    evalPermSingleHom R σ (MvPolynomial.rename τ P) = evalPermSingleHom R (σ * τ) P := by
  simp [evalPermSingleHom_def, MvPolynomial.aeval_rename, Function.comp_def]

/-- `evalDiagSingleHom R` acts as the identity on coefficients $c \in \mathcal{A}_R$. -/
lemma evalDiagSingleHom_C (c : DoubleGrothSingleCoeff R) :
    evalDiagSingleHom R (MvPolynomial.C c) = c := by simp [evalDiagSingleHom_def]
@[simp, grind =] lemma evalDiagSingleHom_betaSinglePoly :
    evalDiagSingleHom R (betaSinglePoly R) = betaSingle R := by
  simp [evalDiagSingleHom_def, betaSinglePoly_def]
@[simp, grind =] lemma evalDiagSingleHom_xSinglePoly (i : ℕ) :
    evalDiagSingleHom R (xSinglePoly R i) = tSingle R i := by
  simp [evalDiagSingleHom_def, xSinglePoly_def]
@[simp, grind =] lemma evalDiagSingleHom_tSinglePoly (j : ℕ) :
    evalDiagSingleHom R (tSinglePoly R j) = tSingle R j := by
  simp [evalDiagSingleHom_def, tSinglePoly_def]
@[simp, grind =] lemma evalDiagSingleHom_xSubTSingle (i j : ℕ) :
    evalDiagSingleHom R (xSubTSingle R i j) = tSubTSingle R i j :=
  evalPermSingleHom_xSubTSingle 1 i j

/-- Diagonal evaluation commutes with $\beta = 0$ specialization. -/
theorem betaZeroSingleHom_evalDiagSingleHom (P : DoubleGrothSinglePoly R) :
    betaZeroSingleHom R (evalDiagSingleHom R P) = evalDiag R (betaZeroSinglePolyHom R P) := by
  have hhom : (betaZeroSingleHom R).comp (evalDiagSingleHom R).toRingHom =
      (evalDiag R).toRingHom.comp (betaZeroSinglePolyHom R) :=
    MvPolynomial.ringHom_ext' (by ext c; simp)
      (fun i ↦ by simp [evalDiag_def, evalDiagSingleHom_def, betaZeroSinglePolyHom_def])
  exact DFunLike.congr_fun hhom P

/-- `evalDiagPolyHom R` acts as the identity on coefficients $c \in \mathcal{B}_R$. -/
lemma evalDiagPolyHom_C (c : DoubleGrothCoeff R) :
    evalDiagPolyHom R (MvPolynomial.C c) = c := by simp [evalDiagPolyHom_def]
@[simp, grind =] lemma evalDiagPolyHom_betaGrothPoly :
    evalDiagPolyHom R (betaGrothPoly R) = betaCoeff R := by
  simp [evalDiagPolyHom_def, betaGrothPoly_def]
@[simp, grind =] lemma evalDiagPolyHom_xGrothPoly (i : ℕ) :
    evalDiagPolyHom R (xGrothPoly R i) = tCoeff R i := by simp [evalDiagPolyHom_def, xGrothPoly_def]
@[simp, grind =] lemma evalDiagPolyHom_tGrothPoly (j : ℕ) :
    evalDiagPolyHom R (tGrothPoly R j) = tCoeff R j := by simp [evalDiagPolyHom_def, tGrothPoly_def]
@[simp, grind =] lemma evalDiagPolyHom_yGrothPoly (i : ℕ) :
    evalDiagPolyHom R (yGrothPoly R i) = yCoeff R i := by simp [evalDiagPolyHom_def, yGrothPoly_def]
@[simp, grind =] lemma evalDiagPolyHom_xSubTGroth (i j : ℕ) :
    evalDiagPolyHom R (xSubTGroth R i j) =
      fglSub (betaCoeff R) (tCoeff R i) (tCoeff R j) (isUnit_one_add_beta_mul_tCoeff R j) := by
  rw [xSubTGroth_def]
  simpa using map_fglSub (evalDiagPolyHom R).toRingHom (betaGrothPoly R) (xGrothPoly R i)
    (tGrothPoly R j) (isUnit_one_add_beta_mul_tGrothPoly R j)
@[simp, grind =] lemma evalDiagPolyHom_xSubYGroth (i j : ℕ) :
    evalDiagPolyHom R (xSubYGroth R i j) = tSubY R i j := by
  rw [xSubYGroth_def, tSubY_def]
  simpa using map_fglSub (evalDiagPolyHom R).toRingHom (betaGrothPoly R) (xGrothPoly R i)
    (yGrothPoly R j) (isUnit_one_add_beta_mul_yGrothPoly R j)
@[simp, grind =] lemma evalDiagPolyHom_inlSinglePolyHom (P : DoubleGrothSinglePoly R) :
    evalDiagPolyHom R (inlSinglePolyHom R P) = inlSingleHom R (evalDiagSingleHom R P) := by
  have hhom : (evalDiagPolyHom R).toRingHom.comp (inlSinglePolyHom R) =
      (inlSingleHom R).comp (evalDiagSingleHom R).toRingHom :=
    MvPolynomial.ringHom_ext' (by ext c; simp)
      (fun i ↦ by simp [inlSinglePolyHom_def, evalDiagPolyHom_def, evalDiagSingleHom_def])
  exact DFunLike.congr_fun hhom P

/-! #### Multiplicative K-theoretic specializations `kzjSingleCoeffHom` and `kzjSinglePolyHom` -/

@[simp, grind =] lemma kzjSingleCoeffHom_algebraMap_R {E : Type*} [CommRing E] [Algebra R E]
    (T : ℕ → Eˣ) (r : R) :
    kzjSingleCoeffHom R T (algebraMap R (DoubleGrothSingleCoeff R) r) = algebraMap R E r := by
  rw [algebraMap_R_grothSingle_eq, kzjSingleCoeffHom, IsLocalization.lift_eq]; simp
@[simp, grind =] lemma kzjSingleCoeffHom_betaSingle {E : Type*} [CommRing E] [Algebra R E]
    (T : ℕ → Eˣ) : kzjSingleCoeffHom R T (betaSingle R) = -1 := by
  simp [kzjSingleCoeffHom, betaSingle_def]
@[simp, grind =] lemma kzjSingleCoeffHom_tSingle {E : Type*} [CommRing E] [Algebra R E]
    (T : ℕ → Eˣ) (j : ℕ) : kzjSingleCoeffHom R T (tSingle R j) = 1 - (T j : E) := by
  simp [kzjSingleCoeffHom, tSingle_def]
@[simp, grind =] lemma kzjSingleCoeffHom_tSubTSingle {E : Type*} [CommRing E] [Algebra R E]
    (T : ℕ → Eˣ) (i j : ℕ) :
    kzjSingleCoeffHom R T (tSubTSingle R i j) = 1 - (T i : E) * ↑(T j)⁻¹ := by
  rw [tSubTSingle_def, map_fglSub]; symm; rw [eq_fglSub_iff]
  simp only [kzjSingleCoeffHom_betaSingle, kzjSingleCoeffHom_tSingle]
  calc (1 - (T i : E) * ↑(T j)⁻¹) * (1 + -1 * (1 - (T j : E)))
      = (T j : E) - (T i : E) * (↑(T j)⁻¹ * (T j : E)) := by ring
    _ = (1 - (T i : E)) - (1 - (T j : E)) := by rw [Units.inv_mul, mul_one]; ring

@[simp, grind =] lemma kzjSinglePolyHom_C {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) (c : DoubleGrothSingleCoeff R) :
    kzjSinglePolyHom R X T (MvPolynomial.C c) = kzjSingleCoeffHom R T c := by
  simp [kzjSinglePolyHom_def]
@[simp, grind =] lemma kzjSinglePolyHom_betaSinglePoly {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) : kzjSinglePolyHom R X T (betaSinglePoly R) = -1 := by
  simp [betaSinglePoly_def]
@[simp, grind =] lemma kzjSinglePolyHom_xSinglePoly {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) (i : ℕ) :
    kzjSinglePolyHom R X T (xSinglePoly R i) = 1 - X i := by
  simp [kzjSinglePolyHom_def, xSinglePoly_def]
@[simp, grind =] lemma kzjSinglePolyHom_tSinglePoly {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) (j : ℕ) :
    kzjSinglePolyHom R X T (tSinglePoly R j) = 1 - (T j : E) := by simp [tSinglePoly_def]
@[simp, grind =] lemma kzjSinglePolyHom_xSubTSingle {E : Type*} [CommRing E] [Algebra R E]
    (X : ℕ → E) (T : ℕ → Eˣ) (i j : ℕ) :
    kzjSinglePolyHom R X T (xSubTSingle R i j) = 1 - X i * ↑(T j)⁻¹ := by
  rw [xSubTSingle_def, map_fglSub]; symm; rw [eq_fglSub_iff]
  simp only [kzjSinglePolyHom_betaSinglePoly, kzjSinglePolyHom_xSinglePoly,
    kzjSinglePolyHom_tSinglePoly]
  calc (1 - X i * ↑(T j)⁻¹) * (1 + -1 * (1 - (T j : E)))
      = (T j : E) - X i * (↑(T j)⁻¹ * (T j : E)) := by ring
    _ = (1 - X i) - (1 - (T j : E)) := by rw [Units.inv_mul, mul_one]; ring

end EvaluationLemmas

section BaseChangeLemmas

variable {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']

@[simp, grind =] lemma mapSingleCoeff_algebraMap_R (φ : R →+* R') (r : R) :
    mapSingleCoeff φ (algebraMap R (DoubleGrothSingleCoeff R) r) =
      algebraMap R' (DoubleGrothSingleCoeff R') (φ r) := by
  rw [algebraMap_R_grothSingle_eq, algebraMap_R_grothSingle_eq, mapSingleCoeff,
    IsLocalization.map_eq]; simp
@[simp, grind =] lemma mapSingleCoeff_betaSingle (φ : R →+* R') :
    mapSingleCoeff φ (betaSingle R) = betaSingle R' := by simp [mapSingleCoeff, betaSingle_def]
@[simp, grind =] lemma mapSingleCoeff_tSingle (φ : R →+* R') (j : ℕ) :
    mapSingleCoeff φ (tSingle R j) = tSingle R' j := by simp [mapSingleCoeff, tSingle_def]
@[simp, grind =] lemma mapSingleCoeff_tSubTSingle (φ : R →+* R') (i j : ℕ) :
    mapSingleCoeff φ (tSubTSingle R i j) = tSubTSingle R' i j := by
  rw [tSubTSingle_def, tSubTSingle_def, map_fglSub]; simp
@[simp] theorem mapSingleCoeff_id :
    mapSingleCoeff (RingHom.id R) = RingHom.id (DoubleGrothSingleCoeff R) :=
  doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp)

/-- Functoriality of `mapSingleCoeff` under composition of base-ring homomorphisms. -/
theorem mapSingleCoeff_comp (ψ : R' →+* R'') (φ : R →+* R') :
    mapSingleCoeff (ψ.comp φ) = (mapSingleCoeff ψ).comp (mapSingleCoeff φ) :=
  doubleGrothSingleCoeff_ringHom_ext (by simp) (by simp) (by simp)

@[simp, grind =] lemma mapDoubleCoeff_algebraMap_R (φ : R →+* R') (r : R) :
    mapDoubleCoeff φ (algebraMap R (DoubleGrothCoeff R) r) =
      algebraMap R' (DoubleGrothCoeff R') (φ r) := by
  rw [algebraMap_R_grothDouble_eq, algebraMap_R_grothDouble_eq, mapDoubleCoeff,
    IsLocalization.map_eq]; simp
@[simp, grind =] lemma mapDoubleCoeff_betaCoeff (φ : R →+* R') :
    mapDoubleCoeff φ (betaCoeff R) = betaCoeff R' := by simp [mapDoubleCoeff, betaCoeff_def]
@[simp, grind =] lemma mapDoubleCoeff_tCoeff (φ : R →+* R') (j : ℕ) :
    mapDoubleCoeff φ (tCoeff R j) = tCoeff R' j := by simp [mapDoubleCoeff, tCoeff_def]
@[simp, grind =] lemma mapDoubleCoeff_yCoeff (φ : R →+* R') (i : ℕ) :
    mapDoubleCoeff φ (yCoeff R i) = yCoeff R' i := by simp [mapDoubleCoeff, yCoeff_def]
@[simp, grind =] lemma mapDoubleCoeff_tSubY (φ : R →+* R') (j i : ℕ) :
    mapDoubleCoeff φ (tSubY R j i) = tSubY R' j i := by
  rw [tSubY_def, tSubY_def, map_fglSub]; simp
@[simp] theorem mapDoubleCoeff_id :
    mapDoubleCoeff (RingHom.id R) = RingHom.id (DoubleGrothCoeff R) :=
  doubleGrothCoeff_ringHom_ext (by simp) (by simp) (by simp) (by simp)

/-- Functoriality of `mapDoubleCoeff` under composition of base-ring homomorphisms. -/
theorem mapDoubleCoeff_comp (ψ : R' →+* R'') (φ : R →+* R') :
    mapDoubleCoeff (ψ.comp φ) = (mapDoubleCoeff ψ).comp (mapDoubleCoeff φ) :=
  doubleGrothCoeff_ringHom_ext (by simp) (by simp) (by simp) (by simp)

end BaseChangeLemmas

end SpecializationsAndSymmetries

end PaperLib.Combinatorics.DoubleGrothendieck
