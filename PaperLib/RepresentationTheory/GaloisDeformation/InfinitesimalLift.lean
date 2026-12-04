module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.DualNumber.Matrix

/-!
# Infinitesimal Matrix Deformations and Adjoint One-Cocycles

Over a commutative ring $R$ with dual-number ring $R[\varepsilon] = R \oplus \varepsilon R$
(`DualNumber R`, satisfying $\varepsilon^2 = 0$), this module develops Mazur's first-order matrix
deformation calculus on $\mathrm{GL}_n(R[\varepsilon])$. We construct the homomorphic embedding
$X \mapsto U_\varepsilon(X) = I_n + \varepsilon X$ onto the augmentation kernel
$\ker(\mathrm{GL}_n(\mathrm{fst}))$, prove the first-order Jacobi determinant identity
$\det(I_n + \varepsilon X) = 1 + \varepsilon\,\mathrm{tr}(X)$ and bilinear-form congruence
expansion $(I_n + \varepsilon X)^T \mathrm{inl}(C) (I_n + \varepsilon X) = \mathrm{inl}(C) +
\varepsilon(X^T C + C X)$, and establish the explicit bijection between infinitesimal lifts of a
residual monoid representation $\bar{\rho} : G \to \mathrm{GL}_n(R)$ and twisted adjoint
$1$-cocycles $c : G \to M_n(R)$, together with the equivalence between kernel conjugation and
adjoint cohomology, the trace-zero determinant-preservation criterion, and non-vacuous positive and
negative witnesses over nontrivial commutative rings.

## Main declarations

- `Matrix.GeneralLinearGroup.oneAddEps`: the infinitesimal matrix unit
  $U_\varepsilon(X) = I_n + \varepsilon X \in \mathrm{GL}_n(R[\varepsilon])$ with inverse
  $I_n - \varepsilon X$, together with `Matrix.GeneralLinearGroup.val_oneAddEps`,
  `Matrix.GeneralLinearGroup.val_inv_oneAddEps`, `Matrix.GeneralLinearGroup.oneAddEps_zero`,
  `Matrix.GeneralLinearGroup.oneAddEps_add`, `Matrix.GeneralLinearGroup.oneAddEps_neg`,
  `Matrix.GeneralLinearGroup.oneAddEps_injective`,
  `Matrix.GeneralLinearGroup.map_fstHom_oneAddEps`,
  `Matrix.GeneralLinearGroup.map_fstHom_eq_one_iff_eq_oneAddEps`, and
  `Matrix.GeneralLinearGroup.mem_ker_map_fstHom_iff`.
- `Matrix.GeneralLinearGroup.det_oneAddEps`,
  `Matrix.GeneralLinearGroup.det_oneAddEps_eq_one_iff`: first-order Jacobi determinant identity
  $\det(I_n + \varepsilon X) = 1 + \varepsilon\,\mathrm{tr}(X)$ and unit-determinant criterion
  $\det(I_n + \varepsilon X) = 1 \iff \mathrm{tr}(X) = 0$.
- `Matrix.GeneralLinearGroup.transpose_oneAddEps_mul_inl_mul`,
  `Matrix.GeneralLinearGroup.transpose_oneAddEps_mul_inl_mul_eq_iff`: first-order bilinear-form
  congruence identity and Lie-algebra invariance criterion $X^T C + C X = 0$.
- `Matrix.GeneralLinearGroup.IsInfinitesimalLift`,
  `Matrix.GeneralLinearGroup.IsAdjointCocycle`,
  `Matrix.GeneralLinearGroup.AreAdjointCohomologous`: predicates for infinitesimal lifts, adjoint
  $1$-cocycles, and adjoint cohomology, with `@[simp, grind =]` `_iff` lemmas and
  `Matrix.GeneralLinearGroup.IsAdjointCocycle.map_one`.
- `Matrix.GeneralLinearGroup.infinitesimalLiftRaw`,
  `Matrix.GeneralLinearGroup.infinitesimalLiftRaw_mul_iff`,
  `Matrix.GeneralLinearGroup.infinitesimalLiftOfCocycle`,
  `Matrix.GeneralLinearGroup.adjointCocycleOfLift`,
  `Matrix.GeneralLinearGroup.infinitesimalLiftEquivAdjointCocycle`: Mazur's explicit bijection
  between infinitesimal lifts of $\bar{\rho}$ and adjoint $1$-cocycles for $\bar{\rho}$.
- `Matrix.GeneralLinearGroup.conj_oneAddEps_infinitesimalLiftOfCocycle_eq_iff`,
  `Matrix.GeneralLinearGroup.exists_conj_oneAddEps_infinitesimalLiftOfCocycle_iff`,
  `Matrix.GeneralLinearGroup.exists_ker_conj_infinitesimalLiftOfCocycle_iff`,
  `Matrix.GeneralLinearGroup.forall_det_infinitesimalLiftOfCocycle_eq_inl_iff`: strict equivalence
  versus adjoint coboundaries and trace-zero determinant preservation.
- `Matrix.GeneralLinearGroup.isAdjointCocycle_zsmul_one`,
  `Matrix.GeneralLinearGroup.exists_isAdjointCocycle_multiplicative_int_ne_zero`,
  `Matrix.GeneralLinearGroup.not_isAdjointCocycle_const_one`,
  `Matrix.GeneralLinearGroup.not_areAdjointCohomologous_zsmul_one_zero`: positive and negative
  witnesses on `Multiplicative ℤ`.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

section Aux

variable {n R : Type*} [Fintype n] [CommRing R]

private theorem map_inl_mul_map_inr (A B : Matrix n n R) :
    A.map (TrivSqZeroExt.inl : R → DualNumber R) * B.map TrivSqZeroExt.inr =
      (A * B).map TrivSqZeroExt.inr := by
  ext i j <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, mul_comm]

private theorem map_inr_mul_map_inl (A B : Matrix n n R) :
    A.map (TrivSqZeroExt.inr : R → DualNumber R) * B.map TrivSqZeroExt.inl =
      (A * B).map TrivSqZeroExt.inr := by
  ext i j <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, mul_comm]

end Aux

section OneAddEps

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The infinitesimal matrix unit $U_\varepsilon(X) = I_n + \varepsilon X \in
\mathrm{GL}_n(R[\varepsilon])$ attached to $X \in M_n(R)$, with two-sided inverse
$I_n - \varepsilon X$. -/
def oneAddEps (X : Matrix n n R) : GL n (DualNumber R) where
  val := 1 + X.map TrivSqZeroExt.inr
  inv := 1 - X.map TrivSqZeroExt.inr
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, Matrix.map_inr_mul_map_inr, sub_zero]
    abel
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.map_inr_mul_map_inr, add_zero]
    abel

/-- The underlying matrix of `oneAddEps X` is $I_n + \varepsilon X$. -/
@[simp, grind =]
theorem val_oneAddEps (X : Matrix n n R) :
    ((oneAddEps X : GL n (DualNumber R)) : Matrix n n (DualNumber R)) =
      1 + X.map TrivSqZeroExt.inr :=
  rfl

/-- The underlying matrix of `(oneAddEps X)⁻¹` is $I_n - \varepsilon X$. -/
@[simp, grind =]
theorem val_inv_oneAddEps (X : Matrix n n R) :
    (((oneAddEps X)⁻¹ : GL n (DualNumber R)) : Matrix n n (DualNumber R)) =
      1 - X.map TrivSqZeroExt.inr :=
  rfl

/-- At $X = 0$, the infinitesimal matrix unit `oneAddEps 0` is the identity in
$\mathrm{GL}_n(R[\varepsilon])$. -/
@[simp]
theorem oneAddEps_zero : oneAddEps (0 : Matrix n n R) = 1 := by
  apply Units.ext
  simp [Matrix.map_zero _ (TrivSqZeroExt.inr_zero R)]

/-- Addition of matrices in $M_n(R)$ corresponds under `oneAddEps` to group multiplication in
$\mathrm{GL}_n(R[\varepsilon])$. -/
@[simp]
theorem oneAddEps_add (X Y : Matrix n n R) :
    oneAddEps (X + Y) = oneAddEps X * oneAddEps Y := by
  apply Units.ext
  rw [val_oneAddEps, coe_mul, val_oneAddEps, val_oneAddEps, add_mul, one_mul, mul_add, mul_one,
    Matrix.map_inr_mul_map_inr, add_zero, Matrix.map_add _ (TrivSqZeroExt.inr_add R)]
  abel

/-- Multiplying two infinitesimal matrix units adds their underlying matrices. -/
theorem oneAddEps_mul_oneAddEps (X Y : Matrix n n R) :
    oneAddEps X * oneAddEps Y = oneAddEps (X + Y) :=
  (oneAddEps_add X Y).symm

/-- Negation in $M_n(R)$ corresponds under `oneAddEps` to group inversion in
$\mathrm{GL}_n(R[\varepsilon])$. -/
@[simp]
theorem oneAddEps_neg (X : Matrix n n R) : oneAddEps (-X) = (oneAddEps X)⁻¹ := by
  apply Units.ext
  rw [val_oneAddEps, val_inv_oneAddEps, Matrix.map_neg _ (TrivSqZeroExt.inr_neg R), sub_eq_add_neg]

/-- The inverse of `oneAddEps X` is `oneAddEps (-X)`. -/
theorem inv_oneAddEps (X : Matrix n n R) : (oneAddEps X)⁻¹ = oneAddEps (-X) :=
  (oneAddEps_neg X).symm

/-- Subtraction in $M_n(R)$ corresponds under `oneAddEps` to right division in
$\mathrm{GL}_n(R[\varepsilon])$. -/
theorem oneAddEps_sub (X Y : Matrix n n R) :
    oneAddEps (X - Y) = oneAddEps X * (oneAddEps Y)⁻¹ := by
  rw [sub_eq_add_neg, oneAddEps_add, oneAddEps_neg]

/-- Projecting the underlying matrix of `oneAddEps X` entrywise by `TrivSqZeroExt.snd` recovers
$X$. -/
theorem snd_map_val_oneAddEps (X : Matrix n n R) :
    ((oneAddEps X : GL n (DualNumber R)) : Matrix n n (DualNumber R)).map TrivSqZeroExt.snd =
      X := by
  ext i j
  simp [Matrix.one_apply, apply_ite TrivSqZeroExt.snd]

/-- The infinitesimal matrix unit construction `oneAddEps` is injective. -/
theorem oneAddEps_injective :
    Function.Injective (oneAddEps : Matrix n n R → GL n (DualNumber R)) :=
  Function.LeftInverse.injective
    (g := fun g : GL n (DualNumber R) ↦ (g : Matrix n n (DualNumber R)).map TrivSqZeroExt.snd)
    snd_map_val_oneAddEps

/-- Composing $\mathrm{GL}_n(\mathrm{fst})$ with $\mathrm{GL}_n(\mathrm{inl})$ yields the identity
homomorphism on $\mathrm{GL}_n(R)$. -/
@[simp]
theorem map_fstHom_comp_map_inlHom :
    (map (n := n) (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R)).comp
        (map (TrivSqZeroExt.inlHom R R)) =
      MonoidHom.id (GL n R) := by
  rw [← map_comp]
  rfl

/-- Applying $\mathrm{GL}_n(\mathrm{fst})$ to $\mathrm{GL}_n(\mathrm{inl})(u)$ recovers $u$. -/
@[simp]
theorem map_fstHom_map_inlHom (u : GL n R) :
    map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R) (map (TrivSqZeroExt.inlHom R R) u) = u :=
  DFunLike.congr_fun map_fstHom_comp_map_inlHom u

/-- Every infinitesimal matrix unit `oneAddEps X` maps to $1$ under the augmentation homomorphism
$\mathrm{GL}_n(\mathrm{fst})$. -/
@[simp]
theorem map_fstHom_oneAddEps (X : Matrix n n R) :
    map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R) (oneAddEps X) = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite TrivSqZeroExt.fst]

/-- An element $g \in \mathrm{GL}_n(R[\varepsilon])$ reduces to $I_n$ under
$\mathrm{GL}_n(\mathrm{fst})$ if and only if $g$ equals `oneAddEps` applied to its entrywise
infinitesimal part $\mathrm{snd}(g)$. -/
theorem map_fstHom_eq_one_iff_eq_oneAddEps {g : GL n (DualNumber R)} :
    map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R) g = 1 ↔
      g = oneAddEps ((g : Matrix n n (DualNumber R)).map TrivSqZeroExt.snd) := by
  constructor
  · intro hg
    ext i j
    · have hij : (g i j).fst = (1 : Matrix n n R) i j :=
        congr_arg (fun m : GL n R ↦ m i j) hg
      simpa [Matrix.one_apply, apply_ite TrivSqZeroExt.fst] using hij
    · simp [Matrix.one_apply, apply_ite TrivSqZeroExt.snd]
  · intro hg
    rw [hg, map_fstHom_oneAddEps]

/-- Explicit reconstruction of any element $g \in \ker(\mathrm{GL}_n(\mathrm{fst}))$ as
`oneAddEps` of its entrywise `TrivSqZeroExt.snd` matrix. -/
theorem eq_oneAddEps_map_snd_of_map_fstHom_eq_one {g : GL n (DualNumber R)}
    (hg : map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R) g = 1) :
    g = oneAddEps ((g : Matrix n n (DualNumber R)).map TrivSqZeroExt.snd) :=
  map_fstHom_eq_one_iff_eq_oneAddEps.mp hg

/-- An element of $\mathrm{GL}_n(R[\varepsilon])$ lies in the kernel of
$\mathrm{GL}_n(\mathrm{fst})$ if and only if it is of the form `oneAddEps X` for some
$X \in M_n(R)$. -/
theorem mem_ker_map_fstHom_iff {g : GL n (DualNumber R)} :
    g ∈ (map (n := n) (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R)).ker ↔
      ∃ X : Matrix n n R, oneAddEps X = g := by
  rw [MonoidHom.mem_ker, map_fstHom_eq_one_iff_eq_oneAddEps]
  exact ⟨fun hg ↦ ⟨_, hg.symm⟩, fun ⟨X, hX⟩ ↦ by rw [← hX, snd_map_val_oneAddEps]⟩

/-- The underlying set of $\ker(\mathrm{GL}_n(\mathrm{fst}))$ coincides with the range of
`oneAddEps`. -/
theorem ker_map_fstHom_eq_range_oneAddEps :
    ((map (n := n) (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R)).ker :
        Set (GL n (DualNumber R))) =
      Set.range oneAddEps := by
  ext g
  exact mem_ker_map_fstHom_iff

/-- Conjugating `oneAddEps X` by the scalar lift $\mathrm{GL}_n(\mathrm{inl})(u)$ applies matrix
conjugation $u X u^{-1}$ inside `oneAddEps`. -/
theorem map_inlHom_mul_oneAddEps_mul_inv (u : GL n R) (X : Matrix n n R) :
    map (TrivSqZeroExt.inlHom R R) u * oneAddEps X * (map (TrivSqZeroExt.inlHom R R) u)⁻¹ =
      oneAddEps ((u : Matrix n n R) * X * (↑u⁻¹ : Matrix n n R)) := by
  apply Units.ext
  rw [← _root_.map_inv, coe_mul, coe_mul, val_oneAddEps]
  change (u : Matrix n n R).map TrivSqZeroExt.inl * (1 + X.map TrivSqZeroExt.inr) *
      (↑u⁻¹ : Matrix n n R).map TrivSqZeroExt.inl =
    1 + ((u : Matrix n n R) * X * (↑u⁻¹ : Matrix n n R)).map TrivSqZeroExt.inr
  rw [mul_add, mul_one, add_mul]
  have h1 :
      (u : Matrix n n R).map (TrivSqZeroExt.inl : R → DualNumber R) *
          (↑u⁻¹ : Matrix n n R).map TrivSqZeroExt.inl =
        1 := by
    change RingHom.mapMatrix (TrivSqZeroExt.inlHom R R) (u : Matrix n n R) *
        RingHom.mapMatrix (TrivSqZeroExt.inlHom R R) (↑u⁻¹ : Matrix n n R) = 1
    rw [← _root_.map_mul, Units.mul_inv, _root_.map_one]
  rw [h1, map_inl_mul_map_inr, map_inr_mul_map_inl]

/-- Commutation law moving $\mathrm{GL}_n(\mathrm{inl})(u)$ past `oneAddEps X` at the cost of
conjugating $X$ by $u$. -/
theorem map_inlHom_mul_oneAddEps (u : GL n R) (X : Matrix n n R) :
    map (TrivSqZeroExt.inlHom R R) u * oneAddEps X =
      oneAddEps ((u : Matrix n n R) * X * (↑u⁻¹ : Matrix n n R)) *
        map (TrivSqZeroExt.inlHom R R) u := by
  rw [← map_inlHom_mul_oneAddEps_mul_inv, inv_mul_cancel_right]

end OneAddEps

section DetAndBilinear

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **First-order Jacobi determinant identity**: over any commutative ring $R$, the determinant of
$U_\varepsilon(X) = I_n + \varepsilon X$ in $R[\varepsilon]$ equals
$1 + \varepsilon\,\mathrm{tr}(X)$. -/
theorem det_oneAddEps (X : Matrix n n R) :
    ((oneAddEps X : GL n (DualNumber R)) : Matrix n n (DualNumber R)).det =
      1 + TrivSqZeroExt.inr X.trace := by
  have hsmul :
      (DualNumber.eps : DualNumber R) • X.map (TrivSqZeroExt.inl : R → DualNumber R) =
        X.map TrivSqZeroExt.inr := by
    ext i j <;> simp
  have htr :
      (X.map (TrivSqZeroExt.inl : R → DualNumber R)).trace * (DualNumber.eps : DualNumber R) =
        TrivSqZeroExt.inr X.trace := by
    ext <;> simp [Matrix.trace, Matrix.diag_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
  rw [val_oneAddEps, ← hsmul, Matrix.det_one_add_smul, DualNumber.eps_pow_two, mul_zero,
    add_zero, htr]

/-- The determinant of $U_\varepsilon(X) = I_n + \varepsilon X$ equals $1$ in $R[\varepsilon]$ if
and only if $\mathrm{tr}(X) = 0$ in $R$. -/
theorem det_oneAddEps_eq_one_iff (X : Matrix n n R) :
    ((oneAddEps X : GL n (DualNumber R)) : Matrix n n (DualNumber R)).det = 1 ↔ X.trace = 0 := by
  rw [det_oneAddEps, add_eq_left]
  exact ⟨fun h ↦ TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero R).symm),
    fun h ↦ by rw [h, TrivSqZeroExt.inr_zero]⟩

/-- **First-order bilinear form congruence**: for $C, X \in M_n(R)$, conjugating $\mathrm{inl}(C)$
by $U_\varepsilon(X) = I_n + \varepsilon X$ under transpose produces
$\mathrm{inl}(C) + \varepsilon(X^T C + C X)$. -/
theorem transpose_oneAddEps_mul_inl_mul (C X : Matrix n n R) :
    (oneAddEps X : Matrix n n (DualNumber R))ᵀ * C.map TrivSqZeroExt.inl *
        (oneAddEps X : Matrix n n (DualNumber R)) =
      C.map TrivSqZeroExt.inl + (Xᵀ * C + C * X).map TrivSqZeroExt.inr := by
  rw [val_oneAddEps, Matrix.transpose_add, Matrix.transpose_one, ← Matrix.transpose_map, add_mul,
    one_mul, map_inr_mul_map_inl, add_mul, mul_add, mul_one, mul_add, mul_one,
    map_inl_mul_map_inr, Matrix.map_inr_mul_map_inr, add_zero,
    Matrix.map_add _ (TrivSqZeroExt.inr_add R)]
  abel

/-- Infinitesimal congruence $(I_n + \varepsilon X)^T \mathrm{inl}(C) (I_n + \varepsilon X) =
\mathrm{inl}(C)$ holds if and only if $X^T C + C X = 0$. -/
theorem transpose_oneAddEps_mul_inl_mul_eq_iff (C X : Matrix n n R) :
    (oneAddEps X : Matrix n n (DualNumber R))ᵀ * C.map TrivSqZeroExt.inl *
        (oneAddEps X : Matrix n n (DualNumber R)) =
      C.map TrivSqZeroExt.inl ↔
      Xᵀ * C + C * X = 0 := by
  rw [transpose_oneAddEps_mul_inl_mul, add_eq_left]
  constructor
  · intro h
    ext i j
    have hij : TrivSqZeroExt.inr ((Xᵀ * C + C * X) i j) = TrivSqZeroExt.inr 0 :=
      (congr_arg (fun M : Matrix n n (DualNumber R) ↦ M i j) h).trans
        (TrivSqZeroExt.inr_zero R).symm
    exact TrivSqZeroExt.inr_injective hij
  · intro h
    rw [h, Matrix.map_zero _ (TrivSqZeroExt.inr_zero R)]

end DetAndBilinear

section MazurCocycle

variable {n R G : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Monoid G]

/-- A monoid homomorphism $\rho : G \to \mathrm{GL}_n(R[\varepsilon])$ is an *infinitesimal lift*
of $\bar{\rho} : G \to \mathrm{GL}_n(R)$ if
$\mathrm{GL}_n(\mathrm{fst}) \circ \rho = \bar{\rho}$. -/
def IsInfinitesimalLift (ρ₀ : G →* GL n R) (ρ : G →* GL n (DualNumber R)) : Prop :=
  (map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R)).comp ρ = ρ₀

/-- Pointwise characterization of `Matrix.GeneralLinearGroup.IsInfinitesimalLift`. -/
@[simp, grind =]
theorem isInfinitesimalLift_iff {ρ₀ : G →* GL n R} {ρ : G →* GL n (DualNumber R)} :
    IsInfinitesimalLift ρ₀ ρ ↔
      ∀ g : G, map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R) (ρ g) = ρ₀ g :=
  DFunLike.ext_iff

/-- Composition form of `Matrix.GeneralLinearGroup.IsInfinitesimalLift`. -/
theorem IsInfinitesimalLift.comp_eq {ρ₀ : G →* GL n R} {ρ : G →* GL n (DualNumber R)}
    (hρ : IsInfinitesimalLift ρ₀ ρ) :
    (map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R)).comp ρ = ρ₀ :=
  hρ

/-- Pointwise projection formula for an infinitesimal lift. -/
theorem IsInfinitesimalLift.map_fstHom_apply {ρ₀ : G →* GL n R} {ρ : G →* GL n (DualNumber R)}
    (hρ : IsInfinitesimalLift ρ₀ ρ) (g : G) :
    map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R) (ρ g) = ρ₀ g :=
  isInfinitesimalLift_iff.mp hρ g

/-- A scalar lift $\mathrm{GL}_n(\mathrm{inl}) \circ \rho_1$ is an infinitesimal lift of
$\bar{\rho}$ if and only if $\rho_1 = \bar{\rho}$. -/
theorem isInfinitesimalLift_map_inlHom_comp_iff (ρ₀ ρ₁ : G →* GL n R) :
    IsInfinitesimalLift ρ₀ ((map (TrivSqZeroExt.inlHom R R)).comp ρ₁) ↔ ρ₁ = ρ₀ := by
  rw [isInfinitesimalLift_iff, DFunLike.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [MonoidHom.comp_apply, map_fstHom_map_inlHom]

/-- A map $c : G \to M_n(R)$ is an *adjoint $1$-cocycle* for $\bar{\rho} : G \to \mathrm{GL}_n(R)$
if $c(gh) = c(g) + \bar{\rho}(g)\, c(h)\, \bar{\rho}(g)^{-1}$ for all $g, h \in G$. -/
def IsAdjointCocycle (ρ₀ : G →* GL n R) (c : G → Matrix n n R) : Prop :=
  ∀ g h : G, c (g * h) = c g + (ρ₀ g : Matrix n n R) * c h * (↑(ρ₀ g)⁻¹ : Matrix n n R)

/-- Equivalence characterization of `Matrix.GeneralLinearGroup.IsAdjointCocycle`. -/
@[simp, grind =]
theorem isAdjointCocycle_iff {ρ₀ : G →* GL n R} {c : G → Matrix n n R} :
    IsAdjointCocycle ρ₀ c ↔
      ∀ g h : G, c (g * h) = c g + (ρ₀ g : Matrix n n R) * c h * (↑(ρ₀ g)⁻¹ : Matrix n n R) :=
  Iff.rfl

/-- Applying the twisted cocycle law of an adjoint $1$-cocycle to $g, h \in G$. -/
theorem IsAdjointCocycle.map_mul {ρ₀ : G →* GL n R} {c : G → Matrix n n R}
    (hc : IsAdjointCocycle ρ₀ c) (g h : G) :
    c (g * h) = c g + (ρ₀ g : Matrix n n R) * c h * (↑(ρ₀ g)⁻¹ : Matrix n n R) :=
  hc g h

/-- Every adjoint $1$-cocycle vanishes at the identity element $1 \in G$. -/
theorem IsAdjointCocycle.map_one {ρ₀ : G →* GL n R} {c : G → Matrix n n R}
    (hc : IsAdjointCocycle ρ₀ c) : c 1 = 0 := by
  have h1 := hc 1 1
  simp only [mul_one, _root_.map_one, inv_one, coe_one, one_mul] at h1
  exact left_eq_add.mp h1

/-- Two maps $c_1, c_2 : G \to M_n(R)$ are *adjoint-cohomologous* for $\bar{\rho} : G \to
\mathrm{GL}_n(R)$ if there exists $Y \in M_n(R)$ such that
$c_2(g) - c_1(g) = \bar{\rho}(g)\, Y\, \bar{\rho}(g)^{-1} - Y$ for all $g \in G$. -/
def AreAdjointCohomologous (ρ₀ : G →* GL n R) (c₁ c₂ : G → Matrix n n R) : Prop :=
  ∃ Y : Matrix n n R,
    ∀ g : G, c₂ g - c₁ g = (ρ₀ g : Matrix n n R) * Y * (↑(ρ₀ g)⁻¹ : Matrix n n R) - Y

/-- Equivalence characterization of `Matrix.GeneralLinearGroup.AreAdjointCohomologous`. -/
@[simp, grind =]
theorem areAdjointCohomologous_iff {ρ₀ : G →* GL n R} {c₁ c₂ : G → Matrix n n R} :
    AreAdjointCohomologous ρ₀ c₁ c₂ ↔
      ∃ Y : Matrix n n R,
        ∀ g : G, c₂ g - c₁ g = (ρ₀ g : Matrix n n R) * Y * (↑(ρ₀ g)⁻¹ : Matrix n n R) - Y :=
  Iff.rfl

/-- Adjoint cohomology is reflexive (witnessed by $Y = 0$). -/
theorem AreAdjointCohomologous.refl (ρ₀ : G →* GL n R) (c : G → Matrix n n R) :
    AreAdjointCohomologous ρ₀ c c :=
  ⟨0, fun g ↦ by simp⟩

/-- Adjoint cohomology is symmetric (replacing $Y$ by $-Y$). -/
theorem AreAdjointCohomologous.symm {ρ₀ : G →* GL n R} {c₁ c₂ : G → Matrix n n R}
    (h : AreAdjointCohomologous ρ₀ c₁ c₂) : AreAdjointCohomologous ρ₀ c₂ c₁ := by
  rcases h with ⟨Y, hY⟩
  refine ⟨-Y, fun g ↦ ?_⟩
  have hg := congr_arg Neg.neg (hY g)
  simpa [mul_neg, neg_mul, sub_eq_add_neg, add_comm] using hg

/-- Adjoint cohomology is transitive (adding coboundary matrices $Y_1 + Y_2$). -/
theorem AreAdjointCohomologous.trans {ρ₀ : G →* GL n R} {c₁ c₂ c₃ : G → Matrix n n R}
    (h₁₂ : AreAdjointCohomologous ρ₀ c₁ c₂) (h₂₃ : AreAdjointCohomologous ρ₀ c₂ c₃) :
    AreAdjointCohomologous ρ₀ c₁ c₃ := by
  rcases h₁₂ with ⟨Y₁, hY₁⟩
  rcases h₂₃ with ⟨Y₂, hY₂⟩
  refine ⟨Y₁ + Y₂, fun g ↦ ?_⟩
  have hsum : c₃ g - c₁ g = (c₃ g - c₂ g) + (c₂ g - c₁ g) := by abel
  rw [hsum, hY₂ g, hY₁ g, mul_add, add_mul]
  abel

/-- Raw underlying map $g \mapsto U_\varepsilon(c(g))\,\mathrm{GL}_n(\mathrm{inl})(\bar{\rho}(g))$
attaching a candidate infinitesimal lift to any map $c : G \to M_n(R)$. -/
def infinitesimalLiftRaw (ρ₀ : G →* GL n R) (c : G → Matrix n n R) (g : G) :
    GL n (DualNumber R) :=
  oneAddEps (c g) * map (TrivSqZeroExt.inlHom R R) (ρ₀ g)

/-- Pointwise evaluation of `Matrix.GeneralLinearGroup.infinitesimalLiftRaw`. -/
@[simp, grind =]
theorem infinitesimalLiftRaw_apply (ρ₀ : G →* GL n R) (c : G → Matrix n n R) (g : G) :
    infinitesimalLiftRaw ρ₀ c g =
      oneAddEps (c g) * map (TrivSqZeroExt.inlHom R R) (ρ₀ g) :=
  rfl

/-- The raw candidate lift sends $1 \in G$ to $1 \in \mathrm{GL}_n(R[\varepsilon])$ if and only if
$c(1) = 0$. -/
theorem infinitesimalLiftRaw_one_eq_one_iff {ρ₀ : G →* GL n R} {c : G → Matrix n n R} :
    infinitesimalLiftRaw ρ₀ c 1 = 1 ↔ c 1 = 0 := by
  rw [infinitesimalLiftRaw_apply, _root_.map_one, _root_.map_one, mul_one, ← oneAddEps_zero,
    oneAddEps_injective.eq_iff]

/-- The raw candidate lift
$g \mapsto U_\varepsilon(c(g))\,\mathrm{GL}_n(\mathrm{inl})(\bar{\rho}(g))$
preserves multiplication on $G$ if and only if $c$ is an adjoint $1$-cocycle for $\bar{\rho}$. -/
theorem infinitesimalLiftRaw_mul_iff {ρ₀ : G →* GL n R} {c : G → Matrix n n R} :
    (∀ g h : G,
        infinitesimalLiftRaw ρ₀ c (g * h) =
          infinitesimalLiftRaw ρ₀ c g * infinitesimalLiftRaw ρ₀ c h) ↔
      IsAdjointCocycle ρ₀ c := by
  rw [isAdjointCocycle_iff]
  refine forall₂_congr fun g h ↦ ?_
  rw [infinitesimalLiftRaw_apply, infinitesimalLiftRaw_apply, infinitesimalLiftRaw_apply,
    _root_.map_mul, _root_.map_mul, mul_assoc (oneAddEps (c g)),
    ← mul_assoc (map (TrivSqZeroExt.inlHom R R) (ρ₀ g)), map_inlHom_mul_oneAddEps,
    mul_assoc _ (map (TrivSqZeroExt.inlHom R R) (ρ₀ g)), ← mul_assoc (oneAddEps (c g)),
    oneAddEps_mul_oneAddEps, mul_left_inj, oneAddEps_injective.eq_iff]

/-- Bundled infinitesimal lift $\rho_c : G \to \mathrm{GL}_n(R[\varepsilon])$ associated to an
adjoint $1$-cocycle $c$ for $\bar{\rho}$. -/
def infinitesimalLiftOfCocycle {ρ₀ : G →* GL n R} {c : G → Matrix n n R}
    (hc : IsAdjointCocycle ρ₀ c) : G →* GL n (DualNumber R) where
  toFun := infinitesimalLiftRaw ρ₀ c
  map_one' := infinitesimalLiftRaw_one_eq_one_iff.mpr hc.map_one
  map_mul' := infinitesimalLiftRaw_mul_iff.mpr hc

/-- Evaluating `infinitesimalLiftOfCocycle hc` at $g \in G$ yields
$U_\varepsilon(c(g))\,\mathrm{GL}_n(\mathrm{inl})(\bar{\rho}(g))$. -/
@[simp, grind =]
theorem infinitesimalLiftOfCocycle_apply {ρ₀ : G →* GL n R} {c : G → Matrix n n R}
    (hc : IsAdjointCocycle ρ₀ c) (g : G) :
    infinitesimalLiftOfCocycle hc g =
      oneAddEps (c g) * map (TrivSqZeroExt.inlHom R R) (ρ₀ g) :=
  rfl

/-- Applying $\mathrm{GL}_n(\mathrm{fst})$ to `infinitesimalLiftOfCocycle hc g` recovers
$\bar{\rho}(g)$. -/
theorem map_fstHom_infinitesimalLiftOfCocycle_apply {ρ₀ : G →* GL n R} {c : G → Matrix n n R}
    (hc : IsAdjointCocycle ρ₀ c) (g : G) :
    map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R) (infinitesimalLiftOfCocycle hc g) =
      ρ₀ g := by
  rw [infinitesimalLiftOfCocycle_apply, _root_.map_mul, map_fstHom_oneAddEps, one_mul,
    map_fstHom_map_inlHom]

/-- For every adjoint $1$-cocycle $c$, `infinitesimalLiftOfCocycle hc` is an infinitesimal lift of
$\bar{\rho}$. -/
theorem isInfinitesimalLift_infinitesimalLiftOfCocycle {ρ₀ : G →* GL n R} {c : G → Matrix n n R}
    (hc : IsAdjointCocycle ρ₀ c) :
    IsInfinitesimalLift ρ₀ (infinitesimalLiftOfCocycle hc) :=
  isInfinitesimalLift_iff.mpr (map_fstHom_infinitesimalLiftOfCocycle_apply hc)

/-- Extracts the infinitesimal defect map
$g \mapsto \mathrm{snd}(\rho(g)\,\mathrm{GL}_n(\mathrm{inl})(\bar{\rho}(g)^{-1})) \in M_n(R)$ from
a monoid homomorphism $\rho : G \to \mathrm{GL}_n(R[\varepsilon])$. -/
def adjointCocycleOfLift (ρ₀ : G →* GL n R) (ρ : G →* GL n (DualNumber R)) (g : G) :
    Matrix n n R :=
  (((ρ g * map (TrivSqZeroExt.inlHom R R) (ρ₀ g)⁻¹ : GL n (DualNumber R)) :
      Matrix n n (DualNumber R))).map TrivSqZeroExt.snd

/-- Pointwise evaluation of `Matrix.GeneralLinearGroup.adjointCocycleOfLift`. -/
@[simp, grind =]
theorem adjointCocycleOfLift_apply (ρ₀ : G →* GL n R) (ρ : G →* GL n (DualNumber R)) (g : G) :
    adjointCocycleOfLift ρ₀ ρ g =
      (((ρ g * map (TrivSqZeroExt.inlHom R R) (ρ₀ g)⁻¹ : GL n (DualNumber R)) :
          Matrix n n (DualNumber R))).map TrivSqZeroExt.snd :=
  rfl

/-- Every infinitesimal lift $\rho$ of $\bar{\rho}$ factors pointwise as `oneAddEps` of
`adjointCocycleOfLift ρ₀ ρ` times $\mathrm{GL}_n(\mathrm{inl})(\bar{\rho}(g))$. -/
theorem eq_infinitesimalLiftRaw_adjointCocycleOfLift {ρ₀ : G →* GL n R}
    {ρ : G →* GL n (DualNumber R)} (hρ : IsInfinitesimalLift ρ₀ ρ) (g : G) :
    ρ g = infinitesimalLiftRaw ρ₀ (adjointCocycleOfLift ρ₀ ρ) g := by
  have hker :
      map (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R)
          (ρ g * map (TrivSqZeroExt.inlHom R R) (ρ₀ g)⁻¹) = 1 := by
    rw [_root_.map_mul, hρ.map_fstHom_apply, map_fstHom_map_inlHom, mul_inv_cancel]
  have hrec := eq_oneAddEps_map_snd_of_map_fstHom_eq_one hker
  rw [infinitesimalLiftRaw_apply, adjointCocycleOfLift_apply, ← hrec, _root_.map_inv,
    inv_mul_cancel_right]

/-- For every infinitesimal lift $\rho$ of $\bar{\rho}$, the extracted defect map
`adjointCocycleOfLift ρ₀ ρ` is an adjoint $1$-cocycle for $\bar{\rho}$. -/
theorem isAdjointCocycle_adjointCocycleOfLift {ρ₀ : G →* GL n R} {ρ : G →* GL n (DualNumber R)}
    (hρ : IsInfinitesimalLift ρ₀ ρ) :
    IsAdjointCocycle ρ₀ (adjointCocycleOfLift ρ₀ ρ) := by
  refine infinitesimalLiftRaw_mul_iff.mp fun g h ↦ ?_
  rw [← eq_infinitesimalLiftRaw_adjointCocycleOfLift hρ (g * h),
    ← eq_infinitesimalLiftRaw_adjointCocycleOfLift hρ g,
    ← eq_infinitesimalLiftRaw_adjointCocycleOfLift hρ h, _root_.map_mul]

/-- Extracting the defect cocycle of `infinitesimalLiftOfCocycle hc` recovers $c$. -/
theorem adjointCocycleOfLift_infinitesimalLiftOfCocycle {ρ₀ : G →* GL n R}
    {c : G → Matrix n n R} (hc : IsAdjointCocycle ρ₀ c) :
    adjointCocycleOfLift ρ₀ (infinitesimalLiftOfCocycle hc) = c := by
  funext g
  rw [adjointCocycleOfLift_apply, infinitesimalLiftOfCocycle_apply, _root_.map_inv,
    mul_inv_cancel_right, snd_map_val_oneAddEps]

/-- Rebuilding the infinitesimal lift from `adjointCocycleOfLift ρ₀ ρ` recovers $\rho$. -/
theorem infinitesimalLiftOfCocycle_adjointCocycleOfLift {ρ₀ : G →* GL n R}
    {ρ : G →* GL n (DualNumber R)} (hρ : IsInfinitesimalLift ρ₀ ρ) :
    infinitesimalLiftOfCocycle (isAdjointCocycle_adjointCocycleOfLift hρ) = ρ := by
  ext g : 1
  exact (eq_infinitesimalLiftRaw_adjointCocycleOfLift hρ g).symm

/-- **Mazur's cocycle bijection**: explicit equivalence between infinitesimal lifts
$\rho : G \to \mathrm{GL}_n(R[\varepsilon])$ of $\bar{\rho}$ and adjoint $1$-cocycles
$c : G \to M_n(R)$ for $\bar{\rho}$. -/
def infinitesimalLiftEquivAdjointCocycle (ρ₀ : G →* GL n R) :
    {ρ : G →* GL n (DualNumber R) // IsInfinitesimalLift ρ₀ ρ} ≃
      {c : G → Matrix n n R // IsAdjointCocycle ρ₀ c} where
  toFun ρ := ⟨adjointCocycleOfLift ρ₀ ρ.1, isAdjointCocycle_adjointCocycleOfLift ρ.2⟩
  invFun c := ⟨infinitesimalLiftOfCocycle c.2, isInfinitesimalLift_infinitesimalLiftOfCocycle c.2⟩
  left_inv ρ := Subtype.ext (infinitesimalLiftOfCocycle_adjointCocycleOfLift ρ.2)
  right_inv c := Subtype.ext (adjointCocycleOfLift_infinitesimalLiftOfCocycle c.2)

/-- Forward evaluation of `infinitesimalLiftEquivAdjointCocycle` extracts
`adjointCocycleOfLift ρ₀ ρ.1`. -/
@[simp, grind =]
theorem coe_infinitesimalLiftEquivAdjointCocycle_apply (ρ₀ : G →* GL n R)
    (ρ : {ρ : G →* GL n (DualNumber R) // IsInfinitesimalLift ρ₀ ρ}) :
    (infinitesimalLiftEquivAdjointCocycle ρ₀ ρ : G → Matrix n n R) =
      adjointCocycleOfLift ρ₀ ρ.1 :=
  rfl

/-- Inverse evaluation of `infinitesimalLiftEquivAdjointCocycle` constructs
`infinitesimalLiftOfCocycle c.2`. -/
@[simp, grind =]
theorem coe_infinitesimalLiftEquivAdjointCocycle_symm_apply (ρ₀ : G →* GL n R)
    (c : {c : G → Matrix n n R // IsAdjointCocycle ρ₀ c}) :
    ((infinitesimalLiftEquivAdjointCocycle ρ₀).symm c : G →* GL n (DualNumber R)) =
      infinitesimalLiftOfCocycle c.2 :=
  rfl

/-- Conjugating `infinitesimalLiftOfCocycle hc₁` by $U_\varepsilon(Y)$ produces
`infinitesimalLiftOfCocycle hc₂` pointwise on $G$ if and only if $c_2 - c_1$ equals the adjoint
coboundary $g \mapsto \bar{\rho}(g)\, Y\, \bar{\rho}(g)^{-1} - Y$. -/
theorem conj_oneAddEps_infinitesimalLiftOfCocycle_eq_iff {ρ₀ : G →* GL n R}
    {c₁ c₂ : G → Matrix n n R} (hc₁ : IsAdjointCocycle ρ₀ c₁) (hc₂ : IsAdjointCocycle ρ₀ c₂)
    (Y : Matrix n n R) :
    (∀ g, oneAddEps (-Y) * infinitesimalLiftOfCocycle hc₁ g * oneAddEps Y =
        infinitesimalLiftOfCocycle hc₂ g) ↔
      ∀ g, c₂ g - c₁ g = (ρ₀ g : Matrix n n R) * Y * (↑(ρ₀ g)⁻¹ : Matrix n n R) - Y := by
  refine forall_congr' fun g ↦ ?_
  rw [infinitesimalLiftOfCocycle_apply, infinitesimalLiftOfCocycle_apply,
    mul_assoc (oneAddEps (-Y)), mul_assoc (oneAddEps (c₁ g)), map_inlHom_mul_oneAddEps,
    ← mul_assoc (oneAddEps (c₁ g)), oneAddEps_mul_oneAddEps, ← mul_assoc (oneAddEps (-Y)),
    oneAddEps_mul_oneAddEps, mul_left_inj, oneAddEps_injective.eq_iff]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by
    have h' := eq_add_of_sub_eq h
    rw [h']
    abel⟩

/-- Two cocycle lifts are conjugate by some $U_\varepsilon(Y)$ if and only if their cocycles are
adjoint-cohomologous. -/
theorem exists_conj_oneAddEps_infinitesimalLiftOfCocycle_iff {ρ₀ : G →* GL n R}
    {c₁ c₂ : G → Matrix n n R} (hc₁ : IsAdjointCocycle ρ₀ c₁) (hc₂ : IsAdjointCocycle ρ₀ c₂) :
    (∃ Y : Matrix n n R,
        ∀ g, oneAddEps (-Y) * infinitesimalLiftOfCocycle hc₁ g * oneAddEps Y =
          infinitesimalLiftOfCocycle hc₂ g) ↔
      AreAdjointCohomologous ρ₀ c₁ c₂ := by
  rw [areAdjointCohomologous_iff]
  exact exists_congr (conj_oneAddEps_infinitesimalLiftOfCocycle_eq_iff hc₁ hc₂)

/-- Strict equivalence of infinitesimal lifts modulo $\ker(\mathrm{GL}_n(\mathrm{fst}))$ coincides
with adjoint cohomology of their associated $1$-cocycles. -/
theorem exists_ker_conj_infinitesimalLiftOfCocycle_iff {ρ₀ : G →* GL n R}
    {c₁ c₂ : G → Matrix n n R} (hc₁ : IsAdjointCocycle ρ₀ c₁) (hc₂ : IsAdjointCocycle ρ₀ c₂) :
    (∃ k ∈ (map (n := n) (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R)).ker,
        ∀ g, k⁻¹ * infinitesimalLiftOfCocycle hc₁ g * k =
          infinitesimalLiftOfCocycle hc₂ g) ↔
      AreAdjointCohomologous ρ₀ c₁ c₂ := by
  rw [← exists_conj_oneAddEps_infinitesimalLiftOfCocycle_iff hc₁ hc₂]
  constructor
  · rintro ⟨k, hk, hconj⟩
    obtain ⟨Y, rfl⟩ := mem_ker_map_fstHom_iff.mp hk
    exact ⟨Y, fun g ↦ by rw [oneAddEps_neg]; exact hconj g⟩
  · rintro ⟨Y, hY⟩
    exact ⟨oneAddEps Y, mem_ker_map_fstHom_iff.mpr ⟨Y, rfl⟩,
      fun g ↦ by rw [inv_oneAddEps]; exact hY g⟩

/-- At a single element $g \in G$, the determinant of `infinitesimalLiftOfCocycle hc g` equals
$\mathrm{inl}(\det \bar{\rho}(g))$ if and only if $\mathrm{tr}(c(g)) = 0$. -/
theorem det_infinitesimalLiftOfCocycle_eq_inl_iff {ρ₀ : G →* GL n R} {c : G → Matrix n n R}
    (hc : IsAdjointCocycle ρ₀ c) (g : G) :
    ((infinitesimalLiftOfCocycle hc g : GL n (DualNumber R)) : Matrix n n (DualNumber R)).det =
        TrivSqZeroExt.inl ((ρ₀ g : Matrix n n R).det) ↔
      (c g).trace = 0 := by
  have hinl_det :
      ((map (TrivSqZeroExt.inlHom R R) (ρ₀ g) : GL n (DualNumber R)) :
          Matrix n n (DualNumber R)).det =
        TrivSqZeroExt.inl ((ρ₀ g : Matrix n n R).det) := by
    change (RingHom.mapMatrix (TrivSqZeroExt.inlHom R R) (ρ₀ g : Matrix n n R)).det =
      TrivSqZeroExt.inlHom R R ((ρ₀ g : Matrix n n R).det)
    rw [RingHom.map_det]
  rw [infinitesimalLiftOfCocycle_apply, coe_mul, Matrix.det_mul, det_oneAddEps, hinl_det, add_mul,
    one_mul, TrivSqZeroExt.inr_mul_inl, op_smul_eq_smul, smul_eq_mul, add_eq_left]
  have hunit : IsUnit ((ρ₀ g : Matrix n n R).det) := (ρ₀ g).det.isUnit
  constructor
  · intro h
    have hmul : (ρ₀ g : Matrix n n R).det * (c g).trace = 0 :=
      TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero R).symm)
    exact (hunit.mul_right_eq_zero).mp hmul
  · intro h
    rw [h, mul_zero, TrivSqZeroExt.inr_zero]

/-- An infinitesimal cocycle lift $\rho_c$ preserves determinants relative to $\bar{\rho}$ across
all $g \in G$ if and only if $\mathrm{tr}(c(g)) = 0$ for all $g \in G$. -/
theorem forall_det_infinitesimalLiftOfCocycle_eq_inl_iff {ρ₀ : G →* GL n R}
    {c : G → Matrix n n R} (hc : IsAdjointCocycle ρ₀ c) :
    (∀ g, ((infinitesimalLiftOfCocycle hc g : GL n (DualNumber R)) :
        Matrix n n (DualNumber R)).det =
        TrivSqZeroExt.inl ((ρ₀ g : Matrix n n R).det)) ↔
      ∀ g, (c g).trace = 0 :=
  forall_congr' (det_infinitesimalLiftOfCocycle_eq_inl_iff hc)

end MazurCocycle

section Witnesses

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- On `Multiplicative ℤ` equipped with the trivial residual representation $\bar{\rho} = 1$, the
integer scalar map $k \mapsto k \cdot I_n$ is an adjoint $1$-cocycle. -/
theorem isAdjointCocycle_zsmul_one :
    IsAdjointCocycle (1 : Multiplicative ℤ →* GL n R)
      (fun k : Multiplicative ℤ ↦ k.toAdd • (1 : Matrix n n R)) := by
  rw [isAdjointCocycle_iff]
  intro g h
  simp [toAdd_mul]

/-- Over a nontrivial commutative ring and nonempty index set, the integer scalar map
$k \mapsto k \cdot I_n$ on `Multiplicative ℤ` is nonzero. -/
private theorem zsmul_one_ne_zero {m : Type*} [DecidableEq m] [Nontrivial R] [Nonempty m] :
    (fun k : Multiplicative ℤ ↦ k.toAdd • (1 : Matrix m m R)) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty m›
  intro h
  have h1 := congr_arg (fun f : Multiplicative ℤ → Matrix m m R ↦ f (Multiplicative.ofAdd 1) i i) h
  simp at h1

/-- Non-vacuity witness: over any nontrivial commutative ring and nonempty finite index set, the
trivial representation on `Multiplicative ℤ` admits a nonzero adjoint $1$-cocycle. -/
theorem exists_isAdjointCocycle_multiplicative_int_ne_zero [Nontrivial R] [Nonempty n] :
    ∃ c : Multiplicative ℤ → Matrix n n R,
      IsAdjointCocycle (1 : Multiplicative ℤ →* GL n R) c ∧ c ≠ 0 :=
  ⟨_, isAdjointCocycle_zsmul_one, zsmul_one_ne_zero⟩

/-- Over a nontrivial commutative ring and nonempty finite index set, the constant map
$k \mapsto I_n$ on `Multiplicative ℤ` is not an adjoint $1$-cocycle for $\bar{\rho} = 1$. -/
theorem not_isAdjointCocycle_const_one [Nontrivial R] [Nonempty n] :
    ¬ IsAdjointCocycle (1 : Multiplicative ℤ →* GL n R)
        (fun _ : Multiplicative ℤ ↦ (1 : Matrix n n R)) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  intro hc
  have h0 := congr_arg (fun M : Matrix n n R ↦ M i i) hc.map_one
  simp at h0

/-- Non-tautology witness: over any nontrivial commutative ring and nonempty finite index set, not
every map `Multiplicative ℤ → Matrix n n R` is an adjoint $1$-cocycle for $\bar{\rho} = 1$. -/
theorem exists_not_isAdjointCocycle_multiplicative_int [Nontrivial R] [Nonempty n] :
    ∃ c : Multiplicative ℤ → Matrix n n R,
      ¬ IsAdjointCocycle (1 : Multiplicative ℤ →* GL n R) c :=
  ⟨fun _ ↦ 1, not_isAdjointCocycle_const_one⟩

/-- Non-tautology witness for adjoint cohomology: over any nontrivial commutative ring and nonempty
finite index set, the cocycle $k \mapsto k \cdot I_n$ on `Multiplicative ℤ` is not
adjoint-cohomologous to $0$ under $\bar{\rho} = 1$. -/
theorem not_areAdjointCohomologous_zsmul_one_zero [Nontrivial R] [Nonempty n] :
    ¬ AreAdjointCohomologous (1 : Multiplicative ℤ →* GL n R)
        (fun k : Multiplicative ℤ ↦ k.toAdd • (1 : Matrix n n R)) 0 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  rintro ⟨Y, hY⟩
  have h1 := hY (Multiplicative.ofAdd 1)
  simp only [Pi.zero_apply, toAdd_ofAdd, one_zsmul, zero_sub, MonoidHom.one_apply, inv_one,
    coe_one, one_mul, mul_one, sub_self, neg_eq_zero] at h1
  have hii := congr_arg (fun M : Matrix n n R ↦ M i i) h1
  simp at hii

/-- Non-vacuity witness for infinitesimal lifts: over any nontrivial commutative ring and nonempty
finite index set, the trivial representation on `Multiplicative ℤ` admits a nontrivial
infinitesimal lift $\rho \ne 1$. -/
theorem exists_isInfinitesimalLift_multiplicative_int_ne_one [Nontrivial R] [Nonempty n] :
    ∃ ρ : Multiplicative ℤ →* GL n (DualNumber R),
      IsInfinitesimalLift (1 : Multiplicative ℤ →* GL n R) ρ ∧ ρ ≠ 1 := by
  refine ⟨infinitesimalLiftOfCocycle isAdjointCocycle_zsmul_one,
    isInfinitesimalLift_infinitesimalLiftOfCocycle isAdjointCocycle_zsmul_one, ?_⟩
  intro hρ
  have hc := congr_arg (adjointCocycleOfLift (1 : Multiplicative ℤ →* GL n R)) hρ
  rw [adjointCocycleOfLift_infinitesimalLiftOfCocycle] at hc
  refine zsmul_one_ne_zero (m := n) (R := R) ?_
  rw [hc]
  funext k
  ext i j
  simp [Matrix.one_apply, apply_ite TrivSqZeroExt.snd]

/-- Non-tautology witness for `IsInfinitesimalLift`: over any nontrivial commutative ring $R$, the
trivial homomorphism $1 : \mathrm{GL}_2(R) \to \mathrm{GL}_2(R[\varepsilon])$ is not an
infinitesimal lift of $\mathrm{id}_{\mathrm{GL}_2(R)}$. -/
theorem exists_not_isInfinitesimalLift_fin_two [Nontrivial R] :
    ∃ ρ : GL (Fin 2) R →* GL (Fin 2) (DualNumber R),
      ¬ IsInfinitesimalLift (MonoidHom.id (GL (Fin 2) R)) ρ := by
  refine ⟨1, fun h ↦ ?_⟩
  let E : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
  have hE2 : E * E = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  let u : GL (Fin 2) R :=
    ⟨1 + E, 1 - E,
      by rw [add_mul, one_mul, mul_sub, mul_one, hE2, sub_zero]; abel,
      by rw [sub_mul, one_mul, mul_add, mul_one, hE2, add_zero]; abel⟩
  have hu := h.map_fstHom_apply u
  simp only [MonoidHom.one_apply, _root_.map_one, MonoidHom.id_apply] at hu
  have h01 := congr_arg (fun g : GL (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R) 0 1) hu.symm
  simp [u, E] at h01

end Witnesses

end Matrix.GeneralLinearGroup
