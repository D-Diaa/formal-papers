module

public import PaperLib.Algebra.NonAssociative.Bol.Representation

/-!
# Bol (2,3)-Cocycles, Semidirect Extensions, and Cotangent T*-Extensions

Cohomological theory of `(2, 3)`-cocycles, semidirect left Bol extensions, and cotangent
`T*`-extensions over arbitrary commutative rings `R`:

1. **`(2, 3)`-cocycles and semidirect Bol extensions**: `PaperLib.LinearMap.IsBolTwoThreeCocycle`,
   `PaperLib.LinearMap.isBolTwoThreeCocycle_zero`, `PaperLib.LinearMap.semidirectMul`,
   `PaperLib.LinearMap.semidirectTri`, and the cocycle criterion
   `PaperLib.LinearMap.isLeftBol_semidirect_iff`.
2. **`T*`-extensions, canonical hyperbolic form, and shifted quadratic form**:
   `PaperLib.LinearMap.tstarMul`, `PaperLib.LinearMap.tstarTri`,
   `PaperLib.LinearMap.isLeftBol_tstar_iff`, `PaperLib.LinearMap.isLeftBol_tstar_of_quadratic`,
   `PaperLib.LinearMap.tstarHyperbolicForm`, `PaperLib.LinearMap.tstarShiftedForm`, weak
   nondegeneracy from point separation or quadratic nondegeneracy, and strong nondegeneracy
   (`PaperLib.LinearMap.tstarHyperbolicFormDualEquiv`,
   `PaperLib.LinearMap.tstarShiftedFormDualEquiv`) for reflexive modules.
3. **Invariance criteria and right/left `T*`-invariance equivalence**:
   `PaperLib.LinearMap.IsTstarNuInvariant`, `PaperLib.LinearMap.IsTstarOmegaRightInvariant`,
   `PaperLib.LinearMap.IsTstarOmegaLeftInvariant`, the quadraticity equivalences
   `PaperLib.LinearMap.isQuadraticBol_tstarHyperbolic_iff` and
   `PaperLib.LinearMap.isQuadraticBol_tstarShifted_iff`, and Helgason-type equivalence of
   `IsTstarOmegaRightInvariant` and `IsTstarOmegaLeftInvariant`.

## Main declarations

* `PaperLib.LinearMap.IsBolTwoThreeCocycle`, `PaperLib.LinearMap.isBolTwoThreeCocycle_zero`,
  `PaperLib.LinearMap.semidirectMul`, `PaperLib.LinearMap.semidirectTri`,
  `PaperLib.LinearMap.isLeftBol_semidirect_iff`
* `PaperLib.LinearMap.tstarMul`, `PaperLib.LinearMap.tstarTri`,
  `PaperLib.LinearMap.isLeftBol_tstar_iff`, `PaperLib.LinearMap.isLeftBol_tstar_of_quadratic`
* `PaperLib.LinearMap.tstarHyperbolicForm`, `PaperLib.LinearMap.tstarHyperbolicFormDualEquiv`,
  `PaperLib.LinearMap.tstarShiftedForm`, `PaperLib.LinearMap.tstarShiftedFormDualEquiv`
* `PaperLib.LinearMap.IsTstarNuInvariant`, `PaperLib.LinearMap.IsTstarOmegaRightInvariant`,
  `PaperLib.LinearMap.IsTstarOmegaLeftInvariant`,
  `PaperLib.LinearMap.isQuadraticBol_tstarHyperbolic_iff`,
  `PaperLib.LinearMap.isQuadraticBol_tstarShifted_iff`
* `PaperLib.LinearMap.isTstarOmegaRightInvariant_implies_left`,
  `PaperLib.LinearMap.isTstarOmegaRightInvariant_iff_left_of_invertible_two`,
  `PaperLib.LinearMap.isTstarOmegaRightInvariant_iff_left_of_isAddTorsionFree`
-/

public section

open _root_.LinearMap (BilinForm mk₂_apply)

/-! ### Part 1: (2, 3)-Cocycles and Semidirect Bol Extensions -/

namespace PaperLib.LinearMap

section CocycleAndSemidirect

variable {R T V : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module R V]

/-- A `(2, 3)`-cocycle `(nu, omega)` on a left Bol algebra `(mul, tri)` with values in a
representation `(V, rho, theta, Dtheta)`. -/
class IsBolTwoThreeCocycle (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (rho : T →ₗ[R] Module.End R V) (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V)
    (nu : T →ₗ[R] T →ₗ[R] V) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V) : Prop where
  /-- Alternating axiom `(C01)`: `nu x x = 0`. -/
  nu_self : ∀ x : T, nu x x = 0
  /-- Left alternating axiom `(C02)`: `omega x x z = 0`. -/
  omega_self_left : ∀ x z : T, omega x x z = 0
  /-- Cyclic axiom `(C1)`: `omega x y z + omega y z x + omega z x y = 0`. -/
  omega_cycle : ∀ x y z : T, omega x y z + omega y z x + omega z x y = 0
  /-- Ternary cocycle axiom `(C2)`. -/
  omega_cocycle : ∀ u v x y z : T,
    omega u v (tri x y z) + Dtheta u v (omega x y z) =
      omega (tri u v x) y z + omega x (tri u v y) z + omega x y (tri u v z) +
        theta y z (omega u v x) - theta x z (omega u v y) + Dtheta x y (omega u v z)
  /-- Mixed binary-ternary cocycle axiom `(C3)`. -/
  nu_omega_cocycle : ∀ u v x y : T,
    omega u v (mul x y) + Dtheta u v (nu x y) =
      nu (tri u v x) y - rho y (omega u v x) + nu x (tri u v y) + rho x (omega u v y) +
        omega x y (mul u v) + Dtheta x y (nu u v) - nu (mul x y) (mul u v) -
        rho (mul x y) (nu u v) + rho (mul u v) (nu x y)

theorem isBolTwoThreeCocycle_def (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (rho : T →ₗ[R] Module.End R V) (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V)
    (nu : T →ₗ[R] T →ₗ[R] V) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V) :
    IsBolTwoThreeCocycle mul tri rho theta Dtheta nu omega ↔
      (∀ x : T, nu x x = 0) ∧
      (∀ x z : T, omega x x z = 0) ∧
      (∀ x y z : T, omega x y z + omega y z x + omega z x y = 0) ∧
      (∀ u v x y z : T,
        omega u v (tri x y z) + Dtheta u v (omega x y z) =
          omega (tri u v x) y z + omega x (tri u v y) z + omega x y (tri u v z) +
            theta y z (omega u v x) - theta x z (omega u v y) + Dtheta x y (omega u v z)) ∧
      (∀ u v x y : T,
        omega u v (mul x y) + Dtheta u v (nu x y) =
          nu (tri u v x) y - rho y (omega u v x) + nu x (tri u v y) + rho x (omega u v y) +
            omega x y (mul u v) + Dtheta x y (nu u v) - nu (mul x y) (mul u v) -
            rho (mul x y) (nu u v) + rho (mul u v) (nu x y)) :=
  ⟨fun h ↦ ⟨h.nu_self, h.omega_self_left, h.omega_cycle, h.omega_cocycle, h.nu_omega_cocycle⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

@[grind =] theorem isBolTwoThreeCocycle_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (rho : T →ₗ[R] Module.End R V)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) (nu : T →ₗ[R] T →ₗ[R] V)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V) :
    IsBolTwoThreeCocycle mul tri rho theta Dtheta nu omega ↔
      (∀ x : T, nu x x = 0) ∧
      (∀ x z : T, omega x x z = 0) ∧
      (∀ x y z : T, omega x y z + omega y z x + omega z x y = 0) ∧
      (∀ u v x y z : T,
        omega u v (tri x y z) + Dtheta u v (omega x y z) =
          omega (tri u v x) y z + omega x (tri u v y) z + omega x y (tri u v z) +
            theta y z (omega u v x) - theta x z (omega u v y) + Dtheta x y (omega u v z)) ∧
      (∀ u v x y : T,
        omega u v (mul x y) + Dtheta u v (nu x y) =
          nu (tri u v x) y - rho y (omega u v x) + nu x (tri u v y) + rho x (omega u v y) +
            omega x y (mul u v) + Dtheta x y (nu u v) - nu (mul x y) (mul u v) -
            rho (mul x y) (nu u v) + rho (mul u v) (nu x y)) :=
  isBolTwoThreeCocycle_def mul tri rho theta Dtheta nu omega

/-- Skew-symmetry `nu y x = -nu x y` derived from `(C01)`. -/
theorem IsBolTwoThreeCocycle.nu_skew {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V} {nu : T →ₗ[R] T →ₗ[R] V}
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V}
    (hc : IsBolTwoThreeCocycle mul tri rho theta Dtheta nu omega) (x y : T) :
    nu y x = -nu x y := by
  have hxy := hc.nu_self (x + y)
  simp only [map_add, _root_.LinearMap.add_apply, hc.nu_self x, hc.nu_self y, zero_add,
    add_zero] at hxy
  exact eq_neg_of_add_eq_zero_left hxy

/-- Left skew-symmetry `omega y x z = -omega x y z` derived from `(C02)`. -/
theorem IsBolTwoThreeCocycle.omega_skew_left {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V} {nu : T →ₗ[R] T →ₗ[R] V}
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V}
    (hc : IsBolTwoThreeCocycle mul tri rho theta Dtheta nu omega) (x y z : T) :
    omega y x z = -omega x y z := by
  have hxy := hc.omega_self_left (x + y) z
  simp only [map_add, _root_.LinearMap.add_apply, hc.omega_self_left x z, hc.omega_self_left y z,
    zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_left hxy

/-- The zero `(2, 3)`-cocycle `(0, 0)`. -/
theorem isBolTwoThreeCocycle_zero (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (rho : T →ₗ[R] Module.End R V) (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsBolTwoThreeCocycle mul tri rho theta Dtheta 0 0 where
  nu_self _ := rfl
  omega_self_left _ _ := rfl
  omega_cycle _ _ _ := by simp
  omega_cocycle _ _ _ _ _ := by simp
  nu_omega_cocycle _ _ _ _ := by simp

/-- Binary product on the semidirect extension `T × V`:
`(x, p) * (y, q) = (mul x y, nu x y + rho x q - rho y p)`. -/
@[expose] def semidirectMul (mul : T →ₗ[R] T →ₗ[R] T) (rho : T →ₗ[R] Module.End R V)
    (nu : T →ₗ[R] T →ₗ[R] V) : (T × V) →ₗ[R] (T × V) →ₗ[R] (T × V) :=
  _root_.LinearMap.mk₂ R
    (fun a b : T × V ↦ (mul a.1 b.1, nu a.1 b.1 + rho a.1 b.2 - rho b.1 a.2))
    (fun a₁ a₂ b ↦ Prod.ext (by simp) (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, _root_.LinearMap.add_apply]
      abel))
    (fun r a b ↦ Prod.ext (by simp) (by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, _root_.LinearMap.smul_apply, smul_sub,
        smul_add]))
    (fun a b₁ b₂ ↦ Prod.ext (by simp) (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, _root_.LinearMap.add_apply]
      abel))
    (fun r a b ↦ Prod.ext (by simp) (by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, _root_.LinearMap.smul_apply, smul_sub,
        smul_add]))

theorem semidirectMul_def (mul : T →ₗ[R] T →ₗ[R] T) (rho : T →ₗ[R] Module.End R V)
    (nu : T →ₗ[R] T →ₗ[R] V) (x y : T) (p q : V) :
    semidirectMul mul rho nu (x, p) (y, q) = (mul x y, nu x y + rho x q - rho y p) := rfl

@[simp, grind =] theorem semidirectMul_apply (mul : T →ₗ[R] T →ₗ[R] T)
    (rho : T →ₗ[R] Module.End R V) (nu : T →ₗ[R] T →ₗ[R] V) (a b : T × V) :
    semidirectMul mul rho nu a b = (mul a.1 b.1, nu a.1 b.1 + rho a.1 b.2 - rho b.1 a.2) := rfl

/-- Ternary bracket on the semidirect extension `T × V`:
`tri (x, p) (y, q) (z, r) = (tri x y z, omega x y z + theta y z p - theta x z q + Dtheta x y r)`.
-/
@[expose] def semidirectTri (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V) :
    (T × V) →ₗ[R] (T × V) →ₗ[R] (T × V) →ₗ[R] (T × V) where
  toFun a := _root_.LinearMap.mk₂ R
    (fun b c : T × V ↦
      (tri a.1 b.1 c.1,
        omega a.1 b.1 c.1 + theta b.1 c.1 a.2 - theta a.1 c.1 b.2 + Dtheta a.1 b.1 c.2))
    (fun b₁ b₂ c ↦ Prod.ext (by simp) (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, _root_.LinearMap.add_apply]
      abel))
    (fun r b c ↦ Prod.ext (by simp) (by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, _root_.LinearMap.smul_apply, smul_add,
        smul_sub]))
    (fun b c₁ c₂ ↦ Prod.ext (by simp) (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, _root_.LinearMap.add_apply]
      abel))
    (fun r b c ↦ Prod.ext (by simp) (by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, _root_.LinearMap.smul_apply, smul_add,
        smul_sub]))
  map_add' a₁ a₂ := _root_.LinearMap.ext fun b ↦ _root_.LinearMap.ext fun c ↦ Prod.ext (by simp) (by
    simp only [_root_.LinearMap.add_apply, mk₂_apply, Prod.fst_add, Prod.snd_add, map_add]
    abel)
  map_smul' r a := _root_.LinearMap.ext fun b ↦ _root_.LinearMap.ext fun c ↦ Prod.ext (by simp) (by
    simp only [_root_.LinearMap.smul_apply, mk₂_apply, Prod.smul_fst, Prod.smul_snd, map_smul,
      RingHom.id_apply, smul_add, smul_sub])

theorem semidirectTri_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V)
    (x y z : T) (p q r : V) :
    semidirectTri tri theta Dtheta omega (x, p) (y, q) (z, r) =
      (tri x y z, omega x y z + theta y z p - theta x z q + Dtheta x y r) := rfl

@[simp, grind =] theorem semidirectTri_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V)
    (a b c : T × V) :
    semidirectTri tri theta Dtheta omega a b c =
      (tri a.1 b.1 c.1,
        omega a.1 b.1 c.1 + theta b.1 c.1 a.2 - theta a.1 c.1 b.2 + Dtheta a.1 b.1 c.2) := rfl

private lemma semidirect_t2_snd {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V} {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V}
    (hR : IsLTSRepresentation tri theta Dtheta) (u v x y z : T × V) :
    (semidirectTri tri theta Dtheta omega u v (semidirectTri tri theta Dtheta omega x y z)).2 -
      ((semidirectTri tri theta Dtheta omega (semidirectTri tri theta Dtheta omega u v x) y z).2 +
       (semidirectTri tri theta Dtheta omega x (semidirectTri tri theta Dtheta omega u v y) z).2 +
       (semidirectTri tri theta Dtheta omega x y
         (semidirectTri tri theta Dtheta omega u v z)).2) =
      (omega u.1 v.1 (tri x.1 y.1 z.1) + Dtheta u.1 v.1 (omega x.1 y.1 z.1)) -
      (omega (tri u.1 v.1 x.1) y.1 z.1 + omega x.1 (tri u.1 v.1 y.1) z.1 +
        omega x.1 y.1 (tri u.1 v.1 z.1) + theta y.1 z.1 (omega u.1 v.1 x.1) -
        theta x.1 z.1 (omega u.1 v.1 y.1) + Dtheta x.1 y.1 (omega u.1 v.1 z.1)) := by
  have h31 := congrArg (fun E : Module.End R V ↦ E z.2) (hR.lie_dtheta_dtheta u.1 v.1 x.1 y.1)
  have h32a := congrArg (fun E : Module.End R V ↦ E x.2) (hR.lie_dtheta_theta u.1 v.1 y.1 z.1)
  have h32b := congrArg (fun E : Module.End R V ↦ E y.2) (hR.lie_dtheta_theta u.1 v.1 x.1 z.1)
  have h33a := congrArg (fun E : Module.End R V ↦ E u.2) (hR.theta_tri v.1 x.1 y.1 z.1)
  have h33b := congrArg (fun E : Module.End R V ↦ E v.2) (hR.theta_tri u.1 x.1 y.1 z.1)
  simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
    _root_.LinearMap.add_apply]
    at h31 h32a h32b h33a h33b
  simp only [semidirectTri_apply, map_add, map_sub]
  have e31 : Dtheta u.1 v.1 (Dtheta x.1 y.1 z.2) - Dtheta x.1 y.1 (Dtheta u.1 v.1 z.2) =
      Dtheta (tri u.1 v.1 x.1) y.1 z.2 + Dtheta x.1 (tri u.1 v.1 y.1) z.2 := h31
  have e32a : Dtheta u.1 v.1 (theta y.1 z.1 x.2) - theta y.1 z.1 (Dtheta u.1 v.1 x.2) =
      theta (tri u.1 v.1 y.1) z.1 x.2 + theta y.1 (tri u.1 v.1 z.1) x.2 := h32a
  have e32b : Dtheta u.1 v.1 (theta x.1 z.1 y.2) - theta x.1 z.1 (Dtheta u.1 v.1 y.2) =
      theta (tri u.1 v.1 x.1) z.1 y.2 + theta x.1 (tri u.1 v.1 z.1) y.2 := h32b
  rw [h33a, h33b]
  have e31' : Dtheta u.1 v.1 (Dtheta x.1 y.1 z.2) =
      Dtheta x.1 y.1 (Dtheta u.1 v.1 z.2) + Dtheta (tri u.1 v.1 x.1) y.1 z.2 +
        Dtheta x.1 (tri u.1 v.1 y.1) z.2 :=
    sub_eq_zero.mp (by rw [← sub_eq_zero.mpr e31]; abel)
  have e32a' : Dtheta u.1 v.1 (theta y.1 z.1 x.2) =
      theta y.1 z.1 (Dtheta u.1 v.1 x.2) + theta (tri u.1 v.1 y.1) z.1 x.2 +
        theta y.1 (tri u.1 v.1 z.1) x.2 :=
    sub_eq_zero.mp (by rw [← sub_eq_zero.mpr e32a]; abel)
  have e32b' : Dtheta u.1 v.1 (theta x.1 z.1 y.2) =
      theta x.1 z.1 (Dtheta u.1 v.1 y.2) + theta (tri u.1 v.1 x.1) z.1 y.2 +
        theta x.1 (tri u.1 v.1 z.1) y.2 :=
    sub_eq_zero.mp (by rw [← sub_eq_zero.mpr e32b]; abel)
  rw [e31', e32a', e32b']
  abel

private lemma semidirect_t3_snd {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {rho : T →ₗ[R] Module.End R V} {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    {nu : T →ₗ[R] T →ₗ[R] V} {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V}
    (hR : IsBolRepresentation mul tri rho theta Dtheta) (u v x y : T × V) :
    (semidirectTri tri theta Dtheta omega u v (semidirectMul mul rho nu x y)).2 -
      ((semidirectMul mul rho nu (semidirectTri tri theta Dtheta omega u v x) y).2 +
       (semidirectMul mul rho nu x (semidirectTri tri theta Dtheta omega u v y)).2 +
       (semidirectTri tri theta Dtheta omega x y (semidirectMul mul rho nu u v)).2 -
       (semidirectMul mul rho nu (semidirectMul mul rho nu x y)
         (semidirectMul mul rho nu u v)).2) =
      (omega u.1 v.1 (mul x.1 y.1) + Dtheta u.1 v.1 (nu x.1 y.1)) -
      (nu (tri u.1 v.1 x.1) y.1 - rho y.1 (omega u.1 v.1 x.1) + nu x.1 (tri u.1 v.1 y.1) +
        rho x.1 (omega u.1 v.1 y.1) + omega x.1 y.1 (mul u.1 v.1) + Dtheta x.1 y.1 (nu u.1 v.1) -
        nu (mul x.1 y.1) (mul u.1 v.1) - rho (mul x.1 y.1) (nu u.1 v.1) +
        rho (mul u.1 v.1) (nu x.1 y.1)) := by
  have h21a := congrArg (fun E : Module.End R V ↦ E x.2) (hR.lie_dtheta_rho u.1 v.1 y.1)
  have h21b := congrArg (fun E : Module.End R V ↦ E y.2) (hR.lie_dtheta_rho u.1 v.1 x.1)
  have h22a := congrArg (fun E : Module.End R V ↦ E u.2) (hR.theta_mul v.1 x.1 y.1)
  have h22b := congrArg (fun E : Module.End R V ↦ E v.2) (hR.theta_mul u.1 x.1 y.1)
  simp only [Ring.lie_def, mul_apply_eq_comp, _root_.LinearMap.sub_apply,
    _root_.LinearMap.add_apply]
    at h21a h21b h22a h22b
  simp only [semidirectTri_apply, semidirectMul_apply, map_add, map_sub]
  have e21a : Dtheta u.1 v.1 (rho y.1 x.2) =
      rho y.1 (Dtheta u.1 v.1 x.2) + rho (tri u.1 v.1 y.1) x.2 + rho (mul u.1 v.1) (rho y.1 x.2) -
        theta y.1 (mul u.1 v.1) x.2 :=
    sub_eq_zero.mp (by rw [← sub_eq_zero.mpr h21a]; abel)
  have e21b : Dtheta u.1 v.1 (rho x.1 y.2) =
      rho x.1 (Dtheta u.1 v.1 y.2) + rho (tri u.1 v.1 x.1) y.2 + rho (mul u.1 v.1) (rho x.1 y.2) -
        theta x.1 (mul u.1 v.1) y.2 :=
    sub_eq_zero.mp (by rw [← sub_eq_zero.mpr h21b]; abel)
  rw [h22a, h22b, e21a, e21b]
  abel

/-- **Cocycle criterion for semidirect Bol extensions**: `T × V` with
`(semidirectMul, semidirectTri)` is a left Bol algebra iff `(nu, omega)` is a `(2, 3)`-cocycle.
-/
theorem isLeftBol_semidirect_iff (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    [hL : IsLeftBol mul tri] {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    [hR : IsBolRepresentation mul tri rho theta Dtheta]
    (nu : T →ₗ[R] T →ₗ[R] V) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V) :
    IsLeftBol (semidirectMul mul rho nu) (semidirectTri tri theta Dtheta omega) ↔
      IsBolTwoThreeCocycle mul tri rho theta Dtheta nu omega := by
  rw [isLeftBol_iff, isBolTwoThreeCocycle_iff]
  constructor
  · rintro ⟨ht01, ht02, ht1, ht2, ht3⟩
    refine ⟨fun x ↦ ?_, fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_, fun u v x y ↦ ?_⟩
    · have h := congrArg Prod.snd (ht01 (x, 0))
      simpa using h
    · have h := congrArg Prod.snd (ht02 (x, 0) (z, 0))
      simpa using h
    · have h := congrArg Prod.snd (ht1 (x, 0) (y, 0) (z, 0))
      simpa using h
    · have h := congrArg Prod.snd (ht2 (u, 0) (v, 0) (x, 0) (y, 0) (z, 0))
      simp only [semidirectTri_apply, Prod.snd_add, map_zero, add_zero, sub_zero] at h
      rw [h]
      abel
    · have h := congrArg Prod.snd (ht3 (u, 0) (v, 0) (x, 0) (y, 0))
      simp only [semidirectTri_apply, semidirectMul_apply, Prod.snd_add, Prod.snd_sub, map_zero,
        add_zero, sub_zero] at h
      rw [h]
      abel
  · rintro ⟨hc01, hc02, hc1, hc2, hc3⟩
    refine ⟨fun a ↦ Prod.ext (hL.mul_self a.1) ?_, fun a c ↦ Prod.ext (hL.tri_self_left a.1 c.1) ?_,
      fun a b c ↦ Prod.ext (hL.tri_cycle a.1 b.1 c.1) ?_,
      fun u v x y z ↦ Prod.ext (hL.tri_deriv u.1 v.1 x.1 y.1 z.1) ?_,
      fun u v x y ↦ Prod.ext (hL.bol_id u.1 v.1 x.1 y.1) ?_⟩
    · simp [hc01 a.1]
    · have h1 := hR.dtheta_add_theta_sub a.1 a.1
      have h1' : Dtheta a.1 a.1 = 0 := by
        calc Dtheta a.1 a.1 = Dtheta a.1 a.1 + theta a.1 a.1 - theta a.1 a.1 := by abel
          _ = 0 := h1
      change omega a.1 a.1 c.1 + theta a.1 c.1 a.2 - theta a.1 c.1 a.2 + Dtheta a.1 a.1 c.2 = 0
      rw [hc02 a.1 c.1, h1']
      simp
    · have h1 := fun p q ↦ hR.dtheta_eq p q
      simp only [Prod.snd_add, semidirectTri_apply, Prod.snd_zero, h1]
      rw [← sub_eq_zero, show
          (omega a.1 b.1 c.1 + theta b.1 c.1 a.2 - theta a.1 c.1 b.2 +
            (theta b.1 a.1 - theta a.1 b.1) c.2) +
          (omega b.1 c.1 a.1 + theta c.1 a.1 b.2 - theta b.1 a.1 c.2 +
            (theta c.1 b.1 - theta b.1 c.1) a.2) +
          (omega c.1 a.1 b.1 + theta a.1 b.1 c.2 - theta c.1 b.1 a.2 +
            (theta a.1 c.1 - theta c.1 a.1) b.2) - 0 =
          omega a.1 b.1 c.1 + omega b.1 c.1 a.1 + omega c.1 a.1 b.1 by
        simp only [_root_.LinearMap.sub_apply]; abel]
      exact hc1 a.1 b.1 c.1
    · apply eq_of_sub_eq_zero
      simp only [Prod.snd_add]
      rw [semidirect_t2_snd hR.toIsLTSRepresentation u v x y z, hc2 u.1 v.1 x.1 y.1 z.1, sub_self]
    · apply eq_of_sub_eq_zero
      simp only [Prod.snd_sub, Prod.snd_add]
      rw [semidirect_t3_snd hR u v x y, hc3 u.1 v.1 x.1 y.1, sub_self]

/-- Any `(2, 3)`-cocycle in a Bol representation equips `T × V` with a left Bol algebra structure.
-/
theorem IsBolTwoThreeCocycle.isLeftBol_semidirect {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {rho : T →ₗ[R] Module.End R V}
    {theta Dtheta : T →ₗ[R] T →ₗ[R] Module.End R V}
    {nu : T →ₗ[R] T →ₗ[R] V} {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] V}
    (hc : IsBolTwoThreeCocycle mul tri rho theta Dtheta nu omega)
    [IsLeftBol mul tri] [IsBolRepresentation mul tri rho theta Dtheta] :
    IsLeftBol (semidirectMul mul rho nu) (semidirectTri tri theta Dtheta omega) :=
  (isLeftBol_semidirect_iff mul tri nu omega).mpr hc

end CocycleAndSemidirect

end PaperLib.LinearMap

/-! ### Part 2: Cotangent T*-Extensions, Hyperbolic Form, and Shifted Quadratic Form -/

namespace PaperLib.LinearMap

section TstarExtensions

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- Binary operation on the `T*`-extension `T × Module.Dual R T`:
`(x, f) *_nu (y, g) = (mul x y, nu x y + f ∘ l(y) - g ∘ l(x))`. -/
@[expose] def tstarMul (mul : T →ₗ[R] T →ₗ[R] T) (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    (T × Module.Dual R T) →ₗ[R] (T × Module.Dual R T) →ₗ[R] (T × Module.Dual R T) :=
  semidirectMul mul (dualRho mul) nu

theorem tstarMul_eq_semidirectMul (mul : T →ₗ[R] T →ₗ[R] T)
    (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    tstarMul mul nu = semidirectMul mul (dualRho mul) nu := rfl

theorem tstarMul_def (mul : T →ₗ[R] T →ₗ[R] T) (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T)
    (x y : T) (f g : Module.Dual R T) :
    tstarMul mul nu (x, f) (y, g) = (mul x y, nu x y + f.comp (mul y) - g.comp (mul x)) := by
  refine Prod.ext rfl (_root_.LinearMap.ext fun z ↦ ?_)
  change (nu x y + dualRho mul x g - dualRho mul y f) z =
    (nu x y + f.comp (mul y) - g.comp (mul x)) z
  simp only [_root_.LinearMap.add_apply, _root_.LinearMap.sub_apply, dualRho_apply_apply,
    _root_.LinearMap.comp_apply]
  abel

@[simp, grind =] theorem tstarMul_apply (mul : T →ₗ[R] T →ₗ[R] T)
    (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) (a b : T × Module.Dual R T) :
    tstarMul mul nu a b = (mul a.1 b.1, nu a.1 b.1 + a.2.comp (mul b.1) - b.2.comp (mul a.1)) :=
  tstarMul_def mul nu a.1 b.1 a.2 b.2

/-- Ternary bracket on the `T*`-extension `T × Module.Dual R T`:
`semidirectTri tri (dualThetaSwap (ltsRightMulMap tri)) (dualDtheta (ltsLeftMul tri)) omega`. -/
@[expose] def tstarTri (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    (T × Module.Dual R T) →ₗ[R] (T × Module.Dual R T) →ₗ[R] (T × Module.Dual R T) →ₗ[R]
      (T × Module.Dual R T) :=
  semidirectTri tri (dualThetaSwap (ltsRightMulMap tri)) (dualDtheta (ltsLeftMul tri)) omega

theorem tstarTri_eq_semidirectTri (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    tstarTri tri omega =
      semidirectTri tri (dualThetaSwap (ltsRightMulMap tri)) (dualDtheta (ltsLeftMul tri)) omega :=
  rfl

theorem tstarTri_def (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) (x y z : T) (f g h : Module.Dual R T) :
    tstarTri tri omega (x, f) (y, g) (z, h) =
      (tri x y z, omega x y z + f.comp (ltsRightMul tri z y) - g.comp (ltsRightMul tri z x) -
        h.comp (ltsLeftMul tri x y)) := by
  refine Prod.ext rfl (_root_.LinearMap.ext fun u ↦ ?_)
  change (omega x y z + dualThetaSwap (ltsRightMulMap tri) y z f -
      dualThetaSwap (ltsRightMulMap tri) x z g + dualDtheta (ltsLeftMul tri) x y h) u =
    (omega x y z + f.comp (ltsRightMul tri z y) - g.comp (ltsRightMul tri z x) -
      h.comp (ltsLeftMul tri x y)) u
  simp only [_root_.LinearMap.add_apply, _root_.LinearMap.sub_apply, dualThetaSwap_apply_apply,
    ltsRightMulMap_apply, dualDtheta_apply_apply, ltsLeftMul_apply, _root_.LinearMap.comp_apply,
    ltsRightMul_apply]
  abel

@[simp, grind =] theorem tstarTri_apply (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) (a b c : T × Module.Dual R T) :
    tstarTri tri omega a b c =
      (tri a.1 b.1 c.1,
        omega a.1 b.1 c.1 + a.2.comp (ltsRightMul tri c.1 b.1) -
          b.2.comp (ltsRightMul tri c.1 a.1) - c.2.comp (ltsLeftMul tri a.1 b.1)) :=
  tstarTri_def tri omega a.1 b.1 c.1 a.2 b.2 c.2

/-- Explicit `L(y, x)` evaluation of `tstarTri` whenever `tri` is left-skew in its first two
arguments. -/
theorem tstarTri_snd_of_skew {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) (a b c : T × Module.Dual R T) :
    (tstarTri tri omega a b c).2 =
      omega a.1 b.1 c.1 + a.2.comp (ltsRightMul tri c.1 b.1) -
        b.2.comp (ltsRightMul tri c.1 a.1) + c.2.comp (ltsLeftMul tri b.1 a.1) := by
  ext u
  simp only [tstarTri_apply, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply,
    _root_.LinearMap.comp_apply, ltsLeftMul_apply, htri a.1 b.1 u, map_neg]
  abel

/-- Left Bol characterization of the `T*`-extension when the dual of `(mul, tri)` is a
representation of `T`. -/
theorem isLeftBol_tstar_iff (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    [IsLeftBol mul tri]
    [IsBolRepresentation mul tri (dualRho mul) (dualThetaSwap (ltsRightMulMap tri))
      (dualDtheta (ltsLeftMul tri))]
    (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsLeftBol (tstarMul mul nu) (tstarTri tri omega) ↔
      IsBolTwoThreeCocycle mul tri (dualRho mul) (dualThetaSwap (ltsRightMulMap tri))
        (dualDtheta (ltsLeftMul tri)) nu omega :=
  isLeftBol_semidirect_iff mul tri nu omega

/-- Every `(2, 3)`-cocycle with values in the coadjoint representation of a quadratic left Bol
algebra `(T, mul, tri, b)` makes `(tstarMul mul nu, tstarTri tri omega)` a left Bol algebra. -/
theorem isLeftBol_tstar_of_quadratic (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [IsLeftBol mul tri] {b : BilinForm R T}
    [IsQuadraticBol mul tri b] (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T)
    [hc : IsBolTwoThreeCocycle mul tri (dualRho mul) (dualThetaSwap (ltsRightMulMap tri))
      (dualDtheta (ltsLeftMul tri)) nu omega] :
    IsLeftBol (tstarMul mul nu) (tstarTri tri omega) := by
  have hcoadj := isBolRepresentation_coadjoint mul tri (b := b)
  exact (isLeftBol_tstar_iff mul tri nu omega).mpr hc

variable (R T)

/-- Canonical hyperbolic symmetric bilinear form on `T × Module.Dual R T`:
`b0 ((x, f), (y, g)) = f y + g x`. -/
@[expose] def tstarHyperbolicForm : BilinForm R (T × Module.Dual R T) :=
  _root_.LinearMap.mk₂ R (fun a b : T × Module.Dual R T ↦ a.2 b.1 + b.2 a.1)
    (fun _ _ _ ↦ by
      simp only [Prod.snd_add, Prod.fst_add, _root_.LinearMap.add_apply, map_add]
      abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_snd, Prod.smul_fst, _root_.LinearMap.smul_apply, map_smul, smul_add])
    (fun _ _ _ ↦ by
      simp only [Prod.snd_add, Prod.fst_add, map_add, _root_.LinearMap.add_apply]
      abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_snd, Prod.smul_fst, map_smul, _root_.LinearMap.smul_apply, smul_add])

theorem tstarHyperbolicForm_def (x y : T) (f g : Module.Dual R T) :
    tstarHyperbolicForm R T (x, f) (y, g) = f y + g x := rfl

@[simp, grind =] theorem tstarHyperbolicForm_apply (a b : T × Module.Dual R T) :
    tstarHyperbolicForm R T a b = a.2 b.1 + b.2 a.1 := rfl

/-- Symmetry of `PaperLib.LinearMap.tstarHyperbolicForm` over any commutative ring `R`. -/
theorem isSymm_tstarHyperbolicForm : (tstarHyperbolicForm R T).IsSymm :=
  ⟨fun a b ↦ by simp only [tstarHyperbolicForm_apply, add_comm]⟩

variable {R T}

/-- Weak nondegeneracy of `PaperLib.LinearMap.tstarHyperbolicForm` whenever `Module.Dual R T`
separates points of `T`. -/
theorem nondegenerate_tstarHyperbolicForm_of_separating
    (hsep : ∀ x : T, (∀ f : Module.Dual R T, f x = 0) → x = 0) :
    (tstarHyperbolicForm R T).Nondegenerate := by
  refine (isSymm_tstarHyperbolicForm R T).isRefl.nondegenerate_iff_separatingLeft.mpr fun a ha ↦ ?_
  have hx : a.1 = 0 := hsep a.1 fun g ↦ by simpa using ha (0, g)
  have hf : a.2 = 0 := _root_.LinearMap.ext fun y ↦ by simpa [hx] using ha (y, 0)
  exact Prod.ext hx hf

/-- Weak nondegeneracy of `PaperLib.LinearMap.tstarHyperbolicForm` for every projective `R`-module
`T` (in particular, any vector space over a field). -/
theorem nondegenerate_tstarHyperbolicForm_of_projective [Module.Projective R T] :
    (tstarHyperbolicForm R T).Nondegenerate :=
  nondegenerate_tstarHyperbolicForm_of_separating fun x hx ↦
    (Module.forall_dual_apply_eq_zero_iff R x).mp hx

/-- Explicit `R`-linear isomorphism `T × T* ≃ₗ[R] (T × T*)*` induced by `tstarHyperbolicForm`
whenever `T` is reflexive. -/
@[expose] noncomputable def tstarHyperbolicFormDualEquiv [Module.IsReflexive R T] :
    (T × Module.Dual R T) ≃ₗ[R] Module.Dual R (T × Module.Dual R T) where
  toLinearMap := tstarHyperbolicForm R T
  invFun phi :=
    ((Module.evalEquiv R T).symm (phi.comp (_root_.LinearMap.inr R T (Module.Dual R T))),
      phi.comp (_root_.LinearMap.inl R T (Module.Dual R T)))
  left_inv a := Prod.ext
    ((Module.evalEquiv R T).symm_apply_eq.mpr <| _root_.LinearMap.ext fun g ↦ by simp)
    (_root_.LinearMap.ext fun x ↦ by simp)
  right_inv phi := _root_.LinearMap.ext fun a ↦ by
    change tstarHyperbolicForm R T
        ((Module.evalEquiv R T).symm (phi.comp (_root_.LinearMap.inr R T (Module.Dual R T))),
          phi.comp (_root_.LinearMap.inl R T (Module.Dual R T))) a = phi a
    simp only [tstarHyperbolicForm_apply, _root_.LinearMap.comp_apply, _root_.LinearMap.inl_apply]
    rw [Module.apply_evalEquiv_symm_apply]
    change phi (a.1, 0) + phi (0, a.2) = phi a
    rw [← map_add]
    congr 1
    ext <;> simp

@[simp] theorem tstarHyperbolicFormDualEquiv_toLinearMap [Module.IsReflexive R T] :
    (tstarHyperbolicFormDualEquiv (R := R) (T := T) :
        (T × Module.Dual R T) →ₗ[R] Module.Dual R (T × Module.Dual R T)) =
      tstarHyperbolicForm R T := rfl

@[simp] theorem tstarHyperbolicFormDualEquiv_apply [Module.IsReflexive R T]
    (a b : T × Module.Dual R T) :
    tstarHyperbolicFormDualEquiv a b = tstarHyperbolicForm R T a b := rfl

/-- Strong nondegeneracy of `PaperLib.LinearMap.tstarHyperbolicForm` for every reflexive module
`T`. -/
theorem bijective_tstarHyperbolicForm_of_isReflexive [Module.IsReflexive R T] :
    Function.Bijective
      (tstarHyperbolicForm R T : (T × Module.Dual R T) →ₗ[R] Module.Dual R (T × Module.Dual R T)) :=
  tstarHyperbolicFormDualEquiv.bijective

/-- The `b`-shifted bilinear form on `T × Module.Dual R T`:
`b_shifted ((x, f), (y, g)) = b x y + f y + g x`. -/
def tstarShiftedForm (b : BilinForm R T) : BilinForm R (T × Module.Dual R T) :=
  b.compl₁₂ (_root_.LinearMap.fst R T (Module.Dual R T))
      (_root_.LinearMap.fst R T (Module.Dual R T)) +
    tstarHyperbolicForm R T

theorem tstarShiftedForm_def (b : BilinForm R T) (x y : T) (f g : Module.Dual R T) :
    tstarShiftedForm b (x, f) (y, g) = b x y + f y + g x := by
  simp only [tstarShiftedForm, _root_.LinearMap.add_apply, _root_.LinearMap.compl₁₂_apply,
    _root_.LinearMap.fst_apply, tstarHyperbolicForm_apply]
  abel

@[simp, grind =] theorem tstarShiftedForm_apply (b : BilinForm R T)
    (a b' : T × Module.Dual R T) :
    tstarShiftedForm b a b' = b a.1 b'.1 + a.2 b'.1 + b'.2 a.1 :=
  tstarShiftedForm_def b a.1 b'.1 a.2 b'.2

/-- Restriction of `tstarShiftedForm b` to `T × {0}` equals `b`. -/
theorem tstarShiftedForm_inl (b : BilinForm R T) (x y : T) :
    tstarShiftedForm b (x, 0) (y, 0) = b x y := by simp

/-- Symmetry of `PaperLib.LinearMap.tstarShiftedForm b` whenever `b` is symmetric. -/
theorem isSymm_tstarShiftedForm {b : BilinForm R T} (hbs : b.IsSymm) :
    (tstarShiftedForm b).IsSymm := ⟨fun a c ↦ by
  simp only [tstarShiftedForm_apply, hbs.eq a.1 c.1]; abel⟩

/-- Weak nondegeneracy of `PaperLib.LinearMap.tstarShiftedForm b` whenever `Module.Dual R T`
separates points of `T` (without requiring `b` itself to be nondegenerate). -/
theorem nondegenerate_tstarShiftedForm_of_separating (b : BilinForm R T)
    (hsep : ∀ x : T, (∀ f : Module.Dual R T, f x = 0) → x = 0) :
    (tstarShiftedForm b).Nondegenerate := by
  refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · have hx : a.1 = 0 := hsep a.1 fun g ↦ by simpa using ha (0, g)
    have hf : a.2 = 0 := _root_.LinearMap.ext fun y ↦ by simpa [hx] using ha (y, 0)
    exact Prod.ext hx hf
  · have hy : c.1 = 0 := hsep c.1 fun f ↦ by simpa using hc (0, f)
    have hg : c.2 = 0 := _root_.LinearMap.ext fun x ↦ by simpa [hy] using hc (x, 0)
    exact Prod.ext hy hg

/-- Weak nondegeneracy of `PaperLib.LinearMap.tstarShiftedForm b` whenever `b` is weakly
nondegenerate (since `b` injects `T` into `Module.Dual R T`). -/
theorem nondegenerate_tstarShiftedForm {b : BilinForm R T} (hbn : b.Nondegenerate) :
    (tstarShiftedForm b).Nondegenerate :=
  nondegenerate_tstarShiftedForm_of_separating b fun x hx ↦ hbn.2 x fun y ↦ hx (b y)

/-- Weak nondegeneracy of `PaperLib.LinearMap.tstarShiftedForm b` for every projective module `T`.
-/
theorem nondegenerate_tstarShiftedForm_of_projective (b : BilinForm R T) [Module.Projective R T] :
    (tstarShiftedForm b).Nondegenerate :=
  nondegenerate_tstarShiftedForm_of_separating b fun x hx ↦
    (Module.forall_dual_apply_eq_zero_iff R x).mp hx

/-- Explicit `R`-linear isomorphism `T × T* ≃ₗ[R] (T × T*)*` induced by `tstarShiftedForm b`
whenever `T` is reflexive. -/
@[expose] noncomputable def tstarShiftedFormDualEquiv [Module.IsReflexive R T] (b : BilinForm R T) :
    (T × Module.Dual R T) ≃ₗ[R] Module.Dual R (T × Module.Dual R T) where
  toLinearMap := tstarShiftedForm b
  invFun phi :=
    let y := (Module.evalEquiv R T).symm (phi.comp (_root_.LinearMap.inr R T (Module.Dual R T)))
    (y, phi.comp (_root_.LinearMap.inl R T (Module.Dual R T)) - b y)
  left_inv a := by
    have hy : (Module.evalEquiv R T).symm
        ((tstarShiftedForm b a).comp (_root_.LinearMap.inr R T (Module.Dual R T))) = a.1 :=
      (Module.evalEquiv R T).symm_apply_eq.mpr <| _root_.LinearMap.ext fun g ↦ by simp
    refine Prod.ext hy (_root_.LinearMap.ext fun x ↦ ?_)
    simp only [_root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply, _root_.LinearMap.inl_apply]
    change tstarShiftedForm b a (x, 0) -
      b ((Module.evalEquiv R T).symm
        ((tstarShiftedForm b a).comp (_root_.LinearMap.inr R T (Module.Dual R T)))) x = a.2 x
    rw [hy, tstarShiftedForm_apply]
    simp
  right_inv phi := _root_.LinearMap.ext fun a ↦ by
    set y := (Module.evalEquiv R T).symm (phi.comp (_root_.LinearMap.inr R T (Module.Dual R T)))
    change tstarShiftedForm b (y, phi.comp (_root_.LinearMap.inl R T (Module.Dual R T)) - b y) a =
      phi a
    simp only [tstarShiftedForm_apply, _root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply,
      _root_.LinearMap.inl_apply]
    rw [Module.apply_evalEquiv_symm_apply]
    change b y a.1 + (phi (a.1, 0) - b y a.1) + phi (0, a.2) = phi a
    rw [show b y a.1 + (phi (a.1, 0) - b y a.1) + phi (0, a.2) =
      phi (a.1, 0) + phi (0, a.2) by abel, ← map_add]
    congr 1
    ext <;> simp

@[simp] theorem tstarShiftedFormDualEquiv_toLinearMap [Module.IsReflexive R T] (b : BilinForm R T) :
    (tstarShiftedFormDualEquiv b :
        (T × Module.Dual R T) →ₗ[R] Module.Dual R (T × Module.Dual R T)) =
      tstarShiftedForm b := rfl

@[simp] theorem tstarShiftedFormDualEquiv_apply [Module.IsReflexive R T] (b : BilinForm R T)
    (a b' : T × Module.Dual R T) :
    tstarShiftedFormDualEquiv b a b' = tstarShiftedForm b a b' := rfl

/-- Strong nondegeneracy of `PaperLib.LinearMap.tstarShiftedForm b` for every reflexive module `T`.
-/
theorem bijective_tstarShiftedForm_of_isReflexive [Module.IsReflexive R T] (b : BilinForm R T) :
    Function.Bijective
      (tstarShiftedForm b : (T × Module.Dual R T) →ₗ[R] Module.Dual R (T × Module.Dual R T)) :=
  (tstarShiftedFormDualEquiv b).bijective

end TstarExtensions

end PaperLib.LinearMap

/-! ### Part 3: Cocycle Invariance Criteria and Equivalence of T*-Invariance Conditions -/

namespace PaperLib.LinearMap

section TstarInvariance

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- Cyclic associativity condition `nu x y z = nu y z x` for a `2`-cocycle `nu` valued in `T*`.
-/
@[expose] def IsTstarNuInvariant (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) : Prop :=
  ∀ x y z : T, nu x y z = nu y z x

theorem isTstarNuInvariant_def (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsTstarNuInvariant nu ↔ ∀ x y z : T, nu x y z = nu y z x := Iff.rfl

@[grind =] theorem isTstarNuInvariant_iff (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsTstarNuInvariant nu ↔ ∀ x y z : T, nu x y z = nu y z x := Iff.rfl

/-- Right invariance condition `omega x y z u = omega u z y x` for a `3`-cocycle `omega` valued in
`T*`. -/
@[expose] def IsTstarOmegaRightInvariant (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) : Prop :=
  ∀ u x y z : T, omega x y z u = omega u z y x

theorem isTstarOmegaRightInvariant_def (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsTstarOmegaRightInvariant omega ↔ ∀ u x y z : T, omega x y z u = omega u z y x := Iff.rfl

@[grind =] theorem isTstarOmegaRightInvariant_iff
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsTstarOmegaRightInvariant omega ↔ ∀ u x y z : T, omega x y z u = omega u z y x := Iff.rfl

/-- Left invariance condition `omega x y z u = -omega x y u z` for a `3`-cocycle `omega` valued in
`T*`. -/
@[expose] def IsTstarOmegaLeftInvariant (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) : Prop :=
  ∀ u x y z : T, omega x y z u = -omega x y u z

theorem isTstarOmegaLeftInvariant_def (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsTstarOmegaLeftInvariant omega ↔ ∀ u x y z : T, omega x y z u = -omega x y u z := Iff.rfl

@[grind =] theorem isTstarOmegaLeftInvariant_iff
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsTstarOmegaLeftInvariant omega ↔ ∀ u x y z : T, omega x y z u = -omega x y u z := Iff.rfl

private lemma hyperbolic_mul_defect {mul : T →ₗ[R] T →ₗ[R] T}
    (hmul : ∀ x y : T, mul x y = -mul y x) (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T)
    (a b c : T × Module.Dual R T) :
    tstarHyperbolicForm R T (tstarMul mul nu a b) c -
      tstarHyperbolicForm R T a (tstarMul mul nu b c) =
      nu a.1 b.1 c.1 - nu b.1 c.1 a.1 := by
  simp only [tstarHyperbolicForm_apply, tstarMul_apply, _root_.LinearMap.sub_apply,
    _root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, hmul a.1 c.1, hmul a.1 b.1, map_neg]
  abel

/-- Associativity criterion for `tstarHyperbolicForm` under `tstarMul`. -/
theorem isMulAssociative_tstarHyperbolicForm_iff {mul : T →ₗ[R] T →ₗ[R] T}
    (hmul : ∀ x y : T, mul x y = -mul y x) (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsMulAssociative (tstarHyperbolicForm R T) (tstarMul mul nu) ↔ IsTstarNuInvariant nu := by
  simp only [isMulAssociative_iff, isTstarNuInvariant_iff]
  refine ⟨fun h x y z ↦ ?_, fun h a b c ↦ ?_⟩
  · have h0 := sub_eq_zero.mpr (h (x, 0) (y, 0) (z, 0))
    rw [hyperbolic_mul_defect hmul nu (x, 0) (y, 0) (z, 0)] at h0
    exact sub_eq_zero.mp h0
  · apply sub_eq_zero.mp
    rw [hyperbolic_mul_defect hmul nu a b c, h a.1 b.1 c.1, sub_self]

/-- Associativity criterion for `tstarShiftedForm b` under `tstarMul` whenever `b` is
`mul`-associative. -/
theorem isMulAssociative_tstarShiftedForm_iff {mul : T →ₗ[R] T →ₗ[R] T}
    (hmul : ∀ x y : T, mul x y = -mul y x) {b : BilinForm R T} (hba : IsMulAssociative b mul)
    (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsMulAssociative (tstarShiftedForm b) (tstarMul mul nu) ↔ IsTstarNuInvariant nu := by
  simp only [isMulAssociative_iff, isTstarNuInvariant_iff]
  have hdiff : ∀ x y z : T × Module.Dual R T,
      tstarShiftedForm b (tstarMul mul nu x y) z - tstarShiftedForm b x (tstarMul mul nu y z) =
        nu x.1 y.1 z.1 - nu y.1 z.1 x.1 := fun x y z ↦ by
    have h0 := hyperbolic_mul_defect hmul nu x y z
    simp only [tstarHyperbolicForm_apply] at h0
    simp only [tstarShiftedForm_apply, tstarMul_apply, hba x.1 y.1 z.1]
    rw [← sub_eq_zero] at h0 ⊢
    calc b x.1 (mul y.1 z.1) + (nu x.1 y.1 + x.2.comp (mul y.1) - y.2.comp (mul x.1)) z.1 +
          z.2 (mul x.1 y.1) - (b x.1 (mul y.1 z.1) + x.2 (mul y.1 z.1) +
          (nu y.1 z.1 + y.2.comp (mul z.1) - z.2.comp (mul y.1)) x.1) -
          (nu x.1 y.1 z.1 - nu y.1 z.1 x.1)
        = (tstarHyperbolicForm R T (tstarMul mul nu x y) z -
            tstarHyperbolicForm R T x (tstarMul mul nu y z)) -
            (nu x.1 y.1 z.1 - nu y.1 z.1 x.1) := by simp; abel
      _ = 0 := h0
  refine ⟨fun h x y z ↦ ?_, fun h a c d ↦ ?_⟩
  · have h0 := sub_eq_zero.mpr (h (x, 0) (y, 0) (z, 0))
    rw [hdiff (x, 0) (y, 0) (z, 0)] at h0
    exact sub_eq_zero.mp h0
  · apply sub_eq_zero.mp
    rw [hdiff a c d, h a.1 c.1 d.1, sub_self]

private lemma hyperbolic_right_defect {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) (a b c d : T × Module.Dual R T) :
    tstarHyperbolicForm R T (tstarTri tri omega a b c) d -
      tstarHyperbolicForm R T (tstarTri tri omega c d a) b =
      omega a.1 b.1 c.1 d.1 - omega c.1 d.1 a.1 b.1 := by
  simp only [tstarHyperbolicForm_apply, tstarTri_apply, _root_.LinearMap.sub_apply,
    _root_.LinearMap.add_apply, _root_.LinearMap.comp_apply, ltsRightMul_apply, ltsLeftMul_apply,
    htri d.1 c.1 b.1, htri d.1 c.1 a.1, htri b.1 a.1 d.1, htri b.1 a.1 c.1, map_neg]
  abel

/-- Raw pair-swap right-invariance criterion for `tstarHyperbolicForm` under `tstarTri` without
assuming `(C02)` on `omega`. -/
theorem isRightInvariant_tstarHyperbolicForm_iff_pairSwap {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsRightInvariant (tstarHyperbolicForm R T) (tstarTri tri omega) ↔
      ∀ u x y z : T, omega x y z u = omega z u x y := by
  simp only [isRightInvariant_iff]
  refine ⟨fun h u x y z ↦ ?_, fun h a b c d ↦ ?_⟩
  · have h0 := sub_eq_zero.mpr (h (x, 0) (y, 0) (z, 0) (u, 0))
    rw [hyperbolic_right_defect htri omega (x, 0) (y, 0) (z, 0) (u, 0)] at h0
    exact sub_eq_zero.mp h0
  · apply sub_eq_zero.mp
    rw [hyperbolic_right_defect htri omega a b c d, h d.1 a.1 b.1 c.1, sub_self]

private lemma omega_skew_of_self {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T}
    (hc02 : ∀ x z : T, omega x x z = 0) (x y z u : T) :
    omega y x z u = -omega x y z u := by
  have hxy := hc02 (x + y) z
  simp only [map_add, _root_.LinearMap.add_apply, hc02 x z, hc02 y z, zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_left (congrArg (fun f : Module.Dual R T ↦ f u) hxy)

private lemma tstarOmega_pairSwap_iff_rightInvariant
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T}
    (hc02 : ∀ x z : T, omega x x z = 0) :
    (∀ u x y z : T, omega x y z u = omega z u x y) ↔ IsTstarOmegaRightInvariant omega := by
  have hsk := omega_skew_of_self hc02
  refine ⟨fun h u x y z ↦ ?_, fun h u x y z ↦ ?_⟩
  · have h1 : ∀ a b c d : T, omega a b c d = -omega a b d c := fun a b c d ↦ by
      rw [h d a b c, hsk d c a b, h b d c a]
    calc omega x y z u = omega z u x y := h u x y z
      _ = -omega u z x y := hsk u z x y
      _ = -(-omega u z y x) := by rw [h1 u z x y]
      _ = omega u z y x := neg_neg _
  · have h1 : ∀ a b c d : T, omega a b c d = -omega a b d c := fun a b c d ↦ by
      rw [h d a b c, hsk c d b a, ← h a c d b]
    calc omega x y z u = omega u z y x := h u x y z
      _ = -omega u z x y := h1 u z y x
      _ = omega z u x y := (hsk u z x y).symm

/-- Right-invariance criterion for `tstarHyperbolicForm` under `tstarTri` when `omega` satisfies
`(C02)`. -/
theorem isRightInvariant_tstarHyperbolicForm_iff {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z)
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T}
    (hc02 : ∀ x z : T, omega x x z = 0) :
    IsRightInvariant (tstarHyperbolicForm R T) (tstarTri tri omega) ↔
      IsTstarOmegaRightInvariant omega :=
  (isRightInvariant_tstarHyperbolicForm_iff_pairSwap htri omega).trans
    (tstarOmega_pairSwap_iff_rightInvariant hc02)

private lemma hyperbolic_left_defect {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) (a b c d : T × Module.Dual R T) :
    tstarHyperbolicForm R T (tstarTri tri omega a b c) d +
      tstarHyperbolicForm R T c (tstarTri tri omega a b d) =
      omega a.1 b.1 c.1 d.1 + omega a.1 b.1 d.1 c.1 := by
  simp only [tstarHyperbolicForm_apply, tstarTri_apply, _root_.LinearMap.add_apply,
    _root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply, ltsRightMul_apply, ltsLeftMul_apply,
    htri c.1 d.1 b.1, htri c.1 d.1 a.1, htri b.1 a.1 c.1, htri b.1 a.1 d.1, map_neg]
  abel

/-- Left-invariance criterion for `tstarHyperbolicForm` under `tstarTri`. -/
theorem isLeftInvariant_tstarHyperbolicForm_iff {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z)
    (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsLeftInvariant (tstarHyperbolicForm R T) (tstarTri tri omega) ↔
      IsTstarOmegaLeftInvariant omega := by
  simp only [isLeftInvariant_iff, isTstarOmegaLeftInvariant_iff]
  refine ⟨fun h u x y z ↦ ?_, fun h a b c d ↦ ?_⟩
  · have h0 := eq_neg_iff_add_eq_zero.mp (h (x, 0) (y, 0) (z, 0) (u, 0))
    rw [hyperbolic_left_defect htri omega (x, 0) (y, 0) (z, 0) (u, 0)] at h0
    exact eq_neg_iff_add_eq_zero.mpr h0
  · apply eq_neg_iff_add_eq_zero.mpr
    rw [hyperbolic_left_defect htri omega a b c d, h d.1 a.1 b.1 c.1, neg_add_cancel]

/-- Right-invariance criterion for `tstarShiftedForm b` under `tstarTri` when `b` is
right-invariant and `omega` satisfies `(C02)`. -/
theorem isRightInvariant_tstarShiftedForm_iff {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z) {b : BilinForm R T}
    (hbr : IsRightInvariant b tri) {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T}
    (hc02 : ∀ x z : T, omega x x z = 0) :
    IsRightInvariant (tstarShiftedForm b) (tstarTri tri omega) ↔
      IsTstarOmegaRightInvariant omega := by
  have hdiff : ∀ a c d e : T × Module.Dual R T,
      tstarShiftedForm b (tstarTri tri omega a c d) e -
        tstarShiftedForm b (tstarTri tri omega d e a) c =
        tstarHyperbolicForm R T (tstarTri tri omega a c d) e -
          tstarHyperbolicForm R T (tstarTri tri omega d e a) c := fun a c d e ↦ by
    simp only [tstarShiftedForm_apply, tstarHyperbolicForm_apply, tstarTri_apply,
      hbr a.1 c.1 d.1 e.1]
    abel
  have h1 : IsRightInvariant (tstarShiftedForm b) (tstarTri tri omega) ↔
      IsRightInvariant (tstarHyperbolicForm R T) (tstarTri tri omega) := by
    simp only [isRightInvariant_iff]
    refine ⟨fun h a c d e ↦ sub_eq_zero.mp ?_, fun h a c d e ↦ sub_eq_zero.mp ?_⟩
    · rw [← hdiff a c d e, h a c d e, sub_self]
    · rw [hdiff a c d e, h a c d e, sub_self]
  exact h1.trans (isRightInvariant_tstarHyperbolicForm_iff htri hc02)

/-- Left-invariance criterion for `tstarShiftedForm b` under `tstarTri` when `b` is left-invariant.
-/
theorem isLeftInvariant_tstarShiftedForm_iff {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    (htri : ∀ x y z : T, tri y x z = -tri x y z) {b : BilinForm R T}
    (hbl : IsLeftInvariant b tri) (omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T) :
    IsLeftInvariant (tstarShiftedForm b) (tstarTri tri omega) ↔
      IsTstarOmegaLeftInvariant omega := by
  have hsum : ∀ a c d e : T × Module.Dual R T,
      tstarShiftedForm b (tstarTri tri omega a c d) e +
        tstarShiftedForm b d (tstarTri tri omega a c e) =
        tstarHyperbolicForm R T (tstarTri tri omega a c d) e +
          tstarHyperbolicForm R T d (tstarTri tri omega a c e) := fun a c d e ↦ by
    simp only [tstarShiftedForm_apply, tstarHyperbolicForm_apply, tstarTri_apply,
      hbl a.1 c.1 d.1 e.1]
    abel
  have h1 : IsLeftInvariant (tstarShiftedForm b) (tstarTri tri omega) ↔
      IsLeftInvariant (tstarHyperbolicForm R T) (tstarTri tri omega) := by
    simp only [isLeftInvariant_iff]
    refine ⟨fun h a c d e ↦ eq_neg_iff_add_eq_zero.mpr ?_,
      fun h a c d e ↦ eq_neg_iff_add_eq_zero.mpr ?_⟩
    · rw [← hsum a c d e, eq_neg_iff_add_eq_zero.mp (h a c d e)]
    · rw [hsum a c d e, eq_neg_iff_add_eq_zero.mp (h a c d e)]
  exact h1.trans (isLeftInvariant_tstarHyperbolicForm_iff htri omega)

/-- Quadraticity criterion for `(tstarMul mul nu, tstarTri tri omega, tstarHyperbolicForm R T)`
when `Module.Dual R T` separates points of `T` and `omega` satisfies `(C02)`. -/
theorem isQuadraticBol_tstarHyperbolic_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [hL : IsLeftBol mul tri]
    (hsep : ∀ x : T, (∀ f : Module.Dual R T, f x = 0) → x = 0)
    (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T) {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T}
    (hc02 : ∀ x z : T, omega x x z = 0) :
    IsQuadraticBol (tstarMul mul nu) (tstarTri tri omega) (tstarHyperbolicForm R T) ↔
      IsTstarNuInvariant nu ∧ IsTstarOmegaRightInvariant omega := by
  simp only [isQuadraticBol_iff,
    isMulAssociative_tstarHyperbolicForm_iff hL.mul_skew nu,
    isRightInvariant_tstarHyperbolicForm_iff hL.tri_skew_left hc02]
  exact ⟨fun ⟨_, _, ha, hr⟩ ↦ ⟨ha, hr⟩,
    fun ⟨ha, hr⟩ ↦ ⟨isSymm_tstarHyperbolicForm R T,
      nondegenerate_tstarHyperbolicForm_of_separating hsep, ha, hr⟩⟩

/-- Quadraticity criterion for `(tstarMul mul nu, tstarTri tri omega, tstarShiftedForm b)` over any
quadratic left Bol algebra `(T, mul, tri, b)` when `omega` satisfies `(C02)`. -/
theorem isQuadraticBol_tstarShifted_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [hL : IsLeftBol mul tri] {b : BilinForm R T}
    [hb : IsQuadraticBol mul tri b] (nu : T →ₗ[R] T →ₗ[R] Module.Dual R T)
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T} (hc02 : ∀ x z : T, omega x x z = 0) :
    IsQuadraticBol (tstarMul mul nu) (tstarTri tri omega) (tstarShiftedForm b) ↔
      IsTstarNuInvariant nu ∧ IsTstarOmegaRightInvariant omega := by
  simp only [isQuadraticBol_iff,
    isMulAssociative_tstarShiftedForm_iff hL.mul_skew hb.mul_assoc nu,
    isRightInvariant_tstarShiftedForm_iff hL.tri_skew_left hb.tri_rightInv hc02]
  exact ⟨fun ⟨_, _, ha, hr⟩ ↦ ⟨ha, hr⟩,
    fun ⟨ha, hr⟩ ↦ ⟨isSymm_tstarShiftedForm hb.isSymm,
      nondegenerate_tstarShiftedForm hb.nondegenerate, ha, hr⟩⟩

/-- Characteristic-free implication from `IsTstarOmegaRightInvariant` to
`IsTstarOmegaLeftInvariant` whenever `omega` satisfies `(C02)`. -/
theorem isTstarOmegaRightInvariant_implies_left
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T} (hc02 : ∀ x z : T, omega x x z = 0)
    (hright : IsTstarOmegaRightInvariant omega) : IsTstarOmegaLeftInvariant omega := by
  have hsk := omega_skew_of_self hc02
  intro u x y z
  calc omega x y z u = omega u z y x := hright u x y z
    _ = -omega z u y x := hsk z u y x
    _ = -omega x y u z := by rw [hright x z u y]

private lemma tstarOmega_curvature_hyps {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T}
    (hc02 : ∀ x z : T, omega x x z = 0)
    (hc1 : ∀ x y z : T, omega x y z + omega y z x + omega z x y = 0)
    (hleft : IsTstarOmegaLeftInvariant omega) :
    (∀ a b c d : T, omega b a c d = -omega a b c d) ∧
      (∀ a b c d : T, omega a b d c = -omega a b c d) ∧
      (∀ a b c d : T, omega a b c d + omega b c a d + omega c a b d = 0) :=
  ⟨omega_skew_of_self hc02, fun _ _ c d ↦ hleft c _ _ d, fun a b c d ↦ by
    have hc := congrArg (fun f : Module.Dual R T ↦ f d) (hc1 a b c)
    simpa only [_root_.LinearMap.add_apply, _root_.LinearMap.zero_apply] using hc⟩

/-- Helgason curvature symmetry on `T*`-extension `3`-cocycles: under `(C02)`, `(C1)`, and
`IsTstarOmegaLeftInvariant`, `2 • (omega x y z u - omega u z y x) = 0`. -/
theorem two_smul_sub_eq_zero_of_isTstarOmegaLeftInvariant
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T} (hc02 : ∀ x z : T, omega x x z = 0)
    (hc1 : ∀ x y z : T, omega x y z + omega y z x + omega z x y = 0)
    (hleft : IsTstarOmegaLeftInvariant omega) (u x y z : T) :
    (2 : R) • (omega x y z u - omega u z y x) = 0 := by
  obtain ⟨h12, h34, hcyc⟩ := tstarOmega_curvature_hyps hc02 hc1 hleft
  have h2n := two_nsmul_sub_eq_zero_of_curvature (fun a b c d ↦ omega a b c d)
    h12 h34 hcyc x y z u
  have h2p : (2 : R) • (omega x y z u - omega z u x y) = 0 := by
    rwa [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat] at h2n
  have hrel : omega u z y x = omega z u x y := by
    calc omega u z y x = -omega z u y x := h12 z u y x
      _ = -(-omega z u x y) := by rw [h34 z u x y]
      _ = omega z u x y := neg_neg _
  rwa [hrel]

/-- Converse invariance criterion for `T*`-extensions when `2` is invertible in `R`. -/
theorem IsTstarOmegaLeftInvariant.isRightInvariant_of_invertible_two [Invertible (2 : R)]
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T} (hc02 : ∀ x z : T, omega x x z = 0)
    (hc1 : ∀ x y z : T, omega x y z + omega y z x + omega z x y = 0)
    (hleft : IsTstarOmegaLeftInvariant omega) : IsTstarOmegaRightInvariant omega := by
  obtain ⟨h12, h34, hcyc⟩ := tstarOmega_curvature_hyps hc02 hc1 hleft
  intro u x y z
  calc omega x y z u = omega z u x y := curvature_swap_of_invertible_two _ h12 h34 hcyc x y z u
    _ = -omega z u y x := hleft y z u x
    _ = omega u z y x := (h12 z u y x).symm

/-- Converse invariance criterion for `T*`-extensions when `R` is additive-torsion-free. -/
theorem IsTstarOmegaLeftInvariant.isRightInvariant_of_isAddTorsionFree [IsAddTorsionFree R]
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T} (hc02 : ∀ x z : T, omega x x z = 0)
    (hc1 : ∀ x y z : T, omega x y z + omega y z x + omega z x y = 0)
    (hleft : IsTstarOmegaLeftInvariant omega) : IsTstarOmegaRightInvariant omega := by
  obtain ⟨h12, h34, hcyc⟩ := tstarOmega_curvature_hyps hc02 hc1 hleft
  intro u x y z
  calc omega x y z u = omega z u x y := curvature_swap_of_isAddTorsionFree _ h12 h34 hcyc x y z u
    _ = -omega z u y x := hleft y z u x
    _ = omega u z y x := (h12 z u y x).symm

/-- Equivalence between `IsTstarOmegaRightInvariant` and `IsTstarOmegaLeftInvariant` when `2` is
invertible in `R`. -/
theorem isTstarOmegaRightInvariant_iff_left_of_invertible_two [Invertible (2 : R)]
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T} (hc02 : ∀ x z : T, omega x x z = 0)
    (hc1 : ∀ x y z : T, omega x y z + omega y z x + omega z x y = 0) :
    IsTstarOmegaRightInvariant omega ↔ IsTstarOmegaLeftInvariant omega :=
  ⟨isTstarOmegaRightInvariant_implies_left hc02,
   fun h ↦ h.isRightInvariant_of_invertible_two hc02 hc1⟩

/-- Equivalence between `IsTstarOmegaRightInvariant` and `IsTstarOmegaLeftInvariant` when `R` has
no additive torsion. -/
theorem isTstarOmegaRightInvariant_iff_left_of_isAddTorsionFree [IsAddTorsionFree R]
    {omega : T →ₗ[R] T →ₗ[R] T →ₗ[R] Module.Dual R T} (hc02 : ∀ x z : T, omega x x z = 0)
    (hc1 : ∀ x y z : T, omega x y z + omega y z x + omega z x y = 0) :
    IsTstarOmegaRightInvariant omega ↔ IsTstarOmegaLeftInvariant omega :=
  ⟨isTstarOmegaRightInvariant_implies_left hc02,
   fun h ↦ h.isRightInvariant_of_isAddTorsionFree hc02 hc1⟩

end TstarInvariance

end PaperLib.LinearMap

/-! ### Part 4: Concrete Trivial T*-Extension Witness -/

namespace PaperLib.BolAlgebra

section Witness

/-- Concrete nontrivial `T*`-extension of the two-dimensional Euclidean Lie triple system over any
nontrivial commutative ring `R`, giving a non-abelian quadratic left Bol algebra on
`(Fin 2 → R) × Module.Dual R (Fin 2 → R)` under `PaperLib.LinearMap.tstarShiftedForm`. -/
private theorem euclideanLts_tstar_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let tri := euclideanLtsTri R
    let mul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) := 0
    let b := euclideanDotForm R
    PaperLib.LinearMap.IsLeftBol (PaperLib.LinearMap.tstarMul mul 0)
        (PaperLib.LinearMap.tstarTri tri 0) ∧
      PaperLib.LinearMap.IsQuadraticBol (PaperLib.LinearMap.tstarMul mul 0)
        (PaperLib.LinearMap.tstarTri tri 0) (PaperLib.LinearMap.tstarShiftedForm b) ∧
      PaperLib.LinearMap.tstarTri tri 0 (![1, 0], 0) (![0, 1], 0) (![1, 0], 0) ≠ 0 := by
  intro tri mul b
  have hL : PaperLib.LinearMap.IsLeftBol mul tri := isLeftBol_zero_euclideanLtsTri R
  have hqb : PaperLib.LinearMap.IsQuadraticBol mul tri b := (isQuadraticBol_euclideanLts R).1
  have hc : PaperLib.LinearMap.IsBolTwoThreeCocycle mul tri (PaperLib.LinearMap.dualRho mul)
      (PaperLib.LinearMap.dualThetaSwap (PaperLib.LinearMap.ltsRightMulMap tri))
      (PaperLib.LinearMap.dualDtheta (PaperLib.LinearMap.ltsLeftMul tri)) 0 0 :=
    PaperLib.LinearMap.isBolTwoThreeCocycle_zero mul tri _ _ _
  have hbol := PaperLib.LinearMap.isLeftBol_tstar_of_quadratic mul tri (b := b) 0 0 (hc := hc)
  have hquad : PaperLib.LinearMap.IsQuadraticBol (PaperLib.LinearMap.tstarMul mul 0)
      (PaperLib.LinearMap.tstarTri tri 0) (PaperLib.LinearMap.tstarShiftedForm b) :=
    (PaperLib.LinearMap.isQuadraticBol_tstarShifted_iff mul tri 0 fun _ _ ↦ rfl).mpr
      ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  refine ⟨hbol, hquad, fun h ↦ (isQuadraticBol_euclideanLts R).2 ?_⟩
  exact congrArg Prod.fst h

end Witness

end PaperLib.BolAlgebra
