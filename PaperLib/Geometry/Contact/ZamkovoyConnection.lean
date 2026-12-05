module

public import PaperLib.Geometry.Contact.ParacontactHermitian
public import PaperLib.Geometry.Contact.WebsterConnection

/-!
# Canonical Paracontact (Zamkovoy) Connection, Ricci Identities, and Curvature

This module develops Lie–Rinehart tensor covariant derivatives, Ricci commutation identities, and
first/second Bianchi identities, and formalizes the canonical paracontact (Zamkovoy) connection on
a paracontact Hermitian Lie–Rinehart algebra `TauCeti.ParacontactHermitian`:

1. **Lie–Rinehart tensor covariant derivatives, Ricci identities, and Bianchi identities**:
   `covDerivTrilin`, `covDerivQuadrilin`, `covDerivDualForm`, `covDeriv2Dual`, `covDerivBilinForm`,
   `covDeriv2Bilin`, `covDerivTorsion`, `covDerivCurvatureEnd`, `ricci_commutation_dual`,
   `ricci_commutation_hessian`, `ricci_commutation_bilin`, `first_bianchi_curvatureEnd`,
   `second_bianchi_curvatureEnd`, and `second_bianchi_curv04`.
2. **Compatibility of horizontal traces with metric/paracomplex covariant differentiation**:
   unconditional over any `CommRing A` without `Invertible (2 : A)`,
   `AdaptedFrame.horizTrace_covDerivBilin` and `AdaptedFrame.horizSympTrace_covDerivBilin`.
3. **Canonical paracontact (Zamkovoy) connection**:
   `ParacontactHermitian.IsZamkovoyConnection`, `torsionEnd`, `τ`, `two_mul_τ_eq_lieDeriv`,
   `horizTrace_τ_eq_zero`, `horizSympTrace_τ_eq_zero`, uniqueness
   (`zamkovoyConnection_unique_of_two_mul_eq_zero`, `zamkovoyConnection_unique`,
   `zamkovoyConnection_unique_of_adaptedFrame`), `hessian_sub_swap_horiz`, and
   `horizSympTrace_hessian`.
4. **Curvature, Ricci tensor, Ricci `2`-form, and scalar curvature**:
   `ParacontactHermitian.curv`, `ParacontactHermitian.curvQuad`, symmetries under
   `IsZamkovoyConnection`, `AdaptedFrame.ricci`, `AdaptedFrame.twoRicciForm`,
   `AdaptedFrame.ricciForm`, `AdaptedFrame.scal`, and frame-independence theorems (`ricci_eq`,
   `twoRicciForm_eq`, `ricciForm_eq`, `scal_eq`).
5. **`[Nontrivial]` separation witnesses over `ℝ`**:
   - On `UnimodularParacontactAlgebra κ`: `conn = 0` is a Zamkovoy connection for every `κ`
     (`τ = 0` at `κ = 0`, `τ ≠ 0` at `κ = 1`), alongside a non-Zamkovoy connection;
   - `CurvedParaSasakianAlgebra α`: `3`-dimensional Lie algebra with `[U, V] = -2 ξ`,
     `[ξ, U] = α V`, `[ξ, V] = α U`, admitting a curved para-Sasakian Zamkovoy connection with
     `τ = 0`, `curv ≠ 0`, `ricci ≠ 0`, `ricciForm ≠ 0`, and `scal = -4 α`.

## Main declarations

- `TauCeti.covDerivTrilin`, `TauCeti.covDerivQuadrilin`, `TauCeti.covDerivDualForm`,
  `TauCeti.covDeriv2Dual`, `TauCeti.covDerivBilinForm`, `TauCeti.covDeriv2Bilin`,
  `TauCeti.covDerivTorsion`, `TauCeti.covDerivCurvatureEnd`
- `TauCeti.ricci_commutation_dual`, `TauCeti.ricci_commutation_hessian`,
  `TauCeti.ricci_commutation_bilin`, `TauCeti.first_bianchi_curvatureEnd`,
  `TauCeti.second_bianchi_curvatureEnd`, `TauCeti.second_bianchi_curv04`
- `TauCeti.ParacontactHermitian.AdaptedFrame.horizTrace_covDerivBilin`,
  `TauCeti.ParacontactHermitian.AdaptedFrame.horizSympTrace_covDerivBilin`
- `TauCeti.ParacontactHermitian.IsZamkovoyConnection`,
  `TauCeti.ParacontactHermitian.torsionEnd`, `TauCeti.ParacontactHermitian.τ`,
  `TauCeti.ParacontactHermitian.IsZamkovoyConnection.two_mul_τ_eq_lieDeriv`,
  `TauCeti.ParacontactHermitian.IsZamkovoyConnection.horizTrace_τ_eq_zero`,
  `TauCeti.ParacontactHermitian.IsZamkovoyConnection.horizSympTrace_τ_eq_zero`,
  `TauCeti.ParacontactHermitian.zamkovoyConnection_unique`,
  `TauCeti.ParacontactHermitian.IsZamkovoyConnection.hessian_sub_swap_horiz`,
  `TauCeti.ParacontactHermitian.IsZamkovoyConnection.horizSympTrace_hessian`
- `TauCeti.ParacontactHermitian.curv`, `TauCeti.ParacontactHermitian.curvQuad`,
  `TauCeti.ParacontactHermitian.AdaptedFrame.ricci`,
  `TauCeti.ParacontactHermitian.AdaptedFrame.twoRicciForm`,
  `TauCeti.ParacontactHermitian.AdaptedFrame.ricciForm`,
  `TauCeti.ParacontactHermitian.AdaptedFrame.scal`
- `TauCeti.UnimodularParacontactAlgebra.zeroConn`,
  `TauCeti.UnimodularParacontactAlgebra.exists_isZamkovoyConnection_and_not`,
  `TauCeti.CurvedParaSasakianAlgebra`
-/

@[expose] public section

open LieRinehartAlgebra
open scoped LieRinehartAlgebra BigOperators

namespace TauCeti

/-! ### Lie–Rinehart Tensor Covariant Derivatives, Ricci Identities, and Bianchi Identities -/

section TensorCovDeriv

variable {R A L : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L]

/-- Induced covariant derivative `(∇_u P)(a, b, c) = ⁅u, P a b c⁆ - P (conn u a) b c -
P a (conn u b) c - P a b (conn u c)` on an `A`-trilinear form `P`. -/
def covDerivTrilin (conn : Connection R A L L) (u : L)
    (P : L →ₗ[A] L →ₗ[A] L →ₗ[A] A) : L →ₗ[A] L →ₗ[A] L →ₗ[A] A where
  toFun a :=
    LinearMap.mk₂ A
      (fun b c ↦ ⁅u, P a b c⁆ - P (conn u a) b c - P a (conn u b) c - P a b (conn u c))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, lie_add]; ring)
      (fun _ _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
          LieRinehartRing.leibniz_mul_right, Connection.leibniz, map_add,
          LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_add, lie_add]; ring)
      (fun _ _ _ ↦ by
        simp only [map_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
          Connection.leibniz, map_add]; ring)
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
    change ⁅u, P (a₁ + a₂) b c⁆ - P (conn u (a₁ + a₂)) b c -
        P (a₁ + a₂) (conn u b) c - P (a₁ + a₂) b (conn u c) =
      (⁅u, P a₁ b c⁆ - P (conn u a₁) b c - P a₁ (conn u b) c - P a₁ b (conn u c)) +
      (⁅u, P a₂ b c⁆ - P (conn u a₂) b c - P a₂ (conn u b) c - P a₂ b (conn u c))
    simp only [map_add, LinearMap.add_apply, lie_add]; ring
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
    change ⁅u, P (r • a) b c⁆ - P (conn u (r • a)) b c - P (r • a) (conn u b) c -
        P (r • a) b (conn u c) =
      r * (⁅u, P a b c⁆ - P (conn u a) b c - P a (conn u b) c - P a b (conn u c))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      LieRinehartRing.leibniz_mul_right, Connection.leibniz, map_add,
      LinearMap.add_apply]; ring

@[simp, grind =] theorem covDerivTrilin_apply (conn : Connection R A L L) (u : L)
    (P : L →ₗ[A] L →ₗ[A] L →ₗ[A] A) (a b c : L) :
    covDerivTrilin conn u P a b c =
      ⁅u, P a b c⁆ - P (conn u a) b c - P a (conn u b) c - P a b (conn u c) := rfl

theorem covDerivTrilin_smul_left (conn : Connection R A L L) (r : A) (u : L)
    (P : L →ₗ[A] L →ₗ[A] L →ₗ[A] A) :
    covDerivTrilin conn (r • u) P = r • covDerivTrilin conn u P := by
  ext a b c
  simp only [covDerivTrilin_apply, LinearMap.smul_apply, smul_eq_mul,
    LieRinehartRing.lie_smul_eq_mul, Connection.map_smul_left, map_smul]; ring

/-- Induced covariant derivative `(∇_u Q)(a, b, c, d)` on an `A`-quadrilinear form `Q`. -/
def covDerivQuadrilin (conn : Connection R A L L) (u : L)
    (Q : L →ₗ[A] L →ₗ[A] L →ₗ[A] L →ₗ[A] A) :
    L →ₗ[A] L →ₗ[A] L →ₗ[A] L →ₗ[A] A where
  toFun a :=
    { toFun := fun b ↦
        LinearMap.mk₂ A
          (fun c d ↦ ⁅u, Q a b c d⁆ - Q (conn u a) b c d - Q a (conn u b) c d -
            Q a b (conn u c) d - Q a b c (conn u d))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, lie_add]; ring)
          (fun _ _ _ ↦ by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
              LieRinehartRing.leibniz_mul_right, Connection.leibniz, map_add,
              LinearMap.add_apply]; ring)
          (fun _ _ _ ↦ by simp only [map_add, lie_add]; ring)
          (fun _ _ _ ↦ by
            simp only [map_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
              Connection.leibniz, map_add]; ring)
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
        change ⁅u, Q a (b₁ + b₂) c d⁆ - Q (conn u a) (b₁ + b₂) c d -
            Q a (conn u (b₁ + b₂)) c d - Q a (b₁ + b₂) (conn u c) d -
            Q a (b₁ + b₂) c (conn u d) =
          (⁅u, Q a b₁ c d⁆ - Q (conn u a) b₁ c d - Q a (conn u b₁) c d -
            Q a b₁ (conn u c) d - Q a b₁ c (conn u d)) +
          (⁅u, Q a b₂ c d⁆ - Q (conn u a) b₂ c d - Q a (conn u b₂) c d -
            Q a b₂ (conn u c) d - Q a b₂ c (conn u d))
        simp only [map_add, LinearMap.add_apply, lie_add]; ring
      map_smul' := fun r b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
        change ⁅u, Q a (r • b) c d⁆ - Q (conn u a) (r • b) c d -
            Q a (conn u (r • b)) c d - Q a (r • b) (conn u c) d -
            Q a (r • b) c (conn u d) =
          r * (⁅u, Q a b c d⁆ - Q (conn u a) b c d - Q a (conn u b) c d -
            Q a b (conn u c) d - Q a b c (conn u d))
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
          LieRinehartRing.leibniz_mul_right, Connection.leibniz, map_add,
          LinearMap.add_apply]; ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
    change ⁅u, Q (a₁ + a₂) b c d⁆ - Q (conn u (a₁ + a₂)) b c d -
        Q (a₁ + a₂) (conn u b) c d - Q (a₁ + a₂) b (conn u c) d -
        Q (a₁ + a₂) b c (conn u d) =
      (⁅u, Q a₁ b c d⁆ - Q (conn u a₁) b c d - Q a₁ (conn u b) c d -
        Q a₁ b (conn u c) d - Q a₁ b c (conn u d)) +
      (⁅u, Q a₂ b c d⁆ - Q (conn u a₂) b c d - Q a₂ (conn u b) c d -
        Q a₂ b (conn u c) d - Q a₂ b c (conn u d))
    simp only [map_add, LinearMap.add_apply, lie_add]; ring
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
    change ⁅u, Q (r • a) b c d⁆ - Q (conn u (r • a)) b c d - Q (r • a) (conn u b) c d -
        Q (r • a) b (conn u c) d - Q (r • a) b c (conn u d) =
      r * (⁅u, Q a b c d⁆ - Q (conn u a) b c d - Q a (conn u b) c d -
        Q a b (conn u c) d - Q a b c (conn u d))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      LieRinehartRing.leibniz_mul_right, Connection.leibniz, map_add,
      LinearMap.add_apply]; ring

@[simp, grind =] theorem covDerivQuadrilin_apply (conn : Connection R A L L) (u : L)
    (Q : L →ₗ[A] L →ₗ[A] L →ₗ[A] L →ₗ[A] A) (a b c d : L) :
    covDerivQuadrilin conn u Q a b c d =
      ⁅u, Q a b c d⁆ - Q (conn u a) b c d - Q a (conn u b) c d -
        Q a b (conn u c) d - Q a b c (conn u d) := rfl

theorem covDerivQuadrilin_smul_left (conn : Connection R A L L) (r : A) (u : L)
    (Q : L →ₗ[A] L →ₗ[A] L →ₗ[A] L →ₗ[A] A) :
    covDerivQuadrilin conn (r • u) Q = r • covDerivQuadrilin conn u Q := by
  ext a b c d
  simp only [covDerivQuadrilin_apply, LinearMap.smul_apply, smul_eq_mul,
    LieRinehartRing.lie_smul_eq_mul, Connection.map_smul_left, map_smul]; ring

/-- Total covariant derivative `(B, C) ↦ (∇_B P)(C, ·)` of a bilinear form `P`, packaged as an
`A`-trilinear form. -/
def covDerivBilinForm (conn : Connection R A L L) (P : LinearMap.BilinForm A L) :
    L →ₗ[A] L →ₗ[A] L →ₗ[A] A where
  toFun b := covDerivBilin conn b P
  map_add' b₁ b₂ := by
    ext c d; simp only [covDerivBilin_apply, LinearMap.add_apply, add_lie, map_add]; ring
  map_smul' r b := covDerivBilin_smul_left conn r b P

@[simp, grind =] theorem covDerivBilinForm_apply (conn : Connection R A L L)
    (P : LinearMap.BilinForm A L) (b c d : L) :
    covDerivBilinForm conn P b c d = covDerivBilin conn b P c d := rfl

/-- Second covariant derivative `(∇²_{a, b} P)(c, d) = (∇_a (∇ P))(b, c, d)` of an
`A`-bilinear form `P`, `A`-bilinear in `(c, d)` (and in `(a, b)`). -/
def covDeriv2Bilin (conn : Connection R A L L) (a b : L) (P : LinearMap.BilinForm A L) :
    LinearMap.BilinForm A L :=
  covDerivTrilin conn a (covDerivBilinForm conn P) b

@[grind =] theorem covDeriv2Bilin_apply (conn : Connection R A L L) (a b : L)
    (P : LinearMap.BilinForm A L) (c d : L) :
    covDeriv2Bilin conn a b P c d =
      covDerivBilin conn a (covDerivBilin conn b P) c d -
        covDerivBilin conn (conn a b) P c d := by
  change covDerivTrilin conn a (covDerivBilinForm conn P) b c d = _
  simp only [covDerivTrilin_apply, covDerivBilinForm_apply, covDerivBilin_apply]; ring

/-- **Ricci commutation identity for `A`-bilinear forms**:
`(∇²_{a, b} P)(c, d) - (∇²_{b, a} P)(c, d) = -P(R(a, b) c, d) - P(c, R(a, b) d)
  - (∇_{T(a, b)} P)(c, d)`. -/
theorem ricci_commutation_bilin (conn : Connection R A L L) (a b : L)
    (P : LinearMap.BilinForm A L) (c d : L) :
    covDeriv2Bilin conn a b P c d - covDeriv2Bilin conn b a P c d =
      -P (conn.curvatureEnd a b c) d - P c (conn.curvatureEnd a b d) -
        covDerivBilin conn (torsion conn a b) P c d := by
  simp only [covDeriv2Bilin_apply, covDerivBilin_apply, Connection.curvatureEnd_apply,
    torsion_apply, map_sub, LinearMap.sub_apply, lie_sub, sub_lie]
  have hjac : ⁅a, ⁅b, P c d⁆⁆ - ⁅b, ⁅a, P c d⁆⁆ - ⁅⁅a, b⁆, P c d⁆ = 0 := by
    rw [leibniz_lie a b (P c d)]; ring
  linear_combination hjac

/-- Covariant derivative `(∇_a T)(b, c) = ∇_a(T(b, c)) - T(∇_a b, c) - T(b, ∇_a c)` of the
torsion tensor `T`. -/
def covDerivTorsion (conn : Connection R A L L) (a b c : L) : L :=
  conn a (torsion conn b c) - torsion conn (conn a b) c - torsion conn b (conn a c)

theorem covDerivTorsion_def (conn : Connection R A L L) (a b c : L) :
    covDerivTorsion conn a b c =
      conn a (torsion conn b c) - torsion conn (conn a b) c - torsion conn b (conn a c) := rfl

theorem covDerivTorsion_skew (conn : Connection R A L L) (a b c : L) :
    covDerivTorsion conn a c b = -covDerivTorsion conn a b c := by
  simp only [covDerivTorsion_def, torsion_skew conn c b, torsion_skew conn (conn a c) b,
    torsion_skew conn c (conn a b), map_neg]; abel

/-- **First Bianchi identity** for any `(A, L)`-connection `conn`:
`∑_cyc {R(a, b) c - (∇_a T)(b, c) - T(T(a, b), c)} = 0`. -/
theorem first_bianchi_curvatureEnd (conn : Connection R A L L) (a b c : L) :
    (conn.curvatureEnd a b c - covDerivTorsion conn a b c - torsion conn (torsion conn a b) c) +
      (conn.curvatureEnd b c a - covDerivTorsion conn b c a - torsion conn (torsion conn b c) a) +
      (conn.curvatureEnd c a b - covDerivTorsion conn c a b - torsion conn (torsion conn c a) b) =
      0 := by
  have h1 : ⁅conn b a, c⁆ = -⁅c, conn b a⁆ := (lie_skew (conn b a) c).symm
  have h2 : ⁅conn c b, a⁆ = -⁅a, conn c b⁆ := (lie_skew (conn c b) a).symm
  have h3 : ⁅conn a c, b⁆ = -⁅b, conn a c⁆ := (lie_skew (conn a c) b).symm
  have hjac : ⁅⁅a, b⁆, c⁆ + ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆ = 0 := by
    rw [← lie_skew ⁅a, b⁆ c, ← lie_skew ⁅b, c⁆ a, ← lie_skew ⁅c, a⁆ b,
      ← neg_add, ← neg_add, lie_jacobi c a b, neg_zero]
  simp only [Connection.curvatureEnd_apply, covDerivTorsion_def, torsion_apply, map_sub,
    LinearMap.sub_apply, h1, h2, h3]
  calc _ = -(⁅⁅a, b⁆, c⁆ + ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆) := by abel
    _ = 0 := by rw [hjac, neg_zero]

end TensorCovDeriv

section CurvCovDeriv

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module R L] [Module A L] [LieRingModule L A] [IsScalarTower R A L]

/-- Covariant derivative `(∇_a R)(b, c) = ∇^{\mathrm{End}}_a(R(b, c)) - R(∇_a b, c) -
R(b, ∇_a c)` of the curvature endomorphism tensor `R`. -/
def covDerivCurvatureEnd (conn : Connection R A L L) (a b c : L) : Module.End A L :=
  conn.endConnection a (conn.curvatureEnd b c) - conn.curvatureEnd (conn a b) c -
    conn.curvatureEnd b (conn a c)

theorem covDerivCurvatureEnd_def (conn : Connection R A L L) (a b c : L) :
    covDerivCurvatureEnd conn a b c =
      conn.endConnection a (conn.curvatureEnd b c) - conn.curvatureEnd (conn a b) c -
        conn.curvatureEnd b (conn a c) := rfl

end CurvCovDeriv

section SecondBianchi

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [IsScalarTower R A L]

/-- **Second Bianchi identity (operator form)** for any `(A, L)`-connection `conn`:
`∑_cyc {(∇_a R)(b, c) + R(T(a, b), c)} = 0`. -/
theorem second_bianchi_curvatureEnd (conn : Connection R A L L) (a b c : L) :
    (covDerivCurvatureEnd conn a b c + conn.curvatureEnd (torsion conn a b) c) +
      (covDerivCurvatureEnd conn b c a + conn.curvatureEnd (torsion conn b c) a) +
      (covDerivCurvatureEnd conn c a b + conn.curvatureEnd (torsion conn c a) b) = 0 := by
  have hbi := conn.bianchi_identity a b c
  ext m
  have hbi_m :
      (conn.endConnection a (conn.curvatureEnd b c) m +
        conn.endConnection b (conn.curvatureEnd c a) m +
        conn.endConnection c (conn.curvatureEnd a b) m) -
      (conn.curvatureEnd ⁅a, b⁆ c m + conn.curvatureEnd ⁅b, c⁆ a m +
        conn.curvatureEnd ⁅c, a⁆ b m) = 0 :=
    sub_eq_zero.mpr (LinearMap.congr_fun hbi m)
  have htor : ∀ x y z : L,
      conn.curvatureEnd (torsion conn x y) z m =
        conn.curvatureEnd (conn x y) z m - conn.curvatureEnd (conn y x) z m -
          conn.curvatureEnd ⁅x, y⁆ z m := fun x y z ↦ by
    have h := congrFun (congrArg DFunLike.coe
      (show conn.curvatureBilinear (torsion conn x y) z =
        conn.curvatureBilinear (conn x y) z - conn.curvatureBilinear (conn y x) z -
          conn.curvatureBilinear ⁅x, y⁆ z by
        rw [torsion_apply, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply])) m
    simpa [Connection.curvatureBilinear_apply] using h
  have hskew : ∀ x y : L, conn.curvatureEnd x y m = -conn.curvatureEnd y x m := fun x y ↦ by
    have h := LinearMap.congr_fun (conn.curvatureEnd_skew y x) m
    simpa [LinearMap.neg_apply] using h
  simp only [LinearMap.add_apply, LinearMap.zero_apply, covDerivCurvatureEnd_def,
    LinearMap.sub_apply, htor]
  rw [hskew b (conn a c), hskew c (conn b a), hskew a (conn c b)]
  calc _ = (conn.endConnection a (conn.curvatureEnd b c) m +
        conn.endConnection b (conn.curvatureEnd c a) m +
        conn.endConnection c (conn.curvatureEnd a b) m) -
      (conn.curvatureEnd ⁅a, b⁆ c m + conn.curvatureEnd ⁅b, c⁆ a m +
        conn.curvatureEnd ⁅c, a⁆ b m) := by abel
    _ = 0 := hbi_m

/-- **Second Bianchi identity (`(0, 4)` metric form)**: for any connection `conn`
preserving a bilinear form `g`,
`∑_cyc {(∇_a R₀₄)(b, c, d, e) + R₀₄(T(a, b), c, d, e)} = 0`. -/
theorem second_bianchi_curv04 (conn : Connection R A L L) (g : LinearMap.BilinForm A L)
    (hg : ∀ u v w : L, ⁅u, g v w⁆ = g (conn u v) w + g v (conn u w))
    (R₀₄ : L →ₗ[A] L →ₗ[A] L →ₗ[A] L →ₗ[A] A)
    (hR : ∀ u v w z : L, R₀₄ u v w z = g (conn.curvatureEnd u v w) z)
    (a b c d e : L) :
    (covDerivQuadrilin conn a R₀₄ b c d e + R₀₄ (torsion conn a b) c d e) +
      (covDerivQuadrilin conn b R₀₄ c a d e + R₀₄ (torsion conn b c) a d e) +
      (covDerivQuadrilin conn c R₀₄ a b d e + R₀₄ (torsion conn c a) b d e) = 0 := by
  have hcov : ∀ x y z : L,
      covDerivQuadrilin conn x R₀₄ y z d e =
        g (covDerivCurvatureEnd conn x y z d) e := fun x y z ↦ by
    simp only [covDerivQuadrilin_apply, hR, covDerivCurvatureEnd_def, LinearMap.sub_apply,
      Connection.endConnection_apply, map_sub, hg x (conn.curvatureEnd y z d) e]
    ring
  rw [hcov a b c, hcov b c a, hcov c a b, hR (torsion conn a b), hR (torsion conn b c),
    hR (torsion conn c a)]
  have hsb := LinearMap.congr_fun (second_bianchi_curvatureEnd conn a b c) d
  have hg0 := congrArg (fun v : L ↦ g v e) hsb
  simp only [LinearMap.add_apply, map_add, map_zero, LinearMap.zero_apply] at hg0
  exact hg0

end SecondBianchi

section DualAndRicci

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Total covariant derivative `(b, c) ↦ (∇_b α)(c)` of a `1`-form `α : L →ₗ[A] A`,
packaged as an `A`-bilinear form. -/
def covDerivDualForm (conn : Connection R A L L) (α : L →ₗ[A] A) :
    LinearMap.BilinForm A L where
  toFun b := covDerivDual conn b α
  map_add' b₁ b₂ := by
    ext c
    simp only [covDerivDual_apply, LinearMap.add_apply, add_lie, map_add]
    ring
  map_smul' r b := covDerivDual_smul_left conn r b α

@[simp, grind =] theorem covDerivDualForm_apply (conn : Connection R A L L) (α : L →ₗ[A] A)
    (b c : L) : covDerivDualForm conn α b c = covDerivDual conn b α c := rfl

theorem covDerivDualForm_extDerivFun (conn : Connection R A L L) (f : A) :
    covDerivDualForm conn (extDerivFun (L := L) f) = connHessian conn f := rfl

/-- Second covariant derivative `(∇²_{a, b} α)(c) = (∇_a (∇ α))(b, c)` of a
`1`-form `α`. -/
def covDeriv2Dual (conn : Connection R A L L) (a b : L) (α : L →ₗ[A] A) : L →ₗ[A] A :=
  covDerivBilin conn a (covDerivDualForm conn α) b

@[grind =] theorem covDeriv2Dual_apply (conn : Connection R A L L) (a b : L) (α : L →ₗ[A] A)
    (c : L) :
    covDeriv2Dual conn a b α c =
      covDerivDual conn a (covDerivDual conn b α) c - covDerivDual conn (conn a b) α c := by
  change covDerivBilin conn a (covDerivDualForm conn α) b c = _
  simp only [covDerivBilin_apply, covDerivDualForm_apply, covDerivDual_apply]; ring

/-- **Ricci commutation identity for `1`-forms**:
`(∇²_{a, b} α)(c) - (∇²_{b, a} α)(c) = -α(R(a, b) c) - (∇_{T(a, b)} α)(c)`. -/
theorem ricci_commutation_dual (conn : Connection R A L L) (a b : L) (α : L →ₗ[A] A) (c : L) :
    covDeriv2Dual conn a b α c - covDeriv2Dual conn b a α c =
      -α (conn.curvatureEnd a b c) - covDerivDual conn (torsion conn a b) α c := by
  simp only [covDeriv2Dual_apply, covDerivDual_apply, Connection.curvatureEnd_apply,
    torsion_apply, map_sub, LinearMap.sub_apply, lie_sub, sub_lie]
  have hjac : ⁅a, ⁅b, α c⁆⁆ - ⁅b, ⁅a, α c⁆⁆ - ⁅⁅a, b⁆, α c⁆ = 0 := by
    rw [leibniz_lie a b (α c)]; ring
  linear_combination hjac

/-- **Ricci commutation identity for Hessians** (`α = df`):
`(∇_a (∇ df))(b, c) - (∇_b (∇ df))(a, c) = -⁅R(a, b) c, f⁆ - (∇ df)(T(a, b), c)`. -/
theorem ricci_commutation_hessian (conn : Connection R A L L) (f : A) (a b c : L) :
    covDerivBilin conn a (connHessian conn f) b c -
        covDerivBilin conn b (connHessian conn f) a c =
      -⁅conn.curvatureEnd a b c, f⁆ - connHessian conn f (torsion conn a b) c := by
  have h := ricci_commutation_dual conn a b (extDerivFun (L := L) f) c
  simpa [covDeriv2Dual, covDerivDualForm_extDerivFun, hessian_eq_covDerivDual] using h

end DualAndRicci

/-! ### Compatibility of Horizontal Traces with Covariant Differentiation -/

namespace ParacontactHermitian

namespace AdaptedFrame

section TraceCovDeriv

variable {R A L : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L]

private theorem sum_fin_split_lt {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (f i j + f j i)) := by
  have hsplit : ∀ i j : Fin n,
      f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [ne_of_lt h, not_lt_of_gt h, h]
    · simp
    · simp [ne_of_gt h, not_lt_of_gt h, h]
  calc ∑ i : Fin n, ∑ j : Fin n, f i j
      = ∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
            (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n, (if i = j then f i j else 0)) +
        (∑ i : Fin n, ∑ j : Fin n, (if i < j then f i j else 0)) +
        (∑ i : Fin n, ∑ j : Fin n, (if j < i then f i j else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin n, f i i) +
        ((∑ i : Fin n, ∑ j : Fin n, (if i < j then f i j else 0)) +
          (∑ i : Fin n, ∑ j : Fin n, (if i < j then f j i else 0))) := by
      rw [add_assoc]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp
      · congr 1; rw [Finset.sum_comm]
    _ = (∑ i : Fin n, f i i) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (f i j + f j i)) := by
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- **Horizontal trace commutes with covariant differentiation** unconditionally over any
commutative ring `A` (no `Invertible (2 : A)` or parallel-frame assumption needed), whenever `conn`
preserves `(I, η, g)`. -/
theorem horizTrace_covDerivBilin {S : ParacontactHermitian A L} {n : ℕ} (F : AdaptedFrame S n)
    (conn : Connection R A L L) (A_dir : L) (P : LinearMap.BilinForm A L)
    (hI : ∀ u v : L, conn u (S.I v) = S.I (conn u v))
    (hη : ∀ u v : L, ⁅u, S.η v⁆ = S.η (conn u v))
    (hg : ∀ u v w : L, ⁅u, S.g v w⁆ = S.g (conn u v) w + S.g v (conn u w)) :
    F.horizTrace (fun X Y ↦ covDerivBilin conn A_dir P X Y) =
      ⁅A_dir, F.horizTrace (fun X Y ↦ P X Y)⁆ := by
  let M : Fin n → Fin n → A := fun i j ↦ S.g (conn A_dir (F.e i)) (F.e j)
  let N : Fin n → Fin n → A := fun i j ↦ S.g (conn A_dir (F.e i)) (S.I (F.e j))
  have hsign2 : ∀ i : Fin n, 2 * ⁅A_dir, F.sign i⁆ = 0 := fun i ↦ by
    have hsq : ⁅A_dir, F.sign i * F.sign i⁆ = 0 := by
      rw [F.sign_sq, LieRinehartRing.lie_one_right]
    rw [LieRinehartRing.leibniz_mul_right, smul_eq_mul] at hsq
    calc 2 * ⁅A_dir, F.sign i⁆
        = 2 * ((F.sign i * F.sign i) * ⁅A_dir, F.sign i⁆) := by rw [F.sign_sq, one_mul]
      _ = 0 := by linear_combination F.sign i * hsq
  have hM_diag : ∀ i : Fin n, 2 * M i i = -⁅A_dir, F.sign i⁆ := fun i ↦ by
    have h := hg A_dir (F.e i) (F.e i)
    rw [F.g_e_self, S.g_symm (F.e i) (conn A_dir (F.e i))] at h
    change ⁅A_dir, F.sign i⁆ = M i i + M i i at h
    linear_combination -h + hsign2 i
  have hM_skew : ∀ i j : Fin n, i ≠ j → M i j + M j i = 0 := fun i j hij ↦ by
    have h := hg A_dir (F.e i) (F.e j)
    rw [F.g_e_e, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hij heq)), lie_zero,
      S.g_symm (F.e i) (conn A_dir (F.e j))] at h
    exact h.symm
  have hN_symm : ∀ i j : Fin n, N i j = N j i := fun i j ↦ by
    have h := hg A_dir (F.e i) (S.I (F.e j))
    have hηc : S.η (conn A_dir (F.e j)) = 0 := by rw [← hη, F.η_e, lie_zero]
    have hswap : S.g (F.e i) (S.I (conn A_dir (F.e j))) = -N j i := by
      calc S.g (F.e i) (S.I (conn A_dir (F.e j)))
          = S.g (S.I (S.I (F.e i))) (S.I (conn A_dir (F.e j))) := by rw [F.I_I_e]
        _ = -S.g (S.I (F.e i)) (conn A_dir (F.e j)) :=
            S.g_I_I_of_ker (S.η_I (F.e i)) hηc
        _ = -N j i := by rw [S.g_symm]
    rw [F.g_e_Ie, lie_zero, hI A_dir (F.e j), hswap] at h
    change 0 = N i j + -N j i at h
    linear_combination -h
  have hexp_e : ∀ i : Fin n, conn A_dir (F.e i) =
      ∑ j : Fin n, F.sign j • (M i j • F.e j - N i j • S.I (F.e j)) := fun i ↦ by
    have hηc : S.η (conn A_dir (F.e i)) = 0 := by rw [← hη, F.η_e, lie_zero]
    rw [← S.horizProj_eq_self_iff.mpr hηc, F.horiz_decomp]
  have hexp_Ie : ∀ i : Fin n, conn A_dir (S.I (F.e i)) =
      ∑ j : Fin n, F.sign j • (M i j • S.I (F.e j) - N i j • F.e j) := fun i ↦ by
    rw [hI, hexp_e, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_sub, map_smul, map_smul, F.I_I_e]
  let Q : Fin n → Fin n → A := fun i j ↦
    F.sign i * F.sign j *
      (P (F.e j) (F.e i) + P (F.e i) (F.e j) -
        P (S.I (F.e j)) (S.I (F.e i)) - P (S.I (F.e i)) (S.I (F.e j)))
  let R : Fin n → Fin n → A := fun i j ↦
    F.sign i * F.sign j *
      (P (S.I (F.e j)) (F.e i) + P (F.e i) (S.I (F.e j)) -
        P (F.e j) (S.I (F.e i)) - P (S.I (F.e i)) (F.e j))
  have hQ_symm : ∀ i j : Fin n, Q j i = Q i j := fun i j ↦ by simp only [Q]; ring
  have hR_skew : ∀ i j : Fin n, R j i = -R i j := fun i j ↦ by simp only [R]; ring
  have hMQ : (∑ i : Fin n, ∑ j : Fin n, M i j * Q i j) =
      ∑ i : Fin n, -⁅A_dir, F.sign i⁆ *
        (P (F.e i) (F.e i) - P (S.I (F.e i)) (S.I (F.e i))) := by
    rw [sum_fin_split_lt]
    have hoff : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (M i j * Q i j + M j i * Q j i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
        rw [hQ_symm j i, ← add_mul, hM_skew i j hij, zero_mul]
    rw [hoff, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hQi : Q i i = 2 * (P (F.e i) (F.e i) - P (S.I (F.e i)) (S.I (F.e i))) := by
      simp only [Q]
      calc F.sign i * F.sign i *
          (P (F.e i) (F.e i) + P (F.e i) (F.e i) -
            P (S.I (F.e i)) (S.I (F.e i)) - P (S.I (F.e i)) (S.I (F.e i)))
          = (F.sign i * F.sign i) *
              (2 * (P (F.e i) (F.e i) - P (S.I (F.e i)) (S.I (F.e i)))) := by ring
        _ = 2 * (P (F.e i) (F.e i) - P (S.I (F.e i)) (S.I (F.e i))) := by rw [F.sign_sq, one_mul]
    rw [hQi, ← mul_assoc, mul_comm (M i i) 2, hM_diag i]
  have hNR : (∑ i : Fin n, ∑ j : Fin n, N i j * R i j) = 0 := by
    rw [sum_fin_split_lt]
    have hdiag : (∑ i : Fin n, N i i * R i i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp only [R]; ring
    have hoff : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (N i j * R i j + N j i * R j i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hN_symm j i, hR_skew j i]; ring
    rw [hdiag, hoff, add_zero]
  have hconn_sum :
      (∑ i : Fin n, F.sign i *
        ((P (conn A_dir (F.e i)) (F.e i) + P (F.e i) (conn A_dir (F.e i))) -
          (P (conn A_dir (S.I (F.e i))) (S.I (F.e i)) +
            P (S.I (F.e i)) (conn A_dir (S.I (F.e i)))))) =
      ∑ i : Fin n, -⁅A_dir, F.sign i⁆ *
        (P (F.e i) (F.e i) - P (S.I (F.e i)) (S.I (F.e i))) := by
    calc _ = ∑ i : Fin n, ∑ j : Fin n, (M i j * Q i j - N i j * R i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hexp_e i, hexp_Ie i]
          simp only [map_sum, LinearMap.sum_apply, map_smul, map_sub,
            LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [M, N, Q, R]; ring
      _ = (∑ i : Fin n, ∑ j : Fin n, M i j * Q i j) -
          (∑ i : Fin n, ∑ j : Fin n, N i j * R i j) := by
          simp only [Finset.sum_sub_distrib]
      _ = ∑ i : Fin n, -⁅A_dir, F.sign i⁆ *
          (P (F.e i) (F.e i) - P (S.I (F.e i)) (S.I (F.e i))) := by
          rw [hMQ, hNR, sub_zero]
  rw [horizTrace_def, horizTrace_def, lie_sum]
  simp only [covDerivBilin_apply, LieRinehartRing.leibniz_mul_right, smul_eq_mul, lie_sub]
  have hsplit :
      (∑ i : Fin n, F.sign i *
        ((⁅A_dir, P (F.e i) (F.e i)⁆ - P (conn A_dir (F.e i)) (F.e i) -
            P (F.e i) (conn A_dir (F.e i))) -
          (⁅A_dir, P (S.I (F.e i)) (S.I (F.e i))⁆ -
            P (conn A_dir (S.I (F.e i))) (S.I (F.e i)) -
            P (S.I (F.e i)) (conn A_dir (S.I (F.e i)))))) =
      (∑ i : Fin n, F.sign i *
        (⁅A_dir, P (F.e i) (F.e i)⁆ - ⁅A_dir, P (S.I (F.e i)) (S.I (F.e i))⁆)) -
      (∑ i : Fin n, F.sign i *
        ((P (conn A_dir (F.e i)) (F.e i) + P (F.e i) (conn A_dir (F.e i))) -
          (P (conn A_dir (S.I (F.e i))) (S.I (F.e i)) +
            P (S.I (F.e i)) (conn A_dir (S.I (F.e i)))))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hconn_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Horizontal symplectic trace commutes with covariant differentiation** unconditionally over
any commutative ring `A` whenever `conn` preserves `(I, η, g)`. -/
theorem horizSympTrace_covDerivBilin {S : ParacontactHermitian A L} {n : ℕ} (F : AdaptedFrame S n)
    (conn : Connection R A L L) (A_dir : L) (P : LinearMap.BilinForm A L)
    (hI : ∀ u v : L, conn u (S.I v) = S.I (conn u v))
    (hη : ∀ u v : L, ⁅u, S.η v⁆ = S.η (conn u v))
    (hg : ∀ u v w : L, ⁅u, S.g v w⁆ = S.g (conn u v) w + S.g v (conn u w)) :
    F.horizSympTrace (fun X Y ↦ covDerivBilin conn A_dir P X Y) =
      ⁅A_dir, F.horizSympTrace (fun X Y ↦ P X Y)⁆ := by
  let PI : LinearMap.BilinForm A L := P.compRight S.I
  have hcov : ∀ X Y : L, covDerivBilin conn A_dir P X (S.I Y) = covDerivBilin conn A_dir PI X Y :=
    fun X Y ↦ by
      simp only [covDerivBilin_apply, PI, hI A_dir Y]; rfl
  rw [F.horizSympTrace_eq_horizTrace_I_right, F.horizSympTrace_eq_horizTrace_I_right]
  simp_rw [hcov]
  exact F.horizTrace_covDerivBilin conn A_dir PI hI hη hg

end TraceCovDeriv

end AdaptedFrame

/-! ### Canonical Paracontact (Zamkovoy) Connection -/

section Zamkovoy

variable {R A L : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L]

/-- Predicate characterizing the canonical paracontact (Zamkovoy) connection `conn` on a
paracontact Hermitian structure `S`: it preserves `(ξ, I, η, g)`, has horizontal torsion
`T(X, Y) = -(2 * ω(X, Y)) • ξ` (`= -dη(X, Y) • ξ`), and has horizontal, `g`-symmetric,
`I`-invariant Reeb torsion `τ(X, Y) = g(T(ξ, X), Y)`. -/
structure IsZamkovoyConnection (S : ParacontactHermitian A L)
    (conn : Connection R A L L) : Prop where
  /-- The Reeb vector field `ξ` is parallel: `∇_u ξ = 0`. -/
  covDeriv_ξ : ∀ u : L, conn u S.ξ = 0
  /-- The paracomplex endomorphism `I` is parallel: `∇_u (I v) = I (∇_u v)`. -/
  covDeriv_I : ∀ u v : L, conn u (S.I v) = S.I (conn u v)
  /-- The contact `1`-form `η` is parallel: `⁅u, η v⁆ = η (∇_u v)`. -/
  covDeriv_η : ∀ u v : L, ⁅u, S.η v⁆ = S.η (conn u v)
  /-- Metric compatibility: `⁅u, g(v, w)⁆ = g(∇_u v, w) + g(v, ∇_u w)`. -/
  covDeriv_g : ∀ u v w : L, ⁅u, S.g v w⁆ = S.g (conn u v) w + S.g v (conn u w)
  /-- Horizontal torsion law: `T(X, Y) = -(2 * ω(X, Y)) • ξ` for `X, Y ∈ ker η`. -/
  torsion_horiz : ∀ X Y : L, S.η X = 0 → S.η Y = 0 →
    torsion conn X Y = -(2 * S.ω X Y) • S.ξ
  /-- Reeb torsion is horizontal: `η(T(ξ, X)) = 0` for `X ∈ ker η`. -/
  torsion_ξ_horiz : ∀ X : L, S.η X = 0 → S.η (torsion conn S.ξ X) = 0
  /-- Symmetry of the Zamkovoy torsion tensor `τ(X, Y) = g(T(ξ, X), Y)` on `ker η`. -/
  torsion_ξ_symm : ∀ X Y : L, S.η X = 0 → S.η Y = 0 →
    S.g (torsion conn S.ξ X) Y = S.g (torsion conn S.ξ Y) X
  /-- `I`-invariance `τ(I X, I Y) = τ(X, Y)` of the Zamkovoy torsion tensor on `ker η`. -/
  torsion_ξ_I_I : ∀ X Y : L, S.η X = 0 → S.η Y = 0 →
    S.g (torsion conn S.ξ (S.I X)) (S.I Y) = S.g (torsion conn S.ξ X) Y

/-- The horizontal Zamkovoy torsion endomorphism `v ↦ T(ξ, horizProj v)` (`= T(ξ, v)`). -/
def torsionEnd (S : ParacontactHermitian A L) (conn : Connection R A L L) : L →ₗ[A] L :=
  (torsion conn S.ξ).comp S.horizProj

@[grind =] theorem torsionEnd_apply (S : ParacontactHermitian A L)
    (conn : Connection R A L L) (v : L) :
    S.torsionEnd conn v = torsion conn S.ξ (S.horizProj v) := rfl

@[simp, grind =] theorem torsionEnd_ξ (S : ParacontactHermitian A L) (conn : Connection R A L L) :
    S.torsionEnd conn S.ξ = 0 := by simp [torsionEnd_apply]

theorem torsionEnd_eq_torsion_ξ (S : ParacontactHermitian A L) (conn : Connection R A L L)
    (v : L) : S.torsionEnd conn v = torsion conn S.ξ v := by
  rw [torsionEnd_apply, S.horizProj_apply, map_add, map_smul, torsion_self, smul_zero, add_zero]

/-- The Zamkovoy torsion bilinear form `τ(u, v) = g(T(ξ, horizProj u), horizProj v)`. -/
def τ (S : ParacontactHermitian A L) (conn : Connection R A L L) : LinearMap.BilinForm A L :=
  S.g.comp (S.torsionEnd conn) S.horizProj

theorem τ_def (S : ParacontactHermitian A L) (conn : Connection R A L L) :
    S.τ conn = S.g.comp (S.torsionEnd conn) S.horizProj := rfl

@[grind =] theorem τ_apply (S : ParacontactHermitian A L) (conn : Connection R A L L)
    (u v : L) : S.τ conn u v = S.g (torsion conn S.ξ (S.horizProj u)) (S.horizProj v) := rfl

@[simp, grind =] theorem τ_ξ_left (S : ParacontactHermitian A L) (conn : Connection R A L L)
    (v : L) : S.τ conn S.ξ v = 0 := by simp [τ_apply]

@[simp, grind =] theorem τ_ξ_right (S : ParacontactHermitian A L) (conn : Connection R A L L)
    (u : L) : S.τ conn u S.ξ = 0 := by simp [τ_apply]

theorem τ_apply_ker (S : ParacontactHermitian A L) (conn : Connection R A L L) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) : S.τ conn X Y = S.g (torsion conn S.ξ X) Y := by
  rw [τ_apply, S.horizProj_eq_self_iff.mpr hX, S.horizProj_eq_self_iff.mpr hY]

namespace IsZamkovoyConnection

variable {S : ParacontactHermitian A L} {conn : Connection R A L L}

theorem covDerivDual_η {R₀ : Type*} [CommRing R₀] [Algebra R₀ A] [LieAlgebra R₀ L]
    [LieRinehartAlgebra R₀ A L] {conn₀ : Connection R₀ A L L}
    (h : S.IsZamkovoyConnection conn₀) (u : L) : covDerivDual conn₀ u S.η = 0 := by
  ext v; simp [covDerivDual_apply, h.covDeriv_η u v]

theorem covDerivBilin_g (h : S.IsZamkovoyConnection conn) (u : L) :
    covDerivBilin conn u S.g = 0 := by
  ext v w; simp [h.covDeriv_g u v w]

theorem covDeriv_ω (h : S.IsZamkovoyConnection conn) (u v w : L) :
    ⁅u, S.ω v w⁆ = S.ω (conn u v) w + S.ω v (conn u w) := by
  simp only [ω_apply, h.covDeriv_g u (S.I v) w, h.covDeriv_I u v]

theorem covDerivBilin_ω (h : S.IsZamkovoyConnection conn) (u : L) :
    covDerivBilin conn u S.ω = 0 := by
  ext v w; rw [covDerivBilin_apply, h.covDeriv_ω u v w]; simp

theorem covDeriv_horizProj (h : S.IsZamkovoyConnection conn) (u v : L) :
    conn u (S.horizProj v) = S.horizProj (conn u v) := by
  rw [horizProj_apply, map_add, Connection.leibniz, h.covDeriv_ξ, smul_zero, add_zero,
    h.covDeriv_η, horizProj_apply]

theorem η_torsion (h : S.IsZamkovoyConnection conn) (u v : L) :
    S.η (torsion conn u v) = 2 * S.ω u v := by
  rw [torsion_apply, map_sub, map_sub, ← h.covDeriv_η u v, ← h.covDeriv_η v u]
  exact S.dη_eq u v

@[simp, grind =] theorem η_torsion_ξ (h : S.IsZamkovoyConnection conn) (v : L) :
    S.η (torsion conn S.ξ v) = 0 := by
  rw [h.η_torsion, S.ω_ξ_left, mul_zero]

theorem η_torsionEnd (h : S.IsZamkovoyConnection conn) (v : L) :
    S.η (S.torsionEnd conn v) = 0 := h.η_torsion_ξ (S.horizProj v)

theorem τ_eq_g_torsion_ξ (h : S.IsZamkovoyConnection conn) (u v : L) :
    S.τ conn u v = S.g (torsion conn S.ξ u) v := by
  rw [τ_apply, S.g_horizProj_right, h.η_torsion_ξ, zero_mul, add_zero, ← S.torsionEnd_apply,
    S.torsionEnd_eq_torsion_ξ]

theorem τ_symm (h : S.IsZamkovoyConnection conn) (u v : L) : S.τ conn u v = S.τ conn v u :=
  h.torsion_ξ_symm (S.horizProj u) (S.horizProj v) (S.η_horizProj u) (S.η_horizProj v)

theorem τ_I_I (h : S.IsZamkovoyConnection conn) (u v : L) :
    S.τ conn (S.I u) (S.I v) = S.τ conn u v := by
  have h1 := h.torsion_ξ_I_I (S.horizProj u) (S.horizProj v) (S.η_horizProj u) (S.η_horizProj v)
  simpa only [τ_apply, S.horizProj_I, S.I_horizProj] using h1

theorem τ_I_swap (h : S.IsZamkovoyConnection conn) (u v : L) :
    S.τ conn (S.I u) v = S.τ conn u (S.I v) := by
  have h1 := h.τ_I_I (S.I u) v
  rw [← S.horizProj_eq_I_I, τ_apply, S.horizProj_horizProj, ← τ_apply] at h1
  exact h1.symm

/-- Anti-commutation `T(ξ, I v) = -I (T(ξ, v))` when `g` is nondegenerate. -/
theorem torsion_ξ_I (h : S.IsZamkovoyConnection conn) (hnd : S.g.Nondegenerate) (v : L) :
    torsion conn S.ξ (S.I v) = -S.I (torsion conn S.ξ v) := by
  apply sub_eq_zero.mp; rw [sub_neg_eq_add]
  refine hnd.1 _ fun w ↦ ?_
  rw [map_add, LinearMap.add_apply, ← h.τ_eq_g_torsion_ξ, ← S.ω_apply, S.ω_skew, S.ω_apply,
    S.g_symm (S.I w), ← h.τ_eq_g_torsion_ξ, h.τ_I_swap, add_neg_cancel]

/-- Lie derivative identity on horizontal vectors `X, Y ∈ ker η`:
`2 * τ(X, Y) = ⁅ξ, g(X, Y)⁆ - g(⁅ξ, X⁆, Y) - g(X, ⁅ξ, Y⁆)`. -/
theorem two_mul_τ_eq_lieDeriv (h : S.IsZamkovoyConnection conn) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) :
    2 * S.τ conn X Y = ⁅S.ξ, S.g X Y⁆ - S.g ⁅S.ξ, X⁆ Y - S.g X ⁅S.ξ, Y⁆ := by
  have hT : ∀ Z : L, torsion conn S.ξ Z = conn S.ξ Z - ⁅S.ξ, Z⁆ := fun Z ↦ by
    rw [torsion_apply, h.covDeriv_ξ Z, sub_zero]
  rw [S.τ_apply_ker conn hX hY]
  calc 2 * S.g (torsion conn S.ξ X) Y
      = S.g (torsion conn S.ξ X) Y + S.g (torsion conn S.ξ Y) X := by
        rw [h.torsion_ξ_symm X Y hX hY, two_mul]
    _ = S.g (conn S.ξ X - ⁅S.ξ, X⁆) Y + S.g X (conn S.ξ Y - ⁅S.ξ, Y⁆) := by
        rw [hT X, hT Y, S.g_symm (conn S.ξ Y - ⁅S.ξ, Y⁆) X]
    _ = (S.g (conn S.ξ X) Y + S.g X (conn S.ξ Y)) -
          S.g ⁅S.ξ, X⁆ Y - S.g X ⁅S.ξ, Y⁆ := by
        simp only [map_sub, LinearMap.sub_apply]; ring
    _ = ⁅S.ξ, S.g X Y⁆ - S.g ⁅S.ξ, X⁆ Y - S.g X ⁅S.ξ, Y⁆ := by
        rw [h.covDeriv_g S.ξ X Y]

/-- The Zamkovoy torsion `τ` is horizontally trace-free unconditionally. -/
theorem horizTrace_τ_eq_zero (h : S.IsZamkovoyConnection conn) {n : ℕ} (F : AdaptedFrame S n) :
    F.horizTrace (fun X Y ↦ S.τ conn X Y) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    simp only [h.τ_I_I (F.e i) (F.e i), sub_self, mul_zero]

/-- The Zamkovoy torsion `τ` is symplectically trace-free unconditionally. -/
theorem horizSympTrace_τ_eq_zero (h : S.IsZamkovoyConnection conn) {n : ℕ}
    (F : AdaptedFrame S n) :
    F.horizSympTrace (fun X Y ↦ S.τ conn X Y) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    simp only [h.τ_I_swap (F.e i) (F.e i), sub_self, mul_zero]

/-- Horizontal Zamkovoy Hessian antisymmetry:
`connHessian conn f X Y - connHessian conn f Y X = 2 * ω(X, Y) * ⁅ξ, f⁆`. -/
theorem hessian_sub_swap_horiz (h : S.IsZamkovoyConnection conn) (f : A) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) :
    connHessian conn f X Y - connHessian conn f Y X = 2 * S.ω X Y * ⁅S.ξ, f⁆ := by
  rw [hessian_sub_swap, h.torsion_horiz X Y hX hY, LieRinehartRing.lie_smul_eq_mul,
    neg_mul, neg_neg]

/-- Symplectic trace of the Zamkovoy Hessian:
`horizSympTrace (connHessian conn f) = -(2 * n) * ⁅ξ, f⁆`. -/
theorem horizSympTrace_hessian (h : S.IsZamkovoyConnection conn) {n : ℕ} (F : AdaptedFrame S n)
    (f : A) :
    F.horizSympTrace (fun X Y ↦ connHessian conn f X Y) = -(2 * (n : A)) * ⁅S.ξ, f⁆ := by
  rw [AdaptedFrame.horizSympTrace_def]
  have ht : ∀ i : Fin n, F.sign i * (connHessian conn f (F.e i) (S.I (F.e i)) -
      connHessian conn f (S.I (F.e i)) (F.e i)) = -(2 * ⁅S.ξ, f⁆) := fun i ↦ by
    rw [h.hessian_sub_swap_horiz f (F.η_e i) (F.η_Ie i), S.ω_apply, F.g_Ie_self]
    calc F.sign i * (2 * (-F.sign i) * ⁅S.ξ, f⁆)
        = -(2 * (F.sign i * F.sign i) * ⁅S.ξ, f⁆) := by ring
      _ = -(2 * ⁅S.ξ, f⁆) := by rw [F.sign_sq i, mul_one]
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Trace commutation for `IsZamkovoyConnection`:
`F.horizTrace (covDerivBilin conn A_dir P) = ⁅A_dir, F.horizTrace P⁆`. -/
theorem horizTrace_covDerivBilin (h : S.IsZamkovoyConnection conn) {n : ℕ}
    (F : AdaptedFrame S n) (A_dir : L) (P : LinearMap.BilinForm A L) :
    F.horizTrace (fun X Y ↦ covDerivBilin conn A_dir P X Y) =
      ⁅A_dir, F.horizTrace (fun X Y ↦ P X Y)⁆ :=
  F.horizTrace_covDerivBilin conn A_dir P h.covDeriv_I h.covDeriv_η h.covDeriv_g

/-- Symplectic trace commutation for `IsZamkovoyConnection`:
`F.horizSympTrace (covDerivBilin conn A_dir P) = ⁅A_dir, F.horizSympTrace P⁆`. -/
theorem horizSympTrace_covDerivBilin (h : S.IsZamkovoyConnection conn) {n : ℕ}
    (F : AdaptedFrame S n) (A_dir : L) (P : LinearMap.BilinForm A L) :
    F.horizSympTrace (fun X Y ↦ covDerivBilin conn A_dir P X Y) =
      ⁅A_dir, F.horizSympTrace (fun X Y ↦ P X Y)⁆ :=
  F.horizSympTrace_covDerivBilin conn A_dir P h.covDeriv_I h.covDeriv_η h.covDeriv_g

end IsZamkovoyConnection

/-- **Uniqueness of the Zamkovoy connection** assuming `g` is nondegenerate and `2` is a
non-zero-divisor in `A`. -/
theorem zamkovoyConnection_unique_of_two_mul_eq_zero
    {S : ParacontactHermitian A L} {conn₁ conn₂ : Connection R A L L}
    (h₁ : S.IsZamkovoyConnection conn₁) (h₂ : S.IsZamkovoyConnection conn₂)
    (hnd : S.g.Nondegenerate) (h2 : ∀ x : A, 2 * x = 0 → x = 0) : conn₁ = conn₂ := by
  have eq_zero_of_neg : ∀ x : A, x = -x → x = 0 := fun x hx ↦
    h2 x (by linear_combination hx)
  set D : L →ₗ[A] Module.End A L := conn₁ -ᵥ conn₂
  have hD_ξ : ∀ u, D u S.ξ = 0 := fun u ↦ by
    change conn₁ u S.ξ - conn₂ u S.ξ = 0; rw [h₁.covDeriv_ξ, h₂.covDeriv_ξ, sub_self]
  have hD_η : ∀ u v, S.η (D u v) = 0 := fun u v ↦ by
    change S.η (conn₁ u v - conn₂ u v) = 0
    rw [map_sub, ← h₁.covDeriv_η, ← h₂.covDeriv_η, sub_self]
  have hD_skew : ∀ u v w, S.g (D u v) w = -S.g (D u w) v := fun u v w ↦ by
    have hsum : S.g (D u v) w + S.g v (D u w) = 0 := by
      change S.g (conn₁ u v - conn₂ u v) w + S.g v (conn₁ u w - conn₂ u w) = 0
      simp only [map_sub, LinearMap.sub_apply]
      linear_combination h₂.covDeriv_g u v w - h₁.covDeriv_g u v w
    rw [S.g_symm v (D u w)] at hsum; exact eq_neg_of_add_eq_zero_left hsum
  have hD_symm : ∀ X Y, S.η X = 0 → S.η Y = 0 → D X Y = D Y X := fun X Y hX hY ↦ by
    apply sub_eq_zero.mp
    have ht : (conn₁ X Y - conn₂ X Y) - (conn₁ Y X - conn₂ Y X) =
        torsion conn₁ X Y - torsion conn₂ X Y := by simp only [torsion_apply]; abel
    change (conn₁ X Y - conn₂ X Y) - (conn₁ Y X - conn₂ Y X) = 0
    rw [ht, h₁.torsion_horiz X Y hX hY, h₂.torsion_horiz X Y hX hY, sub_self]
  have hD_horiz : ∀ X Y, S.η X = 0 → S.η Y = 0 → D X Y = 0 := fun X Y hX hY ↦
    hnd.1 _ fun w ↦ by
      rw [S.eq_horizProj_sub_η_smul_ξ w, map_sub, map_smul, S.g_ξ, hD_η, smul_zero, sub_zero]
      set Z := S.horizProj w; have hZ : S.η Z = 0 := S.η_horizProj w
      exact eq_zero_of_neg _ (by
        calc S.g (D X Y) Z = -S.g (D X Z) Y := hD_skew X Y Z
          _ = -S.g (D Z X) Y := by rw [hD_symm X Z hX hZ]
          _ = S.g (D Z Y) X := by rw [hD_skew Z X Y, neg_neg]
          _ = S.g (D Y Z) X := by rw [hD_symm Z Y hZ hY]
          _ = -S.g (D Y X) Z := hD_skew Y Z X
          _ = -S.g (D X Y) Z := by rw [hD_symm Y X hY hX])
  have hD_ξ_horiz : ∀ Y, S.η Y = 0 → D S.ξ Y = 0 := fun Y hY ↦
    hnd.1 _ fun w ↦ by
      rw [S.eq_horizProj_sub_η_smul_ξ w, map_sub, map_smul, S.g_ξ, hD_η, smul_zero, sub_zero]
      set Z := S.horizProj w; have hZ : S.η Z = 0 := S.η_horizProj w
      have hT : ∀ X, D S.ξ X = torsion conn₁ S.ξ X - torsion conn₂ S.ξ X := fun X ↦ by
        change conn₁ S.ξ X - conn₂ S.ξ X = torsion conn₁ S.ξ X - torsion conn₂ S.ξ X
        simp only [torsion_apply, h₁.covDeriv_ξ, h₂.covDeriv_ξ, sub_zero]; abel
      have hsym : S.g (D S.ξ Y) Z = S.g (D S.ξ Z) Y := by
        rw [hT Y, hT Z, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
          h₁.torsion_ξ_symm Y Z hY hZ, h₂.torsion_ξ_symm Y Z hY hZ]
      exact eq_zero_of_neg _ ((hD_skew S.ξ Y Z).trans (congrArg Neg.neg hsym.symm))
  ext u v; apply sub_eq_zero.mp; change D u v = 0
  conv_lhs => rw [S.eq_horizProj_sub_η_smul_ξ u, S.eq_horizProj_sub_η_smul_ξ v]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hD_ξ, smul_zero,
    hD_horiz _ _ (S.η_horizProj u) (S.η_horizProj v), hD_ξ_horiz _ (S.η_horizProj v), sub_zero]

/-- **Uniqueness of the Zamkovoy connection** with `[Invertible (2 : A)]` and nondegenerate
metric `g`. -/
theorem zamkovoyConnection_unique [Invertible (2 : A)]
    {S : ParacontactHermitian A L} {conn₁ conn₂ : Connection R A L L}
    (h₁ : S.IsZamkovoyConnection conn₁) (h₂ : S.IsZamkovoyConnection conn₂)
    (hnd : S.g.Nondegenerate) : conn₁ = conn₂ :=
  zamkovoyConnection_unique_of_two_mul_eq_zero h₁ h₂ hnd fun _ hx ↦ by
    have h := congrArg (⅟(2 : A) * ·) hx
    rwa [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h

/-- **Uniqueness of the Zamkovoy connection** in the presence of an adapted frame. -/
theorem zamkovoyConnection_unique_of_adaptedFrame
    [Invertible (2 : A)] {S : ParacontactHermitian A L} {n : ℕ} (F : AdaptedFrame S n)
    {conn₁ conn₂ : Connection R A L L} (h₁ : S.IsZamkovoyConnection conn₁)
    (h₂ : S.IsZamkovoyConnection conn₂) : conn₁ = conn₂ :=
  zamkovoyConnection_unique h₁ h₂ F.nondegenerate_g

end Zamkovoy

/-! ### Curvature Tensor, Ricci Tensor, Ricci `2`-Form, and Scalar Curvature -/

section Curvature

variable {R A L : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L]

/-- The `(0, 4)` curvature tensor `curv conn u v w z = g(R(u, v) w, z)`. -/
def curv (S : ParacontactHermitian A L) (conn : Connection R A L L) (u v w z : L) : A :=
  S.g (conn.curvatureEnd u v w) z

/-- The `(0, 4)` curvature tensor bundled as an `A`-quadrilinear form. -/
def curvQuad (S : ParacontactHermitian A L) (conn : Connection R A L L) :
    L →ₗ[A] L →ₗ[A] L →ₗ[A] L →ₗ[A] A where
  toFun u :=
    { toFun := fun v ↦
        LinearMap.mk₂ A (fun w z ↦ S.curv conn u v w z)
          (fun _ _ _ ↦ by simp only [curv, map_add, LinearMap.add_apply])
          (fun _ _ _ ↦ by simp only [curv, map_smul, LinearMap.smul_apply, smul_eq_mul])
          (fun _ _ _ ↦ map_add (S.g _) _ _)
          (fun c _ _ ↦ (S.g _).map_smul c _)
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
        change S.curv conn u (v₁ + v₂) w z = S.curv conn u v₁ w z + S.curv conn u v₂ w z
        simp only [curv, ← Connection.curvatureBilinear_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
        change S.curv conn u (c • v) w z = c * S.curv conn u v w z
        simp only [curv, ← Connection.curvatureBilinear_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
    change S.curv conn (u₁ + u₂) v w z = S.curv conn u₁ v w z + S.curv conn u₂ v w z
    simp only [curv, ← Connection.curvatureBilinear_apply, map_add, LinearMap.add_apply]
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
    change S.curv conn (c • u) v w z = c * S.curv conn u v w z
    simp only [curv, ← Connection.curvatureBilinear_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]

@[simp, grind =] theorem curvQuad_apply (S : ParacontactHermitian A L)
    (conn : Connection R A L L) (u v w z : L) :
    S.curvQuad conn u v w z = S.curv conn u v w z := rfl

omit [LieRinehartRing A L] in
theorem curv_skew_left (S : ParacontactHermitian A L) (conn : Connection R A L L) (u v w z : L) :
    S.curv conn v u w z = -S.curv conn u v w z := by
  simp only [curv, conn.curvatureEnd_skew u v, LinearMap.neg_apply, map_neg]

omit [LieRinehartRing A L] in
@[simp, grind =] theorem curv_self_left (S : ParacontactHermitian A L)
    (conn : Connection R A L L) (u w z : L) : S.curv conn u u w z = 0 := by simp [curv]

omit [LieRinehartRing A L] in
/-- For ANY `g`-metric-compatible connection `conn`, `curv conn u v w z = -curv conn u v z w`. -/
theorem curv_skew_right_of_metric_compat (S : ParacontactHermitian A L) {conn : Connection R A L L}
    (hg : ∀ u v w : L, ⁅u, S.g v w⁆ = S.g (conn u v) w + S.g v (conn u w)) (u v w z : L) :
    S.curv conn u v w z = -S.curv conn u v z w := by
  have hjac :
      ⁅u, ⁅v, S.g w z⁆⁆ - ⁅v, ⁅u, S.g w z⁆⁆ - ⁅⁅u, v⁆, S.g w z⁆ = 0 := by
    rw [leibniz_lie u v (S.g w z)]; ring
  have hstep : ∀ a b : L,
      ⁅a, ⁅b, S.g w z⁆⁆ = S.g (conn a (conn b w)) z + S.g (conn b w) (conn a z) +
        S.g (conn a w) (conn b z) + S.g w (conn a (conn b z)) := fun a b ↦ by
    rw [hg b w z, lie_add, hg a (conn b w) z, hg a w (conn b z)]; ring
  apply eq_neg_of_add_eq_zero_left
  simp only [curv, Connection.curvatureEnd_apply, map_sub, LinearMap.sub_apply]
  rw [S.g_symm (conn u (conn v z)) w, S.g_symm (conn v (conn u z)) w,
    S.g_symm (conn ⁅u, v⁆ z) w]
  rw [hstep u v, hstep v u, hg ⁅u, v⁆ w z] at hjac; linear_combination hjac

namespace IsZamkovoyConnection

variable {S : ParacontactHermitian A L} {conn : Connection R A L L}

@[grind =] theorem curvatureEnd_ξ (h : S.IsZamkovoyConnection conn) (u v : L) :
    conn.curvatureEnd u v S.ξ = 0 := by simp [Connection.curvatureEnd_apply, h.covDeriv_ξ]

@[grind =] theorem η_curvatureEnd (h : S.IsZamkovoyConnection conn) (u v w : L) :
    S.η (conn.curvatureEnd u v w) = 0 := by
  simp only [Connection.curvatureEnd_apply, map_sub, ← h.covDeriv_η]
  rw [leibniz_lie u v (S.η w)]; ring

theorem curvatureEnd_I (h : S.IsZamkovoyConnection conn) (u v w : L) :
    conn.curvatureEnd u v (S.I w) = S.I (conn.curvatureEnd u v w) := by
  simp only [Connection.curvatureEnd_apply, h.covDeriv_I, map_sub]

theorem curv_skew_right (h : S.IsZamkovoyConnection conn) (u v w z : L) :
    S.curv conn u v w z = -S.curv conn u v z w :=
  S.curv_skew_right_of_metric_compat h.covDeriv_g u v w z

@[simp, grind =] theorem curv_ξ_third (h : S.IsZamkovoyConnection conn) (u v z : L) :
    S.curv conn u v S.ξ z = 0 := by simp [curv, h.curvatureEnd_ξ]

@[simp, grind =] theorem curv_ξ_fourth (h : S.IsZamkovoyConnection conn) (u v w : L) :
    S.curv conn u v w S.ξ = 0 := by rw [curv, S.g_ξ, h.η_curvatureEnd]

/-- `I`-skew-invariance: `R(u, v, I w, I z) = -R(u, v, w, z)`. -/
theorem curv_I_I_right (h : S.IsZamkovoyConnection conn) (u v w z : L) :
    S.curv conn u v (S.I w) (S.I z) = -S.curv conn u v w z := by
  rw [curv, h.curvatureEnd_I, S.g_I_I, h.η_curvatureEnd, zero_mul, sub_zero, curv]

theorem curv_I_third (h : S.IsZamkovoyConnection conn) (u v w z : L) :
    S.curv conn u v (S.I w) z = -S.curv conn u v w (S.I z) := by
  rw [curv, h.curvatureEnd_I, ← S.ω_apply, S.ω_skew, S.ω_apply, S.g_symm (S.I z), curv]

end IsZamkovoyConnection

namespace AdaptedFrame

variable {S : ParacontactHermitian A L} {n : ℕ} (F : AdaptedFrame S n)

private def ricciIntegrand (S : ParacontactHermitian A L) (conn : Connection R A L L)
    (u v : L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun a b ↦ S.curv conn a u v b)
    (fun _ _ _ ↦ by
      simp only [curv, ← Connection.curvatureBilinear_apply, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by
      simp only [curv, ← Connection.curvatureBilinear_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul])
    (fun _ _ _ ↦ map_add (S.g _) _ _) (fun c _ _ ↦ (S.g _).map_smul c _)

private def curvLastPair (S : ParacontactHermitian A L) (conn : Connection R A L L)
    (u v : L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun a b ↦ S.curv conn u v a b)
    (fun _ _ _ ↦ by simp only [curv, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [curv, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ map_add (S.g _) _ _) (fun c _ _ ↦ (S.g _).map_smul c _)

/-- Paracontact Ricci tensor `r(u, v) = tr_H (a, b ↦ R(a, u, v, b))`
(`= ∑_i ε_i (R(e_i, u, v, e_i) - R(I e_i, u, v, I e_i))`). -/
def ricci (conn : Connection R A L L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun u v ↦ F.horizTrace (fun a b ↦ S.curv conn a u v b))
    (fun _ _ _ ↦ by
      simp only [horizTrace_def, curv, ← Connection.curvatureBilinear_apply, map_add,
        LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizTrace_def, curv, ← Connection.curvatureBilinear_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizTrace_def, curv, map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizTrace_def, curv, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[grind =] theorem ricci_apply (conn : Connection R A L L) (u v : L) :
    F.ricci conn u v = F.horizTrace (fun a b ↦ S.curv conn a u v b) := rfl

/-- Frame independence of `ricci`. -/
theorem ricci_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame S n₁) (F₂ : AdaptedFrame S n₂)
    (conn : Connection R A L L) (u v : L) : F₁.ricci conn u v = F₂.ricci conn u v :=
  horizTrace_eq F₁ F₂ (ricciIntegrand S conn u v)

@[simp, grind =] theorem ricci_ξ_right_of_isZamkovoyConnection {conn : Connection R A L L}
    (h : S.IsZamkovoyConnection conn) (u : L) : F.ricci conn u S.ξ = 0 := by
  rw [ricci_apply, horizTrace_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [h.curv_ξ_third]

/-- Doubled paracontact Ricci `2`-form `2 ρ(u, v) = horizSympTrace (a, b ↦ R(u, v, a, b))`. -/
def twoRicciForm (conn : Connection R A L L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun u v ↦ F.horizSympTrace (fun a b ↦ S.curv conn u v a b))
    (fun _ _ _ ↦ by
      simp only [horizSympTrace_def, curv, ← Connection.curvatureBilinear_apply, map_add,
        LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizSympTrace_def, curv, ← Connection.curvatureBilinear_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizSympTrace_def, curv, ← Connection.curvatureBilinear_apply, map_add,
        LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizSympTrace_def, curv, ← Connection.curvatureBilinear_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[grind =] theorem twoRicciForm_apply (conn : Connection R A L L) (u v : L) :
    F.twoRicciForm conn u v = F.horizSympTrace (fun a b ↦ S.curv conn u v a b) := rfl

theorem twoRicciForm_skew (conn : Connection R A L L) (u v : L) :
    F.twoRicciForm conn v u = -F.twoRicciForm conn u v := by
  rw [twoRicciForm_apply, twoRicciForm_apply, horizSympTrace_def, horizSympTrace_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [S.curv_skew_left conn u v (F.e i) (S.I (F.e i)),
    S.curv_skew_left conn u v (S.I (F.e i)) (F.e i)]
  ring

/-- Frame independence of `twoRicciForm`. -/
theorem twoRicciForm_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame S n₁) (F₂ : AdaptedFrame S n₂)
    (conn : Connection R A L L) (u v : L) :
    F₁.twoRicciForm conn u v = F₂.twoRicciForm conn u v :=
  horizSympTrace_eq F₁ F₂ (curvLastPair S conn u v)

/-- Paracontact Ricci `2`-form `ρ(u, v) = (1 / 2) * twoRicciForm conn u v`. -/
def ricciForm [Invertible (2 : A)] (conn : Connection R A L L) : LinearMap.BilinForm A L :=
  ⅟(2 : A) • F.twoRicciForm conn

@[grind =] theorem ricciForm_apply [Invertible (2 : A)] (conn : Connection R A L L) (u v : L) :
    F.ricciForm conn u v = ⅟(2 : A) * F.twoRicciForm conn u v := rfl

@[simp, grind =] theorem two_mul_ricciForm [Invertible (2 : A)] (conn : Connection R A L L)
    (u v : L) : 2 * F.ricciForm conn u v = F.twoRicciForm conn u v := by
  rw [ricciForm_apply, ← mul_assoc, mul_invOf_self, one_mul]

theorem ricciForm_skew [Invertible (2 : A)] (conn : Connection R A L L) (u v : L) :
    F.ricciForm conn v u = -F.ricciForm conn u v := by
  rw [ricciForm_apply, ricciForm_apply, F.twoRicciForm_skew, mul_neg]

/-- Frame independence of `ricciForm`. -/
theorem ricciForm_eq [Invertible (2 : A)] {n₁ n₂ : ℕ} (F₁ : AdaptedFrame S n₁)
    (F₂ : AdaptedFrame S n₂) (conn : Connection R A L L) (u v : L) :
    F₁.ricciForm conn u v = F₂.ricciForm conn u v := by
  rw [ricciForm_apply, ricciForm_apply, twoRicciForm_eq F₁ F₂]

/-- Paracontact scalar curvature `Scal = horizTrace (ricci conn)`. -/
def scal (conn : Connection R A L L) : A := F.horizTrace (fun u v ↦ F.ricci conn u v)

theorem scal_def (conn : Connection R A L L) :
    F.scal conn = F.horizTrace (fun u v ↦ F.ricci conn u v) := rfl

/-- Frame independence of `scal`. -/
theorem scal_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame S n₁) (F₂ : AdaptedFrame S n₂)
    (conn : Connection R A L L) : F₁.scal conn = F₂.scal conn := by
  have h1 : F₁.ricci conn = F₂.ricci conn :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ricci_eq F₁ F₂ conn u v
  rw [scal_def, h1, horizTrace_eq F₁ F₂ (F₂.ricci conn), scal_def]

end AdaptedFrame

end Curvature

end ParacontactHermitian

/-! ### `[Nontrivial]` Witnesses over `ℝ` -/

noncomputable section Witnesses

namespace UnimodularParacontactAlgebra

@[simp] private theorem coord_zero' {κ : ℝ} (i : Fin 3) :
    (0 : UnimodularParacontactAlgebra κ).coord i = 0 := rfl

@[simp] private theorem coord_add' {κ : ℝ} (a b : UnimodularParacontactAlgebra κ) (i : Fin 3) :
    (a + b).coord i = a.coord i + b.coord i := rfl

@[simp] private theorem coord_neg' {κ : ℝ} (a : UnimodularParacontactAlgebra κ) (i : Fin 3) :
    (-a).coord i = -a.coord i := rfl

@[simp] private theorem coord_sub' {κ : ℝ} (a b : UnimodularParacontactAlgebra κ) (i : Fin 3) :
    (a - b).coord i = a.coord i - b.coord i := rfl

@[simp] private theorem coord_smul' {κ : ℝ} (r : ℝ) (a : UnimodularParacontactAlgebra κ)
    (i : Fin 3) : (r • a).coord i = r * a.coord i := rfl

@[simp] private theorem coord_lie' {κ : ℝ} (a b : UnimodularParacontactAlgebra κ) :
    ⁅a, b⁆.coord = ![κ * (a.coord 2 * b.coord 0 - a.coord 0 * b.coord 2),
      -κ * (a.coord 2 * b.coord 1 - a.coord 1 * b.coord 2),
      -2 * (a.coord 0 * b.coord 1 - a.coord 1 * b.coord 0)] := rfl

@[simp] private theorem lie_real' {κ : ℝ} (a : UnimodularParacontactAlgebra κ) (r : ℝ) :
    ⁅a, r⁆ = 0 := rfl

/-- The flat zero `(ℝ, UnimodularParacontactAlgebra κ)`-connection on
`UnimodularParacontactAlgebra κ`. -/
def zeroConn (κ : ℝ) :
    Connection ℝ ℝ (UnimodularParacontactAlgebra κ) (UnimodularParacontactAlgebra κ) where
  toLinearMap := 0
  map_smul_left' a _ _ := (smul_zero a).symm
  leibniz' u r v := by
    change (0 : UnimodularParacontactAlgebra κ) =
      ⁅u, r⁆ • v + r • (0 : UnimodularParacontactAlgebra κ)
    simp

@[simp] theorem zeroConn_apply (κ : ℝ) (u v : UnimodularParacontactAlgebra κ) :
    zeroConn κ u v = 0 := rfl

/-- For every `κ : ℝ`, `zeroConn κ` is the canonical Zamkovoy connection on
`(UnimodularParacontactAlgebra κ).structureCanonical`. -/
theorem isZamkovoyConnection_zeroConn (κ : ℝ) :
    (structureCanonical κ).IsZamkovoyConnection (zeroConn κ) where
  covDeriv_ξ _ := rfl
  covDeriv_I _ _ := (map_zero _).symm
  covDeriv_η _ _ := by simp [structureCanonical]
  covDeriv_g _ _ _ := by simp [structureCanonical]
  torsion_horiz X Y hX hY := by
    have hX2 : X.coord 2 = 0 := by simpa [structureCanonical] using hX
    have hY2 : Y.coord 2 = 0 := by simpa [structureCanonical] using hY
    ext i; fin_cases i
    · simp [torsion_apply, ParacontactHermitian.ω_apply, structureCanonical, hX2, hY2]
    · simp [torsion_apply, ParacontactHermitian.ω_apply, structureCanonical, hX2, hY2]
    · simp [torsion_apply, ParacontactHermitian.ω_apply, structureCanonical]; ring
  torsion_ξ_horiz _ _ := by simp [torsion_apply, structureCanonical]
  torsion_ξ_symm X Y hX hY := by
    have hX2 : X.coord 2 = 0 := by simpa [structureCanonical] using hX
    have hY2 : Y.coord 2 = 0 := by simpa [structureCanonical] using hY
    simp [torsion_apply, structureCanonical, hX2, hY2]; ring
  torsion_ξ_I_I X Y _ hY := by
    have hY2 : Y.coord 2 = 0 := by simpa [structureCanonical] using hY
    simp [torsion_apply, structureCanonical, hY2]; ring

/-- At `κ = 0` (hyperbolic Heisenberg), the Zamkovoy torsion `τ` vanishes identically. -/
theorem τ_zeroConn_zero : (structureCanonical 0).τ (zeroConn 0) = 0 := by
  ext u v
  simp [ParacontactHermitian.τ_apply, ParacontactHermitian.horizProj_apply,
    torsion_apply, structureCanonical]

/-- For `κ ≠ 0`, the Zamkovoy torsion `τ` is nonzero (`τ e₀ e₀ = -κ ≠ 0`). -/
theorem τ_zeroConn_ne_zero {κ : ℝ} (hκ : κ ≠ 0) :
    (structureCanonical κ).τ (zeroConn κ) ⟨![1, 0, 0]⟩ ⟨![1, 0, 0]⟩ ≠ 0 := by
  simp [ParacontactHermitian.τ_apply, ParacontactHermitian.horizProj_apply,
    torsion_apply, structureCanonical, hκ]

/-- Non-Zamkovoy connection on `UnimodularParacontactAlgebra κ` obtained by shifting `zeroConn κ`
with `η ⊗ id`. -/
def nonZamkovoyConn (κ : ℝ) :
    Connection ℝ ℝ (UnimodularParacontactAlgebra κ) (UnimodularParacontactAlgebra κ) :=
  ((structureCanonical κ).η.smulRight
    (LinearMap.id : Module.End ℝ (UnimodularParacontactAlgebra κ))) +ᵥ zeroConn κ

/-- `nonZamkovoyConn κ` fails `IsZamkovoyConnection` because `∇_ξ ξ = -ξ ≠ 0`. -/
theorem not_isZamkovoyConnection_nonZamkovoyConn (κ : ℝ) :
    ¬ (structureCanonical κ).IsZamkovoyConnection (nonZamkovoyConn κ) := fun h ↦ by
  have h0 := h.covDeriv_ξ (structureCanonical κ).ξ
  have hval := congrFun (congrArg coord h0) 2
  simp [nonZamkovoyConn, structureCanonical] at hval

/-- Non-vacuity and non-tautology witness on `[Nontrivial]` `UnimodularParacontactAlgebra κ`. -/
theorem exists_isZamkovoyConnection_and_not (κ : ℝ) :
    (∃ conn : Connection ℝ ℝ (UnimodularParacontactAlgebra κ)
        (UnimodularParacontactAlgebra κ),
      (structureCanonical κ).IsZamkovoyConnection conn) ∧
    (∃ conn' : Connection ℝ ℝ (UnimodularParacontactAlgebra κ)
        (UnimodularParacontactAlgebra κ),
      ¬ (structureCanonical κ).IsZamkovoyConnection conn') :=
  ⟨⟨zeroConn κ, isZamkovoyConnection_zeroConn κ⟩,
   ⟨nonZamkovoyConn κ, not_isZamkovoyConnection_nonZamkovoyConn κ⟩⟩

end UnimodularParacontactAlgebra

/-- A `3`-dimensional Lie algebra on `Fin 3 → ℝ` with brackets `[U, V] = -2 • ξ`,
`[ξ, U] = α • V`, `[ξ, V] = α • U`, providing a curved para-Sasakian Zamkovoy connection
with `τ = 0`, `curv ≠ 0`, `ricci ≠ 0`, `ricciForm ≠ 0`, and `Scal = -4 α`. -/
@[ext] structure CurvedParaSasakianAlgebra (α : ℝ) where
  /-- Coordinate tuple `(x, y, t) : Fin 3 → ℝ`. -/
  coord : Fin 3 → ℝ

namespace CurvedParaSasakianAlgebra

variable {α : ℝ}

/-- Coordinate equivalence with `Fin 3 → ℝ`. -/
def toPi (α : ℝ) : CurvedParaSasakianAlgebra α ≃ (Fin 3 → ℝ) where
  toFun a := a.coord
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (CurvedParaSasakianAlgebra α) := (toPi α).addCommGroup

instance instModule : Module ℝ (CurvedParaSasakianAlgebra α) :=
  AddEquiv.module ℝ ⟨toPi α, fun _ _ ↦ rfl⟩

@[simp] private theorem coord_zero (i : Fin 3) :
    (0 : CurvedParaSasakianAlgebra α).coord i = 0 := rfl

@[simp] private theorem coord_add (a b : CurvedParaSasakianAlgebra α) (i : Fin 3) :
    (a + b).coord i = a.coord i + b.coord i := rfl

@[simp] private theorem coord_neg (a : CurvedParaSasakianAlgebra α) (i : Fin 3) :
    (-a).coord i = -a.coord i := rfl

@[simp] private theorem coord_sub (a b : CurvedParaSasakianAlgebra α) (i : Fin 3) :
    (a - b).coord i = a.coord i - b.coord i := rfl

@[simp] private theorem coord_smul (r : ℝ) (a : CurvedParaSasakianAlgebra α) (i : Fin 3) :
    (r • a).coord i = r * a.coord i := rfl

instance instLieRing : LieRing (CurvedParaSasakianAlgebra α) where
  bracket a b := ⟨![α * (a.coord 2 * b.coord 1 - a.coord 1 * b.coord 2),
    α * (a.coord 2 * b.coord 0 - a.coord 0 * b.coord 2),
    -2 * (a.coord 0 * b.coord 1 - a.coord 1 * b.coord 0)]⟩
  add_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_self _ := by ext i; fin_cases i <;> simp [mul_comm]
  leibniz_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] private theorem coord_lie (a b : CurvedParaSasakianAlgebra α) :
    ⁅a, b⁆.coord = ![α * (a.coord 2 * b.coord 1 - a.coord 1 * b.coord 2),
      α * (a.coord 2 * b.coord 0 - a.coord 0 * b.coord 2),
      -2 * (a.coord 0 * b.coord 1 - a.coord 1 * b.coord 0)] := rfl

instance instLieAlgebra : LieAlgebra ℝ (CurvedParaSasakianAlgebra α) where
  lie_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance instLieRingModule : LieRingModule (CurvedParaSasakianAlgebra α) ℝ where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

@[simp] private theorem lie_real (a : CurvedParaSasakianAlgebra α) (r : ℝ) :
    ⁅a, r⁆ = 0 := rfl

instance instLieModule : LieModule ℝ (CurvedParaSasakianAlgebra α) ℝ where
  smul_lie _ _ _ := (smul_zero _).symm
  lie_smul _ _ _ := (smul_zero _).symm

instance instLieRinehartRing : LieRinehartRing ℝ (CurvedParaSasakianAlgebra α) where
  lie_smul_eq_mul' a _ _ := (mul_zero a).symm
  leibniz_mul_right' _ _ _ := by simp
  leibniz_smul_right' _ _ _ := by ext i; fin_cases i <;> simp

instance instLieRinehartAlgebra : LieRinehartAlgebra ℝ ℝ (CurvedParaSasakianAlgebra α) where

instance instNontrivial : Nontrivial (CurvedParaSasakianAlgebra α) :=
  ⟨⟨⟨![0, 0, 1]⟩, 0, fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun (congrArg coord h) 2)⟩⟩

/-- Canonical para-Sasakian structure on `CurvedParaSasakianAlgebra α`. -/
def structureCanonical (α : ℝ) : ParacontactHermitian ℝ (CurvedParaSasakianAlgebra α) where
  η := { toFun := fun a ↦ -a.coord 2, map_add' := fun _ _ ↦ by simp; ring,
         map_smul' := fun _ _ ↦ by simp }
  ξ := ⟨![0, 0, 1]⟩
  I := { toFun := fun a ↦ ⟨![a.coord 1, a.coord 0, 0]⟩,
         map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp,
         map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  g := LinearMap.mk₂ ℝ
    (fun a b ↦ a.coord 0 * b.coord 0 - a.coord 1 * b.coord 1 - a.coord 2 * b.coord 2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  η_ξ := by simp
  I_ξ := by ext i; fin_cases i <;> simp
  I_apply_I _ := by ext i; fin_cases i <;> simp
  g_symm _ _ := by simp only [LinearMap.mk₂_apply]; ring
  g_ξ _ := by simp
  g_I_I _ _ := by simp
  dη_eq _ _ := by simp; ring

/-- Adapted orthonormal horizontal frame (`n = 1`) on `CurvedParaSasakianAlgebra α`. -/
def canonicalFrame (α : ℝ) : (structureCanonical α).AdaptedFrame 1 where
  e _ := ⟨![1, 0, 0]⟩
  sign _ := 1
  sign_sq _ := mul_one 1
  η_e _ := by simp [structureCanonical]
  g_e_e i j := by fin_cases i; fin_cases j; simp [structureCanonical]
  g_e_Ie i j := by fin_cases i; fin_cases j; simp [structureCanonical]
  horiz_decomp v := by
    rw [Fin.sum_univ_one]
    ext i; fin_cases i <;> simp [ParacontactHermitian.horizProj_apply, structureCanonical]

/-- Canonical Zamkovoy connection `∇_u v = (α * u₂) • I v` on
`CurvedParaSasakianAlgebra α`. -/
def canonicalConn (α : ℝ) :
    Connection ℝ ℝ (CurvedParaSasakianAlgebra α) (CurvedParaSasakianAlgebra α) where
  toFun u :=
    { toFun := fun v ↦ (α * u.coord 2) • (structureCanonical α).I v
      map_add' := fun _ _ ↦ by rw [map_add, smul_add]
      map_smul' := fun _ _ ↦ by dsimp; rw [map_smul, smul_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    ext i; fin_cases i <;> simp [structureCanonical] <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    ext i; fin_cases i <;> simp [structureCanonical] <;> ring
  map_smul_left' _ _ _ := by ext i; fin_cases i <;> simp [structureCanonical]
  leibniz' u r v := by
    rw [lie_real, zero_smul, zero_add]
    ext i; fin_cases i <;> simp [structureCanonical]

/-- `canonicalConn α` is the canonical Zamkovoy connection on `CurvedParaSasakianAlgebra α` with
vanishing Zamkovoy torsion `τ = 0`. -/
theorem isZamkovoyConnection_canonicalConn (α : ℝ) :
    (structureCanonical α).IsZamkovoyConnection (canonicalConn α) where
  covDeriv_ξ u := by ext i; fin_cases i <;> simp [canonicalConn, structureCanonical]
  covDeriv_I u v := by ext i; fin_cases i <;> simp [canonicalConn, structureCanonical]
  covDeriv_η u v := by simp [canonicalConn, structureCanonical]
  covDeriv_g u v w := by simp [canonicalConn, structureCanonical]; ring
  torsion_horiz X Y hX hY := by
    have hX2 : X.coord 2 = 0 := by simpa [structureCanonical] using hX
    have hY2 : Y.coord 2 = 0 := by simpa [structureCanonical] using hY
    ext i; fin_cases i
    · simp [torsion_apply, canonicalConn, ParacontactHermitian.ω_apply, structureCanonical,
        hX2, hY2]
    · simp [torsion_apply, canonicalConn, ParacontactHermitian.ω_apply, structureCanonical,
        hX2, hY2]
    · simp [torsion_apply, canonicalConn, ParacontactHermitian.ω_apply, structureCanonical]
      ring
  torsion_ξ_horiz X hX := by
    have hX2 : X.coord 2 = 0 := by simpa [structureCanonical] using hX
    simp [torsion_apply, canonicalConn, structureCanonical, hX2]
  torsion_ξ_symm X Y hX hY := by
    have hX2 : X.coord 2 = 0 := by simpa [structureCanonical] using hX
    have hY2 : Y.coord 2 = 0 := by simpa [structureCanonical] using hY
    simp [torsion_apply, canonicalConn, structureCanonical, hX2, hY2]; ring
  torsion_ξ_I_I X Y _ hY := by
    have hY2 : Y.coord 2 = 0 := by simpa [structureCanonical] using hY
    simp [torsion_apply, canonicalConn, structureCanonical, hY2]; ring

/-- The Zamkovoy torsion `τ` vanishes identically on `CurvedParaSasakianAlgebra α`. -/
theorem τ_canonicalConn_eq_zero (α : ℝ) :
    (structureCanonical α).τ (canonicalConn α) = 0 := by
  ext u v
  simp [ParacontactHermitian.τ_apply, ParacontactHermitian.horizProj_apply,
    torsion_apply, canonicalConn, structureCanonical]; ring

/-- Exact scalar curvature `Scal = -4 * α` on `CurvedParaSasakianAlgebra α`. -/
theorem scal_canonicalConn (α : ℝ) :
    (canonicalFrame α).scal (canonicalConn α) = -4 * α := by
  simp only [ParacontactHermitian.AdaptedFrame.scal_def,
    ParacontactHermitian.AdaptedFrame.horizTrace_def,
    ParacontactHermitian.AdaptedFrame.ricci_apply,
    ParacontactHermitian.curv, Connection.curvatureEnd_apply,
    canonicalFrame, canonicalConn, structureCanonical]
  norm_num; ring

/-- Exact Ricci `2`-form value `ρ(U, V) = -2 * α` on `CurvedParaSasakianAlgebra α`. -/
theorem ricciForm_canonicalConn (α : ℝ) :
    (canonicalFrame α).ricciForm (canonicalConn α) ⟨![1, 0, 0]⟩ ⟨![0, 1, 0]⟩ =
      -2 * α := by
  simp only [ParacontactHermitian.AdaptedFrame.ricciForm_apply,
    ParacontactHermitian.AdaptedFrame.twoRicciForm_apply,
    ParacontactHermitian.AdaptedFrame.horizSympTrace_def,
    ParacontactHermitian.curv, Connection.curvatureEnd_apply,
    canonicalFrame, canonicalConn, structureCanonical]
  norm_num; ring

end CurvedParaSasakianAlgebra

end Witnesses

end TauCeti
