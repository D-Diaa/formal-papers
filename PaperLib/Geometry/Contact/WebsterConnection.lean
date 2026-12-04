module

public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Tensor
public import PaperLib.Geometry.Contact.CompatibleMetric

import PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv

/-!
# Pseudohermitian Structures and the Tanaka–Webster Connection

Algebraic pseudohermitian (CR contact metric) structures of arbitrary horizontal signature over a
Lie–Rinehart algebra `(R, A, L)`, adapted orthonormal horizontal frames with basis-independent
trace and gradient operators, Lie–Rinehart torsion and covariant derivatives, the Tanaka–Webster
connection with trace-freeness and uniqueness, curvature and Ricci contractions, the Sasakian
Levi–Civita bridge (`Scal^g = Scal^{cr} - 2n`, where `Scal^{cr} = r(e_a, e_a)` traces over `2n`
real horizontal vectors), and `[Nontrivial]` witnesses on the `3`-dimensional Heisenberg Lie
algebra in both definite and indefinite signature.

## Main declarations

- `TauCeti.extDerivOneForm`, `TauCeti.Pseudohermitian`, `TauCeti.Pseudohermitian.negHoriz`:
  exterior derivative of `1`-forms, arbitrary-signature pseudohermitian structure `(θ, ζ, J, g)`,
  and horizontal signature negation `J ↦ -J`, `g ↦ -g + 2 θ ⊗ θ`.
- `TauCeti.Pseudohermitian.horizProj`, `Ω`, `extDerivTheta`, `toAlmostContactStructure`,
  `toAlmostContactStructure_associatedMetric`, `nijenhuis`, `IsIntegrable`, `IsNonDegenerate`:
  horizontal projection, fundamental `2`-form `Ω(u, v) = g(J u, v)`, exterior derivative
  `dθ = 2 Ω`, bridge to `AlmostContactStructure` (`associatedMetric Ω = g`), and CR integrability.
- `TauCeti.Pseudohermitian.AdaptedFrame`: arbitrary-signature orthonormal horizontal frames with
  `horizTrace`, `horizSympTrace`, `horizGrad`, `horizNormSq`, `nondegenerate_g`, `negHoriz`, and
  basis-independence theorems (`horizTrace_eq`, `horizSympTrace_eq`, `horizGrad_eq`,
  `horizNormSq_eq`, `two_mul_dim_eq`).
- `TauCeti.torsion`, `TauCeti.covDerivDual`, `TauCeti.covDerivBilin`, `TauCeti.extDerivFun`,
  `TauCeti.connHessian`, `TauCeti.hessian_sub_swap`: Lie–Rinehart torsion, induced covariant
  derivatives, and Hessian antisymmetry.
- `TauCeti.Pseudohermitian.IsWebsterConnection`, `torsionEnd`, `websterTorsion`,
  `two_mul_websterTorsion_eq_lieDeriv`, `hessian_sub_swap_horiz`, `horizSympTrace_hessian`,
  `horizTrace_websterTorsion`, `horizSympTrace_websterTorsion`, `websterConnection_unique`:
  Tanaka–Webster connection, Lie derivative identity, Webster Hessian symplectic trace, complete
  trace-freeness, and uniqueness.
- `TauCeti.Pseudohermitian.curv`, `AdaptedFrame.ricci`, `AdaptedFrame.fullRicci`,
  `AdaptedFrame.twoRicciForm`, `AdaptedFrame.ricciForm`, `AdaptedFrame.scal`,
  `AdaptedFrame.fullScal`: curvature symmetries and basis-independent Ricci/scalar contractions.
- `TauCeti.Pseudohermitian.leviCivitaShift`, `leviCivitaConn`, `hessian_leviCivitaConn_horiz`,
  `torsion_leviCivitaConn`, `covDeriv_g_leviCivitaConn`, `curvatureEnd_leviCivitaConn`,
  `fullRicci_leviCivitaConn_horiz`, `fullScal_leviCivitaConn`: Sasakian Levi–Civita bridge when
  Webster torsion vanishes.
- `TauCeti.Heisenberg3`, `heisenberg3Pseudohermitian`, `heisenberg3Frame`, `heisenberg3FlatConn`,
  `heisenberg3NonWebsterConn`, `exists_isWebsterConnection_and_not_isWebsterConnection`:
  `[Nontrivial]` definite and indefinite `3`-dimensional Heisenberg witnesses.
-/

@[expose] public section

open LieRinehartAlgebra
open scoped LieRinehartAlgebra BigOperators

namespace TauCeti

/-! ### Exterior Derivative of a Lie–Rinehart `1`-Form -/

section ExtDeriv
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

/-- Exterior derivative `dα(u, v) = ⁅u, α v⁆ - ⁅v, α u⁆ - α ⁅u, v⁆` of an `A`-linear `1`-form,
proved `A`-bilinear unconditionally from `LieRinehartRing`. -/
def extDerivOneForm (α : L →ₗ[A] A) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun u v ↦ ⁅u, α v⁆ - ⁅v, α u⁆ - α ⁅u, v⁆)
    (fun _ _ _ ↦ by simp only [map_add, add_lie, lie_add]; ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, smul_eq_mul, LieRinehartRing.lie_smul_eq_mul,
        LieRinehartRing.leibniz_mul_right, LieRinehartRing.smul_lie_left, map_sub]; ring)
    (fun _ _ _ ↦ by simp only [map_add, lie_add, add_lie]; ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
        LieRinehartRing.lie_smul_eq_mul, LieRinehartRing.leibniz_smul_right, map_add]; ring)

@[simp, grind =] theorem extDerivOneForm_apply (α : L →ₗ[A] A) (u v : L) :
    extDerivOneForm α u v = ⁅u, α v⁆ - ⁅v, α u⁆ - α ⁅u, v⁆ := rfl
theorem extDerivOneForm_skew (α : L →ₗ[A] A) (u v : L) :
    extDerivOneForm α u v = -extDerivOneForm α v u := by
  simp only [extDerivOneForm_apply]; rw [← lie_skew u v, map_neg]; ring
end ExtDeriv

/-! ### Pseudohermitian Structures over a Lie–Rinehart Algebra -/

/-- A pseudohermitian structure `(θ, ζ, J, g)` of arbitrary horizontal signature over a
Lie–Rinehart algebra `(R, A, L)`. -/
structure Pseudohermitian (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] where
  /-- The contact `1`-form `θ : L →ₗ[A] A`. -/
  θ : L →ₗ[A] A
  /-- The characteristic (Reeb) vector field `ζ : L`. -/
  ζ : L
  /-- The almost complex endomorphism `J : L →ₗ[A] L`. -/
  J : L →ₗ[A] L
  /-- The symmetric pseudo-Riemannian metric bilinear form `g` of arbitrary signature. -/
  g : LinearMap.BilinForm A L
  /-- Normalization `θ(ζ) = 1`. -/
  θ_ζ : θ ζ = 1
  /-- Annihilation `J(ζ) = 0` (stated explicitly so no integral-domain assumption on `A`). -/
  J_ζ : J ζ = 0
  /-- Almost contact identity `J(J(v)) = -v + θ(v) • ζ`. -/
  J_apply_J : ∀ v : L, J (J v) = -v + θ v • ζ
  /-- Symmetry `g(u, v) = g(v, u)` of the metric. -/
  g_symm : ∀ u v : L, g u v = g v u
  /-- Duality `g(v, ζ) = θ(v)` between the Reeb field and the contact `1`-form. -/
  g_ζ : ∀ v : L, g v ζ = θ v
  /-- Compatibility `g(J u, J v) = g(u, v) - θ(u) θ(v)` of the metric with `J`. -/
  g_J_J : ∀ u v : L, g (J u) (J v) = g u v - θ u * θ v
  /-- Contact-metric exterior derivative law `dθ(u, v) = 2 g(J u, v)`. -/
  dθ_eq : ∀ u v : L, ⁅u, θ v⁆ - ⁅v, θ u⁆ - θ ⁅u, v⁆ = 2 * g (J u) v

namespace Pseudohermitian

section Basic
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Two pseudohermitian structures with identical `θ`, `ζ`, `J`, and `g` are equal. -/
@[ext] theorem ext {P₁ P₂ : Pseudohermitian R A L} (hθ : ∀ v, P₁.θ v = P₂.θ v)
    (hζ : P₁.ζ = P₂.ζ) (hJ : ∀ v, P₁.J v = P₂.J v) (hg : ∀ u v, P₁.g u v = P₂.g u v) :
    P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]
  exact ⟨LinearMap.ext hθ, hζ, LinearMap.ext hJ, LinearMap.ext fun u ↦ LinearMap.ext (hg u)⟩

attribute [simp, grind =] Pseudohermitian.θ_ζ Pseudohermitian.J_ζ Pseudohermitian.J_apply_J
  Pseudohermitian.g_ζ

variable (P : Pseudohermitian R A L)

@[simp, grind =] theorem g_ζ_left (v : L) : P.g P.ζ v = P.θ v := by rw [P.g_symm, P.g_ζ]
@[grind =] theorem g_ζ_ζ : P.g P.ζ P.ζ = 1 := by rw [P.g_ζ, P.θ_ζ]
@[grind =] theorem J_apply_J_J (v : L) : P.J (P.J (P.J v)) = -P.J v := by
  rw [P.J_apply_J v, map_add, map_neg, map_smul, P.J_ζ, smul_zero, add_zero]
@[simp, grind =] theorem θ_J (v : L) : P.θ (P.J v) = 0 := by
  have h1 := P.J_apply_J_J v; rw [P.J_apply_J (P.J v)] at h1
  have h2 : P.θ (P.J v) • P.ζ = 0 := by
    have hadd := congrArg (fun x ↦ P.J v + x) h1; rwa [add_neg_cancel_left, add_neg_cancel] at hadd
  simpa [map_smul, P.θ_ζ] using congrArg P.θ h2
@[grind =] theorem g_J_ζ (v : L) : P.g (P.J v) P.ζ = 0 := by rw [P.g_ζ, P.θ_J]
@[grind =] theorem g_ζ_J (v : L) : P.g P.ζ (P.J v) = 0 := by rw [P.g_symm, P.g_J_ζ]
theorem ζ_ne_zero [Nontrivial A] : P.ζ ≠ 0 := fun h ↦ by
  have h1 := P.θ_ζ; rw [h, map_zero] at h1; exact zero_ne_one h1
theorem θ_ne_zero [Nontrivial A] : P.θ ≠ 0 := fun h ↦ by
  have h1 := P.θ_ζ; rw [h, LinearMap.zero_apply] at h1; exact zero_ne_one h1
theorem g_J_J_of_θ_eq_zero {u : L} (hu : P.θ u = 0) (v : L) :
    P.g (P.J u) (P.J v) = P.g u v := by rw [P.g_J_J, hu, zero_mul, sub_zero]
theorem g_J_skew (u v : L) : P.g (P.J u) v = -P.g u (P.J v) := by
  have h := P.g_J_J (P.J u) v
  rw [P.θ_J, zero_mul, sub_zero, P.J_apply_J, map_add, map_neg, map_smul,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, P.g_ζ_J, smul_zero,
    add_zero] at h
  exact h.symm

/-- Horizontal projection `horizProj v = v - θ v • ζ` onto `ker θ` along `ζ`. -/
def horizProj : L →ₗ[A] L := LinearMap.id - P.θ.smulRight P.ζ
theorem horizProj_def : P.horizProj = LinearMap.id - P.θ.smulRight P.ζ := rfl
@[grind =] theorem horizProj_apply (v : L) : P.horizProj v = v - P.θ v • P.ζ := rfl
theorem horizProj_eq_neg_J_J (v : L) : P.horizProj v = -P.J (P.J v) := by
  rw [horizProj_apply, P.J_apply_J]; abel
@[simp, grind =] theorem θ_horizProj (v : L) : P.θ (P.horizProj v) = 0 := by simp [horizProj_apply]
@[simp, grind =] theorem horizProj_ζ : P.horizProj P.ζ = 0 := by simp [horizProj_apply]
theorem horizProj_of_θ_eq_zero {v : L} (hv : P.θ v = 0) : P.horizProj v = v := by
  simp [horizProj_apply, hv]
@[simp, grind =] theorem horizProj_idem (v : L) : P.horizProj (P.horizProj v) = P.horizProj v :=
  P.horizProj_of_θ_eq_zero (P.θ_horizProj v)
@[simp, grind =] theorem J_horizProj (v : L) : P.J (P.horizProj v) = P.J v := by
  simp [horizProj_apply]
@[simp, grind =] theorem horizProj_J (v : L) : P.horizProj (P.J v) = P.J v :=
  P.horizProj_of_θ_eq_zero (P.θ_J v)
theorem eq_horizProj_add_smul_ζ (v : L) : v = P.horizProj v + P.θ v • P.ζ := by
  rw [horizProj_apply, sub_add_cancel]
theorem g_horizProj_left (u v : L) : P.g (P.horizProj u) v = P.g u v - P.θ u * P.θ v := by
  rw [horizProj_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    P.g_ζ_left, smul_eq_mul]
theorem g_horizProj_right (u v : L) : P.g u (P.horizProj v) = P.g u v - P.θ u * P.θ v := by
  rw [P.g_symm, P.g_horizProj_left, P.g_symm, mul_comm]

/-- The fundamental `2`-form `Ω(u, v) = g(J u, v)` of a pseudohermitian structure. -/
def Ω : LinearMap.BilinForm A L := P.g.comp P.J LinearMap.id
theorem Ω_def : P.Ω = P.g.comp P.J LinearMap.id := rfl
@[grind =] theorem Ω_apply (u v : L) : P.Ω u v = P.g (P.J u) v := rfl
theorem Ω_skew (u v : L) : P.Ω u v = -P.Ω v u := by
  rw [Ω_apply, Ω_apply, P.g_J_skew, P.g_symm]
theorem two_mul_Ω_self (u : L) : 2 * P.Ω u u = 0 := by linear_combination P.Ω_skew u u
@[simp, grind =] theorem Ω_self [Invertible (2 : A)] (u : L) : P.Ω u u = 0 := by
  have h := congrArg (⅟(2 : A) * ·) (P.two_mul_Ω_self u)
  rwa [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h
@[simp, grind =] theorem Ω_ζ_left (v : L) : P.Ω P.ζ v = 0 := by simp [Ω_apply]
@[simp, grind =] theorem Ω_ζ_right (u : L) : P.Ω u P.ζ = 0 := by simp [Ω_apply]
theorem Ω_J_J (u v : L) : P.Ω (P.J u) (P.J v) = P.Ω u v := by
  rw [Ω_apply, P.g_J_J, P.θ_J, zero_mul, sub_zero, Ω_apply]
theorem Ω_J_left (u v : L) : P.Ω (P.J u) v = -P.g u v + P.θ u * P.θ v := by
  rw [Ω_apply, P.J_apply_J, map_add, map_neg, map_smul, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, P.g_ζ_left, smul_eq_mul]
theorem Ω_J_right (u v : L) : P.Ω u (P.J v) = P.g u v - P.θ u * P.θ v := by rw [Ω_apply, P.g_J_J]
@[simp, grind =] theorem Ω_horizProj_left (u v : L) : P.Ω (P.horizProj u) v = P.Ω u v := by
  rw [Ω_apply, P.J_horizProj, Ω_apply]
@[simp, grind =] theorem Ω_horizProj_right (u v : L) : P.Ω u (P.horizProj v) = P.Ω u v := by
  rw [P.Ω_skew, P.Ω_horizProj_left, ← P.Ω_skew]

/-- Exterior derivative `dθ` of the contact `1`-form `θ`, as an `A`-bilinear form. -/
def extDerivTheta : LinearMap.BilinForm A L := extDerivOneForm P.θ
theorem extDerivTheta_def : P.extDerivTheta = extDerivOneForm P.θ := rfl
@[grind =] theorem extDerivTheta_apply (u v : L) :
    P.extDerivTheta u v = ⁅u, P.θ v⁆ - ⁅v, P.θ u⁆ - P.θ ⁅u, v⁆ := rfl
theorem extDerivTheta_eq (u v : L) : P.extDerivTheta u v = 2 * P.Ω u v := P.dθ_eq u v
theorem extDerivTheta_skew (u v : L) : P.extDerivTheta u v = -P.extDerivTheta v u :=
  extDerivOneForm_skew P.θ u v
@[simp, grind =] theorem extDerivTheta_ζ_left (v : L) : P.extDerivTheta P.ζ v = 0 := by
  rw [extDerivTheta_eq, Ω_ζ_left, mul_zero]
@[simp, grind =] theorem extDerivTheta_ζ_right (u : L) : P.extDerivTheta u P.ζ = 0 := by
  rw [extDerivTheta_eq, Ω_ζ_right, mul_zero]
/-- On horizontal `X`, `-dθ(J X, Y) = 2 * g(X, Y)`. -/
theorem neg_extDerivTheta_J_left {X : L} (hX : P.θ X = 0) (Y : L) :
    -P.extDerivTheta (P.J X) Y = 2 * P.g X Y := by
  rw [extDerivTheta_eq, Ω_J_left, hX, zero_mul, add_zero]; ring
theorem θ_lie_ζ (v : L) : P.θ ⁅P.ζ, v⁆ = ⁅P.ζ, P.θ v⁆ := by
  have h := P.extDerivTheta_ζ_left v
  rw [extDerivTheta_apply, P.θ_ζ, LieRinehartRing.lie_one_right, sub_zero, sub_eq_zero] at h
  exact h.symm
theorem θ_lie_ζ_of_θ_eq_zero {X : L} (hX : P.θ X = 0) : P.θ ⁅P.ζ, X⁆ = 0 := by
  rw [P.θ_lie_ζ, hX, lie_zero]
theorem θ_lie_of_θ_eq_zero {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    P.θ ⁅X, Y⁆ = -(2 * P.Ω X Y) := by
  have h := P.extDerivTheta_eq X Y
  rw [extDerivTheta_apply, hX, hY, lie_zero, lie_zero, sub_zero, zero_sub] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Negating the horizontal metric and `J` (`J ↦ -J`, `g'(u, v) = -g(u, v) + 2 θ(u) θ(v)`)
preserves all pseudohermitian axioms and flips every horizontal signature sign. -/
def negHoriz : Pseudohermitian R A L where
  θ := P.θ; ζ := P.ζ; J := -P.J; θ_ζ := P.θ_ζ; J_ζ := (by simp); J_apply_J v := (by simp)
  g := LinearMap.mk₂ A (fun u v ↦ -P.g u v + 2 * (P.θ u * P.θ v))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
  g_symm u v := by dsimp; rw [P.g_symm u v]; ring
  g_ζ v := by dsimp; rw [P.g_ζ, P.θ_ζ]; ring
  g_J_J u v := by dsimp; simp only [map_neg, LinearMap.neg_apply, neg_neg, P.θ_J, P.g_J_J]; ring
  dθ_eq u v := by
    dsimp
    simp only [map_neg, LinearMap.neg_apply, P.θ_J, neg_zero, zero_mul, mul_zero, add_zero, neg_neg]
    exact P.dθ_eq u v

@[simp, grind =] theorem negHoriz_θ : P.negHoriz.θ = P.θ := rfl
@[simp, grind =] theorem negHoriz_ζ : P.negHoriz.ζ = P.ζ := rfl
@[simp, grind =] theorem negHoriz_J : P.negHoriz.J = -P.J := rfl
@[simp, grind =] theorem negHoriz_g (u v : L) :
    P.negHoriz.g u v = -P.g u v + 2 * (P.θ u * P.θ v) := rfl

/-! ### Formal CR Integrability and Nondegeneracy -/

/-- The Nijenhuis torsion `[J X, J Y] - [X, Y] - J [J X, Y] - J [X, J Y]` on `L`. -/
def nijenhuis (X Y : L) : L :=
  ⁅P.J X, P.J Y⁆ - ⁅X, Y⁆ - P.J ⁅P.J X, Y⁆ - P.J ⁅X, P.J Y⁆
theorem nijenhuis_skew (X Y : L) : P.nijenhuis Y X = -P.nijenhuis X Y := by
  simp only [nijenhuis]
  rw [← lie_skew (P.J X) (P.J Y), ← lie_skew X Y, ← lie_skew (P.J X) Y, ← lie_skew X (P.J Y),
    map_neg, map_neg]; abel
@[simp, grind =] theorem nijenhuis_self (X : L) : P.nijenhuis X X = 0 := by
  simp only [nijenhuis, lie_self, sub_self, zero_sub]; rw [← lie_skew (P.J X) X, map_neg]; abel
theorem θ_lie_J_add_lie_J {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    P.θ (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) = 0 := by
  rw [map_add, P.θ_lie_of_θ_eq_zero (P.θ_J X) hY, P.θ_lie_of_θ_eq_zero hX (P.θ_J Y),
    P.Ω_J_left, P.Ω_J_right, hX, zero_mul, add_zero, sub_zero]; ring
theorem θ_nijenhuis {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) : P.θ (P.nijenhuis X Y) = 0 := by
  rw [nijenhuis, map_sub, map_sub, map_sub, P.θ_J, P.θ_J, sub_zero, sub_zero,
    P.θ_lie_of_θ_eq_zero (P.θ_J X) (P.θ_J Y), P.θ_lie_of_θ_eq_zero hX hY, P.Ω_J_J, sub_self]

/-- Formal CR integrability of a pseudohermitian structure on `ker θ`. -/
def IsIntegrable : Prop :=
  ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 →
    P.nijenhuis X Y = 0 ∧ P.θ (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) = 0
theorem isIntegrable_iff :
    P.IsIntegrable ↔ ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 →
      P.nijenhuis X Y = 0 ∧ P.θ (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) = 0 := Iff.rfl
/-- Formal CR integrability is equivalent to vanishing of the Nijenhuis torsion on `ker θ`. -/
theorem isIntegrable_iff_nijenhuis_eq_zero :
    P.IsIntegrable ↔ ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 → P.nijenhuis X Y = 0 :=
  ⟨fun h X Y hX hY ↦ (h X Y hX hY).1, fun h X Y hX hY ↦ ⟨h X Y hX hY, P.θ_lie_J_add_lie_J hX hY⟩⟩

/-- Nondegeneracy predicate for the metric `g` of a pseudohermitian structure. -/
def IsNonDegenerate : Prop := ∀ v : L, (∀ w : L, P.g v w = 0) → v = 0
theorem isNonDegenerate_iff :
    P.IsNonDegenerate ↔ ∀ v : L, (∀ w : L, P.g v w = 0) → v = 0 := Iff.rfl
end Basic

/-! ### Bridge to `TauCeti.AlmostContactStructure` -/

section AlmostContactBridge
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRingModule L ℝ]
  [LieRinehartRing ℝ L] [LieRinehartAlgebra ℝ ℝ L]

/-- Forgetful bridge sending `P : Pseudohermitian ℝ ℝ L` to its `TauCeti.AlmostContactStructure`. -/
def toAlmostContactStructure (P : Pseudohermitian ℝ ℝ L) : AlmostContactStructure L where
  φ := P.J; ξ := P.ζ; η := P.θ; η_ξ := P.θ_ζ; φ_apply_φ := P.J_apply_J
theorem toAlmostContactStructure_def (P : Pseudohermitian ℝ ℝ L) :
    P.toAlmostContactStructure = ⟨P.J, P.ζ, P.θ, P.θ_ζ, P.J_apply_J⟩ := rfl
@[simp, grind =] theorem toAlmostContactStructure_φ (P : Pseudohermitian ℝ ℝ L) :
    P.toAlmostContactStructure.φ = P.J := rfl
@[simp, grind =] theorem toAlmostContactStructure_ξ (P : Pseudohermitian ℝ ℝ L) :
    P.toAlmostContactStructure.ξ = P.ζ := rfl
@[simp, grind =] theorem toAlmostContactStructure_η (P : Pseudohermitian ℝ ℝ L) :
    P.toAlmostContactStructure.η = P.θ := rfl
/-- The associated metric of `P.toAlmostContactStructure` with respect to `P.Ω` recovers `P.g`. -/
theorem toAlmostContactStructure_associatedMetric (P : Pseudohermitian ℝ ℝ L) :
    P.toAlmostContactStructure.associatedMetric P.Ω = P.g := by
  ext u v
  rw [AlmostContactStructure.associatedMetric_apply, toAlmostContactStructure_φ,
    toAlmostContactStructure_η, P.Ω_J_right, sub_add_cancel]
end AlmostContactBridge

/-! ### Adapted Orthonormal Horizontal Frames of Arbitrary Signature -/

section Frame
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- An adapted `g`-orthonormal horizontal frame `{e_i, J e_i}_{i : Fin n}` of arbitrary signature
`sign : Fin n → A` (`sign i * sign i = 1`) on `ker θ`. Because `g(J e_i, J e_i) = +g(e_i, e_i)`,
both `e_i` and `J e_i` carry the same sign `sign i`. -/
structure AdaptedFrame (P : Pseudohermitian R A L) (n : ℕ) where
  /-- Horizontal unit-signature frame vectors `e_0, ..., e_{n-1} ∈ ker θ`. -/
  e : Fin n → L
  /-- Signature signs `ε_i ∈ A` satisfying `ε_i^2 = 1`. -/
  sign : Fin n → A
  /-- Each sign squares to `1`. -/
  sign_sq : ∀ i : Fin n, sign i * sign i = 1
  /-- Every frame vector is horizontal (`θ(e_i) = 0`). -/
  θ_e : ∀ i : Fin n, P.θ (e i) = 0
  /-- Orthonormality `g(e_i, e_j) = δ_{ij} ε_i`. -/
  g_e_e : ∀ i j : Fin n, P.g (e i) (e j) = if i = j then sign i else 0
  /-- Orthogonality `g(e_i, J e_j) = 0`. -/
  g_e_Je : ∀ i j : Fin n, P.g (e i) (P.J (e j)) = 0
  /-- Completeness of `{e_i, J e_i}` on the horizontal hyperplane `ker θ`. -/
  horiz_decomp : ∀ v : L, P.horizProj v =
    ∑ i : Fin n, sign i • (P.g v (e i) • e i + P.g v (P.J (e i)) • P.J (e i))

namespace AdaptedFrame
attribute [simp, grind =] AdaptedFrame.sign_sq AdaptedFrame.θ_e AdaptedFrame.g_e_Je
variable {P : Pseudohermitian R A L} {n : ℕ} (F : AdaptedFrame P n)

theorem g_Je_Je (i j : Fin n) :
    P.g (P.J (F.e i)) (P.J (F.e j)) = if i = j then F.sign i else 0 := by
  rw [P.g_J_J, F.θ_e, zero_mul, sub_zero, F.g_e_e]
@[simp, grind =] theorem g_Je_e (i j : Fin n) : P.g (P.J (F.e i)) (F.e j) = 0 := by
  rw [P.g_symm, F.g_e_Je]
@[simp, grind =] theorem Ω_e_e (i j : Fin n) : P.Ω (F.e i) (F.e j) = 0 := by
  rw [P.Ω_apply, F.g_Je_e]
@[simp, grind =] theorem Ω_Je_Je (i j : Fin n) : P.Ω (P.J (F.e i)) (P.J (F.e j)) = 0 := by
  rw [P.Ω_J_J, F.Ω_e_e]
theorem Ω_e_Je (i j : Fin n) : P.Ω (F.e i) (P.J (F.e j)) = if i = j then F.sign i else 0 := by
  rw [P.Ω_apply, F.g_Je_Je]
theorem Ω_Je_e (i j : Fin n) : P.Ω (P.J (F.e i)) (F.e j) = if i = j then -F.sign i else 0 := by
  rw [P.Ω_J_left, F.θ_e, zero_mul, add_zero, F.g_e_e]; split_ifs <;> simp
theorem full_decomp (v : L) :
    v = ∑ i : Fin n, F.sign i • (P.g v (F.e i) • F.e i + P.g v (P.J (F.e i)) • P.J (F.e i)) +
      P.θ v • P.ζ := by conv_lhs => rw [P.eq_horizProj_add_smul_ζ v, F.horiz_decomp v]
theorem g_horizProj_eq_sum (u v : L) :
    P.g (P.horizProj u) v = ∑ i : Fin n, F.sign i *
      (P.g u (F.e i) * P.g (F.e i) v + P.g u (P.J (F.e i)) * P.g (P.J (F.e i)) v) := by
  conv_lhs => rw [F.horiz_decomp u]
  simp only [map_sum, map_smul, map_add, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, smul_eq_mul]
theorem g_eq_sum (u v : L) :
    P.g u v = ∑ i : Fin n, F.sign i *
      (P.g u (F.e i) * P.g (F.e i) v + P.g u (P.J (F.e i)) * P.g (P.J (F.e i)) v) +
      P.θ u * P.θ v := by
  have h := F.g_horizProj_eq_sum u v; rw [P.g_horizProj_left] at h; exact eq_add_of_sub_eq h

/-- Existence of an adapted frame implies the metric `g` is nondegenerate. -/
theorem nondegenerate_g (F : AdaptedFrame P n) : P.IsNonDegenerate := fun v hv ↦ by
  rw [F.full_decomp v]; have hθ : P.θ v = 0 := by rw [← P.g_ζ v]; exact hv P.ζ
  simp [hv, hθ]

/-- Horizontal signature flip of an adapted frame (`sign' i = -sign i`) for `P.negHoriz`. -/
def negHoriz : AdaptedFrame P.negHoriz n where
  e := F.e
  sign i := -F.sign i
  sign_sq i := by simp
  θ_e := F.θ_e
  g_e_e i j := by simp only [negHoriz_g, F.θ_e, mul_zero, add_zero, F.g_e_e]; split_ifs <;> simp
  g_e_Je i j := by simp [F.θ_e]
  horiz_decomp v := by
    change P.horizProj v = _
    rw [F.horiz_decomp v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [negHoriz_g, negHoriz_J, LinearMap.neg_apply, F.θ_e, P.θ_J, mul_zero, add_zero,
      map_neg, neg_neg, smul_neg, neg_smul]
    module

/-- Horizontal trace `∑_i ε_i (B(e_i, e_i) + B(J e_i, J e_i))`. -/
def horizTrace (B : L → L → A) : A :=
  ∑ i : Fin n, F.sign i * (B (F.e i) (F.e i) + B (P.J (F.e i)) (P.J (F.e i)))
theorem horizTrace_def (B : L → L → A) :
    F.horizTrace B =
      ∑ i : Fin n, F.sign i * (B (F.e i) (F.e i) + B (P.J (F.e i)) (P.J (F.e i))) := rfl
/-- Horizontal symplectic trace `∑_i ε_i (B(e_i, J e_i) - B(J e_i, e_i))`. -/
def horizSympTrace (B : L → L → A) : A :=
  ∑ i : Fin n, F.sign i * (B (F.e i) (P.J (F.e i)) - B (P.J (F.e i)) (F.e i))
theorem horizSympTrace_def (B : L → L → A) :
    F.horizSympTrace B =
      ∑ i : Fin n, F.sign i * (B (F.e i) (P.J (F.e i)) - B (P.J (F.e i)) (F.e i)) := rfl

@[simp, grind =] theorem horizTrace_g : F.horizTrace (fun u v ↦ P.g u v) = 2 * (n : A) := by
  simp only [horizTrace, F.g_e_e, F.g_Je_Je, ↓reduceIte]
  have ht : ∀ i : Fin n, F.sign i * (F.sign i + F.sign i) = (2 : A) := fun i ↦ by
    calc F.sign i * (F.sign i + F.sign i) = 2 * (F.sign i * F.sign i) := by ring
      _ = 2 := by rw [F.sign_sq i, mul_one]
  simp [ht, mul_comm]

theorem horizTrace_J_J {B : L → L → A} (hneg : ∀ u v : L, B (-u) (-v) = B u v) :
    F.horizTrace (fun X Y ↦ B (P.J X) (P.J Y)) = F.horizTrace B := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  have hJJ : P.J (P.J (F.e i)) = -F.e i := by rw [P.J_apply_J, F.θ_e, zero_smul, add_zero]
  rw [hJJ, hneg, add_comm]

theorem horizTrace_J_J_bilin (B : LinearMap.BilinForm A L) :
    F.horizTrace (fun X Y ↦ B (P.J X) (P.J Y)) = F.horizTrace (fun X Y ↦ B X Y) :=
  F.horizTrace_J_J (B := fun u v ↦ B u v) fun u v ↦ by simp

theorem horizSympTrace_J_J_bilin (B : LinearMap.BilinForm A L) :
    F.horizSympTrace (fun X Y ↦ B (P.J X) (P.J Y)) = F.horizSympTrace (fun X Y ↦ B X Y) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  have hJJ : P.J (P.J (F.e i)) = -F.e i := by rw [P.J_apply_J, F.θ_e, zero_smul, add_zero]
  simp only [hJJ, map_neg, LinearMap.neg_apply]; ring

private def frameVec : Fin n ⊕ Fin n → L
  | Sum.inl i => F.e i | Sum.inr i => P.J (F.e i)
private def frameSign : Fin n ⊕ Fin n → A
  | Sum.inl i => F.sign i | Sum.inr i => F.sign i
private theorem frameSign_sq (α) : F.frameSign α * F.frameSign α = 1 := by
  cases α <;> exact F.sign_sq _
private theorem θ_frameVec (α) : P.θ (F.frameVec α) = 0 := by
  cases α with | inl i => exact F.θ_e i | inr i => exact P.θ_J (F.e i)
private theorem g_frameVec (α β) :
    P.g (F.frameVec α) (F.frameVec β) = if α = β then F.frameSign α else 0 := by
  cases α <;> cases β <;> simp [frameVec, frameSign, F.g_e_e, F.g_e_Je, F.g_Je_e, F.g_Je_Je]
private theorem horiz_decomp_frameVec (v : L) : P.horizProj v =
    ∑ α : Fin n ⊕ Fin n, (F.frameSign α * P.g v (F.frameVec α)) • F.frameVec α := by
  rw [F.horiz_decomp v, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [frameVec, frameSign, smul_add, smul_smul]
private theorem g_horizProj_frameVec (u v : L) : P.g (P.horizProj u) v =
    ∑ α : Fin n ⊕ Fin n, F.frameSign α * P.g u (F.frameVec α) * P.g (F.frameVec α) v := by
  conv_lhs => rw [F.horiz_decomp_frameVec u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem sum_contract_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (T : LinearMap.BilinForm A L) :
    ∑ α : Fin n₁ ⊕ Fin n₁, F₁.frameSign α * T (F₁.frameVec α) (F₁.frameVec α) =
      ∑ β : Fin n₂ ⊕ Fin n₂, F₂.frameSign β * T (F₂.frameVec β) (F₂.frameVec β) := by
  have expand : ∀ α, F₁.frameVec α = ∑ β : Fin n₂ ⊕ Fin n₂,
      (F₂.frameSign β * P.g (F₁.frameVec α) (F₂.frameVec β)) • F₂.frameVec β := fun α ↦
    (P.horizProj_of_θ_eq_zero (F₁.θ_frameVec α)).symm.trans (F₂.horiz_decomp_frameVec _)
  have step1 : ∀ α, T (F₁.frameVec α) (F₁.frameVec α) =
      ∑ β, (F₂.frameSign β * P.g (F₁.frameVec α) (F₂.frameVec β)) *
        ∑ γ, (F₂.frameSign γ * P.g (F₁.frameVec α) (F₂.frameVec γ)) *
          T (F₂.frameVec β) (F₂.frameVec γ) := fun α ↦ by
    calc T (F₁.frameVec α) (F₁.frameVec α)
        = T (∑ β, (F₂.frameSign β * P.g (F₁.frameVec α) (F₂.frameVec β)) • F₂.frameVec β)
            (F₁.frameVec α) := congrArg (fun x ↦ T x _) (expand α)
      _ = ∑ β, (F₂.frameSign β * P.g (F₁.frameVec α) (F₂.frameVec β)) *
            T (F₂.frameVec β) (F₁.frameVec α) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun β _ ↦ by
          congr 1; conv_lhs => rw [expand α]
          simp only [map_sum, map_smul, smul_eq_mul]
  calc ∑ α, F₁.frameSign α * T (F₁.frameVec α) (F₁.frameVec α)
      = ∑ α, F₁.frameSign α * ∑ β, (F₂.frameSign β * P.g (F₁.frameVec α) (F₂.frameVec β)) *
          ∑ γ, (F₂.frameSign γ * P.g (F₁.frameVec α) (F₂.frameVec γ)) *
            T (F₂.frameVec β) (F₂.frameVec γ) :=
        Finset.sum_congr rfl fun α _ ↦ by rw [step1 α]
    _ = ∑ β, ∑ γ, (F₂.frameSign β * F₂.frameSign γ *
          (∑ α, F₁.frameSign α * P.g (F₂.frameVec β) (F₁.frameVec α) *
            P.g (F₁.frameVec α) (F₂.frameVec γ))) * T (F₂.frameVec β) (F₂.frameVec γ) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_; simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ by
          rw [P.g_symm (F₁.frameVec α) (F₂.frameVec β)]; ring
    _ = ∑ β, ∑ γ, (F₂.frameSign β * F₂.frameSign γ * P.g (F₂.frameVec β) (F₂.frameVec γ)) *
          T (F₂.frameVec β) (F₂.frameVec γ) :=
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by
          rw [← F₁.g_horizProj_frameVec (F₂.frameVec β) (F₂.frameVec γ),
            P.horizProj_of_θ_eq_zero (F₂.θ_frameVec β)]
    _ = ∑ β, F₂.frameSign β * T (F₂.frameVec β) (F₂.frameVec β) :=
        Finset.sum_congr rfl fun β _ ↦ by
          simp only [F₂.g_frameVec β, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          rw [F₂.frameSign_sq β, one_mul]

/-- **Basis independence of `horizTrace`** for any `A`-bilinear form `B`. -/
theorem horizTrace_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (B : LinearMap.BilinForm A L) :
    F₁.horizTrace (fun u v ↦ B u v) = F₂.horizTrace (fun u v ↦ B u v) := by
  have h : ∀ {m} (G : AdaptedFrame P m), G.horizTrace (fun u v ↦ B u v) =
      ∑ α, G.frameSign α * B (G.frameVec α) (G.frameVec α) := fun G ↦ by
    rw [horizTrace, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [frameVec, frameSign]; ring
  rw [h F₁, h F₂]; exact sum_contract_eq F₁ F₂ B

/-- **Basis independence of `horizSympTrace`** for any `A`-bilinear form `B`. -/
theorem horizSympTrace_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (B : LinearMap.BilinForm A L) :
    F₁.horizSympTrace (fun u v ↦ B u v) = F₂.horizSympTrace (fun u v ↦ B u v) := by
  have h : ∀ {m} (G : AdaptedFrame P m), G.horizSympTrace (fun u v ↦ B u v) =
      ∑ α, G.frameSign α * B (G.frameVec α) (P.J (G.frameVec α)) := fun G ↦ by
    rw [horizSympTrace, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hJJ : P.J (P.J (G.e i)) = -G.e i := by rw [P.J_apply_J, G.θ_e, zero_smul, add_zero]
    simp only [frameVec, frameSign, hJJ, map_neg]; ring
  rw [h F₁, h F₂]; exact sum_contract_eq F₁ F₂ (B.compRight P.J)

/-- Any two adapted frames of lengths `n₁, n₂` satisfy `2 * (n₁ : A) = 2 * (n₂ : A)`. -/
theorem two_mul_dim_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂) :
    2 * (n₁ : A) = 2 * (n₂ : A) := by
  rw [← F₁.horizTrace_g, ← F₂.horizTrace_g]; exact horizTrace_eq F₁ F₂ P.g

/-- Horizontal gradient vector `∑_i ε_i (α(e_i) e_i + α(J e_i) J e_i)` dual to `α : L →ₗ[A] A`. -/
def horizGrad (α : L →ₗ[A] A) : L :=
  ∑ i : Fin n, F.sign i • (α (F.e i) • F.e i + α (P.J (F.e i)) • P.J (F.e i))
@[simp, grind =] theorem θ_horizGrad (α : L →ₗ[A] A) : P.θ (F.horizGrad α) = 0 := by
  simp [horizGrad, F.θ_e]
/-- Defining duality identity `g(horizGrad α, v) = α(horizProj v)`. -/
theorem g_horizGrad (α : L →ₗ[A] A) (v : L) : P.g (F.horizGrad α) v = α (P.horizProj v) := by
  conv_rhs => rw [F.horiz_decomp v]
  simp only [horizGrad, map_sum, map_smul, map_add, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [P.g_symm v (F.e i), P.g_symm v (P.J (F.e i))]; ring
/-- **Basis independence of `horizGrad`**. -/
theorem horizGrad_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (α : L →ₗ[A] A) : F₁.horizGrad α = F₂.horizGrad α := by
  apply sub_eq_zero.mp; refine F₁.nondegenerate_g _ fun w ↦ ?_
  rw [map_sub, LinearMap.sub_apply, F₁.g_horizGrad, F₂.g_horizGrad, sub_self]

/-- Horizontal squared norm `∑_i ε_i (α(e_i)^2 + α(J e_i)^2)` of `α : L →ₗ[A] A`. -/
def horizNormSq (α : L →ₗ[A] A) : A :=
  ∑ i : Fin n, F.sign i * (α (F.e i) * α (F.e i) + α (P.J (F.e i)) * α (P.J (F.e i)))
theorem horizNormSq_eq_apply_horizGrad (α : L →ₗ[A] A) : F.horizNormSq α = α (F.horizGrad α) := by
  simp only [horizNormSq, horizGrad, map_sum, map_smul, map_add, smul_eq_mul]
theorem horizNormSq_eq_g_horizGrad (α : L →ₗ[A] A) :
    F.horizNormSq α = P.g (F.horizGrad α) (F.horizGrad α) := by
  rw [F.g_horizGrad, P.horizProj_of_θ_eq_zero (F.θ_horizGrad α),
    ← F.horizNormSq_eq_apply_horizGrad]
/-- **Basis independence of `horizNormSq`**. -/
theorem horizNormSq_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (α : L →ₗ[A] A) : F₁.horizNormSq α = F₂.horizNormSq α := by
  rw [F₁.horizNormSq_eq_apply_horizGrad, F₂.horizNormSq_eq_apply_horizGrad, horizGrad_eq F₁ F₂ α]

end AdaptedFrame
end Frame
end Pseudohermitian

/-! ### Lie–Rinehart Torsion, Covariant Derivatives, and Hessian -/

section ConnectionOps
variable {R A L : Type*} [CommRing R] [CommRing A] [LieRing L] [Module R L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L]

/-- The torsion tensor `T(u, v) = conn u v - conn v u - ⁅u, v⁆` of an `(A, L)`-connection on `L`,
proved `A`-bilinear unconditionally. -/
def torsion (conn : Connection R A L L) : L →ₗ[A] L →ₗ[A] L :=
  LinearMap.mk₂ A (fun u v ↦ conn u v - conn v u - ⁅u, v⁆)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_lie]; abel)
    (fun _ _ _ ↦ by
      simp only [Connection.map_smul_left, Connection.leibniz, LieRinehartRing.smul_lie_left,
        smul_sub]; abel)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, lie_add]; abel)
    (fun _ _ _ ↦ by
      simp only [Connection.leibniz, Connection.map_smul_left, LieRinehartRing.leibniz_smul_right,
        smul_sub]; abel)

@[grind =] theorem torsion_apply (conn : Connection R A L L) (u v : L) :
    torsion conn u v = conn u v - conn v u - ⁅u, v⁆ := rfl
theorem torsion_smul_left (conn : Connection R A L L) (a : A) (u v : L) :
    torsion conn (a • u) v = a • torsion conn u v := by simp only [map_smul, LinearMap.smul_apply]
theorem torsion_smul_right (conn : Connection R A L L) (a : A) (u v : L) :
    torsion conn u (a • v) = a • torsion conn u v := (torsion conn u).map_smul a v
theorem torsion_skew (conn : Connection R A L L) (u v : L) :
    torsion conn v u = -torsion conn u v := by
  simp only [torsion_apply]; rw [← lie_skew u v]; abel
@[simp, grind =] theorem torsion_self (conn : Connection R A L L) (u : L) :
    torsion conn u u = 0 := by simp [torsion_apply]
theorem torsion_vadd [Algebra R A] [IsScalarTower R A L] (Φ : L →ₗ[A] Module.End A L)
    (conn : Connection R A L L) (u v : L) :
    torsion (Φ +ᵥ conn) u v = torsion conn u v + Φ u v - Φ v u := by
  simp only [torsion_apply, Connection.vadd_apply]; abel

/-- Induced covariant derivative `(∇_u B)(v, w) = ⁅u, B v w⁆ - B (conn u v) w - B v (conn u w)` on
an `A`-bilinear form `B : LinearMap.BilinForm A L`. -/
def covDerivBilin (conn : Connection R A L L) (u : L) (B : LinearMap.BilinForm A L) :
    LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun v w ↦ ⁅u, B v w⁆ - B (conn u v) w - B v (conn u w))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, lie_add]; ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
        Connection.leibniz, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_add, lie_add]; ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
        Connection.leibniz, map_add]; ring)

@[simp, grind =] theorem covDerivBilin_apply (conn : Connection R A L L) (u : L)
    (B : LinearMap.BilinForm A L) (v w : L) :
    covDerivBilin conn u B v w = ⁅u, B v w⁆ - B (conn u v) w - B v (conn u w) := rfl
theorem covDerivBilin_smul_left (conn : Connection R A L L) (a : A) (u : L)
    (B : LinearMap.BilinForm A L) :
    covDerivBilin conn (a • u) B = a • covDerivBilin conn u B := by
  ext v w
  simp only [covDerivBilin_apply, LinearMap.smul_apply, smul_eq_mul,
    LieRinehartRing.lie_smul_eq_mul, Connection.map_smul_left, map_smul]; ring

/-- Exterior differential `df : L →ₗ[A] A` of a scalar `f : A`, mapping `v ↦ ⁅v, f⁆`. -/
def extDerivFun (f : A) : L →ₗ[A] A where
  toFun v := ⁅v, f⁆; map_add' u v := add_lie u v f
  map_smul' a v := LieRinehartRing.lie_smul_eq_mul a f v
@[simp, grind =] theorem extDerivFun_apply (f : A) (v : L) :
    extDerivFun (L := L) f v = ⁅v, f⁆ := rfl

/-- Connection Hessian `connHessian conn f u v = ⁅u, ⁅v, f⁆⁆ - ⁅conn u v, f⁆`. -/
def connHessian (conn : Connection R A L L) (f : A) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun u v ↦ ⁅u, ⁅v, f⁆⁆ - ⁅conn u v, f⁆)
    (fun _ _ _ ↦ by simp only [add_lie, Connection.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [LieRinehartRing.lie_smul_eq_mul, Connection.map_smul_left]; ring)
    (fun _ _ _ ↦ by simp only [add_lie, lie_add, map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [LieRinehartRing.lie_smul_eq_mul, LieRinehartRing.leibniz_mul_right,
        Connection.leibniz, add_lie, smul_eq_mul]; ring)

@[simp, grind =] theorem connHessian_apply (conn : Connection R A L L) (f : A) (u v : L) :
    connHessian conn f u v = ⁅u, ⁅v, f⁆⁆ - ⁅conn u v, f⁆ := rfl

/-- Hessian antisymmetry: `connHessian conn f u v - connHessian conn f v u = -⁅T u v, f⁆`. -/
theorem hessian_sub_swap (conn : Connection R A L L) (f : A) (u v : L) :
    connHessian conn f u v - connHessian conn f v u = -⁅torsion conn u v, f⁆ := by
  simp only [connHessian_apply, torsion_apply, sub_lie, leibniz_lie u v f]; ring
end ConnectionOps

section CovDerivDual
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Induced covariant derivative `covDerivDual conn u α = conn.dual u α` on `1`-forms. -/
def covDerivDual (conn : Connection R A L L) (u : L) (α : L →ₗ[A] A) : L →ₗ[A] A := conn.dual u α
theorem covDerivDual_def (conn : Connection R A L L) (u : L) (α : L →ₗ[A] A) :
    covDerivDual conn u α = conn.dual u α := rfl
@[simp, grind =] theorem covDerivDual_apply (conn : Connection R A L L) (u : L)
    (α : L →ₗ[A] A) (v : L) : covDerivDual conn u α v = ⁅u, α v⁆ - α (conn u v) := rfl
theorem covDerivDual_smul_left (conn : Connection R A L L) (a : A) (u : L) (α : L →ₗ[A] A) :
    covDerivDual conn (a • u) α = a • covDerivDual conn u α := conn.dual.map_smul_left a u α
theorem hessian_eq_covDerivDual (conn : Connection R A L L) (f : A) (u v : L) :
    connHessian conn f u v = covDerivDual conn u (extDerivFun (L := L) f) v := rfl
end CovDerivDual

/-! ### Tanaka–Webster Connection, Trace-Freeness, and Uniqueness -/

namespace Pseudohermitian

section Webster
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Predicate characterizing a Tanaka–Webster connection `conn` on a pseudohermitian structure `P`:
it preserves `(ζ, J, θ, g)`, has horizontal torsion `T(X, Y) = 2 Ω(X, Y) • ζ`, and has horizontal,
`g`-symmetric, `J`-anti-invariant Reeb torsion `τ(X) = T(ζ, X)`. -/
structure IsWebsterConnection (P : Pseudohermitian R A L) (conn : Connection R A L L) : Prop where
  /-- The Reeb vector field `ζ` is parallel: `∇_u ζ = 0`. -/
  covDeriv_ζ : ∀ u : L, conn u P.ζ = 0
  /-- The almost complex endomorphism `J` is parallel: `∇_u (J v) = J (∇_u v)`. -/
  covDeriv_J : ∀ u v : L, conn u (P.J v) = P.J (conn u v)
  /-- The contact `1`-form `θ` is parallel: `⁅u, θ v⁆ = θ (∇_u v)`. -/
  covDeriv_θ : ∀ u v : L, ⁅u, P.θ v⁆ = P.θ (conn u v)
  /-- Metric compatibility: `⁅u, g(v, w)⁆ = g(∇_u v, w) + g(v, ∇_u w)`. -/
  covDeriv_g : ∀ u v w : L, ⁅u, P.g v w⁆ = P.g (conn u v) w + P.g v (conn u w)
  /-- Horizontal torsion law: `T(X, Y) = 2 Ω(X, Y) • ζ` for `X, Y ∈ ker θ`. -/
  torsion_horiz : ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 → torsion conn X Y = (2 * P.Ω X Y) • P.ζ
  /-- Reeb torsion is horizontal: `θ(T(ζ, X)) = 0` for `X ∈ ker θ`. -/
  torsion_ζ_horiz : ∀ X : L, P.θ X = 0 → P.θ (torsion conn P.ζ X) = 0
  /-- Symmetry of the Webster torsion tensor `A(X, Y) = g(T(ζ, X), Y)` on `ker θ`. -/
  torsion_ζ_symm : ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 →
    P.g (torsion conn P.ζ X) Y = P.g (torsion conn P.ζ Y) X
  /-- `J`-anti-invariance `A(J X, J Y) = -A(X, Y)` of the Webster torsion tensor on `ker θ`. -/
  torsion_ζ_antiJ : ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 →
    P.g (torsion conn P.ζ (P.J X)) (P.J Y) = -P.g (torsion conn P.ζ X) Y

/-- The Webster torsion endomorphism `τ(X) = T(ζ, X)`. -/
def torsionEnd (P : Pseudohermitian R A L) (conn : Connection R A L L) : L →ₗ[A] L :=
  torsion conn P.ζ
@[simp, grind =] theorem torsionEnd_apply (P : Pseudohermitian R A L)
    (conn : Connection R A L L) (X : L) : P.torsionEnd conn X = torsion conn P.ζ X := rfl
theorem torsion_ζ_eq_zero_at_ζ (P : Pseudohermitian R A L) (conn : Connection R A L L) :
    torsion conn P.ζ P.ζ = 0 := torsion_self conn P.ζ

/-- The Webster torsion bilinear form `A(X, Y) = g(T(ζ, X), Y)`. -/
def websterTorsion (P : Pseudohermitian R A L) (conn : Connection R A L L) :
    LinearMap.BilinForm A L := P.g.comp (P.torsionEnd conn) LinearMap.id
theorem websterTorsion_def (P : Pseudohermitian R A L) (conn : Connection R A L L) :
    P.websterTorsion conn = P.g.comp (P.torsionEnd conn) LinearMap.id := rfl
@[simp, grind =] theorem websterTorsion_apply (P : Pseudohermitian R A L)
    (conn : Connection R A L L) (X Y : L) :
    P.websterTorsion conn X Y = P.g (torsion conn P.ζ X) Y := rfl
theorem websterTorsion_ζ_left (P : Pseudohermitian R A L) (conn : Connection R A L L) (Y : L) :
    P.websterTorsion conn P.ζ Y = 0 := by simp [websterTorsion_apply]

namespace IsWebsterConnection
variable {P : Pseudohermitian R A L} {conn : Connection R A L L}

theorem covDerivDual_θ (h : P.IsWebsterConnection conn) (u : L) :
    covDerivDual conn u P.θ = 0 := by ext v; simp [h.covDeriv_θ u v]
theorem covDerivBilin_g (h : P.IsWebsterConnection conn) (u : L) :
    covDerivBilin conn u P.g = 0 := by ext v w; simp [h.covDeriv_g u v w]
theorem covDeriv_Ω (h : P.IsWebsterConnection conn) (u v w : L) :
    ⁅u, P.Ω v w⁆ = P.Ω (conn u v) w + P.Ω v (conn u w) := by
  simp only [Ω_apply, h.covDeriv_g u (P.J v) w, h.covDeriv_J u v]
theorem covDerivBilin_Ω (h : P.IsWebsterConnection conn) (u : L) :
    covDerivBilin conn u P.Ω = 0 := by
  ext v w; rw [covDerivBilin_apply, h.covDeriv_Ω u v w]; simp
theorem covDeriv_horizProj (h : P.IsWebsterConnection conn) (u v : L) :
    conn u (P.horizProj v) = P.horizProj (conn u v) := by
  rw [horizProj_apply, map_sub, Connection.leibniz, h.covDeriv_ζ, smul_zero, add_zero,
    h.covDeriv_θ, horizProj_apply]
theorem θ_torsion (h : P.IsWebsterConnection conn) (u v : L) :
    P.θ (torsion conn u v) = 2 * P.Ω u v := by
  rw [torsion_apply, map_sub, map_sub, ← h.covDeriv_θ u v, ← h.covDeriv_θ v u]; exact P.dθ_eq u v
@[simp, grind =] theorem θ_torsion_ζ (h : P.IsWebsterConnection conn) (v : L) :
    P.θ (torsion conn P.ζ v) = 0 := by rw [h.θ_torsion, P.Ω_ζ_left, mul_zero]
theorem websterTorsion_ζ_right (h : P.IsWebsterConnection conn) (X : L) :
    P.websterTorsion conn X P.ζ = 0 := by rw [websterTorsion_apply, P.g_ζ, h.θ_torsion_ζ]
theorem websterTorsion_J_swap (h : P.IsWebsterConnection conn) {X Y : L}
    (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    P.websterTorsion conn (P.J X) Y = P.websterTorsion conn X (P.J Y) := by
  have h1 := h.torsion_ζ_antiJ (P.J X) Y (P.θ_J X) hY
  have hJJ : P.J (P.J X) = -X := by rw [P.J_apply_J, hX, zero_smul, add_zero]
  rw [hJJ, map_neg, map_neg, LinearMap.neg_apply] at h1; exact neg_inj.mp h1.symm

/-- Lie derivative identity on horizontal vectors `X, Y`:
`2 * g(T(ζ, X), Y) = ⁅ζ, g(X, Y)⁆ - g(⁅ζ, X⁆, Y) - g(X, ⁅ζ, Y⁆)`. -/
theorem two_mul_websterTorsion_eq_lieDeriv (h : P.IsWebsterConnection conn) {X Y : L}
    (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    2 * P.g (torsion conn P.ζ X) Y = ⁅P.ζ, P.g X Y⁆ - P.g ⁅P.ζ, X⁆ Y - P.g X ⁅P.ζ, Y⁆ := by
  have hT : ∀ Z : L, torsion conn P.ζ Z = conn P.ζ Z - ⁅P.ζ, Z⁆ := fun Z ↦ by
    rw [torsion_apply, h.covDeriv_ζ Z, sub_zero]
  calc 2 * P.g (torsion conn P.ζ X) Y
      = P.g (torsion conn P.ζ X) Y + P.g (torsion conn P.ζ Y) X := by
        rw [h.torsion_ζ_symm X Y hX hY, two_mul]
    _ = P.g (conn P.ζ X - ⁅P.ζ, X⁆) Y + P.g X (conn P.ζ Y - ⁅P.ζ, Y⁆) := by
        rw [hT X, hT Y, P.g_symm (conn P.ζ Y - ⁅P.ζ, Y⁆) X]
    _ = (P.g (conn P.ζ X) Y + P.g X (conn P.ζ Y)) - P.g ⁅P.ζ, X⁆ Y - P.g X ⁅P.ζ, Y⁆ := by
        simp only [map_sub, LinearMap.sub_apply]; ring
    _ = ⁅P.ζ, P.g X Y⁆ - P.g ⁅P.ζ, X⁆ Y - P.g X ⁅P.ζ, Y⁆ := by rw [h.covDeriv_g P.ζ X Y]

/-- Horizontal Webster Hessian antisymmetry:
`connHessian conn f X Y - connHessian conn f Y X = -(2 * Ω(X, Y)) * ⁅ζ, f⁆`. -/
theorem hessian_sub_swap_horiz (h : P.IsWebsterConnection conn) (f : A) {X Y : L}
    (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    connHessian conn f X Y - connHessian conn f Y X = -(2 * P.Ω X Y) * ⁅P.ζ, f⁆ := by
  rw [hessian_sub_swap, h.torsion_horiz X Y hX hY, LieRinehartRing.lie_smul_eq_mul, neg_mul]

/-- Webster Hessian symplectic trace: `horizSympTrace (connHessian conn f) = -(2 * n) * ⁅ζ, f⁆`. -/
theorem horizSympTrace_hessian (h : P.IsWebsterConnection conn) {n : ℕ} (F : AdaptedFrame P n)
    (f : A) : F.horizSympTrace (fun X Y ↦ connHessian conn f X Y) = -(2 * (n : A)) * ⁅P.ζ, f⁆ := by
  rw [AdaptedFrame.horizSympTrace]
  have ht : ∀ i : Fin n, F.sign i * (connHessian conn f (F.e i) (P.J (F.e i)) -
      connHessian conn f (P.J (F.e i)) (F.e i)) = -(2 * ⁅P.ζ, f⁆) := fun i ↦ by
    rw [h.hessian_sub_swap_horiz f (F.θ_e i) (P.θ_J _), F.Ω_e_Je]
    simp only [↓reduceIte]
    calc F.sign i * (-(2 * F.sign i) * ⁅P.ζ, f⁆)
        = -(2 * (F.sign i * F.sign i) * ⁅P.ζ, f⁆) := by ring
      _ = -(2 * ⁅P.ζ, f⁆) := by rw [F.sign_sq i, mul_one]
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The Webster torsion is trace-free: `horizTrace (websterTorsion conn) = 0` unconditionally. -/
theorem horizTrace_websterTorsion (h : P.IsWebsterConnection conn) {n : ℕ}
    (F : AdaptedFrame P n) : F.horizTrace (fun X Y ↦ P.websterTorsion conn X Y) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    simp only [websterTorsion_apply, h.torsion_ζ_antiJ (F.e i) (F.e i) (F.θ_e i) (F.θ_e i),
      add_neg_cancel, mul_zero]

/-- The Webster torsion is symplectically trace-free unconditionally. -/
theorem horizSympTrace_websterTorsion (h : P.IsWebsterConnection conn) {n : ℕ}
    (F : AdaptedFrame P n) : F.horizSympTrace (fun X Y ↦ P.websterTorsion conn X Y) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    simp only [websterTorsion_apply, h.torsion_ζ_symm (P.J (F.e i)) (F.e i) (P.θ_J _) (F.θ_e i),
      sub_self, mul_zero]
end IsWebsterConnection

/-- **Uniqueness of the Tanaka–Webster connection** assuming `g` is nondegenerate and `2` is a
non-zero-divisor in `A`. -/
theorem websterConnection_unique_of_two_mul_eq_zero {P : Pseudohermitian R A L}
    {conn₁ conn₂ : Connection R A L L}
    (h₁ : P.IsWebsterConnection conn₁) (h₂ : P.IsWebsterConnection conn₂)
    (hnd : P.IsNonDegenerate) (h2 : ∀ x : A, 2 * x = 0 → x = 0) : conn₁ = conn₂ := by
  have eq_zero_of_neg : ∀ x : A, x = -x → x = 0 := fun x hx ↦
    h2 x (by linear_combination hx)
  set D : L →ₗ[A] Module.End A L := conn₁ -ᵥ conn₂
  have hD_ζ : ∀ u, D u P.ζ = 0 := fun u ↦ by
    change conn₁ u P.ζ - conn₂ u P.ζ = 0; rw [h₁.covDeriv_ζ, h₂.covDeriv_ζ, sub_self]
  have hD_θ : ∀ u v, P.θ (D u v) = 0 := fun u v ↦ by
    change P.θ (conn₁ u v - conn₂ u v) = 0; rw [map_sub, ← h₁.covDeriv_θ, ← h₂.covDeriv_θ, sub_self]
  have hD_skew : ∀ u v w, P.g (D u v) w = -P.g (D u w) v := fun u v w ↦ by
    have hsum : P.g (D u v) w + P.g v (D u w) = 0 := by
      change P.g (conn₁ u v - conn₂ u v) w + P.g v (conn₁ u w - conn₂ u w) = 0
      simp only [map_sub, LinearMap.sub_apply]
      linear_combination h₂.covDeriv_g u v w - h₁.covDeriv_g u v w
    rw [P.g_symm v (D u w)] at hsum; exact eq_neg_of_add_eq_zero_left hsum
  have hD_symm : ∀ X Y, P.θ X = 0 → P.θ Y = 0 → D X Y = D Y X := fun X Y hX hY ↦ by
    apply sub_eq_zero.mp
    have ht : (conn₁ X Y - conn₂ X Y) - (conn₁ Y X - conn₂ Y X) =
        torsion conn₁ X Y - torsion conn₂ X Y := by simp only [torsion_apply]; abel
    change (conn₁ X Y - conn₂ X Y) - (conn₁ Y X - conn₂ Y X) = 0
    rw [ht, h₁.torsion_horiz X Y hX hY, h₂.torsion_horiz X Y hX hY, sub_self]
  have hD_horiz : ∀ X Y, P.θ X = 0 → P.θ Y = 0 → D X Y = 0 := fun X Y hX hY ↦
    hnd _ fun w ↦ by
      rw [P.eq_horizProj_add_smul_ζ w, map_add, map_smul, P.g_ζ, hD_θ, smul_zero, add_zero]
      set Z := P.horizProj w; have hZ : P.θ Z = 0 := P.θ_horizProj w
      exact eq_zero_of_neg _ (by
        calc P.g (D X Y) Z = -P.g (D X Z) Y := hD_skew X Y Z
          _ = -P.g (D Z X) Y := by rw [hD_symm X Z hX hZ]
          _ = P.g (D Z Y) X := by rw [hD_skew Z X Y, neg_neg]
          _ = P.g (D Y Z) X := by rw [hD_symm Z Y hZ hY]
          _ = -P.g (D Y X) Z := hD_skew Y Z X
          _ = -P.g (D X Y) Z := by rw [hD_symm Y X hY hX])
  have hD_ζ_horiz : ∀ Y, P.θ Y = 0 → D P.ζ Y = 0 := fun Y hY ↦
    hnd _ fun w ↦ by
      rw [P.eq_horizProj_add_smul_ζ w, map_add, map_smul, P.g_ζ, hD_θ, smul_zero, add_zero]
      set Z := P.horizProj w; have hZ : P.θ Z = 0 := P.θ_horizProj w
      have hT : ∀ X, D P.ζ X = torsion conn₁ P.ζ X - torsion conn₂ P.ζ X := fun X ↦ by
        change conn₁ P.ζ X - conn₂ P.ζ X = torsion conn₁ P.ζ X - torsion conn₂ P.ζ X
        simp only [torsion_apply, h₁.covDeriv_ζ, h₂.covDeriv_ζ, sub_zero]; abel
      have hsym : P.g (D P.ζ Y) Z = P.g (D P.ζ Z) Y := by
        rw [hT Y, hT Z, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
          h₁.torsion_ζ_symm Y Z hY hZ, h₂.torsion_ζ_symm Y Z hY hZ]
      exact eq_zero_of_neg _ ((hD_skew P.ζ Y Z).trans (congrArg Neg.neg hsym.symm))
  ext u v; apply sub_eq_zero.mp; change D u v = 0
  conv_lhs => rw [P.eq_horizProj_add_smul_ζ u, P.eq_horizProj_add_smul_ζ v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hD_ζ, smul_zero,
    hD_horiz _ _ (P.θ_horizProj u) (P.θ_horizProj v), hD_ζ_horiz _ (P.θ_horizProj v), add_zero]

/-- **Uniqueness of the Tanaka–Webster connection** with `[Invertible (2 : A)]` and nondegenerate
metric `g`. -/
theorem websterConnection_unique [Invertible (2 : A)] {P : Pseudohermitian R A L}
    {conn₁ conn₂ : Connection R A L L} (h₁ : P.IsWebsterConnection conn₁)
    (h₂ : P.IsWebsterConnection conn₂) (hnd : P.IsNonDegenerate) : conn₁ = conn₂ :=
  websterConnection_unique_of_two_mul_eq_zero h₁ h₂ hnd fun _ hx ↦ by
    have h := congrArg (⅟(2 : A) * ·) hx; rwa [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h

/-- **Uniqueness of the Tanaka–Webster connection** in the presence of an adapted frame. -/
theorem websterConnection_unique_of_adaptedFrame [Invertible (2 : A)] {P : Pseudohermitian R A L}
    {n : ℕ} (F : AdaptedFrame P n) {conn₁ conn₂ : Connection R A L L}
    (h₁ : P.IsWebsterConnection conn₁) (h₂ : P.IsWebsterConnection conn₂) : conn₁ = conn₂ :=
  websterConnection_unique h₁ h₂ F.nondegenerate_g
end Webster

/-! ### Curvature Tensor, Ricci Contractions, and Scalar Curvature -/

section Curvature
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- The `(0, 4)` curvature tensor `curv conn u v w z = g(R(u, v) w, z)`. -/
def curv (P : Pseudohermitian R A L) (conn : Connection R A L L) (u v w z : L) : A :=
  P.g (conn.curvatureEnd u v w) z
theorem curv_def (P : Pseudohermitian R A L) (conn : Connection R A L L) (u v w z : L) :
    P.curv conn u v w z = P.g (conn.curvatureEnd u v w) z := rfl
theorem curv_skew_left (P : Pseudohermitian R A L) (conn : Connection R A L L) (u v w z : L) :
    P.curv conn v u w z = -P.curv conn u v w z := by
  simp only [curv, conn.curvatureEnd_skew u v, LinearMap.neg_apply, map_neg]
@[simp, grind =] theorem curv_self_left (P : Pseudohermitian R A L)
    (conn : Connection R A L L) (u w z : L) : P.curv conn u u w z = 0 := by simp [curv]

/-- For ANY `g`-metric-compatible connection `conn`, `curv conn u v w z = -curv conn u v z w`. -/
theorem curv_skew_right_of_metric_compat (P : Pseudohermitian R A L) {conn : Connection R A L L}
    (hg : ∀ u v w : L, ⁅u, P.g v w⁆ = P.g (conn u v) w + P.g v (conn u w)) (u v w z : L) :
    P.curv conn u v w z = -P.curv conn u v z w := by
  have hjac : ⁅u, ⁅v, P.g w z⁆⁆ - ⁅v, ⁅u, P.g w z⁆⁆ - ⁅⁅u, v⁆, P.g w z⁆ = 0 := by
    rw [leibniz_lie u v (P.g w z)]; ring
  have hstep : ∀ a b : L, ⁅a, ⁅b, P.g w z⁆⁆ = P.g (conn a (conn b w)) z + P.g (conn b w) (conn a z)
      + P.g (conn a w) (conn b z) + P.g w (conn a (conn b z)) := fun a b ↦ by
    rw [hg b w z, lie_add, hg a (conn b w) z, hg a w (conn b z)]; ring
  apply eq_neg_of_add_eq_zero_left
  simp only [curv, Connection.curvatureEnd_apply, map_sub, LinearMap.sub_apply]
  rw [P.g_symm (conn u (conn v z)) w, P.g_symm (conn v (conn u z)) w, P.g_symm (conn ⁅u, v⁆ z) w]
  rw [hstep u v, hstep v u, hg ⁅u, v⁆ w z] at hjac; linear_combination hjac

namespace IsWebsterConnection
variable {P : Pseudohermitian R A L} {conn : Connection R A L L}

@[grind =] theorem curvatureEnd_ζ (h : P.IsWebsterConnection conn) (u v : L) :
    conn.curvatureEnd u v P.ζ = 0 := by simp [Connection.curvatureEnd_apply, h.covDeriv_ζ]
@[grind =] theorem θ_curvatureEnd (h : P.IsWebsterConnection conn) (u v w : L) :
    P.θ (conn.curvatureEnd u v w) = 0 := by
  simp only [Connection.curvatureEnd_apply, map_sub, ← h.covDeriv_θ]
  rw [leibniz_lie u v (P.θ w)]; ring
theorem curvatureEnd_J (h : P.IsWebsterConnection conn) (u v w : L) :
    conn.curvatureEnd u v (P.J w) = P.J (conn.curvatureEnd u v w) := by
  simp only [Connection.curvatureEnd_apply, h.covDeriv_J, map_sub]
theorem curv_skew_right (h : P.IsWebsterConnection conn) (u v w z : L) :
    P.curv conn u v w z = -P.curv conn u v z w :=
  P.curv_skew_right_of_metric_compat h.covDeriv_g u v w z
@[simp, grind =] theorem curv_ζ_third (h : P.IsWebsterConnection conn) (u v z : L) :
    P.curv conn u v P.ζ z = 0 := by simp [curv, h.curvatureEnd_ζ]
@[simp, grind =] theorem curv_ζ_right (h : P.IsWebsterConnection conn) (u v w : L) :
    P.curv conn u v w P.ζ = 0 := by rw [curv, P.g_ζ, h.θ_curvatureEnd]
theorem curv_J_J (h : P.IsWebsterConnection conn) (u v w z : L) :
    P.curv conn u v (P.J w) (P.J z) = P.curv conn u v w z := by
  rw [curv, h.curvatureEnd_J, P.g_J_J, h.θ_curvatureEnd, zero_mul, sub_zero, curv]
theorem curv_J_third (h : P.IsWebsterConnection conn) (u v w z : L) :
    P.curv conn u v (P.J w) z = -P.curv conn u v w (P.J z) := by
  rw [curv, h.curvatureEnd_J, P.g_J_skew, curv]
end IsWebsterConnection

namespace AdaptedFrame
variable {P : Pseudohermitian R A L} {n : ℕ} (F : AdaptedFrame P n)

private def ricciIntegrand (conn : Connection R A L L) (u v : L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun a b ↦ P.curv conn a u v b)
    (fun _ _ _ ↦ by
      simp only [curv, ← Connection.curvatureBilinear_apply, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by
      simp only [curv, ← Connection.curvatureBilinear_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul])
    (fun _ _ _ ↦ map_add (P.g _) _ _) (fun c _ _ ↦ (P.g _).map_smul c _)

private def curvLastPair (conn : Connection R A L L) (u v : L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun a b ↦ P.curv conn u v a b)
    (fun _ _ _ ↦ by simp only [curv, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [curv, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ map_add (P.g _) _ _) (fun c _ _ ↦ (P.g _).map_smul c _)

/-- Horizontal (Webster) Ricci tensor `r(u, v) = ∑_a ε_a g(R(e_a, u) v, e_a)`. -/
def ricci (conn : Connection R A L L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun u v ↦ F.horizTrace (fun a b ↦ P.curv conn a u v b))
    (fun _ _ _ ↦ by
      simp only [horizTrace, curv, ← Connection.curvatureBilinear_apply, map_add,
        LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizTrace, curv, ← Connection.curvatureBilinear_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizTrace, curv, map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [horizTrace, curv, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem ricci_apply (conn : Connection R A L L) (u v : L) :
    F.ricci conn u v = F.horizTrace (fun a b ↦ P.curv conn a u v b) := rfl
theorem ricci_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (conn : Connection R A L L) (u v : L) : F₁.ricci conn u v = F₂.ricci conn u v :=
  horizTrace_eq F₁ F₂ (ricciIntegrand conn u v)

/-- Full Riemannian Ricci tensor `Ric(u, v) = r(u, v) + g(R(ζ, u) v, ζ)`. -/
def fullRicci (conn : Connection R A L L) : LinearMap.BilinForm A L :=
  LinearMap.mk₂ A (fun u v ↦ F.ricci conn u v + P.curv conn P.ζ u v P.ζ)
    (fun _ _ _ ↦ by
      simp only [curv, ← Connection.curvatureBilinear_apply, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [curv, ← Connection.curvatureBilinear_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, curv, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, curv, LinearMap.smul_apply, smul_eq_mul]; ring)

@[simp, grind =] theorem fullRicci_apply (conn : Connection R A L L) (u v : L) :
    F.fullRicci conn u v = F.ricci conn u v + P.curv conn P.ζ u v P.ζ := rfl
theorem fullRicci_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (conn : Connection R A L L) (u v : L) : F₁.fullRicci conn u v = F₂.fullRicci conn u v := by
  simp only [fullRicci_apply, ricci_eq F₁ F₂]
theorem fullRicci_eq_ricci_of_isWebsterConnection {conn : Connection R A L L}
    (h : P.IsWebsterConnection conn) (u v : L) : F.fullRicci conn u v = F.ricci conn u v := by
  rw [fullRicci_apply, h.curv_ζ_right, add_zero]

/-- Doubled pseudohermitian Ricci `2`-form `2 ρ^{cr}(u, v) = ∑_a ε_a g(R(u, v) ε_a, J ε_a)`. -/
def twoRicciForm (conn : Connection R A L L) (u v : L) : A :=
  F.horizSympTrace (fun a b ↦ P.curv conn u v a b)
theorem twoRicciForm_def (conn : Connection R A L L) (u v : L) :
    F.twoRicciForm conn u v = F.horizSympTrace (fun a b ↦ P.curv conn u v a b) := rfl
theorem twoRicciForm_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (conn : Connection R A L L) (u v : L) : F₁.twoRicciForm conn u v = F₂.twoRicciForm conn u v :=
  horizSympTrace_eq F₁ F₂ (curvLastPair conn u v)

/-- Pseudohermitian Ricci `2`-form `ρ^{cr}(u, v) = (1/2) * twoRicciForm conn u v`. -/
def ricciForm [Invertible (2 : A)] (conn : Connection R A L L) (u v : L) : A :=
  ⅟(2 : A) * F.twoRicciForm conn u v
theorem ricciForm_def [Invertible (2 : A)] (conn : Connection R A L L) (u v : L) :
    F.ricciForm conn u v = ⅟(2 : A) * F.twoRicciForm conn u v := rfl
@[simp, grind =] theorem two_mul_ricciForm [Invertible (2 : A)] (conn : Connection R A L L)
    (u v : L) : 2 * F.ricciForm conn u v = F.twoRicciForm conn u v := by
  rw [ricciForm, ← mul_assoc, mul_invOf_self, one_mul]
theorem ricciForm_eq [Invertible (2 : A)] {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁)
    (F₂ : AdaptedFrame P n₂) (conn : Connection R A L L) (u v : L) :
    F₁.ricciForm conn u v = F₂.ricciForm conn u v := by
  rw [ricciForm, ricciForm, twoRicciForm_eq F₁ F₂]

/-- Horizontal (pseudohermitian) scalar curvature `Scal^{cr} = horizTrace (ricci conn)`. -/
def scal (conn : Connection R A L L) : A := F.horizTrace (fun u v ↦ F.ricci conn u v)
theorem scal_def (conn : Connection R A L L) :
    F.scal conn = F.horizTrace (fun u v ↦ F.ricci conn u v) := rfl
theorem scal_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (conn : Connection R A L L) : F₁.scal conn = F₂.scal conn := by
  have h1 : F₁.ricci conn = F₂.ricci conn :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ricci_eq F₁ F₂ conn u v
  rw [scal, h1, horizTrace_eq F₁ F₂ (F₂.ricci conn), scal]

/-- Full Riemannian scalar curvature `Scal^g = horizTrace (fullRicci conn) + fullRicci conn ζ ζ`. -/
def fullScal (conn : Connection R A L L) : A :=
  F.horizTrace (fun u v ↦ F.fullRicci conn u v) + F.fullRicci conn P.ζ P.ζ
theorem fullScal_eq {n₁ n₂ : ℕ} (F₁ : AdaptedFrame P n₁) (F₂ : AdaptedFrame P n₂)
    (conn : Connection R A L L) : F₁.fullScal conn = F₂.fullScal conn := by
  have h1 : F₁.fullRicci conn = F₂.fullRicci conn :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ fullRicci_eq F₁ F₂ conn u v
  rw [fullScal, fullScal, h1, horizTrace_eq F₁ F₂ (F₂.fullRicci conn)]
end AdaptedFrame
end Curvature

/-! ### Sasakian Levi–Civita Bridge -/

section SasakianBridge
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Shift tensor `S(u, v) = -Ω(u, v) • ζ + θ(u) • J v + θ(v) • J u` linking the Tanaka–Webster
connection and the Levi–Civita connection of `g` on a Sasakian manifold. -/
def leviCivitaShift (P : Pseudohermitian R A L) : L →ₗ[A] Module.End A L :=
  LinearMap.mk₂ A (fun u v ↦ -(P.Ω u v) • P.ζ + P.θ u • P.J v + P.θ v • P.J u)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; module)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; module)
    (fun _ _ _ ↦ by simp only [map_add]; module)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; module)

@[simp, grind =] theorem leviCivitaShift_apply (P : Pseudohermitian R A L) (u v : L) :
    P.leviCivitaShift u v = -(P.Ω u v) • P.ζ + P.θ u • P.J v + P.θ v • P.J u := rfl

/-- The Levi–Civita connection `∇^g = leviCivitaShift +ᵥ conn` via `Connection.instAddTorsor`. -/
def leviCivitaConn (P : Pseudohermitian R A L) (conn : Connection R A L L) :
    Connection R A L L := P.leviCivitaShift +ᵥ conn
theorem leviCivitaConn_def (P : Pseudohermitian R A L) (conn : Connection R A L L) :
    P.leviCivitaConn conn = P.leviCivitaShift +ᵥ conn := rfl
@[grind =] theorem leviCivitaConn_apply (P : Pseudohermitian R A L)
    (conn : Connection R A L L) (u v : L) : P.leviCivitaConn conn u v =
      -(P.Ω u v) • P.ζ + P.θ u • P.J v + P.θ v • P.J u + conn u v := rfl
theorem leviCivitaConn_horiz (P : Pseudohermitian R A L) (conn : Connection R A L L) {X Y : L}
    (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    P.leviCivitaConn conn X Y = conn X Y - P.Ω X Y • P.ζ := by
  simp only [leviCivitaConn_apply, hX, hY, zero_smul, add_zero, neg_smul]; abel
/-- On horizontal vectors `X, Y`, `∇^{cr}_X Y = ∇^g_X Y + g(J X, Y) • ζ`. -/
theorem webster_eq_leviCivitaConn_add_Ω (P : Pseudohermitian R A L) (conn : Connection R A L L)
    {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    conn X Y = P.leviCivitaConn conn X Y + P.g (P.J X) Y • P.ζ := by
  rw [P.leviCivitaConn_horiz conn hX hY, P.Ω_apply, sub_add_cancel]
/-- Horizontal Hessian shift between `∇^g` and `∇^{cr}`:
`connHessian (leviCivitaConn conn) f X Y = connHessian conn f X Y + Ω(X, Y) * ⁅ζ, f⁆`. -/
theorem hessian_leviCivitaConn_horiz (P : Pseudohermitian R A L) (conn : Connection R A L L)
    (f : A) {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    connHessian (P.leviCivitaConn conn) f X Y = connHessian conn f X Y + P.Ω X Y * ⁅P.ζ, f⁆ := by
  simp only [connHessian_apply, P.leviCivitaConn_horiz conn hX hY, sub_lie,
    LieRinehartRing.lie_smul_eq_mul]; ring
theorem leviCivitaShift_sub_swap (P : Pseudohermitian R A L) (u v : L) :
    P.leviCivitaShift u v - P.leviCivitaShift v u = -(2 * P.Ω u v) • P.ζ := by
  simp only [leviCivitaShift_apply, P.Ω_skew v u]; module
theorem g_leviCivitaShift_add (P : Pseudohermitian R A L) (u v w : L) :
    P.g (P.leviCivitaShift u v) w + P.g v (P.leviCivitaShift u w) = 0 := by
  rw [P.g_symm v (P.leviCivitaShift u w)]
  simp only [leviCivitaShift_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    P.g_ζ_left, smul_eq_mul, ← P.Ω_apply]
  rw [P.Ω_skew w v, P.Ω_skew u w]; ring

namespace IsWebsterConnection
variable {P : Pseudohermitian R A L} {conn : Connection R A L L}

@[simp, grind =] theorem leviCivitaConn_ζ (h : P.IsWebsterConnection conn) (u : L) :
    P.leviCivitaConn conn u P.ζ = P.J u := by simp [leviCivitaConn_apply, h.covDeriv_ζ]

/-- Metric compatibility of `leviCivitaConn` for all `u, v, w : L`. -/
theorem covDeriv_g_leviCivitaConn (h : P.IsWebsterConnection conn) (u v w : L) :
    ⁅u, P.g v w⁆ = P.g (P.leviCivitaConn conn u v) w + P.g v (P.leviCivitaConn conn u w) := by
  have h1 : P.g (P.leviCivitaConn conn u v) w = P.g (P.leviCivitaShift u v) w + P.g (conn u v) w :=
    map_add (P.g.flip w) _ _
  have h2 : P.g v (P.leviCivitaConn conn u w) = P.g v (P.leviCivitaShift u w) + P.g v (conn u w) :=
    map_add (P.g v) _ _
  rw [h1, h2, h.covDeriv_g u v w]; linear_combination -P.g_leviCivitaShift_add u v w

/-- When Webster torsion vanishes, `T(u, v) = (2 * Ω(u, v)) • ζ` for all `u, v : L`. -/
theorem torsion_eq_of_torsion_ζ_eq_zero (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) (u v : L) :
    torsion conn u v = (2 * P.Ω u v) • P.ζ := by
  conv_lhs => rw [P.eq_horizProj_add_smul_ζ u, P.eq_horizProj_add_smul_ζ v]
  have h1 : torsion conn (P.horizProj u) P.ζ = 0 := by
    rw [torsion_skew, htor _ (P.θ_horizProj u), neg_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h.torsion_horiz _ _ (P.θ_horizProj u) (P.θ_horizProj v), htor _ (P.θ_horizProj v), h1,
    torsion_self, smul_zero, add_zero, P.Ω_horizProj_left, P.Ω_horizProj_right]

/-- **Torsion-freeness of `leviCivitaConn`** when Webster torsion vanishes (Sasakian case). -/
@[simp, grind =] theorem torsion_leviCivitaConn (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) (u v : L) :
    torsion (P.leviCivitaConn conn) u v = 0 := by
  rw [leviCivitaConn, torsion_vadd, h.torsion_eq_of_torsion_ζ_eq_zero htor u v, add_sub_assoc,
    P.leviCivitaShift_sub_swap u v, neg_smul, add_neg_cancel]

/-- The shift tensor `S = leviCivitaShift` is parallel with respect to the Webster connection. -/
theorem endConnection_leviCivitaShift (h : P.IsWebsterConnection conn) (u v : L) :
    conn.endConnection u (P.leviCivitaShift v) = P.leviCivitaShift (conn u v) := by
  ext w
  simp only [Connection.endConnection_apply, leviCivitaShift_apply, map_add, Connection.leibniz,
    h.covDeriv_ζ, smul_zero, add_zero, h.covDeriv_J, h.covDeriv_θ, lie_neg, h.covDeriv_Ω u v w,
    neg_add, add_smul]
  abel

private theorem leviCivitaShift_comp_sub_swap (P : Pseudohermitian R A L) (u v w : L) :
    P.leviCivitaShift u (P.leviCivitaShift v w) - P.leviCivitaShift v (P.leviCivitaShift u w) =
      -(P.Ω v w) • P.J u + P.Ω u w • P.J v +
        (P.θ u * P.g v w - P.θ v * P.g u w) • P.ζ + P.θ w • (P.θ v • u - P.θ u • v) := by
  have expand : ∀ a b : L, P.leviCivitaShift a (P.leviCivitaShift b w) =
      -(P.Ω b w) • P.J a +
        (-(P.θ b * P.g a w) - P.θ w * P.g a b + 4 * (P.θ a * P.θ b * P.θ w)) • P.ζ +
        (-(P.θ a * P.θ b)) • w + (-(P.θ a * P.θ w)) • b := fun a b ↦ by
    simp only [leviCivitaShift_apply, map_add, map_smul, P.Ω_ζ_right, P.θ_ζ, P.θ_J, P.J_ζ,
      P.Ω_J_right, neg_zero, zero_smul, smul_zero, add_zero, zero_add, one_smul, P.J_apply_J]
    module
  rw [expand u v, expand v u, P.g_symm v u]; module

/-- **Exact Sasakian curvature bridge** between `∇^g` and `∇^{cr}` when Webster torsion vanishes. -/
theorem curvatureEnd_leviCivitaConn (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) (u v w : L) :
    (P.leviCivitaConn conn).curvatureEnd u v w =
      conn.curvatureEnd u v w + (2 * P.Ω u v) • P.J w - P.Ω v w • P.J u + P.Ω u w • P.J v +
        (P.θ u * P.g v w - P.θ v * P.g u w) • P.ζ + P.θ w • (P.θ v • u - P.θ u • v) := by
  have hval := LinearMap.congr_fun (Connection.curvatureEnd_vadd P.leviCivitaShift conn u v) w
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    h.endConnection_leviCivitaShift] at hval
  have hdiff : P.leviCivitaShift (conn u v) w - P.leviCivitaShift (conn v u) w -
      P.leviCivitaShift ⁅u, v⁆ w = (2 * P.Ω u v) • P.J w := by
    calc P.leviCivitaShift (conn u v) w - P.leviCivitaShift (conn v u) w -
          P.leviCivitaShift ⁅u, v⁆ w
        = P.leviCivitaShift (torsion conn u v) w := by
          simp only [torsion_apply, map_sub, LinearMap.sub_apply]
      _ = (2 * P.Ω u v) • P.J w := by
          rw [h.torsion_eq_of_torsion_ζ_eq_zero htor u v, map_smul, LinearMap.smul_apply]
          simp [leviCivitaShift_apply]
  have hcomp := leviCivitaShift_comp_sub_swap P u v w
  rw [leviCivitaConn, hval]
  calc conn.curvatureEnd u v w + P.leviCivitaShift (conn u v) w - P.leviCivitaShift (conn v u) w -
        P.leviCivitaShift ⁅u, v⁆ w + (P.leviCivitaShift u (P.leviCivitaShift v w) -
          P.leviCivitaShift v (P.leviCivitaShift u w))
      = conn.curvatureEnd u v w + ((P.leviCivitaShift (conn u v) w -
          P.leviCivitaShift (conn v u) w - P.leviCivitaShift ⁅u, v⁆ w) +
          (P.leviCivitaShift u (P.leviCivitaShift v w) -
            P.leviCivitaShift v (P.leviCivitaShift u w))) := by abel
    _ = _ := by rw [hdiff, hcomp]; module

/-- Horizontal restriction of the Sasakian curvature bridge. -/
theorem curvatureEnd_leviCivitaConn_horiz (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) {X Y Z : L}
    (hX : P.θ X = 0) (hY : P.θ Y = 0) (hZ : P.θ Z = 0) :
    (P.leviCivitaConn conn).curvatureEnd X Y Z =
      conn.curvatureEnd X Y Z + (2 * P.Ω X Y) • P.J Z - P.Ω Y Z • P.J X + P.Ω X Z • P.J Y := by
  rw [h.curvatureEnd_leviCivitaConn htor, hX, hY, hZ]; simp

/-- Classical Sasakian curvature identity `R^g(u, v) ζ = θ(v) • u - θ(u) • v`. -/
theorem curvatureEnd_leviCivitaConn_ζ (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) (u v : L) :
    (P.leviCivitaConn conn).curvatureEnd u v P.ζ = P.θ v • u - P.θ u • v := by
  rw [h.curvatureEnd_leviCivitaConn htor, h.curvatureEnd_ζ, P.J_ζ, P.Ω_ζ_right, P.Ω_ζ_right,
    P.g_ζ, P.g_ζ, P.θ_ζ]; module

/-- On horizontal `X, Y`, `Ric^g(X, Y) = r^{cr}(X, Y) - 2 * g(X, Y)`. -/
theorem fullRicci_leviCivitaConn_horiz (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) {n : ℕ} (F : AdaptedFrame P n)
    {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    F.fullRicci (P.leviCivitaConn conn) X Y = F.ricci conn X Y - 2 * P.g X Y := by
  have hζ : P.curv (P.leviCivitaConn conn) P.ζ X Y P.ζ = P.g X Y := by
    rw [curv, P.g_ζ, h.curvatureEnd_leviCivitaConn htor, P.Ω_ζ_left, P.Ω_ζ_left, P.θ_ζ, hX, hY]
    simp [-Connection.curvatureEnd_apply, h.θ_curvatureEnd]
  have hcurv : ∀ a : L, P.θ a = 0 → P.g (P.J a) a = 0 →
      P.curv (P.leviCivitaConn conn) a X Y a =
        P.curv conn a X Y a + 2 * P.Ω a X * P.Ω Y a + P.Ω a Y * P.Ω X a := fun a ha hJa ↦ by
    rw [curv, h.curvatureEnd_leviCivitaConn_horiz htor ha hX hY]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hJa, mul_zero, sub_zero]
    rw [← P.Ω_apply Y a, ← P.Ω_apply X a, curv]
  have hterm : ∀ i : Fin n,
      P.curv (P.leviCivitaConn conn) (F.e i) X Y (F.e i) +
        P.curv (P.leviCivitaConn conn) (P.J (F.e i)) X Y (P.J (F.e i)) =
      (P.curv conn (F.e i) X Y (F.e i) + P.curv conn (P.J (F.e i)) X Y (P.J (F.e i))) -
        3 * (P.g X (F.e i) * P.g (F.e i) Y + P.g X (P.J (F.e i)) * P.g (P.J (F.e i)) Y) := by
    intro i
    have hJe : P.g (P.J (P.J (F.e i))) (P.J (F.e i)) = 0 := by
      rw [P.J_apply_J, F.θ_e, zero_smul, add_zero, map_neg, LinearMap.neg_apply, F.g_e_Je, neg_zero]
    rw [hcurv (F.e i) (F.θ_e i) (F.g_Je_e i i), hcurv (P.J (F.e i)) (P.θ_J _) hJe]
    simp only [P.Ω_skew Y (F.e i), P.Ω_skew X (F.e i), P.Ω_J_left, P.Ω_J_right, F.θ_e, zero_mul,
      mul_zero, add_zero, sub_zero, P.Ω_apply, P.g_symm (P.J (F.e i)) X, P.g_symm (F.e i) X,
      P.g_symm Y (F.e i)]
    ring
  rw [AdaptedFrame.fullRicci_apply, hζ, AdaptedFrame.ricci_apply, AdaptedFrame.ricci_apply,
    AdaptedFrame.horizTrace, AdaptedFrame.horizTrace]
  have hgsum := F.g_horizProj_eq_sum X Y; rw [P.horizProj_of_θ_eq_zero hX] at hgsum
  have hsum : ∑ i : Fin n, F.sign i * (P.curv (P.leviCivitaConn conn) (F.e i) X Y (F.e i) +
        P.curv (P.leviCivitaConn conn) (P.J (F.e i)) X Y (P.J (F.e i))) =
      (∑ i : Fin n, F.sign i * (P.curv conn (F.e i) X Y (F.e i) +
        P.curv conn (P.J (F.e i)) X Y (P.J (F.e i)))) - 3 * P.g X Y := by
    rw [hgsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
  rw [hsum]; ring

/-- On the Reeb vector `ζ`, `Ric^g(ζ, ζ) = 2 * n`. -/
theorem fullRicci_leviCivitaConn_ζ_ζ (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) {n : ℕ} (F : AdaptedFrame P n) :
    F.fullRicci (P.leviCivitaConn conn) P.ζ P.ζ = 2 * (n : A) := by
  have ha : ∀ a : L, P.θ a = 0 → P.curv (P.leviCivitaConn conn) a P.ζ P.ζ a = P.g a a := fun a h0 ↦
    by rw [curv, h.curvatureEnd_leviCivitaConn_ζ htor, P.θ_ζ, h0, one_smul, zero_smul, sub_zero]
  rw [AdaptedFrame.fullRicci_apply, P.curv_self_left, add_zero, AdaptedFrame.ricci_apply]
  have heq : F.horizTrace (fun a b ↦ P.curv (P.leviCivitaConn conn) a P.ζ P.ζ b) =
      F.horizTrace (fun a b ↦ P.g a b) :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only; rw [ha (F.e i) (F.θ_e i), ha (P.J (F.e i)) (P.θ_J _)]
  rw [heq, F.horizTrace_g]

/-- For horizontal `X`, `Ric^g(X, ζ) = 0`. -/
theorem fullRicci_leviCivitaConn_horiz_ζ (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) {n : ℕ} (F : AdaptedFrame P n)
    {X : L} (hX : P.θ X = 0) : F.fullRicci (P.leviCivitaConn conn) X P.ζ = 0 := by
  rw [AdaptedFrame.fullRicci_apply, AdaptedFrame.ricci_apply, AdaptedFrame.horizTrace]
  have hζ : P.curv (P.leviCivitaConn conn) P.ζ X P.ζ P.ζ = 0 := by
    rw [curv, h.curvatureEnd_leviCivitaConn_ζ htor, hX, P.θ_ζ]; simp [hX]
  have ha : ∀ a : L, P.θ a = 0 → P.curv (P.leviCivitaConn conn) a X P.ζ a = 0 := fun a h0 ↦ by
    rw [curv, h.curvatureEnd_leviCivitaConn_ζ htor, hX, h0]; simp
  rw [hζ, add_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [ha (F.e i) (F.θ_e i), ha (P.J (F.e i)) (P.θ_J _)]; ring

/-- **Sasakian Scalar Curvature Bridge**: when Webster torsion vanishes,
`Scal^g = Scal^{cr} - 2 * n` (equivalently `Scal^{cr} = Scal^g + 2 * n`). -/
theorem fullScal_leviCivitaConn (h : P.IsWebsterConnection conn)
    (htor : ∀ X : L, P.θ X = 0 → torsion conn P.ζ X = 0) {n : ℕ} (F : AdaptedFrame P n) :
    F.fullScal (P.leviCivitaConn conn) = F.scal conn - 2 * (n : A) := by
  rw [AdaptedFrame.fullScal, h.fullRicci_leviCivitaConn_ζ_ζ htor F, AdaptedFrame.scal]
  have hsum : F.horizTrace (fun u v ↦ F.fullRicci (P.leviCivitaConn conn) u v) =
      F.horizTrace (fun u v ↦ F.ricci conn u v) - 2 * (2 * (n : A)) := by
    rw [← F.horizTrace_g, AdaptedFrame.horizTrace, AdaptedFrame.horizTrace,
      AdaptedFrame.horizTrace, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [h.fullRicci_leviCivitaConn_horiz htor F (F.θ_e i) (F.θ_e i),
        h.fullRicci_leviCivitaConn_horiz htor F (P.θ_J _) (P.θ_J _)]; ring
  rw [hsum]; ring
end IsWebsterConnection
end SasakianBridge
end Pseudohermitian

/-! ### `[Nontrivial]` Witnesses on the `3`-Dimensional Heisenberg Lie Algebra -/

noncomputable section Witnesses

/-- The `3`-dimensional real Heisenberg Lie algebra with coordinates `(x, y, t)` and bracket
`⁅(x₁, y₁, t₁), (x₂, y₂, t₂)⁆ = (0, 0, -2 (x₁ y₂ - y₁ x₂))`. -/
@[ext] structure Heisenberg3 where
  /-- First horizontal coordinate. -/
  x : ℝ
  /-- Second horizontal coordinate. -/
  y : ℝ
  /-- Vertical (Reeb) coordinate. -/
  t : ℝ

namespace Heisenberg3

instance instAddCommGroup : AddCommGroup Heisenberg3 where
  add u v := ⟨u.x + v.x, u.y + v.y, u.t + v.t⟩
  zero := ⟨0, 0, 0⟩
  neg u := ⟨-u.x, -u.y, -u.t⟩
  sub u v := ⟨u.x - v.x, u.y - v.y, u.t - v.t⟩
  nsmul n u := ⟨(n : ℝ) * u.x, (n : ℝ) * u.y, (n : ℝ) * u.t⟩
  zsmul n u := ⟨(n : ℝ) * u.x, (n : ℝ) * u.y, (n : ℝ) * u.t⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero u := by ext <;> (change ((0 : ℕ) : ℝ) * _ = 0; simp)
  nsmul_succ n u := by ext <;> (change ((n + 1 : ℕ) : ℝ) * _ = (n : ℝ) * _ + _; push_cast; ring)
  zsmul_zero' u := by ext <;> (change ((0 : ℤ) : ℝ) * _ = 0; simp)
  zsmul_succ' n u := by
    ext <;> (change (((n.succ : ℕ) : ℤ) : ℝ) * _ = (n : ℝ) * _ + _; push_cast; ring)
  zsmul_neg' n u := by
    ext <;> (change ((Int.negSucc n : ℤ) : ℝ) * _ = -(((n + 1 : ℕ) : ℝ) * _); push_cast; ring)
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

@[simp] theorem add_x (u v : Heisenberg3) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y (u v : Heisenberg3) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_t (u v : Heisenberg3) : (u + v).t = u.t + v.t := rfl
@[simp] theorem zero_x : (0 : Heisenberg3).x = 0 := rfl
@[simp] theorem zero_y : (0 : Heisenberg3).y = 0 := rfl
@[simp] theorem zero_t : (0 : Heisenberg3).t = 0 := rfl
@[simp] theorem neg_x (u : Heisenberg3) : (-u).x = -u.x := rfl
@[simp] theorem neg_y (u : Heisenberg3) : (-u).y = -u.y := rfl
@[simp] theorem neg_t (u : Heisenberg3) : (-u).t = -u.t := rfl
@[simp] theorem sub_x (u v : Heisenberg3) : (u - v).x = u.x - v.x := rfl
@[simp] theorem sub_y (u v : Heisenberg3) : (u - v).y = u.y - v.y := rfl
@[simp] theorem sub_t (u v : Heisenberg3) : (u - v).t = u.t - v.t := rfl

instance instModule : Module ℝ Heisenberg3 where
  smul c u := ⟨c * u.x, c * u.y, c * u.t⟩
  one_smul _ := Heisenberg3.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := Heisenberg3.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Heisenberg3.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Heisenberg3.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Heisenberg3.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Heisenberg3.ext (zero_mul _) (zero_mul _) (zero_mul _)

@[simp] theorem smul_x (c : ℝ) (u : Heisenberg3) : (c • u).x = c * u.x := rfl
@[simp] theorem smul_y (c : ℝ) (u : Heisenberg3) : (c • u).y = c * u.y := rfl
@[simp] theorem smul_t (c : ℝ) (u : Heisenberg3) : (c • u).t = c * u.t := rfl

instance instNontrivial : Nontrivial Heisenberg3 :=
  ⟨⟨⟨0, 0, 1⟩, 0, fun h ↦ one_ne_zero (congrArg Heisenberg3.t h)⟩⟩

instance instLieRing : LieRing Heisenberg3 where
  bracket u v := ⟨0, 0, -2 * (u.x * v.y - u.y * v.x)⟩
  add_lie _ _ _ := Heisenberg3.ext (by simp) (by simp) (by dsimp; ring)
  lie_add _ _ _ := Heisenberg3.ext (by simp) (by simp) (by dsimp; ring)
  lie_self _ := Heisenberg3.ext rfl rfl (by dsimp; ring)
  leibniz_lie _ _ _ := Heisenberg3.ext (by simp) (by simp) (by dsimp; ring)

@[simp] theorem bracket_x (u v : Heisenberg3) : ⁅u, v⁆.x = 0 := rfl
@[simp] theorem bracket_y (u v : Heisenberg3) : ⁅u, v⁆.y = 0 := rfl
@[simp] theorem bracket_t (u v : Heisenberg3) : ⁅u, v⁆.t = -2 * (u.x * v.y - u.y * v.x) := rfl

instance instLieAlgebra : LieAlgebra ℝ Heisenberg3 where
  lie_smul _ _ _ := Heisenberg3.ext (by simp) (by simp) (by dsimp; ring)

instance instLieRingModuleReal : LieRingModule Heisenberg3 ℝ where
  bracket _ _ := 0; add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm; leibniz_lie _ _ _ := (add_zero 0).symm
@[simp] theorem bracket_real (u : Heisenberg3) (r : ℝ) : ⁅u, r⁆ = 0 := rfl

instance instLieRinehartRing : LieRinehartRing ℝ Heisenberg3 where
  lie_smul_eq_mul' _ _ _ := by simp
  leibniz_mul_right' _ _ _ := by simp
  leibniz_smul_right' _ _ _ := Heisenberg3.ext (by simp) (by simp) (by simp)

instance instLieModuleReal : LieModule ℝ Heisenberg3 ℝ where
  smul_lie _ _ _ := by simp
  lie_smul _ _ _ := by simp
instance instLieRinehartAlgebra : LieRinehartAlgebra ℝ ℝ Heisenberg3 where

/-- Standard horizontal basis vector `e₀ = (1, 0, 0)`. -/
def e0 : Heisenberg3 := ⟨1, 0, 0⟩
theorem e0_def : e0 = ⟨1, 0, 0⟩ := rfl
/-- Standard horizontal basis vector `e₁ = (0, 1, 0)`. -/
def e1 : Heisenberg3 := ⟨0, 1, 0⟩
/-- Standard Reeb basis vector `e₂ = (0, 0, 1)`. -/
def e2 : Heisenberg3 := ⟨0, 0, 1⟩
theorem e2_def : e2 = ⟨0, 0, 1⟩ := rfl

theorem lie_e0_e1 : ⁅e0, e1⁆ = (-2 : ℝ) • e2 := by ext <;> norm_num [e0, e1, e2]
end Heisenberg3

/-- Positive-definite pseudohermitian structure on `Heisenberg3` with `θ(x, y, t) = t`,
`ζ = (0, 0, 1)`, `J(x, y, t) = (-y, x, 0)`, and Euclidean metric. -/
def heisenberg3Pseudohermitian : Pseudohermitian ℝ ℝ Heisenberg3 where
  θ := ⟨⟨fun u ↦ u.t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  ζ := Heisenberg3.e2
  J := ⟨⟨fun u ↦ ⟨-u.y, u.x, 0⟩, fun _ _ ↦ by ext <;> dsimp <;> ring⟩,
    fun _ _ ↦ by ext <;> dsimp <;> ring⟩
  g := LinearMap.mk₂ ℝ (fun u v ↦ u.x * v.x + u.y * v.y + u.t * v.t)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  θ_ζ := rfl
  J_ζ := by ext <;> simp [Heisenberg3.e2]
  J_apply_J _ := by ext <;> simp [Heisenberg3.e2]
  g_symm _ _ := by dsimp; ring
  g_ζ _ := by dsimp [Heisenberg3.e2]; ring
  g_J_J _ _ := by dsimp; ring
  dθ_eq _ _ := by dsimp; ring

@[simp] theorem heisenberg3Pseudohermitian_θ (u : Heisenberg3) :
    heisenberg3Pseudohermitian.θ u = u.t := rfl
@[simp] theorem heisenberg3Pseudohermitian_ζ :
    heisenberg3Pseudohermitian.ζ = Heisenberg3.e2 := rfl
@[simp] theorem heisenberg3Pseudohermitian_J (u : Heisenberg3) :
    heisenberg3Pseudohermitian.J u = ⟨-u.y, u.x, 0⟩ := rfl
@[simp] theorem heisenberg3Pseudohermitian_g (u v : Heisenberg3) :
    heisenberg3Pseudohermitian.g u v = u.x * v.x + u.y * v.y + u.t * v.t := rfl

/-- The standard `3`-dimensional Heisenberg pseudohermitian structure is formally CR integrable. -/
theorem isIntegrable_heisenberg3Pseudohermitian : heisenberg3Pseudohermitian.IsIntegrable := by
  rw [Pseudohermitian.isIntegrable_iff_nijenhuis_eq_zero]
  intro _ _ _ _
  ext <;> simp [Pseudohermitian.nijenhuis]; ring

/-- Adapted orthonormal frame `{e₀, J e₀}` of signature `+1` on `heisenberg3Pseudohermitian`. -/
def heisenberg3Frame : heisenberg3Pseudohermitian.AdaptedFrame 1 where
  e _ := Heisenberg3.e0; sign _ := 1; sign_sq _ := one_mul 1; θ_e _ := rfl
  g_e_e i j := by have hij : i = j := Subsingleton.elim i j; subst hij; simp [Heisenberg3.e0]
  g_e_Je _ _ := by simp [Heisenberg3.e0]
  horiz_decomp _ := by
    ext <;> simp [Pseudohermitian.horizProj_apply, Heisenberg3.e0, Heisenberg3.e2]

@[simp] theorem heisenberg3Frame_e (i : Fin 1) : heisenberg3Frame.e i = Heisenberg3.e0 := rfl
@[simp] theorem heisenberg3Frame_sign (i : Fin 1) : heisenberg3Frame.sign i = 1 := rfl

/-- Indefinite `(1, 2)` frame via `heisenberg3Frame.negHoriz` (`sign 0 = -1`) has trace `2`. -/
theorem horizTrace_g_heisenberg3NegFrame :
    heisenberg3Frame.negHoriz.horizTrace
      (fun u v ↦ heisenberg3Pseudohermitian.negHoriz.g u v) = 2 := by
  rw [heisenberg3Frame.negHoriz.horizTrace_g]; norm_num

/-- The flat zero `(ℝ, Heisenberg3)`-connection on `Heisenberg3`. -/
def heisenberg3FlatConn : Connection ℝ ℝ Heisenberg3 Heisenberg3 where
  toLinearMap := 0; map_smul_left' a _ _ := (smul_zero a).symm; leibniz' _ _ _ := by simp
@[simp] theorem heisenberg3FlatConn_apply (u v : Heisenberg3) : heisenberg3FlatConn u v = 0 := rfl

/-- The flat zero connection is a Tanaka–Webster connection for `heisenberg3Pseudohermitian`. -/
theorem isWebsterConnection_heisenberg3FlatConn :
    heisenberg3Pseudohermitian.IsWebsterConnection heisenberg3FlatConn where
  covDeriv_ζ _ := rfl; covDeriv_J _ _ := (map_zero _).symm; covDeriv_θ _ _ := rfl
  covDeriv_g _ _ _ := by simp
  torsion_horiz _ _ _ _ := by
    ext <;> simp [torsion_apply, Pseudohermitian.Ω_apply, Heisenberg3.e2]; ring
  torsion_ζ_horiz _ _ := by simp [torsion_apply, Heisenberg3.e2]
  torsion_ζ_symm _ _ _ _ := by simp [torsion_apply, Heisenberg3.e2]
  torsion_ζ_antiJ _ _ _ _ := by simp [torsion_apply, Heisenberg3.e2]

theorem isFlat_heisenberg3FlatConn : heisenberg3FlatConn.IsFlat := fun _ _ ↦ by
  ext v <;> simp [Connection.curvatureEnd_apply]

theorem scal_heisenberg3FlatConn : heisenberg3Frame.scal heisenberg3FlatConn = 0 := by
  simp [Pseudohermitian.AdaptedFrame.scal, Pseudohermitian.AdaptedFrame.ricci,
    Pseudohermitian.AdaptedFrame.horizTrace, Pseudohermitian.curv]

/-- Riemannian scalar curvature of `Heisenberg3` (`n = 1`) is `-2` (`Scal^g = Scal^{cr} - 2n`). -/
theorem fullScal_leviCivitaConn_heisenberg3FlatConn :
    heisenberg3Frame.fullScal (heisenberg3Pseudohermitian.leviCivitaConn heisenberg3FlatConn) =
      -2 := by
  have htor : ∀ X : Heisenberg3, heisenberg3Pseudohermitian.θ X = 0 →
      torsion heisenberg3FlatConn heisenberg3Pseudohermitian.ζ X = 0 := fun _ _ ↦ by
    ext <;> simp [torsion_apply, Heisenberg3.e2]
  rw [isWebsterConnection_heisenberg3FlatConn.fullScal_leviCivitaConn htor heisenberg3Frame,
    scal_heisenberg3FlatConn]
  norm_num

/-- Non-Webster connection on `Heisenberg3` shifted by `Φ u v = θ(u) • v`. -/
def heisenberg3NonWebsterConn : Connection ℝ ℝ Heisenberg3 Heisenberg3 :=
  (heisenberg3Pseudohermitian.θ.smulRight (LinearMap.id : Module.End ℝ Heisenberg3)) +ᵥ
    heisenberg3FlatConn

/-- `heisenberg3NonWebsterConn` fails `IsWebsterConnection` because `∇_ζ ζ = ζ ≠ 0`. -/
theorem not_isWebsterConnection_heisenberg3NonWebsterConn :
    ¬ heisenberg3Pseudohermitian.IsWebsterConnection heisenberg3NonWebsterConn := fun h ↦ by
  have h0 := h.covDeriv_ζ Heisenberg3.e2
  have h1 : heisenberg3NonWebsterConn Heisenberg3.e2 Heisenberg3.e2 = Heisenberg3.e2 := by
    ext <;> simp [heisenberg3NonWebsterConn, Heisenberg3.e2]
  rw [heisenberg3Pseudohermitian_ζ, h1] at h0; exact one_ne_zero (congrArg Heisenberg3.t h0)

/-- Non-vacuity and non-tautology witness on `[Nontrivial]` `Heisenberg3`. -/
theorem exists_isWebsterConnection_and_not_isWebsterConnection :
    (∃ conn : Connection ℝ ℝ Heisenberg3 Heisenberg3,
      heisenberg3Pseudohermitian.IsWebsterConnection conn) ∧
    (∃ conn' : Connection ℝ ℝ Heisenberg3 Heisenberg3,
      ¬ heisenberg3Pseudohermitian.IsWebsterConnection conn') :=
  ⟨⟨heisenberg3FlatConn, isWebsterConnection_heisenberg3FlatConn⟩,
   ⟨heisenberg3NonWebsterConn, not_isWebsterConnection_heisenberg3NonWebsterConn⟩⟩

end Witnesses

end TauCeti
