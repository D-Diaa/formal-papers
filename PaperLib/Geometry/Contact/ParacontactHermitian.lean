module

public import PaperLib.Algebra.LieRinehartAlgebra.DeRham
public import PaperLib.Geometry.Contact.Paracontact

/-!
# Paracontact Hermitian Structures on Lie–Rinehart Algebras

This module develops paracontact Hermitian structures `(η, ξ, I, g)` on a Lie–Rinehart pair
`(A, L)` (`CommRing A`, `LieRing L`, `Module A L`, `LieRingModule L A`) in the Zamkovoy
normalization (`η ξ = -1`, `g ξ ξ = -1`, `dη = 2 ω`):

1. **Core structure & Cartan calculus**: `TauCeti.ParacontactHermitian`, horizontal projection
   `horizProj`, fundamental `2`-form `ω`, Cartan exterior derivative `extDerivEta`, `A`-bilinearity
   under `LieRinehartRing`, bundled `2`-form `extDerivEtaAlt`, and equality with
   `LieRinehartAlgebra.deRhamDeriv`.
2. **Bridge to `TauCeti.ParacontactStructure`**: `toParacontactStructure` (`η ↦ -η`),
   compatibility equivalence with `2 • ω`, and `associatedMetric (2 • ω) (-1) = g`.
3. **Eigenspaces, Nijenhuis tensors, integrability, and para-Sasakian normality**: `kerEta`,
   `plusEigen`, `minusEigen`, `nijenhuis`, `nijenhuisEnd`, `A`-bilinearity of `nijenhuisEnd` on
   `L` and of `nijenhuis` on `ker η`, `IsIntegrable` with equivalences `isIntegrable_iff_nijenhuis`
   and `isIntegrable_iff_nijenhuis_eq_zero`, and `IsParaSasakian`.
4. **Adapted orthonormal horizontal frames (`AdaptedFrame`)**: metric/symplectic traces
   (`horizTrace`, `horizSympTrace`), horizontal gradients (`horizGrad`, `gradOfFn`), squared norm
   `horizNormSq`, nondegeneracy of `g` and `ω`, basis invariance across arbitrary frames
   `AdaptedFrame S n` and `AdaptedFrame S m`, and automatic `3`-dimensional integrability (`n = 1`).
5. **Nontrivial separation witnesses over `ℝ`**:
   - `UnimodularParacontactAlgebra κ`: `1`-parameter family of `3`-dimensional Lie algebras
     (`κ = 0` hyperbolic Heisenberg, `κ ≠ 0` `sl₂`-type), always integrable (`n = 1`) and
     para-Sasakian iff `κ = 0`;
   - `NilpotentParacontactAlgebra`: `5`-dimensional `3`-step nilpotent Lie algebra (`n = 2`),
     not formally integrable.

## Main declarations

- `TauCeti.ParacontactHermitian`, `horizProj`, `ω`, `extDerivEta`, `extDerivEtaBilin`,
  `extDerivEtaAlt`, `etaForm`, `deRhamDeriv_one_η_eq_extDerivEta`
- `TauCeti.ParacontactHermitian.toParacontactStructure`,
  `compatible_toParacontactStructure_iff`, `associatedMetric_toParacontactStructure`
- `TauCeti.ParacontactHermitian.kerEta`, `plusEigen`, `minusEigen`,
  `disjoint_plusEigen_minusEigen`, `plusEigen_sup_minusEigen`, `nijenhuis`, `nijenhuisEnd`,
  `η_lie_I_add_lie_I`, `IsIntegrable`, `isIntegrable_iff_nijenhuis`,
  `isIntegrable_iff_nijenhuis_eq_zero`, `IsParaSasakian`, `IsParaSasakian.isIntegrable`
- `TauCeti.ParacontactHermitian.AdaptedFrame`, `decomp`, `horizTrace`, `horizSympTrace`,
  `horizGrad`, `gradOfFn`, `horizNormSq`, `nondegenerate_g`, `nondegenerate_ω_restrict`,
  `horizGrad_eq`, `horizNormSq_eq`, `horizTrace_eq`, `horizSympTrace_eq`, `isIntegrable_one`
- `TauCeti.UnimodularParacontactAlgebra`, `TauCeti.NilpotentParacontactAlgebra`,
  `exists_paracontactHermitian_paraSasakian`,
  `exists_paracontactHermitian_integrable_not_paraSasakian`,
  `exists_paracontactHermitian_not_integrable`
-/

@[expose] public section

open scoped BigOperators

namespace TauCeti

/-! ### Paracontact Hermitian structures over a Lie–Rinehart pair -/

/-- A paracontact Hermitian structure `(η, ξ, I, g)` on a Lie–Rinehart pair `(A, L)` in the
Zamkovoy normalization: `η ξ = -1`, `I ξ = 0`,
`I (I v) = v + η v • ξ`, symmetric `A`-bilinear metric `g` with `g v ξ = η v` and
`g (I u) (I v) = -g u v - η u * η v`, and `⁅u, η v⁆ - ⁅v, η u⁆ - η ⁅u, v⁆ = 2 * g (I u) v`.
The axiom `I_ξ` is included explicitly to support arbitrary commutative rings `A` with zero
divisors (such as `C^∞(M)`). -/
structure ParacontactHermitian (A L : Type*) [CommRing A] [LieRing L] [Module A L]
    [LieRingModule L A] where
  /-- The contact `1`-form `η`. -/
  η : L →ₗ[A] A
  /-- The characteristic (Reeb) vector field `ξ`. -/
  ξ : L
  /-- The paracomplex endomorphism `I`. -/
  I : L →ₗ[A] L
  /-- The symmetric `A`-bilinear pseudo-Riemannian metric `g`. -/
  g : LinearMap.BilinForm A L
  /-- Reeb normalization `η(ξ) = -1`. -/
  η_ξ : η ξ = -1
  /-- Annihilation of the Reeb vector field `I(ξ) = 0`. -/
  I_ξ : I ξ = 0
  /-- Almost paracontact identity `I (I v) = v + η(v) • ξ`. -/
  I_apply_I : ∀ v : L, I (I v) = v + η v • ξ
  /-- Symmetry of the metric `g(u, v) = g(v, u)`. -/
  g_symm : ∀ u v : L, g u v = g v u
  /-- Duality `g(v, ξ) = η(v)` of the Reeb vector field and contact form. -/
  g_ξ : ∀ v : L, g v ξ = η v
  /-- Metric compatibility `g(I u, I v) = -g(u, v) - η(u) * η(v)`. -/
  g_I_I : ∀ u v : L, g (I u) (I v) = -g u v - η u * η v
  /-- Cartan contact condition `dη(u, v) = 2 * g(I u, v)`. -/
  dη_eq : ∀ u v : L, ⁅u, η v⁆ - ⁅v, η u⁆ - η ⁅u, v⁆ = 2 * g (I u) v

namespace ParacontactHermitian

section Basic

variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]

/-- Two paracontact Hermitian structures with the same `(η, ξ, I, g)` are equal. -/
@[ext] theorem ext {S₁ S₂ : ParacontactHermitian A L}
    (hη : ∀ v, S₁.η v = S₂.η v) (hξ : S₁.ξ = S₂.ξ)
    (hI : ∀ v, S₁.I v = S₂.I v) (hg : ∀ u v, S₁.g u v = S₂.g u v) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨LinearMap.ext hη, hξ, LinearMap.ext hI, LinearMap.ext fun u ↦ LinearMap.ext (hg u)⟩

attribute [simp, grind =] ParacontactHermitian.η_ξ ParacontactHermitian.I_ξ
  ParacontactHermitian.I_apply_I ParacontactHermitian.g_ξ

/-- The metric `g` is symmetric as a `LinearMap.BilinForm`. -/
theorem isSymm_g (S : ParacontactHermitian A L) : S.g.IsSymm := ⟨S.g_symm⟩

/-- Over a nontrivial ring `A`, the Reeb vector field `ξ` is nonzero. -/
theorem ξ_ne_zero [Nontrivial A] (S : ParacontactHermitian A L) : S.ξ ≠ 0 := by
  intro h; exact one_ne_zero <| neg_eq_zero.mp (by simpa [h] using S.η_ξ.symm : (-1 : A) = 0)

/-- Over a nontrivial ring `A`, the contact form `η` is nonzero. -/
theorem η_ne_zero [Nontrivial A] (S : ParacontactHermitian A L) : S.η ≠ 0 := by
  intro h; exact one_ne_zero <| neg_eq_zero.mp (by simpa [h] using S.η_ξ.symm : (-1 : A) = 0)

/-- Applying `I` three times recovers `I`: `I (I (I v)) = I v`. -/
@[grind =] theorem I_apply_I_I (S : ParacontactHermitian A L) (v : L) :
    S.I (S.I (S.I v)) = S.I v := by
  rw [S.I_apply_I v, map_add, map_smul, S.I_ξ, smul_zero, add_zero]

/-- The contact form `η` vanishes on the image of `I`: `η (I v) = 0`. -/
@[simp, grind =] theorem η_I (S : ParacontactHermitian A L) (v : L) : S.η (S.I v) = 0 := by
  have h1 : S.I v + S.η (S.I v) • S.ξ = S.I v := by
    rw [← S.I_apply_I (S.I v), S.I_apply_I_I v]
  have h2 : S.η (S.I v) • S.ξ = 0 := by
    simpa only [add_sub_cancel_left, sub_self] using congrArg (fun x ↦ x - S.I v) h1
  have h3 := congrArg S.η h2
  rw [map_smul, S.η_ξ, smul_eq_mul, mul_neg, mul_one, map_zero, neg_eq_zero] at h3
  exact h3

@[grind =] theorem g_ξ_ξ (S : ParacontactHermitian A L) : S.g S.ξ S.ξ = -1 := by
  rw [S.g_ξ, S.η_ξ]

@[simp, grind =] theorem g_ξ_left (S : ParacontactHermitian A L) (v : L) : S.g S.ξ v = S.η v := by
  rw [S.g_symm, S.g_ξ]

@[grind =] theorem g_I_ξ (S : ParacontactHermitian A L) (u : L) : S.g (S.I u) S.ξ = 0 := by
  rw [S.g_ξ, S.η_I]

@[grind =] theorem g_ξ_I (S : ParacontactHermitian A L) (v : L) : S.g S.ξ (S.I v) = 0 := by
  rw [S.g_ξ_left, S.η_I]

/-- Metric compatibility on horizontal vectors: `g (I u) (I v) = -g u v`. -/
theorem g_I_I_of_ker (S : ParacontactHermitian A L) {u v : L}
    (hu : S.η u = 0) (hv : S.η v = 0) : S.g (S.I u) (S.I v) = -S.g u v := by
  rw [S.g_I_I, hu, hv, mul_zero, sub_zero]

/-! #### Horizontal projection -/

/-- The horizontal projection `horizProj v = v + η(v) • ξ` (`= I (I v)`) onto `ker η`. -/
def horizProj (S : ParacontactHermitian A L) : L →ₗ[A] L := S.I ∘ₗ S.I

theorem horizProj_def (S : ParacontactHermitian A L) : S.horizProj = S.I ∘ₗ S.I := rfl

theorem horizProj_eq_I_I (S : ParacontactHermitian A L) (v : L) :
    S.horizProj v = S.I (S.I v) := rfl

@[grind =] theorem horizProj_apply (S : ParacontactHermitian A L) (v : L) :
    S.horizProj v = v + S.η v • S.ξ := S.I_apply_I v

@[simp, grind =] theorem η_horizProj (S : ParacontactHermitian A L) (v : L) :
    S.η (S.horizProj v) = 0 := by rw [horizProj_eq_I_I, S.η_I]

@[simp, grind =] theorem horizProj_ξ (S : ParacontactHermitian A L) :
    S.horizProj S.ξ = 0 := by rw [horizProj_eq_I_I, S.I_ξ, map_zero]

@[simp, grind =] theorem horizProj_I (S : ParacontactHermitian A L) (v : L) :
    S.horizProj (S.I v) = S.I v := S.I_apply_I_I v

@[simp, grind =] theorem I_horizProj (S : ParacontactHermitian A L) (v : L) :
    S.I (S.horizProj v) = S.I v := S.I_apply_I_I v

@[simp, grind =] theorem horizProj_horizProj (S : ParacontactHermitian A L) (v : L) :
    S.horizProj (S.horizProj v) = S.horizProj v := by
  rw [horizProj_apply, S.η_horizProj, zero_smul, add_zero]

/-- Decomposition `v = horizProj v - η v • ξ`. -/
theorem eq_horizProj_sub_η_smul_ξ (S : ParacontactHermitian A L) (v : L) :
    v = S.horizProj v - S.η v • S.ξ := by rw [horizProj_apply, add_sub_cancel_right]

theorem horizProj_eq_self_iff (S : ParacontactHermitian A L) {v : L} :
    S.horizProj v = v ↔ S.η v = 0 :=
  ⟨fun h ↦ h ▸ S.η_horizProj v, fun h ↦ by rw [horizProj_apply, h, zero_smul, add_zero]⟩

theorem g_horizProj_left (S : ParacontactHermitian A L) (u v : L) :
    S.g (S.horizProj u) v = S.g u v + S.η u * S.η v := by
  rw [horizProj_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, S.g_ξ_left,
    smul_eq_mul]

theorem g_horizProj_right (S : ParacontactHermitian A L) (u v : L) :
    S.g u (S.horizProj v) = S.g u v + S.η u * S.η v := by
  rw [S.g_symm, S.g_horizProj_left, S.g_symm, mul_comm]

theorem g_horizProj_horizProj (S : ParacontactHermitian A L) (u v : L) :
    S.g (S.horizProj u) (S.horizProj v) = S.g u v + S.η u * S.η v := by
  rw [S.g_horizProj_left, S.η_horizProj, mul_zero, add_zero, S.g_horizProj_right]

@[simp, grind =] theorem g_horizProj_I (S : ParacontactHermitian A L) (u v : L) :
    S.g (S.horizProj u) (S.I v) = S.g u (S.I v) := by
  rw [S.g_horizProj_left, S.η_I, mul_zero, add_zero]

/-! #### Fundamental `2`-form `ω` -/

/-- The fundamental bilinear `2`-form `ω(u, v) = g(I u, v)`. -/
def ω (S : ParacontactHermitian A L) : LinearMap.BilinForm A L := S.g ∘ₗ S.I

theorem ω_def (S : ParacontactHermitian A L) : S.ω = S.g ∘ₗ S.I := rfl

@[grind =] theorem ω_apply (S : ParacontactHermitian A L) (u v : L) :
    S.ω u v = S.g (S.I u) v := rfl

@[simp, grind =] theorem ω_ξ_left (S : ParacontactHermitian A L) (v : L) :
    S.ω S.ξ v = 0 := by rw [ω_apply, S.I_ξ, map_zero, LinearMap.zero_apply]

@[simp, grind =] theorem ω_ξ_right (S : ParacontactHermitian A L) (u : L) :
    S.ω u S.ξ = 0 := S.g_I_ξ u

@[simp, grind =] theorem ω_I_left (S : ParacontactHermitian A L) (u v : L) :
    S.ω (S.I u) v = S.g u v + S.η u * S.η v := by
  rw [ω_apply, ← horizProj_eq_I_I, S.g_horizProj_left]

@[simp, grind =] theorem ω_I_right (S : ParacontactHermitian A L) (u v : L) :
    S.ω u (S.I v) = -S.g u v - S.η u * S.η v := S.g_I_I u v

/-- Skew-symmetry of the fundamental `2`-form over any commutative ring: `ω u v = -ω v u`. -/
theorem ω_skew (S : ParacontactHermitian A L) (u v : L) : S.ω u v = -S.ω v u := by
  have h := S.g_I_I (S.I u) v
  rw [← horizProj_eq_I_I, S.g_horizProj_I, S.η_I, zero_mul, sub_zero, S.g_symm u (S.I v)] at h
  change S.ω v u = -S.ω u v at h
  calc S.ω u v = -(-S.ω u v) := (neg_neg _).symm
    _ = -S.ω v u := congrArg Neg.neg h.symm

@[grind =] theorem ω_I_I (S : ParacontactHermitian A L) (u v : L) :
    S.ω (S.I u) (S.I v) = -S.ω u v := by
  rw [ω_apply, ← horizProj_eq_I_I, S.g_horizProj_I, S.g_symm u (S.I v)]; exact S.ω_skew v u

@[simp, grind =] theorem two_mul_ω_self (S : ParacontactHermitian A L) (u : L) :
    2 * S.ω u u = 0 := by
  have h := S.dη_eq u u; rw [lie_self, map_zero, sub_self, sub_zero] at h; exact h.symm

@[simp, grind =] theorem ω_self [Invertible (2 : A)] (S : ParacontactHermitian A L) (u : L) :
    S.ω u u = 0 := by
  have h := congrArg (fun x : A ↦ ⅟(2 : A) * x) (S.two_mul_ω_self u)
  rwa [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h

/-- When `2` is invertible in `A`, `ω` is alternating (`LinearMap.BilinForm.IsAlt`). -/
theorem isAlt_ω [Invertible (2 : A)] (S : ParacontactHermitian A L) : S.ω.IsAlt := S.ω_self

/-! #### Exterior derivative `extDerivEta` and Cartan formula -/

/-- The Cartan exterior derivative `extDerivEta u v = ⁅u, η v⁆ - ⁅v, η u⁆ - η ⁅u, v⁆`. -/
def extDerivEta (S : ParacontactHermitian A L) (u v : L) : A :=
  ⁅u, S.η v⁆ - ⁅v, S.η u⁆ - S.η ⁅u, v⁆

theorem extDerivEta_def (S : ParacontactHermitian A L) (u v : L) :
    S.extDerivEta u v = ⁅u, S.η v⁆ - ⁅v, S.η u⁆ - S.η ⁅u, v⁆ := rfl

/-- Fundamental contact identity `dη(u, v) = 2 * ω(u, v)`. -/
theorem extDerivEta_eq_two_mul_ω (S : ParacontactHermitian A L) (u v : L) :
    S.extDerivEta u v = 2 * S.ω u v := S.dη_eq u v

@[simp, grind =] theorem extDerivEta_self (S : ParacontactHermitian A L) (u : L) :
    S.extDerivEta u u = 0 := by rw [extDerivEta_def, lie_self, map_zero, sub_self, sub_zero]

theorem extDerivEta_skew (S : ParacontactHermitian A L) (u v : L) :
    S.extDerivEta u v = -S.extDerivEta v u := by
  rw [extDerivEta_def, extDerivEta_def, ← lie_skew v u, map_neg]; ring

@[simp, grind =] theorem extDerivEta_ξ_left (S : ParacontactHermitian A L) (v : L) :
    S.extDerivEta S.ξ v = 0 := by rw [extDerivEta_eq_two_mul_ω, S.ω_ξ_left, mul_zero]

@[simp, grind =] theorem extDerivEta_ξ_right (S : ParacontactHermitian A L) (u : L) :
    S.extDerivEta u S.ξ = 0 := by rw [extDerivEta_eq_two_mul_ω, S.ω_ξ_right, mul_zero]

theorem η_lie_ξ (S : ParacontactHermitian A L) (v : L) :
    S.η ⁅S.ξ, v⁆ = ⁅S.ξ, S.η v⁆ - ⁅v, (-1 : A)⁆ := by
  have h := S.extDerivEta_ξ_left v; rw [extDerivEta_def, S.η_ξ] at h
  exact (sub_eq_zero.mp h).symm

theorem extDerivEta_of_ker (S : ParacontactHermitian A L) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) : S.extDerivEta X Y = -S.η ⁅X, Y⁆ := by
  rw [extDerivEta_def, hX, hY, lie_zero, lie_zero, sub_self, zero_sub]

/-- On horizontal vectors `X, Y ∈ ker η`, `-η ⁅X, Y⁆ = 2 * ω X Y`. -/
theorem neg_η_lie_of_ker (S : ParacontactHermitian A L) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) : -S.η ⁅X, Y⁆ = 2 * S.ω X Y := by
  rw [← S.extDerivEta_of_ker hX hY, S.extDerivEta_eq_two_mul_ω]

/-- On horizontal vectors `X, Y ∈ ker η`, `η (⁅I X, Y⁆ + ⁅X, I Y⁆) = 0` holds unconditionally
from metric compatibility `dη = 2 * ω` and `g(I X, I Y) = -g(X, Y)`. -/
theorem η_lie_I_add_lie_I (S : ParacontactHermitian A L) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) : S.η (⁅S.I X, Y⁆ + ⁅X, S.I Y⁆) = 0 := by
  have h1 := S.neg_η_lie_of_ker (S.η_I X) hY
  have h2 := S.neg_η_lie_of_ker hX (S.η_I Y)
  have hsum : -(S.η ⁅S.I X, Y⁆ + S.η ⁅X, S.I Y⁆) = 0 := by
    calc -(S.η ⁅S.I X, Y⁆ + S.η ⁅X, S.I Y⁆)
        = (-S.η ⁅S.I X, Y⁆) + (-S.η ⁅X, S.I Y⁆) := by ring
      _ = 2 * S.ω (S.I X) Y + 2 * S.ω X (S.I Y) := by rw [h1, h2]
      _ = 2 * (S.g X Y + S.η X * S.η Y) + 2 * (-S.g X Y - S.η X * S.η Y) := by
          rw [S.ω_I_left, S.ω_I_right]
      _ = 0 := by ring
  rw [map_add]; exact neg_eq_zero.mp hsum

/-- The exterior derivative `dη` bundled as an `A`-bilinear form `2 • ω`. -/
def extDerivEtaBilin (S : ParacontactHermitian A L) : LinearMap.BilinForm A L := (2 : A) • S.ω

theorem extDerivEtaBilin_def (S : ParacontactHermitian A L) :
    S.extDerivEtaBilin = (2 : A) • S.ω := rfl

@[simp, grind =] theorem extDerivEtaBilin_apply (S : ParacontactHermitian A L) (u v : L) :
    S.extDerivEtaBilin u v = S.extDerivEta u v := (S.extDerivEta_eq_two_mul_ω u v).symm

/-- `extDerivEtaBilin` is unconditionally alternating over any commutative ring `A`. -/
theorem isAlt_extDerivEtaBilin (S : ParacontactHermitian A L) : S.extDerivEtaBilin.IsAlt :=
  fun u ↦ by rw [extDerivEtaBilin_apply, S.extDerivEta_self]

/-- The exterior derivative `dη` bundled as an alternating `2`-form `L [⋀^Fin 2]→ₗ[A] A`. -/
def extDerivEtaAlt (S : ParacontactHermitian A L) : L [⋀^Fin 2]→ₗ[A] A :=
  AlternatingMap.uncurryLeft
    { toFun := fun u ↦ AlternatingMap.ofSubsingleton A L A (0 : Fin 1) (S.extDerivEtaBilin u)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    fun u ↦ by ext; exact S.isAlt_extDerivEtaBilin u

@[simp, grind =] theorem extDerivEtaAlt_apply (S : ParacontactHermitian A L) (v : Fin 2 → L) :
    S.extDerivEtaAlt v = S.extDerivEta (v 0) (v 1) := by
  rw [extDerivEtaAlt, AlternatingMap.uncurryLeft_apply]
  exact S.extDerivEtaBilin_apply (v 0) (v 1)

/-- `A`-left-linearity of `extDerivEta` directly from the `LieRinehartRing` axioms. -/
theorem extDerivEta_smul_left [LieRinehartRing A L] (S : ParacontactHermitian A L)
    (a : A) (u v : L) : S.extDerivEta (a • u) v = a * S.extDerivEta u v := by
  rw [extDerivEta_def, extDerivEta_def, map_smul, smul_eq_mul, LieRinehartRing.lie_smul_eq_mul,
    LieRinehartRing.leibniz_mul_right, LieRinehartRing.smul_lie_left, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

/-- `A`-right-linearity of `extDerivEta` directly from the `LieRinehartRing` axioms. -/
theorem extDerivEta_smul_right [LieRinehartRing A L] (S : ParacontactHermitian A L)
    (a : A) (u v : L) : S.extDerivEta u (a • v) = a * S.extDerivEta u v := by
  rw [S.extDerivEta_skew u (a • v), S.extDerivEta_smul_left, S.extDerivEta_skew u v]; ring

@[simp, grind =] theorem η_lie_ξ_eq [LieRinehartRing A L] (S : ParacontactHermitian A L) (v : L) :
    S.η ⁅S.ξ, v⁆ = ⁅S.ξ, S.η v⁆ := by
  rw [S.η_lie_ξ, lie_neg, LieRinehartRing.lie_one_right, neg_zero, sub_zero]

theorem η_lie_ξ_of_ker [LieRinehartRing A L] (S : ParacontactHermitian A L)
    {X : L} (hX : S.η X = 0) : S.η ⁅S.ξ, X⁆ = 0 := by rw [S.η_lie_ξ_eq, hX, lie_zero]

/-- The contact `1`-form `η` viewed as a `1`-cochain `L [⋀^Fin 1]→ₗ[A] A`. -/
def etaForm (S : ParacontactHermitian A L) : L [⋀^Fin 1]→ₗ[A] A :=
  AlternatingMap.ofSubsingleton A L A (0 : Fin 1) S.η

@[simp, grind =] theorem etaForm_apply (S : ParacontactHermitian A L) (v : Fin 1 → L) :
    S.etaForm v = S.η (v 0) := rfl

/-- Over any `LieRinehartAlgebra R A L`, `extDerivEta` coincides with
`LieRinehartAlgebra.deRhamDeriv R A L A 1`. -/
theorem deRhamDeriv_one_η_eq_extDerivEta {R : Type*} [CommRing R] [Algebra R A]
    [LieAlgebra R L] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
    (S : ParacontactHermitian A L) (u v : L) :
    LieRinehartAlgebra.deRhamDeriv R A L A 1 S.etaForm ![u, v] = S.extDerivEta u v := by
  rw [LieRinehartAlgebra.deRhamDeriv_one_apply]; rfl

end Basic

/-! ### Bridge to pointwise `TauCeti.ParacontactStructure` -/

section PointwiseBridge

variable {L : Type*} [LieRing L] [Module ℝ L] [LieRingModule L ℝ]

/-- Forget the metric and bracket of a real paracontact Hermitian structure `S` to a pointwise
`TauCeti.ParacontactStructure L` via `η ↦ -η` (`(-S.η) S.ξ = 1`). -/
def toParacontactStructure (S : ParacontactHermitian ℝ L) : ParacontactStructure L where
  φ := S.I; ξ := S.ξ; η := -S.η
  η_ξ := by simp
  φ_apply_φ v := by simp [sub_eq_add_neg]

@[simp, grind =] theorem toParacontactStructure_φ (S : ParacontactHermitian ℝ L) :
    S.toParacontactStructure.φ = S.I := rfl

@[simp, grind =] theorem toParacontactStructure_ξ (S : ParacontactHermitian ℝ L) :
    S.toParacontactStructure.ξ = S.ξ := rfl

@[simp, grind =] theorem toParacontactStructure_η (S : ParacontactHermitian ℝ L) :
    S.toParacontactStructure.η = -S.η := rfl

theorem ker_toParacontactStructure_η (S : ParacontactHermitian ℝ L) :
    LinearMap.ker S.toParacontactStructure.η = LinearMap.ker S.η := by
  ext v; simp [LinearMap.mem_ker]

/-- `S.toParacontactStructure` is compatible with `S.extDerivEtaBilin` (`= 2 • ω`) iff
`S.extDerivEtaBilin` is nondegenerate on `ker η`. -/
theorem compatible_toParacontactStructure_iff (S : ParacontactHermitian ℝ L) :
    S.toParacontactStructure.Compatible S.extDerivEtaBilin ↔
      (S.extDerivEtaBilin.restrict (LinearMap.ker S.η)).Nondegenerate := by
  rw [ParacontactStructure.compatible_iff, ker_toParacontactStructure_η]
  refine ⟨fun h ↦ h.2.2, fun hnd ↦ ⟨fun v ↦ ?_, fun u v ↦ ?_, hnd⟩⟩
  · rw [toParacontactStructure_ξ, extDerivEtaBilin_apply, S.extDerivEta_ξ_left]
  · simp [extDerivEtaBilin_def, S.ω_I_I]

/-- The associated metric of `S.toParacontactStructure` with `B = 2 • ω` and `σ = -1` recovers
the paracontact metric `S.g` identically. -/
theorem associatedMetric_toParacontactStructure (S : ParacontactHermitian ℝ L) :
    S.toParacontactStructure.associatedMetric S.extDerivEtaBilin (-1) = S.g := by
  ext u v
  simp only [ParacontactStructure.associatedMetric_apply, toParacontactStructure_φ,
    toParacontactStructure_η, extDerivEtaBilin_apply, S.extDerivEta_eq_two_mul_ω,
    S.ω_I_left, LinearMap.neg_apply]; ring

end PointwiseBridge

/-! ### Horizontal distribution, eigenspaces, Nijenhuis tensors, and formal integrability -/

section Integrability

variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]

/-- The horizontal distribution `ℍ = ker η` as an `A`-submodule of `L`. -/
def kerEta (S : ParacontactHermitian A L) : Submodule A L := LinearMap.ker S.η

theorem kerEta_def (S : ParacontactHermitian A L) : S.kerEta = LinearMap.ker S.η := rfl

@[simp, grind =] theorem mem_kerEta (S : ParacontactHermitian A L) {v : L} :
    v ∈ S.kerEta ↔ S.η v = 0 := Iff.rfl

/-- The `+1`-eigenspace `ℍ⁺ = {v ∈ ker η | I v = v}` of `I` inside `ker η`. -/
def plusEigen (S : ParacontactHermitian A L) : Submodule A L where
  carrier := {v : L | S.η v = 0 ∧ S.I v = v}
  zero_mem' := ⟨map_zero S.η, map_zero S.I⟩
  add_mem' ha hb := ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2]⟩
  smul_mem' _ _ hv := ⟨by rw [map_smul, hv.1, smul_zero], by rw [map_smul, hv.2]⟩

/-- The `-1`-eigenspace `ℍ⁻ = {v ∈ ker η | I v = -v}` of `I` inside `ker η`. -/
def minusEigen (S : ParacontactHermitian A L) : Submodule A L where
  carrier := {v : L | S.η v = 0 ∧ S.I v = -v}
  zero_mem' := ⟨map_zero S.η, by rw [map_zero, neg_zero]⟩
  add_mem' ha hb := ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, neg_add]⟩
  smul_mem' _ _ hv := ⟨by rw [map_smul, hv.1, smul_zero], by rw [map_smul, hv.2, smul_neg]⟩

@[simp, grind =] theorem mem_plusEigen (S : ParacontactHermitian A L) {v : L} :
    v ∈ S.plusEigen ↔ S.η v = 0 ∧ S.I v = v := Iff.rfl

@[simp, grind =] theorem mem_minusEigen (S : ParacontactHermitian A L) {v : L} :
    v ∈ S.minusEigen ↔ S.η v = 0 ∧ S.I v = -v := Iff.rfl

theorem plusEigen_le_kerEta (S : ParacontactHermitian A L) : S.plusEigen ≤ S.kerEta :=
  fun _ hv ↦ hv.1

theorem minusEigen_le_kerEta (S : ParacontactHermitian A L) : S.minusEigen ≤ S.kerEta :=
  fun _ hv ↦ hv.1

theorem mem_plusEigen_iff_I_eq (S : ParacontactHermitian A L) {v : L} :
    v ∈ S.plusEigen ↔ S.I v = v := ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← h, S.η_I], h⟩⟩

theorem mem_minusEigen_iff_I_eq_neg (S : ParacontactHermitian A L) {v : L} :
    v ∈ S.minusEigen ↔ S.I v = -v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← neg_neg v, ← h, map_neg, S.η_I, neg_zero], h⟩⟩

theorem add_I_mem_plusEigen (S : ParacontactHermitian A L) {v : L} (hv : S.η v = 0) :
    v + S.I v ∈ S.plusEigen :=
  S.mem_plusEigen_iff_I_eq.mpr <| by rw [map_add, S.I_apply_I, hv, zero_smul, add_zero, add_comm]

theorem sub_I_mem_minusEigen (S : ParacontactHermitian A L) {v : L} (hv : S.η v = 0) :
    v - S.I v ∈ S.minusEigen :=
  S.mem_minusEigen_iff_I_eq_neg.mpr <| by
    rw [map_sub, S.I_apply_I, hv, zero_smul, add_zero]; abel

/-- When `2` is invertible in `A`, `plusEigen` and `minusEigen` are disjoint. -/
theorem disjoint_plusEigen_minusEigen [Invertible (2 : A)] (S : ParacontactHermitian A L) :
    Disjoint S.plusEigen S.minusEigen := by
  rw [disjoint_iff]; refine eq_bot_iff.mpr fun v hv ↦ ?_
  rcases Submodule.mem_inf.mp hv with ⟨hp, hm⟩
  have h2 : (2 : A) • v = 0 := by
    rw [two_smul]
    calc v + v = v + (-v) := by have hneg : v = -v := hp.2.symm.trans hm.2; nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel v
  simpa [smul_smul] using congrArg (fun x : L ↦ ⅟(2 : A) • x) h2

/-- Algebraic eigenspace decomposition `v = ⅟2 • (v + I v) + ⅟2 • (v - I v)`. -/
theorem eq_invOf_two_smul_add_I_add_sub_I [Invertible (2 : A)] (S : ParacontactHermitian A L)
    (v : L) : v = ⅟(2 : A) • (v + S.I v) + ⅟(2 : A) • (v - S.I v) := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul A v, smul_smul, invOf_mul_self, one_smul]

/-- When `2` is invertible in `A`, `ker η = plusEigen ⊔ minusEigen`. -/
theorem plusEigen_sup_minusEigen [Invertible (2 : A)] (S : ParacontactHermitian A L) :
    S.plusEigen ⊔ S.minusEigen = S.kerEta := by
  refine le_antisymm (sup_le S.plusEigen_le_kerEta S.minusEigen_le_kerEta) fun v hv ↦ ?_
  rw [S.eq_invOf_two_smul_add_I_add_sub_I v]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (S.plusEigen.smul_mem _ (S.add_I_mem_plusEigen hv)))
    (Submodule.mem_sup_right (S.minusEigen.smul_mem _ (S.sub_I_mem_minusEigen hv)))

private theorem eq_zero_of_eq_neg [Invertible (2 : A)] {x : A} (hx : x = -x) : x = 0 := by
  have h2 : (2 : A) * x = 0 := by
    calc (2 : A) * x = x + x := two_mul _
      _ = x + (-x) := by nth_rw 2 [hx]
      _ = 0 := add_neg_cancel _
  simpa [mul_assoc] using congrArg (fun y : A ↦ ⅟(2 : A) * y) h2

/-- Both eigenspaces are isotropic for `g` when `2` is invertible in `A`. -/
theorem g_eq_zero_of_mem_plusEigen [Invertible (2 : A)] (S : ParacontactHermitian A L)
    {u v : L} (hu : u ∈ S.plusEigen) (hv : v ∈ S.plusEigen) : S.g u v = 0 :=
  eq_zero_of_eq_neg <| by simpa [hu.2, hv.2] using S.g_I_I_of_ker hu.1 hv.1

theorem g_eq_zero_of_mem_minusEigen [Invertible (2 : A)] (S : ParacontactHermitian A L)
    {u v : L} (hu : u ∈ S.minusEigen) (hv : v ∈ S.minusEigen) : S.g u v = 0 :=
  eq_zero_of_eq_neg <| by simpa [hu.2, hv.2] using S.g_I_I_of_ker hu.1 hv.1

/-! #### Nijenhuis tensors -/

/-- Horizontal Nijenhuis tensor `nijenhuis X Y = ⁅I X, I Y⁆ + ⁅X, Y⁆ - I ⁅I X, Y⁆ - I ⁅X, I Y⁆`. -/
def nijenhuis (S : ParacontactHermitian A L) (X Y : L) : L :=
  ⁅S.I X, S.I Y⁆ + ⁅X, Y⁆ - S.I ⁅S.I X, Y⁆ - S.I ⁅X, S.I Y⁆

theorem nijenhuis_def (S : ParacontactHermitian A L) (X Y : L) :
    S.nijenhuis X Y = ⁅S.I X, S.I Y⁆ + ⁅X, Y⁆ - S.I ⁅S.I X, Y⁆ - S.I ⁅X, S.I Y⁆ := rfl

/-- Endomorphism Nijenhuis torsion `[I, I](X, Y) = ⁅I X, I Y⁆ + I (I ⁅X, Y⁆) - I ⁅I X, Y⁆ -
I ⁅X, I Y⁆`. -/
def nijenhuisEnd (S : ParacontactHermitian A L) (X Y : L) : L :=
  ⁅S.I X, S.I Y⁆ + S.I (S.I ⁅X, Y⁆) - S.I ⁅S.I X, Y⁆ - S.I ⁅X, S.I Y⁆

theorem nijenhuisEnd_def (S : ParacontactHermitian A L) (X Y : L) :
    S.nijenhuisEnd X Y = ⁅S.I X, S.I Y⁆ + S.I (S.I ⁅X, Y⁆) - S.I ⁅S.I X, Y⁆ - S.I ⁅X, S.I Y⁆ :=
  rfl

/-- Exact relation `nijenhuisEnd X Y = nijenhuis X Y + η ⁅X, Y⁆ • ξ`. -/
theorem nijenhuisEnd_eq_nijenhuis_add (S : ParacontactHermitian A L) (X Y : L) :
    S.nijenhuisEnd X Y = S.nijenhuis X Y + S.η ⁅X, Y⁆ • S.ξ := by
  rw [nijenhuisEnd_def, nijenhuis_def, S.I_apply_I]; abel

/-- On horizontal vectors `X, Y ∈ ker η`, `nijenhuisEnd X Y + dη(X, Y) • ξ = nijenhuis X Y`. -/
theorem nijenhuisEnd_add_extDerivEta_smul_ξ (S : ParacontactHermitian A L) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) :
    S.nijenhuisEnd X Y + S.extDerivEta X Y • S.ξ = S.nijenhuis X Y := by
  rw [S.nijenhuisEnd_eq_nijenhuis_add, S.extDerivEta_of_ker hX hY, neg_smul, add_assoc,
    add_neg_cancel, add_zero]

@[simp, grind =] theorem nijenhuis_self (S : ParacontactHermitian A L) (X : L) :
    S.nijenhuis X X = 0 := by
  rw [nijenhuis_def, lie_self, lie_self, ← lie_skew (S.I X) X, map_neg]; abel

theorem nijenhuis_skew (S : ParacontactHermitian A L) (X Y : L) :
    S.nijenhuis Y X = -S.nijenhuis X Y := by
  rw [nijenhuis_def, nijenhuis_def, ← lie_skew (S.I X) (S.I Y), ← lie_skew X Y,
    ← lie_skew (S.I X) Y, ← lie_skew X (S.I Y), map_neg, map_neg]; abel

theorem nijenhuis_add_left (S : ParacontactHermitian A L) (X₁ X₂ Y : L) :
    S.nijenhuis (X₁ + X₂) Y = S.nijenhuis X₁ Y + S.nijenhuis X₂ Y := by
  simp only [nijenhuis_def, map_add, add_lie]; abel

theorem nijenhuis_add_right (S : ParacontactHermitian A L) (X Y₁ Y₂ : L) :
    S.nijenhuis X (Y₁ + Y₂) = S.nijenhuis X Y₁ + S.nijenhuis X Y₂ := by
  simp only [nijenhuis_def, map_add, lie_add]; abel

@[simp, grind =] theorem nijenhuisEnd_self (S : ParacontactHermitian A L) (X : L) :
    S.nijenhuisEnd X X = 0 := by
  rw [S.nijenhuisEnd_eq_nijenhuis_add, S.nijenhuis_self, lie_self, map_zero, zero_smul, add_zero]

theorem nijenhuisEnd_skew (S : ParacontactHermitian A L) (X Y : L) :
    S.nijenhuisEnd Y X = -S.nijenhuisEnd X Y := by
  rw [S.nijenhuisEnd_eq_nijenhuis_add, S.nijenhuisEnd_eq_nijenhuis_add, S.nijenhuis_skew,
    ← lie_skew X Y, map_neg, neg_smul]; abel

theorem nijenhuisEnd_add_left (S : ParacontactHermitian A L) (X₁ X₂ Y : L) :
    S.nijenhuisEnd (X₁ + X₂) Y = S.nijenhuisEnd X₁ Y + S.nijenhuisEnd X₂ Y := by
  simp only [nijenhuisEnd_def, map_add, add_lie]; abel

theorem nijenhuisEnd_add_right (S : ParacontactHermitian A L) (X Y₁ Y₂ : L) :
    S.nijenhuisEnd X (Y₁ + Y₂) = S.nijenhuisEnd X Y₁ + S.nijenhuisEnd X Y₂ := by
  simp only [nijenhuisEnd_def, map_add, lie_add]; abel

/-- In any `LieRinehartRing A L`, `nijenhuis (a • X) Y = a • nijenhuis X Y + (⁅Y, a⁆ * η X) • ξ`. -/
theorem nijenhuis_smul_left [LieRinehartRing A L] (S : ParacontactHermitian A L)
    (a : A) (X Y : L) :
    S.nijenhuis (a • X) Y = a • S.nijenhuis X Y + (⁅Y, a⁆ * S.η X) • S.ξ := by
  simp only [nijenhuis_def, map_smul, LieRinehartRing.smul_lie_left, map_sub, S.I_apply_I,
    smul_add, smul_sub, smul_smul]; abel

theorem nijenhuis_smul_left_of_ker [LieRinehartRing A L] (S : ParacontactHermitian A L)
    (a : A) {X : L} (hX : S.η X = 0) (Y : L) :
    S.nijenhuis (a • X) Y = a • S.nijenhuis X Y := by
  rw [S.nijenhuis_smul_left, hX, mul_zero, zero_smul, add_zero]

theorem nijenhuis_smul_right_of_ker [LieRinehartRing A L] (S : ParacontactHermitian A L)
    (a : A) (X : L) {Y : L} (hY : S.η Y = 0) :
    S.nijenhuis X (a • Y) = a • S.nijenhuis X Y := by
  have h := S.nijenhuis_smul_left_of_ker a hY X
  rw [S.nijenhuis_skew X (a • Y), S.nijenhuis_skew X Y, smul_neg] at h
  exact neg_inj.mp h

/-- `nijenhuisEnd` is unconditionally `A`-linear in both slots on all of `L`. -/
theorem nijenhuisEnd_smul_left [LieRinehartRing A L] (S : ParacontactHermitian A L)
    (a : A) (X Y : L) : S.nijenhuisEnd (a • X) Y = a • S.nijenhuisEnd X Y := by
  rw [S.nijenhuisEnd_eq_nijenhuis_add, S.nijenhuisEnd_eq_nijenhuis_add, S.nijenhuis_smul_left,
    LieRinehartRing.smul_lie_left, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    sub_smul, smul_add, smul_smul]; abel

theorem nijenhuisEnd_smul_right [LieRinehartRing A L] (S : ParacontactHermitian A L)
    (a : A) (X Y : L) : S.nijenhuisEnd X (a • Y) = a • S.nijenhuisEnd X Y := by
  have h := S.nijenhuisEnd_smul_left a Y X
  rw [S.nijenhuisEnd_skew X (a • Y), S.nijenhuisEnd_skew X Y, smul_neg] at h
  exact neg_inj.mp h

/-- For horizontal vectors `X, Y ∈ ker η`, `nijenhuis X Y` is automatically horizontal. -/
theorem η_nijenhuis_of_ker (S : ParacontactHermitian A L) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) : S.η (S.nijenhuis X Y) = 0 := by
  rw [nijenhuis_def, map_sub, map_sub, map_add, S.η_I, S.η_I, sub_zero, sub_zero]
  have h1 := S.neg_η_lie_of_ker (S.η_I X) (S.η_I Y)
  have h2 := S.neg_η_lie_of_ker hX hY
  rw [S.ω_I_I, mul_neg] at h1
  have hsum : -(S.η ⁅S.I X, S.I Y⁆ + S.η ⁅X, Y⁆) = 0 := by
    calc -(S.η ⁅S.I X, S.I Y⁆ + S.η ⁅X, Y⁆)
        = (-S.η ⁅S.I X, S.I Y⁆) + (-S.η ⁅X, Y⁆) := by ring
      _ = -(2 * S.ω X Y) + 2 * S.ω X Y := by rw [h1, h2]
      _ = 0 := neg_add_cancel _
  exact neg_eq_zero.mp hsum

theorem nijenhuisEnd_ξ_left (S : ParacontactHermitian A L) (v : L) :
    S.nijenhuisEnd S.ξ v = S.horizProj ⁅S.ξ, v⁆ - S.I ⁅S.ξ, S.I v⁆ := by
  rw [nijenhuisEnd_def, S.I_ξ, zero_lie, zero_lie, map_zero, zero_add, sub_zero,
    ← horizProj_eq_I_I]

/-! #### Formal integrability and para-Sasakian normality -/

/-- A paracontact Hermitian structure is formally integrable if the `+1` and `-1` eigenspaces of
`I` inside `ker η` are each closed under the Lie bracket. -/
def IsIntegrable (S : ParacontactHermitian A L) : Prop :=
  (∀ X ∈ S.plusEigen, ∀ Y ∈ S.plusEigen, ⁅X, Y⁆ ∈ S.plusEigen) ∧
    (∀ X ∈ S.minusEigen, ∀ Y ∈ S.minusEigen, ⁅X, Y⁆ ∈ S.minusEigen)

theorem isIntegrable_def (S : ParacontactHermitian A L) :
    S.IsIntegrable ↔
      (∀ X ∈ S.plusEigen, ∀ Y ∈ S.plusEigen, ⁅X, Y⁆ ∈ S.plusEigen) ∧
        (∀ X ∈ S.minusEigen, ∀ Y ∈ S.minusEigen, ⁅X, Y⁆ ∈ S.minusEigen) := Iff.rfl

private theorem nijenhuis_of_plus_plus (S : ParacontactHermitian A L) {u v : L}
    (hu : u ∈ S.plusEigen) (hv : v ∈ S.plusEigen) :
    S.nijenhuis u v = (2 : A) • (⁅u, v⁆ - S.I ⁅u, v⁆) := by
  rw [nijenhuis_def, hu.2, hv.2, two_smul]; abel

private theorem nijenhuis_of_minus_minus (S : ParacontactHermitian A L) {u v : L}
    (hu : u ∈ S.minusEigen) (hv : v ∈ S.minusEigen) :
    S.nijenhuis u v = (2 : A) • (⁅u, v⁆ + S.I ⁅u, v⁆) := by
  simp only [nijenhuis_def, hu.2, hv.2, neg_lie, lie_neg, neg_neg, map_neg, two_smul]; abel

private theorem nijenhuis_of_plus_minus (S : ParacontactHermitian A L) {u v : L}
    (hu : u ∈ S.plusEigen) (hv : v ∈ S.minusEigen) : S.nijenhuis u v = 0 := by
  rw [nijenhuis_def, hu.2, hv.2, lie_neg, map_neg]; abel

private theorem nijenhuis_of_minus_plus (S : ParacontactHermitian A L) {u v : L}
    (hu : u ∈ S.minusEigen) (hv : v ∈ S.plusEigen) : S.nijenhuis u v = 0 := by
  rw [S.nijenhuis_skew, S.nijenhuis_of_plus_minus hv hu, neg_zero]

/-- Characterization of formal integrability via vanishing of `nijenhuis` on `ker η`. -/
theorem isIntegrable_iff_nijenhuis_eq_zero [Invertible (2 : A)] (S : ParacontactHermitian A L) :
    S.IsIntegrable ↔ ∀ X Y : L, S.η X = 0 → S.η Y = 0 → S.nijenhuis X Y = 0 := by
  refine ⟨fun ⟨hplus, hminus⟩ X Y hX hY ↦ ?_, fun hN ↦ ⟨?_, ?_⟩⟩
  · set Xp := ⅟(2 : A) • (X + S.I X); set Xm := ⅟(2 : A) • (X - S.I X)
    set Yp := ⅟(2 : A) • (Y + S.I Y); set Ym := ⅟(2 : A) • (Y - S.I Y)
    have hXp : Xp ∈ S.plusEigen := S.plusEigen.smul_mem _ (S.add_I_mem_plusEigen hX)
    have hXm : Xm ∈ S.minusEigen := S.minusEigen.smul_mem _ (S.sub_I_mem_minusEigen hX)
    have hYp : Yp ∈ S.plusEigen := S.plusEigen.smul_mem _ (S.add_I_mem_plusEigen hY)
    have hYm : Ym ∈ S.minusEigen := S.minusEigen.smul_mem _ (S.sub_I_mem_minusEigen hY)
    have hpp : S.nijenhuis Xp Yp = 0 := by
      rw [S.nijenhuis_of_plus_plus hXp hYp, (hplus Xp hXp Yp hYp).2, sub_self, smul_zero]
    have hmm : S.nijenhuis Xm Ym = 0 := by
      rw [S.nijenhuis_of_minus_minus hXm hYm, (hminus Xm hXm Ym hYm).2, add_neg_cancel, smul_zero]
    rw [S.eq_invOf_two_smul_add_I_add_sub_I X, S.eq_invOf_two_smul_add_I_add_sub_I Y,
      S.nijenhuis_add_left, S.nijenhuis_add_right, S.nijenhuis_add_right,
      hpp, hmm, S.nijenhuis_of_plus_minus hXp hYm, S.nijenhuis_of_minus_plus hXm hYp]; simp
  · intro X hX Y hY
    have h := hN X Y hX.1 hY.1; rw [S.nijenhuis_of_plus_plus hX hY] at h
    have h' : ⁅X, Y⁆ - S.I ⁅X, Y⁆ = 0 := by
      simpa [smul_smul] using congrArg (fun z : L ↦ ⅟(2 : A) • z) h
    exact S.mem_plusEigen_iff_I_eq.mpr (sub_eq_zero.mp h').symm
  · intro X hX Y hY
    have h := hN X Y hX.1 hY.1; rw [S.nijenhuis_of_minus_minus hX hY] at h
    have h' : ⁅X, Y⁆ + S.I ⁅X, Y⁆ = 0 := by
      simpa [smul_smul] using congrArg (fun z : L ↦ ⅟(2 : A) • z) h
    exact S.mem_minusEigen_iff_I_eq_neg.mpr (eq_neg_of_add_eq_zero_right h')

/-- Formal integrability is equivalent to `nijenhuis X Y = 0 ∧ η (⁅I X, Y⁆ + ⁅X, I Y⁆) = 0`
on all horizontal `X, Y ∈ ker η`. -/
theorem isIntegrable_iff_nijenhuis [Invertible (2 : A)] (S : ParacontactHermitian A L) :
    S.IsIntegrable ↔
      ∀ X Y : L, S.η X = 0 → S.η Y = 0 →
        S.nijenhuis X Y = 0 ∧ S.η (⁅S.I X, Y⁆ + ⁅X, S.I Y⁆) = 0 := by
  rw [S.isIntegrable_iff_nijenhuis_eq_zero]
  exact ⟨fun h X Y hX hY ↦ ⟨h X Y hX hY, S.η_lie_I_add_lie_I hX hY⟩,
    fun h X Y hX hY ↦ (h X Y hX hY).1⟩

/-- A paracontact Hermitian structure is *para-Sasakian* (normal) if the endomorphism Nijenhuis
torsion satisfies `nijenhuisEnd u v + extDerivEta u v • ξ = 0` for all `u, v : L`. -/
def IsParaSasakian (S : ParacontactHermitian A L) : Prop :=
  ∀ u v : L, S.nijenhuisEnd u v + S.extDerivEta u v • S.ξ = 0

theorem isParaSasakian_iff (S : ParacontactHermitian A L) :
    S.IsParaSasakian ↔ ∀ u v : L, S.nijenhuisEnd u v = -S.extDerivEta u v • S.ξ :=
  ⟨fun h u v ↦ by simpa [neg_smul] using eq_neg_of_add_eq_zero_left (h u v),
   fun h u v ↦ by rw [h u v, neg_smul, neg_add_cancel]⟩

/-- Every para-Sasakian structure is formally integrable (when `2` is invertible in `A`). -/
theorem IsParaSasakian.isIntegrable [Invertible (2 : A)] {S : ParacontactHermitian A L}
    (hS : S.IsParaSasakian) : S.IsIntegrable := by
  rw [S.isIntegrable_iff_nijenhuis_eq_zero]; intro X Y hX hY
  rw [← S.nijenhuisEnd_add_extDerivEta_smul_ξ hX hY]; exact hS X Y

/-- On a para-Sasakian structure over a `LieRinehartRing`, the Reeb flow commutes with `I`:
`⁅ξ, I v⁆ = I ⁅ξ, v⁆` for every `v : L`. -/
theorem IsParaSasakian.lie_ξ_I [LieRinehartRing A L] {S : ParacontactHermitian A L}
    (hS : S.IsParaSasakian) (v : L) : ⁅S.ξ, S.I v⁆ = S.I ⁅S.ξ, v⁆ := by
  have h1 := hS S.ξ v
  rw [S.extDerivEta_ξ_left, zero_smul, add_zero, S.nijenhuisEnd_ξ_left] at h1
  have h2 := congrArg S.I (sub_eq_zero.mp h1)
  rw [S.I_horizProj, S.I_apply_I, S.η_lie_ξ_of_ker (S.η_I v), zero_smul, add_zero] at h2
  exact h2.symm

end Integrability

/-! ### Adapted orthonormal horizontal frames (`AdaptedFrame`) -/

section AdaptedFrames

variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]

/-- An adapted orthonormal horizontal frame `{e₁, ..., eₙ, I e₁, ..., I eₙ}` of rank `2n` for a
paracontact Hermitian structure `S` (`g(eᵢ, eⱼ) = δᵢⱼ εᵢ`, `εᵢ² = 1`, `g(eᵢ, I eⱼ) = 0`). -/
structure AdaptedFrame (S : ParacontactHermitian A L) (n : ℕ) where
  /-- The horizontal basis vectors `e₁, ..., eₙ`. -/
  e : Fin n → L
  /-- The metric signs `εᵢ = g(eᵢ, eᵢ)` satisfying `εᵢ² = 1`. -/
  sign : Fin n → A
  /-- Unit involution law `sign i * sign i = 1`. -/
  sign_sq : ∀ i : Fin n, sign i * sign i = 1
  /-- Each frame vector is horizontal: `η (e i) = 0`. -/
  η_e : ∀ i : Fin n, S.η (e i) = 0
  /-- Orthonormality among the `eᵢ`: `g (e i) (e j) = if i = j then sign i else 0`. -/
  g_e_e : ∀ i j : Fin n, S.g (e i) (e j) = if i = j then sign i else 0
  /-- Orthogonality between `eᵢ` and `I eⱼ`: `g (e i) (I (e j)) = 0`. -/
  g_e_Ie : ∀ i j : Fin n, S.g (e i) (S.I (e j)) = 0
  /-- Horizontal completeness: every `horizProj v` expands in `{eᵢ, I eᵢ}`. -/
  horiz_decomp : ∀ v : L,
    S.horizProj v =
      ∑ i : Fin n, sign i • (S.g v (e i) • e i - S.g v (S.I (e i)) • S.I (e i))

namespace AdaptedFrame

variable {S : ParacontactHermitian A L} {n : ℕ}

/-- Two adapted frames of the same rank with the same basis vectors and signs are equal. -/
@[ext] theorem ext {F₁ F₂ : AdaptedFrame S n}
    (he : ∀ i, F₁.e i = F₂.e i) (hs : ∀ i, F₁.sign i = F₂.sign i) : F₁ = F₂ := by
  cases F₁; cases F₂; simp only [mk.injEq]; exact ⟨funext he, funext hs⟩

attribute [simp, grind =] AdaptedFrame.sign_sq AdaptedFrame.η_e AdaptedFrame.g_e_Ie

@[grind =] theorem η_Ie (F : AdaptedFrame S n) (i : Fin n) :
    S.η (S.I (F.e i)) = 0 := S.η_I (F.e i)

@[simp, grind =] theorem g_Ie_e (F : AdaptedFrame S n) (i j : Fin n) :
    S.g (S.I (F.e i)) (F.e j) = 0 := by rw [S.g_symm, F.g_e_Ie]

theorem g_Ie_Ie (F : AdaptedFrame S n) (i j : Fin n) :
    S.g (S.I (F.e i)) (S.I (F.e j)) = if i = j then -F.sign i else 0 := by
  rw [S.g_I_I_of_ker (F.η_e i) (F.η_e j), F.g_e_e]; split_ifs <;> simp

@[simp, grind =] theorem g_e_self (F : AdaptedFrame S n) (i : Fin n) :
    S.g (F.e i) (F.e i) = F.sign i := by simp [F.g_e_e]

@[simp, grind =] theorem g_Ie_self (F : AdaptedFrame S n) (i : Fin n) :
    S.g (S.I (F.e i)) (S.I (F.e i)) = -F.sign i := by simp [F.g_Ie_Ie]

@[simp, grind =] theorem horizProj_e (F : AdaptedFrame S n) (i : Fin n) :
    S.horizProj (F.e i) = F.e i := S.horizProj_eq_self_iff.mpr (F.η_e i)

@[grind =] theorem I_I_e (F : AdaptedFrame S n) (i : Fin n) :
    S.I (S.I (F.e i)) = F.e i := F.horizProj_e i

/-- Full frame decomposition of any vector `v : L` along `{eᵢ, I eᵢ, ξ}`. -/
theorem decomp (F : AdaptedFrame S n) (v : L) :
    v = (∑ i : Fin n, F.sign i • (S.g v (F.e i) • F.e i - S.g v (S.I (F.e i)) • S.I (F.e i))) -
      S.η v • S.ξ := by
  rw [← F.horiz_decomp v, ← S.eq_horizProj_sub_η_smul_ξ v]

/-- An adapted frame implies the metric `g` is separating (nondegenerate) on `L`. -/
theorem eq_zero_of_g_eq_zero (F : AdaptedFrame S n) {v : L} (hv : ∀ w : L, S.g v w = 0) :
    v = 0 := by
  have hη : S.η v = 0 := by rw [← S.g_ξ v, hv S.ξ]
  have hproj : S.horizProj v = 0 := by
    rw [F.horiz_decomp v]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hv (F.e i), hv (S.I (F.e i)), zero_smul, zero_smul, sub_self, smul_zero]
  rw [S.eq_horizProj_sub_η_smul_ξ v, hproj, hη, zero_smul, sub_zero]

/-- `S.g` is nondegenerate as a `LinearMap.BilinForm` whenever `S` admits an adapted frame. -/
theorem nondegenerate_g (F : AdaptedFrame S n) : S.g.Nondegenerate :=
  S.isSymm_g.isRefl.nondegenerate_iff_separatingLeft.mpr fun _ hv ↦ F.eq_zero_of_g_eq_zero hv

/-- The restriction of `ω` to `ker η` is nondegenerate whenever `S` admits an adapted frame. -/
theorem nondegenerate_ω_restrict (F : AdaptedFrame S n) :
    (S.ω.restrict (LinearMap.ker S.η)).Nondegenerate := by
  have aux : ∀ v : L, S.η v = 0 → (∀ u : L, S.η u = 0 → S.ω v u = 0) → v = 0 := by
    intro v hv h
    have hI : S.I v = 0 := F.eq_zero_of_g_eq_zero fun w ↦ by
      rw [S.eq_horizProj_sub_η_smul_ξ w, map_sub, map_smul, S.g_I_ξ, smul_zero, sub_zero]
      exact h (S.horizProj w) (S.η_horizProj w)
    calc v = S.I (S.I v) := (S.horizProj_eq_self_iff.mpr hv).symm
      _ = 0 := by rw [hI, map_zero]
  refine ⟨fun ⟨v, hv⟩ h ↦ Subtype.ext (aux v hv fun u hu ↦ h ⟨u, hu⟩),
    fun ⟨v, hv⟩ h ↦ Subtype.ext (aux v hv fun u hu ↦ ?_)⟩
  have h0 : S.ω u v = 0 := h ⟨u, hu⟩; rw [S.ω_skew, h0, neg_zero]

/-! #### Horizontal metric and symplectic traces -/

/-- Horizontal metric trace `∑ i, sign i * (B (e i) (e i) - B (I (e i)) (I (e i)))`. -/
def horizTrace (F : AdaptedFrame S n) (B : L → L → A) : A :=
  ∑ i : Fin n, F.sign i * (B (F.e i) (F.e i) - B (S.I (F.e i)) (S.I (F.e i)))

theorem horizTrace_def (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizTrace B =
      ∑ i : Fin n, F.sign i * (B (F.e i) (F.e i) - B (S.I (F.e i)) (S.I (F.e i))) := rfl

/-- Expansion of `horizTrace` as a metric-weighted sum over `{eᵢ, I eᵢ}`. -/
theorem horizTrace_eq_sum_g (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizTrace B =
      ∑ i : Fin n, S.g (F.e i) (F.e i) * B (F.e i) (F.e i) +
        ∑ i : Fin n, S.g (S.I (F.e i)) (S.I (F.e i)) * B (S.I (F.e i)) (S.I (F.e i)) := by
  rw [horizTrace_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [F.g_e_self, F.g_Ie_self]; ring

/-- Horizontal symplectic trace `∑ i, sign i * (B (e i) (I (e i)) - B (I (e i)) (e i))`. -/
def horizSympTrace (F : AdaptedFrame S n) (B : L → L → A) : A :=
  ∑ i : Fin n, F.sign i * (B (F.e i) (S.I (F.e i)) - B (S.I (F.e i)) (F.e i))

theorem horizSympTrace_def (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizSympTrace B =
      ∑ i : Fin n, F.sign i * (B (F.e i) (S.I (F.e i)) - B (S.I (F.e i)) (F.e i)) := rfl

theorem horizSympTrace_eq_horizTrace_I_right (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizSympTrace B = F.horizTrace (fun X Y ↦ B X (S.I Y)) := by
  rw [horizSympTrace_def, horizTrace_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [F.I_I_e]

theorem horizSympTrace_eq_sum_g (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizSympTrace B =
      ∑ i : Fin n, S.g (F.e i) (F.e i) * B (F.e i) (S.I (F.e i)) +
        ∑ i : Fin n,
          S.g (S.I (F.e i)) (S.I (F.e i)) * B (S.I (F.e i)) (S.I (S.I (F.e i))) := by
  rw [F.horizSympTrace_eq_horizTrace_I_right, F.horizTrace_eq_sum_g]

@[simp] theorem horizTrace_zero (F : AdaptedFrame S n) : F.horizTrace (fun _ _ ↦ 0) = 0 := by
  simp [horizTrace_def]

@[simp] theorem horizTrace_add (F : AdaptedFrame S n) (B₁ B₂ : L → L → A) :
    F.horizTrace (fun X Y ↦ B₁ X Y + B₂ X Y) = F.horizTrace B₁ + F.horizTrace B₂ := by
  rw [horizTrace_def, horizTrace_def, horizTrace_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem horizTrace_neg (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizTrace (fun X Y ↦ -B X Y) = -F.horizTrace B := by
  rw [horizTrace_def, horizTrace_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem horizTrace_sub (F : AdaptedFrame S n) (B₁ B₂ : L → L → A) :
    F.horizTrace (fun X Y ↦ B₁ X Y - B₂ X Y) = F.horizTrace B₁ - F.horizTrace B₂ := by
  rw [horizTrace_def, horizTrace_def, horizTrace_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem horizTrace_mul_left (F : AdaptedFrame S n) (c : A) (B : L → L → A) :
    F.horizTrace (fun X Y ↦ c * B X Y) = c * F.horizTrace B := by
  rw [horizTrace_def, horizTrace_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem horizTrace_swap (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizTrace (fun X Y ↦ B Y X) = F.horizTrace B := rfl

@[simp] theorem horizTrace_I_I (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizTrace (fun X Y ↦ B (S.I X) (S.I Y)) = -F.horizTrace B := by
  rw [horizTrace_def, horizTrace_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [F.I_I_e]; ring

@[simp] theorem horizSympTrace_I_I (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizSympTrace (fun X Y ↦ B (S.I X) (S.I Y)) = -F.horizSympTrace B := by
  rw [horizSympTrace_def, horizSympTrace_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [F.I_I_e]; ring

theorem horizSympTrace_swap (F : AdaptedFrame S n) (B : L → L → A) :
    F.horizSympTrace (fun X Y ↦ B Y X) = -F.horizSympTrace B := by
  rw [horizSympTrace_def, horizSympTrace_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The horizontal trace of the metric `g` equals `2 * n`. -/
@[simp] theorem horizTrace_g (F : AdaptedFrame S n) :
    F.horizTrace (fun X Y ↦ S.g X Y) = 2 * (n : A) := by
  rw [horizTrace_def]
  calc ∑ i : Fin n, F.sign i * (S.g (F.e i) (F.e i) - S.g (S.I (F.e i)) (S.I (F.e i)))
      = ∑ _i : Fin n, (2 : A) := Finset.sum_congr rfl fun i _ ↦ by
          rw [F.g_e_self, F.g_Ie_self, sub_neg_eq_add, ← two_mul, mul_left_comm, F.sign_sq,
            mul_one]
    _ = 2 * (n : A) := by simp [mul_comm]

/-- The horizontal symplectic trace of the fundamental `2`-form `ω` equals `-2 * n`. -/
@[simp] theorem horizSympTrace_ω (F : AdaptedFrame S n) :
    F.horizSympTrace (fun X Y ↦ S.ω X Y) = -2 * (n : A) := by
  rw [horizSympTrace_def]
  calc ∑ i : Fin n, F.sign i * (S.ω (F.e i) (S.I (F.e i)) - S.ω (S.I (F.e i)) (F.e i))
      = ∑ _i : Fin n, (-2 : A) := Finset.sum_congr rfl fun i _ ↦ by
          rw [S.ω_apply, S.ω_apply, F.I_I_e, F.g_Ie_self, F.g_e_self]
          calc F.sign i * (-F.sign i - F.sign i) = -2 * (F.sign i * F.sign i) := by ring
            _ = -2 := by rw [F.sign_sq, mul_one]
    _ = -2 * (n : A) := by simp [mul_comm]

theorem horizTrace_eq_zero_of_self (F : AdaptedFrame S n) {B : L → L → A}
    (hB : ∀ X, B X X = 0) : F.horizTrace B = 0 := by rw [horizTrace_def]; simp [hB]

private theorem two_mul_eq_zero_of_eq_neg {x : A} (hx : x = -x) : 2 * x = 0 := by
  calc 2 * x = x + x := two_mul _
    _ = x + (-x) := by nth_rw 2 [hx]
    _ = 0 := add_neg_cancel _

theorem two_mul_horizTrace_eq_zero_of_skew (F : AdaptedFrame S n) {B : L → L → A}
    (hB : ∀ X Y, B Y X = -B X Y) : 2 * F.horizTrace B = 0 :=
  two_mul_eq_zero_of_eq_neg <| by
    rw [← F.horizTrace_neg B, horizTrace_def, horizTrace_def]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (F.sign i * ·) <|
      congrArg₂ (· - ·) (hB (F.e i) (F.e i)) (hB (S.I (F.e i)) (S.I (F.e i)))

theorem horizTrace_eq_zero_of_skew [Invertible (2 : A)] (F : AdaptedFrame S n) {B : L → L → A}
    (hB : ∀ X Y, B Y X = -B X Y) : F.horizTrace B = 0 := by
  simpa [mul_assoc] using
    congrArg (fun x : A ↦ ⅟(2 : A) * x) (F.two_mul_horizTrace_eq_zero_of_skew hB)

theorem two_mul_horizTrace_eq_zero_of_I_compat (F : AdaptedFrame S n) {B : L → L → A}
    (hB : ∀ X Y, B (S.I X) (S.I Y) = B X Y) : 2 * F.horizTrace B = 0 :=
  two_mul_eq_zero_of_eq_neg <| by
    rw [← F.horizTrace_I_I B, horizTrace_def, horizTrace_def]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (F.sign i * ·) <|
      congrArg₂ (· - ·) (hB (F.e i) (F.e i)).symm (hB (S.I (F.e i)) (S.I (F.e i))).symm

theorem horizTrace_eq_zero_of_I_compat [Invertible (2 : A)] (F : AdaptedFrame S n)
    {B : L → L → A} (hB : ∀ X Y, B (S.I X) (S.I Y) = B X Y) : F.horizTrace B = 0 := by
  simpa [mul_assoc] using
    congrArg (fun x : A ↦ ⅟(2 : A) * x) (F.two_mul_horizTrace_eq_zero_of_I_compat hB)

theorem two_mul_horizSympTrace_eq_zero_of_symm (F : AdaptedFrame S n) {B : L → L → A}
    (hB : ∀ X Y, B Y X = B X Y) : 2 * F.horizSympTrace B = 0 :=
  two_mul_eq_zero_of_eq_neg <| by
    rw [← F.horizSympTrace_swap B, horizSympTrace_def, horizSympTrace_def]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (F.sign i * ·) <|
      congrArg₂ (· - ·) (hB (F.e i) (S.I (F.e i))).symm (hB (S.I (F.e i)) (F.e i)).symm

/-! #### Horizontal gradient, anchor gradient of a function, and squared norm -/

/-- Horizontal metric gradient of `α : L →ₗ[A] A`:
`horizGrad α = ∑ i, sign i • (α (e i) • e i - α (I (e i)) • I (e i))`. -/
def horizGrad (F : AdaptedFrame S n) (α : L →ₗ[A] A) : L :=
  ∑ i : Fin n, F.sign i • (α (F.e i) • F.e i - α (S.I (F.e i)) • S.I (F.e i))

theorem horizGrad_def (F : AdaptedFrame S n) (α : L →ₗ[A] A) :
    F.horizGrad α =
      ∑ i : Fin n, F.sign i • (α (F.e i) • F.e i - α (S.I (F.e i)) • S.I (F.e i)) := rfl

@[simp, grind =] theorem η_horizGrad (F : AdaptedFrame S n) (α : L →ₗ[A] A) :
    S.η (F.horizGrad α) = 0 := by
  rw [horizGrad_def, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [F.η_e, S.η_I]

/-- Pairing identity `g (horizGrad α) v = α (horizProj v)`. -/
@[simp, grind =] theorem g_horizGrad (F : AdaptedFrame S n) (α : L →ₗ[A] A) (v : L) :
    S.g (F.horizGrad α) v = α (S.horizProj v) := by
  rw [horizGrad_def, F.horiz_decomp v, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  rw [S.g_symm v (F.e i), S.g_symm v (S.I (F.e i))]; ring

theorem g_horizGrad_of_ker (F : AdaptedFrame S n) (α : L →ₗ[A] A) {v : L} (hv : S.η v = 0) :
    S.g (F.horizGrad α) v = α v := by rw [F.g_horizGrad, S.horizProj_eq_self_iff.mpr hv]

/-- Anchor differential `dFun u : L →ₗ[A] A` given by `X ↦ ⁅X, u⁆` in a `LieRinehartRing`. -/
def dFun [LieRinehartRing A L] (u : A) : L →ₗ[A] A where
  toFun X := ⁅X, u⁆
  map_add' X Y := add_lie X Y u
  map_smul' a X := by
    simp only [RingHom.id_apply, smul_eq_mul]; exact LieRinehartRing.lie_smul_eq_mul a u X

@[simp, grind =] theorem dFun_apply [LieRinehartRing A L] (u : A) (X : L) :
    dFun (A := A) (L := L) u X = ⁅X, u⁆ := rfl

/-- Horizontal gradient `∇_H u` of a scalar function `u : A` via the Lie–Rinehart anchor. -/
def gradOfFn [LieRinehartRing A L] (F : AdaptedFrame S n) (u : A) : L := F.horizGrad (dFun u)

theorem gradOfFn_def [LieRinehartRing A L] (F : AdaptedFrame S n) (u : A) :
    F.gradOfFn u = F.horizGrad (dFun u) := rfl

@[simp, grind =] theorem η_gradOfFn [LieRinehartRing A L] (F : AdaptedFrame S n) (u : A) :
    S.η (F.gradOfFn u) = 0 := F.η_horizGrad (dFun u)

@[simp, grind =] theorem g_gradOfFn [LieRinehartRing A L] (F : AdaptedFrame S n) (u : A) (v : L) :
    S.g (F.gradOfFn u) v = ⁅S.horizProj v, u⁆ := F.g_horizGrad (dFun u) v

/-- Squared horizontal norm `|α|_H² = ∑ i, sign i * (α (e i)² - α (I (e i))²)` of a `1`-form. -/
def horizNormSq (F : AdaptedFrame S n) (α : L →ₗ[A] A) : A :=
  ∑ i : Fin n, F.sign i * (α (F.e i) * α (F.e i) - α (S.I (F.e i)) * α (S.I (F.e i)))

theorem horizNormSq_def (F : AdaptedFrame S n) (α : L →ₗ[A] A) :
    F.horizNormSq α =
      ∑ i : Fin n, F.sign i * (α (F.e i) * α (F.e i) - α (S.I (F.e i)) * α (S.I (F.e i))) := rfl

theorem horizNormSq_eq_apply_horizGrad (F : AdaptedFrame S n) (α : L →ₗ[A] A) :
    F.horizNormSq α = α (F.horizGrad α) := by
  rw [horizNormSq_def, horizGrad_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_smul, map_sub, smul_eq_mul]

theorem horizNormSq_eq_g_horizGrad (F : AdaptedFrame S n) (α : L →ₗ[A] A) :
    F.horizNormSq α = S.g (F.horizGrad α) (F.horizGrad α) := by
  rw [F.g_horizGrad, S.horizProj_eq_self_iff.mpr (F.η_horizGrad α)]
  exact F.horizNormSq_eq_apply_horizGrad α

/-! #### Frame independence (basis invariance) -/

/-- `horizGrad` is independent of the choice of adapted orthonormal horizontal frame. -/
theorem horizGrad_eq {m : ℕ} (F₁ : AdaptedFrame S n) (F₂ : AdaptedFrame S m)
    (α : L →ₗ[A] A) : F₁.horizGrad α = F₂.horizGrad α := by
  refine sub_eq_zero.mp <| F₁.eq_zero_of_g_eq_zero fun w ↦ ?_
  rw [map_sub, LinearMap.sub_apply, F₁.g_horizGrad, F₂.g_horizGrad, sub_self]

/-- `gradOfFn` is independent of the choice of adapted orthonormal horizontal frame. -/
theorem gradOfFn_eq [LieRinehartRing A L] {m : ℕ} (F₁ : AdaptedFrame S n)
    (F₂ : AdaptedFrame S m) (u : A) : F₁.gradOfFn u = F₂.gradOfFn u :=
  horizGrad_eq F₁ F₂ (dFun u)

/-- `horizNormSq` is independent of the choice of adapted orthonormal horizontal frame. -/
theorem horizNormSq_eq {m : ℕ} (F₁ : AdaptedFrame S n) (F₂ : AdaptedFrame S m)
    (α : L →ₗ[A] A) : F₁.horizNormSq α = F₂.horizNormSq α := by
  rw [F₁.horizNormSq_eq_apply_horizGrad, F₂.horizNormSq_eq_apply_horizGrad, horizGrad_eq F₁ F₂]

private theorem apply_horizProj_eq_sum (F : AdaptedFrame S n) (α : L →ₗ[A] A) (w : L) :
    α (S.horizProj w) = ∑ i : Fin n, F.sign i *
      (S.g w (F.e i) * α (F.e i) - S.g w (S.I (F.e i)) * α (S.I (F.e i))) := by
  rw [F.horiz_decomp w, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_smul, map_sub, smul_eq_mul]

/-- **Frame independence of `horizTrace`**: for any `A`-bilinear form `B` and any two adapted
frames `F₁` (rank `2n`) and `F₂` (rank `2m`), `F₁.horizTrace B = F₂.horizTrace B`. -/
theorem horizTrace_eq {m : ℕ} (F₁ : AdaptedFrame S n) (F₂ : AdaptedFrame S m)
    (B : LinearMap.BilinForm A L) :
    F₁.horizTrace (fun X Y ↦ B X Y) = F₂.horizTrace (fun X Y ↦ B X Y) := by
  have h1 : F₁.horizTrace (fun X Y ↦ B X Y) =
      ∑ i : Fin n, ∑ j : Fin m, F₁.sign i * F₂.sign j *
        (S.g (F₁.e i) (F₂.e j) * B (F₁.e i) (F₂.e j) -
          S.g (F₁.e i) (S.I (F₂.e j)) * B (F₁.e i) (S.I (F₂.e j)) -
          S.g (S.I (F₁.e i)) (F₂.e j) * B (S.I (F₁.e i)) (F₂.e j) +
          S.g (S.I (F₁.e i)) (S.I (F₂.e j)) * B (S.I (F₁.e i)) (S.I (F₂.e j))) := by
    rw [horizTrace_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : B (F₁.e i) (F₁.e i) = B (F₁.e i) (S.horizProj (F₁.e i)) := by rw [F₁.horizProj_e]
    have hIe : B (S.I (F₁.e i)) (S.I (F₁.e i)) =
        B (S.I (F₁.e i)) (S.horizProj (S.I (F₁.e i))) := by rw [S.horizProj_I]
    rw [he, hIe, F₂.apply_horizProj_eq_sum (B (F₁.e i)),
      F₂.apply_horizProj_eq_sum (B (S.I (F₁.e i))), ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : F₂.horizTrace (fun X Y ↦ B X Y) =
      ∑ j : Fin m, ∑ i : Fin n, F₁.sign i * F₂.sign j *
        (S.g (F₁.e i) (F₂.e j) * B (F₁.e i) (F₂.e j) -
          S.g (F₁.e i) (S.I (F₂.e j)) * B (F₁.e i) (S.I (F₂.e j)) -
          S.g (S.I (F₁.e i)) (F₂.e j) * B (S.I (F₁.e i)) (F₂.e j) +
          S.g (S.I (F₁.e i)) (S.I (F₂.e j)) * B (S.I (F₁.e i)) (S.I (F₂.e j))) := by
    rw [horizTrace_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he : B (F₂.e j) (F₂.e j) = B.flip (F₂.e j) (S.horizProj (F₂.e j)) := by
      rw [F₂.horizProj_e]; rfl
    have hIe : B (S.I (F₂.e j)) (S.I (F₂.e j)) =
        B.flip (S.I (F₂.e j)) (S.horizProj (S.I (F₂.e j))) := by rw [S.horizProj_I]; rfl
    rw [he, hIe, F₁.apply_horizProj_eq_sum (B.flip (F₂.e j)),
      F₁.apply_horizProj_eq_sum (B.flip (S.I (F₂.e j))), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.g_symm (F₂.e j) (F₁.e i), S.g_symm (F₂.e j) (S.I (F₁.e i)),
      S.g_symm (S.I (F₂.e j)) (F₁.e i), S.g_symm (S.I (F₂.e j)) (S.I (F₁.e i))]
    have hfl : ∀ x y, B.flip y x = B x y := fun _ _ ↦ rfl
    simp_rw [hfl]; ring
  rw [h1, h2, Finset.sum_comm]

/-- **Frame independence of `horizSympTrace`**: for any `A`-bilinear form `B` and any two adapted
frames `F₁` and `F₂`, `F₁.horizSympTrace B = F₂.horizSympTrace B`. -/
theorem horizSympTrace_eq {m : ℕ} (F₁ : AdaptedFrame S n) (F₂ : AdaptedFrame S m)
    (B : LinearMap.BilinForm A L) :
    F₁.horizSympTrace (fun X Y ↦ B X Y) = F₂.horizSympTrace (fun X Y ↦ B X Y) := by
  let B' : LinearMap.BilinForm A L :=
    { toFun := fun X ↦ (B X).comp S.I
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  rw [F₁.horizSympTrace_eq_horizTrace_I_right, F₂.horizSympTrace_eq_horizTrace_I_right]
  exact horizTrace_eq F₁ F₂ B'

/-- Rank invariance modulo `2`-torsion: `2 * n = 2 * m` in `A`. -/
theorem two_mul_rank_eq {m : ℕ} (F₁ : AdaptedFrame S n) (F₂ : AdaptedFrame S m) :
    (2 : A) * (n : A) = (2 : A) * (m : A) := by
  rw [← F₁.horizTrace_g, ← F₂.horizTrace_g]; exact horizTrace_eq F₁ F₂ S.g

/-! #### Automatic formal integrability in dimension `3` (`n = 1`) -/

/-- Every paracontact Hermitian structure admitting a rank-`2` adapted horizontal frame (`n = 1`,
i.e., dimension `3`) over any `LieRinehartRing A L` is **automatically formally integrable**,
without any characteristic or invertibility assumption on `2 : A`. -/
theorem isIntegrable_one [LieRinehartRing A L] (F : AdaptedFrame S 1) : S.IsIntegrable := by
  let u := F.e 0; let s := F.sign 0; let p := u + S.I u; let m := u - S.I u
  have hp : p ∈ S.plusEigen := S.add_I_mem_plusEigen (F.η_e 0)
  have hm : m ∈ S.minusEigen := S.sub_I_mem_minusEigen (F.η_e 0)
  have hplus_eq : ∀ X ∈ S.plusEigen, X = (s * S.g X u) • p := fun X hX ↦ by
    have hgI : S.g X (S.I u) = -S.g X u := by
      have h := S.g_I_I_of_ker hX.1 (F.η_e 0); rwa [hX.2] at h
    calc X = S.horizProj X := (S.horizProj_eq_self_iff.mpr hX.1).symm
      _ = s • (S.g X u • u - S.g X (S.I u) • S.I u) := by
          rw [F.horiz_decomp X, Fin.sum_univ_one]
      _ = (s * S.g X u) • p := by rw [hgI, neg_smul, sub_neg_eq_add, ← smul_add, smul_smul]
  have hminus_eq : ∀ X ∈ S.minusEigen, X = (s * S.g X u) • m := fun X hX ↦ by
    have hgI : S.g X (S.I u) = S.g X u := by
      have h := S.g_I_I_of_ker hX.1 (F.η_e 0)
      rw [hX.2, map_neg, LinearMap.neg_apply, neg_inj] at h; exact h
    calc X = S.horizProj X := (S.horizProj_eq_self_iff.mpr hX.1).symm
      _ = s • (S.g X u • u - S.g X (S.I u) • S.I u) := by
          rw [F.horiz_decomp X, Fin.sum_univ_one]
      _ = (s * S.g X u) • m := by rw [hgI, ← smul_sub, smul_smul]
  have hbracket : ∀ (w : L) (a b : A),
      ⁅a • w, b • w⁆ = (a * ⁅w, b⁆ - b * ⁅w, a⁆) • w := fun w a b ↦ by
    rw [LieRinehartRing.smul_lie_left, LieRinehartRing.leibniz_smul_right, lie_self, smul_zero,
      zero_add, LieRinehartRing.lie_smul_eq_mul, smul_smul, sub_smul]
  refine ⟨fun X hX Y hY ↦ ?_, fun X hX Y hY ↦ ?_⟩
  · rw [hplus_eq X hX, hplus_eq Y hY, hbracket p]; exact S.plusEigen.smul_mem _ hp
  · rw [hminus_eq X hX, hminus_eq Y hY, hbracket m]; exact S.minusEigen.smul_mem _ hm

end AdaptedFrame

end AdaptedFrames

section RealAdaptedBridge

/-- Real bridge corollary: an adapted frame on `S : ParacontactHermitian ℝ L` directly yields
`S.toParacontactStructure.Compatible S.extDerivEtaBilin`. -/
theorem AdaptedFrame.compatible_toParacontactStructure {L : Type*} [LieRing L] [Module ℝ L]
    [LieRingModule L ℝ] {S : ParacontactHermitian ℝ L} {n : ℕ} (F : S.AdaptedFrame n) :
    S.toParacontactStructure.Compatible S.extDerivEtaBilin := by
  rw [S.compatible_toParacontactStructure_iff]
  have hω := F.nondegenerate_ω_restrict
  refine ⟨fun x hx ↦ hω.1 x fun y ↦ ?_, fun y hy ↦ hω.2 y fun x ↦ ?_⟩
  · have h0 : (2 : ℝ) * S.ω x.1 y.1 = 0 := by simpa [extDerivEtaBilin_def] using hx y
    exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
  · have h0 : (2 : ℝ) * S.ω x.1 y.1 = 0 := by simpa [extDerivEtaBilin_def] using hy x
    exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

end RealAdaptedBridge

end ParacontactHermitian

/-! ### Nontrivial separation witnesses over `ℝ` -/

noncomputable section Witnesses

/-! #### 1. `1`-parameter 3D family (`κ = 0` hyperbolic Heisenberg, `κ ≠ 0` `sl₂`-type) -/

/-- A `1`-parameter family of `3`-dimensional real unimodular Lie algebras on `Fin 3 → ℝ` with
brackets `[U, V] = -2 • ξ`, `[ξ, U] = κ • U`, `[ξ, V] = -κ • V` (`U = e₀`, `V = e₁`, `ξ = e₂`).
At `κ = 0` this is the flat hyperbolic Heisenberg algebra (para-Sasakian); for `κ ≠ 0` it is
isomorphic to `sl(2, ℝ)` (integrable, NOT para-Sasakian). -/
@[ext] structure UnimodularParacontactAlgebra (κ : ℝ) where
  /-- Coordinate tuple `(x, y, t) : Fin 3 → ℝ`. -/
  coord : Fin 3 → ℝ

namespace UnimodularParacontactAlgebra

variable {κ : ℝ}

/-- Coordinate equivalence with `Fin 3 → ℝ`. -/
def toPi (κ : ℝ) : UnimodularParacontactAlgebra κ ≃ (Fin 3 → ℝ) where
  toFun a := a.coord
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive group structure on `UnimodularParacontactAlgebra κ`. -/
instance instAddCommGroup : AddCommGroup (UnimodularParacontactAlgebra κ) := (toPi κ).addCommGroup

/-- Real vector space structure on `UnimodularParacontactAlgebra κ`. -/
instance instModule : Module ℝ (UnimodularParacontactAlgebra κ) :=
  AddEquiv.module ℝ ⟨toPi κ, fun _ _ ↦ rfl⟩

@[simp] private theorem coord_zero (i : Fin 3) :
    (0 : UnimodularParacontactAlgebra κ).coord i = 0 := rfl

@[simp] private theorem coord_add (a b : UnimodularParacontactAlgebra κ) (i : Fin 3) :
    (a + b).coord i = a.coord i + b.coord i := rfl

@[simp] private theorem coord_neg (a : UnimodularParacontactAlgebra κ) (i : Fin 3) :
    (-a).coord i = -a.coord i := rfl

@[simp] private theorem coord_sub (a b : UnimodularParacontactAlgebra κ) (i : Fin 3) :
    (a - b).coord i = a.coord i - b.coord i := rfl

@[simp] private theorem coord_smul (r : ℝ) (a : UnimodularParacontactAlgebra κ) (i : Fin 3) :
    (r • a).coord i = r * a.coord i := rfl

/-- Lie ring structure `[U, V] = -2 • ξ`, `[ξ, U] = κ • U`, `[ξ, V] = -κ • V`. -/
instance instLieRing : LieRing (UnimodularParacontactAlgebra κ) where
  bracket a b := ⟨![κ * (a.coord 2 * b.coord 0 - a.coord 0 * b.coord 2),
    -κ * (a.coord 2 * b.coord 1 - a.coord 1 * b.coord 2),
    -2 * (a.coord 0 * b.coord 1 - a.coord 1 * b.coord 0)]⟩
  add_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_self _ := by ext i; fin_cases i <;> simp [mul_comm]
  leibniz_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] private theorem coord_lie (a b : UnimodularParacontactAlgebra κ) :
    ⁅a, b⁆.coord = ![κ * (a.coord 2 * b.coord 0 - a.coord 0 * b.coord 2),
      -κ * (a.coord 2 * b.coord 1 - a.coord 1 * b.coord 2),
      -2 * (a.coord 0 * b.coord 1 - a.coord 1 * b.coord 0)] := rfl

/-- Real Lie algebra structure on `UnimodularParacontactAlgebra κ`. -/
instance instLieAlgebra : LieAlgebra ℝ (UnimodularParacontactAlgebra κ) where
  lie_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- Zero anchor action of `UnimodularParacontactAlgebra κ` on `ℝ`. -/
instance instLieRingModule : LieRingModule (UnimodularParacontactAlgebra κ) ℝ where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

@[simp] private theorem lie_real (a : UnimodularParacontactAlgebra κ) (r : ℝ) : ⁅a, r⁆ = 0 := rfl

/-- Trivial `ℝ`-linear Lie module action on `ℝ`. -/
instance instLieModule : LieModule ℝ (UnimodularParacontactAlgebra κ) ℝ where
  smul_lie _ _ _ := (smul_zero _).symm; lie_smul _ _ _ := (smul_zero _).symm

/-- Trivial-anchor `LieRinehartRing` instance on `UnimodularParacontactAlgebra κ`. -/
instance instLieRinehartRing : LieRinehartRing ℝ (UnimodularParacontactAlgebra κ) where
  lie_smul_eq_mul' a _ _ := (mul_zero a).symm
  leibniz_mul_right' _ _ _ := by simp
  leibniz_smul_right' _ _ _ := by ext i; fin_cases i <;> simp

/-- Trivial-anchor `LieRinehartAlgebra` instance on `UnimodularParacontactAlgebra κ`. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra ℝ ℝ (UnimodularParacontactAlgebra κ) where

/-- `UnimodularParacontactAlgebra κ` is nontrivial (`ξ ≠ 0`). -/
instance instNontrivial : Nontrivial (UnimodularParacontactAlgebra κ) :=
  ⟨⟨⟨![0, 0, 1]⟩, 0, fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun (congrArg coord h) 2)⟩⟩

/-- Canonical paracontact Hermitian structure on `UnimodularParacontactAlgebra κ`. -/
def structureCanonical (κ : ℝ) : ParacontactHermitian ℝ (UnimodularParacontactAlgebra κ) where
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

/-- Adapted orthonormal horizontal frame (`n = 1`) on `UnimodularParacontactAlgebra κ`. -/
def canonicalFrame (κ : ℝ) : (structureCanonical κ).AdaptedFrame 1 where
  e _ := ⟨![1, 0, 0]⟩
  sign _ := 1
  sign_sq _ := mul_one 1
  η_e _ := by simp [structureCanonical]
  g_e_e i j := by fin_cases i; fin_cases j; simp [structureCanonical]
  g_e_Ie i j := by fin_cases i; fin_cases j; simp [structureCanonical]
  horiz_decomp v := by
    rw [Fin.sum_univ_one]
    ext i; fin_cases i <;> simp [ParacontactHermitian.horizProj_apply, structureCanonical]

/-- Every member of the `3`-dimensional family is formally integrable (`n = 1`). -/
theorem isIntegrable_canonical (κ : ℝ) : (structureCanonical κ).IsIntegrable :=
  (canonicalFrame κ).isIntegrable_one

/-- `UnimodularParacontactAlgebra κ` is para-Sasakian if and only if `κ = 0`. -/
theorem isParaSasakian_canonical_iff (κ : ℝ) :
    (structureCanonical κ).IsParaSasakian ↔ κ = 0 := by
  refine ⟨fun h ↦ ?_, fun hκ u v ↦ ?_⟩
  · have hy := congrFun (congrArg coord (h.lie_ξ_I ⟨![1, 0, 0]⟩)) 1
    simp [structureCanonical] at hy; linarith
  · subst hκ
    ext i; fin_cases i <;> simp [ParacontactHermitian.nijenhuisEnd_def,
      ParacontactHermitian.extDerivEta_def, structureCanonical]; ring

/-- Sign-sharpness witness at `κ = 0`: under `η(ξ) = -1`,
`nijenhuisEnd U V ≠ +extDerivEta U V • ξ`. -/
theorem nijenhuisEnd_ne_extDerivEta_smul_ξ :
    (structureCanonical 0).nijenhuisEnd ⟨![1, 0, 0]⟩ ⟨![0, 1, 0]⟩ ≠
      (structureCanonical 0).extDerivEta ⟨![1, 0, 0]⟩ ⟨![0, 1, 0]⟩ •
        (structureCanonical 0).ξ := by
  intro h
  have ht := congrFun (congrArg coord h) 2
  simp [ParacontactHermitian.nijenhuisEnd_def, ParacontactHermitian.extDerivEta_def,
    structureCanonical] at ht
  norm_num at ht

end UnimodularParacontactAlgebra

/-! #### 2. 5D 3-step nilpotent Lie algebra (NOT integrable) -/

/-- A `5`-dimensional `3`-step nilpotent Lie algebra on `Fin 5 → ℝ` in the `±1`-eigenbasis
`(a₁, a₂, b₁, b₂, c)` (`[p₁, p₂] = m₁`, `[pᵢ, mⱼ] = 2 δᵢⱼ ξ`), providing a paracontact Hermitian
structure with adapted frame (`n = 2`) that is NOT formally integrable. -/
@[ext] structure NilpotentParacontactAlgebra where
  /-- Coordinate tuple `(a₁, a₂, b₁, b₂, c) : Fin 5 → ℝ`. -/
  coord : Fin 5 → ℝ

namespace NilpotentParacontactAlgebra

/-- Coordinate equivalence with `Fin 5 → ℝ`. -/
def toPi : NilpotentParacontactAlgebra ≃ (Fin 5 → ℝ) where
  toFun u := u.coord
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive group structure on `NilpotentParacontactAlgebra`. -/
instance instAddCommGroup : AddCommGroup NilpotentParacontactAlgebra := toPi.addCommGroup

/-- Real vector space structure on `NilpotentParacontactAlgebra`. -/
instance instModule : Module ℝ NilpotentParacontactAlgebra :=
  AddEquiv.module ℝ ⟨toPi, fun _ _ ↦ rfl⟩

@[simp] private theorem coord_zero (i : Fin 5) :
    (0 : NilpotentParacontactAlgebra).coord i = 0 := rfl

@[simp] private theorem coord_add (u v : NilpotentParacontactAlgebra) (i : Fin 5) :
    (u + v).coord i = u.coord i + v.coord i := rfl

@[simp] private theorem coord_neg (u : NilpotentParacontactAlgebra) (i : Fin 5) :
    (-u).coord i = -u.coord i := rfl

@[simp] private theorem coord_sub (u v : NilpotentParacontactAlgebra) (i : Fin 5) :
    (u - v).coord i = u.coord i - v.coord i := rfl

@[simp] private theorem coord_smul (r : ℝ) (u : NilpotentParacontactAlgebra) (i : Fin 5) :
    (r • u).coord i = r * u.coord i := rfl

/-- `3`-step nilpotent Lie ring structure `[p₁, p₂] = m₁`, `[pᵢ, mⱼ] = 2 δᵢⱼ ξ`. -/
instance instLieRing : LieRing NilpotentParacontactAlgebra where
  bracket u v := ⟨![0, 0, u.coord 0 * v.coord 1 - u.coord 1 * v.coord 0, 0,
    2 * (u.coord 0 * v.coord 2 - u.coord 2 * v.coord 0 +
      u.coord 1 * v.coord 3 - u.coord 3 * v.coord 1)]⟩
  add_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_self _ := by ext i; fin_cases i <;> simp [mul_comm]
  leibniz_lie _ _ _ := by ext i; fin_cases i <;> simp; ring

@[simp] private theorem coord_lie (u v : NilpotentParacontactAlgebra) :
    ⁅u, v⁆.coord = ![0, 0, u.coord 0 * v.coord 1 - u.coord 1 * v.coord 0, 0,
      2 * (u.coord 0 * v.coord 2 - u.coord 2 * v.coord 0 +
        u.coord 1 * v.coord 3 - u.coord 3 * v.coord 1)] := rfl

/-- Real Lie algebra structure on `NilpotentParacontactAlgebra`. -/
instance instLieAlgebra : LieAlgebra ℝ NilpotentParacontactAlgebra where
  lie_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- Zero anchor action of `NilpotentParacontactAlgebra` on `ℝ`. -/
instance instLieRingModule : LieRingModule NilpotentParacontactAlgebra ℝ where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

@[simp] private theorem lie_real (u : NilpotentParacontactAlgebra) (r : ℝ) : ⁅u, r⁆ = 0 := rfl

/-- Trivial `ℝ`-linear Lie module action on `ℝ`. -/
instance instLieModule : LieModule ℝ NilpotentParacontactAlgebra ℝ where
  smul_lie _ _ _ := (smul_zero _).symm; lie_smul _ _ _ := (smul_zero _).symm

/-- Trivial-anchor `LieRinehartRing` instance on `NilpotentParacontactAlgebra`. -/
instance instLieRinehartRing : LieRinehartRing ℝ NilpotentParacontactAlgebra where
  lie_smul_eq_mul' a _ _ := (mul_zero a).symm
  leibniz_mul_right' _ _ _ := by simp
  leibniz_smul_right' _ _ _ := by ext i; fin_cases i <;> simp

/-- Trivial-anchor `LieRinehartAlgebra` instance on `NilpotentParacontactAlgebra`. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra ℝ ℝ NilpotentParacontactAlgebra where

/-- `NilpotentParacontactAlgebra` is nontrivial (`ξ ≠ 0`). -/
instance instNontrivial : Nontrivial NilpotentParacontactAlgebra :=
  ⟨⟨⟨![0, 0, 0, 0, 1]⟩, 0, fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun (congrArg coord h) 4)⟩⟩

/-- Canonical non-integrable paracontact Hermitian structure on `NilpotentParacontactAlgebra`. -/
def structureCanonical : ParacontactHermitian ℝ NilpotentParacontactAlgebra where
  η := { toFun := fun u ↦ -u.coord 4, map_add' := fun _ _ ↦ by simp; ring,
         map_smul' := fun _ _ ↦ by simp }
  ξ := ⟨![0, 0, 0, 0, 1]⟩
  I := { toFun := fun u ↦ ⟨![u.coord 0, u.coord 1, -u.coord 2, -u.coord 3, 0]⟩,
         map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring,
         map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  g := LinearMap.mk₂ ℝ
    (fun u v ↦ u.coord 0 * v.coord 2 + u.coord 2 * v.coord 0 +
      u.coord 1 * v.coord 3 + u.coord 3 * v.coord 1 - u.coord 4 * v.coord 4)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  η_ξ := by simp
  I_ξ := by ext i; fin_cases i <;> simp
  I_apply_I _ := by ext i; fin_cases i <;> simp
  g_symm _ _ := by simp only [LinearMap.mk₂_apply]; ring
  g_ξ _ := by simp
  g_I_I _ _ := by simp; ring
  dη_eq _ _ := by simp; ring

/-- Adapted orthonormal horizontal frame (`n = 2`) on `NilpotentParacontactAlgebra`. -/
def canonicalFrame : structureCanonical.AdaptedFrame 2 where
  e
    | 0 => ⟨![1, 0, 1 / 2, 0, 0]⟩
    | 1 => ⟨![0, 1, 0, 1 / 2, 0]⟩
  sign _ := 1
  sign_sq _ := mul_one 1
  η_e i := by fin_cases i <;> simp [structureCanonical]
  g_e_e i j := by fin_cases i <;> fin_cases j <;> simp [structureCanonical] <;> norm_num
  g_e_Ie i j := by fin_cases i <;> fin_cases j <;> simp [structureCanonical]
  horiz_decomp v := by
    rw [Fin.sum_univ_two]
    ext i; fin_cases i <;> simp [ParacontactHermitian.horizProj_apply, structureCanonical] <;> ring

/-- `NilpotentParacontactAlgebra` is NOT formally integrable: `[p₁, p₂] = m₁ ∉ plusEigen`. -/
theorem not_isIntegrable_canonical : ¬ structureCanonical.IsIntegrable := by
  intro ⟨hplus, _⟩
  have hp₁ : (⟨![1, 0, 0, 0, 0]⟩ : NilpotentParacontactAlgebra) ∈ structureCanonical.plusEigen :=
    ⟨by simp [structureCanonical], by ext i; fin_cases i <;> simp [structureCanonical]⟩
  have hp₂ : (⟨![0, 1, 0, 0, 0]⟩ : NilpotentParacontactAlgebra) ∈ structureCanonical.plusEigen :=
    ⟨by simp [structureCanonical], by ext i; fin_cases i <;> simp [structureCanonical]⟩
  have hb₁ := congrFun (congrArg coord (hplus _ hp₁ _ hp₂).2) 2
  simp [structureCanonical] at hb₁; norm_num at hb₁

/-- Consequently `NilpotentParacontactAlgebra` is also NOT para-Sasakian. -/
theorem not_isParaSasakian_canonical : ¬ structureCanonical.IsParaSasakian :=
  fun h ↦ not_isIntegrable_canonical h.isIntegrable

end NilpotentParacontactAlgebra

/-- Positive non-vacuity witness: there exists a nontrivial `3`-dimensional real Lie–Rinehart
algebra (`κ = 0`) carrying a para-Sasakian (hence integrable) paracontact Hermitian structure. -/
theorem exists_paracontactHermitian_paraSasakian :
    ∃ S : ParacontactHermitian ℝ (UnimodularParacontactAlgebra 0),
      Nonempty (S.AdaptedFrame 1) ∧ S.IsIntegrable ∧ S.IsParaSasakian :=
  ⟨UnimodularParacontactAlgebra.structureCanonical 0,
    ⟨UnimodularParacontactAlgebra.canonicalFrame 0⟩,
    UnimodularParacontactAlgebra.isIntegrable_canonical 0,
    (UnimodularParacontactAlgebra.isParaSasakian_canonical_iff 0).mpr rfl⟩

/-- Separation witness between integrability and para-Sasakian normality (`κ = 1`, `sl₂`-type). -/
theorem exists_paracontactHermitian_integrable_not_paraSasakian :
    ∃ S : ParacontactHermitian ℝ (UnimodularParacontactAlgebra 1),
      Nonempty (S.AdaptedFrame 1) ∧ S.IsIntegrable ∧ ¬ S.IsParaSasakian :=
  ⟨UnimodularParacontactAlgebra.structureCanonical 1,
    ⟨UnimodularParacontactAlgebra.canonicalFrame 1⟩,
    UnimodularParacontactAlgebra.isIntegrable_canonical 1,
    by rw [UnimodularParacontactAlgebra.isParaSasakian_canonical_iff]; exact one_ne_zero⟩

/-- Negative separation witness for formal integrability (`5`-dimensional `3`-step nilpotent). -/
theorem exists_paracontactHermitian_not_integrable :
    ∃ S : ParacontactHermitian ℝ NilpotentParacontactAlgebra,
      Nonempty (S.AdaptedFrame 2) ∧ ¬ S.IsIntegrable :=
  ⟨NilpotentParacontactAlgebra.structureCanonical,
    ⟨NilpotentParacontactAlgebra.canonicalFrame⟩,
    NilpotentParacontactAlgebra.not_isIntegrable_canonical⟩

end Witnesses

end TauCeti
