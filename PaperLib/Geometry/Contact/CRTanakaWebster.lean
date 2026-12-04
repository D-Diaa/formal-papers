/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.WebsterConnection
public import PaperLib.Geometry.CRHypersurface.Heisenberg
public import PaperLib.Geometry.CRHypersurface.SegreCurvature
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Integrable CR Structures, Tanaka–Webster Curvature, and the Heisenberg–Sphere Model

This module develops the intrinsic algebraic and geometric theory of integrable Cauchy–Riemann
(CR) structures, conformal contact rescalings of pseudohermitian structures, pseudo-Einstein and
fourth-order Chern–Moser pseudohermitian curvature tensors, and the Cayley–Heisenberg model
equivalence, building on `TauCeti.Pseudohermitian`, `TauCeti.HeisenbergGroup`, and
`TauCeti.heisenbergPseudosphere`.

## Main declarations

* `PaperLib.CRGeometry.CRStructure`: intrinsic formally integrable CR structure `(H, J)` over any
  Lie–Rinehart algebra `(R, A, L)`, independent of any choice of contact form or Reeb field.
* `PaperLib.CRGeometry.isIntegrable_of_isWebsterConnection`: existence of a Tanaka–Webster
  connection on a pseudohermitian structure automatically forces formal CR integrability
  (`P.IsIntegrable`).
* `PaperLib.CRGeometry.CRStructure.ofPseudohermitian`,
  `PaperLib.CRGeometry.CRStructure.ofWebsterConnection`: canonical forgetful functors extracting
  the underlying integrable CR structure `(ker θ, J)`.
* `PaperLib.CRGeometry.conformalRescale`: full Lee conformal contact rescaling `θ̂ = u • θ` of a
  pseudohermitian structure by an arbitrary unit `u : Aˣ`, shifting the Reeb vector field along
  `J (horizGrad (du))` and preserving formal CR integrability and the underlying `CRStructure`.
* `PaperLib.CRGeometry.IsStrictlyPseudoconvex`, `PaperLib.CRGeometry.IsPseudoEinstein`: strict
  pseudoconvexity and Lee's horizontal pseudo-Einstein condition `ricci(X, Y) = c * g(X, Y)` on
  `ker θ`.
* `PaperLib.CRGeometry.clearedChernMoserOp`, `PaperLib.CRGeometry.pseudohermitianChernMoser`:
  division-free fourth-order Chern–Moser pseudohermitian curvature operator on signed bi-symmetric
  tensors and adapted frames, with exact horizontal trace-freeness, automatic vanishing in CR
  dimension `n = 1`, and non-vanishing witnesses for `n ≥ 2`.
* `PaperLib.CRGeometry.heisenbergGroupToSkew`, `PaperLib.CRGeometry.heisenbergCayleyEquiv`:
  polynomial coordinate equivalence from `TauCeti.HeisenbergGroup R` to skew-symmetric CR
  coordinates and global Cayley equivalence between `TauCeti.heisenbergPseudosphere n 0` and the
  punctured complex unit sphere.

## Source correspondence

* S. M. Webster (1978), *Pseudohermitian structures on a real hypersurface*, J. Differential Geom.
  13, 25–41 (`\label{cr-tw:thm:chern-moser-trace-free}`).
* S.-S. Chern and J. K. Moser (1974), *Real hypersurfaces in complex manifolds*, Acta Math. 133,
  219–271 (`\label{cr-tw:thm:cayley-equiv}`).
* J. M. Lee (1986), *The Fefferman metric and pseudohermitian invariants*, Trans. Amer. Math. Soc.
  296, 411–429; J. M. Lee (1988), *Pseudo-Einstein structures on CR manifolds*, Amer. J. Math.
  110, 157–178 (`\label{cr-tw:thm:conformal-rescale}`, `\label{cr-tw:thm:pseudo-einstein}`).
-/

public section

open TauCeti LieRinehartAlgebra

noncomputable section

namespace PaperLib.CRGeometry

private theorem pseudohermitian_nijenhuis_eq {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] (P : Pseudohermitian R A L) (X Y : L) :
    P.nijenhuis X Y = ⁅P.J X, P.J Y⁆ - ⁅X, Y⁆ - P.J ⁅P.J X, Y⁆ - P.J ⁅X, P.J Y⁆ :=
  rfl

/-! ### 1. Intrinsic Integrable CR Structures and Tanaka–Webster Integrability -/

section CRStructure

/-- An intrinsic formally integrable Cauchy–Riemann (CR) structure `(H, J)` over a Lie–Rinehart
algebra `(R, A, L)`, consisting of an `A`-submodule `H ≤ L` and an `A`-linear complex structure
`J : H →ₗ[A] H` (`J² = -id`) satisfying the formal `(1, 0)`-involutive bracket closure and
Nijenhuis vanishing identities on `H`. -/
structure CRStructure (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] where
  /-- The horizontal CR distribution `H ≤ L`. -/
  H : Submodule A L
  /-- The intrinsic partial complex structure `J : H →ₗ[A] H`. -/
  J : H →ₗ[A] H
  /-- Complex structure identity `J (J x) = -x` on `H`. -/
  J_apply_J : ∀ x : H, J (J x) = -x
  /-- Formal bracket closure `⁅J x, y⁆ + ⁅x, J y⁆ ∈ H` for all `x, y ∈ H`. -/
  lie_J_add_mem : ∀ x y : H, ⁅(J x : L), (y : L)⁆ + ⁅(x : L), (J y : L)⁆ ∈ H
  /-- Vanishing of the intrinsic CR Nijenhuis torsion on `H`. -/
  nijenhuis_eq_zero : ∀ x y : H,
    (J ⟨⁅(J x : L), (y : L)⁆ + ⁅(x : L), (J y : L)⁆, lie_J_add_mem x y⟩ : L) =
      ⁅(J x : L), (J y : L)⁆ - ⁅(x : L), (y : L)⁆

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Two `CRStructure`s with the same distribution `H` and identical action of `J` on `H` are
equal. -/
@[ext (iff := false)]
theorem CRStructure.ext {C₁ C₂ : CRStructure R A L} (hH : C₁.H = C₂.H)
    (hJ : ∀ (x : L) (hx₁ : x ∈ C₁.H),
      (C₁.J ⟨x, hx₁⟩ : L) = (C₂.J ⟨x, hH ▸ hx₁⟩ : L)) : C₁ = C₂ := by
  rcases C₁ with ⟨H₁, J₁, sq₁, m₁, n₁⟩
  rcases C₂ with ⟨H₂, J₂, sq₂, m₂, n₂⟩
  dsimp only at hH hJ
  subst hH
  simp only [CRStructure.mk.injEq, heq_eq_eq, true_and]
  ext ⟨x, hx⟩
  exact hJ x hx

namespace CRStructure

attribute [simp, grind =] CRStructure.J_apply_J

variable (C : CRStructure R A L)

/-- Triple application identity `J (J (J x)) = -J x` on `C.H`. -/
@[grind =]
theorem J_apply_J_J (x : C.H) : C.J (C.J (C.J x)) = -C.J x :=
  C.J_apply_J (C.J x)

/-- The complex structure `C.J` bundled as an `A`-linear automorphism of `C.H` with inverse
`-C.J`. -/
def JEquiv : C.H ≃ₗ[A] C.H :=
  LinearEquiv.ofLinearMap C.J (-C.J)
    (LinearMap.ext fun x ↦ by simp)
    (LinearMap.ext fun x ↦ by simp)

@[simp, grind =]
theorem JEquiv_apply (x : C.H) : C.JEquiv x = C.J x := by rfl

@[simp, grind =]
theorem JEquiv_symm_apply (x : C.H) : C.JEquiv.symm x = -C.J x := by rfl

/-- The conjugate integrable CR structure `(H, -J)` obtained by reversing the orientation of `J`
on `H`. -/
@[expose]
def conj (C : CRStructure R A L) : CRStructure R A L :=
  let hmem_neg : ∀ x y : C.H, ⁅((-C.J) x : L), (y : L)⁆ + ⁅(x : L), ((-C.J) y : L)⁆ ∈ C.H :=
    fun x y ↦ by
      have heq : ⁅((-C.J) x : L), (y : L)⁆ + ⁅(x : L), ((-C.J) y : L)⁆ =
          -(⁅(C.J x : L), (y : L)⁆ + ⁅(x : L), (C.J y : L)⁆) := by
        simp only [LinearMap.neg_apply, Submodule.coe_neg, neg_lie, lie_neg]
        abel
      rw [heq]
      exact C.H.neg_mem (C.lie_J_add_mem x y)
  { H := C.H
    J := -C.J
    J_apply_J := fun x ↦ by simp
    lie_J_add_mem := hmem_neg
    nijenhuis_eq_zero := fun x y ↦ by
      let u : C.H := ⟨⁅(C.J x : L), (y : L)⁆ + ⁅(x : L), (C.J y : L)⁆, C.lie_J_add_mem x y⟩
      have hu : (⟨⁅((-C.J) x : L), (y : L)⁆ + ⁅(x : L), ((-C.J) y : L)⁆, hmem_neg x y⟩ : C.H) =
          -u := by
        ext
        simp only [u, LinearMap.neg_apply, Submodule.coe_neg, neg_lie, lie_neg]
        abel
      rw [hu, LinearMap.neg_apply, map_neg, neg_neg, Submodule.coe_mk]
      have hN := C.nijenhuis_eq_zero x y
      simp only [LinearMap.neg_apply, Submodule.coe_neg, neg_lie, lie_neg, neg_neg]
      exact hN }

@[simp, grind =]
theorem conj_H (C : CRStructure R A L) : C.conj.H = C.H := rfl

@[simp, grind =]
theorem conj_J (C : CRStructure R A L) : C.conj.J = -C.J := rfl

/-- Conjugating a CR structure twice recovers the original structure. -/
@[simp, grind =]
theorem conj_conj (C : CRStructure R A L) : C.conj.conj = C :=
  CRStructure.ext rfl fun x hx ↦ by dsimp [conj]; rw [neg_neg]; exact rfl

end CRStructure

/-- **Tanaka–Webster Integrability Theorem**: every pseudohermitian structure `P` over `(R, A, L)`
that admits a Tanaka–Webster connection `conn` is automatically formally CR-integrable
(`P.IsIntegrable`). -/
theorem isIntegrable_of_isWebsterConnection {P : Pseudohermitian R A L}
    {conn : Connection R A L L} (h : P.IsWebsterConnection conn) : P.IsIntegrable := by
  rw [P.isIntegrable_iff_nijenhuis_eq_zero]
  intro X Y hX hY
  have hJX : P.θ (P.J X) = 0 := P.θ_J X
  have hJY : P.θ (P.J Y) = 0 := P.θ_J Y
  have hbr : ∀ {U V : L}, P.θ U = 0 → P.θ V = 0 →
      ⁅U, V⁆ = conn U V - conn V U - (2 * P.Ω U V) • P.ζ := by
    intro U V hU hV
    have ht := h.torsion_horiz U V hU hV
    rw [TauCeti.torsion_apply] at ht
    calc ⁅U, V⁆ = (conn U V - conn V U) - (conn U V - conn V U - ⁅U, V⁆) := by abel
      _ = conn U V - conn V U - (2 * P.Ω U V) • P.ζ := by rw [ht]
  have hθconn : ∀ (U : L) {V : L}, P.θ V = 0 → P.θ (conn U V) = 0 := by
    intro U V hV
    rw [← h.covDeriv_θ U V, hV, lie_zero]
  have hJJconn : ∀ (U : L) {V : L}, P.θ V = 0 → P.J (P.J (conn U V)) = -conn U V := by
    intro U V hV
    rw [P.J_apply_J, hθconn U hV, zero_smul, add_zero]
  rw [pseudohermitian_nijenhuis_eq, hbr hJX hJY, hbr hX hY, hbr hJX hY, hbr hX hJY]
  simp only [map_sub, map_smul, P.J_ζ, smul_zero, sub_zero, h.covDeriv_J, P.Ω_J_J,
    hJJconn Y hX, hJJconn X hY]
  abel

/-- Extract the canonical integrable `CRStructure` `(ker θ, J|_{ker θ})` from any formally
integrable pseudohermitian structure `P`. -/
def CRStructure.ofPseudohermitian (P : Pseudohermitian R A L) (hP : P.IsIntegrable) :
    CRStructure R A L where
  H := LinearMap.ker P.θ
  J :=
    { toFun := fun x ↦ ⟨P.J x.1, P.θ_J x.1⟩
      map_add' := fun x y ↦ by ext; exact map_add P.J x.1 y.1
      map_smul' := fun a x ↦ by ext; exact map_smul P.J a x.1 }
  J_apply_J := fun ⟨x, hx⟩ ↦ by
    ext
    change P.J (P.J x) = -x
    rw [P.J_apply_J, LinearMap.mem_ker.mp hx, zero_smul, add_zero]
  lie_J_add_mem := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
    LinearMap.mem_ker.mpr (P.θ_lie_J_add_lie_J hx hy)
  nijenhuis_eq_zero := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    change P.J (⁅P.J x, y⁆ + ⁅x, P.J y⁆) = ⁅P.J x, P.J y⁆ - ⁅x, y⁆
    rw [map_add]
    exact eq_of_sub_eq_zero (by
      calc P.J ⁅P.J x, y⁆ + P.J ⁅x, P.J y⁆ - (⁅P.J x, P.J y⁆ - ⁅x, y⁆)
          = -P.nijenhuis x y := by rw [pseudohermitian_nijenhuis_eq]; abel
        _ = 0 := by rw [(hP x y hx hy).1, neg_zero])

@[simp, grind =]
theorem CRStructure.ofPseudohermitian_H (P : Pseudohermitian R A L) (hP : P.IsIntegrable) :
    (CRStructure.ofPseudohermitian P hP).H = LinearMap.ker P.θ := by rfl

@[grind =]
theorem CRStructure.coe_ofPseudohermitian_J (P : Pseudohermitian R A L) (hP : P.IsIntegrable)
    (x : (CRStructure.ofPseudohermitian P hP).H) :
    ((CRStructure.ofPseudohermitian P hP).J x : L) = P.J x.1 := by rfl

/-- Extract the underlying integrable `CRStructure` directly from a Tanaka–Webster connection. -/
@[expose]
def CRStructure.ofWebsterConnection {P : Pseudohermitian R A L} {conn : Connection R A L L}
    (h : P.IsWebsterConnection conn) : CRStructure R A L :=
  CRStructure.ofPseudohermitian P (isIntegrable_of_isWebsterConnection h)

@[simp, grind =]
theorem CRStructure.ofWebsterConnection_H {P : Pseudohermitian R A L}
    {conn : Connection R A L L} (h : P.IsWebsterConnection conn) :
    (CRStructure.ofWebsterConnection h).H = LinearMap.ker P.θ := by rfl

end CRStructure

/-! ### 2. Full Lee Conformal Rescaling of Pseudohermitian Structures -/

section ConformalRescale

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- The conformal Reeb vector field under rescaling `θ̂ = u • θ` by a unit `u : Aˣ`:
`ζ̂ = u⁻¹ • (ζ - (2 * u)⁻¹ • J (horizGrad (du)))`. -/
def conformalReeb [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) : L :=
  (↑u⁻¹ : A) • (P.ζ - (⅟(2 : A) * (↑u⁻¹ : A)) • P.J (F.horizGrad (extDerivFun (L := L) (u : A))))

theorem conformalReeb_def [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) :
    conformalReeb P F u =
      (↑u⁻¹ : A) •
        (P.ζ - (⅟(2 : A) * (↑u⁻¹ : A)) • P.J (F.horizGrad (extDerivFun (L := L) (u : A)))) := by
  rfl

@[simp, grind =]
theorem θ_conformalReeb [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) : P.θ (conformalReeb P F u) = (↑u⁻¹ : A) := by
  simp [conformalReeb, P.θ_J]

/-- Conformal Reeb vector field is independent of the choice of adapted horizontal frame `F`. -/
theorem conformalReeb_eq [Invertible (2 : A)] (P : Pseudohermitian R A L) {n₁ n₂ : ℕ}
    (F₁ : P.AdaptedFrame n₁) (F₂ : P.AdaptedFrame n₂) (u : Aˣ) :
    conformalReeb P F₁ u = conformalReeb P F₂ u := by
  simp only [conformalReeb, F₁.horizGrad_eq F₂]

private theorem extDeriv_conformal_reeb_horiz [Invertible (2 : A)] (P : Pseudohermitian R A L)
    {n : ℕ} (F : P.AdaptedFrame n) (u : Aˣ) {Y : L} (hY : P.θ Y = 0) :
    extDerivOneForm ((u : A) • P.θ) (conformalReeb P F u) Y = 0 := by
  let G := F.horizGrad (extDerivFun (L := L) (u : A))
  have hθG : P.θ G = 0 := F.θ_horizGrad _
  let W : L := -((⅟(2 : A) * (↑u⁻¹ : A)) • P.J G)
  have hWθ : P.θ W = 0 := by simp [W, P.θ_J]
  have hJW : P.J W = (⅟(2 : A) * (↑u⁻¹ : A)) • G := by
    change P.J (-((⅟(2 : A) * (↑u⁻¹ : A)) • P.J G)) = _
    rw [map_neg, map_smul, P.J_apply_J, hθG, zero_smul, add_zero, smul_neg, neg_neg]
  have hreeb : conformalReeb P F u = (↑u⁻¹ : A) • (P.ζ + W) := by
    simp only [conformalReeb, G, W, sub_eq_add_neg]
  rw [hreeb, map_smul, LinearMap.smul_apply]
  suffices h0 : extDerivOneForm ((u : A) • P.θ) (P.ζ + W) Y = 0 by rw [h0, smul_zero]
  rw [extDerivOneForm_apply]
  have hθY : ((u : A) • P.θ) Y = 0 := by simp [hY]
  have hθZW : ((u : A) • P.θ) (P.ζ + W) = (u : A) := by simp [hWθ]
  have hbr : ((u : A) • P.θ) ⁅P.ζ + W, Y⁆ = -(2 * (u : A) * P.g (P.J W) Y) := by
    simp only [LinearMap.smul_apply, smul_eq_mul, add_lie, map_add,
      P.θ_lie_ζ_of_θ_eq_zero hY, P.θ_lie_of_θ_eq_zero hWθ hY, P.Ω_apply]
    ring
  rw [hθY, hθZW, hbr, lie_zero, zero_sub, sub_neg_eq_add, hJW]
  have hgGY : P.g G Y = ⁅Y, (u : A)⁆ := by
    rw [F.g_horizGrad, P.horizProj_of_θ_eq_zero hY, extDerivFun_apply]
  have hlin : P.g ((⅟(2 : A) * (↑u⁻¹ : A)) • G) Y = (⅟(2 : A) * (↑u⁻¹ : A)) * ⁅Y, (u : A)⁆ := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hgGY]
  rw [hlin]
  calc -⁅Y, (u : A)⁆ + 2 * (u : A) * ((⅟(2 : A) * (↑u⁻¹ : A)) * ⁅Y, (u : A)⁆)
      = (-1 + (2 * ⅟(2 : A)) * ((u : A) * (↑u⁻¹ : A))) * ⁅Y, (u : A)⁆ := by ring
    _ = 0 := by rw [mul_invOf_self, Units.mul_inv]; ring

/-- **Lee Conformal Rescaling (`θ̂ = u • θ`)**: rescales a pseudohermitian structure `P` by any
unit `u : Aˣ`, tilting the Reeb vector field to `conformalReeb P F u`, keeping `ker θ̂ = ker θ`
and `J|_{ker θ}` unchanged, and rescaling the horizontal metric by `u`. -/
def conformalRescale [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) : Pseudohermitian R A L :=
  let θ' : L →ₗ[A] A := (u : A) • P.θ
  let ζ' : L := conformalReeb P F u
  let π' : L →ₗ[A] L := LinearMap.id - θ'.smulRight ζ'
  let J' : L →ₗ[A] L := P.J.comp π'
  let g' : LinearMap.BilinForm A L :=
    (u : A) • (P.g.comp π' π') + ((LinearMap.mul A A).comp θ').compl₂ θ'
  have hg' : ∀ v w : L, g' v w = (u : A) * P.g (π' v) (π' w) + θ' v * θ' w := fun _ _ ↦ rfl
  have hθζ : θ' ζ' = 1 := by
    simp [θ', ζ', Units.mul_inv]
  have hπζ : π' ζ' = 0 := by
    simp [π', hθζ]
  have hPθπ : ∀ v : L, P.θ (π' v) = 0 := fun v ↦ by
    simp only [π', θ', ζ', LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul, θ_conformalReeb]
    calc P.θ v - (u : A) * P.θ v * (↑u⁻¹ : A)
        = P.θ v * (1 - (u : A) * (↑u⁻¹ : A)) := by ring
      _ = 0 := by rw [Units.mul_inv, sub_self, mul_zero]
  have hθJ : ∀ v : L, θ' (J' v) = 0 := fun v ↦ by
    simp [θ', J', P.θ_J]
  have hπJ : ∀ v : L, π' (J' v) = J' v := fun v ↦ by
    simp [π', hθJ v]
  { θ := θ'
    ζ := ζ'
    J := J'
    g := g'
    θ_ζ := hθζ
    J_ζ := by simp [J', hπζ]
    J_apply_J := fun v ↦ by
      change P.J (π' (J' v)) = -v + θ' v • ζ'
      rw [hπJ v]
      change P.J (P.J (π' v)) = -v + θ' v • ζ'
      rw [P.J_apply_J, hPθπ v, zero_smul, add_zero]
      simp only [π', LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
      abel
    g_symm := fun v w ↦ by
      rw [hg', hg', P.g_symm (π' v) (π' w)]
      ring
    g_ζ := fun v ↦ by
      rw [hg', hπζ, hθζ, map_zero, mul_zero, zero_add, mul_one]
    g_J_J := fun v w ↦ by
      rw [hg', hg', hπJ v, hπJ w, hθJ v, zero_mul, add_zero]
      change (u : A) * P.g (P.J (π' v)) (P.J (π' w)) = _
      rw [P.g_J_J_of_θ_eq_zero (hPθπ v)]
      ring
    dθ_eq := fun v w ↦ by
      change extDerivOneForm θ' v w = 2 * g' (J' v) w
      have hv : v = π' v + θ' v • ζ' := by
        simp [π']
      have hw : w = π' w + θ' w • ζ' := by
        simp [π']
      have hZ_left : ∀ Y : L, P.θ Y = 0 → extDerivOneForm θ' ζ' Y = 0 := fun Y hY ↦
        extDeriv_conformal_reeb_horiz P F u hY
      have hZ_right : ∀ X : L, P.θ X = 0 → extDerivOneForm θ' X ζ' = 0 := fun X hX ↦ by
        rw [extDerivOneForm_skew, hZ_left X hX, neg_zero]
      have hZ_self : extDerivOneForm θ' ζ' ζ' = 0 := by
        simp [extDerivOneForm_apply]
      have hHH : extDerivOneForm θ' (π' v) (π' w) = (u : A) * (2 * P.g (P.J (π' v)) (π' w)) := by
        rw [extDerivOneForm_apply]
        have h1 : θ' (π' v) = 0 := by simp [θ', hPθπ v]
        have h2 : θ' (π' w) = 0 := by simp [θ', hPθπ w]
        rw [h1, h2, lie_zero, lie_zero, sub_zero, zero_sub]
        simp only [θ', LinearMap.smul_apply, smul_eq_mul,
          P.θ_lie_of_θ_eq_zero (hPθπ v) (hPθπ w), P.Ω_apply]
        ring
      have hLHS : extDerivOneForm θ' v w = (u : A) * (2 * P.g (P.J (π' v)) (π' w)) := by
        conv_lhs => rw [hv, hw]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hZ_left (π' w) (hPθπ w), hZ_right (π' v) (hPθπ v), hZ_self,
          mul_zero, add_zero, hHH]
      have hRHS : 2 * g' (J' v) w = (u : A) * (2 * P.g (P.J (π' v)) (π' w)) := by
        rw [hg', hπJ v, hθJ v, zero_mul, add_zero]
        change 2 * ((u : A) * P.g (P.J (π' v)) (π' w)) = _
        ring
      exact hLHS.trans hRHS.symm }

@[simp, grind =]
theorem conformalRescale_θ [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) : (conformalRescale P F u).θ = (u : A) • P.θ := by rfl

@[simp, grind =]
theorem conformalRescale_ζ [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) : (conformalRescale P F u).ζ = conformalReeb P F u := by rfl

/-- Conformal rescaling is independent of the auxiliary adapted horizontal frame `F`. -/
theorem conformalRescale_eq [Invertible (2 : A)] (P : Pseudohermitian R A L) {n₁ n₂ : ℕ}
    (F₁ : P.AdaptedFrame n₁) (F₂ : P.AdaptedFrame n₂) (u : Aˣ) :
    conformalRescale P F₁ u = conformalRescale P F₂ u := by
  have hζ := conformalReeb_eq P F₁ F₂ u
  ext v w
  · rfl
  · exact hζ
  · simp [conformalRescale, hζ]
  · simp [conformalRescale, hζ]

/-- Conformal rescaling preserves the contact distribution `ker θ`. -/
@[grind =]
theorem ker_θ_conformalRescale [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) :
    LinearMap.ker (conformalRescale P F u).θ = LinearMap.ker P.θ := by
  ext v
  simp only [LinearMap.mem_ker, conformalRescale_θ, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by simpa [← mul_assoc, Units.inv_mul] using congrArg ((↑u⁻¹ : A) * ·) h,
    fun h ↦ by rw [h, mul_zero]⟩

@[grind =]
theorem conformalRescale_θ_eq_zero_iff [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) {v : L} :
    (conformalRescale P F u).θ v = 0 ↔ P.θ v = 0 := by
  have h := SetLike.ext_iff.mp (ker_θ_conformalRescale P F u) v
  rwa [LinearMap.mem_ker, LinearMap.mem_ker] at h

/-- On `ker θ`, `conformalRescale` leaves `J` strictly unchanged. -/
theorem conformalRescale_J_of_θ_eq_zero [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) {X : L} (hX : P.θ X = 0) :
    (conformalRescale P F u).J X = P.J X := by
  simp [conformalRescale, hX]

/-- On `ker θ`, `conformalRescale` scales the horizontal Webster metric `g` by `u`. -/
theorem conformalRescale_g_of_θ_eq_zero [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) (u : Aˣ) {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    (conformalRescale P F u).g X Y = (u : A) * P.g X Y := by
  simp [conformalRescale, hX, hY]

/-- Rescaling by the unit `1 : Aˣ` is the identity on pseudohermitian structures. -/
@[simp, grind =]
theorem conformalRescale_one [Invertible (2 : A)] (P : Pseudohermitian R A L) {n : ℕ}
    (F : P.AdaptedFrame n) : conformalRescale P F 1 = P := by
  have hd1 : extDerivFun (L := L) (1 : A) = 0 := by
    ext v
    rw [extDerivFun_apply, LinearMap.zero_apply]
    have hleib := LieRinehartRing.leibniz_mul_right v (1 : A) (1 : A)
    simp only [mul_one, smul_eq_mul, one_mul] at hleib
    linear_combination -hleib
  have hG1 : F.horizGrad (extDerivFun (L := L) (1 : A)) = 0 := by
    rw [hd1]
    apply F.nondegenerate_g
    intro w
    rw [F.g_horizGrad, LinearMap.zero_apply]
  have hζ1 : conformalReeb P F 1 = P.ζ := by
    simp [conformalReeb, hG1]
  ext v w
  · simp
  · exact hζ1
  · change P.J (v - ((1 : A) • P.θ) v • conformalReeb P F 1) = P.J v
    rw [one_smul, hζ1, map_sub, map_smul, P.J_ζ, smul_zero, sub_zero]
  · change (1 : A) * P.g (v - ((1 : A) • P.θ) v • conformalReeb P F 1)
        (w - ((1 : A) • P.θ) w • conformalReeb P F 1) +
        ((1 : A) • P.θ) v * ((1 : A) • P.θ) w = P.g v w
    rw [one_smul, one_mul, hζ1, ← P.horizProj_apply, ← P.horizProj_apply,
      P.g_horizProj_left, P.g_horizProj_right, P.θ_horizProj]
    ring

/-- On horizontal vectors `X, Y ∈ ker θ`, the Nijenhuis tensor is strictly invariant under
arbitrary Lee conformal rescaling `θ̂ = u • θ`. -/
theorem nijenhuis_conformalRescale_of_θ_eq_zero [Invertible (2 : A)] (P : Pseudohermitian R A L)
    {n : ℕ} (F : P.AdaptedFrame n) (u : Aˣ) {X Y : L} (hX : P.θ X = 0) (hY : P.θ Y = 0) :
    (conformalRescale P F u).nijenhuis X Y = P.nijenhuis X Y := by
  have hJX : (conformalRescale P F u).J X = P.J X := conformalRescale_J_of_θ_eq_zero P F u hX
  have hJY : (conformalRescale P F u).J Y = P.J Y := conformalRescale_J_of_θ_eq_zero P F u hY
  have hsum : P.θ (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) = 0 := P.θ_lie_J_add_lie_J hX hY
  have hJsum : (conformalRescale P F u).J (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) =
      P.J (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) :=
    conformalRescale_J_of_θ_eq_zero P F u hsum
  calc (conformalRescale P F u).nijenhuis X Y
      = ⁅P.J X, P.J Y⁆ - ⁅X, Y⁆ -
          (conformalRescale P F u).J (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) := by
        rw [pseudohermitian_nijenhuis_eq, hJX, hJY, map_add]; abel
    _ = ⁅P.J X, P.J Y⁆ - ⁅X, Y⁆ - P.J (⁅P.J X, Y⁆ + ⁅X, P.J Y⁆) := by rw [hJsum]
    _ = P.nijenhuis X Y := by rw [pseudohermitian_nijenhuis_eq, map_add]; abel

/-- Formal CR integrability is invariant under arbitrary Lee conformal rescaling `θ̂ = u • θ`. -/
@[simp, grind =]
theorem isIntegrable_conformalRescale_iff [Invertible (2 : A)] (P : Pseudohermitian R A L)
    {n : ℕ} (F : P.AdaptedFrame n) (u : Aˣ) :
    (conformalRescale P F u).IsIntegrable ↔ P.IsIntegrable := by
  rw [(conformalRescale P F u).isIntegrable_iff_nijenhuis_eq_zero,
    P.isIntegrable_iff_nijenhuis_eq_zero]
  constructor
  · intro h X Y hX hY
    rw [← nijenhuis_conformalRescale_of_θ_eq_zero P F u hX hY]
    exact h X Y ((conformalRescale_θ_eq_zero_iff P F u).mpr hX)
      ((conformalRescale_θ_eq_zero_iff P F u).mpr hY)
  · intro h X Y hX hY
    have hX' : P.θ X = 0 := (conformalRescale_θ_eq_zero_iff P F u).mp hX
    have hY' : P.θ Y = 0 := (conformalRescale_θ_eq_zero_iff P F u).mp hY
    rw [nijenhuis_conformalRescale_of_θ_eq_zero P F u hX' hY']
    exact h X Y hX' hY'

/-- **CR Gauge Invariance**: the underlying integrable `CRStructure` `(ker θ, J|_{ker θ})` is
strictly invariant under arbitrary Lee conformal contact rescaling `θ̂ = u • θ`. -/
@[simp, grind =]
theorem ofPseudohermitian_conformalRescale [Invertible (2 : A)] (P : Pseudohermitian R A L)
    {n : ℕ} (F : P.AdaptedFrame n) (u : Aˣ) (hP : P.IsIntegrable) :
    CRStructure.ofPseudohermitian (conformalRescale P F u)
        ((isIntegrable_conformalRescale_iff P F u).mpr hP) =
      CRStructure.ofPseudohermitian P hP := by
  refine CRStructure.ext (ker_θ_conformalRescale P F u) fun x hx ↦ ?_
  simp only [CRStructure.coe_ofPseudohermitian_J]
  exact conformalRescale_J_of_θ_eq_zero P F u
    ((conformalRescale_θ_eq_zero_iff P F u).mp hx)

end ConformalRescale

/-! ### 3. Strictly Pseudoconvex and Pseudo-Einstein Structures -/

section StrictlyPseudoconvexAndEinstein

/-- Strict pseudoconvexity (positive-definiteness of the Levi metric `g` on horizontal nonzero
vectors `X ∈ ker θ \ {0}`) over an ordered commutative ring `A`. -/
def IsStrictlyPseudoconvex {R A L : Type*} [CommRing R] [CommRing A] [PartialOrder A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] (P : Pseudohermitian R A L) : Prop :=
  ∀ X : L, P.θ X = 0 → X ≠ 0 → 0 < P.g X X

theorem isStrictlyPseudoconvex_iff {R A L : Type*} [CommRing R] [CommRing A] [PartialOrder A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] (P : Pseudohermitian R A L) :
    IsStrictlyPseudoconvex P ↔ ∀ X : L, P.θ X = 0 → X ≠ 0 → 0 < P.g X X := Iff.rfl

/-- The standard `3`-dimensional Heisenberg pseudohermitian model is strictly pseudoconvex. -/
theorem isStrictlyPseudoconvex_heisenberg3Pseudohermitian :
    IsStrictlyPseudoconvex heisenberg3Pseudohermitian := by
  rintro ⟨ux, uy, ut⟩ hu hne
  rw [heisenberg3Pseudohermitian_θ] at hu
  rw [heisenberg3Pseudohermitian_g]
  dsimp only at hu ⊢
  subst hu
  by_contra hle
  push Not at hle
  have hx : ux = 0 := by nlinarith [sq_nonneg ux, sq_nonneg uy]
  have hy : uy = 0 := by nlinarith [sq_nonneg ux, sq_nonneg uy]
  subst hx; subst hy
  exact hne rfl

/-- Reversing the horizontal Levi signature on `Heisenberg3` refutes strict pseudoconvexity. -/
theorem not_isStrictlyPseudoconvex_negHoriz_heisenberg3 :
    ¬ IsStrictlyPseudoconvex heisenberg3Pseudohermitian.negHoriz := by
  intro h
  have hθ : heisenberg3Pseudohermitian.negHoriz.θ Heisenberg3.e0 = 0 := by
    rw [Pseudohermitian.negHoriz_θ, heisenberg3Pseudohermitian_θ, Heisenberg3.e0_def]
  have hne : Heisenberg3.e0 ≠ 0 := by
    intro heq
    have hx := congrArg Heisenberg3.x heq
    simp [Heisenberg3.e0_def, Heisenberg3.zero_x] at hx
  have hpos := h Heisenberg3.e0 hθ hne
  rw [Pseudohermitian.negHoriz_g, heisenberg3Pseudohermitian_θ, heisenberg3Pseudohermitian_g,
    Heisenberg3.e0_def] at hpos
  norm_num at hpos

/-- **Lee's Pseudo-Einstein Condition**: the Tanaka–Webster Ricci tensor `F.ricci conn` is a
scalar multiple `c • P.g` on the horizontal distribution `ker θ`. -/
def IsPseudoEinstein {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {P : Pseudohermitian R A L} {n : ℕ}
    (F : P.AdaptedFrame n) (conn : Connection R A L L) (c : A) : Prop :=
  ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 → F.ricci conn X Y = c * P.g X Y

theorem isPseudoEinstein_iff {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {P : Pseudohermitian R A L} {n : ℕ}
    (F : P.AdaptedFrame n) (conn : Connection R A L L) (c : A) :
    IsPseudoEinstein F conn c ↔
      ∀ X Y : L, P.θ X = 0 → P.θ Y = 0 → F.ricci conn X Y = c * P.g X Y := Iff.rfl

/-- On any pseudo-Einstein structure of CR dimension `n` with proportionality factor `c`, the
Tanaka–Webster scalar curvature equals `2 * n * c`. -/
theorem scal_eq_of_isPseudoEinstein {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {P : Pseudohermitian R A L} {n : ℕ}
    {F : P.AdaptedFrame n} {conn : Connection R A L L} {c : A}
    (hPE : IsPseudoEinstein F conn c) : F.scal conn = 2 * (n : A) * c := by
  rw [F.scal_def, F.horizTrace_def]
  have hsum : ∀ i : Fin n,
      F.sign i * (F.ricci conn (F.e i) (F.e i) + F.ricci conn (P.J (F.e i)) (P.J (F.e i))) =
        2 * c := by
    intro i
    have he : P.θ (F.e i) = 0 := F.θ_e i
    have hJe : P.θ (P.J (F.e i)) = 0 := P.θ_J (F.e i)
    have hgee : P.g (F.e i) (F.e i) = F.sign i := by simp [F.g_e_e]
    have hgJJ : P.g (P.J (F.e i)) (P.J (F.e i)) = F.sign i := by simp [F.g_Je_Je]
    rw [hPE (F.e i) (F.e i) he he, hPE (P.J (F.e i)) (P.J (F.e i)) hJe hJe, hgee, hgJJ]
    calc F.sign i * (c * F.sign i + c * F.sign i)
        = 2 * c * (F.sign i * F.sign i) := by ring
      _ = 2 * c := by rw [F.sign_sq i, mul_one]
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The flat Tanaka–Webster connection on `Heisenberg3` is pseudo-Einstein with factor `0`. -/
theorem isPseudoEinstein_heisenberg3FlatConn :
    IsPseudoEinstein heisenberg3Frame heisenberg3FlatConn 0 := by
  intro X Y _ _
  rw [zero_mul, heisenberg3Frame.ricci_apply, heisenberg3Frame.horizTrace_def]
  simp [Pseudohermitian.curv_def, Connection.curvatureEnd_apply, heisenberg3FlatConn_apply]

end StrictlyPseudoconvexAndEinstein

/-! ### 4. Division-Free Chern–Moser Fourth-Order Pseudohermitian Curvature Operator -/

section ChernMoserCurvature

variable {A : Type*} [CommRing A]

/-- Signed horizontal Ricci contraction `∑ γ, sign γ * T α β γ γ` of a fourth-order tensor `T`. -/
@[expose] def signedRicciTrace {n : ℕ} (sign : Fin n → A)
    (T : Fin n → Fin n → Fin n → Fin n → A) (α β : Fin n) : A :=
  ∑ γ : Fin n, sign γ * T α β γ γ

/-- Signed horizontal scalar trace `∑ α, sign α * signedRicciTrace sign T α α`. -/
@[expose] def signedScalarTrace {n : ℕ} (sign : Fin n → A)
    (T : Fin n → Fin n → Fin n → Fin n → A) : A :=
  ∑ α : Fin n, sign α * signedRicciTrace sign T α α

/-- Signed diagonal Levi Kronecker symbol `h_{α β} = sign α * δ_{α β}`. -/
@[expose] def signedLeviDelta {n : ℕ} (sign : Fin n → A) (α β : Fin n) : A :=
  if α = β then sign α else 0

@[simp, grind =]
theorem signedLeviDelta_self {n : ℕ} (sign : Fin n → A) (α : Fin n) :
    signedLeviDelta sign α α = sign α := by
  simp [signedLeviDelta]

theorem signedLeviDelta_symm {n : ℕ} (sign : Fin n → A) (α β : Fin n) :
    signedLeviDelta sign α β = signedLeviDelta sign β α := by
  by_cases h : α = β
  · subst h; rfl
  · simp [signedLeviDelta, h, Ne.symm h]

/-- **Webster's Division-Free Fourth-Order Chern–Moser Operator** `(n + 1)(n + 2) S_{α β γ δ}`
on fourth-order tensors `T` with Levi signature `sign : Fin n → A` (`sign i ^ 2 = 1`). -/
@[expose] def clearedChernMoserOp {n : ℕ} (sign : Fin n → A)
    (T : Fin n → Fin n → Fin n → Fin n → A) (α β γ δ : Fin n) : A :=
  ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * T α β γ δ -
    ((n + 1 : ℕ) : A) *
      (signedRicciTrace sign T α β * signedLeviDelta sign γ δ +
        signedRicciTrace sign T γ β * signedLeviDelta sign α δ +
        signedRicciTrace sign T α δ * signedLeviDelta sign γ β +
        signedRicciTrace sign T γ δ * signedLeviDelta sign α β) +
    signedScalarTrace sign T *
      (signedLeviDelta sign α β * signedLeviDelta sign γ δ +
        signedLeviDelta sign α δ * signedLeviDelta sign γ β)

@[simp, grind =]
theorem clearedChernMoserOp_zero {n : ℕ} (sign : Fin n → A) (α β γ δ : Fin n) :
    clearedChernMoserOp sign (0 : Fin n → Fin n → Fin n → Fin n → A) α β γ δ = 0 := by
  simp [clearedChernMoserOp, signedRicciTrace, signedScalarTrace]

theorem clearedChernMoserOp_add {n : ℕ} (sign : Fin n → A)
    (T₁ T₂ : Fin n → Fin n → Fin n → Fin n → A) (α β γ δ : Fin n) :
    clearedChernMoserOp sign (T₁ + T₂) α β γ δ =
      clearedChernMoserOp sign T₁ α β γ δ + clearedChernMoserOp sign T₂ α β γ δ := by
  have hric : ∀ a b, signedRicciTrace sign (T₁ + T₂) a b =
      signedRicciTrace sign T₁ a b + signedRicciTrace sign T₂ a b := fun a b ↦ by
    simp only [signedRicciTrace, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hscal : signedScalarTrace sign (T₁ + T₂) =
      signedScalarTrace sign T₁ + signedScalarTrace sign T₂ := by
    simp only [signedScalarTrace, hric, mul_add, Finset.sum_add_distrib]
  simp only [clearedChernMoserOp, Pi.add_apply, hric, hscal]
  ring

theorem clearedChernMoserOp_smul {n : ℕ} (sign : Fin n → A) (c : A)
    (T : Fin n → Fin n → Fin n → Fin n → A) (α β γ δ : Fin n) :
    clearedChernMoserOp sign (c • T) α β γ δ = c * clearedChernMoserOp sign T α β γ δ := by
  have hric : ∀ a b, signedRicciTrace sign (c • T) a b = c * signedRicciTrace sign T a b :=
    fun a b ↦ by
      simp only [signedRicciTrace, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hscal : signedScalarTrace sign (c • T) = c * signedScalarTrace sign T := by
    simp only [signedScalarTrace, hric, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [clearedChernMoserOp, Pi.smul_apply, smul_eq_mul, hric, hscal]
  ring

/-- Bi-symmetry of a fourth-order tensor `T` in `(1, 3)` and `(2, 4)` (`T α β γ δ = T γ β α δ`
and `T α β γ δ = T α δ γ β`). -/
@[expose] def IsBiSymmetric {n : ℕ} (T : Fin n → Fin n → Fin n → Fin n → A) : Prop :=
  (∀ α β γ δ, T α β γ δ = T γ β α δ) ∧ (∀ α β γ δ, T α β γ δ = T α δ γ β)

/-- `clearedChernMoserOp` preserves bi-symmetry in `(α, γ)` and `(β, δ)`. -/
theorem isBiSymmetric_clearedChernMoserOp {n : ℕ} (sign : Fin n → A)
    {T : Fin n → Fin n → Fin n → Fin n → A} (hT : IsBiSymmetric T) :
    IsBiSymmetric (clearedChernMoserOp sign T) := by
  refine ⟨fun α β γ δ ↦ ?_, fun α β γ δ ↦ ?_⟩
  · simp only [clearedChernMoserOp, hT.1 α β γ δ]
    ring
  · simp only [clearedChernMoserOp, hT.2 α β γ δ, signedLeviDelta_symm sign γ δ,
      signedLeviDelta_symm sign α δ, signedLeviDelta_symm sign γ β,
      signedLeviDelta_symm sign α β]
    ring

/-- **Exact Trace-Freeness of the Chern–Moser Operator**: for any bi-symmetric tensor `T` and any
Levi signature `sign` satisfying `sign i * sign i = 1`, all signed Ricci contractions of
`clearedChernMoserOp sign T` vanish identically over any commutative ring `A`. -/
theorem signedRicciTrace_clearedChernMoserOp_eq_zero {n : ℕ} (sign : Fin n → A)
    (hsign : ∀ i : Fin n, sign i * sign i = 1)
    {T : Fin n → Fin n → Fin n → Fin n → A} (_hT : IsBiSymmetric T) (α β : Fin n) :
    signedRicciTrace sign (clearedChernMoserOp sign T) α β = 0 := by
  have hsum_h : ∑ γ : Fin n, sign γ * signedLeviDelta sign γ γ = (n : A) := by
    simp_rw [signedLeviDelta_self, hsign, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hsum_kr1 : ∀ (f : Fin n → A) (a : Fin n),
      ∑ γ : Fin n, sign γ * (f γ * signedLeviDelta sign a γ) = f a := by
    intro f a
    have hite : ∀ γ : Fin n, sign γ * (f γ * signedLeviDelta sign a γ) =
        if γ = a then sign a * sign a * f a else 0 := by
      intro γ
      by_cases h : γ = a
      · subst h; simp [signedLeviDelta]; ring
      · simp [signedLeviDelta, Ne.symm h, h]
    simp_rw [hite]
    simp [hsign a]
  have hsum_kr2 : ∀ (f : Fin n → A) (b : Fin n),
      ∑ γ : Fin n, sign γ * (f γ * signedLeviDelta sign γ b) = f b := by
    intro f b
    simpa only [signedLeviDelta_symm sign _ b] using hsum_kr1 f b
  unfold signedRicciTrace clearedChernMoserOp
  have hexp : ∀ γ : Fin n,
      sign γ * (((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * T α β γ γ -
        ((n + 1 : ℕ) : A) *
          (signedRicciTrace sign T α β * signedLeviDelta sign γ γ +
            signedRicciTrace sign T γ β * signedLeviDelta sign α γ +
            signedRicciTrace sign T α γ * signedLeviDelta sign γ β +
            signedRicciTrace sign T γ γ * signedLeviDelta sign α β) +
        signedScalarTrace sign T *
          (signedLeviDelta sign α β * signedLeviDelta sign γ γ +
            signedLeviDelta sign α γ * signedLeviDelta sign γ β)) =
      ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * (sign γ * T α β γ γ) -
        ((n + 1 : ℕ) : A) * signedRicciTrace sign T α β * (sign γ * signedLeviDelta sign γ γ) -
        ((n + 1 : ℕ) : A) * (sign γ * (signedRicciTrace sign T γ β * signedLeviDelta sign α γ)) -
        ((n + 1 : ℕ) : A) * (sign γ * (signedRicciTrace sign T α γ * signedLeviDelta sign γ β)) -
        ((n + 1 : ℕ) : A) * signedLeviDelta sign α β * (sign γ * signedRicciTrace sign T γ γ) +
        signedScalarTrace sign T * signedLeviDelta sign α β *
          (sign γ * signedLeviDelta sign γ γ) +
        signedScalarTrace sign T *
          (sign γ * (signedLeviDelta sign α γ * signedLeviDelta sign γ β)) := fun γ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum_h, hsum_kr1 (fun γ ↦ signedRicciTrace sign T γ β) α,
    hsum_kr2 (fun γ ↦ signedRicciTrace sign T α γ) β,
    hsum_kr2 (fun γ ↦ signedLeviDelta sign α γ) β]
  change ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) * signedRicciTrace sign T α β -
    ((n + 1 : ℕ) : A) * signedRicciTrace sign T α β * (n : A) -
    ((n + 1 : ℕ) : A) * signedRicciTrace sign T α β -
    ((n + 1 : ℕ) : A) * signedRicciTrace sign T α β -
    ((n + 1 : ℕ) : A) * signedLeviDelta sign α β * signedScalarTrace sign T +
    signedScalarTrace sign T * signedLeviDelta sign α β * (n : A) +
    signedScalarTrace sign T * signedLeviDelta sign α β = 0
  push_cast
  ring

/-- **Dimension-One Vanishing (`n = 1`)**: on any `3`-dimensional CR manifold (`n = 1`), the
fourth-order Chern–Moser curvature operator vanishes identically for every tensor `T`. -/
@[simp, grind =]
theorem clearedChernMoserOp_one_eq_zero (sign : Fin 1 → A)
    (hsign : ∀ i : Fin 1, sign i * sign i = 1) (T : Fin 1 → Fin 1 → Fin 1 → Fin 1 → A)
    (α β γ δ : Fin 1) : clearedChernMoserOp sign T α β γ δ = 0 := by
  fin_cases α; fin_cases β; fin_cases γ; fin_cases δ
  simp only [clearedChernMoserOp, signedRicciTrace, signedScalarTrace, Fin.sum_univ_one,
    signedLeviDelta_self]
  have hs := hsign 0
  push_cast
  linear_combination (2 * sign 0 * sign 0 - 6) * T 0 0 0 0 * hs

/-- **Higher-Dimensional Non-Vanishing (`n ≥ 2`)**: for every CR dimension `n ≥ 2`, there exists a
real bi-symmetric fourth-order tensor whose Chern–Moser curvature is nonzero. -/
theorem exists_clearedChernMoserOp_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : Fin n → Fin n → Fin n → Fin n → ℝ) (α β γ δ : Fin n),
      IsBiSymmetric T ∧ clearedChernMoserOp (fun _ ↦ (1 : ℝ)) T α β γ δ ≠ 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let T : Fin n → Fin n → Fin n → Fin n → ℝ := fun α β γ δ ↦
    if α = i0 ∧ β = i0 ∧ γ = i0 ∧ δ = i0 then 1 else 0
  refine ⟨T, i0, i0, i1, i1, ⟨fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩, ?_⟩
  · simp only [T]; split_ifs with h1 h2 <;> tauto
  · simp only [T]; split_ifs with h1 h2 <;> tauto
  · have hT01 : T i0 i0 i1 i1 = 0 := by simp [T, h01.symm]
    have hric00 : signedRicciTrace (fun _ ↦ (1 : ℝ)) T i0 i0 = 1 := by
      unfold signedRicciTrace
      rw [Finset.sum_eq_single i0]
      · simp [T]
      · intro b _ hb; simp [T, hb]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hric11 : signedRicciTrace (fun _ ↦ (1 : ℝ)) T i1 i1 = 0 := by
      unfold signedRicciTrace
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [T, h01.symm]
    have hscal : signedScalarTrace (fun _ ↦ (1 : ℝ)) T = 1 := by
      unfold signedScalarTrace
      rw [Finset.sum_eq_single i0]
      · simp [hric00]
      · intro a _ ha
        have : signedRicciTrace (fun _ ↦ (1 : ℝ)) T a a = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [T, ha]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hd00 : signedLeviDelta (fun _ : Fin n ↦ (1 : ℝ)) i0 i0 = 1 := by simp [signedLeviDelta]
    have hd11 : signedLeviDelta (fun _ : Fin n ↦ (1 : ℝ)) i1 i1 = 1 := by simp [signedLeviDelta]
    have hd01 : signedLeviDelta (fun _ : Fin n ↦ (1 : ℝ)) i0 i1 = 0 := by
      simp [signedLeviDelta, h01]
    have hd10 : signedLeviDelta (fun _ : Fin n ↦ (1 : ℝ)) i1 i0 = 0 := by
      simp [signedLeviDelta, h01.symm]
    rw [clearedChernMoserOp, hT01, hric00, hric11, hscal, hd00, hd11, hd01, hd10]
    push_cast
    have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith

end ChernMoserCurvature

section PseudohermitianChernMoser

/-- Symmetrized holomorphic `(1, 1)`-curvature component attached to an adapted horizontal frame
`F : P.AdaptedFrame n` and a connection `conn`. -/
@[expose]
def symmHolomorphicCurv {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {P : Pseudohermitian R A L} {n : ℕ}
    (F : P.AdaptedFrame n) (conn : Connection R A L L) (α β γ δ : Fin n) : A :=
  (P.curv conn (F.e α) (P.J (F.e β)) (P.J (F.e γ)) (F.e δ) +
    P.curv conn (F.e γ) (P.J (F.e β)) (P.J (F.e α)) (F.e δ)) +
  (P.curv conn (F.e α) (P.J (F.e δ)) (P.J (F.e γ)) (F.e β) +
    P.curv conn (F.e γ) (P.J (F.e δ)) (P.J (F.e α)) (F.e β))

theorem isBiSymmetric_symmHolomorphicCurv {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {P : Pseudohermitian R A L} {n : ℕ}
    (F : P.AdaptedFrame n) (conn : Connection R A L L) :
    IsBiSymmetric (symmHolomorphicCurv F conn) :=
  ⟨fun α β γ δ ↦ by simp only [symmHolomorphicCurv]; ring,
   fun α β γ δ ↦ by simp only [symmHolomorphicCurv]; ring⟩

/-- **Pseudohermitian Chern–Moser Curvature** on an adapted frame `F : P.AdaptedFrame n`. -/
@[expose]
def pseudohermitianChernMoser {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {P : Pseudohermitian R A L} {n : ℕ}
    (F : P.AdaptedFrame n) (conn : Connection R A L L) : Fin n → Fin n → Fin n → Fin n → A :=
  clearedChernMoserOp F.sign (symmHolomorphicCurv F conn)

theorem signedRicciTrace_pseudohermitianChernMoser_eq_zero {R A L : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {P : Pseudohermitian R A L} {n : ℕ}
    (F : P.AdaptedFrame n) (conn : Connection R A L L) (α β : Fin n) :
    signedRicciTrace F.sign (pseudohermitianChernMoser F conn) α β = 0 :=
  signedRicciTrace_clearedChernMoserOp_eq_zero F.sign F.sign_sq
    (isBiSymmetric_symmHolomorphicCurv F conn) α β

@[simp, grind =]
theorem pseudohermitianChernMoser_heisenberg3FlatConn (α β γ δ : Fin 1) :
    pseudohermitianChernMoser heisenberg3Frame heisenberg3FlatConn α β γ δ = 0 :=
  clearedChernMoserOp_one_eq_zero heisenberg3Frame.sign heisenberg3Frame.sign_sq _ α β γ δ

end PseudohermitianChernMoser

/-! ### 5. Heisenberg Group Skew Coordinates and Global Sphere–Hyperquadric Cayley Equivalence -/

section HeisenbergAndCayley

/-- Polynomial equivalence between polarized `TauCeti.HeisenbergGroup R` coordinates `(x, y, z)`
and skew-symmetric CR Heisenberg coordinates `(x, y, t)` with `t = 2 * z - x * y` when `2` is
invertible in `R`. -/
def heisenbergGroupToSkew (R : Type*) [CommRing R] [Invertible (2 : R)] :
    HeisenbergGroup R ≃ R × R × R where
  toFun a := (a.x, a.y, 2 * a.z - a.x * a.y)
  invFun p := ⟨p.1, p.2.1, ⅟(2 : R) * (p.2.2 + p.1 * p.2.1)⟩
  left_inv := fun ⟨x, y, z⟩ ↦ by
    simp only [HeisenbergGroup.mk.injEq, true_and]
    calc ⅟(2 : R) * (2 * z - x * y + x * y)
        = (⅟(2 : R) * 2) * z := by ring
      _ = z := by rw [invOf_mul_self, one_mul]
  right_inv := fun ⟨x, y, t⟩ ↦ by
    simp only [Prod.mk.injEq, true_and]
    calc 2 * (⅟(2 : R) * (t + x * y)) - x * y
        = (2 * ⅟(2 : R)) * (t + x * y) - x * y := by ring
      _ = t := by rw [mul_invOf_self]; ring

@[simp, grind =]
theorem heisenbergGroupToSkew_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (a : HeisenbergGroup R) :
    heisenbergGroupToSkew R a = (a.x, a.y, 2 * a.z - a.x * a.y) := by rfl

/-- Under `heisenbergGroupToSkew`, group multiplication in `HeisenbergGroup R` becomes the
standard CR Heisenberg group law `(x₁ + x₂, y₁ + y₂, t₁ + t₂ + (x₁ * y₂ - x₂ * y₁))`. -/
theorem heisenbergGroupToSkew_mul {R : Type*} [CommRing R] [Invertible (2 : R)]
    (a b : HeisenbergGroup R) :
    heisenbergGroupToSkew R (a * b) =
      (a.x + b.x, a.y + b.y,
        (2 * a.z - a.x * a.y) + (2 * b.z - b.x * b.y) + (a.x * b.y - b.x * a.y)) := by
  simp only [heisenbergGroupToSkew_apply, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y,
    HeisenbergGroup.mul_z]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ring

open scoped commutatorElement in
/-- Under `heisenbergGroupToSkew` over `ℝ`, the group commutator `⁅a, b⁆` in `HeisenbergGroup ℝ`
has vertical coordinate `2 * (a.x * b.y - b.x * a.y)`, matching the opposite of the Lie bracket on
`TauCeti.Heisenberg3`. -/
theorem heisenbergGroupToSkew_commutator_eq_neg_heisenberg3_bracket
    (a b : HeisenbergGroup ℝ) :
    (heisenbergGroupToSkew ℝ ⁅a, b⁆).2.2 =
      -(⁅(⟨a.x, a.y, 0⟩ : Heisenberg3), (⟨b.x, b.y, 0⟩ : Heisenberg3)⁆.t) := by
  rw [heisenbergGroupToSkew_apply, HeisenbergGroup.commutatorElement_eq, Heisenberg3.bracket_t]
  dsimp only
  ring

/-- The punctured unit sphere `{(Z, W) ∈ ℂⁿ × ℂ | ∑ ‖Z_j‖² + ‖W‖² = 1 ∧ W ≠ 1}` in `ℂ^{n+1}`. -/
def puncturedComplexUnitSphere (n : ℕ) : Set ((Fin n → ℂ) × ℂ) :=
  {q | (∑ j : Fin n, ‖q.1 j‖ ^ 2) + ‖q.2‖ ^ 2 = 1 ∧ q.2 ≠ 1}

@[simp, grind =]
theorem mem_puncturedComplexUnitSphere_iff {n : ℕ} {q : (Fin n → ℂ) × ℂ} :
    q ∈ puncturedComplexUnitSphere n ↔
      (∑ j : Fin n, ‖q.1 j‖ ^ 2) + ‖q.2‖ ^ 2 = 1 ∧ q.2 ≠ 1 := Iff.rfl

/-- South pole `(0, -1)` belongs to `puncturedComplexUnitSphere n`. -/
theorem southPole_mem_puncturedComplexUnitSphere (n : ℕ) :
    ((0 : Fin n → ℂ), (-1 : ℂ)) ∈ puncturedComplexUnitSphere n := by
  simp only [mem_puncturedComplexUnitSphere_iff, Pi.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, norm_neg, norm_one,
    one_pow, zero_add, true_and]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

/-- Forward inverse-Cayley map from `ℂⁿ × ℂ` (Heisenberg coordinates `(z, w)`) to the complex
sphere `(2 i z / (w + i), (w - i) / (w + i))`. -/
@[expose] def cayleyToSphere (n : ℕ) (p : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ :=
  (fun j ↦ 2 * Complex.I * p.1 j / (p.2 + Complex.I), (p.2 - Complex.I) / (p.2 + Complex.I))

/-- Forward Cayley stereographic projection from `ℂⁿ × ℂ` (sphere coordinates `(Z, W)`) to
Heisenberg hyperquadric coordinates `(Z / (1 - W), i (1 + W) / (1 - W))`. -/
@[expose] def cayleyFromSphere (n : ℕ) (q : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ :=
  (fun j ↦ q.1 j / (1 - q.2), Complex.I * (1 + q.2) / (1 - q.2))

private lemma im_eq_sum_norm_sq_of_mem_heisenbergPseudosphere {n : ℕ} {p : (Fin n → ℂ) × ℂ}
    (hp : p ∈ heisenbergPseudosphere n 0) : p.2.im = ∑ j : Fin n, ‖p.1 j‖ ^ 2 := by
  rw [mem_heisenbergPseudosphere_iff] at hp
  have him0 := congrArg Complex.im hp
  have hsum : (∑ j : Fin n, heisenbergSign 0 j * p.1 j * star (p.1 j)) =
      (((∑ j : Fin n, ‖p.1 j‖ ^ 2 : ℝ)) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heisenbergSign_zero, one_mul, Complex.star_def, Complex.mul_conj']
  rw [hsum] at him0
  simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at him0
  linarith

/-- For every point `p` on the strictly pseudoconvex Heisenberg hyperquadric
`heisenbergPseudosphere n 0`, one has `Im(p.2) = ∑ j, ‖p.1 j‖² ≥ 0`, hence `p.2 + i ≠ 0`. -/
theorem add_I_ne_zero_of_mem_heisenbergPseudosphere {n : ℕ} {p : (Fin n → ℂ) × ℂ}
    (hp : p ∈ heisenbergPseudosphere n 0) : p.2 + Complex.I ≠ 0 := by
  have him := im_eq_sum_norm_sq_of_mem_heisenbergPseudosphere hp
  intro h0
  have him1 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him1
  have hnn : 0 ≤ ∑ j : Fin n, ‖p.1 j‖ ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

theorem cayleyToSphere_mem_puncturedComplexUnitSphere {n : ℕ} {p : (Fin n → ℂ) × ℂ}
    (hp : p ∈ heisenbergPseudosphere n 0) :
    cayleyToSphere n p ∈ puncturedComplexUnitSphere n := by
  have hden : p.2 + Complex.I ≠ 0 := add_I_ne_zero_of_mem_heisenbergPseudosphere hp
  have hdnorm : ‖p.2 + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  have him := im_eq_sum_norm_sq_of_mem_heisenbergPseudosphere hp
  refine ⟨?_, ?_⟩
  · simp only [cayleyToSphere, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      div_pow]
    have hnum_sum : (∑ j : Fin n, (2 * ‖p.1 j‖) ^ 2 / ‖p.2 + Complex.I‖ ^ 2) =
        (4 * ∑ j : Fin n, ‖p.1 j‖ ^ 2) / ‖p.2 + Complex.I‖ ^ 2 := by
      rw [← Finset.sum_div, Finset.mul_sum]
      refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hnum_sum, ← add_div, div_eq_one_iff_eq hdnorm]
    have h1 : ‖p.2 - Complex.I‖ ^ 2 = p.2.re ^ 2 + (p.2.im - 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have h2 : ‖p.2 + Complex.I‖ ^ 2 = p.2.re ^ 2 + (p.2.im + 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [h1, h2, ← him]
    ring
  · simp only [cayleyToSphere]
    intro h1
    have hsub : p.2 - Complex.I = p.2 + Complex.I := (div_eq_one_iff_eq hden).mp h1
    have him_eq := congrArg Complex.im hsub
    simp at him_eq
    linarith

theorem cayleyFromSphere_mem_heisenbergPseudosphere {n : ℕ} {q : (Fin n → ℂ) × ℂ}
    (hq : q ∈ puncturedComplexUnitSphere n) :
    cayleyFromSphere n q ∈ heisenbergPseudosphere n 0 := by
  rcases hq with ⟨hsph, hne⟩
  have h1W : 1 - q.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [mem_heisenbergPseudosphere_iff]
  simp only [cayleyFromSphere, heisenbergSign_zero, one_mul]
  have hsum : (∑ j : Fin n, q.1 j / (1 - q.2) * star (q.1 j / (1 - q.2))) =
      (((∑ j : Fin n, ‖q.1 j‖ ^ 2) / ‖1 - q.2‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ j : Fin n, q.1 j / (1 - q.2) * star (q.1 j / (1 - q.2)) =
        (((‖q.1 j‖ ^ 2 / ‖1 - q.2‖ ^ 2 : ℝ)) : ℂ) := fun j ↦ by
      rw [star_div₀, div_mul_div_comm, Complex.star_def, Complex.mul_conj', Complex.mul_conj']
      push_cast
      rfl
    simp_rw [hterm]
    push_cast
    exact (Finset.sum_div _ _ _).symm
  rw [hsum]
  have hsum_eq : ∑ j : Fin n, ‖q.1 j‖ ^ 2 = 1 - ‖q.2‖ ^ 2 := by linarith
  rw [hsum_eq]
  set w : ℂ := Complex.I * (1 + q.2) / (1 - q.2)
  have hdiv : w = Complex.I * (1 + q.2) * star (1 - q.2) / ((‖1 - q.2‖ ^ 2 : ℝ) : ℂ) := by
    have hc : ((‖1 - q.2‖ ^ 2 : ℝ) : ℂ) = (1 - q.2) * star (1 - q.2) := by
      rw [Complex.star_def, Complex.mul_conj']
      push_cast
      rfl
    rw [hc, mul_div_mul_right _ _ (star_ne_zero.mpr h1W)]
  have hw_im : w.im = (1 - ‖q.2‖ ^ 2) / ‖1 - q.2‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_im]
    congr 1
    have hnsq : ‖q.2‖ ^ 2 = q.2.re ^ 2 + q.2.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnsq]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      star_sub, star_one, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  apply Complex.ext
  · rw [Complex.add_re, Complex.star_def, Complex.conj_re]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Complex.add_im, Complex.star_def, Complex.conj_im]
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hw_im]
    ring

theorem cayleyFromSphere_cayleyToSphere {n : ℕ} {p : (Fin n → ℂ) × ℂ}
    (hden : p.2 + Complex.I ≠ 0) : cayleyFromSphere n (cayleyToSphere n p) = p := by
  have h1W : 1 - (p.2 - Complex.I) / (p.2 + Complex.I) =
      2 * Complex.I / (p.2 + Complex.I) := by
    field_simp [hden]; ring
  have h1pW : 1 + (p.2 - Complex.I) / (p.2 + Complex.I) =
      2 * p.2 / (p.2 + Complex.I) := by
    field_simp [hden]; ring
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  ext j
  · simp only [cayleyFromSphere, cayleyToSphere, h1W]
    rw [div_div_div_cancel_right₀ hden]
    exact mul_div_cancel_left₀ (p.1 j) h2I
  · simp only [cayleyFromSphere, cayleyToSphere, h1W, h1pW]
    calc Complex.I * (2 * p.2 / (p.2 + Complex.I)) / (2 * Complex.I / (p.2 + Complex.I))
        = (2 * Complex.I * p.2 / (p.2 + Complex.I)) / (2 * Complex.I / (p.2 + Complex.I)) := by
          congr 1; ring
      _ = 2 * Complex.I * p.2 / (2 * Complex.I) := div_div_div_cancel_right₀ hden _ _
      _ = p.2 := mul_div_cancel_left₀ p.2 h2I

theorem cayleyToSphere_cayleyFromSphere {n : ℕ} {q : (Fin n → ℂ) × ℂ} (hne : q.2 ≠ 1) :
    cayleyToSphere n (cayleyFromSphere n q) = q := by
  have h1W : 1 - q.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsum : Complex.I * (1 + q.2) / (1 - q.2) + Complex.I =
      2 * Complex.I / (1 - q.2) := by
    field_simp [h1W]; ring
  have hdiff : Complex.I * (1 + q.2) / (1 - q.2) - Complex.I =
      2 * Complex.I * q.2 / (1 - q.2) := by
    field_simp [h1W]; ring
  ext j
  · simp only [cayleyToSphere, cayleyFromSphere, hsum]
    calc 2 * Complex.I * (q.1 j / (1 - q.2)) / (2 * Complex.I / (1 - q.2))
        = (2 * Complex.I * q.1 j / (1 - q.2)) / (2 * Complex.I / (1 - q.2)) := by
          congr 1; ring
      _ = 2 * Complex.I * q.1 j / (2 * Complex.I) := div_div_div_cancel_right₀ h1W _ _
      _ = q.1 j := mul_div_cancel_left₀ (q.1 j) h2I
  · simp only [cayleyToSphere, cayleyFromSphere, hsum, hdiff]
    rw [div_div_div_cancel_right₀ h1W]
    exact mul_div_cancel_left₀ q.2 h2I

/-- **Global Cayley Equivalence (`ℍ_n ≃ S^{2n+1} \ {(0, 1)}`)**: the strictly pseudoconvex
Heisenberg hyperquadric `TauCeti.heisenbergPseudosphere n 0` is globally equivalent via the
Cayley rational biholomorphism to the punctured unit sphere in `ℂ^{n+1}`. -/
def heisenbergCayleyEquiv (n : ℕ) :
    heisenbergPseudosphere n 0 ≃ puncturedComplexUnitSphere n where
  toFun p := ⟨cayleyToSphere n p.1, cayleyToSphere_mem_puncturedComplexUnitSphere p.2⟩
  invFun q := ⟨cayleyFromSphere n q.1, cayleyFromSphere_mem_heisenbergPseudosphere q.2⟩
  left_inv p := Subtype.ext (cayleyFromSphere_cayleyToSphere
    (add_I_ne_zero_of_mem_heisenbergPseudosphere p.2))
  right_inv q := Subtype.ext (cayleyToSphere_cayleyFromSphere q.2.2)

@[simp, grind =]
theorem coe_heisenbergCayleyEquiv_apply {n : ℕ} (p : heisenbergPseudosphere n 0) :
    (heisenbergCayleyEquiv n p : (Fin n → ℂ) × ℂ) = cayleyToSphere n p.1 := by rfl

@[simp, grind =]
theorem coe_heisenbergCayleyEquiv_symm_apply {n : ℕ} (q : puncturedComplexUnitSphere n) :
    ((heisenbergCayleyEquiv n).symm q : (Fin n → ℂ) × ℂ) = cayleyFromSphere n q.1 := by rfl

/-- `heisenbergCayleyEquiv` maps the origin `0 ∈ ℍ_n` to the south pole `(0, -1)` of `S^{2n+1}`. -/
@[grind =]
theorem heisenbergCayleyEquiv_zero (n : ℕ) :
    (heisenbergCayleyEquiv n ⟨0, zero_mem_heisenbergPseudosphere n 0⟩ : (Fin n → ℂ) × ℂ) =
      (0, -1) := by
  ext j
  · simp [cayleyToSphere]
  · simp [cayleyToSphere, Complex.I_ne_zero]

end HeisenbergAndCayley

end PaperLib.CRGeometry
