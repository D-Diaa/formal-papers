module

public import PaperLib.NumberTheory.GaloisDeformation.FramedLift
public import PaperLib.NumberTheory.GaloisDeformation.Pseudorepresentation
public import PaperLib.NumberTheory.GaloisDeformation.Schlessinger

import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Bellaïche–Chenevier Matrix Reconstruction, Wiles Coordinates, and Pseudodeformation Pullbacks

This module formalizes characteristic-free idempotent corner coordinates and `2 × 2` matrix algebra
reconstruction for two-dimensional Cayley–Hamilton trace forms (Bellaïche and Chenevier, *Families
of Galois Representations and Selmer Groups*, Astérisque 324, 2009, Chapter 1), Wiles's odd
involution specialization over rings in which `2` is invertible (Wiles, *On ordinary `λ`-adic
representations associated to modular forms*, Invent. Math. 94, 1988), and unconditional
Schlessinger fiber-product axioms for Artinian pseudodeformation functors together with the natural
transformation from Mazur's representation deformation functor.

## Main declarations

* `GaloisDeformation.cornerDiagLeft`, `GaloisDeformation.cornerDiagRight`,
  `GaloisDeformation.cornerPairing`, `GaloisDeformation.trace_mul_of_sub_one_mul_eq_zero`,
  `GaloisDeformation.trace_mul_of_idem_mul_eq_zero`, `GaloisDeformation.cornerDiagLeft_mul`,
  `GaloisDeformation.cornerDiagRight_mul`, `GaloisDeformation.cornerPairing_exchange`,
  `GaloisDeformation.cornerPairing_mul_left`, `GaloisDeformation.cornerPairing_mul_right`:
  Peirce corner coordinates, killed-ideal multiplicativity, and rank-one bimodule identities.
* `GaloisDeformation.idempotentMatrixAlgHom`, `GaloisDeformation.idempotentMatrixAlgHomOfIsUnit`,
  `GaloisDeformation.trace_idempotentMatrixAlgHom`, `GaloisDeformation.idempotentMatrixAlgHom_idem`:
  characteristic-free unital `R`-algebra reconstruction `E →ₐ[R] Matrix (Fin 2) (Fin 2) R`.
* `GaloisDeformation.Pseudorep.IsOddInvolution`, `GaloisDeformation.wilesIdempotent`,
  `GaloisDeformation.wilesDiagLeft`, `GaloisDeformation.wilesDiagRight`,
  `GaloisDeformation.wilesPairing`, `GaloisDeformation.wilesMatrixHom`,
  `GaloisDeformation.wilesGL2Hom`, `GaloisDeformation.ofMatrixHom_wilesMatrixHom`,
  `GaloisDeformation.ofGL2_wilesGL2Hom`, `GaloisDeformation.wilesMatrixHom_oddInvolution`:
  odd involutions, Wiles's hyperbolic coordinates, and `2 × 2` matrix / `GL_2` reconstructions.
* `GaloisDeformation.pseudodeformationPullbackEquiv`,
  `GaloisDeformation.instIsPredeformationFunctorPseudodeformationFunctor`,
  `GaloisDeformation.instPreservesSurjectivePullbacksPseudodeformationFunctor`,
  `GaloisDeformation.deformationToPseudodeformationNatTrans`: unconditional Schlessinger axioms
  `(H_0)`, `(H_1)`, `(H_2)`, `(H_4)` and the natural transformation `Def_{ρ₀} ⟶ Def^ps_{ofGL2 ρ₀}`.
-/

public section

open CategoryTheory Matrix TauCeti.Deformation

namespace GaloisDeformation

/-! ### 1. Characteristic-free Peirce corner coordinates and bimodule identities -/

section CornerCoordinates
variable {R : Type*} [CommRing R] {E : Type*} [Ring E] [Algebra R E]
/-- Upper-left Peirce corner linear functional `x ↦ T (e * x * e)`. -/
def cornerDiagLeft (T : E →ₗ[R] R) (e : E) : E →ₗ[R] R where
  toFun x := T (e * x * e)
  map_add' x y := by rw [mul_add, add_mul, map_add]
  map_smul' r x := by rw [mul_smul_comm, smul_mul_assoc, map_smul]; rfl

/-- Evaluating `cornerDiagLeft T e` at `x` returns `T (e * x * e)`. -/
@[simp, grind =] theorem cornerDiagLeft_apply (T : E →ₗ[R] R) (e x : E) :
    cornerDiagLeft T e x = T (e * x * e) := (rfl)

/-- Lower-right Peirce corner linear functional `x ↦ T ((1 - e) * x * (1 - e))`. -/
def cornerDiagRight (T : E →ₗ[R] R) (e : E) : E →ₗ[R] R :=
  cornerDiagLeft T (1 - e)

/-- Evaluating `cornerDiagRight T e` at `x` returns `T ((1 - e) * x * (1 - e))`. -/
@[simp, grind =] theorem cornerDiagRight_apply (T : E →ₗ[R] R) (e x : E) :
    cornerDiagRight T e x = T ((1 - e) * x * (1 - e)) := (rfl)

/-- `cornerDiagRight T e` coincides with `cornerDiagLeft T (1 - e)`. -/
theorem cornerDiagRight_eq_cornerDiagLeft_one_sub (T : E →ₗ[R] R) (e : E) :
    cornerDiagRight T e = cornerDiagLeft T (1 - e) := (rfl)

/-- Off-diagonal Peirce corner pairing `K(x, y) := T (e * x * (1 - e) * y)`. -/
def cornerPairing (T : E →ₗ[R] R) (e x y : E) : R := T (e * x * (1 - e) * y)

/-- Evaluating `cornerPairing T e` at `(x, y)` returns `T (e * x * (1 - e) * y)`. -/
@[simp, grind =] theorem cornerPairing_apply (T : E →ₗ[R] R) (e x y : E) :
    cornerPairing T e x y = T (e * x * (1 - e) * y) := (rfl)

/-- For an idempotent `e` with `T e = 1`, `cornerDiagLeft T e e = 1`. -/
theorem cornerDiagLeft_idem {T : E →ₗ[R] R} {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) :
    cornerDiagLeft T e e = 1 := by rw [cornerDiagLeft_apply, he.eq, he.eq, he1]

/-- If `T` is a two-dimensional Cayley–Hamilton trace form and `T e = 1`, then `T (1 - e) = 1`. -/
theorem trace_one_sub_of_eq_one {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he1 : T e = 1) : T (1 - e) = 1 := by
  rw [map_sub, hT.map_one, he1]; ring

/-- Multiplicativity of `T` on elements `u, v ∈ E` with `e * u = e * v = 0` when `T e = 1`. -/
theorem trace_mul_of_idem_mul_eq_zero {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e u v : E} (he1 : T e = 1) (hu : e * u = 0) (hv : e * v = 0) : T (u * v) = T u * T v := by
  have htri := hT.map_trilinear e u v
  rw [hu, hv, zero_mul, zero_mul, map_zero, add_zero, he1, one_mul, one_mul, mul_zero, mul_zero,
    add_zero, add_zero] at htri
  exact sub_eq_zero.mp htri.symm

/-- Multiplicativity of `T` on `u, v ∈ E` with `(1 - e) * u = (1 - e) * v = 0` when `T e = 1`. -/
theorem trace_mul_of_sub_one_mul_eq_zero {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e u v : E} (he1 : T e = 1) (hu : (1 - e) * u = 0) (hv : (1 - e) * v = 0) :
    T (u * v) = T u * T v :=
  trace_mul_of_idem_mul_eq_zero hT (trace_one_sub_of_eq_one hT he1) hu hv

/-- Replacing `e` by `1 - e` swaps the arguments of `cornerPairing`. -/
theorem cornerPairing_one_sub {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T) (e x y : E) :
    cornerPairing T (1 - e) x y = cornerPairing T e y x := by
  rw [cornerPairing_apply, cornerPairing_apply, sub_sub_cancel]
  have h1 : (1 - e) * x * e * y = ((1 - e) * x) * (e * y) := by noncomm_ring
  have h2 : e * y * (1 - e) * x = (e * y) * ((1 - e) * x) := by noncomm_ring
  rw [h1, h2, hT.map_mul_comm]

/-- For a symmetric trace form and an idempotent `e`, `cornerDiagLeft T e x = T (e * x)`. -/
theorem cornerDiagLeft_eq_trace_mul {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (x : E) : cornerDiagLeft T e x = T (e * x) := by
  rw [cornerDiagLeft_apply, hT.map_mul_comm (e * x) e, ← mul_assoc, he.eq]

/-- For a symmetric trace form and an idempotent `e`, `cornerDiagRight T e x = T ((1 - e) * x)`. -/
theorem cornerDiagRight_eq_trace_mul {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (x : E) : cornerDiagRight T e x = T ((1 - e) * x) :=
  cornerDiagLeft_eq_trace_mul hT he.one_sub x

/-- Trace decomposition `a(x) + d(x) = T(x)` across complementary Peirce corners of `e`. -/
theorem cornerDiagLeft_add_cornerDiagRight {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (x : E) :
    cornerDiagLeft T e x + cornerDiagRight T e x = T x := by
  rw [cornerDiagLeft_eq_trace_mul hT he, cornerDiagRight_eq_trace_mul hT he, ← map_add, ← add_mul,
    add_sub_cancel, one_mul]

/-- Right-idempotent form `K(x, y) = T (e * x * (1 - e) * y * e)` of `cornerPairing`. -/
theorem cornerPairing_eq_trace_mul_idem {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (x y : E) :
    cornerPairing T e x y = T (e * x * (1 - e) * y * e) := by
  rw [cornerPairing_apply, hT.map_mul_comm (e * x * (1 - e) * y) e]; simp only [← mul_assoc, he.eq]

/-- Two-sided Peirce corner form `K(x, y) = T ((e * x * (1 - e)) * ((1 - e) * y * e))`. -/
theorem cornerPairing_eq_trace_corners {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (x y : E) :
    cornerPairing T e x y = T (e * x * (1 - e) * ((1 - e) * y * e)) := by
  rw [cornerPairing_eq_trace_mul_idem hT he]
  have h1 : e * x * (1 - e) * ((1 - e) * y * e) = e * x * ((1 - e) * (1 - e)) * y * e := by
    noncomm_ring
  rw [h1, he.one_sub.eq]

/-- For an idempotent `e` with `T e = 1`, `cornerDiagRight T e (1 - e) = 1`. -/
theorem cornerDiagRight_compl {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) : cornerDiagRight T e (1 - e) = 1 :=
  cornerDiagLeft_idem he.one_sub (trace_one_sub_of_eq_one hT he1)

/-- Upper-left corner multiplication identity `a(x * y) = a(x) * a(y) + K(x, y)`. -/
theorem cornerDiagLeft_mul {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) (x y : E) :
    cornerDiagLeft T e (x * y) =
      cornerDiagLeft T e x * cornerDiagLeft T e y + cornerPairing T e x y := by
  rw [cornerDiagLeft_apply, cornerDiagLeft_apply, cornerDiagLeft_apply,
    cornerPairing_eq_trace_mul_idem hT he]
  have hdecomp : e * (x * y) * e = (e * x * e) * (e * y * e) + e * x * (1 - e) * y * e := by
    have hsplit : (e * x * e) * (e * y * e) + e * x * (1 - e) * y * e =
        e * x * (e * e + (1 - e)) * y * e := by noncomm_ring
    rw [hsplit, he.eq, add_sub_cancel]; noncomm_ring
  rw [hdecomp, map_add, trace_mul_of_sub_one_mul_eq_zero hT he1
    (by simp only [← mul_assoc, he.one_sub_mul_self, zero_mul])
    (by simp only [← mul_assoc, he.one_sub_mul_self, zero_mul])]

/-- Lower-right corner multiplication identity `d(x * y) = d(x) * d(y) + K(y, x)`. -/
theorem cornerDiagRight_mul {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) (x y : E) :
    cornerDiagRight T e (x * y) =
      cornerDiagRight T e x * cornerDiagRight T e y + cornerPairing T e y x := by
  simpa only [cornerDiagRight_apply, cornerDiagLeft_apply, cornerPairing_one_sub hT] using
    cornerDiagLeft_mul hT he.one_sub (trace_one_sub_of_eq_one hT he1) x y

/-- Rank-one exchange identity `K(x₁, y₁) * K(x₂, y₂) = K(x₁, y₂) * K(x₂, y₁)`. -/
theorem cornerPairing_exchange {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) (x₁ x₂ y₁ y₂ : E) :
    cornerPairing T e x₁ y₁ * cornerPairing T e x₂ y₂ =
      cornerPairing T e x₁ y₂ * cornerPairing T e x₂ y₁ := by
  let p₁ := e * x₁ * (1 - e); let q₁ := (1 - e) * y₁ * e
  let p₂ := e * x₂ * (1 - e); let q₂ := (1 - e) * y₂ * e
  rw [cornerPairing_eq_trace_corners hT he x₁ y₁, cornerPairing_eq_trace_corners hT he x₂ y₂,
    cornerPairing_eq_trace_corners hT he x₁ y₂, cornerPairing_eq_trace_corners hT he x₂ y₁]
  change T (p₁ * q₁) * T (p₂ * q₂) = T (p₁ * q₂) * T (p₂ * q₁)
  have hL := (trace_mul_of_sub_one_mul_eq_zero hT he1
    (by simp only [p₁, ← mul_assoc, he.one_sub_mul_self, zero_mul])
    (by simp only [p₂, ← mul_assoc, he.one_sub_mul_self, zero_mul]) (u := p₁ * q₁)
    (v := p₂ * q₂)).symm
  have ha1 : (p₁ * q₁) * (p₂ * q₂) = p₁ * (q₁ * p₂ * q₂) := by noncomm_ring
  have ha2 : (q₁ * p₂ * q₂) * p₁ = (q₁ * p₂) * (q₂ * p₁) := by noncomm_ring
  rw [hL, ha1, hT.map_mul_comm, ha2, trace_mul_of_idem_mul_eq_zero hT he1
    (by simp only [q₁, ← mul_assoc, he.mul_one_sub_self, zero_mul])
    (by simp only [q₂, ← mul_assoc, he.mul_one_sub_self, zero_mul]),
    hT.map_mul_comm q₁ p₂, hT.map_mul_comm q₂ p₁, mul_comm]

/-- Left bimodule expansion `K(x₁ * x₂, y₁) = a(x₁) * K(x₂, y₁) + K(x₁, y₁) * d(x₂)`. -/
theorem cornerPairing_mul_left {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) (x₁ x₂ y₁ : E) :
    cornerPairing T e (x₁ * x₂) y₁ =
      cornerDiagLeft T e x₁ * cornerPairing T e x₂ y₁ +
        cornerPairing T e x₁ y₁ * cornerDiagRight T e x₂ := by
  rw [cornerDiagLeft_apply, cornerDiagRight_apply,
    cornerPairing_eq_trace_mul_idem hT he (x₁ * x₂) y₁,
    cornerPairing_eq_trace_mul_idem hT he x₂ y₁, cornerPairing_eq_trace_corners hT he x₁ y₁]
  have hdecomp : e * (x₁ * x₂) * (1 - e) * y₁ * e =
      (e * x₁ * e) * (e * x₂ * (1 - e) * y₁ * e) +
        (e * x₁ * (1 - e)) * (((1 - e) * x₂ * (1 - e)) * ((1 - e) * y₁ * e)) := by
    have h1 : (e * x₁ * e) * (e * x₂ * (1 - e) * y₁ * e) =
        e * x₁ * (e * e) * x₂ * (1 - e) * y₁ * e := by noncomm_ring
    have h2 : (e * x₁ * (1 - e)) * (((1 - e) * x₂ * (1 - e)) * ((1 - e) * y₁ * e)) =
        e * x₁ * ((1 - e) * (1 - e)) * x₂ * ((1 - e) * (1 - e)) * y₁ * e := by noncomm_ring
    rw [h1, h2, he.eq, he.one_sub.eq]; noncomm_ring
  let p₁ := e * x₁ * (1 - e); let w := (1 - e) * x₂ * (1 - e); let q₁ := (1 - e) * y₁ * e
  have hsecond : T (p₁ * (w * q₁)) = T (p₁ * q₁) * T w := by
    have ha1 : p₁ * (w * q₁) = (p₁ * w) * q₁ := by noncomm_ring
    have ha2 : q₁ * (p₁ * w) = (q₁ * p₁) * w := by noncomm_ring
    rw [ha1, hT.map_mul_comm, ha2, trace_mul_of_idem_mul_eq_zero hT he1
      (by simp only [q₁, ← mul_assoc, he.mul_one_sub_self, zero_mul])
      (by simp only [w, ← mul_assoc, he.mul_one_sub_self, zero_mul]), hT.map_mul_comm q₁ p₁]
  rw [hdecomp, map_add, trace_mul_of_sub_one_mul_eq_zero hT he1
    (by simp only [← mul_assoc, he.one_sub_mul_self, zero_mul])
    (by simp only [← mul_assoc, he.one_sub_mul_self, zero_mul]), hsecond]

/-- Right bimodule expansion `K(x₁, y₁ * y₂) = K(x₁, y₁) * a(y₂) + d(y₁) * K(x₁, y₂)`. -/
theorem cornerPairing_mul_right {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) (x₁ y₁ y₂ : E) :
    cornerPairing T e x₁ (y₁ * y₂) =
      cornerPairing T e x₁ y₁ * cornerDiagLeft T e y₂ +
        cornerDiagRight T e y₁ * cornerPairing T e x₁ y₂ := by
  have h := cornerPairing_mul_left hT he.one_sub (trace_one_sub_of_eq_one hT he1) y₁ y₂ x₁
  simp only [cornerPairing_one_sub hT, cornerDiagLeft_apply, cornerDiagRight_apply,
    sub_sub_cancel] at h
  rw [cornerDiagLeft_apply, cornerDiagRight_apply, h, add_comm]

end CornerCoordinates

/-! ### 2. Bellaïche–Chenevier idempotent `2 × 2` matrix algebra reconstruction -/

section IdempotentMatrixReconstruction
variable {R : Type*} [CommRing R] {E : Type*} [Ring E] [Algebra R E]

private lemma cornerPairing_mul_inv_cancel {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) {x₀ y₀ : E} {u₀ : Rˣ}
    (hu₀ : (u₀ : R) = cornerPairing T e x₀ y₀) (x y : E) :
    cornerPairing T e x y₀ * ↑u₀⁻¹ * cornerPairing T e x₀ y = cornerPairing T e x y := by
  rw [mul_right_comm, cornerPairing_exchange hT he he1 x x₀ y₀ y, ← hu₀, mul_assoc, Units.mul_inv,
    mul_one]

/-- Bellaïche–Chenevier characteristic-free unital `R`-algebra homomorphism
`E →ₐ[R] Matrix (Fin 2) (Fin 2) R` attached to `T`, `e ∈ E` (`e ^ 2 = e`, `T e = 1`), and
normalizing elements `x₀, y₀ ∈ E` with `(u₀ : R) = cornerPairing T e x₀ y₀`. -/
def idempotentMatrixAlgHom {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
    {e : E} (he : IsIdempotentElem e) (he1 : T e = 1) {x₀ y₀ : E} {u₀ : Rˣ}
    (hu₀ : (u₀ : R) = cornerPairing T e x₀ y₀) : E →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun x := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then cornerDiagLeft T e x else cornerPairing T e x y₀ * ↑u₀⁻¹)
    else (if j = 0 then cornerPairing T e x₀ x else cornerDiagRight T e x)
  map_one' := by
    have h10 : T (e * x₀ * (1 - e)) = 0 := by
      rw [hT.map_mul_comm, ← mul_assoc, he.one_sub_mul_self, zero_mul, map_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [he.eq, he1, he.one_sub.eq, he.mul_one_sub_self, trace_one_sub_of_eq_one hT he1, h10]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
        Matrix.mul_apply, Fin.sum_univ_two, one_ne_zero]
    · rw [cornerDiagLeft_mul hT he he1 x y, cornerPairing_mul_inv_cancel hT he he1 hu₀ x y]
    · rw [cornerPairing_mul_left hT he he1 x y y₀]; ring
    · rw [cornerPairing_mul_right hT he he1 x₀ x y]
    · have hex : cornerPairing T e x₀ x * (cornerPairing T e y y₀ * ↑u₀⁻¹) =
          cornerPairing T e y x := by
        linear_combination cornerPairing_mul_inv_cancel hT he he1 hu₀ y x
      rw [cornerDiagRight_mul hT he he1 x y, hex, add_comm]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_mul, mul_add]
  commutes' r := by
    have h10 : T (e * x₀ * (1 - e)) = 0 := by
      rw [hT.map_mul_comm, ← mul_assoc, he.one_sub_mul_self, zero_mul, map_zero]
    ext i j; rw [Algebra.algebraMap_eq_smul_one]; fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one, he.eq, he1, he.one_sub.eq, he.mul_one_sub_self,
        trace_one_sub_of_eq_one hT he1, h10]

section UnitNormalizerAPI
variable {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
  {e : E} (he : IsIdempotentElem e) (he1 : T e = 1)
  {x₀ y₀ : E} {u₀ : Rˣ} (hu₀ : (u₀ : R) = cornerPairing T e x₀ y₀)

/-- Entrywise matrix formula for `idempotentMatrixAlgHom hT he he1 hu₀ x`. -/
@[simp, grind =] theorem idempotentMatrixAlgHom_apply (x : E) (i j : Fin 2) :
    idempotentMatrixAlgHom hT he he1 hu₀ x i j =
      if i = 0 then (if j = 0 then cornerDiagLeft T e x else cornerPairing T e x y₀ * ↑u₀⁻¹)
      else (if j = 0 then cornerPairing T e x₀ x else cornerDiagRight T e x) := (rfl)

/-- The matrix trace of `idempotentMatrixAlgHom hT he he1 hu₀ x` recovers `T x` for all `x ∈ E`. -/
@[simp, grind =] theorem trace_idempotentMatrixAlgHom (x : E) :
    (idempotentMatrixAlgHom hT he he1 hu₀ x).trace = T x := by
  rw [Matrix.trace_fin_two, idempotentMatrixAlgHom_apply, idempotentMatrixAlgHom_apply]
  simpa only [Fin.isValue, ↓reduceIte, one_ne_zero] using
    cornerDiagLeft_add_cornerDiagRight hT he x

/-- Determinant formula `det(Φ(x)) = a(x) * d(x) - K(x, x)` for `idempotentMatrixAlgHom`. -/
theorem det_idempotentMatrixAlgHom (x : E) :
    (idempotentMatrixAlgHom hT he he1 hu₀ x).det =
      cornerDiagLeft T e x * cornerDiagRight T e x - cornerPairing T e x x := by
  rw [Matrix.det_fin_two]
  simp only [idempotentMatrixAlgHom_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [cornerPairing_mul_inv_cancel hT he he1 hu₀ x x]

/-- `idempotentMatrixAlgHom` sends `e` to the upper-left elementary projection `diag(1, 0)`. -/
theorem idempotentMatrixAlgHom_idem :
    idempotentMatrixAlgHom hT he he1 hu₀ e = Matrix.single 0 0 1 := by
  have h10 : e * x₀ * (1 - e) * e = 0 := by
    rw [mul_assoc (e * x₀) (1 - e) e, he.one_sub_mul_self, mul_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [he.eq, he1, he.mul_one_sub_self, he.one_sub_mul_self, h10]

end UnitNormalizerAPI
/-- Convenience form of `idempotentMatrixAlgHom` accepting `IsUnit (cornerPairing T e x₀ y₀)`. -/
noncomputable def idempotentMatrixAlgHomOfIsUnit {T : E →ₗ[R] R}
    (hT : IsCayleyHamiltonTraceForm R T) {e : E} (he : IsIdempotentElem e) (he1 : T e = 1)
    {x₀ y₀ : E} (hu₀ : IsUnit (cornerPairing T e x₀ y₀)) : E →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  idempotentMatrixAlgHom hT he he1 hu₀.unit_spec

section IsUnitNormalizerAPI
variable {T : E →ₗ[R] R} (hT : IsCayleyHamiltonTraceForm R T)
  {e : E} (he : IsIdempotentElem e) (he1 : T e = 1)
  {x₀ y₀ : E} (hu₀ : IsUnit (cornerPairing T e x₀ y₀))

/-- Definitional unfolding of `idempotentMatrixAlgHomOfIsUnit` in terms of
`idempotentMatrixAlgHom`. -/
theorem idempotentMatrixAlgHomOfIsUnit_def :
    idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀ =
      idempotentMatrixAlgHom hT he he1 hu₀.unit_spec := (rfl)

/-- Entrywise matrix formula for `idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀ x`. -/
@[simp, grind =] theorem idempotentMatrixAlgHomOfIsUnit_apply (x : E) (i j : Fin 2) :
    idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀ x i j =
      if i = 0 then (if j = 0 then cornerDiagLeft T e x else cornerPairing T e x y₀ * ↑hu₀.unit⁻¹)
      else (if j = 0 then cornerPairing T e x₀ x else cornerDiagRight T e x) := (rfl)

/-- The matrix trace of `idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀ x` recovers `T x`. -/
@[simp, grind =] theorem trace_idempotentMatrixAlgHomOfIsUnit (x : E) :
    (idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀ x).trace = T x :=
  trace_idempotentMatrixAlgHom hT he he1 hu₀.unit_spec x

/-- Determinant formula `det(Φ(x)) = a(x) * d(x) - K(x, x)` for `idempotentMatrixAlgHomOfIsUnit`
under an `IsUnit` corner-pairing hypothesis. -/
theorem det_idempotentMatrixAlgHomOfIsUnit (x : E) :
    (idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀ x).det =
      cornerDiagLeft T e x * cornerDiagRight T e x - cornerPairing T e x x :=
  det_idempotentMatrixAlgHom hT he he1 hu₀.unit_spec x

/-- `idempotentMatrixAlgHomOfIsUnit` sends the idempotent `e` to the upper-left elementary
projection `diag(1, 0)`. -/
theorem idempotentMatrixAlgHomOfIsUnit_idem :
    idempotentMatrixAlgHomOfIsUnit hT he he1 hu₀ e = Matrix.single 0 0 1 :=
  idempotentMatrixAlgHom_idem hT he he1 hu₀.unit_spec

end IsUnitNormalizerAPI
/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℤ` showing that all hypotheses of
`idempotentMatrixAlgHom` are simultaneously satisfiable over `ℤ`. -/
theorem exists_idempotentMatrixAlgHom_witness_int :
    ∃ (e x₀ y₀ : Matrix (Fin 2) (Fin 2) ℤ),
      IsIdempotentElem e ∧ Matrix.traceLinearMap (Fin 2) ℤ ℤ e = 1 ∧
        (1 : ℤˣ).val = cornerPairing (Matrix.traceLinearMap (Fin 2) ℤ ℤ) e x₀ y₀ :=
  ⟨Matrix.single 0 0 1, Matrix.single 0 1 1, Matrix.single 1 0 1,
    by rw [isIdempotentElem_iff, Matrix.single_mul_single_same, mul_one], by simp, by simp⟩

end IdempotentMatrixReconstruction

/-! ### 3. Wiles's odd involution specialization and hyperbolic coordinates -/

namespace Pseudorep

section OddInvolution
variable {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
/-- An element `s : G` is an *odd involution* for `P : Pseudorep G R` if `s ^ 2 = 1`,
`P.trace s = 0`, and `P.det s = -1`. -/
def IsOddInvolution (P : Pseudorep G R) (s : G) : Prop :=
  s ^ 2 = 1 ∧ P.trace s = 0 ∧ P.det s = -1

/-- Unfolding characterization of `Pseudorep.IsOddInvolution`. -/
@[simp, grind =] theorem isOddInvolution_iff {P : Pseudorep G R} {s : G} :
    P.IsOddInvolution s ↔ s ^ 2 = 1 ∧ P.trace s = 0 ∧ P.det s = -1 := Iff.rfl

/-- An odd involution `s : G` of `P : Pseudorep G R` satisfies `s ^ 2 = 1`. -/
theorem IsOddInvolution.sq_eq_one {P : Pseudorep G R} {s : G} (hs : P.IsOddInvolution s) :
    s ^ 2 = 1 := hs.1

/-- An odd involution `s : G` of `P : Pseudorep G R` has trace `P.trace s = 0`. -/
theorem IsOddInvolution.trace_eq_zero {P : Pseudorep G R} {s : G} (hs : P.IsOddInvolution s) :
    P.trace s = 0 := hs.2.1

/-- An odd involution `s : G` of `P : Pseudorep G R` has determinant `P.det s = -1`. -/
theorem IsOddInvolution.det_eq_neg_one {P : Pseudorep G R} {s : G} (hs : P.IsOddInvolution s) :
    P.det s = -1 := hs.2.2

/-- Scalar change along any commutative ring homomorphism preserves `IsOddInvolution`. -/
theorem IsOddInvolution.map (φ : R →+* S) {P : Pseudorep G R} {s : G}
    (hs : P.IsOddInvolution s) : (P.map φ).IsOddInvolution s :=
  ⟨hs.1, by rw [map_trace, hs.2.1, map_zero], by rw [map_det_apply, hs.2.2, map_neg, map_one]⟩

/-- Without `2`-torsion, `s ^ 2 = 1` and `P.trace s = 0` automatically imply `P.det s = -1`. -/
theorem isOddInvolution_iff_of_two_mul_injective {P : Pseudorep G R} {s : G}
    (h2 : ∀ x y : R, 2 * x = 2 * y → x = y) :
    P.IsOddInvolution s ↔ s ^ 2 = 1 ∧ P.trace s = 0 := by
  refine ⟨fun hs ↦ ⟨hs.1, hs.2.1⟩, fun ⟨hsq, htr⟩ ↦ ⟨hsq, htr, h2 _ _ ?_⟩⟩
  rw [P.two_mul_det, htr, hsq, P.trace_one]; ring

/-- Whenever `(2 : R) ≠ 0`, the identity element `1 : G` is never an odd involution. -/
theorem not_isOddInvolution_one (P : Pseudorep G R) (h2 : (2 : R) ≠ 0) :
    ¬ P.IsOddInvolution 1 := fun hs ↦ h2 (P.trace_one.symm.trans hs.trace_eq_zero)

end OddInvolution
/-- The standard reflection `diag(1, -1)` in `Matrix.GeneralLinearGroup (Fin 2) R`. -/
def reflGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Underlying `2 × 2` matrix of `Pseudorep.reflGL2 R`. -/
theorem reflGL2_def (R : Type*) [CommRing R] : (reflGL2 R : Matrix (Fin 2) (Fin 2) R) =
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := (rfl)

/-- Entrywise formula for the standard reflection `Pseudorep.reflGL2 R`. -/
@[simp, grind =] theorem coe_reflGL2 (R : Type*) [CommRing R] (i j : Fin 2) :
    (reflGL2 R : Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := (rfl)

/-- Over every commutative ring `R`, `reflGL2 R` is an odd involution for `ofGL2 id`. -/
theorem isOddInvolution_reflGL2 (R : Type*) [CommRing R] :
    (ofGL2 (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) R))).IsOddInvolution (reflGL2 R) := by
  refine ⟨?_, by simp [ofGL2_trace, Matrix.trace_fin_two],
    by rw [ofGL2_det_apply]; simp [Matrix.det_fin_two]⟩
  apply Units.ext; ext i j; rw [sq, Units.val_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Positive witness: over every commutative ring `R`, `GL (Fin 2) R` has an odd involution. -/
theorem exists_isOddInvolution (R : Type*) [CommRing R] :
    ∃ s : Matrix.GeneralLinearGroup (Fin 2) R,
      (ofGL2 (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) R))).IsOddInvolution s :=
  ⟨reflGL2 R, isOddInvolution_reflGL2 R⟩

/-- Negative witness: over every nontrivial `CommRing R` (including characteristic `2`),
`GL (Fin 2) R` contains an element failing `IsOddInvolution`. -/
theorem exists_not_isOddInvolution (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) R,
      ¬ (ofGL2 (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) R))).IsOddInvolution g := by
  let g : Matrix.GeneralLinearGroup (Fin 2) R :=
    { val := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 0 else 1
      inv := Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 0 else 1
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  refine ⟨g, fun hg ↦ (one_ne_zero (α := R)) ?_⟩
  have htr : (g : Matrix (Fin 2) (Fin 2) R).trace = 1 := by simp [g, Matrix.trace_fin_two]
  exact htr.symm.trans hg.trace_eq_zero

end Pseudorep

section WilesSpecialization
variable {G R : Type*} [Monoid G] [CommRing R]
/-- Wiles's idempotent `e_s := u2⁻¹ • (1 + s)` in `MonoidAlgebra R G`. -/
noncomputable def wilesIdempotent (u2 : Rˣ) (s : G) : MonoidAlgebra R G :=
  (↑u2⁻¹ : R) • (1 + MonoidAlgebra.of R G s)

/-- Definitional unfolding of `wilesIdempotent u2 s`. -/
theorem wilesIdempotent_def (u2 : Rˣ) (s : G) :
    wilesIdempotent u2 s = (↑u2⁻¹ : R) • (1 + MonoidAlgebra.of R G s) := (rfl)

/-- Complementary idempotent formula `1 - e_s = u2⁻¹ • (1 - s)` in `MonoidAlgebra R G`. -/
theorem one_sub_wilesIdempotent {u2 : Rˣ} (hu2 : (u2 : R) = 2) (s : G) :
    1 - wilesIdempotent u2 s = (↑u2⁻¹ : R) • (1 - MonoidAlgebra.of R G s) := by
  have hone : (1 : MonoidAlgebra R G) = (↑u2⁻¹ : R) • ((1 : MonoidAlgebra R G) + 1) := by
    rw [← two_smul R (1 : MonoidAlgebra R G), smul_smul, ← hu2, Units.inv_mul, one_smul]
  rw [wilesIdempotent_def]; nth_rw 1 [hone]
  rw [← smul_sub]; exact congrArg ((↑u2⁻¹ : R) • ·) (by abel)

private lemma of_eq_two_smul_wilesIdempotent_sub_one {u2 : Rˣ} (hu2 : (u2 : R) = 2) (s : G) :
    MonoidAlgebra.of R G s = (2 : R) • wilesIdempotent u2 s - 1 := by
  rw [wilesIdempotent_def, smul_smul, ← hu2, Units.mul_inv, one_smul, add_sub_cancel_left]

/-- For `s ^ 2 = 1` and `(u2 : R) = 2`, `wilesIdempotent u2 s` is idempotent. -/
theorem isIdempotentElem_wilesIdempotent_of_sq_eq_one {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs2 : s ^ 2 = 1) : IsIdempotentElem (wilesIdempotent u2 s) := by
  rw [isIdempotentElem_iff, wilesIdempotent_def, smul_mul_smul_comm]
  have hss : MonoidAlgebra.of R G s * MonoidAlgebra.of R G s = 1 := by
    rw [← map_mul, ← sq, hs2, map_one]
  have hsq : (1 + MonoidAlgebra.of R G s) * (1 + MonoidAlgebra.of R G s) =
      (2 : R) • (1 + MonoidAlgebra.of R G s) := by
    simp only [mul_add, add_mul, mul_one, one_mul, hss, two_smul]; abel
  rw [hsq, smul_smul, ← hu2, mul_assoc, Units.inv_mul, mul_one]

/-- Wiles's upper-left hyperbolic coordinate `a_s(g)` of `P` on `g ∈ G`. -/
noncomputable def wilesDiagLeft (P : Pseudorep G R) (u2 : Rˣ) (s g : G) : R :=
  cornerDiagLeft P.traceLinearMap (wilesIdempotent u2 s) (MonoidAlgebra.of R G g)

/-- Definitional unfolding of `wilesDiagLeft P u2 s g` in terms of `cornerDiagLeft`. -/
theorem wilesDiagLeft_def (P : Pseudorep G R) (u2 : Rˣ) (s g : G) :
    wilesDiagLeft P u2 s g =
      cornerDiagLeft P.traceLinearMap (wilesIdempotent u2 s) (MonoidAlgebra.of R G g) := (rfl)

/-- Trace formula for `wilesDiagLeft P u2 s g` via `P.traceLinearMap` and `wilesIdempotent`. -/
@[grind =] theorem wilesDiagLeft_apply (P : Pseudorep G R) (u2 : Rˣ) (s g : G) :
    wilesDiagLeft P u2 s g = P.traceLinearMap
      (wilesIdempotent u2 s * MonoidAlgebra.of R G g * wilesIdempotent u2 s) := by
  rw [wilesDiagLeft_def, cornerDiagLeft_apply]

/-- Wiles's lower-right hyperbolic coordinate `d_s(g)` of `P` on `g ∈ G`. -/
noncomputable def wilesDiagRight (P : Pseudorep G R) (u2 : Rˣ) (s g : G) : R :=
  cornerDiagRight P.traceLinearMap (wilesIdempotent u2 s) (MonoidAlgebra.of R G g)

/-- Definitional unfolding of `wilesDiagRight P u2 s g` in terms of `cornerDiagRight`. -/
theorem wilesDiagRight_def (P : Pseudorep G R) (u2 : Rˣ) (s g : G) :
    wilesDiagRight P u2 s g =
      cornerDiagRight P.traceLinearMap (wilesIdempotent u2 s) (MonoidAlgebra.of R G g) := (rfl)

/-- Trace formula for `wilesDiagRight P u2 s g` via `P.traceLinearMap` and `wilesIdempotent`. -/
@[grind =] theorem wilesDiagRight_apply (P : Pseudorep G R) (u2 : Rˣ) (s g : G) :
    wilesDiagRight P u2 s g = P.traceLinearMap
      ((1 - wilesIdempotent u2 s) * MonoidAlgebra.of R G g * (1 - wilesIdempotent u2 s)) := by
  rw [wilesDiagRight_def, cornerDiagRight_apply]

/-- Wiles's off-diagonal hyperbolic pairing `K_s(g, h)` of `P` on `g, h ∈ G`. -/
noncomputable def wilesPairing (P : Pseudorep G R) (u2 : Rˣ) (s g h : G) : R :=
  cornerPairing P.traceLinearMap (wilesIdempotent u2 s)
    (MonoidAlgebra.of R G g) (MonoidAlgebra.of R G h)

/-- Definitional unfolding of `wilesPairing P u2 s g h` in terms of `cornerPairing`. -/
theorem wilesPairing_def (P : Pseudorep G R) (u2 : Rˣ) (s g h : G) :
    wilesPairing P u2 s g h = cornerPairing P.traceLinearMap (wilesIdempotent u2 s)
      (MonoidAlgebra.of R G g) (MonoidAlgebra.of R G h) := (rfl)

/-- Trace formula for `wilesPairing P u2 s g h` via `P.traceLinearMap` and `wilesIdempotent`. -/
@[grind =] theorem wilesPairing_apply (P : Pseudorep G R) (u2 : Rˣ) (s g h : G) :
    wilesPairing P u2 s g h = P.traceLinearMap (wilesIdempotent u2 s * MonoidAlgebra.of R G g *
      (1 - wilesIdempotent u2 s) * MonoidAlgebra.of R G h) := by
  rw [wilesPairing_def, cornerPairing_apply]

/-- For an odd involution `s` of `P` and `(u2 : R) = 2`, `wilesIdempotent u2 s` is idempotent. -/
theorem isIdempotentElem_wilesIdempotent {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) : IsIdempotentElem (wilesIdempotent u2 s) :=
  isIdempotentElem_wilesIdempotent_of_sq_eq_one hu2 hs.sq_eq_one

/-- `P.traceLinearMap` evaluates to `1` on `wilesIdempotent u2 s` when `(u2 : R) = 2`. -/
theorem traceLinearMap_wilesIdempotent {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) : P.traceLinearMap (wilesIdempotent u2 s) = 1 := by
  rw [wilesIdempotent_def, map_smul, map_add, P.traceLinearMap_one, P.traceLinearMap_of,
    hs.trace_eq_zero, add_zero, smul_eq_mul, ← hu2, Units.inv_mul]

/-- Wiles's explicit formula `a_s(g) = u2⁻¹ * (T(g) + T(s * g))` for the upper-left coordinate. -/
theorem wilesDiagLeft_eq {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) (g : G) :
    wilesDiagLeft P u2 s g = ↑u2⁻¹ * (P.trace g + P.trace (s * g)) := by
  rw [wilesDiagLeft_def,
    cornerDiagLeft_eq_trace_mul P.isCayleyHamiltonTraceForm_traceLinearMap
      (isIdempotentElem_wilesIdempotent hu2 hs),
    wilesIdempotent_def, smul_mul_assoc, add_mul, one_mul, ← map_mul, map_smul, map_add,
    P.traceLinearMap_of, P.traceLinearMap_of, smul_eq_mul]

/-- Wiles's explicit formula `d_s(g) = u2⁻¹ * (T(g) - T(s * g))` for the lower-right coordinate. -/
theorem wilesDiagRight_eq {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) (g : G) :
    wilesDiagRight P u2 s g = ↑u2⁻¹ * (P.trace g - P.trace (s * g)) := by
  rw [wilesDiagRight_def,
    cornerDiagRight_eq_trace_mul P.isCayleyHamiltonTraceForm_traceLinearMap
      (isIdempotentElem_wilesIdempotent hu2 hs),
    one_sub_wilesIdempotent hu2 s, smul_mul_assoc, sub_mul, one_mul, ← map_mul, map_smul, map_sub,
    P.traceLinearMap_of, P.traceLinearMap_of, smul_eq_mul]

/-- Wiles's multiplicativity defect formula `K_s(g, h) = a_s(g * h) - a_s(g) * a_s(h)`. -/
theorem wilesPairing_eq {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) (g h : G) :
    wilesPairing P u2 s g h =
      wilesDiagLeft P u2 s (g * h) - wilesDiagLeft P u2 s g * wilesDiagLeft P u2 s h := by
  have hmul := cornerDiagLeft_mul P.isCayleyHamiltonTraceForm_traceLinearMap
    (isIdempotentElem_wilesIdempotent hu2 hs) (traceLinearMap_wilesIdempotent hu2 hs)
    (MonoidAlgebra.of R G g) (MonoidAlgebra.of R G h)
  rw [← map_mul] at hmul
  rw [wilesDiagLeft_def, wilesDiagLeft_def, wilesDiagLeft_def, wilesPairing_def, hmul]; ring

private lemma trace_oddInvolution_mul_sq {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) (g : G) :
    P.trace (s * g ^ 2) = P.trace g * P.trace (s * g) := by
  have htri := P.trace_trilinear s g g
  simp only [hs.trace_eq_zero, zero_mul, zero_add, sub_zero, mul_assoc s g g, ← sq] at htri
  have h2 : (u2 : R) * P.trace (s * g ^ 2) = (u2 : R) * (P.trace g * P.trace (s * g)) := by
    rw [hu2]; linear_combination htri
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using congrArg ((↑u2⁻¹ : R) * ·) h2

/-- Wiles's hyperbolic determinant identity `a_s(g) * d_s(g) - K_s(g, g) = D(g)`. -/
theorem wilesDiagLeft_mul_wilesDiagRight_sub_wilesPairing {P : Pseudorep G R}
    {u2 : Rˣ} (hu2 : (u2 : R) = 2) {s : G} (hs : P.IsOddInvolution s) (g : G) :
    wilesDiagLeft P u2 s g * wilesDiagRight P u2 s g - wilesPairing P u2 s g g = P.det g := by
  have hsum : wilesDiagLeft P u2 s g + wilesDiagRight P u2 s g = P.trace g := by
    simpa only [wilesDiagLeft_def, wilesDiagRight_def, P.traceLinearMap_of] using
      cornerDiagLeft_add_cornerDiagRight P.isCayleyHamiltonTraceForm_traceLinearMap
        (isIdempotentElem_wilesIdempotent hu2 hs) (MonoidAlgebra.of R G g)
  have hpair := wilesPairing_eq hu2 hs g g; rw [← sq] at hpair
  have hcalc : wilesDiagLeft P u2 s g * wilesDiagRight P u2 s g - wilesPairing P u2 s g g =
      wilesDiagLeft P u2 s g * (wilesDiagLeft P u2 s g + wilesDiagRight P u2 s g) -
        wilesDiagLeft P u2 s (g ^ 2) := by rw [hpair]; ring
  rw [hcalc, hsum, wilesDiagLeft_eq hu2 hs g, wilesDiagLeft_eq hu2 hs (g ^ 2),
    trace_oddInvolution_mul_sq hu2 hs g]
  have hsub : ↑u2⁻¹ * (P.trace g + P.trace (s * g)) * P.trace g -
      ↑u2⁻¹ * (P.trace (g ^ 2) + P.trace g * P.trace (s * g)) =
      ↑u2⁻¹ * (P.trace g ^ 2 - P.trace (g ^ 2)) := by ring
  rw [hsub, ← P.two_mul_det g, ← hu2, ← mul_assoc, Units.inv_mul, one_mul]

/-- Wiles's monoid homomorphism `G →* Matrix (Fin 2) (Fin 2) R` attached to `P : Pseudorep G R`, a
unit `u2` equal to `2`, an odd involution `s`, and a unit pairing `u₀ = K_s(g₀, h₀)`. -/
noncomputable def wilesMatrixHom {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) {g₀ h₀ : G} {u₀ : Rˣ}
    (hu₀ : (u₀ : R) = wilesPairing P u2 s g₀ h₀) : G →* Matrix (Fin 2) (Fin 2) R :=
  (idempotentMatrixAlgHom P.isCayleyHamiltonTraceForm_traceLinearMap
    (isIdempotentElem_wilesIdempotent hu2 hs) (traceLinearMap_wilesIdempotent hu2 hs)
    (hu₀.trans (wilesPairing_def P u2 s g₀ h₀))).toRingHom.toMonoidHom.comp (MonoidAlgebra.of R G)

section WilesMonoidAPI
variable {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2) {s : G} (hs : P.IsOddInvolution s)
  {g₀ h₀ : G} {u₀ : Rˣ} (hu₀ : (u₀ : R) = wilesPairing P u2 s g₀ h₀)

/-- Definitional unfolding of `wilesMatrixHom` as `idempotentMatrixAlgHom` evaluated on
`MonoidAlgebra.of R G g`. -/
theorem wilesMatrixHom_def (g : G) : wilesMatrixHom hu2 hs hu₀ g =
    idempotentMatrixAlgHom P.isCayleyHamiltonTraceForm_traceLinearMap
      (isIdempotentElem_wilesIdempotent hu2 hs) (traceLinearMap_wilesIdempotent hu2 hs)
      (hu₀.trans (wilesPairing_def P u2 s g₀ h₀)) (MonoidAlgebra.of R G g) := (rfl)

/-- Entrywise formula for `wilesMatrixHom hu2 hs hu₀ g` in Wiles hyperbolic coordinates. -/
@[simp, grind =] theorem wilesMatrixHom_apply (g : G) (i j : Fin 2) :
    wilesMatrixHom hu2 hs hu₀ g i j =
      if i = 0 then (if j = 0 then wilesDiagLeft P u2 s g else wilesPairing P u2 s g h₀ * ↑u₀⁻¹)
      else (if j = 0 then wilesPairing P u2 s g₀ g else wilesDiagRight P u2 s g) := by
  rw [wilesMatrixHom_def, idempotentMatrixAlgHom_apply, wilesDiagLeft_def, wilesDiagRight_def,
    wilesPairing_def, wilesPairing_def]

/-- The matrix trace of `wilesMatrixHom hu2 hs hu₀ g` equals `P.trace g`. -/
@[simp, grind =] theorem trace_wilesMatrixHom (g : G) :
    (wilesMatrixHom hu2 hs hu₀ g).trace = P.trace g := by
  rw [wilesMatrixHom_def, trace_idempotentMatrixAlgHom, P.traceLinearMap_of]

/-- The matrix determinant of `wilesMatrixHom hu2 hs hu₀ g` equals `P.det g`. -/
@[simp, grind =] theorem det_wilesMatrixHom (g : G) :
    (wilesMatrixHom hu2 hs hu₀ g).det = P.det g := by
  rw [wilesMatrixHom_def, det_idempotentMatrixAlgHom, ← wilesDiagLeft_def, ← wilesDiagRight_def,
    ← wilesPairing_def]
  exact wilesDiagLeft_mul_wilesDiagRight_sub_wilesPairing hu2 hs g

/-- The pseudorepresentation associated to `wilesMatrixHom hu2 hs hu₀` equals `P`. -/
@[simp, grind =] theorem ofMatrixHom_wilesMatrixHom :
    Pseudorep.ofMatrixHom (wilesMatrixHom hu2 hs hu₀) = P := by
  ext g
  · exact trace_wilesMatrixHom hu2 hs hu₀ g
  · rw [Pseudorep.ofMatrixHom_det_apply, det_wilesMatrixHom]

/-- `wilesMatrixHom hu2 hs hu₀` maps `s` to the diagonal reflection matrix `diag(1, -1)`. -/
theorem wilesMatrixHom_oddInvolution :
    wilesMatrixHom hu2 hs hu₀ s =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rw [wilesMatrixHom_def, of_eq_two_smul_wilesIdempotent_sub_one hu2 s, map_sub, map_smul, map_one,
    idempotentMatrixAlgHom_idem]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

end WilesMonoidAPI

end WilesSpecialization

section WilesGroupSpecialization
variable {G R : Type*} [Group G] [CommRing R]
/-- On a group `G`, `wilesMatrixHom` lifts to `G →* Matrix.GeneralLinearGroup (Fin 2) R`. -/
noncomputable def wilesGL2Hom {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) {g₀ h₀ : G} {u₀ : Rˣ}
    (hu₀ : (u₀ : R) = wilesPairing P u2 s g₀ h₀) : G →* Matrix.GeneralLinearGroup (Fin 2) R :=
  (wilesMatrixHom hu2 hs hu₀).toHomUnits

section UnitGroupAPI
variable {P : Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2) {s : G} (hs : P.IsOddInvolution s)
  {g₀ h₀ : G} {u₀ : Rˣ} (hu₀ : (u₀ : R) = wilesPairing P u2 s g₀ h₀)

/-- The underlying `2 × 2` matrix of `wilesGL2Hom hu2 hs hu₀ g` is `wilesMatrixHom hu2 hs hu₀ g`. -/
@[simp, grind =] theorem coe_wilesGL2Hom (g : G) :
    (wilesGL2Hom hu2 hs hu₀ g : Matrix (Fin 2) (Fin 2) R) = wilesMatrixHom hu2 hs hu₀ g := (rfl)

/-- The pseudorepresentation `Pseudorep.ofGL2 (wilesGL2Hom hu2 hs hu₀)` equals `P`. -/
@[simp, grind =] theorem ofGL2_wilesGL2Hom :
    Pseudorep.ofGL2 (wilesGL2Hom hu2 hs hu₀) = P := by
  rw [Pseudorep.ofGL2_def]
  have hcoe : (Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp (wilesGL2Hom hu2 hs hu₀) =
      wilesMatrixHom hu2 hs hu₀ := MonoidHom.ext fun _ ↦ rfl
  rw [hcoe, ofMatrixHom_wilesMatrixHom]

/-- `wilesGL2Hom hu2 hs hu₀` maps `s` to the standard reflection `Pseudorep.reflGL2 R`. -/
@[simp, grind =] theorem wilesGL2Hom_oddInvolution :
    wilesGL2Hom hu2 hs hu₀ s = Pseudorep.reflGL2 R :=
  Units.ext ((coe_wilesGL2Hom hu2 hs hu₀ s).trans
    ((wilesMatrixHom_oddInvolution hu2 hs hu₀).trans (Pseudorep.reflGL2_def R).symm))

end UnitGroupAPI

end WilesGroupSpecialization

/-- Non-vacuity witness: over any commutative ring `R` with `(u2 : R) = 2`, the tautological
two-dimensional pseudorepresentation of `GL (Fin 2) R` satisfies all hypotheses of `wilesGL2Hom`. -/
theorem exists_wilesGL2Hom_witness {R : Type*} [CommRing R] {u2 : Rˣ} (hu2 : (u2 : R) = 2) :
    ∃ g₀ : Matrix.GeneralLinearGroup (Fin 2) R,
      (1 : Rˣ).val = wilesPairing
        (Pseudorep.ofGL2 (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) R)))
        u2 (Pseudorep.reflGL2 R) g₀ g₀ := by
  let g₀ : Matrix.GeneralLinearGroup (Fin 2) R := Matrix.GeneralLinearGroup.swap R (0 : Fin 2) 1
  refine ⟨g₀, ?_⟩
  have hs := Pseudorep.isOddInvolution_reflGL2 R
  have hsq : g₀ * g₀ = 1 := Units.ext (Matrix.swap_mul_self (0 : Fin 2) 1)
  rw [wilesPairing_eq hu2 hs, hsq, wilesDiagLeft_eq hu2 hs 1, wilesDiagLeft_eq hu2 hs g₀]
  have htr1 : (Pseudorep.ofGL2 (MonoidHom.id _)).trace (1 : Matrix.GeneralLinearGroup (Fin 2) R) =
      2 := (Pseudorep.ofGL2 (MonoidHom.id _)).trace_one
  have htrs : (Pseudorep.ofGL2 (MonoidHom.id _)).trace (Pseudorep.reflGL2 R * 1) = 0 := by
    rw [mul_one]; exact hs.trace_eq_zero
  have htrg : (Pseudorep.ofGL2 (MonoidHom.id _)).trace g₀ = 0 := by
    simp [g₀, Pseudorep.ofGL2_trace, Matrix.trace_fin_two, Matrix.swap, Equiv.Perm.permMatrix]
  have htrsg : (Pseudorep.ofGL2 (MonoidHom.id _)).trace (Pseudorep.reflGL2 R * g₀) = 0 := by
    simp [g₀, Pseudorep.ofGL2_trace, Matrix.trace_fin_two]
  rw [htr1, htrs, htrg, htrsg, add_zero, add_zero, mul_zero, zero_mul, sub_zero, ← hu2,
    Units.inv_mul]; rfl

/-! ### 4. Unconditional Schlessinger axioms for pseudodeformations and `Def ⟶ Def^ps` -/

section PseudodeformationSchlessinger
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k] {G : Type*} [Monoid G]
/-- Pushing any pseudodeformation along `ArtinLocalAlg.toResidue A` yields the canonical residual
pseudodeformation `Pseudodeformation.residue P₀`. -/
@[simp] theorem Pseudodeformation.map_toResidue {P₀ : Pseudorep G k} {A : ArtinLocalAlg Λ k}
    (D : Pseudodeformation P₀ A) :
    D.map (ArtinLocalAlg.toResidue A) = Pseudodeformation.residue P₀ :=
  Subsingleton.elim _ _

/-- Unconditional Schlessinger Condition `(H_0)` for `pseudodeformationFunctor P₀`. -/
instance instIsPredeformationFunctorPseudodeformationFunctor (P₀ : Pseudorep G k) :
    IsPredeformationFunctor (pseudodeformationFunctor (Λ := Λ) P₀) where
  nonempty_residue := ⟨Pseudodeformation.residue P₀⟩
  subsingleton_residue := inferInstanceAs
    (Subsingleton (Pseudodeformation P₀ (ArtinLocalAlg.residue Λ k)))

section SurjectivePullback
variable (P₀ : Pseudorep G k) {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)
/-- Gluing compatible two-dimensional pseudorepresentations `(P', P'')` over `A' ×_A A''`. -/
def pseudorepPullback (P' : Pseudorep G A'.obj.left) (P'' : Pseudorep G A''.obj.left)
    (hfg : P'.map f.hom.left.hom.toRingHom = P''.map g.hom.left.hom.toRingHom) :
    Pseudorep G (ArtinLocalAlg.pullback f g hg).obj.left where
  trace γ := ⟨(P'.trace γ, P''.trace γ),
    show f.hom.left.hom (P'.trace γ) = g.hom.left.hom (P''.trace γ) from
      congrArg (fun Q ↦ Q.trace γ) hfg⟩
  det :=
    { toFun γ := ⟨(P'.det γ, P''.det γ),
        show f.hom.left.hom (P'.det γ) = g.hom.left.hom (P''.det γ) from
          congrArg (fun Q ↦ Q.det γ) hfg⟩
      map_one' := Subtype.ext (Prod.ext P'.det.map_one P''.det.map_one)
      map_mul' γ₁ γ₂ := Subtype.ext (Prod.ext (P'.det.map_mul γ₁ γ₂) (P''.det.map_mul γ₁ γ₂)) }
  trace_one := Subtype.ext (Prod.ext P'.trace_one P''.trace_one)
  trace_mul_comm γ₁ γ₂ :=
    Subtype.ext (Prod.ext (P'.trace_mul_comm γ₁ γ₂) (P''.trace_mul_comm γ₁ γ₂))
  cayley_hamilton_trace γ₁ γ₂ :=
    Subtype.ext (Prod.ext (P'.cayley_hamilton_trace γ₁ γ₂) (P''.cayley_hamilton_trace γ₁ γ₂))
  trace_trilinear γ₁ γ₂ γ₃ :=
    Subtype.ext (Prod.ext (P'.trace_trilinear γ₁ γ₂ γ₃) (P''.trace_trilinear γ₁ γ₂ γ₃))

/-- Pushing `pseudorepPullback f g hg P' P'' hfg` forward along `pullbackFst` recovers `P'`. -/
@[simp, grind =] theorem map_pullbackFst_pseudorepPullback (P' : Pseudorep G A'.obj.left)
    (P'' : Pseudorep G A''.obj.left)
    (hfg : P'.map f.hom.left.hom.toRingHom = P''.map g.hom.left.hom.toRingHom) :
    (pseudorepPullback f g hg P' P'' hfg).map
      ((ArtinLocalAlg.pullbackFst f g hg).hom.left.hom : _ →+* _) = P' := by
  ext γ <;> exact ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _

/-- Pushing `pseudorepPullback f g hg P' P'' hfg` forward along `pullbackSnd` recovers `P''`. -/
@[simp, grind =] theorem map_pullbackSnd_pseudorepPullback (P' : Pseudorep G A'.obj.left)
    (P'' : Pseudorep G A''.obj.left)
    (hfg : P'.map f.hom.left.hom.toRingHom = P''.map g.hom.left.hom.toRingHom) :
    (pseudorepPullback f g hg P' P'' hfg).map
      ((ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom : _ →+* _) = P'' := by
  ext γ <;> exact ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _

/-- Explicit equivalence identifying pseudodeformations of `P₀` over `ArtinLocalAlg.pullback f g hg`
with `FiberProductSet (pseudodeformationFunctor P₀) f g`, requiring no irreducibility or
scalar-commutant assumption on `P₀`. -/
def pseudodeformationPullbackEquiv :
    Pseudodeformation P₀ (ArtinLocalAlg.pullback f g hg) ≃
      FiberProductSet (pseudodeformationFunctor (Λ := Λ) P₀) f g where
  toFun := pullbackComparison (pseudodeformationFunctor (Λ := Λ) P₀) f g hg
  invFun p :=
    let D' : Pseudodeformation P₀ A' := p.1.1; let D'' : Pseudodeformation P₀ A'' := p.1.2
    let hfg : D'.toPseudorep.map f.hom.left.hom.toRingHom =
        D''.toPseudorep.map g.hom.left.hom.toRingHom := congrArg Pseudodeformation.toPseudorep p.2
    { toPseudorep := pseudorepPullback f g hg D'.toPseudorep D''.toPseudorep hfg
      map_augmentation := by
        have hcomp : (A'.augmentation : A'.obj.left →+* k).comp
            (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom =
            ((ArtinLocalAlg.pullback f g hg).augmentation : _ →+* k) :=
          congrArg AlgHom.toRingHom
            (ArtinLocalAlg.augmentation_comp (ArtinLocalAlg.pullbackFst f g hg))
        rw [← hcomp, ← Pseudorep.map_comp]
        exact (congrArg (Pseudorep.map (A'.augmentation : A'.obj.left →+* k))
          (map_pullbackFst_pseudorepPullback f g hg D'.toPseudorep D''.toPseudorep hfg)).trans
          D'.map_augmentation }
  left_inv D := by
    ext γ
    · exact Subtype.ext (Prod.ext
        (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg (D.toPseudorep.trace γ))
        (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg (D.toPseudorep.trace γ)))
    · exact Subtype.ext (Prod.ext
        (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg (D.toPseudorep.det γ))
        (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg (D.toPseudorep.det γ)))
  right_inv p := by
    let D' : Pseudodeformation P₀ A' := p.1.1; let D'' : Pseudodeformation P₀ A'' := p.1.2
    let hfg : D'.toPseudorep.map f.hom.left.hom.toRingHom =
        D''.toPseudorep.map g.hom.left.hom.toRingHom := congrArg Pseudodeformation.toPseudorep p.2
    exact FiberProductSet.ext
      (Pseudodeformation.ext
        (map_pullbackFst_pseudorepPullback f g hg D'.toPseudorep D''.toPseudorep hfg))
      (Pseudodeformation.ext
        (map_pullbackSnd_pseudorepPullback f g hg D'.toPseudorep D''.toPseudorep hfg))

/-- Applying `pseudodeformationPullbackEquiv` agrees with `pullbackComparison`. -/
@[simp, grind =] theorem pseudodeformationPullbackEquiv_apply
    (D : Pseudodeformation P₀ (ArtinLocalAlg.pullback f g hg)) :
    pseudodeformationPullbackEquiv P₀ f g hg D =
      pullbackComparison (pseudodeformationFunctor (Λ := Λ) P₀) f g hg D := (rfl)

/-- Pushing `(pseudodeformationPullbackEquiv P₀ f g hg).symm p` along `pullbackFst` recovers
the first component `p.1.1`. -/
@[simp] theorem pseudodeformationPullbackEquiv_symm_fst
    (p : FiberProductSet (pseudodeformationFunctor (Λ := Λ) P₀) f g) :
    ((pseudodeformationPullbackEquiv P₀ f g hg).symm p).map (ArtinLocalAlg.pullbackFst f g hg) =
      p.1.1 :=
  congrArg (fun q : FiberProductSet (pseudodeformationFunctor (Λ := Λ) P₀) f g ↦ q.1.1)
    ((pseudodeformationPullbackEquiv P₀ f g hg).apply_symm_apply p)

/-- Pushing `(pseudodeformationPullbackEquiv P₀ f g hg).symm p` along `pullbackSnd` recovers
the second component `p.1.2`. -/
@[simp] theorem pseudodeformationPullbackEquiv_symm_snd
    (p : FiberProductSet (pseudodeformationFunctor (Λ := Λ) P₀) f g) :
    ((pseudodeformationPullbackEquiv P₀ f g hg).symm p).map (ArtinLocalAlg.pullbackSnd f g hg) =
      p.1.2 :=
  congrArg (fun q : FiberProductSet (pseudodeformationFunctor (Λ := Λ) P₀) f g ↦ q.1.2)
    ((pseudodeformationPullbackEquiv P₀ f g hg).apply_symm_apply p)

end SurjectivePullback
/-- Unconditional strong surjective pullback preservation (`PreservesSurjectivePullbacks`) for
`pseudodeformationFunctor P₀`, implying `HasSurjectivePullbackLifting`, `SatisfiesH1`,
`SatisfiesH2`, and `SatisfiesH4` with no scalar-commutant assumption. -/
instance instPreservesSurjectivePullbacksPseudodeformationFunctor (P₀ : Pseudorep G k) :
    PreservesSurjectivePullbacks (pseudodeformationFunctor (Λ := Λ) P₀) where
  bijective_pullbackComparison f g hg := (pseudodeformationPullbackEquiv P₀ f g hg).bijective

/-- Unconditional Schlessinger theorem for `pseudodeformationFunctor P₀`: for every residual
pseudorepresentation `P₀ : Pseudorep G k`, `pseudodeformationFunctor P₀` satisfies `(H_0)`, strong
surjective pullback preservation, surjective pullback lifting, `(H_1)`, `(H_2)`, and `(H_4)`. -/
theorem pseudodeformationFunctor_schlessinger (P₀ : Pseudorep G k) :
    IsPredeformationFunctor (pseudodeformationFunctor (Λ := Λ) P₀) ∧
      PreservesSurjectivePullbacks (pseudodeformationFunctor (Λ := Λ) P₀) ∧
      HasSurjectivePullbackLifting (pseudodeformationFunctor (Λ := Λ) P₀) ∧
      SatisfiesH1 (pseudodeformationFunctor (Λ := Λ) P₀) ∧
      SatisfiesH2 (pseudodeformationFunctor (Λ := Λ) P₀) ∧
      SatisfiesH4 (pseudodeformationFunctor (Λ := Λ) P₀) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

section RepresentationBridge
variable {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 2) k} {A B : ArtinLocalAlg Λ k}
/-- The pseudodeformation `(tr ∘ ρ, det ∘ ρ)` attached to `ρ : FramedLift ρ₀ A`. -/
def FramedLift.toPseudodeformation (ρ : FramedLift ρ₀ A) :
    Pseudodeformation (Pseudorep.ofGL2 ρ₀) A where
  toPseudorep := Pseudorep.ofGL2 ρ.hom
  map_augmentation := by
    rw [Pseudorep.map_ofGL2]
    exact congrArg Pseudorep.ofGL2 (MonoidHom.ext ρ.augmentation_map)

/-- The underlying pseudorepresentation of `ρ.toPseudodeformation` is `Pseudorep.ofGL2 ρ.hom`. -/
@[simp, grind =] theorem FramedLift.toPseudodeformation_toPseudorep (ρ : FramedLift ρ₀ A) :
    ρ.toPseudodeformation.toPseudorep = Pseudorep.ofGL2 ρ.hom := (rfl)

/-- Conjugating a framed lifting by `kerAugmentationGL (Fin 2) A` preserves its associated
pseudodeformation. -/
@[simp, grind =] theorem FramedLift.toPseudodeformation_smul
    (u : kerAugmentationGL (Fin 2) A) (ρ : FramedLift ρ₀ A) :
    (u • ρ).toPseudodeformation = ρ.toPseudodeformation :=
  Pseudodeformation.ext <|
    Pseudorep.ofGL2_eq_of_conj u.1 fun g ↦ FramedLift.smul_hom_apply u ρ g

/-- Strictly equivalent two-dimensional framed liftings induce identical pseudodeformations. -/
theorem AreStrictlyEquivalent.toPseudodeformation_eq {ρ₁ ρ₂ : FramedLift ρ₀ A}
    (h : AreStrictlyEquivalent ρ₁ ρ₂) : ρ₁.toPseudodeformation = ρ₂.toPseudodeformation := by
  obtain ⟨u, rfl⟩ := areStrictlyEquivalent_iff.mp h
  exact (FramedLift.toPseudodeformation_smul u ρ₁).symm

/-- `FramedLift.toPseudodeformation` is natural with respect to pushforward along `f : A ⟶ B`. -/
@[simp, grind =] theorem FramedLift.map_toPseudodeformation (f : A ⟶ B) (ρ : FramedLift ρ₀ A) :
    (FramedLift.map f ρ).toPseudodeformation = ρ.toPseudodeformation.map f := by
  apply Pseudodeformation.ext
  rw [FramedLift.toPseudodeformation_toPseudorep, Pseudodeformation.map_toPseudorep,
    FramedLift.toPseudodeformation_toPseudorep, Pseudorep.map_ofGL2]
  exact congrArg Pseudorep.ofGL2 (MonoidHom.ext fun g ↦ FramedLift.map_hom_apply f ρ g)

/-- Well-defined map `Deformation ρ₀ A → Pseudodeformation (Pseudorep.ofGL2 ρ₀) A` descending
`FramedLift.toPseudodeformation` across strict equivalence classes. -/
def Deformation.toPseudodeformation :
    Deformation ρ₀ A → Pseudodeformation (Pseudorep.ofGL2 ρ₀) A :=
  Quotient.lift FramedLift.toPseudodeformation fun _ _ h ↦
    (strictEquivSetoid_rel.mp h).toPseudodeformation_eq

/-- Evaluating `Deformation.toPseudodeformation` on a class `Deformation.mk ρ` gives
`ρ.toPseudodeformation`. -/
@[simp, grind =] theorem Deformation.toPseudodeformation_mk (ρ : FramedLift ρ₀ A) :
    (Deformation.mk ρ).toPseudodeformation = ρ.toPseudodeformation := by
  rw [Deformation.mk_def]; rfl

/-- `Deformation.toPseudodeformation` is natural with respect to pushforward along `f : A ⟶ B`. -/
@[simp, grind =] theorem Deformation.map_toPseudodeformation (f : A ⟶ B) (x : Deformation ρ₀ A) :
    (Deformation.map f x).toPseudodeformation = x.toPseudodeformation.map f := by
  induction x using Deformation.ind with
  | mk ρ =>
    rw [Deformation.map_mk, Deformation.toPseudodeformation_mk, Deformation.toPseudodeformation_mk,
      FramedLift.map_toPseudodeformation]

end RepresentationBridge
/-- Natural transformation `Def_{ρ₀} ⟶ Def^ps_{ofGL2 ρ₀}` sending each strict equivalence class
`[ρ] ∈ Deformation ρ₀ A` to its associated two-dimensional pseudodeformation `(tr ∘ ρ, det ∘ ρ)`. -/
def deformationToPseudodeformationNatTrans (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 2) k) :
    deformationFunctor (Λ := Λ) ρ₀ ⟶ pseudodeformationFunctor (Λ := Λ) (Pseudorep.ofGL2 ρ₀) where
  app _ := TypeCat.ofHom Deformation.toPseudodeformation
  naturality _ _ f := by ext x; exact Deformation.map_toPseudodeformation f x

/-- Evaluating `deformationToPseudodeformationNatTrans` at `A` applies
`Deformation.toPseudodeformation`. -/
@[grind =] theorem deformationToPseudodeformationNatTrans_app_apply
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 2) k) (A : ArtinLocalAlg Λ k)
    (x : Deformation ρ₀ A) :
    (deformationToPseudodeformationNatTrans (Λ := Λ) ρ₀).app A x = x.toPseudodeformation := (rfl)

/-- Evaluating `deformationToPseudodeformationNatTrans` at `A` on `Deformation.mk ρ` returns
`ρ.toPseudodeformation`. -/
@[simp, grind =] theorem deformationToPseudodeformationNatTrans_app_mk
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 2) k) (A : ArtinLocalAlg Λ k)
    (ρ : FramedLift ρ₀ A) :
    ConcreteCategory.hom (X := (deformationFunctor (Λ := Λ) ρ₀).obj A)
      (Y := Pseudodeformation (Pseudorep.ofGL2 ρ₀) A)
      ((deformationToPseudodeformationNatTrans (Λ := Λ) ρ₀).app A) (Deformation.mk ρ) =
      ρ.toPseudodeformation :=
  Deformation.toPseudodeformation_mk ρ

/-- Composing `toDeformationNatTrans` with `deformationToPseudodeformationNatTrans` evaluates on a
framed lifting `ρ` to `FramedLift.toPseudodeformation ρ`. -/
theorem toDeformationNatTrans_comp_deformationToPseudodeformationNatTrans_app
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 2) k) (A : ArtinLocalAlg Λ k)
    (ρ : FramedLift ρ₀ A) :
    (toDeformationNatTrans (Λ := Λ) ρ₀ ≫
      deformationToPseudodeformationNatTrans (Λ := Λ) ρ₀).app A ρ = ρ.toPseudodeformation := by
  rw [NatTrans.comp_app]
  exact (congrArg ((deformationToPseudodeformationNatTrans (Λ := Λ) ρ₀).app A)
    (toDeformationNatTrans_app_apply ρ₀ A ρ)).trans
    (deformationToPseudodeformationNatTrans_app_mk ρ₀ A ρ)

end PseudodeformationSchlessinger

end GaloisDeformation
