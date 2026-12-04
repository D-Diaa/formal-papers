module

public import PaperLib.NumberTheory.GaloisDeformation.MatrixReconstruction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AdicCyclotomicParity
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.NebentypusGaloisLift
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.NewformGaloisAssembly
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RibetNonSplitting

/-!
# Characteristic-Free Quadratic-Unit Pseudorepresentation Gluing and Modular Galois Assembly

For a normalized cuspidal newform `f : HeckeRing.GL2.Newform N (k : ℤ)` (`k ≥ 2`) and a height-one
prime `𝔭` of `𝓞 K_f`, this module establishes characteristic-free quadratic-unit
pseudorepresentation extraction, mod-`𝔪^m` Chebotarev–Cauchy gluing on `Gal(ℚ̄/ℚ)`, two-prime
auxiliary level lowering, and Wiles hyperbolic `GL₂` reconstruction under standard Lean axioms:

1. **Characteristic-free quadratic-unit trace identities (including `p = 2`)**: given a group
   homomorphism `π : G →* Aˣ` into the units of an associative ring `A`, an injective central ring
   homomorphism `ι : R →+* A` from a commutative ring `R`, a multiplicative character `D : G →* R`,
   and a map `T : G → R` satisfying `(π g)^2 - ι(T g)(π g) + ι(D g) = 0` for all `g ∈ G`, pure ring
   algebra in `A` proves `T(1) = 2`, `T(gh) = T(hg)`, `T(g)^2 - T(g^2) = 2 D(g)`, the
   anticommutator identity `{π g, π h} = ι(T h) π g + ι(T g) π h - ι(T g T h - T(gh))`, and the
   two-dimensional trilinear Cayley–Hamilton trace identity. Whenever multiplication by `2` is
   injective on `R`, `T` and `D` assemble into a genuine `GaloisDeformation.Pseudorep G R`.
2. **Mod-`𝔪^m` Cauchy gluing on `Gal(ℚ̄/ℚ)` (`HasModPowQuadraticRealization`)**: from compatible
   mod-`𝔪^m` quadratic Frobenius realizations away from `M * residuePrime 𝔭`, Krull Chebotarev
   density (`dense_goodArithFrobSet`) extends the trace uniquely across open congruence cosets and
   passes to the `𝔪`-adic limit in `𝔭.adicCompletionIntegers K_f` to produce a unique continuous
   pseudorepresentation `P_M` over `𝔭.adicCompletion K_f`.
3. **Auxiliary-prime level lowering and Wiles `GL₂` reconstruction**: comparing `M₁ = q₁ N` and
   `M₂ = q₂ N` at two distinct auxiliary primes `q₁ ≠ q₂` (`q_i ≥ 5`) coprime to
   `N * residuePrime 𝔭` eliminates ramification at both `q₁` and `q₂`; archimedean complex
   conjugation supplies an odd involution, Ribet's Rankin–Selberg non-splitting theorem forces a
   nonzero Wiles hyperbolic pairing, and `GaloisDeformation.wilesGL2Hom` together with
   `NewformGaloisAssembly.exists_galoisRep_adicCompletion_of_trace_det` yields the full modular
   `𝔭`-adic Galois representation package.

## Main definitions

* `PseudorepEigenplaneGluing.pseudorepOfQuadraticUnit`: two-dimensional pseudorepresentation
  extracted from a quadratic unit equation when multiplication by `2` is injective.
* `PseudorepEigenplaneGluing.newformDetCharInt`: integral determinant character
  `Gal(ℚ̄/ℚ) →* (𝔭.adicCompletionIntegers K_f)ˣ` lifting `newformDetChar f hk 𝔭`.
* `PseudorepEigenplaneGluing.HasModPowQuadraticRealization`: textbook mod-`𝔪^m` finite-ring
  quadratic Frobenius realization predicate at auxiliary level `M`.

## Main results

* `PseudorepEigenplaneGluing.quadraticUnit_trace_one`,
  `PseudorepEigenplaneGluing.quadraticUnit_trace_mul_comm`,
  `PseudorepEigenplaneGluing.quadraticUnit_trace_sq_sub_trace_sq`,
  `PseudorepEigenplaneGluing.quadraticUnit_anticommutator`,
  `PseudorepEigenplaneGluing.quadraticUnit_trace_trilinear`: characteristic-free trace and
  anticommutator identities from a quadratic unit relation.
* `PseudorepEigenplaneGluing.existsUnique_pseudorep_of_hasModPowQuadraticRealization`: unique
  Krull-continuous `𝔭`-adic pseudorepresentation glued from `HasModPowQuadraticRealization`.
* `PseudorepEigenplaneGluing.isOddInvolution_of_isArchimedeanConj`,
  `PseudorepEigenplaneGluing.exists_wilesPairing_ne_zero_of_matching_newform`,
  `PseudorepEigenplaneGluing.exists_gl2Rep_of_continuous_pseudorep_matching_newform`: oddness at
  archimedean conjugation, Ribet non-vanishing of Wiles's pairing, and `GL₂` reconstruction.
* `PseudorepEigenplaneGluing.exists_galoisRep_adicCompletion_of_auxPrime_realization`,
  `PseudorepEigenplaneGluing.exists_galoisRep_adicCompletion_of_hasModPowQuadraticRealization`,
  `PseudorepEigenplaneGluing.exists_galoisRep_adicCompletion_of_goodReduction_realization`:
  full modular `𝔭`-adic Galois representation assembly via two-prime level lowering.

## References

* A. Wiles, *On ordinary `λ`-adic representations associated to modular forms*, Invent. Math.
  **94** (1988), 529–573.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*, Duke Math.
  J. **63** (1991), 281–332.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Soc. Math. France (2009), Chapter 1.
* P. Deligne, *Formes modulaires et représentations ℓ-adiques*, Séminaire Bourbaki, Exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Lecture Notes in
  Math. **601**, Springer (1977), 17–51.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open PaperLib.GaloisRepresentation.ModularNewform
open scoped MatrixGroups NumberField Pointwise Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.PseudorepEigenplaneGluing

/-! ### 1. Characteristic-Free Quadratic-Unit Pseudorepresentation Extraction -/

section AbstractQuadraticUnit

variable {G R A : Type*} [Group G] [CommRing R] [Ring A]

/-- Right-multiplying `(π g)^2 - ι(T g)(π g) + ι(D g) = 0` by `(π g)⁻¹` expresses `ι(D g) (π g)⁻¹`
linearly as `ι(T g) - π g` in `A`. -/
theorem quadraticUnit_mul_inv_eq {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0) (g : G) :
    ι (D g) * (↑(π g)⁻¹ : A) = ι (T g) - (π g : A) := by
  have h := congrArg (· * (↑(π g)⁻¹ : A)) (hquad g)
  simp only [zero_mul, add_mul, sub_mul, sq, mul_assoc, Units.mul_inv, mul_one] at h
  have hid : (ι (D g) * (↑(π g)⁻¹ : A)) - (ι (T g) - (π g : A)) =
      (π g : A) - ι (T g) + ι (D g) * (↑(π g)⁻¹ : A) := by abel
  exact sub_eq_zero.mp (hid.trans h)

/-- Uniqueness of the linear coefficient `t ∈ R` in `(u : A)^2 - ι t · u + d = 0` for `u ∈ Aˣ` and
injective `ι : R →+* A`. -/
theorem quadraticUnit_trace_eq_of_quad {ι : R →+* A} (hinj : Function.Injective ι)
    (u : Aˣ) {t₁ t₂ : R} {d : A}
    (h₁ : (u : A) ^ 2 - ι t₁ * (u : A) + d = 0)
    (h₂ : (u : A) ^ 2 - ι t₂ * (u : A) + d = 0) :
    t₁ = t₂ := by
  have hsub : (ι t₂ - ι t₁) * (u : A) = 0 := by
    have hid : (ι t₂ - ι t₁) * (u : A) =
        ((u : A) ^ 2 - ι t₁ * (u : A) + d) - ((u : A) ^ 2 - ι t₂ * (u : A) + d) := by
      noncomm_ring
    rw [hid, h₁, h₂, sub_zero]
  have hmul := congrArg (· * (↑u⁻¹ : A)) hsub
  rw [mul_assoc, Units.mul_inv, mul_one, zero_mul, ← map_sub] at hmul
  exact (sub_eq_zero.mp (hinj (hmul.trans (map_zero ι).symm))).symm

/-- Evaluating `(π g)^2 - ι(T g)(π g) + ι(D g) = 0` at `g = 1` forces `T 1 = 2` in every
characteristic. -/
theorem quadraticUnit_trace_one {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hinj : Function.Injective ι)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0) :
    T 1 = 2 := by
  have h1 := hquad 1
  rw [map_one, Units.val_one, one_pow, mul_one, map_one, map_one] at h1
  have hid : ι 2 - ι (T 1) = (1 : A) - ι (T 1) + 1 := by
    rw [map_ofNat, ← one_add_one_eq_two]
    abel
  exact hinj (sub_eq_zero.mp (hid.trans h1)).symm

/-- Cyclic trace symmetry `T(g * h) = T(h * g)` in every characteristic, proved by conjugating the
inversion identity `ι(D(gh))(π h)⁻¹(π g)⁻¹ = ι(T(gh)) - π g · π h` by `(π g)⁻¹`. -/
theorem quadraticUnit_trace_mul_comm {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hinj : Function.Injective ι) (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0) (g h : G) :
    T (g * h) = T (h * g) := by
  let X : A := π g
  let Y : A := π h
  let Xi : A := ↑(π g)⁻¹
  let Yi : A := ↑(π h)⁻¹
  have hgh := quadraticUnit_mul_inv_eq hquad (g * h)
  have hhg := quadraticUnit_mul_inv_eq hquad (h * g)
  rw [map_mul π, _root_.mul_inv_rev, Units.val_mul, Units.val_mul] at hgh hhg
  have hconj_lhs :
      Xi * (ι (D (g * h)) * (Yi * Xi)) * X = ι (D (h * g)) * (Xi * Yi) := by
    have hD : D (g * h) = D (h * g) := by rw [map_mul, map_mul, mul_comm]
    calc
      Xi * (ι (D (g * h)) * (Yi * Xi)) * X
          = (Xi * ι (D (g * h))) * Yi * (Xi * X) := by noncomm_ring
      _ = (ι (D (g * h)) * Xi) * Yi * 1 := by
          rw [← hcomm (D (g * h)) Xi, show Xi * X = 1 from Units.inv_mul (π g)]
      _ = ι (D (h * g)) * (Xi * Yi) := by rw [hD]; noncomm_ring
  have hconj_rhs :
      Xi * (ι (T (g * h)) - X * Y) * X = ι (T (g * h)) - Y * X := by
    calc
      Xi * (ι (T (g * h)) - X * Y) * X
          = (Xi * ι (T (g * h))) * X - (Xi * X) * Y * X := by noncomm_ring
      _ = (ι (T (g * h)) * Xi) * X - 1 * Y * X := by
          rw [← hcomm (T (g * h)) Xi, show Xi * X = 1 from Units.inv_mul (π g)]
      _ = ι (T (g * h)) * (Xi * X) - Y * X := by noncomm_ring
      _ = ι (T (g * h)) - Y * X := by
          rw [show Xi * X = 1 from Units.inv_mul (π g), mul_one]
  have heq : ι (T (g * h)) - Y * X = ι (T (h * g)) - Y * X := by
    rw [← hconj_rhs, ← hhg, ← hconj_lhs]
    exact congrArg (fun z ↦ Xi * z * X) hgh.symm
  exact hinj (sub_left_inj.mp heq)

/-- Characteristic-free Newton relation `T(g)^2 - T(g^2) = 2 * D(g)`, proved by squaring
`(π g)^2 = ι(T g)(π g) - ι(D g)` and cancelling `(π(g^2))⁻¹`. -/
theorem quadraticUnit_trace_sq_sub_trace_sq {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hinj : Function.Injective ι) (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0) (g : G) :
    T g ^ 2 - T (g ^ 2) = 2 * D g := by
  let X : A := π g
  have hX2 : X ^ 2 = ι (T g) * X - ι (D g) := by
    have hid : X ^ 2 - (ι (T g) * X - ι (D g)) = X ^ 2 - ι (T g) * X + ι (D g) := by abel
    exact sub_eq_zero.mp (hid.trans (hquad g))
  have hTX : ι (T g) * X = X ^ 2 + ι (D g) := by
    have hid : ι (T g) * X - (X ^ 2 + ι (D g)) = -(X ^ 2 - ι (T g) * X + ι (D g)) := by abel
    exact sub_eq_zero.mp (hid.trans (neg_eq_zero.mpr (hquad g)))
  have hp1 : (ι (T g) * X) * (ι (T g) * X) = ι (T g ^ 2) * X ^ 2 := by
    calc
      (ι (T g) * X) * (ι (T g) * X) = ι (T g) * (X * ι (T g)) * X := by noncomm_ring
      _ = ι (T g) * (ι (T g) * X) * X := by rw [← hcomm (T g) X]
      _ = (ι (T g) * ι (T g)) * (X * X) := by noncomm_ring
      _ = ι (T g ^ 2) * X ^ 2 := by rw [← map_mul, ← sq, ← sq]
  have hp2 : (ι (T g) * X) * ι (D g) = ι (D g) * X ^ 2 + ι (D g ^ 2) := by
    rw [← hcomm (D g) (ι (T g) * X), hTX, mul_add, ← map_mul, ← sq (D g)]
  have hp3 : ι (D g) * (ι (T g) * X) = ι (D g) * X ^ 2 + ι (D g ^ 2) := by
    rw [hTX, mul_add, ← map_mul, ← sq (D g)]
  have hsq4 : (X ^ 2) ^ 2 = ι (T g ^ 2 - 2 * D g) * X ^ 2 - ι (D g ^ 2) := by
    calc
      (X ^ 2) ^ 2 = (ι (T g) * X - ι (D g)) * (ι (T g) * X - ι (D g)) := by
          rw [sq (X ^ 2), hX2]
      _ = (ι (T g) * X) * (ι (T g) * X) - (ι (T g) * X) * ι (D g) -
            ι (D g) * (ι (T g) * X) + ι (D g) * ι (D g) := by noncomm_ring
      _ = ι (T g ^ 2) * X ^ 2 - (ι (D g) * X ^ 2 + ι (D g ^ 2)) -
            (ι (D g) * X ^ 2 + ι (D g ^ 2)) + ι (D g ^ 2) := by
          rw [hp1, hp2, hp3, ← map_mul, ← sq (D g)]
      _ = (ι (T g ^ 2) - (ι (D g) + ι (D g))) * X ^ 2 - ι (D g ^ 2) := by noncomm_ring
      _ = ι (T g ^ 2 - 2 * D g) * X ^ 2 - ι (D g ^ 2) := by
          rw [← two_mul, ← map_ofNat ι 2, ← map_mul, ← map_sub]
  have hg2 : (π (g ^ 2) : A) ^ 2 - ι (T g ^ 2 - 2 * D g) * (π (g ^ 2) : A) + ι (D (g ^ 2)) = 0 := by
    rw [map_pow, Units.val_pow_eq_pow_val, map_pow D g 2, hsq4]
    abel
  have heq := quadraticUnit_trace_eq_of_quad hinj (π (g ^ 2)) hg2 (hquad (g ^ 2))
  linear_combination heq

/-- Characteristic-free anticommutator formula
`π g · π h + π h · π g = ι(T h) π g + ι(T g) π h - ι(T g · T h - T(gh))` in `A`. -/
theorem quadraticUnit_anticommutator {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0) (g h : G) :
    (π g : A) * (π h : A) + (π h : A) * (π g : A) =
      ι (T h) * (π g : A) + ι (T g) * (π h : A) - ι (T g * T h - T (g * h)) := by
  let X : A := π g
  let Y : A := π h
  let Xi : A := ↑(π g)⁻¹
  let Yi : A := ↑(π h)⁻¹
  have hg := quadraticUnit_mul_inv_eq hquad g
  have hh := quadraticUnit_mul_inv_eq hquad h
  have hgh := quadraticUnit_mul_inv_eq hquad (g * h)
  rw [map_mul π, _root_.mul_inv_rev, Units.val_mul, Units.val_mul] at hgh
  have hprod_lhs : (ι (D h) * Yi) * (ι (D g) * Xi) = ι (T (g * h)) - X * Y := by
    have hD : D h * D g = D (g * h) := by rw [map_mul, mul_comm]
    calc
      (ι (D h) * Yi) * (ι (D g) * Xi)
          = ι (D h) * (Yi * ι (D g)) * Xi := by noncomm_ring
      _ = ι (D h) * (ι (D g) * Yi) * Xi := by rw [← hcomm (D g) Yi]
      _ = (ι (D h) * ι (D g)) * (Yi * Xi) := by noncomm_ring
      _ = ι (D (g * h)) * (Yi * Xi) := by rw [← map_mul, hD]
      _ = ι (T (g * h)) - X * Y := hgh
  have hprod_rhs :
      (ι (T h) - Y) * (ι (T g) - X) =
        ι (T g * T h) - ι (T h) * X - ι (T g) * Y + Y * X := by
    calc
      (ι (T h) - Y) * (ι (T g) - X)
          = ι (T h) * ι (T g) - ι (T h) * X - Y * ι (T g) + Y * X := by noncomm_ring
      _ = ι (T g * T h) - ι (T h) * X - ι (T g) * Y + Y * X := by
          rw [← hcomm (T g) Y, ← map_mul, mul_comm (T h) (T g)]
  have hmatch :
      ι (T (g * h)) - X * Y = ι (T g * T h) - ι (T h) * X - ι (T g) * Y + Y * X := by
    rw [← hprod_lhs, hh, hg, hprod_rhs]
  rw [map_sub]
  have hid : (X * Y + Y * X) - (ι (T h) * X + ι (T g) * Y - (ι (T g * T h) - ι (T (g * h)))) =
      (ι (T g * T h) - ι (T h) * X - ι (T g) * Y + Y * X) - (ι (T (g * h)) - X * Y) := by abel
  exact sub_eq_zero.mp (hid.trans (sub_eq_zero.mpr hmatch.symm))

private def antiComm (a b : A) : A := a * b + b * a

private theorem antiComm_assoc_split (x y z : A) :
    antiComm (antiComm x y) z = antiComm (x * y) z + antiComm (y * x) z := by
  simp only [antiComm]; noncomm_ring

private theorem antiComm_add_left (a₁ a₂ b : A) :
    antiComm (a₁ + a₂) b = antiComm a₁ b + antiComm a₂ b := by
  simp only [antiComm]; noncomm_ring

private theorem antiComm_sub_left (a₁ a₂ b : A) :
    antiComm (a₁ - a₂) b = antiComm a₁ b - antiComm a₂ b := by
  simp only [antiComm]; noncomm_ring

private theorem antiComm_central_mul {ι : R →+* A} (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (r : R) (a b : A) :
    antiComm (ι r * a) b = ι r * antiComm a b := by
  dsimp only [antiComm]; rw [mul_assoc, ← mul_assoc b (ι r) a, ← hcomm r b, mul_assoc, mul_add]

private theorem antiComm_central_const {ι : R →+* A} (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (r : R) (b : A) :
    antiComm (ι r) b = ι (2 * r) * b := by
  dsimp only [antiComm]; rw [← hcomm r b, map_mul, map_ofNat, two_mul, add_mul]

/-- Characteristic-free two-dimensional trilinear Cayley–Hamilton trace identity
`T(ghl) + T(glh) = T(g) T(hl) + T(h) T(gl) + T(l) T(gh) - T(g) T(h) T(l)` (including `p = 2`),
proved by expanding `{{π g, π h}, π l} = {π(gh), π l} + {π(hg), π l}` in two ways in `A`. -/
theorem quadraticUnit_trace_trilinear {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hinj : Function.Injective ι) (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0) (g h l : G) :
    T (g * h * l) + T (g * l * h) =
      T g * T (h * l) + T h * T (g * l) + T l * T (g * h) - T g * T h * T l := by
  let X : A := π g
  let Y : A := π h
  let Z : A := π l
  have hanti : ∀ x y : G,
      antiComm (π x : A) (π y : A) =
        ι (T y) * (π x : A) + ι (T x) * (π y : A) - ι (T x * T y - T (x * y)) :=
    quadraticUnit_anticommutator hcomm hquad
  have hsymm : ∀ x y : G, T (x * y) = T (y * x) :=
    quadraticUnit_trace_mul_comm hinj hcomm hquad
  have hexp1 :
      antiComm (antiComm X Y) Z =
        (ι (T h * T l) * X + ι (T g * T l) * Y + ι (2 * T (g * h)) * Z) +
          ι (T g * T (h * l) + T h * T (g * l) - 2 * T g * T h * T l) := by
    rw [show antiComm X Y =
      ι (T h) * X + ι (T g) * Y - ι (T g * T h - T (g * h)) from hanti g h,
      antiComm_sub_left, antiComm_add_left, antiComm_central_mul hcomm,
      antiComm_central_mul hcomm, antiComm_central_const hcomm,
      show antiComm X Z =
        ι (T l) * X + ι (T g) * Z - ι (T g * T l - T (g * l)) from hanti g l,
      show antiComm Y Z =
        ι (T l) * Y + ι (T h) * Z - ι (T h * T l - T (h * l)) from hanti h l]
    have hZ_coeff :
        ι (T h) * (ι (T g) * Z) + ι (T g) * (ι (T h) * Z) -
            ι (2 * (T g * T h - T (g * h))) * Z =
          ι (2 * T (g * h)) * Z := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← sub_mul, ← map_add,
        ← map_sub]
      exact congrArg (fun r ↦ ι r * Z) (by ring)
    have h1_coeff :
        -(ι (T h) * ι (T g * T l - T (g * l)) + ι (T g) * ι (T h * T l - T (h * l))) =
          ι (T g * T (h * l) + T h * T (g * l) - 2 * T g * T h * T l) := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_neg]
      exact congrArg ι (by ring)
    calc
      ι (T h) * (ι (T l) * X + ι (T g) * Z - ι (T g * T l - T (g * l))) +
          ι (T g) * (ι (T l) * Y + ι (T h) * Z - ι (T h * T l - T (h * l))) -
          ι (2 * (T g * T h - T (g * h))) * Z
          = ((ι (T h) * ι (T l)) * X + (ι (T g) * ι (T l)) * Y +
              (ι (T h) * (ι (T g) * Z) + ι (T g) * (ι (T h) * Z) -
                ι (2 * (T g * T h - T (g * h))) * Z)) +
              (-(ι (T h) * ι (T g * T l - T (g * l)) +
                ι (T g) * ι (T h * T l - T (h * l)))) := by noncomm_ring
      _ = (ι (T h * T l) * X + ι (T g * T l) * Y + ι (2 * T (g * h)) * Z) +
            ι (T g * T (h * l) + T h * T (g * l) - 2 * T g * T h * T l) := by
          rw [← map_mul, ← map_mul, hZ_coeff, h1_coeff]
  have hexp2 :
      antiComm (X * Y) Z + antiComm (Y * X) Z =
        (ι (T h * T l) * X + ι (T g * T l) * Y + ι (2 * T (g * h)) * Z) +
          ι (T (g * h * l) + T (g * l * h) - T l * T (g * h) - T g * T h * T l) := by
    have hXY : X * Y = (π (g * h) : A) := by rw [map_mul, Units.val_mul]
    have hYX : Y * X = (π (h * g) : A) := by rw [map_mul, Units.val_mul]
    have hthgl : T (h * g * l) = T (g * l * h) := by
      rw [mul_assoc h g l, hsymm h (g * l)]
    rw [hXY, hYX, hanti (g * h) l, hanti (h * g) l, ← hXY, ← hYX, hsymm h g, hthgl]
    have hXY_sum :
        ι (T l) * (X * Y) + ι (T l) * (Y * X) =
          ι (T h * T l) * X + ι (T g * T l) * Y - ι (T l * (T g * T h - T (g * h))) := by
      have huxy : X * Y + Y * X = antiComm X Y := rfl
      rw [← mul_add, huxy, hanti g h, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul,
        ← map_mul, ← map_mul, mul_comm (T l) (T h), mul_comm (T l) (T g)]
    have hZ2 : ι (T (g * h)) * Z + ι (T (g * h)) * Z = ι (2 * T (g * h)) * Z := by
      rw [← add_mul, ← map_add, ← two_mul]
    have h1_rhs :
        -(ι (T l * (T g * T h - T (g * h))) + ι (T (g * h) * T l - T (g * h * l)) +
            ι (T (g * h) * T l - T (g * l * h))) =
          ι (T (g * h * l) + T (g * l * h) - T l * T (g * h) - T g * T h * T l) := by
      rw [← map_add, ← map_add, ← map_neg]
      exact congrArg ι (by ring)
    calc
      (ι (T l) * (X * Y) + ι (T (g * h)) * Z - ι (T (g * h) * T l - T (g * h * l))) +
          (ι (T l) * (Y * X) + ι (T (g * h)) * Z - ι (T (g * h) * T l - T (g * l * h)))
          = (ι (T l) * (X * Y) + ι (T l) * (Y * X)) +
              (ι (T (g * h)) * Z + ι (T (g * h)) * Z) -
              (ι (T (g * h) * T l - T (g * h * l)) +
                ι (T (g * h) * T l - T (g * l * h))) := by abel
      _ = (ι (T h * T l) * X + ι (T g * T l) * Y + ι (2 * T (g * h)) * Z) +
            (-(ι (T l * (T g * T h - T (g * h))) +
              ι (T (g * h) * T l - T (g * h * l)) +
              ι (T (g * h) * T l - T (g * l * h)))) := by
          rw [hXY_sum, hZ2]
          abel
      _ = (ι (T h * T l) * X + ι (T g * T l) * Y + ι (2 * T (g * h)) * Z) +
            ι (T (g * h * l) + T (g * l * h) - T l * T (g * h) - T g * T h * T l) := by
          rw [h1_rhs]
  have hsplit := antiComm_assoc_split X Y Z
  rw [hexp1, hexp2] at hsplit
  have hscalar := hinj (add_left_cancel hsplit).symm
  linear_combination hscalar

/-- Over any commutative ring `R` where multiplication by `2` is injective, binary symmetry, the
Newton trace-determinant identity `T(g)^2 - T(g^2) = 2 D(g)`, and the trilinear trace identity
imply the quadratic Cayley–Hamilton trace relation `T(g^2 h) - T(g) T(gh) + D(g) T(h) = 0`. -/
theorem cayley_hamilton_trace_of_trilinear_of_two_mul_injective {M₀ : Type*} [Monoid M₀]
    {T : M₀ → R} {D : M₀ →* R}
    (h2 : ∀ x y : R, 2 * x = 2 * y → x = y)
    (hcomm : ∀ g h : M₀, T (g * h) = T (h * g))
    (hsq : ∀ g : M₀, T g ^ 2 - T (g ^ 2) = 2 * D g)
    (htri : ∀ g h l : M₀,
      T (g * h * l) + T (g * l * h) =
        T g * T (h * l) + T h * T (g * l) + T l * T (g * h) - T g * T h * T l)
    (g h : M₀) :
    T (g ^ 2 * h) - T g * T (g * h) + D g * T h = 0 := by
  have hspec := htri g g h
  have hghg : T (g * h * g) = T (g ^ 2 * h) := by
    rw [hcomm (g * h) g, ← mul_assoc g g h, ← sq]
  rw [← sq g, hghg] at hspec
  apply h2 _ 0
  rw [mul_zero]
  linear_combination hspec - T h * hsq g

/-- Two-dimensional pseudorepresentation `Pseudorep G R` extracted from a quadratic unit relation
`(π g)^2 - ι(T g)(π g) + ι(D g) = 0` when multiplication by `2` is injective on `R`. -/
@[expose]
def pseudorepOfQuadraticUnit {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hinj : Function.Injective ι) (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0)
    (h2 : ∀ x y : R, 2 * x = 2 * y → x = y) :
    GaloisDeformation.Pseudorep G R where
  trace := T
  det := D
  trace_one := quadraticUnit_trace_one hinj hquad
  trace_mul_comm := quadraticUnit_trace_mul_comm hinj hcomm hquad
  cayley_hamilton_trace :=
    cayley_hamilton_trace_of_trilinear_of_two_mul_injective h2
      (quadraticUnit_trace_mul_comm hinj hcomm hquad)
      (quadraticUnit_trace_sq_sub_trace_sq hinj hcomm hquad)
      (quadraticUnit_trace_trilinear hinj hcomm hquad)
  trace_trilinear := quadraticUnit_trace_trilinear hinj hcomm hquad

/-- Trace projection of `pseudorepOfQuadraticUnit`. -/
@[simp]
theorem pseudorepOfQuadraticUnit_trace {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hinj : Function.Injective ι) (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0)
    (h2 : ∀ x y : R, 2 * x = 2 * y → x = y) (g : G) :
    (pseudorepOfQuadraticUnit hinj hcomm hquad h2).trace g = T g := by rfl

/-- Determinant projection of `pseudorepOfQuadraticUnit`. -/
@[simp]
theorem pseudorepOfQuadraticUnit_det {ι : R →+* A} {π : G →* Aˣ} {D : G →* R} {T : G → R}
    (hinj : Function.Injective ι) (hcomm : ∀ (r : R) (a : A), ι r * a = a * ι r)
    (hquad : ∀ g : G, (π g : A) ^ 2 - ι (T g) * (π g : A) + ι (D g) = 0)
    (h2 : ∀ x y : R, 2 * x = 2 * y → x = y) :
    (pseudorepOfQuadraticUnit hinj hcomm hquad h2).det = D := by rfl

end AbstractQuadraticUnit

/-! ### 2. Mod-`𝔪^m` Chebotarev–Cauchy Gluing on `Gal(ℚ̄/ℚ)` -/

section ModPowCauchyGluing

private theorem coe_algebraMap_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝔭.adicCompletionIntegers K) r : 𝔭.adicCompletionIntegers K) :
        𝔭.adicCompletion K) =
      algebraMap K (𝔭.adicCompletion K) (r : K) :=
  (𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := K) r).symm

private theorem mem_adicCompletionIntegers_newformDetChar {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (newformDetChar f hk 𝔭 g : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ∈
      𝔭.adicCompletionIntegers (TauCeti.CoefficientField f) := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  let F := 𝔭.adicCompletion (TauCeti.CoefficientField f)
  let 𝒪_𝔭 := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)
  let _ : NeZero (N * residuePrime 𝔭) :=
    ⟨mul_ne_zero (NeZero.ne N) (prime_residuePrime 𝔭).ne_zero⟩
  obtain ⟨_, _, hcyc_frob⟩ := AdicCyclotomicParity.adicCyclotomicChar_continuous_odd_frobenius 𝔭
  obtain ⟨_, _, hneb_frob⟩ := NebentypusGaloisLift.galoisNebentypusChar_openKer_parity_frobenius f
  let S : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    (fun σ ↦ (newformDetChar f hk 𝔭 σ : F)) ⁻¹' (𝒪_𝔭 : Set F)
  have hS_closed : IsClosed S :=
    (Valued.isClosed_valuationSubring F).preimage
      (NewformGaloisAssembly.continuous_newformDetChar f hk 𝔭)
  have hfrob_sub : goodArithFrobSet (N * residuePrime 𝔭) ⊆ S := by
    rintro σ ⟨ℓ, hℓ, hℓM, Q, _, _, hσ⟩
    have hℓN : ¬ ℓ ∣ N := fun hd ↦ hℓM (dvd_mul_of_dvd_left hd _)
    have hℓp : ℓ ≠ residuePrime 𝔭 := fun heq ↦ hℓM (heq ▸ dvd_mul_left _ N)
    have hℓ𝔭 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal :=
      (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp
    change (newformDetChar f hk 𝔭 σ : F) ∈ 𝒪_𝔭
    rw [coe_newformDetChar_apply, (hneb_frob ℓ hℓ hℓN Q).2 σ hσ, (hcyc_frob ℓ hℓ hℓ𝔭 Q).2 σ hσ,
      ← coe_algebraMap_adicCompletionIntegers 𝔭]
    exact mul_mem (Subtype.prop _) (pow_mem (natCast_mem 𝒪_𝔭 ℓ) (k - 1))
  exact hS_closed.closure_subset_iff.mpr hfrob_sub
    ((ChebotarevFrobeniusRigidity.dense_goodArithFrobSet
      (N * residuePrime 𝔭)).closure_eq.symm ▸ Set.mem_univ g)

/-- Integral global determinant character `Gal(ℚ̄/ℚ) →* (𝔭.adicCompletionIntegers K_f)ˣ` lifting
`newformDetChar f hk 𝔭`. -/
noncomputable def newformDetCharInt {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))ˣ where
  toFun g :=
    { val := ⟨(newformDetChar f hk 𝔭 g : 𝔭.adicCompletion (TauCeti.CoefficientField f)),
        mem_adicCompletionIntegers_newformDetChar f hk 𝔭 g⟩
      inv := ⟨(newformDetChar f hk 𝔭 g⁻¹ : 𝔭.adicCompletion (TauCeti.CoefficientField f)),
        mem_adicCompletionIntegers_newformDetChar f hk 𝔭 g⁻¹⟩
      val_inv := Subtype.ext (by
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one, ← Units.val_mul, ← map_mul,
          mul_inv_cancel, map_one, Units.val_one])
      inv_val := Subtype.ext (by
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one, ← Units.val_mul, ← map_mul,
          inv_mul_cancel, map_one, Units.val_one]) }
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' g₁ g₂ := Units.ext (Subtype.ext (by simp [map_mul]))

/-- Coercion of `newformDetCharInt f hk 𝔭 σ` to `𝔭.adicCompletion K_f` recovers
`newformDetChar f hk 𝔭 σ`. -/
@[simp]
theorem coe_newformDetCharInt_apply {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ((newformDetCharInt f hk 𝔭 σ : 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :
        𝔭.adicCompletion (TauCeti.CoefficientField f)) =
      (newformDetChar f hk 𝔭 σ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) := by
  rfl

/-- Krull-to-`𝔪`-adic continuity of `newformDetCharInt f hk 𝔭`. -/
theorem continuous_newformDetCharInt {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    Continuous (fun σ ↦
      (newformDetCharInt f hk 𝔭 σ :
        𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))) :=
  Continuous.subtype_mk (NewformGaloisAssembly.continuous_newformDetChar f hk 𝔭)
    (mem_adicCompletionIntegers_newformDetChar f hk 𝔭)

private theorem newformDetCharInt_inertia_eq_one {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓp : ℓ ≠ residuePrime 𝔭)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :
    newformDetCharInt f hk 𝔭 τ = 1 := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  have hℓ𝔭 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal :=
    (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp
  have hneb : galoisNebentypusChar f τ = 1 :=
    MonoidHom.mem_ker.mp (NebentypusGaloisLift.galoisNebentypusChar_inertia_le_ker f hℓN Q hτ)
  have hcyc : adicCyclotomicChar 𝔭 τ = 1 :=
    MonoidHom.mem_ker.mp (AdicCyclotomicParity.adicCyclotomicChar_inertia_le_ker 𝔭 hℓ hℓ𝔭 Q hτ)
  apply Units.ext
  apply Subtype.ext
  rw [coe_newformDetCharInt_apply, coe_newformDetChar_apply, hneb, hcyc]
  simp

private theorem newformDetCharInt_isArithFrobAt {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓp : ℓ ≠ residuePrime 𝔭)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    (newformDetCharInt f hk 𝔭 σ : 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) =
      algebraMap (𝓞 (TauCeti.CoefficientField f))
        (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))
        (Matrix.GeneralLinearGroup.newformCharInt f
          (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) *
          (ℓ : 𝓞 (TauCeti.CoefficientField f)) ^ (k - 1)) := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  have hℓ𝔭 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal :=
    (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp
  have hneb := NebentypusGaloisLift.galoisNebentypusChar_isArithFrobAt f hℓ hℓN Q hσ
  have hcyc := AdicCyclotomicParity.adicCyclotomicChar_isArithFrobAt 𝔭 hℓ hℓ𝔭 Q hσ
  apply Subtype.ext
  rw [coe_newformDetCharInt_apply, coe_newformDetChar_apply, hneb, hcyc]
  change _ = algebraMap _ _ (algebraMap (𝓞 (TauCeti.CoefficientField f))
    (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) _)
  simp only [map_mul, map_pow, map_natCast, ValuationSubring.algebraMap_apply,
    coe_algebraMap_adicCompletionIntegers 𝔭]

/-- Mod-`𝔪^m` finite-ring quadratic Frobenius realization of a cuspidal newform `f` at auxiliary
level `M`: for every `m ≥ 1`, there exist a finite ring `A`, an injective central ring homomorphism
`ι : (𝒪_{K_f, 𝔭} ⧸ 𝔪^m) →+* A`, and an open-kernel group homomorphism `π : Gal(ℚ̄/ℚ) →* Aˣ`
unramified outside `M * residuePrime 𝔭` such that every arithmetic Frobenius element `σ` at
`Q ∣ (ℓ)` satisfies `(π σ)^2 - ι(q_m a_ℓ)(π σ) + ι(q_m d_ℓ) = 0`. -/
@[expose]
def HasModPowQuadraticRealization {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) (M : ℕ) : Prop :=
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  let 𝒪_𝔭 := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)
  let 𝔪 := IsLocalRing.maximalIdeal 𝒪_𝔭
  ∀ m : ℕ, 1 ≤ m →
    ∃ (A : Type) (_ : Ring A) (_ : Finite A)
      (ι : (𝒪_𝔭 ⧸ 𝔪 ^ m) →+* A)
      (π : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Aˣ),
      Function.Injective ι ∧
      (∀ (r : 𝒪_𝔭 ⧸ 𝔪 ^ m) (a : A), ι r * a = a * ι r) ∧
      IsOpen (π.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ¬ ℓ ∣ M * residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ π.ker ∧
          ∀ (hℓN : ¬ ℓ ∣ N) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
            IsArithFrobAt ℤ σ Q →
              (π σ : A) ^ 2 -
                ι (Ideal.Quotient.mk (𝔪 ^ m)
                  (algebraMap (𝓞 (TauCeti.CoefficientField f)) 𝒪_𝔭
                    (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ))) * (π σ : A) +
                ι (Ideal.Quotient.mk (𝔪 ^ m)
                  (algebraMap (𝓞 (TauCeti.CoefficientField f)) 𝒪_𝔭
                    (Matrix.GeneralLinearGroup.newformCharInt f
                      (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) *
                      (ℓ : 𝓞 (TauCeti.CoefficientField f)) ^ (k - 1)))) = 0

private theorem mem_ideal_smul_top_iff {R : Type*} [CommRing R] (J : Ideal R) (x : R) :
    x ∈ (J • ⊤ : Submodule R R) ↔ x ∈ J := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · exact (Submodule.smul_le.mpr fun r hr y _ ↦ J.mul_mem_right y hr) hx
  · rw [← mul_one x, ← smul_eq_mul]
    exact Submodule.smul_mem_smul hx Submodule.mem_top

private theorem eq_of_forall_pos_quotient_mk_eq {R : Type*} [CommRing R] (I : Ideal R)
    [IsHausdorff I R] {x y : R}
    (hxy : ∀ (m : ℕ), 1 ≤ m → Ideal.Quotient.mk (I ^ m) x = Ideal.Quotient.mk (I ^ m) y) :
    x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) (M := R) inferInstance (x - y) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [SModEq.zero, mem_ideal_smul_top_iff, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · rw [SModEq.zero, mem_ideal_smul_top_iff, ← Ideal.Quotient.eq, hxy n hn_pos]

private theorem exists_limit_of_compatible_quotients {α R : Type*} [CommRing R]
    (I : Ideal R) [IsAdicComplete I R]
    (q : ∀ m : ℕ, 1 ≤ m → α → R ⧸ I ^ m)
    (hcompat : ∀ {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (x : α),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (q n (hm.trans hmn) x) = q m hm x) :
    ∃ L : α → R, ∀ (m : ℕ) (hm : 1 ≤ m) (x : α), Ideal.Quotient.mk (I ^ m) (L x) = q m hm x := by
  let q₀ : ∀ n : ℕ, α → R ⧸ I ^ n := fun n x ↦ if hn : 1 ≤ n then q n hn x else 0
  let seq : α → ℕ → R := fun x n ↦ (Ideal.Quotient.mk_surjective (q₀ n x)).choose
  have hseq_mk : ∀ (x : α) (n : ℕ), Ideal.Quotient.mk (I ^ n) (seq x n) = q₀ n x :=
    fun x n ↦ (Ideal.Quotient.mk_surjective (q₀ n x)).choose_spec
  have hcauchy : ∀ (x : α) {m n : ℕ}, m ≤ n →
      seq x m ≡ seq x n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro x m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [SModEq.sub_mem, mem_ideal_smul_top_iff, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · have hm1 : 1 ≤ m := hm_pos
      have hn1 : 1 ≤ n := hm1.trans hmn
      have hq₀m : q₀ m x = q m hm1 x := by simp [q₀, hm1]
      have hq₀n : q₀ n x = q n hn1 x := by simp [q₀, hn1]
      rw [SModEq.sub_mem, mem_ideal_smul_top_iff, ← Ideal.Quotient.eq, hseq_mk x m, hq₀m]
      have hfac : Ideal.Quotient.mk (I ^ m) (seq x n) =
          Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
            (Ideal.Quotient.mk (I ^ n) (seq x n)) := rfl
      rw [hfac, hseq_mk x n, hq₀n, hcompat hm1 hmn x]
  let L : α → R := fun x ↦ (IsPrecomplete.prec (I := I) (M := R) inferInstance
    (f := seq x) (fun hmn ↦ hcauchy x hmn)).choose
  have hL_spec : ∀ (x : α) (n : ℕ), seq x n ≡ L x [SMOD (I ^ n • ⊤ : Submodule R R)] :=
    fun x ↦ (IsPrecomplete.prec (I := I) (M := R) inferInstance
      (f := seq x) (fun hmn ↦ hcauchy x hmn)).choose_spec
  refine ⟨L, fun m hm x ↦ ?_⟩
  have hmem : seq x m - L x ∈ I ^ m :=
    (mem_ideal_smul_top_iff (I ^ m) _).mp (SModEq.sub_mem.mp (hL_spec x m))
  have heq : Ideal.Quotient.mk (I ^ m) (seq x m) = Ideal.Quotient.mk (I ^ m) (L x) :=
    Ideal.Quotient.eq.mpr hmem
  exact heq.symm.trans ((hseq_mk x m).trans (by simp [q₀, hm]))

private theorem exists_glued_pseudorep_abstract {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {M' : ℕ} [NeZero M']
    (η : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (𝔭.adicCompletionIntegers K)ˣ)
    (hcont_η : Continuous (fun g ↦ (η g : 𝔭.adicCompletionIntegers K)))
    (a_seq : ℕ → 𝓞 K)
    (hinert_η : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M' →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        ∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), η τ = 1)
    (hmod : ∀ (m : ℕ), 1 ≤ m →
      ∃ (A : Type) (_ : Ring A)
        (ι : (𝔭.adicCompletionIntegers K ⧸
          IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) ^ m) →+* A)
        (π : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Aˣ),
        Function.Injective ι ∧
        (∀ r a, ι r * a = a * ι r) ∧
        IsOpen (π.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
        ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M' →
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
            [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
            Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ π.ker ∧
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
              (π σ : A) ^ 2 -
                ι (Ideal.Quotient.mk
                  (IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) ^ m)
                  (algebraMap (𝓞 K) (𝔭.adicCompletionIntegers K) (a_seq ℓ))) * (π σ : A) +
                ι (Ideal.Quotient.mk
                  (IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) ^ m)
                  (η σ : 𝔭.adicCompletionIntegers K)) = 0) :
    ∃ P : GaloisDeformation.Pseudorep
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝔭.adicCompletion K),
      Continuous P.trace ∧
      (∀ g, P.det g = ((η g : 𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K)) ∧
      ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M' →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
            ∀ g, P.trace (τ * g) = P.trace g) ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            P.trace σ = algebraMap K (𝔭.adicCompletion K) (a_seq ℓ : K) := by
  let G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
  let F := 𝔭.adicCompletion K
  let R := 𝔭.adicCompletionIntegers K
  let 𝔪 := IsLocalRing.maximalIdeal R
  let D_int : G →* R := (Units.coeHom R).comp η
  have hlayer : ∀ (m : ℕ), 1 ≤ m →
      ∃ (T_m : G → R ⧸ 𝔪 ^ m) (U_m : Subgroup G),
        IsOpen (U_m : Set G) ∧
        (∀ g g' : G, g⁻¹ * g' ∈ U_m → T_m g' = T_m g) ∧
        T_m 1 = 2 ∧
        (∀ g h, T_m (g * h) = T_m (h * g)) ∧
        (∀ g, T_m g ^ 2 - T_m (g ^ 2) = 2 * Ideal.Quotient.mk (𝔪 ^ m) (D_int g)) ∧
        (∀ g h l, T_m (g * h * l) + T_m (g * l * h) =
          T_m g * T_m (h * l) + T_m h * T_m (g * l) + T_m l * T_m (g * h) -
            T_m g * T_m h * T_m l) ∧
        ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M' →
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
            [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
            (∀ τ ∈ Q.inertia G, ∀ g, T_m (τ * g) = T_m g) ∧
            ∀ σ : G, IsArithFrobAt ℤ σ Q →
              T_m σ = Ideal.Quotient.mk (𝔪 ^ m) (algebraMap (𝓞 K) R (a_seq ℓ)) := by
    intro m hm
    obtain ⟨A, _, ι, π, hinj, hcomm, hπ_open, hfrob_m⟩ := hmod m hm
    let d_m : G →* (R ⧸ 𝔪 ^ m) := (Ideal.Quotient.mk (𝔪 ^ m)).toMonoidHom.comp D_int
    let U_m : Subgroup G := π.ker ⊓ d_m.ker
    have hdm_open : IsOpen (d_m.ker : Set G) := by
      have hker_eq : (d_m.ker : Set G) =
          (fun g : G ↦ (η g : R) - 1) ⁻¹' ((𝔪 ^ m : Ideal R) : Set R) := by
        ext g
        change Ideal.Quotient.mk (𝔪 ^ m) (η g : R) = Ideal.Quotient.mk (𝔪 ^ m) 1 ↔ _
        exact Ideal.Quotient.eq
      rw [hker_eq]
      exact (𝔭.isOpen_maximalIdeal_pow_adicCompletionIntegers m).preimage
        (hcont_η.sub continuous_const)
    have hUm_open : IsOpen (U_m : Set G) := hπ_open.inter hdm_open
    have hUm_eq : ∀ {g g' : G}, g⁻¹ * g' ∈ U_m → π g' = π g ∧ d_m g' = d_m g := by
      intro g g' hmem
      have hπ_eq : π g' = π g := by
        have h1 : π (g⁻¹ * g') = 1 := MonoidHom.mem_ker.mp hmem.1
        rw [map_mul, map_inv] at h1
        exact (inv_mul_eq_one.mp h1).symm
      have hd_eq : d_m g' = d_m g := by
        have h1 : d_m (g⁻¹ * g') = 1 := MonoidHom.mem_ker.mp hmem.2
        calc
          d_m g' = d_m (g * (g⁻¹ * g')) := by rw [mul_inv_cancel_left]
          _ = d_m g * d_m (g⁻¹ * g') := map_mul d_m g (g⁻¹ * g')
          _ = d_m g := by rw [h1, mul_one]
      exact ⟨hπ_eq, hd_eq⟩
    have hex_t : ∀ g : G, ∃ t : R ⧸ 𝔪 ^ m,
        (π g : A) ^ 2 - ι t * (π g : A) + ι (d_m g) = 0 := by
      intro g
      let W : Set G := (fun x : G ↦ g⁻¹ * x) ⁻¹' (U_m : Set G)
      have hW_open : IsOpen W := hUm_open.preimage (continuous_const.mul continuous_id)
      have hW_ne : W.Nonempty := ⟨g, by
        change g⁻¹ * g ∈ U_m; rw [inv_mul_cancel]; exact U_m.one_mem⟩
      obtain ⟨σ, hσW, ⟨ℓ, hℓ, hℓMp, Q, _, _, hσ⟩⟩ :=
        (ChebotarevFrobeniusRigidity.dense_goodArithFrobSet M').inter_open_nonempty W hW_open hW_ne
      obtain ⟨hπ_σ, hd_σ⟩ := hUm_eq hσW
      refine ⟨Ideal.Quotient.mk (𝔪 ^ m) (algebraMap (𝓞 K) R (a_seq ℓ)), ?_⟩
      rw [← hπ_σ, ← hd_σ]
      exact (hfrob_m ℓ hℓ hℓMp Q).2 σ hσ
    let T_m : G → R ⧸ 𝔪 ^ m := fun g ↦ (hex_t g).choose
    have hTm_quad : ∀ g : G, (π g : A) ^ 2 - ι (T_m g) * (π g : A) + ι (d_m g) = 0 :=
      fun g ↦ (hex_t g).choose_spec
    have hTm_loc : ∀ g g' : G, g⁻¹ * g' ∈ U_m → T_m g' = T_m g := by
      intro g g' hmem
      obtain ⟨hπ_eq, hd_eq⟩ := hUm_eq hmem
      have hq' : (π g' : A) ^ 2 - ι (T_m g) * (π g') + ι (d_m g') = 0 := by
        rw [hπ_eq, hd_eq]; exact hTm_quad g
      exact quadraticUnit_trace_eq_of_quad hinj (π g') (hTm_quad g') hq'
    refine ⟨T_m, U_m, hUm_open, hTm_loc,
      quadraticUnit_trace_one hinj hTm_quad,
      quadraticUnit_trace_mul_comm hinj hcomm hTm_quad,
      quadraticUnit_trace_sq_sub_trace_sq hinj hcomm hTm_quad,
      quadraticUnit_trace_trilinear hinj hcomm hTm_quad,
      fun ℓ hℓ hℓMp Q _ _ ↦ ⟨?_, ?_⟩⟩
    · intro τ hτ g
      have hτ_π : π τ = 1 := MonoidHom.mem_ker.mp ((hfrob_m ℓ hℓ hℓMp Q).1 hτ)
      have hτ_d : d_m τ = 1 := by
        change Ideal.Quotient.mk (𝔪 ^ m) (η τ : R) = 1
        rw [hinert_η ℓ hℓ hℓMp Q τ hτ, Units.val_one, map_one]
      have hq_τg : (π (τ * g) : A) ^ 2 - ι (T_m g) * (π (τ * g) : A) + ι (d_m (τ * g)) = 0 := by
        rw [map_mul π, hτ_π, one_mul, map_mul d_m, hτ_d, one_mul]
        exact hTm_quad g
      exact quadraticUnit_trace_eq_of_quad hinj (π (τ * g)) (hTm_quad (τ * g)) hq_τg
    · intro σ hσ
      exact quadraticUnit_trace_eq_of_quad hinj (π σ) (hTm_quad σ) ((hfrob_m ℓ hℓ hℓMp Q).2 σ hσ)
  let T_mod : ∀ m : ℕ, 1 ≤ m → G → R ⧸ 𝔪 ^ m := fun m hm ↦ (hlayer m hm).choose
  let U_mod : ∀ m : ℕ, 1 ≤ m → Subgroup G := fun m hm ↦ (hlayer m hm).choose_spec.choose
  have hspec := fun (m : ℕ) (hm : 1 ≤ m) ↦ (hlayer m hm).choose_spec.choose_spec
  have hcompat : ∀ {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (g : G),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (T_mod n (hm.trans hmn) g) =
        T_mod m hm g := by
    intro m n hm hmn g
    let hn := hm.trans hmn
    let W : Set G := (fun x : G ↦ g⁻¹ * x) ⁻¹' ((U_mod m hm ⊓ U_mod n hn : Subgroup G) : Set G)
    have hW_open : IsOpen W :=
      ((hspec m hm).1.inter (hspec n hn).1).preimage (continuous_const.mul continuous_id)
    have hW_ne : W.Nonempty := ⟨g, by
      change g⁻¹ * g ∈ U_mod m hm ⊓ U_mod n hn
      rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩
    obtain ⟨σ, ⟨hσm, hσn⟩, ⟨ℓ, hℓ, hℓMp, Q, _, _, hσ⟩⟩ :=
      (ChebotarevFrobeniusRigidity.dense_goodArithFrobSet M').inter_open_nonempty W hW_open hW_ne
    have hTm_g : T_mod m hm g = Ideal.Quotient.mk (𝔪 ^ m) (algebraMap (𝓞 K) R (a_seq ℓ)) :=
      ((hspec m hm).2.1 g σ hσm).symm.trans (((hspec m hm).2.2.2.2.2.2 ℓ hℓ hℓMp Q).2 σ hσ)
    have hTn_g : T_mod n hn g = Ideal.Quotient.mk (𝔪 ^ n) (algebraMap (𝓞 K) R (a_seq ℓ)) :=
      ((hspec n hn).2.1 g σ hσn).symm.trans (((hspec n hn).2.2.2.2.2.2 ℓ hℓ hℓMp Q).2 σ hσ)
    rw [hTn_g, hTm_g]
    rfl
  obtain ⟨L, hL_mk⟩ := exists_limit_of_compatible_quotients 𝔪 T_mod hcompat
  have hL_one : L 1 = 2 :=
    eq_of_forall_pos_quotient_mk_eq 𝔪 fun m hm ↦
      (hL_mk m hm 1).trans ((hspec m hm).2.2.1.trans (map_ofNat _ 2).symm)
  have hL_comm : ∀ g h : G, L (g * h) = L (h * g) := fun g h ↦
    eq_of_forall_pos_quotient_mk_eq 𝔪 fun m hm ↦
      (hL_mk m hm (g * h)).trans (((hspec m hm).2.2.2.1 g h).trans (hL_mk m hm (h * g)).symm)
  have hL_sq : ∀ g : G, L g ^ 2 - L (g ^ 2) = 2 * D_int g := fun g ↦
    eq_of_forall_pos_quotient_mk_eq 𝔪 fun m hm ↦ by
      simp only [map_sub, map_pow, map_mul, map_ofNat, hL_mk m hm]
      exact (hspec m hm).2.2.2.2.1 g
  have hL_tri : ∀ g h l : G,
      L (g * h * l) + L (g * l * h) =
        L g * L (h * l) + L h * L (g * l) + L l * L (g * h) - L g * L h * L l :=
    fun g h l ↦ eq_of_forall_pos_quotient_mk_eq 𝔪 fun m hm ↦ by
      simp only [map_add, map_sub, map_mul, hL_mk m hm]
      exact (hspec m hm).2.2.2.2.2.1 g h l
  have h2_inj : ∀ x y : R, 2 * x = 2 * y → x = y := by
    intro x y hxy
    apply Subtype.ext
    have hF : R.toSubring.subtype (2 * x) = R.toSubring.subtype (2 * y) :=
      congrArg R.toSubring.subtype hxy
    simp only [map_mul, map_ofNat] at hF
    exact mul_left_cancel₀ (two_ne_zero (α := F)) hF
  let P_int : GaloisDeformation.Pseudorep G R :=
    { trace := L
      det := D_int
      trace_one := hL_one
      trace_mul_comm := hL_comm
      cayley_hamilton_trace :=
        cayley_hamilton_trace_of_trilinear_of_two_mul_injective h2_inj hL_comm hL_sq hL_tri
      trace_trilinear := hL_tri }
  let P_M : GaloisDeformation.Pseudorep G F := P_int.map R.toSubring.subtype
  have hcont_L : Continuous L := by
    rw [continuous_def]
    intro s hs
    rw [isOpen_iff_mem_nhds]
    intro g₀ hg₀
    have hnhds0 : (fun z : R ↦ z + L g₀) ⁻¹' s ∈ 𝓝 (0 : R) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using hs.mem_nhds hg₀)
    obtain ⟨n, hn⟩ := 𝔭.exists_maximalIdeal_pow_subset_of_mem_nhds hnhds0
    let m : ℕ := max n 1
    have hm1 : 1 ≤ m := le_max_right n 1
    have hnm : n ≤ m := le_max_left n 1
    let V : Set G := (fun g' : G ↦ g₀⁻¹ * g') ⁻¹' (U_mod m hm1 : Set G)
    have hV_nhds : V ∈ 𝓝 g₀ :=
      ((hspec m hm1).1.preimage (continuous_const.mul continuous_id)).mem_nhds
        (by change g₀⁻¹ * g₀ ∈ U_mod m hm1; rw [inv_mul_cancel]; exact Subgroup.one_mem _)
    refine Filter.mem_of_superset hV_nhds fun g' hg' ↦ ?_
    have hmk_eq : Ideal.Quotient.mk (𝔪 ^ m) (L g') = Ideal.Quotient.mk (𝔪 ^ m) (L g₀) := by
      rw [hL_mk m hm1 g', hL_mk m hm1 g₀]
      exact (hspec m hm1).2.1 g₀ g' hg'
    have hmem_n : L g' - L g₀ ∈ 𝔪 ^ n :=
      Ideal.pow_le_pow_right hnm (Ideal.Quotient.eq.mp hmk_eq)
    simpa [Set.mem_preimage, sub_add_cancel] using hn hmem_n
  refine ⟨P_M, continuous_subtype_val.comp hcont_L, fun _ ↦ rfl, fun ℓ hℓ hℓMp Q _ _ ↦ ⟨?_, ?_⟩⟩
  · intro τ hτ g
    change (L (τ * g) : F) = (L g : F)
    exact congrArg Subtype.val (eq_of_forall_pos_quotient_mk_eq 𝔪 fun m hm ↦ by
      rw [hL_mk m hm (τ * g), hL_mk m hm g]
      exact ((hspec m hm).2.2.2.2.2.2 ℓ hℓ hℓMp Q).1 τ hτ g)
  · intro σ hσ
    have hL_σ : L σ = algebraMap (𝓞 K) R (a_seq ℓ) :=
      eq_of_forall_pos_quotient_mk_eq 𝔪 fun m hm ↦
        (hL_mk m hm σ).trans (((hspec m hm).2.2.2.2.2.2 ℓ hℓ hℓMp Q).2 σ hσ)
    change (L σ : F) = _
    rw [hL_σ, coe_algebraMap_adicCompletionIntegers 𝔭]

/-- **Mod-`𝔪^m` Chebotarev–Cauchy Pseudorepresentation Gluing**: given `N ∣ M` (`[NeZero M]`) and
`HasModPowQuadraticRealization f hk 𝔭 M`, there exists a unique Krull-continuous two-dimensional
pseudorepresentation `P_M` of `Gal(ℚ̄/ℚ)` over `𝔭.adicCompletion K_f` whose global determinant is
`newformDetChar f hk 𝔭` and whose trace is inertia-invariant and equals `a_ℓ(f)` on arithmetic
Frobenius elements at all primes `ℓ ∤ M * residuePrime 𝔭`. -/
theorem existsUnique_pseudorep_of_hasModPowQuadraticRealization {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {M : ℕ} [NeZero M] (hNM : N ∣ M)
    (hM : HasModPowQuadraticRealization f hk 𝔭 M) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
    ∃! P : GaloisDeformation.Pseudorep
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
        (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous P.trace ∧
      (∀ g, P.det g =
        (newformDetChar f hk 𝔭 g : 𝔭.adicCompletion (TauCeti.CoefficientField f))) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M * residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
            ∀ g, P.trace (τ * g) = P.trace g) ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            P.trace σ = algebraMap (TauCeti.CoefficientField f)
              (𝔭.adicCompletion (TauCeti.CoefficientField f))
              (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  let F := 𝔭.adicCompletion (TauCeti.CoefficientField f)
  let _ : NeZero (M * residuePrime 𝔭) :=
    ⟨mul_ne_zero (NeZero.ne M) (prime_residuePrime 𝔭).ne_zero⟩
  obtain ⟨P_M, hcont_PM, hdet_PM, hfrob_PM⟩ := exists_glued_pseudorep_abstract 𝔭
    (M' := M * residuePrime 𝔭) (newformDetCharInt f hk 𝔭) (continuous_newformDetCharInt f hk 𝔭)
    (Matrix.GeneralLinearGroup.newformCoeffInt f hk)
    (fun ℓ hℓ hℓMp Q _ _ τ hτ ↦
      newformDetCharInt_inertia_eq_one f hk 𝔭 hℓ
        (fun hd ↦ hℓMp (dvd_mul_of_dvd_left (dvd_trans hd hNM) _))
        (fun heq ↦ hℓMp (heq ▸ dvd_mul_left _ M)) Q hτ)
    (fun m hm ↦ by
      obtain ⟨A, hRA, _, ι, π, hinj, hcomm, hopen, hfrob_m⟩ := hM m hm
      refine ⟨A, hRA, ι, π, hinj, hcomm, hopen, fun ℓ hℓ hℓMp Q _ _ ↦ ⟨(hfrob_m ℓ hℓ hℓMp Q).1,
        fun σ hσ ↦ ?_⟩⟩
      have hℓN : ¬ ℓ ∣ N := fun hd ↦ hℓMp (dvd_mul_of_dvd_left (dvd_trans hd hNM) _)
      have hℓp : ℓ ≠ residuePrime 𝔭 := fun heq ↦ hℓMp (heq ▸ dvd_mul_left _ M)
      rw [newformDetCharInt_isArithFrobAt f hk 𝔭 hℓ hℓN hℓp Q hσ]
      exact (hfrob_m ℓ hℓ hℓMp Q).2 hℓN σ hσ)
  have hPM_all :
      Continuous P_M.trace ∧ (∀ g, P_M.det g = (newformDetChar f hk 𝔭 g : F)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M * residuePrime 𝔭 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
            ∀ g, P_M.trace (τ * g) = P_M.trace g) ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            P_M.trace σ = algebraMap (TauCeti.CoefficientField f) F
              (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) :=
    ⟨hcont_PM, fun g ↦ (hdet_PM g).trans (coe_newformDetCharInt_apply f hk 𝔭 g), hfrob_PM⟩
  refine ⟨P_M, hPM_all, fun P' ⟨hcont', _, hfrob'⟩ ↦ ?_⟩
  refine GaloisDeformation.Pseudorep.ext_of_two_mul_injective
    (fun x y hxy ↦ mul_left_cancel₀ (two_ne_zero (α := F)) hxy) ?_
  refine Continuous.ext_on
    (ChebotarevFrobeniusRigidity.dense_goodArithFrobSet (M * residuePrime 𝔭))
    hcont' hcont_PM fun σ ⟨ℓ, hℓ, hℓMp, Q, _, _, hσ⟩ ↦ ?_
  exact ((hfrob' ℓ hℓ hℓMp Q).2 σ hσ).trans ((hfrob_PM ℓ hℓ hℓMp Q).2 σ hσ).symm

end ModPowCauchyGluing

/-! ### 3. Auxiliary-Prime Level Lowering, Wiles Hyperbolic `GL₂` Reconstruction, and Assembly -/

section LevelLoweringAndWilesReconstruction

/-- For every nonzero modulus `M`, there exist two distinct rational primes `q₁ ≠ q₂` with
`5 ≤ q₁`, `5 ≤ q₂`, `¬ q₁ ∣ M`, and `¬ q₂ ∣ M`. -/
theorem exists_two_primes_ge_five_not_dvd (M : ℕ) [NeZero M] :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ 5 ≤ q₁ ∧ 5 ≤ q₂ ∧ ¬ q₁ ∣ M ∧ ¬ q₂ ∣ M := by
  obtain ⟨q₁, hq₁_ge, hq₁⟩ := Nat.exists_infinite_primes (max 5 (M + 1))
  obtain ⟨q₂, hq₂_ge, hq₂⟩ := Nat.exists_infinite_primes (q₁ + 1)
  have hq₁_gt : M < q₁ := lt_of_lt_of_le (Nat.lt_succ_self M) ((le_max_right 5 _).trans hq₁_ge)
  have hq₂_gt : M < q₂ := lt_trans hq₁_gt ((Nat.lt_succ_self q₁).trans_le hq₂_ge)
  refine ⟨q₁, q₂, hq₁, hq₂, by omega, (le_max_left 5 _).trans hq₁_ge, by omega, ?_, ?_⟩
  · exact fun hdvd ↦ not_le_of_gt hq₁_gt (Nat.le_of_dvd (NeZero.pos M) hdvd)
  · exact fun hdvd ↦ not_le_of_gt hq₂_gt (Nat.le_of_dvd (NeZero.pos M) hdvd)

/-- Every archimedean complex conjugation `c` in `Gal(ℚ̄/ℚ)` is an odd involution (`c^2 = 1`,
`P.trace c = 0`, `P.det c = -1`) for any pseudorepresentation `P` over `𝔭.adicCompletion K_f`
with determinant `newformDetChar f hk 𝔭`. -/
theorem isOddInvolution_of_isArchimedeanConj {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {P : GaloisDeformation.Pseudorep
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (𝔭.adicCompletion (TauCeti.CoefficientField f))}
    (hdet : ∀ g, P.det g =
      (newformDetChar f hk 𝔭 g : 𝔭.adicCompletion (TauCeti.CoefficientField f)))
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc : AlgebraicClosure.IsArchimedeanConj c) :
    P.IsOddInvolution c := by
  have hdet_c : P.det c = -1 :=
    (hdet c).trans (NewformGaloisAssembly.newformDetChar_archimedeanConj f hk 𝔭 c hc)
  have hsq : c ^ 2 = 1 := hc.sq_eq_one
  have htr_sq : P.trace c ^ 2 = 0 := by
    have h2det := P.two_mul_det c
    rw [hdet_c, hsq, P.trace_one] at h2det
    linear_combination -h2det
  exact GaloisDeformation.Pseudorep.isOddInvolution_iff.mpr ⟨hsq, sq_eq_zero_iff.mp htr_sq, hdet_c⟩

private theorem trace_mul_inertia_mid {G R : Type*} [Group G] [CommRing R]
    (P : GaloisDeformation.Pseudorep G R) {τ : G}
    (hτ : ∀ g : G, P.trace (τ * g) = P.trace g) (x y : G) :
    P.trace (x * τ * y) = P.trace (x * y) := by
  rw [mul_assoc x τ y, P.trace_mul_comm x (τ * y), mul_assoc τ y x,
    hτ (y * x), P.trace_mul_comm y x]

private theorem wilesDiag_inertia_eq_one {G R : Type*} [Group G] [CommRing R]
    {P : GaloisDeformation.Pseudorep G R} {u2 : Rˣ} (hu2 : (u2 : R) = 2)
    {s : G} (hs : P.IsOddInvolution s) {τ : G}
    (hτ : ∀ g : G, P.trace (τ * g) = P.trace g) :
    GaloisDeformation.wilesDiagLeft P u2 s τ = 1 ∧
      GaloisDeformation.wilesDiagRight P u2 s τ = 1 := by
  have hτ1 : P.trace τ = 2 := by
    have h := hτ 1
    rw [mul_one, P.trace_one] at h
    exact h
  have hτs : P.trace (s * τ) = 0 := by
    rw [P.trace_mul_comm s τ, hτ s, hs.trace_eq_zero]
  refine ⟨?_, ?_⟩
  · rw [GaloisDeformation.wilesDiagLeft_eq hu2 hs τ, hτ1, hτs, add_zero, ← hu2, Units.inv_mul]
  · rw [GaloisDeformation.wilesDiagRight_eq hu2 hs τ, hτ1, hτs, sub_zero, ← hu2, Units.inv_mul]

/-- **Ribet Hyperbolic Non-Vanishing**: for any continuous pseudorepresentation `P` of `Gal(ℚ̄/ℚ)`
over `𝔭.adicCompletion K_f` matching `newformDetChar f hk 𝔭` and `a_ℓ(f)` (with inertia-invariant
trace outside `N * residuePrime 𝔭`), and any odd involution `c` of `P`, Wiles's off-diagonal
pairing `wilesPairing P u2 c` does not vanish identically. -/
theorem exists_wilesPairing_ne_zero_of_matching_newform {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {P : GaloisDeformation.Pseudorep
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (𝔭.adicCompletion (TauCeti.CoefficientField f))}
    (hcont : Continuous P.trace)
    (hdet : ∀ g, P.det g =
      (newformDetChar f hk 𝔭 g : 𝔭.adicCompletion (TauCeti.CoefficientField f)))
    (hfrob : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N * residuePrime 𝔭 →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
          ∀ g, P.trace (τ * g) = P.trace g) ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          P.trace σ = algebraMap (TauCeti.CoefficientField f)
            (𝔭.adicCompletion (TauCeti.CoefficientField f))
            (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f))
    {u2 : (𝔭.adicCompletion (TauCeti.CoefficientField f))ˣ}
    (hu2 : (u2 : 𝔭.adicCompletion (TauCeti.CoefficientField f)) = 2)
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hs : P.IsOddInvolution c) :
    ∃ g₀ h₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      GaloisDeformation.wilesPairing P u2 c g₀ h₀ ≠ 0 := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  let G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
  let F := 𝔭.adicCompletion (TauCeti.CoefficientField f)
  by_contra hzero_ex
  push Not at hzero_ex
  let a_hom : G →* F :=
    { toFun := GaloisDeformation.wilesDiagLeft P u2 c
      map_one' := (wilesDiag_inertia_eq_one hu2 hs fun g ↦ by rw [one_mul]).1
      map_mul' := fun g h ↦ by
        have hp := GaloisDeformation.wilesPairing_eq hu2 hs g h
        rw [hzero_ex g h] at hp
        linear_combination -hp }
  let d_hom : G →* F :=
    { toFun := GaloisDeformation.wilesDiagRight P u2 c
      map_one' := (wilesDiag_inertia_eq_one hu2 hs fun g ↦ by rw [one_mul]).2
      map_mul' := fun g h ↦ by
        have hmul := GaloisDeformation.cornerDiagRight_mul
          P.isCayleyHamiltonTraceForm_traceLinearMap
          (GaloisDeformation.isIdempotentElem_wilesIdempotent hu2 hs)
          (GaloisDeformation.traceLinearMap_wilesIdempotent hu2 hs)
          (MonoidAlgebra.of F G g) (MonoidAlgebra.of F G h)
        rw [← map_mul, ← GaloisDeformation.wilesDiagRight_def,
          ← GaloisDeformation.wilesDiagRight_def, ← GaloisDeformation.wilesDiagRight_def,
          ← GaloisDeformation.wilesPairing_def, hzero_ex h g, add_zero] at hmul
        exact hmul }
  let ψ₁ : G →* Fˣ := a_hom.toHomUnits
  let ψ₂ : G →* Fˣ := d_hom.toHomUnits
  have hcont₁ : Continuous (fun σ : G ↦ (ψ₁ σ : F)) := by
    have hfn : (fun σ : G ↦ (ψ₁ σ : F)) =
        fun σ : G ↦ (↑u2⁻¹ : F) * (P.trace σ + P.trace (c * σ)) :=
      funext (GaloisDeformation.wilesDiagLeft_eq hu2 hs)
    rw [hfn]
    exact continuous_const.mul (hcont.add (hcont.comp (continuous_const.mul continuous_id)))
  have hcont₂ : Continuous (fun σ : G ↦ (ψ₂ σ : F)) := by
    have hfn : (fun σ : G ↦ (ψ₂ σ : F)) =
        fun σ : G ↦ (↑u2⁻¹ : F) * (P.trace σ - P.trace (c * σ)) :=
      funext (GaloisDeformation.wilesDiagRight_eq hu2 hs)
    rw [hfn]
    exact continuous_const.mul (hcont.sub (hcont.comp (continuous_const.mul continuous_id)))
  obtain ⟨_, _, hcyc_frob⟩ := AdicCyclotomicParity.adicCyclotomicChar_continuous_odd_frobenius 𝔭
  obtain ⟨_, _, hneb_frob⟩ := NebentypusGaloisLift.galoisNebentypusChar_openKer_parity_frobenius f
  refine RibetNonSplitting.not_exists_continuous_characters_matching_newform
    f hk 𝔭 F ψ₁ ψ₂ hcont₁ hcont₂ fun ℓ hℓ hℓN hℓp Q _ _ ↦ ?_
  have hℓNp : ¬ ℓ ∣ N * residuePrime 𝔭 := fun hd ↦ by
    rcases hℓ.dvd_mul.mp hd with hdN | hdp
    · exact hℓN hdN
    · exact hℓp (((Nat.dvd_prime (prime_residuePrime 𝔭)).mp hdp).resolve_left hℓ.ne_one)
  obtain ⟨hinert, htr_frob⟩ := hfrob ℓ hℓ hℓNp Q
  refine ⟨fun τ hτ ↦ MonoidHom.mem_ker.mpr (Units.ext (wilesDiag_inertia_eq_one hu2 hs
      (hinert τ hτ)).1),
    fun τ hτ ↦ MonoidHom.mem_ker.mpr (Units.ext (wilesDiag_inertia_eq_one hu2 hs
      (hinert τ hτ)).2),
    fun σ hσ ↦ ⟨?_, ?_⟩⟩
  · have hsum := GaloisDeformation.cornerDiagLeft_add_cornerDiagRight
      P.isCayleyHamiltonTraceForm_traceLinearMap
      (GaloisDeformation.isIdempotentElem_wilesIdempotent hu2 hs) (MonoidAlgebra.of F G σ)
    rw [← GaloisDeformation.wilesDiagLeft_def, ← GaloisDeformation.wilesDiagRight_def,
      P.traceLinearMap_of] at hsum
    exact hsum.trans (htr_frob σ hσ)
  · have hprod := GaloisDeformation.wilesDiagLeft_mul_wilesDiagRight_sub_wilesPairing hu2 hs σ
    rw [hzero_ex σ σ, sub_zero, hdet σ, coe_newformDetChar_apply] at hprod
    have hℓ𝔭 : (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal :=
      (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mpr hℓp
    rw [(hneb_frob ℓ hℓ hℓN Q).2 σ hσ, (hcyc_frob ℓ hℓ hℓ𝔭 Q).2 σ hσ] at hprod
    exact hprod

/-- **Wiles `GL₂(K_{f, 𝔭})` Reconstruction**: any continuous pseudorepresentation `P` of
`Gal(ℚ̄/ℚ)` over `𝔭.adicCompletion K_f` with global determinant `newformDetChar f hk 𝔭` and
good-prime inertia-invariant trace matching `a_ℓ(f)` comes from an entrywise continuous
representation `ρ : Gal(ℚ̄/ℚ) →* GL (Fin 2) (𝔭.adicCompletion K_f)` unramified outside `N` and `𝔭`
matching `a_ℓ(f)` and `χ_f(ℓ) ℓ^{k - 1}`. -/
theorem exists_gl2Rep_of_continuous_pseudorep_matching_newform {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {P : GaloisDeformation.Pseudorep
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (𝔭.adicCompletion (TauCeti.CoefficientField f))}
    (hcont : Continuous P.trace)
    (hdet : ∀ g, P.det g =
      (newformDetChar f hk 𝔭 g : 𝔭.adicCompletion (TauCeti.CoefficientField f)))
    (hfrob : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N * residuePrime 𝔭 →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
          ∀ g, P.trace (τ * g) = P.trace g) ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          P.trace σ = algebraMap (TauCeti.CoefficientField f)
            (𝔭.adicCompletion (TauCeti.CoefficientField f))
            (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f)) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ :
                  TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  let G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
  let F := 𝔭.adicCompletion (TauCeti.CoefficientField f)
  let u2 : Fˣ := Units.mk0 2 (two_ne_zero (α := F))
  have hu2 : (u2 : F) = 2 := rfl
  obtain ⟨c, hc⟩ := AlgebraicClosure.exists_isArchimedeanConj
  have hs : P.IsOddInvolution c := isOddInvolution_of_isArchimedeanConj f hk 𝔭 hdet hc
  obtain ⟨g₀, h₀, hpair_ne⟩ :=
    exists_wilesPairing_ne_zero_of_matching_newform f hk 𝔭 hcont hdet hfrob hu2 hs
  let u₀ : Fˣ := Units.mk0 (GaloisDeformation.wilesPairing P u2 c g₀ h₀) hpair_ne
  have hu₀ : (u₀ : F) = GaloisDeformation.wilesPairing P u2 c g₀ h₀ := rfl
  let ρ : G →* GL (Fin 2) F := GaloisDeformation.wilesGL2Hom hu2 hs hu₀
  have hcont_a : Continuous (GaloisDeformation.wilesDiagLeft P u2 c) := by
    have hfn : GaloisDeformation.wilesDiagLeft P u2 c =
        fun σ : G ↦ (↑u2⁻¹ : F) * (P.trace σ + P.trace (c * σ)) :=
      funext (GaloisDeformation.wilesDiagLeft_eq hu2 hs)
    rw [hfn]
    exact continuous_const.mul (hcont.add (hcont.comp (continuous_const.mul continuous_id)))
  have hcont_d : Continuous (GaloisDeformation.wilesDiagRight P u2 c) := by
    have hfn : GaloisDeformation.wilesDiagRight P u2 c =
        fun σ : G ↦ (↑u2⁻¹ : F) * (P.trace σ - P.trace (c * σ)) :=
      funext (GaloisDeformation.wilesDiagRight_eq hu2 hs)
    rw [hfn]
    exact continuous_const.mul (hcont.sub (hcont.comp (continuous_const.mul continuous_id)))
  have hcont_ρ : Continuous (fun σ : G ↦ (ρ σ : Matrix (Fin 2) (Fin 2) F)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i
    · fin_cases j
      · simpa [ρ] using hcont_a
      · change Continuous (fun σ : G ↦ (ρ σ : Matrix (Fin 2) (Fin 2) F) 0 1)
        have hfn : (fun σ : G ↦ (ρ σ : Matrix (Fin 2) (Fin 2) F) 0 1) =
            fun σ : G ↦
              (GaloisDeformation.wilesDiagLeft P u2 c (σ * h₀) -
                GaloisDeformation.wilesDiagLeft P u2 c σ *
                  GaloisDeformation.wilesDiagLeft P u2 c h₀) * (↑u₀⁻¹ : F) := by
          funext σ
          simp [ρ, GaloisDeformation.wilesPairing_eq hu2 hs]
        rw [hfn]
        exact ((hcont_a.comp (continuous_id.mul continuous_const)).sub
          (hcont_a.mul continuous_const)).mul continuous_const
    · fin_cases j
      · change Continuous (fun σ : G ↦ (ρ σ : Matrix (Fin 2) (Fin 2) F) 1 0)
        have hfn : (fun σ : G ↦ (ρ σ : Matrix (Fin 2) (Fin 2) F) 1 0) =
            fun σ : G ↦
              GaloisDeformation.wilesDiagLeft P u2 c (g₀ * σ) -
                GaloisDeformation.wilesDiagLeft P u2 c g₀ *
                  GaloisDeformation.wilesDiagLeft P u2 c σ := by
          funext σ
          simp [ρ, GaloisDeformation.wilesPairing_eq hu2 hs]
        rw [hfn]
        exact (hcont_a.comp (continuous_const.mul continuous_id)).sub
          (continuous_const.mul hcont_a)
      · simpa [ρ] using hcont_d
  obtain ⟨_, _, hcyc_frob⟩ := AdicCyclotomicParity.adicCyclotomicChar_continuous_odd_frobenius 𝔭
  obtain ⟨_, _, hneb_frob⟩ := NebentypusGaloisLift.galoisNebentypusChar_openKer_parity_frobenius f
  refine ⟨ρ, hcont_ρ, fun ℓ hℓ hℓN hℓ𝔭 Q _ _ ↦ ?_⟩
  have hℓp : ℓ ≠ residuePrime 𝔭 := (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mp hℓ𝔭
  have hℓNp : ¬ ℓ ∣ N * residuePrime 𝔭 := fun hd ↦ by
    rcases hℓ.dvd_mul.mp hd with hdN | hdp
    · exact hℓN hdN
    · exact hℓp (((Nat.dvd_prime (prime_residuePrime 𝔭)).mp hdp).resolve_left hℓ.ne_one)
  obtain ⟨hinert, htr_frob⟩ := hfrob ℓ hℓ hℓNp Q
  refine ⟨fun τ hτ ↦ ?_, fun σ hσ ↦ ⟨by simpa [ρ] using htr_frob σ hσ, ?_⟩⟩
  · rw [MonoidHom.mem_ker]
    obtain ⟨ha_τ, hd_τ⟩ := wilesDiag_inertia_eq_one hu2 hs (hinert τ hτ)
    have ha_left : GaloisDeformation.wilesDiagLeft P u2 c (τ * h₀) =
        GaloisDeformation.wilesDiagLeft P u2 c h₀ := by
      rw [GaloisDeformation.wilesDiagLeft_eq hu2 hs (τ * h₀),
        GaloisDeformation.wilesDiagLeft_eq hu2 hs h₀, hinert τ hτ h₀,
        ← mul_assoc c τ h₀, trace_mul_inertia_mid P (hinert τ hτ) c h₀]
    have ha_right : GaloisDeformation.wilesDiagLeft P u2 c (g₀ * τ) =
        GaloisDeformation.wilesDiagLeft P u2 c g₀ := by
      rw [GaloisDeformation.wilesDiagLeft_eq hu2 hs (g₀ * τ),
        GaloisDeformation.wilesDiagLeft_eq hu2 hs g₀, P.trace_mul_comm g₀ τ, hinert τ hτ g₀,
        ← mul_assoc c g₀ τ, P.trace_mul_comm (c * g₀) τ, hinert τ hτ (c * g₀)]
    have hp_01 : GaloisDeformation.wilesPairing P u2 c τ h₀ = 0 := by
      rw [GaloisDeformation.wilesPairing_eq hu2 hs τ h₀, ha_left, ha_τ, one_mul, sub_self]
    have hp_10 : GaloisDeformation.wilesPairing P u2 c g₀ τ = 0 := by
      rw [GaloisDeformation.wilesPairing_eq hu2 hs g₀ τ, ha_right, ha_τ, mul_one, sub_self]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ, ha_τ, hd_τ, hp_01, hp_10]
  · have hdet_σ : (ρ σ : Matrix (Fin 2) (Fin 2) F).det = (newformDetChar f hk 𝔭 σ : F) := by
      simpa [ρ] using hdet σ
    rw [hdet_σ, coe_newformDetChar_apply, (hneb_frob ℓ hℓ hℓN Q).2 σ hσ,
      (hcyc_frob ℓ hℓ hℓ𝔭 Q).2 σ hσ]

/-- **Two-Prime Auxiliary Level Lowering and Modular Galois Assembly**: if `f` admits
`HasModPowQuadraticRealization f hk 𝔭 (q * N)` for every prime `q ≥ 5` coprime to
`N * residuePrime 𝔭`, then `f` possesses an entrywise continuous, totally odd, absolutely
irreducible `𝔭`-adic Galois representation `Gal(ℚ̄/ℚ) →* GL₂(K_{f, 𝔭})` unramified outside `N` and
`𝔭` matching `a_ℓ(f)` and `χ_f(ℓ) ℓ^{k - 1}`. -/
theorem exists_galoisRep_adicCompletion_of_auxPrime_realization {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (haux : ∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ N * residuePrime 𝔭 →
      HasModPowQuadraticRealization f hk 𝔭 (q * N)) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  cases Subsingleton.elim ‹NumberField (TauCeti.CoefficientField f)›
    (TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk))
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  let p : ℕ := residuePrime 𝔭
  let _ : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) (prime_residuePrime 𝔭).ne_zero⟩
  obtain ⟨q₁, q₂, hq₁, hq₂, hq_ne, hq₁_5, hq₂_5, hq₁_ndvd, hq₂_ndvd⟩ :=
    exists_two_primes_ge_five_not_dvd (N * p)
  let _ : NeZero (q₁ * N) := ⟨mul_ne_zero hq₁.ne_zero (NeZero.ne N)⟩
  let _ : NeZero (q₂ * N) := ⟨mul_ne_zero hq₂.ne_zero (NeZero.ne N)⟩
  obtain ⟨P₁, ⟨hcont₁, hdet₁, hfrob₁⟩, _⟩ :=
    existsUnique_pseudorep_of_hasModPowQuadraticRealization f hk 𝔭 (dvd_mul_left N q₁)
      (haux q₁ hq₁ hq₁_5 hq₁_ndvd)
  obtain ⟨P₂, ⟨hcont₂, _, hfrob₂⟩, _⟩ :=
    existsUnique_pseudorep_of_hasModPowQuadraticRealization f hk 𝔭 (dvd_mul_left N q₂)
      (haux q₂ hq₂ hq₂_5 hq₂_ndvd)
  let M₁₂ : ℕ := q₁ * q₂ * N * p
  let _ : NeZero M₁₂ :=
    ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hq₁.ne_zero hq₂.ne_zero) (NeZero.ne N))
      (prime_residuePrime 𝔭).ne_zero⟩
  have htr_eq : P₁.trace = P₂.trace := by
    refine Continuous.ext_on (ChebotarevFrobeniusRigidity.dense_goodArithFrobSet M₁₂)
      hcont₁ hcont₂ fun σ ⟨ℓ, hℓ, hℓM₁₂, Q, _, _, hσ⟩ ↦ ?_
    have hℓ1 : ¬ ℓ ∣ (q₁ * N) * p := fun hd ↦ hℓM₁₂ (dvd_trans hd ⟨q₂, by dsimp [M₁₂]; ring⟩)
    have hℓ2 : ¬ ℓ ∣ (q₂ * N) * p := fun hd ↦ hℓM₁₂ (dvd_trans hd ⟨q₁, by dsimp [M₁₂]; ring⟩)
    exact ((hfrob₁ ℓ hℓ hℓ1 Q).2 σ hσ).trans ((hfrob₂ ℓ hℓ hℓ2 Q).2 σ hσ).symm
  have hfrob_all : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N * p →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        (∀ τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
          ∀ g, P₁.trace (τ * g) = P₁.trace g) ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          P₁.trace σ = algebraMap (TauCeti.CoefficientField f)
            (𝔭.adicCompletion (TauCeti.CoefficientField f))
            (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) := by
    intro ℓ hℓ hℓNp Q _ _
    by_cases hℓq₁ : ℓ = q₁
    · have hℓ2 : ¬ ℓ ∣ (q₂ * N) * p := by
        rw [mul_assoc]; intro hd
        rcases hℓ.dvd_mul.mp hd with hdq₂ | hdNp
        · exact hq_ne (hℓq₁.symm.trans ((hq₂.dvd_iff_eq hℓ.ne_one).mp hdq₂).symm)
        · exact hℓNp hdNp
      obtain ⟨hinert₂, hmatch₂⟩ := hfrob₂ ℓ hℓ hℓ2 Q
      exact ⟨fun τ hτ g ↦ by rw [htr_eq]; exact hinert₂ τ hτ g,
        fun σ hσ ↦ by rw [htr_eq]; exact hmatch₂ σ hσ⟩
    · have hℓ1 : ¬ ℓ ∣ (q₁ * N) * p := by
        rw [mul_assoc]; intro hd
        rcases hℓ.dvd_mul.mp hd with hdq₁ | hdNp
        · exact hℓq₁ ((hq₁.dvd_iff_eq hℓ.ne_one).mp hdq₁).symm
        · exact hℓNp hdNp
      exact hfrob₁ ℓ hℓ hℓ1 Q
  exact NewformGaloisAssembly.exists_galoisRep_adicCompletion_of_trace_det f hk 𝔭
    (exists_gl2Rep_of_continuous_pseudorep_matching_newform f hk 𝔭 hcont₁ hdet₁ hfrob_all)

/-- **Full Modular Galois Assembly from Auxiliary-Level Quadratic Realizations**: if `f` admits
`HasModPowQuadraticRealization f hk 𝔭 M` for every auxiliary level `M ≥ 5` divisible by `N`, then
the exact conclusion of `HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion` holds
unconditionally under standard Lean axioms. -/
theorem exists_galoisRep_adicCompletion_of_hasModPowQuadraticRealization
    {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hreal : ∀ (M : ℕ) [NeZero M], 5 ≤ M → N ∣ M → HasModPowQuadraticRealization f hk 𝔭 M) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  refine exists_galoisRep_adicCompletion_of_auxPrime_realization f hk 𝔭 fun q hq hq5 _ ↦ ?_
  let _ : NeZero (q * N) := ⟨mul_ne_zero hq.ne_zero (NeZero.ne N)⟩
  exact hreal (q * N) (le_trans hq5 (Nat.le_mul_of_pos_right q (NeZero.pos N))) (dvd_mul_left N q)

/-- **Prime-to-`p` Level Modular Galois Assembly from Good-Reduction Realizations**: when
`¬ residuePrime 𝔭 ∣ N`, assuming `HasModPowQuadraticRealization f hk 𝔭 M` only for auxiliary
levels `M ≥ 5` with `N ∣ M` and `¬ residuePrime 𝔭 ∣ M` yields the exact conclusion of
`HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion` under standard Lean axioms. -/
theorem exists_galoisRep_adicCompletion_of_goodReduction_realization
    {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hpN : ¬ residuePrime 𝔭 ∣ N)
    (hreal : ∀ (M : ℕ) [NeZero M], 5 ≤ M → N ∣ M → ¬ residuePrime 𝔭 ∣ M →
      HasModPowQuadraticRealization f hk 𝔭 M) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (Int.ofNat_le.mpr hk)
  refine exists_galoisRep_adicCompletion_of_auxPrime_realization f hk 𝔭 fun q hq hq5 hqNp ↦ ?_
  let _ : NeZero (q * N) := ⟨mul_ne_zero hq.ne_zero (NeZero.ne N)⟩
  have hp_qN : ¬ residuePrime 𝔭 ∣ q * N := fun hd ↦ by
    rcases (prime_residuePrime 𝔭).dvd_mul.mp hd with hpq | hpN'
    · exact hqNp (((hq.dvd_iff_eq (prime_residuePrime 𝔭).ne_one).mp hpq) ▸ dvd_mul_left _ N)
    · exact hpN hpN'
  exact hreal (q * N) (le_trans hq5 (Nat.le_mul_of_pos_right q (NeZero.pos N)))
    (dvd_mul_left N q) hp_qN

end LevelLoweringAndWilesReconstruction

end PaperLib.GaloisRepresentation.ModularNewform.PseudorepEigenplaneGluing

end
