module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Tactic

/-!
# Single-Equation Grothendieck–Messing Obstruction for Special Homomorphisms

This module develops Kudla and Rapoport's single-equation Grothendieck–Messing deformation
obstruction for special homomorphisms in unitary Shimura signature `(1, 0)` to `(n + 1, 1)`
over concrete commutative rings, square-zero Artin thickenings, polarized de Rham modules,
matrix bilinear pairings, polynomials, and modular residue rings.

Given a surjective ring homomorphism `π : R' →+* R` whose kernel `I = RingHom.ker π` satisfies
the square-zero condition `I * I = ⊥` (`IsSqZero I`, `IsArtinThickening π`), we model the
conjugate-split Grothendieck–Messing crystal of signature `(1, 0)` (`Fil¹ H₀⁺ = R'` and
`Fil¹ H₀⁻ = 0`) mapping into a polarized crystal of signature `(n + 1, 1)` on `Fin m → R'`
equipped with a pairing matrix `P : Matrix (Fin m) (Fin m) R'` (`IsUnit P.det`) and a rank-one
negative Hodge line `filMinus wMinus = Submodule.span R' {wMinus}` whose exact orthogonal
hyperplane `filPlus P wMinus = LinearMap.ker (hodgeForm P wMinus)` cuts out `Fil¹ H⁺`.

For an arbitrary crystal homomorphism pair `(xPlus, xMinus)`, preserving both conjugate Hodge
filtrations modulo an ideal `J` (`IsHodgeLift P wMinus J xPlus xMinus`) is governed by the
two-generator ideal spanned by `obsPlus P wMinus xPlus` and `obsMinus wMinus xMinus`. Under
Rosati transpose compatibility (`IsPolarizedHom P xPlus xMinus`, uniquely realized by
`rosatiAdj P xPlus`), both conjugate obstructions coincide (`obsMinus = obsPlus`), collapsing
the deformation locus to the principal Grothendieck–Messing obstruction ideal
`messingObsIdeal P wMinus xPlus = Ideal.span {obsPlus P wMinus xPlus}`. We establish
unimodular generator gauge invariance, base-change functoriality, linearity, universal
quotient factorization, closed ground realizations over `ZMod 9`, `ZMod 25`, `ℤ`, `ℚ`, and
`Polynomial ℚ`, and sharpness theorems demonstrating failure when any hypothesis is dropped.

## Main declarations

* `IsSqZero`, `IsArtinThickening`: square-zero ideals (`I * I = ⊥`) and surjective square-zero
  ring thickenings (`π : R' →+* R`).
* `hodgeForm`, `filPlus`, `filMinus`: pairing-induced Hodge linear functional, codimension-one
  positive Hodge hyperplane, and rank-one negative Hodge line.
* `rosatiAdj`, `IsPolarizedHom`: Rosati transpose functional and polarization compatibility
  linking `xMinus` to `xPlus` under `P`.
* `obsPlus`, `obsMinus`, `messingObsIdeal`, `IsHodgeLift`: `(1, 0)` and `(0, 1)` scalar Hodge
  obstructions, the principal Grothendieck–Messing obstruction ideal, and full two-component
  Hodge lifting modulo an ideal `J`.
* `polarized_obs_eq`, `polarized_ideal_eq`, `messing_lift_iff`, `messing_univ_quotient`:
  Rosati coincidence of conjugate obstructions and the Kudla–Rapoport single-equation lifting
  equivalence and universal quotient thickening.
* `sharp_unpolarized_obs`, `sharp_unpolarized_poly`, `sharp_mod9_obs`, `sharp_mod27_sqzero`,
  `sharp_rank2_nonprincipal`, `sharp_degenerate_pairing`, `sharp_nonunit_scale`: sharpness
  counterexamples for polarization, obstruction vanishing, square-zero thickening, signature
  `(n + 1, 1)`, pairing nondegeneracy, and unit scaling.

## References

* S. S. Kudla and M. Rapoport (2011), *Special cycles on unitary Shimura varieties I:
  unramified local theory*, Invent. Math. **184**, 629–682, Proposition 2.2.
* S. S. Kudla and M. Rapoport (2014), *Special cycles on unitary Shimura varieties II:
  Global theory*, J. Reine Angew. Math. **697**, 91–157, Proposition 2.9.
* J. Bruinier, B. Howard, S. Kudla, M. Rapoport, and T. Yang (2020), *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421**, Section 2.4.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.MessingSingleObs

/-! ### Square-zero Artin thickenings and reduction calculus -/

/-- An ideal `I` of a commutative ring `R'` is square-zero if its ideal product `I * I`
is the bottom ideal `⊥`. -/
def IsSqZero {R' : Type*} [CommRing R'] (I : Ideal R') : Prop :=
  I * I = ⊥

/-- A ring homomorphism `π : R' →+* R` is a square-zero Artin thickening if `π` is surjective
and its kernel `RingHom.ker π` is a square-zero ideal. -/
def IsArtinThickening {R' R : Type*} [CommRing R'] [CommRing R] (π : R' →+* R) : Prop :=
  Function.Surjective π ∧ IsSqZero (RingHom.ker π)

/-- Elementwise characterization of a square-zero ideal: `I` is square-zero if and only if
the product of any two elements of `I` vanishes in `R'`. -/
theorem sqzero_iff_mul {R' : Type*} [CommRing R'] (I : Ideal R') :
    IsSqZero I ↔ ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := by
  constructor
  · intro hI a ha b hb
    have hab : a * b ∈ I * I := Ideal.mul_mem_mul ha hb
    rw [hI, Submodule.mem_bot] at hab
    exact hab
  · intro hmul
    rw [IsSqZero, eq_bot_iff]
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
    rw [Submodule.mem_bot]
    exact hmul a ha b hb

/-- Equivalence between `IsSqZero I` and vanishing of the second power `I ^ 2 = ⊥`. -/
theorem sqzero_iff_pow {R' : Type*} [CommRing R'] (I : Ideal R') :
    IsSqZero I ↔ I ^ 2 = ⊥ := by
  rw [IsSqZero, sq]

/-- The zero ideal of any commutative ring is square-zero. -/
@[scoped simp]
theorem sqzero_bot (R' : Type*) [CommRing R'] :
    IsSqZero (⊥ : Ideal R') := by
  simp [IsSqZero]

/-- Downward stability of square-zero ideals under ideal containment `I ≤ K`. -/
theorem sqzero_mono {R' : Type*} [CommRing R'] {I K : Ideal R'}
    (hIK : I ≤ K) (hK : IsSqZero K) :
    IsSqZero I := by
  rw [sqzero_iff_mul] at hK ⊢
  intro a ha b hb
  exact hK a (hIK ha) b (hIK hb)

/-- Intersecting a square-zero ideal on the left with any ideal preserves `IsSqZero`. -/
theorem sqzero_inf_left {R' : Type*} [CommRing R'] (I J : Ideal R') (hI : IsSqZero I) :
    IsSqZero (I ⊓ J) :=
  sqzero_mono inf_le_left hI

/-- Pushing a square-zero ideal forward along any ring homomorphism yields a square-zero
ideal. -/
theorem sqzero_map {R' S' : Type*} [CommRing R'] [CommRing S'] (f : R' →+* S')
    {I : Ideal R'} (hI : IsSqZero I) :
    IsSqZero (Ideal.map f I) := by
  rw [IsSqZero, ← Ideal.map_mul, hI, Ideal.map_bot]

/-- For every square-zero ideal `I`, the canonical quotient projection `Ideal.Quotient.mk I`
is a square-zero Artin thickening. -/
theorem thickening_quotient {R' : Type*} [CommRing R'] {I : Ideal R'} (hI : IsSqZero I) :
    IsArtinThickening (Ideal.Quotient.mk I) := by
  refine ⟨Ideal.Quotient.mk_surjective, ?_⟩
  rwa [Ideal.mk_ker]

/-- Across a square-zero Artin thickening `π`, any two elements killed by `π` multiply to
zero in `R'`. -/
theorem thickening_ker_mul {R' R : Type*} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : IsArtinThickening π) {a b : R'} (ha : π a = 0) (hb : π b = 0) :
    a * b = 0 := by
  have ha' : a ∈ RingHom.ker π := RingHom.mem_ker.mpr ha
  have hb' : b ∈ RingHom.ker π := RingHom.mem_ker.mpr hb
  exact (sqzero_iff_mul (RingHom.ker π)).mp hπ.2 a ha' b hb'

/-- Across a square-zero Artin thickening `π : R' →+* R`, an element `a : R'` is a unit if and
only if its reduction `π a : R` is a unit. -/
theorem thickening_isunit_iff {R' R : Type*} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : IsArtinThickening π) (a : R') :
    IsUnit a ↔ IsUnit (π a) := by
  constructor
  · exact fun ha ↦ ha.map π
  · intro hπa
    rcases hπa with ⟨u, hu⟩
    rcases hπ.1 (↑u⁻¹ : R) with ⟨b, hb⟩
    have he : π (a * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self]
    have hsq : (a * b - 1) * (a * b - 1) = 0 := thickening_ker_mul hπ he he
    have hprod : a * (b * (2 - a * b)) = 1 := by
      linear_combination -hsq
    exact IsUnit.of_mul_eq_one (b * (2 - a * b)) hprod

/-- For every prime `p`, the principal ideal generated by `(p : ZMod (p ^ 2))` is a nontrivial
square-zero ideal and `ZMod.castHom` onto `ZMod p` has kernel equal to `Ideal.span {p}`. -/
theorem sqzero_zmod_prime (p : ℕ) [hp : Fact (Nat.Prime p)] :
    IsSqZero (Ideal.span {(p : ZMod (p ^ 2))}) ∧
      Ideal.span {(p : ZMod (p ^ 2))} ≠ ⊥ ∧
      RingHom.ker (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) =
        Ideal.span {(p : ZMod (p ^ 2))} := by
  have hker :
      RingHom.ker (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) =
        Ideal.span {(p : ZMod (p ^ 2))} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hx
      rcases ZMod.intCast_surjective x with ⟨z, rfl⟩
      have hzp : (z : ZMod p) = 0 := by
        simpa using hx
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzp with ⟨q, rfl⟩
      refine ⟨(q : ZMod (p ^ 2)), ?_⟩
      push_cast
      rfl
    · rintro ⟨c, rfl⟩
      simp [map_mul]
  have hsq : IsSqZero (Ideal.span {(p : ZMod (p ^ 2))}) := by
    rw [sqzero_iff_mul]
    intro a ha b hb
    rcases Ideal.mem_span_singleton.mp ha with ⟨c₁, rfl⟩
    rcases Ideal.mem_span_singleton.mp hb with ⟨c₂, rfl⟩
    have hp2 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    have hmul :
        (p : ZMod (p ^ 2)) * c₁ * ((p : ZMod (p ^ 2)) * c₂) =
          ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (c₁ * c₂) := by
      push_cast
      ring
    rw [hmul, hp2, zero_mul]
  have hne : Ideal.span {(p : ZMod (p ^ 2))} ≠ ⊥ := by
    intro hbot
    have hp0 : (p : ZMod (p ^ 2)) = 0 :=
      Ideal.span_singleton_eq_bot.mp hbot
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos hdvd
    have hgt : p < p ^ 2 := by
      nlinarith [hp.out.two_le]
    omega
  exact ⟨hsq, hne, hker⟩

/-- For every prime `p`, the natural reduction `ZMod (p ^ 2) →+* ZMod p` is a square-zero
Artin thickening. -/
theorem thickening_zmod_prime (p : ℕ) [hp : Fact (Nat.Prime p)] :
    IsArtinThickening (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) := by
  obtain ⟨hsq, _, hker⟩ := sqzero_zmod_prime p
  refine ⟨ZMod.castHom_surjective (dvd_pow_self p two_ne_zero), ?_⟩
  rwa [hker]

/-- In the truncated polynomial quotient `Polynomial R' ⧸ Ideal.span {X ^ 2}`, the ideal
generated by the residue class of `X` is square-zero. -/
theorem sqzero_trunc_poly (R' : Type*) [CommRing R'] :
    IsSqZero
      (Ideal.span
        {Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R') ^ 2}) Polynomial.X}) := by
  set I2 : Ideal (Polynomial R') := Ideal.span {(Polynomial.X : Polynomial R') ^ 2}
  set t : Polynomial R' ⧸ I2 := Ideal.Quotient.mk I2 Polynomial.X
  rw [sqzero_iff_mul]
  intro a ha b hb
  rcases Ideal.mem_span_singleton.mp ha with ⟨c₁, rfl⟩
  rcases Ideal.mem_span_singleton.mp hb with ⟨c₂, rfl⟩
  have ht2 : t * t = 0 := by
    change Ideal.Quotient.mk I2 (Polynomial.X * Polynomial.X) = 0
    rw [← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  calc
    t * c₁ * (t * c₂) = t * t * (c₁ * c₂) := by ring
    _ = 0 := by rw [ht2, zero_mul]

/-- Evaluation at `0` descends from `Polynomial R' ⧸ Ideal.span {X ^ 2}` to `R'` as a
square-zero Artin thickening whose kernel is generated by the residue class of `X`. -/
theorem thickening_trunc_poly (R' : Type*) [CommRing R'] :
    ∃ π : (Polynomial R' ⧸ Ideal.span {(Polynomial.X : Polynomial R') ^ 2}) →+* R',
      IsArtinThickening π ∧
        RingHom.ker π =
          Ideal.span
            {Ideal.Quotient.mk
              (Ideal.span {(Polynomial.X : Polynomial R') ^ 2}) Polynomial.X} := by
  set I2 : Ideal (Polynomial R') := Ideal.span {(Polynomial.X : Polynomial R') ^ 2}
  have hle : I2 ≤ RingHom.ker (Polynomial.evalRingHom (0 : R')) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp
  let π : (Polynomial R' ⧸ I2) →+* R' :=
    Ideal.Quotient.lift I2 (Polynomial.evalRingHom (0 : R')) hle
  have hsurj : Function.Surjective π := by
    intro r
    refine ⟨Ideal.Quotient.mk I2 (Polynomial.C r), ?_⟩
    change (Polynomial.C r).eval 0 = r
    exact Polynomial.eval_C
  have hker : RingHom.ker π = Ideal.span {Ideal.Quotient.mk I2 Polynomial.X} := by
    ext q
    rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf0
      have heval : f.eval 0 = 0 := hf0
      have hdvd : Polynomial.X ∣ f := by
        simpa using Polynomial.dvd_iff_isRoot.mpr heval
      rcases hdvd with ⟨g, rfl⟩
      exact ⟨Ideal.Quotient.mk I2 g, map_mul (Ideal.Quotient.mk I2) Polynomial.X g⟩
    · rintro ⟨c, hc⟩
      rcases Ideal.Quotient.mk_surjective c with ⟨g, rfl⟩
      have hmk : Ideal.Quotient.mk I2 f = Ideal.Quotient.mk I2 (Polynomial.X * g) := by
        rwa [← map_mul] at hc
      change π (Ideal.Quotient.mk I2 f) = 0
      rw [hmk]
      change (Polynomial.X * g).eval 0 = 0
      simp
  refine ⟨π, ⟨hsurj, ?_⟩, hker⟩
  rw [hker]
  exact sqzero_trunc_poly R'

/-! ### Polarized Hodge–de Rham filtrations and Rosati transpose duality -/

/-- The Hodge linear functional on `Fin m → R'` determined by a pairing matrix `P` and a
negative Hodge generator `wMinus`, sending `v` to `dotProduct (P.mulVec wMinus) v`. -/
def hodgeForm {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus : Fin m → R') :
    (Fin m → R') →ₗ[R'] R' where
  toFun v := dotProduct (P.mulVec wMinus) v
  map_add' v₁ v₂ := dotProduct_add (P.mulVec wMinus) v₁ v₂
  map_smul' c v := by
    simp [dotProduct_smul]

/-- Evaluation formula for `hodgeForm`. -/
@[scoped simp]
theorem hodge_form_apply {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus v : Fin m → R') :
    hodgeForm P wMinus v = dotProduct (P.mulVec wMinus) v :=
  rfl

/-- Scaling the negative Hodge generator `wMinus` by `c : R'` scales `hodgeForm P wMinus`
by `c`. -/
theorem hodge_form_smul {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (c : R') (wMinus : Fin m → R') :
    hodgeForm P (c • wMinus) = c • hodgeForm P wMinus := by
  ext v
  simp [Matrix.mulVec_smul]

/-- The positive Hodge filtration `Fil¹ H⁺ ⊆ Fin m → R'` of signature `(n + 1, 1)`, defined
as the kernel hyperplane of `hodgeForm P wMinus`. -/
def filPlus {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus : Fin m → R') :
    Submodule R' (Fin m → R') :=
  LinearMap.ker (hodgeForm P wMinus)

/-- Membership in `filPlus P wMinus` holds if and only if `dotProduct (P.mulVec wMinus) v = 0`. -/
@[scoped simp]
theorem mem_fil_plus {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus v : Fin m → R') :
    v ∈ filPlus P wMinus ↔ dotProduct (P.mulVec wMinus) v = 0 :=
  Iff.rfl

/-- Given a unimodular section `sec` satisfying `hodgeForm P wMinus sec = 1`, subtracting
`hodgeForm P wMinus v • sec` projects every vector `v` into `filPlus P wMinus`. -/
theorem fil_plus_proj {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus sec : Fin m → R')
    (hsec : hodgeForm P wMinus sec = 1) (v : Fin m → R') :
    v - hodgeForm P wMinus v • sec ∈ filPlus P wMinus := by
  change hodgeForm P wMinus (v - hodgeForm P wMinus v • sec) = 0
  rw [map_sub, map_smul, hsec, smul_eq_mul, mul_one, sub_self]

/-- When `sec` is a section with `hodgeForm P wMinus sec = 1`, the hyperplane `filPlus P wMinus`
and the rank-one span `Submodule.span R' {sec}` form complementary direct summands. -/
theorem fil_plus_iscompl {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus sec : Fin m → R')
    (hsec : hodgeForm P wMinus sec = 1) :
    IsCompl (filPlus P wMinus) (Submodule.span R' {sec}) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨hker, hspan⟩
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, rfl⟩
    have hc0 : c = 0 := by
      have happ : hodgeForm P wMinus (c • sec) = 0 := hker
      rw [map_smul, hsec, smul_eq_mul, mul_one] at happ
      exact happ
    rw [hc0, zero_smul]
    exact Submodule.zero_mem ⊥
  · rw [eq_top_iff]
    intro v _
    have hproj : v - hodgeForm P wMinus v • sec ∈ filPlus P wMinus :=
      fil_plus_proj P wMinus sec hsec v
    have hsec_mem : hodgeForm P wMinus v • sec ∈ Submodule.span R' {sec} :=
      Submodule.mem_span_singleton.mpr ⟨hodgeForm P wMinus v, rfl⟩
    have hsum : v = (v - hodgeForm P wMinus v • sec) + hodgeForm P wMinus v • sec := by
      abel
    rw [hsum]
    exact Submodule.add_mem_sup hproj hsec_mem

/-- The negative Hodge filtration `Fil¹ H⁻ ⊆ Fin m → R'` of signature `(n + 1, 1)`, spanned
by the rank-one generator `wMinus`. -/
def filMinus {R' : Type*} [CommRing R'] {m : ℕ} (wMinus : Fin m → R') :
    Submodule R' (Fin m → R') :=
  Submodule.span R' {wMinus}

/-- The generator `wMinus` belongs to `filMinus wMinus`. -/
@[scoped simp]
theorem mem_self_filminus {R' : Type*} [CommRing R'] {m : ℕ} (wMinus : Fin m → R') :
    wMinus ∈ filMinus wMinus :=
  Submodule.subset_span rfl

/-- Explicit scalar-multiple characterization of membership in `filMinus wMinus`. -/
theorem mem_fil_minus {R' : Type*} [CommRing R'] {m : ℕ} (wMinus w : Fin m → R') :
    w ∈ filMinus wMinus ↔ ∃ c : R', c • wMinus = w :=
  Submodule.mem_span_singleton

/-- Exact orthogonal duality between `filPlus P wMinus` and `filMinus wMinus` under `P`:
a vector `v` lies in `filPlus P wMinus` if and only if it pairs to zero with every `w` in
`filMinus wMinus`. -/
theorem fil_plus_ortho {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus v : Fin m → R') :
    v ∈ filPlus P wMinus ↔ ∀ w ∈ filMinus wMinus, dotProduct (P.mulVec w) v = 0 := by
  constructor
  · intro hv w hw
    rcases (mem_fil_minus wMinus w).mp hw with ⟨c, rfl⟩
    have hv0 : dotProduct (P.mulVec wMinus) v = 0 := hv
    rw [Matrix.mulVec_smul, smul_dotProduct, hv0, smul_zero]
  · intro hortho
    exact hortho wMinus (mem_self_filminus wMinus)

/-- Unimodular gauge invariance of `filPlus P wMinus` under scaling `wMinus` by a unit
`u : R'ˣ`. -/
theorem fil_plus_unit {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus : Fin m → R') (u : R'ˣ) :
    filPlus P ((u : R') • wMinus) = filPlus P wMinus := by
  ext v
  simp only [mem_fil_plus, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
  constructor
  · intro hu
    have hinv : (↑u⁻¹ : R') * ((u : R') * dotProduct (P.mulVec wMinus) v) = 0 := by
      rw [hu, mul_zero]
    rwa [← mul_assoc, Units.inv_mul, one_mul] at hinv
  · intro hv
    rw [hv, mul_zero]

/-- Unimodular gauge invariance of `filMinus wMinus` under scaling `wMinus` by a unit
`u : R'ˣ`. -/
theorem fil_minus_unit {R' : Type*} [CommRing R'] {m : ℕ}
    (wMinus : Fin m → R') (u : R'ˣ) :
    filMinus ((u : R') • wMinus) = filMinus wMinus := by
  apply le_antisymm
  · rw [filMinus, Submodule.span_singleton_le_iff_mem]
    exact (mem_fil_minus wMinus ((u : R') • wMinus)).mpr ⟨(u : R'), rfl⟩
  · rw [filMinus, Submodule.span_singleton_le_iff_mem]
    refine (mem_fil_minus ((u : R') • wMinus) wMinus).mpr ⟨(↑u⁻¹ : R'), ?_⟩
    rw [smul_smul, Units.inv_mul, one_smul]

/-- The Rosati transpose functional associated to `xPlus : Fin m → R'` under the pairing
matrix `P`, sending `w : Fin m → R'` to `dotProduct (P.mulVec w) xPlus`. -/
def rosatiAdj {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (xPlus : Fin m → R') :
    (Fin m → R') →ₗ[R'] R' where
  toFun w := dotProduct (P.mulVec w) xPlus
  map_add' w₁ w₂ := by
    rw [Matrix.mulVec_add, add_dotProduct]
  map_smul' c w := by
    simp [Matrix.mulVec_smul, smul_dotProduct]

/-- Evaluation formula for `rosatiAdj`. -/
@[scoped simp]
theorem rosati_adj_apply {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (xPlus w : Fin m → R') :
    rosatiAdj P xPlus w = dotProduct (P.mulVec w) xPlus :=
  rfl

/-- Additivity of `rosatiAdj P` in the positive crystal vector `xPlus`. -/
theorem rosati_adj_add {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (x₁ x₂ : Fin m → R') :
    rosatiAdj P (x₁ + x₂) = rosatiAdj P x₁ + rosatiAdj P x₂ := by
  ext w
  simp [dotProduct_add]

/-- Scalar linearity of `rosatiAdj P` in the positive crystal vector `xPlus`. -/
theorem rosati_adj_smul {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (c : R') (xPlus : Fin m → R') :
    rosatiAdj P (c • xPlus) = c • rosatiAdj P xPlus := by
  ext w
  simp [dotProduct_smul]

/-- Transpose identity moving `P.mulVec` across `dotProduct` to `P.transpose.mulVec`. -/
private theorem dot_mulvec_transpose {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (w x : Fin m → R') :
    dotProduct (P.mulVec w) x = dotProduct w (P.transpose.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- When the pairing matrix `P` has invertible determinant `IsUnit P.det`, the Rosati
transpose map `rosatiAdj P` is a bijection from `Fin m → R'` onto `(Fin m → R') →ₗ[R'] R'`. -/
theorem rosati_adj_bijective {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (hdet : IsUnit P.det) :
    Function.Bijective (rosatiAdj P) := by
  set Q : Matrix (Fin m) (Fin m) R' := P.transpose
  have hdetQ : IsUnit Q.det := by
    change IsUnit P.transpose.det
    rwa [Matrix.det_transpose]
  constructor
  · intro x₁ x₂ h_eq
    have hvec : Q.mulVec x₁ = Q.mulVec x₂ := by
      ext j
      have hj := LinearMap.congr_fun h_eq (Pi.single j 1)
      rw [rosati_adj_apply, rosati_adj_apply, dot_mulvec_transpose, dot_mulvec_transpose] at hj
      change dotProduct (Pi.single j (1 : R')) (Q.mulVec x₁) =
        dotProduct (Pi.single j (1 : R')) (Q.mulVec x₂) at hj
      simpa [dotProduct, Pi.single_apply] using hj
    have hinv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdetQ
    calc
      x₁ = (1 : Matrix (Fin m) (Fin m) R').mulVec x₁ := (Matrix.one_mulVec x₁).symm
      _ = (Q⁻¹ * Q).mulVec x₁ := by rw [hinv]
      _ = Q⁻¹.mulVec (Q.mulVec x₁) := (Matrix.mulVec_mulVec x₁ Q⁻¹ Q).symm
      _ = Q⁻¹.mulVec (Q.mulVec x₂) := by rw [hvec]
      _ = (Q⁻¹ * Q).mulVec x₂ := Matrix.mulVec_mulVec x₂ Q⁻¹ Q
      _ = (1 : Matrix (Fin m) (Fin m) R').mulVec x₂ := by rw [hinv]
      _ = x₂ := Matrix.one_mulVec x₂
  · intro φ
    let c : Fin m → R' := fun j ↦ φ (Pi.single j 1)
    let xPlus : Fin m → R' := Q⁻¹.mulVec c
    refine ⟨xPlus, ?_⟩
    have hmul : Q.mulVec xPlus = c := by
      change Q.mulVec (Q⁻¹.mulVec c) = c
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdetQ, Matrix.one_mulVec]
    refine LinearMap.ext fun w ↦ ?_
    rw [rosati_adj_apply, dot_mulvec_transpose]
    change dotProduct w (Q.mulVec xPlus) = φ w
    rw [hmul]
    have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : R') := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    simp [dotProduct, c, smul_eq_mul]

/-- Polarization compatibility predicate for a special crystal pair `(xPlus, xMinus)`:
`xMinus` agrees with the Rosati transpose of `xPlus` under the pairing matrix `P`. -/
def IsPolarizedHom {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (xPlus : Fin m → R')
    (xMinus : (Fin m → R') →ₗ[R'] R') : Prop :=
  ∀ w : Fin m → R', xMinus w = dotProduct (P.mulVec w) xPlus

/-- For every `xPlus`, the pair `(xPlus, rosatiAdj P xPlus)` satisfies `IsPolarizedHom`. -/
@[scoped simp]
theorem polarized_rosati_adj {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (xPlus : Fin m → R') :
    IsPolarizedHom P xPlus (rosatiAdj P xPlus) :=
  fun _ ↦ rfl

/-- A pair `(xPlus, xMinus)` is polarized if and only if `xMinus = rosatiAdj P xPlus`. -/
theorem polarized_iff_eq {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (xPlus : Fin m → R')
    (xMinus : (Fin m → R') →ₗ[R'] R') :
    IsPolarizedHom P xPlus xMinus ↔ xMinus = rosatiAdj P xPlus := by
  constructor
  · exact fun hpol ↦ LinearMap.ext fun w ↦ hpol w
  · intro h_eq w
    rw [h_eq]
    rfl

/-- Sum of two Rosati-polarized pairs remains Rosati-polarized. -/
theorem polarized_add {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') {x₁ x₂ : Fin m → R'}
    {y₁ y₂ : (Fin m → R') →ₗ[R'] R'}
    (h₁ : IsPolarizedHom P x₁ y₁) (h₂ : IsPolarizedHom P x₂ y₂) :
    IsPolarizedHom P (x₁ + x₂) (y₁ + y₂) := by
  rw [polarized_iff_eq] at h₁ h₂ ⊢
  rw [h₁, h₂, rosati_adj_add]

/-- Scalar multiple of a Rosati-polarized pair remains Rosati-polarized. -/
theorem polarized_smul {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (c : R') {x₁ : Fin m → R'}
    {y₁ : (Fin m → R') →ₗ[R'] R'} (h₁ : IsPolarizedHom P x₁ y₁) :
    IsPolarizedHom P (c • x₁) (c • y₁) := by
  rw [polarized_iff_eq] at h₁ ⊢
  rw [h₁, rosati_adj_smul]

/-! ### Grothendieck–Messing single-equation obstruction theory -/

/-- The `(1, 0)` Hodge obstruction scalar `obsPlus P wMinus xPlus ∈ R'`, measuring failure of
`xPlus` to lie in the positive Hodge hyperplane `filPlus P wMinus`. -/
def obsPlus {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R') : R' :=
  hodgeForm P wMinus xPlus

/-- The `(0, 1)` conjugate Hodge obstruction scalar `obsMinus wMinus xMinus ∈ R'`, measuring
failure of `xMinus` to vanish on the negative Hodge line `filMinus wMinus`. -/
def obsMinus {R' : Type*} [CommRing R'] {m : ℕ}
    (wMinus : Fin m → R') (xMinus : (Fin m → R') →ₗ[R'] R') : R' :=
  xMinus wMinus

/-- The principal Grothendieck–Messing Hodge obstruction ideal generated by
`obsPlus P wMinus xPlus` in `R'`. -/
def messingObsIdeal {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R') : Ideal R' :=
  Ideal.span {obsPlus P wMinus xPlus}

/-- Full two-component Hodge filtration preservation modulo an ideal `J`: the positive
generator `xPlus` maps `Fil¹ H₀⁺ = R'` into `filPlus P wMinus` modulo `J`, and `xMinus`
maps `filMinus wMinus` to zero modulo `J`. -/
def IsHodgeLift {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus : Fin m → R') (J : Ideal R')
    (xPlus : Fin m → R') (xMinus : (Fin m → R') →ₗ[R'] R') : Prop :=
  (∀ c : R', hodgeForm P wMinus (c • xPlus) ∈ J) ∧ (∀ w ∈ filMinus wMinus, xMinus w ∈ J)

/-- Explicit pairing formula for `obsPlus`. -/
@[scoped simp]
theorem obs_plus_apply {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R') :
    obsPlus P wMinus xPlus = dotProduct (P.mulVec wMinus) xPlus :=
  rfl

/-- Explicit evaluation formula for `obsMinus`. -/
@[scoped simp]
theorem obs_minus_apply {R' : Type*} [CommRing R'] {m : ℕ}
    (wMinus : Fin m → R') (xMinus : (Fin m → R') →ₗ[R'] R') :
    obsMinus wMinus xMinus = xMinus wMinus :=
  rfl

/-- Upward monotonicity of `IsHodgeLift` with respect to the modulus ideal `J`. -/
theorem hodge_lift_mono {R' : Type*} [CommRing R'] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) R'} {wMinus : Fin m → R'} {J₁ J₂ : Ideal R'}
    {xPlus : Fin m → R'} {xMinus : (Fin m → R') →ₗ[R'] R'}
    (hJ : J₁ ≤ J₂) (hlift : IsHodgeLift P wMinus J₁ xPlus xMinus) :
    IsHodgeLift P wMinus J₂ xPlus xMinus :=
  ⟨fun c ↦ hJ (hlift.1 c), fun w hw ↦ hJ (hlift.2 w hw)⟩

/-- Without polarization, `IsHodgeLift P wMinus J xPlus xMinus` holds if and only if the
two-generator ideal `Ideal.span {obsPlus P wMinus xPlus, obsMinus wMinus xMinus}` lies in `J`. -/
theorem hodge_lift_unpolarized {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus : Fin m → R') (J : Ideal R')
    (xPlus : Fin m → R') (xMinus : (Fin m → R') →ₗ[R'] R') :
    IsHodgeLift P wMinus J xPlus xMinus ↔
      Ideal.span {obsPlus P wMinus xPlus, obsMinus wMinus xMinus} ≤ J := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  constructor
  · rintro ⟨hplus, hminus⟩
    refine ⟨?_, ?_⟩
    · have h1 := hplus 1
      simpa [obsPlus] using h1
    · exact hminus wMinus (mem_self_filminus wMinus)
  · rintro ⟨hplus, hminus⟩
    refine ⟨?_, ?_⟩
    · intro c
      rw [map_smul, smul_eq_mul]
      exact J.mul_mem_left c hplus
    · intro w hw
      rcases (mem_fil_minus wMinus w).mp hw with ⟨c, rfl⟩
      rw [map_smul, smul_eq_mul]
      exact J.mul_mem_left c hminus

/-- Under Rosati polarization compatibility `IsPolarizedHom P xPlus xMinus`, the conjugate
`(0, 1)` Hodge obstruction `obsMinus` equals the `(1, 0)` Hodge obstruction `obsPlus`. -/
theorem polarized_obs_eq {R' : Type*} [CommRing R'] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) R'} {xPlus : Fin m → R'}
    {xMinus : (Fin m → R') →ₗ[R'] R'}
    (hpol : IsPolarizedHom P xPlus xMinus) (wMinus : Fin m → R') :
    obsMinus wMinus xMinus = obsPlus P wMinus xPlus := by
  rw [obs_minus_apply, obs_plus_apply, hpol wMinus]

/-- Under Rosati polarization compatibility, the two-component Hodge obstruction ideal
collapses to the principal Grothendieck–Messing ideal `messingObsIdeal P wMinus xPlus`. -/
theorem polarized_ideal_eq {R' : Type*} [CommRing R'] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) R'} {xPlus : Fin m → R'}
    {xMinus : (Fin m → R') →ₗ[R'] R'}
    (hpol : IsPolarizedHom P xPlus xMinus) (wMinus : Fin m → R') :
    Ideal.span {obsPlus P wMinus xPlus, obsMinus wMinus xMinus} =
      messingObsIdeal P wMinus xPlus := by
  rw [polarized_obs_eq hpol wMinus, Set.pair_eq_singleton, messingObsIdeal]

/-- Kudla–Rapoport single-equation Hodge lifting criterion: for any polarized pair
`(xPlus, xMinus)` in signature `(n + 1, 1)` on `Fin (n + 2) → R'` and any ideal `J`,
the full polarized Hodge filtration is preserved modulo `J` if and only if
`messingObsIdeal P wMinus xPlus ≤ J` (equivalently `obsPlus P wMinus xPlus ∈ J`). -/
theorem messing_lift_iff {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus : Fin m → R') (J : Ideal R')
    (xPlus : Fin m → R') (xMinus : (Fin m → R') →ₗ[R'] R')
    (hpol : IsPolarizedHom P xPlus xMinus) :
    (IsHodgeLift P wMinus J xPlus xMinus ↔ messingObsIdeal P wMinus xPlus ≤ J) ∧
      (messingObsIdeal P wMinus xPlus ≤ J ↔ obsPlus P wMinus xPlus ∈ J) := by
  refine ⟨?_, Ideal.span_singleton_le_iff_mem J⟩
  rw [hodge_lift_unpolarized, polarized_ideal_eq hpol wMinus]

/-- Every polarized pair `(xPlus, xMinus)` tautologically lifts modulo its own principal
Grothendieck–Messing obstruction ideal `messingObsIdeal P wMinus xPlus`. -/
theorem messing_univ_lift {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R')
    (xMinus : (Fin m → R') →ₗ[R'] R') (hpol : IsPolarizedHom P xPlus xMinus) :
    IsHodgeLift P wMinus (messingObsIdeal P wMinus xPlus) xPlus xMinus :=
  (messing_lift_iff P wMinus (messingObsIdeal P wMinus xPlus) xPlus xMinus hpol).1.mpr le_rfl

/-- Across an Artin square-zero thickening `π : R' →+* R` in signature `(n + 1, 1)` on
`Fin (n + 2)`, if a polarized special homomorphism lifts modulo `RingHom.ker π`, then its
obstruction ideal lies inside `RingHom.ker π`, is square-zero, and induces a universal
quotient Artin thickening `(R' ⧸ messingObsIdeal P wMinus xPlus) →+* R`. -/
theorem messing_univ_quotient {R' R : Type*} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : IsArtinThickening π) {n : ℕ}
    (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R')
    (wMinus xPlus : Fin (n + 2) → R')
    (xMinus : (Fin (n + 2) → R') →ₗ[R'] R')
    (hpol : IsPolarizedHom P xPlus xMinus)
    (hmod : IsHodgeLift P wMinus (RingHom.ker π) xPlus xMinus) :
    messingObsIdeal P wMinus xPlus ≤ RingHom.ker π ∧
      IsSqZero (messingObsIdeal P wMinus xPlus) ∧
      ∃ π₀ : (R' ⧸ messingObsIdeal P wMinus xPlus) →+* R,
        IsArtinThickening π₀ ∧
          π₀.comp (Ideal.Quotient.mk (messingObsIdeal P wMinus xPlus)) = π := by
  set Iobs : Ideal R' := messingObsIdeal P wMinus xPlus
  have hle : Iobs ≤ RingHom.ker π :=
    (messing_lift_iff P wMinus (RingHom.ker π) xPlus xMinus hpol).1.mp hmod
  have hsq : IsSqZero Iobs := sqzero_mono hle hπ.2
  let π₀ : (R' ⧸ Iobs) →+* R := Ideal.Quotient.lift Iobs π hle
  have hcomp : π₀.comp (Ideal.Quotient.mk Iobs) = π :=
    Ideal.Quotient.lift_comp_mk Iobs π hle
  have hsurj₀ : Function.Surjective π₀ := by
    intro r
    rcases hπ.1 r with ⟨a, rfl⟩
    exact ⟨Ideal.Quotient.mk Iobs a, rfl⟩
  have hker₀ : RingHom.ker π₀ = Ideal.map (Ideal.Quotient.mk Iobs) (RingHom.ker π) := by
    ext q
    rcases Ideal.Quotient.mk_surjective q with ⟨a, rfl⟩
    rw [RingHom.mem_ker]
    change π a = 0 ↔ Ideal.Quotient.mk Iobs a ∈ Ideal.map (Ideal.Quotient.mk Iobs) (RingHom.ker π)
    rw [← RingHom.mem_ker]
    constructor
    · intro ha
      exact Ideal.mem_map_of_mem (Ideal.Quotient.mk Iobs) ha
    · intro hmap
      rcases (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk Iobs)
        Ideal.Quotient.mk_surjective).mp hmap with ⟨b, hb, hmk⟩
      have hsub : a - b ∈ Iobs := by
        rw [← Ideal.Quotient.eq]
        exact hmk.symm
      have hab : a = b + (a - b) := by abel
      rw [hab]
      exact (RingHom.ker π).add_mem hb (hle hsub)
  refine ⟨hle, hsq, π₀, ⟨hsurj₀, ?_⟩, hcomp⟩
  rw [hker₀]
  exact sqzero_map (Ideal.Quotient.mk Iobs) hπ.2

/-- Unobstructed global lifting criterion: `messingObsIdeal P wMinus xPlus = ⊥` if and only
if `xPlus ∈ filPlus P wMinus`, and for polarized pairs this is equivalent to global Hodge
lifting modulo `⊥` (with `filMinus wMinus ≤ LinearMap.ker xMinus`). -/
theorem unobstructed_fil_plus {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R')
    (xMinus : (Fin m → R') →ₗ[R'] R') (hpol : IsPolarizedHom P xPlus xMinus) :
    (messingObsIdeal P wMinus xPlus = ⊥ ↔ xPlus ∈ filPlus P wMinus) ∧
      (IsHodgeLift P wMinus ⊥ xPlus xMinus ↔ xPlus ∈ filPlus P wMinus) ∧
      (xPlus ∈ filPlus P wMinus → filMinus wMinus ≤ LinearMap.ker xMinus) := by
  have hbot : messingObsIdeal P wMinus xPlus = ⊥ ↔ xPlus ∈ filPlus P wMinus := by
    rw [messingObsIdeal, Ideal.span_singleton_eq_bot, obs_plus_apply, mem_fil_plus]
  have hlift : IsHodgeLift P wMinus ⊥ xPlus xMinus ↔ xPlus ∈ filPlus P wMinus := by
    rw [(messing_lift_iff P wMinus ⊥ xPlus xMinus hpol).1, le_bot_iff, hbot]
  refine ⟨hbot, hlift, ?_⟩
  intro hx w hw
  have hl : IsHodgeLift P wMinus ⊥ xPlus xMinus := hlift.mpr hx
  have hmem : xMinus w ∈ (⊥ : Ideal R') := hl.2 w hw
  rwa [Submodule.mem_bot] at hmem

/-- Scaling the negative Hodge generator `wMinus` by a unit `u : R'ˣ` multiplies `obsPlus`
by `u` and leaves `messingObsIdeal` strictly invariant. -/
theorem obs_ideal_unit {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R') (u : R'ˣ) :
    messingObsIdeal P ((u : R') • wMinus) xPlus = messingObsIdeal P wMinus xPlus := by
  have hscale : obsPlus P ((u : R') • wMinus) xPlus = (u : R') * obsPlus P wMinus xPlus := by
    simp [obsPlus, hodge_form_smul]
  rw [messingObsIdeal, messingObsIdeal, hscale]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨(u : R'), mul_comm _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.mem_span_singleton.mpr ⟨(↑u⁻¹ : R'), ?_⟩
    calc
      obsPlus P wMinus xPlus = 1 * obsPlus P wMinus xPlus := (one_mul _).symm
      _ = ((u : R') * (↑u⁻¹ : R')) * obsPlus P wMinus xPlus := by rw [Units.mul_inv]
      _ = ((u : R') * obsPlus P wMinus xPlus) * (↑u⁻¹ : R') := by ring

/-- Transverse section formula: if `hodgeForm P wMinus sec = 1` and `x₀ ∈ filPlus P wMinus`,
then `obsPlus P wMinus (x₀ + c • sec) = c` and `messingObsIdeal` equals `Ideal.span {c}`. -/
theorem obs_transverse_coeff {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus sec x₀ : Fin m → R')
    (hsec : hodgeForm P wMinus sec = 1) (hx₀ : x₀ ∈ filPlus P wMinus) (c : R') :
    obsPlus P wMinus (x₀ + c • sec) = c ∧
      messingObsIdeal P wMinus (x₀ + c • sec) = Ideal.span {c} := by
  have hobs : obsPlus P wMinus (x₀ + c • sec) = c := by
    change hodgeForm P wMinus (x₀ + c • sec) = c
    have hx0' : hodgeForm P wMinus x₀ = 0 := hx₀
    rw [map_add, hx0', zero_add, map_smul, hsec, smul_eq_mul, mul_one]
  exact ⟨hobs, by rw [messingObsIdeal, hobs]⟩

/-- Base-change functoriality of `obsPlus` under any ring homomorphism `f : R' →+* S'`. -/
theorem obs_plus_map {R' S' : Type*} [CommRing R'] [CommRing S'] (f : R' →+* S') {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R') :
    obsPlus (P.map f) (f ∘ wMinus) (f ∘ xPlus) = f (obsPlus P wMinus xPlus) := by
  simp only [obs_plus_apply, dotProduct, Matrix.mulVec, Matrix.map_apply, Function.comp_apply,
    map_sum, map_mul]

/-- Base-change functoriality of `messingObsIdeal` under any ring homomorphism `f : R' →+* S'`. -/
theorem obs_ideal_map {R' S' : Type*} [CommRing R'] [CommRing S'] (f : R' →+* S') {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus xPlus : Fin m → R') :
    Ideal.map f (messingObsIdeal P wMinus xPlus) =
      messingObsIdeal (P.map f) (f ∘ wMinus) (f ∘ xPlus) := by
  rw [messingObsIdeal, messingObsIdeal, Ideal.map_span, Set.image_singleton, obs_plus_map]

/-- Additivity of `obsPlus` in the positive crystal vector `xPlus`. -/
theorem obs_plus_add {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus x₁ x₂ : Fin m → R') :
    obsPlus P wMinus (x₁ + x₂) = obsPlus P wMinus x₁ + obsPlus P wMinus x₂ :=
  map_add (hodgeForm P wMinus) x₁ x₂

/-- Scalar linearity of `obsPlus` in the positive crystal vector `xPlus`. -/
theorem obs_plus_smul {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus : Fin m → R') (c : R') (xPlus : Fin m → R') :
    obsPlus P wMinus (c • xPlus) = c * obsPlus P wMinus xPlus := by
  change hodgeForm P wMinus (c • xPlus) = c * hodgeForm P wMinus xPlus
  rw [map_smul, smul_eq_mul]

/-- Subadditivity of `messingObsIdeal` under addition of special homomorphisms: the
obstruction ideal of `x₁ + x₂` lies in the join of the individual obstruction ideals. -/
theorem obs_ideal_add {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus x₁ x₂ : Fin m → R') :
    messingObsIdeal P wMinus (x₁ + x₂) ≤
      messingObsIdeal P wMinus x₁ ⊔ messingObsIdeal P wMinus x₂ := by
  rw [messingObsIdeal, Ideal.span_singleton_le_iff_mem, obs_plus_add]
  exact Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)

/-- Regularity splitting criterion when `obsPlus` generates the full thickening kernel
`RingHom.ker π`: no sub-thickening `J < RingHom.ker π` admits a polarized Hodge lift. -/
theorem obs_spans_ker {R' R : Type*} [CommRing R'] [CommRing R] {π : R' →+* R} {m : ℕ}
    {P : Matrix (Fin m) (Fin m) R'} {wMinus xPlus : Fin m → R'}
    {xMinus : (Fin m → R') →ₗ[R'] R'}
    (hpol : IsPolarizedHom P xPlus xMinus)
    (hgen : messingObsIdeal P wMinus xPlus = RingHom.ker π)
    {J : Ideal R'} (hJI : J ≤ RingHom.ker π) :
    IsHodgeLift P wMinus J xPlus xMinus ↔ J = RingHom.ker π := by
  rw [(messing_lift_iff P wMinus J xPlus xMinus hpol).1, hgen]
  exact ⟨fun hIJ ↦ le_antisymm hJI hIJ, fun h_eq ↦ h_eq.ge⟩

/-- Kudla–Rapoport special-cycle span invariance: under an invertible `2 × 2` scalar
transformation `IsUnit (a * d - b * c)`, the join of the Grothendieck–Messing obstruction
ideals of `a • x₁ + b • x₂` and `c • x₁ + d • x₂` equals that of `x₁` and `x₂`. -/
theorem obs_tuple_span {R' : Type*} [CommRing R'] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R') (wMinus x₁ x₂ : Fin m → R')
    (a b c d : R') (hdet : IsUnit (a * d - b * c)) :
    messingObsIdeal P wMinus (a • x₁ + b • x₂) ⊔
        messingObsIdeal P wMinus (c • x₁ + d • x₂) =
      messingObsIdeal P wMinus x₁ ⊔ messingObsIdeal P wMinus x₂ := by
  have hsmul_le : ∀ (r : R') (x : Fin m → R'),
      messingObsIdeal P wMinus (r • x) ≤ messingObsIdeal P wMinus x := by
    intro r x
    rw [messingObsIdeal, Ideal.span_singleton_le_iff_mem, obs_plus_smul]
    exact Ideal.mul_mem_left _ r (Ideal.subset_span rfl)
  apply le_antisymm
  · refine sup_le ?_ ?_
    · exact (obs_ideal_add P wMinus (a • x₁) (b • x₂)).trans
        (sup_le_sup (hsmul_le a x₁) (hsmul_le b x₂))
    · exact (obs_ideal_add P wMinus (c • x₁) (d • x₂)).trans
        (sup_le_sup (hsmul_le c x₁) (hsmul_le d x₂))
  · rcases hdet with ⟨u, hu⟩
    set y₁ : Fin m → R' := a • x₁ + b • x₂
    set y₂ : Fin m → R' := c • x₁ + d • x₂
    set J : Ideal R' := messingObsIdeal P wMinus y₁ ⊔ messingObsIdeal P wMinus y₂
    have hy₁ : obsPlus P wMinus y₁ ∈ J :=
      Submodule.mem_sup_left (Ideal.subset_span rfl)
    have hy₂ : obsPlus P wMinus y₂ ∈ J :=
      Submodule.mem_sup_right (Ideal.subset_span rfl)
    have ho₁_expand : obsPlus P wMinus y₁ = a * obsPlus P wMinus x₁ + b * obsPlus P wMinus x₂ := by
      rw [obs_plus_add, obs_plus_smul, obs_plus_smul]
    have ho₂_expand : obsPlus P wMinus y₂ = c * obsPlus P wMinus x₁ + d * obsPlus P wMinus x₂ := by
      rw [obs_plus_add, obs_plus_smul, obs_plus_smul]
    refine sup_le ?_ ?_
    · rw [messingObsIdeal, Ideal.span_singleton_le_iff_mem]
      have hcramer₁ :
          (u : R') * obsPlus P wMinus x₁ =
            d * obsPlus P wMinus y₁ - b * obsPlus P wMinus y₂ := by
        rw [hu, ho₁_expand, ho₂_expand]
        ring
      have hmem₁ : (u : R') * obsPlus P wMinus x₁ ∈ J := by
        rw [hcramer₁]
        exact J.sub_mem (J.mul_mem_left d hy₁) (J.mul_mem_left b hy₂)
      have hinv₁ : (↑u⁻¹ : R') * ((u : R') * obsPlus P wMinus x₁) = obsPlus P wMinus x₁ := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [← hinv₁]
      exact J.mul_mem_left (↑u⁻¹ : R') hmem₁
    · rw [messingObsIdeal, Ideal.span_singleton_le_iff_mem]
      have hcramer₂ :
          (u : R') * obsPlus P wMinus x₂ =
            a * obsPlus P wMinus y₂ - c * obsPlus P wMinus y₁ := by
        rw [hu, ho₁_expand, ho₂_expand]
        ring
      have hmem₂ : (u : R') * obsPlus P wMinus x₂ ∈ J := by
        rw [hcramer₂]
        exact J.sub_mem (J.mul_mem_left a hy₂) (J.mul_mem_left c hy₁)
      have hinv₂ : (↑u⁻¹ : R') * ((u : R') * obsPlus P wMinus x₂) = obsPlus P wMinus x₂ := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [← hinv₂]
      exact J.mul_mem_left (↑u⁻¹ : R') hmem₂

/-- Coordinate-change invariance of `obsPlus` and `messingObsIdeal` under an invertible
basis matrix `g : Matrix (Fin m) (Fin m) R'` (`IsUnit g.det`). -/
theorem obs_matrix_conj {R' : Type*} [CommRing R'] {m : ℕ}
    (P g : Matrix (Fin m) (Fin m) R') (hg : IsUnit g.det)
    (wMinus xPlus : Fin m → R') :
    obsPlus (g.transpose * P * g) (g⁻¹.mulVec wMinus) (g⁻¹.mulVec xPlus) =
        obsPlus P wMinus xPlus ∧
      messingObsIdeal (g.transpose * P * g) (g⁻¹.mulVec wMinus) (g⁻¹.mulVec xPlus) =
        messingObsIdeal P wMinus xPlus := by
  have hobs :
      obsPlus (g.transpose * P * g) (g⁻¹.mulVec wMinus) (g⁻¹.mulVec xPlus) =
        obsPlus P wMinus xPlus := by
    rw [obs_plus_apply, obs_plus_apply]
    have hmul :
        (g.transpose * P * g).mulVec (g⁻¹.mulVec wMinus) =
          g.transpose.mulVec (P.mulVec wMinus) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv g hg, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hmul, dot_mulvec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv g hg, Matrix.one_mulVec]
  exact ⟨hobs, by rw [messingObsIdeal, messingObsIdeal, hobs]⟩

/-! ### Closed ground realizations over modular rings, integers, rationals, and polynomials -/

/-- Closed ground witness: `Ideal.span {(3 : ZMod 9)}` is a square-zero ideal of `ZMod 9`. -/
theorem ground_sqzero_mod9 :
    IsSqZero (Ideal.span {(3 : ZMod 9)}) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (sqzero_zmod_prime 3).1

/-- Closed ground witness: `Ideal.span {(5 : ZMod 25)}` is a square-zero ideal of `ZMod 25`. -/
theorem ground_sqzero_mod25 :
    IsSqZero (Ideal.span {(5 : ZMod 25)}) := by
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (sqzero_zmod_prime 5).1

/-- Closed ground witness: `ZMod 9 →+* ZMod 3` is a square-zero Artin thickening. -/
theorem ground_thickening_mod9 :
    IsArtinThickening (ZMod.castHom ⟨3, rfl⟩ (ZMod 3)) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact thickening_zmod_prime 3

/-- Closed ground witness: `ZMod 25 →+* ZMod 5` is a square-zero Artin thickening. -/
theorem ground_thickening_mod25 :
    IsArtinThickening (ZMod.castHom ⟨5, rfl⟩ (ZMod 5)) := by
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact thickening_zmod_prime 5

/-- Closed ground evaluation of `hodgeForm` over `ℤ` on `Fin 2`. -/
theorem ground_form_int :
    hodgeForm (1 : Matrix (Fin 2) (Fin 2) ℤ) ![0, 1] ![4, 7] = 7 := by
  simp [hodge_form_apply, dotProduct, Fin.sum_univ_two]

/-- Closed ground evaluation of `hodgeForm` over `ℚ` for the split signature `(1, 1)`
diagonal pairing `diag(1, -1)` on `Fin 2`. -/
theorem ground_form_rat :
    hodgeForm (Matrix.diagonal ![(1 : ℚ), -1]) ![0, 1] ![3, 5] = -5 := by
  simp [hodge_form_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]

/-- Closed ground membership in the positive Hodge hyperplane `filPlus` over `ℤ`. -/
theorem ground_filplus_int :
    ![(5 : ℤ), 0] ∈ filPlus (1 : Matrix (Fin 2) (Fin 2) ℤ) ![0, 1] := by
  simp [mem_fil_plus, dotProduct, Fin.sum_univ_two]

/-- Closed ground membership in the isotropic Hodge hyperplane `filPlus` over `ℚ`. -/
theorem ground_filplus_rat :
    ![(1 : ℚ), 1] ∈ filPlus (Matrix.diagonal ![(1 : ℚ), -1]) ![1, 1] := by
  simp [mem_fil_plus, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]

/-- Closed ground membership in the negative Hodge line `filMinus` over `ℤ`. -/
theorem ground_filminus_int :
    ![(0 : ℤ), 6] ∈ filMinus ![(0 : ℤ), 1] := by
  rw [mem_fil_minus]
  refine ⟨6, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp

/-- Closed ground membership in the negative Hodge line `filMinus` over `ZMod 9`. -/
theorem ground_filminus_mod9 :
    ![(0 : ZMod 9), 3] ∈ filMinus ![(0 : ZMod 9), 1] := by
  rw [mem_fil_minus]
  refine ⟨3, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp

/-- Closed ground evaluation of the Rosati transpose functional `rosatiAdj` over `ℤ`. -/
theorem ground_rosati_int :
    rosatiAdj (1 : Matrix (Fin 2) (Fin 2) ℤ) ![2, 3] ![1, 4] = 14 := by
  simp [rosati_adj_apply, dotProduct, Fin.sum_univ_two]

/-- Closed ground evaluation of the Rosati transpose functional `rosatiAdj` over `ℚ`. -/
theorem ground_rosati_rat :
    rosatiAdj (Matrix.diagonal ![(1 : ℚ), -1]) ![2, 3] ![1, 4] = -10 := by
  simp [rosati_adj_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  norm_num

/-- Closed ground witness of `IsPolarizedHom` over `ZMod 9`. -/
theorem ground_polarized_mod9 :
    IsPolarizedHom (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![2, 3]
      (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![2, 3]) :=
  polarized_rosati_adj 1 ![2, 3]

/-- Closed ground witness of `IsPolarizedHom` over `ZMod 25`. -/
theorem ground_polarized_mod25 :
    IsPolarizedHom (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) ![4, 5]
      (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) ![4, 5]) :=
  polarized_rosati_adj 1 ![4, 5]

/-- Closed ground evaluation of `obsPlus` over `ZMod 9` producing the uniformizer `3`. -/
theorem ground_obsplus_mod9 :
    obsPlus (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ![2, 3] = 3 := by
  simp [obs_plus_apply, dotProduct, Fin.sum_univ_two]

/-- Closed ground evaluation of `obsPlus` over `Polynomial ℚ` producing the indeterminate `X`. -/
theorem ground_obsplus_poly :
    obsPlus (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, 1] ![1, Polynomial.X] =
      Polynomial.X := by
  simp [obs_plus_apply, dotProduct, Fin.sum_univ_two]

/-- Closed ground evaluation of `obsMinus` over `ZMod 9` matching `obsPlus = 3`. -/
theorem ground_obsminus_mod9 :
    obsMinus ![(0 : ZMod 9), 1]
      (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![2, 3]) = 3 := by
  simp [obs_minus_apply, rosati_adj_apply, dotProduct, Fin.sum_univ_two]

/-- Closed ground evaluation of `obsMinus` over `ZMod 25` matching `obsPlus = 5`. -/
theorem ground_obsminus_mod25 :
    obsMinus ![(0 : ZMod 25), 1]
      (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) ![4, 5]) = 5 := by
  simp [obs_minus_apply, rosati_adj_apply, dotProduct, Fin.sum_univ_two]

/-- Closed ground computation of `messingObsIdeal` over `ZMod 9` yielding `Ideal.span {3}`. -/
theorem ground_ideal_mod9 :
    messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ![2, 3] =
      Ideal.span {(3 : ZMod 9)} := by
  rw [messingObsIdeal, ground_obsplus_mod9]

/-- Closed ground computation of `messingObsIdeal` over `ZMod 25` yielding `Ideal.span {5}`. -/
theorem ground_ideal_mod25 :
    messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) ![0, 1] ![4, 5] =
      Ideal.span {(5 : ZMod 25)} := by
  have hobs : obsPlus (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) ![0, 1] ![4, 5] = 5 := by
    simp [obs_plus_apply, dotProduct, Fin.sum_univ_two]
  rw [messingObsIdeal, hobs]

/-- Closed ground computation of `messingObsIdeal` over `Polynomial ℚ` yielding
`Ideal.span {Polynomial.X}`. -/
theorem ground_ideal_poly :
    messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, 1] ![1, Polynomial.X] =
      Ideal.span {Polynomial.X} := by
  rw [messingObsIdeal, ground_obsplus_poly]

/-- Closed ground witness of `IsHodgeLift` modulo `Ideal.span {3}` over `ZMod 9`. -/
theorem ground_lift_mod9 :
    IsHodgeLift (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] (Ideal.span {(3 : ZMod 9)})
      ![2, 3] (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![2, 3]) := by
  rw [← ground_ideal_mod9]
  exact messing_univ_lift 1 ![0, 1] ![2, 3] (rosatiAdj 1 ![2, 3]) (polarized_rosati_adj 1 ![2, 3])

/-- Closed ground witness of `IsHodgeLift` modulo `Ideal.span {5}` over `ZMod 25`. -/
theorem ground_lift_mod25 :
    IsHodgeLift (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) ![0, 1] (Ideal.span {(5 : ZMod 25)})
      ![4, 5] (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) ![4, 5]) := by
  rw [← ground_ideal_mod25]
  exact messing_univ_lift 1 ![0, 1] ![4, 5] (rosatiAdj 1 ![4, 5]) (polarized_rosati_adj 1 ![4, 5])

/-- Closed ground witness of unobstructed global `IsHodgeLift` modulo `⊥` over `ℤ`. -/
theorem ground_lift_int :
    IsHodgeLift (1 : Matrix (Fin 2) (Fin 2) ℤ) ![0, 1] ⊥ ![7, 0]
      (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) ℤ) ![7, 0]) := by
  refine (unobstructed_fil_plus 1 ![0, 1] ![7, 0] (rosatiAdj 1 ![7, 0])
    (polarized_rosati_adj 1 ![7, 0])).2.1.mpr ?_
  simp [mem_fil_plus, dotProduct, Fin.sum_univ_two]

/-! ### Sharpness theorems and counterexamples when hypotheses are omitted -/

/-- Helper: the maximal ideal `Ideal.span {2, X}` in `Polynomial ℤ` is not principal. -/
private theorem two_x_nonprincipal :
    ¬ (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}).IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  have hmem2 : (2 : Polynomial ℤ) ∈ Ideal.span {g} := by
    change (2 : Polynomial ℤ) ∈ Submodule.span (Polynomial ℤ) {g}
    rw [← hg]
    exact Ideal.subset_span (by simp)
  have hmemX : (Polynomial.X : Polynomial ℤ) ∈ Ideal.span {g} := by
    change (Polynomial.X : Polynomial ℤ) ∈ Submodule.span (Polynomial ℤ) {g}
    rw [← hg]
    exact Ideal.subset_span (by simp)
  have hgmem : g ∈ Ideal.span {(2 : Polynomial ℤ), Polynomial.X} := by
    rw [hg]
    exact Submodule.subset_span rfl
  rcases Ideal.mem_span_singleton.mp hmem2 with ⟨q, hq⟩
  rcases Ideal.mem_span_singleton.mp hmemX with ⟨r, hr⟩
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_mul] at hq
    have hc0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hq
    simp at hc0
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    have hc0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hq
    simp at hc0
  have hdeg : g.natDegree = 0 := by
    have hsum : (g * q).natDegree = g.natDegree + q.natDegree :=
      Polynomial.natDegree_mul hg_ne hq_ne
    have h2deg : (2 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_ofNat 2
    rw [hq, hsum] at h2deg
    omega
  have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  set c : ℤ := g.coeff 0
  have hc_unit : c * r.coeff 1 = 1 := by
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hr
    rw [Polynomial.coeff_X_one, hgC, Polynomial.coeff_C_mul] at hcoeff
    exact hcoeff.symm
  have hc_even : 2 ∣ c := by
    have heval0 : ∀ p ∈ Ideal.span {(2 : Polynomial ℤ), Polynomial.X}, 2 ∣ p.eval 0 := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · simp
        · rw [Set.mem_singleton_iff.mp hx']
          simp
      · simp
      · intro p₁ p₂ _ _ h₁ h₂
        rw [Polynomial.eval_add]
        exact dvd_add h₁ h₂
      · intro a p₁ _ h₁
        rw [smul_eq_mul, Polynomial.eval_mul]
        exact dvd_mul_of_dvd_right h₁ (a.eval 0)
    have hge0 : 2 ∣ g.eval 0 := heval0 g hgmem
    rwa [hgC, Polynomial.eval_C] at hge0
  rcases hc_even with ⟨k, hk⟩
  have h1 : 2 * (k * r.coeff 1) = 1 := by
    linear_combination hc_unit - r.coeff 1 * hk
  omega

/-- Sharpness of Rosati polarization over `Polynomial ℤ`: without `IsPolarizedHom`, an
unpolarized pair `(xPlus, xMinus)` has universal Hodge obstruction ideal `Ideal.span {2, X}`,
which is genuinely non-principal and cannot be cut out by any single equation. -/
theorem sharp_unpolarized_obs :
    ¬ IsPolarizedHom (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ![1, 2]
        (hodgeForm (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ![0, Polynomial.X]) ∧
      (∀ J : Ideal (Polynomial ℤ),
        IsHodgeLift (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ![0, 1] J ![1, 2]
          (hodgeForm 1 ![0, Polynomial.X]) ↔
          Ideal.span {(2 : Polynomial ℤ), Polynomial.X} ≤ J) ∧
      ¬ (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}).IsPrincipal := by
  have hplus :
      obsPlus (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ![0, 1] ![1, 2] = 2 := by
    simp [obs_plus_apply, dotProduct, Fin.sum_univ_two]
  have hminus :
      obsMinus ![(0 : Polynomial ℤ), 1]
        (hodgeForm (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) ![0, Polynomial.X]) =
        Polynomial.X := by
    simp [obs_minus_apply, hodge_form_apply, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, two_x_nonprincipal⟩
  · intro hpol
    have heq := polarized_obs_eq hpol ![(0 : Polynomial ℤ), 1]
    rw [hplus, hminus] at heq
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) heq
    simp at hcoeff
  · intro J
    rw [hodge_lift_unpolarized, hplus, hminus]

/-- Sharpness of Rosati polarization over `Polynomial ℚ`: vanishing of `messingObsIdeal = ⊥`
alone does not imply `IsHodgeLift` modulo `⊥` when `IsPolarizedHom` fails. -/
theorem sharp_unpolarized_poly :
    messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, 1] ![1, 0] = ⊥ ∧
      ¬ IsPolarizedHom (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![1, 0]
          (hodgeForm (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, Polynomial.X]) ∧
      ¬ IsHodgeLift (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, 1] ⊥ ![1, 0]
          (hodgeForm (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, Polynomial.X]) := by
  have hplus0 :
      obsPlus (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, 1] ![1, 0] = 0 := by
    simp [obs_plus_apply, dotProduct, Fin.sum_univ_two]
  have hminusX :
      obsMinus ![(0 : Polynomial ℚ), 1]
        (hodgeForm (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ![0, Polynomial.X]) =
        Polynomial.X := by
    simp [obs_minus_apply, hodge_form_apply, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [messingObsIdeal, hplus0, Ideal.span_singleton_eq_bot]
  · intro hpol
    have heq := polarized_obs_eq hpol ![(0 : Polynomial ℚ), 1]
    rw [hplus0, hminusX] at heq
    exact Polynomial.X_ne_zero heq
  · intro hlift
    have hspan := (hodge_lift_unpolarized (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ))
      ![0, 1] ⊥ ![1, 0] (hodgeForm 1 ![0, Polynomial.X])).mp hlift
    rw [hplus0, hminusX] at hspan
    have hXmem : (Polynomial.X : Polynomial ℚ) ∈ (⊥ : Ideal (Polynomial ℚ)) :=
      hspan (Ideal.subset_span (by simp))
    rw [Submodule.mem_bot] at hXmem
    exact Polynomial.X_ne_zero hXmem

/-- Sharpness of vanishing obstruction over `ZMod 9 →+* ZMod 3`: an explicit polarized
mod-`3` valid special homomorphism (`![1, 3]`) has nontrivial Grothendieck–Messing
obstruction `Ideal.span {3} ≠ ⊥`, blocking Hodge lifting to `ZMod 9`. -/
theorem sharp_mod9_obs :
    IsHodgeLift (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] (Ideal.span {(3 : ZMod 9)})
        ![1, 3] (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![1, 3]) ∧
      messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ![1, 3] ≠ ⊥ ∧
      ¬ IsHodgeLift (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ⊥ ![1, 3]
          (rosatiAdj (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![1, 3]) := by
  have hobs : obsPlus (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ![1, 3] = 3 := by
    simp [obs_plus_apply, dotProduct, Fin.sum_univ_two]
  have hideal :
      messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ![1, 3] =
        Ideal.span {(3 : ZMod 9)} := by
    rw [messingObsIdeal, hobs]
  have hne : Ideal.span {(3 : ZMod 9)} ≠ ⊥ := by
    intro hbot
    have h30 : (3 : ZMod 9) = 0 := Ideal.span_singleton_eq_bot.mp hbot
    exact absurd h30 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hideal]
    exact messing_univ_lift 1 ![0, 1] ![1, 3] (rosatiAdj 1 ![1, 3]) (polarized_rosati_adj 1 ![1, 3])
  · rwa [hideal]
  · intro hlift0
    have hle := (messing_lift_iff (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ⊥ ![1, 3]
      (rosatiAdj 1 ![1, 3]) (polarized_rosati_adj 1 ![1, 3])).1.mp hlift0
    rw [hideal, le_bot_iff] at hle
    exact hne hle

/-- Sharpness of the square-zero hypothesis over `ZMod 27 →+* ZMod 3`: the reduction kernel
`Ideal.span {(3 : ZMod 27)}` satisfies `3 * 3 = 9 ≠ 0`, refuting `IsSqZero` and
`IsArtinThickening`. -/
theorem sharp_mod27_sqzero :
    RingHom.ker (ZMod.castHom ⟨9, rfl⟩ (ZMod 3)) = Ideal.span {(3 : ZMod 27)} ∧
      ¬ IsSqZero (Ideal.span {(3 : ZMod 27)}) ∧
      ¬ IsArtinThickening (ZMod.castHom ⟨9, rfl⟩ (ZMod 3)) := by
  have hker : RingHom.ker (ZMod.castHom ⟨9, rfl⟩ (ZMod 3)) = Ideal.span {(3 : ZMod 27)} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hx
      rcases ZMod.intCast_surjective x with ⟨z, rfl⟩
      have hz3 : (z : ZMod 3) = 0 := by
        simpa using hx
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hz3 with ⟨q, rfl⟩
      refine ⟨(q : ZMod 27), ?_⟩
      push_cast
      rfl
    · rintro ⟨c, rfl⟩
      rw [map_mul, map_ofNat]
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul]
  have hnot_sq : ¬ IsSqZero (Ideal.span {(3 : ZMod 27)}) := by
    intro hsq
    have h3 : (3 : ZMod 27) ∈ Ideal.span {(3 : ZMod 27)} := Ideal.subset_span rfl
    have hmul := (sqzero_iff_mul (Ideal.span {(3 : ZMod 27)})).mp hsq 3 h3 3 h3
    exact absurd hmul (by decide)
  refine ⟨hker, hnot_sq, ?_⟩
  intro hth
  have hsq' : IsSqZero (Ideal.span {(3 : ZMod 27)}) := by
    rw [← hker]
    exact hth.2
  exact hnot_sq hsq'

/-- Sharpness of signature `(n + 1, 1)` versus signature `(1, 2)` (rank-two Hodge quotient):
when `Fil¹ H⁺` has codimension `2` cut out by two forms on `Fin 3`, the joint obstruction
ideal `Ideal.span {2, X}` in `Polynomial ℤ` is non-principal and over `ℚ` no single linear
form cuts out the codimension-two filtration. -/
theorem sharp_rank2_nonprincipal :
    ¬ (Ideal.span
        {hodgeForm (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℤ)) ![0, 1, 0]
            ![1, 2, Polynomial.X],
          hodgeForm (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℤ)) ![0, 0, 1]
            ![1, 2, Polynomial.X]}).IsPrincipal ∧
      ¬ ∃ lam : (Fin 3 → ℚ) →ₗ[ℚ] ℚ,
        LinearMap.ker lam =
          filPlus (1 : Matrix (Fin 3) (Fin 3) ℚ) ![0, 1, 0] ⊓
            filPlus (1 : Matrix (Fin 3) (Fin 3) ℚ) ![0, 0, 1] := by
  have hf1 :
      hodgeForm (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℤ)) ![0, 1, 0]
        ![1, 2, Polynomial.X] = 2 := by
    simp [hodge_form_apply, dotProduct, Fin.sum_univ_three]
  have hf2 :
      hodgeForm (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℤ)) ![0, 0, 1]
        ![1, 2, Polynomial.X] = Polynomial.X := by
    simp [hodge_form_apply, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · rw [hf1, hf2]
    exact two_x_nonprincipal
  · rintro ⟨lam, hker⟩
    set a : ℚ := lam ![(0 : ℚ), 1, 0]
    set b : ℚ := lam ![(0 : ℚ), 0, 1]
    by_cases ha : a = 0
    · have hmem : ![(0 : ℚ), 1, 0] ∈ LinearMap.ker lam := ha
      rw [hker] at hmem
      have h10 : dotProduct ((1 : Matrix (Fin 3) (Fin 3) ℚ).mulVec ![0, 1, 0]) ![0, 1, 0] = 0 :=
        hmem.1
      simp [dotProduct, Fin.sum_univ_three] at h10
    · let v : Fin 3 → ℚ := ![0, b, -a]
      have hv_eq : v = b • ![(0 : ℚ), 1, 0] - a • ![(0 : ℚ), 0, 1] := by
        ext i
        fin_cases i
        · simp [v]
        · simp [v]
        · simp [v]
      have hv_ker : v ∈ LinearMap.ker lam := by
        change lam v = 0
        rw [hv_eq, map_sub, map_smul, map_smul]
        change b * a - a * b = 0
        ring
      rw [hker] at hv_ker
      have hv2 : dotProduct ((1 : Matrix (Fin 3) (Fin 3) ℚ).mulVec ![0, 0, 1]) v = 0 :=
        hv_ker.2
      have hva : -a = 0 := by
        simpa [v, dotProduct, Fin.sum_univ_three] using hv2
      exact ha (neg_eq_zero.mp hva)

/-- Sharpness of pairing nondegeneracy `IsUnit P.det`: for the degenerate matrix
`P = diag(1, 0)` over `ℚ`, the nonzero generator `wMinus = ![0, 1]` induces `hodgeForm = 0`
and `filPlus = ⊤`, and `rosatiAdj P` fails to be injective. -/
theorem sharp_degenerate_pairing :
    (Matrix.diagonal ![(1 : ℚ), 0]).det = 0 ∧
      hodgeForm (Matrix.diagonal ![(1 : ℚ), 0]) ![0, 1] = 0 ∧
      filPlus (Matrix.diagonal ![(1 : ℚ), 0]) ![0, 1] = ⊤ ∧
      ¬ Function.Injective (rosatiAdj (Matrix.diagonal ![(1 : ℚ), 0])) := by
  set P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![(1 : ℚ), 0]
  have hdet0 : P.det = 0 := by
    simp [P, Matrix.det_diagonal, Fin.prod_univ_two]
  have hform0 : hodgeForm P ![0, 1] = 0 := by
    ext v
    simp [P, hodge_form_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hfil_top : filPlus P ![0, 1] = ⊤ := by
    rw [filPlus, hform0, LinearMap.ker_zero]
  refine ⟨hdet0, hform0, hfil_top, ?_⟩
  intro hinj
  have hros0 : rosatiAdj P ![(0 : ℚ), 1] = rosatiAdj P 0 := by
    ext w
    simp [P, rosati_adj_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have heq := hinj hros0
  have h1 : (![(0 : ℚ), 1] : Fin 2 → ℚ) 1 = (0 : Fin 2 → ℚ) 1 := congrFun heq 1
  norm_num at h1

/-- Sharpness of the unit hypothesis in `obs_ideal_unit`: scaling `wMinus` by the non-unit
`(3 : ZMod 9)` collapses `messingObsIdeal` from `Ideal.span {3}` to `⊥`. -/
theorem sharp_nonunit_scale :
    ¬ IsUnit (3 : ZMod 9) ∧
      messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ((3 : ZMod 9) • ![0, 1]) ![1, 3] =
        ⊥ ∧
      messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ((3 : ZMod 9) • ![0, 1]) ![1, 3] ≠
        messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ![0, 1] ![1, 3] := by
  have hnu : ¬ IsUnit (3 : ZMod 9) := by
    rintro ⟨u, hu⟩
    have hmul : ((u : ZMod 9) * (↑u⁻¹ : ZMod 9)) * 3 = 3 := by
      rw [Units.mul_inv, one_mul]
    have h0 : (0 : ZMod 9) = 3 := by
      calc
        (0 : ZMod 9) = (9 : ZMod 9) * (↑u⁻¹ : ZMod 9) := by
          have h9 : (9 : ZMod 9) = 0 := by decide
          rw [h9, zero_mul]
        _ = ((3 : ZMod 9) * 3) * (↑u⁻¹ : ZMod 9) := by norm_num
        _ = ((u : ZMod 9) * (↑u⁻¹ : ZMod 9)) * 3 := by
          rw [hu]
          ring
        _ = 3 := hmul
    exact absurd h0 (by decide)
  have hscaled0 :
      obsPlus (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ((3 : ZMod 9) • ![0, 1]) ![1, 3] = 0 := by
    have hval :
        obsPlus (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ((3 : ZMod 9) • ![0, 1]) ![1, 3] =
          (3 : ZMod 9) * 3 := by
      simp [obs_plus_apply, dotProduct, Fin.sum_univ_two]
    rw [hval]
    decide
  have hbot :
      messingObsIdeal (1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) ((3 : ZMod 9) • ![0, 1]) ![1, 3] =
        ⊥ := by
    rw [messingObsIdeal, hscaled0, Ideal.span_singleton_eq_bot]
  refine ⟨hnu, hbot, ?_⟩
  rw [hbot]
  exact (sharp_mod9_obs.2.1).symm

end AlgebraicGeometry.ArakelovGeometry.MessingSingleObs
