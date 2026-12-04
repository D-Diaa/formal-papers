module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Span
public import PaperLib.NumberTheory.AlgebraicKTheory.HurwitzBernoulliCongruence
public import TauCeti.Data.ZMod.Units

/-!
# Higher-Weight Twisted Hurwitz–Stickelberger Group-Ring Elements and $L$-Values

Building on `PaperLib.NumberTheory.AlgebraicKTheory.HurwitzBernoulliCongruence`, this module
constructs higher-weight rational, $p$-adic, and global integral Stickelberger group-ring elements
$\Theta_{m - 1}(f, \alpha, c)$ for finite abelian Galois extensions, proves their Euler-factor
compatibility across conductor divisibility $f \mid f'$, establishes $p$-adic invertibility of
higher Euler factors ($m \ge 2$), and develops finite-level Dirichlet character $L$-evaluations and
parity vanishing:

* J. Coates and W. Sinnott (1974), *An analogue of Stickelberger's theorem for the higher
  K-groups*, *Inventiones Mathematicae* **24**, 149–161 (§1–§2).
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften **323**, Springer, Ch. XI.

## Blueprint Alignment (`TwistedHurwitzElement.tex`)

1. **Abelian Artin Conductors and Stickelberger Elements (`subsec:the-twisted-elements`)**:
   `Stickelberger.AbelianArtinConductor` (`def:the-stickelberger-elements`) with three concrete
   `0`-axiom producers (`cyclotomicArtinConductor`, `trivialArtinConductor`,
   `quadraticModFourConductor`), `Stickelberger.rawStickelberger`,
   `Stickelberger.regularizerFactor`, `Stickelberger.twistedStickelbergerQ`, coefficient expansion
   `Stickelberger.twistedStickelbergerQ_eq_sum_regHurwitzDiff`, and Galois functoriality
   `Stickelberger.mapDomain_twistedStickelbergerQ` (`prop:the-twisted-expansion`).
2. **Integral $p$-adic and Global Group-Ring Lifts (`subsec:the-integral-lifts`)**:
   `Stickelberger.twistedStickelbergerPadic` in $\mathbb{Z}_p[G]$, mod-$p^n$ Coates–Sinnott
   group-ring congruence `Stickelberger.mapModPow_twistedStickelbergerPadic_eq_twist_weight_one`,
   global integral lift `Stickelberger.twistedStickelbergerInt` in $\mathbb{Z}[G]$, and local-global
   compatibility `Stickelberger.mapCoeff_padicInt_twistedStickelbergerInt`
   (`thm:the-integral-lifts`).
3. **Conductor Compatibility, $L$-Values, Parity, and Ideals (`subsec:the-conductor-lvalues`)**:
   `Stickelberger.rawStickelberger_of_dvd`, `Stickelberger.twistedStickelbergerQ_of_dvd`,
   `Stickelberger.twistedStickelbergerPadic_mul_prime_pow`, higher Euler-factor invertibility
   `Stickelberger.isUnit_one_sub_prime_pow_single_padicInt` and
   `Stickelberger.isUnit_eulerFactor_padicInt`, character $L$-values `Stickelberger.dirichletLValue`
   and `Stickelberger.charEval_twistedStickelbergerQ`, parity vanishing
   `Stickelberger.charEval_twistedStickelbergerQ_eq_zero_of_parity_mismatch`, Stickelberger ideals
   `Stickelberger.higherStickelbergerIdealInt` and `Stickelberger.higherStickelbergerIdealPadic`
   (`thm:the-conductor-and-characters`), and concrete evaluations/sharpness
   (`prop:the-evaluations-and-sharpness`).
-/

@[expose] public noncomputable section

open scoped BigOperators Padic

namespace Stickelberger

/-! ### 1. Abelian Artin Conductors and Raw / Twisted Stickelberger Elements -/

section ArtinAndTwistedElements

/-- Conductor-level Artin reciprocity data for a finite abelian extension $F/\mathbb{Q}$ of
conductor dividing $f$, presented as a surjective homomorphism
$\alpha : (\mathbb{Z}/f\mathbb{Z})^\times \twoheadrightarrow G$. -/
structure AbelianArtinConductor (f : ℕ) (G : Type*) [CommGroup G] where
  /-- Reciprocity homomorphism $(\mathbb{Z}/f\mathbb{Z})^\times \to G$. -/
  artinMap : (ZMod f)ˣ →* G
  /-- Galois surjectivity of the reciprocity map. -/
  artinMap_surjective : Function.Surjective artinMap

/-- Complex conjugation $j_\alpha = \alpha(-1) \in G$ attached to `AbelianArtinConductor`. -/
def AbelianArtinConductor.complexConj {f : ℕ} {G : Type*} [CommGroup G]
    (C : AbelianArtinConductor f G) : G :=
  C.artinMap (-1)

/-- Definitional unfolding of `AbelianArtinConductor.complexConj`. -/
@[scoped simp]
theorem AbelianArtinConductor.complexConj_def {f : ℕ} {G : Type*} [CommGroup G]
    (C : AbelianArtinConductor f G) :
    C.complexConj = C.artinMap (-1) :=
  rfl

/-- Complex conjugation has order dividing $2$: $j_\alpha^2 = 1$. -/
theorem AbelianArtinConductor.complexConj_sq {f : ℕ} {G : Type*} [CommGroup G]
    (C : AbelianArtinConductor f G) :
    C.complexConj ^ 2 = 1 := by
  rw [AbelianArtinConductor.complexConj, ← map_pow, neg_one_sq, map_one]

/-- Concrete `0`-axiom producer 1: full cyclotomic Artin conductor for
$\mathbb{Q}(\mu_f)/\mathbb{Q}$. -/
def cyclotomicArtinConductor (f : ℕ) : AbelianArtinConductor f (ZMod f)ˣ where
  artinMap := MonoidHom.id (ZMod f)ˣ
  artinMap_surjective := Function.surjective_id

/-- Concrete `0`-axiom producer 2: trivial base-field Artin conductor for
$\mathbb{Q}/\mathbb{Q}$. -/
def trivialArtinConductor (f : ℕ) : AbelianArtinConductor f (Multiplicative (ZMod 1)) where
  artinMap :=
    { toFun := fun _ ↦ 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  artinMap_surjective := fun g ↦ ⟨1, Subsingleton.elim _ g⟩

/-- Order-$2$ reciprocity homomorphism $(\mathbb{Z}/4\mathbb{Z})^\times \to C_2$ for
$\mathbb{Q}(i)/\mathbb{Q}$. -/
def modFourQuadraticHom : (ZMod 4)ˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (((u : ZMod 4).val / 2 : ℕ) : ZMod 2)
  map_one' := by decide
  map_mul' := by decide

/-- Concrete `0`-axiom producer 3: imaginary-quadratic Artin conductor of level $4$ for
$\mathbb{Q}(i)/\mathbb{Q}$. -/
def quadraticModFourConductor : AbelianArtinConductor 4 (Multiplicative (ZMod 2)) where
  artinMap := modFourQuadraticHom
  artinMap_surjective := by decide

/-- Complex conjugation on $\mathbb{Q}(i)/\mathbb{Q}$ is nontrivial. -/
theorem quadraticModFourConductor_complexConj_ne_one :
    quadraticModFourConductor.complexConj ≠ 1 := by
  decide

/-- Coefficient-change ring homomorphism `MonoidAlgebra R G →+* MonoidAlgebra S G`. -/
def mapCoeffRingHom {R S G : Type*} [CommSemiring R] [CommSemiring S] [CommMonoid G]
    (φ : R →+* S) : MonoidAlgebra R G →+* MonoidAlgebra S G :=
  MonoidAlgebra.liftNCRingHom (MonoidAlgebra.singleOneRingHom.comp φ) (MonoidAlgebra.of S G)
    (fun _ _ ↦ Commute.all _ _)

/-- Action of `mapCoeffRingHom` on `MonoidAlgebra.single`. -/
@[scoped simp]
theorem mapCoeffRingHom_single {R S G : Type*} [CommSemiring R] [CommSemiring S] [CommMonoid G]
    (φ : R →+* S) (g : G) (r : R) :
    mapCoeffRingHom φ (MonoidAlgebra.single g r) = MonoidAlgebra.single g (φ r) := by
  simp [mapCoeffRingHom, MonoidAlgebra.liftNCRingHom_single]

/-- Composition law for `mapCoeffRingHom`. -/
theorem mapCoeffRingHom_comp {R S T G : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [CommMonoid G] (ψ : S →+* T) (φ : R →+* S) :
    (mapCoeffRingHom ψ).comp (mapCoeffRingHom (G := G) φ) = mapCoeffRingHom (ψ.comp φ) := by
  apply RingHom.ext
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r => simp [mapCoeffRingHom_single]

/-- Coefficient lookup under `mapCoeffRingHom`: `(mapCoeffRingHom φ x).coeff g = φ (x.coeff g)`. -/
theorem mapCoeffRingHom_apply_coeff {R S G : Type*} [CommSemiring R] [CommSemiring S]
    [CommMonoid G] (φ : R →+* S) (x : MonoidAlgebra R G) (g : G) :
    (mapCoeffRingHom φ x).coeff g = φ (x.coeff g) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single k r =>
    rw [mapCoeffRingHom_single]
    by_cases hkg : k = g
    · subst hkg
      simp
    · rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (Ne.symm hkg), Finsupp.single_eq_of_ne (Ne.symm hkg), map_zero]

/-- Raw rational Stickelberger element $\theta_{m - 1}(f, \alpha) \in \mathbb{Q}[G]$. -/
def rawStickelberger (m f : ℕ) [NeZero f] {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) : MonoidAlgebra ℚ G :=
  ∑ u : (ZMod f)ˣ, MonoidAlgebra.single (α u)⁻¹ (partialHurwitzZeta m f (u : ZMod f))

/-- Definitional expansion of `Stickelberger.rawStickelberger`. -/
@[scoped simp]
theorem rawStickelberger_def (m f : ℕ) [NeZero f] {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) :
    rawStickelberger m f α =
      ∑ u : (ZMod f)ˣ, MonoidAlgebra.single (α u)⁻¹ (partialHurwitzZeta m f (u : ZMod f)) :=
  rfl

/-- Deligne–Ribet / Coates–Sinnott regularizing factor $1 - c^m [\alpha(c)^{-1}] \in R[G]$ for
$\gcd(c, f) = 1$. -/
def regularizerFactor (R : Type*) [CommRing R] (m : ℕ) {f : ℕ} {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (c : ℕ) (hc : c.Coprime f) : MonoidAlgebra R G :=
  1 - ((c : R) ^ m) • MonoidAlgebra.single (α (ZMod.unitOfCoprime c hc))⁻¹ 1

/-- Definitional expansion of `Stickelberger.regularizerFactor`. -/
@[scoped simp]
theorem regularizerFactor_def (R : Type*) [CommRing R] (m : ℕ) {f : ℕ} {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (c : ℕ) (hc : c.Coprime f) :
    regularizerFactor R m α c hc =
      1 - ((c : R) ^ m) • MonoidAlgebra.single (α (ZMod.unitOfCoprime c hc))⁻¹ 1 :=
  rfl

/-- Twisted rational Stickelberger element $\Theta_{m - 1}(f, \alpha, c) \in \mathbb{Q}[G]$. -/
def twistedStickelbergerQ (m f : ℕ) [NeZero f] {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (c : ℕ) (hc : c.Coprime f) : MonoidAlgebra ℚ G :=
  regularizerFactor ℚ m α c hc * rawStickelberger m f α

/-- Definitional expansion of `Stickelberger.twistedStickelbergerQ`. -/
@[scoped simp]
theorem twistedStickelbergerQ_def (m f : ℕ) [NeZero f] {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (c : ℕ) (hc : c.Coprime f) :
    twistedStickelbergerQ m f α c hc =
      regularizerFactor ℚ m α c hc * rawStickelberger m f α :=
  rfl

/-- Explicit group-ring coefficient expansion of `twistedStickelbergerQ` in terms of
`regHurwitzDiff`. -/
theorem twistedStickelbergerQ_eq_sum_regHurwitzDiff (m f : ℕ) [NeZero f] {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (c : ℕ) (hc : c.Coprime f) :
    twistedStickelbergerQ m f α c hc =
      ∑ u : (ZMod f)ˣ, MonoidAlgebra.single (α u)⁻¹ (regHurwitzDiff m f c (u : ZMod f)) := by
  let uc : (ZMod f)ˣ := ZMod.unitOfCoprime c hc
  have hinv_c : Ring.inverse (c : ZMod f) = ((uc⁻¹ : (ZMod f)ˣ) : ZMod f) := by
    rw [← ZMod.coe_unitOfCoprime c hc, Ring.inverse_unit]
  rw [twistedStickelbergerQ, regularizerFactor, sub_mul, one_mul, rawStickelberger]
  have hshift :
      (((c : ℚ) ^ m) • MonoidAlgebra.single (α uc)⁻¹ (1 : ℚ)) *
          ∑ v : (ZMod f)ˣ, MonoidAlgebra.single (α v)⁻¹ (partialHurwitzZeta m f (v : ZMod f)) =
        ∑ u : (ZMod f)ˣ,
          MonoidAlgebra.single (α u)⁻¹
            ((c : ℚ) ^ m * partialHurwitzZeta m f (Ring.inverse (c : ZMod f) * (u : ZMod f))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v _ ↦ uc * v)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun u _ ↦ ⟨uc⁻¹ * u, Finset.mem_univ _, mul_inv_cancel_left uc u⟩) ?_
    intro v _
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.single_mul_single]
    have hgrp : (α uc)⁻¹ * (α v)⁻¹ = (α (uc * v))⁻¹ := by
      rw [map_mul, mul_inv_rev, mul_comm]
    rw [hgrp, hinv_c, Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  rw [hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← MonoidAlgebra.single_sub, regHurwitzDiff_def]

/-- Functorial pushforward of `rawStickelberger` along a group homomorphism $\beta : G \to H$. -/
theorem mapDomain_rawStickelberger (m f : ℕ) [NeZero f] {G H : Type*} [CommGroup G] [CommGroup H]
    (α : (ZMod f)ˣ →* G) (β : G →* H) :
    MonoidAlgebra.mapDomainRingHom ℚ β (rawStickelberger m f α) =
      rawStickelberger m f (β.comp α) := by
  rw [rawStickelberger, map_sum, rawStickelberger]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidHom.comp_apply, map_inv]

/-- Functorial pushforward of `twistedStickelbergerQ` along $\beta : G \to H$. -/
theorem mapDomain_twistedStickelbergerQ (m f : ℕ) [NeZero f] {G H : Type*} [CommGroup G]
    [CommGroup H] (α : (ZMod f)ˣ →* G) (β : G →* H) (c : ℕ) (hc : c.Coprime f) :
    MonoidAlgebra.mapDomainRingHom ℚ β (twistedStickelbergerQ m f α c hc) =
      twistedStickelbergerQ m f (β.comp α) c hc := by
  rw [twistedStickelbergerQ_eq_sum_regHurwitzDiff, map_sum,
    twistedStickelbergerQ_eq_sum_regHurwitzDiff]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidHom.comp_apply, map_inv]

end ArtinAndTwistedElements

/-! ### 2. Integral $p$-adic and Global Group-Ring Lifts -/

section IntegralGroupRingLifts

/-- Integral $p$-adic Stickelberger element $\Theta_{m - 1, p}(f, \alpha, c) \in \mathbb{Z}_p[G]$
for $\gcd(c, f p) = 1$. -/
def twistedStickelbergerPadic (p : ℕ) [Fact p.Prime] {m f : ℕ} [NeZero f]
    (hm : 1 ≤ m) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ} (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) : MonoidAlgebra ℤ_[p] G :=
  ∑ u : (ZMod f)ˣ,
    MonoidAlgebra.single (α u)⁻¹
      (Padic.lift (regHurwitzDiff m f c (u : ZMod f) : ℚ_[p])
        (norm_regHurwitzDiff_le_one hm hc_pos hc (u : ZMod f)))

/-- Definitional expansion of `Stickelberger.twistedStickelbergerPadic`. -/
@[scoped simp]
theorem twistedStickelbergerPadic_def (p : ℕ) [Fact p.Prime] {m f : ℕ} [NeZero f]
    (hm : 1 ≤ m) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ} (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) :
    twistedStickelbergerPadic p hm α hc_pos hc =
      ∑ u : (ZMod f)ˣ,
        MonoidAlgebra.single (α u)⁻¹
          (Padic.lift (regHurwitzDiff m f c (u : ZMod f) : ℚ_[p])
            (norm_regHurwitzDiff_le_one hm hc_pos hc (u : ZMod f))) :=
  rfl

/-- Embedding `twistedStickelbergerPadic` into $\mathbb{Q}_p[G]$ recovers
`twistedStickelbergerQ`. -/
theorem coe_twistedStickelbergerPadic (p : ℕ) [Fact p.Prime] {m f : ℕ} [NeZero f]
    (hm : 1 ≤ m) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ} (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) :
    mapCoeffRingHom (PadicInt.Coe.ringHom (p := p))
        (twistedStickelbergerPadic p hm α hc_pos hc) =
      mapCoeffRingHom (Rat.castHom ℚ_[p])
        (twistedStickelbergerQ m f α c (Nat.coprime_mul_iff_right.mp hc).1) := by
  rw [twistedStickelbergerPadic, twistedStickelbergerQ_eq_sum_regHurwitzDiff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mapCoeffRingHom_single, mapCoeffRingHom_single]
  rfl

/-- Modulo-$p^n$ group-ring congruence ($p \neq 2$): reducing `twistedStickelbergerPadic` at level
$f p^n$ modulo $p^n$ equals the $(m - 1)$-cyclotomic-twisted weight-$1$ Stickelberger element. -/
theorem mapModPow_twistedStickelbergerPadic_eq_twist_weight_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {m f n : ℕ} [NeZero f] (hm : 1 ≤ m) (hn : 1 ≤ n)
    {G : Type*} [CommGroup G] (α_n : (ZMod (f * p ^ n))ˣ →* G) {c : ℕ} (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) :
    mapCoeffRingHom (PadicInt.toZModPow n)
        (twistedStickelbergerPadic p hm α_n hc_pos (coprime_mul_pow_mul_prime n hc)) =
      ∑ u : (ZMod (f * p ^ n))ˣ,
        MonoidAlgebra.single (α_n u)⁻¹
          (((u : ZMod (f * p ^ n)).val : ZMod (p ^ n)) ^ (m - 1) *
            PadicInt.toZModPow n
              (Padic.lift (regHurwitzDiff 1 (f * p ^ n) c (u : ZMod (f * p ^ n)) : ℚ_[p])
                (norm_regHurwitzDiff_le_one (le_refl 1) hc_pos
                  (coprime_mul_pow_mul_prime n hc) (u : ZMod (f * p ^ n))))) := by
  rw [twistedStickelbergerPadic, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mapCoeffRingHom_single,
    toZModPow_lift_regHurwitzDiff_eq hp2 hm hn hc_pos hc (u : ZMod (f * p ^ n))]

/-- Global integral Stickelberger element $\Theta_{m - 1}^{\mathbb{Z}}(f, \alpha, c) \in
\mathbb{Z}[G]$. -/
def twistedStickelbergerInt (m f : ℕ) [NeZero f] {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (c : ℕ) : MonoidAlgebra ℤ G :=
  ∑ u : (ZMod f)ˣ, MonoidAlgebra.single (α u)⁻¹ (regHurwitzDiff m f c (u : ZMod f)).num

/-- **Global $\mathbb{Z}[G]$-Integrality**: whenever $\gcd(c, D_{m, f}) = 1$,
`twistedStickelbergerInt` maps to `twistedStickelbergerQ` in $\mathbb{Q}[G]$. -/
theorem mapCoeff_intCast_twistedStickelbergerInt {m f : ℕ} [NeZero f] (hm : 1 ≤ m)
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ}
    (hc : c.Coprime (bernoulliConductorDenom m f)) :
    mapCoeffRingHom (Int.castRingHom ℚ) (twistedStickelbergerInt m f α c) =
      twistedStickelbergerQ m f α c
        (hc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left f m) _)) := by
  rw [twistedStickelbergerInt, twistedStickelbergerQ_eq_sum_regHurwitzDiff, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mapCoeffRingHom_single]
  congr 1
  exact Rat.intCast_num_of_den_eq_one (den_regHurwitzDiff_eq_one hm hc (u : ZMod f))

/-- Existential $\mathbb{Z}[G]$-integrality witness: whenever $\gcd(c, D_{m, f}) = 1$, there exists
$\Theta_{\mathrm{int}} \in \mathbb{Z}[G]$ mapping to $\Theta_{m - 1}(f, \alpha, c) \in
\mathbb{Q}[G]$. -/
theorem exists_int_groupRing_eq_twistedStickelbergerQ {m f : ℕ} [NeZero f] (hm : 1 ≤ m)
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ}
    (hc : c.Coprime (bernoulliConductorDenom m f)) :
    ∃ Θ_int : MonoidAlgebra ℤ G,
      mapCoeffRingHom (Int.castRingHom ℚ) Θ_int =
        twistedStickelbergerQ m f α c
          (hc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left f m) _)) :=
  ⟨twistedStickelbergerInt m f α c, mapCoeff_intCast_twistedStickelbergerInt hm α hc⟩

/-- Compatibility of `twistedStickelbergerInt` and `twistedStickelbergerPadic` under
$\mathbb{Z}[G] \to \mathbb{Z}_p[G]$. -/
theorem mapCoeff_padicInt_twistedStickelbergerInt (p : ℕ) [Fact p.Prime] {m f : ℕ} [NeZero f]
    (hm : 1 ≤ m) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ}
    (hc : c.Coprime (p * bernoulliConductorDenom m f)) :
    mapCoeffRingHom (Int.castRingHom ℤ_[p]) (twistedStickelbergerInt m f α c) =
      twistedStickelbergerPadic p hm α
        (by
          rcases eq_or_ne c 0 with rfl | hc0
          · rw [Nat.coprime_zero_left] at hc
            have hD := one_lt_bernoulliConductorDenom (f := f) hm
            have hp1 : 1 ≤ p := ( ‹Fact p.Prime›.out ).pos
            nlinarith
          · exact Nat.pos_of_ne_zero hc0)
        (Nat.coprime_mul_iff_right.mpr
          ⟨(Nat.coprime_mul_iff_right.mp hc).2.coprime_dvd_right
              (dvd_mul_of_dvd_left (dvd_mul_left f m) _),
           (Nat.coprime_mul_iff_right.mp hc).1⟩) := by
  obtain ⟨_, hcD⟩ := Nat.coprime_mul_iff_right.mp hc
  rw [twistedStickelbergerInt, twistedStickelbergerPadic, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mapCoeffRingHom_single]
  congr 1
  apply Subtype.ext
  change (((regHurwitzDiff m f c (u : ZMod f)).num : ℤ) : ℚ_[p]) =
    (regHurwitzDiff m f c (u : ZMod f) : ℚ_[p])
  exact_mod_cast Rat.intCast_num_of_den_eq_one (den_regHurwitzDiff_eq_one hm hcD (u : ZMod f))

end IntegralGroupRingLifts

/-! ### 3. Conductor Compatibility, Character $L$-Values, Parity, and Ideals -/

section ConductorAndCharacters

/-- Single-prime Euler factor $1 - \ell^{m - 1} [\alpha(\ell)^{-1}] \in R[G]$ for
$\gcd(\ell, f) = 1$. -/
def eulerFactor (R : Type*) [CommRing R] (m : ℕ) {f : ℕ} {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (ℓ : ℕ) (hℓ : ℓ.Coprime f) : MonoidAlgebra R G :=
  1 - ((ℓ : R) ^ (m - 1)) • MonoidAlgebra.single (α (ZMod.unitOfCoprime ℓ hℓ))⁻¹ 1

/-- Definitional expansion of `Stickelberger.eulerFactor`. -/
@[scoped simp]
theorem eulerFactor_def (R : Type*) [CommRing R] (m : ℕ) {f : ℕ} {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) (ℓ : ℕ) (hℓ : ℓ.Coprime f) :
    eulerFactor R m α ℓ hℓ =
      1 - ((ℓ : R) ^ (m - 1)) • MonoidAlgebra.single (α (ZMod.unitOfCoprime ℓ hℓ))⁻¹ 1 :=
  rfl

private lemma single_finset_sum {ι R G : Type*} [Semiring R]
    (s : Finset ι) (g : G) (f : ι → R) :
    MonoidAlgebra.single g (∑ i ∈ s, f i) = ∑ i ∈ s, MonoidAlgebra.single g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MonoidAlgebra.single_add, ih, Finset.sum_insert ha]

private lemma rawStickelberger_fiber_partition (m f ℓ : ℕ) [NeZero f] [NeZero ℓ]
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    rawStickelberger m (f * ℓ) (α.comp (ZMod.unitsMap (dvd_mul_right f ℓ))) =
      ∑ u : (ZMod f)ˣ,
        MonoidAlgebra.single (α u)⁻¹
          (∑ v ∈ Finset.univ.filter (fun v : (ZMod (f * ℓ))ˣ ↦
              ZMod.unitsMap (dvd_mul_right f ℓ) v = u),
            partialHurwitzZeta m (f * ℓ) (v : ZMod (f * ℓ))) := by
  have hpart_sum : ∀ g : (ZMod (f * ℓ))ˣ → MonoidAlgebra ℚ G,
      ∑ v : (ZMod (f * ℓ))ˣ, g v =
        ∑ u : (ZMod f)ˣ,
          ∑ v ∈ Finset.univ.filter (fun v : (ZMod (f * ℓ))ˣ ↦
              ZMod.unitsMap (dvd_mul_right f ℓ) v = u), g v := by
    intro g
    symm
    rw [← Finset.sum_biUnion (fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂))]
    congr 1
    ext v
    simp
  rw [rawStickelberger, hpart_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [single_finset_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_filter] at hv
  rw [MonoidHom.comp_apply, hv.2]

private lemma coprime_of_castHom_eq_unit {f ℓ : ℕ} [NeZero f] [NeZero ℓ] {b : ZMod (f * ℓ)}
    {u : (ZMod f)ˣ} (hb : ZMod.castHom (dvd_mul_right f ℓ) (ZMod f) b = (u : ZMod f)) :
    b.val.Coprime f := by
  have hcast : ((b.val : ℕ) : ZMod f) = (u : ZMod f) := by
    calc
      ((b.val : ℕ) : ZMod f)
        = ZMod.castHom (dvd_mul_right f ℓ) (ZMod f) ((b.val : ℕ) : ZMod (f * ℓ)) :=
          (map_natCast _ b.val).symm
      _ = ZMod.castHom (dvd_mul_right f ℓ) (ZMod f) b := by rw [ZMod.natCast_zmod_val]
      _ = (u : ZMod f) := hb
  have hu_cop : (u : ZMod f).val.Coprime f := ZMod.val_coe_unit_coprime u
  rw [← hcast, ZMod.val_natCast (n := f) b.val] at hu_cop
  refine Nat.coprime_of_dvd' fun p _ hpb hpf ↦ ?_
  have hp_mod : p ∣ b.val % f := (Nat.dvd_mod_iff hpf).mpr hpb
  have hp1 : p ∣ Nat.gcd (b.val % f) f := Nat.dvd_gcd hp_mod hpf
  rw [hu_cop] at hp1
  exact hp1

/-- Conductor compatibility when $d \mid f$: multiplying $f$ by $d$ introduces no Euler factor. -/
theorem rawStickelberger_mul_of_dvd (m f : ℕ) [NeZero f] {d : ℕ} [NeZero d]
    (hdvd : d ∣ f) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    rawStickelberger m (f * d) (α.comp (ZMod.unitsMap (dvd_mul_right f d))) =
      rawStickelberger m f α := by
  rw [rawStickelberger_fiber_partition m f d α, rawStickelberger]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [← sum_partialHurwitzZeta_fiber_right m f d (u : ZMod f)]
  refine Finset.sum_bij (fun v _ ↦ (v : ZMod (f * d))) ?_ (fun _ _ _ _ h ↦ Units.ext h) ?_
    (fun _ _ ↦ rfl)
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [ZMod.unitsMap_def] using congrArg Units.val hv.2
  · intro b hb
    rw [Finset.mem_filter] at hb
    have hbf := coprime_of_castHom_eq_unit hb.2
    have hb_cop : b.val.Coprime (f * d) :=
      Nat.coprime_mul_iff_right.mpr ⟨hbf, hbf.coprime_dvd_right hdvd⟩
    let v : (ZMod (f * d))ˣ := ZMod.unitOfCoprime b.val hb_cop
    have hv_coe : (v : ZMod (f * d)) = b := by
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv_coe⟩
    apply Units.ext
    simpa [ZMod.unitsMap_def, hv_coe] using hb.2

/-- Prime-step conductor compatibility when $\ell \nmid f$: multiplies by
$1 - \ell^{m - 1} [\alpha(\ell)^{-1}]$. -/
theorem rawStickelberger_mul_prime_of_not_dvd (m f : ℕ) [NeZero f] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    rawStickelberger m (f * ℓ) (α.comp (ZMod.unitsMap (dvd_mul_right f ℓ))) =
      eulerFactor ℚ m α ℓ (hℓ.coprime_iff_not_dvd.mpr hndvd) * rawStickelberger m f α := by
  have hcop : ℓ.Coprime f := hℓ.coprime_iff_not_dvd.mpr hndvd
  let uℓ : (ZMod f)ˣ := ZMod.unitOfCoprime ℓ hcop
  have huℓ_coe : (uℓ : ZMod f) = (ℓ : ZMod f) := ZMod.coe_unitOfCoprime ℓ hcop
  rw [rawStickelberger_fiber_partition m f ℓ α]
  have hfiber : ∀ u : (ZMod f)ˣ,
      ∑ v ∈ Finset.univ.filter (fun v : (ZMod (f * ℓ))ˣ ↦
          ZMod.unitsMap (dvd_mul_right f ℓ) v = u),
        partialHurwitzZeta m (f * ℓ) (v : ZMod (f * ℓ)) =
      partialHurwitzZeta m f (u : ZMod f) -
        (ℓ : ℚ) ^ (m - 1) * partialHurwitzZeta m f ((uℓ⁻¹ * u : (ZMod f)ˣ) : ZMod f) := by
    intro u
    let d : (ZMod f)ˣ := uℓ⁻¹ * u
    let b₀ : ZMod (f * ℓ) := ((ℓ * (d : ZMod f).val : ℕ) : ZMod (f * ℓ))
    have hb₀_lt : ℓ * (d : ZMod f).val < f * ℓ := by
      rw [mul_comm f ℓ]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (d : ZMod f)) hℓ.pos
    have hb₀_val : b₀.val = ℓ * (d : ZMod f).val := ZMod.val_natCast_of_lt hb₀_lt
    have hb₀_cast : ZMod.castHom (dvd_mul_right f ℓ) (ZMod f) b₀ = (u : ZMod f) := by
      dsimp only [b₀, d]
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ← huℓ_coe, Units.val_mul]
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have hb₀_zeta :
        partialHurwitzZeta m (f * ℓ) b₀ =
          (ℓ : ℚ) ^ (m - 1) * partialHurwitzZeta m f ((d : (ZMod f)ˣ) : ZMod f) := by
      have hfQ : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
      have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      rw [partialHurwitzZeta_def, hb₀_val, partialHurwitzZeta_def]
      have harg : ((ℓ * (d : ZMod f).val : ℕ) : ℚ) / ((f * ℓ : ℕ) : ℚ) =
          ((d : ZMod f).val : ℚ) / (f : ℚ) := by
        push_cast
        field_simp [hfQ, hℓQ]
      rw [harg]
      push_cast
      rw [mul_pow]
      ring
    let fullFib := Finset.univ.filter (fun b : ZMod (f * ℓ) ↦
      ZMod.castHom (dvd_mul_right f ℓ) (ZMod f) b = (u : ZMod f))
    have hb₀_mem : b₀ ∈ fullFib := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀_cast⟩
    have herase :
        ∑ v ∈ Finset.univ.filter (fun v : (ZMod (f * ℓ))ˣ ↦
            ZMod.unitsMap (dvd_mul_right f ℓ) v = u),
          partialHurwitzZeta m (f * ℓ) (v : ZMod (f * ℓ)) =
        ∑ b ∈ fullFib.erase b₀, partialHurwitzZeta m (f * ℓ) b := by
      refine Finset.sum_bij (fun v _ ↦ (v : ZMod (f * ℓ))) ?_ (fun _ _ _ _ h ↦ Units.ext h) ?_
        (fun _ _ ↦ rfl)
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · intro heq
          have hv_cop : (v : ZMod (f * ℓ)).val.Coprime (f * ℓ) := ZMod.val_coe_unit_coprime v
          rw [heq, hb₀_val] at hv_cop
          have hv_copℓ := (Nat.coprime_mul_iff_right.mp hv_cop).2
          have hdvd_one : ℓ ∣ 1 := by
            rw [← hv_copℓ]
            exact Nat.dvd_gcd (dvd_mul_right ℓ _) (dvd_refl ℓ)
          exact hℓ.not_dvd_one hdvd_one
        · simpa [ZMod.unitsMap_def] using congrArg Units.val hv.2
      · intro b hb
        obtain ⟨hb_ne, hb_fib⟩ := Finset.mem_erase.mp hb
        rw [Finset.mem_filter] at hb_fib
        have hbf := coprime_of_castHom_eq_unit hb_fib.2
        have hbℓ_not : ¬ ℓ ∣ b.val := by
          rintro ⟨t, ht⟩
          have ht_lt : t < f := by
            have hb_lt : b.val < f * ℓ := ZMod.val_lt b
            rw [ht, mul_comm f ℓ] at hb_lt
            exact Nat.lt_of_mul_lt_mul_left hb_lt
          have ht_eq : t = (d : ZMod f).val := by
            have hcast : ((ℓ * t : ℕ) : ZMod f) = (u : ZMod f) := by
              calc
                ((ℓ * t : ℕ) : ZMod f)
                  = ZMod.castHom (dvd_mul_right f ℓ) (ZMod f) ((ℓ * t : ℕ) : ZMod (f * ℓ)) :=
                    (map_natCast _ (ℓ * t)).symm
                _ = ZMod.castHom (dvd_mul_right f ℓ) (ZMod f) b := by
                  rw [← ht, ZMod.natCast_zmod_val]
                _ = (u : ZMod f) := hb_fib.2
            rw [Nat.cast_mul, ← huℓ_coe] at hcast
            have ht_zmod : (t : ZMod f) = (d : ZMod f) := by
              dsimp only [d]
              rw [Units.val_mul, ← hcast, ← mul_assoc, Units.inv_mul, one_mul]
            rw [← ZMod.val_natCast_of_lt ht_lt, ht_zmod]
          exact hb_ne (by rw [← ZMod.natCast_zmod_val b, ht, ht_eq])
        have hb_cop : b.val.Coprime (f * ℓ) :=
          Nat.coprime_mul_iff_right.mpr ⟨hbf, (hℓ.coprime_iff_not_dvd.mpr hbℓ_not).symm⟩
        let v : (ZMod (f * ℓ))ˣ := ZMod.unitOfCoprime b.val hb_cop
        have hv_coe : (v : ZMod (f * ℓ)) = b := by
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv_coe⟩
        apply Units.ext
        simpa [ZMod.unitsMap_def, hv_coe] using hb_fib.2
    rw [herase]
    have hadd := Finset.add_sum_erase fullFib (partialHurwitzZeta m (f * ℓ)) hb₀_mem
    dsimp only [fullFib] at hadd
    rw [sum_partialHurwitzZeta_fiber_right m f ℓ (u : ZMod f), hb₀_zeta] at hadd
    linarith [hadd]
  simp_rw [hfiber]
  rw [eulerFactor, sub_mul, one_mul, rawStickelberger]
  have hmul_eul :
      ((ℓ : ℚ) ^ (m - 1) • MonoidAlgebra.single (α uℓ)⁻¹ (1 : ℚ)) *
          ∑ w : (ZMod f)ˣ, MonoidAlgebra.single (α w)⁻¹ (partialHurwitzZeta m f (w : ZMod f)) =
        ∑ u : (ZMod f)ˣ,
          MonoidAlgebra.single (α u)⁻¹
            ((ℓ : ℚ) ^ (m - 1) * partialHurwitzZeta m f ((uℓ⁻¹ * u : (ZMod f)ˣ) : ZMod f)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun w _ ↦ uℓ * w) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun u _ ↦ ⟨uℓ⁻¹ * u, Finset.mem_univ _, mul_inv_cancel_left uℓ u⟩) ?_
    intro w _
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.single_mul_single]
    rw [show (α uℓ)⁻¹ * (α w)⁻¹ = (α (uℓ * w))⁻¹ by rw [map_mul, mul_inv_rev, mul_comm]]
    rw [inv_mul_cancel_left]
  rw [hmul_eul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MonoidAlgebra.single_sub]

/-- Unified prime-step conductor formula for `rawStickelberger`. -/
theorem rawStickelberger_mul_prime (m f : ℕ) [NeZero f] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime)
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    rawStickelberger m (f * ℓ) (α.comp (ZMod.unitsMap (dvd_mul_right f ℓ))) =
      if h : ℓ.Coprime f then eulerFactor ℚ m α ℓ h * rawStickelberger m f α
      else rawStickelberger m f α := by
  split_ifs with h
  · exact rawStickelberger_mul_prime_of_not_dvd m f hℓ (hℓ.coprime_iff_not_dvd.mp h) α
  · have hdvd : ℓ ∣ f := by
      by_contra hnd
      exact h (hℓ.coprime_iff_not_dvd.mpr hnd)
    exact rawStickelberger_mul_of_dvd m f hdvd α

/-- Finite product of Euler factors
$\prod_{\ell \mid f', \ell \nmid f} (1 - \ell^{m - 1} [\alpha(\ell)^{-1}])$. -/
def conductorEulerProduct (R : Type*) [CommRing R] (m f f' : ℕ) {G : Type*} [CommGroup G]
    (α : (ZMod f)ˣ →* G) : MonoidAlgebra R G :=
  ∏ ℓ ∈ f'.primeFactors \ f.primeFactors,
    if h : ℓ.Coprime f then eulerFactor R m α ℓ h else 1

private lemma rawStickelberger_mul_nat (m f : ℕ) [NeZero f] :
    ∀ (k : ℕ) [NeZero k] {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G),
      rawStickelberger m (f * k) (α.comp (ZMod.unitsMap (dvd_mul_right f k))) =
        conductorEulerProduct ℚ m f (f * k) α * rawStickelberger m f α := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro inst_k G _ α
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk_gt1
    · have hk_eq : k = 1 := hk1.symm
      subst hk_eq
      have hcongr : ∀ (M : ℕ) [NeZero M] (_ : M = f) (hd : f ∣ M),
          rawStickelberger m M (α.comp (ZMod.unitsMap hd)) =
            conductorEulerProduct ℚ m f M α * rawStickelberger m f α := by
        rintro M _ rfl hd
        have hid : α.comp (ZMod.unitsMap hd) = α := by
          rw [ZMod.unitsMap_self, MonoidHom.comp_id]
        have hemp : M.primeFactors \ M.primeFactors = ∅ := by
          ext p
          simp
        rw [hid, conductorEulerProduct, hemp, Finset.prod_empty, one_mul]
      exact hcongr (f * 1) (mul_one f) (dvd_mul_right f 1)
    · obtain ⟨ℓ, hℓ, q, rfl⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hk_pos
        · exact Nat.pos_of_ne_zero hq0
      have inst_ℓ : NeZero ℓ := ⟨hℓ.ne_zero⟩
      have inst_q : NeZero q := ⟨hq_pos.ne'⟩
      have inst_fq : NeZero (f * q) :=
        ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne f)) hq_pos).ne'⟩
      have hq_lt : q < ℓ * q := by
        have hℓ2 := hℓ.two_le
        nlinarith
      have hih := ih q hq_lt α
      have hmul_assoc : f * (ℓ * q) = (f * q) * ℓ := by ring
      let α_q := α.comp (ZMod.unitsMap (dvd_mul_right f q))
      have hstep :
          rawStickelberger m (f * (ℓ * q)) (α.comp (ZMod.unitsMap (dvd_mul_right f (ℓ * q)))) =
            (if h : ℓ.Coprime (f * q) then eulerFactor ℚ m α_q ℓ h else 1) *
              rawStickelberger m (f * q) α_q := by
        have hEq_hom : ∀ (M : ℕ) [NeZero M] (_ : M = (f * q) * ℓ) (hd1 : f ∣ M),
            rawStickelberger m M (α.comp (ZMod.unitsMap hd1)) =
              rawStickelberger m ((f * q) * ℓ)
                (α_q.comp (ZMod.unitsMap (dvd_mul_right (f * q) ℓ))) := by
          rintro _ _ rfl hd1
          congr 1
          dsimp only [α_q]
          rw [MonoidHom.comp_assoc, ZMod.unitsMap_comp]
        rw [hEq_hom (f * (ℓ * q)) hmul_assoc (dvd_mul_right f (ℓ * q)),
          rawStickelberger_mul_prime m (f * q) hℓ α_q]
        split_ifs with h
        · rfl
        · rw [one_mul]
      rw [hstep, hih, ← mul_assoc]
      congr 1
      have hpf_union : (f * (ℓ * q)).primeFactors = (f * q).primeFactors ∪ {ℓ} := by
        rw [hmul_assoc, Nat.primeFactors_mul inst_fq.out hℓ.ne_zero, hℓ.primeFactors]
      split_ifs with hℓ_fq
      · have hℓf : ℓ.Coprime f := (Nat.coprime_mul_iff_right.mp hℓ_fq).1
        have hℓ_not_fq : ℓ ∉ (f * q).primeFactors := by
          rw [Nat.mem_primeFactors]
          rintro ⟨_, hd, _⟩
          exact (hℓ.coprime_iff_not_dvd.mp hℓ_fq) hd
        have hℓ_not_f : ℓ ∉ f.primeFactors := by
          rw [Nat.mem_primeFactors]
          rintro ⟨_, hd, _⟩
          exact (hℓ.coprime_iff_not_dvd.mp hℓf) hd
        have hpf_sdiff : (f * (ℓ * q)).primeFactors \ f.primeFactors =
            insert ℓ ((f * q).primeFactors \ f.primeFactors) := by
          ext p
          simp only [hpf_union, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_insert]
          constructor
          · rintro ⟨hp_fq | rfl, hp_nf⟩
            · exact Or.inr ⟨hp_fq, hp_nf⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hp_fq, hp_nf⟩)
            · exact ⟨Or.inr rfl, hℓ_not_f⟩
            · exact ⟨Or.inl hp_fq, hp_nf⟩
        have hℓ_not_sdiff : ℓ ∉ (f * q).primeFactors \ f.primeFactors :=
          fun hm ↦ hℓ_not_fq (Finset.mem_sdiff.mp hm).1
        have heul_eq : eulerFactor ℚ m α_q ℓ hℓ_fq = eulerFactor ℚ m α ℓ hℓf := by
          simp only [eulerFactor, α_q, MonoidHom.comp_apply, ZMod.unitsMap_unitOfCoprime]
        rw [heul_eq, conductorEulerProduct, conductorEulerProduct, hpf_sdiff,
          Finset.prod_insert hℓ_not_sdiff]
        split_ifs
        rfl
      · have hℓ_in_fq : ℓ ∈ (f * q).primeFactors := by
          rw [Nat.mem_primeFactors]
          refine ⟨hℓ, ?_, inst_fq.out⟩
          by_contra hnd
          exact hℓ_fq (hℓ.coprime_iff_not_dvd.mpr hnd)
        have hpf_eq : (f * (ℓ * q)).primeFactors = (f * q).primeFactors := by
          rw [hpf_union, Finset.union_eq_left]
          exact Finset.singleton_subset_iff.mpr hℓ_in_fq
        rw [one_mul, conductorEulerProduct, conductorEulerProduct, hpf_eq]

/-- General conductor divisibility compatibility $f \mid f'$ for `rawStickelberger`. -/
theorem rawStickelberger_of_dvd (m f f' : ℕ) [NeZero f] [NeZero f'] (hdvd : f ∣ f')
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    rawStickelberger m f' (α.comp (ZMod.unitsMap hdvd)) =
      conductorEulerProduct ℚ m f f' α * rawStickelberger m f α := by
  obtain ⟨k, hk⟩ := id hdvd
  have hk_ne : k ≠ 0 := by
    rintro rfl
    exact NeZero.ne f' (by simpa using hk)
  have inst_k : NeZero k := ⟨hk_ne⟩
  have hcongr : ∀ (M : ℕ) [NeZero M] (_ : M = f * k) (hd : f ∣ M),
      rawStickelberger m M (α.comp (ZMod.unitsMap hd)) =
        conductorEulerProduct ℚ m f M α * rawStickelberger m f α := by
    rintro _ _ rfl hd
    exact rawStickelberger_mul_nat m f k α
  exact hcongr f' hk hdvd

/-- General conductor divisibility compatibility $f \mid f'$ for `twistedStickelbergerQ`. -/
theorem twistedStickelbergerQ_of_dvd (m f f' : ℕ) [NeZero f] [NeZero f']
    (hdvd : f ∣ f') {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ} (hc : c.Coprime f') :
    twistedStickelbergerQ m f' (α.comp (ZMod.unitsMap hdvd)) c hc =
      conductorEulerProduct ℚ m f f' α *
        twistedStickelbergerQ m f α c (hc.coprime_dvd_right hdvd) := by
  have hreg : regularizerFactor ℚ m (α.comp (ZMod.unitsMap hdvd)) c hc =
      regularizerFactor ℚ m α c (hc.coprime_dvd_right hdvd) := by
    simp [regularizerFactor, ZMod.unitsMap_unitOfCoprime]
  rw [twistedStickelbergerQ, hreg, rawStickelberger_of_dvd m f f' hdvd α, twistedStickelbergerQ]
  ring

/-- Prime-power conductor specialization for `twistedStickelbergerPadic` at level $f p^n$. -/
theorem twistedStickelbergerPadic_mul_prime_pow (p : ℕ) [hp : Fact p.Prime] {m f n : ℕ} [NeZero f]
    (hm : 1 ≤ m) (hn : 1 ≤ n) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ}
    (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)) :
    twistedStickelbergerPadic p hm (α.comp (ZMod.unitsMap (dvd_mul_right f (p ^ n)))) hc_pos
        (coprime_mul_pow_mul_prime n hc) =
      (if h : p.Coprime f then eulerFactor ℤ_[p] m α p h else 1) *
        twistedStickelbergerPadic p hm α hc_pos hc := by
  have hcn := coprime_mul_pow_mul_prime n hc
  have hinj : Function.Injective (mapCoeffRingHom (G := G) (PadicInt.Coe.ringHom (p := p))) := by
    intro x y hxy
    ext g
    have hg := congrArg (fun z : MonoidAlgebra ℚ_[p] G ↦ z.coeff g) hxy
    rw [mapCoeffRingHom_apply_coeff, mapCoeffRingHom_apply_coeff] at hg
    exact hg
  apply hinj
  rw [map_mul, coe_twistedStickelbergerPadic, coe_twistedStickelbergerPadic]
  have hc_fn : c.Coprime (f * p ^ n) := (Nat.coprime_mul_iff_right.mp hcn).1
  rw [twistedStickelbergerQ_of_dvd m f (f * p ^ n) (dvd_mul_right f (p ^ n)) α hc_fn, map_mul]
  have hpf_pow : (f * p ^ n).primeFactors = f.primeFactors ∪ {p} := by
    rw [Nat.primeFactors_mul (NeZero.ne f) (pow_ne_zero n hp.out.ne_zero),
      Nat.primeFactors_pow p (by omega), hp.out.primeFactors]
  split_ifs with hpf
  · congr 1
    have hp_not_f : p ∉ f.primeFactors := by
      rw [Nat.mem_primeFactors]
      rintro ⟨_, hd, _⟩
      exact (hp.out.coprime_iff_not_dvd.mp hpf) hd
    have hsdiff : (f * p ^ n).primeFactors \ f.primeFactors = {p} := by
      ext q
      simp only [hpf_pow, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hqf | rfl, hqnf⟩
        · exact absurd hqf hqnf
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hp_not_f⟩
    rw [conductorEulerProduct, hsdiff, Finset.prod_singleton]
    split_ifs
    simp [eulerFactor, map_sub]
  · congr 1
    have hp_in_f : p ∈ f.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hp.out, ?_, NeZero.ne f⟩
      by_contra hnd
      exact hpf (hp.out.coprime_iff_not_dvd.mpr hnd)
    have hsdiff : (f * p ^ n).primeFactors \ f.primeFactors = ∅ := by
      ext q
      simp only [hpf_pow, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (hqf | rfl)
      · exact fun hnot ↦ hnot hqf
      · exact fun hnot ↦ hnot hp_in_f
    rw [conductorEulerProduct, hsdiff, Finset.prod_empty, map_one, map_one]

/-- **$p$-adic Invertibility of Higher Euler Factors ($m \ge 2$)**: for every prime $p$, finite
commutative group $G$, $g \in G$, and $m \ge 2$, $1 - p^{m - 1} [g]$ is a unit in
$\mathbb{Z}_p[G]$. -/
theorem isUnit_one_sub_prime_pow_single_padicInt (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm : 2 ≤ m)
    {G : Type*} [CommGroup G] [Finite G] (g : G) :
    IsUnit ((1 : MonoidAlgebra ℤ_[p] G) - (p : ℤ_[p]) ^ (m - 1) • MonoidAlgebra.single g 1) := by
  cases nonempty_fintype G
  let d : ℕ := Fintype.card G
  have hd : 1 ≤ d := Fintype.card_pos
  let r : ℤ_[p] := (p : ℤ_[p]) ^ (m - 1)
  let x : MonoidAlgebra ℤ_[p] G := r • MonoidAlgebra.single g 1
  have hxd : x ^ d = (r ^ d) • (1 : MonoidAlgebra ℤ_[p] G) := by
    have hxpow : ∀ k : ℕ, x ^ k = (r ^ k) • MonoidAlgebra.single (g ^ k) 1 := by
      intro k
      induction k with
      | zero => simp [MonoidAlgebra.one_def]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ, pow_succ]
        dsimp only [x]
        rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one]
    rw [hxpow d, pow_card_eq_one, ← MonoidAlgebra.one_def]
  have htele : (1 - x) * ∑ j ∈ Finset.range d, x ^ j = 1 - x ^ d := by
    simpa [mul_comm] using geom_sum_mul_neg x d
  have hscalar_unit : IsUnit (1 - r ^ d : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    have hrd_lt : ‖r ^ d‖ < 1 := by
      dsimp only [r]
      rw [← pow_mul, norm_pow, PadicInt.norm_p]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
        (Nat.mul_pos (by omega) hd).ne'
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    have htri : (1 : ℝ) ≤ max ‖1 - r ^ d‖ ‖r ^ d‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℤ_[p])‖ := norm_one.symm
        _ = ‖(1 - r ^ d) + r ^ d‖ := by rw [sub_add_cancel]
        _ ≤ max ‖1 - r ^ d‖ ‖r ^ d‖ := PadicInt.nonarchimedean (1 - r ^ d) (r ^ d)
    rcases le_max_iff.mp htri with hle | hle
    · exact hle
    · linarith [hrd_lt]
  obtain ⟨u, hu⟩ := hscalar_unit
  refine IsUnit.of_mul_eq_one ((↑u⁻¹ : ℤ_[p]) • ∑ j ∈ Finset.range d, x ^ j) ?_
  rw [mul_smul_comm, htele, hxd]
  rw [show (1 : MonoidAlgebra ℤ_[p] G) - r ^ d • 1 = (1 - r ^ d) • 1 by rw [sub_smul, one_smul]]
  rw [smul_smul, ← hu, Units.inv_mul, one_smul]

/-- Specialization of `isUnit_one_sub_prime_pow_single_padicInt` to `eulerFactor ℤ_[p]`. -/
theorem isUnit_eulerFactor_padicInt (p : ℕ) [Fact p.Prime] {m f : ℕ} (hm : 2 ≤ m)
    {G : Type*} [CommGroup G] [Finite G] (α : (ZMod f)ˣ →* G) (hpf : p.Coprime f) :
    IsUnit (eulerFactor ℤ_[p] m α p hpf) :=
  isUnit_one_sub_prime_pow_single_padicInt p hm (α (ZMod.unitOfCoprime p hpf))⁻¹

/-- Finite-level Dirichlet $L$-value $L_f(1 - m, \psi)$ in a commutative $\mathbb{Q}$-algebra
$R$. -/
def dirichletLValue {R : Type*} [CommRing R] [Algebra ℚ R] (m f : ℕ) [NeZero f]
    (ψ : (ZMod f)ˣ →* Rˣ) : R :=
  ∑ u : (ZMod f)ˣ, (ψ u : R) * algebraMap ℚ R (partialHurwitzZeta m f (u : ZMod f))

/-- Definitional expansion of `Stickelberger.dirichletLValue`. -/
@[scoped simp]
theorem dirichletLValue_def {R : Type*} [CommRing R] [Algebra ℚ R] (m f : ℕ) [NeZero f]
    (ψ : (ZMod f)ˣ →* Rˣ) :
    dirichletLValue m f ψ =
      ∑ u : (ZMod f)ˣ, (ψ u : R) * algebraMap ℚ R (partialHurwitzZeta m f (u : ZMod f)) :=
  rfl

/-- Ring homomorphism $\widetilde{\chi} : \mathbb{Q}[G] \to R$ extending $\chi : G \to R^\times$. -/
def charEval {R G : Type*} [CommRing R] [Algebra ℚ R] [CommGroup G]
    (χ : G →* Rˣ) : MonoidAlgebra ℚ G →+* R :=
  MonoidAlgebra.liftNCRingHom (algebraMap ℚ R) ((Units.coeHom R).comp χ)
    (fun _ _ ↦ Commute.all _ _)

/-- Action of `charEval` on `MonoidAlgebra.single`. -/
@[scoped simp]
theorem charEval_single {R G : Type*} [CommRing R] [Algebra ℚ R] [CommGroup G]
    (χ : G →* Rˣ) (g : G) (q : ℚ) :
    charEval χ (MonoidAlgebra.single g q) = algebraMap ℚ R q * (χ g : R) := by
  rw [charEval, MonoidAlgebra.liftNCRingHom_single, MonoidHom.comp_apply, Units.coeHom_apply]

/-- Character evaluation of `rawStickelberger`:
$\widetilde{\chi}(\theta_{m - 1}) = L_f(1 - m, (\chi \circ \alpha)^{-1})$. -/
theorem charEval_rawStickelberger {R G : Type*} [CommRing R] [Algebra ℚ R] [CommGroup G]
    (m f : ℕ) [NeZero f] (α : (ZMod f)ˣ →* G) (χ : G →* Rˣ) :
    charEval χ (rawStickelberger m f α) = dirichletLValue m f (χ.comp α)⁻¹ := by
  rw [rawStickelberger, map_sum, dirichletLValue]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [charEval_single, map_inv, MonoidHom.inv_apply, MonoidHom.comp_apply, mul_comm]

/-- Character evaluation of `twistedStickelbergerQ` along $\chi : G \to R^\times$. -/
theorem charEval_twistedStickelbergerQ {R G : Type*} [CommRing R] [Algebra ℚ R] [CommGroup G]
    (m f : ℕ) [NeZero f] (α : (ZMod f)ˣ →* G) (χ : G →* Rˣ) (c : ℕ) (hc : c.Coprime f) :
    charEval χ (twistedStickelbergerQ m f α c hc) =
      (1 - (c : R) ^ m * ((χ (α (ZMod.unitOfCoprime c hc)))⁻¹ : Rˣ)) *
        dirichletLValue m f (χ.comp α)⁻¹ := by
  rw [twistedStickelbergerQ, map_mul, charEval_rawStickelberger]
  congr 1
  rw [regularizerFactor, map_sub, map_one, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    charEval_single, map_pow, map_natCast, map_inv]

/-- Contragredient character evaluation: $\widetilde{\chi^{-1}}(\Theta_{m - 1}) =
(1 - c^m \chi(\alpha(c))) L_f(1 - m, \chi \circ \alpha)$. -/
theorem charEval_inv_twistedStickelbergerQ {R G : Type*} [CommRing R] [Algebra ℚ R] [CommGroup G]
    (m f : ℕ) [NeZero f] (α : (ZMod f)ˣ →* G) (χ : G →* Rˣ) (c : ℕ) (hc : c.Coprime f) :
    charEval χ⁻¹ (twistedStickelbergerQ m f α c hc) =
      (1 - (c : R) ^ m * (χ (α (ZMod.unitOfCoprime c hc)) : R)) *
        dirichletLValue m f (χ.comp α) := by
  rw [charEval_twistedStickelbergerQ, MonoidHom.inv_apply, inv_inv]
  have hinv_comp : (χ⁻¹.comp α)⁻¹ = χ.comp α := by
    ext u
    simp
  rw [hinv_comp]

/-- **Parity Vanishing**: when $m \ge 2$ and $\psi(-1) \neq (-1)^m$ over an integral domain $R$,
$L_f(1 - m, \psi) = 0$. -/
theorem dirichletLValue_eq_zero_of_parity_mismatch {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] {m : ℕ} (hm : 2 ≤ m) (f : ℕ) [NeZero f]
    (ψ : (ZMod f)ˣ →* Rˣ) (hpar : (ψ (-1) : R) ≠ (-1 : R) ^ m) :
    dirichletLValue m f ψ = 0 := by
  have hself : dirichletLValue m f ψ = (-1 : R) ^ m * (ψ (-1) : R) * dirichletLValue m f ψ := by
    have hbij :
        ∑ u : (ZMod f)ˣ, (ψ u : R) * algebraMap ℚ R (partialHurwitzZeta m f (u : ZMod f)) =
          ∑ u : (ZMod f)ˣ,
            (ψ (-u) : R) * algebraMap ℚ R (partialHurwitzZeta m f ((-u : (ZMod f)ˣ) : ZMod f)) :=
      Finset.sum_bij (fun u _ ↦ -u) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩)
        (fun u _ ↦ by rw [neg_neg])
    calc
      dirichletLValue m f ψ
        = ∑ u : (ZMod f)ˣ,
            (ψ (-u) : R) * algebraMap ℚ R (partialHurwitzZeta m f ((-u : (ZMod f)ˣ) : ZMod f)) :=
          hbij
      _ = (-1 : R) ^ m * (ψ (-1) : R) * dirichletLValue m f ψ := by
        rw [dirichletLValue, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hneg_u : ((-u : (ZMod f)ˣ) : ZMod f) = -(u : ZMod f) := Units.val_neg u
        have hψ_neg : (ψ (-u) : R) = (ψ (-1) : R) * (ψ u : R) := by
          rw [← neg_one_mul u, map_mul, Units.val_mul]
        rw [hψ_neg, hneg_u, partialHurwitzZeta_neg hm f (u : ZMod f), map_mul, map_pow, map_neg,
          map_one]
        ring
  have hzero : (1 - (-1 : R) ^ m * (ψ (-1) : R)) * dirichletLValue m f ψ = 0 := by
    linear_combination hself
  rcases mul_eq_zero.mp hzero with hfac | hlval
  · exfalso
    apply hpar
    have hmul1 : (-1 : R) ^ m * (ψ (-1) : R) = 1 := sub_eq_zero.mp hfac |>.symm
    have hsq : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    calc
      (ψ (-1) : R) = ((-1 : R) ^ m * (-1 : R) ^ m) * (ψ (-1) : R) := by rw [hsq, one_mul]
      _ = (-1 : R) ^ m * ((-1 : R) ^ m * (ψ (-1) : R)) := by ring
      _ = (-1 : R) ^ m := by rw [hmul1, mul_one]
  · exact hlval

/-- Character parity vanishing for `twistedStickelbergerQ` when $\chi(\alpha(-1)) \neq (-1)^m$. -/
theorem charEval_twistedStickelbergerQ_eq_zero_of_parity_mismatch {R G : Type*} [CommRing R]
    [IsDomain R] [Algebra ℚ R] [CommGroup G] {m : ℕ} (hm : 2 ≤ m)
    (f : ℕ) [NeZero f] (α : (ZMod f)ˣ →* G) (χ : G →* Rˣ)
    (hpar : (χ (α (-1)) : R) ≠ (-1 : R) ^ m) (c : ℕ) (hc : c.Coprime f) :
    charEval χ (twistedStickelbergerQ m f α c hc) = 0 := by
  rw [charEval_twistedStickelbergerQ]
  have hsq : (χ (α (-1))) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, neg_one_sq, map_one, map_one]
  have hinv_eq : (((χ.comp α)⁻¹ (-1) : Rˣ) : R) = (χ (α (-1)) : R) := by
    congr 1
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
  rw [dirichletLValue_eq_zero_of_parity_mismatch hm f (χ.comp α)⁻¹ (hinv_eq ▸ hpar), mul_zero]

/-- The global higher Stickelberger ideal $\mathcal{S}_{m - 1}(f, \alpha) \le \mathbb{Z}[G]$. -/
def higherStickelbergerIdealInt (m f : ℕ) [NeZero f]
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) : Ideal (MonoidAlgebra ℤ G) :=
  Ideal.span { x | ∃ c : ℕ, c.Coprime (bernoulliConductorDenom m f) ∧
    x = twistedStickelbergerInt m f α c }

/-- Definitional expansion of `Stickelberger.higherStickelbergerIdealInt`. -/
theorem higherStickelbergerIdealInt_def (m f : ℕ) [NeZero f]
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    higherStickelbergerIdealInt m f α =
      Ideal.span { x | ∃ c : ℕ, c.Coprime (bernoulliConductorDenom m f) ∧
        x = twistedStickelbergerInt m f α c } :=
  rfl

/-- Generator membership in `higherStickelbergerIdealInt`. -/
theorem twistedStickelbergerInt_mem_higherStickelbergerIdealInt (m f : ℕ) [NeZero f]
    {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) {c : ℕ}
    (hc : c.Coprime (bernoulliConductorDenom m f)) :
    twistedStickelbergerInt m f α c ∈ higherStickelbergerIdealInt m f α :=
  Ideal.subset_span ⟨c, hc, rfl⟩

/-- The $p$-adic higher Stickelberger ideal $\mathcal{S}_{m - 1, p}(f, \alpha) \le
\mathbb{Z}_p[G]$. -/
def higherStickelbergerIdealPadic (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ) [NeZero f] {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    Ideal (MonoidAlgebra ℤ_[p] G) :=
  Ideal.span { x | ∃ (c : ℕ) (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)),
    x = twistedStickelbergerPadic p hm α hc_pos hc }

/-- Definitional expansion of `Stickelberger.higherStickelbergerIdealPadic`. -/
theorem higherStickelbergerIdealPadic_def (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ) [NeZero f] {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G) :
    higherStickelbergerIdealPadic p hm f α =
      Ideal.span { x | ∃ (c : ℕ) (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)),
        x = twistedStickelbergerPadic p hm α hc_pos hc } :=
  rfl

/-- Generator membership in `higherStickelbergerIdealPadic`. -/
theorem twistedStickelbergerPadic_mem_higherStickelbergerIdealPadic (p : ℕ) [Fact p.Prime]
    {m f : ℕ} [NeZero f] (hm : 1 ≤ m) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G)
    {c : ℕ} (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)) :
    twistedStickelbergerPadic p hm α hc_pos hc ∈ higherStickelbergerIdealPadic p hm f α :=
  Ideal.subset_span ⟨c, hc_pos, hc, rfl⟩

/-- Every global generator $\Theta_{m - 1}^{\mathbb{Z}}(f, \alpha, c)$ with
$\gcd(c, p \cdot D_{m, f}) = 1$ maps into `higherStickelbergerIdealPadic`. -/
theorem mapCoeff_twistedStickelbergerInt_mem_higherStickelbergerIdealPadic (p : ℕ) [Fact p.Prime]
    {m f : ℕ} [NeZero f] (hm : 1 ≤ m) {G : Type*} [CommGroup G] (α : (ZMod f)ˣ →* G)
    {c : ℕ} (hc : c.Coprime (p * bernoulliConductorDenom m f)) :
    mapCoeffRingHom (Int.castRingHom ℤ_[p]) (twistedStickelbergerInt m f α c) ∈
      higherStickelbergerIdealPadic p hm f α := by
  rw [mapCoeff_padicInt_twistedStickelbergerInt p hm α hc]
  exact twistedStickelbergerPadic_mem_higherStickelbergerIdealPadic p hm α _ _

/-! ### 4. Concrete Dirichlet $L$-Evaluations and Euler-Factor Sharpness -/

private lemma eval_bernoulli_two (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  change Polynomial.evalRingHom x (Polynomial.bernoulli 2) = _
  rw [Polynomial.bernoulli_def, map_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, bernoulli_zero,
    bernoulli_one, bernoulli_two, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma eval_bernoulli_three (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  change Polynomial.evalRingHom x (Polynomial.bernoulli 3) = _
  rw [Polynomial.bernoulli_def, map_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    show Nat.choose 3 2 = 3 by decide, bernoulli_zero, bernoulli_one, bernoulli_two, hb3,
    Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Quadratic Dirichlet character $\chi_{-3} : (\mathbb{Z}/3\mathbb{Z})^\times \to
\mathbb{Q}^\times$. -/
def quadraticCharModThree : (ZMod 3)ˣ →* ℚˣ where
  toFun u := if (u : ZMod 3) = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
    have hcases : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by
      intro u
      simpa [huniv] using Finset.mem_univ u
    have hne : (-1 : ZMod 3) ≠ 1 := by decide
    intro a b
    rcases hcases a with rfl | rfl
    · rcases hcases b with rfl | rfl
      · simp
      · simp
    · rcases hcases b with rfl | rfl
      · simp
      · have hsq : (-1 : (ZMod 3)ˣ) * -1 = 1 := by decide
        rw [hsq]
        simp [hne]

/-- Quadratic Dirichlet character $\chi_{-4} : (\mathbb{Z}/4\mathbb{Z})^\times \to
\mathbb{Q}^\times$. -/
def quadraticCharModFour : (ZMod 4)ˣ →* ℚˣ where
  toFun u := if (u : ZMod 4) = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    have huniv : (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} := by decide
    have hcases : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by
      intro u
      simpa [huniv] using Finset.mem_univ u
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    intro a b
    rcases hcases a with rfl | rfl
    · rcases hcases b with rfl | rfl
      · simp
      · simp
    · rcases hcases b with rfl | rfl
      · simp
      · have hsq : (-1 : (ZMod 4)ˣ) * -1 = 1 := by decide
        rw [hsq]
        simp [hne]

/-- Explicit evaluations of $L_3(1 - m, \chi_{-3})$ for $m = 1, 2, 3$:
$L_3(0, \chi_{-3}) = 1/3$, $L_3(-1, \chi_{-3}) = 0$, $L_3(-2, \chi_{-3}) = -2/9$. -/
theorem dirichletLValue_quadraticCharModThree :
    dirichletLValue 1 3 quadraticCharModThree = 1 / 3 ∧
      dirichletLValue 2 3 quadraticCharModThree = 0 ∧
      dirichletLValue 3 3 quadraticCharModThree = -2 / 9 := by
  have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
  have hne : (1 : (ZMod 3)ˣ) ≠ -1 := by decide
  have hval1 : ((1 : (ZMod 3)ˣ) : ZMod 3).val = 1 := by decide
  have hval2 : ((-1 : (ZMod 3)ˣ) : ZMod 3).val = 2 := by decide
  have hχ1 : (quadraticCharModThree 1 : ℚ) = 1 := by simp [quadraticCharModThree]
  have hχ2 : (quadraticCharModThree (-1) : ℚ) = -1 := by
    have hne_zmod : (-1 : ZMod 3) ≠ 1 := by decide
    simp only [quadraticCharModThree, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg,
      Units.val_one]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_zmod, Units.val_neg, Units.val_one]
  simp only [dirichletLValue, huniv, Finset.sum_pair hne, hχ1, hχ2, Algebra.algebraMap_self,
    RingHom.id_apply, partialHurwitzZeta_def, hval1, hval2, Polynomial.bernoulli_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, eval_bernoulli_two,
    eval_bernoulli_three]
  norm_num

/-- Explicit evaluations of $L_4(1 - m, \chi_{-4})$ for $m = 1, 2, 3$:
$L_4(0, \chi_{-4}) = 1/2$, $L_4(-1, \chi_{-4}) = 0$, $L_4(-2, \chi_{-4}) = -1/2$. -/
theorem dirichletLValue_quadraticCharModFour :
    dirichletLValue 1 4 quadraticCharModFour = 1 / 2 ∧
      dirichletLValue 2 4 quadraticCharModFour = 0 ∧
      dirichletLValue 3 4 quadraticCharModFour = -1 / 2 := by
  have huniv : (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} := by decide
  have hne : (1 : (ZMod 4)ˣ) ≠ -1 := by decide
  have hval1 : ((1 : (ZMod 4)ˣ) : ZMod 4).val = 1 := by decide
  have hval3 : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := by decide
  have hχ1 : (quadraticCharModFour 1 : ℚ) = 1 := by simp [quadraticCharModFour]
  have hχ3 : (quadraticCharModFour (-1) : ℚ) = -1 := by
    have hne_zmod : (-1 : ZMod 4) ≠ 1 := by decide
    simp only [quadraticCharModFour, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg,
      Units.val_one]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_zmod, Units.val_neg, Units.val_one]
  simp only [dirichletLValue, huniv, Finset.sum_pair hne, hχ1, hχ3, Algebra.algebraMap_self,
    RingHom.id_apply, partialHurwitzZeta_def, hval1, hval3, Polynomial.bernoulli_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, eval_bernoulli_two,
    eval_bernoulli_three]
  norm_num

/-- Sharpness counterexample: naive norm compatibility from $f = 1$ to $f' = 2$ at $m = 2$ fails
when the Euler factor $(1 - 2^{2 - 1}) = -1$ is omitted ($\theta_1(2) = 1/12 \neq -1/12 =
\theta_1(1)$). -/
theorem rawStickelberger_two_two_ne_without_eulerFactor :
    rawStickelberger 2 2
        ((trivialArtinConductor 1).artinMap.comp (ZMod.unitsMap (one_dvd 2))) ≠
      rawStickelberger 2 1 (trivialArtinConductor 1).artinMap := by
  intro heq
  have hc := congrArg (charEval (1 : Multiplicative (ZMod 1) →* ℚˣ)) heq
  rw [charEval_rawStickelberger, charEval_rawStickelberger] at hc
  have hu2 : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by decide
  have hu1 : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by decide
  have hv2 : (1 : ZMod 2).val = 1 := by decide
  have hv1 : (1 : ZMod 1).val = 0 := by decide
  simp only [dirichletLValue, hu2, hu1, Finset.sum_singleton, MonoidHom.inv_apply,
    MonoidHom.comp_apply, trivialArtinConductor, MonoidHom.coe_mk, OneHom.coe_mk, map_one,
    inv_one, Units.val_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply,
    partialHurwitzZeta_def] at hc
  rw [hv2, hv1, eval_bernoulli_two, eval_bernoulli_two] at hc
  norm_num at hc

end ConductorAndCharacters

end Stickelberger
