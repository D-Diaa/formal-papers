module

public import PaperLib.Topology.Algebra.GaloisActionSymplectic.GeneralSymplectic
public import PaperLib.Topology.Algebra.GaloisActionSymplectic.Similitude
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Profinite
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Cyclotomic Galois Actions on Tate-Twisted Pairings and Symplectic Modules

Weil pairings on $p$-adic Tate modules and Poincaré cup-product pairings on odd-degree étale
cohomology take values in $\mathbb{Z}_p(1)_L = \varprojlim_n \mu_{p^n}(L)$
(`TauCeti.PadicTateTwist p L`) and are Galois-equivariant on the nose. Under any
$\mathbb{Z}_p$-linear trivialization $\mathbb{Z}_p(1)_L \xrightarrow{\sim} \mathbb{Z}_p$, the
Galois action on $p$-power roots of unity converts Galois equivariance into
$\chi_{\mathrm{cyc}, p}$-twisted similitude equivariance, explaining why Galois representations of
symplectic motives land in $\mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$ rather than
$\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$.

## Main declarations

- `PaperLib.PadicTateTwist.IsGaloisEquivariantPairing`, `PaperLib.PadicTateTwist.scalarizePairing`,
  `PaperLib.PadicTateTwist.galCyclotomicCharacter`, `PaperLib.PadicTateTwist.tatePlanePairing`:
  Tate-twisted Galois pairings, scalarization, cyclotomic similitude law
  (`IsGaloisEquivariantPairing.isTwistedEquivariant_scalarizePairing`,
  `IsGaloisEquivariantPairing.toSimilitudeGroup`), trivialization property equivalences, and
  concrete witnesses on $\mathbb{Z}_p \times \mathbb{Z}_p(1)_L$.
- `PaperLib.GLGeneralSymplectic.IsPadicCyclotomicAction`,
  `PaperLib.GLGeneralSymplectic.siegelPadicCyclotomicAction`,
  `PaperLib.GLGeneralSymplectic.IsProfiniteCyclotomicAction`,
  `PaperLib.GLGeneralSymplectic.siegelProfiniteCyclotomicAction`: $p$-adic and profinite cyclotomic
  Galois symplectic actions, Siegel sections, $\ell$-adic component compatibility, symplectic
  kernel, commutator closure, abelianized factorization, determinant formula, and base change.
- `PaperLib.neg_one_ne_one_padicInt_units`,
  `IsPadicCyclotomicAction.surjective_multiplier_rat`,
  `IsPadicCyclotomicAction.surjective_multiplier_ratPadic`,
  `IsPadicCyclotomicAction.not_forall_mem_GLSymplectic_rat`,
  `IsPadicCyclotomicAction.not_forall_mem_GLSymplectic_ratPadic`,
  `IsPadicCyclotomicAction.mem_GLSymplectic_of_isAlgClosed`,
  `PaperLib.GLGeneralSymplectic.not_isPadicCyclotomicAction_one_rat`: arithmetic surjectivity,
  strict non-symplecticity over $\mathbb{Q}$ and $\mathbb{Q}_p$, and geometric contrast.

## References

- Jean-Pierre Serre, *Abelian l-Adic Representations and Elliptic Curves*, A K Peters,
  Wellesley, MA, 1997, DOI: 10.1201/9781439863862.
- James S. Milne, *Étale Cohomology*, Princeton University Press, Princeton, NJ, 1980,
  DOI: 10.1515/9781400883981.
- Larry C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society, Providence, RI, 2001, DOI: 10.1090/gsm/039.
- Luis Ribes and Pavel Zalesskii, *Profinite Groups*, 2nd ed., Springer-Verlag, Berlin, 2010,
  DOI: 10.1007/978-3-642-01642-4.
-/

public section

open Matrix
open TauCeti
open TauCeti.PadicTateTwist
open PaperLib.LinearMap.BilinForm

namespace PaperLib.PadicTateTwist

/-! ### 1. Galois-equivariant pairings valued in `PadicTateTwist p L` -/

section Scalarization

variable {p : ℕ} [Fact p.Prime] {L M : Type*} [CommMonoid L] [AddCommMonoid M] [Module ℤ_[p] M]

/-- Scalarization of a $\mathbb{Z}_p$-bilinear pairing $\omega : M \times M \to \mathbb{Z}_p(1)_L$
along a $\mathbb{Z}_p$-linear functional $\varphi : \mathbb{Z}_p(1)_L \to \mathbb{Z}_p$. -/
@[expose] noncomputable def scalarizePairing (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (φ : PadicTateTwist p L →ₗ[ℤ_[p]] ℤ_[p]) : LinearMap.BilinForm ℤ_[p] M :=
  ω.compr₂ φ

/-- Definitional equality unfolding `scalarizePairing` as `ω.compr₂ φ`. -/
theorem scalarizePairing_def (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (φ : PadicTateTwist p L →ₗ[ℤ_[p]] ℤ_[p]) : scalarizePairing ω φ = ω.compr₂ φ := rfl

/-- Evaluating `scalarizePairing ω φ` on $x, y \in M$ applies $\varphi$ to $\omega(x, y)$. -/
@[simp, grind =]
theorem scalarizePairing_apply (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (φ : PadicTateTwist p L →ₗ[ℤ_[p]] ℤ_[p]) (x y : M) :
    scalarizePairing ω φ x y = φ (ω x y) := rfl

/-- Under $\iota : \mathbb{Z}_p(1)_L \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$, $B_\iota(x, y) = 0$ iff
$\omega(x, y) = 0$. -/
@[grind =]
theorem scalarizePairing_eq_zero_iff (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (ι : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) (x y : M) :
    scalarizePairing ω ι.toLinearMap x y = 0 ↔ ω x y = 0 :=
  ι.map_eq_zero_iff

/-- Under $\iota : \mathbb{Z}_p(1)_L \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$, $B_\iota$ is alternating
if and only if $\omega$ is alternating. -/
@[simp, grind =]
theorem isAlt_scalarizePairing_iff (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (ι : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) :
    (scalarizePairing ω ι.toLinearMap).IsAlt ↔ ω.IsAlt :=
  forall_congr' fun x ↦ scalarizePairing_eq_zero_iff ω ι x x

/-- Under $\iota : \mathbb{Z}_p(1)_L \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$, $B_\iota$ is
left-separating if and only if $\omega$ is left-separating. -/
@[simp, grind =]
theorem separatingLeft_scalarizePairing_iff (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (ι : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) :
    (scalarizePairing ω ι.toLinearMap).SeparatingLeft ↔ ω.SeparatingLeft :=
  forall_congr' fun x ↦
    imp_congr_left (forall_congr' fun y ↦ scalarizePairing_eq_zero_iff ω ι x y)

/-- Under $\iota : \mathbb{Z}_p(1)_L \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$, $B_\iota$ is
right-separating if and only if $\omega$ is right-separating. -/
@[simp, grind =]
theorem separatingRight_scalarizePairing_iff (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (ι : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) :
    (scalarizePairing ω ι.toLinearMap).SeparatingRight ↔ ω.SeparatingRight :=
  forall_congr' fun y ↦
    imp_congr_left (forall_congr' fun x ↦ scalarizePairing_eq_zero_iff ω ι x y)

/-- Under $\iota : \mathbb{Z}_p(1)_L \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$, $B_\iota$ is
nondegenerate if and only if $\omega$ is both left- and right-separating. -/
@[simp, grind =]
theorem nondegenerate_scalarizePairing_iff (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L)
    (ι : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) :
    (scalarizePairing ω ι.toLinearMap).Nondegenerate ↔ ω.SeparatingLeft ∧ ω.SeparatingRight :=
  and_congr (separatingLeft_scalarizePairing_iff ω ι) (separatingRight_scalarizePairing_iff ω ι)

end Scalarization

/-- Over $\overline{K}$ for any field $K$ in which $p \neq 0$, $\mathbb{Z}_p(1)_{\overline{K}}$ is
$\mathbb{Z}_p$-linearly isomorphic to $\mathbb{Z}_p$. -/
theorem nonempty_linearEquiv_algebraicClosure (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [NeZero (p : K)] : Nonempty (PadicTateTwist p (AlgebraicClosure K) ≃ₗ[ℤ_[p]] ℤ_[p]) :=
  nonempty_linearEquiv p (AlgebraicClosure K)

section GaloisEquivariantDefs

/-- The $p$-adic cyclotomic character $\chi_{\mathrm{cyc}, p} : \mathrm{Gal}(L/F) \to
\mathbb{Z}_p^\times$, restricting `cyclotomicCharacter L p` to $F$-algebra automorphisms. -/
@[expose] noncomputable def galCyclotomicCharacter (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [Field L]
    [Algebra F L] : Gal(L/F) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/F) L)

/-- Definitional equality unfolding `galCyclotomicCharacter`. -/
theorem galCyclotomicCharacter_def (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [Field L]
    [Algebra F L] : galCyclotomicCharacter p F L =
      (cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/F) L) := rfl

/-- Evaluating `galCyclotomicCharacter p F L` at $\sigma \in \mathrm{Gal}(L/F)$ applies
`cyclotomicCharacter L p` to `σ.toRingEquiv`. -/
@[simp, grind =]
theorem galCyclotomicCharacter_apply {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : Gal(L/F)) :
    galCyclotomicCharacter p F L σ = cyclotomicCharacter L p σ.toRingEquiv := rfl

/-- A $\mathbb{Z}_p$-bilinear pairing $\omega : M \times M \to \mathbb{Z}_p(1)_L$ is
*Galois-equivariant* over $F$ if $\omega(\sigma \cdot x, \sigma \cdot y) = \sigma(\omega(x, y))$ for
all $\sigma \in \mathrm{Gal}(L/F)$ and $x, y \in M$. -/
@[expose] def IsGaloisEquivariantPairing {p : ℕ} [Fact p.Prime] (F : Type*) {L M : Type*}
    [Field F] [Field L] [Algebra F L] [AddCommMonoid M] [Module ℤ_[p] M]
    [DistribMulAction Gal(L/F) M] (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L) : Prop :=
  ∀ (σ : Gal(L/F)) (x y : M), ω (σ • x) (σ • y) = galoisRepresentation (F := F) σ (ω x y)

end GaloisEquivariantDefs

section GaloisEquivariant

variable {p : ℕ} [Fact p.Prime] {F L M : Type*} [Field F] [Field L] [Algebra F L]
  [AddCommMonoid M] [Module ℤ_[p] M] [DistribMulAction Gal(L/F) M]

/-- Definitional equality unfolding `IsGaloisEquivariantPairing`. -/
theorem isGaloisEquivariantPairing_def (ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L) :
    IsGaloisEquivariantPairing F ω =
      ∀ (σ : Gal(L/F)) (x y : M),
        ω (σ • x) (σ • y) = galoisRepresentation (F := F) σ (ω x y) := rfl

variable {ω : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] PadicTateTwist p L}

/-- Pointwise characterization of `IsGaloisEquivariantPairing`. -/
theorem isGaloisEquivariantPairing_iff : IsGaloisEquivariantPairing F ω ↔
    ∀ (σ : Gal(L/F)) (x y : M), ω (σ • x) (σ • y) = galoisRepresentation (F := F) σ (ω x y) :=
  Iff.rfl

/-- Evaluating a Galois-equivariant pairing on $\mathrm{Gal}(L/F)$-translates applies the Tate-twist
Galois representation to $\omega(x, y)$. -/
@[grind =>]
protected theorem IsGaloisEquivariantPairing.apply (hω : IsGaloisEquivariantPairing F ω)
    (σ : Gal(L/F)) (x y : M) : ω (σ • x) (σ • y) = galoisRepresentation (F := F) σ (ω x y) :=
  hω σ x y

/-- Every Galois-equivariant pairing $\omega : M \times M \to \mathbb{Z}_p(1)_L$ satisfies
$\omega(\sigma \cdot x, \sigma \cdot y) = \chi_{\mathrm{cyc}, p}(\sigma) \cdot \omega(x, y)$. -/
theorem IsGaloisEquivariantPairing.apply_eq_cyclotomic_smul
    (hω : IsGaloisEquivariantPairing F ω) (σ : Gal(L/F)) (x y : M) :
    ω (σ • x) (σ • y) = (galCyclotomicCharacter p F L σ : ℤ_[p]) • ω x y := by
  rw [hω.apply, galoisRepresentation_apply_eq_smul, galCyclotomicCharacter_apply]

/-- Specialization of `apply_eq_cyclotomic_smul` to $L = \overline{K}$. -/
theorem IsGaloisEquivariantPairing.apply_eq_cyclotomic_smul_algebraicClosure
    {K N : Type*} [Field K] [AddCommMonoid N] [Module ℤ_[p] N]
    [DistribMulAction Gal(AlgebraicClosure K/K) N]
    {ω' : N →ₗ[ℤ_[p]] N →ₗ[ℤ_[p]] PadicTateTwist p (AlgebraicClosure K)}
    (hω' : IsGaloisEquivariantPairing K ω') (σ : Gal(AlgebraicClosure K/K)) (x y : N) :
    ω' (σ • x) (σ • y) =
      (galCyclotomicCharacter p K (AlgebraicClosure K) σ : ℤ_[p]) • ω' x y :=
  hω'.apply_eq_cyclotomic_smul σ x y

/-- Scalarizing a Galois-equivariant pairing $\omega$ along any $\mathbb{Z}_p$-linear map
$\varphi : \mathbb{Z}_p(1)_L \to \mathbb{Z}_p$ yields a $\chi_{\mathrm{cyc}, p}$-twisted
$\mathrm{Gal}(L/F)$-equivariant bilinear form, with multiplier $\chi_{\mathrm{cyc}, p}$ independent
of $\varphi$. -/
theorem IsGaloisEquivariantPairing.isTwistedEquivariant_scalarizePairing
    (hω : IsGaloisEquivariantPairing F ω) (φ : PadicTateTwist p L →ₗ[ℤ_[p]] ℤ_[p]) :
    IsTwistedEquivariant (scalarizePairing ω φ) (galCyclotomicCharacter p F L) := by
  rw [isTwistedEquivariant_iff]
  intro σ x y
  rw [scalarizePairing_apply, hω.apply_eq_cyclotomic_smul, map_smul, scalarizePairing_apply,
    smul_eq_mul]

/-- Specialization of `isTwistedEquivariant_scalarizePairing` to $L = \overline{K}$. -/
theorem IsGaloisEquivariantPairing.isTwistedEquivariant_scalarizePairing_algebraicClosure
    {K N : Type*} [Field K] [AddCommMonoid N] [Module ℤ_[p] N]
    [DistribMulAction Gal(AlgebraicClosure K/K) N]
    {ω' : N →ₗ[ℤ_[p]] N →ₗ[ℤ_[p]] PadicTateTwist p (AlgebraicClosure K)}
    (hω' : IsGaloisEquivariantPairing K ω')
    (φ : PadicTateTwist p (AlgebraicClosure K) →ₗ[ℤ_[p]] ℤ_[p]) :
    IsTwistedEquivariant (scalarizePairing ω' φ)
      (galCyclotomicCharacter p K (AlgebraicClosure K)) :=
  hω'.isTwistedEquivariant_scalarizePairing φ

/-- Induced homomorphism $\mathrm{Gal}(L/F) \to \mathrm{GAut}_{\mathbb{Z}_p}(M, B_\varphi)$ into the
bundled similitude group of $B_\varphi = \varphi \circ \omega$. -/
@[expose] noncomputable def IsGaloisEquivariantPairing.toSimilitudeGroup
    [SMulCommClass Gal(L/F) ℤ_[p] M]
    (hω : IsGaloisEquivariantPairing F ω) (φ : PadicTateTwist p L →ₗ[ℤ_[p]] ℤ_[p]) :
    Gal(L/F) →* similitudeGroup (scalarizePairing ω φ) :=
  (hω.isTwistedEquivariant_scalarizePairing φ).toSimilitudeGroup

/-- Composing `similitudeMultiplier` with `hω.toSimilitudeGroup φ` recovers
`galCyclotomicCharacter` for every functional $\varphi$. -/
theorem IsGaloisEquivariantPairing.similitudeMultiplier_comp_toSimilitudeGroup
    [SMulCommClass Gal(L/F) ℤ_[p] M]
    (hω : IsGaloisEquivariantPairing F ω) (φ : PadicTateTwist p L →ₗ[ℤ_[p]] ℤ_[p]) :
    (similitudeMultiplier (scalarizePairing ω φ)).comp (hω.toSimilitudeGroup φ) =
      galCyclotomicCharacter p F L :=
  PaperLib.LinearMap.BilinForm.similitudeMultiplier_comp_toSimilitudeGroup
    (hω.isTwistedEquivariant_scalarizePairing φ)

end GaloisEquivariant

/-! ### 2. Concrete Tate-plane witnesses on `ℤ_[p] × PadicTateTwist p L` -/

section TatePlaneWitnesses

/-- Canonical alternating $\mathbb{Z}_p$-bilinear pairing
$\omega((x_1, t_1), (x_2, t_2)) = x_2 \bullet t_1 - x_1 \bullet t_2$ on
$\mathbb{Z}_p \times \mathbb{Z}_p(1)_L$ taking values in $\mathbb{Z}_p(1)_L$. -/
@[expose] noncomputable def tatePlanePairing {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L] :
    (ℤ_[p] × PadicTateTwist p L) →ₗ[ℤ_[p]] (ℤ_[p] × PadicTateTwist p L) →ₗ[ℤ_[p]]
      PadicTateTwist p L :=
  LinearMap.mk₂ ℤ_[p] (fun x y ↦ y.1 • x.2 - x.1 • y.2)
    (fun x x' y ↦ by simp only [Prod.fst_add, Prod.snd_add, smul_add, add_smul]; abel)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_comm c, ← mul_smul, smul_sub])
    (fun x y y' ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul, smul_add]; abel)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_smul, smul_sub, mul_comm x.1 c])

/-- Definitional formula for `tatePlanePairing` as a function of two pairs in
$\mathbb{Z}_p \times \mathbb{Z}_p(1)_L$. -/
theorem tatePlanePairing_def {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L] :
    (fun x y : ℤ_[p] × PadicTateTwist p L ↦ tatePlanePairing x y) =
      fun x y ↦ y.1 • x.2 - x.1 • y.2 := rfl

/-- Evaluating `tatePlanePairing` on $x, y \in \mathbb{Z}_p \times \mathbb{Z}_p(1)_L$ gives
$y_1 \bullet x_2 - x_1 \bullet y_2$. -/
@[simp, grind =]
theorem tatePlanePairing_apply {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L]
    (x y : ℤ_[p] × PadicTateTwist p L) : tatePlanePairing x y = y.1 • x.2 - x.1 • y.2 := rfl

/-- `tatePlanePairing` on $\mathbb{Z}_p \times \mathbb{Z}_p(1)_L$ is alternating. -/
theorem isAlt_tatePlanePairing {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L] :
    (tatePlanePairing (p := p) (L := L)).IsAlt := fun x ↦ sub_self (x.1 • x.2)

/-- When $L$ has enough $p^n$-th roots of unity for all $n$, `tatePlanePairing` is
left-separating. -/
theorem separatingLeft_tatePlanePairing {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L]
    [∀ n : ℕ, HasEnoughRootsOfUnity L (p ^ n)] :
    (tatePlanePairing (p := p) (L := L)).SeparatingLeft := by
  obtain ⟨e⟩ := nonempty_linearEquiv p L
  intro x hx
  have hx2 : x.2 = 0 := by simpa using hx (1, 0)
  exact Prod.ext (by simpa [hx2] using congrArg e (hx (0, e.symm 1))) hx2

/-- When $L$ has enough $p^n$-th roots of unity for all $n$, `tatePlanePairing` is
right-separating. -/
theorem separatingRight_tatePlanePairing {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L]
    [∀ n : ℕ, HasEnoughRootsOfUnity L (p ^ n)] :
    (tatePlanePairing (p := p) (L := L)).SeparatingRight := by
  obtain ⟨e⟩ := nonempty_linearEquiv p L
  intro y hy
  have hy2 : y.2 = 0 := by simpa using hy (1, 0)
  exact Prod.ext (by simpa [hy2] using congrArg e (hy (0, e.symm 1))) hy2

/-- When $L$ has enough $p^n$-th roots of unity for all $n$, `tatePlanePairing` is nondegenerate. -/
theorem nondegenerate_tatePlanePairing {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L]
    [∀ n : ℕ, HasEnoughRootsOfUnity L (p ^ n)] :
    (tatePlanePairing (p := p) (L := L)).Nondegenerate :=
  ⟨separatingLeft_tatePlanePairing, separatingRight_tatePlanePairing⟩

namespace TatePlaneAction

/-- Scoped $\mathrm{Gal}(L/F)$-action on $\mathbb{Z}_p \times \mathbb{Z}_p(1)_L$ fixing the first
factor and acting via `galoisRepresentation` on $\mathbb{Z}_p(1)_L$. -/
@[instance_reducible]
noncomputable scoped instance (priority := 10000) instSMulGal
    {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F] [Field L] [Algebra F L] :
    SMul Gal(L/F) (ℤ_[p] × PadicTateTwist p L) where
  smul σ x := (x.1, galoisRepresentation (F := F) σ x.2)

/-- Distributive multiplicative action of $\mathrm{Gal}(L/F)$ on
$\mathbb{Z}_p \times \mathbb{Z}_p(1)_L$ via $(x_1, t_1) \mapsto (x_1, \sigma(t_1))$. -/
@[instance_reducible]
noncomputable scoped instance (priority := 10000) instDistribMulActionGal
    {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F] [Field L] [Algebra F L] :
    DistribMulAction Gal(L/F) (ℤ_[p] × PadicTateTwist p L) where
  smul := (· • ·)
  one_smul x := Prod.ext rfl (by
    change galoisRepresentation (F := F) 1 x.2 = x.2; rw [map_one, one_apply_eq_self])
  mul_smul σ τ x := Prod.ext rfl (by
    change galoisRepresentation (F := F) (σ * τ) x.2 =
      galoisRepresentation (F := F) σ (galoisRepresentation (F := F) τ x.2)
    rw [map_mul, mul_apply_eq_comp])
  smul_zero σ := Prod.ext rfl (map_zero _)
  smul_add σ x y := Prod.ext rfl (map_add _ _ _)

/-- Under `TatePlaneAction`, the $\mathrm{Gal}(L/F)$-action commutes with $\mathbb{Z}_p$-scalars. -/
scoped instance (priority := 10000) instSMulCommClassGal
    {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F] [Field L] [Algebra F L] :
    SMulCommClass Gal(L/F) ℤ_[p] (ℤ_[p] × PadicTateTwist p L) where
  smul_comm σ r x := Prod.ext rfl (map_smul (galoisRepresentation (F := F) σ) r x.2)

end TatePlaneAction

section PositiveWitness

open scoped TatePlaneAction

/-- Positive witness: with $\mathrm{Gal}(L/F)$ acting trivially on $\mathbb{Z}_p$ and via
`galoisRepresentation` on $\mathbb{Z}_p(1)_L$, `tatePlanePairing` is Galois-equivariant. -/
theorem isGaloisEquivariantPairing_tatePlanePairing {p : ℕ} [Fact p.Prime] {F L : Type*}
    [Field F] [Field L] [Algebra F L] :
    IsGaloisEquivariantPairing F (tatePlanePairing (p := p) (L := L)) := by
  intro σ x y
  change tatePlanePairing (x.1, galoisRepresentation (F := F) σ x.2)
      (y.1, galoisRepresentation (F := F) σ y.2) =
    galoisRepresentation (F := F) σ (tatePlanePairing x y)
  simp only [tatePlanePairing_apply, map_sub, map_smul]

end PositiveWitness

namespace TatePlaneTrivialAction

/-- Scoped trivial $\mathrm{Gal}(L/F)$-action on $\mathbb{Z}_p \times \mathbb{Z}_p(1)_L$, providing
a negative witness for `IsGaloisEquivariantPairing`. -/
@[instance_reducible]
noncomputable scoped instance (priority := 10000) instSMulGalTrivial
    {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F] [Field L] [Algebra F L] :
    SMul Gal(L/F) (ℤ_[p] × PadicTateTwist p L) where
  smul _ x := x

/-- Distributive multiplicative action structure for `instSMulGalTrivial`. -/
@[instance_reducible]
noncomputable scoped instance (priority := 10000) instDistribMulActionGalTrivial
    {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F] [Field L] [Algebra F L] :
    DistribMulAction Gal(L/F) (ℤ_[p] × PadicTateTwist p L) where
  smul := (· • ·)
  one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_zero _ := rfl; smul_add _ _ _ := rfl

end TatePlaneTrivialAction

section NegativeWitness

open scoped TatePlaneTrivialAction

/-- Negative witness over $\overline{\mathbb{Q}}/\mathbb{Q}$: under the trivial Galois action on
$\mathbb{Z}_p \times \mathbb{Z}_p(1)_{\overline{\mathbb{Q}}}$, `tatePlanePairing` is not
Galois-equivariant because $\chi_{\mathrm{cyc}, p}$ attains $-1 \neq 1$. -/
theorem not_isGaloisEquivariantPairing_tatePlanePairing_trivial (p : ℕ) [Fact p.Prime] :
    ¬ IsGaloisEquivariantPairing ℚ (tatePlanePairing (p := p) (L := AlgebraicClosure ℚ)) := by
  intro hω
  obtain ⟨e⟩ := nonempty_linearEquiv_algebraicClosure p ℚ
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p (-1 : ℤ_[p]ˣ)
  let σ' : Gal(AlgebraicClosure ℚ/ℚ) := σ
  have hcyc : galCyclotomicCharacter p ℚ (AlgebraicClosure ℚ) σ' = -1 := by
    rw [galCyclotomicCharacter_apply, ← hσ, localCyclotomicCharacter_apply]
  have hact1 : σ' • ((0, e.symm 1) : ℤ_[p] × PadicTateTwist p (AlgebraicClosure ℚ)) =
      (0, e.symm 1) := rfl
  have hact2 : σ' • ((1, 0) : ℤ_[p] × PadicTateTwist p (AlgebraicClosure ℚ)) = (1, 0) := rfl
  have heq := congrArg e (hω.apply_eq_cyclotomic_smul σ' (0, e.symm 1) (1, 0))
  rw [hact1, hact2, hcyc] at heq
  simp only [tatePlanePairing_apply, one_smul, zero_smul, sub_zero, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, Units.val_neg, Units.val_one] at heq
  exact two_ne_zero (by linear_combination heq : (2 : ℤ_[p]) = 0)

end NegativeWitness

end TatePlaneWitnesses

end PaperLib.PadicTateTwist

/-! ### 3. $p$-adic and profinite cyclotomic Galois symplectic actions -/

namespace PaperLib

open TauCeti (GLSymplectic zHat localCyclotomicCharacter continuousLocalCyclotomicCharacter
  localCyclotomicCharacter_apply absoluteGaloisGroupRestrictEquiv
  profiniteCyclotomicCharacter map_component_profiniteCyclotomicCharacter
  abelianizedLocalCyclotomicCharacter abelianizedLocalCyclotomicCharacter_mk
  localCyclotomicCharacter_mapOfAlgebra localCyclotomicCharacter_map
  surjective_localCyclotomicCharacter_rat surjective_localCyclotomicCharacter_ratPadic
)

/-- Since $\mathbb{Z}_p$ has characteristic zero for every prime $p$ (including $p = 2$), the unit
$-1 \in \mathbb{Z}_p^\times$ is distinct from $1 \in \mathbb{Z}_p^\times$. -/
theorem neg_one_ne_one_padicInt_units (p : ℕ) [Fact p.Prime] : (-1 : ℤ_[p]ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ℤ_[p]) = 1 := congrArg Units.val h
  exact two_ne_zero (by linear_combination -hval : (2 : ℤ_[p]) = 0)

/-- Over any separably closed field $K$, `localCyclotomicCharacter p K` is $1$. -/
theorem localCyclotomicCharacter_eq_one_of_isSepClosed (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [IsSepClosed K] : localCyclotomicCharacter p K = 1 := by
  have : Subsingleton (Field.absoluteGaloisGroup K) :=
    (absoluteGaloisGroupRestrictEquiv K).toEquiv.subsingleton
  ext σ
  rw [Subsingleton.elim σ 1, map_one, MonoidHom.one_apply]

namespace GLGeneralSymplectic

open PaperLib (GLGeneralSymplectic)
open PaperLib.GLGeneralSymplectic
  (continuousMap continuousMultiplier continuousMultiplier_apply continuousSiegelSection
    det_eq_multiplier_pow map mem_GLSymplectic_iff_multiplier_eq_one multiplier multiplier_map
    multiplier_siegelSection siegelSection)

section Definitions

/-- A continuous homomorphism $\rho : G_K \to_{\mathrm{t}*} \mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$
is a *$p$-adic cyclotomic Galois symplectic action* over $K$ if its similitude multiplier character
equals `TauCeti.localCyclotomicCharacter p K`. -/
@[expose] def IsPadicCyclotomicAction (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    (ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]) : Prop :=
  ∀ σ : Field.absoluteGaloisGroup K, multiplier l ℤ_[p] (ρ σ) = localCyclotomicCharacter p K σ

/-- Definitional equality unfolding `IsPadicCyclotomicAction`. -/
theorem isPadicCyclotomicAction_def (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    (ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]) :
    IsPadicCyclotomicAction p K ρ =
      ∀ σ, multiplier l ℤ_[p] (ρ σ) = localCyclotomicCharacter p K σ := rfl

/-- Pointwise characterization of `IsPadicCyclotomicAction`. -/
theorem isPadicCyclotomicAction_iff {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]} :
    IsPadicCyclotomicAction p K ρ ↔
      ∀ σ, multiplier l ℤ_[p] (ρ σ) = localCyclotomicCharacter p K σ := Iff.rfl

/-- Characterization of `IsPadicCyclotomicAction` via continuous homomorphism composition:
`(continuousMultiplier l ℤ_[p]).comp ρ = continuousLocalCyclotomicCharacter p K`. -/
theorem isPadicCyclotomicAction_iff_comp {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]} :
    IsPadicCyclotomicAction p K ρ ↔
      (continuousMultiplier l ℤ_[p]).comp ρ = continuousLocalCyclotomicCharacter p K :=
  ⟨fun h ↦ ContinuousMonoidHom.ext fun σ ↦ by simpa using h σ,
    fun h σ ↦ by simpa using DFunLike.congr_fun h σ⟩

/-- Evaluating `multiplier` on $\rho(\sigma)$ for a $p$-adic cyclotomic Galois symplectic action
recovers `localCyclotomicCharacter p K σ`. -/
@[grind =>]
theorem IsPadicCyclotomicAction.multiplier_eq {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p K ρ) (σ : Field.absoluteGaloisGroup K) :
    multiplier l ℤ_[p] (ρ σ) = localCyclotomicCharacter p K σ := hρ σ

/-- Canonical Siegel $p$-adic cyclotomic Galois symplectic action
$s_l \circ \chi_{\mathrm{cyc}, p}$ into $\mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$. -/
@[expose] noncomputable def siegelPadicCyclotomicAction (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p] :=
  (continuousSiegelSection l ℤ_[p]).comp (continuousLocalCyclotomicCharacter p K)

/-- Definitional equality unfolding `siegelPadicCyclotomicAction`. -/
theorem siegelPadicCyclotomicAction_def (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] : siegelPadicCyclotomicAction l p K =
      (continuousSiegelSection l ℤ_[p]).comp (continuousLocalCyclotomicCharacter p K) := rfl

/-- Evaluating `siegelPadicCyclotomicAction l p K` at $\sigma \in G_K$ applies `siegelSection` to
`localCyclotomicCharacter p K σ`. -/
@[simp, grind =]
theorem siegelPadicCyclotomicAction_apply (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] (σ : Field.absoluteGaloisGroup K) :
    siegelPadicCyclotomicAction l p K σ =
      siegelSection l ℤ_[p] (localCyclotomicCharacter p K σ) := by
  rw [siegelPadicCyclotomicAction_def, ContinuousMonoidHom.comp_toFun,
    continuousSiegelSection_apply, continuousLocalCyclotomicCharacter_apply]

/-- `siegelPadicCyclotomicAction l p K` is a $p$-adic cyclotomic Galois symplectic action whenever
$l$ is nonempty. -/
theorem isPadicCyclotomicAction_siegelPadicCyclotomicAction (l : Type*) [DecidableEq l] [Fintype l]
    [Nonempty l] (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    IsPadicCyclotomicAction p K (siegelPadicCyclotomicAction l p K) :=
  fun σ ↦ by rw [siegelPadicCyclotomicAction_apply, multiplier_siegelSection]

/-- Over a characteristic-zero field $K$, a continuous homomorphism
$\widehat{\rho} : G_K \to_{\mathrm{t}*} \mathrm{GSp}(l \oplus l, \widehat{\mathbb{Z}})$ is a
*profinite cyclotomic Galois symplectic action* if its similitude multiplier character equals
`TauCeti.profiniteCyclotomicCharacter K`. -/
@[expose] def IsProfiniteCyclotomicAction (K : Type*) [Field K] [CharZero K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    (ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l (Additive zHat)) : Prop :=
  ∀ σ : Field.absoluteGaloisGroup K,
    multiplier l (Additive zHat) (ρ σ) = profiniteCyclotomicCharacter K σ

/-- Definitional equality unfolding `IsProfiniteCyclotomicAction`. -/
theorem isProfiniteCyclotomicAction_def (K : Type*) [Field K] [CharZero K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    (ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l (Additive zHat)) :
    IsProfiniteCyclotomicAction K ρ =
      ∀ σ, multiplier l (Additive zHat) (ρ σ) = profiniteCyclotomicCharacter K σ := rfl

/-- Pointwise characterization of `IsProfiniteCyclotomicAction`. -/
theorem isProfiniteCyclotomicAction_iff {K : Type*} [Field K] [CharZero K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l (Additive zHat)} :
    IsProfiniteCyclotomicAction K ρ ↔
      ∀ σ, multiplier l (Additive zHat) (ρ σ) = profiniteCyclotomicCharacter K σ := Iff.rfl

/-- Characterization of `IsProfiniteCyclotomicAction` via continuous homomorphism composition:
`(continuousMultiplier l (Additive zHat)).comp ρ = profiniteCyclotomicCharacter K`. -/
theorem isProfiniteCyclotomicAction_iff_comp {K : Type*} [Field K] [CharZero K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l (Additive zHat)} :
    IsProfiniteCyclotomicAction K ρ ↔
      (continuousMultiplier l (Additive zHat)).comp ρ = profiniteCyclotomicCharacter K :=
  ⟨fun h ↦ ContinuousMonoidHom.ext fun σ ↦ by simpa using h σ,
    fun h σ ↦ by simpa using DFunLike.congr_fun h σ⟩

/-- Evaluating `multiplier` on $\widehat{\rho}(\sigma)$ for a profinite cyclotomic Galois symplectic
action recovers `profiniteCyclotomicCharacter K σ`. -/
@[grind =>]
theorem IsProfiniteCyclotomicAction.multiplier_eq {K : Type*} [Field K] [CharZero K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l (Additive zHat)}
    (hρ : IsProfiniteCyclotomicAction K ρ) (σ : Field.absoluteGaloisGroup K) :
    multiplier l (Additive zHat) (ρ σ) = profiniteCyclotomicCharacter K σ := hρ σ

/-- Canonical Siegel profinite cyclotomic Galois symplectic action
$s_l \circ \widehat{\chi}_{\mathrm{cyc}}$ over a characteristic-zero field $K$. -/
@[expose] noncomputable def siegelProfiniteCyclotomicAction (l : Type*) [DecidableEq l] [Fintype l]
    (K : Type*) [Field K] [CharZero K] :
    Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l (Additive zHat) :=
  (continuousSiegelSection l (Additive zHat)).comp (profiniteCyclotomicCharacter K)

/-- Definitional equality unfolding `siegelProfiniteCyclotomicAction`. -/
theorem siegelProfiniteCyclotomicAction_def (l : Type*) [DecidableEq l] [Fintype l]
    (K : Type*) [Field K] [CharZero K] : siegelProfiniteCyclotomicAction l K =
      (continuousSiegelSection l (Additive zHat)).comp (profiniteCyclotomicCharacter K) := rfl

/-- Evaluating `siegelProfiniteCyclotomicAction l K` at $\sigma \in G_K$ applies `siegelSection` to
`profiniteCyclotomicCharacter K σ`. -/
@[simp, grind =]
theorem siegelProfiniteCyclotomicAction_apply (l : Type*) [DecidableEq l] [Fintype l]
    (K : Type*) [Field K] [CharZero K] (σ : Field.absoluteGaloisGroup K) :
    siegelProfiniteCyclotomicAction l K σ =
      siegelSection l (Additive zHat) (profiniteCyclotomicCharacter K σ) := by
  rw [siegelProfiniteCyclotomicAction_def, ContinuousMonoidHom.comp_toFun,
    continuousSiegelSection_apply]

/-- `siegelProfiniteCyclotomicAction l K` is a profinite cyclotomic Galois symplectic action
whenever $l$ is nonempty. -/
theorem isProfiniteCyclotomicAction_siegelProfiniteCyclotomicAction (l : Type*) [DecidableEq l]
    [Fintype l] [Nonempty l] (K : Type*) [Field K] [CharZero K] :
    IsProfiniteCyclotomicAction K (siegelProfiniteCyclotomicAction l K) :=
  fun σ ↦ by rw [siegelProfiniteCyclotomicAction_apply, multiplier_siegelSection]

end Definitions

/-! ### 4. Component compatibility, symplectic kernel, abelianization, and base change -/

section PropertiesAndBaseChange

/-- Component compatibility: over any characteristic-zero field $K$, projecting a profinite
cyclotomic Galois symplectic action $\widehat{\rho}$ along `zHat.component ℓ` yields an
$\ell$-adic cyclotomic Galois symplectic action. -/
theorem IsProfiniteCyclotomicAction.comp_component {K : Type*} [Field K] [CharZero K]
    {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l (Additive zHat)}
    (hρ : IsProfiniteCyclotomicAction K ρ) (ℓ : ℕ) [Fact ℓ.Prime] :
    IsPadicCyclotomicAction ℓ K
      ((continuousMap (zHat.component ℓ) (zHat.continuous_component ℓ)).comp ρ) := by
  intro σ
  rw [ContinuousMonoidHom.comp_toFun, continuousMap_apply, multiplier_map, hρ.multiplier_eq]
  exact map_component_profiniteCyclotomicCharacter K ℓ σ

section PadicProperties

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
  {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]}

/-- Under a $p$-adic cyclotomic Galois symplectic action $\rho$, $\rho(\sigma)$ lies in
$\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$ if and only if $\chi_{\mathrm{cyc}, p}(\sigma) = 1$. -/
theorem IsPadicCyclotomicAction.mem_GLSymplectic_iff (hρ : IsPadicCyclotomicAction p K ρ)
    {σ : Field.absoluteGaloisGroup K} :
    (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] ↔ localCyclotomicCharacter p K σ = 1 := by
  rw [mem_GLSymplectic_iff_multiplier_eq_one, hρ.multiplier_eq]

/-- Under a $p$-adic cyclotomic Galois symplectic action $\rho$, $\rho(G_K) \subseteq
\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$ if and only if $\chi_{\mathrm{cyc}, p} = 1$. -/
theorem IsPadicCyclotomicAction.forall_mem_GLSymplectic_iff (hρ : IsPadicCyclotomicAction p K ρ) :
    (∀ σ : Field.absoluteGaloisGroup K, (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p]) ↔
      localCyclotomicCharacter p K = 1 := by
  rw [MonoidHom.ext_iff]
  exact forall_congr' fun σ ↦ hρ.mem_GLSymplectic_iff

/-- Every element in $\overline{[G_K, G_K]}$ acts symplectically under any $p$-adic cyclotomic
Galois symplectic action $\rho$. -/
theorem IsPadicCyclotomicAction.topologicalClosure_commutator_mem_GLSymplectic
    (hρ : IsPadicCyclotomicAction p K ρ) {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) :
    (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] := by
  rw [hρ.mem_GLSymplectic_iff]
  simpa using MonoidHom.mem_ker.mp
    (TopologicalAbelianization.topologicalClosure_commutator_le_ker
      (continuousLocalCyclotomicCharacter p K) hσ)

/-- The continuous multiplier composite $\mu \circ \rho$ of a $p$-adic cyclotomic Galois symplectic
action descends to `Field.absoluteGaloisGroupAbelianization K` as
`TauCeti.abelianizedLocalCyclotomicCharacter p K`. -/
theorem IsPadicCyclotomicAction.lift_comp_continuousMultiplier
    (hρ : IsPadicCyclotomicAction p K ρ) :
    TopologicalAbelianization.lift ((continuousMultiplier l ℤ_[p]).comp ρ) =
      abelianizedLocalCyclotomicCharacter p K :=
  TopologicalAbelianization.hom_ext fun σ ↦ by
    rw [TopologicalAbelianization.lift_mk, abelianizedLocalCyclotomicCharacter_mk,
      ContinuousMonoidHom.comp_toFun, continuousMultiplier_apply, hρ.multiplier_eq]

/-- Determinant formula $\det(\rho(\sigma)) = \chi_{\mathrm{cyc}, p}(\sigma)^{|l|}$ for a $p$-adic
cyclotomic Galois symplectic action. -/
theorem IsPadicCyclotomicAction.det_eq_cyclotomic_pow (hρ : IsPadicCyclotomicAction p K ρ)
    (σ : Field.absoluteGaloisGroup K) :
    Matrix.GeneralLinearGroup.det (ρ σ : GL (l ⊕ l) ℤ_[p]) =
      localCyclotomicCharacter p K σ ^ Fintype.card l := by
  rw [det_eq_multiplier_pow, hρ.multiplier_eq]

/-- Field-extension functoriality along a compatible algebraic closure tower: pulling back $\rho$
along `Field.absoluteGaloisGroup.mapOfAlgebra K L` yields a $p$-adic cyclotomic Galois symplectic
action of $G_L$. -/
theorem IsPadicCyclotomicAction.comp_mapOfAlgebra (hρ : IsPadicCyclotomicAction p K ρ)
    (L : Type*) [Field L] [Algebra K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] :
    IsPadicCyclotomicAction p L (ρ.comp (Field.absoluteGaloisGroup.mapOfAlgebra K L)) := fun τ ↦ by
  rw [ContinuousMonoidHom.comp_toFun, hρ.multiplier_eq, localCyclotomicCharacter_mapOfAlgebra]

/-- Multiplier image containment under base change along
`Field.absoluteGaloisGroup.mapOfAlgebra K L`. -/
theorem IsPadicCyclotomicAction.range_multiplier_comp_mapOfAlgebra_le
    (hρ : IsPadicCyclotomicAction p K ρ) (L : Type*) [Field L] [Algebra K L]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] :
    ((multiplier l ℤ_[p]).comp
      (ρ.comp (Field.absoluteGaloisGroup.mapOfAlgebra K L)).toMonoidHom).range ≤
      ((multiplier l ℤ_[p]).comp ρ.toMonoidHom).range := by
  rintro _ ⟨τ, rfl⟩
  refine ⟨Field.absoluteGaloisGroup.mapOfAlgebra K L τ, ?_⟩
  change multiplier l ℤ_[p] (ρ (Field.absoluteGaloisGroup.mapOfAlgebra K L τ)) =
    multiplier l ℤ_[p] ((ρ.comp (Field.absoluteGaloisGroup.mapOfAlgebra K L)) τ)
  rw [hρ.multiplier_eq, (hρ.comp_mapOfAlgebra L).multiplier_eq,
    localCyclotomicCharacter_mapOfAlgebra]

/-- Field-extension functoriality along any ring homomorphism $f : K \to+* L$: pulling back $\rho$
along `Field.absoluteGaloisGroup.map f` yields a $p$-adic cyclotomic Galois symplectic action of
$G_L$. -/
theorem IsPadicCyclotomicAction.comp_map_field (hρ : IsPadicCyclotomicAction p K ρ)
    {L : Type*} [Field L] (f : K →+* L) :
    IsPadicCyclotomicAction p L (ρ.comp (Field.absoluteGaloisGroup.map f)) := fun τ ↦ by
  rw [ContinuousMonoidHom.comp_toFun, hρ.multiplier_eq, localCyclotomicCharacter_map]

/-- Multiplier image containment $\mu(\rho_L(G_L)) \subseteq \mu(\rho(G_K))$ under base change along
any ring homomorphism $f : K \to+* L$. -/
theorem IsPadicCyclotomicAction.range_multiplier_comp_map_field_le
    (hρ : IsPadicCyclotomicAction p K ρ) {L : Type*} [Field L] (f : K →+* L) :
    ((multiplier l ℤ_[p]).comp (ρ.comp (Field.absoluteGaloisGroup.map f)).toMonoidHom).range ≤
      ((multiplier l ℤ_[p]).comp ρ.toMonoidHom).range := by
  rintro _ ⟨τ, rfl⟩
  refine ⟨Field.absoluteGaloisGroup.map f τ, ?_⟩
  change multiplier l ℤ_[p] (ρ (Field.absoluteGaloisGroup.map f τ)) =
    multiplier l ℤ_[p] ((ρ.comp (Field.absoluteGaloisGroup.map f)) τ)
  rw [hρ.multiplier_eq, (hρ.comp_map_field f).multiplier_eq, localCyclotomicCharacter_map]

end PadicProperties

end PropertiesAndBaseChange

/-! ### 5. Arithmetic surjectivity over `ℚ` and `ℚ_[p]` and geometric contrast -/

section ArithmeticSurjectivityAndContrast

/-- Existence of $p$-adic cyclotomic Galois symplectic actions over every field $K$, prime $p$, and
nonempty finite index type $l$, witnessed by `siegelPadicCyclotomicAction l p K`. -/
theorem exists_isPadicCyclotomicAction (l : Type*) [DecidableEq l] [Fintype l] [Nonempty l]
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    ∃ ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p],
      IsPadicCyclotomicAction p K ρ :=
  ⟨siegelPadicCyclotomicAction l p K, isPadicCyclotomicAction_siegelPadicCyclotomicAction l p K⟩

section ArithmeticFields

variable {p : ℕ} [Fact p.Prime] {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]

/-- Over $\mathbb{Q}$, for every prime $p$ (including $p = 2$), the multiplier composite
$\sigma \mapsto \mu(\rho(\sigma))$ of any $p$-adic cyclotomic Galois symplectic action is
surjective onto $\mathbb{Z}_p^\times$. -/
theorem IsPadicCyclotomicAction.surjective_multiplier_rat
    {ρ : Field.absoluteGaloisGroup ℚ →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p ℚ ρ) :
    Function.Surjective (fun σ ↦ multiplier l ℤ_[p] (ρ σ)) := by
  simpa only [funext hρ.multiplier_eq] using surjective_localCyclotomicCharacter_rat p

/-- Over $\mathbb{Q}_p$, for every prime $p$ (including $p = 2$), the multiplier composite
$\sigma \mapsto \mu(\rho(\sigma))$ of any $p$-adic cyclotomic Galois symplectic action is
surjective onto $\mathbb{Z}_p^\times$. -/
theorem IsPadicCyclotomicAction.surjective_multiplier_ratPadic
    {ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p ℚ_[p] ρ) :
    Function.Surjective (fun σ ↦ multiplier l ℤ_[p] (ρ σ)) := by
  simpa only [funext hρ.multiplier_eq] using surjective_localCyclotomicCharacter_ratPadic p

/-- Over $\mathbb{Q}$, every $p$-adic cyclotomic Galois symplectic action admits $\sigma \in
G_{\mathbb{Q}}$ with multiplier $-1$ and $\rho(\sigma) \notin \mathrm{Sp}(l \oplus l,
\mathbb{Z}_p)$. -/
theorem IsPadicCyclotomicAction.exists_multiplier_eq_neg_one_rat
    {ρ : Field.absoluteGaloisGroup ℚ →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p ℚ ρ) :
    ∃ σ : Field.absoluteGaloisGroup ℚ,
      multiplier l ℤ_[p] (ρ σ) = -1 ∧ (ρ σ : GL (l ⊕ l) ℤ_[p]) ∉ GLSymplectic l ℤ_[p] := by
  obtain ⟨σ, hσ : multiplier l ℤ_[p] (ρ σ) = -1⟩ := hρ.surjective_multiplier_rat (-1)
  exact ⟨σ, hσ, by rw [mem_GLSymplectic_iff_multiplier_eq_one, hσ]; exact
    neg_one_ne_one_padicInt_units p⟩

/-- Over $\mathbb{Q}_p$, every $p$-adic cyclotomic Galois symplectic action admits $\sigma \in
G_{\mathbb{Q}_p}$ with multiplier $-1$ and $\rho(\sigma) \notin \mathrm{Sp}(l \oplus l,
\mathbb{Z}_p)$. -/
theorem IsPadicCyclotomicAction.exists_multiplier_eq_neg_one_ratPadic
    {ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p ℚ_[p] ρ) :
    ∃ σ : Field.absoluteGaloisGroup ℚ_[p],
      multiplier l ℤ_[p] (ρ σ) = -1 ∧ (ρ σ : GL (l ⊕ l) ℤ_[p]) ∉ GLSymplectic l ℤ_[p] := by
  obtain ⟨σ, hσ : multiplier l ℤ_[p] (ρ σ) = -1⟩ := hρ.surjective_multiplier_ratPadic (-1)
  exact ⟨σ, hσ, by rw [mem_GLSymplectic_iff_multiplier_eq_one, hσ]; exact
    neg_one_ne_one_padicInt_units p⟩

/-- Strict non-symplecticity over $\mathbb{Q}$: no $p$-adic cyclotomic Galois symplectic action of
$G_{\mathbb{Q}}$ has image contained in $\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$. -/
theorem IsPadicCyclotomicAction.not_forall_mem_GLSymplectic_rat
    {ρ : Field.absoluteGaloisGroup ℚ →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p ℚ ρ) :
    ¬ ∀ σ : Field.absoluteGaloisGroup ℚ, (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] := by
  obtain ⟨σ, -, hnot⟩ := hρ.exists_multiplier_eq_neg_one_rat
  exact fun hall ↦ hnot (hall σ)

/-- Strict non-symplecticity over $\mathbb{Q}_p$: no $p$-adic cyclotomic Galois symplectic action of
$G_{\mathbb{Q}_p}$ has image contained in $\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$. -/
theorem IsPadicCyclotomicAction.not_forall_mem_GLSymplectic_ratPadic
    {ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p ℚ_[p] ρ) :
    ¬ ∀ σ : Field.absoluteGaloisGroup ℚ_[p],
        (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] := by
  obtain ⟨σ, -, hnot⟩ := hρ.exists_multiplier_eq_neg_one_ratPadic
  exact fun hall ↦ hnot (hall σ)

end ArithmeticFields

section GeometricContrast

variable {l : Type*} [DecidableEq l] [Fintype l]

/-- Over any separably closed field $K$, every $p$-adic cyclotomic Galois symplectic action lands
entirely inside $\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$. -/
theorem IsPadicCyclotomicAction.mem_GLSymplectic_of_isSepClosed
    {p : ℕ} [Fact p.Prime] [Nonempty l] {K : Type*} [Field K] [IsSepClosed K]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p K ρ) (σ : Field.absoluteGaloisGroup K) :
    (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] :=
  hρ.forall_mem_GLSymplectic_iff.mpr (localCyclotomicCharacter_eq_one_of_isSepClosed p K) σ

/-- Over any algebraically closed field $K$, every $p$-adic cyclotomic Galois symplectic action
lands entirely inside $\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$. -/
theorem IsPadicCyclotomicAction.mem_GLSymplectic_of_isAlgClosed
    {p : ℕ} [Fact p.Prime] [Nonempty l] {K : Type*} [Field K] [IsAlgClosed K]
    {ρ : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p K ρ) (σ : Field.absoluteGaloisGroup K) :
    (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] :=
  hρ.mem_GLSymplectic_of_isSepClosed σ

/-- Over $\mathbb{C}$, every $p$-adic cyclotomic Galois symplectic action lands entirely inside
$\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$. -/
theorem IsPadicCyclotomicAction.mem_GLSymplectic_complex {p : ℕ} [Fact p.Prime] [Nonempty l]
    {ρ : Field.absoluteGaloisGroup ℂ →ₜ* GLGeneralSymplectic l ℤ_[p]}
    (hρ : IsPadicCyclotomicAction p ℂ ρ) (σ : Field.absoluteGaloisGroup ℂ) :
    (ρ σ : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] :=
  hρ.mem_GLSymplectic_of_isAlgClosed σ

/-- The trivial continuous homomorphism $1 : G_K \to_{\mathrm{t}*} \mathrm{GSp}(l \oplus l,
\mathbb{Z}_p)$ takes values in $\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$ over every field $K$. -/
theorem one_apply_mem_GLSymplectic (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (σ : Field.absoluteGaloisGroup K) :
    (((1 : Field.absoluteGaloisGroup K →ₜ* GLGeneralSymplectic l ℤ_[p]) σ :
      GLGeneralSymplectic l ℤ_[p]) : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p] := by
  change ((1 : GLGeneralSymplectic l ℤ_[p]) : GL (l ⊕ l) ℤ_[p]) ∈ GLSymplectic l ℤ_[p]
  rw [Subgroup.coe_one]
  exact Subgroup.one_mem (GLSymplectic l ℤ_[p])

/-- Negative witness over $\mathbb{Q}$: the trivial continuous homomorphism
$1 : G_{\mathbb{Q}} \to_{\mathrm{t}*} \mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$ has image in
$\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$ and is not a $p$-adic cyclotomic symplectic action. -/
theorem not_isPadicCyclotomicAction_one_rat (p : ℕ) [Fact p.Prime] [Nonempty l] :
    ¬ IsPadicCyclotomicAction p ℚ
        (1 : Field.absoluteGaloisGroup ℚ →ₜ* GLGeneralSymplectic l ℤ_[p]) :=
  fun h1 ↦ h1.not_forall_mem_GLSymplectic_rat (one_apply_mem_GLSymplectic p ℚ)

/-- Negative witness over $\mathbb{Q}_p$: the trivial continuous homomorphism
$1 : G_{\mathbb{Q}_p} \to_{\mathrm{t}*} \mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$ has image in
$\mathrm{Sp}(l \oplus l, \mathbb{Z}_p)$ and is not a $p$-adic cyclotomic symplectic action. -/
theorem not_isPadicCyclotomicAction_one_ratPadic (p : ℕ) [Fact p.Prime] [Nonempty l] :
    ¬ IsPadicCyclotomicAction p ℚ_[p]
        (1 : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GLGeneralSymplectic l ℤ_[p]) :=
  fun h1 ↦ h1.not_forall_mem_GLSymplectic_ratPadic (one_apply_mem_GLSymplectic p ℚ_[p])

/-- Negative witness for profinite cyclotomic actions over $\mathbb{Q}$: the trivial continuous
homomorphism $1 : G_{\mathbb{Q}} \to_{\mathrm{t}*} \mathrm{GSp}(l \oplus l, \widehat{\mathbb{Z}})$
is not a profinite cyclotomic Galois symplectic action. -/
theorem not_isProfiniteCyclotomicAction_one_rat [Nonempty l] :
    ¬ IsProfiniteCyclotomicAction ℚ
        (1 : Field.absoluteGaloisGroup ℚ →ₜ* GLGeneralSymplectic l (Additive zHat)) := by
  intro h1
  have h2 := h1.comp_component 2
  have heq :
      (continuousMap (l := l) (zHat.component 2) (zHat.continuous_component 2)).comp
        (1 : Field.absoluteGaloisGroup ℚ →ₜ* GLGeneralSymplectic l (Additive zHat)) = 1 :=
    ContinuousMonoidHom.ext fun _ ↦ by
      rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.one_toFun,
        ContinuousMonoidHom.one_toFun, map_one]
  exact not_isPadicCyclotomicAction_one_rat (l := l) 2 (heq ▸ h2)

end GeometricContrast

end ArithmeticSurjectivityAndContrast

end GLGeneralSymplectic

end PaperLib
