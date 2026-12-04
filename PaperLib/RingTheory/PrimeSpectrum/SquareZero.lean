module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Maximal.Topology

import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Ideal.Int
import TauCeti.RingTheory.Jacobson.Ring
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Radicals, Prime Ideals, and Zariski Spectra of Trivial Square-Zero Extensions

For a ring or commutative ring `R` and a module `M`, this module develops the nilradical,
Jacobson radical, prime and maximal ideal structure, and Zariski spectra of the trivial
square-zero extension `TrivSqZeroExt R M` (`R ⊕ M`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on `TauCeti.RingTheory.TrivSqZeroExt` and
`Mathlib.Algebra.TrivSqZeroExt.Ideal`.

Specifically:
- `TrivSqZeroExt R M` is reduced if and only if `R` is reduced and `M` is a subsingleton; over a
  commutative semiring its nilradical is the preimage of `nilradical R` along `fstHom` and agrees
  with `kerIdeal R M` if and only if `R` is reduced.
- Every prime ideal of `TrivSqZeroExt R M` contains `kerIdeal R M`. Over a commutative ring, prime
  and maximal ideals correspond bijectively to those of `R` via pullback along `inlHom` and
  `fstHom`, the Jacobson radical pulls back from `Ring.jacobson R`, and `TrivSqZeroExt R M` is a
  Jacobson ring if and only if `R` is a Jacobson ring.
- Pullback along `inlHom` and `fstHom` induces an order isomorphism and Zariski homeomorphism
  `PrimeSpectrum (TrivSqZeroExt R M) ≃ₜ PrimeSpectrum R` identifying basic open sets under both
  preimage and direct image, and restricts to a Zariski homeomorphism
  `MaximalSpectrum (TrivSqZeroExt R M) ≃ₜ MaximalSpectrum R`.

## Main definitions

- `PaperLib.TrivSqZeroExt.instIsReduced`, `PaperLib.TrivSqZeroExt.instIsJacobsonRing`:
  reducedness and Jacobson-ring instances for `TrivSqZeroExt R M`.
- `PaperLib.TrivSqZeroExt.primeSpectrumOrderIso`,
  `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph`,
  `PaperLib.TrivSqZeroExt.maximalSpectrumHomeomorph`: specialization-order isomorphism and Zariski
  homeomorphisms `PrimeSpectrum (TrivSqZeroExt R M) ≃ₜ PrimeSpectrum R` and
  `MaximalSpectrum (TrivSqZeroExt R M) ≃ₜ MaximalSpectrum R`.
- `PaperLib.TrivSqZeroExt.intPrimeTwo`, `PaperLib.TrivSqZeroExt.intPrimeThree`,
  `PaperLib.TrivSqZeroExt.intMaximalTwo`, `PaperLib.TrivSqZeroExt.intMaximalThree`: explicit prime
  and maximal points `(2)` and `(3)` of `ℤ`.

## Main results

- `PaperLib.TrivSqZeroExt.isReduced_iff`, `PaperLib.TrivSqZeroExt.not_isReduced_of_nontrivial`:
  reducedness criterion for `TrivSqZeroExt R M`.
- `PaperLib.TrivSqZeroExt.mem_nilradical_iff`,
  `PaperLib.TrivSqZeroExt.nilradical_eq_comap_fstHom`,
  `PaperLib.TrivSqZeroExt.kerIdeal_le_nilradical`,
  `PaperLib.TrivSqZeroExt.nilradical_eq_kerIdeal_iff`,
  `PaperLib.TrivSqZeroExt.nilradical_eq_kerIdeal_of_isReduced`: nilradical of `TrivSqZeroExt R M`
  and characterization of equality with `kerIdeal R M`.
- `PaperLib.TrivSqZeroExt.inr_mem_primeIdeal`, `PaperLib.TrivSqZeroExt.kerIdeal_le_primeIdeal`,
  `PaperLib.TrivSqZeroExt.mem_primeIdeal_iff_inl_fst_mem`,
  `PaperLib.TrivSqZeroExt.isPrime_comap_fstHom_iff`,
  `PaperLib.TrivSqZeroExt.isPrime_iff_kerIdeal_le_and_isPrime_comap_inlHom`,
  `PaperLib.TrivSqZeroExt.isMaximal_comap_fstHom_iff`,
  `PaperLib.TrivSqZeroExt.isMaximal_iff_kerIdeal_le_and_isMaximal_comap_inlHom`: prime and
  maximal ideal classifications in `TrivSqZeroExt R M`.
- `PaperLib.TrivSqZeroExt.mem_jacobson_iff`, `PaperLib.TrivSqZeroExt.jacobson_eq_comap_fstHom`,
  `PaperLib.TrivSqZeroExt.kerIdeal_le_jacobson`, `PaperLib.TrivSqZeroExt.isJacobsonRing_iff`:
  Jacobson radical and Jacobson ring permanence for `TrivSqZeroExt R M`.
- `PaperLib.TrivSqZeroExt.comap_inlHom_comp_comap_fstHom`,
  `PaperLib.TrivSqZeroExt.comap_fstHom_comp_comap_inlHom`,
  `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph_symm_preimage_basicOpen`,
  `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph_preimage_basicOpen`,
  `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph_image_zeroLocus_compl`,
  `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph_image_basicOpen`,
  `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph_image_basicOpen_inl`,
  `PaperLib.TrivSqZeroExt.toPrimeSpectrum_maximalSpectrumHomeomorph`: mutual inverse, basic-open,
  and inclusion compatibility identities for the prime and maximal spectrum homeomorphisms.
- `PaperLib.TrivSqZeroExt.isReduced_int_punit`,
  `PaperLib.TrivSqZeroExt.not_isReduced_int_int`, `PaperLib.TrivSqZeroExt.isJacobsonRing_int_int`,
  `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph_symm_intPrimeTwo_ne_three`,
  `PaperLib.TrivSqZeroExt.maximalSpectrumHomeomorph_symm_intMaximalTwo_ne_three`,
  `PaperLib.TrivSqZeroExt.nontrivial_primeSpectrum_int_int`,
  `PaperLib.TrivSqZeroExt.nontrivial_maximalSpectrum_int_int`: concrete witnesses over `ℤ`.

## References

- D. D. Anderson and M. Winders, *Idealization of a Module*, Journal of Commutative Algebra (2009),
  `doi:10.1216/jca-2009-1-1-3`.
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley
  Publishing Co., Reading, MA, 1969.
- N. Jacobson, *Basic Algebra II*, W. H. Freeman and Company, New York, 1989.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, Cambridge, 1987,
  `doi:10.1017/cbo9781139171762`.

## Tags

trivial square-zero extension, idealization, nilradical, Jacobson radical, prime spectrum,
maximal spectrum
-/

public section

namespace PaperLib

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- The trivial square-zero extension $R \oplus M$ over a semiring $R$ and an $(R, R)$-bimodule $M$
is reduced if and only if $R$ is reduced and $M$ is a subsingleton. -/
theorem isReduced_iff : IsReduced (_root_.TrivSqZeroExt R M) ↔ IsReduced R ∧ Subsingleton M := by
  refine ⟨fun h ↦ ⟨?_, ⟨fun m₁ m₂ ↦ ?_⟩⟩, fun ⟨hR, hM⟩ ↦ ⟨fun x hx ↦ ?_⟩⟩
  · exact ⟨fun r hr ↦ inl_injective (h.eq_zero (inl r) ((isNilpotent_inl_iff r).mpr hr))⟩
  · have h1 : (inr m₁ : _root_.TrivSqZeroExt R M) = 0 := h.eq_zero (inr m₁) (isNilpotent_inr m₁)
    have h2 : (inr m₂ : _root_.TrivSqZeroExt R M) = 0 := h.eq_zero (inr m₂) (isNilpotent_inr m₂)
    exact inr_injective (h1.trans h2.symm)
  · ext
    · exact hR.eq_zero x.fst (isNilpotent_iff_isNilpotent_fst.mp hx)
    · exact hM.elim _ _

/-- The trivial square-zero extension of a reduced semiring by a subsingleton bimodule is
reduced. -/
@[expose] scoped instance instIsReduced [IsReduced R] [Subsingleton M] :
    IsReduced (_root_.TrivSqZeroExt R M) :=
  isReduced_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Whenever the bimodule $M$ is nontrivial, the trivial square-zero extension $R \oplus M$ is not
reduced. -/
theorem not_isReduced_of_nontrivial [Nontrivial M] : ¬ IsReduced (_root_.TrivSqZeroExt R M) := by
  rw [isReduced_iff, not_and_or]
  exact Or.inr (not_subsingleton M)

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- An element of $R \oplus M$ belongs to the nilradical if and only if its first component belongs
to the nilradical of $R$. -/
@[simp, grind =]
theorem mem_nilradical_iff {x : _root_.TrivSqZeroExt R M} :
    x ∈ nilradical (_root_.TrivSqZeroExt R M) ↔ x.fst ∈ nilradical R := by
  rw [mem_nilradical, mem_nilradical, isNilpotent_iff_isNilpotent_fst]

/-- The nilradical of $R \oplus M$ is the preimage of the nilradical of $R$ along the augmentation
projection $\mathrm{fstHom} : R \oplus M \to R$. -/
theorem nilradical_eq_comap_fstHom :
    nilradical (_root_.TrivSqZeroExt R M) =
      (nilradical R).comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) := by
  ext x
  exact mem_nilradical_iff

/-- The square-zero augmentation ideal `kerIdeal R M` is contained in the nilradical of
$R \oplus M$. -/
theorem kerIdeal_le_nilradical : kerIdeal R M ≤ nilradical (_root_.TrivSqZeroExt R M) := by
  intro x hx
  rw [mem_kerIdeal_iff_inr] at hx
  rw [hx, mem_nilradical]
  exact isNilpotent_inr x.snd

/-- The nilradical of $R \oplus M$ coincides with the augmentation ideal `kerIdeal R M` if and
only if the base commutative semiring $R$ is reduced. -/
theorem nilradical_eq_kerIdeal_iff :
    nilradical (_root_.TrivSqZeroExt R M) = kerIdeal R M ↔ IsReduced R := by
  refine ⟨fun h ↦ ⟨fun r hr ↦ ?_⟩, fun _ ↦ le_antisymm (fun x hx ↦ ?_) kerIdeal_le_nilradical⟩
  · have hmem : (inl r : _root_.TrivSqZeroExt R M) ∈ nilradical (_root_.TrivSqZeroExt R M) := by
      rw [mem_nilradical_iff, fst_inl, mem_nilradical]
      exact hr
    rw [h, mem_kerIdeal_iff_inr] at hmem
    simpa only [fst_inl, fst_inr] using congrArg fst hmem
  · rw [mem_nilradical_iff, nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at hx
    rw [mem_kerIdeal_iff_inr]
    exact _root_.TrivSqZeroExt.ext hx rfl

/-- When the base commutative semiring $R$ is reduced, the nilradical of $R \oplus M$ coincides
with the augmentation ideal `kerIdeal R M`. -/
theorem nilradical_eq_kerIdeal_of_isReduced [IsReduced R] :
    nilradical (_root_.TrivSqZeroExt R M) = kerIdeal R M :=
  nilradical_eq_kerIdeal_iff.mpr ‹_›

/-- Every element $\mathrm{inr}(m)$ of the square-zero summand $M$ belongs to every prime ideal of
$R \oplus M$. -/
theorem inr_mem_primeIdeal (P : Ideal (_root_.TrivSqZeroExt R M)) [P.IsPrime] (m : M) :
    inr m ∈ P := by
  have hsq : (inr m : _root_.TrivSqZeroExt R M) ^ 2 ∈ P := by
    rw [sq, inr_mul_inr]
    exact P.zero_mem
  exact Ideal.IsPrime.mem_of_pow_mem ‹_› 2 hsq

/-- The augmentation ideal `kerIdeal R M` is contained in every prime ideal of $R \oplus M$. -/
theorem kerIdeal_le_primeIdeal (P : Ideal (_root_.TrivSqZeroExt R M)) [P.IsPrime] :
    kerIdeal R M ≤ P := by
  intro x hx
  rw [mem_kerIdeal_iff_inr] at hx
  rw [hx]
  exact inr_mem_primeIdeal P x.snd

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- An element $x \in R \oplus M$ belongs to a prime ideal $P$ if and only if
$\mathrm{inl}(x.\mathrm{fst}) \in P$. -/
theorem mem_primeIdeal_iff_inl_fst_mem (P : Ideal (_root_.TrivSqZeroExt R M)) [P.IsPrime]
    (x : _root_.TrivSqZeroExt R M) :
    x ∈ P ↔ inl x.fst ∈ P := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  exact P.add_mem_iff_left (inr_mem_primeIdeal P x.snd)

private lemma fstHom_surjective :
    Function.Surjective (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) :=
  fun r ↦ ⟨inl r, rfl⟩

private lemma eq_comap_fstHom_comap_inlHom_of_kerIdeal_le {I : Ideal (_root_.TrivSqZeroExt R M)}
    (hle : kerIdeal R M ≤ I) :
    I = (I.comap (inlHom R M)).comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.coe_coe, fstHom_apply, inlHom_apply]
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  refine I.add_mem_iff_left (hle ?_)
  rw [mem_kerIdeal_iff_inr, snd_inr]

/-- Pulling back an ideal $J \le R$ along $\mathrm{fstHom} : R \oplus M \to R$ produces a prime
ideal if and only if $J$ is prime. -/
theorem isPrime_comap_fstHom_iff {J : Ideal R} :
    (J.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)).IsPrime ↔ J.IsPrime := by
  refine ⟨fun hJ ↦ ?_, fun hJ ↦ Ideal.IsPrime.comap _⟩
  have hcomp :
      J = (J.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)).comap (inlHom R M) := by
    ext r
    rfl
  rw [hcomp]
  exact Ideal.IsPrime.comap _

/-- An ideal $I$ of $R \oplus M$ is prime if and only if it contains `kerIdeal R M` and its
preimage along $\mathrm{inlHom} : R \to R \oplus M$ is prime in $R$. -/
theorem isPrime_iff_kerIdeal_le_and_isPrime_comap_inlHom {I : Ideal (_root_.TrivSqZeroExt R M)} :
    I.IsPrime ↔ kerIdeal R M ≤ I ∧ (I.comap (inlHom R M)).IsPrime := by
  refine ⟨fun hI ↦ ⟨kerIdeal_le_primeIdeal I, Ideal.IsPrime.comap _⟩, fun ⟨hle, hI⟩ ↦ ?_⟩
  rw [eq_comap_fstHom_comap_inlHom_of_kerIdeal_le hle]
  exact Ideal.IsPrime.comap _

/-- Pulling back an ideal $J \le R$ along $\mathrm{fstHom} : R \oplus M \to R$ produces a maximal
ideal if and only if $J$ is maximal. -/
theorem isMaximal_comap_fstHom_iff {J : Ideal R} :
    (J.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)).IsMaximal ↔ J.IsMaximal := by
  refine ⟨fun hJ ↦ ?_, fun hJ ↦
    Ideal.comap_isMaximal_of_surjective (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)
      (fstHom_surjective (R := R) (M := M))⟩
  have hmap : Ideal.map (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)
      (J.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)) = J :=
    Ideal.map_comap_of_surjective _ (fstHom_surjective (R := R) (M := M)) J
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective
      (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)
      (fstHom_surjective (R := R) (M := M)) hJ with
    htop | hmax
  · rw [hmap] at htop
    subst htop
    exact absurd Ideal.comap_top hJ.ne_top
  · rwa [hmap] at hmax

/-- An ideal $I$ of $R \oplus M$ is maximal if and only if it contains `kerIdeal R M` and its
preimage along $\mathrm{inlHom} : R \to R \oplus M$ is maximal in $R$. -/
theorem isMaximal_iff_kerIdeal_le_and_isMaximal_comap_inlHom
    {I : Ideal (_root_.TrivSqZeroExt R M)} :
    I.IsMaximal ↔ kerIdeal R M ≤ I ∧ (I.comap (inlHom R M)).IsMaximal := by
  refine ⟨fun hI ↦ ?_, fun ⟨hle, hI⟩ ↦ ?_⟩
  · have hprime : I.IsPrime := hI.isPrime
    have hle : kerIdeal R M ≤ I := kerIdeal_le_primeIdeal I
    refine ⟨hle, (isMaximal_comap_fstHom_iff (R := R) (M := M)).mp ?_⟩
    rwa [← eq_comap_fstHom_comap_inlHom_of_kerIdeal_le hle]
  · rw [eq_comap_fstHom_comap_inlHom_of_kerIdeal_le hle]
    exact (isMaximal_comap_fstHom_iff (R := R) (M := M)).mpr hI

/-- An element of $R \oplus M$ belongs to the Jacobson radical `Ring.jacobson (TrivSqZeroExt R M)`
if and only if its first component belongs to `Ring.jacobson R`. -/
theorem mem_jacobson_iff {x : _root_.TrivSqZeroExt R M} :
    x ∈ Ring.jacobson (_root_.TrivSqZeroExt R M) ↔ x.fst ∈ Ring.jacobson R := by
  simp only [Ring.mem_jacobson_iff, isUnit_iff_isUnit_fst, fst_add, fst_mul, fst_one]
  exact ⟨fun h r ↦ h (inl r), fun h y ↦ h y.fst⟩

/-- The Jacobson radical of $R \oplus M$ is the preimage of `Ring.jacobson R` along the
augmentation projection $\mathrm{fstHom} : R \oplus M \to R$. -/
theorem jacobson_eq_comap_fstHom :
    Ring.jacobson (_root_.TrivSqZeroExt R M) =
      (Ring.jacobson R).comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) := by
  ext x
  exact mem_jacobson_iff

/-- The augmentation ideal `kerIdeal R M` is contained in the Jacobson radical
`Ring.jacobson (TrivSqZeroExt R M)`. -/
theorem kerIdeal_le_jacobson : kerIdeal R M ≤ Ring.jacobson (_root_.TrivSqZeroExt R M) :=
  kerIdeal_le_nilradical.trans
    (by
      rw [nilradical_eq_sInf, Ring.jacobson_eq_sInf_isMaximal]
      exact sInf_le_sInf fun J hJ ↦ hJ.isPrime)

/-- The trivial square-zero extension $R \oplus M$ is a Jacobson ring if and only if $R$ is a
Jacobson ring. -/
theorem isJacobsonRing_iff : IsJacobsonRing (_root_.TrivSqZeroExt R M) ↔ IsJacobsonRing R :=
  ⟨fun _ ↦ isJacobsonRing_of_surjective
    ⟨(fstHom R R M : _root_.TrivSqZeroExt R M →+* R), fstHom_surjective (R := R) (M := M)⟩,
   fun _ ↦ isJacobsonRing_of_isIntegral (R := R)⟩

/-- The trivial square-zero extension of a Jacobson ring is a Jacobson ring. -/
@[expose] scoped instance instIsJacobsonRing [IsJacobsonRing R] :
    IsJacobsonRing (_root_.TrivSqZeroExt R M) :=
  isJacobsonRing_iff.mpr inferInstance

/-- Pulling back a prime ideal of $R$ along `fstHom` and then along `inlHom` recovers the original
point of `PrimeSpectrum R`. -/
@[simp, grind =]
theorem comap_inlHom_comp_comap_fstHom (p : PrimeSpectrum R) :
    PrimeSpectrum.comap (inlHom R M)
      (PrimeSpectrum.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) p) = p := by
  ext r
  rfl

/-- Pulling back a prime ideal of $R \oplus M$ along `inlHom` and then along `fstHom` recovers the
original point of `PrimeSpectrum (TrivSqZeroExt R M)`. -/
@[simp, grind =]
theorem comap_fstHom_comp_comap_inlHom (P : PrimeSpectrum (_root_.TrivSqZeroExt R M)) :
    PrimeSpectrum.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)
      (PrimeSpectrum.comap (inlHom R M) P) = P := by
  ext x
  exact (mem_primeIdeal_iff_inl_fst_mem P.asIdeal x).symm

variable (R M) in
/-- The specialization-order isomorphism $\mathrm{Spec}(R \oplus M) \simeq_{\mathrm{ord}}
\mathrm{Spec}(R)$ induced by `inlHom` and `fstHom`. -/
@[expose] def primeSpectrumOrderIso :
    PrimeSpectrum (_root_.TrivSqZeroExt R M) ≃o PrimeSpectrum R where
  toFun := PrimeSpectrum.comap (inlHom R M)
  invFun := PrimeSpectrum.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)
  left_inv := comap_fstHom_comp_comap_inlHom
  right_inv := comap_inlHom_comp_comap_fstHom
  map_rel_iff' {P Q} := by
    refine ⟨fun h x hx ↦ ?_, fun h r hr ↦ h hr⟩
    rw [mem_primeIdeal_iff_inl_fst_mem Q.asIdeal]
    exact h ((mem_primeIdeal_iff_inl_fst_mem P.asIdeal x).mp hx)

/-- Definitional characterization of `primeSpectrumOrderIso` as pullback along `inlHom` and
`fstHom`. -/
theorem primeSpectrumOrderIso_def :
    (primeSpectrumOrderIso R M : PrimeSpectrum (_root_.TrivSqZeroExt R M) → PrimeSpectrum R) =
      PrimeSpectrum.comap (inlHom R M) :=
  rfl

/-- Evaluating `primeSpectrumOrderIso R M` at `P` pulls `P` back along `inlHom R M`. -/
@[simp, grind =]
theorem primeSpectrumOrderIso_apply (P : PrimeSpectrum (_root_.TrivSqZeroExt R M)) :
    primeSpectrumOrderIso R M P = PrimeSpectrum.comap (inlHom R M) P :=
  rfl

/-- Evaluating `(primeSpectrumOrderIso R M).symm` at `p` pulls `p` back along `fstHom R R M`. -/
@[simp, grind =]
theorem primeSpectrumOrderIso_symm_apply (p : PrimeSpectrum R) :
    (primeSpectrumOrderIso R M).symm p =
      PrimeSpectrum.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) p :=
  rfl

variable (R M) in
/-- The canonical Zariski homeomorphism $\mathrm{Spec}(R \oplus M) \simeq_{\mathrm{top}}
\mathrm{Spec}(R)$ induced by `inlHom` and `fstHom`. -/
@[expose] def primeSpectrumHomeomorph :
    PrimeSpectrum (_root_.TrivSqZeroExt R M) ≃ₜ PrimeSpectrum R where
  toEquiv := (primeSpectrumOrderIso R M).toEquiv
  continuous_toFun := PrimeSpectrum.continuous_comap (inlHom R M)
  continuous_invFun :=
    PrimeSpectrum.continuous_comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)

/-- Definitional characterization of `primeSpectrumHomeomorph` as pullback along `inlHom`. -/
theorem primeSpectrumHomeomorph_def :
    (primeSpectrumHomeomorph R M :
        PrimeSpectrum (_root_.TrivSqZeroExt R M) → PrimeSpectrum R) =
      PrimeSpectrum.comap (inlHom R M) :=
  rfl

/-- Evaluating `primeSpectrumHomeomorph R M` at `P` pulls `P` back along `inlHom R M`. -/
@[simp, grind =]
theorem primeSpectrumHomeomorph_apply (P : PrimeSpectrum (_root_.TrivSqZeroExt R M)) :
    primeSpectrumHomeomorph R M P = PrimeSpectrum.comap (inlHom R M) P :=
  rfl

/-- Evaluating `(primeSpectrumHomeomorph R M).symm` at `p` pulls `p` back along `fstHom R R M`. -/
@[simp, grind =]
theorem primeSpectrumHomeomorph_symm_apply (p : PrimeSpectrum R) :
    (primeSpectrumHomeomorph R M).symm p =
      PrimeSpectrum.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) p :=
  rfl

/-- Pulling back the basic open set $D(x) \subseteq \mathrm{Spec}(R \oplus M)$ along
`(primeSpectrumHomeomorph R M).symm` yields $D(x.\mathrm{fst}) \subseteq \mathrm{Spec}(R)$. -/
@[simp, grind =]
theorem primeSpectrumHomeomorph_symm_preimage_basicOpen (x : _root_.TrivSqZeroExt R M) :
    (primeSpectrumHomeomorph R M).symm ⁻¹' (PrimeSpectrum.basicOpen x : Set _) =
      (PrimeSpectrum.basicOpen x.fst : Set _) :=
  rfl

/-- Pulling back the basic open set $D(r) \subseteq \mathrm{Spec}(R)$ along
`primeSpectrumHomeomorph R M` yields $D(\mathrm{inl}(r)) \subseteq \mathrm{Spec}(R \oplus M)$. -/
@[simp, grind =]
theorem primeSpectrumHomeomorph_preimage_basicOpen (r : R) :
    primeSpectrumHomeomorph R M ⁻¹' (PrimeSpectrum.basicOpen r : Set _) =
      (PrimeSpectrum.basicOpen (inl r : _root_.TrivSqZeroExt R M) : Set _) :=
  rfl

/-- Mapping the complement of a Zariski zero locus $V(s)^c \subseteq \mathrm{Spec}(R \oplus M)$
forward along `primeSpectrumHomeomorph R M` yields $V(\mathrm{fstHom}(s))^c \subseteq
\mathrm{Spec}(R)$. -/
@[simp, grind =]
theorem primeSpectrumHomeomorph_image_zeroLocus_compl (s : Set (_root_.TrivSqZeroExt R M)) :
    primeSpectrumHomeomorph R M '' (PrimeSpectrum.zeroLocus s)ᶜ =
      (PrimeSpectrum.zeroLocus
        ((fstHom R R M : _root_.TrivSqZeroExt R M →+* R) '' s))ᶜ := by
  rw [(primeSpectrumHomeomorph R M).image_eq_preimage_symm, Set.preimage_compl]
  congr 1
  exact PrimeSpectrum.preimage_comap_zeroLocus (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) s

/-- Mapping the basic open set $D(x) \subseteq \mathrm{Spec}(R \oplus M)$ forward along
`primeSpectrumHomeomorph R M` yields $D(x.\mathrm{fst}) \subseteq \mathrm{Spec}(R)$. -/
@[grind =]
theorem primeSpectrumHomeomorph_image_basicOpen (x : _root_.TrivSqZeroExt R M) :
    primeSpectrumHomeomorph R M ''
        (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum (_root_.TrivSqZeroExt R M))) =
      (PrimeSpectrum.basicOpen x.fst : Set (PrimeSpectrum R)) := by
  rw [(primeSpectrumHomeomorph R M).image_eq_preimage_symm,
    primeSpectrumHomeomorph_symm_preimage_basicOpen]

/-- Mapping the basic open set $D(\mathrm{inl}(r)) \subseteq \mathrm{Spec}(R \oplus M)$ forward
along `primeSpectrumHomeomorph R M` yields $D(r) \subseteq \mathrm{Spec}(R)$. -/
@[grind =]
theorem primeSpectrumHomeomorph_image_basicOpen_inl (r : R) :
    primeSpectrumHomeomorph R M ''
        (PrimeSpectrum.basicOpen (inl r : _root_.TrivSqZeroExt R M) :
          Set (PrimeSpectrum (_root_.TrivSqZeroExt R M))) =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) := by
  rw [primeSpectrumHomeomorph_image_basicOpen, fst_inl]

variable (R M) in
/-- The canonical Zariski homeomorphism $\mathrm{MaxSpec}(R \oplus M) \simeq_{\mathrm{top}}
\mathrm{MaxSpec}(R)$ induced by `inlHom` and `fstHom`. -/
@[expose] def maximalSpectrumHomeomorph :
    MaximalSpectrum (_root_.TrivSqZeroExt R M) ≃ₜ MaximalSpectrum R where
  toFun P :=
    ⟨P.asIdeal.comap (inlHom R M),
      (isMaximal_iff_kerIdeal_le_and_isMaximal_comap_inlHom.mp P.isMaximal).2⟩
  invFun p :=
    ⟨p.asIdeal.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R),
      isMaximal_comap_fstHom_iff.mpr p.isMaximal⟩
  left_inv P := by
    ext x
    exact (mem_primeIdeal_iff_inl_fst_mem P.asIdeal x).symm
  right_inv p := by
    ext r
    rfl
  continuous_toFun := by
    rw [MaximalSpectrum.zariskiTopology, continuous_induced_rng]
    exact (PrimeSpectrum.continuous_comap (inlHom R M)).comp
      MaximalSpectrum.toPrimeSpectrum_continuous
  continuous_invFun := by
    rw [MaximalSpectrum.zariskiTopology, continuous_induced_rng]
    exact (PrimeSpectrum.continuous_comap
        (fstHom R R M : _root_.TrivSqZeroExt R M →+* R)).comp
      MaximalSpectrum.toPrimeSpectrum_continuous

/-- Definitional characterization of `maximalSpectrumHomeomorph` on points of
`MaximalSpectrum (TrivSqZeroExt R M)`. -/
theorem maximalSpectrumHomeomorph_def (P : MaximalSpectrum (_root_.TrivSqZeroExt R M)) :
    maximalSpectrumHomeomorph R M P =
      ⟨P.asIdeal.comap (inlHom R M),
        (isMaximal_iff_kerIdeal_le_and_isMaximal_comap_inlHom.mp P.isMaximal).2⟩ :=
  rfl

/-- The underlying ideal of `maximalSpectrumHomeomorph R M P` is `P.asIdeal.comap (inlHom R M)`. -/
@[simp, grind =]
theorem maximalSpectrumHomeomorph_apply_asIdeal (P : MaximalSpectrum (_root_.TrivSqZeroExt R M)) :
    (maximalSpectrumHomeomorph R M P).asIdeal = P.asIdeal.comap (inlHom R M) :=
  rfl

/-- The underlying ideal of `(maximalSpectrumHomeomorph R M).symm p` is the pullback of `p.asIdeal`
along `fstHom R R M`. -/
@[simp, grind =]
theorem maximalSpectrumHomeomorph_symm_apply_asIdeal (p : MaximalSpectrum R) :
    ((maximalSpectrumHomeomorph R M).symm p).asIdeal =
      p.asIdeal.comap (fstHom R R M : _root_.TrivSqZeroExt R M →+* R) :=
  rfl

/-- `maximalSpectrumHomeomorph` commutes with the canonical inclusions into `PrimeSpectrum`. -/
@[simp, grind =]
theorem toPrimeSpectrum_maximalSpectrumHomeomorph
    (P : MaximalSpectrum (_root_.TrivSqZeroExt R M)) :
    (maximalSpectrumHomeomorph R M P).toPrimeSpectrum =
      primeSpectrumHomeomorph R M P.toPrimeSpectrum :=
  rfl

end CommRing

section Witnesses

/-- Concrete positive witness: $\mathbb{Z} \oplus \{0\}$ (`TrivSqZeroExt ℤ PUnit`) is reduced. -/
theorem isReduced_int_punit : IsReduced (_root_.TrivSqZeroExt ℤ PUnit) :=
  inferInstance

/-- Concrete negative witness: the dual numbers $\mathbb{Z}[\varepsilon] = \mathbb{Z} \oplus
\mathbb{Z}$ (`TrivSqZeroExt ℤ ℤ`) are not reduced. -/
theorem not_isReduced_int_int : ¬ IsReduced (_root_.TrivSqZeroExt ℤ ℤ) :=
  not_isReduced_of_nontrivial

private theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  refine TauCeti.isJacobsonRing_of_quotient_span_singleton ?_ fun x hx ↦ ?_
  · rw [Ideal.jacobson_bot, eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    by_contra ha0
    have hu := Ring.mem_jacobson_iff.mp ha 1
    have hu' := Ring.mem_jacobson_iff.mp ha (-1)
    rw [Int.isUnit_iff] at hu hu'
    omega
  · have : NeZero x.natAbs := ⟨Int.natAbs_ne_zero.mpr hx⟩
    have : Finite (ℤ ⧸ Ideal.span {x}) :=
      Finite.of_equiv _ (Int.quotientSpanEquivZMod x).symm.toEquiv
    infer_instance

/-- Concrete witness: $\mathbb{Z} \oplus \mathbb{Z}$ (`TrivSqZeroExt ℤ ℤ`) is a Jacobson ring. -/
theorem isJacobsonRing_int_int : IsJacobsonRing (_root_.TrivSqZeroExt ℤ ℤ) :=
  let := isJacobsonRing_int
  inferInstance

private lemma isMaximal_span_natCast_of_prime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  @Int.ideal_span_isMaximal_of_prime p ⟨hp⟩

private lemma isPrime_span_natCast_of_prime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (isMaximal_span_natCast_of_prime hp).isPrime

private lemma span_two_int_ne_span_three_int :
    Ideal.span {((2 : ℕ) : ℤ)} ≠ Ideal.span {((3 : ℕ) : ℤ)} := by
  intro h
  have hmem : ((2 : ℕ) : ℤ) ∈ Ideal.span {((3 : ℕ) : ℤ)} :=
    h ▸ Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at hmem
  omega

/-- The prime point $(2) \in \mathrm{Spec}(\mathbb{Z})$. -/
@[expose] def intPrimeTwo : PrimeSpectrum ℤ where
  asIdeal := Ideal.span {((2 : ℕ) : ℤ)}
  isPrime := by exact isPrime_span_natCast_of_prime Nat.prime_two

/-- Definitional characterization of `intPrimeTwo`. -/
theorem intPrimeTwo_def :
    intPrimeTwo =
      ⟨Ideal.span {((2 : ℕ) : ℤ)}, by exact isPrime_span_natCast_of_prime Nat.prime_two⟩ :=
  rfl

/-- The underlying ideal of `intPrimeTwo` is `Ideal.span {((2 : ℕ) : ℤ)}`. -/
@[simp, grind =]
theorem intPrimeTwo_asIdeal : intPrimeTwo.asIdeal = Ideal.span {((2 : ℕ) : ℤ)} :=
  rfl

/-- The prime point $(3) \in \mathrm{Spec}(\mathbb{Z})$. -/
@[expose] def intPrimeThree : PrimeSpectrum ℤ where
  asIdeal := Ideal.span {((3 : ℕ) : ℤ)}
  isPrime := by exact isPrime_span_natCast_of_prime Nat.prime_three

/-- Definitional characterization of `intPrimeThree`. -/
theorem intPrimeThree_def :
    intPrimeThree =
      ⟨Ideal.span {((3 : ℕ) : ℤ)}, by exact isPrime_span_natCast_of_prime Nat.prime_three⟩ :=
  rfl

/-- The underlying ideal of `intPrimeThree` is `Ideal.span {((3 : ℕ) : ℤ)}`. -/
@[simp, grind =]
theorem intPrimeThree_asIdeal : intPrimeThree.asIdeal = Ideal.span {((3 : ℕ) : ℤ)} :=
  rfl

/-- The maximal point $(2) \in \mathrm{MaxSpec}(\mathbb{Z})$. -/
@[expose] def intMaximalTwo : MaximalSpectrum ℤ where
  asIdeal := Ideal.span {((2 : ℕ) : ℤ)}
  isMaximal := by exact isMaximal_span_natCast_of_prime Nat.prime_two

/-- Definitional characterization of `intMaximalTwo`. -/
theorem intMaximalTwo_def :
    intMaximalTwo =
      ⟨Ideal.span {((2 : ℕ) : ℤ)}, by exact isMaximal_span_natCast_of_prime Nat.prime_two⟩ :=
  rfl

/-- The underlying ideal of `intMaximalTwo` is `Ideal.span {((2 : ℕ) : ℤ)}`. -/
@[simp, grind =]
theorem intMaximalTwo_asIdeal : intMaximalTwo.asIdeal = Ideal.span {((2 : ℕ) : ℤ)} :=
  rfl

/-- The maximal point $(3) \in \mathrm{MaxSpec}(\mathbb{Z})$. -/
@[expose] def intMaximalThree : MaximalSpectrum ℤ where
  asIdeal := Ideal.span {((3 : ℕ) : ℤ)}
  isMaximal := by exact isMaximal_span_natCast_of_prime Nat.prime_three

/-- Definitional characterization of `intMaximalThree`. -/
theorem intMaximalThree_def :
    intMaximalThree =
      ⟨Ideal.span {((3 : ℕ) : ℤ)}, by exact isMaximal_span_natCast_of_prime Nat.prime_three⟩ :=
  rfl

/-- The underlying ideal of `intMaximalThree` is `Ideal.span {((3 : ℕ) : ℤ)}`. -/
@[simp, grind =]
theorem intMaximalThree_asIdeal : intMaximalThree.asIdeal = Ideal.span {((3 : ℕ) : ℤ)} :=
  rfl

/-- Pulling back the prime points $(2)$ and $(3)$ of $\mathbb{Z}$ along `fstHom` yields distinct
points in $\mathrm{Spec}(\mathbb{Z} \oplus \mathbb{Z})$. -/
theorem primeSpectrumHomeomorph_symm_intPrimeTwo_ne_three :
    (primeSpectrumHomeomorph ℤ ℤ).symm intPrimeTwo ≠
      (primeSpectrumHomeomorph ℤ ℤ).symm intPrimeThree := fun h ↦
  span_two_int_ne_span_three_int
    (congrArg PrimeSpectrum.asIdeal ((primeSpectrumHomeomorph ℤ ℤ).symm.injective h))

/-- Pulling back the maximal points $(2)$ and $(3)$ of $\mathbb{Z}$ along `fstHom` yields distinct
points in $\mathrm{MaxSpec}(\mathbb{Z} \oplus \mathbb{Z})$. -/
theorem maximalSpectrumHomeomorph_symm_intMaximalTwo_ne_three :
    (maximalSpectrumHomeomorph ℤ ℤ).symm intMaximalTwo ≠
      (maximalSpectrumHomeomorph ℤ ℤ).symm intMaximalThree := fun h ↦
  span_two_int_ne_span_three_int
    (congrArg MaximalSpectrum.asIdeal ((maximalSpectrumHomeomorph ℤ ℤ).symm.injective h))

/-- Concrete non-degeneracy witness: $\mathrm{Spec}(\mathbb{Z} \oplus \mathbb{Z})$ has distinct
points arising from the primes $(2)$ and $(3)$ of $\mathbb{Z}$. -/
theorem nontrivial_primeSpectrum_int_int :
    Nontrivial (PrimeSpectrum (_root_.TrivSqZeroExt ℤ ℤ)) :=
  ⟨_, _, primeSpectrumHomeomorph_symm_intPrimeTwo_ne_three⟩

/-- Concrete non-degeneracy witness: $\mathrm{MaxSpec}(\mathbb{Z} \oplus \mathbb{Z})$ has distinct
points arising from the maximal ideals $(2)$ and $(3)$ of $\mathbb{Z}$. -/
theorem nontrivial_maximalSpectrum_int_int :
    Nontrivial (MaximalSpectrum (_root_.TrivSqZeroExt ℤ ℤ)) :=
  ⟨_, _, maximalSpectrumHomeomorph_symm_intMaximalTwo_ne_three⟩

end Witnesses

end TrivSqZeroExt

end PaperLib
