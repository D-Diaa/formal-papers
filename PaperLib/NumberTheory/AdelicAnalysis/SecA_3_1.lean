module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.GlobalTamagawa
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.LocalTamagawa
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.RestrictedHaar
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Additive Tamagawa Measure and Pontryagin Self-Duality on Adeles

Summary corollaries on local and $S$-local additive Tamagawa measures accompanying the
companion submodules in `PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.*` (which are
imported directly as leaves rather than re-exported here):

* `RestrictedHaar`: Polish topology of locally compact second-countable spaces, countable
  restricted-product Haar measures (`MeasureTheory.RestrictedHaar.restrictedAddHaar`,
  [RV, Ch. 5, Prop. 5.5]), and covolume-normalized quotient Haar measures.
* `LocalTamagawa`: Local additive Tamagawa measures at all real, complex, and non-Archimedean
  places (`localInfiniteTamagawaMeasure`, `localFiniteTamagawaMeasure`, `localTamagawaMeasure`),
  invariance under continuous ring isomorphisms, local-to-global discriminant product formula,
  infinite covolume $\sqrt{|D_F|}$, and local multiplicative scaling.
* `LocalCharacters`: Standard unitary additive characters $\psi_v : F_v \to \mathbb{C}^\times$
  at every place (`ratLocalStdAddChar`, `localInfiniteStdAddChar`, `localFiniteStdAddChar`,
  `localStdAddChar`), exact different-ideal conductors, and global triviality on $F$.
* `LocalSelfDuality`: Local additive Fourier transform, inversion, Plancherel isometry, self-dual
  Archimedean Gaussian, and uniqueness of the self-dual Haar measure at every place.
* `GlobalTamagawa`: Second-countable and Polish topology of $\mathbb{A}_F$, discreteness and
  cocompactness of $\mathcal{O}_{F,S} \subset \mathbb{A}_{F,S}$, exact fundamental domains and
  open-stage quotient equivalence, global and $S$-local covolume-$1$ additive Tamagawa measures
  (`additiveTamagawaMeasure`, `sAdditiveTamagawaMeasure`), sharp comparison with raw local product
  measures (`sAdditiveTamagawaMeasure_eq_sLocalProductTamagawaMeasure_iff`), and idele/unit scaling
  (`distribHaarChar_adeleRing_eq_ideleNorm`, `addHaar_idele_smul`, `sAddHaar_unit_smul`).
* `StageDecomposition`: Unimodularity, $S$-local Polish topology, and open-stage Radon product
  decomposition (`additiveTamagawaMeasure_comap_stage`, `additiveTamagawaMeasure_stageBox`).
* `GlobalDuality`: Global and $S$-local standard characters (`globalStdAddChar`, `sStdAddChar`),
  stage pairing factorization, self-orthogonality $F^\perp = F$ in $\mathbb{A}_F$, and exact
  characterization of $\mathcal{O}_{F,S}^\perp$ in $\mathbb{A}_{F,S}$.
* `PontryaginSelfDuality`: Full topological group isomorphisms
  $\mathbb{R} \simeq \widehat{\mathbb{R}}$, $\mathbb{C} \simeq \widehat{\mathbb{C}}$,
  $F_w \simeq \widehat{F_w}$, $F_v \simeq \widehat{F_v}$,
  $\mathbb{A}_{F,S} \simeq \widehat{\mathbb{A}_{F,S}}$, and
  $\mathbb{A}_F \simeq \widehat{\mathbb{A}_F}$.

## Additional summary theorems in this module

* `localFiniteTamagawaMeasure_adicCompletionIntegers_eq_discriminantExponent`: expresses
  $\nu_v(\mathcal{O}_{F_v}) = |D_{F_v/\mathbb{Q}_p}|_p^{1/2}$ directly in terms of the residue
  characteristic and local discriminant exponent.
* `sAdditiveTamagawaMeasure_quotient_univ` and
  `exists_addQuotientMeasure_sAdditiveTamagawaMeasure`: explicit covolume-$1$ quotient measure
  statements for $\mathbb{A}_{F,S} / \mathcal{O}_{F,S}$ matching the global API.
* `sAdditiveTamagawaMeasure_gaussianRationals_empty_ne`: concrete sharpness witness over
  $\mathbb{Q}(i)$ showing that $\nu_\emptyset \ne \nu_\infty$ when ramified primes lie outside $S$.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in
  J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Chapters 5 and 7.
* A. Weil, *Basic Number Theory*.
-/

open IsDedekindDomain MeasureTheory MeasureTheory.Measure MeasureTheory.RestrictedHaar
  NumberField Set
open scoped AdicCompletionExtension ENNReal NumberField NumberField.AdeleRing
  NumberField.AdelicTamagawa

namespace NumberField.AdelicTamagawa

public section

/-- The volume of $\mathcal{O}_{F_v}$ under `localFiniteTamagawaMeasure v` expressed directly via
the rational prime $p$ below $v$ and the local discriminant exponent $d(F_v/\mathbb{Q}_p)$:
$\nu_v(\mathcal{O}_{F_v}) = p^{-d(F_v/\mathbb{Q}_p)/2}$. -/
theorem localFiniteTamagawaMeasure_adicCompletionIntegers_eq_discriminantExponent
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ENNReal.ofReal
        (((Rat.HeightOneSpectrum.natGenerator (v.under (𝓞 ℚ)) : ℝ) ^
          TauCeti.discriminantExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ)
            (v.adicCompletion F)) ^ (-(1 / 2 : ℝ))) := by
  rw [localFiniteTamagawaMeasure_adicCompletionIntegers_eq_rpow,
    localDifferentNorm_eq_residueChar_pow_discriminantExponent v, Nat.cast_pow]

/-- Every quotient Haar measure on $\mathbb{A}_{F,S} / \mathcal{O}_{F,S}$ induced by
`sAdditiveTamagawaMeasure F S` has total volume $1$. -/
theorem sAdditiveTamagawaMeasure_quotient_univ (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    (νq : Measure (sAdeleRing F S ⧸ sIntegerSubgroup F S))
    [AddQuotientMeasureEqMeasurePreimage (sAdditiveTamagawaMeasure F S) νq] :
    νq Set.univ = 1 :=
  (addQuotientMeasureEqMeasurePreimage_univ
    (isAddFundamentalDomain_sAdeleFundamentalDomain F S (sAdditiveTamagawaMeasure F S)) νq).trans
    (sAdditiveTamagawaMeasure_fundamentalDomain F S)

/-- There exists an additive Haar measure on $\mathbb{A}_{F,S} / \mathcal{O}_{F,S}$ induced by
`sAdditiveTamagawaMeasure F S` of total volume $1$. -/
theorem exists_addQuotientMeasure_sAdditiveTamagawaMeasure (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    ∃ νq : Measure (sAdeleRing F S ⧸ sIntegerSubgroup F S),
      νq.IsAddHaarMeasure ∧
      AddQuotientMeasureEqMeasurePreimage (sAdditiveTamagawaMeasure F S) νq ∧
      νq Set.univ = 1 := by
  refine ⟨addQuotientHaarMeasure (sIntegerSubgroup F S) (sAdditiveTamagawaMeasure F S)
      (sAdeleFundamentalDomain F S), ?_, ?_, ?_⟩
  · exact isAddHaarMeasure_addQuotientHaarMeasure
      (isAddFundamentalDomain_sAdeleFundamentalDomain F S (sAdditiveTamagawaMeasure F S))
      (sAdditiveTamagawaMeasure_fundamentalDomain F S ▸ ENNReal.one_ne_top)
  · exact addQuotientMeasureEqMeasurePreimage_addQuotientHaarMeasure
      (isAddFundamentalDomain_sAdeleFundamentalDomain F S (sAdditiveTamagawaMeasure F S))
  · exact (addQuotientHaarMeasure_univ _ _ _).trans
      (sAdditiveTamagawaMeasure_fundamentalDomain F S)

/-- Concrete ramified sharpness witness for the $S$-local Tamagawa measure: over $\mathbb{Q}(i)$
with $S = \emptyset$, the discriminant is $-4$, so the covolume-$1$ Tamagawa measure on
$\mathbb{A}_{\mathbb{Q}(i),\emptyset}$ strictly differs from the raw Archimedean product measure. -/
theorem sAdditiveTamagawaMeasure_gaussianRationals_empty_ne :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
    let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
    let _ (w : InfinitePlace K) : MeasurableSpace w.Completion := borel _
    have _ (w : InfinitePlace K) : BorelSpace w.Completion := ⟨rfl⟩
    let _ (v : HeightOneSpectrum (𝓞 K)) : MeasurableSpace (v.adicCompletion K) := borel _
    have _ (v : HeightOneSpectrum (𝓞 K)) : BorelSpace (v.adicCompletion K) := ⟨rfl⟩
    sAdditiveTamagawaMeasure K ∅ ≠ sLocalProductTamagawaMeasure K ∅ := by
  let _ : Fact (¬ IsSquare (-1 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
  let _ (w : InfinitePlace K) : MeasurableSpace w.Completion := borel _
  have _ (w : InfinitePlace K) : BorelSpace w.Completion := ⟨rfl⟩
  let _ (v : HeightOneSpectrum (𝓞 K)) : MeasurableSpace (v.adicCompletion K) := borel _
  have _ (v : HeightOneSpectrum (𝓞 K)) : BorelSpace (v.adicCompletion K) := ⟨rfl⟩
  refine sAdditiveTamagawaMeasure_ne_sLocalProduct_empty_of_one_lt_natAbs_discr K ?_
  rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -1)
    isUnit_one.neg.squarefree (by decide)]
  norm_num

end

end NumberField.AdelicTamagawa
