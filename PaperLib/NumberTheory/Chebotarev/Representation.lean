module

public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import PaperLib.NumberTheory.Chebotarev.Bauer.ConjugateUnion
import PaperLib.NumberTheory.Chebotarev.Bauer.Density
import PaperLib.NumberTheory.Chebotarev.Bauer.Inclusion
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RepresentationTheory.Maschke
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible

/-!
# Frobenius Generation of Galois Groups and Trace Rigidity of Galois Representations

This module develops quantitative Frobenius hitting and single-choice Frobenius generation of finite
Galois groups over number fields, conjugacy-invariant traces and characteristic polynomials of
linear group representations, Frobenius traces and Frobenius characteristic polynomials attached to
Galois representations at unramified primes, Brauer–Nesbitt–Chebotarev density rigidity, and
Serre's one-half density rigidity theorem for abelian Galois characters with quadratic sharpness.

## Main declarations

- `NumberField.Chebotarev.nonempty_frobeniusPrimeSet_sdiff_of_isUpperDirichletDensityBound`,
  `NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_sdiff_of_zero`,
  `NumberField.Chebotarev.infinite_frobeniusPrimeSet_sdiff_of_zero`,
  `NumberField.Chebotarev.closure_frobenius_eq_top_of_isUpperDirichletDensityBound`,
  `NumberField.Chebotarev.iSup_zpowers_frobenius_eq_top_of_isUpperDirichletDensityBound`:
  quantitative Frobenius hitting of conjugacy classes and single-choice generation of `Gal(L / K)`.
- `Representation.conjTrace`, `Representation.conjCharpoly`,
  `NumberField.Chebotarev.frobeniusTrace`, `NumberField.Chebotarev.frobeniusCharpoly`:
  conjugacy-class and arithmetic Frobenius traces and characteristic polynomials of representations.
- `NumberField.Chebotarev.frobeniusTraceEqSet`,
  `NumberField.Chebotarev.hasNaturalDensity_frobeniusTraceEqSet`,
  `NumberField.Chebotarev.hasDirichletDensity_frobeniusTraceEqSet`,
  `NumberField.Chebotarev.nonempty_equiv_of_isUpperDirichletDensityBound`,
  `NumberField.Chebotarev.frobeniusCharpoly_eq_of_isUpperDirichletDensityBound`,
  `NumberField.Chebotarev.brauer_nesbitt_rigidity_tfae`: Brauer–Nesbitt–Chebotarev density and
  isomorphism rigidity of Galois representations over characteristic-zero fields.
- `MonoidHom.conjLift`, `NumberField.Chebotarev.characterEqPrimeSet`,
  `NumberField.Chebotarev.hasNaturalDensity_characterEqPrimeSet`,
  `NumberField.Chebotarev.hasDirichletDensity_characterEqPrimeSet`,
  `NumberField.Chebotarev.eq_of_isLowerDirichletDensityBound_gt_half`,
  `NumberField.Chebotarev.exists_cyclotomic_four_characters_ne_and_density_half`: Serre's `1 / 2`
  density rigidity for abelian Galois characters and quadratic sharpness over `ℚ(ζ_4) / ℚ`.
-/

public section

open _root_.Ideal IsDedekindDomain
open scoped NumberField symmDiff

/-! ### Quantitative Frobenius hitting and single-choice generation of Galois groups -/

namespace NumberField.Chebotarev

section FrobeniusGeneration

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- **Quantitative Frobenius hitting**: if `S` admits an upper Dirichlet-density bound
`δ < 1 / |Gal(L / K)|`, then for every conjugacy class `C` of `Gal(L / K)`, the difference
`frobeniusPrimeSet K L C \ S` is nonempty. -/
theorem nonempty_frobeniusPrimeSet_sdiff_of_isUpperDirichletDensityBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hS : NumberField.Set.IsUpperDirichletDensityBound S δ)
    (hδ : δ < 1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) (C : ConjClasses (L ≃ₐ[K] L)) :
    (frobeniusPrimeSet K L C \ S).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Ne, Set.sdiff_eq_empty]
  intro hsub
  have hlow := (hasDirichletDensity_frobeniusPrimeSet K L C).isLowerDirichletDensityBound
  have hup := hS.mono_set hsub
  have hle := hlow.le_of_isUpperDirichletDensityBound hup
  have h1le : (1 : ℝ) ≤ Nat.card C.carrier := by exact_mod_cast C.card_carrier_pos
  have hdiv : 1 / (Nat.card (L ≃ₐ[K] L) : ℝ) ≤
      (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) :=
    div_le_div_of_nonneg_right h1le (Nat.cast_nonneg _)
  linarith

private lemma symmDiff_sdiff_subset_right {α : Type*} (A B : Set α) : (A \ B) ∆ A ⊆ B := by
  rintro x (⟨⟨hA, _⟩, hnA⟩ | ⟨hA, hnAB⟩)
  · exact (hnA hA).elim
  · exact Classical.byContradiction fun hnB ↦ hnAB ⟨hA, hnB⟩

/-- If `S` has Dirichlet density `0`, then for every conjugacy class `C` of `Gal(L / K)`,
`frobeniusPrimeSet K L C \ S` has Dirichlet density `|C| / |Gal(L / K)|`. -/
theorem hasDirichletDensity_frobeniusPrimeSet_sdiff_of_zero
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : NumberField.Set.HasDirichletDensity S 0)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L C \ S)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
  (hasDirichletDensity_frobeniusPrimeSet K L C).of_symmDiff
    (hS.zero_of_subset (symmDiff_sdiff_subset_right _ _))

/-- If `S` has Dirichlet density `0`, then `frobeniusPrimeSet K L C \ S` is infinite for every
conjugacy class `C` of `Gal(L / K)`. -/
theorem infinite_frobeniusPrimeSet_sdiff_of_zero
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : NumberField.Set.HasDirichletDensity S 0)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    (frobeniusPrimeSet K L C \ S).Infinite :=
  (hasDirichletDensity_frobeniusPrimeSet_sdiff_of_zero hS C).infinite
    (C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

/-- If `S` has natural density `0`, then for every conjugacy class `C` of `Gal(L / K)`,
`frobeniusPrimeSet K L C \ S` has natural density `|C| / |Gal(L / K)|`. -/
theorem hasNaturalDensity_frobeniusPrimeSet_sdiff_of_zero
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : NumberField.Set.HasNaturalDensity S 0)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    NumberField.Set.HasNaturalDensity (frobeniusPrimeSet K L C \ S)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
  (hasNaturalDensity_frobeniusPrimeSet K L C).of_symmDiff
    (hS.zero_of_subset (symmDiff_sdiff_subset_right _ _))

/-- If `S` has natural density `0`, then `frobeniusPrimeSet K L C \ S` is nonempty for every
conjugacy class `C` of `Gal(L / K)`. -/
theorem nonempty_frobeniusPrimeSet_sdiff_of_hasNaturalDensity_zero
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : NumberField.Set.HasNaturalDensity S 0)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    (frobeniusPrimeSet K L C \ S).Nonempty :=
  nonempty_frobeniusPrimeSet_sdiff_of_isUpperDirichletDensityBound
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hS).isUpperDirichletDensityBound
    (div_pos zero_lt_one (Nat.cast_pos.mpr Nat.card_pos)) C

/-- If `S` is finite, then `frobeniusPrimeSet K L C \ S` is nonempty for every conjugacy class `C`
of `Gal(L / K)`. -/
theorem nonempty_frobeniusPrimeSet_sdiff_of_finite
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) (C : ConjClasses (L ≃ₐ[K] L)) :
    (frobeniusPrimeSet K L C \ S).Nonempty :=
  nonempty_frobeniusPrimeSet_sdiff_of_hasNaturalDensity_zero
    (NumberField.Set.hasNaturalDensity_of_finite hS) C

/-- **Single-choice Frobenius generation of `Gal(L / K)`**: if `S` admits an upper
Dirichlet-density bound `δ < 1 / |Gal(L / K)|` and `X ⊆ Gal(L / K)` contains at least one
arithmetic Frobenius element above every prime ideal `𝔭 ∉ ramifiedPrimes K L ∪ S`, then the
ordinary subgroup generated by `X` is all of `Gal(L / K)`. -/
theorem closure_frobenius_eq_top_of_isUpperDirichletDensityBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hS : NumberField.Set.IsUpperDirichletDensityBound S δ)
    (hδ : δ < 1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) → 𝔭 ∉ S →
      ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), ∃ σ ∈ X, IsArithFrobAt (𝓞 K) σ Q.1) :
    Subgroup.closure X = ⊤ := by
  refine Subgroup.closure_eq_top_of_forall_conjClasses_nonempty fun C ↦ ?_
  obtain ⟨𝔭, h𝔭C, h𝔭S⟩ :=
    nonempty_frobeniusPrimeSet_sdiff_of_isUpperDirichletDensityBound hS hδ C
  have h𝔭nr : 𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) :=
    frobeniusPrimeSet_subset_compl_ramifiedPrimes C h𝔭C
  obtain ⟨hur, hC⟩ := mem_frobeniusPrimeSet_iff.mp h𝔭C
  obtain ⟨Q, σ, hσX, hσFrob⟩ := hX 𝔭 h𝔭nr h𝔭S
  let _ : Q.1.IsPrime := Q.2.1
  let _ : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
  have hmk : ConjClasses.mk σ = C :=
    (artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hur Q.1 σ hσFrob).symm.trans hC
  exact ⟨σ, hσX, ConjClasses.mem_carrier_iff_mk_eq.mpr hmk⟩

/-- Function-parametrized single-choice Frobenius generation of `Gal(L / K)`: choosing a single
prime `Q 𝔭` above each `𝔭 ∉ ramifiedPrimes K L ∪ S` and an arithmetic Frobenius `σ 𝔭` at `Q 𝔭`
generates `Gal(L / K)` whenever `S` has upper Dirichlet-density bound `< 1 / |Gal(L / K)|`. -/
theorem iSup_zpowers_frobenius_eq_top_of_isUpperDirichletDensityBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hS : NumberField.Set.IsUpperDirichletDensityBound S δ)
    (hδ : δ < 1 / (Nat.card (L ≃ₐ[K] L) : ℝ))
    (Q : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)),
      𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) ∪ S →
      𝔭.asIdeal.primesOver (𝓞 L))
    (σ : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)),
      𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) ∪ S → (L ≃ₐ[K] L))
    (hσ : ∀ (𝔭 : HeightOneSpectrum (𝓞 K))
      (h𝔭 : 𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) ∪ S),
      IsArithFrobAt (𝓞 K) (σ 𝔭 h𝔭) (Q 𝔭 h𝔭).1) :
    Subgroup.closure
      {τ : L ≃ₐ[K] L | ∃ (𝔭 : HeightOneSpectrum (𝓞 K))
        (h𝔭 : 𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) ∪ S),
        σ 𝔭 h𝔭 = τ} = ⊤ := by
  refine closure_frobenius_eq_top_of_isUpperDirichletDensityBound hS hδ fun 𝔭 hnr hnotS ↦ ?_
  have h𝔭 : 𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) ∪ S :=
    fun h ↦ h.elim hnr hnotS
  exact ⟨Q 𝔭 h𝔭, σ 𝔭 h𝔭, ⟨𝔭, h𝔭, rfl⟩, hσ 𝔭 h𝔭⟩

/-- Single-choice Frobenius generation of `Gal(L / K)` outside a prime set `S` of Dirichlet density
`0`. -/
theorem closure_frobenius_eq_top_of_hasDirichletDensity_zero
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : NumberField.Set.HasDirichletDensity S 0)
    {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) → 𝔭 ∉ S →
      ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), ∃ σ ∈ X, IsArithFrobAt (𝓞 K) σ Q.1) :
    Subgroup.closure X = ⊤ :=
  closure_frobenius_eq_top_of_isUpperDirichletDensityBound hS.isUpperDirichletDensityBound
    (div_pos zero_lt_one (Nat.cast_pos.mpr Nat.card_pos)) hX

/-- Single-choice Frobenius generation of `Gal(L / K)` outside a prime set `S` of natural density
`0`. -/
theorem closure_frobenius_eq_top_of_hasNaturalDensity_zero
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : NumberField.Set.HasNaturalDensity S 0)
    {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) → 𝔭 ∉ S →
      ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), ∃ σ ∈ X, IsArithFrobAt (𝓞 K) σ Q.1) :
    Subgroup.closure X = ⊤ :=
  closure_frobenius_eq_top_of_hasDirichletDensity_zero
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hS) hX

/-- Single-choice Frobenius generation of `Gal(L / K)` outside a finite prime set `S`. -/
theorem closure_frobenius_eq_top_of_finite
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∉ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) → 𝔭 ∉ S →
      ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), ∃ σ ∈ X, IsArithFrobAt (𝓞 K) σ Q.1) :
    Subgroup.closure X = ⊤ :=
  closure_frobenius_eq_top_of_hasDirichletDensity_zero
    (NumberField.Set.hasDirichletDensity_of_finite hS) hX

end FrobeniusGeneration

end NumberField.Chebotarev

/-! ### Conjugacy-invariant traces and characteristic polynomials of group representations -/

namespace Representation

section CommRing

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

private def actionLinearEquiv (ρ : Representation k G V) (u : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ u) (ρ u⁻¹) (LinearMap.ext fun x ↦ ρ.self_inv_apply u x)
    (LinearMap.ext fun x ↦ ρ.inv_self_apply u x)

private lemma actionLinearEquiv_conj (ρ : Representation k G V) (u g : G) :
    (ρ.actionLinearEquiv u).conj (ρ g) = ρ (u * g * u⁻¹) := by
  ext x; simp [actionLinearEquiv, LinearEquiv.conj_apply]

/-- For any `k`-linear representation `ρ` of a group `G` on a `k`-module `V`, conjugate group
elements have equal module traces. -/
theorem trace_eq_of_isConj (ρ : Representation k G V) {g h : G} (hgh : IsConj g h) :
    LinearMap.trace k V (ρ g) = LinearMap.trace k V (ρ h) := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hgh
  rw [← ρ.actionLinearEquiv_conj u g, LinearMap.trace_conj']

/-- Isomorphic `k`-linear group representations induce identical functions `conjTrace` on
`ConjClasses G`. -/
theorem conjTrace_congr {ρ₁ : Representation k G V} {ρ₂ : Representation k G W} (e : ρ₁.Equiv ρ₂)
    (C : ConjClasses G) : ρ₁.conjTrace C = ρ₂.conjTrace C := by
  obtain ⟨g, rfl⟩ := C.exists_rep
  simp only [conjTrace_mk, ← e.conj_apply_self g, LinearMap.trace_conj']

section FiniteFree

variable [Module.Free k V] [Module.Finite k V] [Module.Free k W] [Module.Finite k W]

/-- For a representation `ρ` of a group `G` on a finite free `k`-module `V`, conjugate group
elements have identical characteristic polynomials. -/
theorem charpoly_eq_of_isConj (ρ : Representation k G V) {g h : G} (hgh : IsConj g h) :
    (ρ g).charpoly = (ρ h).charpoly := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hgh
  rw [← ρ.actionLinearEquiv_conj u g, LinearEquiv.charpoly_conj]

/-- The **conjugacy-class characteristic polynomial** of a representation `ρ` on a finite free
`k`-module `V`, descending `g ↦ (ρ g).charpoly` to `ConjClasses G`. -/
noncomputable def conjCharpoly (ρ : Representation k G V) : ConjClasses G → Polynomial k :=
  Quotient.lift (fun g ↦ (ρ g).charpoly) fun _ _ h ↦ ρ.charpoly_eq_of_isConj h

/-- Explicit quotient-lift characterization of `Representation.conjCharpoly`. -/
theorem conjCharpoly_def (ρ : Representation k G V) :
    ρ.conjCharpoly =
      Quotient.lift (fun g ↦ (ρ g).charpoly) fun _ _ h ↦ ρ.charpoly_eq_of_isConj h := by
  rw [conjCharpoly]

/-- Evaluating `ρ.conjCharpoly` on `ConjClasses.mk g` returns `(ρ g).charpoly`. -/
@[simp, grind =]
theorem conjCharpoly_mk (ρ : Representation k G V) (g : G) :
    ρ.conjCharpoly (ConjClasses.mk g) = (ρ g).charpoly := (rfl)

/-- Isomorphic representations on finite free `k`-modules induce identical functions `conjCharpoly`
on `ConjClasses G`. -/
theorem conjCharpoly_congr {ρ₁ : Representation k G V} {ρ₂ : Representation k G W}
    (e : ρ₁.Equiv ρ₂) (C : ConjClasses G) : ρ₁.conjCharpoly C = ρ₂.conjCharpoly C := by
  obtain ⟨g, rfl⟩ := C.exists_rep
  simp only [conjCharpoly_mk, ← e.conj_apply_self g, LinearEquiv.charpoly_conj]

/-- Every value of `Representation.conjCharpoly` is a monic polynomial. -/
theorem monic_conjCharpoly (ρ : Representation k G V) (C : ConjClasses G) :
    (ρ.conjCharpoly C).Monic := by obtain ⟨g, rfl⟩ := C.exists_rep; exact (ρ g).charpoly_monic

/-- Over a nontrivial commutative ring `k`, `conjCharpoly` has degree `Module.finrank k V`. -/
@[simp]
theorem natDegree_conjCharpoly [Nontrivial k] (ρ : Representation k G V) (C : ConjClasses G) :
    (ρ.conjCharpoly C).natDegree = Module.finrank k V := by
  obtain ⟨g, rfl⟩ := C.exists_rep; exact (ρ g).charpoly_natDegree

end FiniteFree

end CommRing

section Field

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Over a field `k`, `ρ.conjTrace (ConjClasses.mk g)` agrees with `ρ.character g`. -/
theorem conjTrace_eq_character (ρ : Representation k G V) (g : G) :
    ρ.conjTrace (ConjClasses.mk g) = ρ.character g := by rw [conjTrace_mk, Representation.character]

end Field

end Representation

/-! ### Arithmetic Frobenius traces and characteristic polynomials of Galois representations -/

namespace NumberField.Chebotarev

section FrobeniusTraceCharpoly

variable {K L k V W : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [CommRing k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The **Frobenius trace** $\mathrm{tr}_{\mathrm{Frob}}(\rho, \mathfrak{p}) \in k$ of a `k`-linear
Galois representation `ρ : Representation k (L ≃ₐ[K] L) V` at a maximal ideal `𝔭` of `𝓞 K`
unramified in `L`. -/
noncomputable def frobeniusTrace (ρ : Representation k (L ≃ₐ[K] L) V) (𝔭 : Ideal (𝓞 K))
    [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) : k :=
  ρ.conjTrace (artinSymbol 𝔭 hur)

/-- Explicit Artin-symbol characterization of `frobeniusTrace`. -/
theorem frobeniusTrace_def (ρ : Representation k (L ≃ₐ[K] L) V) (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    frobeniusTrace ρ 𝔭 hur = ρ.conjTrace (artinSymbol 𝔭 hur) := by rw [frobeniusTrace]

/-- Evaluating `frobeniusTrace` at any arithmetic Frobenius `σ` at a prime `Q` above `𝔭` yields
`LinearMap.trace k V (ρ σ)`. -/
theorem frobeniusTrace_eq_trace_of_isArithFrobAt (ρ : Representation k (L ≃ₐ[K] L) V)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭] (σ : L ≃ₐ[K] L) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    frobeniusTrace ρ 𝔭 hur = LinearMap.trace k V (ρ σ) := by
  rw [frobeniusTrace_def, artinSymbol_eq_mk_of_isArithFrobAt 𝔭 hur Q σ hσ,
    Representation.conjTrace_mk]

/-- `frobeniusTrace` is invariant under equivalence of `k`-linear Galois representations. -/
theorem frobeniusTrace_congr {ρ₁ : Representation k (L ≃ₐ[K] L) V}
    {ρ₂ : Representation k (L ≃ₐ[K] L) W} (e : ρ₁.Equiv ρ₂) (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    frobeniusTrace ρ₁ 𝔭 hur = frobeniusTrace ρ₂ 𝔭 hur :=
  Representation.conjTrace_congr e (artinSymbol 𝔭 hur)

section FiniteFree

variable [Module.Free k V] [Module.Finite k V] [Module.Free k W] [Module.Finite k W]

/-- The **Frobenius characteristic polynomial**
$P_{\mathrm{Frob}}(\rho, \mathfrak{p})(X) \in k[X]$ of a Galois representation `ρ` on a finite free
`k`-module `V` at a maximal ideal `𝔭` of `𝓞 K` unramified in `L`. -/
noncomputable def frobeniusCharpoly (ρ : Representation k (L ≃ₐ[K] L) V) (𝔭 : Ideal (𝓞 K))
    [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    Polynomial k :=
  ρ.conjCharpoly (artinSymbol 𝔭 hur)

/-- Explicit Artin-symbol characterization of `frobeniusCharpoly`. -/
theorem frobeniusCharpoly_def (ρ : Representation k (L ≃ₐ[K] L) V) (𝔭 : Ideal (𝓞 K))
    [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    frobeniusCharpoly ρ 𝔭 hur = ρ.conjCharpoly (artinSymbol 𝔭 hur) := by rw [frobeniusCharpoly]

/-- Evaluating `frobeniusCharpoly` at any arithmetic Frobenius `σ` at a prime `Q` above `𝔭` yields
`(ρ σ).charpoly`. -/
theorem frobeniusCharpoly_eq_charpoly_of_isArithFrobAt (ρ : Representation k (L ≃ₐ[K] L) V)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭] (σ : L ≃ₐ[K] L) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    frobeniusCharpoly ρ 𝔭 hur = (ρ σ).charpoly := by
  rw [frobeniusCharpoly_def, artinSymbol_eq_mk_of_isArithFrobAt 𝔭 hur Q σ hσ,
    Representation.conjCharpoly_mk]

/-- `frobeniusCharpoly` is invariant under equivalence of Galois representations on finite free
`k`-modules. -/
theorem frobeniusCharpoly_congr {ρ₁ : Representation k (L ≃ₐ[K] L) V}
    {ρ₂ : Representation k (L ≃ₐ[K] L) W} (e : ρ₁.Equiv ρ₂) (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    frobeniusCharpoly ρ₁ 𝔭 hur = frobeniusCharpoly ρ₂ 𝔭 hur :=
  Representation.conjCharpoly_congr e (artinSymbol 𝔭 hur)

/-- `frobeniusCharpoly` is monic at every unramified prime ideal `𝔭`. -/
theorem monic_frobeniusCharpoly (ρ : Representation k (L ≃ₐ[K] L) V) (𝔭 : Ideal (𝓞 K))
    [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    (frobeniusCharpoly ρ 𝔭 hur).Monic :=
  ρ.monic_conjCharpoly (artinSymbol 𝔭 hur)

/-- Over a nontrivial commutative ring `k`, `frobeniusCharpoly` has degree `Module.finrank k V`. -/
@[simp]
theorem natDegree_frobeniusCharpoly [Nontrivial k] (ρ : Representation k (L ≃ₐ[K] L) V)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    (frobeniusCharpoly ρ 𝔭 hur).natDegree = Module.finrank k V :=
  ρ.natDegree_conjCharpoly (artinSymbol 𝔭 hur)

end FiniteFree

end FrobeniusTraceCharpoly

section FrobeniusTraceField

variable {K L k V : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [Field k] [AddCommGroup V] [Module k V]

/-- Over a coefficient field `k`, `frobeniusTrace` at any arithmetic Frobenius `σ` above `𝔭` equals
`ρ.character σ`. -/
theorem frobeniusTrace_eq_character_of_isArithFrobAt (ρ : Representation k (L ≃ₐ[K] L) V)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭] (σ : L ≃ₐ[K] L) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    frobeniusTrace ρ 𝔭 hur = ρ.character σ :=
  frobeniusTrace_eq_trace_of_isArithFrobAt ρ 𝔭 hur Q σ hσ

end FrobeniusTraceField

/-! ### Brauer–Nesbitt–Chebotarev trace rigidity of Galois representations -/

section FrobeniusTraceEqSet

variable {K L k V₁ V₂ : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [CommRing k]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

variable (K) in
/-- The **Frobenius trace-agreement prime set** $\mathrm{EqTr}(\rho_1, \rho_2)$ of two `k`-linear
Galois representations `ρ₁, ρ₂` of `Gal(L / K)`: the set of height-one primes `𝔭` of `𝓞 K`
unramified in `L` at which `frobeniusTrace ρ₁ 𝔭.asIdeal = frobeniusTrace ρ₂ 𝔭.asIdeal`. -/
def frobeniusTraceEqSet (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 K) Q,
    frobeniusTrace ρ₁ 𝔭.asIdeal hur = frobeniusTrace ρ₂ 𝔭.asIdeal hur}

/-- Explicit set-comprehension characterization of `frobeniusTraceEqSet`. -/
theorem frobeniusTraceEqSet_def (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    frobeniusTraceEqSet K ρ₁ ρ₂ =
      {𝔭 | ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q,
        frobeniusTrace ρ₁ 𝔭.asIdeal hur = frobeniusTrace ρ₂ 𝔭.asIdeal hur} := by
  rw [frobeniusTraceEqSet]

/-- Membership characterization of `frobeniusTraceEqSet K ρ₁ ρ₂`. -/
@[grind =]
theorem mem_frobeniusTraceEqSet_iff {ρ₁ : Representation k (L ≃ₐ[K] L) V₁}
    {ρ₂ : Representation k (L ≃ₐ[K] L) V₂} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ frobeniusTraceEqSet K ρ₁ ρ₂ ↔
      ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q,
        frobeniusTrace ρ₁ 𝔭.asIdeal hur = frobeniusTrace ρ₂ 𝔭.asIdeal hur :=
  Iff.rfl

/-- Proof-independent characterization of membership in `frobeniusTraceEqSet` at an unramified
prime `𝔭`. -/
theorem mem_frobeniusTraceEqSet_iff_of_unramified {ρ₁ : Representation k (L ≃ₐ[K] L) V₁}
    {ρ₂ : Representation k (L ≃ₐ[K] L) V₂} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    𝔭 ∈ frobeniusTraceEqSet K ρ₁ ρ₂ ↔
      frobeniusTrace ρ₁ 𝔭.asIdeal hur = frobeniusTrace ρ₂ 𝔭.asIdeal hur :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hur, h⟩⟩

/-- Every prime in `frobeniusTraceEqSet K ρ₁ ρ₂` is unramified in `L`. -/
theorem frobeniusTraceEqSet_subset_compl_ramifiedPrimes (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    frobeniusTraceEqSet K ρ₁ ρ₂ ⊆ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
  fun 𝔭 ⟨hur, _⟩ hram ↦ (mem_ramifiedPrimes_iff 𝔭).mp (Finset.mem_coe.mp hram) hur

end FrobeniusTraceEqSet

section ClassUnionDensity

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

omit [IsGalois K L] in
private lemma sum_filter_conjClasses_card_eq {P : ConjClasses (L ≃ₐ[K] L) → Prop}
    [Fintype (ConjClasses (L ≃ₐ[K] L))] [DecidablePred P] :
    (∑ C ∈ Finset.univ.filter P, (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) =
      (Nat.card {g : L ≃ₐ[K] L // P (ConjClasses.mk g)} : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  have hcard : Nat.card {g : L ≃ₐ[K] L // P (ConjClasses.mk g)} =
      (Finset.univ.filter fun g : L ≃ₐ[K] L ↦ P (ConjClasses.mk g)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hpart : (Finset.univ.filter fun g : L ≃ₐ[K] L ↦ P (ConjClasses.mk g)) =
      (Finset.univ.filter P).biUnion
        (fun C ↦ Finset.univ.filter fun g : L ≃ₐ[K] L ↦ ConjClasses.mk g = C) := by
    ext g; simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun C _ ↦ ?_
    obtain ⟨x, rfl⟩ := C.exists_rep
    rw [ConjClasses.card_carrier_mk_eq_card_filter]
  · intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg₁ hg₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    exact hne (hg₁.symm.trans hg₂)

private lemma hasNaturalDensity_biUnion_frobeniusPrimeSet (P : ConjClasses (L ≃ₐ[K] L) → Prop) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) |
        ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q, P (artinSymbol 𝔭.asIdeal hur)}
      ((Nat.card {g : L ≃ₐ[K] L // P (ConjClasses.mk g)} : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  classical
  let _ : Fintype (ConjClasses (L ≃ₐ[K] L)) := Fintype.ofFinite (ConjClasses (L ≃ₐ[K] L))
  have hset :
      {𝔭 : HeightOneSpectrum (𝓞 K) |
        ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q, P (artinSymbol 𝔭.asIdeal hur)} =
      ⋃ C ∈ Finset.univ.filter P, frobeniusPrimeSet K L C := by
    ext 𝔭
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_frobeniusPrimeSet_iff]
    exact ⟨fun ⟨hur, hP⟩ ↦ ⟨artinSymbol 𝔭.asIdeal hur, hP, hur, rfl⟩,
      fun ⟨C, hP, hur, hC⟩ ↦ ⟨hur, hC ▸ hP⟩⟩
  have hdisj : ((Finset.univ.filter P : Finset (ConjClasses (L ≃ₐ[K] L))) :
      Set (ConjClasses (L ≃ₐ[K] L))).PairwiseDisjoint (frobeniusPrimeSet K L) :=
    fun _ _ _ _ hne ↦ disjoint_frobeniusPrimeSet hne
  rw [hset, ← sum_filter_conjClasses_card_eq]
  exact NumberField.Set.hasNaturalDensity_biUnion_finset
    (fun C _ ↦ hasNaturalDensity_frobeniusPrimeSet K L C) hdisj

end ClassUnionDensity

section BrauerNesbittRigidity

variable {K L k V₁ V₂ : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [Field k]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-- **Natural density of the Frobenius trace-agreement prime set**: `frobeniusTraceEqSet K ρ₁ ρ₂`
has natural density `#{g ∈ Gal(L / K) | ρ₁.character g = ρ₂.character g} / |Gal(L / K)|`. -/
theorem hasNaturalDensity_frobeniusTraceEqSet (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    NumberField.Set.HasNaturalDensity (frobeniusTraceEqSet K ρ₁ ρ₂)
      ((Nat.card {g : L ≃ₐ[K] L // ρ₁.character g = ρ₂.character g} : ℝ) /
        (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  simpa only [frobeniusTraceEqSet_def, frobeniusTrace_def, Representation.conjTrace_mk,
    Representation.character] using
    hasNaturalDensity_biUnion_frobeniusPrimeSet (K := K) (L := L)
      (fun C ↦ ρ₁.conjTrace C = ρ₂.conjTrace C)

/-- **Dirichlet density of the Frobenius trace-agreement prime set**: `frobeniusTraceEqSet K ρ₁ ρ₂`
has Dirichlet density `#{g ∈ Gal(L / K) | ρ₁.character g = ρ₂.character g} / |Gal(L / K)|`. -/
theorem hasDirichletDensity_frobeniusTraceEqSet (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    NumberField.Set.HasDirichletDensity (frobeniusTraceEqSet K ρ₁ ρ₂)
      ((Nat.card {g : L ≃ₐ[K] L // ρ₁.character g = ρ₂.character g} : ℝ) /
        (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_frobeniusTraceEqSet ρ₁ ρ₂)

/-- **Quantitative character rigidity of Galois representations**: if `S` admits an upper
Dirichlet-density bound `δ < 1 / |Gal(L / K)|` and `(ramifiedPrimes K L)ᶜ \ S ⊆
frobeniusTraceEqSet K ρ₁ ρ₂`, then `ρ₁.character = ρ₂.character`. -/
theorem character_eq_of_isUpperDirichletDensityBound {ρ₁ : Representation k (L ≃ₐ[K] L) V₁}
    {ρ₂ : Representation k (L ≃ₐ[K] L) V₂} {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hS : NumberField.Set.IsUpperDirichletDensityBound S δ)
    (hδ : δ < 1 / (Nat.card (L ≃ₐ[K] L) : ℝ))
    (hsub : (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ \ S ⊆
      frobeniusTraceEqSet K ρ₁ ρ₂) :
    ρ₁.character = ρ₂.character := by
  ext g
  obtain ⟨𝔭, h𝔭C, h𝔭S⟩ :=
    nonempty_frobeniusPrimeSet_sdiff_of_isUpperDirichletDensityBound hS hδ (ConjClasses.mk g)
  have h𝔭nr : 𝔭 ∈ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
    frobeniusPrimeSet_subset_compl_ramifiedPrimes _ h𝔭C
  have h𝔭eq := hsub ⟨h𝔭nr, h𝔭S⟩
  obtain ⟨hur, hC⟩ := mem_frobeniusPrimeSet_iff.mp h𝔭C
  have htr := (mem_frobeniusTraceEqSet_iff_of_unramified hur).mp h𝔭eq
  simpa only [frobeniusTrace_def, hC, Representation.conjTrace_eq_character] using htr

section CharZero

variable [CharZero k] [FiniteDimensional k V₁] [FiniteDimensional k V₂]

/-- **Quantitative Brauer–Nesbitt–Chebotarev isomorphism rigidity**: over a field `k` of
characteristic zero, if `S` admits an upper Dirichlet-density bound `δ < 1 / |Gal(L / K)|` and
`frobeniusTrace ρ₁ = frobeniusTrace ρ₂` outside `ramifiedPrimes K L ∪ S`, then `ρ₁` and `ρ₂` are
isomorphic `k`-linear representations of `Gal(L / K)`. -/
theorem nonempty_equiv_of_isUpperDirichletDensityBound {ρ₁ : Representation k (L ≃ₐ[K] L) V₁}
    {ρ₂ : Representation k (L ≃ₐ[K] L) V₂} {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hS : NumberField.Set.IsUpperDirichletDensityBound S δ)
    (hδ : δ < 1 / (Nat.card (L ≃ₐ[K] L) : ℝ))
    (hsub : (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ \ S ⊆
      frobeniusTraceEqSet K ρ₁ ρ₂) :
    Nonempty (ρ₁.Equiv ρ₂) :=
  have : NeZero (Nat.card (L ≃ₐ[K] L) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ₁ ρ₂
    (character_eq_of_isUpperDirichletDensityBound hS hδ hsub)

/-- **Quantitative Frobenius characteristic-polynomial rigidity**: over a field `k` of
characteristic zero, trace agreement outside a set `S` with upper Dirichlet-density bound
`δ < 1 / |Gal(L / K)|` forces equality of `frobeniusCharpoly` at *every* unramified prime ideal `𝔭`
of `𝓞 K`. -/
theorem frobeniusCharpoly_eq_of_isUpperDirichletDensityBound
    {ρ₁ : Representation k (L ≃ₐ[K] L) V₁} {ρ₂ : Representation k (L ≃ₐ[K] L) V₂}
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hS : NumberField.Set.IsUpperDirichletDensityBound S δ)
    (hδ : δ < 1 / (Nat.card (L ≃ₐ[K] L) : ℝ))
    (hsub : (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ \ S ⊆
      frobeniusTraceEqSet K ρ₁ ρ₂)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    frobeniusCharpoly ρ₁ 𝔭 hur = frobeniusCharpoly ρ₂ 𝔭 hur :=
  (nonempty_equiv_of_isUpperDirichletDensityBound hS hδ hsub).elim fun e ↦
    frobeniusCharpoly_congr e 𝔭 hur

/-- **Brauer–Nesbitt–Chebotarev rigidity (`TFAE`)**: over a field `k` of characteristic zero, two
finite-dimensional `k`-linear representations `ρ₁, ρ₂` of `Gal(L / K)` are isomorphic if and only
if their Frobenius traces agree at all unramified primes, agree outside finitely many unramified
primes, or agree on a set of natural or Dirichlet density `1`. -/
theorem brauer_nesbitt_rigidity_tfae (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    List.TFAE [
      Nonempty (ρ₁.Equiv ρ₂),
      frobeniusTraceEqSet K ρ₁ ρ₂ = (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ,
      ((ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ \
        frobeniusTraceEqSet K ρ₁ ρ₂).Finite,
      NumberField.Set.HasNaturalDensity (frobeniusTraceEqSet K ρ₁ ρ₂) 1,
      NumberField.Set.HasDirichletDensity (frobeniusTraceEqSet K ρ₁ ρ₂) 1] := by
  tfae_have 1 → 2 := fun ⟨e⟩ ↦ by
    refine Set.Subset.antisymm (frobeniusTraceEqSet_subset_compl_ramifiedPrimes ρ₁ ρ₂)
      fun 𝔭 h𝔭 ↦ ?_
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_ramifiedPrimes_iff, not_not] at h𝔭
    exact ⟨h𝔭, frobeniusTrace_congr e 𝔭.asIdeal h𝔭⟩
  tfae_have 2 → 3 := fun heq ↦ by rw [heq, Set.sdiff_self]; exact Set.finite_empty
  tfae_have 3 → 4 := fun hfin ↦ by
    have hram : NumberField.Set.HasNaturalDensity
        ((ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ) 1 := by
      simpa using (NumberField.Set.hasNaturalDensity_of_finite
        (ramifiedPrimes K L).finite_toSet).compl
    refine hram.of_finite_symmDiff (hfin.subset fun 𝔭 h𝔭 ↦ ?_)
    rcases Set.mem_symmDiff.mp h𝔭 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (h2 (frobeniusTraceEqSet_subset_compl_ramifiedPrimes ρ₁ ρ₂ h1)).elim
    · exact ⟨h1, h2⟩
  tfae_have 4 → 5 := NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
  tfae_have 5 → 1 := fun hdir ↦ by
    have hcompl : NumberField.Set.HasDirichletDensity (frobeniusTraceEqSet K ρ₁ ρ₂)ᶜ 0 := by
      simpa using hdir.compl
    exact nonempty_equiv_of_isUpperDirichletDensityBound hcompl.isUpperDirichletDensityBound
      (div_pos zero_lt_one (Nat.cast_pos.mpr Nat.card_pos)) fun _ ⟨_, hnotc⟩ ↦ not_not.mp hnotc
  tfae_finish

/-- Equivalence of `ρ₁` and `ρ₂` iff `frobeniusTraceEqSet K ρ₁ ρ₂ = (ramifiedPrimes K L)ᶜ`. -/
theorem nonempty_equiv_iff_frobeniusTraceEqSet_eq (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    Nonempty (ρ₁.Equiv ρ₂) ↔
      frobeniusTraceEqSet K ρ₁ ρ₂ = (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
  (brauer_nesbitt_rigidity_tfae ρ₁ ρ₂).out 1 2

/-- Equivalence of `ρ₁` and `ρ₂` iff Frobenius traces agree outside finitely many unramified
primes. -/
theorem nonempty_equiv_iff_finite_sdiff_frobeniusTraceEqSet (ρ₁ : Representation k (L ≃ₐ[K] L) V₁)
    (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    Nonempty (ρ₁.Equiv ρ₂) ↔
      ((ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ \
        frobeniusTraceEqSet K ρ₁ ρ₂).Finite :=
  (brauer_nesbitt_rigidity_tfae ρ₁ ρ₂).out 1 3

/-- Equivalence of `ρ₁` and `ρ₂` iff `frobeniusTraceEqSet K ρ₁ ρ₂` has natural density `1`. -/
theorem nonempty_equiv_iff_hasNaturalDensity_frobeniusTraceEqSet_one
    (ρ₁ : Representation k (L ≃ₐ[K] L) V₁) (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    Nonempty (ρ₁.Equiv ρ₂) ↔ NumberField.Set.HasNaturalDensity (frobeniusTraceEqSet K ρ₁ ρ₂) 1 :=
  (brauer_nesbitt_rigidity_tfae ρ₁ ρ₂).out 1 4

/-- Equivalence of `ρ₁` and `ρ₂` iff `frobeniusTraceEqSet K ρ₁ ρ₂` has Dirichlet density `1`. -/
theorem nonempty_equiv_iff_hasDirichletDensity_frobeniusTraceEqSet_one
    (ρ₁ : Representation k (L ≃ₐ[K] L) V₁) (ρ₂ : Representation k (L ≃ₐ[K] L) V₂) :
    Nonempty (ρ₁.Equiv ρ₂) ↔
      NumberField.Set.HasDirichletDensity (frobeniusTraceEqSet K ρ₁ ρ₂) 1 :=
  (brauer_nesbitt_rigidity_tfae ρ₁ ρ₂).out 1 5

end CharZero

end BrauerNesbittRigidity

end NumberField.Chebotarev

/-! ### Serre's one-half density rigidity for abelian Galois characters and quadratic sharpness -/

namespace MonoidHom

section ConjLift

variable {G A : Type*} [Group G] [CommMonoid A]

/-- Because `A` is commutative, any multiplicative homomorphism `χ : G →* A` is constant on
conjugacy classes of `G` and therefore descends to `ConjClasses G → A`. -/
def conjLift (χ : G →* A) : ConjClasses G → A :=
  Quotient.lift χ fun _ _ h ↦ isConj_iff_eq.mp (χ.map_isConj h)

/-- Explicit quotient-lift characterization of `MonoidHom.conjLift`. -/
theorem conjLift_def (χ : G →* A) :
    χ.conjLift = Quotient.lift χ fun _ _ h ↦ isConj_iff_eq.mp (χ.map_isConj h) := by rw [conjLift]

/-- Evaluating `χ.conjLift` on `ConjClasses.mk g` returns `χ g`. -/
@[simp, grind =]
theorem conjLift_mk (χ : G →* A) (g : G) : χ.conjLift (ConjClasses.mk g) = χ g := (rfl)

end ConjLift

end MonoidHom

namespace NumberField.Chebotarev

section SerreHalfDensity

variable {K L A : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [CommGroup A]

variable (K L) in
/-- The **character-agreement prime set** $\mathrm{EqChar}_{L/K}(\chi_1, \chi_2)$ of two abelian
Galois homomorphisms `χ₁, χ₂ : (L ≃ₐ[K] L) →* A`: the set of height-one primes `𝔭` of `𝓞 K`
unramified in `L` on whose Artin symbol `χ₁` and `χ₂` agree. -/
def characterEqPrimeSet (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 K) Q,
    χ₁.conjLift (artinSymbol 𝔭.asIdeal hur) = χ₂.conjLift (artinSymbol 𝔭.asIdeal hur)}

/-- Explicit set-comprehension characterization of `characterEqPrimeSet`. -/
theorem characterEqPrimeSet_def (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) :
    characterEqPrimeSet K L χ₁ χ₂ =
      {𝔭 | ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q,
        χ₁.conjLift (artinSymbol 𝔭.asIdeal hur) = χ₂.conjLift (artinSymbol 𝔭.asIdeal hur)} := by
  rw [characterEqPrimeSet]

/-- Membership characterization of `characterEqPrimeSet K L χ₁ χ₂`. -/
@[grind =]
theorem mem_characterEqPrimeSet_iff {χ₁ χ₂ : (L ≃ₐ[K] L) →* A} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ characterEqPrimeSet K L χ₁ χ₂ ↔
      ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q,
        χ₁.conjLift (artinSymbol 𝔭.asIdeal hur) = χ₂.conjLift (artinSymbol 𝔭.asIdeal hur) :=
  Iff.rfl

/-- Proof-independent characterization of membership in `characterEqPrimeSet` at an unramified
prime `𝔭`. -/
theorem mem_characterEqPrimeSet_iff_of_unramified {χ₁ χ₂ : (L ≃ₐ[K] L) →* A}
    {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    𝔭 ∈ characterEqPrimeSet K L χ₁ χ₂ ↔
      χ₁.conjLift (artinSymbol 𝔭.asIdeal hur) = χ₂.conjLift (artinSymbol 𝔭.asIdeal hur) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hur, h⟩⟩

/-- Every prime in `characterEqPrimeSet K L χ₁ χ₂` is unramified in `L`. -/
theorem characterEqPrimeSet_subset_compl_ramifiedPrimes (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) :
    characterEqPrimeSet K L χ₁ χ₂ ⊆ (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
  fun 𝔭 ⟨hur, _⟩ hram ↦ (mem_ramifiedPrimes_iff 𝔭).mp (Finset.mem_coe.mp hram) hur

/-- `characterEqPrimeSet K L χ χ` coincides with `(ramifiedPrimes K L)ᶜ`. -/
@[simp]
theorem characterEqPrimeSet_self (χ : (L ≃ₐ[K] L) →* A) :
    characterEqPrimeSet K L χ χ = (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))ᶜ := by
  refine Set.Subset.antisymm (characterEqPrimeSet_subset_compl_ramifiedPrimes χ χ) fun 𝔭 h𝔭 ↦ ?_
  rw [Set.mem_compl_iff, Finset.mem_coe, mem_ramifiedPrimes_iff, not_not] at h𝔭
  exact ⟨h𝔭, rfl⟩

omit [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] in
private lemma card_eq_sub_eq_card_ker_div {G : Type*} [Group G] (χ₁ χ₂ : G →* A) :
    Nat.card {g : G // χ₁ g = χ₂ g} = Nat.card (χ₁ / χ₂).ker :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun g ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, div_eq_one]

omit [IsGalois K L] in
private lemma card_ker_div_card_gal_eq_inv_index (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) :
    (Nat.card (χ₁ / χ₂).ker : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) =
      1 / ((χ₁ / χ₂).ker.index : ℝ) := by
  have hm := (χ₁ / χ₂).ker.card_mul_index
  have hker : (Nat.card (χ₁ / χ₂).ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hidx : ((χ₁ / χ₂).ker.index : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (χ₁ / χ₂).ker.index_pos.ne'
  rw [← hm]; push_cast; field_simp

/-- **Natural density of the character-agreement prime set (`|ker(χ₁ / χ₂)| / |G|` form)**:
`characterEqPrimeSet K L χ₁ χ₂` has natural density
`|ker (χ₁ / χ₂)| / |Gal(L / K)|`. -/
theorem hasNaturalDensity_characterEqPrimeSet_card_div (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) :
    NumberField.Set.HasNaturalDensity (characterEqPrimeSet K L χ₁ χ₂)
      ((Nat.card (χ₁ / χ₂).ker : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  rw [← card_eq_sub_eq_card_ker_div]
  simpa only [characterEqPrimeSet_def, MonoidHom.conjLift_mk] using
    hasNaturalDensity_biUnion_frobeniusPrimeSet (K := K) (L := L)
      (fun C ↦ χ₁.conjLift C = χ₂.conjLift C)

/-- **Dirichlet density of the character-agreement prime set (`|ker(χ₁ / χ₂)| / |G|` form)**:
`characterEqPrimeSet K L χ₁ χ₂` has Dirichlet density
`|ker (χ₁ / χ₂)| / |Gal(L / K)|`. -/
theorem hasDirichletDensity_characterEqPrimeSet_card_div (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) :
    NumberField.Set.HasDirichletDensity (characterEqPrimeSet K L χ₁ χ₂)
      ((Nat.card (χ₁ / χ₂).ker : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_characterEqPrimeSet_card_div χ₁ χ₂)

/-- **Natural density of the character-agreement prime set (`1 / [G : ker(χ₁ / χ₂)]` form)**:
`characterEqPrimeSet K L χ₁ χ₂` has natural density `1 / ((χ₁ / χ₂).ker.index : ℝ)`. -/
theorem hasNaturalDensity_characterEqPrimeSet (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) :
    NumberField.Set.HasNaturalDensity (characterEqPrimeSet K L χ₁ χ₂)
      (1 / ((χ₁ / χ₂).ker.index : ℝ)) :=
  card_ker_div_card_gal_eq_inv_index χ₁ χ₂ ▸ hasNaturalDensity_characterEqPrimeSet_card_div χ₁ χ₂

/-- **Dirichlet density of the character-agreement prime set (`1 / [G : ker(χ₁ / χ₂)]` form)**:
`characterEqPrimeSet K L χ₁ χ₂` has Dirichlet density `1 / ((χ₁ / χ₂).ker.index : ℝ)`. -/
theorem hasDirichletDensity_characterEqPrimeSet (χ₁ χ₂ : (L ≃ₐ[K] L) →* A) :
    NumberField.Set.HasDirichletDensity (characterEqPrimeSet K L χ₁ χ₂)
      (1 / ((χ₁ / χ₂).ker.index : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_characterEqPrimeSet χ₁ χ₂)

omit [IsGalois K L] in
/-- If `χ₁ ≠ χ₂`, then `(χ₁ / χ₂).ker` is a proper subgroup of `Gal(L / K)` of index at least
`2`. -/
theorem two_le_index_ker_div_of_ne {χ₁ χ₂ : (L ≃ₐ[K] L) →* A} (hne : χ₁ ≠ χ₂) :
    2 ≤ (χ₁ / χ₂).ker.index := by
  have hpos : 0 < (χ₁ / χ₂).ker.index := (χ₁ / χ₂).ker.index_pos
  have hne1 : (χ₁ / χ₂).ker.index ≠ 1 := by
    rwa [Ne, Subgroup.index_eq_one, MonoidHom.ker_eq_top_iff, div_eq_one]
  omega

omit [IsGalois K L] in
/-- **Density dichotomy bound**: if `χ₁ ≠ χ₂`, then `1 / ((χ₁ / χ₂).ker.index : ℝ) ≤ 1 / 2`. -/
theorem inv_index_ker_div_le_half_of_ne {χ₁ χ₂ : (L ≃ₐ[K] L) →* A} (hne : χ₁ ≠ χ₂) :
    1 / ((χ₁ / χ₂).ker.index : ℝ) ≤ 1 / 2 :=
  one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast two_le_index_ker_div_of_ne hne)

/-- If `χ₁ ≠ χ₂`, then `1 / 2` is an upper Dirichlet-density bound for
`characterEqPrimeSet K L χ₁ χ₂`. -/
theorem isUpperDirichletDensityBound_characterEqPrimeSet_half_of_ne
    {χ₁ χ₂ : (L ≃ₐ[K] L) →* A} (hne : χ₁ ≠ χ₂) :
    NumberField.Set.IsUpperDirichletDensityBound (characterEqPrimeSet K L χ₁ χ₂) (1 / 2) :=
  (hasDirichletDensity_characterEqPrimeSet χ₁ χ₂).isUpperDirichletDensityBound.mono
    (inv_index_ker_div_le_half_of_ne hne)

/-- **Serre's `1 / 2`-density rigidity (lower-bound form)**: if `T ⊆ characterEqPrimeSet K L χ₁ χ₂`
admits a lower Dirichlet-density bound `δ > 1 / 2`, then `χ₁ = χ₂`. -/
theorem eq_of_isLowerDirichletDensityBound_gt_half {χ₁ χ₂ : (L ≃ₐ[K] L) →* A}
    {T : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hT : T ⊆ characterEqPrimeSet K L χ₁ χ₂)
    (hlow : NumberField.Set.IsLowerDirichletDensityBound T δ) (hδ : 1 / 2 < δ) :
    χ₁ = χ₂ := by
  by_contra hne
  have hup := (isUpperDirichletDensityBound_characterEqPrimeSet_half_of_ne hne).mono_set hT
  linarith [hlow.le_of_isUpperDirichletDensityBound hup]

/-- **Serre's `1 / 2`-density rigidity (Dirichlet-density form)**: if `χ₁` and `χ₂` agree on a
subset `T` of Dirichlet density `δ > 1 / 2`, then `χ₁ = χ₂`. -/
theorem eq_of_hasDirichletDensity_gt_half {χ₁ χ₂ : (L ≃ₐ[K] L) →* A}
    {T : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hT : T ⊆ characterEqPrimeSet K L χ₁ χ₂)
    (hdens : NumberField.Set.HasDirichletDensity T δ) (hδ : 1 / 2 < δ) :
    χ₁ = χ₂ :=
  eq_of_isLowerDirichletDensityBound_gt_half hT hdens.isLowerDirichletDensityBound hδ

/-- **Serre's `1 / 2`-density rigidity (natural-density form)**: if `χ₁` and `χ₂` agree on a subset
`T` of natural density `δ > 1 / 2`, then `χ₁ = χ₂`. -/
theorem eq_of_hasNaturalDensity_gt_half {χ₁ χ₂ : (L ≃ₐ[K] L) →* A}
    {T : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hT : T ⊆ characterEqPrimeSet K L χ₁ χ₂)
    (hdens : NumberField.Set.HasNaturalDensity T δ) (hδ : 1 / 2 < δ) :
    χ₁ = χ₂ :=
  eq_of_hasDirichletDensity_gt_half hT
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hdens) hδ

end SerreHalfDensity

/-- **Quadratic sharpness at density `1 / 2` over `ℚ`**: for the quadratic cyclotomic field
`L = CyclotomicField 4 ℚ` (`[L : ℚ] = 2`), there exist distinct group homomorphisms
`χ₁ ≠ χ₂ : Gal(L / ℚ) →* ℚˣ` whose agreement prime set `characterEqPrimeSet ℚ L χ₁ χ₂` has exact
natural and Dirichlet density `1 / 2`. -/
theorem exists_cyclotomic_four_characters_ne_and_density_half :
    let L := CyclotomicField 4 ℚ
    let _ : IsCyclotomicExtension {4} ℚ L := CyclotomicField.isCyclotomicExtension 4 ℚ
    let _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {4} ℚ L
    Module.finrank ℚ L = 2 ∧
    ∃ χ₁ χ₂ : (L ≃ₐ[ℚ] L) →* ℚˣ,
      χ₁ ≠ χ₂ ∧
      NumberField.Set.HasNaturalDensity (characterEqPrimeSet ℚ L χ₁ χ₂) (1 / 2) ∧
      NumberField.Set.HasDirichletDensity (characterEqPrimeSet ℚ L χ₁ χ₂) (1 / 2) := by
  let L := CyclotomicField 4 ℚ
  let _ : IsCyclotomicExtension {4} ℚ L := CyclotomicField.isCyclotomicExtension 4 ℚ
  let _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {4} ℚ L
  have hdeg : Module.finrank ℚ L = 2 := by rw [IsCyclotomicExtension.Rat.finrank 4]; decide
  refine ⟨hdeg, ?_⟩
  let e := IsCyclotomicExtension.Rat.galEquivZMod 4 L
  have hu : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide
  have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
  let φ : (ZMod 4)ˣ →* ℚˣ :=
    { toFun := fun u ↦ if u = 1 then 1 else -1
      map_one' := rfl
      map_mul' := fun x y ↦ by
        rcases hu x with rfl | rfl <;> rcases hu y with rfl | rfl <;> simp [hne] }
  have hφ1 : φ 1 = 1 := rfl
  have hφneg : φ (-1) = -1 := by
    change (if (-1 : (ZMod 4)ˣ) = 1 then (1 : ℚˣ) else -1) = -1; simp [hne]
  let χ₁ : (L ≃ₐ[ℚ] L) →* ℚˣ := 1
  let χ₂ : (L ≃ₐ[ℚ] L) →* ℚˣ := φ.comp e.toMonoidHom
  have hχne : χ₁ ≠ χ₂ := fun h ↦ by
    have happ := DFunLike.congr_fun h (e.symm (-1))
    change (1 : ℚˣ) = φ (e (e.symm (-1))) at happ
    rw [e.apply_symm_apply, hφneg] at happ
    exact absurd (congrArg Units.val happ) (by norm_num)
  have hidx : (χ₁ / χ₂).ker.index = 2 := by
    have hker : (χ₁ / χ₂).ker = ⊥ := by
      ext σ
      rw [Subgroup.mem_bot, MonoidHom.mem_ker]
      change (1 : ℚˣ) / φ (e σ) = 1 ↔ σ = 1
      rw [one_div, inv_eq_one]
      constructor
      · intro hφ
        rcases hu (e σ) with he1 | he1
        · exact e.injective (he1.trans (map_one e).symm)
        · rw [he1, hφneg] at hφ
          exact absurd (congrArg Units.val hφ) (by norm_num)
      · rintro rfl
        rw [map_one, hφ1]
    rw [hker, Subgroup.index_bot, IsGalois.card_aut_eq_finrank, hdeg]
  have hnat : NumberField.Set.HasNaturalDensity (characterEqPrimeSet ℚ L χ₁ χ₂) (1 / 2) := by
    simpa only [hidx, Nat.cast_two] using
      hasNaturalDensity_characterEqPrimeSet (K := ℚ) (L := L) χ₁ χ₂
  exact ⟨χ₁, χ₂, hχne, hnat, NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hnat⟩

end NumberField.Chebotarev
