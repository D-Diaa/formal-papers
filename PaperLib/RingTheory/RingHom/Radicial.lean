module

public import PaperLib.RingTheory.RingHom.Epimorphism
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.RingHom.Integral
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.Unramified.Diagonal

/-!
# Radicial Ring Homomorphisms and Spectral Homeomorphisms

Radicial `R`-algebras (`Algebra.IsRadicial`) and radicial homomorphisms of commutative rings
(`RingHom.Radicial`), defined by nilpotence of all diagonal differences `b ⊗ₜ 1 - 1 ⊗ₜ b` in
`S ⊗[R] S`: five-way characterization via the multiplication kernel, field/reduced cancellation,
cobase-changed prime spectra, and purely inseparable residue-field extensions; equivalence with
scheme-theoretic universal injectivity (`AlgebraicGeometry.UniversallyInjective`) of
`AlgebraicGeometry.Spec.map` (`RingHom.radicial_iff_universallyInjective_specMap`,
`Algebra.isRadicial_iff_universallyInjective_specMap`); radiciality of epimorphisms and Frobenius
maps; unramified rigidity (`IsEpi ↔ IsRadicial ∧ FormallyUnramified` under `EssFiniteType`) and
étale consequences; functoriality, Zariski source locality, faithfully flat descent, target
non-locality, universal spectral homeomorphisms, and explicit witnesses.

## Main declarations

- `Algebra.IsRadicial`, `Algebra.isRadicial_def`, `Algebra.isRadicial_iff`,
  `RingHom.Radicial`, `RingHom.radicial_def`, `RingHom.Radicial.toAlgebra`,
  `RingHom.radicial_algebraMap`, `RingHom.radicial_iff_forall_isNilpotent`.
- `Algebra.IsRadicial.ext_of_isReduced`, `RingHom.Radicial.ext_of_isReduced`,
  `Algebra.ker_lmul_le_nilradical_iff_comap_surjective`,
  `RingHom.ker_lmul_le_nilradical_iff_comap_surjective`,
  `Algebra.isRadicial_tfae`, `RingHom.radicial_tfae`,
  `RingHom.radicial_iff_universallyInjective_specMap`,
  `Algebra.isRadicial_iff_universallyInjective_specMap`,
  `RingHom.Radicial.comap_injective`, `RingHom.Radicial.isPurelyInseparable_residueFieldMap`.
- `Algebra.IsRadicial.of_isEpi`, `RingHom.IsEpimorphism.radicial`,
  `RingHom.Radicial.of_pow_prime_mem_range`, `RingHom.Radicial.frobenius`,
  `Algebra.isEpi_iff_isRadicial_and_formallyUnramified`,
  `RingHom.isEpimorphism_iff_radicial_and_formallyUnramified`,
  `Algebra.Etale.isRadicial_iff_flat_and_isEpi`,
  `RingHom.Etale.radicial_iff_flat_and_isEpimorphism`,
  `RingHom.Etale.bijective_iff_radicial_and_faithfullyFlat`,
  `RingHom.Etale.bijective_iff_radicial_and_comap_surjective`.
- `Algebra.IsRadicial.trans`, `Algebra.IsRadicial.of_restrictScalars`,
  `Algebra.IsRadicial.baseChange`, `RingHom.Radicial.comp`, `RingHom.Radicial.of_comp`,
  `RingHom.Radicial.isStableUnderBaseChange`, `RingHom.Radicial.holdsForLocalization`,
  `RingHom.Radicial.holdsForLocalizationAway`, `RingHom.Radicial.localizationPreserves`,
  `RingHom.Radicial.ofLocalizationSpan`, `RingHom.Radicial.codescendsAlong_faithfullyFlat`,
  `RingHom.Radicial.not_radicial_algebraMap_rat_prod`,
  `RingHom.Radicial.not_ofLocalizationSpanTarget`.
- `RingHom.Radicial.isHomeomorph_comap`, `Algebra.IsRadicial.isHomeomorph_comap_tensorProduct`,
  `RingHom.Radicial.isHomeomorph_comap_tensorProduct`.
- `RingHom.Radicial.radicial_frobenius_polynomial_zmodTwo`,
  `RingHom.Radicial.isIntegral_frobenius_polynomial_zmodTwo`,
  `RingHom.Radicial.isHomeomorph_comap_frobenius_polynomial_zmodTwo`,
  `RingHom.Radicial.not_formallyUnramified_frobenius_polynomial_zmodTwo`,
  `RingHom.Radicial.not_isEpimorphism_frobenius_polynomial_zmodTwo`,
  `RingHom.Radicial.not_radicial_algebraMap_rat_polynomial`,
  `RingHom.Radicial.not_radicial_algebraMap_int_prod`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w
namespace Algebra
/-- A commutative `R`-algebra `S` is *radicial* over `R` if for every `b : S`, the diagonal
difference `b ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b` is nilpotent in `S ⊗[R] S`. -/
class IsRadicial (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- Every element `b ⊗ₜ 1 - 1 ⊗ₜ b` in `S ⊗[R] S` is nilpotent. -/
  isNilpotent_tmul_sub : ∀ b : S, IsNilpotent (b ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] b)

/-- Definitional equivalence unfolding `Algebra.IsRadicial R S`. -/
theorem isRadicial_def (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] :
    Algebra.IsRadicial R S ↔ ∀ b : S, IsNilpotent (b ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] b) :=
  ⟨fun h ↦ h.isNilpotent_tmul_sub, fun h ↦ ⟨h⟩⟩

/-- Equivalence unfolding `Algebra.IsRadicial R S` into nilpotence of diagonal differences. -/
@[simp, grind =] theorem isRadicial_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    Algebra.IsRadicial R S ↔ ∀ b : S, IsNilpotent (b ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] b) :=
  ⟨fun h ↦ h.isNilpotent_tmul_sub, fun h ↦ ⟨h⟩⟩
end Algebra
namespace RingHom
/-- A homomorphism `f : R →+* S` of commutative rings is *radicial* if `S` is a radicial
`R`-algebra via `f.toAlgebra`. -/
@[algebraize RingHom.Radicial.toAlgebra]
def Radicial {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.IsRadicial R S _ _ f.toAlgebra

/-- Definitional unfolding of `RingHom.Radicial` to `Algebra.IsRadicial` via `f.toAlgebra`. -/
theorem radicial_def {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    f.Radicial = @Algebra.IsRadicial R S _ _ f.toAlgebra := rfl

/-- Helper lemma for `algebraize` turning `f.Radicial` into `Algebra.IsRadicial`. -/
theorem Radicial.toAlgebra {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.Radicial) : @Algebra.IsRadicial R S _ _ f.toAlgebra := hf

/-- `algebraMap R S` is radicial if and only if `S` is a radicial `R`-algebra. -/
@[simp, grind =] theorem radicial_algebraMap {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).Radicial ↔ Algebra.IsRadicial R S := by
  simp only [Radicial]; congr!; exact Algebra.algebra_ext _ _ fun _ ↦ rfl

/-- A ring homomorphism `f : R →+* S` is radicial if and only if every diagonal difference
`b ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b` in `S ⊗[R] S` is nilpotent. -/
theorem radicial_iff_forall_isNilpotent {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} :
    f.Radicial ↔
      let _ := f.toAlgebra
      ∀ b : S, IsNilpotent (b ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] b) := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.isRadicial_iff
end RingHom
namespace Algebra
section DiagonalAndReduced

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra `S` is radicial if and only if the kernel of the multiplication map
`S ⊗[R] S →+* S` is contained in `nilradical (S ⊗[R] S)`. -/
theorem isRadicial_iff_ker_lmul_le_nilradical :
    Algebra.IsRadicial R S ↔
      RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom ≤ nilradical (S ⊗[R] S) := by
  change Algebra.IsRadicial R S ↔ KaehlerDifferential.ideal R S ≤ nilradical (S ⊗[R] S)
  rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le, Set.range_subset_iff,
    isRadicial_iff]
  refine forall_congr' fun b ↦ ?_
  rw [SetLike.mem_coe, mem_nilradical, ← neg_sub, isNilpotent_neg_iff]

/-- Equivalence between `ker (lmul' R) ≤ nilradical (S ⊗[R] S)` and surjectivity of
`PrimeSpectrum.comap (lmul' R)`. -/
theorem ker_lmul_le_nilradical_iff_comap_surjective :
    RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom ≤ nilradical (S ⊗[R] S) ↔
      Function.Surjective
        (PrimeSpectrum.comap (Algebra.TensorProduct.lmul' R (S := S)).toRingHom) := by
  let μ : S ⊗[R] S →+* S := (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
  have hμ : Function.Surjective μ := fun s ↦ ⟨s ⊗ₜ[R] 1, by simp [μ]⟩
  refine ⟨fun hker P ↦ ?_, fun hsurj x hx ↦ ?_⟩
  · have hle : RingHom.ker μ ≤ P.asIdeal := hker.trans (nilradical_le_prime P.asIdeal)
    refine ⟨⟨P.asIdeal.map μ, P.asIdeal.map_isPrime_of_surjective hμ hle⟩, PrimeSpectrum.ext ?_⟩
    exact (P.asIdeal.comap_map_of_surjective μ hμ).trans (sup_eq_left.mpr hle)
  · rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro J hJ
    obtain ⟨q, hq⟩ := hsurj ⟨J, hJ⟩
    have hJeq : q.asIdeal.comap μ = J := congrArg PrimeSpectrum.asIdeal hq
    rw [← hJeq, Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact q.asIdeal.zero_mem

/-- An `R`-algebra `S` is radicial if and only if the diagonal map on prime spectra
`PrimeSpectrum.comap (lmul' R)` is surjective. -/
theorem isRadicial_iff_comap_lmul_surjective :
    Algebra.IsRadicial R S ↔
      Function.Surjective
        (PrimeSpectrum.comap (Algebra.TensorProduct.lmul' R (S := S)).toRingHom) :=
  isRadicial_iff_ker_lmul_le_nilradical.trans ker_lmul_le_nilradical_iff_comap_surjective

/-- Any two `R`-algebra homomorphisms from a radicial `R`-algebra `S` into a reduced commutative
ring `K` (in any universe) are equal. -/
theorem IsRadicial.algHom_ext_of_isReduced [h : Algebra.IsRadicial R S]
    {K : Type w} [CommRing K] [IsReduced K] [Algebra R K] {g₁ g₂ : S →ₐ[R] K} : g₁ = g₂ := by
  ext b
  let ψ : S ⊗[R] S →ₐ[R] K := Algebra.TensorProduct.productMap g₁ g₂
  have hnil : IsNilpotent (ψ (b ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] b)) :=
    (h.isNilpotent_tmul_sub b).map ψ
  have hdiff : ψ (b ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] b) = g₁ b - g₂ b := by simp [ψ]
  rw [hdiff] at hnil
  exact sub_eq_zero.mp hnil.eq_zero

/-- Arbitrary-universe reduced-ring right-cancellation for a radicial `R`-algebra `S`. -/
theorem IsRadicial.ext_of_isReduced [Algebra.IsRadicial R S]
    {K : Type w} [CommRing K] [IsReduced K] {g₁ g₂ : S →+* K}
    (h : g₁.comp (algebraMap R S) = g₂.comp (algebraMap R S)) : g₁ = g₂ := by
  let _ : Algebra R K := (g₁.comp (algebraMap R S)).toAlgebra
  let G₁ : S →ₐ[R] K := { g₁ with commutes' := fun _ ↦ rfl }
  let G₂ : S →ₐ[R] K := { g₂ with commutes' := fun r ↦ congr($h.symm r) }
  exact congrArg AlgHom.toRingHom (IsRadicial.algHom_ext_of_isReduced : G₁ = G₂)

/-- An `R`-algebra `S` is radicial if and only if any two ring homomorphisms `S →+* K` into a
field `K` that agree on `R` are equal. -/
theorem isRadicial_iff_forall_field :
    Algebra.IsRadicial R S ↔
      ∀ (K : Type v) [Field K] (g₁ g₂ : S →+* K),
        g₁.comp (algebraMap R S) = g₂.comp (algebraMap R S) → g₁ = g₂ := by
  refine ⟨fun _ K _ g₁ g₂ hg ↦ IsRadicial.ext_of_isReduced hg, fun hK ↦ ?_⟩
  rw [isRadicial_iff]
  intro b
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  have _ : P.IsPrime := hP
  let π : S ⊗[R] S →+* P.ResidueField := algebraMap (S ⊗[R] S) P.ResidueField
  let g₁ : S →+* P.ResidueField := π.comp Algebra.TensorProduct.includeLeftRingHom
  let g₂ : S →+* P.ResidueField := π.comp Algebra.TensorProduct.includeRight.toRingHom
  have hg : g₁.comp (algebraMap R S) = g₂.comp (algebraMap R S) := by
    ext r; simp [g₁, g₂, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have heq : g₁ = g₂ := hK P.ResidueField g₁ g₂ hg
  rw [← Ideal.algebraMap_residueField_eq_zero, map_sub]
  exact sub_eq_zero.mpr (congr($heq b))

private theorem comap_tensorProduct_injective_of_forall_field
    {T : Type w} [CommRing T] [Algebra R T]
    (hK : ∀ (K : Type (max w v)) [Field K] (g₁ g₂ : S →+* K),
      g₁.comp (algebraMap R S) = g₂.comp (algebraMap R S) → g₁ = g₂) :
    Function.Injective (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) := by
  intro P₁ P₂ hP
  let p : PrimeSpectrum T := PrimeSpectrum.comap (algebraMap T (T ⊗[R] S)) P₁
  let k := p.asIdeal.ResidueField
  let K₁ := P₁.asIdeal.ResidueField
  let K₂ := P₂.asIdeal.ResidueField
  let α₁ : k →+* K₁ := Ideal.ResidueField.map p.asIdeal P₁.asIdeal (algebraMap T (T ⊗[R] S)) rfl
  let α₂ : k →+* K₂ := Ideal.ResidueField.map p.asIdeal P₂.asIdeal (algebraMap T (T ⊗[R] S))
    (congrArg PrimeSpectrum.asIdeal hP)
  let _ : Algebra k K₁ := α₁.toAlgebra
  let _ : Algebra k K₂ := α₂.toAlgebra
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K₁ ⊗[k] K₂)
  let L : Type (max w v) := (K₁ ⊗[k] K₂) ⧸ M
  let _ : Field L := Ideal.Quotient.field M
  let ι₁ : K₁ →+* L := (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom
  let ι₂ : K₂ →+* L := (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom
  have hια (x : k) : ι₁ (α₁ x) = ι₂ (α₂ x) := by
    have htmul : α₁ x ⊗ₜ[k] (1 : K₂) = (1 : K₁) ⊗ₜ[k] α₂ x :=
      calc α₁ x ⊗ₜ[k] (1 : K₂) = (x • (1 : K₁)) ⊗ₜ[k] (1 : K₂) := by
            rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
        _ = (1 : K₁) ⊗ₜ[k] (x • (1 : K₂)) := _root_.TensorProduct.smul_tmul x 1 1
        _ = (1 : K₁) ⊗ₜ[k] α₂ x := by
            rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
    exact congrArg (Ideal.Quotient.mk M) htmul
  let Φ₁ : T ⊗[R] S →+* L := ι₁.comp (algebraMap (T ⊗[R] S) K₁)
  let Φ₂ : T ⊗[R] S →+* L := ι₂.comp (algebraMap (T ⊗[R] S) K₂)
  have hΦT : Φ₁.comp (algebraMap T (T ⊗[R] S)) = Φ₂.comp (algebraMap T (T ⊗[R] S)) := by
    ext t
    have h1 := Ideal.ResidueField.map_algebraMap p.asIdeal P₁.asIdeal
      (algebraMap T (T ⊗[R] S)) rfl t
    have h2 := Ideal.ResidueField.map_algebraMap p.asIdeal P₂.asIdeal
      (algebraMap T (T ⊗[R] S)) (congrArg PrimeSpectrum.asIdeal hP) t
    change ι₁ (algebraMap (T ⊗[R] S) K₁ (algebraMap T (T ⊗[R] S) t)) =
      ι₂ (algebraMap (T ⊗[R] S) K₂ (algebraMap T (T ⊗[R] S) t))
    rw [← h1, ← h2]
    exact hια (algebraMap T k t)
  have hΦR : (Φ₁.comp Algebra.TensorProduct.includeRight.toRingHom).comp (algebraMap R S) =
      (Φ₂.comp Algebra.TensorProduct.includeRight.toRingHom).comp (algebraMap R S) := by
    ext r
    simpa [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
      using congr($hΦT (algebraMap R T r))
  have hΦS : Φ₁.comp Algebra.TensorProduct.includeRight.toRingHom =
      Φ₂.comp Algebra.TensorProduct.includeRight.toRingHom := hK L _ _ hΦR
  have hΦ : Φ₁ = Φ₂ := RingHom.ext fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul t s =>
      have hts : t ⊗ₜ[R] s = algebraMap T (T ⊗[R] S) t * Algebra.TensorProduct.includeRight s := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      have ht : Φ₁ (algebraMap T (T ⊗[R] S) t) = Φ₂ (algebraMap T (T ⊗[R] S) t) := congr($hΦT t)
      have hs' : Φ₁ (Algebra.TensorProduct.includeRight s) =
          Φ₂ (Algebra.TensorProduct.includeRight s) := congr($hΦS s)
      rw [hts, map_mul, map_mul, ht, hs']
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hker₁ : RingHom.ker Φ₁ = P₁.asIdeal := by
    ext z; simp [Φ₁, K₁, RingHom.mem_ker]
  have hker₂ : RingHom.ker Φ₂ = P₂.asIdeal := by
    ext z; simp [Φ₂, K₂, RingHom.mem_ker]
  exact PrimeSpectrum.ext (hker₁.symm.trans (hΦ ▸ hker₂))

/-- Universal spectral injectivity: if `S` is radicial over `R`, then `Spec(T ⊗[R] S) → Spec(T)`
is injective for every commutative `R`-algebra `T` in any universe `w`. -/
theorem IsRadicial.comap_tensorProduct_injective [Algebra.IsRadicial R S]
    (T : Type w) [CommRing T] [Algebra R T] :
    Function.Injective (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) :=
  comap_tensorProduct_injective_of_forall_field fun _ _ _ _ hg ↦ IsRadicial.ext_of_isReduced hg

/-- If `S` is radicial over `R`, then `PrimeSpectrum.comap (algebraMap R S)` is injective. -/
theorem IsRadicial.comap_injective [Algebra.IsRadicial R S] :
    Function.Injective (PrimeSpectrum.comap (algebraMap R S)) := by
  intro q₁ q₂ hq
  let e : R ⊗[R] S ≃ₐ[R] S := Algebra.TensorProduct.lid R S
  have he : algebraMap R S = e.toRingHom.comp (algebraMap R (R ⊗[R] S)) := by
    ext r; simp [e, Algebra.algebraMap_eq_smul_one]
  have h1 : PrimeSpectrum.comap (algebraMap R (R ⊗[R] S)) (PrimeSpectrum.comap e.toRingHom q₁) =
      PrimeSpectrum.comap (algebraMap R (R ⊗[R] S)) (PrimeSpectrum.comap e.toRingHom q₂) := by
    simp only [← PrimeSpectrum.comap_comp_apply, ← he, hq]
  have h2 := IsRadicial.comap_tensorProduct_injective (R := R) (S := S) R h1
  have hinv : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by ext x; simp
  have h3 := congrArg (PrimeSpectrum.comap e.symm.toRingHom) h2
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hinv,
    PrimeSpectrum.comap_id] at h3
  exact h3

/-- If `S` is radicial over `R`, every induced residue-field extension is purely inseparable. -/
theorem IsRadicial.isPurelyInseparable_residueFieldMap [Algebra.IsRadicial R S]
    (q : Ideal S) [q.IsPrime] :
    (Ideal.ResidueField.map (q.comap (algebraMap R S)) q (algebraMap R S)
      rfl).IsPurelyInseparable := by
  let p := q.comap (algebraMap R S)
  let φ := Ideal.ResidueField.map p q (algebraMap R S) rfl
  let _ : Algebra p.ResidueField q.ResidueField := φ.toAlgebra
  rw [RingHom.IsPurelyInseparable, isPurelyInseparable_iff_subsingleton_emb, subsingleton_iff]
  intro σ₁ σ₂
  apply AlgHom.toRingHom_injective
  apply Ideal.ResidueField.ringHom_ext
  refine IsRadicial.ext_of_isReduced (R := R) (S := S) ?_
  ext r
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, ← Ideal.ResidueField.map_algebraMap p q
    (algebraMap R S) rfl r]
  exact (σ₁.commutes (algebraMap R p.ResidueField r)).trans
    (σ₂.commutes (algebraMap R p.ResidueField r)).symm

private theorem ext_field_of_comap_injective_of_isPurelyInseparable
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap R S)))
    (hinsep : ∀ (q : Ideal S) [q.IsPrime],
      (Ideal.ResidueField.map (q.comap (algebraMap R S)) q (algebraMap R S)
        rfl).IsPurelyInseparable)
    {K : Type w} [Field K] (g₁ g₂ : S →+* K)
    (hg : g₁.comp (algebraMap R S) = g₂.comp (algebraMap R S)) : g₁ = g₂ := by
  let q₁ : Ideal S := RingHom.ker g₁
  let q₂ : Ideal S := RingHom.ker g₂
  have hq₁ : q₁.IsPrime := RingHom.ker_isPrime g₁
  have hq₂ : q₂.IsPrime := RingHom.ker_isPrime g₂
  have hcomap : PrimeSpectrum.comap (algebraMap R S) ⟨q₁, hq₁⟩ =
      PrimeSpectrum.comap (algebraMap R S) ⟨q₂, hq₂⟩ := by
    ext r; simpa [q₁, q₂, Ideal.mem_comap, RingHom.mem_ker] using congr($hg r = 0)
  have hq_eq : q₁ = q₂ := congrArg PrimeSpectrum.asIdeal (hinj hcomap)
  have hunit₁ : q₁.primeCompl ≤ (IsUnit.submonoid K).comap g₁ :=
    fun s hs ↦ (show g₁ s ≠ 0 from hs).isUnit
  have hunit₂ : q₁.primeCompl ≤ (IsUnit.submonoid K).comap g₂ := fun s hs ↦ by
    have hs₂ : s ∉ q₂ := hq_eq ▸ hs
    exact (show g₂ s ≠ 0 from hs₂).isUnit
  let G₁ : q₁.ResidueField →+* K := Ideal.ResidueField.lift q₁ g₁ le_rfl hunit₁
  let G₂ : q₁.ResidueField →+* K := Ideal.ResidueField.lift q₁ g₂ hq_eq.le hunit₂
  let φ := Ideal.ResidueField.map (q₁.comap (algebraMap R S)) q₁ (algebraMap R S) rfl
  let _ : Algebra (q₁.comap (algebraMap R S)).ResidueField q₁.ResidueField := φ.toAlgebra
  have _ : IsPurelyInseparable (q₁.comap (algebraMap R S)).ResidueField q₁.ResidueField :=
    hinsep q₁
  have hG_comp : G₁.comp φ = G₂.comp φ := by
    apply Ideal.ResidueField.ringHom_ext
    ext r; simpa [G₁, G₂, φ, RingHom.comp_apply] using congr($hg r)
  have hG : G₁ = G₂ := IsPurelyInseparable.injective_comp_algebraMap
    (q₁.comap (algebraMap R S)).ResidueField q₁.ResidueField K hG_comp
  ext s; simpa [G₁, G₂] using congr($hG (algebraMap S q₁.ResidueField s))

/-- An `R`-algebra `S` is radicial if and only if `PrimeSpectrum.comap (algebraMap R S)` is
injective and every induced residue-field extension is purely inseparable. -/
theorem isRadicial_iff_comap_injective_and_isPurelyInseparable :
    Algebra.IsRadicial R S ↔
      Function.Injective (PrimeSpectrum.comap (algebraMap R S)) ∧
        ∀ (q : Ideal S) [q.IsPrime],
          (Ideal.ResidueField.map (q.comap (algebraMap R S)) q (algebraMap R S)
            rfl).IsPurelyInseparable :=
  ⟨fun _ ↦ ⟨IsRadicial.comap_injective, IsRadicial.isPurelyInseparable_residueFieldMap⟩,
   fun ⟨hinj, hinsep⟩ ↦ isRadicial_iff_forall_field.mpr fun _ _ ↦
     ext_field_of_comap_injective_of_isPurelyInseparable hinj hinsep⟩
end DiagonalAndReduced
/-- **Five-way characterization of radicial `R`-algebras (`List.TFAE`)** in a common universe. -/
theorem isRadicial_tfae (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    List.TFAE
      [Algebra.IsRadicial R S,
       RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom ≤ nilradical (S ⊗[R] S),
       ∀ (K : Type u) [Field K] (g₁ g₂ : S →+* K),
         g₁.comp (algebraMap R S) = g₂.comp (algebraMap R S) → g₁ = g₂,
       ∀ (T : Type u) [CommRing T] [Algebra R T],
         Function.Injective (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))),
       Function.Injective (PrimeSpectrum.comap (algebraMap R S)) ∧
         ∀ (q : Ideal S) [q.IsPrime],
           (Ideal.ResidueField.map (q.comap (algebraMap R S)) q (algebraMap R S)
             rfl).IsPurelyInseparable] := by
  tfae_have 1 ↔ 2 := isRadicial_iff_ker_lmul_le_nilradical
  tfae_have 1 → 3 := fun _ _ _ _ _ hg ↦ IsRadicial.ext_of_isReduced hg
  tfae_have 3 → 4 := fun hK T _ _ ↦ comap_tensorProduct_injective_of_forall_field hK
  tfae_have 4 → 2 := fun h4 ↦ by
    rw [ker_lmul_le_nilradical_iff_comap_surjective]
    intro P
    let μ : S ⊗[R] S →+* S := (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
    have hsec : μ.comp (algebraMap S (S ⊗[R] S)) = RingHom.id S := by ext s; simp [μ]
    refine ⟨PrimeSpectrum.comap (algebraMap S (S ⊗[R] S)) P, h4 S ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply, hsec, PrimeSpectrum.comap_id]
  tfae_have 1 ↔ 5 := isRadicial_iff_comap_injective_and_isPurelyInseparable
  tfae_finish

/-- An `R`-algebra `S` is radicial if and only if `Spec(T ⊗[R] S) → Spec(T)` is injective for every
commutative `R`-algebra `T` in the same universe. -/
theorem isRadicial_iff_forall_comap_tensorProduct_injective
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Algebra.IsRadicial R S ↔
      ∀ (T : Type u) [CommRing T] [Algebra R T],
        Function.Injective (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) :=
  (isRadicial_tfae R S).out 1 4
end Algebra
namespace RingHom
section Characterization

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
/-- Arbitrary-universe right-cancellation into reduced commutative rings along a radicial map. -/
theorem Radicial.ext_of_isReduced {K : Type w} [CommRing K] [IsReduced K]
    {f : R →+* S} (hf : f.Radicial) {g₁ g₂ : S →+* K} (h : g₁.comp f = g₂.comp f) : g₁ = g₂ := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsRadicial R S := hf
  exact Algebra.IsRadicial.ext_of_isReduced h

/-- Equivalence of `ker lmul' ≤ nilradical` with surjectivity of `PrimeSpectrum.comap lmul'`. -/
theorem ker_lmul_le_nilradical_iff_comap_surjective (f : R →+* S) :
    let _ := f.toAlgebra
    RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom ≤ nilradical (S ⊗[R] S) ↔
      Function.Surjective
        (PrimeSpectrum.comap (Algebra.TensorProduct.lmul' R (S := S)).toRingHom) := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.ker_lmul_le_nilradical_iff_comap_surjective

/-- Every radicial ring homomorphism induces an injective map on prime spectra. -/
theorem Radicial.comap_injective {f : R →+* S} (hf : f.Radicial) :
    Function.Injective (PrimeSpectrum.comap f) := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsRadicial R S := hf
  exact Algebra.IsRadicial.comap_injective

/-- Every radicial ring homomorphism induces purely inseparable residue-field extensions. -/
theorem Radicial.isPurelyInseparable_residueFieldMap {f : R →+* S} (hf : f.Radicial)
    (q : Ideal S) [q.IsPrime] :
    (Ideal.ResidueField.map (q.comap f) q f rfl).IsPurelyInseparable := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsRadicial R S := hf
  exact Algebra.IsRadicial.isPurelyInseparable_residueFieldMap q

/-- A ring homomorphism `f : R →+* S` is radicial if and only if the kernel of the multiplication
map `S ⊗[R] S →+* S` is contained in `nilradical (S ⊗[R] S)`. -/
theorem radicial_iff_ker_lmul_le_nilradical (f : R →+* S) :
    f.Radicial ↔
      let _ := f.toAlgebra
      RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom ≤ nilradical (S ⊗[R] S) := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.isRadicial_iff_ker_lmul_le_nilradical

/-- A ring homomorphism `f : R →+* S` is radicial if and only if `PrimeSpectrum.comap (lmul' R)` is
surjective. -/
theorem radicial_iff_comap_lmul_surjective (f : R →+* S) :
    f.Radicial ↔
      let _ := f.toAlgebra
      Function.Surjective
        (PrimeSpectrum.comap (Algebra.TensorProduct.lmul' R (S := S)).toRingHom) := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.isRadicial_iff_comap_lmul_surjective

/-- A ring homomorphism `f : R →+* S` is radicial if and only if any two ring homomorphisms
`S →+* K` into a field `K` that agree after precomposition with `f` are equal. -/
theorem radicial_iff_forall_field (f : R →+* S) :
    f.Radicial ↔ ∀ (K : Type v) [Field K] (g₁ g₂ : S →+* K), g₁.comp f = g₂.comp f → g₁ = g₂ := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.isRadicial_iff_forall_field

/-- A ring homomorphism `f : R →+* S` is radicial if and only if `PrimeSpectrum.comap f` is
injective and every induced residue-field extension is purely inseparable. -/
theorem radicial_iff_comap_injective_and_isPurelyInseparable (f : R →+* S) :
    f.Radicial ↔
      Function.Injective (PrimeSpectrum.comap f) ∧
        ∀ (q : Ideal S) [q.IsPrime],
          (Ideal.ResidueField.map (q.comap f) q f rfl).IsPurelyInseparable := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.isRadicial_iff_comap_injective_and_isPurelyInseparable
end Characterization
/-- **Five-way characterization of radicial ring homomorphisms (`List.TFAE`)**. -/
theorem radicial_tfae {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    List.TFAE
      [f.Radicial,
       let _ := f.toAlgebra
       RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom ≤ nilradical (S ⊗[R] S),
       ∀ (K : Type u) [Field K] (g₁ g₂ : S →+* K), g₁.comp f = g₂.comp f → g₁ = g₂,
       let _ := f.toAlgebra
       ∀ (T : Type u) [CommRing T] [Algebra R T],
         Function.Injective (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))),
       Function.Injective (PrimeSpectrum.comap f) ∧
         ∀ (q : Ideal S) [q.IsPrime],
           (Ideal.ResidueField.map (q.comap f) q f rfl).IsPurelyInseparable] := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.isRadicial_tfae R S

/-- A ring homomorphism `f : R →+* S` is radicial if and only if `Spec(T ⊗[R] S) → Spec(T)` is
injective for every commutative `R`-algebra `T` in the same universe. -/
theorem radicial_iff_forall_comap_tensorProduct_injective
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    f.Radicial ↔
      let _ := f.toAlgebra
      ∀ (T : Type u) [CommRing T] [Algebra R T],
        Function.Injective (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.isRadicial_iff_forall_comap_tensorProduct_injective R S

/-- **Affine-scheme bridge**: a homomorphism `f : R →+* S` of commutative rings is radicial if and
only if the induced affine morphism `Spec(S) → Spec(R)` is scheme-theoretically universally
injective (`AlgebraicGeometry.UniversallyInjective`). -/
theorem radicial_iff_universallyInjective_specMap
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    f.Radicial ↔
      AlgebraicGeometry.UniversallyInjective
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)) := by
  rw [AlgebraicGeometry.UniversallyInjective.SpecMap_iff, radicial_iff_forall_field]
  rfl

end RingHom

/-- **Affine-scheme bridge (`Algebra` version)**: a commutative `R`-algebra `S` is radicial if and
only if `Spec(S) → Spec(R)` is scheme-theoretically universally injective. -/
theorem Algebra.isRadicial_iff_universallyInjective_specMap
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    Algebra.IsRadicial R S ↔
      AlgebraicGeometry.UniversallyInjective
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [← RingHom.radicial_algebraMap, RingHom.radicial_iff_universallyInjective_specMap]
section EpimorphismFrobeniusUnramified
namespace Algebra.IsRadicial

/-- Every commutative ring epimorphism (`Algebra.IsEpi R S`) is radicial. -/
instance (priority := 100) of_isEpi {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [hepi : Algebra.IsEpi R S] :
    Algebra.IsRadicial R S where
  isNilpotent_tmul_sub b := by
    rw [((Algebra.isEpi_iff_forall_one_tmul_eq R S).mp hepi b).symm, sub_self]
    exact IsNilpotent.zero

end Algebra.IsRadicial
/-- Every epimorphism `f : R →+* S` of commutative rings is radicial. -/
theorem RingHom.IsEpimorphism.radicial {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsEpimorphism) : f.Radicial := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsEpi R S := hf.toAlgebra
  exact Algebra.IsRadicial.of_isEpi

/-- If `p` is prime, `(p : S) = 0`, and every element of `S` has some `p ^ n`-th power in `f.range`,
then `f : R →+* S` is radicial. -/
theorem RingHom.Radicial.of_pow_prime_mem_range {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} {p : ℕ} (hp : p.Prime) (hpS : (p : S) = 0)
    (hpow : ∀ b : S, ∃ n : ℕ, b ^ p ^ n ∈ f.range) : f.Radicial := by
  let _ : Algebra R S := f.toAlgebra
  rw [RingHom.Radicial, Algebra.isRadicial_iff]
  intro b
  rcases subsingleton_or_nontrivial (S ⊗[R] S) with hsub | hnontriv
  · rw [Subsingleton.elim (b ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] b) 0]; exact IsNilpotent.zero
  · have hp_tens : (p : S ⊗[R] S) = 0 := by
      rw [← map_natCast (algebraMap S (S ⊗[R] S)), hpS, map_zero]
    have hdvd : ringChar (S ⊗[R] S) ∣ p := (CharP.cast_eq_zero_iff (S ⊗[R] S) _ p).mp hp_tens
    have hchar_eq : ringChar (S ⊗[R] S) = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (CharP.char_ne_one (S ⊗[R] S) _)
    have _ : CharP (S ⊗[R] S) p := ringChar.of_eq hchar_eq
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, r, hr⟩ := hpow b
    refine ⟨p ^ n, ?_⟩
    rw [sub_pow_char_pow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      ← hr]
    change (algebraMap R S r) ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] (algebraMap R S r) = 0
    rw [Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]

/-- The `p`-th power Frobenius endomorphism of a characteristic-`p` commutative ring is radicial. -/
theorem RingHom.Radicial.frobenius (R : Type u) [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] : (_root_.frobenius R p).Radicial :=
  of_pow_prime_mem_range hp.out (CharP.cast_eq_zero R p) fun b ↦ ⟨1, b, by rw [pow_one]; rfl⟩

/-- **Unramified rigidity (`Algebra` version)**: for an essentially finite-type `R`-algebra `S`,
`S` is an epimorphism over `R` if and only if `S` is radicial and formally unramified over `R`. -/
theorem Algebra.isEpi_iff_isRadicial_and_formallyUnramified {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] :
    Algebra.IsEpi R S ↔ Algebra.IsRadicial R S ∧ Algebra.FormallyUnramified R S := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hrad, hunr⟩ ↦ ?_⟩
  obtain ⟨e, he_idem, hker_eq⟩ :=
    TauCeti.Algebra.FormallyUnramified.exists_isIdempotentElem_ker_lmul_eq_span R S
  obtain ⟨n, hen⟩ : IsNilpotent e := by
    rw [← mem_nilradical]
    exact (Algebra.isRadicial_iff_ker_lmul_le_nilradical.mp hrad)
      (hker_eq ▸ Ideal.mem_span_singleton_self e)
  have he0 : e = 0 := by
    rcases n with _ | n
    · rw [pow_zero] at hen; simpa [hen] using (mul_one e).symm
    · rwa [he_idem.pow_succ_eq] at hen
  rw [he0, Ideal.span_singleton_zero] at hker_eq
  rw [Algebra.isEpi_iff_forall_one_tmul_eq]
  intro b
  have hmem : (1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S) ∈
      RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom := by simp
  rw [hker_eq, Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- **Unramified rigidity (`RingHom` version)** for essentially finite-type ring homomorphisms. -/
theorem RingHom.isEpimorphism_iff_radicial_and_formallyUnramified {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : f.EssFiniteType) :
    f.IsEpimorphism ↔ f.Radicial ∧ f.FormallyUnramified := by
  rw [f.isEpimorphism_def]
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.EssFiniteType R S := hf
  exact Algebra.isEpi_iff_isRadicial_and_formallyUnramified

/-- An étale `R`-algebra is radicial if and only if it is flat and an epimorphism. -/
theorem Algebra.Etale.isRadicial_iff_flat_and_isEpi {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    Algebra.IsRadicial R S ↔ Module.Flat R S ∧ Algebra.IsEpi R S :=
  ⟨fun hrad ↦ ⟨inferInstance,
    Algebra.isEpi_iff_isRadicial_and_formallyUnramified.mpr ⟨hrad, inferInstance⟩⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- An étale ring homomorphism `f : R →+* S` is radicial iff it is a flat epimorphism. -/
theorem RingHom.Etale.radicial_iff_flat_and_isEpimorphism {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : f.Etale) :
    f.Radicial ↔ f.Flat ∧ f.IsEpimorphism := by
  rw [f.isEpimorphism_def]
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.Etale R S := hf
  rw [← f.algebraMap_toAlgebra, RingHom.radicial_algebraMap, RingHom.flat_algebraMap_iff]
  exact Algebra.Etale.isRadicial_iff_flat_and_isEpi

/-- An étale ring homomorphism `f : R →+* S` is bijective iff it is radicial and faithfully flat. -/
theorem RingHom.Etale.bijective_iff_radicial_and_faithfullyFlat {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : f.Etale) :
    Function.Bijective f ↔ f.Radicial ∧ f.FaithfullyFlat :=
  ⟨fun hbij ↦ ⟨(RingHom.IsEpimorphism.of_bijective hbij).radicial,
    RingHom.FaithfullyFlat.of_bijective hbij⟩,
   fun ⟨hrad, hff⟩ ↦ hff.isEpimorphism_iff_bijective.mp
    (hf.radicial_iff_flat_and_isEpimorphism.mp hrad).2⟩

/-- An étale ring homomorphism is bijective iff it is radicial and surjective on prime spectra. -/
theorem RingHom.Etale.bijective_iff_radicial_and_comap_surjective {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : f.Etale) :
    Function.Bijective f ↔ f.Radicial ∧ Function.Surjective (PrimeSpectrum.comap f) := by
  rw [hf.bijective_iff_radicial_and_faithfullyFlat,
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  have hflat : f.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).1
  tauto
end EpimorphismFrobeniusUnramified
namespace Algebra.IsRadicial

/-- Every commutative ring is radicial over itself. -/
instance self (R : Type u) [CommRing R] : Algebra.IsRadicial R R :=
  have _ : Algebra.IsEpi R R := Algebra.isEpi_of_surjective_algebraMap R R Function.surjective_id
  inferInstance

/-- Surjective `R`-algebra structure maps are radicial. -/
theorem of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Surjective (algebraMap R S)) : Algebra.IsRadicial R S :=
  have _ : Algebra.IsEpi R S := Algebra.isEpi_of_surjective_algebraMap R S h
  inferInstance

/-- Bijective `R`-algebra structure maps are radicial. -/
theorem of_bijective {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Bijective (algebraMap R S)) : Algebra.IsRadicial R S := of_surjective h.2

/-- Transitivity of `Algebra.IsRadicial` along scalar towers across arbitrary universes. -/
theorem trans (R : Type u) (S : Type v) (T : Type w) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsRadicial R S] [Algebra.IsRadicial S T] : Algebra.IsRadicial R T := by
  rw [Algebra.isRadicial_iff_forall_field]
  intro K _ g₁ g₂ hg
  have hS : g₁.comp (algebraMap S T) = g₂.comp (algebraMap S T) := by
    refine ext_of_isReduced (R := R) (S := S) ?_
    ext r; simpa [IsScalarTower.algebraMap_apply R S T] using congr($hg r)
  exact ext_of_isReduced (R := S) (S := T) hS

/-- Right-cancellation along scalar towers: if `T` is radicial over `R`, then `T` is radicial over
`S`. -/
theorem of_restrictScalars (R : Type u) (S : Type v) (T : Type w)
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsRadicial R T] : Algebra.IsRadicial S T := by
  rw [Algebra.isRadicial_iff_forall_field]
  intro K _ g₁ g₂ hg
  refine ext_of_isReduced (R := R) (S := T) ?_
  ext r; simpa [IsScalarTower.algebraMap_apply R S T] using congr($hg (algebraMap R S r))

/-- Arbitrary cobase change preserves `Algebra.IsRadicial` across universes. -/
instance baseChange {R : Type u} (R' : Type w) {S : Type v}
    [CommRing R] [CommRing R'] [CommRing S] [Algebra R R'] [Algebra R S]
    [Algebra.IsRadicial R S] : Algebra.IsRadicial R' (R' ⊗[R] S) := by
  rw [Algebra.isRadicial_iff_forall_field]
  intro K _ g₁ g₂ hg
  have hR : (g₁.comp Algebra.TensorProduct.includeRight.toRingHom).comp (algebraMap R S) =
      (g₂.comp Algebra.TensorProduct.includeRight.toRingHom).comp (algebraMap R S) := by
    ext r
    simpa [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
      using congr($hg (algebraMap R R' r))
  have hS : g₁.comp Algebra.TensorProduct.includeRight.toRingHom =
      g₂.comp Algebra.TensorProduct.includeRight.toRingHom :=
    ext_of_isReduced (R := R) (S := S) hR
  exact RingHom.ext fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul r' s =>
      have hrs : r' ⊗ₜ[R] s =
          algebraMap R' (R' ⊗[R] S) r' * Algebra.TensorProduct.includeRight s := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      have hr' : g₁ (algebraMap R' (R' ⊗[R] S) r') = g₂ (algebraMap R' (R' ⊗[R] S) r') :=
        congr($hg r')
      have hs' : g₁ (Algebra.TensorProduct.includeRight s) =
          g₂ (Algebra.TensorProduct.includeRight s) := congr($hS s)
      rw [hrs, map_mul, map_mul, hr', hs']
    | add x y hx hy => rw [map_add, map_add, hx, hy]
end Algebra.IsRadicial
namespace RingHom

/-- For any nontrivial reduced commutative ring `R`, `algebraMap R (R × R)` is not radicial. -/
theorem not_radicial_algebraMap_prod (R : Type u) [CommRing R] [IsReduced R] [Nontrivial R] :
    ¬ (algebraMap R (R × R)).Radicial := by
  intro hrad
  have hfg : (RingHom.fst R R).comp (algebraMap R (R × R)) =
      (RingHom.snd R R).comp (algebraMap R (R × R)) := by ext; rfl
  exact one_ne_zero (congr($(hrad.ext_of_isReduced hfg) ((1 : R), (0 : R))))
namespace Radicial
section Functoriality

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

variable (R) in
/-- The identity homomorphism of any commutative ring is radicial. -/
theorem id : (RingHom.id R).Radicial := Algebra.IsRadicial.self R

/-- Every surjective ring homomorphism is radicial. -/
theorem of_surjective {f : R →+* S} (hf : Function.Surjective f) : f.Radicial := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.IsRadicial.of_surjective hf

/-- Every bijective ring homomorphism is radicial. -/
theorem of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.Radicial := of_surjective hf.2

/-- Composition of radicial ring homomorphisms across arbitrary universes. -/
theorem comp {f : R →+* S} {g : S →+* T} (hf : f.Radicial) (hg : g.Radicial) :
    (g.comp f).Radicial := by
  algebraize [f, g, g.comp f]; exact Algebra.IsRadicial.trans R S T

/-- Right-cancellation: if `g.comp f` is radicial, then `g` is radicial across universes. -/
theorem of_comp {f : R →+* S} {g : S →+* T} (h : (g.comp f).Radicial) : g.Radicial := by
  algebraize [f, g, g.comp f]; exact Algebra.IsRadicial.of_restrictScalars R S T
end Functoriality
section MetaPropertiesAndDescent

/-- `RingHom.Radicial` contains all identity ring homomorphisms. -/
theorem containsIdentities : ContainsIdentities.{u} Radicial := fun R _ ↦ id R

/-- `RingHom.Radicial` is stable under composition. -/
theorem stableUnderComposition : StableUnderComposition.{u} Radicial :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hf.comp hg

/-- `RingHom.Radicial` respects ring isomorphisms. -/
theorem respectsIso : RespectsIso.{u} Radicial :=
  stableUnderComposition.respectsIso fun e ↦ of_bijective e.bijective

/-- `RingHom.Radicial` is stable under arbitrary cobase change. -/
theorem isStableUnderBaseChange : IsStableUnderBaseChange.{u} Radicial := by
  refine IsStableUnderBaseChange.mk respectsIso fun R S T _ _ _ _ _ h ↦ ?_
  rw [radicial_algebraMap] at h ⊢; infer_instance

/-- Every localization map `R →+* M⁻¹R` is radicial. -/
theorem holdsForLocalization : HoldsForLocalization.{u} Radicial := by
  intro R S _ _ _ M _
  rw [radicial_algebraMap, Algebra.isRadicial_iff_forall_field]
  exact fun _ _ _ _ hg ↦ IsLocalization.ringHom_ext M hg

/-- Every principal localization map `R →+* R[1/r]` is radicial. -/
theorem holdsForLocalizationAway : HoldsForLocalizationAway.{u} Radicial :=
  holdsForLocalization.holdsForLocalizationAway

/-- `RingHom.Radicial` is preserved by localization at any multiplicative submonoid. -/
theorem localizationPreserves : LocalizationPreserves.{u} Radicial :=
  isStableUnderBaseChange.localizationPreserves

/-- **Zariski source locality** for `RingHom.Radicial`. -/
theorem ofLocalizationSpan : OfLocalizationSpan.{u} Radicial := by
  intro R S _ _ f s hs H
  rw [radicial_iff_forall_field]
  intro K _ g₁ g₂ hg
  have hex : ∃ r : s, g₁ (f r.1) ≠ 0 := by
    by_contra! h0
    have hle : Ideal.span s ≤ RingHom.ker (g₁.comp f) :=
      Ideal.span_le.mpr fun r hr ↦ h0 ⟨r, hr⟩
    have h1 : (1 : R) ∈ RingHom.ker (g₁.comp f) := hle (hs ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨r, hr⟩ := hex
  have hu₁ : IsUnit (g₁ (f r.1)) := hr.isUnit
  have hu₂ : IsUnit (g₂ (f r.1)) := (congr($hg r.1) ▸ hr).isUnit
  let G₁ : Localization.Away (f r.1) →+* K := IsLocalization.Away.lift (f r.1) hu₁
  let G₂ : Localization.Away (f r.1) →+* K := IsLocalization.Away.lift (f r.1) hu₂
  have hG_comp : G₁.comp (Localization.awayMap f r.1) = G₂.comp (Localization.awayMap f r.1) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r.1)
    ext x; simpa [G₁, G₂, Localization.awayMap, IsLocalization.Away.map] using congr($hg x)
  have hG : G₁ = G₂ := (H r).ext_of_isReduced hG_comp
  ext y; simpa [G₁, G₂] using congr($hG (algebraMap S (Localization.Away (f r.1)) y))

/-- **Faithfully flat descent** (`CodescendsAlong`) for `RingHom.Radicial`. -/
theorem codescendsAlong_faithfullyFlat : CodescendsAlong.{u} Radicial FaithfullyFlat := by
  refine CodescendsAlong.mk _ respectsIso fun R R' S _ _ _ _ _ hff hrad ↦ ?_
  rw [faithfullyFlat_algebraMap_iff] at hff
  rw [radicial_algebraMap] at hrad
  rw [radicial_iff_forall_field]
  intro K _ h₁ h₂ hh
  let φ : R →+* K := h₁.comp (algebraMap R S)
  let p : Ideal R := RingHom.ker φ
  have hp : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨P, hP⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := R') ⟨p, hp⟩
  let k := p.ResidueField
  let α : k →+* P.asIdeal.ResidueField :=
    Ideal.ResidueField.map p P.asIdeal (algebraMap R R') (congrArg PrimeSpectrum.asIdeal hP).symm
  have hunit : p.primeCompl ≤ (IsUnit.submonoid K).comap φ :=
    fun r hr ↦ (show φ r ≠ 0 from hr).isUnit
  let β : k →+* K := Ideal.ResidueField.lift p φ le_rfl hunit
  let _ : Algebra k P.asIdeal.ResidueField := α.toAlgebra
  let _ : Algebra k K := β.toAlgebra
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (P.asIdeal.ResidueField ⊗[k] K)
  let L : Type u := (P.asIdeal.ResidueField ⊗[k] K) ⧸ M
  let _ : Field L := Ideal.Quotient.field M
  let ιP : P.asIdeal.ResidueField →+* L :=
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom
  let ιK : K →+* L := (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom
  let ρ : R' →+* L := ιP.comp (algebraMap R' P.asIdeal.ResidueField)
  have hρR (r : R) : ρ (algebraMap R R' r) = ιK (φ r) := by
    have hmap := Ideal.ResidueField.map_algebraMap p P.asIdeal
      (algebraMap R R') (congrArg PrimeSpectrum.asIdeal hP).symm r
    have hlift := Ideal.ResidueField.lift_algebraMap p φ le_rfl hunit r
    change ιP (algebraMap R' P.asIdeal.ResidueField (algebraMap R R' r)) = ιK (φ r)
    rw [← hmap, ← hlift]
    let x : k := algebraMap R k r
    have htmul : α x ⊗ₜ[k] (1 : K) = (1 : P.asIdeal.ResidueField) ⊗ₜ[k] β x :=
      calc α x ⊗ₜ[k] (1 : K) = (x • (1 : P.asIdeal.ResidueField)) ⊗ₜ[k] (1 : K) := by
            rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
        _ = (1 : P.asIdeal.ResidueField) ⊗ₜ[k] (x • (1 : K)) := TensorProduct.smul_tmul x 1 1
        _ = (1 : P.asIdeal.ResidueField) ⊗ₜ[k] β x := by
            rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
    exact congrArg (Ideal.Quotient.mk M) htmul
  let _ : Algebra R L := (ιK.comp φ).toAlgebra
  let ρₐ : R' →ₐ[R] L := { ρ with commutes' := hρR }
  let H₁ : S →ₐ[R] L := { ιK.comp h₁ with commutes' := fun _ ↦ rfl }
  let H₂ : S →ₐ[R] L :=
    { ιK.comp h₂ with commutes' := fun r ↦ congrArg ιK (congr($hh.symm r)) }
  let Φ₁ : R' ⊗[R] S →ₐ[R] L := Algebra.TensorProduct.productMap ρₐ H₁
  let Φ₂ : R' ⊗[R] S →ₐ[R] L := Algebra.TensorProduct.productMap ρₐ H₂
  have hΦ_comp : Φ₁.toRingHom.comp (algebraMap R' (R' ⊗[R] S)) =
      Φ₂.toRingHom.comp (algebraMap R' (R' ⊗[R] S)) := by
    ext r'; simp [Φ₁, Φ₂, Algebra.TensorProduct.algebraMap_apply]
  have hΦ : Φ₁.toRingHom = Φ₂.toRingHom := hrad.ext_of_isReduced hΦ_comp
  ext s
  exact ιK.injective (by simpa [Φ₁, Φ₂, H₁, H₂] using congr($hΦ (1 ⊗ₜ[R] s)))

/-- The diagonal map `algebraMap ℚ (ℚ × ℚ)` is not radicial. -/
theorem not_radicial_algebraMap_rat_prod : ¬ (algebraMap ℚ (ℚ × ℚ)).Radicial :=
  not_radicial_algebraMap_prod ℚ

private theorem surjective_comp_away_idempotent {e : ℚ × ℚ} (he : e * e = e)
    (heq : ∀ p : ℚ × ℚ, ∃ q : ℚ, e * p = e * (q, q)) :
    Function.Surjective
      ((algebraMap (ℚ × ℚ) (Localization.Away e)).comp (algebraMap ℚ (ℚ × ℚ))) := by
  intro z
  obtain ⟨n, p, hz⟩ := IsLocalization.Away.surj e z
  obtain ⟨q, hq⟩ := heq p
  have he1 : algebraMap (ℚ × ℚ) (Localization.Away e) e = 1 := by
    rw [← map_one (algebraMap (ℚ × ℚ) (Localization.Away e)),
      IsLocalization.eq_iff_exists (.powers e)]
    exact ⟨⟨e, 1, pow_one e⟩, by simp [he]⟩
  have hpq : algebraMap (ℚ × ℚ) (Localization.Away e) p =
      algebraMap (ℚ × ℚ) (Localization.Away e) (q, q) := by
    rw [IsLocalization.eq_iff_exists (.powers e)]
    exact ⟨⟨e, 1, pow_one e⟩, hq⟩
  refine ⟨q, ?_⟩
  change algebraMap (ℚ × ℚ) (Localization.Away e) (q, q) = z
  rw [← hpq, ← hz, he1, one_pow, mul_one]

/-- **Failure of Zariski locality on the algebraic target**, witnessed by `ℚ →+* ℚ × ℚ`. -/
theorem not_ofLocalizationSpanTarget : ¬ OfLocalizationSpanTarget.{0} RingHom.Radicial := by
  intro hloc
  let f : ℚ →+* ℚ × ℚ := algebraMap ℚ (ℚ × ℚ)
  let s : Set (ℚ × ℚ) := {((1 : ℚ), 0), (0, (1 : ℚ))}
  have hspan : Ideal.span s = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : ℚ × ℚ) = ((1 : ℚ), 0) + (0, (1 : ℚ)) := by ext <;> simp
    rw [h1]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  refine not_radicial_algebraMap_rat_prod (hloc f s hspan fun r ↦ ?_)
  rcases r.2 with hr | hr
  · rw [hr]
    exact of_surjective (surjective_comp_away_idempotent (by ext <;> simp)
      fun p ↦ ⟨p.1, by ext <;> simp⟩)
  · rw [Set.mem_singleton_iff.mp hr]
    exact of_surjective (surjective_comp_away_idempotent (by ext <;> simp)
      fun p ↦ ⟨p.2, by ext <;> simp⟩)
end MetaPropertiesAndDescent
section SpectralHomeomorphism

/-- Any integral radicial ring homomorphism with surjective spectral map induces a Zariski
homeomorphism `Spec(S) → Spec(R)`. -/
theorem isHomeomorph_comap {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf_int : f.IsIntegral) (hf_rad : f.Radicial)
    (hf_surj : Function.Surjective (PrimeSpectrum.comap f)) :
    IsHomeomorph (PrimeSpectrum.comap f) := by
  have hbij : Function.Bijective (PrimeSpectrum.comap f) := ⟨hf_rad.comap_injective, hf_surj⟩
  refine ⟨PrimeSpectrum.continuous_comap f, fun U hU ↦ ?_, hbij.1, hbij.2⟩
  rw [← isClosed_compl_iff, ← Set.image_compl_eq hbij]
  exact PrimeSpectrum.isClosedMap_comap_of_isIntegral f hf_int Uᶜ hU.isClosed_compl
end SpectralHomeomorphism
end Radicial
end RingHom

/-- **Universal spectral homeomorphism (`Algebra` version)**: if `S` is integral and radicial over
`R` and `Spec(S) → Spec(R)` is surjective, then `Spec(T ⊗[R] S) → Spec(T)` is a Zariski
homeomorphism for every commutative `R`-algebra `T` in any universe `w`. -/
theorem Algebra.IsRadicial.isHomeomorph_comap_tensorProduct {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [Algebra.IsRadicial R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)))
    (T : Type w) [CommRing T] [Algebra R T] :
    IsHomeomorph (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) := by
  have hint : (algebraMap T (T ⊗[R] S)).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have hrad : (algebraMap T (T ⊗[R] S)).Radicial := RingHom.radicial_algebraMap.mpr inferInstance
  have hsurjT : Function.Surjective (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) := by
    rw [← Set.range_eq_univ, PrimeSpectrum.range_comap_algebraMap_tensorProduct,
      Set.range_eq_univ.mpr hsurj, Set.preimage_univ]
  exact RingHom.Radicial.isHomeomorph_comap hint hrad hsurjT

/-- **Universal spectral homeomorphism (`RingHom` version)** for `f : R →+* S`. -/
theorem RingHom.Radicial.isHomeomorph_comap_tensorProduct {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} (hf_int : f.IsIntegral) (hf_rad : f.Radicial)
    (hf_surj : Function.Surjective (PrimeSpectrum.comap f)) :
    let _ := f.toAlgebra
    ∀ (T : Type w) [CommRing T] [Algebra R T],
      IsHomeomorph (PrimeSpectrum.comap (algebraMap T (T ⊗[R] S))) := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := algebraMap_isIntegral_iff.mp hf_int
  have _ : Algebra.IsRadicial R S := hf_rad
  exact Algebra.IsRadicial.isHomeomorph_comap_tensorProduct hf_surj
namespace RingHom.Radicial
section Witnesses

/-- The Frobenius endomorphism `frobenius (Polynomial (ZMod 2)) 2` is radicial. -/
theorem radicial_frobenius_polynomial_zmodTwo :
    (_root_.frobenius (Polynomial (ZMod 2)) 2).Radicial :=
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  frobenius (Polynomial (ZMod 2)) 2

/-- The Frobenius endomorphism `frobenius (Polynomial (ZMod 2)) 2` is integral. -/
theorem isIntegral_frobenius_polynomial_zmodTwo :
    (_root_.frobenius (Polynomial (ZMod 2)) 2).IsIntegral := fun P ↦
  ⟨Polynomial.X ^ 2 - Polynomial.C P, Polynomial.monic_X_pow_sub_C P two_ne_zero, by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self (P ^ 2)⟩

/-- `frobenius (Polynomial (ZMod 2)) 2` induces a Zariski homeomorphism on `PrimeSpectrum`. -/
theorem isHomeomorph_comap_frobenius_polynomial_zmodTwo :
    IsHomeomorph (PrimeSpectrum.comap (_root_.frobenius (Polynomial (ZMod 2)) 2)) :=
  isHomeomorph_comap isIntegral_frobenius_polynomial_zmodTwo
    radicial_frobenius_polynomial_zmodTwo fun q ↦
      ⟨q, PrimeSpectrum.ext (Ideal.ext fun _ ↦ q.isPrime.pow_mem_iff_mem 2 two_pos)⟩

/-- `frobenius (Polynomial (ZMod 2)) 2` is not formally unramified, witnessed by two lifts into
`TrivSqZeroExt (ZMod 2) (ZMod 2)` sending `X` to `0` and `inr 1`. -/
theorem not_formallyUnramified_frobenius_polynomial_zmodTwo :
    ¬ (_root_.frobenius (Polynomial (ZMod 2)) 2).FormallyUnramified := by
  intro hunr
  let A := Polynomial (ZMod 2)
  let Φ : A →+* A := _root_.frobenius A 2
  let D := TrivSqZeroExt (ZMod 2) (ZMod 2)
  let ε : D := TrivSqZeroExt.inr 1
  let ψ₁ : A →+* D := (Polynomial.aeval (R := ZMod 2) (0 : D)).toRingHom
  let ψ₂ : A →+* D := (Polynomial.aeval (R := ZMod 2) ε).toRingHom
  have h1C (c : ZMod 2) : ψ₁ (Polynomial.C c) = algebraMap (ZMod 2) D c := Polynomial.aeval_C 0 c
  have h2C (c : ZMod 2) : ψ₂ (Polynomial.C c) = algebraMap (ZMod 2) D c := Polynomial.aeval_C ε c
  have h1X : ψ₁ Polynomial.X = 0 := Polynomial.aeval_X 0
  have h2X : ψ₂ Polynomial.X = ε := Polynomial.aeval_X ε
  have hΦ_apply (x : A) : Φ x = x ^ 2 := rfl
  have hψΦ : ψ₁.comp Φ = ψ₂.comp Φ := by
    apply Polynomial.ringHom_ext'
    · ext1 c; change ψ₁ (Φ (Polynomial.C c)) = ψ₂ (Φ (Polynomial.C c))
      rw [hΦ_apply, map_pow, map_pow, h1C, h2C]
    · have hε2 : ε ^ 2 = 0 := by rw [sq]; exact TrivSqZeroExt.inr_mul_inr (ZMod 2) 1 1
      rw [RingHom.comp_apply, RingHom.comp_apply, hΦ_apply, map_pow, map_pow, h1X, h2X,
        zero_pow two_ne_zero, hε2]
  let _ : Algebra A A := Φ.toAlgebra
  have _ : Algebra.FormallyUnramified A A := hunr
  let _ : Algebra A D := (ψ₁.comp Φ).toAlgebra
  let f₁ : A →ₐ[A] D := { ψ₁ with commutes' := fun _ ↦ rfl }
  let f₂ : A →ₐ[A] D := { ψ₂ with commutes' := fun P ↦ congr($hψΦ.symm P) }
  let I : Ideal D := RingHom.ker (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom
  have hI_sq : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]; intro x hx y hy; rw [Ideal.mem_bot]
    have hx0 : x.fst = 0 := hx; have hy0 : y.fst = 0 := hy
    ext
    · change x.fst * y.fst = 0; rw [hx0, zero_mul]
    · change x.fst • y.snd + MulOpposite.op y.fst • x.snd = 0; simp [hx0, hy0]
  have hmod : (Ideal.Quotient.mkₐ A I).comp f₁ = (Ideal.Quotient.mkₐ A I).comp f₂ := by
    apply AlgHom.toRingHom_injective; apply Polynomial.ringHom_ext'
    · ext1 c; change Ideal.Quotient.mk I (ψ₁ (Polynomial.C c)) =
        Ideal.Quotient.mk I (ψ₂ (Polynomial.C c)); rw [h1C, h2C]
    · change Ideal.Quotient.mk I (ψ₁ Polynomial.X) = Ideal.Quotient.mk I (ψ₂ Polynomial.X)
      rw [h1X, h2X, map_zero]; exact (Ideal.Quotient.eq_zero_iff_mem.mpr rfl).symm
  have hf12 : f₁ = f₂ := Algebra.FormallyUnramified.comp_injective I hI_sq hmod
  have hX : ψ₁ Polynomial.X = ψ₂ Polynomial.X := congr($hf12 Polynomial.X)
  rw [h1X, h2X] at hX
  exact zero_ne_one (congrArg TrivSqZeroExt.snd hX)

/-- `frobenius (Polynomial (ZMod 2)) 2` is not a commutative ring epimorphism. -/
theorem not_isEpimorphism_frobenius_polynomial_zmodTwo :
    ¬ (_root_.frobenius (Polynomial (ZMod 2)) 2).IsEpimorphism :=
  fun hepi ↦ not_formallyUnramified_frobenius_polynomial_zmodTwo hepi.formallyUnramified

/-- The polynomial inclusion `algebraMap ℚ (Polynomial ℚ)` is not radicial. -/
theorem not_radicial_algebraMap_rat_polynomial : ¬ (algebraMap ℚ (Polynomial ℚ)).Radicial := by
  intro hrad
  let g₀ : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
  let g₁ : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 1
  have hg : g₀.comp (algebraMap ℚ (Polynomial ℚ)) = g₁.comp (algebraMap ℚ (Polynomial ℚ)) := by
    ext r; simp [g₀, g₁]
  have heq : g₀ Polynomial.X = g₁ Polynomial.X := congr($(hrad.ext_of_isReduced hg) Polynomial.X)
  simp only [g₀, g₁, Polynomial.coe_evalRingHom, Polynomial.eval_X] at heq
  exact zero_ne_one' ℚ heq

/-- The diagonal inclusion `algebraMap ℤ (ℤ × ℤ)` is not radicial. -/
theorem not_radicial_algebraMap_int_prod : ¬ (algebraMap ℤ (ℤ × ℤ)).Radicial :=
  not_radicial_algebraMap_prod ℤ
end Witnesses
end RingHom.Radicial
