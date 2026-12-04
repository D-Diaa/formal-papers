module

public import PaperLib.RingTheory.AdjoinRoot.Localization
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

import PaperLib.RingTheory.Trace.Quotient
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Flat.Monogenic

/-!
# Bézout Idempotents and Monic Idempotent Classification for `AdjoinRoot`

Building on the Chinese Remainder splittings in `PaperLib.RingTheory.AdjoinRoot.Localization`,
this module constructs the canonical binary Bézout idempotent and factor-quotient equivalences of
`AdjoinRoot (f * g)` over arbitrary commutative rings, and classifies idempotents of `AdjoinRoot p`
for monic polynomials `p : R[X]` via module freeness, constant stalk rank, and connected-base
bijections:

1. **Bézout idempotents & factor-quotient equivalences**: `coprimeIdempotent` via
   `mulCoprimeAlgEquiv`, Bézout representative formulas, ideal preimages, and canonical factor
   quotient equivalences `quotientSpanOneSubCoprimeIdempotentAlgEquiv` and
   `quotientSpanCoprimeIdempotentAlgEquiv`.
2. **Idempotents of monic quotients**: `idempotentOfMonicFactorization`, uniqueness of monic
   coprime factorizations, and the 3-way equivalence `tfae_exists_monic_coprime_factorization`
   between monic coprime factorizations, free factor quotients, and constant stalk rank.
3. **Connected-base bijection & separation witnesses**: global stalk-rank constancy over connected
   `PrimeSpectrum R` (`Module.exists_rankAtStalk_eq_of_connectedSpace`),
   `monicCoprimeFactorizationEquivIdempotent`, and witnesses over `ℚ × ℚ`,
   `Localization.Away (2 : ℤ)`, and `ℤ`.

## Main declarations

- `AdjoinRoot.coprimeIdempotent`, `AdjoinRoot.quotientSpanOneSubCoprimeIdempotentAlgEquiv`,
  `AdjoinRoot.quotientSpanCoprimeIdempotentAlgEquiv`: binary Bézout idempotent and factor quotient
  equivalences built on `AdjoinRoot.mulCoprimeAlgEquiv`.
- `AdjoinRoot.idempotentOfMonicFactorization`, `AdjoinRoot.idempotentOfMonicFactorization_eq_iff`,
  `AdjoinRoot.adjoin_quotient_root_eq_top`, `AdjoinRoot.tfae_exists_monic_coprime_factorization`,
  `AdjoinRoot.exists_monic_coprime_factorization_iff_free`,
  `AdjoinRoot.free_quotient_iff_rankAtStalk_const`,
  `AdjoinRoot.exists_monic_coprime_factorization_iff_rankAtStalk_const`: uniqueness and 3-way
  classification of idempotents of monic quotients.
- `Module.exists_rankAtStalk_eq_of_connectedSpace`,
  `AdjoinRoot.monicCoprimeFactorizationEquivIdempotent`,
  `AdjoinRoot.val_monicCoprimeFactorizationEquivIdempotent_swap`: connected-spectrum stalk-rank
  constancy and canonical bijection between ordered monic coprime factorizations and idempotents.
- `AdjoinRoot.rankAtStalk_quotient_ratProd_X_sq_fst`,
  `AdjoinRoot.rankAtStalk_quotient_ratProd_X_sq_snd`,
  `AdjoinRoot.not_free_quotient_ratProd_X_sq`,
  `AdjoinRoot.not_exists_monic_coprime_factorization_ratProd_X_sq`,
  `AdjoinRoot.exists_nontrivial_idempotent_away_two_X_sq_sub_one`,
  `AdjoinRoot.eq_zero_or_eq_one_of_isIdempotentElem_int_X_sq_sub_one`: disconnected-base and
  arithmetic separation witnesses.
-/

public section

open Polynomial

/-! ### 1. Binary Bézout idempotents and factor-quotient equivalences -/

namespace AdjoinRoot

section CoprimeSplitting

variable {R : Type*} [CommRing R]

/-- The canonical Bézout idempotent `(mulCoprimeAlgEquiv h).symm (1, 0)` in `AdjoinRoot (f * g)`
attached to coprime polynomials `f, g : R[X]`. -/
noncomputable def coprimeIdempotent {f g : R[X]} (h : IsCoprime f g) : AdjoinRoot (f * g) :=
  (mulCoprimeAlgEquiv h).symm (1, 0)

/-- Unfolding lemma for `AdjoinRoot.coprimeIdempotent`. -/
theorem coprimeIdempotent_def {f g : R[X]} (h : IsCoprime f g) :
    coprimeIdempotent h = (mulCoprimeAlgEquiv h).symm (1, 0) := (rfl)

/-- Under `mulCoprimeAlgEquiv h`, the Bézout idempotent `coprimeIdempotent h` maps to `(1, 0)`. -/
@[simp, grind =]
theorem mulCoprimeAlgEquiv_coprimeIdempotent {f g : R[X]} (h : IsCoprime f g) :
    mulCoprimeAlgEquiv h (coprimeIdempotent h) = (1, 0) :=
  (mulCoprimeAlgEquiv h).apply_symm_apply (1, 0)

/-- `AdjoinRoot.coprimeIdempotent h` is an idempotent element of `AdjoinRoot (f * g)`. -/
theorem isIdempotentElem_coprimeIdempotent {f g : R[X]} (h : IsCoprime f g) :
    IsIdempotentElem (coprimeIdempotent h) :=
  (mulCoprimeAlgEquiv h).injective <| by
    rw [map_mul, mulCoprimeAlgEquiv_coprimeIdempotent]; ext <;> simp

/-- `AdjoinRoot.coprimeIdempotent h` equals `mk (f * g) (v * g)` for every Bézout relation
`u * f + v * g = 1`, independently of the choice of `(u, v)`. -/
theorem coprimeIdempotent_eq_mk_mul {f g u v : R[X]} (h : IsCoprime f g)
    (huv : u * f + v * g = 1) : coprimeIdempotent h = mk (f * g) (v * g) := by
  rw [coprimeIdempotent_def]
  simpa using mulCoprimeAlgEquiv_symm_mk_of_bezout h huv 1 0

/-- The complementary Bézout idempotent `1 - coprimeIdempotent h` equals `mk (f * g) (u * f)` for
every Bézout relation `u * f + v * g = 1`. -/
theorem one_sub_coprimeIdempotent_eq_mk_mul {f g u v : R[X]} (h : IsCoprime f g)
    (huv : u * f + v * g = 1) : 1 - coprimeIdempotent h = mk (f * g) (u * f) := by
  rw [coprimeIdempotent_eq_mk_mul h huv, ← map_one (mk (f * g)), ← map_sub]
  exact congrArg _ (by linear_combination -huv)

/-- Swapping `(f, g) ↔ (g, f)` along `algEquivOfEq R (f * g) (g * f) (mul_comm f g)` sends
`coprimeIdempotent h` to the complementary idempotent `1 - coprimeIdempotent h.symm`. -/
theorem algEquivOfEq_coprimeIdempotent {f g : R[X]} (h : IsCoprime f g) :
    algEquivOfEq R (f * g) (g * f) (mul_comm f g) (coprimeIdempotent h) =
      1 - coprimeIdempotent h.symm := by
  rcases h with ⟨u, v, huv⟩
  have hvuf : v * g + u * f = 1 := by linear_combination huv
  rw [coprimeIdempotent_eq_mk_mul ⟨u, v, huv⟩ huv, algEquivOfEq_mk,
    one_sub_coprimeIdempotent_eq_mk_mul _ hvuf]

/-- Preimage of `Ideal.span {1 - coprimeIdempotent h}` under `mk (f * g)` is `Ideal.span {f}`. -/
theorem comap_mk_span_one_sub_coprimeIdempotent {f g : R[X]} (h : IsCoprime f g) :
    (Ideal.span {1 - coprimeIdempotent h}).comap (mk (f * g)) = Ideal.span {f} := by
  ext q
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hfst := congrArg Prod.fst (congrArg (mulCoprimeAlgEquiv h) hc)
    rw [mulCoprimeAlgEquiv_mk, map_mul, map_sub, map_one,
      mulCoprimeAlgEquiv_coprimeIdempotent] at hfst
    simp only [Prod.fst_mul, Prod.fst_sub, Prod.fst_one, sub_self, zero_mul] at hfst
    exact mk_eq_zero.mp hfst
  · rintro ⟨r, rfl⟩
    have h1 : mk (f * g) f = (1 - coprimeIdempotent h) * mk (f * g) f := by
      apply (mulCoprimeAlgEquiv h).injective
      rw [map_mul, map_sub, map_one, mulCoprimeAlgEquiv_coprimeIdempotent, mulCoprimeAlgEquiv_mk]
      ext <;> simp
    rw [map_mul, h1, mul_assoc]
    exact dvd_mul_right _ _

/-- Preimage of `Ideal.span {coprimeIdempotent h}` under `mk (f * g)` is `Ideal.span {g}`. -/
theorem comap_mk_span_coprimeIdempotent {f g : R[X]} (h : IsCoprime f g) :
    (Ideal.span {coprimeIdempotent h}).comap (mk (f * g)) = Ideal.span {g} := by
  ext q
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hsnd := congrArg Prod.snd (congrArg (mulCoprimeAlgEquiv h) hc)
    rw [mulCoprimeAlgEquiv_mk, map_mul, mulCoprimeAlgEquiv_coprimeIdempotent] at hsnd
    simp only [Prod.snd_mul, zero_mul] at hsnd
    exact mk_eq_zero.mp hsnd
  · rintro ⟨r, rfl⟩
    have h1 : mk (f * g) g = coprimeIdempotent h * mk (f * g) g := by
      apply (mulCoprimeAlgEquiv h).injective
      rw [map_mul, mulCoprimeAlgEquiv_coprimeIdempotent, mulCoprimeAlgEquiv_mk]
      ext <;> simp
    rw [map_mul, h1, mul_assoc]
    exact dvd_mul_right _ _

private lemma algHomOfDvd_surjective {f g : R[X]} (hgf : g ∣ f) :
    Function.Surjective (algHomOfDvd R f g hgf) := fun y ↦ by
  obtain ⟨q, rfl⟩ := mk_surjective y
  exact ⟨mk f q, algHomOfDvd_mk hgf q⟩

private lemma ker_algHomOfDvd_mul_right {f g : R[X]} (h : IsCoprime f g) :
    RingHom.ker (algHomOfDvd R (f * g) f (dvd_mul_right f g)) =
      Ideal.span {1 - coprimeIdempotent h} := by
  ext x
  obtain ⟨q, rfl⟩ := mk_surjective x
  rw [RingHom.mem_ker, algHomOfDvd_mk, mk_eq_zero,
    ← Ideal.mem_span_singleton, ← comap_mk_span_one_sub_coprimeIdempotent h, Ideal.mem_comap]

private lemma ker_algHomOfDvd_mul_left {f g : R[X]} (h : IsCoprime f g) :
    RingHom.ker (algHomOfDvd R (f * g) g (dvd_mul_left g f)) =
      Ideal.span {coprimeIdempotent h} := by
  ext x
  obtain ⟨q, rfl⟩ := mk_surjective x
  rw [RingHom.mem_ker, algHomOfDvd_mk, mk_eq_zero,
    ← Ideal.mem_span_singleton, ← comap_mk_span_coprimeIdempotent h, Ideal.mem_comap]

/-- Canonical `R`-algebra isomorphism
`(AdjoinRoot (f * g) ⧸ Ideal.span {1 - coprimeIdempotent h}) ≃ₐ[R] AdjoinRoot f`. -/
noncomputable def quotientSpanOneSubCoprimeIdempotentAlgEquiv {f g : R[X]} (h : IsCoprime f g) :
    (AdjoinRoot (f * g) ⧸ Ideal.span {1 - coprimeIdempotent h}) ≃ₐ[R] AdjoinRoot f :=
  (Ideal.quotientEquivAlgOfEq R (ker_algHomOfDvd_mul_right h).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (algHomOfDvd_surjective (dvd_mul_right f g)))

/-- `quotientSpanOneSubCoprimeIdempotentAlgEquiv h` sends the residue class of `x` to the first
projection `(mulCoprimeAlgEquiv h x).1`. -/
theorem quotientSpanOneSubCoprimeIdempotentAlgEquiv_def {f g : R[X]} (h : IsCoprime f g)
    (x : AdjoinRoot (f * g)) :
    quotientSpanOneSubCoprimeIdempotentAlgEquiv h
        (Ideal.Quotient.mk (Ideal.span {1 - coprimeIdempotent h}) x) =
      (mulCoprimeAlgEquiv h x).1 :=
  (fst_mulCoprimeAlgEquiv h x).symm

/-- `quotientSpanOneSubCoprimeIdempotentAlgEquiv h` sends the residue of `mk (f * g) q` to
`mk f q`. -/
@[simp, grind =]
theorem quotientSpanOneSubCoprimeIdempotentAlgEquiv_mk {f g : R[X]} (h : IsCoprime f g)
    (q : R[X]) :
    quotientSpanOneSubCoprimeIdempotentAlgEquiv h
        (Ideal.Quotient.mk (Ideal.span {1 - coprimeIdempotent h}) (mk (f * g) q)) =
      mk f q :=
  algHomOfDvd_mk (dvd_mul_right f g) q

/-- The inverse `(quotientSpanOneSubCoprimeIdempotentAlgEquiv h).symm` sends `mk f q` to the
residue class of `mk (f * g) q` modulo `1 - coprimeIdempotent h`. -/
@[simp, grind =]
theorem quotientSpanOneSubCoprimeIdempotentAlgEquiv_symm_mk {f g : R[X]} (h : IsCoprime f g)
    (q : R[X]) :
    (quotientSpanOneSubCoprimeIdempotentAlgEquiv h).symm (mk f q) =
      Ideal.Quotient.mk (Ideal.span {1 - coprimeIdempotent h}) (mk (f * g) q) := by
  apply (quotientSpanOneSubCoprimeIdempotentAlgEquiv h).injective
  rw [AlgEquiv.apply_symm_apply, quotientSpanOneSubCoprimeIdempotentAlgEquiv_mk]

/-- Canonical `R`-algebra isomorphism
`(AdjoinRoot (f * g) ⧸ Ideal.span {coprimeIdempotent h}) ≃ₐ[R] AdjoinRoot g`. -/
noncomputable def quotientSpanCoprimeIdempotentAlgEquiv {f g : R[X]} (h : IsCoprime f g) :
    (AdjoinRoot (f * g) ⧸ Ideal.span {coprimeIdempotent h}) ≃ₐ[R] AdjoinRoot g :=
  (Ideal.quotientEquivAlgOfEq R (ker_algHomOfDvd_mul_left h).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (algHomOfDvd_surjective (dvd_mul_left g f)))

/-- `quotientSpanCoprimeIdempotentAlgEquiv h` sends the residue class of `x` to the second
projection `(mulCoprimeAlgEquiv h x).2`. -/
theorem quotientSpanCoprimeIdempotentAlgEquiv_def {f g : R[X]} (h : IsCoprime f g)
    (x : AdjoinRoot (f * g)) :
    quotientSpanCoprimeIdempotentAlgEquiv h
        (Ideal.Quotient.mk (Ideal.span {coprimeIdempotent h}) x) =
      (mulCoprimeAlgEquiv h x).2 :=
  (snd_mulCoprimeAlgEquiv h x).symm

/-- `quotientSpanCoprimeIdempotentAlgEquiv h` sends the residue of `mk (f * g) q` to `mk g q`. -/
@[simp, grind =]
theorem quotientSpanCoprimeIdempotentAlgEquiv_mk {f g : R[X]} (h : IsCoprime f g) (q : R[X]) :
    quotientSpanCoprimeIdempotentAlgEquiv h
        (Ideal.Quotient.mk (Ideal.span {coprimeIdempotent h}) (mk (f * g) q)) =
      mk g q :=
  algHomOfDvd_mk (dvd_mul_left g f) q

/-- The inverse `(quotientSpanCoprimeIdempotentAlgEquiv h).symm` sends `mk g q` to the residue
class of `mk (f * g) q` modulo `coprimeIdempotent h`. -/
@[simp, grind =]
theorem quotientSpanCoprimeIdempotentAlgEquiv_symm_mk {f g : R[X]} (h : IsCoprime f g) (q : R[X]) :
    (quotientSpanCoprimeIdempotentAlgEquiv h).symm (mk g q) =
      Ideal.Quotient.mk (Ideal.span {coprimeIdempotent h}) (mk (f * g) q) := by
  apply (quotientSpanCoprimeIdempotentAlgEquiv h).injective
  rw [AlgEquiv.apply_symm_apply, quotientSpanCoprimeIdempotentAlgEquiv_mk]

end CoprimeSplitting

/-! ### 2. Classification of idempotents of monic quotients -/

section MonicClassification

variable {R : Type*} [CommRing R]

private lemma eq_of_monic_of_span_singleton_eq {f₁ f₂ : R[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hspan : (Ideal.span {f₁} : Ideal R[X]) = Ideal.span {f₂}) : f₁ = f₂ := by
  nontriviality R
  exact eq_of_monic_of_dvd_of_natDegree_le hf₂ hf₁
    (Ideal.span_singleton_le_span_singleton.mp hspan.le)
    (hf₁.natDegree_le_of_dvd hf₂.ne_zero (Ideal.span_singleton_le_span_singleton.mp hspan.ge))

/-- The Bézout idempotent in `AdjoinRoot p` attached to a coprime factorization `f * g = p`,
obtained by transporting `coprimeIdempotent hc` along `algEquivOfEq R (f * g) p hfg`. -/
noncomputable def idempotentOfMonicFactorization {p f g : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) : AdjoinRoot p :=
  algEquivOfEq R (f * g) p hfg (coprimeIdempotent hc)

/-- Unfolding lemma for `AdjoinRoot.idempotentOfMonicFactorization`. -/
theorem idempotentOfMonicFactorization_def {p f g : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) :
    idempotentOfMonicFactorization hc hfg =
      algEquivOfEq R (f * g) p hfg (coprimeIdempotent hc) := (rfl)

/-- `AdjoinRoot.idempotentOfMonicFactorization hc hfg` is idempotent in `AdjoinRoot p`. -/
theorem isIdempotentElem_idempotentOfMonicFactorization {p f g : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) : IsIdempotentElem (idempotentOfMonicFactorization hc hfg) :=
  (isIdempotentElem_coprimeIdempotent hc).map (algEquivOfEq R (f * g) p hfg)

/-- Explicit Bézout formula `idempotentOfMonicFactorization hc hfg = mk p (v * g)` for any
`u * f + v * g = 1`. -/
theorem idempotentOfMonicFactorization_eq_mk_mul {p f g u v : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) (huv : u * f + v * g = 1) :
    idempotentOfMonicFactorization hc hfg = mk p (v * g) := by
  rw [idempotentOfMonicFactorization_def, coprimeIdempotent_eq_mk_mul hc huv, algEquivOfEq_mk]

/-- Explicit Bézout formula `1 - idempotentOfMonicFactorization hc hfg = mk p (u * f)` for any
`u * f + v * g = 1`. -/
theorem one_sub_idempotentOfMonicFactorization_eq_mk_mul {p f g u v : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) (huv : u * f + v * g = 1) :
    1 - idempotentOfMonicFactorization hc hfg = mk p (u * f) := by
  rw [idempotentOfMonicFactorization_def, ← map_one (algEquivOfEq R (f * g) p hfg), ← map_sub,
    one_sub_coprimeIdempotent_eq_mk_mul hc huv, algEquivOfEq_mk]

/-- Swapping `(f, g) ↔ (g, f)` complements `idempotentOfMonicFactorization` to `1 - e`. -/
theorem idempotentOfMonicFactorization_swap {p f g : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) :
    idempotentOfMonicFactorization hc.symm ((mul_comm g f).trans hfg) =
      1 - idempotentOfMonicFactorization hc hfg := by
  have hcopy := hc
  obtain ⟨u, v, huv⟩ := hcopy
  have hvuf : v * g + u * f = 1 := by linear_combination huv
  rw [idempotentOfMonicFactorization_eq_mk_mul hc.symm _ hvuf,
    one_sub_idempotentOfMonicFactorization_eq_mk_mul hc hfg huv]

/-- Preimage of `Ideal.span {1 - idempotentOfMonicFactorization hc hfg}` under `mk p` is `(f)`. -/
theorem comap_mk_span_one_sub_idempotentOfMonicFactorization {p f g : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) :
    (Ideal.span {1 - idempotentOfMonicFactorization hc hfg}).comap (mk p) = Ideal.span {f} := by
  subst hfg
  obtain ⟨u, v, huv⟩ := id hc
  rw [idempotentOfMonicFactorization_eq_mk_mul hc rfl huv,
    ← coprimeIdempotent_eq_mk_mul hc huv, comap_mk_span_one_sub_coprimeIdempotent]

/-- Preimage of `Ideal.span {idempotentOfMonicFactorization hc hfg}` under `mk p` is `(g)`. -/
theorem comap_mk_span_idempotentOfMonicFactorization {p f g : R[X]} (hc : IsCoprime f g)
    (hfg : f * g = p) :
    (Ideal.span {idempotentOfMonicFactorization hc hfg}).comap (mk p) = Ideal.span {g} := by
  subst hfg
  obtain ⟨u, v, huv⟩ := id hc
  rw [idempotentOfMonicFactorization_eq_mk_mul hc rfl huv,
    ← coprimeIdempotent_eq_mk_mul hc huv, comap_mk_span_coprimeIdempotent]

/-- **Uniqueness of monic coprime factorizations**: two ordered monic coprime factorizations
`f₁ * g₁ = p` and `f₂ * g₂ = p` induce the same Bézout idempotent in `AdjoinRoot p` if and only if
`f₁ = f₂` and `g₁ = g₂`. -/
theorem idempotentOfMonicFactorization_eq_iff {p f₁ g₁ f₂ g₂ : R[X]}
    (hf₁ : f₁.Monic) (hg₁ : g₁.Monic) (hf₂ : f₂.Monic) (hg₂ : g₂.Monic)
    (hc₁ : IsCoprime f₁ g₁) (hc₂ : IsCoprime f₂ g₂)
    (h₁ : f₁ * g₁ = p) (h₂ : f₂ * g₂ = p) :
    idempotentOfMonicFactorization hc₁ h₁ = idempotentOfMonicFactorization hc₂ h₂ ↔
      f₁ = f₂ ∧ g₁ = g₂ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hspan_f : (Ideal.span {f₁} : Ideal R[X]) = Ideal.span {f₂} := by
      rw [← comap_mk_span_one_sub_idempotentOfMonicFactorization hc₁ h₁,
        ← comap_mk_span_one_sub_idempotentOfMonicFactorization hc₂ h₂, heq]
    have hspan_g : (Ideal.span {g₁} : Ideal R[X]) = Ideal.span {g₂} := by
      rw [← comap_mk_span_idempotentOfMonicFactorization hc₁ h₁,
        ← comap_mk_span_idempotentOfMonicFactorization hc₂ h₂, heq]
    exact ⟨eq_of_monic_of_span_singleton_eq hf₁ hf₂ hspan_f,
      eq_of_monic_of_span_singleton_eq hg₁ hg₂ hspan_g⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Every quotient `AdjoinRoot p ⧸ I` is monogenic over `R`, generated by the image of `root p`. -/
theorem adjoin_quotient_root_eq_top (p : R[X]) (I : Ideal (AdjoinRoot p)) :
    Algebra.adjoin R ({Ideal.Quotient.mk I (root p)} : Set (AdjoinRoot p ⧸ I)) = ⊤ := by
  have h1 := AlgHom.map_adjoin (Ideal.Quotient.mkₐ R I) ({root p} : Set (AdjoinRoot p))
  rw [adjoinRoot_eq_top, Set.image_singleton, Ideal.Quotient.mkₐ_eq_mk] at h1
  rw [← h1, Algebra.map_top, AlgHom.range_eq_top]; exact Ideal.Quotient.mkₐ_surjective R I

private theorem rankAtStalk_quotient_add_of_isIdempotentElem {p : R[X]} (hp : p.Monic)
    {e : AdjoinRoot p} (he : IsIdempotentElem e) (q : PrimeSpectrum R) :
    Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {1 - e}) q +
        Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {e}) q =
      Module.finrank R (AdjoinRoot p) := by
  have := hp.free_adjoinRoot; have := hp.finite_adjoinRoot
  have := he.finite_quotient_span_one_sub (R := R); have := he.finite_quotient_span (R := R)
  have := he.projective_quotient_span_one_sub (R := R)
  have := he.projective_quotient_span (R := R)
  let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
    (sub_add_cancel 1 e) he.one_sub_mul_self
  exact ((congrFun (Module.rankAtStalk_prod (R := R)
      (AdjoinRoot p ⧸ Ideal.span {1 - e}) (AdjoinRoot p ⧸ Ideal.span {e})) q).symm.trans
    ((congrFun (Module.rankAtStalk_eq_of_equiv Φ.toLinearEquiv) q).symm.trans
      (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := AdjoinRoot p)) q)))

private lemma free_quotients_of_exists_monic_factorization {p : R[X]} {e : AdjoinRoot p}
    (hex : ∃ (f g : R[X]) (hc : IsCoprime f g) (hfg : f * g = p),
      f.Monic ∧ g.Monic ∧ idempotentOfMonicFactorization hc hfg = e) :
    Module.Free R (AdjoinRoot p ⧸ Ideal.span {1 - e}) ∧
      Module.Free R (AdjoinRoot p ⧸ Ideal.span {e}) := by
  obtain ⟨f, g, hc, hfg, hf, hg, rfl⟩ := hex
  subst hfg
  have hcopy := hc
  obtain ⟨u, v, huv⟩ := hcopy
  have h1 : idempotentOfMonicFactorization hc rfl = coprimeIdempotent hc := by
    rw [idempotentOfMonicFactorization_eq_mk_mul hc rfl huv, coprimeIdempotent_eq_mk_mul hc huv]
  rw [h1]
  have : Module.Free R (AdjoinRoot f) := hf.free_adjoinRoot
  have : Module.Free R (AdjoinRoot g) := hg.free_adjoinRoot
  exact ⟨Module.Free.of_equiv (quotientSpanOneSubCoprimeIdempotentAlgEquiv hc).symm.toLinearEquiv,
    Module.Free.of_equiv (quotientSpanCoprimeIdempotentAlgEquiv hc).symm.toLinearEquiv⟩

private lemma free_quotients_of_rankAtStalk_const {p : R[X]} (hp : p.Monic) {e : AdjoinRoot p}
    (he : IsIdempotentElem e)
    (hrank : ∃ m : ℕ, ∀ q : PrimeSpectrum R, q.asIdeal.IsMaximal →
      Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {1 - e}) q = m) :
    Module.Free R (AdjoinRoot p ⧸ Ideal.span {1 - e}) ∧
      Module.Free R (AdjoinRoot p ⧸ Ideal.span {e}) := by
  obtain ⟨m, hm⟩ := hrank
  have := hp.finite_adjoinRoot; have := hp.free_adjoinRoot
  have := he.finite_quotient_span_one_sub (R := R); have := he.finite_quotient_span (R := R)
  have := he.projective_quotient_span_one_sub (R := R)
  have := he.projective_quotient_span (R := R)
  refine ⟨TauCeti.Module.free_of_adjoin_eq_top (adjoin_quotient_root_eq_top p _) hm,
    TauCeti.Module.free_of_adjoin_eq_top (n := Module.finrank R (AdjoinRoot p) - m)
      (adjoin_quotient_root_eq_top p _) fun q hq ↦ ?_⟩
  have hsum := rankAtStalk_quotient_add_of_isIdempotentElem hp he q
  rw [hm q hq] at hsum; omega

private lemma exists_monic_factorization_of_free_quotients {p : R[X]} (hp : p.Monic)
    {e : AdjoinRoot p} (he : IsIdempotentElem e)
    (hf1 : Module.Free R (AdjoinRoot p ⧸ Ideal.span {1 - e}))
    (hf2 : Module.Free R (AdjoinRoot p ⧸ Ideal.span {e})) :
    ∃ (f g : R[X]) (hc : IsCoprime f g) (hfg : f * g = p),
      f.Monic ∧ g.Monic ∧ idempotentOfMonicFactorization hc hfg = e := by
  have := hp.finite_adjoinRoot
  let B₁ := AdjoinRoot p ⧸ Ideal.span {1 - e}; let B₂ := AdjoinRoot p ⧸ Ideal.span {e}
  have := he.finite_quotient_span_one_sub (R := R); have := he.finite_quotient_span (R := R)
  let θ₁ : B₁ := Ideal.Quotient.mk (Ideal.span {1 - e}) (root p)
  let θ₂ : B₂ := Ideal.Quotient.mk (Ideal.span {e}) (root p)
  let f := minpoly R θ₁
  let g := minpoly R θ₂
  let M₁ := IsAdjoinRootMonic.mkOfAdjoinEqTop' (adjoin_quotient_root_eq_top p (Ideal.span {1 - e}))
  let M₂ := IsAdjoinRootMonic.mkOfAdjoinEqTop' (adjoin_quotient_root_eq_top p (Ideal.span {e}))
  let π₁ : R[X] →ₐ[R] B₁ := (Ideal.Quotient.mkₐ R (Ideal.span {1 - e})).comp (mkₐ p)
  let π₂ : R[X] →ₐ[R] B₂ := (Ideal.Quotient.mkₐ R (Ideal.span {e})).comp (mkₐ p)
  have hπ₁ : π₁ = M₁.map := Polynomial.algHom_ext <| by
    rw [← M₁.aeval_root_eq_map, aeval_X]
    exact (IsAdjoinRootMonic.mkOfAdjoinEqTop'_root _).symm
  have hπ₂ : π₂ = M₂.map := Polynomial.algHom_ext <| by
    rw [← M₂.aeval_root_eq_map, aeval_X]
    exact (IsAdjoinRootMonic.mkOfAdjoinEqTop'_root _).symm
  have hker1 : RingHom.ker π₁ = Ideal.span {f} := hπ₁ ▸ M₁.ker_map
  have hker2 : RingHom.ker π₂ = Ideal.span {g} := hπ₂ ▸ M₂.ker_map
  obtain ⟨w, hw⟩ := mk_surjective e
  have hw2 : w ∈ Ideal.span {g} := by
    rw [← hker2, RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {e}) (mk p w) = 0
    rw [hw, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self e
  have hw1 : 1 - w ∈ Ideal.span {f} := by
    rw [← hker1, RingHom.mem_ker, map_sub, map_one]
    change 1 - Ideal.Quotient.mk (Ideal.span {1 - e}) (mk p w) = 0
    rw [hw, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self (1 - e)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hw2
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hw1
  have huv : u * f + v * g = 1 := by linear_combination -hu - hv
  have hc : IsCoprime f g := ⟨u, v, huv⟩
  have hspan : (Ideal.span {f * g} : Ideal R[X]) = Ideal.span {p} := by
    rw [← Ideal.span_singleton_mul_span_singleton,
      Ideal.mul_eq_inf_of_isCoprime ((Ideal.isCoprime_span_singleton_iff f g).mpr hc),
      ← hker1, ← hker2]
    let Φ := AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
      (sub_add_cancel 1 e) he.one_sub_mul_self
    ext q
    simp only [Ideal.mem_inf, RingHom.mem_ker, Ideal.mem_span_singleton, ← mk_eq_zero]
    refine ⟨fun ⟨hq1, hq2⟩ ↦ Φ.injective ((Prod.ext hq1 hq2).trans (map_zero _).symm),
      fun hq ↦ ⟨?_, ?_⟩⟩
    · change Ideal.Quotient.mk _ (mk p q) = 0; rw [hq, map_zero]
    · change Ideal.Quotient.mk _ (mk p q) = 0; rw [hq, map_zero]
  have hfg : f * g = p := eq_of_monic_of_span_singleton_eq (M₁.monic.mul M₂.monic) hp hspan
  refine ⟨f, g, hc, hfg, M₁.monic, M₂.monic, ?_⟩
  rw [idempotentOfMonicFactorization_eq_mk_mul hc hfg huv, mul_comm v g, ← hv, hw]

/-- **3-way characterization of idempotents of a monic polynomial quotient**: for a monic
polynomial `p : R[X]` and an idempotent `e : AdjoinRoot p`, the following are equivalent:
1. `e` arises from a monic coprime factorization `f * g = p`;
2. both factor quotients `AdjoinRoot p ⧸ Ideal.span {1 - e}` and `AdjoinRoot p ⧸ Ideal.span {e}`
   are free `R`-modules;
3. `AdjoinRoot p ⧸ Ideal.span {1 - e}` has constant stalk rank across all maximal ideals of `R`. -/
theorem tfae_exists_monic_coprime_factorization {p : R[X]} (hp : p.Monic) {e : AdjoinRoot p}
    (he : IsIdempotentElem e) :
    [∃ (f g : R[X]) (hc : IsCoprime f g) (hfg : f * g = p),
        f.Monic ∧ g.Monic ∧ idempotentOfMonicFactorization hc hfg = e,
      Module.Free R (AdjoinRoot p ⧸ Ideal.span {1 - e}) ∧
        Module.Free R (AdjoinRoot p ⧸ Ideal.span {e}),
      ∃ m : ℕ, ∀ q : PrimeSpectrum R, q.asIdeal.IsMaximal →
        Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {1 - e}) q = m].TFAE := by
  tfae_have 1 → 2 := free_quotients_of_exists_monic_factorization
  tfae_have 2 → 3 := fun h ↦ by
    have : Module.Free R (AdjoinRoot p ⧸ Ideal.span {1 - e}) := h.1
    exact ⟨Module.finrank R (AdjoinRoot p ⧸ Ideal.span {1 - e}), fun q _ ↦
      congrFun (Module.rankAtStalk_eq_finrank_of_free
        (R := R) (M := AdjoinRoot p ⧸ Ideal.span {1 - e})) q⟩
  tfae_have 3 → 2 := free_quotients_of_rankAtStalk_const hp he
  tfae_have 2 → 1
  | ⟨hf1, hf2⟩ => exists_monic_factorization_of_free_quotients hp he hf1 hf2
  tfae_finish

/-- An idempotent `e : AdjoinRoot p` (with `p` monic) comes from a monic coprime factorization of
`p` if and only if both `AdjoinRoot p ⧸ Ideal.span {1 - e}` and `AdjoinRoot p ⧸ Ideal.span {e}`
are free `R`-modules. -/
theorem exists_monic_coprime_factorization_iff_free {p : R[X]} (hp : p.Monic) {e : AdjoinRoot p}
    (he : IsIdempotentElem e) :
    (∃ (f g : R[X]) (hc : IsCoprime f g) (hfg : f * g = p),
        f.Monic ∧ g.Monic ∧ idempotentOfMonicFactorization hc hfg = e) ↔
      Module.Free R (AdjoinRoot p ⧸ Ideal.span {1 - e}) ∧
        Module.Free R (AdjoinRoot p ⧸ Ideal.span {e}) :=
  (tfae_exists_monic_coprime_factorization hp he).out 1 2

/-- Both factor quotients `AdjoinRoot p ⧸ (1 - e)` and `AdjoinRoot p ⧸ (e)` (with `p` monic and `e`
idempotent) are free over `R` if and only if `AdjoinRoot p ⧸ (1 - e)` has constant stalk rank on
maximal ideals of `R`. -/
theorem free_quotient_iff_rankAtStalk_const {p : R[X]} (hp : p.Monic) {e : AdjoinRoot p}
    (he : IsIdempotentElem e) :
    (Module.Free R (AdjoinRoot p ⧸ Ideal.span {1 - e}) ∧
        Module.Free R (AdjoinRoot p ⧸ Ideal.span {e})) ↔
      ∃ m : ℕ, ∀ q : PrimeSpectrum R, q.asIdeal.IsMaximal →
        Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {1 - e}) q = m :=
  (tfae_exists_monic_coprime_factorization hp he).out 2 3

/-- An idempotent `e : AdjoinRoot p` (with `p` monic) comes from a monic coprime factorization of
`p` if and only if `AdjoinRoot p ⧸ Ideal.span {1 - e}` has constant stalk rank on maximal ideals
of `R`. -/
theorem exists_monic_coprime_factorization_iff_rankAtStalk_const {p : R[X]} (hp : p.Monic)
    {e : AdjoinRoot p} (he : IsIdempotentElem e) :
    (∃ (f g : R[X]) (hc : IsCoprime f g) (hfg : f * g = p),
        f.Monic ∧ g.Monic ∧ idempotentOfMonicFactorization hc hfg = e) ↔
      ∃ m : ℕ, ∀ q : PrimeSpectrum R, q.asIdeal.IsMaximal →
        Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {1 - e}) q = m :=
  (tfae_exists_monic_coprime_factorization hp he).out 1 3

end MonicClassification

end AdjoinRoot

/-! ### 3. Connected-base stalk-rank constancy and bijection -/

namespace Module

/-- Over a commutative ring `R` with connected prime spectrum `PrimeSpectrum R`, every finitely
presented flat `R`-module `M` has globally constant stalk rank on `PrimeSpectrum R`. -/
theorem exists_rankAtStalk_eq_of_connectedSpace {R M : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] [Module.Flat R M] :
    ∃ m : ℕ, ∀ q : PrimeSpectrum R, Module.rankAtStalk M q = m := by
  obtain ⟨q₀⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  exact ⟨Module.rankAtStalk M q₀, fun q ↦
    (Module.isLocallyConstant_rankAtStalk (R := R) (M := M)).apply_eq_of_preconnectedSpace q q₀⟩

end Module

namespace AdjoinRoot

section ConnectedBase

variable {R : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

private lemma existsUnique_monic_coprime_factorization {p : R[X]} (hp : p.Monic)
    {e : AdjoinRoot p} (he : IsIdempotentElem e) :
    ∃! fg : R[X] × R[X],
      fg.1.Monic ∧ fg.2.Monic ∧ ∃ (hc : IsCoprime fg.1 fg.2) (hfg : fg.1 * fg.2 = p),
        idempotentOfMonicFactorization hc hfg = e := by
  have := hp.finite_adjoinRoot; have := hp.free_adjoinRoot
  have := he.finite_quotient_span_one_sub (R := R)
  have := he.projective_quotient_span_one_sub (R := R)
  have := Module.finitePresentation_of_projective R (AdjoinRoot p ⧸ Ideal.span {1 - e})
  obtain ⟨m, hm⟩ := Module.exists_rankAtStalk_eq_of_connectedSpace
    (R := R) (M := AdjoinRoot p ⧸ Ideal.span {1 - e})
  obtain ⟨f, g, hc, hfg, hf, hg, he_eq⟩ :=
    (exists_monic_coprime_factorization_iff_rankAtStalk_const hp he).mpr ⟨m, fun q _ ↦ hm q⟩
  refine ⟨(f, g), ⟨hf, hg, hc, hfg, he_eq⟩, ?_⟩
  rintro ⟨f', g'⟩ ⟨hf', hg', hc', hfg', he_eq'⟩
  obtain ⟨rfl, rfl⟩ := (idempotentOfMonicFactorization_eq_iff hf' hg' hf hg hc' hc hfg' hfg).mp
    (he_eq'.trans he_eq.symm)
  rfl

/-- Canonical bijection between ordered monic coprime factorizations `(f, g)` of a monic polynomial
`p : R[X]` and idempotents of `AdjoinRoot p` when `PrimeSpectrum R` is connected. -/
noncomputable def monicCoprimeFactorizationEquivIdempotent {p : R[X]} (hp : p.Monic) :
    {fg : R[X] × R[X] // fg.1.Monic ∧ fg.2.Monic ∧ IsCoprime fg.1 fg.2 ∧ fg.1 * fg.2 = p} ≃
      {e : AdjoinRoot p // IsIdempotentElem e} :=
  Equiv.ofBijective
    (fun fg ↦ ⟨idempotentOfMonicFactorization fg.2.2.2.1 fg.2.2.2.2,
      isIdempotentElem_idempotentOfMonicFactorization fg.2.2.2.1 fg.2.2.2.2⟩)
    ⟨fun ⟨⟨f₁, g₁⟩, hf₁, hg₁, hc₁, h₁⟩ ⟨⟨f₂, g₂⟩, hf₂, hg₂, hc₂, h₂⟩ h ↦ by
      obtain ⟨rfl, rfl⟩ :=
        (idempotentOfMonicFactorization_eq_iff hf₁ hg₁ hf₂ hg₂ hc₁ hc₂ h₁ h₂).mp
          (Subtype.ext_iff.mp h)
      rfl,
    fun ⟨e, he⟩ ↦ by
      obtain ⟨⟨f, g⟩, ⟨hf, hg, hc, hfg, he_eq⟩, _⟩ :=
        existsUnique_monic_coprime_factorization hp he
      exact ⟨⟨(f, g), hf, hg, hc, hfg⟩, Subtype.ext he_eq⟩⟩

/-- Evaluation of `monicCoprimeFactorizationEquivIdempotent hp` at an ordered monic coprime
factorization `fg` equals `idempotentOfMonicFactorization fg.2.2.2.1 fg.2.2.2.2`. -/
@[simp, grind =] theorem val_monicCoprimeFactorizationEquivIdempotent {p : R[X]} (hp : p.Monic)
    (fg : {fg : R[X] × R[X] // fg.1.Monic ∧ fg.2.Monic ∧ IsCoprime fg.1 fg.2 ∧ fg.1 * fg.2 = p}) :
    (monicCoprimeFactorizationEquivIdempotent hp fg : AdjoinRoot p) =
      idempotentOfMonicFactorization fg.2.2.2.1 fg.2.2.2.2 := (rfl)

/-- Swapping `(f, g) ↦ (g, f)` across `monicCoprimeFactorizationEquivIdempotent` corresponds to
idempotent complementation `e ↦ 1 - e` in `AdjoinRoot p`. -/
theorem val_monicCoprimeFactorizationEquivIdempotent_swap {p f g : R[X]} (hp : p.Monic)
    (hf : f.Monic) (hg : g.Monic) (hc : IsCoprime f g) (hfg : f * g = p) :
    (monicCoprimeFactorizationEquivIdempotent hp
        ⟨(g, f), hg, hf, hc.symm, (mul_comm g f).trans hfg⟩ : AdjoinRoot p) =
      1 - (monicCoprimeFactorizationEquivIdempotent hp
        ⟨(f, g), hf, hg, hc, hfg⟩ : AdjoinRoot p) := by
  rw [val_monicCoprimeFactorizationEquivIdempotent, val_monicCoprimeFactorizationEquivIdempotent]
  exact idempotentOfMonicFactorization_swap hc hfg

end ConnectedBase

/-! ### 4. Concrete separation witnesses -/

section SeparationWitnesses

private lemma rankAtStalk_eq_zero_of_smul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (q : PrimeSpectrum R) {s : R} (hs : s ∉ q.asIdeal) (hann : ∀ m : M, s • m = 0) :
    Module.rankAtStalk M q = 0 := by
  have : Subsingleton (LocalizedModule q.asIdeal.primeCompl M) :=
    LocalizedModule.subsingleton_iff.mpr fun m ↦ ⟨s, hs, hann m⟩
  exact Module.finrank_zero_of_subsingleton

private lemma isIdempotentElem_ratProd_X_sq :
    IsIdempotentElem (of (X ^ 2 : (ℚ × ℚ)[X]) ((1 : ℚ), (0 : ℚ))) := by
  change of _ _ * of _ _ = of _ _; rw [← map_mul]; exact congrArg _ (by ext <;> norm_num)

/-- Over `ℚ × ℚ` with `p = X ^ 2` and `e = of p (1, 0)`, the factor quotient
`AdjoinRoot p ⧸ Ideal.span {1 - e}` has stalk rank `2` at `ker(Prod.fst) = {0} × ℚ`. -/
theorem rankAtStalk_quotient_ratProd_X_sq_fst :
    let p : (ℚ × ℚ)[X] := X ^ 2
    let e : AdjoinRoot p := of p ((1 : ℚ), (0 : ℚ))
    let q₁ : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.fst ℚ ℚ), RingHom.ker_isPrime _⟩
    Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {1 - e}) q₁ = 2 := by
  intro p e q₁
  have hp : p.Monic := monic_X_pow 2
  have he : IsIdempotentElem e := isIdempotentElem_ratProd_X_sq
  have hB₂ : Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {e}) q₁ = 0 := by
    refine rankAtStalk_eq_zero_of_smul_eq_zero q₁ (s := ((1 : ℚ), (0 : ℚ)))
      (by simp [q₁, RingHom.mem_ker]) fun m ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
    change Ideal.Quotient.mk _ (((1 : ℚ), (0 : ℚ)) • x) = 0
    rw [Algebra.smul_def, algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self e)
  have hsum := rankAtStalk_quotient_add_of_isIdempotentElem hp he q₁
  have hfin : Module.finrank (ℚ × ℚ) (AdjoinRoot p) = 2 := by
    rw [(powerBasis' hp).finrank]; simp [p]
  rw [hB₂, add_zero, hfin] at hsum; exact hsum

/-- Over `ℚ × ℚ` with `p = X ^ 2` and `e = of p (1, 0)`, the factor quotient
`AdjoinRoot p ⧸ Ideal.span {1 - e}` has stalk rank `0` at `ker(Prod.snd) = ℚ × {0}`. -/
theorem rankAtStalk_quotient_ratProd_X_sq_snd :
    let p : (ℚ × ℚ)[X] := X ^ 2
    let e : AdjoinRoot p := of p ((1 : ℚ), (0 : ℚ))
    let q₂ : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.snd ℚ ℚ), RingHom.ker_isPrime _⟩
    Module.rankAtStalk (AdjoinRoot p ⧸ Ideal.span {1 - e}) q₂ = 0 := by
  intro p e q₂
  refine rankAtStalk_eq_zero_of_smul_eq_zero q₂ (s := ((0 : ℚ), (1 : ℚ)))
    (by simp [q₂, RingHom.mem_ker]) fun m ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
  change Ideal.Quotient.mk _ (((0 : ℚ), (1 : ℚ)) • x) = 0
  rw [Algebra.smul_def, algebraMap_eq]
  have h1e : of p ((0 : ℚ), (1 : ℚ)) = 1 - e := by
    rw [← map_one (of p), ← map_sub]; exact congrArg _ (by ext <;> norm_num)
  rw [h1e, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self (1 - e))

/-- Over the disconnected ring `ℚ × ℚ` and monic polynomial `p = X ^ 2`, the scalar idempotent
`e = of p (1, 0)` produces a factor quotient `AdjoinRoot p ⧸ Ideal.span {1 - e}` that is **not**
free as a `(ℚ × ℚ)`-module (its stalk ranks at `ker(Prod.fst)` and `ker(Prod.snd)` are `2` and `0`,
established in `rankAtStalk_quotient_ratProd_X_sq_fst` and
`rankAtStalk_quotient_ratProd_X_sq_snd`). -/
theorem not_free_quotient_ratProd_X_sq :
    let p : (ℚ × ℚ)[X] := X ^ 2
    let e : AdjoinRoot p := of p ((1 : ℚ), (0 : ℚ))
    IsIdempotentElem e ∧
      ¬ Module.Free (ℚ × ℚ) (AdjoinRoot p ⧸ Ideal.span {1 - e}) := by
  intro p e
  refine ⟨isIdempotentElem_ratProd_X_sq, fun hfree ↦ ?_⟩
  let q₁ : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.fst ℚ ℚ), RingHom.ker_isPrime _⟩
  let q₂ : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.snd ℚ ℚ), RingHom.ker_isPrime _⟩
  have h1 : Module.finrank (ℚ × ℚ) (AdjoinRoot p ⧸ Ideal.span {1 - e}) = 2 := by
    simpa using (congrFun (Module.rankAtStalk_eq_finrank_of_free
      (R := ℚ × ℚ) (M := AdjoinRoot p ⧸ Ideal.span {1 - e})) q₁).symm.trans
      rankAtStalk_quotient_ratProd_X_sq_fst
  have h2 : Module.finrank (ℚ × ℚ) (AdjoinRoot p ⧸ Ideal.span {1 - e}) = 0 := by
    simpa using (congrFun (Module.rankAtStalk_eq_finrank_of_free
      (R := ℚ × ℚ) (M := AdjoinRoot p ⧸ Ideal.span {1 - e})) q₂).symm.trans
      rankAtStalk_quotient_ratProd_X_sq_snd
  exact absurd (h1.symm.trans h2) (by decide)

/-- Disconnected-base counterexample: over `ℚ × ℚ` and `p = X ^ 2`, the scalar idempotent
`e = of p (1, 0)` satisfies `IsIdempotentElem e`, yet no monic coprime factorization `f * g = X ^ 2`
in `(ℚ × ℚ)[X]` cuts out `e`. -/
theorem not_exists_monic_coprime_factorization_ratProd_X_sq :
    let p : (ℚ × ℚ)[X] := X ^ 2
    let e : AdjoinRoot p := of p ((1 : ℚ), (0 : ℚ))
    IsIdempotentElem e ∧
      ¬ ∃ (f g : (ℚ × ℚ)[X]) (hc : IsCoprime f g) (hfg : f * g = p),
          f.Monic ∧ g.Monic ∧ idempotentOfMonicFactorization hc hfg = e := by
  intro p e
  obtain ⟨he, hnotfree⟩ := not_free_quotient_ratProd_X_sq
  exact ⟨he, fun hex ↦ hnotfree
    ((exists_monic_coprime_factorization_iff_free (monic_X_pow 2) he).mp hex).1⟩

/-- Connected-base nontrivial witness: over `Localization.Away (2 : ℤ)` for `p = X ^ 2 - 1`, the
factors `X - 1` and `X + 1` form a monic coprime factorization `(X - 1) * (X + 1) = X ^ 2 - 1`
cutting out a nontrivial idempotent `e ≠ 0` and `e ≠ 1` in `AdjoinRoot p`. -/
theorem exists_nontrivial_idempotent_away_two_X_sq_sub_one :
    let R := Localization.Away (2 : ℤ)
    let p : R[X] := X ^ 2 - 1
    let f : R[X] := X - 1
    let g : R[X] := X + 1
    ∃ (hc : IsCoprime f g) (hfg : f * g = p),
      f.Monic ∧ g.Monic ∧
        idempotentOfMonicFactorization hc hfg ≠ 0 ∧
        idempotentOfMonicFactorization hc hfg ≠ 1 := by
  intro R p f g
  let inv2 : R := IsLocalization.Away.invSelf (R := ℤ) (x := 2) (S := R)
  have h2 : (2 : R) * inv2 = 1 := by
    simpa using IsLocalization.Away.mul_invSelf (R := ℤ) (x := 2) (S := R)
  have huv : C (-inv2) * f + C inv2 * g = 1 := by
    have hpoly : C (-inv2) * (X - 1 : R[X]) + C inv2 * (X + 1 : R[X]) = C ((2 : R) * inv2) := by
      rw [map_neg, map_mul, map_ofNat]; ring
    dsimp only [f, g]; rw [hpoly, h2, map_one]
  have hc : IsCoprime f g := ⟨C (-inv2), C inv2, huv⟩
  have hfg : f * g = p := by dsimp only [f, g, p]; ring
  have hf : f.Monic := monic_X_sub_C 1
  have hg : g.Monic := monic_X_add_C 1
  have hnt : Nontrivial R := by
    have := Localization.Away.isDomain (x := (2 : ℤ)) (by decide); infer_instance
  have hp_monic : p.Monic := hfg ▸ hf.mul hg
  refine ⟨hc, hfg, hf, hg, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hc0 : IsCoprime (1 : R[X]) p := ⟨1, 0, by ring⟩
    have hzero : idempotentOfMonicFactorization hc0 (one_mul p) = 0 := by
      rw [idempotentOfMonicFactorization_eq_mk_mul hc0 _ (show (1 : R[X]) * 1 + 0 * p = 1 by ring),
        zero_mul, map_zero]
    obtain ⟨hf_eq, _⟩ := (idempotentOfMonicFactorization_eq_iff hf hg monic_one hp_monic
      hc hc0 hfg (one_mul p)).mp (h0.trans hzero.symm)
    have hdeg := congrArg natDegree hf_eq
    dsimp only [f] at hdeg
    rw [show (X - 1 : R[X]) = X - C 1 by simp, natDegree_X_sub_C, natDegree_one] at hdeg
    exact one_ne_zero hdeg
  · have hc1 : IsCoprime p (1 : R[X]) := ⟨0, 1, by ring⟩
    have hone : idempotentOfMonicFactorization hc1 (mul_one p) = 1 := by
      rw [idempotentOfMonicFactorization_eq_mk_mul hc1 _ (show (0 : R[X]) * p + 1 * 1 = 1 by ring),
        one_mul, map_one]
    obtain ⟨_, hg_eq⟩ := (idempotentOfMonicFactorization_eq_iff hf hg hp_monic monic_one
      hc hc1 hfg (mul_one p)).mp (h1.trans hone.symm)
    have hdeg := congrArg natDegree hg_eq
    dsimp only [g] at hdeg
    rw [show (X + 1 : R[X]) = X + C 1 by simp, natDegree_X_add_C, natDegree_one] at hdeg
    exact one_ne_zero hdeg

/-- Connected-base triviality witness: over `ℤ` (where `2` is not invertible), the monic quotient
`AdjoinRoot (X ^ 2 - 1 : ℤ[X])` has no nontrivial idempotents: every idempotent is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem_int_X_sq_sub_one
    (e : AdjoinRoot (X ^ 2 - 1 : ℤ[X])) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have hp : (X ^ 2 - 1 : ℤ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) (by decide : 2 ≠ 0)
  obtain ⟨q, hq_deg, rfl⟩ := exists_degree_lt_mk_eq hp e
  have hdeg_p : (X ^ 2 - 1 : ℤ[X]).degree = 2 := by
    rw [degree_eq_natDegree hp.ne_zero]
    simpa using congrArg (Nat.cast (R := WithBot ℕ)) (natDegree_X_pow_sub_C (n := 2) (1 : ℤ))
  have hq_le : q.degree ≤ 1 := by
    rw [hdeg_p] at hq_deg
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [degree_eq_natDegree hq0] at hq_deg ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hq_deg)
  let c₀ := q.coeff 0
  let c₁ := q.coeff 1
  have hmk : mk (X ^ 2 - 1 : ℤ[X]) q = of _ c₀ + of _ c₁ * root _ := by
    rw [eq_X_add_C_of_degree_le_one hq_le, add_comm, map_add, map_mul, mk_X]; rfl
  let χ₁ : AdjoinRoot (X ^ 2 - 1 : ℤ[X]) →+* ℤ := lift (RingHom.id ℤ) 1 (by simp)
  let χ₂ : AdjoinRoot (X ^ 2 - 1 : ℤ[X]) →+* ℤ := lift (RingHom.id ℤ) (-1) (by simp)
  have hχ₁_val : χ₁ (mk _ q) = c₀ + c₁ := by simp [hmk, χ₁]
  have hχ₂_val : χ₂ (mk _ q) = c₀ - c₁ := by simp [hmk, χ₂, sub_eq_add_neg]
  have h1 : χ₁ (mk _ q) = 0 ∨ χ₁ (mk _ q) = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (he.map χ₁)
  have h2 : χ₂ (mk _ q) = 0 ∨ χ₂ (mk _ q) = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (he.map χ₂)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (by simp [hmk, show c₀ = 0 by omega, show c₁ = 0 by omega])
  · omega
  · omega
  · exact Or.inr (by simp [hmk, show c₀ = 1 by omega, show c₁ = 0 by omega])

end SeparationWitnesses

end AdjoinRoot

end
