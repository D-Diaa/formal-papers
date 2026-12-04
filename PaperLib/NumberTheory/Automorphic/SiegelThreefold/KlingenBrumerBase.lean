/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.FittingIdeal.BaseChange

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.FittingIdeal.Extension

/-!
# Equivariant Group-Ring Idempotents, Higher Stickelberger Elements, and Fitting Base Change

Core equivariant group-ring algebra and DVR Fitting-ideal infrastructure for the
Brumer–Stickelberger and Coates–Sinnott formalism over finite abelian CM groups $(G, c)$:

1. **Character Algebra Homomorphisms and Orthogonal Idempotents**: defines
   `brumerSinnottCharAlgHom`, `brumerSinnottCharIdempotent`, and
   `brumerSinnottMinusIdempotent` in `MonoidAlgebra 𝒪 G`, proving Galois equivariance,
   idempotence, pairwise orthogonality, resolution of the identity when
   `Nat.card (G →* 𝒪ˣ) = Fintype.card G`, sign dichotomy on involutions, and unit criteria
   under $\ell \nmid 2 |G|$.
2. **Higher Coates–Sinnott / Brumer–Stickelberger Element**: defines
   `brumerSinnottHigherTheta`, proves that odd characters project it to $b(\psi)$ while even
   characters map it to $0$, establishes the minus-part law $[c]\,\theta = -\theta$, and
   identifies $\theta$ with the direct spectral sum when $b$ vanishes on even characters.
3. **DVR Fitting-Ideal Colength Calculus**: proves exact zeroth Fitting-ideal formulas
   $\mathrm{Fitt}_0^{\mathcal{O}}(M) = \mathfrak{m}_{\mathcal{O}}^{\mathrm{length}(M)}$ over
   any discrete valuation ring $\mathcal{O}$, strict finiteness $\mathrm{length}_{\mathcal{O}}(M)
   < \infty$ and `Finite M` with cardinality divisibility from nonzero Fitting elements, and
   unit-modulus vanishing.
4. **Equivariant Base Change to Isotypic Submodules**: proves the canonical isomorphism
   $\mathcal{O} \otimes_{\mathcal{O}[G], \psi_{\mathrm{alg}}} H \simeq_{\mathcal{O}} H_\psi$
   whenever $|G| \in \mathcal{O}^\times$, yielding exact Fitting-ideal base change
   $\mathrm{Fitt}_k^{\mathcal{O}}(H_\psi) =
   \psi_{\mathrm{alg}}(\mathrm{Fitt}_k^{\mathcal{O}[G]}(H))$.

## Main definitions

* `brumerSinnottCharAlgHom`, `brumerSinnottCharIdempotent`, `brumerSinnottMinusIdempotent`:
  character projections and orthogonal group-ring idempotents in $\mathcal{O}[G]$.
* `brumerSinnottHigherTheta`: equivariant higher Coates–Sinnott / Brumer–Stickelberger element
  in $\mathcal{O}[G]$.
* `brumerSinnottRepOfGroupRingModule`, `brumerSinnottBaseChangeEquivIsotypic`: induced
  representation and canonical isomorphism $\mathcal{O} \otimes_{\mathcal{O}[G]} H \simeq H_\psi$.

## Main results

* `brumerSinnott_charIdempotent_orthogonality`, `brumerSinnott_sum_charIdempotent`: idempotence,
  orthogonality, and resolution of the identity.
* `brumerSinnott_higherTheta_eval_dichotomy`: exact odd-character evaluation, even-character
  vanishing, and minus-part involution law.
* `brumerSinnott_dvr_fittingIdeal_zero_eq_maximalIdeal_pow`,
  `brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal`,
  `brumerSinnott_dvr_finite_and_natCard_dvd_of_span_le_fittingIdeal`: DVR Fitting-to-length and
  cardinality divisibility calculus.
* `brumerSinnott_fittingIdeal_isotypic_eq_map`: exact equivariant-to-character Fitting-ideal
  base change.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher $K$-groups*,
  Invent. Math. **24** (1974), 149–161.
* W. Sinnott, *On the Stickelberger ideal and the circular units of a cyclotomic field*,
  Ann. of Math. (2) **108** (1978), 107–134.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory*, Vol. I, Wiley, 1981, §33.
* D. G. Northcott, *Finite Free Resolutions*, Cambridge University Press, 1976, Chapter 3.
-/

public section

noncomputable section

open IsDiscreteValuationRing
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Character Algebra Homomorphisms and Orthogonal Group-Ring Idempotents -/

section GroupRingIdempotents

variable {G 𝒪 : Type*} [CommGroup G] [CommRing 𝒪]

/-- Character $\mathcal{O}$-algebra homomorphism $\psi_{\mathrm{alg}} : \mathcal{O}[G]
\to_{\mathcal{O}} \mathcal{O}$ sending $[g]$ to $\psi(g)$ for a character
$\psi : G \to^\times \mathcal{O}^\times$. -/
@[expose]
def brumerSinnottCharAlgHom (ψ : G →* 𝒪ˣ) : MonoidAlgebra 𝒪 G →ₐ[𝒪] 𝒪 :=
  MonoidAlgebra.lift 𝒪 𝒪 G ((Units.coeHom 𝒪).comp ψ)

/-- Evaluation of `brumerSinnottCharAlgHom ψ` on a group-ring monomial `single g r`. -/
@[simp]
theorem brumerSinnott_charAlgHom_single (ψ : G →* 𝒪ˣ) (g : G) (r : 𝒪) :
    brumerSinnottCharAlgHom ψ (MonoidAlgebra.single g r) = r * (ψ g : 𝒪) := by
  dsimp only [brumerSinnottCharAlgHom]
  rw [MonoidAlgebra.lift_single, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

/-- Evaluation of `brumerSinnottCharAlgHom ψ` on a unit group element `single g 1`. -/
theorem brumerSinnott_charAlgHom_single_one (ψ : G →* 𝒪ˣ) (g : G) :
    brumerSinnottCharAlgHom ψ (MonoidAlgebra.single g (1 : 𝒪)) = (ψ g : 𝒪) := by
  rw [brumerSinnott_charAlgHom_single, one_mul]

/-- Every character algebra homomorphism $\psi_{\mathrm{alg}} : \mathcal{O}[G] \to \mathcal{O}$
is surjective. -/
theorem brumerSinnott_charAlgHom_surjective (ψ : G →* 𝒪ˣ) :
    Function.Surjective (brumerSinnottCharAlgHom ψ) :=
  fun r ↦ ⟨algebraMap 𝒪 (MonoidAlgebra 𝒪 G) r, (brumerSinnottCharAlgHom ψ).commutes r⟩

/-- Orthogonal character idempotent $e_\psi = |G|^{-1} \sum_{g \in G} \psi(g)^{-1} [g] \in
\mathcal{O}[G]$ whenever $|G| \in \mathcal{O}^\times$. -/
@[expose]
def brumerSinnottCharIdempotent [Fintype G] (hG : IsUnit (Fintype.card G : 𝒪))
    (ψ : G →* 𝒪ˣ) : MonoidAlgebra 𝒪 G :=
  ((hG.unit⁻¹ : 𝒪ˣ) : 𝒪) • ∑ g : G, MonoidAlgebra.single g (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪)

/-- Complex-conjugation minus-part idempotent $e_- = 2^{-1}(1 - [c]) \in \mathcal{O}[G]$
whenever $2 \in \mathcal{O}^\times$. -/
@[expose]
def brumerSinnottMinusIdempotent (h2 : IsUnit (2 : 𝒪)) (c : G) : MonoidAlgebra 𝒪 G :=
  ((h2.unit⁻¹ : 𝒪ˣ) : 𝒪) • (1 - MonoidAlgebra.single c (1 : 𝒪))

/-- Left multiplication by $[h]$ scales $e_\psi$ by $\psi(h)$. -/
theorem brumerSinnott_single_mul_charIdempotent [Fintype G] (hG : IsUnit (Fintype.card G : 𝒪))
    (ψ : G →* 𝒪ˣ) (h : G) :
    MonoidAlgebra.single h (1 : 𝒪) * brumerSinnottCharIdempotent hG ψ =
      (ψ h : 𝒪) • brumerSinnottCharIdempotent hG ψ := by
  dsimp only [brumerSinnottCharIdempotent]
  rw [mul_smul_comm, smul_comm]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  have hshift :
      ∑ g : G, MonoidAlgebra.single h (1 : 𝒪) * MonoidAlgebra.single g (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) =
        ∑ g : G, MonoidAlgebra.single g (((ψ (h⁻¹ * g))⁻¹ : 𝒪ˣ) : 𝒪) := by
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    change MonoidAlgebra.single h (1 : 𝒪) * MonoidAlgebra.single g (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) =
      MonoidAlgebra.single (h * g) (((ψ (h⁻¹ * (h * g)))⁻¹ : 𝒪ˣ) : 𝒪)
    rw [MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel_left]
  rw [hshift]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [MonoidAlgebra.smul_single]
  congr 1
  have hunit : (ψ (h⁻¹ * g))⁻¹ = ψ h * (ψ g)⁻¹ := by
    rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_comm]
  rw [hunit, Units.val_mul, smul_eq_mul]

/-- Any group-ring element $a \in \mathcal{O}[G]$ acts on $e_\psi$ through the character
evaluation $\psi_{\mathrm{alg}}(a)$. -/
theorem brumerSinnott_mul_charIdempotent [Fintype G] (hG : IsUnit (Fintype.card G : 𝒪))
    (ψ : G →* 𝒪ˣ) (a : MonoidAlgebra 𝒪 G) :
    a * brumerSinnottCharIdempotent hG ψ =
      (brumerSinnottCharAlgHom ψ a) • brumerSinnottCharIdempotent hG ψ := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, brumerSinnott_charAlgHom_single_one]
    exact brumerSinnott_single_mul_charIdempotent hG ψ g
  | add x y hx hy =>
    rw [add_mul, map_add, add_smul, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, map_smul, hx, smul_eq_mul, mul_smul]

/-- Character self-evaluation $\psi_{\mathrm{alg}}(e_\psi) = 1$. -/
@[simp]
theorem brumerSinnott_charAlgHom_charIdempotent_self [Fintype G]
    (hG : IsUnit (Fintype.card G : 𝒪)) (ψ : G →* 𝒪ˣ) :
    brumerSinnottCharAlgHom ψ (brumerSinnottCharIdempotent hG ψ) = 1 := by
  dsimp only [brumerSinnottCharIdempotent]
  rw [map_smul, map_sum, smul_eq_mul]
  have hsum :
      ∑ g : G, brumerSinnottCharAlgHom ψ (MonoidAlgebra.single g (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪)) =
        (Fintype.card G : 𝒪) := by
    trans ∑ _g : G, (1 : 𝒪)
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [brumerSinnott_charAlgHom_single, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · simp
  rw [hsum]
  exact hG.val_inv_mul

/-- Character cross-evaluation $\chi_{\mathrm{alg}}(e_\psi) = 0$ for $\chi \ne \psi$ over any
integral domain $\mathcal{O}$. -/
theorem brumerSinnott_charAlgHom_charIdempotent_of_ne [Fintype G] [IsDomain 𝒪]
    (hG : IsUnit (Fintype.card G : 𝒪)) {χ ψ : G →* 𝒪ˣ} (hne : χ ≠ ψ) :
    brumerSinnottCharAlgHom χ (brumerSinnottCharIdempotent hG ψ) = 0 := by
  dsimp only [brumerSinnottCharIdempotent]
  rw [map_smul, map_sum, smul_eq_mul]
  have hsum :
      ∑ g : G, brumerSinnottCharAlgHom χ (MonoidAlgebra.single g (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪)) =
        ∑ g : G, ((ψ⁻¹ * χ) g : 𝒪) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [brumerSinnott_charAlgHom_single, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
  have hne1 : ψ⁻¹ * χ ≠ 1 := by
    intro h1
    apply hne
    calc χ = ψ * (ψ⁻¹ * χ) := (mul_inv_cancel_left ψ χ).symm
      _ = ψ * 1 := by rw [h1]
      _ = ψ := mul_one ψ
  have hzero := (sum_char_eq_and_exists_ne_one (G := G) (𝒪 := 𝒪)).1 (ψ⁻¹ * χ) hne1
  rw [hsum, hzero, mul_zero]

/-- **Idempotence and Pairwise Orthogonality**: $e_\psi^2 = e_\psi$ and $e_\chi e_\psi = 0$
for all $\chi \ne \psi$ in $\mathcal{O}[G]$. -/
theorem brumerSinnott_charIdempotent_orthogonality [Fintype G] [IsDomain 𝒪]
    (hG : IsUnit (Fintype.card G : 𝒪)) (ψ : G →* 𝒪ˣ) :
    brumerSinnottCharIdempotent hG ψ * brumerSinnottCharIdempotent hG ψ =
        brumerSinnottCharIdempotent hG ψ ∧
      ∀ {χ : G →* 𝒪ˣ}, χ ≠ ψ →
        brumerSinnottCharIdempotent hG χ * brumerSinnottCharIdempotent hG ψ = 0 := by
  refine ⟨?_, fun {χ} hne ↦ ?_⟩
  · rw [brumerSinnott_mul_charIdempotent, brumerSinnott_charAlgHom_charIdempotent_self, one_smul]
  · rw [brumerSinnott_mul_charIdempotent,
      brumerSinnott_charAlgHom_charIdempotent_of_ne hG hne.symm, zero_smul]

omit [CommGroup G] in
/-- Coefficient evaluation of a finite group sum of `MonoidAlgebra.single` terms. -/
theorem brumerSinnott_coeff_sum_single [Fintype G] (f : G → 𝒪) (x : G) :
    (∑ g : G, MonoidAlgebra.single g (f g)).coeff x = f x := by
  classical
  rw [MonoidAlgebra.coeff_sum]
  trans ∑ g : G, (MonoidAlgebra.single g (f g)).coeff x
  · induction (Finset.univ : Finset G) using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert has]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hbx
      simp [hbx]
    · exact fun habs ↦ absurd (Finset.mem_univ x) habs

/-- **Resolution of the Identity in $\mathcal{O}[G]$**: when $\mathcal{O}$ splits $G$
(`Nat.card (G →* 𝒪ˣ) = Fintype.card G`) and $|G| \in \mathcal{O}^\times$, the orthogonal
character idempotents sum to $1$ in $\mathcal{O}[G]$. -/
theorem brumerSinnott_sum_charIdempotent [Fintype G] [IsDomain 𝒪] [Fintype (G →* 𝒪ˣ)]
    (hG : IsUnit (Fintype.card G : 𝒪)) (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G) :
    ∑ ψ : G →* 𝒪ˣ, brumerSinnottCharIdempotent hG ψ = (1 : MonoidAlgebra 𝒪 G) := by
  classical
  have hcard_dual : Fintype.card (G →* 𝒪ˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hchars]
  dsimp only [brumerSinnottCharIdempotent]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner :
      ∑ g : G, ∑ ψ : G →* 𝒪ˣ, MonoidAlgebra.single g (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) =
        MonoidAlgebra.single (1 : G) (Fintype.card G : 𝒪) := by
    rw [Finset.sum_eq_single (1 : G)]
    · trans ∑ _ψ : G →* 𝒪ˣ, MonoidAlgebra.single (1 : G) (1 : 𝒪)
      · refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [map_one, inv_one, Units.val_one]
      · rw [Finset.sum_const, Finset.card_univ, hcard_dual, nsmul_eq_mul]
        ext x
        rw [MonoidAlgebra.coeff_natCast_mul, MonoidAlgebra.coeff_single,
          MonoidAlgebra.coeff_single]
        by_cases hx : 1 = x
        · subst hx
          simp
        · simp [hx]
    · intro g _ hg1
      have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg1
      obtain ⟨ψ₀, hψ₀⟩ := (sum_char_eq_and_exists_ne_one (G := G) (𝒪 := 𝒪)).2 hchars hginv
      have hshift :
          ∑ ψ : G →* 𝒪ˣ, ((((ψ₀ * ψ) g)⁻¹ : 𝒪ˣ) : 𝒪) =
            ∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) :=
        Fintype.sum_equiv (Equiv.mulLeft ψ₀) _ _ fun _ ↦ rfl
      have hfac :
          ∑ ψ : G →* 𝒪ˣ, ((((ψ₀ * ψ) g)⁻¹ : 𝒪ˣ) : 𝒪) =
            (ψ₀ g⁻¹ : 𝒪) * ∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [MonoidHom.mul_apply, mul_inv, map_inv, Units.val_mul]
      have hdiff : ((ψ₀ g⁻¹ : 𝒪) - 1) * ∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) = 0 := by
        rw [sub_mul, one_mul, ← hfac, hshift, sub_self]
      have hne0 : (ψ₀ g⁻¹ : 𝒪) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hψ₀ (Units.ext heq)
      have hsum0 : ∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left hne0
      ext x
      rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      trans ∑ ψ : G →* 𝒪ˣ, (MonoidAlgebra.single g (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪)).coeff x
      · rw [MonoidAlgebra.coeff_sum]
        induction (Finset.univ : Finset (G →* 𝒪ˣ)) using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert has]
      · by_cases hgx : g = x
        · subst hgx
          simpa using hsum0
        · refine Finset.sum_eq_zero fun ψ _ ↦ ?_
          simp [hgx]
    · exact fun habs ↦ absurd (Finset.mem_univ (1 : G)) habs
  rw [hinner, MonoidAlgebra.smul_single, smul_eq_mul, hG.val_inv_mul, MonoidAlgebra.one_def]

/-- Sign dichotomy for any character on an involution $c^2 = 1$ over an integral domain:
$\psi(c) = 1$ (even) or $\psi(c) = -1$ (odd). -/
theorem brumerSinnott_charSign_dichotomy [IsDomain 𝒪] {c : G} (hc_sq : c ^ 2 = 1)
    (ψ : G →* 𝒪ˣ) : ψ c = 1 ∨ ψ c = -1 := by
  have hsq : ((ψ c : 𝒪) - 1) * ((ψ c : 𝒪) + 1) = 0 := by
    have hpow : (ψ c : 𝒪) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hc_sq, map_one, Units.val_one]
    calc ((ψ c : 𝒪) - 1) * ((ψ c : 𝒪) + 1) = (ψ c : 𝒪) ^ 2 - 1 := by ring
      _ = 0 := by rw [hpow, sub_self]
  rcases mul_eq_zero.mp hsq with hm | hp
  · exact Or.inl (Units.ext (sub_eq_zero.mp hm))
  · refine Or.inr (Units.ext ?_)
    rw [Units.val_neg, Units.val_one]
    exact eq_neg_of_add_eq_zero_left hp

/-- Evaluation of the minus-part idempotent $e_- = 2^{-1}(1 - [c])$ at an odd character
($\psi(c) = -1$) equals $1$. -/
theorem brumerSinnott_charAlgHom_minusIdempotent_odd (h2 : IsUnit (2 : 𝒪)) {c : G}
    {ψ : G →* 𝒪ˣ} (hodd : ψ c = -1) :
    brumerSinnottCharAlgHom ψ (brumerSinnottMinusIdempotent h2 c) = 1 := by
  dsimp only [brumerSinnottMinusIdempotent]
  rw [map_smul, map_sub, map_one, brumerSinnott_charAlgHom_single_one, hodd, Units.val_neg,
    Units.val_one, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul, h2.val_inv_mul]

/-- Evaluation of the minus-part idempotent $e_- = 2^{-1}(1 - [c])$ at an even character
($\psi(c) = 1$) equals $0$. -/
theorem brumerSinnott_charAlgHom_minusIdempotent_even (h2 : IsUnit (2 : 𝒪)) {c : G}
    {ψ : G →* 𝒪ˣ} (heven : ψ c = 1) :
    brumerSinnottCharAlgHom ψ (brumerSinnottMinusIdempotent h2 c) = 0 := by
  dsimp only [brumerSinnottMinusIdempotent]
  rw [map_smul, map_sub, map_one, brumerSinnott_charAlgHom_single_one, heven, Units.val_one,
    sub_self, smul_zero]

/-- Involution eigen-equation $[c] \cdot e_- = -e_-$ whenever $c^2 = 1$. -/
theorem brumerSinnott_single_c_mul_minusIdempotent (h2 : IsUnit (2 : 𝒪)) {c : G}
    (hc_sq : c ^ 2 = 1) :
    MonoidAlgebra.single c (1 : 𝒪) * brumerSinnottMinusIdempotent h2 c =
      -brumerSinnottMinusIdempotent h2 c := by
  dsimp only [brumerSinnottMinusIdempotent]
  rw [mul_smul_comm, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, ← sq, hc_sq,
    ← MonoidAlgebra.one_def, ← smul_neg, neg_sub]

omit [CommGroup G] in
/-- Over any $\mathbb{Z}_\ell$-algebra $\mathcal{O}$, the condition $\ell \nmid 2 |G|$ makes both
$2$ and $|G|$ units in $\mathcal{O}$. -/
theorem brumerSinnott_isUnit_two_and_card_of_not_dvd [Fintype G] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] 𝒪] (hnd : ¬ (ℓ ∣ 2 * Fintype.card G)) :
    IsUnit (2 : 𝒪) ∧ IsUnit (Fintype.card G : 𝒪) := by
  have hnd2 : ¬ (ℓ ∣ 2) := fun hd ↦ hnd (dvd_mul_of_dvd_left hd _)
  have hndG : ¬ (ℓ ∣ Fintype.card G) := fun hd ↦ hnd (dvd_mul_of_dvd_right hd _)
  have h2Z : IsUnit (2 : ℤ_[ℓ]) := by
    change IsUnit ((2 : ℕ) : ℤ_[ℓ])
    exact PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hℓ.out.coprime_iff_not_dvd.mpr hnd2))
  have hGZ : IsUnit ((Fintype.card G : ℕ) : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hℓ.out.coprime_iff_not_dvd.mpr hndG))
  exact ⟨by simpa only [map_ofNat] using h2Z.map (algebraMap ℤ_[ℓ] 𝒪),
    by simpa only [map_natCast] using hGZ.map (algebraMap ℤ_[ℓ] 𝒪)⟩

end GroupRingIdempotents

/-! ### 2. Higher Coates–Sinnott / Brumer–Stickelberger Element $\theta_k(b)$ -/

section HigherThetaElement

variable {G 𝒪 : Type*} [CommGroup G] [Fintype G] [CommRing 𝒪] [IsDomain 𝒪]

/-- **Equivariant Higher Coates–Sinnott / Brumer–Stickelberger Element**
$\theta_k(b) = e_- \sum_{\psi \in \widehat{G}} b(\psi)\, e_\psi \in \mathcal{O}[G]$
built from per-character Bernoulli values $b : (G \to^\times \mathcal{O}^\times) \to \mathcal{O}$
and projected onto the odd (minus) eigenspace of complex conjugation $c \in G$. -/
@[expose]
def brumerSinnottHigherTheta (c : G) (h2 : IsUnit (2 : 𝒪))
    (hG : IsUnit (Fintype.card G : 𝒪)) (b : (G →* 𝒪ˣ) → 𝒪) : MonoidAlgebra 𝒪 G :=
  let _ : Finite (G →* 𝒪ˣ) :=
    (finite_and_natCard_monoidHom_units_le (Q := G) (𝒪 := 𝒪)).1
  let _ : Fintype (G →* 𝒪ˣ) := Fintype.ofFinite (G →* 𝒪ˣ)
  brumerSinnottMinusIdempotent h2 c *
    ∑ ψ : G →* 𝒪ˣ, b ψ • brumerSinnottCharIdempotent hG ψ

omit [IsDomain 𝒪] in
/-- Multiplying the minus idempotent by a character idempotent fixes odd characters and
annihilates even characters. -/
theorem brumerSinnott_minusIdempotent_mul_charIdempotent (h2 : IsUnit (2 : 𝒪))
    (hG : IsUnit (Fintype.card G : 𝒪)) {c : G} (ψ : G →* 𝒪ˣ) :
    (ψ c = -1 → brumerSinnottMinusIdempotent h2 c * brumerSinnottCharIdempotent hG ψ =
        brumerSinnottCharIdempotent hG ψ) ∧
      (ψ c = 1 → brumerSinnottMinusIdempotent h2 c * brumerSinnottCharIdempotent hG ψ = 0) := by
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rw [brumerSinnott_mul_charIdempotent,
      brumerSinnott_charAlgHom_minusIdempotent_odd h2 hodd, one_smul]
  · rw [brumerSinnott_mul_charIdempotent,
      brumerSinnott_charAlgHom_minusIdempotent_even h2 heven, zero_smul]

/-- When $b$ already vanishes on even characters, `brumerSinnottHigherTheta` equals the direct
spectral sum $\sum_{\psi \in \widehat{G}} b(\psi)\, e_\psi$. -/
theorem brumerSinnott_higherTheta_eq_sum_of_even_zero [Fintype (G →* 𝒪ˣ)]
    {c : G} (hc_sq : c ^ 2 = 1) (h2 : IsUnit (2 : 𝒪)) (hG : IsUnit (Fintype.card G : 𝒪))
    {b : (G →* 𝒪ˣ) → 𝒪} (heven0 : ∀ ψ : G →* 𝒪ˣ, ψ c = 1 → b ψ = 0) :
    brumerSinnottHigherTheta c h2 hG b =
      ∑ ψ : G →* 𝒪ˣ, b ψ • brumerSinnottCharIdempotent hG ψ := by
  dsimp only [brumerSinnottHigherTheta]
  have hsub :
      ∑ ψ : G →* 𝒪ˣ, b ψ • brumerSinnottCharIdempotent hG ψ =
        @Finset.sum (G →* 𝒪ˣ) (MonoidAlgebra 𝒪 G) _
          (@Finset.univ (G →* 𝒪ˣ) (Fintype.ofFinite (G →* 𝒪ˣ)))
          (fun ψ ↦ b ψ • brumerSinnottCharIdempotent hG ψ) := by
    congr 1
    exact congrArg (@Finset.univ (G →* 𝒪ˣ)) (Subsingleton.elim _ _)
  rw [← hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [mul_smul_comm]
  rcases brumerSinnott_charSign_dichotomy hc_sq ψ with hev | hodd
  · rw [heven0 ψ hev, zero_smul, zero_smul]
  · rw [(brumerSinnott_minusIdempotent_mul_charIdempotent h2 hG ψ).1 hodd]

/-- **Character Projection Identity on Odd Characters**: for every odd character $\psi$
($\psi(c) = -1$), $\psi_{\mathrm{alg}}(\theta_k(b)) = b(\psi)$. -/
theorem brumerSinnott_charAlgHom_higherTheta_odd {c : G} (h2 : IsUnit (2 : 𝒪))
    (hG : IsUnit (Fintype.card G : 𝒪)) (b : (G →* 𝒪ˣ) → 𝒪)
    {ψ : G →* 𝒪ˣ} (hodd : ψ c = -1) :
    brumerSinnottCharAlgHom ψ (brumerSinnottHigherTheta c h2 hG b) = b ψ := by
  dsimp only [brumerSinnottHigherTheta]
  let _ : Finite (G →* 𝒪ˣ) :=
    (finite_and_natCard_monoidHom_units_le (Q := G) (𝒪 := 𝒪)).1
  let _ : Fintype (G →* 𝒪ˣ) := Fintype.ofFinite (G →* 𝒪ˣ)
  rw [map_mul, brumerSinnott_charAlgHom_minusIdempotent_odd h2 hodd, one_mul, map_sum,
    Finset.sum_eq_single ψ]
  · rw [map_smul, brumerSinnott_charAlgHom_charIdempotent_self, smul_eq_mul, mul_one]
  · intro χ _ hχψ
    rw [map_smul, brumerSinnott_charAlgHom_charIdempotent_of_ne hG hχψ.symm, smul_zero]
  · exact fun habs ↦ absurd (Finset.mem_univ ψ) habs

/-- **Character Projection Identity on Even Characters**: for every even character $\psi$
($\psi(c) = 1$), $\psi_{\mathrm{alg}}(\theta_k(b)) = 0$. -/
theorem brumerSinnott_charAlgHom_higherTheta_even {c : G} (h2 : IsUnit (2 : 𝒪))
    (hG : IsUnit (Fintype.card G : 𝒪)) (b : (G →* 𝒪ˣ) → 𝒪)
    {ψ : G →* 𝒪ˣ} (heven : ψ c = 1) :
    brumerSinnottCharAlgHom ψ (brumerSinnottHigherTheta c h2 hG b) = 0 := by
  dsimp only [brumerSinnottHigherTheta]
  rw [map_mul, brumerSinnott_charAlgHom_minusIdempotent_even h2 heven, zero_mul]

/-- **Higher Brumer–Stickelberger Character Evaluation Dichotomy & Minus-Part Law**:
for any involution $c^2 = 1$, $\theta(b)$ lies in the minus part ($[c]\,\theta(b) = -\theta(b)$),
projects to $b(\psi)$ on every odd character $\psi(c) = -1$, and vanishes on every even
character $\psi(c) = 1$. -/
theorem brumerSinnott_higherTheta_eval_dichotomy {c : G} (hc_sq : c ^ 2 = 1)
    (h2 : IsUnit (2 : 𝒪)) (hG : IsUnit (Fintype.card G : 𝒪)) (b : (G →* 𝒪ˣ) → 𝒪) :
    MonoidAlgebra.single c (1 : 𝒪) * brumerSinnottHigherTheta c h2 hG b =
        -brumerSinnottHigherTheta c h2 hG b ∧
      (∀ ψ : G →* 𝒪ˣ, ψ c = -1 →
        brumerSinnottCharAlgHom ψ (brumerSinnottHigherTheta c h2 hG b) = b ψ) ∧
      (∀ ψ : G →* 𝒪ˣ, ψ c = 1 →
        brumerSinnottCharAlgHom ψ (brumerSinnottHigherTheta c h2 hG b) = 0) := by
  refine ⟨?_, fun ψ hodd ↦ brumerSinnott_charAlgHom_higherTheta_odd h2 hG b hodd,
    fun ψ heven ↦ brumerSinnott_charAlgHom_higherTheta_even h2 hG b heven⟩
  dsimp only [brumerSinnottHigherTheta]
  rw [← mul_assoc, brumerSinnott_single_c_mul_minusIdempotent h2 hc_sq, neg_mul]

end HigherThetaElement

/-! ### 3. DVR Fitting-Ideal Colength and Finite-Cardinality Calculus -/

section DvrFittingCalculus

private theorem brumerSinnott_finite_of_isFiniteLength {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (hfl : IsFiniteLength R M) : Module.Finite R M := by
  induction hfl with
  | of_subsingleton =>
    exact ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ (Subsingleton.elim x 0).symm ▸ Submodule.zero_mem _⟩⟩
  | @of_simple_quotient M₀ _ _ N hsimp _ ih =>
    let _ : Module.Finite R N := ih
    obtain ⟨_, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have _ : Module.Finite R (M₀ ⧸ N) := Module.Finite.equiv e.symm
    exact Module.Finite.of_submodule_quotient N

/-- Every module of finite length over a commutative ring is finitely generated. -/
theorem brumerSinnott_moduleFinite_of_length_lt_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (hlen : Module.length R M < ⊤) : Module.Finite R M :=
  brumerSinnott_finite_of_isFiniteLength (Module.length_ne_top_iff.mp hlen.ne)

private theorem brumerSinnott_exact_subtype_mkQ {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (N : Submodule R M) : Function.Exact N.subtype N.mkQ := fun x ↦
  ⟨fun hx ↦ ⟨⟨x, (Submodule.Quotient.mk_eq_zero N).mp hx⟩, rfl⟩,
   fun ⟨y, hy⟩ ↦ hy ▸ (Submodule.Quotient.mk_eq_zero N).mpr y.2⟩

private theorem brumerSinnott_dvr_fittingIdeal_zero_of_isFiniteLength {𝒪 M : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (hfl : IsFiniteLength 𝒪 M) :
    ∀ [Module.Finite 𝒪 M],
      TauCeti.fittingIdeal 𝒪 M 0 =
        IsLocalRing.maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 M) := by
  induction hfl with
  | @of_subsingleton M₀ _ _ _ =>
    intro _
    have hlen0 : Module.length 𝒪 M₀ = 0 := Module.length_eq_zero_iff.mpr inferInstance
    have hdet : (TauCeti.QuadraticPresentation.ofSubsingleton (R := 𝒪) (N := M₀)).rel.det = 1 :=
      Matrix.det_one
    rw [hlen0, ENat.toNat_zero, pow_zero, Ideal.one_eq_top,
      (TauCeti.QuadraticPresentation.ofSubsingleton (R := 𝒪) (N := M₀)).fittingIdeal_eq,
      hdet, Ideal.span_singleton_one]
  | @of_simple_quotient M₀ _ _ N hsimp hflN ih =>
    intro _
    let _ : Module.Finite 𝒪 N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
    let _ : Module.Finite 𝒪 (M₀ ⧸ N) := inferInstance
    obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have hI_eq : I = IsLocalRing.maximalIdeal 𝒪 := IsLocalRing.eq_maximalIdeal hI_max
    subst hI_eq
    have hquadQ : TauCeti.IsQuadraticallyPresented 𝒪 (M₀ ⧸ N) :=
      ((TauCeti.isQuadraticallyPresented_quotient_iff (IsLocalRing.maximalIdeal 𝒪)).mpr
        (IsPrincipalIdealRing.principal _)).of_equiv e.symm
    have hfittQ : TauCeti.fittingIdeal 𝒪 (M₀ ⧸ N) 0 = IsLocalRing.maximalIdeal 𝒪 :=
      (TauCeti.fittingIdeal_congr e 0).trans
        (TauCeti.fittingIdeal_quotient_zero (IsLocalRing.maximalIdeal 𝒪))
    have hlen_add : Module.length 𝒪 M₀ = Module.length 𝒪 N + 1 := by
      rw [Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
        N.mkQ_surjective (brumerSinnott_exact_subtype_mkQ N),
        Module.length_eq_one_iff.mpr hsimp]
    have hN_ne : Module.length 𝒪 N ≠ ⊤ := Module.length_ne_top_iff.mpr hflN
    have htoNat : ENat.toNat (Module.length 𝒪 M₀) = ENat.toNat (Module.length 𝒪 N) + 1 := by
      conv_lhs =>
        rw [hlen_add, ← ENat.natCast_toNat hN_ne, ← Nat.cast_one, ← Nat.cast_add,
          ENat.toNat_natCast]
    rw [TauCeti.fittingIdeal_eq_mul_of_exact (Submodule.subtype_injective N) N.mkQ_surjective
      (brumerSinnott_exact_subtype_mkQ N) hquadQ, ih, hfittQ, htoNat, pow_succ]

/-- **Exact Zeroth Fitting Ideal Formula over a DVR**: for every finite-length module $M$ over a
discrete valuation ring $\mathcal{O}$,
$\mathrm{Fitt}_0^{\mathcal{O}}(M) = \mathfrak{m}_{\mathcal{O}}^{\mathrm{length}(M)}$. -/
theorem brumerSinnott_dvr_fittingIdeal_zero_eq_maximalIdeal_pow {𝒪 M : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    (hlen : Module.length 𝒪 M < ⊤) :
    TauCeti.fittingIdeal 𝒪 M 0 =
      IsLocalRing.maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 M) :=
  brumerSinnott_dvr_fittingIdeal_zero_of_isFiniteLength (Module.length_ne_top_iff.mp hlen.ne)

private theorem brumerSinnott_length_fin_pi_lt_top {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] (hQ : Module.length R Q < ⊤) : ∀ n : ℕ, Module.length R (Fin n → Q) < ⊤
  | 0 => by
    rw [Module.length_eq_zero_iff.mpr inferInstance]
    exact lt_top_iff_ne_top.mpr ENat.zero_ne_top
  | n + 1 => by
    let e : (Fin (n + 1) → Q) ≃ₗ[R] Q × (Fin n → Q) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.length_eq,
      Module.length_eq_add_of_exact (LinearMap.inl R Q (Fin n → Q))
        (LinearMap.snd R Q (Fin n → Q)) LinearMap.inl_injective LinearMap.snd_surjective .inl_snd]
    exact WithTop.add_lt_top.mpr ⟨hQ, brumerSinnott_length_fin_pi_lt_top hQ n⟩

/-- Over a DVR $\mathcal{O}$, every nonzero ideal $I \ne \bot$ has finite quotient length. -/
theorem brumerSinnott_dvr_length_quot_ne_bot_lt_top {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {I : Ideal 𝒪} (hI : I ≠ ⊥) :
    Module.length 𝒪 (𝒪 ⧸ I) < ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨k, hk⟩ := ideal_eq_span_pow_irreducible hI hϖ
  have hImax : I = IsLocalRing.maximalIdeal 𝒪 ^ k := by
    rw [hk, (irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow]
  rw [(Submodule.quotEquivOfEq I _ hImax).length_eq,
    dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one]
  exact ENat.natCast_lt_top k

private theorem brumerSinnott_dvr_length_quot_bot_eq_top (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] :
    Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪)) = ⊤ := by
  by_contra hne
  let k : ℕ := ENat.toNat (Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪))) + 1
  have hle : Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k) ≤
      Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪)) :=
    Module.length_le_of_surjective (Submodule.factor bot_le) (Submodule.factor_surjective bot_le)
  rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one,
    ← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle
  omega

/-- Over a DVR $\mathcal{O}$, any finitely generated module annihilated by a nonzero ideal $I$
has finite $\mathcal{O}$-length. -/
theorem brumerSinnott_dvr_length_lt_top_of_ne_bot_le_annihilator {𝒪 M : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    {I : Ideal 𝒪} (hI : I ≠ ⊥) (hann : I ≤ Module.annihilator 𝒪 M) :
    Module.length 𝒪 M < ⊤ := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' 𝒪 M
  let comp (i : Fin n) : (𝒪 ⧸ I) →ₗ[𝒪] M :=
    Submodule.liftQ I (LinearMap.toSpanSingleton 𝒪 M (φ (Pi.single i 1))) fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact Module.mem_annihilator.mp (hann hr) _
  let ψ : (Fin n → (𝒪 ⧸ I)) →ₗ[𝒪] M := ∑ i : Fin n, (comp i).comp (LinearMap.proj i)
  have hψ : Function.Surjective ψ := fun x ↦ by
    obtain ⟨v, rfl⟩ := hφ x
    refine ⟨fun i ↦ Submodule.Quotient.mk (v i), ?_⟩
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : 𝒪) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      ψ (fun i ↦ Submodule.Quotient.mk (v i))
          = ∑ i : Fin n, v i • φ (Pi.single i 1) := by
            simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, comp,
              Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
      _ = φ (∑ i : Fin n, v i • Pi.single i 1) := by rw [map_sum]; simp only [map_smul]
      _ = φ v := by rw [← hv]
  exact lt_of_le_of_lt (Module.length_le_of_surjective ψ hψ)
    (brumerSinnott_length_fin_pi_lt_top (brumerSinnott_dvr_length_quot_ne_bot_lt_top hI) n)

/-- **DVR Fitting-to-Length Comparison**: over a DVR $\mathcal{O}$, if $I \le
\mathrm{Fitt}_0^{\mathcal{O}}(M)$ then $\mathrm{length}_{\mathcal{O}}(M) \le
\mathrm{length}_{\mathcal{O}}(\mathcal{O} / I)$, with strict finiteness
$\mathrm{length}_{\mathcal{O}}(M) < \infty$ whenever $I \ne \bot$. -/
theorem brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal {𝒪 M : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    {I : Ideal 𝒪} (hle : I ≤ TauCeti.fittingIdeal 𝒪 M 0) :
    Module.length 𝒪 M ≤ Module.length 𝒪 (𝒪 ⧸ I) ∧ (I ≠ ⊥ → Module.length 𝒪 M < ⊤) := by
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨by rw [brumerSinnott_dvr_length_quot_bot_eq_top 𝒪]; exact le_top, fun h ↦ absurd rfl h⟩
  · have hlt : Module.length 𝒪 M < ⊤ :=
      brumerSinnott_dvr_length_lt_top_of_ne_bot_le_annihilator hI
        (hle.trans TauCeti.fittingIdeal_zero_le_annihilator)
    rw [brumerSinnott_dvr_fittingIdeal_zero_eq_maximalIdeal_pow hlt,
      dvr_ideal_le_iff_length_quot_ge,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (ENat.toNat (Module.length 𝒪 M)),
      dvr_length_quot_maximalIdeal 𝒪, mul_one, ENat.natCast_toNat hlt.ne] at hle
    exact ⟨hle, fun _ ↦ hlt⟩

/-- **Unit-Modulus Vanishing Criterion**: if $\eta \in \mathcal{O}^\times$ and
$(\eta) \le \mathrm{Fitt}_0^{\mathcal{O}}(M)$, then $M = 0$. -/
theorem brumerSinnott_dvr_subsingleton_of_isUnit_le_fittingIdeal {𝒪 M : Type*} [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    {η : 𝒪} (hη : IsUnit η) (hle : Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 M 0) :
    Subsingleton M ∧ Module.length 𝒪 M = 0 ∧ Nat.card M = 1 := by
  have htop : TauCeti.fittingIdeal 𝒪 M 0 = ⊤ :=
    top_le_iff.mp ((Ideal.span_singleton_eq_top.mpr hη).symm.le.trans hle)
  have hsub : Subsingleton M := TauCeti.fittingIdeal_zero_eq_top_iff.mp htop
  exact ⟨hsub, Module.length_eq_zero_iff.mpr hsub, @Nat.card_unique M ⟨0⟩ hsub⟩

private theorem brumerSinnott_local_natCard_of_isFiniteLength {R M : Type*} [CommRing R]
    [IsLocalRing R] [Finite (R ⧸ IsLocalRing.maximalIdeal R)] [AddCommGroup M] [Module R M]
    (hfl : IsFiniteLength R M) :
    Finite M ∧
      Nat.card M =
        (Nat.card (R ⧸ IsLocalRing.maximalIdeal R)) ^ ENat.toNat (Module.length R M) := by
  induction hfl with
  | @of_subsingleton M₀ _ _ _ =>
    have hlen0 : Module.length R M₀ = 0 := Module.length_eq_zero_iff.mpr inferInstance
    let _ : Unique M₀ := uniqueOfSubsingleton (0 : M₀)
    exact ⟨inferInstance, by rw [Nat.card_unique, hlen0, ENat.toNat_zero, pow_zero]⟩
  | @of_simple_quotient M₀ _ _ N hsimp hflN ih =>
    obtain ⟨hfinN, hcardN⟩ := ih
    let _ : Finite N := hfinN
    obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have hI_eq : I = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hI_max
    subst hI_eq
    let _ : Finite (M₀ ⧸ N) := Finite.of_equiv (R ⧸ IsLocalRing.maximalIdeal R) e.symm.toEquiv
    let s : (M₀ ⧸ N) → M₀ := Function.surjInv (Submodule.mkQ_surjective N)
    have hs : ∀ q : M₀ ⧸ N, N.mkQ (s q) = q := Function.surjInv_eq (Submodule.mkQ_surjective N)
    let eProd : M₀ ≃ (M₀ ⧸ N) × N :=
      { toFun := fun x ↦ (N.mkQ x, ⟨x - s (N.mkQ x), (Submodule.Quotient.mk_eq_zero N).mp (by
          change N.mkQ (x - s (N.mkQ x)) = 0
          rw [map_sub, hs, sub_self])⟩)
        invFun := fun p ↦ s p.1 + p.2.1
        left_inv := fun x ↦ by simp
        right_inv := fun ⟨q, y⟩ ↦ by
          have hq : N.mkQ (s q + y.1) = q := by
            rw [map_add, hs, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr y.2,
              add_zero]
          refine Prod.ext hq (Subtype.ext ?_)
          change s q + y.1 - s (N.mkQ (s q + y.1)) = y.1
          rw [hq, add_sub_cancel_left] }
    have hlen_add : Module.length R M₀ = Module.length R N + 1 := by
      rw [Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
        N.mkQ_surjective (brumerSinnott_exact_subtype_mkQ N),
        Module.length_eq_one_iff.mpr hsimp]
    have hN_ne : Module.length R N ≠ ⊤ := Module.length_ne_top_iff.mpr hflN
    have htoNat : ENat.toNat (Module.length R M₀) = ENat.toNat (Module.length R N) + 1 := by
      conv_lhs =>
        rw [hlen_add, ← ENat.natCast_toNat hN_ne, ← Nat.cast_one, ← Nat.cast_add,
          ENat.toNat_natCast]
    refine ⟨Finite.of_equiv _ eProd.symm, ?_⟩
    rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_congr e.toEquiv, hcardN, htoNat, pow_succ']

/-- **Finite Cardinality and Divisibility Bound from a DVR Fitting Ideal**: over a DVR
$\mathcal{O}$ with finite residue field, if $\eta \ne 0$ and
$(\eta) \le \mathrm{Fitt}_0^{\mathcal{O}}(M)$, then `Finite M` holds with
`Nat.card M ∣ Nat.card (𝒪 ⧸ Ideal.span {η})` and
`Nat.card M ≤ Nat.card (𝒪 ⧸ Ideal.span {η})`. -/
theorem brumerSinnott_dvr_finite_and_natCard_dvd_of_span_le_fittingIdeal {𝒪 M : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    {η : 𝒪} (hη : η ≠ 0) (hle : Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 M 0) :
    Finite M ∧
      Module.length 𝒪 M < ⊤ ∧
      Nat.card M ∣ Nat.card (𝒪 ⧸ Ideal.span {η}) ∧
      Nat.card M ≤ Nat.card (𝒪 ⧸ Ideal.span {η}) := by
  have hI : Ideal.span {η} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hη
  obtain ⟨hlen_le, hlt⟩ := brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hle
  have hM_lt : Module.length 𝒪 M < ⊤ := hlt hI
  have hQ_lt : Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) < ⊤ :=
    brumerSinnott_dvr_length_quot_ne_bot_lt_top hI
  obtain ⟨hfinM, hcardM⟩ :=
    brumerSinnott_local_natCard_of_isFiniteLength (Module.length_ne_top_iff.mp hM_lt.ne)
  obtain ⟨_, hcardQ⟩ :=
    brumerSinnott_local_natCard_of_isFiniteLength (Module.length_ne_top_iff.mp hQ_lt.ne)
  have hnat_le : ENat.toNat (Module.length 𝒪 M) ≤
      ENat.toNat (Module.length 𝒪 (𝒪 ⧸ Ideal.span {η})) := by
    rw [← ENat.natCast_toNat hM_lt.ne, ← ENat.natCast_toNat hQ_lt.ne, ENat.natCast_le_natCast]
      at hlen_le
    exact hlen_le
  refine ⟨hfinM, hM_lt, ?_, ?_⟩
  · rw [hcardM, hcardQ]
    exact pow_dvd_pow _ hnat_le
  · rw [hcardM, hcardQ]
    exact Nat.pow_le_pow_right Nat.card_pos hnat_le

end DvrFittingCalculus

/-! ### 4. Equivariant Base Change to Isotypic Submodules -/

/-- Group representation $\rho_H : G \to^\times \mathrm{End}_{\mathcal{O}}(H)$ induced by a
`MonoidAlgebra 𝒪 G`-module structure on `H`. -/
@[expose]
def brumerSinnottRepOfGroupRingModule (G 𝒪 H : Type*) [CommGroup G] [CommRing 𝒪]
    [AddCommGroup H] [Module (MonoidAlgebra 𝒪 G) H] [Module 𝒪 H]
    [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) H] : G →* (H →ₗ[𝒪] H) where
  toFun g :=
    { toFun := fun x ↦ MonoidAlgebra.single g (1 : 𝒪) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul (MonoidAlgebra 𝒪 G) r x,
          ← algebraMap_smul (MonoidAlgebra 𝒪 G) r (MonoidAlgebra.single g (1 : 𝒪) • x),
          smul_smul, smul_smul, mul_comm] }
  map_one' := by
    ext x
    change MonoidAlgebra.single (1 : G) (1 : 𝒪) • x = x
    rw [← MonoidAlgebra.one_def, one_smul]
  map_mul' g₁ g₂ := by
    ext x
    change MonoidAlgebra.single (g₁ * g₂) (1 : 𝒪) • x =
      MonoidAlgebra.single g₁ (1 : 𝒪) • (MonoidAlgebra.single g₂ (1 : 𝒪) • x)
    rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul]

section EquivariantBaseChange

variable {G 𝒪 H : Type*} [CommGroup G] [Fintype G] [CommRing 𝒪]
  [AddCommGroup H] [Module (MonoidAlgebra 𝒪 G) H] [Module 𝒪 H]
  [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) H]

omit [Fintype G] in
/-- Pointwise evaluation of `brumerSinnottRepOfGroupRingModule`. -/
@[simp]
theorem brumerSinnott_repOfGroupRingModule_apply (g : G) (x : H) :
    brumerSinnottRepOfGroupRingModule G 𝒪 H g x = MonoidAlgebra.single g (1 : 𝒪) • x :=
  rfl

/-- Compatibility between `brumerSinnottCharIdempotent` and `unscaledCharSum`. -/
theorem brumerSinnott_charIdempotent_smul_eq (hG : IsUnit (Fintype.card G : 𝒪))
    (ψ : G →* 𝒪ˣ) (x : H) :
    brumerSinnottCharIdempotent hG ψ • x =
      ((hG.unit⁻¹ : 𝒪ˣ) : 𝒪) • unscaledCharSum (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ x := by
  dsimp only [brumerSinnottCharIdempotent]
  rw [show unscaledCharSum (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ x =
      (∑ g : G, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • brumerSinnottRepOfGroupRingModule G 𝒪 H g) x from rfl,
    smul_assoc, Finset.sum_smul, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [LinearMap.smul_apply, brumerSinnott_repOfGroupRingModule_apply,
    ← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Every `e_ψ • x` lies in `charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ`.
-/
theorem brumerSinnott_charIdempotent_smul_mem (hG : IsUnit (Fintype.card G : 𝒪))
    (ψ : G →* 𝒪ˣ) (x : H) :
    brumerSinnottCharIdempotent hG ψ • x ∈
      charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ := by
  rw [brumerSinnott_charIdempotent_smul_eq, ← map_smul]
  exact LinearMap.mem_range_self _ _

/-- On any $y \in H_\psi$, the character idempotent $e_\psi$ acts as the identity. -/
theorem brumerSinnott_charIdempotent_smul_of_mem [IsDomain 𝒪] (hG : IsUnit (Fintype.card G : 𝒪))
    (ψ : G →* 𝒪ˣ) {y : H}
    (hy : y ∈ charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ) :
    brumerSinnottCharIdempotent hG ψ • y = y := by
  rw [brumerSinnott_charIdempotent_smul_eq,
    ((unscaledCharSum_equivariant_and_sum_eq (brumerSinnottRepOfGroupRingModule G 𝒪 H)).2.1 hy).1,
    ← mul_smul, hG.val_inv_mul, one_smul]

/-- **Base-Change to Isotypic Component Isomorphism**:
for any $\mathcal{O}[G]$-module $H$, character $\psi : G \to^\times \mathcal{O}^\times$, and
$|G| \in \mathcal{O}^\times$, base change along $\psi_{\mathrm{alg}} : \mathcal{O}[G] \to
\mathcal{O}$ is canonically $\mathcal{O}$-linearly isomorphic to the $\psi$-isotypic submodule
$H_\psi = \mathrm{charIsotypicSubmodule}\ \rho_H\ \psi$. -/
@[expose]
def brumerSinnottBaseChangeEquivIsotypic [IsDomain 𝒪] (hG : IsUnit (Fintype.card G : 𝒪))
    (ψ : G →* 𝒪ˣ) :
    let _ : Algebra (MonoidAlgebra 𝒪 G) 𝒪 := (brumerSinnottCharAlgHom ψ).toRingHom.toAlgebra
    (𝒪 ⊗[MonoidAlgebra 𝒪 G] H) ≃ₗ[𝒪]
      charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ := by
  let _ : Algebra (MonoidAlgebra 𝒪 G) 𝒪 := (brumerSinnottCharAlgHom ψ).toRingHom.toAlgebra
  let ρ := brumerSinnottRepOfGroupRingModule G 𝒪 H
  let _ : Module (MonoidAlgebra 𝒪 G) (charIsotypicSubmodule ρ ψ) :=
    Module.compHom (charIsotypicSubmodule ρ ψ) (brumerSinnottCharAlgHom ψ).toRingHom
  let bil : 𝒪 →ₗ[MonoidAlgebra 𝒪 G] (H →ₗ[MonoidAlgebra 𝒪 G] charIsotypicSubmodule ρ ψ) :=
    { toFun := fun r ↦
        { toFun := fun x ↦
            ⟨r • (brumerSinnottCharIdempotent hG ψ • x),
              Submodule.smul_mem _ r (brumerSinnott_charIdempotent_smul_mem hG ψ x)⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext (by simp [smul_add])
          map_smul' := fun a x ↦ Subtype.ext (by
            change r • (brumerSinnottCharIdempotent hG ψ • (a • x)) =
              (brumerSinnottCharAlgHom ψ a) • (r • (brumerSinnottCharIdempotent hG ψ • x))
            rw [smul_smul, mul_comm, brumerSinnott_mul_charIdempotent, smul_assoc, smul_comm]) }
      map_add' := fun r₁ r₂ ↦ by
        ext x
        exact add_smul r₁ r₂ _
      map_smul' := fun a r ↦ by
        ext x
        change ((brumerSinnottCharAlgHom ψ a) * r) • (brumerSinnottCharIdempotent hG ψ • x) =
          (brumerSinnottCharAlgHom ψ a) • (r • (brumerSinnottCharIdempotent hG ψ • x))
        rw [mul_smul] }
  let fwdAdd : (𝒪 ⊗[MonoidAlgebra 𝒪 G] H) →+ charIsotypicSubmodule ρ ψ :=
    (TensorProduct.lift bil).toAddMonoidHom
  let fwd : (𝒪 ⊗[MonoidAlgebra 𝒪 G] H) →ₗ[𝒪] charIsotypicSubmodule ρ ψ :=
    { toFun := fwdAdd
      map_add' := fwdAdd.map_add
      map_smul' := fun s t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r x =>
          refine Subtype.ext ?_
          change (s * r) • (brumerSinnottCharIdempotent hG ψ • x) =
            s • (r • (brumerSinnottCharIdempotent hG ψ • x))
          rw [mul_smul]
        | add t₁ t₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let bwd : charIsotypicSubmodule ρ ψ →ₗ[𝒪] (𝒪 ⊗[MonoidAlgebra 𝒪 G] H) :=
    { toFun := fun y ↦ (1 : 𝒪) ⊗ₜ[MonoidAlgebra 𝒪 G] y.1
      map_add' := fun y₁ y₂ ↦ TensorProduct.tmul_add (1 : 𝒪) y₁.1 y₂.1
      map_smul' := fun r y ↦ by
        let R := MonoidAlgebra 𝒪 G
        change (1 : 𝒪) ⊗ₜ[R] (r • y.1) = r • ((1 : 𝒪) ⊗ₜ[R] y.1)
        rw [← algebraMap_smul R r y.1, ← TensorProduct.smul_tmul]
        change (brumerSinnottCharAlgHom ψ (algebraMap 𝒪 R r) * (1 : 𝒪)) ⊗ₜ[R] y.1 = _
        rw [(brumerSinnottCharAlgHom ψ).commutes r, mul_one, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, Algebra.algebraMap_self, RingHom.id_apply] }
  exact LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext
      intro y
      refine Subtype.ext ?_
      change (1 : 𝒪) • (brumerSinnottCharIdempotent hG ψ • y.1) = y.1
      rw [one_smul, brumerSinnott_charIdempotent_smul_of_mem hG ψ y.2])
    (by
      apply LinearMap.ext
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul r x =>
        let R := MonoidAlgebra 𝒪 G
        change (1 : 𝒪) ⊗ₜ[R] (r • (brumerSinnottCharIdempotent hG ψ • x)) = r ⊗ₜ[R] x
        rw [← algebraMap_smul R r, smul_smul, ← TensorProduct.smul_tmul]
        change (brumerSinnottCharAlgHom ψ
            (algebraMap 𝒪 R r * brumerSinnottCharIdempotent hG ψ) * (1 : 𝒪)) ⊗ₜ[R] x =
          r ⊗ₜ[R] x
        rw [map_mul, (brumerSinnottCharAlgHom ψ).commutes r,
          brumerSinnott_charAlgHom_charIdempotent_self, mul_one, mul_one,
          Algebra.algebraMap_self, RingHom.id_apply]
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂])

/-- Finite generation of the $\psi$-isotypic submodule $H_\psi$ over $\mathcal{O}$ when $H$ is
finitely generated over $\mathcal{O}[G]$ and $|G| \in \mathcal{O}^\times$. -/
theorem brumerSinnott_moduleFinite_isotypic [IsDomain 𝒪] [Module.Finite (MonoidAlgebra 𝒪 G) H]
    (hG : IsUnit (Fintype.card G : 𝒪)) (ψ : G →* 𝒪ˣ) :
    Module.Finite 𝒪 (charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ) := by
  let _ : Algebra (MonoidAlgebra 𝒪 G) 𝒪 := (brumerSinnottCharAlgHom ψ).toRingHom.toAlgebra
  exact Module.Finite.equiv (brumerSinnottBaseChangeEquivIsotypic (H := H) hG ψ)

/-- **Exact Equivariant-to-Character Fitting-Ideal Base Change**:
for every finitely generated $\mathcal{O}[G]$-module $H$, character
$\psi : G \to^\times \mathcal{O}^\times$, and $k \in \mathbb{N}$,
$\mathrm{Fitt}_k^{\mathcal{O}}(H_\psi) =
\psi_{\mathrm{alg}}(\mathrm{Fitt}_k^{\mathcal{O}[G]}(H))$. -/
theorem brumerSinnott_fittingIdeal_isotypic_eq_map [IsDomain 𝒪]
    [Module.Finite (MonoidAlgebra 𝒪 G) H]
    (hG : IsUnit (Fintype.card G : 𝒪)) (ψ : G →* 𝒪ˣ) (k : ℕ) :
    let _ : Module.Finite 𝒪
        (charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ) :=
      brumerSinnott_moduleFinite_isotypic hG ψ
    TauCeti.fittingIdeal 𝒪
        (charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ) k =
      (TauCeti.fittingIdeal (MonoidAlgebra 𝒪 G) H k).map
        (brumerSinnottCharAlgHom ψ).toRingHom := by
  dsimp only
  let _ : Algebra (MonoidAlgebra 𝒪 G) 𝒪 := (brumerSinnottCharAlgHom ψ).toRingHom.toAlgebra
  let _ : Module.Finite 𝒪
      (charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ) :=
    brumerSinnott_moduleFinite_isotypic hG ψ
  rw [← TauCeti.fittingIdeal_congr (brumerSinnottBaseChangeEquivIsotypic (H := H) hG ψ) k,
    TauCeti.fittingIdeal_baseChange]
  rfl

end EquivariantBaseChange

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
