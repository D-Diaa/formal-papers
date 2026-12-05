module

public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Characterization
public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Product
public import PaperLib.Probability.FreeProbability.Infinitesimal.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinitesimal Boolean Independence and Infinitesimal Boolean Cumulants

This module develops the algebraic and combinatorial theory of infinitesimal Boolean independence
and infinitesimal Boolean cumulants following Perales–Tseng (2021) and the upper-triangular
Toeplitz / dual-number framework of `PaperLib.Probability.FreeProbability.Infinitesimal.Basic`.

Given a unital algebra `A` over a commutative semiring `R` equipped with a pair of linear
functionals `(φ, φ')`, we formalize:

1. **Infinitesimal Boolean independence**: `IsInfinitesimalBooleanIndependent φ φ' I` for families
   of non-unital subalgebras and `IsInfinitesimalBooleanIndependentElements φ φ' a` for elements,
   together with functoriality (`mono`, `comp`, `map`, `comap`), subsingleton families, and
   low-order mixed-moment Leibniz formulas.
2. **Perales–Tseng upper-triangular Toeplitz equivalence**:
   `isInfinitesimalBooleanIndependent_iff_dualMatrix`, identifying infinitesimal Boolean
   independence of `I` for `(φ, φ')` with ordinary `IsBooleanIndependent` of
   `dualNonUnitalSubalgebra ∘ I` for `dualMatrixFunctional φ φ'` over `DualNumber R` (valid over
   any commutative semiring without normalization `φ 1 = 1`).
3. **Infinitesimal Boolean cumulants**: `infBooleanCumulant` and `infPartitionBooleanCumulant`,
   their dual-number bridge to `booleanCumulant (dualFunctionalPair φ φ')`, multilinearity and
   scaling, order-preserving reindexing invariance, the infinitesimal Boolean moment–cumulant
   formula and uniqueness, products as arguments (`infBooleanCumulant_fiberProd` and
   `infBooleanCumulant_mul_pair_eq_sum`), the mixed-cumulant characterization of infinitesimal
   Boolean independence, and additivity of infinitesimal Boolean cumulants.
4. **Non-vacuity and separation witnesses**: a non-commutative
   `DualNumber (Matrix (Fin 2) (Fin 2) ℚ)` witness separating infinitesimal Boolean independence
   from infinitesimal free independence with `φ' ≠ 0` and nonzero second-order
   `infBooleanCumulant`, and a `Polynomial ℚ` witness separating ordinary Boolean independence from
   infinitesimal Boolean independence.

## Main declarations

- `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependent` and
  `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependentElements`: infinitesimal Boolean
  independence for non-unital subalgebras and elements, with functoriality (`mono`, `comp`, `map`,
  `comap`) and subsingleton stability.
- `PaperLib.ProbabilityTheory.isInfinitesimalBooleanIndependent_iff_dualMatrix`: Perales–Tseng
  upper-triangular Toeplitz equivalence reducing infinitesimal Boolean independence to ordinary
  Boolean independence over `DualNumber R`.
- `PaperLib.ProbabilityTheory.infBooleanCumulant` and
  `PaperLib.ProbabilityTheory.infPartitionBooleanCumulant`:
  infinitesimal Boolean cumulants $\beta'_s$ and their Leibniz partition extension
  $\partial \beta_\pi$.
- `PaperLib.ProbabilityTheory.fst_booleanCumulant_dualFunctionalPair`,
  `PaperLib.ProbabilityTheory.snd_booleanCumulant_dualFunctionalPair`, and
  `PaperLib.ProbabilityTheory.snd_partitionBooleanCumulant_dualFunctionalPair`: dual-number bridge
  extracting ordinary and infinitesimal Boolean cumulants from `dualFunctionalPair φ φ'`.
- `PaperLib.ProbabilityTheory.apply'_prod_eq_sum_infPartitionBooleanCumulant` and
  `PaperLib.ProbabilityTheory.infBooleanCumulant_eq_of_forall_apply'_prod_eq_sum`: infinitesimal
  Boolean moment–cumulant formula and uniqueness.
- `PaperLib.ProbabilityTheory.infBooleanCumulant_fiberProd` and
  `PaperLib.ProbabilityTheory.infBooleanCumulant_mul_pair_eq_sum`: infinitesimal Boolean cumulants
  with products as arguments.
- `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependent.infBooleanCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.isInfinitesimalBooleanIndependent_iff_infBooleanCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependent.infBooleanCumulant_sum`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependent.infBooleanCumulant_add`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependentElements.infBooleanCumulant_sum`, and
  `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependentElements.infBooleanCumulant_add`:
  mixed-cumulant characterization and additivity.
- `exists_isInfinitesimalBooleanIndependent_and_not_isInfinitesimalFree` and
  `exists_isBooleanIndependent_and_not_isInfinitesimalBooleanIndependent` (in
  `PaperLib.ProbabilityTheory`): non-vacuity and separation witnesses.

## Source correspondence

- Perales, Tseng (2021), *On operator-valued infinitesimal Boolean and monotone independence*;
  Cébron, Gilliers, Tseng (2023), *Infinitesimal freeness and cumulants*, §2.5.
-/

public section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open Finset Function TauCeti

/-! ### Infinitesimal Boolean independence -/

section InfinitesimalBooleanSemiring

variable {R A A' ι κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring A'] [Algebra R A']

/-- A family of non-unital subalgebras `I : ι → NonUnitalSubalgebra R A` is *infinitesimally
Boolean independent* with respect to `(φ, φ')` if it is Boolean independent with respect to `φ` and,
for every nonempty alternating word `w = [(i₁, a₁), …, (iₙ, aₙ)]` with `aⱼ ∈ I iⱼ`,
`φ' (a₁ * ⋯ * aₙ)` satisfies the Boolean Leibniz factorization
`∑ k, φ a₁ * ⋯ * φ aₖ₋₁ * φ' aₖ * φ aₖ₊₁ * ⋯ * φ aₙ`. -/
def IsInfinitesimalBooleanIndependent (φ φ' : A →ₗ[R] R)
    (I : ι → NonUnitalSubalgebra R A) : Prop :=
  IsBooleanIndependent φ I ∧
    ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ x ∈ w, x.2 ∈ I x.1) →
        φ' (w.map Prod.snd).prod =
          ∑ k : Fin w.length,
            ((w.take k).map (φ ∘ Prod.snd)).prod * φ' w[k].2 *
              ((w.drop (k + 1)).map (φ ∘ Prod.snd)).prod

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependent`. -/
theorem isInfinitesimalBooleanIndependent_def (φ φ' : A →ₗ[R] R)
    (I : ι → NonUnitalSubalgebra R A) :
    IsInfinitesimalBooleanIndependent φ φ' I =
      (IsBooleanIndependent φ I ∧
        ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
          (∀ x ∈ w, x.2 ∈ I x.1) →
            φ' (w.map Prod.snd).prod =
              ∑ k : Fin w.length,
                ((w.take k).map (φ ∘ Prod.snd)).prod * φ' w[k].2 *
                  ((w.drop (k + 1)).map (φ ∘ Prod.snd)).prod) := by
  rfl

@[grind =]
theorem isInfinitesimalBooleanIndependent_iff {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} :
    IsInfinitesimalBooleanIndependent φ φ' I ↔
      IsBooleanIndependent φ I ∧
        ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
          (∀ x ∈ w, x.2 ∈ I x.1) →
            φ' (w.map Prod.snd).prod =
              ∑ k : Fin w.length,
                ((w.take k).map (φ ∘ Prod.snd)).prod * φ' w[k].2 *
                  ((w.drop (k + 1)).map (φ ∘ Prod.snd)).prod := by
  rfl

/-- Any family of non-unital subalgebras indexed by a subsingleton type is infinitesimally Boolean
independent. -/
theorem isInfinitesimalBooleanIndependent_of_subsingleton [Subsingleton ι]
    (φ φ' : A →ₗ[R] R) (I : ι → NonUnitalSubalgebra R A) :
    IsInfinitesimalBooleanIndependent φ φ' I := by
  refine ⟨isBooleanIndependent_of_subsingleton φ I, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, w⟩⟩) hne halt _
  · exact (hne rfl).elim
  · simp
  · simp only [List.map_cons, List.isChain_cons_cons] at halt
    exact (halt.1 (Subsingleton.elim _ _)).elim

private lemma map_list_prod_nonempty (f : A →ₙₐ[R] A') :
    ∀ {l : List A}, l ≠ [] → f l.prod = (l.map f).prod
  | [], h => (h rfl).elim
  | [x], _ => by simp
  | x :: y :: xs, _ => by
    rw [List.prod_cons, map_mul, map_list_prod_nonempty f (List.cons_ne_nil y xs)]
    simp only [List.map_cons, List.prod_cons]

namespace IsInfinitesimalBooleanIndependent

variable {φ φ' : A →ₗ[R] R} {I J : ι → NonUnitalSubalgebra R A}

/-- Infinitesimally Boolean independent subalgebras are Boolean independent with respect to `φ`. -/
theorem isBooleanIndependent (h : IsInfinitesimalBooleanIndependent φ φ' I) :
    IsBooleanIndependent φ I :=
  h.1

/-- Evaluation of `φ'` on a nonempty alternating word in an infinitesimally Boolean independent
family of non-unital subalgebras. -/
theorem apply'_prod (h : IsInfinitesimalBooleanIndependent φ φ' I) {w : List (ι × A)}
    (hne : w ≠ []) (halt : (w.map Prod.fst).IsChain (· ≠ ·)) (hw : ∀ x ∈ w, x.2 ∈ I x.1) :
    φ' (w.map Prod.snd).prod =
      ∑ k : Fin w.length,
        ((w.take k).map (φ ∘ Prod.snd)).prod * φ' w[k].2 *
          ((w.drop (k + 1)).map (φ ∘ Prod.snd)).prod :=
  h.2 w hne halt hw

/-- Infinitesimal Boolean independence passes to smaller non-unital subalgebras. -/
theorem mono (h : IsInfinitesimalBooleanIndependent φ φ' I) (hJI : ∀ i, J i ≤ I i) :
    IsInfinitesimalBooleanIndependent φ φ' J :=
  ⟨h.1.mono hJI, fun w hne halt hw ↦ h.2 w hne halt fun x hx ↦ hJI x.1 (hw x hx)⟩

/-- Infinitesimal Boolean independence passes to subfamilies along an injective reindexing. -/
theorem comp (h : IsInfinitesimalBooleanIndependent φ φ' I) {e : κ → ι} (he : Injective e) :
    IsInfinitesimalBooleanIndependent φ φ' (I ∘ e) := by
  refine ⟨h.1.comp he, fun w hne halt hw ↦ ?_⟩
  let w' : List (ι × A) := w.map (Prod.map e id)
  have hlen : w'.length = w.length := List.length_map _
  have hz := h.2 w' (by simpa [w'] using hne)
    (by simpa [w', List.map_map, List.isChain_map, he.ne_iff] using halt)
    (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hw y hy)
  have hsnd : w'.map Prod.snd = w.map Prod.snd := by
    simp [w', List.map_map, Function.comp_def]
  rw [hsnd] at hz
  rw [hz]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
  have htake : (w'.take k).map (φ ∘ Prod.snd) = (w.take k).map (φ ∘ Prod.snd) := by
    rw [← List.map_map, List.map_take, hsnd, ← List.map_take, List.map_map]
  have hdrop : (w'.drop (k + 1)).map (φ ∘ Prod.snd) = (w.drop (k + 1)).map (φ ∘ Prod.snd) := by
    rw [← List.map_map, List.map_drop, hsnd, ← List.map_drop, List.map_map]
  have hget : w'[k].2 = w[k.1].2 := by simp [w']
  simp only [htake, hdrop, hget, finCongr_apply, Fin.val_cast]
  rfl

/-- Infinitesimal Boolean independence is transported along a non-unital algebra homomorphism
intertwining both functionals. -/
theorem map (h : IsInfinitesimalBooleanIndependent φ φ' I) (f : A →ₙₐ[R] A')
    {ψ ψ' : A' →ₗ[R] R} (hf : ψ.comp (LinearMap.ofClass f) = φ)
    (hf' : ψ'.comp (LinearMap.ofClass f) = φ') :
    IsInfinitesimalBooleanIndependent ψ ψ' fun i ↦ (I i).map f := by
  refine ⟨h.1.map f hf, fun w hne halt hw ↦ ?_⟩
  choose g hgI hgf using fun x (hx : x ∈ w) ↦ NonUnitalSubalgebra.mem_map.1 (hw x hx)
  have hψ (a : A) : ψ (f a) = φ a := by simpa using LinearMap.congr_fun hf a
  have hψ' (a : A) : ψ' (f a) = φ' a := by simpa using LinearMap.congr_fun hf' a
  let w' : List (ι × A) := w.pmap (fun x hx ↦ (x.1, g x hx)) fun _ hx ↦ hx
  have hlen : w'.length = w.length := List.length_pmap
  have hsnd : (w'.map Prod.snd).map f = w.map Prod.snd := by simp [w', List.map_pmap, hgf]
  have hfst : w'.map Prod.fst = w.map Prod.fst := by simp [w', List.map_pmap]
  have hw'ne : w'.map Prod.snd ≠ [] := by simpa [w'] using hne
  have hz := h.2 w' (by simpa [w'] using hne) (hfst ▸ halt) fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hy
    exact hgI x hx
  rw [← hsnd, ← map_list_prod_nonempty f hw'ne, hψ', hz]
  have hφeq : w'.map (φ ∘ Prod.snd) = w.map (ψ ∘ Prod.snd) := by
    calc
      w'.map (φ ∘ Prod.snd) = (w'.map Prod.snd).map φ := List.map_map.symm
      _ = (w'.map Prod.snd).map (ψ ∘ f) := List.map_congr_left fun a _ ↦ (hψ a).symm
      _ = ((w'.map Prod.snd).map f).map ψ := List.map_map.symm
      _ = w.map (ψ ∘ Prod.snd) := by rw [hsnd, List.map_map]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
  have hk : k.1 < w.length := hlen ▸ k.2
  have hk_get : f w'[k].2 = w[k.1].2 := by
    simpa [w'] using hgf w[k.1] (List.getElem_mem hk)
  have htake : (w'.take k).map (φ ∘ Prod.snd) = (w.take k).map (ψ ∘ Prod.snd) := by
    rw [List.map_take, hφeq, List.map_take]
  have hdrop : (w'.drop (k + 1)).map (φ ∘ Prod.snd) = (w.drop (k + 1)).map (ψ ∘ Prod.snd) := by
    rw [List.map_drop, hφeq, List.map_drop]
  simp only [htake, hdrop, ← hψ', hk_get, finCongr_apply, Fin.val_cast]
  rfl

/-- Pulling back an infinitesimally Boolean independent family and both functionals along a
non-unital algebra homomorphism preserves infinitesimal Boolean independence. -/
theorem comap {ψ ψ' : A' →ₗ[R] R} {I' : ι → NonUnitalSubalgebra R A'}
    (h : IsInfinitesimalBooleanIndependent ψ ψ' I') (f : A →ₙₐ[R] A') :
    IsInfinitesimalBooleanIndependent (ψ.comp (LinearMap.ofClass f))
      (ψ'.comp (LinearMap.ofClass f)) fun i ↦ (I' i).comap f := by
  refine ⟨h.1.comap f, fun w hne halt hw ↦ ?_⟩
  let w' : List (ι × A') := w.map (Prod.map id f)
  have hlen : w'.length = w.length := List.length_map _
  have hwne : w.map Prod.snd ≠ [] := by simpa using hne
  have hz := h.2 w' (by simpa [w'] using hne)
    (by simpa [w', List.map_map, Function.comp_def] using halt)
    (by
      simp only [w', List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hw x hx)
  have hsnd_list : w'.map Prod.snd = (w.map Prod.snd).map f := by
    simp [w', List.map_map, Function.comp_def]
  have hsnd : (w'.map Prod.snd).prod = f (w.map Prod.snd).prod := by
    rw [hsnd_list, map_list_prod_nonempty f hwne]
  have hφeq : w'.map (ψ ∘ Prod.snd) = w.map ((ψ.comp (LinearMap.ofClass f)) ∘ Prod.snd) := by
    simp [w', List.map_map, Function.comp_def]
  change ψ' (f (w.map Prod.snd).prod) = _
  rw [← hsnd, hz]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
  have htake : (w'.take k).map (ψ ∘ Prod.snd) =
      (w.take k).map ((ψ.comp (LinearMap.ofClass f)) ∘ Prod.snd) := by
    rw [List.map_take, hφeq, List.map_take]
  have hdrop : (w'.drop (k + 1)).map (ψ ∘ Prod.snd) =
      (w.drop (k + 1)).map ((ψ.comp (LinearMap.ofClass f)) ∘ Prod.snd) := by
    rw [List.map_drop, hφeq, List.map_drop]
  have hget : w'[k].2 = f w[k.1].2 := by simp [w']
  simp only [htake, hdrop, hget, finCongr_apply, Fin.val_cast]
  rfl

/-- Order-two mixed-moment Leibniz rule for infinitesimally Boolean independent non-unital
subalgebras: for `i ≠ j`, `a ∈ I i`, and `b ∈ I j`, `φ' (a * b) = φ' a * φ b + φ a * φ' b`. -/
theorem apply'_mul_of_ne (h : IsInfinitesimalBooleanIndependent φ φ' I) {i j : ι} (hij : i ≠ j)
    {a b : A} (ha : a ∈ I i) (hb : b ∈ I j) :
    φ' (a * b) = φ' a * φ b + φ a * φ' b := by
  have hz := h.2 [(i, a), (j, b)] (by simp) (by simpa using hij) (by simp [ha, hb])
  simpa [Fin.sum_univ_two] using hz

/-- Alternating order-three mixed-moment Leibniz rule for infinitesimally Boolean independent
non-unital subalgebras: for `i ≠ j`, `j ≠ k`, `a ∈ I i`, `b ∈ I j`, and `c ∈ I k`,
`φ' (a * b * c) = φ' a * φ b * φ c + φ a * φ' b * φ c + φ a * φ b * φ' c`. -/
theorem apply'_mul_mul_of_ne (h : IsInfinitesimalBooleanIndependent φ φ' I) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) {a b c : A} (ha : a ∈ I i) (hb : b ∈ I j) (hc : c ∈ I k) :
    φ' (a * b * c) = φ' a * φ b * φ c + φ a * φ' b * φ c + φ a * φ b * φ' c := by
  have hz := h.2 [(i, a), (j, b), (k, c)] (by simp) (by simp [hij, hjk]) (by simp [ha, hb, hc])
  simpa [Fin.sum_univ_three, mul_assoc] using hz

end IsInfinitesimalBooleanIndependent

/-- Elements `a : ι → A` are *infinitesimally Boolean independent* with respect to `(φ, φ')` if
the non-unital subalgebras `NonUnitalAlgebra.adjoin R {a i}` they generate are infinitesimally
Boolean independent. -/
def IsInfinitesimalBooleanIndependentElements (φ φ' : A →ₗ[R] R) (a : ι → A) : Prop :=
  IsInfinitesimalBooleanIndependent φ φ' fun i ↦ NonUnitalAlgebra.adjoin R {a i}

/-- Definitional unfolding of
`PaperLib.ProbabilityTheory.IsInfinitesimalBooleanIndependentElements`. -/
theorem isInfinitesimalBooleanIndependentElements_def (φ φ' : A →ₗ[R] R) (a : ι → A) :
    IsInfinitesimalBooleanIndependentElements φ φ' a =
      IsInfinitesimalBooleanIndependent φ φ' fun i ↦ NonUnitalAlgebra.adjoin R {a i} := by
  rfl

@[simp, grind =]
theorem isInfinitesimalBooleanIndependentElements_iff {φ φ' : A →ₗ[R] R} {a : ι → A} :
    IsInfinitesimalBooleanIndependentElements φ φ' a ↔
      IsInfinitesimalBooleanIndependent φ φ' fun i ↦ NonUnitalAlgebra.adjoin R {a i} := by
  rfl

/-- Any family of elements indexed by a subsingleton type is infinitesimally Boolean
independent. -/
theorem isInfinitesimalBooleanIndependentElements_of_subsingleton [Subsingleton ι]
    (φ φ' : A →ₗ[R] R) (a : ι → A) : IsInfinitesimalBooleanIndependentElements φ φ' a :=
  isInfinitesimalBooleanIndependent_of_subsingleton φ φ' _

namespace IsInfinitesimalBooleanIndependentElements

variable {φ φ' : A →ₗ[R] R} {a : ι → A}

/-- Infinitesimally Boolean independent elements are Boolean independent with respect to `φ`. -/
theorem isBooleanIndependentElements (h : IsInfinitesimalBooleanIndependentElements φ φ' a) :
    IsBooleanIndependentElements φ a :=
  isBooleanIndependentElements_iff.mpr h.isBooleanIndependent

/-- Infinitesimal Boolean independence of elements passes to subfamilies along an injective
reindexing. -/
theorem comp (h : IsInfinitesimalBooleanIndependentElements φ φ' a) {e : κ → ι}
    (he : Injective e) : IsInfinitesimalBooleanIndependentElements φ φ' (a ∘ e) :=
  IsInfinitesimalBooleanIndependent.comp h he

/-- A non-unital algebra homomorphism intertwining `(φ, φ')` and `(ψ, ψ')` sends infinitesimally
Boolean independent elements to infinitesimally Boolean independent elements. -/
theorem map (h : IsInfinitesimalBooleanIndependentElements φ φ' a) (f : A →ₙₐ[R] A')
    {ψ ψ' : A' →ₗ[R] R} (hf : ψ.comp (LinearMap.ofClass f) = φ)
    (hf' : ψ'.comp (LinearMap.ofClass f) = φ') :
    IsInfinitesimalBooleanIndependentElements ψ ψ' (f ∘ a) := by
  simpa only [isInfinitesimalBooleanIndependentElements_iff, Function.comp_apply,
    NonUnitalAlgHom.map_adjoin_singleton] using
    IsInfinitesimalBooleanIndependent.map h f hf hf'

/-- Two distinct infinitesimally Boolean independent elements satisfy
`φ' (a i * a j) = φ' (a i) * φ (a j) + φ (a i) * φ' (a j)`. -/
theorem apply'_mul_of_ne (h : IsInfinitesimalBooleanIndependentElements φ φ' a) {i j : ι}
    (hij : i ≠ j) :
    φ' (a i * a j) = φ' (a i) * φ (a j) + φ (a i) * φ' (a j) :=
  IsInfinitesimalBooleanIndependent.apply'_mul_of_ne h hij
    (NonUnitalAlgebra.self_mem_adjoin_singleton R _)
    (NonUnitalAlgebra.self_mem_adjoin_singleton R _)

end IsInfinitesimalBooleanIndependentElements

end InfinitesimalBooleanSemiring

/-! ### Perales–Tseng upper-triangular Toeplitz equivalence -/

section DualMatrixBridge

open scoped PaperLib.ProbabilityTheory.DualToeplitz

private theorem snd_list_prod_dualNumber {S : Type*} [Semiring S] (l : List (DualNumber S)) :
    l.prod.snd =
      ∑ k : Fin l.length,
        ((l.take k).map TrivSqZeroExt.fst).prod * l[k].snd *
          ((l.drop (k + 1)).map TrivSqZeroExt.fst).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, DualNumber.snd_mul, ih, TrivSqZeroExt.fst_list_prod, mul_sum, add_comm]
    have hsucc :
        (∑ k : Fin (xs.length + 1),
          (((x :: xs).take k).map TrivSqZeroExt.fst).prod * (x :: xs)[k].snd *
            (((x :: xs).drop (k + 1)).map TrivSqZeroExt.fst).prod) =
        x.snd * (xs.map TrivSqZeroExt.fst).prod +
          ∑ k : Fin xs.length,
            x.fst * (((xs.take k).map TrivSqZeroExt.fst).prod * xs[k].snd *
              ((xs.drop (k + 1)).map TrivSqZeroExt.fst).prod) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · refine sum_congr rfl fun k _ ↦ ?_
        simp [mul_assoc]
    exact hsucc.symm

private theorem map_fst_replace_at {A ι : Type*} {w : List (ι × A)} (k : Fin w.length) (c : A) :
    (w.take k ++ (w[k].1, c) :: w.drop (k + 1)).map Prod.fst = w.map Prod.fst := by
  have hsplit : w.take k ++ w[k.1] :: w.drop (k + 1) = w := by
    rw [← List.drop_eq_getElem_cons k.2, List.take_append_drop]
  calc
    (w.take k ++ (w[k].1, c) :: w.drop (k + 1)).map Prod.fst
      = (w.take k ++ w[k.1] :: w.drop (k + 1)).map Prod.fst := by
          simp only [List.map_append, List.map_cons]
          rfl
    _ = w.map Prod.fst := by rw [hsplit]

variable {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

private theorem apply_snd_list_prod_of_isBooleanIndependent {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsBooleanIndependent φ I)
    {W : List (ι × DualNumber A)} (halt : (W.map Prod.fst).IsChain (· ≠ ·))
    (hW : ∀ x ∈ W, x.2.fst ∈ I x.1 ∧ x.2.snd ∈ I x.1) :
    φ (W.map Prod.snd).prod.snd =
      ∑ k : Fin W.length,
        ((W.take k).map fun x ↦ φ x.2.fst).prod * φ W[k].2.snd *
          ((W.drop (k + 1)).map fun x ↦ φ x.2.fst).prod := by
  let w : List (ι × A) := W.map (Prod.map id TrivSqZeroExt.fst)
  have hlen : (W.map Prod.snd).length = W.length := List.length_map _
  have hlen_w : w.length = W.length := List.length_map _
  have hfst_list : (W.map Prod.snd).map TrivSqZeroExt.fst = w.map Prod.snd := by
    simp [w, List.map_map, Function.comp_def]
  have hw_alt : (w.map Prod.fst).IsChain (· ≠ ·) := by
    simpa [w, List.map_map, Function.comp_def] using halt
  have hw_mem : ∀ x ∈ w, x.2 ∈ I x.1 := by
    simp only [w, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    exact (hW y hy).1
  rw [snd_list_prod_dualNumber (W.map Prod.snd), map_sum]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
  let k' : Fin W.length := finCongr hlen k
  let kw : Fin w.length := finCongr hlen_w.symm k'
  have htake : ((W.map Prod.snd).take k).map TrivSqZeroExt.fst = (w.take kw).map Prod.snd := by
    rw [List.map_take, hfst_list, List.map_take]; rfl
  have hdrop : ((W.map Prod.snd).drop (k + 1)).map TrivSqZeroExt.fst =
      (w.drop (kw + 1)).map Prod.snd := by
    rw [List.map_drop, hfst_list, List.map_drop]; rfl
  have hget_snd : (W.map Prod.snd)[k].snd = W[k'].2.snd := by simp [k']
  have hget_lbl : w[kw].1 = W[k'].1 := by simp [w, kw]
  let wc : List (ι × A) := w.take kw ++ (w[kw].1, W[k'].2.snd) :: w.drop (kw + 1)
  have hwc := (isBooleanIndependent_iff.mp h) wc (by simp [wc])
    (by rw [map_fst_replace_at kw W[k'].2.snd]; exact hw_alt)
    (fun y hy ↦ by
      simp only [wc, List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | hy
      · exact hw_mem y (List.mem_of_mem_take hy)
      · rw [hget_lbl]; exact (hW W[k'] (List.getElem_mem k'.2)).2
      · exact hw_mem y (List.mem_of_mem_drop hy))
  have htake_φ : (w.take kw).map (fun x ↦ φ x.2) = (W.take k').map (fun x ↦ φ x.2.fst) := by
    rw [List.map_take, List.map_take]
    simp [w, List.map_map, Function.comp_def, kw]
  have hdrop_φ : (w.drop (kw + 1)).map (fun x ↦ φ x.2) =
      (W.drop (k' + 1)).map (fun x ↦ φ x.2.fst) := by
    rw [List.map_drop, List.map_drop]
    simp [w, List.map_map, Function.comp_def, kw]
  rw [htake, hdrop, hget_snd]
  simpa [wc, List.map_append, List.prod_append, mul_assoc, htake_φ, hdrop_φ, k'] using hwc

private theorem dualMatrix_of_isInfinitesimalBooleanIndependent {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsInfinitesimalBooleanIndependent φ φ' I) :
    IsBooleanIndependent (dualMatrixFunctional φ φ') fun i ↦ dualNonUnitalSubalgebra (I i) := by
  rw [isBooleanIndependent_iff]
  intro W hne halt hW
  have hW' : ∀ x ∈ W, x.2.fst ∈ I x.1 ∧ x.2.snd ∈ I x.1 :=
    fun x hx ↦ mem_dualNonUnitalSubalgebra.mp (hW x hx)
  let w : List (ι × A) := W.map (Prod.map id TrivSqZeroExt.fst)
  have hlen_w : w.length = W.length := List.length_map _
  have hw_ne : w ≠ [] := by simpa [w] using hne
  have hw_alt : (w.map Prod.fst).IsChain (· ≠ ·) := by
    simpa [w, List.map_map, Function.comp_def] using halt
  have hw_mem : ∀ x ∈ w, x.2 ∈ I x.1 := by
    simp only [w, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    exact (hW' y hy).1
  have hfst_list : (W.map Prod.snd).map TrivSqZeroExt.fst = w.map Prod.snd := by
    simp [w, List.map_map, Function.comp_def]
  have hfst_prod : (W.map Prod.snd).prod.fst = (w.map Prod.snd).prod := by
    rw [TrivSqZeroExt.fst_list_prod, hfst_list]
  let L : List (DualNumber R) := W.map fun x ↦ dualMatrixFunctional φ φ' x.2
  have hL_fst : L.map TrivSqZeroExt.fst = W.map (fun x ↦ φ x.2.fst) := by
    simp [L, List.map_map, Function.comp_def]
  have hw_φ : w.map (φ ∘ Prod.snd) = W.map (fun x ↦ φ x.2.fst) := by
    simp [w, List.map_map, Function.comp_def]
  ext
  · rw [fst_dualMatrixFunctional, hfst_prod, TrivSqZeroExt.fst_list_prod, hL_fst, ← hw_φ]
    exact (isBooleanIndependent_iff.mp h.1) w hw_ne hw_alt hw_mem
  · rw [snd_dualMatrixFunctional, hfst_prod, h.2 w hw_ne hw_alt hw_mem,
      apply_snd_list_prod_of_isBooleanIndependent h.1 halt hW', snd_list_prod_dualNumber L]
    have hlen_L : L.length = W.length := List.length_map _
    have hfirst :
        (∑ k : Fin w.length,
          ((w.take k).map (φ ∘ Prod.snd)).prod * φ' w[k].2 *
            ((w.drop (k + 1)).map (φ ∘ Prod.snd)).prod) =
        ∑ k : Fin W.length,
          ((W.take k).map fun x ↦ φ x.2.fst).prod * φ' W[k].2.fst *
            ((W.drop (k + 1)).map fun x ↦ φ x.2.fst).prod := by
      refine Fintype.sum_equiv (finCongr hlen_w) _ _ fun k ↦ ?_
      have htake : (w.take k).map (φ ∘ Prod.snd) = (W.take k).map fun x ↦ φ x.2.fst := by
        rw [List.map_take, hw_φ, List.map_take]
      have hdrop : (w.drop (k + 1)).map (φ ∘ Prod.snd) =
          (W.drop (k + 1)).map fun x ↦ φ x.2.fst := by
        rw [List.map_drop, hw_φ, List.map_drop]
      have hget : w[k].2 = W[finCongr hlen_w k].2.fst := by simp [w]
      simp only [htake, hdrop, hget, finCongr_apply, Fin.val_cast]
    rw [hfirst, ← sum_add_distrib]
    refine (Fintype.sum_equiv (finCongr hlen_L) _ _ fun k ↦ ?_).symm
    let k' : Fin W.length := finCongr hlen_L k
    have htake : (L.take k).map TrivSqZeroExt.fst = (W.take k').map fun x ↦ φ x.2.fst := by
      rw [List.map_take, hL_fst, List.map_take]; rfl
    have hdrop : (L.drop (k + 1)).map TrivSqZeroExt.fst =
        (W.drop (k' + 1)).map fun x ↦ φ x.2.fst := by
      rw [List.map_drop, hL_fst, List.map_drop]; rfl
    have hLk : L[k].snd = φ' W[k'].2.fst + φ W[k'].2.snd := by simp [L, k']
    simp only [htake, hdrop, hLk, mul_add, add_mul, k']

private theorem isInfinitesimalBooleanIndependent_of_dualMatrix {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A}
    (H : IsBooleanIndependent (dualMatrixFunctional φ φ') fun i ↦ dualNonUnitalSubalgebra (I i)) :
    IsInfinitesimalBooleanIndependent φ φ' I := by
  have hlifted : ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ x ∈ w, x.2 ∈ I x.1) →
      φ (w.map Prod.snd).prod = (w.map fun x ↦ φ x.2).prod ∧
        φ' (w.map Prod.snd).prod =
          ∑ k : Fin w.length,
            ((w.take k).map (φ ∘ Prod.snd)).prod * φ' w[k].2 *
              ((w.drop (k + 1)).map (φ ∘ Prod.snd)).prod := by
    intro w hne halt hw
    let W : List (ι × DualNumber A) := w.map (Prod.map id TrivSqZeroExt.inl)
    have hH := (isBooleanIndependent_iff.mp H) W (by simpa [W] using hne)
      (by simpa [W, List.map_map, Function.comp_def] using halt)
      (by
        simp only [W, List.mem_map]
        rintro _ ⟨x, hx, rfl⟩
        exact inl_mem_dualNonUnitalSubalgebra.mpr (hw x hx))
    have hprod_inl : (W.map Prod.snd).prod = TrivSqZeroExt.inl (w.map Prod.snd).prod := by
      have hmap : W.map Prod.snd = (w.map Prod.snd).map (TrivSqZeroExt.inlHom A A) := by
        simp [W, List.map_map, Function.comp_def]
      rw [hmap, ← map_list_prod]
      rfl
    let L : List (DualNumber R) := W.map fun x ↦ dualMatrixFunctional φ φ' x.2
    have hL_eq : L = w.map fun x ↦ dualFunctionalPair φ φ' x.2 := by
      simp [L, W, List.map_map, Function.comp_def]
    have hL_fst : L.map TrivSqZeroExt.fst = w.map (φ ∘ Prod.snd) := by
      simp [hL_eq, List.map_map, Function.comp_def]
    have hlen_L : L.length = w.length := by simp [hL_eq]
    rw [hprod_inl, dualMatrixFunctional_inl] at hH
    refine ⟨?_, ?_⟩
    · have h1 := congrArg TrivSqZeroExt.fst hH
      rw [fst_dualFunctionalPair, TrivSqZeroExt.fst_list_prod, hL_fst] at h1
      exact h1
    · have h2 := congrArg TrivSqZeroExt.snd hH
      rw [snd_dualFunctionalPair, snd_list_prod_dualNumber L] at h2
      rw [h2]
      refine Fintype.sum_equiv (finCongr hlen_L) _ _ fun k ↦ ?_
      let k' : Fin w.length := finCongr hlen_L k
      have htake : (L.take k).map TrivSqZeroExt.fst = (w.take k').map (φ ∘ Prod.snd) := by
        rw [List.map_take, hL_fst, List.map_take]; rfl
      have hdrop : (L.drop (k + 1)).map TrivSqZeroExt.fst =
          (w.drop (k' + 1)).map (φ ∘ Prod.snd) := by
        rw [List.map_drop, hL_fst, List.map_drop]; rfl
      have hLk : L[k].snd = φ' w[k'].2 := by
        have : L[k] = dualFunctionalPair φ φ' w[k'].2 := by
          simp [hL_eq, k']
        rw [this, snd_dualFunctionalPair]
      simp only [htake, hdrop, hLk, k']
  exact ⟨isBooleanIndependent_iff.mpr fun w hne halt hw ↦ (hlifted w hne halt hw).1,
    fun w hne halt hw ↦ (hlifted w hne halt hw).2⟩

/-- **Perales–Tseng upper-triangular Toeplitz characterization of infinitesimal Boolean
independence.** Over any commutative semiring `R` (without requiring normalization `φ 1 = 1`),
a family of non-unital subalgebras `I : ι → NonUnitalSubalgebra R A` is infinitesimally Boolean
independent for `(φ, φ')` if and only if the lifted non-unital subalgebras
`dualNonUnitalSubalgebra (I i)` are Boolean independent over `DualNumber R` with respect to
`dualMatrixFunctional φ φ'`. -/
theorem isInfinitesimalBooleanIndependent_iff_dualMatrix {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} :
    IsInfinitesimalBooleanIndependent φ φ' I ↔
      IsBooleanIndependent (dualMatrixFunctional φ φ')
        fun i ↦ dualNonUnitalSubalgebra (I i) :=
  ⟨dualMatrix_of_isInfinitesimalBooleanIndependent,
    isInfinitesimalBooleanIndependent_of_dualMatrix⟩

end DualMatrixBridge

/-! ### Infinitesimal Boolean cumulants and dual-number bridge -/

section InfBooleanCumulant

private theorem fst_prod_dualNumber {ι R : Type*} [CommSemiring R] (t : Finset ι)
    (f : ι → DualNumber R) : (∏ i ∈ t, f i).fst = ∏ i ∈ t, (f i).fst := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [prod_insert ha, ih]

private theorem snd_prod_dualNumber {ι R : Type*} [DecidableEq ι] [CommSemiring R] (t : Finset ι)
    (f : ι → DualNumber R) :
    (∏ i ∈ t, f i).snd = ∑ i ∈ t, (f i).snd * ∏ j ∈ t.erase i, (f j).fst := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, DualNumber.snd_mul, ih, fst_prod_dualNumber, sum_insert ha,
      erase_insert ha, mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [erase_insert_of_ne hia, prod_insert (fun h ↦ ha (erase_subset i s h)), mul_left_comm]

private def dualPair {R A : Type*} [AddZeroClass R] (φ φ' : A → R) (a : A) : DualNumber R :=
  TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (φ' a)

private lemma fst_dualPair {R A : Type*} [AddZeroClass R] (φ φ' : A → R) (a : A) :
    (dualPair φ φ' a).fst = φ a := by
  simp [dualPair]

private lemma snd_dualPair {R A : Type*} [AddZeroClass R] (φ φ' : A → R) (a : A) :
    (dualPair φ φ' a).snd = φ' a := by
  simp [dualPair]

private lemma neg_one_pow_dualNumber {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : DualNumber R) ^ n = TrivSqZeroExt.inl ((-1 : R) ^ n) := by
  have h1 : (-1 : DualNumber R) = TrivSqZeroExt.inlHom R R (-1) := by ext <;> simp
  rw [h1, ← map_pow]
  rfl

variable {R A α : Type*} [CommRing R] [Monoid A] [LinearOrder α] {s : Finset α}

/-- The *infinitesimal Boolean cumulant* $\beta'_s(a)$ of a word `a : α → A` along a finite
linearly ordered set of positions `s : Finset α`, defined by explicit Möbius inversion of the
infinitesimal block moments over interval partitions:
`∑ π : Finpartition s with π.IsIntervalPartition, (-1 : R) ^ (#π.parts - 1) *`
`(∑ V ∈ π.parts, φ' (V.sort.map a).prod * ∏ B ∈ π.parts.erase V, φ (B.sort.map a).prod)`
for nonempty `s`, and `0` for `s = ∅`. -/
def infBooleanCumulant (φ φ' : A → R) (a : α → A) (s : Finset α) : R :=
  if s.Nonempty then
    ∑ π : Finpartition s with π.IsIntervalPartition,
      (-1 : R) ^ (#π.parts - 1) *
        (∑ V ∈ π.parts,
          φ' (V.sort.map a).prod * ∏ B ∈ π.parts.erase V, φ (B.sort.map a).prod)
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infBooleanCumulant`. -/
theorem infBooleanCumulant_def (φ φ' : A → R) (a : α → A) (s : Finset α) :
    infBooleanCumulant φ φ' a s =
      if s.Nonempty then
        ∑ π : Finpartition s with π.IsIntervalPartition,
          (-1 : R) ^ (#π.parts - 1) *
            (∑ V ∈ π.parts,
              φ' (V.sort.map a).prod * ∏ B ∈ π.parts.erase V, φ (B.sort.map a).prod)
      else 0 := by
  rfl

/-- The infinitesimal partition Boolean cumulant $\partial \beta_\pi(a) =`
`\sum_{V \in \pi} \beta'_V(a) \prod_{B \in \pi \setminus \{V\}} \beta_B(a)` obtained by applying
the Leibniz rule to `partitionBooleanCumulant`. -/
def infPartitionBooleanCumulant (φ φ' : A → R) (a : α → A) (π : Finpartition s) : R :=
  ∑ V ∈ π.parts,
    infBooleanCumulant φ φ' a V * ∏ B ∈ π.parts.erase V, booleanCumulant φ a B

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infPartitionBooleanCumulant`. -/
theorem infPartitionBooleanCumulant_def (φ φ' : A → R) (a : α → A) (π : Finpartition s) :
    infPartitionBooleanCumulant φ φ' a π =
      ∑ V ∈ π.parts,
        infBooleanCumulant φ φ' a V * ∏ B ∈ π.parts.erase V, booleanCumulant φ a B := by
  rfl

private lemma fst_partitionMoment_dualPair (φ φ' : A → R) (a : α → A) (π : Finpartition s) :
    (partitionMoment (dualPair φ φ') a π).fst = partitionMoment φ a π := by
  rw [partitionMoment_def, partitionMoment_def, fst_prod_dualNumber]
  exact prod_congr rfl fun _ _ ↦ fst_dualPair φ φ' _

private lemma snd_partitionMoment_dualPair (φ φ' : A → R) (a : α → A) (π : Finpartition s) :
    (partitionMoment (dualPair φ φ') a π).snd =
      ∑ V ∈ π.parts,
        φ' (V.sort.map a).prod * ∏ B ∈ π.parts.erase V, φ (B.sort.map a).prod := by
  rw [partitionMoment_def, snd_prod_dualNumber]
  refine sum_congr rfl fun V _ ↦ ?_
  rw [snd_dualPair]
  congr 1
  exact prod_congr rfl fun _ _ ↦ fst_dualPair φ φ' _

private lemma fst_booleanCumulant_dualPair (φ φ' : A → R) (a : α → A) (s : Finset α) :
    (booleanCumulant (dualPair φ φ') a s).fst = booleanCumulant φ a s := by
  rw [booleanCumulant_def, booleanCumulant_def]
  split_ifs with hs
  · rw [TrivSqZeroExt.fst_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [neg_one_pow_dualNumber, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      fst_partitionMoment_dualPair]
  · simp

private lemma snd_booleanCumulant_dualPair (φ φ' : A → R) (a : α → A) (s : Finset α) :
    (booleanCumulant (dualPair φ φ') a s).snd = infBooleanCumulant φ φ' a s := by
  rw [booleanCumulant_def, infBooleanCumulant_def]
  split_ifs with hs
  · rw [TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [neg_one_pow_dualNumber, DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      zero_mul, add_zero, snd_partitionMoment_dualPair]
  · simp

private lemma fst_partitionBooleanCumulant_dualPair (φ φ' : A → R) (a : α → A)
    (π : Finpartition s) :
    (partitionBooleanCumulant (dualPair φ φ') a π).fst = partitionBooleanCumulant φ a π := by
  rw [partitionBooleanCumulant_def, partitionBooleanCumulant_def, fst_prod_dualNumber]
  exact prod_congr rfl fun _ _ ↦ fst_booleanCumulant_dualPair φ φ' a _

private lemma snd_partitionBooleanCumulant_dualPair (φ φ' : A → R) (a : α → A)
    (π : Finpartition s) :
    (partitionBooleanCumulant (dualPair φ φ') a π).snd = infPartitionBooleanCumulant φ φ' a π := by
  rw [partitionBooleanCumulant_def, infPartitionBooleanCumulant_def, snd_prod_dualNumber]
  refine sum_congr rfl fun V _ ↦ ?_
  rw [snd_booleanCumulant_dualPair]
  congr 1
  exact prod_congr rfl fun _ _ ↦ fst_booleanCumulant_dualPair φ φ' a _

/-- The infinitesimal Boolean cumulant of the empty set is `0`. -/
@[simp]
theorem infBooleanCumulant_empty (φ φ' : A → R) (a : α → A) :
    infBooleanCumulant φ φ' a (∅ : Finset α) = 0 := by
  simp [infBooleanCumulant_def]

/-- The first infinitesimal Boolean cumulant is `φ' (a i)`. -/
@[simp]
theorem infBooleanCumulant_singleton (φ φ' : A → R) (a : α → A) (i : α) :
    infBooleanCumulant φ φ' a {i} = φ' (a i) := by
  rw [← snd_booleanCumulant_dualPair, booleanCumulant_singleton, snd_dualPair]

/-- On the discrete partition `⊥`, `infPartitionBooleanCumulant` is the Leibniz sum of singleton
expectations. -/
@[simp]
theorem infPartitionBooleanCumulant_bot (φ φ' : A → R) (a : α → A) :
    infPartitionBooleanCumulant φ φ' a (⊥ : Finpartition s) =
      ∑ i ∈ s, φ' (a i) * ∏ j ∈ s.erase i, φ (a j) := by
  rw [← snd_partitionBooleanCumulant_dualPair, partitionBooleanCumulant_bot, snd_prod_dualNumber]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [snd_dualPair]
  congr 1
  exact prod_congr rfl fun _ _ ↦ fst_dualPair φ φ' _

/-- On the indiscrete partition `⊤` of a nonempty set `s`, `infPartitionBooleanCumulant` equals
`infBooleanCumulant φ φ' a s`. -/
@[simp]
theorem infPartitionBooleanCumulant_top (φ φ' : A → R) (a : α → A) (hs : s.Nonempty) :
    infPartitionBooleanCumulant φ φ' a (⊤ : Finpartition s) = infBooleanCumulant φ φ' a s := by
  rw [← snd_partitionBooleanCumulant_dualPair, partitionBooleanCumulant_top _ _ hs,
    snd_booleanCumulant_dualPair]

/-- The second infinitesimal Boolean cumulant of a pair `i < j` is the infinitesimal covariance
`φ' (a i * a j) - φ' (a i) * φ (a j) - φ (a i) * φ' (a j)`. -/
theorem infBooleanCumulant_pair (φ φ' : A → R) (a : α → A) {i j : α} (hij : i < j) :
    infBooleanCumulant φ φ' a {i, j} =
      φ' (a i * a j) - φ' (a i) * φ (a j) - φ (a i) * φ' (a j) := by
  rw [← snd_booleanCumulant_dualPair, booleanCumulant_pair _ _ hij, TrivSqZeroExt.snd_sub,
    DualNumber.snd_mul, fst_dualPair, snd_dualPair, fst_dualPair, snd_dualPair, snd_dualPair]
  ring

/-- `infBooleanCumulant φ φ' a s` depends only on the values of `a` on `s`. -/
theorem infBooleanCumulant_congr (φ φ' : A → R) {a b : α → A} (h : Set.EqOn a b s) :
    infBooleanCumulant φ φ' a s = infBooleanCumulant φ φ' b s := by
  rw [← snd_booleanCumulant_dualPair, ← snd_booleanCumulant_dualPair,
    booleanCumulant_congr (dualPair φ φ') h]

/-- `infPartitionBooleanCumulant φ φ' a π` depends only on the values of `a` on `s`. -/
theorem infPartitionBooleanCumulant_congr (φ φ' : A → R) {a b : α → A} (h : Set.EqOn a b s)
    (π : Finpartition s) :
    infPartitionBooleanCumulant φ φ' a π = infPartitionBooleanCumulant φ φ' b π := by
  rw [← snd_partitionBooleanCumulant_dualPair, ← snd_partitionBooleanCumulant_dualPair,
    partitionBooleanCumulant_congr (dualPair φ φ') h π]

/-- *Order-preserving reindexing invariance of infinitesimal Boolean cumulants*: for `e : α → β`
strictly monotone on `s`,
`infBooleanCumulant φ φ' (b ∘ e) s = infBooleanCumulant φ φ' b (s.image e)`. -/
theorem infBooleanCumulant_comp_of_strictMonoOn {β : Type*} [LinearOrder β]
    (φ φ' : A → R) {e : α → β} (he : StrictMonoOn e s) (b : β → A) :
    infBooleanCumulant φ φ' (b ∘ e) s = infBooleanCumulant φ φ' b (s.image e) := by
  rw [← snd_booleanCumulant_dualPair, ← snd_booleanCumulant_dualPair,
    booleanCumulant_comp_of_strictMonoOn (dualPair φ φ') he b]

/-- Reduction of an infinitesimal Boolean cumulant on `s` to `Fin #s` via
`Finset.orderEmbOfFin`. -/
theorem infBooleanCumulant_eq_infBooleanCumulant_comp_orderEmbOfFin
    (φ φ' : A → R) (b : α → A) (s : Finset α) :
    infBooleanCumulant φ φ' b s = infBooleanCumulant φ φ' (b ∘ s.orderEmbOfFin rfl) univ := by
  rw [infBooleanCumulant_comp_of_strictMonoOn φ φ'
    ((s.orderEmbOfFin rfl).strictMono.strictMonoOn _), image_orderEmbOfFin_univ]

/-- *Infinitesimal Boolean moment–cumulant formula*: for any nonempty finite linearly ordered set
of positions `s`,
`φ' (s.sort.map a).prod =`
`∑ π : Finpartition s with π.IsIntervalPartition, infPartitionBooleanCumulant φ φ' a π`. -/
theorem apply'_prod_eq_sum_infPartitionBooleanCumulant (φ φ' : A → R) (a : α → A)
    (hs : s.Nonempty) :
    φ' (s.sort.map a).prod =
      ∑ π : Finpartition s with π.IsIntervalPartition,
        infPartitionBooleanCumulant φ φ' a π := by
  have h := congrArg TrivSqZeroExt.snd
    (apply_prod_eq_sum_partitionBooleanCumulant (dualPair φ φ') a hs)
  rw [snd_dualPair, TrivSqZeroExt.snd_sum] at h
  exact h.trans (sum_congr rfl fun π _ ↦ snd_partitionBooleanCumulant_dualPair φ φ' a π)

/-- *Uniqueness of infinitesimal Boolean cumulants*: if `g : Finset α → R` satisfies the
infinitesimal Boolean moment–cumulant formula on every nonempty subset `X ⊆ s`, then
`infBooleanCumulant φ φ' a s = g s` for nonempty `s`. -/
theorem infBooleanCumulant_eq_of_forall_apply'_prod_eq_sum (φ φ' : A → R) (a : α → A)
    (g : Finset α → R)
    (hg : ∀ X ⊆ s, X.Nonempty →
      φ' (X.sort.map a).prod =
        ∑ π : Finpartition X with π.IsIntervalPartition,
          ∑ V ∈ π.parts, g V * ∏ B ∈ π.parts.erase V, booleanCumulant φ a B)
    (hs : s.Nonempty) :
    infBooleanCumulant φ φ' a s = g s := by
  let F : Finset α → DualNumber R :=
    fun X ↦ TrivSqZeroExt.inl (booleanCumulant φ a X) + TrivSqZeroExt.inr (g X)
  have hF := booleanCumulant_eq_of_forall_apply_prod_eq_sum_prod (dualPair φ φ') a F
    (fun X hXs hXne ↦ by
      ext
      · rw [fst_dualPair, TrivSqZeroExt.fst_sum,
          apply_prod_eq_sum_prod_booleanCumulant φ a hXne]
        refine sum_congr rfl fun π _ ↦ ?_
        rw [fst_prod_dualNumber]
        exact prod_congr rfl fun _ _ ↦ by simp [F]
      · rw [snd_dualPair, TrivSqZeroExt.snd_sum, hg X hXs hXne]
        refine sum_congr rfl fun π _ ↦ ?_
        rw [snd_prod_dualNumber]
        refine sum_congr rfl fun V _ ↦ ?_
        simp only [F, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add]
        congr 1
        exact prod_congr rfl fun _ _ ↦ by simp) hs
  have hsnd := congrArg TrivSqZeroExt.snd hF
  simpa [F, snd_booleanCumulant_dualPair] using hsnd

/-- *Infinitesimal Boolean cumulants with products as arguments* (partition form): for `f : α → β`
monotone on `s` and any interval partition `ρ` of `s.image f`,
`infPartitionBooleanCumulant φ φ' (fiberProd a s f) ρ.1` equals the sum of
`infPartitionBooleanCumulant φ φ' a π.1` over interval partitions `π` of `s` with
`π ⊔ comap hf ⊥ = comap hf ρ`. -/
theorem infPartitionBooleanCumulant_fiberProd {β : Type*} [LinearOrder β] (φ φ' : A → R)
    (a : α → A) {f : α → β} (hf : MonotoneOn f s) {ρ : NoncrossingPartition (s.image f)}
    (hρ : ρ.1.IsIntervalPartition) :
    infPartitionBooleanCumulant φ φ' (fiberProd a s f) ρ.1 =
      ∑ π : NoncrossingPartition s with
          π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.comap hf ⊥ =
            NoncrossingPartition.comap hf ρ,
        infPartitionBooleanCumulant φ φ' a π.1 := by
  have h := congrArg TrivSqZeroExt.snd
    (partitionBooleanCumulant_fiberProd (dualPair φ φ') a hf hρ)
  rw [snd_partitionBooleanCumulant_dualPair, TrivSqZeroExt.snd_sum] at h
  exact h.trans (sum_congr rfl fun π _ ↦ snd_partitionBooleanCumulant_dualPair φ φ' a π.1)

/-- *Infinitesimal Boolean cumulants with products as arguments*: for `f : α → β` monotone on `s`,
the infinitesimal Boolean cumulant of the fibre-grouped word `fiberProd a s f` on `s.image f` is
the sum of `infPartitionBooleanCumulant φ φ' a π.1` over all interval partitions `π` of `s` whose
join with `comap hf ⊥` in `NoncrossingPartition s` is `⊤`. -/
theorem infBooleanCumulant_fiberProd {β : Type*} [LinearOrder β] (φ φ' : A → R) (a : α → A)
    {f : α → β} (hf : MonotoneOn f s) :
    infBooleanCumulant φ φ' (fiberProd a s f) (s.image f) =
      ∑ π : NoncrossingPartition s with
          π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,
        infPartitionBooleanCumulant φ φ' a π.1 := by
  have h := congrArg TrivSqZeroExt.snd (booleanCumulant_fiberProd (dualPair φ φ') a hf)
  rw [snd_booleanCumulant_dualPair, TrivSqZeroExt.snd_sum] at h
  exact h.trans (sum_congr rfl fun π _ ↦ snd_partitionBooleanCumulant_dualPair φ φ' a π.1)

/-- *Product-of-pairs infinitesimal Boolean cumulant formula*: expanding
`infBooleanCumulant φ φ' (fun k : Fin n ↦ w ⟨2 * k.1, _⟩ * w ⟨2 * k.1 + 1, _⟩) univ` over all
interval partitions `π` of `Fin (2 * n)` complementary to `NoncrossingPartition.pairComap n ⊥`. -/
theorem infBooleanCumulant_mul_pair_eq_sum (φ φ' : A → R) {n : ℕ} (w : Fin (2 * n) → A) :
    infBooleanCumulant φ φ'
        (fun k : Fin n ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin (2 * n)))
        with π.1.IsIntervalPartition ∧ π ⊔ NoncrossingPartition.pairComap n ⊥ = ⊤,
        infPartitionBooleanCumulant φ φ' w π.1 := by
  have h := congrArg TrivSqZeroExt.snd (booleanCumulant_mul_pair_eq_sum (dualPair φ φ') w)
  rw [snd_booleanCumulant_dualPair, TrivSqZeroExt.snd_sum] at h
  refine h.trans (sum_congr rfl fun π _ ↦ ?_)
  rw [← partitionBooleanCumulant_def, snd_partitionBooleanCumulant_dualPair]

end InfBooleanCumulant

/-! ### Multilinearity, mixed-cumulant characterization, and additivity -/

section MultilinearAndCharacterization

variable {R A ι α : Type*} [CommRing R] [LinearOrder α] {s : Finset α}

section Additive

variable [Semiring A] {F G : Type*} [FunLike F A R] [AddHomClass F A R]
  [FunLike G A R] [AddHomClass G A R] (φ : F) (φ' : G) (a : α → A)

private def dualPairAddHom : AddHom A (DualNumber R) where
  toFun x := dualPair φ φ' x
  map_add' x y := by ext <;> simp [dualPair]

/-- The infinitesimal Boolean cumulant `infBooleanCumulant φ φ' a s` is additive in each entry
`a i` with `i ∈ s`. -/
@[simp]
theorem infBooleanCumulant_update_add {i : α} (hi : i ∈ s) (x y : A) :
    infBooleanCumulant φ φ' (update a i (x + y)) s =
      infBooleanCumulant φ φ' (update a i x) s + infBooleanCumulant φ φ' (update a i y) s := by
  have h := congrArg TrivSqZeroExt.snd (booleanCumulant_update_add (dualPairAddHom φ φ') a hi x y)
  simpa [dualPairAddHom, snd_booleanCumulant_dualPair] using h

/-- For additive maps `φ, φ'`, an infinitesimal Boolean cumulant vanishes whenever one of its
entries in `s` is zero. -/
theorem infBooleanCumulant_eq_zero_of_apply_eq_zero {i : α} (hai : a i = 0) (hi : i ∈ s) :
    infBooleanCumulant φ φ' a s = 0 := by
  have h := congrArg TrivSqZeroExt.snd
    (booleanCumulant_eq_zero_of_apply_eq_zero (dualPairAddHom φ φ') a hai hi)
  simpa [dualPairAddHom, snd_booleanCumulant_dualPair] using h

end Additive

section Algebra

open scoped PaperLib.ProbabilityTheory.DualToeplitz

variable [Semiring A] [Algebra R A]

private lemma coe_dualFunctionalPair_eq_dualPair (φ φ' : A →ₗ[R] R) :
    (dualFunctionalPair φ φ' : A → DualNumber R) = dualPair φ φ' :=
  funext fun a ↦ dualFunctionalPair_def φ φ' a

/-- The primary component of `booleanCumulant (dualFunctionalPair φ φ') a s` is
`booleanCumulant φ a s`. -/
@[simp]
theorem fst_booleanCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A) (s : Finset α) :
    (booleanCumulant (dualFunctionalPair φ φ') a s).fst = booleanCumulant φ a s := by
  rw [coe_dualFunctionalPair_eq_dualPair]
  exact fst_booleanCumulant_dualPair φ φ' a s

/-- The infinitesimal component of `booleanCumulant (dualFunctionalPair φ φ') a s` is
`infBooleanCumulant φ φ' a s`. -/
@[simp]
theorem snd_booleanCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A) (s : Finset α) :
    (booleanCumulant (dualFunctionalPair φ φ') a s).snd = infBooleanCumulant φ φ' a s := by
  rw [coe_dualFunctionalPair_eq_dualPair]
  exact snd_booleanCumulant_dualPair φ φ' a s

/-- The primary component of `partitionBooleanCumulant (dualFunctionalPair φ φ') a π` is
`partitionBooleanCumulant φ a π`. -/
theorem fst_partitionBooleanCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A)
    (π : Finpartition s) :
    (partitionBooleanCumulant (dualFunctionalPair φ φ') a π).fst =
      partitionBooleanCumulant φ a π := by
  rw [coe_dualFunctionalPair_eq_dualPair]
  exact fst_partitionBooleanCumulant_dualPair φ φ' a π

/-- The infinitesimal component of `partitionBooleanCumulant (dualFunctionalPair φ φ') a π` is
`infPartitionBooleanCumulant φ φ' a π`. -/
theorem snd_partitionBooleanCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A)
    (π : Finpartition s) :
    (partitionBooleanCumulant (dualFunctionalPair φ φ') a π).snd =
      infPartitionBooleanCumulant φ φ' a π := by
  rw [coe_dualFunctionalPair_eq_dualPair]
  exact snd_partitionBooleanCumulant_dualPair φ φ' a π

private lemma booleanCumulant_dualMatrixFunctional_comp_inl (φ φ' : A →ₗ[R] R) (a : α → A)
    (s : Finset α) :
    booleanCumulant (dualMatrixFunctional φ φ') (TrivSqZeroExt.inl ∘ a) s =
      booleanCumulant (dualFunctionalPair φ φ') a s := by
  rw [booleanCumulant_def, booleanCumulant_def]
  split_ifs with hs
  · refine sum_congr rfl fun π _ ↦ ?_
    congr 1
    rw [partitionMoment_def, partitionMoment_def]
    refine prod_congr rfl fun B _ ↦ ?_
    have hmap : B.sort.map (TrivSqZeroExt.inl ∘ a) =
        (B.sort.map a).map (TrivSqZeroExt.inlHom A A) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, ← map_list_prod]
    exact dualMatrixFunctional_inl φ φ' _
  · rfl

/-- The infinitesimal Boolean cumulant `infBooleanCumulant φ φ' a s` is homogeneous in each entry
`a i` with `i ∈ s`. -/
@[simp]
theorem infBooleanCumulant_update_smul (φ φ' : A →ₗ[R] R) (a : α → A) {i : α} (hi : i ∈ s)
    (c : R) (x : A) :
    infBooleanCumulant φ φ' (update a i (c • x)) s =
      c * infBooleanCumulant φ φ' (update a i x) s := by
  have hsmul : (TrivSqZeroExt.inl (c • x) : DualNumber A) =
      (TrivSqZeroExt.inl c : DualNumber R) • (TrivSqZeroExt.inl x : DualNumber A) := by
    ext <;> simp
  have hcomp_cx : TrivSqZeroExt.inl ∘ update a i (c • x) =
      update (TrivSqZeroExt.inl ∘ a) i
        ((TrivSqZeroExt.inl c : DualNumber R) • (TrivSqZeroExt.inl x : DualNumber A)) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [hsmul]
    · simp [hk]
  have hcomp_x : TrivSqZeroExt.inl ∘ update a i x =
      update (TrivSqZeroExt.inl ∘ a) i (TrivSqZeroExt.inl x : DualNumber A) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have h := congrArg TrivSqZeroExt.snd
    (booleanCumulant_update_smul (dualMatrixFunctional φ φ') (TrivSqZeroExt.inl ∘ a) hi
      (TrivSqZeroExt.inl c) (TrivSqZeroExt.inl x))
  rw [← hcomp_cx, ← hcomp_x, booleanCumulant_dualMatrixFunctional_comp_inl,
    booleanCumulant_dualMatrixFunctional_comp_inl, DualNumber.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, zero_mul, add_zero, snd_booleanCumulant_dualFunctionalPair,
    snd_booleanCumulant_dualFunctionalPair] at h
  exact h

private def infBooleanCumulantMultilinear [Fintype α] (φ φ' : A →ₗ[R] R) :
    MultilinearMap (RingHom.id R) (fun _ : α ↦ A) R :=
  MultilinearMap.mk' (fun a ↦ infBooleanCumulant φ φ' a univ)
    (fun a _ x y ↦ infBooleanCumulant_update_add φ φ' a (mem_univ _) x y)
    (fun a _ c x ↦ infBooleanCumulant_update_smul φ φ' a (mem_univ _) c x)

private lemma infBooleanCumulantMultilinear_apply [Fintype α] (φ φ' : A →ₗ[R] R) (a : α → A) :
    infBooleanCumulantMultilinear φ φ' a = infBooleanCumulant φ φ' a univ :=
  rfl

/-- Scaling each letter scales the infinitesimal Boolean cumulant by the product of the scalars. -/
@[simp]
theorem infBooleanCumulant_smul (φ φ' : A →ₗ[R] R) (c : α → R) (a : α → A) (s : Finset α) :
    infBooleanCumulant φ φ' (fun i ↦ c i • a i) s =
      (∏ i ∈ s, c i) * infBooleanCumulant φ φ' a s := by
  simp only [infBooleanCumulant_eq_infBooleanCumulant_comp_orderEmbOfFin φ φ' _ s,
    ← infBooleanCumulantMultilinear_apply, Function.comp_def]
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  simp only [RingHom.id_apply]
  rw [← prod_image (s.orderEmbOfFin rfl).injective.injOn, image_orderEmbOfFin_univ]

/-- *Vanishing of mixed infinitesimal Boolean cumulants*: if `I : ι → NonUnitalSubalgebra R A` is
infinitesimally Boolean independent with respect to `(φ, φ')`, then for any word `a : α → A` with
`a z ∈ I (ℓ z)` on `s` and two positions `x, y ∈ s` with `ℓ x ≠ ℓ y`,
`infBooleanCumulant φ φ' a s = 0`. -/
theorem IsInfinitesimalBooleanIndependent.infBooleanCumulant_eq_zero {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsInfinitesimalBooleanIndependent φ φ' I)
    {a : α → A} {ℓ : α → ι} (ha : ∀ z ∈ s, a z ∈ I (ℓ z))
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : ℓ x ≠ ℓ y) :
    infBooleanCumulant φ φ' a s = 0 := by
  have hΦ := isInfinitesimalBooleanIndependent_iff_dualMatrix.mp h
  have hz := hΦ.booleanCumulant_eq_zero (a := TrivSqZeroExt.inl ∘ a) (ℓ := ℓ)
    (fun z hz ↦ inl_mem_dualNonUnitalSubalgebra.mpr (ha z hz)) hx hy hxy
  rw [booleanCumulant_dualMatrixFunctional_comp_inl] at hz
  simpa using congrArg TrivSqZeroExt.snd hz

/-- *Converse mixed-cumulant test for infinitesimal Boolean independence*: if every mixed ordinary
and infinitesimal Boolean cumulant vanishes on `I`, then `I` is infinitesimally Boolean independent
with respect to `(φ, φ')`. -/
theorem isInfinitesimalBooleanIndependent_of_infBooleanCumulant_eq_zero {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A}
    (h : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ I (ℓ k)) →
      ∀ k k', ℓ k ≠ ℓ k' →
        booleanCumulant φ a univ = 0 ∧ infBooleanCumulant φ φ' a univ = 0) :
    IsInfinitesimalBooleanIndependent φ φ' I := by
  have hlifted : ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ x ∈ w, x.2 ∈ I x.1) →
      dualFunctionalPair φ φ' (w.map Prod.snd).prod =
        (w.map fun x ↦ dualFunctionalPair φ φ' x.2).prod := by
    intro w hne halt hw
    set a : Fin w.length → A := fun k ↦ w[(k : ℕ)].2
    set ℓ : Fin w.length → ι := fun k ↦ w[(k : ℕ)].1
    have hlen : w.length ≠ 0 := by simpa using hne
    have halt' : ((univ : Finset (Fin w.length)).sort.map ℓ).IsChain (· ≠ ·) := by
      rwa [Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_getElem_eq_map]
    have hsnd : w.map Prod.snd = List.ofFn a := (List.ofFn_getElem_eq_map w Prod.snd).symm
    have hrhs : (w.map fun x ↦ dualFunctionalPair φ φ' x.2).prod =
        ∏ k : Fin w.length, dualFunctionalPair φ φ' (a k) := by
      rw [← List.ofFn_getElem_eq_map w (fun x ↦ dualFunctionalPair φ φ' x.2), List.prod_ofFn]
    rw [hsnd, hrhs, apply_prod_ofFn_eq_sum_prod_booleanCumulant (dualFunctionalPair φ φ') hlen]
    have hbot_mem : (⊥ : Finpartition (univ : Finset (Fin w.length))) ∈
        ({π : Finpartition (univ : Finset (Fin w.length)) | π.IsIntervalPartition} :
          Finset (Finpartition (univ : Finset (Fin w.length)))) :=
      mem_filter.2 ⟨mem_univ _, Finpartition.isIntervalPartition_bot _⟩
    refine (sum_eq_single_of_mem ⊥ hbot_mem fun π hπ hπbot ↦ ?_).trans ?_
    · have hπint : π.IsIntervalPartition := (mem_filter.1 hπ).2
      have hnot_all_one : ¬ ∀ B ∈ π.parts, #B = 1 :=
        mt Finpartition.eq_bot_iff_forall_card_eq_one.2 hπbot
      push Not at hnot_all_one
      obtain ⟨B, hB, hBne1⟩ := hnot_all_one
      have hBne : B.Nonempty := π.nonempty_of_mem_parts hB
      have hBcard : 1 < #B := by
        have := card_pos.2 hBne
        omega
      set m := B.min' hBne
      have hmB : m ∈ B := B.min'_mem hBne
      have hBerase : (B.erase m).Nonempty := card_pos.1 (by rw [card_erase_of_mem hmB]; omega)
      set m' := (B.erase m).min' hBerase
      have hm'erase : m' ∈ B.erase m := (B.erase m).min'_mem hBerase
      have hm'B : m' ∈ B := erase_subset m B hm'erase
      have hmm' : m < m' := lt_of_le_of_ne (B.min'_le m' hm'B) (mem_erase.1 hm'erase).1.symm
      have hadj : ∀ z ∈ (univ : Finset (Fin w.length)), z ≤ m ∨ m' ≤ z := by
        intro z hz
        by_contra! hbet
        have hzB : z ∈ B := (Finpartition.isIntervalPartition_iff π).1 hπint B hB
          m (mem_univ m) z hz m' (mem_univ m') hbet.1.le hbet.2.le hmB hm'B
        exact hbet.2.not_ge ((B.erase m).min'_le z (mem_erase.2 ⟨hbet.1.ne', hzB⟩))
      have hℓ_ne : ℓ m ≠ ℓ m' :=
        isChain_map_sort_iff.1 halt' m (mem_univ m) m' (mem_univ m') hmm' hadj
      refine prod_eq_zero hB ?_
      set e := B.orderEmbOfFin rfl
      obtain ⟨k, hk⟩ : m ∈ Set.range e := by rwa [range_orderEmbOfFin]
      obtain ⟨k', hk'⟩ : m' ∈ Set.range e := by rwa [range_orderEmbOfFin]
      have hvan := h #B (a ∘ e) (ℓ ∘ e) (fun q ↦ hw _ (List.getElem_mem _)) k k' (by
        simp only [comp_apply, hk, hk']
        exact hℓ_ne)
      rw [booleanCumulant_eq_booleanCumulant_comp_orderEmbOfFin (dualFunctionalPair φ φ') a B]
      ext
      · simpa using hvan.1
      · simpa using hvan.2
    · rw [← partitionBooleanCumulant_def, partitionBooleanCumulant_bot]
  refine ⟨isBooleanIndependent_iff.mpr fun w hne halt hw ↦ ?_, fun w hne halt hw ↦ ?_⟩
  · have h1 := congrArg TrivSqZeroExt.fst (hlifted w hne halt hw)
    simpa [TrivSqZeroExt.fst_list_prod, List.map_map, Function.comp_def] using h1
  · have h2 := congrArg TrivSqZeroExt.snd (hlifted w hne halt hw)
    let L : List (DualNumber R) := w.map fun x ↦ dualFunctionalPair φ φ' x.2
    have hL_fst : L.map TrivSqZeroExt.fst = w.map (φ ∘ Prod.snd) := by
      simp [L, List.map_map, Function.comp_def]
    have hlen_L : L.length = w.length := List.length_map _
    rw [snd_dualFunctionalPair, snd_list_prod_dualNumber L] at h2
    rw [h2]
    refine Fintype.sum_equiv (finCongr hlen_L) _ _ fun k ↦ ?_
    let k' : Fin w.length := finCongr hlen_L k
    have htake : (L.take k).map TrivSqZeroExt.fst = (w.take k').map (φ ∘ Prod.snd) := by
      rw [List.map_take, hL_fst, List.map_take]; rfl
    have hdrop : (L.drop (k + 1)).map TrivSqZeroExt.fst = (w.drop (k' + 1)).map (φ ∘ Prod.snd) := by
      rw [List.map_drop, hL_fst, List.map_drop]; rfl
    have hLk : L[k].snd = φ' w[k'].2 := by simp [L, k']
    simp only [htake, hdrop, hLk, k']

/-- *Mixed-cumulant characterization of infinitesimal Boolean independence*: a family `I` of
non-unital subalgebras is infinitesimally Boolean independent with respect to `(φ, φ')` if and
only if every mixed ordinary and infinitesimal Boolean cumulant vanishes. No normalization
`φ 1 = 1` is required. -/
theorem isInfinitesimalBooleanIndependent_iff_infBooleanCumulant_eq_zero {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} :
    IsInfinitesimalBooleanIndependent φ φ' I ↔
      ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ I (ℓ k)) →
        ∀ k k', ℓ k ≠ ℓ k' →
          booleanCumulant φ a univ = 0 ∧ infBooleanCumulant φ φ' a univ = 0 :=
  ⟨fun h _ _ _ ha k k' hk ↦
    ⟨h.isBooleanIndependent.booleanCumulant_eq_zero (fun z _ ↦ ha z) (mem_univ k) (mem_univ k') hk,
      h.infBooleanCumulant_eq_zero (fun z _ ↦ ha z) (mem_univ k) (mem_univ k') hk⟩,
    isInfinitesimalBooleanIndependent_of_infBooleanCumulant_eq_zero⟩

/-- *Additivity of infinitesimal Boolean cumulants on infinitesimally Boolean independent
families*: if `I` is infinitesimally Boolean independent with respect to `(φ, φ')` and
`a k x ∈ I k` for `k ∈ T` and `x ∈ s`, then
`infBooleanCumulant φ φ' (fun x ↦ ∑ k ∈ T, a k x) s = ∑ k ∈ T, infBooleanCumulant φ φ' (a k) s`
for nonempty `s`. -/
theorem IsInfinitesimalBooleanIndependent.infBooleanCumulant_sum {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsInfinitesimalBooleanIndependent φ φ' I)
    {T : Finset ι} {a : ι → α → A} (ha : ∀ k ∈ T, ∀ x ∈ s, a k x ∈ I k) (hs : s.Nonempty) :
    infBooleanCumulant φ φ' (fun x ↦ ∑ k ∈ T, a k x) s =
      ∑ k ∈ T, infBooleanCumulant φ φ' (a k) s := by
  have hΦ := isInfinitesimalBooleanIndependent_iff_dualMatrix.mp h
  have hsum := congrArg TrivSqZeroExt.snd
    (hΦ.booleanCumulant_sum (T := T) (a := fun k x ↦ TrivSqZeroExt.inl (a k x))
      (fun k hk x hx ↦ inl_mem_dualNonUnitalSubalgebra.mpr (ha k hk x hx)) hs)
  have hfun : (fun x ↦ ∑ k ∈ T, (TrivSqZeroExt.inl (a k x) : DualNumber A)) =
      TrivSqZeroExt.inl ∘ (fun x ↦ ∑ k ∈ T, a k x) := by
    funext x
    exact (map_sum (TrivSqZeroExt.inlHom A A) (fun k ↦ a k x) T).symm
  rw [hfun, booleanCumulant_dualMatrixFunctional_comp_inl, snd_booleanCumulant_dualFunctionalPair,
    TrivSqZeroExt.snd_sum] at hsum
  refine hsum.trans (sum_congr rfl fun k _ ↦ ?_)
  change (booleanCumulant (dualMatrixFunctional φ φ') (TrivSqZeroExt.inl ∘ a k) s).snd = _
  rw [booleanCumulant_dualMatrixFunctional_comp_inl, snd_booleanCumulant_dualFunctionalPair]

/-- *Additivity of infinitesimal Boolean cumulants on two infinitesimally Boolean independent
non-unital subalgebras*: for `i ≠ j`, `a x ∈ I i`, `b x ∈ I j` on nonempty `s`,
`infBooleanCumulant φ φ' (fun x ↦ a x + b x) s =`
`infBooleanCumulant φ φ' a s + infBooleanCumulant φ φ' b s`. -/
theorem IsInfinitesimalBooleanIndependent.infBooleanCumulant_add {φ φ' : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsInfinitesimalBooleanIndependent φ φ' I)
    {i j : ι} (hij : i ≠ j) {a b : α → A} (ha : ∀ x ∈ s, a x ∈ I i) (hb : ∀ x ∈ s, b x ∈ I j)
    (hs : s.Nonempty) :
    infBooleanCumulant φ φ' (fun x ↦ a x + b x) s =
      infBooleanCumulant φ φ' a s + infBooleanCumulant φ φ' b s := by
  classical
  have hsum := h.infBooleanCumulant_sum (T := {i, j}) (a := fun k ↦ if k = i then a else b)
    (by simpa [hij.symm] using ⟨ha, hb⟩) hs
  simpa [sum_pair hij, hij.symm] using hsum

/-- *Additivity of infinitesimal Boolean cumulants on infinitesimally Boolean independent
elements*: for `c : ι → A` infinitesimally Boolean independent with respect to `(φ, φ')` and
nonempty `s`,
`infBooleanCumulant φ φ' (fun _ ↦ ∑ k ∈ T, c k) s =`
`∑ k ∈ T, infBooleanCumulant φ φ' (fun _ ↦ c k) s`. -/
theorem IsInfinitesimalBooleanIndependentElements.infBooleanCumulant_sum {φ φ' : A →ₗ[R] R}
    {c : ι → A} (h : IsInfinitesimalBooleanIndependentElements φ φ' c) (T : Finset ι)
    (hs : s.Nonempty) :
    infBooleanCumulant φ φ' (fun _ ↦ ∑ k ∈ T, c k) s =
      ∑ k ∈ T, infBooleanCumulant φ φ' (fun _ ↦ c k) s :=
  (isInfinitesimalBooleanIndependentElements_iff.1 h).infBooleanCumulant_sum
    (fun k _ _ _ ↦ NonUnitalAlgebra.self_mem_adjoin_singleton R (c k)) hs

/-- *Additivity of infinitesimal Boolean cumulants on two infinitesimally Boolean independent
elements*: for `i ≠ j` and nonempty `s`,
`infBooleanCumulant φ φ' (fun _ ↦ c i + c j) s =`
`infBooleanCumulant φ φ' (fun _ ↦ c i) s + infBooleanCumulant φ φ' (fun _ ↦ c j) s`. -/
theorem IsInfinitesimalBooleanIndependentElements.infBooleanCumulant_add {φ φ' : A →ₗ[R] R}
    {c : ι → A} (h : IsInfinitesimalBooleanIndependentElements φ φ' c) {i j : ι} (hij : i ≠ j)
    (hs : s.Nonempty) :
    infBooleanCumulant φ φ' (fun _ ↦ c i + c j) s =
      infBooleanCumulant φ φ' (fun _ ↦ c i) s + infBooleanCumulant φ φ' (fun _ ↦ c j) s :=
  (isInfinitesimalBooleanIndependentElements_iff.1 h).infBooleanCumulant_add hij
    (fun _ _ ↦ NonUnitalAlgebra.self_mem_adjoin_singleton R (c i))
    (fun _ _ ↦ NonUnitalAlgebra.self_mem_adjoin_singleton R (c j)) hs

end Algebra

end MultilinearAndCharacterization

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private abbrev Mat2Q := Matrix (Fin 2) (Fin 2) ℚ

private def state00 : Mat2Q →ₗ[ℚ] ℚ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma state00_apply (M : Mat2Q) : state00 M = M 0 0 := rfl

private def matP : Mat2Q := Matrix.single 0 0 1

private def matX : Mat2Q := Matrix.single 0 1 1 + Matrix.single 1 0 1

private lemma matP_mul_apply00 (M : Mat2Q) : (matP * M) 0 0 = M 0 0 := by
  simp [matP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_matP_mul_apply00 (M N : Mat2Q) : (M * (matP * N)) 0 0 = M 0 0 * N 0 0 := by
  simp [matP, Matrix.mul_apply, Fin.sum_univ_two]

private def spanMatP : NonUnitalSubalgebra ℚ Mat2Q where
  carrier := {M | ∃ c : ℚ, M = c • matP}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by rw [add_smul]⟩
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    refine ⟨c * d, ?_⟩
    rw [smul_mul_smul_comm]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matP, Matrix.mul_apply, Fin.sum_univ_two]
  smul_mem' := by
    rintro r _ ⟨c, rfl⟩
    exact ⟨r * c, by rw [smul_smul]⟩

private def witnessSubalg : Fin 2 → NonUnitalSubalgebra ℚ Mat2Q
  | ⟨0, _⟩ => ⊤
  | ⟨1, _⟩ => spanMatP

private lemma state00_alternating :
    ∀ {w : List (Fin 2 × Mat2Q)}, w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ p ∈ w, p.2 ∈ witnessSubalg p.1) →
      (w.map Prod.snd).prod 0 0 = (w.map fun p ↦ p.2 0 0).prod
  | [], hne, _, _ => (hne rfl).elim
  | [_], _, _, _ => by simp
  | (i, x) :: (j, y) :: rest, _, halt, hw => by
    simp only [List.map_cons, List.isChain_cons_cons] at halt
    have ih := state00_alternating (List.cons_ne_nil (j, y) rest) halt.2
      fun p hp ↦ hw p (List.mem_cons_of_mem (i, x) hp)
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact (halt.1 rfl).elim
    · obtain rfl : j' = 0 := Subsingleton.elim j' 0
      obtain ⟨c, rfl⟩ : ∃ c : ℚ, y = c • matP := hw (1, y) (by simp)
      set R : Mat2Q := (rest.map Prod.snd).prod
      have hhead : ((c • matP) * R) 0 0 = c * R 0 0 := by
        rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, matP_mul_apply00]
      have hfull : (x * ((c • matP) * R)) 0 0 = x 0 0 * ((c • matP) * R) 0 0 := by
        calc
          (x * ((c • matP) * R)) 0 0
            = (c • (x * (matP * R))) 0 0 := by rw [smul_mul_assoc, mul_smul_comm]
          _ = c * (x 0 0 * R 0 0) := by
              rw [Matrix.smul_apply, smul_eq_mul, mul_matP_mul_apply00]
          _ = x 0 0 * ((c • matP) * R) 0 0 := by rw [hhead]; ring
      change (x * ((c • matP) * R)) 0 0 =
        x 0 0 * (((Fin.succ 0, c • matP) :: rest).map fun p ↦ p.2 0 0).prod
      rw [hfull, ← ih]
      rfl
    · obtain rfl : i' = 0 := Subsingleton.elim i' 0
      obtain ⟨c, rfl⟩ : ∃ c : ℚ, x = c • matP := hw (1, x) (by simp)
      set R : Mat2Q := (((0 : Fin 2), y) :: rest).map Prod.snd |>.prod
      have hcP : (c • matP) 0 0 = c := by simp [matP]
      have hfull : ((c • matP) * R) 0 0 = (c • matP) 0 0 * R 0 0 := by
        rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, matP_mul_apply00, hcP]
      change ((c • matP) * R) 0 0 =
        (c • matP) 0 0 * ((((0 : Fin 2), y) :: rest).map fun p ↦ p.2 0 0).prod
      rw [hfull, ← ih]
    · obtain rfl : i' = 0 := Subsingleton.elim i' 0
      obtain rfl : j' = 0 := Subsingleton.elim j' 0
      exact (halt.1 rfl).elim

private def dualSndHom (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    DualNumber A →ₗ[R] A where
  toFun := TrivSqZeroExt.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dualSndHom_apply (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (x : DualNumber A) : dualSndHom R A x = x.snd :=
  rfl

private def dualNonUnitalSubalgebraR {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (I : NonUnitalSubalgebra R A) : NonUnitalSubalgebra R (DualNumber A) where
  carrier := {x | x.fst ∈ I ∧ x.snd ∈ I}
  zero_mem' := ⟨zero_mem I, zero_mem I⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  smul_mem' r _ hx := ⟨SMulMemClass.smul_mem r hx.1, SMulMemClass.smul_mem r hx.2⟩

private lemma isInfinitesimalBooleanIndependent_dualNumber_lift {R A ι : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] {φ₀ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsBooleanIndependent φ₀ I) :
    IsInfinitesimalBooleanIndependent
      (φ₀.comp (TrivSqZeroExt.fstHom R A A).toLinearMap)
      (φ₀.comp (dualSndHom R A))
      fun i ↦ dualNonUnitalSubalgebraR (I i) := by
  let φ : DualNumber A →ₗ[R] R := φ₀.comp (TrivSqZeroExt.fstHom R A A).toLinearMap
  refine ⟨isBooleanIndependent_iff.mpr fun W hne halt hW ↦ ?_, fun W _ halt hW ↦ ?_⟩
  · let w : List (ι × A) := W.map (Prod.map id TrivSqZeroExt.fst)
    have hfst : (W.map Prod.snd).prod.fst = (w.map Prod.snd).prod := by
      rw [TrivSqZeroExt.fst_list_prod]
      simp [w, List.map_map, Function.comp_def]
    have hz := (isBooleanIndependent_iff.mp h) w (by simpa [w] using hne)
      (by simpa [w, List.map_map, Function.comp_def] using halt)
      (by
        simp only [w, List.mem_map]
        rintro _ ⟨y, hy, rfl⟩
        exact (hW y hy).1)
    simpa [φ, w, hfst, List.map_map, Function.comp_def] using hz
  · exact apply_snd_list_prod_of_isBooleanIndependent h halt hW

/-- Domain-authentic non-vacuity and separation witness on the non-commutative algebra
`DualNumber (Matrix (Fin 2) (Fin 2) ℚ)`: there exist `φ, φ'` with `φ 1 = 1`, `φ' 1 = 0`, `φ' ≠ 0`,
and non-commuting elements `a : Fin 2 → DualNumber (Matrix (Fin 2) (Fin 2) ℚ)` that are
infinitesimally Boolean independent (`IsInfinitesimalBooleanIndependentElements φ φ' a`), have
nonzero second-order infinitesimal Boolean cumulant (`infBooleanCumulant φ φ' (fun _ ↦ a 0) univ =
2`), and are not infinitesimally freely independent (`¬ IsInfinitesimalFreeElements φ φ' a`). -/
theorem exists_isInfinitesimalBooleanIndependent_and_not_isInfinitesimalFree :
    ∃ (φ φ' : DualNumber (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ] ℚ)
      (a : Fin 2 → DualNumber (Matrix (Fin 2) (Fin 2) ℚ)),
      φ 1 = 1 ∧ φ' 1 = 0 ∧ φ' ≠ 0 ∧ a 0 * a 1 ≠ a 1 * a 0 ∧
      IsInfinitesimalBooleanIndependentElements φ φ' a ∧
      infBooleanCumulant φ φ' (fun _ : Fin 2 ↦ a 0) univ = 2 ∧
      ¬ IsInfinitesimalFreeElements φ φ' a := by
  let φ : DualNumber Mat2Q →ₗ[ℚ] ℚ :=
    state00.comp (TrivSqZeroExt.fstHom ℚ Mat2Q Mat2Q).toLinearMap
  let φ' : DualNumber Mat2Q →ₗ[ℚ] ℚ := state00.comp (dualSndHom ℚ Mat2Q)
  let a0 : DualNumber Mat2Q := TrivSqZeroExt.inl matX + TrivSqZeroExt.inr matX
  let a1 : DualNumber Mat2Q := TrivSqZeroExt.inl matP + TrivSqZeroExt.inr matP
  let a : Fin 2 → DualNumber Mat2Q := ![a0, a1]
  have hbool0 : IsBooleanIndependent state00 witnessSubalg :=
    isBooleanIndependent_iff.mpr fun w hne halt hw ↦ state00_alternating hne halt hw
  have hinf0 : IsInfinitesimalBooleanIndependent φ φ'
      fun i ↦ dualNonUnitalSubalgebraR (witnessSubalg i) :=
    isInfinitesimalBooleanIndependent_dualNumber_lift hbool0
  have hle : ∀ i : Fin 2,
      NonUnitalAlgebra.adjoin ℚ {a i} ≤ dualNonUnitalSubalgebraR (witnessSubalg i) := by
    intro i
    refine NonUnitalAlgebra.adjoin_le_iff.2 (Set.singleton_subset_iff.2 ?_)
    fin_cases i
    · exact ⟨trivial, trivial⟩
    · exact ⟨⟨1, by simp [a, a1]⟩, ⟨1, by simp [a, a1]⟩⟩
  refine ⟨φ, φ', a, by simp [φ, state00_apply], by simp [φ', dualSndHom_apply, state00_apply],
    ?_, ?_, hinf0.mono hle, ?_, ?_⟩
  · intro hzero
    have h1 := LinearMap.congr_fun hzero (TrivSqZeroExt.inr 1)
    simp [φ', dualSndHom_apply, state00_apply] at h1
  · intro hcomm
    have h01 := congrArg (fun z : DualNumber Mat2Q ↦ z.fst 0 1) hcomm
    simp [a, a0, a1, matX, matP, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, infBooleanCumulant_pair φ φ' _ (show (0 : Fin 2) < 1 by decide)]
    have hX00 : matX 0 0 = 0 := by simp [matX]
    have hX2 : (matX * matX) 0 0 = 1 := by
      simp [matX, Matrix.mul_apply, Fin.sum_univ_two]
    simp [φ, φ', dualSndHom_apply, state00_apply, a, a0, hX00, hX2]
    norm_num
  · intro hfree
    have hfree0 : IsFreelyIndependentElements state00 ![matX, matP] := by
      have hm := hfree.isFreelyIndependentElements.map (TrivSqZeroExt.fstHom ℚ Mat2Q Mat2Q) rfl
      have hcomp : ((TrivSqZeroExt.fstHom ℚ Mat2Q Mat2Q) ∘ a) = ![matX, matP] := by
        funext i
        fin_cases i <;> simp [a, a0, a1]
      rwa [hcomp] at hm
    let b1 : Mat2Q := matP - 1
    have hb1_mem : b1 ∈ Algebra.adjoin ℚ ({matP} : Set Mat2Q) :=
      sub_mem (Algebra.self_mem_adjoin_singleton ℚ _) (Subalgebra.one_mem _)
    have hx_mem : matX ∈ Algebra.adjoin ℚ ({matX} : Set Mat2Q) :=
      Algebra.self_mem_adjoin_singleton ℚ _
    let w : List (Fin 2 × Mat2Q) := [(0, matX), (1, b1), (0, matX)]
    have hz := (isFreelyIndependent_iff.mp (isFreelyIndependentElements_iff.mp hfree0))
      w (by simp [w]) (by decide)
      (by
        simp only [w, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl)
        exacts [hx_mem, hb1_mem, hx_mem])
      (by
        simp only [w, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;> simp [state00_apply, matX, b1, matP])
    have heval : state00 (w.map Prod.snd).prod = -1 := by
      rw [state00_apply]
      simp [w, b1, matX, matP, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heval] at hz
    norm_num at hz

/-- Separation witness on `Polynomial ℚ`: `φ = Polynomial.lcoeff ℚ 0` and
`φ' = Polynomial.lcoeff ℚ 2` satisfy `φ 1 = 1`, `φ' 1 = 0`, and ordinary
`IsBooleanIndependent φ (fun _ : Fin 2 ↦ ⊤)`, yet fail
`IsInfinitesimalBooleanIndependent φ φ' (fun _ : Fin 2 ↦ ⊤)` with nonzero infinitesimal Boolean
cumulant `infBooleanCumulant φ φ' (fun _ : Fin 2 ↦ Polynomial.X) univ = 1`. -/
theorem exists_isBooleanIndependent_and_not_isInfinitesimalBooleanIndependent :
    ∃ (φ φ' : Polynomial ℚ →ₗ[ℚ] ℚ) (I : Fin 2 → NonUnitalSubalgebra ℚ (Polynomial ℚ)),
      φ 1 = 1 ∧ φ' 1 = 0 ∧ IsBooleanIndependent φ I ∧
      ¬ IsInfinitesimalBooleanIndependent φ φ' I ∧
      infBooleanCumulant φ φ' (fun _ : Fin 2 ↦ Polynomial.X) univ = 1 := by
  let φ : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 0
  let φ' : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 2
  let I : Fin 2 → NonUnitalSubalgebra ℚ (Polynomial ℚ) := fun _ ↦ ⊤
  have hmul : ∀ l : List (Polynomial ℚ), φ l.prod = (l.map φ).prod := by
    intro l
    induction l with
    | nil => simp [φ]
    | cons p ps ih =>
      simp only [List.prod_cons, List.map_cons]
      change (p * ps.prod).coeff 0 = p.coeff 0 * (ps.map φ).prod
      rw [Polynomial.mul_coeff_zero, ← ih]
      rfl
  refine ⟨φ, φ', I, by simp [φ], by simp [φ', Polynomial.coeff_one],
    isBooleanIndependent_iff.mpr fun w _ _ _ ↦ by
      simpa [List.map_map, Function.comp_def] using hmul (w.map Prod.snd), ?_, ?_⟩
  · intro hinf
    have hX := hinf.apply'_mul_of_ne (i := 0) (j := 1) (by decide)
      (a := Polynomial.X) (b := Polynomial.X) trivial trivial
    simp [φ, φ', ← sq] at hX
  · have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, infBooleanCumulant_pair φ φ' _ (show (0 : Fin 2) < 1 by decide)]
    simp [φ, φ', ← sq]

end Witnesses

end PaperLib.ProbabilityTheory
