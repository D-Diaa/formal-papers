module

public import PaperLib.Analysis.OperatorAlgebras.CompactQuantumGroups.WeingartenPositivity
public import PaperLib.Analysis.OperatorAlgebras.WoronowiczHaar
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Algebra.Star.StarPolynomial
import TauCeti.Analysis.StarAlgebra.GNS.Bounded

/-!
# Easiness of Wang's Free Orthogonal and Free Unitary Quantum Groups

This module proves the reverse fixed-space inclusions (Banica–Speicher easiness) for Wang's
universal free orthogonal quantum groups `O_N^+` (`FreeOrthogonalWoronowicz N`) and free unitary
quantum groups `U_N^+` (`FreeUnitaryWoronowicz N`) for every `N : ℕ`, under standard Lean axioms.

## Main results

- `PaperLib.CStarAlgebra.freeOrthogonal_fixedSpace_le_invPartSpan`: for every `N, k : ℕ` and
  coloring `c : Fin k → Bool`, every fixed vector of
  `(FreeOrthogonalWoronowicz N).coloredTensorCorep c` lies in the uncolored noncrossing pairing
  span `invPartSpan N id (fun _ ↦ ())`.
- `PaperLib.CStarAlgebra.freeUnitary_fixedSpace_le_invPartSpan`: for every `N, k : ℕ` and coloring
  `c : Fin k → Bool`, every fixed vector of `(FreeUnitaryWoronowicz N).coloredTensorCorep c`
  lies in the bipartite noncrossing pairing span `invPartSpan N Bool.not c`.

## References

- S. Wang, *Free products of compact quantum groups*,
  Commun. Math. Phys. **167** (1995), 671–692.
- T. Banica, *Théorie des représentations du groupe quantique compact libre $O(n)$*,
  C. R. Acad. Sci. Paris Sér. I Math. **322** (1996), 241–244.
- T. Banica, *Le groupe quantique compact libre $U(n)$*,
  Commun. Math. Phys. **190** (1997), 143–172.
- T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*,
  Adv. Math. **222** (2009), 1461–1501.
-/

public section

open CStarAlgebra

namespace PaperLib.CStarAlgebra

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

/-! ### Part 1: Uniform GNS Weingarten Model for `N ≥ 2` -/

private abbrev Word (N : ℕ) : Type :=
  List ((Fin N × Fin N) × Bool)

private abbrev StarPoly (N : ℕ) : Type :=
  TauCeti.StarPolynomial ℂ (Fin N × Fin N)

private noncomputable def toWordAlg (N : ℕ) :
    StarPoly N ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid ((Fin N × Fin N) × Bool)) :=
  (TauCeti.StarPolynomial.toFreeAlgebra ℂ (Fin N × Fin N)).trans
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := (Fin N × Fin N) × Bool))

private noncomputable def wordMonomial {N : ℕ} (w : Word N) : StarPoly N :=
  (w.map (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)))).prod

private def starWord {N : ℕ} (w : Word N) : Word N :=
  w.reverse.map fun p ↦ (p.1, !p.2)

private def wordCol {N : ℕ} {α : Type*} (color : Bool → α) (w : Word N) : Fin w.length → α :=
  fun t ↦ color (w.get t).2

private def wordLeft {N : ℕ} (w : Word N) : Fin w.length → Fin N :=
  fun t ↦ (w.get t).1.1

private def wordRight {N : ℕ} (w : Word N) : Fin w.length → Fin N :=
  fun t ↦ (w.get t).1.2

private noncomputable def wordEval (N : ℕ) {α : Type*} (inv : α → α) (color : Bool → α)
    (w : Word N) : ℂ :=
  ⟪EuclideanSpace.single (wordLeft w) (1 : ℂ),
    (invPartSpan N inv (wordCol color w)).starProjection
      (EuclideanSpace.single (wordRight w) (1 : ℂ))⟫_ℂ

private theorem wordMonomial_nil {N : ℕ} : wordMonomial ([] : Word N) = 1 :=
  rfl

private theorem wordMonomial_cons {N : ℕ} (x : (Fin N × Fin N) × Bool) (w : Word N) :
    wordMonomial (x :: w) =
      TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) x * wordMonomial w :=
  rfl

private theorem wordMonomial_append {N : ℕ} (w₁ w₂ : Word N) :
    wordMonomial (w₁ ++ w₂) = wordMonomial w₁ * wordMonomial w₂ := by
  simp [wordMonomial]

private theorem toWordAlg_withStar {N : ℕ} (x : (Fin N × Fin N) × Bool) :
    toWordAlg N (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) x) =
      MonoidAlgebra.single (FreeMonoid.of x) 1 := by
  rcases x with ⟨p, b⟩
  cases b
  · simp [toWordAlg, TauCeti.StarPolynomial.withStar_mk_false,
      TauCeti.StarPolynomial.toFreeAlgebra_X, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
      MonoidAlgebra.of_apply]
  · simp [toWordAlg, TauCeti.StarPolynomial.withStar_mk_true,
      TauCeti.StarPolynomial.toFreeAlgebra_star_X, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
      MonoidAlgebra.of_apply]

private theorem toWordAlg_wordMonomial {N : ℕ} (w : Word N) :
    toWordAlg N (wordMonomial w) = MonoidAlgebra.single (FreeMonoid.ofList w) 1 := by
  induction w with
  | nil =>
    change toWordAlg N 1 = MonoidAlgebra.single 1 1
    rw [map_one]
    rfl
  | cons x ws ih =>
    rw [wordMonomial_cons, map_mul, toWordAlg_withStar, ih, MonoidAlgebra.single_mul_single,
      one_mul]
    rfl

private theorem star_withStar_X {N : ℕ} (x : (Fin N × Fin N) × Bool) :
    star (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) x) =
      TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) (x.1, !x.2) := by
  rcases x with ⟨p, b⟩
  cases b <;> simp [TauCeti.StarPolynomial.withStar_mk_false,
    TauCeti.StarPolynomial.withStar_mk_true]

private theorem star_wordMonomial {N : ℕ} (w : Word N) :
    star (wordMonomial w) = wordMonomial (starWord w) := by
  induction w with
  | nil => simp [wordMonomial, starWord]
  | cons x ws ih =>
    rw [wordMonomial_cons, star_mul, ih, star_withStar_X]
    have hsw : starWord (x :: ws) = starWord ws ++ [(x.1, !x.2)] := by
      simp [starWord]
    rw [hsw, wordMonomial_append]
    simp [wordMonomial]

private theorem eq_sum_wordMonomial {N : ℕ} (p : StarPoly N) :
    p = ∑ m ∈ (toWordAlg N p).coeff.support,
      ((toWordAlg N p).coeff m) • wordMonomial m.toList := by
  apply (toWordAlg N).injective
  apply (MonoidAlgebra.coeffLinearEquiv (R := ℂ) (S := ℂ)
    (M := FreeMonoid ((Fin N × Fin N) × Bool))).injective
  rw [map_sum, map_sum]
  have hterm : ∀ m ∈ (toWordAlg N p).coeff.support,
      MonoidAlgebra.coeffLinearEquiv (R := ℂ) (S := ℂ)
        (M := FreeMonoid ((Fin N × Fin N) × Bool))
        (toWordAlg N (((toWordAlg N p).coeff m) • wordMonomial m.toList)) =
        Finsupp.single m ((toWordAlg N p).coeff m) := fun m _ ↦ by
    rw [map_smul, toWordAlg_wordMonomial, FreeMonoid.ofList_toList, map_smul]
    ext g
    change ((toWordAlg N p).coeff m) * (MonoidAlgebra.single m (1 : ℂ)).coeff g =
      Finsupp.single m ((toWordAlg N p).coeff m) g
    by_cases hmg : m = g <;> simp [MonoidAlgebra.coeff_single, hmg]
  rw [Finset.sum_congr rfl hterm]
  exact (Finsupp.sum_single (toWordAlg N p).coeff).symm

private theorem inner_starProjection_invPartSpan_cast (N : ℕ) {α : Type*} (inv : α → α)
    {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (c₁ : Fin k₁ → α) (c₂ : Fin k₂ → α) (hc : ∀ t : Fin k₁, c₁ t = c₂ (Fin.cast h t))
    (i₁ : Fin k₁ → Fin N) (i₂ : Fin k₂ → Fin N) (hi : ∀ t : Fin k₁, i₁ t = i₂ (Fin.cast h t))
    (j₁ : Fin k₁ → Fin N) (j₂ : Fin k₂ → Fin N) (hj : ∀ t : Fin k₁, j₁ t = j₂ (Fin.cast h t)) :
    ⟪EuclideanSpace.single i₁ (1 : ℂ),
      (invPartSpan N inv c₁).starProjection (EuclideanSpace.single j₁ (1 : ℂ))⟫_ℂ =
    ⟪EuclideanSpace.single i₂ (1 : ℂ),
      (invPartSpan N inv c₂).starProjection (EuclideanSpace.single j₂ (1 : ℂ))⟫_ℂ := by
  subst h
  have hc' : c₁ = c₂ := funext hc
  have hi' : i₁ = i₂ := funext hi
  have hj' : j₁ = j₂ := funext hj
  subst hc' hi' hj'
  rfl

private theorem bot_mem_invPairings_zero {α : Type*} (inv : α → α) (c : Fin 0 → α) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin 0))) ∈ invPairings inv c := by
  have hparts : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ := by
    rw [Finpartition.parts_bot]
    rfl
  rw [mem_invPairings, isInvPairing_iff]
  refine ⟨Finpartition.isNoncrossing_iff.mpr fun B hB ↦ ?_,
    Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun {a b} hab ↦ ?_⟩
  · rw [hparts] at hB; exact (Finset.notMem_empty _ hB).elim
  · rw [hparts] at hB; exact (Finset.notMem_empty _ hB).elim
  · rw [hparts] at hab; exact (Finset.notMem_empty _ hab).elim

private theorem invPartVec_bot_zero (N : ℕ) (i : Fin 0 → Fin N) :
    invPartVec N (⊥ : Finpartition (Finset.univ : Finset (Fin 0))) i = 1 := by
  classical
  rw [invPartVec_apply, Setoid.kroneckerDelta_def]
  simp

private theorem wordEval_nil (N : ℕ) {α : Type*} (inv : α → α) (color : Bool → α) :
    wordEval N inv color ([] : Word N) = 1 := by
  unfold wordEval
  have hsingle : EuclideanSpace.single (wordRight ([] : Word N)) (1 : ℂ) =
      invPartVec N (⊥ : Finpartition (Finset.univ : Finset (Fin 0))) := by
    ext i
    have hi : i = wordRight ([] : Word N) := funext fun t ↦ Fin.elim0 t
    rw [hi, invPartVec_bot_zero]
    simp
  have hmem : EuclideanSpace.single (wordRight ([] : Word N)) (1 : ℂ) ∈
      invPartSpan N inv (wordCol color ([] : Word N)) := by
    rw [hsingle]
    exact invPartVec_mem_invPartSpan N (bot_mem_invPairings_zero inv _)
  rw [(Submodule.starProjection_eq_self_iff).mpr hmem, EuclideanSpace.inner_single_left]
  have heq : wordRight ([] : Word N) = wordLeft ([] : Word N) := funext fun t ↦ Fin.elim0 t
  simp [heq]

private theorem wordEval_starWord_append (N : ℕ) {α : Type*} {inv : α → α}
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (w₁ w₂ : Word N) :
    wordEval N inv color (starWord w₁ ++ w₂) =
      ⟪EuclideanSpace.single (revAppend (wordLeft w₁) (wordLeft w₂)) (1 : ℂ),
        (invPartSpan N inv (invRevAppend inv (wordCol color w₁) (wordCol color w₂))).starProjection
          (EuclideanSpace.single (revAppend (wordRight w₁) (wordRight w₂)) (1 : ℂ))⟫_ℂ := by
  have hlen : (starWord w₁ ++ w₂).length = w₁.length + w₂.length := by simp [starWord]
  have hget : ∀ t : Fin (starWord w₁ ++ w₂).length,
      (starWord w₁ ++ w₂).get t =
        if ht : t.val < w₁.length then
          ((w₁.get (⟨t.val, ht⟩ : Fin w₁.length).rev).1,
            !(w₁.get (⟨t.val, ht⟩ : Fin w₁.length).rev).2)
        else
          w₂.get ⟨t.val - w₁.length, by have := t.2; omega⟩ := by
    intro t
    have hsw : (starWord w₁).length = w₁.length := by simp [starWord]
    by_cases ht : t.val < w₁.length
    · simp only [ht, ↓reduceDIte]
      rw [List.get_eq_getElem, List.getElem_append_left (hsw.symm ▸ ht)]
      simp only [starWord, List.getElem_map, List.getElem_reverse, List.get_eq_getElem,
        Fin.val_rev]
      have hidx : w₁.length - 1 - t.val = w₁.length - (t.val + 1) := by omega
      simp only [hidx]
    · simp only [ht, ↓reduceDIte]
      rw [List.get_eq_getElem, List.getElem_append_right (by omega)]
      simp only [hsw, List.get_eq_getElem]
  have hcastL : ∀ t : Fin (starWord w₁ ++ w₂).length, (ht : t.val < w₁.length) →
      Fin.cast hlen t = Fin.castAdd w₂.length ⟨t.val, ht⟩ := fun _ _ ↦ Fin.ext rfl
  have hcastR : ∀ t : Fin (starWord w₁ ++ w₂).length, (ht : ¬ t.val < w₁.length) →
      Fin.cast hlen t = Fin.natAdd w₁.length ⟨t.val - w₁.length, by have := t.2; omega⟩ :=
    fun _ _ ↦ Fin.ext (by simp; omega)
  refine inner_starProjection_invPartSpan_cast N inv hlen _ _ ?_ _ _ ?_ _ _ ?_
  · intro t
    by_cases ht : t.val < w₁.length
    · simp only [wordCol, hget t, ht, ↓reduceDIte, hcolor, hcastL t ht, invRevAppend_castAdd]
    · simp only [wordCol, hget t, ht, ↓reduceDIte, hcastR t ht, invRevAppend_natAdd]
  · intro t
    by_cases ht : t.val < w₁.length
    · simp only [wordLeft, hget t, ht, ↓reduceDIte, hcastL t ht, revAppend_castAdd]
    · simp only [wordLeft, hget t, ht, ↓reduceDIte, hcastR t ht, revAppend_natAdd]
  · intro t
    by_cases ht : t.val < w₁.length
    · simp only [wordRight, hget t, ht, ↓reduceDIte, hcastL t ht, revAppend_castAdd]
    · simp only [wordRight, hget t, ht, ↓reduceDIte, hcastR t ht, revAppend_natAdd]

private noncomputable def weingartenLin (N : ℕ) {α : Type*} (inv : α → α) (color : Bool → α) :
    StarPoly N →ₗ[ℂ] ℂ :=
  ((Finsupp.linearCombination ℂ (fun m : FreeMonoid ((Fin N × Fin N) × Bool) ↦
    wordEval N inv color m.toList)).comp
      (MonoidAlgebra.coeffLinearEquiv (R := ℂ) (S := ℂ)
        (M := FreeMonoid ((Fin N × Fin N) × Bool))).toLinearMap).comp
    (toWordAlg N).toLinearMap

private theorem weingartenLin_wordMonomial (N : ℕ) {α : Type*} (inv : α → α) (color : Bool → α)
    (w : Word N) :
    weingartenLin N inv color (wordMonomial w) = wordEval N inv color w := by
  simp only [weingartenLin, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearEquiv.coe_toLinearMap, toWordAlg_wordMonomial]
  have hsingle :
      MonoidAlgebra.coeffLinearEquiv (R := ℂ) (S := ℂ)
        (M := FreeMonoid ((Fin N × Fin N) × Bool))
        (MonoidAlgebra.single (FreeMonoid.ofList w) (1 : ℂ)) =
        Finsupp.single (FreeMonoid.ofList w) (1 : ℂ) := by
    ext g
    change (MonoidAlgebra.single (FreeMonoid.ofList w) (1 : ℂ)).coeff g =
      Finsupp.single (FreeMonoid.ofList w) (1 : ℂ) g
    simp [MonoidAlgebra.coeff_single]
  rw [hsingle, Finsupp.linearCombination_single, one_smul, FreeMonoid.toList_ofList]

private theorem weingartenLin_one (N : ℕ) {α : Type*} (inv : α → α) (color : Bool → α) :
    weingartenLin N inv color 1 = 1 := by
  rw [← wordMonomial_nil, weingartenLin_wordMonomial, wordEval_nil]

private theorem weingartenLin_star_mul_self_nonneg {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (p : StarPoly N) :
    (0 : ℂ) ≤ weingartenLin N inv color (star p * p) := by
  let s := (toWordAlg N p).coeff.support
  let c : FreeMonoid ((Fin N × Fin N) × Bool) → ℂ := fun m ↦ (toWordAlg N p).coeff m
  have hp : p = ∑ m ∈ s, c m • wordMonomial m.toList := eq_sum_wordMonomial p
  have hstar : star p = ∑ r ∈ s, star (c r) • wordMonomial (starWord r.toList) := by
    conv_lhs => rw [hp]
    rw [star_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [star_smul, star_wordMonomial]
  have hprod : star p * p = ∑ r ∈ s, ∑ t ∈ s,
      (star (c r) * c t) • wordMonomial (starWord r.toList ++ t.toList) := by
    conv_lhs => rw [hstar, hp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_mul_smul_comm, wordMonomial_append]
  rw [hprod, map_sum]
  have hsum :
      (∑ r ∈ s, weingartenLin N inv color
        (∑ t ∈ s, (star (c r) * c t) • wordMonomial (starWord r.toList ++ t.toList))) =
      ∑ r ∈ s, ∑ t ∈ s,
        star (c r) * c t *
          ⟪EuclideanSpace.single (revAppend (wordLeft r.toList) (wordLeft t.toList)) (1 : ℂ),
            (invPartSpan N inv
              (invRevAppend inv (wordCol color r.toList) (wordCol color t.toList))).starProjection
              (EuclideanSpace.single
                (revAppend (wordRight r.toList) (wordRight t.toList)) (1 : ℂ))⟫_ℂ := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [map_smul, smul_eq_mul, weingartenLin_wordMonomial,
        wordEval_starWord_append N color hcolor]
  rw [hsum]
  exact weingartenKernel_pos hN hinv s (fun r ↦ r.toList.length)
    (fun r ↦ wordCol color r.toList) (fun r ↦ wordLeft r.toList)
    (fun r ↦ wordRight r.toList) c

private noncomputable def weingartenSPF {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b)) :
    TauCeti.StarPositiveFunctional (StarPoly N) :=
  TauCeti.StarPositiveFunctional.mk (weingartenLin N inv color)
    (weingartenLin_star_mul_self_nonneg hN hinv color hcolor)

/-! ### Part 2: Adjacent Contraction Identities and Bounded GNS Representation -/

private theorem extendAdj_eq_iff {β : Type*} {m : ℕ} (p : Fin (m + 1))
    (j : Fin m → β) (r : β) (i : Fin (m + 2) → β) :
    extendAdj p j r = i ↔ i p.castSucc = i p.succ ∧ i ∘ skipAdj p = j ∧ r = i p.castSucc := by
  constructor
  · rintro rfl
    exact ⟨by simp, extendAdj_comp_skipAdj p j r, by simp⟩
  · rintro ⟨heq, hcomp, rfl⟩
    rw [← hcomp]
    exact extendAdj_eq_self p heq

private theorem capAdjCLM_single (N : ℕ) {m : ℕ} (p : Fin (m + 1)) (i : Fin (m + 2) → Fin N) :
    capAdjCLM N p (EuclideanSpace.single i (1 : ℂ)) =
      if i p.castSucc = i p.succ then EuclideanSpace.single (i ∘ skipAdj p) (1 : ℂ) else 0 := by
  ext j
  rw [capAdjCLM_apply]
  have hterm : ∀ r : Fin N,
      (EuclideanSpace.single i (1 : ℂ)) (extendAdj p j r) =
        if i p.castSucc = i p.succ ∧ i ∘ skipAdj p = j ∧ r = i p.castSucc then 1 else 0 :=
    fun r ↦ by simp only [PiLp.single_apply, extendAdj_eq_iff]
  simp_rw [hterm]
  by_cases h1 : i p.castSucc = i p.succ
  · by_cases h2 : i ∘ skipAdj p = j
    · simp only [h1, h2, ↓reduceIte, true_and, PiLp.single_apply]
      rw [Finset.sum_eq_single (i p.castSucc) (fun r _ hr ↦ by simp [h1 ▸ hr])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [h1]
    · simp only [h1, h2, ↓reduceIte, true_and, false_and, Finset.sum_const_zero, PiLp.single_apply]
      simp [Ne.symm h2]
  · simp [h1]

private theorem cupAdjCLM_single (N : ℕ) {m : ℕ} (p : Fin (m + 1)) (j : Fin m → Fin N) :
    cupAdjCLM N p (EuclideanSpace.single j (1 : ℂ)) =
      ∑ r : Fin N, EuclideanSpace.single (extendAdj p j r) (1 : ℂ) := by
  ext i
  rw [cupAdjCLM_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ r : Fin N,
      (EuclideanSpace.single (extendAdj p j r) (1 : ℂ)) i =
        if i p.castSucc = i p.succ ∧ i ∘ skipAdj p = j ∧ r = i p.castSucc then 1 else 0 :=
    fun r ↦ by simp only [PiLp.single_apply, eq_comm (a := i), extendAdj_eq_iff]
  simp_rw [hterm]
  by_cases h1 : i p.castSucc = i p.succ
  · by_cases h2 : i ∘ skipAdj p = j
    · simp only [h1, h2, ↓reduceIte, true_and, PiLp.single_apply]
      rw [Finset.sum_eq_single (i p.castSucc) (fun r _ hr ↦ by simp [h1 ▸ hr])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [h1]
    · simp [h1, h2]
  · simp [h1]

private def insertTwo {γ : Type*} {m : ℕ} (p : Fin (m + 1)) (f : Fin m → γ) (a b : γ) :
    Fin (m + 2) → γ :=
  fun x ↦
    if hx1 : x.val < p.val then f ⟨x.val, by omega⟩
    else if hx2 : x.val = p.val then a
    else if hx3 : x.val = p.val + 1 then b
    else f ⟨x.val - 2, by omega⟩

private theorem insertTwo_castSucc {γ : Type*} {m : ℕ} (p : Fin (m + 1)) (f : Fin m → γ)
    (a b : γ) : insertTwo p f a b p.castSucc = a := by
  simp [insertTwo]

private theorem insertTwo_succ {γ : Type*} {m : ℕ} (p : Fin (m + 1)) (f : Fin m → γ)
    (a b : γ) : insertTwo p f a b p.succ = b := by
  simp [insertTwo]

private theorem insertTwo_comp_skipAdj {γ : Type*} {m : ℕ} (p : Fin (m + 1)) (f : Fin m → γ)
    (a b : γ) : insertTwo p f a b ∘ skipAdj p = f := by
  funext t
  simp only [Function.comp_apply, insertTwo, val_skipAdj]
  by_cases ht : t.val < p.val
  · simp [ht]
  · have h1 : ¬ (t.val + 2 < p.val) := by omega
    have h2 : ¬ (t.val + 2 = p.val) := by omega
    have h3 : ¬ (t.val + 2 = p.val + 1) := by omega
    simp [ht, h1, h2, h3]

private theorem insertTwo_self_eq_extendAdj {γ : Type*} {m : ℕ} (p : Fin (m + 1)) (f : Fin m → γ)
    (r : γ) : insertTwo p f r r = extendAdj p f r := by
  have heq : insertTwo p f r r p.castSucc = insertTwo p f r r p.succ := by
    rw [insertTwo_castSucc, insertTwo_succ]
  have hself := extendAdj_eq_self p heq
  rw [insertTwo_comp_skipAdj, insertTwo_castSucc] at hself
  exact hself.symm

private theorem list_get_insert_pair_map {δ γ : Type*} (w₁ w₂ : List δ) (a b : δ) (g : δ → γ)
    (hlen : (w₁ ++ [a, b] ++ w₂).length = (w₁ ++ w₂).length + 2)
    (t : Fin (w₁ ++ [a, b] ++ w₂).length) :
    g ((w₁ ++ [a, b] ++ w₂).get t) =
      insertTwo ⟨w₁.length, by simp⟩ (fun x ↦ g ((w₁ ++ w₂).get x)) (g a) (g b)
        (Fin.cast hlen t) := by
  have hab_len : (w₁ ++ [a, b]).length = w₁.length + 2 := by simp
  simp only [insertTwo, Fin.val_cast]
  by_cases h1 : t.val < w₁.length
  · simp only [h1, ↓reduceDIte, List.get_eq_getElem]
    rw [List.getElem_append_left (by omega), List.getElem_append_left h1,
      List.getElem_append_left h1]
  · by_cases h2 : t.val = w₁.length
    · simp only [h2, ↓reduceDIte, List.get_eq_getElem]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp
    · by_cases h3 : t.val = w₁.length + 1
      · simp only [h3, ↓reduceDIte, List.get_eq_getElem]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp
      · simp only [h1, h2, h3, ↓reduceDIte, List.get_eq_getElem]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        congr 2; omega

private theorem wordEval_sum_row_contraction (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) (color : Bool → α)
    (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (w₁ w₂ : Word N) (b : Bool) (i j : Fin N) :
    ∑ r : Fin N, wordEval N inv color (w₁ ++ [((i, r), b), ((j, r), !b)] ++ w₂) =
      (if i = j then 1 else 0) * wordEval N inv color (w₁ ++ w₂) := by
  let p : Fin ((w₁ ++ w₂).length + 1) := ⟨w₁.length, by simp⟩
  let c := insertTwo p (wordCol color (w₁ ++ w₂)) (color b) (color (!b))
  let L := insertTwo p (wordLeft (w₁ ++ w₂)) i j
  have hc_adj : c p.castSucc = inv (c p.succ) := by
    simp only [c, insertTwo_castSucc, insertTwo_succ, hcolor]
    exact (hinv _).symm
  have hterm : ∀ r : Fin N,
      wordEval N inv color (w₁ ++ [((i, r), b), ((j, r), !b)] ++ w₂) =
        ⟪EuclideanSpace.single L (1 : ℂ),
          (invPartSpan N inv c).starProjection
            (EuclideanSpace.single (extendAdj p (wordRight (w₁ ++ w₂)) r) (1 : ℂ))⟫_ℂ := by
    intro r
    have hlen : (w₁ ++ [((i, r), b), ((j, r), !b)] ++ w₂).length = (w₁ ++ w₂).length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [← insertTwo_self_eq_extendAdj]
    exact inner_starProjection_invPartSpan_cast N inv hlen _ _
      (list_get_insert_pair_map w₁ w₂ _ _ (fun x ↦ color x.2) hlen) _ _
      (list_get_insert_pair_map w₁ w₂ _ _ (fun x ↦ x.1.1) hlen) _ _
      (list_get_insert_pair_map w₁ w₂ _ _ (fun x ↦ x.1.2) hlen)
  simp_rw [hterm]
  rw [← inner_sum, ← map_sum, ← cupAdjCLM_single, ← ContinuousLinearMap.comp_apply,
    starProjection_comp_cupAdjCLM N hinv hc_adj, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_cupAdjCLM, capAdjCLM_single]
  simp only [L, c, insertTwo_castSucc, insertTwo_succ, insertTwo_comp_skipAdj]
  by_cases hij : i = j
  · simp [hij, wordEval]
  · simp [hij]

private theorem wordEval_sum_col_contraction (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) (color : Bool → α)
    (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (w₁ w₂ : Word N) (b : Bool) (i j : Fin N) :
    ∑ r : Fin N, wordEval N inv color (w₁ ++ [((r, i), b), ((r, j), !b)] ++ w₂) =
      (if i = j then 1 else 0) * wordEval N inv color (w₁ ++ w₂) := by
  let p : Fin ((w₁ ++ w₂).length + 1) := ⟨w₁.length, by simp⟩
  let c := insertTwo p (wordCol color (w₁ ++ w₂)) (color b) (color (!b))
  let R := insertTwo p (wordRight (w₁ ++ w₂)) i j
  have hc_adj : c p.castSucc = inv (c p.succ) := by
    simp only [c, insertTwo_castSucc, insertTwo_succ, hcolor]
    exact (hinv _).symm
  have hterm : ∀ r : Fin N,
      wordEval N inv color (w₁ ++ [((r, i), b), ((r, j), !b)] ++ w₂) =
        ⟪EuclideanSpace.single (extendAdj p (wordLeft (w₁ ++ w₂)) r) (1 : ℂ),
          (invPartSpan N inv c).starProjection (EuclideanSpace.single R (1 : ℂ))⟫_ℂ := by
    intro r
    have hlen : (w₁ ++ [((r, i), b), ((r, j), !b)] ++ w₂).length = (w₁ ++ w₂).length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [← insertTwo_self_eq_extendAdj]
    exact inner_starProjection_invPartSpan_cast N inv hlen _ _
      (list_get_insert_pair_map w₁ w₂ _ _ (fun x ↦ color x.2) hlen) _ _
      (list_get_insert_pair_map w₁ w₂ _ _ (fun x ↦ x.1.1) hlen) _ _
      (list_get_insert_pair_map w₁ w₂ _ _ (fun x ↦ x.1.2) hlen)
  simp_rw [hterm]
  rw [← sum_inner, ← cupAdjCLM_single, ← adjoint_capAdjCLM,
    ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
    capAdjCLM_comp_starProjection N hinv hc_adj, ContinuousLinearMap.comp_apply,
    capAdjCLM_single]
  simp only [R, c, insertTwo_castSucc, insertTwo_succ, insertTwo_comp_skipAdj]
  by_cases hij : i = j
  · simp [hij, wordEval]
  · simp [hij]

private theorem list_get_replace_mid {δ γ : Type*} (w₁ w₂ : List δ) (a b : δ) (g : δ → γ)
    (hg : g a = g b) (hlen : (w₁ ++ [a] ++ w₂).length = (w₁ ++ [b] ++ w₂).length)
    (t : Fin (w₁ ++ [a] ++ w₂).length) :
    g ((w₁ ++ [a] ++ w₂).get t) = g ((w₁ ++ [b] ++ w₂).get (Fin.cast hlen t)) := by
  simp only [List.get_eq_getElem, Fin.val_cast]
  by_cases h1 : t.val < w₁.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1,
      List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
  · by_cases h2 : t.val = w₁.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp [h2, hg]
    · rw [List.getElem_append_right (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_singleton]

private theorem wordEval_selfAdjoint_eq (N : ℕ) {α : Type*} (inv : α → α) (color : Bool → α)
    (hsa : color false = color true) (w₁ w₂ : Word N) (i j : Fin N) :
    wordEval N inv color (w₁ ++ [((i, j), true)] ++ w₂) =
      wordEval N inv color (w₁ ++ [((i, j), false)] ++ w₂) := by
  have hlen : (w₁ ++ [((i, j), true)] ++ w₂).length = (w₁ ++ [((i, j), false)] ++ w₂).length := by
    simp
  exact inner_starProjection_invPartSpan_cast N inv hlen _ _
    (list_get_replace_mid w₁ w₂ ((i, j), true) ((i, j), false) (fun x ↦ color x.2) hsa.symm hlen)
    _ _ (list_get_replace_mid w₁ w₂ ((i, j), true) ((i, j), false) (fun x ↦ x.1.1) rfl hlen)
    _ _ (list_get_replace_mid w₁ w₂ ((i, j), true) ((i, j), false) (fun x ↦ x.1.2) rfl hlen)

private theorem weingartenLin_mul_eq_zero_of_wordMonomial {N : ℕ} {α : Type*} (inv : α → α)
    (color : Bool → α) {R : StarPoly N}
    (hR : ∀ w₁ w₂ : Word N,
      weingartenLin N inv color (wordMonomial w₁ * R * wordMonomial w₂) = 0)
    (x y : StarPoly N) :
    weingartenLin N inv color (x * R * y) = 0 := by
  have hspan : Submodule.span ℂ (Set.range (wordMonomial (N := N))) = ⊤ :=
    TauCeti.StarPolynomial.span_range_list_prod_withStar
  have hright : ∀ (w₁ : Word N) (y : StarPoly N),
      weingartenLin N inv color (wordMonomial w₁ * R * y) = 0 := by
    intro w₁ y
    have hy : y ∈ Submodule.span ℂ (Set.range (wordMonomial (N := N))) := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => rcases hz with ⟨w₂, rfl⟩; exact hR w₁ w₂
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add, map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [mul_smul_comm, map_smul, hu, smul_zero]
  have hx : x ∈ Submodule.span ℂ (Set.range (wordMonomial (N := N))) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz => rcases hz with ⟨w₁, rfl⟩; exact hright w₁ y
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul, add_mul, map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [smul_mul_assoc, smul_mul_assoc, map_smul, hu, smul_zero]

private theorem weingartenLin_row_rel_eq_zero {N : ℕ} {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) (color : Bool → α)
    (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (b : Bool) (i j : Fin N) (x y : StarPoly N) :
    weingartenLin N inv color
      (x * ((∑ r : Fin N,
          TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((i, r), b) *
          TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((j, r), !b)) -
        if i = j then 1 else 0) * y) = 0 := by
  refine weingartenLin_mul_eq_zero_of_wordMonomial inv color (fun w₁ w₂ ↦ ?_) x y
  rw [mul_sub, sub_mul, map_sub, Finset.mul_sum, Finset.sum_mul, map_sum]
  have hterm : ∀ r : Fin N,
      weingartenLin N inv color
        (wordMonomial w₁ *
          (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((i, r), b) *
            TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((j, r), !b)) *
          wordMonomial w₂) =
        wordEval N inv color (w₁ ++ [((i, r), b), ((j, r), !b)] ++ w₂) := fun r ↦ by
    have hmw :
        wordMonomial w₁ *
          (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((i, r), b) *
            TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((j, r), !b)) *
          wordMonomial w₂ =
        wordMonomial (w₁ ++ [((i, r), b), ((j, r), !b)] ++ w₂) := by
      simp [wordMonomial, mul_assoc]
    rw [hmw, weingartenLin_wordMonomial]
  simp_rw [hterm, wordEval_sum_row_contraction N hinv color hcolor]
  by_cases hij : i = j
  · simp [hij, ← wordMonomial_append, weingartenLin_wordMonomial]
  · simp [hij]

private theorem weingartenLin_col_rel_eq_zero {N : ℕ} {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) (color : Bool → α)
    (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (b : Bool) (i j : Fin N) (x y : StarPoly N) :
    weingartenLin N inv color
      (x * ((∑ r : Fin N,
          TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((r, i), b) *
          TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((r, j), !b)) -
        if i = j then 1 else 0) * y) = 0 := by
  refine weingartenLin_mul_eq_zero_of_wordMonomial inv color (fun w₁ w₂ ↦ ?_) x y
  rw [mul_sub, sub_mul, map_sub, Finset.mul_sum, Finset.sum_mul, map_sum]
  have hterm : ∀ r : Fin N,
      weingartenLin N inv color
        (wordMonomial w₁ *
          (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((r, i), b) *
            TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((r, j), !b)) *
          wordMonomial w₂) =
        wordEval N inv color (w₁ ++ [((r, i), b), ((r, j), !b)] ++ w₂) := fun r ↦ by
    have hmw :
        wordMonomial w₁ *
          (TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((r, i), b) *
            TauCeti.StarPolynomial.withStar (TauCeti.StarPolynomial.X (R := ℂ)) ((r, j), !b)) *
          wordMonomial w₂ =
        wordMonomial (w₁ ++ [((r, i), b), ((r, j), !b)] ++ w₂) := by
      simp [wordMonomial, mul_assoc]
    rw [hmw, weingartenLin_wordMonomial]
  simp_rw [hterm, wordEval_sum_col_contraction N hinv color hcolor]
  by_cases hij : i = j
  · simp [hij, ← wordMonomial_append, weingartenLin_wordMonomial]
  · simp [hij]

private theorem weingartenLin_sa_rel_eq_zero {N : ℕ} {α : Type*} (inv : α → α)
    (color : Bool → α) (hsa : color false = color true)
    (i j : Fin N) (x y : StarPoly N) :
    weingartenLin N inv color
      (x * (star (TauCeti.StarPolynomial.X (R := ℂ) (i, j)) -
        TauCeti.StarPolynomial.X (R := ℂ) (i, j)) * y) = 0 := by
  refine weingartenLin_mul_eq_zero_of_wordMonomial inv color (fun w₁ w₂ ↦ ?_) x y
  rw [mul_sub, sub_mul, map_sub]
  have h1 : wordMonomial w₁ * star (TauCeti.StarPolynomial.X (R := ℂ) (i, j)) * wordMonomial w₂ =
      wordMonomial (w₁ ++ [((i, j), true)] ++ w₂) := by
    simp [wordMonomial, TauCeti.StarPolynomial.withStar_mk_true, mul_assoc]
  have h2 : wordMonomial w₁ * TauCeti.StarPolynomial.X (R := ℂ) (i, j) * wordMonomial w₂ =
      wordMonomial (w₁ ++ [((i, j), false)] ++ w₂) := by
    simp [wordMonomial, TauCeti.StarPolynomial.withStar_mk_false, mul_assoc]
  rw [h1, h2, weingartenLin_wordMonomial, weingartenLin_wordMonomial,
    wordEval_selfAdjoint_eq N inv color hsa, sub_self]

private theorem weingartenSPF_continuous_leftMul {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (a : StarPoly N) :
    Continuous ((weingartenSPF hN hinv color hcolor).leftMul a) := by
  let φ := weingartenSPF hN hinv color hcolor
  refine φ.continuous_leftMul_of_adjoin_eq_top TauCeti.StarPolynomial.adjoin_range_X ?_ a
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [φ.continuous_leftMul_iff]
  refine ⟨1, zero_le_one, fun b ↦ ?_⟩
  simp only [Complex.ofReal_one, one_pow, one_mul]
  have hsum_eq :
      ∑ r : Fin N, φ (star b * star (TauCeti.StarPolynomial.X (R := ℂ) (r, j)) *
        TauCeti.StarPolynomial.X (R := ℂ) (r, j) * b) = φ (star b * b) := by
    have h0 := weingartenLin_col_rel_eq_zero hinv color hcolor true j j (star b) b
    simp only [↓reduceIte, Bool.not_true, TauCeti.StarPolynomial.withStar_mk_true,
      TauCeti.StarPolynomial.withStar_mk_false] at h0
    rw [mul_sub, sub_mul, mul_one, map_sub, Finset.mul_sum, Finset.sum_mul, map_sum] at h0
    have hsub := sub_eq_zero.mp h0
    simpa only [φ, weingartenSPF, TauCeti.StarPositiveFunctional.mk_apply, mul_assoc] using hsub
  have hdiff : φ (star b * b) -
      φ (star b * star (TauCeti.StarPolynomial.X (R := ℂ) (i, j)) *
        TauCeti.StarPolynomial.X (R := ℂ) (i, j) * b) =
      ∑ r ∈ Finset.univ.erase i,
        φ (star (TauCeti.StarPolynomial.X (R := ℂ) (r, j) * b) *
          (TauCeti.StarPolynomial.X (R := ℂ) (r, j) * b)) := by
    rw [← hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [star_mul, mul_assoc]
  rw [← sub_nonneg, hdiff]
  exact Finset.sum_nonneg fun r _ ↦ φ.square_nonneg _

private noncomputable def weingartenRep {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b)) :
    StarPoly N →⋆ₐ[ℂ]
      ((weingartenSPF hN hinv color hcolor).HilbertGNS →L[ℂ]
        (weingartenSPF hN hinv color hcolor).HilbertGNS) :=
  (weingartenSPF hN hinv color hcolor).boundedRepresentation
    (weingartenSPF_continuous_leftMul hN hinv color hcolor)

private theorem weingartenRep_eq_zero_of_mul_eq_zero {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    {R : StarPoly N}
    (hR : ∀ x y : StarPoly N, weingartenLin N inv color (x * R * y) = 0) :
    weingartenRep hN hinv color hcolor R = 0 := by
  let φ := weingartenSPF hN hinv color hcolor
  apply φ.hilbertClassMap_clm_ext
  intro b
  rw [weingartenRep, φ.boundedRepresentation_hilbertClassMap, zero_apply,
    φ.hilbertClassMap_eq_zero_iff]
  change weingartenLin N inv color (star (R * b) * (R * b)) = 0
  simpa only [star_mul, mul_assoc] using hR (star b * star R) b

private noncomputable def weingartenMat {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b)) :
    Matrix (Fin N) (Fin N)
      ((weingartenSPF hN hinv color hcolor).HilbertGNS →L[ℂ]
        (weingartenSPF hN hinv color hcolor).HilbertGNS) :=
  Matrix.of fun i j ↦ weingartenRep hN hinv color hcolor (TauCeti.StarPolynomial.X (i, j))

private theorem weingartenMat_biunitary_eqs {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b)) :
    let v := weingartenMat hN hinv color hcolor
    (∀ i j : Fin N, ∑ k : Fin N, star (v k i) * v k j = if i = j then 1 else 0) ∧
    (∀ i j : Fin N, ∑ k : Fin N, v i k * star (v j k) = if i = j then 1 else 0) ∧
    (∀ i j : Fin N, ∑ k : Fin N, v k i * star (v k j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin N, ∑ k : Fin N, star (v i k) * v j k = if i = j then 1 else 0) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h0 := weingartenRep_eq_zero_of_mul_eq_zero hN hinv color hcolor
      (weingartenLin_col_rel_eq_zero hinv color hcolor true i j)
    simp only [Bool.not_true, TauCeti.StarPolynomial.withStar_mk_true,
      TauCeti.StarPolynomial.withStar_mk_false, map_sub, map_sum, map_mul, map_star,
      apply_ite (weingartenRep hN hinv color hcolor), map_one, map_zero] at h0
    exact sub_eq_zero.mp h0
  · have h0 := weingartenRep_eq_zero_of_mul_eq_zero hN hinv color hcolor
      (weingartenLin_row_rel_eq_zero hinv color hcolor false i j)
    simp only [Bool.not_false, TauCeti.StarPolynomial.withStar_mk_true,
      TauCeti.StarPolynomial.withStar_mk_false, map_sub, map_sum, map_mul, map_star,
      apply_ite (weingartenRep hN hinv color hcolor), map_one, map_zero] at h0
    exact sub_eq_zero.mp h0
  · have h0 := weingartenRep_eq_zero_of_mul_eq_zero hN hinv color hcolor
      (weingartenLin_col_rel_eq_zero hinv color hcolor false i j)
    simp only [Bool.not_false, TauCeti.StarPolynomial.withStar_mk_true,
      TauCeti.StarPolynomial.withStar_mk_false, map_sub, map_sum, map_mul, map_star,
      apply_ite (weingartenRep hN hinv color hcolor), map_one, map_zero] at h0
    exact sub_eq_zero.mp h0
  · have h0 := weingartenRep_eq_zero_of_mul_eq_zero hN hinv color hcolor
      (weingartenLin_row_rel_eq_zero hinv color hcolor true i j)
    simp only [Bool.not_true, TauCeti.StarPolynomial.withStar_mk_true,
      TauCeti.StarPolynomial.withStar_mk_false, map_sub, map_sum, map_mul, map_star,
      apply_ite (weingartenRep hN hinv color hcolor), map_one, map_zero] at h0
    exact sub_eq_zero.mp h0

private theorem weingartenMat_star_eq {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (hsa : color false = color true) (i j : Fin N) :
    star (weingartenMat hN hinv color hcolor i j) = weingartenMat hN hinv color hcolor i j := by
  have h0 := weingartenRep_eq_zero_of_mul_eq_zero hN hinv color hcolor
    (weingartenLin_sa_rel_eq_zero inv color hsa i j)
  rw [map_sub, map_star] at h0
  exact sub_eq_zero.mp h0

/-! ### Part 3: Combinatorial Lemmas for `N = 0` and `N = 1` -/

private theorem mem_invPartSpan_of_N_eq_zero {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α)
    (ξ : EuclideanSpace ℂ (Fin k → Fin 0)) :
    ξ ∈ invPartSpan 0 inv c := by
  cases k with
  | zero =>
    have hξ : ξ = ξ Fin.elim0 •
        invPartVec 0 (⊥ : Finpartition (Finset.univ : Finset (Fin 0))) := by
      ext i
      have hi : i = Fin.elim0 := funext fun t ↦ Fin.elim0 t
      rw [hi, PiLp.smul_apply, smul_eq_mul, invPartVec_bot_zero, mul_one]
    rw [hξ]
    exact Submodule.smul_mem _ _ (invPartVec_mem_invPartSpan 0 (bot_mem_invPairings_zero inv c))
  | succ m =>
    have hξ : ξ = 0 := by ext i; exact Fin.elim0 (i 0)
    rw [hξ]
    exact Submodule.zero_mem _

private theorem exists_one_mem_invPartSpan_unit_one (m : ℕ) :
    ∃ v ∈ invPartSpan 1 id (fun _ : Fin (2 * m) ↦ ()), v (fun _ ↦ 0) = 1 := by
  induction m with
  | zero =>
    refine ⟨invPartVec 1 (⊥ : Finpartition (Finset.univ : Finset (Fin 0))),
      invPartVec_mem_invPartSpan 1 (bot_mem_invPairings_zero id _), invPartVec_bot_zero 1 _⟩
  | succ m ih =>
    rcases ih with ⟨v, hv_mem, hv_one⟩
    refine ⟨cupAdjCLM 1 (0 : Fin (2 * m + 1)) v,
      cupAdjCLM_mem_invPartSpan 1 (fun _ ↦ rfl) rfl hv_mem, ?_⟩
    rw [cupAdjCLM_apply]
    simp only [↓reduceIte]
    exact hv_one

private theorem exists_adj_ne_of_exists_ne {m : ℕ} {c : Fin (m + 2) → Bool}
    (h : ∃ a b : Fin (m + 2), c a ≠ c b) :
    ∃ p : Fin (m + 1), c p.castSucc ≠ c p.succ := by
  by_contra hno
  push Not at hno
  have hconst : ∀ n (hn : n < m + 2), c ⟨n, hn⟩ = c 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; exact (hno ⟨n, by omega⟩).symm.trans (ih (by omega))
  rcases h with ⟨a, b, hab⟩
  exact hab ((hconst a.1 a.2).trans (hconst b.1 b.2).symm)

private theorem card_filter_skipAdj {m : ℕ} (p : Fin (m + 1)) (c : Fin (m + 2) → Bool)
    (hc : c p.castSucc ≠ c p.succ) (val : Bool) :
    (Finset.univ.filter fun t : Fin m ↦ c (skipAdj p t) = val).card + 1 =
      (Finset.univ.filter fun x : Fin (m + 2) ↦ c x = val).card := by
  let S := Finset.univ.filter fun x : Fin (m + 2) ↦ c x = val
  let T := Finset.univ.filter fun t : Fin m ↦ c (skipAdj p t) = val
  have hmem_xor : (p.castSucc ∈ S ∧ p.succ ∉ S) ∨ (p.succ ∈ S ∧ p.castSucc ∉ S) := by
    cases h1 : c p.castSucc <;> cases h2 : c p.succ <;> cases val <;> simp_all [S]
  have himg_eq : ∀ q : Fin (m + 2),
      (q = p.castSucc ∨ q = p.succ) → q ∈ S →
      (q = p.castSucc → p.succ ∉ S) → (q = p.succ → p.castSucc ∉ S) →
      T.image (skipAdj p) = S.erase q := by
    intro q hq _ hnot1 hnot2
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      T, S]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hq.elim (fun h ↦ h ▸ skipAdj_ne_castSucc p t) (fun h ↦ h ▸ skipAdj_ne_succ p t), ht⟩
    · rintro ⟨hxq, hcx⟩
      have hx1 : x ≠ p.castSucc := fun hx ↦
        hq.elim (fun h ↦ hxq (hx.trans h.symm)) (fun h ↦ hnot2 h (by simp [S, ← hx, hcx]))
      have hx2 : x ≠ p.succ := fun hx ↦
        hq.elim (fun h ↦ hnot1 h (by simp [S, ← hx, hcx])) (fun h ↦ hxq (hx.trans h.symm))
      have hv1 : x.val ≠ p.val := fun h ↦ hx1 (Fin.ext h)
      have hv2 : x.val ≠ p.val + 1 := fun h ↦ hx2 (Fin.ext h)
      let t : Fin m := ⟨if x.val < p.val then x.val else x.val - 2, by split_ifs <;> omega⟩
      have hskip : skipAdj p t = x := by
        apply Fin.ext; simp only [val_skipAdj, t]; split_ifs <;> omega
      exact ⟨t, hskip.symm ▸ hcx, hskip⟩
  rcases hmem_xor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have heq := himg_eq p.castSucc (Or.inl rfl) h1 (fun _ ↦ h2) (fun h ↦ by
      have := congrArg Fin.val h; simp at this)
    rw [← Finset.card_image_of_injective T (strictMono_skipAdj p).injective, heq,
      Finset.card_erase_add_one h1]
  · have heq := himg_eq p.succ (Or.inr rfl) h1 (fun h ↦ by
      have := congrArg Fin.val h; simp at this) (fun _ ↦ h2)
    rw [← Finset.card_image_of_injective T (strictMono_skipAdj p).injective, heq,
      Finset.card_erase_add_one h1]

private theorem exists_one_mem_invPartSpan_bool_one :
    ∀ (k : ℕ) (c : Fin k → Bool),
      (Finset.univ.filter fun t : Fin k ↦ c t = false).card =
        (Finset.univ.filter fun t : Fin k ↦ c t = true).card →
      ∃ v ∈ invPartSpan 1 Bool.not c, v (fun _ ↦ 0) = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hbal
    cases k with
    | zero =>
      refine ⟨invPartVec 1 (⊥ : Finpartition (Finset.univ : Finset (Fin 0))),
        invPartVec_mem_invPartSpan 1 (bot_mem_invPairings_zero Bool.not c),
        invPartVec_bot_zero 1 _⟩
    | succ k' =>
      let P := Finset.univ.filter fun t : Fin (k' + 1) ↦ c t = false
      let Q := Finset.univ.filter fun t : Fin (k' + 1) ↦ c t = true
      have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun t htP htQ ↦ by
        have h1 := (Finset.mem_filter.mp htP).2
        have h2 := (Finset.mem_filter.mp htQ).2
        rw [h1] at h2; exact Bool.false_ne_true h2
      have hunion : P ∪ Q = Finset.univ := by
        ext t; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        cases c t <;> simp
      have hsum : P.card + Q.card = k' + 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      change P.card = Q.card at hbal
      have hP_pos : 0 < P.card := by omega
      have hQ_pos : 0 < Q.card := by omega
      obtain ⟨m, hm⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
      subst hm
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hP_pos
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hQ_pos
      have hab : c a ≠ c b := by
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        exact Bool.false_ne_true
      obtain ⟨p, hp⟩ := exists_adj_ne_of_exists_ne ⟨a, b, hab⟩
      have hbal' :
          (Finset.univ.filter fun t : Fin m ↦ (c ∘ skipAdj p) t = false).card =
            (Finset.univ.filter fun t : Fin m ↦ (c ∘ skipAdj p) t = true).card := by
        have h1 := card_filter_skipAdj p c hp false
        have h2 := card_filter_skipAdj p c hp true
        change (Finset.univ.filter fun t : Fin m ↦ (c ∘ skipAdj p) t = false).card + 1 = P.card
          at h1
        change (Finset.univ.filter fun t : Fin m ↦ (c ∘ skipAdj p) t = true).card + 1 = Q.card
          at h2
        omega
      rcases ih m (by omega) (c ∘ skipAdj p) hbal' with ⟨v, hv_mem, hv_one⟩
      have hcol : c p.castSucc = !(c p.succ) := by
        cases h1 : c p.castSucc <;> cases h2 : c p.succ <;> simp_all
      refine ⟨cupAdjCLM 1 p v, cupAdjCLM_mem_invPartSpan 1 Bool.not_not hcol hv_mem, ?_⟩
      rw [cupAdjCLM_apply]
      simp only [↓reduceIte]
      exact hv_one

private theorem wordEval_ofFn (N : ℕ) {α : Type*} (inv : α → α) (color : Bool → α)
    {k : ℕ} (c : Fin k → Bool) (i j : Fin k → Fin N) :
    wordEval N inv color (List.ofFn fun t ↦ ((i t, j t), c t)) =
      ⟪EuclideanSpace.single i (1 : ℂ),
        (invPartSpan N inv (color ∘ c)).starProjection (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
  unfold wordEval
  have hlen : (List.ofFn fun t : Fin k ↦ ((i t, j t), c t)).length = k := List.length_ofFn
  refine inner_starProjection_invPartSpan_cast N inv hlen _ _ ?_ _ _ ?_ _ _ ?_
  · intro t; simp [wordCol]; rfl
  · intro t; simp [wordLeft]; rfl
  · intro t; simp [wordRight]; rfl

private theorem exists_unitary_scalar_prod_eq_neg_one {k : ℕ} (c : Fin k → Bool)
    (hne : (Finset.univ.filter fun t : Fin k ↦ c t = false).card ≠
      (Finset.univ.filter fun t : Fin k ↦ c t = true).card) :
    ∃ ζ : ℂ, star ζ * ζ = 1 ∧ (∏ t : Fin k, if c t then star ζ else ζ) = -1 := by
  let P : Finset (Fin k) := Finset.univ.filter fun t ↦ c t = false
  let Q : Finset (Fin k) := Finset.univ.filter fun t ↦ c t = true
  have hPQ_disj : Disjoint P Q := Finset.disjoint_left.mpr fun t htP htQ ↦ by
    have h1 := (Finset.mem_filter.mp htP).2
    have h2 := (Finset.mem_filter.mp htQ).2
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hPQ_union : P ∪ Q = Finset.univ := by
    ext t; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases c t <;> simp
  have hd_ne : ((P.card : ℤ) - (Q.card : ℤ) : ℝ) ≠ 0 := fun h0 ↦
    hne (by exact_mod_cast sub_eq_zero.mp h0)
  let θ : ℝ := Real.pi / ((P.card : ℤ) - (Q.card : ℤ) : ℝ)
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_star : star ζ = Complex.exp (-(Complex.I * (θ : ℂ))) := by
    simp [ζ, ← Complex.exp_conj]
  have hζ_mul : star ζ * ζ = 1 := by rw [hζ_star, ← Complex.exp_add]; simp
  refine ⟨ζ, hζ_mul, ?_⟩
  rw [← hPQ_union, Finset.prod_union hPQ_disj]
  have hp : ∏ t ∈ P, (if c t then star ζ else ζ) = ζ ^ P.card := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ ζ) fun t ht ↦ by
      simp [(Finset.mem_filter.mp ht).2], Finset.prod_const]
  have hq : ∏ t ∈ Q, (if c t then star ζ else ζ) = (star ζ) ^ Q.card := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ star ζ) fun t ht ↦ by
      simp [(Finset.mem_filter.mp ht).2], Finset.prod_const]
  rw [hp, hq, hζ_star, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have hexp :
      (P.card : ℂ) * (Complex.I * (θ : ℂ)) + (Q.card : ℂ) * -(Complex.I * (θ : ℂ)) =
        Complex.I * (Real.pi : ℂ) := by
    have hd_ne' : ((P.card : ℂ) - (Q.card : ℂ)) ≠ 0 := by exact_mod_cast hd_ne
    have hθ : (θ : ℂ) = (Real.pi : ℂ) / ((P.card : ℂ) - (Q.card : ℂ)) := by
      simp only [θ]; push_cast; rfl
    rw [hθ]; field_simp [hd_ne']; ring
  rw [hexp, mul_comm Complex.I, Complex.exp_pi_mul_I]

/-! ### Part 4: Universal Lifts and Main Easiness Theorems for `O_N^+` and `U_N^+` -/

private noncomputable def freeOrthogonalWoronowiczLift {N : ℕ} {B : Type*} [CStarAlgebra B]
    (v : Matrix (Fin N) (Fin N) B) (hv : IsOrthogonalCoordMatrix v) :
    (FreeOrthogonalWoronowicz N).A →⋆ₐ[ℂ] B :=
  FreeOrthogonalAlgebra.lift v hv

private theorem freeOrthogonalWoronowiczLift_u {N : ℕ} {B : Type*} [CStarAlgebra B]
    (v : Matrix (Fin N) (Fin N) B) (hv : IsOrthogonalCoordMatrix v) (i j : Fin N) :
    freeOrthogonalWoronowiczLift v hv ((FreeOrthogonalWoronowicz N).u i j) = v i j :=
  FreeOrthogonalAlgebra.lift_u v hv i j

private noncomputable def freeUnitaryWoronowiczLift {N : ℕ} {B : Type*} [CStarAlgebra B]
    (v : Matrix (Fin N) (Fin N) B) (hv : IsBiunitaryMatrix v) :
    (FreeUnitaryWoronowicz N).A →⋆ₐ[ℂ] B :=
  FreeUnitaryAlgebra.lift v hv

private theorem freeUnitaryWoronowiczLift_u {N : ℕ} {B : Type*} [CStarAlgebra B]
    (v : Matrix (Fin N) (Fin N) B) (hv : IsBiunitaryMatrix v) (i j : Fin N) :
    freeUnitaryWoronowiczLift v hv ((FreeUnitaryWoronowicz N).u i j) = v i j :=
  FreeUnitaryAlgebra.lift_u v hv i j

private noncomputable def freeOrthogonalLiftCLM {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Matrix (Fin N) (Fin N) (H →L[ℂ] H)) (hv : IsOrthogonalCoordMatrix v) :
    (FreeOrthogonalWoronowicz N).A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  FreeOrthogonalAlgebra.lift v hv

private theorem freeOrthogonalLiftCLM_u {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Matrix (Fin N) (Fin N) (H →L[ℂ] H)) (hv : IsOrthogonalCoordMatrix v) (i j : Fin N) :
    freeOrthogonalLiftCLM v hv ((FreeOrthogonalWoronowicz N).u i j) = v i j :=
  FreeOrthogonalAlgebra.lift_u v hv i j

private noncomputable def freeUnitaryLiftCLM {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Matrix (Fin N) (Fin N) (H →L[ℂ] H)) (hv : IsBiunitaryMatrix v) :
    (FreeUnitaryWoronowicz N).A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  FreeUnitaryAlgebra.lift v hv

private theorem freeUnitaryLiftCLM_u {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Matrix (Fin N) (Fin N) (H →L[ℂ] H)) (hv : IsBiunitaryMatrix v) (i j : Fin N) :
    freeUnitaryLiftCLM v hv ((FreeUnitaryWoronowicz N).u i j) = v i j :=
  FreeUnitaryAlgebra.lift_u v hv i j

private theorem isBiunitaryMatrix_weingartenMat {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b)) :
    IsBiunitaryMatrix (weingartenMat hN hinv color hcolor) := by
  rw [isBiunitaryMatrix_iff]
  exact weingartenMat_biunitary_eqs hN hinv color hcolor

private theorem isOrthogonalCoordMatrix_weingartenMat {N : ℕ} (hN : 2 ≤ N) {α : Type*} [Finite α]
    {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (hsa : color false = color true) :
    IsOrthogonalCoordMatrix (weingartenMat hN hinv color hcolor) := by
  have hstar := weingartenMat_star_eq hN hinv color hcolor hsa
  obtain ⟨h1, h2, _, _⟩ := weingartenMat_biunitary_eqs hN hinv color hcolor
  refine ⟨hstar, Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simpa only [hstar] using h1 i j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simpa only [hstar] using h2 i j

private theorem fixedSpace_le_invPartSpan_of_lift {N : ℕ} (hN : 2 ≤ N)
    {α : Type*} [Finite α] {inv : α → α} (hinv : Function.Involutive inv)
    (color : Bool → α) (hcolor : ∀ b : Bool, color (!b) = inv (color b))
    (W : WoronowiczAlgebra N)
    (Ψ : W.A →⋆ₐ[ℂ]
      ((weingartenSPF hN hinv color hcolor).HilbertGNS →L[ℂ]
        (weingartenSPF hN hinv color hcolor).HilbertGNS))
    (hΨ : ∀ i j : Fin N,
      Ψ (W.u i j) = weingartenRep hN hinv color hcolor (TauCeti.StarPolynomial.X (i, j)))
    {k : ℕ} (c : Fin k → Bool) :
    W.fixedSpace (W.coloredTensorCorep c) ≤ invPartSpan N inv (color ∘ c) := by
  let φ := weingartenSPF hN hinv color hcolor
  let π := weingartenRep hN hinv color hcolor
  have hprod : ∀ {m : ℕ} (d : Fin m → Bool) (i j : Fin m → Fin N),
      Ψ (W.coloredProd d i j) = π (wordMonomial (List.ofFn fun t ↦ ((i t, j t), d t))) := by
    intro m
    induction m with
    | zero =>
      intro d i j
      rw [W.coloredProd_zero, map_one]
      simp [wordMonomial]
    | succ m ih =>
      intro d i j
      rw [W.coloredProd_succ, map_mul, ih, List.ofFn_succ, wordMonomial_cons, map_mul]
      congr 1
      cases d 0
      · simp [WoronowiczAlgebra.coloredCoord_def, hΨ, π, TauCeti.StarPolynomial.withStar_mk_false]
      · simp [WoronowiczAlgebra.coloredCoord_def, map_star, hΨ, π,
          TauCeti.StarPolynomial.withStar_mk_true]
  intro ξ hξ
  rw [← Submodule.starProjection_eq_self_iff]
  ext i
  have hfix := congrArg (fun a ↦ φ.hilbertPositiveLinearMap (Ψ a)) (hξ i)
  rw [map_sum, map_sum, map_smul, map_one, map_smul, smul_eq_mul,
    φ.hilbertPositiveLinearMap_one] at hfix
  have hφ1 : φ 1 = 1 := weingartenLin_one N inv color
  rw [hφ1, mul_one] at hfix
  have hLHS :
      (∑ j : Fin k → Fin N,
        φ.hilbertPositiveLinearMap (Ψ (ξ j • W.coloredTensorCorep c i j))) =
      ((invPartSpan N inv (color ∘ c)).starProjection ξ) i := by
    have hterm : ∀ j : Fin k → Fin N,
        φ.hilbertPositiveLinearMap (Ψ (ξ j • W.coloredTensorCorep c i j)) =
          ξ j * ⟪EuclideanSpace.single i (1 : ℂ),
            (invPartSpan N inv (color ∘ c)).starProjection
              (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
      intro j
      rw [map_smul, map_smul, smul_eq_mul, WoronowiczAlgebra.coloredTensorCorep_apply, hprod]
      dsimp only [π, weingartenRep]
      rw [φ.hilbertPositiveLinearMap_boundedRepresentation]
      congr 1
      change weingartenLin N inv color (wordMonomial (List.ofFn fun t ↦ ((i t, j t), c t))) = _
      rw [weingartenLin_wordMonomial]
      exact wordEval_ofFn N inv color c i j
    simp_rw [hterm]
    have hξ_sum : ξ = ∑ j : Fin k → Fin N, ξ j • EuclideanSpace.single j (1 : ℂ) := by
      ext x; simp [Pi.single_apply]
    have hinner :
        ⟪EuclideanSpace.single i (1 : ℂ), (invPartSpan N inv (color ∘ c)).starProjection ξ⟫_ℂ =
        ((invPartSpan N inv (color ∘ c)).starProjection ξ) i := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [← hinner]
    conv_rhs => rw [hξ_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right]
  exact hLHS.symm.trans hfix

private theorem freeOrthogonal_one_fixedSpace_le_invPartSpan {k : ℕ} (c : Fin k → Bool) :
    (FreeOrthogonalWoronowicz 1).fixedSpace ((FreeOrthogonalWoronowicz 1).coloredTensorCorep c) ≤
      invPartSpan 1 id (fun _ : Fin k ↦ ()) := by
  intro ξ hξ
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = 2 * m := by omega
    subst hk
    rcases exists_one_mem_invPartSpan_unit_one m with ⟨v, hv_mem, hv_one⟩
    have hξ_eq : ξ = ξ (fun _ ↦ 0) • v := by
      ext i
      have hi : i = fun _ ↦ 0 := funext fun t ↦ Subsingleton.elim (i t) 0
      rw [hi, PiLp.smul_apply, smul_eq_mul, hv_one, mul_one]
    rw [hξ_eq]
    exact Submodule.smul_mem _ _ hv_mem
  · let v : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (-1 : ℂ)
    have hv : IsOrthogonalCoordMatrix v := by
      refine ⟨fun _ _ ↦ by simp [v], ?_, ?_⟩
      · ext a b; simp [v, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b]
      · ext a b; simp [v, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b]
    let Ψ : (FreeOrthogonalWoronowicz 1).A →⋆ₐ[ℂ] ℂ := freeOrthogonalWoronowiczLift v hv
    have hprod : ∀ {n : ℕ} (d : Fin n → Bool) (i j : Fin n → Fin 1),
        Ψ ((FreeOrthogonalWoronowicz 1).coloredProd d i j) = (-1 : ℂ) ^ n := by
      intro n
      induction n with
      | zero => intro d i j; rw [WoronowiczAlgebra.coloredProd_zero, map_one, pow_zero]
      | succ n ih =>
        intro d i j
        rw [WoronowiczAlgebra.coloredProd_succ, map_mul, ih, pow_succ']
        congr 1
        have hu : Ψ ((FreeOrthogonalWoronowicz 1).u (i 0) (j 0)) = -1 :=
          freeOrthogonalWoronowiczLift_u v hv (i 0) (j 0)
        cases d 0 <;> simp [WoronowiczAlgebra.coloredCoord_def, map_star, hu]
    have hξ0 : ξ = 0 := by
      ext i
      have hfix := congrArg Ψ (hξ i)
      rw [map_sum, map_smul, map_one, smul_eq_mul, mul_one] at hfix
      have huniq : ∀ j : Fin k → Fin 1, j = i := fun j ↦ funext fun t ↦ Subsingleton.elim _ _
      rw [Finset.sum_eq_single i (fun j _ hj ↦ (hj (huniq j)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hfix
      rw [map_smul, smul_eq_mul, WoronowiczAlgebra.coloredTensorCorep_apply, hprod] at hfix
      have hpow : (-1 : ℂ) ^ k = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      rw [hpow] at hfix
      have h2 : (2 : ℂ) * ξ i = 0 := by linear_combination -hfix
      simpa using (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hξ0]
    exact Submodule.zero_mem _

private theorem freeUnitary_one_fixedSpace_le_invPartSpan {k : ℕ} (c : Fin k → Bool) :
    (FreeUnitaryWoronowicz 1).fixedSpace ((FreeUnitaryWoronowicz 1).coloredTensorCorep c) ≤
      invPartSpan 1 Bool.not c := by
  intro ξ hξ
  by_cases hcard :
      (Finset.univ.filter fun t : Fin k ↦ c t = false).card =
        (Finset.univ.filter fun t : Fin k ↦ c t = true).card
  · rcases exists_one_mem_invPartSpan_bool_one k c hcard with ⟨v, hv_mem, hv_one⟩
    have hξ_eq : ξ = ξ (fun _ ↦ 0) • v := by
      ext i
      have hi : i = fun _ ↦ 0 := funext fun t ↦ Subsingleton.elim (i t) 0
      rw [hi, PiLp.smul_apply, smul_eq_mul, hv_one, mul_one]
    rw [hξ_eq]
    exact Submodule.smul_mem _ _ hv_mem
  · obtain ⟨ζ, hζ_mul, hpow⟩ := exists_unitary_scalar_prod_eq_neg_one c hcard
    have hζ_mul' : ζ * star ζ = 1 := by rw [mul_comm, hζ_mul]
    let v : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ζ
    have hv : IsBiunitaryMatrix v := by
      rw [isBiunitaryMatrix_iff]
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
      · simpa [v, Subsingleton.elim a b] using hζ_mul
      · simpa [v, Subsingleton.elim a b] using hζ_mul'
      · simpa [v, Subsingleton.elim a b] using hζ_mul'
      · simpa [v, Subsingleton.elim a b] using hζ_mul
    let Ψ : (FreeUnitaryWoronowicz 1).A →⋆ₐ[ℂ] ℂ := freeUnitaryWoronowiczLift v hv
    have hprod : ∀ {n : ℕ} (d : Fin n → Bool) (i j : Fin n → Fin 1),
        Ψ ((FreeUnitaryWoronowicz 1).coloredProd d i j) =
          ∏ t : Fin n, if d t then star ζ else ζ := by
      intro n
      induction n with
      | zero => intro d i j; simp [WoronowiczAlgebra.coloredProd_zero]
      | succ n ih =>
        intro d i j
        rw [WoronowiczAlgebra.coloredProd_succ, map_mul, ih, Fin.prod_univ_succ]
        congr 1
        have hu : Ψ ((FreeUnitaryWoronowicz 1).u (i 0) (j 0)) = ζ :=
          freeUnitaryWoronowiczLift_u v hv (i 0) (j 0)
        cases d 0 <;> simp [WoronowiczAlgebra.coloredCoord_def, map_star, hu]
    have hξ0 : ξ = 0 := by
      ext i
      have hfix := congrArg Ψ (hξ i)
      rw [map_sum, map_smul, map_one, smul_eq_mul, mul_one] at hfix
      have huniq : ∀ j : Fin k → Fin 1, j = i := fun j ↦ funext fun t ↦ Subsingleton.elim _ _
      rw [Finset.sum_eq_single i (fun j _ hj ↦ (hj (huniq j)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hfix
      rw [map_smul, smul_eq_mul, WoronowiczAlgebra.coloredTensorCorep_apply, hprod, hpow] at hfix
      have h2 : (2 : ℂ) * ξ i = 0 := by linear_combination -hfix
      simpa using (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hξ0]
    exact Submodule.zero_mem _

/-- **Free Orthogonal Easiness (`O_N^+`)**: for every `N, k : ℕ` and coloring `c : Fin k → Bool`,
every fixed vector of the colored tensor-power corepresentation `u^{⊗ c}` of Wang's universal free
orthogonal quantum group `FreeOrthogonalWoronowicz N` belongs to the span of uncolored noncrossing
pairing vectors `invPartSpan N id (fun _ ↦ ())`. -/
theorem freeOrthogonal_fixedSpace_le_invPartSpan (N : ℕ) {k : ℕ} (c : Fin k → Bool) :
    (FreeOrthogonalWoronowicz N).fixedSpace
      ((FreeOrthogonalWoronowicz N).coloredTensorCorep c) ≤
      invPartSpan N id (fun _ : Fin k ↦ ()) := by
  match N with
  | 0 => intro ξ _; exact mem_invPartSpan_of_N_eq_zero id _ ξ
  | 1 => exact freeOrthogonal_one_fixedSpace_le_invPartSpan c
  | N + 2 =>
    have hN : 2 ≤ N + 2 := by omega
    let hinv : Function.Involutive (id : Unit → Unit) := fun _ ↦ rfl
    let color : Bool → Unit := fun _ ↦ ()
    let hcolor : ∀ b : Bool, color (!b) = id (color b) := fun _ ↦ rfl
    let v := weingartenMat hN hinv color hcolor
    have hv := isOrthogonalCoordMatrix_weingartenMat hN hinv color hcolor rfl
    let Ψ := freeOrthogonalLiftCLM v hv
    exact fixedSpace_le_invPartSpan_of_lift hN hinv color hcolor (FreeOrthogonalWoronowicz (N + 2))
      Ψ (fun i j ↦ freeOrthogonalLiftCLM_u v hv i j) c

/-- **Free Unitary Easiness (`U_N^+`)**: for every `N, k : ℕ` and coloring `c : Fin k → Bool`,
every fixed vector of the colored tensor-power corepresentation `u^{⊗ c}` of Wang's universal free
unitary quantum group `FreeUnitaryWoronowicz N` belongs to the span of bipartite noncrossing pairing
vectors `invPartSpan N Bool.not c`. -/
theorem freeUnitary_fixedSpace_le_invPartSpan (N : ℕ) {k : ℕ} (c : Fin k → Bool) :
    (FreeUnitaryWoronowicz N).fixedSpace ((FreeUnitaryWoronowicz N).coloredTensorCorep c) ≤
      invPartSpan N Bool.not c := by
  match N with
  | 0 => intro ξ _; exact mem_invPartSpan_of_N_eq_zero Bool.not c ξ
  | 1 => exact freeUnitary_one_fixedSpace_le_invPartSpan c
  | N + 2 =>
    have hN : 2 ≤ N + 2 := by omega
    let hcolor : ∀ b : Bool, id (!b) = Bool.not (id b) := fun _ ↦ rfl
    let v := weingartenMat hN Bool.not_not id hcolor
    have hv := isBiunitaryMatrix_weingartenMat hN Bool.not_not id hcolor
    let Ψ := freeUnitaryLiftCLM v hv
    have hle := fixedSpace_le_invPartSpan_of_lift hN Bool.not_not id hcolor
      (FreeUnitaryWoronowicz (N + 2)) Ψ (fun i j ↦ freeUnitaryLiftCLM_u v hv i j) c
    simpa only [Function.id_comp] using hle

end PaperLib.CStarAlgebra
