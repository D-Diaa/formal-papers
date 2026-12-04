module

public import PaperLib.RingTheory.MvPolynomial.PolymatroidalIdeal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Finsupp.Basic

/-!
# Monomial Localization and Linear Relation Graphs of Polymatroidal Ideals

Over a commutative semiring `R` and variable index `V`, this module defines the monomial
localization homomorphism `MvPolynomial.monomialLocMap R T` and localized ideal
`MvPolynomial.monomialLocalization I T`, proves the Herzog–Rauf–Vladoiu theorem that monomial
localizations preserve polymatroidality and matroidality, and introduces the linear relation
graph `MvPolynomial.linearRelationGraph I` together with its component-count API and edge-lifting
homomorphism from `monomialLocalization I {u | u ≠ k}`.

## Main declarations

* `MvPolynomial.monomialLocMap`, `MvPolynomial.monomialLocMap_def`,
  `MvPolynomial.monomialLocMap_X_of_mem`, `MvPolynomial.monomialLocMap_X_of_notMem`,
  `MvPolynomial.monomialLocMap_monomial`, `MvPolynomial.monomialLocMap_squarefreeMonomial`,
  `MvPolynomial.monomialLocMap_surjective`: monomial specialization algebra homomorphism.
* `MvPolynomial.monomialLocalization`, `MvPolynomial.monomialLocalization_def`,
  `MvPolynomial.monomialLocalization_bot`, `MvPolynomial.monomialLocalization_top`,
  `MvPolynomial.monomialLocalization_mul`, `MvPolynomial.monomialLocalization_pow`,
  `MvPolynomial.monomialLocalization_mono`, `MvPolynomial.isMonomialIdeal_monomialLocalization`,
  `MvPolynomial.isSquarefreeMonomialIdeal_monomialLocalization`,
  `MvPolynomial.monomial_mem_monomialLocalization_iff`,
  `MvPolynomial.monomialLocalization_univ_equiv`,
  `MvPolynomial.IsPolymatroidalIdeal.minimalMonomialExponents_monomialLocalization`,
  `MvPolynomial.IsPolymatroidalIdeal.monomialLocalization`,
  `MvPolynomial.IsMatroidalIdeal.monomialLocalization`,
  `MvPolynomial.IsMatroidalIdeal.isGeneratedInSingleDegree_monomialLocalization_ne`:
  monomial localization closure and minimal-exponent classification (`[HRV, Cor 3.2]`).
* `MvPolynomial.linearRelationGraph`, `MvPolynomial.linearRelationGraph_adj`,
  `MvPolynomial.linearRelationVertices`, `MvPolynomial.linearRelationVertices_def`,
  `MvPolynomial.mem_linearRelationVertices_iff`, `MvPolynomial.linearRelationVertices_eq_support`,
  `MvPolynomial.linearRelationComponentCount`, `MvPolynomial.linearRelationComponentCount_def`,
  `MvPolynomial.linearRelationVertices_subset_idealVarSupport`,
  `MvPolynomial.linearRelationVertices_eq_idealVarSupport`,
  `MvPolynomial.linearRelationVertices_eq_univ_of_isPolymatroidalIdeal`,
  `MvPolynomial.linearRelationComponentCount_eq_card_connectedComponent`,
  `MvPolynomial.adj_linearRelationGraph_of_monomialLocalization_ne`,
  `MvPolynomial.IsMatroidalIdeal.adj_linearRelationGraph_monomialLocalization_ne`,
  `MvPolynomial.linearRelationLocalizationHom`: linear relation graph and localization lifting.
* `MvPolynomial.matroidalWitnessIdeal`, `MvPolynomial.matroidalWitnessIdeal_def`,
  `MvPolynomial.isMatroidalIdeal_matroidalWitnessIdeal`,
  `MvPolynomial.isFullSupported_matroidalWitnessIdeal`,
  `MvPolynomial.isGcdFree_matroidalWitnessIdeal`,
  `MvPolynomial.linearRelationComponentCount_matroidalWitnessIdeal`,
  `MvPolynomial.card_basesFinset_toBasePolymatroid_matroidalWitnessIdeal`: concrete `Fin 3`
  matroidal witness over `ℚ`.
-/

public section

namespace MvPolynomial

/-! ### 1. Monomial Localization (`[HRV, Cor 3.2]`) -/

section MonomialLocalization

private lemma degree_tsub_single {W : Type*} {α : W →₀ ℕ} {i : W} (hi : 1 ≤ α i) :
    (α - Finsupp.single i 1).degree + 1 = α.degree := by
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
  rwa [map_add, Finsupp.degree_single] at h

private lemma degree_step {W : Type*} {α : W →₀ ℕ} {i j : W} (hi : 1 ≤ α i) :
    (α - Finsupp.single i 1 + Finsupp.single j 1).degree = α.degree := by
  have := degree_tsub_single hi; rw [map_add, Finsupp.degree_single]; omega

private lemma minimalMonomialExponents_top {W S : Type*} [CommSemiring S] :
    minimalMonomialExponents (⊤ : Ideal (MvPolynomial W S)) = {0} := by
  ext α; have h0 : (0 : W →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial W S)) :=
    mem_monomialUpperSet_iff.mpr Submodule.mem_top
  exact ⟨fun h ↦ (h.eq_of_le h0 bot_le).symm, fun h ↦ h ▸ ⟨h0, fun _ _ _ ↦ bot_le⟩⟩

private noncomputable def finsuppIntDist {α : Type*} [DecidableEq α] (u v : α →₀ ℤ) : ℕ :=
  ∑ e ∈ u.support ∪ v.support, (u e - v e).natAbs

private lemma finsuppIntDist_eq_sum_of_subset {α : Type*} [DecidableEq α] {u v : α →₀ ℤ}
    {S : Finset α} (hS : u.support ∪ v.support ⊆ S) :
    finsuppIntDist u v = ∑ e ∈ S, (u e - v e).natAbs := by
  rw [finsuppIntDist]
  refine Finset.sum_subset hS fun e _ he ↦ ?_
  rw [Finsupp.notMem_support_iff.mp (fun h ↦ he (Finset.mem_union_left _ h)),
    Finsupp.notMem_support_iff.mp (fun h ↦ he (Finset.mem_union_right _ h)), sub_zero,
    Int.natAbs_zero]

private lemma finsuppIntDist_elemStep_right {α : Type*} [DecidableEq α] (u v : α →₀ ℤ) {j l : α}
    (huj : u j < v j) (hvl : v l < u l) :
    finsuppIntDist u (v - Finsupp.single j 1 + Finsupp.single l 1) + 2 = finsuppIntDist u v := by
  let v' := v - Finsupp.single j 1 + Finsupp.single l 1
  let S := u.support ∪ v.support ∪ v'.support ∪ {j, l}
  have hjS : j ∈ S := by simp [S]
  have hjl : j ≠ l := fun h ↦ by subst h; omega
  have hl' : l ∈ S.erase j := Finset.mem_erase.mpr ⟨hjl.symm, by simp [S]⟩
  rw [finsuppIntDist_eq_sum_of_subset (S := S) (Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left |>.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)),
    finsuppIntDist_eq_sum_of_subset (S := S) (Finset.subset_union_left.trans
      Finset.subset_union_left),
    ← Finset.add_sum_erase S _ hjS, ← Finset.add_sum_erase (S.erase j) _ hl',
    ← Finset.add_sum_erase S _ hjS, ← Finset.add_sum_erase (S.erase j) _ hl']
  have hrest : ∑ e ∈ (S.erase j).erase l, (u e - v' e).natAbs =
      ∑ e ∈ (S.erase j).erase l, (u e - v e).natAbs := Finset.sum_congr rfl fun e he ↦ by
    have hel : e ≠ l := (Finset.mem_erase.mp he).1
    have hej : e ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    simp [v', hej.symm, hel.symm]
  have hv'j : v' j = v j - 1 := by simp [v', hjl]
  have hv'l : v' l = v l + 1 := by simp [v', hjl.symm]
  rw [hrest, hv'j, hv'l]; omega

private noncomputable def toIntFinsupp {α : Type*} (u : α →₀ ℕ) : α →₀ ℤ :=
  u.mapRange Int.ofNat rfl

private lemma toIntFinsupp_step {α : Type*} {u : α →₀ ℕ} {i j : α} (hi : 1 ≤ u i) :
    toIntFinsupp (u - Finsupp.single i 1 + Finsupp.single j 1) =
      toIntFinsupp u - Finsupp.single i 1 + Finsupp.single j 1 := by
  classical ext k
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;>
    simp [toIntFinsupp, *]

section Basic
variable {V : Type*} (R : Type*) [CommSemiring R] (T : Set V)

/-- The `R`-algebra homomorphism `MvPolynomial V R →ₐ[R] MvPolynomial ↥T R` specializing `X v` to
`X ⟨v, hv⟩` for `v ∈ T` and to `1` for `v ∉ T`. -/
noncomputable def monomialLocMap : MvPolynomial V R →ₐ[R] MvPolynomial ↥T R := by
  classical exact aeval fun v : V ↦ if hv : v ∈ T then X ⟨v, hv⟩ else 1

/-- Definitional unfolding of `MvPolynomial.monomialLocMap`. -/
lemma monomialLocMap_def : monomialLocMap (V := V) R T =
    by classical exact aeval fun v : V ↦ if hv : v ∈ T then X ⟨v, hv⟩ else 1 := (rfl)

variable {R T}

/-- Evaluation of `monomialLocMap R T` on `X v` when `v ∈ T`. -/
@[simp, grind =] theorem monomialLocMap_X_of_mem {v : V} (hv : v ∈ T) :
    monomialLocMap R T (X v) = X ⟨v, hv⟩ := by rw [monomialLocMap_def, aeval_X]; simp [hv]

/-- Evaluation of `monomialLocMap R T` on `X v` when `v ∉ T`. -/
@[simp, grind =] theorem monomialLocMap_X_of_notMem {v : V} (hv : v ∉ T) :
    monomialLocMap R T (X v) = 1 := by rw [monomialLocMap_def, aeval_X]; simp [hv]

/-- Evaluation of `monomialLocMap R T` on any monomial `monomial α r`. -/
@[simp, grind =] theorem monomialLocMap_monomial (α : V →₀ ℕ) (r : R) :
    monomialLocMap R T (monomial α r) = monomial (α.subtypeDomain (· ∈ T)) r := by
  classical
  have h1 : monomial α r = C r * ∏ v ∈ α.support, X v ^ α v := by rw [monomial_eq, Finsupp.prod]
  have h2 : monomial (α.subtypeDomain (· ∈ T)) r =
      C r * ∏ u ∈ (α.subtypeDomain (· ∈ T)).support, X u ^ (α.subtypeDomain (· ∈ T)) u := by
    rw [monomial_eq, Finsupp.prod]
  rw [h1, h2, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, map_prod]
  congr 1
  have hnot : ∏ v ∈ α.support with v ∉ T, monomialLocMap R T (X v ^ α v) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by
      rw [map_pow, monomialLocMap_X_of_notMem (Finset.mem_filter.mp hv).2, one_pow]
  rw [← Finset.prod_filter_mul_prod_filter_not α.support (· ∈ T), hnot, mul_one]
  symm; refine Finset.prod_bij (fun u _ ↦ u.1)
    (fun u hu ↦ by
      have hne : (α.subtypeDomain (· ∈ T)) u ≠ 0 := Finsupp.mem_support_iff.mp hu
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, by
      have hne : α v ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hv).1
      exact Finsupp.mem_support_iff.mpr (by simpa [Finsupp.subtypeDomain_apply] using hne), rfl⟩)
    (fun u _ ↦ by rw [map_pow, monomialLocMap_X_of_mem u.2]; rfl)

/-- Evaluation of `monomialLocMap R T` on `squarefreeMonomial R S`. -/
theorem monomialLocMap_squarefreeMonomial (S : Finset V) [DecidablePred (· ∈ T)] :
    monomialLocMap R T (squarefreeMonomial R S) = squarefreeMonomial R (S.subtype (· ∈ T)) := by
  classical
  rw [squarefreeMonomial_def, squarefreeMonomial_def, map_prod]
  have hnot : ∏ i ∈ S with i ∉ T, monomialLocMap R T (X i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ monomialLocMap_X_of_notMem (Finset.mem_filter.mp hi).2
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ T), hnot, mul_one]
  symm; refine Finset.prod_bij (s := S.subtype (· ∈ T)) (t := S.filter (· ∈ T)) (fun u _ ↦ u.1)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hu, u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
      Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1, rfl⟩)
    (fun u _ ↦ (monomialLocMap_X_of_mem u.2).symm)

/-- `monomialLocMap R T` is surjective (admitting `rename Subtype.val` as a right inverse). -/
theorem monomialLocMap_surjective : Function.Surjective (monomialLocMap (V := V) R T) := by
  intro g; refine ⟨rename Subtype.val g, ?_⟩
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp => simp [hp]
end Basic

section IdealOps
variable {V R : Type*} [CommSemiring R]

/-- The **monomial localization** of `I` at `T : Set V`. -/
noncomputable def monomialLocalization (I : Ideal (MvPolynomial V R)) (T : Set V) :
    Ideal (MvPolynomial ↥T R) := I.map (monomialLocMap R T).toRingHom

/-- Definitional unfolding of `MvPolynomial.monomialLocalization`. -/
lemma monomialLocalization_def (I : Ideal (MvPolynomial V R)) (T : Set V) :
    monomialLocalization I T = I.map (monomialLocMap R T).toRingHom := (rfl)

/-- Localization of `⊥` is `⊥`. -/
@[simp] theorem monomialLocalization_bot (T : Set V) :
    monomialLocalization (⊥ : Ideal (MvPolynomial V R)) T = ⊥ := Ideal.map_bot

/-- Localization of `⊤` is `⊤`. -/
@[simp] theorem monomialLocalization_top (T : Set V) :
    monomialLocalization (⊤ : Ideal (MvPolynomial V R)) T = ⊤ := Ideal.map_top _

/-- Monomial localization preserves ideal multiplication. -/
@[simp] theorem monomialLocalization_mul (I₁ I₂ : Ideal (MvPolynomial V R)) (T : Set V) :
    monomialLocalization (I₁ * I₂) T =
      monomialLocalization I₁ T * monomialLocalization I₂ T := Ideal.map_mul _ _ _

/-- Monomial localization preserves ideal powers. -/
@[simp] theorem monomialLocalization_pow (I : Ideal (MvPolynomial V R)) (n : ℕ) (T : Set V) :
    monomialLocalization (I ^ n) T = monomialLocalization I T ^ n := Ideal.map_pow _ _ _

/-- Monomial localization is monotone with respect to ideal inclusion. -/
theorem monomialLocalization_mono {I₁ I₂ : Ideal (MvPolynomial V R)} (h : I₁ ≤ I₂) (T : Set V) :
    monomialLocalization I₁ T ≤ monomialLocalization I₂ T := Ideal.map_mono h

private lemma span_monomialLocMap_eq (I : Ideal (MvPolynomial V R)) (hI : IsMonomialIdeal I)
    (T : Set V) :
    monomialLocalization I T = Ideal.span ((fun γ : ↥T →₀ ℕ ↦ monomial γ (1 : R)) ''
      (Finsupp.subtypeDomain (· ∈ T) '' minimalMonomialExponents I)) := by
  rw [monomialLocalization_def]
  conv_lhs => rw [hI.eq_span_minimalMonomialExponents]
  rw [Ideal.map_span, Set.image_image]
  have heq : (fun x ↦ (monomialLocMap R T).toRingHom (monomial x (1 : R))) =
      fun α : V →₀ ℕ ↦ monomial (α.subtypeDomain (· ∈ T)) (1 : R) :=
    funext fun α ↦ monomialLocMap_monomial α 1
  rw [heq, Set.image_image]

/-- Monomial localization of a monomial ideal is a monomial ideal. -/
theorem isMonomialIdeal_monomialLocalization {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) (T : Set V) : IsMonomialIdeal (monomialLocalization I T) := by
  rw [span_monomialLocMap_eq I hI T]; exact isMonomialIdeal_span_monomial_image _

/-- Monomial localization of a squarefree monomial ideal is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_monomialLocalization {I : Ideal (MvPolynomial V R)}
    (hI : IsSquarefreeMonomialIdeal I) (T : Set V) :
    IsSquarefreeMonomialIdeal (monomialLocalization I T) := by
  classical
  obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hI
  rw [monomialLocalization_def, Ideal.map_span, Set.image_image]
  have heq : (fun x ↦ (monomialLocMap R T).toRingHom (squarefreeMonomial R x)) =
      fun S : Finset V ↦ squarefreeMonomial R (S.subtype (· ∈ T)) :=
    funext fun S ↦ monomialLocMap_squarefreeMonomial S
  rw [heq, ← Set.image_image (g := squarefreeMonomial R)]
  exact isSquarefreeMonomialIdeal_span_image _

/-- Monomial membership criterion for `monomialLocalization I T`. -/
theorem monomial_mem_monomialLocalization_iff {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) (T : Set V) (β : ↥T →₀ ℕ) :
    monomial β (1 : R) ∈ monomialLocalization I T ↔
      ∃ α ∈ minimalMonomialExponents I, α.subtypeDomain (· ∈ T) ≤ β := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim I ⊤, monomialLocalization_top, minimalMonomialExponents_top]; simp
  · rw [span_monomialLocMap_eq I hI T, mem_ideal_span_monomial_image]
    classical rw [support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_image, exists_exists_and_eq_and]

/-- Localization at `Set.univ` coincides with pushing `I` along
`renameEquiv R (Equiv.Set.univ V).symm`, and maps back to `I` along `rename Subtype.val`. -/
theorem monomialLocalization_univ_equiv (I : Ideal (MvPolynomial V R)) :
    monomialLocalization I (Set.univ : Set V) =
        I.map (renameEquiv R (Equiv.Set.univ V).symm).toRingEquiv.toRingHom ∧
      (monomialLocalization I (Set.univ : Set V)).map
          (rename (R := R) (Subtype.val : ↥(Set.univ : Set V) → V)).toRingHom = I := by
  have hmap : (monomialLocMap R (Set.univ : Set V)).toRingHom =
      (renameEquiv R (Equiv.Set.univ V).symm).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext (A := MvPolynomial ↥(Set.univ : Set V) R) (fun r ↦ by simp)
    intro v; change monomialLocMap R Set.univ (X v) = rename (Equiv.Set.univ V).symm (X v)
    rw [monomialLocMap_X_of_mem (Set.mem_univ v), rename_X]; rfl
  refine ⟨by rw [monomialLocalization_def, hmap], ?_⟩
  rw [monomialLocalization_def, hmap, Ideal.map_map]
  have hid : (rename (R := R) (Subtype.val : ↥(Set.univ : Set V) → V)).toRingHom.comp
      (renameEquiv R (Equiv.Set.univ V).symm).toRingEquiv.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext (A := MvPolynomial V R) (fun r ↦ by simp)
    intro v; simp
  rw [hid, Ideal.map_id]

private lemma subtypeDomain_step_of_mem_notMem {α : V →₀ ℕ} {T : Set V} {i : ↥T} {j : V}
    (hj : j ∉ T) :
    (α - Finsupp.single i.1 1 + Finsupp.single j 1).subtypeDomain (· ∈ T) =
      α.subtypeDomain (· ∈ T) - Finsupp.single i 1 := by
  ext u; have huj : u.1 ≠ j := fun h ↦ hj (h ▸ u.2)
  rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_eq_of_ne huj, add_zero, Finsupp.tsub_apply]
  rcases eq_or_ne u i with rfl | hui
  · simp [Finsupp.subtypeDomain_apply]
  · rw [Finsupp.single_eq_of_ne hui, Finsupp.single_eq_of_ne fun h ↦ hui (Subtype.ext h)]; rfl

private lemma subtypeDomain_step_of_mem_mem {α : V →₀ ℕ} {T : Set V} {i j : ↥T} :
    (α - Finsupp.single i.1 1 + Finsupp.single j.1 1).subtypeDomain (· ∈ T) =
      α.subtypeDomain (· ∈ T) - Finsupp.single i 1 + Finsupp.single j 1 := by
  ext u
  rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.add_apply, Finsupp.tsub_apply]
  have hs : ∀ (x : ↥T), (Finsupp.single x.1 1) u.1 = (Finsupp.single x 1) u := fun x ↦ by
    rcases eq_or_ne u x with rfl | hux
    · simp
    · rw [Finsupp.single_eq_of_ne hux, Finsupp.single_eq_of_ne fun h ↦ hux (Subtype.ext h)]
  rw [hs i, hs j]; rfl

private lemma exists_lt_of_degree_lt {W : Type*} {u v : W →₀ ℕ} (h : u.degree < v.degree) :
    ∃ i : W, u i < v i := by
  classical
  by_contra hnot; push Not at hnot
  have hv : v.degree = ∑ x ∈ v.support ∪ u.support, v x := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_union_left (s₁ := v.support) (s₂ := u.support))
      fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx
  have hu : u.degree = ∑ x ∈ v.support ∪ u.support, u x := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_union_right (s₁ := v.support) (s₂ := u.support))
      fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx
  have hle := Finset.sum_le_sum (s := v.support ∪ u.support) fun x _ ↦ hnot x
  omega

private lemma exists_le_subtypeDomain_deg_eq_min {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) {T : Set V} {m₀ : ℕ}
    (hm₀_le : ∀ α ∈ minimalMonomialExponents I, m₀ ≤ (α.subtypeDomain (· ∈ T)).degree)
    {α₀ : V →₀ ℕ} (hα₀ : α₀ ∈ minimalMonomialExponents I)
    (hm₀_eq : (α₀.subtypeDomain (· ∈ T)).degree = m₀)
    {α : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I) :
    ∃ γ ∈ minimalMonomialExponents I,
      γ.subtypeDomain (· ∈ T) ≤ α.subtypeDomain (· ∈ T) ∧
      (γ.subtypeDomain (· ∈ T)).degree = m₀ := by
  classical
  suffices hstep : ∀ (k : ℕ) (γ : V →₀ ℕ), γ ∈ minimalMonomialExponents I →
      γ.subtypeDomain (· ∈ T) ≤ α.subtypeDomain (· ∈ T) →
      (γ.subtypeDomain (· ∈ T)).degree = k → ∃ γ' ∈ minimalMonomialExponents I,
        γ'.subtypeDomain (· ∈ T) ≤ α.subtypeDomain (· ∈ T) ∧
        (γ'.subtypeDomain (· ∈ T)).degree = m₀ from hstep _ α hα le_rfl rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro γ hγ hγ_le hγ_deg
    by_cases hk_eq : k = m₀
    · exact ⟨γ, hγ, hγ_le, hk_eq ▸ hγ_deg⟩
    · have hk_gt : m₀ < k := lt_of_le_of_ne (hγ_deg ▸ hm₀_le γ hγ) (Ne.symm hk_eq)
      suffices hdist : ∀ (d : ℕ) (δ : V →₀ ℕ), δ ∈ minimalMonomialExponents I →
          (δ.subtypeDomain (· ∈ T)).degree = m₀ →
          finsuppIntDist (toIntFinsupp (γ.subtypeDomain (· ∈ T)))
            (toIntFinsupp (δ.subtypeDomain (· ∈ T))) = d →
          ∃ γ' ∈ minimalMonomialExponents I,
            γ'.subtypeDomain (· ∈ T) ≤ γ.subtypeDomain (· ∈ T) ∧
            (γ'.subtypeDomain (· ∈ T)).degree < k from by
        obtain ⟨γ', hγ', hγ'_le, hγ'_lt⟩ := hdist _ α₀ hα₀ hm₀_eq rfl
        exact ihk _ hγ'_lt γ' hγ' (hγ'_le.trans hγ_le) rfl
      intro d; induction d using Nat.strong_induction_on with
      | _ d ihd =>
        intro δ hδ hδ_deg hd_eq
        obtain ⟨i, hi⟩ := exists_lt_of_degree_lt (by omega :
          (δ.subtypeDomain (· ∈ T)).degree < (γ.subtypeDomain (· ∈ T)).degree)
        obtain ⟨j, hj, hγ', hδ'⟩ := hI.symmetric_exchange hγ hδ
          (by simpa [Finsupp.subtypeDomain_apply] using hi)
        by_cases hjT : j ∈ T
        · let jT : ↥T := ⟨j, hjT⟩; let δ' := δ - Finsupp.single jT.1 1 + Finsupp.single i.1 1
          have hδ'res : δ'.subtypeDomain (· ∈ T) =
              δ.subtypeDomain (· ∈ T) - Finsupp.single jT 1 + Finsupp.single i 1 :=
            subtypeDomain_step_of_mem_mem (i := jT) (j := i)
          have hj_pos : 1 ≤ (δ.subtypeDomain (· ∈ T)) jT := by change 1 ≤ δ j; omega
          have hdec : finsuppIntDist (toIntFinsupp (γ.subtypeDomain (· ∈ T)))
              (toIntFinsupp (δ'.subtypeDomain (· ∈ T))) + 2 = d := by
            rw [← hd_eq, hδ'res, toIntFinsupp_step hj_pos]
            exact finsuppIntDist_elemStep_right _ _
              (Int.ofNat_lt.mpr (by simpa [jT, Finsupp.subtypeDomain_apply] using hj))
              (Int.ofNat_lt.mpr hi)
          exact ihd _ (by omega) δ' hδ' (by rw [hδ'res, degree_step hj_pos, hδ_deg]) rfl
        · let γ' := γ - Finsupp.single i.1 1 + Finsupp.single j 1
          have hγ'res : γ'.subtypeDomain (· ∈ T) =
              γ.subtypeDomain (· ∈ T) - Finsupp.single i 1 :=
            subtypeDomain_step_of_mem_notMem hjT
          have hdeg : (γ'.subtypeDomain (· ∈ T)).degree + 1 = k := by
            rw [hγ'res, ← hγ_deg]; exact degree_tsub_single (by omega)
          exact ⟨γ', hγ', hγ'res ▸ tsub_le_self, by omega⟩

/-- Minimal monomial exponents of `monomialLocalization I T` are the `T`-projections of minimal
generators of `I` achieving the minimum `T`-degree `m₀`. -/
theorem IsPolymatroidalIdeal.minimalMonomialExponents_monomialLocalization [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) (hne : I ≠ ⊥) (T : Set V) :
    let m₀ := sInf {m : ℕ | ∃ α ∈ minimalMonomialExponents I,
      (α.subtypeDomain (· ∈ T)).degree = m}
    minimalMonomialExponents (monomialLocalization I T) =
      {β : ↥T →₀ ℕ | ∃ α ∈ minimalMonomialExponents I,
        α.subtypeDomain (· ∈ T) = β ∧ β.degree = m₀} := by
  intro m₀
  let S : Set ℕ :=
    {m : ℕ | ∃ α ∈ minimalMonomialExponents I, (α.subtypeDomain (· ∈ T)).degree = m}
  have hSne : S.Nonempty := by
    obtain ⟨α, hα⟩ := hI.minimalMonomialExponents_nonempty hne; exact ⟨_, α, hα, rfl⟩
  obtain ⟨α₀, hα₀, hm₀_eq⟩ := Nat.sInf_mem hSne
  let GT : Set (↥T →₀ ℕ) :=
    {β : ↥T →₀ ℕ | ∃ α ∈ minimalMonomialExponents I, α.subtypeDomain (· ∈ T) = β ∧ β.degree = m₀}
  have hspan : monomialLocalization I T =
      Ideal.span ((fun β : ↥T →₀ ℕ ↦ monomial β (1 : R)) '' GT) := by
    refine le_antisymm ?_ ?_
    · rw [monomialLocalization_def, hI.isMonomialIdeal.eq_span_minimalMonomialExponents,
        Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      change monomialLocMap R T (monomial α (1 : R)) ∈ _
      rw [monomialLocMap_monomial]
      obtain ⟨γ, hγ, hγ_le, hγ_deg⟩ := exists_le_subtypeDomain_deg_eq_min (T := T) hI
        (fun β hβ ↦ Nat.sInf_le (s := S) ⟨β, hβ, rfl⟩) hα₀ hm₀_eq hα
      exact monomial_one_mem_of_le hγ_le (Ideal.subset_span ⟨_, ⟨γ, hγ, rfl, hγ_deg⟩, rfl⟩)
    · rw [Ideal.span_le]; rintro _ ⟨β, ⟨α, hα, rfl, _⟩, rfl⟩; dsimp only
      rw [← monomialLocMap_monomial α (1 : R), monomialLocalization_def]
      exact Ideal.mem_map_of_mem _ hα.prop
  exact minimalMonomialExponents_eq_of_span_same_degree (d := m₀) hspan fun _ ⟨_, _, _, hd⟩ ↦ hd

/-- **Herzog–Rauf–Vladoiu Monomial Localization Theorem (`[HRV, Cor 3.2]`)**. -/
theorem IsPolymatroidalIdeal.monomialLocalization {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) (T : Set V) :
    IsPolymatroidalIdeal (monomialLocalization I T) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isPolymatroidalIdeal_of_subsingleton _
  · by_cases hne : I = ⊥
    · subst hne; rw [monomialLocalization_bot]; exact isPolymatroidalIdeal_bot
    · have hmin := hI.minimalMonomialExponents_monomialLocalization hne T
      let m₀ := sInf {m : ℕ | ∃ α ∈ minimalMonomialExponents I,
        (α.subtypeDomain (· ∈ T)).degree = m}
      have hm₀_le : ∀ α ∈ minimalMonomialExponents I, m₀ ≤ (α.subtypeDomain (· ∈ T)).degree :=
        fun α hα ↦ Nat.sInf_le ⟨α, hα, rfl⟩
      refine (isPolymatroidalIdeal_iff _).mpr
        ⟨⟨m₀, isMonomialIdeal_monomialLocalization hI.isMonomialIdeal T, fun β hβ ↦ ?_⟩,
          fun β₁ hβ₁ β₂ hβ₂ i hi ↦ ?_⟩
      · rw [hmin] at hβ; obtain ⟨_, _, _, hdeg⟩ := hβ; exact hdeg
      · rw [hmin] at hβ₁ hβ₂
        obtain ⟨α₁, hα₁, rfl, hdeg₁⟩ := hβ₁; obtain ⟨α₂, hα₂, rfl, _⟩ := hβ₂
        have hi' : α₂ i.1 < α₁ i.1 := by simpa [Finsupp.subtypeDomain_apply] using hi
        obtain ⟨j, haj, hα₁'⟩ := ((isPolymatroidalIdeal_iff I).mp hI).2 α₁ hα₁ α₂ hα₂ i.1 hi'
        have hi_pos : 1 ≤ (α₁.subtypeDomain (· ∈ T)) i := by
          rw [Finsupp.subtypeDomain_apply]; omega
        have hjT : j ∈ T := by
          by_contra hj_not
          have hle := hm₀_le _ hα₁'; have hsub := degree_tsub_single hi_pos
          rw [subtypeDomain_step_of_mem_notMem hj_not] at hle; omega
        let jT : ↥T := ⟨j, hjT⟩
        refine ⟨jT, by simpa [jT, Finsupp.subtypeDomain_apply] using haj, hmin ▸ ⟨_, hα₁',
          subtypeDomain_step_of_mem_mem (j := jT), ?_⟩⟩
        rw [degree_step hi_pos, hdeg₁]

/-- Any monomial localization of a matroidal ideal is matroidal. -/
theorem IsMatroidalIdeal.monomialLocalization {I : Ideal (MvPolynomial V R)}
    (hI : IsMatroidalIdeal I) (T : Set V) : IsMatroidalIdeal (monomialLocalization I T) :=
  (isMatroidalIdeal_iff _).mpr ⟨hI.isPolymatroidalIdeal.monomialLocalization T,
    isSquarefreeMonomialIdeal_monomialLocalization hI.isSquarefreeMonomialIdeal T⟩

private lemma degree_eq_subtypeDomain_ne_add {α : V →₀ ℕ} (k : V) :
    (α.subtypeDomain (· ∈ {u : V | u ≠ k})).degree + α k = α.degree := by
  classical
  have hsupp : (α.subtypeDomain (· ∈ {u : V | u ≠ k})).degree = ∑ u ∈ α.support.erase k, α u := by
    rw [Finsupp.degree_apply]
    refine Finset.sum_nbij (fun x ↦ x.1) (fun x hx ↦ by
        have hne : (α.subtypeDomain (· ∈ {u : V | u ≠ k})) x ≠ 0 := Finsupp.mem_support_iff.mp hx
        exact Finset.mem_erase.mpr ⟨x.2, Finsupp.mem_support_iff.mpr hne⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, by
        have hne : α v ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hv).2
        exact Finsupp.mem_support_iff.mpr (by simpa [Finsupp.subtypeDomain_apply] using hne), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsupp, Finsupp.degree_apply]
  by_cases hk : k ∈ α.support
  · rw [add_comm, Finset.add_sum_erase α.support α hk]
  · rw [Finsupp.notMem_support_iff.mp hk, add_zero, Finset.erase_eq_of_notMem hk]

/-- Over `[Nontrivial R]`, if `I` is a matroidal ideal generated in degree `d` and
`k ∈ idealVarSupport I`, then `monomialLocalization I {u | u ≠ k}` has degree `d - 1`. -/
theorem IsMatroidalIdeal.isGeneratedInSingleDegree_monomialLocalization_ne [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMatroidalIdeal I) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) {k : V} (hk : k ∈ idealVarSupport I) :
    IsGeneratedInSingleDegree (MvPolynomial.monomialLocalization I {u : V | u ≠ k}) (d - 1) := by
  obtain ⟨α₀, hα₀, hk_supp⟩ := mem_idealVarSupport_iff.mp hk
  have hne : I ≠ ⊥ := fun hbot ↦ by
    have he : α₀ ∈ monomialUpperSet (⊥ : Ideal (MvPolynomial V R)) := hbot ▸ hα₀.prop
    rw [monomialUpperSet_bot] at he; exact UpperSet.notMem_top he
  have hα₀k : α₀ k = 1 :=
    le_antisymm (hI.le_one_of_mem_minimalMonomialExponents hα₀ k)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk_supp))
  have hdeg₀ : (α₀.subtypeDomain (· ∈ {u : V | u ≠ k})).degree = d - 1 := by
    have := degree_eq_subtypeDomain_ne_add (α := α₀) k; rw [hd.2 α₀ hα₀] at this; omega
  have hm₀_eq : sInf {m : ℕ | ∃ α ∈ minimalMonomialExponents I,
      (α.subtypeDomain (· ∈ {u : V | u ≠ k})).degree = m} = d - 1 := by
    refine le_antisymm (Nat.sInf_le ⟨α₀, hα₀, hdeg₀⟩) (le_csInf ⟨_, α₀, hα₀, hdeg₀⟩ ?_)
    rintro _ ⟨α, hα, rfl⟩
    have := degree_eq_subtypeDomain_ne_add (α := α) k
    have := hI.le_one_of_mem_minimalMonomialExponents hα k; have := hd.2 α hα; omega
  have hmin := hI.isPolymatroidalIdeal.minimalMonomialExponents_monomialLocalization hne
    {u : V | u ≠ k}
  refine ⟨isMonomialIdeal_monomialLocalization hI.isPolymatroidalIdeal.isMonomialIdeal _,
    fun β hβ ↦ ?_⟩
  rw [hmin] at hβ; obtain ⟨_, _, _, hdeg⟩ := hβ; rw [hdeg, hm₀_eq]
end IdealOps
end MonomialLocalization

/-! ### 2. Linear Relation Graphs (`[HV]`, `[HQ]`) -/

section LinearRelationGraph
variable {V R : Type*} [CommSemiring R]

/-- The **linear relation graph** of `I`: distinct `i ≠ j` are adjacent iff
`α + Finsupp.single i 1 = β + Finsupp.single j 1` for some `α, β ∈ minimalMonomialExponents I`. -/
def linearRelationGraph (I : Ideal (MvPolynomial V R)) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ α ∈ minimalMonomialExponents I, ∃ β ∈ minimalMonomialExponents I,
    α + Finsupp.single i 1 = β + Finsupp.single j 1
  symm := ⟨fun _ _ ⟨hne, α, hα, β, hβ, heq⟩ ↦ ⟨hne.symm, β, hβ, α, hα, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `MvPolynomial.linearRelationGraph`. -/
@[simp, grind =] theorem linearRelationGraph_adj {I : Ideal (MvPolynomial V R)} {i j : V} :
    (linearRelationGraph I).Adj i j ↔ i ≠ j ∧ ∃ α ∈ minimalMonomialExponents I,
      ∃ β ∈ minimalMonomialExponents I, α + Finsupp.single i 1 = β + Finsupp.single j 1 := Iff.rfl

/-- Active vertex set of `linearRelationGraph I`: variables `i` adjacent to at least one `j`. -/
def linearRelationVertices (I : Ideal (MvPolynomial V R)) : Set V :=
  {i : V | ∃ j : V, (linearRelationGraph I).Adj i j}

/-- Definitional unfolding of `MvPolynomial.linearRelationVertices`. -/
lemma linearRelationVertices_def (I : Ideal (MvPolynomial V R)) :
    linearRelationVertices I = {i : V | ∃ j : V, (linearRelationGraph I).Adj i j} := (rfl)

/-- Membership characterization for `MvPolynomial.linearRelationVertices`. -/
@[simp, grind =] theorem mem_linearRelationVertices_iff {I : Ideal (MvPolynomial V R)} {i : V} :
    i ∈ linearRelationVertices I ↔ ∃ j : V, (linearRelationGraph I).Adj i j := Iff.rfl

/-- `linearRelationVertices I` coincides with `(linearRelationGraph I).support`. -/
theorem linearRelationVertices_eq_support (I : Ideal (MvPolynomial V R)) :
    linearRelationVertices I = (linearRelationGraph I).support := (rfl)

/-- Connected component count of `(linearRelationGraph I).induce (linearRelationVertices I)`. -/
noncomputable def linearRelationComponentCount (I : Ideal (MvPolynomial V R)) : ℕ :=
  Nat.card ((linearRelationGraph I).induce (linearRelationVertices I)).ConnectedComponent

/-- Definitional unfolding of `MvPolynomial.linearRelationComponentCount`. -/
lemma linearRelationComponentCount_def (I : Ideal (MvPolynomial V R)) :
    linearRelationComponentCount I =
      Nat.card ((linearRelationGraph I).induce (linearRelationVertices I)).ConnectedComponent :=
  (rfl)

/-- Every vertex of `linearRelationVertices I` lies in `idealVarSupport I`. -/
theorem linearRelationVertices_subset_idealVarSupport (I : Ideal (MvPolynomial V R)) :
    linearRelationVertices I ⊆ idealVarSupport I := by
  rintro i ⟨j, hij, α, _, β, hβ, heq⟩
  have heqi := congrFun (congrArg DFunLike.coe heq) i
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at heqi
  exact mem_idealVarSupport_iff.mpr ⟨β, hβ, Finsupp.mem_support_iff.mpr (by omega)⟩

/-- For any gcd-free polymatroidal ideal `I`, `linearRelationVertices I = idealVarSupport I`. -/
theorem linearRelationVertices_eq_idealVarSupport {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) (hgcd : IsGcdFree I) :
    linearRelationVertices I = idealVarSupport I := by
  refine Set.Subset.antisymm (linearRelationVertices_subset_idealVarSupport I) fun i hi ↦ ?_
  obtain ⟨α, hα, hi_supp⟩ := mem_idealVarSupport_iff.mp hi
  have hpos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp)
  obtain ⟨β, hβ, hβi⟩ := hgcd.exists_apply_eq_zero i
  obtain ⟨j, _, hstep⟩ := ((isPolymatroidalIdeal_iff I).mp hI).2 α hα β hβ i (by omega)
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have heq : (α - Finsupp.single i 1 + Finsupp.single j 1) + Finsupp.single i 1 =
      α + Finsupp.single j 1 := by
    rw [add_right_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)]
  exact ⟨j, hij, _, hstep, α, hα, heq⟩

/-- For any fully supported gcd-free polymatroidal ideal `I`, `linearRelationVertices I = univ`. -/
theorem linearRelationVertices_eq_univ_of_isPolymatroidalIdeal {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I) (hgcd : IsGcdFree I) :
    linearRelationVertices I = Set.univ := by
  rw [linearRelationVertices_eq_idealVarSupport hI hgcd]
  exact (isFullSupported_iff_idealVarSupport_eq_univ I).mp hfull

/-- When `linearRelationVertices I = Set.univ`, `linearRelationComponentCount I` equals
`Nat.card (linearRelationGraph I).ConnectedComponent`. -/
theorem linearRelationComponentCount_eq_card_connectedComponent {I : Ideal (MvPolynomial V R)}
    (huniv : linearRelationVertices I = Set.univ) :
    linearRelationComponentCount I = Nat.card (linearRelationGraph I).ConnectedComponent := by
  rw [linearRelationComponentCount_def]
  let e : ↥(linearRelationVertices I) ≃ V :=
    (Equiv.subtypeEquivRight fun x ↦ by rw [huniv]).trans (Equiv.Set.univ V)
  let iso : (linearRelationGraph I).induce (linearRelationVertices I) ≃g linearRelationGraph I :=
    ⟨e, fun {u v} ↦ by simp [e]⟩
  exact Nat.card_congr iso.connectedComponentEquiv

/-- **Localization Graph Monotonicity**: over `[Nontrivial R]`, if `I` is a polymatroidal ideal
generated in degree `d` and `monomialLocalization I {u | u ≠ k}` is generated in degree `d - 1`,
then every edge `{i, j}` in `linearRelationGraph (monomialLocalization I {u | u ≠ k})` lifts to
`{i.1, j.1}` in `linearRelationGraph I`. -/
theorem adj_linearRelationGraph_of_monomialLocalization_ne [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) {k : V}
    (hloc : IsGeneratedInSingleDegree (monomialLocalization I {u : V | u ≠ k}) (d - 1))
    {i j : ↥({u : V | u ≠ k} : Set V)}
    (hadj : (linearRelationGraph (monomialLocalization I {u : V | u ≠ k})).Adj i j) :
    (linearRelationGraph I).Adj i.1 j.1 := by
  obtain ⟨hij, β₁, hβ₁, β₂, hβ₂, heq⟩ := hadj
  have hne : I ≠ ⊥ := fun hbot ↦ by
    rw [hbot, monomialLocalization_bot] at hβ₁
    exact UpperSet.notMem_top (monomialUpperSet_bot (σ := ↥({u : V | u ≠ k} : Set V))
      (R := R) ▸ hβ₁.prop)
  have hmin := hI.minimalMonomialExponents_monomialLocalization hne {u : V | u ≠ k}
  have hdeg₁ : β₁.degree = d - 1 := hloc.2 β₁ hβ₁
  have hdeg₂ : β₂.degree = d - 1 := hloc.2 β₂ hβ₂
  rw [hmin] at hβ₁ hβ₂
  obtain ⟨α₁, hα₁, hα₁_eq, _⟩ := hβ₁; obtain ⟨α₂, hα₂, hα₂_eq, _⟩ := hβ₂
  have hα₁k_eq : α₁ k = α₂ k := by
    have h1 := degree_eq_subtypeDomain_ne_add (α := α₁) k
    have h2 := degree_eq_subtypeDomain_ne_add (α := α₂) k
    rw [hα₁_eq, hdeg₁, hd.2 α₁ hα₁] at h1
    rw [hα₂_eq, hdeg₂, hd.2 α₂ hα₂] at h2
    omega
  refine ⟨fun h ↦ hij (Subtype.ext h), α₁, hα₁, α₂, hα₂, ?_⟩
  ext u; by_cases hu : u = k
  · subst hu
    simp [Finsupp.single_eq_of_ne (ne_comm.mp i.2), Finsupp.single_eq_of_ne (ne_comm.mp j.2),
      hα₁k_eq]
  · have hequ := congrFun (congrArg DFunLike.coe heq) ⟨u, hu⟩
    have hs : ∀ (x : ↥({u : V | u ≠ k} : Set V)),
        (Finsupp.single x 1) ⟨u, hu⟩ = (Finsupp.single x.1 1) u := fun x ↦ by
      rcases eq_or_ne (⟨u, hu⟩ : ↥{u : V | u ≠ k}) x with rfl | hux
      · simp
      · rw [Finsupp.single_eq_of_ne hux, Finsupp.single_eq_of_ne fun h ↦ hux (Subtype.ext h)]
    simp only [Finsupp.add_apply, ← hα₁_eq, ← hα₂_eq, hs] at hequ ⊢; exact hequ

/-- Matroidal specialization of `adj_linearRelationGraph_of_monomialLocalization_ne`. -/
theorem IsMatroidalIdeal.adj_linearRelationGraph_monomialLocalization_ne [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMatroidalIdeal I) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) {k : V} (hk : k ∈ idealVarSupport I)
    {i j : ↥({u : V | u ≠ k} : Set V)}
    (hadj : (linearRelationGraph
      (MvPolynomial.monomialLocalization I {u : V | u ≠ k})).Adj i j) :
    (linearRelationGraph I).Adj i.1 j.1 :=
  adj_linearRelationGraph_of_monomialLocalization_ne hI.isPolymatroidalIdeal hd
    (hI.isGeneratedInSingleDegree_monomialLocalization_ne hd hk) hadj

/-- Graph homomorphism lifting edges of `linearRelationGraph (monomialLocalization I {u | u ≠ k})`
to `linearRelationGraph I`. -/
def linearRelationLocalizationHom [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) {d : ℕ} (hd : IsGeneratedInSingleDegree I d) {k : V}
    (hloc : IsGeneratedInSingleDegree (monomialLocalization I {u : V | u ≠ k}) (d - 1)) :
    linearRelationGraph (monomialLocalization I {u : V | u ≠ k}) →g linearRelationGraph I where
  toFun := Subtype.val
  map_rel' := adj_linearRelationGraph_of_monomialLocalization_ne hI hd hloc
end LinearRelationGraph

/-! ### 3. Concrete Matroidal Witness over `ℚ` -/

section Witness

private lemma X_mul_X_eq_monomial {V R : Type*} [CommSemiring R] (i j : V) :
    X i * X j = monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : R) := by
  rw [X, X, monomial_mul_monomial, mul_one]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma eq_fin3 {u v : Fin 3 →₀ ℕ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext k; rcases fin3_cases k with rfl | rfl | rfl <;> assumption

/-- The uniform matroidal ideal `I_{2;3} = (X 0 * X 1, X 1 * X 2, X 0 * X 2) ⊆ ℚ[X_0, X_1, X_2]`. -/
noncomputable def matroidalWitnessIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}

/-- Definitional unfolding of `MvPolynomial.matroidalWitnessIdeal`. -/
lemma matroidalWitnessIdeal_def :
    matroidalWitnessIdeal = Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2} := (rfl)

private noncomputable def matWitnessSet : Set (Fin 3 →₀ ℕ) :=
  {Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1 + Finsupp.single 2 1,
   Finsupp.single 0 1 + Finsupp.single 2 1}

private lemma minExp_matroidalWitnessIdeal :
    minimalMonomialExponents matroidalWitnessIdeal = matWitnessSet := by
  have hspan : matroidalWitnessIdeal =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) '' matWitnessSet) := by
    rw [matroidalWitnessIdeal_def, matWitnessSet, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton, X_mul_X_eq_monomial, X_mul_X_eq_monomial, X_mul_X_eq_monomial]
  refine minimalMonomialExponents_eq_of_span_same_degree (d := 2) hspan ?_
  rintro α (rfl | rfl | rfl) <;> simp [map_add, Finsupp.degree_single]

/-- `matroidalWitnessIdeal` is a matroidal ideal. -/
theorem isMatroidalIdeal_matroidalWitnessIdeal : IsMatroidalIdeal matroidalWitnessIdeal := by
  have hsq : IsSquarefreeMonomialIdeal matroidalWitnessIdeal := by
    refine isSquarefreeMonomialIdeal_iff.mpr ⟨{{0, 1}, {1, 2}, {0, 2}}, ?_⟩
    rw [matroidalWitnessIdeal_def, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    simp only [squarefreeMonomial_eq_monomial, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), X_mul_X_eq_monomial]
  refine (isMatroidalIdeal_iff _).mpr ⟨(isPolymatroidalIdeal_iff _).mpr
    ⟨⟨2, hsq.isMonomialIdeal, fun α hα ↦ ?_⟩, fun α hα β hβ i hi ↦ ?_⟩, hsq⟩
  · rw [minExp_matroidalWitnessIdeal] at hα
    rcases hα with rfl | rfl | rfl <;> simp [map_add, Finsupp.degree_single]
  · rw [minExp_matroidalWitnessIdeal] at hα hβ ⊢
    rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;>
      rcases fin3_cases i with rfl | rfl | rfl <;> simp at hi
    · exact ⟨2, by simp, Or.inr (Or.inl (eq_fin3 (by simp) (by simp) (by simp)))⟩
    · exact ⟨2, by simp, Or.inr (Or.inr (eq_fin3 (by simp) (by simp) (by simp)))⟩
    · exact ⟨0, by simp, Or.inl (eq_fin3 (by simp) (by simp) (by simp))⟩
    · exact ⟨0, by simp, Or.inr (Or.inr (eq_fin3 (by simp) (by simp) (by simp)))⟩
    · exact ⟨1, by simp, Or.inl (eq_fin3 (by simp) (by simp) (by simp))⟩
    · exact ⟨1, by simp, Or.inr (Or.inl (eq_fin3 (by simp) (by simp) (by simp)))⟩

/-- `matroidalWitnessIdeal` is fully supported on `Fin 3`. -/
theorem isFullSupported_matroidalWitnessIdeal : IsFullSupported matroidalWitnessIdeal := by
  refine (isFullSupported_iff _).mpr fun v ↦ ?_
  rw [mem_idealVarSupport_iff, minExp_matroidalWitnessIdeal]
  rcases fin3_cases v with rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, Finsupp.mem_support_iff.mpr (by simp)⟩
  · exact ⟨_, Or.inl rfl, Finsupp.mem_support_iff.mpr (by simp)⟩
  · exact ⟨_, Or.inr (Or.inl rfl), Finsupp.mem_support_iff.mpr (by simp)⟩

/-- `matroidalWitnessIdeal` is gcd-free and nonzero. -/
theorem isGcdFree_matroidalWitnessIdeal : IsGcdFree matroidalWitnessIdeal := by
  refine (isGcdFree_iff _).mpr ⟨fun hbot ↦ ?_, fun v ↦ ?_⟩
  · have hmem : X 0 * X 1 ∈ matroidalWitnessIdeal := Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot, Ideal.mem_bot, X_mul_X_eq_monomial] at hmem
    exact (monomial_eq_zero.not.mpr one_ne_zero) hmem
  · rw [minExp_matroidalWitnessIdeal]; rcases fin3_cases v with rfl | rfl | rfl
    · exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
    · exact ⟨_, Or.inl rfl, by simp⟩

/-- The linear relation graph of `matroidalWitnessIdeal` has `1` connected component. -/
theorem linearRelationComponentCount_matroidalWitnessIdeal :
    linearRelationComponentCount matroidalWitnessIdeal = 1 := by
  have huniv := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal
    isMatroidalIdeal_matroidalWitnessIdeal.isPolymatroidalIdeal
    isFullSupported_matroidalWitnessIdeal isGcdFree_matroidalWitnessIdeal
  rw [linearRelationComponentCount_eq_card_connectedComponent huniv,
    SimpleGraph.card_connectedComponent_eq_one_iff]
  have h01 : (linearRelationGraph matroidalWitnessIdeal).Adj 0 1 := by
    rw [linearRelationGraph_adj, minExp_matroidalWitnessIdeal]
    exact ⟨by decide, _, Or.inr (Or.inl rfl), _, Or.inr (Or.inr rfl),
      eq_fin3 (by simp) (by simp) (by simp)⟩
  have h12 : (linearRelationGraph matroidalWitnessIdeal).Adj 1 2 := by
    rw [linearRelationGraph_adj, minExp_matroidalWitnessIdeal]
    exact ⟨by decide, _, Or.inr (Or.inr rfl), _, Or.inl rfl,
      eq_fin3 (by simp) (by simp) (by simp)⟩
  refine ⟨fun u v ↦ ?_⟩
  have h02 := h01.reachable.trans h12.reachable
  rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl
  · exact .refl _
  · exact h01.reachable
  · exact h02
  · exact h01.symm.reachable
  · exact .refl _
  · exact h12.reachable
  · exact h02.symm
  · exact h12.symm.reachable
  · exact .refl _

/-- The associated `BasePolymatroid` of `matroidalWitnessIdeal` has `3` bases. -/
theorem card_basesFinset_toBasePolymatroid_matroidalWitnessIdeal :
    (toBasePolymatroid matroidalWitnessIdeal
      isMatroidalIdeal_matroidalWitnessIdeal.isPolymatroidalIdeal
      isGcdFree_matroidalWitnessIdeal.ne_bot).basesFinset.card = 3 := by
  rw [toBasePolymatroid_basesFinset]; symm
  trans (Finset.univ : Finset (Fin 3)).card; · simp
  refine Finset.card_bij (fun k _ v ↦ if k = v then 0 else 1) ?_ ?_ ?_
  · intro k _; rw [mem_polymatroidBaseSet_iff, minExp_matroidalWitnessIdeal]
    rcases fin3_cases k with rfl | rfl | rfl
    · exact ⟨_, Or.inr (Or.inl rfl), by ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp⟩
    · exact ⟨_, Or.inr (Or.inr rfl), by ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp⟩
    · exact ⟨_, Or.inl rfl, by ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp⟩
  · intro k₁ _ k₂ _ heq
    have := congrFun heq k₁; by_contra hne; simp [Ne.symm hne] at this
  · intro a ha; rw [mem_polymatroidBaseSet_iff, minExp_matroidalWitnessIdeal] at ha
    obtain ⟨α, hα, rfl⟩ := ha
    rcases hα with rfl | rfl | rfl
    · exact ⟨2, Finset.mem_univ _, by ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp⟩
    · exact ⟨0, Finset.mem_univ _, by ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp⟩
    · exact ⟨1, Finset.mem_univ _, by ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp⟩
end Witness

end MvPolynomial
