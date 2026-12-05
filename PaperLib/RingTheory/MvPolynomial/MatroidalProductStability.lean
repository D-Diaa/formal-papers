module

public import PaperLib.RingTheory.MvPolynomial.MatroidalStability

import PaperLib.RingTheory.Ideal.PrimaryDecomposition

/-!
# Product Characterization of Stability Index `= 1` for Matroidal Ideals

Over a field `k` and finite variable set `V`, this module establishes the converse directions and
full product characterization of `depthStabilityIndex I = 1` and `assStabilityIndex I = 1` for
matroidal ideals: any product of coordinate variable prime ideals over pairwise disjoint nonempty
sets has stability indices `1`, every nonzero proper matroidal ideal with `depthStabilityIndex = 1`
factors as such a product, and `assStabilityIndex I = 1 ↔ depthStabilityIndex I = 1`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MvPolynomial.isPolymatroidalIdeal_finset_prod_coordVarIdeal`
* `MvPolynomial.depthStabilityIndex_prod_coordVarIdeal_eq_one`
* `MvPolynomial.assStabilityIndex_prod_coordVarIdeal_eq_one`
* `MvPolynomial.IsMatroidalIdeal.eq_prod_coordVarIdeal_of_depthStabilityIndex_eq_one`
* `MvPolynomial.IsMatroidalIdeal.assStabilityIndex_eq_one_iff_depthStabilityIndex_eq_one`
-/

public section

universe v u

namespace MvPolynomial

section ProductStability

private lemma notMem_associatedPrimes_top {A : Type*} [CommRing A] (P : Ideal A) :
    P ∉ (⊤ : Ideal A).associatedPrimes := by
  intro hP
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def] at hP
  obtain ⟨hprime, x, hx⟩ := hP
  exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem P
    (hx ▸ Ideal.le_radical (Submodule.mem_colon_singleton.mpr Submodule.mem_top)) isUnit_one)

private lemma pow_ne_bot_of_ne_bot {A : Type*} [CommRing A] [IsDomain A]
    {I : Ideal A} (hne : I ≠ ⊥) (t : ℕ) : I ^ t ≠ ⊥ := by
  intro hbot
  apply hne
  rw [Submodule.eq_bot_iff]
  by_contra! hnot
  obtain ⟨x, hxI, hx0⟩ := hnot
  exact pow_ne_zero t hx0 (Ideal.mem_bot.mp (hbot ▸ Ideal.pow_mem_pow hxI t))

private lemma pow_ne_top_of_ne_top {A : Type*} [CommRing A] {I : Ideal A}
    (hne : I ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) : I ^ t ≠ ⊤ :=
  fun htop ↦ hne (top_unique (htop ▸ Ideal.pow_le_self (by omega : t ≠ 0)))

private lemma minimalMonomialExponents_top' {V R : Type*} [CommSemiring R] :
    minimalMonomialExponents (⊤ : Ideal (MvPolynomial V R)) = {0} := by
  ext α
  have h0 : (0 : V →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial V R)) :=
    mem_monomialUpperSet_iff.mpr Submodule.mem_top
  exact ⟨fun h ↦ (h.eq_of_le h0 bot_le).symm, fun h ↦ h ▸ ⟨h0, fun _ _ _ ↦ bot_le⟩⟩

private lemma ne_top_of_exists_minExp_ne_zero {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} {α : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I)
    (hα0 : α ≠ 0) : I ≠ ⊤ := by
  intro htop
  rw [htop, minimalMonomialExponents_top'] at hα
  exact hα0 hα

private lemma single_mem_monomialUpperSet_coordVarIdeal {V R : Type*} [CommSemiring R]
    {S : Set V} {v : V} (hv : v ∈ S) :
    Finsupp.single v 1 ∈ monomialUpperSet (coordVarIdeal R S) := by
  rw [mem_monomialUpperSet_iff, ← X, coordVarIdeal_def]
  exact Ideal.subset_span ⟨v, hv, rfl⟩

private lemma isGeneratedInSingleDegree_coordVarIdeal {V R : Type*} [CommSemiring R]
    [Nontrivial R] (S : Set V) :
    IsGeneratedInSingleDegree (coordVarIdeal R S) 1 := by
  refine ⟨isMonomialIdeal_coordVarIdeal R S, fun α hα ↦ ?_⟩
  obtain ⟨v, hv, hv1⟩ := (mem_coordVarIdeal_monomial_one_iff S α).mp hα.prop
  have hvs := single_mem_monomialUpperSet_coordVarIdeal (R := R) hv
  rw [← hα.eq_of_le hvs (Finsupp.single_le_iff.mpr hv1), Finsupp.degree_single]

private lemma isPolymatroidalIdeal_coordVarIdeal {V R : Type*} [CommSemiring R] (S : Set V) :
    IsPolymatroidalIdeal (coordVarIdeal R S) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isPolymatroidalIdeal_of_subsingleton _
  · refine (isPolymatroidalIdeal_iff _).mpr ⟨⟨1, isGeneratedInSingleDegree_coordVarIdeal S⟩, ?_⟩
    intro α hα β hβ i hi
    obtain ⟨u, hu, hu1⟩ := (mem_coordVarIdeal_monomial_one_iff S α).mp hα.prop
    obtain ⟨v, hv, hv1⟩ := (mem_coordVarIdeal_monomial_one_iff S β).mp hβ.prop
    have hαu : α = Finsupp.single u 1 :=
      (hα.eq_of_le (single_mem_monomialUpperSet_coordVarIdeal hu)
        (Finsupp.single_le_iff.mpr hu1)).symm
    have hβv : β = Finsupp.single v 1 :=
      (hβ.eq_of_le (single_mem_monomialUpperSet_coordVarIdeal hv)
        (Finsupp.single_le_iff.mpr hv1)).symm
    subst hαu hβv
    have hiu : i = u := by_contra fun h ↦ by simp [Finsupp.single_eq_of_ne h] at hi
    subst hiu
    have huv : i ≠ v := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
    refine ⟨v, by simp [huv.symm], ?_⟩
    have hvs : Finsupp.single v 1 ∈ monomialUpperSet (coordVarIdeal R S) :=
      single_mem_monomialUpperSet_coordVarIdeal hv
    have hmin : Finsupp.single v 1 ∈ minimalMonomialExponents (coordVarIdeal R S) := by
      refine ⟨hvs, fun γ hγ hle ↦ ?_⟩
      obtain ⟨w, _, hw1⟩ := (mem_coordVarIdeal_monomial_one_iff S γ).mp hγ
      have := hle w
      have hvw : v = w := by_contra fun h ↦ by
        rw [Finsupp.single_eq_of_ne (Ne.symm h)] at this; omega
      subst hvw
      exact Finsupp.single_le_iff.mpr hw1
    simpa [tsub_self, zero_add] using hmin

/-- Any finite product of coordinate variable ideals is polymatroidal. -/
theorem isPolymatroidalIdeal_finset_prod_coordVarIdeal {V R ι : Type*} [CommSemiring R]
    (S : ι → Set V) (s : Finset ι) :
    IsPolymatroidalIdeal (∏ i ∈ s, coordVarIdeal R (S i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Ideal.one_eq_top]; exact isPolymatroidalIdeal_top
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    exact (isPolymatroidalIdeal_coordVarIdeal (S a)).mul ih

private lemma isGeneratedInSingleDegree_mul {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I₁ I₂ : Ideal (MvPolynomial V R)} {d₁ d₂ : ℕ} (h₁ : IsGeneratedInSingleDegree I₁ d₁)
    (h₂ : IsGeneratedInSingleDegree I₂ d₂) :
    IsGeneratedInSingleDegree (I₁ * I₂) (d₁ + d₂) := by
  refine ⟨h₁.1.mul h₂.1, fun γ hγ ↦ ?_⟩
  rw [minimalMonomialExponents_mul_of_isGeneratedInSingleDegree h₁ h₂] at hγ
  obtain ⟨α, hα, β, hβ, rfl⟩ := hγ
  rw [map_add, h₁.2 α hα, h₂.2 β hβ]

private lemma isGeneratedInSingleDegree_finset_prod_coordVarIdeal {V R ι : Type*} [CommSemiring R]
    [Nontrivial R] (S : ι → Set V) (s : Finset ι) :
    IsGeneratedInSingleDegree (∏ i ∈ s, coordVarIdeal R (S i)) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Ideal.one_eq_top]
    exact ⟨isMonomialIdeal_top, fun α hα ↦ by
      rw [minimalMonomialExponents_top'] at hα; rw [Set.mem_singleton_iff.mp hα, map_zero]⟩
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact isGeneratedInSingleDegree_mul (isGeneratedInSingleDegree_coordVarIdeal (S a)) ih

private lemma mem_minimalMonomialExponents_finset_prod_coordVarIdeal {V R ι : Type*}
    [CommSemiring R] [Nontrivial R] [Nonempty V] (S : ι → Set V) (s : Finset ι) {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents (∏ i ∈ s, coordVarIdeal R (S i))) :
    ∃ w : ι → V, (∀ i ∈ s, w i ∈ S i) ∧ α = ∑ i ∈ s, Finsupp.single (w i) 1 := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    simp only [Finset.prod_empty, Ideal.one_eq_top, minimalMonomialExponents_top'] at hα
    exact ⟨fun _ ↦ Classical.arbitrary V, fun _ h ↦ absurd h (Finset.notMem_empty _), by
      simp [Set.mem_singleton_iff.mp hα]⟩
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha] at hα
    rw [minimalMonomialExponents_mul_of_isGeneratedInSingleDegree
      (isGeneratedInSingleDegree_coordVarIdeal (S a))
      (isGeneratedInSingleDegree_finset_prod_coordVarIdeal S s')] at hα
    obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := hα
    obtain ⟨v, hv, hv1⟩ := (mem_coordVarIdeal_monomial_one_iff (S a) α₁).mp hα₁.prop
    have hα₁_eq : α₁ = Finsupp.single v 1 :=
      (hα₁.eq_of_le (single_mem_monomialUpperSet_coordVarIdeal hv)
        (Finsupp.single_le_iff.mpr hv1)).symm
    obtain ⟨w, hw, rfl⟩ := ih hα₂
    refine ⟨fun i ↦ if i = a then v else w i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his'
      · simp [hv]
      · simp [ne_of_mem_of_not_mem his' ha, hw i his']
    · rw [Finset.sum_insert ha, hα₁_eq]
      dsimp only
      simp only [ite_true]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi ha]

/-- **Converse of Product Characterization (Depth)**: any product of coordinate variable prime
ideals over pairwise disjoint nonempty sets has `depthStabilityIndex = 1`. -/
theorem depthStabilityIndex_prod_coordVarIdeal_eq_one {V : Type v} {k : Type u} [Field k] [Finite V]
    {d : ℕ} (S : Fin d → Set V) (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b))
    (hne : ∀ a : Fin d, (S a).Nonempty) :
    depthStabilityIndex (∏ a : Fin d, coordVarIdeal k (S a)) = 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  let P : Fin d → Ideal (MvPolynomial V k) := fun a ↦ coordVarIdeal k (S a)
  let I : Ideal (MvPolynomial V k) := ∏ a : Fin d, P a
  have hI : IsPolymatroidalIdeal I := isPolymatroidalIdeal_finset_prod_coordVarIdeal S Finset.univ
  by_cases hd0 : d = 0
  · subst hd0
    have htop : I = ⊤ := by simp [I, Ideal.one_eq_top]
    change depthStabilityIndex I = 1
    rw [htop, depthStabilityIndex_top]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let _ : Nonempty V := ⟨(hne ⟨0, hd1⟩).some⟩
    have hdeg_I : IsGeneratedInSingleDegree I d := by
      simpa using isGeneratedInSingleDegree_finset_prod_coordVarIdeal S Finset.univ
    let Sfin : Fin d → Finset V := fun a ↦ Set.Finite.toFinset (Set.toFinite (S a))
    have hSfin_mem (a : Fin d) (v : V) : v ∈ Sfin a ↔ v ∈ S a := Set.Finite.mem_toFinset _
    let m : Fin d → V := fun a ↦ (Sfin a).max' (by
      obtain ⟨v, hv⟩ := hne a; exact ⟨v, (hSfin_mem a v).mpr hv⟩)
    have hm_mem : ∀ a, m a ∈ S a := fun a ↦ (hSfin_mem a _).mp (Finset.max'_mem _ _)
    have hm_inj : Function.Injective m := fun a b hab ↦ by
      by_contra hne_ab
      exact (Set.disjoint_left.mp (hdisj hne_ab) (hm_mem a)) (hab ▸ hm_mem b)
    let U : Finset V := Finset.univ.biUnion Sfin
    let M : Finset V := Finset.univ.image m
    have hMU : M ⊆ U := fun v hv ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.max'_mem _ _⟩
    have hUM_card : (U \ M).card = U.card - d := by
      rw [Finset.card_sdiff_of_subset hMU, Finset.card_image_of_injective _ hm_inj,
        Finset.card_univ, Fintype.card_fin]
    have hI_ne_bot : I ≠ ⊥ := by
      intro hbot
      have hmem : monomial (∑ a : Fin d, Finsupp.single (m a) 1) (1 : k) ∈ I := by
        have hprod : (∏ a : Fin d, X (m a) : MvPolynomial V k) =
            monomial (∑ a : Fin d, Finsupp.single (m a) 1) (1 : k) := by
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp only [Finset.prod_empty, Finset.sum_empty, monomial_zero', C_1]
          | insert a s' ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
        rw [← hprod]
        refine Ideal.prod_mem_prod fun a _ ↦ ?_
        dsimp only [P]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨m a, hm_mem a, rfl⟩
      rw [hbot, Ideal.mem_bot, monomial_eq_zero] at hmem
      exact one_ne_zero hmem
    have hI_ne_top : I ≠ ⊤ := by
      obtain ⟨α, hα⟩ := hI.minimalMonomialExponents_nonempty hI_ne_bot
      exact ne_top_of_exists_minExp_ne_zero hα fun h0 ↦ by
        have := hdeg_I.2 α hα; rw [h0, map_zero] at this; omega
    have hmin_props (t : ℕ) {γ : V →₀ ℕ} (hγ : γ ∈ minimalMonomialExponents (I ^ t)) :
        (∀ a : Fin d, ∑ v ∈ Sfin a, γ v = t) ∧ (γ.support : Set V) ⊆ (U : Set V) := by
      obtain ⟨f, hf, rfl⟩ := hI.exists_sum_eq_of_mem_minimalMonomialExponents_pow t hγ
      have hf_prop (j : Fin t) :
          (∀ a : Fin d, ∑ v ∈ Sfin a, f j v = 1) ∧ ((f j).support : Set V) ⊆ (U : Set V) := by
        obtain ⟨w, hw, hfeq⟩ := mem_minimalMonomialExponents_finset_prod_coordVarIdeal S Finset.univ
          (hf j)
        rw [hfeq]
        refine ⟨fun a ↦ ?_, fun v hv ↦ ?_⟩
        · have hwa : w a ∈ Sfin a := (hSfin_mem a _).mpr (hw a (Finset.mem_univ a))
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single (f := fun i ↦ ∑ v ∈ Sfin a, (Finsupp.single (w i) 1 : V →₀ ℕ) v)
            a (fun b _ hba ↦ Finset.sum_eq_zero fun v hv ↦
              Finsupp.single_eq_of_ne fun heq ↦
                (Set.disjoint_left.mp (hdisj hba) (hw b (Finset.mem_univ b)))
                  (heq ▸ (hSfin_mem a v).mp hv)) (fun h ↦ absurd (Finset.mem_univ a) h)]
          rw [Finset.sum_eq_single (f := fun v ↦ (Finsupp.single (w a) 1 : V →₀ ℕ) v) (w a)
            (fun v _ hva ↦ Finsupp.single_eq_of_ne hva)
            (fun h ↦ absurd hwa h), Finsupp.single_eq_same]
        · rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply]
            at hv
          by_contra hnot
          apply hv
          exact Finset.sum_eq_zero fun a _ ↦ Finsupp.single_eq_of_ne fun heq ↦ hnot <|
            Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
              (hSfin_mem a v).mpr (heq ▸ hw a (Finset.mem_univ a))⟩
      refine ⟨fun a ↦ ?_, fun v hv ↦ ?_⟩
      · simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        rw [Finset.sum_comm]
        simp [fun j ↦ (hf_prop j).1 a]
      · rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply] at hv
        by_contra hnot
        apply hv
        exact Finset.sum_eq_zero fun j _ ↦ by
          by_contra hj
          exact hnot ((hf_prop j).2 (Finsupp.mem_support_iff.mpr hj))
    have hsup_eq (t : ℕ) (ht : 1 ≤ t) :
        (minimalMonomialFinset (I ^ t)).sup (fun γ ↦ (revlexColonSet (I ^ t) γ).card) =
          U.card - d := by
      have hle_sup : (minimalMonomialFinset (I ^ t)).sup (fun γ ↦ (revlexColonSet (I ^ t) γ).card) ≤
          U.card - d := Finset.sup_le fun γ hγ ↦ by
        have hγm := mem_minimalMonomialFinset_iff.mp hγ
        refine (Finset.card_le_card (fun r hr ↦ Finset.mem_sdiff.mpr ⟨?_, ?_⟩)).trans_eq hUM_card
        · obtain ⟨b, _, hgb, hγ'⟩ := mem_revlexColonSet_iff.mp hr
          have hr_supp : r ∈ (γ - Finsupp.single b 1 + Finsupp.single r 1).support :=
            Finsupp.mem_support_iff.mpr (by simp)
          exact (hmin_props t hγ').2 hr_supp
        · intro hrM
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hrM
          obtain ⟨b, hmb, _, hγ'⟩ := mem_revlexColonSet_iff.mp hr
          have hb_not : b ∉ Sfin a := fun hbS ↦
            not_lt_of_ge (Finset.le_max' (Sfin a) b hbS) hmb
          have h1 := (hmin_props t hγ').1 a
          have h2 := (hmin_props t hγm).1 a
          have hadd : ∑ v ∈ Sfin a, (γ - Finsupp.single b 1 + Finsupp.single (m a) 1 : V →₀ ℕ) v =
              (∑ v ∈ Sfin a, γ v) + 1 := by
            have heq : ∀ v ∈ Sfin a,
                (γ - Finsupp.single b 1 + Finsupp.single (m a) 1 : V →₀ ℕ) v =
                  γ v + (Finsupp.single (m a) 1 : V →₀ ℕ) v := fun v hv ↦ by
              have hvb : v ≠ b := fun h ↦ hb_not (h ▸ hv)
              simp [hvb]
            rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib,
              Finset.sum_eq_single (f := fun v ↦ (Finsupp.single (m a) 1 : V →₀ ℕ) v) (m a)
                (fun v _ hva ↦ Finsupp.single_eq_of_ne hva)
                (fun h ↦ absurd (Finset.max'_mem _ _) h), Finsupp.single_eq_same]
          rw [h1, h2] at hadd; omega
      let α₀ : V →₀ ℕ := ∑ a : Fin d, Finsupp.single (m a) 1
      have hα₀_min : α₀ ∈ minimalMonomialExponents I := by
        refine ⟨mem_monomialUpperSet_iff.mpr ?_, fun β hβ hle ↦ ?_⟩
        · have hprod : (∏ a : Fin d, X (m a) : MvPolynomial V k) = monomial α₀ 1 := by
            dsimp only [α₀]
            induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp only [Finset.prod_empty, Finset.sum_empty, monomial_zero', C_1]
            | insert a s' ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X,
                monomial_mul_monomial, one_mul]
          rw [← hprod]
          refine Ideal.prod_mem_prod fun a _ ↦ ?_
          dsimp only [P]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨m a, hm_mem a, rfl⟩
        · obtain ⟨δ, hδ, hδα⟩ := exists_minimalMonomialExponents_le hβ
          have hdeg_α₀ : α₀.degree = d := by
            rw [map_sum]; simp [Finsupp.degree_single]
          have hdeg_δ : δ.degree = d := hdeg_I.2 δ hδ
          obtain ⟨η, hη⟩ := exists_add_of_le (hδα.trans hle)
          have hη0 : η = 0 := (Finsupp.degree_eq_zero_iff η).mp
            (by have := congrArg Finsupp.degree hη; rw [hdeg_α₀, map_add, hdeg_δ] at this; omega)
          rw [hη0, add_zero] at hη
          exact (hη ▸ hδα)
      let γ₀ : V →₀ ℕ := ∑ _j : Fin t, α₀
      have hγ₀_min : γ₀ ∈ minimalMonomialExponents (I ^ t) := by
        have hmem := hI.mem_minimalMonomialExponents_sum Finset.univ (fun _ : Fin t ↦ α₀)
          fun _ _ ↦ hα₀_min
        rw [Finset.card_univ, Fintype.card_fin] at hmem
        exact hmem
      have hge_sup : U.card - d ≤ (revlexColonSet (I ^ t) γ₀).card := by
        rw [← hUM_card]
        refine Finset.card_le_card fun r hr ↦ ?_
        obtain ⟨hrU, hrM⟩ := Finset.mem_sdiff.mp hr
        obtain ⟨a, _, hrS⟩ := Finset.mem_biUnion.mp hrU
        have hrm : r ≠ m a := fun heq ↦ hrM (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq.symm⟩)
        have hlt : r < m a := lt_of_le_of_ne (Finset.le_max' (Sfin a) r hrS) hrm
        have hα₀_m : α₀ (m a) = 1 := by
          simp only [α₀, Finsupp.coe_finsetSum, Finset.sum_apply]
          rw [Finset.sum_eq_single a (fun b _ hba ↦ Finsupp.single_eq_of_ne
            fun h ↦ hba (hm_inj h.symm)) (fun h ↦ absurd (Finset.mem_univ a) h),
            Finsupp.single_eq_same]
        have hγ₀_m : 1 ≤ γ₀ (m a) := by
          dsimp only [γ₀]
          rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, hα₀_m, mul_one]
          exact ht
        let α₁ : V →₀ ℕ := α₀ - Finsupp.single (m a) 1 + Finsupp.single r 1
        have hα₁_min : α₁ ∈ minimalMonomialExponents I := by
          have hα₁_eq : α₁ = ∑ b : Fin d, Finsupp.single (if b = a then r else m b) 1 := by
            have h1 : α₀ - Finsupp.single (m a) 1 = ∑ b ∈ Finset.univ.erase a,
                Finsupp.single (m b) 1 := by
              ext v
              have hsum := congrFun (congrArg DFunLike.coe
                (Finset.add_sum_erase Finset.univ (fun b ↦ Finsupp.single (m b) 1)
                  (Finset.mem_univ a))) v
              dsimp only [α₀]
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.coe_finsetSum,
                Finset.sum_apply] at hsum ⊢
              omega
            rw [show α₁ = (α₀ - Finsupp.single (m a) 1) + Finsupp.single r 1 from rfl, h1]
            rw [← Finset.add_sum_erase Finset.univ
              (fun b ↦ Finsupp.single (if b = a then r else m b) 1)
              (Finset.mem_univ a)]
            simp only [ite_true]
            rw [add_comm]
            congr 1
            exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]
          refine ⟨mem_monomialUpperSet_iff.mpr ?_, fun β hβ hle ↦ ?_⟩
          · have hprod : (∏ b : Fin d, X (if b = a then r else m b) : MvPolynomial V k) =
                monomial α₁ 1 := by
              rw [hα₁_eq]
              induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
              | empty => simp only [Finset.prod_empty, Finset.sum_empty, monomial_zero', C_1]
              | insert b s' hb ih =>
                rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, X,
                  monomial_mul_monomial, one_mul]
            rw [← hprod]
            refine Ideal.prod_mem_prod fun b _ ↦ ?_
            dsimp only [P]; rw [coordVarIdeal_def]; refine Ideal.subset_span ⟨_, ?_, rfl⟩
            split_ifs with hba
            · exact hba ▸ (hSfin_mem a r).mp hrS
            · exact hm_mem b
          · obtain ⟨δ, hδ, hδα⟩ := exists_minimalMonomialExponents_le hβ
            have hdeg_α₁ : α₁.degree = d := by rw [hα₁_eq, map_sum]; simp [Finsupp.degree_single]
            have hdeg_δ : δ.degree = d := hdeg_I.2 δ hδ
            obtain ⟨η, hη⟩ := exists_add_of_le (hδα.trans hle)
            have hη0 : η = 0 := (Finsupp.degree_eq_zero_iff η).mp
              (by have := congrArg Finsupp.degree hη; rw [hdeg_α₁, map_add, hdeg_δ] at this; omega)
            rw [hη0, add_zero] at hη
            exact (hη ▸ hδα)
        let j₀ : Fin t := ⟨0, ht⟩
        let g : Fin t → V →₀ ℕ := fun j ↦ if j = j₀ then α₁ else α₀
        have hsum_g := hI.mem_minimalMonomialExponents_sum Finset.univ g fun j _ ↦ by
          by_cases hj : j = j₀ <;> simp [g, hj, hα₁_min, hα₀_min]
        rw [Finset.card_univ, Fintype.card_fin] at hsum_g
        have hstep_γ₀ : γ₀ - Finsupp.single (m a) 1 + Finsupp.single r 1 = ∑ j : Fin t, g j := by
          have h1 : γ₀ = α₀ + ∑ _j ∈ Finset.univ.erase j₀, α₀ :=
            (Finset.add_sum_erase Finset.univ (fun _ : Fin t ↦ α₀) (Finset.mem_univ j₀)).symm
          have h2 : ∑ j : Fin t, g j = α₁ + ∑ _j ∈ Finset.univ.erase j₀, α₀ := by
            rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₀)]
            have hg0 : g j₀ = α₁ := by simp [g]
            have hgr : ∑ j ∈ Finset.univ.erase j₀, g j = ∑ _j ∈ Finset.univ.erase j₀, α₀ :=
              Finset.sum_congr rfl fun j hj ↦ by simp [g, (Finset.mem_erase.mp hj).1]
            rw [hg0, hgr]
          rw [h1, h2]
          ext v
          have hle_v := Finsupp.single_le_iff.mpr (by omega : 1 ≤ α₀ (m a)) v
          simp only [α₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hle_v ⊢
          omega
        exact mem_revlexColonSet_iff.mpr ⟨m a, hlt, hγ₀_m, hstep_γ₀ ▸ hsum_g⟩
      exact le_antisymm hle_sup (hge_sup.trans
        (Finset.le_sup (f := fun γ ↦ (revlexColonSet (I ^ t) γ).card)
        (mem_minimalMonomialFinset_iff.mpr hγ₀_min)))
    refine (MvPolynomial.depthStabilityIndex_eq_one_iff hI.exists_depthStability).mpr fun t ht ↦ ?_
    have hdep (m : ℕ) (hm : 1 ≤ m) :
        (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ m)) =
          ((Fintype.card V - (U.card - d) - 1 : ℕ) : ℕ∞) := by
      rw [(hI.pow m).depth_idealOfVars_quotient_eq_of_revlexColonSet
        (pow_ne_bot_of_ne_bot hI_ne_bot m) (pow_ne_top_of_ne_top hI_ne_top hm), hsup_eq m hm]
    have hdep1 := hdep 1 le_rfl
    rw [pow_one] at hdep1
    exact (hdep t ht).trans hdep1.symm

/-- **Converse of Product Characterization (Associated Primes)**: any product of coordinate
variable prime ideals over pairwise disjoint nonempty sets has `assStabilityIndex = 1`. -/
theorem assStabilityIndex_prod_coordVarIdeal_eq_one {V : Type v} {k : Type u} [Field k] [Finite V]
    {d : ℕ} (S : Fin d → Set V) (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b))
    (hne : ∀ a : Fin d, (S a).Nonempty) :
    assStabilityIndex (∏ a : Fin d, coordVarIdeal k (S a)) = 1 := by
  let I : Ideal (MvPolynomial V k) := ∏ a : Fin d, coordVarIdeal k (S a)
  have hI : IsPolymatroidalIdeal I := isPolymatroidalIdeal_finset_prod_coordVarIdeal S Finset.univ
  refine (MvPolynomial.assStabilityIndex_eq_one_iff hI.exists_assStability).mpr fun t ht ↦ ?_
  by_cases hd0 : d = 0
  · subst hd0
    have htop : I = ⊤ := by simp [I, Ideal.one_eq_top]
    change (I ^ t).associatedPrimes = I.associatedPrimes
    rw [htop, Ideal.top_pow]
  · have hass (m : ℕ) (hm : 1 ≤ m) :
        (I ^ m).associatedPrimes = Set.range fun a : Fin d ↦ coordVarIdeal k (S a) := by
      have hdec := isMinimalPrimaryDecomposition_prod_coordVarIdeal_pow (k := k) S hdisj hne hm
      change (I ^ m).associatedPrimes = _
      dsimp only [I]
      rw [← Finset.prod_pow, ← Ideal.image_radical_eq_associatedPrimes_ideal hdec]
      ext P
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_range]
      constructor
      · rintro ⟨Q, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (isPPrimary_coordVarIdeal_pow (R := k) (S a) hm).radical_eq.symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨coordVarIdeal k (S a) ^ m, ⟨a, rfl⟩,
          (isPPrimary_coordVarIdeal_pow (R := k) (S a) hm).radical_eq⟩
    simpa only [pow_one] using (hass t ht).trans (hass 1 le_rfl).symm

/-- **Product Characterization of Depth Stability `= 1`**: a nonzero matroidal ideal `I`
with `depthStabilityIndex I = 1` factors as a product of coordinate variable prime ideals over
pairwise disjoint nonempty variable sets. -/
theorem IsMatroidalIdeal.eq_prod_coordVarIdeal_of_depthStabilityIndex_eq_one
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMatroidalIdeal I) (hne_bot : I ≠ ⊥)
    (hdst : depthStabilityIndex I = 1) :
    ∃ (d : ℕ) (S : Fin d → Set V),
      IsGeneratedInSingleDegree I d ∧
      Pairwise (fun a b ↦ Disjoint (S a) (S b)) ∧ (∀ a : Fin d, (S a).Nonempty) ∧
      I = ∏ a : Fin d, coordVarIdeal k (S a) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨d, hd⟩ := hI.isPolymatroidalIdeal.exists_isGeneratedInSingleDegree
  let U₀ : Set V := {v : V | ∀ α ∈ minimalMonomialExponents I, α v = 1}
  let S₀ : Set V := idealVarSupport I \ U₀
  have hcompl : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ S₀,
      α v = if v ∈ U₀ then 1 else 0 := fun α hα v hv ↦ by
    by_cases hvU : v ∈ U₀
    · simp [hvU, hvU α hα]
    · have hv_supp : v ∉ idealVarSupport I := fun hs ↦ hv ⟨hs, hvU⟩
      simp [hvU, Finsupp.notMem_support_iff.mp fun h ↦
        hv_supp (mem_idealVarSupport_iff.mpr ⟨α, hα, h⟩)]
  by_cases hS₀ : S₀ = ∅
  · let U₀fin : Finset V := Finset.univ.filter (· ∈ U₀)
    have hU₀_mem (v : V) : v ∈ U₀fin ↔ v ∈ U₀ := by simp [U₀fin]
    let e := (Finset.equivFin U₀fin).symm
    let S : Fin U₀fin.card → Set V := fun a ↦ {(e a).1}
    have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hne ↦
      Set.disjoint_singleton.mpr fun h ↦ hne (e.injective (Subtype.ext h))
    have hdeg_U₀ : U₀fin.card = d := by
      obtain ⟨α₀, hα₀⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hne_bot
      have hsupp : α₀.support = U₀fin := by
        ext v
        simp only [Finsupp.mem_support_iff, hU₀_mem]
        refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv α₀ hα₀]; omega⟩
        have hv_supp : v ∈ idealVarSupport I :=
          mem_idealVarSupport_iff.mpr ⟨α₀, hα₀, Finsupp.mem_support_iff.mpr hv⟩
        by_contra hnot
        have : v ∈ S₀ := ⟨hv_supp, hnot⟩
        rw [hS₀] at this
        exact this
      rw [← hsupp, ← hd.2 α₀ hα₀, Finsupp.degree_apply, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun v hv ↦ by
        rw [hsupp, hU₀_mem] at hv; exact (hv α₀ hα₀).symm
    have hI_eq : I = ∏ a : Fin U₀fin.card, coordVarIdeal k (S a) := by
      have hpow_eq : (∏ a : Fin U₀fin.card, coordVarIdeal k (S a)) =
          ∏ a : Fin U₀fin.card, (coordVarIdeal k (S a)) ^ 1 :=
        Finset.prod_congr rfl fun a _ ↦ (pow_one _).symm
      have hmon : IsMonomialIdeal (∏ a : Fin U₀fin.card, coordVarIdeal k (S a)) := by
        rw [hpow_eq, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
        simp only [Finset.mem_univ, iInf_pos, pow_one]
        exact isMonomialIdeal_iInf fun a ↦ isMonomialIdeal_coordVarIdeal k (S a)
      refine Ideal.ext fun f ↦ ?_
      have hmem_mon (γ : V →₀ ℕ) :
          monomial γ (1 : k) ∈ I ↔
            monomial γ (1 : k) ∈ ∏ a : Fin U₀fin.card, coordVarIdeal k (S a) := by
        rw [hpow_eq, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
        simp only [Finset.mem_univ, iInf_pos, pow_one, Ideal.mem_iInf,
          mem_coordVarIdeal_monomial_one_iff]
        constructor
        · intro hγ a
          obtain ⟨α, hα, hαγ⟩ :=
            exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hγ)
          have h1 : α (e a).1 = 1 := ((hU₀_mem _).mp (e a).2) α hα
          exact ⟨(e a).1, rfl, by have := hαγ (e a).1; omega⟩
        · intro hall
          obtain ⟨α₀, hα₀⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hne_bot
          refine monomial_one_mem_of_le (fun v ↦ ?_) hα₀.prop
          by_cases hvU : v ∈ U₀
          · have hv_fin : v ∈ U₀fin := (hU₀_mem v).mpr hvU
            obtain ⟨w, hw, hw1⟩ := hall (Finset.equivFin U₀fin ⟨v, hv_fin⟩)
            simp only [S, e, Set.mem_singleton_iff, Equiv.symm_apply_apply] at hw
            rw [hvU α₀ hα₀, ← hw]; exact hw1
          · have hv_not : v ∉ S₀ := by rw [hS₀]; exact Set.notMem_empty v
            have h0 := hcompl α₀ hα₀ v hv_not
            simp only [hvU, ite_false] at h0
            omega
      rw [hI.isPolymatroidalIdeal.isMonomialIdeal.mem_iff, hmon.mem_iff]
      exact ⟨fun h γ hγ ↦ (hmem_mon γ).mp (h γ hγ), fun h γ hγ ↦ (hmem_mon γ).mpr (h γ hγ)⟩
    exact ⟨U₀fin.card, S, hdeg_U₀ ▸ hd, hdisj, fun a ↦ ⟨(e a).1, rfl⟩, hI_eq⟩
  · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hS₀
    let J := MvPolynomial.monomialLocalization I S₀
    have hJ : IsMatroidalIdeal J := hI.monomialLocalization S₀
    have hminJ :=
      hI.isPolymatroidalIdeal.minimalMonomialExponents_monomialLocalization_of_const_compl
      hne_bot S₀ hcompl
    let U₀fin : Finset V := Finset.univ.filter (· ∈ U₀)
    have hU₀_mem (v : V) : v ∈ U₀fin ↔ v ∈ U₀ := by simp [U₀fin]
    have hdeg_rel : ∀ α ∈ minimalMonomialExponents I,
        (α.subtypeDomain (· ∈ S₀)).degree + U₀fin.card = d := fun α hα ↦ by
      have h1 : (α.subtypeDomain (· ∈ S₀)).degree = ∑ v ∈ Finset.univ with v ∈ S₀, α v := by
        rw [Finsupp.degree_eq_sum]
        refine Finset.sum_nbij (fun x : ↥S₀ ↦ x.1)
          (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have h2 : ∑ v ∈ Finset.univ with v ∉ S₀, α v = U₀fin.card := by
        calc ∑ v ∈ Finset.univ with v ∉ S₀, α v
            = ∑ v ∈ Finset.univ with v ∉ S₀, (if v ∈ U₀ then 1 else 0) :=
              Finset.sum_congr rfl fun v hv ↦ hcompl α hα v (Finset.mem_filter.mp hv).2
          _ = ∑ v ∈ Finset.univ, if v ∈ U₀ then 1 else 0 := by
              rw [← Finset.sum_filter_add_sum_filter_not (p := (· ∉ S₀)) Finset.univ]
              have h0 : ∑ v ∈ Finset.univ with ¬(v ∉ S₀), (if v ∈ U₀ then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun v hv ↦ by
                  have hvS : v ∈ S₀ := by simpa using (Finset.mem_filter.mp hv).2
                  simp [hvS.2]
              omega
          _ = U₀fin.card := by simp [U₀fin]
      rw [h1, ← h2, Finset.sum_filter_add_sum_filter_not, ← Finsupp.degree_eq_sum, hd.2 α hα]
    let dJ : ℕ := d - U₀fin.card
    have hdJ_pos : 1 ≤ dJ := by
      obtain ⟨αu, hαu, hαu_mem⟩ := mem_idealVarSupport_iff.mp hu₀.1
      have hαu_val : αu u₀ = 1 :=
        le_antisymm (hI.le_one_of_mem_minimalMonomialExponents hαu u₀)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hαu_mem))
      have hpos : 1 ≤ (αu.subtypeDomain (· ∈ S₀)).degree := by
        rw [Finsupp.degree_eq_sum]
        exact (show 1 ≤ αu.subtypeDomain (· ∈ S₀) ⟨u₀, hu₀⟩ by simpa using hαu_val.ge).trans
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨u₀, hu₀⟩ : ↥S₀)))
      have := hdeg_rel αu hαu; omega
    have hJ_deg : IsGeneratedInSingleDegree J dJ := by
      refine ⟨hJ.isPolymatroidalIdeal.isMonomialIdeal, fun β hβ ↦ ?_⟩
      rw [hminJ] at hβ; obtain ⟨α, hα, rfl⟩ := hβ
      dsimp only; have := hdeg_rel α hα; omega
    have hJ_ne_bot : J ≠ ⊥ := by
      obtain ⟨α₀, hα₀⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hne_bot
      intro hbot
      have hmem : monomial (α₀.subtypeDomain (· ∈ S₀)) (1 : k) ∈ J := by
        dsimp only [J]
        rw [← monomialLocMap_monomial α₀ (1 : k), monomialLocalization_def]
        exact Ideal.mem_map_of_mem _ hα₀.prop
      rw [hbot, Ideal.mem_bot, monomial_eq_zero] at hmem
      exact one_ne_zero hmem
    have hJ_ne_top : J ≠ ⊤ := by
      obtain ⟨β, hβ⟩ := hJ.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hJ_ne_bot
      exact ne_top_of_exists_minExp_ne_zero hβ fun h0 ↦ by
        have := hJ_deg.2 β hβ; rw [h0, map_zero] at this; omega
    have hJ_full : IsFullSupported J := (isFullSupported_iff _).mpr fun u ↦ by
      obtain ⟨α, hα, hαu⟩ := mem_idealVarSupport_iff.mp u.2.1
      exact mem_idealVarSupport_iff.mpr ⟨α.subtypeDomain (· ∈ S₀), hminJ ▸ ⟨α, hα, rfl⟩,
        Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hαu)⟩
    have hJ_gcd : IsGcdFree J := (isGcdFree_iff J).mpr ⟨hJ_ne_bot, fun u ↦ by
      have hu_not : ¬ ∀ α ∈ minimalMonomialExponents I, α u.1 = 1 := u.2.2
      push Not at hu_not
      obtain ⟨α, hα, hαne⟩ := hu_not
      have hle1 := hI.le_one_of_mem_minimalMonomialExponents hα u.1
      exact ⟨α.subtypeDomain (· ∈ S₀), hminJ ▸ ⟨α, hα, rfl⟩, by simp; omega⟩⟩
    have hJ_dst : depthStabilityIndex J = 1 :=
      (hI.isPolymatroidalIdeal.depthStabilityIndex_monomialLocalization_of_const_compl hne_bot
        S₀ hJ_ne_top hcompl).trans hdst
    let _ : Nonempty ↥S₀ := ⟨⟨u₀, hu₀⟩⟩
    let _ : Fintype ↥S₀ := Fintype.ofFinite ↥S₀
    let _ : Fintype (linearRelationGraph J).ConnectedComponent := Fintype.ofFinite _
    have hunivJ := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal
      hJ.isPolymatroidalIdeal hJ_full hJ_gcd
    have hccJ : Fintype.card (linearRelationGraph J).ConnectedComponent = dJ := by
      rw [← Nat.card_eq_fintype_card,
        ← linearRelationComponentCount_eq_card_connectedComponent hunivJ]
      exact (hJ.depthStabilityIndex_eq_one_iff hJ_full hJ_gcd hJ_ne_top hJ_deg).mp hJ_dst
    have hJ_prod := hJ.eq_prod_coordVarIdeal_of_card_connectedComponent_eq
      hJ_full hJ_ne_bot hJ_deg hccJ
    let eU := (Finset.equivFin U₀fin).symm
    let eC := ((Fintype.equivFin (linearRelationGraph J).ConnectedComponent).trans
      (finCongr hccJ)).symm
    let S : Fin (U₀fin.card + dJ) → Set V := Fin.addCases
      (fun a ↦ {(eU a).1})
      (fun b ↦ Subtype.val '' {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = eC b})
    have hsplit (x : Fin (U₀fin.card + dJ)) :
        (∃ i, x = Fin.castAdd dJ i) ∨ (∃ j, x = Fin.natAdd U₀fin.card j) := by
      by_cases hx : x.1 < U₀fin.card
      · exact Or.inl ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨x.1 - U₀fin.card, by omega⟩, Fin.ext (by simp; omega)⟩
    have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hab ↦ by
      rcases hsplit a with ⟨a₁, rfl⟩ | ⟨a₂, rfl⟩ <;>
        rcases hsplit b with ⟨b₁, rfl⟩ | ⟨b₂, rfl⟩ <;>
        simp only [S, Fin.addCases_left, Fin.addCases_right]
      · exact Set.disjoint_singleton.mpr fun h ↦
          hab (congrArg (Fin.castAdd dJ) (eU.injective (Subtype.ext h)))
      · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        obtain ⟨u, _, rfl⟩ := hv₂
        rw [Set.mem_singleton_iff] at hv₁
        exact u.2.2 (hv₁ ▸ (hU₀_mem _).mp (eU a₁).2)
      · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        obtain ⟨u, _, rfl⟩ := hv₁
        rw [Set.mem_singleton_iff] at hv₂
        exact u.2.2 (hv₂ ▸ (hU₀_mem _).mp (eU b₁).2)
      · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        obtain ⟨u₁, hu₁, rfl⟩ := hv₁
        obtain ⟨u₂, hu₂, h2⟩ := hv₂
        have hu : u₁ = u₂ := Subtype.ext h2.symm
        subst hu
        exact hab (congrArg (Fin.natAdd U₀fin.card) (eC.injective (hu₁.symm.trans hu₂)))
    have hS_ne : ∀ a : Fin (U₀fin.card + dJ), (S a).Nonempty := fun a ↦ by
      rcases hsplit a with ⟨a₁, rfl⟩ | ⟨a₂, rfl⟩ <;>
        simp only [S, Fin.addCases_left, Fin.addCases_right]
      · exact ⟨(eU a₁).1, rfl⟩
      · obtain ⟨u, hu⟩ := (eC a₂).exists_rep; exact ⟨u.1, u, hu, rfl⟩
    have hdeg_sum : U₀fin.card + dJ = d := by
      obtain ⟨α₀, hα₀⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hne_bot
      have := hdeg_rel α₀ hα₀; omega
    have hI_eq : I = ∏ a : Fin (U₀fin.card + dJ), coordVarIdeal k (S a) := by
      have hpow_eq : (∏ a : Fin (U₀fin.card + dJ), coordVarIdeal k (S a)) =
          ∏ a : Fin (U₀fin.card + dJ), (coordVarIdeal k (S a)) ^ 1 :=
        Finset.prod_congr rfl fun a _ ↦ (pow_one _).symm
      have hmon : IsMonomialIdeal (∏ a : Fin (U₀fin.card + dJ), coordVarIdeal k (S a)) := by
        rw [hpow_eq, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
        simp only [Finset.mem_univ, iInf_pos, pow_one]
        exact isMonomialIdeal_iInf fun a ↦ isMonomialIdeal_coordVarIdeal k (S a)
      refine Ideal.ext fun f ↦ ?_
      have hmem_mon (γ : V →₀ ℕ) :
          monomial γ (1 : k) ∈ I ↔
            monomial γ (1 : k) ∈ ∏ a : Fin (U₀fin.card + dJ), coordVarIdeal k (S a) := by
        rw [hpow_eq, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
        simp only [Finset.mem_univ, iInf_pos, pow_one, Ideal.mem_iInf, Fin.forall_fin_add]
        have hJ_iInf : J = ⨅ b : Fin dJ,
            coordVarIdeal k {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = eC b} := by
          conv_lhs => rw [hJ_prod]
          have hdisjC : Pairwise fun C₁ C₂ : (linearRelationGraph J).ConnectedComponent ↦
              Disjoint {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = C₁}
                {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = C₂} :=
            fun _ _ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (hu₁.symm.trans hu₂)
          have hpowC : (∏ C, coordVarIdeal k
                {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = C}) =
              ∏ C, (coordVarIdeal k
                {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = C}) ^ 1 :=
            Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm
          rw [hpowC, prod_coordVarIdeal_pow_eq_iInf _ hdisjC Finset.univ 1]
          simp only [Finset.mem_univ, iInf_pos, pow_one]
          exact le_antisymm (le_iInf fun b ↦ iInf_le _ (eC b))
            (le_iInf fun C ↦ by simpa using iInf_le (fun b ↦ coordVarIdeal k
              {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = eC b}) (eC.symm C))
        have hiff_b (b : Fin dJ) :
            monomial γ (1 : k) ∈ coordVarIdeal k
              (Subtype.val '' {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = eC b}) ↔
            monomial (γ.subtypeDomain (· ∈ S₀)) (1 : k) ∈
              coordVarIdeal k
                {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = eC b} := by
          rw [mem_coordVarIdeal_monomial_one_iff, mem_coordVarIdeal_monomial_one_iff]
          constructor
          · rintro ⟨v, ⟨u, hu, rfl⟩, hv1⟩
            exact ⟨u, hu, hv1⟩
          · rintro ⟨u, hu, hu1⟩
            refine ⟨u.1, ⟨u, hu, rfl⟩, ?_⟩
            simpa using hu1
        have hJ_iff :
            (∀ b : Fin dJ, monomial (γ.subtypeDomain (· ∈ S₀)) (1 : k) ∈
              coordVarIdeal k
                {u : ↥S₀ | (linearRelationGraph J).connectedComponentMk u = eC b}) ↔
            monomial (γ.subtypeDomain (· ∈ S₀)) (1 : k) ∈ J := by
          rw [← Ideal.mem_iInf, ← hJ_iInf]
        simp only [S, Fin.addCases_left, Fin.addCases_right, hiff_b]
        rw [hJ_iff]
        constructor
        · intro hγ
          obtain ⟨α, hα, hαγ⟩ :=
            exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hγ)
          refine ⟨fun a ↦ (mem_coordVarIdeal_monomial_one_iff _ _).mpr
            ⟨(eU a).1, rfl, by
              have := hαγ (eU a).1; rw [((hU₀_mem _).mp (eU a).2) α hα] at this
              exact this⟩,
            ?_⟩
          have hloc : monomial (α.subtypeDomain (· ∈ S₀)) (1 : k) ∈ J := by
            dsimp only [J]
            rw [← monomialLocMap_monomial α (1 : k), monomialLocalization_def]
            exact Ideal.mem_map_of_mem _ hα.prop
          exact monomial_one_mem_of_le (fun u ↦ hαγ u.1) hloc
        · rintro ⟨hU, hJ_mem⟩
          obtain ⟨α, hα, hαγ⟩ := (monomial_mem_monomialLocalization_iff
            hI.isPolymatroidalIdeal.isMonomialIdeal S₀ _).mp hJ_mem
          refine monomial_one_mem_of_le (fun v ↦ ?_) hα.prop
          by_cases hvS : v ∈ S₀
          · exact hαγ ⟨v, hvS⟩
          · by_cases hvU : v ∈ U₀
            · obtain ⟨w, hw, hw1⟩ := (mem_coordVarIdeal_monomial_one_iff _ _).mp
                (hU (Finset.equivFin U₀fin ⟨v, (hU₀_mem v).mpr hvU⟩))
              simp only [eU, Set.mem_singleton_iff, Equiv.symm_apply_apply] at hw
              rw [hvU α hα, ← hw]; exact hw1
            · have h0 := hcompl α hα v hvS
              simp only [hvU, ite_false] at h0; omega
      rw [hI.isPolymatroidalIdeal.isMonomialIdeal.mem_iff, hmon.mem_iff]
      exact ⟨fun h γ hγ ↦ (hmem_mon γ).mp (h γ hγ), fun h γ hγ ↦ (hmem_mon γ).mpr (h γ hγ)⟩
    exact ⟨U₀fin.card + dJ, S, hdeg_sum ▸ hd, hdisj, hS_ne, hI_eq⟩

/-- **Product Characterization Equivalence (`[HV 1.1]`)**: for any matroidal ideal `I` over a
field `k` and finite variable set `V`, `assStabilityIndex I = 1 ↔ depthStabilityIndex I = 1`. -/
theorem IsMatroidalIdeal.assStabilityIndex_eq_one_iff_depthStabilityIndex_eq_one
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMatroidalIdeal I) :
    assStabilityIndex I = 1 ↔ depthStabilityIndex I = 1 := by
  classical
  by_cases hbot : I = ⊥
  · subst hbot; simp [assStabilityIndex_bot, depthStabilityIndex_bot]
  · by_cases htop : I = ⊤
    · subst htop; simp [assStabilityIndex_top, depthStabilityIndex_top]
    · constructor
      · intro hass
        let U₀ : Set V := {v : V | ∀ α ∈ minimalMonomialExponents I, α v = 1}
        let S₀ : Set V := idealVarSupport I \ U₀
        have hcompl : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ S₀,
            α v = if v ∈ U₀ then 1 else 0 := fun α hα v hv ↦ by
          by_cases hvU : v ∈ U₀
          · simp [hvU, hvU α hα]
          · simp [hvU, Finsupp.notMem_support_iff.mp fun h ↦
              hv ⟨mem_idealVarSupport_iff.mpr ⟨α, hα, h⟩, hvU⟩]
        by_cases hS₀ : S₀ = ∅
        · let _ : Fintype V := Fintype.ofFinite V
          let U₀fin : Finset V := Finset.univ.filter (· ∈ U₀)
          have hU₀_mem (v : V) : v ∈ U₀fin ↔ v ∈ U₀ := by simp [U₀fin]
          let e := (Finset.equivFin U₀fin).symm
          let S : Fin U₀fin.card → Set V := fun a ↦ {(e a).1}
          have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hne ↦
            Set.disjoint_singleton.mpr fun h ↦ hne (e.injective (Subtype.ext h))
          have hI_eq : I = ∏ a : Fin U₀fin.card, coordVarIdeal k (S a) := by
            have hpow_eq : (∏ a : Fin U₀fin.card, coordVarIdeal k (S a)) =
                ∏ a : Fin U₀fin.card, (coordVarIdeal k (S a)) ^ 1 :=
              Finset.prod_congr rfl fun a _ ↦ (pow_one _).symm
            have hmon : IsMonomialIdeal (∏ a : Fin U₀fin.card, coordVarIdeal k (S a)) := by
              rw [hpow_eq, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
              simp only [Finset.mem_univ, iInf_pos, pow_one]
              exact isMonomialIdeal_iInf fun a ↦ isMonomialIdeal_coordVarIdeal k (S a)
            refine Ideal.ext fun f ↦ ?_
            have hmem (γ : V →₀ ℕ) :
                monomial γ (1 : k) ∈ I ↔
                  monomial γ (1 : k) ∈ ∏ a : Fin U₀fin.card, coordVarIdeal k (S a) := by
              rw [hpow_eq, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
              simp only [Finset.mem_univ, iInf_pos, pow_one, Ideal.mem_iInf,
                mem_coordVarIdeal_monomial_one_iff]
              constructor
              · intro hγ a
                obtain ⟨α, hα, hαγ⟩ :=
                  exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hγ)
                exact ⟨(e a).1, rfl, by
                  have := hαγ (e a).1; rw [((hU₀_mem _).mp (e a).2) α hα] at this; exact this⟩
              · intro hall
                obtain ⟨α₀, hα₀⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hbot
                refine monomial_one_mem_of_le (fun v ↦ ?_) hα₀.prop
                by_cases hvU : v ∈ U₀
                · obtain ⟨w, hw, hw1⟩ := hall (Finset.equivFin U₀fin ⟨v, (hU₀_mem v).mpr hvU⟩)
                  simp only [S, e, Set.mem_singleton_iff, Equiv.symm_apply_apply] at hw
                  rw [hvU α₀ hα₀, ← hw]; exact hw1
                · have hv_not : v ∉ S₀ := by rw [hS₀]; exact Set.notMem_empty v
                  have h0 := hcompl α₀ hα₀ v hv_not
                  simp only [hvU, ite_false] at h0; omega
            rw [hI.isPolymatroidalIdeal.isMonomialIdeal.mem_iff, hmon.mem_iff]
            exact ⟨fun h γ hγ ↦ (hmem γ).mp (h γ hγ), fun h γ hγ ↦ (hmem γ).mpr (h γ hγ)⟩
          rw [hI_eq]
          exact depthStabilityIndex_prod_coordVarIdeal_eq_one S hdisj fun a ↦ ⟨(e a).1, rfl⟩
        · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hS₀
          let _ : Nonempty ↥S₀ := ⟨⟨u₀, hu₀⟩⟩
          let _ : Fintype ↥S₀ := Fintype.ofFinite ↥S₀
          let J := MvPolynomial.monomialLocalization I S₀
          have hJ : IsMatroidalIdeal J := hI.monomialLocalization S₀
          have hIp := hI.isPolymatroidalIdeal
          have hminJ :=
            hIp.minimalMonomialExponents_monomialLocalization_of_const_compl hbot S₀ hcompl
          have hJ_ne_bot : J ≠ ⊥ := by
            obtain ⟨α₀, hα₀⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hbot
            intro hJb
            have hmem : monomial (α₀.subtypeDomain (· ∈ S₀)) (1 : k) ∈ J := by
              dsimp only [J]
              rw [← monomialLocMap_monomial α₀ (1 : k), monomialLocalization_def]
              exact Ideal.mem_map_of_mem _ hα₀.prop
            rw [hJb, Ideal.mem_bot, monomial_eq_zero] at hmem; exact one_ne_zero hmem
          obtain ⟨dJ, hdJ⟩ := hJ.isPolymatroidalIdeal.exists_isGeneratedInSingleDegree
          have hJ_ne_top : J ≠ ⊤ := by
            obtain ⟨αu, hαu, hαu_mem⟩ := mem_idealVarSupport_iff.mp hu₀.1
            have hpos : 0 < (αu.subtypeDomain (· ∈ S₀)).degree := by
              rw [Finsupp.degree_eq_sum]
              exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                ⟨⟨u₀, hu₀⟩, Finset.mem_univ _, Nat.pos_of_ne_zero
                  (by simpa using Finsupp.mem_support_iff.mp hαu_mem)⟩
            have hmemJ : αu.subtypeDomain (· ∈ S₀) ∈ minimalMonomialExponents J :=
              hminJ ▸ ⟨αu, hαu, rfl⟩
            exact ne_top_of_exists_minExp_ne_zero hmemJ fun h0 ↦ by
              rw [h0, map_zero] at hpos; exact Nat.lt_irrefl 0 hpos
          have hJ_full : IsFullSupported J := (isFullSupported_iff _).mpr fun u ↦ by
            obtain ⟨α, hα, hαu⟩ := mem_idealVarSupport_iff.mp u.2.1
            exact mem_idealVarSupport_iff.mpr ⟨α.subtypeDomain (· ∈ S₀), hminJ ▸ ⟨α, hα, rfl⟩,
              Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hαu)⟩
          have hJ_gcd : IsGcdFree J := (isGcdFree_iff J).mpr ⟨hJ_ne_bot, fun u ↦ by
            have hu_not : ¬ ∀ α ∈ minimalMonomialExponents I, α u.1 = 1 := u.2.2
            push Not at hu_not
            obtain ⟨α, hα, hαne⟩ := hu_not
            have hle1 := hI.le_one_of_mem_minimalMonomialExponents hα u.1
            exact ⟨α.subtypeDomain (· ∈ S₀), hminJ ▸ ⟨α, hα, rfl⟩, by simp; omega⟩⟩
          have hJ_ass1 : assStabilityIndex J = 1 := le_antisymm
            ((hI.isPolymatroidalIdeal.isMonomialIdeal.assStabilityIndex_monomialLocalization_le
              hI.isPolymatroidalIdeal.exists_assStability S₀).trans_eq hass)
            (one_le_assStabilityIndex_of_exists hJ.isPolymatroidalIdeal.exists_assStability)
          have hJ_dst1 : depthStabilityIndex J = 1 :=
            (hJ.depthStabilityIndex_eq_one_iff hJ_full hJ_gcd hJ_ne_top hdJ).mpr
              ((hJ.assStabilityIndex_eq_one_iff hJ_full hJ_gcd hJ_ne_top hdJ).mp hJ_ass1)
          exact (hIp.depthStabilityIndex_monomialLocalization_of_const_compl
            hbot S₀ hJ_ne_top hcompl).symm.trans hJ_dst1
      · intro hdst
        obtain ⟨d, S, _, hdisj, hne, hI_eq⟩ :=
          hI.eq_prod_coordVarIdeal_of_depthStabilityIndex_eq_one hbot hdst
        rw [hI_eq]
        exact assStabilityIndex_prod_coordVarIdeal_eq_one S hdisj hne

end ProductStability

end MvPolynomial
