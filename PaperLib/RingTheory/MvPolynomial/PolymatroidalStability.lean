module

public import PaperLib.RingTheory.MvPolynomial.MonomialStability
public import PaperLib.RingTheory.MvPolynomial.PolymatroidalQuotients

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Persistence, Support Reduction, and Connectedness Criteria for Polymatroidal Ideals

Over a field `k` and finite variable set `V`, this module proves associated-prime persistence and
stabilization (`assStabilityIndex`, `depthStabilityIndex`) for polymatroidal ideals, reduces both
stability indices to `idealVarSupport I`, and establishes the Herzog–Qureshi connectedness
characterization for `idealOfVars V k ∈ stableAssociatedPrimes I`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Support, power exponents, and trivial-ideal stability API:
  `MvPolynomial.mem_coordVarIdeal_monomial_one_iff`,
  `MvPolynomial.IsPolymatroidalIdeal.mem_minimalMonomialExponents_sum`,
  `MvPolynomial.IsPolymatroidalIdeal.exists_sum_eq_of_mem_minimalMonomialExponents_pow`,
  `MvPolynomial.IsPolymatroidalIdeal.one_le_degree_of_ne_bot_ne_top`,
  `MvPolynomial.IsPolymatroidalIdeal.minimalMonomialExponents_monomialLocalization_of_const_compl`,
  `MvPolynomial.assStabilityIndex_bot`, `MvPolynomial.assStabilityIndex_top`,
  `MvPolynomial.depthStabilityIndex_bot`, `MvPolynomial.depthStabilityIndex_top`,
  `MvPolynomial.IsPolymatroidalIdeal.depthStabilityIndex_monomialLocalization_of_const_compl`.
* Persistence and support reduction:
  `MvPolynomial.IsPolymatroidalIdeal.associatedPrimes_pow_mono`,
  `MvPolynomial.IsPolymatroidalIdeal.exists_assStability`,
  `MvPolynomial.IsPolymatroidalIdeal.exists_depthStability`,
  `MvPolynomial.IsPolymatroidalIdeal.depthStabilityIndex_le_assStabilityIndex_of_idealOfVars_mem`,
  `MvPolynomial.IsPolymatroidalIdeal.isFullSupported_monomialLocalization_idealVarSupport`,
  `MvPolynomial.IsPolymatroidalIdeal
    .coordVarIdeal_mem_associatedPrimes_iff_of_subset_idealVarSupport`,
  `MvPolynomial.IsPolymatroidalIdeal.assStabilityIndex_monomialLocalization_idealVarSupport`,
  `MvPolynomial.IsPolymatroidalIdeal.depthStabilityIndex_monomialLocalization_idealVarSupport`.
* Herzog–Qureshi connectedness (`[HQ 1.6 / 4.2]`):
  `MvPolynomial.IsPolymatroidalIdeal.idealOfVars_mem_associatedPrimes_pow_of_connected`,
  `MvPolynomial.IsPolymatroidalIdeal.idealOfVars_mem_stableAssociatedPrimes_iff_connected`,
  `MvPolynomial.IsPolymatroidalIdeal
    .idealOfVars_mem_stableAssociatedPrimes_iff_componentCount_eq_one`.
-/

public section

universe v u

namespace MvPolynomial
/-! ### 1. Persistence, Stabilization, and Variable-Support Reduction -/

section PersistenceAndSupport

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

/-- Membership characterization of a monic monomial in `coordVarIdeal R T`. -/
theorem mem_coordVarIdeal_monomial_one_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    (T : Set V) (α : V →₀ ℕ) :
    monomial α (1 : R) ∈ coordVarIdeal R T ↔ ∃ v ∈ T, 1 ≤ α v := by
  classical
  rw [mem_coordVarIdeal_iff, support_monomial, ite_eq_right one_ne_zero]
  simp [Nat.one_le_iff_ne_zero]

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

/-- A sum of minimal monomial exponents of a polymatroidal ideal `I` lies in
`minimalMonomialExponents (I ^ s.card)`. -/
theorem IsPolymatroidalIdeal.mem_minimalMonomialExponents_sum {V R ι : Type*} [CommSemiring R]
    [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) (s : Finset ι)
    (f : ι → V →₀ ℕ) (hf : ∀ x ∈ s, f x ∈ minimalMonomialExponents I) :
    ∑ x ∈ s, f x ∈ minimalMonomialExponents (I ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minimalMonomialExponents_top']
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    obtain ⟨_, hd₁⟩ := (hI.pow s'.card).exists_isGeneratedInSingleDegree
    obtain ⟨_, hd₂⟩ := hI.exists_isGeneratedInSingleDegree
    rw [minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd₁ hd₂, add_comm]
    exact ⟨_, ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx),
      f a, hf a (Finset.mem_insert_self a s'), rfl⟩

/-- Every minimal monomial exponent of `I ^ t` decomposes as a `Fin t`-indexed sum of minimal
monomial exponents of `I`. -/
theorem IsPolymatroidalIdeal.exists_sum_eq_of_mem_minimalMonomialExponents_pow
    {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) :
    ∀ (t : ℕ) {γ : V →₀ ℕ}, γ ∈ minimalMonomialExponents (I ^ t) →
      ∃ f : Fin t → V →₀ ℕ,
        (∀ j : Fin t, f j ∈ minimalMonomialExponents I) ∧ ∑ j : Fin t, f j = γ
  | 0, γ, hγ => by
    rw [pow_zero, Ideal.one_eq_top, minimalMonomialExponents_top'] at hγ
    exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp [Set.mem_singleton_iff.mp hγ]⟩
  | t + 1, γ, hγ => by
    obtain ⟨_, hd₁⟩ := (hI.pow t).exists_isGeneratedInSingleDegree
    obtain ⟨_, hd₂⟩ := hI.exists_isGeneratedInSingleDegree
    rw [pow_succ, minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd₁ hd₂] at hγ
    obtain ⟨α, hα, β, hβ, rfl⟩ := hγ
    obtain ⟨f, hf, rfl⟩ := hI.exists_sum_eq_of_mem_minimalMonomialExponents_pow t hα
    exact ⟨Fin.snoc f β, Fin.lastCases (by simp [hβ]) (fun i ↦ by simp [hf i]),
      by rw [Fin.sum_univ_castSucc]; simp⟩

private lemma degree_subtypeDomain_eq_of_support_subset {V : Type*} (S : Set V)
    {α : V →₀ ℕ} (hsub : (α.support : Set V) ⊆ S) :
    (α.subtypeDomain (· ∈ S)).degree = α.degree := by
  classical
  rw [Finsupp.degree_apply, Finsupp.degree_apply]
  exact Finset.sum_nbij (fun x : ↥S ↦ x.1)
    (fun u hu ↦ Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hu))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, hsub hv⟩,
      Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hv), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma minimalMonomialExponents_pow_support_subset {V R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) (t : ℕ)
    {γ : V →₀ ℕ} (hγ : γ ∈ minimalMonomialExponents (I ^ t)) :
    (γ.support : Set V) ⊆ idealVarSupport I := by
  obtain ⟨f, hf, rfl⟩ := hI.exists_sum_eq_of_mem_minimalMonomialExponents_pow t hγ
  intro v hv
  by_contra hnot
  have hall : ∀ j : Fin t, f j v = 0 := fun j ↦ Finsupp.notMem_support_iff.mp
    fun hj ↦ hnot (mem_idealVarSupport_iff.mpr ⟨f j, hf j, hj⟩)
  exact Finsupp.mem_support_iff.mp hv (by simp [hall])

/-- Every nonzero proper polymatroidal ideal is generated in degree at least `1`. -/
theorem IsPolymatroidalIdeal.one_le_degree_of_ne_bot_ne_top {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) (hne_bot : I ≠ ⊥)
    (hne_top : I ≠ ⊤) {d : ℕ} (hd : IsGeneratedInSingleDegree I d) : 1 ≤ d := by
  obtain ⟨α, hα⟩ := hI.minimalMonomialExponents_nonempty hne_bot
  rw [← hd.2 α hα]
  by_contra! hd0
  exact hne_top (Ideal.eq_top_of_isUnit_mem I
    (one_def (R := R) (σ := V) ▸
      ((Finsupp.degree_eq_zero_iff α).mp (by omega) ▸ hα).prop) isUnit_one)

/-- When all minimal monomial exponents of a nonzero polymatroidal ideal `I` take constant values
outside `S`, the minimal monomial exponents of `monomialLocalization I S` are precisely the
restrictions to `S`. -/
theorem IsPolymatroidalIdeal.minimalMonomialExponents_monomialLocalization_of_const_compl
    {V R : Type*} [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) (hne_bot : I ≠ ⊥) (S : Set V) [Finite V]
    {c : V → ℕ} (hc : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ S, α v = c v) :
    minimalMonomialExponents (MvPolynomial.monomialLocalization I S) =
      (fun α : V →₀ ℕ ↦ α.subtypeDomain (· ∈ S)) '' minimalMonomialExponents I := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
  let cSum : ℕ := ∑ v ∈ Finset.univ with v ∉ S, c v
  have hdeg_eq : ∀ α ∈ minimalMonomialExponents I,
      (α.subtypeDomain (· ∈ S)).degree + cSum = d := fun α hα ↦ by
    have h1 : (α.subtypeDomain (· ∈ S)).degree = ∑ v ∈ Finset.univ with v ∈ S, α v := by
      rw [Finsupp.degree_eq_sum]
      refine Finset.sum_nbij (fun x : ↥S ↦ x.1)
        (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have h2 : ∑ v ∈ Finset.univ with v ∉ S, α v = cSum :=
      Finset.sum_congr rfl fun v hv ↦ hc α hα v (Finset.mem_filter.mp hv).2
    rw [h1, ← h2, Finset.sum_filter_add_sum_filter_not, ← Finsupp.degree_eq_sum, hd.2 α hα]
  obtain ⟨α₀, hα₀⟩ := hI.minimalMonomialExponents_nonempty hne_bot
  have hm₀ : sInf {m : ℕ | ∃ α ∈ minimalMonomialExponents I,
      (α.subtypeDomain (· ∈ S)).degree = m} = d - cSum := by
    refine le_antisymm (Nat.sInf_le ⟨α₀, hα₀, by have := hdeg_eq α₀ hα₀; omega⟩)
      (le_csInf ⟨_, α₀, hα₀, rfl⟩ fun _ ⟨α, hα, h⟩ ↦ by have := hdeg_eq α hα; omega)
  rw [hI.minimalMonomialExponents_monomialLocalization hne_bot S]
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨α, hα, hβ, _⟩ ↦ ⟨α, hα, hβ⟩, fun ⟨α, hα, hβ⟩ ↦ ⟨α, hα, hβ, by
    have := hdeg_eq α hα; rw [← hβ, hm₀]; omega⟩⟩

private lemma subtypeDomain_step_mem_mem {V : Type*} {α : V →₀ ℕ} {S : Set V} {i j : ↥S} :
    (α - Finsupp.single i.1 1 + Finsupp.single j.1 1).subtypeDomain (· ∈ S) =
      α.subtypeDomain (· ∈ S) - Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  ext u
  simp only [Finsupp.subtypeDomain_apply, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply, Subtype.coe_inj]

/-- `assStabilityIndex (⊥ : Ideal (MvPolynomial V k)) = 1`. -/
theorem assStabilityIndex_bot {V : Type v} {k : Type u} [Field k] :
    assStabilityIndex (⊥ : Ideal (MvPolynomial V k)) = 1 :=
  le_antisymm (assStabilityIndex_le_of_forall le_rfl fun t ht ↦ by
    rw [Ideal.bot_pow (by omega : t ≠ 0), pow_one])
    (one_le_assStabilityIndex_of_exists ⟨1, le_rfl, fun t ht ↦ by
      rw [Ideal.bot_pow (by omega : t ≠ 0), pow_one]⟩)

/-- `assStabilityIndex (⊤ : Ideal (MvPolynomial V k)) = 1`. -/
theorem assStabilityIndex_top {V : Type v} {k : Type u} [Field k] :
    assStabilityIndex (⊤ : Ideal (MvPolynomial V k)) = 1 :=
  le_antisymm (assStabilityIndex_le_of_forall le_rfl fun t _ ↦ by rw [Ideal.top_pow, pow_one])
    (one_le_assStabilityIndex_of_exists ⟨1, le_rfl, fun t _ ↦ by rw [Ideal.top_pow, pow_one]⟩)

/-- `depthStabilityIndex (⊥ : Ideal (MvPolynomial V k)) = 1`. -/
theorem depthStabilityIndex_bot {V : Type v} {k : Type u} [Field k] :
    depthStabilityIndex (⊥ : Ideal (MvPolynomial V k)) = 1 :=
  le_antisymm (depthStabilityIndex_le_of_forall le_rfl fun t ht ↦ by
    rw [Ideal.bot_pow (by omega : t ≠ 0), pow_one])
    (one_le_depthStabilityIndex_of_exists ⟨1, le_rfl, fun t ht ↦ by
      rw [Ideal.bot_pow (by omega : t ≠ 0), pow_one]⟩)

/-- `depthStabilityIndex (⊤ : Ideal (MvPolynomial V k)) = 1`. -/
theorem depthStabilityIndex_top {V : Type v} {k : Type u} [Field k] :
    depthStabilityIndex (⊤ : Ideal (MvPolynomial V k)) = 1 :=
  le_antisymm (depthStabilityIndex_le_of_forall le_rfl fun t _ ↦ by rw [Ideal.top_pow, pow_one])
    (one_le_depthStabilityIndex_of_exists ⟨1, le_rfl, fun t _ ↦ by rw [Ideal.top_pow, pow_one]⟩)

/-- When all minimal monomial exponents of `I` take constant values outside `S` and
`monomialLocalization I S ≠ ⊤`, `depthStabilityIndex` is preserved under localization.
-/
theorem IsPolymatroidalIdeal.depthStabilityIndex_monomialLocalization_of_const_compl
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hne_bot : I ≠ ⊥) (S : Set V)
    (hS_ne_top : MvPolynomial.monomialLocalization I S ≠ ⊤) {c : V → ℕ}
    (hc : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ S, α v = c v) :
    depthStabilityIndex (MvPolynomial.monomialLocalization I S) = depthStabilityIndex I := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  let _ : LinearOrder ↥S := LinearOrder.lift' Subtype.val Subtype.val_injective
  have hne_top : I ≠ ⊤ := fun htop ↦ hS_ne_top (by rw [htop, monomialLocalization_top])
  have hS_ne_bot : MvPolynomial.monomialLocalization I S ≠ ⊥ := by
    obtain ⟨α, hα⟩ := hI.minimalMonomialExponents_nonempty hne_bot
    intro hbot
    have hmem : monomial (α.subtypeDomain (· ∈ S)) (1 : k) ∈
        MvPolynomial.monomialLocalization I S := by
      rw [← monomialLocMap_monomial α (1 : k), monomialLocalization_def]
      exact Ideal.mem_map_of_mem _ hα.prop
    rw [hbot, Ideal.mem_bot, monomial_eq_zero] at hmem
    exact one_ne_zero hmem
  have hpow_const : ∀ (t : ℕ) {γ : V →₀ ℕ}, γ ∈ minimalMonomialExponents (I ^ t) →
      ∀ v ∉ S, γ v = t * c v := fun t γ hγ v hv ↦ by
    obtain ⟨f, hf, rfl⟩ := hI.exists_sum_eq_of_mem_minimalMonomialExponents_pow t hγ
    simp [Finset.sum_apply, hc _ (hf _) v hv]
  have hdepth_shift : ∀ t : ℕ, 1 ≤ t →
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t)) =
        ((Fintype.card V - Fintype.card ↥S : ℕ) : ℕ∞) +
          (idealOfVars ↥S k).depth (ModuleCat.of (MvPolynomial ↥S k)
            (MvPolynomial ↥S k ⧸ (MvPolynomial.monomialLocalization I S) ^ t)) := by
    intro t ht
    have hIt_ne_bot := pow_ne_bot_of_ne_bot hne_bot t
    have hIt_ne_top := pow_ne_top_of_ne_top hne_top ht
    have hISt_ne_bot := pow_ne_bot_of_ne_bot hS_ne_bot t
    have hISt_ne_top := pow_ne_top_of_ne_top hS_ne_top ht
    have hmin_eq : minimalMonomialExponents ((MvPolynomial.monomialLocalization I S) ^ t) =
        (fun γ : V →₀ ℕ ↦ γ.subtypeDomain (· ∈ S)) '' minimalMonomialExponents (I ^ t) := by
      rw [← monomialLocalization_pow]
      exact (hI.pow t).minimalMonomialExponents_monomialLocalization_of_const_compl
        hIt_ne_bot S fun γ hγ ↦ hpow_const t hγ
    have hrev_bij : ∀ γ ∈ minimalMonomialExponents (I ^ t),
        Finset.image Subtype.val
          (revlexColonSet ((MvPolynomial.monomialLocalization I S) ^ t)
            (γ.subtypeDomain (· ∈ S))) =
          revlexColonSet (I ^ t) γ := by
      intro γ hγ
      ext r
      simp only [Finset.mem_image, mem_revlexColonSet_iff]
      constructor
      · rintro ⟨u, ⟨b, hub, hgb, hstep⟩, rfl⟩
        rw [hmin_eq] at hstep
        obtain ⟨γ', hγ', hγ'sub⟩ := hstep
        have hstep_eq : γ - Finsupp.single b.1 1 + Finsupp.single u.1 1 = γ' := by
          ext v
          by_cases hv : v ∈ S
          · have h1 := congrFun (congrArg DFunLike.coe hγ'sub) ⟨v, hv⟩
            rw [← subtypeDomain_step_mem_mem] at h1
            simpa [Finsupp.subtypeDomain_apply] using h1.symm
          · have hbv : b.1 ≠ v := fun h ↦ hv (h ▸ b.2)
            have huv : u.1 ≠ v := fun h ↦ hv (h ▸ u.2)
            rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hbv.symm,
              Finsupp.single_eq_of_ne huv.symm, tsub_zero, add_zero,
              hpow_const t hγ v hv, hpow_const t hγ' v hv]
        exact ⟨b.1, hub, by simpa [Finsupp.subtypeDomain_apply] using hgb, hstep_eq.symm ▸ hγ'⟩
      · rintro ⟨b, hrb, hgb, hγ'⟩
        have hrb_ne : r ≠ b := ne_of_lt hrb
        have hstep_compl : ∀ v ∉ S,
            (γ - Finsupp.single b 1 + Finsupp.single r 1 : V →₀ ℕ) v = γ v := fun v hv ↦ by
          rw [hpow_const t hγ' v hv, hpow_const t hγ v hv]
        have hbS : b ∈ S := by
          by_contra hb_not
          have := hstep_compl b hb_not
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hrb_ne.symm, add_zero] at this
          omega
        have hrS : r ∈ S := by
          by_contra hr_not
          have := hstep_compl r hr_not
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hrb_ne,
            tsub_zero, Finsupp.single_eq_same] at this
          omega
        exact ⟨⟨r, hrS⟩, ⟨⟨b, hbS⟩, hrb, by simpa [Finsupp.subtypeDomain_apply] using hgb,
          hmin_eq ▸ ⟨_, hγ', subtypeDomain_step_mem_mem (α := γ) (i := ⟨b, hbS⟩)
            (j := ⟨r, hrS⟩)⟩⟩, rfl⟩
    have hsup_eq :
        (minimalMonomialFinset ((MvPolynomial.monomialLocalization I S) ^ t)).sup
            (fun β ↦ (revlexColonSet ((MvPolynomial.monomialLocalization I S) ^ t) β).card) =
          (minimalMonomialFinset (I ^ t)).sup (fun γ ↦ (revlexColonSet (I ^ t) γ).card) := by
      have himg : minimalMonomialFinset ((MvPolynomial.monomialLocalization I S) ^ t) =
          (minimalMonomialFinset (I ^ t)).image (fun γ ↦ γ.subtypeDomain (· ∈ S)) := by
        ext β; simp only [mem_minimalMonomialFinset_iff, Finset.mem_image]; rw [hmin_eq]; rfl
      rw [himg, Finset.sup_image]
      refine Finset.sup_congr rfl fun γ hγ ↦ ?_
      change (revlexColonSet ((MvPolynomial.monomialLocalization I S) ^ t)
        (γ.subtypeDomain (· ∈ S))).card = _
      rw [← Finset.card_image_of_injective _ Subtype.val_injective,
        hrev_bij γ (mem_minimalMonomialFinset_iff.mp hγ)]
    have hS_ne : Nonempty ↥S := by
      obtain ⟨β, hβ⟩ :=
        ((hI.monomialLocalization S).pow t).minimalMonomialExponents_nonempty hISt_ne_bot
      have hne0 : β.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
        rw [h0] at hβ
        exact hISt_ne_top (Ideal.eq_top_of_isUnit_mem _
          (one_def (R := k) (σ := ↥S) ▸ hβ.prop) isUnit_one)
      exact ⟨Classical.choose hne0⟩
    have hsup_lt :
        (minimalMonomialFinset ((MvPolynomial.monomialLocalization I S) ^ t)).sup
            (fun β ↦ (revlexColonSet ((MvPolynomial.monomialLocalization I S) ^ t) β).card) <
          Fintype.card ↥S := by
      let umax : ↥S := Finset.univ.max' Finset.univ_nonempty
      have hsub : ∀ β, revlexColonSet ((MvPolynomial.monomialLocalization I S) ^ t) β ⊆
          Finset.univ.erase umax := fun β u hu ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ by
          subst heq
          obtain ⟨b, hlt, _⟩ := mem_revlexColonSet_iff.mp hu
          exact not_lt_of_ge (Finset.le_max' Finset.univ b (Finset.mem_univ b)) hlt,
          Finset.mem_univ u⟩
      have hpos : 0 < Fintype.card ↥S := Fintype.card_pos
      calc (minimalMonomialFinset ((MvPolynomial.monomialLocalization I S) ^ t)).sup
            (fun β ↦ (revlexColonSet ((MvPolynomial.monomialLocalization I S) ^ t) β).card)
          ≤ Fintype.card ↥S - 1 := Finset.sup_le fun β _ ↦ (Finset.card_le_card (hsub β)).trans_eq
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ umax), Finset.card_univ])
        _ < Fintype.card ↥S := by omega
    have hcard_le : Fintype.card ↥S ≤ Fintype.card V :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    rw [(hI.pow t).depth_idealOfVars_quotient_eq_of_revlexColonSet hIt_ne_bot hIt_ne_top,
      ((hI.monomialLocalization S).pow t).depth_idealOfVars_quotient_eq_of_revlexColonSet
        hISt_ne_bot hISt_ne_top, hsup_eq, ← Nat.cast_add]
    congr 1; omega
  rw [depthStabilityIndex_def, depthStabilityIndex_def]
  congr 1; ext t₀
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro ht₀
  refine forall₂_congr fun t ht ↦ ?_
  rw [hdepth_shift t (ht₀.trans ht), hdepth_shift t₀ ht₀]
  exact ⟨fun heq ↦ by rw [heq], fun heq ↦ WithTop.add_left_cancel (ENat.natCast_ne_top _) heq⟩

/-- **Persistence of associated primes for polymatroidal ideals**: for a polymatroidal ideal `I`
over a field `k` and finitely many variables `V`, the map `t ↦ (I ^ t).associatedPrimes` is
monotone on `ℕ`. -/
theorem IsPolymatroidalIdeal.associatedPrimes_pow_mono {V : Type v} {k : Type u} [Field k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hI : IsPolymatroidalIdeal I) :
    Monotone fun t : ℕ ↦ (I ^ t).associatedPrimes := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  cases t with
  | zero =>
    intro P hP
    rw [pow_zero, Ideal.one_eq_top] at hP
    exact False.elim (notMem_associatedPrimes_top P hP)
  | succ n =>
    intro P hP
    obtain ⟨⟨T, rfl⟩, _⟩ :=
      (hI.pow (n + 1)).isMonomialIdeal.exists_monomial_colon_eq_of_mem_associatedPrimes hP
    have hm₁ := (hI.pow (n + 1)).isMonomialIdeal
    have hloc₁ := ((hI.monomialLocalization T).pow (n + 1)).isMonomialIdeal
    have hm₂ := (hI.pow (n + 2)).isMonomialIdeal
    have hloc₂ := ((hI.monomialLocalization T).pow (n + 2)).isMonomialIdeal
    rw [hm₁.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization,
      monomialLocalization_pow] at hP
    rw [hloc₁.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero] at hP
    have hanti := (hI.monomialLocalization T).depth_idealOfVars_quotient_pow_antitone
      (Nat.le_succ (n + 1))
    dsimp only at hanti
    rw [hm₂.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization,
      monomialLocalization_pow]
    rw [hloc₂.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero]
    exact le_antisymm (hP ▸ hanti) bot_le

/-- **Brodmann stabilization of associated primes**: for any polymatroidal ideal `I` over a field
`k` and finitely many variables `V`, `(I ^ t).associatedPrimes` stabilizes for large `t`. -/
theorem IsPolymatroidalIdeal.exists_assStability {V : Type v} {k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsPolymatroidalIdeal I) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes := by
  classical
  let U : Set (Ideal (MvPolynomial V k)) := ⋃ t : ℕ, (I ^ t).associatedPrimes
  have hU_fin : U.Finite := (Set.finite_range (coordVarIdeal k : Set V → _)).subset fun P hP ↦ by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hP
    obtain ⟨⟨T, rfl⟩, _⟩ :=
      (hI.pow t).isMonomialIdeal.exists_monomial_colon_eq_of_mem_associatedPrimes ht
    exact ⟨T, rfl⟩
  let tP : Ideal (MvPolynomial V k) → ℕ := fun P ↦
    if h : ∃ t : ℕ, 1 ≤ t ∧ P ∈ (I ^ t).associatedPrimes then Classical.choose h else 1
  let t₀ : ℕ := max 1 (hU_fin.toFinset.sup tP)
  refine ⟨t₀, le_max_left _ _, fun t ht ↦ Set.Subset.antisymm (fun P hPt ↦ ?_)
    (hI.associatedPrimes_pow_mono ht)⟩
  have hex : ∃ n : ℕ, 1 ≤ n ∧ P ∈ (I ^ n).associatedPrimes := by
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [pow_zero, Ideal.one_eq_top] at hPt
      exact False.elim (notMem_associatedPrimes_top P hPt)
    · exact ⟨t, Nat.pos_of_ne_zero ht0, hPt⟩
  have htP_eq : tP P = Classical.choose hex := by simp [tP, hex]
  have hle : tP P ≤ t₀ :=
    (Finset.le_sup (f := tP) (hU_fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨t, hPt⟩))).trans
      (le_max_right _ _)
  exact hI.associatedPrimes_pow_mono (htP_eq ▸ hle) (Classical.choose_spec hex).2

/-- **Stabilization of depth along powers**: for any polymatroidal ideal `I` over a field `k` and
finitely many variables `V`, `t ↦ depth_𝔪 (k[X_V] ⧸ I ^ t)` stabilizes for large `t`. -/
theorem IsPolymatroidalIdeal.exists_depthStability {V : Type v} {k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsPolymatroidalIdeal I) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t)) =
        (idealOfVars V k).depth
          (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t₀)) := by
  classical
  let f : ℕ → ℕ∞ := fun t ↦
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t))
  by_cases htop : ∀ t : ℕ, 1 ≤ t → f t = ⊤
  · exact ⟨1, le_rfl, fun t ht ↦ (htop t ht).trans (htop 1 le_rfl).symm⟩
  · push Not at htop
    obtain ⟨t₁, ht₁, hne_top⟩ := htop
    have hex : ∃ n : ℕ, ∃ t : ℕ, 1 ≤ t ∧ f t = (n : ℕ∞) := by
      cases h : f t₁ with
      | top => exact False.elim (hne_top h)
      | coe n => exact ⟨n, t₁, ht₁, h⟩
    let n₀ : ℕ := Nat.find hex
    obtain ⟨t₀, ht₀, hft₀⟩ := Nat.find_spec hex
    refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    have hle : f t ≤ (n₀ : ℕ∞) := hft₀ ▸ hI.depth_idealOfVars_quotient_pow_antitone ht
    cases ht_eq : f t with
    | top => rw [ht_eq] at hle; exact False.elim (not_le_of_gt (ENat.natCast_lt_top n₀) hle)
    | coe m =>
      have hm_le : m ≤ n₀ := Nat.cast_le.mp (ht_eq ▸ hle)
      have hn₀_le : n₀ ≤ m := Nat.find_min' hex ⟨t, ht₀.trans ht, ht_eq⟩
      change f t = f t₀
      rw [ht_eq, hft₀, show m = n₀ by omega]

/-- When `idealOfVars V k` is stably associated to a polymatroidal ideal `I`,
`depthStabilityIndex I ≤ assStabilityIndex I`. -/
theorem IsPolymatroidalIdeal.depthStabilityIndex_le_assStabilityIndex_of_idealOfVars_mem
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hmem : idealOfVars V k ∈ stableAssociatedPrimes I) :
    depthStabilityIndex I ≤ assStabilityIndex I :=
  MvPolynomial.depthStabilityIndex_le_assStabilityIndex_of_idealOfVars_mem hI.exists_assStability
    hmem

/-- Monomial localization of any polymatroidal ideal `I` at `idealVarSupport I` is fully
supported. -/
theorem IsPolymatroidalIdeal.isFullSupported_monomialLocalization_idealVarSupport
    {V : Type*} {R : Type*} [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) :
    IsFullSupported (MvPolynomial.monomialLocalization I (idealVarSupport I)) := by
  refine (isFullSupported_iff _).mpr fun u ↦ ?_
  obtain ⟨α₀, hα₀, hu₀⟩ := mem_idealVarSupport_iff.mp u.2
  have hne_bot : I ≠ ⊥ := fun hbot ↦ by
    have hmem : α₀ ∈ monomialUpperSet (⊥ : Ideal (MvPolynomial V R)) := hbot ▸ hα₀.prop
    rw [monomialUpperSet_bot] at hmem
    exact UpperSet.notMem_top hmem
  obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
  have hsub_deg : ∀ α ∈ minimalMonomialExponents I,
      (α.subtypeDomain (· ∈ idealVarSupport I)).degree = d := fun α hα ↦ by
    rw [degree_subtypeDomain_eq_of_support_subset _ fun v hv ↦
      mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩, hd.2 α hα]
  have hm₀ : sInf {m : ℕ | ∃ α ∈ minimalMonomialExponents I,
      (α.subtypeDomain (· ∈ idealVarSupport I)).degree = m} = d :=
    le_antisymm (Nat.sInf_le ⟨α₀, hα₀, hsub_deg α₀ hα₀⟩)
      (le_csInf ⟨_, α₀, hα₀, rfl⟩ fun _ ⟨α, hα, h⟩ ↦ h ▸ (hsub_deg α hα).ge)
  rw [mem_idealVarSupport_iff, hI.minimalMonomialExponents_monomialLocalization hne_bot]
  exact ⟨α₀.subtypeDomain (· ∈ idealVarSupport I), ⟨α₀, hα₀, rfl, hm₀ ▸ hsub_deg α₀ hα₀⟩,
    (Finsupp.mem_support_iff (a := u)).mpr (by simpa using Finsupp.mem_support_iff.mp hu₀)⟩

/-- For a polymatroidal ideal `I`, `coordVarIdeal k T` is an associated prime of `I ^ t` iff
`T ⊆ idealVarSupport I` and the restricted prime is an associated prime of
`(monomialLocalization I (idealVarSupport I)) ^ t`. -/
theorem IsPolymatroidalIdeal.coordVarIdeal_mem_associatedPrimes_iff_of_subset_idealVarSupport
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (t : ℕ) (T : Set V) :
    coordVarIdeal k T ∈ (I ^ t).associatedPrimes ↔
      T ⊆ idealVarSupport I ∧
        coordVarIdeal k (Subtype.val ⁻¹' T : Set ↥(idealVarSupport I)) ∈
          ((MvPolynomial.monomialLocalization I (idealVarSupport I)) ^ t).associatedPrimes := by
  constructor
  · intro hP
    have hsub : T ⊆ idealVarSupport I := fun v hv ↦ by
      obtain ⟨α, hlt, _⟩ :=
        ((hI.pow t).isMonomialIdeal.mem_associatedPrimes_coordVarIdeal_iff T).mp hP
      have hpos : 0 < iDegree (I ^ t) v := lt_of_le_of_lt (Nat.zero_le _) (hlt v hv)
      have hne_bot : I ^ t ≠ ⊥ := fun hbot ↦ by
        rw [hbot, iDegree_bot] at hpos; exact Nat.lt_irrefl 0 hpos
      obtain ⟨γ, hγ, hγv⟩ :=
        exists_mem_minimalMonomialExponents_iDegree_eq (hI.pow t).isMonomialIdeal hne_bot v
      exact minimalMonomialExponents_pow_support_subset hI t hγ
        (Finsupp.mem_support_iff.mpr (by omega))
    refine ⟨hsub, ?_⟩
    rw [← monomialLocalization_pow]
    have hm := (hI.pow t).isMonomialIdeal
    exact (hm.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_of_subset
      hsub).mp hP
  · rintro ⟨hsub, hloc⟩
    rw [← monomialLocalization_pow] at hloc
    have hm := (hI.pow t).isMonomialIdeal
    exact (hm.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_of_subset
      hsub).mpr hloc

/-- Associated-prime stability index is invariant under monomial localization at
`idealVarSupport I`. -/
theorem IsPolymatroidalIdeal.assStabilityIndex_monomialLocalization_idealVarSupport
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) :
    assStabilityIndex (MvPolynomial.monomialLocalization I (idealVarSupport I)) =
      assStabilityIndex I := by
  let S := idealVarSupport I
  let J := MvPolynomial.monomialLocalization I S
  have hJ_stab := (hI.monomialLocalization S).exists_assStability
  refine le_antisymm
    (hI.isMonomialIdeal.assStabilityIndex_monomialLocalization_le hI.exists_assStability S)
    (assStabilityIndex_le_of_forall (one_le_assStabilityIndex_of_exists hJ_stab) fun t ht ↦ ?_)
  ext P
  have hP_iff (m : ℕ) :
      P ∈ (I ^ m).associatedPrimes ↔
        ∃ T : Set V, P = coordVarIdeal k T ∧ T ⊆ S ∧
          coordVarIdeal k (Subtype.val ⁻¹' T : Set ↥S) ∈ (J ^ m).associatedPrimes := by
    refine ⟨fun hm ↦ ?_, fun ⟨T, hP, hT, hm⟩ ↦
      hP ▸ (hI.coordVarIdeal_mem_associatedPrimes_iff_of_subset_idealVarSupport m T).mpr ⟨hT, hm⟩⟩
    obtain ⟨⟨T, rfl⟩, _⟩ :=
      (hI.pow m).isMonomialIdeal.exists_monomial_colon_eq_of_mem_associatedPrimes hm
    exact ⟨T, rfl, (hI.coordVarIdeal_mem_associatedPrimes_iff_of_subset_idealVarSupport m T).mp hm⟩
  rw [hP_iff t, hP_iff (assStabilityIndex J), associatedPrimes_pow_eq_of_assStabilityIndex_le
    hJ_stab ht]

/-- Depth stability index is invariant under monomial localization at `idealVarSupport I`. -/
theorem IsPolymatroidalIdeal.depthStabilityIndex_monomialLocalization_idealVarSupport
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) :
    depthStabilityIndex (MvPolynomial.monomialLocalization I (idealVarSupport I)) =
      depthStabilityIndex I := by
  by_cases hbot : I = ⊥
  · subst hbot; rw [monomialLocalization_bot, depthStabilityIndex_bot,
      depthStabilityIndex_bot]
  · by_cases htop : I = ⊤
    · subst htop; rw [monomialLocalization_top, depthStabilityIndex_top,
        depthStabilityIndex_top]
    · obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
      have hd1 : 1 ≤ d := hI.one_le_degree_of_ne_bot_ne_top hbot htop hd
      have hc : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ idealVarSupport I, α v = 0 :=
        fun α hα v hv ↦ Finsupp.notMem_support_iff.mp fun hs ↦
          hv (mem_idealVarSupport_iff.mpr ⟨α, hα, hs⟩)
      have hS_ne_top : MvPolynomial.monomialLocalization I (idealVarSupport I) ≠ ⊤ := by
        intro hSt
        have hmin := hI.minimalMonomialExponents_monomialLocalization_of_const_compl hbot
          (idealVarSupport I) hc
        have h0_mem : (0 : ↥(idealVarSupport I) →₀ ℕ) ∈
            monomialUpperSet (MvPolynomial.monomialLocalization I (idealVarSupport I)) :=
          mem_monomialUpperSet_iff.mpr (hSt ▸ Submodule.mem_top)
        have h0_min : (0 : ↥(idealVarSupport I) →₀ ℕ) ∈
            minimalMonomialExponents (MvPolynomial.monomialLocalization I (idealVarSupport I)) :=
          ⟨h0_mem, fun _ _ _ ↦ bot_le⟩
        rw [hmin] at h0_min
        obtain ⟨α, hα, hα0⟩ := h0_min
        have hdeg := degree_subtypeDomain_eq_of_support_subset (idealVarSupport I) fun v hv ↦
          mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩
        dsimp only at hα0
        rw [hα0, map_zero, hd.2 α hα] at hdeg
        omega
      exact hI.depthStabilityIndex_monomialLocalization_of_const_compl hbot
        (idealVarSupport I) hS_ne_top hc

end PersistenceAndSupport

/-! ### 2. Herzog–Qureshi Connectedness Criterion (`[HQ 1.6 / 4.2]`) -/

section ConnectednessHQ

private lemma walk_first_step {V : Type*} {G : SimpleGraph V} :
    ∀ {r v₀ : V} (w : G.Walk r v₀), r ≠ v₀ →
      ∃ p : V, ∃ (_ : G.Adj r p) (q : G.Walk p v₀), w.length = q.length + 1
  | _, _, .nil, hr => absurd rfl hr
  | _, _, .cons hadj q, _ => ⟨_, hadj, q, rfl⟩

/-- **Herzog–Qureshi Connectedness Criterion (`[HQ 1.6]`)**: if `linearRelationGraph I` is
connected on `V` (`2 ≤ |V|`), then `idealOfVars V k ∈ (I ^ (|V| - 1)).associatedPrimes`. -/
theorem IsPolymatroidalIdeal.idealOfVars_mem_associatedPrimes_pow_of_connected
    {V : Type v} {k : Type u} [Field k] [Fintype V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hcard : 2 ≤ Fintype.card V)
    (hconn : (linearRelationGraph I).Connected) :
    idealOfVars V k ∈ (I ^ (Fintype.card V - 1)).associatedPrimes := by
  classical
  let v₀ : V := hconn.nonempty.some
  have hstep : ∀ r : V, r ≠ v₀ →
      ∃ p : V, (linearRelationGraph I).dist v₀ p < (linearRelationGraph I).dist v₀ r ∧
        ∃ α ∈ minimalMonomialExponents I, ∃ β ∈ minimalMonomialExponents I,
          α + Finsupp.single p 1 = β + Finsupp.single r 1 := fun r hr ↦ by
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist v₀ r
    obtain ⟨p, hadj, q, hlen⟩ := walk_first_step w.reverse hr
    have hq_dist : (linearRelationGraph I).dist v₀ p ≤ q.length := by
      have := SimpleGraph.dist_le q.reverse
      rwa [SimpleGraph.Walk.length_reverse] at this
    have hdist_lt : (linearRelationGraph I).dist v₀ p < (linearRelationGraph I).dist v₀ r := by
      rw [← hw, ← SimpleGraph.Walk.length_reverse w, hlen]; omega
    obtain ⟨_, α, hα, β, hβ, heq⟩ := linearRelationGraph_adj.mp hadj.symm
    exact ⟨p, hdist_lt, α, hα, β, hβ, heq⟩
  let S : Finset V := Finset.univ.erase v₀
  have hScard : S.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
  choose p hp_dist α₀ hα₀ β₀ hβ₀ hstep_eq using fun r (hr : r ∈ S) ↦
    hstep r (Finset.mem_erase.mp hr).1
  let f : S → V →₀ ℕ := fun r ↦ β₀ r.1 r.2
  let γ : V →₀ ℕ := ∑ r ∈ S.attach, f r
  have hγ : γ ∈ minimalMonomialExponents (I ^ (Fintype.card V - 1)) := by
    have hmem := hI.mem_minimalMonomialExponents_sum S.attach f fun r _ ↦ hβ₀ r.1 r.2
    rwa [Finset.card_attach, hScard] at hmem
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hγp₀ : 1 ≤ γ (p r₀ hr₀) := by
    have hne_pr : p r₀ hr₀ ≠ r₀ := fun h ↦ Nat.lt_irrefl _ (h ▸ hp_dist r₀ hr₀)
    have heq_p := congrFun (congrArg DFunLike.coe (hstep_eq r₀ hr₀)) (p r₀ hr₀)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne_pr, add_zero] at heq_p
    have hle := (Finset.single_le_sum (f := f) (fun _ _ ↦ bot_le)
      (Finset.mem_attach S ⟨r₀, hr₀⟩)) (p r₀ hr₀)
    change β₀ r₀ hr₀ (p r₀ hr₀) ≤ γ (p r₀ hr₀) at hle
    omega
  have hIpow_ne_top : I ^ (Fintype.card V - 1) ≠ ⊤ :=
    ne_top_of_exists_minExp_ne_zero hγ fun h0 ↦ by
      rw [h0, Finsupp.zero_apply] at hγp₀; omega
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let φ : V → ℕᵒᵈ ×ₗ Fin (Fintype.card V) := fun v ↦
    toLex (OrderDual.toDual ((linearRelationGraph I).dist v₀ v), e v)
  have hφ : Function.Injective φ := fun _ _ huv ↦
    e.injective (Prod.ext_iff.mp (toLex.injective huv)).2
  let _ : LinearOrder V := LinearOrder.lift' φ hφ
  have hsub : S ⊆ revlexColonSet (I ^ (Fintype.card V - 1)) γ := fun r hr ↦ by
    have hrp_lt : r < p r hr := by
      change φ r < φ (p r hr)
      exact Prod.Lex.lt_iff.mpr (Or.inl (hp_dist r hr))
    have hne_pr : p r hr ≠ r := ne_of_gt hrp_lt
    have heq := hstep_eq r hr
    have hβp : 1 ≤ β₀ r hr (p r hr) := by
      have := congrFun (congrArg DFunLike.coe heq) (p r hr)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne_pr, add_zero] at this
      omega
    have hγp : 1 ≤ γ (p r hr) := by
      have hle := (Finset.single_le_sum (f := f) (fun _ _ ↦ bot_le)
        (Finset.mem_attach S ⟨r, hr⟩)) (p r hr)
      change β₀ r hr (p r hr) ≤ γ (p r hr) at hle
      omega
    have hα_step : β₀ r hr - Finsupp.single (p r hr) 1 + Finsupp.single r 1 = α₀ r hr := by
      apply add_right_cancel (b := Finsupp.single (p r hr) 1)
      rw [add_right_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hβp), heq]
    let g : S → V →₀ ℕ := fun s ↦ if s = ⟨r, hr⟩ then α₀ r hr else f s
    have hsum_g := hI.mem_minimalMonomialExponents_sum S.attach g fun s _ ↦ by
      by_cases hs : s = ⟨r, hr⟩
      · simp [g, hs, hα₀]
      · simp [g, hs, f, hβ₀]
    rw [Finset.card_attach, hScard] at hsum_g
    have hstep_eq' : γ - Finsupp.single (p r hr) 1 + Finsupp.single r 1 = ∑ s ∈ S.attach, g s := by
      have hsplit1 : γ = β₀ r hr + ∑ s ∈ S.attach.erase ⟨r, hr⟩, f s :=
        (Finset.add_sum_erase S.attach f (Finset.mem_attach S ⟨r, hr⟩)).symm
      have hsplit2 : ∑ s ∈ S.attach, g s = α₀ r hr + ∑ s ∈ S.attach.erase ⟨r, hr⟩, f s := by
        rw [← Finset.add_sum_erase S.attach g (Finset.mem_attach S ⟨r, hr⟩)]
        congr 1
        · simp [g]
        · exact Finset.sum_congr rfl fun s hs ↦ by simp [g, (Finset.mem_erase.mp hs).1]
      rw [hsplit1, hsplit2, ← hα_step]
      ext v
      have hle := Finsupp.single_le_iff.mpr hβp v
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    exact mem_revlexColonSet_iff.mpr ⟨p r hr, hrp_lt, hγp, hstep_eq' ▸ hsum_g⟩
  have hle_depth := ((hI.pow (Fintype.card V - 1)).depth_idealOfVars_quotient_le_of_revlexColonSet
    hIpow_ne_top hγ (hScard ▸ Finset.card_le_card hsub))
  have hzero : (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k)
      (MvPolynomial V k ⧸ I ^ (Fintype.card V - 1))) = 0 := by
    rw [show Fintype.card V - (Fintype.card V - 1) - 1 = 0 by omega] at hle_depth
    exact le_antisymm hle_depth bot_le
  have hm := (hI.pow (Fintype.card V - 1)).isMonomialIdeal
  exact (hm.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero).mpr hzero

/-- **Herzog–Qureshi Stable-Maximal Equivalence (`[HQ 4.2]`)**: for a fully supported
polymatroidal ideal `I` on `[Nonempty V]`, `idealOfVars V k ∈ stableAssociatedPrimes I` if and
only if `linearRelationGraph I` is connected. -/
theorem IsPolymatroidalIdeal.idealOfVars_mem_stableAssociatedPrimes_iff_connected
    {V : Type v} {k : Type u} [Field k] [Finite V] [Nonempty V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I) :
    idealOfVars V k ∈ stableAssociatedPrimes I ↔ (linearRelationGraph I).Connected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (linearRelationGraph I).ConnectedComponent := Fintype.ofFinite _
  constructor
  · intro hmem
    obtain ⟨t, ht1, hm⟩ := mem_stableAssociatedPrimes_iff.mp hmem
    have h0 := ((hI.pow t).isMonomialIdeal.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero).mp
      (hm t le_rfl)
    have hlow := hI.card_connectedComponent_sub_one_le_depth_pow hfull.ne_bot t
    rw [h0] at hlow
    have hcard_le : Fintype.card (linearRelationGraph I).ConnectedComponent ≤ 1 := by
      have := Nat.cast_le.mp hlow; omega
    have hpos : 0 < Fintype.card (linearRelationGraph I).ConnectedComponent := Fintype.card_pos
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mp
      (by rw [Nat.card_eq_fintype_card]; omega)
  · intro hconn
    have hne_top : I ≠ ⊤ := fun htop ↦ by
      have hv := (isFullSupported_iff I).mp hfull (Classical.arbitrary V)
      rw [htop, idealVarSupport_top] at hv
      exact Set.notMem_empty _ hv
    rw [mem_stableAssociatedPrimes_iff_of_mono
      (fun t _ ↦ hI.associatedPrimes_pow_mono (Nat.le_succ t))]
    by_cases hcard1 : Fintype.card V ≤ 1
    · obtain ⟨α, hα⟩ := hI.minimalMonomialExponents_nonempty hfull.ne_bot
      have hdep := hI.depth_idealOfVars_quotient_le_card_support_sub_one hfull hne_top hα
      have hsupp_le : α.support.card ≤ 1 := (Finset.card_le_univ α.support).trans hcard1
      have hzero : (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k)
          (MvPolynomial V k ⧸ I ^ 1)) = 0 := by
        rw [pow_one]
        exact le_antisymm (hdep.trans (by rw [show α.support.card - 1 = 0 by omega]; rfl)) bot_le
      exact ⟨1, le_rfl,
        ((hI.pow 1).isMonomialIdeal.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero).mpr hzero⟩
    · exact ⟨Fintype.card V - 1, by omega,
        hI.idealOfVars_mem_associatedPrimes_pow_of_connected (by omega) hconn⟩

/-- Component-count form of `idealOfVars_mem_stableAssociatedPrimes_iff_connected`: for a fully
supported gcd-free proper polymatroidal ideal `I`, `idealOfVars V k ∈ stableAssociatedPrimes I` if
and only if `linearRelationComponentCount I = 1`. -/
theorem IsPolymatroidalIdeal.idealOfVars_mem_stableAssociatedPrimes_iff_componentCount_eq_one
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I) (hgcd : IsGcdFree I)
    (hne_top : I ≠ ⊤) :
    idealOfVars V k ∈ stableAssociatedPrimes I ↔ linearRelationComponentCount I = 1 := by
  have hnt : Nontrivial V := hgcd.nontrivial_of_ne_top hI.isMonomialIdeal hne_top
  have huniv := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal hI hfull hgcd
  rw [hI.idealOfVars_mem_stableAssociatedPrimes_iff_connected hfull,
    linearRelationComponentCount_eq_card_connectedComponent huniv,
    SimpleGraph.card_connectedComponent_eq_one_iff]

end ConnectednessHQ

end MvPolynomial
