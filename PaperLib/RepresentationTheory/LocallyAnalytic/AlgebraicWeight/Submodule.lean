module

public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Weight

/-!
# Multi-Homogeneous Algebraic Weight Polynomial Submodules

For a commutative ring `E`, an integral torus weight `h : (ι → ℤ) × (ι → ℤ)`, and a subset
`S : Set ι`, this module constructs the multi-homogeneous polynomial submodule
`Representation.algWeightSubmodule E S h` inside `MvPolynomial (ι × Fin 2) E`, establishes its
membership, diagonal-shift, and linear-substitution stability APIs, and constructs the canonical
`E`-linear disjoint tensor product equivalence `Representation.algWeightSubmoduleDisjointEquiv`.

## Main declarations

* `Representation.algWeightSubmodule`, `Representation.algWeightSubmodule_def`,
  `Representation.mem_algWeightSubmodule_iff`
* `Representation.degree_eq_of_mem_algWeightSubmodule_of_mem`,
  `Representation.degree_eq_zero_of_mem_algWeightSubmodule_of_notMem`,
  `Representation.apply_eq_zero_of_mem_algWeightSubmodule_of_notMem`
* `Representation.monomial_mem_algWeightSubmodule`,
  `Representation.mul_mem_algWeightSubmodule_union`,
  `Representation.prod_X_pow_mem_algWeightSubmodule`,
  `Representation.aeval_linear_mem_algWeightSubmodule`
* `Representation.algWeightSubmodule_diagWeightShift`,
  `Representation.algWeightSubmodule_algWeightOfHT_diagWeightShift`
* `Representation.algWeightSubmoduleDisjointEquiv`,
  `Representation.algWeightSubmoduleDisjointEquiv_tmul_coe`
-/

open scoped TensorProduct

public section

namespace Representation

open MvPolynomial

/-! ### Multi-homogeneous polynomial submodules -/

section PolynomialModules

private def partialDeg {ι : Type*} (σ : ι) (d : ι × Fin 2 →₀ ℕ) : ℕ := d (σ, 0) + d (σ, 1)

private lemma partialDeg_add {ι : Type*} (σ : ι) (d₁ d₂ : ι × Fin 2 →₀ ℕ) :
    partialDeg σ (d₁ + d₂) = partialDeg σ d₁ + partialDeg σ d₂ := by
  simp [partialDeg, add_add_add_comm]

private def multiHomogSubmodule {ι : Type*} (E : Type*) [CommRing E] (r : ι → ℕ) :
    Submodule E (MvPolynomial (ι × Fin 2) E) where
  carrier := {P | ∀ d, P.coeff d ≠ 0 → ∀ σ : ι, partialDeg σ d = r σ}
  zero_mem' _ hd := by simp at hd
  add_mem' {P Q} hP hQ d hd σ := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
    by_cases hPd : P.coeff d = 0
    · rw [hPd, zero_add] at hd; exact hQ d hd σ
    · exact hP d hPd σ
  smul_mem' _ {_} hP d hd σ := by
    rw [coeff_smul, smul_eq_mul] at hd; exact hP d (right_ne_zero_of_mul hd) σ

private lemma monomial_mem_multiHomogSubmodule {ι E : Type*} [CommRing E] {r : ι → ℕ}
    {d : ι × Fin 2 →₀ ℕ} (hd : ∀ σ : ι, partialDeg σ d = r σ) (c : E) :
    monomial d c ∈ multiHomogSubmodule E r := by
  classical
  intro d' hd' σ; rw [coeff_monomial] at hd'
  split_ifs at hd' with h
  · subst h; exact hd σ
  · exact (hd' rfl).elim

private lemma one_mem_multiHomogSubmodule_zero {ι E : Type*} [CommRing E] :
    (1 : MvPolynomial (ι × Fin 2) E) ∈ multiHomogSubmodule E 0 :=
  monomial_mem_multiHomogSubmodule (r := 0) (d := 0) (fun _ ↦ rfl) 1

private lemma single_linear_mem_multiHomogSubmodule {ι E : Type*} [CommRing E] [DecidableEq ι]
    (σ : ι) (f : Fin 2 → E) :
    (∑ j : Fin 2, f j • (X (σ, j) : MvPolynomial (ι × Fin 2) E)) ∈
      multiHomogSubmodule E (Pi.single σ 1) := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  change monomial (Finsupp.single (σ, j) 1) 1 ∈ _
  refine monomial_mem_multiHomogSubmodule (fun ν ↦ ?_) 1
  by_cases hν : ν = σ
  · subst hν; fin_cases j <;> simp [partialDeg]
  · simp [partialDeg, hν]

private lemma mul_mem_multiHomogSubmodule {ι E : Type*} [CommRing E] {r₁ r₂ : ι → ℕ}
    {P Q : MvPolynomial (ι × Fin 2) E} (hP : P ∈ multiHomogSubmodule E r₁)
    (hQ : Q ∈ multiHomogSubmodule E r₂) : P * Q ∈ multiHomogSubmodule E (r₁ + r₂) := by
  classical
  intro d hd σ; rw [coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hmem
  rw [← hmem, partialDeg_add, hP d₁ (left_ne_zero_of_mul hne) σ,
    hQ d₂ (right_ne_zero_of_mul hne) σ, Pi.add_apply]

private lemma pow_mem_multiHomogSubmodule {ι E : Type*} [CommRing E] {r : ι → ℕ}
    {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ multiHomogSubmodule E r) :
    ∀ n : ℕ, P ^ n ∈ multiHomogSubmodule E (n • r)
  | 0 => by simpa [zero_smul] using one_mem_multiHomogSubmodule_zero
  | n + 1 => by
    rw [pow_succ, add_smul, one_smul]
    exact mul_mem_multiHomogSubmodule (pow_mem_multiHomogSubmodule hP n) hP

private lemma finset_prod_mem_multiHomogSubmodule {α ι E : Type*} [CommRing E] (s : Finset α)
    (r : α → ι → ℕ) (f : α → MvPolynomial (ι × Fin 2) E)
    (hf : ∀ a ∈ s, f a ∈ multiHomogSubmodule E (r a)) :
    ∏ a ∈ s, f a ∈ multiHomogSubmodule E (∑ a ∈ s, r a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_multiHomogSubmodule_zero
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_multiHomogSubmodule (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_support_single_eq_partialDeg {ι : Type*} [DecidableEq ι]
    (d : ι × Fin 2 →₀ ℕ) (σ : ι) :
    (∑ p ∈ d.support, (d p • (Pi.single p.1 1 : ι → ℕ)) σ) = partialDeg σ d := by
  classical
  have hsub := Finset.sum_subset (s₁ := d.support)
    (s₂ := d.support ∪ ({(σ, 0), (σ, 1)} : Finset (ι × Fin 2))) Finset.subset_union_left
    (f := fun p ↦ (d p • (Pi.single p.1 1 : ι → ℕ)) σ) fun p _ hp ↦ by
      rw [Finsupp.mem_support_iff, not_not] at hp; simp [hp]
  have hsup := Finset.sum_subset (s₁ := ({(σ, 0), (σ, 1)} : Finset (ι × Fin 2)))
    (s₂ := d.support ∪ ({(σ, 0), (σ, 1)} : Finset (ι × Fin 2))) Finset.subset_union_right
    (f := fun p ↦ (d p • (Pi.single p.1 1 : ι → ℕ)) σ) fun ⟨τ, j⟩ _ hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      by_cases hτ : σ = τ
      · subst hτ; fin_cases j <;> [exact (hp.1 rfl).elim; exact (hp.2 rfl).elim]
      · simp [hτ]
  rw [hsub, ← hsup, Finset.sum_pair (fun h ↦ by injection h with _ h2; exact Fin.zero_ne_one h2)]
  simp [partialDeg]

private lemma aeval_mem_multiHomogSubmodule {ι E : Type*} [CommRing E] [DecidableEq ι]
    (f : ι × Fin 2 → MvPolynomial (ι × Fin 2) E)
    (hf : ∀ p : ι × Fin 2, f p ∈ multiHomogSubmodule E (Pi.single p.1 1))
    {r : ι → ℕ} {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ multiHomogSubmodule E r) :
    aeval f P ∈ multiHomogSubmodule E r := by
  classical
  rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun d hd ↦ ?_
  rw [aeval_monomial, algebraMap_eq, ← smul_eq_C_mul]; refine Submodule.smul_mem _ _ ?_
  have hprod := finset_prod_mem_multiHomogSubmodule d.support _ _ fun p _ ↦
    pow_mem_multiHomogSubmodule (hf p) (d p)
  have hsum : (∑ p ∈ d.support, d p • (Pi.single p.1 1 : ι → ℕ)) = r := by
    ext σ; rw [Finset.sum_apply, sum_support_single_eq_partialDeg, hP d (mem_support_iff.mp hd) σ]
  rwa [hsum] at hprod

private noncomputable def symDegProfile {ι : Type*} (S : Set ι) (h : (ι → ℤ) × (ι → ℤ))
    (σ : ι) : ℕ := by classical exact if σ ∈ S then (h.1 σ - h.2 σ).toNat else 0

/-- The **multi-embedding algebraic weight submodule** $\mathrm{alg}(h_S)$ of
`MvPolynomial (ι × Fin 2) E`, consisting of polynomials homogeneous of total degree
`(h.1 σ - h.2 σ).toNat` in `(X (σ, 0), X (σ, 1))` for `σ ∈ S` and of degree `0` outside `S`. -/
noncomputable def algWeightSubmodule {ι : Type*} (E : Type*) [CommRing E] (S : Set ι)
    (h : (ι → ℤ) × (ι → ℤ)) : Submodule E (MvPolynomial (ι × Fin 2) E) where
  carrier := {P | ∀ d, P.coeff d ≠ 0 →
    (∀ σ ∈ S, d (σ, 0) + d (σ, 1) = (h.1 σ - h.2 σ).toNat) ∧
    (∀ σ ∉ S, d (σ, 0) + d (σ, 1) = 0)}
  zero_mem' _ hd := by simp at hd
  add_mem' {P Q} hP hQ d hd := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
    by_cases hPd : P.coeff d = 0
    · rw [hPd, zero_add] at hd; exact hQ d hd
    · exact hP d hPd
  smul_mem' _ {_} hP d hd := by
    rw [coeff_smul, smul_eq_mul] at hd; exact hP d (right_ne_zero_of_mul hd)

lemma algWeightSubmodule_def {ι : Type*} (E : Type*) [CommRing E] (S : Set ι)
    (h : (ι → ℤ) × (ι → ℤ)) : (algWeightSubmodule E S h : Set (MvPolynomial (ι × Fin 2) E)) =
      {P | ∀ d, P.coeff d ≠ 0 →
        (∀ σ ∈ S, d (σ, 0) + d (σ, 1) = (h.1 σ - h.2 σ).toNat) ∧
        (∀ σ ∉ S, d (σ, 0) + d (σ, 1) = 0)} := by rfl

@[simp, grind =] lemma mem_algWeightSubmodule_iff {ι E : Type*} [CommRing E] {S : Set ι}
    {h : (ι → ℤ) × (ι → ℤ)} {P : MvPolynomial (ι × Fin 2) E} :
    P ∈ algWeightSubmodule E S h ↔ ∀ d, P.coeff d ≠ 0 →
      (∀ σ ∈ S, d (σ, 0) + d (σ, 1) = (h.1 σ - h.2 σ).toNat) ∧
      (∀ σ ∉ S, d (σ, 0) + d (σ, 1) = 0) := by rfl

private lemma algWeightSubmodule_eq_multiHomog {ι : Type*} (E : Type*) [CommRing E] (S : Set ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    algWeightSubmodule E S h = multiHomogSubmodule E (symDegProfile S h) := by
  classical
  ext P; change P ∈ algWeightSubmodule E S h ↔
    ∀ d, P.coeff d ≠ 0 → ∀ σ : ι, partialDeg σ d = symDegProfile S h σ
  rw [mem_algWeightSubmodule_iff]
  refine ⟨fun hP d hd σ ↦ ?_, fun hP d hd ↦ ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩⟩
  · by_cases hσ : σ ∈ S <;> simp [partialDeg, symDegProfile, hσ, (hP d hd).1, (hP d hd).2]
  · simpa [partialDeg, symDegProfile, hσ] using hP d hd σ
  · simpa [partialDeg, symDegProfile, hσ] using hP d hd σ

/-- Partial total degree at `σ ∈ S` of a nonzero-coefficient multi-index in
`algWeightSubmodule E S h`. -/
lemma degree_eq_of_mem_algWeightSubmodule_of_mem {ι E : Type*} [CommRing E] {S : Set ι}
    {h : (ι → ℤ) × (ι → ℤ)} {P : MvPolynomial (ι × Fin 2) E}
    (hP : P ∈ algWeightSubmodule E S h) {d : ι × Fin 2 →₀ ℕ} (hd : P.coeff d ≠ 0)
    {σ : ι} (hσ : σ ∈ S) : d (σ, 0) + d (σ, 1) = (h.1 σ - h.2 σ).toNat := (hP d hd).1 σ hσ

/-- Vanishing of partial total degree at `σ ∉ S` for a nonzero-coefficient multi-index in
`algWeightSubmodule E S h`. -/
lemma degree_eq_zero_of_mem_algWeightSubmodule_of_notMem {ι E : Type*} [CommRing E] {S : Set ι}
    {h : (ι → ℤ) × (ι → ℤ)} {P : MvPolynomial (ι × Fin 2) E}
    (hP : P ∈ algWeightSubmodule E S h) {d : ι × Fin 2 →₀ ℕ} (hd : P.coeff d ≠ 0)
    {σ : ι} (hσ : σ ∉ S) : d (σ, 0) + d (σ, 1) = 0 := (hP d hd).2 σ hσ

/-- Vanishing of individual exponents `d (σ, i)` at `σ ∉ S` for `P ∈ algWeightSubmodule E S h`. -/
lemma apply_eq_zero_of_mem_algWeightSubmodule_of_notMem {ι E : Type*} [CommRing E] {S : Set ι}
    {h : (ι → ℤ) × (ι → ℤ)} {P : MvPolynomial (ι × Fin 2) E}
    (hP : P ∈ algWeightSubmodule E S h) {d : ι × Fin 2 →₀ ℕ} (hd : P.coeff d ≠ 0)
    {σ : ι} (hσ : σ ∉ S) (i : Fin 2) : d (σ, i) = 0 := by
  have hsum := degree_eq_zero_of_mem_algWeightSubmodule_of_notMem hP hd hσ
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

/-- Membership criterion for a monomial `monomial d c` in `algWeightSubmodule E S h`. -/
lemma monomial_mem_algWeightSubmodule {ι E : Type*} [CommRing E] {S : Set ι}
    {h : (ι → ℤ) × (ι → ℤ)} {d : ι × Fin 2 →₀ ℕ}
    (hmem : ∀ σ ∈ S, d (σ, 0) + d (σ, 1) = (h.1 σ - h.2 σ).toNat)
    (hnotMem : ∀ σ ∉ S, d (σ, 0) + d (σ, 1) = 0) (c : E) :
    monomial d c ∈ algWeightSubmodule E S h := by
  classical
  rw [algWeightSubmodule_eq_multiHomog]; refine monomial_mem_multiHomogSubmodule (fun σ ↦ ?_) c
  by_cases hσ : σ ∈ S <;> simp [partialDeg, symDegProfile, hσ, hmem, hnotMem]

lemma C_mem_algWeightSubmodule_zero {ι E : Type*} [CommRing E] (S : Set ι) (c : E) :
    C c ∈ algWeightSubmodule E S 0 := by
  simpa only [monomial_zero'] using
    monomial_mem_algWeightSubmodule (S := S) (h := 0) (d := 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) c

lemma C_mem_algWeightSubmodule_empty {ι E : Type*} [CommRing E] (h : (ι → ℤ) × (ι → ℤ))
    (c : E) : C c ∈ algWeightSubmodule E (∅ : Set ι) h := by
  simpa only [monomial_zero'] using monomial_mem_algWeightSubmodule (S := ∅) (h := h) (d := 0)
    (fun _ hσ ↦ False.elim hσ) (fun _ _ ↦ rfl) c

private lemma symDegProfile_add_of_disjoint {ι : Type*} {S₁ S₂ : Set ι} (hdisj : Disjoint S₁ S₂)
    (h : (ι → ℤ) × (ι → ℤ)) :
    symDegProfile S₁ h + symDegProfile S₂ h = symDegProfile (S₁ ∪ S₂) h := by
  classical
  ext σ; simp only [Pi.add_apply, symDegProfile, Set.mem_union]
  by_cases h1 : σ ∈ S₁
  · simp [h1, Set.disjoint_left.mp hdisj h1]
  · by_cases h2 : σ ∈ S₂ <;> simp [h1, h2]

/-- Polynomial multiplication maps `algWeightSubmodule E S₁ h` and `algWeightSubmodule E S₂ h`
into `algWeightSubmodule E (S₁ ∪ S₂) h` whenever `S₁` and `S₂` are disjoint. -/
lemma mul_mem_algWeightSubmodule_union {ι E : Type*} [CommRing E] {S₁ S₂ : Set ι}
    (hdisj : Disjoint S₁ S₂) {h : (ι → ℤ) × (ι → ℤ)} {P Q : MvPolynomial (ι × Fin 2) E}
    (hP : P ∈ algWeightSubmodule E S₁ h) (hQ : Q ∈ algWeightSubmodule E S₂ h) :
    P * Q ∈ algWeightSubmodule E (S₁ ∪ S₂) h := by
  rw [algWeightSubmodule_eq_multiHomog] at hP hQ ⊢
  exact symDegProfile_add_of_disjoint hdisj h ▸ mul_mem_multiHomogSubmodule hP hQ

/-- For any `S : Finset ι` and `i : Fin 2`,
$\prod_{\sigma \in S} X_{\sigma, i}^{(h_{1,\sigma} - h_{2,\sigma})_+} \in \mathrm{alg}(h_S)$. -/
lemma prod_X_pow_mem_algWeightSubmodule {ι E : Type*} [CommRing E] (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) (i : Fin 2) :
    (∏ σ ∈ S, (X (σ, i) : MvPolynomial (ι × Fin 2) E) ^ (h.1 σ - h.2 σ).toNat) ∈
      algWeightSubmodule E (↑S : Set ι) h := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using C_mem_algWeightSubmodule_empty h (1 : E)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.coe_insert, Set.insert_eq]
    refine mul_mem_algWeightSubmodule_union (Set.disjoint_singleton_left.mpr ha) ?_ ih
    rw [X_pow_eq_monomial]; refine monomial_mem_algWeightSubmodule (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_) 1
    · rw [Set.mem_singleton_iff.mp hσ]; fin_cases i <;> simp
    · simp [show σ ≠ a from fun heq ↦ hσ (Set.mem_singleton_iff.mpr heq)]

/-- Any coordinate-wise linear variable substitution
`X (σ, i) ↦ ∑ j, c (σ, i) j • X (σ, j)` preserves `algWeightSubmodule E S h`. -/
lemma aeval_linear_mem_algWeightSubmodule {ι E : Type*} [CommRing E]
    (c : ι × Fin 2 → Fin 2 → E) {S : Set ι} {h : (ι → ℤ) × (ι → ℤ)}
    {P : MvPolynomial (ι × Fin 2) E} (hP : P ∈ algWeightSubmodule E S h) :
    aeval (fun p : ι × Fin 2 ↦ ∑ j : Fin 2, c p j • (X (p.1, j) : MvPolynomial (ι × Fin 2) E)) P ∈
      algWeightSubmodule E S h := by
  classical
  rw [algWeightSubmodule_eq_multiHomog] at hP ⊢
  exact aeval_mem_multiHomogSubmodule _ (fun p ↦ single_linear_mem_multiHomogSubmodule p.1 _) hP

@[simp, grind =] lemma algWeightSubmodule_diagWeightShift {ι : Type*} (E : Type*) [CommRing E]
    (S : Set ι) (h : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) :
    algWeightSubmodule E S (diagWeightShift h m) = algWeightSubmodule E S h := by
  ext P; simp [mem_algWeightSubmodule_iff, add_sub_add_right_eq_sub]

@[simp, grind =] lemma algWeightSubmodule_algWeightOfHT_diagWeightShift {ι : Type*} (E : Type*)
    [CommRing E] (S : Set ι) (k : (ι → ℤ) × (ι → ℤ)) (n : ι → ℤ) :
    algWeightSubmodule E S (algWeightOfHT S (diagWeightShift k n)) =
      algWeightSubmodule E S (algWeightOfHT S k) := by
  ext P; simp only [mem_algWeightSubmodule_iff]
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦
    and_congr_left' (forall₂_congr fun σ hσ ↦ ?_)
  rw [show (algWeightOfHT S (diagWeightShift k n)).1 σ -
      (algWeightOfHT S (diagWeightShift k n)).2 σ =
      (algWeightOfHT S k).1 σ - (algWeightOfHT S k).2 σ by
    simp only [algWeightOfHT_fst_of_mem _ hσ, algWeightOfHT_snd_of_mem _ hσ,
      diagWeightShift_fst, diagWeightShift_snd]; ring]

end PolynomialModules

/-! ### `E`-linear disjoint tensor product equivalence -/

section DisjointSubmoduleEquiv

private lemma multiHomogSubmodule_induction {ι E : Type*} [CommRing E] {r : ι → ℕ}
    {motive : multiHomogSubmodule E r → Prop} (h0 : motive 0)
    (hmon : ∀ (d : ι × Fin 2 →₀ ℕ) (hd : ∀ σ, partialDeg σ d = r σ) (c : E),
      motive ⟨monomial d c, monomial_mem_multiHomogSubmodule hd c⟩)
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (x : multiHomogSubmodule E r) : motive x := by
  classical
  have hx : x = ∑ d ∈ x.1.support.attach,
      ⟨monomial d.1 (x.1.coeff d.1),
        monomial_mem_multiHomogSubmodule (x.2 d.1 (mem_support_iff.mp d.2)) _⟩ := by
    apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
    exact x.1.as_sum.trans (Finset.sum_attach x.1.support fun d ↦ monomial d (x.1.coeff d)).symm
  rw [hx]
  exact Finset.sum_induction _ motive hadd h0 fun d _ ↦
    hmon d.1 (x.2 d.1 (mem_support_iff.mp d.2)) _

private lemma splitFilter_fst_mem {ι E : Type*} [CommRing E]
    {S₁ S₂ : Set ι} [DecidablePred (· ∈ S₁)] (hdisj : Disjoint S₁ S₂) {r₁ r₂ : ι → ℕ}
    (hr₁ : ∀ σ ∉ S₁, r₁ σ = 0) (hr₂ : ∀ σ ∉ S₂, r₂ σ = 0)
    {d : ι × Fin 2 →₀ ℕ} (hd : ∀ σ, partialDeg σ d = r₁ σ + r₂ σ) :
    monomial (d.filter fun p ↦ p.1 ∈ S₁) (1 : E) ∈ multiHomogSubmodule E r₁ :=
  monomial_mem_multiHomogSubmodule (fun σ ↦ by
    by_cases hσ : σ ∈ S₁
    · have hsum := hd σ; rw [hr₂ σ (Set.disjoint_left.mp hdisj hσ), add_zero] at hsum
      simpa [partialDeg, hσ] using hsum
    · simp [partialDeg, hσ, hr₁ σ hσ]) 1

private lemma splitFilter_snd_mem {ι E : Type*} [CommRing E]
    {S₁ S₂ : Set ι} [DecidablePred (· ∈ S₁)] (hdisj : Disjoint S₁ S₂) {r₁ r₂ : ι → ℕ}
    (hr₁ : ∀ σ ∉ S₁, r₁ σ = 0) (hr₂ : ∀ σ ∉ S₂, r₂ σ = 0)
    {d : ι × Fin 2 →₀ ℕ} (hd : ∀ σ, partialDeg σ d = r₁ σ + r₂ σ) :
    monomial (d.filter fun p ↦ p.1 ∉ S₁) (1 : E) ∈ multiHomogSubmodule E r₂ :=
  monomial_mem_multiHomogSubmodule (fun σ ↦ by
    by_cases hσ : σ ∈ S₁
    · simp [partialDeg, hσ, hr₂ σ (Set.disjoint_left.mp hdisj hσ)]
    · have hsum := hd σ; rw [hr₁ σ hσ, zero_add] at hsum
      simpa [partialDeg, hσ] using hsum) 1

private noncomputable def multiHomogSplitBasis {ι E : Type*} [CommRing E]
    {S₁ S₂ : Set ι} [DecidablePred (· ∈ S₁)] (hdisj : Disjoint S₁ S₂) {r₁ r₂ : ι → ℕ}
    (hr₁ : ∀ σ ∉ S₁, r₁ σ = 0) (hr₂ : ∀ σ ∉ S₂, r₂ σ = 0) (d : ι × Fin 2 →₀ ℕ) :
    multiHomogSubmodule E r₁ ⊗[E] multiHomogSubmodule E r₂ := by
  classical
  exact if hd : ∀ σ, partialDeg σ d = r₁ σ + r₂ σ then
    (⟨monomial (d.filter fun p ↦ p.1 ∈ S₁) 1, splitFilter_fst_mem hdisj hr₁ hr₂ hd⟩ : _) ⊗ₜ[E]
    (⟨monomial (d.filter fun p ↦ p.1 ∉ S₁) 1, splitFilter_snd_mem hdisj hr₁ hr₂ hd⟩ : _)
  else 0

private lemma multiHomogSplitBasis_of_forall {ι E : Type*} [CommRing E]
    {S₁ S₂ : Set ι} [DecidablePred (· ∈ S₁)] (hdisj : Disjoint S₁ S₂) {r₁ r₂ : ι → ℕ}
    (hr₁ : ∀ σ ∉ S₁, r₁ σ = 0) (hr₂ : ∀ σ ∉ S₂, r₂ σ = 0)
    {d : ι × Fin 2 →₀ ℕ} (hd : ∀ σ, partialDeg σ d = r₁ σ + r₂ σ) :
    multiHomogSplitBasis (E := E) hdisj hr₁ hr₂ d =
      (⟨monomial (d.filter fun p ↦ p.1 ∈ S₁) 1, splitFilter_fst_mem hdisj hr₁ hr₂ hd⟩ : _) ⊗ₜ[E]
      (⟨monomial (d.filter fun p ↦ p.1 ∉ S₁) 1, splitFilter_snd_mem hdisj hr₁ hr₂ hd⟩ : _) := by
  classical simp [multiHomogSplitBasis, hd]

private noncomputable def multiHomogMulMap {ι E : Type*} [CommRing E] (r₁ r₂ : ι → ℕ) :
    (multiHomogSubmodule E r₁ ⊗[E] multiHomogSubmodule E r₂) →ₗ[E]
      multiHomogSubmodule E (r₁ + r₂) :=
  _root_.TensorProduct.lift
    { toFun x :=
        { toFun y := ⟨x.1 * y.1, mul_mem_multiHomogSubmodule x.2 y.2⟩
          map_add' y₁ y₂ := Subtype.ext (mul_add x.1 y₁.1 y₂.1)
          map_smul' c y := Subtype.ext (mul_smul_comm c x.1 y.1) }
      map_add' x₁ x₂ := by ext y : 2; exact add_mul x₁.1 x₂.1 y.1
      map_smul' c x := by ext y : 2; exact smul_mul_assoc c x.1 y.1 }

private noncomputable def multiHomogDisjointEquiv {ι E : Type*} [CommRing E]
    {S₁ S₂ : Set ι} [DecidablePred (· ∈ S₁)] (hdisj : Disjoint S₁ S₂) {r₁ r₂ : ι → ℕ}
    (hr₁ : ∀ σ ∉ S₁, r₁ σ = 0) (hr₂ : ∀ σ ∉ S₂, r₂ σ = 0) :
    (multiHomogSubmodule E r₁ ⊗[E] multiHomogSubmodule E r₂) ≃ₗ[E]
      multiHomogSubmodule E (r₁ + r₂) :=
  LinearEquiv.ofLinearMap (multiHomogMulMap r₁ r₂)
    ((Finsupp.linearCombination E (multiHomogSplitBasis hdisj hr₁ hr₂)).comp
      ((AddMonoidAlgebra.coeffLinearEquiv E).toLinearMap.comp
        (multiHomogSubmodule E (r₁ + r₂)).subtype))
    (by
      classical
      ext P : 1; apply Subtype.ext
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      change (multiHomogMulMap (E := E) r₁ r₂
        (Finsupp.linearCombination E (multiHomogSplitBasis hdisj hr₁ hr₂) P.1.coeff)).1 = P.1
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      conv_rhs => rw [P.1.as_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdeg := P.2 d (Finsupp.mem_support_iff.mp hd)
      rw [map_smul, SetLike.val_smul, multiHomogSplitBasis_of_forall hdisj hr₁ hr₂ hdeg]
      change P.1.coeff d • (monomial (d.filter fun p ↦ p.1 ∈ S₁) 1 *
        monomial (d.filter fun p ↦ p.1 ∉ S₁) 1) = monomial d (P.1.coeff d)
      rw [monomial_mul_monomial, mul_one, Finsupp.filter_add_filter_not, smul_monomial,
        smul_eq_mul, mul_one])
    (by
      classical
      let invF : multiHomogSubmodule E (r₁ + r₂) →ₗ[E]
          (multiHomogSubmodule E r₁ ⊗[E] multiHomogSubmodule E r₂) :=
        (Finsupp.linearCombination E (multiHomogSplitBasis hdisj hr₁ hr₂)).comp
          ((AddMonoidAlgebra.coeffLinearEquiv E).toLinearMap.comp
            (multiHomogSubmodule E (r₁ + r₂)).subtype)
      change invF.comp (multiHomogMulMap (E := E) r₁ r₂) = LinearMap.id
      apply _root_.TensorProduct.ext'; intro x y
      refine multiHomogSubmodule_induction
        (motive := fun x' ↦ invF (multiHomogMulMap r₁ r₂ (x' ⊗ₜ[E] y)) = x' ⊗ₜ[E] y)
        (by simp) (fun d₁ hd₁ c₁ ↦ ?_)
        (fun a b ha hb ↦ by rw [_root_.TensorProduct.add_tmul, map_add, map_add, ha, hb]) x
      refine multiHomogSubmodule_induction
        (motive := fun y' ↦ invF (multiHomogMulMap r₁ r₂
          (⟨monomial d₁ c₁, monomial_mem_multiHomogSubmodule hd₁ c₁⟩ ⊗ₜ[E] y')) =
            ⟨monomial d₁ c₁, monomial_mem_multiHomogSubmodule hd₁ c₁⟩ ⊗ₜ[E] y')
        (by simp) (fun d₂ hd₂ c₂ ↦ ?_)
        (fun a b ha hb ↦ by rw [_root_.TensorProduct.tmul_add, map_add, map_add, ha, hb]) y
      have hf1 : (d₁ + d₂).filter (fun p ↦ p.1 ∈ S₁) = d₁ := by
        ext ⟨σ, j⟩; by_cases hσ : σ ∈ S₁
        · have h0 : d₂ (σ, j) = 0 := by
            have := hd₂ σ; rw [hr₂ σ (Set.disjoint_left.mp hdisj hσ), partialDeg] at this
            fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
          simp [hσ, h0]
        · have h0 : d₁ (σ, j) = 0 := by
            have := hd₁ σ; rw [hr₁ σ hσ, partialDeg] at this
            fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
          simp [hσ, h0]
      have hf2 : (d₁ + d₂).filter (fun p ↦ p.1 ∉ S₁) = d₂ := by
        have htot := Finsupp.filter_add_filter_not (d₁ + d₂) (fun p ↦ p.1 ∈ S₁)
        rw [hf1] at htot; exact add_left_cancel htot
      have hdeg12 : ∀ σ, partialDeg σ (d₁ + d₂) = r₁ σ + r₂ σ := fun σ ↦ by
        rw [partialDeg_add, hd₁ σ, hd₂ σ]
      change Finsupp.linearCombination E (multiHomogSplitBasis hdisj hr₁ hr₂)
        (monomial d₁ c₁ * monomial d₂ c₂).coeff = _
      have hcoeff : (monomial d₁ c₁ * monomial d₂ c₂).coeff =
          Finsupp.single (d₁ + d₂) (c₁ * c₂) := by
        rw [monomial_mul_monomial]; ext d; simp [coeff_monomial, Finsupp.single_apply, eq_comm]
      rw [hcoeff, Finsupp.linearCombination_single,
        multiHomogSplitBasis_of_forall hdisj hr₁ hr₂ hdeg12]
      simp only [hf1, hf2]
      rw [mul_smul, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.smul_tmul,
        _root_.TensorProduct.smul_tmul']
      congr 1 <;> apply Subtype.ext <;> simp [smul_monomial])

/-- Canonical `E`-linear equivalence identifying the tensor product
`algWeightSubmodule E (↑S₁) h ⊗[E] algWeightSubmodule E (↑S₂) h` with
`algWeightSubmodule E (↑(S₁ ∪ S₂)) h` via polynomial multiplication when `S₁` and `S₂` are
disjoint finite subsets. -/
noncomputable def algWeightSubmoduleDisjointEquiv {ι E : Type*} [DecidableEq ι] [CommRing E]
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) (h : (ι → ℤ) × (ι → ℤ)) :
    (algWeightSubmodule E (↑S₁ : Set ι) h ⊗[E] algWeightSubmodule E (↑S₂ : Set ι) h) ≃ₗ[E]
      algWeightSubmodule E (↑(S₁ ∪ S₂) : Set ι) h :=
  ((_root_.TensorProduct.congr
      (LinearEquiv.ofEq _ _ (algWeightSubmodule_eq_multiHomog E (↑S₁ : Set ι) h))
      (LinearEquiv.ofEq _ _ (algWeightSubmodule_eq_multiHomog E (↑S₂ : Set ι) h))).trans
    (multiHomogDisjointEquiv (Finset.disjoint_coe.mpr hdisj)
      (fun σ hσ ↦ by classical simp [symDegProfile, hσ])
      (fun σ hσ ↦ by classical simp [symDegProfile, hσ]))).trans
    (LinearEquiv.ofEq _ _ (by
      rw [Finset.coe_union, symDegProfile_add_of_disjoint (Finset.disjoint_coe.mpr hdisj) h,
        ← algWeightSubmodule_eq_multiHomog]))

/-- On pure tensors, `algWeightSubmoduleDisjointEquiv` acts by polynomial multiplication in
`MvPolynomial (ι × Fin 2) E`. -/
@[simp, grind =] lemma algWeightSubmoduleDisjointEquiv_tmul_coe {ι E : Type*} [DecidableEq ι]
    [CommRing E] {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) (h : (ι → ℤ) × (ι → ℤ))
    (P : algWeightSubmodule E (↑S₁ : Set ι) h) (Q : algWeightSubmodule E (↑S₂ : Set ι) h) :
    (algWeightSubmoduleDisjointEquiv hdisj h (P ⊗ₜ[E] Q)).1 = P.1 * Q.1 := by
  simp [algWeightSubmoduleDisjointEquiv, multiHomogDisjointEquiv, multiHomogMulMap]

end DisjointSubmoduleEquiv

end Representation
