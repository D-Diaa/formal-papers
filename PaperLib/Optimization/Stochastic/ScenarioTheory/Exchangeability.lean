module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ghost-Sample Exchangeability Moment Bounds for Scenario Selection

Selection-rule locality (`restrictSample`, `IsFeasibleRule`, `IsPermutationInvariant`,
`IsLocalRule`, `IsCompressionSet`, `supportSamples`) and the Campi–Garatti / Paccagnan–Campi
ghost-sample exchangeability moment formulas on product probability spaces `Measure.pi`.

## Main definitions

- `PaperLib.ScenarioTheory.restrictSample`, `PaperLib.ScenarioTheory.IsFeasibleRule`,
  `PaperLib.ScenarioTheory.IsPermutationInvariant`, `PaperLib.ScenarioTheory.IsLocalRule`,
  `PaperLib.ScenarioTheory.IsCompressionSet`, `PaperLib.ScenarioTheory.supportSamples`.

## Main results

- `PaperLib.ScenarioTheory.isLocalRule_embedding`,
  `PaperLib.ScenarioTheory.isCompressionSet_of_subset`,
  `PaperLib.ScenarioTheory.supportSamples_subset_of_isCompressionSet`: selection-rule locality API.
- `PaperLib.ScenarioTheory.integral_one_sub_pow_eq_of_isLocalRule`,
  `PaperLib.ScenarioTheory.integral_one_sub_pow_eq_of_supportSamples`,
  `PaperLib.ScenarioTheory.le_integral_one_sub_pow_of_isLocalRule`: exchangeability moment formulas.

## References

- M. C. Campi and S. Garatti, *The Exact Feasibility of Randomized Solutions of Uncertain Convex
  Programs*, SIAM Journal on Optimization (2008), DOI `10.1137/07069821x`.
- M. C. Campi and S. Garatti, *Introduction to the Scenario Approach*, SIAM (2018),
  DOI `10.1137/1.9781611975444`.
-/

public section

namespace PaperLib.ScenarioTheory

open MeasureTheory

section ExchangeabilityMoments

/-- Restrict `ω : Fin l → Δ` to a finite subset `S : Finset (Fin l)` in increasing order. -/
def restrictSample {Δ : Type*} {l : ℕ} (ω : Fin l → Δ) (S : Finset (Fin l)) : Fin S.card → Δ :=
  fun j ↦ ω (S.orderEmbOfFin rfl j)

lemma restrictSample_def {Δ : Type*} {l : ℕ} (ω : Fin l → Δ) (S : Finset (Fin l)) :
    restrictSample ω S = fun j ↦ ω (S.orderEmbOfFin rfl j) := by rfl

@[simp, grind =]
lemma restrictSample_apply {Δ : Type*} {l : ℕ} (ω : Fin l → Δ) (S : Finset (Fin l))
    (j : Fin S.card) : restrictSample ω S j = ω (S.orderEmbOfFin rfl j) := by rfl

/-- Feasibility of a selection rule `sel` with respect to constraint sets `C : Δ → Set E`. -/
def IsFeasibleRule {Δ E : Type*} (C : Δ → Set E) (sel : ∀ l : ℕ, (Fin l → Δ) → E) : Prop :=
  ∀ l (δ : Fin l → Δ) (i : Fin l), sel l δ ∈ C (δ i)

lemma isFeasibleRule_def {Δ E : Type*} (C : Δ → Set E) (sel : ∀ l : ℕ, (Fin l → Δ) → E) :
    IsFeasibleRule C sel = (∀ l (δ : Fin l → Δ) (i : Fin l), sel l δ ∈ C (δ i)) := by rfl

@[grind =]
lemma isFeasibleRule_iff {Δ E : Type*} {C : Δ → Set E} {sel : ∀ l : ℕ, (Fin l → Δ) → E} :
    IsFeasibleRule C sel ↔ ∀ l (δ : Fin l → Δ) (i : Fin l), sel l δ ∈ C (δ i) := Iff.rfl

/-- Permutation invariance of `sel : ∀ l, (Fin l → Δ) → E`. -/
def IsPermutationInvariant {Δ E : Type*} (sel : ∀ l : ℕ, (Fin l → Δ) → E) : Prop :=
  ∀ l (δ : Fin l → Δ) (σ : Equiv.Perm (Fin l)), sel l (δ ∘ σ) = sel l δ

lemma isPermutationInvariant_def {Δ E : Type*} (sel : ∀ l : ℕ, (Fin l → Δ) → E) :
    IsPermutationInvariant sel =
      (∀ l (δ : Fin l → Δ) (σ : Equiv.Perm (Fin l)), sel l (δ ∘ σ) = sel l δ) := by rfl

@[grind =]
lemma isPermutationInvariant_iff {Δ E : Type*} {sel : ∀ l : ℕ, (Fin l → Δ) → E} :
    IsPermutationInvariant sel ↔
      ∀ l (δ : Fin l → Δ) (σ : Equiv.Perm (Fin l)), sel l (δ ∘ σ) = sel l δ := Iff.rfl

/-- Prefix locality (consistency) of `sel` under adjoining constraints satisfied by the prefix
decision `sel l₁ (fun i ↦ δ (Fin.castAdd l₂ i))`. -/
def IsLocalRule {Δ E : Type*} (C : Δ → Set E) (sel : ∀ l : ℕ, (Fin l → Δ) → E) : Prop :=
  ∀ (l₁ l₂ : ℕ) (δ : Fin (l₁ + l₂) → Δ),
    (∀ j : Fin (l₁ + l₂), sel l₁ (fun i ↦ δ (Fin.castAdd l₂ i)) ∈ C (δ j)) →
    sel l₁ (fun i ↦ δ (Fin.castAdd l₂ i)) = sel (l₁ + l₂) δ

lemma isLocalRule_def {Δ E : Type*} (C : Δ → Set E) (sel : ∀ l : ℕ, (Fin l → Δ) → E) :
    IsLocalRule C sel = (∀ (l₁ l₂ : ℕ) (δ : Fin (l₁ + l₂) → Δ),
      (∀ j : Fin (l₁ + l₂), sel l₁ (fun i ↦ δ (Fin.castAdd l₂ i)) ∈ C (δ j)) →
      sel l₁ (fun i ↦ δ (Fin.castAdd l₂ i)) = sel (l₁ + l₂) δ) := by rfl

@[grind =]
lemma isLocalRule_iff {Δ E : Type*} {C : Δ → Set E} {sel : ∀ l : ℕ, (Fin l → Δ) → E} :
    IsLocalRule C sel ↔ ∀ (l₁ l₂ : ℕ) (δ : Fin (l₁ + l₂) → Δ),
      (∀ j : Fin (l₁ + l₂), sel l₁ (fun i ↦ δ (Fin.castAdd l₂ i)) ∈ C (δ j)) →
      sel l₁ (fun i ↦ δ (Fin.castAdd l₂ i)) = sel (l₁ + l₂) δ := Iff.rfl

/-- `S` is a compression set of `sel` at `ω` if `sel` on `restrictSample ω S` equals `sel l ω`. -/
def IsCompressionSet {Δ E : Type*} (sel : ∀ l : ℕ, (Fin l → Δ) → E)
    {l : ℕ} (ω : Fin l → Δ) (S : Finset (Fin l)) : Prop :=
  sel S.card (restrictSample ω S) = sel l ω

lemma isCompressionSet_def {Δ E : Type*} (sel : ∀ l : ℕ, (Fin l → Δ) → E)
    {l : ℕ} (ω : Fin l → Δ) (S : Finset (Fin l)) :
    IsCompressionSet sel ω S = (sel S.card (restrictSample ω S) = sel l ω) := by rfl

@[simp, grind =]
lemma isCompressionSet_iff {Δ E : Type*} {sel : ∀ l : ℕ, (Fin l → Δ) → E}
    {l : ℕ} {ω : Fin l → Δ} {S : Finset (Fin l)} :
    IsCompressionSet sel ω S ↔ sel S.card (restrictSample ω S) = sel l ω := Iff.rfl

/-- Support samples of `sel` at `ω`: indices whose removal alters the output of `sel`. -/
noncomputable def supportSamples {Δ E : Type*} (sel : ∀ l : ℕ, (Fin l → Δ) → E)
    {l : ℕ} (ω : Fin l → Δ) : Finset (Fin l) :=
  @Finset.filter (Fin l)
    (fun i ↦ sel (Finset.univ.erase i).card (restrictSample ω (Finset.univ.erase i)) ≠ sel l ω)
    (Classical.decPred _) Finset.univ

lemma supportSamples_def {Δ E : Type*} (sel : ∀ l : ℕ, (Fin l → Δ) → E)
    {l : ℕ} (ω : Fin l → Δ) :
    supportSamples sel ω = @Finset.filter (Fin l)
      (fun i ↦ sel (Finset.univ.erase i).card (restrictSample ω (Finset.univ.erase i)) ≠ sel l ω)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_supportSamples_iff {Δ E : Type*} {sel : ∀ l : ℕ, (Fin l → Δ) → E}
    {l : ℕ} {ω : Fin l → Δ} {i : Fin l} :
    i ∈ supportSamples sel ω ↔
      sel (Finset.univ.erase i).card (restrictSample ω (Finset.univ.erase i)) ≠ sel l ω := by
  classical
  simp [supportSamples]

private lemma perm_castAdd_eq_emb {l₁ l₂ m : ℕ} (h : l₁ + m = l₂) (e : Fin l₁ ↪ Fin l₂) :
    ∃ σ : Equiv.Perm (Fin l₂), ∀ i : Fin l₁, σ (Fin.cast h (Fin.castAdd m i)) = e i := by
  classical
  subst h; let S : Finset (Fin (l₁ + m)) := Finset.univ.image e
  have hS : S.card = l₁ := by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hJc : ((Finset.univ \ S : Finset (Fin (l₁ + m))) : Set (Fin (l₁ + m))) =
      (S : Set (Fin (l₁ + m)))ᶜ := by ext x; simp
  have hJ : (Finset.univ \ S : Finset (Fin (l₁ + m))).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
    omega
  let e₁ : Fin l₁ ≃ (S : Set (Fin (l₁ + m))) :=
    ⟨fun i ↦ ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩,
      fun y ↦ Classical.choose (Finset.mem_image.mp y.2),
      fun i ↦ e.injective (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem e (Finset.mem_univ i)))).2,
      fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2⟩
  let e₂ : Fin m ≃ ↥((↑S : Set (Fin (l₁ + m)))ᶜ) :=
    ((Finset.univ \ S).orderIsoOfFin hJ).toEquiv.trans (Set.equivOfEq hJc)
  refine ⟨(finSumFinEquiv.symm.trans (Equiv.sumCongr e₁ e₂)).trans
    (Equiv.Set.sumCompl (S : Set (Fin (l₁ + m)))), fun i ↦ ?_⟩
  simp [e₁, finSumFinEquiv_symm_apply_castAdd]; rfl

private lemma isPermutationInvariant_cast {Δ E : Type*} {sel : ∀ l : ℕ, (Fin l → Δ) → E}
    (hperm : IsPermutationInvariant sel) {l₁ l₂ : ℕ} (h : l₁ = l₂) (δ : Fin l₂ → Δ)
    (σ : Equiv.Perm (Fin l₂)) : sel l₁ (fun k ↦ δ (σ (Fin.cast h k))) = sel l₂ δ := by
  cases h; exact hperm l₁ δ σ

/-- General embedding locality deduced from prefix locality and permutation invariance. -/
theorem isLocalRule_embedding {Δ E : Type*} {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hperm : IsPermutationInvariant sel)
    (hloc : IsLocalRule C sel) {l₁ l₂ : ℕ} (e : Fin l₁ ↪ Fin l₂) (δ : Fin l₂ → Δ)
    (hfeas : ∀ j : Fin l₂, sel l₁ (δ ∘ e) ∈ C (δ j)) : sel l₁ (δ ∘ e) = sel l₂ δ := by
  have hle : l₁ ≤ l₂ := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  let m := l₂ - l₁
  have hcast : l₁ + m = l₂ := Nat.add_sub_cancel' hle
  obtain ⟨σ, hσ⟩ := perm_castAdd_eq_emb hcast e
  let δ' : Fin (l₁ + m) → Δ := fun k ↦ δ (σ (Fin.cast hcast k))
  have hpref : (fun i : Fin l₁ ↦ δ' (Fin.castAdd m i)) = δ ∘ e := by ext i; simp [δ', hσ]
  have hloc_eq := hloc l₁ m δ' fun j ↦ by rw [hpref]; exact hfeas (σ (Fin.cast hcast j))
  rw [hpref] at hloc_eq
  exact hloc_eq.trans (isPermutationInvariant_cast hperm hcast δ σ)

/-- Under feasibility, permutation invariance, and locality, any superset of a compression set is
a compression set. -/
theorem isCompressionSet_of_subset {Δ E : Type*} {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    (hperm : IsPermutationInvariant sel) (hloc : IsLocalRule C sel)
    {l : ℕ} {ω : Fin l → Δ} {S I : Finset (Fin l)}
    (hSI : S ⊆ I) (hS : IsCompressionSet sel ω S) : IsCompressionSet sel ω I := by
  classical
  let e : Fin S.card ↪ Fin I.card :=
    ⟨fun j ↦ (I.orderIsoOfFin rfl).symm
      ⟨S.orderEmbOfFin rfl j, hSI (Finset.orderEmbOfFin_mem _ _ _)⟩, fun a b hab ↦
      (S.orderEmbOfFin rfl).injective
        (congrArg (fun x : I ↦ x.1) ((I.orderIsoOfFin rfl).symm.injective hab))⟩
  have hcomp : (restrictSample ω I) ∘ e = restrictSample ω S := by
    ext j
    simp only [Function.comp_apply, restrictSample_apply, e, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg (fun z : I ↦ ω z.1) ((I.orderIsoOfFin rfl).apply_symm_apply _)
  have heq := isLocalRule_embedding hperm hloc e (restrictSample ω I) fun j ↦ by
    rw [hcomp, isCompressionSet_iff.mp hS]; exact hfeas l ω (I.orderEmbOfFin rfl j)
  rw [hcomp, isCompressionSet_iff.mp hS] at heq; exact isCompressionSet_iff.mpr heq.symm

/-- Under feasibility, permutation invariance, and locality, every support sample belongs to every
compression set. -/
theorem supportSamples_subset_of_isCompressionSet {Δ E : Type*} {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    (hperm : IsPermutationInvariant sel) (hloc : IsLocalRule C sel)
    {l : ℕ} {ω : Fin l → Δ} {I : Finset (Fin l)}
    (hI : IsCompressionSet sel ω I) : supportSamples sel ω ⊆ I := by
  intro i hi; by_contra hiI
  exact (mem_supportSamples_iff.mp hi) (isCompressionSet_iff.mp
    (isCompressionSet_of_subset hfeas hperm hloc
      (Finset.subset_erase.mpr ⟨Finset.subset_univ I, hiI⟩) hI))

private lemma card_powersetCard_filter_subset_of_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {K : ℕ} (hSK : S.card ≤ K) :
    ((Finset.univ.powersetCard K).filter fun I : Finset α ↦ S ⊆ I).card =
      (Fintype.card α - S.card).choose (K - S.card) := by
  let T : Finset α := Finset.univ \ S
  have hT : T.card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  rw [← hT, ← Finset.card_powersetCard (K - S.card) T]
  refine Finset.card_bij (fun I _ ↦ I \ S) (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
    (fun J hJ ↦ ?_)
  · refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ I) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hI).2,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2]
  · rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI₁).2,
      ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI₂).2, heq]
  · obtain ⟨hJT, hJ_card⟩ := Finset.mem_powersetCard.mp hJ
    have hdisj : Disjoint S J :=
      Finset.disjoint_left.mpr fun x hxS hxJ ↦ (Finset.mem_sdiff.mp (hJT hxJ)).2 hxS
    refine ⟨S ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hJ_card, Nat.add_sub_of_le hSK]

private lemma binomial_subset_ratio_eq {K m s : ℕ} (hs : s ≤ K) :
    (((K + m - s).choose (K - s) : ℝ) / ((K + m).choose K : ℝ)) =
      (K.choose s : ℝ) / ((K + m).choose s : ℝ) := by
  have h1 := Nat.choose_pos (Nat.le_add_right K m)
  have h2 := Nat.choose_pos (hs.trans (Nat.le_add_right K m))
  have hmulR : ((K + m).choose K : ℝ) * (K.choose s : ℝ) =
      ((K + m).choose s : ℝ) * ((K + m - s).choose (K - s) : ℝ) := by
    exact_mod_cast Nat.choose_mul hs
  rw [div_eq_div_iff (Nat.cast_pos.mpr h1).ne' (Nat.cast_pos.mpr h2).ne']; linarith

private lemma binomial_ratio_antitone {K m : ℕ} :
    ∀ {s d : ℕ}, s ≤ d → d ≤ K →
      (K.choose d : ℝ) / ((K + m).choose d : ℝ) ≤ (K.choose s : ℝ) / ((K + m).choose s : ℝ) := by
  intro s d hsd hdK; induction d with
  | zero => cases Nat.le_zero.mp hsd; rfl
  | succ d ih =>
    rcases eq_or_lt_of_le hsd with rfl | hslt
    · rfl
    · have hdK' : d ≤ K := Nat.le_of_succ_le hdK
      have hstep : (K.choose (d + 1) : ℝ) / ((K + m).choose (d + 1) : ℝ) ≤
          (K.choose d : ℝ) / ((K + m).choose d : ℝ) := by
        have hpos1 : (0 : ℝ) < ((K + m).choose (d + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (hdK.trans (Nat.le_add_right K m)))
        have hpos2 : (0 : ℝ) < ((K + m).choose d : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (hdK'.trans (Nat.le_add_right K m)))
        rw [div_le_div_iff₀ hpos1 hpos2]
        have h1 : (K.choose (d + 1) : ℝ) * ((d : ℝ) + 1) =
            (K.choose d : ℝ) * ((K - d : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq K d
        have h2 : ((K + m).choose (d + 1) : ℝ) * ((d : ℝ) + 1) =
            ((K + m).choose d : ℝ) * ((K + m - d : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq (K + m) d
        have hle : ((K - d : ℕ) : ℝ) ≤ ((K + m - d : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right (Nat.le_add_right K m) d
        have hmul : (K.choose (d + 1) : ℝ) * ((K + m).choose d : ℝ) * ((d : ℝ) + 1) ≤
            (K.choose d : ℝ) * ((K + m).choose (d + 1) : ℝ) * ((d : ℝ) + 1) := calc
          _ = ((K.choose (d + 1) : ℝ) * ((d : ℝ) + 1)) * ((K + m).choose d : ℝ) := by ring
          _ = (K.choose d : ℝ) * ((K - d : ℕ) : ℝ) * ((K + m).choose d : ℝ) := by rw [h1]
          _ ≤ (K.choose d : ℝ) * ((K + m - d : ℕ) : ℝ) * ((K + m).choose d : ℝ) := by gcongr
          _ = _ := by
              rw [mul_assoc _ ((K + m - d : ℕ) : ℝ), mul_comm ((K + m - d : ℕ) : ℝ), ← h2]; ring
        exact le_of_mul_le_mul_right hmul (by positivity)
      exact hstep.trans (ih (Nat.le_of_lt_succ hslt) hdK')

private lemma measurable_agree_emb {Δ E : Type*} [MeasurableSpace Δ] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} {K N : ℕ} (e : Fin K → Fin N)
    (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2}) :
    MeasurableSet {ω : Fin N → Δ | ∀ j : Fin N, sel K (fun i ↦ ω (e i)) ∈ C (ω j)} := by
  rw [show {ω : Fin N → Δ | ∀ j : Fin N, sel K (fun i ↦ ω (e i)) ∈ C (ω j)} =
      ⋂ j : Fin N, (fun ω : Fin N → Δ ↦ ((fun i ↦ ω (e i)), ω j)) ⁻¹'
        {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2} from by ext ω; simp]
  exact MeasurableSet.iInter fun j ↦ hmeas.preimage
    (Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))
      (measurable_pi_apply j))

private lemma lintegral_prod_agree_eq {Δ E : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    {K m : ℕ} (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2}) :
    (Measure.pi fun _ : Fin (K + m) ↦ P).real
      {ω : Fin (K + m) → Δ |
        ∀ j : Fin (K + m), sel K (fun i ↦ ω (Fin.castAdd m i)) ∈ C (ω j)} =
      ∫ δ : Fin K → Δ, (1 - P.real {ω | sel K δ ∉ C ω}) ^ m ∂(Measure.pi fun _ : Fin K ↦ P) := by
  let μK : Measure (Fin K → Δ) := Measure.pi fun _ : Fin K ↦ P
  let μm : Measure (Fin m → Δ) := Measure.pi fun _ : Fin m ↦ P
  let μN : Measure (Fin (K + m) → Δ) := Measure.pi fun _ : Fin (K + m) ↦ P
  let E_prod : Set ((Fin K → Δ) × (Fin m → Δ)) := {p | ∀ j : Fin m, sel K p.1 ∈ C (p.2 j)}
  have hE_prod_meas : MeasurableSet E_prod := by
    rw [show E_prod = ⋂ j : Fin m, (fun p : (Fin K → Δ) × (Fin m → Δ) ↦ (p.1, p.2 j)) ⁻¹'
        {q : (Fin K → Δ) × Δ | sel K q.1 ∈ C q.2} from by ext p; simp [E_prod]]
    exact MeasurableSet.iInter fun j ↦ hmeas.preimage
      (Measurable.prodMk measurable_fst ((measurable_pi_apply j).comp measurable_snd))
  let eProd := (MeasurableEquiv.piCongrLeft (fun _ ↦ Δ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin K ⊕ Fin m ↦ Δ))
  have heProd_mp : MeasurePreserving eProd μN (μK.prod μm) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin K ⊕ Fin m ↦ P)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin (K + m) ↦ P) finSumFinEquiv).symm
  have hpre : eProd ⁻¹' E_prod =
      {ω : Fin (K + m) → Δ |
        ∀ j : Fin (K + m), sel K (fun i ↦ ω (Fin.castAdd m i)) ∈ C (ω j)} := by
    ext ω; simp only [Set.mem_preimage, E_prod, Set.mem_ofPred_eq, eProd,
      MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi_apply]
    change (∀ j : Fin m, sel K (fun i ↦ ω (finSumFinEquiv (Sum.inl i))) ∈
        C (ω (finSumFinEquiv (Sum.inr j)))) ↔ _
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    exact ⟨fun h j ↦ Fin.addCases (fun i ↦ hfeas K (fun i' ↦ ω (Fin.castAdd m i')) i) h j,
      fun h j ↦ h (Fin.natAdd K j)⟩
  have hμN_eq : μN {ω : Fin (K + m) → Δ | ∀ j, sel K (fun i ↦ ω (Fin.castAdd m i)) ∈ C (ω j)} =
      (μK.prod μm) E_prod := by
    rw [← hpre, ← heProd_mp.measure_preimage hE_prod_meas.nullMeasurableSet]
  have hprod_eval : (μK.prod μm) E_prod = ∫⁻ δ : Fin K → Δ, (P {ω | sel K δ ∈ C ω}) ^ m ∂μK := by
    rw [Measure.prod_apply hE_prod_meas]; refine lintegral_congr fun δ ↦ ?_
    rw [show Prod.mk δ ⁻¹' E_prod = Set.univ.pi (fun _ : Fin m ↦ {ω | sel K δ ∈ C ω}) from by
      ext γ; simp [E_prod], Measure.pi_pi]; simp
  have hV_eq : ∀ δ : Fin K → Δ,
      (P {ω | sel K δ ∈ C ω}).toReal = 1 - P.real {ω | sel K δ ∉ C ω} := fun δ ↦ by
    have hfib : MeasurableSet {ω : Δ | sel K δ ∈ C ω} :=
      hmeas.preimage (Measurable.prodMk measurable_const measurable_id)
    rw [measureReal_def, show {ω : Δ | sel K δ ∉ C ω} = {ω : Δ | sel K δ ∈ C ω}ᶜ from rfl,
      measure_compl hfib (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  rw [Measure.real, hμN_eq, hprod_eval, show (fun δ : Fin K → Δ ↦
      (1 - P.real {ω | sel K δ ∉ C ω}) ^ m) = fun δ ↦ ((P {ω | sel K δ ∈ C ω}) ^ m).toReal
      from by ext δ; rw [ENNReal.toReal_pow, hV_eq]]
  exact (integral_toReal ((measurable_measure_prodMk_left hmeas).pow_const m).aemeasurable
    (ae_of_all _ fun δ ↦ (pow_le_one' prob_le_one m).trans_lt ENNReal.one_lt_top)).symm

private lemma measureReal_agree_eq {Δ E : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    {K m : ℕ} (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2})
    (I : Finset (Fin (K + m))) (hI : I.card = K) :
    (Measure.pi fun _ : Fin (K + m) ↦ P).real {ω : Fin (K + m) → Δ |
      ∀ j : Fin (K + m), sel K (fun i ↦ ω (I.orderEmbOfFin hI i)) ∈ C (ω j)} =
      ∫ δ : Fin K → Δ, (1 - P.real {ω | sel K δ ∉ C ω}) ^ m ∂(Measure.pi fun _ : Fin K ↦ P) := by
  let μN : Measure (Fin (K + m) → Δ) := Measure.pi fun _ : Fin (K + m) ↦ P
  obtain ⟨σ, hσ⟩ := perm_castAdd_eq_emb (l₁ := K) (l₂ := K + m) (m := m) rfl
    (I.orderEmbOfFin hI).toEmbedding
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ ↦ Δ) σ).symm ⁻¹'
      {ω : Fin (K + m) → Δ | ∀ j, sel K (fun i ↦ ω (Fin.castAdd m i)) ∈ C (ω j)} =
      {ω : Fin (K + m) → Δ | ∀ j, sel K (fun i ↦ ω (I.orderEmbOfFin hI i)) ∈ C (ω j)} := by
    ext ω
    change (∀ j, sel K (fun i ↦ ω (σ (Fin.castAdd m i))) ∈ C (ω (σ j))) ↔ _
    have hσ' : ∀ i : Fin K, σ (Fin.castAdd m i) = I.orderEmbOfFin hI i := fun i ↦ by
      simpa using hσ i
    simp only [hσ']; exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩
  rw [Measure.real, ← hpre, ((measurePreserving_piCongrLeft (fun _ : Fin (K + m) ↦ P) σ).symm
    ).measure_preimage (measurable_agree_emb (Fin.castAdd m) hmeas).nullMeasurableSet]
  exact lintegral_prod_agree_eq P hfeas hmeas

private lemma sel_orderEmb_eq_restrictSample {Δ E : Type*} {l K : ℕ}
    (sel : ∀ l : ℕ, (Fin l → Δ) → E) (ω : Fin l → Δ) (I : Finset (Fin l)) (hI : I.card = K) :
    sel K (fun i ↦ ω (I.orderEmbOfFin hI i)) = sel I.card (restrictSample ω I) := by
  subst hI; rfl

private noncomputable def agreeInd {Δ E : Type*} (C : Δ → Set E)
    (sel : ∀ l : ℕ, (Fin l → Δ) → E) {N : ℕ} (I : Finset (Fin N)) (ω : Fin N → Δ) : ℝ :=
  @ite ℝ (∀ j : Fin N, sel I.card (restrictSample ω I) ∈ C (ω j)) (Classical.propDecidable _) 1 0

private lemma integral_sum_agreeInd_eq {Δ E : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    (K m : ℕ) (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2}) :
    let μN : Measure (Fin (K + m) → Δ) := Measure.pi fun _ : Fin (K + m) ↦ P
    let Psets : Finset (Finset (Fin (K + m))) := Finset.univ.powersetCard K
    (∀ I ∈ Psets, Integrable (agreeInd C sel I) μN) ∧
    ∫ ω, (∑ I ∈ Psets, agreeInd C sel I ω) ∂μN = ((K + m).choose K : ℝ) *
      ∫ δ : Fin K → Δ, (1 - P.real {ω | sel K δ ∉ C ω}) ^ m ∂(Measure.pi fun _ : Fin K ↦ P) := by
  classical
  intro μN Psets
  have hind_set : ∀ I (hI : I ∈ Psets), agreeInd C sel I =
      ({ω : Fin (K + m) → Δ | ∀ j : Fin (K + m), sel K (fun i ↦
        ω (I.orderEmbOfFin (Finset.mem_powersetCard.mp hI).2 i)) ∈ C (ω j)}).indicator
        fun _ ↦ (1 : ℝ) := fun I hI ↦ by
    ext ω; simp only [agreeInd, sel_orderEmb_eq_restrictSample sel ω I
      (Finset.mem_powersetCard.mp hI).2, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> rfl
  have hind_int : ∀ I ∈ Psets, Integrable (agreeInd C sel I) μN := fun I hI ↦ by
    rw [hind_set I hI]
    exact (integrable_const (1 : ℝ)).indicator
      (measurable_agree_emb (I.orderEmbOfFin (Finset.mem_powersetCard.mp hI).2) hmeas)
  refine ⟨hind_int, ?_⟩
  rw [integral_finsetSum Psets hind_int]
  calc ∑ I ∈ Psets, ∫ ω, agreeInd C sel I ω ∂μN
      = ∑ _I ∈ Psets, ∫ δ : Fin K → Δ, (1 - P.real {ω | sel K δ ∉ C ω}) ^ m
          ∂(Measure.pi fun _ : Fin K ↦ P) := Finset.sum_congr rfl fun I hI ↦ by
        have hIc := (Finset.mem_powersetCard.mp hI).2
        rw [hind_set I hI, integral_indicator (measurable_agree_emb (I.orderEmbOfFin hIc) hmeas),
          setIntegral_const, smul_eq_mul, mul_one, measureReal_agree_eq P hfeas hmeas I hIc]
    _ = ((K + m).choose K : ℝ) * _ := by
        simp [Psets, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

/-- **Campi–Garatti / Paccagnan–Campi exchangeability moment formula (exact `=` form)**:
under feasibility, permutation invariance, locality, product measurability, and a.s. unique
minimal compression set of cardinality `d ≤ K`, the `m`-th survival moment equals
`(K.choose d : ℝ) / ((K + m).choose d : ℝ)`. -/
theorem integral_one_sub_pow_eq_of_isLocalRule {Δ E : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    (hperm : IsPermutationInvariant sel) (hloc : IsLocalRule C sel)
    (K m d : ℕ) (hd : d ≤ K)
    (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2})
    (huniq : ∀ᵐ ω : Fin (K + m) → Δ ∂(Measure.pi fun _ : Fin (K + m) ↦ P),
      ∃ S : Finset (Fin (K + m)), IsCompressionSet sel ω S ∧ S.card = d ∧
        ∀ I : Finset (Fin (K + m)), IsCompressionSet sel ω I → S ⊆ I) :
    ∫ δ : Fin K → Δ, (1 - P.real {ω | sel K δ ∉ C ω}) ^ m ∂(Measure.pi fun _ : Fin K ↦ P) =
      (K.choose d : ℝ) / ((K + m).choose d : ℝ) := by
  classical
  let μN : Measure (Fin (K + m) → Δ) := Measure.pi fun _ : Fin (K + m) ↦ P
  let Psets : Finset (Finset (Fin (K + m))) := Finset.univ.powersetCard K
  obtain ⟨_, hsum_int⟩ := integral_sum_agreeInd_eq P hfeas K m hmeas
  have hae_count : (fun ω ↦ ∑ I ∈ Psets, agreeInd C sel I ω) =ᵐ[μN]
      fun _ ↦ ((K + m - d).choose (K - d) : ℝ) := by
    filter_upwards [huniq] with ω ⟨S, hS_comp, hS_card, hS_min⟩
    have hiff : ∀ I ∈ Psets,
        ((∀ j : Fin (K + m), sel I.card (restrictSample ω I) ∈ C (ω j)) ↔ S ⊆ I) :=
      fun I _ ↦ ⟨fun hA ↦ hS_min I (isCompressionSet_iff.mpr
        (isLocalRule_embedding hperm hloc (I.orderEmbOfFin rfl).toEmbedding ω hA)),
        fun hSI j ↦ by
          rw [isCompressionSet_iff.mp (isCompressionSet_of_subset hfeas hperm hloc hSI hS_comp)]
          exact hfeas (K + m) ω j⟩
    calc ∑ I ∈ Psets, agreeInd C sel I ω
        = ∑ I ∈ Psets, (if S ⊆ I then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun I hI ↦ by dsimp only [agreeInd]; simp [hiff I hI]
      _ = ((Psets.filter (fun I ↦ S ⊆ I)).card : ℝ) := by rw [Finset.sum_boole, Finset.card_filter]
      _ = ((K + m - d).choose (K - d) : ℝ) := by
          rw [← hS_card]; simpa [Psets, Fintype.card_fin] using congrArg (Nat.cast (R := ℝ))
            (card_powersetCard_filter_subset_of_le S (hS_card.le.trans hd))
  have hint_const :
      ∫ ω, (∑ I ∈ Psets, agreeInd C sel I ω) ∂μN = ((K + m - d).choose (K - d) : ℝ) := by
    rw [integral_congr_ae hae_count, integral_const, smul_eq_mul]; simp [Measure.real]
  rw [← binomial_subset_ratio_eq hd (m := m)]
  exact (eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right K m))).ne').mpr
    (by linarith)

/-- **Exchangeability moment formula (`supportSamples` form)**: when `supportSamples sel ω` is a
compression set of cardinality `d ≤ K` almost surely under `Measure.pi (fun _ : Fin (K + m) ↦ P)`,
the `m`-th survival moment equals `(K.choose d : ℝ) / ((K + m).choose d : ℝ)`. -/
theorem integral_one_sub_pow_eq_of_supportSamples {Δ E : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    (hperm : IsPermutationInvariant sel) (hloc : IsLocalRule C sel)
    (K m d : ℕ) (hd : d ≤ K)
    (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2})
    (hsupp : ∀ᵐ ω : Fin (K + m) → Δ ∂(Measure.pi fun _ : Fin (K + m) ↦ P),
      IsCompressionSet sel ω (supportSamples sel ω) ∧ (supportSamples sel ω).card = d) :
    ∫ δ : Fin K → Δ, (1 - P.real {ω | sel K δ ∉ C ω}) ^ m ∂(Measure.pi fun _ : Fin K ↦ P) =
      (K.choose d : ℝ) / ((K + m).choose d : ℝ) :=
  integral_one_sub_pow_eq_of_isLocalRule P hfeas hperm hloc K m d hd hmeas
    (hsupp.mono fun _ ⟨hc, hcard⟩ ↦
      ⟨supportSamples sel _, hc, hcard, fun _ hI ↦
        supportSamples_subset_of_isCompressionSet hfeas hperm hloc hI⟩)

/-- **Campi–Garatti / Paccagnan–Campi exchangeability moment lower bound (`≤ d` form)**:
if `ω` almost surely admits a compression set of cardinality `≤ d` (with `d ≤ K`), then the `m`-th
survival moment is at least `(K.choose d : ℝ) / ((K + m).choose d : ℝ)`. -/
theorem le_integral_one_sub_pow_of_isLocalRule {Δ E : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {C : Δ → Set E}
    {sel : ∀ l : ℕ, (Fin l → Δ) → E} (hfeas : IsFeasibleRule C sel)
    (hperm : IsPermutationInvariant sel) (hloc : IsLocalRule C sel)
    (K m d : ℕ) (hd : d ≤ K)
    (hmeas : MeasurableSet {p : (Fin K → Δ) × Δ | sel K p.1 ∈ C p.2})
    (hcomp : ∀ᵐ ω : Fin (K + m) → Δ ∂(Measure.pi fun _ : Fin (K + m) ↦ P),
      ∃ S : Finset (Fin (K + m)), IsCompressionSet sel ω S ∧ S.card ≤ d) :
    (K.choose d : ℝ) / ((K + m).choose d : ℝ) ≤
      ∫ δ : Fin K → Δ, (1 - P.real {ω | sel K δ ∉ C ω}) ^ m ∂(Measure.pi fun _ : Fin K ↦ P) := by
  classical
  let μN : Measure (Fin (K + m) → Δ) := Measure.pi fun _ : Fin (K + m) ↦ P
  let Psets : Finset (Finset (Fin (K + m))) := Finset.univ.powersetCard K
  obtain ⟨hind_int, hsum_int⟩ := integral_sum_agreeInd_eq P hfeas K m hmeas
  have hpos_ch : (0 : ℝ) < ((K + m).choose K : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right K m))
  have hae_le : (fun _ : Fin (K + m) → Δ ↦ ((K + m - d).choose (K - d) : ℝ)) ≤ᵐ[μN]
      fun ω ↦ ∑ I ∈ Psets, agreeInd C sel I ω := by
    filter_upwards [hcomp] with ω ⟨S, hS_comp, hS_card⟩
    have hSK : S.card ≤ K := hS_card.trans hd
    have hcardR : ((Psets.filter (fun I ↦ S ⊆ I)).card : ℝ) =
        ((K + m - S.card).choose (K - S.card) : ℝ) := by
      simpa [Psets, Fintype.card_fin] using congrArg (Nat.cast (R := ℝ))
        (card_powersetCard_filter_subset_of_le S hSK)
    have hmono : ((K + m - d).choose (K - d) : ℝ) ≤
        ((K + m - S.card).choose (K - S.card) : ℝ) := by
      have hanti := binomial_ratio_antitone (K := K) (m := m) hS_card hd
      rw [← binomial_subset_ratio_eq hd, ← binomial_subset_ratio_eq hSK] at hanti
      exact (div_le_div_iff_of_pos_right hpos_ch).mp hanti
    have hsub_agree : ∀ I ∈ Psets.filter (fun I ↦ S ⊆ I),
        ∀ j : Fin (K + m), sel I.card (restrictSample ω I) ∈ C (ω j) := fun I hI j ↦ by
      rw [isCompressionSet_iff.mp (isCompressionSet_of_subset hfeas hperm hloc
        (Finset.mem_filter.mp hI).2 hS_comp)]
      exact hfeas (K + m) ω j
    have hsum_ge : ((Psets.filter (fun I ↦ S ⊆ I)).card : ℝ) ≤
        ∑ I ∈ Psets, agreeInd C sel I ω := calc
      ((Psets.filter (fun I ↦ S ⊆ I)).card : ℝ)
          = ∑ _I ∈ Psets.filter (fun I ↦ S ⊆ I), (1 : ℝ) := by simp
        _ = ∑ I ∈ Psets.filter (fun I ↦ S ⊆ I), agreeInd C sel I ω :=
            Finset.sum_congr rfl fun I hI ↦ by simp [agreeInd, hsub_agree I hI]
        _ ≤ ∑ I ∈ Psets, agreeInd C sel I ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ ↦ by
              dsimp only [agreeInd]; split_ifs <;> linarith
    linarith [hmono, hcardR]
  have hint_le : ((K + m - d).choose (K - d) : ℝ) ≤
      ∫ ω, (∑ I ∈ Psets, agreeInd C sel I ω) ∂μN := by
    have hmono := integral_mono_ae (integrable_const _) (integrable_finsetSum Psets hind_int) hae_le
    simpa [Measure.real] using hmono
  rw [← binomial_subset_ratio_eq hd (m := m)]
  exact (div_le_iff₀ hpos_ch).mpr (by linarith)

end ExchangeabilityMoments

end PaperLib.ScenarioTheory
