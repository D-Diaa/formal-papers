module

public import PaperLib.Probability.EmpiricalProcess.OscillationGeneralization

/-!
# Rademacher Complexity Algebra and Sharp One-Sided Generalization Bounds

Algebraic properties of empirical and population Rademacher complexities (nonnegativity,
affine-complement invariance, monotonicity, and sample-size monotonicity along embeddings),
together with sharp one-sided Rademacher generalization bounds (Mohri--Rostamizadeh--Talwalkar)
under pairwise oscillation and bounded-range hypotheses, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.populationRademacherComplexity_nonneg`,
  `ProbabilityTheory.empiricalRademacherComplexity_one_sub`,
  `ProbabilityTheory.populationRademacherComplexity_one_sub`,
  `ProbabilityTheory.populationRademacherComplexity_mono`,
  `ProbabilityTheory.empiricalRademacherComplexity_comp_embedding_le_div_mul`,
  `ProbabilityTheory.populationRademacherComplexity_le_div_mul_of_le`:
  algebraic and sample-size scaling inequalities for empirical and population Rademacher
  complexities.
- `ProbabilityTheory.measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_osc`,
  `ProbabilityTheory.measureReal_forall_integral_le_empiricalExpectation_add_rad_ge`,
  `ProbabilityTheory.measureReal_forall_integral_le_empiricalExpectation_add_rad_unit_ge`,
  `ProbabilityTheory.measureReal_forall_empiricalExpectation_le_integral_add_rad_unit_ge`:
  sharp one-sided McDiarmid--symmetrization tail and high-probability Rademacher generalization
  bounds for bounded-oscillation and $[a, b]$- or $[0, 1]$-valued pointwise-separable classes.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Rademacher Complexity Algebra and Sample-Size Scaling -/
section RademacherAlgebra

/-- Nonnegativity of one-sided population Rademacher complexity for uniformly bounded classes. -/
theorem populationRademacherComplexity_nonneg {α : Type*} [MeasurableSpace α]
    (κ : Type*) [Fintype κ] (P : Measure α) {ℱ : Set (α → ℝ)}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ a, |f a| ≤ C) :
    0 ≤ populationRademacherComplexity κ P ℱ := by
  rw [populationRademacherComplexity_def]
  exact integral_nonneg fun x ↦
    empiricalRademacherComplexity_nonneg (hbdd.imp fun C hC f hf i ↦ hC f hf (x i))

/-- Complement invariance `f ↦ 1 - f` of empirical Rademacher complexity for sample-bounded
classes. -/
theorem empiricalRademacherComplexity_one_sub {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)}
    {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) :
    empiricalRademacherComplexity ((fun f z ↦ 1 - f z) '' ℱ) x =
      empiricalRademacherComplexity ℱ x := by
  have himg : (fun f z ↦ (1 : ℝ) - f z) '' ℱ = (· + fun _ ↦ (1 : ℝ)) '' ((-·) '' ℱ) := by
    ext g; simp only [mem_image, exists_exists_and_eq_and]
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ by
      constructor <;> rintro rfl <;> funext z <;> simp [sub_eq_neg_add]
  have hbdd_neg : ∃ C, ∀ g ∈ (-·) '' ℱ, ∀ i : κ, |g (x i)| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, by rintro _ ⟨f, hf, rfl⟩ i; simpa [Pi.neg_apply] using hC f hf i⟩
  rw [himg, empiricalRademacherComplexity_translate hbdd_neg (fun _ ↦ (1 : ℝ)),
    empiricalRademacherComplexity_neg]

/-- Complement invariance `f ↦ 1 - f` of population Rademacher complexity for uniformly bounded
classes. -/
theorem populationRademacherComplexity_one_sub {α : Type*} [MeasurableSpace α]
    (κ : Type*) [Fintype κ] (P : Measure α) {ℱ : Set (α → ℝ)}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ a, |f a| ≤ C) :
    populationRademacherComplexity κ P ((fun f z ↦ 1 - f z) '' ℱ) =
      populationRademacherComplexity κ P ℱ := by
  simp_rw [populationRademacherComplexity_def]
  congr 1; funext x
  exact empiricalRademacherComplexity_one_sub (hbdd.imp fun C hC f hf i ↦ hC f hf (x i))

/-- Monotonicity of one-sided population Rademacher complexity under `ℱ ⊆ 𝒢` for uniformly
bounded measurable pointwise-separable `𝒢`. -/
theorem populationRademacherComplexity_mono {α : Type*} [MeasurableSpace α]
    (κ : Type*) [Fintype κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ 𝒢 : Set (α → ℝ)}
    (hsub : ℱ ⊆ 𝒢) (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    (hbdd : ∃ C, ∀ g ∈ 𝒢, ∀ a, |g a| ≤ C) :
    populationRademacherComplexity κ P ℱ ≤ populationRademacherComplexity κ P 𝒢 := by
  obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_lim⟩ := hsep
  obtain ⟨C, hC⟩ := hbdd
  have hM_nn : 0 ≤ max C 0 := le_max_right C 0
  have hbd_M : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ max C 0 := fun g hg a ↦ (hC g hg a).trans (le_max_left _ _)
  have hint_𝒢 : Integrable (empiricalRademacherComplexity 𝒢) (Measure.pi fun _ : κ ↦ P) := by
    have heq : empiricalRademacherComplexity 𝒢 =
        (empiricalRademacherComplexity 𝒢₀ : (κ → α) → ℝ) :=
      funext fun x ↦ empiricalRademacherComplexity_eq_of_pointwiseDense h𝒢₀_sub hC h𝒢₀_lim x
    rw [heq]
    exact integrable_empiricalRademacherComplexity_of_bdd P h𝒢₀_cnt
      (fun g hg ↦ hmeas g (h𝒢₀_sub hg)) hM_nn (fun g hg ↦ hbd_M g (h𝒢₀_sub hg))
  rw [populationRademacherComplexity_def, populationRademacherComplexity_def]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_) hint_𝒢 (ae_of_all _ fun x ↦ ?_)
  · exact empiricalRademacherComplexity_nonneg ⟨C, fun f hf i ↦ hC f (hsub hf) (x i)⟩
  · exact empiricalRademacherComplexity_mono hsub ⟨C, fun g hg i ↦ hC g hg (x i)⟩

private lemma expect_sign_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, ∑ i, ((ε i : ℤ) : ℝ) * v i) = 0 := by
  have h : (𝔼 ε : ι → ℤˣ, ∑ i, ((ε i : ℤ) : ℝ) * v i) =
      -(𝔼 ε : ι → ℤˣ, ∑ i, ((ε i : ℤ) : ℝ) * v i) := by
    rw [← Finset.expect_neg_distrib]
    exact Fintype.expect_equiv (Equiv.neg (ι → ℤˣ)) _ _ fun _ ↦ by
      simp [Finset.sum_neg_distrib]
  linarith

/-- Sample-size scaling bound for empirical Rademacher complexity along any index embedding
`ι : κ' ↪ κ`. -/
theorem empiricalRademacherComplexity_comp_embedding_le_div_mul {α κ κ' : Type*}
    [Fintype κ] [Fintype κ'] [Nonempty κ'] (ι : κ' ↪ κ) {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) :
    empiricalRademacherComplexity ℱ (x ∘ ι) ≤
      ((Fintype.card κ : ℝ) / (Fintype.card κ' : ℝ)) * empiricalRademacherComplexity ℱ x := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  have hκ_ne : Nonempty κ := ⟨ι (Classical.arbitrary κ')⟩
  have hcard' : (0 : ℝ) < Fintype.card κ' := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let κ_compl := {i : κ // i ∉ Set.range ι}
  let eIdx : κ' ⊕ κ_compl ≃ κ :=
    ((Equiv.ofInjective ι ι.injective).sumCongr (Equiv.refl κ_compl)).trans
      (Equiv.sumCompl (· ∈ Set.range ι))
  let eSign : (κ' → ℤˣ) × (κ_compl → ℤˣ) ≃ (κ → ℤˣ) :=
    (Equiv.sumArrowEquivProdArrow κ' κ_compl ℤˣ).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl ℤˣ))
  have heSign_inl : ∀ (ε₁ : κ' → ℤˣ) (ε₂ : κ_compl → ℤˣ) (j : κ'),
      eSign (ε₁, ε₂) (ι j) = ε₁ j := fun ε₁ ε₂ j ↦ by
    have hj : eIdx.symm (ι j) = Sum.inl j := by
      apply eIdx.injective
      simp [eIdx]
      rfl
    simp [eSign, hj]
  have heSign_inr : ∀ (ε₁ : κ' → ℤˣ) (ε₂ : κ_compl → ℤˣ) (k : κ_compl),
      eSign (ε₁, ε₂) k.1 = ε₂ k := fun ε₁ ε₂ k ↦ by
    have hk : eIdx.symm k.1 = Sum.inr k := by
      apply eIdx.injective
      simp [eIdx]
      rfl
    simp [eSign, hk]
  have hsum_split : ∀ (ε₁ : κ' → ℤˣ) (ε₂ : κ_compl → ℤˣ) (f : α → ℝ),
      ∑ i : κ, ((eSign (ε₁, ε₂) i : ℤ) : ℝ) * f (x i) =
        (∑ j : κ', ((ε₁ j : ℤ) : ℝ) * f (x (ι j))) +
          ∑ k : κ_compl, ((ε₂ k : ℤ) : ℝ) * f (x k.1) := fun ε₁ ε₂ f ↦ by
    rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((eSign (ε₁, ε₂) (ι j) : ℤ) : ℝ) * f (x (ι j)) = _
      rw [heSign_inl]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((eSign (ε₁, ε₂) k.1 : ℤ) : ℝ) * f (x k.1) = _
      rw [heSign_inr]
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_sup : ∀ ε : κ → ℤˣ,
      BddAbove ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
        ∑ i, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) := fun ε ↦ by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    calc (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)
        ≤ |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)| := le_abs_self _
      _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * f (x i)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hcard)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
      _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, max C 0 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hcard.le)
          rcases Int.units_eq_one_or (ε i) with h | h <;>
            simp [h, (hC f hf i).trans (le_max_left _ _)]
      _ = max C 0 := by simp [hcard.ne']
  have hstep : ∀ ε₁ : κ' → ℤˣ,
      ((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
        sSup ((fun f : α → ℝ ↦ (Fintype.card κ' : ℝ)⁻¹ *
          ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j))) '' ℱ) ≤
        𝔼 ε₂ : κ_compl → ℤˣ, sSup ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ((eSign (ε₁, ε₂) i : ℤ) : ℝ) * f (x i)) '' ℱ) := fun ε₁ ↦ by
    have hratio : 0 < (Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ) := div_pos hcard' hcard
    rw [← le_div_iff₀' hratio]
    refine csSup_le (hℱ.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [le_div_iff₀' hratio]
    have hcoeff : ((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
        ((Fintype.card κ' : ℝ)⁻¹ * ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j))) =
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j)) := by
      field_simp [hcard'.ne', hcard.ne']
    rw [hcoeff]
    have havg : (Fintype.card κ : ℝ)⁻¹ * ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j)) =
        𝔼 ε₂ : κ_compl → ℤˣ, (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ((eSign (ε₁, ε₂) i : ℤ) : ℝ) * f (x i) := by
      simp_rw [hsum_split, mul_add, Finset.expect_add_distrib, Fintype.expect_const,
        ← Finset.mul_expect, expect_sign_sum_zero, mul_zero, add_zero]
    rw [havg]
    exact Finset.expect_le_expect fun ε₂ _ ↦
      le_csSup (hbdd_sup (eSign (ε₁, ε₂))) (mem_image_of_mem _ hf)
  have hexp_le : ((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
      empiricalRademacherComplexity ℱ (x ∘ ι) ≤ empiricalRademacherComplexity ℱ x := by
    rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
    have hlhs : ((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
        (𝔼 ε₁ : κ' → ℤˣ, sSup ((fun f : α → ℝ ↦ (Fintype.card κ' : ℝ)⁻¹ *
          ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j))) '' ℱ)) =
        𝔼 ε₁ : κ' → ℤˣ, ((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
          sSup ((fun f : α → ℝ ↦ (Fintype.card κ' : ℝ)⁻¹ *
            ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j))) '' ℱ) :=
      Finset.mul_expect _ _ _
    have hrhs : (𝔼 ε₁ : κ' → ℤˣ, 𝔼 ε₂ : κ_compl → ℤˣ,
        sSup ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ((eSign (ε₁, ε₂) i : ℤ) : ℝ) * f (x i)) '' ℱ)) =
        𝔼 ε : κ → ℤˣ, sSup ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) := by
      rw [← Finset.expect_product', Finset.univ_product_univ]
      exact Fintype.expect_equiv eSign _ _ fun _ ↦ rfl
    calc ((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
            (𝔼 ε₁ : κ' → ℤˣ, sSup ((fun f : α → ℝ ↦ (Fintype.card κ' : ℝ)⁻¹ *
              ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j))) '' ℱ))
        = 𝔼 ε₁ : κ' → ℤˣ, ((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
            sSup ((fun f : α → ℝ ↦ (Fintype.card κ' : ℝ)⁻¹ *
              ∑ j, ((ε₁ j : ℤ) : ℝ) * f (x (ι j))) '' ℱ) := hlhs
      _ ≤ 𝔼 ε₁ : κ' → ℤˣ, 𝔼 ε₂ : κ_compl → ℤˣ,
            sSup ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
              ∑ i, ((eSign (ε₁, ε₂) i : ℤ) : ℝ) * f (x i)) '' ℱ) :=
          Finset.expect_le_expect fun ε₁ _ ↦ hstep ε₁
      _ = 𝔼 ε : κ → ℤˣ, sSup ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
            ∑ i, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) := hrhs
  have hmul := mul_le_mul_of_nonneg_left hexp_le
    (div_nonneg hcard.le hcard'.le)
  have hcancel : ((Fintype.card κ : ℝ) / (Fintype.card κ' : ℝ)) *
      (((Fintype.card κ' : ℝ) / (Fintype.card κ : ℝ)) *
        empiricalRademacherComplexity ℱ (x ∘ ι)) =
      empiricalRademacherComplexity ℱ (x ∘ ι) := by
    field_simp [hcard.ne', hcard'.ne']
  rwa [hcancel] at hmul

private lemma measurePreserving_pi_comp_embedding {α κ κ' : Type*} [MeasurableSpace α]
    [Fintype κ] [Fintype κ'] (P : Measure α) [IsProbabilityMeasure P] (ι : κ' ↪ κ) :
    MeasurePreserving (fun x : κ → α ↦ x ∘ ι)
      (Measure.pi fun _ : κ ↦ P) (Measure.pi fun _ : κ' ↦ P) := by
  classical
  let p : κ → Prop := (· ∈ Set.range ι)
  let _ : Fintype {i : κ // p i} := Subtype.fintype p
  have mp₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : κ ↦ P) p
  have mp₂ := MeasureTheory.measurePreserving_fst
    (μ := @Measure.pi {i : κ // p i} (fun _ ↦ α) (Subtype.fintype p) (fun _ ↦ inferInstance)
      (fun _ ↦ P))
    (ν := Measure.pi fun _ : {i : κ // ¬p i} ↦ P)
  let e : κ' ≃ {i : κ // p i} := Equiv.ofInjective ι ι.injective
  have mp₃ := measurePreserving_piCongrLeft (fun _ : κ' ↦ P) e.symm
  have hcomp : (MeasurableEquiv.piCongrLeft (fun _ : κ' ↦ α) e.symm ∘
      Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ α) p) =
      fun x : κ → α ↦ x ∘ ι := by
    funext x j
    change Equiv.piCongrLeft (fun _ : κ' ↦ α) e.symm (fun i : {i : κ // p i} ↦ x i.1) j = x (ι j)
    rw [show j = e.symm (e j) from (e.symm_apply_apply j).symm, Equiv.piCongrLeft_apply_apply,
      e.symm_apply_apply]
    rfl
  exact hcomp ▸ (mp₃.comp (mp₂.comp mp₁))

/-- Sample-size scaling bound for population Rademacher complexity: for `0 < m ≤ n`,
$\mathfrak{R}_{m, P}(\mathcal{F}) \le (n / m) \, \mathfrak{R}_{n, P}(\mathcal{F})$. -/
theorem populationRademacherComplexity_le_div_mul_of_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ a, |f a| ≤ C) :
    populationRademacherComplexity (Fin m) P ℱ ≤
      ((n : ℝ) / (m : ℝ)) * populationRademacherComplexity (Fin n) P ℱ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  obtain ⟨C, hC⟩ := hbdd
  have hM_nn : 0 ≤ max C 0 := le_max_right C 0
  have hbd_M : ∀ f ∈ ℱ, ∀ a, |f a| ≤ max C 0 := fun f hf a ↦ (hC f hf a).trans (le_max_left _ _)
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hbd₀ : ∀ f ∈ ℱ₀, ∀ a, |f a| ≤ max C 0 := fun f hf ↦ hbd_M f (hsub hf)
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hC hlim,
    populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hC hlim,
    populationRademacherComplexity_def, populationRademacherComplexity_def, ← integral_const_mul]
  let ι : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have mp := measurePreserving_pi_comp_embedding P ι
  have hmeas_m : Measurable (empiricalRademacherComplexity ℱ₀ : (Fin m → α) → ℝ) :=
    measurable_empiricalRademacherComplexity hcnt hm₀
  have hcomp_int : ∫ y : Fin m → α, empiricalRademacherComplexity ℱ₀ y ∂Measure.pi (fun _ ↦ P) =
      ∫ x : Fin n → α, empiricalRademacherComplexity ℱ₀ (x ∘ ι) ∂Measure.pi (fun _ ↦ P) := by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hmeas_m.aestronglyMeasurable]
  rw [hcomp_int]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_)
    ((integrable_empiricalRademacherComplexity_of_bdd P hcnt hm₀ hM_nn hbd₀).const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  · exact empiricalRademacherComplexity_nonneg ⟨C, fun f hf i ↦ hC f (hsub hf) (x (ι i))⟩
  · simpa [Fintype.card_fin] using
      empiricalRademacherComplexity_comp_embedding_le_div_mul ι
        (ℱ := ℱ₀) (x := x) ⟨C, fun f hf i ↦ hC f (hsub hf) (x i)⟩

end RademacherAlgebra

/-! ### 2. Sharp One-Sided Rademacher Generalization Bounds -/
section OneSidedGeneralization

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B := (probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- Sharp one-sided McDiarmid and symmetrization tail inequality for `empiricalSupExcess` under
pairwise oscillation bound `B > 0` on a uniformly bounded measurable pointwise-separable class. -/
theorem measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_osc {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 < B) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ B)
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α |
          2 * populationRademacherComplexity (Fin n) P ℱ + t ≤ empiricalSupExcess P ℱ x} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  obtain ⟨C, hC⟩ := hbdd
  have hM_nn : 0 ≤ max C 0 := le_max_right C 0
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hbd₀ : ∀ f ∈ ℱ₀, ∀ a : α, |f a| ≤ max C 0 :=
    fun f hf a ↦ (hC f (hsub hf) a).trans (le_max_left _ _)
  have hint₀ : ∀ f ∈ ℱ₀, Integrable f P := fun f hf ↦
    Integrable.of_bound (hm₀ f hf).aestronglyMeasurable (max C 0)
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbd₀ f hf a))
  have hosc₀ : ∀ f ∈ ℱ₀, ∀ a b : α, |f a - f b| ≤ B := fun f hf ↦ hosc f (hsub hf)
  have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hM_nn hbd₀
  have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin n) P hcnt hm₀ hint₀ hB
    hosc₀ ht
  have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) P hsub hmeas hC hlim
  have heq_rad := populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hC hlim
  have hset : {x : Fin n → α |
      2 * populationRademacherComplexity (Fin n) P ℱ + t ≤ empiricalSupExcess P ℱ x} ⊆
      {x : Fin n → α | t ≤ empiricalSupExcess P ℱ₀ x -
        ∫ y, empiricalSupExcess P ℱ₀ y ∂Measure.pi (fun _ : Fin n ↦ P)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, heq_exc, heq_rad] at hx ⊢
    linarith
  exact ((measureReal_mono hset).trans hmc).trans_eq (by simp [Fintype.card_fin])

/-- Sharp one-sided high-probability Rademacher generalization bound for `[a, b]`-valued
measurable pointwise-separable classes, including the degenerate case `a = b`. -/
theorem measureReal_forall_integral_le_empiricalExpectation_add_rad_ge {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {a b : ℝ} (hab : a ≤ b) (hbdd : ∀ f ∈ ℱ, ∀ z : α, f z ∈ Icc a b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | ∀ f ∈ ℱ,
        ∫ z, f z ∂P ≤ empiricalExpectation x f +
          2 * populationRademacherComplexity (Fin n) P ℱ +
          (b - a) * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hC_bd : ∃ C, ∀ f ∈ ℱ, ∀ z : α, |f z| ≤ C :=
    ⟨max |a| |b|, fun f hf z ↦ abs_le.mpr
      ⟨by linarith [(hbdd f hf z).1, neg_abs_le a, le_max_left |a| |b|],
       by linarith [(hbdd f hf z).2, le_abs_self b, le_max_right |a| |b|]⟩⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hrad_nn : 0 ≤ populationRademacherComplexity (Fin n) P ℱ :=
      populationRademacherComplexity_nonneg (Fin n) P hC_bd
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have huniv : {x : Fin n → α | ∀ f ∈ ℱ,
        ∫ z, f z ∂P ≤ empiricalExpectation x f +
          2 * populationRademacherComplexity (Fin n) P ℱ +
          (a - a) * √(Real.log (1 / δ) / (2 * (n : ℝ)))} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro f hf
      have hf_eq : f = fun _ ↦ a := funext fun z ↦ le_antisymm (hbdd f hf z).2 (hbdd f hf z).1
      have hint : ∫ z, f z ∂P = a := by
        rw [hf_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hemp : empiricalExpectation x f = a := by
        rw [hf_eq, empiricalExpectation_def, Fintype.card_fin]
        simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_ne]
      rw [hint, hemp, sub_self, zero_mul, add_zero]
      linarith
    rw [huniv, probReal_univ]
    linarith
  · let 𝒢 : Set (α → ℝ) := (-·) '' ℱ
    let B : ℝ := b - a
    have hB : 0 < B := sub_pos.mpr hab_lt
    have hsep_𝒢 : HasCountablePointwiseDense 𝒢 := hsep.neg
    have hmeas_𝒢 : ∀ g ∈ 𝒢, Measurable g := by
      rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).neg
    have hosc_𝒢 : ∀ g ∈ 𝒢, ∀ z₁ z₂ : α, |g z₁ - g z₂| ≤ B := by
      rintro _ ⟨f, hf, rfl⟩ z₁ z₂
      have h1 := hbdd f hf z₁
      have h2 := hbdd f hf z₂
      exact abs_le.mpr ⟨by simp [Pi.neg_apply]; linarith [h1.2, h2.1],
        by simp [Pi.neg_apply]; linarith [h1.1, h2.2]⟩
    have hbdd_𝒢 : ∃ C, ∀ g ∈ 𝒢, ∀ z : α, |g z| ≤ C := by
      obtain ⟨C, hC⟩ := hC_bd
      exact ⟨C, by rintro _ ⟨f, hf, rfl⟩ z; simpa [Pi.neg_apply] using hC f hf z⟩
    have hint_𝒢 : ∀ g ∈ 𝒢, Integrable g P := by
      obtain ⟨C, hC⟩ := hbdd_𝒢
      exact fun g hg ↦ Integrable.of_bound (hmeas_𝒢 g hg).aestronglyMeasurable C
        (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hC g hg z))
    let t : ℝ := B * √(Real.log (1 / δ) / (2 * (n : ℝ)))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have ht_nn : 0 ≤ t := mul_nonneg hB.le (Real.sqrt_nonneg _)
    have hexp : Real.exp (-2 * (n : ℝ) * t ^ 2 / B ^ 2) = δ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hB_ne : B ≠ 0 := hB.ne'
      have harg : -2 * (n : ℝ) * t ^ 2 / B ^ 2 = -Real.log (1 / δ) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]
      field_simp
    have htail := (measureReal_empiricalSupExcess_ge_two_mul_rad_add_le_of_osc
      P hn hsep_𝒢 hmeas_𝒢 hB hosc_𝒢 hbdd_𝒢 ht_nn).trans_eq hexp
    have hrad_neg : populationRademacherComplexity (Fin n) P 𝒢 =
        populationRademacherComplexity (Fin n) P ℱ :=
      populationRademacherComplexity_neg (Fin n) P ℱ
    refine measureReal_compl_ge_one_sub (fun x _ ↦ ?_) htail
    rcases le_total (empiricalSupExcess P 𝒢 x)
        (2 * populationRademacherComplexity (Fin n) P 𝒢 + t) with hle | hge
    · refine Or.inl fun f hf ↦ ?_
      have hneg_mem : -f ∈ 𝒢 := mem_image_of_mem _ hf
      have hbdd_sup := bddAbove_empiricalSupExcess_of_osc P hint_𝒢 hosc_𝒢 x
      have hstep := (le_empiricalSupExcess hbdd_sup hneg_mem).trans hle
      have hemp_neg : empiricalExpectation x (-f) = -empiricalExpectation x f := by
        simp [empiricalExpectation_def, Finset.sum_neg_distrib]
      have hint_neg : ∫ z, (-f) z ∂P = -∫ z, f z ∂P := by
        simpa [Pi.neg_apply] using integral_neg f
      rw [hemp_neg, hint_neg, hrad_neg] at hstep
      linarith
    · exact Or.inr hge

/-- Sharp one-sided high-probability Rademacher generalization bound for `[0, 1]`-valued classes:
uniform upper bound on population expectations in terms of empirical expectations. -/
theorem measureReal_forall_integral_le_empiricalExpectation_add_rad_unit_ge {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ z : α, f z ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | ∀ f ∈ ℱ,
        ∫ z, f z ∂P ≤ empiricalExpectation x f +
          2 * populationRademacherComplexity (Fin n) P ℱ +
          √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  simpa only [sub_zero, one_mul] using
    measureReal_forall_integral_le_empiricalExpectation_add_rad_ge
      P hn hsep hmeas zero_le_one hbdd hδ hδ1

/-- Sharp one-sided high-probability Rademacher generalization bound for `[0, 1]`-valued classes:
uniform upper bound on empirical expectations in terms of population expectations. -/
theorem measureReal_forall_empiricalExpectation_le_integral_add_rad_unit_ge {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ z : α, f z ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | ∀ f ∈ ℱ,
        empiricalExpectation x f ≤ ∫ z, f z ∂P +
          2 * populationRademacherComplexity (Fin n) P ℱ +
          √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have hneg := measureReal_forall_integral_le_empiricalExpectation_add_rad_ge
    P hn hsep.neg (by rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).neg)
    (by norm_num : (-1 : ℝ) ≤ 0)
    (by
      rintro _ ⟨f, hf, rfl⟩ z
      exact ⟨by simp only [Pi.neg_apply]; linarith [(hbdd f hf z).2],
        by simp only [Pi.neg_apply]; linarith [(hbdd f hf z).1]⟩)
    hδ hδ1
  rw [populationRademacherComplexity_neg] at hneg
  refine hneg.trans (measureReal_mono fun x hx ↦ ?_)
  intro f hf
  have hfx := hx (-f) (mem_image_of_mem _ hf)
  have hemp_neg : empiricalExpectation x (-f) = -empiricalExpectation x f := by
    simp [empiricalExpectation_def, Finset.sum_neg_distrib]
  have hint_neg : ∫ z, (-f) z ∂P = -∫ z, f z ∂P := by
    simpa [Pi.neg_apply] using integral_neg f
  rw [hemp_neg, hint_neg] at hfx
  linarith

end OneSidedGeneralization

end ProbabilityTheory
