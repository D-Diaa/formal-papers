module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Helson

public import Mathlib.MeasureTheory.Group.Circle

/-!
# Cohen's Idempotent Measure Theorem on Compact Hausdorff Abelian Groups

This module proves **Cohen's Idempotent Measure Theorem** under standard Lean axioms on any
compact Hausdorff
abelian group `G` (in both multiplicative and additive conventions):

1. **Canonical integer-Fourier measures**: `MeasureTheory.IsCanonicalMeasure` characterizes finite
   `ℤ`-linear combinations of character-modulated closed-subgroup Haar measures
   `charMul γ (subgroupHaarFunctional hH)`. Every canonical measure has integer-valued
   Fourier–Stieltjes transform, and its support lies in `Subgroup.cosetRing (PontryaginDual G)`.
2. **Cohen's Integer-Transform Theorem**: by strong induction on `Nat.floor ‖μ‖` using
   `MeasureTheory.exists_acPart_eq_finsetSum_subgroupHaar`, every `μ : StrongDual ℂ C(G, ℂ)` with
   `IsIntFourierMeasure μ` is canonical (`MeasureTheory.isCanonicalMeasure_of_isIntFourierMeasure`,
   `MeasureTheory.isCanonicalMeasure_iff_isIntFourierMeasure`).
3. **Cohen's Idempotent Measure Theorem (Multiplicative)**:
   `MeasureTheory.mem_cosetRing_of_isIdempotentMeasure` and the full characterization
   `MeasureTheory.mem_cosetRing_iff_exists_isIdempotentMeasure`.
4. **Additive Compact Abelian Group Version**:
   `MeasureTheory.mem_addCosetRing_of_addFourierStieltjes` and
   `MeasureTheory.mem_addCosetRing_iff_exists_addFourierStieltjes` for `addFourierStieltjes μ`.
5. **Non-vacuity and sharpness witnesses**: explicit positive and negative witnesses on `Circle`
   and `ℤ`.

## Main declarations

* `MeasureTheory.IsCanonicalMeasure`
* `MeasureTheory.isCanonicalMeasure_of_isIntFourierMeasure`,
  `MeasureTheory.isCanonicalMeasure_iff_isIntFourierMeasure`
* `MeasureTheory.mem_cosetRing_of_isIdempotentMeasure`,
  `MeasureTheory.mem_cosetRing_iff_exists_isIdempotentMeasure`
* `MeasureTheory.mem_addCosetRing_of_addFourierStieltjes`,
  `MeasureTheory.mem_addCosetRing_iff_exists_addFourierStieltjes`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Canonical Measures -/

section CanonicalMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A character modulation of a closed-subgroup Haar functional has integer-valued Fourier–Stieltjes
transform (`0` or `1`). -/
theorem isIntFourierMeasure_charMul_subgroupHaarFunctional {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (γ : PontryaginDual G) :
    IsIntFourierMeasure (charMul γ (subgroupHaarFunctional hH)) := fun χ ↦ by
  classical
  rw [fourierStieltjes_charMul_subgroupHaarFunctional]
  split_ifs
  · exact ⟨1, Int.cast_one.symm⟩
  · exact ⟨0, Int.cast_zero.symm⟩

/-- A finite complex Radon measure `μ` is **canonical** if it is a finite `ℤ`-linear combination of
character modulations of normalized Haar measures of closed subgroups of `G`. -/
@[expose] def IsCanonicalMeasure (μ : StrongDual ℂ C(G, ℂ)) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℤ) (γ : Fin n → PontryaginDual G) (H : Fin n → Subgroup G)
    (hH : ∀ i, IsClosed (H i : Set G)),
    μ = ∑ i, (c i : ℂ) • charMul (γ i) (subgroupHaarFunctional (hH i))

theorem isCanonicalMeasure_def (μ : StrongDual ℂ C(G, ℂ)) :
    IsCanonicalMeasure μ ↔
      ∃ (n : ℕ) (c : Fin n → ℤ) (γ : Fin n → PontryaginDual G) (H : Fin n → Subgroup G)
        (hH : ∀ i, IsClosed (H i : Set G)),
        μ = ∑ i, (c i : ℂ) • charMul (γ i) (subgroupHaarFunctional (hH i)) :=
  Iff.rfl

theorem isCanonicalMeasure_zero : IsCanonicalMeasure (0 : StrongDual ℂ C(G, ℂ)) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

theorem isCanonicalMeasure_charMul_subgroupHaarFunctional {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (γ : PontryaginDual G) :
    IsCanonicalMeasure (charMul γ (subgroupHaarFunctional hH)) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ γ, fun _ ↦ H, fun _ ↦ hH, by simp⟩

theorem IsCanonicalMeasure.add {μ ν : StrongDual ℂ C(G, ℂ)}
    (hμ : IsCanonicalMeasure μ) (hν : IsCanonicalMeasure ν) :
    IsCanonicalMeasure (μ + ν) := by
  obtain ⟨n, c₁, γ₁, H₁, hH₁, rfl⟩ := hμ
  obtain ⟨m, c₂, γ₂, H₂, hH₂, rfl⟩ := hν
  refine ⟨n + m, Fin.append c₁ c₂, Fin.append γ₁ γ₂, Fin.append H₁ H₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [Fin.append_left] using hH₁ j
    · simpa [Fin.append_right] using hH₂ j
  · rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]

theorem IsCanonicalMeasure.neg {μ : StrongDual ℂ C(G, ℂ)} (hμ : IsCanonicalMeasure μ) :
    IsCanonicalMeasure (-μ) := by
  obtain ⟨n, c, γ, H, hH, rfl⟩ := hμ
  refine ⟨n, fun i ↦ -c i, γ, H, hH, ?_⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

theorem IsCanonicalMeasure.sub {μ ν : StrongDual ℂ C(G, ℂ)}
    (hμ : IsCanonicalMeasure μ) (hν : IsCanonicalMeasure ν) :
    IsCanonicalMeasure (μ - ν) := by
  rw [sub_eq_add_neg]; exact hμ.add hν.neg

theorem IsCanonicalMeasure.int_smul {μ : StrongDual ℂ C(G, ℂ)} (k : ℤ)
    (hμ : IsCanonicalMeasure μ) : IsCanonicalMeasure ((k : ℂ) • μ) := by
  obtain ⟨n, c, γ, H, hH, rfl⟩ := hμ
  refine ⟨n, fun i ↦ k * c i, γ, H, hH, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_smul]

theorem IsCanonicalMeasure.charMul {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsCanonicalMeasure μ) (χ : PontryaginDual G) :
    IsCanonicalMeasure (MeasureTheory.charMul χ μ) := by
  obtain ⟨n, c, γ, H, hH, rfl⟩ := hμ
  refine ⟨n, c, fun i ↦ χ * γ i, H, hH, ?_⟩
  ext f; simp [charMul_mul]

private theorem isCanonicalMeasure_finsetSum_subgroupHaar {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (s : Finset (PontryaginDual G)) (c : PontryaginDual G → ℤ) :
    IsCanonicalMeasure
      (∑ γ ∈ s, (c γ : ℂ) • MeasureTheory.charMul γ (subgroupHaarFunctional hH)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCanonicalMeasure_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((isCanonicalMeasure_charMul_subgroupHaarFunctional hH a).int_smul (c a)).add ih

/-- Every canonical measure has integer-valued Fourier–Stieltjes coefficients. -/
theorem IsCanonicalMeasure.isIntFourierMeasure {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsCanonicalMeasure μ) : IsIntFourierMeasure μ := by
  obtain ⟨n, c, γ, H, hH, rfl⟩ := hμ
  have hsum : ∀ s : Finset (Fin n), IsIntFourierMeasure
      (∑ i ∈ s, (c i : ℂ) • MeasureTheory.charMul (γ i) (subgroupHaarFunctional (hH i))) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isIntFourierMeasure_zero (G := G)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((isIntFourierMeasure_charMul_subgroupHaarFunctional (hH a) (γ a)).int_smul
        (c a)).add ih
  exact hsum Finset.univ

/-- The nonzero Fourier–Stieltjes support `{γ | fourierStieltjes μ γ ≠ 0}` of a canonical measure
lies in `Subgroup.cosetRing (PontryaginDual G)`. -/
theorem IsCanonicalMeasure.support_fourierStieltjes_mem_cosetRing {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsCanonicalMeasure μ) :
    {γ : PontryaginDual G | fourierStieltjes μ γ ≠ 0} ∈ Subgroup.cosetRing (PontryaginDual G) := by
  classical
  obtain ⟨n, c, γ, H, hH, rfl⟩ := hμ
  let C : Fin n → Set (PontryaginDual G) :=
    fun i ↦ γ i • (PontryaginDual.dualAnnihilator (H i) : Set (PontryaginDual G))
  have hmem := Subgroup.support_finsetSum_indicator_mem_cosetRing (Finset.univ : Finset (Fin n)) c
    (fun i _ ↦ Subgroup.coset_mem_cosetRing (γ i) (PontryaginDual.dualAnnihilator (H i)))
  convert hmem using 1
  ext χ
  simp only [Set.mem_ofPred_eq]
  have heval :
      fourierStieltjes
          (∑ i : Fin n,
            (c i : ℂ) • MeasureTheory.charMul (γ i) (subgroupHaarFunctional (hH i))) χ =
        ((∑ i : Fin n, if χ ∈ C i then c i else 0 : ℤ) : ℂ) := by
    rw [fourierStieltjes_apply, FunLike.coe_sum, Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (c i : ℂ) *
      fourierStieltjes (MeasureTheory.charMul (γ i) (subgroupHaarFunctional (hH i))) χ = _
    rw [fourierStieltjes_charMul_subgroupHaarFunctional]
    split_ifs <;> simp
  rw [heval]
  exact ⟨fun h h0 ↦ h (by rw [h0, Int.cast_zero]), fun h h0 ↦ h (Int.cast_eq_zero.mp h0)⟩

end CanonicalMeasure

/-! ### 2. Cohen's Integer-Transform Theorem -/

section CohenIntegerTransform

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Cohen's theorem for integer-valued Fourier–Stieltjes transforms**: every finite complex
Radon measure on a compact Hausdorff abelian group `G` whose Fourier–Stieltjes transform takes
values in `ℤ` is a finite `ℤ`-linear combination of character modulations of closed-subgroup
Haar measures. -/
theorem isCanonicalMeasure_of_isIntFourierMeasure {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) : IsCanonicalMeasure μ := by
  have hind : ∀ n : ℕ, ∀ σ : StrongDual ℂ C(G, ℂ),
      IsIntFourierMeasure σ → ‖σ‖ < (n : ℝ) → IsCanonicalMeasure σ := by
    intro n
    induction n with
    | zero =>
      intro σ _ hlt
      exact absurd hlt (by simp [norm_nonneg σ])
    | succ n ih =>
      intro σ hσ hlt
      by_cases hσ0 : σ = 0
      · subst hσ0; exact isCanonicalMeasure_zero
      · obtain ⟨H, hH, s, c, _, _, hac_eq, hac_norm⟩ :=
          exists_acPart_eq_finsetSum_subgroupHaar hσ hσ0
        let m := subgroupHaarMeasure hH
        have hac_can : IsCanonicalMeasure (ComplexRadon.acPart σ m) :=
          hac_eq ▸ isCanonicalMeasure_finsetSum_subgroupHaar hH s c
        have hsing_eq : ComplexRadon.singPart σ m = σ - ComplexRadon.acPart σ m :=
          eq_sub_of_add_eq' (ComplexRadon.acPart_add_singPart σ m)
        have hsing_int : IsIntFourierMeasure (ComplexRadon.singPart σ m) :=
          hsing_eq ▸ hσ.sub hac_can.isIntFourierMeasure
        have hsing_lt : ‖ComplexRadon.singPart σ m‖ < (n : ℝ) := by
          have hadd := ComplexRadon.norm_acPart_add_norm_singPart σ m
          have hlt' : ‖σ‖ < (n : ℝ) + 1 := by exact_mod_cast hlt
          linarith
        rw [← ComplexRadon.acPart_add_singPart σ m]
        exact hac_can.add (ih (ComplexRadon.singPart σ m) hsing_int hsing_lt)
  exact hind (Nat.floor ‖μ‖ + 1) μ hμ (by exact_mod_cast Nat.lt_floor_add_one ‖μ‖)

/-- Full characterization: a finite complex Radon measure on a compact Hausdorff abelian group `G`
is canonical if and only if its Fourier–Stieltjes transform is integer-valued. -/
theorem isCanonicalMeasure_iff_isIntFourierMeasure (μ : StrongDual ℂ C(G, ℂ)) :
    IsCanonicalMeasure μ ↔ IsIntFourierMeasure μ :=
  ⟨IsCanonicalMeasure.isIntFourierMeasure, isCanonicalMeasure_of_isIntFourierMeasure⟩

end CohenIntegerTransform

/-! ### 3. Cohen's Idempotent Measure Theorem (Multiplicative) -/

section CohenIdempotent

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Cohen's Idempotent Theorem**: if `μ : StrongDual ℂ C(G, ℂ)` is an idempotent measure on a
compact Hausdorff abelian group `G`, then `{γ : PontryaginDual G | fourierStieltjes μ γ = 1}`
lies in the coset ring `Subgroup.cosetRing (PontryaginDual G)`. -/
theorem mem_cosetRing_of_isIdempotentMeasure
    {μ : StrongDual ℂ C(G, ℂ)} (hμ : IsIdempotentMeasure μ) :
    {γ : PontryaginDual G | fourierStieltjes μ γ = 1} ∈ Subgroup.cosetRing (PontryaginDual G) := by
  have hcan := isCanonicalMeasure_of_isIntFourierMeasure hμ.isIntFourierMeasure
  have heq : {γ : PontryaginDual G | fourierStieltjes μ γ = 1} =
      {γ : PontryaginDual G | fourierStieltjes μ γ ≠ 0} := by
    ext γ
    simp only [Set.mem_ofPred_eq]
    rcases hμ γ with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [heq]
  exact hcan.support_fourierStieltjes_mem_cosetRing

omit [T2Space G] in
private lemma exists_canonical_fourierStieltjes_mul {μ ν : StrongDual ℂ C(G, ℂ)}
    (hμ : IsCanonicalMeasure μ) (hν : IsCanonicalMeasure ν) :
    ∃ ρ : StrongDual ℂ C(G, ℂ), IsCanonicalMeasure ρ ∧
      ∀ χ : PontryaginDual G,
        fourierStieltjes ρ χ = fourierStieltjes μ χ * fourierStieltjes ν χ := by
  classical
  have hbase : ∀ (γ₁ γ₂ : PontryaginDual G) {H₁ H₂ : Subgroup G}
      (hH₁ : IsClosed (H₁ : Set G)) (hH₂ : IsClosed (H₂ : Set G)),
      ∃ ρ : StrongDual ℂ C(G, ℂ), IsCanonicalMeasure ρ ∧
        ∀ χ : PontryaginDual G,
          fourierStieltjes ρ χ =
            fourierStieltjes (charMul γ₁ (subgroupHaarFunctional hH₁)) χ *
              fourierStieltjes (charMul γ₂ (subgroupHaarFunctional hH₂)) χ := by
    intro γ₁ γ₂ H₁ H₂ hH₁ hH₂
    let C₁ : Set (PontryaginDual G) := γ₁ • (PontryaginDual.dualAnnihilator H₁ : Set _)
    let C₂ : Set (PontryaginDual G) := γ₂ • (PontryaginDual.dualAnnihilator H₂ : Set _)
    by_cases hne : (C₁ ∩ C₂).Nonempty
    · obtain ⟨γ₀, hγ₀1, hγ₀2⟩ := hne
      let Λ := PontryaginDual.dualAnnihilator H₁ ⊓ PontryaginDual.dualAnnihilator H₂
      let K := PontryaginDual.annihilator Λ
      have hK : IsClosed (K : Set G) := PontryaginDual.isClosed_annihilator Λ
      refine ⟨charMul γ₀ (subgroupHaarFunctional hK),
        isCanonicalMeasure_charMul_subgroupHaarFunctional hK γ₀, fun χ ↦ ?_⟩
      rw [fourierStieltjes_charMul_subgroupHaarFunctional,
        fourierStieltjes_charMul_subgroupHaarFunctional,
        fourierStieltjes_charMul_subgroupHaarFunctional,
        PontryaginDual.dualAnnihilator_annihilator]
      have hinter : γ₀ • (Λ : Set (PontryaginDual G)) = C₁ ∩ C₂ := by
        ext η
        rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_inter_iff,
          Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, SetLike.mem_coe, SetLike.mem_coe,
          SetLike.mem_coe, Subgroup.mem_inf]
        rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe] at hγ₀1 hγ₀2
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by
              rw [show γ₁⁻¹ * η = (γ₁⁻¹ * γ₀) * (γ₀⁻¹ * η) from by group]
              exact (PontryaginDual.dualAnnihilator H₁).mul_mem hγ₀1 h1,
            by
              rw [show γ₂⁻¹ * η = (γ₂⁻¹ * γ₀) * (γ₀⁻¹ * η) from by group]
              exact (PontryaginDual.dualAnnihilator H₂).mul_mem hγ₀2 h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by
              rw [show γ₀⁻¹ * η = (γ₁⁻¹ * γ₀)⁻¹ * (γ₁⁻¹ * η) from by group]
              exact (PontryaginDual.dualAnnihilator H₁).mul_mem
                ((PontryaginDual.dualAnnihilator H₁).inv_mem hγ₀1) h1,
            by
              rw [show γ₀⁻¹ * η = (γ₂⁻¹ * γ₀)⁻¹ * (γ₂⁻¹ * η) from by group]
              exact (PontryaginDual.dualAnnihilator H₂).mul_mem
                ((PontryaginDual.dualAnnihilator H₂).inv_mem hγ₀2) h2⟩
      rw [hinter]
      dsimp only [C₁, C₂]
      split_ifs with h12 h1 h2 <;> simp_all
    · refine ⟨0, isCanonicalMeasure_zero, fun χ ↦ ?_⟩
      rw [fourierStieltjes_zero, fourierStieltjes_charMul_subgroupHaarFunctional,
        fourierStieltjes_charMul_subgroupHaarFunctional]
      split_ifs with h1 h2
      · exact (hne ⟨χ, h1, h2⟩).elim
      · simp
      · simp
      · simp
  obtain ⟨n, c₁, γ₁, H₁, hH₁, rfl⟩ := hμ
  obtain ⟨m, c₂, γ₂, H₂, hH₂, rfl⟩ := hν
  choose ρij hρij_can hρij_eq using fun i j ↦ hbase (γ₁ i) (γ₂ j) (hH₁ i) (hH₂ j)
  have hsum_can : ∀ {ι : Type} (s : Finset ι) (f : ι → StrongDual ℂ C(G, ℂ)),
      (∀ i ∈ s, IsCanonicalMeasure (f i)) → IsCanonicalMeasure (∑ i ∈ s, f i) := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCanonicalMeasure_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  let F : Fin n → StrongDual ℂ C(G, ℂ) :=
    fun i ↦ ∑ j : Fin m, ((c₁ i * c₂ j : ℤ) : ℂ) • ρij i j
  have hF_can : IsCanonicalMeasure (∑ i : Fin n, F i) := by
    refine hsum_can Finset.univ F fun i _ ↦ ?_
    exact hsum_can Finset.univ (fun j ↦ ((c₁ i * c₂ j : ℤ) : ℂ) • ρij i j)
      fun j _ ↦ (hρij_can i j).int_smul _
  refine ⟨∑ i : Fin n, F i, hF_can, fun χ ↦ ?_⟩
  have hsum_fs : ∀ {ι : Type} (s : Finset ι) (f : ι → StrongDual ℂ C(G, ℂ)),
      fourierStieltjes (∑ i ∈ s, f i) χ = ∑ i ∈ s, fourierStieltjes (f i) χ := fun s f ↦ by
    simp [fourierStieltjes_apply]
  rw [hsum_fs Finset.univ F,
    hsum_fs Finset.univ (fun i ↦ (c₁ i : ℂ) • MeasureTheory.charMul (γ₁ i)
      (subgroupHaarFunctional (hH₁ i))),
    hsum_fs Finset.univ (fun j ↦ (c₂ j : ℂ) • MeasureTheory.charMul (γ₂ j)
      (subgroupHaarFunctional (hH₂ j))),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsum_fs Finset.univ (fun j ↦ ((c₁ i * c₂ j : ℤ) : ℂ) • ρij i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierStieltjes_smul, fourierStieltjes_smul, fourierStieltjes_smul, hρij_eq i j χ]
  push_cast; ring

/-- Converse of Cohen's Idempotent Theorem: every set in `Subgroup.cosetRing (PontryaginDual G)`
is the Fourier–Stieltjes support of an idempotent measure on `G`. -/
theorem exists_isIdempotentMeasure_of_mem_cosetRing
    {S : Set (PontryaginDual G)} (hS : S ∈ Subgroup.cosetRing (PontryaginDual G)) :
    ∃ μ : StrongDual ℂ C(G, ℂ),
      IsIdempotentMeasure μ ∧ {γ : PontryaginDual G | fourierStieltjes μ γ = 1} = S := by
  classical
  refine Subgroup.cosetRing_induction
    (P := fun T ↦ ∃ μ : StrongDual ℂ C(G, ℂ),
      IsIdempotentMeasure μ ∧ {γ : PontryaginDual G | fourierStieltjes μ γ = 1} = T)
    (fun a Λ ↦ ?_) ?_ (fun T ih ↦ ?_) (fun T₁ T₂ ih₁ ih₂ ↦ ?_) hS
  · let H := PontryaginDual.annihilator Λ
    have hH : IsClosed (H : Set G) := PontryaginDual.isClosed_annihilator Λ
    refine ⟨charMul a (subgroupHaarFunctional hH), fun γ ↦ ?_, ?_⟩
    · rw [fourierStieltjes_charMul_subgroupHaarFunctional]; split_ifs <;> simp
    · ext γ
      rw [Set.mem_ofPred_eq, fourierStieltjes_charMul_subgroupHaarFunctional,
        PontryaginDual.dualAnnihilator_annihilator]
      split_ifs with h <;> simp [h]
  · exact ⟨0, fun _ ↦ Or.inl rfl, by ext γ; simp⟩
  · obtain ⟨μ, hμ_idem, hμ_supp⟩ := ih
    have hbot : IsClosed ((⊥ : Subgroup G) : Set G) := by
      change IsClosed ({(1 : G)} : Set G); exact isClosed_singleton
    let δ₁ := subgroupHaarFunctional hbot
    have hδ₁ : ∀ γ : PontryaginDual G, fourierStieltjes δ₁ γ = 1 := fun γ ↦ by
      have h1 := fourierStieltjes_charMul_subgroupHaarFunctional hbot 1 γ
      rw [charMul_one] at h1
      rw [h1]
      split_ifs with h
      · rfl
      · exfalso; exact h (by simp [PontryaginDual.mem_dualAnnihilator_iff])
    refine ⟨δ₁ - μ, fun γ ↦ ?_, ?_⟩
    · rw [fourierStieltjes_sub, hδ₁ γ]
      rcases hμ_idem γ with h0 | h1
      · rw [h0]; right; ring
      · rw [h1]; left; ring
    · ext γ
      rw [Set.mem_ofPred_eq, fourierStieltjes_sub, hδ₁ γ, Set.mem_compl_iff, ← hμ_supp,
        Set.mem_ofPred_eq]
      rcases hμ_idem γ with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
  · obtain ⟨μ₁, hμ₁_idem, hμ₁_supp⟩ := ih₁
    obtain ⟨μ₂, hμ₂_idem, hμ₂_supp⟩ := ih₂
    obtain ⟨ρ, _, hρ_eq⟩ := exists_canonical_fourierStieltjes_mul
      (isCanonicalMeasure_of_isIntFourierMeasure hμ₁_idem.isIntFourierMeasure)
      (isCanonicalMeasure_of_isIntFourierMeasure hμ₂_idem.isIntFourierMeasure)
    refine ⟨ρ, fun γ ↦ ?_, ?_⟩
    · rw [hρ_eq γ]
      rcases hμ₁_idem γ with h1 | h1 <;> rcases hμ₂_idem γ with h2 | h2
      · rw [h1, h2]; left; ring
      · rw [h1, h2]; left; ring
      · rw [h1, h2]; left; ring
      · rw [h1, h2]; right; ring
    · ext γ
      rw [Set.mem_ofPred_eq, hρ_eq γ, Set.mem_inter_iff, ← hμ₁_supp, ← hμ₂_supp,
        Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      rcases hμ₁_idem γ with h1 | h1 <;> rcases hμ₂_idem γ with h2 | h2
      · rw [h1, h2]; simp
      · rw [h1, h2]; simp
      · rw [h1, h2]; simp
      · rw [h1, h2]; simp

/-- **Full Cohen Idempotent Theorem**: a subset `S ⊆ PontryaginDual G` lies in the coset ring
if and only if it is `{γ | fourierStieltjes μ γ = 1}` for some idempotent measure `μ` on `G`. -/
theorem mem_cosetRing_iff_exists_isIdempotentMeasure (S : Set (PontryaginDual G)) :
    S ∈ Subgroup.cosetRing (PontryaginDual G) ↔
      ∃ μ : StrongDual ℂ C(G, ℂ),
        IsIdempotentMeasure μ ∧ {γ : PontryaginDual G | fourierStieltjes μ γ = 1} = S :=
  ⟨exists_isIdempotentMeasure_of_mem_cosetRing, fun ⟨_, hμ, hS⟩ ↦
    hS ▸ mem_cosetRing_of_isIdempotentMeasure hμ⟩

end CohenIdempotent

/-! ### 4. Additive Compact Abelian Group Version -/

section AdditiveCohenTheorem

private lemma mem_addCosetRing_of_mem_cosetRing {A : Type*} [Group A] {T : Set A}
    (hT : T ∈ Subgroup.cosetRing A) :
    Additive.ofMul '' T ∈ AddSubgroup.cosetRing (Additive A) := by
  refine Subgroup.cosetRing_induction
    (P := fun U ↦ Additive.ofMul '' U ∈ AddSubgroup.cosetRing (Additive A))
    (fun a H ↦ ?_) (by simp [AddSubgroup.empty_mem_cosetRing]) (fun U ih ↦ ?_)
    (fun U₁ U₂ ih₁ ih₂ ↦ ?_) hT
  · let K : AddSubgroup (Additive A) :=
      { carrier := {x : Additive A | Additive.toMul x ∈ H}
        add_mem' hx hy := H.mul_mem hx hy
        zero_mem' := H.one_mem
        neg_mem' hx := H.inv_mem hx }
    have heq :
        Additive.ofMul '' (a • (H : Set A)) = Additive.ofMul a +ᵥ (K : Set (Additive A)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
        exact Set.mem_smul_set_iff_inv_smul_mem.mp hy
      · intro hx
        refine ⟨Additive.toMul x, ?_, rfl⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
        exact Set.mem_vadd_set_iff_neg_vadd_mem.mp hx
    rw [heq]; exact AddSubgroup.coset_mem_cosetRing _ _
  · rw [Set.image_compl_eq Additive.ofMul.bijective]
    exact AddSubgroup.compl_mem_cosetRing ih
  · rw [Set.image_inter Additive.ofMul.injective]
    exact AddSubgroup.inter_mem_cosetRing ih₁ ih₂

private lemma mem_cosetRing_of_mem_addCosetRing {A : Type*} [Group A] {S : Set (Additive A)}
    (hS : S ∈ AddSubgroup.cosetRing (Additive A)) :
    Additive.toMul '' S ∈ Subgroup.cosetRing A := by
  refine AddSubgroup.cosetRing_induction
    (P := fun U ↦ Additive.toMul '' U ∈ Subgroup.cosetRing A)
    (fun a H ↦ ?_) (by simp [Subgroup.empty_mem_cosetRing]) (fun U ih ↦ ?_)
    (fun U₁ U₂ ih₁ ih₂ ↦ ?_) hS
  · let K : Subgroup A :=
      { carrier := {x : A | Additive.ofMul x ∈ H}
        mul_mem' hx hy := H.add_mem hx hy
        one_mem' := H.zero_mem
        inv_mem' hx := H.neg_mem hx }
    have heq : Additive.toMul '' (a +ᵥ (H : Set (Additive A))) =
        Additive.toMul a • (K : Set A) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
        exact Set.mem_vadd_set_iff_neg_vadd_mem.mp hy
      · intro hx
        refine ⟨Additive.ofMul x, ?_, rfl⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
        exact Set.mem_smul_set_iff_inv_smul_mem.mp hx
    rw [heq]; exact Subgroup.coset_mem_cosetRing _ _
  · rw [Set.image_compl_eq Additive.toMul.bijective]
    exact Subgroup.compl_mem_cosetRing ih
  · rw [Set.image_inter Additive.toMul.injective]
    exact Subgroup.inter_mem_cosetRing ih₁ ih₂

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

private def multiplicativeToStrongDual (ν : StrongDual ℂ C(Multiplicative G, ℂ)) :
    StrongDual ℂ C(G, ℂ) where
  toLinearMap :=
    { toFun f := ν ⟨fun x ↦ f (Multiplicative.toAdd x), f.continuous⟩
      map_add' f g := by
        change ν (⟨fun x ↦ f (Multiplicative.toAdd x), f.continuous⟩ +
          ⟨fun x ↦ g (Multiplicative.toAdd x), g.continuous⟩) = _
        rw [map_add]
      map_smul' c f := by
        change ν (c • ⟨fun x ↦ f (Multiplicative.toAdd x), f.continuous⟩) = _
        rw [map_smul]; rfl }
  cont := ν.continuous.comp
    (ContinuousMap.continuous_precomp ⟨Multiplicative.toAdd, continuous_id⟩)

omit [AddCommGroup G] in
private lemma strongDualToMultiplicative_multiplicativeToStrongDual
    (ν : StrongDual ℂ C(Multiplicative G, ℂ)) :
    strongDualToMultiplicative (multiplicativeToStrongDual ν) = ν := by
  ext f; rfl

variable [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Cohen's Integer-Transform Theorem (additive version)**: an additive compact Hausdorff
abelian group functional `μ` has integer-valued `addFourierStieltjes μ` iff
`strongDualToMultiplicative μ` is canonical. -/
theorem isCanonicalMeasure_strongDualToMultiplicative_iff (μ : StrongDual ℂ C(G, ℂ)) :
    (∀ γ : Additive (PontryaginDual (Multiplicative G)),
        ∃ k : ℤ, addFourierStieltjes μ γ = (k : ℂ)) ↔
      IsCanonicalMeasure (strongDualToMultiplicative μ) := by
  have : T2Space (Multiplicative G) := ‹T2Space G›
  rw [isCanonicalMeasure_iff_isIntFourierMeasure]
  exact ⟨fun h γ ↦ h (Additive.ofMul γ), fun h γ ↦ h (Additive.toMul γ)⟩

/-- **Cohen's Idempotent Theorem (additive version)**: if `addFourierStieltjes μ` takes values in
`{0, 1}`, then `{γ | addFourierStieltjes μ γ = 1}` belongs to
`AddSubgroup.cosetRing (Additive (PontryaginDual (Multiplicative G)))`. -/
theorem mem_addCosetRing_of_addFourierStieltjes {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : ∀ γ : Additive (PontryaginDual (Multiplicative G)),
      addFourierStieltjes μ γ = 0 ∨ addFourierStieltjes μ γ = 1) :
    {γ : Additive (PontryaginDual (Multiplicative G)) | addFourierStieltjes μ γ = 1} ∈
      AddSubgroup.cosetRing (Additive (PontryaginDual (Multiplicative G))) := by
  have : T2Space (Multiplicative G) := ‹T2Space G›
  have hm : IsIdempotentMeasure (strongDualToMultiplicative μ) := fun γ ↦
    hμ (Additive.ofMul γ)
  have hcos := mem_cosetRing_of_isIdempotentMeasure hm
  have himg : Additive.ofMul '' {γ : PontryaginDual (Multiplicative G) |
        fourierStieltjes (strongDualToMultiplicative μ) γ = 1} =
      {γ : Additive (PontryaginDual (Multiplicative G)) | addFourierStieltjes μ γ = 1} := by
    ext γ
    simp only [Set.mem_image, Set.mem_ofPred_eq, addFourierStieltjes_def]
    exact ⟨fun ⟨χ, hχ, hEq⟩ ↦ hEq ▸ hχ, fun hγ ↦ ⟨Additive.toMul γ, hγ, rfl⟩⟩
  rw [← himg]
  exact mem_addCosetRing_of_mem_cosetRing hcos

/-- **Full Cohen Idempotent Theorem (additive version)**: a subset
`S ⊆ Additive (PontryaginDual (Multiplicative G))` lies in `AddSubgroup.cosetRing` iff it is
`{γ | addFourierStieltjes μ γ = 1}` for some `0/1`-valued `addFourierStieltjes μ`. -/
theorem mem_addCosetRing_iff_exists_addFourierStieltjes
    (S : Set (Additive (PontryaginDual (Multiplicative G)))) :
    S ∈ AddSubgroup.cosetRing (Additive (PontryaginDual (Multiplicative G))) ↔
      ∃ μ : StrongDual ℂ C(G, ℂ),
        (∀ γ : Additive (PontryaginDual (Multiplicative G)),
          addFourierStieltjes μ γ = 0 ∨ addFourierStieltjes μ γ = 1) ∧
        {γ : Additive (PontryaginDual (Multiplicative G)) | addFourierStieltjes μ γ = 1} = S := by
  have : T2Space (Multiplicative G) := ‹T2Space G›
  constructor
  · intro hS
    obtain ⟨ν, hν_idem, hν_supp⟩ := exists_isIdempotentMeasure_of_mem_cosetRing
      (mem_cosetRing_of_mem_addCosetRing hS)
    refine ⟨multiplicativeToStrongDual ν, fun γ ↦ ?_, ?_⟩
    · change fourierStieltjes (strongDualToMultiplicative (multiplicativeToStrongDual ν))
          (Additive.toMul γ) = 0 ∨
        fourierStieltjes (strongDualToMultiplicative (multiplicativeToStrongDual ν))
          (Additive.toMul γ) = 1
      rw [strongDualToMultiplicative_multiplicativeToStrongDual]
      exact hν_idem (Additive.toMul γ)
    · ext γ
      simp only [Set.mem_ofPred_eq, addFourierStieltjes_def,
        strongDualToMultiplicative_multiplicativeToStrongDual]
      have hmem : Additive.toMul γ ∈ {χ : PontryaginDual (Multiplicative G) |
          fourierStieltjes ν χ = 1} ↔ Additive.toMul γ ∈ Additive.toMul '' S := by rw [hν_supp]
      simpa [Set.mem_image, Additive.toMul.injective.eq_iff] using hmem
  · rintro ⟨μ, hμ, rfl⟩
    exact mem_addCosetRing_of_addFourierStieltjes hμ

end AdditiveCohenTheorem

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isClosed_bot_circle : IsClosed ((⊥ : Subgroup Circle) : Set Circle) := by
  change IsClosed ({(1 : Circle)} : Set Circle); exact isClosed_singleton

private lemma isClosed_top_circle : IsClosed ((⊤ : Subgroup Circle) : Set Circle) :=
  isClosed_univ

private def circleIdChar : PontryaginDual Circle := ContinuousMonoidHom.id Circle

private lemma circleIdChar_ne_one : circleIdChar ≠ 1 := fun h ↦ by
  have h1 := DFunLike.congr_fun h (-1 : Circle)
  have h2 : (-1 : ℂ) = 1 := congrArg Subtype.val h1
  norm_num at h2

private lemma fourierStieltjes_circle_bot (γ : PontryaginDual Circle) :
    fourierStieltjes (subgroupHaarFunctional isClosed_bot_circle) γ = 1 := by
  have h := fourierStieltjes_charMul_subgroupHaarFunctional isClosed_bot_circle 1 γ
  rw [charMul_one] at h
  rw [h]
  split_ifs with hmem
  · rfl
  · exfalso; exact hmem (by simp [PontryaginDual.mem_dualAnnihilator_iff])

private lemma fourierStieltjes_circle_top (γ : PontryaginDual Circle) :
    fourierStieltjes (subgroupHaarFunctional isClosed_top_circle) γ =
      by classical exact if γ = 1 then 1 else 0 := by
  classical
  have h := fourierStieltjes_charMul_subgroupHaarFunctional isClosed_top_circle 1 γ
  rw [charMul_one] at h
  rw [h]
  refine if_congr ?_ rfl rfl
  simp only [one_smul, SetLike.mem_coe, PontryaginDual.mem_dualAnnihilator_iff,
    Subgroup.mem_top, forall_true_left]
  exact ⟨fun h1 ↦ PontryaginDual.ext h1, fun h1 x ↦ h1 ▸ rfl⟩

/-- Positive nontrivial witness on `Circle`: `δ₁ - m_Circle` is a nontrivial idempotent measure
whose Fourier–Stieltjes support `{1}ᶜ` lies in `Subgroup.cosetRing (PontryaginDual Circle)` and
is not a single coset. -/
theorem exists_nontrivial_idempotentMeasure_circle :
    ∃ μ : StrongDual ℂ C(Circle, ℂ),
      IsIdempotentMeasure μ ∧
      {γ : PontryaginDual Circle | fourierStieltjes μ γ = 1} ∈
        Subgroup.cosetRing (PontryaginDual Circle) ∧
      ∀ (a : PontryaginDual Circle) (Λ : Subgroup (PontryaginDual Circle)),
        {γ : PontryaginDual Circle | fourierStieltjes μ γ = 1} ≠ a • (Λ : Set _) := by
  classical
  let μ : StrongDual ℂ C(Circle, ℂ) :=
    subgroupHaarFunctional isClosed_bot_circle - subgroupHaarFunctional isClosed_top_circle
  have hμ_val : ∀ γ : PontryaginDual Circle,
      fourierStieltjes μ γ = if γ = 1 then 0 else 1 := fun γ ↦ by
    rw [fourierStieltjes_sub, fourierStieltjes_circle_bot, fourierStieltjes_circle_top]
    split_ifs <;> norm_num
  have hμ_idem : IsIdempotentMeasure μ := fun γ ↦ by
    rw [hμ_val γ]; split_ifs <;> simp
  refine ⟨μ, hμ_idem, mem_cosetRing_of_isIdempotentMeasure hμ_idem, fun a Λ heq ↦ ?_⟩
  have h1_not : (1 : PontryaginDual Circle) ∉ a • (Λ : Set _) := by
    rw [← heq, Set.mem_ofPred_eq, hμ_val]; simp
  have hid_mem : circleIdChar ∈ a • (Λ : Set _) := by
    rw [← heq, Set.mem_ofPred_eq, hμ_val]
    split_ifs with h
    · exact (circleIdChar_ne_one h).elim
    · trivial
  have hid2_ne : circleIdChar * circleIdChar ≠ 1 := fun h ↦ by
    let z : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    have hz : z * z = 1 := DFunLike.congr_fun h z
    have hval := congrArg Subtype.val hz
    change Complex.I * Complex.I = (1 : ℂ) at hval
    rw [Complex.I_mul_I] at hval; norm_num at hval
  have hid2_mem : circleIdChar * circleIdChar ∈ a • (Λ : Set _) := by
    rw [← heq, Set.mem_ofPred_eq, hμ_val]
    split_ifs with h
    · exact (hid2_ne h).elim
    · trivial
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe] at hid_mem hid2_mem h1_not
  have hstep : circleIdChar ∈ Λ := by
    convert Λ.mul_mem (Λ.inv_mem hid_mem) hid2_mem using 1; group
  have h1 : a⁻¹ * 1 ∈ Λ := by
    convert Λ.mul_mem hid_mem (Λ.inv_mem hstep) using 1; group
  exact h1_not h1

/-- Negative sharpness witness on `Circle`: `2 • m_Circle` has integer-valued Fourier–Stieltjes
transform (hence is canonical) but is not idempotent. -/
theorem exists_canonical_not_isIdempotentMeasure_circle :
    ∃ μ : StrongDual ℂ C(Circle, ℂ),
      IsCanonicalMeasure μ ∧ ¬ IsIdempotentMeasure μ := by
  let μ : StrongDual ℂ C(Circle, ℂ) := (2 : ℂ) • subgroupHaarFunctional isClosed_top_circle
  refine ⟨μ, ⟨1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ ⊤, fun _ ↦ isClosed_top_circle, by simp [μ]⟩,
    fun h ↦ ?_⟩
  have h1 : fourierStieltjes μ 1 = 2 := by
    rw [fourierStieltjes_smul, fourierStieltjes_circle_top]; simp
  rcases h 1 with h0 | h1'
  · rw [h1] at h0; norm_num at h0
  · rw [h1] at h1'; norm_num at h1'

/-- Negative witness on `Circle`: `(1 / 2) • m_Circle` is neither integer-valued nor canonical. -/
theorem exists_not_isIntFourierMeasure_circle :
    ∃ μ : StrongDual ℂ C(Circle, ℂ),
      ¬ IsIntFourierMeasure μ ∧ ¬ IsCanonicalMeasure μ := by
  let μ : StrongDual ℂ C(Circle, ℂ) :=
    ((2 : ℂ)⁻¹) • subgroupHaarFunctional isClosed_top_circle
  have hnot : ¬ IsIntFourierMeasure μ := fun h ↦ by
    obtain ⟨k, hk⟩ := h 1
    have h1 : fourierStieltjes μ 1 = (2 : ℂ)⁻¹ := by
      rw [fourierStieltjes_smul, fourierStieltjes_circle_top]; simp
    rw [h1] at hk
    have hmul : ((1 : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
      push_cast; linear_combination 2 * hk
    have h2k : (1 : ℤ) = 2 * k := Int.cast_injective hmul
    omega
  exact ⟨μ, hnot, fun hcan ↦ hnot hcan.isIntFourierMeasure⟩

/-- Non-tautology witness: the nonnegative integers `Set.Ici (0 : ℤ)` do not lie in the coset
ring `AddSubgroup.cosetRing ℤ`. -/
theorem ici_zero_not_mem_addCosetRing_int :
    Set.Ici (0 : ℤ) ∉ AddSubgroup.cosetRing ℤ := by
  let P : Set ℤ → Prop := fun S ↦
    ∃ (d : ℤ) (_ : 0 < d) (Q : Set ℤ),
      (∀ n : ℤ, n + d ∈ Q ↔ n ∈ Q) ∧ (symmDiff S Q).Finite
  have hP : ∀ S ∈ AddSubgroup.cosetRing ℤ, P S := fun S hS ↦ by
    refine AddSubgroup.cosetRing_induction (P := P) (fun a H ↦ ?_) ?_ (fun T ih ↦ ?_)
      (fun T₁ T₂ ih₁ ih₂ ↦ ?_) hS
    · by_cases hH : H = ⊥
      · refine ⟨1, zero_lt_one, ∅, fun _ ↦ Iff.rfl, ?_⟩
        rw [hH]
        have hsing : a +ᵥ ((⊥ : AddSubgroup ℤ) : Set ℤ) = {a} := by
          ext x; simp [eq_comm]
        rw [hsing]; simp
      · obtain ⟨d₀, hd₀H, hd₀ne⟩ : ∃ d₀ ∈ H, d₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hH (le_antisymm (fun x hx ↦ hall x hx) bot_le)
        refine ⟨|d₀|, abs_pos.mpr hd₀ne, a +ᵥ (H : Set ℤ), fun n ↦ ?_, by simp⟩
        have habs_mem : |d₀| ∈ H := by
          rcases le_total 0 d₀ with h | h
          · rwa [abs_of_nonneg h]
          · rw [abs_of_nonpos h]; exact H.neg_mem hd₀H
        simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
        exact ⟨fun h ↦ by
            have heq : -a + (n + |d₀|) - |d₀| = -a + n := by ring
            exact heq ▸ H.sub_mem h habs_mem,
          fun h ↦ by
            have heq : -a + n + |d₀| = -a + (n + |d₀|) := by ring
            exact heq ▸ H.add_mem h habs_mem⟩
    · exact ⟨1, zero_lt_one, ∅, fun _ ↦ Iff.rfl, by simp⟩
    · obtain ⟨d, hd, Q, hQ, hfin⟩ := ih
      refine ⟨d, hd, Qᶜ, fun n ↦ not_congr (hQ n), ?_⟩
      have heq : symmDiff Tᶜ Qᶜ = symmDiff T Q := by ext x; simp [Set.mem_symmDiff]
      rwa [heq]
    · obtain ⟨d₁, hd₁, Q₁, hQ₁, hfin₁⟩ := ih₁
      obtain ⟨d₂, hd₂, Q₂, hQ₂, hfin₂⟩ := ih₂
      have hper (Q : Set ℤ) (d : ℤ) (hQ : ∀ n, n + d ∈ Q ↔ n ∈ Q) :
          ∀ (k : ℕ) (n : ℤ), n + (k : ℤ) * d ∈ Q ↔ n ∈ Q := fun k ↦ by
        induction k with
        | zero => intro n; simp
        | succ k ihk =>
          intro n
          have : n + ((k + 1 : ℕ) : ℤ) * d = (n + (k : ℤ) * d) + d := by push_cast; ring
          rw [this, hQ, ihk]
      refine ⟨d₁ * d₂, mul_pos hd₁ hd₂, Q₁ ∩ Q₂, fun n ↦ ?_, ?_⟩
      · have h1 : n + d₁ * d₂ ∈ Q₁ ↔ n ∈ Q₁ := by
          rw [mul_comm, ← Int.natAbs_of_nonneg hd₂.le]; exact hper Q₁ d₁ hQ₁ d₂.natAbs n
        have h2 : n + d₁ * d₂ ∈ Q₂ ↔ n ∈ Q₂ := by
          rw [← Int.natAbs_of_nonneg hd₁.le]; exact hper Q₂ d₂ hQ₂ d₁.natAbs n
        exact and_congr h1 h2
      · refine (hfin₁.union hfin₂).subset fun x hx ↦ ?_
        simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢; tauto
  intro hmem
  obtain ⟨d, hd, Q, hQ, hfin⟩ := hP _ hmem
  have hper : ∀ (k : ℤ) (n : ℤ), n + k * d ∈ Q ↔ n ∈ Q := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have : n + (k + 1) * d = (n + k * d) + d := by ring
      rw [this, hQ, ih]
    | pred k ih =>
      intro n
      have : n + (-(k : ℤ) - 1) * d + d = n + -(k : ℤ) * d := by ring
      rw [← hQ, this, ih]
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ x ∈ symmDiff (Set.Ici (0 : ℤ)) Q, x.natAbs ≤ B :=
    ⟨(hfin.toFinset.image Int.natAbs).sup id, fun x hx ↦
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩)⟩
  let k : ℤ := (B : ℤ) + 1
  have hkpos : 0 < k := by positivity
  have hkd_ge : B + 1 ≤ (k * d).natAbs := by
    have hkd : ((k * d).natAbs : ℤ) = k * d := Int.natAbs_of_nonneg (mul_pos hkpos hd).le
    have h1 : (B : ℤ) + 1 ≤ k * d := by nlinarith
    omega
  have hkd_in_Q : k * d ∈ Q := by
    by_contra hnot
    have hle := hB (k * d) (Or.inl ⟨(mul_pos hkpos hd).le, hnot⟩)
    omega
  have hneg_in_Q : -(k * d) ∈ Q := by
    have h0 : (0 : ℤ) ∈ Q := (hper k 0).mp (by simpa using hkd_in_Q)
    simpa [neg_mul] using (hper (-k) 0).mpr h0
  have hneg_not_Ici : -(k * d) ∉ Set.Ici (0 : ℤ) := by
    simp only [Set.mem_Ici, not_le]; linarith [mul_pos hkpos hd]
  have hle := hB (-(k * d)) (Or.inr ⟨hneg_in_Q, hneg_not_Ici⟩)
  rw [Int.natAbs_neg] at hle
  omega

/-- Non-tautology witness on `PontryaginDual Circle`: not every subset of `PontryaginDual Circle`
belongs to `Subgroup.cosetRing (PontryaginDual Circle)`. -/
theorem exists_not_mem_cosetRing_circle :
    ∃ S : Set (PontryaginDual Circle), S ∉ Subgroup.cosetRing (PontryaginDual Circle) := by
  let φ : Multiplicative ℤ →* PontryaginDual Circle :=
    { toFun n := circleIdChar ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' a b := zpow_add circleIdChar (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    change circleIdChar ^ (Multiplicative.toAdd a) = circleIdChar ^ (Multiplicative.toAdd b) at hab
    have hdiff : circleIdChar ^ (Multiplicative.toAdd a - Multiplicative.toAdd b) = 1 := by
      rw [zpow_sub, hab, mul_inv_cancel]
    set k : ℤ := Multiplicative.toAdd a - Multiplicative.toAdd b
    have hk0 : k = 0 := by
      by_contra hk
      let z : Circle := Circle.exp (Real.pi / (k : ℝ))
      let ev : PontryaginDual Circle →* Circle :=
        { toFun χ := χ z
          map_one' := rfl
          map_mul' _ _ := rfl }
      have hz : ev (circleIdChar ^ k) = 1 := DFunLike.congr_fun hdiff z
      have hpow : ev (circleIdChar ^ k) = z ^ k := by
        rw [map_zpow]; rfl
      have hzk : z ^ k = Circle.exp ((k : ℝ) * (Real.pi / (k : ℝ))) := by
        dsimp [z]; rw [Circle.exp_intCast_mul]
      rw [hpow, hzk, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk)] at hz
      have hval := congrArg Subtype.val hz
      simp [Circle.coe_exp, Complex.exp_pi_mul_I] at hval
      norm_num at hval
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp hk0)
  let S : Set (PontryaginDual Circle) := φ '' (Multiplicative.ofAdd '' Set.Ici (0 : ℤ))
  refine ⟨S, fun hS ↦ ici_zero_not_mem_addCosetRing_int ?_⟩
  have hpre : Multiplicative.ofAdd '' Set.Ici (0 : ℤ) ∈ Subgroup.cosetRing (Multiplicative ℤ) := by
    have h1 := Subgroup.preimage_mem_cosetRing φ hS
    rwa [Set.preimage_image_eq _ hφ_inj] at h1
  have htrans : ∀ T ∈ Subgroup.cosetRing (Multiplicative ℤ),
      Multiplicative.toAdd '' T ∈ AddSubgroup.cosetRing ℤ := fun T hT ↦ by
    refine Subgroup.cosetRing_induction (P := fun U ↦ Multiplicative.toAdd '' U ∈
      AddSubgroup.cosetRing ℤ) (fun a H ↦ ?_) (by simp [AddSubgroup.empty_mem_cosetRing])
      (fun U ih ↦ ?_) (fun U₁ U₂ ih₁ ih₂ ↦ ?_) hT
    · let K : AddSubgroup ℤ :=
        { carrier := {x : ℤ | Multiplicative.ofAdd x ∈ H}
          add_mem' hx hy := H.mul_mem hx hy
          zero_mem' := H.one_mem
          neg_mem' hx := H.inv_mem hx }
      have heq : Multiplicative.toAdd '' (a • (H : Set (Multiplicative ℤ))) =
          Multiplicative.toAdd a +ᵥ (K : Set ℤ) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
          exact Set.mem_smul_set_iff_inv_smul_mem.mp hy
        · intro hx
          refine ⟨Multiplicative.ofAdd x, ?_, rfl⟩
          rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
          exact Set.mem_vadd_set_iff_neg_vadd_mem.mp hx
      rw [heq]; exact AddSubgroup.coset_mem_cosetRing _ _
    · rw [Set.image_compl_eq Multiplicative.toAdd.bijective]
      exact AddSubgroup.compl_mem_cosetRing ih
    · rw [Set.image_inter Multiplicative.toAdd.injective]
      exact AddSubgroup.inter_mem_cosetRing ih₁ ih₂
  have hmem := htrans _ hpre
  rwa [Set.image_image, show (fun x : ℤ ↦ Multiplicative.toAdd (Multiplicative.ofAdd x)) = id from
    rfl, Set.image_id] at hmem

end Witnesses

end MeasureTheory
