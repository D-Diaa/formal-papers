module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKE
public import PaperLib.RingTheory.HahnSeries.ValuationSubring

import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKEVal
import PaperLib.RingTheory.HahnSeries.PClosed

/-!
# Equal-Characteristic-Zero Ax–Kochen–Ershov Theorem for Divisible Henselian Valued Fields

This module completes the back-and-forth proof of the equal-characteristic-zero Ax–Kochen–Ershov
theorem (`FirstOrder.ValuedField.valElemEquiv_of_henselian_divisible_charZero`) for nontrivial
Henselian valued fields with divisible value groups, deduces elementary equivalence of Hahn series
fields over `ℚ` with elementarily equivalent characteristic-zero residue fields, and establishes
concrete positive and negative sharpness witnesses, all under standard Lean axioms.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language IsLocalRing Polynomial ValuationSubring Cardinal

open FirstOrder.ValuedField
open PaperLib.ValuationSubring

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Forth Extension Step and Saturated Back-and-Forth -/

section BackAndForthMain

private noncomputable def coeffFieldRingEquiv {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (kA : Subfield K) (hkA : (kA : Set K) ⊆ A)
    (hbij : Function.Bijective (fun x : kA ↦ residue A ⟨x.1, hkA x.2⟩)) :
    kA ≃+* ResidueField A :=
  RingEquiv.ofBijective
    ({ toFun := fun x : kA ↦ residue A ⟨x.1, hkA x.2⟩
       map_one' := map_one (residue A), map_zero' := map_zero (residue A)
       map_mul' := fun x y ↦ map_mul (residue A) ⟨x.1, hkA x.2⟩ ⟨y.1, hkA y.2⟩
       map_add' := fun x y ↦ map_add (residue A) ⟨x.1, hkA x.2⟩ ⟨y.1, hkA y.2⟩ } :
      kA →+* ResidueField A) hbij

private lemma exists_triple_forth {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B] [CharZero (ResidueField A)]
    (hsatA : @Language.IsLambdaSaturated Language.valuedRing K (valStructure A) (Order.succ ℵ₀))
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    (hB_ne : B ≠ ⊤) (hA_div : A.IsDivisibleValueGroup) (hB_div : B.IsDivisibleValueGroup)
    {kA : Subfield K} {kB : Subfield L} (hkA : (kA : Set K) ⊆ A) (hkB : (kB : Set L) ⊆ B)
    (eA : kA ≃+* ResidueField A) (eB : kB ≃+* ResidueField B)
    (heA : ∀ c : kA, eA c = residue A ⟨c.1, hkA c.2⟩)
    (t₀ : PartialIso A B kA kB) (a : K) :
    ∃ t' : PartialIso A B kA kB, t₀.le t' ∧ a ∈ t'.E := by
  classical
  have _ : CharZero K := charZero_of_charZero_residueField A
  have _ : CharZero kA := charZero_of_ringHom eA.toRingHom
  have hstep : ∀ t : PartialIso A B kA kB,
      ∃ t' : PartialIso A B kA kB, t.le t' ∧
        (∀ z ∈ IntermediateField.adjoin t.E ({a} : Set K), z ∈ A →
          ∃ c : t'.E, (c : K) ∈ A ∧ A.valuation (z - c) < 1) ∧
        (∀ z ∈ IntermediateField.adjoin t.E ({a} : Set K), z ≠ 0 →
          ∃ d : t'.E, A.valuation z = A.valuation (d : K)) := fun t ↦ by
    have _ : Countable t.E := t.cnt
    have _ : Countable (IntermediateField.adjoin t.E ({a} : Set K)) :=
      countable_adjoin_singleton t.E a
    let Ea := IntermediateField.adjoin t.E ({a} : Set K)
    let S_res : Set kA := (t.kE : Set kA) ∪
      { c : kA | ∃ (z : Ea) (hz : (z : K) ∈ A), c = eA.symm (residue A ⟨z.1, hz⟩) }
    have hkE_cnt : Countable (t.kE : Set kA) := Function.Injective.countable
      (f := fun c : (t.kE : Set kA) ↦
        (⟨c.1.1, t.hE ⟨c.1, mem_elemSubToSubfield_iff.mpr c.2⟩⟩ : t.E))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : t.E ↦ (u : K)) h)))
    have hS2_cnt : Countable
        ({ c : kA | ∃ (z : Ea) (hz : (z : K) ∈ A), c =
          eA.symm (residue A ⟨z.1, hz⟩) } : Set kA) := by
      let f : { z : Ea // (z : K) ∈ A } → kA := fun z ↦ eA.symm (residue A ⟨z.1.1, z.2⟩)
      exact (Set.countable_range f).mono (by rintro c ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)
    have _ : Countable S_res := (Set.Countable.union hkE_cnt hS2_cnt).to_subtype
    obtain ⟨kE', hkE'_sub, _⟩ := exists_countable_elemSub_superset S_res
    obtain ⟨t₁, ht_t₁, hkE'_le⟩ := exists_partialIso_extend_res hsatB hkA hkB eA eB
      t kE' (fun _ hc ↦ hkE'_sub (Or.inl hc))
    obtain ⟨enumEa, henumEa⟩ := exists_surjective_nat Ea
    have hval_step : ∀ (u : PartialIso A B kA kB) (n : ℕ),
        ∃ u' : PartialIso A B kA kB, u.le u' ∧
          ((enumEa n : K) ≠ 0 → ∃ d : u'.E, A.valuation (enumEa n : K) = A.valuation (d : K)) :=
      fun u n ↦ by
        by_cases h0 : (enumEa n : K) = 0
        · exact ⟨u, u.le_refl, fun h ↦ (h h0).elim⟩
        · obtain ⟨u', huu', d, hd⟩ :=
            exists_partialIso_extend_val hsatA hsatB hB_ne hA_div hB_div u h0
          exact ⟨u', huu', fun _ ↦ ⟨d, hd.symm⟩⟩
    let vseq : ℕ → PartialIso A B kA kB :=
      Nat.rec t₁ fun n u ↦ Classical.choose (hval_step u n)
    have hvseq := fun n ↦ Classical.choose_spec (hval_step (vseq n) n)
    let t' := partialIsoISupNat vseq fun n ↦ (hvseq n).1
    have ht₁_t' := partialIso_le_iSupNat vseq (fun n ↦ (hvseq n).1) 0
    refine ⟨t', PartialIso.le_trans ht_t₁ ht₁_t', ?_, ?_⟩
    · intro z hzEa hzA
      let c : kA := eA.symm (residue A ⟨z, hzA⟩)
      have hc_mem : c ∈ t'.kE :=
        (PartialIso.le_iff.mp ht₁_t').2.2.1
          (hkE'_le (hkE'_sub (Or.inr ⟨⟨z, hzEa⟩, hzA, rfl⟩)))
      refine ⟨⟨c.1, t'.hE ⟨c, mem_elemSubToSubfield_iff.mpr hc_mem⟩⟩, hkA c.2, ?_⟩
      have hsub_max : (⟨z, hzA⟩ - ⟨c.1, hkA c.2⟩ : A) ∈ maximalIdeal A := by
        rw [← residue_eq_zero_iff, map_sub, ← heA c, eA.apply_symm_apply, sub_self]
      exact (A.mem_nonunits_iff).mp (coe_mem_nonunits_iff.mpr hsub_max)
    · intro z hzEa hz0; obtain ⟨n, hn⟩ := henumEa ⟨z, hzEa⟩
      have hn' : (enumEa n : K) = z := congrArg Subtype.val hn
      obtain ⟨d, hd⟩ := (hvseq n).2 (hn' ▸ hz0)
      have hle_n :=
        (PartialIso.le_iff.mp (partialIso_le_iSupNat vseq (fun m ↦ (hvseq m).1) (n + 1))).1
      exact ⟨⟨d.1, hle_n d.2⟩, hn' ▸ hd⟩
  let chain : ℕ → PartialIso A B kA kB :=
    Nat.rec t₀ fun _ t ↦ Classical.choose (hstep t)
  have hchain := fun n ↦ Classical.choose_spec (hstep (chain n))
  let tω := partialIsoISupNat chain fun n ↦ (hchain n).1
  have ht₀_ω := partialIso_le_iSupNat chain (fun n ↦ (hchain n).1) 0
  by_cases ha : a ∈ tω.E; · exact ⟨tω, ht₀_ω, ha⟩
  have hEm : Monotone fun n ↦ (chain n).E :=
    monotone_nat_of_le_succ fun n ↦ (PartialIso.le_iff.mp (hchain n).1).1
  have hmem_stage : ∀ z ∈ IntermediateField.adjoin tω.E ({a} : Set K),
      ∃ n : ℕ, z ∈ IntermediateField.adjoin (chain n).E ({a} : Set K) := fun z hz ↦ by
    obtain ⟨P, Q, _, rfl⟩ := exists_aeval_div_of_mem_adjoin_eq hz
    have hmem_sup : ∀ x : tω.E, (x : K) ∈ (⨆ n, (chain n).E : Subfield K) := fun x ↦ by
      rw [← partialIsoISupNat_E chain (fun n ↦ (hchain n).1)]; exact x.2
    choose idx hidx using fun x : tω.E ↦
      (Subfield.mem_iSup_of_directed hEm.directed_le).mp (hmem_sup x)
    let N := max ((Finset.range (P.natDegree + 1)).sup fun i ↦ idx (P.coeff i))
      ((Finset.range (Q.natDegree + 1)).sup fun i ↦ idx (Q.coeff i))
    have haeval_in : ∀ (R : tω.E[X]), (∀ i < R.natDegree + 1, idx (R.coeff i) ≤ N) →
        Polynomial.aeval a R ∈ IntermediateField.adjoin (chain N).E ({a} : Set K) := fun R hR ↦ by
      rw [Polynomial.aeval_eq_sum_range]
      refine (IntermediateField.adjoin (chain N).E {a}).sum_mem fun i hi ↦ ?_
      rw [Algebra.smul_def]
      exact (IntermediateField.adjoin (chain N).E {a}).mul_mem
        (IntermediateField.algebraMap_mem (IntermediateField.adjoin (chain N).E {a})
          ⟨(R.coeff i : K), hEm (hR i (Finset.mem_range.mp hi)) (hidx (R.coeff i))⟩)
        (pow_mem (IntermediateField.subset_adjoin _ {a} (Set.mem_singleton a)) i)
    exact ⟨N, (IntermediateField.adjoin (chain N).E {a}).div_mem
      (haeval_in P fun i hi ↦ (Finset.le_sup (f := fun j ↦ idx (P.coeff j))
        (Finset.mem_range.mpr hi)).trans (le_max_left _ _))
      (haeval_in Q fun i hi ↦ (Finset.le_sup (f := fun j ↦ idx (Q.coeff j))
        (Finset.mem_range.mpr hi)).trans (le_max_right _ _))⟩
  obtain ⟨t', htω_t', ha'⟩ := exists_partialIso_extend_immediate hsatB tω ha
    (fun z hz hz0 ↦ by
      obtain ⟨n, hn⟩ := hmem_stage z hz; obtain ⟨d, hd⟩ := (hchain n).2.2 z hn hz0
      have hle_n :=
        (PartialIso.le_iff.mp (partialIso_le_iSupNat chain (fun m ↦ (hchain m).1) (n + 1))).1
      exact ⟨⟨d.1, hle_n d.2⟩, hd⟩)
    (fun z hz hzA ↦ by
      obtain ⟨n, hn⟩ := hmem_stage z hz; obtain ⟨c, hcA, hlt⟩ := (hchain n).2.1 z hn hzA
      have hle_n :=
        (PartialIso.le_iff.mp (partialIso_le_iSupNat chain (fun m ↦ (hchain m).1) (n + 1))).1
      exact ⟨⟨c.1, hle_n c.2⟩, hcA, hlt⟩)
  exact ⟨t', PartialIso.le_trans ht₀_ω htω_t', ha'⟩

private lemma valElemEquiv_of_saturated {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B]
    [CharZero (ResidueField A)] [CharZero (ResidueField B)]
    (hsatA : @Language.IsLambdaSaturated Language.valuedRing K (valStructure A) (Order.succ ℵ₀))
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤)
    (hA_div : A.IsDivisibleValueGroup) (hB_div : B.IsDivisibleValueGroup)
    (hres : RingElemEquiv (ResidueField A) (ResidueField B)) : ValElemEquiv A B := by
  have _ : CharZero K := charZero_of_charZero_residueField A
  have _ : CharZero L := charZero_of_charZero_residueField B
  obtain ⟨kA, hkA, hbijA⟩ := exists_coefficientField_of_henselian_equalChar A
    (by rw [ringChar.eq_zero, ringChar.eq_zero])
  obtain ⟨kB, hkB, hbijB⟩ := exists_coefficientField_of_henselian_equalChar B
    (by rw [ringChar.eq_zero, ringChar.eq_zero])
  let eA := coeffFieldRingEquiv A kA hkA hbijA; let eB := coeffFieldRingEquiv B kB hkB hbijB
  have _ : CharZero kA := charZero_of_ringHom eA.toRingHom
  let BFfam : ∀ (E : Subfield K) (F : Subfield L), (E ≃+* F) → Prop := fun E F f ↦
    ∃ (t : PartialIso A B kA kB) (hE : t.E = E) (_hF : t.F = F),
      ∀ x : E, (f x : L) = (t.f ⟨x.1, hE ▸ x.2⟩ : L)
  obtain ⟨t₀⟩ := exists_partialIso_init hsatB hkA hkB eA eB hres
  refine valElemEquiv_of_backAndForth BFfam ⟨t₀.E, t₀.F, t₀.f, t₀, rfl, rfl, fun _ ↦ rfl⟩ ?_ ?_ ?_
  · rintro E F f ⟨t, rfl, rfl, hf⟩ x
    rw [show f x = t.f x from Subtype.ext (hf x)]; exact (SetLike.ext_iff.mp t.val x).symm
  · rintro E F f ⟨t, rfl, rfl, hf⟩ a
    obtain ⟨t', hle, ha'⟩ :=
      exists_triple_forth hsatA hsatB hB_ne hA_div hB_div hkA hkB eA eB (fun _ ↦ rfl) t a
    rcases PartialIso.le_iff.mp hle with ⟨hEE', hFF', _, _, hf'⟩
    exact ⟨t'.E, t'.F, t'.f, hEE', ⟨t', rfl, rfl, fun _ ↦ rfl⟩, hFF', ha',
      fun x ↦ (hf' x).trans (hf x).symm⟩
  · rintro E F f ⟨t, rfl, rfl, hf⟩ b
    obtain ⟨t', hle, hb'⟩ := exists_triple_forth hsatB hsatA hA_ne hB_div hA_div hkB hkA eB eA
      (fun _ ↦ rfl) t.symm b
    rcases PartialIso.le_iff.mp hle with ⟨hFF'₀, hEE'₀, _, _, hf'₀⟩
    have hFF' : t.F ≤ t'.E := by rw [← PartialIso.symm_E t]; exact hFF'₀
    have hEE' : t.E ≤ t'.F := by rw [← PartialIso.symm_F t]; exact hEE'₀
    refine ⟨t'.F, t'.E, t'.f.symm, hEE',
      ⟨t'.symm, PartialIso.symm_E t', PartialIso.symm_F t',
        fun x ↦ (PartialIso.symm_f_apply t' _).symm⟩,
      hFF', hb', fun x ↦ ?_⟩
    have h1 : (t'.f ⟨(t.f x : L), hFF' (t.f x).2⟩ : K) = (x : K) := by
      have hfx : (t.f x : L) ∈ t.symm.E := by rw [PartialIso.symm_E t]; exact (t.f x).2
      have h2 := hf'₀ ⟨(t.f x : L), hfx⟩
      have h3 := PartialIso.symm_f_apply t hfx
      exact (h2.trans h3).trans (congrArg Subtype.val (t.f.symm_apply_apply x))
    have h3 : t'.f ⟨(t.f x : L), hFF' (t.f x).2⟩ = ⟨x.1, hEE' x.2⟩ := Subtype.ext h1
    simpa [hf x] using congrArg (fun z ↦ (t'.f.symm z : L)) h3.symm

end BackAndForthMain

/-! ### 2. Main Theorem, Hahn Series Corollaries, and Sharpness Witnesses -/

section MainTheoremAndWitnesses

/-- **Equal-characteristic-zero Ax–Kochen–Ershov theorem (divisible value group)**:
two nontrivial Henselian valued fields of residue characteristic zero with divisible value groups
and elementarily equivalent residue fields are elementarily equivalent as valued fields. -/
theorem valElemEquiv_of_henselian_divisible_charZero
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B]
    [CharZero (ResidueField A)] [CharZero (ResidueField B)]
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤)
    (hA_div : A.IsDivisibleValueGroup) (hB_div : B.IsDivisibleValueGroup)
    (hres : RingElemEquiv (ResidueField A) (ResidueField B)) : ValElemEquiv A B := by
  obtain ⟨K', _, A', hAA', hsatA'⟩ := exists_aleph1_saturated_valElemEquiv A
  obtain ⟨L', _, B', hBB', hsatB'⟩ := exists_aleph1_saturated_valElemEquiv B
  have _ : HenselianLocalRing A' := henselianLocalRing_of_valElemEquiv hAA' inferInstance
  have _ : HenselianLocalRing B' := henselianLocalRing_of_valElemEquiv hBB' inferInstance
  have hresA' := residueField_ringElemEquiv_of_valElemEquiv hAA'
  have hresB' := residueField_ringElemEquiv_of_valElemEquiv hBB'
  have _ : CharZero (ResidueField A') := hresA'.charZero_iff.mp inferInstance
  have _ : CharZero (ResidueField B') := hresB'.charZero_iff.mp inferInstance
  have hA'B' : ValElemEquiv A' B' := valElemEquiv_of_saturated hsatA' hsatB'
    (hAA'.ne_top_iff.mp hA_ne) (hBB'.ne_top_iff.mp hB_ne)
    (isDivisibleValueGroup_iff.mpr (divisible_valueGroup_of_valElemEquiv hAA'
      (isDivisibleValueGroup_iff.mp hA_div)))
    (isDivisibleValueGroup_iff.mpr (divisible_valueGroup_of_valElemEquiv hBB'
      (isDivisibleValueGroup_iff.mp hB_div)))
    (hresA'.symm.trans (hres.trans hresB'))
  exact hAA'.trans (hA'B'.trans hBB'.symm)

private lemma hahnSeries_orderTop_eq_coe_order {Γ : Type*} [LinearOrder Γ] [Zero Γ]
    {k : Type u} [Zero k] {x : HahnSeries Γ k} (hx : x ≠ 0) :
    x.orderTop = (x.order : WithTop Γ) := by
  rw [HahnSeries.orderTop_of_ne_zero hx, HahnSeries.order_of_ne hx]

private lemma hahnSeries_valuation_eq_iff_orderTop_eq {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {k : Type u} [_root_.Field k] {x y : HahnSeries Γ k}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (HahnSeries.valuation Γ k).valuationSubring.valuation x =
        (HahnSeries.valuation Γ k).valuationSubring.valuation y ↔ x.orderTop = y.orderTop := by
  let A := (HahnSeries.valuation Γ k).valuationSubring
  have hmem_iff : ∀ {a b : HahnSeries Γ k}, b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ b.orderTop ≤ a.orderTop) := fun {a b} hb ↦ by
    rw [← div_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hb)), ← map_div₀,
      A.valuation_le_one_iff, HahnSeries.mem_valuation_valuationSubring_iff]
    refine ⟨fun h0 ↦ ?_, fun hle ↦ ?_⟩
    · calc b.orderTop = 0 + b.orderTop := (zero_add _).symm
        _ ≤ (a / b).orderTop + b.orderTop := add_le_add h0 le_rfl
        _ = a.orderTop := by rw [← HahnSeries.orderTop_mul, div_mul_cancel₀ _ hb]
    · by_cases ha : a = 0; · subst ha; simp
      have hsum : (a / b).orderTop + b.orderTop = a.orderTop := by
        rw [← HahnSeries.orderTop_mul, div_mul_cancel₀ _ hb]
      rw [hahnSeries_orderTop_eq_coe_order (div_ne_zero ha hb)] at hsum ⊢
      rw [hahnSeries_orderTop_eq_coe_order hb, hahnSeries_orderTop_eq_coe_order ha] at hsum hle
      have h1 : (a / b).order + b.order = a.order := WithTop.coe_eq_coe.mp (by simpa using hsum)
      have h2 : b.order ≤ a.order := WithTop.coe_le_coe.mp hle
      change ((0 : Γ) : WithTop Γ) ≤ (((a / b).order : Γ) : WithTop Γ)
      rw [WithTop.coe_le_coe]
      exact le_of_add_le_add_right (a := b.order) (by rw [zero_add, h1]; exact h2)
  rw [le_antisymm_iff, le_antisymm_iff, hmem_iff hy, hmem_iff hx, and_comm]

private lemma isDivisibleValueGroup_hahnSeries_rat {k : Type u} [_root_.Field k] :
    (HahnSeries.valuation ℚ k).valuationSubring.IsDivisibleValueGroup := by
  let A := (HahnSeries.valuation ℚ k).valuationSubring
  rw [isDivisibleValueGroup_iff]; intro n hn g
  obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
  have hx0 : x ≠ 0 := fun h0 ↦ g.ne_zero (by rw [← hx, h0, map_zero])
  let y : HahnSeries ℚ k := HahnSeries.single (x.order / (n : ℚ)) (1 : k)
  have hy0 : y ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hyn_eq : y ^ n = HahnSeries.single x.order (1 : k) := by
    have hpow : ∀ m : ℕ, ∀ r : ℚ,
        (HahnSeries.single r (1 : k)) ^ m = HahnSeries.single ((m : ℚ) * r) (1 : k) := fun m r ↦ by
      induction m with
      | zero => simp [HahnSeries.single_zero_one]
      | succ m ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one,
          show (m : ℚ) * r + r = ((m + 1 : ℕ) : ℚ) * r by push_cast; ring]
    rw [hpow n (x.order / (n : ℚ)), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  refine ⟨Units.mk0 (A.valuation y) (A.valuation.ne_zero_iff.mpr hy0), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hyn_eq, ← hx,
    hahnSeries_valuation_eq_iff_orderTop_eq (HahnSeries.single_ne_zero one_ne_zero) hx0,
    HahnSeries.orderTop_single one_ne_zero, hahnSeries_orderTop_eq_coe_order hx0]

private noncomputable def residueFieldEquivHahnSeries (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (k : Type u) [_root_.Field k] :
    ResidueField (HahnSeries.valuation Γ k).valuationSubring ≃+* k :=
  let e1 := (HahnSeries.nonnegSubringRingEquivValuationSubring Γ k).symm
  let _ : IsLocalHom e1.toRingHom :=
    ⟨fun _ hx ↦ by simpa [e1.symm_apply_apply] using hx.map e1.symm.toRingHom⟩
  (RingEquiv.ofBijective (ResidueField.map e1.toRingHom)
    ⟨(ResidueField.map e1.toRingHom).injective, fun r ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective r
      refine ⟨residue _ (e1.symm a), ?_⟩
      rw [ResidueField.map_residue]
      change residue _ (e1 (e1.symm a)) = _
      rw [e1.apply_symm_apply]⟩).trans
    (HahnSeries.residueFieldNonnegSubringEquivField Γ k)

private lemma hahnSeries_rat_ne_top {k : Type u} [_root_.Field k] :
    (HahnSeries.valuation ℚ k).valuationSubring ≠ ⊤ := fun h ↦ by
  have hmem : HahnSeries.single (-1 : ℚ) (1 : k) ∈ (HahnSeries.valuation ℚ k).valuationSubring := by
    rw [h]; trivial
  rw [HahnSeries.mem_valuation_valuationSubring_iff, HahnSeries.orderTop_single one_ne_zero] at hmem
  change ((0 : ℚ) : WithTop ℚ) ≤ ((-1 : ℚ) : WithTop ℚ) at hmem
  rw [WithTop.coe_le_coe] at hmem; linarith

/-- Elementary equivalence of Hahn series fields `k₁⟦ℚ⟧` and `k₂⟦ℚ⟧` over elementarily equivalent
characteristic-zero residue fields `k₁` and `k₂`. -/
theorem valElemEquiv_hahnSeries_rat_of_ringElemEquiv
    {k₁ : Type u} {k₂ : Type v} [_root_.Field k₁] [_root_.Field k₂]
    [CharZero k₁] [CharZero k₂] (hres : RingElemEquiv k₁ k₂) :
    ValElemEquiv (HahnSeries.valuation ℚ k₁).valuationSubring
      (HahnSeries.valuation ℚ k₂).valuationSubring := by
  let e₁ := residueFieldEquivHahnSeries ℚ k₁; let e₂ := residueFieldEquivHahnSeries ℚ k₂
  have _ : CharZero (ResidueField (HahnSeries.valuation ℚ k₁).valuationSubring) :=
    charZero_of_ringHom e₁.toRingHom
  have _ : CharZero (ResidueField (HahnSeries.valuation ℚ k₂).valuationSubring) :=
    charZero_of_ringHom e₂.toRingHom
  exact valElemEquiv_of_henselian_divisible_charZero hahnSeries_rat_ne_top hahnSeries_rat_ne_top
    isDivisibleValueGroup_hahnSeries_rat isDivisibleValueGroup_hahnSeries_rat
    ((RingElemEquiv.of_ringEquiv e₁).trans (hres.trans (RingElemEquiv.of_ringEquiv e₂).symm))

/-- **Positive witness**: `HahnSeries ℚ ℚ` is elementarily equivalent as a valued field to
itself. -/
theorem valElemEquiv_hahnSeries_rat_self :
    ValElemEquiv (HahnSeries.valuation ℚ ℚ).valuationSubring
      (HahnSeries.valuation ℚ ℚ).valuationSubring :=
  valElemEquiv_hahnSeries_rat_of_ringElemEquiv (RingElemEquiv.refl ℚ)

/-- **Positive witness (non-isomorphic fields)**: any two Hahn series fields `k₁⟦ℚ⟧` and `k₂⟦ℚ⟧`
over algebraically closed fields of characteristic zero are elementarily equivalent as valued
fields. -/
theorem valElemEquiv_hahnSeries_rat_of_isAlgClosed
    {k₁ : Type u} {k₂ : Type v} [_root_.Field k₁] [_root_.Field k₂]
    [IsAlgClosed k₁] [IsAlgClosed k₂] [CharZero k₁] [CharZero k₂] :
    ValElemEquiv (HahnSeries.valuation ℚ k₁).valuationSubring
      (HahnSeries.valuation ℚ k₂).valuationSubring :=
  valElemEquiv_hahnSeries_rat_of_ringElemEquiv (RingElemEquiv.of_isAlgClosed_same_char 0)

/-- **Negative witness (sharpness of nontriviality)**: the trivially valued field `(ℚ, ⊤)` and
`ℚ⟦ℚ⟧` are both Henselian with divisible value group and residue field `≃ ℚ`, yet they are not
elementarily equivalent as valued fields. -/
theorem not_valElemEquiv_top_hahnSeries_rat_rat :
    ¬ ValElemEquiv (⊤ : ValuationSubring ℚ) (HahnSeries.valuation ℚ ℚ).valuationSubring :=
  fun h ↦ h.ne_top_iff.mpr hahnSeries_rat_ne_top rfl

/-- **Negative witness (sharpness of value-group divisibility)**: `ℚ⟦ℤ⟧` and `ℚ⟦ℚ⟧` are both
nontrivial Henselian valued fields with residue field `≃ ℚ`, yet they are not elementarily
equivalent as valued fields because `ℤ` is not `2`-divisible. -/
theorem not_valElemEquiv_hahnSeries_int_rat_of_nondivisible :
    ¬ ValElemEquiv (HahnSeries.valuation ℤ ℚ).valuationSubring
      (HahnSeries.valuation ℚ ℚ).valuationSubring := by
  intro h
  have hdivZ := divisible_valueGroup_of_valElemEquiv h.symm
    (isDivisibleValueGroup_iff.mp isDivisibleValueGroup_hahnSeries_rat)
  let A := (HahnSeries.valuation ℤ ℚ).valuationSubring
  let π : HahnSeries ℤ ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  have hπ0 : π ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  obtain ⟨u, hu⟩ :=
    hdivZ 2 (by decide) (Units.mk0 (A.valuation π) (A.valuation.ne_zero_iff.mpr hπ0))
  obtain ⟨y, hy⟩ := A.valuation_surjective (u : A.ValueGroup)
  have hy0 : y ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hy, h0, map_zero])
  have hord_eq := (hahnSeries_valuation_eq_iff_orderTop_eq (pow_ne_zero 2 hy0) hπ0).mp
    (by rw [map_pow, hy]; exact congrArg Units.val hu)
  rw [sq, HahnSeries.orderTop_mul, hahnSeries_orderTop_eq_coe_order hy0,
    HahnSeries.orderTop_single one_ne_zero] at hord_eq
  have h1 : y.order + y.order = 1 := WithTop.coe_eq_coe.mp (by simpa using hord_eq)
  omega

end MainTheoremAndWitnesses

end PaperLib.FirstOrder.ValuedField
