module

public import PaperLib.RepresentationTheory.SymmetricGroup.AlternatingCharDiff

import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Alternating Character Difference Branching on $A_a \times A_b$

Proves sign-odd restriction expansions of `SymmetricGroup.altCharDiff`:
- along `A_a × A_b → A_{a+b}` (`SymmetricGroup.exists_altCharDiff_finSumPerm_expansion`), with
  integer coefficients bounded in absolute value by Littlewood–Richardson coefficients and
  squaring to `1` when the Littlewood–Richardson coefficient is `1`;
- along `A_a → A_{a+1}` (`SymmetricGroup.exists_altCharDiff_finSumPerm_one_expansion`), with
  integer coefficients squaring to `1` when `c^lam_{α,(1)} = 1`.

## Main declarations

* `SymmetricGroup.exists_altCharDiff_finSumPerm_expansion`
* `SymmetricGroup.exists_altCharDiff_finSumPerm_one_expansion`
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open scoped BigOperators

namespace SymmetricGroup

open TauCeti

/-- **Sign-odd restriction expansion on $A_a \times A_b$**: for `2 ≤ a`, `2 ≤ b`, and a
self-conjugate partition `lam : (a + b).Partition`, there exist integers `ε α β : ℤ` with
`|(ε α β : ℝ)| ≤ littlewoodRichardsonCoeff α β lam`, `(ε α β)^2 = 1` whenever `α, β` are
self-conjugate and `littlewoodRichardsonCoeff α β lam = 1`, and for all `σ ∈ A_a` and `τ ∈ A_b`,
$$d_\lambda(\mathrm{finSumPerm}\,\sigma\,\tau) = \sum_{\alpha=\alpha',\,\beta=\beta'}
  \varepsilon(\alpha,\beta)\, d_\alpha(\sigma)\, d_\beta(\tau).$$ -/
theorem exists_altCharDiff_finSumPerm_expansion {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (lam : (a + b).Partition) (hlam : lam.conjugate = lam) :
    ∃ ε : a.Partition → b.Partition → ℤ,
      (∀ α β, |((ε α β : ℤ) : ℝ)| ≤ (littlewoodRichardsonCoeff α β lam : ℝ)) ∧
      (∀ α β, α.conjugate = α → β.conjugate = β →
        littlewoodRichardsonCoeff α β lam = 1 → (ε α β) ^ 2 = 1) ∧
      ∀ σ : Equiv.Perm (Fin a), σ ∈ alternatingGroup (Fin a) →
        ∀ τ : Equiv.Perm (Fin b), τ ∈ alternatingGroup (Fin b) →
          altCharDiff (by omega : 2 ≤ a + b) lam hlam (Equiv.Perm.finSumPerm σ τ) =
            ∑ α : a.Partition, ∑ β : b.Partition,
              if hα : α.conjugate = α then
                if hβ : β.conjugate = β then
                  (ε α β : ℂ) * altCharDiff ha α hα σ * altCharDiff hb β hβ τ
                else 0
              else 0 := by
  classical
  have hab : 2 ≤ a + b := by omega
  let Na := alternatingGroup (Fin a); let Nb := alternatingGroup (Fin b)
  let Nab := alternatingGroup (Fin (a + b))
  let ι : Na × Nb →* Nab :=
    { toFun := fun p ↦ ⟨Equiv.Perm.finSumPerm p.1.1 p.2.1, by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_finSumPerm,
          Equiv.Perm.mem_alternatingGroup.mp p.1.2, Equiv.Perm.mem_alternatingGroup.mp p.2.2,
          mul_one]⟩
      map_one' := Subtype.ext Equiv.Perm.finSumPerm_one
      map_mul' := fun p q ↦ Subtype.ext (Equiv.Perm.finSumPerm_mul p.1.1 q.1.1 p.2.1 q.2.1).symm }
  let _ : Invertible (Nat.card Na : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card Nb : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (Na × Nb) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let W₁ := (cliffordPair hab hlam).1; let W₂ := (cliffordPair hab hlam).2
  have hspec := cliffordPair_spec hab hlam
  let R₁ : FDRep ℂ (Na × Nb) := (Action.res (FGModuleCat ℂ) ι).obj W₁
  let R₂ : FDRep ℂ (Na × Nb) := (Action.res (FGModuleCat ℂ) ι).obj W₂
  let dR : ClassFunction ℂ (Na × Nb) := ClassFunction.ofFDRep R₁ - ClassFunction.ofFDRep R₂
  have hdR_val (x : Na) (y : Nb) : dR.1 (x, y) =
      altCharDiff hab lam hlam (Equiv.Perm.finSumPerm x.1 y.1) := by
    have hmem : Equiv.Perm.finSumPerm x.1 y.1 ∈ alternatingGroup (Fin (a + b)) := (ι (x, y)).2
    rw [altCharDiff_apply_mem hab lam hlam hmem]
    simp only [dR, Submodule.coe_sub, Pi.sub_apply, ClassFunction.ofFDRep_apply]
    rfl
  let sₐ : Equiv.Perm (Fin a) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hsₐ : sₐ ∉ Na := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by simp)]; decide
  let s_b : Equiv.Perm (Fin b) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hs_b : s_b ∉ Nb := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by simp)]; decide
  have hdR_flip_left (x : Na) (y : Nb) : dR.1 (MulAut.conjNormal sₐ x, y) = - dR.1 (x, y) := by
    rw [hdR_val, hdR_val]
    have hconj : Equiv.Perm.finSumPerm (MulAut.conjNormal sₐ x).1 y.1 =
        Equiv.Perm.finSumPerm sₐ 1 * Equiv.Perm.finSumPerm x.1 y.1 *
          (Equiv.Perm.finSumPerm sₐ 1)⁻¹ := by
      simp [Equiv.Perm.finSumPerm_mul, Equiv.Perm.finSumPerm_inv]
    rw [hconj, altCharDiff_conj, Equiv.Perm.sign_finSumPerm, map_one, mul_one,
      Equiv.Perm.sign_swap (by simp)]; simp
  have hdR_flip_right (x : Na) (y : Nb) : dR.1 (x, MulAut.conjNormal s_b y) = - dR.1 (x, y) := by
    rw [hdR_val, hdR_val]
    have hconj : Equiv.Perm.finSumPerm x.1 (MulAut.conjNormal s_b y).1 =
        Equiv.Perm.finSumPerm 1 s_b * Equiv.Perm.finSumPerm x.1 y.1 *
          (Equiv.Perm.finSumPerm 1 s_b)⁻¹ := by
      simp [Equiv.Perm.finSumPerm_mul, Equiv.Perm.finSumPerm_inv]
    rw [hconj, altCharDiff_conj, Equiv.Perm.sign_finSumPerm, map_one, one_mul,
      Equiv.Perm.sign_swap (by simp)]; simp
  let pairDiff (A : FDRep ℂ Na) (B : FDRep ℂ Nb) : ℂ :=
    ClassFunction.characterPairing
      (ClassFunction.ofFDRep (FDRep.of (Representation.externalTensor A.ρ B.ρ))) dR
  have hpair_iso {A A' : FDRep ℂ Na} {B B' : FDRep ℂ Nb} (eA : A ≅ A') (eB : B ≅ B') :
      pairDiff A B = pairDiff A' B' := by
    simp only [pairDiff]; refine congrArg (fun f ↦ ClassFunction.characterPairing f dR) ?_
    ext ⟨x, y⟩
    rw [ClassFunction.ofFDRep_apply, ClassFunction.ofFDRep_apply, FDRep.character_of,
      FDRep.character_of, Representation.char_externalTensor, Representation.char_externalTensor,
      FDRep.character_ρ, FDRep.character_ρ, FDRep.character_ρ, FDRep.character_ρ,
      FDRep.char_iso eA, FDRep.char_iso eB]
  have hpair_conj_left (A : FDRep ℂ Na) (B : FDRep ℂ Nb) :
      pairDiff (conjNormalFDRep sₐ A) B = - pairDiff A B := by
    simp only [pairDiff, ClassFunction.characterPairing_apply, ClassFunction.ofFDRep_apply,
      FDRep.character_of, Representation.char_externalTensor, FDRep.character_ρ]
    rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    let e : Na × Nb ≃ Na × Nb :=
      (MulAut.conjNormal sₐ : MulAut Na).toEquiv.prodCongr (Equiv.refl Nb)
    refine (Fintype.sum_equiv e _ _ fun ⟨x, y⟩ ↦ ?_).symm
    have h1 : (conjNormalFDRep sₐ A).character (MulAut.conjNormal sₐ x) = A.character x := by
      change A.character (MulAut.conjNormal sₐ⁻¹ (MulAut.conjNormal sₐ x)) = _
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have h2 : dR.1 (MulAut.conjNormal sₐ x, y)⁻¹ = - dR.1 (x, y)⁻¹ := by
      simp only [Prod.inv_mk, ← map_inv]; exact hdR_flip_left x⁻¹ y⁻¹
    change -(A.character x * B.character y * dR.1 (x, y)⁻¹) =
      (conjNormalFDRep sₐ A).character (MulAut.conjNormal sₐ x) * B.character y *
        dR.1 (MulAut.conjNormal sₐ x, y)⁻¹
    rw [h1, h2]; ring
  have hpair_conj_right (A : FDRep ℂ Na) (B : FDRep ℂ Nb) :
      pairDiff A (conjNormalFDRep s_b B) = - pairDiff A B := by
    simp only [pairDiff, ClassFunction.characterPairing_apply, ClassFunction.ofFDRep_apply,
      FDRep.character_of, Representation.char_externalTensor, FDRep.character_ρ]
    rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    let e : Na × Nb ≃ Na × Nb :=
      (Equiv.refl Na).prodCongr (MulAut.conjNormal s_b : MulAut Nb).toEquiv
    refine (Fintype.sum_equiv e _ _ fun ⟨x, y⟩ ↦ ?_).symm
    have h1 : (conjNormalFDRep s_b B).character (MulAut.conjNormal s_b y) = B.character y := by
      change B.character (MulAut.conjNormal s_b⁻¹ (MulAut.conjNormal s_b y)) = _
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have h2 : dR.1 (x, MulAut.conjNormal s_b y)⁻¹ = - dR.1 (x, y)⁻¹ := by
      simp only [Prod.inv_mk, ← map_inv]; exact hdR_flip_right x⁻¹ y⁻¹
    change -(A.character x * B.character y * dR.1 (x, y)⁻¹) =
      A.character x * (conjNormalFDRep s_b B).character (MulAut.conjNormal s_b y) *
        dR.1 (x, MulAut.conjNormal s_b y)⁻¹
    rw [h1, h2]; ring
  let m1 (α : a.Partition) (hα : α.conjugate = α) (β : b.Partition) (hβ : β.conjugate = β) : ℕ :=
    finrank ℂ (FDRep.of (Representation.externalTensor
      (cliffordPair ha hα).1.ρ (cliffordPair hb hβ).1.ρ) ⟶ R₁)
  let m2 (α : a.Partition) (hα : α.conjugate = α) (β : b.Partition) (hβ : β.conjugate = β) : ℕ :=
    finrank ℂ (FDRep.of (Representation.externalTensor
      (cliffordPair ha hα).1.ρ (cliffordPair hb hβ).1.ρ) ⟶ R₂)
  let ε : a.Partition → b.Partition → ℤ := fun α β ↦
    if hα : α.conjugate = α then
      if hβ : β.conjugate = β then (m1 α hα β hβ : ℤ) - (m2 α hα β hβ : ℤ) else 0
    else 0
  have hpair_ε (α : a.Partition) (hα : α.conjugate = α) (β : b.Partition) (hβ : β.conjugate = β) :
      pairDiff (cliffordPair ha hα).1 (cliffordPair hb hβ).1 = (ε α β : ℂ) := by
    simp only [pairDiff, dR, ε, dite_eq_left hα, dite_eq_left hβ, map_sub]
    rw [ClassFunction.characterPairing_symm _ (ClassFunction.ofFDRep R₁),
      ClassFunction.characterPairing_symm _ (ClassFunction.ofFDRep R₂),
      ClassFunction.characterPairing_ofFDRep_eq_finrank,
      ClassFunction.characterPairing_ofFDRep_eq_finrank]
    push_cast; rfl
  have hsum_m (α : a.Partition) (hα : α.conjugate = α) (β : b.Partition) (hβ : β.conjugate = β) :
      m1 α hα β hβ + m2 α hα β hβ = littlewoodRichardsonCoeff α β lam := by
    set A₁ := (cliffordPair ha hα).1; set B₁ := (cliffordPair hb hβ).1
    have hRsum_cf : ClassFunction.ofFDRep R₁ + ClassFunction.ofFDRep R₂ =
        ∑ α' : a.Partition, ∑ β' : b.Partition,
          (littlewoodRichardsonCoeff α' β' lam : ℂ) •
            ClassFunction.ofCharacter (Representation.externalTensor
              (Na.resFDRep (spechtModuleℂ α')).ρ (Nb.resFDRep (spechtModuleℂ β')).ρ) := by
      obtain ⟨iso⟩ := hspec.2.2.1; ext ⟨x, y⟩
      simp only [Submodule.coe_add, Pi.add_apply, ClassFunction.ofFDRep_apply, Submodule.coe_sum,
        Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
        ClassFunction.ofCharacter_apply, Representation.char_externalTensor]
      have hres : R₁.character (x, y) + R₂.character (x, y) =
          (spechtModuleℂ lam).character (Equiv.Perm.finSumPerm x.1 y.1) := by
        have h1 := congrFun (FDRep.char_iso iso) (ι (x, y))
        rw [FDRep.char_biprod, Pi.add_apply] at h1; exact h1.symm
      rw [hres, spechtChar_finSumPerm_eq_sum]
      exact Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ by
        rw [FDRep.character_ρ, FDRep.character_ρ, mul_assoc]; rfl
    have hpair_add : (m1 α hα β hβ + m2 α hα β hβ : ℂ) =
        ClassFunction.characterPairing (ClassFunction.ofFDRep R₁ + ClassFunction.ofFDRep R₂)
          (ClassFunction.ofCharacter (Representation.externalTensor A₁.ρ B₁.ρ)) := by
      have hAB : ClassFunction.ofCharacter (Representation.externalTensor A₁.ρ B₁.ρ) =
          ClassFunction.ofFDRep (FDRep.of (Representation.externalTensor A₁.ρ B₁.ρ)) := by
        rw [ClassFunction.ofFDRep_eq_ofCharacter, FDRep.of_ρ']
      rw [hAB, map_add, LinearMap.add_apply, ClassFunction.characterPairing_ofFDRep_eq_finrank,
        ClassFunction.characterPairing_ofFDRep_eq_finrank]
    rw [hRsum_cf, map_sum, LinearMap.sum_apply] at hpair_add
    have hterm (α' : a.Partition) (β' : b.Partition) :
        ClassFunction.characterPairing
          (ClassFunction.ofCharacter (Representation.externalTensor
            (Na.resFDRep (spechtModuleℂ α')).ρ (Nb.resFDRep (spechtModuleℂ β')).ρ))
          (ClassFunction.ofCharacter (Representation.externalTensor A₁.ρ B₁.ρ)) =
          (if α' = α then 1 else 0) * (if β' = β then 1 else 0) := by
      rw [Representation.characterPairing_externalTensor,
        ← ClassFunction.ofFDRep_eq_ofCharacter, ← ClassFunction.ofFDRep_eq_ofCharacter,
        ← ClassFunction.ofFDRep_eq_ofCharacter, ← ClassFunction.ofFDRep_eq_ofCharacter,
        ClassFunction.characterPairing_ofFDRep_eq_finrank,
        ClassFunction.characterPairing_ofFDRep_eq_finrank,
        finrank_hom_clifford_resSpecht ha hα α', finrank_hom_clifford_resSpecht hb hβ β']
      split_ifs <;> simp
    have hsum_eval : (∑ α' : a.Partition,
        ClassFunction.characterPairing (∑ β' : b.Partition,
          (littlewoodRichardsonCoeff α' β' lam : ℂ) • ClassFunction.ofCharacter
            (Representation.externalTensor (Na.resFDRep (spechtModuleℂ α')).ρ
              (Nb.resFDRep (spechtModuleℂ β')).ρ))
          (ClassFunction.ofCharacter (Representation.externalTensor A₁.ρ B₁.ρ))) =
        (littlewoodRichardsonCoeff α β lam : ℂ) := by
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hterm, smul_eq_mul]
      rw [Finset.sum_eq_single α (fun α' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right hne, zero_mul, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single β (fun β' _ hne ↦ by rw [ite_eq_right hne, mul_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hsum_eval] at hpair_add; exact_mod_cast hpair_add
  refine ⟨ε, fun α β ↦ ?_, fun α β hα hβ h1 ↦ ?_, fun σ hσ τ hτ ↦ ?_⟩
  · by_cases hα : α.conjugate = α
    · by_cases hβ : β.conjugate = β
      · simp only [ε, dite_eq_left hα, dite_eq_left hβ]
        have hs := hsum_m α hα β hβ
        have hle : |(m1 α hα β hβ : ℝ) - (m2 α hα β hβ : ℝ)| ≤
            (m1 α hα β hβ : ℝ) + (m2 α hα β hβ : ℝ) := by
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (m1 α hα β hβ),
            Nat.cast_nonneg (α := ℝ) (m2 α hα β hβ)]
        have hcast : ((m1 α hα β hβ : ℝ) + (m2 α hα β hβ : ℝ)) =
            (littlewoodRichardsonCoeff α β lam : ℝ) := by exact_mod_cast hs
        simpa [hcast] using hle
      · simp [ε, dite_eq_left hα, dite_eq_right hβ]
    · simp [ε, dite_eq_right hα]
  · simp only [ε, dite_eq_left hα, dite_eq_left hβ]
    have hs := hsum_m α hα β hβ; rw [h1] at hs
    have hcases : (m1 α hα β hβ = 1 ∧ m2 α hα β hβ = 0) ∨
        (m1 α hα β hβ = 0 ∧ m2 α hα β hβ = 1) := by omega
    rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [h1', h2']
  · -- Match pairings of `dR` and `F` against every irreducible `V ⊠ U` of `Na × Nb`.
    let extDiff (A₁ A₂ : FDRep ℂ Na) (B₁ B₂ : FDRep ℂ Nb) : ClassFunction ℂ (Na × Nb) :=
      ClassFunction.ofCharacter (Representation.externalTensor A₁.ρ B₁.ρ) -
      ClassFunction.ofCharacter (Representation.externalTensor A₁.ρ B₂.ρ) -
      ClassFunction.ofCharacter (Representation.externalTensor A₂.ρ B₁.ρ) +
      ClassFunction.ofCharacter (Representation.externalTensor A₂.ρ B₂.ρ)
    let F : ClassFunction ℂ (Na × Nb) :=
      ∑ α : a.Partition, ∑ β : b.Partition,
        if hα : α.conjugate = α then
          if hβ : β.conjugate = β then
            (ε α β : ℂ) • extDiff (cliffordPair ha hα).1 (cliffordPair ha hα).2
              (cliffordPair hb hβ).1 (cliffordPair hb hβ).2
          else 0
        else 0
    have hirr_prod : ∀ p : Fin (Nat.card (ConjClasses Na)) × Fin (Nat.card (ConjClasses Nb)),
        ((irreducibleRepresentation ℂ p.1).externalTensor
          (irreducibleRepresentation ℂ p.2)).IsIrreducible := fun p ↦
      Representation.isIrreducible_externalTensor _ _ inferInstance inferInstance
    have hpw_prod : Pairwise fun p q :
        Fin (Nat.card (ConjClasses Na)) × Fin (Nat.card (ConjClasses Nb)) ↦
        IsEmpty (((irreducibleRepresentation ℂ p.1).externalTensor
          (irreducibleRepresentation ℂ p.2)).Equiv
            ((irreducibleRepresentation ℂ q.1).externalTensor
              (irreducibleRepresentation ℂ q.2))) := fun p q hpq ↦ by
      dsimp only; rw [← not_nonempty_iff, Representation.nonempty_equiv_externalTensor_iff]
      rintro ⟨h1, h2⟩
      exact hpq (Prod.ext
        ((TauCeti.Representation.nonempty_equiv_iff_eq _
          (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)).mp h1)
        ((TauCeti.Representation.nonempty_equiv_iff_eq _
          (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)).mp h2))
    have hcard_prod : Nat.card (Fin (Nat.card (ConjClasses Na)) ×
        Fin (Nat.card (ConjClasses Nb))) = Nat.card (ConjClasses (Na × Nb)) := by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, ConjClasses.natCard_prod]
    have hcf_eq : dR = F := by
      refine ClassFunction.eq_of_forall_characterPairing_ofCharacter_eq
        (fun p : Fin (Nat.card (ConjClasses Na)) × Fin (Nat.card (ConjClasses Nb)) ↦
          (irreducibleRepresentation ℂ p.1).externalTensor (irreducibleRepresentation ℂ p.2))
        hpw_prod hcard_prod fun ⟨i, j⟩ ↦ ?_
      let V : FDRep ℂ Na := FDRep.of (irreducibleRepresentation ℂ i)
      let U : FDRep ℂ Nb := FDRep.of (irreducibleRepresentation ℂ j)
      have hV : Simple V :=
        (FDRep.simple_iff_isIrreducible V).mpr (by rw [FDRep.of_ρ']; infer_instance)
      have hU : Simple U :=
        (FDRep.simple_iff_isIrreducible U).mpr (by rw [FDRep.of_ρ']; infer_instance)
      have hVU_cf : ClassFunction.ofCharacter
          ((irreducibleRepresentation ℂ i).externalTensor (irreducibleRepresentation ℂ j)) =
          ClassFunction.ofFDRep (FDRep.of (Representation.externalTensor V.ρ U.ρ)) := by
        rw [ClassFunction.ofFDRep_eq_ofCharacter, FDRep.of_ρ']; rfl
      rw [hVU_cf]
      have hpair_ext (A₁ A₂ : FDRep ℂ Na) (B₁ B₂ : FDRep ℂ Nb) :
          ClassFunction.characterPairing
            (ClassFunction.ofFDRep (FDRep.of (Representation.externalTensor V.ρ U.ρ)))
            (extDiff A₁ A₂ B₁ B₂) =
          (ClassFunction.characterPairing (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep A₁) -
            ClassFunction.characterPairing (ClassFunction.ofFDRep V) (ClassFunction.ofFDRep A₂)) *
          (ClassFunction.characterPairing (ClassFunction.ofFDRep U) (ClassFunction.ofFDRep B₁) -
            ClassFunction.characterPairing (ClassFunction.ofFDRep U)
              (ClassFunction.ofFDRep B₂)) := by
        have hV' : ClassFunction.ofFDRep (FDRep.of (Representation.externalTensor V.ρ U.ρ)) =
            ClassFunction.ofCharacter (Representation.externalTensor V.ρ U.ρ) := by
          ext p; simp [ClassFunction.ofFDRep_apply, ClassFunction.ofCharacter_apply]
        rw [hV']
        simp only [extDiff, map_add, map_sub, Representation.characterPairing_externalTensor,
          ← ClassFunction.ofFDRep_eq_ofCharacter]; ring
      have hpair_F : ClassFunction.characterPairing
            (ClassFunction.ofFDRep (FDRep.of (Representation.externalTensor V.ρ U.ρ))) F =
          ∑ α : a.Partition, ∑ β : b.Partition,
            if hα : α.conjugate = α then
              if hβ : β.conjugate = β then
                (ε α β : ℂ) *
                (ClassFunction.characterPairing (ClassFunction.ofFDRep V)
                    (ClassFunction.ofFDRep (cliffordPair ha hα).1) -
                  ClassFunction.characterPairing (ClassFunction.ofFDRep V)
                    (ClassFunction.ofFDRep (cliffordPair ha hα).2)) *
                (ClassFunction.characterPairing (ClassFunction.ofFDRep U)
                    (ClassFunction.ofFDRep (cliffordPair hb hβ).1) -
                  ClassFunction.characterPairing (ClassFunction.ofFDRep U)
                    (ClassFunction.ofFDRep (cliffordPair hb hβ).2))
              else 0
            else 0 := by
        simp only [F, map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs with hα hβ
        · rw [map_smul, hpair_ext, smul_eq_mul, mul_assoc]
        · simp
        · simp
      rw [hpair_F]; change pairDiff V U = _
      rcases simple_alternatingGroup_dichotomy ha V with hVfix | ⟨α₀, hα₀, hV_iso⟩
      · obtain ⟨eV⟩ := hVfix sₐ hsₐ
        have h0 : pairDiff V U = 0 := by
          have h1 := hpair_conj_left V U; rw [hpair_iso eV (Iso.refl U)] at h1
          exact (mul_eq_zero.mp (by
            linear_combination h1 : (2 : ℂ) * pairDiff V U = 0)).resolve_left two_ne_zero
        rw [h0]; symm; refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
        split_ifs with hα hβ
        · rw [pairing_clifford_diff_eq_zero_of_fix ha sₐ hsₐ V eV α hα]; ring
        · rfl
        · rfl
      · rcases simple_alternatingGroup_dichotomy hb U with hUfix | ⟨β₀, hβ₀, hU_iso⟩
        · obtain ⟨eU⟩ := hUfix s_b hs_b
          have h0 : pairDiff V U = 0 := by
            have h1 := hpair_conj_right V U; rw [hpair_iso (Iso.refl V) eU] at h1
            exact (mul_eq_zero.mp (by
              linear_combination h1 : (2 : ℂ) * pairDiff V U = 0)).resolve_left two_ne_zero
          rw [h0]; symm; refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
          split_ifs with hα hβ
          · rw [pairing_clifford_diff_eq_zero_of_fix hb s_b hs_b U eU β hβ]; ring
          · rfl
          · rfl
        · have hspA := cliffordPair_spec ha hα₀; have hspB := cliffordPair_spec hb hβ₀
          have : Simple (cliffordPair ha hα₀).1 := hspA.1
          have : Simple (cliffordPair ha hα₀).2 := hspA.2.1
          have : Simple (cliffordPair hb hβ₀).1 := hspB.1
          have : Simple (cliffordPair hb hβ₀).2 := hspB.2.1
          rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ Finset.sum_eq_zero fun β _ ↦ by
            split_ifs with hα hβ
            · rw [pairing_clifford_diff_eq_zero_of_ne ha hα₀ hα hne V hV_iso]; ring
            · rfl
            · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single β₀ (fun β _ hne ↦ by
            rw [dite_eq_left hα₀]; split_ifs with hβ
            · rw [pairing_clifford_diff_eq_zero_of_ne hb hβ₀ hβ hne U hU_iso]; ring
            · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
          rw [dite_eq_left hα₀, dite_eq_left hβ₀]
          obtain ⟨eA12⟩ := hspA.2.2.2.2.1 sₐ hsₐ; obtain ⟨eB12⟩ := hspB.2.2.2.2.1 s_b hs_b
          have hA12 := hspA.2.2.2.1; have hB12 := hspB.2.2.2.1
          rcases hV_iso with hV1 | hV2 <;> rcases hU_iso with hU1 | hU2
          · obtain ⟨eV⟩ := hV1; obtain ⟨eU⟩ := hU1
            rw [hpair_iso eV eU, hpair_ε α₀ hα₀ β₀ hβ₀,
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eV⟩,
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hA12.elim (eV.symm ≪≫ e)),
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eU⟩,
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hB12.elim (eU.symm ≪≫ e))]; ring
          · obtain ⟨eV⟩ := hV1; obtain ⟨eU⟩ := hU2
            rw [hpair_iso eV (eU ≪≫ eB12.symm), hpair_conj_right, hpair_ε α₀ hα₀ β₀ hβ₀,
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eV⟩,
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hA12.elim (eV.symm ≪≫ e)),
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hB12.elim (e.symm ≪≫ eU)),
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eU⟩]; ring
          · obtain ⟨eV⟩ := hV2; obtain ⟨eU⟩ := hU1
            rw [hpair_iso (eV ≪≫ eA12.symm) eU, hpair_conj_left, hpair_ε α₀ hα₀ β₀ hβ₀,
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hA12.elim (e.symm ≪≫ eV)),
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eV⟩,
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eU⟩,
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hB12.elim (eU.symm ≪≫ e))]; ring
          · obtain ⟨eV⟩ := hV2; obtain ⟨eU⟩ := hU2
            rw [hpair_iso (eV ≪≫ eA12.symm) (eU ≪≫ eB12.symm), hpair_conj_left, hpair_conj_right,
              neg_neg, hpair_ε α₀ hα₀ β₀ hβ₀,
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hA12.elim (e.symm ≪≫ eV)),
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eV⟩,
              ClassFunction.characterPairing_ofFDRep_orthonormal,
              ite_eq_right (fun ⟨e⟩ ↦ hB12.elim (e.symm ≪≫ eU)),
              ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eU⟩]; ring
    have hval := congrArg (fun f : ClassFunction ℂ (Na × Nb) ↦ f.1 (⟨σ, hσ⟩, ⟨τ, hτ⟩)) hcf_eq
    rw [← hdR_val ⟨σ, hσ⟩ ⟨τ, hτ⟩, hval]
    simp only [F, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs with hα hβ
    · simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, extDiff, Submodule.coe_add,
        Submodule.coe_sub, Pi.add_apply, Pi.sub_apply, ClassFunction.ofCharacter_apply,
        Representation.char_externalTensor, FDRep.character_ρ]
      rw [altCharDiff_apply_mem ha α hα hσ, altCharDiff_apply_mem hb β hβ hτ]; ring
    · simp
    · simp

/-- Single-factor restriction expansion (`b = 1`): for `2 ≤ a` and self-conjugate
`lam : (a + 1).Partition`, there exist integers `ε1 α : ℤ` such that `(ε1 α)^2 = 1` when
`α = α'` and `littlewoodRichardsonCoeff α (Nat.Partition.indiscrete 1) lam = 1`, and for all
`σ ∈ A_a`, `altCharDiff lam (finSumPerm σ 1) = ∑ α=α', ε1 α * altCharDiff α σ`. -/
theorem exists_altCharDiff_finSumPerm_one_expansion {a : ℕ} (ha : 2 ≤ a)
    (lam : (a + 1).Partition) (hlam : lam.conjugate = lam) :
    ∃ ε1 : a.Partition → ℤ,
      (∀ α, α.conjugate = α →
        littlewoodRichardsonCoeff α (Nat.Partition.indiscrete 1) lam = 1 → (ε1 α) ^ 2 = 1) ∧
      ∀ σ : Equiv.Perm (Fin a), σ ∈ alternatingGroup (Fin a) →
        altCharDiff (by omega : 2 ≤ a + 1) lam hlam (Equiv.Perm.finSumPerm σ 1) =
          ∑ α : a.Partition, if hα : α.conjugate = α then
            (ε1 α : ℂ) * altCharDiff ha α hα σ else 0 := by
  classical
  let Na := alternatingGroup (Fin a); let Nab := alternatingGroup (Fin (a + 1))
  let ι₁ : Na →* Nab :=
    { toFun := fun x ↦ ⟨Equiv.Perm.finSumPerm x.1 (1 : Equiv.Perm (Fin 1)), by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_finSumPerm,
          Equiv.Perm.mem_alternatingGroup.mp x.2, map_one, mul_one]⟩
      map_one' := Subtype.ext Equiv.Perm.finSumPerm_one
      map_mul' := fun x y ↦ Subtype.ext (by
        change Equiv.Perm.finSumPerm (x.1 * y.1) (1 : Equiv.Perm (Fin 1)) =
          Equiv.Perm.finSumPerm x.1 1 * Equiv.Perm.finSumPerm y.1 1
        rw [Equiv.Perm.finSumPerm_mul, mul_one]) }
  let _ : Invertible (Nat.card Na : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let W₁ := (cliffordPair (by omega : 2 ≤ a + 1) hlam).1
  let W₂ := (cliffordPair (by omega : 2 ≤ a + 1) hlam).2
  have hspL := cliffordPair_spec (by omega : 2 ≤ a + 1) hlam
  let R₁ : FDRep ℂ Na := (Action.res (FGModuleCat ℂ) ι₁).obj W₁
  let R₂ : FDRep ℂ Na := (Action.res (FGModuleCat ℂ) ι₁).obj W₂
  let dR : ClassFunction ℂ Na := ClassFunction.ofFDRep R₁ - ClassFunction.ofFDRep R₂
  have hdR_val (x : Na) : dR.1 x =
      altCharDiff (by omega : 2 ≤ a + 1) lam hlam
        (Equiv.Perm.finSumPerm x.1 (1 : Equiv.Perm (Fin 1))) := by
    have hmem : Equiv.Perm.finSumPerm x.1 (1 : Equiv.Perm (Fin 1)) ∈
        alternatingGroup (Fin (a + 1)) := (ι₁ x).2
    rw [altCharDiff_apply_mem (by omega) lam hlam hmem]
    simp only [dR, Submodule.coe_sub, Pi.sub_apply, ClassFunction.ofFDRep_apply]; rfl
  let sₐ : Equiv.Perm (Fin a) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hsₐ : sₐ ∉ Na := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by simp)]; decide
  have hdR_flip (x : Na) : dR.1 (MulAut.conjNormal sₐ x) = - dR.1 x := by
    rw [hdR_val, hdR_val]
    have hconj : Equiv.Perm.finSumPerm (MulAut.conjNormal sₐ x).1 (1 : Equiv.Perm (Fin 1)) =
        Equiv.Perm.finSumPerm sₐ 1 * Equiv.Perm.finSumPerm x.1 1 *
          (Equiv.Perm.finSumPerm sₐ 1)⁻¹ := by
      simp [Equiv.Perm.finSumPerm_mul, Equiv.Perm.finSumPerm_inv]
    rw [hconj, altCharDiff_conj, Equiv.Perm.sign_finSumPerm, map_one, mul_one,
      Equiv.Perm.sign_swap (by simp)]; simp
  let pDiff (A : FDRep ℂ Na) : ℂ := ClassFunction.characterPairing (ClassFunction.ofFDRep A) dR
  have hpDiff_iso {A A' : FDRep ℂ Na} (e : A ≅ A') : pDiff A = pDiff A' := by
    simp only [pDiff]; refine congrArg (fun f ↦ ClassFunction.characterPairing f dR) ?_
    ext x; rw [ClassFunction.ofFDRep_apply, ClassFunction.ofFDRep_apply, FDRep.char_iso e]
  have hpDiff_conj (A : FDRep ℂ Na) : pDiff (conjNormalFDRep sₐ A) = - pDiff A := by
    simp only [pDiff, ClassFunction.characterPairing_apply, ClassFunction.ofFDRep_apply]
    rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    refine (Fintype.sum_equiv (MulAut.conjNormal sₐ : MulAut Na).toEquiv _ _ fun x ↦ ?_).symm
    have h1 : (conjNormalFDRep sₐ A).character (MulAut.conjNormal sₐ x) = A.character x := by
      change A.character (MulAut.conjNormal sₐ⁻¹ (MulAut.conjNormal sₐ x)) = _
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have h2 : dR.1 (MulAut.conjNormal sₐ x)⁻¹ = - dR.1 x⁻¹ := by rw [← map_inv]; exact hdR_flip x⁻¹
    change -(A.character x * dR.1 x⁻¹) =
      (conjNormalFDRep sₐ A).character (MulAut.conjNormal sₐ x) * dR.1 (MulAut.conjNormal sₐ x)⁻¹
    rw [h1, h2]; ring
  let m1 (α : a.Partition) (hα : α.conjugate = α) : ℕ :=
    finrank ℂ ((cliffordPair ha hα).1 ⟶ R₁)
  let m2 (α : a.Partition) (hα : α.conjugate = α) : ℕ :=
    finrank ℂ ((cliffordPair ha hα).1 ⟶ R₂)
  let ε1 : a.Partition → ℤ := fun α ↦
    if hα : α.conjugate = α then (m1 α hα : ℤ) - (m2 α hα : ℤ) else 0
  have hpDiff_ε (α : a.Partition) (hα : α.conjugate = α) :
      pDiff (cliffordPair ha hα).1 = (ε1 α : ℂ) := by
    simp only [pDiff, dR, ε1, dite_eq_left hα, map_sub]
    rw [ClassFunction.characterPairing_symm _ (ClassFunction.ofFDRep R₁),
      ClassFunction.characterPairing_symm _ (ClassFunction.ofFDRep R₂),
      ClassFunction.characterPairing_ofFDRep_eq_finrank,
      ClassFunction.characterPairing_ofFDRep_eq_finrank]; push_cast; rfl
  have hsum_m1 (α : a.Partition) (hα : α.conjugate = α) :
      m1 α hα + m2 α hα = littlewoodRichardsonCoeff α (Nat.Partition.indiscrete 1) lam := by
    have hRsum : ClassFunction.ofFDRep R₁ + ClassFunction.ofFDRep R₂ =
        ∑ α' : a.Partition,
          (littlewoodRichardsonCoeff α' (Nat.Partition.indiscrete 1) lam : ℂ) •
            ClassFunction.ofFDRep (Na.resFDRep (spechtModuleℂ α')) := by
      obtain ⟨iso⟩ := hspL.2.2.1; ext x
      simp only [Submodule.coe_add, Pi.add_apply, ClassFunction.ofFDRep_apply,
        Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hres : R₁.character x + R₂.character x =
          (spechtModuleℂ lam).character (Equiv.Perm.finSumPerm x.1 1) := by
        have h1 := congrFun (FDRep.char_iso iso) (ι₁ x)
        rw [FDRep.char_biprod, Pi.add_apply] at h1; exact h1.symm
      rw [hres, spechtChar_finSumPerm_eq_sum]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      have h1sub : (Finset.univ : Finset (1 : ℕ).Partition) = {Nat.Partition.indiscrete 1} := by
        ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim p (Nat.Partition.indiscrete 1)
      rw [h1sub, Finset.sum_singleton, character_spechtModuleℂ_intCast (Nat.Partition.indiscrete 1),
        spechtChar_indiscrete, Int.cast_one, mul_one]; rfl
    have hadd : (m1 α hα + m2 α hα : ℂ) =
        ClassFunction.characterPairing (ClassFunction.ofFDRep R₁ + ClassFunction.ofFDRep R₂)
          (ClassFunction.ofFDRep (cliffordPair ha hα).1) := by
      rw [map_add, LinearMap.add_apply, ClassFunction.characterPairing_ofFDRep_eq_finrank,
        ClassFunction.characterPairing_ofFDRep_eq_finrank]
    rw [hRsum, map_sum, LinearMap.sum_apply] at hadd
    have hsum_eval : ∑ α' : a.Partition,
        ((littlewoodRichardsonCoeff α' (Nat.Partition.indiscrete 1) lam : ℂ) *
          ClassFunction.characterPairing (ClassFunction.ofFDRep (Na.resFDRep (spechtModuleℂ α')))
            (ClassFunction.ofFDRep (cliffordPair ha hα).1)) =
        (littlewoodRichardsonCoeff α (Nat.Partition.indiscrete 1) lam : ℂ) := by
      simp_rw [ClassFunction.characterPairing_ofFDRep_eq_finrank]
      rw [Finset.sum_congr rfl fun α' _ ↦ by
        change _ * (finrank ℂ ((cliffordPair ha hα).1 ⟶
          (alternatingGroup (Fin a)).resFDRep (spechtModuleℂ α')) : ℂ) = _
        rw [finrank_hom_clifford_resSpecht ha hα]]
      rw [Finset.sum_eq_single α (fun α' _ hne ↦ by rw [ite_eq_right hne, Nat.cast_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, Nat.cast_one, mul_one]
    have hmap_eval : ∑ α' : a.Partition,
        (ClassFunction.characterPairing
          ((littlewoodRichardsonCoeff α' (Nat.Partition.indiscrete 1) lam : ℂ) •
            ClassFunction.ofFDRep (Na.resFDRep (spechtModuleℂ α')))
          (ClassFunction.ofFDRep (cliffordPair ha hα).1)) =
        ∑ α' : a.Partition,
          ((littlewoodRichardsonCoeff α' (Nat.Partition.indiscrete 1) lam : ℂ) *
            ClassFunction.characterPairing (ClassFunction.ofFDRep (Na.resFDRep (spechtModuleℂ α')))
              (ClassFunction.ofFDRep (cliffordPair ha hα).1)) :=
      Finset.sum_congr rfl fun α' _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hmap_eval, hsum_eval] at hadd; exact_mod_cast hadd
  refine ⟨ε1, fun α hα h1 ↦ ?_, fun σ hσ ↦ ?_⟩
  · simp only [ε1, dite_eq_left hα]
    have hs := hsum_m1 α hα; rw [h1] at hs
    have hcases : (m1 α hα = 1 ∧ m2 α hα = 0) ∨ (m1 α hα = 0 ∧ m2 α hα = 1) := by omega
    rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [h1', h2']
  · let F1 : ClassFunction ℂ Na := ∑ α : a.Partition,
      if hα : α.conjugate = α then
        (ε1 α : ℂ) • (ClassFunction.ofFDRep (cliffordPair ha hα).1 -
          ClassFunction.ofFDRep (cliffordPair ha hα).2)
      else 0
    have hcf1 : dR = F1 := by
      refine ClassFunction.eq_of_forall_characterPairing_ofCharacter_eq
        (irreducibleRepresentation ℂ) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
        (by simp) fun i ↦ ?_
      let V : FDRep ℂ Na := FDRep.of (irreducibleRepresentation ℂ i)
      have hV : Simple V :=
        (FDRep.simple_iff_isIrreducible V).mpr (by rw [FDRep.of_ρ']; infer_instance)
      have hVcf : ClassFunction.ofCharacter (irreducibleRepresentation ℂ i) =
          ClassFunction.ofFDRep V := by rw [ClassFunction.ofFDRep_eq_ofCharacter, FDRep.of_ρ']
      rw [hVcf]; change pDiff V = _
      have hF1 : ClassFunction.characterPairing (ClassFunction.ofFDRep V) F1 =
          ∑ α : a.Partition, if hα : α.conjugate = α then
            (ε1 α : ℂ) * (ClassFunction.characterPairing (ClassFunction.ofFDRep V)
                (ClassFunction.ofFDRep (cliffordPair ha hα).1) -
              ClassFunction.characterPairing (ClassFunction.ofFDRep V)
                (ClassFunction.ofFDRep (cliffordPair ha hα).2))
          else 0 := by
        simp only [F1, map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        split_ifs with hα
        · rw [map_smul, map_sub, smul_eq_mul]
        · simp
      rw [hF1]
      rcases simple_alternatingGroup_dichotomy ha V with hVfix | ⟨α₀, hα₀, hViso⟩
      · obtain ⟨eV⟩ := hVfix sₐ hsₐ
        have h0' : pDiff V = 0 := by
          have h1 := hpDiff_conj V; rw [hpDiff_iso eV] at h1
          exact (mul_eq_zero.mp (by
            linear_combination h1 : (2 : ℂ) * pDiff V = 0)).resolve_left two_ne_zero
        rw [h0']; symm; refine Finset.sum_eq_zero fun α _ ↦ ?_; split_ifs with hα
        · rw [pairing_clifford_diff_eq_zero_of_fix ha sₐ hsₐ V eV α hα, mul_zero]
        · rfl
      · have hsp0 := cliffordPair_spec ha hα₀
        have : Simple (cliffordPair ha hα₀).1 := hsp0.1
        have : Simple (cliffordPair ha hα₀).2 := hsp0.2.1
        rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ by
          split_ifs with hα
          · rw [pairing_clifford_diff_eq_zero_of_ne ha hα₀ hα hne V hViso, mul_zero]
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h), dite_eq_left hα₀]
        obtain ⟨e12⟩ := hsp0.2.2.2.2.1 sₐ hsₐ; have h12 := hsp0.2.2.2.1
        rcases hViso with hV1 | hV2
        · obtain ⟨eV⟩ := hV1
          rw [hpDiff_iso eV, hpDiff_ε α₀ hα₀,
            ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eV⟩,
            ClassFunction.characterPairing_ofFDRep_orthonormal,
            ite_eq_right (fun ⟨e⟩ ↦ h12.elim (eV.symm ≪≫ e))]; ring
        · obtain ⟨eV⟩ := hV2
          rw [hpDiff_iso (eV ≪≫ e12.symm), hpDiff_conj, hpDiff_ε α₀ hα₀,
            ClassFunction.characterPairing_ofFDRep_orthonormal,
            ite_eq_right (fun ⟨e⟩ ↦ h12.elim (e.symm ≪≫ eV)),
            ClassFunction.characterPairing_ofFDRep_orthonormal, ite_eq_left ⟨eV⟩]; ring
    have heval := congrArg (fun f : ClassFunction ℂ Na ↦ f.1 ⟨σ, hσ⟩) hcf1
    rw [hdR_val] at heval; rw [heval]
    simp only [F1, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; split_ifs with hα
    · simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_sub,
        Pi.sub_apply, ClassFunction.ofFDRep_apply]
      rw [altCharDiff_apply_mem ha α hα hσ]
    · simp


end SymmetricGroup
