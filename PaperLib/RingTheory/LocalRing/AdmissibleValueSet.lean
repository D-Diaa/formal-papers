module

public import PaperLib.RingTheory.LocalRing.AdmissibleValueSet.Basic

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Canonical Ideals, Length Duality, and Value-Set Characterizations in Admissible Local Rings

Building on `PaperLib.RingTheory.LocalRing.AdmissibleValueSet.Basic`, this module establishes
length duality and canonical-ideal value-set theorems for an admissible one-dimensional local ring
`R` (`IsLocalRing.IsAdmissibleRing`):

1. **Path-sum length formula**:
   `ℓ_R(u R̃ / v R̃) = ∑ᶠ i, ((valOfUnit R v i - valOfUnit R u i).toNat : ℕ∞)`
   for `valOfUnit R u ≤ valOfUnit R v`, and `ℓ_R(R̃(a) / R̃(b)) = ∑ᶠ i, ((b i - a i).toNat : ℕ∞)`
   for `0 ≤ a ≤ b`.
2. **D'Anna–KST step-length duality**:
   `ℓ_R(I(α) / I(α + e_i)) + ℓ_R((J : I)(β - e_i) / (J : I)(β)) ≤ 1`
   whenever `α + β = conductor R J hJ`, with **equality** when `J` is canonical.
3. **Canonical value sets**: `valueSet R (J.colon I hI)` and `valueSet R J` for canonical `J`,
   normalized canonical ideals `1 ≤ ω ≤ R̃` realizing `canonicalValueSet R`, uniqueness up to a unit
   of `integralClosure R (FractionRing R)`, value-set characterizations of canonical ideals, and the
   Kunz–Gorenstein equivalence `TauCeti.IsIwanagaGorenstein R ↔ valueSet R 1 = canonicalValueSet R`.

## Main declarations

- `IsLocalRing.IsAdmissibleRing.length_spanSingleton_mul_integralClosure_quotient`,
  `IsLocalRing.IsAdmissibleRing.length_valFiltration_quotient_integralClosure`
- `IsLocalRing.IsAdmissibleRing.length_valFiltration_add_colon_le_one`,
  `IsLocalRing.IsAdmissibleRing.IsCanonical.length_valFiltration_add_colon_eq_one`
- `IsLocalRing.IsAdmissibleRing.IsCanonical.valueSet_colon`,
  `IsLocalRing.IsAdmissibleRing.IsCanonical.valueSet_eq`,
  `IsLocalRing.IsAdmissibleRing.canonicalValueSet`,
  `IsLocalRing.IsAdmissibleRing.exists_normalized_canonical`,
  `IsLocalRing.IsAdmissibleRing.exists_unit_integralClosure_mul_eq_of_isCanonical_of_valueSet_eq`
- `IsLocalRing.IsAdmissibleRing.isCanonical_iff_valueSet_eq_translate_canonicalValueSet`,
  `IsLocalRing.IsAdmissibleRing.isCanonical_iff_valueSet_eq_fiber_empty`,
  `IsLocalRing.IsAdmissibleRing.isIwanagaGorenstein_iff_valueSet_one_eq_canonicalValueSet`,
  `IsLocalRing.IsAdmissibleRing.canonicalValueSet_eq_valueSet_one_powerSeries_rat`
-/

public section

open scoped nonZeroDivisors

namespace IsLocalRing.IsAdmissibleRing

section LengthDuality

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R]

omit [IsLocalRing R] [IsAdmissibleRing R] in
private noncomputable def lenSub (A B : Submodule R (FractionRing R)) : ℕ∞ :=
  Module.length R (↥B ⧸ A.comap B.subtype)

omit [IsLocalRing R] [IsAdmissibleRing R] in
private lemma lenSub_congr {A₁ A₂ B₁ B₂ : Submodule R (FractionRing R)}
    (hA : A₁ = A₂) (hB : B₁ = B₂) : lenSub R A₁ B₁ = lenSub R A₂ B₂ := by
  subst hA; subst hB; rfl

omit [IsLocalRing R] [IsAdmissibleRing R] in
private lemma lenSub_chain {A B C : Submodule R (FractionRing R)} (hAB : A ≤ B) (hBC : B ≤ C) :
    lenSub R A C = lenSub R A B + lenSub R B C := by
  have hfil := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (M := ↥C) (P := A.comap C.subtype) (N := B.comap C.subtype) (Submodule.comap_mono hAB)
  let eB : ↥(B.comap C.subtype) ≃ₗ[R] ↥B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hBC x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have eQ := Submodule.Quotient.equiv ((A.comap C.subtype).comap (B.comap C.subtype).subtype)
    (A.comap B.subtype) eB <| by
      ext ⟨x, hx⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eB,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by have hv : a.1.1 = x := congrArg Subtype.val hax; rwa [← hv],
        fun hxA ↦ ⟨⟨⟨x, hBC hx⟩, hx⟩, hxA, rfl⟩⟩
  rwa [eQ.length_eq] at hfil

omit [IsLocalRing R] [IsAdmissibleRing R] in
private lemma lenSub_self (A : Submodule R (FractionRing R)) : lenSub R A A = 0 :=
  Module.length_eq_zero_iff.mpr
    (Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦ x.2))

private lemma lenSub_valFiltration_step (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) (α : BranchIndex R → ℤ) (i : BranchIndex R) :
    lenSub R (valFiltration R I (α + GoodSemigroup.basisVec i)) (valFiltration R I α) =
      (by classical exact
        if (GoodSemigroup.coordClosedFiber i (valueSet R I) α).Nonempty then 1 else 0) :=
  length_valFiltration_quotient R I hI α i

private lemma lenSub_valFiltration_step_sub (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) (β : BranchIndex R → ℤ) (i : BranchIndex R) :
    lenSub R (valFiltration R I β) (valFiltration R I (β - GoodSemigroup.basisVec i)) =
      (by classical exact
        if (GoodSemigroup.coordClosedFiber i (valueSet R I) (β - GoodSemigroup.basisVec i)).Nonempty
        then 1 else 0) := by
  rw [lenSub_congr R (congrArg (valFiltration R I) (sub_add_cancel β _).symm) rfl]
  exact length_valFiltration_quotient R I hI (β - GoodSemigroup.basisVec i) i

omit [CommRing R] [IsLocalRing R] [IsAdmissibleRing R] in
private lemma exists_step_of_sum_toNat_eq_succ {ι : Type*} [Fintype ι] {a b : ι → ℤ} (hab : a ≤ b)
    {k : ℕ} (hn : (∑ i : ι, (b i - a i).toNat) = k + 1) :
    ∃ i : ι, a ≤ a + GoodSemigroup.basisVec i ∧ a + GoodSemigroup.basisVec i ≤ b ∧
      (∑ j : ι, (b j - (a + GoodSemigroup.basisVec i) j).toNat) = k ∧
      (∑ j : ι, (((b j - (a + GoodSemigroup.basisVec i) j).toNat : ℕ) : ℕ∞)) + 1 =
        ∑ j : ι, (((b j - a j).toNat : ℕ) : ℕ∞) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : ι, a i < b i := by
    by_contra hall; push Not at hall
    have : (∑ i : ι, (b i - a i).toNat) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
    omega
  let a' : ι → ℤ := a + GoodSemigroup.basisVec i
  have ha_a' : a ≤ a' := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_self]; omega
    · simp [a', GoodSemigroup.basisVec_apply_of_ne hji]
  have ha'_b : a' ≤ b := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_self]; omega
    · simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_of_ne hji, add_zero]; exact hab j
  have herase : ∀ j ∈ Finset.univ.erase i, (b j - a j).toNat = (b j - a' j).toNat :=
    fun j hj ↦ by simp [a', GoodSemigroup.basisVec_apply_of_ne (Finset.mem_erase.mp hj).1]
  have hi_eq : (b i - a i).toNat = (b i - a' i).toNat + 1 := by
    simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_self]; omega
  have hdist : (∑ j : ι, (b j - a' j).toNat) = k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl herase, hi_eq] at hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; omega
  have hsum_enat : (∑ j : ι, (((b j - a' j).toNat : ℕ) : ℕ∞)) + 1 =
      ∑ j : ι, (((b j - a j).toNat : ℕ) : ℕ∞) := by
    rw [← Finset.add_sum_erase _ (fun j ↦ (((b j - a' j).toNat : ℕ) : ℕ∞)) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ (((b j - a j).toNat : ℕ) : ℕ∞)) (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj ↦ congrArg Nat.cast (herase j hj).symm,
      hi_eq, Nat.cast_add, Nat.cast_one]
    ac_rfl
  exact ⟨i, ha_a', ha'_b, hdist, hsum_enat⟩

/-- **Path-sum length formula for unit multiples of the normalization**: for any two units
`u, v : (FractionRing R)ˣ` with `valOfUnit R u ≤ valOfUnit R v`,
`ℓ_R(u R̃ / v R̃) = ∑ᶠ i, ((valOfUnit R v i - valOfUnit R u i).toNat : ℕ∞)`. -/
theorem length_spanSingleton_mul_integralClosure_quotient (u v : (FractionRing R)ˣ)
    (huv : valOfUnit R u ≤ valOfUnit R v) :
    Module.length R
        (↥((FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) *
            integralClosureFractionalIdeal R : FractionalIdeal R⁰ (FractionRing R)) :
            Submodule R (FractionRing R)) ⧸
          ((FractionalIdeal.spanSingleton R⁰ (v : FractionRing R) *
            integralClosureFractionalIdeal R : FractionalIdeal R⁰ (FractionRing R)) :
            Submodule R (FractionRing R)).comap
            ((FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) *
              integralClosureFractionalIdeal R : FractionalIdeal R⁰ (FractionRing R)) :
              Submodule R (FractionRing R)).subtype) =
      ∑ᶠ i : BranchIndex R, (((valOfUnit R v i - valOfUnit R u i).toNat : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype (BranchIndex R) := Fintype.ofFinite (BranchIndex R)
  let I := FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R
  have hI : PaperLib.FractionalIdeal.IsRegular I :=
    (isRegular_integralClosureFractionalIdeal R).spanSingleton_mul u
  change lenSub R _ _ = _
  rw [← valFiltration_spanSingleton_mul_integralClosure R u u le_rfl,
    ← valFiltration_spanSingleton_mul_integralClosure R u v huv, finsum_eq_sum_of_fintype]
  suffices ∀ n : ℕ, ∀ a b : BranchIndex R → ℤ, valOfUnit R u ≤ a → a ≤ b →
      (∑ i : BranchIndex R, (b i - a i).toNat) = n →
      lenSub R (valFiltration R I b) (valFiltration R I a) =
        ∑ i : BranchIndex R, (((b i - a i).toNat : ℕ) : ℕ∞) from
    this _ (valOfUnit R u) (valOfUnit R v) le_rfl huv rfl
  intro n; induction n with
  | zero =>
    intro a b _ hab hn
    have hEq : a = b := funext fun i ↦ by
      have h0 : b i - a i ≤ 0 :=
        Int.toNat_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hn) i (Finset.mem_univ i))
      have hba : a i ≤ b i := hab i; omega
    subst hEq
    rw [lenSub_self]
    exact (Finset.sum_eq_zero fun i _ ↦ by simp).symm
  | succ k ih =>
    intro a b hua hab hn
    obtain ⟨i, ha_a', ha'_b, hdist, hsum_enat⟩ := exists_step_of_sum_toNat_eq_succ hab hn
    have hfib : (GoodSemigroup.coordClosedFiber i (valueSet R I) a).Nonempty := by
      refine ⟨a, GoodSemigroup.mem_coordClosedFiber_iff.mpr ⟨?_, rfl, fun _ _ ↦ le_rfl⟩⟩
      rw [valueSet_spanSingleton_mul, valueSet_integralClosure, GoodSemigroup.mem_translate_iff,
        Set.mem_ofPred_eq]
      intro j; have huaj : valOfUnit R u j ≤ a j := hua j; simp only [Pi.sub_apply]; omega
    rw [lenSub_chain R (valFiltration_antitone R I ha'_b) (valFiltration_antitone R I ha_a'),
      ih _ b (hua.trans ha_a') ha'_b hdist, lenSub_valFiltration_step R I hI a i]
    simp only [hfib, ↓reduceIte]
    exact hsum_enat

/-- **Path-sum length formula for `integralClosureFractionalIdeal R`**: for thresholds `0 ≤ a ≤ b`,
`ℓ_R(R̃(a) / R̃(b)) = ∑ᶠ i, ((b i - a i).toNat : ℕ∞)`. -/
theorem length_valFiltration_quotient_integralClosure {a b : BranchIndex R → ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Module.length R
        (↥(valFiltration R (integralClosureFractionalIdeal R) a) ⧸
          (valFiltration R (integralClosureFractionalIdeal R) b).comap
            (valFiltration R (integralClosureFractionalIdeal R) a).subtype) =
      ∑ᶠ i : BranchIndex R, (((b i - a i).toNat : ℕ) : ℕ∞) := by
  obtain ⟨u, rfl⟩ := exists_unit_with_val R a
  obtain ⟨v, rfl⟩ := exists_unit_with_val R b
  change lenSub R _ _ = _
  rw [valFiltration_integralClosure_eq_spanSingleton R v (ha.trans hab),
    valFiltration_integralClosure_eq_spanSingleton R u ha]
  exact length_spanSingleton_mul_integralClosure_quotient R u v hab

/-- **Universal step-length inequality**: for any regular fractional ideals `I, J`, any
`α + β = conductor R J hJ`, and any branch `i`, the complementary step lengths satisfy
`ℓ_R(I(α) / I(α + e_i)) + ℓ_R((J : I)(β - e_i) / (J : I)(β)) ≤ 1`. -/
theorem length_valFiltration_add_colon_le_one
    {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsRegular J)
    {α β : BranchIndex R → ℤ} (hαβ : α + β = conductor R J hJ) (i : BranchIndex R) :
    Module.length R
        (↥(valFiltration R I α) ⧸
          (valFiltration R I (α + GoodSemigroup.basisVec i)).comap
            (valFiltration R I α).subtype) +
      Module.length R
        (↥(valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
            (β - GoodSemigroup.basisVec i)) ⧸
          (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) β).comap
            (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
              (β - GoodSemigroup.basisVec i)).subtype) ≤ 1 := by
  classical
  change lenSub R _ _ + lenSub R _ _ ≤ 1
  rw [lenSub_valFiltration_step R I hI α i,
    lenSub_valFiltration_step_sub R (PaperLib.FractionalIdeal.colon J I hI) (hJ.colon hI) β i]
  have hnotboth := GoodSemigroup.not_both_coordClosedFiber_nonempty
    (isGoodValueSet_valueSet R J hJ)
    (fun _ hx _ hy ↦ add_mem_valueSet_of_colon R hI hx hy) hαβ i
  by_cases hc1 : (GoodSemigroup.coordClosedFiber i (valueSet R I) α).Nonempty <;>
    by_cases hc2 : (GoodSemigroup.coordClosedFiber i
      (valueSet R (PaperLib.FractionalIdeal.colon J I hI))
      (β - GoodSemigroup.basisVec i)).Nonempty
  · exact absurd ⟨hc1, hc2⟩ hnotboth
  · simp [hc1, hc2]
  · simp [hc1, hc2]
  · simp [hc1, hc2]

private lemma length_valFiltration_add_colon_le_sum
    {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsRegular J)
    {a b : BranchIndex R → ℤ} (hab : a ≤ b) :
    lenSub R (valFiltration R I b) (valFiltration R I a) +
      lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ - a))
        (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ - b)) ≤
      ∑ᶠ i : BranchIndex R, (((b i - a i).toNat : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype (BranchIndex R) := Fintype.ofFinite (BranchIndex R)
  rw [finsum_eq_sum_of_fintype]
  suffices ∀ n : ℕ, ∀ a b : BranchIndex R → ℤ, a ≤ b →
      (∑ i : BranchIndex R, (b i - a i).toNat) = n →
      lenSub R (valFiltration R I b) (valFiltration R I a) +
        lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ - a))
          (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ - b)) ≤
        ∑ i : BranchIndex R, (((b i - a i).toNat : ℕ) : ℕ∞) from
    this _ a b hab rfl
  intro n; induction n with
  | zero =>
    intro a b hab hn
    have hEq : a = b := funext fun i ↦ by
      have h0 : b i - a i ≤ 0 :=
        Int.toNat_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hn) i (Finset.mem_univ i))
      have hba : a i ≤ b i := hab i; omega
    subst hEq
    rw [lenSub_self, lenSub_self, zero_add]; exact bot_le
  | succ k ih =>
    intro a b hab hn
    obtain ⟨i, ha_a', ha'_b, hdist, hsum_enat⟩ := exists_step_of_sum_toNat_eq_succ hab hn
    let a' : BranchIndex R → ℤ := a + GoodSemigroup.basisVec i
    have hca'_le : conductor R J hJ - a' ≤ conductor R J hJ - a := fun j ↦ by
      have h : a j ≤ a' j := ha_a' j; simp only [Pi.sub_apply]; omega
    have hcb_le : conductor R J hJ - b ≤ conductor R J hJ - a' := fun j ↦ by
      have h : a' j ≤ b j := ha'_b j; simp only [Pi.sub_apply]; omega
    have hca'_eq : conductor R J hJ - a' = conductor R J hJ - a - GoodSemigroup.basisVec i := by
      ext j; simp only [a', Pi.sub_apply, Pi.add_apply]; omega
    rw [lenSub_chain R (valFiltration_antitone R I ha'_b) (valFiltration_antitone R I ha_a'),
      lenSub_chain R (valFiltration_antitone R (PaperLib.FractionalIdeal.colon J I hI) hca'_le)
        (valFiltration_antitone R (PaperLib.FractionalIdeal.colon J I hI) hcb_le)]
    have hstep : lenSub R (valFiltration R I a') (valFiltration R I a) +
        lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ - a))
          (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ - a')) ≤
        1 := by
      rw [hca'_eq]
      exact length_valFiltration_add_colon_le_one R hI hJ (add_sub_cancel a (conductor R J hJ)) i
    calc _ = (lenSub R (valFiltration R I b) (valFiltration R I a') +
              lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
                  (conductor R J hJ - a'))
                (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
                  (conductor R J hJ - b))) +
             (lenSub R (valFiltration R I a') (valFiltration R I a) +
              lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
                  (conductor R J hJ - a))
                (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
                  (conductor R J hJ - a'))) := by ac_rfl
      _ ≤ (∑ j : BranchIndex R, (((b j - a' j).toNat : ℕ) : ℕ∞)) + 1 :=
          add_le_add (ih a' b ha'_b hdist) hstep
      _ = ∑ j : BranchIndex R, (((b j - a j).toNat : ℕ) : ℕ∞) := hsum_enat

private lemma colon_spanSingleton_mul_integralClosure
    (J : FractionalIdeal R⁰ (FractionRing R)) (hJ : PaperLib.FractionalIdeal.IsRegular J)
    (u ucJ : (FractionRing R)ˣ) (hucJ : valOfUnit R ucJ = conductor R J hJ) :
    PaperLib.FractionalIdeal.colon J
        (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R)
        ((isRegular_integralClosureFractionalIdeal R).spanSingleton_mul u) =
      FractionalIdeal.spanSingleton R⁰ ((ucJ * u⁻¹ : (FractionRing R)ˣ) : FractionRing R) *
        integralClosureFractionalIdeal R := by
  rw [PaperLib.FractionalIdeal.colon_spanSingleton_mul J (integralClosureFractionalIdeal R)
      (isRegular_integralClosureFractionalIdeal R) u,
    colon_integralClosure_eq R J hJ ucJ hucJ, ← mul_assoc,
    ← map_mul (FractionalIdeal.spanSingleton R⁰), mul_comm (↑u⁻¹ : FractionRing R)]
  rfl

private lemma length_valFiltration_box_add_colon
    {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsCanonical J)
    {m M : BranchIndex R → ℤ} (hm : m ≤ minValue R I hI) (hM : conductor R I hI ≤ M)
    (hmM : m ≤ M) :
    lenSub R (valFiltration R I M) (valFiltration R I m) +
      lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
          (conductor R J hJ.isRegular - m))
        (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
          (conductor R J hJ.isRegular - M)) =
      ∑ᶠ j : BranchIndex R, (((M j - m j).toNat : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype (BranchIndex R) := Fintype.ofFinite (BranchIndex R)
  obtain ⟨um, hum⟩ := exists_unit_with_val R m
  obtain ⟨uM, huM⟩ := exists_unit_with_val R M
  obtain ⟨ucJ, hucJ⟩ := exists_unit_with_val R (conductor R J hJ.isRegular)
  let ucm : (FractionRing R)ˣ := ucJ * um⁻¹
  let ucM : (FractionRing R)ˣ := ucJ * uM⁻¹
  have hucm : valOfUnit R ucm = conductor R J hJ.isRegular - m := funext fun j ↦ by
    rw [valOfUnit_mul, valOfUnit_inv, hucJ, hum, Pi.sub_apply]; omega
  have hucM : valOfUnit R ucM = conductor R J hJ.isRegular - M := funext fun j ↦ by
    rw [valOfUnit_mul, valOfUnit_inv, hucJ, huM, Pi.sub_apply]; omega
  let Sm := FractionalIdeal.spanSingleton R⁰ (um : FractionRing R) *
    integralClosureFractionalIdeal R
  let SM := FractionalIdeal.spanSingleton R⁰ (uM : FractionRing R) *
    integralClosureFractionalIdeal R
  let Scm := FractionalIdeal.spanSingleton R⁰ (ucm : FractionRing R) *
    integralClosureFractionalIdeal R
  let ScM := FractionalIdeal.spanSingleton R⁰ (ucM : FractionRing R) *
    integralClosureFractionalIdeal R
  have hSm_reg : PaperLib.FractionalIdeal.IsRegular Sm :=
    (isRegular_integralClosureFractionalIdeal R).spanSingleton_mul um
  have hSM_reg : PaperLib.FractionalIdeal.IsRegular SM :=
    (isRegular_integralClosureFractionalIdeal R).spanSingleton_mul uM
  have hIm : valFiltration R I m = (I : Submodule R (FractionRing R)) :=
    valFiltration_eq_self_of_le_minValue R I hI hm
  have hIM : valFiltration R I M = (SM : Submodule R (FractionRing R)) := by
    rw [← huM]
    exact valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le R I hI uM
      (huM.symm ▸ hM)
  have hI_le_Sm : I ≤ Sm := fun x hx ↦ by
    have hx' : x ∈ (I : Submodule R (FractionRing R)) := hx
    rw [← hIm, mem_valFiltration_iff] at hx'
    exact (mem_spanSingleton_mul_integralClosure_iff R um).mpr (hum.symm ▸ hx'.2)
  have hSM_le_I : SM ≤ I := fun x hx ↦ by
    have hx' : x ∈ (SM : Submodule R (FractionRing R)) := hx
    rw [← hIM] at hx'
    exact valFiltration_le R I M hx'
  have hJSm : PaperLib.FractionalIdeal.colon J Sm hSm_reg = Scm :=
    colon_spanSingleton_mul_integralClosure R J hJ.isRegular um ucJ hucJ
  have hJSM : PaperLib.FractionalIdeal.colon J SM hSM_reg = ScM :=
    colon_spanSingleton_mul_integralClosure R J hJ.isRegular uM ucJ hucJ
  have hScm_le_JI : Scm ≤ PaperLib.FractionalIdeal.colon J I hI :=
    hJSm ▸ PaperLib.FractionalIdeal.colon_antitone_right J hI hSm_reg hI_le_Sm
  have hJI_le_ScM : PaperLib.FractionalIdeal.colon J I hI ≤ ScM :=
    hJSM ▸ PaperLib.FractionalIdeal.colon_antitone_right J hSM_reg hI hSM_le_I
  have hJIm : valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
        (conductor R J hJ.isRegular - M) =
      (PaperLib.FractionalIdeal.colon J I hI : Submodule R (FractionRing R)) :=
    le_antisymm (valFiltration_le R _ _) fun x hx ↦ (mem_valFiltration_iff R).mpr
      ⟨hx, hucM ▸ (mem_spanSingleton_mul_integralClosure_iff R ucM).mp (hJI_le_ScM hx)⟩
  have hJIM : valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
        (conductor R J hJ.isRegular - m) =
      (Scm : Submodule R (FractionRing R)) := by
    ext x; rw [mem_valFiltration_iff, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_coeToSubmodule,
      mem_spanSingleton_mul_integralClosure_iff R ucm, hucm]
    exact ⟨fun ⟨_, h⟩ ↦ h,
      fun h ↦ ⟨hScm_le_JI ((mem_spanSingleton_mul_integralClosure_iff R ucm).mpr (hucm.symm ▸ h)),
        h⟩⟩
  rw [lenSub_congr R hIM hIm, lenSub_congr R hJIM hJIm]
  have hdual : lenSub R (PaperLib.FractionalIdeal.colon J I hI : Submodule R (FractionRing R))
      (PaperLib.FractionalIdeal.colon J SM hSM_reg : Submodule R (FractionRing R)) =
      lenSub R (SM : Submodule R (FractionRing R)) (I : Submodule R (FractionRing R)) :=
    hJ.length_colon_eq (IsAdmissibleRing.ringKrullDim_eq_one (R := R)) hSM_reg hI hSM_le_I
  rw [← hdual, lenSub_congr R rfl (congrArg FractionalIdeal.coeToSubmodule hJSM),
    add_comm, ← lenSub_chain R hScm_le_JI hJI_le_ScM]
  have hquot := length_spanSingleton_mul_integralClosure_quotient R ucM ucm (by
    rw [hucM, hucm]; intro j; have hj : m j ≤ M j := hmM j; simp only [Pi.sub_apply]; omega)
  rw [finsum_eq_sum_of_fintype] at hquot ⊢
  exact hquot.trans (Finset.sum_congr rfl fun j _ ↦ by
    rw [hucm, hucM]; simp only [Pi.sub_apply]; congr 2; omega)

/-- **Canonical step-length duality**: when `J` is a canonical fractional ideal of an admissible
local ring `R`, every regular fractional ideal `I`, every `α + β = conductor R J hJ.isRegular`,
and every branch `i` satisfy
`ℓ_R(I(α) / I(α + e_i)) + ℓ_R((J : I)(β - e_i) / (J : I)(β)) = 1`. -/
theorem IsCanonical.length_valFiltration_add_colon_eq_one
    {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsCanonical J)
    {α β : BranchIndex R → ℤ} (hαβ : α + β = conductor R J hJ.isRegular) (i : BranchIndex R) :
    Module.length R
        (↥(valFiltration R I α) ⧸
          (valFiltration R I (α + GoodSemigroup.basisVec i)).comap
            (valFiltration R I α).subtype) +
      Module.length R
        (↥(valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
            (β - GoodSemigroup.basisVec i)) ⧸
          (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) β).comap
            (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
              (β - GoodSemigroup.basisVec i)).subtype) = 1 := by
  classical
  let _ : Fintype (BranchIndex R) := Fintype.ofFinite (BranchIndex R)
  let α' : BranchIndex R → ℤ := α + GoodSemigroup.basisVec i
  let m : BranchIndex R → ℤ := minValue R I hI ⊓ α
  let M : BranchIndex R → ℤ := conductor R I hI ⊔ α'
  have hmα : m ≤ α := inf_le_right
  have hαα' : α ≤ α' := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [α', Pi.add_apply, GoodSemigroup.basisVec_apply_self]; omega
    · simp [α', GoodSemigroup.basisVec_apply_of_ne hji]
  have hα'M : α' ≤ M := le_sup_right
  have hβ_eq : β = conductor R J hJ.isRegular - α := eq_sub_of_add_eq' hαβ
  have hβ'_eq : β - GoodSemigroup.basisVec i = conductor R J hJ.isRegular - α' := by
    ext j; rw [hβ_eq]; simp only [α', Pi.sub_apply, Pi.add_apply]; omega
  have htot := length_valFiltration_box_add_colon R hI hJ inf_le_left le_sup_left
    (hmα.trans (hαα'.trans hα'M))
  rw [finsum_eq_sum_of_fintype] at htot
  have hsub1 : conductor R J hJ.isRegular - α ≤ conductor R J hJ.isRegular - m := fun j ↦ by
    have hj : m j ≤ α j := hmα j; simp only [Pi.sub_apply]; omega
  have hsub2 : conductor R J hJ.isRegular - α' ≤ conductor R J hJ.isRegular - α := fun j ↦ by
    have hj : α j ≤ α' j := hαα' j; simp only [Pi.sub_apply]; omega
  have hsub3 : conductor R J hJ.isRegular - M ≤ conductor R J hJ.isRegular - α' := fun j ↦ by
    have hj : α' j ≤ M j := hα'M j; simp only [Pi.sub_apply]; omega
  rw [lenSub_chain R (valFiltration_antitone R I (hαα'.trans hα'M))
      (valFiltration_antitone R I hmα),
    lenSub_chain R (valFiltration_antitone R I hα'M) (valFiltration_antitone R I hαα'),
    lenSub_chain R (valFiltration_antitone R (PaperLib.FractionalIdeal.colon J I hI) hsub1)
      (valFiltration_antitone R (PaperLib.FractionalIdeal.colon J I hI) (hsub3.trans hsub2)),
    lenSub_chain R (valFiltration_antitone R (PaperLib.FractionalIdeal.colon J I hI) hsub2)
      (valFiltration_antitone R (PaperLib.FractionalIdeal.colon J I hI) hsub3)] at htot
  set L1 := lenSub R (valFiltration R I α) (valFiltration R I m) +
    lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
        (conductor R J hJ.isRegular - m))
      (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ.isRegular - α))
  set L2 := lenSub R (valFiltration R I α') (valFiltration R I α) +
    lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
        (conductor R J hJ.isRegular - α))
      (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ.isRegular - α'))
  set L3 := lenSub R (valFiltration R I M) (valFiltration R I α') +
    lenSub R (valFiltration R (PaperLib.FractionalIdeal.colon J I hI)
        (conductor R J hJ.isRegular - α'))
      (valFiltration R (PaperLib.FractionalIdeal.colon J I hI) (conductor R J hJ.isRegular - M))
  have hL1 : L1 ≤ (∑ j : BranchIndex R, (α j - m j).toNat : ℕ) := by
    simpa [L1, finsum_eq_sum_of_fintype, Nat.cast_sum] using
      length_valFiltration_add_colon_le_sum R hI hJ.isRegular hmα
  have hL2 : L2 ≤ 1 := by
    have h := length_valFiltration_add_colon_le_one R hI hJ.isRegular hαβ i
    change lenSub R _ _ + lenSub R _ _ ≤ 1 at h
    rwa [hβ'_eq, hβ_eq] at h
  have hL3 : L3 ≤ (∑ j : BranchIndex R, (M j - α' j).toNat : ℕ) := by
    simpa [L3, finsum_eq_sum_of_fintype, Nat.cast_sum] using
      length_valFiltration_add_colon_le_sum R hI hJ.isRegular hα'M
  have hnat : (∑ j : BranchIndex R, (α j - m j).toNat) + 1 +
      (∑ j : BranchIndex R, (M j - α' j).toNat) = ∑ j : BranchIndex R, (M j - m j).toNat := by
    have h1 : ∀ j : BranchIndex R, (α j - m j).toNat + (M j - α' j).toNat +
        (if j = i then 1 else 0) = (M j - m j).toNat := fun j ↦ by
      have hm1 : m j ≤ α j := hmα j; have hM1 : α' j ≤ M j := hα'M j
      by_cases hji : j = i
      · subst hji
        simp only [α', Pi.add_apply, GoodSemigroup.basisVec_apply_self, ↓reduceIte] at hM1 ⊢
        omega
      · simp only [α', Pi.add_apply, GoodSemigroup.basisVec_apply_of_ne hji, add_zero, hji,
          ↓reduceIte] at hM1 ⊢
        omega
    calc (∑ j, (α j - m j).toNat) + 1 + (∑ j, (M j - α' j).toNat)
        = (∑ j, (α j - m j).toNat) + (∑ j, (M j - α' j).toNat) +
            ∑ j : BranchIndex R, (if j = i then 1 else 0) := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
      _ = ∑ j, ((α j - m j).toNat + (M j - α' j).toNat + (if j = i then 1 else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = ∑ j, (M j - m j).toNat := Finset.sum_congr rfl fun j _ ↦ h1 j
  have hsum_eq : L2 + (L1 + L3) =
      1 + (((∑ j : BranchIndex R, (α j - m j).toNat) +
        (∑ j : BranchIndex R, (M j - α' j).toNat) : ℕ) : ℕ∞) := by
    calc L2 + (L1 + L3)
        = ∑ j : BranchIndex R, (((M j - m j).toNat : ℕ) : ℕ∞) := by
          rw [← htot]; simp only [L1, L2, L3]; ac_rfl
      _ = ((∑ j : BranchIndex R, (M j - m j).toNat : ℕ) : ℕ∞) := by rw [Nat.cast_sum]
      _ = 1 + (((∑ j : BranchIndex R, (α j - m j).toNat) +
            (∑ j : BranchIndex R, (M j - α' j).toNat) : ℕ) : ℕ∞) := by
          rw [← hnat, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ac_rfl
  have h13 : L1 + L3 ≤ (((∑ j : BranchIndex R, (α j - m j).toNat) +
      (∑ j : BranchIndex R, (M j - α' j).toNat) : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]; exact add_le_add hL1 hL3
  have hL2_eq : L2 = 1 := le_antisymm hL2 <|
    (WithTop.add_le_add_iff_right (ENat.natCast_ne_top _)).mp (hsum_eq ▸ add_le_add le_rfl h13)
  change lenSub R _ _ + lenSub R _ _ = 1
  rwa [hβ'_eq, hβ_eq]

end LengthDuality

/-! ### 2. Canonical value sets, normalized canonical ideals, and Gorenstein characterization -/

section CanonicalValueSet

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R]

/-- **Value set of a canonical colon**: for canonical `J` and regular `I`,
`valueSet R (J.colon I hI) = {β | fiber (valueSet R I) (frobenius R J hJ.isRegular - β) = ∅}`. -/
theorem IsCanonical.valueSet_colon {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsCanonical J) :
    valueSet R (PaperLib.FractionalIdeal.colon J I hI) =
      {β : BranchIndex R → ℤ |
        GoodSemigroup.fiber (valueSet R I) (frobenius R J hJ.isRegular - β) = ∅} := by
  classical
  refine GoodSemigroup.eq_fiber_empty_of_coordClosedFiber_iff
    (isGoodValueSet_valueSet R (PaperLib.FractionalIdeal.colon J I hI) (hJ.isRegular.colon hI))
    (isGoodValueSet_valueSet R J hJ.isRegular)
    (fun _ hx _ hy ↦ add_mem_valueSet_of_colon R hI hx hy) fun α β hαβ i ↦ ?_
  have hsum := IsCanonical.length_valFiltration_add_colon_eq_one R hI hJ hαβ i
  change lenSub R _ _ + lenSub R _ _ = 1 at hsum
  rw [lenSub_valFiltration_step R I hI α i,
    lenSub_valFiltration_step_sub R (PaperLib.FractionalIdeal.colon J I hI)
      (hJ.isRegular.colon hI) β i] at hsum
  rw [← Set.not_nonempty_iff_eq_empty]
  by_cases hc1 : (GoodSemigroup.coordClosedFiber i (valueSet R I) α).Nonempty <;>
    by_cases hc2 : (GoodSemigroup.coordClosedFiber i
      (valueSet R (PaperLib.FractionalIdeal.colon J I hI))
      (β - GoodSemigroup.basisVec i)).Nonempty <;>
    simp only [hc1, hc2, ↓reduceIte] at hsum
  · exact absurd hsum (by decide)
  · exact ⟨fun h ↦ absurd hc1 h, fun h ↦ absurd h hc2⟩
  · exact ⟨fun _ ↦ hc2, fun _ ↦ hc1⟩
  · exact absurd hsum (by decide)

/-- **Value set of a canonical fractional ideal**: for any canonical fractional ideal `J`,
`valueSet R J = {β | fiber (valueSet R 1) (frobenius R J hJ.isRegular - β) = ∅}`. -/
theorem IsCanonical.valueSet_eq {J : FractionalIdeal R⁰ (FractionRing R)}
    (hJ : PaperLib.FractionalIdeal.IsCanonical J) :
    valueSet R J =
      {β : BranchIndex R → ℤ |
        GoodSemigroup.fiber (valueSet R 1) (frobenius R J hJ.isRegular - β) = ∅} := by
  simpa only [PaperLib.FractionalIdeal.colon_one] using
    IsCanonical.valueSet_colon R PaperLib.FractionalIdeal.isRegular_one hJ

/-- The **canonical value set** `K_R = {β | fiber (valueSet R 1) (frobenius R 1 _ - β) = ∅}` of an
admissible one-dimensional local ring `R`. -/
@[expose] noncomputable def canonicalValueSet : Set (BranchIndex R → ℤ) :=
  {β : BranchIndex R → ℤ |
    GoodSemigroup.fiber (valueSet R 1)
      (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one - β) = ∅}

theorem canonicalValueSet_def :
    canonicalValueSet R =
      {β : BranchIndex R → ℤ |
        GoodSemigroup.fiber (valueSet R 1)
          (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one - β) = ∅} :=
  rfl

@[simp, grind =]
theorem mem_canonicalValueSet_iff {β : BranchIndex R → ℤ} :
    β ∈ canonicalValueSet R ↔
      GoodSemigroup.fiber (valueSet R 1)
        (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one - β) = ∅ :=
  Iff.rfl

/-- `0` belongs to `canonicalValueSet R`. -/
theorem zero_mem_canonicalValueSet : (0 : BranchIndex R → ℤ) ∈ canonicalValueSet R := by
  rw [mem_canonicalValueSet_iff, sub_zero]
  exact fiber_frobenius_eq_empty R 1 PaperLib.FractionalIdeal.isRegular_one

/-- Every element of `canonicalValueSet R` has nonnegative branch coordinates. -/
theorem nonneg_of_mem_canonicalValueSet {α : BranchIndex R → ℤ}
    (hα : α ∈ canonicalValueSet R) : 0 ≤ α := by
  classical
  intro i
  by_contra hlt; push Not at hlt
  have hlt' : α i < 0 := hlt
  let θ : BranchIndex R → ℤ := fun j ↦
    if j = i then frobenius R 1 PaperLib.FractionalIdeal.isRegular_one i - α i
    else max (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one j - α j)
      (conductor R 1 PaperLib.FractionalIdeal.isRegular_one j) + 1
  have hθ_mem : θ ∈ valueSet R 1 :=
    mem_valueSet_of_conductor_le R PaperLib.FractionalIdeal.isRegular_one fun j ↦ by
      dsimp [θ]; split_ifs with hji
      · subst hji
        have hfa := congrFun (frobenius_add_one R 1 PaperLib.FractionalIdeal.isRegular_one) j
        simp only [Pi.add_apply, Pi.one_apply] at hfa; omega
      · have := le_max_right (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one j - α j)
          (conductor R 1 PaperLib.FractionalIdeal.isRegular_one j)
        omega
  have hθ_fib : θ ∈ GoodSemigroup.fiber (valueSet R 1)
      (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one - α) :=
    GoodSemigroup.mem_fiber_iff.mpr ⟨i, GoodSemigroup.mem_coordOpenFiber_iff.mpr
      ⟨hθ_mem, by simp [θ], fun j hji ↦ by
        simp only [θ, hji, ↓reduceIte, Pi.sub_apply]
        have := le_max_left (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one j - α j)
          (conductor R 1 PaperLib.FractionalIdeal.isRegular_one j)
        omega⟩⟩
  exact ((mem_canonicalValueSet_iff R).mp hα).subset hθ_fib

private lemma conductor_eq_of_valueSet_eq_canonicalValueSet
    {ω : FractionalIdeal R⁰ (FractionRing R)} (hω : PaperLib.FractionalIdeal.IsRegular ω)
    (hval : valueSet R ω = canonicalValueSet R) :
    conductor R ω hω = conductor R 1 PaperLib.FractionalIdeal.isRegular_one := by
  classical
  have hle : conductor R ω hω ≤ conductor R 1 PaperLib.FractionalIdeal.isRegular_one := by
    refine conductor_le_of_forall_mem_valueSet R hω fun γ hγ ↦ ?_
    rw [hval, mem_canonicalValueSet_iff]
    ext θ; simp only [Set.mem_empty_iff_false, iff_false, GoodSemigroup.mem_fiber_iff, not_exists]
    intro i hθ
    obtain ⟨hθ1, hθi, _⟩ := GoodSemigroup.mem_coordOpenFiber_iff.mp hθ
    have hθ0 : 0 ≤ θ i := by
      have hsub := valueSet_mono R (one_le_integralClosureFractionalIdeal R) hθ1
      rw [valueSet_integralClosure, Set.mem_ofPred_eq] at hsub; exact hsub i
    have hfa := congrFun (frobenius_add_one R 1 PaperLib.FractionalIdeal.isRegular_one) i
    have hγi : conductor R 1 PaperLib.FractionalIdeal.isRegular_one i ≤ γ i := hγ i
    simp only [Pi.add_apply, Pi.one_apply, Pi.sub_apply] at hfa hθi; omega
  refine le_antisymm hle fun i ↦ ?_
  by_contra hlt; push Not at hlt
  have hlt' : conductor R ω hω i < conductor R 1 PaperLib.FractionalIdeal.isRegular_one i := hlt
  let β : BranchIndex R → ℤ := fun j ↦
    if j = i then frobenius R 1 PaperLib.FractionalIdeal.isRegular_one i
    else conductor R 1 PaperLib.FractionalIdeal.isRegular_one j
  have hc_le : conductor R ω hω ≤ β := fun j ↦ by
    dsimp [β]; split_ifs with hji
    · subst hji
      have hfa := congrFun (frobenius_add_one R 1 PaperLib.FractionalIdeal.isRegular_one) j
      simp only [Pi.add_apply, Pi.one_apply] at hfa; omega
    · exact hle j
  have hβ_mem : β ∈ canonicalValueSet R := hval ▸ mem_valueSet_of_conductor_le R hω hc_le
  have h0_fib : (0 : BranchIndex R → ℤ) ∈ GoodSemigroup.fiber (valueSet R 1)
      (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one - β) :=
    GoodSemigroup.mem_fiber_iff.mpr ⟨i, GoodSemigroup.mem_coordOpenFiber_iff.mpr
      ⟨zero_mem_valueSet_one R, by simp [β], fun j hji ↦ by
        have hfa := congrFun (frobenius_add_one R 1 PaperLib.FractionalIdeal.isRegular_one) j
        simp only [β, hji, ↓reduceIte, Pi.zero_apply, Pi.sub_apply, Pi.add_apply,
          Pi.one_apply] at hfa ⊢
        omega⟩⟩
  exact ((mem_canonicalValueSet_iff R).mp hβ_mem).subset h0_fib

/-- **Existence of a normalized canonical ideal**: every admissible local ring `R` admits a
canonical fractional ideal `ω` with `1 ≤ ω ≤ integralClosureFractionalIdeal R`,
`valueSet R ω = canonicalValueSet R`, and
`frobenius R ω hω.isRegular = frobenius R 1 PaperLib.FractionalIdeal.isRegular_one`. -/
theorem exists_normalized_canonical :
    ∃ ω : FractionalIdeal R⁰ (FractionRing R), ∃ hω : PaperLib.FractionalIdeal.IsCanonical ω,
      1 ≤ ω ∧ ω ≤ integralClosureFractionalIdeal R ∧
        valueSet R ω = canonicalValueSet R ∧
        frobenius R ω hω.isRegular = frobenius R 1 PaperLib.FractionalIdeal.isRegular_one := by
  obtain ⟨J, hJ⟩ := exists_isCanonical R
  obtain ⟨u, hu⟩ := exists_unit_with_val R
    (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one - frobenius R J hJ.isRegular)
  let ω₀ := FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * J
  have hω₀ : PaperLib.FractionalIdeal.IsCanonical ω₀ := hJ.spanSingleton_mul u
  have hval₀ : valueSet R ω₀ = canonicalValueSet R := by
    rw [valueSet_spanSingleton_mul, IsCanonical.valueSet_eq R hJ, hu]
    ext γ; rw [GoodSemigroup.mem_translate_iff, Set.mem_ofPred_eq, mem_canonicalValueSet_iff]
    have heq : frobenius R J hJ.isRegular -
        (γ - (frobenius R 1 PaperLib.FractionalIdeal.isRegular_one -
          frobenius R J hJ.isRegular)) =
        frobenius R 1 PaperLib.FractionalIdeal.isRegular_one - γ := by
      ext j; simp only [Pi.sub_apply]; omega
    rw [heq]
  obtain ⟨x, hxω₀, hxval⟩ : (0 : BranchIndex R → ℤ) ∈ valueSet R ω₀ :=
    hval₀ ▸ zero_mem_canonicalValueSet R
  let xq : FractionRing R := x.1
  have hxu : IsUnit xq := by
    have hxmem : xq ∈ (FractionRing R)⁰ := x.2
    rwa [IsFractionRing.nonZeroDivisors_eq_isUnit R (FractionRing R), IsUnit.mem_submonoid_iff]
      at hxmem
  let ux : (FractionRing R)ˣ := hxu.unit
  have hux_val : valOfUnit R ux = 0 := hxval
  let ω := FractionalIdeal.spanSingleton R⁰ (↑ux⁻¹ : FractionRing R) * ω₀
  have hω : PaperLib.FractionalIdeal.IsCanonical ω := hω₀.spanSingleton_mul ux⁻¹
  have hval : valueSet R ω = canonicalValueSet R := by
    rw [valueSet_spanSingleton_mul, hval₀]
    have hinv0 : valOfUnit R ux⁻¹ = 0 := funext fun j ↦ by rw [valOfUnit_inv, hux_val]; simp
    rw [hinv0, GoodSemigroup.translate_zero]
  have h1_le : 1 ≤ ω := by
    rw [FractionalIdeal.one_le]
    have hmem : (↑ux⁻¹ : FractionRing R) * (ux : FractionRing R) ∈ ω := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self R⁰ (↑ux⁻¹ : FractionRing R)) hxω₀
    rwa [Units.inv_mul ux] at hmem
  have hle_int : ω ≤ integralClosureFractionalIdeal R := by
    have h0_le : 0 ≤ minValue R ω hω.isRegular :=
      nonneg_of_mem_canonicalValueSet R (hval ▸ minValue_mem_valueSet R ω hω.isRegular)
    intro y hy
    have hy' : y ∈ (ω : Submodule R (FractionRing R)) := hy
    rw [← valFiltration_eq_self_of_le_minValue R ω hω.isRegular h0_le, mem_valFiltration_iff] at hy'
    exact (mem_integralClosureFractionalIdeal_iff R).mpr
      ((mem_integralClosure_iff_nonneg_extendedVal R).mpr fun i ↦ hy'.2 i)
  have hfrob : frobenius R ω hω.isRegular =
      frobenius R 1 PaperLib.FractionalIdeal.isRegular_one := by
    have hcond := conductor_eq_of_valueSet_eq_canonicalValueSet R hω.isRegular hval
    ext j
    have h1j := congrFun (frobenius_add_one R ω hω.isRegular) j
    have h2j := congrFun (frobenius_add_one R 1 PaperLib.FractionalIdeal.isRegular_one) j
    have hcj := congrFun hcond j
    simp only [Pi.add_apply, Pi.one_apply] at h1j h2j; omega
  exact ⟨ω, hω, h1_le, hle_int, hval, hfrob⟩

/-- **Uniqueness up to a unit of the normalization**: any two canonical fractional ideals with the
same value set differ by multiplication by a unit of `integralClosure R (FractionRing R)`. -/
theorem exists_unit_integralClosure_mul_eq_of_isCanonical_of_valueSet_eq
    {J₁ J₂ : FractionalIdeal R⁰ (FractionRing R)}
    (hJ₁ : PaperLib.FractionalIdeal.IsCanonical J₁)
    (hJ₂ : PaperLib.FractionalIdeal.IsCanonical J₂)
    (heq : valueSet R J₁ = valueSet R J₂) :
    ∃ u : (FractionRing R)ˣ,
      (u : FractionRing R) ∈ integralClosure R (FractionRing R) ∧
      (↑u⁻¹ : FractionRing R) ∈ integralClosure R (FractionRing R) ∧
      J₂ = FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * J₁ := by
  obtain ⟨u, hu⟩ := hJ₁.exists_unit_mul_eq (IsAdmissibleRing.ringKrullDim_eq_one (R := R)) hJ₂
  have hcond_eq : conductor R J₂ hJ₂.isRegular = valOfUnit R u + conductor R J₁ hJ₁.isRegular :=
    (conductor_eq_of_valueSet_eq R hJ₂.isRegular (hJ₁.isRegular.spanSingleton_mul u)
      (congrArg (valueSet R) hu)).trans (conductor_spanSingleton_mul R J₁ hJ₁.isRegular u)
  have hcond_same := conductor_eq_of_valueSet_eq R hJ₁.isRegular hJ₂.isRegular heq
  have hv0 : valOfUnit R u = 0 := funext fun i ↦ by
    have h1 := congrFun hcond_eq i; have h2 := congrFun hcond_same i
    simp only [Pi.add_apply, Pi.zero_apply] at h1 ⊢; omega
  obtain ⟨hu1, hu2⟩ := (isUnit_integralClosure_iff_valOfUnit_eq_zero R u).mpr hv0
  exact ⟨u, hu1, hu2, hu⟩

private lemma one_le_length_colon_maximalIdeal
    {J : FractionalIdeal R⁰ (FractionRing R)} (hJ : PaperLib.FractionalIdeal.IsRegular J)
    (hM : PaperLib.FractionalIdeal.IsRegular
      (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ (FractionRing R))) :
    1 ≤ lenSub R (J : Submodule R (FractionRing R))
      (PaperLib.FractionalIdeal.colon J
          (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ (FractionRing R)) hM :
        Submodule R (FractionRing R)) := by
  have : Ring.KrullDimLE 1 R := krullDimLE_one R
  obtain ⟨d, hdm, hd0⟩ :=
    PaperLib.FractionalIdeal.exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay
      (IsAdmissibleRing.ringKrullDim_eq_one (R := R))
  let ud : (FractionRing R)ˣ := (IsLocalization.map_units (FractionRing R) ⟨d, hd0⟩).unit
  let K := FractionalIdeal.spanSingleton R⁰ (↑ud⁻¹ : FractionRing R) * J
  have hJ_le_K : J ≤ K := fun x hx ↦ by
    have hdx : (ud : FractionRing R) * x ∈ J := by
      change algebraMap R (FractionRing R) d * x ∈ J
      rw [← Algebra.smul_def]; exact (J : Submodule R (FractionRing R)).smul_mem d hx
    simpa [K, ← mul_assoc] using FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self R⁰ (↑ud⁻¹ : FractionRing R)) hdx
  have hJ_ne_K : J ≠ K := fun heq ↦ by
    have hcond := (conductor_eq_of_valueSet_eq R hJ (hJ.spanSingleton_mul ud⁻¹)
      (congrArg (valueSet R) heq)).trans (conductor_spanSingleton_mul R J hJ ud⁻¹)
    have hv0 : valOfUnit R ud = 0 := funext fun i ↦ by
      have hi := congrFun hcond i
      simp only [Pi.add_apply, valOfUnit_inv, Pi.zero_apply] at hi ⊢; omega
    obtain ⟨_, hinv⟩ := (isUnit_integralClosure_iff_valOfUnit_eq_zero R ud).mpr hv0
    obtain ⟨i⟩ := nonempty_branchIndex R
    have hd_branch : algebraMap R ↥(integralClosure R (FractionRing R)) d ∈ i.asIdeal := by
      change d ∈ i.asIdeal.under R; rwa [under_asIdeal_branchIndex i]
    have h1_mem : (1 : ↥(integralClosure R (FractionRing R))) ∈ i.asIdeal :=
      (show algebraMap R ↥(integralClosure R (FractionRing R)) d * ⟨↑ud⁻¹, hinv⟩ = 1 from
        Subtype.ext (Units.mul_inv ud)) ▸ i.asIdeal.mul_mem_right _ hd_branch
    exact i.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  let p := (J : Submodule R (FractionRing R)).comap (K : Submodule R (FractionRing R)).subtype
  let Q := ↥(K : Submodule R (FractionRing R)) ⧸ p
  have _ : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr fun htop ↦
    hJ_ne_K (le_antisymm hJ_le_K fun x hxK ↦
      show (⟨x, hxK⟩ : ↥(K : Submodule R (FractionRing R))) ∈ p by rw [htop]; trivial)
  have _ : IsArtinian R Q :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (hJ.isFiniteLength_quotient_of_le hJ_le_K)).2
  obtain ⟨N, hN_ne, hN_min⟩ :=
    IsArtinian.set_has_minimal (R := R) (M := Q) {N | N ≠ ⊥} ⟨⊤, top_ne_bot⟩
  obtain ⟨q, hqN, hq0⟩ : ∃ q ∈ N, q ≠ 0 := by
    by_contra hall; push Not at hall
    exact hN_ne (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot R).mpr (hall x hx))
  have hmq : ∀ r ∈ IsLocalRing.maximalIdeal R, r • q = 0 := fun r hr ↦ by
    by_contra hrq
    let M : Submodule R Q := Submodule.span R {r • q}
    have hM_le : M ≤ N := (Submodule.span_singleton_le_iff_mem _ _).mpr (N.smul_mem r hqN)
    have hM_ne : M ≠ ⊥ := fun hbot ↦ hrq <|
      (Submodule.mem_bot R).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
    have hMN : M = N := by by_contra hne; exact hN_min M hM_ne (lt_of_le_of_ne hM_le hne)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hMN.symm ▸ hqN)
    obtain ⟨u, hu⟩ : IsUnit (1 - s * r) := IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top <| Ideal.eq_top_of_isUnit_mem _
        (show (1 : R) ∈ IsLocalRing.maximalIdeal R by
          simpa using (IsLocalRing.maximalIdeal R).add_mem hmem
            ((IsLocalRing.maximalIdeal R).mul_mem_left s hr)) isUnit_one
    have h0 : (1 - s * r) • q = 0 := by rw [sub_smul, one_smul, mul_smul, hs, sub_self]
    exact hq0 <| calc q = (↑u⁻¹ : R) • ((u : R) • q) := by rw [← mul_smul, Units.inv_mul, one_smul]
      _ = (↑u⁻¹ : R) • ((1 - s * r) • q) := by rw [hu]
      _ = 0 := by rw [h0, smul_zero]
  obtain ⟨⟨x, hxK⟩, hxq⟩ := Submodule.Quotient.mk_surjective p q
  have hx_not_J : x ∉ J := fun hxJ ↦ hq0 (hxq ▸ (Submodule.Quotient.mk_eq_zero p).mpr hxJ)
  have hx_col :
      x ∈ PaperLib.FractionalIdeal.colon J
        (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ (FractionRing R)) hM := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    have hmk0 : (Submodule.Quotient.mk (r • (⟨x, hxK⟩ : ↥(K : Submodule R (FractionRing R)))) :
        Q) = 0 := by rw [Submodule.Quotient.mk_smul, hxq, hmq r hr]
    have hrx : r • x ∈ J := (Submodule.Quotient.mk_eq_zero p).mp hmk0
    rwa [mul_comm, ← Algebra.smul_def]
  let Jm := (PaperLib.FractionalIdeal.colon J
      (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ (FractionRing R)) hM :
    Submodule R (FractionRing R))
  have _ : Nontrivial (↥Jm ⧸ (J : Submodule R (FractionRing R)).comap Jm.subtype) :=
    Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ hx_not_J <|
      show (⟨x, hx_col⟩ : ↥Jm) ∈ (J : Submodule R (FractionRing R)).comap Jm.subtype by
        rw [htop]; trivial
  exact Order.one_le_iff_pos.mpr Module.length_pos

/-- **Value-set characterization of canonical fractional ideals (translation form)**: a regular
fractional ideal `J` of an admissible local ring `R` is canonical if and only if `valueSet R J` is
a translate of `canonicalValueSet R`. -/
theorem isCanonical_iff_valueSet_eq_translate_canonicalValueSet
    {J : FractionalIdeal R⁰ (FractionRing R)} (hJ : PaperLib.FractionalIdeal.IsRegular J) :
    PaperLib.FractionalIdeal.IsCanonical J ↔ ∃ α : BranchIndex R → ℤ,
      valueSet R J = GoodSemigroup.translate α (canonicalValueSet R) := by
  constructor
  · intro hcan
    refine ⟨frobenius R J hJ - frobenius R 1 PaperLib.FractionalIdeal.isRegular_one, ?_⟩
    rw [IsCanonical.valueSet_eq R hcan]; ext γ
    rw [Set.mem_ofPred_eq, GoodSemigroup.mem_translate_iff, mem_canonicalValueSet_iff]
    have heq : frobenius R 1 PaperLib.FractionalIdeal.isRegular_one -
        (γ - (frobenius R J hJ - frobenius R 1 PaperLib.FractionalIdeal.isRegular_one)) =
        frobenius R J hJ - γ := by ext j; simp only [Pi.sub_apply]; omega
    rw [heq]
  · rintro ⟨α, hα⟩
    have : Ring.KrullDimLE 1 R := krullDimLE_one R
    obtain ⟨u, hu⟩ := exists_unit_with_val R (-α)
    let J' := FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * J
    have hJ' : PaperLib.FractionalIdeal.IsRegular J' := hJ.spanSingleton_mul u
    rw [← PaperLib.FractionalIdeal.isCanonical_spanSingleton_mul_iff (J := J) u]
    have hvalJ' : valueSet R J' = canonicalValueSet R := by
      rw [valueSet_spanSingleton_mul, hu, hα, GoodSemigroup.translate_translate, neg_add_cancel,
        GoodSemigroup.translate_zero]
    obtain ⟨ω, hω, _, _, hvalω, _⟩ := exists_normalized_canonical R
    set mF : FractionalIdeal R⁰ (FractionRing R) :=
      (IsLocalRing.maximalIdeal R : FractionalIdeal R⁰ (FractionRing R))
    have hM : PaperLib.FractionalIdeal.IsRegular mF :=
      PaperLib.FractionalIdeal.isRegular_maximalIdeal_of_isCohenMacaulay
        (IsAdmissibleRing.ringKrullDim_eq_one (R := R))
    have hJ'_le_Jm : J' ≤ PaperLib.FractionalIdeal.colon J' mF hM := by
      simpa only [PaperLib.FractionalIdeal.colon_one] using
        PaperLib.FractionalIdeal.colon_antitone_right J' hM
          PaperLib.FractionalIdeal.isRegular_one (FractionalIdeal.coeIdeal_le_one : mF ≤ 1)
    have hω_le_ωm : ω ≤ PaperLib.FractionalIdeal.colon ω mF hM := by
      simpa only [PaperLib.FractionalIdeal.colon_one] using
        PaperLib.FractionalIdeal.colon_antitone_right ω hM
          PaperLib.FractionalIdeal.isRegular_one (FractionalIdeal.coeIdeal_le_one : mF ≤ 1)
    have hsub_col : valueSet R (PaperLib.FractionalIdeal.colon J' mF hM) ⊆
        valueSet R (PaperLib.FractionalIdeal.colon ω mF hM) := by
      rw [IsCanonical.valueSet_colon R hM hω,
        ← frobenius_eq_of_valueSet_eq R hJ' hω.isRegular (hvalJ'.trans hvalω.symm)]
      exact GoodSemigroup.subset_fiber_empty_of_add_subset (isGoodValueSet_valueSet R J' hJ')
        (fun _ hx _ hy ↦ add_mem_valueSet_of_colon R hM hx hy)
    let a : BranchIndex R → ℤ :=
      (minValue R J' hJ' ⊓
          minValue R (PaperLib.FractionalIdeal.colon J' mF hM) (hJ'.colon hM)) ⊓
        (minValue R ω hω.isRegular ⊓
          minValue R (PaperLib.FractionalIdeal.colon ω mF hM) (hω.isRegular.colon hM))
    let b : BranchIndex R → ℤ :=
      (conductor R J' hJ' ⊔
          conductor R (PaperLib.FractionalIdeal.colon J' mF hM) (hJ'.colon hM)) ⊔
        (conductor R ω hω.isRegular ⊔
          conductor R (PaperLib.FractionalIdeal.colon ω mF hM) (hω.isRegular.colon hM))
    have hab : a ≤ b := (inf_le_left.trans inf_le_left).trans
      ((minValue_le_of_mem_valueSet R hJ' (conductor_mem_valueSet R J' hJ')).trans
        (le_sup_left.trans le_sup_left))
    obtain ⟨ub, hub⟩ := exists_unit_with_val R b
    let Sb := FractionalIdeal.spanSingleton R⁰ (ub : FractionRing R) *
      integralClosureFractionalIdeal R
    have hSb_reg : PaperLib.FractionalIdeal.IsRegular Sb :=
      (isRegular_integralClosureFractionalIdeal R).spanSingleton_mul ub
    have hJ'a := valFiltration_eq_self_of_le_minValue R J' hJ' (α := a)
      (inf_le_left.trans inf_le_left)
    have hJ'ma := valFiltration_eq_self_of_le_minValue R _ (hJ'.colon hM) (α := a)
      (inf_le_left.trans inf_le_right)
    have hωa := valFiltration_eq_self_of_le_minValue R ω hω.isRegular (α := a)
      (inf_le_right.trans inf_le_left)
    have hωma := valFiltration_eq_self_of_le_minValue R _ (hω.isRegular.colon hM) (α := a)
      (inf_le_right.trans inf_le_right)
    have hJ'b : valFiltration R J' b = (Sb : Submodule R (FractionRing R)) :=
      hub ▸ valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le R J' hJ' ub
        (hub.symm ▸ le_sup_left.trans le_sup_left)
    have hJ'mb : valFiltration R (PaperLib.FractionalIdeal.colon J' mF hM) b =
        (Sb : Submodule R (FractionRing R)) :=
      hub ▸ valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le R _ (hJ'.colon hM) ub
        (hub.symm ▸ le_sup_right.trans le_sup_left)
    have hωb : valFiltration R ω b = (Sb : Submodule R (FractionRing R)) :=
      hub ▸ valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le R ω hω.isRegular ub
        (hub.symm ▸ le_sup_left.trans le_sup_right)
    have hωmb : valFiltration R (PaperLib.FractionalIdeal.colon ω mF hM) b =
        (Sb : Submodule R (FractionRing R)) :=
      hub ▸ valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le R _
        (hω.isRegular.colon hM) ub (hub.symm ▸ le_sup_right.trans le_sup_right)
    have hSb_le_J' : Sb ≤ J' := fun x hx ↦ valFiltration_le R J' b
      (by rw [hJ'b]; exact hx)
    have hSb_le_ω : Sb ≤ ω := fun x hx ↦ valFiltration_le R ω b
      (by rw [hωb]; exact hx)
    have hlen_eq :
        lenSub R (Sb : Submodule R (FractionRing R)) (J' : Submodule R (FractionRing R)) =
          lenSub R (Sb : Submodule R (FractionRing R)) (ω : Submodule R (FractionRing R)) :=
      (lenSub_congr R hJ'b hJ'a).symm.trans <|
        (length_valFiltration_quotient_eq_of_valueSet_eq R hJ' hω.isRegular
          (hvalJ'.trans hvalω.symm) hab).trans (lenSub_congr R hωb hωa)
    have hlen_le : lenSub R (Sb : Submodule R (FractionRing R))
          (PaperLib.FractionalIdeal.colon J' mF hM : Submodule R (FractionRing R)) ≤
        lenSub R (Sb : Submodule R (FractionRing R))
          (PaperLib.FractionalIdeal.colon ω mF hM : Submodule R (FractionRing R)) := by
      rw [← lenSub_congr R hJ'mb hJ'ma, ← lenSub_congr R hωmb hωma]
      exact length_valFiltration_quotient_le_of_valueSet_subset R (hJ'.colon hM)
        (hω.isRegular.colon hM) hsub_col hab
    rw [lenSub_chain R hSb_le_J' hJ'_le_Jm, lenSub_chain R hSb_le_ω hω_le_ωm, hlen_eq] at hlen_le
    have hω_len1 := (PaperLib.FractionalIdeal.isCanonical_iff_length_colon_maximalIdeal_eq_one
      (IsAdmissibleRing.ringKrullDim_eq_one (R := R)) hω.isRegular hM).mp hω
    have hfin : lenSub R (Sb : Submodule R (FractionRing R))
        (ω : Submodule R (FractionRing R)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (hSb_reg.isFiniteLength_quotient_of_le hSb_le_ω)
    have hle1 : lenSub R (J' : Submodule R (FractionRing R))
        (PaperLib.FractionalIdeal.colon J' mF hM : Submodule R (FractionRing R)) ≤ 1 :=
      (WithTop.add_le_add_iff_left hfin).mp (hω_len1 ▸ hlen_le)
    exact (PaperLib.FractionalIdeal.isCanonical_iff_length_colon_maximalIdeal_eq_one
      (IsAdmissibleRing.ringKrullDim_eq_one (R := R)) hJ' hM).mpr
      (le_antisymm hle1 (one_le_length_colon_maximalIdeal R hJ' hM))

/-- **Value-set characterization of canonical fractional ideals (fiber-empty form)**: a regular
fractional ideal `J` of an admissible local ring `R` is canonical if and only if
`valueSet R J = {β | fiber (valueSet R 1) (frobenius R J hJ - β) = ∅}`. -/
theorem isCanonical_iff_valueSet_eq_fiber_empty
    {J : FractionalIdeal R⁰ (FractionRing R)} (hJ : PaperLib.FractionalIdeal.IsRegular J) :
    PaperLib.FractionalIdeal.IsCanonical J ↔
      valueSet R J =
        {β : BranchIndex R → ℤ |
          GoodSemigroup.fiber (valueSet R 1) (frobenius R J hJ - β) = ∅} := by
  refine ⟨fun hcan ↦ IsCanonical.valueSet_eq R hcan, fun hval ↦ ?_⟩
  refine (isCanonical_iff_valueSet_eq_translate_canonicalValueSet R hJ).mpr
    ⟨frobenius R J hJ - frobenius R 1 PaperLib.FractionalIdeal.isRegular_one, ?_⟩
  rw [hval]; ext γ
  rw [Set.mem_ofPred_eq, GoodSemigroup.mem_translate_iff, mem_canonicalValueSet_iff]
  have heq : frobenius R 1 PaperLib.FractionalIdeal.isRegular_one -
      (γ - (frobenius R J hJ - frobenius R 1 PaperLib.FractionalIdeal.isRegular_one)) =
      frobenius R J hJ - γ := by ext j; simp only [Pi.sub_apply]; omega
  rw [heq]

/-- **Kunz–Gorenstein symmetry equivalence**: an admissible one-dimensional local ring `R` is
Gorenstein (`TauCeti.IsIwanagaGorenstein R`) if and only if its value semigroup `valueSet R 1`
coincides with `canonicalValueSet R`. -/
theorem isIwanagaGorenstein_iff_valueSet_one_eq_canonicalValueSet :
    TauCeti.IsIwanagaGorenstein R ↔ valueSet R 1 = canonicalValueSet R := by
  rw [← PaperLib.FractionalIdeal.isCanonical_one_iff_isIwanagaGorenstein (Q := FractionRing R)
      (IsAdmissibleRing.ringKrullDim_eq_one (R := R)),
    isCanonical_iff_valueSet_eq_fiber_empty R PaperLib.FractionalIdeal.isRegular_one,
    canonicalValueSet_def]

end CanonicalValueSet

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- `PowerSeries ℚ` is an admissible one-dimensional local ring. -/
instance instIsAdmissibleRingPowerSeriesRat : IsAdmissibleRing (PowerSeries ℚ) :=
  isAdmissibleRing_powerSeries_rat.2

/-- Over the Gorenstein admissible ring `PowerSeries ℚ`, the canonical value set coincides with
the value semigroup `valueSet (PowerSeries ℚ) 1`. -/
theorem canonicalValueSet_eq_valueSet_one_powerSeries_rat :
    canonicalValueSet (PowerSeries ℚ) = valueSet (PowerSeries ℚ) 1 :=
  ((isCanonical_iff_valueSet_eq_fiber_empty (PowerSeries ℚ)
    PaperLib.FractionalIdeal.isRegular_one).mp
    PaperLib.FractionalIdeal.isCanonical_one_powerSeries_rat).symm

/-- Over `PowerSeries ℚ`, `valueSet (PowerSeries ℚ) 1` equals the nonnegative orthant
`{α | ∀ i, 0 ≤ α i}`. -/
theorem valueSet_one_powerSeries_rat :
    valueSet (PowerSeries ℚ) 1 = {α | ∀ i, 0 ≤ α i} := by
  have hbot : integralClosure (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) = ⊥ :=
    IsIntegrallyClosed.integralClosure_eq_bot
      (R := PowerSeries ℚ) (K := FractionRing (PowerSeries ℚ))
  have h1 : integralClosureFractionalIdeal (PowerSeries ℚ) = 1 := by
    ext x
    rw [mem_integralClosureFractionalIdeal_iff, FractionalIdeal.mem_one_iff, hbot, Algebra.mem_bot]
    exact Iff.rfl
  rw [← h1, valueSet_integralClosure]

end Witnesses

end IsLocalRing.IsAdmissibleRing
