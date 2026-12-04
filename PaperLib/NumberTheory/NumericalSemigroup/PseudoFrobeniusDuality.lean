module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.MaximalEmbedding
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical Semigroup Extensions: Integer Lift, Domination Duality, and Minimal Multiplicity

This module extends the canonical numerical-semigroup theory of
`TauCeti.NumberTheory.NumericalSemigroup.Basic`,
`PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup`,
`PaperLib.NumberTheory.NumericalSemigroup.Apery`,
`PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`, and
`PaperLib.NumberTheory.NumericalSemigroup.Wilf.MaximalEmbedding` on `AddSubmonoid ℕ` with:

- Proper-semigroup lower bounds (`two_le_numericalMultiplicity_of_ne_top`,
  `two_le_numericalConductor_of_ne_top`, `one_le_numericalFrobenius_of_ne_top`),
  `notMem_of_pos_of_lt_numericalMultiplicity`, and
  `IsNumericalSemigroup.numericalMultiplicity_eq_one_iff`.
- Sylvester's two-generator conductor and Frobenius formulas
  (`Nat.Coprime.numericalConductor_closure_pair`, `Nat.Coprime.numericalFrobenius_closure_pair`).
- The integer-lifted membership predicate `AddSubmonoid.memInt` and domination duality
  `AddSubmonoid.IsNumericalSemigroup.exists_mem_pseudoFrobeniusSet_sub_mem`.
- Additive decomposition into minimal generators (`exists_mem_minimalGenerators_add_mem`),
  the minimal-generator pseudo-Frobenius test (`mem_pseudoFrobeniusSet_iff_minimalGenerators`), and
  `minimalGeneratorsFinset`.
- Pseudo-Frobenius and Frobenius formulas in the minimal-multiplicity (maximal embedding dimension)
  case (`IsMaximalEmbeddingDimension.pseudoFrobeniusSet_eq`,
  `IsMaximalEmbeddingDimension.ncard_pseudoFrobeniusSet_eq`,
  `IsMaximalEmbeddingDimension.numericalFrobenius_eq`,
  `IsMaximalEmbeddingDimension.numericalFrobenius_sub_one_mem_pseudoFrobeniusSet_iff`), plus
  concrete evaluations on `⟨2, 3⟩` and `⟨3, 4, 5⟩`.
-/

public section

namespace AddSubmonoid

/-! ### 1. Multiplicity, Conductor, and Frobenius Bounds for Proper Semigroups -/

/-- Positive natural numbers strictly below `S.numericalMultiplicity` do not belong to `S`. -/
theorem notMem_of_pos_of_lt_numericalMultiplicity {S : AddSubmonoid ℕ} {n : ℕ} (hpos : 0 < n)
    (hlt : n < S.numericalMultiplicity) : n ∉ S :=
  fun hn ↦ (numericalMultiplicity_le hn hpos).not_gt hlt

/-- A numerical semigroup `S` has `numericalMultiplicity = 1` if and only if it equals `⊤`. -/
theorem IsNumericalSemigroup.numericalMultiplicity_eq_one_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.numericalMultiplicity = 1 ↔ S = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ numericalMultiplicity_top⟩
  have h1 : 1 ∈ S := h ▸ numericalMultiplicity_mem hS
  exact (eq_top_iff' S).mpr fun n ↦ by simpa using nsmul_mem h1 n

/-- Every proper numerical semigroup `S ≠ ⊤` has multiplicity at least `2`. -/
theorem IsNumericalSemigroup.two_le_numericalMultiplicity_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 2 ≤ S.numericalMultiplicity := by
  have := numericalMultiplicity_pos hS
  have := mt hS.numericalMultiplicity_eq_one_iff.mp hne
  omega

/-- Every proper numerical semigroup `S ≠ ⊤` has conductor at least `2`. -/
theorem IsNumericalSemigroup.two_le_numericalConductor_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 2 ≤ S.numericalConductor := by
  have hc0 : S.numericalConductor ≠ 0 := mt (numericalConductor_eq_zero_iff hS).mp hne
  have hc1 : S.numericalConductor ≠ 1 := fun h1 ↦ hne <| (eq_top_iff' S).mpr fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact zero_mem S
    · exact mem_of_numericalConductor_le hS (by omega)
  omega

/-- Every proper numerical semigroup `S ≠ ⊤` has Frobenius number at least `1`. -/
theorem IsNumericalSemigroup.one_le_numericalFrobenius_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 1 ≤ S.numericalFrobenius := by
  have := hS.two_le_numericalConductor_of_ne_top hne
  have := numericalFrobenius_add_one S
  omega

end AddSubmonoid

/-! ### 2. Sylvester's Two-Generator Conductor and Frobenius Formulas -/

/-- Sylvester's Frobenius number formula: for coprime `a, b > 0`, the Frobenius number of `⟨a, b⟩`
is `a * b - a - b` (including `⊤` when `a = 1` or `b = 1`). -/
theorem Nat.Coprime.numericalFrobenius_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
      (a : ℤ) * (b : ℤ) - a - b := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha1
  · have htop : AddSubmonoid.closure ({1, b} : Set ℕ) = ⊤ := by
      refine (AddSubmonoid.eq_top_iff' _).mpr fun n ↦ ?_
      simpa [smul_eq_mul] using
        nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert (1 : ℕ) ({b} : Set ℕ))) n
    rw [htop, AddSubmonoid.numericalFrobenius_top]
    push_cast; ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | hb1
  · have htop : AddSubmonoid.closure ({a, 1} : Set ℕ) = ⊤ := by
      refine (AddSubmonoid.eq_top_iff' _).mpr fun n ↦ ?_
      simpa [smul_eq_mul] using
        nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton 1))) n
    rw [htop, AddSubmonoid.numericalFrobenius_top]
    push_cast; ring
  have hS := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  have hf := frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha1 hb1)
  have hcast : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
      ((a * b - a - b : ℕ) : ℤ) :=
    (AddSubmonoid.numericalFrobenius_eq_natCast_iff _ _).mpr
      ⟨hf.1, fun k hk ↦ hf.2 k hk⟩
  have hle : a + b ≤ a * b := by
    have : 2 * (a + b) ≤ 2 * (a * b) := by nlinarith
    omega
  rw [hcast, Nat.cast_sub (by omega : b ≤ a * b - a), Nat.cast_sub (by nlinarith : a ≤ a * b),
    Nat.cast_mul]

/-- Sylvester's conductor formula: for coprime `a, b > 0`, the conductor of `⟨a, b⟩` is
`(a - 1) * (b - 1)`. -/
theorem Nat.Coprime.numericalConductor_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor = (a - 1) * (b - 1) := by
  have hf := hcop.numericalFrobenius_closure_pair ha hb
  have h1 := AddSubmonoid.numericalFrobenius_add_one (AddSubmonoid.closure ({a, b} : Set ℕ))
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  zify [ha1, hb1]
  linarith

namespace AddSubmonoid

/-! ### 3. Integer Membership Lift and Pseudo-Frobenius Domination Duality -/

/-- Integer membership lift of `S : AddSubmonoid ℕ` to `ℤ`: `S.memInt x` iff `∃ h ∈ S, (h : ℤ) = x`.
-/
def memInt (S : AddSubmonoid ℕ) (x : ℤ) : Prop := ∃ h ∈ S, (h : ℤ) = x

lemma memInt_def (S : AddSubmonoid ℕ) (x : ℤ) :
    S.memInt x = (∃ h ∈ S, (h : ℤ) = x) := by rfl

@[simp, grind =]
lemma memInt_iff {S : AddSubmonoid ℕ} {x : ℤ} : S.memInt x ↔ 0 ≤ x ∧ x.toNat ∈ S := by
  rw [memInt_def]
  exact ⟨fun ⟨h, hh, hEq⟩ ↦ hEq ▸ ⟨Int.natCast_nonneg h, by simpa using hh⟩,
    fun ⟨hx0, hmem⟩ ↦ ⟨x.toNat, hmem, Int.toNat_of_nonneg hx0⟩⟩

/-- On natural casts, `S.memInt (n : ℤ)` coincides with `n ∈ S`. -/
theorem memInt_natCast {S : AddSubmonoid ℕ} {n : ℕ} : S.memInt (n : ℤ) ↔ n ∈ S := by simp

/-- On `⊤ : AddSubmonoid ℕ`, `memInt x` coincides with `0 ≤ x`. -/
theorem memInt_top {x : ℤ} : (⊤ : AddSubmonoid ℕ).memInt x ↔ 0 ≤ x := by simp

/-- Every integer satisfying `S.memInt` is nonnegative. -/
theorem nonneg_of_memInt {S : AddSubmonoid ℕ} {x : ℤ} (hx : S.memInt x) : 0 ≤ x :=
  (memInt_iff.mp hx).1

/-- Strictly negative integers never satisfy `S.memInt`. -/
theorem not_memInt_of_neg {S : AddSubmonoid ℕ} {x : ℤ} (hx : x < 0) : ¬ S.memInt x :=
  fun hmem ↦ (nonneg_of_memInt hmem).not_gt hx

/-- `S.memInt` is closed under integer addition. -/
theorem memInt_add {S : AddSubmonoid ℕ} {x y : ℤ} (hx : S.memInt x) (hy : S.memInt y) :
    S.memInt (x + y) := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact ⟨a + b, add_mem ha hb, Nat.cast_add a b⟩

/-- For any numerical semigroup `S` (including `S = ⊤`), `S.numericalFrobenius` is outside `S`. -/
theorem IsNumericalSemigroup.not_memInt_numericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : ¬ S.memInt S.numericalFrobenius := by
  rcases eq_or_ne S ⊤ with rfl | hne
  · simp
  · exact fun h ↦ numericalFrobenius_toNat_notMem hS hne (memInt_iff.mp h).2

/-- Every integer strictly exceeding `S.numericalFrobenius` satisfies `S.memInt`. -/
theorem IsNumericalSemigroup.memInt_of_numericalFrobenius_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℤ} (hx : S.numericalFrobenius < x) : S.memInt x := by
  have := numericalFrobenius_add_one S
  exact memInt_iff.mpr ⟨by omega, mem_of_numericalFrobenius_lt hS (by omega)⟩

/-- For every numerical semigroup `S`, `S.numericalFrobenius` is the greatest integer outside `S`.
-/
theorem IsNumericalSemigroup.isGreatest_compl_memInt_numericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    IsGreatest {x : ℤ | ¬ S.memInt x} S.numericalFrobenius :=
  ⟨hS.not_memInt_numericalFrobenius,
    fun _ hx ↦ le_of_not_gt fun hlt ↦ hx (hS.memInt_of_numericalFrobenius_lt hlt)⟩

/-- Characterization of `S.pseudoFrobeniusSet` using `S.memInt`. -/
theorem mem_pseudoFrobeniusSet_iff_memInt {S : AddSubmonoid ℕ} {x : ℤ} :
    x ∈ S.pseudoFrobeniusSet ↔ ¬ S.memInt x ∧ ∀ h ∈ S, h ≠ 0 → S.memInt (x + (h : ℤ)) := by
  simp only [mem_pseudoFrobeniusSet_iff, memInt_def]
  exact and_congr ⟨fun h ⟨s, hs, hEq⟩ ↦ h s hs hEq, fun h s hs hEq ↦ h ⟨s, hs, hEq⟩⟩ Iff.rfl

/-- Domination duality: `¬ S.memInt x` iff `∃ y ∈ S.pseudoFrobeniusSet, S.memInt (y - x)`. -/
theorem IsNumericalSemigroup.exists_mem_pseudoFrobeniusSet_sub_mem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℤ} :
    ¬ S.memInt x ↔ ∃ y ∈ S.pseudoFrobeniusSet, S.memInt (y - x) := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ hx ↦
    (mem_pseudoFrobeniusSet_iff_memInt.mp hy).1 (add_sub_cancel x y ▸ memInt_add hx hyx)⟩
  set T : Set ℕ := {h : ℕ | h ∈ S ∧ ¬ S.memInt (x + (h : ℤ))}
  have h0 : 0 ∈ T := ⟨zero_mem S, by rwa [Nat.cast_zero, add_zero]⟩
  have hbdd : BddAbove T := ⟨(S.numericalFrobenius - x).toNat, fun h hh ↦ by
    have := hS.isGreatest_compl_memInt_numericalFrobenius.2 hh.2
    omega⟩
  set hmax := sSup T
  obtain ⟨hhmax_mem, hhmax_not⟩ := Nat.sSup_mem ⟨0, h0⟩ hbdd
  refine ⟨x + (hmax : ℤ), mem_pseudoFrobeniusSet_iff_memInt.mpr ⟨hhmax_not, fun h hh hh0 ↦ ?_⟩, ?_⟩
  · by_contra hnot
    have hmemT : hmax + h ∈ T :=
      ⟨add_mem hhmax_mem hh, by simpa [Nat.cast_add, add_assoc] using hnot⟩
    have := le_csSup hbdd hmemT
    omega
  · rw [add_sub_cancel_left]
    exact memInt_natCast.mpr hhmax_mem

/-! ### 4. Minimal Generator Decomposition, Finset View, and Minimal-Multiplicity Formula -/

/-- Every nonzero `h ∈ S` decomposes as `g + h'` with `g ∈ S.minimalGenerators` and `h' ∈ S`. -/
theorem exists_mem_minimalGenerators_add_mem {S : AddSubmonoid ℕ} {h : ℕ} (hh : h ∈ S)
    (hne : h ≠ 0) : ∃ g ∈ S.minimalGenerators, ∃ h' ∈ S, g + h' = h := by
  rw [← S.closure_minimalGenerators] at hh
  refine AddSubmonoid.closure_induction (fun g hg _ ↦ ⟨g, hg, 0, zero_mem S, add_zero g⟩)
    (fun h0 ↦ absurd rfl h0) ?_ hh hne
  intro a b _ hb iha ihb hab0
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using ihb (by simpa using hab0)
  · obtain ⟨g, hg, a', ha', rfl⟩ := iha ha0
    exact ⟨g, hg, a' + b, add_mem ha' (S.closure_minimalGenerators ▸ hb), (add_assoc g a' b).symm⟩

/-- Testing membership in `S.pseudoFrobeniusSet` reduces to shifts by minimal generators. -/
theorem mem_pseudoFrobeniusSet_iff_minimalGenerators {S : AddSubmonoid ℕ} {x : ℤ} :
    x ∈ S.pseudoFrobeniusSet ↔
      ¬ S.memInt x ∧ ∀ g ∈ S.minimalGenerators, S.memInt (x + (g : ℤ)) := by
  rw [mem_pseudoFrobeniusSet_iff_memInt]
  refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, fun g hg ↦ ?_⟩, fun ⟨hx, hgen⟩ ↦ ⟨hx, ?_⟩⟩
  · have hg' := (isMinimalGenerator_iff S g).mp ((mem_minimalGenerators_iff S).mp hg)
    exact hall g hg'.1 hg'.2.1.ne'
  · intro h hh hh0
    obtain ⟨g, hg, h', hh', rfl⟩ := exists_mem_minimalGenerators_add_mem hh hh0
    have heq : x + ((g + h' : ℕ) : ℤ) = (x + (g : ℤ)) + (h' : ℤ) := by push_cast; ring
    exact heq ▸ memInt_add (hgen g hg) (memInt_natCast.mpr hh')

/-- `Finset` of minimal generators of `S : AddSubmonoid ℕ`. -/
noncomputable def minimalGeneratorsFinset (S : AddSubmonoid ℕ) : Finset ℕ :=
  S.finite_minimalGenerators.toFinset

lemma minimalGeneratorsFinset_def (S : AddSubmonoid ℕ) :
    S.minimalGeneratorsFinset = S.finite_minimalGenerators.toFinset := by rfl

@[simp, grind =]
lemma mem_minimalGeneratorsFinset_iff {S : AddSubmonoid ℕ} {x : ℕ} :
    x ∈ S.minimalGeneratorsFinset ↔ x ∈ S.minimalGenerators := by
  simp [minimalGeneratorsFinset_def]

@[simp]
lemma coe_minimalGeneratorsFinset (S : AddSubmonoid ℕ) :
    (S.minimalGeneratorsFinset : Set ℕ) = S.minimalGenerators := by ext x; simp

private lemma semigroupMaximals_aperySet_of_med {S : AddSubmonoid ℕ} (hne : S ≠ ⊤)
    (hmed : S.IsMaximalEmbeddingDimension) :
    S.semigroupMaximals (S.aperySet S.numericalMultiplicity) =
      S.minimalGenerators \ {S.numericalMultiplicity} := by
  set m := S.numericalMultiplicity
  have hS := hmed.isNumericalSemigroup
  have hm_ge2 := hS.two_le_numericalMultiplicity_of_ne_top hne
  have hm_not : m ∉ S.aperySet m := fun hm_in ↦
    (mem_aperySet_iff.mp hm_in).2 0 S.zero_mem (zero_add m)
  have h0_not : 0 ∉ S.minimalGenerators := zero_notMem_minimalGenerators S
  have hdiff_eq : S.aperySet m \ {0} = S.minimalGenerators \ {m} := by
    rw [hmed.minimalGenerators_eq]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hx0⟩
      refine ⟨Or.inl ⟨hx, hx0⟩, fun hxm ↦ hm_not (hxm ▸ hx)⟩
    · rintro ⟨⟨hx, hx0⟩ | hxm, hne_m⟩
      · exact ⟨hx, hx0⟩
      · exact absurd hxm hne_m
  have hsdiff_ne : (S.minimalGenerators \ {m}).Nonempty := by
    rw [← Set.ncard_pos ((finite_minimalGenerators S).sdiff),
      Set.ncard_sdiff_singleton_of_mem hS.multiplicity_mem_minimalGenerators,
      hmed.ncard_minimalGenerators]
    omega
  ext x
  rw [mem_semigroupMaximals_iff_lt_notMem]
  refine ⟨fun ⟨hx_ap, hmax⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      obtain ⟨y, hy⟩ := hsdiff_ne
      have hy_ap : y ∈ S.aperySet m := ((Set.ext_iff.mp hdiff_eq y).mpr hy).1
      have hy_pos : 0 < y :=
        ((isMinimalGenerator_iff S y).mp ((mem_minimalGenerators_iff S).mp hy.1)).2.1
      have hnot := hmax y hy_ap hy_pos
      rw [Nat.sub_zero] at hnot
      exact hnot hy_ap.1
    exact (Set.ext_iff.mp hdiff_eq x).mp ⟨hx_ap, hx0⟩
  · have hx_ap : x ∈ S.aperySet m := ((Set.ext_iff.mp hdiff_eq x).mpr hx).1
    refine ⟨hx_ap, fun y hy_ap hxy hsub ↦ ?_⟩
    have hy0 : y ≠ 0 := by omega
    have hy_min : y ∈ S.minimalGenerators := ((Set.ext_iff.mp hdiff_eq y).mp ⟨hy_ap, hy0⟩).1
    have hx_pos : 0 < x :=
      ((isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx.1)).2.1
    exact ((isMinimalGenerator_iff S y).mp ((mem_minimalGenerators_iff S).mp hy_min)).2.2
      (y - x) hsub x hx_ap.1 (by omega) hx_pos (by omega)

/-- Pseudo-Frobenius formula for numerical semigroups of minimal multiplicity (maximal embedding
dimension): if `S ≠ ⊤` satisfies `S.IsMaximalEmbeddingDimension`, then
`PF(S) = {a - S.numericalMultiplicity | a ∈ S.minimalGenerators \ {S.numericalMultiplicity}}`. -/
theorem IsMaximalEmbeddingDimension.pseudoFrobeniusSet_eq {S : AddSubmonoid ℕ} (hne : S ≠ ⊤)
    (hmed : S.IsMaximalEmbeddingDimension) :
    S.pseudoFrobeniusSet =
      (fun a : ℕ ↦ (a : ℤ) - (S.numericalMultiplicity : ℤ)) ''
        (S.minimalGenerators \ {S.numericalMultiplicity}) := by
  have hS := hmed.isNumericalSemigroup
  rw [pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet (numericalMultiplicity_mem hS)
    (numericalMultiplicity_pos hS), semigroupMaximals_aperySet_of_med hne hmed]

/-- A proper numerical semigroup of minimal multiplicity has
`S.numericalType = S.numericalMultiplicity - 1`. -/
theorem IsMaximalEmbeddingDimension.ncard_pseudoFrobeniusSet_eq {S : AddSubmonoid ℕ} (hne : S ≠ ⊤)
    (hmed : S.IsMaximalEmbeddingDimension) :
    S.numericalType = S.numericalMultiplicity - 1 := by
  have hS := hmed.isNumericalSemigroup
  rw [numericalType_def, hmed.pseudoFrobeniusSet_eq hne]
  have hinj : Function.Injective (fun a : ℕ ↦ (a : ℤ) - (S.numericalMultiplicity : ℤ)) :=
    fun _ _ hab ↦ Int.ofNat.inj (sub_left_inj.mp hab)
  rw [Set.ncard_image_of_injective _ hinj,
    Set.ncard_sdiff_singleton_of_mem hS.multiplicity_mem_minimalGenerators,
    hmed.ncard_minimalGenerators]

/-- For a proper numerical semigroup `S ≠ ⊤` of minimal multiplicity, the Frobenius number equals
`sSup S.minimalGenerators - S.numericalMultiplicity`. -/
theorem IsMaximalEmbeddingDimension.numericalFrobenius_eq {S : AddSubmonoid ℕ} (hne : S ≠ ⊤)
    (hmed : S.IsMaximalEmbeddingDimension) :
    S.numericalFrobenius =
      ((sSup S.minimalGenerators : ℕ) : ℤ) - (S.numericalMultiplicity : ℤ) := by
  have hS := hmed.isNumericalSemigroup
  have hm2 := hS.two_le_numericalMultiplicity_of_ne_top hne
  have hsdiff_ne : (S.minimalGenerators \ {S.numericalMultiplicity}).Nonempty := by
    rw [← Set.ncard_pos ((finite_minimalGenerators S).sdiff),
      Set.ncard_sdiff_singleton_of_mem hS.multiplicity_mem_minimalGenerators,
      hmed.ncard_minimalGenerators]
    omega
  obtain ⟨a₀, ha₀⟩ := hsdiff_ne
  have hmax_mem : sSup S.minimalGenerators ∈ S.minimalGenerators :=
    Nat.sSup_mem ⟨a₀, ha₀.1⟩ (finite_minimalGenerators S).bddAbove
  have ha₀' := (isMinimalGenerator_iff S a₀).mp ((mem_minimalGenerators_iff S).mp ha₀.1)
  have hm_lt_a₀ : S.numericalMultiplicity < a₀ :=
    lt_of_le_of_ne (numericalMultiplicity_le ha₀'.1 ha₀'.2.1) (Ne.symm ha₀.2)
  have ha₀_le : a₀ ≤ sSup S.minimalGenerators :=
    le_csSup (finite_minimalGenerators S).bddAbove ha₀.1
  have hmem_pf : ((sSup S.minimalGenerators : ℕ) : ℤ) - (S.numericalMultiplicity : ℤ) ∈
      S.pseudoFrobeniusSet := by
    rw [hmed.pseudoFrobeniusSet_eq hne]
    exact ⟨sSup S.minimalGenerators, ⟨hmax_mem, by rw [Set.mem_singleton_iff]; omega⟩, rfl⟩
  refine le_antisymm ?_ (le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hmem_pf)
  have hf_mem := numericalFrobenius_mem_pseudoFrobeniusSet hS
  rw [hmed.pseudoFrobeniusSet_eq hne] at hf_mem
  rcases hf_mem with ⟨a, ha, ha_eq⟩
  dsimp only at ha_eq
  have := le_csSup (finite_minimalGenerators S).bddAbove ha.1
  omega

/-- For a proper numerical semigroup `S ≠ ⊤` of minimal multiplicity, `S.numericalFrobenius - 1`
lies in `PF(S)` if and only if `sSup S.minimalGenerators - 1` is a non-multiplicity minimal
generator. -/
theorem IsMaximalEmbeddingDimension.numericalFrobenius_sub_one_mem_pseudoFrobeniusSet_iff
    {S : AddSubmonoid ℕ} (hne : S ≠ ⊤) (hmed : S.IsMaximalEmbeddingDimension) :
    S.numericalFrobenius - 1 ∈ S.pseudoFrobeniusSet ↔
      sSup S.minimalGenerators - 1 ∈ S.minimalGenerators \ {S.numericalMultiplicity} := by
  have hS := hmed.isNumericalSemigroup
  have hf := hmed.numericalFrobenius_eq hne
  have hf1 := hS.one_le_numericalFrobenius_of_ne_top hne
  have hm_pos := numericalMultiplicity_pos hS
  rw [hf, hmed.pseudoFrobeniusSet_eq hne]
  refine ⟨?_, fun hmem ↦ ⟨sSup S.minimalGenerators - 1, hmem, by dsimp only; omega⟩⟩
  rintro ⟨a, ha, ha_eq⟩
  dsimp only at ha_eq
  have ha_val : a = sSup S.minimalGenerators - 1 := by omega
  rwa [← ha_val]

/-! ### 5. Concrete Evaluations on `⟨2, 3⟩` and `⟨3, 4, 5⟩` -/

/-- The multiplicity of `⟨2, 3⟩` is `2`. -/
theorem numericalMultiplicity_closure_two_three :
    (AddSubmonoid.closure ({2, 3} : Set ℕ)).numericalMultiplicity = 2 := by
  refine le_antisymm
    (numericalMultiplicity_le (AddSubmonoid.subset_closure (by simp)) (by decide)) ?_
  have hpos := numericalMultiplicity_pos isNumericalSemigroup_closure_two_three
  have hmem := (mem_closure_two_three_iff _).mp
    (numericalMultiplicity_mem isNumericalSemigroup_closure_two_three)
  omega

/-- The conductor of `⟨2, 3⟩` is `2`. -/
theorem numericalConductor_closure_two_three :
    (AddSubmonoid.closure ({2, 3} : Set ℕ)).numericalConductor = 2 := by
  simpa using (by decide : Nat.Coprime 2 3).numericalConductor_closure_pair (by decide) (by decide)

/-- The Frobenius number of `⟨2, 3⟩` is `1`. -/
theorem numericalFrobenius_closure_two_three :
    (AddSubmonoid.closure ({2, 3} : Set ℕ)).numericalFrobenius = 1 := by
  simpa using (by decide : Nat.Coprime 2 3).numericalFrobenius_closure_pair (by decide) (by decide)

/-- The minimal generating set of `⟨2, 3⟩` is `{2, 3}`. -/
theorem minimalGenerators_closure_two_three :
    (AddSubmonoid.closure ({2, 3} : Set ℕ)).minimalGenerators = {2, 3} := by
  refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl) ?_
  rintro x (rfl | rfl)
  · rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨AddSubmonoid.subset_closure (by simp), by decide, fun a ha b hb _ _ _ ↦ ?_⟩
    have := (mem_closure_two_three_iff a).mp ha
    have := (mem_closure_two_three_iff b).mp hb
    omega
  · rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨AddSubmonoid.subset_closure (by simp), by decide, fun a ha b hb _ _ _ ↦ ?_⟩
    have := (mem_closure_two_three_iff a).mp ha
    have := (mem_closure_two_three_iff b).mp hb
    omega

/-- The pseudo-Frobenius set of `⟨2, 3⟩` is `{1}`. -/
theorem pseudoFrobeniusSet_closure_two_three :
    (AddSubmonoid.closure ({2, 3} : Set ℕ)).pseudoFrobeniusSet = {1} := by
  have hne : AddSubmonoid.closure ({2, 3} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have := (mem_closure_two_three_iff 1).mp (htop ▸ trivial : 1 ∈ _)
    omega
  have hmed : (AddSubmonoid.closure ({2, 3} : Set ℕ)).IsMaximalEmbeddingDimension := by
    rw [isMaximalEmbeddingDimension_iff]
    exact ⟨isNumericalSemigroup_closure_two_three, by
      rw [minimalGenerators_closure_two_three, numericalMultiplicity_closure_two_three]; simp⟩
  rw [hmed.pseudoFrobeniusSet_eq hne, minimalGenerators_closure_two_three,
    numericalMultiplicity_closure_two_three]
  ext x
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ⟨3, ⟨Or.inr rfl, by decide⟩, by omega⟩⟩
  rintro ⟨a, ⟨rfl | rfl, hne2⟩, rfl⟩
  · exact absurd rfl hne2
  · norm_num

/-- The multiplicity of `⟨3, 4, 5⟩` is `3`. -/
theorem numericalMultiplicity_closure_three_four_five :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).numericalMultiplicity = 3 := by
  refine le_antisymm
    (numericalMultiplicity_le (AddSubmonoid.subset_closure (by simp)) (by decide)) ?_
  have hpos := numericalMultiplicity_pos isNumericalSemigroup_closure_three_four_five
  have hmem := (mem_closure_three_four_five_iff _).mp
    (numericalMultiplicity_mem isNumericalSemigroup_closure_three_four_five)
  omega

/-- The Frobenius number of `⟨3, 4, 5⟩` is `2`. -/
theorem numericalFrobenius_closure_three_four_five :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).numericalFrobenius = 2 := by
  have h1 := numericalFrobenius_add_one (AddSubmonoid.closure ({3, 4, 5} : Set ℕ))
  rw [numericalConductor_closure_three_four_five] at h1
  omega

/-- The minimal generating set of `⟨3, 4, 5⟩` is `{3, 4, 5}`. -/
theorem minimalGenerators_closure_three_four_five :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).minimalGenerators = {3, 4, 5} := by
  refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl) ?_
  rintro x (rfl | rfl | rfl) <;>
    · rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
      refine ⟨AddSubmonoid.subset_closure (by simp), by decide, fun a ha b hb _ _ _ ↦ ?_⟩
      have := (mem_closure_three_four_five_iff a).mp ha
      have := (mem_closure_three_four_five_iff b).mp hb
      omega

/-- The pseudo-Frobenius set of `⟨3, 4, 5⟩` is `{1, 2}`. -/
theorem pseudoFrobeniusSet_closure_three_four_five :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).pseudoFrobeniusSet = {1, 2} := by
  have hne : AddSubmonoid.closure ({3, 4, 5} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have := (mem_closure_three_four_five_iff 1).mp (htop ▸ trivial : 1 ∈ _)
    omega
  rw [isMaximalEmbeddingDimension_closure_three_four_five.pseudoFrobeniusSet_eq hne,
    minimalGenerators_closure_three_four_five, numericalMultiplicity_closure_three_four_five]
  ext x
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ⟨rfl | rfl | rfl, hne3⟩, rfl⟩
    · exact absurd rfl hne3
    · left; norm_num
    · right; norm_num
  · rintro (rfl | rfl)
    · exact ⟨4, ⟨Or.inr (Or.inl rfl), by decide⟩, by norm_num⟩
    · exact ⟨5, ⟨Or.inr (Or.inr rfl), by decide⟩, by norm_num⟩

end AddSubmonoid
