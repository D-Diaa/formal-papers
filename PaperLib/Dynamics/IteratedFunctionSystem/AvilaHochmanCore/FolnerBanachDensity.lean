module

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import PaperLib.Dynamics.Ergodic.KroneckerSigmaAlgebra.KhintchineRecurrence

import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.Distributions.Uniform

/-!
# Integer Interval Følner Sequences, Banach Density, and Khintchine Return Times

Explicit half-open integer interval Følner sequences, comparison between one-dimensional interval
upper Banach density and abelian Følner upper Banach density on $\mathbb{Z}$, strict positivity of
Banach density for additively syndetic sets and Khintchine return-time sets, and non-degenerate
witnesses, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.AvilaHochmanCore.folnerIcoInt`: standard half-open integer Følner sequence
  $\Phi_N = [0, N + 1) \cap \mathbb{Z}$.

## Main results

- `PaperLib.Dynamics.AvilaHochmanCore.isFolnerSeq_folnerIcoInt`,
  `PaperLib.Dynamics.AvilaHochmanCore.folnerRelDensity_folnerIcoInt_eq`,
  `PaperLib.Dynamics.AvilaHochmanCore.isFolnerSeq_translate_add`,
  `PaperLib.Dynamics.AvilaHochmanCore.folnerIcoInt_image_add`,
  `PaperLib.Dynamics.AvilaHochmanCore.folnerRelDensity_folnerIcoInt_translate_eq`.
- `PaperLib.Dynamics.AvilaHochmanCore.upperBanachDensityInt_le_upperBanachDensity`,
  `PaperLib.Dynamics.AvilaHochmanCore.upperBanachDensityInt_pos_of_isAddSyndeticSet`,
  `PaperLib.Dynamics.AvilaHochmanCore.upperBanachDensity_pos_of_isAddSyndeticSet`.
- `PaperLib.Dynamics.AvilaHochmanCore.khintchineReturnTimesStrict_upperBanachDensity_pos`,
  `PaperLib.Dynamics.AvilaHochmanCore.khintchineReturnTimes_upperBanachDensity_pos`,
  `PaperLib.Dynamics.AvilaHochmanCore.upperBanachDensity_even_int`.

## References

- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton Univ. Press, 1981.
- V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*,
  Ergodic Theory Dynam. Systems **16** (1996), no. 5, 963–974.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace PaperLib.Dynamics.AvilaHochmanCore

section IntegerFolnerDensity

/-- The standard half-open integer Følner sequence $\Phi_N = [0, N + 1) \cap \mathbb{Z}$. -/
def folnerIcoInt (N : ℕ) : Finset ℤ :=
  Finset.Ico 0 ((N : ℤ) + 1)

/-- Definitional unfolding of `PaperLib.Dynamics.AvilaHochmanCore.folnerIcoInt`. -/
theorem folnerIcoInt_def (N : ℕ) :
    folnerIcoInt N = Finset.Ico 0 ((N : ℤ) + 1) := by rfl

/-- Membership characterization for `PaperLib.Dynamics.AvilaHochmanCore.folnerIcoInt`. -/
@[grind =]
theorem mem_folnerIcoInt_iff {N : ℕ} {x : ℤ} :
    x ∈ folnerIcoInt N ↔ 0 ≤ x ∧ x < (N : ℤ) + 1 := by
  rw [folnerIcoInt_def, Finset.mem_Ico]

/-- Every term `folnerIcoInt N` is nonempty (containing $0$). -/
theorem folnerIcoInt_nonempty (N : ℕ) : (folnerIcoInt N).Nonempty :=
  ⟨0, mem_folnerIcoInt_iff.mpr ⟨le_rfl, by omega⟩⟩

/-- Cardinality of `folnerIcoInt N` equals $N + 1$. -/
@[simp, grind =]
theorem folnerIcoInt_card (N : ℕ) : (folnerIcoInt N).card = N + 1 := by
  rw [folnerIcoInt_def, Int.card_Ico]; omega

/-- The standard interval sequence `folnerIcoInt` is a Følner sequence in $\mathbb{Z}$. -/
theorem isFolnerSeq_folnerIcoInt : AddCommGroup.IsFolnerSeq folnerIcoInt := by
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
  refine ⟨folnerIcoInt_nonempty, fun g ↦ ?_⟩
  let k : ℕ := g.natAbs
  have hgk : -(k : ℤ) ≤ g ∧ g ≤ (k : ℤ) := abs_le.mp (le_of_eq (Int.abs_eq_natAbs g))
  have hlow : ∀ᶠ N : ℕ in atTop, 1 - (2 * (k : ℝ)) / ((N : ℝ) + 1) ≤
      ((folnerIcoInt N ∩ (folnerIcoInt N).image (g + ·)).card : ℝ) /
        ((folnerIcoInt N).card : ℝ) := by
    refine (eventually_ge_atTop (2 * k)).mono fun N hN ↦ ?_
    let S : Finset ℤ := Finset.Ico (k : ℤ) ((N : ℤ) + 1 - (k : ℤ))
    have hsub : S ⊆ folnerIcoInt N ∩ (folnerIcoInt N).image (g + ·) := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_inter.mpr ⟨mem_folnerIcoInt_iff.mpr ⟨by omega, by omega⟩,
        Finset.mem_image.mpr ⟨x - g, mem_folnerIcoInt_iff.mpr ⟨by omega, by omega⟩, by ring⟩⟩
    have hcard_S : S.card = N + 1 - 2 * k := by dsimp only [S]; rw [Int.card_Ico]; omega
    have hpos : (0 : ℝ) < ((folnerIcoInt N).card : ℝ) := by rw [folnerIcoInt_card]; positivity
    have hdiv_le : ((N + 1 - 2 * k : ℕ) : ℝ) / ((folnerIcoInt N).card : ℝ) ≤
        ((folnerIcoInt N ∩ (folnerIcoInt N).image (g + ·)).card : ℝ) /
          ((folnerIcoInt N).card : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_S ▸ Finset.card_le_card hsub) hpos.le
    refine le_trans ?_ hdiv_le
    rw [folnerIcoInt_card, Nat.cast_sub (by omega : 2 * k ≤ N + 1)]; push_cast
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring_nf; rfl
  have hup : ∀ᶠ N : ℕ in atTop, ((folnerIcoInt N ∩ (folnerIcoInt N).image (g + ·)).card : ℝ) /
      ((folnerIcoInt N).card : ℝ) ≤ (1 : ℝ) :=
    Eventually.of_forall fun N ↦ by
      rw [div_le_one (by rw [folnerIcoInt_card]; positivity)]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hlim : Tendsto (fun N : ℕ ↦ 1 - (2 * (k : ℝ)) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow hup

/-- Relative density of $S \subseteq \mathbb{Z}$ inside `folnerIcoInt N` equals
`Dynamics.intIntervalCount S 0 (N + 1) / (N + 1)`. -/
theorem folnerRelDensity_folnerIcoInt_eq (N : ℕ) (S : Set ℤ) :
    AddCommGroup.folnerRelDensity (folnerIcoInt N) S =
      (Dynamics.intIntervalCount S 0 (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  classical
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div, folnerIcoInt_card,
    Dynamics.intIntervalCount_def, folnerIcoInt_def,
    show (0 : ℤ) + ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by push_cast; ring]

/-- Translating each term of a Følner sequence in an additive commutative group preserves the Følner
property. -/
theorem isFolnerSeq_translate_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) (a : ℕ → G) :
    AddCommGroup.IsFolnerSeq (fun N ↦ (Φ N).image (· + a N)) :=
  hΦ.image_add_right a

/-- Shifting `folnerIcoInt N` by `a : ℤ` yields the half-open interval `[a, a + N + 1)`. -/
theorem folnerIcoInt_image_add (N : ℕ) (a : ℤ) :
    (folnerIcoInt N).image (· + a) = Finset.Ico a (a + ((N + 1 : ℕ) : ℤ)) := by
  ext x; simp only [Finset.mem_image, mem_folnerIcoInt_iff, Finset.mem_Ico]
  exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ by omega,
    fun ⟨hx0, hx1⟩ ↦ ⟨x - a, ⟨by omega, by omega⟩, sub_add_cancel x a⟩⟩

/-- Relative density of $S \subseteq \mathbb{Z}$ in a translated interval `folnerIcoInt N + a`
equals `Dynamics.intIntervalCount S a (N + 1) / (N + 1)`. -/
theorem folnerRelDensity_folnerIcoInt_translate_eq (N : ℕ) (a : ℤ) (S : Set ℤ) :
    AddCommGroup.folnerRelDensity ((folnerIcoInt N).image (· + a)) S =
      (Dynamics.intIntervalCount S a (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  classical
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div, folnerIcoInt_image_add,
    Dynamics.intIntervalCount_def, Int.card_Ico]
  congr 2; omega

/-- One-dimensional interval upper Banach density on $\mathbb{Z}$ is bounded above by abelian
Følner upper Banach density on $\mathbb{Z}$. -/
theorem upperBanachDensityInt_le_upperBanachDensity (S : Set ℤ) :
    Dynamics.upperBanachDensityInt S ≤ AddCommGroup.upperBanachDensity S := by
  choose a ha using fun N : ℕ ↦ Dynamics.exists_intIntervalCount_eq_maxIntIntervalCount S (N + 1)
  let Φ : ℕ → Finset ℤ := fun N ↦ (folnerIcoInt N).image (· + a N)
  have hΦ := isFolnerSeq_translate_add isFolnerSeq_folnerIcoInt a
  have hrel (N : ℕ) : AddCommGroup.folnerRelDensity (Φ N) S =
      (Dynamics.maxIntIntervalCount S (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [Φ]; rw [folnerRelDensity_folnerIcoInt_translate_eq, ha N]
  have hlim : Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) S) atTop
      (𝓝 (Dynamics.upperBanachDensityInt S)) := by
    simp_rw [hrel]
    exact (Dynamics.tendsto_maxIntIntervalCount_div S).comp (tendsto_add_atTop_nat 1)
  rw [← AddCommGroup.folnerUpperDensity_eq_of_tendsto hlim]
  exact AddCommGroup.folnerUpperDensity_le_upperBanachDensity hΦ S

/-- Every additively syndetic subset of $\mathbb{Z}$ has strictly positive interval upper Banach
density. -/
theorem upperBanachDensityInt_pos_of_isAddSyndeticSet {S : Set ℤ} (hS : S.IsAddSyndeticSet) :
    0 < Dynamics.upperBanachDensityInt S := by
  classical
  rw [Set.isAddSyndeticSet_iff] at hS
  obtain ⟨F, hF⟩ := hS
  have hF_ne : F.Nonempty := by obtain ⟨t, ht, _⟩ := hF 0; exact ⟨t, ht⟩
  let M : ℕ := F.sup' hF_ne Int.natAbs; let L : ℕ := 2 * M + 1
  have hL_pos : 0 < L := by positivity
  have hblock (a : ℤ) : 1 ≤ Dynamics.intIntervalCount S a L := by
    obtain ⟨t, ht, hts⟩ := hF (a + (M : ℤ))
    have ht_abs : t.natAbs ≤ M := Finset.le_sup' Int.natAbs ht
    rw [Dynamics.intIntervalCount_def]
    exact Finset.card_pos.mpr ⟨t + (a + (M : ℤ)),
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hts⟩⟩
  have hmul (k : ℕ) : ∀ a : ℤ, k ≤ Dynamics.intIntervalCount S a (k * L) := by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro a; rw [Nat.succ_mul, Dynamics.intIntervalCount_add]
      exact Nat.add_le_add (ih a) (hblock (a + ((k * L : ℕ) : ℤ)))
  have hlow : ∀ᶠ n : ℕ in atTop, 1 / (2 * (L : ℝ)) ≤
      (Dynamics.maxIntIntervalCount S n : ℝ) / (n : ℝ) := by
    refine (eventually_ge_atTop L).mono fun n hn ↦ ?_
    let k : ℕ := n / L
    have hk_pos : 1 ≤ k := Nat.div_pos hn hL_pos
    have hkl_le : k * L ≤ n := Nat.div_mul_le_self n L
    have hdiv : n = L * k + n % L := (Nat.div_add_mod n L).symm
    have hmod : n % L < L := Nat.mod_lt n hL_pos
    have hcnt : k ≤ Dynamics.maxIntIntervalCount S n := by
      have hadd := Dynamics.intIntervalCount_add S 0 (k * L) (n - k * L)
      rw [Nat.add_sub_of_le hkl_le] at hadd
      exact le_trans (le_trans (hmul k 0) (by omega))
        (Dynamics.intIntervalCount_le_maxIntIntervalCount S 0 n)
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hL_pos hn)
    have hle1 : 1 / (2 * (L : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnR, one_mul]
      exact_mod_cast (by nlinarith : n ≤ k * (2 * L))
    exact hle1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcnt) hnR.le)
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * (L : ℝ)))
    (ge_of_tendsto (Dynamics.tendsto_maxIntIntervalCount_div S) hlow)

/-- Every additively syndetic subset of $\mathbb{Z}$ has positive abelian Banach density. -/
theorem upperBanachDensity_pos_of_isAddSyndeticSet {S : Set ℤ} (hS : S.IsAddSyndeticSet) :
    0 < AddCommGroup.upperBanachDensity S :=
  lt_of_lt_of_le (upperBanachDensityInt_pos_of_isAddSyndeticSet hS)
    (upperBanachDensityInt_le_upperBanachDensity S)

/-- For a probability-preserving `T : X ≃ᵐ X`, measurable `A ⊆ X`, and `ε > 0`,
`khintchineReturnTimesStrict T μ A ε` has strictly positive abelian Følner upper Banach density. -/
theorem khintchineReturnTimesStrict_upperBanachDensity_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    0 < AddCommGroup.upperBanachDensity (MeasureTheory.khintchineReturnTimesStrict T μ A ε) :=
  upperBanachDensity_pos_of_isAddSyndeticSet (MeasureTheory.khintchine_recurrence hT hA hε).1

/-- For a probability-preserving `T : X ≃ᵐ X`, measurable `A ⊆ X`, and `ε > 0`,
`khintchineReturnTimes T μ A ε` has strictly positive abelian Følner upper Banach density. -/
theorem khintchineReturnTimes_upperBanachDensity_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    0 < AddCommGroup.upperBanachDensity (MeasureTheory.khintchineReturnTimes T μ A ε) :=
  upperBanachDensity_pos_of_isAddSyndeticSet (MeasureTheory.khintchine_recurrence hT hA hε).2

end IntegerFolnerDensity

section Witnesses

/-- The even integers have abelian Følner upper Banach density $1/2$. -/
theorem upperBanachDensity_even_int : AddCommGroup.upperBanachDensity {n : ℤ | Even n} = 1 / 2 := by
  let φ : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2); let H : AddSubgroup ℤ := φ.ker
  have hcoset : (0 + ·) '' (H : Set ℤ) = {n : ℤ | Even n} := by
    ext n; simp [H, φ, AddMonoidHom.mem_ker, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  have hidx : H.index = 2 := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective φ ZMod.intCast_surjective).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have : H.FiniteIndex := ⟨by rw [hidx]; norm_num⟩
  rw [← hcoset, AddCommGroup.upperBanachDensity_coset H 0, hidx]; norm_num

/-- **Combined integer Følner and Khintchine density witness:** exhibits `folnerIcoInt` as a
Følner sequence in $\mathbb{Z}$, proves $0 < \overline{d}_{\mathrm{int}}(2\mathbb{Z}) \le
d^*(2\mathbb{Z}) = 1/2$, and on $\mathbb{Z}/2\mathbb{Z}$ with uniform probability measure
`μ = Measure.uniformOfFinset Finset.univ`, shift `T x = x + 1`, and `A = {0}`, shows that
`khintchineReturnTimesStrict T μ A (1 / 4)` has strictly positive abelian Følner upper Banach
density. -/
example :
    AddCommGroup.IsFolnerSeq folnerIcoInt ∧
      0 < Dynamics.upperBanachDensityInt {n : ℤ | Even n} ∧
      Dynamics.upperBanachDensityInt {n : ℤ | Even n} ≤
        AddCommGroup.upperBanachDensity {n : ℤ | Even n} ∧
      AddCommGroup.upperBanachDensity {n : ℤ | Even n} = 1 / 2 ∧
      ∃ (μ : Measure (ZMod 2)) (T : ZMod 2 ≃ᵐ ZMod 2) (A : Set (ZMod 2)),
        μ = Measure.uniformOfFinset Finset.univ ∧ (∀ x : ZMod 2, T x = x + 1) ∧ A = {0} ∧
          Nontrivial (ZMod 2) ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
          MeasurableSet A ∧ μ.real A = 1 / 2 ∧
          0 < AddCommGroup.upperBanachDensity
            (MeasureTheory.khintchineReturnTimesStrict T μ A (1 / 4)) := by
  classical
  have hev_syn : ({n : ℤ | Even n} : Set ℤ).IsAddSyndeticSet := by
    rw [Set.isAddSyndeticSet_iff]; refine ⟨{0, 1}, fun s ↦ ?_⟩
    rcases Int.even_or_odd s with hs | ⟨k, hk⟩
    · exact ⟨0, by simp, by simpa using hs⟩
    · exact ⟨1, by simp, ⟨k + 1, by omega⟩⟩
  let μ : Measure (ZMod 2) := Measure.uniformOfFinset Finset.univ
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  let T : ZMod 2 ≃ᵐ ZMod 2 :=
    { toFun := (· + 1)
      invFun := (· - 1)
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      measurable_toFun := measurable_id.add_const 1
      measurable_invFun := measurable_id.sub_const 1 }
  have hT : MeasurePreserving T μ μ := ⟨T.measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply T.measurable hs]
    dsimp only [μ]
    rw [Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
    have hcard : ((Finset.univ : Finset (ZMod 2)).filter (· ∈ T ⁻¹' s)).card =
        ((Finset.univ : Finset (ZMod 2)).filter (· ∈ s)).card :=
      Finset.card_bij (fun x _ ↦ T x)
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ T.injective h)
        (fun y hy ↦ ⟨T.symm y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, T.apply_symm_apply y⟩)
    rw [hcard]⟩
  let A : Set (ZMod 2) := {0}
  have hAm : MeasurableSet A := measurableSet_singleton 0
  have hμA : μ.real A = 1 / 2 := by
    rw [measureReal_def, show A = {0} from rfl,
      show μ = Measure.uniformOfFinset Finset.univ from rfl,
      Measure.uniformOfFinset_apply_singleton]
    simp
  exact ⟨isFolnerSeq_folnerIcoInt, upperBanachDensityInt_pos_of_isAddSyndeticSet hev_syn,
    upperBanachDensityInt_le_upperBanachDensity _, upperBanachDensity_even_int,
    μ, T, A, rfl, fun _ ↦ rfl, rfl, inferInstance, hprob, hT, hAm, hμA,
    @khintchineReturnTimesStrict_upperBanachDensity_pos _ _ μ hprob T hT A hAm (1 / 4)
      (by norm_num)⟩

end Witnesses

end PaperLib.Dynamics.AvilaHochmanCore
