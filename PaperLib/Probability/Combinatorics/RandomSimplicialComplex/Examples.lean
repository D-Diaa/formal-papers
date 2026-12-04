module

public import PaperLib.Probability.Combinatorics.RandomSimplicialComplex.SubcomplexDensity
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Probability.Combinatorics.RandomSimplicialComplex.Containment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Ear Attachments, Closed `2`-Complex Density Bounds, Finite Obstruction Families, and Ridge Tails

This module formalizes balanced-vs.-unbalanced combinatorics and global phase-transition
applications for Linial–Meshulam random simplicial complexes:

1. **Single-vertex ear attachment (`faceCount_sup_simplex_ear`,
   `not_isBalancedComplex_sup_simplex_ear`)**: attaching a single new `d`-simplex `simplex τ`
   (`τ.card = d + 1`, `τ ∉ S'`) along a single new vertex increases both `f_0` and `f_d` by `1`;
   whenever `densityRatio d S' < 1`, this yields
   `minSubcomplexDensity d (S' ⊔ simplex τ) < densityRatio d (S' ⊔ simplex τ)` and produces an
   explicit strictly `d`-unbalanced complex.
2. **Closed pure `2`-complexes of Euler characteristic at most `2`
   (`two_mul_faceCount_one_le_three_mul_faceCount_two`,
   `densityRatio_two_le_half_add_eulerChar_div`,
   `densityRatio_two_le_one_of_eulerChar_le_two`,
   `densityRatio_two_le_three_quarters_of_eulerChar_le_one`)**: double-counting edge-triangle
   incidences proves `2 * f_1(S) ≤ 3 * f_2(S)` and
   `densityRatio 2 S ≤ 1 / 2 + eulerChar S / f_2(S)` (yielding `≤ 1` when `eulerChar S ≤ 2` and
   `f_2(S) ≥ 4`, and `≤ 3 / 4 < 1` when `eulerChar S ≤ 1` and `f_2(S) ≥ 4`).
3. **Finite obstruction families (`maxMinSubcomplexDensity`,
   `tendsto_measureReal_exists_embedsInto_zero_of_isLittleO`,
   `tendsto_measureReal_exists_embedsInto_one_of_isLittleO`)**: sharp two-sided containment
   threshold `n ^ (-max_{i ∈ L} minSubcomplexDensity d (S i))` for avoiding or encountering any
   member of a nonempty finite family of template complexes.
4. **Maximum codimension-one ridge-degree tail bound
   (`measureReal_exists_ridgeDegree_ge_le`,
   `tendsto_measureReal_forall_ridgeDegree_lt_one_of_isLittleO`)**: Markov upper bound
   `n ^ (d + r) * p ^ r / (1 - p * n)` for the probability of a `(d - 1)`-face of ridge degree at
   least `r`, and its `o(n ^ (-1 - d / r))` asymptotic `1`-statement.

## Main declarations

All declarations below live in `PaperLib.AbstractSimplicialComplex.LinialMeshulam`:

- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.faceCount_sup_simplex_ear`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.not_isBalancedComplex_sup_simplex_ear`:
  ear-attachment criterion for strictly `d`-unbalanced complexes.
- `two_mul_faceCount_one_le_three_mul_faceCount_two`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.densityRatio_two_le_half_add_eulerChar_div`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.densityRatio_two_le_one_of_eulerChar_le_two`,
  `densityRatio_two_le_three_quarters_of_eulerChar_le_one`:
  closed `2`-complex Euler-characteristic density bounds.
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.maxMinSubcomplexDensity`,
  `tendsto_measureReal_exists_embedsInto_zero_of_isLittleO`,
  `tendsto_measureReal_exists_embedsInto_one_of_isLittleO`:
  containment threshold for finite obstruction families.
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.measureReal_exists_ridgeDegree_ge_le`,
  `tendsto_measureReal_forall_ridgeDegree_lt_one_of_isLittleO`:
  maximum codimension-one ridge-degree tail bound and asymptotic `1`-statement.

## References

* N. Linial and R. Meshulam, *Homological connectivity of random 2-complexes*, Combinatorica
  26 (2006), 475–487.
* E. Babson, C. Hoffman, and M. Kahle, *The fundamental group of random 2-complexes*,
  J. Amer. Math. Soc. 24 (2011), 1–28.
* A. Costa and M. Farber, *Large random simplicial complexes, I*,
  J. Topol. Anal. 8 (2016), 399–429.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped PaperLib.AbstractSimplicialComplex.LinialMeshulam
open scoped Asymptotics ENNReal Finset ProbabilityTheory

namespace PaperLib.AbstractSimplicialComplex.LinialMeshulam

/-! ### 1. Ear attachments and closed `2`-complex density bounds -/

section EarAndClosedTwoComplex

variable {α : Type*}

/-- **Single-vertex ear attachment face counts**: if `S'` has finitely many faces,
`τ.card = d + 1`, `τ ∉ S'`, and `{v ∈ τ | ({v} : Finset α) ∉ S'}.ncard = 1` (one new vertex),
then `S' ⊔ simplex τ` has `f_0 = f_0(S') + 1` and `f_d = f_d(S') + 1`. -/
theorem faceCount_sup_simplex_ear {d : ℕ} {S' : PreAbstractSimplicialComplex α}
    (hS' : S'.faces.Finite) {τ : Finset α} (hτ_card : τ.card = d + 1) (hτ_not : τ ∉ S')
    (hnew : ({v : α | v ∈ τ ∧ ({v} : Finset α) ∉ S'}).ncard = 1) :
    (S' ⊔ PreAbstractSimplicialComplex.simplex τ).faceCount 0 = S'.faceCount 0 + 1 ∧
      (S' ⊔ PreAbstractSimplicialComplex.simplex τ).faceCount d = S'.faceCount d + 1 := by
  classical
  constructor
  · rw [← ncard_activeVertices_eq_faceCount_zero, ← ncard_activeVertices_eq_faceCount_zero]
    let V' : Set α := {v : α | ({v} : Finset α) ∈ S'}
    let N : Set α := {v : α | v ∈ τ ∧ ({v} : Finset α) ∉ S'}
    have hV'_fin : V'.Finite :=
      hS'.preimage (f := fun v : α ↦ ({v} : Finset α)) Finset.singleton_injective.injOn
    have hN_fin : N.Finite := τ.finite_toSet.subset fun _ h ↦ h.1
    have hdisj : Disjoint V' N := Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hv₂.2 hv₁
    have hunion : {v : α | ({v} : Finset α) ∈ S' ⊔ PreAbstractSimplicialComplex.simplex τ} =
        V' ∪ N := by
      ext v
      simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_sup,
        PreAbstractSimplicialComplex.mem_simplex, Finset.singleton_nonempty, true_and,
        Finset.singleton_subset_iff, Set.mem_union, V', N]
      tauto
    rw [hunion, Set.ncard_union_eq hdisj hV'_fin hN_fin, hnew]
  · rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    let Fd' : Set (Finset α) := {σ : Finset α | σ ∈ S' ∧ σ.card = d + 1}
    have hFd'_fin : Fd'.Finite := hS'.subset fun _ h ↦ h.1
    have hnotMem : τ ∉ Fd' := fun h ↦ hτ_not h.1
    have heq : {σ : Finset α |
        σ ∈ S' ⊔ PreAbstractSimplicialComplex.simplex τ ∧ σ.card = d + 1} =
        insert τ Fd' := by
      ext σ
      simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_sup,
        PreAbstractSimplicialComplex.mem_simplex, Set.mem_insert_iff, Fd']
      constructor
      · rintro ⟨hmem | ⟨_, hsub⟩, hc⟩
        · exact Or.inr ⟨hmem, hc⟩
        · exact Or.inl (Finset.eq_of_subset_of_card_le hsub (by omega))
      · rintro (rfl | ⟨hmem, hc⟩)
        · exact ⟨Or.inr ⟨Finset.card_pos.mp (by omega), Finset.Subset.rfl⟩, hτ_card⟩
        · exact ⟨Or.inl hmem, hc⟩
    rw [heq, Set.ncard_insert_of_notMem hnotMem hFd'_fin]

/-- **Ear-attachment unbalancedness criterion**: if `S'` is finite with `0 < S'.faceCount d` and
`densityRatio d S' < 1`, and `simplex τ` (`τ.card = d + 1`, `τ ∉ S'`) attaches along a single new
vertex, then `minSubcomplexDensity d (S' ⊔ simplex τ) < densityRatio d (S' ⊔ simplex τ)` and
`S' ⊔ simplex τ` is strictly `d`-unbalanced. -/
theorem not_isBalancedComplex_sup_simplex_ear {d : ℕ}
    {S' : PreAbstractSimplicialComplex α} (hS' : S'.faces.Finite) (hpos' : 0 < S'.faceCount d)
    (hmu' : densityRatio d S' < 1) {τ : Finset α} (hτ_card : τ.card = d + 1) (hτ_not : τ ∉ S')
    (hnew : ({v : α | v ∈ τ ∧ ({v} : Finset α) ∉ S'}).ncard = 1) :
    minSubcomplexDensity d (S' ⊔ PreAbstractSimplicialComplex.simplex τ) <
        densityRatio d (S' ⊔ PreAbstractSimplicialComplex.simplex τ) ∧
      ¬ IsBalancedComplex d (S' ⊔ PreAbstractSimplicialComplex.simplex τ) := by
  let S := S' ⊔ PreAbstractSimplicialComplex.simplex τ
  have hτ_fin : (PreAbstractSimplicialComplex.simplex τ).faces.Finite := by
    classical
    exact τ.powerset.finite_toSet.subset fun σ hσ ↦
      Finset.mem_powerset.mpr (PreAbstractSimplicialComplex.mem_simplex.mp hσ).2
  have hS_fin : S.faces.Finite := hS'.union hτ_fin
  obtain ⟨hf0, hfd⟩ := faceCount_sup_simplex_ear hS' hτ_card hτ_not hnew
  have hle : minSubcomplexDensity d S ≤ densityRatio d S' :=
    minSubcomplexDensity_le_densityRatio le_sup_left hS_fin hpos'
  have hlt : densityRatio d S' < densityRatio d S := by
    rw [densityRatio_def, densityRatio_def, hf0, hfd]
    rw [densityRatio_def] at hmu'
    have hf'_pos : (0 : ℚ) < (S'.faceCount d : ℚ) := by exact_mod_cast hpos'
    have hv_lt_f : (S'.faceCount 0 : ℚ) < (S'.faceCount d : ℚ) := (div_lt_one hf'_pos).mp hmu'
    push_cast
    rw [div_lt_div_iff₀ hf'_pos (by linarith)]
    nlinarith
  have hstrict : minSubcomplexDensity d S < densityRatio d S := hle.trans_lt hlt
  exact ⟨hstrict, by rw [isBalancedComplex_iff]; exact hstrict.ne⟩

/-- **Double-counting incidence inequality for `2`-complexes**: if `S` has finitely many faces and
every edge `e ∈ S` (`e.card = 2`) lies in at least `2` triangles (`ridgeDegree 2 S e ≥ 2`), then
`2 * S.faceCount 1 ≤ 3 * S.faceCount 2`. -/
theorem two_mul_faceCount_one_le_three_mul_faceCount_two {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite)
    (hridge : ∀ e ∈ S, e.card = 2 → 2 ≤ ridgeDegree 2 S e) :
    2 * S.faceCount 1 ≤ 3 * S.faceCount 2 := by
  classical
  let E : Finset (Finset α) := hS.toFinset.filter (fun e ↦ e.card = 2)
  let F2 : Finset (Finset α) := hS.toFinset.filter (fun σ ↦ σ.card = 3)
  have hE_card : #E = S.faceCount 1 :=
    (PreAbstractSimplicialComplex.faceCount_eq_card_filter hS 1).symm
  have hF2_card : #F2 = S.faceCount 2 :=
    (PreAbstractSimplicialComplex.faceCount_eq_card_filter hS 2).symm
  have hdeg_eq : ∀ e ∈ E, ridgeDegree 2 S e = #(F2.filter fun σ ↦ e ⊆ σ) := by
    intro e _
    rw [ridgeDegree_def]
    have heq : {σ : Finset α | σ ∈ S ∧ σ.card = 3 ∧ e ⊆ σ} =
        ((F2.filter fun σ ↦ e ⊆ σ) : Set (Finset α)) := by
      ext σ
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, F2,
        Set.Finite.mem_toFinset]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [heq, Set.ncard_coe_finset]
  have hlow : 2 * #E ≤ ∑ e ∈ E, #(F2.filter fun σ ↦ e ⊆ σ) := by
    have hle : ∑ _e ∈ E, 2 ≤ ∑ e ∈ E, #(F2.filter fun σ ↦ e ⊆ σ) := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      obtain ⟨heS, hec⟩ := Finset.mem_filter.mp he
      rw [← hdeg_eq e he]
      exact hridge e (hS.mem_toFinset.mp heS) hec
    simpa [mul_comm] using hle
  have hswap : (∑ e ∈ E, #(F2.filter fun σ ↦ e ⊆ σ)) =
      ∑ σ ∈ F2, #(E.filter fun e ↦ e ⊆ σ) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hhigh : (∑ σ ∈ F2, #(E.filter fun e ↦ e ⊆ σ)) = 3 * #F2 := by
    have hterm : ∀ σ ∈ F2, #(E.filter fun e ↦ e ⊆ σ) = 3 := by
      intro σ hσ
      obtain ⟨hσS_fin, hσc⟩ := Finset.mem_filter.mp hσ
      have hσS : σ ∈ S := hS.mem_toFinset.mp hσS_fin
      have heq_p : E.filter (fun e ↦ e ⊆ σ) = σ.powersetCard 2 := by
        ext e
        simp only [Finset.mem_filter, E, Set.Finite.mem_toFinset, Finset.mem_powersetCard]
        refine ⟨fun ⟨⟨_, hc⟩, hsub⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ?_⟩
        have hne : e.Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨⟨(S.isRelLowerSet_faces hσS).2 hsub hne, hc⟩, hsub⟩
      rw [heq_p, Finset.card_powersetCard, hσc]
      decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Euler-characteristic density bound for closed pure `2`-complexes**: if `S` is finite with
face cardinalities at most `3`, `0 < S.faceCount 2`, and `ridgeDegree 2 S e ≥ 2` for every edge
`e ∈ S`, then `densityRatio 2 S ≤ 1 / 2 + (S.eulerChar : ℚ) / (S.faceCount 2 : ℚ)`. -/
theorem densityRatio_two_le_half_add_eulerChar_div {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) (hcard : ∀ σ ∈ S, σ.card ≤ 3) (hpos : 0 < S.faceCount 2)
    (hridge : ∀ e ∈ S, e.card = 2 → 2 ≤ ridgeDegree 2 S e) :
    densityRatio 2 S ≤ 1 / 2 + (S.eulerChar : ℚ) / (S.faceCount 2 : ℚ) := by
  have heuler := PreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount hS hcard
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at heuler
  have heuler_q : (S.eulerChar : ℚ) =
      (S.faceCount 0 : ℚ) - (S.faceCount 1 : ℚ) + (S.faceCount 2 : ℚ) := by
    have hz : S.eulerChar = (S.faceCount 0 : ℤ) - (S.faceCount 1 : ℤ) + (S.faceCount 2 : ℤ) := by
      omega
    exact_mod_cast hz
  have hinc : 2 * (S.faceCount 1 : ℚ) ≤ 3 * (S.faceCount 2 : ℚ) := by
    exact_mod_cast two_mul_faceCount_one_le_three_mul_faceCount_two hS hridge
  have hf2_pos : (0 : ℚ) < (S.faceCount 2 : ℚ) := by exact_mod_cast hpos
  have hnum : (S.faceCount 0 : ℚ) ≤ (1 / 2) * (S.faceCount 2 : ℚ) + (S.eulerChar : ℚ) := by
    linarith
  calc densityRatio 2 S
      = (S.faceCount 0 : ℚ) / (S.faceCount 2 : ℚ) := densityRatio_def 2 S
    _ ≤ ((1 / 2) * (S.faceCount 2 : ℚ) + (S.eulerChar : ℚ)) / (S.faceCount 2 : ℚ) :=
        div_le_div_of_nonneg_right hnum hf2_pos.le
    _ = 1 / 2 + (S.eulerChar : ℚ) / (S.faceCount 2 : ℚ) := by
        field_simp [hf2_pos.ne']

/-- When `S` is a finite `2`-complex with `4 ≤ S.faceCount 2`, `ridgeDegree 2 S e ≥ 2` on every
edge, and `S.eulerChar ≤ 2`, `densityRatio 2 S ≤ 1`. -/
theorem densityRatio_two_le_one_of_eulerChar_le_two {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) (hcard : ∀ σ ∈ S, σ.card ≤ 3) (hf2 : 4 ≤ S.faceCount 2)
    (hridge : ∀ e ∈ S, e.card = 2 → 2 ≤ ridgeDegree 2 S e) (hchi : S.eulerChar ≤ 2) :
    densityRatio 2 S ≤ 1 := by
  have h1 := densityRatio_two_le_half_add_eulerChar_div hS hcard (by omega) hridge
  have hf2_q : (4 : ℚ) ≤ (S.faceCount 2 : ℚ) := by exact_mod_cast hf2
  have hchi_q : (S.eulerChar : ℚ) ≤ 2 := by exact_mod_cast hchi
  have hdiv : (S.eulerChar : ℚ) / (S.faceCount 2 : ℚ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- When `S` is a finite `2`-complex with `4 ≤ S.faceCount 2`, `ridgeDegree 2 S e ≥ 2` on every
edge, and `S.eulerChar ≤ 1`, `densityRatio 2 S ≤ 3 / 4`. -/
theorem densityRatio_two_le_three_quarters_of_eulerChar_le_one {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) (hcard : ∀ σ ∈ S, σ.card ≤ 3) (hf2 : 4 ≤ S.faceCount 2)
    (hridge : ∀ e ∈ S, e.card = 2 → 2 ≤ ridgeDegree 2 S e) (hchi : S.eulerChar ≤ 1) :
    densityRatio 2 S ≤ 3 / 4 := by
  have h1 := densityRatio_two_le_half_add_eulerChar_div hS hcard (by omega) hridge
  have hf2_q : (4 : ℚ) ≤ (S.faceCount 2 : ℚ) := by exact_mod_cast hf2
  have hchi_q : (S.eulerChar : ℚ) ≤ 1 := by exact_mod_cast hchi
  have hdiv : (S.eulerChar : ℚ) / (S.faceCount 2 : ℚ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

end EarAndClosedTwoComplex

/-! ### 2. Finite obstruction families and maximum ridge-degree tail bounds -/

section FiniteFamiliesAndRidgeTail

/-- Maximum minimum-subcomplex density `max_{i ∈ L} minSubcomplexDensity d (S i)` over a nonempty
finite index set `L`. -/
noncomputable def maxMinSubcomplexDensity {ι α : Type*} (d : ℕ) (L : Finset ι)
    (hL : L.Nonempty) (S : ι → PreAbstractSimplicialComplex α) : ℚ :=
  (L.image fun i ↦ minSubcomplexDensity d (S i)).max' (hL.image _)

/-- Definitional unfolding of `maxMinSubcomplexDensity`. -/
theorem maxMinSubcomplexDensity_def {ι α : Type*} (d : ℕ) (L : Finset ι)
    (hL : L.Nonempty) (S : ι → PreAbstractSimplicialComplex α) :
    maxMinSubcomplexDensity d L hL S =
      (L.image fun i ↦ minSubcomplexDensity d (S i)).max' (hL.image _) := by rfl

private lemma filter_tendsto_finset_sum_zero' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha0 : Filter.Tendsto (f a) Filter.atTop (nhds 0) := hf a (Finset.mem_insert_self a t)
    have ht0 : Filter.Tendsto (fun n ↦ ∑ i ∈ t, f i n) Filter.atTop (nhds 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := ha0.add ht0
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ (Finset.sum_insert ha).symm

/-- **Finite obstruction family `0`-statement**: if `p_n = o(n ^ (-maxMinSubcomplexDensity))`, then
the probability that `Y ∼ G(Δ_n^{(d)}, p_n)` contains *some* `S i` (`i ∈ L`) tends to `0`. -/
theorem tendsto_measureReal_exists_embedsInto_zero_of_isLittleO {ι α : Type*} {d : ℕ} (hd : 1 ≤ d)
    {L : Finset ι} (hL : L.Nonempty) {S : ι → PreAbstractSimplicialComplex α}
    (hS : ∀ i ∈ L, (S i).faces.Finite)
    (hcard : ∀ i ∈ L, ∀ σ ∈ S i, σ.card ≤ d + 1)
    (hpos : ∀ i ∈ L, 0 < (S i).faceCount d)
    {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(maxMinSubcomplexDensity d L hL S : ℝ)))) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linialMeshulamMeasure (Fin n) d (p n)).real
          {Y : AbstractSimplicialComplex (Fin n) |
            ∃ i ∈ L, EmbedsInto (S i) Y.toPreAbstractSimplicialComplex})
      Filter.atTop (nhds 0) := by
  have hi_zero : ∀ i ∈ L, Filter.Tendsto
      (fun n : ℕ ↦ (linialMeshulamMeasure (Fin n) d (p n)).real
        {Y : AbstractSimplicialComplex (Fin n) |
          EmbedsInto (S i) Y.toPreAbstractSimplicialComplex})
      Filter.atTop (nhds 0) := by
    intro i hi
    have hle_max : minSubcomplexDensity d (S i) ≤ maxMinSubcomplexDensity d L hL S := by
      rw [maxMinSubcomplexDensity_def]
      exact Finset.le_max' (L.image fun j ↦ minSubcomplexDensity d (S j)) _
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hbigO : (fun n : ℕ ↦ (n : ℝ) ^ (-(maxMinSubcomplexDensity d L hL S : ℝ))) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(minSubcomplexDensity d (S i) : ℝ))) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos _).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos _).le]
      exact Real.rpow_le_rpow_of_exponent_le hn_one (neg_le_neg (by exact_mod_cast hle_max))
    exact tendsto_measureReal_embedsInto_zero_of_isLittleO hd (hS i hi) (hcard i hi) (hpos i hi)
      (hp.trans_isBigO hbigO)
  have hsum_zero := filter_tendsto_finset_sum_zero' L hi_zero
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_zero
  have heq : {Y : AbstractSimplicialComplex (Fin n) |
      ∃ i ∈ L, EmbedsInto (S i) Y.toPreAbstractSimplicialComplex} =
      ⋃ i ∈ L, {Y : AbstractSimplicialComplex (Fin n) |
        EmbedsInto (S i) Y.toPreAbstractSimplicialComplex} := by
    ext Y; simp
  rw [heq]
  exact measureReal_biUnion_finset_le _ _

/-- **Finite obstruction family `1`-statement**: if `n ^ (-maxMinSubcomplexDensity) = o(p_n)`, then
the probability that `Y ∼ G(Δ_n^{(d)}, p_n)` contains *some* `S i` (`i ∈ L`) tends to `1`. -/
theorem tendsto_measureReal_exists_embedsInto_one_of_isLittleO {ι α : Type*} {d : ℕ} (hd : 1 ≤ d)
    {L : Finset ι} (hL : L.Nonempty) {S : ι → PreAbstractSimplicialComplex α}
    (hS : ∀ i ∈ L, (S i).faces.Finite)
    (hcard : ∀ i ∈ L, ∀ σ ∈ S i, σ.card ≤ d + 1)
    (hpos : ∀ i ∈ L, 0 < (S i).faceCount d)
    {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(maxMinSubcomplexDensity d L hL S : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ))) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linialMeshulamMeasure (Fin n) d (p n)).real
          {Y : AbstractSimplicialComplex (Fin n) |
            ∃ i ∈ L, EmbedsInto (S i) Y.toPreAbstractSimplicialComplex})
      Filter.atTop (nhds 1) := by
  have hmem := Finset.max'_mem (L.image fun i ↦ minSubcomplexDensity d (S i)) (hL.image _)
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp hmem
  have hp₀ : (fun n : ℕ ↦ (n : ℝ) ^ (-(minSubcomplexDensity d (S i₀) : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)) := by
    rwa [hi₀_eq, ← maxMinSubcomplexDensity_def]
  have h1 := tendsto_measureReal_embedsInto_one_of_isLittleO hd (hS i₀ hi₀) (hcard i₀ hi₀)
    (hpos i₀ hi₀) hp₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  exact measureReal_mono (fun _ hY ↦ ⟨i₀, hi₀, hY⟩) (measure_ne_top _ _)

private lemma choose_le_pow (m k : ℕ) : m.choose k ≤ m ^ k := by
  calc m.choose k
      ≤ m.descFactorial k := Nat.choose_le_descFactorial m k
    _ ≤ m ^ k := Nat.descFactorial_le_pow m k

/-- **Maximum codimension-one ridge-degree tail bound**: for `1 ≤ d` and `(p : ℝ) * (n : ℝ) < 1`,
the probability under `linialMeshulamMeasure (Fin n) d p` that some `(d - 1)`-face `τ ∈ Y` has
`ridgeDegree d Y τ ≥ r` is at most `(n : ℝ) ^ (d + r) * (p : ℝ) ^ r / (1 - (p : ℝ) * (n : ℝ))`. -/
theorem measureReal_exists_ridgeDegree_ge_le {d r n : ℕ} (hd : 1 ≤ d)
    (p : unitInterval) (hpn : (p : ℝ) * (n : ℝ) < 1) :
    (linialMeshulamMeasure (Fin n) d p).real
      {Y : AbstractSimplicialComplex (Fin n) |
        ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ} ≤
      (n : ℝ) ^ (d + r) * (p : ℝ) ^ r / (1 - (p : ℝ) * (n : ℝ)) := by
  classical
  let μ := linialMeshulamMeasure (Fin n) d p
  let ks : Finset ℕ := Finset.Icc r (n - d)
  let W : AbstractSimplicialComplex (Fin n) → ℝ :=
    fun Y ↦ ∑ k ∈ ks, (ridgeDegreeCount d k Y.toPreAbstractSimplicialComplex : ℝ)
  have hridge_ub : ∀ (Y : AbstractSimplicialComplex (Fin n)) (τ : Finset (Fin n)),
      τ.card = d → ridgeDegree d Y.toPreAbstractSimplicialComplex τ ≤ n - d := by
    intro Y τ hτ
    let A : Finset (Finset (Fin n)) := (Finset.univ \ τ).image (fun v ↦ insert v τ)
    have hA_card : #A = n - d := by
      have hinj : Set.InjOn (fun v : Fin n ↦ insert v τ) ↑(Finset.univ \ τ) := by
        intro u hu w _ heq
        have huτ : u ∉ τ := (Finset.mem_sdiff.mp hu).2
        have heq' : insert u τ = insert w τ := heq
        have hmem : u ∈ insert w τ := heq' ▸ Finset.mem_insert_self u τ
        rcases Finset.mem_insert.mp hmem with rfl | hmemτ
        · rfl
        · exact False.elim (huτ hmemτ)
      rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (Finset.subset_univ τ),
        Finset.card_univ, Fintype.card_fin, hτ]
    rw [ridgeDegree_def, ← hA_card, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun σ ⟨_, hc, hsub⟩ ↦ ?_) A.finite_toSet
    have hcard_sdiff : (σ \ τ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hc, hτ]; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hvmem : v ∈ σ \ τ := hv ▸ Finset.mem_singleton_self v
    obtain ⟨_, hvτ⟩ := Finset.mem_sdiff.mp hvmem
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvτ⟩, ?_⟩)
    have hunion : σ \ τ ∪ τ = σ := Finset.sdiff_union_of_subset hsub
    rw [hv, Finset.singleton_union] at hunion
    exact hunion
  have hev_le_W : ∀ Y : AbstractSimplicialComplex (Fin n),
      (∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ) →
        1 ≤ W Y := by
    rintro Y ⟨τ, hτY, hτc, hτr⟩
    set k₀ := ridgeDegree d Y.toPreAbstractSimplicialComplex τ
    have hk₀_mem : k₀ ∈ ks := Finset.mem_Icc.mpr ⟨hτr, hridge_ub Y τ hτc⟩
    have hpos_count : 1 ≤ ridgeDegreeCount d k₀ Y.toPreAbstractSimplicialComplex := by
      rw [ridgeDegreeCount_def]
      have hfin : {ρ : Finset (Fin n) | ρ ∈ Y.toPreAbstractSimplicialComplex ∧ ρ.card = d ∧
          ridgeDegree d Y.toPreAbstractSimplicialComplex ρ = k₀}.Finite := Set.toFinite _
      exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨τ, hτY, hτc, rfl⟩)
    have h1 : (1 : ℝ) ≤ (ridgeDegreeCount d k₀ Y.toPreAbstractSimplicialComplex : ℝ) := by
      exact_mod_cast hpos_count
    have h2 : (ridgeDegreeCount d k₀ Y.toPreAbstractSimplicialComplex : ℝ) ≤ W Y :=
      Finset.single_le_sum
        (f := fun k ↦ (ridgeDegreeCount d k Y.toPreAbstractSimplicialComplex : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hk₀_mem
    exact h1.trans h2
  have hmarkov : μ.real {Y : AbstractSimplicialComplex (Fin n) |
      ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ} ≤
      ∫ Y, W Y ∂μ := by
    have hsub : {Y : AbstractSimplicialComplex (Fin n) |
        ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ} ⊆
        {Y : AbstractSimplicialComplex (Fin n) | 1 ≤ W Y} := fun Y hY ↦ hev_le_W Y hY
    have hW_nn : 0 ≤ W := fun Y ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hW_int : Integrable W μ := Integrable.of_finite
    calc μ.real {Y | ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ}
        ≤ μ.real {Y | 1 ≤ W Y} := measureReal_mono hsub (measure_ne_top _ _)
      _ = 1 * μ.real {Y | 1 ≤ W Y} := (one_mul _).symm
      _ ≤ ∫ Y, W Y ∂μ := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hW_nn)
          hW_int 1
  -- Evaluate `∫ Y, W Y ∂μ` as sum of `integral_ridgeDegreeCount`:
  have hint_sum : ∫ Y, W Y ∂μ =
      ∑ k ∈ ks, ((n.choose d : ℝ) * ((n - d).choose k : ℝ) *
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - d - k)) := by
    have hrec : ∀ s : Finset ℕ,
        ∫ Y, (∑ k ∈ s, (ridgeDegreeCount d k Y.toPreAbstractSimplicialComplex : ℝ)) ∂μ =
          ∑ k ∈ s, ∫ Y, (ridgeDegreeCount d k Y.toPreAbstractSimplicialComplex : ℝ) ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
    rw [hrec ks]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [Fintype.card_fin] using integral_ridgeDegreeCount (V := Fin n) (k := k) hd p
  -- Bound each term by `n ^ d * ((p : ℝ) * n) ^ k` and sum geometric series!
  let q : ℝ := (p : ℝ) * (n : ℝ)
  have hq0 : 0 ≤ q := mul_nonneg p.2.1 (Nat.cast_nonneg n)
  have hterm_le : ∀ k ∈ ks,
      (n.choose d : ℝ) * ((n - d).choose k : ℝ) *
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - d - k) ≤ (n : ℝ) ^ d * q ^ k := by
    intro k _
    have hc1 : (n.choose d : ℝ) ≤ (n : ℝ) ^ d := by exact_mod_cast choose_le_pow n d
    have hc2 : ((n - d).choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have hsub_le : (n - d).choose k ≤ n ^ k :=
        (choose_le_pow (n - d) k).trans (Nat.pow_le_pow_left (Nat.sub_le n d) k)
      exact_mod_cast hsub_le
    have h1mp_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have h1mp_le : (1 - (p : ℝ)) ^ (n - d - k) ≤ 1 :=
      pow_le_one₀ h1mp_nn (by linarith [p.2.1])
    calc (n.choose d : ℝ) * ((n - d).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - d - k)
        ≤ (n.choose d : ℝ) * ((n - d).choose k : ℝ) * (p : ℝ) ^ k * 1 :=
          mul_le_mul_of_nonneg_left h1mp_le
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg p.2.1 k))
      _ = (n.choose d : ℝ) * (((n - d).choose k : ℝ) * (p : ℝ) ^ k) := by ring
      _ ≤ (n : ℝ) ^ d * ((n : ℝ) ^ k * (p : ℝ) ^ k) :=
          mul_le_mul hc1 (mul_le_mul_of_nonneg_right hc2 (pow_nonneg p.2.1 k))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 k))
            (pow_nonneg (Nat.cast_nonneg n) d)
      _ = (n : ℝ) ^ d * q ^ k := by rw [← mul_pow, mul_comm (n : ℝ) (p : ℝ)]
  -- Bound `∑ k ∈ ks, q ^ k ≤ q ^ r / (1 - q)`:
  have hgeom : ∑ k ∈ ks, q ^ k ≤ q ^ r / (1 - q) := by
    by_cases hle_rn : r ≤ n - d
    · let m := n - d - r + 1
      have hks_eq : ks = (Finset.range m).image (fun j ↦ r + j) := by
        ext k
        simp only [ks, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        refine ⟨fun ⟨_hrk, _hkn⟩ ↦ ⟨k - r, by omega, by omega⟩, ?_⟩
        rintro ⟨j, hj, rfl⟩
        exact ⟨by omega, by omega⟩
      have hinj_add : Function.Injective (fun j : ℕ ↦ r + j) := fun a b h ↦ by
        dsimp only at h; omega
      rw [hks_eq, Finset.sum_image (fun a _ b _ h ↦ hinj_add h)]
      have hfactor : (∑ j ∈ Finset.range m, q ^ (r + j)) =
          q ^ r * ∑ j ∈ Finset.range m, q ^ j := by
        simp_rw [pow_add]
        rw [← Finset.mul_sum]
      rw [hfactor, geom_sum_eq hpn.ne]
      have h1mq_pos : 0 < 1 - q := sub_pos.mpr hpn
      have hqm_nn : 0 ≤ q ^ m := pow_nonneg hq0 m
      have hsub_le : (q ^ m - 1) / (q - 1) ≤ 1 / (1 - q) := by
        have heq_neg : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
          rw [div_eq_div_iff (sub_neg.mpr hpn).ne h1mq_pos.ne']
          ring
        rw [heq_neg]
        exact div_le_div_of_nonneg_right (by linarith) h1mq_pos.le
      calc q ^ r * ((q ^ m - 1) / (q - 1))
          ≤ q ^ r * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hsub_le (pow_nonneg hq0 r)
        _ = q ^ r / (1 - q) := mul_one_div _ _
    · have hks_empty : ks = ∅ := Finset.Icc_eq_empty hle_rn
      rw [hks_empty, Finset.sum_empty]
      exact div_nonneg (pow_nonneg hq0 r) (sub_pos.mpr hpn).le
  calc μ.real {Y | ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ}
      ≤ ∫ Y, W Y ∂μ := hmarkov
    _ = ∑ k ∈ ks, ((n.choose d : ℝ) * ((n - d).choose k : ℝ) *
          (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - d - k)) := hint_sum
    _ ≤ ∑ k ∈ ks, ((n : ℝ) ^ d * q ^ k) := Finset.sum_le_sum hterm_le
    _ = (n : ℝ) ^ d * ∑ k ∈ ks, q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ) ^ d * (q ^ r / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (pow_nonneg (Nat.cast_nonneg n) d)
    _ = (n : ℝ) ^ (d + r) * (p : ℝ) ^ r / (1 - (p : ℝ) * (n : ℝ)) := by
        dsimp only [q]
        rw [mul_pow, pow_add]
        ring

/-- **Asymptotic maximum ridge-degree `1`-statement**: for `1 ≤ d` and `1 ≤ r`, if
`p_n = o(n ^ (-1 - (d : ℝ) / (r : ℝ)))`, then with probability tending to `1` every `(d - 1)`-face
of `Y ∼ G(Δ_n^{(d)}, p_n)` has `ridgeDegree d Y τ < r`. -/
theorem tendsto_measureReal_forall_ridgeDegree_lt_one_of_isLittleO {d r : ℕ} (hd : 1 ≤ d)
    (hr : 1 ≤ r) {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ)))) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linialMeshulamMeasure (Fin n) d (p n)).real
          {Y : AbstractSimplicialComplex (Fin n) |
            ∀ τ ∈ Y, τ.card = d → ridgeDegree d Y.toPreAbstractSimplicialComplex τ < r})
      Filter.atTop (nhds 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdr_pos : (0 : ℝ) < (d : ℝ) / (r : ℝ) := div_pos (by exact_mod_cast hd) hr_pos
  have hratio_zero : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ)))
      Filter.atTop (nhds 0) := hp.tendsto_div_nhds_zero
  -- Show `(p n : ℝ) * n → 0`:
  have hpn_zero : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      mul_nonneg (p n).2.1 (Nat.cast_nonneg n)) ?_ hratio_zero
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hexp_le : -1 - (d : ℝ) / (r : ℝ) ≤ -1 := by linarith
    have hrpow_le : (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_one hexp_le
    have hrpow_pos : 0 < (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.rpow_neg_one] at hrpow_le
    calc (p n : ℝ) * (n : ℝ)
        = (p n : ℝ) / (n : ℝ)⁻¹ := (div_inv_eq_mul _ _).symm
      _ ≤ (p n : ℝ) / (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ)) :=
          div_le_div_of_nonneg_left (p n).2.1 hrpow_pos hrpow_le
  have hev_pn_half : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) * (n : ℝ) ≤ 1 / 2 :=
    (hpn_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  -- Show `2 * ((p n / n ^ (-1 - d / r)) ^ r) → 0`:
  have hub_zero : Filter.Tendsto
      (fun n : ℕ ↦ 2 * ((p n : ℝ) / (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ))) ^ r)
      Filter.atTop (nhds 0) := by
    have hpow := hratio_zero.pow r
    rw [zero_pow (by omega : r ≠ 0)] at hpow
    simpa using hpow.const_mul 2
  have hcompl_zero : Filter.Tendsto
      (fun n : ℕ ↦
        1 - (linialMeshulamMeasure (Fin n) d (p n)).real
          {Y : AbstractSimplicialComplex (Fin n) |
            ∀ τ ∈ Y, τ.card = d → ridgeDegree d Y.toPreAbstractSimplicialComplex τ < r})
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sub_nonneg.mpr measureReal_le_one)
      ?_ hub_zero
    filter_upwards [hev_pn_half, Filter.eventually_ge_atTop 1] with n hpn_half hn1
    let μn := linialMeshulamMeasure (Fin n) d (p n)
    have hcompl_eq : {Y : AbstractSimplicialComplex (Fin n) |
        ∀ τ ∈ Y, τ.card = d → ridgeDegree d Y.toPreAbstractSimplicialComplex τ < r}ᶜ =
        {Y : AbstractSimplicialComplex (Fin n) |
          ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ} := by
      ext Y; simp [not_lt]
    have hprob_compl : 1 - μn.real {Y : AbstractSimplicialComplex (Fin n) |
        ∀ τ ∈ Y, τ.card = d → ridgeDegree d Y.toPreAbstractSimplicialComplex τ < r} =
        μn.real {Y : AbstractSimplicialComplex (Fin n) |
          ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ} := by
      rw [← hcompl_eq, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    rw [hprob_compl]
    have htail := measureReal_exists_ridgeDegree_ge_le (r := r) (n := n) hd (p n) (by linarith)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have halg : (n : ℝ) ^ (d + r) * (p n : ℝ) ^ r =
        ((p n : ℝ) / (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ))) ^ r := by
      have hexp : (-1 - (d : ℝ) / (r : ℝ)) * (r : ℝ) = -((d + r : ℕ) : ℝ) := by
        push_cast
        field_simp [hr_pos.ne']
        ring
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) r, ← Real.rpow_mul hn_pos.le,
        hexp, Real.rpow_neg hn_pos.le, Real.rpow_natCast, div_inv_eq_mul, mul_comm]
    have hden_ge : (1 : ℝ) / 2 ≤ 1 - (p n : ℝ) * (n : ℝ) := by linarith
    calc μn.real {Y | ∃ τ ∈ Y, τ.card = d ∧ r ≤ ridgeDegree d Y.toPreAbstractSimplicialComplex τ}
        ≤ (n : ℝ) ^ (d + r) * (p n : ℝ) ^ r / (1 - (p n : ℝ) * (n : ℝ)) := htail
      _ ≤ (n : ℝ) ^ (d + r) * (p n : ℝ) ^ r / (1 / 2) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg hn_pos.le _) (pow_nonneg (p n).2.1 r))
            (by norm_num) hden_ge
      _ = 2 * ((n : ℝ) ^ (d + r) * (p n : ℝ) ^ r) := by ring
      _ = 2 * ((p n : ℝ) / (n : ℝ) ^ (-1 - (d : ℝ) / (r : ℝ))) ^ r := by rw [halg]
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (1 - (linialMeshulamMeasure (Fin n) d (p n)).real
        {Y : AbstractSimplicialComplex (Fin n) |
          ∀ τ ∈ Y, τ.card = d → ridgeDegree d Y.toPreAbstractSimplicialComplex τ < r}))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hcompl_zero
  simpa using hlim

end FiniteFamiliesAndRidgeTail

end PaperLib.AbstractSimplicialComplex.LinialMeshulam
