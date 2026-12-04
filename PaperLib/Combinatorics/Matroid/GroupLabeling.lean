module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.GroupTheory.Index

/-!
# Group-Labeled Matroids and the Schrijver–Seymour Conjecture

For a finite matroid `M` on ground set `M.E` and a labeling `ℓ : α → G` taking values in an
abelian group `G`, each base `B` of `M` has total group weight `∑ᶠ e ∈ B, ℓ e`, and the *base
label set* `M.baseLabelSet ℓ` collects all group elements realized as total weights of bases of `M`.

When `G = ZMod p` for a prime `p`, Schrijver and Seymour (1990) proved via contraction induction
and the Cauchy–Davenport theorem that `|(M.baseLabelSet ℓ)|` is at least
`min(p, ∑_{g ∈ ZMod p} r(E_g) - r(E) + 1)`, where `E_g = M.colorFiber ℓ g` is the `g`-color class
inside `M.E`. For general finite abelian groups `G`, proper nontrivial subgroups obstruct the naive
bound, and Schrijver and Seymour conjectured the sharp stabilizer-quotient lower bound controlled
by `H = setAddStabilizer (M.baseLabelSet ℓ)`:
`|(M.baseLabelSet ℓ)| ≥ |H| · min((∑_{Q ∈ G / H} r(E(Q)) - r(E) + 1), |G / H|)`.
DeVos, Goddyn, and Mohar (2009) established this conjecture when `G` has order `p q` or is cyclic
of prime-power order `ℤ / p^n ℤ`; the general finite abelian case remains open.

## Main declarations

* `Matroid.baseLabelSet`, `Matroid.baseLabelSet_def`, `Matroid.mem_baseLabelSet_iff`,
  `Matroid.isBase_mem_baseLabelSet`, `Matroid.baseLabelSet_nonempty`,
  `Matroid.baseLabelSet_finite`: set of base label sums `∑ᶠ e ∈ B, ℓ e` and finiteness/nonemptiness.
* `Matroid.colorPreimage`, `Matroid.colorFiber`, `Matroid.rk_biUnion_le_sum_rk`,
  `Matroid.rk_ground_le_sum_rk_colorFiber`: color preimages and fibers in `M.E`, together with
  finite submodularity of subset rank across color classes.
* `Matroid.schrijver_seymour_zmod_prime`, `Matroid.schrijver_seymour_zmod_prime_nat`:
  unconditional proof under standard Lean axioms of the Schrijver–Seymour theorem over `ZMod p`
  for prime `p`.
* `Matroid.setAddStabilizer`, `Matroid.mem_setAddStabilizer_iff`,
  `Matroid.eq_univ_of_setAddStabilizer_eq_top`, `Matroid.natCard_mul_natCard_quotient`,
  `Matroid.natCard_quotient_eq_div`, `Matroid.natCard_quotient_eq_ediv`: additive set stabilizer
  subgroup `{g : G | g +ᵥ S = S}` and Lagrange quotient-cardinality identities.
* `Matroid.SchrijverSeymourConjectureOn`, `Matroid.SchrijverSeymourConjecture`,
  `Matroid.schrijverSeymourConjectureOn_zmod_prime`,
  `Matroid.schrijverSeymourConjectureOn_of_setAddStabilizer_eq_top`,
  `Matroid.schrijverSeymourConjectureOn_of_rank_eq_zero`,
  `Matroid.Iso.schrijverSeymourConjectureOn_iff`: open conjecture `Prop` definitions, invariance
  under matroid isomorphisms, and unconditional cases under standard Lean axioms.
* `Matroid.unif_one_two_zmod_three_baseLabelSet_ncard`,
  `Matroid.unif_one_two_zmod_three_witness`,
  `Matroid.unif_two_four_zmod_four_sharpness`: equality witness on `Matroid.unif 1 2` over
  `ZMod 3` and composite-order stabilizer sharpness witness on `Matroid.unif 2 4` over `ZMod 4`.

## References

* A. Schrijver and P. D. Seymour, "Spanning trees of different weights," in *Polyhedral
  Combinatorics*, DIMACS Series in Discrete Mathematics and Theoretical Computer Science, vol. 1,
  American Mathematical Society, Providence, RI, 1990, pp. 281–288.
* M. DeVos, L. Goddyn, and B. Mohar, "A generalization of Kneser's addition theorem," *Advances in
  Mathematics* 220 (2009), 1531–1548.
-/

@[expose] public section

open Set Function
open scoped Pointwise

universe u

namespace Matroid

/-! ### 1. Base Label Sets, Color Preimages, Color Fibers, and Rank Submodularity -/

section BaseLabelSet

variable {α β G : Type*}

/-- The set of total group labels of bases of `M` under `ℓ : α → G`, where each base `B` of `M`
is assigned the finite sum `∑ᶠ e ∈ B, ℓ e` (Schrijver and Seymour, 1990). -/
noncomputable def baseLabelSet [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) : Set G :=
  {g : G | ∃ B, M.IsBase B ∧ (∑ᶠ e ∈ B, ℓ e) = g}

/-- Unfolded definition of `Matroid.baseLabelSet`. -/
lemma baseLabelSet_def [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) :
    M.baseLabelSet ℓ = {g : G | ∃ B, M.IsBase B ∧ (∑ᶠ e ∈ B, ℓ e) = g} := rfl

/-- Membership in `M.baseLabelSet ℓ` holds iff `g` is the label sum of some base of `M`. -/
@[simp, grind =]
lemma mem_baseLabelSet_iff [AddCommMonoid G] {M : Matroid α} {ℓ : α → G} {g : G} :
    g ∈ M.baseLabelSet ℓ ↔ ∃ B, M.IsBase B ∧ (∑ᶠ e ∈ B, ℓ e) = g := Iff.rfl

/-- For every base `B` of `M`, its label sum `∑ᶠ e ∈ B, ℓ e` belongs to `M.baseLabelSet ℓ`. -/
lemma isBase_mem_baseLabelSet [AddCommMonoid G] {M : Matroid α} {B : Set α} (hB : M.IsBase B)
    (ℓ : α → G) : (∑ᶠ e ∈ B, ℓ e) ∈ M.baseLabelSet ℓ :=
  ⟨B, hB, rfl⟩

/-- Every matroid has at least one base, so `M.baseLabelSet ℓ` is always nonempty. -/
lemma baseLabelSet_nonempty [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) :
    (M.baseLabelSet ℓ).Nonempty :=
  let ⟨B, hB⟩ := M.exists_isBase
  ⟨∑ᶠ e ∈ B, ℓ e, B, hB, rfl⟩

/-- For a finite matroid `M`, `M.baseLabelSet ℓ` is finite because `{B | M.IsBase B} ⊆ 𝒫 M.E`. -/
lemma baseLabelSet_finite [AddCommMonoid G] (M : Matroid α) [M.Finite] (ℓ : α → G) :
    (M.baseLabelSet ℓ).Finite := by
  have hpow : {B : Set α | M.IsBase B}.Finite :=
    M.ground_finite.powerset.subset fun _ hB ↦ hB.subset_ground
  exact (hpow.image fun B ↦ ∑ᶠ e ∈ B, ℓ e).subset fun _ ⟨B, hB, hg⟩ ↦ ⟨B, hB, hg⟩

/-- Preimage inside the ground set `M.E` of a label subset `S : Set G` under `ℓ : α → G`. -/
def colorPreimage (M : Matroid α) (ℓ : α → G) (S : Set G) : Set α :=
  {e ∈ M.E | ℓ e ∈ S}

/-- Unfolded definition of `Matroid.colorPreimage`. -/
lemma colorPreimage_def (M : Matroid α) (ℓ : α → G) (S : Set G) :
    M.colorPreimage ℓ S = {e ∈ M.E | ℓ e ∈ S} := rfl

/-- Membership in `M.colorPreimage ℓ S` tests membership in `M.E` and `ℓ e ∈ S`. -/
@[simp, grind =]
lemma mem_colorPreimage_iff {M : Matroid α} {ℓ : α → G} {S : Set G} {e : α} :
    e ∈ M.colorPreimage ℓ S ↔ e ∈ M.E ∧ ℓ e ∈ S := Iff.rfl

/-- Every color preimage is contained in the matroid ground set `M.E`. -/
lemma colorPreimage_subset_ground (M : Matroid α) (ℓ : α → G) (S : Set G) :
    M.colorPreimage ℓ S ⊆ M.E :=
  fun _ h ↦ h.1

/-- The preimage of the empty label set is empty. -/
@[simp]
lemma colorPreimage_empty (M : Matroid α) (ℓ : α → G) :
    M.colorPreimage ℓ ∅ = ∅ := by
  ext; simp

/-- The preimage of `Set.univ` is the entire ground set `M.E`. -/
@[simp]
lemma colorPreimage_univ (M : Matroid α) (ℓ : α → G) :
    M.colorPreimage ℓ Set.univ = M.E := by
  ext; simp

/-- The `g`-color class (fiber) inside the matroid ground set `M.E` under `ℓ : α → G`. -/
def colorFiber (M : Matroid α) (ℓ : α → G) (g : G) : Set α :=
  {e ∈ M.E | ℓ e = g}

/-- Unfolded definition of `Matroid.colorFiber`. -/
lemma colorFiber_def (M : Matroid α) (ℓ : α → G) (g : G) :
    M.colorFiber ℓ g = {e ∈ M.E | ℓ e = g} := rfl

/-- Membership in `M.colorFiber ℓ g` tests membership in `M.E` and `ℓ e = g`. -/
@[simp, grind =]
lemma mem_colorFiber_iff {M : Matroid α} {ℓ : α → G} {g : G} {e : α} :
    e ∈ M.colorFiber ℓ g ↔ e ∈ M.E ∧ ℓ e = g := Iff.rfl

/-- Every color fiber is contained in the matroid ground set `M.E`. -/
lemma colorFiber_subset_ground (M : Matroid α) (ℓ : α → G) (g : G) :
    M.colorFiber ℓ g ⊆ M.E :=
  fun _ h ↦ h.1

/-- Singleton color preimages coincide with color fibers. -/
@[simp]
lemma colorPreimage_singleton (M : Matroid α) (ℓ : α → G) (g : G) :
    M.colorPreimage ℓ {g} = M.colorFiber ℓ g := by
  ext; simp

/-- Finite submodularity of `M.rk` over any `Finset`-indexed union of subsets in a finite-rank
matroid. -/
lemma rk_biUnion_le_sum_rk {ι : Type*} (M : Matroid α) [RankFinite M] (s : Finset ι)
    (f : ι → Set α) :
    M.rk (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, M.rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hsub := M.rk_submod (f a) (⋃ i ∈ s, f i)
    omega

/-- In any finite-rank matroid `M` labeled by a finite type `G`, the ambient rank `M.rk M.E` is at
most the sum of the ranks of all color fibers `M.colorFiber ℓ g`. -/
theorem rk_ground_le_sum_rk_colorFiber (M : Matroid α) [RankFinite M] [Fintype G] (ℓ : α → G) :
    M.rk M.E ≤ ∑ g : G, M.rk (M.colorFiber ℓ g) := by
  have hunion : (⋃ g ∈ (Finset.univ : Finset G), M.colorFiber ℓ g) = M.E := by
    ext e
    simp only [mem_iUnion, Finset.mem_univ, mem_colorFiber_iff, exists_true_left]
    exact ⟨fun ⟨_, hE, _⟩ ↦ hE, fun hE ↦ ⟨ℓ e, hE, rfl⟩⟩
  have hle := M.rk_biUnion_le_sum_rk Finset.univ (M.colorFiber ℓ)
  rwa [hunion] at hle

end BaseLabelSet

/-! ### 2. Schrijver–Seymour Theorem for Prime Cyclic Groups (`ZMod p`) -/

section PrimeCyclic

/-- Auxiliary contraction-induction form of the Schrijver–Seymour theorem over `ZMod p` indexed by
the cardinality `r = B.ncard` of a chosen base `B` of `M`. -/
private lemma schrijver_seymour_zmod_prime_aux {p : ℕ} [Fact p.Prime] :
    ∀ (r : ℕ) {α : Type*} (M : Matroid α) [M.Finite] (B : Set α),
      M.IsBase B → B.ncard = r → ∀ (ℓ : α → ZMod p),
        min (p : ℤ) ((∑ g : ZMod p, (M.rk (M.colorFiber ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) ≤
          ((M.baseLabelSet ℓ).ncard : ℤ)
  | 0, α, M, _, B, hB, hr, ℓ => by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hrank : M.rank = 0 := by rw [← hB.ncard_eq_rank, hr]
    have hrkE : M.rk M.E = 0 := by rw [M.rk_ground, hrank]
    have hsum : ∑ g : ZMod p, (M.rk (M.colorFiber ℓ g) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      have hle : M.rk (M.colorFiber ℓ g) ≤ 0 := hrank ▸ M.rk_le_rank (M.colorFiber ℓ g)
      omega
    have hpos : 1 ≤ (M.baseLabelSet ℓ).ncard :=
      (M.baseLabelSet_nonempty ℓ).ncard_pos (M.baseLabelSet_finite ℓ)
    rw [hrkE, hsum]
    omega
  | k + 1, α, M, _, B, hB, hr, ℓ => by
    classical
    have hp : p.Prime := Fact.out
    have hB_fin : B.Finite := M.set_finite B hB.subset_ground
    obtain ⟨b, hbB⟩ := nonempty_of_ncard_ne_zero (s := B) (by omega)
    have hbE : b ∈ M.E := hB.subset_ground hbB
    have hb_ind : M.Indep {b} := hB.indep.subset (singleton_subset_iff.mpr hbB)
    have hb_nl : M.IsNonloop b := indep_singleton.mp hb_ind
    let M' : Matroid α := M ／ {b}
    have hB' : M'.IsBase (B \ {b}) := by
      rw [hb_ind.contract_isBase_iff, sdiff_union_of_subset (singleton_subset_iff.mpr hbB)]
      exact ⟨hB, disjoint_sdiff_left⟩
    have hB'_card : (B \ {b}).ncard = k := by
      have h1 := ncard_sdiff_singleton_add_one hbB hB_fin
      omega
    have h_ih := schrijver_seymour_zmod_prime_aux k M' (B \ {b}) hB' hB'_card ℓ
    let S' : Set (ZMod p) := M'.baseLabelSet ℓ
    let T : Set (ZMod p) := {h : ZMod p | b ∈ M.closure (M.colorFiber ℓ h)}
    have hS'_ne : S'.Nonempty := M'.baseLabelSet_nonempty ℓ
    have hT_ne : T.Nonempty :=
      ⟨ℓ b, M.mem_closure_of_mem' (mem_colorFiber_iff.mpr ⟨hbE, rfl⟩) hbE⟩
    have hadd_sub : S' + T ⊆ M.baseLabelSet ℓ := by
      rintro _ ⟨s, ⟨A, hA', rfl⟩, h, hhT, rfl⟩
      obtain ⟨hAb_union, hdj⟩ := hb_ind.contract_isBase_iff.mp hA'
      have hbA : b ∉ A := disjoint_singleton_right.mp hdj
      have hAb : M.IsBase (insert b A) := by simpa [union_singleton] using hAb_union
      have hA_fin : A.Finite := M'.set_finite A hA'.subset_ground
      have hnot_sub : ¬ M.colorFiber ℓ h ⊆ M.closure A := by
        intro hsub
        have hbcl : b ∈ M.closure A :=
          (M.closure_subset_closure_of_subset_closure hsub) hhT
        have hbncl : b ∉ M.closure A :=
          ((hAb.indep.subset (subset_insert b A)).notMem_closure_iff_of_notMem hbA hbE).mpr
            hAb.indep
        exact hbncl hbcl
      obtain ⟨e, heF, he_ncl⟩ := not_subset.mp hnot_sub
      obtain ⟨heE, he_lbl⟩ := mem_colorFiber_iff.mp heF
      have heA : e ∉ A := fun heA ↦ he_ncl (M.mem_closure_of_mem' heA heE)
      have hins_sdiff : insert b A \ {b} = A := by
        ext x
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hx, hxb⟩ ↦ hx.resolve_left hxb, fun hx ↦ ⟨Or.inr hx, fun hxb ↦ hbA (hxb ▸ hx)⟩⟩
      have he_base : M.IsBase (insert e A) := by
        rw [← hins_sdiff]
        exact hAb.exchange_base_of_notMem_closure (mem_insert b A) (hins_sdiff.symm ▸ he_ncl) heE
      refine ⟨insert e A, he_base, ?_⟩
      rw [finsum_mem_insert ℓ heA hA_fin, he_lbl, add_comm]
    have hcd : min p (S'.ncard + T.ncard - 1) ≤ (M.baseLabelSet ℓ).ncard := by
      have hsF : S'.toFinset.Nonempty := Set.toFinset_nonempty.mpr hS'_ne
      have htF : T.toFinset.Nonempty := Set.toFinset_nonempty.mpr hT_ne
      have h1 := ZMod.cauchy_davenport hp hsF htF
      have h2 : (S'.toFinset + T.toFinset).card = (S' + T).ncard := by
        rw [← Set.ncard_coe_finset, Finset.coe_add, Set.coe_toFinset, Set.coe_toFinset]
      have h3 : (S' + T).ncard ≤ (M.baseLabelSet ℓ).ncard :=
        ncard_le_ncard hadd_sub (Set.toFinite _)
      rw [← ncard_eq_toFinset_card' S', ← ncard_eq_toFinset_card' T, h2] at h1
      exact h1.trans h3
    have hS'_pos : 1 ≤ S'.ncard := hS'_ne.ncard_pos (Set.toFinite _)
    have hT_pos : 1 ≤ T.ncard := hT_ne.ncard_pos (Set.toFinite _)
    have hrk_b : M.rk {b} = 1 := by rw [hb_ind.rk_eq_ncard, ncard_singleton]
    have hrk_fiber : ∀ g : ZMod p,
        (M'.rk (M'.colorFiber ℓ g) : ℤ) + (if g ∈ T then 1 else 0) =
          (M.rk (M.colorFiber ℓ g) : ℤ) := by
      intro g
      have hfg_union : M'.colorFiber ℓ g ∪ {b} = insert b (M.colorFiber ℓ g) := by
        ext x
        simp only [M', mem_union, mem_colorFiber_iff, contract_ground, mem_sdiff,
          mem_singleton_iff, mem_insert_iff]
        exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inr ⟨hx.1.1, hx.2⟩) Or.inl,
          fun h ↦ h.elim Or.inr fun hx ↦ by
            by_cases hxb : x = b
            · exact Or.inr hxb
            · exact Or.inl ⟨⟨hx.1, hxb⟩, hx.2⟩⟩
      have hcrk : M'.rk (M'.colorFiber ℓ g) + 1 = M.rk (insert b (M.colorFiber ℓ g)) := by
        simpa [M', hrk_b, hfg_union] using M.contract_rk_add_rk_eq {b} (M'.colorFiber ℓ g)
      have hle1 : M.rk (M.colorFiber ℓ g) ≤ M.rk (insert b (M.colorFiber ℓ g)) :=
        M.rk_mono (subset_insert b _)
      have hle2 : M.rk (insert b (M.colorFiber ℓ g)) ≤ M.rk (M.colorFiber ℓ g) + 1 :=
        M.rk_insert_le (M.isRkFinite_set _) b
      have hcl_iff : g ∈ T ↔ M.rk (insert b (M.colorFiber ℓ g)) = M.rk (M.colorFiber ℓ g) :=
        M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hbE
      split_ifs with hgT
      · have heq := hcl_iff.mp hgT
        omega
      · have hne := mt hcl_iff.mpr hgT
        omega
    have hsum_rk :
        (∑ g : ZMod p, (M'.rk (M'.colorFiber ℓ g) : ℤ)) + (T.ncard : ℤ) =
          ∑ g : ZMod p, (M.rk (M.colorFiber ℓ g) : ℤ) := by
      have hsum_T : (∑ g : ZMod p, if g ∈ T then (1 : ℤ) else 0) = (T.ncard : ℤ) := by
        have hfilter : (Finset.univ.filter (· ∈ T)) = T.toFinset := by ext; simp
        rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← ncard_eq_toFinset_card' T]
      calc
        (∑ g : ZMod p, (M'.rk (M'.colorFiber ℓ g) : ℤ)) + (T.ncard : ℤ)
            = ∑ g : ZMod p, ((M'.rk (M'.colorFiber ℓ g) : ℤ) + if g ∈ T then 1 else 0) := by
              rw [Finset.sum_add_distrib, hsum_T]
        _ = ∑ g : ZMod p, (M.rk (M.colorFiber ℓ g) : ℤ) :=
              Finset.sum_congr rfl fun g _ ↦ hrk_fiber g
    have hrk_E : M'.rk M'.E + 1 = M.rk M.E := by
      rw [M'.rk_ground, M.rk_ground]
      exact hb_nl.contractElem_rank_add_one_eq
    change min (p : ℤ)
      ((∑ g : ZMod p, (M'.rk (M'.colorFiber ℓ g) : ℤ)) - (M'.rk M'.E : ℤ) + 1) ≤
      (S'.ncard : ℤ) at h_ih
    omega

/-- **Schrijver–Seymour Theorem for Prime Cyclic Groups** (`ℤ`-valued formulation; Schrijver and
Seymour, 1990): for any finite matroid `M`, prime `p`, and group labeling `ℓ : α → ZMod p`, the
number of distinct base label sums is at least
`min(p, ∑_{g ∈ ZMod p} r(E_g) - r(E) + 1)`. -/
theorem schrijver_seymour_zmod_prime {α : Type*} (M : Matroid α) [M.Finite] {p : ℕ} [Fact p.Prime]
    (ℓ : α → ZMod p) :
    min (p : ℤ) ((∑ g : ZMod p, (M.rk (M.colorFiber ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) ≤
      ((M.baseLabelSet ℓ).ncard : ℤ) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  exact schrijver_seymour_zmod_prime_aux B.ncard M B hB rfl ℓ

/-- Natural-number formulation of the **Schrijver–Seymour Theorem for Prime Cyclic Groups**
(Schrijver and Seymour, 1990); finite submodularity guarantees `M.rk M.E ≤ ∑ g, M.rk (E_g)` so no
subtraction truncation occurs. -/
theorem schrijver_seymour_zmod_prime_nat {α : Type*} (M : Matroid α) [M.Finite] {p : ℕ}
    [Fact p.Prime] (ℓ : α → ZMod p) :
    min p ((∑ g : ZMod p, M.rk (M.colorFiber ℓ g)) + 1 - M.rk M.E) ≤
      (M.baseLabelSet ℓ).ncard := by
  have hsub : M.rk M.E ≤ ∑ g : ZMod p, M.rk (M.colorFiber ℓ g) :=
    M.rk_ground_le_sum_rk_colorFiber ℓ
  have hmain := M.schrijver_seymour_zmod_prime ℓ
  have hsum_cast : ∀ s : Finset (ZMod p),
      ((∑ g ∈ s, M.rk (M.colorFiber ℓ g) : ℕ) : ℤ) =
        ∑ g ∈ s, (M.rk (M.colorFiber ℓ g) : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
  have hsum_univ := hsum_cast Finset.univ
  omega

end PrimeCyclic

/-! ### 3. Additive Set Stabilizers and the Schrijver–Seymour Conjecture -/

section Conjecture

/-- The additive stabilizer subgroup `{g : G | g +ᵥ S = S}` of a subset `S : Set G` in an additive
commutative group `G`. -/
def setAddStabilizer {G : Type*} [AddCommGroup G] (S : Set G) : AddSubgroup G where
  carrier := {g : G | g +ᵥ S = S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a + b) +ᵥ S = S
    rw [add_vadd, hb, ha]
  neg_mem' := by
    intro a ha
    change (-a) +ᵥ S = S
    nth_rw 1 [← ha]
    rw [neg_vadd_vadd]

/-- Carrier set of `Matroid.setAddStabilizer`. -/
@[simp]
lemma coe_setAddStabilizer {G : Type*} [AddCommGroup G] (S : Set G) :
    (setAddStabilizer S : Set G) = {g : G | g +ᵥ S = S} := rfl

/-- Membership in `setAddStabilizer S` holds iff translating `S` by `g` fixes `S`. -/
@[simp, grind =]
lemma mem_setAddStabilizer_iff {G : Type*} [AddCommGroup G] {S : Set G} {g : G} :
    g ∈ setAddStabilizer S ↔ g +ᵥ S = S := Iff.rfl

/-- Pointwise membership characterization of `setAddStabilizer S`. -/
lemma mem_setAddStabilizer_iff_forall {G : Type*} [AddCommGroup G] {S : Set G} {g : G} :
    g ∈ setAddStabilizer S ↔ ∀ x : G, x ∈ S ↔ g + x ∈ S := by
  rw [mem_setAddStabilizer_iff, Set.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · exact ⟨fun hx ↦ (h (g + x)).mp ⟨x, hx, rfl⟩,
      fun hgx ↦ by
        obtain ⟨y, hy, hyx⟩ := (h (g + x)).mpr hgx
        have hxy : y = x := add_left_cancel hyx
        exact hxy ▸ hy⟩
  · exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (h y).mp hy,
      fun hx ↦ ⟨-g + x, (h (-g + x)).mpr (by simpa [add_neg_cancel_left] using hx),
        add_neg_cancel_left g x⟩⟩

/-- If a nonempty subset `S : Set G` has full stabilizer `setAddStabilizer S = ⊤`, then
`S = Set.univ`. -/
lemma eq_univ_of_setAddStabilizer_eq_top {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : S.Nonempty) (hH : setAddStabilizer S = ⊤) : S = Set.univ := by
  obtain ⟨g₀, hg₀⟩ := hS
  refine eq_univ_of_forall fun x ↦ ?_
  have hmem : x - g₀ ∈ setAddStabilizer S := hH ▸ AddSubgroup.mem_top (x - g₀)
  have hvadd : (x - g₀) +ᵥ S = S := mem_setAddStabilizer_iff.mp hmem
  rw [← hvadd]
  exact ⟨g₀, hg₀, sub_add_cancel x g₀⟩

/-- Lagrange's identity `|H| · |G / H| = |G|` for an additive subgroup `H : AddSubgroup G`. -/
lemma natCard_mul_natCard_quotient {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    Nat.card H * Nat.card (G ⧸ H) = Nat.card G :=
  H.card_mul_index

/-- In any finite additive commutative group `G`, `Nat.card (G ⧸ H)` equals the exact natural
quotient `Nat.card G / Nat.card H`. -/
lemma natCard_quotient_eq_div {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G) :
    Nat.card (G ⧸ H) = Nat.card G / Nat.card H := by
  rw [← natCard_mul_natCard_quotient H, Nat.mul_div_cancel_left _ Nat.card_pos]

/-- Integer-cast Lagrange identity `(Nat.card (G ⧸ H) : ℤ) = (Nat.card G : ℤ) / (Nat.card H : ℤ)`
for any additive subgroup `H` of a finite additive commutative group `G`. -/
lemma natCard_quotient_eq_ediv {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G) :
    (Nat.card (G ⧸ H) : ℤ) = (Nat.card G : ℤ) / (Nat.card H : ℤ) := by
  have hpos : (0 : ℤ) < (Nat.card H : ℤ) := Nat.cast_pos.mpr Nat.card_pos
  have hmul : (Nat.card G : ℤ) = (Nat.card (G ⧸ H) : ℤ) * (Nat.card H : ℤ) := by
    exact_mod_cast H.index_mul_card.symm
  rw [hmul, Int.mul_ediv_cancel _ hpos.ne']

/-- **Schrijver–Seymour Conjecture** predicate on a matroid `M` and abelian group labeling
`ℓ : α → G` (Schrijver and Seymour, 1990; DeVos, Goddyn, and Mohar, 2009): letting
`H = setAddStabilizer (M.baseLabelSet ℓ)`, when `M` and `G` are finite the number of distinct base
label sums satisfies
`|(M.baseLabelSet ℓ)| ≥ |H| · min((∑_{Q ∈ G / H} r(E(Q)) - r(E) + 1), |G / H|)`. -/
def SchrijverSeymourConjectureOn {α G : Type*} [AddCommGroup G]
    (M : Matroid α) (ℓ : α → G) : Prop :=
  let H := setAddStabilizer (M.baseLabelSet ℓ)
  (Nat.card H : ℤ) *
    min ((∑ᶠ Q : G ⧸ H,
        (M.rk (M.colorPreimage ℓ {x : G | (x : G ⧸ H) = Q}) : ℤ)) -
      (M.rk M.E : ℤ) + 1)
      (Nat.card (G ⧸ H) : ℤ) ≤
    ((M.baseLabelSet ℓ).ncard : ℤ)

/-- Unfolded definition of `Matroid.SchrijverSeymourConjectureOn`. -/
lemma schrijverSeymourConjectureOn_def {α G : Type*} [AddCommGroup G]
    (M : Matroid α) (ℓ : α → G) :
    M.SchrijverSeymourConjectureOn ℓ =
      (let H := setAddStabilizer (M.baseLabelSet ℓ)
      (Nat.card H : ℤ) *
        min ((∑ᶠ Q : G ⧸ H,
            (M.rk (M.colorPreimage ℓ {x : G | (x : G ⧸ H) = Q}) : ℤ)) -
          (M.rk M.E : ℤ) + 1)
          (Nat.card (G ⧸ H) : ℤ) ≤
        ((M.baseLabelSet ℓ).ncard : ℤ)) := rfl

/-- Logical characterization of `Matroid.SchrijverSeymourConjectureOn`. -/
@[simp, grind =]
lemma schrijverSeymourConjectureOn_iff {α G : Type*} [AddCommGroup G]
    (M : Matroid α) (ℓ : α → G) :
    M.SchrijverSeymourConjectureOn ℓ ↔
      let H := setAddStabilizer (M.baseLabelSet ℓ)
      (Nat.card H : ℤ) *
        min ((∑ᶠ Q : G ⧸ H,
            (M.rk (M.colorPreimage ℓ {x : G | (x : G ⧸ H) = Q}) : ℤ)) -
          (M.rk M.E : ℤ) + 1)
          (Nat.card (G ⧸ H) : ℤ) ≤
        ((M.baseLabelSet ℓ).ncard : ℤ) := Iff.rfl

/-- **Global Schrijver–Seymour Conjecture** in universe `u` (Schrijver and Seymour, 1990; DeVos,
Goddyn, and Mohar, 2009): every finite matroid `M` labeled by a finite abelian group `G` satisfies
`M.SchrijverSeymourConjectureOn ℓ`. -/
def SchrijverSeymourConjecture : Prop :=
  ∀ ⦃α G : Type u⦄ [AddCommGroup G] [Finite G] (M : Matroid α) [M.Finite] (ℓ : α → G),
    M.SchrijverSeymourConjectureOn ℓ

/-- Unfolded definition of `Matroid.SchrijverSeymourConjecture`. -/
lemma schrijverSeymourConjecture_def :
    SchrijverSeymourConjecture.{u} =
      ∀ ⦃α G : Type u⦄ [AddCommGroup G] [Finite G] (M : Matroid α) [M.Finite] (ℓ : α → G),
        M.SchrijverSeymourConjectureOn ℓ := rfl

/-- Logical characterization of `Matroid.SchrijverSeymourConjecture`. -/
@[simp, grind =]
lemma schrijverSeymourConjecture_iff :
    SchrijverSeymourConjecture.{u} ↔
      ∀ ⦃α G : Type u⦄ [AddCommGroup G] [Finite G] (M : Matroid α) [M.Finite] (ℓ : α → G),
        M.SchrijverSeymourConjectureOn ℓ := Iff.rfl

/-- Helper: `Iso.image` maps base label sums of `M` into `N.baseLabelSet ℓ'`. -/
private lemma Iso.baseLabelSet_subset {α β G : Type*} [AddCommMonoid G] {M : Matroid α}
    {N : Matroid β} (e : M.Iso N) {ℓ : α → G} {ℓ' : β → G}
    (hℓ : ∀ x : M.E, ℓ' (e.toEquiv x).1 = ℓ x.1) :
    M.baseLabelSet ℓ ⊆ N.baseLabelSet ℓ' := by
  rintro _ ⟨B, hB, rfl⟩
  refine ⟨e.image B, (e.isBase_image_iff hB.subset_ground).mpr hB, ?_⟩
  let f : B → e.image B := fun x ↦
    ⟨(e.toEquiv ⟨x.1, hB.subset_ground x.2⟩).1,
      ⟨e.toEquiv ⟨x.1, hB.subset_ground x.2⟩, ⟨⟨x.1, hB.subset_ground x.2⟩, x.2, rfl⟩, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hval : (e.toEquiv ⟨x.1, hB.subset_ground x.2⟩).1 =
          (e.toEquiv ⟨y.1, hB.subset_ground y.2⟩).1 :=
        congr_arg (fun u : e.image B ↦ u.1) hxy
      have heq : (⟨x.1, hB.subset_ground x.2⟩ : M.E) = ⟨y.1, hB.subset_ground y.2⟩ :=
        e.toEquiv.injective (Subtype.ext hval)
      exact Subtype.ext (congr_arg (fun u : M.E ↦ u.1) heq)
    · obtain ⟨_, ⟨⟨x, hxE⟩, hxB, rfl⟩, hy⟩ := y.2
      exact ⟨⟨x, hxB⟩, Subtype.ext hy⟩
  rw [← finsum_set_coe_eq_finsum_mem B, ← finsum_set_coe_eq_finsum_mem (e.image B),
    ← finsum_comp f hf_bij]
  exact finsum_congr fun x ↦ hℓ ⟨x.1, hB.subset_ground x.2⟩

/-- A matroid isomorphism `e : M.Iso N` compatible with labelings `ℓ : α → G` and `ℓ' : β → G` on
`M.E` preserves `baseLabelSet`. -/
lemma Iso.baseLabelSet_eq {α β G : Type*} [AddCommMonoid G] {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {ℓ : α → G} {ℓ' : β → G} (hℓ : ∀ x : M.E, ℓ' (e.toEquiv x).1 = ℓ x.1) :
    M.baseLabelSet ℓ = N.baseLabelSet ℓ' := by
  refine subset_antisymm (e.baseLabelSet_subset hℓ) (e.symm.baseLabelSet_subset fun y ↦ ?_)
  have hy := hℓ (e.toEquiv.symm y)
  simp only [Iso.symm_toEquiv, Equiv.apply_symm_apply] at hy ⊢
  exact hy.symm

/-- A matroid isomorphism `e : M.Iso N` compatible with labelings `ℓ : α → G` and `ℓ' : β → G` on
`M.E` preserves `SchrijverSeymourConjectureOn`. -/
lemma Iso.schrijverSeymourConjectureOn_iff {α β G : Type*} [AddCommGroup G]
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) {ℓ : α → G} {ℓ' : β → G}
    (hℓ : ∀ x : M.E, ℓ' (e.toEquiv x).1 = ℓ x.1) :
    M.SchrijverSeymourConjectureOn ℓ ↔ N.SchrijverSeymourConjectureOn ℓ' := by
  have hbase : M.baseLabelSet ℓ = N.baseLabelSet ℓ' := e.baseLabelSet_eq hℓ
  have hpre : ∀ S : Set G, e.image (M.colorPreimage ℓ S) = N.colorPreimage ℓ' S := by
    intro S
    ext z
    simp only [Iso.image_def, mem_image, mem_preimage, mem_colorPreimage_iff, Subtype.exists]
    constructor
    · rintro ⟨w, hwE, ⟨x, hxE, ⟨_, hxS⟩, heq⟩, rfl⟩
      have hw_eq : (e.toEquiv ⟨x, hxE⟩).1 = w := congr_arg (fun u : N.E ↦ u.1) heq
      exact ⟨hwE, hw_eq ▸ (hℓ ⟨x, hxE⟩).symm ▸ hxS⟩
    · rintro ⟨hzE, hzS⟩
      let x := e.toEquiv.symm ⟨z, hzE⟩
      refine ⟨z, hzE, ⟨x.1, x.2, ⟨x.2, ?_⟩, e.toEquiv.apply_symm_apply ⟨z, hzE⟩⟩, rfl⟩
      have hx_eq : (e.toEquiv x).1 = z :=
        congr_arg (fun u : N.E ↦ u.1) (e.toEquiv.apply_symm_apply ⟨z, hzE⟩)
      rwa [← hℓ x, hx_eq]
  have hrk : (fun S : Set G ↦ M.rk (M.colorPreimage ℓ S)) =
      fun S : Set G ↦ N.rk (N.colorPreimage ℓ' S) := by
    funext S
    rw [← hpre S, e.rk_image (M.colorPreimage_subset_ground ℓ S)]
  have hrkE : M.rk M.E = N.rk N.E := by
    rw [M.rk_ground, N.rk_ground, e.rank_eq]
  let F (S₀ : Set G) (rF : Set G → ℕ) (rE : ℕ) : Prop :=
    let H := setAddStabilizer S₀
    (Nat.card H : ℤ) *
      min ((∑ᶠ Q : G ⧸ H, (rF {x : G | (x : G ⧸ H) = Q} : ℤ)) - (rE : ℤ) + 1)
        (Nat.card (G ⧸ H) : ℤ) ≤
      (S₀.ncard : ℤ)
  change F (M.baseLabelSet ℓ) (fun S ↦ M.rk (M.colorPreimage ℓ S)) (M.rk M.E) ↔
    F (N.baseLabelSet ℓ') (fun S ↦ N.rk (N.colorPreimage ℓ' S)) (N.rk N.E)
  rw [hbase, hrk, hrkE]

/-- Whenever `setAddStabilizer (M.baseLabelSet ℓ) = ⊤` in an abelian group `G`, the
Schrijver–Seymour conjecture inequality holds unconditionally for `(M, ℓ)`. -/
theorem schrijverSeymourConjectureOn_of_setAddStabilizer_eq_top {α G : Type*} [AddCommGroup G]
    (M : Matroid α) (ℓ : α → G)
    (hH : setAddStabilizer (M.baseLabelSet ℓ) = ⊤) :
    M.SchrijverSeymourConjectureOn ℓ := by
  rw [schrijverSeymourConjectureOn_iff]
  dsimp only
  have huniv : M.baseLabelSet ℓ = Set.univ :=
    eq_univ_of_setAddStabilizer_eq_top (M.baseLabelSet_nonempty ℓ) hH
  have hcard_S : (M.baseLabelSet ℓ).ncard = Nat.card G := by
    rw [huniv, ncard_univ]
  have hcard_Q : Nat.card (G ⧸ setAddStabilizer (M.baseLabelSet ℓ)) = 1 := by
    rw [← AddSubgroup.index_eq_card, hH, AddSubgroup.index_top]
  have hcard_H : Nat.card (setAddStabilizer (M.baseLabelSet ℓ)) = Nat.card G := by
    have hmul := natCard_mul_natCard_quotient (setAddStabilizer (M.baseLabelSet ℓ))
    rwa [hcard_Q, mul_one] at hmul
  rw [hcard_H, hcard_Q, hcard_S, Nat.cast_one]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (min_le_right _ 1)

/-- For any rank-zero finite matroid `M` and any finite abelian group `G`, the Schrijver–Seymour
conjecture holds unconditionally: `M.baseLabelSet ℓ = {0}` has trivial stabilizer and size `1`. -/
theorem schrijverSeymourConjectureOn_of_rank_eq_zero {α G : Type*} [AddCommGroup G] [Finite G]
    (M : Matroid α) [M.Finite] (hr : M.rank = 0) (ℓ : α → G) :
    M.SchrijverSeymourConjectureOn ℓ := by
  have hbase_eq : M.baseLabelSet ℓ = {0} := by
    ext g
    simp only [mem_baseLabelSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨B, hB, hg⟩ ↦ ?_, fun hg ↦ ?_⟩
    · have hB0 : B.ncard = 0 := hB.ncard_eq_rank.trans hr
      have hBemp : B = ∅ := (ncard_eq_zero (M.set_finite B hB.subset_ground)).mp hB0
      rw [← hg, hBemp, finsum_mem_empty]
    · obtain ⟨B, hB⟩ := M.exists_isBase
      have hB0 : B.ncard = 0 := hB.ncard_eq_rank.trans hr
      have hBemp : B = ∅ := (ncard_eq_zero (M.set_finite B hB.subset_ground)).mp hB0
      exact ⟨B, hB, by rw [hBemp, finsum_mem_empty, hg]⟩
  rw [schrijverSeymourConjectureOn_iff]
  dsimp only
  have hH_bot : setAddStabilizer (M.baseLabelSet ℓ) = ⊥ := by
    rw [hbase_eq, eq_bot_iff]
    intro g hg
    have hg0 : g + 0 ∈ ({0} : Set G) :=
      (mem_setAddStabilizer_iff_forall.mp hg 0).mp (mem_singleton 0)
    simpa using hg0
  have hcard_H : Nat.card (setAddStabilizer (M.baseLabelSet ℓ)) = 1 :=
    AddSubgroup.card_eq_one.mpr hH_bot
  have hsum : (∑ᶠ Q : G ⧸ setAddStabilizer (M.baseLabelSet ℓ),
      (M.rk (M.colorPreimage ℓ
        {x : G | (x : G ⧸ setAddStabilizer (M.baseLabelSet ℓ)) = Q}) : ℤ)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun Q ↦ ?_
    have hle : M.rk (M.colorPreimage ℓ
        {x : G | (x : G ⧸ setAddStabilizer (M.baseLabelSet ℓ)) = Q}) ≤ 0 :=
      hr ▸ M.rk_le_rank _
    omega
  have hrkE : M.rk M.E = 0 := M.rk_ground.trans hr
  have hQ_pos : 1 ≤ Nat.card (G ⧸ setAddStabilizer (M.baseLabelSet ℓ)) := Nat.card_pos
  have hS_card : (M.baseLabelSet ℓ).ncard = 1 := by rw [hbase_eq, ncard_singleton]
  rw [hcard_H, hsum, hrkE, hS_card]
  omega

/-- **Unconditional Schrijver–Seymour Conjecture for Prime Cyclic Groups** (Schrijver and Seymour,
1990): for every prime `p`, finite matroid `M`, and labeling `ℓ : α → ZMod p`,
`M.SchrijverSeymourConjectureOn ℓ` holds under standard Lean axioms. -/
theorem schrijverSeymourConjectureOn_zmod_prime {α : Type*} (M : Matroid α) [M.Finite] {p : ℕ}
    [Fact p.Prime] (ℓ : α → ZMod p) :
    M.SchrijverSeymourConjectureOn ℓ := by
  have hp : p.Prime := Fact.out
  let H := setAddStabilizer (M.baseLabelSet ℓ)
  have hdvd : Nat.card H ∣ p := by
    refine ⟨Nat.card (ZMod p ⧸ H), ?_⟩
    have hmul := (natCard_mul_natCard_quotient H).symm
    rwa [Nat.card_zmod] at hmul
  rcases hp.eq_one_or_self_of_dvd (Nat.card H) hdvd with hH1 | hHp
  · have hH_bot : H = ⊥ := AddSubgroup.card_eq_one.mp hH1
    rw [schrijverSeymourConjectureOn_iff]
    change (Nat.card H : ℤ) *
      min ((∑ᶠ Q : ZMod p ⧸ H,
          (M.rk (M.colorPreimage ℓ {x : ZMod p | (x : ZMod p ⧸ H) = Q}) : ℤ)) -
        (M.rk M.E : ℤ) + 1)
        (Nat.card (ZMod p ⧸ H) : ℤ) ≤
      ((M.baseLabelSet ℓ).ncard : ℤ)
    have hQ_card : Nat.card (ZMod p ⧸ H) = p := by
      rw [← AddSubgroup.index_eq_card, hH_bot, AddSubgroup.index_bot, Nat.card_zmod]
    let q : ZMod p → ZMod p ⧸ H := fun g ↦ (g : ZMod p ⧸ H)
    have hq_inj : Function.Injective q := by
      intro a b hab
      have hmem : -a + b ∈ H := QuotientAddGroup.eq.mp hab
      rw [hH_bot, AddSubgroup.mem_bot, neg_add_eq_zero] at hmem
      exact hmem
    have hq_bij : Function.Bijective q := ⟨hq_inj, QuotientAddGroup.mk_surjective⟩
    have hcoset : ∀ g : ZMod p,
        {x : ZMod p | (x : ZMod p ⧸ H) = q g} = {g} := by
      intro g
      ext x
      exact ⟨fun hx ↦ hq_inj hx, fun hx ↦ congr_arg q hx⟩
    have hsum : (∑ᶠ Q : ZMod p ⧸ H,
        (M.rk (M.colorPreimage ℓ {x : ZMod p | (x : ZMod p ⧸ H) = Q}) : ℤ)) =
          ∑ g : ZMod p, (M.rk (M.colorFiber ℓ g) : ℤ) := by
      rw [← finsum_comp q hq_bij, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [hcoset g, M.colorPreimage_singleton]
    rw [hH1, hQ_card, hsum, Nat.cast_one, one_mul, min_comm]
    exact M.schrijver_seymour_zmod_prime ℓ
  · have hmul := natCard_mul_natCard_quotient H
    rw [hHp, Nat.card_zmod] at hmul
    have hp_pos : 0 < p := hp.pos
    have hQ1 : Nat.card (ZMod p ⧸ H) = 1 :=
      Nat.eq_of_mul_eq_mul_left hp_pos (hmul.trans (mul_one p).symm)
    have hidx : H.index = 1 := H.index_eq_card.trans hQ1
    exact M.schrijverSeymourConjectureOn_of_setAddStabilizer_eq_top ℓ
      (AddSubgroup.index_eq_one.mp hidx)

end Conjecture

/-! ### 4. Concrete Equality and Composite-Order Stabilizer Sharpness Witnesses -/

section Witnesses

/-- On the rank-`1` uniform matroid `Matroid.unif 1 2` labeled over `ZMod 3` by `0 ↦ 0` and
`1 ↦ 1`, the base label set is `{0, 1}` of cardinality `2`. -/
theorem unif_one_two_zmod_three_baseLabelSet_eq :
    (unif 1 2).baseLabelSet (fun i : Fin 2 ↦ (i.val : ZMod 3)) = ({0, 1} : Set (ZMod 3)) := by
  have hisBase : ∀ B : Set (Fin 2), (unif 1 2).IsBase B ↔ B.encard = 1 := fun _ ↦ by
    rw [unif_isBase_iff (by decide : 1 ≤ 2), Nat.cast_one]
  ext g
  simp only [mem_baseLabelSet_iff, hisBase, encard_eq_one, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [finsum_mem_singleton]
    fin_cases i <;> decide
  · rintro (rfl | rfl)
    · exact ⟨{0}, ⟨0, rfl⟩, by rw [finsum_mem_singleton]; rfl⟩
    · exact ⟨{1}, ⟨1, rfl⟩, by rw [finsum_mem_singleton]; rfl⟩

/-- Cardinality of `baseLabelSet` on `Matroid.unif 1 2` over `ZMod 3` with labels `0, 1` is `2`. -/
theorem unif_one_two_zmod_three_baseLabelSet_ncard :
    ((unif 1 2).baseLabelSet (fun i : Fin 2 ↦ (i.val : ZMod 3))).ncard = 2 := by
  rw [unif_one_two_zmod_three_baseLabelSet_eq]
  exact ncard_pair (by decide)

/-- Sharp equality witness on `Matroid.unif 1 2` over `ZMod 3` with distinct labels `0, 1`:
`|(baseLabelSet)| = 2 = min(3, (1 + 1 + 0) - 1 + 1)`, and `SchrijverSeymourConjectureOn` holds. -/
theorem unif_one_two_zmod_three_witness :
    let M := unif 1 2
    let ℓ : Fin 2 → ZMod 3 := fun i ↦ (i.val : ZMod 3)
    ((M.baseLabelSet ℓ).ncard : ℤ) =
      min (3 : ℤ) ((∑ g : ZMod 3, (M.rk (M.colorFiber ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) ∧
    M.SchrijverSeymourConjectureOn ℓ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let M := unif 1 2
  let ℓ : Fin 2 → ZMod 3 := fun i ↦ (i.val : ZMod 3)
  change ((M.baseLabelSet ℓ).ncard : ℤ) =
      min (3 : ℤ) ((∑ g : ZMod 3, (M.rk (M.colorFiber ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) ∧
    M.SchrijverSeymourConjectureOn ℓ
  refine ⟨?_, M.schrijverSeymourConjectureOn_zmod_prime ℓ⟩
  have hf0 : M.colorFiber ℓ 0 = {0} := by
    ext i; fin_cases i <;> simp [M, ℓ, colorFiber_def]
  have hf1 : M.colorFiber ℓ 1 = {1} := by
    ext i; fin_cases i <;> simp [M, ℓ, colorFiber_def]
  have hf2 : M.colorFiber ℓ 2 = ∅ := by
    ext i
    simp only [M, ℓ, mem_colorFiber_iff, unif_ground, mem_univ, true_and, mem_empty_iff_false,
      iff_false]
    fin_cases i <;> decide
  have hr0 : M.rk (M.colorFiber ℓ 0) = 1 := by
    rw [hf0, unif_rk_eq, ncard_singleton]; rfl
  have hr1 : M.rk (M.colorFiber ℓ 1) = 1 := by
    rw [hf1, unif_rk_eq, ncard_singleton]; rfl
  have hr2 : M.rk (M.colorFiber ℓ 2) = 0 := by
    rw [hf2, M.rk_empty]
  have hrE : M.rk M.E = 1 := by
    rw [M.rk_ground, unif_rank_eq]; decide
  let fRk : ZMod 3 → ℤ := fun g ↦ if g = 0 ∨ g = 1 then 1 else 0
  have hsum : (∑ g : ZMod 3, (M.rk (M.colorFiber ℓ g) : ℤ)) = 2 := by
    have hcongr : ∀ g : ZMod 3, (M.rk (M.colorFiber ℓ g) : ℤ) = fRk g := by
      intro g
      fin_cases g
      · change (M.rk (M.colorFiber ℓ 0) : ℤ) = fRk 0; rw [hr0]; decide
      · change (M.rk (M.colorFiber ℓ 1) : ℤ) = fRk 1; rw [hr1]; decide
      · change (M.rk (M.colorFiber ℓ 2) : ℤ) = fRk 2; rw [hr2]; decide
    rw [Finset.sum_congr rfl fun g _ ↦ hcongr g]
    decide
  rw [unif_one_two_zmod_three_baseLabelSet_ncard, hsum, hrE]
  omega

/-- Composite-order sharpness witness on `Matroid.unif 2 4` labeled over `ZMod 4` by
`0, 1 ↦ 0` and `2, 3 ↦ 2`:
1. `(M.baseLabelSet ℓ)` equals `{0, 2}` of cardinality `2`;
2. its stabilizer `setAddStabilizer (M.baseLabelSet ℓ)` has nontrivial order `2` inside `ZMod 4`;
3. the naive unstabilized prime-order bound `min(4, ∑_g r(E_g) - r(E) + 1) = 3` strictly exceeds
   `|(M.baseLabelSet ℓ)| = 2`, demonstrating why `Fact p.Prime` is essential in
   `schrijver_seymour_zmod_prime`;
4. `M.SchrijverSeymourConjectureOn ℓ` holds with equality `2 = 2`. -/
theorem unif_two_four_zmod_four_sharpness :
    let M := unif 2 4
    let ℓ : Fin 4 → ZMod 4 := fun i ↦ if i.val < 2 then 0 else 2
    (M.baseLabelSet ℓ).ncard = 2 ∧
    Nat.card (setAddStabilizer (M.baseLabelSet ℓ)) = 2 ∧
    ((M.baseLabelSet ℓ).ncard : ℤ) <
      min (4 : ℤ) ((∑ g : ZMod 4, (M.rk (M.colorFiber ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) ∧
    M.SchrijverSeymourConjectureOn ℓ := by
  let M := unif 2 4
  let ℓ : Fin 4 → ZMod 4 := fun i ↦ if i.val < 2 then 0 else 2
  change (M.baseLabelSet ℓ).ncard = 2 ∧
    Nat.card (setAddStabilizer (M.baseLabelSet ℓ)) = 2 ∧
    ((M.baseLabelSet ℓ).ncard : ℤ) <
      min (4 : ℤ) ((∑ g : ZMod 4, (M.rk (M.colorFiber ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) ∧
    M.SchrijverSeymourConjectureOn ℓ
  have hisBase : ∀ B : Set (Fin 4), M.IsBase B ↔ B.encard = 2 := fun _ ↦ by
    rw [unif_isBase_iff (by decide : 2 ≤ 4), Nat.cast_ofNat]
  have hbase : M.baseLabelSet ℓ = ({0, 2} : Set (ZMod 4)) := by
    ext g
    simp only [mem_baseLabelSet_iff, hisBase, encard_eq_two, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
      rw [finsum_mem_pair hij]
      revert hij
      fin_cases i <;> fin_cases j <;> simp only [ℓ] <;> decide
    · rintro (rfl | rfl)
      · refine ⟨{0, 1}, ⟨0, 1, by decide, rfl⟩, ?_⟩
        rw [finsum_mem_pair (by decide)]
        decide
      · refine ⟨{0, 2}, ⟨0, 2, by decide, rfl⟩, ?_⟩
        rw [finsum_mem_pair (by decide)]
        decide
  have hncard : (M.baseLabelSet ℓ).ncard = 2 := by
    rw [hbase]
    exact ncard_pair (by decide)
  have hstab_coe : (setAddStabilizer (M.baseLabelSet ℓ) : Set (ZMod 4)) = {0, 2} := by
    ext g
    rw [SetLike.mem_coe, hbase, mem_setAddStabilizer_iff_forall]
    fin_cases g
    · change (∀ x : ZMod 4, x = 0 ∨ x = 2 ↔ 0 + x = 0 ∨ 0 + x = 2) ↔ (0 : ZMod 4) = 0 ∨ 0 = 2
      decide
    · change (∀ x : ZMod 4, x = 0 ∨ x = 2 ↔ 1 + x = 0 ∨ 1 + x = 2) ↔ (1 : ZMod 4) = 0 ∨ 1 = 2
      decide
    · change (∀ x : ZMod 4, x = 0 ∨ x = 2 ↔ 2 + x = 0 ∨ 2 + x = 2) ↔ (2 : ZMod 4) = 0 ∨ 2 = 2
      decide
    · change (∀ x : ZMod 4, x = 0 ∨ x = 2 ↔ 3 + x = 0 ∨ 3 + x = 2) ↔ (3 : ZMod 4) = 0 ∨ 3 = 2
      decide
  have hcard_H : Nat.card (setAddStabilizer (M.baseLabelSet ℓ)) = 2 := by
    change Nat.card (setAddStabilizer (M.baseLabelSet ℓ) : Set (ZMod 4)) = 2
    rw [Nat.card_coe_set_eq, hstab_coe]
    exact ncard_pair (by decide)
  have hf0 : M.colorFiber ℓ 0 = {0, 1} := by
    ext i
    simp only [M, ℓ, mem_colorFiber_iff, unif_ground, mem_univ, true_and, mem_insert_iff,
      mem_singleton_iff]
    fin_cases i <;> decide
  have hf1 : M.colorFiber ℓ 1 = ∅ := by
    ext i
    simp only [M, ℓ, mem_colorFiber_iff, unif_ground, mem_univ, true_and, mem_empty_iff_false,
      iff_false]
    fin_cases i <;> decide
  have hf2 : M.colorFiber ℓ 2 = {2, 3} := by
    ext i
    simp only [M, ℓ, mem_colorFiber_iff, unif_ground, mem_univ, true_and, mem_insert_iff,
      mem_singleton_iff]
    fin_cases i <;> decide
  have hf3 : M.colorFiber ℓ 3 = ∅ := by
    ext i
    simp only [M, ℓ, mem_colorFiber_iff, unif_ground, mem_univ, true_and, mem_empty_iff_false,
      iff_false]
    fin_cases i <;> decide
  have hr0 : M.rk (M.colorFiber ℓ 0) = 2 := by
    rw [hf0, unif_rk_eq, ncard_pair (by decide)]; rfl
  have hr1 : M.rk (M.colorFiber ℓ 1) = 0 := by
    rw [hf1, M.rk_empty]
  have hr2 : M.rk (M.colorFiber ℓ 2) = 2 := by
    rw [hf2, unif_rk_eq, ncard_pair (by decide)]; rfl
  have hr3 : M.rk (M.colorFiber ℓ 3) = 0 := by
    rw [hf3, M.rk_empty]
  have hrE : M.rk M.E = 2 := by
    rw [M.rk_ground, unif_rank_eq]; decide
  let fRk : ZMod 4 → ℤ := fun g ↦ if g = 0 ∨ g = 2 then 2 else 0
  have hsum : (∑ g : ZMod 4, (M.rk (M.colorFiber ℓ g) : ℤ)) = 4 := by
    have hcongr : ∀ g : ZMod 4, (M.rk (M.colorFiber ℓ g) : ℤ) = fRk g := by
      intro g
      fin_cases g
      · change (M.rk (M.colorFiber ℓ 0) : ℤ) = fRk 0; rw [hr0]; decide
      · change (M.rk (M.colorFiber ℓ 1) : ℤ) = fRk 1; rw [hr1]; decide
      · change (M.rk (M.colorFiber ℓ 2) : ℤ) = fRk 2; rw [hr2]; decide
      · change (M.rk (M.colorFiber ℓ 3) : ℤ) = fRk 3; rw [hr3]; decide
    rw [Finset.sum_congr rfl fun g _ ↦ hcongr g]
    decide
  have hlt : ((M.baseLabelSet ℓ).ncard : ℤ) <
      min (4 : ℤ) ((∑ g : ZMod 4, (M.rk (M.colorFiber ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) := by
    rw [hncard, hsum, hrE]
    omega
  have hconj : M.SchrijverSeymourConjectureOn ℓ := by
    rw [schrijverSeymourConjectureOn_iff]
    let H := setAddStabilizer (M.baseLabelSet ℓ)
    change (Nat.card H : ℤ) *
      min ((∑ᶠ Q : ZMod 4 ⧸ H,
          (M.rk (M.colorPreimage ℓ {x : ZMod 4 | (x : ZMod 4 ⧸ H) = Q}) : ℤ)) -
        (M.rk M.E : ℤ) + 1)
        (Nat.card (ZMod 4 ⧸ H) : ℤ) ≤
      ((M.baseLabelSet ℓ).ncard : ℤ)
    have hQ_card : Nat.card (ZMod 4 ⧸ H) = 2 := by
      have hmul := natCard_mul_natCard_quotient H
      rw [hcard_H, Nat.card_zmod] at hmul
      omega
    have h01_ne : ((0 : ZMod 4) : ZMod 4 ⧸ H) ≠ ((1 : ZMod 4) : ZMod 4 ⧸ H) := by
      intro heq
      have hmem : -(0 : ZMod 4) + 1 ∈ (H : Set (ZMod 4)) := QuotientAddGroup.eq.mp heq
      rw [hstab_coe] at hmem
      revert hmem; decide
    have hQ_univ : ∀ Q : ZMod 4 ⧸ H,
        Q = ((0 : ZMod 4) : ZMod 4 ⧸ H) ∨ Q = ((1 : ZMod 4) : ZMod 4 ⧸ H) := by
      intro Q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective Q
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
      · left
        refine QuotientAddGroup.eq.mpr ?_
        change -(2 : ZMod 4) + 0 ∈ (H : Set (ZMod 4))
        rw [hstab_coe]; decide
      · right
        refine QuotientAddGroup.eq.mpr ?_
        change -(3 : ZMod 4) + 1 ∈ (H : Set (ZMod 4))
        rw [hstab_coe]; decide
    have hpre0 : M.colorPreimage ℓ {x : ZMod 4 | (x : ZMod 4 ⧸ H) = ((0 : ZMod 4) : ZMod 4 ⧸ H)} =
        Set.univ := by
      ext i
      simp only [M, mem_colorPreimage_iff, unif_ground, mem_univ, true_and, mem_ofPred, iff_true]
      fin_cases i <;> simp only [ℓ] <;> refine QuotientAddGroup.eq.mpr ?_ <;>
        change _ ∈ (H : Set (ZMod 4)) <;> rw [hstab_coe] <;> decide
    have hpre1 : M.colorPreimage ℓ {x : ZMod 4 | (x : ZMod 4 ⧸ H) = ((1 : ZMod 4) : ZMod 4 ⧸ H)} =
        ∅ := by
      ext i
      simp only [M, mem_colorPreimage_iff, unif_ground, mem_univ, true_and, mem_ofPred,
        mem_empty_iff_false, iff_false]
      intro heq
      have hmem : -(ℓ i) + 1 ∈ (H : Set (ZMod 4)) := QuotientAddGroup.eq.mp heq
      rw [hstab_coe] at hmem
      fin_cases i <;> revert hmem <;> simp only [ℓ] <;> decide
    have hQ_sum : (∑ᶠ Q : ZMod 4 ⧸ H,
        (M.rk (M.colorPreimage ℓ {x : ZMod 4 | (x : ZMod 4 ⧸ H) = Q}) : ℤ)) = 2 := by
      let f : Fin 2 → ZMod 4 ⧸ H := ![((0 : ZMod 4) : ZMod 4 ⧸ H), ((1 : ZMod 4) : ZMod 4 ⧸ H)]
      have hf_bij : Function.Bijective f := by
        refine ⟨fun a b hab ↦ ?_, fun Q ↦ ?_⟩
        · fin_cases a <;> fin_cases b
          · rfl
          · exact False.elim (h01_ne hab)
          · exact False.elim (h01_ne hab.symm)
          · rfl
        · rcases hQ_univ Q with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [← finsum_comp f hf_bij, finsum_eq_sum_of_fintype, huniv2,
        Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, hpre0, hpre1, M.rk_empty,
        Nat.cast_zero, add_zero]
      have hruniv : M.rk Set.univ = 2 := by rw [← unif_ground 2 4, hrE]
      rw [hruniv]
      rfl
    rw [hcard_H, hQ_card, hQ_sum, hrE, hncard]
    omega
  exact ⟨hncard, hcard_H, hlt, hconj⟩

end Witnesses

end Matroid
