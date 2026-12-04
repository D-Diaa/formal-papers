module

public import PaperLib.Algebra.Tropical.MatroidBergman
public import PaperLib.AlgebraicGeometry.Toric.PermutohedralChow
public import PaperLib.Combinatorics.Matroid.TuttePolynomial

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tautological Chern Classes of Matroids and Permutohedral Chow Identities

Formalizes the lexicographically first basis `Matroid.lexFirstBasis` (Rado–Edmonds greedy basis),
the single-element contraction-plus-loop matroid `Matroid.contractElemLoopSum`, the
torus-equivariant and ordinary tautological Chern classes
`Matroid.equivTautologicalChernDualSub`, `Matroid.equivTautologicalChernQuot`,
`Matroid.tautologicalChernDualSub`, and `Matroid.tautologicalChernQuot` in the permutohedral Chow
rings of Berget, Eur, Spink, and Tseng (2023), the divisibility-vanishing identity
`Matroid.tautologicalChernQuot_top_mul_sub_eq_zero`, the tropical critical intersection locus
`Matroid.tropicalCriticalSet`, and base-case and hypothesis-sharpness witnesses under standard
Lean axioms.

## Main declarations

- `Matroid.lexFirstBasis`, `Matroid.lexFirstBasisFinset`, `Matroid.lexFirstBasis_isBase`,
  `Matroid.lexFirstBasisFinset_card`, `Matroid.contractElemLoopSum`,
  `Matroid.lexFirstBasisFinset_contractElemLoopSum_of_mem`: Rado–Edmonds greedy basis for a
  permutation `σ : Equiv.Perm E` and deletion of a greedy-basis element under
  contraction-plus-loop.
- `Matroid.equivTautologicalChernDualSubRaw`, `Matroid.equivTautologicalChernQuotRaw`,
  `Matroid.equivTautologicalChernDualSub_mem`, `Matroid.equivTautologicalChernQuot_mem`,
  `Matroid.equivTautologicalChernDualSub`, `Matroid.equivTautologicalChernQuot`,
  `Matroid.tautologicalChernDualSub`, `Matroid.tautologicalChernQuot`: torus-equivariant
  $c_i^T(\mathcal{S}_M^\vee)$ and $c_j^T(\mathcal{Q}_M)$ in `PermutohedralEquivChowRing E` and
  their ordinary Chow projections $c_i(\mathcal{S}_M^\vee)$ and $c_j(\mathcal{Q}_M)$ in
  `PermutohedralChowRing E`.
- `Matroid.tautologicalChernQuot_top_mul_sub_eq_zero`: vanishing of
  $c_{n - (r + 1)}(\mathcal{Q}_M) \cdot \bigl(c_r(\mathcal{S}_M^\vee) -
  c_r(\mathcal{S}_{(M / \{e\}) \oplus U_{0,1}}^\vee)\bigr)$ in `PermutohedralChowRing E`.
- `Matroid.tropicalCriticalSet`, `Matroid.tropicalCriticalSet_def`,
  `Matroid.mem_tropicalCriticalSet_iff`: tropical Bergman critical intersection
  $\Sigma_{(M, e)} \cap (w - \Sigma_{(M / \{e\})^*})$.
- `Matroid.tautologicalChern_unifOn_fin2_one_witness`,
  `Matroid.tropicalCriticalSet_eq_empty_of_isColoop_rank_two`,
  `Matroid.tropicalCriticalSet_eq_empty_of_isLoop`: base case on $U_{1, 2}$ and sharpness
  counterexamples refuting nonemptiness when the non-coloop or non-loop hypothesis is omitted.
-/

@[expose] public section

namespace Matroid

/-! ### 1. Lexicographically First Basis and Contraction-Plus-Loop -/

section LexFirstBasis

/-- The lexicographically first basis (Rado–Edmonds greedy basis) of a matroid `M` on a linearly
ordered type `E` with respect to `σ : Equiv.Perm E`, consisting of those `e ∈ M.E` not spanned by
strictly earlier elements in the ordering `σ.symm`. -/
def lexFirstBasis {E : Type*} [LinearOrder E] (M : Matroid E) (σ : Equiv.Perm E) : Set E :=
  {e : E | e ∈ M.E ∧ e ∉ M.closure {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e}}

/-- Definitional unfolding of `Matroid.lexFirstBasis`. -/
lemma lexFirstBasis_def {E : Type*} [LinearOrder E] (M : Matroid E) (σ : Equiv.Perm E) :
    M.lexFirstBasis σ =
      {e : E | e ∈ M.E ∧ e ∉ M.closure {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e}} := rfl

/-- Membership characterization for `Matroid.lexFirstBasis`. -/
@[simp, grind =]
lemma mem_lexFirstBasis_iff {E : Type*} [LinearOrder E] {M : Matroid E} {σ : Equiv.Perm E}
    {e : E} :
    e ∈ M.lexFirstBasis σ ↔
      e ∈ M.E ∧ e ∉ M.closure {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e} := Iff.rfl

/-- Every element of `M.lexFirstBasis σ` belongs to `M.E`. -/
lemma lexFirstBasis_subset_ground {E : Type*} [LinearOrder E] (M : Matroid E) (σ : Equiv.Perm E) :
    M.lexFirstBasis σ ⊆ M.E :=
  fun _ h ↦ h.1

/-- Finite-set version of `Matroid.lexFirstBasis` when `E` is finite. -/
noncomputable def lexFirstBasisFinset {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (σ : Equiv.Perm E) : Finset E :=
  (Set.toFinite (M.lexFirstBasis σ)).toFinset

/-- Coercion of `M.lexFirstBasisFinset σ` to `Set E`. -/
@[simp, grind =]
lemma coe_lexFirstBasisFinset {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (σ : Equiv.Perm E) :
    (M.lexFirstBasisFinset σ : Set E) = M.lexFirstBasis σ :=
  Set.Finite.coe_toFinset _

/-- Membership characterization for `Matroid.lexFirstBasisFinset`. -/
@[simp, grind =]
lemma mem_lexFirstBasisFinset_iff {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} {σ : Equiv.Perm E} {e : E} :
    e ∈ M.lexFirstBasisFinset σ ↔ e ∈ M.lexFirstBasis σ :=
  Set.Finite.mem_toFinset _

/-- For every permutation `σ : Equiv.Perm E` on a finite linearly ordered ground set
`M.E = Set.univ`, `M.lexFirstBasis σ` is a basis of `M`. -/
theorem lexFirstBasis_isBase {E : Type*} [Finite E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (σ : Equiv.Perm E) :
    M.IsBase (M.lexFirstBasis σ) := by
  classical
  have := Fintype.ofFinite E
  have hind : M.Indep (M.lexFirstBasis σ) := by
    rw [indep_iff_not_dep, and_iff_left (M.lexFirstBasis_subset_ground σ)]
    intro hdep
    obtain ⟨C, hCB, hC⟩ := hdep.exists_isCircuit_subset
    let Cfin : Finset E := hC.finite.toFinset
    have hCfin_ne : Cfin.Nonempty := hC.finite.toFinset_nonempty.mpr hC.nonempty
    obtain ⟨e, heCfin, hemax⟩ := Finset.exists_max_image Cfin σ.symm hCfin_ne
    have heC : e ∈ C := (hC.finite.mem_toFinset).mp heCfin
    have hsub : C \ {e} ⊆ {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e} := by
      rintro u ⟨huC, hue⟩
      refine ⟨hC.subset_ground huC, ?_⟩
      have hle : σ.symm u ≤ σ.symm e := hemax u ((hC.finite.mem_toFinset).mpr huC)
      exact lt_of_le_of_ne hle fun heq ↦ hue (σ.symm.injective heq)
    have he_cl : e ∈ M.closure {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e} :=
      M.closure_subset_closure hsub (hC.mem_closure_sdiff_singleton_of_mem heC)
    exact (hCB heC).2 he_cl
  let iso : Fin (Fintype.card E) ≃o E := monoEquivOfFin E rfl
  have hspan_all : ∀ (k : ℕ) (hk : k < Fintype.card E),
      σ (iso ⟨k, hk⟩) ∈ M.closure (M.lexFirstBasis σ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      set e : E := σ (iso ⟨k, hk⟩)
      have heE : e ∈ M.E := by rw [hE]; trivial
      by_cases heB : e ∈ M.lexFirstBasis σ
      · exact M.mem_closure_of_mem heB
      · have he_cl : e ∈ M.closure {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e} := by
          by_contra hnot
          exact heB ⟨heE, hnot⟩
        have hsub : {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e} ⊆ M.closure (M.lexFirstBasis σ) := by
          rintro u ⟨_, hlt⟩
          let j : Fin (Fintype.card E) := iso.symm (σ.symm u)
          have hj_lt : j.1 < k := by
            have h1 : iso j = σ.symm u := iso.apply_symm_apply _
            have h2 : σ.symm e = iso ⟨k, hk⟩ := Equiv.symm_apply_apply σ _
            have hlt' : iso j < iso ⟨k, hk⟩ := by rwa [h1, ← h2]
            exact Fin.lt_def.mp (iso.lt_iff_lt.mp hlt')
          have hu_eq : σ (iso ⟨j.1, j.2⟩) = u := by
            have : (⟨j.1, j.2⟩ : Fin (Fintype.card E)) = j := Fin.ext rfl
            rw [this]
            simp [j]
          rw [← hu_eq]
          exact ih j.1 hj_lt j.2
        have hcl2 := M.closure_subset_closure hsub he_cl
        rwa [M.closure_closure] at hcl2
  have hspan : M.Spanning (M.lexFirstBasis σ) := by
    rw [spanning_iff_closure_eq]
    refine Set.Subset.antisymm (M.closure_subset_ground _) fun x _ ↦ ?_
    let k : Fin (Fintype.card E) := iso.symm (σ.symm x)
    have hx_eq : σ (iso ⟨k.1, k.2⟩) = x := by
      have : (⟨k.1, k.2⟩ : Fin (Fintype.card E)) = k := Fin.ext rfl
      rw [this]
      simp [k]
    rw [← hx_eq]
    exact hspan_all k.1 k.2
  exact hind.isBase_of_spanning hspan

/-- The cardinality of `M.lexFirstBasisFinset σ` equals `M.rank` whenever `M.E = Set.univ`. -/
theorem lexFirstBasisFinset_card {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (σ : Equiv.Perm E) :
    (M.lexFirstBasisFinset σ).card = M.rank := by
  have hncard := (lexFirstBasis_isBase hE σ).ncard_eq_rank
  rwa [← coe_lexFirstBasisFinset, Set.ncard_coe_finset] at hncard

/-- The direct sum `(M ／ {e}) ⊕ loopyOn {e}` obtained by contracting `e` and adjoining a loop at
`e`, preserving the ground set `M.E` when `e ∈ M.E`. -/
def contractElemLoopSum {E : Type*} (M : Matroid E) (e : E) : Matroid E :=
  (M ／ {e}).disjointSum (loopyOn {e}) (Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl)

/-- Definitional unfolding of `Matroid.contractElemLoopSum`. -/
lemma contractElemLoopSum_def {E : Type*} (M : Matroid E) (e : E) :
    contractElemLoopSum M e =
      (M ／ {e}).disjointSum (loopyOn {e}) (Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl) :=
  rfl

private lemma contractElemLoopSum_indep_iff_of_ground_eq_univ {E : Type*} {M : Matroid E}
    (hE : M.E = Set.univ) (e : E) (I : Set E) :
    (contractElemLoopSum M e).Indep I ↔ (M ／ {e}).Indep I ∧ e ∉ I := by
  have hdisj : Disjoint (M ／ {e}).E (loopyOn {e}).E :=
    Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl
  change ((M ／ {e}).disjointSum (loopyOn {e}) hdisj).Indep I ↔ (M ／ {e}).Indep I ∧ e ∉ I
  rw [disjointSum_indep_iff, loopyOn_indep_iff, contract_ground, loopyOn_ground, hE]
  refine ⟨fun ⟨hcon, hemp, _⟩ ↦ ?_, fun ⟨hcon, heI⟩ ↦ ?_⟩
  · have heI : e ∉ I := fun heI ↦ by
      have : e ∈ I ∩ {e} := ⟨heI, rfl⟩
      rw [hemp] at this
      exact this
    have hinter : I ∩ (Set.univ \ {e}) = I := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        and_iff_left_iff_imp]
      rintro hu rfl
      exact heI hu
    exact ⟨by rwa [hinter] at hcon, heI⟩
  · have hinter : I ∩ (Set.univ \ {e}) = I := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        and_iff_left_iff_imp]
      rintro hu rfl
      exact heI hu
    have hemp : I ∩ {e} = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro hu rfl
      exact heI hu
    refine ⟨?_, hemp, fun u _ ↦ ?_⟩
    · rwa [hinter]
    · simp

/-- When `M.E = Set.univ`, `contractElemLoopSum M e` also has ground set `Set.univ`. -/
lemma contractElemLoopSum_ground_eq_univ {E : Type*} {M : Matroid E} (hE : M.E = Set.univ) (e : E) :
    (contractElemLoopSum M e).E = Set.univ := by
  have hdisj : Disjoint (M ／ {e}).E (loopyOn {e}).E :=
    Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl
  change ((M ／ {e}).disjointSum (loopyOn {e}) hdisj).E = Set.univ
  rw [disjointSum_ground_eq, contract_ground, loopyOn_ground, hE]
  ext x
  simp

private lemma mem_closure_contractElemLoopSum_iff {E : Type*} {M : Matroid E}
    (hE : M.E = Set.univ) (e x : E) (S : Set E) :
    x ∈ (contractElemLoopSum M e).closure S ↔
      x = e ∨ x ∈ M.closure (insert e (S \ {e})) := by
  have hE' : (contractElemLoopSum M e).E = Set.univ := contractElemLoopSum_ground_eq_univ hE e
  by_cases hxe : x = e
  · subst hxe
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    have hnot_ind : ¬ (contractElemLoopSum M x).Indep {x} := by
      rw [contractElemLoopSum_indep_iff_of_ground_eq_univ hE]
      exact fun ⟨_, hx⟩ ↦ hx rfl
    have hloop : (contractElemLoopSum M x).IsLoop x := by
      rw [← not_isNonloop_iff (by rw [hE']; trivial), ← indep_singleton]
      exact hnot_ind
    exact hloop.mem_closure S
  · have hcon_iff : x ∈ (M ／ {e}).closure (S \ {e}) ↔ x ∈ M.closure (insert e (S \ {e})) := by
      rw [contract_closure_eq, Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left hxe,
        Set.union_singleton]
    rw [← hcon_iff]
    refine ⟨fun hx ↦ Or.inr ?_, ?_⟩
    · obtain ⟨I, hI⟩ := (contractElemLoopSum M e).exists_isBasis S
      have hI_ind' : (contractElemLoopSum M e).Indep I := hI.indep
      have hxI : x ∈ (contractElemLoopSum M e).closure I := by rwa [hI.closure_eq_closure]
      obtain ⟨hIcon, heI⟩ := (contractElemLoopSum_indep_iff_of_ground_eq_univ hE e I).mp hI_ind'
      have hIS₀ : I ⊆ S \ {e} := fun u hu ↦ ⟨hI.subset hu, fun hue ↦ heI (hue ▸ hu)⟩
      have hx_con : x ∈ (M ／ {e}).closure I := by
        rw [hIcon.mem_closure_iff]
        by_cases hx_mem : x ∈ I
        · exact Or.inr hx_mem
        · left
          rw [dep_iff, Set.insert_subset_iff]
          refine ⟨fun hind_con ↦ ?_, by rw [contract_ground, hE]; exact ⟨trivial, hxe⟩,
            hIcon.subset_ground⟩
          have he_ins : e ∉ insert x I := by
            rintro (rfl | huI)
            · exact hxe rfl
            · exact heI huI
          have hind' : (contractElemLoopSum M e).Indep (insert x I) :=
            (contractElemLoopSum_indep_iff_of_ground_eq_univ hE e _).mpr ⟨hind_con, he_ins⟩
          rw [hI_ind'.mem_closure_iff] at hxI
          rcases hxI with hdep | h
          · exact hdep.not_indep hind'
          · exact absurd h hx_mem
      exact (M ／ {e}).closure_subset_closure hIS₀ hx_con
    · rintro (rfl | hx_con)
      · exact absurd rfl hxe
      · obtain ⟨I, hI⟩ := (M ／ {e}).exists_isBasis (S \ {e})
        have hxI : x ∈ (M ／ {e}).closure I := by rwa [hI.closure_eq_closure]
        have heI : e ∉ I := fun heI ↦ (hI.subset heI).2 rfl
        have hI_ind' : (contractElemLoopSum M e).Indep I :=
          (contractElemLoopSum_indep_iff_of_ground_eq_univ hE e I).mpr ⟨hI.indep, heI⟩
        have hx_cl' : x ∈ (contractElemLoopSum M e).closure I := by
          rw [hI_ind'.mem_closure_iff]
          by_cases hx_mem : x ∈ I
          · exact Or.inr hx_mem
          · left
            rw [dep_iff, Set.insert_subset_iff]
            refine ⟨fun hind' ↦ ?_, by rw [hE']; trivial, hI_ind'.subset_ground⟩
            obtain ⟨hind_con, _⟩ :=
              (contractElemLoopSum_indep_iff_of_ground_eq_univ hE e _).mp hind'
            rw [hI.indep.mem_closure_iff] at hxI
            rcases hxI with hdep | h
            · exact hdep.not_indep hind_con
            · exact absurd h hx_mem
        exact (contractElemLoopSum M e).closure_subset_closure
          (hI.subset.trans Set.sdiff_subset) hx_cl'

/-- If `e ∈ M.lexFirstBasisFinset σ` (with `M.E = Set.univ`), then the greedy basis of
`contractElemLoopSum M e` with respect to `σ` is `(M.lexFirstBasisFinset σ).erase e`. -/
theorem lexFirstBasisFinset_contractElemLoopSum_of_mem {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) {σ : Equiv.Perm E} {e : E}
    (he : e ∈ M.lexFirstBasisFinset σ) :
    (contractElemLoopSum M e).lexFirstBasisFinset σ = (M.lexFirstBasisFinset σ).erase e := by
  have hE' : (contractElemLoopSum M e).E = Set.univ := contractElemLoopSum_ground_eq_univ hE e
  have he_not_cl : e ∉ M.closure {u : E | u ∈ M.E ∧ σ.symm u < σ.symm e} :=
    ((mem_lexFirstBasisFinset_iff.mp he)).2
  ext x
  simp only [mem_lexFirstBasisFinset_iff, mem_lexFirstBasis_iff, hE, hE', Set.mem_univ, true_and,
    Finset.mem_erase, mem_closure_contractElemLoopSum_iff hE, not_or]
  by_cases hxe : x = e
  · subst hxe
    simp
  · refine ⟨fun ⟨_, hnot_cl⟩ ↦ ⟨hxe, fun hcl ↦ hnot_cl ?_⟩, fun ⟨_, hnot_cl⟩ ↦ ⟨hxe, fun hcl ↦ ?_⟩⟩
    · exact M.closure_subset_closure (fun u hu ↦ by
        by_cases hue : u = e
        · subst hue; exact Set.mem_insert u _
        · exact Set.mem_insert_of_mem e ⟨hu, hue⟩) hcl
    · by_cases hlt : σ.symm e < σ.symm x
      · have hins : insert e ({u : E | σ.symm u < σ.symm x} \ {e}) =
            {u : E | σ.symm u < σ.symm x} := by
          ext u
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          refine ⟨fun h ↦ ?_, fun hu ↦ if hue : u = e then Or.inl hue else Or.inr ⟨hu, hue⟩⟩
          rcases h with rfl | ⟨hu, _⟩
          · exact hlt
          · exact hu
        rw [hins] at hcl
        exact hnot_cl hcl
      · have hlt_xe : σ.symm x < σ.symm e :=
          lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hxe (σ.symm.injective heq)
        have hsdiff : {u : E | σ.symm u < σ.symm x} \ {e} = {u : E | σ.symm u < σ.symm x} := by
          ext u
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
          rintro hu rfl
          exact lt_asymm hu hlt_xe
        rw [hsdiff] at hcl
        apply he_not_cl
        have hexch : e ∈ M.closure (insert x {u : E | σ.symm u < σ.symm x}) :=
          M.mem_closure_insert hnot_cl hcl
        refine M.closure_subset_closure (fun u hu ↦ ?_) hexch
        rw [hE]
        refine ⟨trivial, ?_⟩
        rcases hu with rfl | hu
        · exact hlt_xe
        · exact lt_trans hu hlt_xe

end LexFirstBasis

/-! ### 2. Equivariant and Ordinary Tautological Chern Classes -/

section TautologicalChern

private noncomputable def powersetCardProdSum {E : Type*} (g : E → MvPolynomial E ℤ)
    (k : ℕ) (S : Finset E) : MvPolynomial E ℤ :=
  (Finset.powersetCard k S).sum fun s ↦ ∏ x ∈ s, g x

private lemma powersetCardProdSum_insert_sub_insert {E : Type*} [DecidableEq E]
    (g : E → MvPolynomial E ℤ) (k : ℕ) {S : Finset E} {u v : E} (hu : u ∉ S) (hv : v ∉ S) :
    ∃ Q : MvPolynomial E ℤ,
      powersetCardProdSum g k (insert u S) - powersetCardProdSum g k (insert v S) =
        (g u - g v) * Q := by
  cases k with
  | zero =>
    refine ⟨0, ?_⟩
    simp [powersetCardProdSum]
  | succ m =>
    refine ⟨powersetCardProdSum g m S, ?_⟩
    have hins : ∀ {w : E}, w ∉ S →
        powersetCardProdSum g (m + 1) (insert w S) =
          powersetCardProdSum g (m + 1) S + g w * powersetCardProdSum g m S := by
      intro w hw
      dsimp only [powersetCardProdSum]
      rw [Finset.powersetCard_succ_insert hw, Finset.sum_union]
      · rw [Finset.sum_image, Finset.mul_sum]
        · congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hws : w ∉ s := fun hmem ↦ hw ((Finset.mem_powersetCard.mp hs).1 hmem)
          rw [Finset.prod_insert hws]
        · intro s₁ _ s₂ _ h_eq
          have hw1 : w ∉ s₁ := fun hmem ↦ hw ((Finset.mem_powersetCard.mp ‹_›).1 hmem)
          have hw2 : w ∉ s₂ := fun hmem ↦ hw ((Finset.mem_powersetCard.mp ‹_›).1 hmem)
          have h1 := congrArg (fun t : Finset E ↦ t.erase w) h_eq
          simpa [Finset.erase_insert hw1, Finset.erase_insert hw2] using h1
      · refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht2
        exact hw ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self w s))
    rw [hins hu, hins hv]
    ring

private lemma lexFirstBasisFinset_mem_iff_mul_swap_of_covBy {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (σ : Equiv.Perm E) {a b : E} (hab : CovBy a b) {w : E}
    (hwu : w ≠ σ a) (hwv : w ≠ σ b) :
    w ∈ M.lexFirstBasisFinset σ ↔ w ∈ M.lexFirstBasisFinset (σ * Equiv.swap a b) := by
  let σ' := σ * Equiv.swap a b
  have hsymm_w : σ'.symm w = σ.symm w := by
    dsimp only [σ']
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    have hwa : σ.symm w ≠ a := fun h ↦ hwu (σ.symm.injective (by simp [h]))
    have hwb : σ.symm w ≠ b := fun h ↦ hwv (σ.symm.injective (by simp [h]))
    exact Equiv.swap_apply_of_ne_of_ne hwa hwb
  have hwa : σ.symm w ≠ a := fun h ↦ hwu (σ.symm.injective (by simp [h]))
  have hwb : σ.symm w ≠ b := fun h ↦ hwv (σ.symm.injective (by simp [h]))
  have hcov_lt : a < σ.symm w ↔ b < σ.symm w := by
    refine ⟨fun hac ↦ ?_, fun hbc ↦ lt_trans hab.lt hbc⟩
    rcases lt_trichotomy b (σ.symm w) with hbc | heq | hcb
    · exact hbc
    · exact absurd heq.symm hwb
    · exact absurd hcb (hab.2 hac)
  have hset : {u : E | u ∈ M.E ∧ σ.symm u < σ.symm w} =
      {u : E | u ∈ M.E ∧ σ'.symm u < σ'.symm w} := by
    ext z
    simp only [Set.mem_ofPred_eq, hsymm_w, and_congr_right_iff]
    intro _
    by_cases hzu : z = σ a
    · subst hzu
      have hz1 : σ.symm (σ a) = a := Equiv.symm_apply_apply σ a
      have hz2 : σ'.symm (σ a) = b := by
        dsimp only [σ']
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_swap,
          Equiv.swap_apply_left]
      rw [hz1, hz2]
      exact hcov_lt
    · by_cases hzv : z = σ b
      · subst hzv
        have hz1 : σ.symm (σ b) = b := Equiv.symm_apply_apply σ b
        have hz2 : σ'.symm (σ b) = a := by
          dsimp only [σ']
          rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_swap,
            Equiv.swap_apply_right]
        rw [hz1, hz2]
        exact hcov_lt.symm
      · have hz_eq : σ'.symm z = σ.symm z := by
          dsimp only [σ']
          rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
          have hza : σ.symm z ≠ a := fun h ↦ hzu (σ.symm.injective (by simp [h]))
          have hzb : σ.symm z ≠ b := fun h ↦ hzv (σ.symm.injective (by simp [h]))
          exact Equiv.swap_apply_of_ne_of_ne hza hzb
        rw [hz_eq]
  simp only [mem_lexFirstBasisFinset_iff, mem_lexFirstBasis_iff, σ', hset]

private lemma lexFirstBasisFinset_wall_cases {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (σ : Equiv.Perm E) {a b : E} (hab : CovBy a b) :
    let u := σ a
    let v := σ b
    let B := M.lexFirstBasisFinset σ
    let B' := M.lexFirstBasisFinset (σ * Equiv.swap a b)
    B' = B ∨ ∃ S₀ : Finset E, u ∉ S₀ ∧ v ∉ S₀ ∧
      ((B = insert u S₀ ∧ B' = insert v S₀) ∨ (B = insert v S₀ ∧ B' = insert u S₀)) := by
  classical
  intro u v B B'
  have huv : u ≠ v := fun h ↦ hab.ne (σ.injective h)
  have hvu : v ≠ u := huv.symm
  have houtside : ∀ w : E, w ≠ u → w ≠ v → (w ∈ B ↔ w ∈ B') :=
    fun w hwu hwv ↦ lexFirstBasisFinset_mem_iff_mul_swap_of_covBy M σ hab hwu hwv
  let S₀ : Finset E := (B.erase u).erase v
  have huS₀ : u ∉ S₀ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hvS₀ : v ∉ S₀ := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hS₀_eq : (B'.erase u).erase v = S₀ := by
    ext w
    simp only [S₀, Finset.mem_erase]
    exact ⟨fun ⟨hwv, hwu, hwB'⟩ ↦ ⟨hwv, hwu, (houtside w hwu hwv).mpr hwB'⟩,
      fun ⟨hwv, hwu, hwB⟩ ↦ ⟨hwv, hwu, (houtside w hwu hwv).mp hwB⟩⟩
  have hcard : B.card = B'.card :=
    (lexFirstBasisFinset_card hE σ).trans (lexFirstBasisFinset_card hE _).symm
  by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
  · have hB_eq : B = insert u (insert v S₀) := by
      ext w
      simp only [S₀, Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [huB]
      · by_cases hwv : w = v
        · subst hwv; simp [hvB]
        · simp [hwu, hwv]
    have hcard_B : B.card = S₀.card + 2 := by
      rw [hB_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvS₀]
      simp only [Finset.mem_insert, not_or]
      exact ⟨huv, huS₀⟩
    have huB' : u ∈ B' := by
      by_contra hnot
      have hsub : B' ⊆ insert v S₀ := by
        intro w hw
        by_cases hwv : w = v
        · exact Finset.mem_insert.mpr (Or.inl hwv)
        · have hwu : w ≠ u := fun h ↦ hnot (h ▸ hw)
          exact Finset.mem_insert_of_mem ((houtside w hwu hwv).mpr hw |> fun hwB ↦
            Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwB⟩⟩)
      have hle := Finset.card_le_card hsub
      have hcard_ins : (insert v S₀).card = S₀.card + 1 := Finset.card_insert_of_notMem hvS₀
      omega
    have hvB' : v ∈ B' := by
      by_contra hnot
      have hsub : B' ⊆ insert u S₀ := by
        intro w hw
        by_cases hwu : w = u
        · exact Finset.mem_insert.mpr (Or.inl hwu)
        · have hwv : w ≠ v := fun h ↦ hnot (h ▸ hw)
          exact Finset.mem_insert_of_mem ((houtside w hwu hwv).mpr hw |> fun hwB ↦
            Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwB⟩⟩)
      have hle := Finset.card_le_card hsub
      have hcard_ins : (insert u S₀).card = S₀.card + 1 := Finset.card_insert_of_notMem huS₀
      omega
    left
    ext w
    by_cases hwu : w = u
    · subst hwu; simp [huB, huB']
    · by_cases hwv : w = v
      · subst hwv; simp [hvB, hvB']
      · exact (houtside w hwu hwv).symm
  · have hB_eq : B = insert u S₀ := by
      ext w
      simp only [S₀, Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [huB]
      · by_cases hwv : w = v
        · subst hwv
          simp only [hvB, ne_eq, not_true_eq_false, false_and, or_false]
          exact ⟨False.elim, fun h ↦ hwu h⟩
        · simp [hwu, hwv]
    have hcard_B : B.card = S₀.card + 1 := by
      rw [hB_eq, Finset.card_insert_of_notMem huS₀]
    by_cases huB' : u ∈ B'
    · have hvB' : v ∉ B' := by
        intro hvB'
        have hsub : insert u (insert v S₀) ⊆ B' := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact huB'
          · rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hvB'
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS₀_eq ▸ hw))
        have hle := Finset.card_le_card hsub
        have hcard_ins : (insert u (insert v S₀)).card = S₀.card + 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvS₀]
          simp only [Finset.mem_insert, not_or]
          exact ⟨huv, huS₀⟩
        omega
      left
      ext w
      by_cases hwu : w = u
      · subst hwu; simp [huB, huB']
      · by_cases hwv : w = v
        · subst hwv; simp [hvB, hvB']
        · exact (houtside w hwu hwv).symm
    · have hvB' : v ∈ B' := by
        by_contra hvB'
        have hsub : B' ⊆ S₀ := by
          intro w hw
          have hwu : w ≠ u := fun h ↦ huB' (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hvB' (h ▸ hw)
          exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, (houtside w hwu hwv).mpr hw⟩⟩
        have hle := Finset.card_le_card hsub
        omega
      right
      refine ⟨S₀, huS₀, hvS₀, Or.inl ⟨hB_eq, ?_⟩⟩
      ext w
      simp only [S₀, Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu
        simp only [huB', ne_eq, not_true_eq_false, false_and, and_false, or_false]
        exact ⟨False.elim, fun h ↦ huv h⟩
      · by_cases hwv : w = v
        · subst hwv; simp [hvB']
        · exact ⟨fun hwB' ↦ Or.inr ⟨hwv, hwu, (houtside w hwu hwv).mpr hwB'⟩,
            fun h ↦ by
              rcases h with rfl | ⟨_, _, hwB⟩
              · exact hvB'
              · exact (houtside w hwu hwv).mp hwB⟩
  · have hB_eq : B = insert v S₀ := by
      ext w
      simp only [S₀, Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu
        simp only [huB, ne_eq, not_true_eq_false, and_false, or_false]
        exact ⟨False.elim, fun h ↦ huv h⟩
      · by_cases hwv : w = v
        · subst hwv; simp [hvB]
        · simp [hwu, hwv]
    have hcard_B : B.card = S₀.card + 1 := by
      rw [hB_eq, Finset.card_insert_of_notMem hvS₀]
    by_cases hvB' : v ∈ B'
    · have huB' : u ∉ B' := by
        intro huB'
        have hsub : insert u (insert v S₀) ⊆ B' := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact huB'
          · rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hvB'
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS₀_eq ▸ hw))
        have hle := Finset.card_le_card hsub
        have hcard_ins : (insert u (insert v S₀)).card = S₀.card + 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvS₀]
          simp only [Finset.mem_insert, not_or]
          exact ⟨huv, huS₀⟩
        omega
      left
      ext w
      by_cases hwu : w = u
      · subst hwu; simp [huB, huB']
      · by_cases hwv : w = v
        · subst hwv; simp [hvB, hvB']
        · exact (houtside w hwu hwv).symm
    · have huB' : u ∈ B' := by
        by_contra huB'
        have hsub : B' ⊆ S₀ := by
          intro w hw
          have hwu : w ≠ u := fun h ↦ huB' (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hvB' (h ▸ hw)
          exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, (houtside w hwu hwv).mpr hw⟩⟩
        have hle := Finset.card_le_card hsub
        omega
      right
      refine ⟨S₀, huS₀, hvS₀, Or.inr ⟨hB_eq, ?_⟩⟩
      ext w
      simp only [S₀, Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [huB']
      · by_cases hwv : w = v
        · subst hwv
          simp only [hvB', ne_eq, not_true_eq_false, false_and, or_false]
          exact ⟨False.elim, fun h ↦ hwu h⟩
        · exact ⟨fun hwB' ↦ Or.inr ⟨hwv, hwu, (houtside w hwu hwv).mpr hwB'⟩,
            fun h ↦ by
              rcases h with rfl | ⟨_, _, hwB⟩
              · exact huB'
              · exact (houtside w hwu hwv).mp hwB⟩
  · have hB_eq : B = S₀ := by
      ext w
      simp only [S₀, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [huB]
      · by_cases hwv : w = v
        · subst hwv; simp [hvB]
        · simp [hwu, hwv]
    have huB' : u ∉ B' := by
      intro huB'
      have hsub : insert u S₀ ⊆ B' := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact huB'
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS₀_eq ▸ hw))
      have hle := Finset.card_le_card hsub
      have hcard_ins : (insert u S₀).card = S₀.card + 1 := Finset.card_insert_of_notMem huS₀
      rw [hB_eq] at hcard
      omega
    have hvB' : v ∉ B' := by
      intro hvB'
      have hsub : insert v S₀ ⊆ B' := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hvB'
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS₀_eq ▸ hw))
      have hle := Finset.card_le_card hsub
      have hcard_ins : (insert v S₀).card = S₀.card + 1 := Finset.card_insert_of_notMem hvS₀
      rw [hB_eq] at hcard
      omega
    left
    ext w
    by_cases hwu : w = u
    · subst hwu; simp [huB, huB']
    · by_cases hwv : w = v
      · subst hwv; simp [hvB, hvB']
      · exact (houtside w hwu hwv).symm

/-- Chamber-wise polynomial defining the `i`-th torus-equivariant tautological Chern class
$c_i^T(\mathcal{S}_M^\vee)$: on chamber `σ`, the `i`-th elementary symmetric polynomial in the
variables `MvPolynomial.X k` for `k ∈ M.lexFirstBasisFinset σ`. -/
noncomputable def equivTautologicalChernDualSubRaw {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (i : ℕ) (σ : Equiv.Perm E) : MvPolynomial E ℤ :=
  (Finset.powersetCard i (M.lexFirstBasisFinset σ)).sum fun s ↦ ∏ k ∈ s, MvPolynomial.X k

/-- Definitional unfolding of `Matroid.equivTautologicalChernDualSubRaw`. -/
lemma equivTautologicalChernDualSubRaw_def {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (i : ℕ) (σ : Equiv.Perm E) :
    equivTautologicalChernDualSubRaw M i σ =
      (Finset.powersetCard i (M.lexFirstBasisFinset σ)).sum fun s ↦ ∏ k ∈ s, MvPolynomial.X k :=
  rfl

/-- Chamber-wise polynomial defining the `j`-th torus-equivariant tautological Chern class
$c_j^T(\mathcal{Q}_M)$: on chamber `σ`, the `j`-th elementary symmetric polynomial in the negated
variables `-MvPolynomial.X l` for `l ∈ Finset.univ \ M.lexFirstBasisFinset σ`. -/
noncomputable def equivTautologicalChernQuotRaw {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (j : ℕ) (σ : Equiv.Perm E) : MvPolynomial E ℤ :=
  (Finset.powersetCard j (Finset.univ \ M.lexFirstBasisFinset σ)).sum fun s ↦
    ∏ l ∈ s, (-MvPolynomial.X l)

/-- Definitional unfolding of `Matroid.equivTautologicalChernQuotRaw`. -/
lemma equivTautologicalChernQuotRaw_def {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (j : ℕ) (σ : Equiv.Perm E) :
    equivTautologicalChernQuotRaw M j σ =
      (Finset.powersetCard j (Finset.univ \ M.lexFirstBasisFinset σ)).sum fun s ↦
        ∏ l ∈ s, (-MvPolynomial.X l) := rfl

/-- When `M.E = Set.univ`, the chamber-wise polynomials `equivTautologicalChernDualSubRaw M i`
satisfy the permutohedral wall-crossing condition and define an element of
`Toric.permutohedralEquivChowSubring E`. -/
theorem equivTautologicalChernDualSub_mem {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (i : ℕ) :
    equivTautologicalChernDualSubRaw M i ∈ Toric.permutohedralEquivChowSubring E := by
  classical
  rw [Toric.mem_permutohedralEquivChowSubring_iff_swap]
  intro σ a b hab
  rcases lexFirstBasisFinset_wall_cases hE σ hab with hsame | ⟨S₀, huS₀, hvS₀, hswap⟩
  · change (MvPolynomial.X (σ a) - MvPolynomial.X (σ b)) ∣
      (powersetCardProdSum MvPolynomial.X i (M.lexFirstBasisFinset σ) -
        powersetCardProdSum MvPolynomial.X i (M.lexFirstBasisFinset (σ * Equiv.swap a b)))
    rw [hsame, sub_self]
    exact dvd_zero _
  · rcases hswap with ⟨hB, hB'⟩ | ⟨hB, hB'⟩
    · obtain ⟨Q, hQ⟩ := powersetCardProdSum_insert_sub_insert MvPolynomial.X i huS₀ hvS₀
      change (MvPolynomial.X (σ a) - MvPolynomial.X (σ b)) ∣
        (powersetCardProdSum MvPolynomial.X i (M.lexFirstBasisFinset σ) -
          powersetCardProdSum MvPolynomial.X i (M.lexFirstBasisFinset (σ * Equiv.swap a b)))
      rw [hB, hB', hQ]
      exact ⟨Q, rfl⟩
    · obtain ⟨Q, hQ⟩ := powersetCardProdSum_insert_sub_insert MvPolynomial.X i huS₀ hvS₀
      change (MvPolynomial.X (σ a) - MvPolynomial.X (σ b)) ∣
        (powersetCardProdSum MvPolynomial.X i (M.lexFirstBasisFinset σ) -
          powersetCardProdSum MvPolynomial.X i (M.lexFirstBasisFinset (σ * Equiv.swap a b)))
      rw [hB, hB']
      exact ⟨-Q, by rw [← neg_sub, hQ]; ring⟩

/-- When `M.E = Set.univ`, the chamber-wise polynomials `equivTautologicalChernQuotRaw M j`
satisfy the permutohedral wall-crossing condition and define an element of
`Toric.permutohedralEquivChowSubring E`. -/
theorem equivTautologicalChernQuot_mem {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (j : ℕ) :
    equivTautologicalChernQuotRaw M j ∈ Toric.permutohedralEquivChowSubring E := by
  classical
  rw [Toric.mem_permutohedralEquivChowSubring_iff_swap]
  intro σ a b hab
  have huv : σ a ≠ σ b := fun h ↦ hab.ne (σ.injective h)
  let g : E → MvPolynomial E ℤ := fun x ↦ -MvPolynomial.X x
  rcases lexFirstBasisFinset_wall_cases hE σ hab with hsame | ⟨S₀, huS₀, hvS₀, hswap⟩
  · change (MvPolynomial.X (σ a) - MvPolynomial.X (σ b)) ∣
      (powersetCardProdSum g j (Finset.univ \ M.lexFirstBasisFinset σ) -
        powersetCardProdSum g j (Finset.univ \ M.lexFirstBasisFinset (σ * Equiv.swap a b)))
    rw [hsame, sub_self]
    exact dvd_zero _
  · let T₀ : Finset E := ((Finset.univ \ S₀).erase (σ a)).erase (σ b)
    have huT₀ : σ a ∉ T₀ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hvT₀ : σ b ∉ T₀ := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hcompl_ins : ∀ {w₁ w₂ : E},
        ((w₁ = σ a ∧ w₂ = σ b) ∨ (w₁ = σ b ∧ w₂ = σ a)) → w₁ ∉ S₀ → w₂ ∉ S₀ →
          Finset.univ \ insert w₁ S₀ = insert w₂ T₀ := by
      intro w₁ w₂ hw_pair _ hw2S
      have hdiff_erase : Finset.univ \ insert w₁ S₀ = (Finset.univ \ S₀).erase w₁ := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
          Finset.mem_erase, not_or]
      have hw2_mem : w₂ ∈ (Finset.univ \ S₀).erase w₁ := by
        rw [Finset.mem_erase, Finset.mem_sdiff]
        rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨huv.symm, Finset.mem_univ _, hw2S⟩
        · exact ⟨huv, Finset.mem_univ _, hw2S⟩
      rw [hdiff_erase, ← Finset.insert_erase hw2_mem]
      congr 1
      rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext z
        simp only [T₀, Finset.mem_erase]
        tauto
    rcases hswap with ⟨hB, hB'⟩ | ⟨hB, hB'⟩
    · obtain ⟨Q, hQ⟩ := powersetCardProdSum_insert_sub_insert g j hvT₀ huT₀
      change (MvPolynomial.X (σ a) - MvPolynomial.X (σ b)) ∣
        (powersetCardProdSum g j (Finset.univ \ M.lexFirstBasisFinset σ) -
          powersetCardProdSum g j (Finset.univ \ M.lexFirstBasisFinset (σ * Equiv.swap a b)))
      rw [hB, hB', hcompl_ins (Or.inl ⟨rfl, rfl⟩) huS₀ hvS₀,
        hcompl_ins (Or.inr ⟨rfl, rfl⟩) hvS₀ huS₀, hQ]
      refine ⟨Q, ?_⟩
      dsimp only [g]
      ring
    · obtain ⟨Q, hQ⟩ := powersetCardProdSum_insert_sub_insert g j huT₀ hvT₀
      change (MvPolynomial.X (σ a) - MvPolynomial.X (σ b)) ∣
        (powersetCardProdSum g j (Finset.univ \ M.lexFirstBasisFinset σ) -
          powersetCardProdSum g j (Finset.univ \ M.lexFirstBasisFinset (σ * Equiv.swap a b)))
      rw [hB, hB', hcompl_ins (Or.inr ⟨rfl, rfl⟩) hvS₀ huS₀,
        hcompl_ins (Or.inl ⟨rfl, rfl⟩) huS₀ hvS₀, hQ]
      refine ⟨-Q, ?_⟩
      dsimp only [g]
      ring

/-- The `i`-th torus-equivariant tautological Chern class $c_i^T(\mathcal{S}_M^\vee)$ in
`Toric.PermutohedralEquivChowRing E` (defaulting to `0` if `M.E ≠ Set.univ`). -/
noncomputable def equivTautologicalChernDualSub {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (i : ℕ) : Toric.PermutohedralEquivChowRing E :=
  if hE : M.E = Set.univ then
    ⟨equivTautologicalChernDualSubRaw M i, equivTautologicalChernDualSub_mem hE i⟩
  else 0

/-- Chamber evaluation of `equivTautologicalChernDualSub` when `M.E = Set.univ`. -/
@[simp, grind =]
lemma equivTautologicalChernDualSub_apply_coe {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (i : ℕ) (σ : Equiv.Perm E) :
    (equivTautologicalChernDualSub M i).1 σ = equivTautologicalChernDualSubRaw M i σ := by
  simp [equivTautologicalChernDualSub, hE]

/-- The `j`-th torus-equivariant tautological Chern class $c_j^T(\mathcal{Q}_M)$ in
`Toric.PermutohedralEquivChowRing E` (defaulting to `0` if `M.E ≠ Set.univ`). -/
noncomputable def equivTautologicalChernQuot {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (j : ℕ) : Toric.PermutohedralEquivChowRing E :=
  if hE : M.E = Set.univ then
    ⟨equivTautologicalChernQuotRaw M j, equivTautologicalChernQuot_mem hE j⟩
  else 0

/-- Chamber evaluation of `equivTautologicalChernQuot` when `M.E = Set.univ`. -/
@[simp, grind =]
lemma equivTautologicalChernQuot_apply_coe {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (j : ℕ) (σ : Equiv.Perm E) :
    (equivTautologicalChernQuot M j).1 σ = equivTautologicalChernQuotRaw M j σ := by
  simp [equivTautologicalChernQuot, hE]

/-- The `i`-th ordinary tautological Chern class $c_i(\mathcal{S}_M^\vee)$ in
`Toric.PermutohedralChowRing E`, obtained by projecting `equivTautologicalChernDualSub M i`
via `Toric.mkPermutohedralChow E`. -/
noncomputable def tautologicalChernDualSub {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (i : ℕ) : Toric.PermutohedralChowRing E :=
  Toric.mkPermutohedralChow E (equivTautologicalChernDualSub M i)

/-- Definitional unfolding of `Matroid.tautologicalChernDualSub`. -/
lemma tautologicalChernDualSub_def {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (i : ℕ) :
    tautologicalChernDualSub M i =
      Toric.mkPermutohedralChow E (equivTautologicalChernDualSub M i) := rfl

/-- The `j`-th ordinary tautological Chern class $c_j(\mathcal{Q}_M)$ in
`Toric.PermutohedralChowRing E`, obtained by projecting `equivTautologicalChernQuot M j`
via `Toric.mkPermutohedralChow E`. -/
noncomputable def tautologicalChernQuot {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (j : ℕ) : Toric.PermutohedralChowRing E :=
  Toric.mkPermutohedralChow E (equivTautologicalChernQuot M j)

/-- Definitional unfolding of `Matroid.tautologicalChernQuot`. -/
lemma tautologicalChernQuot_def {E : Type*} [Fintype E] [LinearOrder E]
    (M : Matroid E) (j : ℕ) :
    tautologicalChernQuot M j =
      Toric.mkPermutohedralChow E (equivTautologicalChernQuot M j) := rfl

end TautologicalChern

/-! ### 3. standard Lean axioms Divisibility and Chow Vanishing Key Lemma -/

section DivisibilityVanishing

private lemma powersetCard_card_sub_one_eq_image_erase {E : Type*} [DecidableEq E]
    (B : Finset E) {r : ℕ} (hr : B.card = r + 1) :
    Finset.powersetCard r B = B.image (fun i ↦ B.erase i) := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  refine ⟨fun ⟨hsB, hscard⟩ ↦ ?_, ?_⟩
  · have hdiff_card : (B \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsB]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiff_card
    have hiB : i ∈ B := (Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)).1
    refine ⟨i, hiB, ?_⟩
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_erase.mpr ⟨fun hxi ↦ ?_, hsB hx⟩⟩
    · by_contra hxs
      have hx_diff : x ∈ B \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxs⟩
      rw [hi, Finset.mem_singleton] at hx_diff
      exact Finset.ne_of_mem_erase hx hx_diff
    · have : x ∈ B \ s := by rw [hi]; exact Finset.mem_singleton.mpr hxi
      exact (Finset.mem_sdiff.mp this).2 hx
  · rintro ⟨i, hiB, rfl⟩
    exact ⟨Finset.erase_subset i B, by rw [Finset.card_erase_of_mem hiB, hr]; omega⟩

private lemma injOn_erase_finset {E : Type*} [DecidableEq E] (B : Finset E) :
    Set.InjOn (fun i ↦ B.erase i) (B : Set E) := by
  intro i hi j hj heq
  dsimp only at heq
  by_contra hij
  have hi_mem : i ∈ B.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  rw [← heq] at hi_mem
  exact (Finset.mem_erase.mp hi_mem).1 rfl

private lemma neg_X_dvd_prod_of_mem {E : Type*} (e : E) :
    ∀ (S : Finset E), e ∈ S →
      (-MvPolynomial.X e : MvPolynomial E ℤ) ∣ ∏ l ∈ S, (-MvPolynomial.X l) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro he_ins
    rw [Finset.prod_insert ha]
    rcases Finset.mem_insert.mp he_ins with rfl | hes
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hes) _

/-- **Tautological Chern Divisibility-Vanishing Identity**: for any matroid `M` on a finite
linearly ordered ground set `M.E = Set.univ` of rank `r + 1` and any element `e : E`,
`tautologicalChernQuot M (Fintype.card E - (r + 1)) *
  (tautologicalChernDualSub M r - tautologicalChernDualSub (contractElemLoopSum M e) r) = 0`
in `Toric.PermutohedralChowRing E`. -/
theorem tautologicalChernQuot_top_mul_sub_eq_zero {E : Type*} [Fintype E] [LinearOrder E]
    {M : Matroid E} (hE : M.E = Set.univ) (e : E) {r : ℕ} (hrk : M.rank = r + 1) :
    tautologicalChernQuot M (Fintype.card E - (r + 1)) *
      (tautologicalChernDualSub M r - tautologicalChernDualSub (contractElemLoopSum M e) r) =
      0 := by
  classical
  rw [tautologicalChernQuot_def, tautologicalChernDualSub_def, tautologicalChernDualSub_def,
    ← map_sub, ← map_mul]
  refine Toric.mkPermutohedralChow_eq_zero_of_forall_X_dvd _ e fun σ ↦ ?_
  have hE' : (contractElemLoopSum M e).E = Set.univ := contractElemLoopSum_ground_eq_univ hE e
  rw [Toric.PermutohedralEquivChowRing.mul_apply_coe,
    Toric.PermutohedralEquivChowRing.sub_apply_coe,
    equivTautologicalChernQuot_apply_coe hE,
    equivTautologicalChernDualSub_apply_coe hE,
    equivTautologicalChernDualSub_apply_coe hE']
  let B := M.lexFirstBasisFinset σ
  have hBcard : B.card = r + 1 := (lexFirstBasisFinset_card hE σ).trans hrk
  by_cases heB : e ∈ B
  · refine dvd_mul_of_dvd_right ?_ _
    dsimp only [equivTautologicalChernDualSubRaw]
    rw [lexFirstBasisFinset_contractElemLoopSum_of_mem hE heB]
    have hBe_card : (B.erase e).card = r := by rw [Finset.card_erase_of_mem heB, hBcard]; omega
    have hpow_Be : Finset.powersetCard r (B.erase e) = {B.erase e} := by
      rw [← hBe_card, Finset.powersetCard_self]
    rw [hpow_Be, Finset.sum_singleton, powersetCard_card_sub_one_eq_image_erase B hBcard,
      Finset.sum_image (injOn_erase_finset B), ← Finset.add_sum_erase B _ heB,
      add_sub_cancel_left]
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hie : e ≠ i := (Finset.mem_erase.mp hi).1.symm
    have he_erase : e ∈ B.erase i := Finset.mem_erase.mpr ⟨hie, heB⟩
    exact Finset.dvd_prod_of_mem _ he_erase
  · refine dvd_mul_of_dvd_left ?_ _
    dsimp only [equivTautologicalChernQuotRaw]
    have hcompl_card : (Finset.univ \ B).card = Fintype.card E - (r + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hBcard]
    have hpow_compl : Finset.powersetCard (Fintype.card E - (r + 1)) (Finset.univ \ B) =
        {Finset.univ \ B} := by
      rw [← hcompl_card, Finset.powersetCard_self]
    rw [hpow_compl, Finset.sum_singleton]
    have he_compl : e ∈ Finset.univ \ B :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heB⟩
    exact neg_dvd.mp (neg_X_dvd_prod_of_mem e (Finset.univ \ B) he_compl)

end DivisibilityVanishing

/-! ### 4. Tropical Critical Intersection Locus -/

section TropicalCritical

/-- The tropical critical intersection set $\Sigma_{(M, e)} \cap (w - \Sigma_{(M / \{e\})^*})$ in
$\mathbb{R}^{\{a \in E \mid a \ne e\}}$ associated with a matroid `M`, a basepoint `e : E`, and a
translation weight vector `w : {a : E // a ≠ e} → ℝ`. -/
def tropicalCriticalSet {E : Type*} (M : Matroid E) (e : E)
    (w : {a : E // a ≠ e} → ℝ) : Set ({a : E // a ≠ e} → ℝ) :=
  {x | x ∈ M.affineBergmanSupport e ∧
    w - x ∈ (((M ／ {e})✶).comap (Subtype.val : {a : E // a ≠ e} → E)).bergmanSupport}

/-- Definitional unfolding of `Matroid.tropicalCriticalSet`. -/
lemma tropicalCriticalSet_def {E : Type*} (M : Matroid E) (e : E)
    (w : {a : E // a ≠ e} → ℝ) :
    tropicalCriticalSet M e w =
      {x | x ∈ M.affineBergmanSupport e ∧
        w - x ∈ (((M ／ {e})✶).comap (Subtype.val : {a : E // a ≠ e} → E)).bergmanSupport} := rfl

/-- Membership characterization for `Matroid.tropicalCriticalSet`. -/
@[simp, grind =]
lemma mem_tropicalCriticalSet_iff {E : Type*} {M : Matroid E} {e : E}
    {w x : {a : E // a ≠ e} → ℝ} :
    x ∈ tropicalCriticalSet M e w ↔
      x ∈ M.affineBergmanSupport e ∧
        w - x ∈ (((M ／ {e})✶).comap (Subtype.val : {a : E // a ≠ e} → E)).bergmanSupport := Iff.rfl

end TropicalCritical

/-! ### 5. Base Case and Hypothesis-Sharpness Witnesses -/

section PureZFCWitnesses

private lemma perm_finTwo_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  match h0 : σ 0 with
  | 0 =>
    left
    ext i
    match i with
    | 0 => exact congrArg Fin.val h0
    | 1 =>
      match h1 : σ 1 with
      | 0 => exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      | 1 => rfl
  | 1 =>
    right
    ext i
    match i with
    | 0 => exact congrArg Fin.val h0
    | 1 =>
      match h1 : σ 1 with
      | 0 => rfl
      | 1 => exact absurd (σ.injective (h1.trans h0.symm)) (by decide)

private lemma unifOn_fin2_one_eq_unif :
    unifOn (Set.univ : Set (Fin 2)) 1 = unif 1 2 := by
  ext I
  · simp [unif_def]
  · simp [unif_def]

/-- **standard Lean axioms Base-Case Witness (`U_{1, 2}`)**: on `M = unifOn Set.univ 1` over `Fin 2`
  at `e = 0`,
`M.rank = 1`, `M.crapoBeta = 1`, `0` is neither a loop nor a coloop, the Chow vanishing relation
`tautologicalChernQuot M 1 * (tautologicalChernDualSub M 0 -
tautologicalChernDualSub (contractElemLoopSum M 0) 0) = 0` holds, the Chow product
`tautologicalChernQuot M 1 * tautologicalChernDualSub M 0` is nonzero in
`PermutohedralChowRing (Fin 2)`, and for every `w : {a : Fin 2 // a ≠ 0} → ℝ`,
`tropicalCriticalSet M 0 w = {0}` has cardinality `1 = M.crapoBeta`. -/
theorem tautologicalChern_unifOn_fin2_one_witness :
    let M : Matroid (Fin 2) := unifOn (Set.univ : Set (Fin 2)) 1
    M.rank = 1 ∧ M.crapoBeta = 1 ∧ ¬ M.IsLoop (0 : Fin 2) ∧ ¬ M.IsColoop (0 : Fin 2) ∧
      tautologicalChernQuot M (Fintype.card (Fin 2) - M.rank) *
        (tautologicalChernDualSub M (M.rank - 1) -
          tautologicalChernDualSub (contractElemLoopSum M 0) (M.rank - 1)) = 0 ∧
      tautologicalChernQuot M (Fintype.card (Fin 2) - M.rank) *
        tautologicalChernDualSub M (M.rank - 1) ≠ 0 ∧
      ∀ w : {a : Fin 2 // a ≠ 0} → ℝ,
        tropicalCriticalSet M 0 w = {0} ∧ (tropicalCriticalSet M 0 w).Finite ∧
          ((tropicalCriticalSet M 0 w).ncard : ℤ) = M.crapoBeta := by
  classical
  dsimp only
  set M : Matroid (Fin 2) := unifOn (Set.univ : Set (Fin 2)) 1
  have hE : M.E = Set.univ := rfl
  have hrk : M.rank = 1 := by
    rw [← rk_ground, hE, unifOn_rk_eq (Set.toFinite _)]
    simp
  have hbeta : M.crapoBeta = 1 := by
    have hMeq : M = unif 1 2 := unifOn_fin2_one_eq_unif
    rw [hMeq, unif_crapoBeta le_rfl (by omega)]
    rfl
  have hind0 : M.Indep {0} := by
    rw [unifOn_indep_iff]
    exact ⟨Set.subset_univ _, by simp⟩
  have hind1 : M.Indep {1} := by
    rw [unifOn_indep_iff]
    exact ⟨Set.subset_univ _, by simp⟩
  have hloop : ¬ M.IsLoop (0 : Fin 2) := (indep_singleton.mp hind0).not_isLoop
  have hbase0 : M.IsBase {0} := by
    refine hind0.isBase_of_forall_insert fun x hx hxi ↦ ?_
    have hxi' : insert x ({0} : Set (Fin 2)) ⊆ Set.univ ∧
        (insert x ({0} : Set (Fin 2))).encard ≤ 1 :=
      unifOn_indep_iff.mp hxi
    have hle := hxi'.2
    have hpair : (insert x ({0} : Set (Fin 2))).encard = 2 := Set.encard_pair hx.2
    rw [hpair] at hle
    norm_num at hle
  have hbase1 : M.IsBase {1} := by
    refine hind1.isBase_of_forall_insert fun x hx hxi ↦ ?_
    have hxi' : insert x ({1} : Set (Fin 2)) ⊆ Set.univ ∧
        (insert x ({1} : Set (Fin 2))).encard ≤ 1 :=
      unifOn_indep_iff.mp hxi
    have hle := hxi'.2
    have hpair : (insert x ({1} : Set (Fin 2))).encard = 2 := Set.encard_pair hx.2
    rw [hpair] at hle
    norm_num at hle
  have hcoloop : ¬ M.IsColoop (0 : Fin 2) := by
    rw [isColoop_iff_forall_mem_isBase]
    push Not
    exact ⟨{1}, hbase1, by simp⟩
  have hvan : tautologicalChernQuot M (Fintype.card (Fin 2) - M.rank) *
      (tautologicalChernDualSub M (M.rank - 1) -
        tautologicalChernDualSub (contractElemLoopSum M 0) (M.rank - 1)) = 0 := by
    rw [hrk]
    exact tautologicalChernQuot_top_mul_sub_eq_zero hE 0 hrk
  have hcl_sing : ∀ a : Fin 2, M.closure {a} = Set.univ := by
    intro a
    fin_cases a
    · exact hbase0.closure_eq.trans hE
    · exact hbase1.closure_eq.trans hE
  have hlex_one : M.lexFirstBasisFinset 1 = {0} := by
    ext x
    fin_cases x
    · change (0 : Fin 2) ∈ M.lexFirstBasisFinset 1 ↔ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
      simp only [mem_lexFirstBasisFinset_iff, mem_lexFirstBasis_iff, hE, Set.mem_univ, true_and,
        Finset.mem_singleton]
      have hemp : {u : Fin 2 | (1 : Equiv.Perm (Fin 2)).symm u <
          (1 : Equiv.Perm (Fin 2)).symm 0} = ∅ := by
        ext u; fin_cases u <;> decide
      rw [hemp, M.closure_empty]
      simp [← isLoop_iff, hloop]
    · change (1 : Fin 2) ∈ M.lexFirstBasisFinset 1 ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
      simp only [mem_lexFirstBasisFinset_iff, mem_lexFirstBasis_iff, hE, Set.mem_univ, true_and,
        Finset.mem_singleton]
      have hset : {u : Fin 2 | (1 : Equiv.Perm (Fin 2)).symm u <
          (1 : Equiv.Perm (Fin 2)).symm 1} = {0} := by
        ext u; fin_cases u <;> decide
      rw [hset, hcl_sing 0]
      simp
  have hlex_swap : M.lexFirstBasisFinset (Equiv.swap 0 1) = {1} := by
    ext x
    fin_cases x
    · change (0 : Fin 2) ∈ M.lexFirstBasisFinset (Equiv.swap 0 1) ↔
        (0 : Fin 2) ∈ ({1} : Finset (Fin 2))
      simp only [mem_lexFirstBasisFinset_iff, mem_lexFirstBasis_iff, hE, Set.mem_univ, true_and,
        Finset.mem_singleton]
      have hset : {u : Fin 2 | (Equiv.swap (0 : Fin 2) 1).symm u <
          (Equiv.swap (0 : Fin 2) 1).symm 0} = {1} := by
        ext u; fin_cases u <;> decide
      rw [hset, hcl_sing 1]
      simp
    · change (1 : Fin 2) ∈ M.lexFirstBasisFinset (Equiv.swap 0 1) ↔
        (1 : Fin 2) ∈ ({1} : Finset (Fin 2))
      simp only [mem_lexFirstBasisFinset_iff, mem_lexFirstBasis_iff, hE, Set.mem_univ, true_and,
        Finset.mem_singleton]
      have hemp : {u : Fin 2 | (Equiv.swap (0 : Fin 2) 1).symm u <
          (Equiv.swap (0 : Fin 2) 1).symm 1} = ∅ := by
        ext u; fin_cases u <;> decide
      rw [hemp, M.closure_empty]
      simp [← isLoop_iff, (indep_singleton.mp hind1).not_isLoop]
  have hprod_eq : tautologicalChernQuot M (Fintype.card (Fin 2) - M.rank) *
      tautologicalChernDualSub M (M.rank - 1) =
        -Toric.mkPermutohedralChow (Fin 2) Toric.permutohedralFinTwoHyperplane := by
    rw [hrk, tautologicalChernQuot_def, tautologicalChernDualSub_def, ← map_mul, ← map_neg,
      ← sub_eq_zero, ← map_sub, Toric.mkPermutohedralChow_eq_zero_iff]
    have hcard1 : Fintype.card (Fin 2) - 1 = 1 := rfl
    have heq_glob : equivTautologicalChernQuot M (Fintype.card (Fin 2) - 1) *
        equivTautologicalChernDualSub M 0 - (-Toric.permutohedralFinTwoHyperplane) =
          -Toric.globalToPermutohedralEquivChow (Fin 2) (MvPolynomial.X 0) := by
      refine Toric.PermutohedralEquivChowRing.ext fun σ ↦ ?_
      rw [Toric.PermutohedralEquivChowRing.sub_apply_coe,
        Toric.PermutohedralEquivChowRing.mul_apply_coe,
        Toric.PermutohedralEquivChowRing.neg_apply_coe,
        Toric.PermutohedralEquivChowRing.neg_apply_coe,
        Toric.globalToPermutohedralEquivChow_apply_coe,
        equivTautologicalChernQuot_apply_coe hE,
        equivTautologicalChernDualSub_apply_coe hE]
      dsimp only [equivTautologicalChernQuotRaw, equivTautologicalChernDualSubRaw]
      rw [hcard1]
      rcases perm_finTwo_eq_one_or_swap σ with rfl | rfl
      · rw [hlex_one, Toric.permutohedralFinTwoHyperplane_apply_one]
        have hdiff : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
        rw [hdiff]
        simp only [Finset.powersetCard_one, Finset.powersetCard_zero, Finset.sum_map,
          Function.Embedding.coeFn_mk, Finset.sum_singleton, Finset.prod_singleton,
          Finset.prod_empty, mul_one]
        ring
      · rw [hlex_swap, Toric.permutohedralFinTwoHyperplane_apply_swap]
        have hdiff : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by decide
        rw [hdiff]
        simp only [Finset.powersetCard_one, Finset.powersetCard_zero, Finset.sum_map,
          Function.Embedding.coeFn_mk, Finset.sum_singleton, Finset.prod_singleton,
          Finset.prod_empty, mul_one, neg_zero, sub_zero]
    rw [heq_glob]
    exact Submodule.neg_mem _
      (Toric.globalToPermutohedralEquivChow_X_mem_permutohedralChowIdeal 0)
  have hprod_ne : tautologicalChernQuot M (Fintype.card (Fin 2) - M.rank) *
      tautologicalChernDualSub M (M.rank - 1) ≠ 0 := by
    rw [hprod_eq]
    exact neg_ne_zero.mpr Toric.mkPermutohedralChow_permutohedralFinTwoHyperplane_ne_zero
  refine ⟨hrk, hbeta, hloop, hcoloop, hvan, hprod_ne, fun w ↦ ?_⟩
  have hcirc : M.IsCircuit Set.univ := by
    rw [unifOn_isCircuit_iff]
    refine ⟨Set.Subset.rfl, ?_⟩
    have h2 : (Set.univ : Set (Fin 2)).ncard = 2 := by simp
    rw [← (Set.toFinite (Set.univ : Set (Fin 2))).cast_ncard_eq, h2]
    rfl
  have hdual_no_circ : ∀ C : Set {a : Fin 2 // a ≠ 0},
      ¬ (((M ／ {0})✶).comap (Subtype.val : {a : Fin 2 // a ≠ 0} → Fin 2)).IsCircuit C := by
    intro C hC
    have hindC : (((M ／ {0})✶).comap (Subtype.val : {a : Fin 2 // a ≠ 0} → Fin 2)).Indep C := by
      rw [comap_indep_iff]
      refine ⟨?_, Subtype.val_injective.injOn⟩
      have hsub_ind : (Subtype.val '' C : Set (Fin 2)) ⊆ {1} := by
        rintro u ⟨⟨a, ha⟩, _, rfl⟩
        fin_cases a
        · exact absurd rfl ha
        · exact Set.mem_singleton 1
      have hcon_base : (M ／ ({0} : Set (Fin 2))).IsBase ∅ := by
        rw [hbase0.indep.contract_isBase_iff, Set.empty_union]
        exact ⟨hbase0, Set.empty_disjoint _⟩
      have hdual_base : ((M ／ ({0} : Set (Fin 2)))✶).IsBase {1} := by
        have hcomp := hcon_base.compl_isBase_dual
        have hdiff : (M ／ ({0} : Set (Fin 2))).E \ ∅ = {1} := by
          rw [contract_ground, hE]
          ext u; fin_cases u <;> simp
        rwa [hdiff] at hcomp
      exact hdual_base.indep.subset hsub_ind
    exact hC.not_indep hindC
  have hnot_range0 : (0 : Fin 2) ∉ Set.range (Subtype.val : {a : Fin 2 // a ≠ 0} → Fin 2) := by
    rintro ⟨⟨a, ha⟩, h0⟩
    exact ha h0
  have hcrit_eq : tropicalCriticalSet M 0 w = {0} := by
    ext x
    simp only [mem_tropicalCriticalSet_iff, mem_affineBergmanSupport_iff, mem_bergmanSupport_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, _⟩ ↦ ?_, ?_⟩
    · obtain ⟨a, _, b, _, hab, hmin⟩ := hx Set.univ hcirc
      ext ⟨i, hi⟩
      fin_cases i
      · exact absurd rfl hi
      · have h01 : Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 0 =
            Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 1 := by
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · have h0 := (hmin 1 (Set.mem_univ 1)).1
            have h1 := (hmin 0 (Set.mem_univ 0)).2
            change Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 0 ≤
              Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 1 at h0
            change Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 1 ≤
              Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 0 at h1
            linarith
          · have h1 := (hmin 1 (Set.mem_univ 1)).2
            have h0 := (hmin 0 (Set.mem_univ 0)).1
            change Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 1 ≤
              Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 0 at h0
            change Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 0 ≤
              Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 1 at h1
            linarith
          · exact absurd rfl hab
        have hv0 : Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 0 = 0 :=
          Function.extend_apply' x (fun _ ↦ (0 : ℝ)) 0 hnot_range0
        have hv1 : Function.extend Subtype.val x (fun _ ↦ (0 : ℝ)) 1 = x ⟨1, hi⟩ :=
          Subtype.val_injective.extend_apply x (fun _ ↦ (0 : ℝ)) ⟨1, hi⟩
        rw [hv0, hv1] at h01
        exact h01.symm
    · rintro rfl
      refine ⟨fun C hC ↦ ?_, fun C hC ↦ absurd hC (hdual_no_circ C)⟩
      have hC_eq : C = Set.univ := by
        rw [unifOn_isCircuit_iff] at hC
        have hfin : C.Finite := Set.toFinite C
        have hncard : C.ncard = 2 := by
          have hcast : (C.ncard : ℕ∞) = 2 := by rw [hfin.cast_ncard_eq]; exact hC.2
          exact Nat.cast_injective hcast
        exact Set.eq_of_subset_of_ncard_le (Set.subset_univ C) (by simp [hncard])
      subst hC_eq
      refine ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide, fun c _ ↦ ?_⟩
      have hzero : Function.extend Subtype.val (0 : {a : Fin 2 // a ≠ 0} → ℝ) (fun _ ↦ (0 : ℝ)) =
          0 := by
        ext u
        by_cases hu : u = 0
        · subst hu
          exact Function.extend_apply' (0 : {a : Fin 2 // a ≠ 0} → ℝ) (fun _ ↦ (0 : ℝ)) 0
            hnot_range0
        · exact Subtype.val_injective.extend_apply (0 : {a : Fin 2 // a ≠ 0} → ℝ)
            (fun _ ↦ (0 : ℝ)) ⟨u, hu⟩
      rw [hzero]
      exact ⟨le_rfl, le_rfl⟩
  rw [hcrit_eq, hbeta]
  exact ⟨rfl, Set.finite_singleton 0, by simp⟩

/-- **Sharpness Counterexample 1 (Non-Coloop Hypothesis)**: on `M = unifOn Set.univ 2` over `Fin 2`
(the free rank-`2` matroid where `0` is a coloop), `(M ／ {0})✶` has `{1}` as a loop circuit, so
`tropicalCriticalSet M 0 w = ∅` for every `w : {a : Fin 2 // a ≠ 0} → ℝ`. -/
theorem tropicalCriticalSet_eq_empty_of_isColoop_rank_two :
    let M : Matroid (Fin 2) := unifOn (Set.univ : Set (Fin 2)) 2
    M.E = Set.univ ∧ M.rank = 2 ∧ ¬ M.IsLoop (0 : Fin 2) ∧ M.IsColoop (0 : Fin 2) ∧
      ∀ w : {a : Fin 2 // a ≠ 0} → ℝ, tropicalCriticalSet M 0 w = ∅ := by
  dsimp only
  set M : Matroid (Fin 2) := unifOn (Set.univ : Set (Fin 2)) 2
  have hE : M.E = Set.univ := rfl
  have hrk : M.rank = 2 := by
    rw [← rk_ground, hE, unifOn_rk_eq (Set.toFinite _)]
    simp
  have hfree : M = freeOn Set.univ := unifOn_eq_freeOn (by simp)
  have hloop : ¬ M.IsLoop (0 : Fin 2) := by
    rw [hfree]
    simp
  have hcoloop : M.IsColoop (0 : Fin 2) := by
    rw [← dual_isLoop_iff_isColoop, hfree, freeOn_dual_eq, loopyOn_isLoop_iff]
    exact Set.mem_univ 0
  refine ⟨hE, hrk, hloop, hcoloop, fun w ↦ ?_⟩
  ext x
  simp only [mem_tropicalCriticalSet_iff, mem_bergmanSupport_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro _ hdual
  have hcon_base1 : (M ／ ({0} : Set (Fin 2))).IsBase {1} := by
    have h0_ind : M.Indep {0} := by rw [hfree]; exact freeOn_indep (Set.subset_univ _)
    rw [h0_ind.contract_isBase_iff, hfree, freeOn_isBase_iff]
    refine ⟨?_, by simp⟩
    ext u; fin_cases u <;> simp
  have hdual_base0 : ((M ／ ({0} : Set (Fin 2)))✶).IsBase ∅ := by
    have hcomp := hcon_base1.compl_isBase_dual
    have hdiff : (M ／ ({0} : Set (Fin 2))).E \ {1} = ∅ := by
      rw [contract_ground, hE]
      ext u; fin_cases u <;> simp
    rwa [hdiff] at hcomp
  have hdual_loopy_orig : ((M ／ ({0} : Set (Fin 2)))✶) = loopyOn {1} := by
    rw [eq_loopyOn_iff]
    refine ⟨by rw [dual_ground, contract_ground, hE]; ext u; fin_cases u <;> simp,
      fun I _ hind ↦ ?_⟩
    exact Set.subset_empty_iff.mp
      ((hdual_base0.eq_of_subset_indep hind (Set.empty_subset I)).symm.subset)
  have hdual_loopy : ((M ／ ({0} : Set (Fin 2)))✶).comap
      (Subtype.val : {a : Fin 2 // a ≠ 0} → Fin 2) = loopyOn Set.univ := by
    rw [hdual_loopy_orig, comap_loopyOn]
    congr 1
    ext ⟨u, hu⟩
    fin_cases u
    · exact absurd rfl hu
    · simp
  rw [hdual_loopy] at hdual
  let c₁ : {a : Fin 2 // a ≠ 0} := ⟨1, by decide⟩
  have hcirc : (loopyOn (Set.univ : Set {a : Fin 2 // a ≠ 0})).IsCircuit {c₁} :=
    (loopyOn_isLoop_iff.mpr (Set.mem_univ c₁)).isCircuit
  obtain ⟨a, ha, b, hb, hab, _⟩ := hdual {c₁} hcirc
  rw [Set.mem_singleton_iff] at ha hb
  exact hab (ha.trans hb.symm)

/-- **Sharpness Counterexample 2 (Non-Loop Hypothesis)**: on `M = loopyOn Set.univ` over `Fin 2`
(where `0` is a loop), `{0}` is a singleton circuit of `M`, so `M.affineBergmanSupport 0 = ∅` and
`tropicalCriticalSet M 0 w = ∅` for every `w : {a : Fin 2 // a ≠ 0} → ℝ`. -/
theorem tropicalCriticalSet_eq_empty_of_isLoop :
    let M : Matroid (Fin 2) := loopyOn (Set.univ : Set (Fin 2))
    M.E = Set.univ ∧ M.IsLoop (0 : Fin 2) ∧ ¬ M.IsColoop (0 : Fin 2) ∧
      ∀ w : {a : Fin 2 // a ≠ 0} → ℝ, tropicalCriticalSet M 0 w = ∅ := by
  dsimp only
  set M : Matroid (Fin 2) := loopyOn (Set.univ : Set (Fin 2))
  have hE : M.E = Set.univ := rfl
  have hloop : M.IsLoop (0 : Fin 2) := loopyOn_isLoop_iff.mpr (Set.mem_univ 0)
  have hcoloop : ¬ M.IsColoop (0 : Fin 2) := hloop.not_isColoop
  refine ⟨hE, hloop, hcoloop, fun w ↦ ?_⟩
  ext x
  simp only [mem_tropicalCriticalSet_iff, mem_affineBergmanSupport_iff, mem_bergmanSupport_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hx _
  obtain ⟨a, ha, b, hb, hab, _⟩ := hx {0} hloop.isCircuit
  rw [Set.mem_singleton_iff] at ha hb
  exact hab (ha.trans hb.symm)

end PureZFCWitnesses

end Matroid
