module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Algebra.Group.Profinite.Limit

import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Topology.Bases

/-!
# Countably Based Profinite Groups and Countable Product Embeddings

This module develops the theory of countably based (first-countable and second-countable)
profinite groups, the equivalence between first-countability and second-countability for profinite
groups, and closed embeddings into countable products across arbitrary universes
(Ribes–Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, Section 2.6;
Reid, `arXiv:1106.4423`):

1. **Countable open normal subgroup basis and countability equivalence**: in a profinite group,
   open normal subgroups form a basis at `1`; under first-countability an antitone sequence `U`
   with trivial intersection yields a closed embedding into `∀ n : ℕ, H ⧸ U n`, proving
   `FirstCountableTopology H ↔ SecondCountableTopology H`.
2. **Closed embeddings into countable products across universes**: `ProfiniteGrp.piSubseqHom` embeds
   `∀ n : ℕ, F n` into `∀ i : ℕ, A i` along an injective subsequence `idx : ℕ → ℕ` and
   homomorphisms `ψ n : F n →* A (idx n)`, yielding closed embeddings whenever every finite
   `v`-group embeds into infinitely many `A i` (plus a topology-free variant without
   `[TopologicalSpace A]`).
3. **Nontrivial positive and negative witnesses**: `ℕ → Multiplicative (ZMod 2)` (with active
   closed-embedding witnesses on even indices and into `∏ i, S_i`) and
   `ℝ → Multiplicative (ZMod 2)` (not first-countable since `2 ^ 𝔠 > 𝔠`).

## Main declarations

* `ProfiniteGrp.nhds_one_hasBasis_openNormalSubgroup`,
  `ProfiniteGrp.exists_antitone_openNormalSubgroup_basis`,
  `ProfiniteGrp.exists_closedEmbedding_pi_quotient_of_firstCountable`,
  `ProfiniteGrp.secondCountableTopology_of_firstCountableTopology`,
  `ProfiniteGrp.firstCountableTopology_iff_secondCountableTopology`
* `ProfiniteGrp.piSubseqHom`, `ProfiniteGrp.piSubseqHom_def`, `ProfiniteGrp.piSubseqHom_apply_idx`,
  `ProfiniteGrp.piSubseqHom_apply_of_notMem`, `ProfiniteGrp.piSubseqHom_injective`,
  `ProfiniteGrp.continuous_piSubseqHom`, `ProfiniteGrp.isClosedEmbedding_piSubseqHom`,
  `ProfiniteGrp.exists_strictMono_injective_piSubseq`,
  `ProfiniteGrp.exists_strictMono_closedEmbedding_pi`,
  `ProfiniteGrp.exists_piSubseq_of_firstCountable`,
  `ProfiniteGrp.exists_closedEmbedding_pi_of_firstCountable`,
  `ProfiniteGrp.exists_closedEmbedding_pi_of_secondCountable`
* `ProfiniteGrp.firstCountableTopology_nat_fun_zmodTwo`,
  `ProfiniteGrp.isClosedEmbedding_piSubseqHom_even_zmodTwo`,
  `ProfiniteGrp.exists_closedEmbedding_nat_fun_zmodTwo_pi_perm`,
  `ProfiniteGrp.not_firstCountableTopology_real_fun_zmodTwo`

* (`\label{subsec:profinite-countably-based}`:
  `\label{thm:profinite-countably-based-equiv}`,
  `\label{thm:profinite-countable-product-embedding}`,
  `\label{ex:profinite-countably-based-witnesses}`);
  Ribes–Zalesskii, *Profinite Groups*, Section 2.6; Reid, `arXiv:1106.4423` (Lemma `univ`).
-/

@[expose] public section

open Filter Topology
open scoped Cardinal

universe u v

namespace ProfiniteGrp

/-! ### 1. Countable Open Normal Subgroup Bases and First/Second-Countability -/

section CountableBasis

/-- The open normal subgroups of a profinite group form a neighborhood basis of `1`. -/
theorem nhds_one_hasBasis_openNormalSubgroup {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] :
    (𝓝 (1 : H)).HasBasis (fun _ : OpenNormalSubgroup H ↦ True) fun U ↦ (U : Set H) := by
  refine ⟨fun s ↦
    ⟨fun hs ↦ ?_, fun ⟨U, _, hU⟩ ↦ mem_of_superset U.mem_nhds_one hU⟩⟩
  obtain ⟨W, hWs, hWopen, h1W⟩ := mem_nhds_iff.mp hs
  obtain ⟨U, hU⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one hWopen h1W
  exact ⟨U, trivial, hU.trans hWs⟩

/-- Every first-countable profinite group admits an antitone sequence of open normal subgroups
forming a neighborhood basis of `1` with trivial intersection. -/
theorem exists_antitone_openNormalSubgroup_basis {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [FirstCountableTopology H] :
    ∃ U : ℕ → OpenNormalSubgroup H,
      Antitone U ∧ (𝓝 (1 : H)).HasAntitoneBasis (fun n ↦ (U n : Set H)) ∧
        (⨅ n, (U n : Subgroup H)) = ⊥ := by
  obtain ⟨U, -, hU⟩ := (nhds_one_hasBasis_openNormalSubgroup (H := H)).exists_antitone_subbasis
  refine ⟨U, fun _ _ hmn ↦ SetLike.coe_subset_coe.mp (hU.antitone hmn), hU, ?_⟩
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  by_contra hx1
  have hmem : ({x}ᶜ : Set H) ∈ 𝓝 (1 : H) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simp [Ne.symm hx1])
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hmem
  exact hn (Subgroup.mem_iInf.mp hx n) rfl

/-- Every first-countable profinite group embeds continuously as a closed subgroup into a
countable product of its finite discrete quotients `H ⧸ (U n).toSubgroup`. -/
theorem exists_closedEmbedding_pi_quotient_of_firstCountable {H : Type v} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [FirstCountableTopology H] :
    ∃ (U : ℕ → OpenNormalSubgroup H),
      (∀ n, Finite (H ⧸ (U n).toSubgroup)) ∧
      ∃ φ : H →* ∀ n : ℕ, H ⧸ (U n).toSubgroup,
        Continuous φ ∧ Function.Injective φ ∧ Topology.IsClosedEmbedding φ := by
  obtain ⟨U, _, _, hinf⟩ := exists_antitone_openNormalSubgroup_basis (H := H)
  have hfin (n : ℕ) : Finite (H ⧸ (U n).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (U n).isOpen
  let φ : H →* ∀ n : ℕ, H ⧸ (U n).toSubgroup :=
    MonoidHom.pi fun n ↦ QuotientGroup.mk' (U n).toSubgroup
  have hcont : Continuous φ := continuous_pi fun n ↦ QuotientGroup.continuous_mk
  have hinj : Function.Injective φ := fun x y hxy ↦
    TauCeti.eq_of_forall_mk_eq_of_iInf_eq_bot hinf fun n ↦ congrFun hxy n
  have hdisc (n : ℕ) : DiscreteTopology (H ⧸ (U n).toSubgroup) :=
    QuotientGroup.discreteTopology (U n).isOpen
  exact ⟨U, hfin, φ, hcont, hinj, hcont.isClosedEmbedding hinj⟩

/-- Every first-countable profinite group is second-countable. -/
theorem secondCountableTopology_of_firstCountableTopology {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [FirstCountableTopology H] : SecondCountableTopology H := by
  obtain ⟨U, hfin, φ, _, _, hclosed⟩ :=
    exists_closedEmbedding_pi_quotient_of_firstCountable (H := H)
  have (n : ℕ) : SecondCountableTopology (H ⧸ (U n).toSubgroup) := by
    have := hfin n
    exact Finite.toSecondCountableTopology
  exact hclosed.isEmbedding.secondCountableTopology

/-- For a profinite group, first-countability and second-countability are equivalent. -/
theorem firstCountableTopology_iff_secondCountableTopology {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] :
    FirstCountableTopology H ↔ SecondCountableTopology H :=
  ⟨fun _ ↦ secondCountableTopology_of_firstCountableTopology, fun _ ↦ inferInstance⟩

end CountableBasis

/-! ### 2. Closed Embeddings into Countable Products Across Universes -/

section PiSubseq

private theorem cast_one (A : ℕ → Type u) [∀ i, One (A i)] {i j : ℕ} (h : i = j) :
    cast (congrArg A h) (1 : A i) = 1 := by
  subst h; rfl

private theorem cast_mul (A : ℕ → Type u) [∀ i, Mul (A i)] {i j : ℕ} (h : i = j)
    (a b : A i) :
    cast (congrArg A h) (a * b) = cast (congrArg A h) a * cast (congrArg A h) b := by
  subst h; rfl

private theorem cast_eq_of_eq {A : ℕ → Type u} {idx : ℕ → ℕ} {k n : ℕ}
    (hk : k = n) (heq : idx k = idx n) (y : ∀ m, A (idx m)) :
    cast (congrArg A heq) (y k) = y n := by
  subst hk; exact cast_eq _ _

private theorem continuous_cast_comp {A : ℕ → Type u} [∀ i, TopologicalSpace (A i)]
    {X : Type*} [TopologicalSpace X] {n i : ℕ} (h : n = i) {g : X → A n} (hg : Continuous g) :
    Continuous fun x ↦ cast (congrArg A h) (g x) := by
  subst h; exact hg

/-- Given an index map `idx : ℕ → ℕ` and homomorphisms `ψ n : F n →* A (idx n)`,
`piSubseqHom idx ψ : (∀ n, F n) →* ∀ i, A i` places the `n`-th factor at coordinate `idx n`
(via a chosen preimage when `i ∈ Set.range idx`) and `1` at coordinates outside `Set.range idx`.
When `idx` is injective, the value at `idx n` is `ψ n (x n)`. -/
noncomputable def piSubseqHom {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ i, Group (A i)]
    (idx : ℕ → ℕ) (ψ : ∀ n, F n →* A (idx n)) :
    (∀ n, F n) →* ∀ i, A i where
  toFun x i :=
    let _ := Classical.propDecidable
    if h : ∃ n, idx n = i then
      cast (congrArg A h.choose_spec) (ψ h.choose (x h.choose))
    else 1
  map_one' := by
    ext i
    dsimp only
    by_cases h : ∃ n, idx n = i
    · simp only [h, ↓reduceDIte, Pi.one_apply, map_one]
      exact cast_one A h.choose_spec
    · simp [h]
  map_mul' x y := by
    ext i
    dsimp only
    by_cases h : ∃ n, idx n = i
    · simp only [h, ↓reduceDIte, Pi.mul_apply, map_mul]
      exact cast_mul A h.choose_spec _ _
    · simp [h]

/-- Unfolding equation for `piSubseqHom`. -/
theorem piSubseqHom_def {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ i, Group (A i)]
    (idx : ℕ → ℕ) (ψ : ∀ n, F n →* A (idx n)) (x : ∀ n, F n) (i : ℕ) :
    piSubseqHom idx ψ x i =
      let _ := Classical.propDecidable
      if h : ∃ n, idx n = i then
        cast (congrArg A h.choose_spec) (ψ h.choose (x h.choose))
      else 1 := rfl

/-- Evaluation of `piSubseqHom idx ψ` at an index `idx n` when `idx` is injective. -/
@[simp]
theorem piSubseqHom_apply_idx {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ i, Group (A i)]
    {idx : ℕ → ℕ} (hidx : Function.Injective idx)
    (ψ : ∀ n, F n →* A (idx n)) (x : ∀ n, F n) (n : ℕ) :
    piSubseqHom idx ψ x (idx n) = ψ n (x n) := by
  rw [piSubseqHom_def]
  dsimp only
  split_ifs with h
  · exact cast_eq_of_eq (hidx h.choose_spec) h.choose_spec (fun m ↦ ψ m (x m))
  · exact (h ⟨n, rfl⟩).elim

/-- Evaluation of `piSubseqHom idx ψ` at an index outside `Set.range idx`. -/
@[simp]
theorem piSubseqHom_apply_of_notMem {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ i, Group (A i)]
    (idx : ℕ → ℕ) (ψ : ∀ n, F n →* A (idx n))
    (x : ∀ n, F n) {i : ℕ} (hi : i ∉ Set.range idx) :
    piSubseqHom idx ψ x i = 1 := by
  rw [piSubseqHom_def]
  dsimp only
  split_ifs with h
  · exact (hi h).elim
  · rfl

/-- `piSubseqHom idx ψ` is injective whenever `idx` and every `ψ n` are injective. -/
theorem piSubseqHom_injective {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ i, Group (A i)]
    {idx : ℕ → ℕ} (hidx : Function.Injective idx)
    {ψ : ∀ n, F n →* A (idx n)} (hψ : ∀ n, Function.Injective (ψ n)) :
    Function.Injective (piSubseqHom idx ψ) := fun x y hxy ↦ by
  ext n
  exact hψ n (by simpa [hidx] using congrFun hxy (idx n))

/-- `piSubseqHom idx ψ` is continuous whenever every coordinate map `ψ n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_piSubseqHom {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ i, Group (A i)]
    [∀ n, TopologicalSpace (F n)] [∀ i, TopologicalSpace (A i)]
    (idx : ℕ → ℕ) (ψ : ∀ n, F n →* A (idx n)) (hψ : ∀ n, Continuous (ψ n)) :
    Continuous (piSubseqHom idx ψ) := by
  refine continuous_pi fun i ↦ ?_
  classical
  by_cases h : ∃ n, idx n = i
  · have heq : (fun x ↦ piSubseqHom idx ψ x i) =
        fun x ↦ cast (congrArg A h.choose_spec) (ψ h.choose (x h.choose)) :=
      funext fun x ↦ by rw [piSubseqHom_def]; simp [h]
    rw [heq]
    exact continuous_cast_comp h.choose_spec ((hψ h.choose).comp (continuous_apply h.choose))
  · have heq : (fun x ↦ piSubseqHom idx ψ x i) = fun _ ↦ 1 :=
      funext fun x ↦ piSubseqHom_apply_of_notMem idx ψ x h
    rw [heq]
    exact continuous_const

/-- For compact domain factors `F n` and Hausdorff codomain factors `A i`, `piSubseqHom idx ψ` is
a closed embedding whenever `idx` is injective and each `ψ n` is continuous and injective. -/
theorem isClosedEmbedding_piSubseqHom {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ i, Group (A i)]
    [∀ n, TopologicalSpace (F n)] [∀ n, CompactSpace (F n)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    {idx : ℕ → ℕ} (hidx : Function.Injective idx)
    {ψ : ∀ n, F n →* A (idx n)} (hψ_inj : ∀ n, Function.Injective (ψ n))
    (hψ_cont : ∀ n, Continuous (ψ n)) :
    Topology.IsClosedEmbedding (piSubseqHom idx ψ) :=
  (continuous_piSubseqHom idx ψ hψ_cont).isClosedEmbedding (piSubseqHom_injective hidx hψ_inj)

/-- Given any sequence of finite groups `F : ℕ → Type v` and a sequence of target groups
`A : ℕ → Type u` containing every finite `v`-group at infinitely many indices, there exist a
strictly increasing subsequence `idx : ℕ → ℕ` and injective homomorphisms
`ψ n : F n →* A (idx n)`. This topology-free selection avoids introducing any `TopologicalSpace`
instance on `A i`. -/
theorem exists_strictMono_injective_piSubseq {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ n, Finite (F n)] [∀ i, Group (A i)]
    (h_inf : ∀ (G : Type v) [Group G] [Finite G],
      {i : ℕ | ∃ φ : G →* A i, Function.Injective φ}.Infinite) :
    ∃ (idx : ℕ → ℕ) (ψ : ∀ n, F n →* A (idx n)),
      StrictMono idx ∧ ∀ n, Function.Injective (ψ n) := by
  classical
  have hstep (n k : ℕ) : ∃ i, k < i ∧ ∃ φ : F n →* A i, Function.Injective φ := by
    obtain ⟨i, hi, hki⟩ := (h_inf (F n)).exists_gt k
    exact ⟨i, hki, hi⟩
  let next (n k : ℕ) : ℕ := Classical.choose (hstep n k)
  let idx : ℕ → ℕ := Nat.rec (next 0 0) fun n prev ↦ next (n + 1) prev
  have hstrict : StrictMono idx :=
    strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hstep (n + 1) (idx n))).1
  have hex (n : ℕ) : ∃ φ : F n →* A (idx n), Function.Injective φ := by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ n => exact (Classical.choose_spec (hstep (n + 1) (idx n))).2
  choose ψ hψ using hex
  exact ⟨idx, ψ, hstrict, hψ⟩

/-- Any sequence of finite discrete groups `F : ℕ → Type v` embeds closedly into `∀ i, A i`
along a strictly increasing subsequence whenever every finite `v`-group embeds into infinitely
many `A i`. -/
theorem exists_strictMono_closedEmbedding_pi {F : ℕ → Type v} {A : ℕ → Type u}
    [∀ n, Group (F n)] [∀ n, TopologicalSpace (F n)] [∀ n, DiscreteTopology (F n)]
    [∀ n, Finite (F n)] [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, T2Space (A i)]
    (h_inf : ∀ (G : Type v) [Group G] [Finite G],
      {i : ℕ | ∃ φ : G →* A i, Function.Injective φ}.Infinite) :
    ∃ (idx : ℕ → ℕ) (ψ : ∀ n, F n →* A (idx n)),
      StrictMono idx ∧ (∀ n, Function.Injective (ψ n)) ∧
        Topology.IsClosedEmbedding (piSubseqHom idx ψ) := by
  obtain ⟨idx, ψ, hstrict, hinj⟩ := exists_strictMono_injective_piSubseq (F := F) h_inf
  exact ⟨idx, ψ, hstrict, hinj,
    isClosedEmbedding_piSubseqHom hstrict.injective hinj fun _ ↦ continuous_of_discreteTopology⟩

/-- Topology-free product embedding data for a first-countable profinite group `H : Type v`
into a family of abstract groups `A : ℕ → Type u`: returns a sequence `U` of open normal
subgroups, a closed embedding `ι : H →* ∀ n, H ⧸ (U n).toSubgroup`, a strictly increasing
`idx : ℕ → ℕ`, and injective maps `ψ n : (H ⧸ (U n).toSubgroup) →* A (idx n)`. -/
theorem exists_piSubseq_of_firstCountable {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [FirstCountableTopology H] {A : ℕ → Type u} [∀ i, Group (A i)]
    (h_inf : ∀ (G : Type v) [Group G] [Finite G],
      {i : ℕ | ∃ φ : G →* A i, Function.Injective φ}.Infinite) :
    ∃ (U : ℕ → OpenNormalSubgroup H)
      (ι : H →* ∀ n, H ⧸ (U n).toSubgroup)
      (idx : ℕ → ℕ)
      (ψ : ∀ n, (H ⧸ (U n).toSubgroup) →* A (idx n)),
      (∀ n, Finite (H ⧸ (U n).toSubgroup)) ∧
      Topology.IsClosedEmbedding ι ∧
      StrictMono idx ∧
      ∀ n, Function.Injective (ψ n) := by
  obtain ⟨U, hfin, ι, _, _, hclosed⟩ :=
    exists_closedEmbedding_pi_quotient_of_firstCountable (H := H)
  have (n : ℕ) : Finite (H ⧸ (U n).toSubgroup) := hfin n
  obtain ⟨idx, ψ, hstrict, hinj⟩ :=
    exists_strictMono_injective_piSubseq (F := fun n ↦ H ⧸ (U n).toSubgroup) h_inf
  exact ⟨U, ι, idx, ψ, hfin, hclosed, hstrict, hinj⟩

/-- Every first-countable profinite group `H : Type v` embeds as a closed topological subgroup into
`∀ i : ℕ, A i` whenever every finite `v`-group embeds into infinitely many `A i`. -/
theorem exists_closedEmbedding_pi_of_firstCountable {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [FirstCountableTopology H] {A : ℕ → Type u} [∀ i, Group (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    (h_inf : ∀ (G : Type v) [Group G] [Finite G],
      {i : ℕ | ∃ φ : G →* A i, Function.Injective φ}.Infinite) :
    ∃ φ : H →* ∀ i, A i,
      Function.Injective φ ∧ Continuous φ ∧ Topology.IsClosedEmbedding φ := by
  obtain ⟨U, hfin, ι, _, _, hι_closed⟩ :=
    exists_closedEmbedding_pi_quotient_of_firstCountable (H := H)
  have (n : ℕ) : Finite (H ⧸ (U n).toSubgroup) := hfin n
  have (n : ℕ) : DiscreteTopology (H ⧸ (U n).toSubgroup) :=
    QuotientGroup.discreteTopology (U n).isOpen
  obtain ⟨idx, ψ, _, _, hψ_closed⟩ :=
    exists_strictMono_closedEmbedding_pi (F := fun n ↦ H ⧸ (U n).toSubgroup) h_inf
  have hcomp : Topology.IsClosedEmbedding ((piSubseqHom idx ψ).comp ι) :=
    hψ_closed.comp hι_closed
  exact ⟨(piSubseqHom idx ψ).comp ι, hcomp.injective, hcomp.continuous, hcomp⟩

/-- Every second-countable profinite group `H : Type v` embeds as a closed topological subgroup into
`∀ i : ℕ, A i` whenever every finite `v`-group embeds into infinitely many `A i`. -/
theorem exists_closedEmbedding_pi_of_secondCountable {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [SecondCountableTopology H] {A : ℕ → Type u} [∀ i, Group (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    (h_inf : ∀ (G : Type v) [Group G] [Finite G],
      {i : ℕ | ∃ φ : G →* A i, Function.Injective φ}.Infinite) :
    ∃ φ : H →* ∀ i, A i,
      Function.Injective φ ∧ Continuous φ ∧ Topology.IsClosedEmbedding φ :=
  let _ : FirstCountableTopology H := inferInstance
  exists_closedEmbedding_pi_of_firstCountable h_inf

end PiSubseq

/-! ### 3. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private theorem nontrivial_fun_zmodTwo (α : Type*) [Nonempty α] :
    Nontrivial (α → Multiplicative (ZMod 2)) := by
  refine ⟨⟨1, fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2), fun h ↦ ?_⟩⟩
  have h0 := congrFun h (Classical.arbitrary α)
  exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg (Multiplicative.toAdd (α := ZMod 2)) h0)

/-- Positive nontrivial countability witness: `ℕ → Multiplicative (ZMod 2)` is a nontrivial
first-countable and second-countable profinite group. -/
theorem firstCountableTopology_nat_fun_zmodTwo :
    Nontrivial (ℕ → Multiplicative (ZMod 2)) ∧
      FirstCountableTopology (ℕ → Multiplicative (ZMod 2)) ∧
      SecondCountableTopology (ℕ → Multiplicative (ZMod 2)) :=
  ⟨nontrivial_fun_zmodTwo ℕ, inferInstance,
    secondCountableTopology_of_firstCountableTopology⟩

/-- Active closed-embedding witness for `piSubseqHom`: `ℕ → Multiplicative (ZMod 2)` embeds
closedly into itself on the even coordinates via `n ↦ 2 * n`. -/
theorem isClosedEmbedding_piSubseqHom_even_zmodTwo :
    Topology.IsClosedEmbedding
      (piSubseqHom (F := fun _ ↦ Multiplicative (ZMod 2))
        (A := fun _ ↦ Multiplicative (ZMod 2))
        (fun n ↦ 2 * n) (fun _ ↦ MonoidHom.id (Multiplicative (ZMod 2)))) :=
  isClosedEmbedding_piSubseqHom (fun _ _ h ↦ by omega)
    (fun _ ↦ Function.injective_id) (fun _ ↦ continuous_id)

/-- Active closed-embedding witness for `exists_closedEmbedding_pi_of_firstCountable`:
`ℕ → Multiplicative (ZMod 2)` embeds as a closed topological subgroup into the countable product
`∀ i : ℕ, ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin i)))` of finite symmetric
groups. -/
theorem exists_closedEmbedding_nat_fun_zmodTwo_pi_perm :
    ∃ φ : (ℕ → Multiplicative (ZMod 2)) →*
        ∀ i : ℕ, ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin i))),
      Function.Injective φ ∧ Continuous φ ∧ Topology.IsClosedEmbedding φ := by
  refine exists_closedEmbedding_pi_of_firstCountable
    (A := fun i ↦ ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin i)))) ?_
  intro G _ _
  refine (Set.Ici_infinite (Nat.card G)).mono
    (s := Set.Ici (Nat.card G)) fun i (hi : Nat.card G ≤ i) ↦ ?_
  let f1 : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hf1 : Function.Injective f1 := fun g₁ g₂ h ↦ by
    simpa [f1] using Equiv.Perm.ext_iff.mp h 1
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let f2 : Equiv.Perm G →* Equiv.Perm (Fin (Nat.card G)) := e.permCongrHom
  let f3 : Equiv.Perm (Fin (Nat.card G)) →* Equiv.Perm (Fin i) :=
    Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hi)
  have hf3 : Function.Injective f3 := Equiv.Perm.viaEmbeddingHom_injective _
  refine ⟨f3.comp (f2.comp f1), hf3.comp (e.permCongrHom.injective.comp hf1)⟩

/-- Negative nontrivial witness: `ℝ → Multiplicative (ZMod 2)` is a nontrivial profinite group
that is not first-countable, because first-countability would force second-countability and hence
cardinality at most `𝔠 < 2 ^ 𝔠`. -/
theorem not_firstCountableTopology_real_fun_zmodTwo :
    Nontrivial (ℝ → Multiplicative (ZMod 2)) ∧
      ¬ FirstCountableTopology (ℝ → Multiplicative (ZMod 2)) := by
  refine ⟨nontrivial_fun_zmodTwo ℝ, fun _ ↦ ?_⟩
  have : SecondCountableTopology (ℝ → Multiplicative (ZMod 2)) :=
    secondCountableTopology_of_firstCountableTopology
  have hle : #(ℝ → Multiplicative (ZMod 2)) ≤ Cardinal.continuum :=
    TauCeti.mk_le_continuum_of_secondCountableTopology (ℝ → Multiplicative (ZMod 2))
  have hcard2 : #(Multiplicative (ZMod 2)) = 2 := by
    rw [Cardinal.mk_congr Multiplicative.toAdd, Cardinal.mk_fintype, ZMod.card, Nat.cast_ofNat]
  have hfun : #(ℝ → Multiplicative (ZMod 2)) = (2 : Cardinal) ^ Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hcard2, Cardinal.mk_real]
  rw [hfun] at hle
  exact (Cardinal.cantor Cardinal.continuum).not_ge hle

end Witnesses

end ProfiniteGrp
