module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicWalsh.Group

/-!
# Dyadic Quasimeasures, Clopen Algebra Extension, and Borel Measure Extension

This module constructs the semiring $\mathcal{B}$ of dyadic cubes in $G^d = \{0,1\}^{\mathbb{N}
\times d}$, defines the $\mathbb{C}$-vector space $\mathcal{Q}(G^d)$ of complex-valued dyadic
quasimeasures (`PaperLib.MeasureTheory.DyadicQuasimeasure`), establishes the single-step $2^d$-child
additivity characterization, proves unique finitely additive extension to the clopen algebra
`{E | IsClopen E}`, and proves unique finite nonnegative $\sigma$-additive Borel `Measure`
extension of nonnegative dyadic quasimeasures via compactness of $G^d$ and Carathéodory's theorem.

## Main declarations

- `PaperLib.MeasureTheory.dyadicCubeSemiring`,
  `PaperLib.MeasureTheory.isSetSemiring_dyadicCubeSemiring`: the semiring $\mathcal{B} =
  \{\emptyset\} \cup \{\Delta(k, m) : m < 2^k\}$ of dyadic cubes in $G^d$.
- `PaperLib.MeasureTheory.IsDyadicQuasimeasureFn`, `PaperLib.MeasureTheory.DyadicQuasimeasure`,
  `PaperLib.MeasureTheory.isDyadicQuasimeasure_iff_child_sum`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.ofCubeValues`: the $\mathbb{C}$-vector space
  $\mathcal{Q}(G^d)$ of dyadic quasimeasures, its $2^d$-child additivity characterization, and
  canonical construction from cube values.
- `PaperLib.MeasureTheory.isSetRing_isClopen`,
  `PaperLib.MeasureTheory.exists_rank_isClopen_eq_biUnion_dyadicGroupCube`,
  `PaperLib.MeasureTheory.supClosure_dyadicCubeSemiring_eq_isClopen`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.clopenAddContent`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.existsUnique_clopenAddContent`: clopen partition
  structure and unique finitely additive extension to the clopen algebra.
- `PaperLib.MeasureTheory.generateFrom_dyadicCubeSemiring`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.toMeasure`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.existsUnique_measure_extending`: Borel generation by
  dyadic cubes and unique finite nonnegative Borel `Measure` extension of nonnegative quasimeasures.
## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-- The family $\mathcal{B} = \{\emptyset\} \cup \{\Delta(k, m) : k \in \mathbb{N},\, m < 2^k\}$
of the empty set together with all canonical dyadic cubes in $G^d$. -/
def dyadicCubeSemiring (d : ℕ) : Set (Set (Fin d → DyadicGroup)) :=
  insert ∅ {Δ | IsDyadicGroupCube d Δ}

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicCubeSemiring`. -/
lemma dyadicCubeSemiring_def (d : ℕ) :
    dyadicCubeSemiring d = insert ∅ {Δ | IsDyadicGroupCube d Δ} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.dyadicCubeSemiring`. -/
@[simp, grind =]
lemma mem_dyadicCubeSemiring {d : ℕ} {E : Set (Fin d → DyadicGroup)} :
    E ∈ dyadicCubeSemiring d ↔ E = ∅ ∨ IsDyadicGroupCube d E := Iff.rfl

/-- The empty set belongs to `dyadicCubeSemiring d`. -/
lemma empty_mem_dyadicCubeSemiring (d : ℕ) : ∅ ∈ dyadicCubeSemiring d := Or.inl rfl

/-- Every dyadic cube in $G^d$ belongs to `dyadicCubeSemiring d`. -/
lemma IsDyadicGroupCube.mem_dyadicCubeSemiring {d : ℕ} {Δ : Set (Fin d → DyadicGroup)}
    (hΔ : IsDyadicGroupCube d Δ) : Δ ∈ dyadicCubeSemiring d := Or.inr hΔ

/-- The whole group $G^d$ belongs to `dyadicCubeSemiring d`. -/
lemma univ_mem_dyadicCubeSemiring (d : ℕ) : Set.univ ∈ dyadicCubeSemiring d :=
  Or.inr (isDyadicGroupCube_univ d)

/-- Every set in `dyadicCubeSemiring d` is clopen. -/
lemma isClopen_of_mem_dyadicCubeSemiring {d : ℕ} {E : Set (Fin d → DyadicGroup)}
    (hE : E ∈ dyadicCubeSemiring d) : IsClopen E :=
  hE.elim (fun h ↦ h ▸ isClopen_empty) IsDyadicGroupCube.isClopen

/-- Every set in `dyadicCubeSemiring d` is Borel measurable. -/
lemma measurableSet_of_mem_dyadicCubeSemiring {d : ℕ} {E : Set (Fin d → DyadicGroup)}
    (hE : E ∈ dyadicCubeSemiring d) : MeasurableSet E :=
  (isClopen_of_mem_dyadicCubeSemiring hE).isOpen.measurableSet

/-- Arithmetic bound $2^s m_l + m'_l < 2^{k + s}$ for $m_l < 2^k$ and $m'_l < 2^s$. -/
lemma subcubeIndex_lt {d k s : ℕ} {m m' : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) (hm' : ∀ l, m' l < 2 ^ s) (l : Fin d) :
    2 ^ s * m l + m' l < 2 ^ (k + s) :=
  calc 2 ^ s * m l + m' l < 2 ^ s * m l + 2 ^ s := Nat.add_lt_add_left (hm' l) _
    _ = 2 ^ s * (m l + 1) := (Nat.mul_succ _ _).symm
    _ ≤ 2 ^ s * 2 ^ k := Nat.mul_le_mul_left (2 ^ s) (hm l)
    _ = 2 ^ (k + s) := by rw [pow_add, mul_comm]

/-- Subcube inclusion $\Delta(k + s, 2^s m + m') \subseteq \Delta(k, m)$ for $m_l < 2^k$,
$m'_l < 2^s$. -/
lemma dyadicGroupCube_subcube_subset {d k s : ℕ} {m m' : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) (hm' : ∀ l, m' l < 2 ^ s) :
    dyadicGroupCube d (k + s) (fun l ↦ 2 ^ s * m l + m' l) ⊆ dyadicGroupCube d k m := by
  rw [dyadicGroupCube_subset_iff (Nat.le_add_right k s) hm (subcubeIndex_lt hm hm')]
  exact fun l ↦ by
    rw [Nat.add_sub_cancel_left, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (hm' l),
      add_zero]

private lemma dyadicGroupCube_eq_biUnion_of_le {d k s : ℕ} {m : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) :
    dyadicGroupCube d k m =
      ⋃ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ s)),
        dyadicGroupCube d (k + s) (fun l ↦ 2 ^ s * m l + m' l) := by
  ext g
  simp only [mem_iUnion, Fintype.mem_piFinset, Finset.mem_range, exists_prop]
  rw [mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm]
  refine ⟨fun hgm ↦ ?_, fun ⟨m', hm', hgm'⟩ ↦
    (mem_dyadicGroupCube_iff_dyadicCubeIndex_eq hm g).mp
      (dyadicGroupCube_subcube_subset hm hm' hgm')⟩
  have hm' : ∀ l, dyadicCubeIndex d (k + s) g l % 2 ^ s < 2 ^ s :=
    fun _ ↦ Nat.mod_lt _ (by positivity)
  refine ⟨fun l ↦ dyadicCubeIndex d (k + s) g l % 2 ^ s, hm', ?_⟩
  rw [mem_dyadicGroupCube_iff_dyadicCubeIndex_eq (subcubeIndex_lt hm hm')]
  ext l
  have h0 := dyadicPrefixIndex_div_two_pow (k := k) (k' := k + s) (Nat.le_add_right k s) (g l)
  rw [Nat.add_sub_cancel_left] at h0
  have hdiv : dyadicCubeIndex d (k + s) g l / 2 ^ s = m l := by
    rw [dyadicCubeIndex_apply, h0, ← dyadicCubeIndex_apply, hgm]
  have hdm := Nat.div_add_mod (dyadicCubeIndex d (k + s) g l) (2 ^ s)
  exact (hdiv ▸ hdm).symm

/-- The family `dyadicCubeSemiring d` forms a semiring of subsets (`IsSetSemiring`). -/
theorem isSetSemiring_dyadicCubeSemiring (d : ℕ) : IsSetSemiring (dyadicCubeSemiring d) where
  empty_mem := empty_mem_dyadicCubeSemiring d
  inter_mem := by
    rintro s (rfl | hs) t (rfl | ht)
    · simp
    · simp
    · simp
    · rcases hs.inter_eq_empty_or_isDyadicGroupCube ht with h0 | hcube
      · rw [h0]; exact empty_mem_dyadicCubeSemiring d
      · exact hcube.mem_dyadicCubeSemiring
  sdiff_eq_sUnion' := by
    classical
    rintro s (rfl | hs) t (rfl | ht)
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · rcases isDyadicGroupCube_iff.mp hs with ⟨k, m, hm, rfl⟩
      exact ⟨{dyadicGroupCube d k m},
        by simp [(isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring], by simp, by simp⟩
    · rcases isDyadicGroupCube_iff.mp hs with ⟨k, m, hm, rfl⟩
      rcases isDyadicGroupCube_iff.mp ht with ⟨r, n, hn, rfl⟩
      by_cases hdisj : Disjoint (dyadicGroupCube d k m) (dyadicGroupCube d r n)
      · exact ⟨{dyadicGroupCube d k m},
          by simp [(isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring],
          by simp, by simp [hdisj.sdiff_eq_left]⟩
      · rcases le_or_gt r k with hrk | hkr
        · rcases dyadicGroupCube_subset_or_disjoint_of_le hrk hn hm with hsub | hd'
          · refine ⟨∅, by simp, by simp, ?_⟩
            rw [Finset.coe_empty, sUnion_empty]
            exact Set.eq_empty_of_forall_notMem fun g hg ↦ hg.2 (hsub hg.1)
          · exact (hdisj hd').elim
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkr.le
          let U := Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ s)
          let S := U.filter fun m' ↦ (fun l ↦ 2 ^ s * m l + m' l) ≠ n
          have hb : ∀ m' ∈ U, ∀ l, 2 ^ s * m l + m' l < 2 ^ (k + s) := fun m' hm' ↦
            subcubeIndex_lt hm fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm' l)
          refine ⟨S.image fun m' ↦ dyadicGroupCube d (k + s) (fun l ↦ 2 ^ s * m l + m' l),
            fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, ?_⟩
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨m', hm'S, rfl⟩
            exact (isDyadicGroupCube_dyadicGroupCube
              (hb m' (Finset.mem_of_mem_filter m' hm'S))).mem_dyadicCubeSemiring
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨m₁', hm₁'S, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨m₂', hm₂'S, rfl⟩
            exact disjoint_dyadicGroupCube_of_ne (hb m₁' (Finset.mem_of_mem_filter _ hm₁'S))
              (hb m₂' (Finset.mem_of_mem_filter _ hm₂'S)) fun heq ↦
                hne (congrArg (dyadicGroupCube d (k + s)) heq)
          · ext g
            simp only [Set.mem_sdiff, mem_sUnion, Finset.mem_coe, S, U, Finset.mem_image,
              Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
            refine ⟨fun ⟨hgm, hgn⟩ ↦ ?_, fun ⟨_, ⟨m', ⟨hm'_lt, hne_n⟩, rfl⟩, hgm'⟩ ↦ ?_⟩
            · rw [dyadicGroupCube_eq_biUnion_of_le (s := s) hm, mem_iUnion₂] at hgm
              rcases hgm with ⟨m', hm'_mem, hgm'⟩
              exact ⟨_, ⟨m', ⟨fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm'_mem l),
                fun heq ↦ hgn (heq ▸ hgm')⟩, rfl⟩, hgm'⟩
            · have hm'_mem : m' ∈ U :=
                Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (hm'_lt l)
              exact ⟨dyadicGroupCube_subcube_subset hm hm'_lt hgm', fun hgn ↦
                (disjoint_dyadicGroupCube_of_ne (hb m' hm'_mem) hn hne_n).le_bot ⟨hgm', hgn⟩⟩

/-- Defining predicate for complex-valued dyadic quasimeasures on $G^d$: a set function
$f : \mathcal{P}(G^d) \to \mathbb{C}$ vanishing at $\emptyset$ and outside `dyadicCubeSemiring d`
that is finitely additive across finite pairwise disjoint unions in `dyadicCubeSemiring d` whose
union also belongs to `dyadicCubeSemiring d`. -/
def IsDyadicQuasimeasureFn (d : ℕ) (f : Set (Fin d → DyadicGroup) → ℂ) : Prop :=
  f ∅ = 0 ∧
  (∀ I : Finset (Set (Fin d → DyadicGroup)),
    ↑I ⊆ dyadicCubeSemiring d → PairwiseDisjoint (I : Set (Set (Fin d → DyadicGroup))) id →
    ⋃₀ ↑I ∈ dyadicCubeSemiring d → f (⋃₀ ↑I) = ∑ u ∈ I, f u) ∧
  ∀ E, E ∉ dyadicCubeSemiring d → f E = 0

/-- Definitional formula for `PaperLib.MeasureTheory.IsDyadicQuasimeasureFn`. -/
lemma isDyadicQuasimeasureFn_def (d : ℕ) (f : Set (Fin d → DyadicGroup) → ℂ) :
    IsDyadicQuasimeasureFn d f =
      (f ∅ = 0 ∧
      (∀ I : Finset (Set (Fin d → DyadicGroup)),
        ↑I ⊆ dyadicCubeSemiring d → PairwiseDisjoint (I : Set (Set (Fin d → DyadicGroup))) id →
        ⋃₀ ↑I ∈ dyadicCubeSemiring d → f (⋃₀ ↑I) = ∑ u ∈ I, f u) ∧
      ∀ E, E ∉ dyadicCubeSemiring d → f E = 0) := by rfl

/-- Unfolding equivalence for `PaperLib.MeasureTheory.IsDyadicQuasimeasureFn`. -/
lemma isDyadicQuasimeasureFn_iff {d : ℕ} {f : Set (Fin d → DyadicGroup) → ℂ} :
    IsDyadicQuasimeasureFn d f ↔
      f ∅ = 0 ∧
      (∀ I : Finset (Set (Fin d → DyadicGroup)),
        ↑I ⊆ dyadicCubeSemiring d → PairwiseDisjoint (I : Set (Set (Fin d → DyadicGroup))) id →
        ⋃₀ ↑I ∈ dyadicCubeSemiring d → f (⋃₀ ↑I) = ∑ u ∈ I, f u) ∧
      ∀ E, E ∉ dyadicCubeSemiring d → f E = 0 := Iff.rfl

/-- The $\mathbb{C}$-submodule of `Set (Fin d → DyadicGroup) → ℂ` cut out by
`IsDyadicQuasimeasureFn d`. -/
def dyadicQuasimeasureSubmodule (d : ℕ) : Submodule ℂ (Set (Fin d → DyadicGroup) → ℂ) where
  carrier := {f | IsDyadicQuasimeasureFn d f}
  zero_mem' := ⟨rfl, fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  add_mem' {f₁ f₂} hf₁ hf₂ :=
    ⟨by simp [hf₁.1, hf₂.1],
      fun I hI hd hm ↦ by simp [hf₁.2.1 I hI hd hm, hf₂.2.1 I hI hd hm, Finset.sum_add_distrib],
      fun E hE ↦ by simp [hf₁.2.2 E hE, hf₂.2.2 E hE]⟩
  smul_mem' c {f} hf :=
    ⟨by simp [hf.1],
      fun I hI hd hm ↦ by simp [hf.2.1 I hI hd hm, Finset.mul_sum],
      fun E hE ↦ by simp [hf.2.2 E hE]⟩

/-- The $\mathbb{C}$-vector space $\mathcal{Q}(G^d)$ of complex-valued dyadic quasimeasures on
`Fin d → DyadicGroup`. -/
@[expose] def DyadicQuasimeasure (d : ℕ) : Type := dyadicQuasimeasureSubmodule d

instance instAddCommGroupDyadicQuasimeasure (d : ℕ) : AddCommGroup (DyadicQuasimeasure d) :=
  inferInstanceAs (AddCommGroup (dyadicQuasimeasureSubmodule d))

instance instModuleDyadicQuasimeasure (d : ℕ) : Module ℂ (DyadicQuasimeasure d) :=
  inferInstanceAs (Module ℂ (dyadicQuasimeasureSubmodule d))

instance instFunLikeDyadicQuasimeasure (d : ℕ) :
    FunLike (DyadicQuasimeasure d) (Set (Fin d → DyadicGroup)) ℂ where
  coe τ := τ.1
  coe_injective _ _ h := Subtype.ext h

/-- Decidability of inclusion between `d`-dimensional dyadic cubes. -/
instance instDecidableDyadicGroupCubeSubset (d k₁ k₂ : ℕ) (m₁ m₂ : Fin d → ℕ) :
    Decidable (dyadicGroupCube d k₁ m₁ ⊆ dyadicGroupCube d k₂ m₂) :=
  decidable_of_iff
    (∀ l : Fin d, ∀ t ∈ Finset.range k₂,
      t < k₁ ∧ dyadicDigit (m₁ l) (k₁ - 1 - t) = dyadicDigit (m₂ l) (k₂ - 1 - t)) <| by
    refine ⟨fun h g hg ↦ mem_dyadicGroupCube.mpr fun l ↦ mem_dyadicGroupInterval.mpr fun t ht ↦ ?_,
      fun hsub l t ht ↦ ?_⟩
    · obtain ⟨ht₁, hdig⟩ := h l t (Finset.mem_range.mpr ht)
      rw [mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg l) t ht₁, hdig]
    · have ht₂ : t < k₂ := Finset.mem_range.mp ht
      by_cases ht₁ : t < k₁
      · obtain ⟨g, hg⟩ := dyadicGroupCube_nonempty d k₁ m₁
        exact ⟨ht₁, (mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg l) t ht₁).symm.trans
          (mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp (hsub hg) l) t ht₂)⟩
      · obtain ⟨g₀, hg₀⟩ := dyadicGroupCube_nonempty d k₁ m₁
        let g₁ := Function.update g₀ l (Function.update (g₀ l) t (g₀ l t + 1))
        have hg₁ : g₁ ∈ dyadicGroupCube d k₁ m₁ :=
          mem_dyadicGroupCube.mpr fun l' ↦ mem_dyadicGroupInterval.mpr fun s hs ↦ by
            by_cases hl' : l' = l
            · subst hl'
              simp [g₁, Function.update_of_ne (by omega : s ≠ t),
                mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg₀ l') s hs]
            · simp [g₁, Function.update_of_ne hl',
                mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg₀ l') s hs]
        have h0 := mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp (hsub hg₀) l) t ht₂
        have h1 := mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp (hsub hg₁) l) t ht₂
        simp only [g₁, Function.update_self] at h1
        exact (zero_ne_one (add_left_cancel (a := g₀ l t) (by simpa using h0.trans h1.symm))).elim

/-- Bijection between rank-$k$ parent multi-indices paired with $2^d$ binary child offsets and
rank-$(k+1)$ multi-indices. -/
lemma sum_piFinset_two_mul_add {d k : ℕ} {β : Type*} [AddCommMonoid β]
    (F : (Fin d → ℕ) → β) :
    (∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
      ∑ σ : Fin d → Fin 2, F (fun l ↦ 2 * m l + (σ l).1)) =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ (k + 1))), F q := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun p : (Fin d → ℕ) × (Fin d → Fin 2) ↦ fun _ ↦ fun l ↦ 2 * p.1 l + (p.2 l).1)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨m, σ⟩ hp
    rw [Finset.mem_product] at hp
    refine Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr ?_
    have hm_l : m l < 2 ^ k := Finset.mem_range.mp (Fintype.mem_piFinset.mp hp.1 l)
    have hσ_l : (σ l).1 < 2 := (σ l).2
    change 2 * m l + (σ l).1 < 2 ^ (k + 1); rw [pow_succ']; omega
  · rintro ⟨m₁, σ₁⟩ _ ⟨m₂, σ₂⟩ _ heq
    have hm_eq : m₁ = m₂ := funext fun l ↦ by
      have hl : 2 * m₁ l + (σ₁ l).1 = 2 * m₂ l + (σ₂ l).1 := congr_fun heq l
      have := (σ₁ l).2; have := (σ₂ l).2; omega
    have hσ_eq : σ₁ = σ₂ := funext fun l ↦ Fin.ext <| by
      have hl : 2 * m₁ l + (σ₁ l).1 = 2 * m₂ l + (σ₂ l).1 := congr_fun heq l
      have := (σ₁ l).2; have := (σ₂ l).2; omega
    exact Prod.ext hm_eq hσ_eq
  · intro q hq
    refine ⟨(fun l ↦ q l / 2, fun l ↦ ⟨q l % 2, Nat.mod_lt _ two_pos⟩), ?_,
      funext fun l ↦ Nat.div_add_mod (q l) 2⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr ?_,
      Finset.mem_univ _⟩
    dsimp only
    have hq_l : q l < 2 * 2 ^ k := by
      simpa [pow_succ'] using Finset.mem_range.mp (Fintype.mem_piFinset.mp hq l)
    omega

namespace DyadicQuasimeasure

section BasicAPI

variable {d : ℕ}

/-- Construct a `DyadicQuasimeasure d` from a set function satisfying `IsDyadicQuasimeasureFn d`. -/
def mkOfFn (f : Set (Fin d → DyadicGroup) → ℂ) (hf : IsDyadicQuasimeasureFn d f) :
    DyadicQuasimeasure d := ⟨f, hf⟩

@[simp, grind =]
lemma mkOfFn_apply (f : Set (Fin d → DyadicGroup) → ℂ) (hf : IsDyadicQuasimeasureFn d f)
    (E : Set (Fin d → DyadicGroup)) : mkOfFn f hf E = f E := by rfl

lemma isDyadicQuasimeasureFn (τ : DyadicQuasimeasure d) : IsDyadicQuasimeasureFn d τ := τ.2

@[ext]
theorem ext {τ₁ τ₂ : DyadicQuasimeasure d}
    (h : ∀ E : Set (Fin d → DyadicGroup), τ₁ E = τ₂ E) : τ₁ = τ₂ := DFunLike.ext τ₁ τ₂ h

@[simp, grind =] lemma zero_apply (E : Set (Fin d → DyadicGroup)) :
    (0 : DyadicQuasimeasure d) E = 0 := by rfl

@[simp, grind =] lemma add_apply (τ₁ τ₂ : DyadicQuasimeasure d) (E : Set (Fin d → DyadicGroup)) :
    (τ₁ + τ₂) E = τ₁ E + τ₂ E := by rfl

@[simp, grind =] lemma neg_apply (τ : DyadicQuasimeasure d) (E : Set (Fin d → DyadicGroup)) :
    (-τ) E = -τ E := by rfl

@[simp, grind =] lemma sub_apply (τ₁ τ₂ : DyadicQuasimeasure d) (E : Set (Fin d → DyadicGroup)) :
    (τ₁ - τ₂) E = τ₁ E - τ₂ E := by rfl

@[simp, grind =] lemma smul_apply (c : ℂ) (τ : DyadicQuasimeasure d)
    (E : Set (Fin d → DyadicGroup)) : (c • τ) E = c * τ E := by rfl

@[simp, grind =]
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → DyadicQuasimeasure d)
    (E : Set (Fin d → DyadicGroup)) : (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] lemma map_empty (τ : DyadicQuasimeasure d) : τ ∅ = 0 := τ.2.1

/-- Finite additivity of `τ : DyadicQuasimeasure d` over `dyadicCubeSemiring d`. -/
lemma map_sUnion (τ : DyadicQuasimeasure d) {I : Finset (Set (Fin d → DyadicGroup))}
    (hI : ↑I ⊆ dyadicCubeSemiring d)
    (hdisj : PairwiseDisjoint (I : Set (Set (Fin d → DyadicGroup))) id)
    (hmem : ⋃₀ ↑I ∈ dyadicCubeSemiring d) :
    τ (⋃₀ ↑I) = ∑ u ∈ I, τ u := τ.2.2.1 I hI hdisj hmem

/-- `DyadicQuasimeasure d` takes value $0$ outside `dyadicCubeSemiring d`. -/
lemma apply_of_notMem (τ : DyadicQuasimeasure d) {E : Set (Fin d → DyadicGroup)}
    (hE : E ∉ dyadicCubeSemiring d) : τ E = 0 := τ.2.2.2 E hE

/-- Extensionality for `DyadicQuasimeasure d` from agreement on canonical dyadic cubes. -/
theorem ext_dyadicGroupCube {τ₁ τ₂ : DyadicQuasimeasure d}
    (h : ∀ k : ℕ, ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
      τ₁ (dyadicGroupCube d k m) = τ₂ (dyadicGroupCube d k m)) : τ₁ = τ₂ := by
  ext E
  by_cases hE : E ∈ dyadicCubeSemiring d
  · rcases hE with rfl | hcube
    · simp
    · rcases isDyadicGroupCube_iff.mp hcube with ⟨k, m, hm, rfl⟩
      exact h k m hm
  · rw [τ₁.apply_of_notMem hE, τ₂.apply_of_notMem hE]

/-- View a `DyadicQuasimeasure d` as an `AddContent ℂ (dyadicCubeSemiring d)`. -/
def toAddContent (τ : DyadicQuasimeasure d) : AddContent ℂ (dyadicCubeSemiring d) where
  toFun := τ
  empty' := τ.map_empty
  sUnion' _ hI hdisj hmem := τ.map_sUnion hI hdisj hmem

@[simp, grind =] lemma toAddContent_apply (τ : DyadicQuasimeasure d)
    (E : Set (Fin d → DyadicGroup)) : τ.toAddContent E = τ E := by rfl

lemma map_biUnion {ι : Type*} (τ : DyadicQuasimeasure d) {s : Finset ι}
    {f : ι → Set (Fin d → DyadicGroup)} (hf : ∀ i ∈ s, f i ∈ dyadicCubeSemiring d)
    (hdisj : PairwiseDisjoint (s : Set ι) f) (hmem : (⋃ i ∈ s, f i) ∈ dyadicCubeSemiring d) :
    τ (⋃ i ∈ s, f i) = ∑ i ∈ s, τ (f i) :=
  addContent_biUnion (m := τ.toAddContent) hf hdisj hmem

lemma map_iUnion {ι : Type*} [Fintype ι] (τ : DyadicQuasimeasure d)
    {f : ι → Set (Fin d → DyadicGroup)} (hf : ∀ i, f i ∈ dyadicCubeSemiring d)
    (hdisj : Pairwise (Disjoint on f)) (hmem : (⋃ i, f i) ∈ dyadicCubeSemiring d) :
    τ (⋃ i, f i) = ∑ i, τ (f i) :=
  addContent_iUnion (m := τ.toAddContent) hf hdisj hmem

/-- **Forward $2^d$-Child Additivity**: $\tau(\Delta(k, m)) =
\sum_{\sigma \in \{0,1\}^d} \tau(\Delta(k+1, 2m + \sigma))$ for $m_l < 2^k$. -/
theorem apply_dyadicGroupCube_eq_sum_succ (τ : DyadicQuasimeasure d) {k : ℕ} {m : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) :
    τ (dyadicGroupCube d k m) =
      ∑ σ : Fin d → Fin 2, τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) := by
  have hchild : ∀ σ : Fin d → Fin 2,
      dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∈ dyadicCubeSemiring d := fun σ ↦
    (isDyadicGroupCube_dyadicGroupCube fun l ↦ by
      have := hm l; have := (σ l).2; rw [pow_succ']; omega).mem_dyadicCubeSemiring
  have hu := dyadicGroupCube_eq_iUnion_succ hm
  conv_lhs => rw [hu]
  exact τ.map_iUnion hchild (pairwise_disjoint_dyadicGroupCube_succ hm)
    (hu ▸ (isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring)

/-- Multi-step subdivision of `τ : DyadicQuasimeasure d` from rank $k$ to rank $k + s$. -/
theorem apply_dyadicGroupCube_eq_sum_add (τ : DyadicQuasimeasure d) {k : ℕ} {m : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) (s : ℕ) :
    τ (dyadicGroupCube d k m) =
      ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ s)),
        τ (dyadicGroupCube d (k + s) (fun l ↦ 2 ^ s * m l + m' l)) := by
  let U := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ s))
  have hb : ∀ m' ∈ U, ∀ l, 2 ^ s * m l + m' l < 2 ^ (k + s) := fun m' hm' ↦
    subcubeIndex_lt hm fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm' l)
  have hdisj : PairwiseDisjoint (U : Set (Fin d → ℕ))
      (fun m' ↦ dyadicGroupCube d (k + s) (fun l ↦ 2 ^ s * m l + m' l)) :=
    fun m₁' hm₁' m₂' hm₂' hne ↦ disjoint_dyadicGroupCube_of_ne (hb m₁' hm₁') (hb m₂' hm₂')
      fun heq ↦ hne (funext fun l ↦ Nat.add_left_cancel (congr_fun heq l))
  have hu := dyadicGroupCube_eq_biUnion_of_le (s := s) hm
  conv_lhs => rw [hu]
  exact τ.map_biUnion (fun m' hm' ↦ (isDyadicGroupCube_dyadicGroupCube (hb m' hm')
    ).mem_dyadicCubeSemiring) hdisj
    (hu ▸ (isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring)

/-- Subdivision of `τ (dyadicGroupCube d k m)` over all canonical rank-$r$ subcubes ($k \le r$)
contained in $\Delta(k, m)$. -/
theorem apply_dyadicGroupCube_eq_sum_of_le (τ : DyadicQuasimeasure d) {k r : ℕ} (hkr : k ≤ r)
    {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    τ (dyadicGroupCube d k m) =
      ∑ q ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ r)).filter
          (fun q ↦ dyadicGroupCube d r q ⊆ dyadicGroupCube d k m),
        τ (dyadicGroupCube d r q) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkr
  rw [τ.apply_dyadicGroupCube_eq_sum_add hm s]
  refine Finset.sum_bij (fun m' _ ↦ fun l ↦ 2 ^ s * m l + m' l) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m' hm'
    have hm'_lt : ∀ l, m' l < 2 ^ s := fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm' l)
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun l ↦
      Finset.mem_range.mpr (subcubeIndex_lt hm hm'_lt l),
      dyadicGroupCube_subcube_subset hm hm'_lt⟩
  · exact fun _ _ _ _ heq ↦ funext fun l ↦ Nat.add_left_cancel (congr_fun heq l)
  · intro q hq
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hq
    have hdiv := (dyadicGroupCube_subset_iff (Nat.le_add_right k s) hm
      (fun l ↦ Finset.mem_range.mp (hq.1 l))).mp hq.2
    refine ⟨fun l ↦ q l % 2 ^ s,
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
      funext fun l ↦ ?_⟩
    have hdiv_l : q l / 2 ^ s = m l := by simpa using hdiv l
    exact hdiv_l ▸ Nat.div_add_mod (q l) (2 ^ s)

/-- Nonnegativity predicate for a dyadic quasimeasure: $\tau(E) \in [0, \infty)$ for all
$E \in \mathcal{B}$. -/
def IsNonneg (τ : DyadicQuasimeasure d) : Prop :=
  ∀ E ∈ dyadicCubeSemiring d, 0 ≤ (τ E).re ∧ (τ E).im = 0

lemma isNonneg_def (τ : DyadicQuasimeasure d) :
    τ.IsNonneg = ∀ E ∈ dyadicCubeSemiring d, 0 ≤ (τ E).re ∧ (τ E).im = 0 := by rfl

@[grind =] lemma isNonneg_iff {τ : DyadicQuasimeasure d} :
    τ.IsNonneg ↔ ∀ E ∈ dyadicCubeSemiring d, 0 ≤ (τ E).re ∧ (τ E).im = 0 := Iff.rfl

/-- Characterization of `IsNonneg` on canonical dyadic cubes. -/
theorem isNonneg_iff_dyadicGroupCube {τ : DyadicQuasimeasure d} :
    τ.IsNonneg ↔
      ∀ k : ℕ, ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
        0 ≤ (τ (dyadicGroupCube d k m)).re ∧ (τ (dyadicGroupCube d k m)).im = 0 :=
  ⟨fun h k m hm ↦ h _ (isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring,
    fun h _ hE ↦ hE.elim (fun h0 ↦ by simp [h0]) fun hcube ↦ by
      rcases isDyadicGroupCube_iff.mp hcube with ⟨k, m, hm, rfl⟩
      exact h k m hm⟩

lemma IsNonneg.re_nonneg {τ : DyadicQuasimeasure d} (hτ : τ.IsNonneg)
    (E : Set (Fin d → DyadicGroup)) : 0 ≤ (τ E).re := by
  by_cases hE : E ∈ dyadicCubeSemiring d
  · exact (hτ E hE).1
  · simp [τ.apply_of_notMem hE]

lemma IsNonneg.im_eq_zero {τ : DyadicQuasimeasure d} (hτ : τ.IsNonneg)
    (E : Set (Fin d → DyadicGroup)) : (τ E).im = 0 := by
  by_cases hE : E ∈ dyadicCubeSemiring d
  · exact (hτ E hE).2
  · simp [τ.apply_of_notMem hE]

lemma IsNonneg.eq_ofReal_re {τ : DyadicQuasimeasure d} (hτ : τ.IsNonneg)
    (E : Set (Fin d → DyadicGroup)) : τ E = ((τ E).re : ℂ) := by
  apply Complex.ext <;> simp [hτ.im_eq_zero E]

end BasicAPI

end DyadicQuasimeasure

section ChildAdditivityAndExtensions

private lemma sum_subcubes_of_child_sum {d : ℕ} {τ₀ : Set (Fin d → DyadicGroup) → ℂ}
    (hchild : ∀ k : ℕ, ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
      τ₀ (dyadicGroupCube d k m) =
        ∑ σ : Fin d → Fin 2, τ₀ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1))) :
    ∀ {k : ℕ} (s : ℕ) {m : Fin d → ℕ}, (∀ l, m l < 2 ^ k) →
      τ₀ (dyadicGroupCube d k m) =
        ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ s)),
          τ₀ (dyadicGroupCube d (k + s) (fun l ↦ 2 ^ s * m l + m' l))
  | _, 0, _, _ => by
    have huniq : Fintype.piFinset (fun _ : Fin d ↦ Finset.range 1) = {0} := by
      ext m'; simp [funext_iff]
    rw [pow_zero, huniq, Finset.sum_singleton]; simp
  | k, s + 1, m, hm => by
    rw [sum_subcubes_of_child_sum hchild s hm]
    have hstep : ∀ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ s)),
        τ₀ (dyadicGroupCube d (k + s) (fun l ↦ 2 ^ s * m l + m' l)) =
          ∑ σ : Fin d → Fin 2, τ₀ (dyadicGroupCube d (k + (s + 1))
            (fun l ↦ 2 ^ (s + 1) * m l + (2 * m' l + (σ l).1))) := fun m' hm' ↦ by
      rw [hchild (k + s) _ (subcubeIndex_lt hm fun l ↦
        Finset.mem_range.mp (Fintype.mem_piFinset.mp hm' l)), ← add_assoc]
      exact Finset.sum_congr rfl fun σ _ ↦
        congrArg (τ₀ ∘ dyadicGroupCube d (k + s + 1)) (funext fun l ↦ by rw [pow_succ']; ring)
    rw [Finset.sum_congr rfl hstep]
    exact sum_piFinset_two_mul_add fun q ↦
      τ₀ (dyadicGroupCube d (k + (s + 1)) (fun l ↦ 2 ^ (s + 1) * m l + q l))

private lemma sum_filter_subcubes_of_child_sum {d : ℕ} {τ₀ : Set (Fin d → DyadicGroup) → ℂ}
    (hchild : ∀ k : ℕ, ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
      τ₀ (dyadicGroupCube d k m) =
        ∑ σ : Fin d → Fin 2, τ₀ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)))
    {k r : ℕ} (hkr : k ≤ r) {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    τ₀ (dyadicGroupCube d k m) =
      ∑ q ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ r)).filter
          (fun q ↦ dyadicGroupCube d r q ⊆ dyadicGroupCube d k m),
        τ₀ (dyadicGroupCube d r q) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkr
  rw [sum_subcubes_of_child_sum hchild s hm]
  refine Finset.sum_bij (fun m' _ ↦ fun l ↦ 2 ^ s * m l + m' l) ?_
    (fun _ _ _ _ heq ↦ funext fun l ↦ Nat.add_left_cancel (congr_fun heq l)) ?_ (fun _ _ ↦ rfl)
  · intro m' hm'
    have hm'_lt : ∀ l, m' l < 2 ^ s := fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm' l)
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun l ↦
      Finset.mem_range.mpr (subcubeIndex_lt hm hm'_lt l),
      dyadicGroupCube_subcube_subset hm hm'_lt⟩
  · intro q hq
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hq
    have hdiv := (dyadicGroupCube_subset_iff (Nat.le_add_right k s) hm
      (fun l ↦ Finset.mem_range.mp (hq.1 l))).mp hq.2
    refine ⟨fun l ↦ q l % 2 ^ s,
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
      funext fun l ↦ ?_⟩
    have hdiv_l : q l / 2 ^ s = m l := by simpa using hdiv l
    exact hdiv_l ▸ Nat.div_add_mod (q l) (2 ^ s)

/-- **$2^d$-Child Additivity Characterization of Dyadic Quasimeasures**:
`IsDyadicQuasimeasureFn d τ₀` holds iff $\tau_0(\emptyset) = 0$, $\tau_0$ vanishes outside
`dyadicCubeSemiring d`, and $\tau_0(\Delta(k, m)) = \sum_{\sigma \in \{0,1\}^d}
\tau_0(\Delta(k+1, 2m + \sigma))$ for all $k \in \mathbb{N}$ and $m_l < 2^k$. -/
theorem isDyadicQuasimeasure_iff_child_sum {d : ℕ}
    {τ₀ : Set (Fin d → DyadicGroup) → ℂ} :
    IsDyadicQuasimeasureFn d τ₀ ↔
      τ₀ ∅ = 0 ∧
      (∀ E, E ∉ dyadicCubeSemiring d → τ₀ E = 0) ∧
      ∀ k : ℕ, ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
        τ₀ (dyadicGroupCube d k m) =
          ∑ σ : Fin d → Fin 2, τ₀ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2, fun k m hm ↦
    (DyadicQuasimeasure.mkOfFn τ₀ h).apply_dyadicGroupCube_eq_sum_succ hm⟩, ?_⟩
  rintro ⟨h0, hoff, hchild⟩
  refine ⟨h0, fun I hI hdisj hmem ↦ ?_, hoff⟩
  classical
  let J := I.filter (· ≠ ∅)
  have hsum_eq : ∑ u ∈ I, τ₀ u = ∑ u ∈ J, τ₀ u := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u = ∅ <;> simp [hu, h0]
  have hsUnion_eq : ⋃₀ (J : Set (Set (Fin d → DyadicGroup))) = ⋃₀ ↑I := by
    ext g; simp only [mem_sUnion, Finset.mem_coe, J, Finset.mem_filter]
    exact ⟨fun ⟨u, ⟨hu, _⟩, hg⟩ ↦ ⟨u, hu, hg⟩,
      fun ⟨u, hu, hg⟩ ↦ ⟨u, ⟨hu, fun he ↦ by simp [he] at hg⟩, hg⟩⟩
  rw [hsum_eq, ← hsUnion_eq]
  rcases hmem with hemp | hcube
  · rw [← hsUnion_eq] at hemp
    have hJ_emp : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      (Finset.mem_filter.mp hu).2 <| Set.subset_empty_iff.mp <|
        hemp ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.mpr hu)
    rw [hemp, hJ_emp, h0, Finset.sum_empty]
  · rcases isDyadicGroupCube_iff.mp hcube with ⟨k, m, hm, hA⟩
    rw [← hsUnion_eq] at hA
    have hJ_cube : ∀ u ∈ J, IsDyadicGroupCube d u := fun u hu ↦
      (hI (Finset.mem_of_mem_filter u hu)).elim (fun h ↦ ((Finset.mem_filter.mp hu).2 h).elim) id
    let rk : Set (Fin d → DyadicGroup) → ℕ := fun u ↦
      if hu : IsDyadicGroupCube d u then (isDyadicGroupCube_iff.mp hu).choose else 0
    have hrk_spec : ∀ u (hu : IsDyadicGroupCube d u),
        ∃ mu : Fin d → ℕ, (∀ l, mu l < 2 ^ (rk u)) ∧ u = dyadicGroupCube d (rk u) mu :=
      fun u hu ↦ by
        simp only [rk, hu, ↓reduceDIte]
        exact (isDyadicGroupCube_iff.mp hu).choose_spec
    let r : ℕ := max k (J.sup rk)
    let subFin (B : Set (Fin d → DyadicGroup)) : Finset (Fin d → ℕ) :=
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ r)).filter
        (fun q ↦ dyadicGroupCube d r q ⊆ B)
    have hsub_eq : ∀ {k' : ℕ} {m' : Fin d → ℕ}, k' ≤ r → (∀ l, m' l < 2 ^ k') →
        τ₀ (dyadicGroupCube d k' m') =
          ∑ q ∈ subFin (dyadicGroupCube d k' m'), τ₀ (dyadicGroupCube d r q) :=
      fun {k'} {m'} hk' hm' ↦ by
        change _ = ∑ q ∈ @Finset.filter _ _
          (fun q ↦ Classical.propDecidable (dyadicGroupCube d r q ⊆ dyadicGroupCube d k' m'))
          (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ r)), _
        rw [Finset.filter_congr_decidable]
        exact sum_filter_subcubes_of_child_sum hchild hk' hm'
    have hu_sum : ∀ u ∈ J, τ₀ u = ∑ q ∈ subFin u, τ₀ (dyadicGroupCube d r q) := fun u hu ↦ by
      obtain ⟨mu, hmu, hu_eq⟩ := hrk_spec u (hJ_cube u hu)
      rw [hu_eq]
      exact hsub_eq (le_trans (Finset.le_sup hu) (le_max_right _ _)) hmu
    have hdisj_sub : PairwiseDisjoint (J : Set (Set (Fin d → DyadicGroup))) subFin := by
      intro u₁ hu₁ u₂ hu₂ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
      obtain ⟨g, hg⟩ := dyadicGroupCube_nonempty d r q
      exact (hdisj (Finset.mem_of_mem_filter _ hu₁) (Finset.mem_of_mem_filter _ hu₂) hne).le_bot
        ⟨(Finset.mem_filter.mp hq₁).2 hg, (Finset.mem_filter.mp hq₂).2 hg⟩
    have hbiUnion : J.biUnion subFin = subFin (⋃₀ ↑J) := by
      ext q; simp only [Finset.mem_biUnion, subFin, Finset.mem_filter]
      refine ⟨fun ⟨u, hu, hq_m, hq_s⟩ ↦
        ⟨hq_m, hq_s.trans (Set.subset_sUnion_of_mem (Finset.mem_coe.mpr hu))⟩,
        fun ⟨hq_m, hq_s⟩ ↦ ?_⟩
      obtain ⟨g, hg⟩ := dyadicGroupCube_nonempty d r q
      obtain ⟨u, huJ, hgu⟩ := Set.mem_sUnion.mp (hq_s hg)
      have huJ' : u ∈ J := Finset.mem_coe.mp huJ
      obtain ⟨mu, hmu, hu_eq⟩ := hrk_spec u (hJ_cube u huJ')
      refine ⟨u, huJ', hq_m, ?_⟩
      rw [hu_eq] at hgu ⊢
      exact (dyadicGroupCube_subset_or_disjoint_of_le
        (le_trans (Finset.le_sup huJ') (le_max_right _ _)) hmu
        (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hq_m l))).resolve_right
        fun hd_q ↦ hd_q.le_bot ⟨hg, hgu⟩
    rw [hA, hsub_eq (le_max_left _ _) hm, ← hA, ← hbiUnion, Finset.sum_biUnion hdisj_sub,
      Finset.sum_congr rfl hu_sum]

private noncomputable def cubeValuesRaw {d : ℕ} (c : ℕ → (Fin d → ℕ) → ℂ)
    (E : Set (Fin d → DyadicGroup)) : ℂ := by
  classical
  exact if hE : ∃ p : ℕ × (Fin d → ℕ), (∀ l, p.2 l < 2 ^ p.1) ∧ E = dyadicGroupCube d p.1 p.2
    then c hE.choose.1 hE.choose.2 else 0

private lemma cubeValuesRaw_dyadicGroupCube {d : ℕ} [NeZero d] (c : ℕ → (Fin d → ℕ) → ℂ)
    {k : ℕ} {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    cubeValuesRaw c (dyadicGroupCube d k m) = c k m := by
  classical
  have hE : ∃ p : ℕ × (Fin d → ℕ),
      (∀ l, p.2 l < 2 ^ p.1) ∧ dyadicGroupCube d k m = dyadicGroupCube d p.1 p.2 :=
    ⟨(k, m), hm, rfl⟩
  simp only [cubeValuesRaw, hE, ↓reduceDIte]
  have ⟨hk_eq, hm_eq⟩ := dyadicGroupCube_inj hm hE.choose_spec.1 hE.choose_spec.2
  have hp_eq : hE.choose = (k, m) := Prod.ext hk_eq.symm hm_eq.symm
  rw [hp_eq]

namespace DyadicQuasimeasure

/-- Construct a `DyadicQuasimeasure d` ($d \ge 1$) from prescribed values $c(k, m) \in \mathbb{C}$
on canonical dyadic cubes $\Delta(k, m)$ satisfying single-step $2^d$-child additivity. -/
noncomputable def ofCubeValues {d : ℕ} [NeZero d] (c : ℕ → (Fin d → ℕ) → ℂ)
    (hc : ∀ k : ℕ, ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
      c k m = ∑ σ : Fin d → Fin 2, c (k + 1) (fun l ↦ 2 * m l + (σ l).1)) :
    DyadicQuasimeasure d :=
  mkOfFn (cubeValuesRaw c) <| isDyadicQuasimeasure_iff_child_sum.mpr
    ⟨by classical
        simp only [cubeValuesRaw, dite_eq_right_iff, Prod.exists]
        rintro ⟨k, m, hm, hemp⟩
        exact (not_isDyadicGroupCube_empty d (isDyadicGroupCube_iff.mpr ⟨k, m, hm, hemp⟩)).elim,
      fun E hE ↦ by
        classical
        simp only [cubeValuesRaw, dite_eq_right_iff, Prod.exists]
        rintro ⟨k, m, hm, hEq⟩
        exact (hE (Or.inr (isDyadicGroupCube_iff.mpr ⟨k, m, hm, hEq⟩))).elim,
      fun k m hm ↦ by
        rw [cubeValuesRaw_dyadicGroupCube c hm, hc k m hm]
        refine Finset.sum_congr rfl fun σ _ ↦ (cubeValuesRaw_dyadicGroupCube c fun l ↦ ?_).symm
        have := hm l; have := (σ l).2; rw [pow_succ']; omega⟩

@[simp, grind =]
theorem ofCubeValues_dyadicGroupCube {d : ℕ} [NeZero d] (c : ℕ → (Fin d → ℕ) → ℂ)
    (hc : ∀ k : ℕ, ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
      c k m = ∑ σ : Fin d → Fin 2, c (k + 1) (fun l ↦ 2 * m l + (σ l).1))
    {k : ℕ} {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    ofCubeValues c hc (dyadicGroupCube d k m) = c k m :=
  cubeValuesRaw_dyadicGroupCube c hm

end DyadicQuasimeasure

/-- The family of clopen subsets of `Fin d → DyadicGroup` forms a ring of sets (`IsSetRing`). -/
theorem isSetRing_isClopen (d : ℕ) :
    IsSetRing {E : Set (Fin d → DyadicGroup) | IsClopen E} where
  empty_mem := isClopen_empty
  union_mem _ _ hs ht := hs.union ht
  sdiff_mem s t hs ht := by rw [Set.sdiff_eq]; exact hs.inter ht.compl

/-- Every clopen subset $E \subseteq G^d$ is, for all sufficiently large ranks $k \ge k_0$, a
pairwise disjoint union of canonical rank-$k$ dyadic cubes. -/
theorem exists_rank_isClopen_eq_biUnion_dyadicGroupCube {d : ℕ} {E : Set (Fin d → DyadicGroup)}
    (hE : IsClopen E) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
        dyadicGroupCube d k m ⊆ E ∨ Disjoint (dyadicGroupCube d k m) E) ∧
      ∃ S ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        (∀ m ∈ S, dyadicGroupCube d k m ⊆ E) ∧ E = ⋃ m ∈ S, dyadicGroupCube d k m := by
  classical
  have hcov : ∀ g : E, ∃ n : ℕ, dyadicGroupCube d n (dyadicCubeIndex d n g.1) ⊆ E := fun g ↦ by
    obtain ⟨n, -, hn⟩ := exists_dyadicGroupCube_subset_of_isOpen hE.isOpen g.2 0
    exact ⟨n, hn⟩
  choose rk hrk using hcov
  obtain ⟨F, hF⟩ := hE.isClosed.isCompact.elim_finite_subcover
    (fun g : E ↦ dyadicGroupCube d (rk g) (dyadicCubeIndex d (rk g) g.1))
    (fun _ ↦ isOpen_dyadicGroupCube _ _ _)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, self_mem_dyadicGroupCube_dyadicCubeIndex _ _ x⟩)
  refine ⟨F.sup rk, fun k hk ↦ ?_⟩
  have hdichot : ∀ m : Fin d → ℕ, (∀ l, m l < 2 ^ k) →
      dyadicGroupCube d k m ⊆ E ∨ Disjoint (dyadicGroupCube d k m) E := fun m hm ↦ by
    rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨x, hxm, hxE⟩
    obtain ⟨g, hgF, hxg⟩ := mem_iUnion₂.mp (hF hxE)
    exact ((dyadicGroupCube_subset_or_disjoint_of_le (le_trans (Finset.le_sup hgF) hk)
      (dyadicCubeIndex_lt d (rk g) g.1) hm).resolve_right fun hdisj ↦
      hdisj.le_bot ⟨hxm, hxg⟩).trans (hrk g)
  let S := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ k)).filter
    (fun m ↦ dyadicGroupCube d k m ⊆ E)
  refine ⟨hdichot, S, Finset.filter_subset _ _, fun m hmS ↦ (Finset.mem_filter.mp hmS).2, ?_⟩
  ext x
  simp only [mem_iUnion, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, exists_prop]
  refine ⟨fun hxE ↦ ?_, fun ⟨_, ⟨_, hsub⟩, hxm⟩ ↦ hsub hxm⟩
  have hxm := self_mem_dyadicGroupCube_dyadicCubeIndex d k x
  exact ⟨dyadicCubeIndex d k x, ⟨dyadicCubeIndex_lt d k x,
    (hdichot _ (dyadicCubeIndex_lt d k x)).resolve_right fun hd ↦ hd.le_bot ⟨hxm, hxE⟩⟩, hxm⟩

/-- `supClosure (dyadicCubeSemiring d)` coincides with the clopen algebra `{E | IsClopen E}`. -/
theorem supClosure_dyadicCubeSemiring_eq_isClopen (d : ℕ) :
    supClosure (dyadicCubeSemiring d) = {E : Set (Fin d → DyadicGroup) | IsClopen E} := by
  ext E
  rw [(isSetSemiring_dyadicCubeSemiring d).mem_supClosure_iff, mem_ofPred_eq]
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun hE ↦ ?_⟩
  · have hu : E = ⋃ u ∈ P.parts, u := P.sup_parts.symm.trans
      ((Finset.sup_id_set_eq_sUnion P.parts).trans (Set.sUnion_eq_biUnion.trans (by simp)))
    have hcl : IsClopen (⋃ u ∈ P.parts, u) :=
      P.parts.finite_toSet.isClopen_biUnion fun u hu' ↦
        isClopen_of_mem_dyadicCubeSemiring (hP hu')
    rwa [← hu] at hcl
  · classical
    obtain ⟨k₀, hk₀⟩ := exists_rank_isClopen_eq_biUnion_dyadicGroupCube hE
    obtain ⟨_, S, hS_sub, _, hE_eq⟩ := hk₀ k₀ le_rfl
    let J : Finset (Set (Fin d → DyadicGroup)) := S.image (dyadicGroupCube d k₀)
    have hS_lt : ∀ m ∈ S, ∀ l, m l < 2 ^ k₀ := fun m hmS l ↦
      Finset.mem_range.mp (Fintype.mem_piFinset.mp (hS_sub hmS) l)
    have hJ_sub : ↑J ⊆ dyadicCubeSemiring d := fun u hu ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨m, hmS, rfl⟩
      exact (isDyadicGroupCube_dyadicGroupCube (hS_lt m hmS)).mem_dyadicCubeSemiring
    have hJ_disj : PairwiseDisjoint (J : Set (Set (Fin d → DyadicGroup))) id :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨m₁, hm₁S, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨m₂, hm₂S, rfl⟩
        exact disjoint_dyadicGroupCube_of_ne (hS_lt m₁ hm₁S) (hS_lt m₂ hm₂S) fun heq ↦
          hne (congrArg (dyadicGroupCube d k₀) heq)
    have hJ_sup : J.sup id = E := by
      rw [Finset.sup_id_eq_sSup, sSup_eq_sUnion, Finset.coe_image, Set.sUnion_image, hE_eq]; rfl
    refine ⟨Finpartition.ofErase J (Finset.supIndep_iff_pairwiseDisjoint.mpr hJ_disj) hJ_sup, ?_⟩
    rw [Finpartition.ofErase_parts]
    exact Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset _ _)) hJ_sub

namespace DyadicQuasimeasure

private noncomputable def clopenFun {d : ℕ} (τ : DyadicQuasimeasure d)
    (E : Set (Fin d → DyadicGroup)) : ℂ := by
  classical
  exact if IsClopen E then
    τ.toAddContent.supClosure (isSetSemiring_dyadicCubeSemiring d) E else 0

private lemma clopenFun_of_isClopen {d : ℕ} (τ : DyadicQuasimeasure d)
    {E : Set (Fin d → DyadicGroup)} (hE : IsClopen E) :
    clopenFun τ E = τ.toAddContent.supClosure (isSetSemiring_dyadicCubeSemiring d) E := by
  classical simp [clopenFun, hE]

private lemma clopenFun_of_not_isClopen {d : ℕ} (τ : DyadicQuasimeasure d)
    {E : Set (Fin d → DyadicGroup)} (hE : ¬ IsClopen E) : clopenFun τ E = 0 := by
  classical simp [clopenFun, hE]

/-- Canonical finitely additive extension of `τ : DyadicQuasimeasure d` to the clopen algebra
`{E | IsClopen E}`, vanishing outside `{E | IsClopen E}`. -/
noncomputable def clopenAddContent {d : ℕ} (τ : DyadicQuasimeasure d) :
    AddContent ℂ {E : Set (Fin d → DyadicGroup) | IsClopen E} where
  toFun := clopenFun τ
  empty' := by rw [clopenFun_of_isClopen τ isClopen_empty, addContent_empty]
  sUnion' I hI hdisj hmem := by
    have hI' : ↑I ⊆ supClosure (dyadicCubeSemiring d) := by
      rwa [supClosure_dyadicCubeSemiring_eq_isClopen]
    have hmem' : ⋃₀ ↑I ∈ supClosure (dyadicCubeSemiring d) := by
      rwa [supClosure_dyadicCubeSemiring_eq_isClopen]
    rw [clopenFun_of_isClopen τ hmem, addContent_sUnion hI' hdisj hmem']
    exact Finset.sum_congr rfl fun u hu ↦ (clopenFun_of_isClopen τ (hI hu)).symm

@[simp, grind =]
theorem clopenAddContent_of_mem_dyadicCubeSemiring {d : ℕ} (τ : DyadicQuasimeasure d)
    {E : Set (Fin d → DyadicGroup)} (hE : E ∈ dyadicCubeSemiring d) :
    τ.clopenAddContent E = τ E := by
  change clopenFun τ E = τ E
  rw [clopenFun_of_isClopen τ (isClopen_of_mem_dyadicCubeSemiring hE),
    AddContent.supClosure_apply_of_mem (isSetSemiring_dyadicCubeSemiring d) _ hE]; rfl

theorem clopenAddContent_of_not_isClopen {d : ℕ} (τ : DyadicQuasimeasure d)
    {E : Set (Fin d → DyadicGroup)} (hE : ¬ IsClopen E) : τ.clopenAddContent E = 0 :=
  clopenFun_of_not_isClopen τ hE

/-- Any `AddContent ℂ {E | IsClopen E}` agreeing with `τ` on `dyadicCubeSemiring d` coincides with
`τ.clopenAddContent` on every clopen set. -/
theorem eq_clopenAddContent_of_isClopen {d : ℕ} (τ : DyadicQuasimeasure d)
    {m : AddContent ℂ {E : Set (Fin d → DyadicGroup) | IsClopen E}}
    (hm : ∀ E ∈ dyadicCubeSemiring d, m E = τ E)
    {E : Set (Fin d → DyadicGroup)} (hE : IsClopen E) :
    m E = τ.clopenAddContent E := by
  have hmem : E ∈ supClosure (dyadicCubeSemiring d) := by
    rwa [supClosure_dyadicCubeSemiring_eq_isClopen]
  obtain ⟨P, hP⟩ := (isSetSemiring_dyadicCubeSemiring d).mem_supClosure_iff.mp hmem
  have hu : E = ⋃ u ∈ P.parts, id u := P.sup_parts.symm.trans
    ((Finset.sup_id_set_eq_sUnion P.parts).trans (Set.sUnion_eq_biUnion.trans (by simp)))
  have hP_cl : ∀ u ∈ P.parts, id u ∈ {A : Set (Fin d → DyadicGroup) | IsClopen A} :=
    fun u hu' ↦ isClopen_of_mem_dyadicCubeSemiring (hP hu')
  have hu_mem : (⋃ u ∈ P.parts, id u) ∈ {A : Set (Fin d → DyadicGroup) | IsClopen A} := hu ▸ hE
  calc m E = m (⋃ u ∈ P.parts, id u) := congrArg m hu
    _ = ∑ u ∈ P.parts, m u := addContent_biUnion (m := m) hP_cl P.disjoint hu_mem
    _ = ∑ u ∈ P.parts, τ.clopenAddContent u := Finset.sum_congr rfl fun u hu' ↦ by
        rw [hm u (hP hu'), τ.clopenAddContent_of_mem_dyadicCubeSemiring (hP hu')]
    _ = τ.clopenAddContent (⋃ u ∈ P.parts, id u) :=
        (addContent_biUnion (m := τ.clopenAddContent) hP_cl P.disjoint hu_mem).symm
    _ = τ.clopenAddContent E := congrArg τ.clopenAddContent hu.symm

/-- **Unique Clopen Extension**: every `τ : DyadicQuasimeasure d` extends uniquely to an
`AddContent ℂ {E | IsClopen E}` agreeing with `τ` on `dyadicCubeSemiring d` and normalized to $0$
outside `{E | IsClopen E}`. -/
theorem existsUnique_clopenAddContent {d : ℕ} (τ : DyadicQuasimeasure d) :
    ∃! m : AddContent ℂ {E : Set (Fin d → DyadicGroup) | IsClopen E},
      (∀ E ∈ dyadicCubeSemiring d, m E = τ E) ∧ ∀ E, ¬ IsClopen E → m E = 0 := by
  refine ⟨τ.clopenAddContent, ⟨fun E hE ↦ τ.clopenAddContent_of_mem_dyadicCubeSemiring hE,
    fun E hE ↦ τ.clopenAddContent_of_not_isClopen hE⟩, fun m ⟨hm_on, hm_off⟩ ↦ ?_⟩
  ext E
  by_cases hE : IsClopen E
  · exact τ.eq_clopenAddContent_of_isClopen hm_on hE
  · rw [hm_off E hE, τ.clopenAddContent_of_not_isClopen hE]

end DyadicQuasimeasure

/-- The product Borel $\sigma$-algebra on `Fin d → DyadicGroup` is generated by
`dyadicCubeSemiring d`. -/
theorem generateFrom_dyadicCubeSemiring (d : ℕ) :
    (inferInstance : MeasurableSpace (Fin d → DyadicGroup)) =
      MeasurableSpace.generateFrom (dyadicCubeSemiring d) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun E hE ↦
    measurableSet_of_mem_dyadicCubeSemiring hE)
  refine iSup_le fun l ↦ MeasurableSpace.comap_le_iff_le_map.mpr <|
    iSup_le fun t ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦ ?_
  rw [MeasurableSpace.map_def, MeasurableSpace.map_def]
  change MeasurableSet[MeasurableSpace.generateFrom (dyadicCubeSemiring d)]
    {g : Fin d → DyadicGroup | g l t ∈ s}
  classical
  let S := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ (t + 1))).filter
    (fun m ↦ dyadicDigit (m l) 0 ∈ s)
  have hpre : {g : Fin d → DyadicGroup | g l t ∈ s} = ⋃ m ∈ S, dyadicGroupCube d (t + 1) m := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, S, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range, exists_prop]
    refine ⟨fun hgs ↦ ⟨dyadicCubeIndex d (t + 1) g, ⟨dyadicCubeIndex_lt d (t + 1) g, ?_⟩,
      self_mem_dyadicGroupCube_dyadicCubeIndex d (t + 1) g⟩, fun ⟨m, ⟨_, hms⟩, hgm⟩ ↦ ?_⟩
    · rw [dyadicCubeIndex_apply, dyadicDigit_dyadicPrefixIndex (Nat.zero_lt_succ t),
        show t + 1 - 1 - 0 = t by omega]; exact hgs
    · have hgt := mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hgm l) t (Nat.lt_succ_self t)
      rw [show t + 1 - 1 - t = 0 by omega] at hgt
      rwa [hgt]
  rw [hpre]
  exact S.finite_toSet.measurableSet_biUnion fun m hmS ↦
    MeasurableSpace.measurableSet_generateFrom
      (isDyadicGroupCube_dyadicGroupCube fun l' ↦
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hmS).1 l')
        ).mem_dyadicCubeSemiring

namespace DyadicQuasimeasure

private noncomputable def ennrealAddContent {d : ℕ} (τ : DyadicQuasimeasure d)
    (hτ : τ.IsNonneg) : AddContent ℝ≥0∞ (dyadicCubeSemiring d) where
  toFun E := ENNReal.ofReal (τ E).re
  empty' := by simp
  sUnion' I hI hdisj hmem := by
    rw [τ.map_sUnion hI hdisj hmem, Complex.re_sum,
      ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hτ.re_nonneg u]

private lemma finset_sum_image_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ≥0∞) : ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hga : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hga]; exact ih.trans le_add_self
    · rw [Finset.sum_insert hga]; exact add_le_add le_rfl ih

private lemma isSigmaSubadditive_ennrealAddContent {d : ℕ} (τ : DyadicQuasimeasure d)
    (hτ : τ.IsNonneg) : (ennrealAddContent τ hτ).IsSigmaSubadditive := by
  classical
  intro f hf hf_Union
  obtain ⟨J, hJ⟩ :=
    (isClopen_of_mem_dyadicCubeSemiring hf_Union).isClosed.isCompact.elim_finite_subcover
      f (fun i ↦ (isClopen_of_mem_dyadicCubeSemiring (hf i)).isOpen) subset_rfl
  have hJ_mem : ↑(J.image f) ⊆ dyadicCubeSemiring d := fun u hu ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, _, rfl⟩; exact hf i
  calc ennrealAddContent τ hτ (⋃ i, f i)
    _ ≤ ∑ u ∈ J.image f, ennrealAddContent τ hτ u :=
        addContent_le_sum_of_subset_sUnion (isSetSemiring_dyadicCubeSemiring d) hJ_mem
          hf_Union (by simpa [Finset.coe_image, Set.sUnion_image] using hJ)
    _ ≤ ∑ i ∈ J, ennrealAddContent τ hτ (f i) :=
        finset_sum_image_le_ennreal J f (ennrealAddContent τ hτ)
    _ ≤ ∑' i, ennrealAddContent τ hτ (f i) := sum_le_tsum J

/-- Canonical finite nonnegative $\sigma$-additive Borel `Measure` on `Fin d → DyadicGroup`
extending a nonnegative dyadic quasimeasure `τ : DyadicQuasimeasure d`. -/
noncomputable def toMeasure {d : ℕ} (τ : DyadicQuasimeasure d) (hτ : τ.IsNonneg) :
    Measure (Fin d → DyadicGroup) :=
  (ennrealAddContent τ hτ).measure (isSetSemiring_dyadicCubeSemiring d)
    (generateFrom_dyadicCubeSemiring d).le (isSigmaSubadditive_ennrealAddContent τ hτ)

@[simp, grind =]
theorem toMeasure_apply_of_mem {d : ℕ} (τ : DyadicQuasimeasure d) (hτ : τ.IsNonneg)
    {E : Set (Fin d → DyadicGroup)} (hE : E ∈ dyadicCubeSemiring d) :
    τ.toMeasure hτ E = ENNReal.ofReal (τ E).re :=
  AddContent.measure_eq (ennrealAddContent τ hτ) (isSetSemiring_dyadicCubeSemiring d)
    (generateFrom_dyadicCubeSemiring d) (isSigmaSubadditive_ennrealAddContent τ hτ) hE

instance instIsFiniteMeasureToMeasure {d : ℕ} (τ : DyadicQuasimeasure d) (hτ : τ.IsNonneg) :
    IsFiniteMeasure (τ.toMeasure hτ) where
  measure_univ_lt_top := by
    rw [τ.toMeasure_apply_of_mem hτ (univ_mem_dyadicCubeSemiring d)]; exact ENNReal.ofReal_lt_top

@[grind =]
theorem ofReal_toReal_toMeasure_of_mem {d : ℕ} (τ : DyadicQuasimeasure d) (hτ : τ.IsNonneg)
    {E : Set (Fin d → DyadicGroup)} (hE : E ∈ dyadicCubeSemiring d) :
    (((τ.toMeasure hτ E).toReal : ℝ) : ℂ) = τ E := by
  rw [τ.toMeasure_apply_of_mem hτ hE, ENNReal.toReal_ofReal (hτ.re_nonneg E),
    ← hτ.eq_ofReal_re E]

theorem toMeasure_dyadicGroupCube {d : ℕ} (τ : DyadicQuasimeasure d) (hτ : τ.IsNonneg)
    {k : ℕ} {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    τ.toMeasure hτ (dyadicGroupCube d k m) =
      ENNReal.ofReal (τ (dyadicGroupCube d k m)).re :=
  τ.toMeasure_apply_of_mem hτ (isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring

/-- **Unique Borel Measure Extension**: every nonnegative `τ : DyadicQuasimeasure d` extends
uniquely to a finite nonnegative $\sigma$-additive Borel `Measure (Fin d → DyadicGroup)` agreeing
with `τ` on `dyadicCubeSemiring d`. -/
theorem existsUnique_measure_extending {d : ℕ} (τ : DyadicQuasimeasure d) (hτ : τ.IsNonneg) :
    ∃! μ : Measure (Fin d → DyadicGroup),
      IsFiniteMeasure μ ∧ ∀ E ∈ dyadicCubeSemiring d, (((μ E).toReal : ℝ) : ℂ) = τ E := by
  refine ⟨τ.toMeasure hτ, ⟨inferInstance, fun E hE ↦ τ.ofReal_toReal_toMeasure_of_mem hτ hE⟩,
    fun μ ⟨hfin, hμ⟩ ↦ ?_⟩
  have h_eq : ∀ E ∈ dyadicCubeSemiring d, μ E = τ.toMeasure hτ E := fun E hE ↦ by
    have hre : (μ E).toReal = (τ E).re := by simpa using congrArg Complex.re (hμ E hE)
    rw [τ.toMeasure_apply_of_mem hτ hE, ← hre, ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ext_of_generate_finite (dyadicCubeSemiring d) (generateFrom_dyadicCubeSemiring d)
    (isSetSemiring_dyadicCubeSemiring d).isPiSystem h_eq
    (h_eq Set.univ (univ_mem_dyadicCubeSemiring d))

end DyadicQuasimeasure

end ChildAdditivityAndExtensions

end PaperLib.MeasureTheory
