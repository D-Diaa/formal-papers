module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Kuratowski Sequential Set Limits and Compact Tail Unions

This module develops Kuratowski sequential lower and upper set limits on arbitrary topological
spaces (with pseudometric `Metric.infDist` and first-countable sequential characterizations) and
compact tail unions for Vietoris-convergent sequences in `TopologicalSpace.Compacts X`.

## Main declarations

- `TopologicalSpace.seqSetLiminf`, `TopologicalSpace.seqSetLimsup`: Kuratowski sequential lower
  and upper set limits with definitional, membership, inclusion, closedness, monotonicity,
  constant-sequence, and closure-invariance APIs.
- `TopologicalSpace.mem_seqSetLiminf_iff_eventually_nonempty_and_infDist_lt`,
  `TopologicalSpace.seqSetLiminf_eq_setOf_tendsto_infDist_zero`: pseudometric `Metric.infDist`
  characterization explicitly guarding `Metric.infDist x ∅ = 0`.
- `TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto`,
  `TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq`: sequential and subsequential
  characterizations on first-countable spaces.
- `TopologicalSpace.Compacts.tailUnion`, `TopologicalSpace.Compacts.isCompact_tailUnion`,
  `TopologicalSpace.Compacts.iInter_tailUnion_eq`,
  `TopologicalSpace.Compacts.tendsto_measure_tailUnion`,
  `TopologicalSpace.Compacts.exists_isOpen_sandwich_of_mem_nhds`,
  `TopologicalSpace.Compacts.seqSetLiminf_eq_of_tendsto`,
  `TopologicalSpace.Compacts.seqSetLimsup_eq_of_tendsto`: compact tail unions, finite-measure
  continuity, open sandwich neighborhoods, and Kuratowski limit identification in `Compacts X`.
- Separation and non-vacuity witnesses on $\mathbb{R}$:
  `TopologicalSpace.seqSetLiminf_ne_seqSetLimsup_real_witness`,
  `TopologicalSpace.exists_notMem_seqSetLiminf_tendsto_infDist_zero_real`, and
  `TopologicalSpace.Compacts.exists_tendsto_tailUnion_real_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace TopologicalSpace

/-! ### Part 1: Kuratowski Sequential Set Limits -/

section KuratowskiLimits

variable {X : Type*} [TopologicalSpace X]

/-- The Kuratowski sequential lower limit $\liminf_{n \to \infty} S_n$ of `S : ℕ → Set X`. -/
def seqSetLiminf (S : ℕ → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (U ∩ S n).Nonempty}

lemma seqSetLiminf_def (S : ℕ → Set X) :
    seqSetLiminf S = {x | ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (U ∩ S n).Nonempty} := rfl

@[simp, grind =] lemma mem_seqSetLiminf_iff {S : ℕ → Set X} {x : X} :
    x ∈ seqSetLiminf S ↔ ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (U ∩ S n).Nonempty := Iff.rfl

/-- The Kuratowski sequential upper limit $\limsup_{n \to \infty} S_n$ of `S : ℕ → Set X`. -/
def seqSetLimsup (S : ℕ → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (U ∩ S n).Nonempty}

lemma seqSetLimsup_def (S : ℕ → Set X) :
    seqSetLimsup S = {x | ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (U ∩ S n).Nonempty} := rfl

@[simp, grind =] lemma mem_seqSetLimsup_iff {S : ℕ → Set X} {x : X} :
    x ∈ seqSetLimsup S ↔ ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (U ∩ S n).Nonempty := Iff.rfl

lemma mem_seqSetLiminf_iff_isOpen {S : ℕ → Set X} {x : X} :
    x ∈ seqSetLiminf S ↔ ∀ U, IsOpen U → x ∈ U → ∀ᶠ n in atTop, (U ∩ S n).Nonempty :=
  ⟨fun hx U hU hxU ↦ hx U (hU.mem_nhds hxU), fun hx _ hU ↦
    let ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
    (hx V hV hxV).mono fun _ h ↦ h.mono (inter_subset_inter_left _ hVU)⟩

lemma mem_seqSetLimsup_iff_isOpen {S : ℕ → Set X} {x : X} :
    x ∈ seqSetLimsup S ↔ ∀ U, IsOpen U → x ∈ U → ∃ᶠ n in atTop, (U ∩ S n).Nonempty :=
  ⟨fun hx U hU hxU ↦ hx U (hU.mem_nhds hxU), fun hx _ hU ↦
    let ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
    (hx V hV hxV).mono fun _ h ↦ h.mono (inter_subset_inter_left _ hVU)⟩

/-- The Kuratowski sequential lower limit is contained in the upper limit. -/
theorem seqSetLiminf_subset_seqSetLimsup (S : ℕ → Set X) : seqSetLiminf S ⊆ seqSetLimsup S :=
  fun _ hx U hU ↦ (hx U hU).frequently

/-- The Kuratowski sequential lower limit is always a closed set. -/
theorem isClosed_seqSetLiminf (S : ℕ → Set X) : IsClosed (seqSetLiminf S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [mem_compl_iff, mem_seqSetLiminf_iff_isOpen] at hx
  obtain ⟨U, hU, hxU, hnot⟩ : ∃ U, IsOpen U ∧ x ∈ U ∧ ¬ ∀ᶠ n in atTop, (U ∩ S n).Nonempty := by
    simpa [not_forall] using hx
  exact mem_of_superset (hU.mem_nhds hxU) fun _ hyU hy ↦
    hnot (mem_seqSetLiminf_iff_isOpen.mp hy U hU hyU)

/-- The Kuratowski sequential upper limit is always a closed set. -/
theorem isClosed_seqSetLimsup (S : ℕ → Set X) : IsClosed (seqSetLimsup S) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [mem_compl_iff, mem_seqSetLimsup_iff_isOpen] at hx
  obtain ⟨U, hU, hxU, hnot⟩ : ∃ U, IsOpen U ∧ x ∈ U ∧ ¬ ∃ᶠ n in atTop, (U ∩ S n).Nonempty := by
    simpa [not_forall] using hx
  exact mem_of_superset (hU.mem_nhds hxU) fun _ hyU hy ↦
    hnot (mem_seqSetLimsup_iff_isOpen.mp hy U hU hyU)

@[simp, grind =] lemma closure_seqSetLiminf_eq (S : ℕ → Set X) :
    closure (seqSetLiminf S) = seqSetLiminf S := (isClosed_seqSetLiminf S).closure_eq

@[simp, grind =] lemma closure_seqSetLimsup_eq (S : ℕ → Set X) :
    closure (seqSetLimsup S) = seqSetLimsup S := (isClosed_seqSetLimsup S).closure_eq

/-- Eventual monotonicity of `TopologicalSpace.seqSetLiminf`. -/
theorem seqSetLiminf_mono {S T : ℕ → Set X} (hST : ∀ᶠ n in atTop, S n ⊆ T n) :
    seqSetLiminf S ⊆ seqSetLiminf T := fun _ hx U hU ↦
  (hx U hU).and hST |>.mono fun _ ⟨h1, h2⟩ ↦ h1.mono (inter_subset_inter_right U h2)

/-- Eventual monotonicity of `TopologicalSpace.seqSetLimsup`. -/
theorem seqSetLimsup_mono {S T : ℕ → Set X} (hST : ∀ᶠ n in atTop, S n ⊆ T n) :
    seqSetLimsup S ⊆ seqSetLimsup T := fun _ hx U hU ↦
  ((hx U hU).and_eventually hST).mono fun _ ⟨h1, h2⟩ ↦ h1.mono (inter_subset_inter_right U h2)

/-- The Kuratowski sequential lower limit of a constant sequence equals the closure of the set. -/
@[simp] theorem seqSetLiminf_const (A : Set X) : seqSetLiminf (fun _ ↦ A) = closure A := by
  ext x; rw [mem_seqSetLiminf_iff_isOpen, mem_closure_iff]; simp only [eventually_const]

/-- The Kuratowski sequential upper limit of a constant sequence equals the closure of the set. -/
@[simp] theorem seqSetLimsup_const (A : Set X) : seqSetLimsup (fun _ ↦ A) = closure A := by
  ext x; rw [mem_seqSetLimsup_iff_isOpen, mem_closure_iff]; simp only [frequently_const]

private lemma nonempty_inter_closure_iff_of_isOpen {U A : Set X} (hU : IsOpen U) :
    (U ∩ closure A).Nonempty ↔ (U ∩ A).Nonempty :=
  ⟨fun ⟨_, hyU, hyc⟩ ↦ mem_closure_iff.mp hyc U hU hyU,
    fun h ↦ h.mono (inter_subset_inter_right U subset_closure)⟩

/-- Replacing each term $S_n$ by its closure leaves `TopologicalSpace.seqSetLiminf` unchanged. -/
@[simp]
theorem seqSetLiminf_closure (S : ℕ → Set X) :
    seqSetLiminf (fun n ↦ closure (S n)) = seqSetLiminf S := by
  ext x; simp_rw [mem_seqSetLiminf_iff_isOpen]
  exact forall_congr' fun _ ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦
    eventually_congr (Eventually.of_forall fun _ ↦ nonempty_inter_closure_iff_of_isOpen hU)

/-- Replacing each term $S_n$ by its closure leaves `TopologicalSpace.seqSetLimsup` unchanged. -/
@[simp]
theorem seqSetLimsup_closure (S : ℕ → Set X) :
    seqSetLimsup (fun n ↦ closure (S n)) = seqSetLimsup S := by
  ext x; simp_rw [mem_seqSetLimsup_iff_isOpen]
  exact forall_congr' fun _ ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦
    frequently_congr (Eventually.of_forall fun _ ↦ nonempty_inter_closure_iff_of_isOpen hU)

end KuratowskiLimits

section MetricCharacterization

variable {X : Type*} [PseudoMetricSpace X]

/-- Pseudometric characterization of `TopologicalSpace.seqSetLiminf` via `Metric.infDist`, with an
explicit nonemptiness guard excluding Mathlib's totalized default `Metric.infDist x ∅ = 0`. -/
theorem mem_seqSetLiminf_iff_eventually_nonempty_and_infDist_lt {S : ℕ → Set X} {x : X} :
    x ∈ seqSetLiminf S ↔
      ∀ ε > 0, ∀ᶠ n in atTop, (S n).Nonempty ∧ Metric.infDist x (S n) < ε := by
  rw [mem_seqSetLiminf_iff]
  refine ⟨fun hx ε hε ↦ (hx (Metric.ball x ε) (Metric.ball_mem_nhds x hε)).mono
    fun _ ⟨y, hyB, hyS⟩ ↦ ⟨⟨y, hyS⟩, (Metric.infDist_lt_iff ⟨y, hyS⟩).mpr
      ⟨y, hyS, by simpa [Metric.mem_ball, dist_comm] using hyB⟩⟩, fun hx U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine (hx ε hε).mono fun _ ⟨hne, hlt⟩ ↦ ?_
  obtain ⟨y, hyS, hyd⟩ := (Metric.infDist_lt_iff hne).mp hlt
  exact ⟨y, hball (by simpa [Metric.mem_ball, dist_comm] using hyd), hyS⟩

/-- For an eventually nonempty sequence of subsets in a pseudometric space,
`TopologicalSpace.seqSetLiminf` consists precisely of the points whose `Metric.infDist` to $S_n$
converges to $0$. -/
theorem seqSetLiminf_eq_setOf_tendsto_infDist_zero {S : ℕ → Set X}
    (hS : ∀ᶠ n in atTop, (S n).Nonempty) :
    seqSetLiminf S = {x | Tendsto (fun n ↦ Metric.infDist x (S n)) atTop (𝓝 0)} := by
  ext x
  rw [mem_seqSetLiminf_iff_eventually_nonempty_and_infDist_lt, mem_ofPred_eq, Metric.tendsto_atTop]
  refine ⟨fun hx ε hε ↦ ?_, fun hx ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hx ε hε)
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]; exact (hN n hn).2⟩
  · filter_upwards [hS, eventually_atTop.mpr (hx ε hε)] with n hne hlt
    exact ⟨hne, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt⟩

end MetricCharacterization

section FirstCountableCharacterization

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- Sequential characterization of `TopologicalSpace.seqSetLiminf` in a first-countable space. -/
theorem mem_seqSetLiminf_iff_exists_tendsto {S : ℕ → Set X} {x : X} :
    x ∈ seqSetLiminf S ↔
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ S n := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu, hS⟩ U hU ↦
    (hu.eventually hU).and hS |>.mono fun n ⟨hnU, hnS⟩ ↦ ⟨u n, hnU, hnS⟩⟩
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  choose N hN using fun k ↦ eventually_atTop.mp (hx (V k) (hV.mem k))
  let M : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hM_step : ∀ k, M k < M (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ hM_step
  have hN_le_M : ∀ k, N k ≤ M k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hex : ∀ n, ∃ k, n < M (k + 1) := fun n ↦ ⟨n, lt_of_le_of_lt (hM_mono.id_le n) (hM_step n)⟩
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hidx_le : ∀ n ≥ M 0, M (idx n) ≤ n := fun n hn ↦ by
    cases hk : idx n with
    | zero => exact hn
    | succ j =>
      exact Nat.le_of_not_lt (Nat.find_min (hex n) (by change j < idx n; rw [hk]; omega))
  have hu_ex : ∀ n, ∃ y : X, M 0 ≤ n → y ∈ V (idx n) ∩ S n := fun n ↦ by
    by_cases h : M 0 ≤ n
    · obtain ⟨y, hy⟩ := hN (idx n) n ((hN_le_M (idx n)).trans (hidx_le n h))
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨x, fun h' ↦ absurd h' h⟩
  choose u hu using hu_ex
  refine ⟨u, hV.toHasBasis.tendsto_right_iff.mpr fun j _ ↦
    eventually_atTop.mpr ⟨M j, fun n hn ↦ ?_⟩,
    eventually_atTop.mpr ⟨M 0, fun n hn ↦ (hu n hn).2⟩⟩
  have hn0 : M 0 ≤ n := (hM_mono.monotone (Nat.zero_le j)).trans hn
  have hj_le : j ≤ idx n := by
    by_contra hlt
    exact not_lt_of_ge hn (lt_of_lt_of_le (Nat.find_spec (hex n))
      (hM_mono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))))
  exact hV.antitone hj_le (hu n hn0).1

/-- Subsequential characterization of `TopologicalSpace.seqSetLimsup` in a first-countable space. -/
theorem mem_seqSetLimsup_iff_exists_subseq {S : ℕ → Set X} {x : X} :
    x ∈ seqSetLimsup S ↔
      ∃ (φ : ℕ → ℕ) (u : ℕ → X),
        StrictMono φ ∧ Tendsto u atTop (𝓝 x) ∧ ∀ k, u k ∈ S (φ k) := by
  refine ⟨fun hx ↦ ?_, fun ⟨φ, u, hφ, hu, hS⟩ U hU ↦ frequently_atTop.mpr fun N ↦ ?_⟩
  · obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
    have hstep : ∀ (k m : ℕ), ∃ n > m, (V k ∩ S n).Nonempty := fun k m ↦ by
      obtain ⟨n, hn, hne⟩ := frequently_atTop.mp (hx (V k) (hV.mem k)) (m + 1)
      exact ⟨n, Nat.lt_of_succ_le hn, hne⟩
    have h0 : ∃ n, (V 0 ∩ S n).Nonempty := by
      obtain ⟨n, -, hne⟩ := frequently_atTop.mp (hx (V 0) (hV.mem 0)) 0; exact ⟨n, hne⟩
    let φ : ℕ → ℕ := Nat.rec h0.choose fun k prev ↦ (hstep (k + 1) prev).choose
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1) (φ k)).choose_spec.1
    have hφ_ne : ∀ k, (V k ∩ S (φ k)).Nonempty := fun k ↦ by
      cases k <;> [exact h0.choose_spec; exact (hstep (_ + 1) (φ _)).choose_spec.2]
    choose u hu using hφ_ne
    exact ⟨φ, u, hφ_mono, hV.toHasBasis.tendsto_right_iff.mpr fun j _ ↦
      eventually_atTop.mpr ⟨j, fun k hk ↦ hV.antitone hk (hu k).1⟩, fun k ↦ (hu k).2⟩
  · obtain ⟨K, hK⟩ := eventually_atTop.mp (hu.eventually hU)
    exact ⟨φ (max N K), (le_max_left N K).trans (hφ.id_le _),
      u (max N K), hK _ (le_max_right N K), hS _⟩

end FirstCountableCharacterization

/-! ### Part 2: Compact Tail Unions and Vietoris Limits in `Compacts X` -/

namespace Compacts

section TailUnion

variable {X : Type*} [TopologicalSpace X]

/-- The $m$-th tail union $K_0 \cup \bigcup_{n \ge m} K_n$ for `K₀ : Compacts X` and
`K : ℕ → Compacts X`. -/
def tailUnion (K₀ : Compacts X) (K : ℕ → Compacts X) (m : ℕ) : Set X :=
  (K₀ : Set X) ∪ ⋃ n ≥ m, (K n : Set X)

lemma tailUnion_def (K₀ : Compacts X) (K : ℕ → Compacts X) (m : ℕ) :
    K₀.tailUnion K m = (K₀ : Set X) ∪ ⋃ n ≥ m, (K n : Set X) := rfl

lemma subset_tailUnion_left (K₀ : Compacts X) (K : ℕ → Compacts X) (m : ℕ) :
    (K₀ : Set X) ⊆ K₀.tailUnion K m := subset_union_left

lemma subset_tailUnion_of_le (K₀ : Compacts X) (K : ℕ → Compacts X) {m n : ℕ} (hmn : m ≤ n) :
    (K n : Set X) ⊆ K₀.tailUnion K m := fun _ hx ↦ Or.inr (mem_iUnion₂.mpr ⟨n, hmn, hx⟩)

/-- Tail unions form a decreasing sequence of sets in the tail index $m$. -/
theorem antitone_tailUnion (K₀ : Compacts X) (K : ℕ → Compacts X) :
    Antitone (K₀.tailUnion K) := fun _ _ h ↦ union_subset_union_right _
  (iUnion₂_subset fun n hn ↦ subset_iUnion₂_of_subset n (h.trans hn) .rfl)

/-- If $K_n \to K_0$ in the Vietoris topology on `Compacts X`, every tail union is compact. -/
theorem isCompact_tailUnion {K₀ : Compacts X} {K : ℕ → Compacts X}
    (hK : Tendsto K atTop (𝓝 K₀)) (m : ℕ) : IsCompact (K₀.tailUnion K m) := by
  have hshift : Tendsto (fun j ↦ K (j + m)) atTop (𝓝 K₀) := hK.comp (tendsto_add_atTop_nat m)
  have heq : K₀.tailUnion K m = ⋃ L ∈ insert K₀ (range fun j ↦ K (j + m)), (L : Set X) := by
    ext x
    simp only [tailUnion_def, mem_union, mem_iUnion, mem_insert_iff, mem_range, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro (hx | ⟨n, hmn, hxn⟩)
      · exact ⟨K₀, Or.inl rfl, hx⟩
      · exact ⟨K n, Or.inr ⟨n - m, by rw [Nat.sub_add_cancel hmn]⟩, hxn⟩
    · rintro ⟨L, rfl | ⟨j, rfl⟩, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨j + m, Nat.le_add_left m j, hx⟩
  rw [heq]
  exact isCompact_biUnion_coe_of_isCompact hshift.isCompact_insert_range

/-- In a Hausdorff space, the intersection of all tail unions of $K_n \to K_0$ equals $K_0$. -/
theorem iInter_tailUnion_eq [T2Space X] {K₀ : Compacts X} {K : ℕ → Compacts X}
    (hK : Tendsto K atTop (𝓝 K₀)) : ⋂ m : ℕ, K₀.tailUnion K m = (K₀ : Set X) := by
  refine subset_antisymm ?_ (subset_iInter fun m ↦ subset_tailUnion_left K₀ K m)
  intro x hx
  by_contra hx0
  obtain ⟨U, V, hU, -, hK₀U, hxV, hUV⟩ := K₀.isCompact.separation_of_notMem hx0
  obtain ⟨m, hm⟩ :=
    eventually_atTop.mp (hK.eventually ((isOpen_subsets_of_isOpen hU).mem_nhds hK₀U))
  exact hUV.notMem_of_mem_left
    ((union_subset hK₀U (iUnion₂_subset fun n hn ↦ hm n hn)) (mem_iInter.mp hx m)) hxV

/-- For a finite measure on a Hausdorff space with measurable open sets, the measures of the tail
unions of $K_n \to K_0$ converge to $\mu(K_0)$. -/
theorem tendsto_measure_tailUnion [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {K₀ : Compacts X} {K : ℕ → Compacts X}
    (hK : Tendsto K atTop (𝓝 K₀)) :
    Tendsto (fun m ↦ μ (K₀.tailUnion K m)) atTop (𝓝 (μ (K₀ : Set X))) := by
  rw [← iInter_tailUnion_eq hK]
  exact tendsto_measure_iInter_atTop
    (fun m ↦ (isCompact_tailUnion hK m).isClosed.measurableSet.nullMeasurableSet)
    (antitone_tailUnion K₀ K) ⟨0, measure_ne_top μ _⟩

/-- Every Vietoris neighborhood $W \in \mathcal{N}(K_0)$ in `Compacts X` contains an open-sandwich
neighborhood $\{K \in \mathcal{K}(X) \mid K_0 \subseteq K \subseteq G\}$ for some open
$G \supseteq K_0$. -/
theorem exists_isOpen_sandwich_of_mem_nhds {K₀ : Compacts X} {W : Set (Compacts X)}
    (hW : W ∈ 𝓝 K₀) :
    ∃ G : Set X, IsOpen G ∧ (K₀ : Set X) ⊆ G ∧
      ∀ K : Compacts X, (K₀ : Set X) ⊆ K → (K : Set X) ⊆ G → K ∈ W := by
  rw [Compacts.isTopologicalBasis.mem_nhds_iff] at hW
  obtain ⟨_, ⟨u, ⟨-, hu_open⟩, rfl⟩, ⟨hK₀_sub, hK₀_hit⟩, hBW⟩ := hW
  exact ⟨⋃₀ u, isOpen_sUnion hu_open, hK₀_sub, fun _ hK₀K hKG ↦
    hBW ⟨hKG, fun U hU ↦ (hK₀_hit U hU).mono (inter_subset_inter_left U hK₀K)⟩⟩

/-- Along $K_n \to K_0$ in `Compacts X`, $K_0$ lies in the Kuratowski lower limit of $(K_n)$. -/
theorem subset_seqSetLiminf_of_tendsto {K₀ : Compacts X} {K : ℕ → Compacts X}
    (hK : Tendsto K atTop (𝓝 K₀)) : (K₀ : Set X) ⊆ seqSetLiminf (fun n ↦ (K n : Set X)) := by
  intro x hx
  rw [mem_seqSetLiminf_iff_isOpen]
  intro U hU hxU
  exact (hK.eventually ((isOpen_inter_nonempty_of_isOpen hU).mem_nhds ⟨x, hx, hxU⟩)).mono
    fun _ h ↦ h.mono (inter_comm _ _).subset

/-- In a Hausdorff space, the Kuratowski upper limit of $K_n \to K_0$ is contained in $K_0$. -/
theorem seqSetLimsup_subset_of_tendsto [T2Space X] {K₀ : Compacts X} {K : ℕ → Compacts X}
    (hK : Tendsto K atTop (𝓝 K₀)) : seqSetLimsup (fun n ↦ (K n : Set X)) ⊆ (K₀ : Set X) := by
  intro x hx
  by_contra hx0
  obtain ⟨U, V, hU, hV, hK₀U, hxV, hUV⟩ := K₀.isCompact.separation_of_notMem hx0
  obtain ⟨_, ⟨_, hyV, hyK⟩, hKnU⟩ := ((mem_seqSetLimsup_iff_isOpen.mp hx V hV hxV).and_eventually
    (hK.eventually ((isOpen_subsets_of_isOpen hU).mem_nhds hK₀U))).exists
  exact hUV.notMem_of_mem_left (hKnU hyK) hyV

/-- In a Hausdorff space, a Vietoris-convergent sequence $K_n \to K_0$ has Kuratowski lower limit
equal to $K_0$. -/
theorem seqSetLiminf_eq_of_tendsto [T2Space X] {K₀ : Compacts X} {K : ℕ → Compacts X}
    (hK : Tendsto K atTop (𝓝 K₀)) : seqSetLiminf (fun n ↦ (K n : Set X)) = (K₀ : Set X) :=
  subset_antisymm
    ((seqSetLiminf_subset_seqSetLimsup _).trans (seqSetLimsup_subset_of_tendsto hK))
    (subset_seqSetLiminf_of_tendsto hK)

/-- In a Hausdorff space, a Vietoris-convergent sequence $K_n \to K_0$ has Kuratowski upper limit
equal to $K_0$. -/
theorem seqSetLimsup_eq_of_tendsto [T2Space X] {K₀ : Compacts X} {K : ℕ → Compacts X}
    (hK : Tendsto K atTop (𝓝 K₀)) : seqSetLimsup (fun n ↦ (K n : Set X)) = (K₀ : Set X) :=
  subset_antisymm (seqSetLimsup_subset_of_tendsto hK)
    ((subset_seqSetLiminf_of_tendsto hK).trans (seqSetLiminf_subset_seqSetLimsup _))

end TailUnion

end Compacts

/-! ### Part 3: Non-Vacuity and Separation Witnesses on `ℝ` -/

section Witnesses

/-- Separation witness on $\mathbb{R}$: the alternating sequence $\{0\}, \{1\}, \{0\}, \dots$ has
empty Kuratowski lower limit and upper limit $\{0, 1\}$. -/
theorem seqSetLiminf_ne_seqSetLimsup_real_witness :
    let S : ℕ → Set ℝ := fun n ↦ if Even n then {0} else {1}
    seqSetLiminf S = ∅ ∧ seqSetLimsup S = {0, 1} ∧ seqSetLiminf S ≠ seqSetLimsup S := by
  intro S
  have hliminf : seqSetLiminf S = ∅ := by
    ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
    rcases (by by_cases h : x = 0 <;> [right; left] <;> simp [h] : x ≠ 0 ∨ x ≠ 1) with hx0 | hx1
    · obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (hx {(0 : ℝ)}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hx0))
      obtain ⟨_, hy1, hy2⟩ := hN (2 * N) (by omega)
      have he : Even (2 * N) := ⟨N, by omega⟩
      simp only [S, he, ↓reduceIte, mem_singleton_iff] at hy2; exact hy1 hy2
    · obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (hx {(1 : ℝ)}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hx1))
      obtain ⟨_, hy1, hy2⟩ := hN (2 * N + 1) (by omega)
      have ho : ¬ Even (2 * N + 1) := by simp
      simp only [S, ho, ↓reduceIte, mem_singleton_iff] at hy2; exact hy1 hy2
  have hlimsup : seqSetLimsup S = {0, 1} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot
      have hopen : IsOpen ({(0 : ℝ), 1}ᶜ) :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl
      obtain ⟨n, -, ⟨_, hy1, hy2⟩⟩ :=
        frequently_atTop.mp (hx _ (hopen.mem_nhds (by simp [hnot]))) 0
      by_cases he : Even n <;> simp [S, he] at hy2 <;> simp [hy2] at hy1
    · rintro (rfl | rfl)
      · exact mem_seqSetLimsup_iff_isOpen.mpr fun _ _ hU ↦ frequently_atTop.mpr fun N ↦
          ⟨2 * N, by omega, 0, hU, by have h : Even (2 * N) := ⟨N, by omega⟩; simp [S, h]⟩
      · exact mem_seqSetLimsup_iff_isOpen.mpr fun _ _ hU ↦ frequently_atTop.mpr fun N ↦
          ⟨2 * N + 1, by omega, 1, hU, by simp [S]⟩
  exact ⟨hliminf, hlimsup, by rw [hliminf, hlimsup]; exact (insert_nonempty 0 {1}).ne_empty.symm⟩

/-- Sharpness witness for the nonemptiness guard in
`TopologicalSpace.seqSetLiminf_eq_setOf_tendsto_infDist_zero`. -/
theorem exists_notMem_seqSetLiminf_tendsto_infDist_zero_real :
    ∃ (S : ℕ → Set ℝ) (x : ℝ),
      Tendsto (fun n ↦ Metric.infDist x (S n)) atTop (𝓝 0) ∧ x ∉ seqSetLiminf S :=
  ⟨fun _ ↦ ∅, 0, by simp [Metric.infDist_empty], by simp⟩

/-- Non-vacuity witness on `Compacts ℝ`: the singletons `{1 / (n + 1 : ℝ)}` converge in the
Vietoris topology to `{0}`, with compact tail unions whose intersection equals `{0}`. -/
theorem Compacts.exists_tendsto_tailUnion_real_witness :
    ∃ (K₀ : Compacts ℝ) (K : ℕ → Compacts ℝ),
      Tendsto K atTop (𝓝 K₀) ∧ (∀ m, IsCompact (K₀.tailUnion K m)) ∧
        ⋂ m : ℕ, K₀.tailUnion K m = (K₀ : Set ℝ) ∧ K 0 ≠ K₀ := by
  have hlim : Tendsto (fun n : ℕ ↦ ({1 / ((n : ℝ) + 1)} : Compacts ℝ)) atTop (𝓝 {0}) :=
    (Compacts.continuous_singleton.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨{0}, fun n ↦ {1 / ((n : ℝ) + 1)}, hlim,
    fun m ↦ Compacts.isCompact_tailUnion hlim m, Compacts.iInter_tailUnion_eq hlim, by simp⟩

end Witnesses

end TopologicalSpace
