module

public import PaperLib.Topology.Hyperspace.HitMissTopology
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Wijsman Hypertopology, Full Fell Topology, and Painlevé–Kuratowski Convergence

This module develops the Wijsman hypertopology $\tau_W$ on `TopologicalSpace.NonemptyCloseds M`
for any pseudometric space $(M, d)$, together with the full Fell topology $\tau_F$ and
Painlevé–Kuratowski convergence topology $\tau_K$ on `TopologicalSpace.Closeds X`.

## Main declarations

- `PaperLib.TopologicalSpace.NonemptyCloseds.wijsman`: the Wijsman topology on `NonemptyCloseds M`,
  defined as the initial topology of the point-to-set distance maps $A \mapsto d(x, A)$ for
  $x \in M$.
- `PaperLib.TopologicalSpace.NonemptyCloseds.tendsto_wijsman_iff`,
  `PaperLib.TopologicalSpace.NonemptyCloseds.continuous_wijsman_iff`,
  `PaperLib.TopologicalSpace.NonemptyCloseds.isOpen_wijsman_infDist_lt`,
  `PaperLib.TopologicalSpace.NonemptyCloseds.isOpen_wijsman_lt_infDist`,
  `PaperLib.TopologicalSpace.NonemptyCloseds.isOpen_wijsman_hit`,
  `PaperLib.TopologicalSpace.NonemptyCloseds.isOpen_wijsman_miss_compl`: neighborhood, continuity,
  and hit/miss openness criteria for `NonemptyCloseds.wijsman`.
- `PaperLib.TopologicalSpace.NonemptyCloseds.wijsman_le_fell`: on every pseudometric space, every
  Fell-open subset of `NonemptyCloseds M` is Wijsman-open.
- `PaperLib.TopologicalSpace.Closeds.fell`,
  `PaperLib.TopologicalSpace.Closeds.fell_eq_induced_toCloseds`: the Fell topology on the full
  closed hyperspace `Closeds X` (including $\emptyset$) and its restriction to
  `NonemptyCloseds X`.
- `PaperLib.TopologicalSpace.Closeds.IsPainleveKuratowskiLimit`,
  `PaperLib.TopologicalSpace.Closeds.painleveKuratowskiTopology`,
  `PaperLib.TopologicalSpace.Closeds.painleveKuratowskiTopology_le_fell`: Painlevé–Kuratowski filter
  convergence and its associated filter/net topology $\tau_K$, which is finer than `Closeds.fell`.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped Topology

namespace PaperLib.TopologicalSpace

/-! ### Part 1: The Wijsman Hypertopology on `NonemptyCloseds M` -/

namespace NonemptyCloseds

section Wijsman

open _root_.TopologicalSpace.NonemptyCloseds (fell fell_eq_generateFrom hit mem_miss miss miss_univ)

variable (M : Type*) [PseudoMetricSpace M]

/-- The **Wijsman topology** $\tau_W$ on `NonemptyCloseds M`, defined as the initial topology
induced by the point-to-set distance evaluations $A \mapsto \mathrm{Metric.infDist}\ x\ A$ for
$x \in M$. -/
@[instance_reducible]
noncomputable def wijsman : TopologicalSpace (NonemptyCloseds M) :=
  .induced (fun A : NonemptyCloseds M ↦ fun x : M ↦ Metric.infDist x (A : Set M)) inferInstance

/-- Definitional unfolding of `NonemptyCloseds.wijsman`. -/
theorem wijsman_def :
    wijsman M =
      .induced (fun A : NonemptyCloseds M ↦ fun x : M ↦ Metric.infDist x (A : Set M))
        inferInstance := by rfl

variable {M}

/-- Filter convergence in `NonemptyCloseds.wijsman M` is pointwise convergence of point-to-set
distances $d(x, A)$. -/
theorem tendsto_wijsman_iff {ι : Type*} {l : Filter ι} {F : ι → NonemptyCloseds M}
    {A : NonemptyCloseds M} :
    Tendsto F l (@nhds _ (wijsman M) A) ↔
      ∀ x : M, Tendsto (fun i ↦ Metric.infDist x (F i : Set M)) l
        (𝓝 (Metric.infDist x (A : Set M))) := by
  rw [wijsman, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

/-- Continuity criterion into `NonemptyCloseds.wijsman M`. -/
theorem continuous_wijsman_iff {Z : Type*} [TopologicalSpace Z] {φ : Z → NonemptyCloseds M} :
    Continuous[‹TopologicalSpace Z›, wijsman M] φ ↔
      ∀ x : M, Continuous fun z ↦ Metric.infDist x (φ z : Set M) := by
  rw [wijsman, continuous_induced_rng, continuous_pi_iff]
  rfl

/-- For each $x \in M$, the point-to-set distance map $A \mapsto d(x, A)$ is continuous for
`NonemptyCloseds.wijsman M`. -/
theorem continuous_wijsman_infDist (x : M) :
    Continuous[wijsman M, inferInstance] (fun A ↦ Metric.infDist x (A : Set M)) := by
  let _ := wijsman M
  exact continuous_wijsman_iff.mp continuous_id x

/-- Lower Wijsman subbasic sets $\{A \mid d(x, A) < r\}$ are open in `wijsman M`. -/
theorem isOpen_wijsman_infDist_lt (x : M) (r : ℝ) :
    IsOpen[wijsman M] {A : NonemptyCloseds M | Metric.infDist x (A : Set M) < r} := by
  let _ := wijsman M
  exact isOpen_lt (continuous_wijsman_infDist x) continuous_const

/-- Upper Wijsman subbasic sets $\{A \mid r < d(x, A)\}$ are open in `wijsman M`. -/
theorem isOpen_wijsman_lt_infDist (x : M) (r : ℝ) :
    IsOpen[wijsman M] {A : NonemptyCloseds M | r < Metric.infDist x (A : Set M)} := by
  let _ := wijsman M
  exact isOpen_lt continuous_const (continuous_wijsman_infDist x)

/-- Every open hit set `hit U` is open in `NonemptyCloseds.wijsman M`. -/
theorem isOpen_wijsman_hit {U : Set M} (hU : IsOpen U) :
    IsOpen[wijsman M] (hit U) := by
  let _ := wijsman M
  rw [isOpen_iff_mem_nhds]
  rintro A ⟨x, hxA, hxU⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  refine Filter.mem_of_superset ((isOpen_wijsman_infDist_lt x r).mem_nhds ?_) ?_
  · change Metric.infDist x (A : Set M) < r
    simpa [Metric.infDist_zero_of_mem hxA] using hr_pos
  · intro B hB
    obtain ⟨y, hyB, hxy⟩ := (Metric.infDist_lt_iff B.nonempty).mp hB
    exact ⟨y, hyB, hr_sub (by simpa [dist_comm] using hxy)⟩

/-- Every compact-complement miss set `miss Kᶜ` is open in `NonemptyCloseds.wijsman M`. -/
theorem isOpen_wijsman_miss_compl {K : Set M} (hK : IsCompact K) :
    IsOpen[wijsman M] (miss Kᶜ) := by
  let _ := wijsman M
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [miss_univ]
  rw [isOpen_iff_mem_nhds]
  intro A hA
  have hdisj : Disjoint (A : Set M) K := Set.subset_compl_iff_disjoint_right.mp hA
  obtain ⟨x₀, hx₀K, hx₀min⟩ :=
    hK.exists_isMinOn hKne (Metric.continuous_infDist_pt (A : Set M)).continuousOn
  set δ : ℝ := Metric.infDist x₀ (A : Set M)
  have hx₀nA : x₀ ∉ (A : Set M) := fun hx₀A ↦ Set.disjoint_left.mp hdisj hx₀A hx₀K
  have hδ_pos : 0 < δ := (A.isClosed.notMem_iff_infDist_pos A.nonempty).mp hx₀nA
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (δ / 4) (by linarith)
  classical
  let s : Finset M := ht_fin.toFinset
  let s' : Finset M := s.filter (fun x ↦ ∃ y ∈ K, dist x y < δ / 4)
  let W : Set (NonemptyCloseds M) :=
    ⋂ x ∈ s', {B : NonemptyCloseds M | δ / 2 < Metric.infDist x (B : Set M)}
  have hW_open : IsOpen[wijsman M] W :=
    isOpen_biInter_finset fun x _ ↦ isOpen_wijsman_lt_infDist x (δ / 2)
  have hAW : A ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq, s', Finset.mem_filter]
    rintro x ⟨_, y, hyK, hxy⟩
    have hδy : δ ≤ Metric.infDist y (A : Set M) := hx₀min hyK
    have htri : Metric.infDist y (A : Set M) ≤ Metric.infDist x (A : Set M) + dist y x :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at htri
    linarith
  refine Filter.mem_of_superset (hW_open.mem_nhds hAW) ?_
  intro B hBW
  rw [mem_miss, Set.subset_compl_iff_disjoint_right, Set.disjoint_left]
  intro z hzB hzK
  have hz_cov : z ∈ ⋃ x ∈ t, Metric.ball x (δ / 4) := ht_cov hzK
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hz_cov
  obtain ⟨x, hxt, hzx⟩ := hz_cov
  have hxs' : x ∈ s' :=
    Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hxt, z, hzK, by simpa [dist_comm] using hzx⟩
  simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at hBW
  have hBx : δ / 2 < Metric.infDist x (B : Set M) := hBW x hxs'
  have hle : Metric.infDist x (B : Set M) ≤ dist x z := Metric.infDist_le_dist_of_mem hzB
  rw [dist_comm] at hle
  linarith

/-- On every pseudometric space $M$, every Fell-open subset of `NonemptyCloseds M` is
Wijsman-open (`wijsman M ≤ fell M`). -/
theorem wijsman_le_fell : wijsman M ≤ fell M := by
  rw [fell_eq_generateFrom, le_generateFrom_iff_subset_isOpen]
  rintro _ (⟨U, hU, rfl⟩ | ⟨K, hK, rfl⟩)
  · exact isOpen_wijsman_hit hU
  · exact isOpen_wijsman_miss_compl hK

end Wijsman

end NonemptyCloseds

/-! ### Part 2: Full Fell Topology and Painlevé–Kuratowski Topology on `Closeds X` -/

namespace Closeds

section FellAndPK

open _root_.TopologicalSpace (Closeds exists_countable_basis)

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Lower hit family $\{A \in \mathrm{Closeds}\ X \mid A \cap Q \neq \emptyset\}$. -/
def hit (Q : Set X) : Set (Closeds X) :=
  {A | ((A : Set X) ∩ Q).Nonempty}

/-- Upper miss-complement family $\{A \in \mathrm{Closeds}\ X \mid A \subseteq Q\}$. -/
def miss (Q : Set X) : Set (Closeds X) :=
  {A | (A : Set X) ⊆ Q}

@[simp, grind =]
theorem mem_hit {Q : Set X} {A : Closeds X} : A ∈ hit Q ↔ ((A : Set X) ∩ Q).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem mem_miss {Q : Set X} {A : Closeds X} : A ∈ miss Q ↔ (A : Set X) ⊆ Q :=
  Iff.rfl

variable (X)

/-- The **Fell topology** $\tau_F$ on `Closeds X` (including the empty closed set), generated by
open hit sets `hit U` and compact-complement miss sets `miss Kᶜ`. -/
@[instance_reducible]
def fell : TopologicalSpace (Closeds X) :=
  .generateFrom ((hit '' {U : Set X | IsOpen U}) ∪
    ((fun K ↦ miss Kᶜ) '' {K : Set X | IsCompact K}))

/-- Definitional unfolding of `Closeds.fell`. -/
theorem fell_def :
    fell X =
      .generateFrom ((hit '' {U : Set X | IsOpen U}) ∪
        ((fun K ↦ miss Kᶜ) '' {K : Set X | IsCompact K})) := by rfl

variable {X}

/-- Hit sets `hit U` are open in `Closeds.fell X` for open `U`. -/
theorem isOpen_fell_hit {U : Set X} (hU : IsOpen U) : IsOpen[fell X] (hit U) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)

/-- Compact-complement miss sets `miss Kᶜ` are open in `Closeds.fell X` for compact `K`. -/
theorem isOpen_fell_miss_compl {K : Set X} (hK : IsCompact K) : IsOpen[fell X] (miss Kᶜ) :=
  isOpen_generateFrom_of_mem (Or.inr ⟨K, hK, rfl⟩)

/-- The subspace topology induced on `NonemptyCloseds X` from `Closeds.fell X` along `toCloseds`
coincides with `NonemptyCloseds.fell X`. -/
theorem fell_eq_induced_toCloseds :
    _root_.TopologicalSpace.NonemptyCloseds.fell X =
      (fell X).induced _root_.TopologicalSpace.NonemptyCloseds.toCloseds := by
  rw [_root_.TopologicalSpace.NonemptyCloseds.fell_eq_generateFrom, fell, induced_generateFrom_eq,
    Set.image_union, Set.image_image, Set.image_image]
  rfl

/-- **Painlevé–Kuratowski convergence** of a family `F : ι → Closeds X` along a filter `l` to
`A : Closeds X`: $A$ coincides with both the lower limit $\mathrm{Li}\ F$ and the upper limit
$\mathrm{Ls}\ F$. -/
@[expose]
def IsPainleveKuratowskiLimit {ι : Type*} (l : Filter ι) (F : ι → Closeds X)
    (A : Closeds X) : Prop :=
  ∀ x : X,
    (x ∈ (A : Set X) ↔ ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ((F i : Set X) ∩ U).Nonempty) ∧
    (x ∈ (A : Set X) ↔ ∀ U ∈ 𝓝 x, ∃ᶠ i in l, ((F i : Set X) ∩ U).Nonempty)

/-- Definitional characterization of `Closeds.IsPainleveKuratowskiLimit`. -/
theorem isPainleveKuratowskiLimit_iff {ι : Type*} {l : Filter ι} {F : ι → Closeds X}
    {A : Closeds X} :
    IsPainleveKuratowskiLimit l F A ↔
      ∀ x : X,
        (x ∈ (A : Set X) ↔ ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ((F i : Set X) ∩ U).Nonempty) ∧
        (x ∈ (A : Set X) ↔ ∀ U ∈ 𝓝 x, ∃ᶠ i in l, ((F i : Set X) ∩ U).Nonempty) :=
  Iff.rfl

/-- Painlevé–Kuratowski convergence implies convergence in the Fell topology `Closeds.fell X`. -/
theorem tendsto_fell_of_isPainleveKuratowskiLimit {ι : Type*} {l : Filter ι}
    {F : ι → Closeds X} {A : Closeds X} (hPK : IsPainleveKuratowskiLimit l F A) :
    Tendsto F l (@nhds _ (fell X) A) := by
  rw [fell, nhds_generateFrom, tendsto_iInf]
  rintro S
  rw [tendsto_iInf]
  rintro ⟨hSA, ⟨U, hU, rfl⟩ | ⟨K, hK, rfl⟩⟩
  · rw [tendsto_principal]
    obtain ⟨x, hxA, hxU⟩ := mem_hit.mp hSA
    exact ((hPK x).1.mp hxA) U (hU.mem_nhds hxU)
  · rw [tendsto_principal]
    have hdisj : Disjoint (A : Set X) K := Set.subset_compl_iff_disjoint_right.mp hSA
    have hcov : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, Disjoint (F i : Set X) U := by
      intro x hxK
      have hxA : x ∉ (A : Set X) := fun hxA ↦ Set.disjoint_left.mp hdisj hxA hxK
      have hnot : ¬ ∀ U ∈ 𝓝 x, ∃ᶠ i in l, ((F i : Set X) ∩ U).Nonempty :=
        fun h ↦ hxA ((hPK x).2.mpr h)
      push Not at hnot
      obtain ⟨U, hUx, hUev⟩ := hnot
      refine ⟨U, hUx, hUev.mono fun i hi ↦ Set.disjoint_iff_inter_eq_empty.mpr hi⟩
    choose! U hUx hUev using hcov
    obtain ⟨t, ht_sub⟩ :=
      hK.elim_nhds_subcover (fun x ↦ interior (U x)) (fun x hx ↦ interior_mem_nhds.mpr (hUx x hx))
    have hall : ∀ᶠ i in l, ∀ x ∈ t, Disjoint (F i : Set X) (U x) :=
      Filter.eventually_all_finset t |>.mpr fun x hx ↦ hUev x (ht_sub.1 x hx)
    refine hall.mono fun i hi ↦ ?_
    rw [mem_miss, Set.subset_compl_iff_disjoint_right, Set.disjoint_left]
    intro z hzF hzK
    obtain ⟨x, hxt, hzU⟩ := Set.mem_iUnion₂.mp (ht_sub.2 hzK)
    exact Set.disjoint_left.mp (hi x hxt) hzF (interior_subset hzU)

variable (X)

/-- The **Painlevé–Kuratowski topology** $\tau_K$ on `Closeds X`: the finest topology whose
convergence is weaker than Painlevé–Kuratowski filter convergence. -/
@[expose, instance_reducible]
def painleveKuratowskiTopology : TopologicalSpace (Closeds X) where
  IsOpen V := ∀ {ι : Type u} {l : Filter ι} {F : ι → Closeds X} {A : Closeds X},
    IsPainleveKuratowskiLimit l F A → A ∈ V → ∀ᶠ i in l, F i ∈ V
  isOpen_univ := fun {_ _} _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _
  isOpen_inter := fun _ _ hU hV {_ _} _ _ hPK hA ↦ (hU hPK hA.1).and (hV hPK hA.2)
  isOpen_sUnion := fun _ hS {_ _} _ _ hPK ⟨U, hUS, hAU⟩ ↦
    (hS U hUS hPK hAU).mono fun _ hi ↦ ⟨U, hUS, hi⟩

variable {X}

/-- Every Painlevé–Kuratowski convergent family (for any index universe) converges in
`Closeds.painleveKuratowskiTopology X`. -/
theorem tendsto_painleveKuratowskiTopology_of_isPainleveKuratowskiLimit {ι : Type*}
    {l : Filter ι} {F : ι → Closeds X} {A : Closeds X}
    (hPK : IsPainleveKuratowskiLimit l F A) :
    Tendsto F l (@nhds _ (painleveKuratowskiTopology X) A) := by
  let _ := painleveKuratowskiTopology X
  rw [tendsto_nhds]
  intro V hVo hAV
  have hmap : IsPainleveKuratowskiLimit (Filter.map F l) id A := by
    intro x
    simpa only [Filter.eventually_map, Filter.frequently_map, id_eq] using hPK x
  exact hVo hmap hAV

/-- The Painlevé–Kuratowski topology $\tau_K$ is finer than the Fell topology `Closeds.fell X`
(`painleveKuratowskiTopology X ≤ fell X`). -/
theorem painleveKuratowskiTopology_le_fell : painleveKuratowskiTopology X ≤ fell X := by
  intro V hV ι l F A hPK hAV
  let _ := fell X
  exact (tendsto_fell_of_isPainleveKuratowskiLimit hPK).eventually (hV.mem_nhds hAV)

/-- Sequential Fell/Painlevé–Kuratowski compactness for second-countable spaces: every sequence of
closed subsets of a second-countable space has a Painlevé–Kuratowski convergent subsequence. -/
theorem exists_isPainleveKuratowskiLimit_subseq_of_secondCountableTopology
    [SecondCountableTopology X] (F : ℕ → Closeds X) :
    ∃ (φ : ℕ → ℕ) (A : Closeds X),
      StrictMono φ ∧ IsPainleveKuratowskiLimit atTop (F ∘ φ) A := by
  obtain ⟨b, hb_count, _, hb_basis⟩ := exists_countable_basis X
  rcases b.eq_empty_or_nonempty with rfl | hb_ne
  · refine ⟨id, ⟨∅, isClosed_empty⟩, strictMono_id, fun x ↦ ?_⟩
    exfalso
    obtain ⟨V, hV, _, _⟩ := hb_basis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact hV
  obtain ⟨U, hU_surj⟩ := hb_count.exists_surjective hb_ne
  have step : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ α : ℕ → ℕ, StrictMono α ∧
        ((∀ n, ((F (ψ (α n)) : Set X) ∩ (U k : Set X)).Nonempty) ∨
         (∀ n, Disjoint (F (ψ (α n)) : Set X) (U k : Set X))) := by
    intro k ψ _
    by_cases h : ∀ m : ℕ, ∃ n ≥ m, Disjoint (F (ψ n) : Set X) (U k : Set X)
    · have hrec : ∀ m : ℕ, ∃ n, m < n ∧ Disjoint (F (ψ n) : Set X) (U k : Set X) :=
        fun m ↦ h (m + 1)
      choose next hnext_gt hnext_disj using hrec
      let α : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
      have hα : StrictMono α := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (α n)
      refine ⟨α, hα, Or.inr fun n ↦ ?_⟩
      cases n with
      | zero => exact hnext_disj 0
      | succ m => exact hnext_disj (α m)
    · push Not at h
      obtain ⟨m, hm⟩ := h
      refine ⟨fun n ↦ n + m, strictMono_nat_of_lt_succ fun n ↦ by omega, Or.inl fun n ↦ ?_⟩
      have hnd := hm (n + m) (by omega)
      rwa [Set.not_disjoint_iff_nonempty_inter] at hnd
  let step' : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} := fun k ψ ↦
    ⟨ψ.1 ∘ (step k ψ.1 ψ.2).choose, ψ.2.comp (step k ψ.1 ψ.2).choose_spec.1⟩
  let tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ step'
  let φ : ℕ → ℕ := fun n ↦ (tower n).1 n
  have tower_succ_step : ∀ k m, ∃ j, m ≤ j ∧ (tower (k + 1)).1 m = (tower k).1 j := by
    intro k m
    let α := (step k (tower k).1 (tower k).2).choose
    have hα : StrictMono α := (step k (tower k).1 (tower k).2).choose_spec.1
    exact ⟨α m, hα.id_le m, rfl⟩
  have tower_mono_level : ∀ k j m, k ≤ j → ∃ r, m ≤ r ∧ (tower j).1 m = (tower k).1 r := by
    intro k j m hkj
    induction hkj generalizing m with
    | refl => exact ⟨m, le_rfl, rfl⟩
    | @step j hkj ih =>
      obtain ⟨s, hms, hs⟩ := tower_succ_step j m
      obtain ⟨r, hsr, hr⟩ := ih s
      exact ⟨r, hms.trans hsr, hs.trans hr⟩
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨r, hr, hEq⟩ := tower_succ_step n (n + 1)
    have hlt : n < r := by omega
    calc
      φ n = (tower n).1 n := rfl
      _ < (tower n).1 r := (tower n).2 hlt
      _ = (tower (n + 1)).1 (n + 1) := hEq.symm
  have hU_dich : ∀ k,
      (∀ᶠ n in atTop, ((F (φ n) : Set X) ∩ (U k : Set X)).Nonempty) ∨
      (∀ᶠ n in atTop, Disjoint (F (φ n) : Set X) (U k : Set X)) := by
    intro k
    have hspec := (step k (tower k).1 (tower k).2).choose_spec.2
    rcases hspec with hhit | hdisj
    · left
      rw [eventually_atTop]
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      obtain ⟨r, _, hEq⟩ := tower_mono_level (k + 1) n n hn
      change ((F ((tower n).1 n) : Set X) ∩ (U k : Set X)).Nonempty
      rw [hEq]
      exact hhit r
    · right
      rw [eventually_atTop]
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      obtain ⟨r, _, hEq⟩ := tower_mono_level (k + 1) n n hn
      change Disjoint (F ((tower n).1 n) : Set X) (U k : Set X)
      rw [hEq]
      exact hdisj r
  let bad : Set ℕ := {k | ∀ᶠ n in atTop, Disjoint (F (φ n) : Set X) (U k : Set X)}
  let Aset : Set X := (⋃ k ∈ bad, (U k : Set X))ᶜ
  have hAclosed : IsClosed Aset := by
    refine (isOpen_biUnion fun k _ ↦ ?_).isClosed_compl
    exact hb_basis.isOpen (U k).2
  refine ⟨φ, ⟨Aset, hAclosed⟩, hφ_strict, fun x ↦ ?_⟩
  constructor
  · constructor
    · intro hxA V hVx
      obtain ⟨O, hOV, hOopen, hxO⟩ := mem_nhds_iff.mp hVx
      obtain ⟨W, hWb, hxW, hWO⟩ := hb_basis.exists_subset_of_mem_open hxO hOopen
      obtain ⟨k, hk⟩ := hU_surj ⟨W, hWb⟩
      have hUk_eq : (U k : Set X) = W := congrArg Subtype.val hk
      have hk_not_bad : k ∉ bad := by
        intro hkbad
        apply hxA
        refine Set.mem_iUnion₂.mpr ⟨k, hkbad, ?_⟩
        simpa only [hUk_eq] using hxW
      rcases hU_dich k with hhit | hdisj
      · refine hhit.mono fun n ⟨y, hyF, hyU⟩ ↦ ⟨y, hyF, hOV (hWO ?_)⟩
        rwa [← hUk_eq]
      · exact (hk_not_bad hdisj).elim
    · intro hhit
      by_contra hxA
      change x ∉ Aset at hxA
      simp only [Aset, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_not] at hxA
      obtain ⟨k, hkbad, hxU⟩ := hxA
      have hUk_open : IsOpen (U k : Set X) := hb_basis.isOpen (U k).2
      have hev := hhit (U k : Set X) (hUk_open.mem_nhds hxU)
      obtain ⟨n, hn1, hn2⟩ := (hev.and hkbad).exists
      exact hn1.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hn2)
  · constructor
    · intro hxA V hVx
      obtain ⟨O, hOV, hOopen, hxO⟩ := mem_nhds_iff.mp hVx
      obtain ⟨W, hWb, hxW, hWO⟩ := hb_basis.exists_subset_of_mem_open hxO hOopen
      obtain ⟨k, hk⟩ := hU_surj ⟨W, hWb⟩
      have hUk_eq : (U k : Set X) = W := congrArg Subtype.val hk
      have hk_not_bad : k ∉ bad := by
        intro hkbad
        apply hxA
        refine Set.mem_iUnion₂.mpr ⟨k, hkbad, ?_⟩
        simpa only [hUk_eq] using hxW
      rcases hU_dich k with hhit | hdisj
      · exact (hhit.mono fun n ⟨y, hyF, hyU⟩ ↦ ⟨y, hyF, hOV (hWO (hUk_eq ▸ hyU))⟩).frequently
      · exact (hk_not_bad hdisj).elim
    · intro hfreq
      by_contra hxA
      change x ∉ Aset at hxA
      simp only [Aset, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_not] at hxA
      obtain ⟨k, hkbad, hxU⟩ := hxA
      have hUk_open : IsOpen (U k : Set X) := hb_basis.isOpen (U k).2
      have hfr := hfreq (U k : Set X) (hUk_open.mem_nhds hxU)
      obtain ⟨n, hn1, hn2⟩ := (hfr.and_eventually hkbad).exists
      exact hn1.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hn2)

/-- Sequential Fell compactness for second-countable spaces: every sequence of closed subsets has
a subsequence converging in `Closeds.fell X`. -/
theorem exists_tendsto_fell_subseq_of_secondCountableTopology [SecondCountableTopology X]
    (F : ℕ → Closeds X) :
    ∃ (φ : ℕ → ℕ) (A : Closeds X),
      StrictMono φ ∧ Tendsto (F ∘ φ) atTop (@nhds _ (fell X) A) := by
  obtain ⟨φ, A, hφ, hPK⟩ := exists_isPainleveKuratowskiLimit_subseq_of_secondCountableTopology F
  exact ⟨φ, A, hφ, tendsto_fell_of_isPainleveKuratowskiLimit hPK⟩

end FellAndPK

end Closeds

end PaperLib.TopologicalSpace
