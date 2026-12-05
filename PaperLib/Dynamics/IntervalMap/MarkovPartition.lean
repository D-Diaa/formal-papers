module

public import PaperLib.Dynamics.IntervalMap.IntervalCover
public import PaperLib.Dynamics.Topological.Expansivity

/-!
# Markov Interval Partitions, Transition Relations, and Admissible Symbolic Itineraries

This module generalizes topological interval covering from a pair of intervals to an arbitrary
indexed family of compact real intervals $([a_s, b_s])_{s \in \iota}$, developing Markov covering
transition relations, one-sided symbolic shift dynamics on $\mathbb{N} \to \iota$, admissible
symbolic words, compact itinerary cylinders, and infinite and periodic orbit realization for
admissible sequences.

## Main declarations

- `Dynamics.IsNondegenerateIntervalFamily`, `Dynamics.IsStrictlyNondegenerateIntervalFamily`,
  `Dynamics.IsPairwiseDisjointIntervalFamily`, `Dynamics.IsInteriorDisjointIntervalFamily`:
  non-degeneracy and disjointness predicates for indexed compact real interval families
  $([a_s, b_s])_{s \in \iota}$.
- `Dynamics.IsMarkovCoveringRel`, `Dynamics.IsMarkovAdmissible`,
  `Dynamics.isPeriodicPt_oneSidedShift_iff`: $f$-covering transition relations
  $M : \iota \to \iota \to \mathrm{Prop}$, $M$-admissible sequences
  $\omega : \mathbb{N} \to \iota$, and shift-periodicity under `Dynamics.oneSidedShift`.
- `Dynamics.HasInfiniteItinerary`, `Dynamics.itineraryCylinder`: infinite symbolic itinerary
  tracking $f^k(x) \in [a_{\omega_k}, b_{\omega_k}]$ and the itinerary cylinder
  $\Lambda(\omega) = \{x \in \mathbb{R} \mid \forall k, f^k(x) \in [a_{\omega_k}, b_{\omega_k}]\}$.
- `Dynamics.exists_Icc_subset_prefix_of_isMarkovAdmissible`,
  `Dynamics.isCompact_itineraryCylinder`,
  `Dynamics.nonempty_itineraryCylinder_of_isMarkovAdmissible`: finite prefix subinterval pullback,
  compactness, and Cantor-intersection nonemptiness of $\Lambda(\omega)$ for admissible sequences.
- `Dynamics.exists_isPeriodicPt_and_hasInfiniteItinerary_of_isMarkovAdmissible`,
  `Dynamics.minimalPeriod_eq_of_hasInfiniteItinerary_of_pairwiseDisjoint`,
  `Dynamics.exists_minimalPeriod_and_hasInfiniteItinerary_of_isMarkovAdmissible`: periodic point
  and exact minimal dynamical period realization for periodic admissible words.
- `Dynamics.not_hasInfiniteItinerary_id_disjoint`, `Dynamics.exists_not_hasInfiniteItinerary`:
  concrete `[Nontrivial]` negative witnesses for `Dynamics.HasInfiniteItinerary`.
-/

@[expose] public section

namespace Dynamics

open Set Function

section MarkovIntervalFamily

variable {ι : Type*}

/-- An indexed real endpoint pair $(a, b) : (\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})$
defines a non-degenerate compact interval family if $a_s \le b_s$ for every $s \in \iota$. -/
def IsNondegenerateIntervalFamily (a b : ι → ℝ) : Prop :=
  ∀ s, a s ≤ b s

/-- Definitional equality for `Dynamics.IsNondegenerateIntervalFamily`. -/
theorem isNondegenerateIntervalFamily_def (a b : ι → ℝ) :
    IsNondegenerateIntervalFamily a b = (∀ s, a s ≤ b s) := rfl

/-- Logical characterization of `Dynamics.IsNondegenerateIntervalFamily`. -/
@[simp, grind =]
theorem isNondegenerateIntervalFamily_iff {a b : ι → ℝ} :
    IsNondegenerateIntervalFamily a b ↔ ∀ s, a s ≤ b s := Iff.rfl

/-- An indexed real endpoint pair $(a, b)$ defines a strictly non-degenerate compact interval family
if $a_s < b_s$ for every $s \in \iota$. -/
def IsStrictlyNondegenerateIntervalFamily (a b : ι → ℝ) : Prop :=
  ∀ s, a s < b s

/-- Definitional equality for `Dynamics.IsStrictlyNondegenerateIntervalFamily`. -/
theorem isStrictlyNondegenerateIntervalFamily_def (a b : ι → ℝ) :
    IsStrictlyNondegenerateIntervalFamily a b = (∀ s, a s < b s) := rfl

/-- Logical characterization of `Dynamics.IsStrictlyNondegenerateIntervalFamily`. -/
@[simp, grind =]
theorem isStrictlyNondegenerateIntervalFamily_iff {a b : ι → ℝ} :
    IsStrictlyNondegenerateIntervalFamily a b ↔ ∀ s, a s < b s := Iff.rfl

/-- Every strictly non-degenerate interval family is non-degenerate. -/
theorem IsStrictlyNondegenerateIntervalFamily.isNondegenerateIntervalFamily {a b : ι → ℝ}
    (h : IsStrictlyNondegenerateIntervalFamily a b) : IsNondegenerateIntervalFamily a b :=
  fun s ↦ (h s).le

/-- An indexed compact interval family $([a_s, b_s])_{s \in \iota}$ is pairwise disjoint if
$[a_s, b_s] \cap [a_t, b_t] = \emptyset$ whenever $s \ne t$. -/
def IsPairwiseDisjointIntervalFamily (a b : ι → ℝ) : Prop :=
  Pairwise (Function.onFun Disjoint fun s ↦ Icc (a s) (b s))

/-- Definitional equality for `Dynamics.IsPairwiseDisjointIntervalFamily`. -/
theorem isPairwiseDisjointIntervalFamily_def (a b : ι → ℝ) :
    IsPairwiseDisjointIntervalFamily a b =
      Pairwise (Function.onFun Disjoint fun s ↦ Icc (a s) (b s)) := rfl

/-- Logical characterization of `Dynamics.IsPairwiseDisjointIntervalFamily`. -/
@[simp, grind =]
theorem isPairwiseDisjointIntervalFamily_iff {a b : ι → ℝ} :
    IsPairwiseDisjointIntervalFamily a b ↔
      ∀ ⦃s t⦄, s ≠ t → Disjoint (Icc (a s) (b s)) (Icc (a t) (b t)) := Iff.rfl

/-- An indexed interval family $([a_s, b_s])_{s \in \iota}$ is interior-disjoint if the open
interiors $(a_s, b_s)$ and $(a_t, b_t)$ are disjoint whenever $s \ne t$. -/
def IsInteriorDisjointIntervalFamily (a b : ι → ℝ) : Prop :=
  Pairwise (Function.onFun Disjoint fun s ↦ Ioo (a s) (b s))

/-- Definitional equality for `Dynamics.IsInteriorDisjointIntervalFamily`. -/
theorem isInteriorDisjointIntervalFamily_def (a b : ι → ℝ) :
    IsInteriorDisjointIntervalFamily a b =
      Pairwise (Function.onFun Disjoint fun s ↦ Ioo (a s) (b s)) := rfl

/-- Logical characterization of `Dynamics.IsInteriorDisjointIntervalFamily`. -/
@[simp, grind =]
theorem isInteriorDisjointIntervalFamily_iff {a b : ι → ℝ} :
    IsInteriorDisjointIntervalFamily a b ↔
      ∀ ⦃s t⦄, s ≠ t → Disjoint (Ioo (a s) (b s)) (Ioo (a t) (b t)) := Iff.rfl

/-- Every pairwise disjoint interval family is interior-disjoint. -/
theorem IsPairwiseDisjointIntervalFamily.isInteriorDisjointIntervalFamily {a b : ι → ℝ}
    (h : IsPairwiseDisjointIntervalFamily a b) : IsInteriorDisjointIntervalFamily a b :=
  fun _ _ hst ↦ (h hst).mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- A binary relation $M : \iota \to \iota \to \mathrm{Prop}$ is an $f$-covering transition relation
for $([a_s, b_s])_{s \in \iota}$ if $[a_s, b_s] \xrightarrow{f} [a_t, b_t]$ whenever $M(s, t)$
holds. -/
def IsMarkovCoveringRel (f : ℝ → ℝ) (a b : ι → ℝ) (M : ι → ι → Prop) : Prop :=
  ∀ s t, M s t → CoversInterval f (Icc (a s) (b s)) (Icc (a t) (b t))

/-- Definitional equality for `Dynamics.IsMarkovCoveringRel`. -/
theorem isMarkovCoveringRel_def (f : ℝ → ℝ) (a b : ι → ℝ) (M : ι → ι → Prop) :
    IsMarkovCoveringRel f a b M =
      (∀ s t, M s t → CoversInterval f (Icc (a s) (b s)) (Icc (a t) (b t))) := rfl

/-- Logical characterization of `Dynamics.IsMarkovCoveringRel`. -/
@[simp, grind =]
theorem isMarkovCoveringRel_iff {f : ℝ → ℝ} {a b : ι → ℝ} {M : ι → ι → Prop} :
    IsMarkovCoveringRel f a b M ↔
      ∀ s t, M s t → CoversInterval f (Icc (a s) (b s)) (Icc (a t) (b t)) := Iff.rfl

/-- An infinite symbolic sequence $\omega : \mathbb{N} \to \iota$ is $M$-admissible if
$M(\omega_k, \omega_{k+1})$ holds for every $k \in \mathbb{N}$. -/
def IsMarkovAdmissible (M : ι → ι → Prop) (ω : ℕ → ι) : Prop :=
  ∀ k, M (ω k) (ω (k + 1))

/-- Definitional equality for `Dynamics.IsMarkovAdmissible`. -/
theorem isMarkovAdmissible_def (M : ι → ι → Prop) (ω : ℕ → ι) :
    IsMarkovAdmissible M ω = (∀ k, M (ω k) (ω (k + 1))) := rfl

/-- Logical characterization of `Dynamics.IsMarkovAdmissible`. -/
@[simp, grind =]
theorem isMarkovAdmissible_iff {M : ι → ι → Prop} {ω : ℕ → ι} :
    IsMarkovAdmissible M ω ↔ ∀ k, M (ω k) (ω (k + 1)) := Iff.rfl

/-- A sequence $\omega : \mathbb{N} \to \iota$ is $n$-periodic under `Dynamics.oneSidedShift` if and
only if $\omega_{k+n} = \omega_k$ for all $k \in \mathbb{N}$. -/
theorem isPeriodicPt_oneSidedShift_iff {n : ℕ} {ω : ℕ → ι} :
    IsPeriodicPt oneSidedShift n ω ↔ ∀ k, ω (k + n) = ω k := by
  simp [IsPeriodicPt, IsFixedPt, funext_iff]

/-- The set of $M$-admissible sequences is forward-invariant under `Dynamics.oneSidedShift`. -/
theorem IsMarkovAdmissible.oneSidedShift {M : ι → ι → Prop} {ω : ℕ → ι}
    (h : IsMarkovAdmissible M ω) : IsMarkovAdmissible M (Dynamics.oneSidedShift ω) :=
  fun k ↦ h (k + 1)

/-- The set of $M$-admissible sequences is invariant under every iterate of
`Dynamics.oneSidedShift`. -/
theorem IsMarkovAdmissible.iterate_oneSidedShift {M : ι → ι → Prop} {ω : ℕ → ι}
    (h : IsMarkovAdmissible M ω) (n : ℕ) :
    IsMarkovAdmissible M (Dynamics.oneSidedShift^[n] ω) := by
  intro k
  simp only [oneSidedShift_iterate_apply]
  have hk : k + 1 + n = k + n + 1 := by omega
  rw [hk]
  exact h (k + n)

/-- A point $x \in \mathbb{R}$ has infinite symbolic itinerary $\omega : \mathbb{N} \to \iota$ under
$f : \mathbb{R} \to \mathbb{R}$ relative to $([a_s, b_s])_{s \in \iota}$ if
$f^k(x) \in [a_{\omega_k}, b_{\omega_k}]$ for every $k \in \mathbb{N}$. -/
def HasInfiniteItinerary (f : ℝ → ℝ) (a b : ι → ℝ) (ω : ℕ → ι) (x : ℝ) : Prop :=
  ∀ k, (f^[k]) x ∈ Icc (a (ω k)) (b (ω k))

/-- Definitional equality for `Dynamics.HasInfiniteItinerary`. -/
theorem hasInfiniteItinerary_def (f : ℝ → ℝ) (a b : ι → ℝ) (ω : ℕ → ι) (x : ℝ) :
    HasInfiniteItinerary f a b ω x = (∀ k, (f^[k]) x ∈ Icc (a (ω k)) (b (ω k))) := rfl

/-- Logical characterization of `Dynamics.HasInfiniteItinerary`. -/
@[simp, grind =]
theorem hasInfiniteItinerary_iff {f : ℝ → ℝ} {a b : ι → ℝ} {ω : ℕ → ι} {x : ℝ} :
    HasInfiniteItinerary f a b ω x ↔ ∀ k, (f^[k]) x ∈ Icc (a (ω k)) (b (ω k)) := Iff.rfl

/-- Applying $f$ shifts an infinite itinerary by `Dynamics.oneSidedShift`. -/
theorem HasInfiniteItinerary.apply {f : ℝ → ℝ} {a b : ι → ℝ} {ω : ℕ → ι} {x : ℝ}
    (h : HasInfiniteItinerary f a b ω x) :
    HasInfiniteItinerary f a b (oneSidedShift ω) (f x) := by
  intro k
  rw [← iterate_succ_apply, oneSidedShift_apply]
  exact h (k + 1)

/-- Applying $f^n$ shifts an infinite itinerary by the $n$-th iterate of
`Dynamics.oneSidedShift`. -/
theorem HasInfiniteItinerary.iterate {f : ℝ → ℝ} {a b : ι → ℝ} {ω : ℕ → ι} {x : ℝ}
    (h : HasInfiniteItinerary f a b ω x) (n : ℕ) :
    HasInfiniteItinerary f a b (oneSidedShift^[n] ω) ((f^[n]) x) := by
  intro k
  rw [← iterate_add_apply, oneSidedShift_iterate_apply]
  exact h (k + n)

/-- When the compact intervals $([a_s, b_s])_{s \in \iota}$ are pairwise disjoint, every point
$x \in \mathbb{R}$ admits at most one infinite symbolic itinerary. -/
theorem HasInfiniteItinerary.eq_of_isPairwiseDisjointIntervalFamily
    {f : ℝ → ℝ} {a b : ι → ℝ} (hdisj : IsPairwiseDisjointIntervalFamily a b)
    {ω₁ ω₂ : ℕ → ι} {x : ℝ}
    (h₁ : HasInfiniteItinerary f a b ω₁ x) (h₂ : HasInfiniteItinerary f a b ω₂ x) :
    ω₁ = ω₂ := by
  ext k
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) (h₁ k) (h₂ k)

/-- The itinerary cylinder $\Lambda(\omega)$ consisting of all points $x \in \mathbb{R}$ that
follow the infinite itinerary $\omega$ under $f$ relative to $([a_s, b_s])_{s \in \iota}$. -/
def itineraryCylinder (f : ℝ → ℝ) (a b : ι → ℝ) (ω : ℕ → ι) : Set ℝ :=
  {x : ℝ | HasInfiniteItinerary f a b ω x}

/-- Definitional equality for `Dynamics.itineraryCylinder`. -/
theorem itineraryCylinder_def (f : ℝ → ℝ) (a b : ι → ℝ) (ω : ℕ → ι) :
    itineraryCylinder f a b ω = {x : ℝ | HasInfiniteItinerary f a b ω x} := rfl

/-- Membership characterization of `Dynamics.itineraryCylinder`. -/
@[simp, grind =]
theorem mem_itineraryCylinder_iff {f : ℝ → ℝ} {a b : ι → ℝ} {ω : ℕ → ι} {x : ℝ} :
    x ∈ itineraryCylinder f a b ω ↔ HasInfiniteItinerary f a b ω x := Iff.rfl

/-- Representation of `Dynamics.itineraryCylinder` as the decreasing intersection of finite-prefix
cylinder sets
$\bigcap_{n \in \mathbb{N}} \bigcap_{k \le n} f^{-k}([a_{\omega_k}, b_{\omega_k}])$. -/
theorem itineraryCylinder_eq_iInter_prefix (f : ℝ → ℝ) (a b : ι → ℝ) (ω : ℕ → ι) :
    itineraryCylinder f a b ω =
      ⋂ n : ℕ, ⋂ k ≤ n, (f^[k]) ⁻¹' Icc (a (ω k)) (b (ω k)) := by
  ext x
  simp only [mem_itineraryCylinder_iff, hasInfiniteItinerary_iff, mem_iInter, mem_preimage]
  exact ⟨fun h _ k _ ↦ h k, fun h k ↦ h k k le_rfl⟩

/-- Every point of the itinerary cylinder $\Lambda(\omega)$ lies in the initial interval
$[a_{\omega_0}, b_{\omega_0}]$. -/
theorem itineraryCylinder_subset_initial (f : ℝ → ℝ) (a b : ι → ℝ) (ω : ℕ → ι) :
    itineraryCylinder f a b ω ⊆ Icc (a (ω 0)) (b (ω 0)) :=
  fun _ hx ↦ hx 0

/-- **Finite prefix realization for admissible Markov sequences**: for every $M$-admissible
sequence $\omega : \mathbb{N} \to \iota$ and every $n \in \mathbb{N}$, there exists a non-empty
compact subinterval $[u, v] \subseteq [a_{\omega_0}, b_{\omega_0}]$ ($u \le v$) such that
$f^k(x) \in [a_{\omega_k}, b_{\omega_k}]$ for all $x \in [u, v]$ and $k \le n$, and
$[u, v] \xrightarrow{f^n} [a_{\omega_n}, b_{\omega_n}]$. -/
theorem exists_Icc_subset_prefix_of_isMarkovAdmissible {f : ℝ → ℝ} {a b : ι → ℝ}
    {M : ι → ι → Prop} {ω : ℕ → ι}
    (hab : IsNondegenerateIntervalFamily a b) (hf : Continuous f)
    (hM : IsMarkovCoveringRel f a b M) (hω : IsMarkovAdmissible M ω) (n : ℕ) :
    ∃ u v : ℝ, a (ω 0) ≤ u ∧ u ≤ v ∧ v ≤ b (ω 0) ∧
      (∀ x ∈ Icc u v, ∀ k ≤ n, (f^[k]) x ∈ Icc (a (ω k)) (b (ω k))) ∧
      CoversInterval (f^[n]) (Icc u v) (Icc (a (ω n)) (b (ω n))) := by
  have hchain : IsCoveringChain f (fun k ↦ Icc (a (ω k)) (b (ω k))) n :=
    isCoveringChain_iff.mpr fun k _ ↦ hM (ω k) (ω (k + 1)) (hω k)
  obtain ⟨u, v, hau, huv, hvb, hitin, _, hcov⟩ :=
    exists_Icc_subset_itinerary_and_coversInterval_iterate hf
      (fun k _ ↦ hab (ω k)) hchain
  exact ⟨u, v, hau, huv, hvb,
    fun x hx k hk ↦ followsItineraryUpTo_iff.mp (hitin x hx) k hk, hcov⟩

/-- For a continuous map $f : \mathbb{R} \to \mathbb{R}$, every itinerary cylinder
$\Lambda(\omega)$ is closed in $\mathbb{R}$. -/
theorem isClosed_itineraryCylinder {f : ℝ → ℝ} (hf : Continuous f)
    (a b : ι → ℝ) (ω : ℕ → ι) :
    IsClosed (itineraryCylinder f a b ω) := by
  have h_eq : itineraryCylinder f a b ω = ⋂ k : ℕ, (f^[k]) ⁻¹' Icc (a (ω k)) (b (ω k)) := by
    ext x
    simp
  rw [h_eq]
  exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (hf.iterate k)

/-- For a continuous map $f : \mathbb{R} \to \mathbb{R}$, every itinerary cylinder
$\Lambda(\omega)$ is a compact subset of $\mathbb{R}$. -/
theorem isCompact_itineraryCylinder {f : ℝ → ℝ} (hf : Continuous f)
    (a b : ι → ℝ) (ω : ℕ → ι) :
    IsCompact (itineraryCylinder f a b ω) :=
  isCompact_Icc.of_isClosed_subset (isClosed_itineraryCylinder hf a b ω)
    (itineraryCylinder_subset_initial f a b ω)

/-- **Infinite admissible itinerary realization**: for a continuous map
$f : \mathbb{R} \to \mathbb{R}$, a non-degenerate compact interval family
$([a_s, b_s])_{s \in \iota}$, an $f$-covering transition relation $M$, and any $M$-admissible
sequence $\omega : \mathbb{N} \to \iota$, the itinerary cylinder $\Lambda(\omega)$ is non-empty. -/
theorem nonempty_itineraryCylinder_of_isMarkovAdmissible {f : ℝ → ℝ} {a b : ι → ℝ}
    {M : ι → ι → Prop} {ω : ℕ → ι}
    (hab : IsNondegenerateIntervalFamily a b) (hf : Continuous f)
    (hM : IsMarkovCoveringRel f a b M) (hω : IsMarkovAdmissible M ω) :
    (itineraryCylinder f a b ω).Nonempty := by
  let K : ℕ → Set ℝ := fun n ↦
    {x ∈ Icc (a (ω 0)) (b (ω 0)) | ∀ k ≤ n, (f^[k]) x ∈ Icc (a (ω k)) (b (ω k))}
  have hK_eq : itineraryCylinder f a b ω = ⋂ n : ℕ, K n := by
    ext x
    simp only [mem_itineraryCylinder_iff, hasInfiniteItinerary_iff, mem_iInter, mem_ofPred_eq, K]
    exact ⟨fun h _ ↦ ⟨h 0, fun k _ ↦ h k⟩, fun h k ↦ (h k).2 k le_rfl⟩
  have hK_anti : ∀ n, K (n + 1) ⊆ K n :=
    fun _ _ hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (Nat.le_succ_of_le hk)⟩
  have hK_ne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨u, v, hau, huv, hvb, hitin, _⟩ :=
      exists_Icc_subset_prefix_of_isMarkovAdmissible hab hf hM hω n
    have hu : u ∈ Icc u v := left_mem_Icc.mpr huv
    exact ⟨u, Icc_subset_Icc hau hvb hu, hitin u hu⟩
  have hK_cl : ∀ n, IsClosed (K n) := by
    intro n
    have h_eq : K n = Icc (a (ω 0)) (b (ω 0)) ∩
        ⋂ k : Fin (n + 1), (f^[k.val]) ⁻¹' Icc (a (ω k.val)) (b (ω k.val)) := by
      ext x
      simp only [K, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, Fin.forall_iff,
        Nat.lt_succ_iff]
    rw [h_eq]
    exact isClosed_Icc.inter (isClosed_iInter fun k ↦ isClosed_Icc.preimage (hf.iterate k.val))
  have hK0_comp : IsCompact (K 0) :=
    isCompact_Icc.of_isClosed_subset (hK_cl 0) fun _ hx ↦ hx.1
  rw [hK_eq]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hK_anti hK_ne hK0_comp hK_cl

/-- **Periodic orbit realization for periodic admissible Markov words**: if $n \ge 1$ and
$\omega : \mathbb{N} \to \iota$ is an $n$-periodic $M$-admissible sequence, then there exists an
$n$-periodic point $x \in [a_{\omega_0}, b_{\omega_0}]$ of $f$ with infinite itinerary $\omega$. -/
theorem exists_isPeriodicPt_and_hasInfiniteItinerary_of_isMarkovAdmissible
    {f : ℝ → ℝ} {a b : ι → ℝ} {M : ι → ι → Prop} {ω : ℕ → ι} {n : ℕ}
    (hn : 1 ≤ n) (hab : IsNondegenerateIntervalFamily a b) (hf : Continuous f)
    (hM : IsMarkovCoveringRel f a b M) (hω : IsMarkovAdmissible M ω)
    (hper : IsPeriodicPt oneSidedShift n ω) :
    ∃ x ∈ Icc (a (ω 0)) (b (ω 0)),
      IsPeriodicPt f n x ∧ HasInfiniteItinerary f a b ω x := by
  have hω_per : ∀ k, ω (k + n) = ω k := isPeriodicPt_oneSidedShift_iff.mp hper
  have hchain : IsCoveringChain f (fun k ↦ Icc (a (ω k)) (b (ω k))) n :=
    isCoveringChain_iff.mpr fun k _ ↦ hM (ω k) (ω (k + 1)) (hω k)
  have hloop : Icc (a (ω 0)) (b (ω 0)) ⊆ Icc (a (ω n)) (b (ω n)) := by
    have h0n : ω n = ω 0 := by simpa using hω_per 0
    rw [h0n]
  obtain ⟨x, hx0, hx_per, hx_itin⟩ :=
    exists_isPeriodicPt_and_itinerary_of_isCoveringChain hf
      (fun k _ ↦ hab (ω k)) hchain hloop
  refine ⟨x, hx0, hx_per, ?_⟩
  intro m
  have hn_pos : 0 < n := hn
  have hm_mod : m % n ≤ n := (Nat.mod_lt m hn_pos).le
  have hfx_mod : (f^[m]) x = (f^[m % n]) x := (hx_per.iterate_mod_apply m).symm
  have hω_mod : ω m = ω (m % n) := by
    have hper_mod := congr_fun (hper.iterate_mod_apply m) 0
    simpa using hper_mod.symm
  rw [hfx_mod, hω_mod]
  exact followsItineraryUpTo_iff.mp hx_itin (m % n) hm_mod

/-- If $([a_s, b_s])_{s \in \iota}$ is pairwise disjoint and $x$ is $n$-periodic under $f$ with
infinite itinerary $\omega$, then $\omega$ is $n$-periodic under `Dynamics.oneSidedShift`. -/
theorem isPeriodicPt_oneSidedShift_of_hasInfiniteItinerary_of_pairwiseDisjoint
    {f : ℝ → ℝ} {a b : ι → ℝ} {ω : ℕ → ι} {x : ℝ} {n : ℕ}
    (hdisj : IsPairwiseDisjointIntervalFamily a b)
    (hx_itin : HasInfiniteItinerary f a b ω x)
    (hx_per : IsPeriodicPt f n x) :
    IsPeriodicPt oneSidedShift n ω := by
  rw [isPeriodicPt_oneSidedShift_iff]
  intro k
  have hfk : (f^[k + n]) x = (f^[k]) x := by
    rw [iterate_add_apply, hx_per.eq]
  have h1 : (f^[k]) x ∈ Icc (a (ω (k + n))) (b (ω (k + n))) := hfk ▸ hx_itin (k + n)
  have h2 : (f^[k]) x ∈ Icc (a (ω k)) (b (ω k)) := hx_itin k
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) h1 h2

/-- Under pairwise disjointness of $([a_s, b_s])_{s \in \iota}$, the minimal shift period of the
itinerary $\omega$ divides the minimal dynamical period of $x$ under $f$. -/
theorem minimalPeriod_oneSidedShift_dvd_of_hasInfiniteItinerary_of_pairwiseDisjoint
    {f : ℝ → ℝ} {a b : ι → ℝ} {ω : ℕ → ι} {x : ℝ}
    (hdisj : IsPairwiseDisjointIntervalFamily a b)
    (hx_itin : HasInfiniteItinerary f a b ω x) :
    minimalPeriod oneSidedShift ω ∣ minimalPeriod f x :=
  (isPeriodicPt_oneSidedShift_of_hasInfiniteItinerary_of_pairwiseDisjoint
    hdisj hx_itin (isPeriodicPt_minimalPeriod f x)).minimalPeriod_dvd

/-- **Exact minimal period preservation for pairwise disjoint Markov intervals**: if
$([a_s, b_s])_{s \in \iota}$ is pairwise disjoint, $x$ is $n$-periodic under $f$ with infinite
itinerary $\omega$, and $\omega$ has minimal shift period $n$, then $x$ has minimal dynamical
period $n$ under $f$. -/
theorem minimalPeriod_eq_of_hasInfiniteItinerary_of_pairwiseDisjoint
    {f : ℝ → ℝ} {a b : ι → ℝ} {ω : ℕ → ι} {x : ℝ} {n : ℕ}
    (hdisj : IsPairwiseDisjointIntervalFamily a b)
    (hx_itin : HasInfiniteItinerary f a b ω x)
    (hx_per : IsPeriodicPt f n x)
    (hω_min : minimalPeriod oneSidedShift ω = n) :
    minimalPeriod f x = n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · exact Nat.eq_zero_of_zero_dvd (hω_min ▸
      minimalPeriod_oneSidedShift_dvd_of_hasInfiniteItinerary_of_pairwiseDisjoint hdisj hx_itin)
  · exact Nat.le_antisymm (hx_per.minimalPeriod_le hn_pos)
      (Nat.le_of_dvd (hx_per.minimalPeriod_pos hn_pos)
        (hω_min ▸ minimalPeriod_oneSidedShift_dvd_of_hasInfiniteItinerary_of_pairwiseDisjoint
          hdisj hx_itin))

/-- **Minimal-period orbit realization for admissible Markov words**: if $n \ge 1$, the intervals
$([a_s, b_s])_{s \in \iota}$ are non-degenerate and pairwise disjoint, and
$\omega : \mathbb{N} \to \iota$ is an $M$-admissible sequence of minimal shift period $n$, then
there exists $x \in [a_{\omega_0}, b_{\omega_0}]$ of minimal dynamical period $n$ under $f$ with
infinite itinerary $\omega$. -/
theorem exists_minimalPeriod_and_hasInfiniteItinerary_of_isMarkovAdmissible
    {f : ℝ → ℝ} {a b : ι → ℝ} {M : ι → ι → Prop} {ω : ℕ → ι} {n : ℕ}
    (hn : 1 ≤ n) (hab : IsNondegenerateIntervalFamily a b)
    (hdisj : IsPairwiseDisjointIntervalFamily a b) (hf : Continuous f)
    (hM : IsMarkovCoveringRel f a b M) (hω : IsMarkovAdmissible M ω)
    (hω_min : minimalPeriod oneSidedShift ω = n) :
    ∃ x ∈ Icc (a (ω 0)) (b (ω 0)),
      minimalPeriod f x = n ∧ HasInfiniteItinerary f a b ω x := by
  have hper : IsPeriodicPt oneSidedShift n ω :=
    hω_min ▸ isPeriodicPt_minimalPeriod oneSidedShift ω
  obtain ⟨x, hx0, hx_per, hx_itin⟩ :=
    exists_isPeriodicPt_and_hasInfiniteItinerary_of_isMarkovAdmissible hn hab hf hM hω hper
  exact ⟨x, hx0,
    minimalPeriod_eq_of_hasInfiniteItinerary_of_pairwiseDisjoint hdisj hx_itin hx_per hω_min,
    hx_itin⟩

end MarkovIntervalFamily

section Witnesses

private def markovWitnessLeft : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else 2

private def markovWitnessRight : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 3

private noncomputable def markovWitnessMap (x : ℝ) : ℝ := 9 / 2 - 3 * |x - 3 / 2|

private lemma continuous_markovWitnessMap : Continuous markovWitnessMap := by
  unfold markovWitnessMap
  fun_prop

private lemma isStrictlyNondegenerate_markovWitness :
    IsStrictlyNondegenerateIntervalFamily markovWitnessLeft markovWitnessRight := by
  intro s
  by_cases hs : s = 0
  · simp [markovWitnessLeft, markovWitnessRight, hs]
  · simp only [markovWitnessLeft, markovWitnessRight, hs, ↓reduceIte]
    norm_num

private lemma isPairwiseDisjoint_markovWitness :
    IsPairwiseDisjointIntervalFamily markovWitnessLeft markovWitnessRight := by
  intro u v huv
  rw [Function.onFun, Set.disjoint_left]
  intro x hxu hxv
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · exact absurd (hu.trans hv.symm) huv
  · simp only [markovWitnessLeft, markovWitnessRight, hu, hv, ↓reduceIte, mem_Icc] at hxu hxv
    linarith
  · simp only [markovWitnessLeft, markovWitnessRight, hu, hv, ↓reduceIte, mem_Icc] at hxu hxv
    linarith
  · have hu1 : u = 1 := by omega
    have hv1 : v = 1 := by omega
    exact absurd (hu1.trans hv1.symm) huv

private lemma isMarkovCoveringRel_markovWitness :
    IsMarkovCoveringRel markovWitnessMap markovWitnessLeft markovWitnessRight
      (fun _ _ ↦ True) := by
  intro s t _
  have hsub : Icc (markovWitnessLeft t) (markovWitnessRight t) ⊆ Icc 0 3 := by
    by_cases ht : t = 0 <;> simp only [markovWitnessLeft, markovWitnessRight, ht, ↓reduceIte]
    · exact Icc_subset_Icc (by norm_num) (by norm_num)
    · exact Icc_subset_Icc (by norm_num) (by norm_num)
  by_cases hs : s = 0
  · have hcov01 : CoversInterval markovWitnessMap (Icc 0 1) (Icc 0 3) :=
      coversInterval_Icc_of_le_of_le (by norm_num)
        continuous_markovWitnessMap.continuousOn
        (by norm_num [markovWitnessMap]) (by norm_num [markovWitnessMap])
    simpa [markovWitnessLeft, markovWitnessRight, hs] using hcov01.mono Subset.rfl hsub
  · have hcov23 : CoversInterval markovWitnessMap (Icc 2 3) (Icc 0 3) :=
      coversInterval_Icc_of_ge_of_le (by norm_num)
        continuous_markovWitnessMap.continuousOn
        (by norm_num [markovWitnessMap]) (by norm_num [markovWitnessMap])
    simpa [markovWitnessLeft, markovWitnessRight, hs] using hcov23.mono Subset.rfl hsub

/-- Non-vacuity and separation witnesses on `Fin 2` and $\mathbb{R}$ for non-degenerate, strictly
non-degenerate, pairwise disjoint, and interior-disjoint interval families. -/
theorem exists_markov_interval_family_witnesses_fin2 :
    (∃ a b : Fin 2 → ℝ, IsStrictlyNondegenerateIntervalFamily a b ∧
      IsPairwiseDisjointIntervalFamily a b) ∧
    (∃ a b : Fin 2 → ℝ, IsNondegenerateIntervalFamily a b ∧
      ¬ IsStrictlyNondegenerateIntervalFamily a b) ∧
    (∃ a b : Fin 2 → ℝ, ¬ IsNondegenerateIntervalFamily a b) ∧
    (∃ a b : Fin 2 → ℝ, IsInteriorDisjointIntervalFamily a b ∧
      ¬ IsPairwiseDisjointIntervalFamily a b) ∧
    (∃ a b : Fin 2 → ℝ, ¬ IsInteriorDisjointIntervalFamily a b) := by
  refine ⟨⟨markovWitnessLeft, markovWitnessRight, isStrictlyNondegenerate_markovWitness,
      isPairwiseDisjoint_markovWitness⟩,
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun h ↦ lt_irrefl (0 : ℝ) (h 0)⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ by linarith [h 0]⟩,
    ⟨fun s ↦ if s = 0 then 0 else 1, fun s ↦ if s = 0 then 1 else 2, ?_, ?_⟩,
    ⟨fun _ ↦ 0, fun _ ↦ 2, ?_⟩⟩
  · intro u v huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · exact absurd (hu.trans hv.symm) huv
    · simp only [hu, hv, ↓reduceIte, mem_Ioo] at hxu hxv
      linarith
    · simp only [hu, hv, ↓reduceIte, mem_Ioo] at hxu hxv
      linarith
    · have hu1 : u = 1 := by omega
      have hv1 : v = 1 := by omega
      exact absurd (hu1.trans hv1.symm) huv
  · intro h
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hd := Set.disjoint_left.mp (h h01)
    exact hd (show (1 : ℝ) ∈ Icc (if (0 : Fin 2) = 0 then 0 else 1)
      (if (0 : Fin 2) = 0 then 1 else 2) by norm_num)
      (show (1 : ℝ) ∈ Icc (if (1 : Fin 2) = 0 then 0 else 1)
        (if (1 : Fin 2) = 0 then 1 else 2) by norm_num)
  · intro h
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact Set.disjoint_left.mp (h h01)
      (by norm_num : (1 : ℝ) ∈ Ioo 0 2) (by norm_num : (1 : ℝ) ∈ Ioo 0 2)

/-- Non-vacuity and separation witnesses on `Fin 2` and $\mathbb{R}$ for Markov covering transition
relations, admissible symbolic sequences, and non-empty itinerary cylinders. -/
theorem exists_isMarkovCoveringRel_and_admissible_fin2 :
    (∃ (f : ℝ → ℝ) (a b : Fin 2 → ℝ) (M : Fin 2 → Fin 2 → Prop) (ω : ℕ → Fin 2),
      Continuous f ∧ IsStrictlyNondegenerateIntervalFamily a b ∧
      IsPairwiseDisjointIntervalFamily a b ∧ IsMarkovCoveringRel f a b M ∧
      IsMarkovAdmissible M ω ∧ (itineraryCylinder f a b ω).Nonempty) ∧
    (∃ (g : ℝ → ℝ) (a b : Fin 2 → ℝ),
      ¬ IsMarkovCoveringRel g a b (fun _ _ ↦ True)) ∧
    (∃ (M : Fin 2 → Fin 2 → Prop) (ω : ℕ → Fin 2), ¬ IsMarkovAdmissible M ω) ∧
    (∃ (g : ℝ → ℝ) (a b : Fin 2 → ℝ) (ω : ℕ → Fin 2),
      ¬ (itineraryCylinder g a b ω).Nonempty) := by
  refine ⟨⟨markovWitnessMap, markovWitnessLeft, markovWitnessRight, fun _ _ ↦ True,
      fun k ↦ if k % 2 = 0 then 0 else 1, continuous_markovWitnessMap,
      isStrictlyNondegenerate_markovWitness, isPairwiseDisjoint_markovWitness,
      isMarkovCoveringRel_markovWitness, fun _ ↦ trivial, ?_⟩,
    ⟨fun _ ↦ 0, markovWitnessLeft, markovWitnessRight, ?_⟩,
    ⟨fun s t ↦ s ≠ t, fun _ ↦ 0, fun h ↦ h 0 rfl⟩,
    ⟨fun _ ↦ 0, markovWitnessLeft, markovWitnessRight, fun _ ↦ 1, ?_⟩⟩
  · exact nonempty_itineraryCylinder_of_isMarkovAdmissible
      isStrictlyNondegenerate_markovWitness.isNondegenerateIntervalFamily
      continuous_markovWitnessMap isMarkovCoveringRel_markovWitness fun _ ↦ trivial
  · intro h
    have hcov := h 0 1 trivial
    obtain ⟨x, _, hfx⟩ := coversInterval_iff.mp hcov 2
      (by norm_num [markovWitnessLeft, markovWitnessRight])
    linarith
  · rintro ⟨x, hx⟩
    have hx0 : x ∈ Icc (markovWitnessLeft 1) (markovWitnessRight 1) := hx 0
    have hx1 : (0 : ℝ) ∈ Icc (markovWitnessLeft 1) (markovWitnessRight 1) := hx 1
    simp only [markovWitnessLeft, markovWitnessRight, one_ne_zero, ↓reduceIte, mem_Icc] at hx0 hx1
    linarith

/-- Negative witness on `Fin 2` and $\mathbb{R}$: under the identity map on the pairwise disjoint
intervals $[0, 1]$ and $[2, 3]$, no point $x \in \mathbb{R}$ follows the alternating itinerary
$0, 1, 0, 1, \dots$. -/
theorem not_hasInfiniteItinerary_id_disjoint (x : ℝ) :
    ¬ HasInfiniteItinerary (id : ℝ → ℝ)
        (fun s : Fin 2 ↦ if s = 0 then 0 else 2)
        (fun s : Fin 2 ↦ if s = 0 then 1 else 3)
        (fun k ↦ if k % 2 = 0 then 0 else 1) x := by
  intro h
  have h0 := h 0
  have h1 := h 1
  simp only [iterate_zero, id_eq, iterate_one, Nat.zero_mod, ↓reduceIte,
    Nat.one_mod, one_ne_zero, mem_Icc] at h0 h1
  linarith

/-- Non-tautology witness on a nontrivial index type (`Fin 2`): there exist a map
$f : \mathbb{R} \to \mathbb{R}$, a pairwise disjoint strictly non-degenerate interval family
$([a_s, b_s])_{s \in \iota}$, an infinite symbolic sequence $\omega$, and a point
$x \in \mathbb{R}$ such that $x$ does not follow $\omega$. -/
theorem exists_not_hasInfiniteItinerary :
    ∃ (ι : Type) (_ : Nontrivial ι) (f : ℝ → ℝ) (a b : ι → ℝ) (ω : ℕ → ι) (x : ℝ),
      IsStrictlyNondegenerateIntervalFamily a b ∧ IsPairwiseDisjointIntervalFamily a b ∧
        ¬ HasInfiniteItinerary f a b ω x :=
  ⟨Fin 2, inferInstance, id, markovWitnessLeft, markovWitnessRight,
    fun k ↦ if k % 2 = 0 then 0 else 1, 0,
    isStrictlyNondegenerate_markovWitness, isPairwiseDisjoint_markovWitness,
    not_hasInfiniteItinerary_id_disjoint 0⟩

end Witnesses

end Dynamics
