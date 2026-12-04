module

public import PaperLib.NumberTheory.NumericalSemigroup.SpecialGap
public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.TypeBound

/-!
# Maximal Minimal Generators and Reflected Gaps of Numerical Semigroups

This module develops general structural results on the largest minimal generator of a numerical
semigroup $S \subseteq \mathbb{N}$, its characterization via symmetric numerical semigroups, the
reflected-gap set $\mathrm{RG}(n, S)$, and Waldi's distinguished-gap upper bound for Wilf's
inequality.

## Main declarations

- `AddSubmonoid.le_two_mul_numericalGenus_add_one_of_mem_minimalGenerators`: every minimal
  generator $a$ of a numerical semigroup $S$ of genus $g$ satisfies $a \le 2g + 1$.
- `AddSubmonoid.mem_minimalGenerators_iff_reflection_bij`: $2g + 1$ is a minimal generator of $S$
  if and only if $n \mapsto 2g + 1 - n$ induces a bijection from $\{1, \ldots, 2g\} \cap S$ onto
  $\{1, \ldots, 2g\} \setminus S$.
- `AddSubmonoid.eq_two_mul_numericalGenus_add_one_iff_isSymmetricNumerical_eraseMinGen`: for
  any minimal generator $a$ of $S$, $a = 2g + 1$ if and only if $S \setminus \{a\}$ is a symmetric
  numerical semigroup.
- `AddSubmonoid.IsSymmetricNumerical.lt_numericalFrobenius_of_mem_minimalGenerators`: every
  minimal generator of a symmetric numerical semigroup $S'$ of multiplicity $m \ge 3$ is strictly
  less than $F(S')$.
- `AddSubmonoid.reflectedGaps`: the set $\mathrm{RG}(n, S) = \{L \in \{1, \ldots, n - 1\} \mid
  L \notin S \wedge n - L \notin S\}$ of reflected gaps of $S$ with respect to $n$.
- `AddSubmonoid.IsDistinguishedGapSet`: predicate asserting that $D \subseteq \mathbb{N} \setminus
  S$ absorbs every gap of $S$ under translation by $S$, together with Waldi's inequality
  `AddSubmonoid.IsDistinguishedGapSet.wilf_bound`.

## References

- R. Fröberg, C. Gottlieb, and R. Häggkvist, *On numerical semigroups*, Semigroup Forum 35
  (1987), 63–83.
- J. C. Rosales and P. A. García-Sánchez, *Numerical Semigroups*, Springer, 2009.
-/

public section

namespace AddSubmonoid

variable {S : AddSubmonoid ℕ}

/-- Every integer $\lambda \ge 2g(S) + 2$ in a numerical semigroup $S$ of genus $g(S)$ is the
sum of two positive elements of $S$. -/
theorem exists_add_of_two_mul_numericalGenus_add_two_le (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : 2 * S.numericalGenus + 2 ≤ n) :
    ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a + b = n := by
  classical
  let t := n / 2
  have ht : S.numericalGenus + 1 ≤ t := by omega
  by_contra! hno
  let f : ℕ → ℕ := fun i ↦ if i ∈ S then n - i else i
  have hmem : ∀ i ∈ Finset.Icc 1 t, f i ∈ hS.finite_numericalGaps.toFinset := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Set.Finite.mem_toFinset, mem_numericalGaps]
    dsimp only [f]
    split_ifs with hiS
    · intro hsub
      exact hno i hiS (n - i) hsub (by omega) (by omega) (by omega)
    · exact hiS
  have hinj : Set.InjOn f (Finset.Icc 1 t : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    dsimp only [f] at hij
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
    · simp only [hiS, hjS, ↓reduceIte] at hij
      omega
    · simp only [hiS, hjS, ↓reduceIte] at hij
      have heq : i = j := by omega
      exact absurd (heq ▸ hiS) hjS
    · simp only [hiS, hjS, ↓reduceIte] at hij
      have heq : i = j := by omega
      exact absurd (heq ▸ hjS) hiS
    · simp only [hiS, hjS, ↓reduceIte] at hij
      exact hij
  have hcard := Finset.card_le_card_of_injOn f hmem hinj
  rw [Nat.card_Icc, ← Set.ncard_eq_toFinset_card _ hS.finite_numericalGaps,
    ← numericalGenus_def S] at hcard
  omega

/-- Every minimal generator of a numerical semigroup $S$ of genus $g$ is at most $2g + 1$. -/
theorem le_two_mul_numericalGenus_add_one_of_mem_minimalGenerators (hS : S.IsNumericalSemigroup)
    {a : ℕ} (ha : a ∈ S.minimalGenerators) : a ≤ 2 * S.numericalGenus + 1 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hx0, hy0, hxy⟩ :=
    exists_add_of_two_mul_numericalGenus_add_two_le hS (n := a) (by omega)
  have hmin := (isMinimalGenerator_iff S a).mp ((mem_minimalGenerators_iff S).mp ha)
  exact hmin.2.2 x hx y hy hx0 hy0 hxy.symm

/-- $2g(S) + 1$ is a minimal generator of a numerical semigroup $S$ if and only if
$n \mapsto 2g(S) + 1 - n$ maps $\{1, \ldots, 2g(S)\} \cap S$ bijectively onto
$\{1, \ldots, 2g(S)\} \setminus S$. -/
theorem mem_minimalGenerators_iff_reflection_bij (hS : S.IsNumericalSemigroup) :
    2 * S.numericalGenus + 1 ∈ S.minimalGenerators ↔
      Set.BijOn (fun n : ℕ ↦ 2 * S.numericalGenus + 1 - n)
        ((S : Set ℕ) ∩ Set.Icc 1 (2 * S.numericalGenus))
        (S.numericalGaps ∩ Set.Icc 1 (2 * S.numericalGenus)) := by
  classical
  set g := S.numericalGenus
  set m := 2 * g + 1
  have hfinS : ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)).Finite :=
    (Set.finite_Icc 1 (2 * g)).inter_of_right _
  have hfinG : (S.numericalGaps ∩ Set.Icc 1 (2 * g)).Finite :=
    (Set.finite_Icc 1 (2 * g)).inter_of_right _
  have hunion : ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)) ∪
      (S.numericalGaps ∩ Set.Icc 1 (2 * g)) = Set.Icc 1 (2 * g) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe, mem_numericalGaps]
    tauto
  have hdisj : Disjoint ((S : Set ℕ) ∩ Set.Icc 1 (2 * g))
      (S.numericalGaps ∩ Set.Icc 1 (2 * g)) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxS, _⟩ ⟨hxG, _⟩
    exact (mem_numericalGaps (S := S)).mp hxG hxS
  have hsum : ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)).ncard +
      (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard = 2 * g := by
    rw [← Set.ncard_union_eq hdisj hfinS hfinG, hunion, ← Finset.coe_Icc,
      Set.ncard_coe_finset, Nat.card_Icc]
    omega
  constructor
  · intro hm
    have hm_min := ((isMinimalGenerator_iff S m).mp ((mem_minimalGenerators_iff S).mp hm)).2.2
    have hmaps : Set.MapsTo (fun n : ℕ ↦ m - n) ((S : Set ℕ) ∩ Set.Icc 1 (2 * g))
        (S.numericalGaps ∩ Set.Icc 1 (2 * g)) := by
      rintro n ⟨hnS, hn1, hn2⟩
      dsimp only
      refine ⟨?_, by omega, by omega⟩
      rw [mem_numericalGaps]
      intro hsub
      exact hm_min n hnS (m - n) hsub (by omega) (by omega) (by omega)
    have hinj : Set.InjOn (fun n : ℕ ↦ m - n) ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)) := by
      rintro a ⟨_, _, ha2⟩ b ⟨_, _, hb2⟩ hab
      dsimp only at hab
      omega
    have hgaps_le : (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard ≤ g := by
      calc (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard
          ≤ S.numericalGaps.ncard :=
            Set.ncard_le_ncard Set.inter_subset_left hS.finite_numericalGaps
        _ = g := (numericalGenus_def S).symm
    have hle : ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)).ncard ≤
        (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard := by
      calc ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)).ncard
          = ((fun n : ℕ ↦ m - n) '' ((S : Set ℕ) ∩ Set.Icc 1 (2 * g))).ncard :=
            (Set.InjOn.ncard_image hinj).symm
        _ ≤ (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard :=
            Set.ncard_le_ncard hmaps.image_subset hfinG
    have hcard_eq : ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)).ncard =
        (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard := by omega
    refine ⟨hmaps, hinj, ?_⟩
    have himg_eq := Set.eq_of_subset_of_ncard_le hmaps.image_subset
      (by rw [Set.InjOn.ncard_image hinj, hcard_eq]) hfinG
    intro y hy
    rw [← himg_eq] at hy
    exact hy
  · intro hbij
    have hcard_eq : ((S : Set ℕ) ∩ Set.Icc 1 (2 * g)).ncard =
        (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard := hbij.ncard_eq
    have hgaps_eq : (S.numericalGaps ∩ Set.Icc 1 (2 * g)).ncard = g := by omega
    have hsub_gaps : S.numericalGaps ⊆ S.numericalGaps ∩ Set.Icc 1 (2 * g) := by
      refine (Set.eq_of_subset_of_ncard_le Set.inter_subset_left ?_ hS.finite_numericalGaps).ge
      rw [hgaps_eq, ← numericalGenus_def]
    have hm_mem : m ∈ S := by
      by_contra hm_not
      have hm_gap : m ∈ S.numericalGaps := (mem_numericalGaps (S := S)).mpr hm_not
      have hm_icc := (hsub_gaps hm_gap).2
      rw [Set.mem_Icc] at hm_icc
      omega
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨hm_mem, by omega, ?_⟩
    intro a ha b hb ha0 hb0 hab
    have ha_le : a ≤ 2 * g := by omega
    have hb_eq : b = m - a := by omega
    have hmaps := hbij.mapsTo ⟨ha, by omega, ha_le⟩
    rw [Set.mem_inter_iff, mem_numericalGaps, ← hb_eq] at hmaps
    exact hmaps.1 hb

/-- For any minimal generator $a$ of a numerical semigroup $S$ of genus $g$, $a = 2g + 1$ if and
only if $S \setminus \{a\}$ is a symmetric numerical semigroup. -/
theorem eq_two_mul_numericalGenus_add_one_iff_isSymmetricNumerical_eraseMinGen
    (hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S.minimalGenerators) :
    a = 2 * S.numericalGenus + 1 ↔ (S.eraseMinGen a).IsSymmetricNumerical := by
  constructor
  · rintro rfl
    rw [isSymmetricNumerical_iff]
    refine ⟨isNumericalSemigroup_eraseMinGen hS (2 * S.numericalGenus + 1), ?_⟩
    have hg' : (S.eraseMinGen (2 * S.numericalGenus + 1)).numericalGenus = S.numericalGenus + 1 :=
      numericalGenus_eraseMinGen hS ha
    have hm_gt : S.numericalFrobenius < ((2 * S.numericalGenus + 1 : ℕ) : ℤ) := by
      have hc_le : S.numericalConductor ≤ 2 * S.numericalGenus :=
        numericalConductor_le_two_mul_numericalGenus hS
      have hf := numericalFrobenius_add_one S
      omega
    have hf' : (S.eraseMinGen (2 * S.numericalGenus + 1)).numericalFrobenius =
        2 * S.numericalGenus + 1 :=
      numericalFrobenius_eraseMinGen_of_gt hS ha hm_gt
    have hc' := numericalFrobenius_add_one (S.eraseMinGen (2 * S.numericalGenus + 1))
    omega
  · intro hsym
    have hS' : (S.eraseMinGen a).IsNumericalSemigroup :=
      ((isSymmetricNumerical_iff (S.eraseMinGen a)).mp hsym).1
    have hc' : (S.eraseMinGen a).numericalConductor = 2 * (S.eraseMinGen a).numericalGenus :=
      ((isSymmetricNumerical_iff (S.eraseMinGen a)).mp hsym).2
    have hg' : (S.eraseMinGen a).numericalGenus = S.numericalGenus + 1 :=
      numericalGenus_eraseMinGen hS ha
    have hne_top' : S.eraseMinGen a ≠ ⊤ := by
      intro htop
      rw [htop, numericalGenus_top] at hg'
      omega
    have hnot_mem : (S.eraseMinGen a).numericalConductor - 1 ∉ S.eraseMinGen a :=
      numericalConductor_sub_one_notMem hS' hne_top'
    have hidx : (S.eraseMinGen a).numericalConductor - 1 = 2 * S.numericalGenus + 1 := by
      rw [hc', hg']
      omega
    rw [hidx, mem_eraseMinGen_iff ha] at hnot_mem
    have hc_le : S.numericalConductor ≤ 2 * S.numericalGenus :=
      numericalConductor_le_two_mul_numericalGenus hS
    have hmem_S : 2 * S.numericalGenus + 1 ∈ S :=
      mem_of_numericalConductor_le hS (by omega)
    by_contra hne
    exact hnot_mem ⟨hmem_S, Ne.symm hne⟩

/-- Let $S'$ be a symmetric numerical semigroup of multiplicity $m \ge 3$. Every minimal
generator of $S'$ is strictly less than $F(S')$. -/
theorem IsSymmetricNumerical.lt_numericalFrobenius_of_mem_minimalGenerators
    {S' : AddSubmonoid ℕ} (hsym : S'.IsSymmetricNumerical)
    (hm : 3 ≤ S'.numericalMultiplicity) {a : ℕ} (ha : a ∈ S'.minimalGenerators) :
    (a : ℤ) < S'.numericalFrobenius := by
  have hS' : S'.IsNumericalSemigroup := ((isSymmetricNumerical_iff S').mp hsym).1
  have hc_eq : S'.numericalConductor = 2 * S'.numericalGenus :=
    ((isSymmetricNumerical_iff S').mp hsym).2
  have hf_add := numericalFrobenius_add_one S'
  have ha_le : a ≤ 2 * S'.numericalGenus + 1 :=
    le_two_mul_numericalGenus_add_one_of_mem_minimalGenerators hS' ha
  have hne_top : S' ≠ ⊤ := by
    intro htop
    rw [htop, numericalMultiplicity_top] at hm
    omega
  have hf_nonneg : 0 ≤ S'.numericalFrobenius := numericalFrobenius_nonneg hS' hne_top
  have h1_not : S'.numericalMultiplicity - 1 ∉ S' := by
    intro hmem
    have hle := numericalMultiplicity_le hmem (by omega)
    omega
  have h2_not : S'.numericalMultiplicity - 2 ∉ S' := by
    intro hmem
    have hle := numericalMultiplicity_le hmem (by omega)
    omega
  have hg_ge : S'.numericalMultiplicity - 1 ≤ S'.numericalGenus := by
    have hsub : Set.Ioo 0 S'.numericalMultiplicity ⊆ S'.numericalGaps := by
      intro x hx
      rw [Set.mem_Ioo] at hx
      rw [mem_numericalGaps]
      intro hxS
      have hle := numericalMultiplicity_le hxS hx.1
      omega
    calc S'.numericalMultiplicity - 1
        = (Finset.Ioo 0 S'.numericalMultiplicity).card := by simp
      _ = (Set.Ioo 0 S'.numericalMultiplicity).ncard := by
          rw [← Finset.coe_Ioo, Set.ncard_coe_finset]
      _ ≤ S'.numericalGaps.ncard := Set.ncard_le_ncard hsub hS'.finite_numericalGaps
      _ = S'.numericalGenus := (numericalGenus_def S').symm
  have hrefl : ∀ x < S'.numericalConductor, (x ∈ S' ↔ S'.numericalConductor - 1 - x ∉ S') :=
    (isSymmetricNumerical_iff_forall_mem_iff_notMem hS').mp hsym
  have hs1 : S'.numericalConductor - 1 - (S'.numericalMultiplicity - 1) ∈ S' := by
    have := (hrefl (S'.numericalMultiplicity - 1) (by omega)).not.mp h1_not
    simpa using this
  have hs2 : S'.numericalConductor - 1 - (S'.numericalMultiplicity - 2) ∈ S' := by
    have := (hrefl (S'.numericalMultiplicity - 2) (by omega)).not.mp h2_not
    simpa using this
  have hmin := ((isMinimalGenerator_iff S' a).mp ((mem_minimalGenerators_iff S').mp ha)).2.2
  have hm_mem : S'.numericalMultiplicity ∈ S' := numericalMultiplicity_mem hS'
  have hm_pos : 0 < S'.numericalMultiplicity := numericalMultiplicity_pos hS'
  by_contra! hge
  have ha_cases : a = S'.numericalFrobenius.toNat ∨ a = S'.numericalConductor ∨
      a = S'.numericalConductor + 1 := by omega
  rcases ha_cases with rfl | rfl | rfl
  · have hnot : S'.numericalFrobenius.toNat ∉ S' := numericalFrobenius_toNat_notMem hS' hne_top
    exact hnot (minimalGenerators_subset S' ha)
  · exact hmin S'.numericalMultiplicity hm_mem
      (S'.numericalConductor - 1 - (S'.numericalMultiplicity - 1)) hs1 hm_pos (by omega) (by omega)
  · exact hmin S'.numericalMultiplicity hm_mem
      (S'.numericalConductor - 1 - (S'.numericalMultiplicity - 2)) hs2 hm_pos (by omega) (by omega)

/-- The set of reflected gaps $\mathrm{RG}(n, S) = \{L \in \{1, \ldots, n - 1\} \mid
L \notin S \wedge n - L \notin S\}$ of an additive submonoid $S \subseteq \mathbb{N}$ with
respect to $n \in \mathbb{N}$. -/
@[expose] def reflectedGaps (S : AddSubmonoid ℕ) (n : ℕ) : Set ℕ :=
  {L ∈ Set.Ioo 0 n | L ∉ S ∧ n - L ∉ S}

theorem reflectedGaps_def (S : AddSubmonoid ℕ) (n : ℕ) :
    S.reflectedGaps n = {L ∈ Set.Ioo 0 n | L ∉ S ∧ n - L ∉ S} := rfl

@[simp]
theorem mem_reflectedGaps_iff {S : AddSubmonoid ℕ} {n L : ℕ} :
    L ∈ S.reflectedGaps n ↔ 0 < L ∧ L < n ∧ L ∉ S ∧ n - L ∉ S := by
  simp [reflectedGaps, and_assoc]

theorem finite_reflectedGaps (S : AddSubmonoid ℕ) (n : ℕ) : (S.reflectedGaps n).Finite :=
  (Set.finite_Ioo 0 n).subset fun _ h ↦ h.1

/-- A set $D$ of gaps of $S \subseteq \mathbb{N}$ is *distinguished* if for every gap
$a \notin S$, there exists $s \in S$ such that $a + s \in D$. -/
@[expose] def IsDistinguishedGapSet (S : AddSubmonoid ℕ) (D : Set ℕ) : Prop :=
  D ⊆ S.numericalGaps ∧ ∀ a ∈ S.numericalGaps, ∃ s ∈ S, a + s ∈ D

theorem isDistinguishedGapSet_def (S : AddSubmonoid ℕ) (D : Set ℕ) :
    S.IsDistinguishedGapSet D ↔ D ⊆ S.numericalGaps ∧ ∀ a ∈ S.numericalGaps, ∃ s ∈ S, a + s ∈ D :=
  Iff.rfl

/-- Every distinguished set of gaps contains all pseudo-Frobenius elements of $S$. -/
theorem numericalPseudoFrobenius_subset_of_isDistinguishedGapSet
    {S : AddSubmonoid ℕ} {D : Set ℕ} (hD : S.IsDistinguishedGapSet D) :
    S.numericalPseudoFrobenius ⊆ D := by
  intro p hp
  rw [mem_numericalPseudoFrobenius_iff] at hp
  obtain ⟨s, hs, hps⟩ := hD.2 p ((mem_numericalGaps (S := S)).mpr hp.1)
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simpa using hps
  · exfalso
    exact ((mem_numericalGaps (S := S)).mp (hD.1 hps)) (hp.2 s hs hs_pos)

/-- Waldi's distinguished-gap bound: if $D$ is a distinguished set of gaps of a numerical
semigroup $S$, then $(|D| + 1) \cdot g(S) \le |D| \cdot c(S)$, i.e.,
$g(S) / (F(S) + 1) \le |D| / (|D| + 1)$. -/
theorem IsDistinguishedGapSet.wilf_bound {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {D : Set ℕ} (hD : S.IsDistinguishedGapSet D) :
    (D.ncard + 1) * S.numericalGenus ≤ D.ncard * S.numericalConductor := by
  classical
  have hD_fin : D.Finite := hS.finite_numericalGaps.subset hD.1
  have hL_fin : S.numericalLeftElements.Finite := hS.finite_numericalLeftElements
  let D_fin := hD_fin.toFinset
  let L_fin := hL_fin.toFinset
  let M : Finset ℕ := D_fin.biUnion fun d ↦ L_fin.image fun s ↦ d - s
  have hsub : hS.finite_numericalGaps.toFinset ⊆ M := by
    intro a ha
    rw [Set.Finite.mem_toFinset] at ha
    obtain ⟨s, hs, has⟩ := hD.2 a ha
    have has_not_mem : a + s ∉ S := (mem_numericalGaps (S := S)).mp (hD.1 has)
    have has_lt : a + s < S.numericalConductor :=
      lt_of_not_ge fun hge ↦ has_not_mem (mem_of_numericalConductor_le hS hge)
    have hs_mem_L : s ∈ L_fin := by
      rw [Set.Finite.mem_toFinset, numericalLeftElements_eq_inter_Iio]
      exact ⟨hs, Set.mem_Iio.mpr (by omega)⟩
    have hd_mem_D : a + s ∈ D_fin := (Set.Finite.mem_toFinset hD_fin).mpr has
    rw [Finset.mem_biUnion]
    refine ⟨a + s, hd_mem_D, Finset.mem_image.mpr ⟨s, hs_mem_L, by omega⟩⟩
  have hcard_le : S.numericalGenus ≤ D.ncard * S.numericalLeftCard := by
    calc S.numericalGenus
        = S.numericalGaps.ncard := numericalGenus_def S
      _ = hS.finite_numericalGaps.toFinset.card :=
        Set.ncard_eq_toFinset_card _ hS.finite_numericalGaps
      _ ≤ M.card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ D_fin, (L_fin.image fun s ↦ d - s).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D_fin, L_fin.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = D_fin.card * L_fin.card := by simp
      _ = D.ncard * S.numericalLeftCard := by
          rw [← Set.ncard_eq_toFinset_card D hD_fin,
            ← Set.ncard_eq_toFinset_card S.numericalLeftElements hL_fin, ← numericalLeftCard_def]
  have hc_eq : S.numericalConductor = S.numericalGenus + S.numericalLeftCard :=
    hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
  nlinarith

end AddSubmonoid
