module

public import PaperLib.Topology.Order.LinearContinuum
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Cantor-Set Obstructions for Compact Densely Ordered Quotients

This module develops the order-theoretic and topological obstruction preventing compact,
nontrivial, densely ordered subsets of $\mathbb{R}$ from embedding into the ternary Cantor set
`cantorSet`, together with the sharp non-closed counterexample obtained by removing the left
endpoints of all complementary middle-third intervals.

1. **Total disconnectedness and interval obstruction**: `cantorSet` is totally disconnected via
   `cantorSetHomeomorphNatToBool` (`PaperLib.Dynamics.isTotallyDisconnected_cantorSet`), so no
   nondegenerate closed interval $[a, b]$ ($a < b$) is contained in `cantorSet`
   (`PaperLib.Dynamics.not_Icc_subset_cantorSet`).
2. **Compact densely ordered subsets of $\mathbb{R}$**: any compact, densely ordered subset
   $S \subseteq \mathbb{R}$ contains $[a, b]$ for all $a, b \in S$
   (`PaperLib.Dynamics.Icc_subset_of_isCompact_denselyOrdered_real`), forms a linear continuum
   (`PaperLib.Dynamics.isLinearContinuum_of_isCompact_denselyOrdered_real`), and equals
   `Set.Icc (sInf S) (sSup S)` when nonempty
   (`PaperLib.Dynamics.eq_Icc_of_isCompact_denselyOrdered_real`). Consequently, no compact,
   nontrivial, densely ordered subset of $\mathbb{R}$ lies inside `cantorSet`
   (`PaperLib.Dynamics.not_denselyOrdered_image_cantorSet`), yielding obstructions for strictly
   monotone or strictly antitone maps (`PaperLib.Dynamics.not_strictMono_into_cantorSet`,
   `PaperLib.Dynamics.not_strictAnti_into_cantorSet`), continuous monotone or antitone maps from
   compact densely ordered spaces
   (`PaperLib.Dynamics.not_exists_strictMono_continuous_to_cantorSet`,
   `PaperLib.Dynamics.not_exists_strictAnti_continuous_to_cantorSet`), quotient factorizations on
   compact subsets (`PaperLib.Dynamics.not_strictMono_quotient_compact_to_cantorSet`,
   `PaperLib.Dynamics.not_strictAnti_quotient_compact_to_cantorSet`), and nonconstant continuous
   maps on linear continua
   (`PaperLib.Dynamics.not_nonconstant_continuous_linearContinuum_to_cantorSet`).
3. **Left-endpoints counterexample and sharpness**: defining `PaperLib.Dynamics.cantorLeftEndpoints`
   as the union $\bigcup_{n=0}^{\infty} \{ m / 3^{n+2} \mid m \text{ odd},\; m < 3^{n+2} \}$, a
   point of `cantorSet` lies in `PaperLib.Dynamics.cantorLeftEndpoints` if and only if its binary
   Cantor code is eventually `true` without being identically `true`
   (`PaperLib.Dynamics.mem_cantorLeftEndpoints_iff_of_mem_cantorSet`). Removing these left endpoints
   produces a subset `cantorSet \ PaperLib.Dynamics.cantorLeftEndpoints` that is nontrivial,
   densely ordered, and not closed (hence not compact) in $\mathbb{R}$
   (`PaperLib.Dynamics.cantorSet_nontrivial_left_endpoints_denselyOrdered`,
   `PaperLib.Dynamics.not_isCompact_cantorSet_sdiff_leftEndpoints`), demonstrating sharpness of
   compactness alongside sharpness witnesses for nontriviality, dense order, and Cantor-set
   inclusion.

## Main declarations

- `PaperLib.Dynamics.isTotallyDisconnected_cantorSet`,
  `PaperLib.Dynamics.not_Icc_subset_cantorSet`: total disconnectedness of `cantorSet` and
  non-containment of nondegenerate closed intervals.
- `PaperLib.Dynamics.Icc_subset_of_isCompact_denselyOrdered_real`,
  `PaperLib.Dynamics.isLinearContinuum_of_isCompact_denselyOrdered_real`,
  `PaperLib.Dynamics.eq_Icc_of_isCompact_denselyOrdered_real`: interval-filling and
  linear-continuum structure of compact densely ordered subsets of $\mathbb{R}$.
- `PaperLib.Dynamics.not_denselyOrdered_image_cantorSet`,
  `PaperLib.Dynamics.not_strictMono_into_cantorSet`,
  `PaperLib.Dynamics.not_strictAnti_into_cantorSet`,
  `PaperLib.Dynamics.not_exists_strictMono_continuous_to_cantorSet`,
  `PaperLib.Dynamics.not_exists_strictAnti_continuous_to_cantorSet`,
  `PaperLib.Dynamics.not_strictMono_quotient_compact_to_cantorSet`,
  `PaperLib.Dynamics.not_strictAnti_quotient_compact_to_cantorSet`,
  `PaperLib.Dynamics.not_nonconstant_continuous_linearContinuum_to_cantorSet`: order-theoretic and
  topological obstructions to embedding into `cantorSet`.
- `PaperLib.Dynamics.cantorLeftEndpoints`, `PaperLib.Dynamics.cantorLeftEndpoints_def`,
  `PaperLib.Dynamics.mem_cantorLeftEndpoints_iff`,
  `PaperLib.Dynamics.mem_cantorLeftEndpoints_iff_of_mem_cantorSet`: odd-numerator triadic rationals
  and their binary-code characterization inside `cantorSet`.
- `PaperLib.Dynamics.nontrivial_cantorSet_sdiff_leftEndpoints`,
  `PaperLib.Dynamics.denselyOrdered_cantorSet_sdiff_leftEndpoints`,
  `PaperLib.Dynamics.not_isClosed_cantorSet_sdiff_leftEndpoints`,
  `PaperLib.Dynamics.not_isCompact_cantorSet_sdiff_leftEndpoints`,
  `PaperLib.Dynamics.cantorSet_nontrivial_left_endpoints_denselyOrdered`: left-endpoints
  counterexample.
-/

public section

open Filter Set TopologicalSpace Topology

namespace PaperLib.Dynamics

section CantorIntervalObstruction

/-- The ternary Cantor set `cantorSet` is totally disconnected in $\mathbb{R}$. -/
theorem isTotallyDisconnected_cantorSet : IsTotallyDisconnected cantorSet := by
  have htd : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  exact totallyDisconnectedSpace_subtype_iff.mp htd

/-- No nondegenerate closed interval $[a, b]$ ($a < b$) is contained in `cantorSet`. -/
theorem not_Icc_subset_cantorSet {a b : ℝ} (hab : a < b) : ¬ (Set.Icc a b ⊆ cantorSet) := by
  intro hsub
  have hss : (Set.Icc a b).Subsingleton :=
    isTotallyDisconnected_cantorSet (Set.Icc a b) hsub isPreconnected_Icc
  exact hab.ne (hss (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le))

/-- Any compact, densely ordered subset $S \subseteq \mathbb{R}$ contains the entire closed
interval $[a, b]$ for all $a, b \in S$. -/
theorem Icc_subset_of_isCompact_denselyOrdered_real {S : Set ℝ} (hSc : IsCompact S)
    (hSd : DenselyOrdered S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    Set.Icc a b ⊆ S := by
  intro c hc
  by_contra hc_nmem
  have hac : a < c := lt_of_le_of_ne hc.1 (fun h ↦ hc_nmem (h ▸ ha))
  have hcb : c < b := lt_of_le_of_ne hc.2 (fun h ↦ hc_nmem (h ▸ hb))
  let A : Set ℝ := S ∩ Set.Iio c
  let B : Set ℝ := S ∩ Set.Ioi c
  have hAne : A.Nonempty := ⟨a, ha, hac⟩
  have hAbdd : BddAbove A := ⟨c, fun _ h ↦ h.2.le⟩
  have hBne : B.Nonempty := ⟨b, hb, hcb⟩
  have hBbdd : BddBelow B := ⟨c, fun _ h ↦ h.2.le⟩
  let x : ℝ := sSup A
  let y : ℝ := sInf B
  have hxS : x ∈ S :=
    hSc.isClosed.closure_subset_iff.mpr Set.inter_subset_left
      (csSup_mem_closure hAne hAbdd)
  have hyS : y ∈ S :=
    hSc.isClosed.closure_subset_iff.mpr Set.inter_subset_left
      (csInf_mem_closure hBne hBbdd)
  have hxc_le : x ≤ c := csSup_le hAne (fun _ h ↦ h.2.le)
  have hcy_le : c ≤ y := le_csInf hBne (fun _ h ↦ h.2.le)
  have hxc : x < c := lt_of_le_of_ne hxc_le (fun h ↦ hc_nmem (h ▸ hxS))
  have hcy : c < y := lt_of_le_of_ne hcy_le (fun h ↦ hc_nmem (h.symm ▸ hyS))
  obtain ⟨z, hxz, hzy⟩ := exists_between (show (⟨x, hxS⟩ : S) < ⟨y, hyS⟩ from hxc.trans hcy)
  rcases lt_or_gt_of_ne (fun h : z.1 = c ↦ hc_nmem (h ▸ z.2)) with hzc | hcz
  · exact (Subtype.coe_lt_coe.mp hxz).not_ge (le_csSup hAbdd ⟨z.2, hzc⟩)
  · exact (Subtype.coe_lt_coe.mp hzy).not_ge (csInf_le hBbdd ⟨z.2, hcz⟩)

/-- Every compact, densely ordered subset $S \subseteq \mathbb{R}$ satisfies
`Order.IsLinearContinuum` under its inherited linear order. -/
theorem isLinearContinuum_of_isCompact_denselyOrdered_real {S : Set ℝ} (hSc : IsCompact S)
    (hSd : DenselyOrdered S) : Order.IsLinearContinuum S where
  denselyOrdered := hSd
  exists_isLUB A hne hbdd := by
    obtain ⟨u, hu⟩ := hbdd
    have himg_ne : (Subtype.val '' A).Nonempty := hne.image Subtype.val
    have himg_bdd : BddAbove (Subtype.val '' A) :=
      ⟨u.1, fun _ ⟨a, ha, hae⟩ ↦ hae ▸ hu ha⟩
    have himg_sub : Subtype.val '' A ⊆ S := by
      rintro _ ⟨a, _, rfl⟩
      exact a.2
    have hs_mem : sSup (Subtype.val '' A) ∈ S :=
      hSc.isClosed.closure_subset_iff.mpr himg_sub (csSup_mem_closure himg_ne himg_bdd)
    refine ⟨⟨sSup (Subtype.val '' A), hs_mem⟩, ?_, ?_⟩
    · intro a ha
      exact Subtype.coe_le_coe.mp (le_csSup himg_bdd ⟨a, ha, rfl⟩)
    · intro b hb
      exact Subtype.coe_le_coe.mp (csSup_le himg_ne fun _ ⟨a, ha, hae⟩ ↦ hae ▸ hb ha)

/-- Every nonempty, compact, densely ordered subset $S \subseteq \mathbb{R}$ coincides with the
closed interval `Set.Icc (sInf S) (sSup S)`. -/
theorem eq_Icc_of_isCompact_denselyOrdered_real {S : Set ℝ} (hSc : IsCompact S)
    (hSn : S.Nonempty) (hSd : DenselyOrdered S) :
    S = Set.Icc (sInf S) (sSup S) := by
  obtain ⟨m, hmS, hm_le⟩ := hSc.exists_isLeast hSn
  obtain ⟨M, hMS, hM_ge⟩ := hSc.exists_isGreatest hSn
  have hm_eq : sInf S = m := IsGLB.csInf_eq ⟨hm_le, fun _ hb ↦ hb hmS⟩ hSn
  have hM_eq : sSup S = M := IsLUB.csSup_eq ⟨hM_ge, fun _ hb ↦ hb hMS⟩ hSn
  rw [hm_eq, hM_eq]
  exact Set.Subset.antisymm (fun x hx ↦ ⟨hm_le hx, hM_ge hx⟩)
    (Icc_subset_of_isCompact_denselyOrdered_real hSc hSd hmS hMS)

/-- No compact, nontrivial, densely ordered subset of $\mathbb{R}$ is contained in `cantorSet`. -/
theorem not_denselyOrdered_image_cantorSet {S : Set ℝ} (hSc : IsCompact S)
    (hSn : S.Nontrivial) (hSd : DenselyOrdered S) (hsub : S ⊆ cantorSet) : False := by
  obtain ⟨a, ha, b, hb, hab⟩ := hSn
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_Icc_subset_cantorSet hlt
      ((Icc_subset_of_isCompact_denselyOrdered_real hSc hSd ha hb).trans hsub)
  · exact not_Icc_subset_cantorSet hgt
      ((Icc_subset_of_isCompact_denselyOrdered_real hSc hSd hb ha).trans hsub)

private lemma denselyOrdered_range_of_strictMono {Q : Type*} [LinearOrder Q] [DenselyOrdered Q]
    {φ : Q → ℝ} (hφm : StrictMono φ) : DenselyOrdered (Set.range φ) := by
  refine ⟨fun ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ hab ↦ ?_⟩
  have habQ : a < b := hφm.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hab)
  obtain ⟨c, hac, hcb⟩ := exists_between habQ
  exact ⟨⟨φ c, c, rfl⟩, Subtype.coe_lt_coe.mpr (hφm hac), Subtype.coe_lt_coe.mpr (hφm hcb)⟩

private lemma denselyOrdered_range_of_strictAnti {Q : Type*} [LinearOrder Q] [DenselyOrdered Q]
    {φ : Q → ℝ} (hφa : StrictAnti φ) : DenselyOrdered (Set.range φ) := by
  refine ⟨fun ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ hab ↦ ?_⟩
  have hbaQ : b < a :=
    lt_of_not_ge fun hle ↦ (Subtype.coe_lt_coe.mp hab).not_ge (hφa.antitone hle)
  obtain ⟨c, hbc, hca⟩ := exists_between hbaQ
  exact ⟨⟨φ c, c, rfl⟩, Subtype.coe_lt_coe.mpr (hφa hca), Subtype.coe_lt_coe.mpr (hφa hbc)⟩

/-- No nontrivial, densely ordered linear order admits a strictly monotone map into `cantorSet`
with compact range. -/
theorem not_strictMono_into_cantorSet {Q : Type*} [LinearOrder Q] [DenselyOrdered Q]
    [Nontrivial Q] (φ : Q → ℝ) (hφm : StrictMono φ) (hφc : IsCompact (Set.range φ))
    (hφ_sub : Set.range φ ⊆ cantorSet) : False := by
  have hd : DenselyOrdered (Set.range φ) := denselyOrdered_range_of_strictMono hφm
  obtain ⟨x, y, hne⟩ := exists_pair_ne Q
  have hn : (Set.range φ).Nontrivial := ⟨φ x, ⟨x, rfl⟩, φ y, ⟨y, rfl⟩, hφm.injective.ne hne⟩
  exact not_denselyOrdered_image_cantorSet hφc hn hd hφ_sub

/-- No nontrivial, densely ordered linear order admits a strictly antitone map into `cantorSet`
with compact range. -/
theorem not_strictAnti_into_cantorSet {Q : Type*} [LinearOrder Q] [DenselyOrdered Q]
    [Nontrivial Q] (φ : Q → ℝ) (hφa : StrictAnti φ) (hφc : IsCompact (Set.range φ))
    (hφ_sub : Set.range φ ⊆ cantorSet) : False := by
  have hd : DenselyOrdered (Set.range φ) := denselyOrdered_range_of_strictAnti hφa
  obtain ⟨x, y, hne⟩ := exists_pair_ne Q
  have hn : (Set.range φ).Nontrivial := ⟨φ x, ⟨x, rfl⟩, φ y, ⟨y, rfl⟩, hφa.injective.ne hne⟩
  exact not_denselyOrdered_image_cantorSet hφc hn hd hφ_sub

/-- No compact, nontrivial, densely ordered topological linear order admits a continuous strictly
monotone map into `cantorSet`. -/
theorem not_exists_strictMono_continuous_to_cantorSet {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [LinearOrder α] [DenselyOrdered α] [Nontrivial α] (φ : α → ℝ)
    (hφc : Continuous φ) (hφm : StrictMono φ) (hφ_sub : Set.range φ ⊆ cantorSet) : False :=
  not_strictMono_into_cantorSet φ hφm (isCompact_range hφc) hφ_sub

/-- No compact, nontrivial, densely ordered topological linear order admits a continuous strictly
antitone map into `cantorSet`. -/
theorem not_exists_strictAnti_continuous_to_cantorSet {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [LinearOrder α] [DenselyOrdered α] [Nontrivial α] (φ : α → ℝ)
    (hφc : Continuous φ) (hφa : StrictAnti φ) (hφ_sub : Set.range φ ⊆ cantorSet) : False :=
  not_strictAnti_into_cantorSet φ hφa (isCompact_range hφc) hφ_sub

private lemma range_eq_image_of_surjOn {X Q : Type*} {K : Set X} {L : X → ℝ}
    {π : X → Q} (hπ : Set.SurjOn π K Set.univ) {φ : Q → ℝ}
    (hfac : ∀ x ∈ K, φ (π x) = L x) :
    Set.range φ = L '' K := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, hxK, rfl⟩ := hπ (Set.mem_univ q)
    exact ⟨x, hxK, (hfac x hxK).symm⟩
  · rintro ⟨x, hxK, rfl⟩
    exact ⟨π x, hfac x hxK⟩

/-- A continuous real-valued function $L$ on a compact subset $K \subseteq X$ cannot map $K$
into `cantorSet` while factoring strictly monotonically through a surjective map $\pi : K \to Q$
onto a nontrivial, densely ordered linear order $Q$. -/
theorem not_strictMono_quotient_compact_to_cantorSet {X Q : Type*} [TopologicalSpace X]
    [LinearOrder Q] [DenselyOrdered Q] [Nontrivial Q] {K : Set X} (hK : IsCompact K)
    {L : X → ℝ} (hLc : ContinuousOn L K) (π : X → Q) (hπ : Set.SurjOn π K Set.univ)
    (φ : Q → ℝ) (hφm : StrictMono φ) (hfac : ∀ x ∈ K, φ (π x) = L x)
    (hsub : L '' K ⊆ cantorSet) : False := by
  have hrange : Set.range φ = L '' K := range_eq_image_of_surjOn hπ hfac
  exact not_strictMono_into_cantorSet φ hφm (hrange ▸ hK.image_of_continuousOn hLc)
    (hrange ▸ hsub)

/-- A continuous real-valued function $L$ on a compact subset $K \subseteq X$ cannot map $K$
into `cantorSet` while factoring strictly antitonically through a surjective map $\pi : K \to Q$
onto a nontrivial, densely ordered linear order $Q$. -/
theorem not_strictAnti_quotient_compact_to_cantorSet {X Q : Type*} [TopologicalSpace X]
    [LinearOrder Q] [DenselyOrdered Q] [Nontrivial Q] {K : Set X} (hK : IsCompact K)
    {L : X → ℝ} (hLc : ContinuousOn L K) (π : X → Q) (hπ : Set.SurjOn π K Set.univ)
    (φ : Q → ℝ) (hφa : StrictAnti φ) (hfac : ∀ x ∈ K, φ (π x) = L x)
    (hsub : L '' K ⊆ cantorSet) : False := by
  have hrange : Set.range φ = L '' K := range_eq_image_of_surjOn hπ hfac
  exact not_strictAnti_into_cantorSet φ hφa (hrange ▸ hK.image_of_continuousOn hLc)
    (hrange ▸ hsub)

/-- No linear continuum equipped with its order topology admits a nonconstant continuous map into
`cantorSet`. -/
theorem not_nonconstant_continuous_linearContinuum_to_cantorSet {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [Order.IsLinearContinuum α] (φ : α → ℝ)
    (hφc : Continuous φ) (hφnc : ∃ x y, φ x ≠ φ y) (hsub : Set.range φ ⊆ cantorSet) : False := by
  have hpc : IsPreconnected (Set.range φ) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image φ hφc.continuousOn
  have hss : (Set.range φ).Subsingleton :=
    isTotallyDisconnected_cantorSet (Set.range φ) hsub hpc
  obtain ⟨x, y, hxy⟩ := hφnc
  exact hxy (hss ⟨x, rfl⟩ ⟨y, rfl⟩)

end CantorIntervalObstruction

section LeftEndpointsCounterexample

/-- The set of normalized odd-numerator triadic rationals
$\bigcup_{n=0}^{\infty} \{ m / 3^{n+2} \mid m \text{ odd},\; m < 3^{n+2} \}$
(corresponding to $\bigcup_{n=1}^{\infty} \{ m / 3^{n+1} \mid m \text{ odd},\; m < 3^{n+1} \}$).
Within `cantorSet`, these points are precisely the left endpoints of the complementary middle-third
intervals. -/
@[expose]
def cantorLeftEndpoints : Set ℝ :=
  ⋃ n : ℕ, { x : ℝ | ∃ m : ℕ, Odd m ∧ m < 3 ^ (n + 2) ∧ x = (m : ℝ) / 3 ^ (n + 2) }

/-- Definitional unfolding of `PaperLib.Dynamics.cantorLeftEndpoints`. -/
lemma cantorLeftEndpoints_def :
    cantorLeftEndpoints =
      ⋃ n : ℕ, { x : ℝ | ∃ m : ℕ, Odd m ∧ m < 3 ^ (n + 2) ∧ x = (m : ℝ) / 3 ^ (n + 2) } :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.cantorLeftEndpoints`. -/
@[grind =]
lemma mem_cantorLeftEndpoints_iff {x : ℝ} :
    x ∈ cantorLeftEndpoints ↔
      ∃ n m : ℕ, Odd m ∧ m < 3 ^ (n + 2) ∧ x = (m : ℝ) / 3 ^ (n + 2) := by
  simp [cantorLeftEndpoints_def]

private def ternarySeq (s : ℕ → Bool) : ℕ → Fin 3 :=
  fun i ↦ cond (s i) 2 0

private lemma ternarySeq_ne_one (s : ℕ → Bool) (i : ℕ) : ternarySeq s i ≠ 1 := by
  cases hsi : s i <;> simp [ternarySeq, hsi]

private lemma ofDigits_ternarySeq_one :
    Real.ofDigits (ternarySeq (fun _ ↦ true)) = 1 := by
  have hfun : ternarySeq (fun _ ↦ true) = fun _ ↦ (⟨3 - 1, by omega⟩ : Fin 3) := by
    ext i
    rfl
  rw [hfun]
  exact Real.ofDigits_const_last_eq_one' (by norm_num)

private lemma ofDigits_ternarySeq_strictMono_at {s t : ℕ → Bool} {n : ℕ}
    (hpref : ∀ i < n, s i = t i) (hsn : s n = false) (htn : t n = true) :
    Real.ofDigits (ternarySeq s) < Real.ofDigits (ternarySeq t) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (ternarySeq s) n,
    Real.ofDigits_eq_sum_add_ofDigits (ternarySeq t) n]
  have hsum :
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (ternarySeq s) i =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm (ternarySeq t) i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Real.ofDigitsTerm, ternarySeq, hpref i (Finset.mem_range.mp hi)]
  rw [hsum]
  have hs_tail : Real.ofDigits (fun j ↦ ternarySeq s (j + n)) ≤ 1 / 3 := by
    rw [Real.ofDigits_eq_sum_add_ofDigits (fun j ↦ ternarySeq s (j + n)) 1]
    simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add, pow_one]
    have h0 : ternarySeq s n = 0 := by simp [ternarySeq, hsn]
    rw [h0]
    have hle := Real.ofDigits_le_one (fun j ↦ ternarySeq s (j + 1 + n))
    norm_num at *
    linarith
  have ht_tail : 2 / 3 ≤ Real.ofDigits (fun j ↦ ternarySeq t (j + n)) := by
    rw [Real.ofDigits_eq_sum_add_ofDigits (fun j ↦ ternarySeq t (j + n)) 1]
    simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add, pow_one]
    have h2 : ternarySeq t n = 2 := by simp [ternarySeq, htn]
    rw [h2]
    have hnn := Real.ofDigits_nonneg (fun j ↦ ternarySeq t (j + 1 + n))
    norm_num at *
    linarith
  have hpow : (0 : ℝ) < ((3 : ℝ) ^ n)⁻¹ := by positivity
  nlinarith

private lemma exists_diff_of_ofDigits_ternarySeq_lt {s t : ℕ → Bool}
    (hlt : Real.ofDigits (ternarySeq s) < Real.ofDigits (ternarySeq t)) :
    ∃ n : ℕ, (∀ i < n, s i = t i) ∧ s n = false ∧ t n = true := by
  classical
  have hne : s ≠ t := fun h ↦ hlt.ne (congrArg (fun u ↦ Real.ofDigits (ternarySeq u)) h)
  have h_ex : ∃ i, s i ≠ t i := Function.ne_iff.mp hne
  let n : ℕ := Nat.find h_ex
  have hpref : ∀ i < n, s i = t i := fun i hi ↦ not_not.mp (Nat.find_min h_ex hi)
  have hn : s n ≠ t n := Nat.find_spec h_ex
  cases hsn : s n with
  | false =>
    cases htn : t n with
    | false => exact absurd (hsn.trans htn.symm) hn
    | true => exact ⟨n, hpref, hsn, htn⟩
  | true =>
    cases htn : t n with
    | false =>
      have hgt := ofDigits_ternarySeq_strictMono_at (fun i hi ↦ (hpref i hi).symm) htn hsn
      exact absurd (hlt.trans hgt) (lt_irrefl _)
    | true => exact absurd (hsn.trans htn.symm) hn

private lemma pow_mul_ternarySeq_prefix_sum (s : ℕ → Bool) (k : ℕ) :
    (3 : ℝ) ^ k * ∑ i ∈ Finset.range k, Real.ofDigitsTerm (ternarySeq s) i =
      2 * ((∑ i ∈ Finset.range k, (cond (s i) 1 0) * 3 ^ (k - 1 - i) : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hpow_eq : (3 : ℝ) ^ k * ((3 : ℝ) ^ (i + 1))⁻¹ = (3 : ℝ) ^ (k - 1 - i) := by
    have hadd : (k - 1 - i) + (i + 1) = k := by omega
    calc
      (3 : ℝ) ^ k * ((3 : ℝ) ^ (i + 1))⁻¹
          = (3 : ℝ) ^ ((k - 1 - i) + (i + 1)) * ((3 : ℝ) ^ (i + 1))⁻¹ := by rw [hadd]
      _ = ((3 : ℝ) ^ (k - 1 - i) * (3 : ℝ) ^ (i + 1)) * ((3 : ℝ) ^ (i + 1))⁻¹ := by
          rw [pow_add]
      _ = (3 : ℝ) ^ (k - 1 - i) := by
          rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hdig : ((ternarySeq s i : Fin 3) : ℝ) = 2 * ((cond (s i) 1 0 : ℕ) : ℝ) := by
    cases hsi : s i <;> simp [ternarySeq, hsi]
  simp only [Real.ofDigitsTerm, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]
  calc
    (3 : ℝ) ^ k * (((ternarySeq s i : Fin 3) : ℝ) * ((3 : ℝ) ^ (i + 1))⁻¹)
        = ((ternarySeq s i : Fin 3) : ℝ) * ((3 : ℝ) ^ k * ((3 : ℝ) ^ (i + 1))⁻¹) := by ring
    _ = (2 * ((cond (s i) 1 0 : ℕ) : ℝ)) * (3 : ℝ) ^ (k - 1 - i) := by rw [hdig, hpow_eq]
    _ = 2 * (((cond (s i) 1 0 : ℕ) : ℝ) * (3 : ℝ) ^ (k - 1 - i)) := by ring

private lemma ofDigits_ternarySeq_mem_cantorLeftEndpoints_of_eventually_true {s : ℕ → Bool}
    {k : ℕ} (hi : ∃ i < k, s i = false) (htail : ∀ j ≥ k, s j = true) :
    Real.ofDigits (ternarySeq s) ∈ cantorLeftEndpoints := by
  let M : ℕ := ∑ i ∈ Finset.range k, (cond (s i) 1 0) * 3 ^ (k - 1 - i)
  have htail_fun : (fun j ↦ ternarySeq s (j + k)) = fun _ ↦ (⟨3 - 1, by omega⟩ : Fin 3) := by
    ext j
    have hsj : s (j + k) = true := htail (j + k) (Nat.le_add_left k j)
    simp [ternarySeq, hsj]
  have htail_val : Real.ofDigits (fun j ↦ ternarySeq s (j + k)) = 1 := by
    rw [htail_fun]
    exact Real.ofDigits_const_last_eq_one' (by norm_num)
  have hx_mul : (3 : ℝ) ^ k * Real.ofDigits (ternarySeq s) = 2 * (M : ℝ) + 1 := by
    rw [Real.ofDigits_eq_sum_add_ofDigits (ternarySeq s) k, mul_add,
      pow_mul_ternarySeq_prefix_sum s k, Nat.cast_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, htail_val]
  obtain ⟨i₀, _, hi₀⟩ := hi
  have hx_lt_one : Real.ofDigits (ternarySeq s) < 1 := by
    rw [← ofDigits_ternarySeq_one]
    have hne : s ≠ fun _ ↦ true := fun h ↦ by simp [h] at hi₀
    classical
    let p : ℕ := Nat.find (Function.ne_iff.mp hne)
    have hp_min : ∀ r < p, s r = true := fun r hr ↦ by
      have := Nat.find_min (Function.ne_iff.mp hne) hr
      simpa using this
    have hp_spec : s p = false := by
      have hne_p : s p ≠ true := Nat.find_spec (Function.ne_iff.mp hne)
      exact Bool.eq_false_iff.mpr hne_p
    exact ofDigits_ternarySeq_strictMono_at hp_min hp_spec rfl
  have hlt_pow : 2 * M + 1 < 3 ^ k := by
    have h1 : ((2 * M + 1 : ℕ) : ℝ) < ((3 ^ k : ℕ) : ℝ) := by
      push_cast
      rw [← hx_mul]
      exact mul_lt_of_lt_one_right (by positivity) hx_lt_one
    exact Nat.cast_lt.mp h1
  refine mem_cantorLeftEndpoints_iff.mpr ⟨k, 9 * (2 * M + 1), ⟨9 * M + 4, by ring⟩, ?_, ?_⟩
  · calc
      9 * (2 * M + 1) < 9 * 3 ^ k := by omega
      _ = 3 ^ (k + 2) := by ring
  · have hpow_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    calc
      Real.ofDigits (ternarySeq s) = (2 * (M : ℝ) + 1) / (3 : ℝ) ^ k :=
        (eq_div_iff hpow_ne).mpr (by rw [mul_comm, hx_mul])
      _ = 9 * (2 * (M : ℝ) + 1) / (3 : ℝ) ^ (k + 2) := by
          rw [pow_add]
          norm_num
          ring

private lemma eventually_true_of_ofDigits_ternarySeq_mem_cantorLeftEndpoints {s : ℕ → Bool}
    (hmem : Real.ofDigits (ternarySeq s) ∈ cantorLeftEndpoints) :
    ∃ k : ℕ, (∃ i < k, s i = false) ∧ (∀ j ≥ k, s j = true) := by
  obtain ⟨n, m, hm_odd, hm_lt, hx_eq⟩ := mem_cantorLeftEndpoints_iff.mp hmem
  let k : ℕ := n + 2
  let M : ℕ := ∑ i ∈ Finset.range k, (cond (s i) 1 0) * 3 ^ (k - 1 - i)
  have hx_mul : (3 : ℝ) ^ k * Real.ofDigits (ternarySeq s) = (m : ℝ) := by
    rw [hx_eq]
    dsimp [k]
    field_simp
  have hx_expand :
      (3 : ℝ) ^ k * Real.ofDigits (ternarySeq s) =
        2 * (M : ℝ) + Real.ofDigits (fun j ↦ ternarySeq s (j + k)) := by
    rw [Real.ofDigits_eq_sum_add_ofDigits (ternarySeq s) k, mul_add,
      pow_mul_ternarySeq_prefix_sum s k, Nat.cast_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  have htail_eq :
      Real.ofDigits (fun j ↦ ternarySeq s (j + k)) = ((m : ℤ) - 2 * (M : ℤ) : ℝ) := by
    push_cast
    linarith
  have htail_nn : (0 : ℤ) ≤ (m : ℤ) - 2 * (M : ℤ) := by
    have : (0 : ℝ) ≤ ((m : ℤ) - 2 * (M : ℤ) : ℝ) :=
      htail_eq ▸ Real.ofDigits_nonneg _
    exact_mod_cast this
  have htail_le : (m : ℤ) - 2 * (M : ℤ) ≤ 1 := by
    have : ((m : ℤ) - 2 * (M : ℤ) : ℝ) ≤ 1 :=
      htail_eq ▸ Real.ofDigits_le_one _
    exact_mod_cast this
  obtain ⟨r, hr⟩ := hm_odd
  have hdiff_one : (m : ℤ) - 2 * (M : ℤ) = 1 := by omega
  have htail_one :
      Real.ofDigits (fun j ↦ ternarySeq s (j + k)) =
        Real.ofDigits (fun _ ↦ (2 : Fin 3)) := by
    have hconst : Real.ofDigits (fun _ ↦ (2 : Fin 3)) = 1 :=
      Real.ofDigits_const_last_eq_one' (by norm_num)
    rw [hconst, htail_eq]
    exact_mod_cast hdiff_one
  have hseq_eq := ofDigits_zero_two_sequence_unique
    (fun j ↦ ternarySeq_ne_one s (j + k)) (fun _ ↦ by decide) htail_one
  have htail : ∀ j ≥ k, s j = true := by
    intro j hj
    have hj_eq : j = (j - k) + k := by omega
    have hdig : ternarySeq s j = 2 := by
      have h0 : ternarySeq s ((j - k) + k) = 2 := congrFun hseq_eq (j - k)
      rwa [← hj_eq] at h0
    cases hsj : s j
    · simp [ternarySeq, hsj] at hdig
    · rfl
  have hx_lt_one : Real.ofDigits (ternarySeq s) < 1 := by
    rw [hx_eq]
    have hm_real : (m : ℝ) < (3 : ℝ) ^ k := by exact_mod_cast hm_lt
    exact (div_lt_one (by positivity)).mpr hm_real
  have hne_all : ∃ i, s i = false := by
    by_contra h_all
    push Not at h_all
    have hs_eq : s = fun _ ↦ true := funext fun i ↦ Bool.eq_true_of_not_eq_false (h_all i)
    rw [hs_eq, ofDigits_ternarySeq_one] at hx_lt_one
    exact lt_irrefl (1 : ℝ) hx_lt_one
  obtain ⟨i, hi⟩ := hne_all
  have hik : i < k := by
    by_contra hik_ge
    exact absurd (htail i (le_of_not_gt hik_ge)) (by simp [hi])
  exact ⟨k, ⟨i, hik, hi⟩, htail⟩

/-- Inside `cantorSet`, a point lies in `PaperLib.Dynamics.cantorLeftEndpoints` if and only if its
binary Cantor code `cantorSetEquivNatToBool ⟨x, hx⟩` is eventually `true` without being identically
`true`. -/
theorem mem_cantorLeftEndpoints_iff_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    x ∈ cantorLeftEndpoints ↔
      ∃ k : ℕ, (∃ i < k, cantorSetEquivNatToBool ⟨x, hx⟩ i = false) ∧
        (∀ j ≥ k, cantorSetEquivNatToBool ⟨x, hx⟩ j = true) := by
  have hx_code :
      Real.ofDigits (ternarySeq (cantorSetEquivNatToBool ⟨x, hx⟩)) = x :=
    congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩)
  constructor
  · intro hmem
    rw [← hx_code] at hmem
    exact eventually_true_of_ofDigits_ternarySeq_mem_cantorLeftEndpoints hmem
  · rintro ⟨k, hi, htail⟩
    rw [← hx_code]
    exact ofDigits_ternarySeq_mem_cantorLeftEndpoints_of_eventually_true hi htail

/-- Zero and one both belong to `cantorSet \ PaperLib.Dynamics.cantorLeftEndpoints`, so the
complement is nontrivial. -/
theorem nontrivial_cantorSet_sdiff_leftEndpoints :
    (cantorSet \ cantorLeftEndpoints).Nontrivial := by
  have h0 : (0 : ℝ) ∈ cantorSet \ cantorLeftEndpoints := by
    refine ⟨zero_mem_cantorSet, fun h ↦ ?_⟩
    obtain ⟨n, m, hm_odd, _, h0eq⟩ := mem_cantorLeftEndpoints_iff.mp h
    have hpow : (3 : ℝ) ^ (n + 2) ≠ 0 := by positivity
    have hm0 : (m : ℝ) = 0 := by
      have := congrArg (· * (3 : ℝ) ^ (n + 2)) h0eq
      simpa [div_mul_cancel₀ _ hpow] using this.symm
    obtain ⟨k, hk⟩ := hm_odd
    have : m = 0 := Nat.cast_eq_zero.mp hm0
    omega
  have h1 : (1 : ℝ) ∈ cantorSet \ cantorLeftEndpoints := by
    refine ⟨ofDigits_ternarySeq_one ▸ ofDigits_bool_to_fin_three_mem_cantorSet _, fun h ↦ ?_⟩
    obtain ⟨n, m, _, hm_lt, h1eq⟩ := mem_cantorLeftEndpoints_iff.mp h
    have hpow : (3 : ℝ) ^ (n + 2) ≠ 0 := by positivity
    have hmeq : (m : ℝ) = (3 : ℝ) ^ (n + 2) := by
      have := congrArg (· * (3 : ℝ) ^ (n + 2)) h1eq
      simpa [div_mul_cancel₀ _ hpow] using this.symm
    have hm_nat : m = 3 ^ (n + 2) := by exact_mod_cast hmeq
    omega
  exact ⟨0, h0, 1, h1, zero_ne_one⟩

/-- The subset `cantorSet \ PaperLib.Dynamics.cantorLeftEndpoints` is densely ordered in the
inherited order from $\mathbb{R}$. -/
theorem denselyOrdered_cantorSet_sdiff_leftEndpoints :
    DenselyOrdered ↥(cantorSet \ cantorLeftEndpoints) := by
  refine ⟨fun ⟨x, hxC, hxL⟩ ⟨y, hyC, hyL⟩ hxy ↦ ?_⟩
  let sx : ℕ → Bool := cantorSetEquivNatToBool ⟨x, hxC⟩
  let sy : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hyC⟩
  have hx_eq : Real.ofDigits (ternarySeq sx) = x :=
    congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hxC⟩)
  have hy_eq : Real.ofDigits (ternarySeq sy) = y :=
    congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨y, hyC⟩)
  have hlt_dig : Real.ofDigits (ternarySeq sx) < Real.ofDigits (ternarySeq sy) := by
    rw [hx_eq, hy_eq]
    exact Subtype.coe_lt_coe.mp hxy
  obtain ⟨n, hpref, hsn, htn⟩ := exists_diff_of_ofDigits_ternarySeq_lt hlt_dig
  have hinf_false : ∀ k : ℕ, ∃ j ≥ k, sx j = false := by
    intro k
    by_contra hnone
    push Not at hnone
    have htail : ∀ j ≥ k, sx j = true := fun j hj ↦ Bool.eq_true_of_not_eq_false (hnone j hj)
    have hnk : n < k := by
      by_contra hge
      exact absurd (htail n (le_of_not_gt hge)) (by simp [hsn])
    exact hxL ((mem_cantorLeftEndpoints_iff_of_mem_cantorSet hxC).mpr ⟨k, ⟨n, hnk, hsn⟩, htail⟩)
  obtain ⟨m, hm_ge, hsm⟩ := hinf_false (n + 1)
  have hnm : n < m := by omega
  let sz : ℕ → Bool := fun i ↦ if i = m then true else sx i
  let z : ℝ := Real.ofDigits (ternarySeq sz)
  have hzC : z ∈ cantorSet := ofDigits_bool_to_fin_three_mem_cantorSet sz
  have hzL : z ∉ cantorLeftEndpoints := by
    intro hzmem
    obtain ⟨k, _, htail_z⟩ :=
      eventually_true_of_ofDigits_ternarySeq_mem_cantorLeftEndpoints hzmem
    obtain ⟨j, hj_ge, hj_false⟩ := hinf_false (max k (m + 1))
    have hjm : j ≠ m := by omega
    have hj_k : k ≤ j := (le_max_left k (m + 1)).trans hj_ge
    have hj_true : sz j = true := htail_z j hj_k
    have hj_val : sz j = false := by simp [sz, hjm, hj_false]
    exact absurd (hj_val.symm.trans hj_true) (by decide)
  have hxz : x < z := by
    rw [← hx_eq]
    refine ofDigits_ternarySeq_strictMono_at (fun i hi ↦ ?_) hsm ?_
    · simp [sz, hi.ne]
    · simp [sz]
  have hzy : z < y := by
    rw [← hy_eq]
    refine ofDigits_ternarySeq_strictMono_at (fun i hi ↦ ?_) ?_ htn
    · have him : i ≠ m := (hi.trans hnm).ne
      simpa [sz, him] using hpref i hi
    · have hnm_ne : n ≠ m := hnm.ne
      simp [sz, hnm_ne, hsn]
  exact ⟨⟨z, hzC, hzL⟩, Subtype.coe_lt_coe.mpr hxz, Subtype.coe_lt_coe.mpr hzy⟩

/-- The subset `cantorSet \ PaperLib.Dynamics.cantorLeftEndpoints` is not closed in $\mathbb{R}$,
as witnessed by the limit point $1/3 \in \mathrm{cantorLeftEndpoints}$. -/
theorem not_isClosed_cantorSet_sdiff_leftEndpoints :
    ¬ IsClosed (cantorSet \ cantorLeftEndpoints) := by
  intro hclosed
  let s_third : ℕ → Bool := fun i ↦ decide (0 < i)
  have hthird_val : Real.ofDigits (ternarySeq s_third) = 1 / 3 := by
    rw [Real.ofDigits_eq_sum_add_ofDigits (ternarySeq s_third) 1]
    simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add, pow_one]
    have h0 : ternarySeq s_third 0 = 0 := by simp [ternarySeq, s_third]
    have htail : (fun j ↦ ternarySeq s_third (j + 1)) =
        fun _ ↦ (⟨3 - 1, by omega⟩ : Fin 3) := by
      ext j
      simp [ternarySeq, s_third]
    rw [h0, htail, Real.ofDigits_const_last_eq_one' (by norm_num)]
    norm_num
  have hthird_left : (1 / 3 : ℝ) ∈ cantorLeftEndpoints :=
    mem_cantorLeftEndpoints_iff.mpr ⟨0, 3, ⟨1, rfl⟩, by norm_num, by norm_num⟩
  let s_seq : ℕ → ℕ → Bool := fun k i ↦ decide (0 < i ∧ i ≤ k)
  let x_seq : ℕ → ℝ := fun k ↦ Real.ofDigits (ternarySeq (s_seq k))
  have hx_mem : ∀ k : ℕ, x_seq k ∈ cantorSet \ cantorLeftEndpoints := by
    intro k
    refine ⟨ofDigits_bool_to_fin_three_mem_cantorSet (s_seq k), fun hmem ↦ ?_⟩
    obtain ⟨K, _, htail⟩ :=
      eventually_true_of_ofDigits_ternarySeq_mem_cantorLeftEndpoints hmem
    have hk_false : s_seq k (max K (k + 1)) = false := by
      simp [s_seq]
    have hk_true : s_seq k (max K (k + 1)) = true := htail (max K (k + 1)) (le_max_left K (k + 1))
    exact absurd (hk_false.symm.trans hk_true) (by decide)
  have hx_tend : Tendsto x_seq atTop (𝓝 (1 / 3 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdist : dist (x_seq k) (1 / 3 : ℝ) ≤ ((3 : ℝ) ^ (k + 1))⁻¹ := by
      rw [Real.dist_eq, ← hthird_val]
      refine Real.abs_ofDigits_sub_ofDigits_le fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp hi
      simp [ternarySeq, s_seq, s_third, hik]
    have hpow_le : ((3 : ℝ) ^ (k + 1))⁻¹ ≤ (1 / 3 : ℝ) ^ K := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity)
        (pow_right_mono₀ (by norm_num) (hk.trans (Nat.le_succ k)))
    exact hdist.trans_lt (hpow_le.trans_lt hK)
  exact (hclosed.mem_of_tendsto hx_tend (Eventually.of_forall hx_mem)).2 hthird_left

/-- The subset `cantorSet \ PaperLib.Dynamics.cantorLeftEndpoints` is not compact in
$\mathbb{R}$. -/
theorem not_isCompact_cantorSet_sdiff_leftEndpoints :
    ¬ IsCompact (cantorSet \ cantorLeftEndpoints) :=
  fun hc ↦ not_isClosed_cantorSet_sdiff_leftEndpoints hc.isClosed

/-- Combined summary of the left-endpoints counterexample:
`cantorSet \ PaperLib.Dynamics.cantorLeftEndpoints` is nontrivial, densely ordered, and not closed
in $\mathbb{R}$. -/
theorem cantorSet_nontrivial_left_endpoints_denselyOrdered :
    (cantorSet \ cantorLeftEndpoints).Nontrivial ∧
      DenselyOrdered ↥(cantorSet \ cantorLeftEndpoints) ∧
      ¬ IsClosed (cantorSet \ cantorLeftEndpoints) :=
  ⟨nontrivial_cantorSet_sdiff_leftEndpoints, denselyOrdered_cantorSet_sdiff_leftEndpoints,
    not_isClosed_cantorSet_sdiff_leftEndpoints⟩

/-- Sharpness witnesses for `PaperLib.Dynamics.not_denselyOrdered_image_cantorSet`, showing that
none of its four hypotheses (nontriviality, dense order, compactness, or inclusion in `cantorSet`)
can be dropped. -/
private theorem cantorObstruction_sharpness_witnesses :
    (IsCompact ({0} : Set ℝ) ∧ DenselyOrdered ({0} : Set ℝ) ∧ ({0} : Set ℝ) ⊆ cantorSet ∧
        ¬ ({0} : Set ℝ).Nontrivial) ∧
      (IsCompact ({0, 1} : Set ℝ) ∧ ({0, 1} : Set ℝ).Nontrivial ∧ ({0, 1} : Set ℝ) ⊆ cantorSet ∧
        ¬ DenselyOrdered ({0, 1} : Set ℝ)) ∧
      ((cantorSet \ cantorLeftEndpoints).Nontrivial ∧
        DenselyOrdered ↥(cantorSet \ cantorLeftEndpoints) ∧
        cantorSet \ cantorLeftEndpoints ⊆ cantorSet ∧
        ¬ IsCompact (cantorSet \ cantorLeftEndpoints)) ∧
      (IsCompact (Set.Icc (0 : ℝ) 1) ∧ (Set.Icc (0 : ℝ) 1).Nontrivial ∧
        DenselyOrdered (Set.Icc (0 : ℝ) 1) ∧ ¬ (Set.Icc (0 : ℝ) 1 ⊆ cantorSet)) := by
  refine ⟨⟨isCompact_singleton, inferInstance, Set.singleton_subset_iff.mpr zero_mem_cantorSet,
      Set.not_nontrivial_singleton⟩,
    ⟨isCompact_singleton.union isCompact_singleton, ⟨0, by simp, 1, by simp, zero_ne_one⟩,
      ?_, ?_⟩,
    ⟨nontrivial_cantorSet_sdiff_leftEndpoints, denselyOrdered_cantorSet_sdiff_leftEndpoints,
      Set.sdiff_subset, not_isCompact_cantorSet_sdiff_leftEndpoints⟩,
    ⟨isCompact_Icc, ⟨0, by norm_num, 1, by norm_num, zero_ne_one⟩, inferInstance,
      not_Icc_subset_cantorSet zero_lt_one⟩⟩
  · intro x hx
    rcases hx with rfl | rfl
    · exact zero_mem_cantorSet
    · exact ofDigits_ternarySeq_one ▸ ofDigits_bool_to_fin_three_mem_cantorSet _
  · intro hd
    obtain ⟨z, hz0, hz1⟩ :=
      @exists_between _ _ hd ⟨0, by simp⟩ ⟨1, by simp⟩ (Subtype.coe_lt_coe.mp zero_lt_one)
    have h0 : (0 : ℝ) < z.1 := Subtype.coe_lt_coe.mp hz0
    have h1 : z.1 < (1 : ℝ) := Subtype.coe_lt_coe.mp hz1
    rcases z.2 with hz | hz
    · linarith
    · rw [Set.mem_singleton_iff] at hz
      linarith

end LeftEndpointsCounterexample

end PaperLib.Dynamics
