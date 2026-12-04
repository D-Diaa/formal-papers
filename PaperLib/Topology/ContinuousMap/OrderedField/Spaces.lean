module

public import PaperLib.Topology.ContinuousMap.OrderedField.Basic
public import PaperLib.Topology.Separation.AlmostPSpace
public import Mathlib.RingTheory.HahnSeries.Lex
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-!
# Cofinality, Cauchy Completeness, $P_F$-Spaces, and Almost $P_F$-Spaces

This module develops the order-theoretic and topological theory of ordered-field function rings:

1. **Countable cofinality and sequential Cauchy completeness**: characterizes `Order.cof F = ℵ₀`
   via cofinal strictly increasing and coinitial strictly decreasing sequences, defines
   `PaperLib.OrderedField.IsOrderSeqCauchy` and `PaperLib.OrderedField.IsOrderCauchyComplete`
   without creating a `UniformSpace` instance, and defines the class $\mathcal{F}$
   (`PaperLib.OrderedField.IsCofinalCauchyComplete`). Proves that every `IsCofinalCauchyComplete`
   field forces every $F$-zero set to be $G_\delta$ and allows uniform infinite series of
   continuous $F$-valued maps bounded by summable sequences in $F$, yielding the separation lemma
   for compact subsets of $G_\delta$ sets.
2. **$P_F$-spaces (`PaperLib.TopologicalSpace.IsPFSpace`)**: defined via von Neumann regularity
   of $C(X, F)$ (`Ring.IsVonNeumannRegular C(X, F)`), proved equivalent to openness of every
   $F$-zero set (`IsPFSpace.isOpen_fZeroSet`), to every ideal (or proper ideal) of $C(X, F)$ being
   a $z^\circ$-ideal, and to `IsPSpace X` when `F` is `IsCofinalCauchyComplete`.
3. **Almost $P_F$-spaces (`PaperLib.TopologicalSpace.IsAlmostPFSpace`)**: completely $F$-regular
   spaces in which every nonempty $F$-zero set has nonempty interior; proves equivalence with
   regular closedness $Z(f) = \overline{\mathrm{int}(Z(f))}$, coincidence with `IsAlmostPSpace X`
   when `F` is `IsCofinalCauchyComplete`, fixed maximal $z^\circ$-ideals in intermediate rings
   $A(X, F)$, direct proof that every maximal ideal of $C(X, F)$ is a $z_F$-ideal and maximal
   $z^\circ$-ideal characterization on almost $P_F$-spaces, non-maximality witness for
   $A \neq C(X, F)$, and characterization of $A(X, F) = C(X, F)$ on almost $P_F$-spaces.
4. **Non-archimedean $\mathcal{F}$ witness**: constructs the lexicographically ordered Laurent
   series field `Lex (HahnSeries ℤ ℚ)` equipped with `Preorder.topology`, proving it satisfies
   `IsCofinalCauchyComplete` and is non-archimedean.

## Main declarations

- `PaperLib.Order.exists_strictMono_cofinal_iff_cof_eq_aleph0`,
  `PaperLib.Order.exists_strictAnti_coinitial_pos_iff_cof_eq_aleph0`,
  `PaperLib.Order.exists_strictAnti_half_pos_iff_cof_eq_aleph0`
- `PaperLib.OrderedField.IsOrderSeqCauchy`, `PaperLib.OrderedField.IsOrderCauchyComplete`,
  `PaperLib.OrderedField.IsCofinalCauchyComplete`
- `PaperLib.ContinuousMap.isGδ_fZeroSet_of_cof_eq_aleph0`,
  `PaperLib.TopologicalSpace.exists_fZeroSet_subset_of_isCompact_of_isGδ`,
  `PaperLib.TopologicalSpace.exists_fZeroSet_mem_subset_of_isGδ`
- `PaperLib.TopologicalSpace.IsPFSpace`, `PaperLib.TopologicalSpace.isPFSpace_tfae`,
  `PaperLib.TopologicalSpace.IsPFSpace.isPSpace_of_isCofinalCauchyComplete`,
  `PaperLib.TopologicalSpace.isPFSpace_iff_isPSpace`,
  `PaperLib.ContinuousMap.IsOrderedIntermediateRing.eq_top_iff_forall_isZZeroIdeal_of_isPFSpace`
- `PaperLib.TopologicalSpace.IsAlmostPFSpace`,
  `PaperLib.TopologicalSpace.isAlmostPFSpace_iff_forall_fZeroSet_eq_closure_interior`,
  `PaperLib.TopologicalSpace.isAlmostPFSpace_iff_isAlmostPSpace`,
  `PaperLib.ContinuousMap.mem_of_fZeroSet_subset_of_isMaximal`,
  `PaperLib.TopologicalSpace.isAlmostPFSpace_iff_forall_isMaximal_isZZeroIdeal`,
  `IsOrderedIntermediateRing.isAlmostPFSpace_iff_forall_fixedMaximal_isZZeroIdeal`,
  `IsOrderedIntermediateRing.exists_isMaximal_not_isZZeroIdeal_of_ne_top`,
  `IsOrderedIntermediateRing.eq_top_iff_forall_isMaximal_isZZeroIdeal`
- `PaperLib.HahnSeries.lexIntRat_isCofinalCauchyComplete`,
  `PaperLib.HahnSeries.lexIntRat_not_archimedean`
-/

public section

open Filter Set Topology

namespace PaperLib

/-! ### 1. Countable cofinality, Cauchy completeness, and family $\mathcal{F}$ -/

section CofinalityAndCauchy

namespace Order

section Cofinality

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A strictly increasing cofinal sequence exists in an ordered field $F$ iff `Order.cof F = ℵ₀`. -/
theorem exists_strictMono_cofinal_iff_cof_eq_aleph0 :
    (∃ u : ℕ → F, StrictMono u ∧ ∀ x : F, ∃ n : ℕ, x < u n) ↔
      _root_.Order.cof F = Cardinal.aleph0 := by
  constructor
  · rintro ⟨u, hu_mono, hu_cof⟩
    have hcof_range : IsCofinal (Set.range u) := fun x ↦ by
      obtain ⟨n, hn⟩ := hu_cof x
      exact ⟨u n, Set.mem_range_self n, hn.le⟩
    rw [← _root_.Order.cof_eq_of_isCofinal hcof_range]
    have hcount : Countable (Set.range u) := Set.countable_range u |>.to_subtype
    have hnomax : NoMaxOrder (Set.range u) := ⟨fun ⟨y, n, hn⟩ ↦ by
      subst hn
      refine ⟨⟨u (n + 1), Set.mem_range_self (n + 1)⟩, ?_⟩
      exact hu_mono (Nat.lt_succ_self n)⟩
    exact _root_.Order.cof_eq_aleph0
  · intro hcof
    obtain ⟨s, hs_cof, hs_card⟩ := _root_.Order.exists_cof_eq F
    rw [hcof] at hs_card
    have hcount : s.Countable := Cardinal.mk_le_aleph0_iff.mp hs_card.le
    have hs_ne : s.Nonempty := hs_cof.nonempty
    obtain ⟨e, he⟩ := hcount.exists_surjective hs_ne
    let u : ℕ → F := Nat.rec (e 0 : F) fun n prev ↦ max (prev + 1) ((e (n + 1) : F))
    have hu_succ : ∀ n, u n < u (n + 1) := fun n ↦
      lt_of_lt_of_le (lt_add_one (u n)) (le_max_left _ _)
    have hu_mono : StrictMono u := strictMono_nat_of_lt_succ hu_succ
    have hu_ge : ∀ n : ℕ, (e n : F) ≤ u n := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    refine ⟨u, hu_mono, fun x ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hs_cof (x + 1)
    obtain ⟨n, hn⟩ := he ⟨y, hy⟩
    refine ⟨n, ?_⟩
    have hyn : (e n : F) = y := congrArg Subtype.val hn
    linarith [lt_add_one x, hxy, hu_ge n]

/-- A strictly decreasing coinitial positive sequence converging to $0$ exists in $F$ iff
`Order.cof F = ℵ₀`. -/
theorem exists_strictAnti_coinitial_pos_iff_cof_eq_aleph0 :
    (∃ b : ℕ → F, StrictAnti b ∧ (∀ n, 0 < b n) ∧ ∀ ε : F, 0 < ε → ∃ n : ℕ, b n < ε) ↔
      _root_.Order.cof F = Cardinal.aleph0 := by
  rw [← exists_strictMono_cofinal_iff_cof_eq_aleph0]
  constructor
  · rintro ⟨b, hb_anti, hb_pos, hb_small⟩
    refine ⟨fun n ↦ (b n)⁻¹, fun m n hmn ↦ inv_strictAnti₀ (hb_pos n) (hb_anti hmn), fun x ↦ ?_⟩
    by_cases hx : x ≤ 0
    · exact ⟨0, hx.trans_lt (inv_pos.mpr (hb_pos 0))⟩
    · have hxpos : 0 < x := not_le.mp hx
      obtain ⟨n, hn⟩ := hb_small x⁻¹ (inv_pos.mpr hxpos)
      refine ⟨n, ?_⟩
      simpa using inv_strictAnti₀ (hb_pos n) hn
  · rintro ⟨u, hu_mono, hu_cof⟩
    have hu_pos : ∀ n : ℕ, 0 < max (u n) 1 := fun n ↦ zero_lt_one.trans_le (le_max_right _ _)
    let u' : ℕ → F := Nat.rec (max (u 0) 1) fun n prev ↦ max (prev + 1) (u (n + 1))
    have hu'_succ : ∀ n, u' n < u' (n + 1) := fun n ↦
      lt_of_lt_of_le (lt_add_one (u' n)) (le_max_left _ _)
    have hu'_mono : StrictMono u' := strictMono_nat_of_lt_succ hu'_succ
    have hu'_pos : ∀ n, 0 < u' n := fun n ↦ by
      cases n with
      | zero => exact hu_pos 0
      | succ k => exact (hu_pos 0).trans (hu'_mono (Nat.succ_pos k))
    have hu'_ge : ∀ n, u n ≤ u' n := fun n ↦ by
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact le_max_right _ _
    refine ⟨fun n ↦ (u' n)⁻¹, fun m n hmn ↦ inv_strictAnti₀ (hu'_pos m) (hu'_mono hmn),
      fun n ↦ inv_pos.mpr (hu'_pos n), fun ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := hu_cof ε⁻¹
    exact ⟨n, by simpa using inv_strictAnti₀ (inv_pos.mpr hε) (hn.trans_le (hu'_ge n))⟩

/-- A strictly decreasing coinitial sequence $b_n > 0$ with geometric decay $b_{n+1} \le b_n / 2$
exists in an ordered field $F$ iff `Order.cof F = ℵ₀`. -/
theorem exists_strictAnti_half_pos_iff_cof_eq_aleph0 :
    (∃ b : ℕ → F, StrictAnti b ∧ (∀ n, 0 < b n) ∧ (∀ n, b (n + 1) ≤ b n / 2) ∧
      ∀ ε : F, 0 < ε → ∃ n : ℕ, b n < ε) ↔ _root_.Order.cof F = Cardinal.aleph0 := by
  constructor
  · rintro ⟨b, hb_anti, hb_pos, _, hb_small⟩
    exact exists_strictAnti_coinitial_pos_iff_cof_eq_aleph0.mp ⟨b, hb_anti, hb_pos, hb_small⟩
  · intro hcof
    obtain ⟨c, _, hc_pos, hc_small⟩ := exists_strictAnti_coinitial_pos_iff_cof_eq_aleph0.mpr hcof
    let b : ℕ → F := Nat.rec (c 0) fun n prev ↦ min (prev / 2) (c (n + 1))
    have hb_pos : ∀ n, 0 < b n := fun n ↦ by
      induction n with
      | zero => exact hc_pos 0
      | succ n ih => exact lt_min (half_pos ih) (hc_pos (n + 1))
    have hb_half : ∀ n, b (n + 1) ≤ b n / 2 := fun n ↦ min_le_left _ _
    have hb_anti : StrictAnti b := strictAnti_nat_of_succ_lt fun n ↦
      (hb_half n).trans_lt (div_lt_self (hb_pos n) one_lt_two)
    refine ⟨b, hb_anti, hb_pos, hb_half, fun ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := hc_small ε hε
    cases n with
    | zero => exact ⟨0, hn⟩
    | succ k => exact ⟨k + 1, (min_le_right _ _).trans_lt hn⟩

end Cofinality

end Order

namespace OrderedField

section SeqCauchyDef

variable {F : Type*} [AddCommGroup F] [LinearOrder F]

/-- A sequence $a : \mathbb{N} \to F$ in an ordered group or field $F$ is *order-Cauchy* if for
every $\varepsilon > 0$ in $F$, there is $N \in \mathbb{N}$ such that $|a_m - a_n| < \varepsilon$
for all $m, n \ge N$. -/
@[expose] def IsOrderSeqCauchy (a : ℕ → F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |a m - a n| < ε

/-- Equivalence characterization of `PaperLib.OrderedField.IsOrderSeqCauchy`. -/
@[grind =]
theorem isOrderSeqCauchy_iff {a : ℕ → F} :
    IsOrderSeqCauchy a ↔
      ∀ ε : F, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |a m - a n| < ε := Iff.rfl

end SeqCauchyDef

section CauchyTopology

variable {F : Type*} [AddCommGroup F] [LinearOrder F] [TopologicalSpace F]

variable (F) in
/-- A topological ordered field or group $F$ is *sequentially Cauchy complete* if every
order-Cauchy sequence in $F$ converges in $F$. -/
class IsOrderCauchyComplete : Prop where
  /-- Every order-Cauchy sequence has a limit in $F$. -/
  exists_tendsto_of_isOrderSeqCauchy :
    ∀ ⦃a : ℕ → F⦄, IsOrderSeqCauchy a → ∃ L : F, Tendsto a atTop (𝓝 L)

/-- Equivalence characterization of `PaperLib.OrderedField.IsOrderCauchyComplete`. -/
@[grind =]
theorem isOrderCauchyComplete_iff :
    IsOrderCauchyComplete F ↔
      ∀ ⦃a : ℕ → F⦄, IsOrderSeqCauchy a → ∃ L : F, Tendsto a atTop (𝓝 L) :=
  ⟨fun h ↦ h.exists_tendsto_of_isOrderSeqCauchy, fun h ↦ ⟨h⟩⟩

/-- In any ordered additive group with no maximum element and the order topology,
`Tendsto f l (𝓝 L)` holds iff $\forall \varepsilon > 0,\, \forallᶠ x,\, |f x - L| < \varepsilon$. -/
theorem tendsto_nhds_iff_abs_lt [IsOrderedAddMonoid F] [OrderTopology F] [NoMaxOrder F]
    {α : Type*} {l : Filter α} {f : α → F} {L : F} :
    Tendsto f l (𝓝 L) ↔ ∀ ε : F, 0 < ε → ∀ᶠ x in l, |f x - L| < ε := by
  rw [(nhds_basis_abs_sub_lt L).tendsto_right_iff]
  simp only [Set.mem_ofPred_eq]

/-- Compatibility witness: $\mathbb{R}$ is sequentially Cauchy complete in our order sense. -/
instance instIsOrderCauchyCompleteReal : IsOrderCauchyComplete ℝ where
  exists_tendsto_of_isOrderSeqCauchy a ha := by
    have hc : CauchySeq a := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := ha ε hε
      exact ⟨N, fun m hm n hn ↦ by simpa [Real.dist_eq] using hN m n hm hn⟩
    exact cauchySeq_tendsto_of_complete hc

end CauchyTopology

section CofinalCauchyComplete

/-- The class $\mathcal{F}$ of totally ordered fields (with order topology) having countable
cofinality `Order.cof F = ℵ₀` and sequential Cauchy completeness `IsOrderCauchyComplete F`. -/
class IsCofinalCauchyComplete (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] : Prop extends IsOrderCauchyComplete F where
  /-- Countable cofinality `Order.cof F = ℵ₀`. -/
  cof_eq_aleph0 : _root_.Order.cof F = Cardinal.aleph0

/-- Equivalence characterization of `PaperLib.OrderedField.IsCofinalCauchyComplete`. -/
@[grind =]
theorem isCofinalCauchyComplete_iff (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    IsCofinalCauchyComplete F ↔
      IsOrderCauchyComplete F ∧ _root_.Order.cof F = Cardinal.aleph0 :=
  ⟨fun h ↦ ⟨h.toIsOrderCauchyComplete, h.cof_eq_aleph0⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- $\mathbb{R}$ belongs to the family $\mathcal{F}$. -/
instance instIsCofinalCauchyCompleteReal : IsCofinalCauchyComplete ℝ where
  cof_eq_aleph0 := Order.exists_strictMono_cofinal_iff_cof_eq_aleph0.mp
    ⟨Nat.cast, fun _ _ h ↦ by exact_mod_cast h, fun x ↦ exists_nat_gt x⟩

end CofinalCauchyComplete

end OrderedField

end CofinalityAndCauchy

open OrderedField

/-! ### 2. $G_\delta$ property of zero sets and compact-$G_\delta$ separation -/

section ZeroSetGDeltaAndSeparation

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

/-- If `Order.cof F = ℵ₀`, then every $F$-zero set $Z(f)$ ($f \in C(X, F)$) is a $G_\delta$
subset of $X$. -/
theorem ContinuousMap.isGδ_fZeroSet_of_cof_eq_aleph0
    (hcof : _root_.Order.cof F = Cardinal.aleph0) (f : C(X, F)) : IsGδ f.fZeroSet := by
  obtain ⟨b, _, hb_pos, hb_small⟩ :=
    Order.exists_strictAnti_coinitial_pos_iff_cof_eq_aleph0.mpr hcof
  refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ {y : X | |f y| < b n},
    fun n ↦ isOpen_lt f.continuous.abs continuous_const, Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · exact Set.mem_iInter.mpr fun n ↦ by
      change |f y| < b n
      rw [_root_.ContinuousMap.mem_fZeroSet_iff.mp hy, abs_zero]
      exact hb_pos n
  · by_contra hne
    obtain ⟨n, hn⟩ := hb_small |f y| (abs_pos.mpr hne)
    exact lt_irrefl _ ((Set.mem_iInter.mp hy n).trans hn)

/-- Pointwise sequential Cauchy limit of continuous maps into an ordered field is continuous when
the partial sums are uniformly Cauchy. -/
private lemma exists_continuous_limit_of_uniform_cauchy [IsOrderCauchyComplete F]
    {S : ℕ → C(X, F)} {b : ℕ → F} (hb_anti : Antitone b)
    (hb_small : ∀ ε : F, 0 < ε → ∃ n : ℕ, b n < ε)
    (hbound : ∀ m n : ℕ, m ≤ n → ∀ x : X, |S n x - S m x| ≤ b m) :
    ∃ L : C(X, F), ∀ x : X, Tendsto (fun n ↦ S n x) atTop (𝓝 (L x)) := by
  have hpt : ∀ x : X, ∃ l : F, Tendsto (fun n ↦ S n x) atTop (𝓝 l) := fun x ↦ by
    refine IsOrderCauchyComplete.exists_tendsto_of_isOrderSeqCauchy fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hb_small ε hε
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact (hbound m n hmn x).trans_lt ((hb_anti hm).trans_lt hN)
    · exact (hbound n m hnm x).trans_lt ((hb_anti hn).trans_lt hN)
  choose L hL using hpt
  have hL_bound : ∀ m : ℕ, ∀ x : X, |L x - S m x| ≤ b m := fun m x ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_nhds_iff_abs_lt.mp (hL x)) ε hε)
    let k := max m N
    have h1 : |S k x - S m x| ≤ b m := hbound m k (le_max_left _ _) x
    have h2 : |L x - S k x| < ε := by
      rw [abs_sub_comm]; exact hN k (le_max_right _ _)
    calc |L x - S m x| = |(L x - S k x) + (S k x - S m x)| := by ring_nf
      _ ≤ |L x - S k x| + |S k x - S m x| := abs_add_le _ _
      _ < ε + b m := add_lt_add_of_lt_of_le h2 h1
      _ = b m + ε := add_comm _ _
  have hL_cont : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, tendsto_nhds_iff_abs_lt]
    intro ε hε
    have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
    obtain ⟨N, hN⟩ := hb_small (ε / 3) hε3
    have hS_cont : Tendsto (S N) (𝓝 x₀) (𝓝 (S N x₀)) := (S N).continuous.continuousAt
    filter_upwards [tendsto_nhds_iff_abs_lt.mp hS_cont (ε / 3) hε3] with x hx
    have h1 : |L x - S N x| ≤ b N := hL_bound N x
    have h2 : |S N x - S N x₀| < ε / 3 := hx
    have h3 : |S N x₀ - L x₀| ≤ b N := by rw [abs_sub_comm]; exact hL_bound N x₀
    calc |L x - L x₀| = |(L x - S N x) + (S N x - S N x₀) + (S N x₀ - L x₀)| := by ring_nf
      _ ≤ |L x - S N x| + |S N x - S N x₀| + |S N x₀ - L x₀| := by
        grw [abs_add_le, abs_add_le]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact ⟨⟨L, hL_cont⟩, hL⟩

private lemma exists_fZeroSet_compact_subset_isOpen
    [_root_.TopologicalSpace.IsCompletelyFRegular X F]
    {S U : Set X} (hSc : IsCompact S) (hUo : IsOpen U) (hSU : S ⊆ U) :
    ∃ φ : C(X, F), (∀ x : X, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x ∈ S, φ x = 0) ∧
      (∀ x ∉ U, φ x = 1) := by
  classical
  have hcover : ∀ x : S, ∃ f : C(X, F),
      (∀ y : X, 0 ≤ f y ∧ f y ≤ 1) ∧ f x.1 = 0 ∧ ∀ y ∉ U, f y = 1 := fun x ↦ by
    obtain ⟨g, _, hgx, hg_compl⟩ :=
      _root_.TopologicalSpace.IsCompletelyFRegular.completely_f_regular (F := F) x.1 Uᶜ
        hUo.isClosed_compl (notMem_compl_iff.mpr (hSU x.2))
    let f : C(X, F) := (g ⊔ 0) ⊓ 1
    refine ⟨f, fun y ↦ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, ?_,
      fun y hyU ↦ ?_⟩
    · change min (max (g x.1) 0) 1 = 0
      rw [hgx, max_self, min_eq_left zero_le_one]
    · change min (max (g y) 0) 1 = 1
      rw [hg_compl y hyU, max_eq_left zero_le_one, min_self]
  choose fx hfx_bnd hfx_x hfx_compl using hcover
  let W : S → Set X := fun x ↦ {y : X | fx x y < 1 / 2}
  have hWo : ∀ x : S, IsOpen (W x) := fun x ↦ isOpen_lt (fx x).continuous continuous_const
  have hW_cov : S ⊆ ⋃ x : S, W x := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by
    change fx ⟨y, hy⟩ y < 1 / 2
    rw [hfx_x ⟨y, hy⟩]
    exact one_half_pos⟩
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover W hWo hW_cov
  let k : S → C(X, F) := fun x ↦ (((2 : F) • fx x - 1) ⊔ 0)
  have hk_eval : ∀ (x : S) (y : X), k x y = max (2 * fx x y - 1) 0 := fun x y ↦ rfl
  have hk_bnd : ∀ x y, 0 ≤ k x y ∧ k x y ≤ 1 := fun x y ↦ by
    rw [hk_eval]
    exact ⟨le_max_right _ _, max_le (by linarith [(hfx_bnd x y).2]) zero_le_one⟩
  let P : C(X, F) := ∏ x ∈ t, k x
  have hP_eval : ∀ (s : Finset S) (y : X), (∏ x ∈ s, k x) y = ∏ x ∈ s, k x y := fun s y ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, _root_.ContinuousMap.mul_apply, ih, Finset.prod_insert has]
  have hP_bnd : ∀ y : X, 0 ≤ P y ∧ P y ≤ 1 := fun y ↦ by
    change 0 ≤ (∏ x ∈ t, k x) y ∧ (∏ x ∈ t, k x) y ≤ 1
    rw [hP_eval t y]
    have hgen : ∀ s : Finset S, 0 ≤ ∏ x ∈ s, k x y ∧ ∏ x ∈ s, k x y ≤ 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [zero_le_one]
      | insert a s has ih =>
        rw [Finset.prod_insert has]
        refine ⟨mul_nonneg (hk_bnd a y).1 ih.1, ?_⟩
        exact (mul_le_mul (hk_bnd a y).2 ih.2 ih.1 zero_le_one).trans_eq (mul_one 1)
    exact hgen t
  refine ⟨P, hP_bnd, fun y hyS ↦ ?_, fun y hyU ↦ ?_⟩
  · obtain ⟨x, hxt, hyW⟩ := Set.mem_iUnion₂.mp (ht hyS)
    have hkx : k x y = 0 := by
      rw [hk_eval]
      exact max_eq_right (by linarith [show fx x y < 1 / 2 from hyW])
    change (∏ z ∈ t, k z) y = 0
    rw [hP_eval t y]
    exact Finset.prod_eq_zero hxt hkx
  · change (∏ z ∈ t, k z) y = 1
    rw [hP_eval t y]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    rw [hk_eval, hfx_compl x y hyU]
    norm_num

variable (F) in
/-- **Acharyya--Chattopadhyay--Ghosh compact-$G_\delta$ separation lemma**: if $F \in \mathcal{F}$,
$X$ is completely $F$-regular, $V \subseteq X$ is a $G_\delta$ set, and $S \subseteq V$ is compact,
then there exists $f \in C(X, F)$ such that $S \subseteq Z(f) \subseteq V$. -/
theorem TopologicalSpace.exists_fZeroSet_subset_of_isCompact_of_isGδ
    [_root_.TopologicalSpace.IsCompletelyFRegular X F] [OrderedField.IsCofinalCauchyComplete F]
    {V S : Set X} (hV : IsGδ V) (hSc : IsCompact S) (hSV : S ⊆ V) :
    ∃ f : C(X, F), S ⊆ f.fZeroSet ∧ f.fZeroSet ⊆ V := by
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hV
  obtain ⟨b, hb_strict, hb_pos, hb_half, hb_small⟩ :=
    Order.exists_strictAnti_half_pos_iff_cof_eq_aleph0.mpr
      (OrderedField.IsCofinalCauchyComplete.cof_eq_aleph0 (F := F))
  have hb_anti : Antitone b := hb_strict.antitone
  let w : ℕ → F := fun n ↦ b n - b (n + 1)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by
    have hb_half_lt : b n / 2 < b n := div_lt_self (hb_pos n) one_lt_two
    exact sub_pos.mpr ((hb_half n).trans_lt hb_half_lt)
  have hsum_w : ∀ m n : ℕ, m ≤ n →
      ∑ i ∈ Finset.Ico m n, w i = b m - b n := fun m n hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      dsimp only [w]
      ring
  choose φ hφ_bnd hφ_S hφ_compl using fun n ↦
    exists_fZeroSet_compact_subset_isOpen (F := F) hSc (hUo n) (hSV.trans (Set.iInter_subset U n))
  let S_part : ℕ → C(X, F) := fun n ↦ ∑ i ∈ Finset.range n, (w i) • φ i
  have hS_cauchy : ∀ m n : ℕ, m ≤ n → ∀ x : X, |S_part n x - S_part m x| ≤ b m :=
    fun m n hmn x ↦ by
      have hdiff : S_part n x - S_part m x = ∑ i ∈ Finset.Ico m n, w i * φ i x := by
        simp only [S_part, _root_.ContinuousMap.coe_sum, Finset.sum_apply,
          _root_.ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_range_add_sum_Ico (fun i ↦ w i * φ i x) hmn, add_sub_cancel_left]
      rw [hdiff]
      have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico m n, w i * φ i x :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (hφ_bnd i x).1
      rw [abs_of_nonneg hnonneg]
      calc ∑ i ∈ Finset.Ico m n, w i * φ i x
          ≤ ∑ i ∈ Finset.Ico m n, w i := Finset.sum_le_sum fun i _ ↦
            mul_le_of_le_one_right (hw_pos i).le (hφ_bnd i x).2
        _ = b m - b n := hsum_w m n hmn
        _ ≤ b m := sub_le_self _ (hb_pos n).le
  obtain ⟨L, hL⟩ := exists_continuous_limit_of_uniform_cauchy hb_anti hb_small hS_cauchy
  refine ⟨L, fun y hyS ↦ ?_, fun y hyL ↦ Set.mem_iInter.mpr fun n ↦ ?_⟩
  · have hS0 : ∀ n, S_part n y = 0 := fun n ↦ by
      simp only [S_part, _root_.ContinuousMap.coe_sum, Finset.sum_apply,
        _root_.ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hφ_S i y hyS, mul_zero]
    have hL0 : L y = 0 := tendsto_nhds_unique (hL y) (by simp [hS0])
    exact _root_.ContinuousMap.mem_fZeroSet_iff.mpr hL0
  · by_contra hyUn
    have hL_ge : w n ≤ L y := by
      refine ge_of_tendsto (hL y) (eventually_atTop.mpr ⟨n + 1, fun m hm ↦ ?_⟩)
      simp only [S_part, _root_.ContinuousMap.coe_sum, Finset.sum_apply,
        _root_.ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc w n = w n * φ n y := by rw [hφ_compl n y hyUn, mul_one]
        _ ≤ ∑ i ∈ Finset.range m, w i * φ i y :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw_pos i).le (hφ_bnd i y).1)
            (Finset.mem_range.mpr hm)
    exact (hw_pos n).ne' (le_antisymm
      (hL_ge.trans_eq (_root_.ContinuousMap.mem_fZeroSet_iff.mp hyL)) (hw_pos n).le)

variable (F) in
/-- Single-point specialization of `exists_fZeroSet_subset_of_isCompact_of_isGδ`: when
$F \in \mathcal{F}$ and $X$ is completely $F$-regular, every point $x \in V$ of a $G_\delta$ set
lies in an $F$-zero set $Z(f) \subseteq V$. -/
theorem TopologicalSpace.exists_fZeroSet_mem_subset_of_isGδ
    [_root_.TopologicalSpace.IsCompletelyFRegular X F] [OrderedField.IsCofinalCauchyComplete F]
    {V : Set X} (hV : IsGδ V) {x : X} (hx : x ∈ V) :
    ∃ f : C(X, F), x ∈ f.fZeroSet ∧ f.fZeroSet ⊆ V := by
  obtain ⟨f, hSf, hfV⟩ :=
    exists_fZeroSet_subset_of_isCompact_of_isGδ F hV isCompact_singleton
      (Set.singleton_subset_iff.mpr hx)
  exact ⟨f, hSf rfl, hfV⟩

end ZeroSetGDeltaAndSeparation

/-! ### 3. $P_F$-spaces and algebraic characterizations -/

section PFSpaces

namespace TopologicalSpace

variable (X F : Type*) [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

/-- A completely $F$-regular space $X$ is a *$P_F$-space* if the ring $C(X, F)$ is von Neumann
regular. -/
class IsPFSpace : Prop extends _root_.TopologicalSpace.IsCompletelyFRegular X F where
  /-- The ring $C(X, F)$ is von Neumann regular. -/
  isVonNeumannRegular_continuousMap : Ring.IsVonNeumannRegular C(X, F)

/-- Equivalence characterization of `PaperLib.TopologicalSpace.IsPFSpace`. -/
@[grind =]
theorem isPFSpace_iff :
    IsPFSpace X F ↔
      _root_.TopologicalSpace.IsCompletelyFRegular X F ∧ Ring.IsVonNeumannRegular C(X, F) :=
  ⟨fun h ↦ ⟨h.toIsCompletelyFRegular, h.isVonNeumannRegular_continuousMap⟩,
    fun ⟨_, h⟩ ↦ ⟨h⟩⟩

end TopologicalSpace

namespace TopologicalSpace

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

/-- In a $P_F$-space, every $F$-zero set $Z(f)$ ($f \in C(X, F)$) is open in $X$. -/
theorem IsPFSpace.isOpen_fZeroSet [IsPFSpace X F] (f : C(X, F)) :
    IsOpen f.fZeroSet := by
  obtain ⟨g, hfgf⟩ :=
    (IsPFSpace.isVonNeumannRegular_continuousMap (X := X) (F := F)).exists_mul_self f
  let e : C(X, F) := f * g
  have he_idemp : ∀ x : X, e x * e x = e x := fun x ↦ by
    have hx := DFunLike.congr_fun hfgf x
    simp only [_root_.ContinuousMap.mul_apply, e] at hx ⊢
    calc (f x * g x) * (f x * g x) = (f x * g x * f x) * g x := by ring
      _ = f x * g x := by rw [hx]
  have hZe : f.fZeroSet = {x : X | e x < (1 / 2 : F)} := by
    ext x; rw [_root_.ContinuousMap.mem_fZeroSet_iff]; change f x = 0 ↔ e x < 1 / 2
    refine ⟨fun hfx ↦ by
        simp only [e, _root_.ContinuousMap.mul_apply, hfx, zero_mul]
        exact one_half_pos,
      fun hlt ↦ ?_⟩
    have hmul : e x * (e x - 1) = 0 := by linear_combination he_idemp x
    rcases mul_eq_zero.mp hmul with he0 | he1
    · have hx := DFunLike.congr_fun hfgf x
      simp only [_root_.ContinuousMap.mul_apply] at hx
      have he0' : f x * g x = 0 := he0
      rw [he0', zero_mul] at hx; exact hx.symm
    · linarith [sub_eq_zero.mp he1, one_half_lt_one (α := F)]
  rw [hZe]; exact isOpen_lt e.continuous continuous_const

variable (X F) in
/-- In a $P_F$-space, every member of $\mathcal{Z}_F(X)$ is open in $X$. -/
theorem IsPFSpace.isOpen_of_mem_fZeroSets [IsPFSpace X F] {Z : Set X}
    (hZ : Z ∈ _root_.TopologicalSpace.fZeroSets X F) :
    IsOpen Z := by
  rcases hZ with ⟨f, rfl⟩; exact IsPFSpace.isOpen_fZeroSet f

variable (X F) in
/-- Five-way characterization of $P_F$-spaces among completely $F$-regular spaces:
(1) `IsPFSpace X F`; (2) `Ring.IsVonNeumannRegular C(X, F)`; (3) every ideal of $C(X, F)$ is a
$z^\circ$-ideal; (4) every proper ideal of $C(X, F)$ is a $z^\circ$-ideal; (5) every $F$-zero set
is open in $X$. -/
theorem isPFSpace_tfae [_root_.TopologicalSpace.IsCompletelyFRegular X F] :
    List.TFAE
      [IsPFSpace X F,
       Ring.IsVonNeumannRegular C(X, F),
       ∀ I : Ideal C(X, F), I.IsZZeroIdeal,
       ∀ I : Ideal C(X, F), I ≠ ⊤ → I.IsZZeroIdeal,
       ∀ f : C(X, F), IsOpen f.fZeroSet] := by
  tfae_have 1 ↔ 2 := by
    rw [isPFSpace_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨‹_›, h⟩⟩
  tfae_have 2 ↔ 3 := Ring.isVonNeumannRegular_iff_forall_isZZeroIdeal C(X, F)
  tfae_have 2 ↔ 4 := Ring.isVonNeumannRegular_iff_forall_ne_top_isZZeroIdeal C(X, F)
  tfae_have 1 → 5 := fun h f ↦ @IsPFSpace.isOpen_fZeroSet X F _ _ _ _ _ _ h f
  tfae_have 5 → 2 := fun hopen ↦ ⟨fun f ↦ by
    classical
    have hcl : IsClopen f.fZeroSet := ⟨f.isClosed_fZeroSet, hopen f⟩
    have hcont : Continuous (fun x : X ↦ if x ∈ f.fZeroSet then (0 : F) else (f x)⁻¹) := by
      refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then f.fZeroSet else f.fZeroSetᶜ)
        (fun x ↦ if hx : x ∈ f.fZeroSet then ⟨true, (hopen f).mem_nhds hx⟩
          else ⟨false, f.isClosed_fZeroSet.isOpen_compl.mem_nhds hx⟩) ?_
      rintro (_ | _)
      · exact (f.continuous.continuousOn.inv₀ fun _ hy ↦ hy).congr fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)
      · exact (continuousOn_const (c := (0 : F))).congr fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)
    refine ⟨⟨_, hcont⟩, _root_.ContinuousMap.ext fun x ↦ ?_⟩
    simp only [_root_.ContinuousMap.mul_apply, _root_.ContinuousMap.coe_mk,
      _root_.ContinuousMap.mem_fZeroSet_iff]
    split_ifs with hfx
    · simp [hfx]
    · rw [mul_inv_cancel₀ hfx, one_mul]⟩
  tfae_finish

variable (X F) in
/-- Every $P_F$-space over a field $F \in \mathcal{F}$ is a topological $P$-space. -/
theorem IsPFSpace.isPSpace_of_isCofinalCauchyComplete [IsPFSpace X F]
    [OrderedField.IsCofinalCauchyComplete F] : _root_.TopologicalSpace.IsPSpace X := by
  rw [_root_.TopologicalSpace.isPSpace_iff_forall_isPPoint]
  intro x
  rw [_root_.TopologicalSpace.isPPoint_iff_forall_isOpen_iInter_mem_nhds]
  intro U hUo
  have hG : IsGδ (⋂ n, U n) := IsGδ.iInter_of_isOpen fun n ↦ (hUo n).1
  obtain ⟨f, hxf, hf_sub⟩ := exists_fZeroSet_mem_subset_of_isGδ F hG
    (Set.mem_iInter.mpr fun n ↦ (hUo n).2)
  exact Filter.mem_of_superset ((IsPFSpace.isOpen_fZeroSet f).mem_nhds hxf) hf_sub

variable (X F) in
/-- For a completely $F$-regular space $X$ and a field $F \in \mathcal{F}$, $X$ is a $P_F$-space
if and only if $X$ is a $P$-space. -/
theorem isPFSpace_iff_isPSpace [_root_.TopologicalSpace.IsCompletelyFRegular X F]
    [OrderedField.IsCofinalCauchyComplete F] :
    IsPFSpace X F ↔ _root_.TopologicalSpace.IsPSpace X := by
  refine ⟨fun h ↦ @IsPFSpace.isPSpace_of_isCofinalCauchyComplete X F _ _ _ _ _ _ h _, fun h ↦ ?_⟩
  have hopen : ∀ f : C(X, F), IsOpen f.fZeroSet := fun f ↦
    _root_.TopologicalSpace.IsPSpace.isOpen_of_isGδ
      (ContinuousMap.isGδ_fZeroSet_of_cof_eq_aleph0
        (OrderedField.IsCofinalCauchyComplete.cof_eq_aleph0 (F := F)) f)
  exact ((isPFSpace_tfae X F).out 5 1).mp hopen

/-- Compatibility witness: for $F = \mathbb{R}$, `IsPFSpace X ℝ` coincides with
`T35Space X ∧ IsPSpace X`. -/
theorem isPFSpace_real_iff :
    IsPFSpace X ℝ ↔ T35Space X ∧ _root_.TopologicalSpace.IsPSpace X := by
  refine ⟨fun h ↦ ⟨_root_.TopologicalSpace.isCompletelyFRegular_real_iff_t35Space.mp
        h.toIsCompletelyFRegular,
      @IsPFSpace.isPSpace_of_isCofinalCauchyComplete X ℝ _ _ _ _ _ _ h _⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  have : _root_.TopologicalSpace.IsCompletelyFRegular X ℝ :=
    _root_.TopologicalSpace.isCompletelyFRegular_real_iff_t35Space.mpr ‹_›
  exact (isPFSpace_iff_isPSpace X ℝ).mpr ‹_›

end TopologicalSpace

namespace ContinuousMap.IsOrderedIntermediateRing

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

variable (X F) in
/-- On a $P_F$-space $X$, an ordered intermediate ring $A(X, F)$ equals $C(X, F)$ if and only if
every ideal of $A(X, F)$ is a $z^\circ$-ideal. -/
theorem eq_top_iff_forall_isZZeroIdeal_of_isPFSpace
    [TopologicalSpace.IsPFSpace X F]
    {A : Subring C(X, F)} [_root_.ContinuousMap.IsOrderedIntermediateRing A] :
    A = ⊤ ↔ ∀ I : Ideal A, I.IsZZeroIdeal := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    let e : (⊤ : Subring C(X, F)) ≃+* C(X, F) := Subring.topEquiv
    have hC : ∀ J : Ideal C(X, F), J.IsZZeroIdeal :=
      ((TopologicalSpace.isPFSpace_tfae X F).out 1 3).mp ‹_›
    intro I
    exact (e.isZZeroIdeal_map_iff).mp (hC _)
  · exact _root_.ContinuousMap.IsOrderedIntermediateRing.eq_top_of_isVonNeumannRegular
      ((Ring.isVonNeumannRegular_iff_forall_isZZeroIdeal A).mpr h)

variable (X F) in
/-- On a $P_F$-space $X$, an ordered intermediate ring $A(X, F)$ equals $C(X, F)$ if and only if
every proper ideal of $A(X, F)$ is a $z^\circ$-ideal. -/
theorem eq_top_iff_forall_ne_top_isZZeroIdeal_of_isPFSpace
    [TopologicalSpace.IsPFSpace X F]
    {A : Subring C(X, F)} [_root_.ContinuousMap.IsOrderedIntermediateRing A] :
    A = ⊤ ↔ ∀ I : Ideal A, I ≠ ⊤ → I.IsZZeroIdeal := by
  refine ⟨fun hTop I _ ↦ (eq_top_iff_forall_isZZeroIdeal_of_isPFSpace X F).mp hTop I, fun h ↦ ?_⟩
  exact _root_.ContinuousMap.IsOrderedIntermediateRing.eq_top_of_isVonNeumannRegular
    ((Ring.isVonNeumannRegular_iff_forall_ne_top_isZZeroIdeal A).mpr h)

end ContinuousMap.IsOrderedIntermediateRing

end PFSpaces

/-! ### 4. Almost $P_F$-spaces and maximal $z^\circ$-ideal characterizations -/

section AlmostPFSpaces

namespace TopologicalSpace

variable (X F : Type*) [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

/-- A completely $F$-regular space $X$ is an *almost $P_F$-space* if every nonempty $F$-zero set
$Z(f)$ ($f \in C(X, F)$) has nonempty interior. -/
class IsAlmostPFSpace : Prop
    extends _root_.TopologicalSpace.IsCompletelyFRegular X F where
  /-- Every nonempty $F$-zero set has nonempty interior. -/
  nonempty_interior_fZeroSet :
    ∀ f : C(X, F), f.fZeroSet.Nonempty → (interior f.fZeroSet).Nonempty

/-- Equivalence characterization of `PaperLib.TopologicalSpace.IsAlmostPFSpace`. -/
@[grind =]
theorem isAlmostPFSpace_iff :
    IsAlmostPFSpace X F ↔
      _root_.TopologicalSpace.IsCompletelyFRegular X F ∧
        ∀ f : C(X, F), f.fZeroSet.Nonempty → (interior f.fZeroSet).Nonempty :=
  ⟨fun h ↦ ⟨h.toIsCompletelyFRegular, h.nonempty_interior_fZeroSet⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

end TopologicalSpace

namespace TopologicalSpace

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

variable (X F) in
/-- Regular-closedness characterization of almost $P_F$-spaces: a completely $F$-regular space $X$
is an almost $P_F$-space if and only if every $F$-zero set satisfies
$Z(f) = \overline{\mathrm{int}_X(Z(f))}$. -/
theorem isAlmostPFSpace_iff_forall_fZeroSet_eq_closure_interior
    [_root_.TopologicalSpace.IsCompletelyFRegular X F] :
    IsAlmostPFSpace X F ↔ ∀ f : C(X, F), f.fZeroSet = closure (interior f.fZeroSet) := by
  refine ⟨fun h f ↦ ?_, fun h ↦ ⟨fun f ⟨x, hfx⟩ ↦ ?_⟩⟩
  · refine Set.Subset.antisymm ?_ (f.isClosed_fZeroSet.closure_subset_iff.mpr interior_subset)
    intro x hfx
    rw [mem_closure_iff]
    intro U hUo hxU
    obtain ⟨g, _, hgx, _, hg_zero⟩ :=
      _root_.ContinuousMap.exists_mem_boundedSubringOf_eq_one_compl_subset F hUo hxU
    let φ : C(X, F) := f ^ 2 + (1 - g) ^ 2
    have hxφ : x ∈ φ.fZeroSet := by
      change (f x) ^ 2 + (1 - g x) ^ 2 = 0
      rw [_root_.ContinuousMap.mem_fZeroSet_iff.mp hfx, hgx]
      simp
    obtain ⟨y, hy⟩ := @IsAlmostPFSpace.nonempty_interior_fZeroSet X F _ _ _ _ _ _ h φ ⟨x, hxφ⟩
    have hyφ : (f y) ^ 2 + (1 - g y) ^ 2 = 0 := interior_subset hy
    have hfy : f y = 0 := by
      have hsq : (f y) ^ 2 ≤ 0 := by linarith [sq_nonneg (1 - g y)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hgy : g y = 1 := by
      have hsq : (1 - g y) ^ 2 ≤ 0 := by linarith [sq_nonneg (f y)]
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))).symm
    have hyU : y ∈ U := by
      by_contra hy_not
      rw [hg_zero y hy_not] at hgy
      exact zero_ne_one hgy
    have hVsub : interior φ.fZeroSet ⊆ f.fZeroSet := fun z hz ↦ by
      have hzφ : (f z) ^ 2 + (1 - g z) ^ 2 = 0 := interior_subset hz
      have hsq : (f z) ^ 2 ≤ 0 := by linarith [sq_nonneg (1 - g z)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hy_int : y ∈ interior f.fZeroSet := by
      rw [← interior_interior (s := φ.fZeroSet)] at hy
      exact interior_mono hVsub hy
    exact ⟨y, hyU, hy_int⟩
  · have hcl : x ∈ closure (interior f.fZeroSet) := (h f) ▸ hfx
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, closure_empty] at hcl
    exact hcl

variable (X F) in
/-- In an almost $P_F$-space, every $F$-zero set equals $\overline{\mathrm{int}_X(Z(f))}$. -/
theorem IsAlmostPFSpace.fZeroSet_eq_closure_interior
    [IsAlmostPFSpace X F] (f : C(X, F)) :
    f.fZeroSet = closure (interior f.fZeroSet) :=
  (isAlmostPFSpace_iff_forall_fZeroSet_eq_closure_interior X F).mp ‹_› f

variable (X F) in
/-- For a field $F \in \mathcal{F}$ and a completely $F$-regular space $X$, $X$ is an almost
$P_F$-space if and only if $X$ is an almost $P$-space. -/
theorem isAlmostPFSpace_iff_isAlmostPSpace [_root_.TopologicalSpace.IsCompletelyFRegular X F]
    [OrderedField.IsCofinalCauchyComplete F] :
    IsAlmostPFSpace X F ↔ _root_.TopologicalSpace.IsAlmostPSpace X := by
  refine ⟨fun h ↦ ⟨fun S hS ⟨x, hx⟩ ↦ ?_⟩, fun h ↦ ⟨fun f hne ↦ ?_⟩⟩
  · obtain ⟨f, hxf, hfS⟩ := exists_fZeroSet_mem_subset_of_isGδ F hS hx
    exact (@IsAlmostPFSpace.nonempty_interior_fZeroSet X F _ _ _ _ _ _ h f ⟨x, hxf⟩).mono
      (interior_mono hfS)
  · exact @ _root_.TopologicalSpace.IsAlmostPSpace.nonempty_interior_of_isGδ X _ h f.fZeroSet
      (ContinuousMap.isGδ_fZeroSet_of_cof_eq_aleph0
        (OrderedField.IsCofinalCauchyComplete.cof_eq_aleph0 (F := F)) f) hne

/-- Compatibility witness: for $F = \mathbb{R}$, `IsAlmostPFSpace X ℝ` coincides with
`T35Space X ∧ IsAlmostPSpace X`. -/
theorem isAlmostPFSpace_real_iff :
    IsAlmostPFSpace X ℝ ↔ T35Space X ∧ _root_.TopologicalSpace.IsAlmostPSpace X := by
  refine ⟨fun h ↦ ⟨_root_.TopologicalSpace.isCompletelyFRegular_real_iff_t35Space.mp
        h.toIsCompletelyFRegular,
      @IsAlmostPFSpace.nonempty_interior_fZeroSet X ℝ _ _ _ _ _ _ h |> fun _ ↦
        (isAlmostPFSpace_iff_isAlmostPSpace X ℝ).mp h⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  have : _root_.TopologicalSpace.IsCompletelyFRegular X ℝ :=
    _root_.TopologicalSpace.isCompletelyFRegular_real_iff_t35Space.mpr ‹_›
  exact (isAlmostPFSpace_iff_isAlmostPSpace X ℝ).mpr ‹_›

end TopologicalSpace

section MaxIdealsAlmostPF

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

/-- Every maximal ideal `M` of $C(X, F)$ is a $z_F$-ideal: if `f ∈ M` and $Z(f) \subseteq Z(g)$,
then `g ∈ M`. -/
theorem ContinuousMap.mem_of_fZeroSet_subset_of_isMaximal {M : Ideal C(X, F)}
    (hM : M.IsMaximal) {f g : C(X, F)} (hf : f ∈ M)
    (hsub : f.fZeroSet ⊆ g.fZeroSet) : g ∈ M := by
  by_contra hg
  have hg_sup : g ∈ M ⊔ Ideal.span {g} :=
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton g))
  have htop : M ⊔ Ideal.span {g} = ⊤ :=
    (Ideal.isMaximal_def.mp hM).2 _ (lt_of_le_of_ne le_sup_left fun h ↦ hg (h ▸ hg_sup))
  have h1 : (1 : C(X, F)) ∈ M ⊔ Ideal.span {g} := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨h, hhM, k, hk, hhk⟩ := h1
  rw [Ideal.mem_span_singleton] at hk
  obtain ⟨a, rfl⟩ := hk
  let u : C(X, F) := f ^ 2 + h ^ 2
  have huM : u ∈ M :=
    M.add_mem (pow_two f ▸ M.mul_mem_left f hf) (pow_two h ▸ M.mul_mem_left h hhM)
  have hu_ne : ∀ x : X, u x ≠ 0 := fun x hx ↦ by
    have hux : (f x) ^ 2 + (h x) ^ 2 = 0 := hx
    have hfx : f x = 0 := by
      have hsq : (f x) ^ 2 ≤ 0 := by linarith [sq_nonneg (h x), hux]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hhx : h x = 0 := by
      have hsq : (h x) ^ 2 ≤ 0 := by linarith [sq_nonneg (f x), hux]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hgx : g x = 0 := hsub hfx
    have h1x : h x + g x * a x = 1 := congrArg (fun φ : C(X, F) ↦ φ x) hhk
    rw [hhx, hgx, zero_mul, add_zero] at h1x
    exact zero_ne_one h1x
  let uInv : C(X, F) := ⟨fun x ↦ (u x)⁻¹, u.continuous.inv₀ hu_ne⟩
  have hmul : uInv * u = 1 := _root_.ContinuousMap.ext fun x ↦ inv_mul_cancel₀ (hu_ne x)
  have h1M : (1 : C(X, F)) ∈ M := hmul ▸ M.mul_mem_left uInv huM
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)

namespace ContinuousMap.IsOrderedIntermediateRing

variable (X F) in
/-- On a completely $F$-regular space $X$, $X$ is an almost $P_F$-space if and only if every fixed
maximal ideal $M_x^A$ ($x \in X$) of an ordered intermediate ring $A(X, F)$ is a $z^\circ$-ideal. -/
theorem isAlmostPFSpace_iff_forall_fixedMaximal_isZZeroIdeal
    [_root_.TopologicalSpace.IsCompletelyFRegular X F] (A : Subring C(X, F))
    [hA : _root_.ContinuousMap.IsOrderedIntermediateRing A] :
    TopologicalSpace.IsAlmostPFSpace X F ↔
      ∀ x : X, (_root_.ContinuousMap.fixedMaximalIdealOf A x).IsZZeroIdeal := by
  constructor
  · intro hAP x
    have : TopologicalSpace.IsAlmostPFSpace X F := hAP
    rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]
    intro f hf g hg
    have hint : interior f.1.fZeroSet ⊆ interior g.1.fZeroSet :=
      (_root_.ContinuousMap.IsOrderedIntermediateRing.mem_minimalPrimeInter_iff X F).mp hg
    have hsub : f.1.fZeroSet ⊆ g.1.fZeroSet := by
      rw [TopologicalSpace.IsAlmostPFSpace.fZeroSet_eq_closure_interior X F f.1,
        TopologicalSpace.IsAlmostPFSpace.fZeroSet_eq_closure_interior X F g.1]
      exact closure_mono hint
    exact hsub hf
  · intro h
    refine ⟨fun f ⟨x, hfx⟩ ↦ ?_⟩
    let fB : C(X, F) :=
      ⟨fun y ↦ f y / (1 + |f y|),
        f.continuous.div (continuous_const.add f.continuous.abs)
          fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f y))).ne'⟩
    have hfB_mem : fB ∈ A := by
      refine hA.boundedSubringOf_le
        (_root_.ContinuousMap.mem_boundedSubringOf_iff.mpr ⟨1, zero_lt_one, fun y ↦ ?_⟩)
      have hpos : (0 : F) < 1 + |f y| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f y))
      rw [_root_.ContinuousMap.coe_mk, abs_div, abs_of_pos hpos, div_le_one hpos]
      exact le_add_of_nonneg_left zero_le_one
    have hfB_zeroSet : fB.fZeroSet = f.fZeroSet := by
      ext y
      simp only [_root_.ContinuousMap.mem_fZeroSet_iff, fB, _root_.ContinuousMap.coe_mk,
        div_eq_zero_iff, (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f y))).ne', or_false]
    let fA : A := ⟨fB, hfB_mem⟩
    have hfA_mem : fA ∈ _root_.ContinuousMap.fixedMaximalIdealOf A x := by
      rw [_root_.ContinuousMap.mem_fixedMaximalIdealOf_iff,
        ← _root_.ContinuousMap.mem_fZeroSet_iff, hfB_zeroSet]
      exact hfx
    have hM_max : (_root_.ContinuousMap.fixedMaximalIdealOf A x).IsMaximal :=
      _root_.ContinuousMap.isMaximal_fixedMaximalIdealOf A x
    obtain ⟨r, hr0, hrf⟩ := (h x).subset_zeroDivisors_of_ne_top hM_max.ne_top hfA_mem
    have hzd : fA ∈ Ring.zeroDivisors A :=
      Ring.mem_zeroDivisors_iff.mpr ⟨r, hr0, mul_comm r fA ▸ hrf⟩
    have hint : (interior fB.fZeroSet).Nonempty :=
      (_root_.ContinuousMap.IsOrderedIntermediateRing.mem_zeroDivisors_iff X F).mp hzd
    rwa [hfB_zeroSet] at hint

end ContinuousMap.IsOrderedIntermediateRing

variable (X F) in
/-- On a completely $F$-regular space $X$, $X$ is an almost $P_F$-space if and only if every
maximal ideal of $C(X, F)$ is a $z^\circ$-ideal. -/
theorem TopologicalSpace.isAlmostPFSpace_iff_forall_isMaximal_isZZeroIdeal
    [_root_.TopologicalSpace.IsCompletelyFRegular X F] :
    TopologicalSpace.IsAlmostPFSpace X F ↔
      ∀ M : Ideal C(X, F), M.IsMaximal → M.IsZZeroIdeal := by
  constructor
  · intro hAP M hM
    have : TopologicalSpace.IsAlmostPFSpace X F := hAP
    rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]
    intro f hf g hg
    have hint : interior f.fZeroSet ⊆ interior g.fZeroSet := by
      have hg' : (⟨g, trivial⟩ : (⊤ : Subring C(X, F))) ∈
          Ideal.minimalPrimeInter (⟨f, trivial⟩ : (⊤ : Subring C(X, F))) := by
        rw [Ideal.mem_minimalPrimeInter_iff_annihilator_le] at hg ⊢
        intro r hrf
        exact Subtype.ext (hg r.1 (congrArg Subtype.val hrf))
      exact (_root_.ContinuousMap.IsOrderedIntermediateRing.mem_minimalPrimeInter_iff X F).mp hg'
    have hZsub : f.fZeroSet ⊆ g.fZeroSet := by
      rw [TopologicalSpace.IsAlmostPFSpace.fZeroSet_eq_closure_interior X F f,
        TopologicalSpace.IsAlmostPFSpace.fZeroSet_eq_closure_interior X F g]
      exact closure_mono hint
    exact ContinuousMap.mem_of_fZeroSet_subset_of_isMaximal hM hf hZsub
  · intro h
    rw [ContinuousMap.IsOrderedIntermediateRing.isAlmostPFSpace_iff_forall_fixedMaximal_isZZeroIdeal
      X F ⊤]
    intro x
    let e : (⊤ : Subring C(X, F)) ≃+* C(X, F) := Subring.topEquiv
    let M : Ideal (⊤ : Subring C(X, F)) := _root_.ContinuousMap.fixedMaximalIdealOf ⊤ x
    have : M.IsMaximal := _root_.ContinuousMap.isMaximal_fixedMaximalIdealOf ⊤ x
    exact e.isZZeroIdeal_map_iff.mp (h _ (Ideal.map_isMaximal_of_equiv e))

namespace ContinuousMap.IsOrderedIntermediateRing

/-- Without any separation hypothesis on $X$, every proper ordered intermediate ring
$A \subsetneq C(X, F)$ possesses a maximal ideal that is not a $z^\circ$-ideal. -/
theorem exists_isMaximal_not_isZZeroIdeal_of_ne_top {A : Subring C(X, F)}
    [_root_.ContinuousMap.IsOrderedIntermediateRing A] (hAne : A ≠ ⊤) :
    ∃ M : Ideal A, M.IsMaximal ∧ ¬ M.IsZZeroIdeal := by
  have hex : ∃ f : C(X, F), f ∉ A := by
    by_contra h
    push Not at h
    exact hAne ((Subring.eq_top_iff' A).mpr h)
  obtain ⟨f, hfA⟩ := hex
  let gC : C(X, F) :=
    ⟨fun x ↦ (1 + |f x|)⁻¹,
      (continuous_const.add f.continuous.abs).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x))).ne'⟩
  let g : A :=
    ⟨gC, _root_.ContinuousMap.IsOrderedIntermediateRing.inv_one_add_abs_mem f⟩
  have hg_not_unit : ¬ IsUnit g := by
    rintro ⟨u, hu⟩
    let h : A := ↑u⁻¹
    have hgh : g * h = 1 := by
      change g * ↑u⁻¹ = 1
      rw [← hu]
      exact Units.mul_inv u
    have hh_eq : ∀ x : X, h.1 x = 1 + |f x| := fun x ↦ by
      have hpos : (0 : F) < 1 + |f x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x))
      have hx : (1 + |f x|)⁻¹ * h.1 x = 1 := congrArg (fun k : A ↦ k.1 x) hgh
      calc h.1 x = (1 + |f x|) * ((1 + |f x|)⁻¹ * h.1 x) :=
            (mul_inv_cancel_left₀ hpos.ne' (h.1 x)).symm
        _ = 1 + |f x| := by rw [hx, mul_one]
    have hf_mem : f ∈ A :=
      _root_.ContinuousMap.IsOrderedIntermediateRing.mem_of_forall_abs_le h.2 fun x ↦ by
        rw [hh_eq x, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x)))]
        exact le_add_of_nonneg_left zero_le_one
    exact hfA hf_mem
  have hspan_ne : Ideal.span {g} ≠ ⊤ := fun htop ↦
    hg_not_unit (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hM_max, hle⟩ := (Ideal.span {g}).exists_le_maximal hspan_ne
  refine ⟨M, hM_max, fun hM_z0 ↦ ?_⟩
  have hgM : g ∈ M := hle (Ideal.subset_span (Set.mem_singleton g))
  obtain ⟨r, hr0, hrg⟩ := hM_z0.subset_zeroDivisors_of_ne_top hM_max.ne_top hgM
  apply hr0
  ext x
  have hx : r.1 x * gC x = 0 := congrArg (fun k : A ↦ k.1 x) hrg
  have hgx_ne : gC x ≠ 0 :=
    inv_ne_zero (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x))).ne'
  exact (mul_eq_zero.mp hx).resolve_right hgx_ne

variable (X F) in
/-- On an almost $P_F$-space $X$, an ordered intermediate ring $A(X, F)$ equals $C(X, F)$ if and
only if every maximal ideal of $A(X, F)$ is a $z^\circ$-ideal. -/
theorem eq_top_iff_forall_isMaximal_isZZeroIdeal
    [TopologicalSpace.IsAlmostPFSpace X F]
    {A : Subring C(X, F)} [_root_.ContinuousMap.IsOrderedIntermediateRing A] :
    A = ⊤ ↔ ∀ M : Ideal A, M.IsMaximal → M.IsZZeroIdeal := by
  refine ⟨?_, fun h ↦ by_contra fun hne ↦ ?_⟩
  · rintro rfl M hM
    let e : (⊤ : Subring C(X, F)) ≃+* C(X, F) := Subring.topEquiv
    have hM' : (M.map (e : (⊤ : Subring C(X, F)) →+* C(X, F))).IsMaximal :=
      Ideal.map_isMaximal_of_equiv e
    have hC : ∀ N : Ideal C(X, F), N.IsMaximal → N.IsZZeroIdeal :=
      (TopologicalSpace.isAlmostPFSpace_iff_forall_isMaximal_isZZeroIdeal X F).mp ‹_›
    exact (e.isZZeroIdeal_map_iff).mp (hC _ hM')
  · obtain ⟨M, hM_max, hM_not⟩ := exists_isMaximal_not_isZZeroIdeal_of_ne_top hne
    exact hM_not (h M hM_max)

end ContinuousMap.IsOrderedIntermediateRing

end MaxIdealsAlmostPF

end AlmostPFSpaces

/-! ### 5. Non-archimedean witness in $\mathcal{F}$: `Lex (HahnSeries ℤ ℚ)` -/

section HahnSeriesWitness

namespace HahnSeries

private lemma lexIntRat_cof_eq_aleph0 :
    _root_.Order.cof (Lex (_root_.HahnSeries ℤ ℚ)) = Cardinal.aleph0 := by
  refine Order.exists_strictMono_cofinal_iff_cof_eq_aleph0.mp ?_
  let u : ℕ → Lex (_root_.HahnSeries ℤ ℚ) :=
    fun n ↦ toLex (_root_.HahnSeries.single (-(n : ℤ)) (1 : ℚ))
  refine ⟨u, fun m n hmn ↦ ?_, fun x ↦ ?_⟩
  · refine (_root_.HahnSeries.lt_iff _ _).mpr ⟨-(n : ℤ), fun j hj ↦ ?_, ?_⟩
    · have hmj : j ≠ -(m : ℤ) := by omega
      have hnj : j ≠ -(n : ℤ) := by omega
      simp [u, hmj, hnj]
    · have hmn' : -(n : ℤ) ≠ -(m : ℤ) := by omega
      simp [u, hmn']
  · rcases le_or_gt x 0 with hx0 | hxpos
    · refine ⟨0, hx0.trans_lt ?_⟩
      rw [← _root_.HahnSeries.leadingCoeff_pos_iff]
      simp [u]
    · have hxne : (ofLex x) ≠ 0 := fun h ↦ hxpos.ne' (by exact h)
      let k := (ofLex x).orderTop.untop (_root_.HahnSeries.orderTop_ne_top.mpr hxne)
      obtain ⟨n, hn⟩ := exists_nat_gt (-k)
      have hkn : -(n : ℤ) < k := by omega
      refine ⟨n, (_root_.HahnSeries.lt_iff _ _).mpr ⟨-(n : ℤ), fun j hj ↦ ?_, ?_⟩⟩
      · have hjk : (j : WithTop ℤ) < (ofLex x).orderTop := by
          rw [← WithTop.coe_untop (ofLex x).orderTop (_root_.HahnSeries.orderTop_ne_top.mpr hxne)]
          exact WithTop.coe_lt_coe.mpr (hj.trans hkn)
        have hjn : j ≠ -(n : ℤ) := hj.ne
        simp [u, hjn, _root_.HahnSeries.coeff_eq_zero_of_lt_orderTop hjk]
      · have hnk : (-(n : ℤ) : WithTop ℤ) < (ofLex x).orderTop := by
          rw [← WithTop.coe_untop (ofLex x).orderTop (_root_.HahnSeries.orderTop_ne_top.mpr hxne)]
          exact WithTop.coe_lt_coe.mpr hkn
        simp [u, _root_.HahnSeries.coeff_eq_zero_of_lt_orderTop hnk]

private lemma lexIntRat_orderTop_abs_lt_of_abs_lt {x : Lex (_root_.HahnSeries ℤ ℚ)} {k : ℤ}
    (hx : |x| < toLex (_root_.HahnSeries.single k (1 : ℚ))) :
    (k : WithTop ℤ) ≤ (ofLex x).orderTop := by
  rcases eq_or_ne x 0 with rfl | hxne
  · simp
  · by_contra hlt
    rw [not_le] at hlt
    have hlt' : (ofLex |x|).orderTop <
        (ofLex (toLex (_root_.HahnSeries.single k (1 : ℚ)))).orderTop := by
      rw [_root_.HahnSeries.orderTop_abs, ofLex_toLex,
        _root_.HahnSeries.orderTop_single (one_ne_zero (α := ℚ))]
      exact hlt
    exact (lt_asymm hx (lt_of_le_of_lt (le_abs_self _)
      (by simpa using _root_.HahnSeries.abs_lt_abs_of_orderTop_ofLex hlt'))).elim

private lemma lexIntRat_order_cauchy_stabilizes {a : ℕ → Lex (_root_.HahnSeries ℤ ℚ)}
    (ha : IsOrderSeqCauchy a) (k : ℤ) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ∀ j : ℤ, j ≤ k → (ofLex (a m)).coeff j = (ofLex (a n)).coeff j := by
  have hpos : (0 : Lex (_root_.HahnSeries ℤ ℚ)) <
      toLex (_root_.HahnSeries.single (k + 1) (1 : ℚ)) := by
    rw [← _root_.HahnSeries.leadingCoeff_pos_iff]; simp
  obtain ⟨N, hN⟩ := ha _ hpos
  refine ⟨N, fun m n hm hn j hj ↦ ?_⟩
  have hord : ((k + 1 : ℤ) : WithTop ℤ) ≤ (ofLex (a m - a n)).orderTop :=
    lexIntRat_orderTop_abs_lt_of_abs_lt (hN m n hm hn)
  have hj_lt : (j : WithTop ℤ) < (ofLex (a m - a n)).orderTop :=
    (WithTop.coe_lt_coe.mpr (by omega : j < k + 1)).trans_le hord
  have hzero : (ofLex (a m - a n)).coeff j = 0 :=
    _root_.HahnSeries.coeff_eq_zero_of_lt_orderTop hj_lt
  change (ofLex (a m) - ofLex (a n)).coeff j = 0 at hzero
  rw [_root_.HahnSeries.coeff_sub, sub_eq_zero] at hzero
  exact hzero

private lemma lexIntRat_isOrderCauchyComplete :
    @IsOrderCauchyComplete (Lex (_root_.HahnSeries ℤ ℚ)) _ _
      (Preorder.topology (Lex (_root_.HahnSeries ℤ ℚ))) := by
  let : TopologicalSpace (Lex (_root_.HahnSeries ℤ ℚ)) :=
    Preorder.topology (Lex (_root_.HahnSeries ℤ ℚ))
  have : OrderTopology (Lex (_root_.HahnSeries ℤ ℚ)) := ⟨rfl⟩
  refine ⟨fun a ha ↦ ?_⟩
  have hstab : ∀ k : ℤ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ∀ j : ℤ, j ≤ k → (ofLex (a m)).coeff j = (ofLex (a n)).coeff j :=
    fun k ↦ lexIntRat_order_cauchy_stabilizes ha k
  choose N_of hN_of using hstab
  let limCoeff : ℤ → ℚ := fun j ↦ (ofLex (a (N_of j))).coeff j
  have hlim_match : ∀ (k : ℤ) (n : ℕ), N_of k ≤ n → ∀ j : ℤ, j ≤ k →
      (ofLex (a n)).coeff j = limCoeff j := fun k n hn j hj ↦ by
    dsimp only [limCoeff]
    let M := max (N_of k) (N_of j)
    have h1 : (ofLex (a n)).coeff j = (ofLex (a M)).coeff j :=
      hN_of k n M hn (le_max_left _ _) j hj
    have h2 : (ofLex (a (N_of j))).coeff j = (ofLex (a M)).coeff j :=
      hN_of j (N_of j) M le_rfl (le_max_right _ _) j le_rfl
    exact h1.trans h2.symm
  have h_pwo : (Function.support limCoeff).IsPWO := by
    rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
    intro seq hseq_anti hseq_mem
    let k₀ : ℤ := seq 0
    have hseq_le : ∀ i : ℕ, seq i ≤ k₀ := fun i ↦ hseq_anti.antitone (Nat.zero_le i)
    have hsub : Set.range seq ⊆ (ofLex (a (N_of k₀))).support := by
      rintro _ ⟨i, rfl⟩
      rw [_root_.HahnSeries.mem_support, hlim_match k₀ (N_of k₀) le_rfl (seq i) (hseq_le i)]
      exact hseq_mem i
    have hwf_range : (Set.range seq).IsWF := (ofLex (a (N_of k₀))).isWF_support.subset hsub
    exact (Set.isWF_iff_no_descending_seq.mp hwf_range) seq hseq_anti Set.mem_range_self
  let L : Lex (_root_.HahnSeries ℤ ℚ) := toLex ⟨limCoeff, h_pwo⟩
  refine ⟨L, tendsto_nhds_iff_abs_lt.mpr fun ε hε ↦ ?_⟩
  have hεne : (ofLex ε) ≠ 0 := fun h ↦ hε.ne' (by exact h)
  let k := (ofLex ε).orderTop.untop (_root_.HahnSeries.orderTop_ne_top.mpr hεne)
  refine eventually_atTop.mpr ⟨N_of k, fun n hn ↦ ?_⟩
  by_cases h_eq : a n = L
  · simpa [h_eq] using hε
  · have hdiff_lt : (k : WithTop ℤ) < (ofLex (a n - L)).orderTop := by
      by_contra hle
      rw [not_lt] at hle
      have hne_diff : ofLex (a n - L) ≠ 0 := fun h ↦ h_eq (sub_eq_zero.mp h)
      let j := (ofLex (a n - L)).orderTop.untop (_root_.HahnSeries.orderTop_ne_top.mpr hne_diff)
      have hj_le : j ≤ k := WithTop.coe_le_coe.mp (by
        rw [WithTop.coe_untop _ (_root_.HahnSeries.orderTop_ne_top.mpr hne_diff)]
        exact hle)
      have hj_ne : (ofLex (a n - L)).coeff j ≠ 0 := _root_.HahnSeries.coeff_orderTop_ne (by
        exact (WithTop.coe_untop _ (_root_.HahnSeries.orderTop_ne_top.mpr hne_diff)).symm)
      have hj_match : (ofLex (a n)).coeff j = limCoeff j := hlim_match k n hn j hj_le
      apply hj_ne
      change (ofLex (a n)).coeff j - limCoeff j = 0
      rw [hj_match, sub_self]
    have hord_ε : (ofLex (a n - L)).orderTop > (ofLex ε).orderTop := by
      rwa [WithTop.coe_untop _ (_root_.HahnSeries.orderTop_ne_top.mpr hεne)] at hdiff_lt
    have habs_lt := _root_.HahnSeries.abs_lt_abs_of_orderTop_ofLex hord_ε
    rwa [abs_of_pos hε] at habs_lt

/-- Non-archimedean witness in the family $\mathcal{F}$: `Lex (HahnSeries ℤ ℚ)` equipped with its
order topology `Preorder.topology` belongs to `PaperLib.OrderedField.IsCofinalCauchyComplete`. -/
theorem lexIntRat_isCofinalCauchyComplete :
    let _ := Preorder.topology (Lex (_root_.HahnSeries ℤ ℚ))
    have _ : OrderTopology (Lex (_root_.HahnSeries ℤ ℚ)) := ⟨rfl⟩
    OrderedField.IsCofinalCauchyComplete (Lex (_root_.HahnSeries ℤ ℚ)) :=
  let : TopologicalSpace (Lex (_root_.HahnSeries ℤ ℚ)) :=
    Preorder.topology (Lex (_root_.HahnSeries ℤ ℚ))
  let : OrderTopology (Lex (_root_.HahnSeries ℤ ℚ)) := ⟨rfl⟩
  let : IsOrderCauchyComplete (Lex (_root_.HahnSeries ℤ ℚ)) := lexIntRat_isOrderCauchyComplete
  ⟨lexIntRat_cof_eq_aleph0⟩

/-- `Lex (HahnSeries ℤ ℚ)` is not Archimedean (no natural multiple of `1` exceeds the Laurent
series $t^{-1}$). -/
theorem lexIntRat_not_archimedean : ¬ Archimedean (Lex (_root_.HahnSeries ℤ ℚ)) := by
  intro harch
  let tInv : Lex (_root_.HahnSeries ℤ ℚ) := toLex (_root_.HahnSeries.single (-1 : ℤ) (1 : ℚ))
  obtain ⟨n, hn⟩ := Archimedean.arch tInv (one_pos (α := Lex (_root_.HahnSeries ℤ ℚ)))
  have hlt : (n • (1 : Lex (_root_.HahnSeries ℤ ℚ))) < tInv := by
    refine (_root_.HahnSeries.lt_iff _ _).mpr ⟨(-1 : ℤ), fun j hj ↦ ?_, ?_⟩
    · have hj1 : j ≠ -1 := hj.ne
      have hj0 : j ≠ 0 := by omega
      have hn_eq : ofLex (n • (1 : Lex (_root_.HahnSeries ℤ ℚ))) =
          _root_.HahnSeries.single (0 : ℤ) (n : ℚ) := by
        rw [nsmul_eq_mul, mul_one, _root_.HahnSeries.single_zero_natCast (Γ := ℤ) (R := ℚ) n]
        rfl
      rw [hn_eq]
      simp [tInv, hj1, hj0]
    · have hn_eq : ofLex (n • (1 : Lex (_root_.HahnSeries ℤ ℚ))) =
          _root_.HahnSeries.single (0 : ℤ) (n : ℚ) := by
        rw [nsmul_eq_mul, mul_one, _root_.HahnSeries.single_zero_natCast (Γ := ℤ) (R := ℚ) n]
        rfl
      rw [hn_eq]
      simp [tInv]
  exact (not_le.mpr hlt) hn

end HahnSeries

end HahnSeriesWitness

end PaperLib
