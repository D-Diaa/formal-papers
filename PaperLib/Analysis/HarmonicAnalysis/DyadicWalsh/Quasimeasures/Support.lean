module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicWalsh.Quasimeasures.Isomorphism

/-!
# Closed Support Localization, $2^w$-Block Vanishing, Restriction, and Closed-Set Splitting

This module develops open vanishing and closed support $\mathrm{supp}\,\tau$ for dyadic
quasimeasures, proves support localization from dyadic-cubic convergence outside a closed set $F$
(yielding that $\emptyset$ is a cubic $U$-set), proves vanishing of $2^w$-multiple rectangular
partial sums $S_{2^w M}(\widehat{\tau})(g)$ outside $\mathrm{supp}\,\tau$, defines cube restrictions
$\tau|_{\widetilde{\Delta}}$, and proves existence, uniqueness, exact support, and restricted
support of the canonical uniform-splitting quasimeasure $\tau_F$ associated to any nonempty closed
subset $F \subseteq G^d$.

## Main declarations

- `PaperLib.MeasureTheory.DyadicQuasimeasure.VanishesOnOpen`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.vanishesOnOpen_sUnion`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.largestVanishingOpen`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.support`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.support_eq_empty_iff`: open vanishing, largest
  vanishing open set $G(\tau)$, closed support $\mathrm{supp}\,\tau$, and zero characterization.
- `PaperLib.MeasureTheory.DyadicQuasimeasure.support_subset_of_tendsto_cubic_two_pow`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.support_subset_of_walshConvergesCubicAt_zero`,
  `PaperLib.MeasureTheory.isWalshCubicUSet_empty`,
  `PaperLib.MeasureTheory.isWalshLambdaUSet_empty`,
  `PaperLib.MeasureTheory.isWalshRectUSet_empty`: support localization from $\lim_{k \to \infty}
  S_{2^k}(g) = 0$ outside $F$, and emptiness $U$-set theorems.
- `DyadicQuasimeasure.walshRectPartialSum_two_pow_mul_eq_zero_of_vanishesOnOpen` (in
  `PaperLib.MeasureTheory`): vanishing of $S_{2^w M}(\widehat{\tau})(g)$ outside
  $\mathrm{supp}\,\tau$ (together with its pointwise neighborhood and $2^k$-cubic corollaries).
- `PaperLib.MeasureTheory.DyadicQuasimeasure.restrictCube`,
  `PaperLib.MeasureTheory.IsClosedSetSplittingQuasimeasure`,
  `PaperLib.MeasureTheory.closedSetSplittingQuasimeasure`,
  `PaperLib.MeasureTheory.existsUnique_closedSetSplittingQuasimeasure`,
  `PaperLib.MeasureTheory.support_restrictCube_closedSetSplittingQuasimeasure`: cube restriction,
  existence and uniqueness of the uniform-splitting quasimeasure $\tau_F$ on any nonempty closed
  $F$, exact support $\mathrm{supp}\,\tau_F = F$, and restricted support
  $\mathrm{supp}(\tau_F|_{\widetilde{\Delta}}) = F \cap \widetilde{\Delta}$.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

namespace DyadicQuasimeasure

/-- Open-set vanishing predicate: `τ` vanishes on every dyadic cube $\Delta \subseteq U$. -/
def VanishesOnOpen {d : ℕ} (τ : DyadicQuasimeasure d) (U : Set (Fin d → DyadicGroup)) : Prop :=
  ∀ Δ, IsDyadicGroupCube d Δ → Δ ⊆ U → τ Δ = 0

lemma vanishesOnOpen_def {d : ℕ} (τ : DyadicQuasimeasure d) (U : Set (Fin d → DyadicGroup)) :
    τ.VanishesOnOpen U = ∀ Δ, IsDyadicGroupCube d Δ → Δ ⊆ U → τ Δ = 0 := by rfl

lemma vanishesOnOpen_iff {d : ℕ} {τ : DyadicQuasimeasure d}
    {U : Set (Fin d → DyadicGroup)} :
    τ.VanishesOnOpen U ↔ ∀ Δ, IsDyadicGroupCube d Δ → Δ ⊆ U → τ Δ = 0 := Iff.rfl

@[grind =] lemma vanishesOnOpen_empty {d : ℕ} (τ : DyadicQuasimeasure d) :
    τ.VanishesOnOpen ∅ :=
  fun _ hΔ hsub ↦ (not_isDyadicGroupCube_empty d (Set.subset_empty_iff.mp hsub ▸ hΔ)).elim

lemma VanishesOnOpen.mono {d : ℕ} {τ : DyadicQuasimeasure d} {U V : Set (Fin d → DyadicGroup)}
    (hUV : U ⊆ V) (hV : τ.VanishesOnOpen V) : τ.VanishesOnOpen U :=
  fun Δ hΔ hsub ↦ hV Δ hΔ (hsub.trans hUV)

/-- **Stability of Quasimeasure Vanishing Under Arbitrary Open Unions**. -/
theorem vanishesOnOpen_sUnion {d : ℕ} (τ : DyadicQuasimeasure d)
    {𝒰 : Set (Set (Fin d → DyadicGroup))} (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hvan : ∀ U ∈ 𝒰, τ.VanishesOnOpen U) :
    τ.VanishesOnOpen (⋃₀ 𝒰) := by
  rintro _ hΔ hsub
  rcases isDyadicGroupCube_iff.mp hΔ with ⟨k, m, hm, rfl⟩
  have hcov : ∀ g : dyadicGroupCube d k m,
      ∃ p : ℕ × Set (Fin d → DyadicGroup),
        p.2 ∈ 𝒰 ∧ dyadicGroupCube d p.1 (dyadicCubeIndex d p.1 g.1) ⊆ p.2 := fun g ↦ by
    obtain ⟨U, hU𝒰, hgU⟩ := Set.mem_sUnion.mp (hsub g.2)
    obtain ⟨r, -, hr⟩ := exists_dyadicGroupCube_subset_of_isOpen (hopen U hU𝒰) hgU 0
    exact ⟨(r, U), hU𝒰, hr⟩
  choose p hp_mem hp_sub using hcov
  obtain ⟨F, hF⟩ := (isCompact_dyadicGroupCube d k m).elim_finite_subcover
    (fun g : dyadicGroupCube d k m ↦ dyadicGroupCube d (p g).1 (dyadicCubeIndex d (p g).1 g.1))
    (fun _ ↦ isOpen_dyadicGroupCube _ _ _)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, self_mem_dyadicGroupCube_dyadicCubeIndex _ _ x⟩)
  let r := max k (F.sup fun g ↦ (p g).1)
  have hkr : k ≤ r := le_max_left _ _
  rw [τ.apply_dyadicGroupCube_eq_sum_of_le hkr hm]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hq
  have hq_lt : ∀ l, q l < 2 ^ r := fun l ↦ Finset.mem_range.mp (hq.1 l)
  obtain ⟨x, hx⟩ := dyadicGroupCube_nonempty d r q
  obtain ⟨g, hgF, hxg⟩ := mem_iUnion₂.mp (hF (hq.2 hx))
  have hsub_pg : dyadicGroupCube d r q ⊆
      dyadicGroupCube d (p g).1 (dyadicCubeIndex d (p g).1 g.1) :=
    (dyadicGroupCube_subset_or_disjoint_of_le
      (le_trans (Finset.le_sup (f := fun g' ↦ (p g').1) hgF) (le_max_right _ _))
      (dyadicCubeIndex_lt d (p g).1 g.1) hq_lt).resolve_right fun hd ↦ hd.le_bot ⟨hx, hxg⟩
  exact hvan (p g).2 (hp_mem g) _ (isDyadicGroupCube_dyadicGroupCube hq_lt)
    (hsub_pg.trans (hp_sub g))

/-- The largest open subset $G(\tau) \subseteq G^d$ on which `τ` vanishes. -/
def largestVanishingOpen {d : ℕ} (τ : DyadicQuasimeasure d) : Set (Fin d → DyadicGroup) :=
  ⋃₀ {U : Set (Fin d → DyadicGroup) | IsOpen U ∧ τ.VanishesOnOpen U}

lemma largestVanishingOpen_def {d : ℕ} (τ : DyadicQuasimeasure d) :
    τ.largestVanishingOpen =
      ⋃₀ {U : Set (Fin d → DyadicGroup) | IsOpen U ∧ τ.VanishesOnOpen U} := by rfl

theorem isOpen_largestVanishingOpen {d : ℕ} (τ : DyadicQuasimeasure d) :
    IsOpen τ.largestVanishingOpen := isOpen_sUnion fun _ h ↦ h.1

theorem vanishesOnOpen_largestVanishingOpen {d : ℕ} (τ : DyadicQuasimeasure d) :
    τ.VanishesOnOpen τ.largestVanishingOpen :=
  τ.vanishesOnOpen_sUnion (fun _ h ↦ h.1) (fun _ h ↦ h.2)

theorem subset_largestVanishingOpen_of_isOpen {d : ℕ} (τ : DyadicQuasimeasure d)
    {U : Set (Fin d → DyadicGroup)} (hU : IsOpen U) (hvan : τ.VanishesOnOpen U) :
    U ⊆ τ.largestVanishingOpen := Set.subset_sUnion_of_mem ⟨hU, hvan⟩

/-- `G(τ)` equals the union of all dyadic cubes $\Delta_0$ on whose dyadic subcubes $\tau$
vanishes. -/
theorem largestVanishingOpen_eq_sUnion_cubes {d : ℕ} (τ : DyadicQuasimeasure d) :
    τ.largestVanishingOpen =
      ⋃₀ {Δ₀ : Set (Fin d → DyadicGroup) | IsDyadicGroupCube d Δ₀ ∧ τ.VanishesOnOpen Δ₀} := by
  refine Subset.antisymm (fun g hg ↦ ?_) (sUnion_subset fun Δ₀ ⟨hΔ₀, hvan⟩ ↦
    τ.subset_largestVanishingOpen_of_isOpen hΔ₀.isOpen hvan)
  obtain ⟨r, -, hr⟩ := exists_dyadicGroupCube_subset_of_isOpen τ.isOpen_largestVanishingOpen hg 0
  exact mem_sUnion.mpr ⟨_, ⟨isDyadicGroupCube_dyadicGroupCube (dyadicCubeIndex_lt d r g),
    τ.vanishesOnOpen_largestVanishingOpen.mono hr⟩, self_mem_dyadicGroupCube_dyadicCubeIndex d r g⟩

/-- The **closed support** $\mathrm{supp}\,\tau := G^d \setminus G(\tau)$ of a dyadic quasimeasure
`τ : DyadicQuasimeasure d`. -/
def support {d : ℕ} (τ : DyadicQuasimeasure d) : Set (Fin d → DyadicGroup) :=
  τ.largestVanishingOpenᶜ

lemma support_def {d : ℕ} (τ : DyadicQuasimeasure d) :
    τ.support = τ.largestVanishingOpenᶜ := by rfl

theorem isClosed_support {d : ℕ} (τ : DyadicQuasimeasure d) : IsClosed τ.support :=
  τ.isOpen_largestVanishingOpen.isClosed_compl

theorem isCompact_support {d : ℕ} (τ : DyadicQuasimeasure d) : IsCompact τ.support :=
  τ.isClosed_support.isCompact

/-- Pointwise neighborhood characterization of `τ.support`: $g \notin \mathrm{supp}\,\tau$ iff
there exists a dyadic cube neighborhood $\Delta \ni g$ on which $\tau$ vanishes. -/
theorem notMem_support_iff {d : ℕ} (τ : DyadicQuasimeasure d) (g : Fin d → DyadicGroup) :
    g ∉ τ.support ↔ ∃ Δ, IsDyadicGroupCube d Δ ∧ g ∈ Δ ∧ τ.VanishesOnOpen Δ := by
  rw [support_def, notMem_compl_iff, largestVanishingOpen_eq_sUnion_cubes, mem_sUnion]
  exact ⟨fun ⟨Δ, ⟨hΔ, hvan⟩, hg⟩ ↦ ⟨Δ, hΔ, hg, hvan⟩,
    fun ⟨Δ, hΔ, hg, hvan⟩ ↦ ⟨Δ, ⟨hΔ, hvan⟩, hg⟩⟩

/-- Pointwise characterization $g \in \mathrm{supp}\,\tau$: every dyadic cube neighborhood
$\Delta_0 \ni g$ contains a dyadic subcube $\Delta \subseteq \Delta_0$ with $\tau(\Delta) \neq 0$.
-/
theorem mem_support_iff {d : ℕ} (τ : DyadicQuasimeasure d) (g : Fin d → DyadicGroup) :
    g ∈ τ.support ↔
      ∀ Δ₀, IsDyadicGroupCube d Δ₀ → g ∈ Δ₀ →
        ∃ Δ, IsDyadicGroupCube d Δ ∧ Δ ⊆ Δ₀ ∧ τ Δ ≠ 0 := by
  rw [← not_iff_not, τ.notMem_support_iff]
  push Not
  rfl

/-- If $A$ is closed and $\tau$ vanishes on $A^c$, then $\mathrm{supp}\,\tau \subseteq A$. -/
theorem support_subset_of_isClosed {d : ℕ} (τ : DyadicQuasimeasure d)
    {A : Set (Fin d → DyadicGroup)} (hA : IsClosed A) (hvan : τ.VanishesOnOpen Aᶜ) :
    τ.support ⊆ A :=
  compl_subset_comm.mp (τ.subset_largestVanishingOpen_of_isOpen hA.isOpen_compl hvan)

/-- **Zero-Characterization of `τ.support`**: `τ.support = ∅ ↔ τ = 0`. -/
@[simp, grind =]
theorem support_eq_empty_iff {d : ℕ} (τ : DyadicQuasimeasure d) :
    τ.support = ∅ ↔ τ = 0 := by
  rw [support_def, compl_empty_iff]
  refine ⟨fun huniv ↦ ext_dyadicGroupCube fun k m hm ↦ ?_, fun h0 ↦ ?_⟩
  · have hvan := τ.vanishesOnOpen_largestVanishingOpen
    rw [huniv] at hvan
    exact hvan _ (isDyadicGroupCube_dyadicGroupCube hm) (subset_univ _)
  · subst h0
    exact Set.eq_univ_of_univ_subset <|
      (0 : DyadicQuasimeasure d).subset_largestVanishingOpen_of_isOpen isOpen_univ fun _ _ _ ↦ rfl

private lemma exists_child_norm_ge {d k : ℕ} (τ : DyadicQuasimeasure d) {m : Fin d → ℕ}
    (hm : ∀ l, m l < 2 ^ k) :
    ∃ σ : Fin d → Fin 2,
      ((2 : ℝ) ^ d)⁻¹ * ‖τ (dyadicGroupCube d k m)‖ ≤
        ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1))‖ := by
  classical
  have hne : (Finset.univ : Finset (Fin d → Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨σ₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Fin d → Fin 2 ↦ ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1))‖) hne
  refine ⟨σ₀, ?_⟩
  have hsum_le : ‖τ (dyadicGroupCube d k m)‖ ≤
      (2 : ℝ) ^ d * ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ₀ l).1))‖ := by
    rw [τ.apply_dyadicGroupCube_eq_sum_succ hm]
    calc ‖∑ σ : Fin d → Fin 2, τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1))‖
      _ ≤ ∑ σ : Fin d → Fin 2, ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : Fin d → Fin 2,
            ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ₀ l).1))‖ :=
          Finset.sum_le_sum fun σ hσ ↦ hmax σ hσ
      _ = (2 : ℝ) ^ d * ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ₀ l).1))‖ := by
          simp [Fintype.card_pi, Fintype.card_fin]
  calc ((2 : ℝ) ^ d)⁻¹ * ‖τ (dyadicGroupCube d k m)‖
    _ ≤ ((2 : ℝ) ^ d)⁻¹ *
          ((2 : ℝ) ^ d * ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ₀ l).1))‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ‖τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ₀ l).1))‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Support Localization from Dyadic Cubic Convergence Outside $F$**: if $F \subseteq G^d$ is
closed and $\lim_{k \to \infty} S_{2^k}(\widehat{\tau})(g) = 0$ for every $g \notin F$, then
$\mathrm{supp}\,\tau \subseteq F$. -/
theorem support_subset_of_tendsto_cubic_two_pow {d : ℕ} (τ : DyadicQuasimeasure d)
    {F : Set (Fin d → DyadicGroup)} (hF : IsClosed F)
    (htend : ∀ g, g ∉ F →
      Tendsto (fun k : ℕ ↦ walshCubicPartialSum d τ.coeff (2 ^ k) g) atTop (𝓝 0)) :
    τ.support ⊆ F := by
  intro x₀ hx₀
  by_contra hxF
  obtain ⟨w, -, hw_sub⟩ := exists_dyadicGroupCube_subset_of_isOpen hF.isOpen_compl hxF 0
  have hΔ₀ : IsDyadicGroupCube d (dyadicGroupCube d w (dyadicCubeIndex d w x₀)) :=
    isDyadicGroupCube_dyadicGroupCube (dyadicCubeIndex_lt d w x₀)
  obtain ⟨Q₀, hQ₀_cube, hQ₀_sub, hQ₀_ne⟩ :=
    (τ.mem_support_iff x₀).mp hx₀ _ hΔ₀ (self_mem_dyadicGroupCube_dyadicCubeIndex d w x₀)
  rcases isDyadicGroupCube_iff.mp hQ₀_cube with ⟨r₀, m₀, hm₀, rfl⟩
  classical
  have hstep_ex : ∀ (j : ℕ) (m : Fin d → ℕ), (∀ l, m l < 2 ^ (r₀ + j)) →
      ∃ m' : Fin d → ℕ, (∀ l, m' l < 2 ^ (r₀ + j + 1)) ∧
        dyadicGroupCube d (r₀ + j + 1) m' ⊆ dyadicGroupCube d (r₀ + j) m ∧
        ((2 : ℝ) ^ d)⁻¹ * ‖τ (dyadicGroupCube d (r₀ + j) m)‖ ≤
          ‖τ (dyadicGroupCube d (r₀ + j + 1) m')‖ := fun j m hm ↦ by
    obtain ⟨σ, hσ⟩ := exists_child_norm_ge τ hm
    refine ⟨fun l ↦ 2 * m l + (σ l).1, fun l ↦ ?_, ?_, hσ⟩
    · have hml := hm l; have hσl := (σ l).2
      change 2 * m l + (σ l).1 < 2 ^ (r₀ + j + 1); rw [pow_succ']; omega
    · simpa [add_assoc] using dyadicGroupCube_subcube_subset (s := 1) hm
        (fun l ↦ by simpa using (σ l).2)
  let seq : ∀ j : ℕ, {m : Fin d → ℕ // ∀ l, m l < 2 ^ (r₀ + j)} :=
    Nat.rec ⟨m₀, hm₀⟩ fun j p ↦
      ⟨(hstep_ex j p.1 p.2).choose, (hstep_ex j p.1 p.2).choose_spec.1⟩
  have hseq_sub : ∀ j,
      dyadicGroupCube d (r₀ + (j + 1)) (seq (j + 1)).1 ⊆
        dyadicGroupCube d (r₀ + j) (seq j).1 := fun j ↦ by
    simpa [seq, add_assoc] using (hstep_ex j (seq j).1 (seq j).2).choose_spec.2.1
  have hseq_norm : ∀ j,
      ((2 : ℝ) ^ (j * d))⁻¹ * ‖τ (dyadicGroupCube d r₀ m₀)‖ ≤
        ‖τ (dyadicGroupCube d (r₀ + j) (seq j).1)‖ := by
    intro j; induction j with
    | zero => simp [seq]
    | succ j ih =>
      have hch : ((2 : ℝ) ^ d)⁻¹ * ‖τ (dyadicGroupCube d (r₀ + j) (seq j).1)‖ ≤
          ‖τ (dyadicGroupCube d (r₀ + (j + 1)) (seq (j + 1)).1)‖ := by
        simpa [seq, add_assoc] using (hstep_ex j (seq j).1 (seq j).2).choose_spec.2.2
      calc ((2 : ℝ) ^ ((j + 1) * d))⁻¹ * ‖τ (dyadicGroupCube d r₀ m₀)‖
        _ = ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ (j * d))⁻¹ * ‖τ (dyadicGroupCube d r₀ m₀)‖) := by
            rw [add_mul, one_mul, pow_add, mul_inv_rev, mul_assoc]
        _ ≤ ((2 : ℝ) ^ d)⁻¹ * ‖τ (dyadicGroupCube d (r₀ + j) (seq j).1)‖ :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ‖τ (dyadicGroupCube d (r₀ + (j + 1)) (seq (j + 1)).1)‖ := hch
  obtain ⟨gstar, hgstar⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j ↦ dyadicGroupCube d (r₀ + j) (seq j).1) hseq_sub
    (fun j ↦ dyadicGroupCube_nonempty d _ _)
    (isCompact_dyadicGroupCube d _ _) (fun j ↦ isClosed_dyadicGroupCube d _ _)
  have hgstar_mem : ∀ j, gstar ∈ dyadicGroupCube d (r₀ + j) (seq j).1 :=
    mem_iInter.mp hgstar
  have hgstar_notF : gstar ∉ F := hw_sub (hQ₀_sub (hgstar_mem 0))
  have hlim0 : Tendsto (fun j : ℕ ↦ ‖walshCubicPartialSum d τ.coeff (2 ^ (r₀ + j)) gstar‖)
      atTop (𝓝 0) := by
    have hcomp := (htend gstar hgstar_notF).norm.comp
      ((tendsto_add_atTop_iff_nat r₀).mpr tendsto_id)
    simpa only [Function.comp_def, norm_zero, add_comm _ r₀, id_eq] using hcomp
  have hlow : ∀ j : ℕ,
      (2 : ℝ) ^ (r₀ * d) * ‖τ (dyadicGroupCube d r₀ m₀)‖ ≤
        ‖walshCubicPartialSum d τ.coeff (2 ^ (r₀ + j)) gstar‖ := fun j ↦ by
    rw [τ.walshCubicPartialSum_coeff_two_pow (seq j).2 (hgstar_mem j),
      norm_mul, norm_pow, Complex.norm_two]
    calc (2 : ℝ) ^ (r₀ * d) * ‖τ (dyadicGroupCube d r₀ m₀)‖
      _ = (2 : ℝ) ^ ((r₀ + j) * d) *
            (((2 : ℝ) ^ (j * d))⁻¹ * ‖τ (dyadicGroupCube d r₀ m₀)‖) := by
          rw [add_mul, pow_add, ← mul_assoc, mul_assoc ((2 : ℝ) ^ (r₀ * d)),
            mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ) ^ ((r₀ + j) * d) * ‖τ (dyadicGroupCube d (r₀ + j) (seq j).1)‖ :=
          mul_le_mul_of_nonneg_left (hseq_norm j) (by positivity)
  have hle0 : (2 : ℝ) ^ (r₀ * d) * ‖τ (dyadicGroupCube d r₀ m₀)‖ ≤ 0 :=
    ge_of_tendsto hlim0 (Eventually.of_forall hlow)
  have hpos : 0 < (2 : ℝ) ^ (r₀ * d) * ‖τ (dyadicGroupCube d r₀ m₀)‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr hQ₀_ne)
  linarith

private lemma tendsto_two_pow_atTop : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (Nat.lt_two_pow_self (n := k)).le) tendsto_id

/-- Support localization under full cubic convergence `WalshConvergesCubicAt d τ.coeff g 0` outside
a closed set $F$. -/
theorem support_subset_of_walshConvergesCubicAt_zero {d : ℕ} (τ : DyadicQuasimeasure d)
    {F : Set (Fin d → DyadicGroup)} (hF : IsClosed F)
    (hcub : ∀ g, g ∉ F → WalshConvergesCubicAt d τ.coeff g 0) :
    τ.support ⊆ F := by
  refine τ.support_subset_of_tendsto_cubic_two_pow hF fun g hg ↦ ?_
  have hc : Tendsto (fun N : ℕ ↦ walshRectPartialSum d τ.coeff (fun _ ↦ N) g) atTop (𝓝 0) :=
    (tendstoCubic_def _ _).mp (hcub g hg)
  simpa only [Function.comp_def, walshCubicPartialSum_def] using hc.comp tendsto_two_pow_atTop

/-- **Vanishing of $2^w$-Multiple Partial Sums Outside $\mathrm{supp}\,\tau$ (Cube Form)**: if `τ`
vanishes on $\Delta(w, m_0)$ ($m_{0,l} < 2^w$), then $S_{2^w M}(\widehat{\tau})(g) = 0$ for all
$g \in \Delta(w, m_0)$ and all $M : \mathrm{Fin}\,d \to \mathbb{N}$. -/
theorem walshRectPartialSum_two_pow_mul_eq_zero_of_vanishesOnOpen {d w : ℕ}
    (τ : DyadicQuasimeasure d) {m₀ : Fin d → ℕ} (hm₀ : ∀ l, m₀ l < 2 ^ w)
    (hvan : τ.VanishesOnOpen (dyadicGroupCube d w m₀))
    {g : Fin d → DyadicGroup} (hg : g ∈ dyadicGroupCube d w m₀) (M : Fin d → ℕ) :
    walshRectPartialSum d τ.coeff (fun l ↦ 2 ^ w * M l) g = 0 := by
  let N : Fin d → ℕ := fun l ↦ 2 ^ w * M l
  let k := max w (walshCoeffRank N)
  have hwk : w ≤ k := le_max_left _ _
  have hN_le : ∀ l, N l ≤ 2 ^ k := fun l ↦
    ((lt_two_pow_walshCoeffRank N l).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right _ _))).le
  rw [(τ.walshRectPartialSum_coeff_eq_dirichlet hN_le g).2.2]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_lt : ∀ l, m l < 2 ^ k := fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm l)
  by_cases hsub0 : dyadicGroupCube d k m ⊆ dyadicGroupCube d w 0
  · rw [hvan _ ((isDyadicGroupCube_dyadicGroupCube hm_lt).image_add_left g)
      (image_add_left_subset_dyadicGroupCube_of_subset_zero hm₀ hg hsub0), zero_mul]
  · have hdisj := (dyadicGroupCube_subset_or_disjoint_of_le hwk
      (fun _ ↦ by positivity : ∀ l : Fin d, (0 : Fin d → ℕ) l < 2 ^ w) hm_lt).resolve_left hsub0
    have hnotMem : dyadicCubeRep d k m ∉ dyadicGroupCube d w 0 :=
      fun h0 ↦ hdisj.le_bot ⟨dyadicCubeRep_mem d k m, h0⟩
    rw [walshDirichlet_eq_zero_of_dvd_of_notMem (fun l ↦ dvd_mul_right (2 ^ w) (M l)) hnotMem,
      mul_zero]

/-- **Vanishing of $2^w$-Multiple Partial Sums Outside $\mathrm{supp}\,\tau$**: for every
$g \notin \mathrm{supp}\,\tau$, there exists $w \in \mathbb{N}$ such that
$S_{2^w M}(\widehat{\tau})(g) = 0$ for every $M : \mathrm{Fin}\,d \to \mathbb{N}$. -/
theorem exists_two_pow_mul_walshRectPartialSum_eq_zero_of_notMem_support {d : ℕ}
    (τ : DyadicQuasimeasure d) {g : Fin d → DyadicGroup} (hg : g ∉ τ.support) :
    ∃ w : ℕ, ∀ M : Fin d → ℕ, walshRectPartialSum d τ.coeff (fun l ↦ 2 ^ w * M l) g = 0 := by
  obtain ⟨_, hcube, hgw, hvan⟩ := (τ.notMem_support_iff g).mp hg
  rcases isDyadicGroupCube_iff.mp hcube with ⟨w, m₀, hm₀, rfl⟩
  exact ⟨w, τ.walshRectPartialSum_two_pow_mul_eq_zero_of_vanishesOnOpen hm₀ hvan hgw⟩

/-- In particular, for every $g \notin \mathrm{supp}\,\tau$, the dyadic cubic partial sums
$S_{2^k}(\widehat{\tau})(g)$ vanish for all sufficiently large $k$. -/
theorem eventually_walshCubicPartialSum_two_pow_eq_zero_of_notMem_support {d : ℕ}
    (τ : DyadicQuasimeasure d) {g : Fin d → DyadicGroup} (hg : g ∉ τ.support) :
    ∃ w : ℕ, ∀ k ≥ w, walshCubicPartialSum d τ.coeff (2 ^ k) g = 0 := by
  obtain ⟨w, hw⟩ := τ.exists_two_pow_mul_walshRectPartialSum_eq_zero_of_notMem_support hg
  refine ⟨w, fun k hk ↦ ?_⟩
  have hpow : (fun _ : Fin d ↦ 2 ^ k) = (fun _ : Fin d ↦ 2 ^ w * 2 ^ (k - w)) :=
    funext fun _ ↦ by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [walshCubicPartialSum_def, hpow]
  exact hw (fun _ ↦ 2 ^ (k - w))

end DyadicQuasimeasure

/-- **Empty Set Uniqueness Theorem**: for $d \ge 1$ (`[NeZero d]`), the empty set
$\emptyset \subseteq G^d$ is a cubic $U$-set (hence also a $\lambda$-restricted $U$-set for
$\lambda \ge 1$ and a Pringsheim rectangular $U$-set). -/
theorem isWalshCubicUSet_empty (d : ℕ) [NeZero d] :
    IsWalshCubicUSet d ∅ ∧ (∀ lam : ℝ, 1 ≤ lam → IsWalshLambdaUSet d lam ∅) ∧
      IsWalshRectUSet d ∅ := by
  have hcub : IsWalshCubicUSet d ∅ := by
    rintro ⟨a, ⟨n₀, hn₀⟩, hconv⟩
    let τ := DyadicQuasimeasure.ofSeries a
    have hcoeff_eq : τ.coeff = a := funext (DyadicQuasimeasure.coeff_ofSeries a)
    have hsub : τ.support ⊆ ∅ :=
      τ.support_subset_of_walshConvergesCubicAt_zero isClosed_empty fun g hg ↦ by
        rw [hcoeff_eq]; exact hconv g hg
    have hτ0 : τ = 0 := (τ.support_eq_empty_iff).mp (Set.subset_empty_iff.mp hsub)
    have ha0 : a n₀ = 0 := by
      rw [← DyadicQuasimeasure.coeff_ofSeries a, show DyadicQuasimeasure.ofSeries a = 0 from hτ0,
        DyadicQuasimeasure.zero_coeff]
    exact hn₀ ha0
  exact ⟨hcub, fun _ hlam ↦ hcub.isWalshLambdaUSet hlam, hcub.isWalshRectUSet⟩

/-- For $d \ge 1$ and $\lambda \ge 1$, the empty set $\emptyset \subseteq G^d$ is a
$\lambda$-restricted $U$-set. -/
theorem isWalshLambdaUSet_empty (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 1 ≤ lam) :
    IsWalshLambdaUSet d lam ∅ :=
  (isWalshCubicUSet_empty d).2.1 lam hlam

/-- For $d \ge 1$, the empty set $\emptyset \subseteq G^d$ is a Pringsheim rectangular $U$-set. -/
theorem isWalshRectUSet_empty (d : ℕ) [NeZero d] :
    IsWalshRectUSet d ∅ :=
  (isWalshCubicUSet_empty d).2.2

namespace DyadicQuasimeasure

private noncomputable def restrictCubeFun {d : ℕ} (τ : DyadicQuasimeasure d)
    (Δ₀ E : Set (Fin d → DyadicGroup)) : ℂ := by
  classical
  exact if E ∈ dyadicCubeSemiring d then τ (Δ₀ ∩ E) else 0

private lemma restrictCube_isDyadicQuasimeasureFn {d : ℕ} (τ : DyadicQuasimeasure d)
    {Δ₀ : Set (Fin d → DyadicGroup)} (hΔ₀ : IsDyadicGroupCube d Δ₀) :
    IsDyadicQuasimeasureFn d (restrictCubeFun τ Δ₀) := by
  classical
  rw [isDyadicQuasimeasure_iff_child_sum]
  refine ⟨by simp [restrictCubeFun], fun E hE ↦ by simp [restrictCubeFun, hE], fun k m hm ↦ ?_⟩
  have hm_mem : dyadicGroupCube d k m ∈ dyadicCubeSemiring d :=
    (isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring
  have hch_mem : ∀ σ : Fin d → Fin 2,
      dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∈ dyadicCubeSemiring d := fun σ ↦
    (isDyadicGroupCube_dyadicGroupCube fun l ↦ by
      have := hm l; have := (σ l).2; rw [pow_succ']; omega).mem_dyadicCubeSemiring
  simp only [restrictCubeFun, hm_mem, hch_mem, ↓reduceIte]
  have hu : Δ₀ ∩ dyadicGroupCube d k m =
      ⋃ σ : Fin d → Fin 2, Δ₀ ∩ dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) := by
    rw [← inter_iUnion, ← dyadicGroupCube_eq_iUnion_succ hm]
  have hsem_in : ∀ σ : Fin d → Fin 2,
      Δ₀ ∩ dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∈ dyadicCubeSemiring d :=
    fun σ ↦ (isSetSemiring_dyadicCubeSemiring d).inter_mem _ hΔ₀.mem_dyadicCubeSemiring _
      (hch_mem σ)
  have hdisj : Pairwise (Disjoint on fun σ : Fin d → Fin 2 ↦
      Δ₀ ∩ dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) :=
    fun σ₁ σ₂ hne ↦ (pairwise_disjoint_dyadicGroupCube_succ hm hne).mono
      inter_subset_right inter_subset_right
  have htop_mem : Δ₀ ∩ dyadicGroupCube d k m ∈ dyadicCubeSemiring d :=
    (isSetSemiring_dyadicCubeSemiring d).inter_mem _ hΔ₀.mem_dyadicCubeSemiring _ hm_mem
  conv_lhs => rw [hu]
  exact τ.map_iUnion hsem_in hdisj (hu ▸ htop_mem)

/-- Restriction $\tau|_{\widetilde{\Delta}} \in \mathcal{Q}(G^d)$ of `τ : DyadicQuasimeasure d` to
a dyadic cube $\widetilde{\Delta}$. -/
noncomputable def restrictCube {d : ℕ} (τ : DyadicQuasimeasure d)
    (Δ₀ : Set (Fin d → DyadicGroup)) (hΔ₀ : IsDyadicGroupCube d Δ₀) : DyadicQuasimeasure d :=
  mkOfFn (restrictCubeFun τ Δ₀) (restrictCube_isDyadicQuasimeasureFn τ hΔ₀)

@[simp, grind =]
theorem restrictCube_apply_of_mem {d : ℕ} (τ : DyadicQuasimeasure d)
    {Δ₀ : Set (Fin d → DyadicGroup)} (hΔ₀ : IsDyadicGroupCube d Δ₀)
    {E : Set (Fin d → DyadicGroup)} (hE : E ∈ dyadicCubeSemiring d) :
    τ.restrictCube Δ₀ hΔ₀ E = τ (Δ₀ ∩ E) := by
  classical
  rw [restrictCube, mkOfFn_apply]
  simp [restrictCubeFun, hE]

theorem isNonneg_restrictCube {d : ℕ} {τ : DyadicQuasimeasure d} (hτ : τ.IsNonneg)
    {Δ₀ : Set (Fin d → DyadicGroup)} (hΔ₀ : IsDyadicGroupCube d Δ₀) :
    (τ.restrictCube Δ₀ hΔ₀).IsNonneg := by
  rw [isNonneg_iff]
  intro E hE
  rw [τ.restrictCube_apply_of_mem hΔ₀ hE]
  exact (isNonneg_iff.mp hτ) _
    ((isSetSemiring_dyadicCubeSemiring d).inter_mem _ hΔ₀.mem_dyadicCubeSemiring _ hE)

end DyadicQuasimeasure

/-- Active rank-$(k+1)$ children $\sigma \in \{0,1\}^d$ of $\Delta(k, m)$ intersecting $F$. -/
noncomputable def activeChildrenFinset (d k : ℕ) (F : Set (Fin d → DyadicGroup))
    (m : Fin d → ℕ) : Finset (Fin d → Fin 2) := by
  classical
  exact Finset.univ.filter fun σ : Fin d → Fin 2 ↦
    (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty

lemma mem_activeChildrenFinset {d k : ℕ} {F : Set (Fin d → DyadicGroup)} {m : Fin d → ℕ}
    {σ : Fin d → Fin 2} :
    σ ∈ activeChildrenFinset d k F m ↔
      (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty := by
  classical simp [activeChildrenFinset]

lemma activeChildrenFinset_nonempty_of_inter_nonempty {d k : ℕ} {F : Set (Fin d → DyadicGroup)}
    {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) (hinter : (dyadicGroupCube d k m ∩ F).Nonempty) :
    (activeChildrenFinset d k F m).Nonempty := by
  obtain ⟨x, hxm, hxF⟩ := hinter
  rw [dyadicGroupCube_eq_iUnion_succ hm, mem_iUnion] at hxm
  obtain ⟨σ, hxσ⟩ := hxm
  exact ⟨σ, mem_activeChildrenFinset.mpr ⟨x, hxσ, hxF⟩⟩

/-- Defining predicate for the **uniform-splitting quasimeasure $\tau_F$** associated to a nonempty
closed subset $F \subseteq G^d$. -/
def IsClosedSetSplittingQuasimeasure (d : ℕ) (F : Set (Fin d → DyadicGroup))
    (τ : DyadicQuasimeasure d) : Prop :=
  τ.IsNonneg ∧
  τ Set.univ = 1 ∧
  (∀ Δ, IsDyadicGroupCube d Δ → (τ Δ = 0 ↔ ¬ (Δ ∩ F).Nonempty)) ∧
  ∀ k m, (∀ l, m l < 2 ^ k) → (dyadicGroupCube d k m ∩ F).Nonempty →
    ∀ σ : Fin d → Fin 2,
      ((dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty →
        τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) =
          τ (dyadicGroupCube d k m) / (activeChildrenFinset d k F m).card) ∧
      (¬ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty →
        τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) = 0)

lemma isClosedSetSplittingQuasimeasure_def (d : ℕ) (F : Set (Fin d → DyadicGroup))
    (τ : DyadicQuasimeasure d) :
    IsClosedSetSplittingQuasimeasure d F τ =
      (τ.IsNonneg ∧ τ Set.univ = 1 ∧
      (∀ Δ, IsDyadicGroupCube d Δ → (τ Δ = 0 ↔ ¬ (Δ ∩ F).Nonempty)) ∧
      ∀ k m, (∀ l, m l < 2 ^ k) → (dyadicGroupCube d k m ∩ F).Nonempty →
        ∀ σ : Fin d → Fin 2,
          ((dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty →
            τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) =
              τ (dyadicGroupCube d k m) / (activeChildrenFinset d k F m).card) ∧
          (¬ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty →
            τ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) = 0)) := by rfl

/-- Recursive real mass assigned to $\Delta(k, m)$ by uniform splitting along a closed set $F$. -/
noncomputable def closedSetSplittingMass (d : ℕ) (F : Set (Fin d → DyadicGroup)) :
    ℕ → (Fin d → ℕ) → ℝ
  | 0, m => by classical exact if (dyadicGroupCube d 0 m ∩ F).Nonempty then 1 else 0
  | k + 1, q => by
    classical
    exact if (dyadicGroupCube d (k + 1) q ∩ F).Nonempty then
      closedSetSplittingMass d F k (fun l ↦ q l / 2) /
        (activeChildrenFinset d k F (fun l ↦ q l / 2)).card
    else 0

private lemma closedSetSplittingMass_nonneg {d : ℕ} (F : Set (Fin d → DyadicGroup)) :
    ∀ k m, 0 ≤ closedSetSplittingMass d F k m
  | 0, _ => by classical dsimp only [closedSetSplittingMass]; split_ifs <;> positivity
  | k + 1, _ => by
    classical dsimp only [closedSetSplittingMass]
    split_ifs
    · exact div_nonneg (closedSetSplittingMass_nonneg F k _) (Nat.cast_nonneg _)
    · exact le_rfl

private lemma closedSetSplittingMass_pos_iff {d : ℕ} (F : Set (Fin d → DyadicGroup)) :
    ∀ k {m : Fin d → ℕ}, (∀ l, m l < 2 ^ k) →
      (0 < closedSetSplittingMass d F k m ↔ (dyadicGroupCube d k m ∩ F).Nonempty)
  | 0, m, _ => by
    classical
    dsimp only [closedSetSplittingMass]
    by_cases h : (dyadicGroupCube d 0 m ∩ F).Nonempty
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]; exact ⟨fun _ ↦ h, fun _ ↦ zero_lt_one⟩
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
      exact ⟨fun h0 ↦ (lt_irrefl 0 h0).elim, fun h' ↦ (h h').elim⟩
  | k + 1, q, hq => by
    classical
    dsimp only [closedSetSplittingMass]
    by_cases h : (dyadicGroupCube d (k + 1) q ∩ F).Nonempty
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
      refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
      let p : Fin d → ℕ := fun l ↦ q l / 2
      let σ : Fin d → Fin 2 := fun l ↦ ⟨q l % 2, Nat.mod_lt _ two_pos⟩
      have hp_lt : ∀ l, p l < 2 ^ k := fun l ↦ by
        have hql := hq l; rw [pow_succ'] at hql; dsimp [p]; omega
      have hq_eq : (fun l ↦ 2 * p l + (σ l).1) = q := funext fun l ↦ Nat.div_add_mod (q l) 2
      have hsub_qp : dyadicGroupCube d (k + 1) q ⊆ dyadicGroupCube d k p := by
        rw [← hq_eq]
        simpa using dyadicGroupCube_subcube_subset (s := 1) hp_lt (fun l ↦ by simpa using (σ l).2)
      obtain ⟨x, hxq, hxF⟩ := h
      have hσ_mem : σ ∈ activeChildrenFinset d k F p := by
        rw [mem_activeChildrenFinset, hq_eq]; exact ⟨x, hxq, hxF⟩
      exact div_pos ((closedSetSplittingMass_pos_iff F k hp_lt).mpr ⟨x, hsub_qp hxq, hxF⟩)
        (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσ_mem⟩))
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
      exact ⟨fun h0 ↦ (lt_irrefl 0 h0).elim, fun h' ↦ (h h').elim⟩

private lemma closedSetSplittingMass_child_sum {d : ℕ} (F : Set (Fin d → DyadicGroup))
    (k : ℕ) (m : Fin d → ℕ) (hm : ∀ l, m l < 2 ^ k) :
    ((closedSetSplittingMass d F k m : ℝ) : ℂ) =
      ∑ σ : Fin d → Fin 2,
        ((closedSetSplittingMass d F (k + 1) (fun l ↦ 2 * m l + (σ l).1) : ℝ) : ℂ) := by
  classical
  rw [← Complex.ofReal_sum]; congr 1
  have hdiv : ∀ σ : Fin d → Fin 2, (fun l ↦ (2 * m l + (σ l).1) / 2) = m := fun σ ↦
    funext fun l ↦ by rw [Nat.mul_add_div two_pos, Nat.div_eq_of_lt (σ l).2, add_zero]
  by_cases hmF : (dyadicGroupCube d k m ∩ F).Nonempty
  · have hact_ne := activeChildrenFinset_nonempty_of_inter_nonempty hm hmF
    simp_rw [fun σ : Fin d → Fin 2 ↦ show closedSetSplittingMass d F (k + 1)
        (fun l ↦ 2 * m l + (σ l).1) =
        if σ ∈ activeChildrenFinset d k F m then
          closedSetSplittingMass d F k m / (activeChildrenFinset d k F m).card else 0 by
      simp only [closedSetSplittingMass, mem_activeChildrenFinset, hdiv σ]]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hact_ne.card_pos.ne')]
  · rw [le_antisymm (le_of_not_gt (mt (closedSetSplittingMass_pos_iff F k hm).mp hmF))
      (closedSetSplittingMass_nonneg F k m)]
    refine (Finset.sum_eq_zero fun σ _ ↦ ?_).symm
    have hnot_child : ¬ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty := by
      rintro ⟨x, hx1, hx2⟩
      have hsub : dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ⊆
          dyadicGroupCube d k m := by
        simpa using dyadicGroupCube_subcube_subset (s := 1) hm (fun l ↦ by simpa using (σ l).2)
      exact hmF ⟨x, hsub hx1, hx2⟩
    simp [closedSetSplittingMass, hnot_child]

/-- Canonical **uniform-splitting quasimeasure** $\tau_F \in \mathcal{Q}(G^d)$ associated to a
subset $F \subseteq G^d$ (`d ≥ 1`). -/
noncomputable def closedSetSplittingQuasimeasure {d : ℕ} [NeZero d]
    (F : Set (Fin d → DyadicGroup)) : DyadicQuasimeasure d :=
  DyadicQuasimeasure.ofCubeValues
    (fun k m ↦ ((closedSetSplittingMass d F k m : ℝ) : ℂ))
    (closedSetSplittingMass_child_sum F)

@[simp, grind =]
theorem closedSetSplittingQuasimeasure_dyadicGroupCube {d : ℕ} [NeZero d]
    (F : Set (Fin d → DyadicGroup)) {k : ℕ} {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    closedSetSplittingQuasimeasure F (dyadicGroupCube d k m) =
      ((closedSetSplittingMass d F k m : ℝ) : ℂ) :=
  DyadicQuasimeasure.ofCubeValues_dyadicGroupCube _ _ hm

theorem isNonneg_closedSetSplittingQuasimeasure {d : ℕ} [NeZero d]
    (F : Set (Fin d → DyadicGroup)) :
    (closedSetSplittingQuasimeasure F).IsNonneg := by
  rw [DyadicQuasimeasure.isNonneg_iff_dyadicGroupCube]
  intro k m hm
  rw [closedSetSplittingQuasimeasure_dyadicGroupCube F hm]
  exact ⟨closedSetSplittingMass_nonneg F k m, rfl⟩

/-- **Existence, Uniqueness, and Exact Support of $\tau_F$**: for every nonempty closed set
$F \subseteq G^d$ ($d \ge 1$), `closedSetSplittingQuasimeasure F` is the unique uniform-splitting
quasimeasure associated to $F$, and its support equals $F$. -/
theorem existsUnique_closedSetSplittingQuasimeasure {d : ℕ} [NeZero d]
    {F : Set (Fin d → DyadicGroup)} (hF_closed : IsClosed F) (hF_ne : F.Nonempty) :
    IsClosedSetSplittingQuasimeasure d F (closedSetSplittingQuasimeasure F) ∧
    (closedSetSplittingQuasimeasure F).support = F ∧
    ∀ τ : DyadicQuasimeasure d, IsClosedSetSplittingQuasimeasure d F τ →
      τ = closedSetSplittingQuasimeasure F := by
  classical
  let τF := closedSetSplittingQuasimeasure F
  have huniv : τF Set.univ = 1 := by
    have huniv_eq : (Set.univ : Set (Fin d → DyadicGroup)) = dyadicGroupCube d 0 0 :=
      (dyadicGroupCube_zero d 0).symm
    have hne0 : (dyadicGroupCube d 0 0 ∩ F).Nonempty := by
      rw [← huniv_eq, univ_inter]; exact hF_ne
    rw [huniv_eq, closedSetSplittingQuasimeasure_dyadicGroupCube F (fun _ ↦ Nat.zero_lt_one)]
    dsimp only [closedSetSplittingMass]
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hne0).elim, Complex.ofReal_one]
  have hzero_iff : ∀ Δ, IsDyadicGroupCube d Δ → (τF Δ = 0 ↔ ¬ (Δ ∩ F).Nonempty) := by
    rintro _ hΔ
    rcases isDyadicGroupCube_iff.mp hΔ with ⟨k, m, hm, rfl⟩
    rw [closedSetSplittingQuasimeasure_dyadicGroupCube F hm, Complex.ofReal_eq_zero]
    have hnn := closedSetSplittingMass_nonneg F k m
    rw [← closedSetSplittingMass_pos_iff F k hm]
    exact ⟨fun h0 hp ↦ hp.ne' h0, fun hnp ↦ le_antisymm (le_of_not_gt hnp) hnn⟩
  have hsplit : ∀ k m, (∀ l, m l < 2 ^ k) → (dyadicGroupCube d k m ∩ F).Nonempty →
      ∀ σ : Fin d → Fin 2,
        ((dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty →
          τF (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) =
            τF (dyadicGroupCube d k m) / (activeChildrenFinset d k F m).card) ∧
        (¬ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1) ∩ F).Nonempty →
          τF (dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) = 0) := fun k m hm _ σ ↦ by
    have hch_lt : ∀ l, 2 * m l + (σ l).1 < 2 ^ (k + 1) := fun l ↦ by
      have := hm l; have := (σ l).2; rw [pow_succ']; omega
    have hdiv : (fun l ↦ (2 * m l + (σ l).1) / 2) = m := funext fun l ↦ by
      rw [Nat.mul_add_div two_pos, Nat.div_eq_of_lt (σ l).2, add_zero]
    refine ⟨fun hne ↦ ?_, fun hnot ↦ ?_⟩
    · rw [closedSetSplittingQuasimeasure_dyadicGroupCube F hch_lt,
        closedSetSplittingQuasimeasure_dyadicGroupCube F hm]
      dsimp only [closedSetSplittingMass]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hne).elim, hdiv, Complex.ofReal_div,
        Complex.ofReal_natCast]
    · rw [closedSetSplittingQuasimeasure_dyadicGroupCube F hch_lt]
      dsimp only [closedSetSplittingMass]
      rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim, Complex.ofReal_zero]
  have hspec : IsClosedSetSplittingQuasimeasure d F τF :=
    ⟨isNonneg_closedSetSplittingQuasimeasure F, huniv, hzero_iff, hsplit⟩
  have hsupp_sub : τF.support ⊆ F :=
    τF.support_subset_of_isClosed hF_closed fun Δ hΔ hsub ↦
      (hzero_iff Δ hΔ).mpr fun ⟨x, hxΔ, hxF⟩ ↦ hsub hxΔ hxF
  have hF_sub_supp : F ⊆ τF.support := fun g hgF ↦ by
    rw [τF.mem_support_iff]
    intro Δ₀ hΔ₀ hgΔ₀
    exact ⟨Δ₀, hΔ₀, subset_rfl, mt (hzero_iff Δ₀ hΔ₀).mp (not_not.mpr ⟨g, hgΔ₀, hgF⟩)⟩
  have huniq : ∀ τ : DyadicQuasimeasure d, IsClosedSetSplittingQuasimeasure d F τ → τ = τF := by
    intro τ hτ
    refine DyadicQuasimeasure.ext_dyadicGroupCube fun k ↦ ?_
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := funext fun l ↦ Nat.lt_one_iff.mp (hm l)
      subst hm0
      rw [dyadicGroupCube_zero, hτ.2.1, huniv]
    | succ k ih =>
      intro q hq
      let p : Fin d → ℕ := fun l ↦ q l / 2
      let σ : Fin d → Fin 2 := fun l ↦ ⟨q l % 2, Nat.mod_lt _ two_pos⟩
      have hp_lt : ∀ l, p l < 2 ^ k := fun l ↦ by
        have hql := hq l; rw [pow_succ'] at hql; dsimp [p]; omega
      have hq_eq : (fun l ↦ 2 * p l + (σ l).1) = q := funext fun l ↦ Nat.div_add_mod (q l) 2
      rw [← hq_eq]
      have hch_lt : ∀ l, 2 * p l + (σ l).1 < 2 ^ (k + 1) := fun l ↦ by
        rw [congr_fun hq_eq l]; exact hq l
      by_cases hpF : (dyadicGroupCube d k p ∩ F).Nonempty
      · by_cases hchF : (dyadicGroupCube d (k + 1) (fun l ↦ 2 * p l + (σ l).1) ∩ F).Nonempty
        · rw [(hτ.2.2.2 k p hp_lt hpF σ).1 hchF, (hsplit k p hp_lt hpF σ).1 hchF, ih p hp_lt]
        · rw [(hτ.2.2.2 k p hp_lt hpF σ).2 hchF, (hsplit k p hp_lt hpF σ).2 hchF]
      · have hnot_ch : ¬ (dyadicGroupCube d (k + 1) (fun l ↦ 2 * p l + (σ l).1) ∩ F).Nonempty := by
          rintro ⟨x, hx1, hx2⟩
          have hsub : dyadicGroupCube d (k + 1) (fun l ↦ 2 * p l + (σ l).1) ⊆
              dyadicGroupCube d k p := by
            simpa using dyadicGroupCube_subcube_subset (s := 1) hp_lt
              (fun l ↦ by simpa using (σ l).2)
          exact hpF ⟨x, hsub hx1, hx2⟩
        rw [(hτ.2.2.1 _ (isDyadicGroupCube_dyadicGroupCube hch_lt)).mpr hnot_ch,
          (hzero_iff _ (isDyadicGroupCube_dyadicGroupCube hch_lt)).mpr hnot_ch]
  exact ⟨hspec, Subset.antisymm hsupp_sub hF_sub_supp, huniq⟩

/-- **Restricted Support of $\tau_F|_{\widetilde{\Delta}}$**: for any nonempty closed set
$F \subseteq G^d$ ($d \ge 1$) and any dyadic cube $\widetilde{\Delta}$, the restriction
$(\tau_F)|_{\widetilde{\Delta}}$ is nonzero iff $(F \cap \widetilde{\Delta}) \neq \emptyset$, and
$\mathrm{supp}(\tau_F|_{\widetilde{\Delta}}) = F \cap \widetilde{\Delta}$ unconditionally. -/
theorem support_restrictCube_closedSetSplittingQuasimeasure {d : ℕ} [NeZero d]
    {F : Set (Fin d → DyadicGroup)} (hF_closed : IsClosed F) (hF_ne : F.Nonempty)
    {Δ₀ : Set (Fin d → DyadicGroup)} (hΔ₀ : IsDyadicGroupCube d Δ₀) :
    let τF := closedSetSplittingQuasimeasure F
    ((τF.restrictCube Δ₀ hΔ₀ ≠ 0 ↔ (F ∩ Δ₀).Nonempty) ∧
      (τF.restrictCube Δ₀ hΔ₀).support = F ∩ Δ₀) := by
  intro τF
  have ⟨hspec, _, _⟩ := existsUnique_closedSetSplittingQuasimeasure hF_closed hF_ne
  have hzero_iff := hspec.2.2.1
  have hne_iff : τF.restrictCube Δ₀ hΔ₀ ≠ 0 ↔ (F ∩ Δ₀).Nonempty := by
    constructor
    · intro hne
      by_contra hemp
      apply hne
      refine DyadicQuasimeasure.ext_dyadicGroupCube fun k m hm ↦ ?_
      rw [τF.restrictCube_apply_of_mem hΔ₀
        (isDyadicGroupCube_dyadicGroupCube hm).mem_dyadicCubeSemiring,
        DyadicQuasimeasure.zero_apply]
      rcases hΔ₀.inter_eq_empty_or_isDyadicGroupCube (isDyadicGroupCube_dyadicGroupCube hm)
        with h0 | hc
      · rw [h0, τF.map_empty]
      · refine (hzero_iff _ hc).mpr fun ⟨x, ⟨hxΔ₀, _⟩, hxF⟩ ↦ hemp ⟨x, hxF, hxΔ₀⟩
    · intro ⟨x, hxF, hxΔ₀⟩ hzero
      have hval0 : τF.restrictCube Δ₀ hΔ₀ Δ₀ = 0 := by rw [hzero]; rfl
      rw [τF.restrictCube_apply_of_mem hΔ₀ hΔ₀.mem_dyadicCubeSemiring, inter_self] at hval0
      exact (hzero_iff Δ₀ hΔ₀).mp hval0 ⟨x, hxΔ₀, hxF⟩
  have hsupp_sub : (τF.restrictCube Δ₀ hΔ₀).support ⊆ F ∩ Δ₀ := by
    refine (τF.restrictCube Δ₀ hΔ₀).support_subset_of_isClosed (hF_closed.inter hΔ₀.isClosed)
      fun Δ hΔ hsub ↦ ?_
    rw [τF.restrictCube_apply_of_mem hΔ₀ hΔ.mem_dyadicCubeSemiring]
    rcases hΔ₀.inter_eq_empty_or_isDyadicGroupCube hΔ with h0 | hc
    · rw [h0, τF.map_empty]
    · refine (hzero_iff _ hc).mpr fun ⟨x, ⟨hxΔ₀, hxΔ⟩, hxF⟩ ↦ hsub hxΔ ⟨hxF, hxΔ₀⟩
  have hsub_supp : F ∩ Δ₀ ⊆ (τF.restrictCube Δ₀ hΔ₀).support := by
    rintro g ⟨hgF, hgΔ₀⟩
    rw [(τF.restrictCube Δ₀ hΔ₀).mem_support_iff]
    intro Q hQ hgQ
    rcases hΔ₀.inter_eq_empty_or_isDyadicGroupCube hQ with h0 | hc
    · exfalso; have : g ∈ (∅ : Set (Fin d → DyadicGroup)) := h0 ▸ ⟨hgΔ₀, hgQ⟩; exact this
    · refine ⟨Δ₀ ∩ Q, hc, inter_subset_right, ?_⟩
      rw [τF.restrictCube_apply_of_mem hΔ₀ hc.mem_dyadicCubeSemiring,
        ← inter_assoc, inter_self]
      exact mt (hzero_iff _ hc).mp (not_not.mpr ⟨g, ⟨hgΔ₀, hgQ⟩, hgF⟩)
  exact ⟨hne_iff, Subset.antisymm hsupp_sub hsub_supp⟩

end PaperLib.MeasureTheory
