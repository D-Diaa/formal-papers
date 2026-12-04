module

public import PaperLib.Dynamics.LatticeDensity.FolnerDensity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Basic

/-!
# Box Windows, Følner Equivalence of Upper Banach Density, and Hyperplane Criteria on `ℤ^D`

Equivalence on $\mathbb{Z}^D$ (`Fin D → ℤ`) between symmetric cube upper Banach density
`Dynamics.upperBanachDensityZN`, arbitrary-box Følner upper Banach density (`Dynamics.boxWindow`),
and the supremum of `Dynamics.upperFolnerDensity` over all discrete Følner sequences, together with
finite subadditivity, affine hyperplane zero-density criteria, and the exact uniform/Banach density
$2^{-D}$ of $(2\mathbb{Z})^D$.

## Main declarations

- `Dynamics.isFolnerSeq_cubeWindow`, `Dynamics.isFolnerSeq_cubeWindow_add`,
  `Dynamics.upperFolnerDensity_cubeWindow_add`.
- `Dynamics.boxWindow`, `Dynamics.isFolnerSeq_box`, `Dynamics.exists_shift_isFolnerSeq_box`.
- `Dynamics.upperFolnerDensity_le_upperBanachDensityZN`,
  `Dynamics.upperFolnerDensity_box_le_upperBanachDensityZN`,
  `Dynamics.upperBanachDensityZN_eq_sSup_folner`,
  `Dynamics.upperBanachDensityZN_eq_sSup_box_nonempty`,
  `Dynamics.upperBanachDensityZN_eq_sSup_box`.
- `Dynamics.HasUniformDensity.upperBanachDensityZN_eq`,
  `Dynamics.hasUniformDensity_zero_iff_upperBanachDensityZN_eq_zero`,
  `Dynamics.hasUniformDensity_one_iff_upperBanachDensityZN_compl_eq_zero`.
- `Dynamics.upperBanachDensityZN_union_le`, `Dynamics.upperBanachDensityZN_hyperplane_eq_zero`,
  `Dynamics.upperBanachDensityZN_ker_dot_eq_zero`, `Dynamics.hasUniformDensity_ker_dot`,
  `Dynamics.hasUniformDensity_compl_ker_dot`, `Dynamics.hasUniformDensity_evenCoordSet`,
  `Dynamics.upperBanachDensityZN_evenCoordSet_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise Topology symmDiff

namespace Dynamics

section BoxAndBanachEquivalence

/-- The symmetric integer cubes `cubeWindow D` form a discrete Følner sequence on `Fin D → ℤ`. -/
theorem isFolnerSeq_cubeWindow (D : ℕ) : IsFolnerSeq (cubeWindow D) := by
  rw [isFolnerSeq_def]
  refine ⟨cubeWindow_nonempty D, fun g ↦ (tendsto_cubeWindow_folner (-g)).congr fun n ↦ ?_⟩
  have himg : (cubeWindow D n).image (· + (-g)) = (cubeWindow D n).image (· - g) := by
    ext x; simp [sub_eq_add_neg]
  rw [himg, symmDiff_comm]

/-- Any shifted cube-window sequence `n ↦ (cubeWindow D n).image (· + a n)` is a discrete Følner
sequence on `Fin D → ℤ`. -/
theorem isFolnerSeq_cubeWindow_add {D : ℕ} (a : ℕ → Fin D → ℤ) :
    IsFolnerSeq (fun n ↦ (cubeWindow D n).image (· + a n)) :=
  (isFolnerSeq_cubeWindow D).image_add a

/-- The upper Følner density along `n ↦ (cubeWindow D n).image (· + a n)` coincides with
`seqUpperDensity E a`. -/
theorem upperFolnerDensity_cubeWindow_add {D : ℕ} (E : Set (Fin D → ℤ)) (a : ℕ → Fin D → ℤ) :
    upperFolnerDensity (fun n ↦ (cubeWindow D n).image (· + a n)) E = seqUpperDensity E a := by
  classical
  rw [upperFolnerDensity_def, seqUpperDensity_def]; congr 1; ext n
  rw [cubeDensity_def, Finset.card_image_of_injective _ (add_left_injective (a n))]; congr 2
  refine Finset.card_bij (fun x _ ↦ x - a n) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
  · intro x hx; rw [Finset.mem_filter, Finset.mem_image] at hx
    rcases hx with ⟨⟨y, hy, rfl⟩, hxE⟩
    exact Finset.mem_filter.mpr ⟨by simpa [add_sub_cancel_right] using hy,
      by simpa [add_sub_cancel_right] using hxE⟩
  · intro z hz; rw [Finset.mem_filter] at hz
    exact ⟨z + a n, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hz.1, rfl⟩, hz.2⟩,
      add_sub_cancel_right z (a n)⟩

/-- Half-open integer box $\prod_{j=0}^{D-1} (M_j, N_j] \cap \mathbb{Z} =
\prod_{j=0}^{D-1} [M_j + 1, N_j]$ in $\mathbb{Z}^D$. -/
def boxWindow {D : ℕ} (M N : Fin D → ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (M j + 1) (N j)

lemma boxWindow_def {D : ℕ} (M N : Fin D → ℤ) :
    boxWindow M N = Fintype.piFinset fun j ↦ Finset.Icc (M j + 1) (N j) := rfl

@[simp, grind =]
lemma mem_boxWindow_iff {D : ℕ} {M N x : Fin D → ℤ} :
    x ∈ boxWindow M N ↔ ∀ j : Fin D, M j + 1 ≤ x j ∧ x j ≤ N j := by
  simp [boxWindow_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- A box window `boxWindow M N` is nonempty if and only if `M j < N j` in every coordinate. -/
theorem boxWindow_nonempty_iff {D : ℕ} (M N : Fin D → ℤ) :
    (boxWindow M N).Nonempty ↔ ∀ j : Fin D, M j < N j :=
  ⟨fun ⟨x, hx⟩ j ↦ by have := (mem_boxWindow_iff.mp hx) j; omega,
    fun h ↦ ⟨fun j ↦ N j, mem_boxWindow_iff.mpr fun j ↦ ⟨by have := h j; omega, le_rfl⟩⟩⟩

/-- Exact cardinality of a box window: `∏ j : Fin D, (N j - M j).toNat`. -/
@[simp, grind =]
theorem card_boxWindow {D : ℕ} (M N : Fin D → ℤ) :
    (boxWindow M N).card = ∏ j : Fin D, (N j - M j).toNat := by
  rw [boxWindow_def, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Int.card_Icc]; congr 1; omega

/-- Strict positivity of `(boxWindow M N).card` when `∀ j, M j < N j`. -/
theorem card_boxWindow_pos {D : ℕ} {M N : Fin D → ℤ} (hMN : ∀ j : Fin D, M j < N j) :
    0 < (boxWindow M N).card := ((boxWindow_nonempty_iff M N).mpr hMN).card_pos

private lemma card_sdiff_Icc_bound (a b k : ℤ) :
    ((Finset.Icc a b).image (· + k) \ Finset.Icc a b).card ≤ k.natAbs := by
  classical
  by_cases hk : 0 ≤ k
  · exact (Finset.card_le_card (s := (Finset.Icc a b).image (· + k) \ Finset.Icc a b)
      (t := Finset.Icc (b + 1) (b + k)) fun y hy ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc] at hy ⊢
        rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩; omega).trans (by rw [Int.card_Icc]; omega)
  · exact (Finset.card_le_card (s := (Finset.Icc a b).image (· + k) \ Finset.Icc a b)
      (t := Finset.Icc (a + k) (a - 1)) fun y hy ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc] at hy ⊢
        rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩; omega).trans (by rw [Int.card_Icc]; omega)

private lemma card_sdiff_boxWindow_image_add_le {D : ℕ} (M N g : Fin D → ℤ) :
    ((boxWindow M N).image (· + g) \ boxWindow M N).card ≤
      ∑ i₀ : Fin D, (g i₀).natAbs * ∏ i ∈ Finset.univ.erase i₀, (N i - M i).toNat := by
  classical
  let slice : Fin D → Finset (Fin D → ℤ) := fun i₀ ↦ Fintype.piFinset fun i : Fin D ↦
    if i = i₀ then (Finset.Icc (M i₀ + 1) (N i₀)).image (· + g i₀) \ Finset.Icc (M i₀ + 1) (N i₀)
    else (Finset.Icc (M i + 1) (N i)).image (· + g i)
  have hsub : (boxWindow M N).image (· + g) \ boxWindow M N ⊆ Finset.univ.biUnion slice := by
    intro y hy; rw [Finset.mem_sdiff, Finset.mem_image] at hy
    rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩; rw [mem_boxWindow_iff] at hx hnot; push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    split_ifs with hi
    · subst hi; rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc]
      exact ⟨⟨x i, Finset.mem_Icc.mpr (hx i), rfl⟩, fun hm ↦ (hi₀ hm.1).not_ge hm.2⟩
    · exact Finset.mem_image.mpr ⟨x i, Finset.mem_Icc.mpr (hx i), rfl⟩
  have hslice : ∀ i₀ : Fin D,
      (slice i₀).card ≤ (g i₀).natAbs * ∏ i ∈ Finset.univ.erase i₀, (N i - M i).toNat := fun i₀ ↦
    by
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      rw [Finset.prod_congr rfl fun i hi ↦ by
        rw [ite_eq_right (Finset.ne_of_mem_erase hi),
          Finset.card_image_of_injective _ (add_left_injective (g i)), Int.card_Icc]]
      refine (Nat.mul_le_mul_right _ (card_sdiff_Icc_bound (M i₀ + 1) (N i₀) (g i₀))).trans_eq ?_
      congr 2; ext i; congr 1; omega
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i₀ _ ↦ hslice i₀))

/-- Quantitative Følner bound for arbitrary integer boxes `boxWindow M N`. -/
theorem card_symmDiff_boxWindow_add_le {D : ℕ} (M N g : Fin D → ℤ) :
    (((boxWindow M N).image (· + g)) ∆ boxWindow M N).card ≤
      2 * ∑ i₀ : Fin D, (g i₀).natAbs * ∏ i ∈ Finset.univ.erase i₀, (N i - M i).toNat := by
  classical
  have hcard_right : (boxWindow M N \ (boxWindow M N).image (· + g)).card =
      ((boxWindow M N).image (· + (-g)) \ boxWindow M N).card := by
    refine Finset.card_bij (fun x _ ↦ x + (-g)) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro x hx; rw [Finset.mem_sdiff, Finset.mem_image] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, fun hm ↦ hx.2 ⟨x + (-g), hm, by abel⟩⟩
    · intro y hy; rw [Finset.mem_sdiff, Finset.mem_image] at hy
      rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hm ↦ ?_⟩, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨z, hz, hzg⟩
      exact hnot ((show x + (-g) = z by rw [← hzg]; abel) ▸ hz)
  have h1 := card_sdiff_boxWindow_image_add_le M N g
  have h2 := card_sdiff_boxWindow_image_add_le M N (-g)
  rw [show ∑ i₀ : Fin D, ((-g) i₀).natAbs * ∏ i ∈ Finset.univ.erase i₀, (N i - M i).toNat =
      ∑ i₀ : Fin D, (g i₀).natAbs * ∏ i ∈ Finset.univ.erase i₀, (N i - M i).toNat from
    Finset.sum_congr rfl fun _ _ ↦ by simp] at h2
  calc (((boxWindow M N).image (· + g)) ∆ boxWindow M N).card
      ≤ ((boxWindow M N).image (· + g) \ boxWindow M N).card +
          (boxWindow M N \ (boxWindow M N).image (· + g)).card := Finset.card_union_le _ _
    _ ≤ 2 * ∑ i₀ : Fin D, (g i₀).natAbs * ∏ i ∈ Finset.univ.erase i₀, (N i - M i).toNat := by
        rw [hcard_right]; linarith

/-- Whenever `∀ j, Tendsto (fun k ↦ N k j - M k j) atTop atTop`, the box windows
`boxWindow (M k) (N k)` are eventually nonempty. -/
theorem eventually_nonempty_boxWindow {D : ℕ} {M N : ℕ → Fin D → ℤ}
    (htend : ∀ j : Fin D, Tendsto (fun k ↦ N k j - M k j) atTop atTop) :
    ∀ᶠ k in atTop, (boxWindow (M k) (N k)).Nonempty :=
  (((eventually_all_finset Finset.univ).mpr fun j _ ↦ by
    filter_upwards [(htend j).eventually_ge_atTop 1] with k hk; omega).mono
    fun k hk j ↦ hk j (Finset.mem_univ j)).mono fun k hk ↦
      (boxWindow_nonempty_iff (M k) (N k)).mpr hk

/-- Asymptotic Følner decay for arbitrary boxes `boxWindow (M k) (N k)` whose side lengths tend to
infinity. -/
theorem tendsto_symmDiff_boxWindow {D : ℕ} {M N : ℕ → Fin D → ℤ}
    (htend : ∀ j : Fin D, Tendsto (fun k ↦ N k j - M k j) atTop atTop) (g : Fin D → ℤ) :
    Tendsto (fun k ↦ (((boxWindow (M k) (N k) ∆
        (boxWindow (M k) (N k)).image (· - g)).card : ℝ) / ((boxWindow (M k) (N k)).card : ℝ)))
      atTop (𝓝 0) := by
  have hall_pos : ∀ᶠ k in atTop, ∀ j : Fin D, M k j < N k j :=
    ((eventually_all_finset Finset.univ).mpr fun j _ ↦ by
      filter_upwards [(htend j).eventually_ge_atTop 1] with k hk; omega).mono
      fun k hk j ↦ hk j (Finset.mem_univ j)
  have hsum_lim : Tendsto (fun k ↦
      2 * ∑ i₀ : Fin D, ((g i₀).natAbs : ℝ) / ((N k i₀ - M k i₀).toNat : ℝ)) atTop (𝓝 0) := by
    have hterm : ∀ i₀ : Fin D,
        Tendsto (fun k ↦ ((g i₀).natAbs : ℝ) / ((N k i₀ - M k i₀).toNat : ℝ)) atTop (𝓝 0) :=
      fun i₀ ↦ tendsto_const_nhds.div_atTop (tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨m, hm⟩ := exists_nat_gt b
        obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp (htend i₀) (m : ℤ)
        exact ⟨K, fun k hk ↦ hm.le.trans (Nat.cast_le.mpr (by have := hK k hk; omega))⟩)
    have hsum : Tendsto (fun k ↦
        ∑ i₀ : Fin D, ((g i₀).natAbs : ℝ) / ((N k i₀ - M k i₀).toNat : ℝ))
        atTop (𝓝 (∑ _i₀ : Fin D, (0 : ℝ))) := by
      clear hall_pos; induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
      | empty => simp
      | insert i s his ih => simp only [Finset.sum_insert his]; exact (hterm i).add ih
    simpa using tendsto_const_nhds.mul hsum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum_lim
  filter_upwards [hall_pos] with k hk
  have himg : (boxWindow (M k) (N k)).image (· - g) =
      (boxWindow (M k) (N k)).image (· + (-g)) := by ext x; simp [sub_eq_add_neg]
  rw [himg, symmDiff_comm]
  have hcard_pos : (0 : ℝ) < ((boxWindow (M k) (N k)).card : ℝ) :=
    Nat.cast_pos.mpr (card_boxWindow_pos hk)
  have hle_nat : ((boxWindow (M k) (N k)).image (· + (-g)) ∆ boxWindow (M k) (N k)).card ≤
      2 * ∑ i₀ : Fin D, (g i₀).natAbs * ∏ i ∈ Finset.univ.erase i₀, (N k i - M k i).toNat :=
    (card_symmDiff_boxWindow_add_le (M k) (N k) (-g)).trans_eq (by simp)
  have hle_real : (((boxWindow (M k) (N k)).image (· + (-g)) ∆
      boxWindow (M k) (N k)).card : ℝ) ≤ 2 * ∑ i₀ : Fin D, ((g i₀).natAbs : ℝ) *
        ∏ i ∈ Finset.univ.erase i₀, ((N k i - M k i).toNat : ℝ) := by exact_mod_cast hle_nat
  refine (div_le_div_of_nonneg_right hle_real hcard_pos.le).trans_eq ?_
  rw [mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [card_boxWindow]
  have hprod_split : (∏ j : Fin D, (N k j - M k j).toNat) =
      (N k i₀ - M k i₀).toNat * ∏ i ∈ Finset.univ.erase i₀, (N k i - M k i).toNat :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (N k j - M k j).toNat)
      (Finset.mem_univ i₀)).symm
  have hprod_pos : (0 : ℝ) < ∏ i ∈ Finset.univ.erase i₀, ((N k i - M k i).toNat : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by have := hk i; omega)
  push_cast [hprod_split]; rw [mul_div_mul_right _ _ hprod_pos.ne']

/-- An arbitrary sequence of nonempty integer boxes `boxWindow (M k) (N k)` with `M k j < N k j`
and side lengths $N_{k,j} - M_{k,j} \to \infty$ is a discrete Følner sequence on `Fin D → ℤ`. -/
theorem isFolnerSeq_box {D : ℕ} {M N : ℕ → Fin D → ℤ}
    (hMN : ∀ k : ℕ, ∀ j : Fin D, M k j < N k j)
    (htend : ∀ j : Fin D, Tendsto (fun k ↦ N k j - M k j) atTop atTop) :
    IsFolnerSeq (fun k ↦ boxWindow (M k) (N k)) := by
  rw [isFolnerSeq_def]
  exact ⟨fun k ↦ (boxWindow_nonempty_iff (M k) (N k)).mpr (hMN k), tendsto_symmDiff_boxWindow htend⟩

/-- Without assuming `M k j < N k j` for initial indices, some shifted tail
`k ↦ boxWindow (M (k + K)) (N (k + K))` is a discrete Følner sequence. -/
theorem exists_shift_isFolnerSeq_box {D : ℕ} {M N : ℕ → Fin D → ℤ}
    (htend : ∀ j : Fin D, Tendsto (fun k ↦ N k j - M k j) atTop atTop) :
    ∃ K : ℕ, IsFolnerSeq (fun k ↦ boxWindow (M (k + K)) (N (k + K))) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_nonempty_boxWindow htend)
  refine ⟨K, ?_⟩; rw [isFolnerSeq_def]
  exact ⟨fun k ↦ hK (k + K) (Nat.le_add_left K k),
    fun g ↦ (tendsto_symmDiff_boxWindow htend g).comp (tendsto_add_atTop_nat K)⟩

private lemma exists_cubeDensity_max (D : ℕ) (E : Set (Fin D → ℤ)) (n : ℕ) :
    ∃ a : Fin D → ℤ, ∀ b : Fin D → ℤ, cubeDensity E n b ≤ cubeDensity E n a := by
  classical
  let s : Set ℕ := Set.range fun a : Fin D → ℤ ↦ ((cubeWindow D n).filter (fun x ↦ x + a ∈ E)).card
  have hne : s.Nonempty := ⟨_, 0, rfl⟩
  have hbdd : BddAbove s :=
    ⟨(cubeWindow D n).card, by rintro _ ⟨a, rfl⟩; exact Finset.card_filter_le _ _⟩
  obtain ⟨a, ha⟩ := Nat.sSup_mem hne hbdd
  refine ⟨a, fun b ↦ ?_⟩; rw [cubeDensity_def, cubeDensity_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (le_csSup hbdd ⟨b, rfl⟩).trans_eq ha.symm)
    (card_cubeWindow_pos_real D n).le

/-- **Følner upper bound by upper Banach density**: for every discrete Følner sequence `Φ` on
`Fin D → ℤ` and every subset `E ⊆ Fin D → ℤ`,
`upperFolnerDensity Φ E ≤ upperBanachDensityZN E`. -/
theorem upperFolnerDensity_le_upperBanachDensityZN {D : ℕ}
    {Φ : ℕ → Finset (Fin D → ℤ)} (hΦ : IsFolnerSeq Φ) (E : Set (Fin D → ℤ)) :
    upperFolnerDensity Φ E ≤ upperBanachDensityZN E := by
  classical
  choose a ha_max using fun n : ℕ ↦ exists_cubeDensity_max D E n
  have hstep : ∀ n : ℕ, upperFolnerDensity Φ E ≤ cubeDensity E n (a n) := fun n ↦ by
    let F : Finset (Fin D → ℤ) := cubeWindow D n
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := card_cubeWindow_pos_real D n
    let Ω : ℕ → Finset (Fin D → ℤ) := fun k ↦ (Φ k).biUnion fun x ↦ F.image (x + ·)
    have hratio_le : ∀ k : ℕ, (((Φ k).filter (· ∈ E)).card : ℝ) / ((Φ k).card : ℝ) ≤
        (((Ω k).card : ℝ) / ((Φ k).card : ℝ)) * cubeDensity E n (a n) := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((Φ k).card : ℝ) := Nat.cast_pos.mpr (hΦ.card_pos k)
      have hcard_le_nat : ((Φ k).filter (· ∈ E)).card * F.card ≤
          ∑ c ∈ Ω k, (F.filter (fun z ↦ z + c ∈ E)).card := by
        rw [← Finset.card_product, ← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1 + p.2, -p.2⟩) (fun p hp ↦ ?_) ?_
        · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
          refine ⟨Finset.mem_biUnion.mpr ⟨p.1, hp.1.1, Finset.mem_image.mpr ⟨p.2, hp.2, rfl⟩⟩,
            neg_mem_cubeWindow hp.2, ?_⟩
          have hadd : -p.2 + (p.1 + p.2) = p.1 := by abel
          rw [hadd]; exact hp.1.2
        · rintro ⟨x₁, b₁⟩ _ ⟨x₂, b₂⟩ _ heq
          have hb : b₁ = b₂ := neg_inj.mp (by simpa using congrArg Sigma.snd heq)
          have hfst : x₁ + b₁ = x₂ + b₂ := by simpa using congrArg Sigma.fst heq
          exact Prod.ext (add_right_cancel (hfst.trans (by rw [hb]))) hb
      have hsum_le : ∑ c ∈ Ω k, (F.filter (fun z ↦ z + c ∈ E)).card ≤
          (Ω k).card * (F.filter (fun z ↦ z + a n ∈ E)).card := by
        calc ∑ c ∈ Ω k, (F.filter (fun z ↦ z + c ∈ E)).card
            ≤ ∑ _c ∈ Ω k, (F.filter (fun z ↦ z + a n ∈ E)).card :=
              Finset.sum_le_sum fun c _ ↦ by
                have hc := ha_max n c; rw [cubeDensity_def, cubeDensity_def] at hc
                exact_mod_cast (div_le_div_iff_of_pos_right hF_pos).mp hc
          _ = (Ω k).card * (F.filter (fun z ↦ z + a n ∈ E)).card := by
              rw [Finset.sum_const, smul_eq_mul]
      have hcast : (((Φ k).filter (· ∈ E)).card : ℝ) * (F.card : ℝ) ≤
          ((Ω k).card : ℝ) * ((F.filter (fun z ↦ z + a n ∈ E)).card : ℝ) := by
        exact_mod_cast hcard_le_nat.trans hsum_le
      rw [cubeDensity_def]
      calc (((Φ k).filter (· ∈ E)).card : ℝ) / ((Φ k).card : ℝ)
          = ((((Φ k).filter (· ∈ E)).card : ℝ) * (F.card : ℝ)) /
              (((Φ k).card : ℝ) * (F.card : ℝ)) := by field_simp [hk_pos.ne', hF_pos.ne']
        _ ≤ (((Ω k).card : ℝ) * ((F.filter (fun z ↦ z + a n ∈ E)).card : ℝ)) /
              (((Φ k).card : ℝ) * (F.card : ℝ)) := div_le_div_of_nonneg_right hcast (by positivity)
        _ = (((Ω k).card : ℝ) / ((Φ k).card : ℝ)) *
              (((F.filter (fun z ↦ z + a n ∈ E)).card : ℝ) / (F.card : ℝ)) := by ring
    have hΩ_bound : ∀ k : ℕ, ((Ω k).card : ℝ) / ((Φ k).card : ℝ) ≤
        1 + ∑ b ∈ F, (((Φ k ∆ (Φ k).image (· + b)).card : ℝ) / ((Φ k).card : ℝ)) := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((Φ k).card : ℝ) := Nat.cast_pos.mpr (hΦ.card_pos k)
      have hsub_sdiff : Ω k \ Φ k ⊆ F.biUnion fun b ↦ (Φ k).image (· + b) \ Φ k := by
        intro y hy; rw [Finset.mem_sdiff, Finset.mem_biUnion] at hy
        obtain ⟨⟨x, hx, hy_img⟩, hynot⟩ := hy; obtain ⟨b, hbF, rfl⟩ := Finset.mem_image.mp hy_img
        exact Finset.mem_biUnion.mpr ⟨b, hbF,
          Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hynot⟩⟩
      have hcard_Ω : (Ω k).card ≤ (Φ k).card + ∑ b ∈ F, ((Φ k ∆ (Φ k).image (· + b)).card) := by
        have hcov : Ω k ⊆ Φ k ∪ (Ω k \ Φ k) := fun y hy ↦ by
          by_cases hyΦ : y ∈ Φ k <;> simp [hy, hyΦ]
        calc (Ω k).card ≤ (Φ k).card + (Ω k \ Φ k).card :=
              (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          _ ≤ (Φ k).card + (F.biUnion fun b ↦ (Φ k).image (· + b) \ Φ k).card :=
              Nat.add_le_add_left (Finset.card_le_card hsub_sdiff) _
          _ ≤ (Φ k).card + ∑ b ∈ F, ((Φ k).image (· + b) \ Φ k).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ (Φ k).card + ∑ b ∈ F, ((Φ k ∆ (Φ k).image (· + b)).card) :=
              Nat.add_le_add_left (Finset.sum_le_sum fun b _ ↦ Finset.card_le_card fun z hz ↦
                Finset.mem_symmDiff.mpr (Or.inr ⟨(Finset.mem_sdiff.mp hz).1,
                  (Finset.mem_sdiff.mp hz).2⟩)) _
      have hcard_ΩR : ((Ω k).card : ℝ) ≤
          ((Φ k).card : ℝ) + ∑ b ∈ F, ((Φ k ∆ (Φ k).image (· + b)).card : ℝ) := by
        exact_mod_cast hcard_Ω
      calc ((Ω k).card : ℝ) / ((Φ k).card : ℝ)
          ≤ (((Φ k).card : ℝ) + ∑ b ∈ F, ((Φ k ∆ (Φ k).image (· + b)).card : ℝ)) /
              ((Φ k).card : ℝ) := div_le_div_of_nonneg_right hcard_ΩR hk_pos.le
        _ = 1 + ∑ b ∈ F, (((Φ k ∆ (Φ k).image (· + b)).card : ℝ) / ((Φ k).card : ℝ)) := by
            rw [add_div, div_self hk_pos.ne', Finset.sum_div]
    have hsum_lim : Tendsto (fun k ↦
        ∑ b ∈ F, (((Φ k ∆ (Φ k).image (· + b)).card : ℝ) / ((Φ k).card : ℝ))) atTop (𝓝 0) := by
      have h0 : ∑ _b ∈ F, (0 : ℝ) = 0 := by simp
      rw [← h0]; clear hratio_le hΩ_bound
      induction F using Finset.induction_on with
      | empty => simp
      | insert b s hbs ih =>
        simp only [Finset.sum_insert hbs]; exact (hΦ.tendsto_symmDiff_add b).add ih
    have hlim_rhs : Tendsto (fun k ↦
        (1 + ∑ b ∈ F, (((Φ k ∆ (Φ k).image (· + b)).card : ℝ) / ((Φ k).card : ℝ))) *
          cubeDensity E n (a n)) atTop (𝓝 (cubeDensity E n (a n))) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hsum_lim).mul_const
        (cubeDensity E n (a n))
    rw [upperFolnerDensity_def]
    calc Filter.limsup (fun k ↦ (((Φ k).filter (· ∈ E)).card : ℝ) / ((Φ k).card : ℝ)) atTop
        ≤ Filter.limsup (fun k ↦
            (1 + ∑ b ∈ F, (((Φ k ∆ (Φ k).image (· + b)).card : ℝ) / ((Φ k).card : ℝ))) *
              cubeDensity E n (a n)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun k ↦ (hratio_le k).trans
            (mul_le_mul_of_nonneg_right (hΩ_bound k) (cubeDensity_nonneg E n (a n))))
            (isCoboundedUnder_le_of_le atTop fun _ ↦ by positivity) hlim_rhs.isBoundedUnder_le
      _ = cubeDensity E n (a n) := hlim_rhs.limsup_eq
  have hconst : Filter.limsup (fun _ : ℕ ↦ upperFolnerDensity Φ E) atTop =
      upperFolnerDensity Φ E := limsup_const _
  calc upperFolnerDensity Φ E
      ≤ Filter.limsup (fun n ↦ cubeDensity E n (a n)) atTop := by
        rw [← hconst]; exact limsup_le_limsup (Eventually.of_forall hstep)
          (isCoboundedUnder_le_of_le atTop fun _ ↦ le_rfl) (isBoundedUnder_cubeDensity E a)
    _ = seqUpperDensity E a := (seqUpperDensity_def E a).symm
    _ ≤ upperBanachDensityZN E := seqUpperDensity_le_upperBanachDensityZN E a

/-- Every box sequence with $N_{k,j} - M_{k,j} \to \infty$ has upper Følner density at most
`upperBanachDensityZN E`. -/
theorem upperFolnerDensity_box_le_upperBanachDensityZN {D : ℕ} {M N : ℕ → Fin D → ℤ}
    (htend : ∀ j : Fin D, Tendsto (fun k ↦ N k j - M k j) atTop atTop) (E : Set (Fin D → ℤ)) :
    upperFolnerDensity (fun k ↦ boxWindow (M k) (N k)) E ≤ upperBanachDensityZN E := by
  obtain ⟨K, hK⟩ := exists_shift_isFolnerSeq_box htend
  rw [← upperFolnerDensity_shift_eq (fun k ↦ boxWindow (M k) (N k)) E K]
  exact upperFolnerDensity_le_upperBanachDensityZN hK E

/-- `upperBanachDensityZN E` equals the supremum of `upperFolnerDensity Φ E` over all discrete
Følner sequences `Φ` on `Fin D → ℤ`. -/
theorem upperBanachDensityZN_eq_sSup_folner {D : ℕ} (E : Set (Fin D → ℤ)) :
    upperBanachDensityZN E =
      sSup {r : ℝ | ∃ Φ : ℕ → Finset (Fin D → ℤ),
        IsFolnerSeq Φ ∧ upperFolnerDensity Φ E = r} := by
  refine le_antisymm ?_ (csSup_le ⟨_, cubeWindow D, isFolnerSeq_cubeWindow D, rfl⟩
    (by rintro r ⟨Φ, hΦ, rfl⟩; exact upperFolnerDensity_le_upperBanachDensityZN hΦ E))
  rw [upperBanachDensityZN_def]; refine csSup_le (nonempty_seqUpperDensity_range E) ?_
  rintro r ⟨a, rfl⟩
  exact le_csSup ⟨1, by rintro _ ⟨Φ, _, rfl⟩; exact upperFolnerDensity_le_one Φ E⟩
    ⟨fun n ↦ (cubeWindow D n).image (· + a n), isFolnerSeq_cubeWindow_add a,
      upperFolnerDensity_cubeWindow_add E a⟩

private lemma cubeWindow_image_add_eq_boxWindow {D : ℕ} (n : ℕ) (a : Fin D → ℤ) :
    (cubeWindow D n).image (· + a) =
      boxWindow (fun j ↦ a j - (n : ℤ) - 1) (fun j ↦ a j + (n : ℤ)) := by
  ext x; simp only [Finset.mem_image, mem_cubeWindow_iff, mem_boxWindow_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ j ↦ by have := hy j; rw [← hyx]; dsimp; omega,
    fun hx ↦ ⟨x - a, fun j ↦ by have := hx j; dsimp; omega, sub_add_cancel x a⟩⟩

/-- `upperBanachDensityZN E` equals the supremum of `upperFolnerDensity` over all nonempty
box-window Følner sequences (`M k j < N k j` and $N_{k,j} - M_{k,j} \to \infty$). -/
theorem upperBanachDensityZN_eq_sSup_box_nonempty {D : ℕ} (E : Set (Fin D → ℤ)) :
    upperBanachDensityZN E =
      sSup {r : ℝ | ∃ M N : ℕ → Fin D → ℤ,
        (∀ k : ℕ, ∀ j : Fin D, M k j < N k j) ∧
        (∀ j : Fin D, Tendsto (fun k ↦ N k j - M k j) atTop atTop) ∧
        upperFolnerDensity (fun k ↦ boxWindow (M k) (N k)) E = r} := by
  have hS_ne : {r : ℝ | ∃ M N : ℕ → Fin D → ℤ, (∀ k j, M k j < N k j) ∧
      (∀ j, Tendsto (fun k ↦ N k j - M k j) atTop atTop) ∧
      upperFolnerDensity (fun k ↦ boxWindow (M k) (N k)) E = r}.Nonempty :=
    ⟨_, fun _ _ ↦ -1, fun k _ ↦ (k : ℤ), fun _ _ ↦ by dsimp only; omega,
      fun _ ↦ tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNat, fun k hk ↦ by dsimp only; omega⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hS_ne
    (by rintro r ⟨M, N, _, ht, rfl⟩; exact upperFolnerDensity_box_le_upperBanachDensityZN ht E))
  rw [upperBanachDensityZN_def]; refine csSup_le (nonempty_seqUpperDensity_range E) ?_
  rintro r ⟨a, rfl⟩
  refine le_csSup ⟨1, by rintro _ ⟨_, _, _, _, rfl⟩; exact upperFolnerDensity_le_one _ E⟩ ?_
  refine ⟨fun k j ↦ a k j - (k : ℤ) - 1, fun k j ↦ a k j + (k : ℤ),
    fun k j ↦ by dsimp only; omega,
    fun j ↦ tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNat, fun k hk ↦ by dsimp only; omega⟩, ?_⟩
  have hbox : (fun k ↦ boxWindow (fun j ↦ a k j - (k : ℤ) - 1) (fun j ↦ a k j + (k : ℤ))) =
      fun k ↦ (cubeWindow D k).image (· + a k) := by
    ext k x; rw [cubeWindow_image_add_eq_boxWindow]
  rw [hbox, upperFolnerDensity_cubeWindow_add]

/-- `upperBanachDensityZN E` equals the supremum of `upperFolnerDensity` over all arbitrary-box
sequences with $N_{k,j} - M_{k,j} \to \infty$. -/
theorem upperBanachDensityZN_eq_sSup_box {D : ℕ} (E : Set (Fin D → ℤ)) :
    upperBanachDensityZN E =
      sSup {r : ℝ | ∃ M N : ℕ → Fin D → ℤ,
        (∀ j : Fin D, Tendsto (fun k ↦ N k j - M k j) atTop atTop) ∧
        upperFolnerDensity (fun k ↦ boxWindow (M k) (N k)) E = r} := by
  have hS_ne : {r : ℝ | ∃ M N : ℕ → Fin D → ℤ,
      (∀ j, Tendsto (fun k ↦ N k j - M k j) atTop atTop) ∧
      upperFolnerDensity (fun k ↦ boxWindow (M k) (N k)) E = r}.Nonempty :=
    ⟨_, fun _ _ ↦ 0, fun k _ ↦ (k : ℤ),
      fun _ ↦ tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNat, fun k hk ↦ by dsimp only; omega⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hS_ne
    (by rintro r ⟨M, N, ht, rfl⟩; exact upperFolnerDensity_box_le_upperBanachDensityZN ht E))
  rw [upperBanachDensityZN_eq_sSup_box_nonempty]
  refine csSup_le ⟨_, fun _ _ ↦ -1, fun k _ ↦ (k : ℤ), fun _ _ ↦ by dsimp only; omega,
      fun _ ↦ tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNat, fun k hk ↦ by dsimp only; omega⟩, rfl⟩ ?_
  rintro r ⟨M, N, _, htend, hr⟩
  exact le_csSup ⟨1, by rintro _ ⟨_, _, _, rfl⟩; exact upperFolnerDensity_le_one _ E⟩
    ⟨M, N, htend, hr⟩

/-- If $E \subseteq \mathbb{Z}^D$ has uniform density $\delta$, then its upper Banach density
equals $\delta$. -/
theorem HasUniformDensity.upperBanachDensityZN_eq {D : ℕ} {E : Set (Fin D → ℤ)} {δ : ℝ}
    (hE : HasUniformDensity E δ) : upperBanachDensityZN E = δ := by
  rw [upperBanachDensityZN_eq_sSup_folner]
  have hset : {r : ℝ | ∃ Φ : ℕ → Finset (Fin D → ℤ),
      IsFolnerSeq Φ ∧ upperFolnerDensity Φ E = r} = {δ} := by
    ext r
    exact ⟨fun ⟨Φ, hΦ, hr⟩ ↦ hr.symm.trans (hE.upperFolnerDensity_eq hΦ),
      fun hr ↦ by subst hr; exact ⟨cubeWindow D, isFolnerSeq_cubeWindow D,
        hE.upperFolnerDensity_eq (isFolnerSeq_cubeWindow D)⟩⟩
  rw [hset, csSup_singleton]

/-- Zero uniform density on `Fin D → ℤ` is equivalent to vanishing upper Banach density. -/
theorem hasUniformDensity_zero_iff_upperBanachDensityZN_eq_zero {D : ℕ}
    {E : Set (Fin D → ℤ)} : HasUniformDensity E 0 ↔ upperBanachDensityZN E = 0 := by
  refine ⟨fun hE ↦ hE.upperBanachDensityZN_eq, fun h0 ↦ ⟨le_rfl, fun Φ hΦ ↦ ?_⟩⟩
  have hlim_le : Filter.limsup (fun N ↦ ((E ∩ (Φ N : Set (Fin D → ℤ))).ncard : ℝ) /
      ((Φ N).card : ℝ)) atTop ≤ 0 :=
    (upperFolnerDensity_le_upperBanachDensityZN hΦ E).trans_eq h0
  have hbu : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ ((E ∩ (Φ N : Set (Fin D → ℤ))).ncard : ℝ) / ((Φ N).card : ℝ)) :=
    isBoundedUnder_of ⟨1, fun N ↦ div_le_one_of_le₀
      (by exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right
        (Φ N).finite_toSet).trans_eq (Set.ncard_coe_finset _)) (Nat.cast_nonneg _)⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_lt_of_limsup_lt (hlim_le.trans_lt hε) hbu] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hN

/-- Uniform density `1` on `Fin D → ℤ` is equivalent to the complement having upper Banach
density `0`. -/
theorem hasUniformDensity_one_iff_upperBanachDensityZN_compl_eq_zero {D : ℕ}
    {E : Set (Fin D → ℤ)} : HasUniformDensity E 1 ↔ upperBanachDensityZN Eᶜ = 0 :=
  ⟨fun hE ↦ (by simpa using hE.compl_of_le_one le_rfl :
      HasUniformDensity Eᶜ 0).upperBanachDensityZN_eq,
    fun h0 ↦ by simpa using (hasUniformDensity_zero_iff_upperBanachDensityZN_eq_zero.mpr
      h0).compl_of_le_one zero_le_one⟩

/-- Finite subadditivity of multidimensional upper Banach density on `Fin D → ℤ`. -/
theorem upperBanachDensityZN_union_le {D : ℕ} (E₁ E₂ : Set (Fin D → ℤ)) :
    upperBanachDensityZN (E₁ ∪ E₂) ≤ upperBanachDensityZN E₁ + upperBanachDensityZN E₂ := by
  classical
  refine (upperBanachDensityZN_le_iff (E₁ ∪ E₂)).mpr fun a ↦ ?_
  have hpoint : ∀ n : ℕ,
      cubeDensity (E₁ ∪ E₂) n (a n) ≤ cubeDensity E₁ n (a n) + cubeDensity E₂ n (a n) :=
    fun n ↦ by
      rw [cubeDensity_def, cubeDensity_def, cubeDensity_def, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (card_cubeWindow_pos_real D n).le
      have hsub : (cubeWindow D n).filter (fun x ↦ x + a n ∈ E₁ ∪ E₂) ⊆
          (cubeWindow D n).filter (fun x ↦ x + a n ∈ E₁) ∪
            (cubeWindow D n).filter (fun x ↦ x + a n ∈ E₂) := fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hx.2 with h1 | h2
        · exact Or.inl ⟨hx.1, h1⟩
        · exact Or.inr ⟨hx.1, h2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hadd : seqUpperDensity (E₁ ∪ E₂) a ≤ seqUpperDensity E₁ a + seqUpperDensity E₂ a := by
    rw [seqUpperDensity_def, seqUpperDensity_def, seqUpperDensity_def]
    calc Filter.limsup (fun n ↦ cubeDensity (E₁ ∪ E₂) n (a n)) atTop
        ≤ Filter.limsup (fun n ↦ cubeDensity E₁ n (a n) + cubeDensity E₂ n (a n)) atTop :=
          limsup_le_limsup (Eventually.of_forall hpoint)
            (isCoboundedUnder_cubeDensity (E₁ ∪ E₂) a)
            (isBoundedUnder_of ⟨2, fun n ↦ by
              linarith [cubeDensity_le_one E₁ n (a n), cubeDensity_le_one E₂ n (a n)]⟩)
      _ ≤ Filter.limsup (fun n ↦ cubeDensity E₁ n (a n)) atTop +
            Filter.limsup (fun n ↦ cubeDensity E₂ n (a n)) atTop :=
          limsup_add_le (isBoundedUnder_of ⟨0, fun n ↦ cubeDensity_nonneg E₁ n (a n)⟩)
            (isBoundedUnder_cubeDensity E₁ a) (isCoboundedUnder_cubeDensity E₂ a)
            (isBoundedUnder_cubeDensity E₂ a)
  exact hadd.trans (add_le_add (seqUpperDensity_le_upperBanachDensityZN E₁ a)
    (seqUpperDensity_le_upperBanachDensityZN E₂ a))

/-- Adding a set of upper Banach density `0` on the right preserves `upperBanachDensityZN`. -/
theorem upperBanachDensityZN_union_eq_left_of_eq_zero {D : ℕ} (E : Set (Fin D → ℤ))
    {F : Set (Fin D → ℤ)} (hF : upperBanachDensityZN F = 0) :
    upperBanachDensityZN (E ∪ F) = upperBanachDensityZN E :=
  le_antisymm ((upperBanachDensityZN_union_le E F).trans_eq (by rw [hF, add_zero]))
    (upperBanachDensityZN_mono subset_union_left)

/-- Adding a set of upper Banach density `0` on the left preserves `upperBanachDensityZN`. -/
theorem upperBanachDensityZN_union_eq_right_of_eq_zero {D : ℕ} {E : Set (Fin D → ℤ)}
    (F : Set (Fin D → ℤ)) (hE : upperBanachDensityZN E = 0) :
    upperBanachDensityZN (E ∪ F) = upperBanachDensityZN F := by
  rw [union_comm]; exact upperBanachDensityZN_union_eq_left_of_eq_zero F hE

/-- Any finite union of sets of upper Banach density `0` has upper Banach density `0`. -/
theorem upperBanachDensityZN_biUnion_eq_zero {D : ℕ} {ι : Type*} (s : Finset ι)
    (E : ι → Set (Fin D → ℤ)) (hE : ∀ i ∈ s, upperBanachDensityZN (E i) = 0) :
    upperBanachDensityZN (⋃ i ∈ s, E i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simpa [Finset.set_biUnion_insert] using
      (upperBanachDensityZN_union_eq_right_of_eq_zero (⋃ j ∈ t, E j)
        (hE i (Finset.mem_insert_self i t))).trans
        (ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))

/-- Subtracting a set of upper Banach density `0` preserves `upperBanachDensityZN`. -/
theorem upperBanachDensityZN_sdiff_eq_of_eq_zero {D : ℕ} (E : Set (Fin D → ℤ))
    {F : Set (Fin D → ℤ)} (hF : upperBanachDensityZN F = 0) :
    upperBanachDensityZN (E \ F) = upperBanachDensityZN E :=
  le_antisymm (upperBanachDensityZN_mono Set.sdiff_subset)
    ((upperBanachDensityZN_mono fun x hx ↦ by
      by_cases hxF : x ∈ F
      · exact Or.inr hxF
      · exact Or.inl ⟨hx, hxF⟩).trans_eq
      (upperBanachDensityZN_union_eq_left_of_eq_zero (E \ F) hF))

/-- Every affine integer hyperplane $\{n \in \mathbb{Z}^D \mid \sum_i a_i n_i = r\}$ with
$a \neq 0$ has upper Banach density $0$. -/
theorem upperBanachDensityZN_hyperplane_eq_zero {D : ℕ} {a : Fin D → ℤ} (ha : a ≠ 0) (r : ℤ) :
    upperBanachDensityZN {n : Fin D → ℤ | ∑ i : Fin D, a i * n i = r} = 0 := by
  classical
  obtain ⟨i₀, ha_i₀⟩ : ∃ i₀ : Fin D, a i₀ ≠ 0 := by by_contra! h; exact ha (funext h)
  let S : Set (Fin D → ℤ) := {n : Fin D → ℤ | ∑ i : Fin D, a i * n i = r}
  refine le_antisymm ((upperBanachDensityZN_le_iff S).mpr fun c ↦ ?_)
    (upperBanachDensityZN_nonneg S)
  have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun k ↦ div_le_div_of_nonneg_left zero_le_one
      (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)))
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
  have hbound : ∀ k : ℕ, cubeDensity S k (c k) ≤ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := fun k ↦ by
    let T : Finset (Fin D → ℤ) := Fintype.piFinset fun i : Fin D ↦
      if i = i₀ then ({0} : Finset ℤ) else Finset.Icc (-(k : ℤ)) (k : ℤ)
    have hcard_T : T.card = (2 * k + 1) ^ (D - 1) := by
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, Finset.card_singleton, one_mul]
      rw [Finset.prod_congr rfl fun i hi ↦ by
        rw [ite_eq_right (Finset.ne_of_mem_erase hi), Int.card_Icc], Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have hcard_le : ((cubeWindow D k).filter (fun x ↦ x + c k ∈ S)).card ≤ (2 * k + 1) ^ (D - 1) :=
      by
        rw [← hcard_T]
        refine Finset.card_le_card_of_injOn (fun x ↦ Function.update x i₀ 0) (fun x hx ↦ ?_) ?_
        · rw [Finset.mem_coe, Finset.mem_filter, mem_cubeWindow_iff] at hx
          rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i
          split_ifs with hi
          · subst hi; simp
          · simp [Function.update, hi, hx.1 i]
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          have hrest : ∀ i ∈ Finset.univ.erase i₀, x₁ i = x₂ i := fun i hi ↦ by
            simpa [Function.update, Finset.ne_of_mem_erase hi] using congrFun heq i
          have hs₁ : ∑ i : Fin D, a i * (x₁ i + c k i) = r := hx₁.2
          have hs₂ : ∑ i : Fin D, a i * (x₂ i + c k i) = r := hx₂.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hs₁ hs₂
          have hsum_rest : ∑ i ∈ Finset.univ.erase i₀, a i * (x₁ i + c k i) =
              ∑ i ∈ Finset.univ.erase i₀, a i * (x₂ i + c k i) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hrest i hi]
          have hmul : a i₀ * (x₁ i₀ + c k i₀) = a i₀ * (x₂ i₀ + c k i₀) := by linarith
          have hi₀ : x₁ i₀ = x₂ i₀ := add_right_cancel (mul_left_cancel₀ ha_i₀ hmul)
          ext i; by_cases hi : i = i₀
          · subst hi; exact hi₀
          · exact hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    rw [cubeDensity_def, card_cubeWindow]
    have hpow_split : (2 * k + 1) ^ D = (2 * k + 1) * (2 * k + 1) ^ (D - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel i₀.pos, pow_succ']
    have hpos_pow : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ (D - 1) := by positivity
    calc (((cubeWindow D k).filter (fun x ↦ x + c k ∈ S)).card : ℝ) /
          (((2 * k + 1) ^ D : ℕ) : ℝ)
        ≤ (((2 * k + 1) ^ (D - 1) : ℕ) : ℝ) /
            (((2 * k + 1) * (2 * k + 1) ^ (D - 1) : ℕ) : ℝ) := by
          rw [← hpow_split]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
      _ = (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by push_cast; field_simp [hpos_pow.ne']
  rw [seqUpperDensity_def,
    (squeeze_zero (fun k ↦ cubeDensity_nonneg S k (c k)) hbound hlim).limsup_eq]

/-- Every hyperplane kernel $\{n \in \mathbb{Z}^D \mid \sum_i a_i n_i = 0\}$ with $a \neq 0$
has upper Banach density $0$. -/
theorem upperBanachDensityZN_ker_dot_eq_zero {D : ℕ} {a : Fin D → ℤ} (ha : a ≠ 0) :
    upperBanachDensityZN {n : Fin D → ℤ | ∑ i : Fin D, a i * n i = 0} = 0 :=
  upperBanachDensityZN_hyperplane_eq_zero ha 0

/-- Every hyperplane kernel $\{n \in \mathbb{Z}^D \mid \sum_i a_i n_i = 0\}$ with $a \neq 0$
has uniform density $0$. -/
theorem hasUniformDensity_ker_dot {D : ℕ} {a : Fin D → ℤ} (ha : a ≠ 0) :
    HasUniformDensity {n : Fin D → ℤ | ∑ i : Fin D, a i * n i = 0} 0 :=
  hasUniformDensity_zero_iff_upperBanachDensityZN_eq_zero.mpr
    (upperBanachDensityZN_ker_dot_eq_zero ha)

/-- The complement $\{n \in \mathbb{Z}^D \mid \sum_i a_i n_i \neq 0\}$ of any nonzero integer
hyperplane kernel has uniform density $1$. -/
theorem hasUniformDensity_compl_ker_dot {D : ℕ} {a : Fin D → ℤ} (ha : a ≠ 0) :
    HasUniformDensity {n : Fin D → ℤ | ∑ i : Fin D, a i * n i ≠ 0} 1 := by
  change HasUniformDensity ({n : Fin D → ℤ | ∑ i : Fin D, a i * n i = 0})ᶜ 1
  rw [hasUniformDensity_one_iff_upperBanachDensityZN_compl_eq_zero, compl_compl]
  exact upperBanachDensityZN_ker_dot_eq_zero ha

/-- The even-coordinate lattice $(2\mathbb{Z})^D \subseteq \mathbb{Z}^D$ has uniform density
$2^{-D}$. -/
theorem hasUniformDensity_evenCoordSet (D : ℕ) :
    HasUniformDensity (evenCoordSet D) ((1 / 2 : ℝ) ^ D) := by
  classical
  rw [hasUniformDensity_def]; refine ⟨by positivity, fun Φ hΦ ↦ ?_⟩
  let v : (Fin D → Fin 2) → (Fin D → ℤ) := fun ε i ↦ (ε i : ℤ)
  have hcoset : ∀ x : Fin D → ℤ, ∃! ε : Fin D → Fin 2, x ∈ v ε +ᵥ evenCoordSet D := fun x ↦ by
    let ε₀ : Fin D → Fin 2 := fun i ↦ if Even (x i) then 0 else 1
    have hpar : ∀ i, Even (x i - (ε₀ i : ℤ)) := fun i ↦ by
      dsimp only [ε₀]; by_cases hx : Even (x i)
      · simp [hx]
      · obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hx
        simp only [hx, ↓reduceIte]; exact ⟨m, by simp; omega⟩
    refine ⟨ε₀, (Set.mem_vadd_set_iff_neg_vadd_mem).mpr
        ((mem_evenCoordSet_iff (N := D)).mpr fun i ↦ by
          simpa [v, Pi.sub_apply, sub_eq_neg_add] using hpar i),
      fun ε hε ↦ ?_⟩
    dsimp only at hε
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_evenCoordSet_iff] at hε
    ext i
    have hεi : Even (x i - (ε i : ℤ)) := by
      simpa [v, Pi.sub_apply, sub_eq_neg_add] using hε i
    obtain ⟨k, hk⟩ := (hpar i).sub hεi
    have hdiff : ((ε i : ℤ)) - ((ε₀ i : ℤ)) = k + k := by linarith
    have hb0 : (0 : ℤ) ≤ (ε₀ i : ℤ) ∧ (ε₀ i : ℤ) ≤ 1 := by
      have hlt := (ε₀ i).isLt; exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_pred_of_lt hlt⟩
    have hb1 : (0 : ℤ) ≤ (ε i : ℤ) ∧ (ε i : ℤ) ≤ 1 := by
      have hlt := (ε i).isLt; exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_pred_of_lt hlt⟩
    have heq : (ε i : ℤ) = (ε₀ i : ℤ) := by omega
    exact Int.ofNat.inj heq
  have hsum_part : ∀ N : ℕ, ∑ ε : Fin D → Fin 2,
      (((Φ N).filter (· ∈ v ε +ᵥ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ) = 1 := fun N ↦ by
    have hpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.card_pos N)
    have hcard_sum : ∑ ε : Fin D → Fin 2,
        ((Φ N).filter (· ∈ v ε +ᵥ evenCoordSet D)).card = (Φ N).card := by
      rw [← Finset.card_biUnion (fun ε₁ _ ε₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rw [Finset.mem_filter] at hx₁ hx₂; exact hne ((hcoset x).unique hx₁.2 hx₂.2))]
      congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨ε, hε, _⟩ := hcoset x; ⟨ε, hx, hε⟩⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, hcard_sum, div_self hpos.ne']
  have hdiff_lim : Tendsto (fun N ↦ ∑ ε : Fin D → Fin 2,
      ((((Φ N).filter (· ∈ v ε +ᵥ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ) -
        (((Φ N).filter (· ∈ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) := by
    have h0 : ∑ _ε : Fin D → Fin 2, (0 : ℝ) = 0 := by simp
    rw [← h0]
    have hterm : ∀ ε : Fin D → Fin 2, Tendsto (fun N ↦
        (((Φ N).filter (· ∈ v ε +ᵥ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ) -
          (((Φ N).filter (· ∈ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 0) :=
      fun ε ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦
        (Metric.tendsto_nhds.mp (hΦ.tendsto_symmDiff_sub (v ε)) δ hδ).mono fun N hN ↦ by
          have hfil : ∀ E : Set (Fin D → ℤ), (((Φ N).filter (· ∈ E)).card : ℝ) =
              ((E ∩ (Φ N : Set (Fin D → ℤ))).ncard : ℝ) := fun E ↦ by
            have hs : E ∩ (Φ N : Set (Fin D → ℤ)) =
                (((Φ N).filter (· ∈ E) : Finset _) : Set _) := by ext x; simp [and_comm]
            rw [hs, Set.ncard_coe_finset]
          rw [Real.dist_eq, sub_zero, hfil (v ε +ᵥ evenCoordSet D), hfil (evenCoordSet D)]
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
          exact (abs_ncardRatio_vadd_sub_le (hΦ.nonempty N) (v ε) (evenCoordSet D)).trans_lt hN
    induction (Finset.univ : Finset (Fin D → Fin 2)) using Finset.induction_on with
    | empty => simp
    | insert ε s hεs ih => simp only [Finset.sum_insert hεs]; exact (hterm ε).add ih
  have hrew : (fun N ↦ ∑ ε : Fin D → Fin 2,
      ((((Φ N).filter (· ∈ v ε +ᵥ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ) -
        (((Φ N).filter (· ∈ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ))) =
      fun N ↦ 1 - (2 : ℝ) ^ D *
        ((((Φ N).filter (· ∈ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ)) := by
    ext N; rw [Finset.sum_sub_distrib, hsum_part N, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]; simp
  rw [hrew] at hdiff_lim
  have hmul : Tendsto (fun N ↦ (2 : ℝ) ^ D *
      ((((Φ N).filter (· ∈ evenCoordSet D)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_lim
  have hcancel : (1 / 2 : ℝ) ^ D * (2 : ℝ) ^ D = 1 := by rw [← mul_pow]; norm_num
  simpa [← mul_assoc, hcancel] using hmul.const_mul ((1 / 2 : ℝ) ^ D)

/-- Exact value of the upper Banach density of `(2ℤ)^D` in `Fin D → ℤ`: $d^*((2\mathbb{Z})^D) =
2^{-D}$. -/
theorem upperBanachDensityZN_evenCoordSet_eq (D : ℕ) :
    upperBanachDensityZN (evenCoordSet D) = (1 / 2 : ℝ) ^ D :=
  (hasUniformDensity_evenCoordSet D).upperBanachDensityZN_eq

end BoxAndBanachEquivalence

end Dynamics
