module

public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteSimilarity.SelfSimilarDim
public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteSimilarity.Basic

/-!
# Homogeneous Positive-Orientation Sub-IFSs of Contracting-Similarity IFSs

This module develops basic properties of homogeneous positive-orientation affine iterated function
systems $x \mapsto \rho x + u_k$ on $\mathbb{R}$ and proves that every finite one-dimensional
contracting-similarity IFS (possibly with arbitrary overlaps and orientation-reversing maps)
contains a homogeneous, positive-orientation, Open-Set-Condition sub-IFS whose attractor has
Hausdorff dimension arbitrarily close to that of the ambient attractor.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Dynamics.homAffineIFS`, `PaperLib.Dynamics.homAffineIFS_def`,
  `PaperLib.Dynamics.homAffineIFS_apply`:
  homogeneous positive-orientation affine IFS $x \mapsto \rho x + u_k$.
- `PaperLib.Dynamics.isContractingSimilarity_homAffineIFS`,
  `PaperLib.Dynamics.wordMap_homAffineIFS`:
  similarity and word-composition formulas for `PaperLib.Dynamics.homAffineIFS`.
- `PaperLib.Dynamics.dimH_homAffineIFS_ge_of_osc`,
  `PaperLib.Dynamics.dimH_homAffineIFS_ge_of_separated`:
  Hausdorff dimension lower bound $\frac{\log M}{\log(1/\rho)}$ under the Open Set Condition or
  explicit translation separation on $[-R, R]$.
- `PaperLib.Dynamics.exists_homogeneous_pos_subIFS_of_lt_dimH`:
  extraction of a homogeneous positive-orientation sub-IFS of Hausdorff dimension $\ge t$ for every
  $0 < t < \dim_{\mathrm{H}}(K)$.
-/

public section

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Homogeneous Positive-Orientation Affine IFSs -/

section HomAffineIFS

/-- The homogeneous positive-orientation affine iterated function system on $\mathbb{R}$ with
common contraction ratio $\rho$ and translation vector $u : \mathrm{Fin}\, M \to \mathbb{R}$,
given by $T_k(x) = \rho x + u_k$. -/
@[expose]
noncomputable def homAffineIFS (ρ : ℝ) {M : ℕ} (u : Fin M → ℝ) : Fin M → ℝ → ℝ :=
  fun k x ↦ ρ * x + u k

/-- Definitional unfolding of `PaperLib.Dynamics.homAffineIFS`. -/
lemma homAffineIFS_def (ρ : ℝ) {M : ℕ} (u : Fin M → ℝ) :
    homAffineIFS ρ u = fun k x ↦ ρ * x + u k := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.homAffineIFS`. -/
@[simp, grind =]
lemma homAffineIFS_apply (ρ : ℝ) {M : ℕ} (u : Fin M → ℝ) (k : Fin M) (x : ℝ) :
    homAffineIFS ρ u k x = ρ * x + u k := rfl

/-- Each map of `PaperLib.Dynamics.homAffineIFS ρ u` is a contracting similarity with ratio $\rho$
when $0 < \rho < 1$. -/
lemma isContractingSimilarity_homAffineIFS {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {M : ℕ} (u : Fin M → ℝ) (k : Fin M) :
    IsContractingSimilarity ρ (homAffineIFS ρ u k) := by
  refine ⟨hρ0, hρ1, fun x y ↦ ?_⟩
  rw [homAffineIFS_apply, homAffineIFS_apply, Real.dist_eq, Real.dist_eq,
    show ρ * x + u k - (ρ * y + u k) = ρ * (x - y) by ring, abs_mul, abs_of_pos hρ0]

/-- Finite-word composition formula for `PaperLib.Dynamics.homAffineIFS`:
$T_w(x) = \rho^{|w|} x + T_w(0)$. -/
lemma wordMap_homAffineIFS (ρ : ℝ) {M : ℕ} (u : Fin M → ℝ) (w : Word (Fin M)) (x : ℝ) :
    wordMap (homAffineIFS ρ u) w x = ρ ^ w.length * x + wordMap (homAffineIFS ρ u) w 0 := by
  induction w with
  | nil => simp
  | cons k v ih =>
    simp only [wordMap_cons, Function.comp_apply, homAffineIFS_apply, List.length_cons, pow_succ']
    rw [ih]
    ring

/-- Under the Open Set Condition, the attractor of `PaperLib.Dynamics.homAffineIFS ρ u` on
$M \ge 1$ maps has Hausdorff dimension at least $\frac{\log M}{\log(1 / \rho)}$. -/
theorem dimH_homAffineIFS_ge_of_osc
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {M : ℕ} [NeZero M] (u : Fin M → ℝ)
    (hosc : SatisfiesOSC (homAffineIFS ρ u)) :
    let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
    ENNReal.ofReal (Real.log (M : ℝ) / Real.log (1 / ρ)) ≤
      dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ) := by
  intro
  have hsim := isContractingSimilarity_homAffineIFS hρ0 hρ1 u
  have hattr : ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) =
      infiniteLimitSet (homAffineIFS ρ u) := by
    rw [infiniteLimitSet_def, range_simCodingMap_eq_attractor hsim]
  rw [hattr, dimH_infiniteLimitSet_eq_sInf hsim hρ1 (fun _ ↦ le_rfl)
    (Set.finite_range _).isBounded hosc]
  refine le_iInf₂ fun t ht ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal (p := t)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv_gt : (1 : ℝ) < 1 / ρ := (one_lt_div hρ0).mpr hρ1
  have hlog_inv : 0 < Real.log (1 / ρ) := Real.log_pos hinv_gt
  rw [div_le_iff₀ hlog_inv]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hrpow_pos : 0 < ρ ^ (t : ℝ) := Real.rpow_pos_of_pos hρ0 _
  have hsum_le : (M : ℝ) * ρ ^ (t : ℝ) ≤ 1 := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)] at ht
    exact ENNReal.ofReal_le_one.mp ht
  have hlog_le : Real.log ((M : ℝ) * ρ ^ (t : ℝ)) ≤ 0 := by
    simpa [Real.log_one] using Real.log_le_log (mul_pos hM_pos hrpow_pos) hsum_le
  rw [Real.log_mul hM_pos.ne' hrpow_pos.ne', Real.log_rpow hρ0] at hlog_le
  rw [one_div, Real.log_inv]
  linarith

/-- If every map of `PaperLib.Dynamics.homAffineIFS ρ u` preserves $[-R, R]$ and distinct
translations are separated by more than $2 \rho R$, then the IFS satisfies the Open Set Condition on
$(-R, R)$ and its attractor has Hausdorff dimension at least $\frac{\log M}{\log(1 / \rho)}$. -/
theorem dimH_homAffineIFS_ge_of_separated
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {M : ℕ} [NeZero M] (u : Fin M → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hmaps : ∀ k : Fin M, Set.MapsTo (homAffineIFS ρ u k) (Set.Icc (-R) R) (Set.Icc (-R) R))
    (hsep : ∀ i j : Fin M, i ≠ j → 2 * ρ * R < |u i - u j|) :
    let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
    ENNReal.ofReal (Real.log (M : ℝ) / Real.log (1 / ρ)) ≤
      dimH ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ) := by
  refine dimH_homAffineIFS_ge_of_osc hρ0 hρ1 u
    ⟨Ioo (-R) R, isOpen_Ioo, isBounded_Ioo (-R) R, ⟨0, by linarith, by linarith⟩, ?_, ?_⟩
  · rintro k _ ⟨x, hx, rfl⟩
    have hlo := hmaps k (show -R ∈ Icc (-R) R from ⟨le_rfl, by linarith⟩)
    have hhi := hmaps k (show R ∈ Icc (-R) R from ⟨by linarith, le_rfl⟩)
    simp only [homAffineIFS_apply, mem_Icc, mem_Ioo] at hlo hhi hx ⊢
    constructor <;> nlinarith
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    simp only [homAffineIFS_apply, mem_Ioo] at hx hy heq
    have hdiff : u i - u j = ρ * (y - x) := by linarith
    have habs_yx : |y - x| < 2 * R := by rw [abs_lt]; constructor <;> linarith
    have habs_u : |u i - u j| < 2 * ρ * R := by
      rw [hdiff, abs_mul, abs_of_pos hρ0]
      nlinarith
    exact (hsep i j hij).not_ge habs_u.le

end HomAffineIFS

/-! ### Section 2: Extracting a Homogeneous Positive-Orientation Sub-IFS -/

section SubIFSExtraction

private lemma wordProd_le_pow_sup' {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (w : Word ι) :
    wordProd r w ≤ (Finset.univ.sup' Finset.univ_nonempty r) ^ w.length := by
  induction w with
  | nil => simp
  | cons i v ih =>
    rw [wordProd_cons, List.length_cons, pow_succ']
    have hle : r i ≤ Finset.univ.sup' Finset.univ_nonempty r :=
      Finset.le_sup' r (Finset.mem_univ i)
    exact mul_le_mul hle ih (wordProd_nonneg hr0 v) ((hr0 i).trans hle)

private lemma wordProd_eq_prod_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (w : Word ι) :
    wordProd r w = ∏ i : ι, (r i) ^ (w.count i) := by
  induction w with
  | nil => simp
  | cons a v ih =>
    rw [wordProd_cons, ih]
    have hsplit : ∏ i : ι, (r i) ^ ((a :: v).count i) =
        (r a) ^ ((a :: v).count a) * ∏ i ∈ Finset.univ.erase a, (r i) ^ ((a :: v).count i) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ (r i) ^ ((a :: v).count i))
        (Finset.mem_univ a)).symm
    have hsplit_v : ∏ i : ι, (r i) ^ (v.count i) =
        (r a) ^ (v.count a) * ∏ i ∈ Finset.univ.erase a, (r i) ^ (v.count i) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ (r i) ^ (v.count i))
        (Finset.mem_univ a)).symm
    have herase : ∏ i ∈ Finset.univ.erase a, (r i) ^ ((a :: v).count i) =
        ∏ i ∈ Finset.univ.erase a, (r i) ^ (v.count i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp [hne]
    rw [hsplit, hsplit_v, herase, List.count_cons_self, pow_succ', mul_assoc]

private lemma packingNumber_ne_top_of_isCompact {K : Set ℝ} (hKc : IsCompact K)
    {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε K ≠ ⊤ := by
  obtain ⟨u, _, hu_cov⟩ := hKc.elim_nhds_subcover (fun x ↦ ball x ((ε : ℝ) / 2))
    fun x _ ↦ ball_mem_nhds x (half_pos hε)
  have hp_le : Metric.packingNumber ε K ≤ u.card := by
    refine iSup₂_le fun S hSK ↦ iSup_le fun hS_sep ↦ ?_
    have hsub_cov : ∀ y ∈ S, ∃ x ∈ u, y ∈ ball x ((ε : ℝ) / 2) := fun y hy ↦ by
      obtain ⟨x, hx, hxb⟩ := mem_iUnion₂.mp (hu_cov (hSK hy))
      exact ⟨x, hx, hxb⟩
    choose φ hφ_mem hφ_ball using fun y : S ↦ hsub_cov y.1 y.2
    have hφ_inj : Function.Injective (fun y : S ↦ (⟨φ y, hφ_mem y⟩ : u)) := by
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
      by_contra hne
      have hsep : (ε : ℝ≥0∞) < edist y₁ y₂ :=
        hS_sep hy₁ hy₂ (fun h ↦ hne (Subtype.ext h))
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
      have hlt_dist := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr
        (fun h ↦ hne (Subtype.ext h)))).mp hsep
      have hb1 := mem_ball.mp (hφ_ball ⟨y₁, hy₁⟩)
      have hb2 := mem_ball.mp (hφ_ball ⟨y₂, hy₂⟩)
      have hx_eq : φ ⟨y₁, hy₁⟩ = φ ⟨y₂, hy₂⟩ := congrArg Subtype.val heq
      dsimp only at hb1 hb2 hlt_dist
      rw [hx_eq] at hb1
      have htri := dist_triangle y₁ (φ ⟨y₂, hy₂⟩) y₂
      rw [dist_comm (φ ⟨y₂, hy₂⟩) y₂] at htri
      linarith
    simpa using ENat.card_le_card_of_injective hφ_inj
  exact (hp_le.trans_lt (ENat.natCast_lt_top u.card)).ne

private lemma exists_separated_finset_of_lt_upperBoxDim {K : Set ℝ} (hKc : IsCompact K)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < Metric.upperBoxDim K) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ δ₀) (F : Finset ℝ),
      (F : Set ℝ) ⊆ K ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 * δ < dist x y) ∧
      δ ^ (-(s : ℝ)) < (F.card : ℝ) := by
  let δ₁ : ℝ≥0 := ⟨min δ₀ (1 / 3), le_min hδ₀.le (by norm_num)⟩
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ (by norm_num)
  have h3δ₁_pos : 0 < 3 * δ₁ := mul_pos (by norm_num) hδ₁_pos
  have hcov_ne_top : Metric.coveringNumber (3 * δ₁) K ≠ ⊤ :=
    ne_top_of_le_ne_top (packingNumber_ne_top_of_isCompact hKc h3δ₁_pos)
      (Metric.coveringNumber_le_packingNumber (3 * δ₁) K)
  let N₀ : ℕ := (Metric.coveringNumber (3 * δ₁) K).toNat
  let K₃ : ℝ≥0 := ⟨3 ^ (s : ℝ), by positivity⟩
  let C : ℝ≥0 := max (N₀ : ℝ≥0) K₃
  have hnot_small : ¬ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 3 * δ₁ →
      (Metric.coveringNumber ε K : ℝ≥0∞) ≤ ((K₃ * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    intro hall
    have hbox : Metric.HasBoxScaling C s K := by
      refine ⟨hKc.isBounded, fun ε hε0 hε1 ↦ ?_⟩
      rcases le_or_gt ε (3 * δ₁) with hle | hgt
      · refine (hall ε hε0 hle).trans ?_
        exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have hcov_le : (Metric.coveringNumber ε K : ℝ≥0∞) ≤ (N₀ : ℝ≥0∞) := by
          have h1 : Metric.coveringNumber ε K ≤ Metric.coveringNumber (3 * δ₁) K :=
            Metric.coveringNumber_anti hgt.le
          have h2 : (Metric.coveringNumber (3 * δ₁) K : ℝ≥0∞) = (N₀ : ℝ≥0∞) := by
            rw [← ENat.toENNReal_coe, ENat.natCast_toNat hcov_ne_top]
          exact (ENat.toENNReal_mono h1).trans_eq h2
        have h1_le_inv : (1 : ℝ≥0) ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
        have hpow1 : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := NNReal.one_le_rpow h1_le_inv s.coe_nonneg
        have hNC : (N₀ : ℝ≥0) ≤ C := le_max_left _ _
        calc (Metric.coveringNumber ε K : ℝ≥0∞)
            ≤ (N₀ : ℝ≥0∞) := hcov_le
          _ = (((N₀ : ℝ≥0) * 1 : ℝ≥0) : ℝ≥0∞) := by simp
          _ ≤ ((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
              exact_mod_cast mul_le_mul hNC hpow1 zero_le_one C.coe_nonneg
    exact hs.not_ge (Metric.upperBoxDim_le_of_hasBoxScaling hbox)
  push Not at hnot_small
  obtain ⟨ε, hε0, hε_le, hcov_gt⟩ := hnot_small
  have hp_ne_top : Metric.packingNumber ε K ≠ ⊤ := packingNumber_ne_top_of_isCompact hKc hε0
  have hfin : (Metric.maximalSeparatedSet ε K).Finite :=
    Set.encard_ne_top_iff.mp (Metric.encard_maximalSeparatedSet hp_ne_top ▸ hp_ne_top)
  let F : Finset ℝ := hfin.toFinset
  have hFK : (F : Set ℝ) ⊆ K := by
    simpa [F, hfin.coe_toFinset] using Metric.maximalSeparatedSet_subset (ε := ε) (A := K)
  have hF_sep : Metric.IsSeparated (ε : ℝ≥0∞) (F : Set ℝ) := by
    simpa [F, hfin.coe_toFinset] using Metric.isSeparated_maximalSeparatedSet (ε := ε) (A := K)
  have hF_card_gt : ((K₃ * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) < (F.card : ℝ≥0∞) := by
    refine hcov_gt.trans_le ?_
    rw [← ENat.toENNReal_coe, ← hfin.encard_eq_coe_toFinset_card,
      Metric.encard_maximalSeparatedSet hp_ne_top]
    exact ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber ε K)
  let δ : ℝ := (ε : ℝ) / 3
  have hδ_pos : 0 < δ := div_pos hε0 (by norm_num)
  have hδ_le : δ ≤ δ₀ := by
    have hle' : (ε : ℝ) ≤ 3 * (δ₁ : ℝ) := by exact_mod_cast hε_le
    have hδ₁_le : (δ₁ : ℝ) ≤ δ₀ := min_le_left _ _
    dsimp [δ]; linarith
  refine ⟨δ, hδ_pos, hδ_le, F, hFK, fun x hx y hy hxy ↦ ?_, ?_⟩
  · have hsep := hF_sep hx hy hxy
    dsimp only at hsep
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp hsep
    dsimp [δ]; linarith
  · have hreal : 3 ^ (s : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) < (F.card : ℝ) := by
      have hcoe : ((K₃ * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) < (F.card : ℝ) := by
        exact_mod_cast hF_card_gt
      rwa [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv] at hcoe
    have hε_eq : (ε : ℝ) = 3 * δ := by dsimp [δ]; ring
    have hrhs : δ ^ (-(s : ℝ)) = 3 ^ (s : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) := by
      rw [hε_eq, mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← mul_assoc, Real.inv_rpow (by positivity),
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne',
        one_mul, Real.inv_rpow hδ_pos.le, Real.rpow_neg hδ_pos.le]
    exact hrhs.symm ▸ hreal

private lemma exists_forward_invariant_box {ι : Type*} [Finite ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ i : ι, MapsTo (S i) (Icc (-R) R) (Icc (-R) R) := by
  have := Fintype.ofFinite ι
  let rMax := Finset.univ.sup' Finset.univ_nonempty r
  have hrMax_lt : rMax < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).lt_one
  let C₀ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ dist (S i 0) 0
  let R : ℝ := max 1 (C₀ / (1 - rMax))
  refine ⟨R, le_max_left _ _, fun i x hx ↦ ?_⟩
  have h1r : 0 < 1 - rMax := sub_pos.mpr hrMax_lt
  have hCR : C₀ / (1 - rMax) ≤ R := le_max_right _ _
  have hrMax_nn : 0 ≤ rMax := (hsim i).pos.le.trans (Finset.le_sup' r (Finset.mem_univ i))
  have hdx : dist x 0 ≤ R := by rw [Real.dist_eq, sub_zero, abs_le]; exact hx
  have hd : dist (S i x) 0 ≤ R := calc
    dist (S i x) 0 ≤ dist (S i x) (S i 0) + dist (S i 0) 0 := dist_triangle _ _ _
    _ = r i * dist x 0 + dist (S i 0) 0 := by rw [(hsim i).dist_eq x 0]
    _ ≤ rMax * R + C₀ := add_le_add
        (mul_le_mul (Finset.le_sup' r (Finset.mem_univ i)) hdx dist_nonneg hrMax_nn)
        (Finset.le_sup' (fun j ↦ dist (S j 0) 0) (Finset.mem_univ i))
    _ ≤ rMax * R + (1 - rMax) * R := add_le_add le_rfl ((div_le_iff₀' h1r).mp hCR)
    _ = R := by ring
  rw [Real.dist_eq, sub_zero, abs_le] at hd
  exact hd

private lemma exists_pigeonhole_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (F : Finset α) (φ : α → β) :
    ∃ q : β, (F.card : ℝ) ≤ (Fintype.card β : ℝ) * ((F.filter fun x ↦ φ x = q).card : ℝ) := by
  by_contra! hall
  have hsum_lt : ∑ q : β, (Fintype.card β : ℝ) * ((F.filter fun x ↦ φ x = q).card : ℝ) <
      ∑ _ : β, (F.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hall q
  have hpart : ∑ q : β, (F.filter fun x ↦ φ x = q).card = F.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := φ) (s := F)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  have hcast : (∑ q : β, ((F.filter fun x ↦ φ x = q).card : ℝ)) = (F.card : ℝ) := by
    exact_mod_cast hpart
  rw [hcast] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma exists_small_scale_log_bound {t t' A c : ℝ} {d : ℕ}
    (htt' : t < t') (hA : 1 < A) (hc : 0 < c) (hd : 0 < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        t * Real.log (A / δ) ≤
          t' * Real.log (1 / δ) -
            Real.log (2 * (c * Real.log (A / δ) + 1) ^ d) := by
  have hdt : 0 < t' - t := sub_pos.mpr htt'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let α : ℝ := (t' - t) / (2 * (d : ℝ) * c)
  have hα : 0 < α := by positivity
  let K : ℝ := t * Real.log A + Real.log 2 + ((t' - t) / 2) * Real.log A +
    (t' - t) / (2 * c) - (d : ℝ) * Real.log α
  let X₀ : ℝ := max 1 (2 * K / (t' - t))
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.exp (-X₀), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith),
    fun δ hδ0 hδle ↦ ?_⟩
  let X : ℝ := Real.log (1 / δ)
  have hX_ge : X₀ ≤ X := by
    have h1 : Real.exp X₀ ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_left hδle (Real.exp_pos X₀).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have h2 := Real.log_le_log (Real.exp_pos X₀) h1
    rwa [Real.log_exp] at h2
  have hX_pos : 0 < X := hX₀_pos.trans_le hX_ge
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA
  have hlogAd : Real.log (A / δ) = Real.log A + X := by
    dsimp [X]
    rw [show A / δ = A * (1 / δ) by ring, Real.log_mul (by linarith) (by positivity)]
  let y : ℝ := c * Real.log (A / δ) + 1
  have hy_pos : 0 < y := by dsimp [y]; rw [hlogAd]; positivity
  have hlog_y : Real.log y ≤ α * y - Real.log α := by
    have h1 : Real.log (α * y) ≤ α * y - 1 := Real.log_le_sub_one_of_pos (mul_pos hα hy_pos)
    rw [Real.log_mul hα.ne' hy_pos.ne'] at h1
    linarith
  have hlog_prod : Real.log (2 * y ^ d) = Real.log 2 + (d : ℝ) * Real.log y := by
    rw [Real.log_mul (by norm_num) (pow_pos hy_pos d).ne', Real.log_pow]
  have hd_mul : (d : ℝ) * (α * y) =
      ((t' - t) / 2) * X + ((t' - t) / 2) * Real.log A + (t' - t) / (2 * c) := by
    dsimp [α, y]
    rw [hlogAd]
    field_simp [hd_pos.ne', hc.ne']
    ring
  have hX_K : 2 * K / (t' - t) ≤ X := (le_max_right _ _).trans hX_ge
  have hXK : K ≤ ((t' - t) / 2) * X := by
    have h1 := (div_le_iff₀ hdt).mp hX_K
    linarith
  have hd_log : (d : ℝ) * Real.log y ≤ (d : ℝ) * (α * y - Real.log α) :=
    mul_le_mul_of_nonneg_left hlog_y hd_pos.le
  rw [hlog_prod, hlogAd]
  dsimp [K] at hXK
  linarith

private lemma wordMap_mapsTo_Icc {ι : Type*} {S : ι → ℝ → ℝ} {R : ℝ}
    (hmaps : ∀ i : ι, MapsTo (S i) (Icc (-R) R) (Icc (-R) R)) (w : Word ι) :
    MapsTo (wordMap S w) (Icc (-R) R) (Icc (-R) R) := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i v ih => exact (hmaps i).comp ih

private lemma wordMap_mapsTo_Ioo_of_affine {r : ℝ} (hr0 : 0 < r) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {u R : ℝ} {f : ℝ → ℝ}
    (haff : ∀ x : ℝ, f x = u + ε * r * x)
    (hmaps : MapsTo f (Icc (-R) R) (Icc (-R) R)) (hR : 0 < R) :
    f '' Ioo (-R) R ⊆ Ioo (-R) R := by
  rintro _ ⟨x, hx, rfl⟩
  have hlo := hmaps (show -R ∈ Icc (-R) R from ⟨le_rfl, by linarith⟩)
  have hhi := hmaps (show R ∈ Icc (-R) R from ⟨by linarith, le_rfl⟩)
  rw [haff x, mem_Ioo]
  rw [haff (-R), mem_Icc] at hlo
  rw [haff R, mem_Icc] at hhi
  rcases hε with rfl | rfl <;> constructor <;> nlinarith [hx.1, hx.2]

private lemma attractor_subset_of_wordMaps {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {M : ℕ} [NeZero M] (u : Fin M → ℝ)
    (w : Fin M → Word ι)
    (hw : ∀ k : Fin M, ∀ x : ℝ, wordMap S (w k) x = homAffineIFS ρ u k x) :
    let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
    ((isHyperbolicIFSWith_of_isContractingSimilarity
      (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ) ⊆
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  intro
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let hhyp' := isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)
  change (hhyp'.attractor : Set ℝ) ⊆ (hhyp.attractor : Set ℝ)
  rw [hhyp'.attractor_eq, hhyp.attractor_eq]
  refine attractor_subset_of_mapsTo hhyp'.isHyperbolicIFS
    hhyp.isHyperbolicIFS.attractor.isCompact.isClosed
    hhyp.isHyperbolicIFS.attractor.nonempty fun k x hx ↦ ?_
  rw [← hw k x]
  have hsub : ∀ i : ι, S i '' (hhyp.isHyperbolicIFS.attractor : Set ℝ) ⊆
      (hhyp.isHyperbolicIFS.attractor : Set ℝ) := fun i ↦
    image_attractor_subset hhyp.isHyperbolicIFS i
  exact wordMap_image_subset_of_maps hsub (w k) (mem_image_of_mem _ hx)

private lemma satisfiesOSC_neg_pair {ι : Type*}
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {α : Type*} (P' : Finset α) (wf : α → Word ι)
    {ρ₀ R : ℝ} (hρ₀_pos : 0 < ρ₀) (hR_pos : 0 < R)
    (hmapsR : ∀ i : ι, MapsTo (S i) (Icc (-R) R) (Icc (-R) R))
    (haff : ∀ x ∈ P', ∀ z : ℝ, wordMap S (wf x) z = wordMap S (wf x) 0 + (-1) * ρ₀ * z)
    (hsep : ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      2 * ρ₀ * R < |wordMap S (wf x) 0 - wordMap S (wf y) 0|)
    {M : ℕ} (e : Fin M ≃ P' × P') (u : Fin M → ℝ)
    (hw_aff : ∀ k : Fin M, ∀ z : ℝ,
      wordMap S (wf (e k).1.1 ++ wf (e k).2.1) z = homAffineIFS (ρ₀ ^ 2) u k z) :
    SatisfiesOSC (homAffineIFS (ρ₀ ^ 2) u) := by
  have hmaps_single : ∀ x : P', wordMap S (wf x.1) '' Ioo (-R) R ⊆ Ioo (-R) R := fun x ↦
    wordMap_mapsTo_Ioo_of_affine hρ₀_pos (Or.inr rfl) (haff x.1 x.2)
      (wordMap_mapsTo_Icc hmapsR (wf x.1)) hR_pos
  have hdisj_single : ∀ x y : P', x ≠ y →
      Disjoint (wordMap S (wf x.1) '' Ioo (-R) R) (wordMap S (wf y.1) '' Ioo (-R) R) := by
    intro x y hxy
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
    rw [haff x.1 x.2 a, haff y.1 y.2 b] at heq
    have hdiff : wordMap S (wf x.1) 0 - wordMap S (wf y.1) 0 = ρ₀ * (a - b) := by linarith
    have hab : |a - b| < 2 * R := by
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hlt : |wordMap S (wf x.1) 0 - wordMap S (wf y.1) 0| < 2 * ρ₀ * R := by
      rw [hdiff, abs_mul, abs_of_pos hρ₀_pos]
      nlinarith
    exact (hsep x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h))).not_ge hlt.le
  refine ⟨Ioo (-R) R, isOpen_Ioo, isBounded_Ioo (-R) R, ⟨0, by linarith, by linarith⟩, ?_, ?_⟩
  · intro k
    have hfun : homAffineIFS (ρ₀ ^ 2) u k = wordMap S (wf (e k).1.1 ++ wf (e k).2.1) :=
      funext fun z ↦ (hw_aff k z).symm
    rw [hfun, wordMap_append, image_comp]
    exact (image_mono (hmaps_single (e k).2)).trans (hmaps_single (e k).1)
  · intro i j hij
    have hfi : homAffineIFS (ρ₀ ^ 2) u i = wordMap S (wf (e i).1.1 ++ wf (e i).2.1) :=
      funext fun z ↦ (hw_aff i z).symm
    have hfj : homAffineIFS (ρ₀ ^ 2) u j = wordMap S (wf (e j).1.1 ++ wf (e j).2.1) :=
      funext fun z ↦ (hw_aff j z).symm
    rw [hfi, hfj, wordMap_append, wordMap_append, image_comp, image_comp]
    by_cases h1 : (e i).1 = (e j).1
    · have h2 : (e i).2 ≠ (e j).2 := fun h2 ↦ hij (e.injective (Prod.ext h1 h2))
      rw [h1]
      exact Set.disjoint_image_of_injective
        (IsContractingSimilarity.injective_wordMap hsim (wf (e j).1.1))
        (hdisj_single (e i).2 (e j).2 h2)
    · exact (hdisj_single (e i).1 (e j).1 h1).mono
        (image_mono (hmaps_single (e i).2)) (image_mono (hmaps_single (e j).2))

private lemma exists_hom_pos_subIFS_of_fiber {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {α : Type*} (P' : Finset α) (hP'_pos : 0 < P'.card) (wf : α → Word ι)
    (b : Bool) {ρ₀ R t : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_lt1 : ρ₀ < 1) (hR_pos : 0 < R)
    (hmapsR : ∀ i : ι, MapsTo (S i) (Icc (-R) R) (Icc (-R) R))
    (haff : ∀ x ∈ P', ∀ z : ℝ,
      wordMap S (wf x) z = wordMap S (wf x) 0 + (if b then (1 : ℝ) else -1) * ρ₀ * z)
    (hsep : ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      2 * ρ₀ * R < |wordMap S (wf x) 0 - wordMap S (wf y) 0|)
    (hdim_bd : t ≤ Real.log (P'.card : ℝ) / Real.log (1 / ρ₀)) :
    ∃ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (M : ℕ) (_ : NeZero M) (u : Fin M → ℝ)
      (w : Fin M → Word ι),
      (∀ k : Fin M, ∀ x : ℝ, wordMap S (w k) x = homAffineIFS ρ u k x) ∧
      let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
      let E : Set ℝ :=
        ((isHyperbolicIFSWith_of_isContractingSimilarity
          (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ)
      E ⊆ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ∧
      ENNReal.ofReal t ≤ dimH E := by
  cases b
  · have haff' : ∀ x ∈ P', ∀ z : ℝ, wordMap S (wf x) z = wordMap S (wf x) 0 + (-1) * ρ₀ * z :=
      fun x hx z ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using haff x hx z
    let M : ℕ := P'.card * P'.card
    have hM_pos : 0 < M := Nat.mul_pos hP'_pos hP'_pos
    have : NeZero M := ⟨hM_pos.ne'⟩
    let e0 : Fin P'.card ≃ P' := (Finset.equivFin P').symm
    let e : Fin M ≃ P' × P' :=
      (finProdFinEquiv (m := P'.card) (n := P'.card)).symm.trans (Equiv.prodCongr e0 e0)
    let w : Fin M → Word ι := fun k ↦ wf (e k).1.1 ++ wf (e k).2.1
    let u : Fin M → ℝ := fun k ↦ wordMap S (w k) 0
    have hρ2_pos : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    have hρ2_lt1 : ρ₀ ^ 2 < 1 := by nlinarith
    have hw_aff : ∀ k : Fin M, ∀ z : ℝ, wordMap S (w k) z = homAffineIFS (ρ₀ ^ 2) u k z := by
      intro k z
      dsimp only [w, u]
      rw [wordMap_append, Function.comp_apply, homAffineIFS_apply, wordMap_append,
        Function.comp_apply, haff' (e k).1.1 (e k).1.2 (wordMap S (wf (e k).2.1) z),
        haff' (e k).1.1 (e k).1.2 (wordMap S (wf (e k).2.1) 0), haff' (e k).2.1 (e k).2.2 z]
      ring
    have hosc := satisfiesOSC_neg_pair hsim P' wf hρ₀_pos hR_pos hmapsR haff' hsep e u hw_aff
    refine ⟨ρ₀ ^ 2, hρ2_pos, hρ2_lt1, M, inferInstance, u, w, hw_aff, ?_, ?_⟩
    · exact attractor_subset_of_wordMaps hsim hρ2_pos hρ2_lt1 u w hw_aff
    · have hlog_eq : Real.log (M : ℝ) / Real.log (1 / ρ₀ ^ 2) =
          Real.log (P'.card : ℝ) / Real.log (1 / ρ₀) := by
        have hM_cast : (M : ℝ) = (P'.card : ℝ) ^ (2 : ℕ) := by dsimp [M]; push_cast; ring
        have hinv_sq : 1 / ρ₀ ^ 2 = (1 / ρ₀) ^ (2 : ℕ) := by ring
        rw [hM_cast, hinv_sq, Real.log_pow, Real.log_pow]
        push_cast
        have hlog_ne : Real.log (1 / ρ₀) ≠ 0 :=
          (Real.log_pos ((one_lt_div hρ₀_pos).mpr hρ₀_lt1)).ne'
        field_simp [hlog_ne]
      exact (ENNReal.ofReal_le_ofReal (hdim_bd.trans_eq hlog_eq.symm)).trans
        (dimH_homAffineIFS_ge_of_osc hρ2_pos hρ2_lt1 u hosc)
  · let M : ℕ := P'.card
    have : NeZero M := ⟨hP'_pos.ne'⟩
    let e : Fin M ≃ P' := (Finset.equivFin P').symm
    let w : Fin M → Word ι := fun k ↦ wf (e k).1
    let u : Fin M → ℝ := fun k ↦ wordMap S (w k) 0
    have hw_aff : ∀ k : Fin M, ∀ z : ℝ, wordMap S (w k) z = homAffineIFS ρ₀ u k z := fun k z ↦ by
      dsimp only [w, u]
      have h1 := haff (e k).1 (e k).2 z
      simp only [↓reduceIte, one_mul] at h1
      rw [homAffineIFS_apply, h1]
      ring
    have hmaps_u : ∀ k : Fin M, MapsTo (homAffineIFS ρ₀ u k) (Icc (-R) R) (Icc (-R) R) :=
      fun k ↦ by
        have hfun : homAffineIFS ρ₀ u k = wordMap S (w k) := funext fun z ↦ (hw_aff k z).symm
        rw [hfun]
        exact wordMap_mapsTo_Icc hmapsR (w k)
    have hsep_u : ∀ i j : Fin M, i ≠ j → 2 * ρ₀ * R < |u i - u j| := fun i j hij ↦
      hsep (e i).1 (e i).2 (e j).1 (e j).2 fun h ↦ hij (e.injective (Subtype.ext h))
    refine ⟨ρ₀, hρ₀_pos, hρ₀_lt1, M, inferInstance, u, w, hw_aff, ?_, ?_⟩
    · exact attractor_subset_of_wordMaps hsim hρ₀_pos hρ₀_lt1 u w hw_aff
    · exact (ENNReal.ofReal_le_ofReal hdim_bd).trans
        (dimH_homAffineIFS_ge_of_separated hρ₀_pos hρ₀_lt1 u hR_pos hmaps_u hsep_u)

/-- **Homogeneous positive-orientation sub-IFS extraction**: for every finite 1D
contracting-similarity IFS $\{S_i\}_{i \in \iota}$ (with arbitrary overlaps and possibly
orientation-reversing maps) and every $0 < t < \dim_{\mathrm{H}}(K)$, there exists a finite
homogeneous positive-orientation sub-IFS $\{S_{w_k}(x) = \rho x + u_k\}_{k \in \mathrm{Fin}\, M}$
formed by words $w_k \in \iota^*$ whose attractor $E$ satisfies $E \subseteq K$ and
$\dim_{\mathrm{H}}(E) \ge t$. -/
theorem exists_homogeneous_pos_subIFS_of_lt_dimH
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    {t : ℝ} (ht0 : 0 < t)
    (ht : ENNReal.ofReal t <
      dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) :
    ∃ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (M : ℕ) (_ : NeZero M) (u : Fin M → ℝ)
      (w : Fin M → Word ι),
      (∀ k : Fin M, ∀ x : ℝ, wordMap S (w k) x = homAffineIFS ρ u k x) ∧
      let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
      let E : Set ℝ :=
        ((isHyperbolicIFSWith_of_isContractingSimilarity
          (isContractingSimilarity_homAffineIFS hρ0 hρ1 u)).attractor : Set ℝ)
      E ⊆ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ∧
      ENNReal.ofReal t ≤ dimH E := by
  classical
  let K : Set ℝ := ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)
  have hKc : IsCompact K :=
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  have hdim_eq : dimH K = Metric.upperBoxDim K := dimH_attractor_eq_upperBoxDim hsim
  have ht_box : ENNReal.ofReal t < Metric.upperBoxDim K := hdim_eq ▸ ht
  obtain ⟨t'nn, ht_lt_t', ht'_lt_box⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht_box
  have ht'0 : 0 < (t'nn : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_lt_coe.mp ((ENNReal.ofReal_pos.mpr ht0).trans ht_lt_t'))
  have htt' : t < (t'nn : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at ht_lt_t'
    exact (ENNReal.ofReal_lt_ofReal_iff ht'0).mp ht_lt_t'
  obtain ⟨R, hR1, hmapsR⟩ := exists_forward_invariant_box hsim
  have hR_pos : 0 < R := by linarith
  have hK_sub_R : K ⊆ Icc (-R) R := by
    dsimp only [K]
    rw [IsHyperbolicIFSWith.attractor_eq]
    exact attractor_subset_of_mapsTo (isHyperbolicIFS_of_isContractingSimilarity hsim)
      isClosed_Icc ⟨0, by linarith, by linarith⟩ hmapsR
  let rMin := Finset.univ.inf' Finset.univ_nonempty r
  let rMax := Finset.univ.sup' Finset.univ_nonempty r
  have hrMin_pos : 0 < rMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  have hrMax_lt1 : rMax < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).lt_one
  have hrMax_pos : 0 < rMax :=
    (hsim (Classical.arbitrary ι)).pos.trans_le (Finset.le_sup' r (Finset.mem_univ _))
  have hrMin_lt1 : rMin < 1 :=
    (Finset.inf'_le r (Finset.mem_univ (Classical.arbitrary ι))).trans_lt
      (hsim (Classical.arbitrary ι)).lt_one
  let A : ℝ := 2 * R / rMin
  have hA_gt1 : 1 < A := by
    dsimp [A]; rw [one_lt_div hrMin_pos]; linarith
  let c : ℝ := 1 / Real.log (1 / rMax)
  have hlog_inv_rMax : 0 < Real.log (1 / rMax) :=
    Real.log_pos ((one_lt_div hrMax_pos).mpr hrMax_lt1)
  have hc_pos : 0 < c := div_pos zero_lt_one hlog_inv_rMax
  let d : ℕ := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, hlog_bd⟩ :=
    exists_small_scale_log_bound htt' hA_gt1 hc_pos hd_pos
  obtain ⟨δ, hδ_pos, hδ_le, F, hFK, hF_sep, hF_card⟩ :=
    exists_separated_finset_of_lt_upperBoxDim hKc ht'_lt_box hδ₀_pos
  have hδ_lt1 : δ < 1 := hδ_le.trans_lt hδ₀_lt1
  let uThr : ℝ := δ / (2 * R)
  have hu_mem : uThr ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hδ_pos (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hpick : ∀ x ∈ F, ∃ w : Word ι,
      w ∈ stoppingWords r uThr ∧ x ∈ wordMap S w '' Icc (-R) R := fun x hxF ↦ by
    have hxK : x ∈ K := hFK hxF
    dsimp only [K] at hxK
    rw [← range_simCodingMap_eq_attractor hsim] at hxK
    obtain ⟨ω, rfl⟩ := hxK
    obtain ⟨w, ⟨hw_mem, hseq⟩, _⟩ :=
      existsUnique_stoppingWords_prefix (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
        ⟨hu_mem.1, hu_mem.2.le⟩ ω
    refine ⟨w, hw_mem, simCodingMap S (seqShift^[w.length] ω), hK_sub_R ?_, ?_⟩
    · dsimp only [K]; rw [← range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩
    · have hω_eq : seqAppendWord w (seqShift^[w.length] ω) = ω := by
        conv_lhs => rw [← hseq]
        simpa [length_seqRestrict] using seqAppendWord_seqRestrict_seqShift ω w.length
      conv_rhs => rw [← hω_eq, simCodingMap_seqAppendWord hsim]
  choose wf hwf_mem hwf_img using fun x : F ↦ hpick x.1 x.2
  have hAd_gt1 : 1 < A / δ := by rw [one_lt_div hδ_pos]; linarith
  have hlogAd_pos : 0 < Real.log (A / δ) := Real.log_pos hAd_gt1
  let L : ℕ := ⌊c * Real.log (A / δ)⌋₊
  have hlen_le : ∀ x : F, (wf x).length ≤ L := fun x ↦ by
    have hbd := wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
      ⟨hu_mem.1, hu_mem.2.le⟩ (hwf_mem x)
    have hpow := wordProd_le_pow_sup' (fun i ↦ (hsim i).pos.le) (wf x)
    have hlt : δ / A < rMax ^ (wf x).length := by
      have hrew : δ / A = rMin * uThr := by dsimp [A, uThr]; field_simp [hrMin_pos.ne', hR_pos.ne']
      exact (hrew ▸ hbd.1).trans_le hpow
    have hlog := Real.log_lt_log (div_pos hδ_pos (by linarith)) hlt
    rw [Real.log_pow] at hlog
    have hlog_inv : Real.log (δ / A) = -Real.log (A / δ) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at hlog
    have hlen_real : ((wf x).length : ℝ) ≤ c * Real.log (A / δ) := by
      dsimp [c]
      rw [one_div_mul_eq_div, le_div_iff₀ hlog_inv_rMax, one_div, Real.log_inv]
      linarith
    exact Nat.le_floor hlen_real
  have haff_each : ∀ x : F, ∃ b : Bool,
      ∀ z : ℝ, wordMap S (wf x) z =
        wordMap S (wf x) 0 + (if b then (1 : ℝ) else -1) * wordProd r (wf x) * z := fun x ↦ by
    obtain ⟨ε, hε, haff⟩ := IsContractingSimilarity.wordMap_eq_affine_real hsim (wf x)
    rcases hε with rfl | rfl
    · exact ⟨true, by simpa using haff⟩
    · exact ⟨false, by simpa using haff⟩
  choose bf hbf using haff_each
  let φ : F → Bool × (ι → Fin (L + 1)) := fun x ↦
    (bf x, fun i ↦ ⟨(wf x).count i, Nat.lt_succ_of_le ((List.count_le_length).trans (hlen_le x))⟩)
  obtain ⟨q₀, hq₀⟩ := exists_pigeonhole_fiber (Finset.univ : Finset F) φ
  let P' : Finset F := Finset.univ.filter fun x ↦ φ x = q₀
  have hcard_T : Fintype.card (Bool × (ι → Fin (L + 1))) = 2 * (L + 1) ^ d := by
    simp [d]
  have hP'_card_ge : (F.card : ℝ) ≤ (2 * ((L : ℝ) + 1) ^ d) * (P'.card : ℝ) := by
    have hF_univ : (Finset.univ : Finset F).card = F.card := Fintype.card_coe F
    rw [hF_univ, hcard_T] at hq₀
    push_cast at hq₀
    exact hq₀
  have hL1_le : (L : ℝ) + 1 ≤ c * Real.log (A / δ) + 1 := by
    have h1 : (L : ℝ) ≤ c * Real.log (A / δ) := Nat.floor_le (by positivity)
    linarith
  have hP'_pos_real : (0 : ℝ) < (P'.card : ℝ) := by
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := (Real.rpow_pos_of_pos hδ_pos _).trans hF_card
    have hdenom_pos : (0 : ℝ) < 2 * ((L : ℝ) + 1) ^ d := by positivity
    nlinarith
  have hP'_card_pos : 0 < P'.card := Nat.cast_pos.mp hP'_pos_real
  obtain ⟨x₀, hx₀P⟩ := Finset.card_pos.mp hP'_card_pos
  let ρ₀ : ℝ := wordProd r (wf x₀)
  have hρ₀_bd := wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    ⟨hu_mem.1, hu_mem.2.le⟩ (hwf_mem x₀)
  have hρ₀_pos : 0 < ρ₀ := wordProd_pos (fun i ↦ (hsim i).pos) (wf x₀)
  have hρ₀_le : ρ₀ ≤ δ / (2 * R) := hρ₀_bd.2
  have hρ₀_lt1 : ρ₀ < 1 := hρ₀_le.trans_lt hu_mem.2
  have hρ₀_gt : δ / A < ρ₀ := by
    have hrew : δ / A = rMin * uThr := by dsimp [A, uThr]; field_simp [hrMin_pos.ne', hR_pos.ne']
    exact hrew ▸ hρ₀_bd.1
  have hsame_prod : ∀ x ∈ P', wordProd r (wf x) = ρ₀ := fun x hx ↦ by
    have hqx : φ x = q₀ := (Finset.mem_filter.mp hx).2
    have hq0 : φ x₀ = q₀ := (Finset.mem_filter.mp hx₀P).2
    have hcnt : ∀ i : ι, (wf x).count i = (wf x₀).count i := fun i ↦ by
      have h1 := congrArg (fun p : Bool × (ι → Fin (L + 1)) ↦ (p.2 i).1) (hqx.trans hq0.symm)
      exact h1
    rw [wordProd_eq_prod_count, show ρ₀ = ∏ i : ι, (r i) ^ ((wf x₀).count i) from
      wordProd_eq_prod_count r (wf x₀)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hcnt i]
  have hsame_sign : ∀ x ∈ P', bf x = q₀.1 := fun x hx ↦
    congrArg Prod.fst (Finset.mem_filter.mp hx).2
  have hsep_centers : ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      2 * ρ₀ * R < |wordMap S (wf x) 0 - wordMap S (wf y) 0| := fun x hx y hy hxy ↦ by
    obtain ⟨ax, hax, hax_eq⟩ := hwf_img x
    obtain ⟨ay, hay, hay_eq⟩ := hwf_img y
    have hdx : dist (wordMap S (wf x) 0) x.1 ≤ δ := by
      rw [← hax_eq, IsContractingSimilarity.dist_wordMap hsim, hsame_prod x hx, Real.dist_eq,
        zero_sub, abs_neg]
      have hax_abs : |ax| ≤ R := abs_le.mpr hax
      have h2ρR : ρ₀ * R ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hρ₀_le hR_pos.le
        have hrew : δ / (2 * R) * R = δ / 2 := by field_simp [hR_pos.ne']
        linarith
      nlinarith
    have hdy : dist (wordMap S (wf y) 0) y.1 ≤ δ := by
      rw [← hay_eq, IsContractingSimilarity.dist_wordMap hsim, hsame_prod y hy, Real.dist_eq,
        zero_sub, abs_neg]
      have hay_abs : |ay| ≤ R := abs_le.mpr hay
      have h2ρR : ρ₀ * R ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hρ₀_le hR_pos.le
        have hrew : δ / (2 * R) * R = δ / 2 := by field_simp [hR_pos.ne']
        linarith
      nlinarith
    have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have h3δ : 3 * δ < dist x.1 y.1 := hF_sep x.1 x.2 y.1 y.2 hxy_val
    have htri1 := dist_triangle x.1 (wordMap S (wf x) 0) y.1
    have htri2 := dist_triangle (wordMap S (wf x) 0) (wordMap S (wf y) 0) y.1
    rw [dist_comm x.1 (wordMap S (wf x) 0)] at htri1
    rw [Real.dist_eq (wordMap S (wf x) 0) (wordMap S (wf y) 0)] at htri2
    have h2ρR_le : 2 * ρ₀ * R ≤ δ := by
      have := mul_le_mul_of_nonneg_right hρ₀_le (by positivity : (0 : ℝ) ≤ 2 * R)
      have hrew : δ / (2 * R) * (2 * R) = δ := by field_simp [hR_pos.ne']
      linarith
    linarith
  have hdim_bound : t ≤ Real.log (P'.card : ℝ) / Real.log (1 / ρ₀) := by
    have hlog_inv_ρ₀ : 0 < Real.log (1 / ρ₀) := Real.log_pos ((one_lt_div hρ₀_pos).mpr hρ₀_lt1)
    have hlog_inv_le : Real.log (1 / ρ₀) ≤ Real.log (A / δ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [one_div, inv_le_comm₀ hρ₀_pos (by positivity), inv_div]
      exact hρ₀_gt.le
    have hP'_ge_div :
        δ ^ (-(t'nn : ℝ)) / (2 * (c * Real.log (A / δ) + 1) ^ d) ≤ (P'.card : ℝ) := by
      have hpow_le : (2 * ((L : ℝ) + 1) ^ d) ≤ 2 * (c * Real.log (A / δ) + 1) ^ d := by
        gcongr
      have hpos1 : 0 < 2 * ((L : ℝ) + 1) ^ d := by positivity
      have hpos2 : 0 < 2 * (c * Real.log (A / δ) + 1) ^ d := by positivity
      calc δ ^ (-(t'nn : ℝ)) / (2 * (c * Real.log (A / δ) + 1) ^ d)
          ≤ δ ^ (-(t'nn : ℝ)) / (2 * ((L : ℝ) + 1) ^ d) :=
            div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hδ_pos _).le hpos1 hpow_le
        _ ≤ (F.card : ℝ) / (2 * ((L : ℝ) + 1) ^ d) :=
            div_le_div_of_nonneg_right hF_card.le hpos1.le
        _ ≤ (P'.card : ℝ) := (div_le_iff₀' hpos1).mpr hP'_card_ge
    have hlog_P' : t * Real.log (A / δ) ≤ Real.log (P'.card : ℝ) := by
      have h1 := Real.log_le_log
        (div_pos (Real.rpow_pos_of_pos hδ_pos _) (by positivity)) hP'_ge_div
      rw [Real.log_div (Real.rpow_pos_of_pos hδ_pos _).ne' (by positivity),
        Real.log_rpow hδ_pos] at h1
      have hneg : -(t'nn : ℝ) * Real.log δ = (t'nn : ℝ) * Real.log (1 / δ) := by
        rw [one_div, Real.log_inv]; ring
      rw [hneg] at h1
      exact (hlog_bd δ hδ_pos hδ_le).trans h1
    rw [le_div_iff₀ hlog_inv_ρ₀]
    exact (mul_le_mul_of_nonneg_left hlog_inv_le ht0.le).trans hlog_P'
  refine exists_hom_pos_subIFS_of_fiber hsim P' hP'_card_pos wf q₀.1 hρ₀_pos hρ₀_lt1 hR_pos hmapsR
    (fun x hx z ↦ ?_) hsep_centers hdim_bound
  have h1 := hbf x z
  rwa [hsame_sign x hx, hsame_prod x hx] at h1

end SubIFSExtraction

end PaperLib.Dynamics

end
