module

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import PaperLib.InformationTheory.GeneralizedHammingWeight.WeiDuality

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# $r$-MDS Linear Codes

This module formalizes $r$-MDS linear codes (`TauCeti.LinearCode.IsRMDS`, introduced by Tsfasman
and Vlăduţ in 1995), which generalize Maximum Distance Separable (`IsMDS`) codes to higher weights
in Victor K. Wei's generalized Hamming weight hierarchy: a linear code $\mathcal{C}$ of length $n$
and dimension $k$ is $r$-MDS ($1 \le r \le k$) if $d_r(\mathcal{C}) = n - k + r$.

## Main declarations

* `TauCeti.LinearCode.IsRMDS`, `TauCeti.LinearCode.isRMDS_def`, `TauCeti.LinearCode.isRMDS_iff`,
  `TauCeti.LinearCode.IsRMDS.one_le`, `TauCeti.LinearCode.IsRMDS.le_finrank`,
  `TauCeti.LinearCode.IsRMDS.generalizedHammingWeight_eq`,
  `TauCeti.LinearCode.IsRMDS.finrank_pos`, `TauCeti.LinearCode.IsRMDS.ne_bot`,
  `TauCeti.LinearCode.IsRMDS.finrank_add_generalizedHammingWeight`: definition and basic
  projections for $r$-MDS linear codes.
* `TauCeti.LinearCode.isMDS_iff_isRMDS_one`, `TauCeti.LinearCode.IsRMDS.of_isMDS`,
  `TauCeti.LinearCode.IsRMDS.mono`, `TauCeti.LinearCode.isRMDS_finrank_iff_subcodeSupport_eq_univ`,
  `TauCeti.LinearCode.isRMDS_top`: equivalence with `IsMDS` at $r = 1$, upward monotonicity across
  $1 \le r \le s \le k$, full-support equivalence at $r = k$, and ambient-space $r$-MDS optimality.
* `TauCeti.LinearCode.isRMDS_iff_forall_finrank_shorten_lt`,
  `TauCeti.LinearCode.isRMDS_iff_forall_puncture_eq_top`,
  `TauCeti.LinearCode.isRMDS_iff_linearIndepOn_col_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.isRMDS_euclideanDual_iff_linearIndepOn_col_of_isParityCheckMatrix`,
  `TauCeti.LinearCode.isRMDS_iff_le_generalizedHammingWeight_one_euclideanDual`,
  `TauCeti.LinearCode.isRMDS_iff_le_hammingMinDist_euclideanDual`,
  `TauCeti.LinearCode.isRMDS_euclideanDual_iff_le_hammingMinDist`: shortening, puncturing,
  generator/parity-check column independence, and Tsfasman–Vlăduţ dual minimum-distance
  characterizations.
* `TauCeti.LinearCode.not_isRMDS_binaryHammingCode_three_one`,
  `TauCeti.LinearCode.isRMDS_binaryHammingCode_three_two`,
  `TauCeti.LinearCode.isRMDS_binaryHammingCode_three_three`,
  `TauCeti.LinearCode.isRMDS_binaryHammingCode_three_four`,
  `TauCeti.LinearCode.not_isRMDS_binaryHammingCode_four_two`,
  `TauCeti.LinearCode.not_isRMDS_binaryHammingCode_four_one`: non-vacuity and non-tautology
  witnesses on binary Hamming codes (`[7, 4, 3]_2` and `[15, 11, 3]_2`).
-/

public section

namespace TauCeti.LinearCode

open TauCeti

/-! ### Definition and basic properties of $r$-MDS codes -/

section Basic

variable {F ι : Type*} [Field F] [Fintype ι]

/-- A linear code $C \le (\iota \to F)$ of finite length $n = |\iota|$ and dimension
$k = \mathrm{finrank}_F(C)$ is **$r$-MDS** (`IsRMDS C r`, Tsfasman--Vlăduţ 1995) if
$1 \le r \le k$ and its $r$-th generalized Hamming weight attains equality in the generalized
Singleton bound: $d_r(C) = n - k + r$. -/
def IsRMDS (C : LinearCode F ι) (r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ Module.finrank F C ∧
    generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r

/-- Defining conjunction for `IsRMDS`. -/
theorem isRMDS_def (C : LinearCode F ι) (r : ℕ) :
    IsRMDS C r ↔
      1 ≤ r ∧ r ≤ Module.finrank F C ∧
        generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r :=
  Iff.rfl

/-- Characterization of `IsRMDS C r`. -/
@[simp, grind =]
theorem isRMDS_iff (C : LinearCode F ι) (r : ℕ) :
    IsRMDS C r ↔
      1 ≤ r ∧ r ≤ Module.finrank F C ∧
        generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r :=
  Iff.rfl

/-- If `C` is `r`-MDS, then `1 ≤ r`. -/
theorem IsRMDS.one_le {C : LinearCode F ι} {r : ℕ} (h : IsRMDS C r) : 1 ≤ r :=
  h.1

/-- If `C` is `r`-MDS, then `r ≤ Module.finrank F C`. -/
theorem IsRMDS.le_finrank {C : LinearCode F ι} {r : ℕ} (h : IsRMDS C r) :
    r ≤ Module.finrank F C :=
  h.2.1

/-- If `C` is `r`-MDS, then `generalizedHammingWeight C r = Fintype.card ι - finrank F C + r`. -/
theorem IsRMDS.generalizedHammingWeight_eq {C : LinearCode F ι} {r : ℕ} (h : IsRMDS C r) :
    generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r :=
  h.2.2

/-- Every `r`-MDS code has positive dimension. -/
theorem IsRMDS.finrank_pos {C : LinearCode F ι} {r : ℕ} (h : IsRMDS C r) :
    0 < Module.finrank F C :=
  lt_of_lt_of_le Nat.zero_lt_one (h.one_le.trans h.le_finrank)

/-- Every `r`-MDS code is nonzero (`≠ ⊥`). -/
theorem IsRMDS.ne_bot {C : LinearCode F ι} {r : ℕ} (h : IsRMDS C r) : C ≠ ⊥ := by
  intro hbot
  have hpos := h.finrank_pos
  subst hbot
  simp at hpos

/-- Additive form `Module.finrank F C + generalizedHammingWeight C r = Fintype.card ι + r` for an
`r`-MDS code. -/
theorem IsRMDS.finrank_add_generalizedHammingWeight {C : LinearCode F ι} {r : ℕ}
    (h : IsRMDS C r) :
    Module.finrank F C + generalizedHammingWeight C r = Fintype.card ι + r := by
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have heq := h.generalizedHammingWeight_eq
  omega

/-- The zero code `⊥` is never `r`-MDS. -/
theorem not_isRMDS_bot (r : ℕ) : ¬ IsRMDS (⊥ : LinearCode F ι) r :=
  fun h ↦ h.ne_bot rfl

/-- No linear code is `0`-MDS. -/
theorem not_isRMDS_zero (C : LinearCode F ι) : ¬ IsRMDS C 0 :=
  fun h ↦ by have := h.one_le; omega

/-- A nonzero linear code `C` is MDS if and only if it is `1`-MDS. -/
theorem isMDS_iff_isRMDS_one [DecidableEq F] {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔ IsRMDS C 1 := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [isMDS_iff_of_ne_bot hC, isRMDS_iff, generalizedHammingWeight_one_eq_hammingMinDist hC]
  omega

/-- Every MDS code is `r`-MDS for all `1 ≤ r ≤ Module.finrank F C`. -/
theorem IsRMDS.of_isMDS [DecidableEq F] {C : LinearCode F ι} (hMDS : IsMDS C)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) : IsRMDS C r :=
  ⟨hr1, hr, generalizedHammingWeight_eq_of_isMDS hMDS hr1 hr⟩

omit [Fintype ι] in
private lemma generalizedHammingWeight_add_le_of_le [Finite ι] (C : LinearCode F ι)
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ Module.finrank F C) :
    generalizedHammingWeight C r + (s - r) ≤ generalizedHammingWeight C s := by
  induction s with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · simp
    · have hrs' : r ≤ s := by omega
      have hprev := ih hrs' (by omega)
      have hstep := generalizedHammingWeight_lt_succ C hs
      omega

/-- Upward monotonicity of the `r`-MDS property: if `IsRMDS C r` and `r ≤ s` and
`s ≤ Module.finrank F C`, then `IsRMDS C s`. -/
theorem IsRMDS.mono {C : LinearCode F ι} {r s : ℕ}
    (hr : IsRMDS C r) (hrs : r ≤ s) (hs : s ≤ Module.finrank F C) : IsRMDS C s := by
  refine ⟨hr.one_le.trans hrs, hs, le_antisymm ?_ ?_⟩
  · exact generalizedHammingWeight_le_card_sub_finrank_add C hs
  · have hstep := generalizedHammingWeight_add_le_of_le C hrs hs
    have hreq := hr.generalizedHammingWeight_eq
    omega

/-- A nonzero linear code `C` (`1 ≤ Module.finrank F C`) is `k`-MDS (`k = Module.finrank F C`) if
and only if `C` has full coordinate support (`subcodeSupport C = Set.univ`). -/
theorem isRMDS_finrank_iff_subcodeSupport_eq_univ {C : LinearCode F ι}
    (hC : 1 ≤ Module.finrank F C) :
    IsRMDS C (Module.finrank F C) ↔ subcodeSupport C = Set.univ := by
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [isRMDS_iff, ← generalizedHammingWeight_finrank_eq_card_iff C]
  omega

/-- Over a nonempty finite coordinate set, the ambient word space `⊤ : LinearCode F ι` is `r`-MDS
for every `1 ≤ r ≤ Fintype.card ι`. -/
theorem isRMDS_top [Nonempty ι] {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card ι) :
    IsRMDS (⊤ : LinearCode F ι) r := by
  have _ : Nonempty ι := inferInstance
  have hfin : Module.finrank F (⊤ : LinearCode F ι) = Fintype.card ι := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
  have hr' : r ≤ Module.finrank F (⊤ : LinearCode F ι) := hfin ▸ hr
  refine ⟨hr1, hr', le_antisymm ?_ ?_⟩
  · simpa [hfin] using generalizedHammingWeight_le_card_sub_finrank_add (⊤ : LinearCode F ι) hr'
  · simpa [hfin] using le_generalizedHammingWeight_self (⊤ : LinearCode F ι) hr'

end Basic

/-! ### Shortening, puncturing, generator-column, and dual characterizations -/

private lemma puncture_eq_top_iff_linearIndepOn_col {F ι κ : Type*} [Field F] [Finite ι]
    [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (T : Set ι) :
    puncture C T = ⊤ ↔ LinearIndepOn F G.col T := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite T
  let M : Matrix κ T F := G.submatrix id Subtype.val
  have hrange_eq : LinearMap.range M.vecMulLinear = puncture C T := by
    ext y
    rw [LinearMap.mem_range, mem_puncture]
    rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_def] at hG
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨G.vecMul a, hG ▸ LinearMap.mem_range_self G.vecMulLinear a, fun i ↦ ?_⟩
      simp [M, Matrix.vecMul_apply, dotProduct]
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp (hG ▸ hx)
      refine ⟨a, funext fun i ↦ ?_⟩
      simpa [M, Matrix.vecMul_apply, dotProduct] using hxy i
  rw [← hrange_eq]
  have htop_iff : LinearMap.range M.vecMulLinear = ⊤ ↔ M.rank = Fintype.card T := by
    constructor
    · intro hr
      rw [Matrix.rank_eq_finrank_span_row, ← Matrix.generatedBy_eq_span_rows,
        Matrix.generatedBy_def, hr, finrank_top, Module.finrank_fintype_fun_eq_card]
    · intro hr
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.generatedBy_def, Matrix.generatedBy_eq_span_rows,
        ← Matrix.rank_eq_finrank_span_row, hr, Module.finrank_fintype_fun_eq_card]
  rw [htop_iff, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
  have hcol : (Matrix.transpose M).row = fun i : T ↦ G.col i := rfl
  rw [hcol]
  change (Module.finrank F (Submodule.span F (Set.range fun i : T ↦ G.col i)) = Fintype.card T) ↔
    LinearIndependent F (fun i : T ↦ G.col i)
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

section Characterizations

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Shortening characterization of `r`-MDS codes: for `1 ≤ r ≤ Module.finrank F C`, `C` is `r`-MDS
if and only if every shortening of `C` to `Fintype.card ι - Module.finrank F C + r - 1`
coordinates has dimension strictly less than `r`. -/
theorem isRMDS_iff_forall_finrank_shorten_lt {C : LinearCode F ι} {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    IsRMDS C r ↔
      ∀ S : Set ι, S.ncard = Fintype.card ι - Module.finrank F C + r - 1 →
        Module.finrank F (shorten C S) < r := by
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hs_le : Fintype.card ι - Module.finrank F C + r - 1 ≤ Fintype.card ι := by omega
  have hub := generalizedHammingWeight_le_card_sub_finrank_add C hr
  rw [isRMDS_iff]
  have heq : (generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r) ↔
      ¬ generalizedHammingWeight C r ≤ Fintype.card ι - Module.finrank F C + r - 1 := by
    omega
  rw [heq, generalizedHammingWeight_le_iff_exists_shorten hr hs_le]
  push Not
  simp only [hr1, hr, true_and]

/-- Puncturing characterization of `r`-MDS codes: for `1 ≤ r ≤ Module.finrank F C`, `C` is `r`-MDS
if and only if puncturing `C` to any `Module.finrank F C - r + 1` coordinates yields `⊤`. -/
theorem isRMDS_iff_forall_puncture_eq_top {C : LinearCode F ι} {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    IsRMDS C r ↔
      ∀ T : Set ι, T.ncard = Module.finrank F C - r + 1 → puncture C T = ⊤ := by
  rw [isRMDS_iff_forall_finrank_shorten_lt hr1 hr]
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hpoint : ∀ T : Set ι, T.ncard = Module.finrank F C - r + 1 →
      (puncture C T = ⊤ ↔ Module.finrank F (shorten C Tᶜ) < r) := by
    intro T hT
    classical
    let _ := Fintype.ofFinite T
    have hrn := finrank_puncture_add_finrank_shorten_compl C T
    have htop_dim : Module.finrank F (T → F) = Module.finrank F C - r + 1 := by
      rw [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, hT]
    have hp_le : Module.finrank F (puncture C T) ≤ Module.finrank F C - r + 1 := by
      simpa [htop_dim] using Submodule.finrank_le (puncture C T)
    constructor
    · intro hp
      rw [hp, finrank_top, htop_dim] at hrn
      omega
    · intro hlt
      apply Submodule.eq_top_of_finrank_eq
      rw [htop_dim]
      omega
  constructor
  · intro h T hT
    have hTc : Tᶜ.ncard = Fintype.card ι - Module.finrank F C + r - 1 := by
      have hsum := Set.ncard_add_ncard_compl T
      rw [Nat.card_eq_fintype_card, hT] at hsum
      omega
    exact (hpoint T hT).mpr (h Tᶜ hTc)
  · intro h S hS
    have hSc : Sᶜ.ncard = Module.finrank F C - r + 1 := by
      have hsum := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, hS] at hsum
      omega
    have hp := h Sᶜ hSc
    rw [hpoint Sᶜ hSc, compl_compl] at hp
    exact hp

/-- **Generator-matrix column criterion for $r$-MDS codes** (Tsfasman--Vlăduţ 1995): given any
generator matrix `G` of a linear code `C` and `1 ≤ r ≤ Module.finrank F C`, `C` is `r`-MDS if and
only if every `Module.finrank F C - r + 1` columns of `G` are linearly independent over `F`. -/
theorem isRMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    IsRMDS C r ↔
      ∀ T : Set ι, T.ncard = Module.finrank F C - r + 1 → LinearIndepOn F G.col T := by
  rw [isRMDS_iff_forall_puncture_eq_top hr1 hr]
  exact forall₂_congr fun T _ ↦ puncture_eq_top_iff_linearIndepOn_col hG T

/-- **Parity-check column criterion for $r$-MDS dual codes**: given any parity-check matrix `H` of a
linear code `C` and `1 ≤ r ≤ Module.finrank F (Submodule.euclideanDual C)`, the Euclidean dual
`Submodule.euclideanDual C` is `r`-MDS if and only if every
`Fintype.card ι - Module.finrank F C - r + 1` columns of `H` are linearly independent over `F`. -/
theorem isRMDS_euclideanDual_iff_linearIndepOn_col_of_isParityCheckMatrix
    {ρ : Type*} [Finite ρ] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F (Submodule.euclideanDual C)) :
    IsRMDS (Submodule.euclideanDual C) r ↔
      ∀ T : Set ι, T.ncard = Fintype.card ι - Module.finrank F C - r + 1 →
        LinearIndepOn F H.col T := by
  let _ := Fintype.ofFinite ρ
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  have hdim : Module.finrank F (Submodule.euclideanDual C) = Fintype.card ι - Module.finrank F C :=
    by omega
  have hG : LinearCode.IsGeneratorMatrix (Submodule.euclideanDual C) H :=
    LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH
  simpa only [hdim] using
    isRMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hG hr1 hr

private lemma le_gapNumber (D : LinearCode F ι) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ Fintype.card ι - Module.finrank F D) :
    j ≤ gapNumber D j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact (mem_gapFinset.mp (gapNumber_mem_gapFinset D le_rfl hj)).1
    · have hprev := ih hjpos (by omega)
      have hlt := gapNumber_strictMonoOn D hjpos (by omega : j < j + 1) hj
      omega

private lemma gapNumber_eq_self_iff_le_generalizedHammingWeight_one (D : LinearCode F ι)
    (hD : 1 ≤ Module.finrank F D) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι - Module.finrank F D) :
    gapNumber D m = m ↔ m + 1 ≤ generalizedHammingWeight D 1 := by
  have hm_card : m ≤ Fintype.card ι := by omega
  constructor
  · intro hgm
    by_contra hlt
    push Not at hlt
    let d := generalizedHammingWeight D 1
    have hd1 : 1 ≤ d := one_le_generalizedHammingWeight D le_rfl hD
    have hd_icc : d ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hd1, by omega⟩
    have himg_sub : (Finset.Icc 1 m).image (gapNumber D) ⊆ Finset.Icc 1 m := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_Icc.mpr
        ⟨(mem_gapFinset.mp (gapNumber_mem_gapFinset D hj.1 (by omega))).1, ?_⟩
      rcases eq_or_lt_of_le hj.2 with rfl | hjm
      · exact hgm.le
      · exact (gapNumber_strictMonoOn D hj.1 hjm hm).le.trans hgm.le
    have himg_card : ((Finset.Icc 1 m).image (gapNumber D)).card = (Finset.Icc 1 m).card := by
      rw [Finset.card_image_of_injOn]
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      rcases lt_trichotomy i j with hlt' | rfl | hgt'
      · exact absurd hij (gapNumber_strictMonoOn D hi.1 hlt' (by omega)).ne
      · rfl
      · exact absurd hij (gapNumber_strictMonoOn D hj.1 hgt' (by omega)).ne'
    have himg_eq : (Finset.Icc 1 m).image (gapNumber D) = Finset.Icc 1 m :=
      Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    rw [← himg_eq] at hd_icc
    rcases Finset.mem_image.mp hd_icc with ⟨j, hj, hjd⟩
    rw [Finset.mem_Icc] at hj
    have hd_gap : d ∈ gapFinset D := hjd ▸ gapNumber_mem_gapFinset D hj.1 (by omega)
    have hd_ghw : d ∈ ghwFinset D := mem_ghwFinset.mpr ⟨1, le_rfl, hD, rfl⟩
    exact (mem_gapFinset.mp hd_gap).2.2 hd_ghw
  · intro hd1
    have hle := le_gapNumber D hm1 hm
    by_contra hne
    have hlt : m < gapNumber D m := lt_of_le_of_ne hle (Ne.symm hne)
    have hicc_sub : Finset.Icc 1 m ⊆ (Finset.Icc 1 (m - 1)).image (gapNumber D) := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hx_not_ghw : x ∉ ghwFinset D := by
        intro hx_ghw
        rcases mem_ghwFinset.mp hx_ghw with ⟨i, hi1, hiD, rfl⟩
        rcases eq_or_lt_of_le hi1 with rfl | hi_gt
        · omega
        · have hlt_d := generalizedHammingWeight_strictMonoOn D hi_gt hiD
          omega
      have hx_gap : x ∈ gapFinset D := mem_gapFinset.mpr ⟨hx.1, hx.2.trans hm_card, hx_not_ghw⟩
      rw [← image_gapNumber_eq_gapFinset D] at hx_gap
      rcases Finset.mem_image.mp hx_gap with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, ?_⟩, rfl⟩
      by_contra hjm
      have hmj : m ≤ j := by omega
      rcases eq_or_lt_of_le hmj with rfl | hmj_lt
      · omega
      · have hgt := gapNumber_strictMonoOn D hm1 hmj_lt hj.2
        omega
    have hcard := (Finset.card_le_card hicc_sub).trans Finset.card_image_le
    simp only [Nat.card_Icc] at hcard
    omega

/-- **Tsfasman--Vlăduţ dual GHW characterization of $r$-MDS codes**: for any proper linear code
`C ≠ ⊤` and `1 ≤ r ≤ Module.finrank F C`, `C` is `r`-MDS if and only if
`Module.finrank F C - r + 2 ≤ generalizedHammingWeight (Submodule.euclideanDual C) 1`. -/
theorem isRMDS_iff_le_generalizedHammingWeight_one_euclideanDual
    {C : LinearCode F ι} (hC : C ≠ ⊤) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    IsRMDS C r ↔
      Module.finrank F C - r + 2 ≤ generalizedHammingWeight (Submodule.euclideanDual C) 1 := by
  have hdual_ne : Submodule.euclideanDual C ≠ ⊥ := by
    intro hbot
    apply hC
    simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
      congrArg Submodule.euclideanDual hbot
  have _ : Nontrivial (Submodule.euclideanDual C) := Submodule.nontrivial_iff_ne_bot.mpr hdual_ne
  have hdual_pos : 1 ≤ Module.finrank F (Submodule.euclideanDual C) := Module.finrank_pos
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_compl : Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) =
      Module.finrank F C := by
    omega
  let m := Module.finrank F C - r + 1
  have hm1 : 1 ≤ m := by omega
  have hm : m ≤ Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) := by
    rw [hdual_compl]
    omega
  have hwei := generalizedHammingWeight_add_gapNumber_euclideanDual C hr1 hr
  have hgap_iff := gapNumber_eq_self_iff_le_generalizedHammingWeight_one
    (Submodule.euclideanDual C) hdual_pos hm1 hm
  have hadd : m + 1 = Module.finrank F C - r + 2 := by omega
  rw [isRMDS_iff, hadd, ← hgap_iff]
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by omega
  have heq : (generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r) ↔
      gapNumber (Submodule.euclideanDual C) m = m := by
    dsimp only [m]
    omega
  simp only [hr1, hr, true_and, heq]

/-- **Tsfasman--Vlăduţ dual minimum-distance characterization of $r$-MDS codes**: for any proper
linear code `C ≠ ⊤` and `1 ≤ r ≤ Module.finrank F C`, `C` is `r`-MDS if and only if
`Module.finrank F C - r + 2 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist`. -/
theorem isRMDS_iff_le_hammingMinDist_euclideanDual [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊤) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    IsRMDS C r ↔
      Module.finrank F C - r + 2 ≤
        (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist := by
  have hdual_ne : Submodule.euclideanDual C ≠ ⊥ := by
    intro hbot
    apply hC
    simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
      congrArg Submodule.euclideanDual hbot
  rw [isRMDS_iff_le_generalizedHammingWeight_one_euclideanDual hC hr1 hr,
    generalizedHammingWeight_one_eq_hammingMinDist hdual_ne]

/-- **Dual $r$-MDS minimum-distance characterization** (Tsfasman--Vlăduţ 1995): for any nonzero
linear code `C ≠ ⊥` and `1 ≤ r ≤ Module.finrank F (Submodule.euclideanDual C)`, the Euclidean
dual `Submodule.euclideanDual C` is `r`-MDS if and only if
`Fintype.card ι - Module.finrank F C - r + 2 ≤ (C : Set (ι → F)).hammingMinDist`. -/
theorem isRMDS_euclideanDual_iff_le_hammingMinDist [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F (Submodule.euclideanDual C)) :
    IsRMDS (Submodule.euclideanDual C) r ↔
      Fintype.card ι - Module.finrank F C - r + 2 ≤ (C : Set (ι → F)).hammingMinDist := by
  have hdual_top : Submodule.euclideanDual C ≠ ⊤ := by
    intro htop
    apply hC
    simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_top_eq_bot] using
      congrArg Submodule.euclideanDual htop
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual C
  have hdim_dual : Module.finrank F (Submodule.euclideanDual C) =
      Fintype.card ι - Module.finrank F C := by
    omega
  simpa only [Submodule.euclideanDual_euclideanDual, hdim_dual] using
    isRMDS_iff_le_hammingMinDist_euclideanDual hdual_top hr1 hr

end Characterizations

/-! ### Intended-domain witnesses on binary Hamming codes -/

section BinaryHammingWitnesses

local instance instFactPrimeTwoRMDS : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma sum_hammingNorm_pair_zmod_two {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm x + hammingNorm y + hammingNorm (x + y) =
      2 * (Function.support x ∪ Function.support y).ncard := by
  classical
  have hsub : (Function.support x ∪ Function.support y).ncard =
      (Finset.univ.filter fun i : ι ↦ x i ≠ 0 ∨ y i ≠ 0).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [Function.mem_support]
  rw [hsub, hammingNorm, hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  have hpt : ∀ a b : ZMod 2,
      ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0)) =
        2 * (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) := by
    decide
  exact hpt (x i) (y i)

private lemma five_le_ncard_subcodeSupport_of_finrank_two {ι : Type*} [Fintype ι]
    {C D : LinearCode (ZMod 2) ι}
    (hmin : ∀ c ∈ C, c ≠ 0 → 3 ≤ hammingNorm c)
    (hDC : D ≤ C) (hdim : Module.finrank (ZMod 2) D = 2) :
    5 ≤ (subcodeSupport D).ncard := by
  obtain ⟨u, hu0⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank (ZMod 2) D)
  have hu_ne : (u : ι → ZMod 2) ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have hspan_lt : Submodule.span (ZMod 2) ({(u : ι → ZMod 2)} : Set (ι → ZMod 2)) < D := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u.2)) fun heq ↦ ?_
    have h1 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ({(u : ι → ZMod 2)} : Set (ι → ZMod 2))) = 1 :=
      finrank_span_singleton hu_ne
    rw [heq, hdim] at h1
    omega
  obtain ⟨y, hyD, hy_not⟩ := IsConcreteLE.exists_of_lt hspan_lt
  have hy_ne : y ≠ 0 := fun h ↦ hy_not (h ▸ Submodule.zero_mem _)
  have huy_ne : (u : ι → ZMod 2) + y ≠ 0 := by
    intro hsum
    apply hy_not
    have hy_eq : y = (u : ι → ZMod 2) := by
      ext i
      have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have hpt : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact hpt ((u : ι → ZMod 2) i) (y i) hi
    rw [hy_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hu_wt : 3 ≤ hammingNorm (u : ι → ZMod 2) := hmin u.1 (hDC u.2) hu_ne
  have hy_wt : 3 ≤ hammingNorm y := hmin y (hDC hyD) hy_ne
  have huy_wt : 3 ≤ hammingNorm ((u : ι → ZMod 2) + y) :=
    hmin ((u : ι → ZMod 2) + y) (C.add_mem (hDC u.2) (hDC hyD)) huy_ne
  have hsum := sum_hammingNorm_pair_zmod_two (u : ι → ZMod 2) y
  have hsupp_sub : Function.support (u : ι → ZMod 2) ∪ Function.support y ⊆ subcodeSupport D :=
    Set.union_subset (support_subset_subcodeSupport u.2) (support_subset_subcodeSupport hyD)
  have hsupp_card : (Function.support (u : ι → ZMod 2) ∪ Function.support y).ncard ≤
      (subcodeSupport D).ncard :=
    Set.ncard_le_ncard hsupp_sub
  omega

/-- Negative witness on the `[7, 4, 3]_2` binary Hamming code: `binaryHammingCode 3` is **not**
`1`-MDS (since $d_1(\mathcal{H}_3) = 3 \ne 7 - 4 + 1 = 4$). -/
theorem not_isRMDS_binaryHammingCode_three_one : ¬ IsRMDS (binaryHammingCode 3) 1 := by
  intro h
  have heq := h.generalizedHammingWeight_eq
  have hd1 : generalizedHammingWeight (binaryHammingCode 3) 1 = 3 := by
    rw [generalizedHammingWeight_one_eq_hammingMinDist (binaryHammingCode_ne_bot (by decide)),
      hammingMinDist_binaryHammingCode (by decide)]
  have hcard : Fintype.card (NonzeroBitVec 3) = 7 := card_nonzeroBitVec 3
  have hfin : Module.finrank (ZMod 2) (binaryHammingCode 3) = 4 := finrank_binaryHammingCode 3
  omega

/-- Positive `2`-MDS witness on the `[7, 4, 3]_2` binary Hamming code: `binaryHammingCode 3` is
`2`-MDS ($d_2(\mathcal{H}_3) = 5 = 7 - 4 + 2$). -/
theorem isRMDS_binaryHammingCode_three_two : IsRMDS (binaryHammingCode 3) 2 := by
  have hcard : Fintype.card (NonzeroBitVec 3) = 7 := card_nonzeroBitVec 3
  have hfin : Module.finrank (ZMod 2) (binaryHammingCode 3) = 4 := finrank_binaryHammingCode 3
  have hr : 2 ≤ Module.finrank (ZMod 2) (binaryHammingCode 3) := by omega
  refine ⟨by decide, hr, le_antisymm ?_ ?_⟩
  · simpa [hcard, hfin] using
      generalizedHammingWeight_le_card_sub_finrank_add (binaryHammingCode 3) hr
  · rw [hcard, hfin, le_generalizedHammingWeight_iff hr]
    intro D hDC hdim
    exact five_le_ncard_subcodeSupport_of_finrank_two
      (fun c hc hc0 ↦ three_le_hammingNorm_of_mem_binaryHammingCode hc hc0) hDC hdim

/-- Positive `3`-MDS witness on the `[7, 4, 3]_2` binary Hamming code: `binaryHammingCode 3` is
`3`-MDS ($d_3(\mathcal{H}_3) = 6 = 7 - 4 + 3$). -/
theorem isRMDS_binaryHammingCode_three_three : IsRMDS (binaryHammingCode 3) 3 :=
  isRMDS_binaryHammingCode_three_two.mono (by decide) (by simp)

/-- Positive `4`-MDS witness on the `[7, 4, 3]_2` binary Hamming code: `binaryHammingCode 3` is
`4`-MDS ($d_4(\mathcal{H}_3) = 7 = 7 - 4 + 4$). -/
theorem isRMDS_binaryHammingCode_three_four : IsRMDS (binaryHammingCode 3) 4 :=
  isRMDS_binaryHammingCode_three_two.mono (by decide) (by simp)

/-- Negative `2`-MDS witness on the `[15, 11, 3]_2` binary Hamming code: `binaryHammingCode 4` is
**not** `2`-MDS (exhibiting an explicit $2$-dimensional subcode supported on $5$ coordinates,
whereas $2$-MDS requires $d_2(\mathcal{H}_4) = 15 - 11 + 2 = 6$). -/
theorem not_isRMDS_binaryHammingCode_four_two : ¬ IsRMDS (binaryHammingCode 4) 2 := by
  intro h
  have hcard : Fintype.card (NonzeroBitVec 4) = 15 := card_nonzeroBitVec 4
  have hfin : Module.finrank (ZMod 2) (binaryHammingCode 4) = 11 := finrank_binaryHammingCode 4
  have hd2_eq : generalizedHammingWeight (binaryHammingCode 4) 2 = 6 := by
    have heq := h.generalizedHammingWeight_eq
    omega
  let e₀ : Fin 4 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 4 → ZMod 2 := Pi.single 1 1
  let e₂ : Fin 4 → ZMod 2 := Pi.single 2 1
  let v₁ : NonzeroBitVec 4 := ⟨e₀, by decide⟩
  let v₂ : NonzeroBitVec 4 := ⟨e₁, by decide⟩
  let v₃ : NonzeroBitVec 4 := ⟨e₀ + e₁, by decide⟩
  let v₄ : NonzeroBitVec 4 := ⟨e₂, by decide⟩
  let v₅ : NonzeroBitVec 4 := ⟨e₀ + e₂, by decide⟩
  have ne_of_val : ∀ a b : NonzeroBitVec 4, a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h hab ↦ h (congrArg Subtype.val hab)
  have hv12 : v₁ ≠ v₂ := ne_of_val _ _ (by decide)
  have hv13 : v₁ ≠ v₃ := ne_of_val _ _ (by decide)
  have hv14 : v₁ ≠ v₄ := ne_of_val _ _ (by decide)
  have hv15 : v₁ ≠ v₅ := ne_of_val _ _ (by decide)
  have hv23 : v₂ ≠ v₃ := ne_of_val _ _ (by decide)
  have hv24 : v₂ ≠ v₄ := ne_of_val _ _ (by decide)
  have hv25 : v₂ ≠ v₅ := ne_of_val _ _ (by decide)
  have hv34 : v₃ ≠ v₄ := ne_of_val _ _ (by decide)
  have hv35 : v₃ ≠ v₅ := ne_of_val _ _ (by decide)
  have hv45 : v₄ ≠ v₅ := ne_of_val _ _ (by decide)
  let c₁ : NonzeroBitVec 4 → ZMod 2 := Pi.single v₁ 1 + Pi.single v₂ 1 + Pi.single v₃ 1
  let c₂ : NonzeroBitVec 4 → ZMod 2 := Pi.single v₁ 1 + Pi.single v₄ 1 + Pi.single v₅ 1
  have hc₁ : c₁ ∈ binaryHammingCode 4 := by
    change c₁ ∈ LinearMap.ker (hammingParityCheck 4)
    rw [LinearMap.mem_ker, map_add, map_add, hammingParityCheck_single, hammingParityCheck_single,
      hammingParityCheck_single, one_smul, one_smul, one_smul]
    decide
  have hc₂ : c₂ ∈ binaryHammingCode 4 := by
    change c₂ ∈ LinearMap.ker (hammingParityCheck 4)
    rw [LinearMap.mem_ker, map_add, map_add, hammingParityCheck_single, hammingParityCheck_single,
      hammingParityCheck_single, one_smul, one_smul, one_smul]
    decide
  let D : LinearCode (ZMod 2) (NonzeroBitVec 4) := Submodule.span (ZMod 2) ({c₁, c₂} : Set _)
  have hDC : D ≤ binaryHammingCode 4 := Submodule.span_le.mpr (Set.pair_subset hc₁ hc₂)
  let f : Fin 2 → (NonzeroBitVec 4 → ZMod 2) := fun i ↦ if i = 0 then c₁ else c₂
  have hli : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have ha0 : a 0 = 0 := by
      simpa [f, c₁, c₂, hv12, hv23.symm, hv24.symm, hv25.symm] using congrFun ha v₂
    have ha1 : a 1 = 0 := by
      simpa [f, c₁, c₂, hv14, hv24, hv34, hv45.symm] using congrFun ha v₄
    fin_cases i <;> assumption
  have hrange : Set.range f = {c₁, c₂} := by
    ext x
    simp [f, Fin.exists_fin_two, eq_comm]
  have hdim : Module.finrank (ZMod 2) D = 2 := by
    rw [show D = Submodule.span (ZMod 2) (Set.range f) by rw [hrange], finrank_span_eq_card hli,
      Fintype.card_fin]
  let S : Finset (NonzeroBitVec 4) := {v₁, v₂, v₃, v₄, v₅}
  have hsupp_sub : subcodeSupport D ⊆ (S : Set (NonzeroBitVec 4)) := by
    intro v hv
    rcases mem_subcodeSupport.mp hv with ⟨x, hxD, hxv⟩
    rcases Submodule.mem_span_pair.mp hxD with ⟨a, b, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, S]
    by_cases h1 : v = v₁
    · exact Or.inl h1
    · by_cases h2 : v = v₂
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : v = v₃
        · exact Or.inr (Or.inr (Or.inl h3))
        · by_cases h4 : v = v₄
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · by_cases h5 : v = v₅
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · exfalso
              apply hxv
              simp [c₁, c₂, h1, h2, h3, h4, h5]
  have hsupp_card : (subcodeSupport D).ncard ≤ 5 := by
    have hle := (Set.ncard_le_ncard hsupp_sub).trans (Set.ncard_coe_finset S).le
    have hS : S.card ≤ 5 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hd2_le := generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim
  omega

/-- Negative `1`-MDS witness on `[15, 11, 3]_2`: `binaryHammingCode 4` is **not** `1`-MDS. -/
theorem not_isRMDS_binaryHammingCode_four_one : ¬ IsRMDS (binaryHammingCode 4) 1 := by
  intro h
  have hfin : Module.finrank (ZMod 2) (binaryHammingCode 4) = 11 := finrank_binaryHammingCode 4
  exact not_isRMDS_binaryHammingCode_four_two (h.mono (by decide) (by omega))

end BinaryHammingWitnesses

end TauCeti.LinearCode
