module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.RingTheory.HahnSeries.ExpLog
public import PaperLib.RingTheory.HahnSeries.LexTower

/-!
# Exponential and Logarithmic-Exponential Transseries Towers
This module constructs the linearly ordered differential fields `ExpTransseries`
($\mathbb{R}\llbracket x^{\mathbb{R}}\rrbracket^{\mathrm{E}}$) of exponential transseries and
`LETransseries` ($\mathbb{T} = \mathbb{R}\llbracket x^{\mathbb{R}}\rrbracket^{\mathrm{LE}}$) of
logarithmic-exponential transseries over $\mathbb{R}$, proving their $H$-field axioms (`ker ∂ = ℝ`,
`f > ℝ → ∂ f > 0`, `𝒪 = ℝ + 𝔬`), chain-rule upward shift `upShift` ($x \mapsto e^x$), and
coinitiality of the iterated logarithms $(\ell_k)_{k \in \mathbb{N}}$ in $\mathbb{T}^{>\mathbb{R}}$.

## Main declarations
* `HahnSeries.BaseRealGroup`, `HahnSeries.ExpNewDual`, `HahnSeries.StageBundleTail`,
  `HahnSeries.stepExpStageTuple`, `HahnSeries.expStageTuple`, `HahnSeries.ExpStageGamma`,
  `HahnSeries.IsNewExpStage`, `HahnSeries.ExpStageDelta`, `HahnSeries.expChain`
* `HahnSeries.ExpTransseries`, `HahnSeries.ExpTransseries.deriv`, `HahnSeries.ExpTransseries.x`,
  `HahnSeries.ExpTransseries.upShift`, `HahnSeries.ExpTransseries.deriv_upShift`
* `HahnSeries.LETransseries`, `HahnSeries.LETransseries.deriv`, `HahnSeries.LETransseries.x`,
  `HahnSeries.LETransseries.iterLog`, `HahnSeries.LETransseries.deriv_eq_zero_iff`,
  `HahnSeries.LETransseries.deriv_pos_of_gt_real`,
  `HahnSeries.LETransseries.exists_const_add_infinitesimal_of_bounded`,
  `HahnSeries.LETransseries.exists_iterLog_lt_of_gt_real`
-/

public section

namespace HahnSeries
private lemma map_abs_of_strictMono {E F H : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FunLike H E F]
    [RingHomClass H E F] (σ : H) (hσ : StrictMono σ) (a : E) :
    σ |a| = |σ a| := by
  rcases le_total a 0 with hle | hge
  · have hle' : σ a ≤ 0 := by simpa using hσ.monotone hle
    rw [abs_of_nonpos hle, abs_of_nonpos hle', map_neg]
  · have hge' : 0 ≤ σ a := by simpa using hσ.monotone hge
    rw [abs_of_nonneg hge, abs_of_nonneg hge']
theorem coeff_ne_zero_add {Γ : Type*} [PartialOrder Γ] {a b : ℝ⟦Γ⟧} {g : Γ}
    (hg : (a + b).coeff g ≠ 0) : a.coeff g ≠ 0 ∨ b.coeff g ≠ 0 := by
  by_contra! h; exact hg (by simp [h.1, h.2])
private lemma inrHom_fst {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] (g : Γ₂) :
    (LexAddPair.inrOrderAddMonoidHom (Γ₁ := Γ₁) g).fst = 0 := by
  rw [congrFun LexAddPair.coe_inrOrderAddMonoidHom g, LexAddPair.fst_inr]
private lemma inrHom_snd {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] (g : Γ₂) :
    (LexAddPair.inrOrderAddMonoidHom (Γ₁ := Γ₁) g).snd = g := by
  rw [congrFun LexAddPair.coe_inrOrderAddMonoidHom g, LexAddPair.snd_inr]
private lemma lexUncurry_mul {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [IsOrderedAddMonoid Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
    (a b : ℝ⟦LexAddPair Γ₁ Γ₂⟧) :
    lexUncurryAlgEquiv (a * b) = lexUncurryAlgEquiv a * lexUncurryAlgEquiv b :=
  map_mul lexUncurryAlgEquiv a b
private lemma lexUncurry_injective {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [IsOrderedAddMonoid Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂] :
    Function.Injective (lexUncurryAlgEquiv (Γ₁ := Γ₁) (Γ₂ := Γ₂) (R := ℝ)) :=
  lexUncurryAlgEquiv.injective
private lemma lexUncurry_eq_zero_iff {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [IsOrderedAddMonoid Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
    {s : ℝ⟦LexAddPair Γ₁ Γ₂⟧} :
    lexUncurryAlgEquiv s = 0 ↔ s = 0 :=
  map_eq_zero_iff lexUncurryAlgEquiv lexUncurry_injective

/-! ### 1. Archimedean and residue lemmas on `LexHahnSeries Γ ℝ` -/

namespace LexHahnSeries
section RealCoeffs
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- An element `f : LexHahnSeries Γ ℝ` strictly exceeds every real constant iff `0 < f` and
`f.toSeries.orderTop < 0`. -/
theorem gt_all_real_iff {f : LexHahnSeries Γ ℝ} :
    (∀ c : ℝ, algebraMap ℝ (LexHahnSeries Γ ℝ) c < f) ↔
      0 < f ∧ f.toSeries.orderTop < 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hfpos, hord⟩ c ↦ ?_⟩
  · have hfpos : 0 < f := by simpa using h 0
    refine ⟨hfpos, ?_⟩
    by_contra! hnonneg
    let c : ℝ := f.toSeries.coeff 0 + 1
    have hdiff_pos : 0 < f - algebraMap ℝ (LexHahnSeries Γ ℝ) c := sub_pos.mpr (h c)
    let d : ℝ⟦Γ⟧ := (f - algebraMap ℝ (LexHahnSeries Γ ℝ) c).toSeries
    have hd_coeff0 : d.coeff 0 = -1 := by simp [d, c, C_apply]
    have hd_ord : d.orderTop = 0 := by
      refine orderTop_eq_of_le (by rw [mem_support, hd_coeff0]; norm_num) fun g hg ↦ ?_
      by_contra! hg0
      have hf0 : f.toSeries.coeff g = 0 :=
        coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hg0) hnonneg)
      have hc0 : (single (0 : Γ) c).coeff g = 0 := coeff_single_of_ne (ne_of_lt hg0)
      exact hg (by simp [d, C_apply, hf0, hc0])
    have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd_coeff0
    have htop : d.orderTop ≠ ⊤ := orderTop_ne_top.mpr hd_ne
    have hlc : d.leadingCoeff = -1 := by
      rw [leadingCoeff_of_ne_zero hd_ne, (WithTop.untop_eq_iff htop).mpr hd_ord, hd_coeff0]
    linarith [pos_iff_leadingCoeff_pos.mp hdiff_pos]
  · rcases le_or_gt c 0 with hc | hc
    · refine lt_of_le_of_lt ?_ hfpos
      have hmap : Monotone (algebraMap ℝ (LexHahnSeries Γ ℝ)) := fun a b hab ↦ by
        rw [← sub_nonneg, ← map_sub, le_iff_toLex, toSeries_zero, toLex_zero,
          ← leadingCoeff_nonneg_iff, ofLex_toLex, toSeries_algebraMap]
        by_cases h0 : b - a = 0
        · simp [h0]
        · rw [C_apply, leadingCoeff_of_single]; exact sub_nonneg.mpr hab
      simpa using hmap hc
    · have hc_ord : (algebraMap ℝ (LexHahnSeries Γ ℝ) c).toSeries.orderTop = 0 := by
        rw [toSeries_algebraMap, C_apply, orderTop_single (ne_of_gt hc), WithTop.coe_zero]
      have habs : |(toLex (algebraMap ℝ (LexHahnSeries Γ ℝ) c).toSeries : Lex (ℝ⟦Γ⟧))| <
          |toLex f.toSeries| := by
        refine abs_lt_abs_of_orderTop_ofLex ?_
        rw [ofLex_toLex, ofLex_toLex, hc_ord]
        exact hord
      have hc_pos : (0 : Lex (ℝ⟦Γ⟧)) < toLex (algebraMap ℝ (LexHahnSeries Γ ℝ) c).toSeries := by
        rw [← leadingCoeff_pos_iff, ofLex_toLex, toSeries_algebraMap, C_apply,
          leadingCoeff_of_single]
        exact hc
      rw [abs_of_pos hc_pos, abs_of_pos (lt_iff_toLex.mp hfpos)] at habs
      exact lt_iff_toLex.mpr habs

/-- Every series `f : LexHahnSeries Γ ℝ` of non-negative order decomposes into its constant term
`f.toSeries.coeff 0` plus an infinitesimal strictly smaller in magnitude than every positive
real. -/
theorem exists_const_add_infinitesimal_of_orderTop_nonneg {f : LexHahnSeries Γ ℝ}
    (hord : 0 ≤ f.toSeries.orderTop) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
      |f - algebraMap ℝ (LexHahnSeries Γ ℝ) c| < algebraMap ℝ (LexHahnSeries Γ ℝ) ε := by
  let c : ℝ := f.toSeries.coeff 0
  refine ⟨c, fun ε hε ↦ ?_⟩
  let r : LexHahnSeries Γ ℝ := f - algebraMap ℝ (LexHahnSeries Γ ℝ) c
  have hε_pos : (0 : LexHahnSeries Γ ℝ) < algebraMap ℝ (LexHahnSeries Γ ℝ) ε := by
    rw [pos_iff_leadingCoeff_pos, toSeries_algebraMap, C_apply, leadingCoeff_of_single]; exact hε
  by_cases hr0 : r = 0
  · simpa [r, hr0] using hε_pos
  · have hr_ord : 0 < r.toSeries.orderTop := by
      have hr_s : r.toSeries ≠ 0 := fun h0 ↦ hr0 (by ext1; exact h0)
      obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr hr_s)
      rw [← hg, WithTop.coe_pos]
      have hmem : r.toSeries.coeff g ≠ 0 := coeff_orderTop_ne hg.symm
      have hg_nonneg : 0 ≤ g := by
        by_contra! hneg
        have hf0 : f.toSeries.coeff g = 0 :=
          coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hneg) hord)
        have hc0 : (single (0 : Γ) c).coeff g = 0 := coeff_single_of_ne (ne_of_lt hneg)
        exact hmem (by simp [r, C_apply, hf0, hc0])
      have hg_ne0 : g ≠ 0 := by rintro rfl; exact hmem (by simp [r, c, C_apply])
      exact lt_of_le_of_ne hg_nonneg hg_ne0.symm
    have hε_ord : (algebraMap ℝ (LexHahnSeries Γ ℝ) ε).toSeries.orderTop = 0 := by
      rw [toSeries_algebraMap, C_apply, orderTop_single (ne_of_gt hε), WithTop.coe_zero]
    have habs_lex : |(toLex r.toSeries : Lex (ℝ⟦Γ⟧))| <
        |toLex (algebraMap ℝ (LexHahnSeries Γ ℝ) ε).toSeries| := by
      refine abs_lt_abs_of_orderTop_ofLex ?_
      rw [ofLex_toLex, ofLex_toLex, hε_ord]
      exact hr_ord
    have habs_toSeries : (|r|).toSeries = ofLex |(toLex r.toSeries : Lex (ℝ⟦Γ⟧))| := by
      rcases le_total r 0 with hle | hge
      · rw [abs_of_nonpos hle, abs_of_nonpos (le_iff_toLex.mp hle), toSeries_neg, ofLex_neg,
          ofLex_toLex]
      · rw [abs_of_nonneg hge, abs_of_nonneg (le_iff_toLex.mp hge), ofLex_toLex]
    rw [abs_of_pos (lt_iff_toLex.mp hε_pos)] at habs_lex
    rw [lt_iff_toLex, habs_toSeries, toLex_ofLex]
    exact habs_lex

/-- A series `f : LexHahnSeries Γ ℝ` is bounded in magnitude by some real constant iff
`0 ≤ f.toSeries.orderTop`. -/
theorem bounded_by_real_iff {f : LexHahnSeries Γ ℝ} :
    (∃ B : ℝ, |f| ≤ algebraMap ℝ (LexHahnSeries Γ ℝ) B) ↔ 0 ≤ f.toSeries.orderTop := by
  have habs_ord : (|f|).toSeries.orderTop = f.toSeries.orderTop := by
    rcases le_total f 0 with hle | hge
    · rw [abs_of_nonpos hle, toSeries_neg, orderTop_neg]
    · rw [abs_of_nonneg hge]
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hord ↦ ?_⟩
  · by_cases hf0 : f = 0
    · simp [hf0]
    · by_contra! hlt
      have hgt := gt_all_real_iff.mpr ⟨abs_pos.mpr hf0, by rwa [habs_ord]⟩ B
      exact not_lt_of_ge hB hgt
  · obtain ⟨c, hc⟩ := exists_const_add_infinitesimal_of_orderTop_nonneg hord
    have hlt := hc 1 zero_lt_one
    have halg_mono : StrictMono (algebraMap ℝ (LexHahnSeries Γ ℝ)) := fun a b hab ↦ by
      rw [← sub_pos, ← map_sub, pos_iff_leadingCoeff_pos, toSeries_algebraMap, C_apply,
        leadingCoeff_of_single]
      exact sub_pos.mpr hab
    refine ⟨|c| + 1, ?_⟩
    calc
      |f| = |(f - algebraMap ℝ (LexHahnSeries Γ ℝ) c) + algebraMap ℝ (LexHahnSeries Γ ℝ) c| := by
        ring_nf
      _ ≤ |f - algebraMap ℝ (LexHahnSeries Γ ℝ) c| + |algebraMap ℝ (LexHahnSeries Γ ℝ) c| :=
        abs_add_le _ _
      _ ≤ algebraMap ℝ (LexHahnSeries Γ ℝ) 1 + algebraMap ℝ (LexHahnSeries Γ ℝ) |c| := by
        rw [← map_abs_of_strictMono (algebraMap ℝ (LexHahnSeries Γ ℝ)) halg_mono c]
        exact add_le_add (le_of_lt hlt) le_rfl
      _ = algebraMap ℝ (LexHahnSeries Γ ℝ) (|c| + 1) := by rw [map_add, add_comm]
end RealCoeffs
end LexHahnSeries

/-! ### 2. Base valuation group and inductive exponential transseries stages -/

/-- Additive group wrapper around `ℝ` avoiding semiring Hahn-series algebra diamonds. -/
@[ext]
structure BaseRealGroup where
  /-- Underlying real exponent (where `⟨g⟩` represents the monomial $x^{-g}$). -/
  val : ℝ

namespace BaseRealGroup
noncomputable instance : AddCommGroup BaseRealGroup where
  zero := ⟨0⟩; add a b := ⟨a.val + b.val⟩; neg a := ⟨-a.val⟩; sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul z a := ⟨z • a.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ n _ := by ext; exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n _ := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
@[simp] theorem val_zero : (0 : BaseRealGroup).val = 0 := by rfl
@[simp] theorem val_add (a b : BaseRealGroup) : (a + b).val = a.val + b.val := by rfl
@[simp] theorem val_neg (a : BaseRealGroup) : (-a).val = -a.val := by rfl
@[simp] theorem val_sub (a b : BaseRealGroup) : (a - b).val = a.val - b.val := by rfl
noncomputable instance : LinearOrder BaseRealGroup :=
  { PartialOrder.lift val (fun a b h ↦ by cases a; cases b; cases h; rfl) with
    le_total := fun a b ↦ le_total a.val b.val, toDecidableLE := Classical.decRel _ }
theorem lt_iff_val {a b : BaseRealGroup} : a < b ↔ a.val < b.val := by rfl
theorem le_iff_val {a b : BaseRealGroup} : a ≤ b ↔ a.val ≤ b.val := by rfl
instance : IsOrderedAddMonoid BaseRealGroup where
  add_le_add_left _ _ hab c := add_le_add (α := ℝ) hab (le_refl c.val)
instance : IsOrderedCancelAddMonoid BaseRealGroup where
  le_of_add_le_add_left a b c h := by
    rw [le_iff_val] at h ⊢; change a.val + b.val ≤ a.val + c.val at h; linarith
/-- Negated-value additive homomorphism `⟨g⟩ ↦ -g`. -/
def negValHom : BaseRealGroup →+ ℝ :=
  { toFun := fun g ↦ -g.val, map_zero' := by simp, map_add' := fun _ _ ↦ by simp; ring }
@[simp] theorem negValHom_apply (g : BaseRealGroup) : negValHom g = -g.val := by rfl
end BaseRealGroup
/-- Order-dual additive group of series in `LexHahnSeries Γ ℝ` supported on `isNew`. -/
@[ext] structure ExpNewDual (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (isNew : Γ → Prop) where
  /-- Underlying purely infinite series in `LexHahnSeries Γ ℝ`. -/
  series : LexHahnSeries Γ ℝ
  /-- Support condition: every exponent in `series` satisfies `isNew`. -/
  support_new : ∀ g ∈ series.toSeries.support, isNew g
namespace ExpNewDual
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {isNew : Γ → Prop}
theorem support_nsmul_new (a : ExpNewDual Γ isNew) :
    ∀ (n : ℕ) g, g ∈ (n • a.series).toSeries.support → isNew g
  | 0, _, hg => by simp at hg
  | n + 1, g, hg => by
    rw [succ_nsmul, LexHahnSeries.toSeries_add] at hg
    exact (coeff_ne_zero_add hg).elim (support_nsmul_new a n g) (a.support_new g)
theorem support_zsmul_new (z : ℤ) (a : ExpNewDual Γ isNew) :
    ∀ g ∈ (z • a.series).toSeries.support, isNew g := by
  cases z with
  | ofNat n =>
    intro g hg; rw [Int.ofNat_eq_natCast, natCast_zsmul] at hg
    exact support_nsmul_new a n g hg
  | negSucc n =>
    intro g hg; rw [negSucc_zsmul, LexHahnSeries.toSeries_neg] at hg
    exact support_nsmul_new a (n + 1) g (by simpa using hg)
noncomputable instance : AddCommGroup (ExpNewDual Γ isNew) where
  zero := ⟨0, fun _ hg ↦ by simp at hg⟩
  add a b := ⟨a.series + b.series, fun g hg ↦ by
    rw [LexHahnSeries.toSeries_add] at hg
    exact (coeff_ne_zero_add hg).elim (a.support_new g) (b.support_new g)⟩
  neg a := ⟨-a.series, fun g hg ↦ a.support_new g (by simpa using hg)⟩
  sub a b := ⟨a.series - b.series, fun g hg ↦ by
    rw [LexHahnSeries.toSeries_sub, sub_eq_add_neg] at hg
    exact (coeff_ne_zero_add hg).elim (a.support_new g)
      (fun hb ↦ b.support_new g (by simpa using hb))⟩
  nsmul n a := ⟨n • a.series, support_nsmul_new a n⟩
  zsmul z a := ⟨z • a.series, support_zsmul_new z a⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ n _ := by ext1; exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' n _ := by ext1; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext1; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
@[simp] theorem series_zero : (0 : ExpNewDual Γ isNew).series = 0 := by rfl
@[simp] theorem series_add (a b : ExpNewDual Γ isNew) : (a + b).series = a.series + b.series :=
  by rfl
@[simp] theorem series_neg (a : ExpNewDual Γ isNew) : (-a).series = -a.series := by rfl
noncomputable instance : LinearOrder (ExpNewDual Γ isNew) :=
  let f : ExpNewDual Γ isNew → (LexHahnSeries Γ ℝ)ᵒᵈ := fun a ↦ OrderDual.toDual a.series
  let hf : Function.Injective f := fun _ _ h ↦ ExpNewDual.ext (OrderDual.toDual.injective h)
  { PartialOrder.lift f hf with
    le_total := fun a b ↦ le_total (f a) (f b), toDecidableLE := Classical.decRel _ }
theorem lt_iff_series {a b : ExpNewDual Γ isNew} : a < b ↔ b.series < a.series := by rfl
theorem le_iff_series {a b : ExpNewDual Γ isNew} : a ≤ b ↔ b.series ≤ a.series := by rfl
noncomputable instance : IsOrderedAddMonoid (ExpNewDual Γ isNew) where
  add_le_add_left _ _ hab c := by
    rw [le_iff_series, series_add, series_add]
    exact add_le_add (le_iff_series.mp hab) (le_refl c.series)
noncomputable instance : IsOrderedCancelAddMonoid (ExpNewDual Γ isNew) where
  le_of_add_le_add_left _ _ _ h := by
    rw [le_iff_series, series_add, series_add] at h
    exact le_iff_series.mpr (le_of_add_le_add_left h)
theorem orderTop_lt_zero_of_ne_zero (hNew : ∀ {g : Γ}, isNew g → g < 0)
    {a : ExpNewDual Γ isNew} (ha : a ≠ 0) : a.series.toSeries.orderTop < 0 := by
  have hs : a.series.toSeries ≠ 0 := fun h0 ↦
    ha (by ext1; ext1; rw [h0, series_zero, LexHahnSeries.toSeries_zero])
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr hs)
  rw [← hg, WithTop.coe_lt_zero]; exact hNew (a.support_new g (coeff_orderTop_ne hg.symm))
end ExpNewDual
/-- Dependent tail bundling `[IsOrderedAddMonoid Γ]` and a negative-exponent predicate on `Γ`. -/
abbrev StageBundleTail (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] : Type :=
  Σ' (_ : IsOrderedAddMonoid Γ) (isNew : Γ → Prop), ∀ {g : Γ}, isNew g → g < 0
/-- Inductive step constructor for `expStageTuple`. -/
@[expose] noncomputable def stepExpStageTuple (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (isNew : Γ → Prop) :
    Σ' (G : Type) (iG : AddCommGroup G) (iL : LinearOrder G), @StageBundleTail G iG iL :=
  ⟨LexAddPair (ExpNewDual Γ isNew) Γ, inferInstance, inferInstance,
    ⟨inferInstance, fun p ↦ p.fst < 0, fun h ↦ LexAddPair.lt_iff.mpr (Or.inl h)⟩⟩
/-- Inductive stage tuple `(Γ_n, +, ≤, IsOrderedAddMonoid, IsNew_n, hneg_n)`. -/
@[expose] noncomputable def expStageTuple : ℕ →
    Σ' (G : Type) (iG : AddCommGroup G) (iL : LinearOrder G), @StageBundleTail G iG iL
  | 0 => ⟨BaseRealGroup, inferInstance, inferInstance, ⟨inferInstance, fun g ↦ g < 0, id⟩⟩
  | n + 1 =>
    @stepExpStageTuple (expStageTuple n).1 (expStageTuple n).2.1 (expStageTuple n).2.2.1
      (expStageTuple n).2.2.2.1 (expStageTuple n).2.2.2.2.1
/-- Stage-`n` exponent group `Γ_n` of the exponential transseries tower. -/
noncomputable abbrev ExpStageGamma (n : ℕ) : Type := (expStageTuple n).1
noncomputable instance (n : ℕ) : AddCommGroup (ExpStageGamma n) := (expStageTuple n).2.1
noncomputable instance (n : ℕ) : LinearOrder (ExpStageGamma n) := (expStageTuple n).2.2.1
instance (n : ℕ) : IsOrderedAddMonoid (ExpStageGamma n) := (expStageTuple n).2.2.2.1
/-- Predicate selecting newly adjoined purely infinite exponents in `ExpStageGamma n`. -/
noncomputable abbrev IsNewExpStage (n : ℕ) : ExpStageGamma n → Prop :=
  (expStageTuple n).2.2.2.2.1
/-- Every newly adjoined exponent in `ExpStageGamma n` is strictly negative. -/
theorem isNewExpStage_lt_zero {n : ℕ} {g : ExpStageGamma n} (hg : IsNewExpStage n g) : g < 0 :=
  (expStageTuple n).2.2.2.2.2 hg
/-- Stage-`n` dual purely infinite series group `Δ_n` of the exponential transseries tower. -/
noncomputable abbrev ExpStageDelta (n : ℕ) : Type :=
  ExpNewDual (ExpStageGamma n) (IsNewExpStage n)
private def toStageGamma (k : ℕ)
    (p : LexAddPair (ExpStageDelta k) (ExpStageGamma k)) : (ExpStageGamma (k + 1)) := p
private noncomputable def expStageInrHom (n : ℕ) :
    (ExpStageGamma n) →+o (ExpStageGamma (n + 1)) := LexAddPair.inrOrderAddMonoidHom
private lemma expStageInrHom_injective (n : ℕ) : Function.Injective (expStageInrHom n) :=
  fun a b h ↦ by
    have hs : ((LexAddPair.inrOrderAddMonoidHom a :
        LexAddPair (ExpStageDelta n) (ExpStageGamma n))).snd =
      ((LexAddPair.inrOrderAddMonoidHom b :
        LexAddPair (ExpStageDelta n) (ExpStageGamma n))).snd :=
      congrArg (fun p : LexAddPair (ExpStageDelta n) (ExpStageGamma n) ↦ p.snd) h
    rwa [inrHom_snd, inrHom_snd] at hs
private lemma expStageInrOrderEmbedding_eq (n : ℕ) :
    orderEmbeddingOfInjectiveOrderAddMonoidHom (expStageInrHom n) (expStageInrHom_injective n) =
      (LexAddPair.inrOrderEmbedding :
        (ExpStageGamma n) ↪o LexAddPair (ExpStageDelta n) (ExpStageGamma n)) := by
  ext u
  rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
  exact (congrFun (LexAddPair.coe_inrOrderAddMonoidHom
    (Γ₁ := ExpStageDelta n) (Γ₂ := (ExpStageGamma n))) u).trans
    (congrFun (LexAddPair.coe_inrOrderEmbedding
      (Γ₁ := ExpStageDelta n) (Γ₂ := (ExpStageGamma n))) u).symm
/-- Directed `ℕ`-chain of stage fields `LexHahnSeries (ExpStageGamma n) ℝ`. -/
noncomputable def expChain :
    NatOrderedFieldChain ℝ (fun n ↦ LexHahnSeries (ExpStageGamma n) ℝ) where
  step n := LexHahnSeries.embDomainAlgHom (expStageInrHom n) (expStageInrHom_injective n)
  step_strictMono n :=
    LexHahnSeries.embDomainAlgHom_strictMono (expStageInrHom n) (expStageInrHom_injective n)
/-- The linearly ordered differential field
$\mathbb{R}\llbracket x^{\mathbb{R}}\rrbracket^{\mathrm{E}}$ of exponential transseries over
$\mathbb{R}$. -/
abbrev ExpTransseries : Type := expChain.Colimit

namespace ExpTransseries

/-! ### Stage derivations and `H`-field induction -/
private noncomputable def baseRawDeriv :
    Derivation ℝ (ℝ⟦BaseRealGroup⟧) (ℝ⟦BaseRealGroup⟧) :=
  let L : ℝ⟦BaseRealGroup⟧ →ₗ[ℝ] ℝ⟦BaseRealGroup⟧ :=
    (LinearMap.mulLeft ℝ (single ⟨1⟩ (1 : ℝ))).comp
      (weightDerivation BaseRealGroup.negValHom).toLinearMap
  { toLinearMap := L
    map_one_eq_zero' := by
      change single ⟨1⟩ (1 : ℝ) * weightDerivation BaseRealGroup.negValHom 1 = 0
      rw [Derivation.map_one_eq_zero, mul_zero]
    leibniz' f g := by
      change single ⟨1⟩ (1 : ℝ) * weightDerivation BaseRealGroup.negValHom (f * g) =
        f • (single ⟨1⟩ (1 : ℝ) * weightDerivation BaseRealGroup.negValHom g) +
        g • (single ⟨1⟩ (1 : ℝ) * weightDerivation BaseRealGroup.negValHom f)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring }
private noncomputable def expStageRawDeriv :
    ∀ n : ℕ, Derivation ℝ (ℝ⟦(ExpStageGamma n)⟧) (ℝ⟦(ExpStageGamma n)⟧)
  | 0 => baseRawDeriv
  | n + 1 =>
    lexExtDerivation (expStageRawDeriv n)
      { toFun β := expStageRawDeriv n β.series.toSeries
        map_zero' := by simp
        map_add' a b := by simp }
private noncomputable def expStageWeight (n : ℕ) :
    ExpStageDelta n →+ ℝ⟦(ExpStageGamma n)⟧ where
  toFun β := expStageRawDeriv n β.series.toSeries
  map_zero' := by simp
  map_add' _ _ := by simp
private lemma expStageRawDeriv_succ (n : ℕ) :
    expStageRawDeriv (n + 1) = lexExtDerivation (expStageRawDeriv n) (expStageWeight n) := rfl
private noncomputable def expStageDeriv (n : ℕ) :
    Derivation ℝ (LexHahnSeries (ExpStageGamma n) ℝ) (LexHahnSeries (ExpStageGamma n) ℝ) :=
  LexHahnSeries.liftDerivation (expStageRawDeriv n)
private lemma expStageDeriv_comm (n : ℕ) (z : LexHahnSeries (ExpStageGamma n) ℝ) :
    expChain.step n (expStageDeriv n z) = expStageDeriv (n + 1) (expChain.step n z) := by
  ext1; dsimp only [expChain, expStageDeriv]
  rw [LexHahnSeries.toSeries_embDomainAlgHom, LexHahnSeries.toSeries_liftDerivation,
    LexHahnSeries.toSeries_liftDerivation, LexHahnSeries.toSeries_embDomainAlgHom,
    expStageInrOrderEmbedding_eq]
  exact (lexExtDerivation_embDomain_inr (expStageRawDeriv n) (expStageWeight n) z.toSeries).symm
/-- Canonical `ℝ`-derivation on `ExpTransseries`. -/
noncomputable def deriv : Derivation ℝ ExpTransseries ExpTransseries :=
  expChain.liftDerivation expStageDeriv expStageDeriv_comm
/-- Canonical `Differential` (`′`) instance on `ExpTransseries`. -/
noncomputable instance instDifferential : Differential ExpTransseries where
  deriv := deriv.restrictScalars ℤ
private noncomputable def xStage0 : LexHahnSeries (ExpStageGamma 0) ℝ :=
  ({ toSeries := single (⟨-1⟩ : BaseRealGroup) (1 : ℝ) } : LexHahnSeries BaseRealGroup ℝ)
/-- The distinguished positive infinite variable
$x \in \mathbb{R}\llbracket x^{\mathbb{R}}\rrbracket^{\mathrm{E}}$. -/
noncomputable def x : ExpTransseries := expChain.of 0 xStage0
private lemma baseRawDeriv_coeff (f : ℝ⟦BaseRealGroup⟧) (g : BaseRealGroup) :
    (baseRawDeriv f).coeff g = -(g.val - 1) * f.coeff ⟨g.val - 1⟩ := by
  change (single (⟨1⟩ : BaseRealGroup) (1 : ℝ) * weightDerivation BaseRealGroup.negValHom f).coeff g
    = _
  rw [coeff_single_mul, one_mul, coeff_weightDerivation]
  have hsub : g - (⟨1⟩ : BaseRealGroup) = ⟨g.val - 1⟩ := rfl
  rw [hsub, BaseRealGroup.negValHom_apply]
private lemma baseRawDeriv_orderTop_of_lt_zero {f : ℝ⟦BaseRealGroup⟧} (hf : f ≠ 0)
    (hord : f.order.val < 0) :
    (baseRawDeriv f).orderTop = WithTop.some (⟨f.order.val + 1⟩ : BaseRealGroup) := by
  refine orderTop_eq_of_le ?_ fun q hq ↦ ?_
  · rw [mem_support, baseRawDeriv_coeff]
    have hq1 : (⟨f.order.val + 1 - 1⟩ : BaseRealGroup) = f.order := by ext; ring
    rw [hq1]; exact mul_ne_zero (by linarith) (coeff_order_eq_zero.not.mpr hf)
  · rw [BaseRealGroup.le_iff_val]; by_contra! hlt; apply hq; rw [baseRawDeriv_coeff]
    have hsub_lt : (⟨q.val - 1⟩ : BaseRealGroup) < f.order :=
      BaseRealGroup.lt_iff_val.mpr (by linarith)
    have hc0 : f.coeff ⟨q.val - 1⟩ = 0 := coeff_eq_zero_of_lt_orderTop <| by
      rw [← order_eq_orderTop_of_ne_zero hf, WithTop.coe_lt_coe]; exact hsub_lt
    rw [hc0, mul_zero]
/-- Derivative identity `deriv x = 1` in `ExpTransseries`. -/
@[simp] theorem deriv_x : deriv x = 1 := by
  change expChain.liftDerivation expStageDeriv expStageDeriv_comm (expChain.of 0 xStage0) = 1
  rw [expChain.liftDerivation_of, ← map_one (expChain.of 0)]
  have hs : ((expStageDeriv 0 xStage0).toSeries : ℝ⟦BaseRealGroup⟧) =
      baseRawDeriv (single (⟨-1⟩ : BaseRealGroup) (1 : ℝ)) :=
    LexHahnSeries.toSeries_liftDerivation baseRawDeriv
      ({ toSeries := single (⟨-1⟩ : BaseRealGroup) (1 : ℝ) } : LexHahnSeries BaseRealGroup ℝ)
  have h1s : ((1 : LexHahnSeries (ExpStageGamma 0) ℝ).toSeries : ℝ⟦BaseRealGroup⟧) =
      (1 : ℝ⟦BaseRealGroup⟧) := LexHahnSeries.toSeries_one
  congr 1; ext1
  change ((expStageDeriv 0 xStage0).toSeries : ℝ⟦BaseRealGroup⟧) =
    ((1 : LexHahnSeries (ExpStageGamma 0) ℝ).toSeries : ℝ⟦BaseRealGroup⟧)
  rw [hs, h1s]; ext (g : BaseRealGroup); rw [baseRawDeriv_coeff]
  by_cases hg : g = 0
  · subst hg
    have h1 : (⟨(0 : BaseRealGroup).val - 1⟩ : BaseRealGroup) = ⟨-1⟩ := by ext; simp
    rw [h1, coeff_single_same, coeff_one, BaseRealGroup.val_zero]; norm_num
  · have hne : (⟨g.val - 1⟩ : BaseRealGroup) ≠ ⟨-1⟩ := fun h ↦ hg <| by
      ext; rw [BaseRealGroup.val_zero]; linarith [congrArg BaseRealGroup.val h]
    rw [coeff_single_of_ne hne, mul_zero, coeff_one]; simp [hg]
/-- `ExpTransseries.x` strictly exceeds every real constant. -/
theorem real_lt_x (c : ℝ) : algebraMap ℝ ExpTransseries c < x := by
  have hx0 : algebraMap ℝ (LexHahnSeries (ExpStageGamma 0) ℝ) c < xStage0 := by
    change algebraMap ℝ (LexHahnSeries BaseRealGroup ℝ) c <
      (⟨single (⟨-1⟩ : BaseRealGroup) (1 : ℝ)⟩ : LexHahnSeries BaseRealGroup ℝ)
    refine LexHahnSeries.gt_all_real_iff.mpr ⟨?_, ?_⟩ c
    · rw [LexHahnSeries.pos_iff_leadingCoeff_pos, leadingCoeff_of_single]; norm_num
    · rw [orderTop_single one_ne_zero, WithTop.coe_lt_zero]
      exact BaseRealGroup.lt_iff_val.mpr (by norm_num)
  have hlt := expChain.of_strictMono 0 hx0
  rwa [AlgHom.commutes] at hlt
/-- `ExpTransseries.x` is strictly positive. -/
theorem x_pos : 0 < x := by simpa using real_lt_x 0

/-! ### Simultaneous proof of stage `H`-field properties -/
private lemma expStageNext_orderTop_and_lc {n : ℕ}
    {s : ℝ⟦LexAddPair (ExpStageDelta n) (ExpStageGamma n)⟧} (hs : s ≠ 0)
    (hDF0 :
      let F := lexUncurryAlgEquiv s
      (twistedSeriesDerivation (expStageRawDeriv n) (expStageWeight n) F).coeff F.order ≠ 0) :
    let D := lexExtDerivation (expStageRawDeriv n) (expStageWeight n)
    let F := lexUncurryAlgEquiv s
    let DF := twistedSeriesDerivation (expStageRawDeriv n) (expStageWeight n) F
    (D s).orderTop = WithTop.some ⟨F.order, (DF.coeff F.order).order⟩ ∧
      (D s).leadingCoeff = (DF.coeff F.order).leadingCoeff := by
  dsimp only
  let D := lexExtDerivation (expStageRawDeriv n) (expStageWeight n)
  let F := lexUncurryAlgEquiv s
  have hF : F ≠ 0 := lexUncurry_eq_zero_iff.not.mpr hs
  let DF := twistedSeriesDerivation (expStageRawDeriv n) (expStageWeight n) F
  have hDF_ord : DF.orderTop = WithTop.some F.order := by
    refine orderTop_eq_of_le hDF0 fun q hq ↦ ?_
    have htop : F.orderTop ≤ q :=
      orderTop_le_of_coeff_ne_zero (support_twistedSeriesDerivation_subset _ _ F hq)
    rwa [← order_eq_orderTop_of_ne_zero hF, WithTop.coe_le_coe] at htop
  have hDF_ne : DF ≠ 0 := orderTop_ne_top.mp (by rw [hDF_ord]; exact WithTop.coe_ne_top)
  have hDF_order : DF.order = F.order :=
    WithTop.coe_injective (by rw [order_eq_orderTop_of_ne_zero hDF_ne, hDF_ord])
  have hds_ne : D s ≠ 0 := fun h0 ↦ hDF_ne <| by
    dsimp only [DF, F, D]
    rw [← lexUncurryAlgEquiv_lexExtDerivation, h0, lexUncurry_eq_zero_iff.mpr rfl]
  obtain ⟨hord, hlc⟩ := orderTop_and_leadingCoeff_of_lexUncurry hds_ne
  have huncurry_eq : lexUncurryAlgEquiv (D s) = DF := lexUncurryAlgEquiv_lexExtDerivation _ _ s
  rw [huncurry_eq, hDF_order] at hord hlc
  exact ⟨hord, hlc⟩
private lemma stage_hfield :
    ∀ n : ℕ,
      (∀ (β : ExpStageDelta n), β ≠ 0 →
        ∀ (h : ℝ⟦(ExpStageGamma n)⟧), h ≠ 0 →
          (expStageRawDeriv n β.series.toSeries).orderTop <
            (expStageRawDeriv n h / h).orderTop) ∧
      (∀ f : LexHahnSeries (ExpStageGamma n) ℝ,
        expStageDeriv n f = 0 ↔
          ∃ c : ℝ, f = algebraMap ℝ (LexHahnSeries (ExpStageGamma n) ℝ) c) ∧
      (∀ f : LexHahnSeries (ExpStageGamma n) ℝ,
        0 < f → f.toSeries.orderTop < 0 → 0 < expStageDeriv n f)
  | 0 => by
    change
      (∀ (β : ExpStageDelta 0), β ≠ 0 →
        ∀ (h : ℝ⟦BaseRealGroup⟧), h ≠ 0 →
          (baseRawDeriv (β.series.toSeries : ℝ⟦BaseRealGroup⟧)).orderTop <
            (baseRawDeriv h / h).orderTop) ∧
      (∀ f : LexHahnSeries BaseRealGroup ℝ,
        LexHahnSeries.liftDerivation baseRawDeriv f = 0 ↔
          ∃ c : ℝ, f = algebraMap ℝ (LexHahnSeries BaseRealGroup ℝ) c) ∧
      (∀ f : LexHahnSeries BaseRealGroup ℝ,
        0 < f → f.toSeries.orderTop < 0 → 0 < LexHahnSeries.liftDerivation baseRawDeriv f)
    refine ⟨?_, ?_, ?_⟩
    · intro β hβ h hh
      let bs : ℝ⟦BaseRealGroup⟧ := β.series.toSeries
      have hbs : bs ≠ 0 := fun h0 ↦
        hβ (by ext1; ext1; rw [ExpNewDual.series_zero, LexHahnSeries.toSeries_zero]; exact h0)
      have hg₀_lt : bs.order.val < 0 := by
        have htop : (bs.order : WithTop BaseRealGroup) < 0 := by
          rw [order_eq_orderTop_of_ne_zero hbs]
          exact ExpNewDual.orderTop_lt_zero_of_ne_zero isNewExpStage_lt_zero hβ
        exact BaseRealGroup.lt_iff_val.mp (WithTop.coe_lt_zero.mp htop)
      have hdb_ord := baseRawDeriv_orderTop_of_lt_zero hbs hg₀_lt
      have hdh_bound : WithTop.some (⟨1⟩ : BaseRealGroup) ≤ (baseRawDeriv h / h).orderTop := by
        have hb_eq : baseRawDeriv h = single ⟨1⟩ (1 : ℝ) *
            twistedSeriesDerivation (0 : Derivation ℝ ℝ ℝ) BaseRealGroup.negValHom h := by
          change single ⟨1⟩ (1 : ℝ) * weightDerivation BaseRealGroup.negValHom h = _
          congr 1; ext q
          rw [coeff_weightDerivation, coeff_twistedSeriesDerivation]
          simp
        rw [hb_eq, mul_div_assoc]
        have h0le := zero_le_orderTop_twistedSeriesDerivation_div
          (0 : Derivation ℝ ℝ ℝ) BaseRealGroup.negValHom hh
        have hs_ord : (single (⟨1⟩ : BaseRealGroup) (1 : ℝ)).orderTop =
            WithTop.some (⟨1⟩ : BaseRealGroup) := orderTop_single one_ne_zero
        calc
          WithTop.some (⟨1⟩ : BaseRealGroup)
            = (single (⟨1⟩ : BaseRealGroup) (1 : ℝ)).orderTop + 0 := by simp [hs_ord]
          _ ≤ (single (⟨1⟩ : BaseRealGroup) (1 : ℝ)).orderTop + _ := add_le_add_right h0le _
          _ ≤ _ := orderTop_add_le_mul
      rw [hdb_ord]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (BaseRealGroup.lt_iff_val.mpr (by linarith)))
        hdh_bound
    · intro f
      refine ⟨fun hf0 ↦ ⟨f.toSeries.coeff 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
      · ext1; ext g
        rw [LexHahnSeries.toSeries_algebraMap, C_apply]
        by_cases hg : g = 0
        · subst hg; simp
        · rw [coeff_single_of_ne hg]
          have hd := congrArg (fun z : LexHahnSeries BaseRealGroup ℝ ↦
            z.toSeries.coeff ⟨g.val + 1⟩) hf0
          simp only [LexHahnSeries.toSeries_liftDerivation, LexHahnSeries.toSeries_zero,
            coeff_zero] at hd
          rw [baseRawDeriv_coeff] at hd
          have hgv : g.val ≠ 0 := fun h0 ↦ hg (by ext; exact h0)
          have h1 : (⟨g.val + 1 - 1⟩ : BaseRealGroup) = g := by ext; ring
          have h2 : -(g.val + 1 - 1) = -g.val := by ring
          rw [h1, h2] at hd
          exact (mul_eq_zero.mp hd).resolve_left (neg_ne_zero.mpr hgv)
      · rw [hc]; exact Derivation.map_algebraMap _ c
    · intro f hfpos hford
      have hfs : f.toSeries ≠ 0 := fun h0 ↦ ne_of_gt hfpos (by ext1; exact h0)
      have hg₀_lt : f.toSeries.order.val < 0 := by
        have htop : (f.toSeries.order : WithTop BaseRealGroup) < 0 := by
          rwa [order_eq_orderTop_of_ne_zero hfs]
        exact BaseRealGroup.lt_iff_val.mp (WithTop.coe_lt_zero.mp htop)
      have hdf_ord := baseRawDeriv_orderTop_of_lt_zero hfs hg₀_lt
      have hdf_ne : baseRawDeriv f.toSeries ≠ 0 :=
        orderTop_ne_top.mp (by rw [hdf_ord]; exact WithTop.coe_ne_top)
      have htop : (baseRawDeriv f.toSeries).orderTop ≠ ⊤ := orderTop_ne_top.mpr hdf_ne
      rw [LexHahnSeries.pos_iff_leadingCoeff_pos, LexHahnSeries.toSeries_liftDerivation,
        leadingCoeff_of_ne_zero hdf_ne, (WithTop.untop_eq_iff htop).mpr hdf_ord,
        baseRawDeriv_coeff]
      have hq1 : (⟨f.toSeries.order.val + 1 - 1⟩ : BaseRealGroup) = f.toSeries.order := by
        ext; ring
      rw [hq1, ← leadingCoeff_eq]
      exact mul_pos (by linarith) (LexHahnSeries.pos_iff_leadingCoeff_pos.mp hfpos)
  | n + 1 => by
    obtain ⟨ih_dom, ih_ker, ih_pos⟩ := stage_hfield n
    let w := expStageWeight n
    let D := lexExtDerivation (expStageRawDeriv n) w
    let Γ1 := LexAddPair (ExpStageDelta n) (ExpStageGamma n)
    change
      (∀ (β : ExpStageDelta (n + 1)), β ≠ 0 →
        ∀ (h : ℝ⟦Γ1⟧), h ≠ 0 →
          (D (β.series.toSeries : ℝ⟦Γ1⟧)).orderTop < (D h / h).orderTop) ∧
      (∀ f : LexHahnSeries Γ1 ℝ,
        LexHahnSeries.liftDerivation D f = 0 ↔ ∃ c : ℝ, f = algebraMap ℝ (LexHahnSeries Γ1 ℝ) c) ∧
      (∀ f : LexHahnSeries Γ1 ℝ,
        0 < f → f.toSeries.orderTop < 0 → 0 < LexHahnSeries.liftDerivation D f)
    have hfiber_ne_zero : ∀ (β : ExpStageDelta n), β ≠ 0 →
        ∀ (f₀ : ℝ⟦(ExpStageGamma n)⟧), f₀ ≠ 0 → expStageRawDeriv n f₀ + w β * f₀ ≠ 0 := by
      intro β hβ f₀ hf₀ heq
      have hdiv_eq : expStageRawDeriv n f₀ / f₀ = -w β :=
        (div_eq_iff hf₀).mpr (by linear_combination heq)
      have hlt : (w β).orderTop < (expStageRawDeriv n f₀ / f₀).orderTop := ih_dom β hβ f₀ hf₀
      rw [hdiv_eq, orderTop_neg] at hlt
      exact lt_irrefl _ hlt
    refine ⟨?_, ?_, ?_⟩
    · intro β hβ h hh
      let bs : ℝ⟦Γ1⟧ := β.series.toSeries
      have hbs : bs ≠ 0 := fun h0 ↦
        hβ (by ext1; ext1; rw [ExpNewDual.series_zero, LexHahnSeries.toSeries_zero]; exact h0)
      let B := lexUncurryAlgEquiv bs
      have hB : B ≠ 0 := lexUncurry_eq_zero_iff.not.mpr hbs
      let α₀ : ExpStageDelta n := B.order
      let f₀ : ℝ⟦(ExpStageGamma n)⟧ := B.coeff α₀
      have hf₀ : f₀ ≠ 0 := coeff_order_eq_zero.not.mpr hB
      have hα₀_lt : α₀ < 0 := by
        have hmem_β : (⟨α₀, f₀.order⟩ : Γ1) ∈ bs.support := by
          rw [mem_support, ← coeff_lexUncurryAlgEquiv]; exact coeff_order_eq_zero.not.mpr hf₀
        exact β.support_new _ hmem_β
      have hdβ_ord := (expStageNext_orderTop_and_lc hbs (by
        dsimp only; rw [coeff_twistedSeriesDerivation]
        exact hfiber_ne_zero α₀ (ne_of_lt hα₀_lt) f₀ hf₀)).1
      by_cases hdh0 : D h = 0
      · rw [hdh0, zero_div, orderTop_zero, hdβ_ord]; exact WithTop.coe_lt_top _
      · have hquot_ne : D h / h ≠ 0 := div_ne_zero hdh0 hh
        let H := lexUncurryAlgEquiv h
        have hH : H ≠ 0 := lexUncurry_eq_zero_iff.not.mpr hh
        let Q := lexUncurryAlgEquiv (D h / h)
        have hQ_eq : Q = twistedSeriesDerivation (expStageRawDeriv n) w H / H := by
          have hmul : lexUncurryAlgEquiv (D h / h * h) = lexUncurryAlgEquiv (D h) := by
            rw [div_mul_cancel₀ _ hh]
          rw [lexUncurry_mul, lexUncurryAlgEquiv_lexExtDerivation] at hmul
          exact ((div_eq_iff hH).mpr hmul.symm).symm
        have hQ_ne : Q ≠ 0 := lexUncurry_eq_zero_iff.not.mpr hquot_ne
        have hQ_ord_nonneg : 0 ≤ Q.order := by
          have htop : (0 : WithTop (ExpStageDelta n)) ≤ Q.orderTop := by
            rw [hQ_eq]; exact zero_le_orderTop_twistedSeriesDerivation_div _ _ hH
          rwa [← order_eq_orderTop_of_ne_zero hQ_ne, ← WithTop.coe_zero,
            WithTop.coe_le_coe] at htop
        have hquot_ord := (orderTop_and_leadingCoeff_of_lexUncurry hquot_ne).1
        change (D h / h).orderTop = WithTop.some ⟨Q.order, (Q.coeff Q.order).order⟩ at hquot_ord
        change (D bs).orderTop = WithTop.some ⟨α₀, _⟩ at hdβ_ord
        rw [hdβ_ord, hquot_ord, WithTop.coe_lt_coe, LexAddPair.lt_iff]
        exact Or.inl (lt_of_lt_of_le hα₀_lt hQ_ord_nonneg)
    · intro f
      refine ⟨fun hf0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · let F := lexUncurryAlgEquiv f.toSeries
        have hDF : twistedSeriesDerivation (expStageRawDeriv n) w F = 0 := by
          have hd : D f.toSeries = 0 := by
            have h1 := congrArg LexHahnSeries.toSeries hf0
            rwa [LexHahnSeries.toSeries_liftDerivation, LexHahnSeries.toSeries_zero] at h1
          rwa [← lexUncurryAlgEquiv_lexExtDerivation, lexUncurry_eq_zero_iff]
        have hF_vanish : ∀ β : ExpStageDelta n, β ≠ 0 → F.coeff β = 0 := fun β hβ ↦ by
          by_contra hne
          have hc := congrArg (fun Z ↦ Z.coeff β) hDF
          rw [coeff_twistedSeriesDerivation, coeff_zero] at hc
          exact hfiber_ne_zero β hβ (F.coeff β) hne hc
        have hF0_ker : expStageDeriv n ⟨F.coeff 0⟩ = 0 := by
          ext1
          rw [expStageDeriv, LexHahnSeries.toSeries_liftDerivation, LexHahnSeries.toSeries_zero]
          have hc := congrArg (fun Z ↦ Z.coeff 0) hDF
          rwa [coeff_twistedSeriesDerivation, map_zero, zero_mul, add_zero, coeff_zero] at hc
        obtain ⟨c, hc⟩ := (ih_ker ⟨F.coeff 0⟩).mp hF0_ker
        refine ⟨c, ?_⟩
        ext1; apply lexUncurry_injective; ext β g
        rw [LexHahnSeries.toSeries_algebraMap]
        have halg : (C c : ℝ⟦Γ1⟧) =
            embDomain (LexAddPair.inrOrderEmbedding
              (Γ₁ := ExpStageDelta n) (Γ₂ := (ExpStageGamma n))) (C c) := by
          rw [C_apply, C_apply, embDomain_single]; simp
        rw [halg, lexUncurryAlgEquiv_embDomain_inr]
        by_cases hβ0 : β = 0
        · subst hβ0; simpa [F, C_apply] using congrArg (fun z ↦ z.toSeries.coeff g) hc
        · rw [hF_vanish β hβ0, C_apply, coeff_single_of_ne hβ0]
      · rw [hc]; exact Derivation.map_algebraMap _ c
    · intro f hfpos hford
      have hfs : f.toSeries ≠ 0 := fun h0 ↦ ne_of_gt hfpos (by ext1; exact h0)
      let F := lexUncurryAlgEquiv f.toSeries
      have hF : F ≠ 0 := lexUncurry_eq_zero_iff.not.mpr hfs
      let β₀ : ExpStageDelta n := F.order
      let f₀ : ℝ⟦(ExpStageGamma n)⟧ := F.coeff β₀
      have hf₀ : f₀ ≠ 0 := coeff_order_eq_zero.not.mpr hF
      obtain ⟨hf_ord_eq, hf_lc_eq⟩ := orderTop_and_leadingCoeff_of_lexUncurry hfs
      change f.toSeries.orderTop = WithTop.some ⟨β₀, f₀.order⟩ at hf_ord_eq
      change f.toSeries.leadingCoeff = f₀.leadingCoeff at hf_lc_eq
      have hf₀_pos : 0 < (⟨f₀⟩ : LexHahnSeries (ExpStageGamma n) ℝ) := by
        rw [LexHahnSeries.pos_iff_leadingCoeff_pos, ← hf_lc_eq]
        exact LexHahnSeries.pos_iff_leadingCoeff_pos.mp hfpos
      have hpair_lt : (⟨β₀, f₀.order⟩ : Γ1) < 0 := by
        rwa [hf_ord_eq, WithTop.coe_lt_zero] at hford
      let DF := twistedSeriesDerivation (expStageRawDeriv n) w F
      have hDF_β₀_pos : 0 < (⟨DF.coeff β₀⟩ : LexHahnSeries (ExpStageGamma n) ℝ) := by
        rcases LexAddPair.lt_iff.mp hpair_lt with hβ_lt | ⟨hβ_eq, hf₀_lt⟩
        · have hβ_ne : β₀ ≠ 0 := ne_of_lt hβ_lt
          have hdb_pos : 0 < expStageDeriv n β₀.series := ih_pos β₀.series
            (ExpNewDual.lt_iff_series.mp hβ_lt)
            (ExpNewDual.orderTop_lt_zero_of_ne_zero isNewExpStage_lt_zero hβ_ne)
          have hdom : (w β₀).orderTop < (expStageRawDeriv n f₀ / f₀).orderTop :=
            ih_dom β₀ hβ_ne f₀ hf₀
          have hsum_pos : 0 < (⟨expStageRawDeriv n f₀ / f₀ + w β₀⟩ :
              LexHahnSeries (ExpStageGamma n) ℝ) := by
            by_cases hq0 : expStageRawDeriv n f₀ / f₀ = 0
            · rw [hq0, zero_add]
              have hw_eq : (⟨w β₀⟩ : LexHahnSeries (ExpStageGamma n) ℝ) =
                  expStageDeriv n β₀.series := by
                ext1; simp [w, expStageWeight, expStageDeriv]
              rwa [hw_eq]
            · have habs := abs_lt_abs_of_orderTop_ofLex
                (x := toLex (expStageRawDeriv n f₀ / f₀)) (y := toLex (w β₀)) hdom
              have hw_lex : (0 : Lex (ℝ⟦(ExpStageGamma n)⟧)) < toLex (w β₀) := by
                have hd_lex := LexHahnSeries.lt_iff_toLex.mp hdb_pos
                rwa [expStageDeriv, LexHahnSeries.toSeries_liftDerivation] at hd_lex
              rw [abs_of_pos hw_lex] at habs
              have hneg_lt : -(toLex (expStageRawDeriv n f₀ / f₀)) < toLex (w β₀) :=
                lt_of_le_of_lt (neg_le_abs _) habs
              exact LexHahnSeries.lt_iff_toLex.mpr (neg_lt_iff_pos_add'.mp hneg_lt)
          have hDF_eq : (⟨DF.coeff β₀⟩ : LexHahnSeries (ExpStageGamma n) ℝ) =
              ⟨f₀⟩ * ⟨expStageRawDeriv n f₀ / f₀ + w β₀⟩ := by
            ext1; dsimp only [DF]
            rw [coeff_twistedSeriesDerivation, LexHahnSeries.toSeries_mul, mul_add,
              mul_div_cancel₀ _ hf₀]; ring
          rw [hDF_eq]; exact mul_pos hf₀_pos hsum_pos
        · have hβ0 : β₀ = 0 := hβ_eq
          have hf₀_ord_lt : f₀.orderTop < 0 := by
            rwa [← order_eq_orderTop_of_ne_zero hf₀, WithTop.coe_lt_zero]
          have hdf₀_pos : 0 < expStageDeriv n ⟨f₀⟩ := ih_pos ⟨f₀⟩ hf₀_pos hf₀_ord_lt
          have hDF_eq : (⟨DF.coeff β₀⟩ : LexHahnSeries (ExpStageGamma n) ℝ) =
              expStageDeriv n ⟨f₀⟩ := by
            ext1; dsimp only [DF, expStageDeriv]
            rw [coeff_twistedSeriesDerivation, hβ0, map_zero, zero_mul, add_zero,
              LexHahnSeries.toSeries_liftDerivation, ← hβ0]
          rwa [hDF_eq]
      have hDF_ne : DF.coeff β₀ ≠ 0 := fun h0 ↦
        ne_of_gt hDF_β₀_pos (by ext1; rw [h0, LexHahnSeries.toSeries_zero])
      have hlc := (expStageNext_orderTop_and_lc hfs hDF_ne).2
      rw [LexHahnSeries.pos_iff_leadingCoeff_pos, LexHahnSeries.toSeries_liftDerivation]
      change 0 < (lexExtDerivation (expStageRawDeriv n) (expStageWeight n) f.toSeries).leadingCoeff
      rw [hlc]
      exact LexHahnSeries.pos_iff_leadingCoeff_pos.mp hDF_β₀_pos
/-- The constant subfield of `ExpTransseries` is `ℝ`. -/
theorem deriv_eq_zero_iff {f : ExpTransseries} :
    deriv f = 0 ↔ ∃ c : ℝ, f = algebraMap ℝ ExpTransseries c := by
  obtain ⟨n, fn, rfl⟩ := expChain.exists_of f
  change expChain.liftDerivation expStageDeriv expStageDeriv_comm (expChain.of n fn) = 0 ↔ _
  have hinj : Function.Injective (expChain.of n) := (expChain.of_strictMono n).injective
  rw [expChain.liftDerivation_of, ← map_zero (expChain.of n), hinj.eq_iff, (stage_hfield n).2.1 fn]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, AlgHom.commutes]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, hinj (by rw [hc, AlgHom.commutes])⟩⟩
/-- $H$-field monotonicity axiom (H1) for `ExpTransseries`: if `f > ℝ`, then `0 < deriv f`. -/
theorem deriv_pos_of_gt_real {f : ExpTransseries}
    (hf : ∀ c : ℝ, algebraMap ℝ ExpTransseries c < f) :
    0 < deriv f := by
  obtain ⟨n, fn, rfl⟩ := expChain.exists_of f
  have hfn_gt : ∀ c : ℝ, algebraMap ℝ (LexHahnSeries (ExpStageGamma n) ℝ) c < fn := fun c ↦
    (expChain.of_strictMono n).lt_iff_lt.mp (by simpa [AlgHom.commutes] using hf c)
  obtain ⟨hpos, hord⟩ := LexHahnSeries.gt_all_real_iff.mp hfn_gt
  change 0 < expChain.liftDerivation expStageDeriv expStageDeriv_comm (expChain.of n fn)
  rw [expChain.liftDerivation_of, ← map_zero (expChain.of n)]
  exact expChain.of_strictMono n ((stage_hfield n).2.2 fn hpos hord)
/-- $H$-field residue axiom (H2) for `ExpTransseries`: every element bounded by a real constant is
the sum of a real constant and an infinitesimal. -/
theorem exists_const_add_infinitesimal_of_bounded {f : ExpTransseries}
    (hbdd : ∃ B : ℝ, |f| ≤ algebraMap ℝ ExpTransseries B) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
      |f - algebraMap ℝ ExpTransseries c| < algebraMap ℝ ExpTransseries ε := by
  obtain ⟨n, fn, rfl⟩ := expChain.exists_of f
  have hfn_bdd : ∃ B : ℝ, |fn| ≤ algebraMap ℝ (LexHahnSeries (ExpStageGamma n) ℝ) B := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨B, (expChain.of_strictMono n).le_iff_le.mp ?_⟩
    rwa [map_abs_of_strictMono (expChain.of n) (expChain.of_strictMono n), AlgHom.commutes]
  obtain ⟨c, hc⟩ := LexHahnSeries.exists_const_add_infinitesimal_of_orderTop_nonneg
    (LexHahnSeries.bounded_by_real_iff.mp hfn_bdd)
  refine ⟨c, fun ε hε ↦ ?_⟩
  have hlt := expChain.of_strictMono n (hc ε hε)
  rwa [map_abs_of_strictMono (expChain.of n) (expChain.of_strictMono n),
    map_sub, AlgHom.commutes, AlgHom.commutes] at hlt

/-! ### 3. Upward shift `upShift` ($x \mapsto \exp(x)$) on `ExpTransseries` -/
private structure StageShiftPack (n : ℕ) where
  hom : (ExpStageGamma n) →+o (ExpStageGamma (n + 1))
  inj : Function.Injective hom
  maps_new : ∀ {g : (ExpStageGamma n)},
    IsNewExpStage n g → IsNewExpStage (n + 1) (hom g)
private noncomputable def mkBaseNew (r : ℝ) : ExpStageDelta 0 where
  series := ⟨single (⟨-1⟩ : BaseRealGroup) r⟩
  support_new g hg := by
    have hge : g = ⟨-1⟩ := by by_contra hne; exact hg (coeff_single_of_ne hne)
    rw [hge]; exact BaseRealGroup.lt_iff_val.mpr (by norm_num)
private noncomputable def stageShiftPack : ∀ n : ℕ, StageShiftPack n
  | 0 =>
    let homFun : BaseRealGroup → LexAddPair (ExpStageDelta 0) BaseRealGroup :=
      fun g ↦ ⟨mkBaseNew (-g.val), 0⟩
    have hstrict : StrictMono homFun := fun a b hab ↦ by
      have hab' : a.val < b.val := BaseRealGroup.lt_iff_val.mp hab
      refine LexAddPair.lt_iff.mpr (Or.inl ?_)
      rw [ExpNewDual.lt_iff_series, ← sub_pos, LexHahnSeries.pos_iff_leadingCoeff_pos]
      let d0 : ℝ⟦BaseRealGroup⟧ :=
        ((mkBaseNew (-a.val)).series - (mkBaseNew (-b.val)).series).toSeries
      have hsub : d0 = single (⟨-1⟩ : BaseRealGroup) (b.val - a.val) := by
        ext (q : BaseRealGroup)
        change (single (⟨-1⟩ : BaseRealGroup) (-a.val)).coeff q -
            (single (⟨-1⟩ : BaseRealGroup) (-b.val)).coeff q =
          (single (⟨-1⟩ : BaseRealGroup) (b.val - a.val)).coeff q
        by_cases hq : q = ⟨-1⟩
        · subst hq; rw [coeff_single_same, coeff_single_same, coeff_single_same]; ring
        · simp [coeff_single_of_ne hq]
      change 0 < d0.leadingCoeff
      rw [hsub, leadingCoeff_of_single]; linarith
    { hom :=
        { toFun := homFun
          map_zero' := by
            change homFun 0 = (0 : LexAddPair (ExpStageDelta 0) BaseRealGroup)
            ext1
            · ext1; ext1; change single (⟨-1⟩ : BaseRealGroup) (-0) = 0; simp
            · rfl
          map_add' := fun a b ↦ by
            change homFun (a + b) =
              (homFun a + homFun b : LexAddPair (ExpStageDelta 0) BaseRealGroup)
            ext1
            · ext1; ext1
              change single (⟨-1⟩ : BaseRealGroup) (-(a.val + b.val)) =
                single ⟨-1⟩ (-a.val) + single ⟨-1⟩ (-b.val)
              rw [neg_add, single_add]
            · simp [homFun]
          monotone' := hstrict.monotone }
      inj := hstrict.injective
      maps_new := fun {g} hg ↦ by
        have hgv : (g : BaseRealGroup).val < 0 := BaseRealGroup.lt_iff_val.mp hg
        change mkBaseNew (-(g : BaseRealGroup).val) < 0
        rw [ExpNewDual.lt_iff_series, ExpNewDual.series_zero,
          LexHahnSeries.pos_iff_leadingCoeff_pos]
        change 0 < (single (⟨-1⟩ : BaseRealGroup) (-(g : BaseRealGroup).val)).leadingCoeff
        rw [leadingCoeff_of_single]; linarith }
  | n + 1 =>
    let pack := stageShiftPack n
    let up_n := LexHahnSeries.embDomainAlgHom (R := ℝ) pack.hom pack.inj
    let hup_mono := LexHahnSeries.embDomainAlgHom_strictMono (R := ℝ) pack.hom pack.inj
    let shiftNew (β : ExpStageDelta n) : ExpStageDelta (n + 1) :=
      { series := up_n β.series
        support_new := fun p hp ↦ by
          rw [LexHahnSeries.toSeries_embDomainAlgHom, support_embDomain] at hp
          rcases hp with ⟨g, hg, rfl⟩
          rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
          exact pack.maps_new (β.support_new g hg) }
    let homFun : LexAddPair (ExpStageDelta n) (ExpStageGamma n) →
        LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1)) :=
      fun p ↦ ⟨shiftNew p.fst, pack.hom p.snd⟩
    have hstrict : StrictMono homFun := fun p q hpq ↦ by
      rw [LexAddPair.lt_iff] at hpq ⊢
      rcases hpq with hlt | ⟨heq, hlt₂⟩
      · exact Or.inl (hup_mono (ExpNewDual.lt_iff_series.mp hlt))
      · refine Or.inr ⟨?_, ((OrderHomClass.mono pack.hom).strictMono_of_injective pack.inj) hlt₂⟩
        ext1; change up_n p.fst.series = up_n q.fst.series; rw [heq]
    { hom :=
        { toFun := homFun
          map_zero' := by
            change homFun 0 =
              (0 : LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1)))
            ext1
            · ext1; change up_n 0 = 0; exact map_zero up_n
            · exact map_zero pack.hom
          map_add' := fun a b ↦ by
            change homFun (a + b) = (homFun a + homFun b :
              LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1)))
            ext1
            · ext1; change up_n (a.fst.series + b.fst.series) = _; exact map_add up_n _ _
            · exact map_add pack.hom _ _
          monotone' := hstrict.monotone }
      inj := hstrict.injective
      maps_new := fun {p} hp ↦ by
        change shiftNew p.fst < 0
        rw [ExpNewDual.lt_iff_series, ExpNewDual.series_zero]
        simpa [shiftNew] using hup_mono (ExpNewDual.lt_iff_series.mp hp) }
private noncomputable def stageUpAlgHom (n : ℕ) :
    LexHahnSeries (ExpStageGamma n) ℝ →ₐ[ℝ] LexHahnSeries (ExpStageGamma (n + 1)) ℝ :=
  LexHahnSeries.embDomainAlgHom (stageShiftPack n).hom (stageShiftPack n).inj
private lemma stageUpAlgHom_strictMono (n : ℕ) : StrictMono (stageUpAlgHom n) :=
  LexHahnSeries.embDomainAlgHom_strictMono (stageShiftPack n).hom (stageShiftPack n).inj
private lemma stageShift_inr (n : ℕ) (g : (ExpStageGamma n)) :
    (stageShiftPack (n + 1)).hom (expStageInrHom n g) =
      expStageInrHom (n + 1) ((stageShiftPack n).hom g) := by
  refine @LexAddPair.ext (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1)) _ _ ?_ ?_
  · change _ = (LexAddPair.inrOrderAddMonoidHom ((stageShiftPack n).hom g)).fst
    rw [inrHom_fst]
    ext1; change stageUpAlgHom n ((expStageInrHom n g).fst).series = 0
    have h0 : ((expStageInrHom n g :
        LexAddPair (ExpStageDelta n) (ExpStageGamma n))).fst = 0 := inrHom_fst g
    rw [h0, ExpNewDual.series_zero, map_zero]
  · change (stageShiftPack n).hom ((expStageInrHom n g :
        LexAddPair (ExpStageDelta n) (ExpStageGamma n)).snd) =
      (LexAddPair.inrOrderAddMonoidHom ((stageShiftPack n).hom g)).snd
    have hs : ((expStageInrHom n g :
        LexAddPair (ExpStageDelta n) (ExpStageGamma n))).snd = g := inrHom_snd g
    rw [hs, inrHom_snd]
private lemma stageUpAlgHom_comm (n : ℕ) (f : LexHahnSeries (ExpStageGamma n) ℝ) :
    stageUpAlgHom (n + 1) (expChain.step n f) = expChain.step (n + 1) (stageUpAlgHom n f) := by
  ext1; dsimp only [stageUpAlgHom, expChain]
  rw [LexHahnSeries.toSeries_embDomainAlgHom, LexHahnSeries.toSeries_embDomainAlgHom,
    LexHahnSeries.toSeries_embDomainAlgHom, LexHahnSeries.toSeries_embDomainAlgHom,
    embDomain_embDomain, embDomain_embDomain]
  congr 1; ext g
  simp only [RelEmbedding.trans_apply, coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
  exact stageShift_inr n g
private lemma stageUpAlgHom_transStep {a b : ℕ} (hab : a ≤ b)
    (f : LexHahnSeries (ExpStageGamma a) ℝ) :
    expChain.transStep (Nat.succ_le_succ hab) (stageUpAlgHom a f) =
      stageUpAlgHom b (expChain.transStep hab f) := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; simp
    · have hak' : a ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hab hak)
      rw [expChain.transStep_of_le_succ (Nat.succ_le_succ hak') (Nat.succ_le_succ hab),
        expChain.transStep_of_le_succ hak' hab, ih hak', stageUpAlgHom_comm]
/-- Underlying colimit map of the upward shift $x \mapsto \exp(x)$ on `ExpTransseries`. -/
noncomputable def upShiftFun (z : ExpTransseries) : ExpTransseries :=
  let n := (expChain.exists_of z).choose
  let f := (expChain.exists_of z).choose_spec.choose
  expChain.of (n + 1) (stageUpAlgHom n f)
private lemma upShiftFun_of (m : ℕ) (g : LexHahnSeries (ExpStageGamma m) ℝ) :
    upShiftFun (expChain.of m g) = expChain.of (m + 1) (stageUpAlgHom m g) := by
  let z := expChain.of m g
  let n := (expChain.exists_of z).choose
  let f := (expChain.exists_of z).choose_spec.choose
  have hz : expChain.of m g = expChain.of n f := (expChain.exists_of z).choose_spec.choose_spec
  change expChain.of (n + 1) (stageUpAlgHom n f) = expChain.of (m + 1) (stageUpAlgHom m g)
  let N := max m n
  have hm : m ≤ N := le_max_left m n
  have hn : n ≤ N := le_max_right m n
  have hstep_eq : expChain.transStep hm g = expChain.transStep hn f :=
    (expChain.of_strictMono N).injective <| by
      rw [expChain.of_transStep, expChain.of_transStep, hz]
  have hup_eq : expChain.transStep (Nat.succ_le_succ hn) (stageUpAlgHom n f) =
      expChain.transStep (Nat.succ_le_succ hm) (stageUpAlgHom m g) := by
    rw [stageUpAlgHom_transStep hn, stageUpAlgHom_transStep hm, hstep_eq]
  rw [← expChain.of_transStep (Nat.succ_le_succ hn), hup_eq,
    expChain.of_transStep (Nat.succ_le_succ hm)]
/-- Strictly monotone `ℝ`-algebra endomorphism `upShift : ExpTransseries →ₐ[ℝ] ExpTransseries`
substituting $\exp(x)$ for $x$. -/
noncomputable def upShift : ExpTransseries →ₐ[ℝ] ExpTransseries where
  toFun := upShiftFun
  map_one' := by conv_lhs => rw [← map_one (expChain.of 0)]; rw [upShiftFun_of, map_one, map_one]
  map_mul' a b := by
    obtain ⟨N, u, v, rfl, rfl⟩ := expChain.exists_of₂ a b
    rw [← map_mul, upShiftFun_of, map_mul, map_mul, upShiftFun_of, upShiftFun_of]
  map_zero' := by
    conv_lhs => rw [← map_zero (expChain.of 0)]; rw [upShiftFun_of, map_zero, map_zero]
  map_add' a b := by
    obtain ⟨N, u, v, rfl, rfl⟩ := expChain.exists_of₂ a b
    rw [← map_add, upShiftFun_of, map_add, map_add, upShiftFun_of, upShiftFun_of]
  commutes' r := by
    conv_lhs => rw [← AlgHom.commutes (expChain.of 0) r]
    rw [upShiftFun_of, AlgHom.commutes, AlgHom.commutes]
private lemma upShift_of (n : ℕ) (f : LexHahnSeries (ExpStageGamma n) ℝ) :
    upShift (expChain.of n f) = expChain.of (n + 1) (stageUpAlgHom n f) := upShiftFun_of n f
/-- `ExpTransseries.upShift` is strictly order-preserving. -/
theorem upShift_strictMono : StrictMono upShift := fun a b hab ↦ by
  obtain ⟨N, fa, fb, rfl, rfl⟩ := expChain.exists_of₂ a b
  rw [upShift_of, upShift_of]
  exact expChain.of_strictMono (N + 1)
    (stageUpAlgHom_strictMono N ((expChain.of_strictMono N).lt_iff_lt.mp hab))
private noncomputable def xStage : ∀ n : ℕ, LexHahnSeries (ExpStageGamma n) ℝ
  | 0 => xStage0
  | n + 1 => expChain.step n (xStage n)
private lemma of_xStage : ∀ n : ℕ, expChain.of n (xStage n) = x
  | 0 => rfl
  | k + 1 => by
    change expChain.of (k + 1) (expChain.step k (xStage k)) = x
    rw [expChain.of_step, of_xStage k]
private lemma stage0_fiber_up (h : LexHahnSeries (ExpStageGamma 0) ℝ) (q : BaseRealGroup) :
    (lexUncurryAlgEquiv ((stageUpAlgHom 0 h).toSeries :
      ℝ⟦LexAddPair (ExpStageDelta 0) BaseRealGroup⟧)).coeff (mkBaseNew (-q.val)) =
      C ((h.toSeries : ℝ⟦BaseRealGroup⟧).coeff q) := by
  let s1 : ℝ⟦LexAddPair (ExpStageDelta 0) BaseRealGroup⟧ := (stageUpAlgHom 0 h).toSeries
  let h0 : ℝ⟦BaseRealGroup⟧ := h.toSeries
  let q0 : (ExpStageGamma 0) := q
  change (lexUncurryAlgEquiv s1).coeff (mkBaseNew (-q.val)) = C (h0.coeff q)
  ext (u : BaseRealGroup); rw [coeff_lexUncurryAlgEquiv, C_apply]
  let u0 : (ExpStageGamma 0) := u
  change ((stageUpAlgHom 0 h).toSeries).coeff (toStageGamma 0 ⟨mkBaseNew (-q.val), u0⟩) =
    (single (0 : BaseRealGroup) (h0.coeff q)).coeff u
  by_cases hu0 : u = 0
  · subst hu0
    have heq : toStageGamma 0 ⟨mkBaseNew (-q.val), u0⟩ =
        orderEmbeddingOfInjectiveOrderAddMonoidHom (stageShiftPack 0).hom
          (stageShiftPack 0).inj q0 := by
      rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]; rfl
    rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom, heq, embDomain_coeff,
      coeff_single_same]
  · have hnot : toStageGamma 0 ⟨mkBaseNew (-q.val), u0⟩ ∉
        Set.range (orderEmbeddingOfInjectiveOrderAddMonoidHom (stageShiftPack 0).hom
          (stageShiftPack 0).inj) := fun ⟨z, hz⟩ ↦ by
      rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] at hz
      exact hu0 (congrArg LexAddPair.snd hz).symm
    rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom, embDomain_of_notMem_range hnot,
      coeff_single_of_ne hu0]
private lemma stage_deriv_upShift :
    ∀ (n : ℕ) (f : LexHahnSeries (ExpStageGamma n) ℝ),
      expStageDeriv (n + 1) (stageUpAlgHom n f) =
        stageUpAlgHom n (xStage n) * stageUpAlgHom n (expStageDeriv n f)
  | 0, f => by
    let Γ1 := LexAddPair (ExpStageDelta 0) BaseRealGroup
    let w0 : ExpStageDelta 0 →+ ℝ⟦BaseRealGroup⟧ := expStageWeight 0
    let s_f : ℝ⟦Γ1⟧ := (stageUpAlgHom 0 f).toSeries
    let lhs : ℝ⟦Γ1⟧ := (expStageDeriv 1 (stageUpAlgHom 0 f)).toSeries
    let rhs1 : ℝ⟦Γ1⟧ := (stageUpAlgHom 0 (xStage 0)).toSeries
    let rhs2 : ℝ⟦Γ1⟧ := (stageUpAlgHom 0 (expStageDeriv 0 f)).toSeries
    ext1; change lhs = rhs1 * rhs2
    apply lexUncurry_injective; ext β g; rw [lexUncurry_mul]
    have hlhs : lhs = lexExtDerivation baseRawDeriv w0 s_f := by
      change (expStageDeriv 1 (stageUpAlgHom 0 f)).toSeries = _
      rw [expStageDeriv, LexHahnSeries.toSeries_liftDerivation]; rfl
    rw [hlhs, lexUncurryAlgEquiv_lexExtDerivation, coeff_twistedSeriesDerivation]
    have hx0_uncurry : lexUncurryAlgEquiv rhs1 =
        single (mkBaseNew 1) (1 : ℝ⟦BaseRealGroup⟧) := by
      have hs : rhs1 = single (⟨mkBaseNew 1, 0⟩ : Γ1) (1 : ℝ) := by
        let m1 : (ExpStageGamma 0) := (⟨-1⟩ : BaseRealGroup)
        have hx_s : (xStage 0).toSeries = single m1 (1 : ℝ) := rfl
        have hs' : ((stageUpAlgHom 0 (xStage 0)).toSeries : ℝ⟦(ExpStageGamma 1)⟧) =
            single (toStageGamma 0 ⟨mkBaseNew 1, (0 : (ExpStageGamma 0))⟩) (1 : ℝ) := by
          rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom, hx_s, embDomain_single,
            coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
          have h1 : -((⟨-1⟩ : BaseRealGroup).val) = 1 := by change -(-1 : ℝ) = 1; norm_num
          have hp : (stageShiftPack 0).hom m1 =
              toStageGamma 0 ⟨mkBaseNew 1, (0 : (ExpStageGamma 0))⟩ := by
            change (⟨mkBaseNew (-((⟨-1⟩ : BaseRealGroup).val)), 0⟩ : Γ1) = ⟨mkBaseNew 1, 0⟩
            rw [h1]
          rw [hp]
        exact hs'
      rw [hs, lexUncurryAlgEquiv_single]; rfl
    rw [hx0_uncurry, coeff_single_mul, one_mul]
    by_cases hβ : ∃ q : BaseRealGroup, β = mkBaseNew (-q.val)
    · rcases hβ with ⟨q, rfl⟩
      have hsub_β : mkBaseNew (-q.val) - mkBaseNew 1 =
          mkBaseNew (-((⟨q.val + 1⟩ : BaseRealGroup).val)) := by
        ext1; ext1; ext (u : BaseRealGroup)
        change (single (⟨-1⟩ : BaseRealGroup) (-q.val)).coeff u -
            (single (⟨-1⟩ : BaseRealGroup) 1).coeff u =
          (single (⟨-1⟩ : BaseRealGroup) (-(q.val + 1))).coeff u
        by_cases hu : u = ⟨-1⟩
        · subst hu; rw [coeff_single_same, coeff_single_same, coeff_single_same]; ring
        · simp [coeff_single_of_ne hu]
      let f0_raw : ℝ⟦BaseRealGroup⟧ := f.toSeries
      have hfib1 := stage0_fiber_up f q
      change (lexUncurryAlgEquiv s_f).coeff (mkBaseNew (-q.val)) = C (f0_raw.coeff q) at hfib1
      have hfib2 := stage0_fiber_up (expStageDeriv 0 f) ⟨q.val + 1⟩
      change (lexUncurryAlgEquiv rhs2).coeff (mkBaseNew (-((⟨q.val + 1⟩ : BaseRealGroup).val))) =
        C (((expStageDeriv 0 f).toSeries : ℝ⟦BaseRealGroup⟧).coeff ⟨q.val + 1⟩) at hfib2
      rw [hfib1, hsub_β, hfib2]
      have hd_const : baseRawDeriv (C (f0_raw.coeff q)) = 0 := by
        rw [C_eq_algebraMap]; exact Derivation.map_algebraMap baseRawDeriv (f0_raw.coeff q)
      have hw_mk : w0 (mkBaseNew (-q.val)) = C (-q.val) := by
        let mb : ℝ⟦BaseRealGroup⟧ := (mkBaseNew (-q.val)).series.toSeries
        change baseRawDeriv mb = C (-q.val)
        ext (u : BaseRealGroup); rw [baseRawDeriv_coeff, C_apply]
        change -(u.val - 1) * (single (⟨-1⟩ : BaseRealGroup) (-q.val)).coeff ⟨u.val - 1⟩ = _
        by_cases hu0 : u = 0
        · subst hu0
          have h1 : (⟨(0 : BaseRealGroup).val - 1⟩ : BaseRealGroup) = ⟨-1⟩ := by ext; simp
          rw [h1, coeff_single_same, coeff_single_same, BaseRealGroup.val_zero]; ring
        · have hne : (⟨u.val - 1⟩ : BaseRealGroup) ≠ ⟨-1⟩ := fun h ↦ hu0 <| by
            ext; rw [BaseRealGroup.val_zero]; linarith [congrArg BaseRealGroup.val h]
          rw [coeff_single_of_ne hne, coeff_single_of_ne hu0, mul_zero]
      have hdf_raw : ((expStageDeriv 0 f).toSeries : ℝ⟦BaseRealGroup⟧) = baseRawDeriv f0_raw :=
        LexHahnSeries.toSeries_liftDerivation baseRawDeriv ⟨f0_raw⟩
      change (baseRawDeriv (C (f0_raw.coeff q)) +
          w0 (mkBaseNew (-q.val)) * C (f0_raw.coeff q)).coeff g =
        (C (((expStageDeriv 0 f).toSeries : ℝ⟦BaseRealGroup⟧).coeff ⟨q.val + 1⟩)).coeff g
      rw [hdf_raw, hd_const, zero_add, hw_mk, ← map_mul C, baseRawDeriv_coeff]
      have hq1 : (⟨q.val + 1 - 1⟩ : BaseRealGroup) = q := by ext; ring
      have hneg : -(q.val + 1 - 1) = -q.val := by ring
      rw [hq1, hneg]
    · have hnot₁ : ∀ u : (ExpStageGamma 0), toStageGamma 0 ⟨β, u⟩ ∉
          Set.range (orderEmbeddingOfInjectiveOrderAddMonoidHom (stageShiftPack 0).hom
            (stageShiftPack 0).inj) := fun u ⟨z, hz⟩ ↦ by
        rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] at hz
        exact hβ ⟨z, (congrArg LexAddPair.fst hz).symm⟩
      have hnot₂ : ∀ u : (ExpStageGamma 0), toStageGamma 0 ⟨β - mkBaseNew 1, u⟩ ∉
          Set.range (orderEmbeddingOfInjectiveOrderAddMonoidHom (stageShiftPack 0).hom
            (stageShiftPack 0).inj) := fun u ⟨z, hz⟩ ↦ by
        apply hβ; rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] at hz
        refine ⟨⟨(z : BaseRealGroup).val - 1⟩, ?_⟩
        have hadd_eq : β = mkBaseNew (-(z : BaseRealGroup).val) + mkBaseNew 1 :=
          eq_add_of_sub_eq (congrArg LexAddPair.fst hz).symm
        rw [hadd_eq]; ext1; ext1; ext (v : BaseRealGroup)
        change (single (⟨-1⟩ : BaseRealGroup) (-(z : BaseRealGroup).val)).coeff v +
            (single (⟨-1⟩ : BaseRealGroup) 1).coeff v =
          (single (⟨-1⟩ : BaseRealGroup) (-((z : BaseRealGroup).val - 1))).coeff v
        by_cases hv : v = ⟨-1⟩
        · subst hv; rw [coeff_single_same, coeff_single_same, coeff_single_same]; ring
        · simp [coeff_single_of_ne hv]
      have hf1 : (lexUncurryAlgEquiv s_f).coeff β = 0 := by
        ext u; rw [coeff_lexUncurryAlgEquiv]
        change ((stageUpAlgHom 0 f).toSeries).coeff (toStageGamma 0 ⟨β, u⟩) = 0
        rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom,
          embDomain_of_notMem_range (hnot₁ u)]
      have hf2 : (lexUncurryAlgEquiv rhs2).coeff (β - mkBaseNew 1) = 0 := by
        ext u; rw [coeff_lexUncurryAlgEquiv]
        change ((stageUpAlgHom 0 (expStageDeriv 0 f)).toSeries).coeff
          (toStageGamma 0 ⟨β - mkBaseNew 1, u⟩) = 0
        rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom,
          embDomain_of_notMem_range (hnot₂ u)]
      rw [hf1, hf2, map_zero, mul_zero, add_zero, coeff_zero]
  | n + 1, f => by
    have ih := stage_deriv_upShift n
    let Γ1 := LexAddPair (ExpStageDelta n) (ExpStageGamma n)
    let Γ2 := LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1))
    let s_up : ℝ⟦Γ2⟧ := (stageUpAlgHom (n + 1) f).toSeries
    let lhs : ℝ⟦Γ2⟧ := (expStageDeriv (n + 2) (stageUpAlgHom (n + 1) f)).toSeries
    let rhs1 : ℝ⟦Γ2⟧ := (stageUpAlgHom (n + 1) (xStage (n + 1))).toSeries
    let rhs2 : ℝ⟦Γ2⟧ := (stageUpAlgHom (n + 1) (expStageDeriv (n + 1) f)).toSeries
    ext1; change lhs = rhs1 * rhs2
    apply lexUncurry_injective; ext γ g; rw [lexUncurry_mul]
    have hlhs : lhs =
        lexExtDerivation (expStageRawDeriv (n + 1)) (expStageWeight (n + 1)) s_up := by
      change (expStageDeriv (n + 2) (stageUpAlgHom (n + 1) f)).toSeries = _
      rw [expStageDeriv, LexHahnSeries.toSeries_liftDerivation]; rfl
    have hexpX_uncurry : lexUncurryAlgEquiv rhs1 = C (stageUpAlgHom n (xStage n)).toSeries := by
      have hcomm : rhs1 = (expChain.step (n + 1) (stageUpAlgHom n (xStage n))).toSeries :=
        congrArg LexHahnSeries.toSeries (stageUpAlgHom_comm n (xStage n))
      have hemb : (expChain.step (n + 1) (stageUpAlgHom n (xStage n))).toSeries =
          (embDomain (LexAddPair.inrOrderEmbedding
            (Γ₁ := ExpStageDelta (n + 1)) (Γ₂ := (ExpStageGamma (n + 1))))
            (stageUpAlgHom n (xStage n)).toSeries : ℝ⟦Γ2⟧) := by
        dsimp only [expChain]
        rw [LexHahnSeries.toSeries_embDomainAlgHom, expStageInrOrderEmbedding_eq]; rfl
      rw [hcomm, hemb, lexUncurryAlgEquiv_embDomain_inr]
    rw [hlhs, lexUncurryAlgEquiv_lexExtDerivation, coeff_twistedSeriesDerivation,
      hexpX_uncurry, C_mul_eq_smul, coeff_smul, smul_eq_mul]
    let shiftNew (β : ExpStageDelta n) : ExpStageDelta (n + 1) :=
      ((stageShiftPack (n + 1)).hom ⟨β, 0⟩).fst
    have hfiber_up : ∀ (h : LexHahnSeries (ExpStageGamma (n + 1)) ℝ)
        (β : ExpStageDelta n),
        (lexUncurryAlgEquiv ((stageUpAlgHom (n + 1) h).toSeries : ℝ⟦Γ2⟧)).coeff (shiftNew β) =
          (stageUpAlgHom n ⟨(lexUncurryAlgEquiv (h.toSeries : ℝ⟦Γ1⟧)).coeff β⟩).toSeries :=
      fun h β ↦ by
      let sh : ℝ⟦Γ2⟧ := (stageUpAlgHom (n + 1) h).toSeries
      let h1 : ℝ⟦Γ1⟧ := h.toSeries
      change (lexUncurryAlgEquiv sh).coeff (shiftNew β) =
        (stageUpAlgHom n ⟨(lexUncurryAlgEquiv h1).coeff β⟩).toSeries
      ext v; rw [coeff_lexUncurryAlgEquiv]
      change ((stageUpAlgHom (n + 1) h).toSeries).coeff (toStageGamma (n + 1) ⟨shiftNew β, v⟩) = _
      by_cases hv : v ∈ Set.range (orderEmbeddingOfInjectiveOrderAddMonoidHom
          (stageShiftPack n).hom (stageShiftPack n).inj)
      · rcases hv with ⟨u, hv_eq⟩
        have hp_eq : toStageGamma (n + 1) ⟨shiftNew β, v⟩ =
            orderEmbeddingOfInjectiveOrderAddMonoidHom (stageShiftPack (n + 1)).hom
              (stageShiftPack (n + 1)).inj (toStageGamma n ⟨β, u⟩) := by
          rw [← hv_eq, coe_orderEmbeddingOfInjectiveOrderAddMonoidHom,
            coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
          rfl
        rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom, hp_eq, embDomain_coeff,
          ← hv_eq, stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom, embDomain_coeff]
        exact (coeff_lexUncurryAlgEquiv h1 β u).symm
      · have hp_not : toStageGamma (n + 1) ⟨shiftNew β, v⟩ ∉
            Set.range (orderEmbeddingOfInjectiveOrderAddMonoidHom (stageShiftPack (n + 1)).hom
              (stageShiftPack (n + 1)).inj) := fun ⟨⟨_, u⟩, hau⟩ ↦ by
          rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] at hau
          have hu_snd : (stageShiftPack n).hom u = v := congrArg (fun p : Γ2 ↦ p.snd) hau
          exact hv ⟨u, by rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]; exact hu_snd⟩
        rw [stageUpAlgHom, stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom,
          LexHahnSeries.toSeries_embDomainAlgHom, embDomain_of_notMem_range hp_not,
          embDomain_of_notMem_range hv]
    let f1 : ℝ⟦Γ1⟧ := f.toSeries
    by_cases hγ : ∃ β : ExpStageDelta n, γ = shiftNew β
    · rcases hγ with ⟨β, rfl⟩
      have hfib1 := hfiber_up f β
      change (lexUncurryAlgEquiv s_up).coeff (shiftNew β) =
        (stageUpAlgHom n ⟨(lexUncurryAlgEquiv f1).coeff β⟩).toSeries at hfib1
      have hfib2 := hfiber_up (expStageDeriv (n + 1) f) β
      change (lexUncurryAlgEquiv rhs2).coeff (shiftNew β) =
        (stageUpAlgHom n ⟨(lexUncurryAlgEquiv
          ((expStageDeriv (n + 1) f).toSeries : ℝ⟦Γ1⟧)).coeff β⟩).toSeries at hfib2
      rw [hfib1, hfib2]
      have hdf1 : ((expStageDeriv (n + 1) f).toSeries : ℝ⟦Γ1⟧) =
          lexExtDerivation (expStageRawDeriv n) (expStageWeight n) f1 :=
        LexHahnSeries.toSeries_liftDerivation _ ⟨f1⟩
      rw [hdf1, lexUncurryAlgEquiv_lexExtDerivation, coeff_twistedSeriesDerivation]
      let cβ : LexHahnSeries (ExpStageGamma n) ℝ := ⟨(lexUncurryAlgEquiv f1).coeff β⟩
      have h1 := congrArg LexHahnSeries.toSeries (ih cβ)
      have h2 := congrArg LexHahnSeries.toSeries (ih β.series)
      simp only [expStageDeriv, LexHahnSeries.toSeries_liftDerivation,
        LexHahnSeries.toSeries_mul] at h1 h2
      have hshift_series : (shiftNew β).series = stageUpAlgHom n β.series := rfl
      have hrhs_eq :
          (⟨expStageRawDeriv n cβ.toSeries + expStageWeight n β * cβ.toSeries⟩ :
            LexHahnSeries (ExpStageGamma n) ℝ) =
          expStageDeriv n cβ + expStageDeriv n β.series * cβ := by
        ext1; simp only [expStageDeriv, expStageWeight, LexHahnSeries.toSeries_add,
          LexHahnSeries.toSeries_mul, LexHahnSeries.toSeries_liftDerivation]; rfl
      change (expStageRawDeriv (n + 1) (stageUpAlgHom n cβ).toSeries +
          expStageRawDeriv (n + 1) (shiftNew β).series.toSeries *
            (stageUpAlgHom n cβ).toSeries).coeff g =
        ((stageUpAlgHom n (xStage n)).toSeries *
          (stageUpAlgHom n ⟨expStageRawDeriv n cβ.toSeries +
            expStageWeight n β * cβ.toSeries⟩).toSeries).coeff g
      rw [hshift_series, h1, h2, hrhs_eq, map_add (stageUpAlgHom n), map_mul (stageUpAlgHom n)]
      simp only [expStageDeriv, LexHahnSeries.toSeries_add, LexHahnSeries.toSeries_mul]
      congr 1; ring
    · have hnot : ∀ (h : LexHahnSeries (ExpStageGamma (n + 1)) ℝ),
          (lexUncurryAlgEquiv ((stageUpAlgHom (n + 1) h).toSeries : ℝ⟦Γ2⟧)).coeff γ = 0 :=
        fun h ↦ by
        let sh : ℝ⟦Γ2⟧ := (stageUpAlgHom (n + 1) h).toSeries
        change (lexUncurryAlgEquiv sh).coeff γ = 0
        ext v; rw [coeff_lexUncurryAlgEquiv]
        change ((stageUpAlgHom (n + 1) h).toSeries).coeff (toStageGamma (n + 1) ⟨γ, v⟩) = 0
        have hp_not : toStageGamma (n + 1) ⟨γ, v⟩ ∉
            Set.range (orderEmbeddingOfInjectiveOrderAddMonoidHom (stageShiftPack (n + 1)).hom
              (stageShiftPack (n + 1)).inj) := fun ⟨⟨β, _⟩, hbu⟩ ↦ by
          rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] at hbu
          exact hγ ⟨β, (congrArg LexAddPair.fst hbu).symm⟩
        rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom,
          embDomain_of_notMem_range hp_not]
      have hn1 := hnot f
      change (lexUncurryAlgEquiv s_up).coeff γ = 0 at hn1
      have hn2 := hnot (expStageDeriv (n + 1) f)
      change (lexUncurryAlgEquiv rhs2).coeff γ = 0 at hn2
      rw [hn1, hn2, map_zero, mul_zero, add_zero, mul_zero, coeff_zero]
/-- Chain-rule twist `deriv (upShift f) = upShift x * upShift (deriv f)` on `ExpTransseries`. -/
theorem deriv_upShift (f : ExpTransseries) :
    deriv (upShift f) = upShift x * upShift (deriv f) := by
  obtain ⟨n, fn, rfl⟩ := expChain.exists_of f
  rw [← of_xStage n, upShift_of, upShift_of]
  change expChain.liftDerivation expStageDeriv expStageDeriv_comm
      (expChain.of (n + 1) (stageUpAlgHom n fn)) =
    expChain.of (n + 1) (stageUpAlgHom n (xStage n)) *
      upShift (expChain.liftDerivation expStageDeriv expStageDeriv_comm (expChain.of n fn))
  rw [expChain.liftDerivation_of, expChain.liftDerivation_of, upShift_of, ← map_mul,
    stage_deriv_upShift]
private noncomputable def xExp : ∀ n : ℕ, (ExpStageGamma n)
  | 0 => (⟨-1⟩ : BaseRealGroup)
  | n + 1 => expStageInrHom n (xExp n)
private lemma xStage_toSeries_eq_single :
    ∀ n : ℕ, (xStage n).toSeries = single (xExp n) (1 : ℝ)
  | 0 => rfl
  | k + 1 => by
    dsimp only [xStage, expChain, xExp]
    rw [LexHahnSeries.toSeries_embDomainAlgHom, xStage_toSeries_eq_single k,
      embDomain_single, coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
private lemma expStageInrHom_fst (n : ℕ) (g : (ExpStageGamma n)) :
    ((expStageInrHom n g :
      LexAddPair (ExpStageDelta n) (ExpStageGamma n))).fst = 0 :=
  inrHom_fst g
private lemma expStageInrHom_snd (n : ℕ) (g : (ExpStageGamma n)) :
    ((expStageInrHom n g :
      LexAddPair (ExpStageDelta n) (ExpStageGamma n))).snd = g :=
  inrHom_snd g
private lemma stageShift_lt_xExp :
    ∀ (n : ℕ) {γ : (ExpStageGamma n)}, γ < 0 → (stageShiftPack n).hom γ < xExp (n + 1)
  | 0, γ, hγ => by
    have hnew : ((stageShiftPack 0).hom γ :
        LexAddPair (ExpStageDelta 0) BaseRealGroup).fst < 0 :=
      (stageShiftPack 0).maps_new hγ
    have hx_fst : (xExp 1 : LexAddPair (ExpStageDelta 0) BaseRealGroup).fst = 0 :=
      expStageInrHom_fst 0 (xExp 0)
    exact LexAddPair.lt_iff.mpr (Or.inl (by rwa [hx_fst]))
  | n + 1, p, hp => by
    let p' : LexAddPair (ExpStageDelta n) (ExpStageGamma n) := p
    rcases LexAddPair.lt_iff.mp (show p' < 0 from hp) with hfst | ⟨hfst0, hsnd⟩
    · have hnew : ((stageShiftPack (n + 1)).hom p :
          LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1))).fst < 0 :=
        (stageShiftPack (n + 1)).maps_new hfst
      have hx_fst : (xExp (n + 2) :
          LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1))).fst = 0 :=
        expStageInrHom_fst (n + 1) (xExp (n + 1))
      exact LexAddPair.lt_iff.mpr (Or.inl (by rwa [hx_fst]))
    · have hp_eq : p = expStageInrHom n p'.snd := by
        change p' = (expStageInrHom n p'.snd :
          LexAddPair (ExpStageDelta n) (ExpStageGamma n))
        ext1
        · rw [hfst0, expStageInrHom_fst]; rfl
        · exact (expStageInrHom_snd n p'.snd).symm
      rw [hp_eq, stageShift_inr]
      change ((expStageInrHom (n + 1) ((stageShiftPack n).hom p'.snd) :
          LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1)))) <
        (expStageInrHom (n + 1) (xExp (n + 1)) :
          LexAddPair (ExpStageDelta (n + 1)) (ExpStageGamma (n + 1)))
      refine LexAddPair.lt_iff.mpr (Or.inr ⟨?_, ?_⟩)
      · rw [expStageInrHom_fst, expStageInrHom_fst]
      · rw [expStageInrHom_snd, expStageInrHom_snd]
        exact stageShift_lt_xExp n hsnd
/-- If `f > ℝ` in `ExpTransseries`, then `x < upShift f`. -/
theorem x_lt_upShift_of_gt_real {f : ExpTransseries}
    (hf : ∀ c : ℝ, algebraMap ℝ ExpTransseries c < f) :
    x < upShift f := by
  obtain ⟨n, fn, rfl⟩ := expChain.exists_of f
  have hfn_gt : ∀ c : ℝ, algebraMap ℝ (LexHahnSeries (ExpStageGamma n) ℝ) c < fn := fun c ↦
    (expChain.of_strictMono n).lt_iff_lt.mp (by simpa [AlgHom.commutes] using hf c)
  obtain ⟨hpos, hord⟩ := LexHahnSeries.gt_all_real_iff.mp hfn_gt
  have hfns : fn.toSeries ≠ 0 := fun h0 ↦ ne_of_gt hpos (by ext1; exact h0)
  have hord_lt_zero : fn.toSeries.order < 0 := by
    rwa [← order_eq_orderTop_of_ne_zero hfns, WithTop.coe_lt_zero] at hord
  have hup_pos : 0 < stageUpAlgHom n fn := by simpa using stageUpAlgHom_strictMono n hpos
  have hup_ord : (stageUpAlgHom n fn).toSeries.orderTop =
      WithTop.some ((stageShiftPack n).hom fn.toSeries.order) := by
    rw [stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom]
    refine orderTop_eq_of_le ?_ fun q hq ↦ ?_
    · rw [support_embDomain]
      exact ⟨fn.toSeries.order, coeff_order_eq_zero.not.mpr hfns,
        by simp [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]⟩
    · rw [support_embDomain] at hq
      rcases hq with ⟨a, ha, rfl⟩
      rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
      have hle : fn.toSeries.order ≤ a := by
        rw [← WithTop.coe_le_coe, order_eq_orderTop_of_ne_zero hfns]
        exact orderTop_le_of_coeff_ne_zero ha
      exact OrderHomClass.mono (stageShiftPack n).hom hle
  have hx_ord : (xStage (n + 1)).toSeries.orderTop = WithTop.some (xExp (n + 1)) := by
    rw [xStage_toSeries_eq_single, orderTop_single one_ne_zero]
  have hx_pos : 0 < xStage (n + 1) := by
    rw [LexHahnSeries.pos_iff_leadingCoeff_pos, xStage_toSeries_eq_single, leadingCoeff_of_single]
    norm_num
  have hord_cmp : (stageUpAlgHom n fn).toSeries.orderTop < (xStage (n + 1)).toSeries.orderTop := by
    rw [hup_ord, hx_ord, WithTop.coe_lt_coe]; exact stageShift_lt_xExp n hord_lt_zero
  have habs :
      |(toLex (xStage (n + 1)).toSeries : Lex (ℝ⟦(ExpStageGamma (n + 1))⟧))| <
        |toLex (stageUpAlgHom n fn).toSeries| :=
    abs_lt_abs_of_orderTop_ofLex hord_cmp
  rw [abs_of_pos (LexHahnSeries.lt_iff_toLex.mp hx_pos),
    abs_of_pos (LexHahnSeries.lt_iff_toLex.mp hup_pos)] at habs
  rw [← of_xStage (n + 1), upShift_of]
  exact expChain.of_strictMono (n + 1) (LexHahnSeries.lt_iff_toLex.mpr habs)
end ExpTransseries

/-! ### 4. Logarithmic-exponential transseries field $\mathbb{T} = \mathrm{LETransseries}$ -/
/-- Constant-object directed chain iterating `ExpTransseries.upShift`. -/
noncomputable abbrev leChain : NatOrderedFieldChain ℝ (fun _ ↦ ExpTransseries) :=
  NatOrderedFieldChain.constEndo ExpTransseries.upShift ExpTransseries.upShift_strictMono
/-- The linearly ordered differential field
$\mathbb{T} = \mathbb{R}\llbracket x^{\mathbb{R}}\rrbracket^{\mathrm{LE}}$ of
logarithmic-exponential transseries over $\mathbb{R}$. -/
abbrev LETransseries : Type := leChain.Colimit
namespace LETransseries
/-- Canonical `ℝ`-derivation on `LETransseries` lifted via logarithmic prefix products. -/
noncomputable def deriv : Derivation ℝ LETransseries LETransseries :=
  NatOrderedFieldChain.liftTwistedDerivation ExpTransseries.upShift
    ExpTransseries.upShift_strictMono ExpTransseries.deriv ExpTransseries.x_pos
    ExpTransseries.deriv_upShift
/-- Canonical `Differential` (`′`) instance on `LETransseries`. -/
noncomputable instance instDifferential : Differential LETransseries where
  deriv := deriv.restrictScalars ℤ
/-- Iterated logarithm $\ell_k \in \mathbb{T}$ ($\ell_0 = x$, $\ell_{k+1} = \log \ell_k$). -/
noncomputable def iterLog (k : ℕ) : LETransseries := leChain.of k ExpTransseries.x
/-- The distinguished positive infinite variable $x = \ell_0 \in \mathbb{T}$. -/
noncomputable def x : LETransseries := iterLog 0
@[simp] theorem iterLog_zero : iterLog 0 = x := by rfl
private lemma prefixProd_eq_prod_iterLog : ∀ k : ℕ,
    (NatOrderedFieldChain.chainPrefixProd ExpTransseries.upShift
      ExpTransseries.upShift_strictMono ExpTransseries.x k : LETransseries) =
    ∏ m ∈ Finset.range k, iterLog m
  | 0 => by dsimp only [LETransseries, leChain]; simp
  | k + 1 => by
    rw [NatOrderedFieldChain.chainPrefixProd_succ, Finset.prod_range_succ,
      ← prefixProd_eq_prod_iterLog k]; rfl
private lemma deriv_of (k : ℕ) (fk : ExpTransseries) :
    deriv (leChain.of k fk) =
      (NatOrderedFieldChain.chainPrefixProd ExpTransseries.upShift
        ExpTransseries.upShift_strictMono ExpTransseries.x k : LETransseries)⁻¹ *
        leChain.of k (ExpTransseries.deriv fk) := by
  dsimp only [deriv, leChain, LETransseries]
  exact NatOrderedFieldChain.liftTwistedDerivation_of _ _ _ _ _ k fk
/-- Derivative formula $\ell_k' = (\prod_{m < k} \ell_m)^{-1}$ in $\mathbb{T}$. -/
theorem deriv_iterLog (k : ℕ) : deriv (iterLog k) = (∏ m ∈ Finset.range k, iterLog m)⁻¹ := by
  rw [iterLog, deriv_of, ExpTransseries.deriv_x, map_one, mul_one, ← prefixProd_eq_prod_iterLog k]
/-- Derivative identity `deriv x = 1` in `LETransseries`. -/
@[simp] theorem deriv_x : deriv x = 1 := by
  rw [← iterLog_zero, deriv_iterLog, Finset.prod_range_zero, inv_one]
/-- Every iterated logarithm $\ell_k$ strictly exceeds every real constant in $\mathbb{T}$. -/
theorem real_lt_iterLog (k : ℕ) (c : ℝ) : algebraMap ℝ LETransseries c < iterLog k := by
  simpa [iterLog, AlgHom.commutes] using leChain.of_strictMono k (ExpTransseries.real_lt_x c)
/-- Every iterated logarithm $\ell_k$ is strictly positive in $\mathbb{T}$. -/
theorem iterLog_pos (k : ℕ) : 0 < iterLog k := by simpa using real_lt_iterLog k 0
/-- `LETransseries.x` is strictly positive in $\mathbb{T}$. -/
theorem x_pos : 0 < x := iterLog_pos 0
/-- Strict growth separation $\ell_{k+1} < \ell_k$ for all $k \in \mathbb{N}$. -/
theorem iterLog_succ_lt (k : ℕ) : iterLog (k + 1) < iterLog k := by
  have hlt := leChain.of_strictMono (k + 1)
    (ExpTransseries.x_lt_upShift_of_gt_real ExpTransseries.real_lt_x)
  have hs : leChain.of (k + 1) (ExpTransseries.upShift ExpTransseries.x) = iterLog k := by
    dsimp only [leChain, iterLog]
    simpa [NatOrderedFieldChain.constEndo_step] using (NatOrderedFieldChain.constEndo
      ExpTransseries.upShift ExpTransseries.upShift_strictMono).of_step k ExpTransseries.x
  rwa [hs] at hlt
/-- Coinitiality of $(\ell_k)_{k \in \mathbb{N}}$ in $\mathbb{T}^{>\mathbb{R}}$: for every
$t \in \mathbb{T}$ strictly greater than all real constants, $\exists k$, $\ell_k < t$. -/
theorem exists_iterLog_lt_of_gt_real {t : LETransseries}
    (ht : ∀ c : ℝ, algebraMap ℝ LETransseries c < t) : ∃ k : ℕ, iterLog k < t := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  have hfk_gt : ∀ c : ℝ, algebraMap ℝ ExpTransseries c < fk := fun c ↦
    (leChain.of_strictMono k).lt_iff_lt.mp (by simpa [AlgHom.commutes] using ht c)
  refine ⟨k + 1, ?_⟩
  have hlt := leChain.of_strictMono (k + 1) (ExpTransseries.x_lt_upShift_of_gt_real hfk_gt)
  have hs : leChain.of (k + 1) (ExpTransseries.upShift fk) = leChain.of k fk := by
    dsimp only [leChain]
    simpa [NatOrderedFieldChain.constEndo_step] using (NatOrderedFieldChain.constEndo
      ExpTransseries.upShift ExpTransseries.upShift_strictMono).of_step k fk
  rwa [hs] at hlt
/-- The constant subfield of $\mathbb{T} = \mathrm{LETransseries}$ is $\mathbb{R}$. -/
theorem deriv_eq_zero_iff {t : LETransseries} :
    deriv t = 0 ↔ ∃ c : ℝ, t = algebraMap ℝ LETransseries c := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  have hP_pos : 0 < (NatOrderedFieldChain.chainPrefixProd ExpTransseries.upShift
      ExpTransseries.upShift_strictMono ExpTransseries.x k : LETransseries) :=
    NatOrderedFieldChain.chainPrefixProd_pos ExpTransseries.upShift
      ExpTransseries.upShift_strictMono ExpTransseries.x_pos k
  have hinj : Function.Injective (leChain.of k) := (leChain.of_strictMono k).injective
  rw [deriv_of, mul_eq_zero, or_iff_right (inv_ne_zero (ne_of_gt hP_pos)),
    ← map_zero (leChain.of k), hinj.eq_iff, ExpTransseries.deriv_eq_zero_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, AlgHom.commutes]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, hinj (by rw [hc, AlgHom.commutes])⟩⟩
/-- $H$-field monotonicity axiom (H1) for $\mathbb{T}$: if $t > \mathbb{R}$, then $0 < t'$. -/
theorem deriv_pos_of_gt_real {t : LETransseries}
    (ht : ∀ c : ℝ, algebraMap ℝ LETransseries c < t) : 0 < deriv t := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  have hfk_gt : ∀ c : ℝ, algebraMap ℝ ExpTransseries c < fk := fun c ↦
    (leChain.of_strictMono k).lt_iff_lt.mp (by simpa [AlgHom.commutes] using ht c)
  have hP_pos : 0 < (NatOrderedFieldChain.chainPrefixProd ExpTransseries.upShift
      ExpTransseries.upShift_strictMono ExpTransseries.x k : LETransseries) :=
    NatOrderedFieldChain.chainPrefixProd_pos ExpTransseries.upShift
      ExpTransseries.upShift_strictMono ExpTransseries.x_pos k
  rw [deriv_of]
  exact mul_pos (inv_pos.mpr hP_pos)
    (by simpa using leChain.of_strictMono k (ExpTransseries.deriv_pos_of_gt_real hfk_gt))
/-- $H$-field residue axiom (H2) for $\mathbb{T}$: every element bounded by a real constant is the
sum of a real constant and an infinitesimal. -/
theorem exists_const_add_infinitesimal_of_bounded {t : LETransseries}
    (hbdd : ∃ B : ℝ, |t| ≤ algebraMap ℝ LETransseries B) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
      |t - algebraMap ℝ LETransseries c| < algebraMap ℝ LETransseries ε := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  have hfk_bdd : ∃ B : ℝ, |fk| ≤ algebraMap ℝ ExpTransseries B := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨B, (leChain.of_strictMono k).le_iff_le.mp ?_⟩
    rwa [map_abs_of_strictMono (leChain.of k) (leChain.of_strictMono k), AlgHom.commutes]
  obtain ⟨c, hc⟩ := ExpTransseries.exists_const_add_infinitesimal_of_bounded hfk_bdd
  refine ⟨c, fun ε hε ↦ ?_⟩
  have hlt := leChain.of_strictMono k (hc ε hε)
  rwa [map_abs_of_strictMono (leChain.of k) (leChain.of_strictMono k),
    map_sub, AlgHom.commutes, AlgHom.commutes] at hlt
end LETransseries
end HahnSeries
