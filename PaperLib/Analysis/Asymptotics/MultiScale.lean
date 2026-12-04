module

public import PaperLib.Analysis.Asymptotics.BaireFinitePart
public import Mathlib.Order.PiLex

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Multi-Scale Hierarchies, Lexicographic Scales, and Hadamard Specialization

Building on `PaperLib.Analysis.Asymptotics.BaireFinitePart`, this module develops finite
multi-scale hierarchies `IsMultiScaleHierarchy l F` and their associated lexicographically ordered
infinite asymptotic scales $\mathbf{F}^{\vec{\alpha}}(x) = \prod_j F_j(x)^{\alpha_j}$ on
`MultiScaleExponent m`:

1. **Multi-scale hierarchies and infinite scales**: an $m$-scale hierarchy satisfies
   $F_j \to +\infty$ and $F_{j+1} = o(F_j^a)$ for all $a > 0$, implying transitive dominance
   $F_k = o(F_j^a)$ ($j < k$) and that `multiScale F` is a totally ordered infinite asymptotic
   scale along $l$ (`isInfiniteAsymptoticScale_multiScale`).
2. **Iterated logarithmic coordinate extraction and `HasMaxActiveExponentProperty`**: dividing by
   the prefix scale `multiScalePrefix F α₀ r` and taking $\log(\|\cdot\| + 1) / \log F_r$ extracts
   the $r$-th leading exponent coordinate `multiScaleLeadingCoord`
   (`HasFinitePartDecomp.tendsto_log_norm_add_one_div_log_multiScale`). Inducting on
   $r = 0, \dots, m - 1$ via Baire class one maximum attainment proves
   `hasMaxActiveExponentProperty_multiScale` on every Baire topological vector space $X$.
3. **Hadamard specialization ($m = 2$) and witnesses**: the Hadamard hierarchy
   `hadamardHierarchy` $= (x, \log x)$ at `atTop` and its small-parameter counterpart
   `invSmallHadamardHierarchy` $= (\varepsilon^{-1}, |\log \varepsilon|)$ along `𝓝[>] 0` satisfy
   `IsMultiScaleHierarchy` and embed order-isomorphically into `HadamardExponent` via
   `nonnegHadamardToHadamard`, together with concrete examples and counterexamples.

## Main declarations

- `Asymptotics.IsMultiScaleHierarchy`, `Asymptotics.isMultiScaleHierarchy_iff`,
  `Asymptotics.isMultiScaleHierarchy_def`, `Asymptotics.IsMultiScaleHierarchy.tendsto_atTop`,
  `Asymptotics.IsMultiScaleHierarchy.comp_tendsto`, `Asymptotics.IsMultiScaleHierarchy.congr`,
  `Asymptotics.IsMultiScaleHierarchy.isLittleO_of_lt`.
- `Asymptotics.MultiScaleExponent`, `Asymptotics.multiScale`, `Asymptotics.multiScale_apply`,
  `Asymptotics.multiScale_def`, `Asymptotics.isInfiniteAsymptoticScale_multiScale`.
- `Asymptotics.multiScalePrefix`, `Asymptotics.multiScaleLeadingCoord`,
  `Asymptotics.multiScaleLeadingVec`, `Asymptotics.multiScaleLeadingVec_of_nonempty`,
  `Asymptotics.multiScaleLeadingVec_of_empty`,
  `Asymptotics.HasFinitePartDecomp.tendsto_log_norm_add_one_div_log_multiScale`,
  `Asymptotics.hasMaxActiveExponentProperty_multiScale`.
- `Asymptotics.hadamardHierarchy`, `Asymptotics.isMultiScaleHierarchy_hadamardHierarchy`,
  `Asymptotics.isMultiScaleHierarchy_hadamardHierarchy_comp`,
  `Asymptotics.nonnegHadamardToHadamard`, `Asymptotics.multiScale_hadamardHierarchy_eq`,
  `Asymptotics.multiScale_hadamardHierarchy_comp_eq`, `Asymptotics.invSmallHadamardHierarchy`,
  `Asymptotics.isMultiScaleHierarchy_invSmallHadamardHierarchy`,
  `Asymptotics.multiScale_invSmallHadamardHierarchy_eq`.
- `Asymptotics.exists_isMultiScaleHierarchy_atTop`,
  `Asymptotics.not_isMultiScaleHierarchy_const_one`,
  `Asymptotics.exists_not_isMultiScaleHierarchy_atTop`.
-/

public section

open Filter Finset Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### 1. Multi-Scale Hierarchies and Lexicographic Infinite Asymptotic Scales -/

section MultiScaleHierarchies

/-- A finite hierarchy `F : Fin m → α → ℝ` of `m` scales along a filter `l`: each `F j → +∞` along
`l` and every successive scale `F (j + 1)` is `o((F j) ^ a)` for all `a > 0`. -/
@[expose]
def IsMultiScaleHierarchy {α : Type*} {m : ℕ} (l : Filter α) (F : Fin m → α → ℝ) : Prop :=
  (∀ j : Fin m, Tendsto (F j) l atTop) ∧
    ∀ (j : Fin m) (hj : j.1 + 1 < m) (a : ℝ), 0 < a →
      F ⟨j.1 + 1, hj⟩ =o[l] (fun x ↦ (F j x) ^ a)

lemma isMultiScaleHierarchy_iff {α : Type*} {m : ℕ} {l : Filter α} {F : Fin m → α → ℝ} :
    IsMultiScaleHierarchy l F ↔
      (∀ j : Fin m, Tendsto (F j) l atTop) ∧
        ∀ (j : Fin m) (hj : j.1 + 1 < m) (a : ℝ), 0 < a →
          F ⟨j.1 + 1, hj⟩ =o[l] (fun x ↦ (F j x) ^ a) := Iff.rfl

lemma isMultiScaleHierarchy_def {α : Type*} {m : ℕ} (l : Filter α) (F : Fin m → α → ℝ) :
    IsMultiScaleHierarchy l F =
      ((∀ j : Fin m, Tendsto (F j) l atTop) ∧
        ∀ (j : Fin m) (hj : j.1 + 1 < m) (a : ℝ), 0 < a →
          F ⟨j.1 + 1, hj⟩ =o[l] (fun x ↦ (F j x) ^ a)) := rfl

lemma IsMultiScaleHierarchy.tendsto_atTop {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) (j : Fin m) :
    Tendsto (F j) l atTop := hF.1 j

lemma IsMultiScaleHierarchy.eventually_gt_one {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) (j : Fin m) :
    ∀ᶠ x in l, 1 < F j x := (hF.1 j).eventually_gt_atTop 1

lemma IsMultiScaleHierarchy.eventually_pos {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) (j : Fin m) :
    ∀ᶠ x in l, 0 < F j x := (hF.1 j).eventually_gt_atTop 0

private lemma IsMultiScaleHierarchy.eventually_forall_pos {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) :
    ∀ᶠ x in l, ∀ j : Fin m, 0 < F j x :=
  ((Finset.eventually_all Finset.univ).mpr fun j _ ↦ hF.eventually_pos j).mono
    fun _ hx j ↦ hx j (Finset.mem_univ j)

/-- Pulling back a multi-scale hierarchy along `Tendsto g l₀ l`. -/
theorem IsMultiScaleHierarchy.comp_tendsto {α₀ α : Type*} {m : ℕ} {l₀ : Filter α₀}
    {l : Filter α} {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) {g : α₀ → α}
    (hg : Tendsto g l₀ l) : IsMultiScaleHierarchy l₀ (fun j x ↦ F j (g x)) :=
  ⟨fun j ↦ (hF.1 j).comp hg, fun j hj a ha ↦ (hF.2 j hj a ha).comp_tendsto hg⟩

/-- Eventual termwise congruence preserves `IsMultiScaleHierarchy`. -/
theorem IsMultiScaleHierarchy.congr {α : Type*} {m : ℕ} {l : Filter α} {F₁ F₂ : Fin m → α → ℝ}
    (hF : IsMultiScaleHierarchy l F₁) (heq : ∀ j, F₁ j =ᶠ[l] F₂ j) :
    IsMultiScaleHierarchy l F₂ :=
  ⟨fun j ↦ (hF.1 j).congr' (heq j),
   fun j hj a ha ↦ (hF.2 j hj a ha).congr' (heq ⟨j.1 + 1, hj⟩)
     ((heq j).mono fun _ hx ↦ by dsimp only; rw [hx])⟩

/-- Transitive little-$o$ dominance along a multi-scale hierarchy: whenever `j < k` and `0 < a`,
`F k =o[l] (F j) ^ a`. -/
theorem IsMultiScaleHierarchy.isLittleO_of_lt {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) {j k : Fin m} (hjk : j < k)
    {a : ℝ} (ha : 0 < a) : F k =o[l] (fun x ↦ (F j x) ^ a) := by
  have hstep : ∀ (d : ℕ) (k : Fin m), j.1 + (d + 1) = k.1 → F k =o[l] (fun x ↦ (F j x) ^ a) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk_eq : k = ⟨j.1 + 1, hk ▸ k.2⟩ := Fin.ext hk.symm
      rw [hk_eq]
      exact hF.2 j (hk ▸ k.2) a ha
    | succ d ih =>
      intro k hk
      let r : Fin m := ⟨j.1 + (d + 1), by omega⟩
      have hkr : k = ⟨r.1 + 1, by dsimp [r]; omega⟩ := Fin.ext (by dsimp [r]; omega)
      have h1 : F k =o[l] F r := by
        rw [hkr]
        refine (hF.2 r (by dsimp [r]; omega) 1 zero_lt_one).congr' EventuallyEq.rfl ?_
        exact Eventually.of_forall fun x ↦ Real.rpow_one (F r x)
      exact h1.trans (ih r rfl)
  exact hstep (k.1 - j.1 - 1) k (by omega)

/-- Lexicographically ordered multi-scale exponent set
`[0, ∞)^m \ {0}` equipped with the induced linear order from `Lex (Fin m → ℝ)`. -/
abbrev MultiScaleExponent (m : ℕ) : Type :=
  {v : Lex (Fin m → ℝ) // (∀ j : Fin m, 0 ≤ ofLex v j) ∧ ∃ j : Fin m, 0 < ofLex v j}

private lemma toLex_zero_lt_of_multiScaleExponent {m : ℕ} (v : MultiScaleExponent m) :
    toLex (0 : Fin m → ℝ) < v.1 := by
  have hne : toLex (0 : Fin m → ℝ) ≠ v.1 := by
    intro h
    obtain ⟨j, hj⟩ := v.2.2
    have h0 : (0 : ℝ) = ofLex v.1 j := congrFun (congrArg ofLex h) j
    linarith
  refine lt_of_le_of_ne ?_ hne
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j, _, hj⟩ := hlt
  exact not_lt_of_ge (v.2.1 j) hj

private noncomputable def multiScaleEval {α : Type*} {m : ℕ} (F : Fin m → α → ℝ)
    (v : Fin m → ℝ) (x : α) : ℝ :=
  ∏ j : Fin m, (F j x) ^ (v j)

/-- Multi-scale asymptotic basis function $\mathbf{F}^{\vec{\alpha}}(x) = \prod_j F_j(x)^{\alpha_j}$
indexed by `MultiScaleExponent m`. -/
@[expose]
noncomputable def multiScale {α : Type*} {m : ℕ} (F : Fin m → α → ℝ)
    (v : MultiScaleExponent m) (x : α) : ℝ :=
  ∏ j : Fin m, (F j x) ^ (ofLex v.1 j)

@[simp, grind =]
lemma multiScale_apply {α : Type*} {m : ℕ} (F : Fin m → α → ℝ)
    (v : MultiScaleExponent m) (x : α) :
    multiScale F v x = ∏ j : Fin m, (F j x) ^ (ofLex v.1 j) := rfl

lemma multiScale_def {α : Type*} {m : ℕ} (F : Fin m → α → ℝ) :
    multiScale F = fun (v : MultiScaleExponent m) x ↦ ∏ j : Fin m, (F j x) ^ (ofLex v.1 j) := rfl

private lemma tendsto_multiScaleEval_atTop {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) {δ : Fin m → ℝ}
    (hδ : toLex (0 : Fin m → ℝ) < toLex δ) :
    Tendsto (multiScaleEval F δ) l atTop := by
  obtain ⟨i₀, hi₀_eq, hi₀_pos⟩ := hδ
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i₀))
  let ε : ℝ := (δ i₀ / 2) / (m : ℝ)
  have hε : 0 < ε := div_pos (half_pos hi₀_pos) hm_pos
  have h_other : ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i₀,
      ∀ᶠ x in l, (F i₀ x) ^ (-ε) ≤ (F j x) ^ (δ j) := by
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · have hδj : δ j = 0 := (hi₀_eq j hlt).symm
      filter_upwards [hF.eventually_gt_one i₀] with x hx
      rw [hδj, Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx.le (neg_nonpos.mpr hε.le)
    · by_cases hδj : 0 ≤ δ j
      · filter_upwards [hF.eventually_gt_one i₀, hF.eventually_gt_one j] with x hx₀ hxj
        exact (Real.rpow_le_one_of_one_le_of_nonpos hx₀.le (neg_nonpos.mpr hε.le)).trans
          (Real.one_le_rpow hxj.le hδj)
      · have hp : 0 < -δ j := neg_pos.mpr (not_le.mp hδj)
        have hbd := (hF.isLittleO_of_lt hgt (div_pos hε hp)).bound zero_lt_one
        filter_upwards [hF.eventually_pos i₀, hF.eventually_pos j, hbd] with x hx₀ hxj hle
        rw [one_mul, Real.norm_of_nonneg hxj.le,
          Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)] at hle
        have hr := Real.rpow_le_rpow_of_nonpos hxj hle (not_le.mp hδj).le
        rw [← Real.rpow_mul hx₀.le] at hr
        have hexp : ε / (-δ j) * δ j = -ε := by
          rw [div_mul_eq_mul_div, div_eq_iff hp.ne']; ring
        rwa [hexp] at hr
  have h_all : ∀ᶠ x in l,
      ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i₀, (F i₀ x) ^ (-ε) ≤ (F j x) ^ (δ j) :=
    (Finset.eventually_all _).mpr h_other
  refine tendsto_atTop_mono' l ?_ ((tendsto_rpow_atTop (half_pos hi₀_pos)).comp (hF.1 i₀))
  filter_upwards [hF.eventually_gt_one i₀, h_all] with x hx₁ hall
  have hx₀ : 0 < F i₀ x := zero_lt_one.trans hx₁
  have hprod : ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i₀, (F i₀ x) ^ (-ε) ≤
      ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i₀, (F j x) ^ (δ j) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hx₀.le _) (fun j hj ↦ hall j hj)
  rw [Finset.prod_const, ← Real.rpow_natCast] at hprod
  have hcard : (((Finset.univ : Finset (Fin m)).erase i₀).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp))
  have hexp_le : -(δ i₀ / 2) ≤ -ε * (((Finset.univ : Finset (Fin m)).erase i₀).card : ℝ) := by
    have hmul : ε * (((Finset.univ : Finset (Fin m)).erase i₀).card : ℝ) ≤ δ i₀ / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      exact mul_le_mul_of_nonneg_left hcard (half_pos hi₀_pos).le
    linarith
  have h_erase : (F i₀ x) ^ (-(δ i₀ / 2)) ≤
      ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i₀, (F j x) ^ (δ j) := by
    refine (Real.rpow_le_rpow_of_exponent_le hx₁.le hexp_le).trans ?_
    rwa [Real.rpow_mul hx₀.le]
  calc (F i₀ x) ^ (δ i₀ / 2)
      = (F i₀ x) ^ (δ i₀) * (F i₀ x) ^ (-(δ i₀ / 2)) := by
        rw [← Real.rpow_add hx₀]; congr 1; ring
    _ ≤ (F i₀ x) ^ (δ i₀) * ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i₀, (F j x) ^ (δ j) :=
        mul_le_mul_of_nonneg_left h_erase (Real.rpow_nonneg hx₀.le _)
    _ = multiScaleEval F δ x :=
        Finset.mul_prod_erase Finset.univ (fun j ↦ (F j x) ^ (δ j)) (Finset.mem_univ i₀)

private lemma multiScaleEval_isLittleO {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) {u v : Fin m → ℝ}
    (huv : toLex u < toLex v) : multiScaleEval F u =o[l] multiScaleEval F v := by
  let δ : Fin m → ℝ := v - u
  have hδ : toLex (0 : Fin m → ℝ) < toLex δ := by
    obtain ⟨i₀, hi₀_eq, hi₀_lt⟩ := huv
    refine ⟨i₀, fun j hj ↦ ?_, sub_pos.mpr hi₀_lt⟩
    change (0 : ℝ) = v j - u j
    have heq : u j = v j := hi₀_eq j hj
    rw [heq, sub_self]
  refine isLittleO_of_tendsto' (hF.eventually_forall_pos.mono fun x hx h0 ↦
      absurd h0 (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx j) _).ne') ?_
  refine (tendsto_inv_atTop_zero.comp (tendsto_multiScaleEval_atTop hF hδ)).congr'
    (hF.eventually_forall_pos.mono fun x hx ↦ ?_)
  dsimp only [Function.comp_apply, multiScaleEval, δ, Pi.sub_apply]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_neg (hx j).le, neg_sub, Real.rpow_sub (hx j)]

/-- Every multi-scale hierarchy `IsMultiScaleHierarchy l F` induces a totally ordered infinite
asymptotic scale `multiScale F` on `MultiScaleExponent m`. -/
theorem isInfiniteAsymptoticScale_multiScale {α : Type*} {m : ℕ} {l : Filter α}
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) :
    IsInfiniteAsymptoticScale l (multiScale F) := by
  refine ⟨fun v ↦ ?_, fun _ _ hvw ↦ multiScaleEval_isLittleO hF hvw⟩
  rw [isLittleO_one_left_iff ℝ]
  exact (tendsto_multiScaleEval_atTop hF (toLex_zero_lt_of_multiScaleExponent v)).congr'
    (hF.eventually_forall_pos.mono fun x hx ↦
      (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j).le _)).symm)

/-! ### 2. Logarithmic Coordinate Extraction and `HasMaxActiveExponentProperty` -/

/-- Prefix product `∏_{i < r} F_i(x) ^ (α₀ i)` of a multi-scale hierarchy up to coordinate `r`. -/
@[expose]
noncomputable def multiScalePrefix {α : Type*} {m : ℕ} (F : Fin m → α → ℝ)
    (α₀ : Fin m → ℝ) (r : Fin m) (x : α) : ℝ :=
  ∏ i ∈ Finset.univ.filter (· < r), (F i x) ^ (α₀ i)

@[simp, grind =]
lemma multiScalePrefix_apply {α : Type*} {m : ℕ} (F : Fin m → α → ℝ)
    (α₀ : Fin m → ℝ) (r : Fin m) (x : α) :
    multiScalePrefix F α₀ r x = ∏ i ∈ Finset.univ.filter (· < r), (F i x) ^ (α₀ i) := rfl

lemma multiScalePrefix_def {α : Type*} {m : ℕ} (F : Fin m → α → ℝ)
    (α₀ : Fin m → ℝ) (r : Fin m) :
    multiScalePrefix F α₀ r = fun x ↦ ∏ i ∈ Finset.univ.filter (· < r), (F i x) ^ (α₀ i) := rfl

/-- The `r`-th leading exponent coordinate of `c : MultiScaleExponent m →₀ E` among active
exponents agreeing with prefix `α₀` on coordinates `< r` (totalized to `0` when empty). -/
noncomputable def multiScaleLeadingCoord {E : Type*} [Zero E] {m : ℕ}
    (c : MultiScaleExponent m →₀ E) (α₀ : Fin m → ℝ) (r : Fin m) : ℝ := by
  classical
  let s := c.support.filter (fun v : MultiScaleExponent m ↦ ∀ i < r, ofLex v.1 i = α₀ i)
  exact if h : s.Nonempty then s.sup' h (fun v ↦ ofLex v.1 r) else 0

lemma multiScaleLeadingCoord_nonneg {E : Type*} [Zero E] {m : ℕ}
    (c : MultiScaleExponent m →₀ E) (α₀ : Fin m → ℝ) (r : Fin m) :
    0 ≤ multiScaleLeadingCoord c α₀ r := by
  classical
  dsimp only [multiScaleLeadingCoord]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    exact (v.2.1 r).trans (Finset.le_sup' (fun w : MultiScaleExponent m ↦ ofLex w.1 r) hv)
  · exact le_rfl

lemma le_multiScaleLeadingCoord {E : Type*} [Zero E] {m : ℕ}
    {c : MultiScaleExponent m →₀ E} {α₀ : Fin m → ℝ} {r : Fin m} {v : MultiScaleExponent m}
    (hv : v ∈ c.support) (hpre : ∀ i < r, ofLex v.1 i = α₀ i) :
    ofLex v.1 r ≤ multiScaleLeadingCoord c α₀ r := by
  classical
  have hmem : v ∈ c.support.filter (fun w : MultiScaleExponent m ↦ ∀ i < r, ofLex w.1 i = α₀ i) :=
    Finset.mem_filter.mpr ⟨hv, hpre⟩
  dsimp only [multiScaleLeadingCoord]
  rw [dite_eq_left ⟨v, hmem⟩]
  exact Finset.le_sup' (fun w : MultiScaleExponent m ↦ ofLex w.1 r) hmem

private lemma exists_mem_support_of_multiScaleLeadingCoord_pos {E : Type*} [Zero E] {m : ℕ}
    {c : MultiScaleExponent m →₀ E} {α₀ : Fin m → ℝ} {r : Fin m}
    (hpos : 0 < multiScaleLeadingCoord c α₀ r) :
    ∃ v ∈ c.support, (∀ i < r, ofLex v.1 i = α₀ i) ∧
      ofLex v.1 r = multiScaleLeadingCoord c α₀ r := by
  classical
  let s := c.support.filter (fun w : MultiScaleExponent m ↦ ∀ i < r, ofLex w.1 i = α₀ i)
  have hs : s.Nonempty := by
    by_contra hemp
    have h0 : multiScaleLeadingCoord c α₀ r = 0 := by
      dsimp only [multiScaleLeadingCoord]; exact dite_eq_right hemp
    linarith
  obtain ⟨v, hvs, hvmax⟩ :=
    Finset.exists_mem_eq_sup' hs (fun w : MultiScaleExponent m ↦ ofLex w.1 r)
  rcases Finset.mem_filter.mp hvs with ⟨hvc, hvpre⟩
  refine ⟨v, hvc, hvpre, ?_⟩
  dsimp only [multiScaleLeadingCoord]
  rw [dite_eq_left hs]
  exact hvmax.symm

private lemma multiScaleLeadingCoord_sub_le_max {E : Type*} [AddGroup E] {m : ℕ}
    (c₁ c₂ : MultiScaleExponent m →₀ E) (α₀ : Fin m → ℝ) (r : Fin m) :
    multiScaleLeadingCoord (c₁ - c₂) α₀ r ≤
      max (multiScaleLeadingCoord c₁ α₀ r) (multiScaleLeadingCoord c₂ α₀ r) := by
  classical
  let s := (c₁ - c₂).support.filter (fun w : MultiScaleExponent m ↦ ∀ i < r, ofLex w.1 i = α₀ i)
  by_cases hs : s.Nonempty
  · dsimp only [multiScaleLeadingCoord]
    rw [dite_eq_left hs]
    refine Finset.sup'_le hs _ fun v hv ↦ ?_
    rcases Finset.mem_filter.mp hv with ⟨hvc, hvpre⟩
    rcases Finset.mem_union.mp (Finsupp.support_sub hvc) with h1 | h2
    · exact (le_multiScaleLeadingCoord h1 hvpre).trans (le_max_left _ _)
    · exact (le_multiScaleLeadingCoord h2 hvpre).trans (le_max_right _ _)
  · dsimp only [multiScaleLeadingCoord]
    rw [dite_eq_right hs]
    exact le_max_of_le_left (multiScaleLeadingCoord_nonneg c₁ α₀ r)

private lemma multiScaleLeadingCoord_smul {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [NoZeroSMulDivisors 𝕜 E] {m : ℕ}
    (c : MultiScaleExponent m →₀ E) (α₀ : Fin m → ℝ) (r : Fin m) {a : 𝕜} (ha : a ≠ 0) :
    multiScaleLeadingCoord (a • c) α₀ r = multiScaleLeadingCoord c α₀ r := by
  classical
  have hsup : (a • c).support = c.support := by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.smul_apply]
    exact ⟨fun h h0 ↦ h (by rw [h0, smul_zero]),
      fun hv h0 ↦ (eq_zero_or_eq_zero_of_smul_eq_zero h0).elim ha hv⟩
  simp only [multiScaleLeadingCoord, hsup]

private lemma multiScalePrefix_mul_rpow {α : Type*} {m : ℕ}
    (F : Fin m → α → ℝ) (α₀ : Fin m → ℝ) (r : Fin m) (a : ℝ) (x : α) :
    multiScalePrefix F α₀ r x * (F r x) ^ a =
      multiScaleEval F (fun i ↦ if i < r then α₀ i else if i = r then a else 0) x := by
  classical
  let g : Fin m → ℝ := fun i ↦ (F i x) ^ (if i < r then α₀ i else if i = r then a else 0)
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (· < r) g).symm
  have h1 : ∏ i ∈ Finset.univ.filter (· < r), g i = multiScalePrefix F α₀ r x :=
    Finset.prod_congr rfl fun i hi ↦ by simp [g, (Finset.mem_filter.mp hi).2]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ i < r), g i = (F r x) ^ a := by
    have hr_mem : r ∈ Finset.univ.filter (fun i ↦ ¬ i < r) := by simp
    rw [← Finset.mul_prod_erase _ _ hr_mem]
    have hgr : g r = (F r x) ^ a := by simp [g]
    have hrest : ∏ i ∈ (Finset.univ.filter (fun i ↦ ¬ i < r)).erase r, g i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rcases Finset.mem_erase.mp hi with ⟨hne, hfilt⟩
        have hnotlt : ¬ i < r := (Finset.mem_filter.mp hfilt).2
        simp [g, hnotlt, hne]
    rw [hgr, hrest, mul_one]
  dsimp only [multiScaleEval]
  exact (h1 ▸ h2 ▸ hsplit).symm

private lemma tendsto_log_norm_add_one_div_log_of_rpow_bounds {α E : Type*}
    [SeminormedAddCommGroup E] {l : Filter α} {φ : α → ℝ} (hφ : Tendsto φ l atTop)
    {g : α → E} {A : ℝ} (hA : 0 ≤ A)
    (hub : ∀ ε > 0, ∀ᶠ x in l, ‖g x‖ ≤ (φ x) ^ (A + ε))
    (hlb : 0 < A → ∀ ε > 0, ∀ᶠ x in l, (φ x) ^ (A - ε) ≤ ‖g x‖) :
    Tendsto (fun x ↦ Real.log (‖g x‖ + 1) / Real.log (φ x)) l (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlog_top : Tendsto (fun x ↦ Real.log (φ x)) l atTop := Real.tendsto_log_atTop.comp hφ
  have hlog2 : Tendsto (fun x ↦ Real.log 2 / Real.log (φ x)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hupper : ∀ᶠ x in l, Real.log (‖g x‖ + 1) / Real.log (φ x) < A + ε := by
    filter_upwards [hφ.eventually_gt_atTop 1, hub (ε / 2) (half_pos hε),
      hlog2.eventually (gt_mem_nhds (half_pos hε))] with x hx1 hgx h2
    have hx0 : 0 < φ x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log (φ x) := Real.log_pos hx1
    have hpow_ge1 : 1 ≤ (φ x) ^ (A + ε / 2) := Real.one_le_rpow hx1.le (by linarith)
    have hle2 : ‖g x‖ + 1 ≤ 2 * (φ x) ^ (A + ε / 2) := by linarith
    have hlog_le : Real.log (‖g x‖ + 1) ≤ Real.log 2 + (A + ε / 2) * Real.log (φ x) := by
      calc Real.log (‖g x‖ + 1)
          ≤ Real.log (2 * (φ x) ^ (A + ε / 2)) :=
            Real.log_le_log (by linarith [norm_nonneg (g x)]) hle2
        _ = Real.log 2 + (A + ε / 2) * Real.log (φ x) := by
            rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
    have hdiv : Real.log (‖g x‖ + 1) / Real.log (φ x) ≤
        Real.log 2 / Real.log (φ x) + (A + ε / 2) := by
      rw [div_le_iff₀ hlog_pos, add_mul, div_mul_cancel₀ _ hlog_pos.ne']
      exact hlog_le
    linarith
  have hlower : ∀ᶠ x in l, A - ε < Real.log (‖g x‖ + 1) / Real.log (φ x) := by
    rcases hA.eq_or_lt with rfl | hA_pos
    · filter_upwards [hφ.eventually_gt_atTop 1] with x hx1
      have h0 : 0 ≤ Real.log (‖g x‖ + 1) / Real.log (φ x) :=
        div_nonneg (Real.log_nonneg (by linarith [norm_nonneg (g x)])) (Real.log_pos hx1).le
      linarith
    · filter_upwards [hφ.eventually_gt_atTop 1, hlb hA_pos (ε / 2) (half_pos hε)] with x hx1 hgx
      have hx0 : 0 < φ x := zero_lt_one.trans hx1
      have hlog_pos : 0 < Real.log (φ x) := Real.log_pos hx1
      have hpow_pos : 0 < (φ x) ^ (A - ε / 2) := Real.rpow_pos_of_pos hx0 _
      have hlog_ge : (A - ε / 2) * Real.log (φ x) ≤ Real.log (‖g x‖ + 1) := by
        rw [← Real.log_rpow hx0]
        exact Real.log_le_log hpow_pos (by linarith)
      have hdiv : A - ε / 2 ≤ Real.log (‖g x‖ + 1) / Real.log (φ x) :=
        (le_div_iff₀ hlog_pos).mpr hlog_ge
      linarith
  filter_upwards [hupper, hlower] with x hu hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma max'_eq_of_multiScaleLeadingCoord {E : Type*} [Zero E] {m : ℕ}
    {c : MultiScaleExponent m →₀ E} {α₀ : Fin m → ℝ} {r : Fin m}
    (hbound : ∀ v ∈ c.support,
      (∃ i < r, (∀ j < i, ofLex v.1 j = α₀ j) ∧ ofLex v.1 i < α₀ i) ∨
        (∀ i < r, ofLex v.1 i = α₀ i))
    {v_wit : MultiScaleExponent m} (hwit_mem : v_wit ∈ c.support)
    (hwit_pre : ∀ i < r, ofLex v_wit.1 i = α₀ i)
    (hwit_r : ofLex v_wit.1 r = multiScaleLeadingCoord c α₀ r)
    (hc_ne : c.support.Nonempty) :
    (∀ i < r, ofLex (c.support.max' hc_ne).1 i = α₀ i) ∧
      ofLex (c.support.max' hc_ne).1 r = multiScaleLeadingCoord c α₀ r := by
  let vmax : MultiScaleExponent m := c.support.max' hc_ne
  have hvmax_mem : vmax ∈ c.support := Finset.max'_mem c.support hc_ne
  have hle : v_wit.1 ≤ vmax.1 := Finset.le_max' c.support v_wit hwit_mem
  have hvmax_pre : ∀ i < r, ofLex vmax.1 i = α₀ i := by
    rcases hbound vmax hvmax_mem with ⟨i, hi_r, hi_eq, hi_lt⟩ | hpre
    · exfalso
      rcases lt_or_eq_of_le hle with ⟨k, hk_eq, hk_lt⟩ | heq
      · rcases lt_trichotomy k i with hki | rfl | hik
        · have h1 := hwit_pre k (hki.trans hi_r); have h2 := hi_eq k hki
          change ofLex v_wit.1 k < ofLex vmax.1 k at hk_lt; linarith
        · have h1 := hwit_pre k hi_r
          change ofLex v_wit.1 k < ofLex vmax.1 k at hk_lt; linarith
        · have h1 : ofLex v_wit.1 i = ofLex vmax.1 i := hk_eq i hik
          have h2 := hwit_pre i hi_r; linarith
      · have h1 : ofLex v_wit.1 i = ofLex vmax.1 i := congrFun (congrArg ofLex heq) i
        have h2 := hwit_pre i hi_r; linarith
    · exact hpre
  refine ⟨hvmax_pre, le_antisymm (le_multiScaleLeadingCoord hvmax_mem hvmax_pre) ?_⟩
  rw [← hwit_r]
  rcases lt_or_eq_of_le hle with ⟨k, hk_eq, hk_lt⟩ | heq
  · rcases lt_trichotomy k r with hkr | rfl | hrk
    · have h1 := hwit_pre k hkr; have h2 := hvmax_pre k hkr
      change ofLex v_wit.1 k < ofLex vmax.1 k at hk_lt; linarith
    · exact hk_lt.le
    · exact (hk_eq r hrk).le
  · exact (congrFun (congrArg ofLex heq) r).le

/-- **Logarithmic coordinate extraction for multi-scale finite-part decompositions**: if every
active exponent of `c` is bounded on coordinates `< r` by the nonnegative prefix `α₀`, then
`Real.log (‖(multiScalePrefix F α₀ r t)⁻¹ • f t‖ + 1) / Real.log (F r t)` converges to
`multiScaleLeadingCoord c α₀ r`. -/
theorem HasFinitePartDecomp.tendsto_log_norm_add_one_div_log_multiScale
    {α E : Type*} {m : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F)
    {f : α → E} {c : MultiScaleExponent m →₀ E} {c₀ : E}
    (h : HasFinitePartDecomp l (multiScale F) f c c₀)
    {α₀ : Fin m → ℝ} {r : Fin m}
    (hα₀_nonneg : ∀ i < r, 0 ≤ α₀ i)
    (hα₀_bound : ∀ v ∈ c.support,
      (∃ i < r, (∀ j < i, ofLex v.1 j = α₀ j) ∧ ofLex v.1 i < α₀ i) ∨
        (∀ i < r, ofLex v.1 i = α₀ i)) :
    Tendsto (fun t ↦
      Real.log (‖(multiScalePrefix F α₀ r t)⁻¹ • f t‖ + 1) / Real.log (F r t))
      l (𝓝 (multiScaleLeadingCoord c α₀ r)) := by
  let Ar : ℝ := multiScaleLeadingCoord c α₀ r
  have hAr_nonneg : 0 ≤ Ar := multiScaleLeadingCoord_nonneg c α₀ r
  refine tendsto_log_norm_add_one_div_log_of_rpow_bounds (hF.1 r) hAr_nonneg
    (fun ε hε ↦ ?_) (fun hAr_pos ε hε ↦ ?_)
  · let β : Fin m → ℝ := fun i ↦ if i < r then α₀ i else if i = r then Ar + ε else 0
    have hβ_pos : toLex (0 : Fin m → ℝ) < toLex β := by
      have hne : toLex (0 : Fin m → ℝ) ≠ toLex β := fun heq ↦ by
        have hr : (0 : ℝ) = β r := congrFun (congrArg ofLex heq) r
        simp only [β, lt_irrefl, ↓reduceIte] at hr; linarith
      refine lt_of_le_of_ne ?_ hne
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨i, _, hi⟩ := hlt
      have hβi : 0 ≤ β i := by
        dsimp only [β]; split_ifs with h1 h2
        · exact hα₀_nonneg i h1
        · linarith
        · exact le_rfl
      exact not_lt_of_ge hβi hi
    have h1_o : (fun _ : α ↦ (1 : ℝ)) =o[l] multiScaleEval F β := by
      rw [isLittleO_one_left_iff ℝ]
      exact (tendsto_multiScaleEval_atTop hF hβ_pos).congr'
        (hF.eventually_forall_pos.mono fun t ht ↦
          (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (ht j).le _)).symm)
    have hcomb_o : finitePartComb (multiScale F) c =o[l] multiScaleEval F β := by
      refine IsLittleO.fun_sum fun v hv ↦ ?_
      have hv_lt : v.1 < toLex β := by
        rcases hα₀_bound v hv with ⟨i, hi_r, hi_eq, hi_lt⟩ | hpre
        · refine ⟨i, fun j hj ↦ ?_, ?_⟩
          · change ofLex v.1 j = β j
            rw [show β j = α₀ j by simp [β, hj.trans hi_r]]
            exact hi_eq j hj
          · change ofLex v.1 i < β i
            rw [show β i = α₀ i by simp [β, hi_r]]
            exact hi_lt
        · refine ⟨r, fun j hj ↦ ?_, ?_⟩
          · change ofLex v.1 j = β j
            rw [show β j = α₀ j by simp [β, hj]]
            exact hpre j hj
          · change ofLex v.1 r < β r
            rw [show β r = Ar + ε by simp [β]]
            exact (le_multiScaleLeadingCoord hv hpre).trans_lt (lt_add_of_pos_right Ar hε)
      exact ((multiScaleEval_isLittleO hF hv_lt).smul_isBigO
        (isBigO_const_one ℝ (c v) l)).congr_right fun t ↦ mul_one _
    have hf_o : f =o[l] multiScaleEval F β := by
      rw [hasFinitePartDecomp_iff] at h
      have hc₀_o : (fun _ : α ↦ c₀) =o[l] multiScaleEval F β :=
        (isBigO_const_one ℝ c₀ l).trans_isLittleO h1_o
      refine ((h.trans h1_o).add (hcomb_o.add hc₀_o)).congr_left fun t ↦ by abel
    filter_upwards [hF.eventually_forall_pos, hf_o.bound zero_lt_one] with t ht hbd
    have hpre_pos : 0 < multiScalePrefix F α₀ r t :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ht i) _
    have hβ_nonneg : 0 ≤ multiScaleEval F β t :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ht i).le _
    rw [one_mul, Real.norm_of_nonneg hβ_nonneg, ← multiScalePrefix_mul_rpow F α₀ r (Ar + ε) t]
      at hbd
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpre_pos, inv_mul_le_iff₀ hpre_pos]
    exact hbd
  · obtain ⟨v_wit, hwit_mem, hwit_pre, hwit_r⟩ :=
      exists_mem_support_of_multiScaleLeadingCoord_pos hAr_pos
    have hc_ne : c.support.Nonempty := ⟨v_wit, hwit_mem⟩
    let vmax : MultiScaleExponent m := c.support.max' hc_ne
    have hvmax_mem : vmax ∈ c.support := Finset.max'_mem c.support hc_ne
    have hcmax_ne : c vmax ≠ 0 := Finsupp.mem_support_iff.mp hvmax_mem
    obtain ⟨hvmax_pre, hvmax_r⟩ :=
      max'_eq_of_multiScaleLeadingCoord hα₀_bound hwit_mem hwit_pre hwit_r hc_ne
    let γ : Fin m → ℝ := fun i ↦ if i < r then α₀ i else if i = r then Ar - ε else 0
    have hγ_lt : toLex γ < vmax.1 := by
      refine ⟨r, fun j hj ↦ ?_, ?_⟩
      · change γ j = ofLex vmax.1 j
        rw [show γ j = α₀ j by simp [γ, hj], hvmax_pre j hj]
      · change γ r < ofLex vmax.1 r
        rw [show γ r = Ar - ε by simp [γ], hvmax_r]; linarith
    have hγ_o : multiScaleEval F γ =o[l] multiScale F vmax := multiScaleEval_isLittleO hF hγ_lt
    have hlim := (h.tendsto_inv_smul_of_forall_le (i := vmax)
      (isInfiniteAsymptoticScale_multiScale hF)
      fun v hv ↦ Finset.le_max' c.support v hv).norm
    have hhalf_pos : 0 < ‖c vmax‖ / 2 := half_pos (norm_pos_iff.mpr hcmax_ne)
    filter_upwards [hF.eventually_forall_pos,
      hlim.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hcmax_ne))),
      hγ_o.bound hhalf_pos] with t ht hlt_norm hbd
    have hpre_pos : 0 < multiScalePrefix F α₀ r t :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ht i) _
    have hvm_pos : 0 < multiScale F vmax t :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ht i) _
    have hγ_nonneg : 0 ≤ multiScaleEval F γ t :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ht i).le _
    rw [Real.norm_of_nonneg hγ_nonneg, Real.norm_of_nonneg hvm_pos.le,
      ← multiScalePrefix_mul_rpow F α₀ r (Ar - ε) t] at hbd
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvm_pos,
      lt_inv_mul_iff₀ hvm_pos] at hlt_norm
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpre_pos, le_inv_mul_iff₀ hpre_pos]
    exact hbd.trans (mul_comm (‖c vmax‖ / 2) _ ▸ hlt_norm.le)

/-- Lexicographic leading exponent vector of a multi-scale coefficient family (defaulting to `0`
when the support is empty). -/
noncomputable def multiScaleLeadingVec {E : Type*} [Zero E] {m : ℕ}
    (c : MultiScaleExponent m →₀ E) : Lex (Fin m → ℝ) := by
  classical
  exact if h : c.support.Nonempty then (c.support.max' h).1 else toLex 0

/-- Evaluation of `multiScaleLeadingVec` when `c.support` is nonempty. -/
lemma multiScaleLeadingVec_of_nonempty {E : Type*} [Zero E] {m : ℕ}
    {c : MultiScaleExponent m →₀ E} (h : c.support.Nonempty) :
    multiScaleLeadingVec c = (c.support.max' h).1 := by
  classical
  rw [multiScaleLeadingVec, dite_eq_left h]

/-- Evaluation of `multiScaleLeadingVec` when `c.support` is empty. -/
lemma multiScaleLeadingVec_of_empty {E : Type*} [Zero E] {m : ℕ}
    {c : MultiScaleExponent m →₀ E} (h : ¬ c.support.Nonempty) :
    multiScaleLeadingVec c = toLex 0 := by
  classical
  rw [multiScaleLeadingVec, dite_eq_right h]

private lemma exists_prefix_max_multiScale {α 𝕜 X E : Type*} {m : ℕ}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [BaireSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F)
    (y : α → X →L[𝕜] E) (hy : ∀ x : X, AdmitsFinitePart l (multiScale F) (fun t ↦ y t x)) :
    ∀ k ≤ m, ∃ (α₀ : Fin m → ℝ) (x₀ : X),
      (∀ i : Fin m, i.1 < k → 0 ≤ α₀ i) ∧
      (∀ i : Fin m, i.1 < k →
        ofLex (multiScaleLeadingVec (fpCoeffs l (multiScale F) (fun t ↦ y t x₀))) i = α₀ i) ∧
      (∀ (x : X) (v : MultiScaleExponent m),
        v ∈ (fpCoeffs l (multiScale F) (fun t ↦ y t x)).support →
        (∃ i : Fin m, i.1 < k ∧ (∀ j < i, ofLex v.1 j = α₀ j) ∧ ofLex v.1 i < α₀ i) ∨
          (∀ i : Fin m, i.1 < k → ofLex v.1 i = α₀ i)) := by
  classical
  have hscale := isInfiniteAsymptoticScale_multiScale hF
  let R : X → MultiScaleExponent m →₀ E := fun x ↦ fpCoeffs l (multiScale F) (fun t ↦ y t x)
  intro k hk
  induction k with
  | zero =>
    exact ⟨0, 0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ _ _ ↦ Or.inr fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    let r : Fin m := ⟨k, hk⟩
    obtain ⟨α₀, x₀, h_nonneg, h_x₀, h_bound⟩ := ih (Nat.le_of_succ_le hk)
    have hα₀_nonneg : ∀ i < r, 0 ≤ α₀ i := fun i hi ↦ h_nonneg i hi
    have hα₀_bound : ∀ (x : X) (v : MultiScaleExponent m), v ∈ (R x).support →
        (∃ i < r, (∀ j < i, ofLex v.1 j = α₀ j) ∧ ofLex v.1 i < α₀ i) ∨
          (∀ i < r, ofLex v.1 i = α₀ i) := fun x v hv ↦ by
      rcases h_bound x v hv with ⟨i, hi_k, hi_eq, hi_lt⟩ | hpre
      · exact Or.inl ⟨i, hi_k, hi_eq, hi_lt⟩
      · exact Or.inr fun i hi ↦ hpre i hi
    let A : X → ℝ := fun x ↦ multiScaleLeadingCoord (R x) α₀ r
    have hA_baire : IsBaireClassOne A := by
      refine IsBaireClassOne.of_tendsto_filter (l := l)
        (g := fun t x ↦ Real.log (‖(multiScalePrefix F α₀ r t)⁻¹ • y t x‖ + 1) / Real.log (F r t))
        (fun t ↦ ?_)
        (fun x ↦ (hy x).hasFinitePartDecomp.tendsto_log_norm_add_one_div_log_multiScale
          hF hα₀_nonneg (hα₀_bound x))
      refine (Continuous.log ((continuous_const.smul (y t).continuous).norm.add continuous_const)
        fun x ↦ ?_).div_const _
      change ‖(multiScalePrefix F α₀ r t)⁻¹ • y t x‖ + 1 ≠ 0
      linarith [norm_nonneg ((multiScalePrefix F α₀ r t)⁻¹ • y t x)]
    have hA_sub : ∀ x₁ x₂ : X, A (x₁ - x₂) ≤ max (A x₁) (A x₂) := fun x₁ x₂ ↦ by
      have heq : (fun t ↦ y t (x₁ - x₂)) = (fun t ↦ y t x₁) - (fun t ↦ y t x₂) :=
        funext fun t ↦ map_sub (y t) x₁ x₂
      change multiScaleLeadingCoord (fpCoeffs l (multiScale F) (fun t ↦ y t (x₁ - x₂))) α₀ r ≤ _
      rw [heq, fpCoeffs_sub hscale (hy x₁) (hy x₂)]
      exact multiScaleLeadingCoord_sub_le_max _ _ α₀ r
    have hA_scale : ∀ (c : 𝕜) (x : X), c ≠ 0 → A (c • x) = A x := fun c x hc ↦ by
      have heq : (fun t ↦ y t (c • x)) = fun t ↦ c • y t x := funext fun t ↦ map_smul (y t) c x
      change multiScaleLeadingCoord (fpCoeffs l (multiScale F) (fun t ↦ y t (c • x))) α₀ r = _
      rw [heq, fpCoeffs_smul hscale c (hy x), multiScaleLeadingCoord_smul _ α₀ r hc]
    obtain ⟨x₁, hx₁⟩ := exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max hA_baire hA_sub hA_scale
    let cmax : ℝ := A x₁
    have hc_nonneg : 0 ≤ cmax := multiScaleLeadingCoord_nonneg (R x₁) α₀ r
    have hc_max : ∀ x : X, A x ≤ cmax := fun x ↦ hx₁ (Set.mem_univ x)
    let α₁ : Fin m → ℝ := fun i ↦ if i = r then cmax else α₀ i
    have hα₁_lt : ∀ i : Fin m, i.1 < k → α₁ i = α₀ i := fun i hi ↦ by
      have hne : i ≠ r := fun h ↦ by subst h; exact Nat.lt_irrefl k hi
      simp [α₁, hne]
    have h₁_nonneg : ∀ i : Fin m, i.1 < k + 1 → 0 ≤ α₁ i := fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [hα₁_lt i hlt]; exact h_nonneg i hlt
      · rw [show i = r from Fin.ext heq]; simp [α₁, hc_nonneg]
    have h₁_bound : ∀ (x : X) (v : MultiScaleExponent m), v ∈ (R x).support →
        (∃ i : Fin m, i.1 < k + 1 ∧ (∀ j < i, ofLex v.1 j = α₁ j) ∧ ofLex v.1 i < α₁ i) ∨
          (∀ i : Fin m, i.1 < k + 1 → ofLex v.1 i = α₁ i) := by
      intro x v hv
      rcases h_bound x v hv with ⟨i, hi_k, hi_eq, hi_lt⟩ | hpre
      · refine Or.inl ⟨i, Nat.lt_succ_of_lt hi_k, fun j hj ↦ ?_, ?_⟩
        · rw [hα₁_lt j ((Fin.lt_def.mp hj).trans hi_k)]; exact hi_eq j hj
        · rw [hα₁_lt i hi_k]; exact hi_lt
      · have hle : ofLex v.1 r ≤ cmax :=
          (le_multiScaleLeadingCoord hv fun i hi ↦ hpre i hi).trans (hc_max x)
        rcases lt_or_eq_of_le hle with hlt | heq
        · refine Or.inl ⟨r, Nat.lt_succ_self k, fun j hj ↦ ?_, ?_⟩
          · rw [hα₁_lt j hj]; exact hpre j hj
          · simpa [α₁] using hlt
        · refine Or.inr fun i hi ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq_i
          · rw [hα₁_lt i hlt]; exact hpre i hlt
          · rw [show i = r from Fin.ext heq_i]; simpa [α₁] using heq
    by_cases hc_pos : 0 < cmax
    · refine ⟨α₁, x₁, h₁_nonneg, ?_, h₁_bound⟩
      obtain ⟨v_wit, hwit_mem, hwit_pre, hwit_r⟩ :=
        exists_mem_support_of_multiScaleLeadingCoord_pos hc_pos
      have hR₁_ne : (R x₁).support.Nonempty := ⟨v_wit, hwit_mem⟩
      obtain ⟨hmax_pre, hmax_r⟩ :=
        max'_eq_of_multiScaleLeadingCoord (hα₀_bound x₁) hwit_mem hwit_pre hwit_r hR₁_ne
      intro i hi
      change ofLex (multiScaleLeadingVec (R x₁)) i = α₁ i
      rw [multiScaleLeadingVec_of_nonempty hR₁_ne]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [hα₁_lt i hlt]; exact hmax_pre i hlt
      · rw [show i = r from Fin.ext heq]; simpa [α₁] using hmax_r
    · have hc_zero : cmax = 0 := le_antisymm (not_lt.mp hc_pos) hc_nonneg
      refine ⟨α₁, x₀, h₁_nonneg, ?_, h₁_bound⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [hα₁_lt i hlt]; exact h_x₀ i hlt
      · rw [show i = r from Fin.ext heq]
        simp only [α₁, ↓reduceIte, hc_zero]
        change ofLex (multiScaleLeadingVec (R x₀)) r = 0
        by_cases hR₀ : (R x₀).support.Nonempty
        · rw [multiScaleLeadingVec_of_nonempty hR₀]
          let vmax := (R x₀).support.max' hR₀
          have hpre : ∀ j < r, ofLex vmax.1 j = α₀ j := fun j hj ↦ by
            have h : ofLex (multiScaleLeadingVec (R x₀)) j = α₀ j := h_x₀ j hj
            rwa [multiScaleLeadingVec_of_nonempty hR₀] at h
          have hle : ofLex vmax.1 r ≤ cmax :=
            (le_multiScaleLeadingCoord (Finset.max'_mem _ hR₀) hpre).trans (hc_max x₀)
          exact le_antisymm (hle.trans hc_zero.le) (vmax.2.1 r)
        · rw [multiScaleLeadingVec_of_empty hR₀]; rfl

/-- **Maximum active exponent property for multi-scale hierarchies**: on any Baire topological
vector space `X`, the lexicographic multi-scale `multiScale F` associated to `IsMultiScaleHierarchy`
along a countably generated nontrivial filter `l` satisfies `HasMaxActiveExponentProperty`. -/
theorem hasMaxActiveExponentProperty_multiScale {α 𝕜 X E : Type*} {m : ℕ}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [BaireSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]
    {F : Fin m → α → ℝ} (hF : IsMultiScaleHierarchy l F) :
    HasMaxActiveExponentProperty l (multiScale F) 𝕜 X E := by
  classical
  intro y hy hne
  let R : X → MultiScaleExponent m →₀ E := fun x ↦ fpCoeffs l (multiScale F) (fun t ↦ y t x)
  obtain ⟨α₀, x₀, _, hx₀_eq, hbound⟩ := exists_prefix_max_multiScale hF y hy m le_rfl
  have hvec_x₀ : multiScaleLeadingVec (R x₀) = toLex α₀ :=
    congrArg toLex (funext fun i ↦ hx₀_eq i i.2)
  have hle_all : ∀ (x : X) (v : MultiScaleExponent m), v ∈ (R x).support → v.1 ≤ toLex α₀ := by
    intro x v hv
    rcases hbound x v hv with ⟨i, _, hi_eq, hi_lt⟩ | hpre
    · exact le_of_lt ⟨i, hi_eq, hi_lt⟩
    · exact le_of_eq (congrArg toLex (funext fun i ↦ hpre i i.2))
  obtain ⟨v₁, hv₁⟩ := hne
  obtain ⟨x₁, hx₁⟩ := mem_activeExponentSet_iff.mp hv₁
  have hle₁ : v₁.1 ≤ multiScaleLeadingVec (R x₀) :=
    hvec_x₀ ▸ hle_all x₁ v₁ (Finsupp.mem_support_iff.mpr hx₁)
  have hsupp_x₀ : (R x₀).support.Nonempty := by
    by_contra hemp
    rw [multiScaleLeadingVec_of_empty hemp] at hle₁
    exact not_lt_of_ge hle₁ (toLex_zero_lt_of_multiScaleExponent v₁)
  let v₀ : MultiScaleExponent m := (R x₀).support.max' hsupp_x₀
  have hv₀_eq : v₀.1 = toLex α₀ := by
    rwa [multiScaleLeadingVec_of_nonempty hsupp_x₀] at hvec_x₀
  refine ⟨v₀, mem_activeExponentSet_iff.mpr
    ⟨x₀, Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp_x₀)⟩, fun v hv ↦ ?_⟩
  obtain ⟨x, hx⟩ := mem_activeExponentSet_iff.mp hv
  change v.1 ≤ v₀.1
  rw [hv₀_eq]
  exact hle_all x v (Finsupp.mem_support_iff.mpr hx)

/-! ### 3. Hadamard Specialization ($m = 2$) and Witnesses -/

/-- The canonical two-scale Hadamard hierarchy `(x ↦ x, x ↦ Real.log x)` on `ℝ`. -/
@[expose]
noncomputable def hadamardHierarchy : Fin 2 → ℝ → ℝ := ![id, Real.log]

@[simp, grind =]
lemma hadamardHierarchy_zero (x : ℝ) : hadamardHierarchy 0 x = x := rfl

@[simp, grind =]
lemma hadamardHierarchy_one (x : ℝ) : hadamardHierarchy 1 x = Real.log x := rfl

lemma hadamardHierarchy_def : hadamardHierarchy = ![id, Real.log] := rfl

/-- The Hadamard hierarchy `(x, log x)` satisfies `IsMultiScaleHierarchy` along `atTop`. -/
theorem isMultiScaleHierarchy_hadamardHierarchy :
    IsMultiScaleHierarchy (atTop : Filter ℝ) hadamardHierarchy := by
  refine ⟨fun j ↦ ?_, fun j hj a ha ↦ ?_⟩
  · fin_cases j
    · exact tendsto_id
    · exact Real.tendsto_log_atTop
  · fin_cases j
    · simpa [hadamardHierarchy] using isLittleO_log_rpow_atTop ha
    · exact absurd hj (by decide)

/-- Pulling back `hadamardHierarchy` along `Tendsto φ l atTop` yields a two-scale hierarchy. -/
theorem isMultiScaleHierarchy_hadamardHierarchy_comp {α : Type*} {l : Filter α} {φ : α → ℝ}
    (hφ : Tendsto φ l atTop) :
    IsMultiScaleHierarchy l (fun j x ↦ hadamardHierarchy j (φ x)) :=
  isMultiScaleHierarchy_hadamardHierarchy.comp_tendsto hφ

/-- Canonical order-embedding of `MultiScaleExponent 2` (`[0, ∞)² \ {(0, 0)}`) into
`HadamardExponent`. -/
@[expose]
def nonnegHadamardToHadamard : MultiScaleExponent 2 ↪o HadamardExponent where
  toFun v :=
    ⟨toLex (ofLex v.1 0, ofLex v.1 1), by
      rcases lt_or_eq_of_le (v.2.1 0) with h0 | h0
      · exact Or.inl h0
      · refine Or.inr ⟨h0.symm, ?_⟩
        obtain ⟨j, hj⟩ := v.2.2
        fin_cases j
        · exact absurd hj (not_lt.mpr h0.symm.le)
        · exact hj⟩
  inj' u v huv := by
    apply Subtype.ext
    apply ofLex.injective
    funext j
    have hpair : (ofLex u.1 0, ofLex u.1 1) = (ofLex v.1 0, ofLex v.1 1) :=
      congrArg ofLex (congrArg Subtype.val huv)
    fin_cases j
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair
  map_rel_iff' {u v} := by
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · refine le_of_lt ?_
        rcases Prod.lex_iff.mp hlt with h0 | ⟨h0, h1⟩
        · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, h0⟩
        · exact ⟨1, fun j hj ↦ by
            fin_cases j
            · exact h0
            · exact absurd hj (lt_irrefl _), h1⟩
      · refine le_of_eq (Subtype.ext (ofLex.injective (funext fun j ↦ ?_)))
        have hpair : (ofLex u.1 0, ofLex u.1 1) = (ofLex v.1 0, ofLex v.1 1) :=
          congrArg ofLex (congrArg Subtype.val heq)
        fin_cases j
        · exact congrArg Prod.fst hpair
        · exact congrArg Prod.snd hpair
    · intro hle
      rcases lt_or_eq_of_le hle with ⟨j, hj_eq, hj_lt⟩ | heq
      · fin_cases j
        · exact le_of_lt (Prod.lex_iff.mpr (Or.inl hj_lt))
        · exact le_of_lt (Prod.lex_iff.mpr (Or.inr ⟨hj_eq 0 (by decide), hj_lt⟩))
      · rw [heq]

@[simp, grind =]
lemma nonnegHadamardToHadamard_apply (v : MultiScaleExponent 2) :
    (nonnegHadamardToHadamard v).1 = toLex (ofLex v.1 0, ofLex v.1 1) := rfl

/-- Evaluating `multiScale hadamardHierarchy` recovers `hadamardScale` via
`nonnegHadamardToHadamard`. -/
theorem multiScale_hadamardHierarchy_eq (v : MultiScaleExponent 2) (x : ℝ) :
    multiScale hadamardHierarchy v x = hadamardScale (nonnegHadamardToHadamard v) x := by
  simp [multiScale_apply, hadamardScale_apply, Fin.prod_univ_two]

/-- Evaluating `multiScale` on the pullback of `hadamardHierarchy` along `φ` recovers
`hadamardScale` composed with `φ`. -/
theorem multiScale_hadamardHierarchy_comp_eq {α : Type*} (φ : α → ℝ)
    (v : MultiScaleExponent 2) (x : α) :
    multiScale (fun j t ↦ hadamardHierarchy j (φ t)) v x =
      hadamardScale (nonnegHadamardToHadamard v) (φ x) := by
  simp [multiScale_apply, hadamardScale_apply, Fin.prod_univ_two]

/-- Small-parameter Hadamard two-scale hierarchy `(ε ↦ ε⁻¹, ε ↦ |Real.log ε|)` near `0⁺`. -/
@[expose]
noncomputable def invSmallHadamardHierarchy : Fin 2 → ℝ → ℝ :=
  ![fun ε ↦ ε⁻¹, fun ε ↦ |Real.log ε|]

@[simp, grind =]
lemma invSmallHadamardHierarchy_zero (ε : ℝ) : invSmallHadamardHierarchy 0 ε = ε⁻¹ := rfl

@[simp, grind =]
lemma invSmallHadamardHierarchy_one (ε : ℝ) : invSmallHadamardHierarchy 1 ε = |Real.log ε| := rfl

lemma invSmallHadamardHierarchy_def :
    invSmallHadamardHierarchy = ![fun ε ↦ ε⁻¹, fun ε ↦ |Real.log ε|] := rfl

/-- The small-parameter Hadamard hierarchy `(ε⁻¹, |log ε|)` satisfies `IsMultiScaleHierarchy` along
`𝓝[>] 0`. -/
theorem isMultiScaleHierarchy_invSmallHadamardHierarchy :
    IsMultiScaleHierarchy (𝓝[>] (0 : ℝ)) invSmallHadamardHierarchy := by
  refine (isMultiScaleHierarchy_hadamardHierarchy_comp tendsto_inv_nhdsGT_zero).congr fun j ↦ ?_
  fin_cases j
  · exact EventuallyEq.rfl
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    simp [hadamardHierarchy_one, invSmallHadamardHierarchy_one, Real.log_inv,
      abs_of_neg (Real.log_neg hε.1 hε.2)]

/-- Evaluating `multiScale invSmallHadamardHierarchy` recovers `hadamardInvSmallScale` via
`nonnegHadamardToHadamard`. -/
theorem multiScale_invSmallHadamardHierarchy_eq (v : MultiScaleExponent 2) (ε : ℝ) :
    multiScale invSmallHadamardHierarchy v ε =
      hadamardInvSmallScale (nonnegHadamardToHadamard v) ε := by
  simp [multiScale_apply, hadamardInvSmallScale_apply, Fin.prod_univ_two,
    Real.rpow_neg_eq_inv_rpow]

/-- There exists a two-scale hierarchy on `ℝ` along `atTop`. -/
theorem exists_isMultiScaleHierarchy_atTop :
    ∃ F : Fin 2 → ℝ → ℝ, IsMultiScaleHierarchy (atTop : Filter ℝ) F :=
  ⟨hadamardHierarchy, isMultiScaleHierarchy_hadamardHierarchy⟩

/-- The constant family `1` is not a multi-scale hierarchy along `atTop`. -/
theorem not_isMultiScaleHierarchy_const_one :
    ¬ IsMultiScaleHierarchy (atTop : Filter ℝ) (fun (_ : Fin 2) (_ : ℝ) ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨_, hx⟩ := (tendsto_atTop.mp (h.1 0) 2).exists
  norm_num at hx

/-- There exists a two-scale family on `ℝ` that is not a multi-scale hierarchy along `atTop`. -/
theorem exists_not_isMultiScaleHierarchy_atTop :
    ∃ F : Fin 2 → ℝ → ℝ, ¬ IsMultiScaleHierarchy (atTop : Filter ℝ) F :=
  ⟨fun _ _ ↦ 1, not_isMultiScaleHierarchy_const_one⟩

end MultiScaleHierarchies

end Asymptotics
