module

public import PaperLib.Combinatorics.OrderPolytope.Basic
public import PaperLib.Combinatorics.Polytope.PointConfiguration.Basic
public import PaperLib.Order.Extension.LinearExtension

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Canonical Triangulation and Normalized Volume of an Order Polytope

This module formalizes Stanley's canonical unimodular triangulation of the order polytope
$\mathcal{O}(P)$ of a finite partially ordered set $P$ on the `PaperLib.PointConfiguration`
interface:
the indicator vertex configuration `Order.orderPolytopeConfig P : UpperSet P → (P → ℝ)` and
normalized volume `Order.orderPolytopeNormalizedVolume P`, the suffix upper-set chains
`Order.canonicalUpperSet e h` and unimodular braid simplices `Order.canonicalSimplex e h` of linear
extensions, the maximal-chain and linear-extension descriptions of `Order.canonicalTriangulation P`,
face-to-face chain intersections, Stanley's unimodular triangulation and volume theorems, and the
width-$2$ diamond witness `Bool × Bool`.

## Main declarations

- `Order.orderPolytopeConfig`, `Order.configHull_orderPolytopeConfig`,
  `Order.mem_extremePoints_orderPolytopeConfig`, `Order.isFullDim_orderPolytopeConfig`,
  `Order.orderPolytopeNormalizedVolume`, `Order.orderPolytopeNormalizedVolume_eq`: vertex
  configuration and normalized volume of $\mathcal{O}(P)$.
- `Order.canonicalUpperSet`, `Order.canonicalSimplex`, `Order.simplexHull_canonicalSimplex`,
  `Order.isUnimodularSimplex_canonicalSimplex`: suffix upper sets and unimodular braid simplices of
  linear extensions.
- `Order.canonicalTriangulation`, `Order.mem_canonicalTriangulation_iff_isChain`,
  `Order.linearExtensionEquivCanonicalTriangulation`: maximal-chain and linear-extension
  descriptions of the canonical triangulation.
- `Order.simplexHull_orderPolytopeConfig_inter_of_isChain`,
  `Order.isUnimodularTriangulation_canonicalTriangulation`,
  `Order.card_canonicalTriangulation_eq_linearExtensionCount`,
  `Order.orderPolytopeNormalizedVolume_eq_linearExtensionCount`,
  `Order.volume_real_orderPolytope_eq_linearExtensionCount_div`:
  Stanley's canonical unimodular triangulation and volume formulas.
- `Order.card_canonicalTriangulation_bool_prod_bool`,
  `Order.orderPolytopeNormalizedVolume_bool_prod_bool`,
  `Order.volume_real_orderPolytope_bool_prod_bool_eq`: concrete witness on `Bool × Bool`.
-/

@[expose] public section

namespace Order

open PaperLib

/-- Classical decidable equality on `UpperSet P` for an arbitrary binary relation `≤`. -/
noncomputable scoped instance (priority := low) instDecidableEqUpperSet {P : Type*} [LE P] :
    DecidableEq (UpperSet P) := Classical.decEq _

/-- Finite `Fintype` instance on `UpperSet P` when the underlying carrier `P` is finite. -/
noncomputable scoped instance (priority := low) instFintypeUpperSet {P : Type*} [LE P] [Finite P] :
    Fintype (UpperSet P) := Fintype.ofFinite _

/-! ### 1. Point configuration and normalized volume of an order polytope -/

section OrderPolytopeConfig

/-- The vertex point configuration of the order polytope $\mathcal{O}(P)$ of a preorder $P$,
sending each upper set $U \in J(P)$ to its $\{0, 1\}$-valued indicator vector
`UpperSet.charVec U : P → ℝ`. -/
noncomputable def orderPolytopeConfig (P : Type*) [Preorder P] : UpperSet P → (P → ℝ) :=
  UpperSet.charVec

/-- Definitional unfolding of `Order.orderPolytopeConfig`. -/
theorem orderPolytopeConfig_def (P : Type*) [Preorder P] :
    orderPolytopeConfig P = UpperSet.charVec := rfl

@[simp, grind =]
lemma orderPolytopeConfig_apply {P : Type*} [Preorder P] (U : UpperSet P) :
    orderPolytopeConfig P U = U.charVec := rfl

/-- Distinct upper sets have distinct indicator vectors in `Order.orderPolytopeConfig P`. -/
theorem orderPolytopeConfig_injective (P : Type*) [Preorder P] :
    Function.Injective (orderPolytopeConfig P) :=
  UpperSet.charVec_injective

/-- For a finite preorder `P`, the convex hull of `Order.orderPolytopeConfig P` equals
`Order.orderPolytope P`. -/
@[simp, grind =]
theorem configHull_orderPolytopeConfig (P : Type*) [Preorder P] [Finite P] :
    PointConfiguration.configHull (orderPolytopeConfig P) = orderPolytope P := by
  rw [PointConfiguration.configHull_def, orderPolytopeConfig_def, orderPolytope_eq_convexHull]

/-- For a finite preorder `P`, every configuration vector `Order.orderPolytopeConfig P U` is an
extreme point of `PointConfiguration.configHull (Order.orderPolytopeConfig P)`. -/
theorem mem_extremePoints_orderPolytopeConfig {P : Type*} [Preorder P] [Finite P]
    (U : UpperSet P) :
    orderPolytopeConfig P U ∈
      Set.extremePoints ℝ (PointConfiguration.configHull (orderPolytopeConfig P)) := by
  rw [configHull_orderPolytopeConfig, orderPolytopeConfig_apply]
  exact U.charVec_mem_extremePoints_orderPolytope

/-- The normalized volume $|P|! \cdot \mathrm{vol}(\mathcal{O}(P))$ of the order polytope of a
finite preorder `P`, defined as `PointConfiguration.normalizedVolume (orderPolytopeConfig P)`. -/
noncomputable def orderPolytopeNormalizedVolume (P : Type*) [Preorder P] [Fintype P] : ℝ :=
  PointConfiguration.normalizedVolume (orderPolytopeConfig P)

/-- Definitional unfolding of `Order.orderPolytopeNormalizedVolume`. -/
theorem orderPolytopeNormalizedVolume_def (P : Type*) [Preorder P] [Fintype P] :
    orderPolytopeNormalizedVolume P =
      PointConfiguration.normalizedVolume (orderPolytopeConfig P) := rfl

/-- `Order.orderPolytopeNormalizedVolume P` equals $|P|!$ times the Euclidean Lebesgue volume of
`Order.orderPolytope P`. -/
theorem orderPolytopeNormalizedVolume_eq (P : Type*) [Preorder P] [Fintype P] :
    orderPolytopeNormalizedVolume P =
      (Fintype.card P).factorial * MeasureTheory.volume.real (orderPolytope P) := by
  rw [orderPolytopeNormalizedVolume_def, PointConfiguration.normalizedVolume_def,
    configHull_orderPolytopeConfig]

end OrderPolytopeConfig

/-! ### 2. Braid simplices and suffix upper sets of linear extensions -/

section BraidSimplex

variable {P : Type*} [Preorder P] [Fintype P]

/-- For a linear extension $e : \mathrm{Fin}\,|P| \simeq P$ of a finite preorder $P$ and
$k \in \mathrm{Fin}\,(|P| + 1)$, the $k$-th suffix upper set
$U_k = \{p \in P \mid k \le e^{-1}(p)\}$. -/
def canonicalUpperSet (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension)
    (k : Fin (Fintype.card P + 1)) : UpperSet P where
  carrier := {p : P | (k : ℕ) ≤ (e.symm p : ℕ)}
  upper' := fun _ _ hpq hp ↦ le_trans hp (Fin.le_def.mp (h.symm_le_of_le hpq))

@[simp, grind =]
lemma mem_canonicalUpperSet {e : Fin (Fintype.card P) ≃ P} {h : e.IsLinearExtension}
    {k : Fin (Fintype.card P + 1)} {p : P} :
    p ∈ canonicalUpperSet e h k ↔ (k : ℕ) ≤ (e.symm p : ℕ) := Iff.rfl

@[grind =]
lemma apply_mem_canonicalUpperSet {e : Fin (Fintype.card P) ≃ P} {h : e.IsLinearExtension}
    {k : Fin (Fintype.card P + 1)} {i : Fin (Fintype.card P)} :
    e i ∈ canonicalUpperSet e h k ↔ (k : ℕ) ≤ (i : ℕ) := by
  simp

@[simp]
lemma canonicalUpperSet_zero (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    canonicalUpperSet e h 0 = ⊥ := by
  ext p
  simp

@[simp]
lemma canonicalUpperSet_last (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    canonicalUpperSet e h (Fin.last (Fintype.card P)) = ⊤ := by
  ext p
  simp [(e.symm p).isLt.not_ge]

/-- As $k$ runs from $0$ to $|P|$, `Order.canonicalUpperSet e h k` is strictly increasing in
`UpperSet P` (strictly decreasing under subset inclusion). -/
theorem strictMono_canonicalUpperSet (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    StrictMono (canonicalUpperSet e h) := by
  intro k₁ k₂ hk
  have hle : canonicalUpperSet e h k₁ ≤ canonicalUpperSet e h k₂ := by
    intro p hp
    exact le_trans (Fin.le_def.mp hk.le) hp
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hk₁ : (k₁ : ℕ) < Fintype.card P := lt_of_lt_of_le hk (Nat.le_of_lt_succ k₂.isLt)
  let i : Fin (Fintype.card P) := ⟨k₁, hk₁⟩
  have hmem₁ : e i ∈ canonicalUpperSet e h k₁ := by simp [i]
  have hmem₂ : e i ∉ canonicalUpperSet e h k₂ := by
    simp only [apply_mem_canonicalUpperSet, i]
    exact not_le_of_gt hk
  exact hmem₂ (heq ▸ hmem₁)

/-- `Order.canonicalUpperSet e h` is injective on `Fin (Fintype.card P + 1)`. -/
theorem canonicalUpperSet_injective (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    Function.Injective (canonicalUpperSet e h) :=
  (strictMono_canonicalUpperSet e h).injective

/-- The $(|P| + 1)$-element vertex subset $\{U_0, U_1, \dots, U_{|P|}\} \subseteq J(P)$ of the
braid simplex associated to a linear extension $e : \mathrm{Fin}\,|P| \simeq P$. -/
def canonicalSimplex (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    Finset (UpperSet P) :=
  Finset.univ.map ⟨canonicalUpperSet e h, canonicalUpperSet_injective e h⟩

/-- Definitional unfolding of `Order.canonicalSimplex`. -/
theorem canonicalSimplex_def (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    canonicalSimplex e h =
      Finset.univ.map ⟨canonicalUpperSet e h, canonicalUpperSet_injective e h⟩ := rfl

/-- Characterization of `Order.canonicalSimplex e h` as the finset image of
`Order.canonicalUpperSet e h` over `Finset.univ`. -/
theorem canonicalSimplex_eq_image (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    canonicalSimplex e h = Finset.univ.image (canonicalUpperSet e h) := by
  rw [canonicalSimplex_def, Finset.map_eq_image]
  rfl

@[simp, grind =]
lemma mem_canonicalSimplex {e : Fin (Fintype.card P) ≃ P} {h : e.IsLinearExtension}
    {U : UpperSet P} :
    U ∈ canonicalSimplex e h ↔ ∃ k : Fin (Fintype.card P + 1), canonicalUpperSet e h k = U := by
  simp [canonicalSimplex]

lemma canonicalUpperSet_mem_canonicalSimplex (e : Fin (Fintype.card P) ≃ P)
    (h : e.IsLinearExtension) (k : Fin (Fintype.card P + 1)) :
    canonicalUpperSet e h k ∈ canonicalSimplex e h :=
  mem_canonicalSimplex.mpr ⟨k, rfl⟩

@[simp, grind =]
lemma card_canonicalSimplex (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    (canonicalSimplex e h).card = Fintype.card P + 1 := by
  simp [canonicalSimplex]

/-- `Order.canonicalSimplex e h` is a chain in `UpperSet P`. -/
theorem isChain_canonicalSimplex (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    IsChain (· ≤ ·) (canonicalSimplex e h : Set (UpperSet P)) := by
  rintro U₁ hU₁ U₂ hU₂ -
  rcases mem_canonicalSimplex.mp hU₁ with ⟨k₁, rfl⟩
  rcases mem_canonicalSimplex.mp hU₂ with ⟨k₂, rfl⟩
  exact (le_total k₁ k₂).imp (fun hk ↦ (strictMono_canonicalUpperSet e h).monotone hk)
    (fun hk ↦ (strictMono_canonicalUpperSet e h).monotone hk)

/-- The geometric simplex hull of `Order.canonicalSimplex e h` in $\mathbb{R}^P$ is the braid
chamber $\{x \in [0, 1]^P \mid x_{e(0)} \le x_{e(1)} \le \dots \le x_{e(|P|-1)}\}$. -/
theorem simplexHull_canonicalSimplex (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension) :
    PointConfiguration.simplexHull (orderPolytopeConfig P) (canonicalSimplex e h) =
      {x : P → ℝ | (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧
        ∀ i j : Fin (Fintype.card P), i ≤ j → x (e i) ≤ x (e j)} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rcases PointConfiguration.mem_simplexHull_iff.mp hx with ⟨w, hw0, hw1, rfl⟩
    refine ⟨fun p ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun U hU ↦ mul_nonneg (hw0 U hU) ?_
      by_cases hp : p ∈ U <;> simp [hp]
    · rw [Finset.sum_apply, ← hw1]
      refine Finset.sum_le_sum fun U hU ↦ ?_
      by_cases hp : p ∈ U <;> simp [hp, hw0 U hU]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, orderPolytopeConfig_apply]
      refine Finset.sum_le_sum fun U hU ↦ mul_le_mul_of_nonneg_left ?_ (hw0 U hU)
      rcases mem_canonicalSimplex.mp hU with ⟨k, rfl⟩
      by_cases hki : (k : ℕ) ≤ (i : ℕ)
      · have hkj : (k : ℕ) ≤ (j : ℕ) := le_trans hki hij
        simp [hki, hkj]
      · by_cases hkj : (k : ℕ) ≤ (j : ℕ) <;> simp [hki, hkj]
  · rintro x ⟨hx_bds, hx_mono⟩
    let d : ℕ := Fintype.card P
    let g : ℕ → ℝ := fun r ↦
      if r = 0 then 0 else if hr : r - 1 < d then x (e ⟨r - 1, hr⟩) else 1
    have hg0 : g 0 = 0 := rfl
    have hgd : g (d + 1) = 1 := by simp [g]
    have hg_succ : ∀ i : Fin d, g ((i : ℕ) + 1) = x (e i) := fun i ↦ by
      simp [g, i.isLt]
    let lam : Fin (d + 1) → ℝ := fun k ↦ g ((k : ℕ) + 1) - g (k : ℕ)
    have hlam_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ lam k := by
      intro k _
      dsimp only [lam]
      by_cases hk0 : (k : ℕ) = 0
      · rw [hk0, zero_add, hg0, sub_zero]
        by_cases hd0 : 0 < d
        · simpa [g, hd0] using (hx_bds (e ⟨0, hd0⟩)).1
        · simp [g, hd0]
      · by_cases hkd : (k : ℕ) < d
        · have hk_sub : (k : ℕ) - 1 < d := by omega
          have hg1 : g ((k : ℕ) + 1) = x (e ⟨k, hkd⟩) := hg_succ ⟨k, hkd⟩
          have hg2 : g (k : ℕ) = x (e ⟨(k : ℕ) - 1, hk_sub⟩) := by simp [g, hk0, hk_sub]
          rw [hg1, hg2, sub_nonneg]
          exact hx_mono ⟨(k : ℕ) - 1, hk_sub⟩ ⟨k, hkd⟩ (Fin.mk_le_mk.mpr (by omega))
        · have hkeq : (k : ℕ) = d := by omega
          have hd_sub : d - 1 < d := by omega
          have hg2 : g d = x (e ⟨d - 1, hd_sub⟩) := by simp [g, hkeq ▸ hk0, hd_sub]
          rw [hkeq, hgd, hg2, sub_nonneg]
          exact (hx_bds (e ⟨d - 1, hd_sub⟩)).2
    have hlam_sum : ∑ k : Fin (d + 1), lam k = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ g (r + 1) - g r) (d + 1),
        Finset.sum_range_sub g (d + 1), hgd, hg0, sub_zero]
    have hcomb_mem :
        ∑ k : Fin (d + 1), lam k • orderPolytopeConfig P (canonicalUpperSet e h k) ∈
          PointConfiguration.simplexHull (orderPolytopeConfig P) (canonicalSimplex e h) :=
      (PointConfiguration.convex_simplexHull _ _).sum_mem hlam_nonneg hlam_sum fun k _ ↦
        PointConfiguration.apply_mem_simplexHull _ (canonicalUpperSet_mem_canonicalSimplex e h k)
    have hcomb_eq :
        ∑ k : Fin (d + 1), lam k • orderPolytopeConfig P (canonicalUpperSet e h k) = x := by
      funext p
      obtain ⟨i, rfl⟩ := e.surjective p
      rw [Finset.sum_apply]
      have hterm : ∀ k : Fin (d + 1),
          (lam k • orderPolytopeConfig P (canonicalUpperSet e h k)) (e i) =
            if (k : ℕ) < (i : ℕ) + 1 then g ((k : ℕ) + 1) - g (k : ℕ) else 0 := by
        intro k
        by_cases hki : (k : ℕ) ≤ (i : ℕ)
        · have hlt : (k : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le hki
          simp [lam, hki, hlt]
        · have hlt : ¬ ((k : ℕ) < (i : ℕ) + 1) := by omega
          simp [lam, hki, hlt]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
        (fun r ↦ if r < (i : ℕ) + 1 then g (r + 1) - g r else 0) (d + 1), ← Finset.sum_filter]
      have hfilt : (Finset.range (d + 1)).filter (· < (i : ℕ) + 1) =
          Finset.range ((i : ℕ) + 1) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range]
        have hi : (i : ℕ) < d := i.isLt
        omega
      rw [hfilt, Finset.sum_range_sub g ((i : ℕ) + 1), hg_succ i, hg0, sub_zero]
    rwa [← hcomb_eq]

/-- For every linear extension $e : \mathrm{Fin}\,|P| \simeq P$, `Order.canonicalSimplex e h` is a
unimodular simplex of `Order.orderPolytopeConfig P`. -/
theorem isUnimodularSimplex_canonicalSimplex (e : Fin (Fintype.card P) ≃ P)
    (h : e.IsLinearExtension) :
    PointConfiguration.IsUnimodularSimplex (orderPolytopeConfig P) (canonicalSimplex e h) := by
  classical
  rw [PointConfiguration.isUnimodularSimplex_iff_card_and_normalizedSimplexVolume_eq_one]
  refine ⟨card_canonicalSimplex e h, ?_⟩
  let d : ℕ := Fintype.card P
  let f : Fin (d + 1) → canonicalSimplex e h :=
    fun k ↦ ⟨canonicalUpperSet e h k, canonicalUpperSet_mem_canonicalSimplex e h k⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ hfk ↦ canonicalUpperSet_injective e h (congrArg Subtype.val hfk),
        by rw [Fintype.card_fin, Fintype.card_coe, card_canonicalSimplex]⟩
  let uEquiv : Fin (d + 1) ≃ canonicalSimplex e h := Equiv.ofBijective f hf_bij
  let φ : Option P ≃ canonicalSimplex e h :=
    (Equiv.optionCongr e.symm).trans (finSuccEquivLast.symm.trans uEquiv)
  let ψ : Unit ⊕ Fin d ≃ Option P :=
    { toFun := Sum.elim (fun _ ↦ none) (fun i ↦ some (e i))
      invFun := fun r ↦ match r with | none => Sum.inl () | some p => Sum.inr (e.symm p)
      left_inv := fun x ↦ by cases x with | inl u => cases u; rfl | inr i => simp
      right_inv := fun r ↦ by cases r with | none => rfl | some p => simp }
  let L : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
  have hlow : L.IsLowerTriangular := fun i j hij ↦ ite_eq_right (not_le_of_gt hij)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hlow]
    simp [L]
  let M := PointConfiguration.homogenizedMatrix (orderPolytopeConfig P) (canonicalSimplex e h) φ
  have hφnone : (φ none).1 = ⊤ := by
    change canonicalUpperSet e h (finSuccEquivLast.symm none) = ⊤
    rw [finSuccEquivLast_symm_none]
    exact canonicalUpperSet_last e h
  have hφsome : ∀ j : Fin d, (φ (some (e j))).1 = canonicalUpperSet e h j.castSucc := fun j ↦ by
    change canonicalUpperSet e h (finSuccEquivLast.symm (some (e.symm (e j)))) = _
    rw [Equiv.symm_apply_apply, finSuccEquivLast_symm_some]
  have hsub : M.submatrix ψ ψ =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 L := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · rfl
    · rfl
    · change orderPolytopeConfig P (φ none).1 (e i) = 0
      rw [orderPolytopeConfig_apply, hφnone]
      exact UpperSet.charVec_apply_of_notMem (by simp)
    · change orderPolytopeConfig P (φ (some (e j))).1 (e i) = if j ≤ i then 1 else 0
      rw [orderPolytopeConfig_apply, hφsome j]
      by_cases hji : j ≤ i
      · have hmem : e i ∈ canonicalUpperSet e h j.castSucc :=
          apply_mem_canonicalUpperSet.mpr (by simpa using Fin.le_def.mp hji)
        simp [hji, hmem]
      · have hmem : e i ∉ canonicalUpperSet e h j.castSucc :=
          mt apply_mem_canonicalUpperSet.mp (by simpa using mt Fin.le_def.mpr hji)
        simp [hji, hmem]
  have hM_det : M.det = 1 := by
    rw [← Matrix.det_reindex_self ψ.symm M]
    change (M.submatrix ψ ψ).det = 1
    rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hL_det]
  rw [PointConfiguration.normalizedSimplexVolume_eq_abs_det _ _ φ, hM_det, abs_one]

end BraidSimplex

/-- For a finite partial order `P`, `Order.orderPolytopeConfig P` is full-dimensional in
`P → ℝ`. -/
theorem isFullDim_orderPolytopeConfig (P : Type*) [PartialOrder P] [Finite P] :
    PointConfiguration.IsFullDim (orderPolytopeConfig P) := by
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  exact (isUnimodularSimplex_canonicalSimplex e he).isFullDim

/-! ### 3. Face-to-face chain intersection in `UpperSet P` -/

section ChainIntersection

private lemma exists_min_of_isChain {α : Type*} [PartialOrder α] {s : Finset α}
    (hs : IsChain (· ≤ ·) (s : Set α)) (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | htne
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx).symm.le⟩
    · have ht_chain : IsChain (· ≤ ·) (t : Set α) :=
        hs.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
      obtain ⟨m, hmt, hm_min⟩ := ih ht_chain htne
      have ham : a ≤ m ∨ m ≤ a :=
        hs.total (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hmt)
      rcases ham with ham | hma
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_rfl
        · exact ham.trans (hm_min x hxt)
      · refine ⟨m, Finset.mem_insert_of_mem hmt, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hma
        · exact hm_min x hxt

private lemma exists_max_of_isChain {α : Type*} [PartialOrder α] {s : Finset α}
    (hs : IsChain (· ≤ ·) (s : Set α)) (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  have hs_dual : IsChain (· ≤ ·) ((s.map OrderDual.toDual.toEmbedding) : Set αᵒᵈ) := by
    rintro x hx y hy hne_xy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hne_xy (congrArg OrderDual.toDual h)
    exact (hs ha hb hab).symm
  obtain ⟨m, hm, hmin⟩ := exists_min_of_isChain hs_dual hne.map
  rcases Finset.mem_map.mp hm with ⟨b, hb, rfl⟩
  exact ⟨b, hb, fun x hx ↦ hmin (OrderDual.toDual x) (Finset.mem_map_of_mem _ hx)⟩

private lemma superlevel_eq_of_pos_chain {P : Type*} [Preorder P]
    [DecidableRel (α := UpperSet P) (· ≤ ·)]
    {S : Finset (UpperSet P)} {w : UpperSet P → ℝ}
    (hS : IsChain (· ≤ ·) (S : Set (UpperSet P)))
    (hw_pos : ∀ U ∈ S, 0 < w U) {U : UpperSet P} (hU : U ∈ S) :
    {p : P | ∑ W ∈ S.filter (· ≤ U), w W ≤ (∑ W ∈ S, w W • orderPolytopeConfig P W) p} =
      (U : Set P) := by
  let _ : DecidableRel (α := UpperSet P) (· < ·) := Classical.decRel _
  let τ : ℝ := ∑ W ∈ S.filter (· ≤ U), w W
  ext p
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    orderPolytopeConfig_apply, SetLike.mem_coe]
  constructor
  · intro hge
    by_contra hpU
    have hsplit : ∑ W ∈ S, w W * W.charVec p ≤ ∑ W ∈ S.filter (· < U), w W := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· < U)]
      have h1 : ∑ W ∈ S.filter (· < U), w W * W.charVec p ≤ ∑ W ∈ S.filter (· < U), w W := by
        refine Finset.sum_le_sum fun W hW ↦ ?_
        have hw0 : 0 ≤ w W := (hw_pos W (Finset.mem_filter.mp hW).1).le
        by_cases hpW : p ∈ W <;> simp [hpW, hw0]
      have h2 : ∑ W ∈ S.filter (fun W ↦ ¬ W < U), w W * W.charVec p = 0 := by
        refine Finset.sum_eq_zero fun W hW ↦ ?_
        rcases Finset.mem_filter.mp hW with ⟨hWS, hnotlt⟩
        have hUW : U ≤ W :=
          (hS.total hU hWS).elim id fun hWU ↦
            (eq_or_lt_of_le hWU).elim (fun h ↦ h.symm.le) (fun h ↦ (hnotlt h).elim)
        have hpW : p ∉ W := fun hpW ↦ hpU (hUW hpW)
        simp [hpW]
      linarith
    have hsub_sum : ∑ W ∈ S.filter (· < U), w W + w U ≤ τ := by
      have hU_mem : U ∈ S.filter (· ≤ U) := Finset.mem_filter.mpr ⟨hU, le_rfl⟩
      dsimp only [τ]
      rw [← Finset.sum_erase_add (S.filter (· ≤ U)) w hU_mem]
      refine add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (w U)
      · intro W hW
        rcases Finset.mem_filter.mp hW with ⟨hWS, hWU⟩
        exact Finset.mem_erase.mpr ⟨hWU.ne, Finset.mem_filter.mpr ⟨hWS, hWU.le⟩⟩
      · exact fun W hW _ ↦ (hw_pos W (Finset.mem_filter.mp (Finset.mem_of_mem_erase hW)).1).le
    have _hge' : τ ≤ ∑ W ∈ S, w W * W.charVec p := hge
    linarith [hw_pos U hU]
  · intro hpU
    rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ U)]
    have h1 : τ ≤ ∑ W ∈ S.filter (· ≤ U), w W * W.charVec p := by
      refine le_of_eq (Finset.sum_congr rfl fun W hW ↦ ?_)
      have hpW : p ∈ W := (Finset.mem_filter.mp hW).2 hpU
      simp [hpW]
    have h2 : 0 ≤ ∑ W ∈ S.filter (fun W ↦ ¬ W ≤ U), w W * W.charVec p := by
      refine Finset.sum_nonneg fun W hW ↦ mul_nonneg
        (hw_pos W (Finset.mem_filter.mp hW).1).le ?_
      by_cases hpW : p ∈ W <;> simp [hpW]
    change τ ≤ _
    linarith

private lemma mem_pos_chain_of_nonempty_superlevel {P : Type*} [Preorder P]
    {S : Finset (UpperSet P)} {w : UpperSet P → ℝ}
    (hS : IsChain (· ≤ ·) (S : Set (UpperSet P))) (hw_pos : ∀ V ∈ S, 0 < w V)
    {τ : ℝ} (hτ : 0 < τ) {U : UpperSet P} (hU_ne : U ≠ ⊤)
    (hU_eq : {p : P | τ ≤ (∑ V ∈ S, w V • orderPolytopeConfig P V) p} = (U : Set P)) :
    U ∈ S := by
  classical
  have hU_nonempty : (U : Set P).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hU_ne (UpperSet.ext hempty)
  obtain ⟨p₀, hp₀U⟩ := hU_nonempty
  have hp₀_ge : τ ≤ (∑ V ∈ S, w V • orderPolytopeConfig P V) p₀ := by
    have hp₀ : p₀ ∈ {p : P | τ ≤ (∑ V ∈ S, w V • orderPolytopeConfig P V) p} :=
      hU_eq.symm ▸ hp₀U
    exact hp₀
  let M₀ : Finset (UpperSet P) := S.filter (fun V ↦ p₀ ∈ V)
  have hsum_p₀ : ∀ p : P,
      (∑ V ∈ S, w V • orderPolytopeConfig P V) p = ∑ V ∈ S.filter (fun V ↦ p ∈ V), w V := by
    intro p
    rw [Finset.sum_apply, ← Finset.sum_filter_add_sum_filter_not S (fun V ↦ p ∈ V)]
    have h1 : ∑ V ∈ S.filter (fun V ↦ p ∈ V),
        (w V • orderPolytopeConfig P V) p = ∑ V ∈ S.filter (fun V ↦ p ∈ V), w V :=
      Finset.sum_congr rfl fun V hV ↦ by simp [(Finset.mem_filter.mp hV).2]
    have h2 : ∑ V ∈ S.filter (fun V ↦ p ∉ V), (w V • orderPolytopeConfig P V) p = 0 :=
      Finset.sum_eq_zero fun V hV ↦ by simp [(Finset.mem_filter.mp hV).2]
    linarith
  have hM₀_ne : M₀.Nonempty := by
    by_contra hM₀_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hM₀_emp
    rw [hsum_p₀ p₀, show S.filter (fun V ↦ p₀ ∈ V) = M₀ from rfl, hM₀_emp,
      Finset.sum_empty] at hp₀_ge
    linarith
  obtain ⟨Vmax, hVmax_mem, hVmax_ge⟩ :=
    exists_max_of_isChain (hS.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hM₀_ne
  let K : Finset (UpperSet P) := S.filter fun V ↦ τ ≤ ∑ V' ∈ S.filter (· ≤ V), w V'
  have hVmax_K : Vmax ∈ K := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hVmax_mem).1, ?_⟩
    calc
      τ ≤ ∑ V ∈ M₀, w V := by rwa [← hsum_p₀ p₀]
      _ ≤ ∑ V' ∈ S.filter (· ≤ Vmax), w V' := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun V hV ↦ ?_)
            (fun V hV _ ↦ (hw_pos V (Finset.mem_filter.mp hV).1).le)
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hV).1, hVmax_ge V hV⟩
  obtain ⟨V₀, hV₀_K, hV₀_min⟩ :=
    exists_min_of_isChain (hS.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S)))
      ⟨Vmax, hVmax_K⟩
  rcases Finset.mem_filter.mp hV₀_K with ⟨hV₀_S, hV₀_τ⟩
  have hUV₀ : U = V₀ := by
    refine SetLike.ext fun p ↦ ?_
    change p ∈ (U : Set P) ↔ p ∈ V₀
    rw [← hU_eq, Set.mem_ofPred_eq, hsum_p₀ p]
    constructor
    · intro hτ_le
      by_contra hpV₀
      let Mp : Finset (UpperSet P) := S.filter (fun V ↦ p ∈ V)
      rcases Mp.eq_empty_or_nonempty with hMp_emp | hMp_ne
      · rw [show S.filter (fun V ↦ p ∈ V) = Mp from rfl, hMp_emp, Finset.sum_empty] at hτ_le
        linarith
      · obtain ⟨Vp, hVp_mem, hVp_ge⟩ :=
          exists_max_of_isChain (hS.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hMp_ne
        rcases Finset.mem_filter.mp hVp_mem with ⟨hVp_S, hpVp⟩
        have hnot_le : ¬ V₀ ≤ Vp := fun hle ↦ hpV₀ (hle hpVp)
        have hnot_K : Vp ∉ K := fun hK ↦ hnot_le (hV₀_min Vp hK)
        have hlt_τ : ∑ V' ∈ S.filter (· ≤ Vp), w V' < τ :=
          lt_of_not_ge fun hge ↦ hnot_K (Finset.mem_filter.mpr ⟨hVp_S, hge⟩)
        have hle_Vp : ∑ V ∈ Mp, w V ≤ ∑ V' ∈ S.filter (· ≤ Vp), w V' :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun V hV ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hV).1, hVp_ge V hV⟩)
            (fun V hV _ ↦ (hw_pos V (Finset.mem_filter.mp hV).1).le)
        linarith
    · intro hpV₀
      refine hV₀_τ.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun V' hV' ↦ ?_)
        (fun V' hV' _ ↦ (hw_pos V' (Finset.mem_filter.mp hV').1).le))
      rcases Finset.mem_filter.mp hV' with ⟨hV'S, hV'le⟩
      exact Finset.mem_filter.mpr ⟨hV'S, hV'le hpV₀⟩
  exact hUV₀ ▸ hV₀_S

private lemma pos_weight_filter_spec {P : Type*} [Preorder P]
    {C : Finset (UpperSet P)} {w : UpperSet P → ℝ} {x : P → ℝ}
    (hC : IsChain (· ≤ ·) (C : Set (UpperSet P))) (hw0 : ∀ U ∈ C, 0 ≤ w U)
    (hw1 : ∑ U ∈ C, w U = 1) (hcomb : ∑ U ∈ C, w U • orderPolytopeConfig P U = x)
    (hdec : DecidablePred fun U ↦ 0 < w U) :
    let S := @Finset.filter _ (fun U ↦ 0 < w U) hdec C
    S ⊆ C ∧ IsChain (· ≤ ·) (S : Set (UpperSet P)) ∧ (∀ U ∈ S, 0 < w U) ∧
      ∑ U ∈ S, w U = 1 ∧ ∑ U ∈ S, w U • orderPolytopeConfig P U = x ∧ S.Nonempty := by
  classical
  let _ := hdec
  let S := C.filter fun U ↦ 0 < w U
  have hsub : S ⊆ C := Finset.filter_subset _ C
  have hzero : ∀ U ∈ C, U ∉ S → w U = 0 := fun U hUC hUS ↦
    le_antisymm (not_lt.mp fun hpos ↦ hUS (Finset.mem_filter.mpr ⟨hUC, hpos⟩)) (hw0 U hUC)
  have hsum : ∑ U ∈ S, w U = 1 := (Finset.sum_subset hsub hzero).trans hw1
  have hcombS : ∑ U ∈ S, w U • orderPolytopeConfig P U = x :=
    (Finset.sum_subset hsub fun U hUC hUS ↦ by simp [hzero U hUC hUS]).trans hcomb
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    norm_num at hsum
  exact ⟨hsub, hC.mono (Finset.coe_subset.mpr hsub), fun _ hU ↦ (Finset.mem_filter.mp hU).2,
    hsum, hcombS, hne⟩

/-- For any preorder `P` and any two finite chains `C₁, C₂` in `UpperSet P`, the simplex hulls of
`C₁` and `C₂` under `Order.orderPolytopeConfig P` intersect face-to-face in the simplex hull of
`C₁ ∩ C₂`. -/
theorem simplexHull_orderPolytopeConfig_inter_of_isChain {P : Type*} [Preorder P]
    {C₁ C₂ : Finset (UpperSet P)} (hC₁ : IsChain (· ≤ ·) (C₁ : Set (UpperSet P)))
    (hC₂ : IsChain (· ≤ ·) (C₂ : Set (UpperSet P))) :
    PointConfiguration.simplexHull (orderPolytopeConfig P) C₁ ∩
      PointConfiguration.simplexHull (orderPolytopeConfig P) C₂ =
      PointConfiguration.simplexHull (orderPolytopeConfig P) (C₁ ∩ C₂) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter (PointConfiguration.simplexHull_mono _ Finset.inter_subset_left)
      (PointConfiguration.simplexHull_mono _ Finset.inter_subset_right))
  rintro x ⟨hx₁, hx₂⟩
  rcases PointConfiguration.mem_simplexHull_iff.mp hx₁ with ⟨w₁, hw₁0, hw₁1, hcomb₁⟩
  rcases PointConfiguration.mem_simplexHull_iff.mp hx₂ with ⟨w₂, hw₂0, hw₂1, hcomb₂⟩
  classical
  let S₁ := C₁.filter fun U ↦ 0 < w₁ U
  let S₂ := C₂.filter fun V ↦ 0 < w₂ V
  obtain ⟨hS₁_sub, hS₁_chain, hS₁_pos, hS₁_sum, hS₁_comb, -⟩ :=
    pos_weight_filter_spec hC₁ hw₁0 hw₁1 hcomb₁ inferInstance
  obtain ⟨hS₂_sub, hS₂_chain, hS₂_pos, hS₂_sum, hS₂_comb, hS₂_ne⟩ :=
    pos_weight_filter_spec hC₂ hw₂0 hw₂1 hcomb₂ inferInstance
  have hsub_S₁_S₂ : S₁ ⊆ S₂ := by
    by_cases hP : Nonempty P
    · intro U hU
      by_cases hU_top : U = ⊤
      · subst hU_top
        by_contra htop_not
        obtain ⟨Vlast, hVlast_mem, hVlast_max⟩ := exists_max_of_isChain hS₂_chain hS₂_ne
        have hVlast_ne : Vlast ≠ ⊤ := fun heq ↦ htop_not (heq ▸ hVlast_mem)
        have hVlast_nonempty : (Vlast : Set P).Nonempty := by
          by_contra hemp
          exact hVlast_ne (UpperSet.ext (Set.not_nonempty_iff_eq_empty.mp hemp))
        obtain ⟨p₁, hp₁⟩ := hVlast_nonempty
        have hxp₁_one : x p₁ = 1 := by
          rw [← hS₂_comb, Finset.sum_apply, ← hS₂_sum]
          refine Finset.sum_congr rfl fun V hV ↦ ?_
          have hp₁V : p₁ ∈ V := hVlast_max V hV hp₁
          simp [hp₁V]
        have hxp₁_lt : x p₁ < 1 := by
          rw [← hS₁_comb, Finset.sum_apply]
          have hsplit := Finset.add_sum_erase S₁
            (fun W ↦ (w₁ W • orderPolytopeConfig P W) p₁) hU
          have htop0 : (w₁ ⊤ • orderPolytopeConfig P ⊤) p₁ = 0 := by simp
          have her_le : ∑ W ∈ S₁.erase ⊤, (w₁ W • orderPolytopeConfig P W) p₁ ≤
              ∑ W ∈ S₁.erase ⊤, w₁ W := by
            refine Finset.sum_le_sum fun W hW ↦ ?_
            have hw0 : 0 ≤ w₁ W := (hS₁_pos W (Finset.mem_of_mem_erase hW)).le
            by_cases hpW : p₁ ∈ W <;> simp [hpW, hw0]
          have hsum_er : w₁ ⊤ + ∑ W ∈ S₁.erase ⊤, w₁ W = 1 := by
            rw [Finset.add_sum_erase S₁ w₁ hU, hS₁_sum]
          linarith [hS₁_pos ⊤ hU]
        linarith
      · let τ : ℝ := ∑ W ∈ S₁.filter (· ≤ U), w₁ W
        have hτ_pos : 0 < τ := by
          have hU_filt : U ∈ S₁.filter (· ≤ U) := Finset.mem_filter.mpr ⟨hU, le_rfl⟩
          dsimp only [τ]
          rw [← Finset.add_sum_erase (S₁.filter (· ≤ U)) w₁ hU_filt]
          have hnonneg : 0 ≤ ∑ W ∈ (S₁.filter (· ≤ U)).erase U, w₁ W :=
            Finset.sum_nonneg fun W hW ↦
              (hS₁_pos W (Finset.mem_filter.mp (Finset.mem_of_mem_erase hW)).1).le
          linarith [hS₁_pos U hU]
        have hsup₁ := superlevel_eq_of_pos_chain hS₁_chain hS₁_pos hU
        rw [hS₁_comb, ← hS₂_comb] at hsup₁
        exact mem_pos_chain_of_nonempty_superlevel hS₂_chain hS₂_pos hτ_pos hU_top hsup₁
    · have hempP : IsEmpty P := not_nonempty_iff.mp hP
      have : Subsingleton (UpperSet P) :=
        ⟨fun A B ↦ UpperSet.ext (Set.ext fun p ↦ hempP.elim p)⟩
      obtain ⟨V₀, hV₀⟩ := hS₂_ne
      exact fun U _ ↦ Subsingleton.elim U V₀ ▸ hV₀
  have hsub_inter : S₁ ⊆ C₁ ∩ C₂ := Finset.subset_inter hS₁_sub (hsub_S₁_S₂.trans hS₂_sub)
  exact PointConfiguration.simplexHull_mono _ hsub_inter
    (PointConfiguration.mem_simplexHull_iff.mpr
      ⟨w₁, fun U hU ↦ (hS₁_pos U hU).le, hS₁_sum, hS₁_comb⟩)

end ChainIntersection

/-! ### 4. The canonical triangulation and its maximal-chain & linear-extension descriptions -/

section CanonicalTriangulation

variable (P : Type*) [PartialOrder P] [Fintype P]

/-- Stanley's canonical triangulation of the order polytope $\mathcal{O}(P)$ of a finite poset `P`,
consisting of the $(|P| + 1)$-element chains in `UpperSet P`. -/
noncomputable def canonicalTriangulation : Finset (Finset (UpperSet P)) := by
  classical
  exact Finset.univ.filter fun s : Finset (UpperSet P) ↦
    IsChain (· ≤ ·) (s : Set (UpperSet P)) ∧ s.card = Fintype.card P + 1

/-- Definitional unfolding of `Order.canonicalTriangulation`. -/
theorem canonicalTriangulation_def :
    canonicalTriangulation P =
      @Finset.filter (Finset (UpperSet P))
        (fun s ↦ IsChain (· ≤ ·) (s : Set (UpperSet P)) ∧ s.card = Fintype.card P + 1)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  classical
  ext s
  simp [canonicalTriangulation]

variable {P} in
/-- **Maximal-chain characterization**: a vertex subset `s : Finset (UpperSet P)` belongs to
`Order.canonicalTriangulation P` if and only if `s` is a chain in `UpperSet P` of cardinality
`|P| + 1`. -/
@[simp, grind =]
theorem mem_canonicalTriangulation_iff_isChain {s : Finset (UpperSet P)} :
    s ∈ canonicalTriangulation P ↔
      IsChain (· ≤ ·) (s : Set (UpperSet P)) ∧ s.card = Fintype.card P + 1 := by
  classical
  simp [canonicalTriangulation]

variable {P} in
/-- Every braid simplex `Order.canonicalSimplex e h` belongs to `Order.canonicalTriangulation P`. -/
theorem canonicalSimplex_mem_canonicalTriangulation (e : Fin (Fintype.card P) ≃ P)
    (h : e.IsLinearExtension) :
    canonicalSimplex e h ∈ canonicalTriangulation P :=
  mem_canonicalTriangulation_iff_isChain.mpr
    ⟨isChain_canonicalSimplex e h, card_canonicalSimplex e h⟩

private noncomputable def upperSetComplFinset {Q : Type*} [LE Q] [Fintype Q]
    (U : UpperSet Q) : Finset Q :=
  @Finset.filter Q (· ∉ U) (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_upperSetComplFinset {Q : Type*} [LE Q] [Fintype Q]
    {U : UpperSet Q} {p : Q} :
    p ∈ upperSetComplFinset U ↔ p ∉ U := by
  simp [upperSetComplFinset]

private noncomputable def upperSetComplCard {Q : Type*} [LE Q] [Fintype Q] (U : UpperSet Q) : ℕ :=
  (upperSetComplFinset U).card

private lemma upperSetComplCard_lt_of_lt {Q : Type*} [LE Q] [Fintype Q] {U₁ U₂ : UpperSet Q}
    (hlt : U₁ < U₂) :
    upperSetComplCard U₁ < upperSetComplCard U₂ := by
  unfold upperSetComplCard
  refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · have hp₁ : p ∉ U₁ := mem_upperSetComplFinset.mp hp
    exact mem_upperSetComplFinset.mpr fun hp₂ ↦ hp₁ (hlt.le hp₂)
  · have hU₁_sub_U₂ : (U₁ : Set Q) ⊆ (U₂ : Set Q) := by
      intro p hp₁
      by_contra hp₂
      exact (mem_upperSetComplFinset.mp (hsub (mem_upperSetComplFinset.mpr hp₂))) hp₁
    exact hlt.not_ge hU₁_sub_U₂

private lemma upperSetComplCard_canonicalUpperSet {Q : Type*} [Preorder Q] [Fintype Q]
    (e : Fin (Fintype.card Q) ≃ Q) (h : e.IsLinearExtension) (k : Fin (Fintype.card Q + 1)) :
    upperSetComplCard (canonicalUpperSet e h k) = (k : ℕ) := by
  classical
  unfold upperSetComplCard
  have hbij : upperSetComplFinset (canonicalUpperSet e h k) =
      (Finset.univ.filter fun i : Fin (Fintype.card Q) ↦ (i : ℕ) < (k : ℕ)).image e := by
    ext p
    simp only [mem_upperSetComplFinset, mem_canonicalUpperSet, not_le, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩,
      fun ⟨i, hi, hip⟩ ↦ hip ▸ by simpa using hi⟩
  rw [hbij, Finset.card_image_of_injective _ e.injective]
  have hval : (Finset.univ.filter fun i : Fin (Fintype.card Q) ↦ (i : ℕ) < (k : ℕ)).image Fin.val =
      Finset.range (k : ℕ) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_i, hi, hm⟩ ↦ hm ▸ hi,
      fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm (Nat.le_of_lt_succ k.isLt)⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]

private lemma canonicalSimplex_injective_on_linearExtensions :
    Function.Injective (fun e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} ↦
      canonicalSimplex e.1 e.2) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hsim
  dsimp only at hsim
  have hU_eq : ∀ k : Fin (Fintype.card P + 1),
      canonicalUpperSet e₁ he₁ k = canonicalUpperSet e₂ he₂ k := fun k ↦ by
    rcases mem_canonicalSimplex.mp (hsim ▸ canonicalUpperSet_mem_canonicalSimplex e₁ he₁ k)
      with ⟨k', hk'⟩
    have hc₁ := upperSetComplCard_canonicalUpperSet e₁ he₁ k
    have hc₂ := upperSetComplCard_canonicalUpperSet e₂ he₂ k'
    rw [← hk', hc₂] at hc₁
    have hkk' : k = k' := Fin.ext hc₁.symm
    rw [← hkk'] at hk'
    exact hk'.symm
  have hsymm : ∀ p : P, e₁.symm p = e₂.symm p := fun p ↦ by
    have hm₁ : p ∈ canonicalUpperSet e₁ he₁ (e₁.symm p).castSucc := by simp
    have hm₂ : p ∈ canonicalUpperSet e₂ he₂ (e₂.symm p).castSucc := by simp
    rw [hU_eq] at hm₁; rw [← hU_eq] at hm₂
    exact Fin.ext (le_antisymm (by simpa using hm₁) (by simpa using hm₂))
  exact Subtype.ext (Equiv.ext fun i ↦ e₂.symm.injective
    (((hsymm (e₁ i)).symm.trans (e₁.symm_apply_apply i)).trans (e₂.symm_apply_apply i).symm))

private lemma exists_isLinearExtension_of_mem_canonicalTriangulation
    {s : Finset (UpperSet P)} (hs : s ∈ canonicalTriangulation P) :
    ∃ (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension), canonicalSimplex e h = s := by
  classical
  rcases mem_canonicalTriangulation_iff_isChain.mp hs with ⟨hs_chain, hs_card⟩
  let d : ℕ := Fintype.card P
  have hinj_c : Set.InjOn upperSetComplCard (s : Set (UpperSet P)) := fun U₁ hU₁ U₂ hU₂ heq ↦ by
    by_contra hne
    rcases hs_chain hU₁ hU₂ hne with hle | hle
    · exact (upperSetComplCard_lt_of_lt (lt_of_le_of_ne hle hne)).ne heq
    · exact (upperSetComplCard_lt_of_lt (lt_of_le_of_ne hle (Ne.symm hne))).ne heq.symm
  have himg_sub : s.image upperSetComplCard ⊆ Finset.range (d + 1) := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨U, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ (upperSetComplFinset U)))
  have himg_eq : s.image upperSetComplCard = Finset.range (d + 1) :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn hinj_c, hs_card, Finset.card_range])
  have hexU : ∀ k : Fin (d + 1), ∃ U ∈ s, upperSetComplCard U = (k : ℕ) := fun k ↦
    Finset.mem_image.mp (himg_eq ▸ Finset.mem_range.mpr k.isLt)
  let U : Fin (d + 1) → UpperSet P := fun k ↦ (hexU k).choose
  have hU_mem : ∀ k, U k ∈ s := fun k ↦ (hexU k).choose_spec.1
  have hU_card : ∀ k, upperSetComplCard (U k) = (k : ℕ) := fun k ↦ (hexU k).choose_spec.2
  have hU_mono : Monotone U := fun k₁ k₂ hk ↦ by
    by_contra hnot
    have hne : U k₁ ≠ U k₂ := fun h ↦ hnot h.le
    rcases hs_chain (hU_mem k₁) (hU_mem k₂) hne with hle | hle
    · exact hnot hle
    · have hlt := upperSetComplCard_lt_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
      rw [hU_card k₂, hU_card k₁] at hlt
      exact not_lt_of_ge (Fin.le_def.mp hk) hlt
  let F : Fin (d + 1) → Finset P := fun k ↦ upperSetComplFinset (U k)
  have hF_mem : ∀ (k : Fin (d + 1)) (p : P), p ∈ F k ↔ p ∉ U k := fun _ _ ↦ mem_upperSetComplFinset
  have hF_card : ∀ k : Fin (d + 1), (F k).card = (k : ℕ) := hU_card
  have hF_mono : ∀ ⦃k₁ k₂ : Fin (d + 1)⦄, k₁ ≤ k₂ → F k₁ ⊆ F k₂ := fun k₁ k₂ hk p hp ↦
    (hF_mem k₂ p).mpr fun hp₂ ↦ (hF_mem k₁ p).mp hp (hU_mono hk hp₂)
  have hsdiff_card : ∀ i : Fin d, (F i.succ \ F i.castSucc).card = 1 := fun i ↦ by
    rw [Finset.card_sdiff_of_subset (hF_mono (Fin.castSucc_le_succ i)), hF_card, hF_card,
      Fin.val_succ, Fin.val_castSucc]; omega
  let a : Fin d → P := fun i ↦ (Finset.card_pos.mp (hsdiff_card i ▸ zero_lt_one)).choose
  have ha_mem : ∀ i : Fin d, a i ∈ F i.succ ∧ a i ∉ F i.castSucc := fun i ↦
    Finset.mem_sdiff.mp (Finset.card_pos.mp (hsdiff_card i ▸ zero_lt_one)).choose_spec
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    exact (ha_mem j).2 (hij ▸ hF_mono (Fin.succ_le_castSucc_iff.mpr hlt) (ha_mem i).1)
  let e : Fin d ≃ P :=
    Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨ha_inj, by simp [d]⟩)
  have he_mem_U : ∀ (i : Fin d) (k : Fin (d + 1)), e i ∈ U k ↔ (k : ℕ) ≤ (i : ℕ) := fun i k ↦ by
    change a i ∈ U k ↔ (k : ℕ) ≤ (i : ℕ)
    rw [← not_iff_not, ← hF_mem k (a i), not_le]
    exact ⟨fun hk ↦ by_contra fun hge ↦
        (ha_mem i).2 (hF_mono (Fin.le_def.mpr (by simpa using not_lt.mp hge)) hk),
      fun hlt ↦ hF_mono (Fin.le_def.mpr (by simpa using Nat.succ_le_of_lt hlt)) (ha_mem i).1⟩
  have he_lin : e.IsLinearExtension := fun i j hij ↦ Fin.le_def.mpr
    ((he_mem_U j i.castSucc).mp ((U i.castSucc).upper hij ((he_mem_U i i.castSucc).mpr le_rfl)))
  have hU_eq_canon : ∀ k : Fin (d + 1), canonicalUpperSet e he_lin k = U k := fun k ↦
    SetLike.ext fun p ↦ by
      obtain ⟨i, rfl⟩ := e.surjective p; rw [apply_mem_canonicalUpperSet, he_mem_U]
  refine ⟨e, he_lin, Finset.ext fun V ↦ ?_⟩
  rw [mem_canonicalSimplex]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ hU_eq_canon k ▸ hU_mem k, fun hVs ↦ ?_⟩
  have hV_range : upperSetComplCard V ∈ Finset.range (d + 1) :=
    himg_eq ▸ Finset.mem_image_of_mem upperSetComplCard hVs
  let k : Fin (d + 1) := ⟨upperSetComplCard V, Finset.mem_range.mp hV_range⟩
  exact ⟨k, (hU_eq_canon k).trans (hinj_c (hU_mem k) hVs (hU_card k))⟩

variable {P} in
/-- A vertex subset `s : Finset (UpperSet P)` belongs to `Order.canonicalTriangulation P` if and
only if it is the braid simplex `Order.canonicalSimplex e h` of some linear extension of `P`. -/
theorem mem_canonicalTriangulation_iff_exists_isLinearExtension {s : Finset (UpperSet P)} :
    s ∈ canonicalTriangulation P ↔
      ∃ (e : Fin (Fintype.card P) ≃ P) (h : e.IsLinearExtension), canonicalSimplex e h = s :=
  ⟨exists_isLinearExtension_of_mem_canonicalTriangulation P,
    fun ⟨e, h, hs⟩ ↦ hs ▸ canonicalSimplex_mem_canonicalTriangulation e h⟩

/-- Explicit bijection between the linear extensions of a finite poset `P` and the simplices of
Stanley's canonical triangulation `Order.canonicalTriangulation P`. -/
noncomputable def linearExtensionEquivCanonicalTriangulation :
    {e : Fin (Fintype.card P) ≃ P // Equiv.IsLinearExtension e} ≃ canonicalTriangulation P :=
  Equiv.ofBijective
    (fun e ↦ ⟨canonicalSimplex e.1 e.2, canonicalSimplex_mem_canonicalTriangulation e.1 e.2⟩)
    (by
      refine ⟨fun _ _ h ↦ canonicalSimplex_injective_on_linearExtensions P (congrArg Subtype.val h),
        fun s ↦ ?_⟩
      obtain ⟨e, he, hs⟩ := exists_isLinearExtension_of_mem_canonicalTriangulation P s.2
      exact ⟨⟨e, he⟩, Subtype.ext hs⟩)

variable {P} in
@[simp, grind =]
lemma coe_linearExtensionEquivCanonicalTriangulation_apply
    (e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}) :
    (linearExtensionEquivCanonicalTriangulation P e : Finset (UpperSet P)) =
      canonicalSimplex e.1 e.2 := rfl

variable {P} in
@[simp, grind =]
lemma canonicalSimplex_linearExtensionEquivCanonicalTriangulation_symm
    (s : canonicalTriangulation P) :
    canonicalSimplex ((linearExtensionEquivCanonicalTriangulation P).symm s).1
      ((linearExtensionEquivCanonicalTriangulation P).symm s).2 = s.1 :=
  congrArg Subtype.val ((linearExtensionEquivCanonicalTriangulation P).apply_symm_apply s)

/-! ### 5. Stanley's canonical unimodular triangulation & volume formulas -/

/-- **Stanley's Canonical Unimodular Triangulation Theorem**: for every finite poset `P`,
`Order.canonicalTriangulation P` is a unimodular triangulation of
`Order.orderPolytopeConfig P`. -/
theorem isUnimodularTriangulation_canonicalTriangulation :
    PointConfiguration.IsUnimodularTriangulation
      (orderPolytopeConfig P) (canonicalTriangulation P) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨e, he, rfl⟩ := mem_canonicalTriangulation_iff_exists_isLinearExtension.mp hs
    exact (isUnimodularSimplex_canonicalSimplex e he).isFullSimplex
  · refine Set.Subset.antisymm
      (Set.iUnion₂_subset fun s _ ↦ PointConfiguration.simplexHull_subset_configHull _ s) ?_
    rw [configHull_orderPolytopeConfig]
    intro x hx
    obtain ⟨e₀, he₀⟩ := Equiv.exists_isLinearExtension P
    let g : Fin (Fintype.card P) → ℝ := x ∘ e₀
    let σ : Equiv.Perm (Fin (Fintype.card P)) := Tuple.sort g
    let e : Fin (Fintype.card P) ≃ P := σ.trans e₀
    have he : e.IsLinearExtension := by
      refine Equiv.isLinearExtension_iff_lt.mpr fun i j hij ↦ ?_
      have hσlt : σ i < σ j := he₀.lt_of_lt hij
      by_contra hnot
      have hji : j ≤ i := le_of_not_gt hnot
      have heq : (g ∘ σ) j = (g ∘ σ) i :=
        le_antisymm (Tuple.monotone_sort g hji) (hx.2 hij.le)
      exact not_le_of_gt hσlt (Tuple.isStable_sort g hji heq)
    refine Set.mem_iUnion₂.mpr ⟨canonicalSimplex e he,
      canonicalSimplex_mem_canonicalTriangulation e he, ?_⟩
    rw [simplexHull_canonicalSimplex]
    exact ⟨hx.1, fun i j hij ↦ Tuple.monotone_sort g hij⟩
  · intro s₁ hs₁ s₂ hs₂
    exact simplexHull_orderPolytopeConfig_inter_of_isChain
      (mem_canonicalTriangulation_iff_isChain.mp hs₁).1
      (mem_canonicalTriangulation_iff_isChain.mp hs₂).1
  · intro s hs
    obtain ⟨e, he, rfl⟩ := mem_canonicalTriangulation_iff_exists_isLinearExtension.mp hs
    exact (isUnimodularSimplex_canonicalSimplex e he).normalizedSimplexVolume_eq_one

/-- The number of simplices in `Order.canonicalTriangulation P` equals the linear extension count
`Order.linearExtensionCount P`. -/
theorem card_canonicalTriangulation_eq_linearExtensionCount :
    (canonicalTriangulation P).card = Order.linearExtensionCount P := by
  rw [linearExtensionCount_eq_natCard,
    Nat.card_congr (linearExtensionEquivCanonicalTriangulation P),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Normalized Volume of an Order Polytope**: for every finite poset `P`, the normalized volume
`Order.orderPolytopeNormalizedVolume P` equals the number of linear extensions
`Order.linearExtensionCount P`. -/
theorem orderPolytopeNormalizedVolume_eq_linearExtensionCount :
    orderPolytopeNormalizedVolume P = Order.linearExtensionCount P := by
  rw [orderPolytopeNormalizedVolume_def,
    ← PointConfiguration.card_eq_normalizedVolume_of_isUnimodularTriangulation
      (isUnimodularTriangulation_canonicalTriangulation P),
    card_canonicalTriangulation_eq_linearExtensionCount]

/-- **Euclidean Volume of an Order Polytope**: for every finite poset `P`, the Lebesgue volume of
`Order.orderPolytope P` equals `e(P) / |P|!`. -/
theorem volume_real_orderPolytope_eq_linearExtensionCount_div :
    MeasureTheory.volume.real (orderPolytope P) =
      (Order.linearExtensionCount P : ℝ) / (Fintype.card P).factorial := by
  have hfac : ((Fintype.card P).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hfac, mul_comm, ← orderPolytopeNormalizedVolume_eq,
    orderPolytopeNormalizedVolume_eq_linearExtensionCount]

end CanonicalTriangulation

/-! ### 6. Concrete witness: the 4-element width-2 diamond poset `Bool × Bool` -/

section DiamondWitness

private def boolProdOrderIsoFinTwoProd : Bool × Bool ≃o Fin 2 × Fin 2 where
  toFun p := (if p.1 then 1 else 0, if p.2 then 1 else 0)
  invFun q := (q.1 = 1, q.2 = 1)
  left_inv := fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> rfl
  right_inv := fun ⟨i₁, i₂⟩ ↦ by fin_cases i₁ <;> fin_cases i₂ <;> rfl
  map_rel_iff' := by decide

/-- Concrete evaluation on the width-$2$ diamond poset `Bool × Bool`: it has exactly $2$ linear
extensions. -/
theorem linearExtensionCount_bool_prod_bool_eq_two :
    linearExtensionCount (Bool × Bool) = 2 := by
  rw [boolProdOrderIsoFinTwoProd.linearExtensionCount_eq]
  exact linearExtensionCount_fin_two_prod

/-- Concrete witness on `Bool × Bool`: Stanley's canonical triangulation of
$\mathcal{O}(\mathrm{Bool} \times \mathrm{Bool})$ consists of $2$ unimodular $4$-simplices. -/
theorem card_canonicalTriangulation_bool_prod_bool :
    (canonicalTriangulation (Bool × Bool)).card = 2 := by
  rw [card_canonicalTriangulation_eq_linearExtensionCount,
    linearExtensionCount_bool_prod_bool_eq_two]

/-- Concrete witness on `Bool × Bool`: the normalized volume of
$\mathcal{O}(\mathrm{Bool} \times \mathrm{Bool})$ equals $2$. -/
theorem orderPolytopeNormalizedVolume_bool_prod_bool :
    orderPolytopeNormalizedVolume (Bool × Bool) = 2 := by
  rw [orderPolytopeNormalizedVolume_eq_linearExtensionCount,
    linearExtensionCount_bool_prod_bool_eq_two]
  norm_num

/-- Concrete witness on `Bool × Bool`: the Euclidean Lebesgue volume of
$\mathcal{O}(\mathrm{Bool} \times \mathrm{Bool})$ equals $2 / 4! = 1 / 12$. -/
theorem volume_real_orderPolytope_bool_prod_bool_eq :
    MeasureTheory.volume.real (orderPolytope (Bool × Bool)) = 1 / 12 := by
  rw [volume_real_orderPolytope_eq_linearExtensionCount_div,
    linearExtensionCount_bool_prod_bool_eq_two]
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  rw [hcard]
  norm_num [Nat.factorial]

end DiamondWitness

end Order
