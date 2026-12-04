module

public import PaperLib.Geometry.HyperplaneArrangement.Face
public import PaperLib.Optimization.LinearProgramming.PivotDictionary

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine Hyperplane Arrangement Cobases, Vertices, and Canonical Pivot Dictionaries

This module bridges affine hyperplane arrangements (`HyperplaneArrangement.Face`) with simplex
pivot dictionaries (`LinearProgramming.Dictionary` and `LinearProgramming.ObjectiveDictionary`):

1. **Affine slacks and real arrangement evaluation**: `arrSlack c b i y = b i - c i ⬝ᵥ y`,
   dot-product linear forms `dotProductLM`, real affine arrangement `toAffineArrangement c b`,
   and the evaluation identity `arrSlack_eq_neg_eval`.
2. **Valid cobases, canonical vertices, and `0`-dimensional faces**: `IsCobasis c N`, canonical
   basis `cobasisBasis`, unique vertex `cobasisVertex c b N` solving `c j ⬝ᵥ y = b j` (`j ∈ N`),
   `IsVertex`, `IsDegenerateVertex`, and the real face-dimension equivalence
   `isVertex_iff_faceDim_faceOfPoint_eq_zero`.
3. **Canonical arrangement dictionaries and pivoting compatibility**: `arrDict c b N` and
   `arrObjDict c b cObj bObj N`, normal-vector decomposition `arrDict_normal_eq`, slack
   satisfaction `satisfiesDict_arrSlack` and `eq_arrSlack_of_satisfiesDict`, cobasis exchange
   criterion `isCobasis_exchange_iff`, exact pivot compatibility `pivot_arrDict` and
   `pivot_arrObjDict`, and vertex invariance `cobasisVertex_exchange_of_constCol_eq_zero`.

## Main declarations

- `HyperplaneArrangement.arrSlack`, `HyperplaneArrangement.dotProductLM`,
  `HyperplaneArrangement.toAffineArrangement`, `HyperplaneArrangement.arrSlack_eq_neg_eval`.
- `HyperplaneArrangement.IsCobasis`, `HyperplaneArrangement.cobasisBasis`,
  `HyperplaneArrangement.cobasisVertex`, `HyperplaneArrangement.cobasisVertex_dotProduct`,
  `HyperplaneArrangement.eq_cobasisVertex_of_forall_dotProduct`,
  `HyperplaneArrangement.IsVertex`, `HyperplaneArrangement.IsDegenerateVertex`,
  `HyperplaneArrangement.isVertex_iff_faceDim_faceOfPoint_eq_zero`.
- `HyperplaneArrangement.arrDict`, `HyperplaneArrangement.arrDict_normal_eq`,
  `HyperplaneArrangement.arrDict_slack_eq`, `HyperplaneArrangement.satisfiesDict_arrSlack`,
  `HyperplaneArrangement.eq_arrSlack_of_satisfiesDict`,
  `HyperplaneArrangement.isCobasis_exchange_iff`, `HyperplaneArrangement.pivot_arrDict`,
  `HyperplaneArrangement.cobasisVertex_exchange_of_constCol_eq_zero`,
  `HyperplaneArrangement.arrObjDict`, `HyperplaneArrangement.arrObjDict_slack_eq`,
  `HyperplaneArrangement.pivot_arrObjDict`.
-/

public section

open scoped BigOperators Finset
open LinearProgramming

namespace HyperplaneArrangement

/-! ### 1. Slacks and real arrangement evaluation -/

section Slack

/-- The affine slack `b i - c i ⬝ᵥ y` of hyperplane `i` at point `y : Fin d → K`. -/
def arrSlack {ι K : Type*} {d : ℕ} [CommRing K]
    (c : ι → Fin d → K) (b : ι → K) (i : ι) (y : Fin d → K) : K :=
  b i - c i ⬝ᵥ y

theorem arrSlack_def {ι K : Type*} {d : ℕ} [CommRing K]
    (c : ι → Fin d → K) (b : ι → K) (i : ι) (y : Fin d → K) :
    arrSlack c b i y = b i - c i ⬝ᵥ y := by rfl

@[simp, grind =]
theorem arrSlack_apply {ι K : Type*} {d : ℕ} [CommRing K]
    (c : ι → Fin d → K) (b : ι → K) (i : ι) (y : Fin d → K) :
    arrSlack c b i y = b i - c i ⬝ᵥ y := by rfl

/-- The linear functional `y ↦ v ⬝ᵥ y` on `Fin d → K`. -/
def dotProductLM {K : Type*} {d : ℕ} [CommRing K] (v : Fin d → K) : (Fin d → K) →ₗ[K] K where
  toFun y := v ⬝ᵥ y
  map_add' y₁ y₂ := dotProduct_add v y₁ y₂
  map_smul' r y := by simp [dotProduct_smul]

theorem dotProductLM_def {K : Type*} {d : ℕ} [CommRing K] (v : Fin d → K) :
    (dotProductLM v : (Fin d → K) → K) = fun y ↦ v ⬝ᵥ y := by rfl

@[simp, grind =]
theorem dotProductLM_apply {K : Type*} {d : ℕ} [CommRing K] (v y : Fin d → K) :
    dotProductLM v y = v ⬝ᵥ y := by rfl

/-- Real affine hyperplane arrangement `(dotProductLM (c i), b i)` associated with `(c, b)`. -/
def toAffineArrangement {ι : Type*} {d : ℕ} (c : ι → Fin d → ℝ) (b : ι → ℝ) :
    ι → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ (dotProductLM (c i), b i)

theorem toAffineArrangement_def {ι : Type*} {d : ℕ} (c : ι → Fin d → ℝ) (b : ι → ℝ) :
    toAffineArrangement c b = fun i ↦ (dotProductLM (c i), b i) := by rfl

@[simp, grind =]
theorem toAffineArrangement_apply {ι : Type*} {d : ℕ} (c : ι → Fin d → ℝ) (b : ι → ℝ) (i : ι) :
    toAffineArrangement c b i = (dotProductLM (c i), b i) := by rfl

/-- The arrangement slack equals the negation of `HyperplaneArrangement.eval` on
`toAffineArrangement c b`. -/
theorem arrSlack_eq_neg_eval {ι : Type*} {d : ℕ}
    (c : ι → Fin d → ℝ) (b : ι → ℝ) (i : ι) (y : Fin d → ℝ) :
    arrSlack c b i y = -eval (toAffineArrangement c b i) y := by
  simp only [arrSlack_apply, toAffineArrangement_apply, eval_mk, dotProductLM_apply, neg_sub]

end Slack

/-! ### 2. Valid cobases, canonical vertices, and real face dimension -/

section CobasisAndVertex

variable {ι K : Type*} {d : ℕ} [Field K]

/-- A finite index subset `N : Finset ι` is a valid cobasis for normal family `c : ι → Fin d → K`
when `N.card = d` and the vectors `c j` (`j ∈ N`) are `K`-linearly independent. -/
def IsCobasis (c : ι → Fin d → K) (N : Finset ι) : Prop :=
  N.card = d ∧ LinearIndependent K (fun j : N ↦ c j.1)

theorem isCobasis_def (c : ι → Fin d → K) (N : Finset ι) :
    IsCobasis c N = (N.card = d ∧ LinearIndependent K (fun j : N ↦ c j.1)) := by rfl

@[simp, grind =]
theorem isCobasis_iff {c : ι → Fin d → K} {N : Finset ι} :
    IsCobasis c N ↔ N.card = d ∧ LinearIndependent K (fun j : N ↦ c j.1) := by rfl

/-- A valid cobasis has cardinality `d`. -/
theorem IsCobasis.card_eq {c : ι → Fin d → K} {N : Finset ι} (hN : IsCobasis c N) :
    N.card = d := (isCobasis_iff.mp hN).1

/-- The normal vectors indexed by a valid cobasis are `K`-linearly independent. -/
theorem IsCobasis.linearIndependent {c : ι → Fin d → K} {N : Finset ι} (hN : IsCobasis c N) :
    LinearIndependent K (fun j : N ↦ c j.1) := (isCobasis_iff.mp hN).2

/-- The normal vectors indexed by a valid cobasis span `Fin d → K`. -/
theorem IsCobasis.span_eq_top {c : ι → Fin d → K} {N : Finset ι} (hN : IsCobasis c N) :
    Submodule.span K (Set.range (fun j : N ↦ c j.1)) = ⊤ := by
  have hcard : Fintype.card N = Module.finrank K (Fin d → K) := by
    rw [Fintype.card_coe, hN.card_eq, Module.finrank_fin_fun]
  exact hN.linearIndependent.span_eq_top_of_card_eq_finrank' hcard

/-- Canonical `K`-basis of `Fin d → K` formed by the normal vectors `c j` (`j ∈ N`) for a valid
cobasis `N`. -/
noncomputable def cobasisBasis (c : ι → Fin d → K) {N : Finset ι} (hN : IsCobasis c N) :
    Module.Basis N K (Fin d → K) :=
  Module.Basis.mk hN.linearIndependent hN.span_eq_top.ge

theorem cobasisBasis_def (c : ι → Fin d → K) {N : Finset ι} (hN : IsCobasis c N) :
    cobasisBasis c hN = Module.Basis.mk hN.linearIndependent hN.span_eq_top.ge := by rfl

@[simp, grind =]
theorem cobasisBasis_apply (c : ι → Fin d → K) {N : Finset ι} (hN : IsCobasis c N) (j : N) :
    cobasisBasis c hN j = c j.1 := by
  rw [cobasisBasis_def]; exact Module.Basis.mk_apply hN.linearIndependent hN.span_eq_top.ge j

/-- Canonical vertex `v_N ∈ Fin d → K` solving `c j ⬝ᵥ v_N = b j` for all `j ∈ N` when
`IsCobasis c N` holds, and `0` otherwise. -/
noncomputable def cobasisVertex (c : ι → Fin d → K) (b : ι → K) (N : Finset ι) : Fin d → K := by
  classical
  exact if hN : IsCobasis c N then
    fun k ↦ (cobasisBasis c hN).constr K (fun j : N ↦ b j.1) (Pi.single k 1)
  else 0

theorem cobasisVertex_def (c : ι → Fin d → K) (b : ι → K) (N : Finset ι)
    (hN : IsCobasis c N) (k : Fin d) :
    cobasisVertex c b N k =
      (cobasisBasis c hN).constr K (fun j : N ↦ b j.1) (Pi.single k 1) := by
  classical
  unfold cobasisVertex
  rw [dite_eq_left hN]

theorem cobasisVertex_of_not_isCobasis (c : ι → Fin d → K) (b : ι → K) (N : Finset ι)
    (hN : ¬ IsCobasis c N) :
    cobasisVertex c b N = 0 := by
  classical
  unfold cobasisVertex
  exact dite_eq_right hN

private lemma linearMap_constr_dotProduct_eq (c : ι → Fin d → K) (b : ι → K)
    {N : Finset ι} (hN : IsCobasis c N) (u : Fin d → K) :
    u ⬝ᵥ cobasisVertex c b N = (cobasisBasis c hN).constr K (fun j : N ↦ b j.1) u := by
  classical
  let L : (Fin d → K) →ₗ[K] K := (cobasisBasis c hN).constr K (fun j : N ↦ b j.1)
  have hu : u = ∑ k : Fin d, u k • Pi.single k (1 : K) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  calc u ⬝ᵥ cobasisVertex c b N
      = ∑ k : Fin d, u k * L (Pi.single k 1) := by
        simp only [dotProduct, cobasisVertex_def c b N hN, L]
    _ = L (∑ k : Fin d, u k • Pi.single k (1 : K)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = L u := by rw [← hu]

/-- The canonical vertex `cobasisVertex c b N` satisfies `c j ⬝ᵥ v_N = b j` for every `j ∈ N`. -/
theorem cobasisVertex_dotProduct {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {j : ι} (hj : j ∈ N) :
    c j ⬝ᵥ cobasisVertex c b N = b j := by
  rw [linearMap_constr_dotProduct_eq c b hN (c j), ← cobasisBasis_apply c hN ⟨j, hj⟩,
    Module.Basis.constr_basis]

/-- Any point `y` satisfying `c j ⬝ᵥ y = b j` for all `j ∈ N` equals `cobasisVertex c b N`. -/
theorem eq_cobasisVertex_of_forall_dotProduct {c : ι → Fin d → K} {b : ι → K} {N : Finset ι}
    (hN : IsCobasis c N) {y : Fin d → K} (hy : ∀ j ∈ N, c j ⬝ᵥ y = b j) :
    y = cobasisVertex c b N := by
  classical
  ext k
  let g : (Fin d → K) →ₗ[K] K :=
    { toFun := fun u ↦ u ⬝ᵥ y
      map_add' := fun u₁ u₂ ↦ add_dotProduct u₁ u₂ y
      map_smul' := fun r u ↦ by simp [smul_dotProduct] }
  have hL : (cobasisBasis c hN).constr K (fun j : N ↦ b j.1) = g := by
    refine (cobasisBasis c hN).ext fun j ↦ ?_
    rw [Module.Basis.constr_basis, cobasisBasis_apply]
    exact (hy j.1 j.2).symm
  rw [cobasisVertex_def c b N hN k, hL]
  simp [g]

/-- Every cobasic hyperplane has zero slack at `cobasisVertex c b N`. -/
theorem arrSlack_cobasisVertex {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {j : ι} (hj : j ∈ N) :
    arrSlack c b j (cobasisVertex c b N) = 0 := by
  rw [arrSlack_apply, cobasisVertex_dotProduct b hN hj, sub_self]

/-- A point `y : Fin d → K` is a vertex of the arrangement `(c, b)` if it equals
`cobasisVertex c b N` for some valid cobasis `N`. -/
def IsVertex (c : ι → Fin d → K) (b : ι → K) (y : Fin d → K) : Prop :=
  ∃ N, IsCobasis c N ∧ y = cobasisVertex c b N

theorem isVertex_def (c : ι → Fin d → K) (b : ι → K) (y : Fin d → K) :
    IsVertex c b y = (∃ N, IsCobasis c N ∧ y = cobasisVertex c b N) := by rfl

@[simp, grind =]
theorem isVertex_iff {c : ι → Fin d → K} {b : ι → K} {y : Fin d → K} :
    IsVertex c b y ↔ ∃ N, IsCobasis c N ∧ y = cobasisVertex c b N := by rfl

/-- The canonical vertex of any valid cobasis is a vertex of the arrangement. -/
theorem isVertex_cobasisVertex {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) : IsVertex c b (cobasisVertex c b N) :=
  isVertex_iff.mpr ⟨N, hN, rfl⟩

/-- A vertex `y` is degenerate when it is contained in strictly more than `d` hyperplanes of the
arrangement. -/
def IsDegenerateVertex (c : ι → Fin d → K) (b : ι → K) (y : Fin d → K) : Prop :=
  IsVertex c b y ∧ ∃ S : Finset ι, d < S.card ∧ ∀ i ∈ S, c i ⬝ᵥ y = b i

theorem isDegenerateVertex_def (c : ι → Fin d → K) (b : ι → K) (y : Fin d → K) :
    IsDegenerateVertex c b y =
      (IsVertex c b y ∧ ∃ S : Finset ι, d < S.card ∧ ∀ i ∈ S, c i ⬝ᵥ y = b i) := by rfl

@[simp, grind =]
theorem isDegenerateVertex_iff {c : ι → Fin d → K} {b : ι → K} {y : Fin d → K} :
    IsDegenerateVertex c b y ↔
      IsVertex c b y ∧ ∃ S : Finset ι, d < S.card ∧ ∀ i ∈ S, c i ⬝ᵥ y = b i := by rfl

end CobasisAndVertex

section RealVertexFace

private lemma faceDim_faceOfPoint_eq_zero_iff_subsingleton
    {ι : Type*} {d : ℕ} (A : ι → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ) (y : Fin d → ℝ) :
    faceDim (faceOfPoint A y) = 0 ↔ faceOfPoint A y = {y} := by
  rw [faceDim_def, Submodule.finrank_eq_zero, vectorSpan_eq_bot_iff_subsingleton,
    Set.subsingleton_iff_singleton (self_mem_faceOfPoint A y)]

private lemma mem_faceOfPoint_toAffine_add_iff {ι : Type*} {d : ℕ}
    (c : ι → Fin d → ℝ) (b : ι → ℝ) (y v : Fin d → ℝ) :
    y + v ∈ faceOfPoint (toAffineArrangement c b) y ↔
      ∀ i : ι, (c i ⬝ᵥ y = b i → c i ⬝ᵥ v = 0) ∧
        (c i ⬝ᵥ y < b i → c i ⬝ᵥ (y + v) < b i) ∧
        (b i < c i ⬝ᵥ y → b i < c i ⬝ᵥ (y + v)) := by
  rw [mem_faceOfPoint_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [signVector_apply, toAffineArrangement_apply, eval_mk, dotProductLM_apply,
    dotProduct_add]
  rcases lt_trichotomy (c i ⬝ᵥ y) (b i) with hlt | heq | hgt
  · have hneg : c i ⬝ᵥ y - b i < 0 := sub_neg.mpr hlt
    rw [sign_neg hneg, sign_eq_neg_one_iff, sub_neg]
    exact ⟨fun h ↦ ⟨fun heq' ↦ absurd heq' hlt.ne, fun _ ↦ h, fun hgt' ↦ absurd hgt' hlt.asymm⟩,
      fun h ↦ h.2.1 hlt⟩
  · have hzero : c i ⬝ᵥ y - b i = 0 := sub_eq_zero.mpr heq
    rw [hzero, sign_zero, sign_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ ⟨fun _ ↦ by linarith, fun hlt' ↦ absurd heq hlt'.ne,
      fun hgt' ↦ absurd heq hgt'.ne'⟩, fun h ↦ by rw [heq, h.1 heq, add_zero]⟩
  · have hpos : 0 < c i ⬝ᵥ y - b i := sub_pos.mpr hgt
    rw [sign_pos hpos, sign_eq_one_iff, sub_pos]
    exact ⟨fun h ↦ ⟨fun heq' ↦ absurd heq' hgt.ne', fun hlt' ↦ absurd hgt hlt'.asymm, fun _ ↦ h⟩,
      fun h ↦ h.2.2 hgt⟩

/-- Over `ℝ`, a point `y : Fin d → ℝ` is a vertex of `(c, b)` if and only if its face in
`toAffineArrangement c b` has affine dimension `0` (equivalently equals `{y}`). -/
theorem isVertex_iff_faceDim_faceOfPoint_eq_zero {ι : Type*} {d : ℕ} [Finite ι]
    (c : ι → Fin d → ℝ) (b : ι → ℝ) (y : Fin d → ℝ) :
    IsVertex c b y ↔ faceDim (faceOfPoint (toAffineArrangement c b) y) = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [faceDim_faceOfPoint_eq_zero_iff_subsingleton, isVertex_iff]
  constructor
  · rintro ⟨N, hN, rfl⟩
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · refine eq_cobasisVertex_of_forall_dotProduct hN fun j hj ↦ ?_
      have hsign := congrFun ((mem_faceOfPoint_iff _ _ _).mp hz) j
      simp only [signVector_apply, toAffineArrangement_apply, eval_mk, dotProductLM_apply,
        cobasisVertex_dotProduct b hN hj, sub_self, sign_zero] at hsign
      exact sub_eq_zero.mp (sign_eq_zero_iff.mp hsign)
    · rw [Set.mem_singleton_iff] at hz; subst hz
      exact self_mem_faceOfPoint _ _
  · intro hface
    let S : Set ι := {i : ι | c i ⬝ᵥ y = b i}
    have hspan_top : Submodule.span ℝ (c '' S) = ⊤ := by
      by_contra hne
      let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (c '' S)
      let dotDual : (Fin d → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
        { toFun := fun v ↦
            { toFun := fun u ↦ u.1 ⬝ᵥ v
              map_add' := fun u₁ u₂ ↦ add_dotProduct u₁.1 u₂.1 v
              map_smul' := fun r u ↦ by simp [smul_dotProduct] }
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun u ↦ dotProduct_add u.1 v₁ v₂
          map_smul' := fun r v ↦ LinearMap.ext fun u ↦ by simp [dotProduct_smul] }
      have hnot_inj : ¬ Function.Injective dotDual := fun hinj ↦ by
        have hle : Module.finrank ℝ (Fin d → ℝ) ≤ Module.finrank ℝ (Module.Dual ℝ W) :=
          LinearMap.finrank_le_finrank_of_injective hinj
        have hlt : Module.finrank ℝ W < Module.finrank ℝ (⊤ : Submodule ℝ (Fin d → ℝ)) :=
          Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        rw [Subspace.dual_finrank_eq] at hle
        rw [finrank_top] at hlt
        exact (not_lt_of_ge hle) hlt
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
      push Not at hnot_inj
      obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
      have hv_zero : ∀ i ∈ S, c i ⬝ᵥ v = 0 := fun i hi ↦
        LinearMap.congr_fun hv_ker ⟨c i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
      let rad : ι → ℝ := fun i ↦
        if c i ⬝ᵥ y = b i then 1
        else |b i - c i ⬝ᵥ y| / (2 * (|c i ⬝ᵥ v| + 1))
      let radSet : Finset ℝ := insert 1 (Finset.univ.image rad)
      let t : ℝ := radSet.min' (Finset.insert_nonempty 1 _)
      have ht_pos : 0 < t := (Finset.lt_min'_iff ..).mpr fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact zero_lt_one
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
          dsimp only [rad]
          split_ifs with hi
          · exact zero_lt_one
          · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hi))) (by positivity)
      have hmem : y + t • v ∈ faceOfPoint (toAffineArrangement c b) y := by
        rw [mem_faceOfPoint_toAffine_add_iff]
        intro i
        refine ⟨fun heq ↦ by rw [dotProduct_smul, hv_zero i heq, smul_zero], fun hlt ↦ ?_,
          fun hgt ↦ ?_⟩
        · have hne_i : c i ⬝ᵥ y ≠ b i := hlt.ne
          have hbd : t * (2 * (|c i ⬝ᵥ v| + 1)) ≤ |b i - c i ⬝ᵥ y| :=
            (le_div_iff₀ (by positivity : 0 < 2 * (|c i ⬝ᵥ v| + 1))).mp <| by
              simpa [rad, hne_i] using Finset.min'_le radSet (rad i)
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          have habs : |t * (c i ⬝ᵥ v)| < b i - c i ⬝ᵥ y := by
            rw [abs_mul, abs_of_pos ht_pos, ← abs_of_pos (sub_pos.mpr hlt)]
            nlinarith [abs_nonneg (c i ⬝ᵥ v)]
          linarith [(abs_lt.mp habs).2]
        · have hne_i : c i ⬝ᵥ y ≠ b i := hgt.ne'
          have hbd : t * (2 * (|c i ⬝ᵥ v| + 1)) ≤ |b i - c i ⬝ᵥ y| :=
            (le_div_iff₀ (by positivity : 0 < 2 * (|c i ⬝ᵥ v| + 1))).mp <| by
              simpa [rad, hne_i] using Finset.min'_le radSet (rad i)
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          have habs : |t * (c i ⬝ᵥ v)| < c i ⬝ᵥ y - b i := by
            have heq_abs : |b i - c i ⬝ᵥ y| = c i ⬝ᵥ y - b i := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
            rw [abs_mul, abs_of_pos ht_pos, ← heq_abs]
            nlinarith [abs_nonneg (c i ⬝ᵥ v)]
          linarith [(abs_lt.mp habs).1]
      rw [hface, Set.mem_singleton_iff] at hmem
      have htv0 : t • v = 0 := by simpa using congrArg (· - y) hmem
      exact hv_ne ((smul_eq_zero.mp htv0).resolve_left ht_pos.ne')
    obtain ⟨s, hsS, -, hspan_sub, hli⟩ :=
      exists_linearIndepOn_extension (K := ℝ) (v := c)
        (s := (∅ : Set ι)) (linearIndepOn_empty ℝ _) (Set.empty_subset S)
    let N : Finset ι := s.toFinite.toFinset
    have hNcoe : (N : Set ι) = s := s.toFinite.coe_toFinset
    have hliN : LinearIndependent ℝ (fun j : N ↦ c j.1) := by
      have hli_s : LinearIndependent ℝ (fun j : s ↦ c j.1) := hli
      exact hli_s.comp (fun j : N ↦ ⟨j.1, hNcoe ▸ j.2⟩)
        fun j₁ j₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    have hspan_N : Submodule.span ℝ (Set.range (fun j : N ↦ c j.1)) = ⊤ := by
      have hrange : Set.range (fun j : N ↦ c j.1) = c '' s := by
        ext x; constructor
        · rintro ⟨j, rfl⟩; exact ⟨j.1, hNcoe ▸ j.2, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, Finset.mem_coe.mp (hNcoe.symm ▸ hj)⟩, rfl⟩
      rw [hrange, eq_top_iff, ← hspan_top]
      exact Submodule.span_le.mpr hspan_sub
    have hcard : N.card = d := by
      have hfin := Module.finrank_eq_card_basis (Module.Basis.mk hliN hspan_N.ge)
      rw [Module.finrank_fin_fun ℝ, Fintype.card_coe] at hfin
      exact hfin.symm
    have hN : IsCobasis c N := isCobasis_iff.mpr ⟨hcard, hliN⟩
    exact ⟨N, hN, eq_cobasisVertex_of_forall_dotProduct hN fun j hj ↦ hsS (hNcoe ▸ hj)⟩

end RealVertexFace

/-! ### 3. Canonical arrangement dictionaries and pivot compatibility -/

section ArrDict

variable {ι K : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι] [Field K]

/-- Canonical objective-free arrangement dictionary `D(N)` associated with cobasis `N`. -/
noncomputable def arrDict (c : ι → Fin d → K) (b : ι → K) (N : Finset ι) : Dictionary ι K := by
  classical
  exact Dictionary.mk' N
    (fun i ↦ arrSlack c b i (cobasisVertex c b N))
    (fun i j ↦
      if hN : IsCobasis c N then
        if hj : j ∈ N then (cobasisBasis c hN).repr (c i) ⟨j, hj⟩ else 0
      else 0)

@[simp]
theorem arrDict_cobasis (c : ι → Fin d → K) (b : ι → K) (N : Finset ι) :
    (arrDict c b N).cobasis = N := by
  classical
  unfold arrDict; exact Dictionary.mk'_cobasis _ _ _

@[simp]
theorem arrDict_basis (c : ι → Fin d → K) (b : ι → K) (N : Finset ι) :
    (arrDict c b N).basis = Nᶜ := by
  classical
  unfold arrDict; exact Dictionary.mk'_basis _ _ _

theorem arrDict_constCol (c : ι → Fin d → K) (b : ι → K) (N : Finset ι) (i : ι) :
    (arrDict c b N).constCol i =
      if i ∉ N then arrSlack c b i (cobasisVertex c b N) else 0 := by
  classical
  unfold arrDict; exact Dictionary.mk'_constCol _ _ _ i

theorem arrDict_constCol_of_notMem (c : ι → Fin d → K) (b : ι → K) {N : Finset ι}
    {i : ι} (hi : i ∉ N) :
    (arrDict c b N).constCol i = arrSlack c b i (cobasisVertex c b N) := by
  rw [arrDict_constCol, ite_eq_left hi]

theorem arrDict_constCol_eq_zero_iff (c : ι → Fin d → K) (b : ι → K) {N : Finset ι}
    {i : ι} (hi : i ∉ N) :
    (arrDict c b N).constCol i = 0 ↔ c i ⬝ᵥ cobasisVertex c b N = b i := by
  rw [arrDict_constCol_of_notMem c b hi, arrSlack_apply, sub_eq_zero, eq_comm]

theorem arrDict_coeff (c : ι → Fin d → K) (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {i j : ι} (hi : i ∉ N) (hj : j ∈ N) :
    (arrDict c b N).coeff i j = (cobasisBasis c hN).repr (c i) ⟨j, hj⟩ := by
  classical
  unfold arrDict
  rw [Dictionary.mk'_coeff, ite_eq_left ⟨hi, hj⟩, dite_eq_left hN, dite_eq_left hj]

/-- Normal-vector decomposition along the cobasis: for `i ∈ (arrDict c b N).basis`,
`c i = ∑ j ∈ N, (arrDict c b N).coeff i j • c j`. -/
theorem arrDict_normal_eq {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {i : ι} (hi : i ∈ (arrDict c b N).basis) :
    c i = ∑ j ∈ N, (arrDict c b N).coeff i j • c j := by
  have hiN : i ∉ N := by simpa [arrDict_basis] using hi
  have hsum : ∑ j : N, (cobasisBasis c hN).repr (c i) j • c j.1 = c i := by
    simpa only [cobasisBasis_apply] using (cobasisBasis c hN).sum_repr (c i)
  rw [← hsum]
  symm
  calc ∑ j ∈ N, (arrDict c b N).coeff i j • c j
      = ∑ j : N, (arrDict c b N).coeff i j.1 • c j.1 := by
        symm; exact Finset.sum_coe_sort N (fun j ↦ (arrDict c b N).coeff i j • c j)
    _ = ∑ j : N, (cobasisBasis c hN).repr (c i) j • c j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [arrDict_coeff c b hN hiN j.2]

/-- Slack equation identity: for every valid cobasis `N`, basic index `i ∈ (arrDict c b N).basis`,
and point `y : Fin d → K`, `arrSlack c b i y` equals the constant entry plus the linear combination
of the cobasic slacks weighted by `(arrDict c b N).coeff i j`. -/
theorem arrDict_slack_eq {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {i : ι} (hi : i ∈ (arrDict c b N).basis) (y : Fin d → K) :
    arrSlack c b i y =
      (arrDict c b N).constCol i +
        ∑ j ∈ N, (arrDict c b N).coeff i j * arrSlack c b j y := by
  have hiN : i ∉ N := by simpa [arrDict_basis] using hi
  rw [arrDict_constCol_of_notMem c b hiN, arrSlack_apply, arrSlack_apply]
  have hnorm : c i ⬝ᵥ y = ∑ j ∈ N, (arrDict c b N).coeff i j * (c j ⬝ᵥ y) := by
    calc c i ⬝ᵥ y
        = (∑ j ∈ N, (arrDict c b N).coeff i j • c j) ⬝ᵥ y := by
          rw [← arrDict_normal_eq b hN hi]
      _ = ∑ j ∈ N, (arrDict c b N).coeff i j * (c j ⬝ᵥ y) := by
          simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hnorm_v : c i ⬝ᵥ cobasisVertex c b N = ∑ j ∈ N, (arrDict c b N).coeff i j * b j := by
    calc c i ⬝ᵥ cobasisVertex c b N
        = (∑ j ∈ N, (arrDict c b N).coeff i j • c j) ⬝ᵥ cobasisVertex c b N := by
          rw [← arrDict_normal_eq b hN hi]
      _ = ∑ j ∈ N, (arrDict c b N).coeff i j * (c j ⬝ᵥ cobasisVertex c b N) := by
          simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = ∑ j ∈ N, (arrDict c b N).coeff i j * b j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [cobasisVertex_dotProduct b hN hj]
  rw [hnorm, hnorm_v]
  simp only [arrSlack_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- For every point `y : Fin d → K`, the slack vector `i ↦ arrSlack c b i y` satisfies
`arrDict c b N`. -/
theorem satisfiesDict_arrSlack {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) (y : Fin d → K) :
    SatisfiesDict (arrDict c b N) (fun i ↦ arrSlack c b i y) := by
  rw [satisfiesDict_iff]
  intro i hi
  simpa only [arrDict_cobasis] using arrDict_slack_eq b hN hi y

/-- Every solution `x : ι → K` of `SatisfiesDict (arrDict c b N) x` equals the slack vector
`i ↦ arrSlack c b i y` for a unique point `y : Fin d → K`. -/
theorem eq_arrSlack_of_satisfiesDict {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {x : ι → K} (hx : SatisfiesDict (arrDict c b N) x) :
    ∃! y : Fin d → K, ∀ i : ι, x i = arrSlack c b i y := by
  rw [satisfiesDict_iff] at hx
  let y : Fin d → K := cobasisVertex c (fun j ↦ b j - x j) N
  refine ⟨y, fun i ↦ ?_, fun y' hy' ↦ ?_⟩
  · by_cases hi : i ∈ N
    · rw [arrSlack_apply, cobasisVertex_dotProduct (fun j ↦ b j - x j) hN hi]; ring
    · have hiB : i ∈ (arrDict c b N).basis := by simpa [arrDict_basis] using hi
      rw [hx i hiB, arrDict_slack_eq b hN hiB y, arrDict_cobasis]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [arrSlack_apply, cobasisVertex_dotProduct (fun k ↦ b k - x k) hN hj]; ring
  · refine eq_cobasisVertex_of_forall_dotProduct hN fun j hj ↦ ?_
    have hj' := hy' j
    rw [arrSlack_apply] at hj'
    rw [hj', sub_sub_cancel]

/-- Cobasis exchange criterion: replacing `s ∈ N` by `r ∉ N` yields a valid cobasis if and only
if the pivot entry `(arrDict c b N).coeff r s` is nonzero. -/
theorem isCobasis_exchange_iff {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {r s : ι} (hr : r ∉ N) (hs : s ∈ N) :
    IsCobasis c (insert r (N.erase s)) ↔ (arrDict c b N).coeff r s ≠ 0 := by
  let N' : Finset ι := insert r (N.erase s)
  let Nsub : Finset ι := N.erase s
  have hr_sub : r ∉ Nsub := fun hm ↦ hr (Finset.mem_of_mem_erase hm)
  have hcard : N'.card = d := by
    rw [show N' = insert r Nsub from rfl, Finset.card_insert_of_notMem hr_sub,
      Finset.card_erase_add_one hs, hN.card_eq]
  let e : Option Nsub ≃ N' :=
    { toFun := fun o ↦ match o with
        | none => ⟨r, Finset.mem_insert_self r Nsub⟩
        | some j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      invFun := fun j ↦ if h : j.1 = r then none
        else some ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some j =>
          have hjr : j.1 ≠ r := fun heq ↦ hr_sub (heq ▸ j.2)
          simp [hjr]
      right_inv := fun j ↦ by
        by_cases hjr : j.1 = r
        · simp [hjr, Subtype.ext_iff]
        · simp [hjr] }
  have hli_sub : LinearIndependent K (fun j : Nsub ↦ c j.1) :=
    hN.linearIndependent.comp (fun j : Nsub ↦ ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
      (fun j₁ j₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have hli_iff : LinearIndependent K (fun j : N' ↦ c j.1) ↔
      c r ∉ Submodule.span K (Set.range (fun j : Nsub ↦ c j.1)) := by
    rw [← linearIndependent_equiv e, linearIndependent_option]
    have hcomp : ((fun j : N' ↦ c j.1) ∘ e) ∘ (↑) = fun j : Nsub ↦ c j.1 := by ext j k; rfl
    rw [hcomp]
    exact ⟨fun ⟨_, hnot⟩ ↦ hnot, fun hnot ↦ ⟨hli_sub, hnot⟩⟩
  have hmem_sub : ∀ x, x ∈ Submodule.span K (Set.range (fun j : Nsub ↦ c j.1)) ↔
      (cobasisBasis c hN).repr x ⟨s, hs⟩ = 0 := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ (cobasisBasis c hN).repr y ⟨s, hs⟩ = 0)
        ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun t a _ ha ↦ by simp [ha]) hx
      rintro _ ⟨j, rfl⟩
      have hjs : (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : N) ≠ ⟨s, hs⟩ :=
        fun h ↦ (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h)
      have hj_eq : (fun j : Nsub ↦ c j.1) j =
          cobasisBasis c hN ⟨j.1, Finset.mem_of_mem_erase j.2⟩ :=
        (cobasisBasis_apply c hN ⟨j.1, Finset.mem_of_mem_erase j.2⟩).symm
      rw [hj_eq, Module.Basis.repr_self_apply, ite_eq_right hjs]
    · intro hx
      have hsum : x = ∑ j : N, (cobasisBasis c hN).repr x j • c j.1 := by
        simpa only [cobasisBasis_apply] using ((cobasisBasis c hN).sum_repr x).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hjs : j = ⟨s, hs⟩
      · subst hjs; simp [hx]
      · have hj_sub : j.1 ∈ Nsub :=
          Finset.mem_erase.mpr ⟨fun heq ↦ hjs (Subtype.ext heq), j.2⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hj_sub⟩, rfl⟩)
  rw [isCobasis_iff, hli_iff, hmem_sub, arrDict_coeff c b hN hr hs]
  exact ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨hcard, hne⟩⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma cobasisVertex_add_single_slack {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) (k : N) :
    ∃ y : Fin d → K, arrSlack c b k.1 y = 1 ∧ ∀ j ∈ N, j ≠ k.1 → arrSlack c b j y = 0 := by
  classical
  let y := cobasisVertex c (fun j ↦ if j = k.1 then b j - 1 else b j) N
  refine ⟨y, ?_, fun j hj hjk ↦ ?_⟩
  · rw [arrSlack_apply, cobasisVertex_dotProduct (fun j ↦ if j = k.1 then b j - 1 else b j) hN k.2,
      ite_eq_left rfl]
    ring
  · rw [arrSlack_apply, cobasisVertex_dotProduct (fun j ↦ if j = k.1 then b j - 1 else b j) hN hj,
      ite_eq_right hjk, sub_self]

omit [Fintype ι] [DecidableEq ι] in
private lemma slack_linear_eq_const_and_coeff {c : ι → Fin d → K} (b : ι → K) {N' : Finset ι}
    (hN' : IsCobasis c N') {c₁ c₂ : K} {a₁ a₂ : ι → K}
    (hdiff : ∀ y : Fin d → K,
      (c₁ - c₂) + ∑ j ∈ N', (a₁ j - a₂ j) * arrSlack c b j y = 0) :
    c₁ = c₂ ∧ ∀ k ∈ N', a₁ k = a₂ k := by
  have hconst : c₁ = c₂ := by
    have hd0 := hdiff (cobasisVertex c b N')
    have hzero : ∀ j ∈ N', (a₁ j - a₂ j) * arrSlack c b j (cobasisVertex c b N') = 0 :=
      fun j hj ↦ by rw [arrSlack_cobasisVertex b hN' hj, mul_zero]
    rw [Finset.sum_eq_zero hzero, add_zero] at hd0
    exact sub_eq_zero.mp hd0
  refine ⟨hconst, fun k hkN' ↦ ?_⟩
  obtain ⟨y, hyk, hy_other⟩ := cobasisVertex_add_single_slack b hN' ⟨k, hkN'⟩
  have hd := hdiff y
  rw [hconst, sub_self, zero_add] at hd
  have hsum_single : ∑ j ∈ N', (a₁ j - a₂ j) * arrSlack c b j y = a₁ k - a₂ k := by
    rw [Finset.sum_eq_single k (fun j hj hjk ↦ by rw [hy_other j hj hjk, mul_zero])
      (fun h ↦ absurd hkN' h), hyk, mul_one]
  rw [hsum_single] at hd
  exact sub_eq_zero.mp hd

/-- Pivoting compatibility: pivoting `arrDict c b N` on a pivotable pair `(r, s)` produces the
canonical arrangement dictionary `arrDict c b (insert r (N.erase s))`. -/
theorem pivot_arrDict {c : ι → Fin d → K} (b : ι → K) {N : Finset ι}
    (hN : IsCobasis c N) {r s : ι} (hp : IsPivotable (arrDict c b N) r s) :
    (arrDict c b N).pivot r s = arrDict c b (insert r (N.erase s)) := by
  have hrN : r ∉ N := by simpa [arrDict_basis] using hp.mem_basis
  have hsN : s ∈ N := by simpa [arrDict_cobasis] using hp.mem_cobasis
  let N' : Finset ι := insert r (N.erase s)
  have hN' : IsCobasis c N' := (isCobasis_exchange_iff b hN hrN hsN).mpr hp.coeff_ne_zero
  have hcob : ((arrDict c b N).pivot r s).cobasis = (arrDict c b N').cobasis := by
    rw [Dictionary.pivot_cobasis hp, arrDict_cobasis, arrDict_cobasis]
  have hrow : ∀ {i : ι}, i ∈ ((arrDict c b N).pivot r s).basis →
      ((arrDict c b N).pivot r s).constCol i = (arrDict c b N').constCol i ∧
        ∀ k ∈ N', ((arrDict c b N).pivot r s).coeff i k = (arrDict c b N').coeff i k := by
    intro i hi
    refine slack_linear_eq_const_and_coeff b hN' fun y ↦ ?_
    have hi_new : i ∈ (arrDict c b N').basis := by
      simpa only [Dictionary.basis_def, hcob] using hi
    have hpiv_sat := (satisfiesDict_pivot_iff hp).mpr (satisfiesDict_arrSlack b hN y)
    have hnew_sat := satisfiesDict_arrSlack b hN' y
    have h1 := satisfiesDict_iff.mp hpiv_sat i hi
    have h2 := satisfiesDict_iff.mp hnew_sat i hi_new
    rw [Dictionary.pivot_cobasis hp, arrDict_cobasis] at h1
    rw [arrDict_cobasis] at h2
    have hsub := congrArg₂ (· - ·) h1 h2
    simp only [sub_self] at hsub
    have hrew : ((arrDict c b N).pivot r s).constCol i - (arrDict c b N').constCol i +
          ∑ j ∈ N', (((arrDict c b N).pivot r s).coeff i j - (arrDict c b N').coeff i j) *
            arrSlack c b j y =
        (((arrDict c b N).pivot r s).constCol i +
            ∑ j ∈ N', ((arrDict c b N).pivot r s).coeff i j * arrSlack c b j y) -
          ((arrDict c b N').constCol i +
            ∑ j ∈ N', (arrDict c b N').coeff i j * arrSlack c b j y) := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hrew, ← hsub]
  refine Dictionary.ext hcob (fun i hi ↦ (hrow hi).1) (fun i hi k hk ↦ ?_)
  have hkN' : k ∈ N' := by
    rw [Dictionary.pivot_cobasis hp, arrDict_cobasis] at hk; exact hk
  exact (hrow hi).2 k hkN'

/-- Pivoting along a degenerate leaving row `(arrDict c b N).constCol r = 0` preserves the
cobasis vertex. -/
theorem cobasisVertex_exchange_of_constCol_eq_zero {c : ι → Fin d → K} (b : ι → K)
    {N : Finset ι} (hN : IsCobasis c N) {r s : ι} (hp : IsPivotable (arrDict c b N) r s)
    (hz : (arrDict c b N).constCol r = 0) :
    cobasisVertex c b (insert r (N.erase s)) = cobasisVertex c b N := by
  have hrN : r ∉ N := by simpa [arrDict_basis] using hp.mem_basis
  have hsN : s ∈ N := by simpa [arrDict_cobasis] using hp.mem_cobasis
  have hN' : IsCobasis c (insert r (N.erase s)) :=
    (isCobasis_exchange_iff b hN hrN hsN).mpr hp.coeff_ne_zero
  symm
  refine eq_cobasisVertex_of_forall_dotProduct hN' fun j hj ↦ ?_
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact (arrDict_constCol_eq_zero_iff c b hrN).mp hz
  · exact cobasisVertex_dotProduct b hN (Finset.mem_of_mem_erase hj')

end ArrDict

/-! ### 4. Canonical arrangement dictionary with objective row -/

section ArrObjDict

variable {ι K : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι] [Field K]

/-- Canonical objective-equipped arrangement dictionary for objective slack
`x_f = bObj - cObj ⬝ᵥ y`. -/
noncomputable def arrObjDict (c : ι → Fin d → K) (b : ι → K)
    (cObj : Fin d → K) (bObj : K) (N : Finset ι) : ObjectiveDictionary ι K := by
  classical
  exact
    { toDictionary := arrDict c b N
      objConst := bObj - cObj ⬝ᵥ cobasisVertex c b N
      objRow := fun j ↦
        if hN : IsCobasis c N then
          if hj : j ∈ N then (cobasisBasis c hN).repr cObj ⟨j, hj⟩ else 0
        else 0
      objRow_notMem := fun j hj ↦ by
        rw [arrDict_cobasis] at hj
        by_cases hN : IsCobasis c N
        · rw [dite_eq_left hN, dite_eq_right hj]
        · rw [dite_eq_right hN] }

@[simp]
theorem arrObjDict_toDictionary (c : ι → Fin d → K) (b : ι → K)
    (cObj : Fin d → K) (bObj : K) (N : Finset ι) :
    (arrObjDict c b cObj bObj N).toDictionary = arrDict c b N := by rfl

theorem arrObjDict_objConst (c : ι → Fin d → K) (b : ι → K)
    (cObj : Fin d → K) (bObj : K) (N : Finset ι) :
    (arrObjDict c b cObj bObj N).objConst = bObj - cObj ⬝ᵥ cobasisVertex c b N := by rfl

theorem arrObjDict_objRow (c : ι → Fin d → K) (b : ι → K)
    (cObj : Fin d → K) (bObj : K) {N : Finset ι} (hN : IsCobasis c N)
    {j : ι} (hj : j ∈ N) :
    (arrObjDict c b cObj bObj N).objRow j = (cobasisBasis c hN).repr cObj ⟨j, hj⟩ := by
  classical
  unfold arrObjDict
  simp only [dite_eq_left hN, dite_eq_left hj]

/-- Normal-vector decomposition of the objective normal `cObj` along a valid cobasis `N`. -/
theorem arrObjDict_normal_eq (c : ι → Fin d → K) (b : ι → K)
    (cObj : Fin d → K) (bObj : K) {N : Finset ι} (hN : IsCobasis c N) :
    cObj = ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j • c j := by
  have hsum : ∑ j : N, (cobasisBasis c hN).repr cObj j • c j.1 = cObj := by
    simpa only [cobasisBasis_apply] using (cobasisBasis c hN).sum_repr cObj
  conv_lhs => rw [← hsum]
  symm
  calc ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j • c j
      = ∑ j : N, (arrObjDict c b cObj bObj N).objRow j.1 • c j.1 := by
        symm; exact Finset.sum_coe_sort N (fun j ↦ (arrObjDict c b cObj bObj N).objRow j • c j)
    _ = ∑ j : N, (cobasisBasis c hN).repr cObj j • c j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [arrObjDict_objRow c b cObj bObj hN j.2]

/-- Objective slack identity for `arrObjDict`. -/
theorem arrObjDict_slack_eq (c : ι → Fin d → K) (b : ι → K)
    (cObj : Fin d → K) (bObj : K) {N : Finset ι} (hN : IsCobasis c N) (y : Fin d → K) :
    bObj - cObj ⬝ᵥ y =
      (arrObjDict c b cObj bObj N).objConst +
        ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j * arrSlack c b j y := by
  rw [arrObjDict_objConst]
  have hnorm : cObj ⬝ᵥ y = ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j * (c j ⬝ᵥ y) := by
    calc cObj ⬝ᵥ y
        = (∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j • c j) ⬝ᵥ y := by
          rw [← arrObjDict_normal_eq c b cObj bObj hN]
      _ = ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j * (c j ⬝ᵥ y) := by
          simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hnorm_v : cObj ⬝ᵥ cobasisVertex c b N =
      ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j * b j := by
    calc cObj ⬝ᵥ cobasisVertex c b N
        = (∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j • c j) ⬝ᵥ cobasisVertex c b N := by
          rw [← arrObjDict_normal_eq c b cObj bObj hN]
      _ = ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j * (c j ⬝ᵥ cobasisVertex c b N) := by
          simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = ∑ j ∈ N, (arrObjDict c b cObj bObj N).objRow j * b j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [cobasisVertex_dotProduct b hN hj]
  rw [hnorm, hnorm_v]
  simp only [arrSlack_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Pivoting compatibility for objective-equipped arrangement dictionaries. -/
theorem pivot_arrObjDict (c : ι → Fin d → K) (b : ι → K)
    (cObj : Fin d → K) (bObj : K) {N : Finset ι} (hN : IsCobasis c N)
    {r s : ι} (hp : IsPivotable (arrDict c b N) r s) :
    (arrObjDict c b cObj bObj N).pivot r s =
      arrObjDict c b cObj bObj (insert r (N.erase s)) := by
  have hpObj : IsPivotable (arrObjDict c b cObj bObj N).toDictionary r s := by
    simpa [arrObjDict_toDictionary] using hp
  have hrN : r ∉ N := by simpa [arrDict_basis] using hp.mem_basis
  have hsN : s ∈ N := by simpa [arrDict_cobasis] using hp.mem_cobasis
  let N' : Finset ι := insert r (N.erase s)
  have hN' : IsCobasis c N' := (isCobasis_exchange_iff b hN hrN hsN).mpr hp.coeff_ne_zero
  have hrow : ((arrObjDict c b cObj bObj N).pivot r s).objConst =
        (arrObjDict c b cObj bObj N').objConst ∧
      ∀ k ∈ N', ((arrObjDict c b cObj bObj N).pivot r s).objRow k =
        (arrObjDict c b cObj bObj N').objRow k := by
    refine slack_linear_eq_const_and_coeff b hN' fun y ↦ ?_
    have hsat_old : SatisfiesObjDict (arrObjDict c b cObj bObj N)
        (fun i ↦ arrSlack c b i y) (bObj - cObj ⬝ᵥ y) :=
      satisfiesObjDict_iff.mpr ⟨by simpa using satisfiesDict_arrSlack b hN y,
        by simpa [arrObjDict_toDictionary, arrDict_cobasis] using
          arrObjDict_slack_eq c b cObj bObj hN y⟩
    have hsat_piv := (satisfiesObjDict_pivot_iff hpObj).mpr hsat_old
    have h1 := (satisfiesObjDict_iff.mp hsat_piv).2
    have h2 := arrObjDict_slack_eq c b cObj bObj hN' y
    have hcob_piv : ((arrObjDict c b cObj bObj N).pivot r s).cobasis = N' := by
      rw [ObjectiveDictionary.pivot_toDictionary, arrObjDict_toDictionary,
        Dictionary.pivot_cobasis hp, arrDict_cobasis]
    rw [hcob_piv] at h1
    have hsub := congrArg₂ (· - ·) h1 h2
    simp only [sub_self] at hsub
    have hrew : ((arrObjDict c b cObj bObj N).pivot r s).objConst -
          (arrObjDict c b cObj bObj N').objConst +
          ∑ j ∈ N', (((arrObjDict c b cObj bObj N).pivot r s).objRow j -
            (arrObjDict c b cObj bObj N').objRow j) * arrSlack c b j y =
        (((arrObjDict c b cObj bObj N).pivot r s).objConst +
            ∑ j ∈ N', ((arrObjDict c b cObj bObj N).pivot r s).objRow j * arrSlack c b j y) -
          ((arrObjDict c b cObj bObj N').objConst +
            ∑ j ∈ N', (arrObjDict c b cObj bObj N').objRow j * arrSlack c b j y) := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hrew, ← hsub]
  apply ObjectiveDictionary.ext
  · simp [ObjectiveDictionary.pivot_toDictionary, arrObjDict_toDictionary, pivot_arrDict b hN hp]
  · exact hrow.1
  · intro k hk
    have hkN' : k ∈ N' := by
      change k ∈ ((arrObjDict c b cObj bObj N).pivot r s).toDictionary.cobasis at hk
      rwa [ObjectiveDictionary.pivot_toDictionary, arrObjDict_toDictionary,
        Dictionary.pivot_cobasis hp, arrDict_cobasis] at hk
    exact hrow.2 k hkN'

end ArrObjDict

/-! ### 5. Concrete `ℚ` and `ℝ` witnesses -/

section Witnesses

private lemma isCobasis_fin2_std {ι K : Type*} [DecidableEq ι] [Field K]
    {c : ι → Fin 2 → K} {a b : ι} (hab : a ≠ b) (ha : c a = ![1, 0]) (hb : c b = ![0, 1]) :
    IsCobasis c ({a, b} : Finset ι) := by
  refine isCobasis_iff.mpr ⟨Finset.card_pair hab, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h01 : ({a, b} : Finset ι).attach =
      {⟨a, Finset.mem_insert_self a _⟩,
        ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩} := by
    ext x
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    exact (Finset.mem_insert.mp x.2).imp id Finset.mem_singleton.mp
  have hne : (⟨a, Finset.mem_insert_self a _⟩ : ({a, b} : Finset ι)) ≠
      ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ :=
    fun h ↦ hab (congrArg Subtype.val h)
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Finset.univ_eq_attach, h01, Finset.sum_pair hne, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, ha, hb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  rcases Finset.mem_insert.mp j.2 with hja | hjb
  · have : j = ⟨a, Finset.mem_insert_self a _⟩ := Subtype.ext hja; subst this; exact h0
  · have : j = ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ :=
      Subtype.ext (Finset.mem_singleton.mp hjb)
    subst this; exact h1

private def witnessNormalsRat : Fin 3 → Fin 2 → ℚ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]

private def witnessRhsRat : Fin 3 → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 2

/-- Concrete `Fin 3` rational witness verifying `IsCobasis`, `IsVertex`, `IsDegenerateVertex`,
`pivot_arrDict`, and `pivot_arrObjDict`. -/
theorem exists_degenerateVertex_and_pivot_arrDict_rat :
    ∃ (c : Fin 3 → Fin 2 → ℚ) (b : Fin 3 → ℚ) (cObj : Fin 2 → ℚ) (bObj : ℚ)
        (N : Finset (Fin 3)) (r s : Fin 3),
      IsCobasis c N ∧ IsVertex c b (cobasisVertex c b N) ∧
        IsDegenerateVertex c b (cobasisVertex c b N) ∧
        IsPivotable (arrDict c b N) r s ∧
        (arrDict c b N).pivot r s = arrDict c b (insert r (N.erase s)) ∧
        (arrObjDict c b cObj bObj N).pivot r s =
          arrObjDict c b cObj bObj (insert r (N.erase s)) := by
  have hN : IsCobasis witnessNormalsRat ({0, 1} : Finset (Fin 3)) :=
    isCobasis_fin2_std (by decide : (0 : Fin 3) ≠ 1) rfl rfl
  have hv_eq : cobasisVertex witnessNormalsRat witnessRhsRat {0, 1} = ![1, 1] := by
    symm
    refine eq_cobasisVertex_of_forall_dotProduct hN fun j hj ↦ ?_
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · simp [witnessNormalsRat, witnessRhsRat, dotProduct, Fin.sum_univ_two]
    · rcases Finset.mem_singleton.mp hj' with rfl
      simp [witnessNormalsRat, witnessRhsRat, dotProduct, Fin.sum_univ_two]
  have hdeg : IsDegenerateVertex witnessNormalsRat witnessRhsRat
      (cobasisVertex witnessNormalsRat witnessRhsRat {0, 1}) := by
    refine isDegenerateVertex_iff.mpr
      ⟨isVertex_cobasisVertex witnessRhsRat hN, Finset.univ, by decide, fun i _ ↦ ?_⟩
    rw [hv_eq]
    fin_cases i <;> simp [witnessNormalsRat, witnessRhsRat, dotProduct, Fin.sum_univ_two]
    norm_num
  have h20 : (arrDict witnessNormalsRat witnessRhsRat {0, 1}).coeff 2 0 = 1 := by
    have h2_not : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
    have h0_mem : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
    have h1_mem : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
    have hsum : witnessNormalsRat 2 =
        (1 : ℚ) • witnessNormalsRat 0 + (1 : ℚ) • witnessNormalsRat 1 := by
      ext k; fin_cases k <;> simp [witnessNormalsRat]
    have hcoeff_eq := congrArg ((cobasisBasis witnessNormalsRat hN).repr) hsum
    rw [map_add, map_smul, map_smul, ← cobasisBasis_apply witnessNormalsRat hN ⟨0, h0_mem⟩,
      ← cobasisBasis_apply witnessNormalsRat hN ⟨1, h1_mem⟩,
      Module.Basis.repr_self, Module.Basis.repr_self] at hcoeff_eq
    have h0_coord := congrFun (congrArg (fun f : _ →₀ ℚ ↦ (f : _ → ℚ)) hcoeff_eq) ⟨0, h0_mem⟩
    have hne01 : (⟨1, h1_mem⟩ : ({0, 1} : Finset (Fin 3))) ≠ ⟨0, h0_mem⟩ :=
      fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (congrArg Subtype.val h)
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne01.symm, smul_eq_mul, mul_one, mul_zero,
      add_zero] at h0_coord
    rw [arrDict_coeff witnessNormalsRat witnessRhsRat hN h2_not h0_mem, h0_coord]
  have hp : IsPivotable (arrDict witnessNormalsRat witnessRhsRat {0, 1}) 2 0 := by
    rw [isPivotable_iff, arrDict_basis, arrDict_cobasis]
    exact ⟨by decide, by decide, h20 ▸ one_ne_zero⟩
  exact ⟨witnessNormalsRat, witnessRhsRat, ![1, 2], 5, {0, 1}, 2, 0, hN,
    isVertex_cobasisVertex witnessRhsRat hN, hdeg, hp, pivot_arrDict witnessRhsRat hN hp,
    pivot_arrObjDict witnessNormalsRat witnessRhsRat ![1, 2] 5 hN hp⟩

private def witnessNormalsReal : Fin 2 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![0, 1]

private def witnessRhsReal : Fin 2 → ℝ
  | 0 => 2
  | 1 => 3

/-- Concrete `Fin 2` real witness verifying `isVertex_iff_faceDim_faceOfPoint_eq_zero` positively
at `(2, 3)` and negatively off the arrangement intersection at `(0, 0)`. -/
theorem exists_isVertex_and_not_isVertex_real :
    ∃ (c : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (v w : Fin 2 → ℝ),
      IsVertex c b v ∧
        faceDim (faceOfPoint (toAffineArrangement c b) v) = 0 ∧
      ¬ IsVertex c b w ∧
        faceDim (faceOfPoint (toAffineArrangement c b) w) ≠ 0 := by
  have hN : IsCobasis witnessNormalsReal ({0, 1} : Finset (Fin 2)) :=
    isCobasis_fin2_std (by decide : (0 : Fin 2) ≠ 1) rfl rfl
  let v : Fin 2 → ℝ := ![2, 3]
  have hv_eq : v = cobasisVertex witnessNormalsReal witnessRhsReal {0, 1} :=
    eq_cobasisVertex_of_forall_dotProduct hN fun j _ ↦ by
      fin_cases j <;> simp [v, witnessNormalsReal, witnessRhsReal, dotProduct, Fin.sum_univ_two]
  have hv : IsVertex witnessNormalsReal witnessRhsReal v := isVertex_iff.mpr ⟨{0, 1}, hN, hv_eq⟩
  have hdim_v : faceDim (faceOfPoint (toAffineArrangement witnessNormalsReal witnessRhsReal) v) =
      0 :=
    (isVertex_iff_faceDim_faceOfPoint_eq_zero witnessNormalsReal witnessRhsReal v).mp hv
  have hw_not : ¬ IsVertex witnessNormalsReal witnessRhsReal 0 := by
    intro hw
    rcases isVertex_iff.mp hw with ⟨M, hM, hM0⟩
    have hM_univ : M = Finset.univ := Finset.eq_univ_of_card M (by simpa using hM.card_eq)
    have h0dot := cobasisVertex_dotProduct witnessRhsReal hM (j := 0) (by rw [hM_univ]; simp)
    rw [← hM0, dotProduct_zero] at h0dot
    simp [witnessRhsReal] at h0dot
  have hdim_w : faceDim (faceOfPoint (toAffineArrangement witnessNormalsReal witnessRhsReal) 0) ≠
      0 :=
    fun h0 ↦ hw_not
      ((isVertex_iff_faceDim_faceOfPoint_eq_zero witnessNormalsReal witnessRhsReal 0).mpr h0)
  exact ⟨witnessNormalsReal, witnessRhsReal, v, 0, hv, hdim_v, hw_not, hdim_w⟩

end Witnesses

end HyperplaneArrangement
