module

public import PaperLib.Optimization.Qubo.Posiform
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Cone of Nonnegative Quadratic Pseudo-Boolean Functions and Its Extreme Rays

Pointed polyhedral cone of quadratic multilinear forms nonnegative on $\{0, 1\}^V$, its finite
extremal generating basis, De Simone correlation-polytope duality, literal-polarity cone
automorphisms, and canonical extremal families $\mathcal{G}^2$, $\mathcal{G}^3$, and
Boros–Crama–Hammer binomial literal forms $\mathcal{G}^{|T|}$.

## Main declarations

- **Indicators and evaluation**: `binaryIndicator`, `isBinaryVec_binaryIndicator`,
  `eq_binaryIndicator_filter_of_isBinaryVec`, `exists_finset_eq_binaryIndicator_of_isBinaryVec`,
  `evalQuadFormLinearMap`, `evalQuadForm_binaryIndicator`.
- **Nonnegative cone**: `IsNonnegQuadForm`, `nonnegQuadCone`, `nonnegQuadCone_eq_dual_range`,
  `salient_nonnegQuadCone`, `fg_nonnegQuadCone`, `finite_face_nonnegQuadCone`.
- **Extreme rays and basis**: `IsExtremeNonnegQuadForm`, `isExtremeNonnegQuadForm_of_zero_locus`,
  `isExtremeNonnegQuadForm_iff_zero_locus`, `exists_extremeNonnegQuadBasis`,
  `extremeNonnegQuadBasis`, `hull_extremeNonnegQuadBasis`,
  `isExtremeNonnegQuadForm_of_mem_extremeNonnegQuadBasis`,
  `IsExtremeNonnegQuadForm.exists_pos_smul_mem_extremeNonnegQuadBasis`,
  `forall_isNonnegQuadForm_nonneg_iff_extremeBasis`, `forall_isNonnegQuadForm_nonneg_iff_isExtreme`,
  `quadPullbackLiteralEquiv`, `isExtremeNonnegQuadForm_quadPullbackLiteralEquiv_iff`.
- **Correlation duality**: `quadIncidenceVec`, `correlationPolytope`,
  `quadIncidenceVec_mem_correlationPolytope`, `isNonnegQuadForm_iff_forall_mem_correlationPolytope`.
- **Canonical families**: `quadCardDiffSq`, `evalQuadForm_quadCardDiffSq_of_isBinaryVec`,
  `isNonnegQuadForm_quadCardDiffSq`, `quadFormVar`, `quadFormComplVar`, `quadFormPairPos`,
  `quadFormPairMix`, `quadFormPairNeg`, `quadFormVar_eq_add`,
  `not_isExtremeNonnegQuadForm_quadFormVar`, `isExtremeNonnegQuadForm_quadFormVar_of_unique`,
  `isExtremeNonnegQuadForm_quadFormPairPos`, `isExtremeNonnegQuadForm_quadFormPairMix`,
  `isExtremeNonnegQuadForm_quadFormPairNeg`, `quadFormTripleSym`, `quadFormTripleAsym`,
  `isExtremeNonnegQuadForm_quadFormTripleSym`, `isExtremeNonnegQuadForm_quadFormTripleAsym`,
  `quadFormBinomial`, `evalQuadForm_quadFormBinomial_of_isBinaryVec`,
  `isNonnegQuadForm_quadFormBinomial`, `isExtremeNonnegQuadForm_quadFormBinomial`.
-/
@[expose] public section
namespace Optimization.Qubo
section IndicatorAndEval
variable {V : Type*}

/-- Binary $\{0, 1\}$-indicator vector of a finite subset $S \subseteq V$. -/
def binaryIndicator [DecidableEq V] (S : Finset V) : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
lemma binaryIndicator_def [DecidableEq V] (S : Finset V) :
    binaryIndicator S = fun v ↦ if v ∈ S then 1 else 0 := rfl
@[simp, grind =] lemma binaryIndicator_apply [DecidableEq V] (S : Finset V) (v : V) :
    binaryIndicator S v = if v ∈ S then 1 else 0 := rfl
@[simp] lemma binaryIndicator_empty [DecidableEq V] : binaryIndicator (∅ : Finset V) = 0 := by
  ext v; simp

/-- Every subset indicator vector `binaryIndicator S` is a binary vector. -/
theorem isBinaryVec_binaryIndicator [DecidableEq V] (S : Finset V) :
    PaperLib.UnitCommitment.IsBinaryVec (binaryIndicator S) :=
  (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

/-- Every binary vector on a finite vertex set `V` equals `binaryIndicator {v | x v = 1}`. -/
theorem eq_binaryIndicator_filter_of_isBinaryVec [Fintype V] [DecidableEq V]
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    x = binaryIndicator (Finset.univ.filter fun v ↦ x v = 1) := by
  ext v; rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx v with h | h <;> simp [h]

/-- Every binary vector on a finite vertex set `V` is the indicator vector of some `Finset V`. -/
theorem exists_finset_eq_binaryIndicator_of_isBinaryVec [Finite V] [DecidableEq V]
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) : ∃ S : Finset V, x =
      binaryIndicator S := by
  let _ := Fintype.ofFinite V
  exact ⟨Finset.univ.filter fun v ↦ x v = 1, eq_binaryIndicator_filter_of_isBinaryVec hx⟩

@[simp] theorem evalQuadForm_zero_left [Fintype V] (x : V → ℝ) :
    evalQuadForm (0 : QuadIndex V → ℝ) x = 0 := by simp [evalQuadForm_def]
@[simp] theorem evalQuadForm_add [Fintype V] (c₁ c₂ : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm (c₁ + c₂) x = evalQuadForm c₁ x + evalQuadForm c₂ x := by
  simp [evalQuadForm_def, add_mul, Finset.sum_add_distrib]
@[simp] theorem evalQuadForm_smul [Fintype V] (a : ℝ) (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm (a • c) x = a * evalQuadForm c x := by
  simp [evalQuadForm_def, mul_assoc, Finset.mul_sum]
@[simp] theorem evalQuadForm_neg [Fintype V] (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm (-c) x = -evalQuadForm c x := by simp [evalQuadForm_def]
@[simp] theorem evalQuadForm_sub [Fintype V] (c₁ c₂ : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm (c₁ - c₂) x = evalQuadForm c₁ x - evalQuadForm c₂ x := by
  rw [sub_eq_add_neg, evalQuadForm_add, evalQuadForm_neg, sub_eq_add_neg]

/-- Evaluation at a fixed vector `x : V → ℝ` as an `ℝ`-linear functional on `QuadIndex V → ℝ`. -/
def evalQuadFormLinearMap [Fintype V] (x : V → ℝ) : (QuadIndex V → ℝ) →ₗ[ℝ] ℝ where
  toFun c := evalQuadForm c x
  map_add' c₁ c₂ := evalQuadForm_add c₁ c₂ x
  map_smul' a c := evalQuadForm_smul a c x
lemma evalQuadFormLinearMap_def [Fintype V] (x : V → ℝ) :
    (evalQuadFormLinearMap x : (QuadIndex V → ℝ) → ℝ) = fun c ↦ evalQuadForm c x := rfl
@[simp, grind =] lemma evalQuadFormLinearMap_apply [Fintype V]
    (x : V → ℝ) (c : QuadIndex V → ℝ) : evalQuadFormLinearMap x c = evalQuadForm c x := rfl

private lemma prod_binaryIndicator_eq [DecidableEq V] (A S : Finset V) :
    ∏ v ∈ A, binaryIndicator S v = if A ⊆ S then 1 else 0 := by
  by_cases h : A ⊆ S
  · simp only [h, ↓reduceIte]; exact Finset.prod_eq_one fun v hv ↦ by simp [h hv]
  · simp only [h, ↓reduceIte]
    obtain ⟨v, hvA, hvS⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hvA (by simp [hvS])

/-- Evaluating `c` at `binaryIndicator S` sums `c Q` over all `Q` contained in `S`. -/
theorem evalQuadForm_binaryIndicator [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (S : Finset V) :
    evalQuadForm c (binaryIndicator S) =
      ∑ Q ∈ Finset.univ.filter (fun Q : QuadIndex V ↦ Q.1 ⊆ S), c Q := by
  rw [evalQuadForm_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_; rw [prod_binaryIndicator_eq]; split_ifs <;> ring

end IndicatorAndEval

section NonnegCone

variable {V : Type*}

/-- A quadratic multilinear form `c` is nonnegative on `{0, 1}^V` if `0 ≤ evalQuadForm c x` for
every binary vector `x : V → ℝ`. -/
def IsNonnegQuadForm [Fintype V] (c : QuadIndex V → ℝ) : Prop :=
  ∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → 0 ≤ evalQuadForm c x
lemma isNonnegQuadForm_def [Fintype V] (c : QuadIndex V → ℝ) :
    IsNonnegQuadForm c = (∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x →
      0 ≤ evalQuadForm c x) := rfl
@[simp, grind =] lemma isNonnegQuadForm_iff [Fintype V] (c : QuadIndex V → ℝ) :
    IsNonnegQuadForm c ↔ ∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x →
      0 ≤ evalQuadForm c x := Iff.rfl

/-- The zero quadratic form is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_zero [Fintype V] : IsNonnegQuadForm (0 : QuadIndex V → ℝ) :=
  fun _ _ ↦ by simp

/-- Nonnegative quadratic forms are closed under addition. -/
theorem IsNonnegQuadForm.add [Fintype V] {c₁ c₂ : QuadIndex V → ℝ}
    (h₁ : IsNonnegQuadForm c₁) (h₂ : IsNonnegQuadForm c₂) : IsNonnegQuadForm (c₁ + c₂) :=
  fun x hx ↦ by rw [evalQuadForm_add]; exact add_nonneg (h₁ x hx) (h₂ x hx)

/-- Nonnegative quadratic forms are closed under nonnegative scalar multiplication. -/
theorem IsNonnegQuadForm.smul [Fintype V] {a : ℝ} {c : QuadIndex V → ℝ}
    (ha : 0 ≤ a) (hc : IsNonnegQuadForm c) : IsNonnegQuadForm (a • c) :=
  fun x hx ↦ by rw [evalQuadForm_smul]; exact mul_nonneg ha (hc x hx)

/-- Characterization of `IsNonnegQuadForm` via evaluation on all `S : Finset V`. -/
theorem isNonnegQuadForm_iff_forall_finset [Fintype V] [DecidableEq V] {c : QuadIndex V → ℝ} :
    IsNonnegQuadForm c ↔ ∀ S : Finset V, 0 ≤ evalQuadForm c (binaryIndicator S) := by
  refine ⟨fun hc S ↦ hc _ (isBinaryVec_binaryIndicator S), fun h x hx ↦ ?_⟩
  obtain ⟨S, rfl⟩ := exists_finset_eq_binaryIndicator_of_isBinaryVec hx; exact h S

/-- Pointed cone of quadratic multilinear forms on `V` that are nonnegative on `{0, 1}^V`. -/
def nonnegQuadCone (V : Type*) [Fintype V] : PointedCone ℝ (QuadIndex V → ℝ) where
  carrier := {c | IsNonnegQuadForm c}
  zero_mem' := isNonnegQuadForm_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ hc := by rw [← Nonneg.coe_smul]; exact hc.smul a.2
lemma nonnegQuadCone_def (V : Type*) [Fintype V] :
    (nonnegQuadCone V : Set (QuadIndex V → ℝ)) = {c | IsNonnegQuadForm c} := rfl
@[simp, grind =] lemma mem_nonnegQuadCone_iff [Fintype V] {c : QuadIndex V → ℝ} :
    c ∈ nonnegQuadCone V ↔ IsNonnegQuadForm c := Iff.rfl

/-- Halfspace representation of `nonnegQuadCone V` as dual of indicator evaluation functionals. -/
theorem nonnegQuadCone_eq_dual_range [Fintype V] [DecidableEq V] :
    nonnegQuadCone V = PointedCone.dual LinearMap.id
      (Set.range fun S : Finset V ↦ evalQuadFormLinearMap (binaryIndicator S)) := by
  ext c; rw [mem_nonnegQuadCone_iff, isNonnegQuadForm_iff_forall_finset]; simp

/-- **Salience of `nonnegQuadCone`**: no nonzero quadratic form has both `c` and `-c` nonnegative
on `{0, 1}^V`, by Hammer–Rudeanu uniqueness. -/
theorem salient_nonnegQuadCone [Fintype V] :
    (nonnegQuadCone V : ConvexCone ℝ (QuadIndex V → ℝ)).Salient := by
  intro c hc hne hneg; rw [PointedCone.mem_toConvexCone, mem_nonnegQuadCone_iff] at hc hneg
  apply hne; rw [← evalQuadForm_eq_on_binary_iff]; intro x hx
  have h2 : evalQuadForm c x ≤ 0 := by have := hneg x hx; simpa using this
  simp [le_antisymm h2 (hc x hx)]

/-- **Polyhedrality / Finite Generation of `nonnegQuadCone`** via Minkowski–Weyl duality. -/
theorem fg_nonnegQuadCone [Fintype V] : (nonnegQuadCone V).FG := by
  classical
  rw [PointedCone.fg_iff_dualFG, nonnegQuadCone_eq_dual_range]
  exact PointedCone.DualFG.dual_of_finite LinearMap.id
    (Set.finite_range fun S : Finset V ↦ evalQuadFormLinearMap (binaryIndicator S))

/-- The face lattice of `nonnegQuadCone V` is finite. -/
theorem finite_face_nonnegQuadCone [Fintype V] : Finite (nonnegQuadCone V).Face :=
  PointedCone.FG.finite_face (fg_nonnegQuadCone (V := V))

end NonnegCone

section ExtremeRays

variable {V : Type*}

/-- `c : QuadIndex V → ℝ` spans an extreme ray of `nonnegQuadCone V` if `c ≠ 0` and `ℝ ∙₊ c` is a
face of `nonnegQuadCone V`. -/
def IsExtremeNonnegQuadForm [Fintype V] (c : QuadIndex V → ℝ) : Prop :=
  c ≠ 0 ∧ (ℝ ∙₊ c).IsFaceOf (nonnegQuadCone V)
lemma isExtremeNonnegQuadForm_def [Fintype V] (c : QuadIndex V → ℝ) :
    IsExtremeNonnegQuadForm c = (c ≠ 0 ∧ (ℝ ∙₊ c).IsFaceOf (nonnegQuadCone V)) := rfl
@[simp, grind =] lemma isExtremeNonnegQuadForm_iff [Fintype V] (c : QuadIndex V → ℝ) :
    IsExtremeNonnegQuadForm c ↔ c ≠ 0 ∧ (ℝ ∙₊ c).IsFaceOf (nonnegQuadCone V) := Iff.rfl

/-- Every extreme nonnegative quadratic form is nonzero. -/
theorem IsExtremeNonnegQuadForm.ne_zero [Fintype V] {c : QuadIndex V → ℝ}
    (h : IsExtremeNonnegQuadForm c) : c ≠ 0 := h.1

/-- Every extreme nonnegative quadratic form spans a face of `nonnegQuadCone V`. -/
theorem IsExtremeNonnegQuadForm.isFaceOf [Fintype V] {c : QuadIndex V → ℝ}
    (h : IsExtremeNonnegQuadForm c) : (ℝ ∙₊ c).IsFaceOf (nonnegQuadCone V) := h.2

/-- Every extreme nonnegative quadratic form is nonnegative on `{0, 1}^V`. -/
theorem IsExtremeNonnegQuadForm.isNonnegQuadForm [Fintype V] {c : QuadIndex V → ℝ}
    (h : IsExtremeNonnegQuadForm c) : IsNonnegQuadForm c :=
  mem_nonnegQuadCone_iff.mp (h.2.le (PointedCone.subset_hull (Set.mem_singleton c)))

private lemma hull_singleton_smul_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    (c : M) {a : ℝ} (ha : 0 < a) : (ℝ ∙₊ (a • c)) = (ℝ ∙₊ c) := by
  ext y; simp only [PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨r * a, mul_nonneg hr ha.le, by rw [← h, mul_smul]⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r * a⁻¹, mul_nonneg hr (inv_nonneg.mpr ha.le), ?_⟩⟩
  rw [← h, ← mul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

/-- Positive scalar multiples of extreme nonnegative quadratic forms remain extreme. -/
theorem IsExtremeNonnegQuadForm.smul [Fintype V] {c : QuadIndex V → ℝ}
    (h : IsExtremeNonnegQuadForm c) {a : ℝ} (ha : 0 < a) : IsExtremeNonnegQuadForm (a • c) :=
  ⟨smul_ne_zero ha.ne' h.1, by rw [hull_singleton_smul_eq c ha]; exact h.2⟩

/-- Any decomposition `c = c₁ + c₂` of an extreme nonnegative quadratic form into nonnegative
quadratic forms expresses `c₁` as a nonnegative scalar multiple of `c`. -/
theorem IsExtremeNonnegQuadForm.exists_nonneg_smul_of_add_eq [Fintype V]
    {c c₁ c₂ : QuadIndex V → ℝ} (h : IsExtremeNonnegQuadForm c)
    (h₁ : IsNonnegQuadForm c₁) (h₂ : IsNonnegQuadForm c₂) (heq : c₁ + c₂ = c) :
    ∃ t : ℝ, 0 ≤ t ∧ t • c = c₁ := by
  have hmem : c₁ + c₂ ∈ (ℝ ∙₊ c) := by
    rw [heq]; exact PointedCone.subset_hull (Set.mem_singleton c)
  exact PointedCone.mem_hull_singleton.mp (h.2.mem_of_add_mem_left h₁ h₂ hmem)

/-- **Zero-Locus Extremality Criterion (sufficiency)**: if `c` is nonzero and nonnegative on
`{0, 1}^V` and every nonnegative `d` vanishing on its binary zero locus is a multiple of `c`, then
`c` spans an extreme ray of `nonnegQuadCone V`. -/
theorem isExtremeNonnegQuadForm_of_zero_locus [Fintype V] {c : QuadIndex V → ℝ}
    (hc : IsNonnegQuadForm c) (hne : c ≠ 0)
    (hzero : ∀ d : QuadIndex V → ℝ, IsNonnegQuadForm d →
      (∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → evalQuadForm c x = 0 →
        evalQuadForm d x = 0) →
      ∃ t : ℝ, d = t • c) : IsExtremeNonnegQuadForm c := by
  refine ⟨hne, PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc)) fun {d₁ d₂} hd₁ hd₂ hsum ↦ ?_⟩
  obtain ⟨a, _, hac⟩ := PointedCone.mem_hull_singleton.mp hsum
  have hd₁_zero : ∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x →
      evalQuadForm c x = 0 → evalQuadForm d₁ x = 0 := fun x hx hcx ↦ by
    have h12 : evalQuadForm d₁ x + evalQuadForm d₂ x = 0 := by
      rw [← evalQuadForm_add, ← hac, evalQuadForm_smul, hcx, mul_zero]
    linarith [hd₁ x hx, hd₂ x hx]
  obtain ⟨t, rfl⟩ := hzero d₁ hd₁ hd₁_zero
  have ht : 0 ≤ t := by
    by_contra ht_neg; push Not at ht_neg
    have hsmul := (nonnegQuadCone V).smul_mem (inv_nonneg.mpr (neg_pos.mpr ht_neg).le) hd₁
    have hmul : (-t)⁻¹ * t = -1 := by field_simp [ht_neg.ne]
    have heq : (-t)⁻¹ • (t • c) = -c := by rw [smul_smul, hmul, neg_one_smul]
    exact salient_nonnegQuadCone c hc hne (heq ▸ hsmul)
  exact PointedCone.mem_hull_singleton.mpr ⟨t, ht, rfl⟩

/-- **Zero-Locus Extremality Characterization** on `{0, 1}^V`. -/
theorem isExtremeNonnegQuadForm_iff_zero_locus [Fintype V] {c : QuadIndex V → ℝ} :
    IsExtremeNonnegQuadForm c ↔ IsNonnegQuadForm c ∧ c ≠ 0 ∧
      ∀ d : QuadIndex V → ℝ, IsNonnegQuadForm d →
        (∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x →
          evalQuadForm c x = 0 → evalQuadForm d x = 0) → ∃ t : ℝ, d = t • c := by
  refine ⟨fun hext ↦ ⟨hext.isNonnegQuadForm, hext.ne_zero, fun d hd hzd ↦ ?_⟩,
    fun ⟨hc, hne, hz⟩ ↦ isExtremeNonnegQuadForm_of_zero_locus hc hne hz⟩
  classical
  let hc := hext.isNonnegQuadForm
  let ratio : Finset V → ℝ := fun A ↦ if evalQuadForm c (binaryIndicator A) = 0 then 1
    else evalQuadForm c (binaryIndicator A) / (evalQuadForm d (binaryIndicator A) + 1)
  have hratio_pos : ∀ A : Finset V, 0 < ratio A := fun A ↦ by
    simp only [ratio]; split_ifs with h0
    · exact zero_lt_one
    · exact div_pos (lt_of_le_of_ne (hc _ (isBinaryVec_binaryIndicator A)) (Ne.symm h0))
        (by linarith [hd _ (isBinaryVec_binaryIndicator A)])
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty ratio
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun A _ ↦ hratio_pos A
  have hsub : IsNonnegQuadForm (c - ε • d) := by
    rw [isNonnegQuadForm_iff_forall_finset]; intro A; rw [evalQuadForm_sub, evalQuadForm_smul]
    by_cases h0 : evalQuadForm c (binaryIndicator A) = 0
    · rw [h0, hzd _ (isBinaryVec_binaryIndicator A) h0, mul_zero, sub_self]
    · have hle : ε ≤ evalQuadForm c (binaryIndicator A) /
          (evalQuadForm d (binaryIndicator A) + 1) := by
        simpa [ratio, h0] using Finset.inf'_le ratio (Finset.mem_univ A)
      have hdA := hd _ (isBinaryVec_binaryIndicator A)
      have hmul := (le_div_iff₀ (by linarith)).mp hle; nlinarith
  obtain ⟨s, _, hs⟩ := hext.exists_nonneg_smul_of_add_eq (hd.smul hε_pos.le) hsub
    (add_sub_cancel (ε • d) c)
  exact ⟨ε⁻¹ * s, by rw [mul_smul, hs, inv_smul_smul₀ hε_pos.ne']⟩

/-- Every finite `V` admits a finite generating set of `nonnegQuadCone V` of extreme rays. -/
theorem exists_extremeNonnegQuadBasis [Fintype V] :
    ∃ s : Finset (QuadIndex V → ℝ),
      PointedCone.hull ℝ (s : Set (QuadIndex V → ℝ)) = nonnegQuadCone V ∧
        ∀ g ∈ s, IsExtremeNonnegQuadForm g :=
  PointedCone.FG.exists_finset_hull_eq_isFaceOf (fg_nonnegQuadCone (V := V)) salient_nonnegQuadCone

/-- Canonical finite extremal generating basis of `nonnegQuadCone V`. -/
noncomputable def extremeNonnegQuadBasis (V : Type*) [Fintype V] : Finset (QuadIndex V → ℝ) :=
  (exists_extremeNonnegQuadBasis (V := V)).choose

/-- The conic hull of `extremeNonnegQuadBasis V` equals `nonnegQuadCone V`. -/
theorem hull_extremeNonnegQuadBasis [Fintype V] :
    PointedCone.hull ℝ (extremeNonnegQuadBasis V : Set (QuadIndex V → ℝ)) = nonnegQuadCone V :=
  (exists_extremeNonnegQuadBasis (V := V)).choose_spec.1

/-- Every element of `extremeNonnegQuadBasis V` spans an extreme ray of `nonnegQuadCone V`. -/
theorem isExtremeNonnegQuadForm_of_mem_extremeNonnegQuadBasis [Fintype V]
    {g : QuadIndex V → ℝ} (hg : g ∈ extremeNonnegQuadBasis V) : IsExtremeNonnegQuadForm g :=
  (exists_extremeNonnegQuadBasis (V := V)).choose_spec.2 g hg

/-- Every extreme ray is a positive scalar multiple of some `g ∈ extremeNonnegQuadBasis V`. -/
theorem IsExtremeNonnegQuadForm.exists_pos_smul_mem_extremeNonnegQuadBasis [Fintype V]
    {c : QuadIndex V → ℝ} (hc : IsExtremeNonnegQuadForm c) :
    ∃ g ∈ extremeNonnegQuadBasis V, ∃ a : ℝ, 0 < a ∧ c = a • g := by
  have hface := hc.2.eq_hull_inter_of_eq_hull (hull_extremeNonnegQuadBasis (V := V)).symm
  have hne : ((extremeNonnegQuadBasis V : Set (QuadIndex V → ℝ)) ∩ (ℝ ∙₊ c)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc_mem : c ∈ (ℝ ∙₊ c) := PointedCone.subset_hull (Set.mem_singleton c)
    rw [hface, hemp] at hc_mem; simp [hc.1] at hc_mem
  obtain ⟨g, ⟨hgB, hgR⟩⟩ := hne
  have hg_ne : g ≠ 0 := (isExtremeNonnegQuadForm_of_mem_extremeNonnegQuadBasis hgB).ne_zero
  obtain ⟨r, hr0, hrc⟩ := PointedCone.mem_hull_singleton.mp hgR
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ hg_ne (by rw [← hrc, ← h0, zero_smul])
  exact ⟨g, hgB, r⁻¹, inv_pos.mpr hr_pos, by rw [← hrc, inv_smul_smul₀ hr_pos.ne']⟩

/-- A linear functional is nonnegative on `nonnegQuadCone V` iff nonnegative on
`extremeNonnegQuadBasis V`. -/
theorem forall_isNonnegQuadForm_nonneg_iff_extremeBasis [Fintype V]
    (L : (QuadIndex V → ℝ) →ₗ[ℝ] ℝ) :
    (∀ c, IsNonnegQuadForm c → 0 ≤ L c) ↔ ∀ g ∈ extremeNonnegQuadBasis V, 0 ≤ L g := by
  refine ⟨fun h g hg ↦
    h g (isExtremeNonnegQuadForm_of_mem_extremeNonnegQuadBasis hg).isNonnegQuadForm,
    fun h c hc ↦ ?_⟩
  have hmem : c ∈ PointedCone.hull ℝ (extremeNonnegQuadBasis V : Set (QuadIndex V → ℝ)) := by
    rwa [hull_extremeNonnegQuadBasis]
  clear hc; induction hmem using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | smul a _ _ hx => rw [← Nonneg.coe_smul, map_smul]; exact mul_nonneg a.2 hx

/-- A linear functional is nonnegative on `nonnegQuadCone V` iff nonnegative on all extreme rays. -/
theorem forall_isNonnegQuadForm_nonneg_iff_isExtreme [Fintype V] (L : (QuadIndex V → ℝ) →ₗ[ℝ] ℝ) :
    (∀ c, IsNonnegQuadForm c → 0 ≤ L c) ↔ ∀ g, IsExtremeNonnegQuadForm g → 0 ≤ L g := by
  rw [forall_isNonnegQuadForm_nonneg_iff_extremeBasis]
  exact ⟨fun h g hg ↦ by
      obtain ⟨b, hb, a, ha, rfl⟩ := hg.exists_pos_smul_mem_extremeNonnegQuadBasis
      rw [map_smul]; exact mul_nonneg ha.le (h b hb),
    fun h g hg ↦ h g (isExtremeNonnegQuadForm_of_mem_extremeNonnegQuadBasis hg)⟩

/-- Posiform term obtained by orienting each vertex of `Q : QuadIndex V` according to `σ`. -/
def quadIndexToPosiformTerm [DecidableEq V] (σ : V → Bool) (Q : QuadIndex V) : PosiformTerm V :=
  ⟨Q.1.image fun v ↦ (v, σ v), Finset.card_image_le.trans Q.2, fun p hp q hq hpq ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg σ hpq⟩

private lemma evalQuadForm_posiformToQuad_single [Fintype V] [DecidableEq V]
    (σ : V → Bool) (Q : QuadIndex V) (x : V → ℝ) :
    evalQuadForm (posiformToQuad fun y ↦ if y = quadIndexToPosiformTerm σ Q then 1 else 0) x =
      ∏ v ∈ Q.1, evalLiteral x (v, σ v) := by
  rw [evalQuadForm_posiformToQuad, evalPosiform_def,
    Finset.sum_eq_single (quadIndexToPosiformTerm σ Q)]
  · simp only [↓reduceIte, one_mul, quadIndexToPosiformTerm]
    exact Finset.prod_image fun _ _ _ _ h ↦ congrArg Prod.fst h
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pullback of a quadratic form `c` along `x_v ↦ evalLiteral x (v, σ v)`. -/
noncomputable def quadPullbackLiteral [Fintype V] (σ : V → Bool)
    (c : QuadIndex V → ℝ) : QuadIndex V → ℝ :=
  let _ := Classical.decEq V
  fun S ↦ ∑ Q : QuadIndex V,
    c Q * posiformToQuad (fun y ↦ if y = quadIndexToPosiformTerm σ Q then 1 else 0) S

private lemma evalQuadForm_quadPullbackLiteral [Fintype V]
    (σ : V → Bool) (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm (quadPullbackLiteral σ c) x =
      evalQuadForm c (fun v ↦ evalLiteral x (v, σ v)) := by
  classical
  have hraw : quadPullbackLiteral σ c = fun S ↦ ∑ Q : QuadIndex V,
      c Q * posiformToQuad (fun y ↦ if y = quadIndexToPosiformTerm σ Q then 1 else 0) S := by
    unfold quadPullbackLiteral; congr!
  rw [hraw, evalQuadForm_def, evalQuadForm_def]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  simpa [evalQuadForm_def] using evalQuadForm_posiformToQuad_single σ Q x

private lemma evalLiteral_involutive (σ : V → Bool) (x : V → ℝ) :
    (fun v ↦ evalLiteral (fun w ↦ evalLiteral x (w, σ w)) (v, σ v)) = x := by
  ext v; cases h : σ v <;> simp [h]
private lemma isBinaryVec_evalLiteral (σ : V → Bool) {x : V → ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    PaperLib.UnitCommitment.IsBinaryVec (fun v ↦ evalLiteral x (v, σ v)) :=
  (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun v ↦ by
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx v with hv | hv <;>
      cases σ v <;> simp [hv]

/-- Involutive `ℝ`-linear automorphism pulling back quadratic forms along `x_v ↦ ℓ(x; v, σ v)`. -/
noncomputable def quadPullbackLiteralEquiv [Fintype V] (σ : V → Bool) :
    (QuadIndex V → ℝ) ≃ₗ[ℝ] (QuadIndex V → ℝ) where
  toFun := quadPullbackLiteral σ
  map_add' c₁ c₂ := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x _; simp [evalQuadForm_quadPullbackLiteral]
  map_smul' a c := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x _; simp [evalQuadForm_quadPullbackLiteral]
  invFun := quadPullbackLiteral σ
  left_inv c := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x _
    simp [evalQuadForm_quadPullbackLiteral, evalLiteral_involutive]
  right_inv c := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x _
    simp [evalQuadForm_quadPullbackLiteral, evalLiteral_involutive]

@[simp, grind =] theorem evalQuadForm_quadPullbackLiteralEquiv [Fintype V]
    (σ : V → Bool) (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm (quadPullbackLiteralEquiv σ c) x =
      evalQuadForm c (fun v ↦ evalLiteral x (v, σ v)) := evalQuadForm_quadPullbackLiteral σ c x
@[simp] theorem quadPullbackLiteralEquiv_symm [Fintype V] (σ : V → Bool) :
    (quadPullbackLiteralEquiv (V := V) σ).symm = quadPullbackLiteralEquiv σ := rfl
@[simp] theorem quadPullbackLiteralEquiv_involutive [Fintype V]
    (σ : V → Bool) (c : QuadIndex V → ℝ) :
    quadPullbackLiteralEquiv σ (quadPullbackLiteralEquiv σ c) = c :=
  (quadPullbackLiteralEquiv σ).left_inv c

/-- `quadPullbackLiteralEquiv σ` preserves `IsNonnegQuadForm`. -/
theorem isNonnegQuadForm_quadPullbackLiteralEquiv_iff [Fintype V]
    (σ : V → Bool) {c : QuadIndex V → ℝ} :
    IsNonnegQuadForm (quadPullbackLiteralEquiv σ c) ↔ IsNonnegQuadForm c := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h' := h (fun v ↦ evalLiteral x (v, σ v)) (isBinaryVec_evalLiteral σ hx)
    rwa [evalQuadForm_quadPullbackLiteralEquiv, evalLiteral_involutive] at h'
  · rw [evalQuadForm_quadPullbackLiteralEquiv]; exact h _ (isBinaryVec_evalLiteral σ hx)

private lemma map_nonnegQuadCone_quadPullbackLiteralEquiv [Fintype V] (σ : V → Bool) :
    (nonnegQuadCone V).map (quadPullbackLiteralEquiv σ : (QuadIndex V → ℝ) →ₗ[ℝ] _) =
      nonnegQuadCone V := by
  ext d; simp only [PointedCone.mem_map, LinearEquiv.coe_coe, mem_nonnegQuadCone_iff]
  refine ⟨?_, fun hd ↦ ⟨quadPullbackLiteralEquiv σ d,
    (isNonnegQuadForm_quadPullbackLiteralEquiv_iff σ).mpr hd,
    quadPullbackLiteralEquiv_involutive σ d⟩⟩
  rintro ⟨c, hc, rfl⟩; exact (isNonnegQuadForm_quadPullbackLiteralEquiv_iff σ).mpr hc

private lemma map_ray_quadPullbackLiteralEquiv [Fintype V] (σ : V → Bool) (c : QuadIndex V → ℝ) :
    (ℝ ∙₊ c).map (quadPullbackLiteralEquiv σ : (QuadIndex V → ℝ) →ₗ[ℝ] _) =
      (ℝ ∙₊ quadPullbackLiteralEquiv σ c) := by
  ext d; simp only [PointedCone.mem_map, LinearEquiv.coe_coe, PointedCone.mem_hull_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, (map_smul _ r c).symm⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r • c, ⟨r, hr, rfl⟩, map_smul _ r c⟩

/-- `quadPullbackLiteralEquiv σ` preserves extreme rays of `nonnegQuadCone V`. -/
theorem isExtremeNonnegQuadForm_quadPullbackLiteralEquiv_iff [Fintype V]
    (σ : V → Bool) {c : QuadIndex V → ℝ} :
    IsExtremeNonnegQuadForm (quadPullbackLiteralEquiv σ c) ↔ IsExtremeNonnegQuadForm c := by
  have fwd : ∀ d : QuadIndex V → ℝ, IsExtremeNonnegQuadForm d →
      IsExtremeNonnegQuadForm (quadPullbackLiteralEquiv σ d) := fun d hd ↦ by
    refine ⟨(map_ne_zero_iff (quadPullbackLiteralEquiv σ)
        (quadPullbackLiteralEquiv σ).injective).mpr hd.1, ?_⟩
    have hf := hd.2.map_equiv (quadPullbackLiteralEquiv σ)
    rwa [map_ray_quadPullbackLiteralEquiv, map_nonnegQuadCone_quadPullbackLiteralEquiv] at hf
  exact ⟨fun h ↦ by simpa using fwd _ h, fwd c⟩

end ExtremeRays

section CorrelationPolytope

variable {V : Type*}

/-- Quadratic incidence vector `q^{(S)} : QuadIndex V → ℝ` assigning `1` when `Q ⊆ S` else `0`. -/
def quadIncidenceVec [DecidableEq V] (S : Finset V) : QuadIndex V → ℝ :=
  fun Q ↦ if Q.1 ⊆ S then 1 else 0
lemma quadIncidenceVec_def [DecidableEq V] (S : Finset V) :
    quadIncidenceVec S = fun Q ↦ if Q.1 ⊆ S then 1 else 0 := rfl
@[simp, grind =] lemma quadIncidenceVec_apply [DecidableEq V] (S : Finset V) (Q : QuadIndex V) :
    quadIncidenceVec S Q = if Q.1 ⊆ S then 1 else 0 := rfl

/-- The De Simone correlation polytope $\mathrm{COR}(V) \subseteq \mathbb{R}^{\mathcal{I}_V}$. -/
def correlationPolytope (V : Type*) [DecidableEq V] : Set (QuadIndex V → ℝ) :=
  convexHull ℝ (Set.range (quadIncidenceVec (V := V)))
lemma correlationPolytope_def (V : Type*) [DecidableEq V] :
    correlationPolytope V = convexHull ℝ (Set.range (quadIncidenceVec (V := V))) := rfl

/-- Every quadratic incidence vector `quadIncidenceVec S` belongs to `correlationPolytope V`. -/
theorem quadIncidenceVec_mem_correlationPolytope [DecidableEq V] (S : Finset V) :
    quadIncidenceVec S ∈ correlationPolytope V := subset_convexHull ℝ _ ⟨S, rfl⟩

/-- Pairing `c` against `quadIncidenceVec S` recovers `evalQuadForm c (binaryIndicator S)`. -/
theorem sum_mul_quadIncidenceVec_eq_evalQuadForm [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (S : Finset V) :
    ∑ Q : QuadIndex V, c Q * quadIncidenceVec S Q = evalQuadForm c (binaryIndicator S) := by
  rw [evalQuadForm_binaryIndicator, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_; simp only [quadIncidenceVec_apply]; split_ifs <;> ring

/-- **De Simone Correlation-Polytope Duality**: `c` is nonnegative on `{0, 1}^V` iff
`∑ Q, c Q * p Q ≥ 0` for every `p ∈ correlationPolytope V`. -/
theorem isNonnegQuadForm_iff_forall_mem_correlationPolytope [Fintype V] [DecidableEq V]
    {c : QuadIndex V → ℝ} :
    IsNonnegQuadForm c ↔ ∀ p ∈ correlationPolytope V, 0 ≤ ∑ Q : QuadIndex V, c Q * p Q := by
  rw [isNonnegQuadForm_iff_forall_finset]
  refine ⟨fun hc p hp ↦ ?_, fun hp S ↦ ?_⟩
  · have hsub : correlationPolytope V ⊆ {q | 0 ≤ ∑ Q : QuadIndex V, c Q * q Q} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨S, rfl⟩; change 0 ≤ ∑ Q : QuadIndex V, c Q * quadIncidenceVec S Q
        rw [sum_mul_quadIncidenceVec_eq_evalQuadForm]; exact hc S
      · intro p₁ hp₁ p₂ hp₂ a b ha hb _
        change 0 ≤ ∑ Q : QuadIndex V, c Q * (a • p₁ + b • p₂) Q
        have hexp : ∑ Q : QuadIndex V, c Q * (a • p₁ + b • p₂) Q =
            a * (∑ Q : QuadIndex V, c Q * p₁ Q) + b * (∑ Q : QuadIndex V, c Q * p₂ Q) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexp]; exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
    exact hsub hp
  · rw [← sum_mul_quadIncidenceVec_eq_evalQuadForm]
    exact hp _ (quadIncidenceVec_mem_correlationPolytope S)

end CorrelationPolytope

section DiscreteDifferences

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma evalQuadForm_binaryIndicator_insert_sub
    (d : QuadIndex V → ℝ) {A : Finset V} {u : V} (hu : u ∉ A) :
    evalQuadForm d (binaryIndicator (insert u A)) - evalQuadForm d (binaryIndicator A) =
      d (QuadIndex.single u) + ∑ v ∈ A, if h : u = v then 0 else d (QuadIndex.pair h) := by
  let S₁ := Finset.univ.filter fun Q : QuadIndex V ↦ Q.1 ⊆ A
  let S₂ := Finset.univ.filter fun Q : QuadIndex V ↦ Q.1 ⊆ insert u A
  have hsub : S₁ ⊆ S₂ := fun Q hQ ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    exact hQ.trans (Finset.subset_insert u A)
  rw [evalQuadForm_binaryIndicator, evalQuadForm_binaryIndicator]
  have hsdiff : ∑ Q ∈ S₂, d Q - ∑ Q ∈ S₁, d Q = ∑ Q ∈ S₂ \ S₁, d Q := by
    linarith [Finset.sum_sdiff hsub (f := d)]
  rw [hsdiff]
  let D₁ := (S₂ \ S₁).filter fun Q ↦ Q.1.card = 1
  let D₂ := (S₂ \ S₁).filter fun Q ↦ Q.1.card = 2
  have hmem_sdiff : ∀ Q : QuadIndex V, Q ∈ S₂ \ S₁ ↔ Q.1 ⊆ insert u A ∧ u ∈ Q.1 := fun Q ↦ by
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, huQ⟩ ↦ ⟨h1, fun hsubA ↦ hu (hsubA huQ)⟩⟩
    by_contra huQ
    exact h2 fun x hx ↦ (Finset.mem_insert.mp (h1 hx)).resolve_left fun hxu ↦ huQ (hxu ▸ hx)
  have hunion : S₂ \ S₁ = D₁ ∪ D₂ := by
    ext Q; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hQ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hpos : 0 < Q.1.card := Finset.card_pos.mpr ⟨u, ((hmem_sdiff Q).mp hQ).2⟩
    have hle : Q.1.card ≤ 2 := Q.2
    exact (by omega : Q.1.card = 1 ∨ Q.1.card = 2).imp (fun h1 ↦ ⟨hQ, h1⟩) (fun h2 ↦ ⟨hQ, h2⟩)
  rw [hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  have hD₁ : (S₂ \ S₁).filter (fun Q ↦ Q.1.card = 1) = {QuadIndex.single u} := by
    ext Q; simp only [Finset.mem_filter, hmem_sdiff, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, huQ⟩, hc1⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    exact Subtype.ext (hw.trans (Finset.mem_singleton.mp (hw ▸ huQ) ▸ rfl))
  rw [hD₁, Finset.sum_singleton]; congr 1
  have hsumA : (∑ v ∈ A, if h : u = v then 0 else d (QuadIndex.pair h)) =
      ∑ v ∈ A.attach, d (QuadIndex.pair (fun h : u = v.1 ↦ hu (h ▸ v.2))) := by
    rw [← Finset.sum_attach A]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [show u ≠ v.1 from fun h ↦ hu (h ▸ v.2)]
  rw [hsumA]
  refine (Finset.sum_bij (fun (v : {x // x ∈ A}) _ ↦
      QuadIndex.pair (fun h : u = v.1 ↦ hu (h ▸ v.2)))
    (fun v _ ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_) (fun Q hQ ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [Finset.mem_filter, hmem_sdiff]
    have hne : u ≠ v.1 := fun h ↦ hu (h ▸ v.2)
    refine ⟨⟨fun x hx ↦ ?_, by simp⟩, by simp [Finset.card_pair hne]⟩
    simp only [QuadIndex.val_pair, Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim (fun hxu ↦ hxu ▸ Finset.mem_insert_self u A)
      (fun hxv ↦ hxv ▸ Finset.mem_insert_of_mem v.2)
  · have hne₁ : u ≠ v₁.1 := fun h ↦ hu (h ▸ v₁.2)
    have hval : ({u, v₁.1} : Finset V) = {u, v₂.1} := congrArg Subtype.val heq
    have hv₁ : v₁.1 ∈ ({u, v₂.1} : Finset V) :=
      hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁
    exact Subtype.ext (hv₁.resolve_left hne₁.symm)
  · simp only [Finset.mem_filter, hmem_sdiff] at hQ
    rcases hQ with ⟨⟨hsubQ, huQ⟩, hc2⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem huQ, hc2])
    have hwm : w ∈ Q.1.erase u := hw ▸ Finset.mem_singleton_self w
    have hwA : w ∈ A := (Finset.mem_insert.mp
      (hsubQ (Finset.mem_erase.mp hwm).2)).resolve_left (Finset.mem_erase.mp hwm).1
    refine ⟨⟨w, hwA⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    calc ({u, w} : Finset V) = insert u (Q.1.erase u) := by rw [hw]
      _ = Q.1 := Finset.insert_erase huQ

private lemma evalQuadForm_binaryIndicator_second_diff (d : QuadIndex V → ℝ) {A : Finset V}
    {u w : V} (hu : u ∉ A) (hw : w ∉ A) (huw : u ≠ w) :
    (evalQuadForm d (binaryIndicator (insert u (insert w A))) -
        evalQuadForm d (binaryIndicator (insert w A))) -
      (evalQuadForm d (binaryIndicator (insert u A)) -
        evalQuadForm d (binaryIndicator A)) = d (QuadIndex.pair huw) := by
  have hu' : u ∉ insert w A := by simp [huw, hu]
  rw [evalQuadForm_binaryIndicator_insert_sub d hu',
    evalQuadForm_binaryIndicator_insert_sub d hu, Finset.sum_insert hw]
  simp only [huw, ↓reduceDIte]; linarith

end DiscreteDifferences

section CanonicalFamilies

variable {V : Type*}

private lemma sum_subset_sq_of_isBinaryVec [Fintype V] [DecidableEq V] (T : Finset V) (s : V → ℝ)
    (hs : ∀ v ∈ T, s v ^ 2 = 1) {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    (∑ v ∈ T, s v * x v) ^ 2 = (∑ v ∈ T, x v) +
      2 * ∑ S : {S : Finset V // S.card = 2},
        (if S.1 ⊆ T then ∏ v ∈ S.1, s v else 0) * ∏ v ∈ S.1, x v := by
  have hexp : (∑ v ∈ T, s v * x v) ^ 2 = ∑ u ∈ T, ∑ v ∈ T, (s u * x u) * (s v * x v) := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hsplit : ∑ u ∈ T, ∑ v ∈ T, (s u * x u) * (s v * x v) = (∑ u ∈ T, x u) +
      ∑ u : V, ∑ v : V,
        if u = v then 0 else if u ∈ T ∧ v ∈ T then s u * s v * (x u * x v) else 0 := by
    have huniv : ∑ u ∈ T, ∑ v ∈ T, (s u * x u) * (s v * x v) =
        ∑ u : V, ∑ v : V, if u ∈ T ∧ v ∈ T then (s u * x u) * (s v * x v) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · exact Finset.sum_congr rfl fun v hv ↦ by simp [hu, hv]
        · intro v _ hv; simp [hv]
      · intro u _ hu; simp [hu]
    have hdiag : ∑ u ∈ T, x u =
        ∑ u : V, ∑ v : V, if u = v then (if u ∈ T then x u else 0) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
      · intro u _ hu; simp [hu]
    rw [huniv, hdiag, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; by_cases hu : u ∈ T
      · simp only [hu, and_self, ↓reduceIte, add_zero]
        calc (s u * x u) * (s u * x u) = s u ^ 2 * x u ^ 2 := by ring
          _ = 1 * x u := by rw [hs u hu, hx.sq_eq u]
          _ = x u := one_mul _
      · simp [hu]
    · simp only [huv, ↓reduceIte, zero_add]; split_ifs <;> ring
  rw [hexp, hsplit]; congr 1
  let f : V × V → ℝ := fun p ↦
    if p.1 = p.2 then 0 else if p.1 ∈ T ∧ p.2 ∈ T then s p.1 * s p.2 * (x p.1 * x p.2) else 0
  have hprod : (∑ u : V, ∑ v : V,
      if u = v then 0 else if u ∈ T ∧ v ∈ T then s u * s v * (x u * x v) else 0) =
      ∑ p : V × V, f p := (Fintype.sum_prod_type' _).symm
  have hfiber : ∑ p : V × V, f p = ∑ S : {S : Finset V // S.card = 2},
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = S.1),
        f p := by
    symm; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 = p.2; · simp [f, hp]
    rw [Finset.sum_eq_single ⟨{p.1, p.2}, Finset.card_pair hp⟩]
    · simp [hp]
    · intro S _ hne; simp [show ({p.1, p.2} : Finset V) ≠ S.1 from fun h ↦ hne (Subtype.ext h.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hprod, hfiber, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2
  have hset : Finset.univ.filter
      (fun p : V × V ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = S.1) = {(u, v), (v, u)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, hS]
    refine ⟨fun ⟨hab, heq⟩ ↦ ?_, ?_⟩
    · have ha : a ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({u, v} : Finset V) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨huv, rfl⟩
      · exact ⟨huv.symm, Finset.pair_comm _ _⟩
  rw [hset, Finset.sum_pair (fun h ↦ huv (congrArg Prod.fst h))]
  have hsubT : S.1 ⊆ T ↔ u ∈ T ∧ v ∈ T := by
    rw [hS, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  simp only [f, huv, huv.symm, ↓reduceIte]
  rw [if_congr hsubT rfl rfl, hS, Finset.prod_pair huv, Finset.prod_pair huv]
  by_cases huvT : u ∈ T ∧ v ∈ T
  · simp only [huvT, and_self, ↓reduceIte]; ring
  · simp [huvT, show ¬ (v ∈ T ∧ u ∈ T) from fun h ↦ huvT ⟨h.2, h.1⟩]

/-- Quadratic form `k^2 - (2k - 1) ∑_i x_i + 2 ∑_{i ≠ j} x_i x_j` equal to `(k - ∑_i x_i)^2` on
`{0, 1}^V`. -/
def quadCardDiffSq (k : ℝ) : QuadIndex V → ℝ := fun Q ↦
  if Q.1.card = 0 then k ^ 2 else if Q.1.card = 1 then -(2 * k - 1) else 2
lemma quadCardDiffSq_def (k : ℝ) : quadCardDiffSq (V := V) k = fun Q ↦
    if Q.1.card = 0 then k ^ 2 else if Q.1.card = 1 then -(2 * k - 1) else 2 := rfl
@[simp, grind =] lemma quadCardDiffSq_empty (k : ℝ) :
    quadCardDiffSq (V := V) k QuadIndex.empty = k ^ 2 := by simp [quadCardDiffSq]
@[simp, grind =] lemma quadCardDiffSq_single (k : ℝ) (i : V) :
    quadCardDiffSq k (QuadIndex.single i) = -(2 * k - 1) := by simp [quadCardDiffSq]
@[simp, grind =] lemma quadCardDiffSq_pair [DecidableEq V] (k : ℝ) {i j : V} (hij : i ≠ j) :
    quadCardDiffSq k (QuadIndex.pair hij) = 2 := by simp [quadCardDiffSq, Finset.card_pair hij]

/-- On every binary vector `x`, `evalQuadForm (quadCardDiffSq k) x` equals `(k - ∑ i, x i)^2`. -/
theorem evalQuadForm_quadCardDiffSq_of_isBinaryVec [Fintype V] (k : ℝ)
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    evalQuadForm (quadCardDiffSq k) x = (k - ∑ i : V, x i) ^ 2 := by
  classical
  rw [evalQuadForm_eq_split, quadCardDiffSq_empty]
  have h1 : (∑ v : V, quadCardDiffSq k (QuadIndex.single v) * x v) =
      -(2 * k - 1) * ∑ v : V, x v := by simp [Finset.mul_sum]
  have h2 : (∑ S : {S : Finset V // S.card = 2},
      quadCardDiffSq k ⟨S.1, S.2.le⟩ * ∏ v ∈ S.1, x v) =
      2 * ∑ S : {S : Finset V // S.card = 2}, ∏ v ∈ S.1, x v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by simp [quadCardDiffSq, S.2]
  have hsq : (∑ v : V, x v) ^ 2 =
      (∑ v : V, x v) + 2 * ∑ S : {S : Finset V // S.card = 2}, ∏ v ∈ S.1, x v := by
    simpa using sum_subset_sq_of_isBinaryVec Finset.univ (fun _ ↦ 1) (by simp) hx
  rw [h1, h2]
  linarith [show (k - ∑ i : V, x i) ^ 2 = k ^ 2 - 2 * k * (∑ i : V, x i) + (∑ i : V, x i) ^ 2
    by ring]

/-- `quadCardDiffSq k` is nonnegative on `{0, 1}^V` for every real scalar `k`. -/
theorem isNonnegQuadForm_quadCardDiffSq [Fintype V] (k : ℝ) :
    IsNonnegQuadForm (V := V) (quadCardDiffSq k) := fun _ hx ↦ by
  rw [evalQuadForm_quadCardDiffSq_of_isBinaryVec k hx]; positivity

private def quadFormOne [DecidableEq V] : QuadIndex V → ℝ :=
  fun Q ↦ if Q = QuadIndex.empty then 1 else 0
private lemma evalQuadForm_quadFormOne [Fintype V] [DecidableEq V] (x : V → ℝ) :
    evalQuadForm (quadFormOne (V := V)) x = 1 := by
  rw [evalQuadForm_def, Finset.sum_eq_single QuadIndex.empty]
  · simp [quadFormOne]
  · intro Q _ hQ; simp [quadFormOne, hQ]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma pair_eq_pair_iff [DecidableEq V] {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    QuadIndex.pair hab = QuadIndex.pair hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hval : ({a, b} : Finset V) = {c, d} := congrArg Subtype.val h
    have ha : a ∈ ({c, d} : Finset V) := hval ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset V) :=
      hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with hac | had <;> rcases hb with hbc | hbd
    · exact absurd (hac.trans hbc.symm) hab
    · exact Or.inl ⟨hac, hbd⟩
    · exact Or.inr ⟨had, hbc⟩
    · exact absurd (had.trans hbd.symm) hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact QuadIndex.pair_comm hab

/-- Unary quadratic form `x_i` supported on `{i}`. -/
def quadFormVar [DecidableEq V] (i : V) : QuadIndex V → ℝ :=
  fun Q ↦ if Q = QuadIndex.single i then 1 else 0
lemma quadFormVar_def [DecidableEq V] (i : V) :
    quadFormVar i = fun Q ↦ if Q = QuadIndex.single i then 1 else 0 := rfl
@[simp, grind =] lemma quadFormVar_apply [DecidableEq V] (i : V) (Q : QuadIndex V) :
    quadFormVar i Q = if Q = QuadIndex.single i then 1 else 0 := rfl
@[simp] theorem evalQuadForm_quadFormVar [Fintype V] [DecidableEq V] (i : V) (x : V → ℝ) :
    evalQuadForm (quadFormVar i) x = x i := by
  rw [evalQuadForm_def, Finset.sum_eq_single (QuadIndex.single i)]; · simp
  · intro Q _ hQ; simp [hQ]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `quadFormVar i` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormVar [Fintype V] [DecidableEq V] (i : V) :
    IsNonnegQuadForm (quadFormVar i) := fun x hx ↦ by
  rw [evalQuadForm_quadFormVar]; exact hx.nonneg i

/-- Unary complemented quadratic form `1 - x_i`. -/
def quadFormComplVar [DecidableEq V] (i : V) : QuadIndex V → ℝ :=
  fun Q ↦ if Q = QuadIndex.empty then 1 else if Q = QuadIndex.single i then -1 else 0
lemma quadFormComplVar_def [DecidableEq V] (i : V) : quadFormComplVar i =
    fun Q ↦ if Q = QuadIndex.empty then 1 else if Q = QuadIndex.single i then -1 else 0 := rfl
@[simp, grind =] lemma quadFormComplVar_apply [DecidableEq V] (i : V) (Q : QuadIndex V) :
    quadFormComplVar i Q =
      if Q = QuadIndex.empty then 1 else if Q = QuadIndex.single i then -1 else 0 := rfl
@[simp] theorem evalQuadForm_quadFormComplVar [Fintype V] [DecidableEq V] (i : V) (x : V → ℝ) :
    evalQuadForm (quadFormComplVar i) x = 1 - x i := by
  have heq : quadFormComplVar i = quadFormOne - quadFormVar i := by
    ext Q; simp only [quadFormComplVar_apply, Pi.sub_apply, quadFormOne, quadFormVar_apply]
    by_cases h0 : Q = QuadIndex.empty; · subst h0; simp [(QuadIndex.single_ne_empty i).symm]
    by_cases h1 : Q = QuadIndex.single i <;> simp [h0, h1]
  rw [heq, evalQuadForm_sub, evalQuadForm_quadFormOne, evalQuadForm_quadFormVar]

/-- `quadFormComplVar i` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormComplVar [Fintype V] [DecidableEq V] (i : V) :
    IsNonnegQuadForm (quadFormComplVar i) := fun x hx ↦ by
  rw [evalQuadForm_quadFormComplVar]; linarith [hx.le_one i]

/-- Positive pairwise $\mathcal{G}^2$ quadratic form `x_i x_j` for distinct `i ≠ j`. -/
def quadFormPairPos [DecidableEq V] {i j : V} (hij : i ≠ j) : QuadIndex V → ℝ :=
  fun Q ↦ if Q = QuadIndex.pair hij then 1 else 0
lemma quadFormPairPos_def [DecidableEq V] {i j : V} (hij : i ≠ j) :
    quadFormPairPos hij = fun Q ↦ if Q = QuadIndex.pair hij then 1 else 0 := rfl
@[simp, grind =] lemma quadFormPairPos_apply [DecidableEq V] {i j : V} (hij : i ≠ j)
    (Q : QuadIndex V) : quadFormPairPos hij Q = if Q = QuadIndex.pair hij then 1 else 0 := rfl
@[simp] theorem evalQuadForm_quadFormPairPos [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (x : V → ℝ) : evalQuadForm (quadFormPairPos hij) x = x i * x j := by
  rw [evalQuadForm_def, Finset.sum_eq_single (QuadIndex.pair hij)]; · simp [Finset.prod_pair hij]
  · intro Q _ hQ; simp [hQ]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `quadFormPairPos hij` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormPairPos [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) :
    IsNonnegQuadForm (quadFormPairPos hij) := fun x hx ↦ by
  rw [evalQuadForm_quadFormPairPos]; exact mul_nonneg (hx.nonneg i) (hx.nonneg j)

/-- Mixed pairwise $\mathcal{G}^2$ quadratic form `x_i (1 - x_j) = x_i - x_i x_j` for `i ≠ j`. -/
def quadFormPairMix [DecidableEq V] {i j : V} (hij : i ≠ j) : QuadIndex V → ℝ :=
  fun Q ↦ if Q = QuadIndex.single i then 1 else if Q = QuadIndex.pair hij then -1 else 0
lemma quadFormPairMix_def [DecidableEq V] {i j : V} (hij : i ≠ j) : quadFormPairMix hij =
    fun Q ↦ if Q = QuadIndex.single i then 1 else if Q = QuadIndex.pair hij then -1 else 0 := rfl
@[simp, grind =] lemma quadFormPairMix_apply [DecidableEq V] {i j : V} (hij : i ≠ j)
    (Q : QuadIndex V) : quadFormPairMix hij Q =
      if Q = QuadIndex.single i then 1 else if Q = QuadIndex.pair hij then -1 else 0 := rfl
@[simp] theorem evalQuadForm_quadFormPairMix [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (x : V → ℝ) : evalQuadForm (quadFormPairMix hij) x = x i * (1 - x j) := by
  have heq : quadFormPairMix hij = quadFormVar i - quadFormPairPos hij := by
    ext Q; simp only [quadFormPairMix_apply, Pi.sub_apply, quadFormVar_apply, quadFormPairPos_apply]
    by_cases h1 : Q = QuadIndex.single i; · subst h1; simp [QuadIndex.single_ne_pair]
    by_cases h2 : Q = QuadIndex.pair hij; · subst h2; simp [(QuadIndex.single_ne_pair i hij).symm]
    simp [h1, h2]
  rw [heq, evalQuadForm_sub, evalQuadForm_quadFormVar, evalQuadForm_quadFormPairPos]; ring

/-- `quadFormPairMix hij` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormPairMix [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) :
    IsNonnegQuadForm (quadFormPairMix hij) := fun x hx ↦ by
  rw [evalQuadForm_quadFormPairMix]; exact mul_nonneg (hx.nonneg i) (sub_nonneg.mpr (hx.le_one j))

/-- Complemented pairwise $\mathcal{G}^2$ form `(1 - x_i)(1 - x_j) = 1 - x_i - x_j + x_i x_j`. -/
def quadFormPairNeg [DecidableEq V] {i j : V} (hij : i ≠ j) : QuadIndex V → ℝ := fun Q ↦
  if Q = QuadIndex.empty then 1
  else if Q = QuadIndex.single i ∨ Q = QuadIndex.single j then -1
  else if Q = QuadIndex.pair hij then 1 else 0
lemma quadFormPairNeg_def [DecidableEq V] {i j : V} (hij : i ≠ j) :
    quadFormPairNeg hij = fun Q ↦ if Q = QuadIndex.empty then 1
      else if Q = QuadIndex.single i ∨ Q = QuadIndex.single j then -1
      else if Q = QuadIndex.pair hij then 1 else 0 := rfl
@[simp, grind =] lemma quadFormPairNeg_apply [DecidableEq V] {i j : V} (hij : i ≠ j)
    (Q : QuadIndex V) : quadFormPairNeg hij Q = if Q = QuadIndex.empty then 1
      else if Q = QuadIndex.single i ∨ Q = QuadIndex.single j then -1
      else if Q = QuadIndex.pair hij then 1 else 0 := rfl
@[simp] theorem evalQuadForm_quadFormPairNeg [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (x : V → ℝ) : evalQuadForm (quadFormPairNeg hij) x = (1 - x i) * (1 - x j) := by
  have heq : quadFormPairNeg hij = quadFormComplVar i - quadFormVar j + quadFormPairPos hij := by
    ext Q; simp only [quadFormPairNeg_apply, Pi.add_apply, Pi.sub_apply, quadFormComplVar_apply,
      quadFormVar_apply, quadFormPairPos_apply]
    by_cases h0 : Q = QuadIndex.empty
    · subst h0; simp [(QuadIndex.single_ne_empty _).symm, (QuadIndex.pair_ne_empty _).symm]
    by_cases h1 : Q = QuadIndex.single i
    · subst h1; simp [QuadIndex.single_ne_empty, QuadIndex.single_ne_pair,
        QuadIndex.single_injective.eq_iff, hij]
    by_cases h2 : Q = QuadIndex.single j
    · subst h2; simp [QuadIndex.single_ne_empty, QuadIndex.single_ne_pair,
        QuadIndex.single_injective.eq_iff, hij.symm]
    by_cases h3 : Q = QuadIndex.pair hij
    · subst h3; simp [QuadIndex.pair_ne_empty, (QuadIndex.single_ne_pair _ _).symm]
    simp [h0, h1, h2, h3]
  rw [heq, evalQuadForm_add, evalQuadForm_sub, evalQuadForm_quadFormComplVar,
    evalQuadForm_quadFormVar, evalQuadForm_quadFormPairPos]; ring

/-- `quadFormPairNeg hij` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormPairNeg [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) :
    IsNonnegQuadForm (quadFormPairNeg hij) := fun x hx ↦ by
  rw [evalQuadForm_quadFormPairNeg]
  exact mul_nonneg (sub_nonneg.mpr (hx.le_one i)) (sub_nonneg.mpr (hx.le_one j))

/-- Reducibility decomposition `x_i = x_i x_j + x_i (1 - x_j)` for any `j ≠ i`. -/
theorem quadFormVar_eq_add [DecidableEq V] {i j : V} (hij : i ≠ j) :
    quadFormVar i = quadFormPairPos hij + quadFormPairMix hij := by
  ext Q; simp only [quadFormVar_apply, Pi.add_apply, quadFormPairPos_apply, quadFormPairMix_apply]
  by_cases h1 : Q = QuadIndex.single i; · subst h1; simp [QuadIndex.single_ne_pair]
  by_cases h2 : Q = QuadIndex.pair hij; · subst h2; simp [(QuadIndex.single_ne_pair i hij).symm]
  simp [h1, h2]

/-- Over a nontrivial vertex set, `quadFormVar i` is NOT an extreme ray of `nonnegQuadCone V`. -/
theorem not_isExtremeNonnegQuadForm_quadFormVar [Fintype V] [DecidableEq V] [Nontrivial V]
    (i : V) : ¬ IsExtremeNonnegQuadForm (quadFormVar i) := by
  obtain ⟨j, hj⟩ := exists_ne i; have hij : i ≠ j := hj.symm; intro hext
  obtain ⟨t, _, htc⟩ := hext.exists_nonneg_smul_of_add_eq
    (isNonnegQuadForm_quadFormPairPos hij) (isNonnegQuadForm_quadFormPairMix hij)
    (quadFormVar_eq_add hij).symm
  have hpair := congrFun htc (QuadIndex.pair hij)
  simp [(QuadIndex.single_ne_pair i hij).symm] at hpair

/-- Over a singleton vertex set, `quadFormVar i` spans an extreme ray of `nonnegQuadCone V`. -/
theorem isExtremeNonnegQuadForm_quadFormVar_of_unique [Fintype V] [DecidableEq V] [Unique V]
    (i : V) : IsExtremeNonnegQuadForm (quadFormVar i) := by
  have hne : quadFormVar i ≠ 0 := fun h ↦ by have := congrFun h (QuadIndex.single i); simp at this
  refine isExtremeNonnegQuadForm_of_zero_locus (isNonnegQuadForm_quadFormVar i) hne
    fun d _ hd0 ↦ ⟨d (QuadIndex.single i), ?_⟩
  have hempty : d QuadIndex.empty = 0 := by
    simpa [evalQuadForm_zero] using hd0 0 PaperLib.UnitCommitment.isBinaryVec_zero (by simp)
  ext Q; rcases QuadIndex.eq_empty_or_single_or_pair Q with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · simp [hempty, (QuadIndex.single_ne_empty i).symm]
  · obtain rfl : v = i := Subsingleton.elim v i; simp
  · exact absurd (Subsingleton.elim u v) huv

/-- **Extremality of `quadFormPairPos` ($\mathcal{G}^2$)**: `x_i x_j` spans an extreme ray. -/
theorem isExtremeNonnegQuadForm_quadFormPairPos [Fintype V] [DecidableEq V] {i j : V}
    (hij : i ≠ j) : IsExtremeNonnegQuadForm (quadFormPairPos hij) := by
  have hne : quadFormPairPos hij ≠ 0 := fun h ↦ by
    have := congrFun h (QuadIndex.pair hij); simp at this
  refine isExtremeNonnegQuadForm_of_zero_locus (isNonnegQuadForm_quadFormPairPos hij) hne
    fun d _ hd0 ↦ ⟨d (QuadIndex.pair hij), ?_⟩
  have hvan : ∀ A : Finset V, (i ∉ A ∨ j ∉ A) → evalQuadForm d (binaryIndicator A) = 0 :=
    fun A hA ↦ hd0 (binaryIndicator A) (isBinaryVec_binaryIndicator A) (by
      rw [evalQuadForm_quadFormPairPos]; rcases hA with h | h <;> simp [h])
  have hempty : d QuadIndex.empty = 0 := by
    simpa [evalQuadForm_zero] using hvan ∅ (Or.inl (Finset.notMem_empty i))
  have hF0 : evalQuadForm d (binaryIndicator ∅) = 0 := by simp [hempty, evalQuadForm_zero]
  have hsingle : ∀ v : V, evalQuadForm d (binaryIndicator {v}) = 0 ∧
      d (QuadIndex.single v) = 0 := fun v ↦ by
    have hv := hvan {v} (if hiv : i = v then Or.inr (by subst hiv; simp [hij.symm])
      else Or.inl (by simp [hiv]))
    have h := evalQuadForm_binaryIndicator_insert_sub d (Finset.notMem_empty v)
    simp only [Finset.insert_empty, Finset.sum_empty, add_zero, hF0, hv] at h
    exact ⟨hv, by linarith⟩
  ext Q; rcases QuadIndex.eq_empty_or_single_or_pair Q with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · simp [hempty, (QuadIndex.pair_ne_empty hij).symm]
  · simp [(hsingle v).2, QuadIndex.single_ne_pair]
  · by_cases heq : QuadIndex.pair huv = QuadIndex.pair hij; · rw [heq]; simp
    have hnot : i ∉ ({u, v} : Finset V) ∨ j ∉ ({u, v} : Finset V) := by
      by_contra hboth; push Not at hboth
      have hsub := Finset.insert_subset_iff.mpr ⟨hboth.1, Finset.singleton_subset_iff.mpr hboth.2⟩
      exact heq (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair huv, Finset.card_pair hij])).symm)
    have hdiff := evalQuadForm_binaryIndicator_second_diff d
      (Finset.notMem_empty u) (Finset.notMem_empty v) huv
    simp only [Finset.insert_empty, hvan {u, v} hnot, (hsingle u).1, (hsingle v).1, hF0] at hdiff
    simp [heq, show d (QuadIndex.pair huv) = 0 by linarith]

/-- **Extremality of `quadFormPairMix` ($\mathcal{G}^2$)**: `x_i (1 - x_j)` is extreme. -/
theorem isExtremeNonnegQuadForm_quadFormPairMix [Fintype V] [DecidableEq V] {i j : V}
    (hij : i ≠ j) : IsExtremeNonnegQuadForm (quadFormPairMix hij) := by
  have heq : quadFormPairMix hij =
      quadPullbackLiteralEquiv (fun v ↦ decide (v ≠ j)) (quadFormPairPos hij) := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x _; simp [hij]
  rw [heq, isExtremeNonnegQuadForm_quadPullbackLiteralEquiv_iff]
  exact isExtremeNonnegQuadForm_quadFormPairPos hij

/-- **Extremality of `quadFormPairNeg` ($\mathcal{G}^2$)**: `(1 - x_i)(1 - x_j)` is extreme. -/
theorem isExtremeNonnegQuadForm_quadFormPairNeg [Fintype V] [DecidableEq V] {i j : V}
    (hij : i ≠ j) : IsExtremeNonnegQuadForm (quadFormPairNeg hij) := by
  have heq : quadFormPairNeg hij =
      quadPullbackLiteralEquiv (fun _ ↦ false) (quadFormPairPos hij) := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x _; simp
  rw [heq, isExtremeNonnegQuadForm_quadPullbackLiteralEquiv_iff]
  exact isExtremeNonnegQuadForm_quadFormPairPos hij

/-- **Boros–Crama–Hammer Binomial Literal Quadratic Form ($\mathcal{G}^{|T|}$)**. -/
noncomputable def quadFormBinomial [DecidableEq V] (T : Finset V) (σ : V → Bool) (γ : ℤ) :
    QuadIndex V → ℝ :=
  let γ' : ℝ := (γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ)
  fun Q ↦ if Q.1 ⊆ T then if Q.1.card = 0 then γ' * (γ' + 1) / 2
    else if Q.1.card = 1 then ∏ v ∈ Q.1, (if σ v then -γ' else γ' + 1)
    else ∏ v ∈ Q.1, (if σ v then 1 else -1) else 0
lemma quadFormBinomial_def [DecidableEq V] (T : Finset V) (σ : V → Bool) (γ : ℤ) :
    quadFormBinomial T σ γ = let γ' : ℝ := (γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ)
      fun Q ↦ if Q.1 ⊆ T then if Q.1.card = 0 then γ' * (γ' + 1) / 2
        else if Q.1.card = 1 then ∏ v ∈ Q.1, (if σ v then -γ' else γ' + 1)
        else ∏ v ∈ Q.1, (if σ v then 1 else -1) else 0 := rfl
@[simp, grind =] lemma quadFormBinomial_empty [DecidableEq V]
    (T : Finset V) (σ : V → Bool) (γ : ℤ) : quadFormBinomial T σ γ QuadIndex.empty =
      ((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ)) *
        ((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ) + 1) / 2 := by simp [quadFormBinomial]
@[simp, grind =] lemma quadFormBinomial_single [DecidableEq V]
    (T : Finset V) (σ : V → Bool) (γ : ℤ) (i : V) : quadFormBinomial T σ γ (QuadIndex.single i) =
      if i ∈ T then if σ i then -((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ))
        else (γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ) + 1 else 0 := by
  simp [quadFormBinomial]
@[simp, grind =] lemma quadFormBinomial_pair [DecidableEq V]
    (T : Finset V) (σ : V → Bool) (γ : ℤ) {i j : V} (hij : i ≠ j) :
    quadFormBinomial T σ γ (QuadIndex.pair hij) =
      if i ∈ T ∧ j ∈ T then (if σ i then 1 else -1) * (if σ j then 1 else -1) else 0 := by
  have hsub : ({i, j} : Finset V) ⊆ T ↔ i ∈ T ∧ j ∈ T := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  simp [quadFormBinomial, Finset.card_pair hij, hsub, Finset.prod_pair hij]

/-- Exact evaluation of `quadFormBinomial T σ γ` on any binary vector `x ∈ {0, 1}^V`. -/
theorem evalQuadForm_quadFormBinomial_of_isBinaryVec [Fintype V] [DecidableEq V]
    (T : Finset V) (σ : V → Bool) (γ : ℤ) {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    evalQuadForm (quadFormBinomial T σ γ) x =
      ((∑ i ∈ T, evalLiteral x (i, σ i)) - (γ : ℝ)) *
        ((∑ i ∈ T, evalLiteral x (i, σ i)) - (γ : ℝ) - 1) / 2 := by
  let negCount : ℝ := ((T.filter fun v ↦ σ v = false).card : ℝ)
  let γ' : ℝ := (γ : ℝ) - negCount
  let s : V → ℝ := fun v ↦ if σ v then 1 else -1
  have hs_sq : ∀ v ∈ T, s v ^ 2 = 1 := fun v _ ↦ by simp only [s]; split_ifs <;> norm_num
  have hsum_lit : ∑ i ∈ T, evalLiteral x (i, σ i) = negCount + ∑ i ∈ T, s i * x i := by
    have h1 : negCount = ∑ i ∈ T, if σ i = false then (1 : ℝ) else 0 := by simp [negCount]
    rw [h1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : σ i
    · simp only [s, h, evalLiteral_false, ↓reduceIte, Bool.false_eq_true]; ring
    · simp only [s, h, evalLiteral_true, ↓reduceIte, Bool.true_eq_false]; ring
  have hsub_eq : (∑ i ∈ T, evalLiteral x (i, σ i)) - (γ : ℝ) = (∑ i ∈ T, s i * x i) - γ' := by
    rw [hsum_lit]; dsimp [γ']; ring
  rw [hsub_eq, evalQuadForm_eq_split, quadFormBinomial_empty]
  have hlin : (∑ v : V, quadFormBinomial T σ γ (QuadIndex.single v) * x v) =
      ∑ v ∈ T, ((1 - (2 * γ' + 1) * s v) / 2) * x v := by
    have hfT : ∑ v : V, quadFormBinomial T σ γ (QuadIndex.single v) * x v =
        ∑ v ∈ T, (if σ v then -γ' else γ' + 1) * x v := by
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [quadFormBinomial_single, hv, γ', negCount]
      · intro v _ hv; simp [quadFormBinomial_single, hv]
    rw [hfT]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases h : σ v <;> (simp only [s, h, ↓reduceIte, Bool.false_eq_true]; ring)
  have hquad : (∑ S : {S : Finset V // S.card = 2},
      quadFormBinomial T σ γ ⟨S.1, S.2.le⟩ * ∏ v ∈ S.1, x v) =
      ∑ S : {S : Finset V // S.card = 2},
        (if S.1 ⊆ T then ∏ v ∈ S.1, s v else 0) * ∏ v ∈ S.1, x v :=
    Finset.sum_congr rfl fun S _ ↦ by
      have hc0 : S.1.card ≠ 0 := by omega
      have hc1 : S.1.card ≠ 1 := by omega
      simp only [quadFormBinomial, hc0, hc1, ↓reduceIte, s]
  rw [hlin, hquad]
  have hsq := sum_subset_sq_of_isBinaryVec T s hs_sq hx
  have hlin_split : ∑ v ∈ T, ((1 - (2 * γ' + 1) * s v) / 2) * x v =
      (∑ v ∈ T, x v) / 2 - (2 * γ' + 1) / 2 * ∑ v ∈ T, s v * x v := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin_split]; dsimp [γ', negCount] at hsq ⊢
  linarith [show ((∑ i ∈ T, s i * x i) - ((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ))) *
      ((∑ i ∈ T, s i * x i) - ((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ)) - 1) / 2 =
    (((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ)) *
      ((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ) + 1) -
      (2 * ((γ : ℝ) - ((T.filter fun v ↦ σ v = false).card : ℝ)) + 1) * (∑ i ∈ T, s i * x i) +
      (∑ i ∈ T, s i * x i) ^ 2) / 2 by ring]

/-- **Unconditional Nonnegativity of `quadFormBinomial`**: for every `T ⊆ V`, `σ : V → Bool`, and
integer `γ : ℤ`, `quadFormBinomial T σ γ` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormBinomial [Fintype V] [DecidableEq V]
    (T : Finset V) (σ : V → Bool) (γ : ℤ) :
    IsNonnegQuadForm (quadFormBinomial T σ γ) := fun x hx ↦ by
  rw [evalQuadForm_quadFormBinomial_of_isBinaryVec T σ γ hx]
  have hsum_nat : ∑ i ∈ T, evalLiteral x (i, σ i) =
      ((T.filter fun i ↦ evalLiteral x (i, σ i) = 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff _).mp
        (isBinaryVec_evalLiteral σ hx) i with h | h <;> simp [h]
  let m : ℤ := ((T.filter fun i ↦ evalLiteral x (i, σ i) = 1).card : ℤ) - γ
  have hm_cast : (∑ i ∈ T, evalLiteral x (i, σ i)) - (γ : ℝ) = (m : ℝ) := by
    rw [hsum_nat]; push_cast [m]; rfl
  have hm_int : 0 ≤ m * (m - 1) :=
    if hm : m ≤ 0 then mul_nonneg_of_nonpos_of_nonpos hm (by omega)
    else mul_nonneg (by omega) (by omega)
  have hm_real : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by exact_mod_cast hm_int
  rw [hm_cast]; linarith

private lemma isExtremeNonnegQuadForm_quadFormBinomial_allTrue [Fintype V] [DecidableEq V]
    {T : Finset V} {γ : ℤ} (hγ_lo : 1 ≤ γ) (hγ_hi : γ ≤ (T.card : ℤ) - 2) :
    IsExtremeNonnegQuadForm (quadFormBinomial T (fun _ ↦ true) γ) := by
  let c := quadFormBinomial T (fun _ ↦ true) γ
  let k : ℕ := γ.toNat
  have hk_cast : (k : ℤ) = γ := Int.toNat_of_nonneg (by omega)
  have hk_real : (k : ℝ) = (γ : ℝ) := by exact_mod_cast hk_cast
  have hk_lo : 1 ≤ k := by omega
  have hk_hi : k + 2 ≤ T.card := by omega
  obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ T.card)
  obtain ⟨i₀, j₀, hi₀j₀, hS₂eq⟩ := Finset.card_eq_two.mp hS₂card
  have hi₀T : i₀ ∈ T := hS₂sub (hS₂eq ▸ Finset.mem_insert_self i₀ {j₀})
  have hj₀T : j₀ ∈ T := hS₂sub (hS₂eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₀))
  have hne : c ≠ 0 := fun h ↦ by
    have hp := congrFun h (QuadIndex.pair hi₀j₀); simp [c, hi₀T, hj₀T] at hp
  refine isExtremeNonnegQuadForm_of_zero_locus
    (isNonnegQuadForm_quadFormBinomial T (fun _ ↦ true) γ) hne fun d _ hd0 ↦ ?_
  have hvan : ∀ A : Finset V, ((A ∩ T).card = k ∨ (A ∩ T).card = k + 1) →
      evalQuadForm d (binaryIndicator A) = 0 := fun A hAT ↦ by
    refine hd0 (binaryIndicator A) (isBinaryVec_binaryIndicator A) ?_
    rw [evalQuadForm_quadFormBinomial_of_isBinaryVec T (fun _ ↦ true) γ
      (isBinaryVec_binaryIndicator A)]
    have hsumA : ∑ i ∈ T, evalLiteral (binaryIndicator A) (i, true) = ((A ∩ T).card : ℝ) := by
      have h1 : (A ∩ T).card = (T.filter fun i ↦ i ∈ A).card := by
        congr 1; ext v; simp [and_comm]
      rw [h1, Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsumA, ← hk_real]
    rcases hAT with hk0 | hk1; · rw [hk0]; ring
    rw [hk1]; push_cast; ring
  have hinter_out : ∀ {u : V}, u ∉ T → ∀ S : Finset V, insert u S ∩ T = S ∩ T := fun {u} huT S ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1.resolve_left fun hxu ↦ huT (hxu ▸ hx2), hx2⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨Or.inr hx1, hx2⟩⟩
  have hpair_out_left : ∀ {u w : V} (huw : u ≠ w), u ∉ T → d (QuadIndex.pair huw) = 0 :=
    fun {u w} huw huT ↦ by
      by_cases hwT : w ∈ T
      · obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq
          (by rw [Finset.card_erase_of_mem hwT]; omega : k ≤ (T.erase w).card)
        have hBT : B ⊆ T := hBsub.trans (Finset.erase_subset w T)
        have hwB : w ∉ B := fun hwB ↦ (Finset.mem_erase.mp (hBsub hwB)).1 rfl
        have h2 := evalQuadForm_binaryIndicator_second_diff d (fun h ↦ huT (hBT h)) hwB huw
        have hwBT : insert w B ⊆ T := Finset.insert_subset_iff.mpr ⟨hwT, hBT⟩
        have hFB := hvan B (Or.inl (by rw [Finset.inter_eq_left.mpr hBT, hBcard]))
        have hFuB := hvan (insert u B) (Or.inl (by
          rw [hinter_out huT, Finset.inter_eq_left.mpr hBT, hBcard]))
        have hFwB := hvan (insert w B) (Or.inr (by
          rw [Finset.inter_eq_left.mpr hwBT, Finset.card_insert_of_notMem hwB, hBcard]))
        have hFuwB := hvan (insert u (insert w B)) (Or.inr (by
          rw [hinter_out huT, Finset.inter_eq_left.mpr hwBT,
            Finset.card_insert_of_notMem hwB, hBcard]))
        linarith
      · obtain ⟨B, hBT, hBcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ T.card)
        have h2 := evalQuadForm_binaryIndicator_second_diff d
          (fun h ↦ huT (hBT h)) (fun h ↦ hwT (hBT h)) huw
        have hFB := hvan B (Or.inl (by rw [Finset.inter_eq_left.mpr hBT, hBcard]))
        have hFuB := hvan (insert u B) (Or.inl (by
          rw [hinter_out huT, Finset.inter_eq_left.mpr hBT, hBcard]))
        have hFwB := hvan (insert w B) (Or.inl (by
          rw [hinter_out hwT, Finset.inter_eq_left.mpr hBT, hBcard]))
        have hFuwB := hvan (insert u (insert w B)) (Or.inl (by
          rw [hinter_out huT, hinter_out hwT, Finset.inter_eq_left.mpr hBT, hBcard]))
        linarith
  have hsingle_out : ∀ {u : V}, u ∉ T → d (QuadIndex.single u) = 0 := fun {u} huT ↦ by
    obtain ⟨B, hBT, hBcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ T.card)
    have h1 := evalQuadForm_binaryIndicator_insert_sub d (fun h ↦ huT (hBT h))
    have hFB := hvan B (Or.inl (by rw [Finset.inter_eq_left.mpr hBT, hBcard]))
    have hFuB := hvan (insert u B) (Or.inl (by
      rw [hinter_out huT, Finset.inter_eq_left.mpr hBT, hBcard]))
    have hsum0 : (∑ v ∈ B, if h : u = v then 0 else d (QuadIndex.pair h)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦
        if h : u = v then by simp [h] else by simp [h, hpair_out_left h huT]
    linarith
  have hpair_adj : ∀ {i₁ i₂ j : V} (h1j : i₁ ≠ j) (h2j : i₂ ≠ j),
      i₁ ∈ T → i₂ ∈ T → j ∈ T → d (QuadIndex.pair h1j) = d (QuadIndex.pair h2j) :=
    fun {i₁ i₂ j} h1j h2j hi₁T hi₂T hjT ↦ by
      by_cases h12 : i₁ = i₂; · subst h12; rfl
      let R := ((T.erase j).erase i₁).erase i₂
      have hRcard : k - 1 ≤ R.card := by
        have hj1 : i₁ ∈ T.erase j := Finset.mem_erase.mpr ⟨h1j, hi₁T⟩
        have hj2 : i₂ ∈ (T.erase j).erase i₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_erase.mpr ⟨h2j, hi₂T⟩⟩
        rw [Finset.card_erase_of_mem hj2, Finset.card_erase_of_mem hj1,
          Finset.card_erase_of_mem hjT]; omega
      obtain ⟨D, hDR, hDcard⟩ := Finset.exists_subset_card_eq hRcard
      have hDT : D ⊆ T := hDR.trans ((Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      have hi₂D : i₂ ∉ D := fun h ↦ (Finset.mem_erase.mp (hDR h)).1 rfl
      have hi₁D : i₁ ∉ D := fun h ↦ (Finset.mem_erase.mp (Finset.erase_subset _ _ (hDR h))).1 rfl
      have hjD : j ∉ D := fun h ↦
        (Finset.mem_erase.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ (hDR h)))).1 rfl
      have hd1 := evalQuadForm_binaryIndicator_second_diff d hi₁D hjD h1j
      have hd2 := evalQuadForm_binaryIndicator_second_diff d hi₂D hjD h2j
      have hins1 : ∀ {a : V}, a ∈ T → a ∉ D → evalQuadForm d (binaryIndicator (insert a D)) = 0 :=
        fun haT haD ↦ hvan _ (Or.inl (by
          rw [Finset.inter_eq_left.mpr (Finset.insert_subset_iff.mpr ⟨haT, hDT⟩),
            Finset.card_insert_of_notMem haD, hDcard]; omega))
      have hins2 : ∀ {a : V}, a ∈ T → a ≠ j → a ∉ D →
          evalQuadForm d (binaryIndicator (insert a (insert j D))) = 0 :=
        fun haT haj haD ↦ hvan _ (Or.inr (by
          rw [Finset.inter_eq_left.mpr (Finset.insert_subset_iff.mpr
              ⟨haT, Finset.insert_subset_iff.mpr ⟨hjT, hDT⟩⟩),
            Finset.card_insert_of_notMem (by simp [haj, haD]),
            Finset.card_insert_of_notMem hjD, hDcard]; omega))
      linarith [hins1 hjT hjD, hins1 hi₁T hi₁D, hins1 hi₂T hi₂D,
        hins2 hi₁T h1j hi₁D, hins2 hi₂T h2j hi₂D]
  let α : ℝ := d (QuadIndex.pair hi₀j₀)
  have hpair_in : ∀ {u v : V} (huv : u ≠ v), u ∈ T → v ∈ T → d (QuadIndex.pair huv) = α :=
    fun {u v} huv huT hvT ↦ by
      by_cases hvj₀ : v = j₀; · subst hvj₀; exact hpair_adj huv hi₀j₀ huT hi₀T hj₀T
      have hj₀v : j₀ ≠ v := Ne.symm hvj₀
      calc d (QuadIndex.pair huv) = d (QuadIndex.pair hj₀v) := hpair_adj huv hj₀v huT hj₀T hvT
        _ = d (QuadIndex.pair hvj₀) := by rw [QuadIndex.pair_comm hj₀v]
        _ = α := hpair_adj hvj₀ hi₀j₀ hvT hi₀T hj₀T
  have hsingle_in : ∀ {i : V}, i ∈ T → d (QuadIndex.single i) = -(γ : ℝ) * α := fun {i} hiT ↦ by
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_erase_of_mem hiT]; omega : k ≤ (T.erase i).card)
    have hBT : B ⊆ T := hBsub.trans (Finset.erase_subset i T)
    have hiB : i ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
    have h1 := evalQuadForm_binaryIndicator_insert_sub d hiB
    have hFB := hvan B (Or.inl (by rw [Finset.inter_eq_left.mpr hBT, hBcard]))
    have hFiB := hvan (insert i B) (Or.inr (by
      rw [Finset.inter_eq_left.mpr (Finset.insert_subset_iff.mpr ⟨hiT, hBT⟩),
        Finset.card_insert_of_notMem hiB, hBcard]))
    have hsumB : (∑ v ∈ B, if h : i = v then 0 else d (QuadIndex.pair h)) = (k : ℝ) * α := by
      have hcongr : (∑ v ∈ B, if h : i = v then 0 else d (QuadIndex.pair h)) = ∑ _v ∈ B, α :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hiv : i ≠ v := fun h ↦ hiB (h ▸ hv); simp [hiv, hpair_in hiv hiT (hBT hv)]
      rw [hcongr, Finset.sum_const, hBcard, nsmul_eq_mul]
    rw [← hk_real]; linarith
  have hfilt0 : (T.filter fun _ : V ↦ true = false) = ∅ := by simp
  have hnonempty : ∀ Q : QuadIndex V, Q ≠ QuadIndex.empty → (d - α • c) Q = 0 := fun Q hQ ↦ by
    rcases QuadIndex.eq_empty_or_single_or_pair Q with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · exact absurd rfl hQ
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, quadFormBinomial_single, hfilt0,
        Finset.card_empty, Nat.cast_zero, sub_zero, ↓reduceIte]
      by_cases hvT : v ∈ T; · simp [hvT, hsingle_in hvT]; ring
      simp [hvT, hsingle_out hvT]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, quadFormBinomial_pair, ↓reduceIte,
        mul_one]
      by_cases huvT : u ∈ T ∧ v ∈ T; · simp [huvT, hpair_in huv huvT.1 huvT.2]
      simp only [huvT, ↓reduceIte, mul_zero, sub_zero]
      by_cases huT : u ∈ T
      · rw [QuadIndex.pair_comm huv]; exact hpair_out_left huv.symm fun hvT ↦ huvT ⟨huT, hvT⟩
      · exact hpair_out_left huv huT
  obtain ⟨B, hBT, hBcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ T.card)
  have hFB_d := hvan B (Or.inl (by rw [Finset.inter_eq_left.mpr hBT, hBcard]))
  have hFB_c : evalQuadForm c (binaryIndicator B) = 0 := by
    rw [evalQuadForm_quadFormBinomial_of_isBinaryVec T (fun _ ↦ true) γ
      (isBinaryVec_binaryIndicator B)]
    have hsumB : ∑ i ∈ T, evalLiteral (binaryIndicator B) (i, true) = (k : ℝ) := by
      rw [← Finset.sum_subset hBT]
      · have hones : ∑ i ∈ B, evalLiteral (binaryIndicator B) (i, true) = ∑ _i ∈ B, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        rw [hones, Finset.sum_const, hBcard, nsmul_eq_mul, mul_one]
      · intro i _ hiB; simp [hiB]
    rw [hsumB, ← hk_real]; ring
  have hempty : (d - α • c) QuadIndex.empty = 0 := by
    have heval : evalQuadForm (d - α • c) (binaryIndicator B) = (d - α • c) QuadIndex.empty := by
      rw [evalQuadForm_def, Finset.sum_eq_single QuadIndex.empty]; · simp
      · intro Q _ hQ; simp [hnonempty Q hQ]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← heval, evalQuadForm_sub, evalQuadForm_smul, hFB_d, hFB_c]; ring
  refine ⟨α, ?_⟩; ext Q
  by_cases hQ : Q = QuadIndex.empty
  · subst hQ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hempty ⊢; linarith
  · have h := hnonempty Q hQ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢; linarith

/-- **Boros–Crama–Hammer Extremality Theorem ($\mathcal{G}^{|T|}$)**: for `1 ≤ γ ≤ |T| - 2`,
`quadFormBinomial T σ γ` spans an extreme ray of `nonnegQuadCone V`. -/
theorem isExtremeNonnegQuadForm_quadFormBinomial [Fintype V] [DecidableEq V]
    {T : Finset V} (σ : V → Bool) {γ : ℤ}
    (hγ_lo : 1 ≤ γ) (hγ_hi : γ ≤ (T.card : ℤ) - 2) :
    IsExtremeNonnegQuadForm (quadFormBinomial T σ γ) := by
  have heq : quadFormBinomial T σ γ =
      quadPullbackLiteralEquiv σ (quadFormBinomial T (fun _ ↦ true) γ) := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x hx
    rw [evalQuadForm_quadPullbackLiteralEquiv,
      evalQuadForm_quadFormBinomial_of_isBinaryVec T σ γ hx,
      evalQuadForm_quadFormBinomial_of_isBinaryVec T (fun _ ↦ true) γ
        (isBinaryVec_evalLiteral σ hx)]; simp
  rw [heq, isExtremeNonnegQuadForm_quadPullbackLiteralEquiv_iff]
  exact isExtremeNonnegQuadForm_quadFormBinomial_allTrue hγ_lo hγ_hi

/-- Symmetric $\mathcal{G}^3$ triple quadratic form
`1 - x_i - x_j - x_l + x_i x_j + x_i x_l + x_j x_l` on pairwise distinct vertices `i, j, l`. -/
def quadFormTripleSym [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : QuadIndex V → ℝ := fun Q ↦
  if Q = QuadIndex.empty then 1
  else if Q = QuadIndex.single i ∨ Q = QuadIndex.single j ∨ Q = QuadIndex.single l then -1
  else if Q = QuadIndex.pair hij ∨ Q = QuadIndex.pair hil ∨ Q = QuadIndex.pair hjl then 1 else 0
lemma quadFormTripleSym_def [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    quadFormTripleSym hij hil hjl = fun Q ↦ if Q = QuadIndex.empty then 1
      else if Q = QuadIndex.single i ∨ Q = QuadIndex.single j ∨ Q = QuadIndex.single l then -1
      else if Q = QuadIndex.pair hij ∨ Q = QuadIndex.pair hil ∨ Q = QuadIndex.pair hjl then 1
      else 0 := rfl
@[simp, grind =] lemma quadFormTripleSym_apply [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (Q : QuadIndex V) :
    quadFormTripleSym hij hil hjl Q = if Q = QuadIndex.empty then 1
      else if Q = QuadIndex.single i ∨ Q = QuadIndex.single j ∨ Q = QuadIndex.single l then -1
      else if Q = QuadIndex.pair hij ∨ Q = QuadIndex.pair hil ∨ Q = QuadIndex.pair hjl then 1
      else 0 := rfl

/-- Polynomial evaluation of `quadFormTripleSym`. -/
theorem evalQuadForm_quadFormTripleSym [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : V → ℝ) :
    evalQuadForm (quadFormTripleSym hij hil hjl) x =
      1 - x i - x j - x l + x i * x j + x i * x l + x j * x l := by
  have heq : quadFormTripleSym hij hil hjl =
      quadFormPairNeg hij - quadFormVar l + quadFormPairPos hil + quadFormPairPos hjl := by
    ext Q; simp only [quadFormTripleSym_apply, Pi.add_apply, Pi.sub_apply, quadFormPairNeg_apply,
      quadFormVar_apply, quadFormPairPos_apply]
    rcases QuadIndex.eq_empty_or_single_or_pair Q with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · simp [(QuadIndex.single_ne_empty _).symm, (QuadIndex.pair_ne_empty _).symm]
    · simp only [QuadIndex.single_ne_empty, ↓reduceIte, QuadIndex.single_ne_pair,
        QuadIndex.single_injective.eq_iff, or_false, add_zero]
      by_cases hvi : v = i; · subst hvi; simp [hil]
      by_cases hvj : v = j; · subst hvj; simp [hvi, hjl]
      by_cases hvl : v = l; · subst hvl; simp [hil.symm, hjl.symm]
      simp [hvi, hvj, hvl]
    · simp only [QuadIndex.pair_ne_empty, ↓reduceIte, (QuadIndex.single_ne_pair _ _).symm,
        or_self, sub_zero]
      have d12 : QuadIndex.pair hij ≠ QuadIndex.pair hil := by
        simp [pair_eq_pair_iff, hij.symm, hil, hjl]
      have d13 : QuadIndex.pair hij ≠ QuadIndex.pair hjl := by
        simp [pair_eq_pair_iff, hij, hil, hjl]
      have d23 : QuadIndex.pair hil ≠ QuadIndex.pair hjl := by
        simp [pair_eq_pair_iff, hij, hil, hjl.symm]
      by_cases h1 : QuadIndex.pair huv = QuadIndex.pair hij; · rw [h1]; simp [d12, d13]
      by_cases h2 : QuadIndex.pair huv = QuadIndex.pair hil; · rw [h2]; simp [d12.symm, d23]
      by_cases h3 : QuadIndex.pair huv = QuadIndex.pair hjl; · rw [h3]; simp [d13.symm, d23.symm]
      simp [h1, h2, h3]
  rw [heq]; simp only [evalQuadForm_add, evalQuadForm_sub, evalQuadForm_quadFormPairNeg,
    evalQuadForm_quadFormVar, evalQuadForm_quadFormPairPos]; ring

/-- Cubic-sum form of `evalQuadForm (quadFormTripleSym hij hil hjl) x`. -/
theorem evalQuadForm_quadFormTripleSym_eq_cubic [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : V → ℝ) :
    evalQuadForm (quadFormTripleSym hij hil hjl) x =
      x i * x j * x l + (1 - x i) * (1 - x j) * (1 - x l) := by
  rw [evalQuadForm_quadFormTripleSym]; ring

/-- `quadFormTripleSym hij hil hjl` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormTripleSym [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    IsNonnegQuadForm (quadFormTripleSym hij hil hjl) := fun x hx ↦ by
  rw [evalQuadForm_quadFormTripleSym_eq_cubic]
  exact add_nonneg (mul_nonneg (mul_nonneg (hx.nonneg i) (hx.nonneg j)) (hx.nonneg l))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx.le_one i)) (sub_nonneg.mpr (hx.le_one j)))
      (sub_nonneg.mpr (hx.le_one l)))

/-- **Extremality of `quadFormTripleSym` ($\mathcal{G}^3$)**: spans an extreme ray. -/
theorem isExtremeNonnegQuadForm_quadFormTripleSym [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    IsExtremeNonnegQuadForm (quadFormTripleSym hij hil hjl) := by
  let T : Finset V := {i, j, l}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
  have heq : quadFormTripleSym hij hil hjl = quadFormBinomial T (fun _ ↦ true) 1 := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x hx
    rw [evalQuadForm_quadFormTripleSym_eq_cubic,
      evalQuadForm_quadFormBinomial_of_isBinaryVec T (fun _ ↦ true) 1 hx]
    have hsum : ∑ v ∈ T, evalLiteral x (v, true) = x i + x j + x l := by
      simp [T, Finset.sum_insert, hij, hil, hjl, add_assoc]
    rw [hsum]
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx i with hi | hi <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx j with hj | hj <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx l with hl | hl <;>
      (rw [hi, hj, hl]; norm_num)
  rw [heq]; exact isExtremeNonnegQuadForm_quadFormBinomial (fun _ ↦ true) le_rfl (by omega)

/-- Asymmetric $\mathcal{G}^3$ triple quadratic form `x_i - x_i x_j - x_i x_l + x_j x_l`. -/
def quadFormTripleAsym [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : QuadIndex V → ℝ := fun Q ↦
  if Q = QuadIndex.single i then 1
  else if Q = QuadIndex.pair hij ∨ Q = QuadIndex.pair hil then -1
  else if Q = QuadIndex.pair hjl then 1 else 0
lemma quadFormTripleAsym_def [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    quadFormTripleAsym hij hil hjl = fun Q ↦ if Q = QuadIndex.single i then 1
      else if Q = QuadIndex.pair hij ∨ Q = QuadIndex.pair hil then -1
      else if Q = QuadIndex.pair hjl then 1 else 0 := rfl
@[simp, grind =] lemma quadFormTripleAsym_apply [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (Q : QuadIndex V) :
    quadFormTripleAsym hij hil hjl Q = if Q = QuadIndex.single i then 1
      else if Q = QuadIndex.pair hij ∨ Q = QuadIndex.pair hil then -1
      else if Q = QuadIndex.pair hjl then 1 else 0 := rfl

/-- Polynomial evaluation of `quadFormTripleAsym`. -/
theorem evalQuadForm_quadFormTripleAsym [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : V → ℝ) :
    evalQuadForm (quadFormTripleAsym hij hil hjl) x =
      x i - x i * x j - x i * x l + x j * x l := by
  have heq : quadFormTripleAsym hij hil hjl =
      quadFormVar i - quadFormPairPos hij - quadFormPairPos hil + quadFormPairPos hjl := by
    ext Q; simp only [quadFormTripleAsym_apply, Pi.add_apply, Pi.sub_apply, quadFormVar_apply,
      quadFormPairPos_apply]
    rcases QuadIndex.eq_empty_or_single_or_pair Q with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · simp [(QuadIndex.single_ne_empty _).symm, (QuadIndex.pair_ne_empty _).symm]
    · simp [QuadIndex.single_ne_pair]
    · simp only [(QuadIndex.single_ne_pair _ _).symm, ↓reduceIte, zero_sub]
      have d12 : QuadIndex.pair hij ≠ QuadIndex.pair hil := by
        simp [pair_eq_pair_iff, hij.symm, hil, hjl]
      have d13 : QuadIndex.pair hij ≠ QuadIndex.pair hjl := by
        simp [pair_eq_pair_iff, hij, hil, hjl]
      have d23 : QuadIndex.pair hil ≠ QuadIndex.pair hjl := by
        simp [pair_eq_pair_iff, hij, hil, hjl.symm]
      by_cases h1 : QuadIndex.pair huv = QuadIndex.pair hij; · rw [h1]; simp [d12, d13]
      by_cases h2 : QuadIndex.pair huv = QuadIndex.pair hil; · rw [h2]; simp [d12.symm, d23]
      by_cases h3 : QuadIndex.pair huv = QuadIndex.pair hjl; · rw [h3]; simp [d13.symm, d23.symm]
      simp [h1, h2, h3]
  rw [heq]; simp only [evalQuadForm_add, evalQuadForm_sub, evalQuadForm_quadFormVar,
    evalQuadForm_quadFormPairPos]

/-- Cubic-sum form of `evalQuadForm (quadFormTripleAsym hij hil hjl) x`. -/
theorem evalQuadForm_quadFormTripleAsym_eq_cubic [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : V → ℝ) :
    evalQuadForm (quadFormTripleAsym hij hil hjl) x =
      x i * (1 - x j) * (1 - x l) + (1 - x i) * x j * x l := by
  rw [evalQuadForm_quadFormTripleAsym]; ring

/-- `quadFormTripleAsym hij hil hjl` is nonnegative on `{0, 1}^V`. -/
theorem isNonnegQuadForm_quadFormTripleAsym [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    IsNonnegQuadForm (quadFormTripleAsym hij hil hjl) := fun x hx ↦ by
  rw [evalQuadForm_quadFormTripleAsym_eq_cubic]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (hx.nonneg i) (sub_nonneg.mpr (hx.le_one j)))
      (sub_nonneg.mpr (hx.le_one l)))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx.le_one i)) (hx.nonneg j)) (hx.nonneg l))

/-- **Extremality of `quadFormTripleAsym` ($\mathcal{G}^3$)**: spans an extreme ray. -/
theorem isExtremeNonnegQuadForm_quadFormTripleAsym [Fintype V] [DecidableEq V] {i j l : V}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    IsExtremeNonnegQuadForm (quadFormTripleAsym hij hil hjl) := by
  let σ : V → Bool := fun v ↦ decide (v ≠ i)
  have heq : quadFormTripleAsym hij hil hjl =
      quadPullbackLiteralEquiv σ (quadFormTripleSym hij hil hjl) := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x _
    rw [evalQuadForm_quadPullbackLiteralEquiv, evalQuadForm_quadFormTripleAsym_eq_cubic,
      evalQuadForm_quadFormTripleSym_eq_cubic]
    simp only [σ, ne_eq, not_true_eq_false, decide_false, evalLiteral_false, hij.symm,
      not_false_eq_true, decide_true, evalLiteral_true, hil.symm]; ring
  rw [heq, isExtremeNonnegQuadForm_quadPullbackLiteralEquiv_iff]
  exact isExtremeNonnegQuadForm_quadFormTripleSym hij hil hjl

end CanonicalFamilies

section Witnesses

/-- Positive `Fin 2` witness for `IsNonnegQuadForm`. -/
theorem exists_isNonnegQuadForm_fin_two : ∃ c : QuadIndex (Fin 2) → ℝ, IsNonnegQuadForm c :=
  ⟨quadFormPairPos (by decide : (0 : Fin 2) ≠ 1),
    isNonnegQuadForm_quadFormPairPos (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Negative `Fin 2` witness for `IsNonnegQuadForm`: `-x_0` takes value `-1 < 0` at `{0}`. -/
theorem exists_not_isNonnegQuadForm_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ¬ IsNonnegQuadForm c := by
  refine ⟨-quadFormVar (0 : Fin 2), fun h ↦ ?_⟩
  have h0 := h (binaryIndicator {0}) (isBinaryVec_binaryIndicator {0}); simp at h0; linarith

/-- Positive `Fin 2` witness for `IsExtremeNonnegQuadForm`. -/
theorem exists_isExtremeNonnegQuadForm_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, IsExtremeNonnegQuadForm c :=
  ⟨quadFormPairPos (by decide : (0 : Fin 2) ≠ 1),
    isExtremeNonnegQuadForm_quadFormPairPos (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Nonzero nonnegative `Fin 2` witness refuting `IsExtremeNonnegQuadForm`. -/
theorem exists_isNonneg_and_not_isExtreme_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, IsNonnegQuadForm c ∧ c ≠ 0 ∧ ¬ IsExtremeNonnegQuadForm c := by
  refine ⟨quadFormVar (0 : Fin 2), isNonnegQuadForm_quadFormVar 0, fun h ↦ ?_,
    not_isExtremeNonnegQuadForm_quadFormVar 0⟩
  have h0 := congrFun h (QuadIndex.single 0); simp at h0

/-- Negative `Fin 2` witness for `IsExtremeNonnegQuadForm`. -/
theorem exists_not_isExtremeNonnegQuadForm_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ¬ IsExtremeNonnegQuadForm c :=
  ⟨quadFormVar (0 : Fin 2), not_isExtremeNonnegQuadForm_quadFormVar 0⟩

/-- Active `Fin 4` witness for $\mathcal{G}^3$ and $\mathcal{G}^4$ (`γ = 1`). -/
theorem exists_isExtremeNonnegQuadForm_binomial_fin_four :
    IsExtremeNonnegQuadForm
      (quadFormTripleSym (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)
        (by decide : (1 : Fin 4) ≠ 2)) ∧
    IsExtremeNonnegQuadForm (quadFormBinomial (Finset.univ : Finset (Fin 4)) (fun _ ↦ true) 1) :=
  ⟨isExtremeNonnegQuadForm_quadFormTripleSym _ _ _,
    isExtremeNonnegQuadForm_quadFormBinomial (fun _ ↦ true) (by omega) (by simp)⟩

/-- Sharpness of `1 ≤ γ` in `isExtremeNonnegQuadForm_quadFormBinomial` on `Fin 4` at `γ = 0`. -/
theorem not_isExtremeNonnegQuadForm_quadFormBinomial_zero_fin_four :
    ¬ IsExtremeNonnegQuadForm
      (quadFormBinomial (Finset.univ : Finset (Fin 4)) (fun _ ↦ true) 0) := by
  let c := quadFormBinomial (Finset.univ : Finset (Fin 4)) (fun _ ↦ true) 0
  let p01 := quadFormPairPos (by decide : (0 : Fin 4) ≠ 1)
  have hpair_val : ∀ S : {S : Finset (Fin 4) // S.card = 2}, c ⟨S.1, S.2.le⟩ = 1 := fun S ↦ by
    have hc0 : S.1.card ≠ 0 := by omega
    have hc1 : S.1.card ≠ 1 := by omega
    simp only [c, quadFormBinomial, hc0, hc1, ↓reduceIte, Finset.subset_univ, Finset.prod_const_one]
  have hsub : IsNonnegQuadForm (c - p01) := fun x hx ↦ by
    rw [evalQuadForm_sub, evalQuadForm_eq_split, evalQuadForm_quadFormPairPos]
    have h0 : c QuadIndex.empty = 0 := by simp [c]
    have h1 : ∑ v : Fin 4, c (QuadIndex.single v) * x v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp [c]
    rw [h0, h1, zero_add, zero_add]
    let pair01 : {S : Finset (Fin 4) // S.card = 2} :=
      ⟨{0, 1}, Finset.card_pair (by decide : (0 : Fin 4) ≠ 1)⟩
    have hge : c ⟨pair01.1, pair01.2.le⟩ * ∏ v ∈ pair01.1, x v ≤
        ∑ S : {S : Finset (Fin 4) // S.card = 2}, c ⟨S.1, S.2.le⟩ * ∏ v ∈ S.1, x v :=
      Finset.single_le_sum
        (f := fun S : {S : Finset (Fin 4) // S.card = 2} ↦ c ⟨S.1, S.2.le⟩ * ∏ v ∈ S.1, x v)
        (fun S _ ↦ by
          obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp S.2
          rw [hpair_val S, one_mul, hS, Finset.prod_pair hab]
          exact mul_nonneg (hx.nonneg a) (hx.nonneg b))
        (Finset.mem_univ pair01)
    have hp01_val : c ⟨pair01.1, pair01.2.le⟩ * ∏ v ∈ pair01.1, x v = x 0 * x 1 := by
      rw [hpair_val pair01, one_mul, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
    linarith
  intro hext
  obtain ⟨t, _, htc⟩ := hext.exists_nonneg_smul_of_add_eq
    (isNonnegQuadForm_quadFormPairPos _) hsub (add_sub_cancel p01 c)
  have h01 := congrFun htc (QuadIndex.pair (by decide : (0 : Fin 4) ≠ 1))
  have h23 := congrFun htc (QuadIndex.pair (by decide : (2 : Fin 4) ≠ 3))
  have hne : QuadIndex.pair (by decide : (2 : Fin 4) ≠ 3) ≠
      QuadIndex.pair (by decide : (0 : Fin 4) ≠ 1) := by simp [pair_eq_pair_iff]
  change t * c _ = p01 _ at h01 h23
  simp only [c, p01, quadFormBinomial_pair, Finset.mem_univ, and_self, ↓reduceIte, mul_one,
    quadFormPairPos_apply, hne] at h01 h23
  linarith

end Witnesses

end Optimization.Qubo
