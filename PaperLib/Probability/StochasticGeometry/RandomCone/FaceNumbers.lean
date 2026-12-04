module

public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Probability.StochasticGeometry.RandomCone.Wendel

import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.Matrix
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Face Numbers of Pointed Cones and Expected Face Counts of Random Cones

This module defines the $k$-dimensional face count $f_k(C)$ (`PaperLib.PointedCone.faceCount`) of a
pointed cone $C \subseteq E$ over $\mathbb{R}$ and establishes the deterministic and probabilistic
theory of face numbers for finitely generated and random polyhedral cones (Cover–Efron, 1967;
Donoho–Tanner, 2009):
- boundary values of `PaperLib.PointedCone.faceCount` on $\bot$ and $\top$ and the sharp upper
  bound $f_k(\mathrm{pos}\{v_i\}_{i \in \iota}) \le \binom{|\iota|}{k}$;
- unique $k$-subset representation, quotient-cone properness, linear separation, and determinantal
  openness for $k$-faces of general-position cones ($k < \dim_{\mathbb{R}} E$);
- integrability, the Donoho–Tanner identity $\mathbb{E}[f_k(C)] = \binom{N}{k} P_{d - k, N - k}$,
  the Markov/Boole $k$-neighborliness bound, the Cover–Efron conditional identity
  $\mathbb{E}[f_k(C) \mid C \neq E] = \binom{N}{k} P_{d - k, N - k} / P_{d, N}$, and 3D Gaussian
  ray-count benchmarks ($3$ unconditional and $24 / 7$ conditional for $N = 4$ in $\mathbb{R}^3$).

## Main declarations

- `PaperLib.PointedCone.faceCount`, `PaperLib.PointedCone.faceCount_bot_zero`,
  `PaperLib.PointedCone.faceCount_bot_eq_zero`, `PaperLib.PointedCone.faceCount_top_finrank`,
  `PaperLib.PointedCone.faceCount_top_eq_zero`, `PaperLib.PointedCone.faceCount_hull_le_choose`.
- `PaperLib.PointedCone.existsUnique_mem_powersetCard_eq_hull_of_finrank_span_eq`,
  `PaperLib.PointedCone.isFaceOf_hull_image_iff_hull_mkQ_ne_top`,
  `PaperLib.PointedCone.isFaceOf_hull_image_iff_exists_linearMap`,
  `PaperLib.PointedCone.isOpen_generalPosition_and_exists_linearMap`.
- `PaperLib.ProbabilityTheory.integrable_faceCount_hull`,
  `PaperLib.ProbabilityTheory.integral_faceCount_hull_eq_choose_mul_wendelProb`,
  `PaperLib.ProbabilityTheory.integral_faceCount_hull_div_choose_eq_wendelProb`,
  `PaperLib.ProbabilityTheory.one_sub_choose_sub_integral_le_measureReal_faceCount_eq_choose`,
  `PaperLib.ProbabilityTheory.one_sub_choose_mul_wendelProb_le_measureReal_faceCount_eq_choose`.
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_cond_hull_ne_top`,
  `PaperLib.ProbabilityTheory.integrable_cond_faceCount_hull`,
  `PaperLib.ProbabilityTheory.integral_cond_faceCount_hull_eq_choose_mul_wendelProb_div`,
  `PaperLib.ProbabilityTheory.integral_cond_faceCount_hull_div_choose_eq_wendelProb_div`.
- `PaperLib.ProbabilityTheory.integral_faceCount_hull_pred_finrank`,
  `PaperLib.ProbabilityTheory.integral_cond_faceCount_hull_pred_finrank`,
  `PaperLib.ProbabilityTheory.integral_faceCount_hull_one_of_finrank_eq_two`,
  `PaperLib.ProbabilityTheory.integral_cond_faceCount_hull_one_of_finrank_eq_two`.
- `PaperLib.ProbabilityTheory.sum_Ico_alt_integral_faceCount_hull`,
  `PaperLib.ProbabilityTheory.sum_Ico_alt_integral_cond_faceCount_hull`.
- `PaperLib.ProbabilityTheory.integral_faceCount_hull_stdGaussian_fin_three_four_one`,
  `PaperLib.ProbabilityTheory.integral_cond_faceCount_hull_stdGaussian_fin_three_four_one`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Combinatorial face counts and upper bounds -/

namespace PaperLib.PointedCone

section FaceCount

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The number $f_k(C)$ of $k$-dimensional faces of a pointed cone $C \subseteq E$, measured by the
real vector-space dimension `Module.finrank ℝ (Submodule.span ℝ (F : Set E))` of the linear span of
each face $F$ of $C$.

By the conventions of `Nat.card` and `Module.finrank`, this returns `0` if $C$ has infinitely many
$k$-dimensional faces (which can happen for non-polyhedral cones), and any infinite-dimensional
face span has `Module.finrank` equal to `0`. -/
noncomputable def faceCount (k : ℕ) (C : PointedCone ℝ E) : ℕ :=
  Nat.card {F : C.Face // Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = k}

/-- Unfolding identity for `PaperLib.PointedCone.faceCount`. -/
theorem faceCount_def (k : ℕ) (C : PointedCone ℝ E) :
    faceCount k C =
      Nat.card {F : C.Face // Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = k} := by
  rfl

/-- The zero cone `⊥` has a unique face, namely itself of dimension `0`, so `faceCount 0 ⊥ = 1`. -/
@[simp]
theorem faceCount_bot_zero : faceCount 0 (⊥ : PointedCone ℝ E) = 1 := by
  rw [faceCount_def]
  have hbot : ∀ F : (⊥ : PointedCone ℝ E).Face, F.toPointedCone = ⊥ := fun F ↦
    le_bot_iff.mp F.isFaceOf.le
  have hdim : Module.finrank ℝ (Submodule.span ℝ ((⊤ : (⊥ : PointedCone ℝ E).Face) : Set E)) =
      0 := by
    have hset : ((⊤ : (⊥ : PointedCone ℝ E).Face) : Set E) = {0} := by
      change ((⊤ : (⊥ : PointedCone ℝ E).Face).toPointedCone : Set E) = {0}
      rw [hbot ⊤, Submodule.bot_coe]
    rw [hset, Submodule.span_zero_singleton, finrank_bot]
  have _ : Unique {F : (⊥ : PointedCone ℝ E).Face //
      Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = 0} :=
    { default := ⟨⊤, hdim⟩
      uniq := fun ⟨F, _⟩ ↦ Subtype.ext (PointedCone.Face.ext fun z ↦
        SetLike.ext_iff.mp ((hbot F).trans (hbot ⊤).symm) z) }
  exact Nat.card_unique

/-- Every face of the zero cone `⊥` is `⊥`, so `faceCount k ⊥ = 0` for all `k ≠ 0`. -/
@[simp]
theorem faceCount_bot_eq_zero {k : ℕ} (hk : k ≠ 0) :
    faceCount k (⊥ : PointedCone ℝ E) = 0 := by
  rw [faceCount_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨F, hF⟩ ↦ hk ?_⟩)
  have hbot : F.toPointedCone = ⊥ := le_bot_iff.mp F.isFaceOf.le
  have hset : (F : Set E) = {0} := by
    change (F.toPointedCone : Set E) = {0}
    rw [hbot, Submodule.bot_coe]
  rw [hset, Submodule.span_zero_singleton, finrank_bot] at hF
  exact hF.symm

/-- The full cone `⊤ : PointedCone ℝ E` has only itself as a face, so
`faceCount (Module.finrank ℝ E) ⊤ = 1`. -/
@[simp]
theorem faceCount_top_finrank :
    faceCount (Module.finrank ℝ E) (⊤ : PointedCone ℝ E) = 1 := by
  rw [faceCount_def]
  have huniv : ∀ F : (⊤ : PointedCone ℝ E).Face, (F : Set E) = Set.univ := fun F ↦
    Set.eq_univ_of_forall fun x ↦
      F.isFaceOf.mem_of_smul_add_mem (y := -x) trivial trivial zero_lt_one (by simp)
  have hdim : Module.finrank ℝ (Submodule.span ℝ ((⊤ : (⊤ : PointedCone ℝ E).Face) : Set E)) =
      Module.finrank ℝ E := by
    rw [huniv ⊤, Submodule.span_univ, finrank_top]
  have _ : Unique {F : (⊤ : PointedCone ℝ E).Face //
      Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = Module.finrank ℝ E} :=
    { default := ⟨⊤, hdim⟩
      uniq := fun ⟨F, _⟩ ↦ Subtype.ext (PointedCone.Face.ext fun z ↦ by
        change z ∈ (F : Set E) ↔ z ∈ ((⊤ : (⊤ : PointedCone ℝ E).Face) : Set E)
        rw [huniv F, huniv ⊤]) }
  exact Nat.card_unique

/-- The full cone `⊤ : PointedCone ℝ E` has only itself as a face, so `faceCount k ⊤ = 0` whenever
`k ≠ Module.finrank ℝ E`. -/
@[simp]
theorem faceCount_top_eq_zero {k : ℕ} (hk : k ≠ Module.finrank ℝ E) :
    faceCount k (⊤ : PointedCone ℝ E) = 0 := by
  rw [faceCount_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨F, hF⟩ ↦ hk ?_⟩)
  have huniv : (F : Set E) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦
      F.isFaceOf.mem_of_smul_add_mem (y := -x) trivial trivial zero_lt_one (by simp)
  rw [huniv, Submodule.span_univ, finrank_top] at hF
  exact hF.symm

private lemma span_face_eq_span_image {ι : Type*} (v : ι → E)
    (F : (PointedCone.hull ℝ (Set.range v)).Face) :
    Submodule.span ℝ (F : Set E) = Submodule.span ℝ (v '' {j : ι | v j ∈ F}) := by
  have hEq : (F : Set E) = (PointedCone.hull ℝ (v '' {j : ι | v j ∈ F}) : Set E) :=
    congrArg (fun P : PointedCone ℝ E ↦ (P : Set E)) (F.eq_hull_image rfl)
  rw [hEq]
  exact Submodule.span_span_of_tower (Nonneg ℝ) ℝ _

private lemma finrank_span_image_eq_card {ι : Type*} {v : ι → E} {s : Finset ι}
    (hs_li : LinearIndependent ℝ (fun i : s ↦ v i)) :
    Module.finrank ℝ (Submodule.span ℝ (v '' (s : Set ι))) = s.card := by
  have hrng : v '' (s : Set ι) = Set.range (fun i : s ↦ v i) := by ext x; simp
  rw [hrng, finrank_span_eq_card hs_li, Fintype.card_coe]

private lemma finrank_span_hull_image_eq_card {ι : Type*} {v : ι → E} {s : Finset ι}
    (hs_li : LinearIndependent ℝ (fun i : s ↦ v i)) :
    Module.finrank ℝ (Submodule.span ℝ ((PointedCone.hull ℝ (v '' (s : Set ι)) :
      PointedCone ℝ E) : Set E)) = s.card := by
  rw [Submodule.span_span_of_tower (Nonneg ℝ) ℝ, finrank_span_image_eq_card hs_li]

private lemma exists_finset_card_span_eq_of_face {ι : Type*} [Fintype ι] (v : ι → E) {k : ℕ}
    (F : (PointedCone.hull ℝ (Set.range v)).Face)
    (hF : Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = k) :
    ∃ s ∈ Finset.univ.powersetCard k,
      (∀ i ∈ s, v i ∈ F) ∧ Submodule.span ℝ (v '' (s : Set ι)) = Submodule.span ℝ (F : Set E) := by
  classical
  let A : Set ι := {j : ι | v j ∈ F}
  obtain ⟨b, hbA, -, hb_span, hb_li⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ v) (Set.empty_subset A)
  let s : Finset ι := b.toFinset
  have hs_coe : (s : Set ι) = b := Set.coe_toFinset b
  have hs_span_F : Submodule.span ℝ (v '' (s : Set ι)) = Submodule.span ℝ (F : Set E) := by
    rw [hs_coe]
    exact (le_antisymm (Submodule.span_mono (Set.image_mono hbA))
      (Submodule.span_le.mpr hb_span)).trans (span_face_eq_span_image v F).symm
  have hs_li : LinearIndependent ℝ (fun i : s ↦ v i) := by
    rw [← hs_coe] at hb_li; exact hb_li
  have hs_card : s.card = k := by
    rw [← finrank_span_image_eq_card hs_li, hs_span_F, hF]
  refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
    fun i hi ↦ hbA (hs_coe ▸ hi), hs_span_F⟩

private lemma face_le_of_forall_mem_of_span_le {ι : Type*} (v : ι → E)
    {F₁ F₂ : (PointedCone.hull ℝ (Set.range v)).Face} {s : Finset ι}
    (hs₂ : ∀ i ∈ s, v i ∈ F₂)
    (hspan : Submodule.span ℝ (F₁ : Set E) ≤ Submodule.span ℝ (v '' (s : Set ι))) :
    F₁ ≤ F₂ := by
  classical
  let C : PointedCone ℝ E := PointedCone.hull ℝ (Set.range v)
  intro y hy
  obtain ⟨c, hc_supp, rfl⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination ℝ).mp (hspan (Submodule.subset_span hy))
  have hc_sub : c.support ⊆ s := Finset.coe_subset.mp ((Finsupp.mem_supported ℝ c).mp hc_supp)
  have hy_eq : Finsupp.linearCombination ℝ v c = ∑ i ∈ s, c i • v i :=
    Finsupp.sum_of_support_subset c hc_sub (fun i r ↦ r • v i) fun i _ ↦ zero_smul ℝ (v i)
  let M : ℝ := 1 + ∑ i ∈ s, |c i|
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i))
  let ε : ℝ := (2 * M)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hcoeff_nonneg : ∀ i ∈ s, 0 ≤ 1 - ε * c i := fun i hi ↦ by
    have hci : c i ≤ M := by
      linarith [(le_abs_self (c i)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) hi)]
    have hmul : ε * c i ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hci hε_pos.le).trans_eq (by dsimp [ε]; field_simp)
    linarith
  have hzC : ∑ i ∈ s, (1 - ε * c i) • v i ∈ C :=
    C.sum_mem fun i hi ↦ C.smul_mem (hcoeff_nonneg i hi) (PointedCone.subset_hull ⟨i, rfl⟩)
  have hcomb : ε • Finsupp.linearCombination ℝ v c + ∑ i ∈ s, (1 - ε * c i) • v i =
      ∑ i ∈ s, v i := by
    rw [hy_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← add_smul]; ring_nf; exact one_smul ℝ (v i)
  exact F₂.isFaceOf.mem_of_smul_add_mem (F₁.isFaceOf.le hy) hzC hε_pos
    (hcomb ▸ F₂.toPointedCone.sum_mem fun i hi ↦ hs₂ i hi)

/-- For any finite family `v : ι → E` in a real vector space, the number of $k$-dimensional faces
of `PointedCone.hull ℝ (Set.range v)` is at most `(Fintype.card ι).choose k`. -/
theorem faceCount_hull_le_choose {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → E) :
    faceCount k (PointedCone.hull ℝ (Set.range v)) ≤ (Fintype.card ι).choose k := by
  let Dom := {F : (PointedCone.hull ℝ (Set.range v)).Face //
    Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = k}
  let φ : Dom → {s : Finset ι // s ∈ Finset.univ.powersetCard k} := fun x ↦
    ⟨Classical.choose (exists_finset_card_span_eq_of_face v x.1 x.2),
      (Classical.choose_spec (exists_finset_card_span_eq_of_face v x.1 x.2)).1⟩
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ by
    have hs_eq : Classical.choose (exists_finset_card_span_eq_of_face v x₁.1 x₁.2) =
        Classical.choose (exists_finset_card_span_eq_of_face v x₂.1 x₂.2) := congrArg Subtype.val h
    obtain ⟨_, hmem₁, hspan₁⟩ :=
      Classical.choose_spec (exists_finset_card_span_eq_of_face v x₁.1 x₁.2)
    obtain ⟨_, hmem₂, hspan₂⟩ :=
      Classical.choose_spec (exists_finset_card_span_eq_of_face v x₂.1 x₂.2)
    rw [← hs_eq] at hmem₂ hspan₂
    exact Subtype.ext (le_antisymm
      (face_le_of_forall_mem_of_span_le v hmem₂ hspan₁.symm.le)
      (face_le_of_forall_mem_of_span_le v hmem₁ hspan₂.symm.le))
  have _ : Finite Dom := Finite.of_injective φ hφ_inj
  rw [faceCount_def]
  exact (Nat.card_le_card_of_injective φ hφ_inj).trans_eq (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ])

/-! ### 2. General-position face characterization and openness -/

/-- For a finite family `v : ι → E` in general position in a real vector space and any subset
`s : Finset ι` with `s.card < Module.finrank ℝ E`, the subcone
`PointedCone.hull ℝ (v '' (s : Set ι))` is a face of `PointedCone.hull ℝ (Set.range v)` if and only
if there exists a linear functional vanishing on `v i` for all `i ∈ s` and strictly positive on
`v j` for all `j ∉ s`. -/
theorem isFaceOf_hull_image_iff_exists_linearMap {ι : Type*} [Finite ι] {v : ι → E}
    {s : Finset ι} (hs : s.card < Module.finrank ℝ E)
    (hgp : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) :
    (PointedCone.hull ℝ (v '' (s : Set ι))).IsFaceOf (PointedCone.hull ℝ (Set.range v)) ↔
      ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j)) := by
  classical
  cases nonempty_fintype ι
  let C : PointedCone ℝ E := PointedCone.hull ℝ (Set.range v)
  let F : PointedCone ℝ E := PointedCone.hull ℝ (v '' (s : Set ι))
  constructor
  · intro hF
    obtain ⟨f, hf_nonneg, hf_zero⟩ :=
      hF.exists_nonneg_linear_zero_iff ⟨Finset.univ.image v, by simp⟩
    refine ⟨f, fun i hi ↦ (hf_zero (v i) (PointedCone.subset_hull ⟨i, rfl⟩)).mpr
      (PointedCone.subset_hull ⟨i, hi, rfl⟩), fun j hj ↦ ?_⟩
    refine lt_of_le_of_ne (hf_nonneg (v j) (PointedCone.subset_hull ⟨j, rfl⟩)) fun hzero ↦ hj ?_
    have hvj_F : v j ∈ F := (hf_zero (v j) (PointedCone.subset_hull ⟨j, rfl⟩)).mp hzero.symm
    let t : Finset ι := insert j s
    have ht_li : LinearIndependent ℝ (fun i : t ↦ v i) :=
      hgp t (by rw [Finset.card_insert_of_notMem hj]; omega)
    have himg : (fun i : t ↦ v i.1) '' {i : t | i.1 ∈ s} = v '' (s : Set ι) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe]
      exact ⟨fun ⟨i, _, his, hvi⟩ ↦ ⟨i, his, hvi⟩,
        fun ⟨i, his, hvi⟩ ↦ ⟨i, Finset.mem_insert_of_mem his, his, hvi⟩⟩
    rw [show F = PointedCone.hull ℝ ((fun i : t ↦ v i.1) '' {i : t | i.1 ∈ s}) by rw [himg]]
      at hvj_F
    exact (PointedCone.apply_mem_hull_image_iff ht_li (j := ⟨j, Finset.mem_insert_self j s⟩)).mp
      hvj_F
  · rintro ⟨f, hf_zero, hf_pos⟩
    have hfC : ∀ x ∈ C, 0 ≤ f x := fun x hx ↦ by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        by_cases hi : i ∈ s
        · simp [hf_zero i hi]
        · exact (hf_pos i hi).le
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
      | smul r x _ hx =>
        rcases r with ⟨r, hr⟩
        change 0 ≤ f (r • x)
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg hr hx
    have hface_ker : (C ⊓ PointedCone.ofSubmodule (LinearMap.ker f)).IsFaceOf C :=
      PointedCone.isFaceOf_inf_ker hfC
    have hinter : Set.range v ∩ ((C ⊓ PointedCone.ofSubmodule (LinearMap.ker f) :
        PointedCone ℝ E) : Set E) = v '' (s : Set ι) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, SetLike.mem_coe, Submodule.mem_inf,
        PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, Set.mem_image]
      constructor
      · rintro ⟨⟨i, rfl⟩, -, hfi⟩
        exact ⟨i, by by_contra hi; linarith [hf_pos i hi], rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, PointedCone.subset_hull ⟨i, rfl⟩, hf_zero i hi⟩
    have heq : C ⊓ PointedCone.ofSubmodule (LinearMap.ker f) = F := by
      rw [hface_ker.eq_hull_inter_of_eq_hull rfl, hinter]
    rwa [heq] at hface_ker

end FaceCount

section GeneralPosition

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- For a finite family `v : ι → E` in general position in a finite-dimensional real vector space
and any $k < \dim_{\mathbb{R}} E$, every $k$-dimensional face of
`PointedCone.hull ℝ (Set.range v)` is generated by a unique $k$-element index subset
`s ∈ Finset.univ.powersetCard k`. -/
theorem existsUnique_mem_powersetCard_eq_hull_of_finrank_span_eq {ι : Type*} [Fintype ι]
    {v : ι → E} {k : ℕ} (hk : k < Module.finrank ℝ E)
    (hgp : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i))
    (F : (PointedCone.hull ℝ (Set.range v)).Face)
    (hF : Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = k) :
    ∃! s : Finset ι, s ∈ Finset.univ.powersetCard k ∧
      F.toPointedCone = PointedCone.hull ℝ (v '' (s : Set ι)) := by
  classical
  let s : Finset ι := Finset.univ.filter fun j ↦ v j ∈ F
  have hs_coe : (s : Set ι) = {j : ι | v j ∈ F} := by ext j; simp [s]
  have hs_hull : F.toPointedCone = PointedCone.hull ℝ (v '' (s : Set ι)) := by
    rw [hs_coe]; exact F.eq_hull_image rfl
  have hs_le_k : s.card ≤ k := by
    by_contra hgt
    push Not at hgt
    obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq hgt
    have ht_li : LinearIndependent ℝ (fun i : t ↦ v i) := hgp t (by omega)
    have ht_sub : v '' (t : Set ι) ⊆ (F : Set E) := by
      rintro _ ⟨i, hit, rfl⟩
      exact (Finset.mem_filter.mp (hts hit)).2
    have hle := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) ht_sub)
    rw [finrank_span_image_eq_card ht_li, ht_card, hF] at hle
    omega
  have hs_card : s.card = k := by
    have hspan_F : Submodule.span ℝ (F : Set E) = Submodule.span ℝ (v '' (s : Set ι)) := by
      rw [hs_coe]; exact span_face_eq_span_image v F
    rw [← finrank_span_image_eq_card (hgp s (hs_le_k.trans hk.le)), ← hspan_F, hF]
  refine ⟨s, ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩, hs_hull⟩, ?_⟩
  rintro s' ⟨hs'_mem, hs'_hull⟩
  have hs'_sub : s' ⊆ s := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
    change v i ∈ F.toPointedCone
    rw [hs'_hull]
    exact PointedCone.subset_hull ⟨i, hi, rfl⟩⟩
  exact Finset.eq_of_subset_of_card_le hs'_sub
    (by rw [(Finset.mem_powersetCard.mp hs'_mem).2, hs_card])

private lemma linearIndependent_mkQ_compl_of_generalPosition {ι : Type*} {v : ι → E}
    {s : Finset ι} (hs : s.card ≤ Module.finrank ℝ E)
    (hgp : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i))
    (t : Finset {j : ι // j ∉ s})
    (ht : t.card ≤ Module.finrank ℝ (E ⧸ Submodule.span ℝ (v '' (s : Set ι)))) :
    LinearIndependent ℝ
      (fun j : t ↦ (Submodule.span ℝ (v '' (s : Set ι))).mkQ (v j.1.1)) := by
  classical
  let W : Submodule ℝ E := Submodule.span ℝ (v '' (s : Set ι))
  change t.card ≤ Module.finrank ℝ (E ⧸ W) at ht
  have hfin_W : Module.finrank ℝ W = s.card := finrank_span_image_eq_card (hgp s hs)
  have hfin_Q : Module.finrank ℝ (E ⧸ W) = Module.finrank ℝ E - s.card := by
    have hq := W.finrank_quotient_add_finrank; omega
  let emb : {j : ι // j ∉ s} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let t' : Finset ι := t.map emb
  have hdisj : Disjoint s t' := Finset.disjoint_right.mpr fun x hx ↦ by
    obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_map.mp hx; exact hj
  have hu_card : (s ∪ t').card ≤ Module.finrank ℝ E := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]; omega
  have hu_li := linearIndependent_iff'.mp (hgp (s ∪ t') hu_card)
  rw [Fintype.linearIndependent_iff]
  intro c hc j₀
  have hmemW : ∑ j : t, c j • v j.1.1 ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa [map_smul] using hc
  obtain ⟨a, ha_supp, ha_eq⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hmemW
  have ha_sub : a.support ⊆ s := Finset.coe_subset.mp ((Finsupp.mem_supported ℝ a).mp ha_supp)
  have ha_sum : ∑ i ∈ s, a i • v i = ∑ j : t, c j • v j.1.1 := by
    rw [← ha_eq, Finsupp.linearCombination_apply]
    exact (Finsupp.sum_of_support_subset a ha_sub (fun i r ↦ r • v i)
      fun i _ ↦ zero_smul ℝ (v i)).symm
  let g : ι → ℝ := fun k ↦ if k ∈ s then -a k else ∑ j : t, if j.1.1 = k then c j else 0
  have hg_t : ∀ j : t, g j.1.1 = c j := fun j ↦ by
    have hsum_eq : (∑ j' : t, if j'.1.1 = j.1.1 then c j' else 0) = c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [show j'.1.1 ≠ j.1.1 from fun heq ↦ hj' (Subtype.ext (Subtype.ext heq))]
      · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
    simp only [g, j.1.2, ↓reduceIte, hsum_eq]
  have hg_sum : ∑ k ∈ s ∪ t', g k • v k = 0 := by
    rw [Finset.sum_union hdisj]
    have hs_part : ∑ k ∈ s, g k • v k = -(∑ i ∈ s, a i • v i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by simp [g, hi]
    have ht_part : ∑ k ∈ t', g k • v k = ∑ j : t, c j • v j.1.1 := by
      rw [Finset.sum_map, ← Finset.sum_coe_sort t]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • v j.1.1) (hg_t j)
    rw [hs_part, ht_part, ha_sum, neg_add_cancel]
  have hg_attach : ∑ k ∈ (s ∪ t').attach, g k.1 • v k.1 = 0 := by
    rwa [Finset.sum_attach (s ∪ t') fun k ↦ g k • v k]
  have hj₀_mem : j₀.1.1 ∈ s ∪ t' :=
    Finset.mem_union_right s (Finset.mem_map.mpr ⟨j₀.1, j₀.2, rfl⟩)
  simpa [hg_t j₀] using
    hu_li Finset.univ (fun k ↦ g k.1) hg_attach ⟨j₀.1.1, hj₀_mem⟩ (Finset.mem_univ _)

/-- For a finite family `v : ι → E` in general position in a finite-dimensional real vector space
and any subset `s : Finset ι` with `s.card < Module.finrank ℝ E`, the subcone
`PointedCone.hull ℝ (v '' (s : Set ι))` is a face of `PointedCone.hull ℝ (Set.range v)` if and only
if the projected vectors `{W.mkQ (v j) : j ∉ s}` generate a proper cone in `E ⧸ W`, where
`W = Submodule.span ℝ (v '' (s : Set ι))`. -/
theorem isFaceOf_hull_image_iff_hull_mkQ_ne_top {ι : Type*} [Finite ι] {v : ι → E}
    {s : Finset ι} (hs : s.card < Module.finrank ℝ E)
    (hgp : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) :
    (PointedCone.hull ℝ (v '' (s : Set ι))).IsFaceOf (PointedCone.hull ℝ (Set.range v)) ↔
      PointedCone.hull ℝ
        (Set.range fun j : {j : ι // j ∉ s} ↦
          (Submodule.span ℝ (v '' (s : Set ι))).mkQ (v j)) ≠ ⊤ := by
  let W : Submodule ℝ E := Submodule.span ℝ (v '' (s : Set ι))
  have hfin_W : Module.finrank ℝ W = s.card := finrank_span_image_eq_card (hgp s hs.le)
  have hd_Q : 1 ≤ Module.finrank ℝ (E ⧸ W) := by
    have hq := W.finrank_quotient_add_finrank; omega
  rw [isFaceOf_hull_image_iff_exists_linearMap hs hgp,
    ProbabilityTheory.hull_range_ne_top_iff_exists_linearMap_pos hd_Q
      (linearIndependent_mkQ_compl_of_generalPosition hs.le hgp)]
  constructor
  · rintro ⟨f, hf_zero, hf_pos⟩
    have hle : W ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hf_zero i hi
    exact ⟨W.liftQ f hle, fun j ↦ by simpa using hf_pos j.1 j.2⟩
  · rintro ⟨g, hg_pos⟩
    refine ⟨g.comp W.mkQ, fun i hi ↦ ?_, fun j hj ↦ hg_pos ⟨j, hj⟩⟩
    simp [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨i, hi, rfl⟩)]

private lemma faceCount_hull_eq_sum_indicator_of_generalPosition {ι : Type*} [Fintype ι]
    {v : ι → E} {k : ℕ} (hk : k < Module.finrank ℝ E)
    (hgp : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) :
    (faceCount k (PointedCone.hull ℝ (Set.range v)) : ℝ) =
      ∑ s ∈ Finset.univ.powersetCard k,
        ({u : ι → E |
          (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ u i)) ∧
            ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (u i) = 0) ∧ (∀ j ∉ s, 0 < f (u j))}).indicator 1 v := by
  classical
  let C : PointedCone ℝ E := PointedCone.hull ℝ (Set.range v)
  let Dom := {F : C.Face // Module.finrank ℝ (Submodule.span ℝ (F : Set E)) = k}
  let S : Finset (Finset ι) :=
    (Finset.univ.powersetCard k).filter fun s ↦ (PointedCone.hull ℝ (v '' (s : Set ι))).IsFaceOf C
  let toS : Dom → {s : Finset ι // s ∈ S} := fun x ↦
    ⟨Classical.choose
        (existsUnique_mem_powersetCard_eq_hull_of_finrank_span_eq hk hgp x.1 x.2).exists,
      by
        obtain ⟨hmem, hhull⟩ := Classical.choose_spec
          (existsUnique_mem_powersetCard_eq_hull_of_finrank_span_eq hk hgp x.1 x.2).exists
        exact Finset.mem_filter.mpr ⟨hmem, hhull ▸ x.1.isFaceOf⟩⟩
  have htoS_inj : Function.Injective toS := fun x₁ x₂ h ↦ by
    obtain ⟨_, hhull₁⟩ := Classical.choose_spec
      (existsUnique_mem_powersetCard_eq_hull_of_finrank_span_eq hk hgp x₁.1 x₁.2).exists
    obtain ⟨_, hhull₂⟩ := Classical.choose_spec
      (existsUnique_mem_powersetCard_eq_hull_of_finrank_span_eq hk hgp x₂.1 x₂.2).exists
    have hcone_eq : x₁.1.toPointedCone = x₂.1.toPointedCone :=
      hhull₁.trans ((congrArg (fun t : Finset ι ↦ PointedCone.hull ℝ (v '' (t : Set ι)))
        (congrArg Subtype.val h)).trans hhull₂.symm)
    exact Subtype.ext (PointedCone.Face.ext fun z ↦ SetLike.ext_iff.mp hcone_eq z)
  let fromS : {s : Finset ι // s ∈ S} → Dom := fun y ↦
    ⟨⟨PointedCone.hull ℝ (v '' (y.1 : Set ι)), (Finset.mem_filter.mp y.2).2⟩, by
      have hcard : y.1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp y.2).1).2
      exact (finrank_span_hull_image_eq_card (hgp y.1 (by omega))).trans hcard⟩
  have hfromS_inj : Function.Injective fromS := fun y₁ y₂ h ↦ by
    have hcone_eq :
        PointedCone.hull ℝ (v '' (y₁.1 : Set ι)) = PointedCone.hull ℝ (v '' (y₂.1 : Set ι)) :=
      congrArg (fun x : Dom ↦ x.1.toPointedCone) h
    have hex := existsUnique_mem_powersetCard_eq_hull_of_finrank_span_eq hk hgp (fromS y₁).1
      (fromS y₁).2
    exact Subtype.ext (hex.unique ⟨(Finset.mem_filter.mp y₁.2).1, rfl⟩
      ⟨(Finset.mem_filter.mp y₂.2).1, hcone_eq⟩)
  have _ : Finite Dom := Finite.of_injective toS htoS_inj
  have hcard : faceCount k C = S.card := by
    rw [faceCount_def, le_antisymm (Nat.card_le_card_of_injective toS htoS_inj)
      (Nat.card_le_card_of_injective fromS hfromS_inj), Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_lt : s.card < Module.finrank ℝ E := (Finset.mem_powersetCard.mp hs).2 ▸ hk
  rw [Set.indicator_apply, Pi.one_apply]
  have hiff : (PointedCone.hull ℝ (v '' (s : Set ι))).IsFaceOf C ↔
      v ∈ {u : ι → E |
        (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ u i)) ∧
          ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (u i) = 0) ∧ (∀ j ∉ s, 0 < f (u j))} := by
    rw [Set.mem_ofPred_eq, isFaceOf_hull_image_iff_exists_linearMap hs_lt hgp]
    exact ⟨fun h ↦ ⟨hgp, h⟩, fun h ↦ h.2⟩
  by_cases h : (PointedCone.hull ℝ (v '' (s : Set ι))).IsFaceOf C
  · have hv := hiff.mp h; simp only [h, hv, ↓reduceIte]
  · have hnv : v ∉ {u : ι → E |
        (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ u i)) ∧
          ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (u i) = 0) ∧ (∀ j ∉ s, 0 < f (u j))} :=
      fun hv ↦ h (hiff.mpr hv)
    simp only [h, hnv, ↓reduceIte]

end GeneralPosition

section Openness

private lemma isOpen_generalPosition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type*) [Finite ι] :
    IsOpen {v : ι → E |
      ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)} := by
  cases nonempty_fintype ι
  have heq : {v : ι → E |
      ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)} =
      ⋂ (t : Finset ι) (_ : t.card ≤ Module.finrank ℝ E),
        {v : ι → E | LinearIndependent ℝ (fun i : t ↦ v i)} := by ext v; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun t ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun i ↦ continuous_apply i.1)

/-- In a finite-dimensional real normed space $E$, for any finite index type $\iota$ and subset
`s : Finset ι` with `s.card < Module.finrank ℝ E`, the set of general-position configurations
`v : ι → E` admitting a linear functional vanishing on `v(s)` and strictly positive outside `s`
is open in `ι → E`. -/
theorem isOpen_generalPosition_and_exists_linearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {s : Finset ι} (hs : s.card < Module.finrank ℝ E) :
    IsOpen {v : ι → E |
      (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
        ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))} := by
  classical
  cases nonempty_fintype ι
  let GP : Set (ι → E) := {v : ι → E |
    ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)}
  have hGP_open : IsOpen GP := isOpen_generalPosition ι
  rw [isOpen_iff_forall_mem_open]
  rintro v₀ ⟨hv₀_gp, f₀, hf₀_zero, hf₀_pos⟩
  by_cases hex_out : ∃ j : ι, j ∉ s
  · obtain ⟨j₀, hj₀⟩ := hex_out
    have hfv₀_pos : 0 < f₀ (v₀ j₀) := hf₀_pos j₀ hj₀
    let K : Submodule ℝ E := LinearMap.ker f₀
    let w₀ : s → K := fun i ↦ ⟨v₀ i.1, hf₀_zero i.1 i.2⟩
    have hw₀_li : LinearIndependent ℝ w₀ :=
      LinearIndependent.of_comp K.subtype (hv₀_gp s hs.le)
    let W₀ : Submodule ℝ K := Submodule.span ℝ (Set.range w₀)
    obtain ⟨Q, hQ⟩ := W₀.exists_isCompl
    let bW₀ : Module.Basis s ℝ W₀ := Module.Basis.span hw₀_li
    let bQ : Module.Basis (Fin (Module.finrank ℝ Q)) ℝ Q := Module.finBasis ℝ Q
    let bK : Module.Basis (s ⊕ Fin (Module.finrank ℝ Q)) ℝ K :=
      (bW₀.prod bQ).map (Submodule.prodEquivOfIsCompl W₀ Q hQ)
    have hbK_inl : ∀ i : s, (bK (Sum.inl i) : E) = v₀ i.1 := fun i ↦
      congrArg Subtype.val ((by simp [bK] : (bK (Sum.inl i) : K) = (bW₀ i : K)).trans
        (Module.Basis.coe_span_apply hw₀_li i))
    let u_star : E := (f₀ (v₀ j₀))⁻¹ • v₀ j₀
    have hfu_star : f₀ u_star = 1 := by simp [u_star, inv_mul_cancel₀ hfv₀_pos.ne']
    let κ := (s ⊕ Fin (Module.finrank ℝ Q)) ⊕ Unit
    let e₀ : κ → E := Sum.elim (fun q ↦ (bK q : E)) (fun _ ↦ u_star)
    have he₀_li : LinearIndependent ℝ e₀ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      have hf_sum : f₀ (∑ q : κ, c q • e₀ q) = 0 := by rw [hc, map_zero]
      rw [map_sum, Fintype.sum_sum_type] at hf_sum
      have hf_inl : ∑ q : s ⊕ Fin (Module.finrank ℝ Q), f₀ (c (Sum.inl q) • e₀ (Sum.inl q)) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          simp only [e₀, Sum.elim_inl, map_smul, smul_eq_mul]
          rw [(bK q).2, mul_zero]
      have hf_inr : ∑ u : Unit, f₀ (c (Sum.inr u) • e₀ (Sum.inr u)) = c (Sum.inr ()) := by
        simp [e₀, hfu_star]
      have hc_inr : c (Sum.inr ()) = 0 := by linarith
      rcases p with q | ⟨⟩
      · refine Fintype.linearIndependent_iff.mp bK.linearIndependent
          (fun q' ↦ c (Sum.inl q')) ?_ q
        apply K.subtype_injective
        rw [map_zero, map_sum]
        rw [Fintype.sum_sum_type, show ∑ u : Unit, c (Sum.inr u) • e₀ (Sum.inr u) = 0 by
          simp [hc_inr], add_zero] at hc
        simpa [e₀] using hc
      · exact hc_inr
    have he₀_span : ⊤ ≤ Submodule.span ℝ (Set.range e₀) := fun x _ ↦ by
      have hxK : x - f₀ x • u_star ∈ K := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hfu_star, smul_eq_mul, mul_one, sub_self]
      have hxK_span : (⟨x - f₀ x • u_star, hxK⟩ : K) ∈ Submodule.span ℝ (Set.range bK) := by
        rw [bK.span_eq]; trivial
      have himg := Submodule.mem_map_of_mem (f := K.subtype) hxK_span
      rw [Submodule.map_span, ← Set.range_comp] at himg
      have hx_sub_span : x - f₀ x • u_star ∈ Submodule.span ℝ (Set.range e₀) := by
        refine Submodule.span_mono ?_ himg
        rintro _ ⟨q, rfl⟩
        exact ⟨Sum.inl q, rfl⟩
      have hu_span : f₀ x • u_star ∈ Submodule.span ℝ (Set.range e₀) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩)
      simpa using Submodule.add_mem _ hx_sub_span hu_span
    let bE : Module.Basis κ ℝ E := Module.Basis.mk he₀_li he₀_span
    have hbE_eq : ∀ p : κ, bE p = e₀ p := Module.Basis.mk_apply he₀_li he₀_span
    let frame₀ : (ι → E) → κ → E := fun v ↦
      Sum.elim (Sum.elim (fun i : s ↦ v i.1) (fun r ↦ (bK (Sum.inr r) : E))) (fun _ ↦ 0)
    let D : (ι → E) → E →ₗ[ℝ] ℝ := fun v ↦
      bE.det.toMultilinearMap.toLinearMap (frame₀ v) (Sum.inr ())
    have hD_zero : ∀ (v : ι → E) (i : ι), i ∈ s → D v (v i) = 0 := fun v i hi ↦
      bE.det.map_eq_zero_of_eq _ (i := Sum.inl (Sum.inl ⟨i, hi⟩)) (j := Sum.inr ())
        (by simp [frame₀]) (by simp)
    have hD_v₀ : D v₀ = f₀ := bE.ext fun p ↦ by
      rw [hbE_eq]
      rcases p with (i | r) | ⟨⟩
      · simp only [e₀, Sum.elim_inl, hbK_inl, hD_zero v₀ i.1 i.2, hf₀_zero i.1 i.2]
      · simp only [e₀, Sum.elim_inl]
        rw [(bK (Sum.inr r)).2]
        exact bE.det.map_eq_zero_of_eq _ (i := Sum.inl (Sum.inr r)) (j := Sum.inr ())
          (by simp [frame₀]) (by simp)
      · simp only [e₀, Sum.elim_inr, hfu_star]
        have hupd : Function.update (frame₀ v₀) (Sum.inr ()) u_star = bE := by
          ext q; rw [hbE_eq]; rcases q with (i | r) | ⟨⟩ <;> simp [frame₀, e₀, hbK_inl]
        exact (congrArg bE.det hupd).trans bE.det_self
    have hD_cont : ∀ j : ι, Continuous (fun v : ι → E ↦ D v (v j)) := fun j ↦ by
      let coord : E →L[ℝ] (κ → ℝ) := bE.equivFun.toLinearMap.toContinuousLinearMap
      change Continuous fun v : ι → E ↦
        Matrix.det fun p q : κ ↦ coord (Function.update (frame₀ v) (Sum.inr ()) (v j) q) p
      refine Continuous.matrix_det (continuous_pi fun p ↦ continuous_pi fun q ↦
        (continuous_apply p).comp (coord.continuous.comp ?_))
      rcases q with (i | r) | ⟨⟩
      · simpa [frame₀] using continuous_apply i.1
      · simpa [frame₀] using continuous_const
      · simpa [frame₀] using continuous_apply j
    refine ⟨GP ∩ ⋂ j ∈ Finset.univ.filter (· ∉ s), {v : ι → E | 0 < D v (v j)},
      fun v ⟨hv_gp, hv_pos⟩ ↦ ⟨hv_gp, D v, hD_zero v, fun j hj ↦
        Set.mem_iInter₂.mp hv_pos j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩,
      hGP_open.inter (isOpen_biInter_finset fun j _ ↦ isOpen_Ioi.preimage (hD_cont j)),
      ⟨hv₀_gp, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩⟩
    change 0 < D v₀ (v₀ j); rw [hD_v₀]; exact hf₀_pos j (Finset.mem_filter.mp hj).2
  · push Not at hex_out
    exact ⟨GP, fun v hv ↦ ⟨hv, 0, fun _ _ ↦ rfl, fun j hj ↦ absurd (hex_out j) hj⟩,
      hGP_open, hv₀_gp⟩

end Openness

end PaperLib.PointedCone

/-! ### 3. Expected face numbers of random cones: Donoho–Tanner and Cover–Efron theorems -/

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory.Measure

section PiHelpers

private lemma hasLaw_pi_of_iIndepFun {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Measure E} {X : ι → Ω → E}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : ι ↦ φ) P := by
  have hmX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hlaw i).aemeasurable
  refine ⟨aemeasurable_pi_iff.mpr hmX, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmX).mp hindep]
  exact congrArg Measure.pi (funext fun i ↦ (hlaw i).map_eq)

private lemma iIndepFun_eval_pi {E : Type*} [MeasurableSpace E] (ι : Type*) [Fintype ι]
    (φ : Measure E) [IsProbabilityMeasure φ] :
    iIndepFun (fun (i : ι) (v : ι → E) ↦ v i) (Measure.pi fun _ : ι ↦ φ) :=
  iIndepFun_pi (μ := fun _ : ι ↦ φ) (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id

private lemma hasLaw_eval_pi {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    (φ : Measure E) [IsProbabilityMeasure φ] (i : ι) :
    HasLaw (fun v : ι → E ↦ v i) φ (Measure.pi fun _ : ι ↦ φ) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : ι ↦ φ) i).map_eq⟩

end PiHelpers

section IntegrableAndNeighborliness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {φ : Measure E} [IsProbabilityMeasure φ] [IsHyperplaneDiffuse φ]

private lemma ae_faceCount_hull_eq_sum_indicator {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    {k : ℕ} (hk : k < Module.finrank ℝ E)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    (fun ω ↦ (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ s ∈ Finset.univ.powersetCard k,
        ({u : ι → E |
          (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ u i)) ∧
            ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (u i) = 0) ∧ (∀ j ∉ s, 0 < f (u j))}).indicator
          1 (X · ω) := by
  filter_upwards [ae_linearIndependent_of_isHyperplaneDiffuse hindep hlaw] with ω hω
  exact PointedCone.faceCount_hull_eq_sum_indicator_of_generalPosition hk hω

/-- For independent random vectors `X i` in a finite-dimensional real normed space with a common
hyperplane-diffuse law `φ` and any $k < \dim_{\mathbb{R}} E$, the real-valued $k$-face count
`ω ↦ (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)` is `P`-integrable. -/
theorem integrable_faceCount_hull {ι : Type*} [Finite ι] {X : ι → Ω → E} {k : ℕ}
    (hk : k < Module.finrank ℝ E) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    Integrable
      (fun ω ↦ (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)) P := by
  cases nonempty_fintype ι
  have hX_law := hasLaw_pi_of_iIndepFun hindep hlaw
  let U : Finset ι → Set (ι → E) := fun s ↦
    {u : ι → E |
      (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ u i)) ∧
        ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (u i) = 0) ∧ (∀ j ∉ s, 0 < f (u j))}
  let g : (ι → E) → ℝ := fun u ↦ ∑ s ∈ Finset.univ.powersetCard k, (U s).indicator 1 u
  have hg_int : Integrable g (Measure.pi fun _ : ι ↦ φ) := by
    refine integrable_finsetSum _ fun s hs ↦ (integrable_const (1 : ℝ)).indicator ?_
    have hs_lt : s.card < Module.finrank ℝ E := (Finset.mem_powersetCard.mp hs).2 ▸ hk
    exact (PointedCone.isOpen_generalPosition_and_exists_linearMap hs_lt).measurableSet
  exact (hX_law.integrable_fun_comp hg_int).congr
    (ae_faceCount_hull_eq_sum_indicator hk hindep hlaw).symm

/-- **Markov / Boole $k$-neighborliness inequality**: for independent random vectors `X i` in a
finite-dimensional real normed space with a common hyperplane-diffuse law `φ` and any
$k < \dim_{\mathbb{R}} E$, the probability that `PointedCone.hull ℝ (Set.range (X · ω))` achieves
the maximal possible $k$-face count $\binom{N}{k}$ satisfies
$1 - (\binom{N}{k} - \mathbb{E}[f_k(C)]) \le \mathbb{P}(f_k(C) = \binom{N}{k})$. -/
theorem one_sub_choose_sub_integral_le_measureReal_faceCount_eq_choose {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} {k : ℕ} (hk : k < Module.finrank ℝ E)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    1 - (((Fintype.card ι).choose k : ℝ) -
        ∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P) ≤
      P.real {ω | PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) =
        (Fintype.card ι).choose k} := by
  let M : ℕ := (Fintype.card ι).choose k
  let f : Ω → ℝ := fun ω ↦ (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
  have hf_int : Integrable f P := integrable_faceCount_hull hk hindep hlaw
  let E_max : Set Ω :=
    {ω | PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) = M}
  have hE_nullmeas : NullMeasurableSet E_max P := by
    have hE_eq : E_max = f ⁻¹' {(M : ℝ)} := by ext ω; simp [E_max, f]
    rw [hE_eq]
    exact hf_int.aestronglyMeasurable.aemeasurable.nullMeasurable (measurableSet_singleton (M : ℝ))
  have hnonneg : ∀ ω : Ω, 0 ≤ (M : ℝ) - f ω := fun ω ↦
    sub_nonneg.mpr (Nat.cast_le.mpr (PointedCone.faceCount_hull_le_choose k (X · ω)))
  have hon_compl : ∀ ω ∈ E_maxᶜ, (1 : ℝ) ≤ (M : ℝ) - f ω := fun ω hω ↦ by
    have hlt : PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) + 1 ≤ M :=
      Nat.succ_le_of_lt (lt_of_le_of_ne (PointedCone.faceCount_hull_le_choose k (X · ω)) hω)
    have hreal : f ω + 1 ≤ (M : ℝ) := by dsimp only [f]; exact_mod_cast hlt
    linarith
  have hsub_int : Integrable (fun ω ↦ (M : ℝ) - f ω) P := (integrable_const (M : ℝ)).sub hf_int
  have hle_int : P.real E_maxᶜ ≤ (M : ℝ) - ∫ ω, f ω ∂P :=
    calc
      P.real E_maxᶜ = ∫ _ in E_maxᶜ, (1 : ℝ) ∂P := setIntegral_one_eq_measureReal.symm
      _ ≤ ∫ ω in E_maxᶜ, ((M : ℝ) - f ω) ∂P :=
        integral_mono_ae integrableOn_const hsub_int.integrableOn
          ((ae_restrict_iff'₀ hE_nullmeas.compl).mpr (Filter.Eventually.of_forall hon_compl))
      _ ≤ ∫ ω, ((M : ℝ) - f ω) ∂P :=
        setIntegral_le_integral hsub_int (Filter.Eventually.of_forall hnonneg)
      _ = (M : ℝ) - ∫ ω, f ω ∂P := by
        rw [integral_sub (integrable_const (M : ℝ)) hf_int, integral_const, probReal_univ, one_smul]
  linarith [probReal_compl_eq_one_sub₀ hE_nullmeas]

/-- For independent random vectors `X i` in a finite-dimensional real normed space with a common
hyperplane-diffuse law `φ` and any $k < \dim_{\mathbb{R}} E$, the $k$-face count is integrable with
respect to the conditional measure `P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}]`. -/
theorem integrable_cond_faceCount_hull {ι : Type*} [Finite ι] {X : ι → Ω → E} {k : ℕ}
    (hk : k < Module.finrank ℝ E) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    Integrable
      (fun ω ↦ (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ))
      (P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}]) := by
  let S : Set Ω := {ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}
  have hf := integrable_faceCount_hull hk hindep hlaw
  rcases eq_or_ne (P S) 0 with h0 | hne
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
    exact integrable_zero_measure
  · exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne)

end IntegrableAndNeighborliness

private lemma hull_mkQ_ne_top_congr {E : Type*} [AddCommGroup E] [Module ℝ E] {α : Type*}
    {W₁ W₂ : Submodule ℝ E} (hW : W₁ = W₂) {f₁ f₂ : α → E} (hf : f₁ = f₂) :
    (PointedCone.hull ℝ (Set.range fun j : α ↦ W₁.mkQ (f₁ j)) ≠ ⊤) ↔
      (PointedCone.hull ℝ (Set.range fun j : α ↦ W₂.mkQ (f₂ j)) ≠ ⊤) := by
  subst hW; subst hf; rfl

private lemma piEquivPiSubtypeProd_symm_mem_iff_hull_mkQ_ne_top
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {ι : Type*} [Finite ι] {s : Finset ι} [DecidablePred (· ∈ s)]
    (hs : s.card < Module.finrank ℝ E) (u : s → E) (w : {i : ι // i ∉ s} → E)
    (hw_gp : ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E →
      LinearIndependent ℝ (fun i : t ↦
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w) i)) :
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w) ∈
        {v : ι → E |
          (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
            ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}) ↔
      PointedCone.hull ℝ
        (Set.range fun j : {i : ι // i ∉ s} ↦
          (Submodule.span ℝ (Set.range u)).mkQ (w j)) ≠ ⊤ := by
  let v : ι → E := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w)
  have hv_in : ∀ i : s, v i.1 = u i := fun i ↦ by simp [v, i.2]
  have hv_out : ∀ j : {i : ι // i ∉ s}, v j.1 = w j := fun j ↦ by
    have hnot : j.1 ∉ s := j.2; simp [v, hnot]
  have hv_img : v '' (s : Set ι) = Set.range u := by
    ext x
    exact ⟨fun ⟨i, hi, hvi⟩ ↦ ⟨⟨i, hi⟩, (hv_in ⟨i, hi⟩).symm.trans hvi⟩,
      fun ⟨i, hui⟩ ↦ ⟨i.1, i.2, (hv_in i).trans hui⟩⟩
  have hW_eq : Submodule.span ℝ (v '' (s : Set ι)) = Submodule.span ℝ (Set.range u) :=
    congrArg (Submodule.span ℝ) hv_img
  have hface_iff :=
    (PointedCone.isFaceOf_hull_image_iff_exists_linearMap (v := v) hs hw_gp).symm.trans
      (PointedCone.isFaceOf_hull_image_iff_hull_mkQ_ne_top (v := v) hs hw_gp)
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hf⟩ ↦ (hull_mkQ_ne_top_congr hW_eq (funext hv_out)).mp (hface_iff.mp hf),
    fun hne ↦ ⟨hw_gp, hface_iff.mpr ((hull_mkQ_ne_top_congr hW_eq (funext hv_out)).mpr hne)⟩⟩

private lemma measureReal_slice_eq_wendelProb
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ : Measure E} [IsProbabilityMeasure φ]
    [φ.IsNegInvariant] [IsHyperplaneDiffuse φ] {ι : Type*} [Fintype ι]
    {s : Finset ι} [DecidablePred (· ∈ s)] (hs : s.card < Module.finrank ℝ E)
    {u : s → E} (hu_li : LinearIndependent ℝ u)
    (hu_gp : ∀ᵐ w ∂(Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ),
      ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E →
        LinearIndependent ℝ (fun i : t ↦
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w) i)) :
    (Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ).real
        {w | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w) ∈
          {v : ι → E |
            (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
              ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}} =
      wendelProb (Module.finrank ℝ E - s.card) (Fintype.card ι - s.card) := by
  let W_u : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have _ : IsClosed (W_u : Set E) := W_u.isClosed_of_finiteDimensional
  have _ : BorelSpace (E ⧸ W_u) := borelSpace_quotient W_u
  have hfin_Wu : Module.finrank ℝ W_u = s.card := by
    rw [finrank_span_eq_card hu_li, Fintype.card_coe]
  have hfin_Qu : Module.finrank ℝ (E ⧸ W_u) = Module.finrank ℝ E - s.card := by
    have hq := W_u.finrank_quotient_add_finrank; omega
  have hd_Qu : 1 ≤ Module.finrank ℝ (E ⧸ W_u) := by omega
  let Z : {i : ι // i ∉ s} → ({i : ι // i ∉ s} → E) → E ⧸ W_u := fun j w ↦ W_u.mkQ (w j)
  have hmeas_mkQ : Measurable (W_u.mkQ : E → E ⧸ W_u) := measurable_quotient_mk''
  have hindep_Z : iIndepFun Z (Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ) :=
    (iIndepFun_eval_pi {i : ι // i ∉ s} φ).comp (fun _ ↦ W_u.mkQ) (fun _ ↦ hmeas_mkQ)
  have hlaw_Z : ∀ j : {i : ι // i ∉ s},
      HasLaw (Z j) (φ.map W_u.mkQ) (Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ) := fun j ↦
    HasLaw.comp ⟨hmeas_mkQ.aemeasurable, rfl⟩ (hasLaw_eval_pi φ j)
  have hae_Au :
      ({w | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w) ∈
        {v : ι → E |
          (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
            ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}} :
        Set ({i : ι // i ∉ s} → E)) =ᵐ[Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ]
      {w | PointedCone.hull ℝ (Set.range (Z · w)) ≠ ⊤} := by
    filter_upwards [hu_gp] with w hw_gp
    exact piEquivPiSubtypeProd_symm_mem_iff_hull_mkQ_ne_top hs u w hw_gp
  have hcard_c : Fintype.card {i : ι // i ∉ s} = Fintype.card ι - s.card := by
    classical
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ Finset.mem_compl.symm),
      Fintype.card_coe, Finset.card_compl]
  rw [measureReal_congr hae_Au,
    measureReal_hull_ne_top_eq_wendelProb hd_Qu hindep_Z hlaw_Z, hfin_Qu, hcard_c]

private lemma measureReal_pi_generalPosition_and_exists_linearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ : Measure E} [IsProbabilityMeasure φ]
    [φ.IsNegInvariant] [IsHyperplaneDiffuse φ] {ι : Type*} [Fintype ι]
    {s : Finset ι} (hs : s.card < Module.finrank ℝ E) :
    (Measure.pi fun _ : ι ↦ φ).real
        {v : ι → E |
          (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
            ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))} =
      wendelProb (Module.finrank ℝ E - s.card) (Fintype.card ι - s.card) := by
  classical
  have hGP_open : IsOpen {v : ι → E |
      ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)} :=
    PointedCone.isOpen_generalPosition ι
  have hU_open : IsOpen {v : ι → E |
      (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
        ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))} :=
    PointedCone.isOpen_generalPosition_and_exists_linearMap hs
  have hmp : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)) (Measure.pi fun _ : ι ↦ φ)
      ((Measure.pi fun _ : Subtype (· ∈ s) ↦ φ).prod
        (Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ)) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ φ) (· ∈ s)
  have hindep_all : iIndepFun (fun (i : ι) (v : ι → E) ↦ v i) (Measure.pi fun _ : ι ↦ φ) :=
    iIndepFun_pi (μ := fun _ : ι ↦ φ) (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hlaw_all : ∀ i : ι, HasLaw (fun v : ι → E ↦ v i) φ (Measure.pi fun _ : ι ↦ φ) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : ι ↦ φ) i).map_eq⟩
  have hae_gp_all := ae_linearIndependent_of_isHyperplaneDiffuse hindep_all hlaw_all
  have hmeas_gp : Measurable fun v : ι → E ↦
      ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i) :=
    measurableSet_setOfPred.mp hGP_open.measurableSet
  have hae_gp_prod := (hmp.symm.hasLaw.ae_iff hmeas_gp).mpr hae_gp_all
  have hmeas_gp_prod : MeasurableSet {q : (Subtype (· ∈ s) → E) × ({i : ι // i ∉ s} → E) |
      ∀ t : Finset ι, t.card ≤ Module.finrank ℝ E →
        LinearIndependent ℝ (fun i : t ↦
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm q i)} :=
    hGP_open.measurableSet.preimage
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm.measurable
  have hae_gp_slice := (Measure.ae_prod_iff_ae_ae hmeas_gp_prod).mp hae_gp_prod
  have hindep_s :
      iIndepFun (fun (i : Subtype (· ∈ s)) (u : Subtype (· ∈ s) → E) ↦ u i)
        (Measure.pi fun _ : Subtype (· ∈ s) ↦ φ) :=
    iIndepFun_pi (μ := fun _ : Subtype (· ∈ s) ↦ φ) (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hlaw_s : ∀ i : Subtype (· ∈ s),
      HasLaw (fun u : Subtype (· ∈ s) → E ↦ u i) φ (Measure.pi fun _ : Subtype (· ∈ s) ↦ φ) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Subtype (· ∈ s) ↦ φ) i).map_eq⟩
  have hae_li_u : ∀ᵐ u ∂(Measure.pi fun _ : Subtype (· ∈ s) ↦ φ), LinearIndependent ℝ u := by
    filter_upwards [ae_linearIndependent_of_isHyperplaneDiffuse hindep_s hlaw_s] with u hu
    have hcard_univ : (Finset.univ : Finset (Subtype (· ∈ s))).card ≤ Module.finrank ℝ E := by
      rw [Finset.card_univ, Fintype.card_of_subtype s fun _ ↦ Iff.rfl]; exact hs.le
    exact (linearIndependent_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ)).mp
      (hu Finset.univ hcard_univ)
  have hf_prod_int :
      Integrable
        (fun q : (Subtype (· ∈ s) → E) × ({i : ι // i ∉ s} → E) ↦
          ({v : ι → E |
            (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
              ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}).indicator
            (1 : (ι → E) → ℝ)
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm q))
        ((Measure.pi fun _ : Subtype (· ∈ s) ↦ φ).prod
          (Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ)) :=
    (integrable_const (1 : ℝ)).indicator (hU_open.measurableSet.preimage
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm.measurable)
  have hslice_eq : ∀ᵐ u ∂(Measure.pi fun _ : Subtype (· ∈ s) ↦ φ),
      (∫ w,
          ({v : ι → E |
            (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
              ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}).indicator
            (1 : (ι → E) → ℝ)
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w))
          ∂(Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ)) =
        wendelProb (Module.finrank ℝ E - s.card) (Fintype.card ι - s.card) := by
    filter_upwards [hae_li_u, hae_gp_slice] with u hu_li hu_gp
    have hAu_meas :
        MeasurableSet {w : {i : ι // i ∉ s} → E |
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w) ∈
            {v : ι → E |
              (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E →
                LinearIndependent ℝ (fun i : t ↦ v i)) ∧
                ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}} :=
      (hU_open.measurableSet.preimage
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm.measurable).preimage
        measurable_prodMk_left
    change (∫ w,
      ({w' : {i : ι // i ∉ s} → E |
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm (u, w') ∈
          {v : ι → E |
            (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
              ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}}).indicator 1 w
        ∂(Measure.pi fun _ : {i : ι // i ∉ s} ↦ φ)) = _
    rw [integral_indicator_one hAu_meas]
    exact measureReal_slice_eq_wendelProb hs hu_li hu_gp
  rw [← integral_indicator_one hU_open.measurableSet,
    ← hmp.symm.integral_comp'
      (f := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) (· ∈ s)).symm)
      (g := ({v : ι → E |
        (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ v i)) ∧
          ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (v i) = 0) ∧ (∀ j ∉ s, 0 < f (v j))}).indicator
        (1 : (ι → E) → ℝ)),
    integral_prod _ hf_prod_int, integral_congr_ae hslice_eq, integral_const, probReal_univ,
    one_smul]

section ExpectedFaceNumbers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {φ : Measure E} [IsProbabilityMeasure φ] [φ.IsNegInvariant]
  [IsHyperplaneDiffuse φ]

/-- **Donoho–Tanner expected face number theorem**: for independent random vectors
$X_i$ ($i \in \iota$) in a finite-dimensional real normed space $E$ with negation-invariant
hyperplane-diffuse law $\varphi$ and any $k < \dim_{\mathbb{R}} E$,
$\mathbb{E}[f_k(\mathrm{pos}\{X_i\}_{i \in \iota})] =
\binom{|\iota|}{k} P_{\dim E - k, |\iota| - k}$. -/
theorem integral_faceCount_hull_eq_choose_mul_wendelProb {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} {k : ℕ} (hk : k < Module.finrank ℝ E)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    ∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P =
      ((Fintype.card ι).choose k : ℝ) *
        wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k) := by
  have hX_law := hasLaw_pi_of_iIndepFun hindep hlaw
  let U : Finset ι → Set (ι → E) := fun s ↦
    {u : ι → E |
      (∀ t : Finset ι, t.card ≤ Module.finrank ℝ E → LinearIndependent ℝ (fun i : t ↦ u i)) ∧
        ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ s, f (u i) = 0) ∧ (∀ j ∉ s, 0 < f (u j))}
  let g : (ι → E) → ℝ := fun u ↦ ∑ s ∈ Finset.univ.powersetCard k, (U s).indicator 1 u
  have hg_meas : Measurable g := Finset.measurable_sum _ fun s hs ↦ by
    have hs_lt : s.card < Module.finrank ℝ E := (Finset.mem_powersetCard.mp hs).2 ▸ hk
    exact measurable_const.indicator
      (PointedCone.isOpen_generalPosition_and_exists_linearMap hs_lt).measurableSet
  rw [integral_congr_ae (ae_faceCount_hull_eq_sum_indicator hk hindep hlaw)]
  change ∫ ω, (g ∘ fun ω' i ↦ X i ω') ω ∂P = _
  rw [hX_law.integral_comp hg_meas.aestronglyMeasurable]
  dsimp only [g]
  rw [integral_finsetSum _ fun s hs ↦ by
    have hs_lt : s.card < Module.finrank ℝ E := (Finset.mem_powersetCard.mp hs).2 ▸ hk
    exact (integrable_const (1 : ℝ)).indicator
      (PointedCone.isOpen_generalPosition_and_exists_linearMap hs_lt).measurableSet]
  have hterm : ∀ s ∈ Finset.univ.powersetCard k,
      (∫ u, (U s).indicator (1 : (ι → E) → ℝ) u ∂(Measure.pi fun _ : ι ↦ φ)) =
        wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k) := fun s hs ↦ by
    have hs_card : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hs_lt : s.card < Module.finrank ℝ E := hs_card ▸ hk
    rw [integral_indicator_one
      (PointedCone.isOpen_generalPosition_and_exists_linearMap hs_lt).measurableSet,
      measureReal_pi_generalPosition_and_exists_linearMap (φ := φ) hs_lt, hs_card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul]

/-- Normalized Donoho–Tanner identity: for $k < \dim_{\mathbb{R}} E$ and $k \le |\iota|$, dividing
the expected $k$-face count by $\binom{|\iota|}{k}$ gives $P_{\dim E - k, |\iota| - k}$. -/
theorem integral_faceCount_hull_div_choose_eq_wendelProb {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} {k : ℕ} (hk : k < Module.finrank ℝ E) (hkN : k ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    (∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P) /
        ((Fintype.card ι).choose k : ℝ) =
      wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k) := by
  rw [integral_faceCount_hull_eq_choose_mul_wendelProb hk hindep hlaw,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')]

/-- When $\dim_{\mathbb{R}} E \ge 1$, the event that independent symmetric hyperplane-diffuse
random vectors generate a proper cone has positive probability, so conditioning `P` on
`{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}` yields a probability measure. -/
theorem isProbabilityMeasure_cond_hull_ne_top {ι : Type*} [Finite ι] {X : ι → Ω → E}
    (hd : 1 ≤ Module.finrank ℝ E) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    IsProbabilityMeasure (P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}]) := by
  cases nonempty_fintype ι
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ ?_
  have hreal : P.real {ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤} = 0 := by
    simp [measureReal_def, h0]
  rw [measureReal_hull_ne_top_eq_wendelProb hd hindep hlaw] at hreal
  linarith [wendelProb_pos (N := Fintype.card ι) hd]

/-- **Cover–Efron conditional expected face number theorem (1967)**: for independent random vectors
$X_i$ ($i \in \iota$) in $E$ with negation-invariant hyperplane-diffuse law $\varphi$ and any
$k < \dim_{\mathbb{R}} E$, the conditional expectation of $f_k(\mathrm{pos}\{X_i\}_{i \in \iota})$
given properness equals $\binom{|\iota|}{k} P_{\dim E - k, |\iota| - k} / P_{\dim E, |\iota|}$. -/
theorem integral_cond_faceCount_hull_eq_choose_mul_wendelProb_div {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} {k : ℕ} (hk : k < Module.finrank ℝ E)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    ∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
        ∂(P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}]) =
      ((Fintype.card ι).choose k : ℝ) *
        (wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k) /
          wendelProb (Module.finrank ℝ E) (Fintype.card ι)) := by
  let S : Set Ω := {ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}
  let f : Ω → ℝ := fun ω ↦ (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
  have hcond_eq : ∫ ω, f ω ∂(P[|S]) = (P.real S)⁻¹ * ∫ ω in S, f ω ∂P := by
    change ∫ ω, f ω ∂((P S)⁻¹ • P.restrict S) = _
    rw [← setAverage_eq' P f S, setAverage_eq P f S, smul_eq_mul]
  have hcompl_zero : ∀ ω, ω ∉ S → f ω = 0 := fun ω hω ↦ by
    simp [f, not_ne_iff.mp hω, PointedCone.faceCount_top_eq_zero hk.ne]
  rw [hcond_eq, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
    measureReal_hull_ne_top_eq_wendelProb (by omega) hindep hlaw,
    integral_faceCount_hull_eq_choose_mul_wendelProb hk hindep hlaw]
  ring

/-- Normalized Cover–Efron identity: for $k < \dim_{\mathbb{R}} E$ and $k \le |\iota|$, dividing
the conditional expected $k$-face count by $\binom{|\iota|}{k}$ gives
$P_{\dim E - k, |\iota| - k} / P_{\dim E, |\iota|}$. -/
theorem integral_cond_faceCount_hull_div_choose_eq_wendelProb_div {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} {k : ℕ} (hk : k < Module.finrank ℝ E) (hkN : k ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    (∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
        ∂(P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}])) /
        ((Fintype.card ι).choose k : ℝ) =
      wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k) /
        wendelProb (Module.finrank ℝ E) (Fintype.card ι) := by
  rw [integral_cond_faceCount_hull_eq_choose_mul_wendelProb_div hk hindep hlaw,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')]

/-- **Explicit Donoho–Tanner $k$-neighborliness tail bound**: for
$k < \dim_{\mathbb{R}} E \le |\iota|$, the probability that $\mathrm{pos}\{X_i\}_{i \in \iota}$
achieves the full $\binom{|\iota|}{k}$ $k$-skeleton is bounded below by
$1 - \binom{|\iota|}{k} P_{|\iota| - \dim E, |\iota| - k}$. -/
theorem one_sub_choose_mul_wendelProb_le_measureReal_faceCount_eq_choose {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} {k : ℕ} (hk : k < Module.finrank ℝ E)
    (hdN : Module.finrank ℝ E ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    1 - ((Fintype.card ι).choose k : ℝ) *
        wendelProb (Fintype.card ι - Module.finrank ℝ E) (Fintype.card ι - k) ≤
      P.real {ω | PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) =
        (Fintype.card ι).choose k} := by
  have hmarkov := one_sub_choose_sub_integral_le_measureReal_faceCount_eq_choose hk hindep hlaw
  rw [integral_faceCount_hull_eq_choose_mul_wendelProb hk hindep hlaw] at hmarkov
  have hdual := wendelProb_add_wendelProb_sub (d := Module.finrank ℝ E - k)
    (N := Fintype.card ι - k) (by omega) (by omega)
  rw [show Fintype.card ι - k - (Module.finrank ℝ E - k) = Fintype.card ι - Module.finrank ℝ E
    by omega] at hdual
  have hrew : ((Fintype.card ι).choose k : ℝ) -
      ((Fintype.card ι).choose k : ℝ) * wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k) =
      ((Fintype.card ι).choose k : ℝ) *
        wendelProb (Fintype.card ι - Module.finrank ℝ E) (Fintype.card ι - k) := by
    calc
      ((Fintype.card ι).choose k : ℝ) -
          ((Fintype.card ι).choose k : ℝ) *
            wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k)
        = ((Fintype.card ι).choose k : ℝ) *
            (1 - wendelProb (Module.finrank ℝ E - k) (Fintype.card ι - k)) := by ring
      _ = ((Fintype.card ι).choose k : ℝ) *
            wendelProb (Fintype.card ι - Module.finrank ℝ E) (Fintype.card ι - k) := by
          congr 1; linarith
  linarith

/-- Expected facet count ($k = \dim_{\mathbb{R}} E - 1$) of a Donoho–Tanner random cone when
$2 \le \dim_{\mathbb{R}} E \le |\iota|$:
$\mathbb{E}[f_{d-1}(D_N)] = \binom{N}{d - 1} / 2^{N - d}$. -/
theorem integral_faceCount_hull_pred_finrank {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : 2 ≤ Module.finrank ℝ E) (hdN : Module.finrank ℝ E ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    ∫ ω, (PointedCone.faceCount (Module.finrank ℝ E - 1)
        (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P =
      ((Fintype.card ι).choose (Module.finrank ℝ E - 1) : ℝ) /
        (2 : ℝ) ^ (Fintype.card ι - Module.finrank ℝ E) := by
  rw [integral_faceCount_hull_eq_choose_mul_wendelProb (by omega) hindep hlaw,
    show Module.finrank ℝ E - (Module.finrank ℝ E - 1) = 1 by omega,
    show Fintype.card ι - (Module.finrank ℝ E - 1) =
      Fintype.card ι - Module.finrank ℝ E + 1 by omega,
    wendelProb_def, Nat.add_sub_cancel, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
    mul_one_div]

/-- Conditional expected facet count ($k = \dim_{\mathbb{R}} E - 1$) of a Cover–Efron random cone
when $2 \le \dim_{\mathbb{R}} E \le |\iota|$:
$\mathbb{E}[f_{d-1}(D_N) \mid D_N \neq \top] =
2^{d-1} \binom{N}{d-1} / \sum_{j=0}^{d-1} \binom{N-1}{j}$. -/
theorem integral_cond_faceCount_hull_pred_finrank {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : 2 ≤ Module.finrank ℝ E) (hdN : Module.finrank ℝ E ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    ∫ ω, (PointedCone.faceCount (Module.finrank ℝ E - 1)
        (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
        ∂(P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}]) =
      (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        ((Fintype.card ι).choose (Module.finrank ℝ E - 1) : ℝ) /
        ∑ j ∈ Finset.range (Module.finrank ℝ E), ((Fintype.card ι - 1).choose j : ℝ) := by
  let d := Module.finrank ℝ E
  let N := Fintype.card ι
  rw [integral_cond_faceCount_hull_eq_choose_mul_wendelProb_div (by omega) hindep hlaw]
  change (N.choose (d - 1) : ℝ) * (wendelProb (d - (d - 1)) (N - (d - 1)) / wendelProb d N) =
    (2 : ℝ) ^ (d - 1) * (N.choose (d - 1) : ℝ) /
      ∑ j ∈ Finset.range d, ((N - 1).choose j : ℝ)
  have hp1 : wendelProb (d - (d - 1)) (N - (d - 1)) = 1 / (2 : ℝ) ^ (N - d) := by
    rw [show d - (d - 1) = 1 by omega, show N - (d - 1) = N - d + 1 by omega, wendelProb_def,
      Nat.add_sub_cancel, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one]
  have hpow : (2 : ℝ) ^ (N - 1) = (2 : ℝ) ^ (N - d) * (2 : ℝ) ^ (d - 1) := by
    rw [← pow_add, show N - d + (d - 1) = N - 1 by omega]
  have hsum_pos : 0 < ∑ j ∈ Finset.range d, ((N - 1).choose j : ℝ) := by
    refine lt_of_lt_of_le zero_lt_one ?_
    simpa using Finset.single_le_sum (f := fun j : ℕ ↦ ((N - 1).choose j : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega : 0 < d))
  rw [hp1, wendelProb_def, hpow]
  have h2a : (2 : ℝ) ^ (N - d) ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ (d - 1) ≠ 0 := by positivity
  have hsum_ne : ∑ j ∈ Finset.range d, ((N - 1).choose j : ℝ) ≠ 0 := hsum_pos.ne'
  field_simp

/-- Planar unconditional ray count ($d = 2$, $N \ge 2$):
$\mathbb{E}[f_1(D_N)] = N / 2^{N - 2}$. -/
theorem integral_faceCount_hull_one_of_finrank_eq_two {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : Module.finrank ℝ E = 2) (hN : 2 ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    ∫ ω, (PointedCone.faceCount 1 (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P =
      (Fintype.card ι : ℝ) / (2 : ℝ) ^ (Fintype.card ι - 2) := by
  have h := integral_faceCount_hull_pred_finrank (E := E) (by omega) (by omega) hindep hlaw
  rw [hd] at h
  simpa [Nat.choose_one_right] using h

/-- Planar Cover–Efron ray invariance ($d = 2$, $N \ge 2$): conditioned on properness, every
planar random cone generated by $N \ge 2$ vectors has expected ray count equal to $2$. -/
theorem integral_cond_faceCount_hull_one_of_finrank_eq_two {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : Module.finrank ℝ E = 2) (hN : 2 ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    ∫ ω, (PointedCone.faceCount 1 (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
        ∂(P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}]) = 2 := by
  have h := integral_cond_faceCount_hull_pred_finrank (E := E) (by omega) (by omega) hindep hlaw
  rw [hd] at h
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  rw [hm] at h
  simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.choose_one_right, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.cast_one] at h
  have hden : (1 : ℝ) + ((m + 2 - 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
    rw [show m + 2 - 1 = m + 1 by omega]; push_cast; ring
  rw [hden, mul_div_cancel_right₀ _ (by positivity)] at h
  exact h

end ExpectedFaceNumbers

section EulerSchlafli

private lemma wendelProb_pascal {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    wendelProb r (m + 1) = (wendelProb r m + wendelProb (r - 1) m) / 2 := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [wendelProb_succ_eq le_rfl hm, Nat.sub_self, wendelProb_zero_left, add_zero,
      Nat.choose_zero_right, Nat.cast_one]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [wendelProb_def, Nat.add_sub_cancel, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, pow_succ]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [wendelProb_succ_eq (by omega) (by omega), wendelProb_def, wendelProb_def,
      Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, Finset.sum_range_succ _ (k + 1),
      pow_succ]
    ring

private lemma sum_range_alt_choose_mul_wendelProb :
    ∀ N d : ℕ, 1 ≤ d → d ≤ N →
      (∑ k ∈ Finset.range d,
        (-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d - k) (N - k)) =
        (-1 : ℝ) ^ (d - 1) * wendelProb d N
  | 0, _, hd, hd0 => absurd (le_trans hd hd0) (by omega)
  | 1, d, hd, hd1 => by
    have hd_eq : d = 1 := le_antisymm hd1 hd
    subst hd_eq; simp
  | m + 2, d, hd, hdN => by
    by_cases hd1 : d = 1
    · subst hd1; simp
    · by_cases hdm : d = m + 2
      · subst hdm
        have hterm : ∀ k ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ k * ((m + 2).choose k : ℝ) * wendelProb (m + 2 - k) (m + 2 - k) =
              (-1 : ℝ) ^ k * ((m + 2).choose k : ℝ) := fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [wendelProb_eq_one_of_le (by omega) le_rfl, mul_one]
        rw [Finset.sum_congr rfl hterm, wendelProb_eq_one_of_le (by omega) le_rfl, mul_one]
        have hfull := Int.alternating_sum_range_choose_of_ne (n := m + 2) (by omega)
        have hreal : ∑ k ∈ Finset.range (m + 2 + 1), (-1 : ℝ) ^ k * ((m + 2).choose k : ℝ) = 0 := by
          exact_mod_cast hfull
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hreal
        have hpow : -((-1 : ℝ) ^ (m + 2)) = (-1 : ℝ) ^ (m + 1) := by
          rw [pow_succ (-1 : ℝ) (m + 1)]; ring
        rw [show m + 2 - 1 = m + 1 by omega, ← hpow]
        linarith
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        have hd'm : d' + 2 ≤ m + 1 := by omega
        let N := m + 1
        have ih_d := sum_range_alt_choose_mul_wendelProb N (d' + 2) (by omega) hd'm
        have ih_d1 := sum_range_alt_choose_mul_wendelProb N (d' + 1) (by omega) (by omega)
        have hsplit : ∑ k ∈ Finset.range (d' + 2),
            (-1 : ℝ) ^ k * ((N + 1).choose k : ℝ) * wendelProb (d' + 2 - k) (N + 1 - k) =
            (∑ k ∈ Finset.range (d' + 2),
              (-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d' + 2 - k) (N + 1 - k)) -
            ∑ j ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ j * (N.choose j : ℝ) * wendelProb (d' + 1 - j) (N - j) := by
          rw [Finset.sum_range_succ' _ (d' + 1)]
          conv_rhs => rw [Finset.sum_range_succ' _ (d' + 1)]
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
            Nat.choose_succ_succ, Nat.cast_add]
          have hshift : ∀ j ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ (j + 1) * ((N.choose j : ℝ) + (N.choose (j + 1) : ℝ)) *
                  wendelProb (d' + 2 - (j + 1)) (N + 1 - (j + 1)) =
                (-1 : ℝ) ^ (j + 1) * (N.choose (j + 1) : ℝ) *
                  wendelProb (d' + 2 - (j + 1)) (N + 1 - (j + 1)) -
                (-1 : ℝ) ^ j * (N.choose j : ℝ) * wendelProb (d' + 1 - j) (N - j) := fun j _ ↦ by
            rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, pow_succ (-1 : ℝ) j]
            ring
          rw [Finset.sum_congr rfl hshift, Finset.sum_sub_distrib]
          ring
        have hfirst : (∑ k ∈ Finset.range (d' + 2),
              (-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d' + 2 - k) (N + 1 - k)) =
            ((∑ k ∈ Finset.range (d' + 2),
              (-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d' + 2 - k) (N - k)) +
             ∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d' + 1 - k) (N - k)) / 2 := by
          have hpasc : ∀ k ∈ Finset.range (d' + 2),
              (-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d' + 2 - k) (N + 1 - k) =
                ((-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d' + 2 - k) (N - k) +
                 (-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d' + 2 - k - 1) (N - k)) / 2 := by
            intro k hk
            rw [Finset.mem_range] at hk
            rw [show N + 1 - k = (N - k) + 1 by omega, wendelProb_pascal (by omega) (by omega)]
            ring
          rw [Finset.sum_congr rfl hpasc, ← Finset.sum_div, Finset.sum_add_distrib]
          congr 2
          rw [Finset.sum_range_succ _ (d' + 1), show d' + 2 - (d' + 1) - 1 = 0 by omega,
            wendelProb_zero_left, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [show d' + 2 - k - 1 = d' + 1 - k by omega]
        change (∑ k ∈ Finset.range (d' + 2),
          (-1 : ℝ) ^ k * ((N + 1).choose k : ℝ) * wendelProb (d' + 2 - k) (N + 1 - k)) =
          (-1 : ℝ) ^ (d' + 2 - 1) * wendelProb (d' + 2) (N + 1)
        rw [hsplit, hfirst, ih_d, ih_d1, wendelProb_pascal (r := d' + 2) (m := N) (by omega)
          (by omega)]
        rw [show d' + 2 - 1 = d' + 1 by omega, show d' + 1 - 1 = d' by omega,
          pow_succ (-1 : ℝ) d']
        ring

/-- **Alternating Euler–Schläfli identity for unconditional random cones**: for
$2 \le \dim_{\mathbb{R}} E \le |\iota|$,
$\sum_{k=1}^{d-1} (-1)^{k-1} \mathbb{E}[f_k(D_N)] = (1 + (-1)^d) P_{d, N}$. -/
theorem sum_Ico_alt_integral_faceCount_hull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Measure E} [IsProbabilityMeasure φ] [φ.IsNegInvariant]
    [IsHyperplaneDiffuse φ] {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : 2 ≤ Module.finrank ℝ E) (hdN : Module.finrank ℝ E ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    (∑ k ∈ Finset.Ico 1 (Module.finrank ℝ E),
      (-1 : ℝ) ^ (k - 1) *
        ∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P) =
      (1 + (-1 : ℝ) ^ Module.finrank ℝ E) *
        wendelProb (Module.finrank ℝ E) (Fintype.card ι) := by
  let d := Module.finrank ℝ E
  let N := Fintype.card ι
  have hS := sum_range_alt_choose_mul_wendelProb N d (by omega) hdN
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d)] at hS
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hS
  have hterm : ∀ k ∈ Finset.Ico 1 d,
      (-1 : ℝ) ^ (k - 1) *
          (∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P) =
        -((-1 : ℝ) ^ k * (N.choose k : ℝ) * wendelProb (d - k) (N - k)) := fun k hk ↦ by
    have hk_mem := Finset.mem_Ico.mp hk
    rw [integral_faceCount_hull_eq_choose_mul_wendelProb hk_mem.2 hindep hlaw]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_mem.1
    rw [Nat.add_sub_cancel, pow_succ (-1 : ℝ) m]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hpow : (-1 : ℝ) ^ d = -((-1 : ℝ) ^ (d - 1)) := by
    rw [hm, Nat.add_sub_cancel, pow_succ (-1 : ℝ) m]; ring
  rw [hpow]
  linarith

/-- **Alternating Euler–Schläfli identity for Cover–Efron conditional cones**: for
$2 \le \dim_{\mathbb{R}} E \le |\iota|$,
$\sum_{k=1}^{d-1} (-1)^{k-1} \mathbb{E}[f_k(D_N) \mid D_N \neq \top] = 1 + (-1)^d$. -/
theorem sum_Ico_alt_integral_cond_faceCount_hull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Measure E} [IsProbabilityMeasure φ] [φ.IsNegInvariant]
    [IsHyperplaneDiffuse φ] {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : 2 ≤ Module.finrank ℝ E) (hdN : Module.finrank ℝ E ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    (∑ k ∈ Finset.Ico 1 (Module.finrank ℝ E),
      (-1 : ℝ) ^ (k - 1) *
        ∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
          ∂(P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}])) =
      1 + (-1 : ℝ) ^ Module.finrank ℝ E := by
  let d := Module.finrank ℝ E
  let N := Fintype.card ι
  have hterm : ∀ k ∈ Finset.Ico 1 d,
      (-1 : ℝ) ^ (k - 1) *
          (∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ)
            ∂(P[|{ω | PointedCone.hull ℝ (Set.range (X · ω)) ≠ ⊤}])) =
        ((-1 : ℝ) ^ (k - 1) *
          ∫ ω, (PointedCone.faceCount k (PointedCone.hull ℝ (Set.range (X · ω))) : ℝ) ∂P) /
          wendelProb d N := fun k hk ↦ by
    have hk_lt := (Finset.mem_Ico.mp hk).2
    rw [integral_cond_faceCount_hull_eq_choose_mul_wendelProb_div hk_lt hindep hlaw,
      integral_faceCount_hull_eq_choose_mul_wendelProb hk_lt hindep hlaw]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    sum_Ico_alt_integral_faceCount_hull hd hdN hindep hlaw,
    mul_div_cancel_right₀ _ (wendelProb_pos (by omega : 1 ≤ d)).ne']

end EulerSchlafli

section Benchmarks

/-- Concrete Donoho–Tanner benchmark ($d = 3$, $N = 4$, $k = 1$): four independent standard
Gaussian vectors in `EuclideanSpace ℝ (Fin 3)` span a cone with expected ray count $3$. -/
theorem integral_faceCount_hull_stdGaussian_fin_three_four_one :
    ∫ v, (PointedCone.faceCount 1 (PointedCone.hull ℝ (Set.range v)) : ℝ)
        ∂(Measure.pi fun _ : Fin 4 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))) = 3 := by
  have hk : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hdt := integral_faceCount_hull_eq_choose_mul_wendelProb hk
    (iIndepFun_eval_pi (Fin 4) (stdGaussian (EuclideanSpace ℝ (Fin 3))))
    (hasLaw_eval_pi (stdGaussian (EuclideanSpace ℝ (Fin 3))))
  rw [finrank_euclideanSpace_fin, Fintype.card_fin, wendelProb_def] at hdt
  norm_num [Finset.sum_range_succ] at hdt; exact hdt

/-- Concrete Cover–Efron benchmark ($d = 3$, $N = 4$, $k = 1$): conditioned on properness, four
independent standard Gaussian vectors in `EuclideanSpace ℝ (Fin 3)` have expected ray count
$24 / 7$. -/
theorem integral_cond_faceCount_hull_stdGaussian_fin_three_four_one :
    ∫ v, (PointedCone.faceCount 1 (PointedCone.hull ℝ (Set.range v)) : ℝ)
        ∂((Measure.pi fun _ : Fin 4 ↦ stdGaussian (EuclideanSpace ℝ (Fin 3)))[|
          {v : Fin 4 → EuclideanSpace ℝ (Fin 3) |
            PointedCone.hull ℝ (Set.range v) ≠ ⊤}]) = 24 / 7 := by
  have hk : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hce := integral_cond_faceCount_hull_eq_choose_mul_wendelProb_div hk
    (iIndepFun_eval_pi (Fin 4) (stdGaussian (EuclideanSpace ℝ (Fin 3))))
    (hasLaw_eval_pi (stdGaussian (EuclideanSpace ℝ (Fin 3))))
  rw [finrank_euclideanSpace_fin, Fintype.card_fin, wendelProb_def, wendelProb_def] at hce
  norm_num [Finset.sum_range_succ] at hce; exact hce

end Benchmarks

end PaperLib.ProbabilityTheory
