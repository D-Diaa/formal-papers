module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Borel Measurable Selection for Compact Convex Closed-Graph Multifunctions

Let $X$ be a topological space equipped with its Borel $\sigma$-algebra and let $V$ be a real inner
product space equipped with its Borel $\sigma$-algebra. Given a compact subset $K \subseteq V$ and a
multifunction $S : X \to \mathcal{P}(V)$ with nonempty convex values $S(x) \subseteq K$ and closed
graph $\{(x, y) \in X \times V : y \in S(x)\}$, each fiber $S(x)$ is compact, nonempty, and convex,
so the parallelogram law yields a unique minimum-norm element $s(x) \in S(x)$. By properness of the
projection $X \times K \to X$ (`isClosedMap_fst_of_compactSpace`), the constrained infimum-norm
functional $g_F(x) = \inf\{\|y\|^2 : y \in S(x) \cap F\}$ (extended by a strict upper bound above
$\sup_{y \in K} \|y\|^2$ when $S(x) \cap F = \emptyset$) has closed sublevel sets for every closed
subset $F \subseteq V$, and $s(x) \in F \iff g_F(x) \le g_V(x)$. Consequently $s : X \to V$ is Borel
measurable.

Equipping $M_n(\mathbb{C})$ with the real part of the Frobenius inner product via
`Matrix.Norms.Frobenius` and `InnerProductSpace.rclikeToReal`, this yields Borel measurable
selectors for operator-norm-bounded closed-graph convex matrix multifunctions, and in particular
Borel measurable positive-semidefinite storage / Kalman–Yakubovich–Popov (KYP) matrix selectors
for continuous matrix families $(A, B, C)$.

## Main results

- `PaperLib.Set.isMinOn_norm_sq_iff`, `PaperLib.Set.eq_of_isMinOn_norm_sq_of_convex`,
  `PaperLib.Set.eq_of_isMinOn_norm_of_convex`: equivalence of norm and squared-norm minimizers and
  parallelogram-law uniqueness on convex subsets of a real inner product space.
- `PaperLib.Set.existsUnique_isMinOn_norm_sq_of_isCompact_convex`,
  `PaperLib.Set.existsUnique_isMinOn_norm_of_isCompact_convex`,
  `PaperLib.Set.existsUnique_isMinOn_norm_sq_of_isClosed_isBounded_convex`,
  `PaperLib.Set.existsUnique_isMinOn_norm_of_isClosed_isBounded_convex`: existence and uniqueness
  of the minimum-norm element on compact convex sets and on nonempty closed bounded convex subsets
  of a finite-dimensional real inner product space.
- `PaperLib.MeasureTheory.exists_measurable_minNorm_selector_of_isClosed_graph`,
  `PaperLib.MeasureTheory.exists_measurable_selector_of_isClosed_graph`: Borel measurable selection
  for compactly supported nonempty convex closed-graph multifunctions into a real inner product
  space.
- `PaperLib.Matrix.exists_measurable_matrix_selector_of_isClosed`: Borel measurable selection for
  nonempty convex closed-graph multifunctions in `Matrix n n ℂ` uniformly bounded in Euclidean
  operator norm.
- `PaperLib.Matrix.exists_measurable_psd_kyp_selector`: Borel measurable positive-semidefinite KYP
  selector for continuous matrix families `A`, `B`, `C` with pointwise bounded positive-semidefinite
  solutions.
- `PaperLib.Set.not_convex_pair_neg_one_one`,
  `PaperLib.Set.not_existsUnique_isMinOn_norm_pair_neg_one_one`,
  `PaperLib.MeasureTheory.exists_measurable_selector_Icc_add_one`,
  `PaperLib.Matrix.exists_measurable_psd_kyp_selector_sinSq`: positive and negative benchmark
  witnesses.

## References

- C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Mathematics 580, Springer, 1977. DOI: `10.1007/bfb0087685`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998. DOI: `10.1007/978-3-642-02431-3`.
- C. J. Himmelberg, M. Q. Jacobs, and F. S. Van Vleck, *Measurable multifunctions, selectors, and
  Filippov's implicit functions lemma*, Journal of Mathematical Analysis and Applications 25 (1969),
  276–284. DOI: `10.1016/0022-247x(69)90231-5`.
- G. Salinetti and R. J.-B. Wets, *On the convergence of closed-valued measurable multifunctions*,
  Transactions of the American Mathematical Society 266 (1981), 275–289.
  DOI: `10.1090/s0002-9947-1981-0613796-3`.
-/

public section

noncomputable section

namespace PaperLib

namespace Set

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V]

/-- Minimizing the squared norm on a subset `C` is equivalent to minimizing the norm on `C`. -/
theorem isMinOn_norm_sq_iff {C : _root_.Set V} {y : V} :
    IsMinOn (fun z : V ↦ ‖z‖ ^ 2) C y ↔ IsMinOn norm C y := by
  simp only [isMinOn_iff]
  exact forall₂_congr fun z _ ↦ sq_le_sq₀ (norm_nonneg y) (norm_nonneg z)

end Seminormed

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On a convex subset `C` of a real inner product space, any two minimizers of the squared norm
coincide by the parallelogram law applied to their midpoint in `C`. -/
theorem eq_of_isMinOn_norm_sq_of_convex {C : _root_.Set V} (hconv : Convex ℝ C) {y₁ y₂ : V}
    (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    (hmin₁ : IsMinOn (fun z : V ↦ ‖z‖ ^ 2) C y₁)
    (hmin₂ : IsMinOn (fun z : V ↦ ‖z‖ ^ 2) C y₂) : y₁ = y₂ := by
  have hm : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ C :=
    hconv hy₁ hy₂ (by positivity) (by positivity) (by norm_num)
  have h1 : ‖y₁‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂‖ ^ 2 := isMinOn_iff.mp hmin₁ _ hm
  have h2 : ‖y₂‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂‖ ^ 2 := isMinOn_iff.mp hmin₂ _ hm
  have hsum : y₁ + y₂ = (2 : ℝ) • ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) := by module
  have hsum_sq : ‖y₁ + y₂‖ ^ 2 = 4 * ‖(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂‖ ^ 2 := by
    rw [hsum, norm_smul, Real.norm_ofNat]
    ring
  have hpar := parallelogram_law_with_norm ℝ y₁ y₂
  have hdiff_le : ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith
  have hdiff_zero : ‖y₁ - y₂‖ ^ 2 = 0 := le_antisymm hdiff_le (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))

/-- On a convex subset `C` of a real inner product space, any two minimizers of the norm
coincide. -/
theorem eq_of_isMinOn_norm_of_convex {C : _root_.Set V} (hconv : Convex ℝ C) {y₁ y₂ : V}
    (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    (hmin₁ : IsMinOn norm C y₁) (hmin₂ : IsMinOn norm C y₂) : y₁ = y₂ :=
  eq_of_isMinOn_norm_sq_of_convex hconv hy₁ hy₂
    (isMinOn_norm_sq_iff.mpr hmin₁) (isMinOn_norm_sq_iff.mpr hmin₂)

/-- Every nonempty compact convex subset of a real inner product space has a unique element of
minimum squared norm. -/
theorem existsUnique_isMinOn_norm_sq_of_isCompact_convex {C : _root_.Set V} (hcpt : IsCompact C)
    (hne : C.Nonempty) (hconv : Convex ℝ C) :
    ∃! y : V, y ∈ C ∧ IsMinOn (fun z : V ↦ ‖z‖ ^ 2) C y := by
  obtain ⟨y, hy, hmin⟩ := hcpt.exists_isMinOn hne (continuous_norm.pow 2).continuousOn
  exact ⟨y, ⟨hy, hmin⟩, fun z ⟨hz, hzmin⟩ ↦ eq_of_isMinOn_norm_sq_of_convex hconv hz hy hzmin hmin⟩

/-- Every nonempty compact convex subset of a real inner product space has a unique element of
minimum norm. -/
theorem existsUnique_isMinOn_norm_of_isCompact_convex {C : _root_.Set V} (hcpt : IsCompact C)
    (hne : C.Nonempty) (hconv : Convex ℝ C) :
    ∃! y : V, y ∈ C ∧ IsMinOn norm C y := by
  obtain ⟨y, ⟨hy, hmin⟩, huniq⟩ := existsUnique_isMinOn_norm_sq_of_isCompact_convex hcpt hne hconv
  exact ⟨y, ⟨hy, isMinOn_norm_sq_iff.mp hmin⟩,
    fun z ⟨hz, hzmin⟩ ↦ huniq z ⟨hz, isMinOn_norm_sq_iff.mpr hzmin⟩⟩

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- Every nonempty closed bounded convex subset of a finite-dimensional real inner product space
has a unique element of minimum squared norm. -/
theorem existsUnique_isMinOn_norm_sq_of_isClosed_isBounded_convex {C : _root_.Set V}
    (hne : C.Nonempty) (hcl : IsClosed C) (hbdd : Bornology.IsBounded C) (hconv : Convex ℝ C) :
    ∃! y : V, y ∈ C ∧ IsMinOn (fun z : V ↦ ‖z‖ ^ 2) C y :=
  existsUnique_isMinOn_norm_sq_of_isCompact_convex
    (Metric.isCompact_of_isClosed_isBounded hcl hbdd) hne hconv

/-- Every nonempty closed bounded convex subset of a finite-dimensional real inner product space
has a unique element of minimum norm. -/
theorem existsUnique_isMinOn_norm_of_isClosed_isBounded_convex {C : _root_.Set V}
    (hne : C.Nonempty) (hcl : IsClosed C) (hbdd : Bornology.IsBounded C) (hconv : Convex ℝ C) :
    ∃! y : V, y ∈ C ∧ IsMinOn norm C y :=
  existsUnique_isMinOn_norm_of_isCompact_convex
    (Metric.isCompact_of_isClosed_isBounded hcl hbdd) hne hconv

end FiniteDimensional

end InnerProduct

end Set

namespace MeasureTheory

/-- Constrained infimum of `‖y‖ ^ 2` over `S x ∩ F`, defaulting to the strict upper bound `M`
when `S x ∩ F` is empty. -/
private def constrainedInfNormSq {X V : Type*} [SeminormedAddCommGroup V]
    (S : X → _root_.Set V) (M : ℝ) (F : _root_.Set V) (x : X) : ℝ := by
  classical
  exact if (S x ∩ F).Nonempty then sInf ((fun y : V ↦ ‖y‖ ^ 2) '' (S x ∩ F)) else M

private lemma constrainedInfNormSq_bddBelow {V : Type*} [SeminormedAddCommGroup V]
    (T : _root_.Set V) :
    BddBelow ((fun y : V ↦ ‖y‖ ^ 2) '' T) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; positivity⟩

private lemma constrainedInfNormSq_le_of_mem {X V : Type*} [SeminormedAddCommGroup V]
    {S : X → _root_.Set V} {M : ℝ} {F : _root_.Set V} {x : X} {y : V}
    (hyS : y ∈ S x) (hyF : y ∈ F) :
    constrainedInfNormSq S M F x ≤ ‖y‖ ^ 2 := by
  classical
  have hne : (S x ∩ F).Nonempty := ⟨y, hyS, hyF⟩
  simp only [constrainedInfNormSq, hne, ↓reduceIte]
  exact csInf_le (constrainedInfNormSq_bddBelow (S x ∩ F)) ⟨y, ⟨hyS, hyF⟩, rfl⟩

private lemma exists_mem_inter_norm_sq_eq_constrainedInfNormSq
    {X V : Type*} [TopologicalSpace X] [SeminormedAddCommGroup V]
    {K : _root_.Set V} (hK_compact : IsCompact K) {S : X → _root_.Set V} (hK : ∀ x, S x ⊆ K)
    (hclosed : IsClosed {p : X × V | p.2 ∈ S p.1}) (M : ℝ) {F : _root_.Set V} (hF : IsClosed F)
    {x : X} (hne_inter : (S x ∩ F).Nonempty) :
    ∃ y ∈ S x ∩ F, ‖y‖ ^ 2 = constrainedInfNormSq S M F x := by
  classical
  have hSx_closed : IsClosed (S x) := hclosed.preimage (continuous_const.prodMk continuous_id)
  have hcpt : IsCompact (S x ∩ F) :=
    hK_compact.of_isClosed_subset (hSx_closed.inter hF) (_root_.Set.inter_subset_left.trans (hK x))
  obtain ⟨y, hy, hmin⟩ := hcpt.exists_isMinOn hne_inter (continuous_norm.pow 2).continuousOn
  refine ⟨y, hy, ?_⟩
  simp only [constrainedInfNormSq, hne_inter, ↓reduceIte]
  refine le_antisymm ?_ (csInf_le (constrainedInfNormSq_bddBelow (S x ∩ F)) ⟨y, hy, rfl⟩)
  refine le_csInf (hne_inter.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact isMinOn_iff.mp hmin z hz

private lemma isClosed_sublevel_constrainedInfNormSq
    {X V : Type*} [TopologicalSpace X] [SeminormedAddCommGroup V]
    {K : _root_.Set V} (hK_compact : IsCompact K) {S : X → _root_.Set V} (hK : ∀ x, S x ⊆ K)
    (hclosed : IsClosed {p : X × V | p.2 ∈ S p.1})
    {M : ℝ} (hM : ∀ y ∈ K, ‖y‖ ^ 2 < M) {F : _root_.Set V} (hF : IsClosed F) (r : ℝ) :
    IsClosed {x : X | constrainedInfNormSq S M F x ≤ r} := by
  classical
  by_cases hrM : M ≤ r
  · suffices {x : X | constrainedInfNormSq S M F x ≤ r} = _root_.Set.univ by
      rw [this]
      exact isClosed_univ
    ext x
    simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_univ, iff_true]
    by_cases hne_inter : (S x ∩ F).Nonempty
    · obtain ⟨y, hy, hy_eq⟩ :=
        exists_mem_inter_norm_sq_eq_constrainedInfNormSq hK_compact hK hclosed M hF hne_inter
      linarith [hM y (hK x hy.1)]
    · simp [constrainedInfNormSq, hne_inter, hrM]
  · push Not at hrM
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    let E : _root_.Set (X × K) :=
      {q : X × K | (q.2 : V) ∈ S q.1 ∧ (q.2 : V) ∈ F ∧ ‖(q.2 : V)‖ ^ 2 ≤ r}
    have hE_closed : IsClosed E := by
      have h1 : IsClosed {q : X × K | (q.2 : V) ∈ S q.1} :=
        hclosed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      have h2 : IsClosed {q : X × K | (q.2 : V) ∈ F} :=
        hF.preimage (continuous_subtype_val.comp continuous_snd)
      have h3 : IsClosed {q : X × K | ‖(q.2 : V)‖ ^ 2 ≤ r} :=
        isClosed_Iic.preimage
          ((continuous_norm.pow 2).comp (continuous_subtype_val.comp continuous_snd))
      exact h1.inter (h2.inter h3)
    suffices {x : X | constrainedInfNormSq S M F x ≤ r} = Prod.fst '' E by
      rw [this]
      exact isClosedMap_fst_of_compactSpace E hE_closed
    ext x
    simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_image, Prod.exists, Subtype.exists, E]
    constructor
    · intro hle
      have hne_inter : (S x ∩ F).Nonempty := by
        by_contra h_empty
        simp only [constrainedInfNormSq, h_empty, ↓reduceIte] at hle
        linarith
      obtain ⟨y, ⟨hyS, hyF⟩, hy_eq⟩ :=
        exists_mem_inter_norm_sq_eq_constrainedInfNormSq hK_compact hK hclosed M hF hne_inter
      exact ⟨x, y, hK x hyS, ⟨hyS, hyF, hy_eq.trans_le hle⟩, rfl⟩
    · rintro ⟨_, y, _, ⟨hyS, hyF, hy_le⟩, rfl⟩
      exact (constrainedInfNormSq_le_of_mem hyS hyF).trans hy_le

section Selector

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Borel measurable minimum-norm selection for compact convex closed-graph multifunctions.**
Given a compact set `K ⊆ V` in a real inner product space `V` and a multifunction `S : X → Set V`
with nonempty convex values contained in `K` and closed graph in `X × V`, the pointwise unique
minimum-norm element `s x ∈ S x` defines a Borel measurable selector `s : X → V`. -/
theorem exists_measurable_minNorm_selector_of_isClosed_graph
    {K : _root_.Set V} (hK_compact : IsCompact K) {S : X → _root_.Set V}
    (hK : ∀ x, S x ⊆ K) (hne : ∀ x, (S x).Nonempty) (hconv : ∀ x, Convex ℝ (S x))
    (hclosed : IsClosed {p : X × V | p.2 ∈ S p.1}) :
    ∃ s : X → V, Measurable s ∧ ∀ x, s x ∈ S x ∧ IsMinOn norm (S x) (s x) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨_⟩
  · refine ⟨fun x ↦ isEmptyElim x, fun s _ ↦ ?_, fun x ↦ isEmptyElim x⟩
    convert MeasurableSet.empty
    ext x
    exact isEmptyElim x
  have hSx_cpt : ∀ x, IsCompact (S x) := fun x ↦
    hK_compact.of_isClosed_subset
      (hclosed.preimage (continuous_const.prodMk continuous_id)) (hK x)
  have hex : ∀ x, ∃! y : V, y ∈ S x ∧ IsMinOn (fun z : V ↦ ‖z‖ ^ 2) (S x) y := fun x ↦
    PaperLib.Set.existsUnique_isMinOn_norm_sq_of_isCompact_convex (hSx_cpt x) (hne x) (hconv x)
  let s : X → V := fun x ↦ (hex x).exists.choose
  have hs_mem : ∀ x, s x ∈ S x := fun x ↦ ((hex x).exists.choose_spec).1
  have hs_min : ∀ x, IsMinOn (fun z : V ↦ ‖z‖ ^ 2) (S x) (s x) :=
    fun x ↦ ((hex x).exists.choose_spec).2
  let M : ℝ := 1 + sSup ((fun y : V ↦ ‖y‖ ^ 2) '' K)
  have hK_bdd : BddAbove ((fun y : V ↦ ‖y‖ ^ 2) '' K) :=
    (hK_compact.image (continuous_norm.pow 2)).bddAbove
  have hM : ∀ y ∈ K, ‖y‖ ^ 2 < M := by
    intro y hy
    have hle : ‖y‖ ^ 2 ≤ sSup ((fun z : V ↦ ‖z‖ ^ 2) '' K) :=
      le_csSup hK_bdd ⟨y, hy, rfl⟩
    linarith
  have hg_meas : ∀ F : _root_.Set V, IsClosed F → Measurable (constrainedInfNormSq S M F) := by
    intro F hF
    refine measurable_of_Iic fun r ↦ ?_
    exact (isClosed_sublevel_constrainedInfNormSq hK_compact hK hclosed hM hF r).measurableSet
  have hg_univ : ∀ x, constrainedInfNormSq S M _root_.Set.univ x = ‖s x‖ ^ 2 := by
    intro x
    obtain ⟨y, ⟨hyS, _⟩, hy_eq⟩ :=
      exists_mem_inter_norm_sq_eq_constrainedInfNormSq hK_compact hK hclosed M isClosed_univ
        ⟨s x, hs_mem x, trivial⟩
    have hle : ‖y‖ ^ 2 ≤ ‖s x‖ ^ 2 :=
      hy_eq.trans_le (constrainedInfNormSq_le_of_mem (hs_mem x) trivial)
    exact hy_eq.symm.trans (le_antisymm hle (isMinOn_iff.mp (hs_min x) y hyS))
  have hs_preimage : ∀ F : _root_.Set V, IsClosed F →
      s ⁻¹' F =
        {x : X | constrainedInfNormSq S M F x ≤ constrainedInfNormSq S M _root_.Set.univ x} := by
    intro F hF
    ext x
    simp only [_root_.Set.mem_preimage, _root_.Set.mem_ofPred_eq]
    constructor
    · intro hsF
      rw [hg_univ x]
      exact constrainedInfNormSq_le_of_mem (hs_mem x) hsF
    · intro hle
      rw [hg_univ x] at hle
      have hsx_lt : ‖s x‖ ^ 2 < M := hM (s x) (hK x (hs_mem x))
      have hne_inter : (S x ∩ F).Nonempty := by
        by_contra h_empty
        simp only [constrainedInfNormSq, h_empty, ↓reduceIte] at hle
        linarith
      obtain ⟨y, ⟨hyS, hyF⟩, hy_eq⟩ :=
        exists_mem_inter_norm_sq_eq_constrainedInfNormSq hK_compact hK hclosed M hF hne_inter
      have hy_min : IsMinOn (fun z : V ↦ ‖z‖ ^ 2) (S x) y := by
        rw [isMinOn_iff]
        intro z hz
        exact (hy_eq.trans_le hle).trans (isMinOn_iff.mp (hs_min x) z hz)
      have hy_eq_sx : y = s x :=
        PaperLib.Set.eq_of_isMinOn_norm_sq_of_convex (hconv x) hyS (hs_mem x) hy_min (hs_min x)
      exact hy_eq_sx ▸ hyF
  have hs_meas : Measurable s := by
    refine measurable_of_isClosed fun F hF ↦ ?_
    rw [hs_preimage F hF]
    exact measurableSet_le (hg_meas F hF) (hg_meas _root_.Set.univ isClosed_univ)
  exact ⟨s, hs_meas, fun x ↦ ⟨hs_mem x, PaperLib.Set.isMinOn_norm_sq_iff.mp (hs_min x)⟩⟩

/-- **Borel measurable selection theorem for compact convex closed-graph multifunctions.**
Given a compact set `K ⊆ V` in a real inner product space `V` and a multifunction `S : X → Set V`
with nonempty convex values `S x ⊆ K` and closed graph `{p : X × V | p.2 ∈ S p.1}`, there exists a
Borel measurable selector `s : X → V` satisfying `s x ∈ S x` for every `x : X`. -/
theorem exists_measurable_selector_of_isClosed_graph
    {K : _root_.Set V} (hK_compact : IsCompact K) {S : X → _root_.Set V}
    (hK : ∀ x, S x ⊆ K) (hne : ∀ x, (S x).Nonempty) (hconv : ∀ x, Convex ℝ (S x))
    (hclosed : IsClosed {p : X × V | p.2 ∈ S p.1}) :
    ∃ s : X → V, Measurable s ∧ ∀ x, s x ∈ S x := by
  obtain ⟨s, hs_meas, hs_mem⟩ :=
    exists_measurable_minNorm_selector_of_isClosed_graph hK_compact hK hne hconv hclosed
  exact ⟨s, hs_meas, fun x ↦ (hs_mem x).1⟩

end Selector

end MeasureTheory

namespace Matrix

open scoped ComplexOrder _root_.Matrix

/-- **Borel measurable matrix selection for operator-norm-bounded convex closed-graph
multifunctions.** If `S : X → Set (Matrix n n ℂ)` has nonempty convex values uniformly bounded in
Euclidean operator norm by `R` and has a closed graph in `X × Matrix n n ℂ`, then `S` admits a
Borel measurable selector `s : X → Matrix n n ℂ`. -/
theorem exists_measurable_matrix_selector_of_isClosed
    {n X : Type*} [Fintype n] [DecidableEq n]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : ℝ} {S : X → _root_.Set (_root_.Matrix n n ℂ)}
    (hne : ∀ x, (S x).Nonempty)
    (hconv : ∀ x, Convex ℝ (S x))
    (hbound : ∀ x Q, Q ∈ S x → ‖(_root_.Matrix.toEuclideanLin Q).toContinuousLinearMap‖ ≤ R)
    (hclosed : IsClosed {p : X × _root_.Matrix n n ℂ | p.2 ∈ S p.1}) :
    ∃ s : X → _root_.Matrix n n ℂ, Measurable s ∧ ∀ x, s x ∈ S x := by
  have : Countable n := Finite.to_countable
  have hborel : BorelSpace (_root_.Matrix n n ℂ) := inferInstance
  open scoped _root_.Matrix.Norms.Frobenius in
  let : InnerProductSpace ℝ (_root_.Matrix n n ℂ) :=
    InnerProductSpace.rclikeToReal ℂ (_root_.Matrix n n ℂ)
  let K₀ : _root_.Set (n → n → ℂ) :=
    _root_.Set.pi _root_.Set.univ fun _ ↦
      _root_.Set.pi _root_.Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) (max R 0)
  have hK₀_cpt : IsCompact K₀ :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) (max R 0)
  let K : _root_.Set (_root_.Matrix n n ℂ) :=
    (_root_.Matrix.of : (n → n → ℂ) → _root_.Matrix n n ℂ) '' K₀
  have hK_cpt : IsCompact K := hK₀_cpt.image (continuous_id : Continuous (_root_.Matrix.of : _ → _))
  have hSK : ∀ x, S x ⊆ K := by
    intro x Q hQ
    refine ⟨Q, fun i _ j _ ↦ ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hentry : ‖Q i j‖ ≤ ‖(_root_.Matrix.toEuclideanLin Q).toContinuousLinearMap‖ := by
      open scoped _root_.Matrix.Norms.L2Operator in
      exact _root_.Matrix.norm_apply_le_l2_opNorm Q i j
    exact hentry.trans ((hbound x Q hQ).trans (le_max_left R 0))
  exact @PaperLib.MeasureTheory.exists_measurable_selector_of_isClosed_graph X
    (_root_.Matrix n n ℂ) _ _ _
    _root_.Matrix.frobeniusNormedAddCommGroup this _ hborel K hK_cpt S hSK hne
    (fun x A hA B hB a b ha hb hab ↦ by
      convert hconv x hA hB ha hb hab using 1
      refine @ext_inner_right ℝ (_root_.Matrix n n ℂ) _
        _root_.Matrix.frobeniusNormedAddCommGroup this _ _ fun Z ↦ ?_
      rw [@inner_add_left ℝ _ _
            _root_.Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup this,
        @inner_smul_left ℝ _ _
            _root_.Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup this,
        @inner_smul_left ℝ _ _
            _root_.Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup this]
      simp only [conj_trivial, real_inner_eq_re_inner ℂ, _root_.Matrix.frobenius_inner_def,
        _root_.Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_add_left,
        inner_smul_left, map_add, map_sum, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
        Finset.mul_sum]) hclosed

/-- **Borel measurable positive-semidefinite KYP / storage matrix selection.** Given continuous
matrix families `A : C(E, Matrix (Fin n) (Fin n) ℂ)`, `B : C(E, Matrix (Fin n) (Fin m) ℂ)`, and
`C : C(E, Matrix (Fin m) (Fin n) ℂ)` and an operator-norm bound `R : ℝ` such that at every `ω : E`
there exists a positive-semidefinite `Q` with Euclidean operator norm at most `R` satisfying
`C ω = (B ω)ᴴ * Q` and `(-(A ω)ᴴ * Q - Q * A ω).PosSemidef`, there exists a Borel measurable
selector `Qtilde : E → Matrix (Fin n) (Fin n) ℂ` satisfying all four conditions at every `ω : E`. -/
theorem exists_measurable_psd_kyp_selector
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {n m : ℕ}
    {A : C(E, _root_.Matrix (Fin n) (Fin n) ℂ)}
    {B : C(E, _root_.Matrix (Fin n) (Fin m) ℂ)}
    {C : C(E, _root_.Matrix (Fin m) (Fin n) ℂ)}
    {R : ℝ}
    (h : ∀ ω : E, ∃ Q : _root_.Matrix (Fin n) (Fin n) ℂ,
      Q.PosSemidef ∧
        ‖(_root_.Matrix.toEuclideanLin Q).toContinuousLinearMap‖ ≤ R ∧
        C ω = (B ω)ᴴ * Q ∧
        (-(A ω)ᴴ * Q - Q * A ω).PosSemidef) :
    ∃ Qtilde : E → _root_.Matrix (Fin n) (Fin n) ℂ,
      Measurable Qtilde ∧
        ∀ ω : E,
          (Qtilde ω).PosSemidef ∧
            ‖(_root_.Matrix.toEuclideanLin (Qtilde ω)).toContinuousLinearMap‖ ≤ R ∧
            C ω = (B ω)ᴴ * Qtilde ω ∧
            (-(A ω)ᴴ * Qtilde ω - Qtilde ω * A ω).PosSemidef := by
  have hclm_eq : ∀ Q : _root_.Matrix (Fin n) (Fin n) ℂ,
      (_root_.Matrix.toEuclideanLin Q).toContinuousLinearMap =
        _root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Q :=
    fun Q ↦ ContinuousLinearMap.coe_inj.mp rfl
  let S : E → _root_.Set (_root_.Matrix (Fin n) (Fin n) ℂ) := fun ω ↦
    {Q | Q.PosSemidef ∧
      ‖(_root_.Matrix.toEuclideanLin Q).toContinuousLinearMap‖ ≤ R ∧
      C ω = (B ω)ᴴ * Q ∧
      (-(A ω)ᴴ * Q - Q * A ω).PosSemidef}
  have hconv : ∀ ω, Convex ℝ (S ω) := by
    intro ω Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
    rcases hQ₁ with ⟨hQ₁_psd, hQ₁_norm, hQ₁_eq, hQ₁_kyp⟩
    rcases hQ₂ with ⟨hQ₂_psd, hQ₂_norm, hQ₂_eq, hQ₂_kyp⟩
    refine ⟨(hQ₁_psd.smul ha).add (hQ₂_psd.smul hb), ?_, ?_, ?_⟩
    · rw [hclm_eq] at hQ₁_norm hQ₂_norm ⊢
      let L := _root_.Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      calc ‖L (a • Q₁ + b • Q₂)‖
          = ‖(a : ℂ) • L Q₁ + (b : ℂ) • L Q₂‖ := by
            rw [map_add, RCLike.real_smul_eq_coe_smul (K := ℂ) a Q₁,
              RCLike.real_smul_eq_coe_smul (K := ℂ) b Q₂, map_smul, map_smul]
            rfl
        _ ≤ ‖(a : ℂ) • L Q₁‖ + ‖(b : ℂ) • L Q₂‖ := norm_add_le _ _
        _ = a * ‖L Q₁‖ + b * ‖L Q₂‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * R + b * R :=
            add_le_add (mul_le_mul_of_nonneg_left hQ₁_norm ha)
              (mul_le_mul_of_nonneg_left hQ₂_norm hb)
        _ = R := by rw [← add_mul, hab, one_mul]
    · calc C ω = (a + b) • C ω := by rw [hab, one_smul]
        _ = a • C ω + b • C ω := add_smul a b (C ω)
        _ = a • ((B ω)ᴴ * Q₁) + b • ((B ω)ᴴ * Q₂) :=
            congrArg₂ (· + ·) (congrArg (a • ·) hQ₁_eq) (congrArg (b • ·) hQ₂_eq)
        _ = (B ω)ᴴ * (a • Q₁ + b • Q₂) := by
            rw [_root_.Matrix.mul_add, _root_.Matrix.mul_smul, _root_.Matrix.mul_smul]
    · have hkyp_lin :
          -(A ω)ᴴ * (a • Q₁ + b • Q₂) - (a • Q₁ + b • Q₂) * A ω =
            a • (-(A ω)ᴴ * Q₁ - Q₁ * A ω) + b • (-(A ω)ᴴ * Q₂ - Q₂ * A ω) := by
        simp only [_root_.Matrix.mul_add, _root_.Matrix.add_mul, _root_.Matrix.mul_smul,
          _root_.Matrix.smul_mul, smul_sub]
        abel
      rw [hkyp_lin]
      exact (hQ₁_kyp.smul ha).add (hQ₂_kyp.smul hb)
  have hclosed : IsClosed {p : E × _root_.Matrix (Fin n) (Fin n) ℂ | p.2 ∈ S p.1} := by
    have hcl₁ : IsClosed {p : E × _root_.Matrix (Fin n) (Fin n) ℂ | p.2.PosSemidef} :=
      isClosed_setOfPred_posSemidef.preimage continuous_snd
    have hcl₂ : IsClosed
        {p : E × _root_.Matrix (Fin n) (Fin n) ℂ |
          ‖(_root_.Matrix.toEuclideanLin p.2).toContinuousLinearMap‖ ≤ R} := by
      simp_rw [hclm_eq]
      exact isClosed_Iic.preimage
        (continuous_norm.comp (_root_.Matrix.continuous_toEuclideanCLM.comp continuous_snd))
    have hcl₃ : IsClosed
        {p : E × _root_.Matrix (Fin n) (Fin n) ℂ | C p.1 = (B p.1)ᴴ * p.2} :=
      isClosed_eq (C.continuous.comp continuous_fst)
        (((B.continuous.comp continuous_fst).matrix_conjTranspose).matrix_mul continuous_snd)
    have hcl₄ : IsClosed
        {p : E × _root_.Matrix (Fin n) (Fin n) ℂ |
          (-(A p.1)ᴴ * p.2 - p.2 * A p.1).PosSemidef} := by
      have hcont_kyp : Continuous (fun p : E × _root_.Matrix (Fin n) (Fin n) ℂ ↦
          -(A p.1)ᴴ * p.2 - p.2 * A p.1) :=
        ((((A.continuous.comp continuous_fst).matrix_conjTranspose.neg).matrix_mul
          continuous_snd).sub (continuous_snd.matrix_mul (A.continuous.comp continuous_fst)))
      exact isClosed_setOfPred_posSemidef.preimage hcont_kyp
    convert ((hcl₁.inter hcl₂).inter hcl₃).inter hcl₄ using 1
    ext p
    simp only [S, _root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff]
    tauto
  exact exists_measurable_matrix_selector_of_isClosed h hconv (fun _ _ hQ ↦ hQ.2.1) hclosed

end Matrix

/-! ### Positive and negative benchmark witnesses -/

namespace Set

/-- Negative witness: the two-point compact set `{-1, 1} ⊆ ℝ` is not convex, as the midpoint `0`
of `-1` and `1` lies outside `{-1, 1}`. -/
theorem not_convex_pair_neg_one_one : ¬ Convex ℝ ({-1, 1} : _root_.Set ℝ) := by
  intro hconv
  have hmem := hconv (by simp : (-1 : ℝ) ∈ ({-1, 1} : _root_.Set ℝ))
    (by simp : (1 : ℝ) ∈ ({-1, 1} : _root_.Set ℝ))
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hmem

/-- Sharpness witness for convexity in `PaperLib.Set.eq_of_isMinOn_norm_of_convex` and
`PaperLib.Set.existsUnique_isMinOn_norm_of_isClosed_isBounded_convex`: on the nonempty closed
bounded non-convex set `{-1, 1} ⊆ ℝ`, both `-1` and `1` minimize the norm, so the minimum-norm
element is not unique. -/
theorem not_existsUnique_isMinOn_norm_pair_neg_one_one :
    ¬ ∃! y : ℝ, y ∈ ({-1, 1} : _root_.Set ℝ) ∧ IsMinOn norm ({-1, 1} : _root_.Set ℝ) y := by
  rintro ⟨y, -, huniq⟩
  have hmin_neg : IsMinOn norm ({-1, 1} : _root_.Set ℝ) (-1) := by
    rw [isMinOn_iff]
    rintro z (rfl | rfl) <;> norm_num
  have hmin_pos : IsMinOn norm ({-1, 1} : _root_.Set ℝ) 1 := by
    rw [isMinOn_iff]
    rintro z (rfl | rfl) <;> norm_num
  have h1 : (-1 : ℝ) = y := huniq (-1) ⟨by simp, hmin_neg⟩
  have h2 : (1 : ℝ) = y := huniq 1 ⟨by simp, hmin_pos⟩
  linarith

end Set

namespace MeasureTheory

/-- Positive witness for `PaperLib.MeasureTheory.exists_measurable_selector_of_isClosed_graph`: the
moving interval multifunction `x ↦ Set.Icc (x : ℝ) ((x : ℝ) + 1)` on `Set.Icc (0 : ℝ) 1` has
nonempty convex values inside the compact interval `Set.Icc (0 : ℝ) 2` and closed graph, hence
admits a Borel measurable selector whose minimum-norm representative at `x` equals `(x : ℝ)`. -/
theorem exists_measurable_selector_Icc_add_one :
    ∃ s : _root_.Set.Icc (0 : ℝ) 1 → ℝ,
      Measurable s ∧ ∀ x : _root_.Set.Icc (0 : ℝ) 1,
        s x ∈ _root_.Set.Icc (x : ℝ) ((x : ℝ) + 1) ∧ s x = (x : ℝ) := by
  have hK : ∀ x : _root_.Set.Icc (0 : ℝ) 1,
      _root_.Set.Icc (x : ℝ) ((x : ℝ) + 1) ⊆ _root_.Set.Icc (0 : ℝ) 2 := by
    intro x y hy
    exact ⟨x.2.1.trans hy.1, hy.2.trans (by linarith [x.2.2])⟩
  have hne : ∀ x : _root_.Set.Icc (0 : ℝ) 1,
      (_root_.Set.Icc (x : ℝ) ((x : ℝ) + 1)).Nonempty :=
    fun x ↦ _root_.Set.nonempty_Icc.mpr (by linarith)
  have hconv : ∀ x : _root_.Set.Icc (0 : ℝ) 1,
      Convex ℝ (_root_.Set.Icc (x : ℝ) ((x : ℝ) + 1)) :=
    fun x ↦ convex_Icc (x : ℝ) ((x : ℝ) + 1)
  have hclosed : IsClosed
      {p : _root_.Set.Icc (0 : ℝ) 1 × ℝ | p.2 ∈ _root_.Set.Icc (p.1 : ℝ) ((p.1 : ℝ) + 1)} := by
    have h1 : IsClosed {p : _root_.Set.Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) ≤ p.2} :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_snd
    have h2 : IsClosed {p : _root_.Set.Icc (0 : ℝ) 1 × ℝ | p.2 ≤ (p.1 : ℝ) + 1} :=
      isClosed_le continuous_snd
        ((continuous_subtype_val.comp continuous_fst).add continuous_const)
    exact h1.inter h2
  obtain ⟨s, hs_meas, hs_spec⟩ :=
    exists_measurable_minNorm_selector_of_isClosed_graph isCompact_Icc hK hne hconv hclosed
  refine ⟨s, hs_meas, fun x ↦ ⟨(hs_spec x).1, ?_⟩⟩
  have hx_min : IsMinOn norm (_root_.Set.Icc (x : ℝ) ((x : ℝ) + 1)) (x : ℝ) := by
    rw [isMinOn_iff]
    intro y hy
    rw [Real.norm_of_nonneg x.2.1, Real.norm_of_nonneg (x.2.1.trans hy.1)]
    exact hy.1
  exact PaperLib.Set.eq_of_isMinOn_norm_of_convex (hconv x) (hs_spec x).1
    (_root_.Set.left_mem_Icc.mpr (by linarith)) (hs_spec x).2 hx_min

end MeasureTheory

namespace Matrix

open scoped ComplexOrder _root_.Matrix

/-- Positive non-degenerate `2 × 2` witness for
`PaperLib.Matrix.exists_measurable_psd_kyp_selector`: for `A(ω) = -I₂`, `B(ω) = I₂`, and
`C(ω) = sin²(ω) I₂` on `ℝ`, the KYP feasibility hypotheses hold uniformly with bound `R = 1` and
yield a Borel measurable positive-semidefinite selector `Qtilde : ℝ → Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_measurable_psd_kyp_selector_sinSq :
    ∃ Qtilde : ℝ → _root_.Matrix (Fin 2) (Fin 2) ℂ,
      Measurable Qtilde ∧
        ∀ ω : ℝ,
          (Qtilde ω).PosSemidef ∧
            ‖(_root_.Matrix.toEuclideanLin (Qtilde ω)).toContinuousLinearMap‖ ≤ 1 ∧
            ((Real.sin ω ^ 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)) =
              (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Qtilde ω ∧
            (-(-1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Qtilde ω -
              Qtilde ω * (-1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  let A : C(ℝ, _root_.Matrix (Fin 2) (Fin 2) ℂ) := ContinuousMap.const ℝ (-1)
  let B : C(ℝ, _root_.Matrix (Fin 2) (Fin 2) ℂ) := ContinuousMap.const ℝ 1
  let C : C(ℝ, _root_.Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun ω ↦ (Real.sin ω ^ 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ),
      (Real.continuous_sin.pow 2).smul continuous_const⟩
  refine exists_measurable_psd_kyp_selector (A := A) (B := B) (C := C) (R := 1) fun ω ↦ ?_
  let Q : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.sin ω ^ 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)
  have hsin_nonneg : 0 ≤ Real.sin ω ^ 2 := sq_nonneg (Real.sin ω)
  have hsin_le_one : Real.sin ω ^ 2 ≤ 1 := Real.sin_sq_le_one ω
  have hQ_psd : Q.PosSemidef := _root_.Matrix.PosSemidef.one.smul hsin_nonneg
  refine ⟨Q, hQ_psd, ?_, ?_, ?_⟩
  · open scoped _root_.Matrix.Norms.L2Operator in
    have hnorm : ‖Q‖ ≤ 1 := by
      calc ‖(Real.sin ω ^ 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)‖
          = |Real.sin ω ^ 2| * ‖(1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)‖ := by
            let := _root_.Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * 1 := by
            gcongr
            · rw [abs_of_nonneg hsin_nonneg]
              exact hsin_le_one
            · exact _root_.Matrix.l2_opNorm_one_le
        _ = 1 := mul_one 1
    exact hnorm
  · simp [B, C, Q]
  · have hkyp : -(-1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Q -
        Q * (-1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) = Q + Q := by
      simp only [_root_.Matrix.conjTranspose_neg, _root_.Matrix.conjTranspose_one, neg_neg,
        one_mul, mul_neg, mul_one, sub_neg_eq_add]
    simpa [A, hkyp] using hQ_psd.add hQ_psd

end Matrix

end PaperLib

end
