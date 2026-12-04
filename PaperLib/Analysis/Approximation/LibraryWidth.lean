module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Library Widths and Entropy Numbers of Subsets of Normed Spaces

This module develops pointwise and worst-case library approximation errors
(`Metric.libraryApproxError`, `Metric.worstLibraryError`), the $(m, N)$-library width
`Metric.libraryWidth` of subsets of seminormed vector spaces, and the external entropy numbers
`Metric.entropyNumber` in metric spaces, together with exact comparison theorems bridging library
widths to Kolmogorov $n$-widths (`Metric.kolmogorovWidth`) and external covering numbers
(`Metric.externalCoveringNumber`), and concrete separating witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Metric.infDist_vadd_set`: translation equivariance of `Metric.infDist` under `x₀ +ᵥ s`.
* `Metric.libraryApproxError`, `Metric.libraryApproxError_def`,
  `Metric.libraryApproxError_nonneg`, `Metric.libraryApproxError_le_infDist`,
  `Metric.exists_infDist_eq_libraryApproxError`, `Metric.le_libraryApproxError_iff`,
  `Metric.libraryApproxError_eq_zero_of_mem`, `Metric.libraryApproxError_rank_zero`:
  pointwise library approximation error calculus.
* `Metric.worstLibraryError`, `Metric.worstLibraryError_def`,
  `Metric.bddAbove_image_libraryApproxError_of_isBounded`, `Metric.worstLibraryError_nonneg`,
  `Metric.worstLibraryError_le`, `Metric.libraryApproxError_le_worstLibraryError`,
  `Metric.worstLibraryError_le_iff`, `Metric.worstLibraryError_empty`,
  `Metric.worstLibraryError_mono_set`,
  `Metric.worstLibraryError_singleton_eq_worstApproxError_vadd`:
  worst-case library approximation error calculus and singleton-library reduction to
  `Metric.worstApproxError`.
* `Metric.libraryWidth`, `Metric.libraryWidth_def`, `Metric.libraryWidth_nonneg`,
  `Metric.libraryWidth_le_worstLibraryError`,
  `Metric.libraryWidth_le_of_forall_libraryApproxError_le`,
  `Metric.libraryWidth_le_of_forall_exists_dist_le`, `Metric.le_libraryWidth_iff`,
  `Metric.libraryWidth_empty`, `Metric.libraryWidth_antitone_dim`,
  `Metric.libraryWidth_antitone_card`, `Metric.libraryWidth_mono_set`,
  `Metric.libraryWidth_smul`, `Metric.libraryWidth_eq_zero_of_subset_iUnion`:
  $(m, N)$-library width calculus.
* `Metric.libraryWidth_one_eq_sInf_kolmogorovWidth_vadd`,
  `Metric.libraryWidth_one_le_kolmogorovWidth`,
  `Metric.kolmogorovWidth_succ_le_libraryWidth_one`:
  two-sided comparison between $d_{m, 1}(S)$ and Kolmogorov widths $d_m(S)$, $d_{m + 1}(S)$.
* `Metric.entropyNumber`, `Metric.entropyNumber_def`, `Metric.entropyNumber_nonneg`,
  `Metric.entropyNumber_le_of_isCover`, `Metric.le_entropyNumber_iff`,
  `Metric.entropyNumber_antitone`, `Metric.libraryWidth_zero_eq_sInf_externalCoveringNumber`,
  `Metric.libraryWidth_zero_two_pow_eq_entropyNumber`:
  external entropy numbers and exact identification $d_{0, 2^n}(S) = \varepsilon_n(S)$.
* `Metric.libraryWidth_euclideanTwo_closedBall_zero_one`,
  `Metric.libraryWidth_euclideanTwo_threePts_zero_one`,
  `Metric.libraryWidth_euclideanTwo_threePts_zero_two`,
  `Metric.entropyNumber_euclideanTwo_threePts_one`,
  `Metric.libraryWidth_euclideanTwo_threePts_one_one`:
  nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open scoped NNReal Pointwise

namespace Metric

/-! ### Pointwise Library Approximation Error -/

section LibraryApproxError

/-- Translating a target set `s` by `x₀` shifts point-to-set distance by `-x₀`. -/
theorem infDist_vadd_set {E : Type*} [SeminormedAddCommGroup E] (x x₀ : E) (s : Set E) :
    Metric.infDist x (x₀ +ᵥ s) = Metric.infDist (-x₀ + x) s := by
  have hiso : Isometry ((-x₀ +ᵥ ·) : E → E) := isometry_vadd E (-x₀)
  have himg : (-x₀ +ᵥ ·) '' (x₀ +ᵥ s) = s := by
    ext y
    simp [Set.mem_vadd_set]
  rw [← Metric.infDist_image hiso, himg, vadd_eq_add]

section Semiring

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Pointwise approximation error of `x : E` by a finite library
`L : Fin N → E × Submodule 𝕜 E` of affine subspaces `(L i).1 +ᵥ (L i).2`. When `N = 0`, `sInf ∅`
defaults to `0` on `ℝ`; quantitative lower bounds require `0 < N`. -/
noncomputable def libraryApproxError {N : ℕ} (x : E) (L : Fin N → E × Submodule 𝕜 E) : ℝ :=
  sInf ((fun i ↦ Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E))) '' Set.univ)

/-- Definitional formula for `Metric.libraryApproxError`. -/
theorem libraryApproxError_def {N : ℕ} (x : E) (L : Fin N → E × Submodule 𝕜 E) :
    libraryApproxError x L =
      sInf ((fun i ↦ Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E))) '' Set.univ) :=
  rfl

/-- The pointwise library approximation error is always nonnegative. -/
theorem libraryApproxError_nonneg {N : ℕ} (x : E) (L : Fin N → E × Submodule 𝕜 E) :
    0 ≤ libraryApproxError x L :=
  Real.sInf_nonneg <| by
    rintro _ ⟨i, -, rfl⟩
    exact Metric.infDist_nonneg

private lemma bddBelow_libraryApproxErrorSet {N : ℕ} (x : E)
    (L : Fin N → E × Submodule 𝕜 E) :
    BddBelow ((fun i ↦ Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E))) '' Set.univ) :=
  ⟨0, by rintro _ ⟨j, -, rfl⟩; exact Metric.infDist_nonneg⟩

/-- The pointwise library approximation error is bounded above by the distance to each affine
subspace in the library. -/
theorem libraryApproxError_le_infDist {N : ℕ} (x : E) (L : Fin N → E × Submodule 𝕜 E)
    (i : Fin N) :
    libraryApproxError x L ≤ Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E)) :=
  csInf_le (bddBelow_libraryApproxErrorSet x L) ⟨i, Set.mem_univ i, rfl⟩

/-- For a nonempty library (`0 < N`), some library member attains `Metric.libraryApproxError`. -/
theorem exists_infDist_eq_libraryApproxError {N : ℕ} (hN : 0 < N) (x : E)
    (L : Fin N → E × Submodule 𝕜 E) :
    ∃ i : Fin N, Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E)) = libraryApproxError x L := by
  have hne : ((fun i ↦ Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E))) '' Set.univ).Nonempty :=
    ⟨_, ⟨⟨0, hN⟩, Set.mem_univ _, rfl⟩⟩
  simpa [libraryApproxError_def] using
    (Set.finite_univ.image _).isClosed.csInf_mem hne (bddBelow_libraryApproxErrorSet x L)

/-- Lower-bound characterization of `Metric.libraryApproxError` for a nonempty library
(`0 < N`). -/
theorem le_libraryApproxError_iff {N : ℕ} (hN : 0 < N) {x : E}
    {L : Fin N → E × Submodule 𝕜 E} {r : ℝ} :
    r ≤ libraryApproxError x L ↔
      ∀ i : Fin N, r ≤ Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E)) := by
  have hne : ((fun i ↦ Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E))) '' Set.univ).Nonempty :=
    ⟨_, ⟨⟨0, hN⟩, Set.mem_univ _, rfl⟩⟩
  rw [libraryApproxError_def, le_csInf_iff (bddBelow_libraryApproxErrorSet x L) hne,
    Set.forall_mem_image]
  simp

/-- If `x` lies in one of the affine subspaces `(L i).1 +ᵥ (L i).2`, then
`Metric.libraryApproxError x L = 0`. -/
theorem libraryApproxError_eq_zero_of_mem {N : ℕ} {x : E} {L : Fin N → E × Submodule 𝕜 E}
    {i : Fin N} (hx : x ∈ (L i).1 +ᵥ ((L i).2 : Set E)) :
    libraryApproxError x L = 0 :=
  le_antisymm
    ((libraryApproxError_le_infDist x L i).trans (Metric.infDist_zero_of_mem hx).le)
    (libraryApproxError_nonneg x L)

end Semiring

section DivisionRing

private lemma infDist_vadd_eq_dist_of_rank_le_zero {𝕜 E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (x x₀ : E) {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ 0) :
    Metric.infDist x (x₀ +ᵥ (V : Set E)) = dist x x₀ := by
  have hbot : V = ⊥ := Submodule.rank_eq_zero.mp (by simpa using hV)
  subst hbot
  simp [Set.vadd_set_singleton, Metric.infDist_singleton]

/-- Over a division ring, the approximation error of `x` by a nonempty library (`0 < N`) of
rank-`0` affine subspaces equals the minimum distance from `x` to the library centers `(L i).1`. -/
theorem libraryApproxError_rank_zero {𝕜 E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {N : ℕ} (hN : 0 < N) (x : E)
    (L : Fin N → E × Submodule 𝕜 E) (hL : ∀ i, Module.rank 𝕜 (L i).2 ≤ 0) :
    libraryApproxError x L =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun i ↦ dist x (L i).1) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ dist x (L i).1)
    rw [hi, ← infDist_vadd_eq_dist_of_rank_le_zero x (L i).1 (hL i)]
    exact libraryApproxError_le_infDist x L i
  · rw [le_libraryApproxError_iff hN]
    intro i
    rw [infDist_vadd_eq_dist_of_rank_le_zero x (L i).1 (hL i)]
    exact Finset.inf'_le (fun j ↦ dist x (L j).1) (Finset.mem_univ i)

end DivisionRing

end LibraryApproxError

/-! ### Worst-Case Library Approximation Error -/

section WorstLibraryError

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Worst-case approximation error of a subset `S : Set E` by a finite library
`L : Fin N → E × Submodule 𝕜 E`, defined as `sSup ((fun x ↦ libraryApproxError x L) '' S)`.
Because `sSup` on `ℝ` defaults to `0` on empty or unbounded sets, quantitative lemmas carry
explicit `S.Nonempty` and `BddAbove` (or `Bornology.IsBounded S`) hypotheses. -/
noncomputable def worstLibraryError {N : ℕ} (S : Set E) (L : Fin N → E × Submodule 𝕜 E) : ℝ :=
  sSup ((fun x ↦ libraryApproxError x L) '' S)

/-- Definitional formula for `Metric.worstLibraryError`. -/
theorem worstLibraryError_def {N : ℕ} (S : Set E) (L : Fin N → E × Submodule 𝕜 E) :
    worstLibraryError S L = sSup ((fun x ↦ libraryApproxError x L) '' S) :=
  rfl

/-- On any bounded subset `S : Set E`, the pointwise library errors `libraryApproxError x L` are
bounded above for every nonempty library `L` (`0 < N`). -/
theorem bddAbove_image_libraryApproxError_of_isBounded {N : ℕ} (hN : 0 < N) {S : Set E}
    (hS : Bornology.IsBounded S) (L : Fin N → E × Submodule 𝕜 E) :
    BddAbove ((fun x ↦ libraryApproxError x L) '' S) := by
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨C, hC⟩ := hS.subset_closedBall (L i₀).1
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxC : dist x (L i₀).1 ≤ C := by
    simpa [Metric.mem_closedBall] using hC hx
  have hmem : (L i₀).1 ∈ (L i₀).1 +ᵥ ((L i₀).2 : Set E) :=
    ⟨0, (L i₀).2.zero_mem, by simp⟩
  exact ((libraryApproxError_le_infDist x L i₀).trans (Metric.infDist_le_dist_of_mem hmem)).trans
    hxC

/-- The worst-case library approximation error is always nonnegative. -/
theorem worstLibraryError_nonneg {N : ℕ} (S : Set E) (L : Fin N → E × Submodule 𝕜 E) :
    0 ≤ worstLibraryError S L :=
  Real.sSup_nonneg <| by
    rintro _ ⟨x, -, rfl⟩
    exact libraryApproxError_nonneg x L

/-- A nonnegative uniform bound on `Metric.libraryApproxError x L` over `S` bounds
`Metric.worstLibraryError S L`. -/
theorem worstLibraryError_le {N : ℕ} {S : Set E} {L : Fin N → E × Submodule 𝕜 E} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x ∈ S, libraryApproxError x L ≤ r) :
    worstLibraryError S L ≤ r :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

/-- Every element of `S` has library error at most `Metric.worstLibraryError S L`, provided the
error image is bounded above. -/
theorem libraryApproxError_le_worstLibraryError {N : ℕ} {S : Set E}
    {L : Fin N → E × Submodule 𝕜 E} (hbdd : BddAbove ((fun x ↦ libraryApproxError x L) '' S))
    {x : E} (hx : x ∈ S) :
    libraryApproxError x L ≤ worstLibraryError S L :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `Metric.worstLibraryError S L` for nonempty subsets with
bounded library-error image. -/
theorem worstLibraryError_le_iff {N : ℕ} {S : Set E} {L : Fin N → E × Submodule 𝕜 E}
    (hS : S.Nonempty) (hbdd : BddAbove ((fun x ↦ libraryApproxError x L) '' S)) {r : ℝ} :
    worstLibraryError S L ≤ r ↔ ∀ x ∈ S, libraryApproxError x L ≤ r := by
  rw [worstLibraryError_def, csSup_le_iff hbdd (hS.image _), Set.forall_mem_image]

/-- The worst-case library approximation error of the empty set is `0`. -/
@[simp]
theorem worstLibraryError_empty {N : ℕ} (L : Fin N → E × Submodule 𝕜 E) :
    worstLibraryError (∅ : Set E) L = 0 := by
  simp [worstLibraryError_def]

/-- Worst-case library error is monotone in the approximated set `S`, provided the larger set has
bounded error image. -/
theorem worstLibraryError_mono_set {N : ℕ} {S₁ S₂ : Set E} {L : Fin N → E × Submodule 𝕜 E}
    (hsub : S₁ ⊆ S₂) (hbdd : BddAbove ((fun x ↦ libraryApproxError x L) '' S₂)) :
    worstLibraryError S₁ L ≤ worstLibraryError S₂ L :=
  worstLibraryError_le (worstLibraryError_nonneg S₂ L) fun _ hx ↦
    libraryApproxError_le_worstLibraryError hbdd (hsub hx)

private lemma libraryApproxError_singleton (x x₀ : E) (V : Submodule 𝕜 E) :
    libraryApproxError x (fun _ : Fin 1 ↦ (x₀, V)) =
      Metric.infDist x (x₀ +ᵥ (V : Set E)) := by
  refine le_antisymm (libraryApproxError_le_infDist x _ 0) ?_
  rw [le_libraryApproxError_iff (by norm_num : 0 < 1)]
  intro _
  exact le_rfl

/-- For a single-element library `(x₀, V)`, the worst-case library error on `S` equals the
worst-case subspace approximation error `Metric.worstApproxError` on the translated set
`(-x₀) +ᵥ S`. -/
theorem worstLibraryError_singleton_eq_worstApproxError_vadd (S : Set E) (x₀ : E)
    (V : Submodule 𝕜 E) :
    worstLibraryError S (fun _ : Fin 1 ↦ (x₀, V)) = worstApproxError ((-x₀) +ᵥ S) V := by
  rw [worstLibraryError_def, worstApproxError_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x₀ + x, ⟨x, hx, rfl⟩, ?_⟩
    rw [libraryApproxError_singleton, infDist_vadd_set]
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [libraryApproxError_singleton, infDist_vadd_set]

end WorstLibraryError

/-! ### $(m, N)$-Library Width -/

section LibraryWidth

section Semiring

/-- The $(m, N)$-library width of a subset `S : Set E` over a scalar semiring `𝕜`: the infimum
of `Metric.worstLibraryError S L` over all `N`-element libraries `L : Fin N → E × Submodule 𝕜 E`
whose linear components `(L i).2` have rank at most `m` and whose pointwise errors on `S` are
bounded above. -/
noncomputable def libraryWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m N : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ L : Fin N → E × Submodule 𝕜 E, (∀ i, Module.rank 𝕜 (L i).2 ≤ m) ∧
    BddAbove ((fun x ↦ libraryApproxError x L) '' S) ∧ worstLibraryError S L = r }

/-- Definitional formula for `Metric.libraryWidth`. -/
theorem libraryWidth_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m N : ℕ) :
    libraryWidth 𝕜 S m N =
      sInf { r : ℝ | ∃ L : Fin N → E × Submodule 𝕜 E, (∀ i, Module.rank 𝕜 (L i).2 ≤ m) ∧
        BddAbove ((fun x ↦ libraryApproxError x L) '' S) ∧ worstLibraryError S L = r } :=
  rfl

private lemma bddBelow_libraryWidthSet (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m N : ℕ) :
    BddBelow { r : ℝ | ∃ L : Fin N → E × Submodule 𝕜 E, (∀ i, Module.rank 𝕜 (L i).2 ≤ m) ∧
      BddAbove ((fun x ↦ libraryApproxError x L) '' S) ∧ worstLibraryError S L = r } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨L, -, -, rfl⟩
  exact worstLibraryError_nonneg S L

/-- The $(m, N)$-library width is always nonnegative. -/
theorem libraryWidth_nonneg (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m N : ℕ) :
    0 ≤ libraryWidth 𝕜 S m N :=
  Real.sInf_nonneg <| by
    rintro _ ⟨L, -, -, rfl⟩
    exact worstLibraryError_nonneg S L

section ImplicitScalar

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Every admissible library `L` of rank at most `m` with bounded error image gives an upper bound
on `Metric.libraryWidth 𝕜 S m N`. -/
theorem libraryWidth_le_worstLibraryError {S : Set E} {m N : ℕ}
    {L : Fin N → E × Submodule 𝕜 E} (hL : ∀ i, Module.rank 𝕜 (L i).2 ≤ m)
    (hbdd : BddAbove ((fun x ↦ libraryApproxError x L) '' S)) :
    libraryWidth 𝕜 S m N ≤ worstLibraryError S L :=
  csInf_le (bddBelow_libraryWidthSet 𝕜 S m N) ⟨L, hL, hbdd, rfl⟩

/-- If an admissible library `L` of rank at most `m` approximates every `x ∈ S` within a
nonnegative tolerance `r`, then `Metric.libraryWidth 𝕜 S m N ≤ r`. -/
theorem libraryWidth_le_of_forall_libraryApproxError_le {S : Set E} {m N : ℕ}
    {L : Fin N → E × Submodule 𝕜 E} (hL : ∀ i, Module.rank 𝕜 (L i).2 ≤ m) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x ∈ S, libraryApproxError x L ≤ r) :
    libraryWidth 𝕜 S m N ≤ r := by
  have hbdd : BddAbove ((fun x ↦ libraryApproxError x L) '' S) :=
    ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  exact (libraryWidth_le_worstLibraryError hL hbdd).trans (worstLibraryError_le hr h)

/-- If `S` is contained in the union of the affine subspaces `(L i).1 +ᵥ (L i).2` of an
admissible library `L` of rank at most `m`, then `Metric.libraryWidth 𝕜 S m N = 0`. -/
theorem libraryWidth_eq_zero_of_subset_iUnion {S : Set E} {m N : ℕ}
    {L : Fin N → E × Submodule 𝕜 E} (hL : ∀ i, Module.rank 𝕜 (L i).2 ≤ m)
    (hsub : S ⊆ ⋃ i : Fin N, (L i).1 +ᵥ ((L i).2 : Set E)) :
    libraryWidth 𝕜 S m N = 0 := by
  refine le_antisymm ?_ (libraryWidth_nonneg 𝕜 S m N)
  refine libraryWidth_le_of_forall_libraryApproxError_le hL le_rfl fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hx)
  exact (libraryApproxError_eq_zero_of_mem hi).le

end ImplicitScalar

private lemma libraryWidth_card_zero (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m : ℕ) :
    libraryWidth 𝕜 S m 0 = 0 := by
  refine le_antisymm ?_ (libraryWidth_nonneg 𝕜 S m 0)
  refine libraryWidth_le_of_forall_libraryApproxError_le
    (L := Fin.elim0) (fun i ↦ Fin.elim0 i) le_rfl fun x _ ↦ ?_
  simp [libraryApproxError_def]

end Semiring

section NontrivialSemiring

private lemma nonempty_libraryWidthSet_of_isBounded (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) (m : ℕ) {N : ℕ} (hN : 0 < N) :
    { r : ℝ | ∃ L : Fin N → E × Submodule 𝕜 E, (∀ i, Module.rank 𝕜 (L i).2 ≤ m) ∧
      BddAbove ((fun x ↦ libraryApproxError x L) '' S) ∧ worstLibraryError S L = r }.Nonempty :=
  ⟨worstLibraryError S (fun _ : Fin N ↦ (0, (⊥ : Submodule 𝕜 E))),
    fun _ : Fin N ↦ (0, (⊥ : Submodule 𝕜 E)),
    fun _ ↦ (by simp),
    bddAbove_image_libraryApproxError_of_isBounded hN hS _, rfl⟩

/-- If every point of `S` lies within distance `r ≥ 0` of some center `c i` (`i : Fin N`), then
`Metric.libraryWidth 𝕜 S m N ≤ r` for every `m : ℕ`. -/
theorem libraryWidth_le_of_forall_exists_dist_le (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (m : ℕ) {N : ℕ}
    (c : Fin N → E) {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, ∃ i : Fin N, dist x (c i) ≤ r) :
    libraryWidth 𝕜 S m N ≤ r := by
  let L : Fin N → E × Submodule 𝕜 E := fun i ↦ (c i, (⊥ : Submodule 𝕜 E))
  refine libraryWidth_le_of_forall_libraryApproxError_le (L := L) (fun _ ↦ by simp) hr
    fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := h x hx
  have hmem : c i ∈ (L i).1 +ᵥ ((L i).2 : Set E) := ⟨0, (L i).2.zero_mem, by simp [L]⟩
  exact ((libraryApproxError_le_infDist x L i).trans (Metric.infDist_le_dist_of_mem hmem)).trans hi

/-- Lower-bound characterization of `Metric.libraryWidth 𝕜 S m N` on any bounded subset `S` for
every nonempty library size `0 < N`: a real number `r` lies below `d_{m, N}(S)` if and only if
it lies below `Metric.worstLibraryError S L` for every rank-`≤ m` library `L`. -/
theorem le_libraryWidth_iff {𝕜 E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {m N : ℕ} (hN : 0 < N) {r : ℝ} :
    r ≤ libraryWidth 𝕜 S m N ↔
      ∀ L : Fin N → E × Submodule 𝕜 E, (∀ i, Module.rank 𝕜 (L i).2 ≤ m) →
        r ≤ worstLibraryError S L := by
  rw [libraryWidth_def,
    le_csInf_iff (bddBelow_libraryWidthSet 𝕜 S m N)
      (nonempty_libraryWidthSet_of_isBounded 𝕜 hS m hN)]
  constructor
  · intro h L hL
    exact h (worstLibraryError S L)
      ⟨L, hL, bddAbove_image_libraryApproxError_of_isBounded hN hS L, rfl⟩
  · rintro h _ ⟨L, hL, -, rfl⟩
    exact h L hL

/-- The $(m, N)$-library width of the empty set is `0`. -/
@[simp]
theorem libraryWidth_empty (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (m N : ℕ) :
    libraryWidth 𝕜 (∅ : Set E) m N = 0 :=
  le_antisymm
    (libraryWidth_le_of_forall_libraryApproxError_le
      (L := fun _ : Fin N ↦ (0, (⊥ : Submodule 𝕜 E))) (fun _ ↦ by simp) le_rfl (by simp))
    (libraryWidth_nonneg 𝕜 ∅ m N)

/-- On any bounded subset `S`, the library width `Metric.libraryWidth 𝕜 S m N` is antitone
(nonincreasing) in the subspace dimension bound `m`. -/
theorem libraryWidth_antitone_dim (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (N : ℕ) :
    Antitone (fun m ↦ libraryWidth 𝕜 S m N) := by
  intro m₁ m₂ hm
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [libraryWidth_card_zero]
  · refine (le_libraryWidth_iff hS hN).mpr fun L hL ↦ ?_
    exact libraryWidth_le_worstLibraryError
      (fun i ↦ (hL i).trans (by exact_mod_cast hm))
      (bddAbove_image_libraryApproxError_of_isBounded hN hS L)

/-- On any bounded subset `S`, the library width `Metric.libraryWidth 𝕜 S m N` is antitone
(nonincreasing) in the positive library size `N` (`0 < N₁ ≤ N₂`). The guard `0 < N₁` excludes
the degenerate empty-library totalization `sInf ∅ = 0`. -/
theorem libraryWidth_antitone_card (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (m : ℕ) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂) :
    libraryWidth 𝕜 S m N₂ ≤ libraryWidth 𝕜 S m N₁ := by
  have hN₂ : 0 < N₂ := lt_of_lt_of_le hN₁ hN
  refine (le_libraryWidth_iff hS hN₁).mpr fun L₁ hL₁ ↦ ?_
  let idx : Fin N₂ → Fin N₁ := fun j ↦ if hj : (j : ℕ) < N₁ then ⟨j, hj⟩ else ⟨0, hN₁⟩
  let L₂ : Fin N₂ → E × Submodule 𝕜 E := fun j ↦ L₁ (idx j)
  have hL₂ : ∀ j, Module.rank 𝕜 (L₂ j).2 ≤ m := fun j ↦ hL₁ (idx j)
  have hpt : ∀ x : E, libraryApproxError x L₂ = libraryApproxError x L₁ := by
    intro x
    refine le_antisymm ?_ ?_
    · rw [le_libraryApproxError_iff hN₁]
      intro i
      have hidx : idx (Fin.castLE hN i) = i := by ext; simp [idx, i.isLt]
      have hLi : L₂ (Fin.castLE hN i) = L₁ i := by simp [L₂, hidx]
      rw [← hLi]
      exact libraryApproxError_le_infDist x L₂ (Fin.castLE hN i)
    · rw [le_libraryApproxError_iff hN₂]
      intro j
      exact libraryApproxError_le_infDist x L₁ (idx j)
  have hworst : worstLibraryError S L₂ = worstLibraryError S L₁ := by
    simp only [worstLibraryError_def, hpt]
  rw [← hworst]
  exact libraryWidth_le_worstLibraryError hL₂
    (bddAbove_image_libraryApproxError_of_isBounded hN₂ hS L₂)

/-- Library width is monotone under subset inclusion when the larger set is bounded. -/
theorem libraryWidth_mono_set (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂)
    (hS₂ : Bornology.IsBounded S₂) (m N : ℕ) :
    libraryWidth 𝕜 S₁ m N ≤ libraryWidth 𝕜 S₂ m N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [libraryWidth_card_zero]
  · have hS₁ : Bornology.IsBounded S₁ := hS₂.subset hsub
    refine (le_libraryWidth_iff hS₂ hN).mpr fun L hL ↦ ?_
    exact (libraryWidth_le_worstLibraryError hL
      (bddAbove_image_libraryApproxError_of_isBounded hN hS₁ L)).trans
      (worstLibraryError_mono_set hsub
        (bddAbove_image_libraryApproxError_of_isBounded hN hS₂ L))

end NontrivialSemiring

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma isBounded_smul_set (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (c • S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖c‖ * max C 0)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxC : ‖x‖ ≤ max C 0 := by
    have hx' : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    exact hx'.trans (le_max_left _ _)
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
  exact mul_le_mul_of_nonneg_left hxC (norm_nonneg c)

private lemma libraryApproxError_smul {N : ℕ} (hN : 0 < N) (c : 𝕜) (x : E)
    (L : Fin N → E × Submodule 𝕜 E) :
    libraryApproxError (c • x) (fun i ↦ (c • (L i).1, (L i).2)) =
      ‖c‖ * libraryApproxError x L := by
  have hdist (i : Fin N) :
      Metric.infDist (c • x) ((c • (L i).1) +ᵥ ((L i).2 : Set E)) =
        ‖c‖ * Metric.infDist x ((L i).1 +ᵥ ((L i).2 : Set E)) := by
    rw [infDist_vadd_set, infDist_vadd_set,
      show -(c • (L i).1) + c • x = c • (-(L i).1 + x) by simp [smul_add, smul_neg],
      infDist_smul_submodule]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_infDist_eq_libraryApproxError hN x L
    rw [← hi, ← hdist i]
    exact libraryApproxError_le_infDist (c • x) (fun i ↦ (c • (L i).1, (L i).2)) i
  · obtain ⟨i, hi⟩ :=
      exists_infDist_eq_libraryApproxError hN (c • x) (fun i ↦ (c • (L i).1, (L i).2))
    rw [← hi, hdist i]
    exact mul_le_mul_of_nonneg_left (libraryApproxError_le_infDist x L i) (norm_nonneg c)

private lemma worstLibraryError_smul {N : ℕ} (hN : 0 < N) (c : 𝕜) (S : Set E)
    (L : Fin N → E × Submodule 𝕜 E) :
    worstLibraryError (c • S) (fun i ↦ (c • (L i).1, (L i).2)) =
      ‖c‖ * worstLibraryError S L := by
  rw [worstLibraryError_def, worstLibraryError_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (norm_nonneg c)]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨libraryApproxError x L, ⟨x, hx, rfl⟩, (libraryApproxError_smul hN c x L).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hx, rfl⟩, libraryApproxError_smul hN c x L⟩

private lemma libraryWidth_smul_le (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S)
    (m N : ℕ) :
    libraryWidth 𝕜 (c • S) m N ≤ ‖c‖ * libraryWidth 𝕜 S m N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [libraryWidth_card_zero]
  · by_cases hc : c = 0
    · subst hc
      have hsub : ((0 : 𝕜) • S) ⊆
          ⋃ _ : Fin N, (0 : E) +ᵥ (((⊥ : Submodule 𝕜 E) : Set E)) := by
        rintro _ ⟨x, -, rfl⟩
        exact Set.mem_iUnion.mpr ⟨⟨0, hN⟩, ⟨0, (⊥ : Submodule 𝕜 E).zero_mem, by simp⟩⟩
      simp [libraryWidth_eq_zero_of_subset_iUnion (L := fun _ : Fin N ↦ (0, ⊥))
        (fun _ ↦ by simp) hsub]
    · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← div_le_iff₀' hcnorm]
      refine (le_libraryWidth_iff hS hN).mpr fun L hL ↦ ?_
      rw [div_le_iff₀' hcnorm, ← worstLibraryError_smul hN c S L]
      exact libraryWidth_le_worstLibraryError (L := fun i ↦ (c • (L i).1, (L i).2)) hL
        (bddAbove_image_libraryApproxError_of_isBounded hN (isBounded_smul_set c hS) _)

/-- Scaling a bounded set `S` by `c : 𝕜` scales its $(m, N)$-library width by `‖c‖`. -/
theorem libraryWidth_smul (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (m N : ℕ) :
    libraryWidth 𝕜 (c • S) m N = ‖c‖ * libraryWidth 𝕜 S m N := by
  by_cases hc : c = 0
  · subst hc
    refine le_antisymm ?_ ?_
    · simpa using libraryWidth_smul_le (0 : 𝕜) hS m N
    · simpa using libraryWidth_nonneg 𝕜 ((0 : 𝕜) • S) m N
  · refine le_antisymm (libraryWidth_smul_le c hS m N) ?_
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := libraryWidth_smul_le c⁻¹ (isBounded_smul_set c hS) m N
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    calc
      ‖c‖ * libraryWidth 𝕜 S m N
          ≤ ‖c‖ * (‖c‖⁻¹ * libraryWidth 𝕜 (c • S) m N) :=
            mul_le_mul_of_nonneg_left hinv hcnorm.le
      _ = libraryWidth 𝕜 (c • S) m N := by
            rw [← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

end NormedField

end LibraryWidth

/-! ### External Entropy Numbers and Bridges to Kolmogorov Widths -/

section EntropyNumber

/-- External `n`-th entropy number of a subset `S : Set E` in a pseudo-emetric space: the infimum
of radii `ε : ℝ≥0` for which the external covering number of `S` at radius `ε` is at most
`2 ^ n`. -/
noncomputable def entropyNumber {E : Type*} [PseudoEMetricSpace E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ ε : ℝ≥0, (ε : ℝ) = r ∧ Metric.externalCoveringNumber ε S ≤ (2 ^ n : ℕ) }

/-- Definitional formula for `Metric.entropyNumber`. -/
theorem entropyNumber_def {E : Type*} [PseudoEMetricSpace E] (S : Set E) (n : ℕ) :
    entropyNumber S n =
      sInf { r : ℝ | ∃ ε : ℝ≥0, (ε : ℝ) = r ∧
        Metric.externalCoveringNumber ε S ≤ (2 ^ n : ℕ) } :=
  rfl

private lemma bddBelow_entropyNumberSet {E : Type*} [PseudoEMetricSpace E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ ε : ℝ≥0, (ε : ℝ) = r ∧
      Metric.externalCoveringNumber ε S ≤ (2 ^ n : ℕ) } :=
  ⟨0, by rintro _ ⟨ε, rfl, -⟩; exact ε.coe_nonneg⟩

/-- The external entropy number `Metric.entropyNumber S n` is always nonnegative. -/
theorem entropyNumber_nonneg {E : Type*} [PseudoEMetricSpace E] (S : Set E) (n : ℕ) :
    0 ≤ entropyNumber S n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨ε, rfl, -⟩
    exact ε.coe_nonneg

/-- Any `ε`-cover `C` of `S` of extended cardinality at most `2 ^ n` gives the upper bound
`Metric.entropyNumber S n ≤ ε`. -/
theorem entropyNumber_le_of_isCover {E : Type*} [PseudoEMetricSpace E] {S C : Set E}
    {n : ℕ} {ε : ℝ≥0} (hC : Metric.IsCover ε S C) (hcard : C.encard ≤ (2 ^ n : ℕ)) :
    entropyNumber S n ≤ (ε : ℝ) := by
  rw [entropyNumber_def]
  exact csInf_le (bddBelow_entropyNumberSet S n)
    ⟨ε, rfl, hC.externalCoveringNumber_le_encard.trans hcard⟩

private lemma nonempty_externalCoveringNumberSet_of_isBounded {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : Bornology.IsBounded S) {N : ℕ} (hN : 0 < N) :
    { r : ℝ | ∃ ε : ℝ≥0, (ε : ℝ) = r ∧ Metric.externalCoveringNumber ε S ≤ N }.Nonempty := by
  let ε : ℝ≥0 := (Metric.ediam S).toNNReal
  have hdiam : Metric.ediam S ≤ ε := (ENNReal.coe_toNNReal hS.ediam_ne_top).ge
  have hone : (1 : ℕ∞) ≤ N := by exact_mod_cast hN
  exact ⟨(ε : ℝ), ε, rfl, (Metric.externalCoveringNumber_le_one_of_ediam_le hdiam).trans hone⟩

/-- Lower-bound characterization of `Metric.entropyNumber S n` on any bounded subset `S`: a real
number `r` lies below `entropyNumber S n` if and only if `r ≤ ε` for every radius `ε : ℝ≥0`
admitting an external cover of cardinality at most `2 ^ n`. -/
theorem le_entropyNumber_iff {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (hS : Bornology.IsBounded S) {n : ℕ} {r : ℝ} :
    r ≤ entropyNumber S n ↔
      ∀ ε : ℝ≥0, Metric.externalCoveringNumber ε S ≤ (2 ^ n : ℕ) → r ≤ (ε : ℝ) := by
  rw [entropyNumber_def,
    le_csInf_iff (bddBelow_entropyNumberSet S n)
      (nonempty_externalCoveringNumberSet_of_isBounded hS (Nat.two_pow_pos n))]
  constructor
  · intro h ε hε
    exact h (ε : ℝ) ⟨ε, rfl, hε⟩
  · rintro h _ ⟨ε, rfl, hε⟩
    exact h ε hε

/-- On any bounded subset `S`, the external entropy number `Metric.entropyNumber S` is antitone
(nonincreasing) in `n`. -/
theorem entropyNumber_antitone {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (hS : Bornology.IsBounded S) :
    Antitone (entropyNumber S) := by
  intro m n hmn
  refine (le_entropyNumber_iff hS).mpr fun ε hε ↦ ?_
  have hpow : ((2 ^ m : ℕ) : ℕ∞) ≤ (2 ^ n : ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hmn
  rw [entropyNumber_def]
  exact csInf_le (bddBelow_entropyNumberSet S n) ⟨ε, rfl, hε.trans hpow⟩

end EntropyNumber

section Comparisons

private lemma isBounded_vadd_set {E : Type*} [SeminormedAddCommGroup E] (v : E) {S : Set E}
    (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (v +ᵥ S) := by
  have himg : (v +ᵥ ·) '' S = v +ᵥ S := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set]
  rw [← himg]
  exact (isometry_vadd E v).lipschitzWith.isBounded_image hS

/-- On any bounded subset `S`, the singleton-library width `d_{m, 1}(S)` equals the infimum of the
Kolmogorov $m$-widths `d_m((-x₀) +ᵥ S)` over all translations `x₀ ∈ E`. -/
theorem libraryWidth_one_eq_sInf_kolmogorovWidth_vadd (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) (m : ℕ) :
    libraryWidth 𝕜 S m 1 = sInf { r : ℝ | ∃ x₀ : E, kolmogorovWidth 𝕜 ((-x₀) +ᵥ S) m = r } := by
  have hbddBelow :
      BddBelow { r : ℝ | ∃ x₀ : E, kolmogorovWidth 𝕜 ((-x₀) +ᵥ S) m = r } :=
    ⟨0, by rintro _ ⟨x₀, rfl⟩; exact kolmogorovWidth_nonneg 𝕜 _ m⟩
  have hne : { r : ℝ | ∃ x₀ : E, kolmogorovWidth 𝕜 ((-x₀) +ᵥ S) m = r }.Nonempty :=
    ⟨kolmogorovWidth 𝕜 ((-(0 : E)) +ᵥ S) m, (0 : E), rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨x₀, rfl⟩
    refine (le_kolmogorovWidth_iff (isBounded_vadd_set (-x₀) hS)).mpr fun V hV ↦ ?_
    rw [← worstLibraryError_singleton_eq_worstApproxError_vadd S x₀ V]
    exact libraryWidth_le_worstLibraryError (L := fun _ : Fin 1 ↦ (x₀, V))
      (fun _ ↦ hV) (bddAbove_image_libraryApproxError_of_isBounded (by norm_num) hS _)
  · refine (le_libraryWidth_iff hS (by norm_num : 0 < 1)).mpr fun L hL ↦ ?_
    have hLeq : L = fun _ : Fin 1 ↦ ((L 0).1, (L 0).2) := by
      funext i
      rw [Fin.eq_zero i]
    calc
      sInf { r : ℝ | ∃ x₀ : E, kolmogorovWidth 𝕜 ((-x₀) +ᵥ S) m = r }
          ≤ kolmogorovWidth 𝕜 ((-(L 0).1) +ᵥ S) m :=
            csInf_le hbddBelow ⟨(L 0).1, rfl⟩
      _ ≤ worstApproxError ((-(L 0).1) +ᵥ S) (L 0).2 :=
            kolmogorovWidth_le_worstApproxError (hL 0)
              (bddAbove_image_infDist_of_isBounded (isBounded_vadd_set (-(L 0).1) hS) (L 0).2)
      _ = worstLibraryError S L := by
            conv_rhs => rw [hLeq]
            exact (worstLibraryError_singleton_eq_worstApproxError_vadd S (L 0).1 (L 0).2).symm

/-- On any bounded subset `S`, the singleton-library width `d_{m, 1}(S)` is at most the
Kolmogorov $m$-width `d_m(S)`. -/
theorem libraryWidth_one_le_kolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) (m : ℕ) :
    libraryWidth 𝕜 S m 1 ≤ kolmogorovWidth 𝕜 S m := by
  rw [libraryWidth_one_eq_sInf_kolmogorovWidth_vadd 𝕜 hS m]
  refine csInf_le ⟨0, ?_⟩ ⟨0, by simp⟩
  rintro _ ⟨x₀, rfl⟩
  exact kolmogorovWidth_nonneg 𝕜 _ m

/-- Over a division ring, the Kolmogorov $(m + 1)$-width `d_{m + 1}(S)` of a bounded subset `S`
is at most the singleton-library width `d_{m, 1}(S)`. -/
theorem kolmogorovWidth_succ_le_libraryWidth_one (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (m : ℕ) :
    kolmogorovWidth 𝕜 S (m + 1) ≤ libraryWidth 𝕜 S m 1 := by
  refine (le_libraryWidth_iff hS (by norm_num : 0 < 1)).mpr fun L hL ↦ ?_
  let x₀ : E := (L 0).1
  let V : Submodule 𝕜 E := (L 0).2
  let W : Submodule 𝕜 E := Submodule.span 𝕜 {x₀} ⊔ V
  have hLeq : L = fun _ : Fin 1 ↦ (x₀, V) := by funext i; rw [Fin.eq_zero i]
  have hWrank : Module.rank 𝕜 W ≤ ((m + 1 : ℕ) : Cardinal) := by
    have hspan : Module.rank 𝕜 (Submodule.span 𝕜 {x₀}) ≤ 1 := by
      simpa using (rank_span_le (R := 𝕜) ({x₀} : Set E))
    have hsup := Submodule.rank_add_le_rank_add_rank (Submodule.span 𝕜 {x₀}) V
    exact hsup.trans <| (add_le_add hspan (hL 0)).trans_eq (by simp [add_comm])
  have hsub : x₀ +ᵥ (V : Set E) ⊆ (W : Set E) := by
    rintro _ ⟨v, hv, rfl⟩
    exact W.add_mem (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_right hv)
  have hne : (x₀ +ᵥ (V : Set E)).Nonempty := ⟨x₀, 0, V.zero_mem, by simp⟩
  have hworst : worstApproxError S W ≤ worstLibraryError S L := by
    refine worstApproxError_le (worstLibraryError_nonneg S L) fun x hx ↦ ?_
    have hinf : Metric.infDist x (W : Set E) ≤ Metric.infDist x (x₀ +ᵥ (V : Set E)) :=
      Metric.infDist_le_infDist_of_subset hsub hne
    have hlib : Metric.infDist x (x₀ +ᵥ (V : Set E)) = libraryApproxError x L := by
      rw [hLeq]
      exact (libraryApproxError_singleton x x₀ V).symm
    exact hinf.trans_eq hlib |>.trans
      (libraryApproxError_le_worstLibraryError
        (bddAbove_image_libraryApproxError_of_isBounded (by norm_num) hS L) hx)
  exact (kolmogorovWidth_le_worstApproxError hWrank
    (bddAbove_image_infDist_of_isBounded hS W)).trans hworst

private lemma externalCoveringNumber_eq_iInf {E : Type*} [PseudoEMetricSpace E] (ε : ℝ≥0)
    (S : Set E) :
    Metric.externalCoveringNumber ε S = ⨅ (C : Set E) (_ : Metric.IsCover ε S C), C.encard :=
  rfl

private lemma exists_isCover_encard_eq_externalCoveringNumber {E : Type*} [PseudoEMetricSpace E]
    {ε : ℝ≥0} {S : Set E} (h : Metric.externalCoveringNumber ε S ≠ ⊤) :
    ∃ C : Set E, C.Finite ∧ Metric.IsCover ε S C ∧
      C.encard = Metric.externalCoveringNumber ε S := by
  rw [externalCoveringNumber_eq_iInf] at h ⊢
  simp only [ne_eq, iInf_eq_top, Set.encard_eq_top_iff, not_forall, Set.not_infinite] at h
  obtain ⟨C', hC'_cover, hC'_fin⟩ := h
  have : Nonempty { C : Set E // Metric.IsCover ε S C } := ⟨C', hC'_cover⟩
  obtain ⟨C, hC⟩ := ENat.exists_eq_iInf (fun C : { C : Set E // Metric.IsCover ε S C } ↦
    (C : Set E).encard)
  refine ⟨C, ?_, C.2, ?_⟩
  · refine Set.encard_lt_top_iff.mp ?_
    simp only [hC, iInf_lt_top, Set.encard_lt_top_iff, Subtype.exists]
    exact ⟨C', hC'_cover, hC'_fin⟩
  · rw [hC, iInf_subtype]

/-- Over a division ring, the rank-`0` library width `d_{0, N}(S)` of a bounded subset `S`
for `0 < N` equals the infimum of covering radii `ε : ℝ≥0` with external covering number at
most `N`. -/
theorem libraryWidth_zero_eq_sInf_externalCoveringNumber (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {N : ℕ} (hN : 0 < N) :
    libraryWidth 𝕜 S 0 N =
      sInf { r : ℝ | ∃ ε : ℝ≥0, (ε : ℝ) = r ∧ Metric.externalCoveringNumber ε S ≤ N } := by
  have hbddBelow :
      BddBelow { r : ℝ | ∃ ε : ℝ≥0, (ε : ℝ) = r ∧ Metric.externalCoveringNumber ε S ≤ N } :=
    ⟨0, by rintro _ ⟨ε, rfl, -⟩; exact ε.coe_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (nonempty_externalCoveringNumberSet_of_isBounded hS hN) ?_
    rintro _ ⟨ε, rfl, hε⟩
    have hne_top : Metric.externalCoveringNumber ε S ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top N) hε
    obtain ⟨C, hC_fin, hC_cov, hC_card⟩ := exists_isCover_encard_eq_externalCoveringNumber hne_top
    rcases C.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · have hS_empty : S = ∅ := Metric.isCover_empty_right.mp hC_cov
      subst hS_empty
      simp [ε.coe_nonneg]
    · let F : Finset E := hC_fin.toFinset
      have hF_ne : F.Nonempty := ⟨y₀, hC_fin.mem_toFinset.mpr hy₀⟩
      have hF_le : F.card ≤ N := by
        have hcoe : (F.card : ℕ∞) ≤ N := by
          rw [← Set.encard_coe_eq_coe_finsetCard F, hC_fin.coe_toFinset, hC_card]
          exact hε
        exact_mod_cast hcoe
      let e : F ≃ Fin F.card := F.equivFin
      let c : Fin N → E := fun i ↦
        if hi : (i : ℕ) < F.card then (e.symm ⟨i, hi⟩).1 else (e.symm ⟨0, hF_ne.card_pos⟩).1
      refine libraryWidth_le_of_forall_exists_dist_le 𝕜 0 c ε.coe_nonneg fun x hx ↦ ?_
      have hx_cov := hC_cov.subset_iUnion_closedBall hx
      simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hx_cov
      obtain ⟨y, hyC, hyd⟩ := hx_cov
      have hyF : y ∈ F := hC_fin.mem_toFinset.mpr hyC
      let j : Fin F.card := e ⟨y, hyF⟩
      let i : Fin N := ⟨j.1, lt_of_lt_of_le j.isLt hF_le⟩
      have hci : c i = y := by
        dsimp [c, i]
        split_ifs with hlt
        · exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hyF⟩)
        · exact (hlt j.isLt).elim
      exact ⟨i, hci ▸ hyd⟩
  · refine (le_libraryWidth_iff hS hN).mpr fun L hL ↦ ?_
    let ε : ℝ≥0 := ⟨worstLibraryError S L, worstLibraryError_nonneg S L⟩
    let C : Set E := Set.range (fun i : Fin N ↦ (L i).1)
    have hC_card : C.encard ≤ N := by
      simpa [C] using (Set.encard_image_le (fun i : Fin N ↦ (L i).1) Set.univ).trans (by simp)
    have hC_cov : Metric.IsCover ε S C := by
      refine Metric.IsCover.of_subset_iUnion_closedBall fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := exists_infDist_eq_libraryApproxError hN x L
      have hinf := infDist_vadd_eq_dist_of_rank_le_zero x (L i).1 (hL i)
      have hdist : dist x (L i).1 ≤ (ε : ℝ) :=
        (hi.symm.trans hinf).symm ▸ libraryApproxError_le_worstLibraryError
          (bddAbove_image_libraryApproxError_of_isBounded hN hS L) hx
      exact Set.mem_iUnion.mpr
        ⟨(L i).1, Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, Metric.mem_closedBall.mpr hdist⟩⟩
    exact csInf_le hbddBelow ⟨ε, rfl, hC_cov.externalCoveringNumber_le_encard.trans hC_card⟩

/-- Over a division ring, the rank-`0` library width of size `2 ^ n` on any bounded subset `S`
coincides with the `n`-th external entropy number: `d_{0, 2^n}(S) = \varepsilon_n(S)`. -/
theorem libraryWidth_zero_two_pow_eq_entropyNumber (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (n : ℕ) :
    libraryWidth 𝕜 S 0 (2 ^ n) = entropyNumber S n := by
  rw [libraryWidth_zero_eq_sInf_externalCoveringNumber 𝕜 hS (Nat.two_pow_pos n),
    entropyNumber_def]

end Comparisons

/-! ### Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanTwoWitnesses

private lemma one_le_libraryWidth_euclideanTwo_zero_one_of_mem {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Bornology.IsBounded S)
    (hneg : -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ S)
    (hpos : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S) :
    1 ≤ libraryWidth ℝ S 0 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine (le_libraryWidth_iff hS (by norm_num : 0 < 1)).mpr fun L hL ↦ ?_
  have hLeq : L = fun _ : Fin 1 ↦ ((L 0).1, (L 0).2) := by
    funext i
    rw [Fin.eq_zero i]
  have herr : ∀ x : EuclideanSpace ℝ (Fin 2), libraryApproxError x L = dist x (L 0).1 := by
    intro x
    rw [hLeq, libraryApproxError_singleton, infDist_vadd_eq_dist_of_rank_le_zero x (L 0).1 (hL 0)]
  have hbdd := bddAbove_image_libraryApproxError_of_isBounded (by norm_num : 0 < 1) hS L
  have h1 : libraryApproxError (-e₀) L ≤ worstLibraryError S L :=
    libraryApproxError_le_worstLibraryError hbdd hneg
  have h2 : libraryApproxError e₀ L ≤ worstLibraryError S L :=
    libraryApproxError_le_worstLibraryError hbdd hpos
  rw [herr] at h1 h2
  have hdist : dist e₀ (-e₀) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, Real.norm_of_nonneg (by norm_num),
      he₀, mul_one]
  have htri : dist e₀ (-e₀) ≤ dist e₀ (L 0).1 + dist (L 0).1 (-e₀) := dist_triangle _ _ _
  rw [hdist, dist_comm (L 0).1 (-e₀)] at htri
  linarith

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has $(0, 1)$-library width equal to `1`. -/
theorem libraryWidth_euclideanTwo_closedBall_zero_one :
    libraryWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 1 = 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpos : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, he₀]
  have hneg : -e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, he₀]
  refine le_antisymm ?_
    (one_le_libraryWidth_euclideanTwo_zero_one_of_mem Metric.isBounded_closedBall hneg hpos)
  refine libraryWidth_le_of_forall_exists_dist_le ℝ 0
    (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one fun x hx ↦ ?_
  exact ⟨0, by simpa [Metric.mem_closedBall] using hx⟩

/-- The three-point collinear set `{-e₀, 0, e₀}` in `EuclideanSpace ℝ (Fin 2)` has
$(0, 1)$-library width equal to `1`. -/
theorem libraryWidth_euclideanTwo_threePts_zero_one :
    libraryWidth ℝ
      ({-(EuclideanSpace.single 0 1), 0, EuclideanSpace.single 0 1} :
        Set (EuclideanSpace ℝ (Fin 2))) 0 1 = 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, 0, e₀}
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hsub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> simp [Metric.mem_closedBall, dist_zero_right, he₀]
  have hK : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hsub
  refine le_antisymm ?_
    (one_le_libraryWidth_euclideanTwo_zero_one_of_mem hK
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  exact (libraryWidth_mono_set ℝ hsub Metric.isBounded_closedBall 0 1).trans_eq
    libraryWidth_euclideanTwo_closedBall_zero_one

private lemma dist_le_worstLibraryError_of_mem {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Bornology.IsBounded S) {N : ℕ} (hN : 0 < N)
    {L : Fin N → EuclideanSpace ℝ (Fin 2) × Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ i, Module.rank ℝ (L i).2 ≤ 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) :
    ∃ i : Fin N, dist x (L i).1 ≤ worstLibraryError S L := by
  obtain ⟨i, hi⟩ := exists_infDist_eq_libraryApproxError hN x L
  rw [infDist_vadd_eq_dist_of_rank_le_zero x (L i).1 (hL i)] at hi
  exact ⟨i, hi.symm ▸ libraryApproxError_le_worstLibraryError
    (bddAbove_image_libraryApproxError_of_isBounded hN hS L) hx⟩

/-- The three-point collinear set `{-e₀, 0, e₀}` in `EuclideanSpace ℝ (Fin 2)` has
$(0, 2)$-library width equal to `1 / 2`. -/
theorem libraryWidth_euclideanTwo_threePts_zero_two :
    libraryWidth ℝ
      ({-(EuclideanSpace.single 0 1), 0, EuclideanSpace.single 0 1} :
        Set (EuclideanSpace ℝ (Fin 2))) 0 2 = 1 / 2 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, 0, e₀}
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hK : Bornology.IsBounded K := (by simp [K] : K.Finite).isBounded
  refine le_antisymm ?_ ?_
  · let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![(-(1 / 2 : ℝ)) • e₀, (1 / 2 : ℝ) • e₀]
    refine libraryWidth_le_of_forall_exists_dist_le ℝ 0 c (by norm_num) fun x hx ↦ ?_
    rcases hx with rfl | rfl | rfl
    · refine ⟨0, ?_⟩
      have hdiff : -e₀ - c 0 = (-(1 / 2 : ℝ)) • e₀ := by dsimp [c]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonpos (by norm_num), he₀]
      norm_num
    · exact ⟨1, by simp [c, dist_zero_left, norm_smul, he₀]⟩
    · refine ⟨1, ?_⟩
      have hdiff : e₀ - c 1 = (1 / 2 : ℝ) • e₀ := by dsimp [c]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), he₀]
      norm_num
  · refine (le_libraryWidth_iff hK (by norm_num : 0 < 2)).mpr fun L hL ↦ ?_
    obtain ⟨i₁, h1⟩ := dist_le_worstLibraryError_of_mem hK (by norm_num) hL (Set.mem_insert _ _)
    obtain ⟨i₂, h2⟩ := dist_le_worstLibraryError_of_mem hK (by norm_num) hL
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨i₃, h3⟩ := dist_le_worstLibraryError_of_mem hK (by norm_num) hL
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hpig : i₁ = i₂ ∨ i₂ = i₃ ∨ i₁ = i₃ := by omega
    rcases hpig with h12 | h23 | h13
    · have htri := dist_triangle (-e₀) (L i₁).1 0
      rw [show dist (-e₀) (0 : EuclideanSpace ℝ (Fin 2)) = 1 by simp [dist_zero_right, he₀],
        dist_comm (L i₁).1 0, h12] at htri
      rw [h12] at h1
      linarith
    · have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) (L i₂).1 e₀
      rw [show dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 by simp [dist_zero_left, he₀],
        dist_comm (L i₂).1 e₀, h23] at htri
      rw [h23] at h2
      linarith
    · have hd : dist (-e₀) e₀ = 2 := by
        rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ e₀, norm_smul,
          Real.norm_of_nonneg (by norm_num), he₀, mul_one]
      have htri := dist_triangle (-e₀) (L i₁).1 e₀
      rw [hd, dist_comm (L i₁).1 e₀, h13] at htri
      rw [h13] at h1
      linarith

/-- The three-point collinear set `{-e₀, 0, e₀}` in `EuclideanSpace ℝ (Fin 2)` has $1$-st
external entropy number equal to `1 / 2`. -/
theorem entropyNumber_euclideanTwo_threePts_one :
    entropyNumber
      ({-(EuclideanSpace.single 0 1), 0, EuclideanSpace.single 0 1} :
        Set (EuclideanSpace ℝ (Fin 2))) 1 = 1 / 2 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, 0, e₀}
  have hK : Bornology.IsBounded K := (by simp [K] : K.Finite).isBounded
  rw [← libraryWidth_zero_two_pow_eq_entropyNumber ℝ hK 1, show (2 ^ 1 : ℕ) = 2 by norm_num]
  exact libraryWidth_euclideanTwo_threePts_zero_two

/-- The three-point collinear set `{-e₀, 0, e₀}` in `EuclideanSpace ℝ (Fin 2)` has
$(1, 1)$-library width equal to `0`. -/
theorem libraryWidth_euclideanTwo_threePts_one_one :
    libraryWidth ℝ
      ({-(EuclideanSpace.single 0 1), 0, EuclideanSpace.single 0 1} :
        Set (EuclideanSpace ℝ (Fin 2))) 1 1 = 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, 0, e₀}
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have hV : Module.rank ℝ V ≤ 1 := by
    simpa [V] using (rank_span_le (R := ℝ) ({e₀} : Set (EuclideanSpace ℝ (Fin 2))))
  have hsub : K ⊆ ⋃ _ : Fin 1, (0 : EuclideanSpace ℝ (Fin 2)) +ᵥ (V : Set _) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨0, ⟨x, ?_, zero_vadd _ _⟩⟩
    rcases hx with rfl | rfl | rfl
    · exact V.neg_mem (Submodule.subset_span (Set.mem_singleton e₀))
    · exact V.zero_mem
    · exact Submodule.subset_span (Set.mem_singleton e₀)
  exact libraryWidth_eq_zero_of_subset_iUnion (L := fun _ : Fin 1 ↦ (0, V))
    (fun _ ↦ hV) hsub

end EuclideanTwoWitnesses

end Metric
