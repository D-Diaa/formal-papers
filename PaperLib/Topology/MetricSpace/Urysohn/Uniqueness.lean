/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Topology.MetricSpace.Urysohn.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The Urysohn Universal Metric Space: Completion, Universality, and Uniqueness

This module defines the Urysohn universal metric space $\mathbb{U}$ (`Metric.CompleteUrysohn`) as
the metric completion of the countable rational Urysohn space $\mathbb{U}_0$
(`Metric.RationalUrysohn`), and establishes—unconditionally under standard Lean axioms—Urysohn's
finite metric extension property `(U)`, ultrahomogeneity, isometric universality for all separable
metric spaces, unboundedness, and uniqueness up to surjective isometry among nonempty complete
separable metric spaces satisfying `(U)`.

## Main definitions

- `Metric.CompleteUrysohn`: the Urysohn universal metric space $\mathbb{U}$, defined as
  `UniformSpace.Completion Metric.RationalUrysohn`.
- `Metric.CompleteUrysohn.coeRat`: the canonical isometric embedding
  $\mathbb{U}_0 \hookrightarrow \mathbb{U}$.
- `Metric.CompleteUrysohn.rationalSubset`: the countable dense image $\iota(\mathbb{U}_0)$ inside
  `Metric.CompleteUrysohn`.

## Main results

- `Metric.CompleteUrysohn.isometry_coeRat`, `Metric.CompleteUrysohn.denseRange_coeRat`,
  `Metric.CompleteUrysohn.instNonempty`, `Metric.CompleteUrysohn.instSeparableSpace`,
  `Metric.CompleteUrysohn.instPolishSpace`: Polish metric space structure on $\mathbb{U}$.
- `Metric.CompleteUrysohn.exists_onePoint_ext`,
  `Metric.CompleteUrysohn.hasFiniteMetricExtension`: exact one-point Katětov extensions and
  Urysohn's finite metric extension property `(U)` in $\mathbb{U}$.
- `Metric.CompleteUrysohn.exists_isometry_of_separable`: isometric universality of $\mathbb{U}$ for
  all separable metric spaces in any universe.
- `Metric.CompleteUrysohn.exists_dist_gt`, `Metric.CompleteUrysohn.not_isBounded_univ`:
  unboundedness of $\mathbb{U}$.
- `Metric.CompleteUrysohn.exists_isometry_extend_of_finite`: ultrahomogeneity of $\mathbb{U}$: every
  isometry between finite subsets of $\mathbb{U}$ extends to a surjective autoisometry
  `CompleteUrysohn ≃ᵢ CompleteUrysohn`.
- `Metric.exists_isometryEquiv_completeUrysohn_of_hasFiniteMetricExtension`: Urysohn's uniqueness
  theorem: every nonempty complete separable metric space (in any universe) with the finite metric
  extension property is isometrically isomorphic to `Metric.CompleteUrysohn`.

## References

- P. Urysohn, *Sur un espace métrique universel*, Bull. Sci. Math. (2) **51** (1927), 43–64,
  74–90.
- M. Katětov, *On universal metric spaces*, in *General Topology and its Relations to Modern
  Analysis and Algebra VI* (Prague, 1986), Heldermann, Berlin, 1988, pp. 323–330.
- J. Melleray, *Some geometric and dynamical properties of the Urysohn space*, Topology Appl.
  **155** (2008), no. 14, 1531–1560.
- M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, Boston,
  2007. DOI: `10.1007/978-0-8176-4583-0`.
-/

public section

open Set Filter Topology

namespace Metric

/-- Helper extending an isometry `φ₀ : D → Y` from a dense subset `D ⊆ X` into a complete metric
space `Y` to a global isometry `X → Y`. -/
private lemma exists_isometry_extend_dense {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] {D : Set X} (hD : Dense D) (φ₀ : D → Y) (hφ₀ : Isometry φ₀) :
    ∃ I : X → Y, Isometry I ∧ ∀ x : D, I x.1 = φ₀ x := by
  let I : X → Y := hD.isDenseInducing_val.extend φ₀
  have hI_uc : UniformContinuous I :=
    hD.uniformContinuous_extend hφ₀.uniformContinuous
  have hI_on_D : ∀ x : D, I x.1 = φ₀ x := fun x ↦
    hD.isDenseInducing_val.extend_eq hφ₀.continuous x
  refine ⟨I, ?_, hI_on_D⟩
  rw [isometry_iff_dist_eq]
  have heq_on : Set.EqOn (fun p : X × X ↦ dist (I p.1) (I p.2))
      (fun p : X × X ↦ dist p.1 p.2) (D ×ˢ D) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [hI_on_D ⟨x, hx⟩, hI_on_D ⟨y, hy⟩]
    exact hφ₀.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
  have hcont1 : Continuous (fun p : X × X ↦ dist (I p.1) (I p.2)) :=
    (hI_uc.continuous.comp continuous_fst).dist (hI_uc.continuous.comp continuous_snd)
  intro x y
  exact congrFun (hcont1.ext_on (hD.prod hD) continuous_dist heq_on) (x, y)

section CompleteUrysohnSection

/-- **Urysohn's universal metric space** $\mathbb{U}$, defined as the metric completion of
`Metric.RationalUrysohn`. It is a nonempty complete separable metric space satisfying Urysohn's
finite metric extension property `(U)`, ultrahomogeneity, and isometric universality for all
separable metric spaces. -/
abbrev CompleteUrysohn : Type := UniformSpace.Completion RationalUrysohn

namespace CompleteUrysohn

/-- Canonical isometric embedding $\mathbb{U}_0 \hookrightarrow \mathbb{U}$ of the rational Urysohn
space into the Urysohn space. -/
@[expose] noncomputable def coeRat : RationalUrysohn → CompleteUrysohn :=
  UniformSpace.Completion.coe'

/-- Definitional unfolding of `coeRat` as the completion coercion. -/
lemma coeRat_def : coeRat = (UniformSpace.Completion.coe' : RationalUrysohn → CompleteUrysohn) :=
  rfl

/-- The canonical inclusion `coeRat : RationalUrysohn → CompleteUrysohn` is an isometry. -/
lemma isometry_coeRat : Isometry coeRat := by
  rw [isometry_iff_dist_eq]
  intro x y
  exact UniformSpace.Completion.dist_eq x y

/-- Distance between images under `coeRat` equals the distance in `RationalUrysohn`. -/
@[simp, grind =]
lemma dist_coeRat (x y : RationalUrysohn) : dist (coeRat x) (coeRat y) = dist x y :=
  isometry_coeRat.dist_eq x y

/-- `coeRat` is injective. -/
@[simp, grind =]
lemma coeRat_inj {x y : RationalUrysohn} : coeRat x = coeRat y ↔ x = y :=
  isometry_coeRat.injective.eq_iff

/-- The image of `RationalUrysohn` under `coeRat` is dense in `CompleteUrysohn`. -/
lemma denseRange_coeRat : DenseRange coeRat :=
  UniformSpace.Completion.denseRange_coe

/-- The dense countable image $\mathbb{U}_0 \subseteq \mathbb{U}$ of the rational Urysohn space
inside `CompleteUrysohn`. -/
@[expose] noncomputable def rationalSubset : Set CompleteUrysohn := Set.range coeRat

/-- Definitional unfolding of `rationalSubset` as `Set.range coeRat`. -/
lemma rationalSubset_def : rationalSubset = Set.range coeRat := rfl

/-- Membership characterization for `rationalSubset`. -/
@[simp, grind =]
lemma mem_rationalSubset {z : CompleteUrysohn} :
    z ∈ rationalSubset ↔ ∃ x : RationalUrysohn, coeRat x = z := Iff.rfl

/-- Every rational Urysohn point lies in `rationalSubset` under `coeRat`. -/
lemma coeRat_mem_rationalSubset (x : RationalUrysohn) : coeRat x ∈ rationalSubset := ⟨x, rfl⟩

/-- `rationalSubset` is dense in `CompleteUrysohn`. -/
lemma dense_rationalSubset : Dense rationalSubset := denseRange_coeRat

/-- `rationalSubset` is countable. -/
lemma countable_rationalSubset : rationalSubset.Countable := Set.countable_range coeRat

/-- `CompleteUrysohn` is nonempty, witnessed by `coeRat ⟨0⟩`. -/
instance instNonempty : Nonempty CompleteUrysohn := ⟨coeRat ⟨0⟩⟩

/-- `CompleteUrysohn` is separable, with countable dense subset `rationalSubset`. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace CompleteUrysohn :=
  ⟨⟨rationalSubset, countable_rationalSubset, dense_rationalSubset⟩⟩

/-- `CompleteUrysohn` is a Polish space. -/
instance instPolishSpace : PolishSpace CompleteUrysohn := inferInstance

/-- Katětov inf-convolution extending a positive Katětov function `f : A → ℝ` on a nonempty finite
subset `A ⊆ CompleteUrysohn` to points of `RationalUrysohn`. -/
private noncomputable def katetovInfConv {A : Finset CompleteUrysohn} (hAne : A.attach.Nonempty)
    (f : A → ℝ) (b : RationalUrysohn) : ℝ :=
  A.attach.inf' hAne fun a ↦ f a + dist a.1 (coeRat b)

private lemma isOnePointMetricExt_katetovInfConv {A : Finset CompleteUrysohn}
    (hAne : A.attach.Nonempty) {f : A → ℝ} (hf : IsOnePointMetricExt f)
    (B : Finset RationalUrysohn) :
    IsOnePointMetricExt (fun b : B ↦ katetovInfConv hAne f b.1) := by
  refine ⟨fun b ↦ ?_, fun b₁ b₂ ↦ ⟨?_, ?_⟩⟩
  · dsimp only [katetovInfConv]
    rw [Finset.lt_inf'_iff]
    intro a _
    linarith [hf.1 a, dist_nonneg (x := a.1) (y := coeRat b.1)]
  · have hle : ∀ x y : B, katetovInfConv hAne f x.1 - katetovInfConv hAne f y.1 ≤ dist x y := by
      intro x y
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hAne (fun a : A ↦ f a + dist a.1 (coeRat y.1))
      have hkx : katetovInfConv hAne f x.1 ≤ f a + dist a.1 (coeRat x.1) :=
        Finset.inf'_le _ (Finset.mem_attach _ a)
      have hky : katetovInfConv hAne f y.1 = f a + dist a.1 (coeRat y.1) := ha
      have htri : dist a.1 (coeRat x.1) ≤ dist a.1 (coeRat y.1) + dist (coeRat y.1) (coeRat x.1) :=
        dist_triangle _ _ _
      rw [dist_comm (coeRat y.1), dist_coeRat] at htri
      change _ ≤ dist x.1 y.1
      linarith
    rw [abs_le]
    exact ⟨by linarith [hle b₂ b₁, dist_comm b₁ b₂], hle b₁ b₂⟩
  · obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_inf' hAne
      (fun a : A ↦ f a + dist a.1 (coeRat b₁.1))
    obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_inf' hAne
      (fun a : A ↦ f a + dist a.1 (coeRat b₂.1))
    have h12 : dist a₁.1 a₂.1 ≤ f a₁ + f a₂ := (hf.2 a₁ a₂).2
    have ht1 : dist (coeRat b₁.1) (coeRat b₂.1) ≤
        dist (coeRat b₁.1) a₁.1 + dist a₁.1 (coeRat b₂.1) := dist_triangle _ _ _
    have ht2 : dist a₁.1 (coeRat b₂.1) ≤ dist a₁.1 a₂.1 + dist a₂.1 (coeRat b₂.1) :=
      dist_triangle _ _ _
    rw [dist_coeRat, dist_comm (coeRat b₁.1) a₁.1] at ht1
    change dist b₁.1 b₂.1 ≤ katetovInfConv hAne f b₁.1 + katetovInfConv hAne f b₂.1
    dsimp only [katetovInfConv]
    linarith

private lemma abs_katetovInfConv_sub_lt {A : Finset CompleteUrysohn} (hAne : A.attach.Nonempty)
    {f : A → ℝ} (hf : IsOnePointMetricExt f) {a : A} {u : RationalUrysohn} {δ : ℝ}
    (hu : dist (coeRat u) a.1 < δ) :
    |katetovInfConv hAne f u - f a| < δ := by
  rw [abs_lt]
  constructor
  · have hlt : f a - δ < katetovInfConv hAne f u := by
      dsimp only [katetovInfConv]
      rw [Finset.lt_inf'_iff]
      intro a' _
      have hdiff : f a - f a' ≤ dist a.1 a'.1 := (abs_le.mp (hf.2 a a').1).2
      have htri : dist a.1 a'.1 ≤ dist a.1 (coeRat u) + dist (coeRat u) a'.1 :=
        dist_triangle _ _ _
      rw [dist_comm a.1 (coeRat u), dist_comm (coeRat u) a'.1] at htri
      linarith
    linarith
  · have hle : katetovInfConv hAne f u ≤ f a + dist a.1 (coeRat u) :=
      Finset.inf'_le (f := fun a' : A ↦ f a' + dist a'.1 (coeRat u)) (Finset.mem_attach _ a)
    rw [dist_comm a.1 (coeRat u)] at hle
    linarith

/-- Approximate one-point extension in `RationalUrysohn` for a real Katětov function `f` on a
finite subset `A ⊆ CompleteUrysohn`: given `ε > 0`, there is `w : RationalUrysohn` with
`|dist (coeRat w) a - f a| < ε` for all `a ∈ A`. -/
private lemma exists_rat_approx_onePoint (A : Finset CompleteUrysohn) (f : A → ℝ)
    (hf : IsOnePointMetricExt f) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : RationalUrysohn, ∀ a : A, |dist (coeRat w) a - f a| < ε := by
  classical
  -- Step 1: Handle `A = ∅`, then approximate each `a ∈ A` by `u a ∈ RationalUrysohn` within `δ`.
  by_cases hA : A = ∅
  · exact ⟨⟨0⟩, fun a ↦ absurd (hA ▸ a.2) (Finset.notMem_empty a.1)⟩
  have hAne : A.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have happrox : ∀ a : A, ∃ u : RationalUrysohn, dist (coeRat u) a.1 < δ := by
    intro a
    obtain ⟨w, hdist, u, rfl⟩ := Metric.dense_iff.mp dense_rationalSubset a.1 δ hδ
    exact ⟨u, hdist⟩
  choose u hu using happrox
  let B : Finset RationalUrysohn := A.attach.image u
  have hBne : B.attach.Nonempty := Finset.attach_nonempty_iff.mpr (hAne.image u)
  -- Step 2: Form Katětov inf-convolution `k` on `B` and perturb to `k'` for strict slack.
  let k : B → ℝ := fun b ↦ katetovInfConv hAne f b.1
  have hk_ext : IsOnePointMetricExt k := isOnePointMetricExt_katetovInfConv hAne hf B
  let M : ℝ := B.attach.sup' hBne k
  have hM_pos : 0 < M := lt_of_lt_of_le (hk_ext.1 hBne.choose) (Finset.le_sup' k hBne.choose_spec)
  have hk_le_M : ∀ b : B, k b ≤ M := fun b ↦ Finset.le_sup' k (Finset.mem_attach _ b)
  let t : ℝ := min (1 / 2) (δ / (4 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have htM_le : t * M ≤ δ / 4 := by
    calc t * M ≤ (δ / (4 * M)) * M :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = δ / 4 := by field_simp
  let γ : ℝ := δ / 4
  have hγ_pos : 0 < γ := by positivity
  let k' : B → ℝ := fun b ↦ (1 - t) * k b + t * M + γ
  -- Step 3: Round `k'` into `ℚ` preserving `IsOnePointMetricExt`, then realize `w`.
  let dmin : ℝ :=
    if h2 : ∃ b₁ b₂ : B, b₁ ≠ b₂ then
      (Finset.univ.filter (fun p : B × B ↦ p.1 ≠ p.2)).inf' (by
        rcases h2 with ⟨b₁, b₂, hne⟩
        exact ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
        (fun p ↦ dist p.1 p.2)
    else 1
  have hdmin_pos : 0 < dmin := by
    dsimp only [dmin]
    split_ifs with h2
    · rw [Finset.lt_inf'_iff]
      exact fun p hp ↦ dist_pos.mpr (Finset.mem_filter.mp hp).2
    · norm_num
  have hdmin_le : ∀ b₁ b₂ : B, b₁ ≠ b₂ → dmin ≤ dist b₁ b₂ := by
    intro b₁ b₂ hne
    have h2 : ∃ x y : B, x ≠ y := ⟨b₁, b₂, hne⟩
    dsimp only [dmin]
    rw [dite_eq_left_of_eq_true (eq_true h2)]
    exact Finset.inf'_le (f := fun p : B × B ↦ dist p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (b₁, b₂), hne⟩)
  let ρ : ℝ := min (t * dmin / 2) γ
  have hρ_pos : 0 < ρ := lt_min (by positivity) hγ_pos
  choose q hq_lo hq_hi using fun b : B ↦
    exists_rat_btwn (x := k' b) (y := k' b + ρ) (by linarith)
  have hq_ext : IsOnePointMetricExt (fun b : B ↦ (q b : ℝ)) := by
    refine ⟨fun b ↦ ?_, fun b₁ b₂ ↦ ⟨?_, ?_⟩⟩
    · have hk'_pos : 0 < k' b := by
        dsimp only [k']
        have h1 : 0 < (1 - t) * k b := mul_pos (by linarith) (hk_ext.1 b)
        linarith [mul_pos ht_pos hM_pos]
      linarith [hq_lo b]
    · by_cases hEq : b₁ = b₂
      · subst hEq; simp [dist_self]
      · have hlip : |k' b₁ - k' b₂| ≤ (1 - t) * dist b₁ b₂ := by
          have heq : k' b₁ - k' b₂ = (1 - t) * (k b₁ - k b₂) := by dsimp only [k']; ring
          rw [heq, abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul_of_nonneg_left (hk_ext.2 b₁ b₂).1 (by linarith)
        have h1 : |(q b₁ : ℝ) - (q b₂ : ℝ)| ≤ |k' b₁ - k' b₂| + ρ := by
          rw [abs_le]
          have hkb : k' b₁ - k' b₂ ≤ |k' b₁ - k' b₂| := le_abs_self _
          have hkb' : -(k' b₁ - k' b₂) ≤ |k' b₁ - k' b₂| := neg_le_abs _
          constructor <;> linarith [hq_lo b₁, hq_hi b₁, hq_lo b₂, hq_hi b₂]
        have htd : t * dmin ≤ t * dist b₁ b₂ :=
          mul_le_mul_of_nonneg_left (hdmin_le b₁ b₂ hEq) ht_pos.le
        have hρ_le : ρ ≤ t * dmin / 2 := min_le_left _ _
        linarith
    · have hsum := (hk_ext.2 b₁ b₂).2
      have hdist_le_2M : dist b₁ b₂ ≤ 2 * M := by linarith [hk_le_M b₁, hk_le_M b₂]
      have hsum_k' : dist b₁ b₂ ≤ k' b₁ + k' b₂ := by
        have h1 : (1 - t) * dist b₁ b₂ ≤ (1 - t) * (k b₁ + k b₂) :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
        have h2 : t * dist b₁ b₂ ≤ 2 * (t * M) := by nlinarith [ht_pos]
        dsimp only [k']
        linarith
      linarith [hq_lo b₁, hq_lo b₂]
  -- Step 4: Transfer the `ε`-approximation from `B` back to `A` via triangle inequality.
  obtain ⟨w, hw⟩ := RationalUrysohn.exists_onePoint_rat_ext B q hq_ext
  refine ⟨w, fun a ↦ ?_⟩
  set b : B := ⟨u a, Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩⟩
  have hwb : dist (coeRat w) (coeRat (u a)) = (q b : ℝ) := by rw [dist_coeRat]; exact hw b
  have hk'_close : |k' b - k b| ≤ δ / 2 := by
    have hdiff : k' b - k b = t * (M - k b) + γ := by dsimp only [k']; ring
    rw [hdiff, abs_of_nonneg (by nlinarith [hk_le_M b, ht_pos, hγ_pos])]
    have hle : t * (M - k b) ≤ t * M := by nlinarith [hk_ext.1 b, ht_pos]
    linarith [htM_le, show γ = δ / 4 from rfl]
  have htri1 : dist (coeRat w) a.1 ≤ dist (coeRat w) (coeRat (u a)) + dist (coeRat (u a)) a.1 :=
    dist_triangle _ _ _
  have htri2 : dist (coeRat w) (coeRat (u a)) ≤ dist (coeRat w) a.1 + dist a.1 (coeRat (u a)) :=
    dist_triangle _ _ _
  rw [dist_comm a.1 (coeRat (u a))] at htri2
  have hka := abs_lt.mp (abs_katetovInfConv_sub_lt hAne hf (hu a))
  have hk'a := abs_le.mp hk'_close
  have hρ_le_γ : ρ ≤ γ := min_le_right _ _
  rw [abs_lt]
  constructor <;>
    linarith [hu a, hq_lo b, hq_hi b, show δ = ε / 4 from rfl, show γ = δ / 4 from rfl]

/-- Exact one-point metric extension property in `CompleteUrysohn`. -/
theorem exists_onePoint_ext (A : Finset CompleteUrysohn) (f : A → ℝ)
    (hf : IsOnePointMetricExt f) :
    ∃ z : CompleteUrysohn, ∀ a : A, dist z a = f a := by
  classical
  -- Step 1: Set geometric tolerance `r₀` and construct an inductive `r₀ / 2^n`-Cauchy schedule.
  by_cases hA : A = ∅
  · exact ⟨coeRat ⟨0⟩, fun a ↦ absurd (hA ▸ a.2) (Finset.notMem_empty a.1)⟩
  have hAne : A.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  let r₀ : ℝ := min (1 / 2) (A.attach.inf' hAne f / 2)
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
    rw [Finset.lt_inf'_iff]
    exact fun a _ ↦ hf.1 a
  have hr₀_le : ∀ a : A, r₀ ≤ f a / 2 := fun a ↦
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le f (Finset.mem_attach _ a))
      (by norm_num))
  let StepType (n : ℕ) :=
    {u : RationalUrysohn // ∀ a : A, |dist (coeRat u) a - f a| < r₀ / (2 : ℝ) ^ n}
  have h0 : ∃ u : RationalUrysohn, ∀ a : A, |dist (coeRat u) a - f a| < r₀ / (2 : ℝ) ^ (0 : ℕ) := by
    simpa using exists_rat_approx_onePoint A f hf hr₀_pos
  have hstep : ∀ (n : ℕ) (x : StepType n),
      ∃ y : StepType (n + 1), dist (coeRat y.1) (coeRat x.1) < 2 * (r₀ / (2 : ℝ) ^ n) := by
    intro n x
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hε : 0 < r₀ / (2 : ℝ) ^ n := div_pos hr₀_pos hpow_pos
    have hε' : 0 < r₀ / (2 : ℝ) ^ (n + 1) := div_pos hr₀_pos (by positivity)
    have hnotmem : coeRat x.1 ∉ A := by
      intro hmem
      have hx := x.2 ⟨coeRat x.1, hmem⟩
      rw [dist_self, zero_sub, abs_neg, abs_of_pos (hf.1 _)] at hx
      have hle : r₀ / (2 : ℝ) ^ n ≤ r₀ := div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))
      linarith [hr₀_le ⟨coeRat x.1, hmem⟩]
    let A' : Finset CompleteUrysohn := insert (coeRat x.1) A
    let f' : A' → ℝ := fun a ↦
      if ha : a.1 ∈ A then f ⟨a.1, ha⟩ else r₀ / (2 : ℝ) ^ n
    have hf' : IsOnePointMetricExt f' := by
      refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_⟩
      · dsimp only [f']; split_ifs with ha
        · exact hf.1 ⟨a.1, ha⟩
        · exact hε
      · dsimp only [f']
        split_ifs with h1 h2 h2
        · exact hf.2 ⟨a₁.1, h1⟩ ⟨a₂.1, h2⟩
        · have ha₂ : a₂.1 = coeRat x.1 := (Finset.mem_insert.mp a₂.2).resolve_right h2
          have hx := abs_lt.mp (x.2 ⟨a₁.1, h1⟩)
          have hle : r₀ / (2 : ℝ) ^ n ≤ f ⟨a₁.1, h1⟩ / 2 :=
            (div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))).trans (hr₀_le ⟨a₁.1, h1⟩)
          change |f ⟨a₁.1, h1⟩ - r₀ / (2 : ℝ) ^ n| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ f ⟨a₁.1, h1⟩ + r₀ / (2 : ℝ) ^ n
          rw [ha₂, dist_comm a₁.1 (coeRat x.1)]
          exact ⟨abs_le.mpr ⟨by linarith [dist_nonneg (x := coeRat x.1) (y := a₁.1)], by linarith⟩,
            by linarith⟩
        · have ha₁ : a₁.1 = coeRat x.1 := (Finset.mem_insert.mp a₁.2).resolve_right h1
          have hx := abs_lt.mp (x.2 ⟨a₂.1, h2⟩)
          have hle : r₀ / (2 : ℝ) ^ n ≤ f ⟨a₂.1, h2⟩ / 2 :=
            (div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))).trans (hr₀_le ⟨a₂.1, h2⟩)
          change |r₀ / (2 : ℝ) ^ n - f ⟨a₂.1, h2⟩| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ r₀ / (2 : ℝ) ^ n + f ⟨a₂.1, h2⟩
          rw [ha₁]
          exact ⟨abs_le.mpr ⟨by linarith, by linarith [dist_nonneg (x := coeRat x.1) (y := a₂.1)]⟩,
            by linarith⟩
        · have ha₁ : a₁.1 = coeRat x.1 := (Finset.mem_insert.mp a₁.2).resolve_right h1
          have ha₂ : a₂.1 = coeRat x.1 := (Finset.mem_insert.mp a₂.2).resolve_right h2
          change |r₀ / (2 : ℝ) ^ n - r₀ / (2 : ℝ) ^ n| ≤ dist a₁.1 a₂.1 ∧
            dist a₁.1 a₂.1 ≤ r₀ / (2 : ℝ) ^ n + r₀ / (2 : ℝ) ^ n
          rw [ha₁, ha₂, dist_self]
          exact ⟨by simp, by linarith⟩
    obtain ⟨w, hw⟩ := exists_rat_approx_onePoint A' f' hf' hε'
    have hwA : ∀ a : A, |dist (coeRat w) a - f a| < r₀ / (2 : ℝ) ^ (n + 1) := by
      intro a
      simpa [f', a.2] using hw ⟨a.1, Finset.mem_insert_of_mem a.2⟩
    have hwx := hw ⟨coeRat x.1, Finset.mem_insert_self _ _⟩
    simp only [f', hnotmem, ↓reduceDIte] at hwx
    have hwx' := abs_lt.mp hwx
    have hdiv : r₀ / (2 : ℝ) ^ (n + 1) = (r₀ / (2 : ℝ) ^ n) / 2 := by rw [pow_succ]; ring
    exact ⟨⟨w, hwA⟩, by linarith⟩
  -- Step 2: Extract Cauchy sequence in `CompleteUrysohn` and pass to the limit `z`.
  let seq : (n : ℕ) → StepType n :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ (fun n prev ↦ (hstep n prev).choose)
  have hseq_step : ∀ n : ℕ,
      dist (coeRat (seq (n + 1)).1) (coeRat (seq n).1) < 2 * (r₀ / (2 : ℝ) ^ n) :=
    fun n ↦ (hstep n (seq n)).choose_spec
  have hcauchy : CauchySeq (fun n ↦ coeRat (seq n).1) := by
    refine cauchySeq_of_le_geometric (1 / 2) (2 * r₀) (by norm_num) (fun n ↦ ?_)
    have hle := (hseq_step n).le
    rw [dist_comm] at hle
    calc dist (coeRat (seq n).1) (coeRat (seq (n + 1)).1)
        ≤ 2 * (r₀ / (2 : ℝ) ^ n) := hle
      _ = 2 * r₀ * (1 / 2) ^ n := by rw [one_div, inv_pow]; ring
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, fun a ↦ ?_⟩
  have hlim1 : Tendsto (fun n ↦ dist (coeRat (seq n).1) a.1) atTop (𝓝 (dist z a.1)) :=
    (continuous_id.dist continuous_const).continuousAt.tendsto.comp hz
  have hlim2 : Tendsto (fun n ↦ dist (coeRat (seq n).1) a.1) atTop (𝓝 (f a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hzero : Tendsto (fun n : ℕ ↦ r₀ / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ r₀ * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (r₀ * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa [one_div, inv_pow, div_eq_mul_inv] using h1
    rw [Metric.tendsto_atTop] at hzero
    obtain ⟨N, hN⟩ := hzero ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr₀_pos (by positivity))] at h1
    rw [Real.dist_eq]
    exact lt_trans ((seq n).2 a) h1
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Urysohn's extension property `(U)`**: `CompleteUrysohn` satisfies
`HasFiniteMetricExtension`. -/
theorem hasFiniteMetricExtension : HasFiniteMetricExtension CompleteUrysohn :=
  hasFiniteMetricExtension_of_onePoint exists_onePoint_ext

/-- **Universality of `CompleteUrysohn`**: every separable metric space `X` (in any universe) embeds
isometrically into `CompleteUrysohn`. -/
theorem exists_isometry_of_separable (X : Type*) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ i : X → CompleteUrysohn, Isometry i := by
  classical
  -- Step 1: Handle empty `X`; otherwise fix a dense sequence `s` and build finite partial chains.
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · exact ⟨IsEmpty.elim hEmpty, by rw [isometry_iff_dist_eq]; intro x; exact hEmpty.elim x⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq X
  let State (n : ℕ) :=
    {f : Fin n → CompleteUrysohn // ∀ i j : Fin n, dist (f i) (f j) = dist (s i) (s j)}
  have hstep : ∀ (n : ℕ) (st : State n),
      ∃ st' : State (n + 1), ∀ i : Fin n, st'.1 i.castSucc = st.1 i := by
    intro n st
    let S : Finset X := Finset.univ.image (fun i : Fin n ↦ s i)
    let S' : Finset X := insert (s n) S
    have hbase : ∃ g : S → CompleteUrysohn, Isometry g ∧
        ∀ i : Fin n, g ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = st.1 i := by
      let g : S → CompleteUrysohn := fun x ↦ st.1 (Finset.mem_image.mp x.2).choose
      have hg_eq : ∀ i : Fin n,
          g ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = st.1 i := by
        intro i
        dsimp only [g]
        set j := (Finset.mem_image.mp
          (Finset.mem_image_of_mem (fun k : Fin n ↦ s k) (Finset.mem_univ i))).choose
        have hj : s j = s i := (Finset.mem_image.mp
          (Finset.mem_image_of_mem (fun k : Fin n ↦ s k) (Finset.mem_univ i))).choose_spec.2
        have hd : dist (st.1 j) (st.1 i) = 0 := by rw [st.2 j i, hj, dist_self]
        exact dist_eq_zero.mp hd
      refine ⟨g, ?_, hg_eq⟩
      rw [isometry_iff_dist_eq]
      intro x y
      set i := (Finset.mem_image.mp x.2).choose
      set j := (Finset.mem_image.mp y.2).choose
      have hi : s i = x.1 := (Finset.mem_image.mp x.2).choose_spec.2
      have hj : s j = y.1 := (Finset.mem_image.mp y.2).choose_spec.2
      change dist (st.1 i) (st.1 j) = dist x.1 y.1
      rw [st.2 i j, hi, hj]
    obtain ⟨g, hg, hgeq⟩ := hbase
    obtain ⟨g', hg', hagree⟩ :=
      hasFiniteMetricExtension.exists_isometry_extend S' {x : S' | x.1 ∈ S}
        (fun x ↦ g ⟨x.1, x.2⟩) (by
          rw [isometry_iff_dist_eq]
          intro x y
          exact hg.dist_eq ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)
    let f' : Fin (n + 1) → CompleteUrysohn := fun i ↦
      g' ⟨s i, if h : (i : ℕ) < n then
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩)
      else
        by have hi : (i : ℕ) = n := by omega
           rw [hi]; exact Finset.mem_insert_self _ _⟩
    refine ⟨⟨f', fun i j ↦ hg'.dist_eq _ _⟩, fun i ↦ ?_⟩
    have hi : (i.castSucc : ℕ) < n := i.2
    have hmem : s i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have ha := hagree ⟨⟨s i, Finset.mem_insert_of_mem hmem⟩, hmem⟩
    simpa [f', hi, hgeq i] using ha
  -- Step 2: Glue the compatible finite embeddings on `D = range s` and extend continuously to `X`.
  let chain : (n : ℕ) → State n :=
    Nat.rec ⟨Fin.elim0, fun i _ ↦ Fin.elim0 i⟩ (fun n st ↦ (hstep n st).choose)
  have hchain_agr : ∀ (n : ℕ) (i : Fin n), (chain (n + 1)).1 i.castSucc = (chain n).1 i :=
    fun n ↦ (hstep n (chain n)).choose_spec
  have hchain_agr_le : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (chain n).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = (chain m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih =>
      intro i
      exact (hchain_agr k ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩).trans (ih i)
  let D : Set X := Set.range s
  let φ₀ : D → CompleteUrysohn := fun x ↦
    let n := (Set.mem_range.mp x.2).choose
    (chain (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  have hφ₀_apply : ∀ n : ℕ,
      φ₀ ⟨s n, Set.mem_range_self n⟩ = (chain (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩ := by
    intro n
    dsimp only [φ₀]
    set m := (Set.mem_range.mp (Set.mem_range_self n : s n ∈ D)).choose
    have hm : s m = s n := (Set.mem_range.mp (Set.mem_range_self n : s n ∈ D)).choose_spec
    let k := max m n + 1
    have h1 : (chain k).1 ⟨m, by omega⟩ = (chain (m + 1)).1 ⟨m, Nat.lt_succ_self m⟩ :=
      hchain_agr_le (m := m + 1) (n := k) (by omega) ⟨m, Nat.lt_succ_self m⟩
    have h2 : (chain k).1 ⟨n, by omega⟩ = (chain (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩ :=
      hchain_agr_le (m := n + 1) (n := k) (by omega) ⟨n, Nat.lt_succ_self n⟩
    have hd : dist ((chain k).1 ⟨m, by omega⟩) ((chain k).1 ⟨n, by omega⟩) = 0 := by
      rw [(chain k).2 ⟨m, by omega⟩ ⟨n, by omega⟩, hm, dist_self]
    rw [← h1, ← h2]
    exact dist_eq_zero.mp hd
  have hφ₀_iso : Isometry φ₀ := by
    rw [isometry_iff_dist_eq]
    intro x y
    obtain ⟨m, hm⟩ := x.2
    obtain ⟨n, hn⟩ := y.2
    have hx : x = ⟨s m, Set.mem_range_self m⟩ := Subtype.ext hm.symm
    have hy : y = ⟨s n, Set.mem_range_self n⟩ := Subtype.ext hn.symm
    rw [hx, hy, hφ₀_apply m, hφ₀_apply n]
    let k := max m n + 1
    rw [← hchain_agr_le (m := m + 1) (n := k) (by omega) ⟨m, Nat.lt_succ_self m⟩,
      ← hchain_agr_le (m := n + 1) (n := k) (by omega) ⟨n, Nat.lt_succ_self n⟩]
    exact (chain k).2 ⟨m, by omega⟩ ⟨n, by omega⟩
  obtain ⟨I_fun, hI_iso, _⟩ := exists_isometry_extend_dense hs φ₀ hφ₀_iso
  exact ⟨I_fun, hI_iso⟩

/-- `CompleteUrysohn` is unbounded: for every point `x` and radius `R`, there exists `y` with
`R < dist x y`. -/
theorem exists_dist_gt (x : CompleteUrysohn) (R : ℝ) : ∃ y : CompleteUrysohn, R < dist x y := by
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  obtain ⟨y, hy⟩ := exists_onePoint_ext {x} (fun _ ↦ r) ⟨fun _ ↦ hr_pos, fun a b ↦ by
    have ha : a = b := Subtype.ext (by
      have h1 := Finset.mem_singleton.mp a.2
      have h2 := Finset.mem_singleton.mp b.2
      exact h1.trans h2.symm)
    subst ha
    simp [dist_self, hr_pos.le]⟩
  refine ⟨y, ?_⟩
  have hxy : dist y x = r := hy ⟨x, Finset.mem_singleton_self x⟩
  rw [dist_comm, hxy]
  linarith [le_max_left R 0]

/-- `CompleteUrysohn` is not bounded as a whole set. -/
theorem not_isBounded_univ : ¬ Bornology.IsBounded (Set.univ : Set CompleteUrysohn) := by
  intro hbd
  rw [Metric.isBounded_iff_subset_closedBall (coeRat ⟨0⟩)] at hbd
  obtain ⟨R, hR⟩ := hbd
  obtain ⟨y, hy⟩ := exists_dist_gt (coeRat ⟨0⟩) R
  have hmem : y ∈ Metric.closedBall (coeRat ⟨0⟩) R := hR (Set.mem_univ y)
  rw [Metric.mem_closedBall, dist_comm] at hmem
  linarith

end CompleteUrysohn

/-! ### Back-and-Forth Ultrahomogeneity and Uniqueness -/

/-- A finite partial isometric embedding from `S : Finset X` into `CompleteUrysohn`. -/
private abbrev PartialIso (X : Type*) [MetricSpace X] :=
  Σ (S : Finset X), {φ : S → CompleteUrysohn // Isometry φ}

/-- Forward step of Urysohn's back-and-forth construction: adjoin a prescribed point `x : X` to the
domain of a finite partial isometry into `CompleteUrysohn`. -/
private lemma extendPartialIsoFwd {X : Type*} [MetricSpace X]
    (st : PartialIso X) (x : X) :
    ∃ st' : PartialIso X, st.1 ⊆ st'.1 ∧ x ∈ st'.1 ∧
      ∀ (a : st.1) (ha : a.1 ∈ st'.1), st'.2.1 ⟨a.1, ha⟩ = st.2.1 a := by
  classical
  by_cases hx : x ∈ st.1
  · exact ⟨st, Finset.Subset.rfl, hx, fun _ _ ↦ rfl⟩
  · let S' : Finset X := insert x st.1
    obtain ⟨g, hg, hagr⟩ :=
      CompleteUrysohn.hasFiniteMetricExtension.exists_isometry_extend S' {a : S' | a.1 ∈ st.1}
        (fun a ↦ st.2.1 ⟨a.1, a.2⟩) (by
          rw [isometry_iff_dist_eq]
          intro a b
          exact st.2.2.dist_eq ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)
    refine ⟨⟨S', ⟨g, hg⟩⟩, Finset.subset_insert x st.1, Finset.mem_insert_self x st.1, ?_⟩
    intro a ha
    exact hagr ⟨⟨a.1, ha⟩, a.2⟩

/-- Backward step of Urysohn's back-and-forth construction: adjoin a prescribed target point
`y : CompleteUrysohn` to the range of a finite partial isometry from `X` when `X` satisfies
`HasFiniteMetricExtension`. -/
private lemma extendPartialIsoBwd {X : Type*} [MetricSpace X]
    (hX : HasFiniteMetricExtension X) (st : PartialIso X) (y : CompleteUrysohn) :
    ∃ st' : PartialIso X, st.1 ⊆ st'.1 ∧ (∃ a : st'.1, st'.2.1 a = y) ∧
      ∀ (a : st.1) (ha : a.1 ∈ st'.1), st'.2.1 ⟨a.1, ha⟩ = st.2.1 a := by
  classical
  -- Step 1: Invert `st.2.1` on its image `T` and handle `y ∈ T`; else extend `invMap` via `hX`.
  let T : Finset CompleteUrysohn := st.1.attach.image st.2.1
  let invMap : T → X := fun b ↦ (Finset.mem_image.mp b.2).choose.1
  have hinv_apply : ∀ b : T, st.2.1 (Finset.mem_image.mp b.2).choose = b.1 := fun b ↦
    (Finset.mem_image.mp b.2).choose_spec.2
  have hinv_iso : Isometry invMap := by
    rw [isometry_iff_dist_eq]
    intro b₁ b₂
    have h := st.2.2.dist_eq (Finset.mem_image.mp b₁.2).choose (Finset.mem_image.mp b₂.2).choose
    rw [hinv_apply b₁, hinv_apply b₂] at h
    exact h.symm
  by_cases hy : y ∈ T
  · exact ⟨st, Finset.Subset.rfl, ⟨(Finset.mem_image.mp hy).choose, hinv_apply ⟨y, hy⟩⟩,
      fun _ _ ↦ rfl⟩
  · -- Step 2: Extend `invMap` to `T ∪ {y}`, giving `x₀ ∉ st.1`, and extend `st.2.1` by `x₀ ↦ y`.
    let Y : Finset CompleteUrysohn := insert y T
    obtain ⟨g, hg, hagr⟩ := hX Y {b : Y | b.1 ∈ T}
      (fun b ↦ invMap ⟨b.1, b.2⟩) (by
        rw [isometry_iff_dist_eq]
        intro b₁ b₂
        exact hinv_iso.dist_eq ⟨b₁.1, b₁.2⟩ ⟨b₂.1, b₂.2⟩)
    let x₀ : X := g ⟨y, Finset.mem_insert_self y T⟩
    have hg_mem : ∀ (a : st.1) (haT : st.2.1 a ∈ T),
        g ⟨st.2.1 a, Finset.mem_insert_of_mem haT⟩ = a.1 := by
      intro a haT
      have ha := hagr ⟨⟨st.2.1 a, Finset.mem_insert_of_mem haT⟩, haT⟩
      change g ⟨st.2.1 a, Finset.mem_insert_of_mem haT⟩ = invMap ⟨st.2.1 a, haT⟩ at ha
      rw [ha]
      exact congrArg Subtype.val (st.2.2.injective (hinv_apply ⟨st.2.1 a, haT⟩))
    have hx₀_not : x₀ ∉ st.1 := by
      intro hx₀
      have hy_mem : st.2.1 ⟨x₀, hx₀⟩ ∈ T :=
        Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _, rfl⟩
      have hEq := hg.injective (hg_mem ⟨x₀, hx₀⟩ hy_mem)
      have hval : st.2.1 ⟨x₀, hx₀⟩ = y := congrArg Subtype.val hEq
      exact hy (hval ▸ hy_mem)
    let S' : Finset X := insert x₀ st.1
    let φ' : S' → CompleteUrysohn := fun a ↦ if ha : a.1 ∈ st.1 then st.2.1 ⟨a.1, ha⟩ else y
    have hφ'_iso : Isometry φ' := by
      rw [isometry_iff_dist_eq]
      intro a₁ a₂
      by_cases h1 : a₁.1 ∈ st.1 <;> by_cases h2 : a₂.1 ∈ st.1
      · simp only [φ', h1, h2, ↓reduceDIte]
        exact st.2.2.dist_eq ⟨a₁.1, h1⟩ ⟨a₂.1, h2⟩
      · have ha₂ : a₂.1 = x₀ := (Finset.mem_insert.mp a₂.2).resolve_right h2
        simp only [φ', h1, h2, ↓reduceDIte]
        have hmem1 : st.2.1 ⟨a₁.1, h1⟩ ∈ T :=
          Finset.mem_image.mpr ⟨⟨a₁.1, h1⟩, Finset.mem_attach _ _, rfl⟩
        have hdg := hg.dist_eq ⟨st.2.1 ⟨a₁.1, h1⟩, Finset.mem_insert_of_mem hmem1⟩
          ⟨y, Finset.mem_insert_self y T⟩
        rw [hg_mem ⟨a₁.1, h1⟩ hmem1] at hdg
        change _ = dist a₁.1 a₂.1
        rw [ha₂]
        exact hdg.symm
      · have ha₁ : a₁.1 = x₀ := (Finset.mem_insert.mp a₁.2).resolve_right h1
        simp only [φ', h1, h2, ↓reduceDIte]
        have hmem2 : st.2.1 ⟨a₂.1, h2⟩ ∈ T :=
          Finset.mem_image.mpr ⟨⟨a₂.1, h2⟩, Finset.mem_attach _ _, rfl⟩
        have hdg := hg.dist_eq ⟨y, Finset.mem_insert_self y T⟩
          ⟨st.2.1 ⟨a₂.1, h2⟩, Finset.mem_insert_of_mem hmem2⟩
        rw [hg_mem ⟨a₂.1, h2⟩ hmem2] at hdg
        change _ = dist a₁.1 a₂.1
        rw [ha₁]
        exact hdg.symm
      · have ha₁ : a₁.1 = x₀ := (Finset.mem_insert.mp a₁.2).resolve_right h1
        have ha₂ : a₂.1 = x₀ := (Finset.mem_insert.mp a₂.2).resolve_right h2
        simp only [φ', h1, h2, ↓reduceDIte, dist_self]
        have hEq : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
        simp [hEq]
    refine ⟨⟨S', ⟨φ', hφ'_iso⟩⟩, Finset.subset_insert x₀ st.1,
      ⟨⟨x₀, Finset.mem_insert_self x₀ st.1⟩, by simp [φ', hx₀_not]⟩, ?_⟩
    intro a _
    simp [φ', a.2]

/-- General back-and-forth extension theorem: any finite partial isometric embedding
`f : A → CompleteUrysohn` from a finite subset `A` of a nonempty complete separable metric space `X`
satisfying `HasFiniteMetricExtension X` extends to a surjective isometry
`X ≃ᵢ CompleteUrysohn`. -/
private lemma exists_isometryEquiv_extend_of_finite (X : Type*) [MetricSpace X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (hX : HasFiniteMetricExtension X) (A : Finset X) (f : A → CompleteUrysohn) (hf : Isometry f) :
    ∃ I : X ≃ᵢ CompleteUrysohn, ∀ a : A, I a = f a := by
  classical
  -- Step 1: Enumerate dense sequences in `X` and `CompleteUrysohn` and alternate fwd/bwd steps.
  obtain ⟨sX, hsX⟩ := TopologicalSpace.exists_dense_seq X
  let sU : ℕ → CompleteUrysohn := fun n ↦ CompleteUrysohn.coeRat ⟨n⟩
  have hsU : DenseRange sU := by
    refine CompleteUrysohn.denseRange_coeRat.mono ?_
    rintro _ ⟨⟨n⟩, rfl⟩
    exact ⟨n, rfl⟩
  have step_both : ∀ (st : PartialIso X) (n : ℕ),
      ∃ st' : PartialIso X, st.1 ⊆ st'.1 ∧ sX n ∈ st'.1 ∧ (∃ a : st'.1, st'.2.1 a = sU n) ∧
        ∀ (a : st.1) (ha : a.1 ∈ st'.1), st'.2.1 ⟨a.1, ha⟩ = st.2.1 a := by
    intro st n
    obtain ⟨st1, hsub1, he1, hagr1⟩ := extendPartialIsoFwd st (sX n)
    obtain ⟨st2, hsub2, he2, hagr2⟩ := extendPartialIsoBwd hX st1 (sU n)
    refine ⟨st2, hsub1.trans hsub2, hsub2 he1, he2, fun a ha ↦ ?_⟩
    rw [hagr2 ⟨a.1, hsub1 a.2⟩ ha, hagr1 a (hsub1 a.2)]
  -- Step 2: Glue the inductive back-and-forth chain on its dense union `D`.
  let chain : ℕ → PartialIso X := Nat.rec ⟨A, ⟨f, hf⟩⟩ (fun n st ↦ (step_both st n).choose)
  have hsub : ∀ n, (chain n).1 ⊆ (chain (n + 1)).1 := fun n ↦ (step_both (chain n) n).choose_spec.1
  have hdom : ∀ n, sX n ∈ (chain (n + 1)).1 := fun n ↦ (step_both (chain n) n).choose_spec.2.1
  have hran : ∀ n, ∃ a : (chain (n + 1)).1, (chain (n + 1)).2.1 a = sU n :=
    fun n ↦ (step_both (chain n) n).choose_spec.2.2.1
  have hagr : ∀ (n : ℕ) (a : (chain n).1) (ha : a.1 ∈ (chain (n + 1)).1),
      (chain (n + 1)).2.1 ⟨a.1, ha⟩ = (chain n).2.1 a :=
    fun n ↦ (step_both (chain n) n).choose_spec.2.2.2
  have hmono : ∀ {m n : ℕ}, m ≤ n → (chain m).1 ⊆ (chain n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | @step k _ ih => exact ih.trans (hsub k)
  have hagr_le : ∀ {m n : ℕ}, m ≤ n → ∀ (a : (chain m).1) (ha : a.1 ∈ (chain n).1),
      (chain n).2.1 ⟨a.1, ha⟩ = (chain m).2.1 a := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih => intro a ha; rw [hagr k ⟨a.1, hmono hmk a.2⟩ ha, ih a (hmono hmk a.2)]
  let D : Set X := ⋃ n : ℕ, ((chain n).1 : Set X)
  have hD_dense : Dense D := by
    refine hsX.mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, hdom n⟩
  let φ₀ : D → CompleteUrysohn := fun x ↦
    let n := (Set.mem_iUnion.mp x.2).choose
    (chain n).2.1 ⟨x.1, (Set.mem_iUnion.mp x.2).choose_spec⟩
  have hφ₀_eq : ∀ (n : ℕ) (a : (chain n).1),
      φ₀ ⟨a.1, Set.mem_iUnion.mpr ⟨n, a.2⟩⟩ = (chain n).2.1 a := by
    intro n a
    dsimp only [φ₀]
    set m := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨n, a.2⟩ : a.1 ∈ D)).choose
    have hm := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨n, a.2⟩ : a.1 ∈ D)).choose_spec
    rcases le_total m n with hmn | hnm
    · exact (hagr_le hmn ⟨a.1, hm⟩ a.2).symm
    · exact hagr_le hnm a hm
  have hφ₀_iso : Isometry φ₀ := by
    rw [isometry_iff_dist_eq]
    intro x y
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp x.2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp y.2
    let k := max m n
    have hxk := hmono (le_max_left m n) hm
    have hyk := hmono (le_max_right m n) hn
    rw [show φ₀ x = (chain k).2.1 ⟨x.1, hxk⟩ from hφ₀_eq k ⟨x.1, hxk⟩,
      show φ₀ y = (chain k).2.1 ⟨y.1, hyk⟩ from hφ₀_eq k ⟨y.1, hyk⟩]
    exact (chain k).2.2.dist_eq ⟨x.1, hxk⟩ ⟨y.1, hyk⟩
  -- Step 3: Extend `φ₀` continuously to `I_fun : X → CompleteUrysohn` and deduce surjectivity.
  obtain ⟨I_fun, hI_iso, hI_on_D⟩ := exists_isometry_extend_dense hD_dense φ₀ hφ₀_iso
  have hI_surj : Function.Surjective I_fun := by
    have hclosed : IsClosed (Set.range I_fun) := hI_iso.isClosedEmbedding.isClosed_range
    have hdense_ran : Dense (Set.range I_fun) := by
      refine hsU.mono ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨a, ha⟩ := hran n
      refine ⟨a.1, ?_⟩
      rw [hI_on_D ⟨a.1, Set.mem_iUnion.mpr ⟨n + 1, a.2⟩⟩, hφ₀_eq (n + 1) a, ha]
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense_ran.closure_eq]
  refine ⟨⟨Equiv.ofBijective I_fun ⟨hI_iso.injective, hI_surj⟩, hI_iso⟩, fun a ↦ ?_⟩
  change I_fun a.1 = f a
  rw [hI_on_D ⟨a.1, Set.mem_iUnion.mpr ⟨0, a.2⟩⟩, hφ₀_eq 0 a]
  rfl

/-- **Ultrahomogeneity of `CompleteUrysohn`**: every isometry `f : A → CompleteUrysohn` from a
finite subset `A : Finset CompleteUrysohn` extends to a surjective autoisometry
`I : CompleteUrysohn ≃ᵢ CompleteUrysohn`. -/
theorem CompleteUrysohn.exists_isometry_extend_of_finite (A : Finset CompleteUrysohn)
    (f : A → CompleteUrysohn) (hf : Isometry f) :
    ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, ∀ a : A, I a = f a :=
  exists_isometryEquiv_extend_of_finite
    CompleteUrysohn CompleteUrysohn.hasFiniteMetricExtension A f hf

end CompleteUrysohnSection

/-- **Urysohn's uniqueness theorem**: any nonempty complete separable metric space `X` (in any
universe) satisfying the finite metric extension property `(U)` (`HasFiniteMetricExtension X`) is
isometrically isomorphic to `CompleteUrysohn`. -/
theorem exists_isometryEquiv_completeUrysohn_of_hasFiniteMetricExtension
    (X : Type*) [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] (hX : HasFiniteMetricExtension X) :
    Nonempty (X ≃ᵢ CompleteUrysohn) := by
  classical
  obtain ⟨I, _⟩ := exists_isometryEquiv_extend_of_finite X hX ∅
    (fun a ↦ (Finset.notMem_empty _ a.2).elim)
    (by rw [isometry_iff_dist_eq]; intro a; exact (Finset.notMem_empty _ a.2).elim)
  exact ⟨I⟩

end Metric
