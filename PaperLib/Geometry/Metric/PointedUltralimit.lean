module

public import PaperLib.Geometry.Metric.CatZeroIsometry
public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Pointed Metric Ultralimits and Equivariant Gromov–Hausdorff Convergence

Pointed metric ultralimits of sequences of pointed pseudometric spaces, ultralimits of admissible
isometry sequences and their closed ultralimit subgroups, equivariant pointed Gromov–Hausdorff
convergence (Fukaya), and the equivalence between equivariant pointed GH convergence and pointed
metric ultralimits.

## Main declarations

* `Metric.IsAdmissiblePointSeq`, `Metric.ultralimitDist`, `Metric.PointedUltralimit`,
  `Metric.PointedUltralimit.mk`, `Metric.PointedUltralimit.basepoint`,
  `Metric.PointedUltralimit.instMetricSpace`: pointed metric ultralimits and metric structure.
* `Metric.IsAdmissibleIsomSeq`, `Metric.ultralimitIsom`, `Metric.ultralimitGroup`,
  `Metric.isClosed_ultralimitGroup`: ultralimit isometries and closedness of `ultralimitGroup`.
* `GromovHausdorff.IsEquivIsometry`, `GromovHausdorff.EquivIsometric`,
  `GromovHausdorff.IsEquivPointedGHApprox`, `GromovHausdorff.TendstoEquivPointedGH`: equivariant
  pointed isometries, GH approximations, and GH convergence.
* `GromovHausdorff.TendstoEquivPointedGH.equivIsometric_ultralimit`,
  `Metric.exists_subseq_tendstoEquivPointedGH_ultralimit`,
  `GromovHausdorff.tendstoEquivPointedGH_of_forall_ultralimit`: equivalence between equivariant
  pointed GH convergence and pointed metric ultralimits, with non-vacuity witnesses.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

universe u v w

private noncomputable def maxFilterIdx (P : ℕ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  let S := (Finset.range (n + 1)).filter fun m ↦ P m n
  exact if hS : S.Nonempty then S.max' hS else 0

private lemma maxFilterIdx_spec {P : ℕ → ℕ → Prop} {M n : ℕ} (hMn : M ≤ n) (hP : P M n) :
    M ≤ maxFilterIdx P n ∧ P (maxFilterIdx P n) n := by
  classical
  set S := (Finset.range (n + 1)).filter fun m ↦ P m n
  have hM : M ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hMn), hP⟩
  have hS : S.Nonempty := ⟨M, hM⟩
  have hdef : maxFilterIdx P n = S.max' hS := dite_eq_left hS
  rw [hdef]
  exact ⟨Finset.le_max' S M hM, (Finset.mem_filter.1 (Finset.max'_mem S hS)).2⟩

/-! ### Pointed Metric Ultralimits -/

section PointedUltralimits

namespace Metric

variable {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]

/-- `y : ∀ n, X n` is admissible relative to `p` along `ω` if `dist (p n) (y n)` is eventually
bounded above along `ω`. -/
def IsAdmissiblePointSeq (ω : Ultrafilter ℕ) (p y : ∀ n, X n) : Prop :=
  ∃ M : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (p n) (y n) ≤ M

theorem isAdmissiblePointSeq_def (ω : Ultrafilter ℕ) (p y : ∀ n, X n) :
    IsAdmissiblePointSeq ω p y = ∃ M : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (p n) (y n) ≤ M := rfl

theorem isAdmissiblePointSeq_iff {ω : Ultrafilter ℕ} {p y : ∀ n, X n} :
    IsAdmissiblePointSeq ω p y ↔ ∃ M : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (p n) (y n) ≤ M := Iff.rfl

/-- The basepoint sequence itself is admissible with bound `0`. -/
theorem isAdmissiblePointSeq_self (ω : Ultrafilter ℕ) (p : ∀ n, X n) :
    IsAdmissiblePointSeq ω p p := ⟨0, Eventually.of_forall fun _ ↦ by simp⟩

/-- Two admissible point sequences have eventually bounded pairwise distances along `ω`. -/
theorem IsAdmissiblePointSeq.dist_bdd {ω : Ultrafilter ℕ} {p y z : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z) :
    ∃ M : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (y n) (z n) ≤ M := by
  obtain ⟨M₁, hM₁⟩ := hy; obtain ⟨M₂, hM₂⟩ := hz; refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with n h₁ h₂; linarith [dist_triangle_left (y n) (z n) (p n)]

/-- The ultralimit pseudodistance between two point sequences `y, z : ∀ n, X n` along `ω`. -/
noncomputable def ultralimitDist (ω : Ultrafilter ℕ) (y z : ∀ n, X n) : ℝ :=
  Filter.limUnder (ω : Filter ℕ) (fun n ↦ dist (y n) (z n))

theorem ultralimitDist_def (ω : Ultrafilter ℕ) (y z : ∀ n, X n) :
    ultralimitDist ω y z = Filter.limUnder (ω : Filter ℕ) (fun n ↦ dist (y n) (z n)) := rfl

/-- Coordinatewise distances between admissible sequences converge along `ω`. -/
theorem IsAdmissiblePointSeq.tendsto_ultralimitDist {ω : Ultrafilter ℕ} {p y z : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z) :
    Tendsto (fun n ↦ dist (y n) (z n)) (ω : Filter ℕ) (𝓝 (ultralimitDist ω y z)) := by
  obtain ⟨M, hM⟩ := hy.dist_bdd hz
  have hmem : Set.Icc (0 : ℝ) M ∈ ω.map (fun n ↦ dist (y n) (z n)) :=
    Filter.mem_map.2 (hM.mono fun _ hn ↦ ⟨dist_nonneg, hn⟩)
  obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  have hLt : Tendsto (fun n ↦ dist (y n) (z n)) (ω : Filter ℕ) (𝓝 L) := hL
  rwa [ultralimitDist_def, hLt.limUnder_eq]

/-- `Metric.ultralimitDist` is nonnegative on admissible point sequences. -/
theorem ultralimitDist_nonneg {ω : Ultrafilter ℕ} {p y z : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z) :
    0 ≤ ultralimitDist ω y z :=
  ge_of_tendsto (hy.tendsto_ultralimitDist hz) (Eventually.of_forall fun _ ↦ dist_nonneg)

@[simp]
theorem ultralimitDist_self (ω : Ultrafilter ℕ) (y : ∀ n, X n) : ultralimitDist ω y y = 0 := by
  simpa only [ultralimitDist_def, dist_self] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := (ω : Filter ℕ))).limUnder_eq

/-- `Metric.ultralimitDist` is symmetric. -/
theorem ultralimitDist_comm (ω : Ultrafilter ℕ) (y z : ∀ n, X n) :
    ultralimitDist ω y z = ultralimitDist ω z y := by simp only [ultralimitDist_def, dist_comm]

/-- `Metric.ultralimitDist` satisfies the triangle inequality on admissible point sequences. -/
theorem ultralimitDist_triangle {ω : Ultrafilter ℕ} {p y z w : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z)
    (hw : IsAdmissiblePointSeq ω p w) :
    ultralimitDist ω y w ≤ ultralimitDist ω y z + ultralimitDist ω z w :=
  le_of_tendsto_of_tendsto (hy.tendsto_ultralimitDist hw)
    ((hy.tendsto_ultralimitDist hz).add (hz.tendsto_ultralimitDist hw))
    (Eventually.of_forall fun _ ↦ dist_triangle _ _ _)

/-- An eventual upper bound on coordinatewise distances passes to `Metric.ultralimitDist`. -/
theorem ultralimitDist_le_of_eventually_le {ω : Ultrafilter ℕ} {p y z : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z) {C : ℝ}
    (hC : ∀ᶠ n in (ω : Filter ℕ), dist (y n) (z n) ≤ C) :
    ultralimitDist ω y z ≤ C :=
  le_of_tendsto (hy.tendsto_ultralimitDist hz) hC

/-- Setoid on admissible point sequences given by vanishing `Metric.ultralimitDist`. -/
def pointedUltralimitSetoid (ω : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n) :
    Setoid {y : ∀ n, X n // IsAdmissiblePointSeq ω p y} where
  r y z := ultralimitDist ω y.1 z.1 = 0
  iseqv :=
    { refl := fun y ↦ ultralimitDist_self ω y.1
      symm := fun h ↦ by rwa [ultralimitDist_comm]
      trans := fun {y z w} hyz hzw ↦ le_antisymm
        ((ultralimitDist_triangle y.2 z.2 w.2).trans (by rw [hyz, hzw, add_zero]))
        (ultralimitDist_nonneg y.2 w.2) }

/-- The pointed metric ultralimit of `(X n, p n)` along `ω`, defined as the quotient of admissible
point sequences by vanishing ultralimit distance. -/
def PointedUltralimit (ω : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n) : Type u :=
  Quotient (pointedUltralimitSetoid ω X p)

namespace PointedUltralimit

/-- The canonical projection of an admissible point sequence into `Metric.PointedUltralimit`. -/
def mk {ω : Ultrafilter ℕ} {p : ∀ n, X n} (y : ∀ n, X n)
    (hy : IsAdmissiblePointSeq ω p y) : PointedUltralimit ω X p :=
  Quotient.mk (pointedUltralimitSetoid ω X p) ⟨y, hy⟩

/-- The canonical basepoint of `Metric.PointedUltralimit`, represented by `p`. -/
def basepoint (ω : Ultrafilter ℕ) (p : ∀ n, X n) : PointedUltralimit ω X p :=
  mk p (isAdmissiblePointSeq_self ω p)

/-- Every pointed metric ultralimit is inhabited by its basepoint. -/
instance instNonempty {ω : Ultrafilter ℕ} {p : ∀ n, X n} :
    Nonempty (PointedUltralimit ω X p) := ⟨basepoint ω p⟩

/-- Every point in `Metric.PointedUltralimit` admits an admissible representing sequence. -/
theorem exists_rep {ω : Ultrafilter ℕ} {p : ∀ n, X n} (x : PointedUltralimit ω X p) :
    ∃ (y : ∀ n, X n) (hy : IsAdmissiblePointSeq ω p y), x = mk y hy :=
  Quotient.inductionOn (s := pointedUltralimitSetoid ω X p) x fun ⟨y, hy⟩ ↦ ⟨y, hy, rfl⟩

/-- Induction principle on `Metric.PointedUltralimit` via admissible representing sequences. -/
theorem ind {ω : Ultrafilter ℕ} {p : ∀ n, X n} {motive : PointedUltralimit ω X p → Prop}
    (h : ∀ (y : ∀ n, X n) (hy : IsAdmissiblePointSeq ω p y), motive (mk y hy))
    (x : PointedUltralimit ω X p) : motive x :=
  Quotient.inductionOn (s := pointedUltralimitSetoid ω X p) x fun ⟨y, hy⟩ ↦ h y hy

theorem distFn_respects {ω : Ultrafilter ℕ} {p : ∀ n, X n}
    {y₁ z₁ y₂ z₂ : {y : ∀ n, X n // IsAdmissiblePointSeq ω p y}}
    (hy : (pointedUltralimitSetoid ω X p).r y₁ y₂)
    (hz : (pointedUltralimitSetoid ω X p).r z₁ z₂) :
    ultralimitDist ω y₁.1 z₁.1 = ultralimitDist ω y₂.1 z₂.1 := by
  change ultralimitDist ω y₁.1 y₂.1 = 0 at hy; change ultralimitDist ω z₁.1 z₂.1 = 0 at hz
  have h1 := ultralimitDist_triangle y₁.2 y₂.2 z₁.2
  have h2 := ultralimitDist_triangle y₂.2 z₂.2 z₁.2
  have h3 := ultralimitDist_triangle y₂.2 y₁.2 z₂.2
  have h4 := ultralimitDist_triangle y₁.2 z₁.2 z₂.2
  rw [ultralimitDist_comm ω z₂.1 z₁.1] at h2; rw [ultralimitDist_comm ω y₂.1 y₁.1] at h3
  linarith

/-- The canonical metric space structure on `Metric.PointedUltralimit ω X p`. -/
noncomputable instance instMetricSpace {ω : Ultrafilter ℕ} {p : ∀ n, X n} :
    MetricSpace (PointedUltralimit ω X p) where
  dist := Quotient.lift₂ (fun y z ↦ ultralimitDist ω y.1 z.1) fun _ _ _ _ ↦ distFn_respects
  dist_self x := Quotient.inductionOn x fun y ↦ ultralimitDist_self ω y.1
  dist_comm x y := Quotient.inductionOn₂ x y fun a b ↦ ultralimitDist_comm ω a.1 b.1
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun a b c ↦ ultralimitDist_triangle a.2 b.2 c.2
  eq_of_dist_eq_zero {x y} h := Quotient.inductionOn₂ x y (fun _ _ h' ↦ Quotient.sound h') h

@[simp, grind =]
theorem dist_mk_mk {ω : Ultrafilter ℕ} {p y z : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z) :
    dist (mk y hy) (mk z hz) = ultralimitDist ω y z := rfl

theorem mk_eq_mk_iff {ω : Ultrafilter ℕ} {p y z : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z) :
    mk y hy = mk z hz ↔ ultralimitDist ω y z = 0 := by rw [← dist_eq_zero, dist_mk_mk]

/-- Coordinatewise distances between representatives converge along `ω` to the metric distance. -/
theorem tendsto_dist_mk_mk {ω : Ultrafilter ℕ} {p y z : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) (hz : IsAdmissiblePointSeq ω p z) :
    Tendsto (fun n ↦ dist (y n) (z n)) (ω : Filter ℕ) (𝓝 (dist (mk y hy) (mk z hz))) :=
  hy.tendsto_ultralimitDist hz

/-- An eventual distance bound from `p n` passes to the distance from `basepoint ω p`. -/
theorem dist_basepoint_mk_le {ω : Ultrafilter ℕ} {p y : ∀ n, X n}
    (hy : IsAdmissiblePointSeq ω p y) {C : ℝ}
    (hC : ∀ᶠ n in (ω : Filter ℕ), dist (p n) (y n) ≤ C) :
    dist (basepoint ω p) (mk y hy) ≤ C :=
  ultralimitDist_le_of_eventually_le (isAdmissiblePointSeq_self ω p) hy hC

end PointedUltralimit

end Metric

end PointedUltralimits

/-! ### Ultralimit Isometries and Ultralimit Groups -/

section UltralimitGroup

namespace Metric

variable {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]

/-- `g : ∀ n, X n ≃ᵢ X n` is admissible relative to `p` along `ω` if `dist (p n) (g n (p n))`
is eventually bounded above along `ω`. -/
def IsAdmissibleIsomSeq (ω : Ultrafilter ℕ) (p : ∀ n, X n) (g : ∀ n, X n ≃ᵢ X n) : Prop :=
  ∃ M : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (p n) (g n (p n)) ≤ M

theorem isAdmissibleIsomSeq_def (ω : Ultrafilter ℕ) (p : ∀ n, X n) (g : ∀ n, X n ≃ᵢ X n) :
    IsAdmissibleIsomSeq ω p g = ∃ M : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (p n) (g n (p n)) ≤ M := rfl

theorem isAdmissibleIsomSeq_iff {ω : Ultrafilter ℕ} {p : ∀ n, X n} {g : ∀ n, X n ≃ᵢ X n} :
    IsAdmissibleIsomSeq ω p g ↔
      ∃ M : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (p n) (g n (p n)) ≤ M := Iff.rfl

/-- The constant identity isometry sequence is admissible with bound `0`. -/
theorem isAdmissibleIsomSeq_one (ω : Ultrafilter ℕ) (p : ∀ n, X n) :
    IsAdmissibleIsomSeq ω p (fun _ ↦ 1) := ⟨0, Eventually.of_forall fun _ ↦ by simp⟩

/-- The pointwise product of two admissible isometry sequences is admissible. -/
theorem IsAdmissibleIsomSeq.mul {ω : Ultrafilter ℕ} {p : ∀ n, X n} {g h : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) (hh : IsAdmissibleIsomSeq ω p h) :
    IsAdmissibleIsomSeq ω p (fun n ↦ g n * h n) := by
  obtain ⟨M₁, hM₁⟩ := hg; obtain ⟨M₂, hM₂⟩ := hh; refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with n h₁ h₂; rw [IsometryEquiv.mul_apply]
  have htri := dist_triangle (p n) (g n (p n)) (g n (h n (p n)))
  rw [(g n).dist_eq] at htri; linarith

/-- The pointwise inverse of an admissible isometry sequence is admissible. -/
theorem IsAdmissibleIsomSeq.inv {ω : Ultrafilter ℕ} {p : ∀ n, X n} {g : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) : IsAdmissibleIsomSeq ω p (fun n ↦ (g n)⁻¹) := by
  obtain ⟨M, hM⟩ := hg; refine ⟨M, hM.mono fun n hn ↦ ?_⟩
  have hinv : (g n) ((g n)⁻¹ (p n)) = p n := (g n).apply_symm_apply (p n)
  rw [← (g n).dist_eq, hinv, dist_comm]; exact hn

/-- Applying an admissible isometry sequence to an admissible point sequence is admissible. -/
theorem IsAdmissibleIsomSeq.apply {ω : Ultrafilter ℕ} {p y : ∀ n, X n} {g : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) (hy : IsAdmissiblePointSeq ω p y) :
    IsAdmissiblePointSeq ω p (fun n ↦ g n (y n)) := by
  obtain ⟨M₁, hM₁⟩ := hg; obtain ⟨M₂, hM₂⟩ := hy; refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [hM₁, hM₂] with n h₁ h₂
  have htri := dist_triangle (p n) (g n (p n)) (g n (y n))
  rw [(g n).dist_eq] at htri; linarith

/-- Underlying map on `Metric.PointedUltralimit ω X p` induced by an admissible sequence of
isometries `g`. -/
def ultralimitIsomFun (ω : Ultrafilter ℕ) {p : ∀ n, X n} {g : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) : PointedUltralimit ω X p → PointedUltralimit ω X p :=
  Quotient.lift (s := pointedUltralimitSetoid ω X p)
    (fun y ↦ PointedUltralimit.mk (fun n ↦ g n (y.1 n)) (hg.apply y.2)) fun y z h ↦ by
      change ultralimitDist ω y.1 z.1 = 0 at h; rw [PointedUltralimit.mk_eq_mk_iff]
      simpa only [ultralimitDist_def, IsometryEquiv.dist_eq] using h

/-- The ultralimit isometry on `Metric.PointedUltralimit ω X p` induced by an admissible sequence
of self-isometries `g : ∀ n, X n ≃ᵢ X n`. -/
noncomputable def ultralimitIsom (ω : Ultrafilter ℕ) {p : ∀ n, X n} {g : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) : PointedUltralimit ω X p ≃ᵢ PointedUltralimit ω X p where
  toFun := ultralimitIsomFun ω hg
  invFun := ultralimitIsomFun ω hg.inv
  left_inv x := by
    obtain ⟨y, hy, rfl⟩ := PointedUltralimit.exists_rep x
    change PointedUltralimit.mk (fun n ↦ (g n)⁻¹ (g n (y n))) _ = PointedUltralimit.mk y hy
    rw [PointedUltralimit.mk_eq_mk_iff]; simp
  right_inv x := by
    obtain ⟨y, hy, rfl⟩ := PointedUltralimit.exists_rep x
    change PointedUltralimit.mk (fun n ↦ g n ((g n)⁻¹ (y n))) _ = PointedUltralimit.mk y hy
    have hfun : (fun n ↦ g n ((g n)⁻¹ (y n))) = y :=
      funext fun n ↦ (g n).apply_symm_apply (y n)
    rw [PointedUltralimit.mk_eq_mk_iff, hfun, ultralimitDist_self]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨a, ha, rfl⟩ := PointedUltralimit.exists_rep x
    obtain ⟨b, hb, rfl⟩ := PointedUltralimit.exists_rep y
    change dist (PointedUltralimit.mk (fun n ↦ g n (a n)) (hg.apply ha))
      (PointedUltralimit.mk (fun n ↦ g n (b n)) (hg.apply hb)) = _
    simp only [PointedUltralimit.dist_mk_mk, ultralimitDist_def, IsometryEquiv.dist_eq]

@[simp, grind =]
theorem ultralimitIsom_mk (ω : Ultrafilter ℕ) {p y : ∀ n, X n} {g : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) (hy : IsAdmissiblePointSeq ω p y) :
    ultralimitIsom ω hg (PointedUltralimit.mk y hy) =
      PointedUltralimit.mk (fun n ↦ g n (y n)) (hg.apply hy) := rfl

@[simp]
theorem ultralimitIsom_one (ω : Ultrafilter ℕ) (p : ∀ n, X n) :
    ultralimitIsom ω (isAdmissibleIsomSeq_one ω p) = 1 := by
  ext x; obtain ⟨y, hy, rfl⟩ := PointedUltralimit.exists_rep x
  rw [ultralimitIsom_mk, IsometryEquiv.coe_one, id_eq, PointedUltralimit.mk_eq_mk_iff]; simp

/-- `Metric.ultralimitIsom` preserves products of admissible isometry sequences. -/
theorem ultralimitIsom_mul (ω : Ultrafilter ℕ) {p : ∀ n, X n} {g h : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) (hh : IsAdmissibleIsomSeq ω p h) :
    ultralimitIsom ω (hg.mul hh) = ultralimitIsom ω hg * ultralimitIsom ω hh := by
  ext x; obtain ⟨y, hy, rfl⟩ := PointedUltralimit.exists_rep x
  rw [ultralimitIsom_mk, IsometryEquiv.mul_apply, ultralimitIsom_mk, ultralimitIsom_mk]; rfl

/-- `Metric.ultralimitIsom` preserves inverses of admissible isometry sequences. -/
theorem ultralimitIsom_inv (ω : Ultrafilter ℕ) {p : ∀ n, X n} {g : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) :
    ultralimitIsom ω hg.inv = (ultralimitIsom ω hg)⁻¹ := rfl

/-- The ultralimit subgroup of `G n ≤ (X n ≃ᵢ X n)` along `ω`, consisting of all
`Metric.ultralimitIsom ω hg` where `g n ∈ G n` eventually along `ω`. -/
def ultralimitGroup (ω : Ultrafilter ℕ) (p : ∀ n, X n) (G : ∀ n, Subgroup (X n ≃ᵢ X n)) :
    Subgroup (PointedUltralimit ω X p ≃ᵢ PointedUltralimit ω X p) where
  carrier := {g_ω | ∃ (g : ∀ n, X n ≃ᵢ X n) (hg : IsAdmissibleIsomSeq ω p g),
    (∀ᶠ n in (ω : Filter ℕ), g n ∈ G n) ∧ g_ω = ultralimitIsom ω hg}
  one_mem' := ⟨fun _ ↦ 1, isAdmissibleIsomSeq_one ω p,
    Eventually.of_forall fun n ↦ (G n).one_mem, (ultralimitIsom_one ω p).symm⟩
  mul_mem' := by
    rintro _ _ ⟨g, hg, hgG, rfl⟩ ⟨h, hh, hhG, rfl⟩
    refine ⟨fun n ↦ g n * h n, hg.mul hh, ?_, (ultralimitIsom_mul ω hg hh).symm⟩
    filter_upwards [hgG, hhG] with n hgn hhn using (G n).mul_mem hgn hhn
  inv_mem' := by
    rintro _ ⟨g, hg, hgG, rfl⟩
    exact ⟨fun n ↦ (g n)⁻¹, hg.inv, hgG.mono fun n hgn ↦ (G n).inv_mem hgn,
      (ultralimitIsom_inv ω hg).symm⟩

theorem mem_ultralimitGroup_iff {ω : Ultrafilter ℕ} {p : ∀ n, X n}
    {G : ∀ n, Subgroup (X n ≃ᵢ X n)}
    {g_ω : PointedUltralimit ω X p ≃ᵢ PointedUltralimit ω X p} :
    g_ω ∈ ultralimitGroup ω p G ↔ ∃ (g : ∀ n, X n ≃ᵢ X n) (hg : IsAdmissibleIsomSeq ω p g),
      (∀ᶠ n in (ω : Filter ℕ), g n ∈ G n) ∧ g_ω = ultralimitIsom ω hg := Iff.rfl

/-- Every admissible sequence eventually in `G n` induces an element of `ultralimitGroup ω p G`. -/
theorem ultralimitIsom_mem_ultralimitGroup {ω : Ultrafilter ℕ} {p : ∀ n, X n}
    {G : ∀ n, Subgroup (X n ≃ᵢ X n)} {g : ∀ n, X n ≃ᵢ X n}
    (hg : IsAdmissibleIsomSeq ω p g) (hgG : ∀ᶠ n in (ω : Filter ℕ), g n ∈ G n) :
    ultralimitIsom ω hg ∈ ultralimitGroup ω p G := ⟨g, hg, hgG, rfl⟩

/-- Monotonicity of `Metric.ultralimitGroup` with respect to coordinatewise subgroup inclusion. -/
theorem ultralimitGroup_mono {ω : Ultrafilter ℕ} (p : ∀ n, X n)
    {G H : ∀ n, Subgroup (X n ≃ᵢ X n)} (hGH : ∀ n, G n ≤ H n) :
    ultralimitGroup ω p G ≤ ultralimitGroup ω p H := by
  rintro _ ⟨g, hg, hgG, rfl⟩; exact ⟨g, hg, hgG.mono fun n hn ↦ hGH n hn, rfl⟩

/-- The ultralimit of coordinatewise subgroup intersections is at most the infimum of the
ultralimit subgroups. -/
theorem ultralimitGroup_inf_le (ω : Ultrafilter ℕ) (p : ∀ n, X n)
    (G H : ∀ n, Subgroup (X n ≃ᵢ X n)) :
    ultralimitGroup ω p (fun n ↦ G n ⊓ H n) ≤ ultralimitGroup ω p G ⊓ ultralimitGroup ω p H :=
  le_inf (ultralimitGroup_mono p fun _ ↦ inf_le_left)
    (ultralimitGroup_mono p fun _ ↦ inf_le_right)

/-- If `PointedUltralimit ω X p` is proper and `ω` is free, `ultralimitGroup ω p G` is closed. -/
theorem isClosed_ultralimitGroup {ω : Ultrafilter ℕ} (hω : ω.IsFree) (p : ∀ n, X n)
    [ProperSpace (PointedUltralimit ω X p)] (G : ∀ n, Subgroup (X n ≃ᵢ X n)) :
    IsClosed (ultralimitGroup ω p G :
      Set (PointedUltralimit ω X p ≃ᵢ PointedUltralimit ω X p)) := by
  classical
  rw [← closure_subset_iff_isClosed]; intro g_inf hg_cl
  let Z := PointedUltralimit ω X p
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq Z
  let z : ℕ → Z | 0 => PointedUltralimit.basepoint ω p | k + 1 => seq k
  have hz_dense : DenseRange z := by
    rw [denseRange_iff_closure_range] at hseq_dense ⊢
    refine Set.eq_univ_of_subset (closure_mono ?_) hseq_dense
    rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
  choose y hy hy_eq using fun k : ℕ ↦ (match k with
    | 0 => ⟨p, isAdmissiblePointSeq_self ω p, rfl⟩
    | k + 1 => PointedUltralimit.exists_rep (seq k) :
      ∃ (y : ∀ n, X n) (hy : IsAdmissiblePointSeq ω p y), z k = PointedUltralimit.mk y hy)
  choose w hw hw_eq using fun k : ℕ ↦ PointedUltralimit.exists_rep (g_inf (z k))
  have happrox : ∀ m : ℕ, ∃ h ∈ ultralimitGroup ω p G,
      ∀ k ≤ m, dist (h (z k)) (g_inf (z k)) < 1 / (m + 1 : ℝ) := fun m ↦ by
    let U : Set (Z ≃ᵢ Z) := ⋂ k ∈ Finset.range (m + 1),
      {h : Z ≃ᵢ Z | dist (h (z k)) (g_inf (z k)) < 1 / (m + 1 : ℝ)}
    have hU_open : IsOpen U := isOpen_biInter_finset fun k _ ↦
      isOpen_lt ((continuous_id.eval continuous_const).dist continuous_const) continuous_const
    have hU_mem : g_inf ∈ U := by
      simp only [U, mem_iInter]; intro _ _; rw [Set.mem_ofPred_eq, dist_self]; positivity
    obtain ⟨h, hhU, hhG⟩ := _root_.mem_closure_iff.1 hg_cl U hU_open hU_mem
    refine ⟨h, hhG, fun k hk ↦ ?_⟩
    exact mem_iInter₂.1 hhU k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  choose hm hm_mem hm_dist using happrox
  choose γ hγ hγG hγ_eq using fun m ↦ mem_ultralimitGroup_iff.1 (hm_mem m)
  let P : ℕ → ℕ → Prop := fun m n ↦ m ≤ n ∧ γ m n ∈ G n ∧
    ∀ k ≤ m, dist (γ m n (y k n)) (w k n) < 1 / (m + 1 : ℝ)
  have hA_mem : ∀ m : ℕ, ∀ᶠ n in (ω : Filter ℕ), P m n := fun m ↦ by
    have hge : ∀ᶠ n in (ω : Filter ℕ), m ≤ n := hω.le_atTop (eventually_ge_atTop m)
    have hfin : ∀ᶠ n in (ω : Filter ℕ),
        ∀ k ∈ Finset.range (m + 1), dist (γ m n (y k n)) (w k n) < 1 / (m + 1 : ℝ) := by
      refine (eventually_all_finset (Finset.range (m + 1))).2 fun k hk ↦ ?_
      have ht := PointedUltralimit.tendsto_dist_mk_mk ((hγ m).apply (hy k)) (hw k)
      rw [← ultralimitIsom_mk ω (hγ m) (hy k), ← hγ_eq m, ← hy_eq k, ← hw_eq k] at ht
      exact ht.eventually (gt_mem_nhds (hm_dist m k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))
    filter_upwards [hge, hγG m, hfin] with n hmn hgn hkn
    exact ⟨hmn, hgn, fun k hk ↦ hkn k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))⟩
  let mStar : ℕ → ℕ := maxFilterIdx P
  let g : ∀ n, X n ≃ᵢ X n := fun n ↦ γ (mStar n) n
  have hg_adm : IsAdmissibleIsomSeq ω p g := by
    obtain ⟨M₀, hM₀⟩ := hw 0
    have hy0 : ∀ᶠ n in (ω : Filter ℕ), dist (y 0 n) (p n) < 1 := by
      have ht := PointedUltralimit.tendsto_dist_mk_mk (hy 0) (isAdmissiblePointSeq_self ω p)
      have h0 : dist (PointedUltralimit.mk (y 0) (hy 0))
          (PointedUltralimit.mk p (isAdmissiblePointSeq_self ω p)) = 0 := by
        change dist (PointedUltralimit.mk (y 0) (hy 0)) (PointedUltralimit.basepoint ω p) = 0
        rw [← hy_eq 0, dist_self]
      rw [h0] at ht; exact ht.eventually (gt_mem_nhds zero_lt_one)
    refine ⟨M₀ + 2, ?_⟩; filter_upwards [hA_mem 0, hM₀, hy0] with n hn hwn hy0n
    have hspec := (maxFilterIdx_spec hn.1 hn).2.2.2 0 (Nat.zero_le _)
    have h1 : (1 : ℝ) / ((mStar n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (mStar n)]) (by positivity)
    have htri := dist_triangle4 (p n) (w 0 n) (g n (y 0 n)) (g n (p n))
    rw [dist_comm (w 0 n) (g n (y 0 n)), (g n).dist_eq] at htri; linarith
  refine ⟨g, hg_adm, (hA_mem 0).mono fun n hn ↦ (maxFilterIdx_spec hn.1 hn).2.2.1, ?_⟩
  symm; refine IsometryEquiv.ext fun x ↦ congrFun (Continuous.ext_on hz_dense
    (ultralimitIsom ω hg_adm).continuous g_inf.continuous ?_) x
  rintro _ ⟨k, rfl⟩
  refine dist_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
  rw [zero_add]; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); let M := max k N
  have hM_le : 1 / (M + 1 : ℝ) ≤ ε := by
    have hM_ge : (N : ℝ) ≤ M := Nat.cast_le.2 (le_max_right k N)
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < N * ε := (div_lt_iff₀ hε).1 hN; nlinarith
  rw [hw_eq k, hy_eq k, ultralimitIsom_mk, PointedUltralimit.dist_mk_mk]
  refine ultralimitDist_le_of_eventually_le (hg_adm.apply (hy k)) (hw k) ?_
  filter_upwards [hA_mem M] with n hn
  obtain ⟨hM_le_m, hmA⟩ := maxFilterIdx_spec hn.1 hn
  have hmono : 1 / (mStar n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hM_le_m)
  exact ((hmA.2.2 k ((le_max_left k N).trans hM_le_m)).le.trans hmono).trans hM_le

end Metric

end UltralimitGroup

/-! ### Equivariant Isometry and Equivariant Pointed GH Convergence -/

section EquivariantPointedGH

namespace GromovHausdorff

/-- `F : X ≃ᵢ Y` is an equivariant pointed isometry from `(X, p, G)` to `(Y, q, H)` if `F p = q`
and conjugation by `F` maps `G` onto `H`. -/
def IsEquivIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p : X)
    (G : Subgroup (X ≃ᵢ X)) (q : Y) (H : Subgroup (Y ≃ᵢ Y)) (F : X ≃ᵢ Y) : Prop :=
  F p = q ∧ H = G.map (IsometryEquiv.conjMulEquiv F).toMulEquiv

theorem isEquivIsometry_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p : X)
    (G : Subgroup (X ≃ᵢ X)) (q : Y) (H : Subgroup (Y ≃ᵢ Y)) (F : X ≃ᵢ Y) :
    IsEquivIsometry p G q H F =
      (F p = q ∧ H = G.map (IsometryEquiv.conjMulEquiv F).toMulEquiv) := rfl

@[simp, grind =]
theorem isEquivIsometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)} {F : X ≃ᵢ Y} :
    IsEquivIsometry p G q H F ↔
      F p = q ∧ H = G.map (IsometryEquiv.conjMulEquiv F).toMulEquiv := Iff.rfl

/-- The identity isometry is an equivariant pointed isometry. -/
theorem IsEquivIsometry.refl {X : Type*} [PseudoMetricSpace X] (p : X) (G : Subgroup (X ≃ᵢ X)) :
    IsEquivIsometry p G p G (IsometryEquiv.refl X) := by
  refine ⟨rfl, ?_⟩; ext g
  simp only [Subgroup.mem_map, IsometryEquiv.conjMulEquiv_refl,
    ContinuousMulEquiv.toMulEquiv_eq_coe]
  exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by change x = g at hEq; rwa [← hEq]⟩

/-- The inverse of an equivariant pointed isometry is an equivariant pointed isometry. -/
theorem IsEquivIsometry.symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)} {F : X ≃ᵢ Y}
    (hF : IsEquivIsometry p G q H F) : IsEquivIsometry q H p G F.symm := by
  refine ⟨F.symm_apply_eq.2 hF.1.symm, ?_⟩; rw [hF.2]; ext g
  simp only [Subgroup.mem_map, ContinuousMulEquiv.toMulEquiv_eq_coe]
  refine ⟨fun hg ↦ ⟨F.conjMulEquiv g, ⟨g, hg, rfl⟩, ?_⟩, ?_⟩
  · change F.conjMulEquiv.symm (F.conjMulEquiv g) = g; exact F.conjMulEquiv.symm_apply_apply g
  · rintro ⟨_, ⟨g', hg', rfl⟩, hEq⟩
    change F.conjMulEquiv.symm (F.conjMulEquiv g') = g at hEq
    rw [F.conjMulEquiv.symm_apply_apply] at hEq; rwa [← hEq]

/-- Composition of equivariant pointed isometries is an equivariant pointed isometry. -/
theorem IsEquivIsometry.trans {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)}
    {r : Z} {K : Subgroup (Z ≃ᵢ Z)} {F₁ : X ≃ᵢ Y} {F₂ : Y ≃ᵢ Z}
    (h₁ : IsEquivIsometry p G q H F₁) (h₂ : IsEquivIsometry q H r K F₂) :
    IsEquivIsometry p G r K (F₁.trans F₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩; rw [h₂.2, h₁.2]; ext k
  simp only [Subgroup.mem_map, ContinuousMulEquiv.toMulEquiv_eq_coe,
    IsometryEquiv.conjMulEquiv_trans]
  exact ⟨fun ⟨_, ⟨g, hg, hEq1⟩, hEq2⟩ ↦ ⟨g, hg, by rw [← hEq2, ← hEq1]; rfl⟩,
    fun ⟨g, hg, hEq⟩ ↦ ⟨F₁.conjMulEquiv g, ⟨g, hg, rfl⟩, hEq⟩⟩

/-- Existence of an equivariant pointed isometry between `(X, p, G)` and `(Y, q, H)`. -/
def EquivIsometric {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p : X)
    (G : Subgroup (X ≃ᵢ X)) (q : Y) (H : Subgroup (Y ≃ᵢ Y)) : Prop :=
  ∃ F : X ≃ᵢ Y, IsEquivIsometry p G q H F

theorem equivIsometric_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p : X)
    (G : Subgroup (X ≃ᵢ X)) (q : Y) (H : Subgroup (Y ≃ᵢ Y)) :
    EquivIsometric p G q H = ∃ F : X ≃ᵢ Y, IsEquivIsometry p G q H F := rfl

theorem equivIsometric_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)} :
    EquivIsometric p G q H ↔ ∃ F : X ≃ᵢ Y, IsEquivIsometry p G q H F := Iff.rfl

/-- Reflexivity of `GromovHausdorff.EquivIsometric`. -/
theorem EquivIsometric.refl {X : Type*} [PseudoMetricSpace X] (p : X) (G : Subgroup (X ≃ᵢ X)) :
    EquivIsometric p G p G := ⟨IsometryEquiv.refl X, IsEquivIsometry.refl p G⟩

/-- Symmetry of `GromovHausdorff.EquivIsometric`. -/
theorem EquivIsometric.symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)}
    (h : EquivIsometric p G q H) : EquivIsometric q H p G := let ⟨F, hF⟩ := h; ⟨F.symm, hF.symm⟩

/-- Transitivity of `GromovHausdorff.EquivIsometric`. -/
theorem EquivIsometric.trans {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)}
    {r : Z} {K : Subgroup (Z ≃ᵢ Z)} (h₁ : EquivIsometric p G q H)
    (h₂ : EquivIsometric q H r K) : EquivIsometric p G r K :=
  let ⟨F₁, hF₁⟩ := h₁; let ⟨F₂, hF₂⟩ := h₂; ⟨F₁.trans F₂, hF₁.trans hF₂⟩

/-- Existence of an equivariant pointed $(R, \varepsilon)$-GH approximation from `(X, p, G)` to
`(Y, q, H)`, with controlled basepoint displacement for `ψ` guarding totalization of `f`. -/
def IsEquivPointedGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R ε : ℝ) (p : X) (G : Subgroup (X ≃ᵢ X)) (q : Y) (H : Subgroup (Y ≃ᵢ Y)) : Prop :=
  ∃ (f : X → Y) (φ : (X ≃ᵢ X) → (Y ≃ᵢ Y)) (ψ : (Y ≃ᵢ Y) → (X ≃ᵢ X)),
    IsPointedGHApprox R ε p q f ∧
    (∀ g ∈ G, dist p (g p) ≤ R → φ g ∈ H ∧ ∀ x ∈ closedBall p R, dist (f (g x)) (φ g (f x)) < ε) ∧
    (∀ h ∈ H, dist q (h q) ≤ R → ψ h ∈ G ∧ dist p (ψ h p) ≤ dist q (h q) + ε ∧
      ∀ x ∈ closedBall p R, dist (f (ψ h x)) (h (f x)) < ε)

theorem isEquivPointedGHApprox_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R ε : ℝ) (p : X) (G : Subgroup (X ≃ᵢ X)) (q : Y) (H : Subgroup (Y ≃ᵢ Y)) :
    IsEquivPointedGHApprox R ε p G q H =
      ∃ (f : X → Y) (φ : (X ≃ᵢ X) → (Y ≃ᵢ Y)) (ψ : (Y ≃ᵢ Y) → (X ≃ᵢ X)),
        IsPointedGHApprox R ε p q f ∧
        (∀ g ∈ G, dist p (g p) ≤ R →
          φ g ∈ H ∧ ∀ x ∈ closedBall p R, dist (f (g x)) (φ g (f x)) < ε) ∧
        (∀ h ∈ H, dist q (h q) ≤ R → ψ h ∈ G ∧ dist p (ψ h p) ≤ dist q (h q) + ε ∧
          ∀ x ∈ closedBall p R, dist (f (ψ h x)) (h (f x)) < ε) := rfl

theorem isEquivPointedGHApprox_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R ε : ℝ} {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)} :
    IsEquivPointedGHApprox R ε p G q H ↔
      ∃ (f : X → Y) (φ : (X ≃ᵢ X) → (Y ≃ᵢ Y)) (ψ : (Y ≃ᵢ Y) → (X ≃ᵢ X)),
        IsPointedGHApprox R ε p q f ∧
        (∀ g ∈ G, dist p (g p) ≤ R →
          φ g ∈ H ∧ ∀ x ∈ closedBall p R, dist (f (g x)) (φ g (f x)) < ε) ∧
        (∀ h ∈ H, dist q (h q) ≤ R → ψ h ∈ G ∧ dist p (ψ h p) ≤ dist q (h q) + ε ∧
          ∀ x ∈ closedBall p R, dist (f (ψ h x)) (h (f x)) < ε) := Iff.rfl

/-- Shrinking `R` and doubling `ε` preserves `GromovHausdorff.IsEquivPointedGHApprox`. -/
theorem IsEquivPointedGHApprox.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R R' ε ε' : ℝ} {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)}
    (h : IsEquivPointedGHApprox R' ε' p G q H) (hε' : 0 < ε') (hR : R ≤ R')
    (hε : 2 * ε' ≤ ε) : IsEquivPointedGHApprox R ε p G q H := by
  obtain ⟨f, φ, ψ, hf, hφ, hψ⟩ := h; rw [isPointedGHApprox_iff] at hf
  have hlt : ε' < ε := by linarith
  refine ⟨f, φ, ψ, isPointedGHApprox_iff.2 ⟨hf.1, fun x hx x' hx' ↦
      (hf.2.1 x (closedBall_subset_closedBall hR hx) x' (closedBall_subset_closedBall hR hx')).trans
        hlt, fun y hy ↦ ?_⟩, fun g hg hgp ↦ ?_, fun k hk hkq ↦ ?_⟩
  · have hy_le := mem_closedBall.1 hy
    obtain ⟨x, hx, hxy⟩ := hf.2.2 y (mem_closedBall.2 (by linarith))
    have hdist := abs_lt.1 (hf.2.1 x hx p
      (mem_closedBall_self (by linarith [dist_nonneg (x := y) (y := q)])))
    rw [hf.1] at hdist; have htri := dist_triangle (f x) y q
    exact ⟨x, mem_closedBall.2 (by linarith), hxy.trans hlt⟩
  · obtain ⟨hφg, hφ_act⟩ := hφ g hg (hgp.trans hR)
    exact ⟨hφg, fun x hx ↦ (hφ_act x (closedBall_subset_closedBall hR hx)).trans hlt⟩
  · obtain ⟨hψk, hψ_disp, hψ_act⟩ := hψ k hk (hkq.trans hR)
    exact ⟨hψk, hψ_disp.trans (by linarith),
      fun x hx ↦ (hψ_act x (closedBall_subset_closedBall hR hx)).trans hlt⟩

/-- Equivariant pointed GH approximations transfer across an equivariant pointed isometry. -/
theorem IsEquivPointedGHApprox.congr_right {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {R ε : ℝ} {p : X} {G : Subgroup (X ≃ᵢ X)}
    {q : Y} {H : Subgroup (Y ≃ᵢ Y)} {r : Z} {K : Subgroup (Z ≃ᵢ Z)} {F : Y ≃ᵢ Z}
    (h : IsEquivPointedGHApprox R ε p G q H) (hF : IsEquivIsometry q H r K F) :
    IsEquivPointedGHApprox R ε p G r K := by
  obtain ⟨f, φ, ψ, hf, hφ, hψ⟩ := h; rw [isPointedGHApprox_iff] at hf
  refine ⟨F ∘ f, fun g ↦ F.conjMulEquiv (φ g), fun k ↦ ψ (F.conjMulEquiv.symm k),
    isPointedGHApprox_iff.2 ⟨by simp [hf.1, hF.1],
      fun x hx x' hx' ↦ by simpa [F.dist_eq] using hf.2.1 x hx x' hx',
      fun z hz ↦ ?_⟩, fun g hg hgp ↦ ?_, fun k hk hkr ↦ ?_⟩
  · obtain ⟨x, hx, hxz⟩ := hf.2.2 (F.symm z)
      (by rw [mem_closedBall, ← F.dist_eq, F.apply_symm_apply, hF.1]; exact mem_closedBall.1 hz)
    exact ⟨x, hx, by simpa [← F.dist_eq (f x), F.apply_symm_apply] using hxz⟩
  · obtain ⟨hφg, hφ_act⟩ := hφ g hg hgp
    exact ⟨by rw [hF.2]; exact Subgroup.mem_map.2 ⟨φ g, hφg, rfl⟩,
      fun x hx ↦ by simpa [Function.comp_apply, F.dist_eq] using hφ_act x hx⟩
  · have hk_mem : F.conjMulEquiv.symm k ∈ H := by
      rw [hF.2] at hk; obtain ⟨h₀, hh₀, rfl⟩ := Subgroup.mem_map.1 hk
      change F.conjMulEquiv.symm (F.conjMulEquiv h₀) ∈ H; rwa [F.conjMulEquiv.symm_apply_apply h₀]
    have hdisp_eq : dist q ((F.conjMulEquiv.symm k) q) = dist r (k r) := by
      rw [← F.dist_eq, hF.1]; simp [IsometryEquiv.conjMulEquiv_symm, hF.1]
    obtain ⟨hψk, hψ_disp, hψ_act⟩ := hψ (F.conjMulEquiv.symm k) hk_mem (by rwa [hdisp_eq])
    exact ⟨hψk, by rwa [← hdisp_eq], fun x hx ↦ by
      simpa [Function.comp_apply, ← F.dist_eq, IsometryEquiv.conjMulEquiv_symm] using hψ_act x hx⟩

/-- Every equivariant pointed isometry yields an equivariant pointed $(R, \varepsilon)$-GH
approximation for all $R \in \mathbb{R}$ and $\varepsilon > 0$. -/
theorem IsEquivIsometry.isEquivPointedGHApprox {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {p : X} {G : Subgroup (X ≃ᵢ X)} {q : Y} {H : Subgroup (Y ≃ᵢ Y)}
    {F : X ≃ᵢ Y} (hF : IsEquivIsometry p G q H F) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsEquivPointedGHApprox R ε p G q H := by
  refine ⟨F, F.conjMulEquiv, F.conjMulEquiv.symm, by simpa [hF.1] using F.isPointedGHApprox R hε p,
    fun g hg _ ↦ ⟨by rw [hF.2]; exact Subgroup.mem_map.2 ⟨g, hg, rfl⟩,
      fun _ _ ↦ by simpa using hε⟩, fun h hh _ ↦ ?_⟩
  have hh_mem : F.conjMulEquiv.symm h ∈ G := by
    rw [hF.2] at hh; obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hh
    change F.conjMulEquiv.symm (F.conjMulEquiv g) ∈ G; rwa [F.conjMulEquiv.symm_apply_apply g]
  have hdisp : dist p ((F.conjMulEquiv.symm h) p) = dist q (h q) := by
    rw [← F.dist_eq, hF.1]; simp [IsometryEquiv.conjMulEquiv_symm, hF.1]
  exact ⟨hh_mem, by linarith, fun _ _ ↦ by simpa [IsometryEquiv.conjMulEquiv_symm] using hε⟩

/-- Equivariant pointed Gromov–Hausdorff convergence of `(X n, p n, G n)` to `(Y, q, H)`. -/
def TendstoEquivPointedGH (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n)
    (G : ∀ n, Subgroup (X n ≃ᵢ X n)) {Y : Type v} [PseudoMetricSpace Y] (q : Y)
    (H : Subgroup (Y ≃ᵢ Y)) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, IsEquivPointedGHApprox R ε (p n) (G n) q H

theorem tendstoEquivPointedGH_def (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n)
    (G : ∀ n, Subgroup (X n ≃ᵢ X n)) {Y : Type v} [PseudoMetricSpace Y] (q : Y)
    (H : Subgroup (Y ≃ᵢ Y)) : TendstoEquivPointedGH X p G q H =
      ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, IsEquivPointedGHApprox R ε (p n) (G n) q H := rfl

section SeqAPI
variable {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n}
  {G : ∀ n, Subgroup (X n ≃ᵢ X n)} {Y : Type v} [PseudoMetricSpace Y] {q : Y}
  {H : Subgroup (Y ≃ᵢ Y)}

theorem tendstoEquivPointedGH_iff : TendstoEquivPointedGH X p G q H ↔
    ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, IsEquivPointedGHApprox R ε (p n) (G n) q H := Iff.rfl

/-- Equivariant pointed GH convergence implies ordinary pointed GH convergence. -/
theorem TendstoEquivPointedGH.tendstoPointedGH (h : TendstoEquivPointedGH X p G q H) :
    TendstoPointedGH X p q :=
  tendstoPointedGH_iff.2 fun R hR ε hε ↦ (h R hR ε hε).mono fun _ ⟨f, _, _, hf, _, _⟩ ↦ ⟨f, hf⟩

/-- Equivariant pointed GH convergence is preserved along any index map tending to `atTop`. -/
theorem TendstoEquivPointedGH.comp_tendsto (h : TendstoEquivPointedGH X p G q H)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoEquivPointedGH (fun k ↦ X (φ k)) (fun k ↦ p (φ k)) (fun k ↦ G (φ k)) q H :=
  fun R hR ε hε ↦ hφ.eventually (h R hR ε hε)

/-- Equivariant pointed GH convergence transfers across an equivariant pointed isometry. -/
theorem TendstoEquivPointedGH.congr_right {Z : Type w} [PseudoMetricSpace Z] {r : Z}
    {K : Subgroup (Z ≃ᵢ Z)} (h : TendstoEquivPointedGH X p G q H)
    (heq : EquivIsometric q H r K) : TendstoEquivPointedGH X p G r K := by
  obtain ⟨F, hF⟩ := heq; exact fun R hR ε hε ↦ (h R hR ε hε).mono fun _ hn ↦ hn.congr_right hF

/-- A sequence eventually equivariantly isometric to `(Y, q, H)` converges to `(Y, q, H)`. -/
theorem TendstoEquivPointedGH.of_equivIsometric
    (h : ∀ᶠ n in atTop, EquivIsometric (p n) (G n) q H) :
    TendstoEquivPointedGH X p G q H :=
  fun R _ _ hε ↦ h.mono fun _ ⟨_, hF⟩ ↦ hF.isEquivPointedGHApprox R hε
end SeqAPI

/-- Any constant sequence `(Y, q, H)` converges to itself in the equivariant pointed GH sense. -/
theorem tendstoEquivPointedGH_const {Y : Type v} [PseudoMetricSpace Y] (q : Y)
    (H : Subgroup (Y ≃ᵢ Y)) :
    TendstoEquivPointedGH (fun _ ↦ Y) (fun _ ↦ q) (fun _ ↦ H) q H :=
  TendstoEquivPointedGH.of_equivIsometric (Eventually.of_forall fun _ ↦ EquivIsometric.refl q H)
end GromovHausdorff
end EquivariantPointedGH

/-! ### Equivalence Between Equivariant Pointed GH Convergence and Ultralimits -/

section EquivalenceWithUltralimits

private lemma properSpace_of_isometryEquiv {Z Y : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace Y] [ProperSpace Y] (F : Z ≃ᵢ Y) : ProperSpace Z where
  isCompact_closedBall x r := by
    have hpre : closedBall x r = F ⁻¹' closedBall (F x) r := by ext z; simp [mem_closedBall]
    rw [hpre]; exact F.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (F x) r)

private lemma conj_ultralimitIsom_eq_of_tendsto {ω : Ultrafilter ℕ} {X : ℕ → Type u}
    [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n} {Y : Type v} [MetricSpace Y]
    {fn : ∀ n, X n → Y} {F : Metric.PointedUltralimit ω X p ≃ᵢ Y}
    (hF : ∀ (y : ∀ n, X n) (hy : Metric.IsAdmissiblePointSeq ω p y),
      Tendsto (fun n ↦ fn n (y n)) (ω : Filter ℕ) (𝓝 (F (Metric.PointedUltralimit.mk y hy))))
    {g : ∀ n, X n ≃ᵢ X n} (hg : Metric.IsAdmissibleIsomSeq ω p g)
    {hn : ℕ → Y ≃ᵢ Y} {h_lim : Y ≃ᵢ Y} (hh_lim : Tendsto hn (ω : Filter ℕ) (𝓝 h_lim))
    (hact : ∀ (y : ∀ n, X n), Metric.IsAdmissiblePointSeq ω p y →
      Tendsto (fun n ↦ dist (fn n (g n (y n))) (hn n (fn n (y n)))) (ω : Filter ℕ) (𝓝 0)) :
    F.conjMulEquiv (Metric.ultralimitIsom ω hg) = h_lim := by
  ext w; obtain ⟨x, rfl⟩ := F.surjective w
  obtain ⟨y, hy, rfl⟩ := Metric.PointedUltralimit.exists_rep x
  have hconj : (F.conjMulEquiv (Metric.ultralimitIsom ω hg))
      (F (Metric.PointedUltralimit.mk y hy)) =
      F ((Metric.ultralimitIsom ω hg) (Metric.PointedUltralimit.mk y hy)) := by
    change F ((Metric.ultralimitIsom ω hg) (F.symm (F _))) = _; rw [F.symm_apply_apply]
  rw [hconj, Metric.ultralimitIsom_mk]
  have h1 := hF (fun n ↦ g n (y n)) (hg.apply hy)
  have h2 := continuous_eval.continuousAt.tendsto.comp (hh_lim.prodMk_nhds (hF y hy))
  exact dist_eq_zero.1 (tendsto_nhds_unique (h1.dist h2) (hact y hy))

namespace GromovHausdorff

private lemma exists_isometryEquiv_ultralimit_of_seq {ω : Ultrafilter ℕ} {X : ℕ → Type u}
    [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n} {Y : Type v} [MetricSpace Y] [ProperSpace Y]
    {q : Y} {Rn εn : ℕ → ℝ} {fn : ∀ n, X n → Y}
    (hRn_top : ∀ R : ℝ, ∀ᶠ n in (ω : Filter ℕ), R ≤ Rn n)
    (hεn_zero : Tendsto εn (ω : Filter ℕ) (𝓝 0)) (hεn_le_one : ∀ n, εn n ≤ 1)
    (hfn : ∀ᶠ n in (ω : Filter ℕ), IsPointedGHApprox (Rn n) (εn n) (p n) q (fn n)) :
    ∃ F : Metric.PointedUltralimit ω X p ≃ᵢ Y, F (Metric.PointedUltralimit.basepoint ω p) = q ∧
      ∀ (y : ∀ n, X n) (hy : Metric.IsAdmissiblePointSeq ω p y),
        Tendsto (fun n ↦ fn n (y n)) (ω : Filter ℕ)
          (𝓝 (F (Metric.PointedUltralimit.mk y hy))) := by
  classical
  have : Nonempty Y := ⟨q⟩
  have hlim_adm : ∀ {y : ∀ n, X n}, Metric.IsAdmissiblePointSeq ω p y →
      Tendsto (fun n ↦ fn n (y n)) (ω : Filter ℕ)
        (𝓝 (Filter.limUnder (ω : Filter ℕ) (fun n ↦ fn n (y n)))) := fun {y} ⟨M, hM⟩ ↦ by
    have hmem : closedBall q (max M 0 + 1) ∈ ω.map (fun n ↦ fn n (y n)) := Filter.mem_map.2 (by
      filter_upwards [hM, hRn_top (max M 0), hfn] with n hMn hRn hs
      have hfp := isPointedGHApprox_iff.1 hs
      have hd := abs_lt.1 (hfp.2.1 (y n)
        (mem_closedBall.2 (by rw [dist_comm]; linarith [le_max_left M 0]))
        (p n) (mem_closedBall_self (by linarith [le_max_right M 0])))
      rw [hfp.1, dist_comm (y n) (p n)] at hd
      exact mem_closedBall.2 (by linarith [le_max_left M 0, hεn_le_one n]))
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall q (max M 0 + 1)).ultrafilter_le_nhds' _ hmem
    have hLt : Tendsto (fun n ↦ fn n (y n)) (ω : Filter ℕ) (𝓝 L) := hL; rwa [hLt.limUnder_eq]
  have hdist_lim : ∀ {y z : ∀ n, X n}, Metric.IsAdmissiblePointSeq ω p y →
      Metric.IsAdmissiblePointSeq ω p z →
      dist (Filter.limUnder (ω : Filter ℕ) (fun n ↦ fn n (y n)))
        (Filter.limUnder (ω : Filter ℕ) (fun n ↦ fn n (z n))) = Metric.ultralimitDist ω y z := by
    intro y z ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
    have hdiff : Tendsto (fun n ↦ dist (fn n (y n)) (fn n (z n)) - dist (y n) (z n))
        (ω : Filter ℕ) (𝓝 0) := Metric.tendsto_nhds.2 fun δ hδ ↦ by
      filter_upwards [hM₁, hM₂, hRn_top (max M₁ M₂), hfn,
        hεn_zero.eventually (gt_mem_nhds hδ)] with n h₁ h₂ hRn hs hε
      rw [Real.dist_eq, sub_zero]
      exact ((isPointedGHApprox_iff.1 hs).2.1 (y n)
        (mem_closedBall.2 (by rw [dist_comm]; linarith [le_max_left M₁ M₂]))
        (z n) (mem_closedBall.2 (by rw [dist_comm]; linarith [le_max_right M₁ M₂]))).trans hε
    have hy' : Metric.IsAdmissiblePointSeq ω p y := ⟨M₁, hM₁⟩
    have hz' : Metric.IsAdmissiblePointSeq ω p z := ⟨M₂, hM₂⟩
    exact sub_eq_zero.1 (tendsto_nhds_unique
      (((hlim_adm hy').dist (hlim_adm hz')).sub (hy'.tendsto_ultralimitDist hz')) hdiff)
  let F_fun : Metric.PointedUltralimit ω X p → Y :=
    Quotient.lift (s := Metric.pointedUltralimitSetoid ω X p)
      (fun y ↦ Filter.limUnder (ω : Filter ℕ) (fun n ↦ fn n (y.1 n)))
      fun y z h ↦ dist_eq_zero.1 (by rw [hdist_lim y.2 z.2]; exact h)
  have hF_isom : Isometry F_fun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    obtain ⟨y, hy, rfl⟩ := Metric.PointedUltralimit.exists_rep x₁
    obtain ⟨z, hz, rfl⟩ := Metric.PointedUltralimit.exists_rep x₂; exact hdist_lim hy hz
  have hF_base : F_fun (Metric.PointedUltralimit.basepoint ω p) = q :=
    ((tendsto_const_nhds (x := q) (f := (ω : Filter ℕ))).congr'
      (hfn.mono fun _ hs ↦ (isPointedGHApprox_iff.1 hs).1.symm)).limUnder_eq
  have hF_surj : Function.Surjective F_fun := fun w ↦ by
    let B : ℝ := dist q w + 1
    let Q := fun n ↦ ∃ x ∈ closedBall (p n) (Rn n), dist (fn n x) w < εn n ∧ dist x (p n) < B + 2
    have hlift : ∀ᶠ n in (ω : Filter ℕ), Q n := by
      filter_upwards [hRn_top (B + 1), hfn] with n hRn hs
      exact hs.exists_lift_of_dist_le (hεn_le_one n) (by dsimp only [B]; linarith) hRn
    let y : ∀ n, X n := fun n ↦ if h : Q n then h.choose else p n
    have hy : Metric.IsAdmissiblePointSeq ω p y := ⟨B + 2, by
      filter_upwards [hlift] with n hn
      simp only [y, dite_eq_left hn]; rw [dist_comm]; exact hn.choose_spec.2.2.le⟩
    refine ⟨Metric.PointedUltralimit.mk y hy, (Metric.tendsto_nhds.2 fun δ hδ ↦ ?_).limUnder_eq⟩
    filter_upwards [hlift, hεn_zero.eventually (gt_mem_nhds hδ)] with n hn hε
    simp only [y, dite_eq_left hn]; exact hn.choose_spec.2.1.trans hε
  exact ⟨{ toEquiv := Equiv.ofBijective F_fun ⟨hF_isom.injective, hF_surj⟩
           isometry_toFun := hF_isom }, hF_base, fun _ hy ↦ hlim_adm hy⟩

/-- **Part (i) of the equivariant pointed GH–ultralimit equivalence**: if `(X n, p n, G n)`
converges equivariantly to a proper `(Y, q)` with closed `H`, then for every free `ω`, the
ultralimit `(X_ω, p_ω, G_ω)` is equivariantly isometric to `(Y, q, H)`. -/
theorem TendstoEquivPointedGH.equivIsometric_ultralimit {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n}
    {G : ∀ n, Subgroup (X n ≃ᵢ X n)} {Y : Type v} [MetricSpace Y] [ProperSpace Y] {q : Y}
    {H : Subgroup (Y ≃ᵢ Y)} (hH : IsClosed (H : Set (Y ≃ᵢ Y)))
    (hconv : TendstoEquivPointedGH X p G q H) :
    EquivIsometric (Metric.PointedUltralimit.basepoint ω p)
      (Metric.ultralimitGroup ω p G) q H := by
  classical
  let P : ℕ → ℕ → Prop := fun m n ↦
    m ≤ n ∧ IsEquivPointedGHApprox (m + 1 : ℝ) (1 / (m + 1 : ℝ)) (p n) (G n) q H
  let mSeq : ℕ → ℕ := maxFilterIdx P
  have hmSeq_spec : ∀ M : ℕ, ∀ᶠ n in atTop, M ≤ mSeq n ∧ P (mSeq n) n := fun M ↦ by
    filter_upwards [(eventually_ge_atTop M).and
      (hconv (M + 1 : ℝ) (by positivity) (1 / (M + 1 : ℝ)) (by positivity))] with n hn
    exact maxFilterIdx_spec hn.1 hn
  let Rn : ℕ → ℝ := fun n ↦ (mSeq n + 1 : ℝ); let εn : ℕ → ℝ := fun n ↦ 1 / (mSeq n + 1 : ℝ)
  have hRn_top : ∀ R : ℝ, ∀ᶠ n in (ω : Filter ℕ), R ≤ Rn n := fun R ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt R; refine hω.le_atTop ((hmSeq_spec M).mono fun n hn ↦ ?_)
    have hle : (M : ℝ) ≤ mSeq n := Nat.cast_le.2 hn.1; dsimp only [Rn]; linarith
  have hεn_zero : Tendsto εn (ω : Filter ℕ) (𝓝 0) := Metric.tendsto_nhds.2 fun δ hδ ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ); refine hω.le_atTop ((hmSeq_spec M).mono fun n hn ↦ ?_)
    have hle : (M : ℝ) ≤ mSeq n := Nat.cast_le.2 hn.1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp only [εn]; positivity)]
    dsimp only [εn]; rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < M * δ := (div_lt_iff₀ hδ).1 hM; nlinarith
  have hεn_le_one : ∀ n : ℕ, εn n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (mSeq n)]) (by positivity)
  let App := fun n ↦ IsEquivPointedGHApprox (Rn n) (εn n) (p n) (G n) q H
  have happrox_n : ∀ᶠ n in (ω : Filter ℕ), App n :=
    hω.le_atTop ((hmSeq_spec 0).mono fun _ h ↦ h.2.2)
  let fn : ∀ n, X n → Y := fun n ↦ if h : App n then h.choose else fun _ ↦ q
  let φn : ∀ n, (X n ≃ᵢ X n) → (Y ≃ᵢ Y) := fun n ↦
    if h : App n then h.choose_spec.choose else fun _ ↦ 1
  let ψn : ∀ n, (Y ≃ᵢ Y) → (X n ≃ᵢ X n) := fun n ↦
    if h : App n then h.choose_spec.choose_spec.choose else fun _ ↦ 1
  have hspec_n : ∀ᶠ n in (ω : Filter ℕ), IsPointedGHApprox (Rn n) (εn n) (p n) q (fn n) ∧
      (∀ g ∈ G n, dist (p n) (g (p n)) ≤ Rn n → φn n g ∈ H ∧
        ∀ x ∈ closedBall (p n) (Rn n), dist (fn n (g x)) (φn n g (fn n x)) < εn n) ∧
      (∀ h ∈ H, dist q (h q) ≤ Rn n → ψn n h ∈ G n ∧
        dist (p n) (ψn n h (p n)) ≤ dist q (h q) + εn n ∧
        ∀ x ∈ closedBall (p n) (Rn n), dist (fn n (ψn n h x)) (h (fn n x)) < εn n) := by
    filter_upwards [happrox_n] with n hn
    simpa only [fn, φn, ψn, dite_eq_left hn] using hn.choose_spec.choose_spec.choose_spec
  obtain ⟨F, hF_base, hF_tendsto⟩ := exists_isometryEquiv_ultralimit_of_seq hRn_top hεn_zero
    hεn_le_one (hspec_n.mono fun _ hs ↦ hs.1)
  refine ⟨F, hF_base, le_antisymm ?_ ?_⟩
  · intro h hhH; let g : ∀ n, X n ≃ᵢ X n := fun n ↦ ψn n h
    have hg_adm : Metric.IsAdmissibleIsomSeq ω p g := ⟨dist q (h q) + 1, by
      filter_upwards [hRn_top (dist q (h q)), hspec_n] with n hRn hs
      exact (hs.2.2 h hhH hRn).2.1.trans (by linarith [hεn_le_one n])⟩
    have hgG : ∀ᶠ n in (ω : Filter ℕ), g n ∈ G n := by
      filter_upwards [hRn_top (dist q (h q)), hspec_n] with n hRn hs using (hs.2.2 h hhH hRn).1
    refine Subgroup.mem_map.2 ⟨Metric.ultralimitIsom ω hg_adm,
      Metric.ultralimitIsom_mem_ultralimitGroup hg_adm hgG, ?_⟩
    refine conj_ultralimitIsom_eq_of_tendsto hF_tendsto hg_adm tendsto_const_nhds fun y ⟨M, hM⟩ ↦
      Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    filter_upwards [hM, hRn_top (max M (dist q (h q))), hspec_n,
      hεn_zero.eventually (gt_mem_nhds hδ)] with n hMn hRn hs hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact ((hs.2.2 h hhH ((le_max_right M (dist q (h q))).trans hRn)).2.2 (y n)
      (mem_closedBall.2 (by rw [dist_comm]; linarith [le_max_left M (dist q (h q))]))).trans hε
  · rintro _ ⟨_, ⟨g, hg, hgG, rfl⟩, rfl⟩; obtain ⟨M, hM⟩ := hg
    let hn : ℕ → Y ≃ᵢ Y := fun n ↦ φn n (g n)
    let S : Set (Y ≃ᵢ Y) := {k : Y ≃ᵢ Y | dist q (k q) ≤ max M 0 + 2} ∩ (H : Set (Y ≃ᵢ Y))
    have hS_mem : S ∈ ω.map hn := Filter.mem_map.2 (by
      filter_upwards [hgG, hM, hRn_top (max M 0), hspec_n] with n hgn hMn hRn hs
      have hfp := isPointedGHApprox_iff.1 hs.1
      have hgp : dist (p n) (g n (p n)) ≤ Rn n := (hMn.trans (le_max_left M 0)).trans hRn
      obtain ⟨hφH, hφ_act⟩ := hs.2.1 (g n) hgn hgp
      have hp_in : p n ∈ closedBall (p n) (Rn n) :=
        mem_closedBall_self (by linarith [le_max_right M 0])
      have hdist_f := abs_lt.1 (hfp.2.1 (p n) hp_in (g n (p n))
        (mem_closedBall.2 (by rw [dist_comm]; exact hgp)))
      have hact_p := hφ_act (p n) hp_in; rw [hfp.1] at hdist_f hact_p
      refine ⟨?_, hφH⟩; change dist q (hn n q) ≤ max M 0 + 2
      linarith [dist_triangle q (fn n (g n (p n))) (hn n q), le_max_left M 0, hεn_le_one n])
    obtain ⟨h_inf, ⟨_, hh_inf_H⟩, hh_lim⟩ :=
      ((IsometryEquiv.isCompact_closedBallStab q (max M 0 + 2)).inter_right
        hH).ultrafilter_le_nhds' (ω.map hn) hS_mem
    have hEq := conj_ultralimitIsom_eq_of_tendsto hF_tendsto ⟨M, hM⟩ hh_lim fun y ⟨My, hMy⟩ ↦
      Metric.tendsto_nhds.2 fun δ hδ ↦ by
        filter_upwards [hgG, hM, hMy, hRn_top (max M My), hspec_n,
          hεn_zero.eventually (gt_mem_nhds hδ)] with n hgn hMn hMyn hRn hs hε
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
        exact ((hs.2.1 (g n) hgn ((hMn.trans (le_max_left M My)).trans hRn)).2 (y n)
          (mem_closedBall.2 (by
            rw [dist_comm]; exact (hMyn.trans (le_max_right M My)).trans hRn))).trans hε
    change h_inf ∈ H at hh_inf_H
    change F.conjMulEquiv (Metric.ultralimitIsom ω ⟨M, hM⟩) ∈ H; rwa [hEq]

end GromovHausdorff

namespace Metric

private lemma eventually_closedBall_net_ultralimit {ω : Ultrafilter ℕ} {X : ℕ → Type u}
    [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n} {S : Finset (PointedUltralimit ω X p)}
    {rep : PointedUltralimit ω X p → ∀ n, X n}
    (hrep_adm : ∀ z, IsAdmissiblePointSeq ω p (rep z))
    (hrep_mk : ∀ z, PointedUltralimit.mk (rep z) (hrep_adm z) = z) {C δ : ℝ}
    (hS_cov : closedBall (PointedUltralimit.basepoint ω p) C ⊆ ⋃ z ∈ S, ball z δ) :
    ∀ᶠ n in (ω : Filter ℕ), ∀ x ∈ closedBall (p n) C, ∃ z ∈ S, dist x (rep z n) < δ := by
  classical
  by_contra hnot
  let Bad := fun n ↦ ∃ x ∈ closedBall (p n) C, ∀ z ∈ S, δ ≤ dist x (rep z n)
  have hcompl : ∀ᶠ n in (ω : Filter ℕ), Bad n := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hnot] with n hn
    change ¬ ∀ x ∈ closedBall (p n) C, ∃ z ∈ S, dist x (rep z n) < δ at hn
    push Not at hn; exact hn
  let xn : ∀ n, X n := fun n ↦ if h : Bad n then h.choose else p n
  have hxn_bdd : ∀ᶠ n in (ω : Filter ℕ), dist (p n) (xn n) ≤ C := by
    filter_upwards [hcompl] with n hn
    simp only [xn, dite_eq_left hn]; rw [dist_comm]; exact mem_closedBall.1 hn.choose_spec.1
  have hxn_adm : IsAdmissiblePointSeq ω p xn := ⟨C, hxn_bdd⟩
  have hx_mem : PointedUltralimit.mk xn hxn_adm ∈ closedBall (PointedUltralimit.basepoint ω p) C :=
    mem_closedBall.2
      (by rw [dist_comm]; exact PointedUltralimit.dist_basepoint_mk_le hxn_adm hxn_bdd)
  obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.1 (hS_cov hx_mem)
  have ht := PointedUltralimit.tendsto_dist_mk_mk hxn_adm (hrep_adm z); rw [hrep_mk z] at ht
  obtain ⟨n, hn, hlt_n⟩ := (hcompl.and (ht.eventually (gt_mem_nhds (mem_ball.1 hxz)))).exists
  simp only [xn, dite_eq_left hn] at hlt_n; exact (hn.choose_spec.2 z hzS).not_gt hlt_n

/-- If `ω` is free and `PointedUltralimit ω X p` is proper, then for every `R, ε > 0`,
`ω`-eventually `(X n, p n, G n)` admits an equivariant pointed `(R, ε)`-GH approximation to
`(PointedUltralimit ω X p, basepoint ω p, ultralimitGroup ω p G)`. -/
theorem eventually_isEquivPointedGHApprox_ultralimit {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n)
    [ProperSpace (PointedUltralimit ω X p)] (G : ∀ n, Subgroup (X n ≃ᵢ X n))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n in (ω : Filter ℕ), GromovHausdorff.IsEquivPointedGHApprox R ε (p n) (G n)
      (PointedUltralimit.basepoint ω p) (ultralimitGroup ω p G) := by
  classical
  let Z := PointedUltralimit ω X p; let p_ω : Z := PointedUltralimit.basepoint ω p
  let δ : ℝ := ε / 8; have hδ : 0 < δ := by positivity
  obtain ⟨S₀, hS₀_fin, hS₀_cov⟩ :=
    Metric.totallyBounded_iff.1 (isCompact_closedBall p_ω (2 * R + δ)).totallyBounded δ hδ
  let S : Finset Z := insert p_ω hS₀_fin.toFinset
  have hS_cov : closedBall p_ω (2 * R + δ) ⊆ ⋃ z ∈ S, ball z δ := fun x hx ↦
    let ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hS₀_cov hx)
    mem_iUnion₂.2 ⟨z, Finset.mem_insert_of_mem (hS₀_fin.mem_toFinset.2 hz), hxz⟩
  let rep : Z → (∀ n, X n) := fun z ↦ if z = p_ω then p else (PointedUltralimit.exists_rep z).choose
  have hrep_ex : ∀ z : Z, ∃ hy : IsAdmissiblePointSeq ω p (rep z),
      PointedUltralimit.mk (rep z) hy = z := fun z ↦ by
    by_cases hz : z = p_ω
    · subst hz; simp only [rep, ite_eq_left rfl]; exact ⟨isAdmissiblePointSeq_self ω p, rfl⟩
    · simp only [rep, ite_eq_right hz]
      obtain ⟨hy, hmk⟩ := (PointedUltralimit.exists_rep z).choose_spec; exact ⟨hy, hmk.symm⟩
  choose hrep_adm hrep_mk using hrep_ex
  have hrep_base : ∀ n, rep p_ω n = p n := fun _ ↦ by simp [rep]
  let K_G : Set (Z ≃ᵢ Z) :=
    {h : Z ≃ᵢ Z | dist p_ω (h p_ω) ≤ R} ∩ (ultralimitGroup ω p G : Set (Z ≃ᵢ Z))
  let U : (Z ≃ᵢ Z) → Set (Z ≃ᵢ Z) := fun h ↦ ⋂ z ∈ S, {h' : Z ≃ᵢ Z | dist (h' z) (h z) < δ}
  obtain ⟨T, hT_cov⟩ := ((IsometryEquiv.isCompact_closedBallStab p_ω R).inter_right
      (isClosed_ultralimitGroup hω p G)).elim_finite_subcover (fun h : K_G ↦ U h.1)
    (fun _ ↦ isOpen_biInter_finset fun _ _ ↦
      isOpen_lt ((continuous_id.eval continuous_const).dist continuous_const) continuous_const)
    (fun h hh ↦ mem_iUnion.2 ⟨⟨h, hh⟩, mem_iInter₂.2 fun _ _ ↦ by
      rw [Set.mem_ofPred_eq, dist_self]; exact hδ⟩)
  choose γ hγ hγG hγ_eq using fun h : K_G ↦ mem_ultralimitGroup_iff.1 h.2.2
  have hE1 : ∀ᶠ n in (ω : Filter ℕ), ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |dist (rep z₁ n) (rep z₂ n) - dist z₁ z₂| < δ :=
    (eventually_all_finset S).2 fun z₁ _ ↦ (eventually_all_finset S).2 fun z₂ _ ↦ by
      have ht := PointedUltralimit.tendsto_dist_mk_mk (hrep_adm z₁) (hrep_adm z₂)
      rw [hrep_mk z₁, hrep_mk z₂] at ht
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 ht δ hδ
  have hE2 : ∀ᶠ n in (ω : Filter ℕ), ∀ h ∈ T, γ h n ∈ G n :=
    (eventually_all_finset T).2 fun h _ ↦ hγG h
  have hE3 : ∀ᶠ n in (ω : Filter ℕ), ∀ h ∈ T, ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |dist (γ h n (rep z₁ n)) (rep z₂ n) - dist (h.1 z₁) z₂| < δ :=
    (eventually_all_finset T).2 fun h _ ↦
      (eventually_all_finset S).2 fun z₁ _ ↦ (eventually_all_finset S).2 fun z₂ _ ↦ by
        have ht := PointedUltralimit.tendsto_dist_mk_mk ((hγ h).apply (hrep_adm z₁)) (hrep_adm z₂)
        rw [← ultralimitIsom_mk ω (hγ h) (hrep_adm z₁), ← hγ_eq h, hrep_mk z₁, hrep_mk z₂] at ht
        simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 ht δ hδ
  have hE4 := eventually_closedBall_net_ultralimit hrep_adm hrep_mk hS_cov
  have hE5 : ∀ᶠ n in (ω : Filter ℕ), ∀ g ∈ G n, dist (p n) (g (p n)) ≤ R →
      ∃ h ∈ T, ∀ z ∈ S, dist (g (rep z n)) (γ h n (rep z n)) < δ := by
    by_contra hnot
    let BadG := fun n ↦ ∃ g ∈ G n, dist (p n) (g (p n)) ≤ R ∧
      ∀ h ∈ T, ∃ z ∈ S, δ ≤ dist (g (rep z n)) (γ h n (rep z n))
    have hcompl : ∀ᶠ n in (ω : Filter ℕ), BadG n := by
      filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hnot] with n hn
      change ¬ ∀ g ∈ G n, dist (p n) (g (p n)) ≤ R →
        ∃ h ∈ T, ∀ z ∈ S, dist (g (rep z n)) (γ h n (rep z n)) < δ at hn
      push Not at hn; exact hn
    let gn : ∀ n, X n ≃ᵢ X n := fun n ↦ if h : BadG n then h.choose else 1
    have hgn_bdd : ∀ᶠ n in (ω : Filter ℕ), dist (p n) (gn n (p n)) ≤ R := by
      filter_upwards [hcompl] with n hn; simp only [gn, dite_eq_left hn]; exact hn.choose_spec.2.1
    have hgn_adm : IsAdmissibleIsomSeq ω p gn := ⟨R, hgn_bdd⟩
    have hgn_G : ∀ᶠ n in (ω : Filter ℕ), gn n ∈ G n := by
      filter_upwards [hcompl] with n hn; simp only [gn, dite_eq_left hn]; exact hn.choose_spec.1
    have hg_KG : ultralimitIsom ω hgn_adm ∈ K_G := ⟨by
      change dist p_ω ((ultralimitIsom ω hgn_adm)
        (PointedUltralimit.mk p (isAdmissiblePointSeq_self ω p))) ≤ R
      rw [ultralimitIsom_mk]; exact PointedUltralimit.dist_basepoint_mk_le _ hgn_bdd,
      ultralimitIsom_mem_ultralimitGroup hgn_adm hgn_G⟩
    obtain ⟨h, hhT, hgh⟩ := mem_iUnion₂.1 (hT_cov hg_KG)
    have hall : ∀ᶠ n in (ω : Filter ℕ), ∀ z ∈ S, dist (gn n (rep z n)) (γ h n (rep z n)) < δ :=
      (eventually_all_finset S).2 fun z hzS ↦ by
        have ht := PointedUltralimit.tendsto_dist_mk_mk (hgn_adm.apply (hrep_adm z))
          ((hγ h).apply (hrep_adm z))
        rw [← ultralimitIsom_mk ω hgn_adm (hrep_adm z),
          ← ultralimitIsom_mk ω (hγ h) (hrep_adm z), ← hγ_eq h, hrep_mk z] at ht
        exact ht.eventually (gt_mem_nhds (mem_iInter₂.1 hgh z hzS))
    obtain ⟨n, hn, hall_n⟩ := (hcompl.and hall).exists
    obtain ⟨z, hzS, hge⟩ := hn.choose_spec.2.2 h hhT
    have hlt := hall_n z hzS; simp only [gn, dite_eq_left hn] at hlt; exact hge.not_gt hlt
  filter_upwards [hE1, hE2, hE3, hE4, hE5] with n h1 h2 h3 h4 h5
  let f : X n → Z := fun x ↦
    if x = p n then p_ω else if hx : ∃ z ∈ S, dist x (rep z n) < δ then hx.choose else p_ω
  have hf_base : f (p n) = p_ω := ite_eq_left rfl
  have hf_spec : ∀ x ∈ closedBall (p n) (2 * R + δ), f x ∈ S ∧ dist x (rep (f x) n) < δ := by
    intro x hx; by_cases hxp : x = p n
    · subst hxp; rw [hf_base, hrep_base n, dist_self]; exact ⟨Finset.mem_insert_self _ _, hδ⟩
    · have hex : ∃ z ∈ S, dist x (rep z n) < δ := h4 x hx
      have hfx : f x = hex.choose := (ite_eq_right hxp).trans (dite_eq_left hex)
      rw [hfx]; exact hex.choose_spec
  let φ : (X n ≃ᵢ X n) → (Z ≃ᵢ Z) := fun g ↦
    if hg : ∃ h ∈ T, ∀ z ∈ S, dist (g (rep z n)) (γ h n (rep z n)) < δ then hg.choose.1 else 1
  let ψ : (Z ≃ᵢ Z) → (X n ≃ᵢ X n) := fun h ↦
    if hh : ∃ h₀ ∈ T, h ∈ U h₀.1 then γ hh.choose n else 1
  refine ⟨f, φ, ψ, GromovHausdorff.isPointedGHApprox_iff.2 ⟨hf_base, fun x hx x' hx' ↦ ?_,
    fun y hy ↦ ?_⟩, fun g hg hgp ↦ ?_, fun h hh hhp ↦ ?_⟩
  · obtain ⟨hfxS, hfx_d⟩ := hf_spec x (closedBall_subset_closedBall (by linarith) hx)
    obtain ⟨hfx'S, hfx'_d⟩ := hf_spec x' (closedBall_subset_closedBall (by linarith) hx')
    have hE := abs_lt.1 (h1 (f x) hfxS (f x') hfx'S)
    have ht1 := dist_triangle4 x (rep (f x) n) (rep (f x') n) x'
    have ht2 := dist_triangle4 (rep (f x) n) x x' (rep (f x') n)
    rw [dist_comm (rep (f x') n) x'] at ht1; rw [dist_comm (rep (f x) n) x] at ht2
    exact abs_lt.2 ⟨by dsimp only [δ] at *; linarith, by dsimp only [δ] at *; linarith⟩
  · obtain ⟨z, hzS, hyz⟩ := mem_iUnion₂.1
      (hS_cov (closedBall_subset_closedBall (by dsimp only [δ]; linarith) hy))
    have hzp : dist (p n) (rep z n) < dist p_ω z + δ := by
      have hE := abs_lt.1 (h1 p_ω (Finset.mem_insert_self _ _) z hzS)
      rw [hrep_base n] at hE; linarith
    have htri_pz := dist_triangle p_ω y z; rw [dist_comm p_ω y] at htri_pz
    have hy_le := mem_closedBall.1 hy; have hyz' : dist y z < δ := mem_ball.1 hyz
    have hz_in_R : rep z n ∈ closedBall (p n) R := by
      rw [mem_closedBall, dist_comm]; dsimp only [δ] at *; linarith
    obtain ⟨hfzS, hfz_d⟩ := hf_spec (rep z n) (closedBall_subset_closedBall (by linarith) hz_in_R)
    have hE := abs_lt.1 (h1 z hzS (f (rep z n)) hfzS)
    have htri_fy := dist_triangle (f (rep z n)) z y
    rw [dist_comm (f (rep z n)) z, dist_comm z y] at htri_fy
    exact ⟨rep z n, hz_in_R, by dsimp only [δ] at *; linarith⟩
  · have hex := h5 g hg hgp; have hφg : φ g = hex.choose.1 := dite_eq_left hex
    obtain ⟨hhT, hh_dist⟩ := hex.choose_spec
    refine ⟨by rw [hφg]; exact hex.choose.2.2, fun x hx ↦ ?_⟩; rw [hφg]
    have hgx2 : g x ∈ closedBall (p n) (2 * R + δ) := mem_closedBall.2 (by
      have htri := dist_triangle (g x) (g (p n)) (p n)
      rw [g.dist_eq, dist_comm (g (p n)) (p n)] at htri; linarith [mem_closedBall.1 hx])
    obtain ⟨hfxS, hfx_d⟩ := hf_spec x (closedBall_subset_closedBall (by linarith) hx)
    obtain ⟨hfgxS, hfgx_d⟩ := hf_spec (g x) hgx2
    have hE := abs_lt.1 (h3 hex.choose hhT (f x) hfxS (f (g x)) hfgxS)
    have htri := dist_triangle4 (γ hex.choose n (rep (f x) n)) (g (rep (f x) n))
      (g x) (rep (f (g x)) n)
    rw [dist_comm (γ hex.choose n (rep (f x) n)) (g (rep (f x) n)),
      g.dist_eq, dist_comm (rep (f x) n) x] at htri
    have hclose := hh_dist (f x) hfxS; rw [dist_comm (f (g x)) (hex.choose.1 (f x))]
    dsimp only [δ] at *; linarith
  · have hex : ∃ h₀ ∈ T, h ∈ U h₀.1 :=
      let ⟨h₀, hh₀T, hhU⟩ := mem_iUnion₂.1 (hT_cov ⟨hhp, hh⟩); ⟨h₀, hh₀T, hhU⟩
    have hψh : ψ h = γ hex.choose n := dite_eq_left hex; obtain ⟨hh₀T, hhU⟩ := hex.choose_spec
    have hdisp_h₀ : dist (p n) (γ hex.choose n (p n)) < dist p_ω (hex.choose.1 p_ω) + δ := by
      have hE := abs_lt.1 (h3 hex.choose hh₀T p_ω (Finset.mem_insert_self _ _)
        p_ω (Finset.mem_insert_self _ _))
      rw [hrep_base n, dist_comm (γ hex.choose n (p n)) (p n),
        dist_comm (hex.choose.1 p_ω) p_ω] at hE; linarith
    have hh_base : dist (h p_ω) (hex.choose.1 p_ω) < δ :=
      mem_iInter₂.1 hhU p_ω (Finset.mem_insert_self _ _)
    have htri_base := dist_triangle p_ω (h p_ω) (hex.choose.1 p_ω)
    refine ⟨by rw [hψh]; exact h2 hex.choose hh₀T,
      by rw [hψh]; dsimp only [δ] at *; linarith, fun x hx ↦ ?_⟩; rw [hψh]
    have hψx2 : γ hex.choose n x ∈ closedBall (p n) (2 * R + δ) := mem_closedBall.2 (by
      have h0 : dist p_ω (hex.choose.1 p_ω) ≤ R := hex.choose.2.1
      have htri := dist_triangle (γ hex.choose n x) (γ hex.choose n (p n)) (p n)
      rw [(γ hex.choose n).dist_eq, dist_comm (γ hex.choose n (p n)) (p n)] at htri
      linarith [mem_closedBall.1 hx])
    obtain ⟨hfxS, hfx_d⟩ := hf_spec x (closedBall_subset_closedBall (by linarith) hx)
    obtain ⟨hfψxS, hfψx_d⟩ := hf_spec (γ hex.choose n x) hψx2
    have hE := abs_lt.1 (h3 hex.choose hh₀T (f x) hfxS (f (γ hex.choose n x)) hfψxS)
    have htri_g := dist_triangle (γ hex.choose n (rep (f x) n)) (γ hex.choose n x)
      (rep (f (γ hex.choose n x)) n)
    rw [(γ hex.choose n).dist_eq, dist_comm (rep (f x) n) x] at htri_g
    have hclose : dist (h (f x)) (hex.choose.1 (f x)) < δ := mem_iInter₂.1 hhU (f x) hfxS
    have htri_fin := dist_triangle (f (γ hex.choose n x)) (hex.choose.1 (f x)) (h (f x))
    rw [dist_comm (f (γ hex.choose n x)) (hex.choose.1 (f x)),
      dist_comm (hex.choose.1 (f x)) (h (f x))] at htri_fin
    dsimp only [δ] at *; linarith

/-- **Part (ii) of the equivariant pointed GH–ultralimit equivalence**: if `ω` is free and
`PointedUltralimit ω X p` is proper, there is a strictly increasing subsequence `φ : ℕ → ℕ` along
which `(X (φ k), p (φ k), G (φ k))` converges equivariantly to the ultralimit. -/
theorem exists_subseq_tendstoEquivPointedGH_ultralimit {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)] (p : ∀ n, X n)
    [ProperSpace (PointedUltralimit ω X p)] (G : ∀ n, Subgroup (X n ≃ᵢ X n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      GromovHausdorff.TendstoEquivPointedGH (fun k ↦ X (φ k)) (fun k ↦ p (φ k))
        (fun k ↦ G (φ k)) (PointedUltralimit.basepoint ω p) (ultralimitGroup ω p G) := by
  classical
  let E : ℕ → Set ℕ := fun k ↦
    {n : ℕ | GromovHausdorff.IsEquivPointedGHApprox (k + 1 : ℝ) (1 / (k + 1 : ℝ))
      (p n) (G n) (PointedUltralimit.basepoint ω p) (ultralimitGroup ω p G)}
  let B : ℕ → Set ℕ := fun k ↦ ⋂ j ∈ Finset.range (k + 1), E j
  have hB_mem : ∀ k : ℕ, ∀ᶠ n in (ω : Filter ℕ), n ∈ B k := fun k ↦
    (Filter.biInter_finset_mem (Finset.range (k + 1))).2 fun j _ ↦
      eventually_isEquivPointedGHApprox_ultralimit hω p G (by positivity) (by positivity)
  have hB_gt : ∀ k N : ℕ, ∃ n, N < n ∧ n ∈ B k := fun k N ↦ by
    have hgt : ∀ᶠ n in (ω : Filter ℕ), N < n := hω.le_atTop (eventually_gt_atTop N)
    exact (hgt.and (hB_mem k)).exists
  let φ : ℕ → ℕ := Nat.rec (hB_gt 0 0).choose fun k prev ↦ (hB_gt (k + 1) prev).choose
  have hφ_mem : ∀ k : ℕ, φ k ∈ B k := Nat.rec (hB_gt 0 0).choose_spec.2
    fun k _ ↦ (hB_gt (k + 1) (φ k)).choose_spec.2
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hB_gt (k + 1) (φ k)).choose_spec.1,
    fun R _ ε hε ↦ ?_⟩
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt R; obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
  let K := max K₁ K₂; filter_upwards [eventually_ge_atTop K] with k hk
  have hmem : φ k ∈ E K := mem_iInter₂.1 (hφ_mem k) K (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hR_le : R ≤ (K + 1 : ℝ) := by linarith [show (K₁ : ℝ) ≤ K from mod_cast le_max_left K₁ K₂]
  have hε_le : 2 * (1 / (K + 1 : ℝ)) ≤ ε := by
    have hle : (K₂ : ℝ) ≤ K := Nat.cast_le.2 (le_max_right K₁ K₂)
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have h1 : 2 < K₂ * ε := (div_lt_iff₀ hε).1 hK₂; nlinarith
  exact hmem.mono (by positivity) hR_le hε_le

end Metric

namespace GromovHausdorff

/-- **Part (iii) of the equivariant pointed GH–ultralimit equivalence**: if for every free `ω` on
`ℕ` the ultralimit is equivariantly isometric to a proper `(Y, q, H)`, then `(X n, p n, G n)`
converges equivariantly in the pointed GH sense to `(Y, q, H)`. -/
theorem tendstoEquivPointedGH_of_forall_ultralimit {X : ℕ → Type u}
    [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n} {G : ∀ n, Subgroup (X n ≃ᵢ X n)}
    {Y : Type v} [MetricSpace Y] [ProperSpace Y] {q : Y} {H : Subgroup (Y ≃ᵢ Y)}
    (h : ∀ ω : Ultrafilter ℕ, ω.IsFree → EquivIsometric
      (Metric.PointedUltralimit.basepoint ω p) (Metric.ultralimitGroup ω p G) q H) :
    TendstoEquivPointedGH X p G q H := by
  by_contra hnot; rw [tendstoEquivPointedGH_iff] at hnot; push Not at hnot
  obtain ⟨R, hR, ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
  let ω : Ultrafilter ℕ := (Filter.hyperfilter ℕ).map φ
  have hω_free : ω.IsFree := (Ultrafilter.isFree_nat_iff ω).2
    ((Filter.map_mono (Ultrafilter.isFree_hyperfilter ℕ).le_atTop).trans hφ_mono.tendsto_atTop)
  obtain ⟨F, hF⟩ := h ω hω_free
  have : ProperSpace (Metric.PointedUltralimit ω X p) := properSpace_of_isometryEquiv F
  have hev : ∀ᶠ n in (ω : Filter ℕ), IsEquivPointedGHApprox R ε (p n) (G n) q H :=
    (Metric.eventually_isEquivPointedGHApprox_ultralimit hω_free p G hR hε).mono
      fun _ hn ↦ hn.congr_right hF
  have hrange : ∀ᶠ n in (ω : Filter ℕ), n ∈ Set.range φ :=
    Filter.mem_map.2 (Eventually.of_forall fun k ↦ ⟨k, rfl⟩)
  obtain ⟨n, hn, ⟨k, rfl⟩⟩ := (hev.and hrange).exists; exact hφ_not k hn

end GromovHausdorff

end EquivalenceWithUltralimits

/-! ### Non-Vacuity and Negative Witnesses -/

section Witnesses

namespace GromovHausdorff

/-- Positive `[Nontrivial]` witness: `(ℝ, 0, ⊤)` converges equivariantly to `(ℝ, 0, ⊤)`. -/
theorem tendstoEquivPointedGH_real_top : Nontrivial ℝ ∧ TendstoEquivPointedGH (fun _ : ℕ ↦ ℝ)
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (⊤ : Subgroup (ℝ ≃ᵢ ℝ))) (0 : ℝ) (⊤ : Subgroup (ℝ ≃ᵢ ℝ)) :=
  ⟨inferInstance, tendstoEquivPointedGH_const (0 : ℝ) (⊤ : Subgroup (ℝ ≃ᵢ ℝ))⟩

/-- Positive `[Nontrivial]` witness: along any free `ω`, the ultralimit of constant `(ℝ, 0, ⊤)` is
equivariantly isometric to `(ℝ, 0, ⊤)`. -/
theorem equivIsometric_ultralimit_real_top {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    EquivIsometric (Metric.PointedUltralimit.basepoint ω (fun _ : ℕ ↦ (0 : ℝ)))
      (Metric.ultralimitGroup ω (fun _ : ℕ ↦ (0 : ℝ)) (fun _ ↦ (⊤ : Subgroup (ℝ ≃ᵢ ℝ))))
      (0 : ℝ) (⊤ : Subgroup (ℝ ≃ᵢ ℝ)) :=
  (tendstoEquivPointedGH_const (0 : ℝ)
    (⊤ : Subgroup (ℝ ≃ᵢ ℝ))).equivIsometric_ultralimit hω isClosed_univ

/-- Negative witness: `(PUnit, (), ⊤)` does not converge equivariantly to `(ℝ, 0, ⊤)`. -/
theorem not_tendstoEquivPointedGH_punit_real : ¬ TendstoEquivPointedGH (fun _ : ℕ ↦ PUnit)
    (fun _ ↦ PUnit.unit) (fun _ ↦ ⊤) (0 : ℝ) (⊤ : Subgroup (ℝ ≃ᵢ ℝ)) := by
  intro h; obtain ⟨_, f, _, _, hf, _, _⟩ := (h 2 (by norm_num) (1 / 2) (by norm_num)).exists
  obtain ⟨x, _, hfx⟩ := (isPointedGHApprox_iff.1 hf).2.2 1 (by simp [mem_closedBall]; norm_num)
  rw [Subsingleton.elim x PUnit.unit, (isPointedGHApprox_iff.1 hf).1, Real.dist_eq] at hfx
  norm_num at hfx

/-- Negative `[Nontrivial]` witness: `(ℝ, 0, ⊥)` does not converge equivariantly to `(ℝ, 0, ⊤)`. -/
theorem not_tendstoEquivPointedGH_real_bot_top : Nontrivial ℝ ∧ ¬ TendstoEquivPointedGH
    (fun _ : ℕ ↦ ℝ) (fun _ ↦ (0 : ℝ)) (fun _ ↦ ⊥) (0 : ℝ) (⊤ : Subgroup (ℝ ≃ᵢ ℝ)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨_, f, _, ψ, hf, _, hψ⟩ := (h 2 (by norm_num) (1 / 2) (by norm_num)).exists
  rw [isPointedGHApprox_iff] at hf
  let tr : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (1 : ℝ)
  obtain ⟨hψ_mem, -, hψ_act⟩ := hψ tr (Subgroup.mem_top tr) (by simp [tr, Real.dist_eq])
  have hact := hψ_act (0 : ℝ) (mem_closedBall_self (by norm_num))
  rw [Subgroup.mem_bot.1 hψ_mem, IsometryEquiv.coe_one, id_eq, hf.1] at hact
  simp [tr, Real.dist_eq] at hact; norm_num at hact

end GromovHausdorff

end Witnesses
