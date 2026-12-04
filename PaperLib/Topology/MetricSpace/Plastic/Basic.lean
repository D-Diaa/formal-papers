module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Plastic Subsets, Freudenthal–Hurewicz Rigidity, and Condensation Points

This module extends `PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity` with the subspace
calculus of plastic and rigid subsets (`Metric.IsPlasticSet`, `Metric.IsRigidSet`), `Isometry` and
`LipschitzWith 1` characterizations of `PaperLib.Metric.IsPlastic` and
`PaperLib.Metric.IsNonexpansivelyRigid`, promoted self-isometric equivalences
(`Metric.IsPlastic.isometryEquiv`), the distance-nondecreasing and surjective Freudenthal–Hurewicz
compactness rigidity theorems, plasticity (and non-rigidity) of $\mathbb{Z}$, non-plasticity of
nontrivial real normed spaces, and topological condensation points
(`TopologicalSpace.IsCondensationPt`) with forward preservation under injective non-expansive maps.

## Main declarations

- `Metric.isPlastic_iff_isometry`, `Metric.isPlastic_iff_lipschitzWith_one`,
  `Metric.isRigid_iff_lipschitzWith_one`, `Metric.IsPlastic.isometry`,
  `Metric.IsPlastic.isometryEquiv`, `Metric.IsPlastic.of_eq_id`,
  `Metric.IsPlastic.of_equiv_eq_refl`, `Metric.IsRigid.of_equiv_eq_refl`: `Isometry` and
  `LipschitzWith 1` characterizations of plasticity and rigidity, promoted self-`IsometryEquiv`
  equivalences, and identity-rigidity criteria.
- `Metric.IsPlasticSet`, `Metric.isPlasticSet_def`, `Metric.isPlasticSet_iff`,
  `Metric.isPlasticSet_iff_bijOn`, `Metric.isPlasticSet_empty`, `Metric.isPlasticSet_singleton`,
  `Metric.isPlasticSet_univ_iff`, `Metric.IsRigidSet`, `Metric.isRigidSet_def`,
  `Metric.isRigidSet_iff`, `Metric.IsRigidSet.isPlasticSet`: plastic and rigid subsets of a
  pseudometric space and their `Set.BijOn` characterization.
- `Metric.isometry_of_forall_dist_le_of_compactSpace`,
  `Metric.isometry_of_surjective_dist_le_of_compactSpace`, `Metric.isPlasticSet_of_isCompact`,
  `Metric.isPlasticSet_Icc`, `Metric.isPlastic_int`, `Metric.not_isRigid_int`,
  `Metric.not_isPlastic_of_normedSpace_real`: Freudenthal–Hurewicz compactness theorems, plasticity
  and non-rigidity of $\mathbb{Z}$, and non-plasticity of nontrivial real normed spaces.
- `TopologicalSpace.IsCondensationPt`, `TopologicalSpace.isCondensationPt_def`,
  `TopologicalSpace.isCondensationPt_iff`, `TopologicalSpace.isCondensationPt_iff_nhds`,
  `TopologicalSpace.isCondensationPt_iff_not_countable`, `TopologicalSpace.IsCondensationPt.mono`,
  `TopologicalSpace.IsCondensationPt.mem_closure`, `TopologicalSpace.not_isCondensationPt_empty`,
  `TopologicalSpace.not_isCondensationPt_of_countable`,
  `TopologicalSpace.isCondensationPt_union_iff`, `TopologicalSpace.isCondensationPt_insert_iff`,
  `TopologicalSpace.isCondensationPt_diff_countable_iff`: topological condensation points and
  boolean/countability invariance.
- `Metric.isCondensationPt_iff_ball`, `Metric.isCondensationPt_iff_closedBall`,
  `Metric.isCondensationPt_image_of_dist_le`, `Metric.isCondensationPt_subtype_of_dist_le`,
  `Metric.not_isCondensationPt_symm_of_dist_le`: metric ball criteria and transport of condensation
  points under injective non-expansive maps and bijections.
-/

@[expose] public section

open Filter Function Set
open scoped Cardinal NNReal Topology

namespace Metric

open PaperLib.Metric

/-! ### Characterizations of plastic and rigid pseudometric spaces -/

section IsPlasticAndIsRigid

variable {X : Type*} [PseudoMetricSpace X]

/-- Characterization of `Metric.IsPlastic` via `Isometry`. -/
theorem isPlastic_iff_isometry :
    IsPlastic X ↔ ∀ f : X → X, Bijective f → (∀ x y, dist (f x) (f y) ≤ dist x y) → Isometry f :=
  ⟨fun h f hb hne ↦ Isometry.of_dist_eq (h f hb hne),
    fun h f hb hne x y ↦ (h f hb hne).dist_eq x y⟩

/-- Characterization of `Metric.IsPlastic` in terms of $1$-Lipschitz bijections. -/
theorem isPlastic_iff_lipschitzWith_one :
    IsPlastic X ↔ ∀ f : X → X, Bijective f → LipschitzWith 1 f → Isometry f := by
  simp only [isPlastic_iff_isometry, lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul]

/-- Characterization of `Metric.IsRigid` in terms of $1$-Lipschitz bijections. -/
theorem isRigid_iff_lipschitzWith_one :
    IsNonexpansivelyRigid X ↔ ∀ f : X → X, Bijective f → LipschitzWith 1 f → ∀ x, f x = x := by
  simp only [isNonexpansivelyRigid_iff, lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul]

/-- On a plastic pseudometric space, every bijective distance-nonincreasing self-map is an
isometry. -/
theorem IsPlastic.isometry (hX : IsPlastic X) {f : X → X} (hb : Bijective f)
    (hne : ∀ x y, dist (f x) (f y) ≤ dist x y) : Isometry f :=
  Isometry.of_dist_eq (hX f hb hne)

/-- Promote a distance-nonincreasing self-equivalence `e : X ≃ X` of a plastic pseudometric space to
an isometric equivalence `X ≃ᵢ X`. -/
def IsPlastic.isometryEquiv (hX : IsPlastic X) (e : X ≃ X)
    (he : ∀ x y, dist (e x) (e y) ≤ dist x y) : X ≃ᵢ X where
  toEquiv := e
  isometry_toFun := IsPlastic.isometry hX e.bijective he

theorem IsPlastic.isometryEquiv_def (hX : IsPlastic X) (e : X ≃ X)
    (he : ∀ x y, dist (e x) (e y) ≤ dist x y) :
    IsPlastic.isometryEquiv hX e he =
      { toEquiv := e, isometry_toFun := IsPlastic.isometry hX e.bijective he } := rfl

@[simp]
theorem IsPlastic.isometryEquiv_toEquiv (hX : IsPlastic X) (e : X ≃ X)
    (he : ∀ x y, dist (e x) (e y) ≤ dist x y) :
    (IsPlastic.isometryEquiv hX e he).toEquiv = e := rfl

@[simp]
theorem IsPlastic.isometryEquiv_apply (hX : IsPlastic X) (e : X ≃ X)
    (he : ∀ x y, dist (e x) (e y) ≤ dist x y) (x : X) :
    IsPlastic.isometryEquiv hX e he x = e x := rfl

@[simp]
theorem IsPlastic.isometryEquiv_symm_apply (hX : IsPlastic X) (e : X ≃ X)
    (he : ∀ x y, dist (e x) (e y) ≤ dist x y) (x : X) :
    (IsPlastic.isometryEquiv hX e he).symm x = e.symm x := rfl

/-- If the identity map is the unique bijective distance-nonincreasing self-map on $X$, then $X$ is
plastic. -/
theorem IsPlastic.of_eq_id
    (h : ∀ f : X → X, Bijective f → (∀ x y, dist (f x) (f y) ≤ dist x y) → f = id) :
    IsPlastic X :=
  IsNonexpansivelyRigid.isPlastic fun f hb hne x ↦ congr_fun (h f hb hne) x

/-- If `Equiv.refl X` is the unique distance-nonincreasing self-equivalence of $X$, then $X$ is
rigid. -/
theorem IsRigid.of_equiv_eq_refl
    (h : ∀ e : X ≃ X, (∀ x y, dist (e x) (e y) ≤ dist x y) → e = Equiv.refl X) :
    IsNonexpansivelyRigid X := by
  intro f hb hne x
  let e : X ≃ X := Equiv.ofBijective f hb
  have heq : e = Equiv.refl X := h e hne
  exact congr_arg (fun g : X ≃ X ↦ g x) heq

/-- If `Equiv.refl X` is the unique distance-nonincreasing self-equivalence of $X$, then $X$ is
plastic. -/
theorem IsPlastic.of_equiv_eq_refl
    (h : ∀ e : X ≃ X, (∀ x y, dist (e x) (e y) ≤ dist x y) → e = Equiv.refl X) :
    IsPlastic X :=
  IsNonexpansivelyRigid.isPlastic (IsRigid.of_equiv_eq_refl h)

end IsPlasticAndIsRigid

/-! ### Plastic and rigid subsets -/

section IsPlasticSet

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $Y \subseteq X$ of a pseudometric space is *plastic* if it is plastic when equipped
with the subspace pseudometric. -/
def IsPlasticSet (Y : Set X) : Prop :=
  IsPlastic ↥Y

theorem isPlasticSet_def (Y : Set X) : IsPlasticSet Y = IsPlastic ↥Y := rfl

@[simp, grind =]
theorem isPlasticSet_iff {Y : Set X} : IsPlasticSet Y ↔ IsPlastic ↥Y := Iff.rfl

/-- A subset $Y \subseteq X$ of a pseudometric space is *rigid* if every bijective
distance-nonincreasing self-map of `↥Y` is the identity. -/
def IsRigidSet (Y : Set X) : Prop :=
  IsNonexpansivelyRigid ↥Y

theorem isRigidSet_def (Y : Set X) : IsRigidSet Y = IsNonexpansivelyRigid ↥Y := rfl

@[simp, grind =]
theorem isRigidSet_iff {Y : Set X} : IsRigidSet Y ↔ IsNonexpansivelyRigid ↥Y := Iff.rfl

/-- Every rigid subset of a pseudometric space is a plastic subset. -/
theorem IsRigidSet.isPlasticSet {Y : Set X} (hY : IsRigidSet Y) : IsPlasticSet Y :=
  IsNonexpansivelyRigid.isPlastic hY

/-- Characterization of `Metric.IsPlasticSet` via ambient self-maps `f : X → X` restricting to a
bijection on $Y$ (`Set.BijOn f Y Y`). -/
theorem isPlasticSet_iff_bijOn {Y : Set X} :
    IsPlasticSet Y ↔
      ∀ f : X → X, BijOn f Y Y →
        (∀ x ∈ Y, ∀ y ∈ Y, dist (f x) (f y) ≤ dist x y) →
        ∀ x ∈ Y, ∀ y ∈ Y, dist (f x) (f y) = dist x y := by
  rw [isPlasticSet_iff, isPlastic_iff]
  constructor
  · intro hP f hbij hne x hx y hy
    let g : ↥Y → ↥Y := hbij.mapsTo.restrict f Y Y
    exact hP g hbij.bijective (fun a b ↦ hne a.1 a.2 b.1 b.2) ⟨x, hx⟩ ⟨y, hy⟩
  · intro h f hfb hfne a b
    classical
    let F : X → X := fun x ↦ if hx : x ∈ Y then (f ⟨x, hx⟩ : X) else x
    have hF_eq : ∀ (x : X) (hx : x ∈ Y), F x = (f ⟨x, hx⟩ : X) := fun x hx ↦ by simp [F, hx]
    have hF_bij : BijOn F Y Y := by
      refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hFx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hF_eq x hx]
        exact (f ⟨x, hx⟩).2
      · rw [hF_eq x₁ hx₁, hF_eq x₂ hx₂] at hFx
        exact congr_arg Subtype.val (hfb.injective (Subtype.ext hFx))
      · obtain ⟨⟨x, hx⟩, hfx⟩ := hfb.surjective ⟨y, hy⟩
        exact ⟨x, hx, by simp [hF_eq x hx, hfx]⟩
    have hF_ne : ∀ x ∈ Y, ∀ y ∈ Y, dist (F x) (F y) ≤ dist x y := by
      intro x hx y hy
      rw [hF_eq x hx, hF_eq y hy, ← Subtype.dist_eq]
      exact hfne ⟨x, hx⟩ ⟨y, hy⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, ← hF_eq a.1 a.2, ← hF_eq b.1 b.2]
    exact h F hF_bij hF_ne a.1 a.2 b.1 b.2

/-- The empty subset of any pseudometric space is plastic. -/
theorem isPlasticSet_empty : IsPlasticSet (∅ : Set X) :=
  isPlastic_of_subsingleton ↥(∅ : Set X)

/-- Every singleton subset of a pseudometric space is plastic. -/
theorem isPlasticSet_singleton (x : X) : IsPlasticSet ({x} : Set X) :=
  isPlastic_of_subsingleton ↥({x} : Set X)

/-- The whole subset `Set.univ` of $X$ is plastic if and only if $X$ is plastic. -/
theorem isPlasticSet_univ_iff : IsPlasticSet (Set.univ : Set X) ↔ IsPlastic X :=
  PaperLib.IsometryEquiv.isPlastic_iff
    { toEquiv := Equiv.Set.univ X
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }

end IsPlasticSet

/-! ### The Freudenthal–Hurewicz compactness theorem -/

section CompactPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

private lemma forall_dist_le_iterate {g : X → X} (hg : ∀ x y, dist x y ≤ dist (g x) (g y)) :
    ∀ (n : ℕ) (x y : X), dist x y ≤ dist (g^[n] x) (g^[n] y)
  | 0, _, _ => le_rfl
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (forall_dist_le_iterate hg n x y).trans (hg (g^[n] x) (g^[n] y))

variable [CompactSpace X]

/-- **Freudenthal–Hurewicz theorem** (distance-nondecreasing form): on a compact pseudometric
space $X$, every map $g : X \to X$ satisfying $\mathrm{dist}(x, y) \le \mathrm{dist}(g(x), g(y))$
for all $x, y \in X$ is an isometry. -/
theorem isometry_of_forall_dist_le_of_compactSpace {g : X → X}
    (hg : ∀ x y, dist x y ≤ dist (g x) (g y)) : Isometry g := by
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ (hg x y)
  by_contra hlt
  push Not at hlt
  set ε : ℝ := dist (g x) (g y) - dist x y
  have hε : 0 < ε := sub_pos.mpr hlt
  let u : ℕ → X × X := fun n ↦ (g^[n] x, g^[n] y)
  obtain ⟨p, φ, hφ, htend⟩ := CompactSpace.tendsto_subseq u
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 4) (by positivity)
  have hN0 : dist (u (φ N)) p < ε / 4 := hN N le_rfl
  have hN1 : dist (u (φ (N + 1))) p < ε / 4 := hN (N + 1) (Nat.le_succ N)
  have hpair : dist (u (φ N)) (u (φ (N + 1))) < ε / 2 := by
    calc
      dist (u (φ N)) (u (φ (N + 1)))
          ≤ dist (u (φ N)) p + dist p (u (φ (N + 1))) := dist_triangle _ _ _
      _ = dist (u (φ N)) p + dist (u (φ (N + 1))) p := by rw [dist_comm p]
      _ < ε / 4 + ε / 4 := add_lt_add hN0 hN1
      _ = ε / 2 := by ring
  rw [Prod.dist_eq, max_lt_iff] at hpair
  rcases hpair with ⟨hx_lt, hy_lt⟩
  set m : ℕ := φ (N + 1) - φ N
  have hφ_lt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  have hm_pos : 1 ≤ m := Nat.sub_pos_of_lt hφ_lt
  have hadd : m + φ N = φ (N + 1) := Nat.sub_add_cancel hφ_lt.le
  have hx_m : dist x (g^[m] x) < ε / 2 := by
    refine (forall_dist_le_iterate hg (φ N) x (g^[m] x)).trans_lt ?_
    rwa [← Function.iterate_add_apply, Nat.add_comm, hadd]
  have hy_m : dist y (g^[m] y) < ε / 2 := by
    refine (forall_dist_le_iterate hg (φ N) y (g^[m] y)).trans_lt ?_
    rwa [← Function.iterate_add_apply, Nat.add_comm, hadd]
  have hstep : dist (g x) (g y) ≤ dist (g^[m] x) (g^[m] y) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
    rw [hr, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact forall_dist_le_iterate hg r (g x) (g y)
  have htri : dist (g^[m] x) (g^[m] y) ≤ dist x (g^[m] x) + dist x y + dist y (g^[m] y) := by
    linarith [dist_triangle (g^[m] x) x (g^[m] y), dist_triangle x y (g^[m] y),
      dist_comm (g^[m] x) x]
  linarith

end CompactPseudoMetric

section MetricPlasticity

variable {X : Type*} [PseudoMetricSpace X]

/-- **Freudenthal–Hurewicz theorem** (surjective non-expansive form): on a compact pseudometric
space $X$, every surjective distance-nonincreasing map $f : X \to X$ is an isometry. -/
theorem isometry_of_surjective_dist_le_of_compactSpace [CompactSpace X] {f : X → X}
    (hsurj : Surjective f) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) : Isometry f :=
  Isometry.of_dist_eq
    (dist_eq_of_surjective_nonexpansive_of_totallyBounded isCompact_univ.totallyBounded hsurj hf)

/-- Every compact subset $K$ of a pseudometric space is plastic. -/
theorem isPlasticSet_of_isCompact {K : Set X} (hK : IsCompact K) : IsPlasticSet K := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  exact IsPlastic.of_compactSpace ↥K

end MetricPlasticity

/-! ### Concrete plasticity and non-plasticity benchmarks -/

section ConcretePlasticity

/-- Every compact real interval $[a, b] \subseteq \mathbb{R}$ is a plastic subset of
$\mathbb{R}$. -/
theorem isPlasticSet_Icc (a b : ℝ) : IsPlasticSet (Set.Icc a b) :=
  isPlastic_Icc

/-- The metric space of integers $\mathbb{Z}$ is plastic: any injective distance-nonincreasing
self-map steps by $\pm 1$ with constant sign, hence is of the form $n \mapsto f(0) \pm n$. -/
theorem isPlastic_int : IsPlastic ℤ := by
  intro f hb hne
  have hinj : Injective f := hb.injective
  have hle : ∀ m n : ℤ, |f m - f n| ≤ |m - n| := by
    intro m n
    have h := hne m n
    rw [Int.dist_eq', Int.dist_eq'] at h
    exact_mod_cast h
  let d : ℤ → ℤ := fun n ↦ f (n + 1) - f n
  have hd_abs : ∀ n : ℤ, d n = 1 ∨ d n = -1 := by
    intro n
    have h1 : |d n| ≤ 1 := by simpa [d] using hle (n + 1) n
    obtain ⟨hlo, hhi⟩ := abs_le.mp h1
    have h0 : d n ≠ 0 := sub_ne_zero.mpr (hinj.ne (by omega))
    omega
  have hd_step : ∀ n : ℤ, d (n + 1) = d n := by
    intro n
    have h2 : f (n + 2) ≠ f n := hinj.ne (by omega)
    have htel : d (n + 1) + d n = f (n + 2) - f n := by
      simp only [d]
      have hn2 : n + 1 + 1 = n + 2 := by ring
      rw [hn2]
      ring
    have hsum : d (n + 1) + d n ≠ 0 := by
      rw [htel]
      exact sub_ne_zero.mpr h2
    rcases hd_abs n with hn | hn <;> rcases hd_abs (n + 1) with hn1 | hn1 <;> omega
  have hd_const : ∀ n : ℤ, d n = d 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (hd_step k).trans ih
    | pred k ih =>
      have h := hd_step (-(k : ℤ) - 1)
      have harg : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [harg] at h
      exact h.symm.trans ih
  have hf_lin : ∀ n : ℤ, f n = f 0 + d 0 * n := by
    intro n
    induction n using Int.induction_on with
    | zero => ring
    | succ k ih =>
      have hk : f ((k : ℤ) + 1) - f (k : ℤ) = d 0 := hd_const (k : ℤ)
      linarith
    | pred k ih =>
      have hk : f (-(k : ℤ)) - f (-(k : ℤ) - 1) = d 0 := by
        have harg : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
        simpa [d, harg] using hd_const (-(k : ℤ) - 1)
      linarith
  have hd0_abs : |d 0| = 1 := by
    rcases hd_abs 0 with h | h <;> simp [h]
  intro x y
  rw [Int.dist_eq', Int.dist_eq']
  have hdiff : f x - f y = d 0 * (x - y) := by
    rw [hf_lin x, hf_lin y]
    ring
  rw [hdiff, abs_mul, hd0_abs, one_mul]

/-- Although $\mathbb{Z}$ is plastic, $\mathbb{Z}$ is not rigid, witnessed by the translation
$n \mapsto n + 1$. -/
theorem not_isRigid_int : ¬ IsNonexpansivelyRigid ℤ := by
  intro hR
  let f : ℤ → ℤ := fun n ↦ n + 1
  have hb : Bijective f :=
    ⟨fun a b h ↦ by dsimp [f] at h; omega, fun b ↦ ⟨b - 1, by dsimp [f]; ring⟩⟩
  have hne : ∀ m n : ℤ, dist (f m) (f n) ≤ dist m n := fun m n ↦ by
    simp only [f, Int.dist_eq']
    have hsub : m + 1 - (n + 1) = m - n := by ring
    rw [hsub]
  have h0 := hR f hb hne 0
  norm_num [f] at h0

/-- No nontrivial real normed space $E$ is plastic, witnessed by the bijective contraction
$v \mapsto \frac{1}{2} v$. -/
theorem not_isPlastic_of_normedSpace_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsPlastic E := by
  intro hP
  let f : E → E := fun v ↦ (1 / 2 : ℝ) • v
  have hb : Bijective f := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨(2 : ℝ) • w, ?_⟩⟩
    · have h2 := congr_arg ((2 : ℝ) • ·) huv
      simpa [f, smul_smul] using h2
    · simp [f, smul_smul]
  have hne : ∀ u v : E, dist (f u) (f v) ≤ dist u v := by
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖(1 / 2 : ℝ) • u - (1 / 2 : ℝ) • v‖
          = ‖(1 / 2 : ℝ) • (u - v)‖ := by rw [smul_sub]
      _ = ‖(1 / 2 : ℝ)‖ * ‖u - v‖ := norm_smul _ _
      _ = (1 / 2 : ℝ) * ‖u - v‖ := by norm_num
      _ ≤ ‖u - v‖ := by linarith [norm_nonneg (u - v)]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hdist := hP f hb hne v 0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hf_dist : dist (f v) (f 0) = (1 / 2 : ℝ) * ‖v‖ := by
    simp only [f, smul_zero, dist_zero_right, norm_smul]
    norm_num
  rw [hf_dist, dist_zero_right] at hdist
  linarith

end ConcretePlasticity

end Metric

/-! ### Topological condensation points -/

namespace TopologicalSpace

section CondensationPt

variable {X : Type*}

private lemma aleph_one_le_mk_iff_not_countable {S : Set X} :
    Cardinal.aleph 1 ≤ Cardinal.mk ↥S ↔ ¬ S.Countable := by
  rw [Cardinal.aleph_one_le_iff, ← not_le, Cardinal.le_aleph0_iff_set_countable]

variable [TopologicalSpace X]

/-- A point $x \in X$ is a *condensation point* of a subset $A \subseteq X$ if every open
neighborhood $U$ of $x$ meets $A$ in uncountably many points, i.e.,
$\aleph_1 \le |A \cap U|$. -/
def IsCondensationPt (A : Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → Cardinal.aleph 1 ≤ Cardinal.mk ↥(A ∩ U)

theorem isCondensationPt_def (A : Set X) (x : X) :
    IsCondensationPt A x =
      ∀ U : Set X, IsOpen U → x ∈ U → Cardinal.aleph 1 ≤ Cardinal.mk ↥(A ∩ U) := rfl

@[simp, grind =]
theorem isCondensationPt_iff {A : Set X} {x : X} :
    IsCondensationPt A x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → Cardinal.aleph 1 ≤ Cardinal.mk ↥(A ∩ U) := Iff.rfl

/-- Filter characterization of `IsCondensationPt` via neighborhoods `U ∈ nhds x`. -/
theorem isCondensationPt_iff_nhds {A : Set X} {x : X} :
    IsCondensationPt A x ↔
      ∀ U ∈ nhds x, Cardinal.aleph 1 ≤ Cardinal.mk ↥(A ∩ U) := by
  rw [isCondensationPt_iff]
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    exact (h V hV_open hxV).trans
      (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right A hVU))
  · exact fun h U hU hxU ↦ h U (hU.mem_nhds hxU)

/-- Countability characterization of `IsCondensationPt`: $x$ is a condensation point of $A$ if and
only if $A \cap U$ is uncountable for every open neighborhood $U$ of $x$. -/
theorem isCondensationPt_iff_not_countable {A : Set X} {x : X} :
    IsCondensationPt A x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ¬ (A ∩ U).Countable := by
  simp only [isCondensationPt_iff, aleph_one_le_mk_iff_not_countable]

/-- Monotonicity of condensation points in the set argument. -/
theorem IsCondensationPt.mono {A B : Set X} {x : X} (h : IsCondensationPt A x) (hAB : A ⊆ B) :
    IsCondensationPt B x :=
  fun U hU hxU ↦
    (h U hU hxU).trans (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_left U hAB))

/-- Every condensation point of $A$ lies in the topological closure `closure A`. -/
theorem IsCondensationPt.mem_closure {A : Set X} {x : X} (h : IsCondensationPt A x) :
    x ∈ closure A := by
  rw [mem_closure_iff]
  intro U hU hxU
  have hnc : ¬ (A ∩ U).Countable := (isCondensationPt_iff_not_countable.mp h) U hU hxU
  rw [Set.inter_comm]
  exact Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hnc (hemp ▸ Set.countable_empty)

/-- No point is a condensation point of a countable subset. -/
theorem not_isCondensationPt_of_countable {A : Set X} {x : X} (hA : A.Countable) :
    ¬ IsCondensationPt A x := by
  rw [isCondensationPt_iff_not_countable]
  intro h
  exact h Set.univ isOpen_univ (Set.mem_univ x) (hA.mono Set.inter_subset_left)

/-- The empty set has no condensation points. -/
theorem not_isCondensationPt_empty (x : X) : ¬ IsCondensationPt (∅ : Set X) x :=
  not_isCondensationPt_of_countable Set.countable_empty

/-- A point is a condensation point of $A \cup B$ if and only if it is a condensation point of $A$
or of $B$. -/
theorem isCondensationPt_union_iff {A B : Set X} {x : X} :
    IsCondensationPt (A ∪ B) x ↔ IsCondensationPt A x ∨ IsCondensationPt B x := by
  constructor
  · intro h
    by_contra! hnot
    rcases hnot with ⟨hnA, hnB⟩
    rw [isCondensationPt_iff_not_countable] at hnA hnB
    push Not at hnA hnB
    obtain ⟨U₁, hU₁, hx₁, hcnt₁⟩ := hnA
    obtain ⟨U₂, hU₂, hx₂, hcnt₂⟩ := hnB
    have hsub : (A ∪ B) ∩ (U₁ ∩ U₂) ⊆ (A ∩ U₁) ∪ (B ∩ U₂) := by
      intro z hz
      rcases hz with ⟨hzA | hzB, hz₁, hz₂⟩
      · exact Or.inl ⟨hzA, hz₁⟩
      · exact Or.inr ⟨hzB, hz₂⟩
    exact (isCondensationPt_iff_not_countable.mp h) (U₁ ∩ U₂) (hU₁.inter hU₂) ⟨hx₁, hx₂⟩
      ((hcnt₁.union hcnt₂).mono hsub)
  · rintro (hA | hB)
    · exact hA.mono Set.subset_union_left
    · exact hB.mono Set.subset_union_right

/-- Inserting a single point does not change the condensation points of a set. -/
theorem isCondensationPt_insert_iff {A : Set X} {a x : X} :
    IsCondensationPt (insert a A) x ↔ IsCondensationPt A x := by
  rw [Set.insert_eq, isCondensationPt_union_iff]
  exact or_iff_right (not_isCondensationPt_of_countable (Set.countable_singleton a))

/-- Removing a countable subset $C$ does not change the condensation points of $A$. -/
theorem isCondensationPt_diff_countable_iff {A C : Set X} {x : X} (hC : C.Countable) :
    IsCondensationPt (A \ C) x ↔ IsCondensationPt A x := by
  constructor
  · exact fun h ↦ h.mono Set.sdiff_subset
  · intro h
    have hunion : IsCondensationPt (A \ C ∪ C) x := h.mono (Set.subset_sdiff_union A C)
    exact (isCondensationPt_union_iff.mp hunion).resolve_right
      (not_isCondensationPt_of_countable hC)

end CondensationPt

end TopologicalSpace

/-! ### Metric condensation criteria and non-expansive transport -/

namespace Metric

section MetricCondensationPt

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Open-ball characterization of `TopologicalSpace.IsCondensationPt` in a pseudometric space. -/
theorem isCondensationPt_iff_ball {A : Set X} {x : X} :
    TopologicalSpace.IsCondensationPt A x ↔
      ∀ r > 0, Cardinal.aleph 1 ≤ Cardinal.mk ↥(A ∩ Metric.ball x r) := by
  rw [TopologicalSpace.isCondensationPt_iff]
  constructor
  · exact fun h r hr ↦ h (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  · intro h U hU hxU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
    exact (h r hr).trans (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right A hrU))

/-- Closed-ball characterization of `TopologicalSpace.IsCondensationPt` in a pseudometric space. -/
theorem isCondensationPt_iff_closedBall {A : Set X} {x : X} :
    TopologicalSpace.IsCondensationPt A x ↔
      ∀ r > 0, Cardinal.aleph 1 ≤ Cardinal.mk ↥(A ∩ Metric.closedBall x r) := by
  rw [isCondensationPt_iff_ball]
  constructor
  · intro h r hr
    exact (h r hr).trans
      (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right A Metric.ball_subset_closedBall))
  · intro h r hr
    have hsub : Metric.closedBall x (r / 2) ⊆ Metric.ball x r :=
      Metric.closedBall_subset_ball (half_lt_self hr)
    exact (h (r / 2) (half_pos hr)).trans
      (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right A hsub))

/-- An injective distance-nonincreasing map $f : X \to Y$ between pseudometric spaces sends
condensation points of $A$ to condensation points of $f(A)$. -/
theorem isCondensationPt_image_of_dist_le {f : X → Y}
    (hf : ∀ x y : X, dist (f x) (f y) ≤ dist x y) (hinj : Injective f)
    {A : Set X} {x : X} (hx : TopologicalSpace.IsCondensationPt A x) :
    TopologicalSpace.IsCondensationPt (f '' A) (f x) := by
  rw [TopologicalSpace.isCondensationPt_iff_not_countable] at hx ⊢
  intro V hV hfxV hcnt
  have hcont : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      simpa only [NNReal.coe_one, one_mul] using hf u v).continuous
  have hpre_open : IsOpen (f ⁻¹' V) := hV.preimage hcont
  have hsub : A ∩ f ⁻¹' V ⊆ f ⁻¹' (f '' A ∩ V) := fun z ⟨hzA, hzV⟩ ↦ ⟨⟨z, hzA, rfl⟩, hzV⟩
  exact hx (f ⁻¹' V) hpre_open hfxV ((hcnt.preimage hinj).mono hsub)

/-- An injective distance-nonincreasing self-map $f : A \to A$ of a subset $A \subseteq X$
preserves ambient condensation points of $A$: if $x \in A$ is a condensation point of $A$, then so
is $f(x) \in A$. -/
theorem isCondensationPt_subtype_of_dist_le {A : Set X} {f : ↥A → ↥A}
    (hf : ∀ u v : ↥A, dist (f u) (f v) ≤ dist u v) (hinj : Injective f) {x : ↥A}
    (hx : TopologicalSpace.IsCondensationPt A (x : X)) :
    TopologicalSpace.IsCondensationPt A (f x : X) := by
  rw [isCondensationPt_iff_ball] at hx ⊢
  intro r hr
  let g : ↥(A ∩ Metric.ball (x : X) r) → ↥(A ∩ Metric.ball (f x : X) r) := fun y ↦
    ⟨(f ⟨y.1, y.2.1⟩ : X), (f ⟨y.1, y.2.1⟩).2,
      Metric.mem_ball.mpr ((hf ⟨y.1, y.2.1⟩ x).trans_lt (Metric.mem_ball.mp y.2.2))⟩
  have hg_inj : Injective g := by
    intro y₁ y₂ hgy
    have hval : (g y₁ : X) = (g y₂ : X) := congr_arg Subtype.val hgy
    change (f ⟨y₁.1, y₁.2.1⟩ : X) = (f ⟨y₂.1, y₂.2.1⟩ : X) at hval
    have hf_eq : (⟨y₁.1, y₁.2.1⟩ : ↥A) = ⟨y₂.1, y₂.2.1⟩ := hinj (Subtype.ext hval)
    exact Subtype.ext (Subtype.mk.inj hf_eq)
  exact (hx r hr).trans (Cardinal.mk_le_of_injective hg_inj)

/-- Under a distance-nonincreasing self-equivalence $e : A \simeq A$ of a subset $A \subseteq X$,
if $x \in A$ is not a condensation point of $A$, then neither is $e^{-1}(x)$. -/
theorem not_isCondensationPt_symm_of_dist_le {A : Set X}
    (e : ↥A ≃ ↥A) (he : ∀ u v : ↥A, dist (e u) (e v) ≤ dist u v) {x : ↥A}
    (hx : ¬ TopologicalSpace.IsCondensationPt A (x : X)) :
    ¬ TopologicalSpace.IsCondensationPt A (e.symm x : X) := by
  intro hc
  have hfx := isCondensationPt_subtype_of_dist_le he e.injective hc
  rw [e.apply_symm_apply] at hfx
  exact hx hfx

end MetricCondensationPt

end Metric
