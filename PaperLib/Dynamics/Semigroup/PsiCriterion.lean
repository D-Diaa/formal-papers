module

public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Dynamics.Semigroup.OmegaLimit

/-!
# The Contractive $\Psi$-Criterion for Asymptotic Smoothness

This module develops the Khanmamedov–Chueshov–Lasiecka contractive $\Psi$-criterion for asymptotic
smoothness of continuous-time dynamical semigroups on pseudometric, metric, and complete
pseudometric spaces:
1. Two-point functionals `Dynamics.Semigroup.HasZeroIteratedLiminfOn` with vanishing iterated
   sequential lower limit on a subset $D \subseteq H$ (encoded via nonnegative truncation in the
   complete lattice $[0, \infty]$), global $\Psi$-contractive functionals
   `Dynamics.Semigroup.IsPsiContractiveFunctional` on bounded sequences, and the contractive
   $\Psi$-criterion `Dynamics.Semigroup.SatisfiesPsiCriterion`.
2. Index-pair extraction (`Dynamics.Semigroup.exists_lt_of_hasZeroIteratedLiminfOn`), finite
   $3\varepsilon$-ball coverings of time-$T$ images $S_T(D)$
   (`Dynamics.Semigroup.exists_finite_cover_of_hasZeroIteratedLiminfOn`), total boundedness of
   asymptotic trajectories
   (`Dynamics.Semigroup.totallyBounded_range_orbit_of_hasZeroIteratedLiminfOn`), and the theorem
   that any continuous semigroup on a complete pseudometric space satisfying the $\Psi$-criterion
   (or the global $\Psi$-contractive functional criterion) is asymptotically smooth
   (`Dynamics.Semigroup.isAsymptoticallySmooth_of_satisfiesPsiCriterion`,
   `Dynamics.Semigroup.isAsymptoticallySmooth_of_isPsiContractiveFunctional`).
3. Sharpness on non-totally-bounded sets under the identity semigroup, vanishing iterated lower
   limit of the distance on compact sets (`IsCompact.hasZeroIteratedLiminfOn_dist`),
   $\Psi$-contractivity of the metric on proper pseudometric spaces
   (`Dynamics.Semigroup.isPsiContractiveFunctional_dist`), verification of the $\Psi$-criterion for
   `PaperLib.Dynamics.Semigroup.expContractionFlow` when $\gamma > 0$, and an unconditional
   infinite-dimensional counterexample on $\ell^\infty(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `Dynamics.Semigroup.HasZeroIteratedLiminfOn`, `Dynamics.Semigroup.IsPsiContractiveFunctional`,
  `Dynamics.Semigroup.SatisfiesPsiCriterion`: vanishing iterated sequential lower limits,
  $\Psi$-contractive functionals, and the contractive $\Psi$-criterion.
- `Dynamics.Semigroup.exists_lt_of_hasZeroIteratedLiminfOn`,
  `Dynamics.Semigroup.exists_finite_cover_of_hasZeroIteratedLiminfOn`,
  `Dynamics.Semigroup.totallyBounded_range_orbit_of_hasZeroIteratedLiminfOn`: pair extraction,
  finite $3\varepsilon$-ball coverings, and total boundedness of asymptotic trajectories.
- `Dynamics.Semigroup.isAsymptoticallySmooth_of_satisfiesPsiCriterion`,
  `Dynamics.Semigroup.isAsymptoticallySmooth_of_isPsiContractiveFunctional`: the
  Khanmamedov–Chueshov–Lasiecka asymptotic smoothness theorem and its global $\Psi$-contractive
  functional specialization.
- `IsCompact.hasZeroIteratedLiminfOn_dist`,
  `Dynamics.Semigroup.isPsiContractiveFunctional_dist`,
  `Dynamics.Semigroup.exists_pos_isPsiContractiveFunctional`,
  `Dynamics.Semigroup.not_satisfiesPsiCriterion_id_of_not_totallyBounded`,
  `Dynamics.Semigroup.not_isAsymptoticallySmooth_id_of_not_totallyBounded`,
  `Dynamics.Semigroup.satisfiesPsiCriterion_expContractionFlow`,
  `Dynamics.Semigroup.not_satisfiesPsiCriterion_expContractionFlow_zero_lp`: positive proper-metric
  and contraction-flow witnesses and infinite-dimensional counterexamples.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Vanishing iterated lower limits of two-point functionals -/

section IteratedLiminf

open Set Filter

variable {H : Type*}

/-- A two-point functional $\Psi : H \to H \to \mathbb{R}$ on a type $H$ has vanishing iterated
lower limit on a subset $D \subseteq H$ if for every sequence $\{x_n\}_{n \in \mathbb{N}}$ in $D$,
$\liminf_{m \to \infty} \liminf_{n \to \infty} \max(\Psi(x_m, x_n), 0) = 0$ in $[0, \infty]$. -/
def HasZeroIteratedLiminfOn (D : Set H) (Ψ : H → H → ℝ) : Prop :=
  ∀ x : ℕ → H, (∀ n, x n ∈ D) →
    Filter.liminf (fun m ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Ψ (x m) (x n))) atTop) atTop = 0

/-- Function-level definitional equality for `Dynamics.Semigroup.HasZeroIteratedLiminfOn`. -/
lemma hasZeroIteratedLiminfOn_def :
    HasZeroIteratedLiminfOn (H := H) =
      fun D Ψ ↦ ∀ x : ℕ → H, (∀ n, x n ∈ D) →
        Filter.liminf (fun m ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Ψ (x m) (x n))) atTop)
          atTop = 0 :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.HasZeroIteratedLiminfOn`. -/
@[simp, grind =]
lemma hasZeroIteratedLiminfOn_iff {D : Set H} {Ψ : H → H → ℝ} :
    HasZeroIteratedLiminfOn D Ψ ↔
      ∀ x : ℕ → H, (∀ n, x n ∈ D) →
        Filter.liminf (fun m ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Ψ (x m) (x n))) atTop)
          atTop = 0 :=
  Iff.rfl

/-- Every two-point functional $\Psi : H \to H \to \mathbb{R}$ has vanishing iterated lower limit on
the empty set $\emptyset \subseteq H$. -/
lemma hasZeroIteratedLiminfOn_empty (Ψ : H → H → ℝ) :
    HasZeroIteratedLiminfOn (∅ : Set H) Ψ :=
  fun _ hx ↦ (hx 0).elim

/-- Antitonicity of `Dynamics.Semigroup.HasZeroIteratedLiminfOn` in the domain subset: if $\Psi$ has
vanishing iterated lower limit on $D_2$ and $D_1 \subseteq D_2$, then $\Psi$ has vanishing iterated
lower limit on $D_1$. -/
lemma HasZeroIteratedLiminfOn.mono_set {D₁ D₂ : Set H} {Ψ : H → H → ℝ}
    (hΨ : HasZeroIteratedLiminfOn D₂ Ψ) (hsub : D₁ ⊆ D₂) :
    HasZeroIteratedLiminfOn D₁ Ψ :=
  fun x hx ↦ hΨ x fun n ↦ hsub (hx n)

/-- Pointwise comparison for `Dynamics.Semigroup.HasZeroIteratedLiminfOn`: if $\Psi_2$ has vanishing
iterated lower limit on $D$ and $\Psi_1(x, y) \le \Psi_2(x, y)$ for all $x, y \in D$, then $\Psi_1$
has vanishing iterated lower limit on $D$. -/
lemma HasZeroIteratedLiminfOn.mono {D : Set H} {Ψ₁ Ψ₂ : H → H → ℝ}
    (hΨ : HasZeroIteratedLiminfOn D Ψ₂) (hle : ∀ x ∈ D, ∀ y ∈ D, Ψ₁ x y ≤ Ψ₂ x y) :
    HasZeroIteratedLiminfOn D Ψ₁ := by
  intro x hx
  refine le_antisymm ?_ zero_le
  rw [← hΨ x hx]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun m ↦ ?_)
  exact Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
    ENNReal.ofReal_le_ofReal (hle (x m) (hx m) (x n) (hx n)))

/-- If $\Psi : H \to H \to \mathbb{R}$ has vanishing iterated lower limit on $D \subseteq H$, then
for every sequence $x : \mathbb{N} \to H$ in $D$ and every $\delta > 0$ there exist indices $m < n$
such that $\Psi(x_m, x_n) < \delta$. -/
lemma exists_lt_of_hasZeroIteratedLiminfOn {D : Set H} {Ψ : H → H → ℝ}
    (hΨ : HasZeroIteratedLiminfOn D Ψ) {x : ℕ → H} (hx : ∀ n, x n ∈ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m n : ℕ, m < n ∧ Ψ (x m) (x n) < δ := by
  have h1 : Filter.liminf (fun m ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Ψ (x m) (x n))) atTop)
      atTop < ENNReal.ofReal (δ / 2) := by
    rw [hΨ x hx]
    exact ENNReal.ofReal_pos.mpr (half_pos hδ)
  have h2 := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) h1
  rw [Filter.frequently_atTop] at h2
  rcases h2 0 with ⟨m, -, hm⟩
  have h3 := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hm
  rw [Filter.frequently_atTop] at h3
  rcases h3 (m + 1) with ⟨n, hmn, hn⟩
  refine ⟨m, n, hmn, ?_⟩
  by_contra hge
  push Not at hge
  have hle : ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal (Ψ (x m) (x n)) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact not_lt_of_ge hle hn

/-- Concrete witness: the identically zero functional $\Psi \equiv 0$ has vanishing iterated lower
limit on any subset $D \subseteq H$. -/
lemma hasZeroIteratedLiminfOn_const_zero (D : Set H) :
    HasZeroIteratedLiminfOn D (fun (_ _ : H) ↦ (0 : ℝ)) := by
  rintro - -
  simp

/-- Concrete non-tautology witness: the constant functional $\Psi \equiv 1$ does not have vanishing
iterated lower limit on any nonempty subset $D \subseteq H$. -/
lemma not_hasZeroIteratedLiminfOn_const_one {D : Set H} (hD : D.Nonempty) :
    ¬ HasZeroIteratedLiminfOn D (fun (_ _ : H) ↦ (1 : ℝ)) := by
  rcases hD with ⟨x₀, hx₀⟩
  intro h
  rcases exists_lt_of_hasZeroIteratedLiminfOn h (fun _ ↦ hx₀) one_pos with ⟨_, _, -, hlt⟩
  exact lt_irrefl (1 : ℝ) hlt

end IteratedLiminf

/-! ### $\Psi$-contractive functionals and the Khanmamedov–Chueshov–Lasiecka $\Psi$-criterion -/

section PsiCriterion

open Set Filter Topology Bornology Metric

variable {H : Type*} [PseudoMetricSpace H]

/-- A two-point functional $\Psi : H \to H \to \mathbb{R}$ on a pseudometric space $H$ is a
$\Psi$-contractive functional if for every bounded sequence $\{x_n\}_{n \in \mathbb{N}}$ in $H$,
$\liminf_{m \to \infty} \liminf_{n \to \infty} \max(\Psi(x_m, x_n), 0) = 0$ in $[0, \infty]$. -/
def IsPsiContractiveFunctional (Ψ : H → H → ℝ) : Prop :=
  ∀ x : ℕ → H, IsBounded (range x) →
    Filter.liminf (fun m ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Ψ (x m) (x n))) atTop) atTop = 0

/-- Function-level definitional equality for `Dynamics.Semigroup.IsPsiContractiveFunctional`. -/
lemma isPsiContractiveFunctional_def :
    IsPsiContractiveFunctional (H := H) =
      fun Ψ ↦ ∀ x : ℕ → H, IsBounded (range x) →
        Filter.liminf (fun m ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Ψ (x m) (x n))) atTop)
          atTop = 0 :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsPsiContractiveFunctional`. -/
@[simp, grind =]
lemma isPsiContractiveFunctional_iff {Ψ : H → H → ℝ} :
    IsPsiContractiveFunctional Ψ ↔
      ∀ x : ℕ → H, IsBounded (range x) →
        Filter.liminf (fun m ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Ψ (x m) (x n))) atTop)
          atTop = 0 :=
  Iff.rfl

/-- Every $\Psi$-contractive functional on $H$ has vanishing iterated lower limit on every bounded
subset $D \subseteq H$. -/
lemma IsPsiContractiveFunctional.hasZeroIteratedLiminfOn {Ψ : H → H → ℝ}
    (hΨ : IsPsiContractiveFunctional Ψ) {D : Set H} (hD_bdd : IsBounded D) :
    HasZeroIteratedLiminfOn D Ψ := by
  intro x hx
  refine hΨ x (hD_bdd.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact hx n

/-- Pointwise comparison for `Dynamics.Semigroup.IsPsiContractiveFunctional`: if $\Psi_2$ is
$\Psi$-contractive on $H$ and $\Psi_1(x, y) \le \Psi_2(x, y)$ for all $x, y \in H$, then $\Psi_1$ is
$\Psi$-contractive on $H$. -/
lemma IsPsiContractiveFunctional.mono {Ψ₁ Ψ₂ : H → H → ℝ}
    (hΨ : IsPsiContractiveFunctional Ψ₂) (hle : ∀ x y : H, Ψ₁ x y ≤ Ψ₂ x y) :
    IsPsiContractiveFunctional Ψ₁ :=
  fun x hx ↦
    ((hΨ.hasZeroIteratedLiminfOn hx).mono fun u _ v _ ↦ hle u v) x mem_range_self

/-- A family $S : \mathbb{R} \to H \to H$ on a pseudometric space $H$ satisfies the
Khanmamedov–Chueshov–Lasiecka $\Psi$-criterion if for every bounded forward invariant subset
$D \subseteq H$ and every $\varepsilon > 0$ there exist $T \ge 0$ and a functional
$\Psi : H \to H \to \mathbb{R}$ with vanishing iterated lower limit on $D$ such that
$d(S_T y_1, S_T y_2) \le \varepsilon + \Psi(y_1, y_2)$ for all $y_1, y_2 \in D$. -/
def SatisfiesPsiCriterion (S : ℝ → H → H) : Prop :=
  ∀ D : Set H, IsBounded D → IsForwardInvariant S D →
    ∀ ε > 0, ∃ T ≥ 0, ∃ Ψ : H → H → ℝ, HasZeroIteratedLiminfOn D Ψ ∧
      ∀ y₁ ∈ D, ∀ y₂ ∈ D, dist (S T y₁) (S T y₂) ≤ ε + Ψ y₁ y₂

/-- Function-level definitional equality for `Dynamics.Semigroup.SatisfiesPsiCriterion`. -/
lemma satisfiesPsiCriterion_def :
    SatisfiesPsiCriterion (H := H) =
      fun S ↦ ∀ D : Set H, IsBounded D → IsForwardInvariant S D →
        ∀ ε > 0, ∃ T ≥ 0, ∃ Ψ : H → H → ℝ, HasZeroIteratedLiminfOn D Ψ ∧
          ∀ y₁ ∈ D, ∀ y₂ ∈ D, dist (S T y₁) (S T y₂) ≤ ε + Ψ y₁ y₂ :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.SatisfiesPsiCriterion`. -/
@[simp, grind =]
lemma satisfiesPsiCriterion_iff {S : ℝ → H → H} :
    SatisfiesPsiCriterion S ↔
      ∀ D : Set H, IsBounded D → IsForwardInvariant S D →
        ∀ ε > 0, ∃ T ≥ 0, ∃ Ψ : H → H → ℝ, HasZeroIteratedLiminfOn D Ψ ∧
          ∀ y₁ ∈ D, ∀ y₂ ∈ D, dist (S T y₁) (S T y₂) ≤ ε + Ψ y₁ y₂ :=
  Iff.rfl

/-- Any family $S : \mathbb{R} \to H \to H$ satisfying the two-point contraction estimate with
global $\Psi$-contractive functionals satisfies `Dynamics.Semigroup.SatisfiesPsiCriterion`. -/
lemma satisfiesPsiCriterion_of_isPsiContractiveFunctional {S : ℝ → H → H}
    (h_psi : ∀ D : Set H, IsBounded D → IsForwardInvariant S D →
      ∀ ε > 0, ∃ T ≥ 0, ∃ Ψ : H → H → ℝ, IsPsiContractiveFunctional Ψ ∧
        ∀ y₁ ∈ D, ∀ y₂ ∈ D, dist (S T y₁) (S T y₂) ≤ ε + Ψ y₁ y₂) :
    SatisfiesPsiCriterion S := by
  intro D hD_bdd hD_inv ε hε
  rcases h_psi D hD_bdd hD_inv ε hε with ⟨T, hT_nonneg, Ψ, hΨ, h_est⟩
  exact ⟨T, hT_nonneg, Ψ, hΨ.hasZeroIteratedLiminfOn hD_bdd, h_est⟩

/-- If $d(S_T y_1, S_T y_2) \le \varepsilon + \Psi(y_1, y_2)$ holds on $D$ for $\varepsilon > 0$ and
a functional $\Psi$ with vanishing iterated lower limit on $D$, then $S_T(D)$ can be covered by
finitely many open balls of radius $3\varepsilon$. -/
lemma exists_finite_cover_of_hasZeroIteratedLiminfOn {S : ℝ → H → H} {D : Set H}
    {T ε : ℝ} (hε : 0 < ε) {Ψ : H → H → ℝ}
    (hΨ : HasZeroIteratedLiminfOn D Ψ)
    (h_est : ∀ y₁ ∈ D, ∀ y₂ ∈ D, dist (S T y₁) (S T y₂) ≤ ε + Ψ y₁ y₂) :
    ∃ F : Set H, F.Finite ∧ S T '' D ⊆ ⋃ w ∈ F, Metric.ball w (3 * ε) := by
  by_contra h_no_cover
  push Not at h_no_cover
  have h_next : ∀ s : List H, ∃ y ∈ D, ∀ w ∈ s, 3 * ε ≤ dist (S T y) (S T w) := by
    intro s
    have h_not := h_no_cover {z | z ∈ s.map (S T)} (List.finite_toSet _)
    rw [not_subset] at h_not
    rcases h_not with ⟨_, ⟨y, hyD, rfl⟩, hz_not⟩
    refine ⟨y, hyD, fun w hw ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hz_not (mem_biUnion (List.mem_map_of_mem hw) hlt)
  choose next hnext_D hnext_dist using h_next
  let seqList : ℕ → List H := fun n ↦ Nat.rec [] (fun _ l ↦ next l :: l) n
  let y : ℕ → H := fun n ↦ next (seqList n)
  have hy_mem_list : ∀ {m n : ℕ}, m < n → y m ∈ seqList n := by
    intro m n hmn
    induction n with
    | zero => exact (Nat.not_lt_zero m hmn).elim
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  rcases exists_lt_of_hasZeroIteratedLiminfOn hΨ (fun n ↦ hnext_D (seqList n)) hε with
    ⟨m, n, hmn, hΨ_lt⟩
  have h1 : 3 * ε ≤ dist (S T (y n)) (S T (y m)) :=
    hnext_dist (seqList n) (y m) (hy_mem_list hmn)
  have h2 : dist (S T (y m)) (S T (y n)) ≤ ε + Ψ (y m) (y n) :=
    h_est (y m) (hnext_D (seqList m)) (y n) (hnext_D (seqList n))
  rw [dist_comm] at h1
  linarith

/-- Under the $\Psi$-estimate on a forward invariant subset $D$ of a continuous semigroup $S$, every
asymptotic trajectory $\{S_{t_n} x_n\}_{n \in \mathbb{N}}$ with $t_n \to +\infty$ and $x_n \in D$
has a totally bounded range in $H$. -/
lemma totallyBounded_range_orbit_of_hasZeroIteratedLiminfOn {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) {D : Set H} (hD_inv : IsForwardInvariant S D)
    (h_psi : ∀ ε > 0, ∃ T ≥ 0, ∃ Ψ : H → H → ℝ, HasZeroIteratedLiminfOn D Ψ ∧
      ∀ y₁ ∈ D, ∀ y₂ ∈ D, dist (S T y₁) (S T y₂) ≤ ε + Ψ y₁ y₂)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {x : ℕ → H} (hx : ∀ n, x n ∈ D) :
    TotallyBounded (range (fun n ↦ S (t n) (x n))) := by
  rw [Metric.totallyBounded_iff]
  intro r hr
  have hε : 0 < r / 3 := by positivity
  rcases h_psi (r / 3) hε with ⟨T, hT_nonneg, Ψ, hΨ, h_est⟩
  rcases exists_finite_cover_of_hasZeroIteratedLiminfOn hε hΨ h_est with ⟨F, hF_fin, hF_cover⟩
  rcases (tendsto_atTop.mp ht T).exists_forall_of_atTop with ⟨N, hN⟩
  let G : Set H := (fun n ↦ S (t n) (x n)) '' {n : ℕ | n < N}
  have hG_fin : G.Finite := (finite_lt_nat N).image _
  refine ⟨F ∪ G, hF_fin.union hG_fin, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn_lt | hn_ge
  · refine mem_biUnion (Or.inr ⟨n, hn_lt, rfl⟩) ?_
    exact Metric.mem_ball_self hr
  · have ht_ge : T ≤ t n := hN n hn_ge
    have h_sub_nonneg : 0 ≤ t n - T := sub_nonneg.mpr ht_ge
    have h_split : S (t n) (x n) = S T (S (t n - T) (x n)) := by
      rw [← hS.map_add hT_nonneg h_sub_nonneg, add_sub_cancel]
    have h_mem_img : S (t n) (x n) ∈ S T '' D := by
      rw [h_split]
      exact ⟨S (t n - T) (x n), IsForwardInvariant.mem_of_mem hD_inv h_sub_nonneg (hx n), rfl⟩
    have h_cov := hF_cover h_mem_img
    have hr_eq : 3 * (r / 3) = r := by ring
    rw [hr_eq] at h_cov
    rcases mem_iUnion₂.mp h_cov with ⟨w, hwF, hw_ball⟩
    exact mem_biUnion (Or.inl hwF) hw_ball

/-- **Khanmamedov–Chueshov–Lasiecka $\Psi$-criterion for asymptotic smoothness**: any continuous
dynamical semigroup $(S_t, H)$ on a complete pseudometric space $H$ satisfying the $\Psi$-criterion
is asymptotically smooth. -/
theorem isAsymptoticallySmooth_of_satisfiesPsiCriterion [CompleteSpace H] {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) (h_psi : SatisfiesPsiCriterion S) :
    IsAsymptoticallySmooth S := by
  rw [isAsymptoticallySmooth_iff]
  intro D hD_bdd hD_inv
  have h_seq : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ (x : ℕ → H), (∀ n, x n ∈ D) →
      ∃ a : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ S (t (φ n)) (x (φ n))) atTop (𝓝 a) := by
    intro t ht x hx
    have h_tb : TotallyBounded (range (fun n ↦ S (t n) (x n))) :=
      totallyBounded_range_orbit_of_hasZeroIteratedLiminfOn hS hD_inv
        (satisfiesPsiCriterion_iff.mp h_psi D hD_bdd hD_inv) ht hx
    have h_compact : IsCompact (closure (range (fun n ↦ S (t n) (x n)))) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨h_tb.closure, isClosed_closure.isComplete⟩
    rcases h_compact.isSeqCompact (fun n ↦ subset_closure (mem_range_self n)) with
      ⟨a, -, φ, hφ_mono, hφ_tendsto⟩
    exact ⟨a, φ, hφ_mono, hφ_tendsto⟩
  exact ⟨omegaLimit atTop S D, isCompact_omegaLimit_of_seq_compact h_seq,
    omegaLimit_subset_closure_of_isForwardInvariant hD_inv,
    uniformlyAttracts_omegaLimit_of_seq_compact h_seq⟩

/-- **Khanmamedov–Chueshov–Lasiecka $\Psi$-criterion for asymptotic smoothness** (global
$\Psi$-contractive functional formulation): if $(S_t, H)$ is a continuous semigroup on a complete
pseudometric space $H$ and for every bounded forward invariant set $D \subseteq H$ and every
$\varepsilon > 0$ there exist $T \ge 0$ and a $\Psi$-contractive functional $\Psi$ on $H$ such that
$d(S_T y_1, S_T y_2) \le \varepsilon + \Psi(y_1, y_2)$ for all $y_1, y_2 \in D$, then $(S_t, H)$ is
asymptotically smooth. -/
theorem isAsymptoticallySmooth_of_isPsiContractiveFunctional [CompleteSpace H] {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S)
    (h_psi : ∀ D : Set H, IsBounded D → IsForwardInvariant S D →
      ∀ ε > 0, ∃ T ≥ 0, ∃ Ψ : H → H → ℝ, IsPsiContractiveFunctional Ψ ∧
        ∀ y₁ ∈ D, ∀ y₂ ∈ D, dist (S T y₁) (S T y₂) ≤ ε + Ψ y₁ y₂) :
    IsAsymptoticallySmooth S :=
  isAsymptoticallySmooth_of_satisfiesPsiCriterion hS
    (satisfiesPsiCriterion_of_isPsiContractiveFunctional h_psi)

/-- If a pseudometric space $H$ contains a bounded subset $D$ that is not totally bounded, then the
identity semigroup $S_t = \mathrm{id}_H$ does not satisfy the $\Psi$-criterion. -/
theorem not_satisfiesPsiCriterion_id_of_not_totallyBounded {D : Set H}
    (hD_bdd : IsBounded D) (hD_ntb : ¬ TotallyBounded D) :
    ¬ SatisfiesPsiCriterion (fun _ : ℝ ↦ (id : H → H)) := by
  intro h_psi
  refine hD_ntb (Metric.totallyBounded_iff.mpr fun r hr ↦ ?_)
  have hε : 0 < r / 3 := by positivity
  have hD_inv : IsForwardInvariant (fun _ : ℝ ↦ (id : H → H)) D :=
    isForwardInvariant_iff_image_subset.mpr fun _ _ ↦ by simp
  rcases satisfiesPsiCriterion_iff.mp h_psi D hD_bdd hD_inv (r / 3) hε with ⟨T, -, Ψ, hΨ, h_est⟩
  rcases exists_finite_cover_of_hasZeroIteratedLiminfOn
      (S := fun _ : ℝ ↦ (id : H → H)) (T := T) hε hΨ h_est with ⟨F, hF_fin, hF_cov⟩
  refine ⟨F, hF_fin, ?_⟩
  have h_eq : 3 * (r / 3) = r := by ring
  simpa [h_eq] using hF_cov

/-- If a pseudometric space $H$ contains a bounded subset $D$ that is not totally bounded, then the
identity semigroup $S_t = \mathrm{id}_H$ is not asymptotically smooth. -/
theorem not_isAsymptoticallySmooth_id_of_not_totallyBounded {D : Set H}
    (hD_bdd : IsBounded D) (hD_ntb : ¬ TotallyBounded D) :
    ¬ IsAsymptoticallySmooth (fun _ : ℝ ↦ (id : H → H)) := by
  intro h_smooth
  have hD_inv : IsForwardInvariant (fun _ : ℝ ↦ (id : H → H)) D :=
    isForwardInvariant_iff_image_subset.mpr fun _ _ ↦ by simp
  rcases isAsymptoticallySmooth_iff.mp h_smooth D hD_bdd hD_inv with ⟨K, hK_compact, -, hK_attr⟩
  have h_zero : hausdorffESemidist D K = 0 := by
    have h_tendsto : Tendsto (fun _ : ℝ ↦ hausdorffESemidist D K) atTop (𝓝 0) := by
      simpa using uniformlyAttracts_iff.mp hK_attr
    exact tendsto_const_nhds_iff.mp h_tendsto
  have hD_sub : D ⊆ closure K := hausdorffESemidist_eq_zero_iff_subset_closure.mp h_zero
  exact hD_ntb ((TotallyBounded.closure hK_compact.totallyBounded).subset hD_sub)

/-- On any compact subset $K$ of a pseudometric space $H$, the distance functional
$\Psi(x, y) = d(x, y)$ has vanishing iterated lower limit on $K$. -/
theorem _root_.IsCompact.hasZeroIteratedLiminfOn_dist {K : Set H} (hK : IsCompact K) :
    HasZeroIteratedLiminfOn K (fun x y : H ↦ dist x y) := by
  intro x hx
  rcases hK.isSeqCompact hx with ⟨a, -, φ, hφ_mono, hφ_lim⟩
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp hφ_lim) ((ε : ℝ) / 2) (half_pos hε_real))
    with ⟨N, hN⟩
  refine Filter.liminf_le_of_frequently_le' ?_
  rw [Filter.frequently_atTop]
  intro M
  let k₀ := max M N
  refine ⟨φ k₀, (le_max_left M N).trans (hφ_mono.id_le k₀), ?_⟩
  refine Filter.liminf_le_of_frequently_le' ?_
  rw [Filter.frequently_atTop]
  intro M'
  let k₁ := max M' N
  refine ⟨φ k₁, (le_max_left M' N).trans (hφ_mono.id_le k₁), ?_⟩
  have h_dist : dist (x (φ k₀)) (x (φ k₁)) ≤ (ε : ℝ) := by
    have h₀ := hN k₀ (le_max_right M N)
    have h₁ := hN k₁ (le_max_right M' N)
    calc
      dist (x (φ k₀)) (x (φ k₁)) ≤ dist (x (φ k₀)) a + dist (x (φ k₁)) a :=
        dist_triangle_right _ _ _
      _ ≤ (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_le_add h₀.le h₁.le
      _ = (ε : ℝ) := add_halves _
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h_dist

/-- On any proper pseudometric space $H$, the distance functional $\Psi(x, y) = d(x, y)$ is a
$\Psi$-contractive functional. -/
theorem isPsiContractiveFunctional_dist [ProperSpace H] :
    IsPsiContractiveFunctional (fun x y : H ↦ dist x y) := by
  intro x hx
  exact hx.isCompact_closure.hasZeroIteratedLiminfOn_dist x fun n ↦
    subset_closure (mem_range_self n)

/-- Concrete witness: the identically zero functional $\Psi \equiv 0$ is $\Psi$-contractive on any
pseudometric space $H$. -/
theorem isPsiContractiveFunctional_const_zero :
    IsPsiContractiveFunctional (fun (_ _ : H) ↦ (0 : ℝ)) := by
  rintro x -
  exact hasZeroIteratedLiminfOn_const_zero (range x) x mem_range_self

/-- Concrete non-tautology witness: the constant functional $\Psi \equiv 1$ is not
$\Psi$-contractive on any nonempty pseudometric space $H$. -/
theorem not_isPsiContractiveFunctional_const_one [Nonempty H] :
    ¬ IsPsiContractiveFunctional (fun (_ _ : H) ↦ (1 : ℝ)) := by
  obtain ⟨x₀⟩ := ‹Nonempty H›
  intro h
  exact not_hasZeroIteratedLiminfOn_const_one (singleton_nonempty x₀)
    (h.hasZeroIteratedLiminfOn isBounded_singleton)

end PsiCriterion

/-! ### Concrete proper-metric, contraction-flow, and $\ell^\infty$ witnesses -/

section ProperMetricWitness

/-- On any nontrivial proper metric space $H$ (such as $\mathbb{R}$), there exists a
$\Psi$-contractive functional $\Psi : H \to H \to \mathbb{R}$ that takes strictly positive values on
a pair of points (witnessed by the metric $\Psi(x, y) = d(x, y)$). -/
theorem exists_pos_isPsiContractiveFunctional {H : Type*} [MetricSpace H] [ProperSpace H]
    [Nontrivial H] :
    ∃ Ψ : H → H → ℝ, (∃ x y : H, 0 < Ψ x y) ∧ IsPsiContractiveFunctional Ψ := by
  rcases exists_pair_ne H with ⟨x, y, hxy⟩
  exact ⟨dist, ⟨x, y, dist_pos.mpr hxy⟩, isPsiContractiveFunctional_dist⟩

end ProperMetricWitness

section ExpContractionWitness

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Concrete witness: for every $\gamma > 0$, the linear exponential contraction semigroup
$S_\gamma(t)(x) = e^{-\gamma t} x$ on a real normed space $E$ satisfies the
Khanmamedov–Chueshov–Lasiecka $\Psi$-criterion with $\Psi \equiv 0$. -/
theorem satisfiesPsiCriterion_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    SatisfiesPsiCriterion (expContractionFlow (E := E) γ) := by
  rw [satisfiesPsiCriterion_iff]
  rintro D hD_bdd - ε hε
  rcases hD_bdd.subset_closedBall 0 with ⟨R, hR⟩
  have h_tendsto := tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ (2 * max R 0)
  rcases Filter.eventually_atTop.mp ((tendsto_order.mp h_tendsto).2 ε hε) with ⟨T₀, hT₀⟩
  let T := max T₀ 0
  refine ⟨T, le_max_right T₀ 0, fun _ _ ↦ 0, hasZeroIteratedLiminfOn_const_zero D,
    fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [add_zero, dist_expContractionFlow]
  have hy₁R : ‖y₁‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hy₁)).trans (le_max_left R 0)
  have hy₂R : ‖y₂‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hy₂)).trans (le_max_left R 0)
  have hdist : dist y₁ y₂ ≤ 2 * max R 0 := by
    calc
      dist y₁ y₂ ≤ ‖y₁‖ + ‖y₂‖ := dist_le_norm_add_norm y₁ y₂
      _ ≤ max R 0 + max R 0 := add_le_add hy₁R hy₂R
      _ = 2 * max R 0 := by ring
  calc
    Real.exp (-γ * T) * dist y₁ y₂ ≤ Real.exp (-γ * T) * (2 * max R 0) :=
      mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le
    _ = 2 * max R 0 * Real.exp (-γ * T) := by ring
    _ ≤ ε := (hT₀ T (le_max_left T₀ 0)).le

end ExpContractionWitness

section LpCounterexample

open Bornology Metric
open scoped ENNReal

/-- In $\ell^\infty(\mathbb{N}, \mathbb{R})$, the distance between distinct standard unit basis
vectors $e_m$ and $e_n$ ($m < n$) is at least $1$. -/
lemma dist_lp_single_top_ge_one {m n : ℕ} (hmn : m < n) :
    (1 : ℝ) ≤ dist (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m 1)
      (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n 1) := by
  rw [dist_eq_norm]
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m 1 - lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n 1) m
  simpa [lp.single_apply, hmn.ne] using hle

/-- In $\ell^\infty(\mathbb{N}, \mathbb{R})$, every standard unit basis vector $e_n$ lies in the
closed unit ball. -/
lemma norm_lp_single_top_le_one (n : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n 1‖ ≤ 1 := by
  rw [lp.norm_single ENNReal.zero_lt_top, norm_one]

/-- Unconditional infinite-dimensional counterexample: on the Banach space
$\ell^\infty(\mathbb{N}, \mathbb{R})$, the stationary continuous semigroup $S_0(t) = \mathrm{id}$
does not satisfy the $\Psi$-criterion. -/
theorem not_satisfiesPsiCriterion_expContractionFlow_zero_lp :
    ¬ SatisfiesPsiCriterion (expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) 0) := by
  intro h_psi
  let D : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := Metric.closedBall 0 1
  have hD_bdd : IsBounded D := isBounded_closedBall
  have hD_inv : IsForwardInvariant (expContractionFlow 0) D :=
    isForwardInvariant_closedBall_expContractionFlow le_rfl 1
  rcases satisfiesPsiCriterion_iff.mp h_psi D hD_bdd hD_inv (1 / 2) (by positivity) with
    ⟨T, -, Ψ, hΨ, h_est⟩
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n 1
  have he_D : ∀ n, e n ∈ D := fun n ↦
    mem_closedBall_zero_iff.mpr (norm_lp_single_top_le_one n)
  rcases exists_lt_of_hasZeroIteratedLiminfOn hΨ he_D (by positivity : (0 : ℝ) < 1 / 2) with
    ⟨m, n, hmn, hΨ_lt⟩
  have h1 : (1 : ℝ) ≤ dist (e m) (e n) := dist_lp_single_top_ge_one hmn
  have h2 : dist (expContractionFlow 0 T (e m)) (expContractionFlow 0 T (e n)) ≤
      1 / 2 + Ψ (e m) (e n) := h_est (e m) (he_D m) (e n) (he_D n)
  rw [dist_expContractionFlow, neg_zero, zero_mul, Real.exp_zero, one_mul] at h2
  linarith

end LpCounterexample

end Dynamics.Semigroup
