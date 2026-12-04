module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Analysis.InnerProductSpace.MoreauConeDecomposition

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Polar Cone and Basic Properties -/

/-- The polar cone `K° = {y : H | ∀ x ∈ K, ⟪x, y⟫ ≤ 0}` of a convex cone `K` in a real
inner product space. -/
def polarCone (K : ConvexCone ℝ H) : ConvexCone ℝ H where
  carrier := {y : H | ∀ x ∈ K, ⟪x, y⟫ ≤ 0}
  smul_mem' := by
    intro c hc y hy x hx
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (hy x hx)
  add_mem' := by
    intro y₁ hy₁ y₂ hy₂ x hx
    rw [inner_add_right]
    exact add_nonpos (hy₁ x hx) (hy₂ x hx)

/-- Membership characterization for the polar cone. -/
lemma mem_polarCone_iff (K : ConvexCone ℝ H) (y : H) :
    y ∈ polarCone K ↔ ∀ x ∈ K, ⟪x, y⟫ ≤ 0 :=
  Iff.rfl

/-- Zero always belongs to the polar cone. -/
lemma zero_mem_polarCone (K : ConvexCone ℝ H) : (0 : H) ∈ polarCone K := by
  intro x _
  simp

/-- The polar cone is always nonempty (as it contains `0`). -/
lemma polarCone_nonempty (K : ConvexCone ℝ H) : (polarCone K : Set H).Nonempty :=
  ⟨0, zero_mem_polarCone K⟩

/-- The polar cone is closed in `H`. -/
theorem isClosed_polarCone (K : ConvexCone ℝ H) : IsClosed (polarCone K : Set H) := by
  have h : (polarCone K : Set H) = ⋂ x ∈ (K : Set H), {y : H | ⟪x, y⟫ ≤ 0} := by
    ext y
    simp [mem_polarCone_iff]
  rw [h]
  refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / (‖x‖ + 1), div_pos hε (by positivity), fun z hz => ?_⟩
  rw [dist_eq_norm, ← inner_sub_right]
  calc ‖⟪x, z - y⟫‖ ≤ ‖x‖ * ‖z - y‖ := norm_inner_le_norm x (z - y)
    _ ≤ (‖x‖ + 1) * ‖z - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖x‖ + 1) * (ε / (‖x‖ + 1)) := by
      rw [← dist_eq_norm]
      exact mul_lt_mul_of_pos_left hz (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Taking polar cones is order-reversing. -/
lemma polarCone_antitone {K₁ K₂ : ConvexCone ℝ H} (h : K₁ ≤ K₂) :
    polarCone K₂ ≤ polarCone K₁ := by
  intro y hy x hx
  exact hy x (h hx)

/-- Every convex cone is contained in its bipolar cone `(K°)°`. -/
lemma le_bipolarCone (K : ConvexCone ℝ H) : K ≤ polarCone (polarCone K) := by
  intro x hx y hy
  rw [real_inner_comm]
  exact hy x hx

/-- A nonempty closed convex cone contains `0`. -/
lemma zero_mem_of_isClosed_nonempty (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) :
    (0 : H) ∈ K := by
  obtain ⟨x, hx⟩ := hne
  have htend :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • x) Filter.atTop (nhds ((0 : ℝ) • x)) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul_const x
  rw [zero_smul] at htend
  refine hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  exact K.smul_mem (by positivity) hx

/-- If `0 ∈ K`, then `K` is closed under scaling by any nonnegative real number. -/
lemma smul_mem_of_nonneg_of_zero_mem (K : ConvexCone ℝ H) (h0 : (0 : H) ∈ K)
    {c : ℝ} (hc : 0 ≤ c) {x : H} (hx : x ∈ K) : c • x ∈ K := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa using h0
  · exact K.smul_mem hpos hx

/-- The underlying set of a real convex cone is convex. -/
lemma convex_coe (K : ConvexCone ℝ H) : Convex ℝ (K : Set H) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_smul, zero_add]
    have hb1 : b = 1 := by linarith
    rw [hb1, one_smul]
    exact hy
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rw [zero_smul, add_zero]
      have ha1 : a = 1 := by linarith
      rw [ha1, one_smul]
      exact hx
    · exact K.add_mem (K.smul_mem ha_pos hx) (K.smul_mem hb_pos hy)

/-! ### Metric Projection onto a Closed Nonempty Convex Cone -/

section Hilbert

variable [CompleteSpace H]

/-- Existence of a metric projection onto a nonempty closed convex cone in a Hilbert space. -/
lemma exists_coneProjection (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    ∃ v ∈ (K : Set H), ‖x - v‖ = ⨅ w : (K : Set H), ‖x - w‖
        := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete (convex_coe K) x

/-- The metric projection `P_K(x)` of `x ∈ H` onto a nonempty closed convex cone `K`. -/
noncomputable def coneProjection (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) : H :=
  Classical.choose (exists_coneProjection K hne hclosed x)

/-- The metric projection `P_K(x)` belongs to `K`. -/
lemma coneProjection_mem (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    coneProjection K hne hclosed x ∈ K :=
  (Classical.choose_spec (exists_coneProjection K hne hclosed x)).1

/-- The metric projection `P_K(x)` attains the distance from `x` to `K`. -/
lemma norm_sub_coneProjection_eq_iInf (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    ‖x - coneProjection K hne hclosed x‖ = ⨅ w : (K : Set H), ‖x - w‖ :=
  (Classical.choose_spec (exists_coneProjection K hne hclosed x)).2

/-- Variational inequality satisfied by the metric projection onto a convex cone. -/
lemma coneProjection_inner_sub_le_zero (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    ∀ w ∈ K, ⟪x - coneProjection K hne hclosed x, w - coneProjection K hne hclosed x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero (convex_coe K) (coneProjection_mem K hne hclosed x)).mp
    (norm_sub_coneProjection_eq_iInf K hne hclosed x)

omit [CompleteSpace H] in
/-- Equivalence between the variational inequality for a convex cone containing `0` and the
Moreau cone optimality conditions `x - v ∈ K°` and `⟪v, x - v⟫ = 0`. -/
lemma variational_iff_cone_conditions (K : ConvexCone ℝ H) (h0 : (0 : H) ∈ K)
    {x v : H} (hv : v ∈ K) :
    (∀ w ∈ K, ⟪x - v, w - v⟫ ≤ 0) ↔ (x - v ∈ polarCone K ∧ ⟪v, x - v⟫ = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u hu
      have h1 := h (v + u) (K.add_mem hv hu)
      rw [add_sub_cancel_left, real_inner_comm] at h1
      exact h1
    · have h1 := h 0 h0
      rw [zero_sub, inner_neg_right, real_inner_comm] at h1
      have h2 := h (v + v) (K.add_mem hv hv)
      rw [add_sub_cancel_left, real_inner_comm] at h2
      linarith
  · rintro ⟨hpol, horth⟩ w hw
    have h1 : ⟪x - v, w⟫ ≤ 0 := by
      rw [real_inner_comm]
      exact hpol w hw
    have h2 : ⟪x - v, v⟫ = 0 := by
      rw [real_inner_comm]
      exact horth
    rw [inner_sub_right, h2, sub_zero]
    exact h1

/-- The residual `x - P_K(x)` lies in the polar cone `K°`. -/
lemma sub_coneProjection_mem_polarCone (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    x - coneProjection K hne hclosed x ∈ polarCone K :=
  ((variational_iff_cone_conditions K (zero_mem_of_isClosed_nonempty K hne hclosed)
    (coneProjection_mem K hne hclosed x)).mp
    (coneProjection_inner_sub_le_zero K hne hclosed x)).1

/-- The projection `P_K(x)` is orthogonal to the residual `x - P_K(x)`. -/
lemma inner_coneProjection_sub_eq_zero (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    ⟪coneProjection K hne hclosed x, x - coneProjection K hne hclosed x⟫ = 0 :=
  ((variational_iff_cone_conditions K (zero_mem_of_isClosed_nonempty K hne hclosed)
      (coneProjection_mem K hne hclosed x)).mp
    (coneProjection_inner_sub_le_zero K hne hclosed x)).2

/-- Any `v ∈ K` with `x - v ∈ K°` and `⟪v, x - v⟫ = 0` must equal `P_K(x)`. -/
lemma eq_coneProjection_of_cone_conditions (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) {x v : H}
    (hv : v ∈ K) (hpol : x - v ∈ polarCone K) (horth : ⟪v, x - v⟫ = 0) :
    v = coneProjection K hne hclosed x := by
  set p := coneProjection K hne hclosed x
  have hp : p ∈ K := coneProjection_mem K hne hclosed x
  have hppol : x - p ∈ polarCone K := sub_coneProjection_mem_polarCone K hne hclosed x
  have hporth : ⟪p, x - p⟫ = 0 := inner_coneProjection_sub_eq_zero K hne hclosed x
  have h1 : ⟪p, x - v⟫ ≤ 0 := hpol p hp
  have h2 : ⟪v, x - p⟫ ≤ 0 := hppol v hv
  have hle : ⟪v - p, v - p⟫ ≤ 0 := by
    calc ⟪v - p, v - p⟫
        = ⟪v - p, (x - p) - (x - v)⟫ := congrArg (⟪v - p, ·⟫) (by abel)
      _ = ⟪v, x - p⟫ - ⟪p, x - p⟫ - (⟪v, x - v⟫ - ⟪p, x - v⟫) := by
          rw [inner_sub_right, inner_sub_left, inner_sub_left]
      _ ≤ 0 := by linarith
  have h0 : ⟪v - p, v - p⟫ = 0 := le_antisymm hle real_inner_self_nonneg
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Characterization of the metric projection onto a closed nonempty convex cone:
`v = P_K(x)` if and only if `v ∈ K`, `x - v ∈ K°`, and `⟪v, x - v⟫ = 0`. -/
theorem coneProjection_iff (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) {x v : H} :
    v = coneProjection K hne hclosed x ↔
      v ∈ K ∧ x - v ∈ polarCone K ∧ ⟪v, x - v⟫ = 0 := by
  constructor
  · rintro rfl
    exact ⟨coneProjection_mem K hne hclosed x,
      sub_coneProjection_mem_polarCone K hne hclosed x,
      inner_coneProjection_sub_eq_zero K hne hclosed x⟩
  · rintro ⟨hv, hpol, horth⟩
    exact eq_coneProjection_of_cone_conditions K hne hclosed hv hpol horth

/-! ### Bipolar Theorem for Closed Convex Cones -/

/-- For a nonempty closed convex cone `K`, its bipolar cone `(K°)°` is contained in `K`. -/
lemma bipolarCone_le_of_isClosed_nonempty (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) :
    polarCone (polarCone K) ≤ K := by
  intro x hx
  set p := coneProjection K hne hclosed x
  have hp : p ∈ K := coneProjection_mem K hne hclosed x
  have hpol : x - p ∈ polarCone K := sub_coneProjection_mem_polarCone K hne hclosed x
  have horth : ⟪p, x - p⟫ = 0 := inner_coneProjection_sub_eq_zero K hne hclosed x
  have hle : ⟪x - p, x - p⟫ ≤ 0 := by
    rw [inner_sub_right, real_inner_comm p (x - p), horth, sub_zero]
    exact hx (x - p) hpol
  have heq : ⟪x - p, x - p⟫ = 0 := le_antisymm hle real_inner_self_nonneg
  have hxp : x = p := sub_eq_zero.mp (inner_self_eq_zero.mp heq)
  rwa [hxp]

/-- Bipolar theorem for closed convex cones in a real Hilbert space: `(K°)° = K`. -/
theorem bipolarCone_eq_self (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) :
    polarCone (polarCone K) = K
        := le_antisymm (bipolarCone_le_of_isClosed_nonempty K hne hclosed) (le_bipolarCone K)

/-! ### Moreau Orthogonal Cone Decomposition Theorem -/

/-- The projection onto the polar cone `K°` equals `x - P_K(x)`. -/
lemma coneProjection_polarCone_eq_sub (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x =
      x - coneProjection K hne hclosed x := by
  symm
  rw [coneProjection_iff]
  refine ⟨sub_coneProjection_mem_polarCone K hne hclosed x, ?_, ?_⟩
  · rw [sub_sub_cancel, bipolarCone_eq_self K hne hclosed]
    exact coneProjection_mem K hne hclosed x
  · rw [sub_sub_cancel, real_inner_comm]
    exact inner_coneProjection_sub_eq_zero K hne hclosed x

/-- Every `x ∈ H` decomposes as `P_K(x) + P_{K°}(x)`. -/
lemma coneProjection_add_coneProjection_polarCone (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    coneProjection K hne hclosed x +
      coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x = x := by
  rw [coneProjection_polarCone_eq_sub K hne hclosed x]
  abel

/-- The projections `P_K(x)` and `P_{K°}(x)` are orthogonal. -/
lemma inner_coneProjection_coneProjection_polarCone (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    ⟪coneProjection K hne hclosed x,
      coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x⟫ = 0 := by
  rw [coneProjection_polarCone_eq_sub K hne hclosed x]
  exact inner_coneProjection_sub_eq_zero K hne hclosed x

/-- Pythagorean identity for the Moreau cone decomposition:
`‖x‖^2 = ‖P_K(x)‖^2 + ‖P_{K°}(x)‖^2`. -/
theorem norm_sq_eq_norm_sq_coneProjection_add (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    ‖x‖ ^ 2 = ‖coneProjection K hne hclosed x‖ ^ 2 +
      ‖coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x‖ ^ 2 := by
  have hadd := coneProjection_add_coneProjection_polarCone K hne hclosed x
  have horth := inner_coneProjection_coneProjection_polarCone K hne hclosed x
  conv_lhs => rw [← hadd]
  rw [norm_add_sq_real, horth]
  ring

/-- Uniqueness of the Moreau orthogonal decomposition: any orthogonal decomposition
`x = x₁ + x₂` with `x₁ ∈ K` and `x₂ ∈ K°` must have `x₁ = P_K(x)` and `x₂ = P_{K°}(x)`. -/
lemma eq_coneProjections_of_orthogonal_decomposition (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H))
    {x x₁ x₂ : H} (h₁ : x₁ ∈ K) (h₂ : x₂ ∈ polarCone K)
    (horth : ⟪x₁, x₂⟫ = 0) (hsum : x₁ + x₂ = x) :
    x₁ = coneProjection K hne hclosed x ∧
      x₂ = coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x := by
  have hsub : x - x₁ = x₂ := by
    rw [← hsum]
    abel
  have hx₁ : x₁ = coneProjection K hne hclosed x :=
    eq_coneProjection_of_cone_conditions K hne hclosed h₁ (by rw [hsub]; exact h₂)
      (by rw [hsub]; exact horth)
  refine ⟨hx₁, ?_⟩
  rw [coneProjection_polarCone_eq_sub K hne hclosed x, ← hx₁, hsub]

/-- Moreau's Orthogonal Cone Decomposition Theorem: every `x ∈ H` admits a unique
decomposition `x = x₁ + x₂` with `x₁ ∈ K`, `x₂ ∈ K°`, and `⟪x₁, x₂⟫ = 0`; moreover
`x₁ = P_K(x)`, `x₂ = P_{K°}(x)`, and `‖x‖^2 = ‖x₁‖^2 + ‖x₂‖^2`. -/
theorem moreau_orthogonal_cone_decomposition (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    (∃! p : H × H, p.1 ∈ K ∧ p.2 ∈ polarCone K ∧ ⟪p.1, p.2⟫ = 0 ∧ p.1 + p.2 = x) ∧
      (∀ x₁ x₂ : H, x₁ ∈ K → x₂ ∈ polarCone K → ⟪x₁, x₂⟫ = 0 → x₁ + x₂ = x →
        x₁ = coneProjection K hne hclosed x ∧
        x₂ = coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x ∧
        ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · refine ⟨(coneProjection K hne hclosed x,
      coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x),
      ⟨coneProjection_mem K hne hclosed x,
        coneProjection_mem (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x,
        inner_coneProjection_coneProjection_polarCone K hne hclosed x,
        coneProjection_add_coneProjection_polarCone K hne hclosed x⟩, ?_⟩
    rintro ⟨x₁, x₂⟩ ⟨h₁, h₂, horth, hsum⟩
    have ⟨hx₁, hx₂⟩ := eq_coneProjections_of_orthogonal_decomposition K hne hclosed h₁ h₂ horth hsum
    exact Prod.ext hx₁ hx₂
  · intro x₁ x₂ h₁ h₂ horth hsum
    have ⟨hx₁, hx₂⟩ := eq_coneProjections_of_orthogonal_decomposition K hne hclosed h₁ h₂ horth hsum
    refine ⟨hx₁, hx₂, ?_⟩
    rw [hx₁, hx₂]
    exact norm_sq_eq_norm_sq_coneProjection_add K hne hclosed x

/-! ### Fixed Points, Positive Homogeneity, and Non-Expansiveness -/

/-- `P_K(x) = x` if and only if `x ∈ K`. -/
lemma coneProjection_eq_self_iff (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    coneProjection K hne hclosed x = x ↔ x ∈ K := by
  rw [eq_comm, coneProjection_iff]
  simp [zero_mem_polarCone]

/-- `P_K(x) = 0` if and only if `x ∈ K°`. -/
lemma coneProjection_eq_zero_iff (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    coneProjection K hne hclosed x = 0 ↔ x ∈ polarCone K := by
  rw [eq_comm, coneProjection_iff]
  simp [zero_mem_of_isClosed_nonempty K hne hclosed]

/-- The metric projection maps `0` to `0`. -/
lemma coneProjection_zero (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) :
    coneProjection K hne hclosed 0 = 0
        := (coneProjection_eq_zero_iff K hne hclosed 0).2 (zero_mem_polarCone K)

/-- The metric projection onto a closed convex cone is idempotent. -/
lemma coneProjection_idempotent (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x : H) :
    coneProjection K hne hclosed (coneProjection K hne hclosed x) =
      coneProjection K hne hclosed x
          := (coneProjection_eq_self_iff K hne hclosed _).2 (coneProjection_mem K hne hclosed x)

/-- Positive homogeneity of `P_K`: for `c ≥ 0`, `P_K(c • x) = c • P_K(x)`. -/
theorem coneProjection_smul_of_nonneg (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H))
    {c : ℝ} (hc : 0 ≤ c) (x : H) :
    coneProjection K hne hclosed (c • x) = c • coneProjection K hne hclosed x := by
  symm
  refine (coneProjection_iff K hne hclosed).mpr ⟨?_, ?_, ?_⟩
  · exact smul_mem_of_nonneg_of_zero_mem K (zero_mem_of_isClosed_nonempty K hne hclosed) hc
      (coneProjection_mem K hne hclosed x)
  · rw [← smul_sub]
    exact smul_mem_of_nonneg_of_zero_mem (polarCone K) (zero_mem_polarCone K) hc
      (sub_coneProjection_mem_polarCone K hne hclosed x)
  · rw [← smul_sub, real_inner_smul_left, real_inner_smul_right,
      inner_coneProjection_sub_eq_zero, mul_zero, mul_zero]

/-- Positive homogeneity of `P_{K°}`: for `c ≥ 0`, `P_{K°}(c • x) = c • P_{K°}(x)`. -/
theorem coneProjection_polarCone_smul_of_nonneg (K : ConvexCone ℝ H)
    {c : ℝ} (hc : 0 ≤ c) (x : H) :
    coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) (c • x) =
      c • coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x :=
  coneProjection_smul_of_nonneg (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) hc x

/-- Firm non-expansiveness of `P_K`: `‖P_K(x) - P_K(y)‖^2 ≤ ⟪x - y, P_K(x) - P_K(y)⟫`. -/
lemma norm_sq_coneProjection_sub_le_inner (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x y : H) :
    ‖coneProjection K hne hclosed x - coneProjection K hne hclosed y‖ ^ 2 ≤
      ⟪x - y, coneProjection K hne hclosed x - coneProjection K hne hclosed y⟫ := by
  set px := coneProjection K hne hclosed x
  set py := coneProjection K hne hclosed y
  have h1 : ⟪x - px, py - px⟫ ≤ 0 :=
    coneProjection_inner_sub_le_zero K hne hclosed x py (coneProjection_mem K hne hclosed y)
  have h2 : ⟪y - py, px - py⟫ ≤ 0 :=
    coneProjection_inner_sub_le_zero K hne hclosed y px (coneProjection_mem K hne hclosed x)
  have h3 : ⟪x - px, py - px⟫ = -⟪x - px, px - py⟫ := by
    rw [← inner_neg_right, neg_sub]
  have h4 : ⟪(x - y) - (px - py), px - py⟫ = ⟪x - px, px - py⟫ - ⟪y - py, px - py⟫ := by
    have heq : (x - y) - (px - py) = (x - px) - (y - py) := by abel
    rw [heq, inner_sub_left]
  have h5 : ⟪(x - y) - (px - py), px - py⟫ = ⟪x - y, px - py⟫ - ‖px - py‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- Non-expansiveness of `P_K`: `‖P_K(x) - P_K(y)‖ ≤ ‖x - y‖`. -/
theorem coneProjection_nonexpansive (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) (x y : H) :
    ‖coneProjection K hne hclosed x - coneProjection K hne hclosed y‖ ≤ ‖x - y‖ := by
  have h1 := norm_sq_coneProjection_sub_le_inner K hne hclosed x y
  have h2 := real_inner_le_norm (x - y)
    (coneProjection K hne hclosed x - coneProjection K hne hclosed y)
  have h3 : ‖coneProjection K hne hclosed x - coneProjection K hne hclosed y‖ ^ 2 ≤
      ‖x - y‖ * ‖coneProjection K hne hclosed x - coneProjection K hne hclosed y‖ :=
    h1.trans h2
  rcases eq_or_lt_of_le
    (norm_nonneg (coneProjection K hne hclosed x - coneProjection K hne hclosed y)) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg (x - y)
  · nlinarith

/-- Non-expansiveness of `P_{K°}`: `‖P_{K°}(x) - P_{K°}(y)‖ ≤ ‖x - y‖`. -/
theorem coneProjection_polarCone_nonexpansive (K : ConvexCone ℝ H) (x y : H) :
    ‖coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x -
      coneProjection (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) y‖ ≤
      ‖x - y‖ :=
  coneProjection_nonexpansive (polarCone K) (polarCone_nonempty K) (isClosed_polarCone K) x y

/-- `P_K` is 1-Lipschitz. -/
lemma lipschitzWith_coneProjection (K : ConvexCone ℝ H)
    (hne : (K : Set H).Nonempty) (hclosed : IsClosed (K : Set H)) :
    LipschitzWith 1 (coneProjection K hne hclosed) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact coneProjection_nonexpansive K hne hclosed x y

end Hilbert

end PaperLib.Analysis.InnerProductSpace.MoreauConeDecomposition
