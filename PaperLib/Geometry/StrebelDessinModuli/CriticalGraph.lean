module

public import PaperLib.Geometry.StrebelDessinModuli.DartTrajectories
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.Basic

/-!
# Critical Metric Ribbon Graph of a Strebel Quadratic Differential

Given a `CriticalAtlas A` for a Strebel quadratic differential `q` with `≥ 3` poles on a compact
connected Hausdorff Riemann surface `X`, a Strebel witness `W`, and a finite vertex set `V`
(`q.zeroFinset ⊆ V`, `(V : Set X) ⊆ W.criticalSet`), this file constructs the critical metric
ribbon graph `A.toRibbonGraph` with edge lengths `A.edgeLen` and proves all of its core
structural properties:

* `A.toRibbonGraph.IsMetric A.edgeLen` (`isMetric_edgeLen`).
* `A.vertexEquiv : A.toRibbonGraph.Vertex ≃ V` with `vertexDegree v = q.order (vVert v) + 2`
  (`vertexDegree_eq_order_add_two`).
* `A.faceEquiv : A.toRibbonGraph.Face ≃ P` with exact face perimeters
  `facePerimeterLinearMap A.edgeLen f = L (A.faceEquiv f)` (`facePerimeter_eq_L_faceEquiv`), proved
  purely via radial cluster points and ring-domain injectivity without measure theory.
* `A.toRibbonGraph.IsConnected` (`isConnected`), proved via a clopen decomposition of `X`.

## Main declarations

* `TauCeti.RiemannSurface.CriticalAtlas.toRibbonGraph`, `edgeLen`, `isMetric_edgeLen`.
* `TauCeti.RiemannSurface.CriticalAtlas.vertexEquiv`, `vertexDegree_eq_order_add_two`.
* `TauCeti.RiemannSurface.CriticalAtlas.faceEquiv`, `facePerimeter_eq_L_faceEquiv`.
* `TauCeti.RiemannSurface.CriticalAtlas.isConnected`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface
open PaperLib

private theorem finRotate_pow_zero {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : n < k) :
    ((finRotate k ^ n) ⟨0, by omega⟩ : Fin k) = ⟨n, hn⟩ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    exact finRotate_of_lt (by omega : m < k')

private theorem exists_angle_Ico {L₀ : ℝ} (hL₀ : 0 < L₀) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) L₀,
      Complex.exp (Complex.I * ((2 * Real.pi / L₀ : ℝ) : ℂ) * (θ : ℂ)) = w := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let a : ℝ := Complex.arg w
  have ha_gt : -Real.pi < a := Complex.neg_pi_lt_arg w
  have ha_le : a ≤ Real.pi := Complex.arg_le_pi w
  have hexp_a : Complex.exp ((a : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h
  by_cases ha0 : 0 ≤ a
  · refine ⟨a * L₀ / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith
    · rw [show Complex.I * ((2 * Real.pi / L₀ : ℝ) : ℂ) *
          ((a * L₀ / (2 * Real.pi) : ℝ) : ℂ) = (a : ℂ) * Complex.I by
        push_cast; field_simp [hL₀.ne', hpi.ne']]
      exact hexp_a
  · push Not at ha0
    have hpos_a : 0 < a + 2 * Real.pi := by linarith
    refine ⟨(a + 2 * Real.pi) * L₀ / (2 * Real.pi),
      ⟨div_nonneg (mul_nonneg hpos_a.le hL₀.le) (by positivity), ?_⟩, ?_⟩
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith
    · rw [show Complex.I * ((2 * Real.pi / L₀ : ℝ) : ℂ) *
          (((a + 2 * Real.pi) * L₀ / (2 * Real.pi) : ℝ) : ℂ) =
          (a : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
        push_cast; field_simp [hL₀.ne', hpi.ne'],
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hexp_a

section CriticalGraphSection

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

namespace CriticalAtlas

variable {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
  {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card} {W : StrebelWitness q P L} {V : Finset X}
  (A : CriticalAtlas hq hP W V)

/-! ### Construction of `toRibbonGraph` and `edgeLen` -/

/-- The critical ribbon graph associated to a `CriticalAtlas A`: darts are outgoing critical rays
`(z, j)`, vertex rotation is counterclockwise cyclic order `A.rotPerm`, and edge reversal is
trajectory reversal `A.edgeRevPerm`. -/
def toRibbonGraph : RibbonGraph :=
  { D := A.Dart
    fintypeD := inferInstance
    decidableEqD := Classical.decEq A.Dart
    rot := A.rotPerm
    edgeRev := A.edgeRevPerm
    isPerfectMatching_edgeRev := isPerfectMatching_iff.mpr ⟨A.dartRev_dartRev, A.dartRev_ne⟩ }

/-- Coerce a dart `d : A.Dart` into the ribbon-graph dart type `A.toRibbonGraph.D`. -/
def toD (d : A.Dart) : A.toRibbonGraph.D := d

/-- Coerce a ribbon-graph dart `d : A.toRibbonGraph.D` back into `A.Dart`. -/
def ofD (d : A.toRibbonGraph.D) : A.Dart := d

/-- The face permutation `(A.edgeRevPerm * A.rotPerm)⁻¹` directly on `A.Dart`. -/
def facePermDart : Equiv.Perm A.Dart :=
  (A.edgeRevPerm * A.rotPerm)⁻¹

@[simp] theorem toRibbonGraph_rot : A.toRibbonGraph.rot = A.rotPerm := rfl

@[simp] theorem toRibbonGraph_edgeRev : A.toRibbonGraph.edgeRev = A.edgeRevPerm := rfl

@[simp] theorem facePermDart_apply (d : A.Dart) : A.facePermDart d = A.faceStep d := by
  have h : A.toRibbonGraph.facePerm (A.toD d) = A.rotPerm⁻¹ (A.edgeRevPerm d) := by
    rw [RibbonGraph.facePerm_eq_rot_inv_mul_edgeRev]; rfl
  exact h

@[simp] theorem toRibbonGraph_facePerm (d : A.Dart) :
    A.toRibbonGraph.facePerm (A.toD d) = A.faceStep d :=
  A.facePermDart_apply d

/-- Metric edge length on `A.toRibbonGraph.Edge`, well-defined since `dartLen (dartRev d) =
dartLen d`. -/
def edgeLen : A.toRibbonGraph.Edge → ℝ :=
  Quotient.lift A.dartLen fun d₁ _d₂ ⟨n, hn⟩ ↦ by
    have hpow : ∀ (k : ℤ) (d : A.Dart), A.dartLen ((A.edgeRevPerm ^ k) d) = A.dartLen d := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ m ih =>
        intro d
        rw [zpow_add_one, Equiv.Perm.mul_apply, A.edgeRevPerm_apply, ih, A.dartLen_dartRev]
      | pred m ih =>
        intro d
        have hinv : A.edgeRevPerm⁻¹ = A.edgeRevPerm := by
          refine Equiv.ext fun x ↦ ?_
          apply A.edgeRevPerm.injective
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
            A.edgeRevPerm_apply, A.edgeRevPerm_apply, A.dartRev_dartRev]
        rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, A.edgeRevPerm_apply, ih, A.dartLen_dartRev]
    have hn' : (A.edgeRevPerm ^ n) (A.ofD d₁) = A.ofD _d₂ := hn
    change A.dartLen (A.ofD d₁) = A.dartLen (A.ofD _d₂)
    rw [← hn', hpow]

@[simp] theorem edgeLen_edgeOf (d : A.Dart) :
    A.edgeLen (A.toRibbonGraph.edgeOf (A.toD d)) = A.dartLen d := rfl

theorem isMetric_edgeLen : A.toRibbonGraph.IsMetric A.edgeLen := by
  rw [RibbonGraph.isMetric_iff]
  intro e
  obtain ⟨d, rfl⟩ := A.toRibbonGraph.edgeOf_surjective e
  exact A.dartLen_pos (A.ofD d)

/-! ### Vertex bijection and vertex degrees -/

omit [T2Space X] [PreconnectedSpace X] in
private theorem rotPerm_zpow_fst (n : ℤ) (d : A.Dart) :
    ((A.rotPerm ^ n) d).1 = d.1 := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, A.rotPerm_fst]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, A.rotPerm_symm_fst]

omit [T2Space X] [PreconnectedSpace X] in
theorem rotPerm_sameCycle_iff {d₁ d₂ : A.Dart} :
    A.rotPerm.SameCycle d₁ d₂ ↔ d₁.1 = d₂.1 := by
  constructor
  · rintro ⟨n, rfl⟩
    exact (A.rotPerm_zpow_fst n d₁).symm
  · intro hfst
    rcases d₁ with ⟨z₁, j₁⟩; rcases d₂ with ⟨z₂, j₂⟩
    dsimp only at hfst; subst hfst
    have hpow : ∀ (m : ℕ) (hm : m < A.deg z₁),
        (A.rotPerm ^ m) (⟨z₁, ⟨0, A.deg_pos z₁⟩⟩ : A.Dart) =
          ⟨z₁, ⟨m, hm⟩⟩ := by
      intro m hm
      induction m with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        refine Sigma.ext (by rfl : (A.rotPerm ⟨z₁, ⟨r, by omega⟩⟩).1 = z₁) ?_
        apply heq_of_eq
        change finRotate (A.deg z₁) ⟨r, by omega⟩ = ⟨r + 1, hm⟩
        have hstep := finRotate_pow_zero (A.two_le_deg z₁) hm
        rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_zero (A.two_le_deg z₁) (by omega)]
          at hstep
        exact hstep
    have h1 : A.rotPerm.SameCycle ⟨z₁, ⟨0, A.deg_pos z₁⟩⟩ ⟨z₁, j₁⟩ :=
      ⟨(j₁.1 : ℤ), by rw [zpow_natCast]; exact hpow j₁.1 j₁.2⟩
    have h2 : A.rotPerm.SameCycle ⟨z₁, ⟨0, A.deg_pos z₁⟩⟩ ⟨z₁, j₂⟩ :=
      ⟨(j₂.1 : ℤ), by rw [zpow_natCast]; exact hpow j₂.1 j₂.2⟩
    exact h1.symm.trans h2

/-- Canonical bijection between vertices of `A.toRibbonGraph` and the marked vertex set `V`. -/
def vertexEquiv : A.toRibbonGraph.Vertex ≃ V where
  toFun := Quotient.lift Sigma.fst fun _ _ h ↦ A.rotPerm_sameCycle_iff.mp h
  invFun z := A.toRibbonGraph.vertexOf (A.toD ⟨z, ⟨0, A.deg_pos z⟩⟩)
  left_inv := Quotient.ind fun _ ↦
    A.toRibbonGraph.vertexOf_eq_vertexOf_iff.mpr (A.rotPerm_sameCycle_iff.mpr rfl)
  right_inv _ := rfl

@[simp] theorem vertexEquiv_vertexOf (d : A.Dart) :
    A.vertexEquiv (A.toRibbonGraph.vertexOf (A.toD d)) = d.1 := rfl

theorem vertexDegree_eq (v : A.toRibbonGraph.Vertex) :
    A.toRibbonGraph.vertexDegree v = A.deg (A.vertexEquiv v) := by
  rw [RibbonGraph.vertexDegree_def, ← Fintype.card_subtype]
  obtain ⟨d₀, rfl⟩ := A.toRibbonGraph.vertexOf_surjective v
  rcases h : A.ofD d₀ with ⟨z, j₀⟩
  have hd₀ : d₀ = A.toD ⟨z, j₀⟩ := h
  subst hd₀
  rw [A.vertexEquiv_vertexOf]
  let e : {d : A.toRibbonGraph.D //
      A.toRibbonGraph.vertexOf d = A.toRibbonGraph.vertexOf (A.toD ⟨z, j₀⟩)} ≃
        Fin (A.deg z) :=
    { toFun := fun ⟨d, hd⟩ ↦
        have hfst : (A.ofD d).1 = z := A.rotPerm_sameCycle_iff.mp
          (A.toRibbonGraph.vertexOf_eq_vertexOf_iff.mp hd)
        cast (congrArg (fun u ↦ Fin (A.deg u)) hfst) (A.ofD d).2
      invFun := fun j ↦ ⟨A.toD ⟨z, j⟩,
        A.toRibbonGraph.vertexOf_eq_vertexOf_iff.mpr
          ((A.rotPerm_sameCycle_iff (d₁ := ⟨z, j⟩) (d₂ := ⟨z, j₀⟩)).mpr rfl)⟩
      left_inv := fun ⟨d, hd⟩ ↦ by
        rcases hd_eq : A.ofD d with ⟨z', j'⟩
        have hfst : z' = z := by
          have h1 : (A.ofD d).1 = z :=
            A.rotPerm_sameCycle_iff.mp (A.toRibbonGraph.vertexOf_eq_vertexOf_iff.mp hd)
          rwa [hd_eq] at h1
        subst hfst
        apply Subtype.ext
        change A.toD ⟨z', cast _ (A.ofD d).2⟩ = d
        have hd_eq' : d = A.toD ⟨z', j'⟩ := hd_eq
        subst hd_eq'
        rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin (A.deg z))

theorem vertexDegree_eq_order_add_two (v : A.toRibbonGraph.Vertex) :
    (A.toRibbonGraph.vertexDegree v : WithTop ℤ) = q.order (A.vertexEquiv v).1 + 2 := by
  rw [A.vertexDegree_eq v, A.deg_def, A.ord_def]
  set z := A.vertexEquiv v
  have hz_notP : z.1 ∉ P := W.notMem_poles_of_mem_criticalSet (A.hV_crit z.2)
  have hz_hol : q.HolomorphicAt z.1 := hq.holomorphicAt_of_notMem hz_notP
  have hnt := hq.order_ne_top z.1
  have hnn : (0 : WithTop ℤ) ≤ q.order z.1 := by
    rw [QuadraticDifferential.order_def]; exact hz_hol.meromorphicOrderAt_nonneg
  have hne : q.order z.1 = (((q.order z.1).untop₀ : ℤ) : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hnt).symm
  have hnn' : (0 : ℤ) ≤ (q.order z.1).untop₀ := by
    rw [hne] at hnn; exact WithTop.coe_le_coe.mp hnn
  have hcast : (((q.order z.1).untop₀.toNat : ℕ) : WithTop ℤ) = q.order z.1 := by
    calc (((q.order z.1).untop₀.toNat : ℕ) : WithTop ℤ)
        = ((((q.order z.1).untop₀.toNat : ℕ) : ℤ) : WithTop ℤ) := rfl
      _ = (((q.order z.1).untop₀ : ℤ) : WithTop ℤ) := by rw [Int.toNat_of_nonneg hnn']
      _ = q.order z.1 := hne.symm
  push_cast
  rw [hcast]

/-! ### Face-to-pole map, phase uniqueness, and phase existence -/

theorem facePermDart_zpow_pSec (n : ℤ) (d : A.Dart) :
    A.pSec ((A.facePermDart ^ n) d) = A.pSec d := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, A.facePermDart_apply, A.pSec_faceStep]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have hstep := A.pSec_faceStep (A.facePermDart⁻¹ d)
    rw [← A.facePermDart_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      at hstep
    exact hstep.symm

/-- Map sending each face of `A.toRibbonGraph` to the pole of the ring domain on its left. -/
def faceToPole : A.toRibbonGraph.Face → P :=
  Quotient.lift A.pSec fun d₁ _d₂ ⟨n, hn⟩ ↦
    ((A.facePermDart_zpow_pSec n d₁).symm).trans (congrArg A.pSec hn)

@[simp] theorem faceToPole_faceOf (d : A.Dart) :
    A.faceToPole (A.toRibbonGraph.faceOf (A.toD d)) = A.pSec d := rfl

/-- Boundary-phase uniqueness: on any ring domain `W.U p`, two interior dart-trajectory points
`(d₁, t₁)` and `(d₂, t₂)` with the same boundary phase `CSec d * exp (I * (2π / L p) * t)`
must be identical (`d₁ = d₂ ∧ t₁ = t₂`). -/
theorem unique_dart_time_of_phase {d₁ d₂ : A.Dart} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo 0 (A.dartLen d₁)) (ht₂ : t₂ ∈ Set.Ioo 0 (A.dartLen d₂))
    (hp : A.pSec d₁ = A.pSec d₂)
    (hph : A.CSec d₁ *
        Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d₁).1 : ℝ) : ℂ) * (t₁ : ℂ)) =
      A.CSec d₂ *
        Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d₂).1 : ℝ) : ℂ) * (t₂ : ℂ))) :
    d₁ = d₂ ∧ t₁ = t₂ := by
  -- Helper: identical boundary phase forces identical trajectory points.
  have hpt : ∀ {u₁ u₂ : ℝ},
      u₁ ∈ Set.Ioo 0 (A.dartLen d₁) → u₂ ∈ Set.Ioo 0 (A.dartLen d₂) →
      A.CSec d₁ *
          Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d₁).1 : ℝ) : ℂ) * (u₁ : ℂ)) =
        A.CSec d₂ *
          Complex.exp (Complex.I *
            ((2 * Real.pi / L (A.pSec d₂).1 : ℝ) : ℂ) * (u₂ : ℂ)) →
      A.dartTraj d₁ u₁ = A.dartTraj d₂ u₂ := by
    intro u₁ u₂ hu₁ hu₂ hph_u
    obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, hpol₁, hc₁,
      hloc₁⟩ := A.dartTraj_isRegularTraj d₁ u₁ hu₁
    obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, hpol₂, hc₂,
      hloc₂⟩ := A.dartTraj_isRegularTraj d₂ u₂ hu₂
    have hs₁ := (A.dartTraj_side_data d₁ u₁ hu₁ hr₁ hmax₁ hsrc₁ he₁0
      htgt₁ hpol₁ hc₁ hloc₁).1
    have hs₂ := (A.dartTraj_side_data d₂ u₂ hu₂ hr₂ hmax₂ hsrc₂ he₂0
      htgt₂ hpol₂ hc₂ hloc₂).1
    have heq_ev : (fun ε : ℝ ↦ e₁.symm (Complex.I * (ε : ℂ))) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦ e₂.symm (Complex.I * (ε : ℂ))) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr₁ hr₂)] with ε hε
      have hε1 : Complex.I * (ε : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hε.1.le]
        exact lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε2 : Complex.I * (ε : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hε.1.le]
        exact lt_of_lt_of_le hε.2 (min_le_right _ _)
      have him : 0 < (Complex.I * (ε : ℂ)).im := by simp [hε.1]
      have h1 := hs₁ _ hε1 him
      have h2 := hs₂ _ hε2 him
      rw [← hp] at h2
      have hψ_eq : W.ψ (A.pSec d₁) (e₁.symm (Complex.I * (ε : ℂ))) =
          W.ψ (A.pSec d₁) (e₂.symm (Complex.I * (ε : ℂ))) := by
        have hph_u' : A.CSec d₁ *
              Complex.exp (Complex.I *
                ((2 * Real.pi / L (A.pSec d₁).1 : ℝ) : ℂ) * (u₁ : ℂ)) =
            A.CSec d₂ *
              Complex.exp (Complex.I *
                ((2 * Real.pi / L (A.pSec d₁).1 : ℝ) : ℂ) * (u₂ : ℂ)) := by
          simpa only [hp] using hph_u
        rw [h1.2, h2.2, mul_add, Complex.exp_add, ← mul_assoc, hph_u', mul_assoc,
          ← Complex.exp_add, ← mul_add]
      calc e₁.symm (Complex.I * (ε : ℂ))
          = W.φ (A.pSec d₁) (W.ψ (A.pSec d₁) (e₁.symm (Complex.I * (ε : ℂ)))) :=
            (W.rightInvOn _ h1.1).symm
        _ = W.φ (A.pSec d₁) (W.ψ (A.pSec d₁) (e₂.symm (Complex.I * (ε : ℂ)))) :=
            congrArg (W.φ (A.pSec d₁)) hψ_eq
        _ = e₂.symm (Complex.I * (ε : ℂ)) := W.rightInvOn _ h2.1
    have hlim_I : Tendsto (fun ε : ℝ ↦ Complex.I * (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun ε : ℝ ↦ Complex.I * (ε : ℂ)) 0 :=
        continuousAt_const.mul Complex.continuous_ofReal.continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have htend₁ : Tendsto (fun ε : ℝ ↦ e₁.symm (Complex.I * (ε : ℂ))) (𝓝[>] 0)
        (𝓝 (A.dartTraj d₁ u₁)) := by
      have h0 : e₁.symm 0 = A.dartTraj d₁ u₁ := by rw [← he₁0, e₁.left_inv hsrc₁]
      exact h0 ▸
        (e₁.continuousAt_symm (htgt₁.symm ▸ Metric.mem_ball_self hr₁)).tendsto.comp hlim_I
    have htend₂ : Tendsto (fun ε : ℝ ↦ e₂.symm (Complex.I * (ε : ℂ))) (𝓝[>] 0)
        (𝓝 (A.dartTraj d₂ u₂)) := by
      have h0 : e₂.symm 0 = A.dartTraj d₂ u₂ := by rw [← he₂0, e₂.left_inv hsrc₂]
      exact h0 ▸
        (e₂.continuousAt_symm (htgt₂.symm ▸ Metric.mem_ball_self hr₂)).tendsto.comp hlim_I
    exact tendsto_nhds_unique htend₁ (htend₂.congr' heq_ev.symm)
  have h0 := hpt ht₁ ht₂ hph
  rcases (A.dartTraj_eq_iff ht₁ ht₂).mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso
    -- Shift both times by small `s > 0`: phases stay equal, giving `γ₁(t₁ + s) = γ₁(t₁ - s)`.
    let s : ℝ := min t₁ (A.dartLen d₁ - t₁) / 2
    have hs_pos : 0 < s := half_pos (lt_min ht₁.1 (sub_pos.mpr ht₁.2))
    have hs_lt1 : s < t₁ := lt_of_lt_of_le (half_lt_self (lt_min ht₁.1 (sub_pos.mpr ht₁.2)))
      (min_le_left _ _)
    have hs_lt2 : s < A.dartLen d₁ - t₁ :=
      lt_of_lt_of_le (half_lt_self (lt_min ht₁.1 (sub_pos.mpr ht₁.2))) (min_le_right _ _)
    have hu₁ : t₁ + s ∈ Set.Ioo 0 (A.dartLen d₁) := ⟨by linarith [ht₁.1], by linarith⟩
    have hu₂_len : (A.dartLen d₁ - t₁) + s ∈ Set.Ioo 0 (A.dartLen d₁) :=
      ⟨by linarith [ht₁.2], by linarith⟩
    have hu₂ : (A.dartLen d₁ - t₁) + s ∈ Set.Ioo 0 (A.dartLen (A.dartRev d₁)) := by
      rw [A.dartLen_dartRev d₁]; exact hu₂_len
    have hph_s : A.CSec d₁ *
          Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d₁).1 : ℝ) : ℂ) *
            ((t₁ + s : ℝ) : ℂ)) =
        A.CSec (A.dartRev d₁) *
          Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec (A.dartRev d₁)).1 : ℝ) : ℂ) *
            (((A.dartLen d₁ - t₁) + s : ℝ) : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_assoc,
        Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_assoc, hph, ← hp]
    have heq_s := hpt hu₁ hu₂ hph_s
    have hrev := A.dartTraj_dartRev d₁ hu₂_len
    rw [show A.dartLen d₁ - (A.dartLen d₁ - t₁ + s) = t₁ - s by ring] at hrev
    have heq_same : A.dartTraj d₁ (t₁ + s) = A.dartTraj d₁ (t₁ - s) := heq_s.trans hrev
    have hmem_sub : t₁ - s ∈ Set.Ioo 0 (A.dartLen d₁) :=
      ⟨by linarith, by linarith [ht₁.2]⟩
    have hinj := (A.dartTraj_isRegularTraj d₁).injOn hq hP hu₁ hmem_sub heq_same
    linarith

/-- Finite set of boundary phases `A.CSec d` on pole `p` attained at vertices. -/
def vertexPhaseSet (p : P) : Set ℂ :=
  {u : ℂ | ∃ d : A.Dart, A.pSec d = p ∧ A.CSec d = u}

omit [PreconnectedSpace X] in
theorem finite_vertexPhaseSet (p : P) : (A.vertexPhaseSet p).Finite :=
  Set.Finite.subset (Set.finite_range A.CSec) fun _ ⟨d, _, hd⟩ ↦ ⟨d, hd⟩

/-- For every pole `p : P` and every unit phase `u` (`‖u‖ = 1`) avoiding the finite vertex-phase
set `A.vertexPhaseSet p`, there exists an interior dart-trajectory point `(d, t)` on pole `p`
realizing boundary phase `u`. -/
theorem exists_dart_time_of_phase (p : P) {u : ℂ} (hu : ‖u‖ = 1)
    (hu_not : u ∉ A.vertexPhaseSet p) :
    ∃ (d : A.Dart) (t : ℝ), t ∈ Set.Ioo 0 (A.dartLen d) ∧ A.pSec d = p ∧
      A.CSec d * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (t : ℂ)) = u := by
  let g : ℝ → X := fun r ↦ W.φ p ((r : ℂ) * u)
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot (le_refl 1)
  obtain ⟨x, _, hx_cl⟩ :=
    @isCompact_univ X _ _ (Filter.map g (𝓝[<] (1 : ℝ))) (hne.map g) (by simp)
  have hru_ball : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ((r : ℂ) * u) ∈ Metric.ball (0 : ℂ) 1 := by
    intro r hr
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hu, mul_one]
    exact hr.2
  have hg_mem_U : ∀ r ∈ Set.Ioo (0 : ℝ) 1, g r ∈ W.U p := fun r hr ↦
    W.mapsTo_φ p (hru_ball r hr)
  have hg_ψ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, W.ψ p (g r) = (r : ℂ) * u := fun r hr ↦
    W.leftInvOn p (hru_ball r hr)
  -- Step 1: `x ∈ W.criticalSet`.
  have hx_crit : x ∈ W.criticalSet := by
    rw [W.mem_criticalSet_iff]
    intro p' hxp'
    have hfreq : ∃ᶠ r in 𝓝[<] (1 : ℝ), g r ∈ W.U p' :=
      Filter.frequently_map.mp (clusterPt_iff_frequently.mp hx_cl (W.U p')
        ((W.isOpen_U p').mem_nhds hxp'))
    have hp_eq : p' = p := by
      obtain ⟨r, hr_U, hr_I⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT zero_lt_one)).exists
      by_contra hne_p
      exact Set.disjoint_left.mp (W.pairwise_disjoint hne_p) hr_U (hg_mem_U r hr_I)
    rcases hp_eq.symm with rfl
    have hcont_ψ : ContinuousAt (W.ψ p) x :=
      ((W.mdiff_ψ p).continuousOn).continuousAt ((W.isOpen_U p).mem_nhds hxp')
    have hψ_cl :
        ClusterPt (W.ψ p x) (Filter.map (fun r ↦ W.ψ p (g r)) (𝓝[<] (1 : ℝ))) := by
      change ClusterPt (W.ψ p x) (Filter.map (W.ψ p ∘ g) (𝓝[<] (1 : ℝ)))
      rw [← Filter.map_map]
      exact hx_cl.map hcont_ψ tendsto_map
    have hψ_lim : Tendsto (fun r : ℝ ↦ W.ψ p (g r)) (𝓝[<] (1 : ℝ)) (𝓝 u) := by
      have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * u) (𝓝[<] (1 : ℝ)) (𝓝 u) := by
        have hc : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * u) 1 :=
          Complex.continuous_ofReal.continuousAt.mul continuousAt_const
        simpa [one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact h1.congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact (hg_ψ r hr).symm)
    have hψ_eq : W.ψ p x = u := eq_of_nhds_neBot (hψ_cl.mono hψ_lim)
    have hlt1 : ‖W.ψ p x‖ < 1 := mem_ball_zero_iff.mp (W.mapsTo_ψ p hxp')
    rw [hψ_eq, hu] at hlt1
    linarith
  -- Step 2: `x ∉ V`.
  have hx_notV : x ∉ V := by
    intro hxV
    let z : V := ⟨x, hxV⟩
    have hfreq_e : ∃ᶠ r in 𝓝[<] (1 : ℝ), g r ∈ (A.eOf z).source :=
      Filter.frequently_map.mp (clusterPt_iff_frequently.mp hx_cl (A.eOf z).source
        ((A.eOf z).open_source.mem_nhds (A.hz_src z)))
    -- Every `g r ∈ (A.eOf z).source` lies in one of the `A.deg z` open sectors of `z`.
    have hsec_of : ∀ r ∈ Set.Ioo (0 : ℝ) 1, g r ∈ (A.eOf z).source →
        ∃ j : Fin (A.deg z), ∃ ζ ∈ upperHalfDisk (A.rad z),
          A.eOf z (g r) = sectorCoord (A.deg z) j ζ ∧
          A.pSec ⟨z, j⟩ = p ∧
          (r : ℂ) * u = A.CSec ⟨z, j⟩ *
            Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζ) := by
      intro r hr hgr_src
      have hw_ball : A.eOf z (g r) ∈ Metric.ball (0 : ℂ) (A.rOf z) :=
        (A.he_tgt z) ▸ (A.eOf z).map_source hgr_src
      rcases mem_ball_iff_mem_criticalRay_or_sector (A.hr_pos z) (A.two_le_deg z) hw_ball with
          ⟨j, hray⟩ | ⟨j, ζ, hζ, hsec⟩
      · exfalso
        have hcrit_gr : g r ∈ W.criticalSet := by
          have hmem : g r ∈ (A.eOf z).symm ''
              (⋃ j' : Fin (A.deg z), criticalRay (A.rOf z) (A.deg z) j') :=
            ⟨A.eOf z (g r), mem_iUnion.mpr ⟨j, hray⟩, (A.eOf z).left_inv hgr_src⟩
          exact ((A.localStructure z).2.symm ▸ hmem).2
        exact (W.mem_criticalSet_iff.mp hcrit_gr p) (hg_mem_U r hr)
      · have hgr_eq : (A.eOf z).symm (sectorCoord (A.deg z) j ζ) = g r := by
          rw [hsec, (A.eOf z).left_inv hgr_src]
        have hspec := A.sectorData_spec ⟨z, j⟩ hζ
        rw [hgr_eq] at hspec
        have hp_eq : A.pSec ⟨z, j⟩ = p := by
          by_contra hne_p
          exact Set.disjoint_left.mp (W.pairwise_disjoint hne_p) hspec.1 (hg_mem_U r hr)
        refine ⟨j, ζ, hζ, hsec.symm, hp_eq, ?_⟩
        rw [← hg_ψ r hr, ← hp_eq]
        exact hspec.2
    -- Use `∀ n : ℕ` approaching `1⁻` and `z.1` to pigeonhole a sector `j : Fin (A.deg z)`.
    have hseq : ∀ n : ℕ, ∃ r ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) 1,
        g r ∈ (A.eOf z).source ∧ ‖A.eOf z (g r)‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hn2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hU_open : IsOpen ((A.eOf z).source ∩
          (A.eOf z) ⁻¹' Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1))) :=
        (A.eOf z).continuousOn.isOpen_inter_preimage (A.eOf z).open_source Metric.isOpen_ball
      have hx_mem : z.1 ∈ (A.eOf z).source ∩
          (A.eOf z) ⁻¹' Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1)) :=
        ⟨A.hz_src z, by rw [mem_preimage, A.he_zero z]; exact Metric.mem_ball_self hn1⟩
      have hf1 : ∃ᶠ r in 𝓝[<] (1 : ℝ),
          g r ∈ (A.eOf z).source ∩
            (A.eOf z) ⁻¹' Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1)) :=
        Filter.frequently_map.mp (clusterPt_iff_frequently.mp hx_cl _ (hU_open.mem_nhds hx_mem))
      have hev1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) 1 :=
        Ioo_mem_nhdsLT (by linarith)
      obtain ⟨r, ⟨hr_src, hr_b⟩, hr_I⟩ := (hf1.and_eventually hev1).exists
      exact ⟨r, hr_I, hr_src, mem_ball_zero_iff.mp hr_b⟩
    choose rseq hrseq_I hrseq_src hrseq_norm using hseq
    have hrseq_01 : ∀ n, rseq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
      ⟨by have h1 := (hrseq_I n).1
          have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith,
       (hrseq_I n).2⟩
    choose jseq ζseq hζseq_uhd hζseq_eq hζseq_p hζseq_ψ using fun n ↦
      hsec_of (rseq n) (hrseq_01 n) (hrseq_src n)
    obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber jseq
    have hj₀_freq : ∃ᶠ n in atTop, jseq n = j₀ := by
      rw [Filter.frequently_atTop]
      intro N
      have hne_sub : (jseq ⁻¹' {j₀} \ Set.Iio N).Nonempty :=
        ((Set.infinite_coe_iff.mp hj₀_inf).sdiff (Set.finite_lt_nat N)).nonempty
      obtain ⟨n, hn_eq, hn_ge⟩ := hne_sub
      exact ⟨n, not_lt.mp hn_ge, hn_eq⟩
    obtain ⟨n₀, _, hn₀_eq⟩ := (Filter.frequently_atTop.mp hj₀_freq) 0
    have hp_j₀ : A.pSec ⟨z, j₀⟩ = p := hn₀_eq ▸ hζseq_p n₀
    have hru_lim : Tendsto (fun n : ℕ ↦ ((rseq n : ℝ) : ℂ) * u) atTop (𝓝 u) := by
      have hr_lim : Tendsto rseq atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2))
          (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
          (fun n ↦ (hrseq_I n).1.le) (fun n ↦ (hrseq_I n).2.le)
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul_const u
      simpa [one_mul] using h
    have hζ_lim : Tendsto ζseq atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hkpos : (0 : ℝ) < (A.deg z : ℝ) := by exact_mod_cast A.deg_pos z
      have hpow_pos : 0 < ε ^ ((2 : ℝ) / (A.deg z : ℝ)) := Real.rpow_pos_of_pos hε _
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpow_pos
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right]
      have hnorm : ‖ζseq n‖ ^ ((2 : ℝ) / (A.deg z : ℝ)) < 1 / ((n : ℝ) + 1) := by
        rw [← norm_sectorCoord (jseq n) (hζseq_uhd n), ← hζseq_eq n]
        exact hrseq_norm n
      have hlt :
          ‖ζseq n‖ ^ ((2 : ℝ) / (A.deg z : ℝ)) < ε ^ ((2 : ℝ) / (A.deg z : ℝ)) :=
        lt_trans hnorm (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt
        (by positivity : (0 : ℝ) < (A.deg z : ℝ) / 2)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
        show ((2 : ℝ) / (A.deg z : ℝ)) * ((A.deg z : ℝ) / 2) = 1 by field_simp [hkpos.ne'],
        Real.rpow_one, Real.rpow_one] at h2
      exact h2
    have hexp_lim : Tendsto (fun n : ℕ ↦ A.CSec ⟨z, j₀⟩ *
        Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζseq n))
        atTop (𝓝 (A.CSec ⟨z, j₀⟩)) := by
      have h1 : Tendsto (fun n : ℕ ↦ Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ζseq n)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hζ_lim)
      simpa using tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp h1)
    have hu_eq : u = A.CSec ⟨z, j₀⟩ :=
      tendsto_nhds_unique_of_frequently_eq hru_lim hexp_lim
        (hj₀_freq.mono fun n hn ↦ by simpa [hn] using hζseq_ψ n)
    exact hu_not ⟨⟨z, j₀⟩, hp_j₀, hu_eq.symm⟩
  -- Step 3: `x ∈ W.criticalSet \ V`, so `x = A.dartTraj d₀ t₀` for some `(d₀, t₀)`.
  obtain ⟨d₀, t₀, ht₀, hx_eq⟩ := A.exists_dartTraj_of_mem_criticalSet hx_crit hx_notV
  obtain ⟨_, _, r₀, e₀, hr₀, hmax₀, hsrc₀, he₀0, htgt₀, hpol₀, hc₀,
    hloc₀⟩ := A.dartTraj_isRegularTraj d₀ t₀ ht₀
  have hside₀ := A.dartTraj_side_data d₀ t₀ ht₀ hr₀ hmax₀ hsrc₀ he₀0
    htgt₀ hpol₀ hc₀ hloc₀
  have hseq : ∀ n : ℕ, ∃ r ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) 1,
      g r ∈ e₀.source ∧ ‖e₀ (g r)‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hn2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hU_open :
        IsOpen (e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1))) :=
      e₀.continuousOn.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball
    have hx_mem :
        x ∈ e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1)) :=
      ⟨hx_eq ▸ hsrc₀, by rw [mem_preimage, ← hx_eq, he₀0]; exact Metric.mem_ball_self hn1⟩
    have hf1 : ∃ᶠ r in 𝓝[<] (1 : ℝ),
        g r ∈ e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) (1 / ((n : ℝ) + 1)) :=
      Filter.frequently_map.mp (clusterPt_iff_frequently.mp hx_cl _ (hU_open.mem_nhds hx_mem))
    have hev1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) 1 :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨r, ⟨hr_src, hr_b⟩, hr_I⟩ := (hf1.and_eventually hev1).exists
    exact ⟨r, hr_I, hr_src, mem_ball_zero_iff.mp hr_b⟩
  choose rseq hrseq_I hrseq_src hrseq_norm using hseq
  have hrseq_01 : ∀ n, rseq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by have h1 := (hrseq_I n).1
        have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith,
     (hrseq_I n).2⟩
  let wseq : ℕ → ℂ := fun n ↦ e₀ (g (rseq n))
  have hwseq_ball : ∀ n, wseq n ∈ Metric.ball (0 : ℂ) r₀ := fun n ↦
    htgt₀ ▸ e₀.map_source (hrseq_src n)
  have hwseq_im_ne : ∀ n, (wseq n).im ≠ 0 := fun n him0 ↦ by
    have hcrit_loc := (localStructure_regularCritical hq W (hx_eq ▸ (A.dartTraj_isRegularTraj d₀
      t₀ ht₀).1) hr₀ hmax₀ hsrc₀ he₀0 htgt₀ hpol₀ hc₀).2.2
    have hmem :
        g (rseq n) ∈ e₀.symm '' {w : ℂ | w ∈ Metric.ball (0 : ℂ) r₀ ∧ w.im = 0} :=
      ⟨wseq n, ⟨hwseq_ball n, him0⟩, e₀.left_inv (hrseq_src n)⟩
    have hcrit_g : g (rseq n) ∈ W.criticalSet := (hcrit_loc.symm ▸ hmem).2
    exact (W.mem_criticalSet_iff.mp hcrit_g p) (hg_mem_U (rseq n) (hrseq_01 n))
  have hwseq_lim : Tendsto wseq atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    exact lt_trans (hrseq_norm n) (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)
  have hru_lim : Tendsto (fun n : ℕ ↦ ((rseq n : ℝ) : ℂ) * u) atTop (𝓝 u) := by
    have hr_lim : Tendsto rseq atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2))
        (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
        (fun n ↦ (hrseq_I n).1.le) (fun n ↦ (hrseq_I n).2.le)
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul_const u
    simpa [one_mul] using h
  -- Either `0 < (wseq n).im` frequently or `(wseq n).im < 0` frequently.
  by_cases hpos : ∃ᶠ n in atTop, 0 < (wseq n).im
  · obtain ⟨n₀, _, hn₀⟩ := (Filter.frequently_atTop.mp hpos) 0
    have h1 := hside₀.1 (wseq n₀) (hwseq_ball n₀) hn₀
    rw [e₀.left_inv (hrseq_src n₀)] at h1
    have hp_eq : A.pSec d₀ = p := by
      by_contra hne_p
      exact Set.disjoint_left.mp (W.pairwise_disjoint hne_p) h1.1 (hg_mem_U _ (hrseq_01 n₀))
    have hexp_lim : Tendsto (fun n : ℕ ↦ A.CSec d₀ *
        Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ((t₀ : ℂ) + wseq n)))
        atTop (𝓝 (A.CSec d₀ *
          Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (t₀ : ℂ)))) := by
      have hadd : Tendsto (fun n : ℕ ↦ (t₀ : ℂ) + wseq n) atTop (𝓝 (t₀ : ℂ)) := by
        simpa using tendsto_const_nhds.add hwseq_lim
      exact tendsto_const_nhds.mul
        (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hadd))
    have heq_u := tendsto_nhds_unique_of_frequently_eq hru_lim hexp_lim
      (hpos.mono fun n hn ↦ by
        have h := hside₀.1 (wseq n) (hwseq_ball n) hn
        rw [e₀.left_inv (hrseq_src n), hp_eq, hg_ψ _ (hrseq_01 n)] at h
        exact h.2)
    exact ⟨d₀, t₀, ht₀, hp_eq, heq_u.symm⟩
  · have hneg : ∀ᶠ n in atTop, (wseq n).im < 0 := by
      rw [Filter.not_frequently] at hpos
      exact hpos.mono fun n hn ↦ lt_of_le_of_ne (not_lt.mp hn) (hwseq_im_ne n)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hneg
    have h1 := hside₀.2 (wseq n₀) (hwseq_ball n₀) (hn₀ n₀ le_rfl)
    rw [e₀.left_inv (hrseq_src n₀)] at h1
    have hp_rot : A.pSec (A.rotPerm⁻¹ d₀) = p := by
      by_contra hne_p
      exact Set.disjoint_left.mp (W.pairwise_disjoint hne_p) h1.1 (hg_mem_U _ (hrseq_01 n₀))
    have hexp_lim : Tendsto (fun n : ℕ ↦ A.CSec (A.rotPerm⁻¹ d₀) *
        Complex.exp (-Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * ((t₀ : ℂ) + wseq n)))
        atTop (𝓝 (A.CSec (A.rotPerm⁻¹ d₀) *
          Complex.exp (-Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (t₀ : ℂ)))) := by
      have hadd : Tendsto (fun n : ℕ ↦ (t₀ : ℂ) + wseq n) atTop (𝓝 (t₀ : ℂ)) := by
        simpa using tendsto_const_nhds.add hwseq_lim
      exact tendsto_const_nhds.mul
        (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hadd))
    have heq_u := tendsto_nhds_unique_of_frequently_eq hru_lim hexp_lim
      (hneg.frequently.mono fun n hn ↦ by
        have h := hside₀.2 (wseq n) (hwseq_ball n) hn
        rw [e₀.left_inv (hrseq_src n), hp_rot, hg_ψ _ (hrseq_01 n)] at h
        exact h.2)
    -- Convert to `d₁ = A.dartRev d₀` and `t₁ = A.dartLen d₀ - t₀`.
    let d₁ := A.dartRev d₀
    have hfstep : A.faceStep d₁ = A.rotPerm⁻¹ d₀ := by
      rw [A.faceStep_def]; dsimp only [d₁]; rw [A.dartRev_dartRev]
    have hp₁ : A.pSec d₁ = p := by rw [← A.pSec_faceStep d₁, hfstep, hp_rot]
    have hL₁ : A.dartLen d₁ = A.dartLen d₀ := A.dartLen_dartRev d₀
    have ht₁ : A.dartLen d₀ - t₀ ∈ Set.Ioo 0 (A.dartLen d₁) := by
      rw [hL₁]; exact ⟨sub_pos.mpr ht₀.2, by linarith [ht₀.1]⟩
    refine ⟨d₁, A.dartLen d₀ - t₀, ht₁, hp₁, ?_⟩
    have hCstep := A.CSec_faceStep d₁
    rw [hfstep, hp₁, hL₁] at hCstep
    rw [heq_u, hCstep, mul_assoc (A.CSec d₁), ← Complex.exp_add]
    congr 2; push_cast; ring

/-! ### Face cycle sums, exact perimeter, and face bijection -/

/-- Cumulative arc length along the first `k` darts of the `faceStep`-orbit starting at `d`. -/
def faceCycleSum (d : A.Dart) : ℕ → ℝ
  | 0 => 0
  | k + 1 => faceCycleSum d k + A.dartLen ((A.facePermDart ^ k) d)

private theorem pSec_facePermDart_pow (d : A.Dart) (k : ℕ) :
    A.pSec ((A.facePermDart ^ k) d) = A.pSec d := by
  simpa only [zpow_natCast] using A.facePermDart_zpow_pSec (k : ℤ) d

private theorem CSec_facePermDart_pow (d : A.Dart) (k : ℕ) :
    A.CSec ((A.facePermDart ^ k) d) = A.CSec d *
      Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) *
        (A.faceCycleSum d k : ℂ)) := by
  induction k with
  | zero => simp [faceCycleSum]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, A.facePermDart_apply, A.CSec_faceStep, ih,
      A.pSec_facePermDart_pow d m, mul_assoc, ← Complex.exp_add]
    congr 2; simp only [faceCycleSum]; push_cast; ring

private theorem faceCycleSum_strictMono (d : A.Dart) : StrictMono (A.faceCycleSum d) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    simp only [faceCycleSum]
    linarith [A.dartLen_pos ((A.facePermDart ^ k) d)]

private theorem minimalPeriod_facePermDart_pos (d : A.Dart) :
    0 < Function.minimalPeriod A.facePermDart d := by
  have hper : d ∈ Function.periodicPts A.facePermDart := by
    obtain ⟨k, hk_pos, hk_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite A.facePermDart)
    refine ⟨k, hk_pos, ?_⟩
    change (A.facePermDart^[k]) d = d
    rw [Equiv.Perm.iterate_eq_pow, hk_eq]; rfl
  exact Function.minimalPeriod_pos_of_mem_periodicPts hper

private theorem faceCycleSum_minimalPeriod_eq_facePerimeter (d : A.Dart) :
    A.faceCycleSum d (Function.minimalPeriod A.facePermDart d) =
      A.toRibbonGraph.facePerimeterLinearMap A.edgeLen
        (A.toRibbonGraph.faceOf (A.toD d)) := by
  set σ : Equiv.Perm A.Dart := A.facePermDart
  set m := Function.minimalPeriod σ d
  have hsum_range : ∀ n : ℕ,
      A.faceCycleSum d n = ∑ k ∈ Finset.range n, A.dartLen ((σ ^ k) d) := by
    intro n; induction n with
    | zero => simp [faceCycleSum]
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl
  rw [hsum_range m, RibbonGraph.facePerimeterLinearMap_apply]
  refine Finset.sum_nbij (fun k ↦ A.toD ((σ ^ k) d)) ?_ ?_ ?_ ?_
  · intro k _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [A.toRibbonGraph.faceOf_eq_faceOf_iff, Equiv.Perm.sameCycle_comm]
    exact ⟨(k : ℤ), by rw [zpow_natCast]; rfl⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have heq' : (σ ^ k₁) d = (σ ^ k₂) d := heq
    have h1 : σ^[k₁] d = σ^[k₂] d := by simpa only [Equiv.Perm.iterate_eq_pow] using heq'
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hk₁)
      (Finset.mem_range.mp hk₂) h1
  · intro d' hd'
    rw [Finset.mem_coe, Finset.mem_filter] at hd'
    have hcyc : σ.SameCycle d (A.ofD d') :=
      Equiv.Perm.sameCycle_comm.mp (A.toRibbonGraph.faceOf_eq_faceOf_iff.mp hd'.2)
    obtain ⟨n, hn⟩ := hcyc
    have hm_pos : 0 < m := A.minimalPeriod_facePermDart_pos d
    have hσm : (σ ^ m) d = d := by
      simpa only [Equiv.Perm.iterate_eq_pow] using Function.iterate_minimalPeriod (f := σ) (x := d)
    let k : ℕ := n.natMod m
    have hk_lt : k < m := by
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      have h1 : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
      have h2 : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n hm_ne
      dsimp only [k, Int.natMod]; omega
    refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt), ?_⟩
    have hpow_z : ∀ (q : ℤ), (σ ^ (q * (m : ℤ))) d = d := by
      intro q; induction q with
      | zero => simp
      | succ r ih =>
        rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hσm, ih]
      | pred r ih =>
        have hinv : (σ ^ (-(m : ℤ))) d = d := by
          have := congrArg (σ ^ (-(m : ℤ))) hσm
          rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            Equiv.Perm.one_apply] at this
          exact this.symm
        rw [sub_mul, one_mul, zpow_sub, Equiv.Perm.mul_apply, ← zpow_neg, hinv, ih]
    have hdiv : n = (k : ℤ) + (n / (m : ℤ)) * (m : ℤ) := by
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n hm_ne
      have hk_eq : (k : ℤ) = n % (m : ℤ) := by dsimp only [k, Int.natMod]; omega
      linarith [Int.ediv_mul_add_emod n (m : ℤ)]
    change (σ ^ k) d = A.ofD d'
    rw [← hn, hdiv, zpow_add, Equiv.Perm.mul_apply, hpow_z, zpow_natCast]
  · intro k _
    rw [RibbonGraph.dartWeight_def]
    exact (A.edgeLen_edgeOf ((σ ^ k) d)).symm

/-- Given `d : A.Dart` with minimal face period `m` and any `θ ∈ [0, faceCycleSum d m)` whose
boundary phase avoids `A.vertexPhaseSet (A.pSec d)`, there exist `k < m` and
`t ∈ (0, dartLen d_k)` with `θ = faceCycleSum d k + t`. -/
private theorem exists_hit_on_face (d : A.Dart) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθm : θ < A.faceCycleSum d (Function.minimalPeriod A.facePermDart d))
    (hnot : A.CSec d *
        Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * (θ : ℂ)) ∉
      A.vertexPhaseSet (A.pSec d)) :
    ∃ k < Function.minimalPeriod A.facePermDart d,
      ∃ t ∈ Set.Ioo 0 (A.dartLen ((A.facePermDart ^ k) d)),
        θ = A.faceCycleSum d k + t ∧
        A.CSec ((A.facePermDart ^ k) d) *
          Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * (t : ℂ)) =
        A.CSec d *
          Complex.exp (Complex.I * ((2 * Real.pi / L (A.pSec d).1 : ℝ) : ℂ) * (θ : ℂ)) := by
  set m := Function.minimalPeriod A.facePermDart d
  have hex : ∃ k, k < m ∧ A.faceCycleSum d k ≤ θ ∧ θ < A.faceCycleSum d (k + 1) := by
    have haux : ∀ n : ℕ, θ < A.faceCycleSum d n →
        ∃ k, k < n ∧ A.faceCycleSum d k ≤ θ ∧ θ < A.faceCycleSum d (k + 1) := by
      intro n; induction n with
      | zero => intro h; simp only [faceCycleSum] at h; linarith
      | succ r ih =>
        intro hlt
        by_cases hr : A.faceCycleSum d r ≤ θ
        · exact ⟨r, Nat.lt_succ_self r, hr, hlt⟩
        · obtain ⟨k, hkr, hk1, hk2⟩ := ih (not_le.mp hr)
          exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩
    exact haux m hθm
  obtain ⟨k, hkm, hk_le, hk_lt⟩ := hex
  let t : ℝ := θ - A.faceCycleSum d k
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne (sub_nonneg.mpr hk_le) (fun h0 ↦ hnot ?_)
    have hθ_eq : θ = A.faceCycleSum d k := (sub_eq_zero.mp h0.symm)
    refine ⟨(A.facePermDart ^ k) d, A.pSec_facePermDart_pow d k, ?_⟩
    rw [A.CSec_facePermDart_pow d k, hθ_eq]
  have ht_lt : t < A.dartLen ((A.facePermDart ^ k) d) := by
    simp only [faceCycleSum] at hk_lt; linarith
  refine ⟨k, hkm, t, ⟨ht_pos, ht_lt⟩, by ring, ?_⟩
  rw [A.CSec_facePermDart_pow d k, mul_assoc, ← Complex.exp_add]
  congr 2; dsimp only [t]; push_cast; ring

omit [PreconnectedSpace X] in
private theorem exists_phase_notMem_vertexPhaseSet (p : P) {C : ℂ} (hC : C ≠ 0) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (L p.1),
      C * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (θ : ℂ)) ∉
        A.vertexPhaseSet p := by
  have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
  let f : ℝ → ℂ := fun θ ↦
    C * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (θ : ℂ))
  have hf_inj : Set.InjOn f (Set.Ioo 0 (L p.1)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hexp := mul_left_cancel₀ hC heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, one_mul, add_zero, mul_zero, zero_add, sub_zero, mul_one] at him
    rw [show (2 : ℂ).re = 2 by rfl] at him
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiv : θ₁ / L p.1 = θ₂ / L p.1 + (n : ℝ) := by
      have h1 : (2 * Real.pi) * (θ₁ / L p.1) = (2 * Real.pi) * (θ₂ / L p.1 + (n : ℝ)) := by
        have := him; ring_nf at this ⊢; linarith
      exact mul_left_cancel₀ h2pi h1
    have hmul : θ₁ = θ₂ + (n : ℝ) * L p.1 := by
      have := congrArg (· * L p.1) hdiv
      field_simp [hLp.ne'] at this; linarith
    have hn0 : n = 0 := by
      have hlt : (n : ℝ) < 1 := by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      have hgt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      have h1 : n < 1 := by exact_mod_cast hlt
      have h2 : (-1 : ℤ) < n := by exact_mod_cast hgt
      omega
    rw [hn0, Int.cast_zero, zero_mul, add_zero] at hmul
    exact hmul
  have himg_inf : (f '' Set.Ioo 0 (L p.1)).Infinite := (Set.Ioo_infinite hLp).image hf_inj
  obtain ⟨u, ⟨θ, hθ, rfl⟩, hu_not⟩ :=
    (himg_inf.sdiff (A.finite_vertexPhaseSet p)).nonempty
  exact ⟨θ, hθ, hu_not⟩

private theorem faceCycleSum_minimalPeriod_eq_L (d : A.Dart) :
    A.faceCycleSum d (Function.minimalPeriod A.facePermDart d) = L (A.pSec d).1 := by
  set σ : Equiv.Perm A.Dart := A.facePermDart
  set m := Function.minimalPeriod σ d
  set p := A.pSec d
  have hm_pos : 0 < m := A.minimalPeriod_facePermDart_pos d
  have hLp : 0 < L p.1 := (hq.isStrebelRingPole p.2).1
  have hσm : (σ ^ m) d = d := by
    simpa only [Equiv.Perm.iterate_eq_pow] using Function.iterate_minimalPeriod (f := σ) (x := d)
  have hC_ne : A.CSec d ≠ 0 := by
    intro h0; have := A.norm_CSec d; rw [h0, norm_zero] at this; norm_num at this
  have hC_loop := A.CSec_facePermDart_pow d m
  rw [hσm] at hC_loop
  have hexp1 : Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
      (A.faceCycleSum d m : ℂ)) = 1 := by
    apply mul_left_cancel₀ hC_ne
    rw [mul_one]; exact hC_loop.symm
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨n, hn⟩ := hexp1
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, add_zero,
    mul_zero, zero_add, sub_zero, mul_one] at him
  rw [show (2 : ℂ).re = 2 by rfl] at him
  have hsum_eq : A.faceCycleSum d m = (n : ℝ) * L p.1 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiv : A.faceCycleSum d m / L p.1 = (n : ℝ) := by
      have h1 : (2 * Real.pi) * (A.faceCycleSum d m / L p.1) = (2 * Real.pi) * (n : ℝ) := by
        have := him; ring_nf at this ⊢; linarith
      exact mul_left_cancel₀ h2pi h1
    have := congrArg (· * L p.1) hdiv
    field_simp [hLp.ne'] at this; linarith
  have hsum_pos : 0 < A.faceCycleSum d m := by
    have := A.faceCycleSum_strictMono d hm_pos; simpa only [faceCycleSum] using this
  have hn_pos : 1 ≤ n := by
    have h0 : (0 : ℝ) < (n : ℝ) := by nlinarith
    have h1 : (0 : ℤ) < n := by exact_mod_cast h0
    omega
  by_cases hn1 : n = 1
  · rw [hsum_eq, hn1, Int.cast_one, one_mul]
  · exfalso
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ n)
    obtain ⟨θ, hθ, hθ_not⟩ := A.exists_phase_notMem_vertexPhaseSet p hC_ne
    have hper_exp :
        Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (L p.1 : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (L p.1 : ℂ) =
        2 * Real.pi * Complex.I by push_cast; field_simp [hLp.ne']]
      exact Complex.exp_two_pi_mul_I
    have hph_shift : A.CSec d * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) *
          ((θ + L p.1 : ℝ) : ℂ)) =
        A.CSec d * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (θ : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, hper_exp, mul_one]
    have hθ_lt : θ < A.faceCycleSum d m := by nlinarith [hθ.2]
    have hθL_lt : θ + L p.1 < A.faceCycleSum d m := by nlinarith [hθ.2]
    obtain ⟨k₁, hk₁, t₁, ht₁, hθ₁, hph₁⟩ :=
      A.exists_hit_on_face d hθ.1.le hθ_lt hθ_not
    obtain ⟨k₂, hk₂, t₂, ht₂, hθ₂, hph₂⟩ :=
      A.exists_hit_on_face d (by linarith [hθ.1]) hθL_lt (by rw [hph_shift]; exact hθ_not)
    have huniq := A.unique_dart_time_of_phase ht₁ ht₂
      ((A.pSec_facePermDart_pow d k₁).trans (A.pSec_facePermDart_pow d k₂).symm)
      (by
        rw [A.pSec_facePermDart_pow d k₁, A.pSec_facePermDart_pow d k₂,
          hph₁, hph₂, hph_shift])
    have hk_eq : k₁ = k₂ := Function.iterate_injOn_Iio_minimalPeriod hk₁ hk₂ (by
      simpa only [Equiv.Perm.iterate_eq_pow] using huniq.1)
    rw [hk_eq, huniq.2] at hθ₁
    linarith

/-- Every face of `A.toRibbonGraph` has perimeter equal to the Strebel circumference `L p` of the
pole `p` lying in its left ring domain. -/
theorem facePerimeter_eq_L (d : A.Dart) :
    A.toRibbonGraph.facePerimeterLinearMap A.edgeLen
        (A.toRibbonGraph.faceOf (A.toD d)) =
      L (A.pSec d).1 := by
  rw [← A.faceCycleSum_minimalPeriod_eq_facePerimeter d, A.faceCycleSum_minimalPeriod_eq_L d]

theorem faceToPole_injective : Function.Injective A.faceToPole := by
  intro f₁ f₂ hfeq
  obtain ⟨d₁', rfl⟩ := A.toRibbonGraph.faceOf_surjective f₁
  obtain ⟨d₂', rfl⟩ := A.toRibbonGraph.faceOf_surjective f₂
  let d₁ : A.Dart := A.ofD d₁'
  let d₂ : A.Dart := A.ofD d₂'
  have hd₁ : d₁' = A.toD d₁ := rfl
  have hd₂ : d₂' = A.toD d₂ := rfl
  rw [hd₁, hd₂] at hfeq ⊢
  have hp : A.pSec d₁ = A.pSec d₂ := hfeq
  set p := A.pSec d₁
  have hC₁_ne : A.CSec d₁ ≠ 0 := by
    intro h0; have := A.norm_CSec d₁; rw [h0, norm_zero] at this; norm_num at this
  have hC₂_ne : A.CSec d₂ ≠ 0 := by
    intro h0; have := A.norm_CSec d₂; rw [h0, norm_zero] at this; norm_num at this
  obtain ⟨θ₁, hθ₁, hθ₁_not⟩ := A.exists_phase_notMem_vertexPhaseSet p hC₁_ne
  let u : ℂ := A.CSec d₁ *
    Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (θ₁ : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_mul, A.norm_CSec d₁, one_mul,
      show Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (θ₁ : ℂ) =
        (((2 * Real.pi / L p.1 * θ₁ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hw_norm : ‖u * (A.CSec d₂)⁻¹‖ = 1 := by
    rw [norm_mul, hu_norm, one_mul, norm_inv, A.norm_CSec d₂, inv_one]
  obtain ⟨θ₂, hθ₂, hθ₂_exp⟩ := exists_angle_Ico (hq.isStrebelRingPole p.2).1 hw_norm
  have hph₂_eq : A.CSec d₂ *
      Complex.exp (Complex.I *
        ((2 * Real.pi / L (A.pSec d₂).1 : ℝ) : ℂ) * (θ₂ : ℂ)) = u := by
    rw [← hp, hθ₂_exp, mul_comm u, ← mul_assoc, mul_inv_cancel₀ hC₂_ne, one_mul]
  have hθ₁_lt : θ₁ < A.faceCycleSum d₁ (Function.minimalPeriod A.facePermDart d₁) := by
    rw [A.faceCycleSum_minimalPeriod_eq_L d₁]; exact hθ₁.2
  have hθ₂_lt : θ₂ < A.faceCycleSum d₂ (Function.minimalPeriod A.facePermDart d₂) := by
    rw [A.faceCycleSum_minimalPeriod_eq_L d₂, ← hp]; exact hθ₂.2
  obtain ⟨k₁, _, t₁, ht₁, _, hhit₁⟩ :=
    A.exists_hit_on_face d₁ hθ₁.1.le hθ₁_lt hθ₁_not
  obtain ⟨k₂, _, t₂, ht₂, _, hhit₂⟩ :=
    A.exists_hit_on_face d₂ hθ₂.1 hθ₂_lt (by rw [hph₂_eq, ← hp]; exact hθ₁_not)
  have huniq := A.unique_dart_time_of_phase ht₁ ht₂
    (by rw [A.pSec_facePermDart_pow d₁ k₁, A.pSec_facePermDart_pow d₂ k₂]; exact hp)
    (by
      rw [A.pSec_facePermDart_pow d₁ k₁, A.pSec_facePermDart_pow d₂ k₂,
        hhit₁, hhit₂, hph₂_eq])
  have hf1 : A.toRibbonGraph.faceOf (A.toD ((A.facePermDart ^ k₁) d₁)) =
      A.toRibbonGraph.faceOf (A.toD d₁) :=
    A.toRibbonGraph.faceOf_eq_faceOf_iff.mpr
      (Equiv.Perm.sameCycle_comm.mp ⟨(k₁ : ℤ), by rw [zpow_natCast]; rfl⟩)
  have hf2 : A.toRibbonGraph.faceOf (A.toD ((A.facePermDart ^ k₂) d₂)) =
      A.toRibbonGraph.faceOf (A.toD d₂) :=
    A.toRibbonGraph.faceOf_eq_faceOf_iff.mpr
      (Equiv.Perm.sameCycle_comm.mp ⟨(k₂ : ℤ), by rw [zpow_natCast]; rfl⟩)
  rw [← hf1, huniq.1, hf2]

theorem faceToPole_surjective : Function.Surjective A.faceToPole := by
  intro p
  obtain ⟨θ, _, hθ_not⟩ := A.exists_phase_notMem_vertexPhaseSet p one_ne_zero
  let u : ℂ := 1 * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (θ : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [one_mul,
      show Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * (θ : ℂ) =
        (((2 * Real.pi / L p.1 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  obtain ⟨d, _, _, hp_eq, _⟩ := A.exists_dart_time_of_phase p hu_norm hθ_not
  exact ⟨A.toRibbonGraph.faceOf (A.toD d), hp_eq⟩

/-- Canonical bijection between faces of `A.toRibbonGraph` and the pole set `P`. -/
def faceEquiv : A.toRibbonGraph.Face ≃ P :=
  Equiv.ofBijective A.faceToPole ⟨A.faceToPole_injective, A.faceToPole_surjective⟩

@[simp] theorem faceEquiv_faceOf (d : A.Dart) :
    A.faceEquiv (A.toRibbonGraph.faceOf (A.toD d)) = A.pSec d := rfl

/-- The face perimeter of any face `f` equals `L (A.faceEquiv f)`. -/
theorem facePerimeter_eq_L_faceEquiv (f : A.toRibbonGraph.Face) :
    A.toRibbonGraph.facePerimeterLinearMap A.edgeLen f = L (A.faceEquiv f).1 := by
  obtain ⟨d', rfl⟩ := A.toRibbonGraph.faceOf_surjective f
  exact A.facePerimeter_eq_L (A.ofD d')

/-! ### Connectedness of `A.toRibbonGraph` -/

private theorem mem_iff_zpow_of_step {α : Type*} (σ : Equiv.Perm α) (S : Set α)
    (hS : ∀ x, x ∈ S ↔ σ x ∈ S) (n : ℤ) (x : α) : x ∈ S ↔ (σ ^ n) x ∈ S := by
  induction n generalizing x with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih, hS]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    have hinv : ∀ y, y ∈ S ↔ σ⁻¹ y ∈ S := fun y ↦ by
      rw [hS (σ⁻¹ y), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [← ih, hinv]

/-- The critical ribbon graph `A.toRibbonGraph` is connected. -/
theorem isConnected : A.toRibbonGraph.IsConnected := by
  rw [RibbonGraph.isConnected_iff]
  have hne_P : P.Nonempty := Finset.card_pos.mp (by omega)
  have hne_D : Nonempty A.toRibbonGraph.D := by
    obtain ⟨p₀, hp₀⟩ := hne_P
    obtain ⟨f, _⟩ := A.faceToPole_surjective ⟨p₀, hp₀⟩
    obtain ⟨d, _⟩ := A.toRibbonGraph.faceOf_surjective f
    exact ⟨d⟩
  refine ⟨hne_D, ⟨fun d₀ d₁ ↦ ?_⟩⟩
  let G := A.toRibbonGraph.monodromyGroup
  let C : Set A.Dart := {d | ∃ g : G, g • d₀ = A.toD d}
  -- Helper: any subset of darts invariant under `rotPerm` and `dartRev` induces an open set in `X`.
  let U : Set A.Dart → Set X := fun S ↦
    (⋃ (p : P) (_ : ∃ d ∈ S, A.pSec d = p), W.U p) ∪
    (⋃ (z : V) (_ : ∃ j : Fin (A.deg z), ⟨z, j⟩ ∈ S), {z.1}) ∪
    (⋃ (d : A.Dart) (_ : d ∈ S), A.dartTraj d '' Set.Ioo 0 (A.dartLen d))
  have hinv_C :
      (∀ d, d ∈ C ↔ A.rotPerm d ∈ C) ∧ (∀ d, d ∈ C ↔ A.dartRev d ∈ C) := by
    constructor
    · intro d; constructor
      · rintro ⟨g, hg⟩
        refine ⟨⟨A.toRibbonGraph.rot, A.toRibbonGraph.rot_mem_monodromyGroup⟩ * g, ?_⟩
        rw [mul_smul, hg]; rfl
      · rintro ⟨g, hg⟩
        refine ⟨⟨A.toRibbonGraph.rot, A.toRibbonGraph.rot_mem_monodromyGroup⟩⁻¹ * g, ?_⟩
        rw [mul_smul, hg]
        change A.toD (A.rotPerm⁻¹ (A.rotPerm d)) = A.toD d
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · intro d; constructor
      · rintro ⟨g, hg⟩
        refine ⟨⟨A.toRibbonGraph.edgeRev,
          A.toRibbonGraph.edgeRev_mem_monodromyGroup⟩ * g, ?_⟩
        rw [mul_smul, hg]
        exact congrArg A.toD (A.edgeRevPerm_apply d)
      · rintro ⟨g, hg⟩
        refine ⟨⟨A.toRibbonGraph.edgeRev,
          A.toRibbonGraph.edgeRev_mem_monodromyGroup⟩ * g, ?_⟩
        rw [mul_smul, hg]
        change A.toD (A.edgeRevPerm (A.dartRev d)) = A.toD d
        rw [A.edgeRevPerm_apply, A.dartRev_dartRev]
  have hinv_Cc :
      (∀ d, d ∈ Cᶜ ↔ A.rotPerm d ∈ Cᶜ) ∧
      (∀ d, d ∈ Cᶜ ↔ A.dartRev d ∈ Cᶜ) :=
    ⟨fun d ↦ not_congr (hinv_C.1 d), fun d ↦ not_congr (hinv_C.2 d)⟩
  have hopen_U : ∀ S : Set A.Dart,
      (∀ d, d ∈ S ↔ A.rotPerm d ∈ S) →
      (∀ d, d ∈ S ↔ A.dartRev d ∈ S) → IsOpen (U S) := by
    intro S hrot hrev
    have hrot_inv : ∀ d, d ∈ S ↔ A.rotPerm⁻¹ d ∈ S := fun d ↦ by
      rw [hrot (A.rotPerm⁻¹ d), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hsame_v :
        ∀ (z : V) (j₁ j₂ : Fin (A.deg z)), ⟨z, j₁⟩ ∈ S → ⟨z, j₂⟩ ∈ S := by
      intro z j₁ j₂ hj₁
      obtain ⟨n, hn⟩ :=
        (A.rotPerm_sameCycle_iff (d₁ := ⟨z, j₁⟩) (d₂ := ⟨z, j₂⟩)).mpr rfl
      rw [← hn]; exact (mem_iff_zpow_of_step A.rotPerm S hrot n ⟨z, j₁⟩).mp hj₁
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with (hxP | hxV) | hxE
    · simp only [mem_iUnion] at hxP
      obtain ⟨p, ⟨d, hdS, hdp⟩, hxp⟩ := hxP
      refine Filter.mem_of_superset ((W.isOpen_U p).mem_nhds hxp) fun y hy ↦
        Or.inl (Or.inl (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨⟨d, hdS, hdp⟩, hy⟩⟩))
    · simp only [mem_iUnion, mem_singleton_iff] at hxV
      obtain ⟨z, ⟨j₀, hj₀S⟩, rfl⟩ := hxV
      refine Filter.mem_of_superset ((A.eOf z).open_source.mem_nhds (A.hz_src z)) fun y hy ↦ ?_
      have hwy : A.eOf z y ∈ Metric.ball (0 : ℂ) (A.rOf z) :=
        (A.he_tgt z) ▸ (A.eOf z).map_source hy
      rcases mem_ball_iff_mem_criticalRay_or_sector (A.hr_pos z) (A.two_le_deg z) hwy with
          ⟨j, t, ht, hray⟩ | ⟨j, ζ, hζ, hsec⟩
      · by_cases ht0 : t = 0
        · rw [ht0, Complex.ofReal_zero, zero_mul] at hray
          have hyz : y = z.1 := (A.eOf z).injOn hy (A.hz_src z) (hray.trans (A.he_zero z).symm)
          exact Or.inl (Or.inr
            (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨⟨j₀, hj₀S⟩, hyz⟩⟩))
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          let s : ℝ := t ^ ((A.deg z : ℝ) / 2)
          have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
          have hkpos : (0 : ℝ) < (A.deg z : ℝ) := by exact_mod_cast A.deg_pos z
          have hs_lt : s < A.rad z := by
            rw [A.rad_def]; exact Real.rpow_lt_rpow ht.1 ht.2 (by positivity)
          have hsc : sectorCoord (A.deg z) j (s : ℂ) = A.eOf z y := by
            rw [hray, sectorCoord_ofReal_pos j hs_pos]
            congr 2; dsimp only [s]
            rw [← Real.rpow_mul ht.1,
              show ((A.deg z : ℝ) / 2) * (2 / (A.deg z : ℝ)) = 1 by field_simp [hkpos.ne'],
              Real.rpow_one]
          have hy_traj : A.dartTraj ⟨z, j⟩ s = y := by
            rw [A.dartTraj_eqOn_rayMap ⟨z, j⟩ ⟨hs_pos, hs_lt⟩, A.rayMap_def, hsc,
              (A.eOf z).left_inv hy]
          have hs_Ioo : s ∈ Set.Ioo 0 (A.dartLen ⟨z, j⟩) :=
            ⟨hs_pos, lt_of_lt_of_le hs_lt (A.rad_le_dartLen ⟨z, j⟩)⟩
          exact Or.inr (mem_iUnion.mpr ⟨⟨z, j⟩,
            mem_iUnion.mpr ⟨hsame_v z j₀ j hj₀S, ⟨s, hs_Ioo, hy_traj⟩⟩⟩)
      · have hy_eq : (A.eOf z).symm (sectorCoord (A.deg z) j ζ) = y := by
          rw [hsec, (A.eOf z).left_inv hy]
        have hy_U : y ∈ W.U (A.pSec ⟨z, j⟩) := hy_eq ▸ (A.sectorData_spec ⟨z, j⟩ hζ).1
        exact Or.inl (Or.inl (mem_iUnion.mpr ⟨A.pSec ⟨z, j⟩,
          mem_iUnion.mpr ⟨⟨⟨z, j⟩, hsame_v z j₀ j hj₀S, rfl⟩, hy_U⟩⟩))
    · simp only [mem_iUnion, mem_image] at hxE
      obtain ⟨d, hdS, t, ht, rfl⟩ := hxE
      obtain ⟨_, _, r₀, e₀, hr₀, hmax₀, hsrc₀, he₀0, htgt₀, hpol₀, hc₀,
        hloc₀⟩ := A.dartTraj_isRegularTraj d t ht
      have hside :=
        A.dartTraj_side_data d t ht hr₀ hmax₀ hsrc₀ he₀0 htgt₀ hpol₀ hc₀ hloc₀
      let r₁ : ℝ := min r₀ (min t (A.dartLen d - t))
      have hr₁_pos : 0 < r₁ := lt_min hr₀ (lt_min ht.1 (sub_pos.mpr ht.2))
      have hW₀_open : IsOpen (e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) r₁) :=
        e₀.continuousOn.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball
      have hx_W₀ : A.dartTraj d t ∈ e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) r₁ :=
        ⟨hsrc₀, by rw [mem_preimage, he₀0]; exact Metric.mem_ball_self hr₁_pos⟩
      refine Filter.mem_of_superset (hW₀_open.mem_nhds hx_W₀) fun y ⟨hy_src, hy_b⟩ ↦ ?_
      let w : ℂ := e₀ y
      have hw_r₁ : ‖w‖ < r₁ := mem_ball_zero_iff.mp hy_b
      have hw_r₀ : w ∈ Metric.ball (0 : ℂ) r₀ :=
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hw_r₁ (min_le_left _ _))
      have hy_symm : e₀.symm w = y := e₀.left_inv hy_src
      rcases lt_trichotomy w.im 0 with him_neg | him_zero | him_pos
      · have hy_U : y ∈ W.U (A.pSec (A.rotPerm⁻¹ d)) :=
          hy_symm ▸ (hside.2 w hw_r₀ him_neg).1
        exact Or.inl (Or.inl (mem_iUnion.mpr ⟨A.pSec (A.rotPerm⁻¹ d),
          mem_iUnion.mpr ⟨⟨A.rotPerm⁻¹ d, (hrot_inv d).mp hdS, rfl⟩, hy_U⟩⟩))
      · have hw_real : (w.re : ℂ) = w := Complex.ext rfl (by simp [him_zero])
        have habs_lt_r₁ : |w.re| < r₁ :=
          lt_of_le_of_lt (Complex.abs_re_le_norm w) hw_r₁
        have habs_lt_r₀ : |w.re| < r₀ := lt_of_lt_of_le habs_lt_r₁ (min_le_left _ _)
        have hts_Ioo : t + w.re ∈ Set.Ioo 0 (A.dartLen d) := by
          have h1 : |w.re| < t :=
            lt_of_lt_of_le habs_lt_r₁ (le_trans (min_le_right _ _) (min_le_left _ _))
          have h2 : |w.re| < A.dartLen d - t :=
            lt_of_lt_of_le habs_lt_r₁ (le_trans (min_le_right _ _) (min_le_right _ _))
          rw [abs_lt] at h1 h2
          exact ⟨by linarith, by linarith⟩
        have hy_traj : A.dartTraj d (t + w.re) = y := by
          rw [hloc₀ w.re habs_lt_r₀ hts_Ioo, hw_real, hy_symm]
        exact Or.inr (mem_iUnion.mpr
          ⟨d, mem_iUnion.mpr ⟨hdS, ⟨t + w.re, hts_Ioo, hy_traj⟩⟩⟩)
      · have hy_U : y ∈ W.U (A.pSec d) := hy_symm ▸ (hside.1 w hw_r₀ him_pos).1
        exact Or.inl (Or.inl (mem_iUnion.mpr ⟨A.pSec d,
          mem_iUnion.mpr ⟨⟨d, hdS, rfl⟩, hy_U⟩⟩))
  -- Disjointness of `U C` and `U Cᶜ`.
  have hdisj : Disjoint (U C) (U Cᶜ) := by
    rw [Set.disjoint_left]
    intro x hxC hxCc
    have hface_C : ∀ d, d ∈ C ↔ A.facePermDart d ∈ C := fun d ↦ by
      rw [A.facePermDart_apply, A.faceStep_def, hinv_C.2 d,
        hinv_C.1 (A.rotPerm⁻¹ (A.dartRev d)), ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply]
    rcases hxC with (hxP1 | hxV1) | hxE1
    · simp only [mem_iUnion] at hxP1
      obtain ⟨p₁, ⟨d₁, hd₁C, hp₁⟩, hxp₁⟩ := hxP1
      rcases hxCc with (hxP2 | hxV2) | hxE2
      · simp only [mem_iUnion] at hxP2
        obtain ⟨p₂, ⟨d₂, hd₂Cc, hp₂⟩, hxp₂⟩ := hxP2
        have hp_eq : p₁ = p₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (W.pairwise_disjoint hne) hxp₁ hxp₂
        have hf_eq : A.toRibbonGraph.faceOf (A.toD d₁) =
            A.toRibbonGraph.faceOf (A.toD d₂) :=
          A.faceToPole_injective (by
            simp only [A.faceToPole_faceOf]
            exact hp₁.trans (hp_eq.trans hp₂.symm))
        obtain ⟨n, hn⟩ := A.toRibbonGraph.faceOf_eq_faceOf_iff.mp hf_eq
        have hn' : (A.facePermDart ^ n) d₁ = d₂ := hn
        exact hd₂Cc (hn' ▸ (mem_iff_zpow_of_step A.facePermDart C hface_C n d₁).mp hd₁C)
      · simp only [mem_iUnion, mem_singleton_iff] at hxV2
        obtain ⟨z, _, rfl⟩ := hxV2
        exact (W.mem_criticalSet_iff.mp (A.hV_crit z.2) p₁) hxp₁
      · simp only [mem_iUnion, mem_image] at hxE2
        obtain ⟨d₂, _, t₂, ht₂, rfl⟩ := hxE2
        exact (W.mem_criticalSet_iff.mp (A.dartTraj_isRegularTraj d₂ t₂ ht₂).1 p₁) hxp₁
    · simp only [mem_iUnion, mem_singleton_iff] at hxV1
      obtain ⟨z₁, ⟨j₁, hj₁C⟩, rfl⟩ := hxV1
      rcases hxCc with (hxP2 | hxV2) | hxE2
      · simp only [mem_iUnion] at hxP2
        obtain ⟨p₂, _, hxp₂⟩ := hxP2
        exact (W.mem_criticalSet_iff.mp (A.hV_crit z₁.2) p₂) hxp₂
      · simp only [mem_iUnion, mem_singleton_iff] at hxV2
        obtain ⟨z₂, ⟨j₂, hj₂Cc⟩, hz_eq⟩ := hxV2
        have hz : z₁ = z₂ := Subtype.ext hz_eq
        subst hz
        obtain ⟨n, hn⟩ :=
          (A.rotPerm_sameCycle_iff (d₁ := ⟨z₁, j₁⟩) (d₂ := ⟨z₁, j₂⟩)).mpr rfl
        exact hj₂Cc
          (hn ▸ (mem_iff_zpow_of_step A.rotPerm C hinv_C.1 n ⟨z₁, j₁⟩).mp hj₁C)
      · simp only [mem_iUnion, mem_image] at hxE2
        obtain ⟨d₂, _, t₂, ht₂, hz_eq⟩ := hxE2
        exact (A.dartTraj_isRegularTraj d₂ t₂ ht₂).2.1 (hz_eq.symm ▸ z₁.2)
    · simp only [mem_iUnion, mem_image] at hxE1
      obtain ⟨d₁, hd₁C, t₁, ht₁, rfl⟩ := hxE1
      rcases hxCc with (hxP2 | hxV2) | hxE2
      · simp only [mem_iUnion] at hxP2
        obtain ⟨p₂, _, hxp₂⟩ := hxP2
        exact (W.mem_criticalSet_iff.mp (A.dartTraj_isRegularTraj d₁ t₁ ht₁).1 p₂) hxp₂
      · simp only [mem_iUnion, mem_singleton_iff] at hxV2
        obtain ⟨z₂, _, hz_eq⟩ := hxV2
        exact (A.dartTraj_isRegularTraj d₁ t₁ ht₁).2.1 (hz_eq ▸ z₂.2)
      · simp only [mem_iUnion, mem_image] at hxE2
        obtain ⟨d₂, hd₂Cc, t₂, ht₂, htraj_eq⟩ := hxE2
        rcases (A.dartTraj_eq_iff ht₁ ht₂).mp htraj_eq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hd₂Cc hd₁C
        · exact hd₂Cc ((hinv_C.2 d₁).mp hd₁C)
  -- Covering `U C ∪ U Cᶜ = Set.univ`.
  have hcov : (Set.univ : Set X) ⊆ U C ∪ U Cᶜ := by
    intro x _
    by_cases hx_crit : x ∈ W.criticalSet
    · by_cases hxV : x ∈ V
      · let z : V := ⟨x, hxV⟩
        let d : A.Dart := ⟨z, ⟨0, A.deg_pos z⟩⟩
        by_cases hd : d ∈ C
        · exact Or.inl (Or.inl (Or.inr
            (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨⟨d.2, hd⟩, rfl⟩⟩)))
        · exact Or.inr (Or.inl (Or.inr
            (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨⟨d.2, hd⟩, rfl⟩⟩)))
      · obtain ⟨d, t, ht, rfl⟩ := A.exists_dartTraj_of_mem_criticalSet hx_crit hxV
        by_cases hd : d ∈ C
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨hd, ⟨t, ht, rfl⟩⟩⟩))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨hd, ⟨t, ht, rfl⟩⟩⟩))
    · rw [W.mem_criticalSet_iff] at hx_crit
      push Not at hx_crit
      obtain ⟨p, hxp⟩ := hx_crit
      obtain ⟨f, hfp⟩ := A.faceToPole_surjective p
      obtain ⟨d', rfl⟩ := A.toRibbonGraph.faceOf_surjective f
      let d : A.Dart := A.ofD d'
      have hdp : A.pSec d = p := hfp
      by_cases hd : d ∈ C
      · exact Or.inl (Or.inl (Or.inl
          (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨⟨d, hd, hdp⟩, hxp⟩⟩)))
      · exact Or.inr (Or.inl (Or.inl
          (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨⟨d, hd, hdp⟩, hxp⟩⟩)))
  have hd₀C : A.ofD d₀ ∈ C := ⟨1, one_smul G d₀⟩
  have hne_C : ((Set.univ : Set X) ∩ U C).Nonempty :=
    ⟨(A.ofD d₀).1.1, trivial, Or.inl (Or.inr
      (mem_iUnion.mpr ⟨(A.ofD d₀).1,
        mem_iUnion.mpr ⟨⟨(A.ofD d₀).2, hd₀C⟩, rfl⟩⟩))⟩
  by_contra hnot_C
  have hd₁Cc : A.ofD d₁ ∈ Cᶜ := hnot_C
  have hne_Cc : ((Set.univ : Set X) ∩ U Cᶜ).Nonempty :=
    ⟨(A.ofD d₁).1.1, trivial, Or.inl (Or.inr
      (mem_iUnion.mpr ⟨(A.ofD d₁).1,
        mem_iUnion.mpr ⟨⟨(A.ofD d₁).2, hd₁Cc⟩, rfl⟩⟩))⟩
  obtain ⟨x, _, hxC, hxCc⟩ := isPreconnected_univ (U C) (U Cᶜ)
    (hopen_U C hinv_C.1 hinv_C.2) (hopen_U Cᶜ hinv_Cc.1 hinv_Cc.2) hcov hne_C hne_Cc
  exact Set.disjoint_left.mp hdisj hxC hxCc

end CriticalAtlas

end CriticalGraphSection

end TauCeti.RiemannSurface
