module

public import PaperLib.Geometry.CirclePacking.Basic
public import PaperLib.Geometry.Packing.HyperbolicPackingAngles

import PaperLib.Geometry.Packing.TriangulationFaceBound
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Perron's Method for Hyperbolic Circle Packing Radii

Constructs and proves uniqueness of the interior hyperbolic radius parameters $s : V \to [0, 1)$
for a finite combinatorial triangulation with boundary `(M, d_out)` satisfying $s(v) = 0$ on the
outer boundary (`onOuter M d_out`) and total angle $\Theta_v(s) = 2\pi$ at every interior vertex.

## Main definitions

* `PaperLib.CirclePacking.vertexAngleSum`: total hyperbolic angle around a vertex `v` in a planar
  map `M`.

## Main results

* `PaperLib.CirclePacking.hyperbolicPackingRadii_unique`: uniqueness of interior hyperbolic packing
  radii with prescribed boundary parameters.
* `PaperLib.CirclePacking.exists_hyperbolicPackingRadii`: existence of hyperbolic packing radii
  vanishing on the outer boundary via Perron's method.

## References

* W. P. Thurston (1978--1980), *The Geometry and Topology of Three-Manifolds*, Chapter 13
  (Theorem 13.6.2).
* K. Stephenson (2005), *Introduction to Circle Packing: The Theory of Discrete Analytic
  Functions*, Cambridge University Press, Chapter 6 (ISBN `978-0-521-82356-2`).
* A. F. Beardon and K. Stephenson (1990), *The uniformization theorem for circle packings*,
  *Indiana University Mathematics Journal* **39**, no. 4, 1383--1425
  (DOI: `10.1512/iumj.1990.39.39062`).
-/

public section

namespace PaperLib.CirclePacking

open SimpleGraph Equiv Equiv.Perm

/-! ### 3. Perron's Method for Interior Hyperbolic Radii -/

section PerronRadii

/-- Total hyperbolic angle around a vertex `v` in a planar map `M` for radius parameters `s`. -/
noncomputable def vertexAngleSum {V : Type*} {G : SimpleGraph V} (M : PlanarMap G)
    (s : V → ℝ) (v : V) : ℝ :=
  ∑' d : {d : G.Dart // d.fst = v}, hypAngle (s v) (s d.1.snd) (s (M.rot d.1).snd)

lemma vertexAngleSum_def {V : Type*} {G : SimpleGraph V} (M : PlanarMap G)
    (s : V → ℝ) (v : V) :
    vertexAngleSum M s v =
      ∑' d : {d : G.Dart // d.fst = v}, hypAngle (s v) (s d.1.snd) (s (M.rot d.1).snd) := by rfl

private lemma vertexAngleSum_eq_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.Dart] (M : PlanarMap G) (s : V → ℝ) (v : V) :
    vertexAngleSum M s v =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        hypAngle (s v) (s d.snd) (s (M.rot d).snd) := by
  unfold vertexAngleSum
  rw [tsum_fintype]
  exact (Finset.sum_subtype (Finset.univ.filter fun d : G.Dart ↦ d.fst = v)
    (fun d ↦ by simp) (fun d ↦ hypAngle (s v) (s d.snd) (s (M.rot d).snd))).symm

private lemma vertexAngleSum_eq_sum_facePerm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.Dart] (M : PlanarMap G) (d_out : G.Dart)
    (hT : PlanarPacking.IsTriangulationWithBoundary M d_out)
    (s : V → ℝ) {v : V} (hv : ¬ onOuter M d_out v) :
    vertexAngleSum M s v =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        hypAngle (s d.fst) (s (M.facePerm d).fst) (s ((M.facePerm ^ 2) d).fst) := by
  rw [vertexAngleSum_eq_sum]
  refine Finset.sum_bij (fun d _ ↦ M.rot d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [M.rot_fst]; exact hd
  · intro a _ b _ h; exact M.rot.injective h
  · intro d hd
    refine ⟨M.rot⁻¹ d, ?_, Equiv.apply_symm_apply M.rot d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    have h1 : (M.rot (M.rot⁻¹ d)).fst = d.fst :=
      congrArg (fun x : G.Dart ↦ x.fst) (Equiv.apply_symm_apply M.rot d)
    rw [M.rot_fst] at h1
    exact h1.trans hd
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hnot : ¬ M.SameFace (M.rot d) d_out :=
      fun hsf ↦ hv ⟨M.rot d, hsf.symm, by rw [M.rot_fst, hd]⟩
    have hper3 : (M.facePerm ^ 3) (M.rot d) = M.rot d := hT.inner_face_triangle hnot
    have h1 : (M.facePerm (M.rot d)).fst = (M.rot d).snd := M.facePerm_fst (M.rot d)
    have h2 : ((M.facePerm ^ 2) (M.rot d)).fst = d.snd := by
      have hfp : M.facePerm d.symm = M.rot d := by
        rw [PlanarMap.facePerm_apply, Dart.symm_symm]
      have heq : (M.facePerm ^ 2) (M.rot d) = d.symm := by
        apply M.facePerm.injective
        rw [← Perm.mul_apply, ← pow_succ', hper3, hfp]
      rw [heq]; rfl
    have h0 : (M.rot d).fst = v := by rw [M.rot_fst, hd]
    rw [h0, h1, h2, hypAngle_comm]

private lemma sum_vertexAngleSum_over_subset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.Dart]
    (M : PlanarMap G) (d_out : G.Dart)
    [Fintype (Quotient (SameCycle.setoid M.facePerm))]
    [DecidableEq (Quotient (SameCycle.setoid M.facePerm))]
    (hT : PlanarPacking.IsTriangulationWithBoundary M d_out)
    (s : V → ℝ) (A : Finset V) (hAint : ∀ v ∈ A, ¬ onOuter M d_out v) :
    ∑ v ∈ A, vertexAngleSum M s v =
      ∑ q ∈ Finset.univ.filter (fun q : Quotient (SameCycle.setoid M.facePerm) ↦
          ∃ d : G.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A),
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
            Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A),
          hypAngle (s d.fst) (s (M.facePerm d).fst) (s ((M.facePerm ^ 2) d).fst) := by
  have h1 : ∑ v ∈ A, vertexAngleSum M s v =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst ∈ A),
        hypAngle (s d.fst) (s (M.facePerm d).fst) (s ((M.facePerm ^ 2) d).fst) := by
    have hstep : ∀ v ∈ A, vertexAngleSum M s v =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
          hypAngle (s d.fst) (s (M.facePerm d).fst) (s ((M.facePerm ^ 2) d).fst) :=
      fun v hv ↦ vertexAngleSum_eq_sum_facePerm M d_out hT s (hAint v hv)
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
    · congr 1; ext d; simp
    · intro u _ v _ huv
      change _root_.Disjoint _ _
      rw [Finset.disjoint_left]
      intro d hu hv
      exact huv ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
  rw [h1, ← Finset.sum_biUnion]
  · congr 1; ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hd; exact ⟨Quotient.mk _ d, ⟨d, rfl, hd⟩, rfl, hd⟩
    · rintro ⟨_, _, _, hd⟩; exact hd
  · intro q₁ _ q₂ _ hne
    change _root_.Disjoint _ _
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

private lemma inner_face_darts_eq_triple {V : Type*} {G : SimpleGraph V}
    [Fintype G.Dart] [DecidableEq G.Dart]
    (M : PlanarMap G) (d_out : G.Dart)
    [DecidableEq (Quotient (SameCycle.setoid M.facePerm))]
    (hT : PlanarPacking.IsTriangulationWithBoundary M d_out)
    {d₀ : G.Dart} (hnot : ¬ M.SameFace d₀ d_out) :
    let d₁ := M.facePerm d₀
    let d₂ := (M.facePerm ^ 2) d₀
    d₀ ≠ d₁ ∧ d₁ ≠ d₂ ∧ d₀ ≠ d₂ ∧
    (Finset.univ.filter fun d : G.Dart ↦
      Quotient.mk (SameCycle.setoid M.facePerm) d =
        Quotient.mk (SameCycle.setoid M.facePerm) d₀) = {d₀, d₁, d₂} := by
  intro d₁ d₂
  have hper3 : (M.facePerm ^ 3) d₀ = d₀ := hT.inner_face_triangle hnot
  have hne01 : d₀ ≠ d₁ := fun h ↦ by
    have hfst : d₀.fst = d₀.snd := by
      calc d₀.fst = d₁.fst := congrArg (fun d : G.Dart ↦ d.fst) h
        _ = d₀.snd := M.facePerm_fst d₀
    exact d₀.adj.ne hfst
  have hne12 : d₁ ≠ d₂ := fun h ↦ by
    have h' : M.facePerm d₀ = M.facePerm d₁ := by simpa [d₁, d₂, pow_two] using h
    exact hne01 (M.facePerm.injective h')
  have hne02 : d₀ ≠ d₂ := fun h ↦ by
    have h' : M.facePerm d₀ = M.facePerm d₂ := congrArg M.facePerm h
    have hd₂3 : M.facePerm d₂ = d₀ := by
      dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_succ']; exact hper3
    rw [hd₂3] at h'; exact hne01 h'.symm
  refine ⟨hne01, hne12, hne02, ?_⟩
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hq'
    obtain ⟨k, rfl⟩ := (Quotient.exact hq').symm.exists_nat_pow_eq
    have hmod : ∀ q r : ℕ, (M.facePerm ^ (3 * q + r)) d₀ = (M.facePerm ^ r) d₀ := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show 3 * (q + 1) + r = 3 + (3 * q + r) by ring, pow_add, Perm.mul_apply, ih,
          ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper3]
    have hdiv := hmod (k / 3) (k % 3)
    rw [Nat.div_add_mod] at hdiv
    rw [hdiv]
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · left; simp [hr]
    · right; left; simp [hr, d₁]
    · right; right; simp [hr, d₂]
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact Quotient.sound (M.sameFace_symm ⟨1, by rw [zpow_one]⟩)
    · exact Quotient.sound (M.sameFace_symm
        ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]⟩)

/-- **Uniqueness of hyperbolic packing radii**: for any triangulation with boundary `(M, d_out)`,
two radius assignments `s, s' : V → [0, 1)` that agree on the outer boundary, lie in `(0, 1)` on
interior vertices, and satisfy `vertexAngleSum = 2π` at every interior vertex must be equal. -/
theorem hyperbolicPackingRadii_unique {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (hT : PlanarPacking.IsTriangulationWithBoundary M d_out)
    {s s' : V → ℝ}
    (hs : ∀ v, 0 ≤ s v ∧ s v < 1) (hs' : ∀ v, 0 ≤ s' v ∧ s' v < 1)
    (hout : ∀ v, onOuter M d_out v → s v = s' v)
    (hsum : ∀ v, ¬ onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    (hsum' : ∀ v, ¬ onOuter M d_out v → vertexAngleSum M s' v = 2 * Real.pi) :
    s = s' := by
  let _ := Fintype.ofFinite V
  let _ := Classical.decEq V
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : DecidableEq G.Dart := Classical.decEq G.Dart
  let _ : Fintype (Quotient (SameCycle.setoid M.facePerm)) := Fintype.ofFinite _
  let _ := Classical.decEq (Quotient (SameCycle.setoid M.facePerm))
  have hle_all : ∀ s₁ s₂ : V → ℝ,
      (∀ v, 0 ≤ s₁ v ∧ s₁ v < 1) → (∀ v, 0 ≤ s₂ v ∧ s₂ v < 1) →
      (∀ v, onOuter M d_out v → s₁ v = s₂ v) →
      (∀ v, ¬ onOuter M d_out v → vertexAngleSum M s₁ v = 2 * Real.pi) →
      (∀ v, ¬ onOuter M d_out v → vertexAngleSum M s₂ v = 2 * Real.pi) →
      ∀ v, s₁ v ≤ s₂ v := by
    intro s₁ s₂ hs₁ hs₂ hout₁₂ hsum₁ hsum₂
    by_contra hnot
    push Not at hnot
    set A : Finset V := Finset.univ.filter fun v ↦ s₂ v < s₁ v
    have hAne : A.Nonempty := by
      obtain ⟨v, hv⟩ := hnot
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hAint : ∀ v ∈ A, ¬ onOuter M d_out v := fun v hv houtv ↦ by
      have hlt : s₂ v < s₁ v := (Finset.mem_filter.mp hv).2
      linarith [hout₁₂ v houtv]
    set u : V → ℝ := fun v ↦ max (s₁ v) (s₂ v)
    have hu_rng : ∀ v, 0 ≤ u v ∧ u v < 1 := fun v ↦
      ⟨le_max_of_le_left (hs₁ v).1, max_lt (hs₁ v).2 (hs₂ v).2⟩
    have hsum_u_le_s1 : ∑ v ∈ A, vertexAngleSum M u v ≤ ∑ v ∈ A, vertexAngleSum M s₁ v := by
      apply Finset.sum_le_sum
      intro v hv
      rw [vertexAngleSum_eq_sum, vertexAngleSum_eq_sum]
      apply Finset.sum_le_sum
      intro d _
      have huv : u v = s₁ v := max_eq_left (Finset.mem_filter.mp hv).2.le
      rw [huv]
      exact hypAngle_mono (hs₁ v).1 le_rfl (hs₁ v).2
        (hs₁ _).1 (le_max_left _ _) (hu_rng _).2
        (hs₁ _).1 (le_max_left _ _) (hu_rng _).2
    -- Compare ∑_{v ∈ A} Θ_v(s₂) < ∑_{v ∈ A} Θ_v(u) face by face
    have hsum_s2_lt_u : ∑ v ∈ A, vertexAngleSum M s₂ v < ∑ v ∈ A, vertexAngleSum M u v := by
      rw [sum_vertexAngleSum_over_subset M d_out hT s₂ A hAint,
        sum_vertexAngleSum_over_subset M d_out hT u A hAint]
      set Q_A := Finset.univ.filter fun q : Quotient (SameCycle.setoid M.facePerm) ↦
        ∃ d : G.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A
      have hQA_ne : Q_A.Nonempty := by
        have hpos := innerFaceCount_touching_ge M d_out hT A hAne hAint
        rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Q_A (by simp [Q_A])] at hpos
        exact Finset.card_pos.mp (by omega)
      apply Finset.sum_lt_sum_of_nonempty hQA_ne
      intro q hq
      obtain ⟨d₀, rfl, hd₀A⟩ := (Finset.mem_filter.mp hq).2
      have hnot_out : ¬ M.SameFace d₀ d_out := fun hsf ↦ hAint d₀.fst hd₀A ⟨d₀, hsf.symm, rfl⟩
      have hper3 : (M.facePerm ^ 3) d₀ = d₀ := hT.inner_face_triangle hnot_out
      obtain ⟨hne01, hne12, hne02, hset⟩ := inner_face_darts_eq_triple M d_out hT hnot_out
      set d₁ := M.facePerm d₀
      set d₂ := (M.facePerm ^ 2) d₀
      have hfp1 : M.facePerm d₁ = d₂ := by
        dsimp only [d₁, d₂]; rw [pow_two, Perm.mul_apply]
      have hfp2 : M.facePerm d₂ = d₀ := by
        dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_succ']; exact hper3
      have hfp2_1 : (M.facePerm ^ 2) d₁ = d₀ := by
        rw [pow_two, Perm.mul_apply, hfp1, hfp2]
      have hfp2_2 : (M.facePerm ^ 2) d₂ = d₁ := by
        rw [pow_two, Perm.mul_apply, hfp2]
      set S_all := Finset.univ.filter fun d : G.Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) d = Quotient.mk (SameCycle.setoid M.facePerm) d₀
      set S_in := Finset.univ.filter fun d : G.Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) d = Quotient.mk (SameCycle.setoid M.facePerm) d₀ ∧
          d.fst ∈ A
      set S_out := Finset.univ.filter fun d : G.Dart ↦
        Quotient.mk (SameCycle.setoid M.facePerm) d = Quotient.mk (SameCycle.setoid M.facePerm) d₀ ∧
          d.fst ∉ A
      have hsplit : ∀ f : G.Dart → ℝ, ∑ d ∈ S_in, f d + ∑ d ∈ S_out, f d = ∑ d ∈ S_all, f d := by
        intro f
        rw [← Finset.sum_union]
        · congr 1; ext d; simp only [S_in, S_out, S_all, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]; tauto
        · rw [Finset.disjoint_left]; intro d h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have htot_eq : ∀ r : V → ℝ,
          ∑ d ∈ S_all, hypAngle (r d.fst) (r (M.facePerm d).fst) (r ((M.facePerm ^ 2) d).fst) =
            hypAngleSum (r d₀.fst) (r d₁.fst) (r d₂.fst) := by
        intro r
        rw [hset, Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton,
          hfp1, hfp2, hfp2_1, hfp2_2]
        rw [hypAngleSum_def]; ring
      have htot_lt : hypAngleSum (s₂ d₀.fst) (s₂ d₁.fst) (s₂ d₂.fst) <
          hypAngleSum (u d₀.fst) (u d₁.fst) (u d₂.fst) := by
        have hlt0 : s₂ d₀.fst < u d₀.fst :=
          lt_of_lt_of_le (Finset.mem_filter.mp hd₀A).2 (le_max_left _ _)
        calc hypAngleSum (s₂ d₀.fst) (s₂ d₁.fst) (s₂ d₂.fst)
            < hypAngleSum (u d₀.fst) (s₂ d₁.fst) (s₂ d₂.fst) :=
              hypAngleSum_strictMono_left (hs₂ _).1 hlt0 (hu_rng _).2
                (hs₂ _).1 (hs₂ _).2 (hs₂ _).1 (hs₂ _).2
          _ ≤ hypAngleSum (u d₀.fst) (u d₁.fst) (u d₂.fst) :=
              hypAngleSum_mono (hu_rng _).1 le_rfl (hu_rng _).2
                (hs₂ _).1 (le_max_right _ _) (hu_rng _).2
                (hs₂ _).1 (le_max_right _ _) (hu_rng _).2
      have hout_ge :
          ∑ d ∈ S_out,
              hypAngle (u d.fst) (u (M.facePerm d).fst) (u ((M.facePerm ^ 2) d).fst) ≤
          ∑ d ∈ S_out,
              hypAngle (s₂ d.fst) (s₂ (M.facePerm d).fst) (s₂ ((M.facePerm ^ 2) d).fst) := by
        apply Finset.sum_le_sum
        intro d hd
        have hndA : d.fst ∉ A := (Finset.mem_filter.mp hd).2.2
        have hle_d : s₁ d.fst ≤ s₂ d.fst := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hndA; exact hndA
        have hud : u d.fst = s₂ d.fst := max_eq_right hle_d
        rw [hud]
        exact hypAngle_mono (hs₂ _).1 le_rfl (hs₂ _).2
          (hs₂ _).1 (le_max_right _ _) (hu_rng _).2
          (hs₂ _).1 (le_max_right _ _) (hu_rng _).2
      have hs2_tot := hsplit fun d ↦
        hypAngle (s₂ d.fst) (s₂ (M.facePerm d).fst) (s₂ ((M.facePerm ^ 2) d).fst)
      have hu_tot := hsplit fun d ↦
        hypAngle (u d.fst) (u (M.facePerm d).fst) (u ((M.facePerm ^ 2) d).fst)
      rw [htot_eq s₂] at hs2_tot
      rw [htot_eq u] at hu_tot
      linarith
    have hval1 : ∑ v ∈ A, vertexAngleSum M s₁ v = (A.card : ℝ) * (2 * Real.pi) := by
      rw [Finset.sum_congr rfl (fun v hv ↦ hsum₁ v (hAint v hv)), Finset.sum_const, nsmul_eq_mul]
    have hval2 : ∑ v ∈ A, vertexAngleSum M s₂ v = (A.card : ℝ) * (2 * Real.pi) := by
      rw [Finset.sum_congr rfl (fun v hv ↦ hsum₂ v (hAint v hv)), Finset.sum_const, nsmul_eq_mul]
    linarith
  funext v
  exact le_antisymm (hle_all s s' hs hs' hout hsum hsum' v)
    (hle_all s' s hs' hs (fun w hw ↦ (hout w hw).symm) hsum' hsum v)

private lemma vertexAngleSum_continuousOn {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (v : V) :
    ContinuousOn (fun s : V → ℝ ↦ vertexAngleSum M s v)
      {s : V → ℝ | ∀ w, 0 ≤ s w ∧ s w < 1} := by
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ := Classical.decEq V
  have heq : (fun s : V → ℝ ↦ vertexAngleSum M s v) =
      fun s ↦ ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        hypAngle (s v) (s d.snd) (s (M.rot d).snd) := funext fun s ↦ vertexAngleSum_eq_sum M s v
  rw [heq]
  have hterm : ∀ d : G.Dart, ContinuousOn (fun s : V → ℝ ↦
      hypAngle (s v) (s d.snd) (s (M.rot d).snd)) {s : V → ℝ | ∀ w, 0 ≤ s w ∧ s w < 1} :=
    fun d ↦ continuousOn_hypAngle.comp (f := fun s : V → ℝ ↦ (s v, s d.snd, s (M.rot d).snd))
      (by fun_prop) (fun s hs ↦ ⟨hs v, hs d.snd, hs (M.rot d).snd⟩)
  let _ := Classical.decEq G.Dart
  induction (Finset.univ.filter fun d : G.Dart ↦ d.fst = v) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a S ha ih =>
    have hsum_eq : (fun s : V → ℝ ↦ ∑ d ∈ insert a S, hypAngle (s v) (s d.snd) (s (M.rot d).snd)) =
        fun s ↦ hypAngle (s v) (s a.snd) (s (M.rot a).snd) +
          ∑ d ∈ S, hypAngle (s v) (s d.snd) (s (M.rot d).snd) :=
      funext fun s ↦ Finset.sum_insert ha
    rw [hsum_eq]
    exact (hterm a).add ih

/-- **Existence of hyperbolic packing radii (Perron's method)**: for every finite triangulation
with boundary `(M, d_out)`, there exists a radius parameter function `s : V → [0, 1)` vanishing
precisely on `onOuter M d_out` and satisfying `vertexAngleSum M s v = 2 * π` at every interior
vertex `v`. -/
theorem exists_hyperbolicPackingRadii {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (hT : PlanarPacking.IsTriangulationWithBoundary M d_out) :
    ∃ s : V → ℝ,
      (∀ v, 0 ≤ s v ∧ s v < 1) ∧
      (∀ v, onOuter M d_out v ↔ s v = 0) ∧
      (∀ v, ¬ onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) := by
  let _ := Fintype.ofFinite V
  let _ := Classical.decEq V
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : DecidableEq G.Dart := Classical.decEq G.Dart
  let _ := Classical.decPred (onOuter M d_out)
  let _ : Fintype (Quotient (SameCycle.setoid M.facePerm)) := Fintype.ofFinite _
  let _ := Classical.decEq (Quotient (SameCycle.setoid M.facePerm))
  -- Superpacking family U
  let U : Set (V → ℝ) :=
    {s | (∀ v, onOuter M d_out v → s v = 0) ∧
         (∀ v, ¬ onOuter M d_out v → 0 < s v ∧ s v < 1) ∧
         (∀ v, ¬ onOuter M d_out v → vertexAngleSum M s v ≤ 2 * Real.pi)}
  have hU_rng : ∀ s ∈ U, ∀ v, 0 ≤ s v ∧ s v < 1 := by
    intro s hs v
    by_cases hv : onOuter M d_out v
    · rw [hs.1 v hv]; exact ⟨le_rfl, one_pos⟩
    · exact ⟨(hs.2.1 v hv).1.le, (hs.2.1 v hv).2⟩
  -- 1. U is nonempty: pick tiny ε > 0 on interior vertices
  have hU_ne : U.Nonempty := by
    let D : ℝ := (Fintype.card G.Dart : ℝ) + 1
    have hD_pos : 0 < D := by positivity
    let θ : ℝ := Real.pi / (2 * D)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hcard_pos : (1 : ℝ) ≤ (Fintype.card G.Dart : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨d_out⟩
      have h1 : (1 : ℝ) < D := by dsimp only [D]; linarith
      nlinarith [Real.pi_pos]
    let ε : ℝ := (Real.sin θ) ^ 2
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hsin_lt : Real.sin θ < 1 := by
      have : Real.sin θ < Real.sin (Real.pi / 2) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ_lt
      simpa using this
    have hε_pos : 0 < ε := sq_pos_of_pos hsin_pos
    have hε_lt : ε < 1 := by nlinarith
    let s₀ : V → ℝ := fun v ↦ if onOuter M d_out v then 0 else ε
    refine ⟨s₀, ?_, ?_, ?_⟩
    · intro v hv; simp [s₀, hv]
    · intro v hv; simp [s₀, hv, hε_pos, hε_lt]
    · intro v hv
      rw [vertexAngleSum_eq_sum]
      have hs0_rng : ∀ w, 0 ≤ s₀ w ∧ s₀ w < 1 := fun w ↦ by
        by_cases hw : onOuter M d_out w <;> simp [s₀, hw, hε_pos.le, hε_lt]
      have hterm : ∀ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
          hypAngle (s₀ v) (s₀ d.snd) (s₀ (M.rot d).snd) ≤ 2 * θ := by
        intro d _
        have hsv : s₀ v = ε := by simp [s₀, hv]
        rw [hsv]
        have hle := hypAngle_le_two_arcsin_sqrt hε_pos.le hε_lt
          (hs0_rng d.snd).1 (hs0_rng d.snd).2 (hs0_rng (M.rot d).snd).1 (hs0_rng (M.rot d).snd).2
        have hsq : Real.sqrt ε = Real.sin θ := Real.sqrt_sq hsin_pos.le
        rw [hsq, Real.arcsin_sin (by linarith [Real.pi_pos]) hθ_lt.le] at hle
        exact hle
      calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
              hypAngle (s₀ v) (s₀ d.snd) (s₀ (M.rot d).snd)
          ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), (2 * θ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).card : ℝ) * (2 * θ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D * (2 * θ) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            have hle_c : (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).card ≤
                Fintype.card G.Dart := Finset.card_le_univ _
            have : ((Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).card : ℝ) ≤
                (Fintype.card G.Dart : ℝ) := by exact_mod_cast hle_c
            dsimp only [D]; linarith
        _ ≤ 2 * Real.pi := by
            have : D * (2 * θ) = Real.pi := by dsimp only [θ]; field_simp [hD_pos.ne']
            linarith [Real.pi_pos]
  -- 2. U is closed under pointwise max
  have hU_max : ∀ s₁ ∈ U, ∀ s₂ ∈ U, (fun v ↦ max (s₁ v) (s₂ v)) ∈ U := by
    intro s₁ hs₁ s₂ hs₂
    refine ⟨fun v hv ↦ by simp [hs₁.1 v hv, hs₂.1 v hv],
      fun v hv ↦ ⟨lt_max_of_lt_left (hs₁.2.1 v hv).1, max_lt (hs₁.2.1 v hv).2 (hs₂.2.1 v hv).2⟩,
      fun v hv ↦ ?_⟩
    rcases le_total (s₁ v) (s₂ v) with hle | hle
    · have hmv : max (s₁ v) (s₂ v) = s₂ v := max_eq_right hle
      calc vertexAngleSum M (fun w ↦ max (s₁ w) (s₂ w)) v
          ≤ vertexAngleSum M s₂ v := by
            rw [vertexAngleSum_eq_sum, vertexAngleSum_eq_sum]
            apply Finset.sum_le_sum; intro d _
            rw [hmv]
            exact hypAngle_mono (hU_rng s₂ hs₂ v).1 le_rfl (hU_rng s₂ hs₂ v).2
              (hU_rng s₂ hs₂ _).1 (le_max_right _ _)
              (max_lt (hU_rng s₁ hs₁ _).2 (hU_rng s₂ hs₂ _).2)
              (hU_rng s₂ hs₂ _).1 (le_max_right _ _)
              (max_lt (hU_rng s₁ hs₁ _).2 (hU_rng s₂ hs₂ _).2)
        _ ≤ 2 * Real.pi := hs₂.2.2 v hv
    · have hmv : max (s₁ v) (s₂ v) = s₁ v := max_eq_left hle
      calc vertexAngleSum M (fun w ↦ max (s₁ w) (s₂ w)) v
          ≤ vertexAngleSum M s₁ v := by
            rw [vertexAngleSum_eq_sum, vertexAngleSum_eq_sum]
            apply Finset.sum_le_sum; intro d _
            rw [hmv]
            exact hypAngle_mono (hU_rng s₁ hs₁ v).1 le_rfl (hU_rng s₁ hs₁ v).2
              (hU_rng s₁ hs₁ _).1 (le_max_left _ _) (max_lt (hU_rng s₁ hs₁ _).2 (hU_rng s₂ hs₂ _).2)
              (hU_rng s₁ hs₁ _).1 (le_max_left _ _) (max_lt (hU_rng s₁ hs₁ _).2 (hU_rng s₂ hs₂ _).2)
        _ ≤ 2 * Real.pi := hs₁.2.2 v hv
  -- 3. Define Perron supremum s*
  let sStar : V → ℝ := fun v ↦ sSup {x : ℝ | ∃ s ∈ U, s v = x}
  have hbdd : ∀ v : V, BddAbove {x : ℝ | ∃ s ∈ U, s v = x} := fun v ↦
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hU_rng s hs v).2.le⟩
  have hne_v : ∀ v : V, {x : ℝ | ∃ s ∈ U, s v = x}.Nonempty := fun v ↦
    let ⟨s, hs⟩ := hU_ne; ⟨s v, s, hs, rfl⟩
  have hsStar_le_one : ∀ v, sStar v ≤ 1 := fun v ↦
    csSup_le (hne_v v) (by rintro _ ⟨s, hs, rfl⟩; exact (hU_rng s hs v).2.le)
  have hsStar_ge : ∀ s ∈ U, ∀ v, s v ≤ sStar v := fun s hs v ↦
    le_csSup (hbdd v) ⟨s, hs, rfl⟩
  have hsStar_out : ∀ v, onOuter M d_out v → sStar v = 0 := fun v hv ↦
    le_antisymm (csSup_le (hne_v v) (by rintro _ ⟨s, hs, rfl⟩; exact (hs.1 v hv).le))
      (let ⟨s, hs⟩ := hU_ne; (hs.1 v hv) ▸ hsStar_ge s hs v)
  have hsStar_pos : ∀ v, ¬ onOuter M d_out v → 0 < sStar v := fun v hv ↦
    let ⟨s, hs⟩ := hU_ne; lt_of_lt_of_le (hs.2.1 v hv).1 (hsStar_ge s hs v)
  -- 4. Build an increasing sequence s_n ∈ U converging pointwise to sStar
  have happrox : ∀ n : ℕ, ∃ s ∈ U, ∀ v : V, sStar v - 1 / ((n : ℝ) + 1) ≤ s v := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hstep : ∀ S : Finset V, ∃ s ∈ U, ∀ v ∈ S, sStar v - 1 / ((n : ℝ) + 1) ≤ s v := by
      intro S
      induction S using Finset.induction with
      | empty => obtain ⟨s, hs⟩ := hU_ne; exact ⟨s, hs, by simp⟩
      | @insert a S _ ih =>
        obtain ⟨s₁, hs₁, h1⟩ := ih
        obtain ⟨x, ⟨s₂, hs₂, rfl⟩, hx⟩ :=
          exists_lt_of_lt_csSup (hne_v a) (by linarith : sStar a - 1 / ((n : ℝ) + 1) < sStar a)
        refine ⟨fun v ↦ max (s₁ v) (s₂ v), hU_max s₁ hs₁ s₂ hs₂, fun v hv ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact le_max_of_le_right hx.le
        · exact le_max_of_le_left (h1 v hvS)
    obtain ⟨s, hs, h⟩ := hstep Finset.univ
    exact ⟨s, hs, fun v ↦ h v (Finset.mem_univ v)⟩
  let rSeq : ℕ → (V → ℝ) := fun n ↦ Classical.choose (happrox n)
  have hrSeq_mem : ∀ n, rSeq n ∈ U := fun n ↦ (Classical.choose_spec (happrox n)).1
  have hrSeq_ge : ∀ (n : ℕ) (v : V), sStar v - 1 / ((n : ℝ) + 1) ≤ rSeq n v := fun n v ↦
    (Classical.choose_spec (happrox n)).2 v
  let sSeq : ℕ → (V → ℝ) := Nat.rec (rSeq 0) fun n prev v ↦ max (prev v) (rSeq (n + 1) v)
  have hsSeq_mem : ∀ n, sSeq n ∈ U := by
    intro n
    induction n with
    | zero => exact hrSeq_mem 0
    | succ n ih => exact hU_max (sSeq n) ih (rSeq (n + 1)) (hrSeq_mem (n + 1))
  have hsSeq_ge_r : ∀ n v, rSeq n v ≤ sSeq n v := by
    intro n v
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hsSeq_tendsto : ∀ v, Filter.Tendsto (fun n ↦ sSeq n v) Filter.atTop (nhds (sStar v)) := by
    intro v
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ sStar v - 1 / ((n : ℝ) + 1))
      (h := fun _ ↦ sStar v) ?_ tendsto_const_nhds
      (fun n ↦ (hrSeq_ge n v).trans (hsSeq_ge_r n v))
      (fun n ↦ hsStar_ge (sSeq n) (hsSeq_mem n) v)
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  -- 5. Prove sStar v < 1 for all v via degeneration + Euler bound
  have hsStar_lt_one : ∀ v, sStar v < 1 := by
    by_contra hnot
    push Not at hnot
    set A : Finset V := Finset.univ.filter fun v ↦ sStar v = 1
    have hAne : A.Nonempty := by
      obtain ⟨v, hv⟩ := hnot
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hsStar_le_one v) hv⟩⟩
    have hAint : ∀ v ∈ A, ¬ onOuter M d_out v := fun v hv hout ↦ by
      have : sStar v = 1 := (Finset.mem_filter.mp hv).2
      linarith [hsStar_out v hout]
    -- Uniform bound c < 1 on V \ A
    set Ac : Finset V := Finset.univ.filter fun v ↦ v ∉ A
    let c : ℝ := if h : Ac.Nonempty then Ac.sup' h sStar else 0
    have hc_lt : c < 1 := by
      by_cases h : Ac.Nonempty
      · simp only [c, h, ↓reduceDIte, Finset.sup'_lt_iff]
        intro v hv
        have hnotA : sStar v ≠ 1 := by
          simp only [Ac, A, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv
        exact lt_of_le_of_ne (hsStar_le_one v) hnotA
      · simp [c, h]
    have hle_c : ∀ n v, v ∉ A → sSeq n v ≤ c := by
      intro n v hv
      have hAc : v ∈ Ac := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hne : Ac.Nonempty := ⟨v, hAc⟩
      calc sSeq n v ≤ sStar v := hsStar_ge (sSeq n) (hsSeq_mem n) v
        _ ≤ Ac.sup' hne sStar := Finset.le_sup' sStar hAc
        _ = c := by simp [c, hne]
    -- For every face q ∈ Q_A, the sum of angles at vertices in A converges to π
    set Q_A : Finset (Quotient (SameCycle.setoid M.facePerm)) :=
      Finset.univ.filter fun q ↦
        ∃ d : G.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A
    have hface_lim : ∀ q ∈ Q_A,
        Filter.Tendsto
          (fun n ↦ ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
              Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A),
            hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst)
              (sSeq n ((M.facePerm ^ 2) d).fst))
          Filter.atTop (nhds Real.pi) := by
      intro q hq
      obtain ⟨d₀, rfl, hd₀A⟩ := (Finset.mem_filter.mp hq).2
      have hnot_out : ¬ M.SameFace d₀ d_out := fun hsf ↦ hAint d₀.fst hd₀A ⟨d₀, hsf.symm, rfl⟩
      have hper3 : (M.facePerm ^ 3) d₀ = d₀ := hT.inner_face_triangle hnot_out
      obtain ⟨hne01, hne12, hne02, hset⟩ := inner_face_darts_eq_triple M d_out hT hnot_out
      set d₁ := M.facePerm d₀
      set d₂ := (M.facePerm ^ 2) d₀
      have hfp0 : M.facePerm d₀ = d₁ := rfl
      have hfp2_0 : (M.facePerm ^ 2) d₀ = d₂ := rfl
      have hfp1 : M.facePerm d₁ = d₂ := by dsimp only [d₁, d₂]; rw [pow_two, Perm.mul_apply]
      have hfp2 : M.facePerm d₂ = d₀ := by
        dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_succ']; exact hper3
      have hfp2_1 : (M.facePerm ^ 2) d₁ = d₀ := by rw [pow_two, Perm.mul_apply, hfp1, hfp2]
      have hfp2_2 : (M.facePerm ^ 2) d₂ = d₁ := by rw [pow_two, Perm.mul_apply, hfp2]
      have htend_cos : ∀ (f : ℕ → ℝ),
          (∀ n, 0 ≤ f n ∧ f n < Real.pi) →
          Filter.Tendsto (fun n ↦ Real.cos (f n / 2)) Filter.atTop (nhds 0) →
          Filter.Tendsto f Filter.atTop (nhds Real.pi) := by
        intro f hf hcos
        have h1 : Filter.Tendsto (fun n ↦ Real.arccos (Real.cos (f n / 2))) Filter.atTop
            (nhds (Real.arccos 0)) := Real.continuous_arccos.continuousAt.tendsto.comp hcos
        have heq : (fun n ↦ Real.arccos (Real.cos (f n / 2))) = fun n ↦ f n / 2 := funext fun n ↦
          Real.arccos_cos (by linarith [(hf n).1]) (by linarith [(hf n).2, Real.pi_pos])
        rw [heq, Real.arccos_zero] at h1
        have h2 := h1.const_mul 2
        have heq2 : (fun n ↦ 2 * (f n / 2)) = f := funext fun n ↦ by ring
        have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
        rwa [heq2, hpi] at h2
      have hS_eq : Finset.univ.filter (fun d : G.Dart ↦
          Quotient.mk (SameCycle.setoid M.facePerm) d =
            Quotient.mk (SameCycle.setoid M.facePerm) d₀ ∧ d.fst ∈ A) =
          ({d₀, d₁, d₂} : Finset G.Dart).filter fun d ↦ d.fst ∈ A := by
        rw [← hset]; ext d; simp
      simp_rw [hS_eq]
      have hd0_lim : Filter.Tendsto (fun n ↦ 1 - sSeq n d₀.fst) Filter.atTop (nhds 0) := by
        have h := hsSeq_tendsto d₀.fst
        rw [(Finset.mem_filter.mp hd₀A).2] at h
        have hsub : Filter.Tendsto (fun n ↦ (1 : ℝ) - sSeq n d₀.fst) Filter.atTop
            (nhds ((1 : ℝ) - 1)) := tendsto_const_nhds.sub h
        rwa [sub_self] at hsub
      by_cases hd₁A : d₁.fst ∈ A
      · by_cases hd₂A : d₂.fst ∈ A
        · -- All 3 vertices in A
          have hfilt : ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A) = {d₀, d₁, d₂} :=
            Finset.filter_true_of_mem fun d hd ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl <;> assumption
          have hsum_fn : ∀ n,
              ∑ d ∈ ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A),
                hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst)
                  (sSeq n ((M.facePerm ^ 2) d).fst) =
              hypAngleSum (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst) := fun n ↦ by
            rw [hfilt, Finset.sum_insert (by simp [hne01, hne02]),
              Finset.sum_insert (by simp [hne12]), Finset.sum_singleton,
              hfp0, hfp2_0, hfp1, hfp2, hfp2_1, hfp2_2]
            rw [hypAngleSum_def]; ring
          simp_rw [hsum_fn]
          apply htend_cos
          · intro n
            have hr := hU_rng (sSeq n) (hsSeq_mem n)
            refine ⟨by
              rw [hypAngleSum_def]
              linarith [hypAngle_nonneg (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst),
                hypAngle_nonneg (sSeq n d₁.fst) (sSeq n d₂.fst) (sSeq n d₀.fst),
                hypAngle_nonneg (sSeq n d₂.fst) (sSeq n d₀.fst) (sSeq n d₁.fst)],
              hypAngleSum_lt_pi (hr d₀.fst).1 (hr d₀.fst).2 (hr d₁.fst).1 (hr d₁.fst).2
                (hr d₂.fst).1 (hr d₂.fst).2⟩
          · refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
              (by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hd0_lim)
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              have hlt := hypAngleSum_lt_pi (hr d₀.fst).1 (hr d₀.fst).2 (hr d₁.fst).1 (hr d₁.fst).2
                (hr d₂.fst).1 (hr d₂.fst).2
              have hnn : 0 ≤ hypAngleSum (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst) := by
                rw [hypAngleSum_def]
                linarith [hypAngle_nonneg (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst),
                  hypAngle_nonneg (sSeq n d₁.fst) (sSeq n d₂.fst) (sSeq n d₀.fst),
                  hypAngle_nonneg (sSeq n d₂.fst) (sSeq n d₀.fst) (sSeq n d₁.fst)]
              exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              exact cos_hypAngleSum_div_two_le (hr d₀.fst).1 (hr d₀.fst).2
                (hr d₁.fst).1 (hr d₁.fst).2 (hr d₂.fst).1 (hr d₂.fst).2
        · -- d₀, d₁ in A; d₂ ∉ A
          have hfilt : ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A) = {d₀, d₁} := by
            ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hdA⟩
              · left; rfl
              · right; rfl
              · exact (hd₂A hdA).elim
            · rintro (rfl | rfl) <;> simp [hd₀A, hd₁A]
          have hsum_fn : ∀ n,
              ∑ d ∈ ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A),
                hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst)
                  (sSeq n ((M.facePerm ^ 2) d).fst) =
              hypAngle (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst) +
                hypAngle (sSeq n d₁.fst) (sSeq n d₂.fst) (sSeq n d₀.fst) := fun n ↦ by
            rw [hfilt, Finset.sum_insert (by simp [hne01]), Finset.sum_singleton,
              hfp0, hfp2_0, hfp1, hfp2_1]
          simp_rw [hsum_fn]
          have hd1_lim : Filter.Tendsto (fun n ↦ 1 - sSeq n d₁.fst) Filter.atTop (nhds 0) := by
            have h := hsSeq_tendsto d₁.fst; rw [(Finset.mem_filter.mp hd₁A).2] at h
            have hsub : Filter.Tendsto (fun n ↦ (1 : ℝ) - sSeq n d₁.fst) Filter.atTop
                (nhds ((1 : ℝ) - 1)) := tendsto_const_nhds.sub h
            rwa [sub_self] at hsub
          apply htend_cos
          · intro n
            have hr := hU_rng (sSeq n) (hsSeq_mem n)
            exact ⟨by linarith [hypAngle_nonneg (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst),
                hypAngle_nonneg (sSeq n d₁.fst) (sSeq n d₂.fst) (sSeq n d₀.fst)],
              hypAngle_add_lt_pi (hr d₀.fst).1 (hr d₀.fst).2 (hr d₁.fst).1 (hr d₁.fst).2
                (hr d₂.fst).1 (hr d₂.fst).2⟩
          · refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
              (by
                have hmul := hd0_lim.mul hd1_lim
                have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
                simpa using (hsq.const_mul 2).div_const (1 - c))
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              have hlt := hypAngle_add_lt_pi (hr d₀.fst).1 (hr d₀.fst).2 (hr d₁.fst).1 (hr d₁.fst).2
                (hr d₂.fst).1 (hr d₂.fst).2
              have hnn1 := hypAngle_nonneg (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst)
              have hnn2 := hypAngle_nonneg (sSeq n d₁.fst) (sSeq n d₂.fst) (sSeq n d₀.fst)
              exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              exact cos_hypAngle_add_div_two_le (hr d₀.fst).1 (hr d₀.fst).2
                (hr d₁.fst).1 (hr d₁.fst).2 (hr d₂.fst).1 (hle_c n d₂.fst hd₂A) hc_lt
      · by_cases hd₂A : d₂.fst ∈ A
        · -- d₀, d₂ in A; d₁ ∉ A
          have hfilt : ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A) = {d₀, d₂} := by
            ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hdA⟩
              · left; rfl
              · exact (hd₁A hdA).elim
              · right; rfl
            · rintro (rfl | rfl) <;> simp [hd₀A, hd₂A]
          have hsum_fn : ∀ n,
              ∑ d ∈ ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A),
                hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst)
                  (sSeq n ((M.facePerm ^ 2) d).fst) =
              hypAngle (sSeq n d₂.fst) (sSeq n d₀.fst) (sSeq n d₁.fst) +
                hypAngle (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst) := fun n ↦ by
            rw [hfilt, Finset.sum_insert (by simp [hne02]), Finset.sum_singleton,
              hfp0, hfp2_0, hfp2, hfp2_2, add_comm]
          simp_rw [hsum_fn]
          have hd2_lim : Filter.Tendsto (fun n ↦ 1 - sSeq n d₂.fst) Filter.atTop (nhds 0) := by
            have h := hsSeq_tendsto d₂.fst; rw [(Finset.mem_filter.mp hd₂A).2] at h
            have hsub : Filter.Tendsto (fun n ↦ (1 : ℝ) - sSeq n d₂.fst) Filter.atTop
                (nhds ((1 : ℝ) - 1)) := tendsto_const_nhds.sub h
            rwa [sub_self] at hsub
          apply htend_cos
          · intro n
            have hr := hU_rng (sSeq n) (hsSeq_mem n)
            exact ⟨by linarith [hypAngle_nonneg (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst),
                hypAngle_nonneg (sSeq n d₂.fst) (sSeq n d₀.fst) (sSeq n d₁.fst)],
              hypAngle_add_lt_pi (hr d₂.fst).1 (hr d₂.fst).2 (hr d₀.fst).1 (hr d₀.fst).2
                (hr d₁.fst).1 (hr d₁.fst).2⟩
          · refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
              (by
                have hmul := hd2_lim.mul hd0_lim
                have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
                simpa using (hsq.const_mul 2).div_const (1 - c))
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              have hlt := hypAngle_add_lt_pi (hr d₂.fst).1 (hr d₂.fst).2 (hr d₀.fst).1 (hr d₀.fst).2
                (hr d₁.fst).1 (hr d₁.fst).2
              have hnn1 := hypAngle_nonneg (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst)
              have hnn2 := hypAngle_nonneg (sSeq n d₂.fst) (sSeq n d₀.fst) (sSeq n d₁.fst)
              exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              exact cos_hypAngle_add_div_two_le (hr d₂.fst).1 (hr d₂.fst).2
                (hr d₀.fst).1 (hr d₀.fst).2 (hr d₁.fst).1 (hle_c n d₁.fst hd₁A) hc_lt
        · -- Only d₀ in A; d₁, d₂ ∉ A
          have hfilt : ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A) = {d₀} := by
            ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hdA⟩
              · rfl
              · exact (hd₁A hdA).elim
              · exact (hd₂A hdA).elim
            · rintro rfl; exact ⟨Or.inl rfl, hd₀A⟩
          have hsum_fn : ∀ n,
              ∑ d ∈ ({d₀, d₁, d₂} : Finset G.Dart).filter (fun d ↦ d.fst ∈ A),
                hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst)
                  (sSeq n ((M.facePerm ^ 2) d).fst) =
              hypAngle (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst) := fun n ↦ by
            rw [hfilt, Finset.sum_singleton, hfp0, hfp2_0]
          simp_rw [hsum_fn]
          apply htend_cos
          · intro n
            have hr := hU_rng (sSeq n) (hsSeq_mem n)
            exact ⟨hypAngle_nonneg _ _ _,
              hypAngle_lt_pi (hr d₀.fst).1 (hr d₀.fst).2 (hr d₁.fst).1 (hr d₁.fst).2
                (hr d₂.fst).1 (hr d₂.fst).2⟩
          · refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
              (by
                simpa using
                  (Real.continuous_sqrt.continuousAt.tendsto.comp hd0_lim).div_const (1 - c))
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              have hlt := hypAngle_lt_pi (hr d₀.fst).1 (hr d₀.fst).2 (hr d₁.fst).1 (hr d₁.fst).2
                (hr d₂.fst).1 (hr d₂.fst).2
              have hnn := hypAngle_nonneg (sSeq n d₀.fst) (sSeq n d₁.fst) (sSeq n d₂.fst)
              exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            · have hr := hU_rng (sSeq n) (hsSeq_mem n)
              exact cos_hypAngle_div_two_le (hr d₀.fst).1 (hr d₀.fst).2
                (hr d₁.fst).1 (hle_c n d₁.fst hd₁A) (hr d₂.fst).1 (hle_c n d₂.fst hd₂A) hc_lt
    have hsum_lim : Filter.Tendsto (fun n ↦ ∑ v ∈ A, vertexAngleSum M (sSeq n) v) Filter.atTop
        (nhds ((Q_A.card : ℝ) * Real.pi)) := by
      have heq : (fun n ↦ ∑ v ∈ A, vertexAngleSum M (sSeq n) v) =
          fun n ↦ ∑ q ∈ Q_A, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
            Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A),
            hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst) (sSeq n ((M.facePerm ^ 2) d).fst) :=
        funext fun n ↦ sum_vertexAngleSum_over_subset M d_out hT (sSeq n) A hAint
      rw [heq]
      have hsum_t : ∀ S : Finset (Quotient (SameCycle.setoid M.facePerm)),
          (∀ q ∈ S, Filter.Tendsto (fun n ↦ ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
            Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A),
            hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst) (sSeq n ((M.facePerm ^ 2) d).fst))
            Filter.atTop (nhds Real.pi)) →
          Filter.Tendsto (fun n ↦ ∑ q ∈ S, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
            Quotient.mk (SameCycle.setoid M.facePerm) d = q ∧ d.fst ∈ A),
            hypAngle (sSeq n d.fst) (sSeq n (M.facePerm d).fst) (sSeq n ((M.facePerm ^ 2) d).fst))
            Filter.atTop (nhds ((S.card : ℝ) * Real.pi)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hS
          have h1 := hS a (Finset.mem_insert_self a S)
          have h2 := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
          have hadd := h1.add h2
          simp_rw [Finset.sum_insert ha]
          rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          simpa [add_comm] using hadd
      exact hsum_t Q_A hface_lim
    have hsum_le : ∀ n, ∑ v ∈ A, vertexAngleSum M (sSeq n) v ≤ (A.card : ℝ) * (2 * Real.pi) :=
      fun n ↦ by
        calc ∑ v ∈ A, vertexAngleSum M (sSeq n) v
            ≤ ∑ _v ∈ A, (2 * Real.pi) :=
              Finset.sum_le_sum fun v hv ↦ (hsSeq_mem n).2.2 v (hAint v hv)
          _ = (A.card : ℝ) * (2 * Real.pi) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlim_le : (Q_A.card : ℝ) * Real.pi ≤ (A.card : ℝ) * (2 * Real.pi) :=
      le_of_tendsto hsum_lim (Filter.Eventually.of_forall hsum_le)
    have heuler := innerFaceCount_touching_ge M d_out hT A hAne hAint
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Q_A (by simp [Q_A])] at heuler
    have heulerR : (2 * A.card + 1 : ℝ) ≤ (Q_A.card : ℝ) := by exact_mod_cast heuler
    nlinarith [Real.pi_pos]
  -- 6. sStar ∈ U by continuity
  have hsStar_rng : ∀ v, 0 ≤ sStar v ∧ sStar v < 1 := fun v ↦ by
    by_cases hv : onOuter M d_out v
    · rw [hsStar_out v hv]; exact ⟨le_rfl, one_pos⟩
    · exact ⟨(hsStar_pos v hv).le, hsStar_lt_one v⟩
  have hsStar_mem : sStar ∈ U := by
    refine ⟨hsStar_out, fun v hv ↦ ⟨hsStar_pos v hv, hsStar_lt_one v⟩, fun v hv ↦ ?_⟩
    have hlim : Filter.Tendsto (fun n ↦ vertexAngleSum M (sSeq n) v) Filter.atTop
        (nhds (vertexAngleSum M sStar v)) := by
      have hcont := (vertexAngleSum_continuousOn M v).continuousWithinAt hsStar_rng
      have hseq_lim : Filter.Tendsto sSeq Filter.atTop (nhds sStar) :=
        tendsto_pi_nhds.mpr hsSeq_tendsto
      exact hcont.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sSeq hseq_lim
          (Filter.Eventually.of_forall fun n ↦ hU_rng (sSeq n) (hsSeq_mem n)))
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hsSeq_mem n).2.2 v hv)
  -- 7. Maximality forces vertexAngleSum M sStar v = 2 * π at every interior vertex v
  refine ⟨sStar, hsStar_rng, fun v ↦ ⟨hsStar_out v, fun h0 ↦ by
    by_contra hnot; linarith [hsStar_pos v hnot]⟩, fun v hv ↦ ?_⟩
  apply le_antisymm (hsStar_mem.2.2 v hv)
  by_contra hlt
  push Not at hlt
  let upd : ℝ → (V → ℝ) := fun t w ↦ if w = v then t else sStar w
  have hcont_t : ContinuousOn (fun t : ℝ ↦ vertexAngleSum M (upd t) v) (Set.Ico (0 : ℝ) 1) := by
    refine (vertexAngleSum_continuousOn M v).comp (f := upd) ?_ ?_
    · refine continuousOn_pi.mpr fun w ↦ ?_
      by_cases hw : w = v
      · simp only [upd, hw, ↓reduceIte]; exact continuousOn_id
      · simp [upd, hw, continuousOn_const]
    · intro t ht w
      by_cases hw : w = v
      · simp [upd, hw, ht.1, ht.2]
      · simp [upd, hw, (hsStar_rng w).1, (hsStar_rng w).2]
  have hcontAt : ContinuousAt (fun t : ℝ ↦ vertexAngleSum M (upd t) v) (sStar v) :=
    hcont_t.continuousAt (Ico_mem_nhds (hsStar_pos v hv) (hsStar_lt_one v))
  have h0 : upd (sStar v) = sStar := funext fun w ↦ by by_cases hw : w = v <;> simp [upd, hw]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcontAt
    (2 * Real.pi - vertexAngleSum M sStar v) (by linarith)
  set t : ℝ := min ((sStar v + 1) / 2) (sStar v + δ / 2)
  have ht_gt : sStar v < t := lt_min (by linarith [hsStar_lt_one v]) (by linarith)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hsStar_lt_one v])
  have ht_pos : 0 < t := (hsStar_pos v hv).trans ht_gt
  have hdist : dist t (sStar v) < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have hle : t ≤ sStar v + δ / 2 := min_le_right _ _
    linarith
  have ht_sum_lt : vertexAngleSum M (upd t) v < 2 * Real.pi := by
    have h := hδ hdist
    rw [h0, Real.dist_eq] at h
    have habs := (abs_lt.mp h).2
    linarith
  have hupd_mem : upd t ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hwv : w ≠ v := fun heq ↦ hv (heq ▸ hw)
      simp [upd, hwv, hsStar_out w hw]
    · intro w hw
      by_cases hwv : w = v
      · simp [upd, hwv, ht_pos, ht_lt1]
      · simp [upd, hwv, hsStar_pos w hw, hsStar_lt_one w]
    · intro w hw
      by_cases hwv : w = v
      · subst hwv; exact ht_sum_lt.le
      · have hle_w : vertexAngleSum M (upd t) w ≤ vertexAngleSum M sStar w := by
          rw [vertexAngleSum_eq_sum, vertexAngleSum_eq_sum]
          apply Finset.sum_le_sum; intro d _
          have hupw : upd t w = sStar w := by simp [upd, hwv]
          rw [hupw]
          have hge_all : ∀ u : V, sStar u ≤ upd t u ∧ upd t u < 1 := fun u ↦ by
            by_cases huv : u = v
            · simp [upd, huv, ht_gt.le, ht_lt1]
            · simp [upd, huv, (hsStar_rng u).2]
          exact hypAngle_mono (hsStar_rng w).1 le_rfl (hsStar_rng w).2
            (hsStar_rng _).1 (hge_all _).1 (hge_all _).2
            (hsStar_rng _).1 (hge_all _).1 (hge_all _).2
        exact hle_w.trans (hsStar_mem.2.2 w hw)
  have hle_star : t ≤ sStar v := by
    have := hsStar_ge (upd t) hupd_mem v
    simpa [upd] using this
  linarith

end PerronRadii

end PaperLib.CirclePacking
