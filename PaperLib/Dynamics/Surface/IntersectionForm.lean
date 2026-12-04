module

public import PaperLib.Dynamics.Surface.SchreierHomology
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Algebraic Intersection Form and Cellular Poincaré Duality of Origamis

Building on `PaperLib.Dynamics.Surface.SchreierHomology`, this module constructs the chain-level
intersection pairing $\beta_O : C_1(O; R) \to_R C_1(O; R) \to_R R$ and the algebraic intersection
bilinear form $\omega_O : H_1(O; R) \to_R H_1(O; R) \to_R R$ of a combinatorial origami $O$ over an
arbitrary commutative ring $R$, computes $\omega_E$ on the trivial torus origami, proves
skew-symmetry and alternatingness over arbitrary commutative rings (including characteristic $2$),
and establishes cellular Poincaré duality (`LinearMap.SeparatingLeft`, `LinearMap.SeparatingRight`,
and `LinearMap.BilinForm.Nondegenerate`) on finite square sets over arbitrary fields.

## Main declarations

- `Dynamics.Origami.chainIntersectionPairing`,
  `Dynamics.Origami.chainIntersectionPairing_apply_fintype`,
  `Dynamics.Origami.chainIntersectionPairing_boundary2_left`,
  `Dynamics.Origami.chainIntersectionPairing_boundary2_right`,
  `Dynamics.Origami.chainIntersectionPairing_add_swap_of_mem_cycle1`: chain-level intersection
  pairing $\beta_O$, boundary annihilation against $1$-cycles, and skew-symmetry on $Z_1(O; R)$.
- `Dynamics.Origami.intersectionForm`, `Dynamics.Origami.intersectionForm_trivial`,
  `Dynamics.Origami.intersectionForm_add_swap`, `Dynamics.Origami.intersectionForm_swap`,
  `Dynamics.Origami.isAlt_intersectionForm`, `Dynamics.Origami.intersectionForm_self`: descended
  algebraic intersection form $\omega_O$ on $H_1(O; R)$, torus determinant formula, skew-symmetry,
  and alternatingness over every commutative ring.
- `Dynamics.Origami.separatingLeft_intersectionForm`,
  `Dynamics.Origami.separatingRight_intersectionForm`,
  `Dynamics.Origami.nondegenerate_intersectionForm`: cellular Poincaré duality on finite origamis
  over arbitrary fields.
-/

@[expose] public section

namespace Dynamics

namespace Origami

section ChainAndHomologyIntersection

/-- Chain-level algebraic intersection pairing $\beta_O : C_1(O; R) \to_R C_1(O; R) \to_R R$
sending $(e_{s, 0}, y) \mapsto y(\sigma_b^{-1}(s), 1)$ and
$(e_{s, 1}, y) \mapsto -y(\sigma_a^{-1}(s), 0)$. -/
noncomputable def chainIntersectionPairing {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] : LinearMap.BilinForm R (O.Chain1 R) :=
  Finsupp.linearCombination R fun e ↦
    if e.2 = 0 then Finsupp.lapply (R := R) (O.σb⁻¹ e.1, 1)
    else -Finsupp.lapply (R := R) (O.σa⁻¹ e.1, 0)

/-- Definitional formula for `O.chainIntersectionPairing R`. -/
lemma chainIntersectionPairing_def {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    O.chainIntersectionPairing R =
      Finsupp.linearCombination R fun e ↦
        if e.2 = 0 then Finsupp.lapply (R := R) (O.σb⁻¹ e.1, 1)
        else -Finsupp.lapply (R := R) (O.σa⁻¹ e.1, 0) := rfl

/-- Evaluation of `O.chainIntersectionPairing R` on a horizontal basis $1$-chain in the left slot.
-/
@[simp, grind =]
lemma chainIntersectionPairing_single_zero {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (s : Sq) (r : R) (y : O.Chain1 R) :
    O.chainIntersectionPairing R (Finsupp.single (s, 0) r) y = r * y (O.σb⁻¹ s, 1) := by
  simp [chainIntersectionPairing_def]

/-- Evaluation of `O.chainIntersectionPairing R` on a vertical basis $1$-chain in the left slot. -/
@[simp, grind =]
lemma chainIntersectionPairing_single_one {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (s : Sq) (r : R) (y : O.Chain1 R) :
    O.chainIntersectionPairing R (Finsupp.single (s, 1) r) y = -(r * y (O.σa⁻¹ s, 0)) := by
  simp [chainIntersectionPairing_def]

/-- Evaluation of `O.chainIntersectionPairing R` on a horizontal basis $1$-chain in the right
slot. -/
lemma chainIntersectionPairing_right_single_zero {Sq : Type*} (O : Origami Sq)
    (R : Type*) [CommRing R] (y : O.Chain1 R) (s : Sq) (r : R) :
    O.chainIntersectionPairing R y (Finsupp.single (s, 0) r) = -(y (O.σa s, 1) * r) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]; ring
  | single e c =>
    rcases e with ⟨u, j⟩
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [chainIntersectionPairing_single_zero,
        Finsupp.single_eq_of_ne (a := (s, (0 : Fin 2))) (a' := (O.σb⁻¹ u, 1)) (by simp),
        Finsupp.single_eq_of_ne (a := (u, (0 : Fin 2))) (a' := (O.σa s, 1)) (by simp)]
      ring
    · rw [chainIntersectionPairing_single_one]
      by_cases hu : O.σa⁻¹ u = s
      · have hu' : u = O.σa s := hu ▸ (O.σa.apply_symm_apply u).symm
        subst hu'; simp
      · have hu' : (O.σa s, (1 : Fin 2)) ≠ (u, 1) :=
          fun h ↦ hu ((Prod.mk.inj h).1.symm ▸ O.σa.symm_apply_apply s)
        rw [Finsupp.single_eq_of_ne (a := (s, (0 : Fin 2))) (a' := (O.σa⁻¹ u, 0))
          (fun h ↦ hu (Prod.mk.inj h).1), Finsupp.single_eq_of_ne hu']
        ring

/-- Evaluation of `O.chainIntersectionPairing R` on a vertical basis $1$-chain in the right slot.
-/
lemma chainIntersectionPairing_right_single_one {Sq : Type*} (O : Origami Sq)
    (R : Type*) [CommRing R] (y : O.Chain1 R) (s : Sq) (r : R) :
    O.chainIntersectionPairing R y (Finsupp.single (s, 1) r) = y (O.σb s, 0) * r := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]; ring
  | single e c =>
    rcases e with ⟨u, j⟩
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [chainIntersectionPairing_single_zero]
      by_cases hu : O.σb⁻¹ u = s
      · have hu' : u = O.σb s := hu ▸ (O.σb.apply_symm_apply u).symm
        subst hu'; simp
      · have hu' : (O.σb s, (0 : Fin 2)) ≠ (u, 0) :=
          fun h ↦ hu ((Prod.mk.inj h).1.symm ▸ O.σb.symm_apply_apply s)
        rw [Finsupp.single_eq_of_ne (a := (s, (1 : Fin 2))) (a' := (O.σb⁻¹ u, 1))
          (fun h ↦ hu (Prod.mk.inj h).1), Finsupp.single_eq_of_ne hu']
        ring
    · rw [chainIntersectionPairing_single_one,
        Finsupp.single_eq_of_ne (a := (s, (1 : Fin 2))) (a' := (O.σa⁻¹ u, 0)) (by simp),
        Finsupp.single_eq_of_ne (a := (u, (1 : Fin 2))) (a' := (O.σb s, 0)) (by simp)]
      ring

/-- Explicit finite-sum formula for `O.chainIntersectionPairing R` on a finite square set `Sq`. -/
theorem chainIntersectionPairing_apply_fintype {Sq : Type*} [Fintype Sq] (O : Origami Sq)
    (R : Type*) [CommRing R] (x y : O.Chain1 R) :
    O.chainIntersectionPairing R x y =
      ∑ s : Sq, (x (s, 0) * y (O.σb⁻¹ s, 1) - x (s, 1) * y (O.σa⁻¹ s, 0)) := by
  conv_lhs => rw [← Finsupp.univ_sum_single x]
  rw [map_sum, LinearMap.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.sum_univ_two, chainIntersectionPairing_single_zero, chainIntersectionPairing_single_one]
  ring

/-- Explicit `Finsupp.sum` formula for `O.chainIntersectionPairing R` on arbitrary (possibly
infinite) square sets `Sq`. -/
theorem chainIntersectionPairing_eq_sum {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (x y : O.Chain1 R) :
    O.chainIntersectionPairing R x y =
      x.sum fun e r ↦ if e.2 = 0 then r * y (O.σb⁻¹ e.1, 1) else -(r * y (O.σa⁻¹ e.1, 0)) := by
  rw [chainIntersectionPairing_def, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply]
  refine Finsupp.sum_congr fun ⟨s, i⟩ _ ↦ ?_
  fin_cases i <;> simp

/-- Against any $1$-cycle $y \in Z_1(O; R)$, `O.chainIntersectionPairing R` vanishes on all
$1$-boundaries $\partial_2(w)$ in the left argument. -/
theorem chainIntersectionPairing_boundary2_left {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (w : O.Chain2 R) {y : O.Chain1 R} (hy : y ∈ O.Cycle1 R) :
    O.chainIntersectionPairing R (O.boundary2 R w) y = 0 := by
  have hv : ∀ v : O.Vertices, O.chainIntersectionPairing R (O.vertexBoundaryChain R v) y = 0 := by
    intro v
    obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
    rw [vertexBoundaryChain_vertexMk]
    set m := O.vertexRamification (O.vertexMk s)
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, pow_zero, schreierChain_one, map_zero, LinearMap.zero_apply]
    · rw [schreierChain_pow, freeMonodromyHom_cornerWord, map_sum, LinearMap.sum_apply]
      have hterm : ∀ t : Sq, O.chainIntersectionPairing R (O.schreierChain R cornerWord t) y =
          (-y (O.σa⁻¹ t, 0) + y (t, 1)) +
            (y (O.cornerPerm t, 0) - y (O.σb⁻¹ (O.cornerPerm t), 1)) := fun t ↦ by
        rw [O.schreierChain_cornerWord R]
        simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
          chainIntersectionPairing_single_one, chainIntersectionPairing_single_zero, one_mul,
          Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      have hshift : ∑ k ∈ Finset.range m,
          (y (O.cornerPerm ((O.cornerPerm ^ k) s), 0) -
            y (O.σb⁻¹ (O.cornerPerm ((O.cornerPerm ^ k) s)), 1)) =
          ∑ k ∈ Finset.range m,
            (y ((O.cornerPerm ^ k) s, 0) - y (O.σb⁻¹ ((O.cornerPerm ^ k) s), 1)) := by
        let g : Sq → R := fun t ↦ y (t, 0) - y (O.σb⁻¹ t, 1)
        change ∑ k ∈ Finset.range m, g (O.cornerPerm ((O.cornerPerm ^ k) s)) =
          ∑ k ∈ Finset.range m, g ((O.cornerPerm ^ k) s)
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
        have hfix : (O.cornerPerm ^ (n + 1)) s = s := by
          rw [← Nat.succ_eq_add_one, ← hn]
          change (O.cornerPerm ^ O.vertexRamification (O.vertexMk s)) s = s
          rw [vertexRamification_vertexMk]
          exact O.cornerPerm.pow_minimalPeriod s
        rw [hn, Nat.succ_eq_add_one]
        have hstep : ∀ k : ℕ, O.cornerPerm ((O.cornerPerm ^ k) s) = (O.cornerPerm ^ (k + 1)) s :=
          fun k ↦ by rw [pow_succ']; rfl
        simp_rw [hstep]
        have h1 := Finset.sum_range_succ' (fun k ↦ g ((O.cornerPerm ^ k) s)) n
        have h2 := Finset.sum_range_succ (fun k ↦ g ((O.cornerPerm ^ (k + 1)) s)) n
        rw [pow_zero, Equiv.Perm.one_apply] at h1
        rw [h2, hfix, h1]
      rw [hshift, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hcyc := O.boundary1_apply R y ((O.cornerPerm ^ k) s)
      have hy0 : O.boundary1 R y = 0 := (O.mem_cycle1_iff R y).mp hy
      rw [hy0, Finsupp.zero_apply] at hcyc
      calc
        (-y (O.σa⁻¹ ((O.cornerPerm ^ k) s), 0) + y ((O.cornerPerm ^ k) s, 1)) +
            (y ((O.cornerPerm ^ k) s, 0) - y (O.σb⁻¹ ((O.cornerPerm ^ k) s), 1)) =
          -(y (O.σa⁻¹ ((O.cornerPerm ^ k) s), 0) - y ((O.cornerPerm ^ k) s, 0) +
              y (O.σb⁻¹ ((O.cornerPerm ^ k) s), 1) - y ((O.cornerPerm ^ k) s, 1)) := by ring
        _ = 0 := by rw [← hcyc, neg_zero]
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single v r => simp [hv v]

/-- Skew-symmetry of `O.chainIntersectionPairing R` on $1$-cycles $x, y \in Z_1(O; R)$:
$\beta_O(x, y) + \beta_O(y, x) = 0$. -/
theorem chainIntersectionPairing_add_swap_of_mem_cycle1 {Sq : Type*} (O : Origami Sq)
    (R : Type*) [CommRing R] {x y : O.Chain1 R} (hx : x ∈ O.Cycle1 R) (hy : y ∈ O.Cycle1 R) :
    O.chainIntersectionPairing R x y + O.chainIntersectionPairing R y x = 0 := by
  let zy : Sq → R := fun s ↦ y (s, 1) - y (O.σa⁻¹ s, 0)
  let Φ : O.Chain0 R →ₗ[R] R := Finsupp.linearCombination R zy
  have hlin : (O.chainIntersectionPairing R).flip y + O.chainIntersectionPairing R y =
      -Φ.comp (O.boundary1 R) := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    have hy0 : O.boundary1 R y = 0 := (O.mem_cycle1_iff R y).mp hy
    have hy_s : O.boundary1 R y s = 0 := by rw [hy0]; rfl
    have hy_bs : O.boundary1 R y (O.σb s) = 0 := by rw [hy0]; rfl
    rw [O.boundary1_apply R y s] at hy_s
    rw [O.boundary1_apply R y (O.σb s)] at hy_bs
    have hbinv : O.σb⁻¹ (O.σb s) = s := O.σb.symm_apply_apply s
    rw [hbinv] at hy_bs
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change O.chainIntersectionPairing R (Finsupp.single (s, 0) r) y +
          O.chainIntersectionPairing R y (Finsupp.single (s, 0) r) =
        -Φ (O.boundary1 R (Finsupp.single (s, 0) r))
      rw [chainIntersectionPairing_single_zero, chainIntersectionPairing_right_single_zero,
        boundary1_single]
      simp only [Matrix.cons_val_zero, map_sub, Φ, Finsupp.linearCombination_single, zy,
        smul_eq_mul]
      have hainv : O.σa⁻¹ (O.σa s) = s := O.σa.symm_apply_apply s
      rw [hainv]
      calc
        r * y (O.σb⁻¹ s, 1) + -(y (O.σa s, 1) * r) =
          -(r * (y (O.σa s, 1) - y (s, 0)) - r * (y (s, 1) - y (O.σa⁻¹ s, 0))) +
            r * (y (O.σa⁻¹ s, 0) - y (s, 0) + y (O.σb⁻¹ s, 1) - y (s, 1)) := by ring
        _ = -(r * (y (O.σa s, 1) - y (s, 0)) - r * (y (s, 1) - y (O.σa⁻¹ s, 0))) := by
          rw [hy_s, mul_zero, add_zero]
    · change O.chainIntersectionPairing R (Finsupp.single (s, 1) r) y +
          O.chainIntersectionPairing R y (Finsupp.single (s, 1) r) =
        -Φ (O.boundary1 R (Finsupp.single (s, 1) r))
      rw [chainIntersectionPairing_single_one, chainIntersectionPairing_right_single_one,
        boundary1_single]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, Φ,
        Finsupp.linearCombination_single, zy, smul_eq_mul]
      calc
        -(r * y (O.σa⁻¹ s, 0)) + y (O.σb s, 0) * r =
          -(r * (y (O.σb s, 1) - y (O.σa⁻¹ (O.σb s), 0)) - r * (y (s, 1) - y (O.σa⁻¹ s, 0))) -
            r * (y (O.σa⁻¹ (O.σb s), 0) - y (O.σb s, 0) + y (s, 1) - y (O.σb s, 1)) := by ring
        _ = -(r * (y (O.σb s, 1) - y (O.σa⁻¹ (O.σb s), 0)) -
              r * (y (s, 1) - y (O.σa⁻¹ s, 0))) := by
          rw [hy_bs, mul_zero, sub_zero]
  have hx0 := LinearMap.congr_fun hlin x
  have hbx : O.boundary1 R x = 0 := (O.mem_cycle1_iff R x).mp hx
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    hbx, map_zero, neg_zero] at hx0
  exact hx0

/-- Against any $1$-cycle $x \in Z_1(O; R)$, `O.chainIntersectionPairing R` vanishes on all
$1$-boundaries $\partial_2(w)$ in the right argument. -/
theorem chainIntersectionPairing_boundary2_right {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] {x : O.Chain1 R} (hx : x ∈ O.Cycle1 R) (w : O.Chain2 R) :
    O.chainIntersectionPairing R x (O.boundary2 R w) = 0 := by
  have hsum := O.chainIntersectionPairing_add_swap_of_mem_cycle1 R hx
    (O.boundary1_boundary2_apply R w)
  rw [O.chainIntersectionPairing_boundary2_left R w hx, add_zero] at hsum
  exact hsum

/-- Algebraic intersection bilinear form $\omega_O : H_1(O; R) \to_R H_1(O; R) \to_R R$ descended
from `O.chainIntersectionPairing R`. -/
noncomputable def intersectionForm {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (O.Homology1 R) :=
  O.homologyLift R
    (LinearMap.flip (O.homologyLift R
      (((O.chainIntersectionPairing R).compl₁₂ (O.Cycle1 R).subtype (O.Cycle1 R).subtype).flip)
      fun w ↦ LinearMap.ext fun z₁ ↦ O.chainIntersectionPairing_boundary2_right R z₁.2 w))
    (fun w ↦ O.homology_hom_ext R fun z₂ ↦ O.chainIntersectionPairing_boundary2_left R w z₂.2)

/-- Definitional formula for `O.intersectionForm R`. -/
lemma intersectionForm_def {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    O.intersectionForm R =
      O.homologyLift R
        (LinearMap.flip (O.homologyLift R
          (((O.chainIntersectionPairing R).compl₁₂ (O.Cycle1 R).subtype (O.Cycle1 R).subtype).flip)
          fun w ↦ LinearMap.ext fun z₁ ↦ O.chainIntersectionPairing_boundary2_right R z₁.2 w))
        (fun w ↦ O.homology_hom_ext R fun z₂ ↦
          O.chainIntersectionPairing_boundary2_left R w z₂.2) := rfl

/-- Evaluation of `O.intersectionForm R` on homology classes of $1$-cycles. -/
@[simp, grind =]
lemma intersectionForm_homologyMk {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (z₁ z₂ : O.Cycle1 R) :
    O.intersectionForm R (O.homologyMk R z₁) (O.homologyMk R z₂) =
      O.chainIntersectionPairing R z₁.1 z₂.1 := rfl

/-- Under `homology1TrivialEquiv R`, `Origami.trivial.intersectionForm R` equals the standard
symplectic determinant $u_0 v_1 - u_1 v_0$. -/
@[simp, grind =]
theorem intersectionForm_trivial (R : Type*) [CommRing R] (α β : trivial.Homology1 R) :
    trivial.intersectionForm R α β =
      homology1TrivialEquiv R α 0 * homology1TrivialEquiv R β 1 -
        homology1TrivialEquiv R α 1 * homology1TrivialEquiv R β 0 := by
  obtain ⟨z₁, rfl⟩ := trivial.surjective_homologyMk R α
  obtain ⟨z₂, rfl⟩ := trivial.surjective_homologyMk R β
  rw [intersectionForm_homologyMk, chainIntersectionPairing_apply_fintype, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton]
  simp

/-- Skew-symmetry of `O.intersectionForm R` over any commutative ring $R$:
$\omega_O(\alpha, \beta) + \omega_O(\beta, \alpha) = 0$. -/
theorem intersectionForm_add_swap {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (α β : O.Homology1 R) :
    O.intersectionForm R α β + O.intersectionForm R β α = 0 := by
  obtain ⟨z₁, rfl⟩ := O.surjective_homologyMk R α
  obtain ⟨z₂, rfl⟩ := O.surjective_homologyMk R β
  exact O.chainIntersectionPairing_add_swap_of_mem_cycle1 R z₁.2 z₂.2

/-- Negated-swap identity $\omega_O(\alpha, \beta) = -\omega_O(\beta, \alpha)$ over any commutative
ring $R$. -/
theorem intersectionForm_swap {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (α β : O.Homology1 R) :
    O.intersectionForm R α β = -O.intersectionForm R β α :=
  eq_neg_of_add_eq_zero_left (O.intersectionForm_add_swap R α β)

private lemma chainIntersectionPairing_mapRange_intCast {Sq : Type*} (O : Origami Sq)
    (R : Type*) [CommRing R] (x y : O.Chain1 ℤ) :
    O.chainIntersectionPairing R
        (x.mapRange (Int.castRingHom R) (map_zero _))
        (y.mapRange (Int.castRingHom R) (map_zero _)) =
      Int.castRingHom R (O.chainIntersectionPairing ℤ x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [Finsupp.mapRange_add (hf' := map_add (Int.castRingHom R)), map_add,
      LinearMap.add_apply, ih₁, ih₂, map_add, LinearMap.add_apply, map_add]
  | single e c =>
    rcases e with ⟨s, i⟩
    fin_cases i <;> simp [Finsupp.mapRange_single]

/-- `O.intersectionForm R` is alternating (`LinearMap.IsAlt`) on arbitrary square sets `Sq` and
commutative rings $R$ (including characteristic $2$). -/
theorem isAlt_intersectionForm {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] :
    (O.intersectionForm R).IsAlt := by
  intro α
  obtain ⟨⟨x, hx⟩, rfl⟩ := O.surjective_homologyMk R α
  rw [intersectionForm_homologyMk]
  let qMk : Sq → MulAction.orbitRel.Quotient O.monodromySubgroup Sq := Quotient.mk''
  let baseSq : Sq → Sq := fun s ↦ Quotient.out (qMk s)
  have hreach : ∀ s : Sq, ∃ w : FreeGroup (Fin 2), O.freeMonodromyHom w (baseSq s) = s :=
    fun s ↦ by
      have hrel : (MulAction.orbitRel O.monodromySubgroup Sq).r s (baseSq s) :=
        Quotient.exact' (Quotient.out_eq' (qMk s)).symm
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
      rcases hrel with ⟨⟨g, hg⟩, hgs⟩
      rw [← O.range_freeMonodromyHom] at hg
      rcases hg with ⟨w, rfl⟩
      exact ⟨w, hgs⟩
  choose word hword using hreach
  have hbase_step : ∀ (i : Fin 2) (s : Sq), baseSq (![O.σa, O.σb] i s) = baseSq s :=
    fun i s ↦ by
      refine congrArg Quotient.out (Quotient.sound' ?_)
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      fin_cases i
      · exact ⟨⟨O.σa, O.σa_mem_monodromySubgroup⟩, rfl⟩
      · exact ⟨⟨O.σb, O.σb_mem_monodromySubgroup⟩, rfl⟩
  let pathChainR : Sq → O.Chain1 R := fun s ↦ O.schreierChain R (word s) (baseSq s)
  let fundCycR : Sq × Fin 2 → O.Chain1 R := fun e ↦
    Finsupp.single e 1 + pathChainR e.1 - pathChainR (![O.σa, O.σb] e.2 e.1)
  let pathChainZ : Sq → O.Chain1 ℤ := fun s ↦ O.schreierChain ℤ (word s) (baseSq s)
  let fundCycZ : Sq × Fin 2 → O.Chain1 ℤ := fun e ↦
    Finsupp.single e 1 + pathChainZ e.1 - pathChainZ (![O.σa, O.σb] e.2 e.1)
  have hfundR_mem : ∀ e : Sq × Fin 2, fundCycR e ∈ O.Cycle1 R := fun ⟨s, i⟩ ↦ by
    rw [O.mem_cycle1_iff]
    dsimp only [fundCycR, pathChainR]
    rw [map_sub, map_add, boundary1_single, O.boundary1_schreierChain, O.boundary1_schreierChain,
      hword s, hword (![O.σa, O.σb] i s), hbase_step i s]
    abel
  have hfundZ_mem : ∀ e : Sq × Fin 2, fundCycZ e ∈ O.Cycle1 ℤ := fun ⟨s, i⟩ ↦ by
    rw [O.mem_cycle1_iff]
    dsimp only [fundCycZ, pathChainZ]
    rw [map_sub, map_add, boundary1_single, O.boundary1_schreierChain, O.boundary1_schreierChain,
      hword s, hword (![O.σa, O.σb] i s), hbase_step i s]
    abel
  have hfund_self : ∀ e : Sq × Fin 2,
      O.chainIntersectionPairing R (fundCycR e) (fundCycR e) = 0 := fun e ↦ by
    have hmap : (fundCycZ e).mapRange (Int.castRingHom R) (map_zero _) = fundCycR e := by
      simp only [fundCycZ, pathChainZ, fundCycR, pathChainR,
        Finsupp.mapRange_sub (hf' := map_sub (Int.castRingHom R)),
        Finsupp.mapRange_add (hf' := map_add (Int.castRingHom R)),
        Finsupp.mapRange_single, map_one, mapRange_schreierChain]
    have hint : O.chainIntersectionPairing ℤ (fundCycZ e) (fundCycZ e) = 0 := by
      have h2 := O.chainIntersectionPairing_add_swap_of_mem_cycle1 ℤ
        (hfundZ_mem e) (hfundZ_mem e)
      omega
    rw [← hmap, chainIntersectionPairing_mapRange_intCast, hint, map_zero]
  have hspan_id : LinearMap.id - Finsupp.linearCombination R fundCycR =
      (Finsupp.linearCombination R pathChainR).comp (O.boundary1 R) := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lsingle_apply, Finsupp.linearCombination_single, fundCycR, smul_sub, smul_add,
      Finsupp.smul_single', mul_one, boundary1_single, map_sub]
    abel
  have hx_eq : Finsupp.linearCombination R fundCycR x = x := by
    have h0 := LinearMap.congr_fun hspan_id x
    have hbx : O.boundary1 R x = 0 := (O.mem_cycle1_iff R x).mp hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      hbx, map_zero, sub_eq_zero] at h0
    exact h0.symm
  have hspan : x ∈ Submodule.span R (Set.range fundCycR) := by
    rw [← Finsupp.range_linearCombination, LinearMap.mem_range]
    exact ⟨x, hx_eq⟩
  refine Submodule.span_induction (p := fun u _ ↦
      u ∈ O.Cycle1 R ∧ O.chainIntersectionPairing R u u = 0)
    (fun u hu ↦ by rcases hu with ⟨e, rfl⟩; exact ⟨hfundR_mem e, hfund_self e⟩)
    ⟨(O.Cycle1 R).zero_mem, by simp⟩
    (fun u v _ _ ⟨hu, hu0⟩ ⟨hv, hv0⟩ ↦ ⟨(O.Cycle1 R).add_mem hu hv, by
      have hskew := O.chainIntersectionPairing_add_swap_of_mem_cycle1 R hv hu
      simp only [map_add, LinearMap.add_apply, hu0, hv0, zero_add, add_zero]
      exact hskew⟩)
    (fun c u _ ⟨hu, hu0⟩ ↦ ⟨(O.Cycle1 R).smul_mem c hu, by simp [hu0]⟩)
    hspan |>.2

/-- Self-pairing vanishing $\omega_O(\alpha, \alpha) = 0$ over every commutative ring $R$. -/
@[simp, grind =]
theorem intersectionForm_self {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R]
    (α : O.Homology1 R) :
    O.intersectionForm R α α = 0 :=
  O.isAlt_intersectionForm R α

end ChainAndHomologyIntersection

section CellularPoincareDuality

private lemma exists_linear_comp_of_ker_le {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (L : U →ₗ[K] W) (φ : U →ₗ[K] K) (hker : LinearMap.ker L ≤ LinearMap.ker φ) :
    ∃ ψ : W →ₗ[K] K, ψ.comp L = φ := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range L)
  let φ₀ : LinearMap.range L →ₗ[K] K :=
    (Submodule.liftQ (LinearMap.ker L) φ hker).comp L.quotKerEquivRange.symm.toLinearMap
  refine ⟨φ₀.comp (Submodule.projectionOnto (LinearMap.range L) C hC), ?_⟩
  ext u
  simp only [LinearMap.comp_apply, φ₀]
  have hproj : Submodule.projectionOnto (LinearMap.range L) C hC (L u) = L.rangeRestrict u :=
    Submodule.projectionOnto_apply_left hC (L.rangeRestrict u)
  have hsymm : L.quotKerEquivRange.symm (L.rangeRestrict u) = Submodule.Quotient.mk u :=
    L.quotKerEquivRange.symm_apply_apply (Submodule.Quotient.mk u)
  rw [hproj, LinearEquiv.coe_coe, hsymm, Submodule.liftQ_apply]

private lemma exists_cornerPerm_coboundary {Sq : Type*} [Finite Sq] (O : Origami Sq)
    (K : Type*) [Field K] (g : O.Chain0 K)
    (hg : (Finsupp.lmapDomain K K O.vertexMk) g = 0) :
    ∃ f : Sq → K, ∀ s : Sq, f (O.cornerPerm s) - f s = g s := by
  cases nonempty_fintype Sq
  cases nonempty_fintype O.Vertices
  classical
  let Tstar : (Sq → K) →ₗ[K] (Sq → K) :=
    { toFun := fun h s ↦ h (O.cornerPerm⁻¹ s) - h s
      map_add' := fun h₁ h₂ ↦ by ext s; simp; ring
      map_smul' := fun c h ↦ by ext s; simp; ring }
  let gFun : (Sq → K) →ₗ[K] K :=
    { toFun := fun h ↦ ∑ s : Sq, g s * h s
      map_add' := fun h₁ h₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c h ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hTker : LinearMap.ker Tstar ≤ LinearMap.ker gFun := by
    intro h hh
    rw [LinearMap.mem_ker] at hh ⊢
    have hconst_step : ∀ s : Sq, h (O.cornerPerm s) = h s := fun s ↦ by
      have hs := congrFun hh (O.cornerPerm s)
      simp only [Tstar, LinearMap.coe_mk, AddHom.coe_mk, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at hs
      exact hs.symm
    have hconst : ∀ s₁ s₂ : Sq, O.vertexMk s₁ = O.vertexMk s₂ → h s₁ = h s₂ := by
      intro s₁ s₂ hv
      rcases (O.vertexMk_eq_iff s₂ s₁).mp hv.symm with ⟨k, rfl⟩
      clear hv
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        have hz : O.cornerPerm ^ ((n : ℤ) + 1) = O.cornerPerm * O.cornerPerm ^ (n : ℤ) := by
          rw [add_comm, zpow_one_add]
        rw [hz, Equiv.Perm.mul_apply, hconst_step, ih]
      | pred n ih =>
        have h1 := hconst_step ((O.cornerPerm ^ (-(n : ℤ) - 1)) s₂)
        have h2 : O.cornerPerm ((O.cornerPerm ^ (-(n : ℤ) - 1)) s₂) =
            (O.cornerPerm ^ (-(n : ℤ))) s₂ := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
        rw [h2, ih] at h1
        exact h1.symm
    let hV : O.Vertices → K := fun v ↦ Quotient.liftOn v h fun s₁ s₂ hr ↦
      hconst s₁ s₂ ((O.vertexMk_eq_iff s₁ s₂).mpr hr)
    have hhV : ∀ s : Sq, h s = hV (O.vertexMk s) := fun _ ↦ rfl
    change ∑ s : Sq, g s * h s = 0
    simp_rw [hhV]
    rw [← Finset.sum_fiberwise_of_maps_to (g := O.vertexMk) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hv0 : ((Finsupp.lmapDomain K K O.vertexMk) g) v = 0 := by rw [hg]; rfl
    have hv0' : ∑ s ∈ Finset.univ.filter (fun s ↦ O.vertexMk s = v), g s = 0 := by
      conv_lhs at hv0 => rw [← Finsupp.univ_sum_single g]
      rw [map_sum, Finsupp.finsetSum_apply] at hv0
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_apply] at hv0
      rw [Finset.sum_filter]
      exact hv0
    have hsum_v : ∑ s ∈ Finset.univ.filter (fun s ↦ O.vertexMk s = v),
        g s * hV (O.vertexMk s) =
        (∑ s ∈ Finset.univ.filter (fun s ↦ O.vertexMk s = v), g s) * hV v := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    rw [hsum_v, hv0', zero_mul]
  obtain ⟨μ, hμ⟩ := exists_linear_comp_of_ker_le Tstar gFun hTker
  refine ⟨fun t ↦ μ (Pi.single t 1), fun s ↦ ?_⟩
  have hs := LinearMap.congr_fun hμ (Pi.single s 1)
  have hTs : Tstar (Pi.single s 1) = Pi.single (O.cornerPerm s) 1 - Pi.single s 1 := by
    ext u
    simp only [Tstar, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
    congr 1
    by_cases hu : O.cornerPerm⁻¹ u = s
    · have hu' : u = O.cornerPerm s := hu ▸ (O.cornerPerm.apply_symm_apply u).symm
      subst hu'; simp
    · have hu' : O.cornerPerm s ≠ u := fun h ↦ hu (h ▸ O.cornerPerm.symm_apply_apply s)
      rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu'.symm]
  have hgs : gFun (Pi.single s 1) = g s := by simp [gFun, Pi.single_apply]
  rw [LinearMap.comp_apply, hTs, map_sub, hgs] at hs
  exact hs

private noncomputable def primalBoundary1 {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] : O.Chain1 R →ₗ[R] O.Chain2 R :=
  Finsupp.linearCombination R fun e ↦
    Finsupp.single (O.vertexMk e.1) 1 -
      Finsupp.single (O.vertexMk ((![O.σa, O.σb] e.2)⁻¹ e.1)) 1

private noncomputable def primalBoundary2 {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] : O.Chain0 R →ₗ[R] O.Chain1 R :=
  Finsupp.linearCombination R fun s ↦
    Finsupp.single (O.σb⁻¹ s, 0) 1 + Finsupp.single (s, 1) 1 -
      Finsupp.single (s, 0) 1 - Finsupp.single (O.σa⁻¹ s, 1) 1

private lemma primalBoundary2_apply_zero {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (z : O.Chain0 R) (t : Sq) :
    primalBoundary2 O R z (t, 0) = z (O.σb t) - z t := by
  classical
  have hlin : (Finsupp.lapply (R := R) (t, 0)).comp (primalBoundary2 O R) =
      Finsupp.lapply (R := R) (O.σb t) - Finsupp.lapply (R := R) t := by
    refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, primalBoundary2,
      Finsupp.linearCombination_single, Finsupp.lapply_apply, smul_sub, smul_add,
      Finsupp.smul_single', mul_one, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      LinearMap.sub_apply]
    rw [Finsupp.single_eq_of_ne (a := (s, (1 : Fin 2))) (a' := (t, 0)) (by simp),
      Finsupp.single_eq_of_ne (a := (O.σa⁻¹ s, (1 : Fin 2))) (a' := (t, 0)) (by simp),
      add_zero, sub_zero]
    congr 1
    · by_cases h : O.σb⁻¹ s = t
      · have hs : s = O.σb t := h ▸ (O.σb.apply_symm_apply s).symm
        subst hs; simp
      · have hs : O.σb t ≠ s := fun hs ↦ h (hs.symm ▸ O.σb.symm_apply_apply t)
        rw [Finsupp.single_eq_of_ne (fun he ↦ h (Prod.mk.inj he).1.symm),
          Finsupp.single_eq_of_ne hs]
    · by_cases h : s = t
      · subst h; simp
      · rw [Finsupp.single_eq_of_ne (fun he ↦ h (Prod.mk.inj he).1.symm),
          Finsupp.single_eq_of_ne (Ne.symm h)]
  exact LinearMap.congr_fun hlin z

private lemma primalBoundary2_apply_one {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] (z : O.Chain0 R) (t : Sq) :
    primalBoundary2 O R z (t, 1) = z t - z (O.σa t) := by
  classical
  have hlin : (Finsupp.lapply (R := R) (t, 1)).comp (primalBoundary2 O R) =
      Finsupp.lapply (R := R) t - Finsupp.lapply (R := R) (O.σa t) := by
    refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, primalBoundary2,
      Finsupp.linearCombination_single, Finsupp.lapply_apply, smul_sub, smul_add,
      Finsupp.smul_single', mul_one, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      LinearMap.sub_apply]
    rw [Finsupp.single_eq_of_ne (a := (O.σb⁻¹ s, (0 : Fin 2))) (a' := (t, 1)) (by simp),
      Finsupp.single_eq_of_ne (a := (s, (0 : Fin 2))) (a' := (t, 1)) (by simp),
      zero_add, sub_zero]
    congr 1
    · by_cases h : s = t
      · subst h; simp
      · rw [Finsupp.single_eq_of_ne (fun he ↦ h (Prod.mk.inj he).1.symm),
          Finsupp.single_eq_of_ne (Ne.symm h)]
    · by_cases h : O.σa⁻¹ s = t
      · have hs : s = O.σa t := h ▸ (O.σa.apply_symm_apply s).symm
        subst hs; simp
      · have hs : O.σa t ≠ s := fun hs ↦ h (hs.symm ▸ O.σa.symm_apply_apply t)
        rw [Finsupp.single_eq_of_ne (fun he ↦ h (Prod.mk.inj he).1.symm),
          Finsupp.single_eq_of_ne hs]
  exact LinearMap.congr_fun hlin z

/-- Cellular Poincaré duality (left separation): for any finite origami $O$ over any field $K$,
`O.intersectionForm K` is left-separating (`LinearMap.SeparatingLeft`). -/
theorem separatingLeft_intersectionForm {Sq : Type*} [Finite Sq] (O : Origami Sq) (K : Type*)
    [Field K] :
    (O.intersectionForm K).SeparatingLeft := by
  cases nonempty_fintype Sq
  cases nonempty_fintype O.Vertices
  classical
  intro α hα
  obtain ⟨⟨x, hx⟩, rfl⟩ := O.surjective_homologyMk K α
  rw [homologyMk_eq_zero_iff]
  let shiftPerm : Equiv.Perm (Sq × Fin 2) :=
    { toFun := fun e ↦ (![O.σa, O.σb] e.2 e.1, e.2)
      invFun := fun e ↦ ((![O.σa, O.σb] e.2)⁻¹ e.1, e.2)
      left_inv := fun ⟨s, i⟩ ↦ by fin_cases i <;> simp
      right_inv := fun ⟨s, i⟩ ↦ by fin_cases i <;> simp }
  let Φ₁ : O.Chain1 K ≃ₗ[K] O.Chain1 K := Finsupp.domLCongr shiftPerm
  have hΦ₁_apply : ∀ (y : O.Chain1 K) (t : Sq) (i : Fin 2),
      Φ₁ y (t, i) = y ((![O.σa, O.σb] i)⁻¹ t, i) := fun y t i ↦ by
    simp [Φ₁, shiftPerm]
  let pair1 : O.Chain1 K →ₗ[K] K :=
    Finsupp.linearCombination K fun e ↦
      if e.2 = 0 then -x (e.1, 1) else x (e.1, 0)
  have hpair_fintype : ∀ p : O.Chain1 K,
      pair1 p = ∑ t : Sq, (x (t, 0) * p (t, 1) - x (t, 1) * p (t, 0)) := fun p ↦ by
    conv_lhs => rw [← Finsupp.univ_sum_single p]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [pair1, Finsupp.linearCombination_single, ↓reduceIte, one_ne_zero, smul_eq_mul]
    ring
  have hpair_Φ₁ : ∀ y : O.Chain1 K, pair1 (Φ₁ y) = O.chainIntersectionPairing K x y := fun y ↦ by
    rw [hpair_fintype, O.chainIntersectionPairing_apply_fintype K x y]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hΦ₁_apply y t 1, hΦ₁_apply y t 0]
    simp
  have hd1Pr_Φ₁ : (primalBoundary1 O K).comp Φ₁.toLinearMap =
      (Finsupp.lmapDomain K K O.vertexMk).comp (O.boundary1 K) := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, Φ₁, shiftPerm,
        Finsupp.domLCongr_single, Equiv.coe_fn_mk, Matrix.cons_val_zero, primalBoundary1,
        Finsupp.linearCombination_single, Equiv.Perm.inv_def, Equiv.symm_apply_apply, smul_sub,
        Finsupp.smul_single', mul_one, boundary1_single, map_sub, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
    · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, Φ₁, shiftPerm,
        Finsupp.domLCongr_single, Equiv.coe_fn_mk, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        primalBoundary1, Finsupp.linearCombination_single, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, smul_sub, Finsupp.smul_single', mul_one, boundary1_single,
        map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hpair_d2Pr : ∀ z : O.Chain0 K, pair1 (primalBoundary2 O K z) = 0 := fun z ↦ by
    have hbx : O.boundary1 K x = 0 := (O.mem_cycle1_iff K x).mp hx
    have hlin : pair1.comp (primalBoundary2 O K) = (0 : O.Chain0 K →ₗ[K] K) := by
      refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
      have hxs : O.boundary1 K x s = 0 := by rw [hbx]; rfl
      rw [O.boundary1_apply K x s] at hxs
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, primalBoundary2,
        Finsupp.linearCombination_single, map_sub, map_add, map_smul, pair1, ↓reduceIte,
        one_ne_zero, smul_eq_mul, one_mul, LinearMap.zero_apply]
      calc
        r * (-x (O.σb⁻¹ s, 1) + x (s, 0) - -x (s, 1) - x (O.σa⁻¹ s, 0)) =
          -(r * (x (O.σa⁻¹ s, 0) - x (s, 0) + x (O.σb⁻¹ s, 1) - x (s, 1))) := by ring
        _ = 0 := by rw [hxs, mul_zero, neg_zero]
    exact LinearMap.congr_fun hlin z
  have hker_le : LinearMap.ker (primalBoundary1 O K) ≤ LinearMap.ker pair1 := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    let x₀ := Φ₁.symm p
    have hx₀_sum : (Finsupp.lmapDomain K K O.vertexMk) (O.boundary1 K x₀) = 0 := by
      have hc := LinearMap.congr_fun hd1Pr_Φ₁ x₀
      simpa [x₀, hp] using hc.symm
    obtain ⟨f, hf⟩ := exists_cornerPerm_coboundary O K (O.boundary1 K x₀) hx₀_sum
    let z : O.Chain0 K := ∑ t : Sq, Finsupp.single t (f (O.σa⁻¹ (O.σb⁻¹ t)))
    have hz_app : ∀ t : Sq, z t = f (O.σa⁻¹ (O.σb⁻¹ t)) := fun t ↦ by
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hbd_z : O.boundary1 K (Φ₁.symm (primalBoundary2 O K z)) = O.boundary1 K x₀ := by
      ext s
      rw [O.boundary1_apply K (Φ₁.symm (primalBoundary2 O K z)) s]
      have hsymm_app : ∀ (q : O.Chain1 K) (u : Sq) (i : Fin 2),
          Φ₁.symm q (u, i) = q (![O.σa, O.σb] i u, i) := fun q u i ↦ by
        have hq := hΦ₁_apply (Φ₁.symm q) (![O.σa, O.σb] i u) i
        rw [Φ₁.apply_symm_apply] at hq
        fin_cases i <;> simpa using hq.symm
      rw [hsymm_app _ _ 0, hsymm_app _ _ 0, hsymm_app _ _ 1, hsymm_app _ _ 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply, primalBoundary2_apply_zero,
        primalBoundary2_apply_one, hz_app]
      have hzc : f ((Equiv.symm O.σa) ((Equiv.symm O.σb) (O.σa (O.σb s)))) =
          f (O.cornerPerm s) := by
        rw [cornerPerm_apply]; rfl
      have hzs : f ((Equiv.symm O.σa) ((Equiv.symm O.σb) (O.σb (O.σa s)))) = f s := by
        rw [O.σb.symm_apply_apply, O.σa.symm_apply_apply]
      rw [hzc, hzs]
      calc
        f ((Equiv.symm O.σa) ((Equiv.symm O.σb) (O.σb s))) -
              f ((Equiv.symm O.σa) ((Equiv.symm O.σb) s)) -
            (f s - f ((Equiv.symm O.σa) ((Equiv.symm O.σb) (O.σa s)))) +
            (f ((Equiv.symm O.σa) ((Equiv.symm O.σb) s)) -
              f ((Equiv.symm O.σa) ((Equiv.symm O.σb) (O.σa s)))) -
            (f ((Equiv.symm O.σa) ((Equiv.symm O.σb) (O.σb s))) - f (O.cornerPerm s)) =
          f (O.cornerPerm s) - f s := by ring
        _ = O.boundary1 K x₀ s := hf s
    let y : O.Chain1 K := x₀ - Φ₁.symm (primalBoundary2 O K z)
    have hy : y ∈ O.Cycle1 K := by
      rw [O.mem_cycle1_iff, map_sub, hbd_z, sub_self]
    have hp_decomp : p = Φ₁ y + primalBoundary2 O K z := by
      simp [y, x₀]
    rw [hp_decomp, map_add, hpair_Φ₁ y, hpair_d2Pr z, add_zero]
    exact hα (O.homologyMk K ⟨y, hy⟩)
  obtain ⟨ψ, hψ⟩ := exists_linear_comp_of_ker_le (primalBoundary1 O K) pair1 hker_le
  let w : O.Chain2 K := ∑ v : O.Vertices, Finsupp.single v (-ψ (Finsupp.single v 1))
  have hw_app : ∀ v : O.Vertices, w v = -ψ (Finsupp.single v 1) := fun v ↦ by
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨w, ?_⟩
  ext ⟨t, i⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have h1 := LinearMap.congr_fun hψ (Finsupp.single (t, 1) 1)
    simp only [LinearMap.comp_apply, primalBoundary1, Finsupp.linearCombination_single,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, map_sub, pair1, one_ne_zero,
      ↓reduceIte] at h1
    rw [O.boundary2_apply_zero K w t, hw_app, hw_app, ← h1]
    ring
  · have h0 := LinearMap.congr_fun hψ (Finsupp.single (t, 0) 1)
    simp only [LinearMap.comp_apply, primalBoundary1, Finsupp.linearCombination_single,
      Matrix.cons_val_zero, one_smul, map_sub, pair1, ↓reduceIte] at h0
    rw [O.boundary2_apply_one K w t, hw_app, hw_app]
    calc
      -ψ (Finsupp.single (O.vertexMk t) 1) - -ψ (Finsupp.single (O.vertexMk (O.σa⁻¹ t)) 1) =
        -(ψ (Finsupp.single (O.vertexMk t) 1) - ψ (Finsupp.single (O.vertexMk (O.σa⁻¹ t)) 1)) := by
          ring
      _ = x (t, 1) := by rw [h0, neg_neg]

/-- Cellular Poincaré duality (right separation): for any finite origami $O$ over any field $K$,
`O.intersectionForm K` is right-separating (`LinearMap.SeparatingRight`). -/
theorem separatingRight_intersectionForm {Sq : Type*} [Finite Sq] (O : Origami Sq) (K : Type*)
    [Field K] :
    (O.intersectionForm K).SeparatingRight := by
  intro β hβ
  refine O.separatingLeft_intersectionForm K β fun α ↦ ?_
  rw [O.intersectionForm_swap, hβ α, neg_zero]

/-- Cellular Poincaré duality (full nondegeneracy): for any finite origami $O$ over any field $K$,
`O.intersectionForm K` is nondegenerate (`LinearMap.BilinForm.Nondegenerate`). -/
theorem nondegenerate_intersectionForm {Sq : Type*} [Finite Sq] (O : Origami Sq) (K : Type*)
    [Field K] :
    (O.intersectionForm K).Nondegenerate :=
  ⟨O.separatingLeft_intersectionForm K, O.separatingRight_intersectionForm K⟩

end CellularPoincareDuality

end Origami

end Dynamics
