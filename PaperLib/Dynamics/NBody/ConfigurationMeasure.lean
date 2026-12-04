module

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Moment of Inertia, Unit Mass Sphere, and Scale-Invariant Configuration Measure

Variational theory of Newtonian central configurations via the moment of inertia
$I(q) = \frac{1}{2} \|q\|_M^2$, the unit mass sphere $S$, and the scale-invariant configuration
measure $I(q) U(q)^2$, building on `PaperLib.Dynamics.NBody.Basic`.

## Main declarations

- `Dynamics.momentOfInertia`, `Dynamics.momentOfInertia_eq_pairwise_of_barycenter_eq_zero`:
  moment of inertia $I(q) = \frac{1}{2}\sum_k m_k \|q_k\|^2$, symmetries, and Lagrange's pairwise
  distance identity for centered configurations.
- `Dynamics.unitMassSphere`, `Dynamics.configMeasure`: unit mass sphere $S$ and scale-invariant
  configuration measure $I(q) U(q)^2$.
- `Dynamics.hasFDerivAt_momentOfInertia`, `Dynamics.hasFDerivAt_configMeasure`,
  `Dynamics.fderiv_configMeasure_eq_zero_iff_isCentralConfig`: Fréchet derivatives of $I$ and
  $I U^2$ and equivalence between centered critical points of $I U^2$ and central configurations.
- `Dynamics.exists_isMinOn_newtonianPotential_unitMassSphere`: existence of a global minimizer of
  $U$ on the unit mass sphere $S$ (and of $I U^2$ on all centered collision-free configurations)
  on any finite-dimensional nontrivial real inner-product space, together with centrality of every
  global minimizer.
- `Dynamics.isMinOn_unitMassSphere_pair`, `Dynamics.exists_unitMassSphere_not_isCentralConfig`:
  two-body minimizer and existence of non-central configurations on the unit mass sphere.
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Moment of inertia and Lagrange's pairwise identity -/

section MomentOfInertia

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moment of inertia $I_m(q) = \frac{1}{2} \sum_{k=0}^{N-1} m_k \|q_k\|^2$ of an $N$-body
configuration $q : \mathrm{Fin}\, N \to E$. -/
noncomputable def momentOfInertia (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  (1 / 2) * massNormSq m q

/-- Definitional unfolding of `Dynamics.momentOfInertia`. -/
lemma momentOfInertia_def (m : Fin N → ℝ) (q : Fin N → E) :
    momentOfInertia m q = (1 / 2) * massNormSq m q := by rfl

/-- Explicit summation expansion of `Dynamics.momentOfInertia`. -/
lemma momentOfInertia_eq_sum (m : Fin N → ℝ) (q : Fin N → E) :
    momentOfInertia m q = (1 / 2) * ∑ k, m k * ‖q k‖ ^ 2 := by
  rw [momentOfInertia_def, massNormSq_eq_sum]

@[simp, grind =]
lemma momentOfInertia_zero (m : Fin N → ℝ) : momentOfInertia m (0 : Fin N → E) = 0 := by
  simp [momentOfInertia_def]

@[simp, grind =]
lemma momentOfInertia_zero_mass (q : Fin N → E) : momentOfInertia 0 q = 0 := by
  simp [momentOfInertia_def]

@[simp, grind =]
lemma momentOfInertia_neg (m : Fin N → ℝ) (q : Fin N → E) :
    momentOfInertia m (-q) = momentOfInertia m q := by
  simp [momentOfInertia_def]

@[simp, grind =]
lemma momentOfInertia_smul (m : Fin N → ℝ) (c : ℝ) (q : Fin N → E) :
    momentOfInertia m (c • q) = c ^ 2 * momentOfInertia m q := by
  rw [momentOfInertia_def, momentOfInertia_def, massNormSq_smul]
  ring

@[simp, grind =]
lemma momentOfInertia_smul_mass (c : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    momentOfInertia (c • m) q = c * momentOfInertia m q := by
  rw [momentOfInertia_eq_sum, momentOfInertia_eq_sum]
  have hsum : (∑ k, (c • m) k * ‖q k‖ ^ 2) = c * ∑ k, m k * ‖q k‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]
  ring

@[simp, grind =]
lemma momentOfInertia_comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    momentOfInertia m (ι ∘ q) = momentOfInertia m q := by
  simp [momentOfInertia_def]

@[simp, grind =]
lemma momentOfInertia_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → E) :
    momentOfInertia (m ∘ σ) (q ∘ σ) = momentOfInertia m q := by
  simp only [momentOfInertia_eq_sum, Function.comp_apply]
  congr 1
  simpa using Equiv.sum_comp σ fun k ↦ m k * ‖q k‖ ^ 2

lemma momentOfInertia_nonneg {m : Fin N → ℝ} (hm : ∀ k, 0 ≤ m k) (q : Fin N → E) :
    0 ≤ momentOfInertia m q := by
  rw [momentOfInertia_def]
  exact mul_nonneg (by positivity) (massNormSq_nonneg hm q)

/-- Strict positivity of the moment of inertia for any centered collision-free configuration of
$N \ge 2$ positive masses. -/
theorem momentOfInertia_pos_of_barycenter_eq_zero {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q : Fin N → E} (hq : IsCollisionFree q) (hb : barycenter m q = 0) :
    0 < momentOfInertia m q := by
  rw [momentOfInertia_def]
  have hpos := massNormSq_recenter_pos hm hN hq
  simp only [hb, sub_zero] at hpos
  exact mul_pos (by positivity) hpos

private lemma sum_filter_lt_add_gt {α : Type*} [LinearOrder α] [Fintype α] {β : Type*}
    [AddCommMonoid β] (f : α → α → β) (hdiag : ∀ a, f a a = 0) (hsym : ∀ a b, f b a = f a b) :
    (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), f p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), f p.1 p.2) =
      ∑ a : α, ∑ b : α, f a b := by
  have hswap : (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), f p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.2 < p.1), f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩) (fun p _ ↦ (hsym p.1 p.2).symm)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  nth_rw 2 [hswap]
  have hdisj : Disjoint (Finset.univ.filter (fun p : α × α ↦ p.1 < p.2))
      (Finset.univ.filter (fun p : α × α ↦ p.2 < p.1)) :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
  rw [← Finset.sum_union hdisj, ← Fintype.sum_prod_type fun p : α × α ↦ f p.1 p.2]
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  push Not at hp
  have hp_eq : p.1 = p.2 := le_antisymm hp.2 hp.1
  rw [hp_eq, hdiag]

/-- **Lagrange's moment-of-inertia identity**: for any configuration $q$ with vanishing barycenter
and nonzero total mass $M = \sum_k m_k$,
$I_m(q) = \frac{1}{2 M} \sum_{i < j} m_i m_j \|q_i - q_j\|^2$. -/
theorem momentOfInertia_eq_pairwise_of_barycenter_eq_zero {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {q : Fin N → E} (hb : barycenter m q = 0) :
    momentOfInertia m q =
      (2 * totalMass m)⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2 := by
  have hsum0 : ∑ k, m k • q k = 0 := (barycenter_eq_zero_iff hm).mp hb
  let f : Fin N → Fin N → ℝ := fun a b ↦ m a * m b * ‖q a - q b‖ ^ 2
  have hdouble := sum_filter_lt_add_gt f (fun a ↦ by simp [f])
    (fun a b ↦ by dsimp [f]; rw [norm_sub_rev]; ring)
  have hexpand : (∑ a : Fin N, ∑ b : Fin N, f a b) = 2 * totalMass m * massNormSq m q := by
    have term_eq : ∀ a b : Fin N,
        f a b = m a * m b * (‖q a‖ ^ 2 + ‖q b‖ ^ 2 - 2 * ⟪q a, q b⟫_ℝ) := fun a b ↦ by
      dsimp [f]; rw [norm_sub_sq_real]; ring
    simp_rw [term_eq]
    have h1 : (∑ a : Fin N, ∑ b : Fin N,
        m a * m b * (‖q a‖ ^ 2 + ‖q b‖ ^ 2 - 2 * ⟪q a, q b⟫_ℝ)) =
        (∑ a : Fin N, ∑ b : Fin N, m b * (m a * ‖q a‖ ^ 2)) +
        (∑ a : Fin N, ∑ b : Fin N, m a * (m b * ‖q b‖ ^ 2)) -
        2 * ∑ a : Fin N, ∑ b : Fin N, m a * m b * ⟪q a, q b⟫_ℝ := by
      have inner_split : ∀ a : Fin N,
          (∑ b : Fin N, m a * m b * (‖q a‖ ^ 2 + ‖q b‖ ^ 2 - 2 * ⟪q a, q b⟫_ℝ)) =
          (∑ b : Fin N, m b * (m a * ‖q a‖ ^ 2)) +
          (∑ b : Fin N, m a * (m b * ‖q b‖ ^ 2)) -
          2 * ∑ b : Fin N, m a * m b * ⟪q a, q b⟫_ℝ := fun a ↦ by
        simp_rw [show ∀ b : Fin N, m a * m b * (‖q a‖ ^ 2 + ‖q b‖ ^ 2 - 2 * ⟪q a, q b⟫_ℝ) =
          (m b * (m a * ‖q a‖ ^ 2) + m a * (m b * ‖q b‖ ^ 2)) - 2 * (m a * m b * ⟪q a, q b⟫_ℝ)
          by intro _; ring]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      simp_rw [inner_split]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have h_inner_zero : (∑ a : Fin N, ∑ b : Fin N, m a * m b * ⟪q a, q b⟫_ℝ) = 0 := by
      have h_eq : (∑ a : Fin N, ∑ b : Fin N, m a * m b * ⟪q a, q b⟫_ℝ) =
          ⟪∑ a : Fin N, m a • q a, ∑ b : Fin N, m b • q b⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      rw [h_eq, hsum0, inner_zero_left]
    have hs1 : (∑ a : Fin N, ∑ b : Fin N, m b * (m a * ‖q a‖ ^ 2)) =
        totalMass m * massNormSq m q := by
      have ha : ∀ a : Fin N,
          (∑ b : Fin N, m b * (m a * ‖q a‖ ^ 2)) = totalMass m * (m a * ‖q a‖ ^ 2) :=
        fun a ↦ by rw [← Finset.sum_mul, ← totalMass_def]
      simp_rw [ha, ← Finset.mul_sum, ← massNormSq_eq_sum]
    have hs2 : (∑ a : Fin N, ∑ b : Fin N, m a * (m b * ‖q b‖ ^ 2)) =
        totalMass m * massNormSq m q := by
      have ha : ∀ a : Fin N,
          (∑ b : Fin N, m a * (m b * ‖q b‖ ^ 2)) = m a * massNormSq m q :=
        fun a ↦ by rw [← Finset.mul_sum, ← massNormSq_eq_sum]
      simp_rw [ha, ← Finset.sum_mul, ← totalMass_def]
    rw [h1, hs1, hs2, h_inner_zero]
    ring
  rw [momentOfInertia_def]
  have h2m : 2 * totalMass m ≠ 0 := mul_ne_zero two_ne_zero hm
  field_simp [h2m]
  linarith [hdouble, hexpand]

end MomentOfInertia

/-! ### Unit mass sphere and scale-invariant configuration measure -/

section ConfigMeasure

/-- Unit mass sphere $S_m(E) = \{q \in X : c(m, q) = 0 \text{ and } I_m(q) = 1\}$. -/
def unitMassSphere {N : ℕ} (m : Fin N → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Set (Fin N → E) :=
  {q | IsCollisionFree q ∧ barycenter m q = 0 ∧ momentOfInertia m q = 1}

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership characterization for `Dynamics.unitMassSphere`. -/
@[simp, grind =]
lemma mem_unitMassSphere_iff {m : Fin N → ℝ} {q : Fin N → E} :
    q ∈ unitMassSphere m E ↔
      IsCollisionFree q ∧ barycenter m q = 0 ∧ momentOfInertia m q = 1 := by rfl

/-- Scale-invariant configuration measure $I_m(q) U_m(q)^2$. -/
noncomputable def configMeasure (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  momentOfInertia m q * newtonianPotential m q ^ 2

/-- Definitional unfolding of `Dynamics.configMeasure`. -/
lemma configMeasure_def (m : Fin N → ℝ) (q : Fin N → E) :
    configMeasure m q = momentOfInertia m q * newtonianPotential m q ^ 2 := by rfl

@[simp, grind =]
lemma configMeasure_neg (m : Fin N → ℝ) (q : Fin N → E) :
    configMeasure m (-q) = configMeasure m q := by
  simp [configMeasure_def, newtonianPotential_neg]

/-- Zero-degree homogeneity (scale invariance) of `Dynamics.configMeasure` under positive
dilations. -/
theorem configMeasure_smul {r : ℝ} (hr : 0 < r) (m : Fin N → ℝ) (q : Fin N → E) :
    configMeasure m (r • q) = configMeasure m q := by
  rw [configMeasure_def, configMeasure_def, momentOfInertia_smul, newtonianPotential_smul hr]
  field_simp [hr.ne']

@[simp, grind =]
lemma configMeasure_smul_mass (c : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    configMeasure (c • m) q = c ^ 5 * configMeasure m q := by
  rw [configMeasure_def, configMeasure_def, momentOfInertia_smul_mass,
    newtonianPotential_smul_mass]
  ring

@[simp, grind =]
lemma configMeasure_comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    configMeasure m (ι ∘ q) = configMeasure m q := by
  simp [configMeasure_def]

omit [InnerProductSpace ℝ E] in
private lemma newtonianPotential_comp_perm (σ : Fin N ≃ Fin N) (m : Fin N → ℝ)
    (q : Fin N → E) :
    newtonianPotential (m ∘ σ) (q ∘ σ) = newtonianPotential m q := by
  let g : Fin N → Fin N → ℝ := fun a b ↦
    if a = b then 0 else m a * m b / ‖q a - q b‖
  have h2 : ∀ (m' : Fin N → ℝ) (q' : Fin N → E),
      2 * newtonianPotential m' q' =
        ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else m' a * m' b / ‖q' a - q' b‖ := by
    intro m' q'
    let f' : Fin N → Fin N → ℝ := fun a b ↦
      if a = b then 0 else m' a * m' b / ‖q' a - q' b‖
    have hlt : newtonianPotential m' q' =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f' p.1 p.2 := by
      rw [newtonianPotential_def]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [f', hp.ne]
    have hd := sum_filter_lt_add_gt f' (fun a ↦ by simp [f'])
      (fun a b ↦ by
        dsimp [f']
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rw [norm_sub_rev]; ring)
    linarith [hlt, hd]
  have hperm : (∑ a : Fin N, ∑ b : Fin N, g (σ a) (σ b)) =
      ∑ a : Fin N, ∑ b : Fin N, g a b := by
    calc (∑ a : Fin N, ∑ b : Fin N, g (σ a) (σ b))
        = ∑ a : Fin N, ∑ b : Fin N, g (σ a) b :=
          Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp σ (fun b ↦ g (σ a) b)
      _ = ∑ a : Fin N, ∑ b : Fin N, g a b :=
          Equiv.sum_comp σ fun a ↦ ∑ b : Fin N, g a b
  have h_lhs := h2 (m ∘ σ) (q ∘ σ)
  have h_rhs := h2 m q
  have h_eq : (∑ a : Fin N, ∑ b : Fin N,
      if a = b then 0 else (m ∘ σ) a * (m ∘ σ) b / ‖(q ∘ σ) a - (q ∘ σ) b‖) =
      ∑ a : Fin N, ∑ b : Fin N, g (σ a) (σ b) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [g, Function.comp_apply]
    simp only [σ.injective.eq_iff]
  linarith [h_lhs, h_rhs, h_eq, hperm]

@[simp, grind =]
lemma configMeasure_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → E) :
    configMeasure (m ∘ σ) (q ∘ σ) = configMeasure m q := by
  rw [configMeasure_def, configMeasure_def, momentOfInertia_comp_equiv,
    newtonianPotential_comp_perm]

/-- Strict positivity of `Dynamics.configMeasure` on centered collision-free configurations of
$N \ge 2$ positive masses. -/
theorem configMeasure_pos_of_barycenter_eq_zero {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q : Fin N → E} (hq : IsCollisionFree q) (hb : barycenter m q = 0) :
    0 < configMeasure m q := by
  rw [configMeasure_def]
  exact mul_pos (momentOfInertia_pos_of_barycenter_eq_zero hm hN hq hb)
    (sq_pos_of_pos (newtonianPotential_pos hm hN hq))

end ConfigMeasure

/-! ### Fréchet derivatives and variational characterization -/

section VariationalCharacterization

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `Dynamics.momentOfInertia`: $d I_m(q)(\delta q) = \langle q, \delta q
\rangle_M$. -/
theorem hasFDerivAt_momentOfInertia (m : Fin N → ℝ) (q : Fin N → E) :
    HasFDerivAt (momentOfInertia m) (massInnerSL m q) q := by
  have hterm : ∀ k : Fin N, HasFDerivAt (fun x : Fin N → E ↦ (1 / 2 * m k) * ‖x k‖ ^ 2)
      (m k • (innerSL ℝ (q k)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) k)) q := by
    intro k
    have hproj : HasFDerivAt (fun x : Fin N → E ↦ x k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) k) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) k).hasFDerivAt
    have hnorm : HasFDerivAt (fun v : E ↦ ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ (q k)) (q k) := by
      refine (((hasFDerivAt_id (q k)).inner ℝ (hasFDerivAt_id (q k))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ (real_inner_self_eq_norm_sq v).symm)).congr_fderiv ?_
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_comm u (q k)]
      ring
    refine ((hnorm.comp q hproj).const_mul (1 / 2 * m k)).congr_fderiv ?_
    ext δq
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k
  refine (hsum.congr_of_eventuallyEq ?_).congr_fderiv (massInnerSL_def m q).symm
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change momentOfInertia m x = (∑ k ∈ Finset.univ, fun y : Fin N → E ↦ (1 / 2 * m k) * ‖y k‖ ^ 2) x
  rw [Finset.sum_apply, momentOfInertia_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Fréchet derivative of `Dynamics.configMeasure` at any collision-free configuration $q$. -/
theorem hasFDerivAt_configMeasure (m : Fin N → ℝ) {q : Fin N → E} (hq : IsCollisionFree q) :
    HasFDerivAt (configMeasure m)
      (newtonianPotential m q ^ 2 • massInnerSL m q +
        (2 * momentOfInertia m q * newtonianPotential m q) • massInnerSL m (newtonianGrad m q))
      q := by
  have hI := hasFDerivAt_momentOfInertia m q
  have hU := hasFDerivAt_newtonianPotential m hq
  have hU2 : HasFDerivAt (fun x ↦ newtonianPotential m x ^ 2)
      ((2 * newtonianPotential m q) • massInnerSL m (newtonianGrad m q)) q := by
    refine ((hU.mul hU).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
      ?_
    · change newtonianPotential m x ^ 2 = newtonianPotential m x * newtonianPotential m x
      exact sq (newtonianPotential m x)
    · ext δq
      simp only [add_apply, smul_apply, massInnerSL_apply, smul_eq_mul]
      ring
  refine ((hI.mul hU2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
    ?_
  · change configMeasure m x = momentOfInertia m x * newtonianPotential m x ^ 2
    rfl
  · ext δq
    simp only [add_apply, smul_apply, massInnerSL_apply, smul_eq_mul]
    ring

private lemma eq_zero_of_massInner_eq_zero {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {v : Fin N → E} (h : ∀ δq : Fin N → E, massInner m v δq = 0) : v = 0 := by
  have hself : massNormSq m v = 0 := by rw [massNormSq_def]; exact h v
  exact (massNormSq_eq_zero_iff hm).mp hself

/-- **Variational characterization of central configurations via $I U^2$**: for $N \ge 2$ positive
masses and any collision-free configuration $q$ with vanishing barycenter, $q$ is a critical point
of `Dynamics.configMeasure` ($d(I_m U_m^2)(q) = 0$) if and only if $q$ is a central configuration
(with explicit multiplier $\lambda = U_m(q) / (2 I_m(q))$). -/
theorem fderiv_configMeasure_eq_zero_iff_isCentralConfig {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q : Fin N → E} (hq : IsCollisionFree q) (hb : barycenter m q = 0) :
    fderiv ℝ (configMeasure m) q = 0 ↔ IsCentralConfig m q := by
  rw [(hasFDerivAt_configMeasure m hq).fderiv, isCentralConfig_iff]
  have hI : 0 < momentOfInertia m q := momentOfInertia_pos_of_barycenter_eq_zero hm hN hq hb
  have hU : 0 < newtonianPotential m q := newtonianPotential_pos hm hN hq
  constructor
  · intro hf
    refine ⟨newtonianPotential m q / (2 * momentOfInertia m q),
      isCentralConfigWith_iff.mpr ⟨hq, ?_⟩⟩
    have hvec : ∀ δq : Fin N → E,
        massInner m ((2 * momentOfInertia m q * newtonianPotential m q) • newtonianGrad m q +
          newtonianPotential m q ^ 2 • q) δq = 0 := by
      intro δq
      have happ := ContinuousLinearMap.ext_iff.mp hf δq
      simp only [add_apply, smul_apply, zero_apply, massInnerSL_apply, smul_eq_mul] at happ
      rw [massInner_add_left, massInner_smul_left, massInner_smul_left]
      linarith
    have hzero := eq_zero_of_massInner_eq_zero hm hvec
    intro k
    have hk := congr_fun hzero k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hb, sub_zero] at hk ⊢
    have hc : 2 * momentOfInertia m q * newtonianPotential m q ≠ 0 := by positivity
    have hscale : (2 * momentOfInertia m q * newtonianPotential m q)⁻¹ •
        ((2 * momentOfInertia m q * newtonianPotential m q) • newtonianGrad m q k +
          newtonianPotential m q ^ 2 • q k) = 0 := by
      rw [hk, smul_zero]
    rw [smul_add, inv_smul_smul₀ hc, smul_smul] at hscale
    convert hscale using 2
    field_simp [hI.ne', hU.ne']
  · rintro ⟨lam, hcc⟩
    have hlam : lam = newtonianPotential m q / (2 * momentOfInertia m q) := by
      rw [hcc.lam_eq_div_massNormSq hm hN, momentOfInertia_def]
      simp only [hb, sub_zero]
      ring
    ext δq
    simp only [add_apply, smul_apply, zero_apply, massInnerSL_apply, smul_eq_mul]
    have hgrad : newtonianGrad m q = -(lam • q) :=
      funext fun k ↦ by simpa [hb] using hcc.newtonianGrad_eq k
    rw [hgrad, massInner_neg_left, massInner_smul_left, hlam]
    field_simp [hI.ne']
    ring

end VariationalCharacterization

/-! ### Global minimum of the Newtonian potential on the unit mass sphere -/

section GlobalMinUnitMassSphere

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every global minimizer of `Dynamics.newtonianPotential` on `Dynamics.unitMassSphere` minimizes
`Dynamics.configMeasure` over all centered collision-free configurations and is a central
configuration. -/
theorem isCentralConfig_of_isMinOn_unitMassSphere {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q₀ : Fin N → E} (hq₀ : q₀ ∈ unitMassSphere m E)
    (hmin : IsMinOn (newtonianPotential m) (unitMassSphere m E) q₀) :
    IsCentralConfig m q₀ ∧
      IsMinOn (configMeasure m) {q | IsCollisionFree q ∧ barycenter m q = 0} q₀ := by
  rcases hq₀ with ⟨hcf₀, hb₀, hI₀⟩
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  have hmin_cm : IsMinOn (configMeasure m) {q | IsCollisionFree q ∧ barycenter m q = 0} q₀ := by
    intro q ⟨hcf, hb⟩
    have hIq : 0 < momentOfInertia m q := momentOfInertia_pos_of_barycenter_eq_zero hm hN hcf hb
    set r := Real.sqrt (momentOfInertia m q)
    have hr : 0 < r := Real.sqrt_pos.mpr hIq
    have hmem : r⁻¹ • q ∈ unitMassSphere m E := by
      refine ⟨hcf.smul (inv_ne_zero hr.ne'), by simp [hb], ?_⟩
      rw [momentOfInertia_smul, inv_pow, Real.sq_sqrt hIq.le, inv_mul_cancel₀ hIq.ne']
    have hle : newtonianPotential m q₀ ≤ newtonianPotential m (r⁻¹ • q) := hmin hmem
    have hU₀_nn : 0 ≤ newtonianPotential m q₀ :=
      newtonianPotential_nonneg (fun k ↦ (hm k).le) q₀
    have hsq : newtonianPotential m q₀ ^ 2 ≤ newtonianPotential m (r⁻¹ • q) ^ 2 :=
      pow_le_pow_left₀ hU₀_nn hle 2
    have hcm_eq : configMeasure m (r⁻¹ • q) = configMeasure m q :=
      configMeasure_smul (inv_pos.mpr hr) m q
    change configMeasure m q₀ ≤ configMeasure m q
    rw [← hcm_eq, configMeasure_def, configMeasure_def, hI₀, hmem.2.2, one_mul, one_mul]
    exact hsq
  refine ⟨?_, hmin_cm⟩
  rw [← fderiv_configMeasure_eq_zero_iff_isCentralConfig hm hN hcf₀ hb₀]
  have hopen_cf : IsOpen {q : Fin N → E | IsCollisionFree q} := by
    have heq : {q : Fin N → E | IsCollisionFree q} =
        ⋂ (a : Fin N) (b : Fin N) (_ : a ≠ b), {q : Fin N → E | q a ≠ q b} := by
      ext q; simp [isCollisionFree_iff]
    rw [heq]
    refine isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
    exact isOpen_ne_fun (continuous_apply a) (continuous_apply b)
  ext δq
  set w : Fin N → E := fun k ↦ δq k - barycenter m δq
  have hw_bary : barycenter m w = 0 := barycenter_sub_barycenter hM δq
  have hconst_zero : fderiv ℝ (configMeasure m) q₀ (fun _ ↦ barycenter m δq) = 0 := by
    rw [(hasFDerivAt_configMeasure m hcf₀).fderiv]
    simp only [add_apply, smul_apply, massInnerSL_apply, smul_eq_mul]
    have h1 : massInner m q₀ (fun _ ↦ barycenter m δq) = 0 := by
      rw [massInner_def]
      have hs : (∑ k, m k * ⟪q₀ k, barycenter m δq⟫_ℝ) =
          ⟪∑ k, m k • q₀ k, barycenter m δq⟫_ℝ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
      rw [hs, (barycenter_eq_zero_iff hM).mp hb₀, inner_zero_left]
    have h2 : massInner m (newtonianGrad m q₀) (fun _ ↦ barycenter m δq) = 0 := by
      rw [massInner_def]
      have hs : (∑ k, m k * ⟪newtonianGrad m q₀ k, barycenter m δq⟫_ℝ) =
          ⟪∑ k, m k • newtonianGrad m q₀ k, barycenter m δq⟫_ℝ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
      rw [hs, sum_smul_newtonianGrad, inner_zero_left]
    rw [h1, h2]; ring
  have hw_zero : fderiv ℝ (configMeasure m) q₀ w = 0 := by
    let γ : ℝ → Fin N → E := fun t ↦ q₀ + t • w
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hlmin : IsLocalMin (fun t : ℝ ↦ configMeasure m (γ t)) 0 := by
      rw [IsLocalMin, IsMinFilter]
      have hmem0 : (0 : ℝ) ∈ γ ⁻¹' {q | IsCollisionFree q} := by
        change IsCollisionFree (q₀ + (0 : ℝ) • w); simpa using hcf₀
      filter_upwards [(hopen_cf.preimage hγ_cont).mem_nhds hmem0] with t ht
      have h0 : configMeasure m (γ 0) = configMeasure m q₀ := by simp [γ]
      rw [h0]
      refine hmin_cm ⟨ht, ?_⟩
      change barycenter m (q₀ + t • w) = 0
      rw [barycenter_add, hb₀, barycenter_smul, hw_bary, smul_zero, add_zero]
    have hderiv : HasDerivAt (fun t : ℝ ↦ configMeasure m (γ t))
        (fderiv ℝ (configMeasure m) q₀ w) 0 := by
      have hγ' : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight w) (0 : ℝ) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const w).const_add q₀
      have hf₀ := hasFDerivAt_configMeasure m hcf₀
      have hγ₀ : γ 0 = q₀ := by simp [γ]
      have hf : HasFDerivAt (configMeasure m) (fderiv ℝ (configMeasure m) q₀) (γ 0) := by
        rw [hγ₀, hf₀.fderiv]; exact hf₀
      exact (hf.comp (0 : ℝ) hγ').hasDerivAt.congr_deriv (by simp)
    exact hlmin.hasDerivAt_eq_zero hderiv
  have hdecomp : δq = w + fun _ ↦ barycenter m δq :=
    funext fun k ↦ (sub_add_cancel (δq k) (barycenter m δq)).symm
  rw [hdecomp, map_add, hw_zero, hconst_zero, add_zero, zero_apply]

/-- **Existence of a global potential minimizer on the unit mass sphere**: on any
finite-dimensional nontrivial real inner-product space $E$, for $N \ge 2$ positive masses, the
Newtonian potential $U_m$ attains its global minimum on $S_m(E)$ at a central configuration $q_0$
that also globally minimizes $I_m U_m^2$ over all centered collision-free configurations. -/
theorem exists_isMinOn_newtonianPotential_unitMassSphere [FiniteDimensional ℝ E] [Nontrivial E]
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N) :
    ∃ q₀ ∈ unitMassSphere m E,
      IsMinOn (newtonianPotential m) (unitMassSphere m E) q₀ ∧
      IsCentralConfig m q₀ ∧
      IsMinOn (configMeasure m) {q | IsCollisionFree q ∧ barycenter m q = 0} q₀ := by
  obtain ⟨s₁, hs₁⟩ := exists_isCentralConfiguration (E := E) hN hm
  let q₁ : Fin N → E := Real.sqrt 2 • s₁
  have hq₁_mem : q₁ ∈ unitMassSphere m E := by
    refine ⟨hs₁.isCollisionFree.smul (Real.sqrt_ne_zero'.mpr zero_lt_two), ?_, ?_⟩
    · simp [q₁, hs₁.barycenter_eq_zero hm hN]
    · rw [momentOfInertia_def, massNormSq_smul, Real.sq_sqrt zero_le_two,
        massNormSq_eq_one_of_massNorm_eq_one hs₁.massNorm_eq_one]
      ring
  set B : ℝ := newtonianPotential m q₁
  have hB_pos : 0 < B := newtonianPotential_pos hm hN hq₁_mem.1
  let K : Set (Fin N → E) :=
    {q | barycenter m q = 0 ∧ momentOfInertia m q = 1 ∧
      ∀ a b : Fin N, a < b → m a * m b / (B + 1) ≤ ‖q a - q b‖}
  have hK_sub : K ⊆ unitMassSphere m E := by
    rintro q ⟨hb, hI, hsep⟩
    refine ⟨isCollisionFree_iff.mpr fun a b hab ↦ ?_, hb, hI⟩
    have hpos : ∀ i j : Fin N, i < j → 0 < ‖q i - q j‖ := fun i j hij ↦
      lt_of_lt_of_le (div_pos (mul_pos (hm i) (hm j)) (by linarith)) (hsep i j hij)
    intro heq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (hpos a b hlt).ne' (by simp [heq])
    · exact (hpos b a hgt).ne' (by simp [heq])
  have hq₁_K : q₁ ∈ K := by
    refine ⟨hq₁_mem.2.1, hq₁_mem.2.2, fun a b hab ↦ ?_⟩
    have hd_pos : 0 < ‖q₁ a - q₁ b‖ := hq₁_mem.1.norm_sub_pos hab.ne
    have hterm_le : m a * m b / ‖q₁ a - q₁ b‖ ≤ B := by
      dsimp [B]; rw [newtonianPotential_def]
      exact Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ m p.1 * m p.2 / ‖q₁ p.1 - q₁ p.2‖)
        (fun p _ ↦ div_nonneg (mul_nonneg (hm p.1).le (hm p.2).le) (norm_nonneg _))
        (show (a, b) ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) by simp [hab])
    have hlt : m a * m b / ‖q₁ a - q₁ b‖ < B + 1 := by linarith
    rw [div_le_iff₀ (by linarith : 0 < B + 1)]
    have := (div_lt_iff₀ hd_pos).mp hlt
    linarith
  have hK_closed : IsClosed K := by
    have hcont_bary : Continuous (barycenter m : (Fin N → E) → E) := by
      rw [show (barycenter m : (Fin N → E) → E) =
          fun q ↦ (totalMass m)⁻¹ • ∑ j, m j • q j from funext (barycenter_def m)]
      refine continuous_const.smul (continuous_iff_continuousAt.mpr fun q ↦ ?_)
      have hterm : ∀ j : Fin N, HasFDerivAt (fun x : Fin N → E ↦ m j • x j)
          (m j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) j) q := fun j ↦ by
        let L := m j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) j
        exact L.hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            simp only [L, smul_apply, ContinuousLinearMap.proj_apply])
      have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).continuousAt
      change (∑ j : Fin N, m j • x j) =
        (∑ j ∈ Finset.univ, fun y : Fin N → E ↦ m j • y j) x
      rw [Finset.sum_apply]
    have hcont_I : Continuous (momentOfInertia m : (Fin N → E) → ℝ) :=
      continuous_iff_continuousAt.mpr fun q ↦ (hasFDerivAt_momentOfInertia m q).continuousAt
    have hK_eq : K = {q | barycenter m q = 0} ∩ {q | momentOfInertia m q = 1} ∩
        ⋂ (a : Fin N) (b : Fin N) (_ : a < b),
          {q | m a * m b / (B + 1) ≤ ‖q a - q b‖} := by
      ext q; simp [K, and_assoc]
    rw [hK_eq]
    refine ((isClosed_eq hcont_bary continuous_const).inter
      (isClosed_eq hcont_I continuous_const)).inter ?_
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (((continuous_apply a).sub (continuous_apply b)).norm)
  have hK_comp : IsCompact K := by
    let R : ℝ := ∑ i : Fin N, Real.sqrt (2 / m i)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin N → E) R) hK_closed ?_
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _)]
    intro i
    have hle : (1 / 2) * (m i * ‖q i‖ ^ 2) ≤ momentOfInertia m q := by
      rw [momentOfInertia_eq_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k : Fin N ↦ m k * ‖q k‖ ^ 2)
          (fun j _ ↦ mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i))
        (by positivity)
    rw [hq.2.1] at hle
    have hsq : ‖q i‖ ^ 2 ≤ 2 / m i := by rw [le_div_iff₀ (hm i)]; linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans
      (Finset.single_le_sum (f := fun k : Fin N ↦ Real.sqrt (2 / m k))
        (fun j _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ i))
  have hU_cont : ContinuousOn (newtonianPotential m) K :=
    fun q hq ↦ (hasFDerivAt_newtonianPotential m (hK_sub hq).1).continuousAt.continuousWithinAt
  obtain ⟨q₀, hq₀_K, hmin_K⟩ := hK_comp.exists_isMinOn ⟨q₁, hq₁_K⟩ hU_cont
  have hmin_S : IsMinOn (newtonianPotential m) (unitMassSphere m E) q₀ := by
    intro q hq
    by_cases hqK : q ∈ K
    · exact hmin_K hqK
    · have hle₁ : newtonianPotential m q₀ ≤ B := hmin_K hq₁_K
      have hnot : ¬ ∀ a b : Fin N, a < b → m a * m b / (B + 1) ≤ ‖q a - q b‖ :=
        fun hsep ↦ hqK ⟨hq.2.1, hq.2.2, hsep⟩
      push Not at hnot
      obtain ⟨a, b, hab, hlt⟩ := hnot
      have hd_pos : 0 < ‖q a - q b‖ := hq.1.norm_sub_pos hab.ne
      have hgt : B + 1 < m a * m b / ‖q a - q b‖ := by
        have := (lt_div_iff₀ (by linarith : 0 < B + 1)).mp hlt
        rw [lt_div_iff₀ hd_pos]
        linarith
      have hterm_le : m a * m b / ‖q a - q b‖ ≤ newtonianPotential m q := by
        rw [newtonianPotential_def]
        exact Finset.single_le_sum
          (f := fun p : Fin N × Fin N ↦ m p.1 * m p.2 / ‖q p.1 - q p.2‖)
          (fun p _ ↦ div_nonneg (mul_nonneg (hm p.1).le (hm p.2).le) (norm_nonneg _))
          (show (a, b) ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) by simp [hab])
      change newtonianPotential m q₀ ≤ newtonianPotential m q
      linarith
  have hcc := isCentralConfig_of_isMinOn_unitMassSphere hm hN (hK_sub hq₀_K) hmin_S
  exact ⟨q₀, hK_sub hq₀_K, hmin_S, hcc.1, hcc.2⟩

/-! ### Two-body minimizer and non-central configurations -/

/-- For any unit vector $v \in E$, $![-v, v]$ belongs to the unit mass sphere for equal unit
masses and minimizes `Dynamics.newtonianPotential` on `Dynamics.unitMassSphere`. -/
theorem isMinOn_unitMassSphere_pair {v : E} (hv : ‖v‖ = 1) :
    ![-v, v] ∈ unitMassSphere (fun _ : Fin 2 ↦ (1 : ℝ)) E ∧
      IsMinOn (newtonianPotential (fun _ : Fin 2 ↦ (1 : ℝ)))
        (unitMassSphere (fun _ : Fin 2 ↦ (1 : ℝ)) E) ![-v, v] := by
  set m : Fin 2 → ℝ := fun _ ↦ 1
  set q₀ : Fin 2 → E := ![-v, v]
  have hcc := isCentralConfigWith_pair_neg_self hv
  have hb₀ : barycenter m q₀ = 0 := by
    rw [barycenter_def, Fin.sum_univ_two]; simp [m, q₀]
  have hI₀ : momentOfInertia m q₀ = 1 := by
    rw [momentOfInertia_eq_sum, Fin.sum_univ_two]; simp [m, q₀, hv]; norm_num
  have hmem₀ : q₀ ∈ unitMassSphere m E := ⟨hcc.isCollisionFree, hb₀, hI₀⟩
  refine ⟨hmem₀, fun q ⟨hcf, hb, hI⟩ ↦ ?_⟩
  have hM : totalMass m ≠ 0 := by rw [totalMass_def, Fin.sum_univ_two]; norm_num [m]
  have htot : totalMass m = 2 := by rw [totalMass_def, Fin.sum_univ_two]; norm_num [m]
  have hlag := momentOfInertia_eq_pairwise_of_barycenter_eq_zero hM hb
  have hlag₀ := momentOfInertia_eq_pairwise_of_barycenter_eq_zero hM hb₀
  have huniv : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  rw [hI, htot, huniv, Finset.sum_singleton] at hlag
  rw [hI₀, htot, huniv, Finset.sum_singleton] at hlag₀
  simp only [m, one_mul] at hlag hlag₀
  have hd_sq : ‖q 0 - q 1‖ ^ 2 = 4 := by linarith
  have hd₀_sq : ‖q₀ 0 - q₀ 1‖ ^ 2 = 4 := by linarith
  have hd : ‖q 0 - q 1‖ = 2 := by nlinarith [norm_nonneg (q 0 - q 1)]
  have hd₀ : ‖q₀ 0 - q₀ 1‖ = 2 := by nlinarith [norm_nonneg (q₀ 0 - q₀ 1)]
  change newtonianPotential m q₀ ≤ newtonianPotential m q
  rw [newtonianPotential_def, newtonianPotential_def, huniv, Finset.sum_singleton,
    Finset.sum_singleton, hd, hd₀]

/-- On any nontrivial real inner-product space $E$, there exists an equal-mass three-body
configuration in `Dynamics.unitMassSphere` that is **not** a central configuration (and hence
not a critical point of `Dynamics.configMeasure`). -/
theorem exists_unitMassSphere_not_isCentralConfig [Nontrivial E] :
    ∃ q ∈ unitMassSphere (fun _ : Fin 3 ↦ (1 : ℝ)) E,
      ¬ IsCentralConfig (fun _ : Fin 3 ↦ (1 : ℝ)) q := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  set m : Fin 3 → ℝ := fun _ ↦ 1
  have hm : ∀ k, 0 < m k := fun _ ↦ zero_lt_one
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  let p : Fin 3 → E := ![0, v, (4 : ℝ) • v]
  have hp_cf : IsCollisionFree p := isCollisionFree_triple_zero_one_four hv
  have hp_ncc : ¬ IsCentralConfig m p := not_isCentralConfig_triple_zero_one_four hv
  let p₀ : Fin 3 → E := fun k ↦ p k - barycenter m p
  have hp₀_cf : IsCollisionFree p₀ := by
    rw [isCollisionFree_iff]
    intro a b hab heq
    exact hp_cf.ne hab (sub_left_injective heq)
  have hp₀_bary : barycenter m p₀ = 0 := barycenter_sub_barycenter hM p
  have hI_pos : 0 < momentOfInertia m p₀ :=
    momentOfInertia_pos_of_barycenter_eq_zero hm (by decide) hp₀_cf hp₀_bary
  set r := Real.sqrt (momentOfInertia m p₀)
  have hr : 0 < r := Real.sqrt_pos.mpr hI_pos
  refine ⟨r⁻¹ • p₀, ⟨hp₀_cf.smul (inv_ne_zero hr.ne'), by simp [hp₀_bary], ?_⟩, fun hcc ↦ ?_⟩
  · rw [momentOfInertia_smul, inv_pow, Real.sq_sqrt hI_pos.le, inv_mul_cancel₀ hI_pos.ne']
  · have hp₀_cc : IsCentralConfig m p₀ := by
      have hsmul : p₀ = r • (r⁻¹ • p₀) := (smul_inv_smul₀ hr.ne' p₀).symm
      rw [hsmul]
      exact (isCentralConfig_smul_iff hr.ne').mpr hcc
    have hp_eq : p = fun k ↦ p₀ k + barycenter m p :=
      funext fun k ↦ (sub_add_cancel (p k) (barycenter m p)).symm
    rw [hp_eq] at hp_ncc
    exact hp_ncc ((isCentralConfig_add_const_iff hM (barycenter m p)).mpr hp₀_cc)

end GlobalMinUnitMassSphere

end Dynamics
