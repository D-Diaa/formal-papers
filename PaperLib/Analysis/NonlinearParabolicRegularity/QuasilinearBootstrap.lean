module

public import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearC2Beta
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier

/-!
# Higher-Order Interior Quasilinear Parabolic Bootstrap

This module establishes the shared differentiation machinery for quasilinear parabolic PDEs
(`parDeriv_quasilinear_pde_on_open`, `holderBoundOn_parDeriv_F`, `exists_uniform_parWeight_bound`)
and proves the interior all-order Schauder bootstrap (`quasilinear_interior_parDeriv_bound` and
`quasilinear_interior_iteratedFDeriv_bound`) on nested parabolic cylinders
`parCyl r_in ⊂ parCyl r_out` (`0 < r_in`, `4 * r_in < r_out`).

## Main results
* `parDeriv_quasilinear_pde_on_open`: Leibniz differentiation of a quasilinear parabolic PDE along
  any direction list `L'` on an open space-time set.
* `holderBoundOn_parDeriv_F`: uniform `HolderBoundOn β` bound on `qbPDeriv L F` from pointwise
  bounds on `qbPDeriv M F` of length `≤ L.length + 1`.
* `quasilinear_interior_parDeriv_bound`: uniform `HolderBoundOn β` bounds on `qbPDeriv L u` for all
  `qbPWeight L ≤ W_max` on `parCyl r_in`.
* `quasilinear_interior_iteratedFDeriv_bound`: uniform `‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m`
  bounds on `parCyl r_in`.
-/

open Set Metric Filter Topology Function
open scoped ContDiff NNReal

namespace TauCeti.PDE

section

variable {n : ℕ}

public section

/-! ### Shared combinatorics and `F`-regularity helpers -/

/-- Collapses per-list uniform `HolderBoundOn` estimates for all `qbPWeight L ≤ W` into a single
uniform constant `C ≥ 0` valid for all `L` of parabolic weight `≤ W`. -/
lemma exists_uniform_parWeight_bound (W : ℕ) {α : ℝ}
    {P : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → Prop}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (h : ∀ L : List (Option (Fin n)), qbPWeight L ≤ W →
      ∃ C ≥ 0, ∀ u F, P u F → HolderBoundOn α S C (qbPDeriv L u)) :
    ∃ C ≥ 0, ∀ u F, P u F →
      ∀ L : List (Option (Fin n)), qbPWeight L ≤ W → HolderBoundOn α S C (qbPDeriv L u) := by
  have hex : ∀ k : ℕ, ∀ σ : Fin k → Option (Fin n),
      ∃ C ≥ 0, qbPWeight (List.ofFn σ) ≤ W →
        ∀ u F, P u F → HolderBoundOn α S C (qbPDeriv (List.ofFn σ) u) := by
    intro k σ
    by_cases hwt : qbPWeight (List.ofFn σ) ≤ W
    · obtain ⟨C, hC, hbd⟩ := h (List.ofFn σ) hwt
      exact ⟨C, hC, fun _ ↦ hbd⟩
    · exact ⟨0, le_rfl, fun hc ↦ absurd hc hwt⟩
  choose C hC_nn hC_bd using hex
  let C_tot : ℝ := ∑ k ∈ Finset.range (W + 1), ∑ σ : Fin k → Option (Fin n), C k σ
  have hCtot_nn : 0 ≤ C_tot :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun σ _ ↦ hC_nn k σ
  refine ⟨C_tot, hCtot_nn, fun u F hP L hwt ↦ ?_⟩
  have hk_mem : L.length ∈ Finset.range (W + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((length_le_parWeight L).trans hwt))
  let σ : Fin L.length → Option (Fin n) := fun i ↦ L.get i
  have hσ_eq : List.ofFn σ = L := List.ofFn_get L
  have hle1 : C L.length σ ≤ ∑ τ : Fin L.length → Option (Fin n), C L.length τ :=
    Finset.single_le_sum (fun τ _ ↦ hC_nn L.length τ) (Finset.mem_univ σ)
  have hle2 : (∑ τ : Fin L.length → Option (Fin n), C L.length τ) ≤ C_tot :=
    Finset.single_le_sum (f := fun k ↦ ∑ τ : Fin k → Option (Fin n), C k τ)
      (fun k _ ↦ Finset.sum_nonneg fun τ _ ↦ hC_nn k τ) hk_mem
  have hbd := hC_bd L.length σ (hσ_eq.symm ▸ hwt) u F hP
  rw [hσ_eq] at hbd
  exact hbd.mono Subset.rfl (hle1.trans hle2)

/-- Pointwise bound on `‖fderiv ℝ (uncurry g) z‖` from uniform bounds on all directional
first derivatives `parDeriv1 d g z.1 z.2`. -/
lemma norm_fderiv_uncurry_le_of_parDeriv1 {M : ℝ} (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hbd : ∀ d : Option (Fin n), |parDeriv1 d g z.1 z.2| ≤ M) :
    ‖fderiv ℝ (uncurry g) z‖ ≤ (n + 1 : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs]
  have hv : v = ∑ d : Option (Fin n), dirCoeff v d • dirVec d := dirVec_sum_decomp v
  conv_lhs => rw [hv]
  rw [map_sum]
  calc |∑ d : Option (Fin n), fderiv ℝ (uncurry g) z (dirCoeff v d • dirVec d)|
      ≤ ∑ d : Option (Fin n), |fderiv ℝ (uncurry g) z (dirCoeff v d • dirVec d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Option (Fin n), M * ‖v‖ := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [map_smul, smul_eq_mul, abs_mul]
        have h1 : |fderiv ℝ (uncurry g) z (dirVec d)| ≤ M := by
          simpa only [parDeriv1_def] using hbd d
        rw [mul_comm M]
        exact mul_le_mul (abs_dirCoeff_le_norm v d) h1 (abs_nonneg _) (norm_nonneg v)
    _ = (n + 1 : ℝ) * M * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Uniform `HolderBoundOn β` estimate for `qbPDeriv L F` on a convex parabolic cylinder from
`ContDiffAt ℝ (L.length + 1)` and pointwise bounds on `qbPDeriv M F` (`M.length ≤ L.length + 1`). -/
lemma holderBoundOn_parDeriv_F
    {X : Set (EuclideanSpace ℝ (Fin n))} {r β M_F : ℝ}
    (hr : 0 < r) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hMF : 0 ≤ M_F)
    (hX_sub : X ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r) (hX_conv : Convex ℝ X)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (L : List (Option (Fin n)))
    (hF_cd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, ContDiffAt ℝ (L.length + 1 : ℕ) (uncurry F) z)
    (hF_bd : ∀ M : List (Option (Fin n)), M.length ≤ L.length + 1 →
      ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |qbPDeriv M F z.1 z.2| ≤ M_F) :
    HolderBoundOn β (X ×ˢ Icc (-r ^ 2) 0)
      (((n + 1 : ℝ) * M_F) * (1 + (3 * r) ^ (1 - β) + (3 * r) ^ (2 - β))) (qbPDeriv L F) := by
  have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  refine holderBoundOn_of_c1_bound hr hβ₀ hβ₁ (by positivity) hX_sub hX_conv
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hcd1 : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L F)) z := by
      have heq : ((1 + L.length : ℕ) : WithTop ℕ∞) = ((L.length + 1 : ℕ) : WithTop ℕ∞) := by
        congr 1; omega
      exact contDiffAt_parDeriv_nat L (heq ▸ hF_cd z hz)
    exact hcd1.differentiableAt one_ne_zero
  · exact (hF_bd L (Nat.le_succ _) z hz).trans (le_mul_of_one_le_left hMF h1_le)
  · refine norm_fderiv_uncurry_le_of_parDeriv1 hMF fun d ↦ ?_
    simpa only [parDeriv_cons] using hF_bd (d :: L) (by simp) z hz

/-! ### Differentiated quasilinear PDE identity on open sets -/

/-- Continuity of `qbPDeriv L (Φ ∘ parJet u)` at `z` from `ContDiffAt ℝ (L.length + 1)` of `u`. -/
lemma continuousAt_parDeriv_comp_parJet
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (L : List (Option (Fin n))) (hu : ContDiffAt ℝ (L.length + 1 : ℕ) (uncurry u) z) :
    ContinuousAt (uncurry (qbPDeriv L (fun x t ↦ Φ (parJet u (x, t))))) z := by
  have hcomp : ContDiffAt ℝ (0 + L.length : ℕ)
      (uncurry (fun x t ↦ Φ (parJet u (x, t)))) z := by
    have h := contDiffAt_comp_parJet_nat (k := L.length) hΦ hu
    simpa only [zero_add] using h
  exact (contDiffAt_parDeriv_nat (k := 0) L hcomp).continuousAt

/-- **Differentiated quasilinear parabolic PDE on an open set**: differentiating
`∂_t u = ∑ a_{ij}(parJet u) D²_{ij} u + b(parJet u) + F` by `qbPDeriv L'` on an open set `U`
yields a linear parabolic PDE for `qbPDeriv L' u` with Leibniz remainder source terms. -/
theorem parDeriv_quasilinear_pde_on_open
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    {u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (L' : List (Option (Fin n)))
    (hu_cd : ∀ z ∈ U, ContDiffAt ℝ (L'.length + 3 : ℕ) (uncurry u) z)
    (hF_cd : ∀ z ∈ U, ContDiffAt ℝ (L'.length : ℕ) (uncurry F) z)
    (hpde : ∀ z ∈ U,
      deriv (u z.1) z.2 =
        (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
          hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
        b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2)
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ U) :
    deriv (qbPDeriv L' u z.1) z.2 -
      ∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) z.1 z.2 *
          qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) +
      qbPDeriv L' (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)) z.1 z.2 +
      qbPDeriv L' F z.1 z.2 := by
  let a_fn : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun i j x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j
  let b_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)
  have hu_cd_L1 : ContDiffAt ℝ (L'.length + 1 : ℕ) (uncurry u) z :=
    (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length + 1 ≤ L'.length + 3))
  have hu_cd_L2 : ContDiffAt ℝ (L'.length + 2 : ℕ) (uncurry u) z :=
    (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length + 2 ≤ L'.length + 3))
  have ha_cd : ∀ i j, ContDiffAt ℝ (L'.length : ℕ) (uncurry (a_fn i j)) z := fun i j ↦
    contDiffAt_comp_parJet_nat (k := L'.length) (ha_sm i j) hu_cd_L1
  have hb_cd : ContDiffAt ℝ (L'.length : ℕ) (uncurry b_fn) z :=
    contDiffAt_comp_parJet_nat (k := L'.length) hb_sm hu_cd_L1
  have hD2_cd : ∀ i j, ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (qbPDeriv [some i, some j] u)) z := fun i j ↦ by
    have heq : ((L'.length + [some i, some j].length : ℕ) : WithTop ℕ∞) =
        ((L'.length + 2 : ℕ) : WithTop ℕ∞) := rfl
    exact contDiffAt_parDeriv_nat (k := L'.length) [some i, some j] (heq ▸ hu_cd_L2)
  have hprod_cd : ∀ i j, ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ a_fn i j x t * qbPDeriv [some i, some j] u x t)) z :=
    fun i j ↦ (ha_cd i j).mul (hD2_cd i j)
  have hsum_cd : ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ ∑ i, ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t)) z :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ hprod_cd i j
  have hev_pde : (uncurry (parDeriv1 none u)) =ᶠ[𝓝 z]
      uncurry (fun x t ↦
        (∑ i, ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t) + b_fn x t + F x t) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hw2 : ContDiffAt ℝ 2 (uncurry u) w :=
      (hu_cd w hw).of_le (by exact_mod_cast (by omega : 2 ≤ L'.length + 3))
    change parDeriv1 none u w.1 w.2 = _
    rw [parDeriv1_none_eq_deriv (hw2.differentiableAt (by decide)), hpde w hw]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [parDeriv_some_some_eq_hessian hw2 i j]
  have hcongr : qbPDeriv L' (parDeriv1 none u) z.1 z.2 =
      qbPDeriv L' (fun x t ↦
        (∑ i, ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t) + b_fn x t + F x t) z.1 z.2 :=
    (parDeriv_congr_eventually hev_pde L').self_of_nhds
  have hlhs : qbPDeriv L' (parDeriv1 none u) z.1 z.2 = deriv (qbPDeriv L' u z.1) z.2 := by
    have h1 : qbPDeriv L' (parDeriv1 none u) z.1 z.2 = qbPDeriv (L' ++ [none]) u z.1 z.2 := by
      rw [parDeriv_append]; rfl
    have hperm : (L' ++ [none]).Perm (none :: L') := List.perm_append_singleton none L'
    have h2 : qbPDeriv (L' ++ [none]) u z.1 z.2 = qbPDeriv (none :: L') u z.1 z.2 :=
      qbPDeriv_perm hperm (by
        have hle : ((L' ++ [none]).length : WithTop ℕ∞) ≤ ((L'.length + 3 : ℕ) : WithTop ℕ∞) := by
          exact_mod_cast (by simp : (L' ++ [none]).length ≤ L'.length + 3)
        exact (hu_cd z hz).of_le hle)
    have hcd_v : ContDiffAt ℝ (3 : ℕ) (uncurry (qbPDeriv L' u)) z := by
      have heq : ((3 + L'.length : ℕ) : WithTop ℕ∞) = ((L'.length + 3 : ℕ) : WithTop ℕ∞) := by
        congr 1; omega
      exact contDiffAt_parDeriv_nat L' (heq ▸ hu_cd z hz)
    rw [h1, h2, parDeriv_cons, parDeriv1_none_eq_deriv (hcd_v.differentiableAt (by decide))]
  have hsum_b_cd : ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ (∑ i, ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t) + b_fn x t))
      z := hsum_cd.add hb_cd
  have hrhs1 : qbPDeriv L' (fun x t ↦
        (∑ i, ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t) + b_fn x t + F x t) z.1 z.2 =
      qbPDeriv L' (fun x t ↦ ∑ i, ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t) z.1 z.2 +
      qbPDeriv L' b_fn z.1 z.2 + qbPDeriv L' F z.1 z.2 := by
    rw [parDeriv_add L' hsum_b_cd (hF_cd z hz), parDeriv_add L' hsum_cd hb_cd]
  have hrhs2 : qbPDeriv L' (fun x t ↦ ∑ i, ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t)
        z.1 z.2 =
      (∑ i, ∑ j, a_fn i j z.1 z.2 *
        fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
        qbPDeriv p.1 (a_fn i j) z.1 z.2 *
        qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) := by
    have hinner_cd : ∀ i : Fin n, ContDiffAt ℝ (L'.length : ℕ)
        (uncurry (fun x t ↦ ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t)) z :=
      fun i ↦ ContDiffAt.sum fun j _ ↦ hprod_cd i j
    rw [parDeriv_finset_sum Finset.univ L' (fun i _ ↦ hinner_cd i)]
    have hinner : ∀ i : Fin n,
        qbPDeriv L' (fun x t ↦ ∑ j, a_fn i j x t * qbPDeriv [some i, some j] u x t) z.1 z.2 =
        (∑ j, a_fn i j z.1 z.2 *
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ j, ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (a_fn i j) z.1 z.2 *
          qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) := fun i ↦ by
      rw [parDeriv_finset_sum Finset.univ L' (fun j _ ↦ hprod_cd i j), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [parDeriv_mul_rem L' (ha_cd i j) (hD2_cd i j)]
      have hlead : qbPDeriv L' (qbPDeriv [some i, some j] u) z.1 z.2 =
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        have hcd_v : ContDiffAt ℝ (2 : ℕ) (uncurry (qbPDeriv L' u)) z := by
          have heq : ((2 + L'.length : ℕ) : WithTop ℕ∞) = ((L'.length + 2 : ℕ) : WithTop ℕ∞) := by
            congr 1; omega
          exact contDiffAt_parDeriv_nat L' (heq ▸ hu_cd_L2)
        have hperm : (L' ++ [some i, some j]).Perm ([some i, some j] ++ L') :=
          List.perm_append_comm
        rw [← parDeriv_append, qbPDeriv_perm hperm (by
          have hle : ((L' ++ [some i, some j]).length : WithTop ℕ∞) =
              ((L'.length + 2 : ℕ) : WithTop ℕ∞) := by congr 1; simp
          exact hle ▸ hu_cd_L2), parDeriv_append,
          parDeriv_some_some_eq_hessian hcd_v i j, hessianMatrix_apply]
      have hrem : ((leibnizRem L').map fun p ↦
            qbPDeriv p.1 (a_fn i j) z.1 z.2 *
            qbPDeriv p.2 (qbPDeriv [some i, some j] u) z.1 z.2).sum =
          ((leibnizRem L').map fun p ↦
            qbPDeriv p.1 (a_fn i j) z.1 z.2 *
            qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum := by
        congr 1
        refine List.map_congr_left fun p hp ↦ ?_
        congr 1
        have hprops := leibnizRem_mem_props hp
        have hperm : (p.2 ++ [some i, some j]).Perm (some i :: some j :: p.2) :=
          List.perm_append_comm
        rw [← parDeriv_append, qbPDeriv_perm hperm (by
          have hle : ((p.2 ++ [some i, some j]).length : WithTop ℕ∞) ≤
              ((L'.length + 2 : ℕ) : WithTop ℕ∞) := by
            exact_mod_cast (by simp; omega : (p.2 ++ [some i, some j]).length ≤ L'.length + 2)
          exact hu_cd_L2.of_le hle)]
      rw [hlead, hrem]
    simp_rw [hinner, Finset.sum_add_distrib]
  rw [hlhs, hrhs1, hrhs2] at hcongr
  linarith

/-! ### Continuous extension from open interior cylinders -/

/-- Two functions continuous on `parCyl r` (`0 < r < r_out`) that agree on the open cylinder
`ball 0 r_out ×ˢ Ioo (-r_out ^ 2) 0` agree on all of `parCyl r`. -/
lemma eq_of_eq_on_open_parCyl {r r_out : ℝ} (hr : 0 < r) (hlt : r < r_out)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ∀ z ∈ parCyl r, ContinuousAt f z)
    (hg : ∀ z ∈ parCyl r, ContinuousAt g z)
    (heq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_out ×ˢ Ioo (-r_out ^ 2) 0,
      f z = g z) :
    ∀ z ∈ parCyl r, f z = g z := by
  intro z hz
  let δ : ℝ := (r_out ^ 2 - r ^ 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; nlinarith
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun k ↦ (z.1, z.2 - δ / ((k : ℝ) + 2))
  have hseq_mem : ∀ k : ℕ,
      seq k ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_out ×ˢ Ioo (-r_out ^ 2) 0 := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiv_pos : 0 < δ / ((k : ℝ) + 2) := div_pos hδ hk
    have hdiv_le : δ / ((k : ℝ) + 2) ≤ δ := by
      rw [div_le_iff₀ hk]; nlinarith
    refine ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt hlt),
      ⟨?_, ?_⟩⟩
    · change -r_out ^ 2 < z.2 - δ / ((k : ℝ) + 2)
      dsimp only [δ] at hdiv_le; linarith [hz.2.1]
    · change z.2 - δ / ((k : ℝ) + 2) < 0; linarith [hz.2.2]
  have hseq_t : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto (fun k : ℕ ↦ z.2 - δ / ((k : ℝ) + 2)) atTop (𝓝 z.2) := by
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_const_nhds.prodMk_nhds ht
  have hf_t : Tendsto (fun k ↦ f (seq k)) atTop (𝓝 (f z)) :=
    (hf z hz).tendsto.comp hseq_t
  have hg_t : Tendsto (fun k ↦ g (seq k)) atTop (𝓝 (g z)) :=
    (hg z hz).tendsto.comp hseq_t
  have hf_eq : (fun k ↦ f (seq k)) = fun k ↦ g (seq k) :=
    funext fun k ↦ heq (seq k) (hseq_mem k)
  rw [hf_eq] at hf_t
  exact tendsto_nhds_unique hf_t hg_t

/-- Continuous extension of `parDeriv_quasilinear_pde_on_open` to `parCyl r` (`0 < r < r_out`). -/
lemma parDeriv_quasilinear_pde_on_parCyl
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r r_out : ℝ} (hr : 0 < r) (hlt : r < r_out)
    {u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (L' : List (Option (Fin n)))
    (hu_cd : ∀ z ∈ parCyl r_out, ContDiffAt ℝ (L'.length + 3 : ℕ) (uncurry u) z)
    (hF_cd : ∀ z ∈ parCyl r_out, ContDiffAt ℝ (L'.length : ℕ) (uncurry F) z)
    (hpde : ∀ z ∈ parCyl r_out,
      deriv (u z.1) z.2 =
        (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
          hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
        b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) :
    ∀ z ∈ parCyl r,
      deriv (qbPDeriv L' u z.1) z.2 -
        ∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
            qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) z.1 z.2 *
            qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) +
        qbPDeriv L' (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)) z.1 z.2 +
        qbPDeriv L' F z.1 z.2 := by
  have hsub_open : ball (0 : EuclideanSpace ℝ (Fin n)) r_out ×ˢ Ioo (-r_out ^ 2) 0 ⊆
      parCyl r_out := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz.1).le, Ioo_subset_Icc_self hz.2⟩
  have hsq_r : -r_out ^ 2 ≤ -r ^ 2 := by nlinarith
  have hsub_r : parCyl (n := n) r ⊆ parCyl (n := n) r_out := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hlt.le),
      ⟨hsq_r.trans hz.2.1, hz.2.2⟩⟩
  refine eq_of_eq_on_open_parCyl hr hlt (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hcd := hu_cd z (hsub_r hz)
    have hcd_v : ContDiffAt ℝ (3 : ℕ) (uncurry (qbPDeriv L' u)) z := by
      have heq : ((3 + L'.length : ℕ) : WithTop ℕ∞) = ((L'.length + 3 : ℕ) : WithTop ℕ∞) := by
        congr 1; omega
      exact contDiffAt_parDeriv_nat L' (heq ▸ hcd)
    have hdt_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (qbPDeriv L' u w.1) w.2) z := by
      have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (uncurry (qbPDeriv L' u)) w :=
        (hcd_v.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)).mono fun _ hw ↦
          hw.differentiableAt (by decide)
      have hfeq : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (qbPDeriv L' u w.1) w.2) =ᶠ[𝓝 z]
          uncurry (parDeriv1 none (qbPDeriv L' u)) :=
        hev.mono fun w hw ↦ (parDeriv1_none_eq_deriv hw).symm
      exact ((contDiffAt_parDeriv1 (k := 2) hcd_v none).continuousAt).congr hfeq.symm
    have hsum_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ i, ∑ j, a w.1 (u w.1 w.2) (gradient (fun y ↦ u y w.2) w.1) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y w.2)) w.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) z := by
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
      have ha_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
          a w.1 (u w.1 w.2) (gradient (fun y ↦ u y w.2) w.1) i j) z :=
        continuousAt_parDeriv_comp_parJet (ha_sm i j) []
          (hcd.of_le (by exact_mod_cast (by omega : 1 ≤ L'.length + 3)))
      have hd2_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y w.2)) w.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) z := by
        have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 (uncurry (qbPDeriv L' u)) w :=
          (hcd_v.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)).mono fun _ hw ↦
            hw.of_le (by decide)
        have hfeq : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y w.2)) w.1
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 z]
            uncurry (qbPDeriv [some i, some j] (qbPDeriv L' u)) :=
          hev.mono fun w hw ↦ by
            change _ = qbPDeriv [some i, some j] (qbPDeriv L' u) w.1 w.2
            rw [parDeriv_some_some_eq_hessian hw i j, hessianMatrix_apply]
        have hcd2 : ContDiffAt ℝ (1 + [some i, some j].length : ℕ)
            (uncurry (qbPDeriv L' u)) z := hcd_v
        exact ((contDiffAt_parDeriv_nat (k := 1) [some i, some j] hcd2).continuousAt).congr
          hfeq.symm
      exact ha_c.mul hd2_c
    exact hdt_c.sub hsum_c
  · have hcd := hu_cd z (hsub_r hz)
    have hcdF := hF_cd z (hsub_r hz)
    have hrem_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ i, ∑ j, ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) w.1 w.2 *
          qbPDeriv (some i :: some j :: p.2) u w.1 w.2).sum) z := by
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
      have hlist : ∀ l : List (List (Option (Fin n)) × List (Option (Fin n))),
          (∀ p ∈ l, p ∈ leibnizRem L') →
          ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
            (l.map fun p ↦
              qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) w.1 w.2 *
              qbPDeriv (some i :: some j :: p.2) u w.1 w.2).sum) z := by
        intro l hl
        induction l with
        | nil => simpa using continuousAt_const
        | cons p ps ih =>
          have hp := leibnizRem_mem_props (hl p List.mem_cons_self)
          have h1 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              qbPDeriv p.1 (fun x t ↦ a x (u x t)
                (gradient (fun y ↦ u y t) x) i j) w.1 w.2) z :=
            continuousAt_parDeriv_comp_parJet (ha_sm i j) p.1
              (hcd.of_le (by exact_mod_cast (by omega : p.1.length + 1 ≤ L'.length + 3)))
          have h2 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              qbPDeriv (some i :: some j :: p.2) u w.1 w.2) z := by
            have hcd2 : ContDiffAt ℝ (0 + (some i :: some j :: p.2).length : ℕ) (uncurry u) z :=
              hcd.of_le (by
                exact_mod_cast (by simp; omega :
                  0 + (some i :: some j :: p.2).length ≤ L'.length + 3))
            exact (contDiffAt_parDeriv_nat (k := 0) (some i :: some j :: p.2) hcd2).continuousAt
          have htail := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
          simp only [List.map_cons, List.sum_cons]
          exact Filter.Tendsto.add (Filter.Tendsto.mul h1 h2) htail
      exact hlist (leibnizRem L') (fun _ h ↦ h)
    have hb_c : ContinuousAt (uncurry (qbPDeriv L'
        (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)))) z :=
      continuousAt_parDeriv_comp_parJet hb_sm L'
        (hcd.of_le (by exact_mod_cast (by omega : L'.length + 1 ≤ L'.length + 3)))
    have hF_c : ContinuousAt (uncurry (qbPDeriv L' F)) z := by
      have hcd0 : ContDiffAt ℝ (0 + L'.length : ℕ) (uncurry F) z := by
        simpa only [zero_add] using hcdF
      exact (contDiffAt_parDeriv_nat (k := 0) L' hcd0).continuousAt
    exact (hrem_c.add hb_c).add hF_c
  · exact parDeriv_quasilinear_pde_on_open ha_sm hb_sm (isOpen_ball.prod isOpen_Ioo) L'
      (fun w hw ↦ hu_cd w (hsub_open hw)) (fun w hw ↦ hF_cd w (hsub_open hw))
      (fun w hw ↦ hpde w (hsub_open hw)) hz

/-- Uniform `HolderBoundOn` for the Leibniz remainder + `b` + `F` RHS of the `qbPDeriv L'`-
differentiated PDE on `S ⊆ closedBall 0 R ×ˢ Icc (-R^2) 0`, when `qbPWeight L' + 1 ≤ W`. -/
lemma holderBoundOn_diff_pde_rhs {R β B_u M_F : ℝ}
    (hR : 0 < R) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hBu : 0 ≤ B_u) (hMF : 0 ≤ M_F)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {W : ℕ} (L' : List (Option (Fin n))) (hL' : qbPWeight L' + 1 ≤ W) :
    ∃ M_rhs ≥ 0, ∀ (X : Set (EuclideanSpace ℝ (Fin n))),
      X ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R → Convex ℝ X →
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ X ×ˢ Icc (-R ^ 2) 0, ContDiffAt ℝ (L'.length + 2 : ℕ) (uncurry u) z) →
        (∀ z ∈ X ×ˢ Icc (-R ^ 2) 0, ContDiffAt ℝ (L'.length + 1 : ℕ) (uncurry F) z) →
        (∀ M : List (Option (Fin n)), qbPWeight M ≤ W →
          HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) B_u (qbPDeriv M u)) →
        (∀ M : List (Option (Fin n)), M.length ≤ L'.length + 1 →
          ∀ z ∈ X ×ˢ Icc (-R ^ 2) 0, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) M_rhs (fun x t ↦
          (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
              qbPDeriv p.1 (fun y s ↦ a y (u y s) (gradient (fun w ↦ u w s) y) i j) x t *
              qbPDeriv (some i :: some j :: p.2) u x t).sum) +
          qbPDeriv L' (fun y s ↦ b y (u y s) (gradient (fun w ↦ u w s) y)) x t +
          qbPDeriv L' F x t) := by
  have hex_rem : ∀ i j : Fin n, ∀ p : List (Option (Fin n)) × List (Option (Fin n)),
      ∃ C ≥ 0, p ∈ leibnizRem L' →
        ∀ (X : Set (EuclideanSpace ℝ (Fin n))),
          X ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R →
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            (∀ z ∈ X ×ˢ Icc (-R ^ 2) 0, ContDiffAt ℝ (L'.length + 2 : ℕ) (uncurry u) z) →
            (∀ M : List (Option (Fin n)), qbPWeight M ≤ W →
              HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) B_u (qbPDeriv M u)) →
            HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) C (fun x t ↦
              qbPDeriv p.1 (fun y s ↦ a y (u y s) (gradient (fun w ↦ u w s) y) i j) x t *
              qbPDeriv (some i :: some j :: p.2) u x t) := by
    intro i j p
    by_cases hp : p ∈ leibnizRem L'
    · have hprops := leibnizRem_mem_props hp
      have hp1_pos : 0 < qbPWeight p.1 := parWeight_pos_of_ne_nil hprops.1
      obtain ⟨C_a, hCa_nn, hCa⟩ :=
        holder_parDeriv_comp hR hβ0 hβ1 hBu p.1.length p.1 rfl _ (ha_sm i j)
      refine ⟨2 * C_a * B_u, by positivity, fun _ X hX u hu_cd hu_h ↦ ?_⟩
      have hS_sub : X ×ˢ Icc (-R ^ 2) 0 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
          Icc (-R ^ 2) 0 := Set.prod_mono hX Subset.rfl
      have ha_p := hCa (X ×ˢ Icc (-R ^ 2) 0) hS_sub u
        (fun z hz ↦ (hu_cd z hz).of_le
          (by exact_mod_cast (by omega : p.1.length + 1 ≤ L'.length + 2)))
        (fun M hM ↦ hu_h M (by omega))
      have hu_p : HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) B_u
          (qbPDeriv (some i :: some j :: p.2) u) :=
        hu_h (some i :: some j :: p.2) (by simp; omega)
      exact ha_p.mul hu_p
    · exact ⟨0, le_rfl, fun h ↦ absurd h hp⟩
  choose C_rem hCrem_nn hCrem_bd using hex_rem
  obtain ⟨C_b, hCb_nn, hCb⟩ :=
    holder_parDeriv_comp hR hβ0 hβ1 hBu L'.length L' rfl _ hb_sm
  let C_F : ℝ := ((n + 1 : ℝ) * M_F) * (1 + (3 * R) ^ (1 - β) + (3 * R) ^ (2 - β))
  have hCF_nn : 0 ≤ C_F := by
    dsimp only [C_F]
    have h1 : 0 ≤ (3 * R) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * R) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (by positivity) (by linarith)
  let M_rem : ℝ := ∑ i : Fin n, ∑ j : Fin n, ((leibnizRem L').map (C_rem i j)).sum
  have hMrem_nn : 0 ≤ M_rem :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      List.sum_nonneg fun c hc ↦ by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc; exact hCrem_nn i j p
  refine ⟨M_rem + C_b + C_F, by linarith, fun X hX hX_conv u F hu_cd hF_cd hu_h hF_bd ↦ ?_⟩
  have hS_sub : X ×ˢ Icc (-R ^ 2) 0 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
      Icc (-R ^ 2) 0 := Set.prod_mono hX Subset.rfl
  have h1 : HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) M_rem (fun x t ↦
      ∑ i : Fin n, ∑ j : Fin n, ((leibnizRem L').map fun p ↦
        qbPDeriv p.1 (fun y s ↦ a y (u y s) (gradient (fun w ↦ u w s) y) i j) x t *
        qbPDeriv (some i :: some j :: p.2) u x t).sum) :=
    HolderBoundOn.finset_sum Finset.univ _ _ fun i _ ↦
      HolderBoundOn.finset_sum Finset.univ _ _ fun j _ ↦
        HolderBoundOn.list_sum (leibnizRem L') _ _ fun p hp ↦
          hCrem_bd i j p hp X hX u hu_cd hu_h
  have h2 : HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) C_b
      (qbPDeriv L' (fun y s ↦ b y (u y s) (gradient (fun w ↦ u w s) y))) :=
    hCb (X ×ˢ Icc (-R ^ 2) 0) hS_sub u
      (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length + 1 ≤ L'.length + 2)))
      (fun M hM ↦ hu_h M (by omega))
  have h3 : HolderBoundOn β (X ×ˢ Icc (-R ^ 2) 0) C_F (qbPDeriv L' F) :=
    holderBoundOn_parDeriv_F hR hβ0 hβ1 hMF hX hX_conv L' hF_cd hF_bd
  exact (h1.add h2).add h3

end

/-! ### Interior higher-order quasilinear bootstrap -/

private lemma exists_split_weight_two {L : List (Option (Fin n))} (hwt : 3 ≤ qbPWeight L) :
    ∃ M L' : List (Option (Fin n)),
      L.Perm (M ++ L') ∧ qbPWeight M = 2 ∧ qbPWeight L' = qbPWeight L - 2 := by
  by_cases hnone : (none : Option (Fin n)) ∈ L
  · refine ⟨[none], L.erase none, (List.perm_cons_erase hnone), by simp, ?_⟩
    have hweq := qbPWeight_perm (List.perm_cons_erase hnone)
    simp at hweq; omega
  · cases L with
    | nil => simp at hwt
    | cons d₁ L₁ =>
      cases d₁ with
      | none => exact absurd List.mem_cons_self hnone
      | some i =>
        cases L₁ with
        | nil => simp at hwt
        | cons d₂ L₂ =>
          cases d₂ with
          | none => exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnone
          | some j =>
            refine ⟨[some i, some j], L₂, List.Perm.refl _, by simp, ?_⟩
            simp; omega

/-- Single interior Schauder bootstrap step `W → W + 1` (`W ≥ 2`) on nested cylinders
`parCyl r_new ⊂ parCyl r_prev ⊂ parCyl r_out`. -/
private lemma interior_bootstrap_step
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_new r_prev r_out β lam Lam B_prev M_F : ℝ}
    (hr_new : 0 < r_new) (hr_lt : r_new < r_prev) (hr_prev_out : r_prev < r_out)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hBprev : 0 ≤ B_prev) (hMF : 0 ≤ M_F) {W : ℕ} (hW : 2 ≤ W) :
    ∃ B_new ≥ 0,
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W + 3 : ℕ) (uncurry u) z) →
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W + 1 : ℕ) (uncurry F) z) →
        (∀ z ∈ parCyl r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parCyl r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ M : List (Option (Fin n)), qbPWeight M ≤ W →
          HolderBoundOn β (parCyl r_prev) B_prev (qbPDeriv M u)) →
        (∀ M : List (Option (Fin n)), M.length ≤ W + 1 →
          ∀ z ∈ parCyl r_out, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        ∀ L : List (Option (Fin n)), qbPWeight L ≤ W + 1 →
          HolderBoundOn β (parCyl r_new) B_new (qbPDeriv L u) := by
  have hr_prev : 0 < r_prev := hr_new.trans hr_lt
  have hsq_np : -r_prev ^ 2 ≤ -r_new ^ 2 := by nlinarith
  have hsub_new_prev : parCyl (n := n) r_new ⊆ parCyl (n := n) r_prev := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr_lt.le),
      ⟨hsq_np.trans hz.2.1, hz.2.2⟩⟩
  have hsq_po : -r_out ^ 2 ≤ -r_prev ^ 2 := by nlinarith
  have hsub_prev_out : parCyl (n := n) r_prev ⊆ parCyl (n := n) r_out := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr_prev_out.le),
      ⟨hsq_po.trans hz.2.1, hz.2.2⟩⟩
  let α : ℝ≥0 := ⟨β, hβ0.le⟩
  have hα0 : 0 < α := by exact_mod_cast hβ0
  have hα1 : α < 1 := by exact_mod_cast hβ1
  have ha_hex : ∀ p : Fin n × Fin n,
      ∃ C ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ parCyl r_prev, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn β (parCyl r_prev) B_prev u →
        (∀ k : Fin n, HolderBoundOn β (parCyl r_prev) B_prev (parDeriv1 (some k) u)) →
        HolderBoundOn β (parCyl r_prev) C
          (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) p.1 p.2) := fun p ↦ by
    obtain ⟨C, hC, hbd⟩ := holder_comp_parJet hr_prev hβ0.le hβ1.le hBprev (ha_sm p.1 p.2)
    exact ⟨C, hC, fun u ↦ hbd (parCyl r_prev) Subset.rfl u⟩
  choose C_a hCa_nn hCa_bd using ha_hex
  let M_a : ℝ := Finset.univ.sum C_a
  have hMa_nn : 0 ≤ M_a := Finset.sum_nonneg fun p _ ↦ hCa_nn p
  obtain ⟨C_S, hCS_pos, hsch⟩ :=
    linear_schauder_interior_radii (n := n) hα0 hα1 hr_new hr_lt hlam hLam hMa_nn
  let P : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → Prop :=
    fun u F ↦
      (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W + 3 : ℕ) (uncurry u) z) ∧
      (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W + 1 : ℕ) (uncurry F) z) ∧
      (∀ z ∈ parCyl r_out, IsUniformlyParabolicMatrix lam Lam
        (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) ∧
      (∀ z ∈ parCyl r_out, deriv (u z.1) z.2 =
        (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
          hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
        b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) ∧
      (∀ M : List (Option (Fin n)), qbPWeight M ≤ W →
        HolderBoundOn β (parCyl r_prev) B_prev (qbPDeriv M u)) ∧
      (∀ M : List (Option (Fin n)), M.length ≤ W + 1 →
        ∀ z ∈ parCyl r_out, |qbPDeriv M F z.1 z.2| ≤ M_F)
  suffices hper : ∀ L : List (Option (Fin n)), qbPWeight L ≤ W + 1 →
      ∃ C ≥ 0, ∀ u F, P u F → HolderBoundOn β (parCyl r_new) C (qbPDeriv L u) by
    obtain ⟨B_new, hBnew, hbd⟩ := exists_uniform_parWeight_bound (W + 1) hper
    exact ⟨B_new, hBnew, fun u F h1 h2 h3 h4 h5 h6 ↦ hbd u F ⟨h1, h2, h3, h4, h5, h6⟩⟩
  intro L hL_wt
  by_cases hleW : qbPWeight L ≤ W
  · exact ⟨B_prev, hBprev, fun u F hP ↦ (hP.2.2.2.2.1 L hleW).mono hsub_new_prev le_rfl⟩
  · have hL_ge3 : 3 ≤ qbPWeight L := by omega
    obtain ⟨M, L', hperm, hM_wt, hL'_wt⟩ := exists_split_weight_two hL_ge3
    have hL'_le : qbPWeight L' + 1 ≤ W := by omega
    have hL'_len : L'.length ≤ W := (length_le_parWeight L').trans (by omega)
    obtain ⟨M_rhs, hMrhs_nn, hrhs⟩ :=
      holderBoundOn_diff_pde_rhs hr_prev hβ0.le hβ1.le hBprev hMF ha_sm hb_sm L' hL'_le
    let B_S : ℝ := C_S * (B_prev + M_rhs + M_rhs)
    let B_base : ℝ := max B_prev B_S
    let C_L : ℝ := B_base * (1 + (3 * r_new) ^ (1 - β) + (3 * r_new) ^ (2 - β))
    have hBS_nn : 0 ≤ B_S := mul_nonneg hCS_pos.le (by linarith)
    have hBbase_nn : 0 ≤ B_base := hBprev.trans (le_max_left _ _)
    have hCL_nn : 0 ≤ C_L := by
      dsimp only [C_L]
      have h1 : 0 ≤ (3 * r_new) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ (3 * r_new) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
      exact mul_nonneg hBbase_nn (by linarith)
    refine ⟨C_L, hCL_nn, fun u F ⟨hu_cd, hF_cd, hellip, hpde, hu_h, hF_bd⟩ ↦ ?_⟩
    have ha_h : ∀ i j, HolderBoundOn β (parCyl r_prev) M_a
        (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) := fun i j ↦ by
      have hle : C_a (i, j) ≤ M_a :=
        Finset.single_le_sum (fun p _ ↦ hCa_nn p) (Finset.mem_univ (i, j))
      exact (hCa_bd (i, j) u
        (fun z hz ↦ (hu_cd z (hsub_prev_out hz)).differentiableAt
          (by exact_mod_cast (by omega : W + 3 ≠ 0)))
        (hu_h [] (by simp)) (fun k ↦ hu_h [some k] (by simp; omega))).mono Subset.rfl hle
    have hf_h := hrhs (closedBall 0 r_prev) Subset.rfl (convex_closedBall _ _) u F
      (fun z hz ↦ (hu_cd z (hsub_prev_out hz)).of_le
        (by exact_mod_cast (by omega : L'.length + 2 ≤ W + 3)))
      (fun z hz ↦ (hF_cd z (hsub_prev_out hz)).of_le
        (by exact_mod_cast (by omega : L'.length + 1 ≤ W + 1)))
      hu_h (fun M' hM' z hz ↦ hF_bd M' (by omega) z (hsub_prev_out hz))
    have hv_cd : ∀ z ∈ parCyl r_prev, ContDiffAt ℝ (3 : ℕ) (uncurry (qbPDeriv L' u)) z :=
        fun z hz ↦ by
      have hcd' : ContDiffAt ℝ (3 + L'.length : ℕ) (uncurry u) z :=
        (hu_cd z (hsub_prev_out hz)).of_le (by exact_mod_cast (by omega : 3 + L'.length ≤ W + 3))
      exact contDiffAt_parDeriv_nat L' hcd'
    have hv_pde := parDeriv_quasilinear_pde_on_parCyl ha_sm hb_sm hr_prev hr_prev_out L'
      (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length + 3 ≤ W + 3)))
      (fun z hz ↦ (hF_cd z hz).of_le (by exact_mod_cast (by omega : L'.length ≤ W + 1))) hpde
    have hS := hsch
      (a := fun i j x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j)
      (b := fun _ _ _ ↦ 0) (c := fun _ _ ↦ 0)
      (f := fun x t ↦
        (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
            qbPDeriv p.1 (fun y s ↦ a y (u y s) (gradient (fun w ↦ u w s) y) i j) x t *
            qbPDeriv (some i :: some j :: p.2) u x t).sum) +
        qbPDeriv L' (fun y s ↦ b y (u y s) (gradient (fun w ↦ u w s) y)) x t +
        qbPDeriv L' F x t)
      (u := qbPDeriv L' u) (M₀ := B_prev) (M_f := M_rhs) (H_f := M_rhs)
      hBprev hMrhs_nn hMrhs_nn hv_cd
      (fun z hz ξ ↦ (isUniformlyParabolicMatrix_iff.mp (hellip z (hsub_prev_out hz))).2.2.2 ξ)
      ha_h
      (fun _ ↦ (HolderBoundOn.zero β (parCyl r_prev)).mono Subset.rfl hMa_nn)
      ((HolderBoundOn.zero β (parCyl r_prev)).mono Subset.rfl hMa_nn)
      (fun z hz ↦ by
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        exact hv_pde z hz)
      (fun z hz ↦ (hu_h L' (by omega)).2.1 z hz)
      hf_h.2.1 hf_h.2.2
    have hwt := holderBoundOn_weight_le_two_of_schauder hr_new hβ0.le hβ1.le hBbase_nn
      Subset.rfl (convex_closedBall _ _)
      (fun z hz ↦ (hv_cd z (hsub_new_prev hz)).of_le (by decide))
      (fun z hz ↦ ((hu_h L' (by omega)).2.1 z (hsub_new_prev hz)).trans (le_max_left _ _))
      (fun z hz ↦ (hS.1 z hz).trans (le_max_right _ _))
      (fun z hz ↦ (hS.2.1 z hz).trans (le_max_right _ _))
      (fun z hz ↦ (hS.2.2.1 z hz).trans (le_max_right _ _))
      (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.1 z₁ h1 z₂ h2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
      (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.1 z₁ h1 z₂ h2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
      (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.2 z₁ h1 z₂ h2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    have hM_bd := hwt M hM_wt.le
    refine hM_bd.congr fun z hz ↦ ?_
    have hL_len : L.length ≤ W + 1 := (length_le_parWeight L).trans hL_wt
    have hcd_L : ContDiffAt ℝ (L.length : ℕ) (uncurry u) z :=
      (hu_cd z (hsub_prev_out (hsub_new_prev hz))).of_le
        (by exact_mod_cast (by omega : L.length ≤ W + 3))
    rw [qbPDeriv_perm hperm hcd_L, parDeriv_append]

public section

/-- **Interior all-order quasilinear parabolic derivative bootstrap**: for smooth `a, b`,
`0 < r_in`, `4 * r_in < r_out`, uniform parabolicity `(lam, Lam)`, and any `W_max : ℕ`, every
sufficiently smooth solution `u` with bounded forcing derivatives up to order `W_max + 1` satisfies
uniform `HolderBoundOn β (parCyl r_in) B (qbPDeriv L u)` for all `qbPWeight L ≤ W_max`. -/
theorem quasilinear_interior_parDeriv_bound (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_in r_out lam Lam M₁ M_F : ℝ}
    (hr_in : 0 < r_in) (hr_lt : 4 * r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) (W_max : ℕ) :
    ∃ β B : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ B ∧
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W_max + 3 : ℕ) (uncurry u) z) →
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W_max + 1 : ℕ) (uncurry F) z) →
        (∀ z ∈ parCyl r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parCyl r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ parCyl r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ M : List (Option (Fin n)), M.length ≤ W_max + 1 →
          ∀ z ∈ parCyl r_out, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        ∀ L : List (Option (Fin n)), qbPWeight L ≤ W_max →
          HolderBoundOn β (parCyl r_in) B (qbPDeriv L u) := by
  let M_F1 : ℝ := (n + 1 : ℝ) * M_F
  have hMF1_nn : 0 ≤ M_F1 := by positivity
  obtain ⟨β, _, B₂, hβ0, hβ1, _, hB₂_nn, hc2⟩ :=
    quasilinear_interior_c2beta hn ha_sm hb_sm hr_in hr_lt hlam hLam hM₁ hMF1_nn
  let r_mid : ℝ := (r_in + r_out / 4) / 2
  have hr_in_mid : r_in < r_mid := by dsimp only [r_mid]; linarith
  have hr_mid_out : r_mid < r_out := by dsimp only [r_mid]; linarith
  let r_step : ℕ → ℝ := fun k ↦ r_in + (r_mid - r_in) / (2 : ℝ) ^ k
  have hr_step_gt : ∀ k, r_in < r_step k := fun k ↦ by
    dsimp only [r_step]; have : 0 < (r_mid - r_in) / (2 : ℝ) ^ k := by positivity
    linarith
  have hr_step_lt_out : ∀ k, r_step k < r_out := fun k ↦ by
    dsimp only [r_step]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (r_mid - r_in) / (2 : ℝ) ^ k ≤ r_mid - r_in :=
      div_le_self (sub_nonneg.mpr hr_in_mid.le) h1
    linarith
  have hr_step_dec : ∀ k, r_step (k + 1) < r_step k := fun k ↦ by
    dsimp only [r_step]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdiv : (r_mid - r_in) / (2 : ℝ) ^ (k + 1) < (r_mid - r_in) / (2 : ℝ) ^ k := by
      rw [pow_succ]; exact div_lt_div_of_pos_left (sub_pos.mpr hr_in_mid) (by positivity)
        (by linarith)
    linarith
  have hind : ∀ k : ℕ, k ≤ W_max →
      ∃ B_k ≥ 0, ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W_max + 3 : ℕ) (uncurry u) z) →
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (W_max + 1 : ℕ) (uncurry F) z) →
        (∀ z ∈ parCyl r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parCyl r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ parCyl r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ M : List (Option (Fin n)), M.length ≤ W_max + 1 →
          ∀ z ∈ parCyl r_out, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        ∀ L : List (Option (Fin n)), qbPWeight L ≤ max 2 k →
          HolderBoundOn β (parCyl (r_step k)) B_k (qbPDeriv L u) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨B₂, hB₂_nn, fun u F hu_cd hF_cd hellip hpde hu_bd hF_bd L hL ↦ ?_⟩
      have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
      have hres := hc2 u F
        (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : 3 ≤ W_max + 3)))
        (fun z hz ↦ ((hF_cd z hz).of_le
          (by exact_mod_cast (by omega : 1 ≤ W_max + 1))).differentiableAt one_ne_zero)
        hellip hpde hu_bd
        (fun z hz ↦ ⟨(hF_bd [] (by simp) z hz).trans (le_mul_of_one_le_left hMF h1_le),
          norm_fderiv_uncurry_le_of_parDeriv1 hMF fun d ↦ by
            simpa only [parDeriv_cons, qbPDeriv_nil] using hF_bd [d] (by simp) z hz⟩)
      have hr0 : r_step 0 = r_mid := by dsimp only [r_step]; simp
      rw [hr0]
      exact hres.2 L (by simpa using hL)
    | succ k ih =>
      intro hk_le
      obtain ⟨B_k, hBk_nn, hbd_k⟩ := ih (Nat.le_of_succ_le hk_le)
      by_cases hk2 : k < 2
      · refine ⟨B_k, hBk_nn, fun u F h1 h2 h3 h4 h5 h6 L hL ↦ ?_⟩
        have hsq : -r_step k ^ 2 ≤ -r_step (k + 1) ^ 2 := by
          nlinarith [hr_in, hr_step_gt (k + 1), hr_step_dec k]
        have hsub : parCyl (n := n) (r_step (k + 1)) ⊆ parCyl (n := n) (r_step k) := fun z hz ↦
          ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans
              (hr_step_dec k).le),
            ⟨hsq.trans hz.2.1, hz.2.2⟩⟩
        exact (hbd_k u F h1 h2 h3 h4 h5 h6 L (by omega)).mono hsub le_rfl
      · have hk_ge2 : 2 ≤ k := by omega
        obtain ⟨B_new, hBnew_nn, hstep⟩ :=
          interior_bootstrap_step ha_sm hb_sm (hr_in.trans (hr_step_gt (k + 1)))
            (hr_step_dec k) (hr_step_lt_out k) hβ0 hβ1 hlam hLam hBk_nn hMF hk_ge2
        refine ⟨B_new, hBnew_nn, fun u F h1 h2 h3 h4 h5 h6 L hL ↦ ?_⟩
        exact hstep u F
          (fun z hz ↦ (h1 z hz).of_le (by exact_mod_cast (by omega : k + 3 ≤ W_max + 3)))
          (fun z hz ↦ (h2 z hz).of_le (by exact_mod_cast (by omega : k + 1 ≤ W_max + 1)))
          h3 h4 (fun M hM ↦ hbd_k u F h1 h2 h3 h4 h5 h6 M (by omega))
          (fun M hM z hz ↦ h6 M (by omega) z hz) L (by omega)
  obtain ⟨B, hB_nn, hbd⟩ := hind W_max le_rfl
  refine ⟨β, B, hβ0, hβ1, hB_nn, fun u F h1 h2 h3 h4 h5 h6 L hL ↦ ?_⟩
  have hsq : -r_step W_max ^ 2 ≤ -r_in ^ 2 := by nlinarith [hr_in, hr_step_gt W_max]
  have hsub : parCyl (n := n) r_in ⊆ parCyl (n := n) (r_step W_max) := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans
        (hr_step_gt W_max).le),
      ⟨hsq.trans hz.2.1, hz.2.2⟩⟩
  exact (hbd u F h1 h2 h3 h4 h5 h6 L (hL.trans (le_max_right _ _))).mono hsub le_rfl

/-- **Interior all-order `iteratedFDeriv` estimate** on `parCyl r_in` for smooth quasilinear
parabolic solutions on `parCyl r_out` (`0 < r_in`, `4 * r_in < r_out`). -/
theorem quasilinear_interior_iteratedFDeriv_bound (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_in r_out lam Lam M₁ M_F : ℝ}
    (hr_in : 0 < r_in) (hr_lt : 4 * r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) (m : ℕ) :
    ∃ C_m ≥ 0,
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (2 * m + 3 : ℕ) (uncurry u) z) →
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ (2 * m + 1 : ℕ) (uncurry F) z) →
        (∀ z ∈ parCyl r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parCyl r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ parCyl r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ M : List (Option (Fin n)), M.length ≤ 2 * m + 1 →
          ∀ z ∈ parCyl r_out, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        ∀ z ∈ parCyl r_in, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  obtain ⟨_, B, _, _, hB_nn, hbd⟩ :=
    quasilinear_interior_parDeriv_bound hn ha_sm hb_sm hr_in hr_lt hlam hLam hM₁ hMF (2 * m)
  refine ⟨(n + 1 : ℝ) ^ m * B, by positivity, fun u F h1 h2 h3 h4 h5 h6 z hz ↦ ?_⟩
  have hsq : -r_out ^ 2 ≤ -r_in ^ 2 := by nlinarith
  have hsub : parCyl (n := n) r_in ⊆ parCyl (n := n) r_out := fun w hw ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw.1).trans (by linarith)),
      ⟨hsq.trans hw.2.1, hw.2.2⟩⟩
  refine norm_iteratedFDeriv_le_of_parDeriv_bound hB_nn
    ((h1 z (hsub hz)).of_le (by exact_mod_cast (by omega : m ≤ 2 * m + 3))) fun L hL ↦ ?_
  have hwt : qbPWeight L ≤ 2 * m := (parWeight_le_two_mul_length L).trans (by omega)
  exact (hbd u F h1 h2 h3 h4 h5 h6 L hwt).2.1 z hz

end

end

end TauCeti.PDE
