module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.InteriorSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.LocalSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.SlabEstimates
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.ContDiff.HessianLimit

/-!
# Half-Cylinder Schauder Compactness via Arzelà–Ascoli and Smooth Gluing

This module proves `TauCeti.PDE.gilbargTrudinger_halfCylinderSchauder_compactness_proof`, the
complete proof under standard Lean axioms of the invading half-cylinder `C²_loc` Schauder
compactness theorem:

1. Arzelà–Ascoli extraction on closed balls from uniform `C^{0,1/2}` bounds, combined with
   countable diagonalization across both the countable boundary-flattening atlas from
   `PDE.SlabEstimates.exists_slab_grad_bound_and_atlas` and a countable exhaustion of the open
   half-cylinder `cylLeftHalf Ω a` by rational balls where `PDE.InteriorSchauder` gives uniform
   `C^{2,1/2}` bounds;
2. Explicit smooth (`C^∞`) cross-sectional and axial partitions of unity via `ContDiffBump` to glue
   the chart limits `v_inf c j ∘ Ψ_c c` into a global function `w_inf` that is `ContDiffAt ℝ 1`
   at every point of `closure (cylLeftHalf Ω a)`;
3. Identification of `w_inf`, `∇ w_inf`, and `D² w_inf` on the closure and interior, yielding
   pointwise convergence on `closure (cylLeftHalf Ω a)`, uniform `C²` convergence on every compact
   `K ⊆ cylLeftHalf Ω a`, the stationary PDE and Neumann boundary condition, the right-cap value
   `w_inf = 1`, and the global gradient bound `‖∇ w_inf x‖ ≤ C_grad` for `x₀ ≤ a - 1`.

## Main declarations

* `TauCeti.PDE.gilbargTrudinger_halfCylinderSchauder_compactness_proof`: invading half-cylinder
  `C²_loc` Schauder compactness and global gradient bound for classical slab stationary sequences.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal
open scoped RealInnerProductSpace

namespace TauCeti.PDE

open PDE.InteriorSchauder PDE.LocalSchauder PDE.SlabEstimates

section CompactnessTools

private lemma tendstoUniformlyOn_comp_strictMono {E F : Type*} [PseudoMetricSpace F]
    {g : ℕ → E → F} {G : E → F} {s : Set E} {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) (h : TendstoUniformlyOn g G atTop s) :
    TendstoUniformlyOn (fun m ↦ g (ρ m)) G atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h ε hε)
  exact Filter.eventually_atTop.2 ⟨N, fun m hm x hx ↦ hN (ρ m) (hm.trans (hρ.id_le m)) x hx⟩

private lemma tendstoUniformlyOn_of_shift {E F : Type*} [PseudoMetricSpace F]
    {g : ℕ → E → F} {G : E → F} {s : Set E} (K : ℕ)
    (h : TendstoUniformlyOn (fun m ↦ g (m + K)) G atTop s) :
    TendstoUniformlyOn g G atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h ε hε)
  refine Filter.eventually_atTop.2 ⟨N + K, fun m hm x hx ↦ ?_⟩
  have hsub : m - K + K = m := Nat.sub_add_cancel (by omega)
  simpa only [hsub] using hN (m - K) (by omega) x hx

private lemma exists_tendstoUniformlyOn_of_holderOnWith
    {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] [ProperSpace F]
    {c : E} {R M : ℝ} {K_h : ℝ≥0} {N₀ : ℕ} {g : ℕ → E → F}
    (hbdd : ∀ m ≥ N₀, ∀ x ∈ closedBall c R, ‖g m x‖ ≤ M)
    (hhol : ∀ m ≥ N₀, HolderOnWith K_h (1 / 2) (g m) (closedBall c R)) :
    ∃ (τ : ℕ → ℕ) (G : E → F),
      StrictMono τ ∧ TendstoUniformlyOn (fun m ↦ g (τ m)) G atTop (closedBall c R) := by
  classical
  let K := closedBall c R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall c R)
  have hcont : ∀ n : ℕ, Continuous (fun x : K ↦ g (n + N₀) x.1) := fun n ↦
    ((hhol (n + N₀) (Nat.le_add_left N₀ n)).continuousOn (by norm_num)).comp_continuous
      continuous_subtype_val fun x ↦ x.2
  let V (n : ℕ) : K →ᵇ F := BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ g (n + N₀) x.1, hcont n⟩
  have hEqui : Equicontinuous ((↑) : range V → K → F) := by
    apply Metric.equicontinuous_of_continuity_modulus
      (fun t : ℝ ↦ (K_h : ℝ) * t ^ (1 / 2 : ℝ))
    · have hc : Continuous (fun t : ℝ ↦ (K_h : ℝ) * t ^ (1 / 2 : ℝ)) :=
        continuous_const.mul (Real.continuous_rpow_const (by positivity))
      simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using hc.tendsto 0
    · intro x y q
      rcases q with ⟨_, n, rfl⟩
      change dist (g (n + N₀) x.1) (g (n + N₀) y.1) ≤ (K_h : ℝ) * dist x.1 y.1 ^ (1 / 2 : ℝ)
      simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        (hhol (n + N₀) (Nat.le_add_left N₀ n)).dist_le x.2 y.2
  have hCompact := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : F) (max M 0)) (isCompact_closedBall _ _) (range V)
    (fun q x hq ↦ by
      rcases hq with ⟨n, rfl⟩
      exact mem_closedBall_zero_iff.mpr
        ((hbdd (n + N₀) (Nat.le_add_left N₀ n) x.1 x.2).trans (le_max_left _ _))) hEqui
  obtain ⟨q, -, φ, hφ, hVlim⟩ := hCompact.tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  have hUnif : TendstoUniformly (fun n ↦ (V (φ n) : K → F)) q atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hVlim
  let G (x : E) : F := if hx : x ∈ K then q ⟨x, hx⟩ else 0
  have hUnifOn : TendstoUniformlyOn (fun n ↦ g (φ n + N₀)) G atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hGq : G ∘ ((↑) : K → E) = q := funext fun x ↦ by simp [G, x.2]
    rw [hGq]
    exact hUnif
  exact ⟨fun n ↦ φ n + N₀, G, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N₀, hUnifOn⟩

private theorem exists_diagonal_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hcomp : ∀ k {τ ρ : ℕ → ℕ}, StrictMono ρ → P k τ → P k (τ ∘ ρ))
    (hshift : ∀ k {τ : ℕ → ℕ} (K : ℕ), P k (fun n ↦ τ (n + K)) → P k τ)
    (hstep : ∀ k (τ : ℕ → ℕ), StrictMono τ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P k (τ ∘ ρ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k : ℕ, P k σ := by
  let chooseStep : ∀ k : ℕ, (τ : {f : ℕ → ℕ // StrictMono f}) →
      {ρ : ℕ → ℕ // StrictMono ρ ∧ P k (τ.1 ∘ ρ)} := fun k τ ↦
    ⟨Classical.choose (hstep k τ.1 τ.2), Classical.choose_spec (hstep k τ.1 τ.2)⟩
  let tower : ℕ → {f : ℕ → ℕ // StrictMono f} := fun n ↦
    Nat.recOn n
      (let s := chooseStep 0 ⟨id, strictMono_id⟩; ⟨s.1, s.2.1⟩)
      (fun k prev ↦ let s := chooseStep (k + 1) prev; ⟨prev.1 ∘ s.1, prev.2.comp s.2.1⟩)
  let stepFn (k : ℕ) : ℕ → ℕ := (chooseStep (k + 1) (tower k)).1
  have hstep_mono : ∀ k, StrictMono (stepFn k) := fun k ↦ (chooseStep (k + 1) (tower k)).2.1
  have htower_succ : ∀ k, (tower (k + 1)).1 = (tower k).1 ∘ stepFn k := fun _ ↦ rfl
  have htower_P : ∀ k, P k (tower k).1 := fun k ↦ by
    cases k with
    | zero => exact (chooseStep 0 ⟨id, strictMono_id⟩).2.2
    | succ k => exact (chooseStep (k + 1) (tower k)).2.2
  let trans : ℕ → ℕ → (ℕ → ℕ) := fun k m ↦
    Nat.recOn m id (fun j prev ↦ prev ∘ stepFn (k + j))
  have htrans_mono : ∀ k m, StrictMono (trans k m) := fun k m ↦ by
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hstep_mono (k + m))
  have htrans_eq : ∀ k m, (tower (k + m)).1 = (tower k).1 ∘ trans k m := fun k m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, htower_succ (k + m), ih]
      rfl
  let σ (n : ℕ) : ℕ := (tower n).1 n
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦ by
    change (tower n).1 n < (tower (n + 1)).1 (n + 1)
    rw [htower_succ n, Function.comp_apply]
    exact (tower n).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((hstep_mono n).id_le (n + 1)))
  refine ⟨σ, hσ_mono, fun k ↦ ?_⟩
  let ψ (m : ℕ) : ℕ := trans k m (m + k)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
    change trans k m (m + k) < trans k (m + 1) (m + 1 + k)
    change trans k m (m + k) < trans k m (stepFn (k + m) (m + 1 + k))
    have hle : m + 1 + k ≤ stepFn (k + m) (m + 1 + k) := (hstep_mono (k + m)).id_le (m + 1 + k)
    exact (htrans_mono k m) (by omega)
  have htail_eq : (fun m ↦ σ (m + k)) = (tower k).1 ∘ ψ := by
    funext m
    change (tower (m + k)).1 (m + k) = (tower k).1 (trans k m (m + k))
    rw [Nat.add_comm m k, htrans_eq k m, Function.comp_apply, Nat.add_comm k m]
  refine hshift k k ?_
  rw [htail_eq]
  exact hcomp k hψ_mono (htower_P k)

private lemma holderOnWith_half_of_grad_le {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin (d + 2))}
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {u : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hu_diff : ∀ x ∈ closedBall x₀ r, DifferentiableAt ℝ u x)
    (hgrad : ∀ x ∈ closedBall x₀ r, ‖∇ u x‖ ≤ B) :
    HolderOnWith (B * (2 * r) ^ (1 / 2 : ℝ)).toNNReal (1 / 2) u (closedBall x₀ r) := by
  have hC_nn : 0 ≤ B * (2 * r) ^ (1 / 2 : ℝ) := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hlip := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u)
    (C := B) (fun z hz ↦ hu_diff z hz)
    (fun z hz ↦ by rw [← norm_gradient_eq_norm_fderiv]; exact hgrad z hz) hy hx
  have hdist_le : dist x y ≤ 2 * r := by
    have h1 : dist x x₀ ≤ r := mem_closedBall.1 hx
    have h2 : dist y x₀ ≤ r := mem_closedBall.1 hy
    linarith [dist_triangle_right x y x₀]
  have hdist_half : dist x y ≤ (2 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
    have hsq : dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) = dist x y := by
      rw [← Real.rpow_add' dist_nonneg (by norm_num)]; norm_num
    calc dist x y = dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := hsq.symm
      _ ≤ (2 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by gcongr
  rw [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hC_nn]
  have h1 : |u x - u y| ≤ B * dist x y := by
    simpa [Real.norm_eq_abs, dist_eq_norm, norm_sub_rev] using hlip
  calc |u x - u y| ≤ B * dist x y := h1
    _ ≤ B * ((2 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdist_half hB
    _ = B * (2 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by ring

private lemma holderOnWith_fderiv_of_gradient {d : ℕ} {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {s : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (h : HolderOnWith K (1 / 2) (∇ u) s) :
    HolderOnWith K (1 / 2) (fderiv ℝ u) s := by
  intro x hx y hy
  have hed : edist (fderiv ℝ u x) (fderiv ℝ u y) = edist (∇ u x) (∇ u y) := by
    simpa only [gradient] using
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))).symm.edist_map
        (fderiv ℝ u x) (fderiv ℝ u y)).symm
  rw [hed]
  exact h x hx y hy

private lemma norm_gradient_sub_eq_norm_fderiv_sub {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖∇ u x - ∇ v x‖ = ‖fderiv ℝ u x - fderiv ℝ v x‖ := by
  have heq : ∇ u x - ∇ v x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))).symm
        (fderiv ℝ u x - fderiv ℝ v x) := by
    simp [gradient, map_sub]
  rw [heq, LinearIsometryEquiv.norm_map]

private lemma abs_hessianMatrix_sub_le {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (x : EuclideanSpace ℝ (Fin (d + 2)))
    (i j : Fin (d + 2)) :
    |hessianMatrix u x i j - hessianMatrix v x i j| ≤
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖ := by
  rw [hessianMatrix_apply, hessianMatrix_apply]
  let D := fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x
  have hsub : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp [D]
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
      ≤ ‖D (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖D‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖D‖ := by simp [EuclideanSpace.single, PiLp.norm_single]

end CompactnessTools

section PartitionsOfUnity

private lemma exists_cross_pou {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsCompact (closure Ω))
    {W : Fin N → Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hW_open : ∀ c, IsOpen (W c)) (hW_cov : closure Ω ⊆ ⋃ c, W c) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin (d + 1))))
      (α : Fin N → EuclideanSpace ℝ (Fin (d + 1)) → ℝ),
      IsOpen U ∧ closure Ω ⊆ U ∧
      (∀ c, ContDiffOn ℝ 1 (α c) U) ∧
      (∀ c, tsupport (α c) ⊆ W c) ∧
      (∀ p ∈ U, ∑ c : Fin N, α c p = 1) ∧
      (∀ c p, 0 ≤ α c p) := by
  classical
  have hball_ex : ∀ p : closure Ω, ∃ c : Fin N, ∃ r > 0, closedBall p.1 r ⊆ W c := fun p ↦ by
    have hp := hW_cov p.2
    rw [mem_iUnion] at hp
    rcases hp with ⟨c, hc⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hW_open c) p.1 hc
    exact ⟨c, δ / 2, by positivity,
      (closedBall_subset_ball (by linarith)).trans hball⟩
  choose c_p r_p hr_pos hcl_sub using hball_ex
  let b_p : ∀ p : closure Ω, ContDiffBump p.1 :=
    fun p ↦ ⟨r_p p / 2, r_p p, half_pos (hr_pos p), by linarith [hr_pos p]⟩
  have hcov_ball : closure Ω ⊆ ⋃ p : closure Ω, ball p.1 (r_p p / 2) := fun p hp ↦
    mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (half_pos (hr_pos ⟨p, hp⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : closure Ω ↦ ball p.1 (r_p p / 2))
    (fun _ ↦ isOpen_ball) hcov_ball
  let g : Fin N → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun c x ↦
    ∑ p ∈ s.filter (fun p ↦ c_p p = c), (b_p p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
  let S : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ ∑ c : Fin N, g c x
  have hg_cd : ∀ c, ContDiff ℝ 1 (g c) := fun c ↦
    ContDiff.sum fun p _ ↦ (b_p p).contDiff
  have hS_cd : ContDiff ℝ 1 S := ContDiff.sum fun c _ ↦ hg_cd c
  have hg_nn : ∀ c x, 0 ≤ g c x := fun c x ↦ Finset.sum_nonneg fun p _ ↦ (b_p p).nonneg
  have hS_nn : ∀ x, 0 ≤ S x := fun x ↦ Finset.sum_nonneg fun c _ ↦ hg_nn c x
  let U : Set (EuclideanSpace ℝ (Fin (d + 1))) := {x | 0 < S x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hS_cd.continuous
  have hΩ_sub : closure Ω ⊆ U := fun x hx ↦ by
    have hx' := hs hx
    simp only [mem_iUnion] at hx'
    rcases hx' with ⟨p, hps, hxp⟩
    have hb1 : (b_p p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x = 1 :=
      (b_p p).one_of_mem_closedBall (ball_subset_closedBall hxp)
    have hge1 : 1 ≤ g (c_p p) x := by
      rw [← hb1]
      exact Finset.single_le_sum (fun q _ ↦ (b_p q).nonneg) (Finset.mem_filter.2 ⟨hps, rfl⟩)
    have hSge : g (c_p p) x ≤ S x :=
      Finset.single_le_sum (fun c _ ↦ hg_nn c x) (Finset.mem_univ (c_p p))
    change 0 < S x
    linarith
  let α : Fin N → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun c x ↦ g c x / S x
  refine ⟨U, α, hU_open, hΩ_sub, ?_, ?_, ?_, ?_⟩
  · intro c
    exact (hg_cd c).contDiffOn.div hS_cd.contDiffOn fun x hx ↦ ne_of_gt hx
  · intro c
    have hsupp : Function.support (α c) ⊆ ⋃ p ∈ s.filter (fun p ↦ c_p p = c),
        closedBall p.1 (r_p p) := fun x hx ↦ by
      have hg_ne : g c x ≠ 0 := by
        intro h0; exact hx (by simp [α, h0])
      obtain ⟨p, hp, hbp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg_ne
      refine mem_biUnion hp ?_
      have hmem : x ∈ Function.support (b_p p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := hbp
      rw [(b_p p).support_eq] at hmem
      exact ball_subset_closedBall hmem
    have hclosed : IsClosed (⋃ p ∈ s.filter (fun p ↦ c_p p = c), closedBall p.1 (r_p p)) :=
      (s.filter (fun p ↦ c_p p = c)).finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_closedBall
    refine (closure_minimal hsupp hclosed).trans ?_
    refine iUnion₂_subset fun p hp ↦ ?_
    have hc : c_p p = c := (Finset.mem_filter.1 hp).2
    rw [← hc]
    exact hcl_sub p
  · intro p hp
    dsimp only [α]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hp)
  · intro c p
    exact div_nonneg (hg_nn c p) (hS_nn p)

private lemma exists_axial_pou (a h : ℝ) (hh : 0 < h) :
    ∃ β : ℕ → ℝ → ℝ,
      (∀ j, ContDiffOn ℝ 1 (β j) (Iio (a + 4 * h))) ∧
      (∀ j, tsupport (β j) ⊆
        if j = 0 then Ioo (a - 6 * h) (a + 6 * h)
        else Ioo (a - ((j : ℝ) + 4) * h) (a - ((j : ℝ) + 2) * h)) ∧
      (∀ t ∈ Iio (a + 4 * h), ∃ F : Finset ℕ, ∀ᶠ u in 𝓝 t,
        (∀ j ∉ F, β j u = 0) ∧ ∑ j ∈ F, β j u = 1) := by
  let b0 : ContDiffBump (a : ℝ) := ⟨4 * h, (11 / 2) * h, by positivity, by linarith⟩
  let z (j : ℕ) : ℝ := a - ((j : ℝ) + 3) * h
  let bj (j : ℕ) : ContDiffBump (z j) := ⟨(3 / 5) * h, (9 / 10) * h, by positivity, by linarith⟩
  let raw (j : ℕ) (t : ℝ) : ℝ := if j = 0 then (b0 : ℝ → ℝ) t else (bj j : ℝ → ℝ) t
  have hraw_cd : ∀ j, ContDiff ℝ 1 (raw j) := fun j ↦ by
    by_cases hj : j = 0
    · have : raw j = (b0 : ℝ → ℝ) := funext fun t ↦ by simp [raw, hj]
      rw [this]; exact b0.contDiff
    · have : raw j = (bj j : ℝ → ℝ) := funext fun t ↦ by simp [raw, hj]
      rw [this]; exact (bj j).contDiff
  have hraw_nn : ∀ j t, 0 ≤ raw j t := fun j t ↦ by
    dsimp only [raw]; split_ifs
    · exact b0.nonneg
    · exact (bj j).nonneg
  have hraw_vanish : ∀ t₀ : ℝ, ∃ M : ℕ, 0 < M ∧ ∀ u ∈ ball t₀ h, ∀ j ≥ M, raw j u = 0 :=
    fun t₀ ↦ by
      let M : ℕ := Nat.ceil (|a - t₀| / h) + 10
      refine ⟨M, by positivity, fun u hu j hj ↦ ?_⟩
      have hj0 : j ≠ 0 := by omega
      dsimp only [raw]; simp only [hj0, ↓reduceIte]
      refine (bj j).zero_of_le_dist ?_
      have hceil : |a - t₀| / h ≤ (M : ℝ) - 10 := by
        have h1 : |a - t₀| / h ≤ (Nat.ceil (|a - t₀| / h) : ℝ) := Nat.le_ceil _
        have hM : (M : ℝ) = (Nat.ceil (|a - t₀| / h) : ℝ) + 10 := by push_cast [M]; ring
        linarith
      have hle_j : |a - t₀| ≤ ((j : ℝ) - 10) * h := by
        have hjM : (M : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have h2 : |a - t₀| / h ≤ (j : ℝ) - 10 := hceil.trans (by linarith)
        exact (div_le_iff₀ hh).1 h2
      have hut : |u - t₀| < h := by simpa [Real.dist_eq] using mem_ball.1 hu
      rw [abs_lt] at hut
      have hat : a - t₀ ≤ |a - t₀| := le_abs_self _
      have hdiff : (9 / 10) * h ≤ u - z j := by
        dsimp only [z]
        nlinarith
      rw [Real.dist_eq]
      exact hdiff.trans (le_abs_self _)
  let S (t : ℝ) : ℝ := ∑' j : ℕ, raw j t
  have hS_loc : ∀ t₀ : ℝ, ∃ M : ℕ, 0 < M ∧
      ∀ u ∈ ball t₀ h, (∀ j ∉ Finset.range M, raw j u = 0) ∧
        S u = ∑ j ∈ Finset.range M, raw j u := fun t₀ ↦ by
    obtain ⟨M, hM, hv⟩ := hraw_vanish t₀
    refine ⟨M, hM, fun u hu ↦ ?_⟩
    have h0 : ∀ j ∉ Finset.range M, raw j u = 0 := fun j hj ↦
      hv u hu j (not_lt.1 (by simpa [Finset.mem_range] using hj))
    exact ⟨h0, tsum_eq_sum h0⟩
  have hS_cd : ContDiff ℝ 1 S := contDiff_iff_contDiffAt.2 fun t₀ ↦ by
    obtain ⟨M, -, hM⟩ := hS_loc t₀
    have hfin : ContDiffAt ℝ 1 (fun u ↦ ∑ j ∈ Finset.range M, raw j u) t₀ :=
      (ContDiff.sum fun j _ ↦ hraw_cd j).contDiffAt
    refine hfin.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hh)] with u hu
    exact (hM u hu).2
  have hS_pos : ∀ u ∈ Iio (a + 4 * h), 1 ≤ S u := fun u hu ↦ by
    obtain ⟨M, hM_pos, hM⟩ := hS_loc u
    have hu_self : u ∈ ball u h := mem_ball_self hh
    rw [(hM u hu_self).2]
    by_cases hge : a - 4 * h ≤ u
    · have hb1 : raw 0 u = 1 := by
        dsimp only [raw]; simp only [↓reduceIte]
        refine b0.one_of_mem_closedBall ?_
        rw [mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith, by linarith [mem_Iio.1 hu]⟩
      rw [← hb1]
      exact Finset.single_le_sum (fun j _ ↦ hraw_nn j u) (Finset.mem_range.2 hM_pos)
    · push Not at hge
      let s : ℝ := (a - u) / h
      have hs4 : 4 < s := (lt_div_iff₀ hh).2 (by linarith)
      let j : ℕ := Nat.floor (s - 5 / 2)
      have hj_pos : 1 ≤ j := Nat.le_floor (by linarith)
      have hj0 : j ≠ 0 := by omega
      have hj_le : (j : ℝ) ≤ s - 5 / 2 := Nat.floor_le (by linarith)
      have hj_gt : s - 5 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hbj1 : raw j u = 1 := by
        dsimp only [raw]; simp only [hj0, ↓reduceIte]
        refine (bj j).one_of_mem_closedBall ?_
        rw [mem_closedBall, Real.dist_eq, abs_le]
        have hs_eq : s * h = a - u := div_mul_cancel₀ _ hh.ne'
        dsimp only [z, bj]
        constructor <;> nlinarith
      have hj_mem : j ∈ Finset.range M := by
        by_contra hnot
        have h0 := (hM u hu_self).1 j hnot
        linarith
      rw [← hbj1]
      exact Finset.single_le_sum (fun i _ ↦ hraw_nn i u) hj_mem
  let β (j : ℕ) (t : ℝ) : ℝ := raw j t / S t
  refine ⟨β, ?_, ?_, ?_⟩
  · intro j
    exact (hraw_cd j).contDiffOn.div hS_cd.contDiffOn fun u hu ↦ by linarith [hS_pos u hu]
  · intro j
    have hsupp : Function.support (β j) ⊆ Function.support (raw j) := fun t ht ↦ by
      intro h0; exact ht (by simp [β, h0])
    refine (closure_mono hsupp).trans ?_
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      have heq : raw 0 = (b0 : ℝ → ℝ) := funext fun t ↦ by simp [raw]
      change tsupport (raw 0) ⊆ _
      rw [heq, b0.tsupport_eq]
      intro t ht
      rw [mem_closedBall, Real.dist_eq, abs_le] at ht
      dsimp only [b0] at ht
      exact ⟨by linarith, by linarith⟩
    · simp only [hj, ↓reduceIte]
      have heq : raw j = (bj j : ℝ → ℝ) := funext fun t ↦ by simp [raw, hj]
      change tsupport (raw j) ⊆ _
      rw [heq, (bj j).tsupport_eq]
      intro t ht
      rw [mem_closedBall, Real.dist_eq, abs_le] at ht
      dsimp only [z, bj] at ht
      exact ⟨by linarith, by linarith⟩
  · intro t ht
    obtain ⟨M, -, hM⟩ := hS_loc t
    refine ⟨Finset.range M, ?_⟩
    have hnhds : ball t h ∩ Iio (a + 4 * h) ∈ 𝓝 t :=
      (isOpen_ball.inter isOpen_Iio).mem_nhds ⟨mem_ball_self hh, ht⟩
    filter_upwards [hnhds] with u ⟨hub, hui⟩
    have hSu_pos : 0 < S u := by linarith [hS_pos u hui]
    refine ⟨fun j hj ↦ by simp [β, (hM u hub).1 j hj], ?_⟩
    dsimp only [β]
    rw [← Finset.sum_div, ← (hM u hub).2]
    exact div_self hSu_pos.ne'

end PartitionsOfUnity

section RationalInterior

private abbrev QBall (d : ℕ) := (Fin (d + 2) → ℚ) × ℚ

private def qCenter {d : ℕ} (q : QBall d) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 fun i ↦ (q.1 i : ℝ)

private def qRad {d : ℕ} (q : QBall d) : ℝ := (q.2 : ℝ)

private def IsGoodQBall {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) (a : ℝ)
    (q : QBall d) : Prop :=
  0 < qRad q ∧ ball (qCenter q) (3 * qRad q) ⊆ cylLeftHalf Ω a

private lemma isOpen_cylLeftHalf {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ_open : IsOpen Ω) (a : ℝ) : IsOpen (cylLeftHalf (n := d + 2) Ω a) := by
  rw [cylLeftHalf_def (n := d + 2)]
  exact isOpen_cylSlice hΩ_open isOpen_Iio

private lemma contDiff_axialCoord {d : ℕ} :
    ContDiff ℝ 1 (axialCoord (n := d + 2)) := by
  have h : (axialCoord (n := d + 2)) = Prod.snd ∘ (cylSplitEquiv (Nat.succ_pos (d + 1))) :=
    funext fun x ↦ by rw [Function.comp_apply, cylSplitEquiv_apply]
  rw [h]
  exact contDiff_snd.comp (cylSplitEquiv (Nat.succ_pos (d + 1))).contDiff

private lemma contDiff_cylCrossProj {d : ℕ} :
    ContDiff ℝ 1 (cylCrossProj (n := d + 2)) := by
  have h : (cylCrossProj (n := d + 2)) = Prod.fst ∘ (cylSplitEquiv (Nat.succ_pos (d + 1))) :=
    funext fun x ↦ by rw [Function.comp_apply, cylSplitEquiv_apply]
  rw [h]
  exact contDiff_fst.comp (cylSplitEquiv (Nat.succ_pos (d + 1))).contDiff

private lemma exists_goodQBall_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ_open : IsOpen Ω) (a : ℝ) {x : EuclideanSpace ℝ (Fin (d + 2))}
    (hx : x ∈ cylLeftHalf Ω a) :
    ∃ q : QBall d, IsGoodQBall Ω a q ∧ x ∈ ball (qCenter q) (qRad q) := by
  have hopen : IsOpen (cylLeftHalf (n := d + 2) Ω a) := isOpen_cylLeftHalf hΩ_open a
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen x hx
  obtain ⟨r_q, hr_pos, hr_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 5 by positivity)
  have hcoord : ∀ i : Fin (d + 2),
      ∃ c : ℚ, x i - (r_q : ℝ) / (2 * (d + 2 : ℝ)) < (c : ℝ) ∧
        (c : ℝ) < x i + (r_q : ℝ) / (2 * (d + 2 : ℝ)) := fun i ↦
    exists_rat_btwn (by
      have hpos : (0 : ℝ) < (r_q : ℝ) / (2 * (d + 2 : ℝ)) := by positivity
      linarith)
  choose c_q hc_lo hc_hi using hcoord
  let q : QBall d := (c_q, r_q)
  have hdist : dist x (qCenter q) < qRad q := by
    rw [dist_eq_norm]
    have hsq : ‖x - qCenter q‖ ^ 2 < (qRad q) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ i : Fin (d + 2),
          ((x - qCenter q) i) ^ 2 < ((r_q : ℝ) / (2 * (d + 2 : ℝ))) ^ 2 := fun i ↦ by
        have habs : |(x - qCenter q) i| < (r_q : ℝ) / (2 * (d + 2 : ℝ)) := by
          rw [PiLp.sub_apply, abs_lt]
          have hq : qCenter q i = (c_q i : ℝ) := rfl
          rw [hq]
          exact ⟨by linarith [hc_hi i], by linarith [hc_lo i]⟩
        rw [← sq_abs]
        exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
      have hsum_lt : ∑ i : Fin (d + 2), ((x - qCenter q) i) ^ 2 <
          ∑ _i : Fin (d + 2), ((r_q : ℝ) / (2 * (d + 2 : ℝ))) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
      have hsum_le : ∑ _i : Fin (d + 2), ((r_q : ℝ) / (2 * (d + 2 : ℝ))) ^ 2 ≤ (r_q : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd2 : (1 : ℝ) ≤ (d + 2 : ℝ) := by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
        have hr_sq : 0 ≤ (r_q : ℝ) ^ 2 := sq_nonneg _
        rw [div_pow, mul_pow]
        have hpos : (0 : ℝ) < 4 * (d + 2 : ℝ) ^ 2 := by positivity
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc', div_le_iff₀ hpos]
        push_cast
        have h4 : (d + 2 : ℝ) ≤ 4 * (d + 2 : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h4 hr_sq]
      exact hsum_lt.trans_le hsum_le
    exact (sq_lt_sq₀ (norm_nonneg _) hr_pos.le).1 hsq
  refine ⟨q, ⟨hr_pos, fun z hz ↦ hball (mem_ball.2 ?_)⟩, mem_ball.2 hdist⟩
  have h1 : dist z (qCenter q) < 3 * qRad q := mem_ball.1 hz
  have h2 : dist (qCenter q) x < qRad q := by rwa [dist_comm]
  have h3 : qRad q < δ / 5 := hr_lt
  linarith [dist_triangle z (qCenter q) x]

private lemma eq_of_agree_on_open_inter {d : ℕ} {F : Type*} [TopologicalSpace F] [T2Space F]
    {V W : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hV : IsOpen V)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (d + 2)) → F}
    {x : EuclideanSpace ℝ (Fin (d + 2))} (hxV : x ∈ V) (hxW : x ∈ closure W)
    (hg₁ : ContinuousAt g₁ x) (hg₂ : ContinuousAt g₂ x)
    (heq : ∀ z ∈ V ∩ W, g₁ z = g₂ z) : g₁ x = g₂ x := by
  have hxcl : x ∈ closure (V ∩ W) := by
    rw [inter_comm]
    exact hV.closure_inter ⟨hxW, hxV⟩
  have hne : (𝓝[V ∩ W] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have h1 : Tendsto g₁ (𝓝[V ∩ W] x) (𝓝 (g₁ x)) := hg₁.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g₂ (𝓝[V ∩ W] x) (𝓝 (g₂ x)) := hg₂.tendsto.mono_left nhdsWithin_le_nhds
  have h2' : Tendsto g₁ (𝓝[V ∩ W] x) (𝓝 (g₂ x)) :=
    h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (heq z hz).symm)
  exact tendsto_nhds_unique h1 h2'

end RationalInterior

/-- **Invading half-cylinder `C²_loc` Schauder compactness**: given a smooth connected
cross-section `Ω ⊆ ℝ^{n - 1}` (`n ≥ 2`), a `C¹` drift `k` with `‖k‖ + ‖Dk‖ ≤ M_k` on
`closure (cylDomain Ω)`, a `C¹` reaction `f` with `L_f`-Lipschitz derivative, and an invading
classical slab stationary sequence `(w_seq, R_seq)` on `cylSlab Ω (R_seq m) a`, there exist a
strictly increasing subsequence `σ`, a limit `w_inf`, and `C_grad > 0` such that `w_inf` is
continuous and `ContDiffAt ℝ 1` on `closure (cylLeftHalf Ω a)`, takes values in `[0, 1]` with
`w_inf = 1` on `{axialCoord x = a}`, solves `IsStationaryCylSol Ω (Set.Iio a) k f w_inf`,
obeys `‖∇ w_inf x‖ ≤ C_grad` for `axialCoord x ≤ a - 1`, and `w_seq ∘ σ` converges to `w_inf`
pointwise on `closure (cylLeftHalf Ω a)` and uniformly in `C²` on every compact
`K ⊆ cylLeftHalf Ω a`. -/
theorem gilbargTrudinger_halfCylinderSchauder_compactness_proof
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k : ℝ}
    (hk_cd : ContDiff ℝ 1 k)
    (hk_bdd : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ + ‖fderiv ℝ k x‖ ≤ M_k)
    {f : ℝ → ℝ} {L_f : NNReal} (hf_cd : ContDiff ℝ 1 f) (hf_lip : LipschitzWith L_f (deriv f))
    {a : ℝ} {R_seq : ℕ → ℝ} {w_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hseq : IsClassicalSlabStationarySeq Ω k f a R_seq w_seq) :
    ∃ (σ : ℕ → ℕ) (w_inf : EuclideanSpace ℝ (Fin n) → ℝ) (C_grad : ℝ),
      StrictMono σ ∧ 0 < C_grad ∧ ContinuousOn w_inf (closure (cylLeftHalf Ω a)) ∧
      (∀ x ∈ closure (cylLeftHalf Ω a), ContDiffAt ℝ 1 w_inf x) ∧
      (∀ x ∈ closure (cylLeftHalf Ω a), w_inf x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1) ∧
      IsStationaryCylSol Ω (Set.Iio a) k f w_inf ∧
      (∀ x ∈ closure (cylLeftHalf Ω a),
        Tendsto (fun m ↦ w_seq (σ m) x) atTop (𝓝 (w_inf x))) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ cylLeftHalf Ω a →
        ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ x ∈ K,
          |w_seq (σ m) x - w_inf x| + ‖gradient (w_seq (σ m)) x - gradient w_inf x‖ +
            (∑ i : Fin n, ∑ j : Fin n,
              |hessianMatrix (w_seq (σ m)) x i j - hessianMatrix w_inf x i j|) < ε) ∧
      ∀ x ∈ closure (cylDomain Ω), axialCoord x ≤ a - 1 → ‖gradient w_inf x‖ ≤ C_grad := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hR_lt, hR_bot, hsols⟩ := isClassicalSlabStationarySeq_iff.1 hseq
  -- Step 1: Global bounds on `k`, `f`, `deriv f`, and the countable boundary-flattening atlas.
  have hM_k : 0 ≤ M_k := by
    obtain ⟨p₀, hp₀⟩ := hΩ.nonempty
    let x₀ : EuclideanSpace ℝ (Fin (d + 2)) := cylCoordInsert p₀ (0 : ℝ)
    have hx₀ : x₀ ∈ closure (cylDomain Ω) := by
      rw [closure_cylDomain (Nat.succ_pos _), Set.mem_preimage,
        cylCrossProj_cylCoordInsert (Nat.succ_pos _)]
      exact subset_closure hp₀
    have h := hk_bdd x₀ hx₀
    linarith [norm_nonneg (k x₀), norm_nonneg (fderiv ℝ k x₀)]
  have hk_norm : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k := fun x hx ↦ by
    linarith [hk_bdd x hx, norm_nonneg (fderiv ℝ k x)]
  have hk_fderiv : ∀ x ∈ closure (cylDomain Ω), ‖fderiv ℝ k x‖ ≤ M_k := fun x hx ↦ by
    linarith [hk_bdd x hx, norm_nonneg (k x)]
  obtain ⟨M_f0, hM_f0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf_cd.continuous.continuousOn
  let M_f : ℝ := max M_f0 0
  have hM_f : 0 ≤ M_f := le_max_right _ _
  have hf_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M_f := fun t ht ↦
    (show |f t| ≤ M_f0 by simpa [Real.norm_eq_abs] using hM_f0 t ht).trans (le_max_left _ _)
  let L_f0 : ℝ := |deriv f 0| + (L_f : ℝ)
  have hL_f0 : 0 ≤ L_f0 := add_nonneg (abs_nonneg _) L_f.coe_nonneg
  have hf_lip0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ L_f0 * |s - t| :=
    fun s hs t ht ↦ by
      have hderiv_le : ∀ z ∈ Icc (0 : ℝ) 1, ‖deriv f z‖ ≤ L_f0 := fun z hz ↦ by
        have hd := hf_lip.dist_le_mul z 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hz.1] at hd
        have htri : |deriv f z| ≤ |deriv f 0| + |deriv f z - deriv f 0| := by
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
            abs_add_le (deriv f 0) (deriv f z - deriv f 0)
        rw [Real.norm_eq_abs]
        nlinarith [hz.2, L_f.coe_nonneg]
      have hlip := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := f) (C := L_f0)
        (fun z _ ↦ hf_cd.differentiable one_ne_zero z) hderiv_le ht hs
      simpa [Real.norm_eq_abs, abs_sub_comm] using hlip
  obtain ⟨C_grad, N, W_cross, h_step, Ψ_c, y_ck, R_ck, ext_ck, M_ck, B_ck, hC_grad_pos,
      hglobal_grad, hW_prop, hW_cov, hΨ_cd, hRB_pos, hΨ_maps, hchart⟩ :=
    exists_slab_grad_bound_and_atlas hΩ hk_cd hk_bdd hf_cd hseq
  let I_ck (c : Fin N) (j : ℕ) : Set ℝ :=
    if j = 0 then Ioo (a - 6 * h_step c) (a + 6 * h_step c)
    else Ioo (a - ((j : ℝ) + 4) * h_step c) (a - ((j : ℝ) + 2) * h_step c)
  let V_ck (c : Fin N) (j : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
    {x | cylCrossProj x ∈ W_cross c ∧ axialCoord x ∈ I_ck c j}
  have hV_open : ∀ c j, IsOpen (V_ck c j) := fun c j ↦ by
    have hI_open : IsOpen (I_ck c j) := by dsimp only [I_ck]; split_ifs <;> exact isOpen_Ioo
    exact ((hW_prop c).1.preimage continuous_cylCrossProj).inter
      (hI_open.preimage continuous_axialCoord)
  -- Step 2: Uniform `C^{2,1/2}` bounds on every good rational interior ball.
  have hQ_bounds : ∀ q : QBall d, IsGoodQBall Ω a q →
      ∃ (M_q : ℕ) (B₁ M₂ : ℝ) (K₂ : ℝ≥0), 0 < B₁ ∧ 0 ≤ M₂ ∧
        ∀ m ≥ M_q,
          ball (qCenter q) (3 * qRad q) ⊆ cylSlab Ω (R_seq m) a ∧
          (∀ x ∈ closedBall (qCenter q) (qRad q), |w_seq m x| ≤ 1) ∧
          (∀ x ∈ closedBall (qCenter q) (qRad q), ‖∇ (w_seq m) x‖ ≤ B₁) ∧
          HolderOnWith B₁.toNNReal (1 / 2) (∇ (w_seq m)) (closedBall (qCenter q) (qRad q)) ∧
          (∀ x ∈ closedBall (qCenter q) (qRad q), ‖fderiv ℝ (fderiv ℝ (w_seq m)) x‖ ≤ M₂) ∧
          HolderOnWith K₂ (1 / 2) (fderiv ℝ (fderiv ℝ (w_seq m)))
            (closedBall (qCenter q) (qRad q)) := by
    intro q ⟨hrq, hq_sub⟩
    obtain ⟨M_q, hM_q⟩ := Filter.eventually_atTop.1
      (hR_bot.eventually (Filter.eventually_lt_atBot (axialCoord (qCenter q) - 3 * qRad q)))
    obtain ⟨B₁, hB₁, hint1⟩ := exists_interior_c1Half_ball (d := d) hM_k hM_f
      (show 0 < 3 * qRad q by positivity)
    obtain ⟨M₂, K₂, hM₂, hint2⟩ := exists_interior_c2Half_ball_bounds (d := d)
      (x₀ := qCenter q) (r := qRad q) hrq hM_k hM_f hL_f0 hB₁.le (K_g := B₁.toNNReal)
    refine ⟨M_q, B₁, M₂, K₂, hB₁, hM₂, fun m hm ↦ ?_⟩
    have hsub_slab : ball (qCenter q) (3 * qRad q) ⊆ cylSlab Ω (R_seq m) a := fun x hx ↦ by
      have hleft := hq_sub hx
      rw [cylLeftHalf_def (n := d + 2), cylSlice_def] at hleft
      rw [cylSlab_def (n := d + 2), cylSlice_def]
      have hd : |axialCoord x - axialCoord (qCenter q)| < 3 * qRad q :=
        (abs_axialCoord_sub_le_dist x (qCenter q)).trans_lt (mem_ball.1 hx)
      rw [abs_lt] at hd
      exact ⟨hleft.1, by linarith [hM_q m hm], hleft.2⟩
    have hsub_2 : ball (qCenter q) (2 * qRad q) ⊆ ball (qCenter q) (3 * qRad q) :=
      ball_subset_ball (by linarith)
    have hsub_c32 : closedBall (qCenter q) (qRad q) ⊆ closedBall (qCenter q) (3 * qRad q / 2) :=
      closedBall_subset_closedBall (by linarith)
    have hsub_c3 : closedBall (qCenter q) (qRad q) ⊆ ball (qCenter q) (3 * qRad q) :=
      closedBall_subset_ball (by linarith)
    obtain ⟨hw2, -, hpde, -⟩ := isStationaryCylSol_iff.1 (hsols m).2.2.2.2
    have hw_cd3 : ContDiffOn ℝ 2 (w_seq m) (ball (qCenter q) (3 * qRad q)) := fun x hx ↦
      (hw2 x ((cylSlab_def (n := d + 2) Ω (R_seq m) a) ▸ hsub_slab hx)).contDiffWithinAt
    have hw_mem3 : ∀ x ∈ ball (qCenter q) (3 * qRad q), w_seq m x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
      (hsols m).2.2.1 x (subset_closure (hsub_slab hx))
    have hpde3 : ∀ x ∈ ball (qCenter q) (3 * qRad q),
        stationaryDriftOp k (w_seq m) x = f (w_seq m x) := fun x hx ↦
      hpde x ((cylSlab_def (n := d + 2) Ω (R_seq m) a) ▸ hsub_slab hx)
    have hcl3 : ∀ x ∈ ball (qCenter q) (3 * qRad q), x ∈ closure (cylDomain Ω) := fun x hx ↦
      subset_closure (mem_cylSlab_iff.1 (hsub_slab hx)).1
    have h1 := hint1 (qCenter q) hw_cd3 hw_mem3 hpde3 hk_cd.continuous.continuousOn
      (fun x hx ↦ hk_norm x (hcl3 x hx)) hf_cd.continuous.continuousOn hf_bdd
    have h2 := hint2 (hw_cd3.mono hsub_2) (fun x hx ↦ hw_mem3 x (hsub_2 hx))
      (fun x hx ↦ hpde3 x (hsub_2 hx)) hk_cd.contDiffOn
      (fun x hx ↦ hk_norm x (hcl3 x (hsub_2 hx)))
      (fun x hx ↦ hk_fderiv x (hcl3 x (hsub_2 hx))) hf_bdd hf_lip0 h1.1 h1.2
    refine ⟨hsub_slab, fun x hx ↦ ?_, fun x hx ↦ h1.1 x (hsub_c32 hx),
      h1.2.mono hsub_c32, h2.2, h2.1⟩
    have hm' := hw_mem3 x (hsub_c3 hx)
    exact abs_le.2 ⟨by linarith [hm'.1], hm'.2⟩
  -- Step 3: Diagonal subsequence extraction across all charts `(Fin N × ℕ)` and rational balls.
  let Task := (Fin N × ℕ) ⊕ QBall d
  have hTask_ne : Nonempty Task := ⟨Sum.inr ((fun _ ↦ 0), 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Task
  let P_task : Task → (ℕ → ℕ) → Prop := fun t τ ↦
    match t with
    | Sum.inl (c, j) =>
        ∃ (v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
          (dv : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ),
          TendstoUniformlyOn (fun m ↦ ext_ck c j (τ m)) v atTop
            (closedBall (y_ck c j) (R_ck c j / 2)) ∧
          TendstoUniformlyOn (fun m ↦ fderiv ℝ (ext_ck c j (τ m))) dv atTop
            (closedBall (y_ck c j) (R_ck c j / 2))
    | Sum.inr q =>
        IsGoodQBall Ω a q →
          ∃ (u : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
            (g : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ)
            (h : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ]
              EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ),
            TendstoUniformlyOn (fun m ↦ w_seq (τ m)) u atTop (closedBall (qCenter q) (qRad q)) ∧
            TendstoUniformlyOn (fun m ↦ fderiv ℝ (w_seq (τ m))) g atTop
              (closedBall (qCenter q) (qRad q)) ∧
            TendstoUniformlyOn (fun m ↦ fderiv ℝ (fderiv ℝ (w_seq (τ m)))) h atTop
              (closedBall (qCenter q) (qRad q))
  have hP_comp : ∀ k {τ ρ : ℕ → ℕ}, StrictMono ρ → P_task (enum k) τ →
      P_task (enum k) (τ ∘ ρ) := fun k {τ ρ} hρ hP ↦ by
    dsimp only [P_task] at hP ⊢
    generalize enum k = t at hP ⊢
    cases t with
    | inl cj =>
      rcases hP with ⟨v, dv, hv, hdv⟩
      exact ⟨v, dv,
        tendstoUniformlyOn_comp_strictMono (g := fun m ↦ ext_ck cj.1 cj.2 (τ m)) hρ hv,
        tendstoUniformlyOn_comp_strictMono
          (g := fun m ↦ fderiv ℝ (ext_ck cj.1 cj.2 (τ m))) hρ hdv⟩
    | inr q =>
      intro hq
      rcases hP hq with ⟨u, g, h, hu, hg, hh⟩
      exact ⟨u, g, h,
        tendstoUniformlyOn_comp_strictMono (g := fun m ↦ w_seq (τ m)) hρ hu,
        tendstoUniformlyOn_comp_strictMono (g := fun m ↦ fderiv ℝ (w_seq (τ m))) hρ hg,
        tendstoUniformlyOn_comp_strictMono
          (g := fun m ↦ fderiv ℝ (fderiv ℝ (w_seq (τ m)))) hρ hh⟩
  have hP_shift : ∀ k {τ : ℕ → ℕ} (K : ℕ), P_task (enum k) (fun m ↦ τ (m + K)) →
      P_task (enum k) τ := fun k {τ} K hP ↦ by
    dsimp only [P_task] at hP ⊢
    generalize enum k = t at hP ⊢
    cases t with
    | inl cj =>
      rcases hP with ⟨v, dv, hv, hdv⟩
      exact ⟨v, dv, tendstoUniformlyOn_of_shift K hv, tendstoUniformlyOn_of_shift K hdv⟩
    | inr q =>
      intro hq
      rcases hP hq with ⟨u, g, h, hu, hg, hh⟩
      exact ⟨u, g, h, tendstoUniformlyOn_of_shift K hu, tendstoUniformlyOn_of_shift K hg,
        tendstoUniformlyOn_of_shift K hh⟩
  have hP_step : ∀ k (τ : ℕ → ℕ), StrictMono τ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P_task (enum k) (τ ∘ ρ) := fun k τ hτ ↦ by
    dsimp only [P_task]
    cases h : enum k with
    | inl cj =>
      rcases cj with ⟨c, j⟩
      have hR2 : 0 < R_ck c j / 2 := by linarith [(hRB_pos c j).1]
      have hB_nn : 0 ≤ B_ck c j := (hRB_pos c j).2.le
      have hsub_c : closedBall (y_ck c j) (R_ck c j / 2) ⊆ ball (y_ck c j) (R_ck c j) :=
        closedBall_subset_ball (by linarith [(hRB_pos c j).1])
      obtain ⟨ρ₁, v, hρ₁, hv⟩ := exists_tendstoUniformlyOn_of_holderOnWith
        (c := y_ck c j) (R := R_ck c j / 2) (M := 2)
        (K_h := (B_ck c j * (2 * (R_ck c j / 2)) ^ (1 / 2 : ℝ)).toNNReal)
        (N₀ := M_ck c j) (g := fun m ↦ ext_ck c j (τ m))
        (fun m hm y hy ↦ by
          have hc := hchart c j (τ m) (hm.trans (hτ.id_le m))
          simpa [Real.norm_eq_abs] using hc.2.1 y (hsub_c hy))
        (fun m hm ↦ by
          have hc := hchart c j (τ m) (hm.trans (hτ.id_le m))
          exact holderOnWith_half_of_grad_le hR2 hB_nn
            (fun y hy ↦ (hc.1.contDiffAt (isOpen_ball.mem_nhds (hsub_c hy))).differentiableAt
              one_ne_zero) hc.2.2.1)
      obtain ⟨ρ₂, dv, hρ₂, hdv⟩ := exists_tendstoUniformlyOn_of_holderOnWith
        (c := y_ck c j) (R := R_ck c j / 2) (M := B_ck c j) (K_h := (B_ck c j).toNNReal)
        (N₀ := M_ck c j) (g := fun m ↦ fderiv ℝ (ext_ck c j (τ (ρ₁ m))))
        (fun m hm y hy ↦ by
          have hc := hchart c j (τ (ρ₁ m))
            (hm.trans ((hρ₁.id_le m).trans (hτ.id_le (ρ₁ m))))
          rw [← norm_gradient_eq_norm_fderiv]
          exact hc.2.2.1 y hy)
        (fun m hm ↦ by
          have hc := hchart c j (τ (ρ₁ m))
            (hm.trans ((hρ₁.id_le m).trans (hτ.id_le (ρ₁ m))))
          exact holderOnWith_fderiv_of_gradient hc.2.2.2.1)
      exact ⟨ρ₁ ∘ ρ₂, hρ₁.comp hρ₂, v, dv,
        tendstoUniformlyOn_comp_strictMono (g := fun m ↦ ext_ck c j (τ (ρ₁ m))) hρ₂ hv, hdv⟩
    | inr q =>
      by_cases hq : IsGoodQBall Ω a q
      · obtain ⟨M_q, B₁, M₂, K₂, hB₁, hM₂, hqb⟩ := hQ_bounds q hq
        have hsub_c : closedBall (qCenter q) (qRad q) ⊆ ball (qCenter q) (3 * qRad q) :=
          closedBall_subset_ball (by linarith [hq.1])
        obtain ⟨ρ₁, u, hρ₁, hu⟩ := exists_tendstoUniformlyOn_of_holderOnWith
          (c := qCenter q) (R := qRad q) (M := 1)
          (K_h := (B₁ * (2 * qRad q) ^ (1 / 2 : ℝ)).toNNReal)
          (N₀ := M_q) (g := fun m ↦ w_seq (τ m))
          (fun m hm x hx ↦ by
            have hb := hqb (τ m) (hm.trans (hτ.id_le m))
            simpa [Real.norm_eq_abs] using hb.2.1 x hx)
          (fun m hm ↦ by
            have hb := hqb (τ m) (hm.trans (hτ.id_le m))
            obtain ⟨hw2, -, -, -⟩ := isStationaryCylSol_iff.1 (hsols (τ m)).2.2.2.2
            exact holderOnWith_half_of_grad_le hq.1 hB₁.le
              (fun x hx ↦ (hw2 x ((cylSlab_def (n := d + 2) Ω (R_seq (τ m)) a) ▸
                hb.1 (hsub_c hx))).differentiableAt (by norm_num))
              hb.2.2.1)
        obtain ⟨ρ₂, g, hρ₂, hg⟩ := exists_tendstoUniformlyOn_of_holderOnWith
          (c := qCenter q) (R := qRad q) (M := B₁) (K_h := B₁.toNNReal)
          (N₀ := M_q) (g := fun m ↦ fderiv ℝ (w_seq (τ (ρ₁ m))))
          (fun m hm x hx ↦ by
            have hb := hqb (τ (ρ₁ m)) (hm.trans ((hρ₁.id_le m).trans (hτ.id_le (ρ₁ m))))
            rw [← norm_gradient_eq_norm_fderiv]
            exact hb.2.2.1 x hx)
          (fun m hm ↦ by
            have hb := hqb (τ (ρ₁ m)) (hm.trans ((hρ₁.id_le m).trans (hτ.id_le (ρ₁ m))))
            exact holderOnWith_fderiv_of_gradient hb.2.2.2.1)
        obtain ⟨ρ₃, hh_lim, hρ₃, hh⟩ := exists_tendstoUniformlyOn_of_holderOnWith
          (c := qCenter q) (R := qRad q) (M := M₂) (K_h := K₂)
          (N₀ := M_q) (g := fun m ↦ fderiv ℝ (fderiv ℝ (w_seq (τ (ρ₁ (ρ₂ m))))))
          (fun m hm x hx ↦ by
            have hb := hqb (τ (ρ₁ (ρ₂ m)))
              (hm.trans ((hρ₂.id_le m).trans ((hρ₁.id_le _).trans (hτ.id_le _))))
            exact hb.2.2.2.2.1 x hx)
          (fun m hm ↦ by
            have hb := hqb (τ (ρ₁ (ρ₂ m)))
              (hm.trans ((hρ₂.id_le m).trans ((hρ₁.id_le _).trans (hτ.id_le _))))
            exact hb.2.2.2.2.2)
        exact ⟨ρ₁ ∘ ρ₂ ∘ ρ₃, hρ₁.comp (hρ₂.comp hρ₃), fun _ ↦
          ⟨u, g, hh_lim,
            tendstoUniformlyOn_comp_strictMono (g := fun m ↦ w_seq (τ (ρ₁ m)))
              (hρ₂.comp hρ₃) hu,
            tendstoUniformlyOn_comp_strictMono
              (g := fun m ↦ fderiv ℝ (w_seq (τ (ρ₁ (ρ₂ m))))) hρ₃ hg, hh⟩⟩
      · exact ⟨id, strictMono_id, fun hq' ↦ absurd hq' hq⟩
  obtain ⟨σ, hσ_mono, hσ_P⟩ :=
    exists_diagonal_subseq (fun k τ ↦ P_task (enum k) τ) hP_comp hP_shift hP_step
  -- Extract chart limits `v_inf c j` with `C¹` regularity on `ball (y_ck c j) (R_ck c j / 2)`.
  have hchart_lim_ex : ∀ c : Fin N, ∀ j : ℕ,
      ∃ v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ,
        ContDiffOn ℝ 1 v (ball (y_ck c j) (R_ck c j / 2)) ∧
        TendstoUniformlyOn (fun m ↦ ext_ck c j (σ m)) v atTop
          (closedBall (y_ck c j) (R_ck c j / 2)) ∧
        ∀ y ∈ ball (y_ck c j) (R_ck c j / 2),
          Tendsto (fun m ↦ fderiv ℝ (ext_ck c j (σ m)) y) atTop (𝓝 (fderiv ℝ v y)) := fun c j ↦ by
    obtain ⟨k, hk⟩ := henum (Sum.inl (c, j))
    have hP := hσ_P k
    rw [hk] at hP
    rcases hP with ⟨v, dv, hv_unif, hdv_unif⟩
    have hball_sub : ball (y_ck c j) (R_ck c j / 2) ⊆ closedBall (y_ck c j) (R_ck c j / 2) :=
      ball_subset_closedBall
    have hball_full : ball (y_ck c j) (R_ck c j / 2) ⊆ ball (y_ck c j) (R_ck c j) :=
      ball_subset_ball (by linarith [(hRB_pos c j).1])
    have hev_diff : ∀ᶠ m in atTop,
        DifferentiableOn ℝ (ext_ck c j (σ m)) (ball (y_ck c j) (R_ck c j / 2)) :=
      Filter.eventually_atTop.2 ⟨M_ck c j, fun m hm ↦
        ((hchart c j (σ m) (hm.trans (hσ_mono.id_le m))).1.differentiableOn one_ne_zero).mono
          hball_full⟩
    have hev_hol : ∀ᶠ m in atTop,
        HolderOnWith (B_ck c j).toNNReal (1 / 2) (fderiv ℝ (ext_ck c j (σ m)))
          (ball (y_ck c j) (R_ck c j / 2)) :=
      Filter.eventually_atTop.2 ⟨M_ck c j, fun m hm ↦
        (holderOnWith_fderiv_of_gradient
          (hchart c j (σ m) (hm.trans (hσ_mono.id_le m))).2.2.2.1).mono hball_sub⟩
    have hloc : TendstoLocallyUniformlyOn (fun m ↦ ext_ck c j (σ m)) v atTop
        (ball (y_ck c j) (R_ck c j / 2)) :=
      (hv_unif.mono hball_sub).tendstoLocallyUniformlyOn
    obtain ⟨hv_cd, -⟩ := contDiffOn_one_and_holderOnWith_fderiv_of_tendstoLocallyUniformlyOn
      (by norm_num : (0 : ℝ≥0) < 1 / 2) isOpen_ball hev_diff hloc hev_hol
    refine ⟨v, hv_cd, hv_unif, fun y hy ↦ ?_⟩
    exact tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith
      (by norm_num : (0 : ℝ≥0) < 1 / 2) isOpen_ball hev_diff hloc hev_hol hy
  choose v_inf hv_cd hv_unif hv_fderiv using hchart_lim_ex
  -- Step 4: Smooth product partition of unity and glued limit `w_inf`.
  obtain ⟨U_cross, α, hU_open, hΩ_sub_U, hα_cd, hα_supp, hα_sum, -⟩ :=
    exists_cross_pou hΩ.isBounded.isCompact_closure (fun c ↦ (hW_prop c).1) hW_cov
  have hβ_ex : ∀ c : Fin N, ∃ β : ℕ → ℝ → ℝ,
      (∀ j, ContDiffOn ℝ 1 (β j) (Iio (a + 4 * h_step c))) ∧
      (∀ j, tsupport (β j) ⊆ I_ck c j) ∧
      (∀ t ∈ Iio (a + 4 * h_step c), ∃ F : Finset ℕ, ∀ᶠ u in 𝓝 t,
        (∀ j ∉ F, β j u = 0) ∧ ∑ j ∈ F, β j u = 1) :=
    fun c ↦ exists_axial_pou a (h_step c) (hW_prop c).2
  choose β hβ_cd hβ_supp hβ_loc using hβ_ex
  let w_inf (x : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
    ∑ c : Fin N, α c (cylCrossProj x) *
      ∑' j : ℕ, β c j (axialCoord x) * v_inf c j (Ψ_c c x)
  -- Local `C¹` regularity of `w_inf` at every point of `closure (cylLeftHalf Ω a)`.
  have hw_inf_cd1 : ∀ x ∈ closure (cylLeftHalf Ω a), ContDiffAt ℝ 1 w_inf x := fun x hx ↦ by
    rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a, closure_cylDomain (Nat.succ_pos _)] at hx
    have hcp_U : cylCrossProj x ∈ U_cross := hΩ_sub_U hx.1
    have hF_ex : ∀ c : Fin N, ∃ F : Finset ℕ, ∀ᶠ u in 𝓝 (axialCoord x),
        (∀ j ∉ F, β c j u = 0) ∧ ∑ j ∈ F, β c j u = 1 := fun c ↦
      hβ_loc c (axialCoord x) (mem_Iio.2 (by linarith [hx.2, (hW_prop c).2]))
    choose F hF using hF_ex
    have hcont_ax : ContinuousAt (axialCoord : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) x :=
      continuous_axialCoord.continuousAt
    have hcont_cp : ContinuousAt (cylCrossProj : EuclideanSpace ℝ (Fin (d + 2)) →
        EuclideanSpace ℝ (Fin (d + 1))) x := continuous_cylCrossProj.continuousAt
    have hterm_cd : ∀ c : Fin N,
        ContDiffAt ℝ 1 (fun z ↦ α c (cylCrossProj z) *
          ∑' j : ℕ, β c j (axialCoord z) * v_inf c j (Ψ_c c z)) x := fun c ↦ by
      have hev_tsum : (fun z ↦ α c (cylCrossProj z) *
            ∑' j : ℕ, β c j (axialCoord z) * v_inf c j (Ψ_c c z)) =ᶠ[𝓝 x]
          (fun z ↦ ∑ j ∈ F c, α c (cylCrossProj z) *
            (β c j (axialCoord z) * v_inf c j (Ψ_c c z))) := by
        filter_upwards [hcont_ax.eventually (hF c)] with z hz
        rw [tsum_eq_sum (s := F c) (fun j hj ↦ by rw [hz.1 j hj, zero_mul]), Finset.mul_sum]
      refine (ContDiffAt.sum fun j _ ↦ ?_).congr_of_eventuallyEq hev_tsum
      by_cases hcp_W : cylCrossProj x ∈ W_cross c
      · by_cases hax_I : axialCoord x ∈ I_ck c j
        · have hxV : x ∈ V_ck c j := ⟨hcp_W, hax_I⟩
          have hα_at : ContDiffAt ℝ 1 (fun z ↦ α c (cylCrossProj z)) x :=
            ((hα_cd c).contDiffAt (hU_open.mem_nhds hcp_U)).comp x
              (contDiff_cylCrossProj.contDiffAt)
          have hβ_at : ContDiffAt ℝ 1 (fun z ↦ β c j (axialCoord z)) x :=
            ((hβ_cd c j).contDiffAt (isOpen_Iio.mem_nhds
              (mem_Iio.2 (by linarith [hx.2, (hW_prop c).2])))).comp x
              contDiff_axialCoord.contDiffAt
          have hΨ_at : ContDiffAt ℝ 1 (Ψ_c c) x :=
            ((hΨ_cd c).of_le one_le_two).contDiffAt
              (((hW_prop c).1.preimage continuous_cylCrossProj).mem_nhds hcp_W)
          have hv_at : ContDiffAt ℝ 1 (v_inf c j) (Ψ_c c x) :=
            (hv_cd c j).contDiffAt (isOpen_ball.mem_nhds (hΨ_maps c j hxV))
          exact hα_at.mul (hβ_at.mul (hv_at.comp x hΨ_at))
        · have hnot_ts : axialCoord x ∉ tsupport (β c j) := fun h ↦ hax_I (hβ_supp c j h)
          rw [notMem_tsupport_iff_eventuallyEq] at hnot_ts
          have hev0 : (fun z ↦ α c (cylCrossProj z) *
              (β c j (axialCoord z) * v_inf c j (Ψ_c c z))) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hcont_ax.eventually hnot_ts] with z hz
            have hz' : β c j (axialCoord z) = 0 := hz
            rw [hz', zero_mul, mul_zero]; rfl
          exact contDiffAt_const.congr_of_eventuallyEq hev0
      · have hnot_ts : cylCrossProj x ∉ tsupport (α c) := fun h ↦ hcp_W (hα_supp c h)
        rw [notMem_tsupport_iff_eventuallyEq] at hnot_ts
        have hev0 : (fun z ↦ α c (cylCrossProj z) *
            (β c j (axialCoord z) * v_inf c j (Ψ_c c z))) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hcont_cp.eventually hnot_ts] with z hz
          have hz' : α c (cylCrossProj z) = 0 := hz
          rw [hz', zero_mul]; rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev0
    exact ContDiffAt.sum fun c _ ↦ hterm_cd c
  -- Step 5: Pointwise convergence `w_seq (σ m) x → w_inf x` on `closure (cylLeftHalf Ω a)`.
  have hw_chart_tendsto : ∀ c j, ∀ x ∈ V_ck c j ∩ closure (cylLeftHalf Ω a),
      Tendsto (fun m ↦ w_seq (σ m) x) atTop (𝓝 (v_inf c j (Ψ_c c x))) := fun c j x hx ↦ by
    have ht : Tendsto (fun m ↦ ext_ck c j (σ m) (Ψ_c c x)) atTop (𝓝 (v_inf c j (Ψ_c c x))) :=
      (hv_unif c j).tendsto_at (ball_subset_closedBall (hΨ_maps c j hx.1))
    refine ht.congr' (Filter.eventually_atTop.2 ⟨M_ck c j, fun m hm ↦ ?_⟩)
    exact (hchart c j (σ m) (hm.trans (hσ_mono.id_le m))).2.2.2.2 x hx
  have hw_pointwise : ∀ x ∈ closure (cylLeftHalf Ω a),
      Tendsto (fun m ↦ w_seq (σ m) x) atTop (𝓝 (w_inf x)) := fun x hx ↦ by
    have hx' := hx
    rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a, closure_cylDomain (Nat.succ_pos _)] at hx'
    have hcp_U : cylCrossProj x ∈ U_cross := hΩ_sub_U hx'.1
    have hF_ex : ∀ c : Fin N, ∃ F : Finset ℕ,
        (∀ j ∉ F, β c j (axialCoord x) = 0) ∧ ∑ j ∈ F, β c j (axialCoord x) = 1 := fun c ↦ by
      obtain ⟨F, hF⟩ := hβ_loc c (axialCoord x) (mem_Iio.2 (by linarith [hx'.2, (hW_prop c).2]))
      exact ⟨F, hF.self_of_nhds⟩
    choose F hF0 hF1 using hF_ex
    obtain ⟨c₀, -, hc₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hα_sum _ hcp_U]; exact one_ne_zero)
    have hj₀_ex : ∃ j₀ ∈ F c₀, β c₀ j₀ (axialCoord x) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hF1 c₀]; exact one_ne_zero)
    obtain ⟨j₀, -, hj₀⟩ := hj₀_ex
    have hxV₀ : x ∈ V_ck c₀ j₀ :=
      ⟨hα_supp c₀ (subset_tsupport _ hc₀), hβ_supp c₀ j₀ (subset_tsupport _ hj₀)⟩
    let L : ℝ := v_inf c₀ j₀ (Ψ_c c₀ x)
    have hL : Tendsto (fun m ↦ w_seq (σ m) x) atTop (𝓝 L) := hw_chart_tendsto c₀ j₀ x ⟨hxV₀, hx⟩
    have hw_eq_L : w_inf x = L := by
      dsimp only [w_inf]
      have hterm : ∀ c : Fin N,
          α c (cylCrossProj x) * ∑' j : ℕ, β c j (axialCoord x) * v_inf c j (Ψ_c c x) =
          α c (cylCrossProj x) * L := fun c ↦ by
        rw [tsum_eq_sum (s := F c) (fun j hj ↦ by rw [hF0 c j hj, zero_mul])]
        by_cases hα0 : α c (cylCrossProj x) = 0
        · simp [hα0]
        · have hcp_W : cylCrossProj x ∈ W_cross c := hα_supp c (subset_tsupport _ hα0)
          have hsum_L : ∑ j ∈ F c, β c j (axialCoord x) * v_inf c j (Ψ_c c x) =
              ∑ j ∈ F c, β c j (axialCoord x) * L := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hβ0 : β c j (axialCoord x) = 0
            · rw [hβ0, zero_mul, zero_mul]
            · have hax_I : axialCoord x ∈ I_ck c j := hβ_supp c j (subset_tsupport _ hβ0)
              have heq_v : v_inf c j (Ψ_c c x) = L :=
                tendsto_nhds_unique (hw_chart_tendsto c j x ⟨⟨hcp_W, hax_I⟩, hx⟩) hL
              rw [heq_v]
          rw [hsum_L, ← Finset.sum_mul, hF1 c, one_mul]
      simp_rw [hterm]
      rw [← Finset.sum_mul, hα_sum _ hcp_U, one_mul]
    rwa [hw_eq_L]
  -- Step 6: Pointwise gradient convergence on `closure (cylLeftHalf Ω a)`.
  have hgrad_pointwise : ∀ x ∈ closure (cylLeftHalf Ω a),
      Tendsto (fun m ↦ ∇ (w_seq (σ m)) x) atTop (𝓝 (∇ w_inf x)) := fun x hx ↦ by
    have hx' := hx
    rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a, closure_cylDomain (Nat.succ_pos _)] at hx'
    have hcp_cov := hW_cov hx'.1
    rw [mem_iUnion] at hcp_cov
    obtain ⟨c, hcW⟩ := hcp_cov
    obtain ⟨F, hF⟩ := hβ_loc c (axialCoord x) (mem_Iio.2 (by linarith [hx'.2, (hW_prop c).2]))
    obtain ⟨j, -, hjβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hF.self_of_nhds.2]; exact one_ne_zero)
    have hxV : x ∈ V_ck c j := ⟨hcW, hβ_supp c j (subset_tsupport _ hjβ)⟩
    have hΨ_diff : DifferentiableAt ℝ (Ψ_c c) x :=
      ((hΨ_cd c).contDiffAt
        (((hW_prop c).1.preimage continuous_cylCrossProj).mem_nhds hcW)).differentiableAt
        (by norm_num)
    have hΨ_cd1 : ContDiffAt ℝ 1 (Ψ_c c) x :=
      ((hΨ_cd c).of_le one_le_two).contDiffAt
        (((hW_prop c).1.preimage continuous_cylCrossProj).mem_nhds hcW)
    have hv_cd1 : ContDiffAt ℝ 1 (v_inf c j) (Ψ_c c x) :=
      (hv_cd c j).contDiffAt (isOpen_ball.mem_nhds (hΨ_maps c j hxV))
    -- Identify `fderiv ℝ w_inf x = (fderiv ℝ (v_inf c j) (Ψ_c c x)).comp (fderiv ℝ (Ψ_c c) x)`.
    have hfd_inf : fderiv ℝ w_inf x =
        (fderiv ℝ (v_inf c j) (Ψ_c c x)).comp (fderiv ℝ (Ψ_c c) x) := by
      have hcomp_eq : fderiv ℝ (v_inf c j ∘ Ψ_c c) x =
          (fderiv ℝ (v_inf c j) (Ψ_c c x)).comp (fderiv ℝ (Ψ_c c) x) :=
        fderiv_comp x (hv_cd1.differentiableAt one_ne_zero) hΨ_diff
      rw [← hcomp_eq]
      refine eq_of_agree_on_open_inter (hV_open c j) hxV hx
        ((hw_inf_cd1 x hx).continuousAt_fderiv one_ne_zero)
        ((hv_cd1.comp x hΨ_cd1).continuousAt_fderiv one_ne_zero) fun z hz ↦ ?_
      have hopen_int : IsOpen (V_ck c j ∩ cylLeftHalf Ω a) :=
        (hV_open c j).inter (isOpen_cylLeftHalf hΩ.isOpen a)
      have hev_z : w_inf =ᶠ[𝓝 z] (v_inf c j ∘ Ψ_c c) := by
        filter_upwards [hopen_int.mem_nhds hz] with y hy
        exact tendsto_nhds_unique (hw_pointwise y (subset_closure hy.2))
          (hw_chart_tendsto c j y ⟨hy.1, subset_closure hy.2⟩)
      exact hev_z.fderiv_eq
    -- Identify `fderiv ℝ (w_seq (σ m)) x` via the chart extension eventually.
    obtain ⟨M_ax, hM_ax⟩ := Filter.eventually_atTop.1
      ((hR_bot.comp hσ_mono.tendsto_atTop).eventually
        (Filter.eventually_lt_atBot (axialCoord x)))
    have hfd_seq : ∀ m ≥ max (M_ck c j) M_ax,
        fderiv ℝ (w_seq (σ m)) x =
          (fderiv ℝ (ext_ck c j (σ m)) (Ψ_c c x)).comp (fderiv ℝ (Ψ_c c) x) := fun m hm ↦ by
      have hm1 : M_ck c j ≤ σ m := (le_of_max_le_left hm).trans (hσ_mono.id_le m)
      have hm2 : R_seq (σ m) < axialCoord x := hM_ax m (le_of_max_le_right hm)
      have hBall_m : Ψ_c c x ∈ ball (y_ck c j) (R_ck c j) :=
        ball_subset_ball (by linarith [(hRB_pos c j).1]) (hΨ_maps c j hxV)
      have hext_cd1 : ContDiffAt ℝ 1 (ext_ck c j (σ m)) (Ψ_c c x) :=
        (hchart c j (σ m) hm1).1.contDiffAt (isOpen_ball.mem_nhds hBall_m)
      have hx_slab : x ∈ closure (cylSlab Ω (R_seq (σ m)) a) := by
        rw [closure_cylSlab (Nat.succ_pos _) Ω (hR_lt (σ m)), closure_cylDomain (Nat.succ_pos _)]
        exact ⟨hx'.1, hm2.le, hx'.2⟩
      have hcomp_eq : fderiv ℝ (ext_ck c j (σ m) ∘ Ψ_c c) x =
          (fderiv ℝ (ext_ck c j (σ m)) (Ψ_c c x)).comp (fderiv ℝ (Ψ_c c) x) :=
        fderiv_comp x (hext_cd1.differentiableAt one_ne_zero) hΨ_diff
      rw [← hcomp_eq]
      refine eq_of_agree_on_open_inter (hV_open c j) hxV hx
        (((hsols (σ m)).2.1 x hx_slab).continuousAt_fderiv one_ne_zero)
        ((hext_cd1.comp x hΨ_cd1).continuousAt_fderiv one_ne_zero) fun z hz ↦ ?_
      have hopen_int : IsOpen (V_ck c j ∩ cylLeftHalf Ω a) :=
        (hV_open c j).inter (isOpen_cylLeftHalf hΩ.isOpen a)
      have hev_z : w_seq (σ m) =ᶠ[𝓝 z] (ext_ck c j (σ m) ∘ Ψ_c c) := by
        filter_upwards [hopen_int.mem_nhds hz] with y hy
        exact ((hchart c j (σ m) hm1).2.2.2.2 y ⟨hy.1, subset_closure hy.2⟩).symm
      exact hev_z.fderiv_eq
    have hfd_tend : Tendsto (fun m ↦ fderiv ℝ (w_seq (σ m)) x) atTop (𝓝 (fderiv ℝ w_inf x)) := by
      have hcomp_tend : Tendsto
          (fun m ↦ (fderiv ℝ (ext_ck c j (σ m)) (Ψ_c c x)).comp (fderiv ℝ (Ψ_c c) x))
          atTop (𝓝 ((fderiv ℝ (v_inf c j) (Ψ_c c x)).comp (fderiv ℝ (Ψ_c c) x))) := by
        let post : (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) →L[ℝ]
            (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
          ContinuousLinearMap.compL ℝ _ _ _ |>.flip (fderiv ℝ (Ψ_c c) x)
        exact post.continuous.continuousAt.tendsto.comp (hv_fderiv c j (Ψ_c c x) (hΨ_maps c j hxV))
      rw [hfd_inf]
      exact hcomp_tend.congr' (Filter.eventually_atTop.2
        ⟨max (M_ck c j) M_ax, fun m hm ↦ (hfd_seq m hm).symm⟩)
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.tendsto.comp hfd_tend
  -- Step 7: Interior `C²` regularity and uniform `C²` convergence on every good rational ball.
  have hq_c2 : ∀ q : QBall d, IsGoodQBall Ω a q →
      ContDiffOn ℝ 2 w_inf (ball (qCenter q) (qRad q)) ∧
      TendstoUniformlyOn (fun m ↦ w_seq (σ m)) w_inf atTop (ball (qCenter q) (qRad q)) ∧
      TendstoUniformlyOn (fun m ↦ fderiv ℝ (w_seq (σ m))) (fderiv ℝ w_inf) atTop
        (ball (qCenter q) (qRad q)) ∧
      TendstoUniformlyOn (fun m ↦ fderiv ℝ (fderiv ℝ (w_seq (σ m))))
        (fderiv ℝ (fderiv ℝ w_inf)) atTop (ball (qCenter q) (qRad q)) := fun q hq ↦ by
    obtain ⟨M_q, B₁, M₂, K₂, hB₁, -, hqb⟩ := hQ_bounds q hq
    obtain ⟨k_q, hk_q⟩ := henum (Sum.inr q)
    have hP := hσ_P k_q
    rw [hk_q] at hP
    obtain ⟨u, g, hh_lim, hu_unif, hg_unif, hh_unif⟩ := hP hq
    have hball_sub : ball (qCenter q) (qRad q) ⊆ closedBall (qCenter q) (qRad q) :=
      ball_subset_closedBall
    have hball_3 : ball (qCenter q) (qRad q) ⊆ ball (qCenter q) (3 * qRad q) :=
      ball_subset_ball (by linarith [hq.1])
    have hu_eq : EqOn w_inf u (ball (qCenter q) (qRad q)) := fun x hx ↦
      tendsto_nhds_unique (hw_pointwise x (subset_closure (hq.2 (hball_3 hx))))
        (hu_unif.tendsto_at (hball_sub hx))
    have hw_unif_ball : TendstoUniformlyOn (fun m ↦ w_seq (σ m)) w_inf atTop
        (ball (qCenter q) (qRad q)) :=
      (hu_unif.mono hball_sub).congr_right hu_eq.symm
    have hev_diff1 : ∀ᶠ m in atTop,
        DifferentiableOn ℝ (w_seq (σ m)) (ball (qCenter q) (qRad q)) :=
      Filter.eventually_atTop.2 ⟨M_q, fun m hm x hx ↦ by
        obtain ⟨hw2, -, -, -⟩ := isStationaryCylSol_iff.1 (hsols (σ m)).2.2.2.2
        have hsub := (hqb (σ m) (hm.trans (hσ_mono.id_le m))).1
        exact (hw2 x ((cylSlab_def (n := d + 2) Ω (R_seq (σ m)) a) ▸
          hsub (hball_3 hx))).differentiableAt (by norm_num)
          |>.differentiableWithinAt⟩
    have hev_hol1 : ∀ᶠ m in atTop,
        HolderOnWith B₁.toNNReal (1 / 2) (fderiv ℝ (w_seq (σ m)))
          (ball (qCenter q) (qRad q)) :=
      Filter.eventually_atTop.2 ⟨M_q, fun m hm ↦
        (holderOnWith_fderiv_of_gradient
          (hqb (σ m) (hm.trans (hσ_mono.id_le m))).2.2.2.1).mono hball_sub⟩
    obtain ⟨hw_cd1_q, -⟩ := contDiffOn_one_and_holderOnWith_fderiv_of_tendstoLocallyUniformlyOn
      (by norm_num : (0 : ℝ≥0) < 1 / 2) isOpen_ball hev_diff1
      hw_unif_ball.tendstoLocallyUniformlyOn hev_hol1
    have hg_eq : EqOn (fderiv ℝ w_inf) g (ball (qCenter q) (qRad q)) := fun x hx ↦
      tendsto_nhds_unique
        (tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith
          (by norm_num : (0 : ℝ≥0) < 1 / 2) isOpen_ball hev_diff1
          hw_unif_ball.tendstoLocallyUniformlyOn hev_hol1 hx)
        (hg_unif.tendsto_at (hball_sub hx))
    have hfd_unif_ball : TendstoUniformlyOn (fun m ↦ fderiv ℝ (w_seq (σ m))) (fderiv ℝ w_inf)
        atTop (ball (qCenter q) (qRad q)) :=
      (hg_unif.mono hball_sub).congr_right hg_eq.symm
    have hev_diff2 : ∀ᶠ m in atTop,
        DifferentiableOn ℝ (fderiv ℝ (w_seq (σ m))) (ball (qCenter q) (qRad q)) :=
      Filter.eventually_atTop.2 ⟨M_q, fun m hm x hx ↦ by
        obtain ⟨hw2, -, -, -⟩ := isStationaryCylSol_iff.1 (hsols (σ m)).2.2.2.2
        have hsub := (hqb (σ m) (hm.trans (hσ_mono.id_le m))).1
        exact ((hw2 x ((cylSlab_def (n := d + 2) Ω (R_seq (σ m)) a) ▸
          hsub (hball_3 hx))).fderiv_right (by norm_num)).differentiableAt
          one_ne_zero |>.differentiableWithinAt⟩
    have hev_hol2 : ∀ᶠ m in atTop,
        HolderOnWith K₂ (1 / 2) (fderiv ℝ (fderiv ℝ (w_seq (σ m))))
          (ball (qCenter q) (qRad q)) :=
      Filter.eventually_atTop.2 ⟨M_q, fun m hm ↦
        (hqb (σ m) (hm.trans (hσ_mono.id_le m))).2.2.2.2.2.mono hball_sub⟩
    obtain ⟨hw_cd2_q, -⟩ :=
      contDiffOn_two_and_holderOnWith_fderiv_fderiv_of_tendstoLocallyUniformlyOn
      (by norm_num : (0 : ℝ≥0) < 1 / 2) isOpen_ball hev_diff2
      (hw_cd1_q.differentiableOn one_ne_zero) hfd_unif_ball.tendstoLocallyUniformlyOn hev_hol2
    have hh_eq : EqOn (fderiv ℝ (fderiv ℝ w_inf)) hh_lim (ball (qCenter q) (qRad q)) := fun x hx ↦
      tendsto_nhds_unique
        (tendsto_fderiv_of_tendstoLocallyUniformlyOn_of_holderOnWith
          (by norm_num : (0 : ℝ≥0) < 1 / 2) isOpen_ball hev_diff2
          hfd_unif_ball.tendstoLocallyUniformlyOn hev_hol2 hx)
        (hh_unif.tendsto_at (hball_sub hx))
    have hfd2_unif_ball : TendstoUniformlyOn (fun m ↦ fderiv ℝ (fderiv ℝ (w_seq (σ m))))
        (fderiv ℝ (fderiv ℝ w_inf)) atTop (ball (qCenter q) (qRad q)) :=
      (hh_unif.mono hball_sub).congr_right hh_eq.symm
    exact ⟨hw_cd2_q, hw_unif_ball, hfd_unif_ball, hfd2_unif_ball⟩
  -- Step 8: Assemble all 10 conclusions of the target theorem.
  refine ⟨σ, w_inf, C_grad, hσ_mono, hC_grad_pos, ?_, hw_inf_cd1, ?_, ?_, ?_, hw_pointwise, ?_, ?_⟩
  · -- `ContinuousOn w_inf (closure (cylLeftHalf Ω a))`
    exact fun x hx ↦ (hw_inf_cd1 x hx).continuousAt.continuousWithinAt
  · -- `∀ x ∈ closure (cylLeftHalf Ω a), w_inf x ∈ Set.Icc 0 1`
    intro x hx
    have hx' := hx
    rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a, closure_cylDomain (Nat.succ_pos _)] at hx'
    obtain ⟨M_ax, hM_ax⟩ := Filter.eventually_atTop.1
      ((hR_bot.comp hσ_mono.tendsto_atTop).eventually
        (Filter.eventually_lt_atBot (axialCoord x)))
    refine isClosed_Icc.mem_of_tendsto (hw_pointwise x hx)
      (Filter.eventually_atTop.2 ⟨M_ax, fun m hm ↦ ?_⟩)
    have hx_slab : x ∈ closure (cylSlab Ω (R_seq (σ m)) a) := by
      rw [closure_cylSlab (Nat.succ_pos _) Ω (hR_lt (σ m)), closure_cylDomain (Nat.succ_pos _)]
      exact ⟨hx'.1, (hM_ax m hm).le, hx'.2⟩
    exact (hsols (σ m)).2.2.1 x hx_slab
  · -- `∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_inf x = 1`
    intro x hx hax
    have hx_cl : x ∈ closure (cylLeftHalf Ω a) := by
      rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a]
      exact ⟨hx, hax.le⟩
    have hconst : Tendsto (fun m ↦ w_seq (σ m) x) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr fun m ↦ ((hsols (σ m)).2.2.2.1 x hx hax).symm
    exact tendsto_nhds_unique (hw_pointwise x hx_cl) hconst
  · -- `IsStationaryCylSol Ω (Set.Iio a) k f w_inf`
    rw [isStationaryCylSol_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `∀ x ∈ cylSlice Ω (Iio a), ContDiffAt ℝ 2 w_inf x`
      intro x hx
      have hx' : x ∈ cylLeftHalf Ω a := (cylLeftHalf_def (n := d + 2) Ω a).symm ▸ hx
      obtain ⟨q, hq, hxq⟩ := exists_goodQBall_mem hΩ.isOpen a hx'
      exact (hq_c2 q hq).1.contDiffAt (isOpen_ball.mem_nhds hxq)
    · -- `∀ x ∈ cylLateralSlice Ω (Iio a), ContDiffAt ℝ 1 w_inf x`
      intro x hx
      have hx_cl : x ∈ closure (cylLeftHalf Ω a) := by
        rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a, closure_cylDomain (Nat.succ_pos _)]
        rw [cylLateralSlice_def, cylLateralBoundary_def] at hx
        exact ⟨frontier_subset_closure hx.1.2, (mem_Iio.1 hx.2).le⟩
      exact hw_inf_cd1 x hx_cl
    · -- `∀ x ∈ cylSlice Ω (Iio a), stationaryDriftOp k w_inf x = f (w_inf x)`
      intro x hx
      have hx' : x ∈ cylLeftHalf Ω a := (cylLeftHalf_def (n := d + 2) Ω a).symm ▸ hx
      obtain ⟨q, hq, hxq⟩ := exists_goodQBall_mem hΩ.isOpen a hx'
      obtain ⟨-, hu_unif, hfd_unif, hfd2_unif⟩ := hq_c2 q hq
      have hΔ_tend : Tendsto (fun m ↦ Δ (w_seq (σ m)) x) atTop (𝓝 (Δ w_inf x)) := by
        have hdiag : ∀ i : Fin (d + 2),
            Tendsto (fun m ↦ hessianMatrix (w_seq (σ m)) x i i) atTop
              (𝓝 (hessianMatrix w_inf x i i)) := fun i ↦ by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h2 := Metric.tendsto_nhds.1 (hfd2_unif.tendsto_at hxq) ε hε
          filter_upwards [h2] with m hm
          rw [Real.dist_eq]
          exact (abs_hessianMatrix_sub_le (w_seq (σ m)) w_inf x i i).trans_lt
            (by simpa [dist_eq_norm] using hm)
        have hsum : ∀ s : Finset (Fin (d + 2)),
            Tendsto (fun m ↦ ∑ i ∈ s, hessianMatrix (w_seq (σ m)) x i i)
              atTop (𝓝 (∑ i ∈ s, hessianMatrix w_inf x i i)) := fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih => simpa only [Finset.sum_cons] using (hdiag a).add ih
        simpa only [sum_diag_hessianMatrix_eq_laplacian] using hsum Finset.univ
      have hgrad_tend : Tendsto (fun m ↦ ∇ (w_seq (σ m)) x) atTop (𝓝 (∇ w_inf x)) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.tendsto.comp
          (hfd_unif.tendsto_at hxq)
      have hop_tend : Tendsto (fun m ↦ stationaryDriftOp k (w_seq (σ m)) x) atTop
          (𝓝 (stationaryDriftOp k w_inf x)) := by
        simp_rw [stationaryDriftOp_apply]
        exact hΔ_tend.neg.add (tendsto_const_nhds.inner hgrad_tend)
      have hf_tend : Tendsto (fun m ↦ f (w_seq (σ m) x)) atTop (𝓝 (f (w_inf x))) :=
        hf_cd.continuous.continuousAt.tendsto.comp (hw_pointwise x (subset_closure hx'))
      obtain ⟨M_ax, hM_ax⟩ := Filter.eventually_atTop.1
        ((hR_bot.comp hσ_mono.tendsto_atTop).eventually
          (Filter.eventually_lt_atBot (axialCoord x)))
      have hev_eq : ∀ᶠ m in atTop,
          stationaryDriftOp k (w_seq (σ m)) x = f (w_seq (σ m) x) :=
        Filter.eventually_atTop.2 ⟨M_ax, fun m hm ↦ by
          obtain ⟨-, -, hpde, -⟩ := isStationaryCylSol_iff.1 (hsols (σ m)).2.2.2.2
          have ⟨hx1, hx2⟩ := mem_cylSlice_iff.1 hx
          exact hpde x (mem_cylSlice_iff.2 ⟨hx1, hM_ax m hm, hx2⟩)⟩
      exact tendsto_nhds_unique hop_tend (hf_tend.congr' (hev_eq.mono fun _ h ↦ h.symm))
    · -- Lateral Neumann boundary condition on `cylLateralSlice Ω (Iio a)`
      intro x hx ν' hν'
      have hx_cl : x ∈ closure (cylLeftHalf Ω a) := by
        rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a, closure_cylDomain (Nat.succ_pos _)]
        rw [cylLateralSlice_def, cylLateralBoundary_def] at hx
        exact ⟨frontier_subset_closure hx.1.2, (mem_Iio.1 hx.2).le⟩
      have hlim : Tendsto (fun m ↦ ⟪∇ (w_seq (σ m)) x, cylLiftNormal ν'⟫_ℝ) atTop
          (𝓝 ⟪∇ w_inf x, cylLiftNormal ν'⟫_ℝ) :=
        (hgrad_pointwise x hx_cl).inner tendsto_const_nhds
      obtain ⟨M_ax, hM_ax⟩ := Filter.eventually_atTop.1
        ((hR_bot.comp hσ_mono.tendsto_atTop).eventually
          (Filter.eventually_lt_atBot (axialCoord x)))
      have hev0 : ∀ᶠ m in atTop, ⟪∇ (w_seq (σ m)) x, cylLiftNormal ν'⟫_ℝ = 0 :=
        Filter.eventually_atTop.2 ⟨M_ax, fun m hm ↦ by
          obtain ⟨-, -, -, hbc⟩ := isStationaryCylSol_iff.1 (hsols (σ m)).2.2.2.2
          have ⟨hx1, hx2⟩ := mem_cylLateralSlice_iff.1 hx
          exact hbc x (mem_cylLateralSlice_iff.2 ⟨hx1, hM_ax m hm, hx2⟩) ν' hν'⟩
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  · -- Uniform `C²` convergence on every compact `K ⊆ cylLeftHalf Ω a`.
    intro K hK hK_sub ε hε
    have hcov_K : K ⊆ ⋃ q : {q : QBall d // IsGoodQBall Ω a q}, ball (qCenter q.1) (qRad q.1) :=
      fun x hx ↦ by
        obtain ⟨q, hq, hxq⟩ := exists_goodQBall_mem hΩ.isOpen a (hK_sub hx)
        exact mem_iUnion.2 ⟨⟨q, hq⟩, hxq⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover
      (fun q : {q : QBall d // IsGoodQBall Ω a q} ↦ ball (qCenter q.1) (qRad q.1))
      (fun _ ↦ isOpen_ball) hcov_K
    have hM_q : ∀ q : {q : QBall d // IsGoodQBall Ω a q}, ∃ M : ℕ, ∀ m ≥ M,
        ∀ x ∈ ball (qCenter q.1) (qRad q.1),
          |w_seq (σ m) x - w_inf x| + ‖∇ (w_seq (σ m)) x - ∇ w_inf x‖ +
            (∑ i : Fin (d + 2), ∑ j : Fin (d + 2),
              |hessianMatrix (w_seq (σ m)) x i j - hessianMatrix w_inf x i j|) < ε := fun q ↦ by
      obtain ⟨-, hu_unif, hfd_unif, hfd2_unif⟩ := hq_c2 q.1 q.2
      let D : ℝ := ((d + 2 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) + 2
      have hD_pos : 0 < D := by positivity
      have hε' : 0 < ε / D := div_pos hε hD_pos
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1
        (Metric.tendstoUniformlyOn_iff.1 hu_unif (ε / D) hε')
      obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1
        (Metric.tendstoUniformlyOn_iff.1 hfd_unif (ε / D) hε')
      obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.1
        (Metric.tendstoUniformlyOn_iff.1 hfd2_unif (ε / D) hε')
      refine ⟨max M₁ (max M₂ M₃), fun m hm x hx ↦ ?_⟩
      have h1 : |w_seq (σ m) x - w_inf x| < ε / D := by
        simpa [Real.dist_eq, abs_sub_comm] using hM₁ m (le_of_max_le_left hm) x hx
      have h2 : ‖∇ (w_seq (σ m)) x - ∇ w_inf x‖ < ε / D := by
        rw [norm_gradient_sub_eq_norm_fderiv_sub]
        simpa [dist_eq_norm, norm_sub_rev] using
          hM₂ m (le_of_max_le_left (le_of_max_le_right hm)) x hx
      have h3 : ‖fderiv ℝ (fderiv ℝ (w_seq (σ m))) x - fderiv ℝ (fderiv ℝ w_inf) x‖ < ε / D := by
        simpa [dist_eq_norm, norm_sub_rev] using
          hM₃ m (le_of_max_le_right (le_of_max_le_right hm)) x hx
      have hsum_le : ∑ i : Fin (d + 2), ∑ j : Fin (d + 2),
          |hessianMatrix (w_seq (σ m)) x i j - hessianMatrix w_inf x i j| ≤
          ((d + 2 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) * (ε / D) := by
        calc ∑ i : Fin (d + 2), ∑ j : Fin (d + 2),
              |hessianMatrix (w_seq (σ m)) x i j - hessianMatrix w_inf x i j|
            ≤ ∑ _i : Fin (d + 2), ∑ _j : Fin (d + 2), (ε / D) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                (abs_hessianMatrix_sub_le (w_seq (σ m)) w_inf x i j).trans h3.le
          _ = ((d + 2 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) * (ε / D) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have htot : ε / D + ε / D + ((d + 2 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) * (ε / D) = ε := by
        have hne : D ≠ 0 := hD_pos.ne'
        dsimp only [D]
        field_simp
        ring
      linarith
    choose M_fn hM_fn using hM_q
    refine ⟨s.sup M_fn, fun m hm x hx ↦ ?_⟩
    have hx' := hs hx
    simp only [mem_iUnion] at hx'
    rcases hx' with ⟨q, hqs, hxq⟩
    exact hM_fn q m ((Finset.le_sup (f := M_fn) hqs).trans hm) x hxq
  · -- Global gradient bound `‖∇ w_inf x‖ ≤ C_grad` for `axialCoord x ≤ a - 1`.
    intro x hx hax
    have hx_cl : x ∈ closure (cylLeftHalf Ω a) := by
      rw [closure_cylLeftHalf (Nat.succ_pos _) Ω a]
      exact ⟨hx, by linarith⟩
    obtain ⟨M_ax, hM_ax⟩ := Filter.eventually_atTop.1
      ((hR_bot.comp hσ_mono.tendsto_atTop).eventually
        (Filter.eventually_lt_atBot (axialCoord x - 1)))
    refine le_of_tendsto (hgrad_pointwise x hx_cl).norm
      (Filter.eventually_atTop.2 ⟨M_ax, fun m hm ↦ ?_⟩)
    have hlt : R_seq (σ m) < axialCoord x - 1 := hM_ax m hm
    exact hglobal_grad (σ m) x hx (by linarith) hax

end TauCeti.PDE
