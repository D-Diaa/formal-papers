module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatCompactness
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.WeakCompact
import PaperLib.Analysis.Normed.Lp.WeakCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Diagonal Compactness Extraction and Global Limits on Invading Slabs

Given a sequence of locally suitable weak solutions $(u_k, \pi_k)$ on invading slabs
$\mathbb{R}^3 \times (-T_k, 0)$ ($T_k \to +\infty$) with eventually bounded local scaled
functionals $A + C + D + E$, this module constructs:
* A global weak velocity gradient $G_k : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^{3\times 3}$
  for each solution $(u_k, \pi_k)$ agreeing a.e. with every ball witness on
  $B_R \times (-T_k, 0)$.
* General Cantor diagonalization (`exists_diag_subseq`) for subsequence- and tail-stable
  predicates.
* A single strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$, a fast
  subsequence $\psi : \mathbb{N} \to \mathbb{N}$ of $\varphi$, and global limit fields
  $(v, H, \pi')$ on $\mathbb{R}^3 \times (-\infty, 0]$ such that:
  - $u_{\varphi(k)} \to v$ uniformly on $[-a^2, 0]$ in $L^{9/8}(B_a)$ for all $a > 0$;
  - $u_{\varphi(\psi(j))}(x, t) \to v(x, t)$ for a.e. $x \in B_a$ at every $t \in [-a^2, 0]$ and
    jointly a.e. on every cylinder $B_R \times (-S, 0)$;
  - $G_{\varphi(k)} \rightharpoonup H$ weakly in $L^2(B_R \times (-S, 0))$;
  - $\pi_{\varphi(k)} \rightharpoonup \pi'$ weakly in $L^{3/2}(B_R \times (-S, 0))$.

## Main declarations
* `IncompressibleNavierStokes.exists_diag_subseq`
* `IncompressibleNavierStokes.IsGlobalVelGradOnSlab`
* `IncompressibleNavierStokes.exists_global_weakVelGrad_on_slab`
* `IncompressibleNavierStokes.InvadingLimits`
* `IncompressibleNavierStokes.exists_invading_diagonal_limits`
* `IncompressibleNavierStokes.weak_l2_velGrad_restrict`
* `IncompressibleNavierStokes.weak_l32_restrict`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

/-! ### Nonnegativity of scaled functionals and elementary $L^{9/8} \to L^1$ bound -/

lemma essScaledC_nonneg (u : Spacetime3 → Vec3) (z₀ : Spacetime3) (r : ℝ) :
    0 ≤ scaledL3VelC u z₀ r := by
  rw [scaledL3VelC_apply]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (setIntegral_nonneg (measurableSet_parabolicCyl z₀ r) fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)

lemma essScaledD_nonneg (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    0 ≤ scaledPressureD π z₀ r := by
  rw [scaledPressureD_apply]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (setIntegral_nonneg (measurableSet_parabolicCyl z₀ r)
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

lemma essScaledE_nonneg (u : Spacetime3 → Vec3) (z₀ : Spacetime3) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ scaledDirichletE u z₀ r := by
  rw [scaledDirichletE_apply]
  exact mul_nonneg (inv_nonneg.mpr hr)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sliceDirichletIntegral_nonneg _ _)

/-- Elementary inequality $a \le r + (r^{1/8})^{-1} a^{9/8}$ for $a \ge 0$, $r > 0$. -/
lemma le_add_rpow_nine_eighths {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    a ≤ r + (r ^ (1 / 8 : ℝ))⁻¹ * a ^ (9 / 8 : ℝ) := by
  have hrp : 0 < r ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hr _
  by_cases h : a ≤ r
  · linarith [mul_nonneg (inv_nonneg.mpr hrp.le) (Real.rpow_nonneg ha (9 / 8 : ℝ))]
  · push Not at h
    have hpow : r ^ (1 / 8 : ℝ) ≤ a ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow hr.le h.le (by norm_num)
    have hmul : r ^ (1 / 8 : ℝ) * a ≤ a ^ (9 / 8 : ℝ) := by
      calc r ^ (1 / 8 : ℝ) * a
          ≤ a ^ (1 / 8 : ℝ) * a := mul_le_mul_of_nonneg_right hpow ha
        _ = a ^ (1 / 8 : ℝ) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = a ^ ((1 / 8 : ℝ) + 1) := (Real.rpow_add (hr.trans h) _ _).symm
        _ = a ^ (9 / 8 : ℝ) := by norm_num
    have hle : a ≤ (r ^ (1 / 8 : ℝ))⁻¹ * a ^ (9 / 8 : ℝ) := calc
      a = (r ^ (1 / 8 : ℝ))⁻¹ * (r ^ (1 / 8 : ℝ) * a) := (inv_mul_cancel_left₀ hrp.ne' a).symm
      _ ≤ (r ^ (1 / 8 : ℝ))⁻¹ * a ^ (9 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hrp.le)
    linarith

/-! ### Cantor diagonalization -/

/-- General Cantor diagonalization for a countable family of predicates `P : ℕ → (ℕ → ℕ) → Prop`
that are hereditary under strictly increasing subsequences and tail shifts. -/
theorem exists_diag_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ m (s : ℕ → ℕ), StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ P m (s ∘ r))
    (hsub : ∀ m {s r : ℕ → ℕ}, StrictMono r → P m s → P m (s ∘ r))
    (htail : ∀ m {s : ℕ → ℕ} (N : ℕ), P m (fun k ↦ s (k + N)) → P m s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m φ := by
  classical
  let next : ℕ → {s : ℕ → ℕ // StrictMono s} → {s : ℕ → ℕ // StrictMono s} := fun m s ↦
    let r := Classical.choose (hstep m s.1 s.2)
    ⟨s.1 ∘ r, s.2.comp (Classical.choose_spec (hstep m s.1 s.2)).1⟩
  let seq : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m s ↦ next m s
  have hP_seq : ∀ m, P m (seq (m + 1)).1 := fun m ↦
    (Classical.choose_spec (hstep m (seq m).1 (seq m).2)).2
  have hcomp : ∀ m d, ∃ r : ℕ → ℕ, StrictMono r ∧ (seq (m + d)).1 = (seq m).1 ∘ r := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
        obtain ⟨r₁, hr₁, heq₁⟩ := ih
        let r₂ := Classical.choose (hstep (m + d) (seq (m + d)).1 (seq (m + d)).2)
        have hr₂ : StrictMono r₂ :=
          (Classical.choose_spec (hstep (m + d) (seq (m + d)).1 (seq (m + d)).2)).1
        refine ⟨r₁ ∘ r₂, hr₁.comp hr₂, ?_⟩
        change (seq (m + d)).1 ∘ r₂ = (seq m).1 ∘ (r₁ ∘ r₂)
        rw [heq₁]; rfl
  let φ : ℕ → ℕ := fun n ↦ (seq (n + 1)).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨r, hr, heq⟩ := hcomp (n + 1) 1
    change (seq (n + 1)).1 n < (seq (n + 2)).1 (n + 1)
    rw [show n + 2 = (n + 1) + 1 by omega, heq]
    exact (seq (n + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hr.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  have hex : ∀ k, ∃ j, φ (k + m) = (seq (m + 1)).1 j := by
    intro k
    obtain ⟨r, _, heq⟩ := hcomp (m + 1) k
    refine ⟨r (k + m), ?_⟩
    change (seq (k + m + 1)).1 (k + m) = (seq (m + 1)).1 (r (k + m))
    rw [show k + m + 1 = (m + 1) + k by omega, heq]; rfl
  let idx : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
  have hidx_eq : ∀ k, φ (k + m) = (seq (m + 1)).1 (idx k) :=
    fun k ↦ Classical.choose_spec (hex k)
  have hidx_mono : StrictMono idx := by
    intro a b hab
    have hlt : (seq (m + 1)).1 (idx a) < (seq (m + 1)).1 (idx b) := by
      rw [← hidx_eq a, ← hidx_eq b]
      exact hφ_mono (Nat.add_lt_add_right hab m)
    exact (seq (m + 1)).2.lt_iff_lt.mp hlt
  have htail_eq : (fun k ↦ φ (k + m)) = (seq (m + 1)).1 ∘ idx := funext hidx_eq
  refine htail m m ?_
  rw [htail_eq]
  exact hsub m hidx_mono (hP_seq m)

/-! ### Global weak velocity gradient on a slab -/

/-- Almost-everywhere agreement of two `VelGrad3`-valued functions on a product cylinder from
almost-everywhere slicewise agreement. -/
lemma ae_eq_of_ae_slice_velGrad {Ω : Set Vec3} {I : Set ℝ} {G₁ G₂ : Spacetime3 → VelGrad3}
    (hG₁ : AEStronglyMeasurable G₁ (volume.restrict (Ω ×ˢ I)))
    (hG₂ : AEStronglyMeasurable G₂ (volume.restrict (Ω ×ˢ I)))
    (hslice : ∀ᵐ t ∂volume.restrict I,
      (fun x ↦ G₁ (x, t)) =ᵐ[volume.restrict Ω] (fun x ↦ G₂ (x, t))) :
    G₁ =ᵐ[volume.restrict (Ω ×ˢ I)] G₂ := by
  have hprod : (volume : Measure Spacetime3).restrict (Ω ×ˢ I) =
      (volume.restrict Ω).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hentry : ∀ i j : Fin 3,
      ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), G₁ z i j = G₂ z i j := by
    intro i j
    have hm_diff : AEStronglyMeasurable (fun z ↦ G₁ z i j - G₂ z i j)
        ((volume.restrict Ω).prod (volume.restrict I)) := by
      have hc : Continuous (fun M : VelGrad3 ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      rw [← hprod]
      exact (hc.comp_aestronglyMeasurable hG₁).sub (hc.comp_aestronglyMeasurable hG₂)
    have hlint : ∫⁻ z, ‖G₁ z i j - G₂ z i j‖ₑ
        ∂((volume.restrict Ω).prod (volume.restrict I)) = 0 := by
      rw [lintegral_prod_symm _ hm_diff.eNorm]
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · exact AEMeasurable.lintegral_prod_left' hm_diff.eNorm
      · filter_upwards [hslice] with t ht
        refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
        · have hsub : (fun x ↦ ‖G₁ (x, t) i j - G₂ (x, t) i j‖ₑ) =ᵐ[volume.restrict Ω]
              fun _ ↦ 0 := by
            filter_upwards [ht] with x hx; simp [hx]
          exact aemeasurable_const.congr hsub.symm
        · filter_upwards [ht] with x hx; simp [hx]
    have hzero := (lintegral_eq_zero_iff' hm_diff.eNorm).mp hlint
    rw [hprod]
    filter_upwards [hzero] with z hz
    exact sub_eq_zero.mp (eNorm_eq_zero.mp hz)
  have hall := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j
  filter_upwards [hall] with z hz
  ext i j; exact hz i j

/-- Witness predicate stating that a single global `G : Spacetime3 → VelGrad3` simultaneously
serves as the weak velocity gradient for $(u, \pi)$ on every ball $B_R \times (-T, 0)$ ($R > 0$). -/
def IsGlobalVelGradOnSlab (T : ℝ) (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3)
    (π : Spacetime3 → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    (∃ E₀ : ℝ, 0 ≤ E₀ ∧
      ∀ᵐ t ∂volume.restrict (Ioo (-T) 0),
        MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (unitBall R)) ∧
        (∫ x in unitBall R, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
        HasWeakVelGradOn (unitBall R) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) ∧
    AEStronglyMeasurable G (volume.restrict (unitBall R ×ˢ Ioo (-T) 0)) ∧
    IntegrableOn (fun z ↦ velGradNormSq (G z)) (unitBall R ×ˢ Ioo (-T) 0) volume ∧
    IsDistributionalMomentumOn (unitBall R) (-T) 0 u G π ∧
    ∀ φ, IsLocalEnergyCutoffOn (unitBall R) (-T) φ →
      ∀ᵐ t ∂volume.restrict (Ioc (-T) 0),
        (∫ x in unitBall R, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in unitBall R ×ˢ Ioo (-T) t, velGradNormSq (G z) * φ z) ≤
        ∫ z in unitBall R ×ˢ Ioo (-T) t,
          (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))

/-- Every locally suitable weak solution $(u, \pi)$ on $\mathbb{R}^3 \times (-T, 0)$ admits a single
global weak velocity gradient `G : Spacetime3 → VelGrad3` working on every ball $B_R$. -/
theorem exists_global_weakVelGrad_on_slab {T : ℝ} {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsLocallySuitableWeakSolutionOnSlab (-T) 0 u π) :
    ∃ G : Spacetime3 → VelGrad3, IsGlobalVelGradOnSlab T u G π := by
  classical
  have hw_n : ∀ n : ℕ, ∃ G_n : Spacetime3 → VelGrad3,
      (∀ᵐ t ∂volume.restrict (Ioo (-T) 0),
        HasWeakVelGradOn (unitBall ((n : ℝ) + 1)) (fun x ↦ u (x, t)) (fun x ↦ G_n (x, t))) ∧
      AEStronglyMeasurable G_n (volume.restrict (unitBall ((n : ℝ) + 1) ×ˢ Ioo (-T) 0)) := by
    intro n
    have hn :=
      (isSuitableWeakSolutionOn_iff.mp (hsw.2 ((n : ℝ) + 1) (by positivity))).2.2.2.2.2.2.2.2
    obtain ⟨_, G_n, _, hslice, hmeas, _, _, _⟩ := hn
    exact ⟨G_n, hslice.mono fun _ ht ↦ ht.2.2, hmeas⟩
  let G_raw : ℕ → Spacetime3 → VelGrad3 := fun n ↦ Classical.choose (hw_n n)
  have hG_raw_spec : ∀ n : ℕ,
      (∀ᵐ t ∂volume.restrict (Ioo (-T) 0),
        HasWeakVelGradOn (unitBall ((n : ℝ) + 1)) (fun x ↦ u (x, t)) (fun x ↦ G_raw n (x, t))) ∧
      AEStronglyMeasurable (G_raw n) (volume.restrict (unitBall ((n : ℝ) + 1) ×ˢ Ioo (-T) 0)) :=
    fun n ↦ Classical.choose_spec (hw_n n)
  let shell : ℕ → Set Vec3 := fun n ↦ {x : Vec3 | Nat.floor ‖x‖ = n}
  have hshell_meas : ∀ n, MeasurableSet (shell n) := fun n ↦
    measurableSet_eq_fun (Nat.measurable_floor.comp continuous_norm.measurable) measurable_const
  have hshell_sub : ∀ n, shell n ⊆ unitBall ((n : ℝ) + 1) := by
    intro n x hx
    rw [mem_unitBall_iff]
    have hfl : Nat.floor ‖x‖ = n := hx
    rw [← hfl]
    exact Nat.lt_floor_add_one ‖x‖
  let G : Spacetime3 → VelGrad3 := fun z ↦ G_raw (Nat.floor ‖z.1‖) z
  refine ⟨G, fun R hR ↦ ?_⟩
  have hswR := (isSuitableWeakSolutionOn_iff.mp (hsw.2 R hR)).2.2.2.2.2.2.2.2
  obtain ⟨E₀, G_R, hE₀_nn, hsliceR, hmeasR, hintR, hmomR, hleiR⟩ := hswR
  let N : ℕ := Nat.ceil R
  have hG_meas : AEStronglyMeasurable G (volume.restrict (unitBall R ×ˢ Ioo (-T) 0)) := by
    let term : ℕ → Spacetime3 → VelGrad3 :=
      fun n ↦ (shell n ×ˢ Ioo (-T) 0).indicator (G_raw n)
    have hterm_m : ∀ n, AEStronglyMeasurable (term n)
        (volume.restrict (unitBall R ×ˢ Ioo (-T) 0)) := by
      intro n
      have hset : MeasurableSet (shell n ×ˢ Ioo (-T) 0) :=
        (hshell_meas n).prod measurableSet_Ioo
      have hsub : shell n ×ˢ Ioo (-T) 0 ⊆ unitBall ((n : ℝ) + 1) ×ˢ Ioo (-T) 0 :=
        prod_mono (hshell_sub n) Subset.rfl
      have hmn : AEStronglyMeasurable (G_raw n)
          (volume.restrict (shell n ×ˢ Ioo (-T) 0)) :=
        (hG_raw_spec n).2.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hall : AEStronglyMeasurable (term n) volume :=
        (aestronglyMeasurable_indicator_iff hset).mpr hmn
      exact hall.mono_measure Measure.restrict_le_self
    have hsum_m : AEStronglyMeasurable (fun z ↦ ∑ n ∈ Finset.range N, term n z)
        (volume.restrict (unitBall R ×ˢ Ioo (-T) 0)) :=
      Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hterm_m n
    have hmem_Q : MeasurableSet (unitBall R ×ˢ Ioo (-T) 0) :=
      (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
    refine hsum_m.congr ?_
    filter_upwards [ae_restrict_mem hmem_Q] with z hz
    have hfl_lt : Nat.floor ‖z.1‖ < N := by
      have h1 : ‖z.1‖ < R := mem_unitBall_iff.mp hz.1
      have h2 : (Nat.floor ‖z.1‖ : ℝ) ≤ ‖z.1‖ := Nat.floor_le (norm_nonneg _)
      have h3 : (Nat.floor ‖z.1‖ : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt h2 (lt_of_lt_of_le h1 (Nat.le_ceil R))
      exact_mod_cast h3
    rw [Finset.sum_eq_single (Nat.floor ‖z.1‖)]
    · simp only [term, indicator_of_mem (show z ∈ shell (Nat.floor ‖z.1‖) ×ˢ Ioo (-T) 0 from
        ⟨rfl, hz.2⟩)]
      rfl
    · intro b _ hne
      simp only [term, indicator_of_notMem (show z ∉ shell b ×ˢ Ioo (-T) 0 from
        fun h ↦ hne.symm h.1)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hfl_lt)).elim
  have hagree_n : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (-T) 0),
      (fun x ↦ G_raw n (x, t)) =ᵐ[volume.restrict (unitBall R ∩ unitBall ((n : ℝ) + 1))]
        (fun x ↦ G_R (x, t)) := by
    intro n
    filter_upwards [(hG_raw_spec n).1, hsliceR] with t hwn htR
    have hopen : IsOpen (unitBall R ∩ unitBall ((n : ℝ) + 1)) :=
      (isOpen_euclidBall 0 R).inter (isOpen_euclidBall 0 _)
    exact (hwn.mono inter_subset_right).ae_eq hopen (htR.2.2.mono inter_subset_left)
  have hslice_ae : ∀ᵐ t ∂volume.restrict (Ioo (-T) 0),
      (fun x ↦ G (x, t)) =ᵐ[volume.restrict (unitBall R)] (fun x ↦ G_R (x, t)) := by
    filter_upwards [ae_all_iff.mpr hagree_n] with t ht
    change ∀ᵐ x ∂volume.restrict (unitBall R), G (x, t) = G_R (x, t)
    rw [ae_iff]
    have hsub : {x : Vec3 | ¬ G (x, t) = G_R (x, t)} ∩ unitBall R ⊆
        ⋃ n ∈ Finset.range N,
          ({x : Vec3 | ¬ G_raw n (x, t) = G_R (x, t)} ∩ (unitBall R ∩ unitBall ((n : ℝ) + 1))) := by
      intro x ⟨hne, hxR⟩
      have hfl_lt : Nat.floor ‖x‖ < N := by
        have h1 : ‖x‖ < R := mem_unitBall_iff.mp hxR
        have h2 : (Nat.floor ‖x‖ : ℝ) ≤ ‖x‖ := Nat.floor_le (norm_nonneg _)
        have h3 : (Nat.floor ‖x‖ : ℝ) < (N : ℝ) :=
          lt_of_le_of_lt h2 (lt_of_lt_of_le h1 (Nat.le_ceil R))
        exact_mod_cast h3
      refine mem_iUnion₂.mpr ⟨Nat.floor ‖x‖, Finset.mem_range.mpr hfl_lt, hne, hxR,
        hshell_sub _ rfl⟩
    have hm_uB : MeasurableSet (unitBall R) := (isOpen_euclidBall 0 R).measurableSet
    rw [Measure.restrict_apply' hm_uB]
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun n _ ↦ ?_
    have hm_inter : MeasurableSet (unitBall R ∩ unitBall ((n : ℝ) + 1)) :=
      hm_uB.inter (isOpen_euclidBall 0 _).measurableSet
    have h0 := ae_iff.mp (ht n)
    rwa [Measure.restrict_apply' hm_inter] at h0
  have hG_ae : G =ᵐ[volume.restrict (unitBall R ×ˢ Ioo (-T) 0)] G_R :=
    ae_eq_of_ae_slice_velGrad hG_meas hmeasR hslice_ae
  refine ⟨⟨E₀, hE₀_nn, ?_⟩, hG_meas, ?_, ?_, ?_⟩
  · filter_upwards [hsliceR, hslice_ae] with t ⟨hlp, hle, hw⟩ hae
    exact ⟨hlp, hle, hw.congr_ae EventuallyEq.rfl hae.symm⟩
  · exact hintR.congr_fun_ae (hG_ae.symm.mono fun z hz ↦ congr_arg velGradNormSq hz)
  · intro ψ hψ hψ_cs hψ_sub
    obtain ⟨hi, heq⟩ := hmomR ψ hψ hψ_cs hψ_sub
    have hcongr : (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (G_R z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
          π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =ᵐ[volume.restrict (unitBall R ×ˢ Ioo (-T) 0)]
        (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (G z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
          π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) :=
      hG_ae.mono fun z hz ↦ by simp [hz]
    exact ⟨hi.congr_fun_ae hcongr, (integral_congr_ae hcongr).symm.trans heq⟩
  · intro φ hφ
    filter_upwards [hleiR φ hφ, ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
    have hsub : unitBall R ×ˢ Ioo (-T) t ⊆ unitBall R ×ˢ Ioo (-T) 0 :=
      prod_mono Subset.rfl (Ioo_subset_Ioo_right ht_mem.2)
    have hG_ae_t : G =ᵐ[volume.restrict (unitBall R ×ˢ Ioo (-T) t)] G_R :=
      ae_restrict_of_ae_restrict_of_subset hsub hG_ae
    have heq_t : ∫ z in unitBall R ×ˢ Ioo (-T) t, velGradNormSq (G z) * φ z =
        ∫ z in unitBall R ×ˢ Ioo (-T) t, velGradNormSq (G_R z) * φ z :=
      integral_congr_ae (hG_ae_t.mono fun z hz ↦ by simp [hz])
    rwa [heq_t]

/-! ### Tail-shifted weak compactness wrappers and restriction helpers -/

/-- Weak $L^2(\mu)$ sequential compactness for `VelGrad3` when hypotheses hold eventually in $k$. -/
theorem exists_subseq_weak_velGrad_eventually {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsSeparable μ] {G : ℕ → α → VelGrad3} {C : ℝ} (_hC : 0 ≤ C)
    (hevent : ∀ᶠ k in atTop, AEStronglyMeasurable (G k) μ ∧
      Integrable (fun z ↦ velGradNormSq (G k z)) μ ∧
      (∫ z, velGradNormSq (G k z) ∂μ) ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : α → VelGrad3), StrictMono φ ∧
      AEStronglyMeasurable H μ ∧
      Integrable (fun z ↦ velGradNormSq (H z)) μ ∧
      (∫ z, velGradNormSq (H z) ∂μ) ≤ C ∧
      ∀ i j : Fin 3, ∀ h : α → ℝ, MemLp h 2 μ →
        Tendsto (fun k ↦ ∫ z, G (φ k) z i j * h z ∂μ) atTop (𝓝 (∫ z, H z i j * h z ∂μ)) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hevent
  obtain ⟨ψ, H, hψ_mono, hHm, hHint, hHle, hweak⟩ :=
    PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_subseq_weak_velGrad
      (μ := μ) (G := fun k ↦ G (k + K₀))
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1)
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.1)
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.2)
  exact ⟨fun k ↦ ψ k + K₀, H, fun i j hij ↦ Nat.add_lt_add_right (hψ_mono hij) K₀,
    hHm, hHint, hHle, hweak⟩

/-- Weak $L^{3/2}(\mu)$ sequential compactness when hypotheses hold eventually in $k$. -/
theorem exists_subseq_weak_l32_eventually {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [IsSeparable μ] {π : ℕ → α → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hevent : ∀ᶠ k in atTop, AEStronglyMeasurable (π k) μ ∧
      Integrable (fun z ↦ |π k z| ^ (3 / 2 : ℝ)) μ ∧
      (∫ z, |π k z| ^ (3 / 2 : ℝ) ∂μ) ≤ C) :
    ∃ (φ : ℕ → ℕ) (π' : α → ℝ), StrictMono φ ∧
      AEStronglyMeasurable π' μ ∧
      Integrable (fun z ↦ |π' z| ^ (3 / 2 : ℝ)) μ ∧
      (∫ z, |π' z| ^ (3 / 2 : ℝ) ∂μ) ≤ C ∧
      ∀ h : α → ℝ, MemLp h 3 μ →
        Tendsto (fun k ↦ ∫ z, π (φ k) z * h z ∂μ) atTop (𝓝 (∫ z, π' z * h z ∂μ)) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hevent
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨ψ, π', hψ_mono, hπ'm, hπ'int, hπ'le, hweak⟩ :=
    PaperLib.Analysis.Normed.Lp.exists_subseq_weak_lp hpq (μ := μ) (f := fun k ↦ π (k + K₀))
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1)
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.1)
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.2)
  have h3 : (ENNReal.ofReal (3 : ℝ)) = 3 := by norm_num
  exact ⟨fun k ↦ ψ k + K₀, π', fun i j hij ↦ Nat.add_lt_add_right (hψ_mono hij) K₀,
    hπ'm, hπ'int, hπ'le, fun h hh ↦ hweak h (h3 ▸ hh)⟩

private lemma setIntegral_mul_indicator_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E Q : Set α} (hE : MeasurableSet E) (hsub : E ⊆ Q) (F h : α → ℝ) :
    ∫ z in Q, F z * E.indicator h z ∂μ = ∫ z in E, F z * h z ∂μ := by
  have hpt : (fun z ↦ F z * E.indicator h z) = E.indicator (fun z ↦ F z * h z) :=
    funext fun z ↦ by by_cases hz : z ∈ E <;> simp [hz]
  rw [hpt, integral_indicator hE, Measure.restrict_restrict hE, inter_eq_self_of_subset_left hsub]

private lemma memLp_velGrad_entry_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → VelGrad3} (hGm : AEStronglyMeasurable G μ)
    (hGint : Integrable (fun z ↦ velGradNormSq (G z)) μ) (i j : Fin 3) :
    MemLp (fun z ↦ G z i j) 2 μ := by
  have hc : Continuous (fun M : VelGrad3 ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hm : AEStronglyMeasurable (fun z ↦ G z i j) μ := hc.comp_aestronglyMeasurable hGm
  refine (memLp_two_iff_integrable_sq hm).mpr (hGint.mono' (hm.pow 2) ?_)
  refine Eventually.of_forall fun z ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
  have h1 : G z i j ^ 2 ≤ ∑ k : Fin 3, G z i k ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ k : Fin 3, G z i k ^ 2) ≤ ∑ l : Fin 3, ∑ k : Fin 3, G z l k ^ 2 :=
    Finset.single_le_sum (f := fun l ↦ ∑ k : Fin 3, G z l k ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- Restriction of entrywise weak $L^2$ convergence to any measurable subset $E \subseteq Q$. -/
theorem weak_l2_velGrad_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E Q : Set α} (hE : MeasurableSet E) (hsub : E ⊆ Q)
    {G : ℕ → α → VelGrad3} {H : α → VelGrad3}
    (hweak : ∀ i j : Fin 3, ∀ h : α → ℝ, MemLp h 2 (μ.restrict Q) →
      Tendsto (fun k ↦ ∫ z in Q, G k z i j * h z ∂μ) atTop
        (𝓝 (∫ z in Q, H z i j * h z ∂μ))) :
    ∀ i j : Fin 3, ∀ h : α → ℝ, MemLp h 2 (μ.restrict E) →
      Tendsto (fun k ↦ ∫ z in E, G k z i j * h z ∂μ) atTop
        (𝓝 (∫ z in E, H z i j * h z ∂μ)) := by
  intro i j h hh
  have hind_lp : MemLp (E.indicator h) 2 (μ.restrict Q) := by
    rw [memLp_indicator_iff_restrict hE.nullMeasurableSet, Measure.restrict_restrict hE,
      inter_eq_self_of_subset_left hsub]
    exact hh
  have hres := hweak i j (E.indicator h) hind_lp
  rw [setIntegral_mul_indicator_eq hE hsub (fun z ↦ H z i j) h] at hres
  exact hres.congr fun k ↦ setIntegral_mul_indicator_eq hE hsub (fun z ↦ G k z i j) h

/-- Restriction of weak $L^{3/2}$ convergence to any measurable subset $E \subseteq Q$. -/
theorem weak_l32_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E Q : Set α} (hE : MeasurableSet E) (hsub : E ⊆ Q)
    {π : ℕ → α → ℝ} {π' : α → ℝ}
    (hweak : ∀ h : α → ℝ, MemLp h 3 (μ.restrict Q) →
      Tendsto (fun k ↦ ∫ z in Q, π k z * h z ∂μ) atTop (𝓝 (∫ z in Q, π' z * h z ∂μ))) :
    ∀ h : α → ℝ, MemLp h 3 (μ.restrict E) →
      Tendsto (fun k ↦ ∫ z in E, π k z * h z ∂μ) atTop (𝓝 (∫ z in E, π' z * h z ∂μ)) := by
  intro h hh
  have hind_lp : MemLp (E.indicator h) 3 (μ.restrict Q) := by
    rw [memLp_indicator_iff_restrict hE.nullMeasurableSet, Measure.restrict_restrict hE,
      inter_eq_self_of_subset_left hsub]
    exact hh
  have hres := hweak (E.indicator h) hind_lp
  rw [setIntegral_mul_indicator_eq hE hsub π' h] at hres
  exact hres.congr fun k ↦ setIntegral_mul_indicator_eq hE hsub (π k) h

/-! ### Diagonal extraction bundle and proof -/

/-- Bundled output of diagonal compactness extraction on invading slabs. -/
structure InvadingLimits (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3)
    (π : ℕ → Spacetime3 → ℝ) where
  /-- Strictly increasing diagonal subsequence index map. -/
  φ : ℕ → ℕ
  /-- Fast subsequence of `φ` whose pointwise limit defines `v`. -/
  ψ : ℕ → ℕ
  /-- Global weak velocity gradient for each original solution `(u k, π k)`. -/
  G : ℕ → Spacetime3 → VelGrad3
  /-- Global limit velocity field on $\mathbb{R}^3 \times (-\infty, 0]$. -/
  v : Spacetime3 → Vec3
  /-- Global limit weak velocity gradient field. -/
  H : Spacetime3 → VelGrad3
  /-- Global limit pressure field. -/
  π' : Spacetime3 → ℝ
  /-- `φ` is strictly increasing. -/
  φ_mono : StrictMono φ
  /-- `ψ` is strictly increasing. -/
  ψ_mono : StrictMono ψ
  /-- Each `G k` is a global weak velocity gradient for `(u k, π k)` on `(-T k, 0)`. -/
  global_G : ∀ k, IsGlobalVelGradOnSlab (T k) (u k) (G k) (π k)
  /-- Uniform-in-time $L^{9/8}(B_a)$ convergence $u_{\varphi(k)} \to v$ on $[-a^2, 0]$. -/
  uniform_l98 : ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc (-(a ^ 2)) 0,
    IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall a) volume ∧
      (∫ x in unitBall a, ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) < ε
  /-- Pointwise a.e. slice convergence along `φ ∘ ψ` at EVERY $t \in [-a^2, 0]$. -/
  ae_slice_tendsto : ∀ a : ℝ, 0 < a → ∀ t ∈ Icc (-(a ^ 2)) 0,
    ∀ᵐ x ∂volume.restrict (unitBall a),
      Tendsto (fun j ↦ u (φ (ψ j)) (x, t)) atTop (𝓝 (v (x, t)))
  /-- Joint a.e. convergence along `φ ∘ ψ` on every cylinder $B_R \times (-S, 0)$. -/
  ae_cyl_tendsto : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    ∀ᵐ z ∂volume.restrict (unitBall R ×ˢ Ioo (-S) 0),
      Tendsto (fun j ↦ u (φ (ψ j)) z) atTop (𝓝 (v z))
  /-- Joint `AEStronglyMeasurable` for `v` on every cylinder $B_R \times (-S, 0)$. -/
  v_meas : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    AEStronglyMeasurable v (volume.restrict (unitBall R ×ˢ Ioo (-S) 0))
  /-- `AEStronglyMeasurable` for `H` on every cylinder $B_R \times (-S, 0)$. -/
  H_meas : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    AEStronglyMeasurable H (volume.restrict (unitBall R ×ˢ Ioo (-S) 0))
  /-- Square integrability of `H` on every cylinder $B_R \times (-S, 0)$. -/
  H_int : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    IntegrableOn (fun z ↦ velGradNormSq (H z)) (unitBall R ×ˢ Ioo (-S) 0) volume
  /-- Entrywise weak $L^2$ convergence $G_{\varphi(k)} \rightharpoonup H$ on every cylinder. -/
  G_weak : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ, MemLp h 2 (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)) →
      Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, G (φ k) z i j * h z) atTop
        (𝓝 (∫ z in unitBall R ×ˢ Ioo (-S) 0, H z i j * h z))
  /-- `AEStronglyMeasurable` for `π'` on every cylinder $B_R \times (-S, 0)$. -/
  π'_meas : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    AEStronglyMeasurable π' (volume.restrict (unitBall R ×ˢ Ioo (-S) 0))
  /-- $L^{3/2}$ integrability of `π'` on every cylinder $B_R \times (-S, 0)$. -/
  π'_int : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    IntegrableOn (fun z ↦ |π' z| ^ (3 / 2 : ℝ)) (unitBall R ×ˢ Ioo (-S) 0) volume
  /-- Weak $L^{3/2}$ convergence $\pi_{\varphi(k)} \rightharpoonup \pi'$ on every cylinder. -/
  π_weak : ∀ R : ℝ, 0 < R → ∀ S : ℝ, 0 < S →
    ∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)) →
      Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, π (φ k) z * h z) atTop
        (𝓝 (∫ z in unitBall R ×ˢ Ioo (-S) 0, π' z * h z))

private lemma exists_shell_index_of_mem_cyl {R S : ℝ} :
    ∃ m : ℕ, R ≤ (m : ℝ) + 1 ∧ S ≤ ((m : ℝ) + 1) ^ 2 := by
  let m : ℕ := max (Nat.ceil R) (Nat.ceil S)
  refine ⟨m, ?_, ?_⟩
  · have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h2 : (Nat.ceil R : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  · have h1 : S ≤ (Nat.ceil S : ℝ) := Nat.le_ceil S
    have h2 : (Nat.ceil S : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

private lemma subset_unitParabolicCyl_of_le {R S : ℝ} {m : ℕ}
    (hR : R ≤ (m : ℝ) + 1) (hS : S ≤ ((m : ℝ) + 1) ^ 2) :
    unitBall R ×ˢ Ioo (-S) 0 ⊆ unitParabolicCyl ((m : ℝ) + 1) := by
  intro z hz
  rw [mem_unitParabolicCyl_iff]
  exact ⟨(mem_unitBall_iff.mp hz.1).trans_le hR, by linarith [hz.2.1], hz.2.2⟩

private lemma exists_fast_cauchy_subseq
    {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3}
    (hT_tend : Tendsto T atTop atTop)
    (hcauchy : ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      ∀ t ∈ Icc (-(((m : ℝ) + 1) ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall ((m : ℝ) + 1)) volume ∧
        (∫ x in unitBall ((m : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ)) < ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ j : ℕ, 4 * ((j : ℝ) + 1) ^ 2 < T (ψ j)) ∧
      (∀ j : ℕ, ∀ k ≥ ψ j, ∀ l ≥ ψ j, ∀ t ∈ Icc (-(((j : ℝ) + 1) ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall ((j : ℝ) + 1)) volume ∧
        IntegrableOn (fun x ↦ ‖u k (x, t) - u l (x, t)‖)
          (unitBall ((j : ℝ) + 1)) volume ∧
        (∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖) < (1 / 2 : ℝ) ^ j) := by
  classical
  let rad : ℕ → ℝ := fun j ↦
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j / (volume.real (unitBall ((j : ℝ) + 1)) + 1)
  have hrad_pos : ∀ j, 0 < rad j := fun j ↦ by
    dsimp [rad]
    have hnn : 0 ≤ volume.real (unitBall ((j : ℝ) + 1)) := measureReal_nonneg
    positivity
  let eps : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j * (rad j) ^ (1 / 8 : ℝ)
  have heps_pos : ∀ j, 0 < eps j := fun j ↦ by
    dsimp [eps]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (hrad_pos j) _)
  have hN_exists : ∀ j : ℕ, ∃ N : ℕ,
      (∀ k ≥ N, 4 * ((j : ℝ) + 1) ^ 2 < T k) ∧
      (∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Icc (-(((j : ℝ) + 1) ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall ((j : ℝ) + 1)) volume ∧
        (∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ)) < eps j) := by
    intro j
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hT_tend.eventually_gt_atTop (4 * ((j : ℝ) + 1) ^ 2))
    obtain ⟨N₂, hN₂⟩ := hcauchy j (eps j) (heps_pos j)
    exact ⟨max N₁ N₂, fun k hk ↦ hN₁ k (le_trans (le_max_left _ _) hk),
      fun k hk l hl t ht ↦ hN₂ k (le_trans (le_max_right _ _) hk)
        l (le_trans (le_max_right _ _) hl) t ht⟩
  let base : ℕ → ℕ := fun j ↦ Classical.choose (hN_exists j)
  have hbase : ∀ j,
      (∀ k ≥ base j, 4 * ((j : ℝ) + 1) ^ 2 < T k) ∧
      (∀ k ≥ base j, ∀ l ≥ base j, ∀ t ∈ Icc (-(((j : ℝ) + 1) ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall ((j : ℝ) + 1)) volume ∧
        (∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ)) < eps j) :=
    fun j ↦ Classical.choose_spec (hN_exists j)
  let ψ : ℕ → ℕ := Nat.rec (base 0) fun j prev ↦ max (prev + 1) (base (j + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ by
    change ψ j < max (ψ j + 1) (base (j + 1))
    exact Nat.lt_of_succ_le (le_max_left _ _)
  have hbase_le : ∀ j, base j ≤ ψ j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  refine ⟨ψ, hψ_mono, fun j ↦ (hbase j).1 (ψ j) (hbase_le j), fun j k hk l hl t ht ↦ ?_⟩
  obtain ⟨h98_int, h98_lt⟩ :=
    (hbase j).2 k (le_trans (hbase_le j) hk) l (le_trans (hbase_le j) hl) t ht
  have hB_meas : MeasurableSet (unitBall ((j : ℝ) + 1)) :=
    (isOpen_euclidBall 0 _).measurableSet
  have hB_fin : volume (unitBall ((j : ℝ) + 1)) < ⊤ := by
    rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top
  have _ : IsFiniteMeasure (volume.restrict (unitBall ((j : ℝ) + 1))) := ⟨by
    rwa [Measure.restrict_apply_univ]⟩
  have hnorm_meas : AEStronglyMeasurable (fun x ↦ ‖u k (x, t) - u l (x, t)‖)
      (volume.restrict (unitBall ((j : ℝ) + 1))) := by
    have hpow := h98_int.aestronglyMeasurable
    have hcont : Continuous (fun y : ℝ ↦ y ^ (8 / 9 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    refine (hcont.comp_aestronglyMeasurable hpow).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hdom_int : IntegrableOn
      (fun x ↦ rad j + ((rad j) ^ (1 / 8 : ℝ))⁻¹ * ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ))
      (unitBall ((j : ℝ) + 1)) volume :=
    (integrableOn_const (hs := hB_fin.ne)).add (h98_int.const_mul _)
  have hl1_int : IntegrableOn (fun x ↦ ‖u k (x, t) - u l (x, t)‖)
      (unitBall ((j : ℝ) + 1)) volume := by
    refine hdom_int.mono' hnorm_meas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_add_rpow_nine_eighths (norm_nonneg _) (hrad_pos j)
  refine ⟨h98_int, hl1_int, ?_⟩
  have hmon : (∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖) ≤
      ∫ x in unitBall ((j : ℝ) + 1),
        (rad j + ((rad j) ^ (1 / 8 : ℝ))⁻¹ * ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ)) :=
    setIntegral_mono_on hl1_int hdom_int hB_meas fun x _ ↦
      le_add_rpow_nine_eighths (norm_nonneg _) (hrad_pos j)
  have heval : (∫ x in unitBall ((j : ℝ) + 1),
      (rad j + ((rad j) ^ (1 / 8 : ℝ))⁻¹ * ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ))) =
      volume.real (unitBall ((j : ℝ) + 1)) * rad j +
        ((rad j) ^ (1 / 8 : ℝ))⁻¹ *
          ∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ) := by
    rw [integral_add (integrableOn_const (hs := hB_fin.ne)) (h98_int.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul]
  have hterm1 : volume.real (unitBall ((j : ℝ) + 1)) * rad j ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    dsimp [rad]
    have hpos : 0 < volume.real (unitBall ((j : ℝ) + 1)) + 1 := by
      linarith [measureReal_nonneg (μ := (volume : Measure Vec3)) (s := unitBall ((j : ℝ) + 1))]
    rw [mul_div_assoc', div_le_iff₀ hpos]
    have hnn : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by positivity
    nlinarith
  have hterm2 : ((rad j) ^ (1 / 8 : ℝ))⁻¹ *
      (∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ)) <
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    have hrp : 0 < (rad j) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (hrad_pos j) _
    calc ((rad j) ^ (1 / 8 : ℝ))⁻¹ *
          (∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ))
        < ((rad j) ^ (1 / 8 : ℝ))⁻¹ * eps j :=
          mul_lt_mul_of_pos_left h98_lt (inv_pos.mpr hrp)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
          dsimp [eps]
          field_simp [hrp.ne']
  have hsum : volume.real (unitBall ((j : ℝ) + 1)) * rad j +
      ((rad j) ^ (1 / 8 : ℝ))⁻¹ *
        (∫ x in unitBall ((j : ℝ) + 1), ‖u k (x, t) - u l (x, t)‖ ^ (9 / 8 : ℝ)) <
      (1 / 2 : ℝ) ^ j := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    linarith
  linarith

/-- Main diagonal compactness theorem: extracts a single subsequence `φ`, a fast subsequence `ψ`
of `φ`, global weak velocity gradients `G k`, and global limit fields `(v, H, π')` on
$\mathbb{R}^3 \times (-\infty, 0]$. -/
theorem exists_invading_diagonal_limits {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3}
    {π : ℕ → Spacetime3 → ℝ}
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M) :
    Nonempty (InvadingLimits T u π) := by
  classical
  let G : ℕ → Spacetime3 → VelGrad3 := fun k ↦
    Classical.choose (exists_global_weakVelGrad_on_slab (hsw k))
  have hG : ∀ k, IsGlobalVelGradOnSlab (T k) (u k) (G k) (π k) :=
    fun k ↦ Classical.choose_spec (exists_global_weakVelGrad_on_slab (hsw k))
  let Q : ℕ → Set Spacetime3 := fun m ↦ unitParabolicCyl ((m : ℝ) + 1)
  have hQ_meas : ∀ m, MeasurableSet (Q m) := fun m ↦ measurableSet_parabolicCyl (0, 0) _
  have hQ_mono : ∀ m n, m ≤ n → Q m ⊆ Q n := fun m n hmn ↦
    parabolicCyl_mono (z₀ := (0, 0)) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hQ_fin : ∀ m, volume (Q m) < ⊤ := fun m ↦ volume_parabolicCyl_lt_top (0, 0) _
  let P : ℕ → (ℕ → ℕ) → Prop := fun m s ↦
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Icc (-(((m : ℝ) + 1) ^ 2)) 0,
      IntegrableOn (fun x ↦ ‖u (s k) (x, t) - u (s l) (x, t)‖ ^ (9 / 8 : ℝ))
        (unitBall ((m : ℝ) + 1)) volume ∧
      (∫ x in unitBall ((m : ℝ) + 1), ‖u (s k) (x, t) - u (s l) (x, t)‖ ^ (9 / 8 : ℝ)) < ε) ∧
    (∃ H_m : Spacetime3 → VelGrad3,
      AEStronglyMeasurable H_m (volume.restrict (Q m)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (H_m z)) (Q m) volume ∧
      ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ, MemLp h 2 (volume.restrict (Q m)) →
        Tendsto (fun k ↦ ∫ z in Q m, G (s k) z i j * h z) atTop
          (𝓝 (∫ z in Q m, H_m z i j * h z))) ∧
    (∃ π_m : Spacetime3 → ℝ,
      AEStronglyMeasurable π_m (volume.restrict (Q m)) ∧
      IntegrableOn (fun z ↦ |π_m z| ^ (3 / 2 : ℝ)) (Q m) volume ∧
      ∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (Q m)) →
        Tendsto (fun k ↦ ∫ z in Q m, π (s k) z * h z) atTop
          (𝓝 (∫ z in Q m, π_m z * h z)))
  have hstep : ∀ m (s : ℕ → ℕ), StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ P m (s ∘ r) := by
    intro m s hs
    have hs_tend : Tendsto s atTop atTop := hs.tendsto_atTop
    have hT_s : Tendsto (fun k ↦ T (s k)) atTop atTop := hT_tend.comp hs_tend
    let a : ℝ := (m : ℝ) + 1
    have ha : 0 < a := by positivity
    -- Step 1: uniform Cauchy in L^{9/8}(B_a)
    obtain ⟨M₂, hM₂_nn, hM₂_ev⟩ := hbdd (0, 0) le_rfl (2 * a) (by positivity)
    have hT_ev : ∀ᶠ k in atTop, 4 * a ^ 2 ≤ T (s k) :=
      hT_s.eventually_ge_atTop (4 * a ^ 2)
    have hsw_ev : ∀ᶠ k in atTop,
        IsSuitableWeakSolutionOn (unitBall (2 * a)) (-T (s k)) 0 (u (s k)) (π (s k)) :=
      Eventually.of_forall fun k ↦ (hsw (s k)).2 (2 * a) (by positivity)
    obtain ⟨r₁, hr₁_mono, hcauchy₁⟩ := exists_subseq_uniform_l98_cauchy_on_ball ha hM₂_nn
      (T := fun k ↦ T (s k)) (u := fun k ↦ u (s k)) (π := fun k ↦ π (s k))
      hT_ev hsw_ev (hs_tend.eventually hM₂_ev)
    -- Step 2: weak L^2 compactness for G on Q m
    obtain ⟨M₁, hM₁_nn, hM₁_ev⟩ := hbdd (0, 0) le_rfl a ha
    have hs₁_tend : Tendsto (s ∘ r₁) atTop atTop := hs_tend.comp hr₁_mono.tendsto_atTop
    have hG_ev : ∀ᶠ k in atTop,
        AEStronglyMeasurable (G (s (r₁ k))) (volume.restrict (Q m)) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G (s (r₁ k)) z)) (Q m) volume ∧
        (∫ z in Q m, velGradNormSq (G (s (r₁ k)) z)) ≤ a * M₁ := by
      have hTa := (hT_tend.comp hs₁_tend).eventually_ge_atTop (a ^ 2)
      filter_upwards [hTa, hs₁_tend.eventually hM₁_ev] with k hTk hMk
      dsimp only [Function.comp_apply] at hTk hMk
      have hsubQ : Q m ⊆ unitBall a ×ˢ Ioo (-T (s (r₁ k))) 0 := by
        intro z hz
        rw [mem_unitParabolicCyl_iff] at hz
        exact ⟨mem_unitBall_iff.mpr hz.1, by linarith [hz.2.1], hz.2.2⟩
      have hGk := hG (s (r₁ k)) a ha
      have hm_k : AEStronglyMeasurable (G (s (r₁ k))) (volume.restrict (Q m)) :=
        hGk.2.1.mono_measure (Measure.restrict_mono hsubQ le_rfl)
      have hint_k : IntegrableOn (fun z ↦ velGradNormSq (G (s (r₁ k)) z)) (Q m) volume :=
        hGk.2.2.1.mono_set hsubQ
      have hE_le : scaledDirichletE (u (s (r₁ k))) (0, 0) a ≤ M₁ := by
        have hA := scaledEnergyA_nonneg (u (s (r₁ k))) (0, 0) ha.le
        have hC := essScaledC_nonneg (u (s (r₁ k))) (0, 0) a
        have hD := essScaledD_nonneg (π (s (r₁ k))) (0, 0) a
        linarith [hMk.2]
      have hhw : ∀ᵐ t ∂volume.restrict (Ioo ((0 : ℝ) - a ^ 2) 0),
          HasWeakVelGradOn (euclidBall 0 a)
            (fun x ↦ u (s (r₁ k)) (x, t)) (fun x ↦ G (s (r₁ k)) (x, t)) := by
        obtain ⟨_, _, hslice⟩ := hGk.1
        have hIsub : Ioo ((0 : ℝ) - a ^ 2) 0 ⊆ Ioo (-T (s (r₁ k))) 0 :=
          Ioo_subset_Ioo_left (by linarith)
        exact (ae_restrict_of_ae_restrict_of_subset hIsub hslice).mono fun _ ht ↦ ht.2.2
      have hE_eq := scaledDirichletE_eq_of_hasWeakVelGradOn (z₀ := (0, 0)) (r := a) hint_k hhw
      have hle : ∫ z in Q m, velGradNormSq (G (s (r₁ k)) z) ≤ a * M₁ := by
        have h1 : a⁻¹ * ∫ z in Q m, velGradNormSq (G (s (r₁ k)) z) ≤ M₁ := hE_eq ▸ hE_le
        exact (inv_mul_le_iff₀ ha).mp h1
      exact ⟨hm_k, hint_k, hle⟩
    obtain ⟨r₂, H_m, hr₂_mono, hHm_m, hHm_int, _, hG_weak⟩ :=
      exists_subseq_weak_velGrad_eventually (μ := volume.restrict (Q m))
        (G := fun k ↦ G (s (r₁ k))) (mul_nonneg ha.le hM₁_nn) hG_ev
    -- Step 3: weak L^{3/2} compactness for π on Q m
    have hs₂_tend : Tendsto (s ∘ r₁ ∘ r₂) atTop atTop :=
      hs₁_tend.comp hr₂_mono.tendsto_atTop
    have _ : IsFiniteMeasure (volume.restrict (Q m)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hQ_fin m⟩
    have hπ_ev : ∀ᶠ k in atTop,
        AEStronglyMeasurable (π (s (r₁ (r₂ k)))) (volume.restrict (Q m)) ∧
        IntegrableOn (fun z ↦ |π (s (r₁ (r₂ k))) z| ^ (3 / 2 : ℝ)) (Q m) volume ∧
        (∫ z in Q m, |π (s (r₁ (r₂ k))) z| ^ (3 / 2 : ℝ)) ≤ a ^ 2 * M₁ := by
      have hTa := (hT_tend.comp hs₂_tend).eventually_ge_atTop (a ^ 2)
      filter_upwards [hTa, hs₂_tend.eventually hM₁_ev] with k hTk hMk
      dsimp only [Function.comp_apply] at hTk hMk
      have hsubQ : Q m ⊆ unitBall a ×ˢ Ioo (-T (s (r₁ (r₂ k)))) 0 := by
        intro z hz
        rw [mem_unitParabolicCyl_iff] at hz
        exact ⟨mem_unitBall_iff.mpr hz.1, by linarith [hz.2.1], hz.2.2⟩
      have hswk := isSuitableWeakSolutionOn_iff.mp ((hsw (s (r₁ (r₂ k)))).2 a ha)
      have hm_k : AEStronglyMeasurable (π (s (r₁ (r₂ k)))) (volume.restrict (Q m)) :=
        hswk.2.2.2.1.mono_measure (Measure.restrict_mono hsubQ le_rfl)
      have hint_k : IntegrableOn (fun z ↦ |π (s (r₁ (r₂ k))) z| ^ (3 / 2 : ℝ)) (Q m) volume :=
        hswk.2.2.2.2.1.mono_set hsubQ
      have hD_le : scaledPressureD (π (s (r₁ (r₂ k)))) (0, 0) a ≤ M₁ := by
        have hA := scaledEnergyA_nonneg (u (s (r₁ (r₂ k)))) (0, 0) ha.le
        have hC := essScaledC_nonneg (u (s (r₁ (r₂ k)))) (0, 0) a
        have hE := essScaledE_nonneg (u (s (r₁ (r₂ k)))) (0, 0) ha.le
        linarith [hMk.2]
      rw [scaledPressureD_apply] at hD_le
      have hle : ∫ z in Q m, |π (s (r₁ (r₂ k))) z| ^ (3 / 2 : ℝ) ≤ a ^ 2 * M₁ :=
        (inv_mul_le_iff₀ (sq_pos_of_pos ha)).mp hD_le
      exact ⟨hm_k, hint_k, hle⟩
    obtain ⟨r₃, π_m, hr₃_mono, hπm_m, hπm_int, _, hπ_weak⟩ :=
      exists_subseq_weak_l32_eventually (μ := volume.restrict (Q m))
        (π := fun k ↦ π (s (r₁ (r₂ k)))) (mul_nonneg (sq_nonneg a) hM₁_nn) hπ_ev
    refine ⟨r₁ ∘ r₂ ∘ r₃, hr₁_mono.comp (hr₂_mono.comp hr₃_mono), ?_, ?_, ?_⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := hcauchy₁ ε hε
      exact ⟨N, fun k hk l hl t ht ↦
        hN (r₂ (r₃ k)) (le_trans hk ((hr₂_mono.comp hr₃_mono).id_le k))
          (r₂ (r₃ l)) (le_trans hl ((hr₂_mono.comp hr₃_mono).id_le l)) t ht⟩
    · exact ⟨H_m, hHm_m, hHm_int, fun i j h hh ↦
        (hG_weak i j h hh).comp hr₃_mono.tendsto_atTop⟩
    · exact ⟨π_m, hπm_m, hπm_int, hπ_weak⟩
  have hsub : ∀ m {s r : ℕ → ℕ}, StrictMono r → P m s → P m (s ∘ r) := by
    intro m s r hr ⟨hc, ⟨H_m, hHm_m, hHm_i, hHm_w⟩, ⟨π_m, hπm_m, hπm_i, hπm_w⟩⟩
    refine ⟨fun ε hε ↦ ?_, ⟨H_m, hHm_m, hHm_i, fun i j h hh ↦
        (hHm_w i j h hh).comp hr.tendsto_atTop⟩,
      ⟨π_m, hπm_m, hπm_i, fun h hh ↦ (hπm_w h hh).comp hr.tendsto_atTop⟩⟩
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun k hk l hl t ht ↦
      hN (r k) (le_trans hk (hr.id_le k)) (r l) (le_trans hl (hr.id_le l)) t ht⟩
  have htail : ∀ m {s : ℕ → ℕ} (N : ℕ), P m (fun k ↦ s (k + N)) → P m s := by
    intro m s N ⟨hc, ⟨H_m, hHm_m, hHm_i, hHm_w⟩, ⟨π_m, hπm_m, hπm_i, hπm_w⟩⟩
    refine ⟨fun ε hε ↦ ?_, ⟨H_m, hHm_m, hHm_i, fun i j h hh ↦ ?_⟩,
      ⟨π_m, hπm_m, hπm_i, fun h hh ↦ ?_⟩⟩
    · obtain ⟨M, hM⟩ := hc ε hε
      refine ⟨M + N, fun k hk l hl t ht ↦ ?_⟩
      have h := hM (k - N) (by omega) (l - N) (by omega) t ht
      simpa only [Nat.sub_add_cancel (show N ≤ k by omega),
        Nat.sub_add_cancel (show N ≤ l by omega)] using h
    · exact (tendsto_add_atTop_iff_nat N).mp (hHm_w i j h hh)
    · exact (tendsto_add_atTop_iff_nat N).mp (hπm_w h hh)
  obtain ⟨φ, hφ_mono, hPφ⟩ := exists_diag_subseq P hstep hsub htail
  -- Extract fast subsequence ψ of φ for pointwise construction of v
  obtain ⟨ψ, hψ_mono, hT_ψ, hψ_cauchy⟩ := exists_fast_cauchy_subseq
    (T := fun k ↦ T (φ k)) (u := fun k ↦ u (φ k))
    (hT_tend.comp hφ_mono.tendsto_atTop) (fun m ↦ (hPφ m).1)
  let v : Spacetime3 → Vec3 := fun z ↦ limUnder atTop (fun j ↦ u (φ (ψ j)) z)
  -- Slicewise a.e. pointwise convergence along φ ∘ ψ at EVERY t ∈ [-(m+1)^2, 0]
  have hslice_conv : ∀ m : ℕ, ∀ t ∈ Icc (-(((m : ℝ) + 1) ^ 2)) 0,
      ∀ᵐ x ∂volume.restrict (unitBall ((m : ℝ) + 1)),
        Tendsto (fun j ↦ u (φ (ψ j)) (x, t)) atTop (𝓝 (v (x, t))) := by
    intro m t ht
    let f : ℕ → Vec3 → ℝ≥0∞ := fun j x ↦
      ‖u (φ (ψ (m + j + 1))) (x, t) - u (φ (ψ (m + j))) (x, t)‖ₑ
    have hf_meas : ∀ j, AEMeasurable (f j) (volume.restrict (unitBall ((m : ℝ) + 1))) := by
      intro j
      have ht_j : t ∈ Icc (-((((m + j : ℕ) : ℝ) + 1) ^ 2)) 0 :=
        ⟨by
          have hle : ((m : ℝ) + 1) ≤ ((m + j : ℕ) : ℝ) + 1 := by
            push_cast; linarith
          nlinarith [ht.1], ht.2⟩
      have hint_j := (hψ_cauchy (m + j) (ψ (m + j + 1)) (hψ_mono (Nat.lt_succ_self _)).le
        (ψ (m + j)) le_rfl t ht_j).2.1
      have hB_sub : unitBall ((m : ℝ) + 1) ⊆ unitBall (((m + j : ℕ) : ℝ) + 1) := by
        rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
        exact ball_subset_ball (by push_cast; linarith)
      exact (hint_j.mono_set hB_sub).aestronglyMeasurable.eNorm.congr
        (Eventually.of_forall fun x ↦ by simp [f, eNorm_eq_nnNorm])
    have htsum_lt : (∫⁻ x in unitBall ((m : ℝ) + 1), ∑' j, f j x) < ⊤ := by
      rw [lintegral_tsum hf_meas]
      have hterm : ∀ j, ∫⁻ x in unitBall ((m : ℝ) + 1), f j x ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + j)) := by
        intro j
        have ht_j : t ∈ Icc (-((((m + j : ℕ) : ℝ) + 1) ^ 2)) 0 :=
          ⟨by
            have hle : ((m : ℝ) + 1) ≤ ((m + j : ℕ) : ℝ) + 1 := by push_cast; linarith
            nlinarith [ht.1], ht.2⟩
        have hB_sub : unitBall ((m : ℝ) + 1) ⊆ unitBall (((m + j : ℕ) : ℝ) + 1) := by
          rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
          exact ball_subset_ball (by push_cast; linarith)
        obtain ⟨_, hint_j, hlt_j⟩ := hψ_cauchy (m + j) (ψ (m + j + 1))
          (hψ_mono (Nat.lt_succ_self _)).le (ψ (m + j)) le_rfl t ht_j
        calc ∫⁻ x in unitBall ((m : ℝ) + 1), f j x
            ≤ ∫⁻ x in unitBall (((m + j : ℕ) : ℝ) + 1), f j x :=
              lintegral_mono_set hB_sub
          _ = ENNReal.ofReal (∫ x in unitBall (((m + j : ℕ) : ℝ) + 1),
                ‖u (φ (ψ (m + j + 1))) (x, t) - u (φ (ψ (m + j))) (x, t)‖) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint_j
                (Eventually.of_forall fun _ ↦ norm_nonneg _)]
              refine lintegral_congr fun x ↦ ?_
              simp [f, ofReal_norm]
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + j)) := ENNReal.ofReal_le_ofReal hlt_j.le
      calc ∑' j, ∫⁻ x in unitBall ((m : ℝ) + 1), f j x
          ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + j)) := tsum_le_tsum hterm
        _ ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
            refine tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal ?_
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left j m)
        _ < ⊤ := by
            have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
              summable_geometric_of_lt_one (by norm_num) (by norm_num)
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
            exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂volume.restrict (unitBall ((m : ℝ) + 1)), ∑' j, f j x < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hf_meas) htsum_lt.ne
    filter_upwards [hae_fin] with x hx
    have hnn : Summable (fun j ↦ ‖u (φ (ψ (m + j + 1))) (x, t) -
        u (φ (ψ (m + j))) (x, t)‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [f, eNorm_eq_nnNorm] using hx.ne)
    have hsum_dist : Summable (fun j ↦
        dist (u (φ (ψ (j + m))) (x, t)) (u (φ (ψ (j.succ + m))) (x, t))) := by
      refine (NNReal.summable_coe.mpr hnn).congr fun j ↦ ?_
      rw [dist_eq_norm, norm_sub_rev, show m + j = j + m by omega,
        show j + m + 1 = j.succ + m by omega]
      rfl
    have hcauchy_x : CauchySeq (fun j ↦ u (φ (ψ (j + m))) (x, t)) :=
      cauchySeq_of_summable_dist hsum_dist
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    have hL' : Tendsto (fun j ↦ u (φ (ψ j)) (x, t)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat m).mp hL
    have heq : v (x, t) = L := hL'.limUnder_eq
    rwa [heq]
  -- Helper: slicewise AEStronglyMeasurable of u (φ k) (·, t) for large k
  have hu_slice_meas : ∀ a : ℝ, 0 < a → ∀ k : ℕ, a ^ 2 < T k → ∀ t ∈ Icc (-(a ^ 2)) 0,
      AEStronglyMeasurable (fun x ↦ u k (x, t)) (volume.restrict (unitBall a)) := by
    intro a ha k hTk t ht
    have hloc := (isSuitableWeakSolutionOn_iff.mp ((hsw k).2 (2 * a) (by positivity))).2.2.2.2.2.1
      t ⟨by linarith [ht.1], ht.2⟩
    have hsub_cl : closedBall (0 : Vec3) a ⊆ unitBall (2 * a) := by
      rw [unitBall_def, euclidBall_def]; exact closedBall_subset_ball (by linarith)
    exact ((hloc.integrableOn_compact_subset hsub_cl (isCompact_closedBall _ _)).mono_set
      (by rw [unitBall_def, euclidBall_def]; exact ball_subset_closedBall)).aestronglyMeasurable
  -- Joint a.e. convergence and measurability of v on every Q m
  have hQ_conv : ∀ m : ℕ, ∀ᵐ z ∂volume.restrict (Q m),
      Tendsto (fun j ↦ u (φ (ψ j)) z) atTop (𝓝 (v z)) := by
    intro m
    have hprod : (volume : Measure Spacetime3).restrict (Q m) =
        (volume.restrict (unitBall ((m : ℝ) + 1))).prod
          (volume.restrict (Ioo (-(((m : ℝ) + 1) ^ 2)) 0)) := by
      rw [show Q m = unitBall ((m : ℝ) + 1) ×ˢ Ioo (-(((m : ℝ) + 1) ^ 2)) 0 by
        simp [Q, unitParabolicCyl_def, parabolicCyl_def, unitBall_def, euclidBall_def],
        Measure.volume_eq_prod, Measure.prod_restrict]
    let f : ℕ → Spacetime3 → ℝ≥0∞ := fun j z ↦
      ‖u (φ (ψ (m + j + 1))) z - u (φ (ψ (m + j))) z‖ₑ
    have hf_meas : ∀ j, AEMeasurable (f j) (volume.restrict (Q m)) := by
      intro j
      have hT1 : ((m : ℝ) + 1) ^ 2 < T (φ (ψ (m + j))) := by
        have h1 := hT_ψ (m + j)
        have hle : ((m : ℝ) + 1) ≤ ((m + j : ℕ) : ℝ) + 1 := by push_cast; linarith
        nlinarith
      have hT2 : ((m : ℝ) + 1) ^ 2 < T (φ (ψ (m + j + 1))) := by
        have h1 := hT_ψ (m + j + 1)
        have hle : ((m : ℝ) + 1) ≤ ((m + j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        nlinarith
      have hsub1 : Q m ⊆ unitBall ((m : ℝ) + 1) ×ˢ Ioo (-T (φ (ψ (m + j)))) 0 :=
        prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
      have hsub2 : Q m ⊆ unitBall ((m : ℝ) + 1) ×ˢ Ioo (-T (φ (ψ (m + j + 1)))) 0 :=
        prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
      have hm1 := ((isSuitableWeakSolutionOn_iff.mp
        ((hsw (φ (ψ (m + j)))).2 ((m : ℝ) + 1) (by positivity))).2.2.1).mono_measure
        (Measure.restrict_mono hsub1 le_rfl)
      have hm2 := ((isSuitableWeakSolutionOn_iff.mp
        ((hsw (φ (ψ (m + j + 1)))).2 ((m : ℝ) + 1) (by positivity))).2.2.1).mono_measure
        (Measure.restrict_mono hsub2 le_rfl)
      exact (hm2.sub hm1).eNorm
    have htsum_lt : (∫⁻ z in Q m, ∑' j, f j z) < ⊤ := by
      rw [lintegral_tsum hf_meas]
      have hterm : ∀ j, ∫⁻ z in Q m, f j z ≤
          ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m + j)) := by
        intro j
        rw [hprod, lintegral_prod_symm _ (hprod ▸ hf_meas j)]
        have hslice_le : ∀ t ∈ Ioo (-(((m : ℝ) + 1) ^ 2)) 0,
            ∫⁻ x in unitBall ((m : ℝ) + 1), f j (x, t) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + j)) := by
          intro t ht
          have ht_j : t ∈ Icc (-((((m + j : ℕ) : ℝ) + 1) ^ 2)) 0 :=
            ⟨by
              have hle : ((m : ℝ) + 1) ≤ ((m + j : ℕ) : ℝ) + 1 := by push_cast; linarith
              nlinarith [ht.1], ht.2.le⟩
          have hB_sub : unitBall ((m : ℝ) + 1) ⊆ unitBall (((m + j : ℕ) : ℝ) + 1) := by
            rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
            exact ball_subset_ball (by push_cast; linarith)
          obtain ⟨_, hint_j, hlt_j⟩ := hψ_cauchy (m + j) (ψ (m + j + 1))
            (hψ_mono (Nat.lt_succ_self _)).le (ψ (m + j)) le_rfl t ht_j
          calc ∫⁻ x in unitBall ((m : ℝ) + 1), f j (x, t)
              ≤ ∫⁻ x in unitBall (((m + j : ℕ) : ℝ) + 1), f j (x, t) :=
                lintegral_mono_set hB_sub
            _ = ENNReal.ofReal (∫ x in unitBall (((m + j : ℕ) : ℝ) + 1),
                  ‖u (φ (ψ (m + j + 1))) (x, t) - u (φ (ψ (m + j))) (x, t)‖) := by
                rw [ofReal_integral_eq_lintegral_ofReal hint_j
                  (Eventually.of_forall fun _ ↦ norm_nonneg _)]
                refine lintegral_congr fun x ↦ ?_; simp [f, ofReal_norm]
            _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + j)) := ENNReal.ofReal_le_ofReal hlt_j.le
        calc ∫⁻ t in Ioo (-(((m : ℝ) + 1) ^ 2)) 0,
                ∫⁻ x in unitBall ((m : ℝ) + 1), f j (x, t)
            ≤ ∫⁻ t in Ioo (-(((m : ℝ) + 1) ^ 2)) 0,
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + j)) :=
              setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hslice_le)
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + j)) *
                volume (Ioo (-(((m : ℝ) + 1) ^ 2)) (0 : ℝ)) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m + j)) := by
              rw [Real.volume_Ioo, sub_neg_eq_add, zero_add, mul_comm,
                ENNReal.ofReal_mul (sq_nonneg _)]
      calc ∑' j, ∫⁻ z in Q m, f j z
          ≤ ∑' j, ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m + j)) :=
            tsum_le_tsum hterm
        _ ≤ ∑' j, ENNReal.ofReal (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by
            refine tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left j m))
              (sq_nonneg _)
        _ < ⊤ := by
            have hs : Summable (fun j : ℕ ↦ ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
            exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ z ∂volume.restrict (Q m), ∑' j, f j z < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hf_meas) htsum_lt.ne
    filter_upwards [hae_fin] with z hz
    have hnn : Summable (fun j ↦ ‖u (φ (ψ (m + j + 1))) z - u (φ (ψ (m + j))) z‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [f, eNorm_eq_nnNorm] using hz.ne)
    have hsum_dist : Summable (fun j ↦
        dist (u (φ (ψ (j + m))) z) (u (φ (ψ (j.succ + m))) z)) := by
      refine (NNReal.summable_coe.mpr hnn).congr fun j ↦ ?_
      rw [dist_eq_norm, norm_sub_rev, show m + j = j + m by omega,
        show j + m + 1 = j.succ + m by omega]
      rfl
    have hcauchy_z : CauchySeq (fun j ↦ u (φ (ψ (j + m))) z) :=
      cauchySeq_of_summable_dist hsum_dist
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_z
    have hL' : Tendsto (fun j ↦ u (φ (ψ j)) z) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat m).mp hL
    have heq : v z = L := hL'.limUnder_eq
    rwa [heq]
  -- Glue H_m and π_m over disjoint parabolic shells S_m := Q m \ Q (m-1)
  let H_raw : ℕ → Spacetime3 → VelGrad3 := fun m ↦ Classical.choose (hPφ m).2.1
  have hH_raw : ∀ m, AEStronglyMeasurable (H_raw m) (volume.restrict (Q m)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (H_raw m z)) (Q m) volume ∧
      ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ, MemLp h 2 (volume.restrict (Q m)) →
        Tendsto (fun k ↦ ∫ z in Q m, G (φ k) z i j * h z) atTop
          (𝓝 (∫ z in Q m, H_raw m z i j * h z)) :=
    fun m ↦ Classical.choose_spec (hPφ m).2.1
  let π_raw : ℕ → Spacetime3 → ℝ := fun m ↦ Classical.choose (hPφ m).2.2
  have hπ_raw : ∀ m, AEStronglyMeasurable (π_raw m) (volume.restrict (Q m)) ∧
      IntegrableOn (fun z ↦ |π_raw m z| ^ (3 / 2 : ℝ)) (Q m) volume ∧
      ∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (Q m)) →
        Tendsto (fun k ↦ ∫ z in Q m, π (φ k) z * h z) atTop
          (𝓝 (∫ z in Q m, π_raw m z * h z)) :=
    fun m ↦ Classical.choose_spec (hPφ m).2.2
  have hH_compat : ∀ m n, m ≤ n → H_raw m =ᵐ[volume.restrict (Q m)] H_raw n := by
    intro m n hmn
    have _ : IsFiniteMeasure (volume.restrict (Q m)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hQ_fin m⟩
    have hentry : ∀ i j : Fin 3,
        ∀ᵐ z ∂volume.restrict (Q m), H_raw m z i j = H_raw n z i j := by
      intro i j
      have hlp_m : MemLp (fun z ↦ H_raw m z i j) 2 (volume.restrict (Q m)) :=
        memLp_velGrad_entry_aux (hH_raw m).1 (hH_raw m).2.1 i j
      have hlp_n : MemLp (fun z ↦ H_raw n z i j) 2 (volume.restrict (Q m)) :=
        memLp_velGrad_entry_aux
          ((hH_raw n).1.mono_measure (Measure.restrict_mono (hQ_mono m n hmn) le_rfl))
          ((hH_raw n).2.1.mono_set (hQ_mono m n hmn)) i j
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
        (hlp_m.integrable one_le_two) (hlp_n.integrable one_le_two) fun s hs _ ↦ ?_
      let E : Set Spacetime3 := s ∩ Q m
      have hE_meas : MeasurableSet E := hs.inter (hQ_meas m)
      have h_ind_m : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 (volume.restrict (Q m)) :=
        (memLp_const (1 : ℝ)).indicator hE_meas.nullMeasurableSet
      have h_ind_n : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 (volume.restrict (Q n)) := by
        have _ : IsFiniteMeasure (volume.restrict (Q n)) := ⟨by
          rw [Measure.restrict_apply_univ]; exact hQ_fin n⟩
        exact (memLp_const (1 : ℝ)).indicator hE_meas.nullMeasurableSet
      have hm_lim := (hH_raw m).2.2 i j (E.indicator fun _ ↦ (1 : ℝ)) h_ind_m
      have hn_lim := (hH_raw n).2.2 i j (E.indicator fun _ ↦ (1 : ℝ)) h_ind_n
      have heq_f : ∀ (F : Spacetime3 → ℝ) (q : ℕ), m ≤ q →
          ∫ z in Q q, F z * E.indicator (fun _ ↦ (1 : ℝ)) z =
          ∫ z in s, F z ∂(volume.restrict (Q m)) := by
        intro F q hmq
        rw [Measure.restrict_restrict hs, ← show E = s ∩ Q m from rfl]
        have hsub : E ⊆ Q q := inter_subset_right.trans (hQ_mono m q hmq)
        simpa only [mul_one] using setIntegral_mul_indicator_eq hE_meas hsub F (fun _ ↦ (1 : ℝ))
      rw [heq_f (fun z ↦ H_raw m z i j) m le_rfl] at hm_lim
      rw [heq_f (fun z ↦ H_raw n z i j) n hmn] at hn_lim
      have hm_lim' := hm_lim.congr fun k ↦ heq_f (fun z ↦ G (φ k) z i j) m le_rfl
      have hn_lim' := hn_lim.congr fun k ↦ heq_f (fun z ↦ G (φ k) z i j) n hmn
      exact tendsto_nhds_unique hm_lim' hn_lim'
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j] with z hz
    ext i j; exact hz i j
  have hπ_compat : ∀ m n, m ≤ n → π_raw m =ᵐ[volume.restrict (Q m)] π_raw n := by
    intro m n hmn
    have _ : IsFiniteMeasure (volume.restrict (Q m)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hQ_fin m⟩
    have _ : IsFiniteMeasure (volume.restrict (Q n)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hQ_fin n⟩
    have hm_int : Integrable (π_raw m) (volume.restrict (Q m)) := by
      have hp32_1 : (1 : ENNReal) ≤ ENNReal.ofReal (3 / 2 : ℝ) := by norm_num
      have hp32_0 : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
      have hiff := integrable_norm_rpow_iff (hπ_raw m).1 hp32_0 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at hiff
      have hmem : MemLp (π_raw m) (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict (Q m)) :=
        hiff.mp (by
          simpa only [Real.norm_eq_abs] using
            show Integrable (fun x ↦ |π_raw m x| ^ (3 / 2 : ℝ)) (volume.restrict (Q m)) from
              (hπ_raw m).2.1)
      exact hmem.integrable hp32_1
    have hn_int : Integrable (π_raw n) (volume.restrict (Q m)) := by
      have hp32_1 : (1 : ENNReal) ≤ ENNReal.ofReal (3 / 2 : ℝ) := by norm_num
      have hp32_0 : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
      have hm_n := (hπ_raw n).1.mono_measure (Measure.restrict_mono (hQ_mono m n hmn) le_rfl)
      have hi_n := (hπ_raw n).2.1.mono_set (hQ_mono m n hmn)
      have hiff := integrable_norm_rpow_iff hm_n hp32_0 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at hiff
      have hmem : MemLp (π_raw n) (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict (Q m)) :=
        hiff.mp (by
          simpa only [Real.norm_eq_abs] using
            show Integrable (fun x ↦ |π_raw n x| ^ (3 / 2 : ℝ)) (volume.restrict (Q m)) from hi_n)
      exact hmem.integrable hp32_1
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hm_int hn_int fun s hs _ ↦ ?_
    let E : Set Spacetime3 := s ∩ Q m
    have hE_meas : MeasurableSet E := hs.inter (hQ_meas m)
    have h_ind_m : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 3 (volume.restrict (Q m)) :=
      (memLp_const (1 : ℝ)).indicator hE_meas.nullMeasurableSet
    have h_ind_n : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 3 (volume.restrict (Q n)) :=
      (memLp_const (1 : ℝ)).indicator hE_meas.nullMeasurableSet
    have hm_lim := (hπ_raw m).2.2 (E.indicator fun _ ↦ (1 : ℝ)) h_ind_m
    have hn_lim := (hπ_raw n).2.2 (E.indicator fun _ ↦ (1 : ℝ)) h_ind_n
    have heq_f : ∀ (F : Spacetime3 → ℝ) (q : ℕ), m ≤ q →
        ∫ z in Q q, F z * E.indicator (fun _ ↦ (1 : ℝ)) z =
        ∫ z in s, F z ∂(volume.restrict (Q m)) := by
      intro F q hmq
      rw [Measure.restrict_restrict hs, ← show E = s ∩ Q m from rfl]
      have hsub : E ⊆ Q q := inter_subset_right.trans (hQ_mono m q hmq)
      simpa only [mul_one] using setIntegral_mul_indicator_eq hE_meas hsub F (fun _ ↦ (1 : ℝ))
    rw [heq_f (π_raw m) m le_rfl] at hm_lim
    rw [heq_f (π_raw n) n hmn] at hn_lim
    have hm_lim' := hm_lim.congr fun k ↦ heq_f (π (φ k)) m le_rfl
    have hn_lim' := hn_lim.congr fun k ↦ heq_f (π (φ k)) n hmn
    exact tendsto_nhds_unique hm_lim' hn_lim'
  -- Define global H and π' using Nat.find on z ∈ Q m
  let H : Spacetime3 → VelGrad3 := fun z ↦
    if hz : ∃ m, z ∈ Q m then H_raw (Nat.find hz) z else 0
  let π' : Spacetime3 → ℝ := fun z ↦
    if hz : ∃ m, z ∈ Q m then π_raw (Nat.find hz) z else 0
  have hH_ae : ∀ m, H =ᵐ[volume.restrict (Q m)] H_raw m := by
    intro m
    have hall : ∀ r ∈ Finset.range (m + 1),
        ∀ᵐ z ∂volume.restrict (Q m), z ∈ Q r → H_raw r z = H_raw m z := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcompat := hH_compat r m hrm
      rw [ae_iff]
      have h0 := ae_iff.mp hcompat
      rw [Measure.restrict_apply' (hQ_meas m)]
      rw [Measure.restrict_apply' (hQ_meas r)] at h0
      refine measure_mono_null (fun z hz ↦ ?_) h0
      have hnot : ¬ (z ∈ Q r → H_raw r z = H_raw m z) := hz.1
      push Not at hnot
      exact ⟨hnot.2, hnot.1⟩
    have hfin := (ae_ball_iff (Finset.countable_toSet (Finset.range (m + 1)))).mpr hall
    filter_upwards [ae_restrict_mem (hQ_meas m), hfin] with z hz hallz
    have hex : ∃ r, z ∈ Q r := ⟨m, hz⟩
    have hfind_le : Nat.find hex ≤ m := Nat.find_le hz
    simp only [H, hex, ↓reduceDIte]
    exact hallz (Nat.find hex) (Finset.mem_range.mpr (Nat.lt_succ_of_le hfind_le))
      (Nat.find_spec hex)
  have hπ'_ae : ∀ m, π' =ᵐ[volume.restrict (Q m)] π_raw m := by
    intro m
    have hall : ∀ r ∈ Finset.range (m + 1),
        ∀ᵐ z ∂volume.restrict (Q m), z ∈ Q r → π_raw r z = π_raw m z := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hcompat := hπ_compat r m hrm
      rw [ae_iff]
      have h0 := ae_iff.mp hcompat
      rw [Measure.restrict_apply' (hQ_meas m)]
      rw [Measure.restrict_apply' (hQ_meas r)] at h0
      refine measure_mono_null (fun z hz ↦ ?_) h0
      have hnot : ¬ (z ∈ Q r → π_raw r z = π_raw m z) := hz.1
      push Not at hnot
      exact ⟨hnot.2, hnot.1⟩
    have hfin := (ae_ball_iff (Finset.countable_toSet (Finset.range (m + 1)))).mpr hall
    filter_upwards [ae_restrict_mem (hQ_meas m), hfin] with z hz hallz
    have hex : ∃ r, z ∈ Q r := ⟨m, hz⟩
    have hfind_le : Nat.find hex ≤ m := Nat.find_le hz
    simp only [π', hex, ↓reduceDIte]
    exact hallz (Nat.find hex) (Finset.mem_range.mpr (Nat.lt_succ_of_le hfind_le))
      (Nat.find_spec hex)
  -- Assemble the InvadingLimits structure
  refine ⟨⟨φ, ψ, G, v, H, π', hφ_mono, hψ_mono, hG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- uniform_l98 via Fatou
    intro a ha ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt a
    have hma : a ≤ (m : ℝ) + 1 := by linarith
    obtain ⟨N, hN⟩ := (hPφ m).1 (ε / 2) (half_pos hε)
    have hT_ev := (hT_tend.comp hφ_mono.tendsto_atTop).eventually_gt_atTop (((m : ℝ) + 1) ^ 2)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hT_ev
    refine eventually_atTop.mpr ⟨max N K₁, fun k hk t ht ↦ ?_⟩
    have hkN : N ≤ k := le_trans (le_max_left _ _) hk
    have hkK : K₁ ≤ k := le_trans (le_max_right _ _) hk
    have ht_m : t ∈ Icc (-(((m : ℝ) + 1) ^ 2)) 0 := ⟨by nlinarith [ht.1, ha.le, hma], ht.2⟩
    have hB_sub : unitBall a ⊆ unitBall ((m : ℝ) + 1) := by
      rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
      exact ball_subset_ball hma
    have hslice_t : ∀ᵐ x ∂volume.restrict (unitBall a),
        Tendsto (fun j ↦ u (φ (ψ j)) (x, t)) atTop (𝓝 (v (x, t))) :=
      ae_restrict_of_ae_restrict_of_subset hB_sub (hslice_conv m t ht_m)
    have hv_m : AEStronglyMeasurable (fun x ↦ v (x, t)) (volume.restrict (unitBall a)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun j x ↦ u (φ (ψ (j + m))) (x, t))
        (fun j ↦ ?_) ?_
      · have hTj : a ^ 2 < T (φ (ψ (j + m))) := by
          have h1 := hT_ψ (j + m)
          have hle : a ≤ ((j + m : ℕ) : ℝ) + 1 := by push_cast; linarith
          nlinarith
        exact hu_slice_meas a ha (φ (ψ (j + m))) hTj t ht
      · filter_upwards [hslice_t] with x hx
        exact hx.comp (tendsto_add_atTop_nat m)
    have huk_m : AEStronglyMeasurable (fun x ↦ u (φ k) (x, t)) (volume.restrict (unitBall a)) := by
      have hTk := hK₁ k hkK
      dsimp only [Function.comp_apply] at hTk
      exact hu_slice_meas a ha (φ k) (by nlinarith [hTk, ha.le, hma]) t ht
    have hdiff_m : AEStronglyMeasurable
        (fun x ↦ ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) (volume.restrict (unitBall a)) :=
      (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable (huk_m.sub hv_m).norm
    -- Fatou along j ↦ ψ (j + (N + m))
    let g_seq : ℕ → Vec3 → ℝ≥0∞ := fun j x ↦
      ENNReal.ofReal (‖u (φ k) (x, t) - u (φ (ψ (j + (N + m)))) (x, t)‖ ^ (9 / 8 : ℝ))
    have hg_meas : ∀ j, AEMeasurable (g_seq j) (volume.restrict (unitBall a)) := by
      intro j
      have hψ_ge : N ≤ ψ (j + (N + m)) :=
        le_trans (show N ≤ j + (N + m) by omega) (hψ_mono.id_le (j + (N + m)))
      have hint_j := (hN k hkN (ψ (j + (N + m))) hψ_ge t ht_m).1.mono_set hB_sub
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        hint_j.aestronglyMeasurable.aemeasurable
    have hfatou : ∫⁻ x in unitBall a,
        ENNReal.ofReal (‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) ≤
        ENNReal.ofReal (ε / 2) := by
      have hlim_ae : (fun x ↦ ENNReal.ofReal (‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)))
          =ᵐ[volume.restrict (unitBall a)] fun x ↦ liminf (fun j ↦ g_seq j x) atTop := by
        filter_upwards [hslice_t] with x hx
        have htend_j : Tendsto (fun j ↦ g_seq j x) atTop
            (𝓝 (ENNReal.ofReal (‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)))) := by
          have h1 : Tendsto (fun j ↦ u (φ (ψ (j + (N + m)))) (x, t)) atTop (𝓝 (v (x, t))) :=
            hx.comp (tendsto_add_atTop_nat (N + m))
          have h2 : Tendsto
              (fun j ↦ ‖u (φ k) (x, t) - u (φ (ψ (j + (N + m)))) (x, t)‖ ^ (9 / 8 : ℝ))
              atTop (𝓝 (‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ))) :=
            ((Real.continuous_rpow_const (by norm_num)).tendsto _).comp
              ((continuous_const.sub continuous_id).norm.tendsto _ |>.comp h1)
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
        exact htend_j.liminf_eq.symm
      rw [lintegral_congr_ae hlim_ae]
      refine (lintegral_liminf_le' hg_meas).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently
      have hψ_ge : N ≤ ψ (j + (N + m)) :=
        le_trans (show N ≤ j + (N + m) by omega) (hψ_mono.id_le (j + (N + m)))
      obtain ⟨hint_j, hlt_j⟩ := hN k hkN (ψ (j + (N + m))) hψ_ge t ht_m
      calc ∫⁻ x in unitBall a, g_seq j x
          ≤ ∫⁻ x in unitBall ((m : ℝ) + 1), g_seq j x := lintegral_mono_set hB_sub
        _ = ENNReal.ofReal (∫ x in unitBall ((m : ℝ) + 1),
              ‖u (φ k) (x, t) - u (φ (ψ (j + (N + m)))) (x, t)‖ ^ (9 / 8 : ℝ)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_j
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hlt_j.le
    have hfinite : (∫⁻ x in unitBall a,
        ‖‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)‖ₑ) < ⊤ := by
      refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ε / 2))
      refine (lintegral_congr fun x ↦ ?_).trans_le hfatou
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hint : IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ))
        (unitBall a) volume :=
      ⟨hdiff_m, hfinite⟩
    refine ⟨hint, ?_⟩
    have hle_half : ∫ x in unitBall a, ‖u (φ k) (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ) ≤ ε / 2 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le,
        ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact hfatou
    linarith
  · -- ae_slice_tendsto
    intro a ha t ht
    obtain ⟨m, hm⟩ := exists_nat_gt a
    have hma : a ≤ (m : ℝ) + 1 := by linarith
    have ht_m : t ∈ Icc (-(((m : ℝ) + 1) ^ 2)) 0 := ⟨by nlinarith [ht.1, ha.le, hma], ht.2⟩
    have hB_sub : unitBall a ⊆ unitBall ((m : ℝ) + 1) := by
      rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]; exact ball_subset_ball hma
    exact ae_restrict_of_ae_restrict_of_subset hB_sub (hslice_conv m t ht_m)
  · -- ae_cyl_tendsto
    intro R _ S _
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    exact ae_restrict_of_ae_restrict_of_subset (subset_unitParabolicCyl_of_le hmR hmS) (hQ_conv m)
  · -- v_meas
    intro R _ S _
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    have hsub := subset_unitParabolicCyl_of_le hmR hmS
    refine (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun j ↦ u (φ (ψ (j + m)))) (fun j ↦ ?_) ?_).mono_measure
      (Measure.restrict_mono hsub le_rfl)
    · have hTj : ((m : ℝ) + 1) ^ 2 < T (φ (ψ (j + m))) := by
        have h1 := hT_ψ (j + m)
        have hle : ((m : ℝ) + 1) ≤ ((j + m : ℕ) : ℝ) + 1 := by push_cast; linarith
        nlinarith
      have hsubQ : Q m ⊆ unitBall ((m : ℝ) + 1) ×ˢ Ioo (-T (φ (ψ (j + m)))) 0 :=
        prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
      exact ((isSuitableWeakSolutionOn_iff.mp
        ((hsw (φ (ψ (j + m)))).2 ((m : ℝ) + 1) (by positivity))).2.2.1).mono_measure
        (Measure.restrict_mono hsubQ le_rfl)
    · filter_upwards [hQ_conv m] with z hz
      exact hz.comp (tendsto_add_atTop_nat m)
  · -- H_meas
    intro R _ S _
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    exact ((hH_raw m).1.congr (hH_ae m).symm).mono_measure
      (Measure.restrict_mono (subset_unitParabolicCyl_of_le hmR hmS) le_rfl)
  · -- H_int
    intro R _ S _
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    exact ((hH_raw m).2.1.congr_fun_ae ((hH_ae m).symm.mono fun z hz ↦
      congr_arg velGradNormSq hz)).mono_set (subset_unitParabolicCyl_of_le hmR hmS)
  · -- G_weak
    intro R _ S _ i j h hh
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    have hE_meas : MeasurableSet (unitBall R ×ˢ Ioo (-S) 0) :=
      (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
    have hsub := subset_unitParabolicCyl_of_le hmR hmS
    have hweak_m : ∀ i' j' : Fin 3, ∀ g : Spacetime3 → ℝ,
        MemLp g 2 (volume.restrict (Q m)) →
        Tendsto (fun k ↦ ∫ z in Q m, G (φ k) z i' j' * g z) atTop
          (𝓝 (∫ z in Q m, H z i' j' * g z)) := by
      intro i' j' g hg
      have heq : ∫ z in Q m, H_raw m z i' j' * g z = ∫ z in Q m, H z i' j' * g z :=
        integral_congr_ae ((hH_ae m).symm.mono fun z hz ↦ by simp [hz])
      rw [← heq]
      exact (hH_raw m).2.2 i' j' g hg
    exact weak_l2_velGrad_restrict hE_meas hsub hweak_m i j h hh
  · -- π'_meas
    intro R _ S _
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    exact ((hπ_raw m).1.congr (hπ'_ae m).symm).mono_measure
      (Measure.restrict_mono (subset_unitParabolicCyl_of_le hmR hmS) le_rfl)
  · -- π'_int
    intro R _ S _
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    exact ((hπ_raw m).2.1.congr_fun_ae ((hπ'_ae m).symm.mono fun z hz ↦ by
      simp [hz])).mono_set (subset_unitParabolicCyl_of_le hmR hmS)
  · -- π_weak
    intro R _ S _ h hh
    obtain ⟨m, hmR, hmS⟩ := exists_shell_index_of_mem_cyl (R := R) (S := S)
    have hE_meas : MeasurableSet (unitBall R ×ˢ Ioo (-S) 0) :=
      (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
    have hsub := subset_unitParabolicCyl_of_le hmR hmS
    have hweak_m : ∀ g : Spacetime3 → ℝ, MemLp g 3 (volume.restrict (Q m)) →
        Tendsto (fun k ↦ ∫ z in Q m, π (φ k) z * g z) atTop
          (𝓝 (∫ z in Q m, π' z * g z)) := by
      intro g hg
      have heq : ∫ z in Q m, π_raw m z * g z = ∫ z in Q m, π' z * g z :=
        integral_congr_ae ((hπ'_ae m).symm.mono fun z hz ↦ by simp [hz])
      rw [← heq]
      exact (hπ_raw m).2.2 g hg
    exact weak_l32_restrict hE_meas hsub hweak_m h hh

end IncompressibleNavierStokes

end
