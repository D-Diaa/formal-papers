module

public import PaperLib.Dynamics.MoralesRamisIntegrability.LinearOdeTransport
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.ODE.ComplexLinear.Cauchy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Matrix.Normed

/-!
# Path Monodromy, Local Holomorphic Fundamental Matrices, and Homotopy Invariance

This module develops path monodromy transport for holomorphic $n \times n$ complex linear matrix
connections $Y'(z) = F(z) Y(z)$ on an open set $U \subset \mathbb{C}$ for arbitrary dimension
$n \in \mathbb{N}$ (including $n = 0$), constructs local holomorphic fundamental matrices via
Cauchy's existence theorem, proves the holomorphic/complex-$C^1$ gauge law, establishes
fixed-endpoint and free closed-loop homotopy invariance (including concatenated piecewise-$C^1$
loops), and evaluates the exponential monodromy around the unit circle for Fuchsian simple-pole
connections.

## Main definitions

- `Dynamics.pathMonodromy`: monodromy transport matrix along a $C^1$ curve $\gamma$ on $[a, b]$.
- `Dynamics.segMonodromy`: monodromy transport matrix along the straight segment from $z_1$ to
  $z_2$.

## Main results

- `Dynamics.pathMonodromy_def`, `Dynamics.segMonodromy_def`, `Dynamics.segMonodromy_self`:
  definitional characterizations and self-segment identity.
- `Dynamics.pathMonodromy_cocycle`, `Dynamics.pathMonodromy_reparam`: concatenation cocycle and
  endpoint-fixing reparametrization invariance.
- `Dynamics.pathMonodromy_gauge`: complex-$C^1$ / holomorphic gauge transformation law.
- `Dynamics.exists_local_holomorphic_fundMat`: existence of an invertible local holomorphic
  fundamental matrix $\Phi$ on a disk around any point $w \in U$, yielding local path independence.
- `Dynamics.pathMonodromy_eq_of_homotopy_fixed`: fixed-endpoint homotopy invariance.
- `Dynamics.pathMonodromy_conj_of_free_homotopy`: free closed-loop homotopy conjugacy invariance.
- `Dynamics.pathMonodromy_conj_of_free_homotopy_concat`: free closed-loop homotopy conjugacy
  invariance when the bottom loop is a concatenation of two $C^1$ loops.
- `Dynamics.pathMonodromy_unit_loop_exp_smul`: unit-circle monodromy
  `NormedSpace.exp ((2πi) • A)` for a Fuchsian simple-pole connection $F(z) = z^{-1} A$.

## References

- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, Springer,
  1988, DOI: `10.1007/978-1-4612-1037-5`.
- O. Forster, *Lectures on Riemann Surfaces*, Springer, 1981,
  DOI: `10.1007/978-1-4612-5961-9`.
- P.-F. Hsieh and Y. Sibuya, *Basic Theory of Ordinary Differential Equations*, Springer, 1999,
  DOI: `10.1007/978-1-4612-1506-6`.
- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, AMS, 2007,
  DOI: `10.1090/gsm/086`.
- J. J. Morales Ruiz, *Differential Galois Theory and Non-Integrability of Hamiltonian Systems*,
  Birkhäuser, 1999, DOI: `10.1007/978-3-0348-0723-4`.
- J. J. Morales-Ruiz and J.-P. Ramis, *Galoisian obstructions to integrability of Hamiltonian
  systems*, Methods and Applications of Analysis **8** (2001), no. 1, 33–96,
  DOI: `10.4310/maa.2001.v8.n1.a3`.
- M. van der Put and M. F. Singer, *Galois Theory of Linear Differential Equations*, Springer,
  2003, DOI: `10.1007/978-3-642-55750-7`.
- W. Strodt, *Contributions to the asymptotic theory of ordinary differential equations in the
  complex domain*, Memoirs of the AMS **13** (1954), DOI: `10.1090/memo/0013`.
-/

public section

namespace Dynamics

open Set Metric Filter
open scoped Topology NNReal

section PathMonodromyAndLocalHolomorphic

/-- Monodromy transport of an $n \times n$ matrix connection $Y'(z) = F(z) Y(z)$ along a $C^1$
path $\gamma : [a, b] \to \mathbb{C}$ with derivative $\gamma'$. -/
@[expose]
noncomputable def pathMonodromy {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (γ γ' : ℝ → ℂ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fundMat (fun t ↦ γ' t • F (γ t)) a b

/-- Monodromy transport of $Y'(z) = F(z) Y(z)$ along the straight line segment from $z_1$ to
$z_2$. -/
@[expose]
noncomputable def segMonodromy {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (z₁ z₂ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  pathMonodromy F (fun t ↦ (1 - (t : ℂ)) * z₁ + (t : ℂ) * z₂) (fun _ ↦ z₂ - z₁) 0 1

/-- Definitional unfolding of `Dynamics.pathMonodromy` in terms of `Dynamics.fundMat`. -/
@[simp]
lemma pathMonodromy_def {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (γ γ' : ℝ → ℂ)
    (a b : ℝ) :
    pathMonodromy F γ γ' a b = fundMat (fun t ↦ γ' t • F (γ t)) a b := rfl

/-- Definitional unfolding of `Dynamics.segMonodromy` in terms of `Dynamics.pathMonodromy`. -/
lemma segMonodromy_def {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (z₁ z₂ : ℂ) :
    segMonodromy F z₁ z₂ =
      pathMonodromy F (fun t ↦ (1 - (t : ℂ)) * z₁ + (t : ℂ) * z₂) (fun _ ↦ z₂ - z₁) 0 1 := rfl

/-- Monodromy along a degenerate straight segment from $z$ to $z$ is the identity matrix $I_n$. -/
@[simp]
lemma segMonodromy_self {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    segMonodromy F z z = 1 := by
  unfold segMonodromy pathMonodromy
  have hA : ∀ i j, ContinuousOn
      (fun t : ℝ ↦ ((z - z) • F ((1 - (t : ℂ)) * z + (t : ℂ) * z)) i j) (Icc 0 1) := by
    intro i j
    simp only [sub_self, zero_smul, Matrix.zero_apply]
    exact continuousOn_const
  have hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun _ : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j)
        (((z - z) • F ((1 - (t : ℂ)) * z + (t : ℂ) * z) *
          (1 : Matrix (Fin n) (Fin n) ℂ)) i j)
        (Icc 0 1) t := by
    intro t _ i j
    simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
  have h := fundMat_eq_of_hasDerivWithinAt zero_le_one hA hY
  simpa using h.symm

/-- Path concatenation cocycle law for `Dynamics.pathMonodromy`. -/
lemma pathMonodromy_cocycle {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ} {γ γ' : ℝ → ℂ}
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hF : ∀ i j, ContinuousOn (fun t ↦ F (γ t) i j) (Icc a b))
    (hγ' : ContinuousOn γ' (Icc a b)) :
    pathMonodromy F γ γ' m b * pathMonodromy F γ γ' a m = pathMonodromy F γ γ' a b :=
  fundMat_cocycle ham hmb fun i j ↦ hγ'.mul (hF i j)

/-- Reparametrization invariance of `Dynamics.pathMonodromy` under a $C^1$ map
$\varphi : [a', b'] \to [a, b]$ fixing the endpoints. -/
lemma pathMonodromy_reparam {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ} {γ γ' : ℝ → ℂ}
    {φ φ' : ℝ → ℝ} {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b')
    (hF : ∀ i j, ContinuousOn (fun t ↦ F (γ t) i j) (Icc a b))
    (hγ' : ContinuousOn γ' (Icc a b))
    (hmap : MapsTo φ (Icc a' b') (Icc a b))
    (hφ : ∀ s ∈ Icc a' b', HasDerivWithinAt φ (φ' s) (Icc a' b') s)
    (hφ' : ContinuousOn φ' (Icc a' b'))
    (ha' : φ a' = a) (hb' : φ b' = b) :
    pathMonodromy F (γ ∘ φ) (fun s ↦ (φ' s : ℂ) * γ' (φ s)) a' b' =
      pathMonodromy F γ γ' a b := by
  unfold pathMonodromy
  have h1 := fundMat_reparam (A := fun t ↦ γ' t • F (γ t)) hab hab'
    (fun i j ↦ hγ'.mul (hF i j)) hmap hφ hφ' ha' hb'
  simpa [Function.comp_def, smul_smul] using h1

private lemma hasDerivWithinAt_complex_comp_real {g : ℂ → ℂ} {g' : ℂ} {γ : ℝ → ℂ} {γ' : ℂ}
    {s : Set ℝ} {t : ℝ} (hg : HasDerivAt g g' (γ t))
    (hγ : HasDerivWithinAt γ γ' s t) :
    HasDerivWithinAt (fun u ↦ g (γ u)) (γ' * g') s t := by
  have h1 := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hγ
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ γ' =
      γ' * g' := smul_eq_mul γ' g'
  rwa [heq] at h1

/-- Holomorphic/complex-$C^1$ gauge transformation law for `Dynamics.pathMonodromy`:
`pathMonodromy (fun z ↦ G' z * Ginv z + G z * F z * Ginv z) γ γ' a b` equals
`G (γ b) * pathMonodromy F γ γ' a b * Ginv (γ a)`. -/
theorem pathMonodromy_gauge {n : ℕ} {F G G' Ginv : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ i j, ContinuousOn (fun t ↦ F (γ t) i j) (Icc a b))
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hγ' : ContinuousOn γ' (Icc a b))
    (hG : ∀ t ∈ Icc a b, ∀ i j, HasDerivAt (fun z ↦ G z i j) (G' (γ t) i j) (γ t))
    (hG' : ∀ i j, ContinuousOn (fun t ↦ G' (γ t) i j) (Icc a b))
    (hGinv_cont : ∀ i j, ContinuousOn (fun t ↦ Ginv (γ t) i j) (Icc a b))
    (hGinv_left : ∀ t ∈ Icc a b, Ginv (γ t) * G (γ t) = 1)
    (hGinv_right : ∀ t ∈ Icc a b, G (γ t) * Ginv (γ t) = 1) :
    pathMonodromy (fun z ↦ G' z * Ginv z + G z * F z * Ginv z) γ γ' a b =
      G (γ b) * pathMonodromy F γ γ' a b * Ginv (γ a) := by
  have hA : ∀ i j, ContinuousOn (fun t ↦ (γ' t • F (γ t)) i j) (Icc a b) := fun i j ↦
    hγ'.mul (hF i j)
  have hGt : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ G (γ u) i j) ((γ' t • G' (γ t)) i j) (Icc a b) t := by
    intro t ht i j
    have hd := hasDerivWithinAt_complex_comp_real (hG t ht i j) (hγ t ht)
    simpa [Matrix.smul_apply, smul_eq_mul] using hd
  have hG't : ∀ i j, ContinuousOn (fun t ↦ (γ' t • G' (γ t)) i j) (Icc a b) := fun i j ↦
    hγ'.mul (hG' i j)
  have hg := fundMat_gauge hab hA hGt hG't hGinv_cont hGinv_left hGinv_right
  have hcongr : EqOn
      (fun t ↦ (γ' t • G' (γ t)) * Ginv (γ t) + G (γ t) * (γ' t • F (γ t)) * Ginv (γ t))
      (fun t ↦ γ' t • (G' (γ t) * Ginv (γ t) + G (γ t) * F (γ t) * Ginv (γ t)))
      (Icc a b) := fun t _ ↦ by
    dsimp only
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add]
  have hG_eq : ∀ i j, ContinuousOn (fun t ↦ ((γ' t • G' (γ t)) * Ginv (γ t) +
      G (γ t) * (γ' t • F (γ t)) * Ginv (γ t)) i j) (Icc a b) := by
    have hmul : ∀ {X Y : ℝ → Matrix (Fin n) (Fin n) ℂ},
        (∀ i j, ContinuousOn (fun t ↦ X t i j) (Icc a b)) →
        (∀ i j, ContinuousOn (fun t ↦ Y t i j) (Icc a b)) →
        ∀ i j, ContinuousOn (fun t ↦ (X t * Y t) i j) (Icc a b) := fun hX hY i j ↦ by
      simpa [Matrix.mul_apply] using
        continuousOn_finsetSum Finset.univ fun k _ ↦ (hX i k).mul (hY k j)
    have hG_cont : ∀ i j, ContinuousOn (fun t ↦ G (γ t) i j) (Icc a b) := fun i j t ht ↦
      (hGt t ht i j).continuousWithinAt
    intro i j
    exact (hmul hG't hGinv_cont i j).add (hmul (hmul hG_cont hA) hGinv_cont i j)
  rw [pathMonodromy_def, pathMonodromy_def]
  exact (fundMat_congr hab hG_eq hcongr).symm.trans hg

/-- Local holomorphic fundamental matrix construction around any point $w \in U$ where the
$n \times n$ matrix connection $F$ is entrywise analytic: $\Phi(w) = I_n$, $\Phi'(z) = F(z)\Phi(z)$,
$\Phi(z)$ is invertible, and the monodromy of any $C^1$ curve staying inside $B(w, \delta)$
depends only on its endpoints. -/
theorem exists_local_holomorphic_fundMat {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hU : IsOpen U) (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U) {w : ℂ} (hw : w ∈ U) :
    ∃ δ > 0, ball w δ ⊆ U ∧
      ∃ Φ : ℂ → Matrix (Fin n) (Fin n) ℂ,
        Φ w = 1 ∧
        (∀ z ∈ ball w δ, ∀ i j, HasDerivAt (fun u ↦ Φ u i j) ((F z * Φ z) i j) z) ∧
        (∀ z ∈ ball w δ, IsUnit (Φ z)) ∧
        (∀ {γ γ' : ℝ → ℂ} {a b : ℝ}, a ≤ b →
          MapsTo γ (Icc a b) (ball w δ) →
          (∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t) →
          ContinuousOn γ' (Icc a b) →
          pathMonodromy F γ γ' a b = Φ (γ b) * (Φ (γ a))⁻¹) := by
  cases n with
  | zero =>
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU w hw
    refine ⟨δ, hδ_pos, hδ_sub, fun _ ↦ 1, rfl,
      fun _ _ i ↦ Fin.elim0 i, fun _ _ ↦ isUnit_one, ?_⟩
    intro γ γ' a b _ _ _ _
    ext i
    exact Fin.elim0 i
  | succ m =>
    let N : ℕ := m + 1
    have hcol : ∀ j : Fin N, ∃ (δj : ℝ) (y : ℂ → Fin N → ℂ),
        0 < δj ∧ ball w δj ⊆ U ∧ y w = Pi.single j 1 ∧
        ∀ z ∈ ball w δj, ∀ i : Fin N,
          HasDerivAt (fun u ↦ y u i) (Matrix.mulVec (F z) (y z) i) z := by
      intro j
      obtain ⟨δj, hδj_pos, hδj_sub, y, hyw, _, hy_d⟩ :=
        PaperLib.ODE.exists_analyticOnNhd_ball_complex_linear_system hU hF hw
          (Pi.single j (1 : ℂ))
      exact ⟨δj, y, hδj_pos, hδj_sub, hyw, hy_d⟩
    choose δj y hδj_pos hδj_sub hyw hy_d using hcol
    let δ : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty δj
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j
    have hδ_le : ∀ j : Fin N, δ ≤ δj j := fun j ↦ Finset.inf'_le δj (Finset.mem_univ j)
    have hδ_sub_U : ball w δ ⊆ U :=
      (Metric.ball_subset_ball (hδ_le 0)).trans (hδj_sub 0)
    let Φ : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z ↦ Matrix.of fun i j ↦ y j z i
    have hΦw : Φ w = 1 := by
      ext i j
      simp [Φ, hyw j, Pi.single_apply, Matrix.one_apply]
    have hΦ_deriv : ∀ z ∈ ball w δ, ∀ i j,
        HasDerivAt (fun u ↦ Φ u i j) ((F z * Φ z) i j) z := by
      intro z hz i j
      have hz_j : z ∈ ball w (δj j) := Metric.ball_subset_ball (hδ_le j) hz
      simpa [Φ, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hy_d j z hz_j i
    have hΦ_unit : ∀ z ∈ ball w δ, IsUnit (Φ z) := by
      intro z hz
      let γ : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * w + (t : ℂ) * z
      have hγ_ball : MapsTo γ (Icc 0 1) (ball w δ) := by
        intro t ht
        have h1 : γ t - w = (t : ℂ) * (z - w) := by dsimp [γ]; ring
        rw [Metric.mem_ball, dist_eq_norm, h1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
        have hzw : ‖z - w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        nlinarith [ht.2, norm_nonneg (z - w)]
      have hγ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (z - w) (Icc 0 1) t := by
        intro t _
        have h1 : γ = fun u : ℝ ↦ w + (u : ℂ) * (z - w) := by ext u; dsimp [γ]; ring
        rw [h1]
        have h2 := (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const (z - w)
        simpa using (h2.const_add w).hasDerivWithinAt
      have hFγ_cont : ∀ i j, ContinuousOn (fun t ↦ ((z - w) • F (γ t)) i j) (Icc 0 1) := by
        intro i j
        have hγc : ContinuousOn γ (Icc 0 1) := fun t ht ↦ (hγ_d t ht).continuousWithinAt
        exact continuousOn_const.mul
          ((hF i j).continuousOn.comp hγc fun t ht ↦ hδ_sub_U (hγ_ball ht))
      have hΦγ_d : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
          HasDerivWithinAt (fun u ↦ Φ (γ u) i j)
            ((((z - w) • F (γ t)) * Φ (γ t)) i j) (Icc 0 1) t := by
        intro t ht i j
        have hd := hasDerivWithinAt_complex_comp_real
          (hΦ_deriv (γ t) (hγ_ball ht) i j) (hγ_d t ht)
        simpa [Matrix.smul_mul] using hd
      have hseg := fundMat_eq_of_hasDerivWithinAt zero_le_one hFγ_cont hΦγ_d
      have hγ0 : γ 0 = w := by simp [γ]
      have hγ1 : γ 1 = z := by simp [γ]
      rw [hγ0, hγ1, hΦw, Matrix.mul_one] at hseg
      rw [hseg]
      exact isUnit_fundMat zero_le_one hFγ_cont
    refine ⟨δ, hδ_pos, hδ_sub_U, Φ, hΦw, hΦ_deriv, hΦ_unit, ?_⟩
    intro γ γ' a b hab hγ_ball hγ_d hγ'_cont
    have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦ (hγ_d t ht).continuousWithinAt
    have hA_cont : ∀ i j, ContinuousOn (fun t ↦ (γ' t • F (γ t)) i j) (Icc a b) := fun i j ↦
      hγ'_cont.mul ((hF i j).continuousOn.comp hγ_cont fun t ht ↦ hδ_sub_U (hγ_ball ht))
    have hΦ_a_unit : IsUnit (Φ (γ a)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hΦ_unit (γ a) (hγ_ball (left_mem_Icc.mpr hab)))
    let Y : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ Φ (γ t) * (Φ (γ a))⁻¹
    have hY_d : ∀ t ∈ Icc a b, ∀ i j,
        HasDerivWithinAt (fun u ↦ Y u i j)
          (((γ' t • F (γ t)) * Y t) i j) (Icc a b) t := by
      intro t ht i j
      have hd1 : ∀ i' j', HasDerivWithinAt (fun u ↦ Φ (γ u) i' j')
          (((γ' t • F (γ t)) * Φ (γ t)) i' j') (Icc a b) t := by
        intro i' j'
        have hd := hasDerivWithinAt_complex_comp_real
          (hΦ_deriv (γ t) (hγ_ball ht) i' j') (hγ_d t ht)
        simpa [Matrix.smul_mul] using hd
      have hd2 := hasDerivWithinAt_mat_mul_const (C := (Φ (γ a))⁻¹) hd1 i j
      simpa [Y, Matrix.mul_assoc] using hd2
    have hYa : Y a = 1 := by
      dsimp [Y]
      exact Matrix.mul_nonsing_inv _ hΦ_a_unit
    have h := fundMat_eq_of_hasDerivWithinAt hab hA_cont hY_d
    rw [hYa, Matrix.mul_one] at h
    exact h.symm

end PathMonodromyAndLocalHolomorphic

section HomotopyInvariance

private def LocalBallFund {n : ℕ} (U : Set ℂ) (F : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (H : ℝ × ℝ → ℂ) (M i j : ℕ) : Prop :=
  ∃ (w : ℂ) (δ : ℝ) (Φ : ℂ → Matrix (Fin n) (Fin n) ℂ),
    0 < δ ∧ ball w δ ⊆ U ∧ (∀ z ∈ ball w δ, IsUnit (Φ z)) ∧
    (∀ {γ γ' : ℝ → ℂ} {a b : ℝ}, a ≤ b → MapsTo γ (Icc a b) (ball w δ) →
      (∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t) →
      ContinuousOn γ' (Icc a b) →
      pathMonodromy F γ γ' a b = Φ (γ b) * (Φ (γ a))⁻¹) ∧
    (∀ p ∈ Icc ((i : ℝ) / (M : ℝ)) (((i + 1 : ℕ) : ℝ) / (M : ℝ)) ×ˢ
        Icc ((j : ℝ) / (M : ℝ)) (((j + 1 : ℕ) : ℝ) / (M : ℝ)),
      H p ∈ ball w δ)

private lemma segMonodromy_cocycle_on_ball {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {w : ℂ} {δ : ℝ} {Φ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hpath : ∀ {γ γ' : ℝ → ℂ} {a b : ℝ}, a ≤ b →
      MapsTo γ (Icc a b) (ball w δ) →
      (∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t) →
      ContinuousOn γ' (Icc a b) →
      pathMonodromy F γ γ' a b = Φ (γ b) * (Φ (γ a))⁻¹)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball w δ) (hz₂ : z₂ ∈ ball w δ) :
    segMonodromy F z₁ z₂ = Φ z₂ * (Φ z₁)⁻¹ := by
  let γ : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * z₁ + (t : ℂ) * z₂
  have hmap : MapsTo γ (Icc 0 1) (ball w δ) := by
    intro t ht
    have hconv := (convex_ball w δ) hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa [γ, Complex.real_smul] using hconv
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (z₂ - z₁) (Icc 0 1) t := by
    intro t _
    have h1 : γ = fun u : ℝ ↦ z₁ + (u : ℂ) * (z₂ - z₁) := by ext u; dsimp [γ]; ring
    rw [h1]
    have h2 := (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const (z₂ - z₁)
    simpa using (h2.const_add z₁).hasDerivWithinAt
  have h := hpath zero_le_one hmap hd continuousOn_const
  have h0 : γ 0 = z₁ := by simp [γ]
  have h1 : γ 1 = z₂ := by simp [γ]
  simpa [segMonodromy, γ, h0, h1] using h

private noncomputable def chainProd {n : ℕ} (g : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | k + 1 => g k * chainProd g k

private lemma chainProd_add {n : ℕ} (g : ℕ → Matrix (Fin n) (Fin n) ℂ) (m k : ℕ) :
    chainProd (fun j ↦ g (m + j)) k * chainProd g m = chainProd g (m + k) := by
  induction k with
  | zero => simp [chainProd]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [chainProd]
    rw [Matrix.mul_assoc, ih]

private lemma isUnit_chainProd {n : ℕ} {g : ℕ → Matrix (Fin n) (Fin n) ℂ} {m : ℕ}
    (hg : ∀ k < m, IsUnit (g k)) : IsUnit (chainProd g m) := by
  induction m with
  | zero => simp [chainProd]
  | succ m ih =>
    exact (hg m (Nat.lt_succ_self m)).mul (ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk))

private lemma chainProd_const_one {n : ℕ} {g : ℕ → Matrix (Fin n) (Fin n) ℂ} {m : ℕ}
    (hg : ∀ k < m, g k = 1) : chainProd g m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [chainProd, hg m (Nat.lt_succ_self m), ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)]

private lemma chainProd_congr {n : ℕ} {g₁ g₂ : ℕ → Matrix (Fin n) (Fin n) ℂ} {m : ℕ}
    (hg : ∀ k < m, g₁ k = g₂ k) : chainProd g₁ m = chainProd g₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [chainProd]
    rw [hg m (Nat.lt_succ_self m), ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)]

private lemma grid_row_comm {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ} (A B : ℕ → ℂ) (N : ℕ)
    (hcell : ∀ j < N,
      segMonodromy F (A (j + 1)) (B (j + 1)) * segMonodromy F (A j) (A (j + 1)) =
        segMonodromy F (B j) (B (j + 1)) * segMonodromy F (A j) (B j)) :
    segMonodromy F (A N) (B N) * chainProd (fun j ↦ segMonodromy F (A j) (A (j + 1))) N =
      chainProd (fun j ↦ segMonodromy F (B j) (B (j + 1))) N * segMonodromy F (A 0) (B 0) := by
  induction N with
  | zero => simp [chainProd]
  | succ N ih =>
    simp only [chainProd]
    calc
      segMonodromy F (A (N + 1)) (B (N + 1)) *
          (segMonodromy F (A N) (A (N + 1)) *
            chainProd (fun j ↦ segMonodromy F (A j) (A (j + 1))) N)
          = (segMonodromy F (A (N + 1)) (B (N + 1)) * segMonodromy F (A N) (A (N + 1))) *
              chainProd (fun j ↦ segMonodromy F (A j) (A (j + 1))) N := by rw [Matrix.mul_assoc]
      _ = (segMonodromy F (B N) (B (N + 1)) * segMonodromy F (A N) (B N)) *
            chainProd (fun j ↦ segMonodromy F (A j) (A (j + 1))) N := by
          rw [hcell N (Nat.lt_succ_self N)]
      _ = segMonodromy F (B N) (B (N + 1)) *
            (segMonodromy F (A N) (B N) *
              chainProd (fun j ↦ segMonodromy F (A j) (A (j + 1))) N) := by rw [Matrix.mul_assoc]
      _ = segMonodromy F (B N) (B (N + 1)) *
            (chainProd (fun j ↦ segMonodromy F (B j) (B (j + 1))) N *
              segMonodromy F (A 0) (B 0)) := by
          rw [ih fun j hj ↦ hcell j (Nat.lt_succ_of_lt hj)]
      _ = (segMonodromy F (B N) (B (N + 1)) *
            chainProd (fun j ↦ segMonodromy F (B j) (B (j + 1))) N) *
            segMonodromy F (A 0) (B 0) := by rw [Matrix.mul_assoc]

private lemma grid_rect_comm {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (G : ℕ → ℕ → ℂ) (M N : ℕ)
    (hcell : ∀ i < M, ∀ j < N,
      segMonodromy F (G i (j + 1)) (G (i + 1) (j + 1)) *
          segMonodromy F (G i j) (G i (j + 1)) =
        segMonodromy F (G (i + 1) j) (G (i + 1) (j + 1)) *
          segMonodromy F (G i j) (G (i + 1) j)) :
    chainProd (fun i ↦ segMonodromy F (G i N) (G (i + 1) N)) M *
        chainProd (fun j ↦ segMonodromy F (G 0 j) (G 0 (j + 1))) N =
      chainProd (fun j ↦ segMonodromy F (G M j) (G M (j + 1))) N *
        chainProd (fun i ↦ segMonodromy F (G i 0) (G (i + 1) 0)) M := by
  induction M with
  | zero => simp [chainProd]
  | succ M ih =>
    simp only [chainProd]
    have hrow := grid_row_comm (G M) (G (M + 1)) N (hcell M (Nat.lt_succ_self M))
    calc
      segMonodromy F (G M N) (G (M + 1) N) *
          chainProd (fun i ↦ segMonodromy F (G i N) (G (i + 1) N)) M *
          chainProd (fun j ↦ segMonodromy F (G 0 j) (G 0 (j + 1))) N
          = segMonodromy F (G M N) (G (M + 1) N) *
              (chainProd (fun i ↦ segMonodromy F (G i N) (G (i + 1) N)) M *
                chainProd (fun j ↦ segMonodromy F (G 0 j) (G 0 (j + 1))) N) := by
            rw [Matrix.mul_assoc]
      _ = segMonodromy F (G M N) (G (M + 1) N) *
            (chainProd (fun j ↦ segMonodromy F (G M j) (G M (j + 1))) N *
              chainProd (fun i ↦ segMonodromy F (G i 0) (G (i + 1) 0)) M) := by
            rw [ih fun i hi j hj ↦ hcell i (Nat.lt_succ_of_lt hi) j hj]
      _ = (segMonodromy F (G M N) (G (M + 1) N) *
              chainProd (fun j ↦ segMonodromy F (G M j) (G M (j + 1))) N) *
              chainProd (fun i ↦ segMonodromy F (G i 0) (G (i + 1) 0)) M := by
            rw [Matrix.mul_assoc]
      _ = (chainProd (fun j ↦ segMonodromy F (G (M + 1) j) (G (M + 1) (j + 1))) N *
              segMonodromy F (G M 0) (G (M + 1) 0)) *
              chainProd (fun i ↦ segMonodromy F (G i 0) (G (i + 1) 0)) M := by rw [hrow]
      _ = chainProd (fun j ↦ segMonodromy F (G (M + 1) j) (G (M + 1) (j + 1))) N *
            (segMonodromy F (G M 0) (G (M + 1) 0) *
              chainProd (fun i ↦ segMonodromy F (G i 0) (G (i + 1) 0)) M) := by
            rw [Matrix.mul_assoc]

private lemma exists_homotopy_grid {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hU : IsOpen U) (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {H : ℝ × ℝ → ℂ} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ i < 2 * K, ∀ j < 2 * K, LocalBallFund U F H (2 * K) i j := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcov : ∀ p : S, ∃ (r : ℝ) (δ : ℝ) (Φ : ℂ → Matrix (Fin n) (Fin n) ℂ),
      0 < r ∧ 0 < δ ∧ ball (H p.1) δ ⊆ U ∧ (∀ z ∈ ball (H p.1) δ, IsUnit (Φ z)) ∧
      (∀ {γ γ' : ℝ → ℂ} {a b : ℝ}, a ≤ b → MapsTo γ (Icc a b) (ball (H p.1) δ) →
        (∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t) →
        ContinuousOn γ' (Icc a b) →
        pathMonodromy F γ γ' a b = Φ (γ b) * (Φ (γ a))⁻¹) ∧
      (∀ q ∈ S, q ∈ ball p.1 r → H q ∈ ball (H p.1) δ) := by
    intro p
    obtain ⟨δ, hδ_pos, hδ_sub, Φ, _, _, hΦ_unit, hpath⟩ :=
      exists_local_holomorphic_fundMat hU hF (hH_mem p.1 p.2)
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hH_cont p.1 p.2 δ hδ_pos
    exact ⟨r, δ, Φ, hr_pos, hδ_pos, hδ_sub, hΦ_unit, hpath, fun q hq hqr ↦
      Metric.mem_ball.mpr (hr q hq (Metric.mem_ball.mp hqr))⟩
  choose r δ Φ hr_pos hδ_pos hδ_sub hΦ_unit hpath hmap using hcov
  obtain ⟨η, hη_pos, hη⟩ := lebesgue_number_lemma_of_metric (s := S)
    (c := fun p : S ↦ ball p.1 (r p)) hS_comp (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos ⟨p, hp⟩)⟩)
  let K : ℕ := max 1 (Nat.ceil (1 / η) + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  let M : ℕ := 2 * K
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hinv_lt : (1 : ℝ) / (M : ℝ) < η := by
    have hK_gt : 1 / η < (K : ℝ) := by
      have h1 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (1 / η) : ℝ) + 1) ≤ (K : ℝ) := by
        exact_mod_cast (le_max_right 1 (Nat.ceil (1 / η) + 1))
      linarith
    have hM_gt : 1 / η < (M : ℝ) := by
      have : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * K)
      linarith
    rw [div_lt_iff₀ hM_pos]
    linarith [(div_lt_iff₀ hη_pos).mp hM_gt]
  refine ⟨K, hK1, fun i hi j hj ↦ ?_⟩
  let cx : ℝ := ((i : ℝ) + 1 / 2) / (M : ℝ)
  let cy : ℝ := ((j : ℝ) + 1 / 2) / (M : ℝ)
  have hc_mem : (cx, cy) ∈ S := by
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · rw [div_le_one hM_pos]
      have : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ M)
      linarith
    · rw [div_le_one hM_pos]
      have : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ M)
      linarith
  obtain ⟨p, hp_sub⟩ := hη (cx, cy) hc_mem
  refine ⟨H p.1, δ p, Φ p, hδ_pos p, hδ_sub p, hΦ_unit p, hpath p, fun q hq ↦ ?_⟩
  have hqS : q ∈ S := by
    refine ⟨⟨(by positivity : (0 : ℝ) ≤ (i : ℝ) / (M : ℝ)).trans hq.1.1,
        hq.1.2.trans ((div_le_one hM_pos).mpr (by exact_mod_cast hi))⟩,
      ⟨(by positivity : (0 : ℝ) ≤ (j : ℝ) / (M : ℝ)).trans hq.2.1,
        hq.2.2.trans ((div_le_one hM_pos).mpr (by exact_mod_cast hj))⟩⟩
  have hq_ball : q ∈ ball (cx, cy) η := by
    rw [Metric.mem_ball, Prod.dist_eq]
    have hhalf : (1 / 2 : ℝ) / (M : ℝ) < η :=
      lt_of_le_of_lt (by gcongr; norm_num) hinv_lt
    have hq1 : dist q.1 cx < η := by
      rw [Real.dist_eq, abs_lt]
      have h1 : (i : ℝ) / (M : ℝ) ≤ q.1 := hq.1.1
      have h2 : q.1 ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) := hq.1.2
      have hd1 : ((i + 1 : ℕ) : ℝ) / (M : ℝ) - cx = (1 / 2) / (M : ℝ) := by
        dsimp [cx]; push_cast; ring
      have hd2 : cx - (i : ℝ) / (M : ℝ) = (1 / 2) / (M : ℝ) := by dsimp [cx]; ring
      constructor <;> linarith
    have hq2 : dist q.2 cy < η := by
      rw [Real.dist_eq, abs_lt]
      have h1 : (j : ℝ) / (M : ℝ) ≤ q.2 := hq.2.1
      have h2 : q.2 ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := hq.2.2
      have hd1 : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - cy = (1 / 2) / (M : ℝ) := by
        dsimp [cy]; push_cast; ring
      have hd2 : cy - (j : ℝ) / (M : ℝ) = (1 / 2) / (M : ℝ) := by dsimp [cy]; ring
      constructor <;> linarith
    exact max_lt hq1 hq2
  exact hmap p q hqS (hp_sub hq_ball)

private lemma pathMonodromy_eq_chainProd {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {γ γ' : ℝ → ℂ} {a b : ℝ} {M : ℕ} (hM : 0 < M) (hab : a ≤ b)
    (hγ_mem : MapsTo γ (Icc a b) U)
    (hγ_d : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b))
    (hstep : ∀ k < M,
      pathMonodromy F γ γ' (a + (b - a) * ((k : ℝ) / (M : ℝ)))
          (a + (b - a) * (((k + 1 : ℕ) : ℝ) / (M : ℝ))) =
        segMonodromy F (γ (a + (b - a) * ((k : ℝ) / (M : ℝ))))
          (γ (a + (b - a) * (((k + 1 : ℕ) : ℝ) / (M : ℝ))))) :
    pathMonodromy F γ γ' a b =
      chainProd (fun k ↦
        segMonodromy F (γ (a + (b - a) * ((k : ℝ) / (M : ℝ))))
          (γ (a + (b - a) * (((k + 1 : ℕ) : ℝ) / (M : ℝ))))) M := by
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦ (hγ_d t ht).continuousWithinAt
  have hFγ : ∀ i j, ContinuousOn (fun t ↦ F (γ t) i j) (Icc a b) := fun i j ↦
    (hF i j).continuousOn.comp hγ_cont hγ_mem
  have hpt : ∀ k ≤ M,
      pathMonodromy F γ γ' a (a + (b - a) * ((k : ℝ) / (M : ℝ))) =
        chainProd (fun j ↦
          segMonodromy F (γ (a + (b - a) * ((j : ℝ) / (M : ℝ))))
            (γ (a + (b - a) * (((j + 1 : ℕ) : ℝ) / (M : ℝ))))) k := by
    intro k
    induction k with
    | zero => intro _; simp [chainProd, pathMonodromy]
    | succ k ih =>
      intro hk
      have hk_lt : k < M := Nat.lt_of_succ_le hk
      let t₀ : ℝ := a + (b - a) * ((k : ℝ) / (M : ℝ))
      let t₁ : ℝ := a + (b - a) * (((k + 1 : ℕ) : ℝ) / (M : ℝ))
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have ha_t₀ : a ≤ t₀ := by
        dsimp [t₀]
        linarith [mul_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ (k : ℝ) / (M : ℝ))]
      have ht₀_t₁ : t₀ ≤ t₁ := by
        dsimp [t₀, t₁]
        have h1 : (k : ℝ) / (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ k
        linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)]
      have ht₁_b : t₁ ≤ b := by
        dsimp [t₁]
        have h1 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 :=
          (div_le_one hM_pos).mpr (by exact_mod_cast hk)
        linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)]
      have hsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc_right ht₁_b
      have hcoc := pathMonodromy_cocycle ha_t₀ ht₀_t₁
        (fun i j ↦ (hFγ i j).mono hsub) (hγ'_cont.mono hsub)
      rw [← hcoc, hstep k hk_lt, ih hk_lt.le]
      rfl
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  simpa [div_self hM_ne] using hpt M le_rfl

private lemma homotopy_grid_identity {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hU : IsOpen U) (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {H : ℝ × ℝ → ℂ} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U) :
    ∃ K : ℕ, 1 ≤ K ∧
      (∀ i < 2 * K, ∀ j < 2 * K, LocalBallFund U F H (2 * K) i j) ∧
      IsUnit (chainProd (fun i ↦ segMonodromy F
        (H ((i : ℝ) / ((2 * K : ℕ) : ℝ), 0))
        (H (((i + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ), 0))) (2 * K)) ∧
      chainProd (fun i ↦ segMonodromy F
          (H ((i : ℝ) / ((2 * K : ℕ) : ℝ), 1))
          (H (((i + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ), 1))) (2 * K) *
        chainProd (fun j ↦ segMonodromy F
          (H (0, (j : ℝ) / ((2 * K : ℕ) : ℝ)))
          (H (0, ((j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) (2 * K) =
      chainProd (fun j ↦ segMonodromy F
          (H (1, (j : ℝ) / ((2 * K : ℕ) : ℝ)))
          (H (1, ((j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) (2 * K) *
        chainProd (fun i ↦ segMonodromy F
          (H ((i : ℝ) / ((2 * K : ℕ) : ℝ), 0))
          (H (((i + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ), 0))) (2 * K) := by
  obtain ⟨K, hK1, hgrid⟩ := exists_homotopy_grid hU hF hH_cont hH_mem
  let M := 2 * K
  let G : ℕ → ℕ → ℂ := fun i j ↦ H ((i : ℝ) / (M : ℝ), (j : ℝ) / (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hcell : ∀ i < M, ∀ j < M,
      segMonodromy F (G i (j + 1)) (G (i + 1) (j + 1)) *
          segMonodromy F (G i j) (G i (j + 1)) =
        segMonodromy F (G (i + 1) j) (G (i + 1) (j + 1)) *
          segMonodromy F (G i j) (G (i + 1) j) := by
    intro i hi j hj
    obtain ⟨w, δ, Φ, _, _, hΦ_unit, hpath, hbox⟩ := hgrid i hi j hj
    have hle_i : (i : ℝ) / (M : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ i
    have hle_j : (j : ℝ) / (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ j
    have h00 : G i j ∈ ball w δ := hbox _ ⟨⟨le_rfl, hle_i⟩, ⟨le_rfl, hle_j⟩⟩
    have h01 : G i (j + 1) ∈ ball w δ := hbox _ ⟨⟨le_rfl, hle_i⟩, ⟨hle_j, le_rfl⟩⟩
    have h10 : G (i + 1) j ∈ ball w δ := hbox _ ⟨⟨hle_i, le_rfl⟩, ⟨le_rfl, hle_j⟩⟩
    have h11 : G (i + 1) (j + 1) ∈ ball w δ := hbox _ ⟨⟨hle_i, le_rfl⟩, ⟨hle_j, le_rfl⟩⟩
    rw [segMonodromy_cocycle_on_ball hpath h01 h11,
      segMonodromy_cocycle_on_ball hpath h00 h01,
      segMonodromy_cocycle_on_ball hpath h10 h11,
      segMonodromy_cocycle_on_ball hpath h00 h10]
    have hu01 := (Matrix.isUnit_iff_isUnit_det _).mp (hΦ_unit _ h01)
    have hu10 := (Matrix.isUnit_iff_isUnit_det _).mp (hΦ_unit _ h10)
    calc
      Φ (G (i + 1) (j + 1)) * (Φ (G i (j + 1)))⁻¹ * (Φ (G i (j + 1)) * (Φ (G i j))⁻¹)
          = Φ (G (i + 1) (j + 1)) * ((Φ (G i (j + 1)))⁻¹ * Φ (G i (j + 1))) *
              (Φ (G i j))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Φ (G (i + 1) (j + 1)) * (Φ (G i j))⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hu01, Matrix.mul_one]
      _ = Φ (G (i + 1) (j + 1)) * ((Φ (G (i + 1) j))⁻¹ * Φ (G (i + 1) j)) *
              (Φ (G i j))⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu10, Matrix.mul_one]
      _ = Φ (G (i + 1) (j + 1)) * (Φ (G (i + 1) j))⁻¹ *
              (Φ (G (i + 1) j) * (Φ (G i j))⁻¹) := by simp only [Matrix.mul_assoc]
  have hleft_unit : IsUnit (chainProd (fun i ↦ segMonodromy F (G i 0) (G (i + 1) 0)) M) := by
    refine isUnit_chainProd fun i hi ↦ ?_
    obtain ⟨w, δ, Φ, _, _, hΦ_unit, hpath, hbox⟩ := hgrid i hi 0 (by omega)
    have hle_i : (i : ℝ) / (M : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ i
    have hle_0 : ((0 : ℕ) : ℝ) / (M : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) / (M : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ 0
    have h00 : G i 0 ∈ ball w δ := hbox _ ⟨⟨le_rfl, hle_i⟩, ⟨le_rfl, hle_0⟩⟩
    have h10 : G (i + 1) 0 ∈ ball w δ := hbox _ ⟨⟨hle_i, le_rfl⟩, ⟨le_rfl, hle_0⟩⟩
    rw [segMonodromy_cocycle_on_ball hpath h00 h10]
    have hu0 := (Matrix.isUnit_iff_isUnit_det _).mp (hΦ_unit _ h00)
    have hu0_inv : IsUnit (Φ (G i 0))⁻¹ :=
      ⟨⟨(Φ (G i 0))⁻¹, Φ (G i 0), Matrix.nonsing_inv_mul _ hu0, Matrix.mul_nonsing_inv _ hu0⟩,
        rfl⟩
    exact (hΦ_unit _ h10).mul hu0_inv
  have hrect := grid_rect_comm G M M hcell
  have hG0 : ∀ i, G i 0 = H ((i : ℝ) / (M : ℝ), 0) := fun i ↦ by simp [G]
  have hGM : ∀ i, G i M = H ((i : ℝ) / (M : ℝ), 1) := fun i ↦ by simp [G, div_self hM_ne]
  have h0G : ∀ j, G 0 j = H (0, (j : ℝ) / (M : ℝ)) := fun j ↦ by simp [G]
  have hMG : ∀ j, G M j = H (1, (j : ℝ) / (M : ℝ)) := fun j ↦ by simp [G, div_self hM_ne]
  refine ⟨K, hK1, hgrid, ?_, ?_⟩
  · simpa only [hG0] using hleft_unit
  · simpa only [hG0, hGM, h0G, hMG] using hrect

private lemma homotopy_horiz_edge_eq {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {H : ℝ × ℝ → ℂ} {γ γ' : ℝ → ℂ} {K i₀ : ℕ} (hi₀ : i₀ < 2 * K) {s₀ : ℝ}
    (hs₀_mem : s₀ ∈ Icc ((i₀ : ℝ) / ((2 * K : ℕ) : ℝ)) (((i₀ + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))
    (hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1)
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U)
    (hedge : ∀ t ∈ Icc (0 : ℝ) 1, H (s₀, t) = γ t)
    (hγ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hγ'_cont : ContinuousOn γ' (Icc 0 1))
    (hgrid : ∀ i < 2 * K, ∀ j < 2 * K, LocalBallFund U F H (2 * K) i j) :
    pathMonodromy F γ γ' 0 1 =
      chainProd (fun j ↦ segMonodromy F
        (H (s₀, (j : ℝ) / ((2 * K : ℕ) : ℝ)))
        (H (s₀, ((j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) (2 * K) := by
  let M := 2 * K
  have hM_pos : 0 < M := by omega
  have h1 := pathMonodromy_eq_chainProd hF hM_pos zero_le_one
    (fun t ht ↦ by rw [← hedge t ht]; exact hH_mem _ ⟨hs₀_Icc, ht⟩)
    hγ_d hγ'_cont (fun k hk ↦ by
      obtain ⟨w, δ, Φ, _, _, _, hpath, hbox⟩ := hgrid i₀ hi₀ k hk
      let t₀ : ℝ := (k : ℝ) / (M : ℝ)
      let t₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (M : ℝ)
      have ht₀₁ : t₀ ≤ t₁ := by dsimp [t₀, t₁]; gcongr; exact_mod_cast Nat.le_succ k
      have hsub : Icc t₀ t₁ ⊆ Icc (0 : ℝ) 1 := fun t ht ↦
        ⟨(by positivity : (0 : ℝ) ≤ t₀).trans ht.1,
          ht.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))⟩
      have hmap : MapsTo γ (Icc t₀ t₁) (ball w δ) := fun t ht ↦ by
        rw [← hedge t (hsub ht)]
        exact hbox (s₀, t) ⟨hs₀_mem, ht⟩
      have hseg := segMonodromy_cocycle_on_ball hpath
        (hmap (left_mem_Icc.mpr ht₀₁)) (hmap (right_mem_Icc.mpr ht₀₁))
      have hp := hpath ht₀₁ hmap (fun t ht ↦ (hγ_d t (hsub ht)).mono hsub) (hγ'_cont.mono hsub)
      have heq0 : 0 + (1 - 0) * ((k : ℝ) / (M : ℝ)) = t₀ := by simp [t₀]
      have heq1 : 0 + (1 - 0) * (((k + 1 : ℕ) : ℝ) / (M : ℝ)) = t₁ := by simp [t₁]
      rw [heq0, heq1]
      exact hp.trans hseg.symm)
  rw [h1]
  refine chainProd_congr fun k hk ↦ ?_
  have ht0 : (k : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)⟩
  have ht1 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  have harg0 : 0 + (1 - 0) * ((k : ℝ) / (M : ℝ)) = (k : ℝ) / (M : ℝ) := by ring
  have harg1 : 0 + (1 - 0) * (((k + 1 : ℕ) : ℝ) / (M : ℝ)) = ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
    ring
  rw [harg0, harg1, hedge _ ht0, hedge _ ht1]

private lemma homotopy_bot_half_eq {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {H : ℝ × ℝ → ℂ} {γ γ' : ℝ → ℂ} {K offset : ℕ} {c : ℝ}
    (hK_pos : 0 < K) (hM_bound : offset + K ≤ 2 * K) (hc_eq : (offset : ℝ) = c * (K : ℝ))
    (hc_mem : c ∈ Icc (0 : ℝ) 1)
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U)
    (hbot : ∀ t ∈ Icc (c / 2) ((c + 1) / 2), H (0, t) = γ (2 * t - c))
    (hγ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hγ'_cont : ContinuousOn γ' (Icc 0 1))
    (hgrid : ∀ i < 2 * K, ∀ j < 2 * K, LocalBallFund U F H (2 * K) i j) :
    pathMonodromy F γ γ' 0 1 =
      chainProd (fun j ↦ segMonodromy F
        (H (0, ((offset + j : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))
        (H (0, ((offset + j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) K := by
  let M := 2 * K
  have hM2 : (M : ℝ) = 2 * (K : ℝ) := by simp [M]
  have hK_ne : (K : ℝ) ≠ 0 := by positivity
  have hhalf_mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t + c) / 2 ∈ Icc (c / 2) ((c + 1) / 2) :=
    fun ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhalf_Icc : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t + c) / 2 ∈ Icc (0 : ℝ) 1 :=
    fun ht ↦ ⟨by linarith [ht.1, hc_mem.1], by linarith [ht.2, hc_mem.2]⟩
  have hhalf_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → H (0, (t + c) / 2) = γ t := fun {t} ht ↦ by
    have h := hbot ((t + c) / 2) (hhalf_mem ht)
    have harg : 2 * ((t + c) / 2) - c = t := by ring
    rwa [harg] at h
  have h1 := pathMonodromy_eq_chainProd hF hK_pos zero_le_one
    (fun t ht ↦ by
      rw [← hhalf_eq ht]
      exact hH_mem _ ⟨left_mem_Icc.mpr zero_le_one, hhalf_Icc ht⟩)
    hγ_d hγ'_cont (fun k hk ↦ by
      obtain ⟨w, δ, Φ, _, _, _, hpath, hbox⟩ := hgrid 0 (by omega) (offset + k) (by omega)
      let t₀ : ℝ := (k : ℝ) / (K : ℝ)
      let t₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (K : ℝ)
      have ht₀₁ : t₀ ≤ t₁ := by dsimp [t₀, t₁]; gcongr; exact_mod_cast Nat.le_succ k
      have hsub : Icc t₀ t₁ ⊆ Icc (0 : ℝ) 1 := fun t ht ↦
        ⟨(by positivity : (0 : ℝ) ≤ t₀).trans ht.1,
          ht.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))⟩
      have hmap : MapsTo γ (Icc t₀ t₁) (ball w δ) := fun t ht ↦ by
        rw [← hhalf_eq (hsub ht)]
        have hbox_t : (t + c) / 2 ∈
            Icc (((offset + k : ℕ) : ℝ) / (M : ℝ))
              (((offset + k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
          have heq0 : ((offset + k : ℕ) : ℝ) / (M : ℝ) = (t₀ + c) / 2 := by
            dsimp [t₀]; push_cast; rw [hc_eq, hM2]; field_simp [hK_ne]; ring
          have heq1 : ((offset + k + 1 : ℕ) : ℝ) / (M : ℝ) = (t₁ + c) / 2 := by
            dsimp [t₁]; push_cast; rw [hc_eq, hM2]; field_simp [hK_ne]; ring
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact hbox (0, (t + c) / 2) ⟨⟨by simp, by positivity⟩, hbox_t⟩
      have hseg := segMonodromy_cocycle_on_ball hpath
        (hmap (left_mem_Icc.mpr ht₀₁)) (hmap (right_mem_Icc.mpr ht₀₁))
      have hp := hpath ht₀₁ hmap (fun t ht ↦ (hγ_d t (hsub ht)).mono hsub) (hγ'_cont.mono hsub)
      have heq0 : 0 + (1 - 0) * ((k : ℝ) / (K : ℝ)) = t₀ := by simp [t₀]
      have heq1 : 0 + (1 - 0) * (((k + 1 : ℕ) : ℝ) / (K : ℝ)) = t₁ := by simp [t₁]
      rw [heq0, heq1]
      exact hp.trans hseg.symm)
  rw [h1]
  refine chainProd_congr fun k hk ↦ ?_
  have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  have ht0 : ((offset + k : ℕ) : ℝ) / (M : ℝ) ∈ Icc (c / 2) ((c + 1) / 2) := by
    have heq : ((offset + k : ℕ) : ℝ) / (M : ℝ) = (c + (k : ℝ) / (K : ℝ)) / 2 := by
      push_cast; rw [hc_eq, hM2]; field_simp [hK_ne]
    rw [heq]
    have h0 : 0 ≤ (k : ℝ) / (K : ℝ) := by positivity
    have h1 : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk_le
    exact ⟨by linarith, by linarith⟩
  have ht1 : ((offset + k + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Icc (c / 2) ((c + 1) / 2) := by
    have heq : ((offset + k + 1 : ℕ) : ℝ) / (M : ℝ) = (c + ((k + 1 : ℕ) : ℝ) / (K : ℝ)) / 2 := by
      push_cast; rw [hc_eq, hM2]; field_simp [hK_ne]; ring
    rw [heq]
    have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (K : ℝ) := by positivity
    have h1 : ((k + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1_le
    exact ⟨by linarith, by linarith⟩
  have hmul0 : 2 * (((offset + k : ℕ) : ℝ) / (M : ℝ)) - c = (k : ℝ) / (K : ℝ) := by
    push_cast; rw [hc_eq, hM2]; field_simp [hK_ne]; ring
  have hmul1 : 2 * (((offset + k + 1 : ℕ) : ℝ) / (M : ℝ)) - c =
      ((k + 1 : ℕ) : ℝ) / (K : ℝ) := by
    push_cast; rw [hc_eq, hM2]; field_simp [hK_ne]; ring
  have harg0 : 0 + (1 - 0) * ((k : ℝ) / (K : ℝ)) = (k : ℝ) / (K : ℝ) := by ring
  have harg1 : 0 + (1 - 0) * (((k + 1 : ℕ) : ℝ) / (K : ℝ)) = ((k + 1 : ℕ) : ℝ) / (K : ℝ) := by
    ring
  rw [harg0, harg1, hbot _ ht0, hbot _ ht1, hmul0, hmul1]

private lemma chainProd_segMonodromy_const {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {g : ℝ → ℂ} {M : ℕ} (hc : ∀ s ∈ Icc (0 : ℝ) 1, g s = g 0) :
    chainProd (fun i ↦ segMonodromy F
      (g ((i : ℝ) / (M : ℝ))) (g (((i + 1 : ℕ) : ℝ) / (M : ℝ)))) M = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rfl
  · have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    refine chainProd_const_one fun i hi ↦ ?_
    have hi0 : (i : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hi.le)⟩
    have hi1 : ((i + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hi)⟩
    rw [hc _ hi0, hc _ hi1, segMonodromy_self]

private lemma homotopy_edge_one_eq {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {H : ℝ × ℝ → ℂ} {γ₁ γ₁' : ℝ → ℂ} {K : ℕ} (hK1 : 1 ≤ K)
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U)
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ₁ t)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_cont : ContinuousOn γ₁' (Icc 0 1))
    (hgrid : ∀ i < 2 * K, ∀ j < 2 * K, LocalBallFund U F H (2 * K) i j) :
    pathMonodromy F γ₁ γ₁' 0 1 =
      chainProd (fun j ↦ segMonodromy F
        (H (1, (j : ℝ) / ((2 * K : ℕ) : ℝ)))
        (H (1, ((j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) (2 * K) := by
  let M := 2 * K
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  exact homotopy_horiz_edge_eq hF (i₀ := M - 1) (by omega)
    ⟨(div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le M 1), by
      have h : M - 1 + 1 = M := by omega
      rw [h, div_self hM_ne]⟩
    (right_mem_Icc.mpr zero_le_one) hH_mem htop hγ₁_d hγ₁'_cont hgrid

private lemma homotopy_free_conj_of_bot {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {γ₁ γ₁' : ℝ → ℂ} {H : ℝ × ℝ → ℂ} {K : ℕ} (hK1 : 1 ≤ K)
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U)
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ₁ t)
    (hloop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_cont : ContinuousOn γ₁' (Icc 0 1))
    (hgrid : ∀ i < 2 * K, ∀ j < 2 * K, LocalBallFund U F H (2 * K) i j)
    (hC_unit : IsUnit (chainProd (fun i ↦ segMonodromy F
      (H ((i : ℝ) / ((2 * K : ℕ) : ℝ), 0))
      (H (((i + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ), 0))) (2 * K)))
    (hrect : chainProd (fun i ↦ segMonodromy F
        (H ((i : ℝ) / ((2 * K : ℕ) : ℝ), 1))
        (H (((i + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ), 1))) (2 * K) *
      chainProd (fun j ↦ segMonodromy F
        (H (0, (j : ℝ) / ((2 * K : ℕ) : ℝ)))
        (H (0, ((j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) (2 * K) =
      chainProd (fun j ↦ segMonodromy F
        (H (1, (j : ℝ) / ((2 * K : ℕ) : ℝ)))
        (H (1, ((j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) (2 * K) *
      chainProd (fun i ↦ segMonodromy F
        (H ((i : ℝ) / ((2 * K : ℕ) : ℝ), 0))
        (H (((i + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ), 0))) (2 * K))
    {botMat : Matrix (Fin n) (Fin n) ℂ}
    (hbot_eq : botMat = chainProd (fun j ↦ segMonodromy F
      (H (0, (j : ℝ) / ((2 * K : ℕ) : ℝ)))
      (H (0, ((j + 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)))) (2 * K)) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, IsUnit C ∧
      pathMonodromy F γ₁ γ₁' 0 1 = C * botMat * C⁻¹ := by
  let M := 2 * K
  let C : Matrix (Fin n) (Fin n) ℂ :=
    chainProd (fun i ↦ segMonodromy F
      (H ((i : ℝ) / (M : ℝ), 0)) (H (((i + 1 : ℕ) : ℝ) / (M : ℝ), 0))) M
  have hR_eq_C : chainProd (fun i ↦ segMonodromy F
      (H ((i : ℝ) / (M : ℝ), 1)) (H (((i + 1 : ℕ) : ℝ) / (M : ℝ), 1))) M = C := by
    refine chainProd_congr fun i hi ↦ ?_
    have hi0 : (i : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)⟩
    have hi1 : ((i + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩
    rw [(hloop _ hi0).symm, (hloop _ hi1).symm]
  have htop_eq := homotopy_edge_one_eq hF hK1 hH_mem htop hγ₁_d hγ₁'_cont hgrid
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_unit
  refine ⟨C, hC_unit, ?_⟩
  rw [hbot_eq, htop_eq]
  rw [hR_eq_C] at hrect
  calc
    chainProd (fun j ↦ segMonodromy F
        (H (1, (j : ℝ) / (M : ℝ))) (H (1, ((j + 1 : ℕ) : ℝ) / (M : ℝ)))) M
        = chainProd (fun j ↦ segMonodromy F
            (H (1, (j : ℝ) / (M : ℝ))) (H (1, ((j + 1 : ℕ) : ℝ) / (M : ℝ)))) M *
            (C * C⁻¹) := by
          rw [Matrix.mul_nonsing_inv C hC_det, Matrix.mul_one]
    _ = (chainProd (fun j ↦ segMonodromy F
            (H (1, (j : ℝ) / (M : ℝ))) (H (1, ((j + 1 : ℕ) : ℝ) / (M : ℝ)))) M * C) * C⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = (C * chainProd (fun j ↦ segMonodromy F
            (H (0, (j : ℝ) / (M : ℝ))) (H (0, ((j + 1 : ℕ) : ℝ) / (M : ℝ)))) M) * C⁻¹ := by
          rw [← hrect]

/-- Fixed-endpoint homotopy invariance of monodromy for a holomorphic $n \times n$ complex linear
ODE on an open set $U \subseteq \mathbb{C}$. -/
theorem pathMonodromy_eq_of_homotopy_fixed {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hU : IsOpen U) (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {γ₀ γ₀' γ₁ γ₁' : ℝ → ℂ} {H : ℝ × ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U)
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ₀ t)
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ₁ t)
    (hleft : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (0, 0))
    (hright : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (0, 1))
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_cont : ContinuousOn γ₀' (Icc 0 1))
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_cont : ContinuousOn γ₁' (Icc 0 1)) :
    pathMonodromy F γ₀ γ₀' 0 1 = pathMonodromy F γ₁ γ₁' 0 1 := by
  obtain ⟨K, hK1, hgrid, _, hrect⟩ := homotopy_grid_identity hU hF hH_cont hH_mem
  let M := 2 * K
  have hL1 := chainProd_segMonodromy_const (F := F) (g := fun s ↦ H (s, 0)) (M := M) hleft
  have hR1 := chainProd_segMonodromy_const (F := F) (g := fun s ↦ H (s, 1)) (M := M) hright
  have hbot_eq := homotopy_horiz_edge_eq hF (i₀ := 0) (by omega)
    ⟨by simp, by positivity⟩ (left_mem_Icc.mpr zero_le_one) hH_mem hbot hγ₀_d hγ₀'_cont hgrid
  have htop_eq := homotopy_edge_one_eq hF hK1 hH_mem htop hγ₁_d hγ₁'_cont hgrid
  rw [hbot_eq, htop_eq]
  rw [hR1, hL1, Matrix.one_mul, Matrix.mul_one] at hrect
  exact hrect

/-- Free closed-loop homotopy conjugacy invariance: freely homotopic closed $C^1$ loops in $U$
have conjugate monodromy matrices. -/
theorem pathMonodromy_conj_of_free_homotopy {n : ℕ} {U : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hU : IsOpen U) (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {γ₀ γ₀' γ₁ γ₁' : ℝ → ℂ} {H : ℝ × ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U)
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ₀ t)
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ₁ t)
    (hloop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))
    (hγ₀_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₀' t) (Icc 0 1) t)
    (hγ₀'_cont : ContinuousOn γ₀' (Icc 0 1))
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_cont : ContinuousOn γ₁' (Icc 0 1)) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, IsUnit C ∧
      pathMonodromy F γ₁ γ₁' 0 1 = C * pathMonodromy F γ₀ γ₀' 0 1 * C⁻¹ := by
  obtain ⟨K, hK1, hgrid, hC_unit, hrect⟩ := homotopy_grid_identity hU hF hH_cont hH_mem
  have hbot_eq := homotopy_horiz_edge_eq hF (i₀ := 0) (by omega)
    ⟨by simp, by positivity⟩ (left_mem_Icc.mpr zero_le_one) hH_mem hbot hγ₀_d hγ₀'_cont hgrid
  exact homotopy_free_conj_of_bot hF hK1 hH_mem htop hloop hγ₁_d hγ₁'_cont hgrid hC_unit hrect
    hbot_eq

/-- Free closed-loop homotopy conjugacy invariance when the bottom edge is a concatenation of two
$C^1$ paths $\gamma_a$ (on $[0, 1/2]$) and $\gamma_b$ (on $[1/2, 1]$): the top loop monodromy is
conjugate to `pathMonodromy F γb γb' 0 1 * pathMonodromy F γa γa' 0 1`. -/
theorem pathMonodromy_conj_of_free_homotopy_concat {n : ℕ} {U : Set ℂ}
    {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hU : IsOpen U) (hF : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ F z i j) U)
    {γa γa' γb γb' γ₁ γ₁' : ℝ → ℂ} {H : ℝ × ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ U)
    (hbot_a : ∀ t ∈ Icc (0 : ℝ) (1 / 2), H (0, t) = γa (2 * t))
    (hbot_b : ∀ t ∈ Icc (1 / 2 : ℝ) 1, H (0, t) = γb (2 * t - 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ₁ t)
    (hloop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))
    (hγa_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γa (γa' t) (Icc 0 1) t)
    (hγa'_cont : ContinuousOn γa' (Icc 0 1))
    (hγb_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γb (γb' t) (Icc 0 1) t)
    (hγb'_cont : ContinuousOn γb' (Icc 0 1))
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_cont : ContinuousOn γ₁' (Icc 0 1)) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, IsUnit C ∧
      pathMonodromy F γ₁ γ₁' 0 1 =
        C * (pathMonodromy F γb γb' 0 1 * pathMonodromy F γa γa' 0 1) * C⁻¹ := by
  obtain ⟨K, hK1, hgrid, hC_unit, hrect⟩ := homotopy_grid_identity hU hF hH_cont hH_mem
  let M := 2 * K
  have hK_pos : 0 < K := by omega
  have hbot_a_eq := homotopy_bot_half_eq hF (offset := 0) (c := 0) hK_pos (by omega)
    (by simp) (left_mem_Icc.mpr zero_le_one) hH_mem
    (fun t ht ↦ by
      have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa using hbot_a t ht')
    hγa_d hγa'_cont hgrid
  have hbot_b_eq := homotopy_bot_half_eq hF (offset := K) (c := 1) hK_pos (by omega)
    (by simp) (right_mem_Icc.mpr zero_le_one) hH_mem
    (fun t ht ↦ by
      have ht' : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hbot_b t ht')
    hγb_d hγb'_cont hgrid
  have hbot_split :
      pathMonodromy F γb γb' 0 1 * pathMonodromy F γa γa' 0 1 =
        chainProd (fun j ↦ segMonodromy F
          (H (0, (j : ℝ) / (M : ℝ))) (H (0, ((j + 1 : ℕ) : ℝ) / (M : ℝ)))) M := by
    rw [hbot_a_eq, hbot_b_eq]
    have hadd := chainProd_add (fun j ↦ segMonodromy F
      (H (0, (j : ℝ) / (M : ℝ))) (H (0, ((j + 1 : ℕ) : ℝ) / (M : ℝ)))) K K
    have h2K : K + K = M := by omega
    rw [h2K] at hadd
    simpa [M, Nat.zero_add, Nat.add_assoc] using hadd
  exact homotopy_free_conj_of_bot hF hK1 hH_mem htop hloop hγ₁_d hγ₁'_cont hgrid hC_unit hrect
    hbot_split

/-- Monodromy around the positively oriented unit circle `γ(t) = Complex.exp (2 * Real.pi * I * t)`
of the Fuchsian simple-pole connection `F(z) = (1 / z) • A` equals
`NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • A)`. -/
theorem pathMonodromy_unit_loop_exp_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    pathMonodromy (fun z ↦ (1 / z) • A)
      (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))
      (fun t ↦ 2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))
      0 1 =
      NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • A) := by
  let B : Matrix (Fin n) (Fin n) ℂ := (2 * Real.pi * Complex.I : ℂ) • A
  let Y : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ NormedSpace.exp (t • B)
  have hA_eq : EqOn
      (fun t : ℝ ↦ (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) •
        ((1 / Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) • A))
      (fun _ ↦ B) (Icc (0 : ℝ) 1) := by
    intro t _
    dsimp only
    rw [smul_smul]
    have hne : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hcoef : 2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
        (1 / Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) = 2 * Real.pi * Complex.I := by
      field_simp [hne]
    rw [hcoef]
  have hB_cont : ∀ i j, ContinuousOn (fun _ : ℝ ↦ B i j) (Icc 0 1) :=
    fun _ _ ↦ continuousOn_const
  have hA_cont : ∀ i j, ContinuousOn
      (fun t : ℝ ↦ ((2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) •
        ((1 / Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) • A)) i j) (Icc 0 1) :=
    fun i j ↦ (hB_cont i j).congr fun t ht ↦ by
      dsimp only
      exact congrFun (congrFun (hA_eq ht) i) j
  have hY_d : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun u : ℝ ↦ Y u i j) ((B * Y t) i j) (Icc 0 1) t := by
    open scoped Matrix.Norms.Operator in
    intro t _ i j
    have hexp := _root_.hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t
    let e : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M i j
    exact (e.hasFDerivAt.comp_hasDerivAt t hexp).hasDerivWithinAt
  have hfund := fundMat_eq_of_hasDerivWithinAt zero_le_one hB_cont hY_d
  have hY0 : Y 0 = 1 := by simp [Y]
  have hY1 : Y 1 = NormedSpace.exp B := by simp [Y]
  rw [pathMonodromy_def, fundMat_congr zero_le_one hA_cont hA_eq]
  rw [hY0, hY1, Matrix.mul_one] at hfund
  exact hfund.symm

end HomotopyInvariance

end Dynamics
