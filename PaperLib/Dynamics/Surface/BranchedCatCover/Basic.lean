module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Card

/-!
# Explicit Branched Double Cover of the 2-Torus and Lifted Pseudo-Anosov Homeomorphism

This module constructs an explicit elementary model of the $2$-fold branched double cover
$\Sigma \to \mathbb{T}^2$ branched over the four $2$-torsion points $P_4 \subset \mathbb{T}^2$,
together with an explicit lifted hyperbolic pseudo-Anosov homeomorphism
$\widetilde{B} : \Sigma \simeq_t \Sigma$ covering
$B = \begin{pmatrix} 5 & 2 \\ 2 & 1 \end{pmatrix}$.

Realizing $\Sigma = \{(p, w) \in \mathbb{T}^2 \times \mathbb{C} \mid w^2 = \varphi(p)\}$ with
$\varphi(x, y) = \sin(2\pi x) + i \sin(2\pi y)$ yields an unconditional compact path-connected
boundaryless topological $2$-manifold (`ChartedSpace (EuclideanSpace ℝ (Fin 2))`) carrying a
two-sided expansive lifted homeomorphism `Dynamics.branchedShearMap` built via a slit-plane
shear factorization.

## Main declarations

- `Dynamics.torusBranchFun`, `Dynamics.torusBranchLocus`, `Dynamics.torusBranchFun_eq_zero_iff`,
  `Dynamics.torusBranchLocus_eq_twoTorsion`, `Dynamics.ncard_torusBranchLocus`.
- `Dynamics.BranchedTorusSurface`, `Dynamics.branchedTorusProj`, `Dynamics.branchedOrigin`,
  `Dynamics.branchedTorusSwap`, `Dynamics.instCompactSpaceBranchedTorusSurface`,
  `Dynamics.instPathConnectedSpaceBranchedTorusSurface`,
  `Dynamics.instChartedSpaceBranchedTorusSurface`.
- `Dynamics.branchedShearMat₁`, `Dynamics.branchedShearMat₁_def`,
  `Dynamics.abs_det_branchedShearMat₁`, `Dynamics.branchedShearMat₂`,
  `Dynamics.branchedShearMat₂_def`, `Dynamics.abs_det_branchedShearMat₂`,
  `Dynamics.branchedBaseMat`, `Dynamics.isEuclideanHyperbolicMatrix_branchedBaseMat`,
  `Dynamics.branchedSlitLift`, `Dynamics.branchedShear₁`, `Dynamics.branchedShear₂`,
  `Dynamics.branchedShearMap`, `Dynamics.semiconj_branchedTorusProj_branchedShearMap`.
- `Dynamics.isTwoSidedExpansive_branchedShearMap`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Matrix Metric Set Topology

/-! ### 1. Base 2-torus trigonometric branch function and 4-point branch locus -/

section BranchFunction

/-- Trigonometric branch function $\varphi(x, y) = \sin(2\pi x) + i \sin(2\pi y)$ on
`EuclideanTorus 2`. -/
noncomputable def torusBranchFun : EuclideanTorus 2 → ℂ :=
  Quotient.lift (fun x : EuclideanSpace ℝ (Fin 2) ↦
    (Real.sin (2 * Real.pi * x.ofLp 0) : ℂ) +
      (Real.sin (2 * Real.pi * x.ofLp 1) : ℂ) * Complex.I)
    (fun x y hxy ↦ by
      obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp (Quotient.sound hxy)
      have hs : ∀ i : Fin 2,
          Real.sin (2 * Real.pi * x.ofLp i) = Real.sin (2 * Real.pi * y.ofLp i) := fun i ↦ by
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hk
        simp only [euclideanIntCastHom_apply, PiLp.sub_apply] at hi
        rw [show x.ofLp i = y.ofLp i + (k i : ℝ) by linarith, mul_add,
          show 2 * Real.pi * (k i : ℝ) = (k i : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      rw [hs 0, hs 1])

/-- Definitional characterization of `Dynamics.torusBranchFun` on quotient classes. -/
lemma torusBranchFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    torusBranchFun (euclideanTorusMk 2 x) =
      (Real.sin (2 * Real.pi * x.ofLp 0) : ℂ) +
        (Real.sin (2 * Real.pi * x.ofLp 1) : ℂ) * Complex.I := rfl

/-- Evaluation of `Dynamics.torusBranchFun` on `euclideanTorusMk 2 x`. -/
@[simp, grind =] lemma torusBranchFun_mk (x : EuclideanSpace ℝ (Fin 2)) :
    torusBranchFun (euclideanTorusMk 2 x) =
      (Real.sin (2 * Real.pi * x.ofLp 0) : ℂ) +
        (Real.sin (2 * Real.pi * x.ofLp 1) : ℂ) * Complex.I := rfl

/-- Real part of `Dynamics.torusBranchFun` on `euclideanTorusMk 2 x`. -/
@[grind =] lemma torusBranchFun_mk_re (x : EuclideanSpace ℝ (Fin 2)) :
    (torusBranchFun (euclideanTorusMk 2 x)).re = Real.sin (2 * Real.pi * x.ofLp 0) := by
  rw [torusBranchFun_mk, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Imaginary part of `Dynamics.torusBranchFun` on `euclideanTorusMk 2 x`. -/
@[grind =] lemma torusBranchFun_mk_im (x : EuclideanSpace ℝ (Fin 2)) :
    (torusBranchFun (euclideanTorusMk 2 x)).im = Real.sin (2 * Real.pi * x.ofLp 1) := by
  rw [torusBranchFun_mk, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Continuity of `Dynamics.torusBranchFun`. -/
theorem continuous_torusBranchFun : Continuous torusBranchFun := by
  refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 := PiLp.continuous_apply 2 _ 1
  change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    (Real.sin (2 * Real.pi * x.ofLp 0) : ℂ) + (Real.sin (2 * Real.pi * x.ofLp 1) : ℂ) * Complex.I
  fun_prop

/-- Uniform bound $\Vert \varphi(p) \Vert \le 2$ on `EuclideanTorus 2`. -/
theorem norm_torusBranchFun_le (p : EuclideanTorus 2) : ‖torusBranchFun p‖ ≤ 2 := by
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
  rw [torusBranchFun_mk]
  have h1 := norm_add_le (Real.sin (2 * Real.pi * x.ofLp 0) : ℂ)
    ((Real.sin (2 * Real.pi * x.ofLp 1) : ℂ) * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at h1
  linarith [Real.abs_sin_le_one (2 * Real.pi * x.ofLp 0),
    Real.abs_sin_le_one (2 * Real.pi * x.ofLp 1)]

/-- The $4$-point branch locus $P_4 \subset \mathbb{T}^2$ of half-lattice points. -/
def torusBranchLocus : Set (EuclideanTorus 2) :=
  {p | ∃ a b : Fin 2, p = euclideanTorusMk 2 (WithLp.toLp 2 ![(a : ℝ) / 2, (b : ℝ) / 2])}

/-- Definitional unfolding of `Dynamics.torusBranchLocus`. -/
lemma torusBranchLocus_def :
    torusBranchLocus =
      {p | ∃ a b : Fin 2, p = euclideanTorusMk 2 (WithLp.toLp 2 ![(a : ℝ) / 2, (b : ℝ) / 2])} :=
  rfl

/-- Membership characterization for `Dynamics.torusBranchLocus`. -/
@[simp, grind =] lemma mem_torusBranchLocus_iff {p : EuclideanTorus 2} :
    p ∈ torusBranchLocus ↔
      ∃ a b : Fin 2, p = euclideanTorusMk 2 (WithLp.toLp 2 ![(a : ℝ) / 2, (b : ℝ) / 2]) := Iff.rfl

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma sin_two_pi_eq_zero_iff {u : ℝ} :
    Real.sin (2 * Real.pi * u) = 0 ↔ ∃ m : ℤ, 2 * u = (m : ℝ) := by
  rw [Real.sin_eq_zero_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, mul_right_cancel₀ Real.pi_ne_zero (by linarith)⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by rw [show 2 * Real.pi * u = (2 * u) * Real.pi by ring, hm]⟩⟩

private lemma sin_two_pi_half_fin (a : Fin 2) :
    Real.sin (2 * Real.pi * ((a : ℝ) / 2)) = 0 := by
  rcases fin2_cases a with rfl | rfl
  · simp
  · simp only [Fin.val_one, Nat.cast_one]
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]

/-- Vanishing criterion: $\varphi(p) = 0$ if and only if $p \in P_4$. -/
theorem torusBranchFun_eq_zero_iff {p : EuclideanTorus 2} :
    torusBranchFun p = 0 ↔ p ∈ torusBranchLocus := by
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
  refine ⟨fun h0 ↦ ?_, fun ⟨a, b, hab⟩ ↦ Complex.ext
    (by rw [hab, torusBranchFun_mk_re, Complex.zero_re]; exact sin_two_pi_half_fin a)
    (by rw [hab, torusBranchFun_mk_im, Complex.zero_im]; exact sin_two_pi_half_fin b)⟩
  have hdec : ∀ u : ℝ, Real.sin (2 * Real.pi * u) = 0 →
      ∃ (c : Fin 2) (q : ℤ), u - (c : ℝ) / 2 = (q : ℝ) := fun u hu ↦ by
    obtain ⟨m, hm⟩ := sin_two_pi_eq_zero_iff.mp hu
    have h0 : 0 ≤ m % 2 := Int.emod_nonneg m (by norm_num)
    have h2 : m % 2 < 2 := Int.emod_lt_of_pos m (by norm_num)
    let c : Fin 2 := ⟨(m % 2).toNat, by omega⟩
    have hZ : m = ((c : ℕ) : ℤ) + 2 * (m / 2) := by
      have : ((c : ℕ) : ℤ) = m % 2 := Int.toNat_of_nonneg h0; omega
    have hR : (m : ℝ) = ((c : ℕ) : ℝ) + 2 * ((m / 2 : ℤ) : ℝ) := by exact_mod_cast hZ
    exact ⟨c, m / 2, by linarith⟩
  obtain ⟨a, q₀, hq₀⟩ := hdec (x.ofLp 0) (by rw [← torusBranchFun_mk_re x, h0, Complex.zero_re])
  obtain ⟨b, q₁, hq₁⟩ := hdec (x.ofLp 1) (by rw [← torusBranchFun_mk_im x, h0, Complex.zero_im])
  exact ⟨a, b, euclideanTorusMk_eq_iff.mpr ⟨![q₀, q₁],
    PiLp.ext fun i ↦ by fin_cases i <;> simp [hq₀, hq₁]⟩⟩

/-- The branch locus $P_4$ equals the $2$-torsion subgroup of `EuclideanTorus 2`. -/
theorem torusBranchLocus_eq_twoTorsion :
    torusBranchLocus = {p : EuclideanTorus 2 | p + p = 0} := by
  ext p; obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
  rw [← torusBranchFun_eq_zero_iff, Set.mem_ofPred_eq, ← map_add,
    ← map_zero (euclideanTorusMk 2), euclideanTorusMk_eq_iff, sub_zero, mem_euclideanIntLattice_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨m₀, hm₀⟩ := sin_two_pi_eq_zero_iff.mp (by rw [← torusBranchFun_mk_re x, h0]; rfl)
    obtain ⟨m₁, hm₁⟩ := sin_two_pi_eq_zero_iff.mp (by rw [← torusBranchFun_mk_im x, h0]; rfl)
    exact ⟨![m₀, m₁], PiLp.ext fun i ↦ by fin_cases i <;> simp <;> linarith⟩
  · have hc : ∀ i : Fin 2, Real.sin (2 * Real.pi * x.ofLp i) = 0 := fun i ↦
      sin_two_pi_eq_zero_iff.mpr ⟨k i, by
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hk
        simp only [euclideanIntCastHom_apply, PiLp.add_apply] at hi; linarith⟩
    exact Complex.ext (by rw [torusBranchFun_mk_re, hc 0, Complex.zero_re])
      (by rw [torusBranchFun_mk_im, hc 1, Complex.zero_im])

private lemma half_le_dist_of_mem_torusBranchLocus_ne {p q : EuclideanTorus 2}
    (hp : p ∈ torusBranchLocus) (hq : q ∈ torusBranchLocus) (hne : p ≠ q) :
    1 / 2 ≤ dist p q := by
  have hsub : p - q ∈ torusBranchLocus := by
    rw [torusBranchLocus_eq_twoTorsion] at hp hq ⊢
    have hp' : p + p = 0 := hp; have hq' : q + q = 0 := hq
    change (p - q) + (p - q) = 0
    rw [show (p - q) + (p - q) = (p + p) - (q + q) by abel, hp', hq', sub_self]
  obtain ⟨a, b, hab⟩ := hsub
  rw [dist_eq_norm, hab, euclideanTorusMk_apply, QuotientAddGroup.le_norm_iff]
  intro v hv
  obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp (by simpa [euclideanTorusMk_apply] using hv)
  have hodd : ∀ i : Fin 2, v.ofLp i - (1 / 2 : ℝ) = (k i : ℝ) → 1 / 2 ≤ ‖v‖ := fun i hi ↦ by
    have hZ : (1 : ℤ) ≤ |2 * k i + 1| := by
      rcases le_or_gt 0 (2 * k i + 1) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;>
        omega
    have hR : (1 : ℝ) ≤ |2 * v.ofLp i| := by
      rw [show (2 * v.ofLp i : ℝ) = ((2 * k i + 1 : ℤ) : ℝ) by push_cast; linarith]
      exact_mod_cast hZ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hR
    exact (by linarith : 1 / 2 ≤ |v.ofLp i|).trans
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v i))
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · exfalso; apply sub_ne_zero.mpr hne; rw [hab, ← map_zero (euclideanTorusMk 2)]
    congr 1; ext i; fin_cases i <;> simp
  · exact hodd 1 (by simpa [euclideanIntCastHom_apply, PiLp.sub_apply] using
      (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hk).symm)
  · exact hodd 0 (by simpa [euclideanIntCastHom_apply, PiLp.sub_apply] using
      (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hk).symm)
  · exact hodd 0 (by simpa [euclideanIntCastHom_apply, PiLp.sub_apply] using
      (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hk).symm)

/-- The branch locus `Dynamics.torusBranchLocus` has cardinality $4$. -/
theorem ncard_torusBranchLocus : torusBranchLocus.ncard = 4 := by
  let f : Fin 2 × Fin 2 → EuclideanTorus 2 := fun ab ↦
    euclideanTorusMk 2 (WithLp.toLp 2 ![(ab.1 : ℝ) / 2, (ab.2 : ℝ) / 2])
  have hrange : torusBranchLocus = Set.range f := by
    ext p; exact ⟨fun ⟨a, b, h⟩ ↦ ⟨(a, b), h.symm⟩, fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h.symm⟩⟩
  have hinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp h
    have hfin : ∀ {c₁ c₂ : Fin 2} {n : ℤ}, (c₁ : ℝ) / 2 - (c₂ : ℝ) / 2 = (n : ℝ) → c₁ = c₂ := by
      intro c₁ c₂ n hn
      rcases fin2_cases c₁ with rfl | rfl <;> rcases fin2_cases c₂ with rfl | rfl
      · rfl
      · norm_num at hn
        have : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : 2 * (n : ℝ) = -1)
        omega
      · norm_num at hn
        have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (n : ℝ) = 1)
        omega
      · rfl
    exact Prod.ext
      (hfin (by simpa [euclideanIntCastHom_apply, PiLp.sub_apply] using
        (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hk).symm))
      (hfin (by simpa [euclideanIntCastHom_apply, PiLp.sub_apply] using
        (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hk).symm))
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]; decide

end BranchFunction

/-! ### 2. The branched double cover surface `BranchedTorusSurface` -/

section SurfaceTopology

/-- The $2$-fold branched double cover surface
$\Sigma = \{(p, w) \in \mathbb{T}^2 \times \mathbb{C} \mid w^2 = \varphi(p)\}$. -/
abbrev BranchedTorusSurface : Type :=
  {q : EuclideanTorus 2 × ℂ // q.2 ^ 2 = torusBranchFun q.1}

/-- The $2$-to-$1$ branched covering projection $\pi : \Sigma \to \mathbb{T}^2$. -/
def branchedTorusProj (q : BranchedTorusSurface) : EuclideanTorus 2 := q.1.1

/-- Definitional unfolding of `Dynamics.branchedTorusProj`. -/
lemma branchedTorusProj_def (q : BranchedTorusSurface) : branchedTorusProj q = q.1.1 := rfl

/-- Coordinate projection formula for `Dynamics.branchedTorusProj`. -/
@[simp, grind =] lemma branchedTorusProj_apply (q : BranchedTorusSurface) :
    branchedTorusProj q = q.1.1 := rfl

/-- Continuity of `Dynamics.branchedTorusProj`. -/
theorem continuous_branchedTorusProj : Continuous branchedTorusProj :=
  continuous_fst.comp continuous_subtype_val

/-- The projection `Dynamics.branchedTorusProj` is $1$-Lipschitz. -/
theorem dist_branchedTorusProj_le (q₁ q₂ : BranchedTorusSurface) :
    dist (branchedTorusProj q₁) (branchedTorusProj q₂) ≤ dist q₁ q₂ := le_max_left _ _

/-- Surjectivity of `Dynamics.branchedTorusProj`. -/
theorem surjective_branchedTorusProj : Function.Surjective branchedTorusProj := fun p ↦ by
  by_cases h0 : torusBranchFun p = 0
  · exact ⟨⟨(p, 0), by simp [h0]⟩, rfl⟩
  · refine ⟨⟨(p, Complex.exp ((1 / 2 : ℂ) * Complex.log (torusBranchFun p))), ?_⟩, rfl⟩
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (torusBranchFun p)) =
      Complex.log (torusBranchFun p) by push_cast; ring, Complex.exp_log h0]

/-- The distinguished branch point $((0, 0), 0) \in \Sigma$ lying over $0 \in \mathbb{T}^2$. -/
def branchedOrigin : BranchedTorusSurface :=
  ⟨(0, 0), by rw [← map_zero (euclideanTorusMk 2), torusBranchFun_mk]; simp⟩

/-- Definitional unfolding of `Dynamics.branchedOrigin`. -/
lemma branchedOrigin_def : branchedOrigin.1 = (0, 0) := rfl

/-- The projection of `Dynamics.branchedOrigin` is $0 \in \mathbb{T}^2$. -/
@[grind =] lemma branchedTorusProj_branchedOrigin :
    branchedTorusProj branchedOrigin = 0 := rfl

/-- The complex fiber coordinate of `Dynamics.branchedOrigin` is $0$. -/
@[simp, grind =] lemma branchedOrigin_coord : branchedOrigin.1.2 = 0 := rfl

/-- Nonemptiness of `Dynamics.BranchedTorusSurface`. -/
instance instNonemptyBranchedTorusSurface : Nonempty BranchedTorusSurface := ⟨branchedOrigin⟩

/-- Nontriviality of `Dynamics.BranchedTorusSurface`. -/
instance instNontrivialBranchedTorusSurface : Nontrivial BranchedTorusSurface := by
  let q₁ : BranchedTorusSurface :=
    ⟨(euclideanTorusMk 2 (WithLp.toLp 2 ![1 / 4, 0]), 1), Complex.ext
      (by rw [torusBranchFun_mk_re, one_pow, Complex.one_re,
        show 2 * Real.pi * ((WithLp.toLp 2 ![(1 / 4 : ℝ), 0]).ofLp 0) = Real.pi / 2 by simp; ring,
        Real.sin_pi_div_two])
      (by rw [torusBranchFun_mk_im, one_pow, Complex.one_im]; simp)⟩
  exact ⟨⟨branchedOrigin, q₁, fun h ↦ by
    have h2 := congrArg (fun q : BranchedTorusSurface ↦ q.1.2) h; norm_num [q₁] at h2⟩⟩

/-- The sheet-swap deck involution $\iota : \Sigma \simeq_t \Sigma$, $(p, w) \mapsto (p, -w)$. -/
def branchedTorusSwap : BranchedTorusSurface ≃ₜ BranchedTorusSurface where
  toFun q := ⟨(q.1.1, -q.1.2), by simpa [neg_sq] using q.2⟩
  invFun q := ⟨(q.1.1, -q.1.2), by simpa [neg_sq] using q.2⟩
  left_inv q := Subtype.ext (Prod.ext rfl (neg_neg q.1.2))
  right_inv q := Subtype.ext (Prod.ext rfl (neg_neg q.1.2))
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg).subtype_mk fun q ↦ by simpa [neg_sq] using q.2
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg).subtype_mk fun q ↦ by simpa [neg_sq] using q.2

/-- Definitional coordinate formula for `Dynamics.branchedTorusSwap`. -/
lemma branchedTorusSwap_def (q : BranchedTorusSurface) :
    (branchedTorusSwap q).1 = (q.1.1, -q.1.2) := rfl

/-- Coordinate evaluation of `Dynamics.branchedTorusSwap`. -/
@[simp, grind =] lemma branchedTorusSwap_apply_val (q : BranchedTorusSurface) :
    (branchedTorusSwap q).1 = (q.1.1, -q.1.2) := rfl

/-- The sheet-swap involution preserves the base projection $\pi$. -/
@[simp, grind =] lemma branchedTorusProj_branchedTorusSwap (q : BranchedTorusSurface) :
    branchedTorusProj (branchedTorusSwap q) = branchedTorusProj q := rfl

/-- The sheet-swap involution is self-inverse. -/
@[simp] lemma branchedTorusSwap_symm : branchedTorusSwap.symm = branchedTorusSwap := rfl

/-- Compactness of `Dynamics.BranchedTorusSurface`. -/
instance instCompactSpaceBranchedTorusSurface : CompactSpace BranchedTorusSurface := by
  refine isCompact_iff_compactSpace.mp
    ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 2)).of_isClosed_subset
      (isClosed_eq (continuous_snd.pow 2) (continuous_torusBranchFun.comp continuous_fst))
      fun q hq ↦ ⟨Set.mem_univ _, ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hq' : q.2 ^ 2 = torusBranchFun q.1 := hq
  have hsq : ‖q.2‖ ^ 2 ≤ 2 := by rw [← norm_pow, hq']; exact norm_torusBranchFun_le q.1
  nlinarith [norm_nonneg q.2]

private lemma sin_div_sin_nonneg_of_Icc {u : ℝ} (hu : Real.sin (2 * Real.pi * u) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Real.sin (2 * Real.pi * ((1 - t) * u + t * ((⌊2 * u⌋ : ℝ) / 2))) /
      Real.sin (2 * Real.pi * u) := by
  set k : ℤ := ⌊2 * u⌋; set v : ℝ := 2 * u - (k : ℝ)
  have hv0 : 0 < v := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _))
    (fun h ↦ hu (sin_two_pi_eq_zero_iff.mpr ⟨k, by linarith⟩))
  have hv1 : v < 1 := by linarith [Int.lt_floor_add_one (2 * u)]
  rw [show 2 * Real.pi * ((1 - t) * u + t * ((k : ℝ) / 2)) =
        (1 - t) * v * Real.pi + (k : ℝ) * Real.pi by simp only [v]; ring,
      show 2 * Real.pi * u = v * Real.pi + (k : ℝ) * Real.pi by simp only [v]; ring,
      Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi,
      mul_div_mul_left _ _ (zpow_ne_zero k (by norm_num))]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hv0.le) Real.pi_pos.le)
      (mul_le_of_le_one_left Real.pi_pos.le (by nlinarith [ht.1, ht.2])))
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hv0 Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hv1)).le

private lemma ratio_mem_slitPlane_of_im_eq {z₀ z₁ : ℂ} (him : z₁.im = z₀.im) (hne : z₀.im ≠ 0) :
    z₁ / z₀ ∈ Complex.slitPlane := by
  have hz₀ : z₀ ≠ 0 := fun h ↦ hne (by simp [h])
  rw [Complex.mem_slitPlane_iff]; by_contra h; push Not at h
  have hmul : z₁ = ((z₁ / z₀).re : ℂ) * z₀ := by
    rw [← (Complex.ext rfl (by simp [h.2]) : z₁ / z₀ = ((z₁ / z₀).re : ℂ)), div_mul_cancel₀ _ hz₀]
  have him_eq : z₁.im = (z₁ / z₀).re * z₀.im := by simpa using congrArg Complex.im hmul
  linarith [mul_right_cancel₀ hne (by linarith : (z₁ / z₀).re * z₀.im = 1 * z₀.im), h.1]

private lemma ratio_mem_slitPlane_of_re_eq {z₀ z₁ : ℂ} (hre : z₁.re = z₀.re) (hne : z₀.re ≠ 0) :
    z₁ / z₀ ∈ Complex.slitPlane := by
  have hz₀ : z₀ ≠ 0 := fun h ↦ hne (by simp [h])
  rw [Complex.mem_slitPlane_iff]; by_contra h; push Not at h
  have hmul : z₁ = ((z₁ / z₀).re : ℂ) * z₀ := by
    rw [← (Complex.ext rfl (by simp [h.2]) : z₁ / z₀ = ((z₁ / z₀).re : ℂ)), div_mul_cancel₀ _ hz₀]
  have hre_eq : z₁.re = (z₁ / z₀).re * z₀.re := by simpa using congrArg Complex.re hmul
  linarith [mul_right_cancel₀ hne (by linarith : (z₁ / z₀).re * z₀.re = 1 * z₀.re), h.1]

private lemma joined_origin_of_mem_locus {q : BranchedTorusSurface}
    (hq : q.1.1 ∈ torusBranchLocus) : Joined q branchedOrigin := by
  obtain ⟨a, b, hab⟩ := hq
  let mkB : Fin 2 → Fin 2 → BranchedTorusSurface := fun c d ↦
    ⟨(euclideanTorusMk 2 (WithLp.toLp 2 ![(c : ℝ) / 2, (d : ℝ) / 2]), 0), by
      rw [sq, zero_mul, eq_comm, torusBranchFun_eq_zero_iff]; exact ⟨c, d, rfl⟩⟩
  have hq_eq : q = mkB a b := Subtype.ext (Prod.ext hab
    (sq_eq_zero_iff.mp (q.2.trans (torusBranchFun_eq_zero_iff.mpr ⟨a, b, hab⟩))))
  have hmkP : ∀ (p : unitInterval → EuclideanSpace ℝ (Fin 2)) (w : unitInterval → ℂ)
      (hsq : ∀ t, (w t) ^ 2 = torusBranchFun (euclideanTorusMk 2 (p t))),
      Continuous p → Continuous w →
      Joined (⟨(euclideanTorusMk 2 (p 0), w 0), hsq 0⟩ : BranchedTorusSurface)
        ⟨(euclideanTorusMk 2 (p 1), w 1), hsq 1⟩ := fun p w hsq hp hw ↦
    ⟨{ toFun := fun t ↦ ⟨(euclideanTorusMk 2 (p t), w t), hsq t⟩
       continuous_toFun := (((continuous_euclideanTorusMk 2).comp hp).prodMk hw).subtype_mk hsq
       source' := rfl, target' := rfl }⟩
  have h1 : Joined (mkB a 0) branchedOrigin := by
    rcases fin2_cases a with rfl | rfl
    · exact (Subtype.ext (Prod.ext (by
        dsimp only [mkB, branchedOrigin]
        rw [← map_zero (euclideanTorusMk 2)]; congr 1; ext i; fin_cases i <;> simp) rfl) :
        mkB 0 0 = branchedOrigin) ▸ Joined.refl _
    · have hj := hmkP (fun t ↦ WithLp.toLp 2 ![(t : ℝ) / 2, 0])
        (fun t ↦ (Real.sqrt (Real.sin (Real.pi * (t : ℝ))) : ℂ)) (fun t ↦ by
          have hnn : 0 ≤ Real.sin (Real.pi * (t : ℝ)) := Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
          exact Complex.ext (by rw [torusBranchFun_mk_re, ← Complex.ofReal_pow, Complex.ofReal_re,
              Real.sq_sqrt hnn]; congr 1; simp; ring)
            (by rw [torusBranchFun_mk_im, ← Complex.ofReal_pow, Complex.ofReal_im]; simp))
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Real.continuous_sin.comp
          (continuous_const.mul continuous_subtype_val))))
      refine (by
        convert hj using 1
        · exact Subtype.ext (Prod.ext (by
            dsimp only [branchedOrigin]; rw [← map_zero (euclideanTorusMk 2)]
            congr 1; ext i; fin_cases i <;> simp) (by simp))
        · exact Subtype.ext (Prod.ext (congrArg (euclideanTorusMk 2)
            (PiLp.ext fun i ↦ by fin_cases i <;> simp)) (by simp [mkB, Real.sin_pi])) :
          Joined branchedOrigin (mkB 1 0)).symm
  have h2 : Joined (mkB a b) (mkB a 0) := by
    rcases fin2_cases b with rfl | rfl
    · exact Joined.refl _
    · let cI : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
      have hcI : cI ^ 2 = Complex.I := by
        dsimp only [cI]
        rw [div_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
        ring_nf; simp [Complex.I_sq]
      have hj := hmkP (fun t ↦ WithLp.toLp 2 ![(a : ℝ) / 2, (t : ℝ) / 2])
        (fun t ↦ cI * (Real.sqrt (Real.sin (Real.pi * (t : ℝ))) : ℂ)) (fun t ↦ by
          have hnn : 0 ≤ Real.sin (Real.pi * (t : ℝ)) := Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
          rw [mul_pow, hcI, ← Complex.ofReal_pow, Real.sq_sqrt hnn, torusBranchFun_mk]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sin_two_pi_half_fin a,
            Complex.ofReal_zero, zero_add]
          rw [show 2 * Real.pi * ((t : ℝ) / 2) = Real.pi * (t : ℝ) by ring, mul_comm])
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))
        (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)))))
      refine (by
        convert hj using 1
        · exact Subtype.ext (Prod.ext (congrArg (euclideanTorusMk 2)
            (PiLp.ext fun i ↦ by fin_cases i <;> simp)) (by simp [mkB]))
        · exact Subtype.ext (Prod.ext (congrArg (euclideanTorusMk 2)
            (PiLp.ext fun i ↦ by fin_cases i <;> simp)) (by simp [mkB, Real.sin_pi])) :
          Joined (mkB a 0) (mkB a 1)).symm
  exact hq_eq ▸ h2.trans h1

private lemma joined_axis_collapse {x : EuclideanSpace ℝ (Fin 2)} {w : ℂ}
    (hw : w ^ 2 = torusBranchFun (euclideanTorusMk 2 x)) (i : Fin 2)
    (hother : Real.sin (2 * Real.pi * x.ofLp (1 - i)) = 0)
    (hself : Real.sin (2 * Real.pi * x.ofLp i) ≠ 0) :
    Joined (⟨(euclideanTorusMk 2 x, w), hw⟩ : BranchedTorusSurface) branchedOrigin := by
  set k : ℤ := ⌊2 * x.ofLp i⌋
  let pathX : unitInterval → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 fun j ↦
    if j = i then (1 - (t : ℝ)) * x.ofLp i + (t : ℝ) * ((k : ℝ) / 2) else x.ofLp j
  have hpathX_cont : Continuous pathX := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
    by_cases hji : j = i <;> simp only [hji, ↓reduceIte] <;> fun_prop)
  have hsin_end : Real.sin (2 * Real.pi * ((k : ℝ) / 2)) = 0 := by
    rw [show 2 * Real.pi * ((k : ℝ) / 2) = (k : ℝ) * Real.pi by ring]; exact Real.sin_int_mul_pi k
  have hsq : ∀ t : unitInterval, (w * (Real.sqrt (Real.sin (2 * Real.pi * (pathX t).ofLp i) /
      Real.sin (2 * Real.pi * x.ofLp i)) : ℂ)) ^ 2 =
      torusBranchFun (euclideanTorusMk 2 (pathX t)) := fun t ↦ by
    have hnn : 0 ≤ Real.sin (2 * Real.pi * (pathX t).ofLp i) /
        Real.sin (2 * Real.pi * x.ofLp i) := by
      simpa [pathX] using sin_div_sin_nonneg_of_Icc hself t.2
    rw [mul_pow, hw, ← Complex.ofReal_pow, Real.sq_sqrt hnn, Complex.ofReal_div]
    rcases fin2_cases i with rfl | rfl
    · have h0 : torusBranchFun (euclideanTorusMk 2 x) =
          (Real.sin (2 * Real.pi * x.ofLp 0) : ℂ) := by
        rw [torusBranchFun_mk, show Real.sin (2 * Real.pi * x.ofLp 1) = 0 from hother]; simp
      have ht0 : torusBranchFun (euclideanTorusMk 2 (pathX t)) =
          (Real.sin (2 * Real.pi * (pathX t).ofLp 0) : ℂ) := by
        rw [torusBranchFun_mk, show (pathX t).ofLp 1 = x.ofLp 1 by simp [pathX],
          show Real.sin (2 * Real.pi * x.ofLp 1) = 0 from hother]; simp
      rw [h0, ht0]; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hself)
    · have h1 : torusBranchFun (euclideanTorusMk 2 x) =
          (Real.sin (2 * Real.pi * x.ofLp 1) : ℂ) * Complex.I := by
        rw [torusBranchFun_mk, show Real.sin (2 * Real.pi * x.ofLp 0) = 0 from hother]; simp
      have ht1 : torusBranchFun (euclideanTorusMk 2 (pathX t)) =
          (Real.sin (2 * Real.pi * (pathX t).ofLp 1) : ℂ) * Complex.I := by
        rw [torusBranchFun_mk, show (pathX t).ofLp 0 = x.ofLp 0 by simp [pathX],
          show Real.sin (2 * Real.pi * x.ofLp 0) = 0 from hother]; simp
      rw [h1, ht1, mul_right_comm]
      exact congrArg (· * Complex.I) (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hself))
  let q₁ : BranchedTorusSurface := ⟨(euclideanTorusMk 2 (pathX 1),
    w * (Real.sqrt (Real.sin (2 * Real.pi * (pathX 1).ofLp i) /
      Real.sin (2 * Real.pi * x.ofLp i)) : ℂ)), hsq 1⟩
  let γ : Path (⟨(euclideanTorusMk 2 x, w), hw⟩ : BranchedTorusSurface) q₁ :=
    { toFun := fun t ↦ ⟨(euclideanTorusMk 2 (pathX t),
        w * (Real.sqrt (Real.sin (2 * Real.pi * (pathX t).ofLp i) /
          Real.sin (2 * Real.pi * x.ofLp i)) : ℂ)), hsq t⟩
      continuous_toFun := (((continuous_euclideanTorusMk 2).comp hpathX_cont).prodMk
        (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          ((Real.continuous_sin.comp (continuous_const.mul
            ((PiLp.continuous_apply 2 _ i).comp hpathX_cont))).div_const _))))).subtype_mk hsq
      source' := Subtype.ext (Prod.ext (congrArg (euclideanTorusMk 2)
        (PiLp.ext fun j ↦ by by_cases hji : j = i <;> simp [pathX, hji]))
        (by simp [pathX, div_self hself]))
      target' := rfl }
  have hq1_w0 : q₁.1.2 = 0 := by
    have h1 : (pathX 1).ofLp i = (k : ℝ) / 2 := by simp [pathX]
    change w * (Real.sqrt (Real.sin (2 * Real.pi * (pathX 1).ofLp i) /
      Real.sin (2 * Real.pi * x.ofLp i)) : ℂ) = 0
    rw [h1, hsin_end, zero_div, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
  exact Joined.trans ⟨γ⟩ (joined_origin_of_mem_locus
    (torusBranchFun_eq_zero_iff.mp (by rw [← q₁.2, hq1_w0, zero_pow (by norm_num)])))

/-- Path-connectedness of `Dynamics.BranchedTorusSurface`. -/
instance instPathConnectedSpaceBranchedTorusSurface : PathConnectedSpace BranchedTorusSurface := by
  have hjoin : ∀ q : BranchedTorusSurface, Joined q branchedOrigin := fun ⟨⟨p, w⟩, hw⟩ ↦ by
    obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
    by_cases hy : Real.sin (2 * Real.pi * x.ofLp 1) = 0
    · by_cases hx : Real.sin (2 * Real.pi * x.ofLp 0) = 0
      · exact joined_origin_of_mem_locus (torusBranchFun_eq_zero_iff.mp
          (Complex.ext (by rw [torusBranchFun_mk_re, hx, Complex.zero_re])
            (by rw [torusBranchFun_mk_im, hy, Complex.zero_im])))
      · exact joined_axis_collapse hw 0 (by simpa using hy) hx
    · let pathX : unitInterval → EuclideanSpace ℝ (Fin 2) := fun t ↦
        WithLp.toLp 2 ![(1 - (t : ℝ)) * x.ofLp 0, x.ofLp 1]
      have hpathX_cont : Continuous pathX :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by fin_cases j <;> fun_prop)
      have hslit : ∀ t : unitInterval, torusBranchFun (euclideanTorusMk 2 (pathX t)) /
          torusBranchFun (euclideanTorusMk 2 x) ∈ Complex.slitPlane := fun t ↦
        ratio_mem_slitPlane_of_im_eq (by rw [torusBranchFun_mk_im, torusBranchFun_mk_im]; rfl)
          (by rw [torusBranchFun_mk_im]; exact hy)
      have hne0 : torusBranchFun (euclideanTorusMk 2 x) ≠ 0 :=
        fun h0 ↦ hy (by rw [← torusBranchFun_mk_im x, h0, Complex.zero_im])
      let liftW : unitInterval → ℂ := fun t ↦
        w * Complex.exp ((1 / 2 : ℂ) * Complex.log (torusBranchFun (euclideanTorusMk 2 (pathX t)) /
          torusBranchFun (euclideanTorusMk 2 x)))
      have hsq : ∀ t : unitInterval, (liftW t) ^ 2 =
          torusBranchFun (euclideanTorusMk 2 (pathX t)) := fun t ↦ by
        dsimp only [liftW]
        rw [mul_pow, ← Complex.exp_nat_mul, hw,
          show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log _) = Complex.log _ by push_cast; ring,
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit t)), mul_div_cancel₀ _ hne0]
      let hdiv_cont : Continuous fun t : unitInterval ↦
          torusBranchFun (euclideanTorusMk 2 (pathX t)) / torusBranchFun (euclideanTorusMk 2 x) :=
        (continuous_torusBranchFun.comp
          ((continuous_euclideanTorusMk 2).comp hpathX_cont)).div_const _
      let γ : Path (⟨(euclideanTorusMk 2 x, w), hw⟩ : BranchedTorusSurface)
          ⟨(euclideanTorusMk 2 (pathX 1), liftW 1), hsq 1⟩ :=
        { toFun := fun t ↦ ⟨(euclideanTorusMk 2 (pathX t), liftW t), hsq t⟩
          continuous_toFun := (((continuous_euclideanTorusMk 2).comp hpathX_cont).prodMk
            (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (continuous_iff_continuousAt.mpr fun t ↦
                ContinuousAt.comp (g := Complex.log) (continuousAt_clog (hslit t))
                  hdiv_cont.continuousAt))))).subtype_mk hsq
          source' := Subtype.ext (Prod.ext (congrArg (euclideanTorusMk 2)
            (PiLp.ext fun j ↦ by fin_cases j <;> simp [pathX])) (by
              have hx0 : pathX 0 = x := PiLp.ext fun j ↦ by fin_cases j <;> simp [pathX]
              dsimp only [liftW]
              rw [hx0, div_self hne0, Complex.log_one, mul_zero, Complex.exp_zero, mul_one]))
          target' := rfl }
      exact Joined.trans ⟨γ⟩
        (joined_axis_collapse (hsq 1) 1 (by simp [pathX]) (by simpa [pathX] using hy))
  exact ⟨⟨branchedOrigin⟩, fun x y ↦ (hjoin x).trans (hjoin y).symm⟩

/-- Connectedness of `Dynamics.BranchedTorusSurface`. -/
instance instConnectedSpaceBranchedTorusSurface : ConnectedSpace BranchedTorusSurface :=
  inferInstance

/-- Local coordinate chart of `Dynamics.BranchedTorusSurface` at a regular point `q₀`. -/
noncomputable def branchedRegularChart (q₀ : BranchedTorusSurface) (hw₀ : q₀.1.2 ≠ 0) :
    OpenPartialHomeomorph BranchedTorusSurface (EuclideanSpace ℝ (Fin 2)) :=
  let e := quarterBallOpenPartialHomeomorph 2 (Quotient.out q₀.1.1)
  let s : EuclideanTorus 2 → ℂ := fun p ↦
    q₀.1.2 * Complex.exp ((1 / 2 : ℂ) * Complex.log (torusBranchFun p / torusBranchFun q₀.1.1))
  let V : Set (EuclideanTorus 2) :=
    e.target ∩ {p | torusBranchFun p / torusBranchFun q₀.1.1 ∈ Complex.slitPlane}
  let tgt : Set (EuclideanSpace ℝ (Fin 2)) :=
    e.source ∩
      {v | torusBranchFun (euclideanTorusMk 2 v) / torusBranchFun q₀.1.1 ∈ Complex.slitPlane}
  let _ : DecidablePred (· ∈ tgt) := Classical.decPred _
  have hV_open : IsOpen V :=
    e.open_target.inter (Complex.isOpen_slitPlane.preimage (continuous_torusBranchFun.div_const _))
  have hs_cont : ContinuousOn s V := fun p hp ↦ by
    have hd : ContinuousAt (fun r : EuclideanTorus 2 ↦
        torusBranchFun r / torusBranchFun q₀.1.1) p :=
      (continuous_torusBranchFun.div_const _).continuousAt
    exact (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul ((continuousAt_clog hp.2).comp
        (f := fun r : EuclideanTorus 2 ↦ torusBranchFun r / torusBranchFun q₀.1.1)
        hd)))).continuousWithinAt
  have hs_sq : ∀ p ∈ V, (s p) ^ 2 = torusBranchFun p := fun p hp ↦ by
    dsimp only [s]
    rw [mul_pow, ← Complex.exp_nat_mul, q₀.2,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log _) = Complex.log _ by push_cast; ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hp.2),
      mul_div_cancel₀ _ (by rw [← q₀.2]; exact pow_ne_zero 2 hw₀)]
  have hs_ne : ∀ p ∈ V, s p ≠ 0 := fun p hp h0 ↦
    Complex.slitPlane_ne_zero hp.2 (by rw [← hs_sq p hp, h0, zero_pow (by norm_num), zero_div])
  { toFun := fun q ↦ e.symm q.1.1
    invFun := fun v ↦
      if h : v ∈ tgt then
        ⟨(euclideanTorusMk 2 v, s (euclideanTorusMk 2 v)), hs_sq _ ⟨e.map_source h.1, h.2⟩⟩
      else q₀
    source := {q | q.1.1 ∈ V ∧ dist q.1.2 (s q.1.1) < ‖s q.1.1‖}
    target := tgt
    map_source' := fun q hq ↦ ⟨e.map_target hq.1.1, by
      change torusBranchFun (euclideanTorusMk 2 (e.symm q.1.1)) / torusBranchFun q₀.1.1 ∈
        Complex.slitPlane
      rw [show euclideanTorusMk 2 (e.symm q.1.1) = q.1.1 from e.right_inv hq.1.1]; exact hq.1.2⟩
    map_target' := fun v hv ↦ by
      rw [dite_eq_left hv]
      have hV' : euclideanTorusMk 2 v ∈ V := ⟨e.map_source hv.1, hv.2⟩
      exact ⟨hV', by rw [dist_self]; exact norm_pos_iff.mpr (hs_ne _ hV')⟩
    left_inv' := fun q hq ↦ by
      have he : euclideanTorusMk 2 (e.symm q.1.1) = q.1.1 := e.right_inv hq.1.1
      have hv : e.symm q.1.1 ∈ tgt := ⟨e.map_target hq.1.1, by
        change torusBranchFun (euclideanTorusMk 2 (e.symm q.1.1)) / torusBranchFun q₀.1.1 ∈
          Complex.slitPlane
        rw [he]; exact hq.1.2⟩
      rw [dite_eq_left hv]; refine Subtype.ext (Prod.ext he ?_)
      change s (euclideanTorusMk 2 (e.symm q.1.1)) = q.1.2; rw [he]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (q.2.trans (hs_sq q.1.1 hq.1).symm) with hp | hn
      · exact hp.symm
      · exfalso
        have hd : dist q.1.2 (s q.1.1) = 2 * ‖s q.1.1‖ := by
          rw [hn, dist_eq_norm, show -s q.1.1 - s q.1.1 = (-2 : ℂ) * s q.1.1 by ring, norm_mul]
          norm_num
        linarith [hq.2, norm_pos_iff.mpr (hs_ne q.1.1 hq.1)]
    right_inv' := fun v hv ↦ by rw [dite_eq_left hv]; exact e.left_inv hv.1
    open_source := isOpen_iff_mem_nhds.mpr fun q ⟨hqV, hqd⟩ ↦ by
      have hs_at : ContinuousAt (fun r : BranchedTorusSurface ↦ s r.1.1) q :=
        ContinuousAt.comp (g := s) (hs_cont.continuousAt (hV_open.mem_nhds hqV))
          continuous_branchedTorusProj.continuousAt
      have hsub_at :
          ContinuousAt (fun r : BranchedTorusSurface ↦ ‖s r.1.1‖ - dist r.1.2 (s r.1.1)) q :=
        hs_at.norm.sub ((continuous_snd.comp continuous_subtype_val).continuousAt.dist hs_at)
      filter_upwards [(hV_open.preimage continuous_branchedTorusProj).mem_nhds hqV,
        hsub_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.mpr hqd))] with r hr1 hr2
      exact ⟨hr1, sub_pos.mp hr2⟩
    open_target := e.open_source.inter (Complex.isOpen_slitPlane.preimage
      ((continuous_torusBranchFun.comp (continuous_euclideanTorusMk 2)).div_const _))
    continuousOn_toFun :=
      e.continuousOn_symm.comp continuous_branchedTorusProj.continuousOn fun _ hq ↦ hq.1.1
    continuousOn_invFun := by
      have hcont : ContinuousOn
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ (euclideanTorusMk 2 v, s (euclideanTorusMk 2 v)))
          tgt := (continuous_euclideanTorusMk 2).continuousOn.prodMk
        (hs_cont.comp (continuous_euclideanTorusMk 2).continuousOn fun _ hv ↦
          ⟨e.map_source hv.1, hv.2⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk ?_ _
      convert continuousOn_iff_continuous_domRestrict.mp hcont using 1
      funext v; exact congrArg Subtype.val (dite_eq_left v.2) }

/-- Definitional unfolding of `Dynamics.branchedRegularChart`. -/
lemma branchedRegularChart_def (q₀ : BranchedTorusSurface) (hw₀ : q₀.1.2 ≠ 0) :
    (branchedRegularChart q₀ hw₀ : BranchedTorusSurface → EuclideanSpace ℝ (Fin 2)) =
      fun q ↦ (quarterBallOpenPartialHomeomorph 2 (Quotient.out q₀.1.1)).symm q.1.1 := rfl

/-- Evaluation of `Dynamics.branchedRegularChart`. -/
@[simp, grind =] lemma branchedRegularChart_apply (q₀ : BranchedTorusSurface) (hw₀ : q₀.1.2 ≠ 0)
    (q : BranchedTorusSurface) :
    branchedRegularChart q₀ hw₀ q =
      (quarterBallOpenPartialHomeomorph 2 (Quotient.out q₀.1.1)).symm q.1.1 := rfl

/-- Explicit branched coordinate chart at $(\pi_2(a/2, b/2), 0)$ mapping
$(p, w) \mapsto (\mathrm{Re}(w), \mathrm{Im}(w))$ onto the open ball of radius $1/2$. -/
noncomputable def branchedPointChart (a b : Fin 2) :
    OpenPartialHomeomorph BranchedTorusSurface (EuclideanSpace ℝ (Fin 2)) :=
  let sgn : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else -1
  let toW : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (v.ofLp 0 : ℂ) + (v.ofLp 1 : ℂ) * Complex.I
  let box : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | |v.ofLp 0 - (a : ℝ) / 2| < 1 / 4 ∧ |v.ofLp 1 - (b : ℝ) / 2| < 1 / 4}
  let tgt : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  let _ : DecidablePred (· ∈ tgt) := Classical.decPred _
  let liftPt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    WithLp.toLp 2
      ![(a : ℝ) / 2 + Real.arcsin (sgn a * (toW v ^ 2).re) / (2 * Real.pi),
        (b : ℝ) / 2 + Real.arcsin (sgn b * (toW v ^ 2).im) / (2 * Real.pi)]
  have hsgn_sq : ∀ c : Fin 2, sgn c * sgn c = 1 := fun c ↦ by
    rcases fin2_cases c with rfl | rfl <;> simp [sgn]
  have hsgn_abs : ∀ c : Fin 2, |sgn c| = 1 := fun c ↦ by
    rcases fin2_cases c with rfl | rfl <;> simp [sgn]
  have hsin_ha : ∀ (c : Fin 2) (u : ℝ),
      Real.sin (2 * Real.pi * ((c : ℝ) / 2 + u)) = sgn c * Real.sin (2 * Real.pi * u) := by
    intro c u; rcases fin2_cases c with rfl | rfl
    · simp [sgn]
    · simp only [sgn, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Fin.val_one, Nat.cast_one,
        neg_one_mul]
      rw [show 2 * Real.pi * (1 / 2 + u) = 2 * Real.pi * u + Real.pi by ring, Real.sin_add_pi]
  have htoW_re : ∀ v : EuclideanSpace ℝ (Fin 2), (toW v).re = v.ofLp 0 := fun v ↦ by
    dsimp only [toW]; rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have htoW_im : ∀ v : EuclideanSpace ℝ (Fin 2), (toW v).im = v.ofLp 1 := fun v ↦ by
    dsimp only [toW]; rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have htoW_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖toW v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖toW v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply,
        htoW_re, htoW_im]; simp [sq]
    nlinarith [norm_nonneg (toW v), norm_nonneg v]
  have hw_lt : ∀ {v}, v ∈ tgt →
      |sgn a * (toW v ^ 2).re| < 1 ∧ |sgn b * (toW v ^ 2).im| < 1 := fun {v} hv ↦ by
    have hn : ‖toW v‖ < 1 / 2 := by
      rw [htoW_norm]; simpa [tgt, Metric.mem_ball, dist_zero_right] using hv
    have hsq : ‖toW v ^ 2‖ < 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg (toW v)]
    exact ⟨by rw [abs_mul, hsgn_abs, one_mul]
              exact (Complex.abs_re_le_norm _).trans_lt (by linarith),
      by rw [abs_mul, hsgn_abs, one_mul]
         exact (Complex.abs_im_le_norm _).trans_lt (by linarith)⟩
  have hsq_ok : ∀ {v}, v ∈ tgt → toW v ^ 2 = torusBranchFun (euclideanTorusMk 2 (liftPt v)) :=
    fun {v} hv ↦ by
      obtain ⟨hre, him⟩ := hw_lt hv
      have h0 : (liftPt v).ofLp 0 =
          (a : ℝ) / 2 + Real.arcsin (sgn a * (toW v ^ 2).re) / (2 * Real.pi) := rfl
      have h1 : (liftPt v).ofLp 1 =
          (b : ℝ) / 2 + Real.arcsin (sgn b * (toW v ^ 2).im) / (2 * Real.pi) := rfl
      refine Complex.ext ?_ ?_
      · rw [torusBranchFun_mk_re, h0, hsin_ha,
          show 2 * Real.pi * (Real.arcsin (sgn a * (toW v ^ 2).re) / (2 * Real.pi)) =
            Real.arcsin (sgn a * (toW v ^ 2).re) by field_simp [Real.pi_ne_zero],
          Real.sin_arcsin (neg_le_of_abs_le hre.le) (le_of_abs_le hre.le),
          ← mul_assoc, hsgn_sq, one_mul]
      · rw [torusBranchFun_mk_im, h1, hsin_ha,
          show 2 * Real.pi * (Real.arcsin (sgn b * (toW v ^ 2).im) / (2 * Real.pi)) =
            Real.arcsin (sgn b * (toW v ^ 2).im) by field_simp [Real.pi_ne_zero],
          Real.sin_arcsin (neg_le_of_abs_le him.le) (le_of_abs_le him.le),
          ← mul_assoc, hsgn_sq, one_mul]
  have htoW_cont : Continuous toW := by
    have hc0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1 := PiLp.continuous_apply 2 _ 1
    fun_prop
  have hlift_cont : Continuous liftPt := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const.add ((Real.continuous_arcsin.comp
        (continuous_const.mul (Complex.continuous_re.comp (htoW_cont.pow 2)))).div_const _)
    · exact continuous_const.add ((Real.continuous_arcsin.comp
        (continuous_const.mul (Complex.continuous_im.comp (htoW_cont.pow 2)))).div_const _))
  { toFun := fun q ↦ WithLp.toLp 2 ![q.1.2.re, q.1.2.im]
    invFun := fun v ↦ if h : v ∈ tgt then ⟨(euclideanTorusMk 2 (liftPt v), toW v), hsq_ok h⟩
      else branchedOrigin
    source := {q | q.1.1 ∈ euclideanTorusMk 2 '' box ∧ ‖q.1.2‖ < 1 / 2}
    target := tgt
    map_source' := fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right, ← htoW_norm]
      have : toW (WithLp.toLp 2 ![q.1.2.re, q.1.2.im]) = q.1.2 := Complex.re_add_im q.1.2
      rw [this]; exact hq.2
    map_target' := fun v hv ↦ by
      rw [dite_eq_left hv]; obtain ⟨hre, him⟩ := hw_lt hv
      have hpi : 0 < 2 * Real.pi := by positivity
      have harc : ∀ y : ℝ, |y| < 1 → |Real.arcsin y / (2 * Real.pi)| < 1 / 4 := fun y hy ↦ by
        rw [abs_lt]
        exact ⟨(lt_div_iff₀ hpi).mpr
            (by linarith [Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hy).1]),
          (div_lt_iff₀ hpi).mpr
            (by linarith [Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hy).2])⟩
      refine ⟨⟨liftPt v, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · change |(a : ℝ) / 2 + Real.arcsin (sgn a * (toW v ^ 2).re) / (2 * Real.pi) - (a : ℝ) / 2| <
            1 / 4
        rw [add_sub_cancel_left]; exact harc _ hre
      · change |(b : ℝ) / 2 + Real.arcsin (sgn b * (toW v ^ 2).im) / (2 * Real.pi) - (b : ℝ) / 2| <
            1 / 4
        rw [add_sub_cancel_left]; exact harc _ him
      · rw [htoW_norm]; simpa [tgt, Metric.mem_ball, dist_zero_right] using hv
    left_inv' := fun q hq ↦ by
      have hw_eq : toW (WithLp.toLp 2 ![q.1.2.re, q.1.2.im]) = q.1.2 := Complex.re_add_im q.1.2
      have hv : WithLp.toLp 2 ![q.1.2.re, q.1.2.im] ∈ tgt := by
        rw [Metric.mem_ball, dist_zero_right, ← htoW_norm, hw_eq]; exact hq.2
      rw [dite_eq_left hv]; obtain ⟨x, ⟨hx0, hx1⟩, hxeq⟩ := hq.1
      refine Subtype.ext (Prod.ext ?_ hw_eq)
      change euclideanTorusMk 2 (liftPt _) = q.1.1; rw [← hxeq]; congr 1
      apply PiLp.ext; intro i; fin_cases i
      · change (a : ℝ) / 2 + Real.arcsin (sgn a * (toW _ ^ 2).re) / (2 * Real.pi) = x.ofLp 0
        rw [hw_eq, q.2, ← hxeq, torusBranchFun_mk_re, ← add_sub_cancel ((a : ℝ) / 2) (x.ofLp 0),
          hsin_ha, ← mul_assoc, hsgn_sq, one_mul, Real.arcsin_sin
            (by nlinarith [(abs_lt.mp hx0).1, Real.pi_pos])
            (by nlinarith [(abs_lt.mp hx0).2, Real.pi_pos])]
        field_simp [Real.pi_ne_zero]
      · change (b : ℝ) / 2 + Real.arcsin (sgn b * (toW _ ^ 2).im) / (2 * Real.pi) = x.ofLp 1
        rw [hw_eq, q.2, ← hxeq, torusBranchFun_mk_im, ← add_sub_cancel ((b : ℝ) / 2) (x.ofLp 1),
          hsin_ha, ← mul_assoc, hsgn_sq, one_mul, Real.arcsin_sin
            (by nlinarith [(abs_lt.mp hx1).1, Real.pi_pos])
            (by nlinarith [(abs_lt.mp hx1).2, Real.pi_pos])]
        field_simp [Real.pi_ne_zero]
    right_inv' := fun v hv ↦ by
      rw [dite_eq_left hv]; apply PiLp.ext; intro i; fin_cases i
      · change (toW v).re = v.ofLp 0; exact htoW_re v
      · change (toW v).im = v.ofLp 1; exact htoW_im v
    open_source := by
      have hbox : IsOpen box :=
        (isOpen_lt ((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((PiLp.continuous_apply 2 _ 1).sub continuous_const).abs continuous_const)
      exact ((QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ hbox).preimage
        continuous_branchedTorusProj).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const)
    open_target := Metric.isOpen_ball
    continuousOn_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)
      · exact Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val))).continuousOn
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk ?_ _
      convert ((continuous_euclideanTorusMk 2).comp
        (hlift_cont.comp continuous_subtype_val)).prodMk
        (htoW_cont.comp continuous_subtype_val) using 1
      funext v; exact congrArg Subtype.val (dite_eq_left v.2) }

/-- Definitional unfolding of `Dynamics.branchedPointChart`. -/
lemma branchedPointChart_def (a b : Fin 2) :
    (branchedPointChart a b : BranchedTorusSurface → EuclideanSpace ℝ (Fin 2)) =
      fun q ↦ WithLp.toLp 2 ![q.1.2.re, q.1.2.im] := rfl

/-- Evaluation of `Dynamics.branchedPointChart`. -/
@[simp, grind =] lemma branchedPointChart_apply (a b : Fin 2) (q : BranchedTorusSurface) :
    branchedPointChart a b q = WithLp.toLp 2 ![q.1.2.re, q.1.2.im] := rfl

/-- Every regular point belongs to the source of its own `Dynamics.branchedRegularChart`. -/
theorem mem_branchedRegularChart_source (q : BranchedTorusSurface) (hw : q.1.2 ≠ 0) :
    q ∈ (branchedRegularChart q hw).source := by
  have hq_eq : euclideanTorusMk 2 (Quotient.out q.1.1) = q.1.1 := Quotient.out_eq q.1.1
  have hdiv : torusBranchFun q.1.1 / torusBranchFun q.1.1 = 1 :=
    div_self (by rw [← q.2]; exact pow_ne_zero 2 hw)
  have hmem_tgt : q.1.1 ∈ (quarterBallOpenPartialHomeomorph 2 (Quotient.out q.1.1)).target := by
    change q.1.1 ∈ Metric.ball (euclideanTorusMk 2 (Quotient.out q.1.1)) (1 / 4)
    rw [hq_eq]; exact Metric.mem_ball_self (by norm_num)
  have hslit : torusBranchFun q.1.1 / torusBranchFun q.1.1 ∈ Complex.slitPlane := by
    rw [hdiv]; exact Complex.one_mem_slitPlane
  refine ⟨⟨hmem_tgt, hslit⟩, ?_⟩
  simp only [hdiv, Complex.log_one, mul_zero, Complex.exp_zero, mul_one, dist_self]
  exact norm_pos_iff.mpr hw

/-- Topological $2$-manifold structure without boundary on `Dynamics.BranchedTorusSurface`. -/
noncomputable instance instChartedSpaceBranchedTorusSurface :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) BranchedTorusSurface where
  atlas :=
    {e | (∃ (q₀ : BranchedTorusSurface) (hw₀ : q₀.1.2 ≠ 0), e = branchedRegularChart q₀ hw₀) ∨
      ∃ a b : Fin 2, e = branchedPointChart a b}
  chartAt q :=
    if hw : q.1.2 ≠ 0 then branchedRegularChart q hw
    else
      let hloc : ∃ a b : Fin 2,
          q.1.1 = euclideanTorusMk 2 (WithLp.toLp 2 ![(a : ℝ) / 2, (b : ℝ) / 2]) :=
        torusBranchFun_eq_zero_iff.mp (by rw [← q.2, not_not.mp hw, zero_pow (by norm_num)])
      branchedPointChart (Classical.choose hloc) (Classical.choose (Classical.choose_spec hloc))
  mem_chart_source q := by
    by_cases hw : q.1.2 ≠ 0
    · rw [dite_eq_left hw]; exact mem_branchedRegularChart_source q hw
    · rw [dite_eq_right hw]
      have hloc : ∃ a b : Fin 2,
          q.1.1 = euclideanTorusMk 2 (WithLp.toLp 2 ![(a : ℝ) / 2, (b : ℝ) / 2]) :=
        torusBranchFun_eq_zero_iff.mp (by rw [← q.2, not_not.mp hw, zero_pow (by norm_num)])
      have hab := Classical.choose_spec (Classical.choose_spec hloc)
      refine ⟨⟨WithLp.toLp 2
        ![((Classical.choose hloc : Fin 2) : ℝ) / 2,
          ((Classical.choose (Classical.choose_spec hloc) : Fin 2) : ℝ) / 2],
        ⟨by simp, by simp⟩, hab.symm⟩, ?_⟩
      rw [not_not.mp hw, norm_zero]; norm_num
  chart_mem_atlas q := by
    by_cases hw : q.1.2 ≠ 0
    · rw [dite_eq_left hw]; exact Or.inl ⟨q, hw, rfl⟩
    · rw [dite_eq_right hw]; exact Or.inr ⟨_, _, rfl⟩

end SurfaceTopology

/-! ### 3. Hyperbolic shear factorization and lifted pseudo-Anosov homeomorphism -/

section LiftedShearMap

/-- Horizontal shear matrix $S_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$. -/
def branchedShearMat₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]

/-- Definitional unfolding of `Dynamics.branchedShearMat₁`. -/
lemma branchedShearMat₁_def : branchedShearMat₁ = !![1, 2; 0, 1] := rfl

/-- Entrywise evaluation of `Dynamics.branchedShearMat₁`. -/
@[simp, grind =] lemma branchedShearMat₁_apply (i j : Fin 2) :
    branchedShearMat₁ i j = (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j := rfl

/-- Vertical shear matrix $S_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$. -/
def branchedShearMat₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 2, 1]

/-- Definitional unfolding of `Dynamics.branchedShearMat₂`. -/
lemma branchedShearMat₂_def : branchedShearMat₂ = !![1, 0; 2, 1] := rfl

/-- Entrywise evaluation of `Dynamics.branchedShearMat₂`. -/
@[simp, grind =] lemma branchedShearMat₂_apply (i j : Fin 2) :
    branchedShearMat₂ i j = (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j := rfl

/-- Hyperbolic base matrix $B = S_1 S_2 = \begin{pmatrix} 5 & 2 \\ 2 & 1 \end{pmatrix}$. -/
def branchedBaseMat : Matrix (Fin 2) (Fin 2) ℤ := !![5, 2; 2, 1]

/-- Definitional unfolding of `Dynamics.branchedBaseMat`. -/
lemma branchedBaseMat_def : branchedBaseMat = !![5, 2; 2, 1] := rfl

/-- Entrywise evaluation of `Dynamics.branchedBaseMat`. -/
@[simp, grind =] lemma branchedBaseMat_apply (i j : Fin 2) :
    branchedBaseMat i j = (!![5, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j := rfl

/-- Factorization $S_1 S_2 = B$. -/
theorem branchedShearMat₁_mul_branchedShearMat₂ :
    branchedShearMat₁ * branchedShearMat₂ = branchedBaseMat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Unimodularity $|\det S_1| = 1$. -/
theorem abs_det_branchedShearMat₁ : |branchedShearMat₁.det| = 1 := by
  rw [Matrix.det_fin_two]; decide

/-- Unimodularity $|\det S_2| = 1$. -/
theorem abs_det_branchedShearMat₂ : |branchedShearMat₂.det| = 1 := by
  rw [Matrix.det_fin_two]; decide

/-- Unimodularity $|\det B| = 1$. -/
theorem abs_det_branchedBaseMat : |branchedBaseMat.det| = 1 := by
  rw [Matrix.det_fin_two]; decide

/-- Stable eigenvector $v_s = (1 - \sqrt{2}, 1) \in E_2$ of `Dynamics.branchedBaseMat`. -/
noncomputable def branchedStableVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - Real.sqrt 2, 1]

/-- Definitional unfolding of `Dynamics.branchedStableVec`. -/
lemma branchedStableVec_def : branchedStableVec = WithLp.toLp 2 ![1 - Real.sqrt 2, 1] := rfl

/-- First coordinate of `Dynamics.branchedStableVec`. -/
@[simp, grind =] lemma branchedStableVec_zero : branchedStableVec.ofLp 0 = 1 - Real.sqrt 2 := rfl

/-- Second coordinate of `Dynamics.branchedStableVec`. -/
@[simp, grind =] lemma branchedStableVec_one : branchedStableVec.ofLp 1 = 1 := rfl

/-- Unstable eigenvector $v_u = (1 + \sqrt{2}, 1) \in E_2$ of `Dynamics.branchedBaseMat`. -/
noncomputable def branchedUnstableVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + Real.sqrt 2, 1]

/-- Definitional unfolding of `Dynamics.branchedUnstableVec`. -/
lemma branchedUnstableVec_def : branchedUnstableVec = WithLp.toLp 2 ![1 + Real.sqrt 2, 1] := rfl

/-- First coordinate of `Dynamics.branchedUnstableVec`. -/
@[simp, grind =] lemma branchedUnstableVec_zero :
    branchedUnstableVec.ofLp 0 = 1 + Real.sqrt 2 := rfl

/-- Second coordinate of `Dynamics.branchedUnstableVec`. -/
@[simp, grind =] lemma branchedUnstableVec_one : branchedUnstableVec.ofLp 1 = 1 := rfl

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 :=
  ⟨Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    (by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] :
      Real.sqrt (9 / 4) = 3 / 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- `Dynamics.branchedStableVec` is nonzero. -/
theorem branchedStableVec_ne_zero : branchedStableVec ≠ 0 :=
  fun h ↦ by have h1 := congrArg (fun v ↦ v.ofLp 1) h; norm_num at h1

/-- `Dynamics.branchedUnstableVec` is nonzero. -/
theorem branchedUnstableVec_ne_zero : branchedUnstableVec ≠ 0 :=
  fun h ↦ by have h1 := congrArg (fun v ↦ v.ofLp 1) h; norm_num at h1

/-- The stable and unstable eigenvectors of `Dynamics.branchedBaseMat` are orthogonal. -/
theorem inner_branchedStableVec_branchedUnstableVec :
    inner ℝ branchedStableVec branchedUnstableVec = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [star_trivial, branchedStableVec_zero, branchedStableVec_one,
    branchedUnstableVec_zero, branchedUnstableVec_one]; nlinarith

/-- Eigenvalue identity for `Dynamics.branchedBaseMat` on `Dynamics.branchedStableVec`. -/
theorem euclideanMatrixCLM_branchedBaseMat_stableVec :
    euclideanMatrixCLM branchedBaseMat branchedStableVec =
      (3 - 2 * Real.sqrt 2) • branchedStableVec := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;>
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

/-- Eigenvalue identity for `Dynamics.branchedBaseMat` on `Dynamics.branchedUnstableVec`. -/
theorem euclideanMatrixCLM_branchedBaseMat_unstableVec :
    euclideanMatrixCLM branchedBaseMat branchedUnstableVec =
      (3 + 2 * Real.sqrt 2) • branchedUnstableVec := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;>
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

/-- Eigenvalue identity for `unimodularInvMatrix Dynamics.branchedBaseMat` on
`Dynamics.branchedUnstableVec`. -/
theorem euclideanMatrixCLM_inv_branchedBaseMat_unstableVec :
    euclideanMatrixCLM (unimodularInvMatrix branchedBaseMat) branchedUnstableVec =
      (3 - 2 * Real.sqrt 2) • branchedUnstableVec := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdet : branchedBaseMat.det = 1 := by rw [Matrix.det_fin_two]; decide
  ext i; fin_cases i <;>
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      unimodularInvMatrix_def, hdet, Matrix.adjugate_fin_two] <;> nlinarith

private lemma map_pow_eigenvector (B : Matrix (Fin 2) (Fin 2) ℤ)
    {u : EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hu : euclideanMatrixCLM B u = lam • u) (k : ℕ) :
    euclideanMatrixCLM (B ^ k) u = lam ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply, ih, map_smul, hu,
      smul_smul, pow_succ]

/-- The matrix $B = \begin{pmatrix} 5 & 2 \\ 2 & 1 \end{pmatrix}$ is Euclidean hyperbolic. -/
theorem isEuclideanHyperbolicMatrix_branchedBaseMat :
    IsEuclideanHyperbolicMatrix branchedBaseMat := by
  obtain ⟨h1, h32⟩ := sqrt_two_bounds
  set lam : ℝ := 3 - 2 * Real.sqrt 2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith
  have hdisj : Disjoint (ℝ ∙ branchedStableVec) (ℝ ∙ branchedUnstableVec) := by
    rw [Submodule.disjoint_def]; intro x hxs hxu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxs
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxu
    have hi : inner ℝ (a • branchedStableVec) (b • branchedUnstableVec) = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_branchedStableVec_branchedUnstableVec,
        mul_zero, mul_zero]
    rw [hb] at hi; exact inner_self_eq_zero.mp hi
  have hcompl : IsCompl (ℝ ∙ branchedStableVec) (ℝ ∙ branchedUnstableVec) := by
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (ℝ ∙ branchedStableVec) (ℝ ∙ branchedUnstableVec)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton branchedStableVec_ne_zero,
      finrank_span_singleton branchedUnstableVec_ne_zero] at hsum
    rw [finrank_euclideanSpace_fin]; exact hsum
  refine ⟨ℝ ∙ branchedStableVec, ℝ ∙ branchedUnstableVec, 1, lam, abs_det_branchedBaseMat,
    le_rfl, hlam0, hlam1, hcompl,
    fun hbot ↦ branchedStableVec_ne_zero (Submodule.span_singleton_eq_bot.mp hbot),
    fun hbot ↦ branchedUnstableVec_ne_zero (Submodule.span_singleton_eq_bot.mp hbot),
    ?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_span, Set.image_singleton]
    change ℝ ∙ euclideanMatrixCLM branchedBaseMat branchedStableVec = ℝ ∙ branchedStableVec
    rw [euclideanMatrixCLM_branchedBaseMat_stableVec,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hlam0.ne')]
  · rw [Submodule.map_span, Set.image_singleton]
    change ℝ ∙ euclideanMatrixCLM (unimodularInvMatrix branchedBaseMat) branchedUnstableVec =
      ℝ ∙ branchedUnstableVec
    rw [euclideanMatrixCLM_inv_branchedBaseMat_unstableVec,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hlam0.ne')]
  · intro k v hv; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, map_pow_eigenvector _ euclideanMatrixCLM_branchedBaseMat_stableVec k,
      smul_comm, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le k), one_mul]
  · intro k w hw; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, map_pow_eigenvector _ euclideanMatrixCLM_inv_branchedBaseMat_unstableVec k,
      smul_comm, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le k), one_mul]

/-- The base hyperbolic toral automorphism $F_B$ is two-sided expansive. -/
theorem isTwoSidedExpansive_toralAuto_branchedBaseMat :
    IsTwoSidedExpansive (toralAuto abs_det_branchedBaseMat) :=
  isEuclideanHyperbolicMatrix_branchedBaseMat.isTwoSidedExpansive_toralAuto

/-- Explicit lift of a unimodular toral automorphism pair `(A, B)` whose branch-function ratios
avoid `(-∞, 0]` to a homeomorphism of `Dynamics.BranchedTorusSurface`. -/
noncomputable def branchedSlitLift (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hBA : B * A = 1) (hAB : A * B = 1)
    (hA : ∀ {p : EuclideanTorus 2}, torusBranchFun p ≠ 0 →
      torusBranchFun (toralEndo A p) / torusBranchFun p ∈ Complex.slitPlane)
    (hB : ∀ {p : EuclideanTorus 2}, torusBranchFun p ≠ 0 →
      torusBranchFun (toralEndo B p) / torusBranchFun p ∈ Complex.slitPlane) :
    BranchedTorusSurface ≃ₜ BranchedTorusSurface :=
  have hzero : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (p : EuclideanTorus 2),
      torusBranchFun p = 0 → torusBranchFun (toralEndo M p) = 0 := fun M p hp ↦ by
    rw [torusBranchFun_eq_zero_iff, torusBranchLocus_eq_twoTorsion] at hp ⊢
    change toralEndo M p + toralEndo M p = 0; rw [← map_add, hp, map_zero]
  let mkF : (M : Matrix (Fin 2) (Fin 2) ℤ) →
      (∀ {p}, torusBranchFun p ≠ 0 →
        torusBranchFun (toralEndo M p) / torusBranchFun p ∈ Complex.slitPlane) →
      BranchedTorusSurface → BranchedTorusSurface := fun M hM q ↦
    ⟨(toralEndo M q.1.1, if q.1.2 = 0 then 0 else q.1.2 * Complex.exp ((1 / 2 : ℂ) *
        Complex.log (torusBranchFun (toralEndo M q.1.1) / torusBranchFun q.1.1))), by
      by_cases hw : q.1.2 = 0
      · simp only [hw, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
        exact (hzero M q.1.1 (by rw [← q.2, hw, zero_pow (by norm_num)])).symm
      · simp only [hw, ↓reduceIte, mul_pow, ← Complex.exp_nat_mul, q.2]
        have hfp : torusBranchFun q.1.1 ≠ 0 := by rw [← q.2]; exact pow_ne_zero 2 hw
        rw [show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log _) = Complex.log _ by push_cast; ring,
          Complex.exp_log (Complex.slitPlane_ne_zero (hM hfp)), mul_div_cancel₀ _ hfp]⟩
  have hcont : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ)
      (hM : ∀ {p}, torusBranchFun p ≠ 0 →
        torusBranchFun (toralEndo M p) / torusBranchFun p ∈ Complex.slitPlane),
      Continuous (mkF M hM) := fun M hM ↦ continuous_iff_continuousAt.mpr fun q ↦ by
    rw [ContinuousAt, tendsto_subtype_rng]
    refine ContinuousAt.prodMk
      ((continuous_toralEndo M).comp continuous_branchedTorusProj).continuousAt ?_
    by_cases hw : q.1.2 = 0
    · have hf0 : torusBranchFun (toralEndo M q.1.1) = 0 :=
        hzero M q.1.1 (by rw [← q.2, hw, zero_pow (by norm_num)])
      change Tendsto (fun r ↦ (mkF M hM r).1.2) (𝓝 q) (𝓝 (mkF M hM q).1.2)
      rw [show (mkF M hM q).1.2 = 0 by simp [mkF, hw], tendsto_zero_iff_norm_tendsto_zero]
      have hne : (fun r ↦ ‖(mkF M hM r).1.2‖) =
          fun r ↦ Real.sqrt ‖torusBranchFun (toralEndo M r.1.1)‖ := funext fun r ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, (mkF M hM r).2]
      rw [hne]
      have hct : Continuous fun r : BranchedTorusSurface ↦
          Real.sqrt ‖torusBranchFun (toralEndo M r.1.1)‖ :=
        Real.continuous_sqrt.comp ((continuous_torusBranchFun.comp
          ((continuous_toralEndo M).comp continuous_branchedTorusProj)).norm)
      simpa [ContinuousAt, hf0] using hct.continuousAt (x := q)
    · have hfp : torusBranchFun q.1.1 ≠ 0 := by rw [← q.2]; exact pow_ne_zero 2 hw
      have hdiv : ContinuousAt (fun r : BranchedTorusSurface ↦
          torusBranchFun (toralEndo M r.1.1) / torusBranchFun r.1.1) q :=
        ((continuous_torusBranchFun.comp ((continuous_toralEndo M).comp
          continuous_branchedTorusProj)).continuousAt).div
          (continuous_torusBranchFun.comp continuous_branchedTorusProj).continuousAt hfp
      have hc : ContinuousAt (fun r : BranchedTorusSurface ↦ r.1.2 * Complex.exp ((1 / 2 : ℂ) *
          Complex.log (torusBranchFun (toralEndo M r.1.1) / torusBranchFun r.1.1))) q :=
        (continuous_snd.comp continuous_subtype_val).continuousAt.mul
          (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
            (ContinuousAt.comp (g := Complex.log) (continuousAt_clog (hM hfp)) hdiv)))
      exact hc.congr (Filter.mem_of_superset
        ((isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds hw)
        fun r hr ↦ by
          have hr' : r.1.2 ≠ 0 := hr
          change _ = (mkF M hM r).1.2; dsimp only [mkF]; rw [ite_eq_right hr'])
  have hinv : ∀ (M N : Matrix (Fin 2) (Fin 2) ℤ) (hNM : N * M = 1)
      (hM : ∀ {p}, torusBranchFun p ≠ 0 →
        torusBranchFun (toralEndo M p) / torusBranchFun p ∈ Complex.slitPlane)
      (hN : ∀ {p}, torusBranchFun p ≠ 0 →
        torusBranchFun (toralEndo N p) / torusBranchFun p ∈ Complex.slitPlane) (q),
      mkF N hN (mkF M hM q) = q := fun M N hNM hM hN q ↦ by
    have hbase : toralEndo N (toralEndo M q.1.1) = q.1.1 := by
      rw [← AddMonoidHom.comp_apply, ← toralEndo_mul, hNM, toralEndo_one, AddMonoidHom.id_apply]
    refine Subtype.ext (Prod.ext hbase ?_)
    by_cases hw : q.1.2 = 0
    · simp [mkF, hw]
    · have hfp : torusBranchFun q.1.1 ≠ 0 := by rw [← q.2]; exact pow_ne_zero 2 hw
      have hne : q.1.2 * Complex.exp ((1 / 2 : ℂ) *
          Complex.log (torusBranchFun (toralEndo M q.1.1) / torusBranchFun q.1.1)) ≠ 0 :=
        mul_ne_zero hw (Complex.exp_ne_zero _)
      change (if (if q.1.2 = 0 then 0 else q.1.2 * Complex.exp ((1 / 2 : ℂ) *
          Complex.log (torusBranchFun (toralEndo M q.1.1) / torusBranchFun q.1.1))) = 0 then 0
        else (if q.1.2 = 0 then 0 else q.1.2 * Complex.exp ((1 / 2 : ℂ) *
          Complex.log (torusBranchFun (toralEndo M q.1.1) / torusBranchFun q.1.1))) *
          Complex.exp ((1 / 2 : ℂ) * Complex.log (torusBranchFun (toralEndo N (toralEndo M q.1.1)) /
            torusBranchFun (toralEndo M q.1.1)))) = q.1.2
      rw [ite_eq_right hw, ite_eq_right hne, hbase, mul_assoc, ← Complex.exp_add, ← mul_add,
        ← inv_div (torusBranchFun (toralEndo M q.1.1)) (torusBranchFun q.1.1),
        Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (hM hfp)), add_neg_cancel, mul_zero,
        Complex.exp_zero, mul_one]
  { toFun := mkF A hA, invFun := mkF B hB, left_inv := hinv A B hBA hA hB
    right_inv := hinv B A hAB hB hA, continuous_toFun := hcont A hA
    continuous_invFun := hcont B hB }

/-- Definitional projection formula for `Dynamics.branchedSlitLift`. -/
lemma branchedSlitLift_def (A B : Matrix (Fin 2) (Fin 2) ℤ) (hBA : B * A = 1) (hAB : A * B = 1)
    (hA : ∀ {p}, torusBranchFun p ≠ 0 →
      torusBranchFun (toralEndo A p) / torusBranchFun p ∈ Complex.slitPlane)
    (hB : ∀ {p}, torusBranchFun p ≠ 0 →
      torusBranchFun (toralEndo B p) / torusBranchFun p ∈ Complex.slitPlane)
    (q : BranchedTorusSurface) :
    (branchedSlitLift A B hBA hAB hA hB q).1 =
      (toralEndo A q.1.1, if q.1.2 = 0 then 0 else q.1.2 * Complex.exp ((1 / 2 : ℂ) *
        Complex.log (torusBranchFun (toralEndo A q.1.1) / torusBranchFun q.1.1))) := rfl

/-- Projection semiconjugacy of `Dynamics.branchedSlitLift`. -/
@[grind =] lemma branchedTorusProj_branchedSlitLift (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hBA : B * A = 1) (hAB : A * B = 1)
    (hA : ∀ {p}, torusBranchFun p ≠ 0 →
      torusBranchFun (toralEndo A p) / torusBranchFun p ∈ Complex.slitPlane)
    (hB : ∀ {p}, torusBranchFun p ≠ 0 →
      torusBranchFun (toralEndo B p) / torusBranchFun p ∈ Complex.slitPlane)
    (q : BranchedTorusSurface) :
    branchedTorusProj (branchedSlitLift A B hBA hAB hA hB q) = toralEndo A q.1.1 := rfl

/-- Horizontal integer shears keep the branch-function ratio inside `Complex.slitPlane`. -/
theorem horizShear_ratio_mem_slitPlane (k : ℤ) {p : EuclideanTorus 2} (hp : torusBranchFun p ≠ 0) :
    torusBranchFun (toralEndo !![1, 2 * k; 0, 1] p) / torusBranchFun p ∈ Complex.slitPlane := by
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
  have h1 : (euclideanMatrixCLM !![1, 2 * k; 0, 1] x).ofLp 1 = x.ofLp 1 := by
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : (euclideanMatrixCLM !![1, 2 * k; 0, 1] x).ofLp 0 =
      x.ofLp 0 + (2 * k : ℝ) * x.ofLp 1 := by
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases hy : Real.sin (2 * Real.pi * x.ofLp 1) = 0
  · obtain ⟨m, hm⟩ := sin_two_pi_eq_zero_iff.mp hy
    have hkm : 2 * Real.pi * ((2 * (k : ℝ)) * x.ofLp 1) = ((k * m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; rw [← hm]; ring
    have heq : torusBranchFun (toralEndo !![1, 2 * k; 0, 1] (euclideanTorusMk 2 x)) =
        torusBranchFun (euclideanTorusMk 2 x) := by
      rw [toralEndo_mk, torusBranchFun_mk, torusBranchFun_mk, h0, h1, mul_add, hkm,
        Real.sin_add_int_mul_two_pi]
    rw [heq, div_self hp]; exact Complex.one_mem_slitPlane
  · exact ratio_mem_slitPlane_of_im_eq (by rw [toralEndo_mk, torusBranchFun_mk_im, h1,
      torusBranchFun_mk_im]) (by rw [torusBranchFun_mk_im]; exact hy)

/-- Vertical integer shears keep the branch-function ratio inside `Complex.slitPlane`. -/
theorem vertShear_ratio_mem_slitPlane (k : ℤ) {p : EuclideanTorus 2} (hp : torusBranchFun p ≠ 0) :
    torusBranchFun (toralEndo !![1, 0; 2 * k, 1] p) / torusBranchFun p ∈ Complex.slitPlane := by
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk 2 p
  have h0 : (euclideanMatrixCLM !![1, 0; 2 * k, 1] x).ofLp 0 = x.ofLp 0 := by
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (euclideanMatrixCLM !![1, 0; 2 * k, 1] x).ofLp 1 =
      (2 * k : ℝ) * x.ofLp 0 + x.ofLp 1 := by
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases hx : Real.sin (2 * Real.pi * x.ofLp 0) = 0
  · obtain ⟨m, hm⟩ := sin_two_pi_eq_zero_iff.mp hx
    have hkm : 2 * Real.pi * ((2 * (k : ℝ)) * x.ofLp 0) = ((k * m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; rw [← hm]; ring
    have heq : torusBranchFun (toralEndo !![1, 0; 2 * k, 1] (euclideanTorusMk 2 x)) =
        torusBranchFun (euclideanTorusMk 2 x) := by
      rw [toralEndo_mk, torusBranchFun_mk, torusBranchFun_mk, h0, h1, mul_add, hkm,
        add_comm (((k * m : ℤ) : ℝ) * (2 * Real.pi)), Real.sin_add_int_mul_two_pi]
    rw [heq, div_self hp]; exact Complex.one_mem_slitPlane
  · exact ratio_mem_slitPlane_of_re_eq (by rw [toralEndo_mk, torusBranchFun_mk_re, h0,
      torusBranchFun_mk_re]) (by rw [torusBranchFun_mk_re]; exact hx)

/-- The lifted horizontal shear homeomorphism $\widetilde{S}_1 : \Sigma \simeq_t \Sigma$. -/
noncomputable def branchedShear₁ : BranchedTorusSurface ≃ₜ BranchedTorusSurface :=
  branchedSlitLift branchedShearMat₁ !![1, -2; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun {p} hp ↦ by
      rw [show branchedShearMat₁ = !![1, 2 * (1 : ℤ); 0, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> decide]
      exact horizShear_ratio_mem_slitPlane 1 hp)
    (fun {p} hp ↦ by
      rw [show (!![(1 : ℤ), -2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * (-1 : ℤ); 0, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> decide]
      exact horizShear_ratio_mem_slitPlane (-1) hp)

/-- Definitional unfolding of `Dynamics.branchedShear₁`. -/
lemma branchedShear₁_def (q : BranchedTorusSurface) :
    (branchedShear₁ q).1 = (toralEndo branchedShearMat₁ q.1.1,
      if q.1.2 = 0 then 0 else q.1.2 * Complex.exp ((1 / 2 : ℂ) *
        Complex.log (torusBranchFun (toralEndo branchedShearMat₁ q.1.1) /
          torusBranchFun q.1.1))) := rfl

/-- Projection semiconjugacy for `Dynamics.branchedShear₁`. -/
@[grind =] lemma branchedTorusProj_branchedShear₁ (q : BranchedTorusSurface) :
    branchedTorusProj (branchedShear₁ q) =
      toralAuto abs_det_branchedShearMat₁ (branchedTorusProj q) := rfl

/-- The lifted vertical shear homeomorphism $\widetilde{S}_2 : \Sigma \simeq_t \Sigma$. -/
noncomputable def branchedShear₂ : BranchedTorusSurface ≃ₜ BranchedTorusSurface :=
  branchedSlitLift branchedShearMat₂ !![1, 0; -2, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun {p} hp ↦ by
      rw [show branchedShearMat₂ = !![1, 0; 2 * (1 : ℤ), 1] by
        ext i j; fin_cases i <;> fin_cases j <;> decide]
      exact vertShear_ratio_mem_slitPlane 1 hp)
    (fun {p} hp ↦ by
      rw [show (!![(1 : ℤ), 0; -2, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2 * (-1 : ℤ), 1] by
        ext i j; fin_cases i <;> fin_cases j <;> decide]
      exact vertShear_ratio_mem_slitPlane (-1) hp)

/-- Definitional unfolding of `Dynamics.branchedShear₂`. -/
lemma branchedShear₂_def (q : BranchedTorusSurface) :
    (branchedShear₂ q).1 = (toralEndo branchedShearMat₂ q.1.1,
      if q.1.2 = 0 then 0 else q.1.2 * Complex.exp ((1 / 2 : ℂ) *
        Complex.log (torusBranchFun (toralEndo branchedShearMat₂ q.1.1) /
          torusBranchFun q.1.1))) := rfl

/-- Projection semiconjugacy for `Dynamics.branchedShear₂`. -/
@[grind =] lemma branchedTorusProj_branchedShear₂ (q : BranchedTorusSurface) :
    branchedTorusProj (branchedShear₂ q) =
      toralAuto abs_det_branchedShearMat₂ (branchedTorusProj q) := rfl

/-- The lifted hyperbolic pseudo-Anosov homeomorphism
$\widetilde{B} = \widetilde{S}_1 \circ \widetilde{S}_2 : \Sigma \simeq_t \Sigma$. -/
noncomputable def branchedShearMap : BranchedTorusSurface ≃ₜ BranchedTorusSurface :=
  branchedShear₂.trans branchedShear₁

/-- Definitional unfolding of `Dynamics.branchedShearMap`. -/
lemma branchedShearMap_def : branchedShearMap = branchedShear₂.trans branchedShear₁ := rfl

/-- Evaluation of `Dynamics.branchedShearMap`. -/
@[simp, grind =] lemma branchedShearMap_apply (q : BranchedTorusSurface) :
    branchedShearMap q = branchedShear₁ (branchedShear₂ q) := rfl

/-- Semiconjugacy $\pi \circ \widetilde{B} = F_B \circ \pi$. -/
theorem semiconj_branchedTorusProj_branchedShearMap :
    Function.Semiconj branchedTorusProj branchedShearMap
      (toralAuto abs_det_branchedBaseMat) := fun q ↦ by
  rw [branchedShearMap_apply, branchedTorusProj_branchedShear₁, branchedTorusProj_branchedShear₂]
  change (toralEndo branchedShearMat₁).comp (toralEndo branchedShearMat₂) q.1.1 =
    toralEndo branchedBaseMat q.1.1
  rw [← toralEndo_mul, branchedShearMat₁_mul_branchedShearMat₂]

/-- Projection semiconjugacy for all integer iterates $\widetilde{B}^n$ ($n \in \mathbb{Z}$). -/
theorem branchedTorusProj_branchedShearMap_zpow (n : ℤ) (q : BranchedTorusSurface) :
    branchedTorusProj ((branchedShearMap ^ n) q) =
      ((toralAuto abs_det_branchedBaseMat) ^ n) (branchedTorusProj q) := by
  have hsymm : Function.Semiconj branchedTorusProj branchedShearMap.symm
      (toralAuto abs_det_branchedBaseMat).symm := fun x ↦
    (toralAuto abs_det_branchedBaseMat).injective (by
      rw [Homeomorph.apply_symm_apply, ← semiconj_branchedTorusProj_branchedShearMap,
        Homeomorph.apply_symm_apply])
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact semiconj_branchedTorusProj_branchedShearMap.iterate_right m q
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact hsymm.iterate_right (m + 1) q

/-- The lifted homeomorphism `Dynamics.branchedShearMap` fixes `Dynamics.branchedOrigin`. -/
theorem branchedShearMap_branchedOrigin :
    branchedShearMap branchedOrigin = branchedOrigin := by
  have hp : branchedTorusProj (branchedShearMap branchedOrigin) = 0 := by
    rw [semiconj_branchedTorusProj_branchedShearMap, branchedTorusProj_branchedOrigin]
    exact map_zero (toralEndo branchedBaseMat)
  have hw : (branchedShearMap branchedOrigin).1.2 = 0 := by
    have hsq := (branchedShearMap branchedOrigin).2
    rw [show (branchedShearMap branchedOrigin).1.1 = 0 from hp,
      ← map_zero (euclideanTorusMk 2), torusBranchFun_mk] at hsq
    simpa using hsq
  exact Subtype.ext (Prod.ext hp hw)

/-- The lifted homeomorphism `Dynamics.branchedShearMap` commutes with `Dynamics.branchedTorusSwap`.
-/
theorem branchedShearMap_comm_swap (q : BranchedTorusSurface) :
    branchedShearMap (branchedTorusSwap q) = branchedTorusSwap (branchedShearMap q) := by
  have hcomm : ∀ (f : BranchedTorusSurface → BranchedTorusSurface) (c : BranchedTorusSurface → ℂ),
      (∀ x, (f x).1.1 = (f (branchedTorusSwap x)).1.1) →
      (∀ x, (f x).1.2 = if x.1.2 = 0 then 0 else x.1.2 * c x) →
      (∀ x, c (branchedTorusSwap x) = c x) →
      ∀ x, f (branchedTorusSwap x) = branchedTorusSwap (f x) := fun f c h1 h2 hc x ↦
    Subtype.ext (Prod.ext (h1 x).symm (by
      simp only [h2, branchedTorusSwap_apply_val, hc]
      by_cases hw : x.1.2 = 0 <;> simp [hw, neg_mul]))
  rw [branchedShearMap_apply,
    hcomm branchedShear₂ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    hcomm branchedShear₁ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), ← branchedShearMap_apply]

end LiftedShearMap

/-! ### 4. Two-sided expansivity of `branchedShearMap` -/

section Expansivity

private lemma toralAuto_branchedBaseMat_fixes_locus {b : EuclideanTorus 2}
    (hb : b ∈ torusBranchLocus) : toralAuto abs_det_branchedBaseMat b = b := by
  obtain ⟨a, c, rfl⟩ := hb
  rw [toralAuto_mk, euclideanTorusMk_eq_iff]
  refine ⟨![2 * (a : ℤ) + (c : ℤ), (a : ℤ)], PiLp.ext fun i ↦ ?_⟩
  fin_cases i <;>
    simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The lifted pseudo-Anosov homeomorphism `Dynamics.branchedShearMap` is two-sided expansive. -/
theorem isTwoSidedExpansive_branchedShearMap : IsTwoSidedExpansive branchedShearMap := by
  set B := toralAuto abs_det_branchedBaseMat
  obtain ⟨α, hα_pos, hexpB⟩ := isTwoSidedExpansive_toralAuto_branchedBaseMat
  let r : ℝ := min (1 / 4) (α / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hα_pos)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous B.continuous) r hr_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous B.symm.continuous) r hr_pos
  let δ₀ : ℝ := min r (min δ₁ δ₂)
  have hδ₀_pos : 0 < δ₀ := lt_min hr_pos (lt_min hδ₁_pos hδ₂_pos)
  let K : Set (EuclideanTorus 2) := {p | ∀ b ∈ torusBranchLocus, δ₀ ≤ dist p b}
  have hK_compact : IsCompact K := by
    have hEq : K = ⋂ b ∈ torusBranchLocus, {p : EuclideanTorus 2 | δ₀ ≤ dist p b} := by
      ext p; simp [K]
    exact (hEq ▸ isClosed_biInter fun _ _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hm_exists : ∃ m > 0, ∀ p ∈ K, m ≤ ‖torusBranchFun p‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_compact.exists_isMinOn hKne
        continuous_torusBranchFun.norm.continuousOn
      refine ⟨‖torusBranchFun p₀‖, norm_pos_iff.mpr fun h0 ↦ ?_, fun _ hp ↦ hp₀min hp⟩
      linarith [hp₀K p₀ (torusBranchFun_eq_zero_iff.mp h0), dist_self p₀]
    · exact ⟨1, one_pos, fun p hp ↦ (hKne ⟨p, hp⟩).elim⟩
  obtain ⟨m, hm_pos, hm⟩ := hm_exists
  refine ⟨min α (Real.sqrt m), lt_min hα_pos (Real.sqrt_pos.mpr hm_pos), fun q₁ q₂ hq ↦ ?_⟩
  have hproj_eq : branchedTorusProj q₁ = branchedTorusProj q₂ := hexpB fun n ↦ by
    rw [← branchedTorusProj_branchedShearMap_zpow, ← branchedTorusProj_branchedShearMap_zpow]
    exact (dist_branchedTorusProj_le _ _).trans ((hq n).trans (min_le_left _ _))
  by_contra hne
  have hnot_locus : branchedTorusProj q₁ ∉ torusBranchLocus := fun hmem ↦ by
    have h0 : torusBranchFun q₁.1.1 = 0 := torusBranchFun_eq_zero_iff.mpr hmem
    have h0₂ : torusBranchFun q₂.1.1 = 0 := by rw [← branchedTorusProj_apply, ← hproj_eq]; exact h0
    exact hne (Subtype.ext (Prod.ext hproj_eq
      ((sq_eq_zero_iff.mp (q₁.2.trans h0)).trans (sq_eq_zero_iff.mp (q₂.2.trans h0₂)).symm)))
  have hexists_K : ∃ n : ℤ, (B ^ n) (branchedTorusProj q₁) ∈ K := by
    by_contra! hno
    have hnear : ∀ n : ℤ,
        ∃ b ∈ torusBranchLocus, dist ((B ^ n) (branchedTorusProj q₁)) b < δ₀ := fun n ↦ by
      have h := hno n; simp only [K, Set.mem_ofPred_eq, not_forall, not_le] at h
      obtain ⟨b, hb, hlt⟩ := h; exact ⟨b, hb, hlt⟩
    obtain ⟨b₀, hb₀, h0_lt⟩ := hnear 0
    simp only [zpow_zero, Homeomorph.one_apply] at h0_lt
    have hstay_iter : ∀ (g : EuclideanTorus 2 ≃ₜ EuclideanTorus 2),
        g b₀ = b₀ → (∀ {x y}, dist x y < δ₀ → dist (g x) (g y) < r) →
        (∀ k : ℕ, ∃ b ∈ torusBranchLocus, dist ((g ^ k) (branchedTorusProj q₁)) b < δ₀) →
        ∀ k : ℕ, dist ((g ^ k) (branchedTorusProj q₁)) b₀ < δ₀ :=
      fun g hg_fix hg_uc hnear_g k ↦ by
        induction k with
        | zero => simpa using h0_lt
        | succ k ih =>
          rw [pow_succ', Homeomorph.mul_apply]
          obtain ⟨b₁, hb₁, hb₁_lt⟩ := hnear_g (k + 1)
          rw [pow_succ', Homeomorph.mul_apply] at hb₁_lt
          have hstep : dist (g ((g ^ k) (branchedTorusProj q₁))) b₀ < r := hg_fix ▸ hg_uc ih
          by_cases hb : b₁ = b₀
          · rwa [← hb]
          · exfalso
            have := half_le_dist_of_mem_torusBranchLocus_ne hb₁ hb₀ hb
            have := dist_triangle_left b₁ b₀ (g ((g ^ k) (branchedTorusProj q₁)))
            linarith [min_le_left (1 / 4) (α / 2), min_le_left r (min δ₁ δ₂)]
    have hstay_nat := hstay_iter B (toralAuto_branchedBaseMat_fixes_locus hb₀)
      (fun h ↦ hδ₁ (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      (fun k ↦ by simpa [zpow_natCast] using hnear (k : ℤ))
    have hstay_neg := hstay_iter B.symm
      (B.injective (by rw [B.apply_symm_apply, toralAuto_branchedBaseMat_fixes_locus hb₀]))
      (fun h ↦ hδ₂ (h.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      (fun k ↦ by
        obtain ⟨b, hb, hlt⟩ := hnear (-(k : ℤ))
        exact ⟨b, hb, by rwa [← homeomorph_symm_zpow_apply, zpow_natCast] at hlt⟩)
    have heq_b₀ : branchedTorusProj q₁ = b₀ := hexpB fun n ↦ by
      rw [homeomorph_zpow_fixed_of_fixed (toralAuto_branchedBaseMat_fixes_locus hb₀) n]
      have hlt : dist ((B ^ n) (branchedTorusProj q₁)) b₀ < δ₀ := by
        cases n with
        | ofNat k => simpa [zpow_natCast] using hstay_nat k
        | negSucc k =>
          rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
            zpow_natCast]
          exact hstay_neg (k + 1)
      linarith [(min_le_left r (min δ₁ δ₂)).trans (min_le_right (1 / 4) (α / 2))]
    exact hnot_locus (heq_b₀ ▸ hb₀)
  obtain ⟨n, hnK⟩ := hexists_K
  have hproj_n : branchedTorusProj ((branchedShearMap ^ n) q₁) =
      branchedTorusProj ((branchedShearMap ^ n) q₂) := by
    rw [branchedTorusProj_branchedShearMap_zpow, branchedTorusProj_branchedShearMap_zpow, hproj_eq]
  have hneg_w : ((branchedShearMap ^ n) q₂).1.2 = -((branchedShearMap ^ n) q₁).1.2 := by
    have hsq : ((branchedShearMap ^ n) q₁).1.2 ^ 2 = ((branchedShearMap ^ n) q₂).1.2 ^ 2 := by
      rw [((branchedShearMap ^ n) q₁).2, ((branchedShearMap ^ n) q₂).2]
      exact congrArg torusBranchFun hproj_n
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact (hne ((branchedShearMap ^ n).injective (Subtype.ext (Prod.ext hproj_n heq)))).elim
    · exact neg_eq_iff_eq_neg.mp hneg.symm
  have hnorm_ge : Real.sqrt m ≤ ‖((branchedShearMap ^ n) q₁).1.2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, ((branchedShearMap ^ n) q₁).2]
    exact Real.sqrt_le_sqrt (hm _ (by
      change branchedTorusProj ((branchedShearMap ^ n) q₁) ∈ K
      rw [branchedTorusProj_branchedShearMap_zpow]; exact hnK))
  have h2w : 2 * ‖((branchedShearMap ^ n) q₁).1.2‖ ≤
      dist ((branchedShearMap ^ n) q₁) ((branchedShearMap ^ n) q₂) := by
    have hge : dist ((branchedShearMap ^ n) q₁).1.2 ((branchedShearMap ^ n) q₂).1.2 ≤
        dist ((branchedShearMap ^ n) q₁) ((branchedShearMap ^ n) q₂) := le_max_right _ _
    rwa [hneg_w, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat] at hge
  linarith [hq n, min_le_right α (Real.sqrt m), Real.sqrt_pos.mpr hm_pos]

end Expansivity

end Dynamics
