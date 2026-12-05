module

public import PaperLib.Geometry.Affine.PseudoGalilean.Basic
public import PaperLib.Geometry.Affine.Galilean.Helix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pseudo-Galilean Trihedra, Admissible Curves, Serret–Frenet Equations, and Reconstruction

This module develops the moving-frame differential geometry of curves in three-dimensional
pseudo-Galilean space $\mathbb{G}_3^1$:

- Positively oriented pseudo-Galilean $\varepsilon$-orthonormal trihedra
  (`PaperLib.PseudoGalileanSpace.IsPGOrthonormalTrihedron`, $\varepsilon \in \{1, -1\}$),
  orthogonality, unimodularity $\det(T, N, B) = 1$, cross-product relations, and unique coordinate
  expansion.
- Admissible curves (`PaperLib.PseudoGalileanSpace.IsPGAdmissibleOn`), arc-length
  parameterizations (`PaperLib.GalileanSpace.arcCurve`,
  `PaperLib.PseudoGalileanSpace.IsPGArcLengthOn`), spacelike and timelike curves
  (`PaperLib.PseudoGalileanSpace.IsPGSpacelikeOn`,
  `PaperLib.PseudoGalileanSpace.IsPGTimelikeOn`), pseudo-Galilean curvature
  (`PaperLib.PseudoGalileanSpace.pgCurvature`), torsion
  (`PaperLib.PseudoGalileanSpace.pgTorsion`), and Frenet vectors (`pgFrenetTangent`,
  `pgFrenetNormal`, `pgFrenetBinormal`).
- The pseudo-Galilean Serret–Frenet equations (`T' = κ N`, `N' = τ B`, `B' = τ N`) along
  $C^3$ arc-length curves on open sets (`hasDerivAt_pgFrenetTangent_arcCurve`,
  `hasDerivAt_pgFrenetNormal_arcCurve`, `hasDerivAt_pgFrenetBinormal_arcCurve`), the Frenet
  matrix (`PaperLib.PseudoGalileanSpace.pgFrenetMatrix`), and the intrinsic integral reconstruction
  theorem (`PaperLib.PseudoGalileanSpace.intrinsicSpacelikeCurve`).
- Non-isotropic lines, pseudo-Galilean spheres $S_\varepsilon^2(c, r)$, non-existence of
  admissible curves on spheres on nonempty open sets
  (`PaperLib.PseudoGalileanSpace.not_mem_pgSphere_of_isPGAdmissibleOn`), and concrete curve
  witnesses.

## Main definitions

- `PaperLib.PseudoGalileanSpace.IsPGOrthonormalTrihedron`: positively oriented
  $\varepsilon$-orthonormal trihedra in $\mathbb{G}_3^1$.
- `PaperLib.PseudoGalileanSpace.IsPGAdmissibleOn`,
  `PaperLib.PseudoGalileanSpace.IsPGArcLengthOn`,
  `PaperLib.PseudoGalileanSpace.IsPGSpacelikeOn`,
  `PaperLib.PseudoGalileanSpace.IsPGTimelikeOn`,
  `PaperLib.PseudoGalileanSpace.pgCausalSign`, `PaperLib.PseudoGalileanSpace.pgCurvature`,
  `PaperLib.PseudoGalileanSpace.pgTorsion`, `PaperLib.PseudoGalileanSpace.pgFrenetTangent`,
  `PaperLib.PseudoGalileanSpace.pgFrenetNormal`, `PaperLib.PseudoGalileanSpace.pgFrenetBinormal`:
  local invariants and Frenet frame on subsets $I \subseteq \mathbb{R}$.
- `PaperLib.PseudoGalileanSpace.pgFrenetMatrix`,
  `PaperLib.PseudoGalileanSpace.intrinsicSpacelikeCurve`, `PaperLib.PseudoGalileanSpace.pgSphere`:
  Frenet matrix, intrinsic spacelike curve reconstruction, and pseudo-Galilean spheres.

## Main results

- `PaperLib.PseudoGalileanSpace.IsPGOrthonormalTrihedron.det_eq_one`,
  `PaperLib.PseudoGalileanSpace.IsPGOrthonormalTrihedron.B_eq_smul_pgCross`,
  `PaperLib.PseudoGalileanSpace.IsPGOrthonormalTrihedron.coord_eq_of_eq_comb`,
  `PaperLib.PseudoGalileanSpace.IsPGOrthonormalTrihedron.eq_comb`,
  `PaperLib.PseudoGalileanSpace.IsPGOrthonormalTrihedron.linearIndependent`: trihedron
  unimodularity, cross-product relation, and coordinate expansion.
- `PaperLib.PseudoGalileanSpace.isPGOrthonormalTrihedron_pgFrenet_arcCurve`,
  `PaperLib.PseudoGalileanSpace.hasDerivAt_pgFrenetTangent_arcCurve`,
  `PaperLib.PseudoGalileanSpace.hasDerivAt_pgFrenetNormal_arcCurve`,
  `PaperLib.PseudoGalileanSpace.hasDerivAt_pgFrenetBinormal_arcCurve`: pseudo-Galilean
  Serret–Frenet equations along $C^3$ arc-length curves.
- `PaperLib.PseudoGalileanSpace.contDiffOn_intrinsicSpacelikeCurve`,
  `PaperLib.PseudoGalileanSpace.intrinsicSpacelikeCurve_invariants`: $C^3$ regularity and
  intrinsic integral reconstruction of spacelike curves from $\kappa > 0$ and $\tau$.
- `PaperLib.PseudoGalileanSpace.pgCurvature_nonIsotropicLine`,
  `PaperLib.PseudoGalileanSpace.not_mem_pgSphere_of_isPGAdmissibleOn`,
  `PaperLib.PseudoGalileanSpace.exists_isPGSpacelikeOn`,
  `PaperLib.PseudoGalileanSpace.nullAccelCurve_pgCurvature_eq_zero`: straight lines,
  non-existence of admissible spherical curves, and spacelike/null-acceleration witnesses.

## References

- B. Divjak and Ž. Milin Šipuš, *Special curves on ruled surfaces in Galilean and
  pseudo-Galilean spaces*, Acta Math. Hungar., 2002, DOI: `10.1023/a:1022821824927`.
- B. Divjak and Ž. Milin Šipuš, *Some special surfaces in the pseudo-Galilean space*,
  Acta Math. Hungar., 2007, DOI: `10.1007/s10474-007-6171-x`.
- Ž. Milin Šipuš and B. Divjak, *Surfaces of Constant Curvature in the Pseudo-Galilean Space*,
  Int. J. Math. Math. Sci., 2012, DOI: `10.1155/2012/375264`.
- D. N. Kupeli, *Singular Semi-Riemannian Geometry*, Springer, 1996,
  DOI: `10.1007/978-94-015-8761-7`.
-/

public section

namespace PaperLib.PseudoGalileanSpace

open PaperLib.GalileanSpace

section OrthonormalTrihedron

/-- An ordered triple $(T, N, B)$ in $\mathbb{G}_3^1$ is a positively oriented *pseudo-Galilean
$\varepsilon$-orthonormal trihedron* if $\varepsilon \in \{1, -1\}$, $T_0 = 1$, $N_0 = 0$,
$N_1^2 - N_2^2 = \varepsilon$, and $B = (0, \varepsilon N_2, \varepsilon N_1)$. -/
@[expose]
def IsPGOrthonormalTrihedron (ε : ℝ) (T N B : Fin 3 → ℝ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ T 0 = 1 ∧ N 0 = 0 ∧ N 1 ^ 2 - N 2 ^ 2 = ε ∧
    B = vec3 0 (ε * N 2) (ε * N 1)

lemma isPGOrthonormalTrihedron_def (ε : ℝ) (T N B : Fin 3 → ℝ) :
    IsPGOrthonormalTrihedron ε T N B =
      ((ε = 1 ∨ ε = -1) ∧ T 0 = 1 ∧ N 0 = 0 ∧ N 1 ^ 2 - N 2 ^ 2 = ε ∧
        B = vec3 0 (ε * N 2) (ε * N 1)) := rfl

@[grind =]
lemma isPGOrthonormalTrihedron_iff (ε : ℝ) (T N B : Fin 3 → ℝ) :
    IsPGOrthonormalTrihedron ε T N B ↔
      (ε = 1 ∨ ε = -1) ∧ T 0 = 1 ∧ N 0 = 0 ∧ N 1 ^ 2 - N 2 ^ 2 = ε ∧
        B = vec3 0 (ε * N 2) (ε * N 1) := Iff.rfl

lemma IsPGOrthonormalTrihedron.eps_sq {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : ε ^ 2 = 1 := by
  rcases h.1 with rfl | rfl <;> norm_num

lemma IsPGOrthonormalTrihedron.eps_ne_zero {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : ε ≠ 0 := by
  rcases h.1 with rfl | rfl <;> norm_num

lemma IsPGOrthonormalTrihedron.T_zero {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : T 0 = 1 := h.2.1

lemma IsPGOrthonormalTrihedron.N_zero {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : N 0 = 0 := h.2.2.1

lemma IsPGOrthonormalTrihedron.B_eq_vec3 {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : B = vec3 0 (ε * N 2) (ε * N 1) := h.2.2.2.2

lemma IsPGOrthonormalTrihedron.B_zero {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : B 0 = 0 := by
  rw [h.B_eq_vec3, vec3_zero]

lemma IsPGOrthonormalTrihedron.B_one {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : B 1 = ε * N 2 := by
  rw [h.B_eq_vec3, vec3_one]

lemma IsPGOrthonormalTrihedron.B_two {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : B 2 = ε * N 1 := by
  rw [h.B_eq_vec3, vec3_two]

lemma IsPGOrthonormalTrihedron.pgInner_T_T {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : pgInner T T = 1 := by
  rw [pgInner_of_nonIsotropic_left (by simp [h.T_zero]), h.T_zero, mul_one]

lemma IsPGOrthonormalTrihedron.pgInner_N_N {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : pgInner N N = ε := by
  rw [pgInner_of_isotropic h.N_zero h.N_zero]
  simpa [sq] using h.2.2.2.1

lemma IsPGOrthonormalTrihedron.pgInner_B_B {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : pgInner B B = -ε := by
  rw [pgInner_of_isotropic h.B_zero h.B_zero, h.B_one, h.B_two]
  have h1 : ε * N 2 * (ε * N 2) - ε * N 1 * (ε * N 1) = -(ε ^ 2 * (N 1 ^ 2 - N 2 ^ 2)) := by
    ring
  rw [h1, h.eps_sq, one_mul, h.2.2.2.1]

lemma IsPGOrthonormalTrihedron.pgInner_T_N {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : pgInner T N = 0 := by
  rw [pgInner_of_nonIsotropic_left (by simp [h.T_zero]), h.N_zero, mul_zero]

lemma IsPGOrthonormalTrihedron.pgInner_T_B {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : pgInner T B = 0 := by
  rw [pgInner_of_nonIsotropic_left (by simp [h.T_zero]), h.B_zero, mul_zero]

lemma IsPGOrthonormalTrihedron.pgInner_N_B {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : pgInner N B = 0 := by
  rw [pgInner_of_isotropic h.N_zero h.B_zero, h.B_one, h.B_two]
  ring

theorem IsPGOrthonormalTrihedron.det_eq_one {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : Matrix.det (Matrix.of ![T, N, B]) = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h.T_zero, h.N_zero, h.B_zero, h.B_one, h.B_two]
  have hdet :
      1 * N 1 * (ε * N 1) - 1 * N 2 * (ε * N 2) - T 1 * 0 * (ε * N 1) + T 1 * N 2 * 0 +
        T 2 * 0 * (ε * N 2) - T 2 * N 1 * 0 = ε * (N 1 ^ 2 - N 2 ^ 2) := by ring
  rw [hdet, h.2.2.2.1, ← sq, h.eps_sq]

theorem IsPGOrthonormalTrihedron.B_eq_smul_pgCross {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) : B = ε • pgCross T N := by
  ext i
  fin_cases i
  · simp [h.B_zero]
  · simp [h.B_one, h.T_zero, h.N_zero]
  · simp [h.B_two, h.T_zero, h.N_zero]

/-- Coordinate extraction for a linear combination `V = m₀ • T + m₁ • N + m₂ • B` in a
pseudo-Galilean $\varepsilon$-orthonormal trihedron. -/
theorem IsPGOrthonormalTrihedron.coord_eq_of_eq_comb {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) (V : Fin 3 → ℝ) (m₀ m₁ m₂ : ℝ)
    (hV : V = m₀ • T + m₁ • N + m₂ • B) :
    m₀ = V 0 ∧ m₁ = ε * pgInner (V - V 0 • T) N ∧ m₂ = -ε * pgInner (V - V 0 • T) B := by
  have hm0 : m₀ = V 0 := by
    have := congrFun hV 0
    simpa [h.T_zero, h.N_zero, h.B_zero] using this.symm
  have hsub : V - V 0 • T = m₁ • N + m₂ • B := by
    calc
      V - V 0 • T = V - m₀ • T := by rw [← hm0]
      _ = (m₀ • T + m₁ • N + m₂ • B) - m₀ • T := by rw [hV]
      _ = m₁ • N + m₂ • B := by abel
  have hN0 : (m₁ • N) 0 = 0 := by simp [h.N_zero]
  have hB0 : (m₂ • B) 0 = 0 := by simp [h.B_zero]
  have hm1 : pgInner (V - V 0 • T) N = ε * m₁ := by
    rw [hsub, pgInner_add_left_of_isotropic hN0 hB0 h.N_zero, pgInner_smul_left, pgInner_smul_left,
      h.pgInner_N_N, pgInner_comm B N, h.pgInner_N_B, mul_zero, add_zero, mul_comm]
  have hm2 : pgInner (V - V 0 • T) B = -ε * m₂ := by
    rw [hsub, pgInner_add_left_of_isotropic hN0 hB0 h.B_zero, pgInner_smul_left, pgInner_smul_left,
      h.pgInner_N_B, h.pgInner_B_B]
    ring
  refine ⟨hm0, ?_, ?_⟩
  · rw [hm1]
    calc
      m₁ = ε ^ 2 * m₁ := by rw [h.eps_sq, one_mul]
      _ = ε * (ε * m₁) := by ring
  · rw [hm2]
    calc
      m₂ = ε ^ 2 * m₂ := by rw [h.eps_sq, one_mul]
      _ = -ε * (-ε * m₂) := by ring

/-- Unique orthonormal-trihedron expansion of any vector $V \in \mathbb{G}_3^1$:
$V = V_0 T + \bigl(\varepsilon g(V - V_0 T, N)\bigr) N + \bigl(-\varepsilon g(V - V_0 T, B)\bigr)
B$. -/
theorem IsPGOrthonormalTrihedron.eq_comb {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) (V : Fin 3 → ℝ) :
    V = V 0 • T + (ε * pgInner (V - V 0 • T) N) • N + (-ε * pgInner (V - V 0 • T) B) • B := by
  have hiso0 : (V - V 0 • T) 0 = 0 := by simp [h.T_zero]
  set u := V - V 0 • T
  have hNsq : N 1 ^ 2 - N 2 ^ 2 = ε := h.2.2.2.1
  have huN : pgInner u N = u 1 * N 1 - u 2 * N 2 := pgInner_of_isotropic hiso0 h.N_zero
  have huB : pgInner u B = u 1 * (ε * N 2) - u 2 * (ε * N 1) := by
    rw [pgInner_of_isotropic hiso0 h.B_zero, h.B_one, h.B_two]
  rcases h.1 with rfl | rfl
  · ext i
    fin_cases i
    · simp [u, h.T_zero, h.N_zero, h.B_zero]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huN, huB, h.B_one]
      have hV1 : V 1 = u 1 + V 0 * T 1 := by simp [u]
      rw [hV1]
      linear_combination (-u 1) * hNsq
    · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huN, huB, h.B_two]
      have hV2 : V 2 = u 2 + V 0 * T 2 := by simp [u]
      rw [hV2]
      linear_combination (-u 2) * hNsq
  · ext i
    fin_cases i
    · simp [u, h.T_zero, h.N_zero, h.B_zero]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huN, huB, h.B_one]
      have hV1 : V 1 = u 1 + V 0 * T 1 := by simp [u]
      rw [hV1]
      linear_combination u 1 * hNsq
    · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huN, huB, h.B_two]
      have hV2 : V 2 = u 2 + V 0 * T 2 := by simp [u]
      rw [hV2]
      linear_combination u 2 * hNsq

lemma IsPGOrthonormalTrihedron.linearIndependent {ε : ℝ} {T N B : Fin 3 → ℝ}
    (h : IsPGOrthonormalTrihedron ε T N B) (m₀ m₁ m₂ : ℝ)
    (hm : m₀ • T + m₁ • N + m₂ • B = 0) : m₀ = 0 ∧ m₁ = 0 ∧ m₂ = 0 := by
  have hc := h.coord_eq_of_eq_comb 0 m₀ m₁ m₂ hm.symm
  simp only [Pi.zero_apply, zero_smul, sub_self, pgInner_zero_left, mul_zero] at hc
  exact hc

end OrthonormalTrihedron

section AdmissibleCurvesAndFrenet

/-- A curve $\alpha : \mathbb{R} \to \mathbb{G}_3^1$ is *admissible on $I$* if it is differentiable
at every point of $I$ and $\dot{\alpha}_0(t) \neq 0$ for all $t \in I$. -/
@[expose]
def IsPGAdmissibleOn (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) : Prop :=
  DifferentiableOn ℝ α I ∧ ∀ t ∈ I, deriv α t 0 ≠ 0

lemma isPGAdmissibleOn_def (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGAdmissibleOn I α = (DifferentiableOn ℝ α I ∧ ∀ t ∈ I, deriv α t 0 ≠ 0) := rfl

@[grind =]
lemma isPGAdmissibleOn_iff (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGAdmissibleOn I α ↔ DifferentiableOn ℝ α I ∧ ∀ t ∈ I, deriv α t 0 ≠ 0 := Iff.rfl

/-- A curve $\alpha$ is *parameterized by pseudo-Galilean arc length on $I$* if $\alpha_0(s) = s$
for all $s \in I$. -/
@[expose]
def IsPGArcLengthOn (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s ∈ I, α s 0 = s

lemma isPGArcLengthOn_def (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGArcLengthOn I α = (∀ s ∈ I, α s 0 = s) := rfl

@[grind =]
lemma isPGArcLengthOn_iff (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGArcLengthOn I α ↔ ∀ s ∈ I, α s 0 = s := Iff.rfl

lemma isPGArcLengthOn_arcCurve (I : Set ℝ) (y z : ℝ → ℝ) :
    IsPGArcLengthOn I (arcCurve y z) :=
  fun s _ ↦ arcCurve_zero y z s

/-- Causal sign $\varepsilon_\alpha(s) \in \{1, -1\}$ of $\ddot{\alpha}(s)$:
$+1$ if $\ddot{\alpha}_1(s)^2 - \ddot{\alpha}_2(s)^2 > 0$, and $-1$ otherwise. -/
@[expose]
noncomputable def pgCausalSign (α : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  if 0 < deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2 then 1 else -1

lemma pgCausalSign_def (α : ℝ → Fin 3 → ℝ) (s : ℝ) :
    pgCausalSign α s =
      if 0 < deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2 then 1 else -1 := rfl

lemma pgCausalSign_eq_one_or_neg_one (α : ℝ → Fin 3 → ℝ) (s : ℝ) :
    pgCausalSign α s = 1 ∨ pgCausalSign α s = -1 := by
  rw [pgCausalSign_def]
  split_ifs <;> simp

/-- Pseudo-Galilean curvature
$\kappa_\alpha(s) := \lVert \ddot{\alpha}(s) \rVert_{\mathbb{G}_3^1}$. -/
@[expose]
noncomputable def pgCurvature (α : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  pgNorm (deriv (deriv α) s)

lemma pgCurvature_def (α : ℝ → Fin 3 → ℝ) (s : ℝ) :
    pgCurvature α s = pgNorm (deriv (deriv α) s) := rfl

lemma pgCurvature_nonneg (α : ℝ → Fin 3 → ℝ) (s : ℝ) : 0 ≤ pgCurvature α s :=
  pgNorm_nonneg _

/-- Pseudo-Galilean torsion
$\tau_\alpha(s) := \det(\dot{\alpha}(s), \ddot{\alpha}(s), \dddot{\alpha}(s)) /
\kappa_\alpha(s)^2$. -/
@[expose]
noncomputable def pgTorsion (α : ℝ → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  Matrix.det (Matrix.of ![deriv α s, deriv (deriv α) s, deriv (deriv (deriv α)) s]) /
    pgCurvature α s ^ 2

lemma pgTorsion_def (α : ℝ → Fin 3 → ℝ) (s : ℝ) :
    pgTorsion α s =
      Matrix.det (Matrix.of ![deriv α s, deriv (deriv α) s, deriv (deriv (deriv α)) s]) /
        pgCurvature α s ^ 2 := rfl

/-- Pseudo-Galilean Frenet tangent vector $T_\alpha(s) := \dot{\alpha}(s)$. -/
@[expose]
noncomputable def pgFrenetTangent (α : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ := deriv α s

lemma pgFrenetTangent_def (α : ℝ → Fin 3 → ℝ) (s : ℝ) :
    pgFrenetTangent α s = deriv α s := rfl

/-- Pseudo-Galilean Frenet principal normal vector
$N_\alpha(s) := \kappa_\alpha(s)^{-1} \ddot{\alpha}(s)$. -/
@[expose]
noncomputable def pgFrenetNormal (α : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  (pgCurvature α s)⁻¹ • deriv (deriv α) s

lemma pgFrenetNormal_def (α : ℝ → Fin 3 → ℝ) (s : ℝ) :
    pgFrenetNormal α s = (pgCurvature α s)⁻¹ • deriv (deriv α) s := rfl

/-- Pseudo-Galilean Frenet binormal vector
$B_\alpha(s) := \varepsilon_\alpha(s) \bigl(T_\alpha(s) \times_{\mathbb{G}_3^1}
N_\alpha(s)\bigr)$. -/
@[expose]
noncomputable def pgFrenetBinormal (α : ℝ → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  pgCausalSign α s • pgCross (pgFrenetTangent α s) (pgFrenetNormal α s)

lemma pgFrenetBinormal_def (α : ℝ → Fin 3 → ℝ) (s : ℝ) :
    pgFrenetBinormal α s =
      pgCausalSign α s • pgCross (pgFrenetTangent α s) (pgFrenetNormal α s) := rfl

/-- A curve $\alpha$ is *spacelike on $I$* if $\alpha$ is $C^2$ on $I$, admissible on $I$, and
its principal normal acceleration is timelike ($\ddot{\alpha}_1(s)^2 - \ddot{\alpha}_2(s)^2 < 0$)
at every $s \in I$. -/
@[expose]
def IsPGSpacelikeOn (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 α I ∧ IsPGAdmissibleOn I α ∧
    ∀ s ∈ I, deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2 < 0

lemma isPGSpacelikeOn_def (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGSpacelikeOn I α =
      (ContDiffOn ℝ 2 α I ∧ IsPGAdmissibleOn I α ∧
        ∀ s ∈ I, deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2 < 0) := rfl

@[grind =]
lemma isPGSpacelikeOn_iff (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGSpacelikeOn I α ↔
      ContDiffOn ℝ 2 α I ∧ IsPGAdmissibleOn I α ∧
        ∀ s ∈ I, deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2 < 0 := Iff.rfl

/-- A curve $\alpha$ is *timelike on $I$* if $\alpha$ is $C^2$ on $I$, admissible on $I$, and
its principal normal acceleration is spacelike ($\ddot{\alpha}_1(s)^2 - \ddot{\alpha}_2(s)^2 > 0$)
at every $s \in I$. -/
@[expose]
def IsPGTimelikeOn (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 α I ∧ IsPGAdmissibleOn I α ∧
    ∀ s ∈ I, 0 < deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2

lemma isPGTimelikeOn_def (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGTimelikeOn I α =
      (ContDiffOn ℝ 2 α I ∧ IsPGAdmissibleOn I α ∧
        ∀ s ∈ I, 0 < deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2) := rfl

@[grind =]
lemma isPGTimelikeOn_iff (I : Set ℝ) (α : ℝ → Fin 3 → ℝ) :
    IsPGTimelikeOn I α ↔
      ContDiffOn ℝ 2 α I ∧ IsPGAdmissibleOn I α ∧
        ∀ s ∈ I, 0 < deriv (deriv α) s 1 ^ 2 - deriv (deriv α) s 2 ^ 2 := Iff.rfl

lemma contDiffOn_deriv_of_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {m : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ (m + 1) f I) :
    ContDiffOn ℝ m (deriv f) I := by
  have h1 : ContDiffOn ℝ (m : WithTop ℕ∞) (fun x ↦ fderivWithin ℝ f I x 1) I :=
    (hf.fderivWithin hI.uniqueDiffOn le_rfl).clm_apply contDiffOn_const
  refine h1.congr fun x hx ↦ ?_
  rw [fderivWithin_of_isOpen hI hx, fderiv_apply_one_eq_deriv]

lemma hasDerivAt_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {f : ℝ → E} (hf : ContDiffOn ℝ 1 f I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt f (deriv f s) s :=
  (hf.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs) |>.hasDerivAt

lemma hasDerivAt_deriv_of_contDiffOn_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {f : ℝ → E} (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv f) (deriv (deriv f) s) s :=
  hasDerivAt_of_contDiffOn_one hI (contDiffOn_deriv_of_succ hI (m := 1) hf) hs

lemma hasDerivAt_deriv_deriv_of_contDiffOn_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpen I) {f : ℝ → E} (hf : ContDiffOn ℝ 3 f I)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) s) s :=
  hasDerivAt_deriv_of_contDiffOn_two hI (contDiffOn_deriv_of_succ hI (m := 2) hf) hs

private lemma contDiffOn_two_of_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ 3 f I) : ContDiffOn ℝ 2 f I :=
  hf.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)

private lemma contDiffOn_one_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ 2 f I) : ContDiffOn ℝ 1 f I :=
  hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)

lemma contDiffOn_arcCurve_iff {I : Set ℝ} {y z : ℝ → ℝ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (arcCurve y z) I ↔ ContDiffOn ℝ n y I ∧ ContDiffOn ℝ n z I := by
  have heq : arcCurve y z = fun t ↦ vec3 t (y t) (z t) := funext (arcCurve_def y z)
  rw [heq]
  constructor
  · intro h
    have hx : ∀ i : Fin 3, ContDiffOn ℝ n (fun t ↦ vec3 t (y t) (z t) i) I :=
      contDiffOn_pi.mp h
    exact ⟨hx 1, hx 2⟩
  · rintro ⟨hy, hz⟩
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact contDiffOn_id
    · exact hy
    · exact hz

lemma deriv_arcCurve_on {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y I) (hz : ContDiffOn ℝ 1 z I) {s : ℝ} (hs : s ∈ I) :
    deriv (arcCurve y z) s = vec3 1 (deriv y s) (deriv z s) :=
  (hasDerivAt_arcCurve (hasDerivAt_of_contDiffOn_one hI hy hs)
    (hasDerivAt_of_contDiffOn_one hI hz hs)).deriv

lemma isPGAdmissibleOn_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y I) (hz : ContDiffOn ℝ 1 z I) :
    IsPGAdmissibleOn I (arcCurve y z) := by
  refine ⟨(contDiffOn_arcCurve_iff.mpr ⟨hy, hz⟩).differentiableOn one_ne_zero, fun s hs ↦ ?_⟩
  rw [deriv_arcCurve_on hI hy hz hs, vec3_zero]
  exact one_ne_zero

lemma hasDerivAt_deriv_arcCurve_on {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv (arcCurve y z)) (vec3 0 (deriv (deriv y) s) (deriv (deriv z) s)) s := by
  have hy1 := contDiffOn_one_of_two hy
  have hz1 := contDiffOn_one_of_two hz
  have hEv : deriv (arcCurve y z) =ᶠ[nhds s] fun t ↦ vec3 1 (deriv y t) (deriv z t) := by
    filter_upwards [hI.mem_nhds hs] with t ht
    exact deriv_arcCurve_on hI hy1 hz1 ht
  exact (hasDerivAt_vec3 (hasDerivAt_const s 1)
    (hasDerivAt_deriv_of_contDiffOn_two hI hy hs)
    (hasDerivAt_deriv_of_contDiffOn_two hI hz hs)).congr_of_eventuallyEq hEv

lemma deriv_deriv_arcCurve_on {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv (arcCurve y z)) s = vec3 0 (deriv (deriv y) s) (deriv (deriv z) s) :=
  (hasDerivAt_deriv_arcCurve_on hI hy hz hs).deriv

lemma hasDerivAt_deriv_deriv_arcCurve_on {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv (deriv (arcCurve y z)))
      (vec3 0 (deriv (deriv (deriv y)) s) (deriv (deriv (deriv z)) s)) s := by
  have hy2 := contDiffOn_two_of_three hy
  have hz2 := contDiffOn_two_of_three hz
  have hEv : deriv (deriv (arcCurve y z)) =ᶠ[nhds s]
      fun t ↦ vec3 0 (deriv (deriv y) t) (deriv (deriv z) t) := by
    filter_upwards [hI.mem_nhds hs] with t ht
    exact deriv_deriv_arcCurve_on hI hy2 hz2 ht
  exact (hasDerivAt_vec3 (hasDerivAt_const s 0)
    (hasDerivAt_deriv_deriv_of_contDiffOn_three hI hy hs)
    (hasDerivAt_deriv_deriv_of_contDiffOn_three hI hz hs)).congr_of_eventuallyEq hEv

lemma deriv_deriv_deriv_arcCurve_on {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv (deriv (arcCurve y z))) s =
      vec3 0 (deriv (deriv (deriv y)) s) (deriv (deriv (deriv z)) s) :=
  (hasDerivAt_deriv_deriv_arcCurve_on hI hy hz hs).deriv

theorem pgCurvature_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    pgCurvature (arcCurve y z) s =
      Real.sqrt |deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2| := by
  rw [pgCurvature_def, deriv_deriv_arcCurve_on hI hy hz hs, pgNorm_vec3_isotropic]

lemma pgCurvature_arcCurve_sq {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    pgCurvature (arcCurve y z) s ^ 2 = |deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2| := by
  rw [pgCurvature_arcCurve hI hy hz hs, Real.sq_sqrt (abs_nonneg _)]

lemma pgCurvature_arcCurve_of_spacelike {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I)
    (hsp : deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 < 0) :
    pgCurvature (arcCurve y z) s =
      Real.sqrt (deriv (deriv z) s ^ 2 - deriv (deriv y) s ^ 2) := by
  rw [pgCurvature_arcCurve hI hy hz hs, abs_of_neg hsp]
  ring_nf

lemma pgCurvature_arcCurve_pos_iff {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    0 < pgCurvature (arcCurve y z) s ↔
      deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 ≠ 0 := by
  rw [pgCurvature_arcCurve hI hy hz hs, Real.sqrt_pos, abs_pos]

lemma pgCausalSign_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    pgCausalSign (arcCurve y z) s =
      if 0 < deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 then 1 else -1 := by
  rw [pgCausalSign_def, deriv_deriv_arcCurve_on hI hy hz hs, vec3_one, vec3_two]

lemma pgCausalSign_arcCurve_of_spacelike {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I)
    (hsp : deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 < 0) :
    pgCausalSign (arcCurve y z) s = -1 := by
  rw [pgCausalSign_arcCurve hI hy hz hs]
  exact ite_eq_right (not_lt.mpr hsp.le)

theorem det_jet_arcCurve_on {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I) :
    Matrix.det
        (Matrix.of
          ![deriv (arcCurve y z) s,
            deriv (deriv (arcCurve y z)) s,
            deriv (deriv (deriv (arcCurve y z))) s]) =
      deriv (deriv y) s * deriv (deriv (deriv z)) s -
        deriv (deriv (deriv y)) s * deriv (deriv z) s := by
  have hy2 := contDiffOn_two_of_three hy
  have hz2 := contDiffOn_two_of_three hz
  rw [deriv_arcCurve_on hI (contDiffOn_one_of_two hy2) (contDiffOn_one_of_two hz2) hs,
    deriv_deriv_arcCurve_on hI hy2 hz2 hs, deriv_deriv_deriv_arcCurve_on hI hy hz hs,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, vec3_zero, vec3_one, vec3_two]
  ring

theorem pgTorsion_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I) :
    pgTorsion (arcCurve y z) s =
      (deriv (deriv y) s * deriv (deriv (deriv z)) s -
        deriv (deriv (deriv y)) s * deriv (deriv z) s) /
        |deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2| := by
  rw [pgTorsion_def, det_jet_arcCurve_on hI hy hz hs,
    pgCurvature_arcCurve_sq hI (contDiffOn_two_of_three hy) (contDiffOn_two_of_three hz) hs]

lemma pgFrenetTangent_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y I) (hz : ContDiffOn ℝ 1 z I) {s : ℝ} (hs : s ∈ I) :
    pgFrenetTangent (arcCurve y z) s = vec3 1 (deriv y s) (deriv z s) :=
  deriv_arcCurve_on hI hy hz hs

lemma pgFrenetNormal_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    pgFrenetNormal (arcCurve y z) s =
      (pgCurvature (arcCurve y z) s)⁻¹ • vec3 0 (deriv (deriv y) s) (deriv (deriv z) s) := by
  rw [pgFrenetNormal_def, deriv_deriv_arcCurve_on hI hy hz hs]

lemma pgFrenetBinormal_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I) :
    pgFrenetBinormal (arcCurve y z) s =
      (pgCurvature (arcCurve y z) s)⁻¹ •
        vec3 0 (pgCausalSign (arcCurve y z) s * deriv (deriv z) s)
          (pgCausalSign (arcCurve y z) s * deriv (deriv y) s) := by
  rw [pgFrenetBinormal_def,
    pgFrenetTangent_arcCurve hI (contDiffOn_one_of_two hy) (contDiffOn_one_of_two hz) hs,
    pgFrenetNormal_arcCurve hI hy hz hs, pgCross_smul_right, vec3_smul,
    pgCross_vec3_one_zero_left, smul_smul, vec3_smul]
  ext i
  fin_cases i <;> simp <;> ring

theorem isPGOrthonormalTrihedron_pgFrenet_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I)
    (hκ : deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 ≠ 0) :
    IsPGOrthonormalTrihedron (pgCausalSign (arcCurve y z) s)
      (pgFrenetTangent (arcCurve y z) s)
      (pgFrenetNormal (arcCurve y z) s)
      (pgFrenetBinormal (arcCurve y z) s) := by
  set ε := pgCausalSign (arcCurve y z) s
  set κ := pgCurvature (arcCurve y z) s
  have hκ_pos : 0 < κ := (pgCurvature_arcCurve_pos_iff hI hy hz hs).mpr hκ
  have hκ_sq : κ ^ 2 = |deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2| :=
    pgCurvature_arcCurve_sq hI hy hz hs
  have heps : deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 = ε * κ ^ 2 := by
    rw [hκ_sq]
    dsimp only [ε]
    rw [pgCausalSign_arcCurve hI hy hz hs]
    rcases lt_or_gt_of_ne hκ with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), abs_of_neg hlt]
      ring
    · rw [ite_eq_left hgt, abs_of_pos hgt]
      ring
  refine ⟨pgCausalSign_eq_one_or_neg_one _ _, ?_, ?_, ?_, ?_⟩
  · rw [pgFrenetTangent_arcCurve hI (contDiffOn_one_of_two hy) (contDiffOn_one_of_two hz) hs,
      vec3_zero]
  · rw [pgFrenetNormal_arcCurve hI hy hz hs, vec3_smul, vec3_zero, mul_zero]
  · rw [pgFrenetNormal_arcCurve hI hy hz hs, vec3_smul, vec3_one, vec3_two]
    calc
      (κ⁻¹ * deriv (deriv y) s) ^ 2 - (κ⁻¹ * deriv (deriv z) s) ^ 2
          = κ⁻¹ ^ 2 * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by ring
      _ = κ⁻¹ ^ 2 * (ε * κ ^ 2) := by rw [heps]
      _ = ε := by field_simp [hκ_pos.ne']
  · rw [pgFrenetBinormal_def,
      pgFrenetTangent_arcCurve hI (contDiffOn_one_of_two hy) (contDiffOn_one_of_two hz) hs,
      pgFrenetNormal_arcCurve hI hy hz hs, pgCross_smul_right, vec3_smul,
      pgCross_vec3_one_zero_left]
    ext i
    fin_cases i <;> simp [ε]

/-- Planar Lorentzian normalization derivative rule: for $\varepsilon \in \{1, -1\}$ and scalar
functions $a, b$ differentiable at $s$ with $\varepsilon (a(s)^2 - b(s)^2) > 0$, differentiating
$\bigl(\sqrt{\varepsilon (a^2 - b^2)}\bigr)^{-1}(0, a, b)$ at $s$ produces
$\frac{a(s) b'(s) - a'(s) b(s)}{\lvert a(s)^2 - b(s)^2 \rvert}
\bigl(\sqrt{\varepsilon (a(s)^2 - b(s)^2)}\bigr)^{-1}(0, \varepsilon b(s), \varepsilon a(s))$. -/
theorem hasDerivAt_inv_sqrt_eps_sq_sub_smul_vec3 {a b : ℝ → ℝ} {a' b' s ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (hab : 0 < ε * (a s ^ 2 - b s ^ 2)) :
    HasDerivAt (fun t ↦ (Real.sqrt (ε * (a t ^ 2 - b t ^ 2)))⁻¹ • vec3 0 (a t) (b t))
      (((a s * b' - a' * b s) / |a s ^ 2 - b s ^ 2|) •
        (Real.sqrt (ε * (a s ^ 2 - b s ^ 2)))⁻¹ • vec3 0 (ε * b s) (ε * a s)) s := by
  have habs : |a s ^ 2 - b s ^ 2| = ε * (a s ^ 2 - b s ^ 2) := by
    rcases hε with rfl | rfl
    · simp only [one_mul] at hab ⊢
      exact abs_of_pos hab
    · simp only [neg_one_mul] at hab ⊢
      exact abs_of_neg (by linarith)
  have hr_ne : Real.sqrt (ε * (a s ^ 2 - b s ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
  have hr_sq : Real.sqrt (ε * (a s ^ 2 - b s ^ 2)) ^ 2 = ε * (a s ^ 2 - b s ^ 2) :=
    Real.sq_sqrt hab.le
  have hdiff : HasDerivAt (fun t ↦ ε * (a t ^ 2 - b t ^ 2))
      (ε * (2 * a s ^ (2 - 1) * a' - 2 * b s ^ (2 - 1) * b')) s :=
    ((HasDerivAt.pow ha 2).sub (HasDerivAt.pow hb 2)).const_mul ε
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (ε * (a t ^ 2 - b t ^ 2)))
      ((ε * (2 * a s ^ (2 - 1) * a' - 2 * b s ^ (2 - 1) * b')) /
        (2 * Real.sqrt (ε * (a s ^ 2 - b s ^ 2)))) s :=
    HasDerivAt.sqrt hdiff hab.ne'
  have hvec : HasDerivAt (fun t ↦ vec3 0 (a t) (b t)) (vec3 0 a' b') s :=
    hasDerivAt_vec3 (hasDerivAt_const s 0) ha hb
  refine ((HasDerivAt.inv hsqrt hr_ne).smul hvec).congr_deriv ?_
  rw [habs]
  simp only [Pi.inv_apply, vec3_smul, vec3_add, vec3_inj, mul_zero, add_zero, true_and]
  have hab_ne : a s ^ 2 - b s ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hab
    exact lt_irrefl 0 hab
  have heps_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  constructor
  · field_simp [hab_ne, heps_ne, hr_ne]
    rw [hr_sq]
    ring
  · field_simp [hab_ne, heps_ne, hr_ne]
    rw [hr_sq]
    ring

/-- First pseudo-Galilean Frenet equation (`HasDerivAt` form) along a $C^2$ arc-length curve on
an open set $I$ at any $s \in I$ with $\kappa(s) \neq 0$:
$\dot{T}(s) = \kappa(s) N(s)$. -/
theorem hasDerivAt_pgFrenetTangent_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I)
    (hκ : pgCurvature (arcCurve y z) s ≠ 0) :
    HasDerivAt (pgFrenetTangent (arcCurve y z))
      (pgCurvature (arcCurve y z) s • pgFrenetNormal (arcCurve y z) s) s := by
  have hd : HasDerivAt (pgFrenetTangent (arcCurve y z))
      (deriv (deriv (arcCurve y z)) s) s :=
    hasDerivAt_deriv_of_contDiffOn_two hI (contDiffOn_arcCurve_iff.mpr ⟨hy, hz⟩) hs
  refine hd.congr_deriv ?_
  rw [pgFrenetNormal_def, smul_smul, mul_inv_cancel₀ hκ, one_smul]

theorem deriv_pgFrenetTangent_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y I) (hz : ContDiffOn ℝ 2 z I) {s : ℝ} (hs : s ∈ I)
    (hκ : pgCurvature (arcCurve y z) s ≠ 0) :
    deriv (pgFrenetTangent (arcCurve y z)) s =
      pgCurvature (arcCurve y z) s • pgFrenetNormal (arcCurve y z) s :=
  (hasDerivAt_pgFrenetTangent_arcCurve hI hy hz hs hκ).deriv

private lemma nhds_same_sign_of_continuousOn {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) {s : ℝ} (hs : s ∈ I) :
    ∀ᶠ t in nhds s, t ∈ I ∧ (0 < f s → 0 < f t) ∧ (f s < 0 → f t < 0) := by
  have hcont : ContinuousAt f s := hf.continuousAt (hI.mem_nhds hs)
  have h1 : ∀ᶠ t in nhds s, t ∈ I := hI.mem_nhds hs
  have h2 : ∀ᶠ t in nhds s, 0 < f s → 0 < f t := by
    by_cases hp : 0 < f s
    · filter_upwards [hcont.eventually (lt_mem_nhds hp)] with t ht _ using ht
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
  have h3 : ∀ᶠ t in nhds s, f s < 0 → f t < 0 := by
    by_cases hn : f s < 0
    · filter_upwards [hcont.eventually (gt_mem_nhds hn)] with t ht _ using ht
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hn
  exact h1.and (h2.and h3)

/-- Second pseudo-Galilean Frenet equation (`HasDerivAt` form) along a $C^3$ arc-length curve on
an open set $I$ at any $s \in I$ with $\kappa(s) \neq 0$:
$\dot{N}(s) = \tau(s) B(s)$. -/
theorem hasDerivAt_pgFrenetNormal_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I)
    (hκ : pgCurvature (arcCurve y z) s ≠ 0) :
    HasDerivAt (pgFrenetNormal (arcCurve y z))
      (pgTorsion (arcCurve y z) s • pgFrenetBinormal (arcCurve y z) s) s := by
  have hy2 := contDiffOn_two_of_three hy
  have hz2 := contDiffOn_two_of_three hz
  have hy''_cont : ContinuousOn (deriv (deriv y)) I :=
    (contDiffOn_deriv_of_succ hI (m := 0) (contDiffOn_deriv_of_succ hI (m := 1) hy2)).continuousOn
  have hz''_cont : ContinuousOn (deriv (deriv z)) I :=
    (contDiffOn_deriv_of_succ hI (m := 0) (contDiffOn_deriv_of_succ hI (m := 1) hz2)).continuousOn
  have hq_cont : ContinuousOn (fun t ↦ deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2) I :=
    (hy''_cont.pow 2).sub (hz''_cont.pow 2)
  have hq_ne : deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 ≠ 0 :=
    (pgCurvature_arcCurve_pos_iff hI hy2 hz2 hs).mp
      (lt_of_le_of_ne (pgCurvature_nonneg _ _) hκ.symm)
  set ε := pgCausalSign (arcCurve y z) s
  have hε : ε = 1 ∨ ε = -1 := pgCausalSign_eq_one_or_neg_one _ _
  have hq_nhds := nhds_same_sign_of_continuousOn hI hq_cont hs
  have hpos_s : 0 < ε * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by
    dsimp only [ε]
    rw [pgCausalSign_arcCurve hI hy2 hz2 hs]
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le)]
      linarith
    · rw [ite_eq_left hgt]
      linarith
  have hEv : pgFrenetNormal (arcCurve y z) =ᶠ[nhds s] fun t ↦
      (Real.sqrt (ε * (deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2)))⁻¹ •
        vec3 0 (deriv (deriv y) t) (deriv (deriv z) t) := by
    filter_upwards [hq_nhds] with t ⟨htI, hp, hn⟩
    rw [pgFrenetNormal_arcCurve hI hy2 hz2 htI, pgCurvature_arcCurve hI hy2 hz2 htI]
    have habs : |deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2| =
        ε * (deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2) := by
      dsimp only [ε]
      rw [pgCausalSign_arcCurve hI hy2 hz2 hs]
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), abs_of_neg (hn hlt)]
        ring
      · rw [ite_eq_left hgt, abs_of_pos (hp hgt), one_mul]
    rw [habs]
  have hd := (hasDerivAt_inv_sqrt_eps_sq_sub_smul_vec3 hε
    (hasDerivAt_deriv_deriv_of_contDiffOn_three hI hy hs)
    (hasDerivAt_deriv_deriv_of_contDiffOn_three hI hz hs) hpos_s).congr_of_eventuallyEq hEv
  refine hd.congr_deriv ?_
  rw [pgTorsion_arcCurve hI hy hz hs, pgFrenetBinormal_arcCurve hI hy2 hz2 hs,
    pgCurvature_arcCurve hI hy2 hz2 hs]
  have habs_s : |deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2| =
      ε * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by
    dsimp only [ε]
    rw [pgCausalSign_arcCurve hI hy2 hz2 hs]
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), abs_of_neg hlt]
      ring
    · rw [ite_eq_left hgt, abs_of_pos hgt, one_mul]
  simp only [habs_s]
  rfl

theorem deriv_pgFrenetNormal_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I)
    (hκ : pgCurvature (arcCurve y z) s ≠ 0) :
    deriv (pgFrenetNormal (arcCurve y z)) s =
      pgTorsion (arcCurve y z) s • pgFrenetBinormal (arcCurve y z) s :=
  (hasDerivAt_pgFrenetNormal_arcCurve hI hy hz hs hκ).deriv

/-- Third pseudo-Galilean Frenet equation (`HasDerivAt` form) along a $C^3$ arc-length curve on
an open set $I$ at any $s \in I$ with $\kappa(s) \neq 0$:
$\dot{B}(s) = \tau(s) N(s)$. -/
theorem hasDerivAt_pgFrenetBinormal_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I)
    (hκ : pgCurvature (arcCurve y z) s ≠ 0) :
    HasDerivAt (pgFrenetBinormal (arcCurve y z))
      (pgTorsion (arcCurve y z) s • pgFrenetNormal (arcCurve y z) s) s := by
  have hy2 := contDiffOn_two_of_three hy
  have hz2 := contDiffOn_two_of_three hz
  have hy''_cont : ContinuousOn (deriv (deriv y)) I :=
    (contDiffOn_deriv_of_succ hI (m := 0) (contDiffOn_deriv_of_succ hI (m := 1) hy2)).continuousOn
  have hz''_cont : ContinuousOn (deriv (deriv z)) I :=
    (contDiffOn_deriv_of_succ hI (m := 0) (contDiffOn_deriv_of_succ hI (m := 1) hz2)).continuousOn
  have hq_cont : ContinuousOn (fun t ↦ deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2) I :=
    (hy''_cont.pow 2).sub (hz''_cont.pow 2)
  have hq_ne : deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 ≠ 0 :=
    (pgCurvature_arcCurve_pos_iff hI hy2 hz2 hs).mp
      (lt_of_le_of_ne (pgCurvature_nonneg _ _) hκ.symm)
  set ε := pgCausalSign (arcCurve y z) s
  have hε : ε = 1 ∨ ε = -1 := pgCausalSign_eq_one_or_neg_one _ _
  have heps_sq : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
  have hq_nhds := nhds_same_sign_of_continuousOn hI hq_cont hs
  have hpos_s : 0 < (-ε) * ((ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2) := by
    have hsimp : (-ε) * ((ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2) =
        ε * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by
      calc
        (-ε) * ((ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2)
            = ε * ε ^ 2 * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by ring
        _ = ε * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by rw [heps_sq, mul_one]
    rw [hsimp]
    dsimp only [ε]
    rw [pgCausalSign_arcCurve hI hy2 hz2 hs]
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le)]; linarith
    · rw [ite_eq_left hgt]; linarith
  have hEv : pgFrenetBinormal (arcCurve y z) =ᶠ[nhds s] fun t ↦
      (Real.sqrt ((-ε) * ((ε * deriv (deriv z) t) ^ 2 - (ε * deriv (deriv y) t) ^ 2)))⁻¹ •
        vec3 0 (ε * deriv (deriv z) t) (ε * deriv (deriv y) t) := by
    filter_upwards [hq_nhds] with t ⟨htI, hp, hn⟩
    rw [pgFrenetBinormal_arcCurve hI hy2 hz2 htI, pgCurvature_arcCurve hI hy2 hz2 htI]
    have hsign_t : pgCausalSign (arcCurve y z) t = ε := by
      dsimp only [ε]
      rw [pgCausalSign_arcCurve hI hy2 hz2 htI, pgCausalSign_arcCurve hI hy2 hz2 hs]
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right (not_lt.mpr (hn hlt).le)]
      · rw [ite_eq_left hgt, ite_eq_left (hp hgt)]
    have habs : |deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2| =
        (-ε) * ((ε * deriv (deriv z) t) ^ 2 - (ε * deriv (deriv y) t) ^ 2) := by
      have heq : (-ε) * ((ε * deriv (deriv z) t) ^ 2 - (ε * deriv (deriv y) t) ^ 2) =
          ε * (deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2) := by
        calc
          (-ε) * ((ε * deriv (deriv z) t) ^ 2 - (ε * deriv (deriv y) t) ^ 2)
              = ε * ε ^ 2 * (deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2) := by ring
          _ = ε * (deriv (deriv y) t ^ 2 - deriv (deriv z) t ^ 2) := by rw [heps_sq, mul_one]
      rw [heq]
      dsimp only [ε]
      rw [pgCausalSign_arcCurve hI hy2 hz2 hs]
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), abs_of_neg (hn hlt)]; ring
      · rw [ite_eq_left hgt, abs_of_pos (hp hgt), one_mul]
    rw [hsign_t, habs]
  have hneps : -ε = 1 ∨ -ε = -1 := by
    rcases hε with h1 | h1
    · exact Or.inr (by rw [h1])
    · exact Or.inl (by rw [h1]; norm_num)
  have hd := (hasDerivAt_inv_sqrt_eps_sq_sub_smul_vec3 hneps
    ((hasDerivAt_deriv_deriv_of_contDiffOn_three hI hz hs).const_mul ε)
    ((hasDerivAt_deriv_deriv_of_contDiffOn_three hI hy hs).const_mul ε) hpos_s)
    |>.congr_of_eventuallyEq hEv
  refine hd.congr_deriv ?_
  rw [pgTorsion_arcCurve hI hy hz hs, pgFrenetNormal_arcCurve hI hy2 hz2 hs,
    pgCurvature_arcCurve hI hy2 hz2 hs]
  have habs_sw : |(ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2| =
      |deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2| := by
    have heq : (ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2 =
        -(deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by
      calc
        (ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2
            = -(ε ^ 2 * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2)) := by ring
        _ = -(deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by rw [heps_sq, one_mul]
    rw [heq, abs_neg]
  have hsqrt_eq : Real.sqrt ((-ε) * ((ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2)) =
      Real.sqrt |deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2| := by
    congr 1
    have heq : (-ε) * ((ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2) =
        ε * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by
      calc
        (-ε) * ((ε * deriv (deriv z) s) ^ 2 - (ε * deriv (deriv y) s) ^ 2)
            = ε * ε ^ 2 * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by ring
        _ = ε * (deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2) := by rw [heps_sq, mul_one]
    rw [heq]
    dsimp only [ε]
    rw [pgCausalSign_arcCurve hI hy2 hz2 hs]
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), abs_of_neg hlt]; ring
    · rw [ite_eq_left hgt, abs_of_pos hgt, one_mul]
  have hnum : ε * deriv (deriv z) s * (ε * deriv (deriv (deriv y)) s) -
      ε * deriv (deriv (deriv z)) s * (ε * deriv (deriv y) s) =
      -(deriv (deriv y) s * deriv (deriv (deriv z)) s -
        deriv (deriv (deriv y)) s * deriv (deriv z) s) := by
    calc
      ε * deriv (deriv z) s * (ε * deriv (deriv (deriv y)) s) -
          ε * deriv (deriv (deriv z)) s * (ε * deriv (deriv y) s)
          = -(ε ^ 2 * (deriv (deriv y) s * deriv (deriv (deriv z)) s -
              deriv (deriv (deriv y)) s * deriv (deriv z) s)) := by ring
      _ = -(deriv (deriv y) s * deriv (deriv (deriv z)) s -
            deriv (deriv (deriv y)) s * deriv (deriv z) s) := by rw [heps_sq, one_mul]
  have hvec : vec3 0 (-ε * (ε * deriv (deriv y) s)) (-ε * (ε * deriv (deriv z) s)) =
      -(vec3 0 (deriv (deriv y) s) (deriv (deriv z) s)) := by
    ext i
    fin_cases i
    · simp
    · simp only [Pi.neg_apply]
      calc
        -ε * (ε * deriv (deriv y) s) = -(ε ^ 2 * deriv (deriv y) s) := by ring
        _ = -deriv (deriv y) s := by rw [heps_sq, one_mul]
    · simp only [Pi.neg_apply]
      calc
        -ε * (ε * deriv (deriv z) s) = -(ε ^ 2 * deriv (deriv z) s) := by ring
        _ = -deriv (deriv z) s := by rw [heps_sq, one_mul]
  simp only [habs_sw, hsqrt_eq, hnum, hvec, neg_div, smul_neg, neg_smul, neg_neg]

theorem deriv_pgFrenetBinormal_arcCurve {I : Set ℝ} (hI : IsOpen I) {y z : ℝ → ℝ}
    (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) {s : ℝ} (hs : s ∈ I)
    (hκ : pgCurvature (arcCurve y z) s ≠ 0) :
    deriv (pgFrenetBinormal (arcCurve y z)) s =
      pgTorsion (arcCurve y z) s • pgFrenetNormal (arcCurve y z) s :=
  (hasDerivAt_pgFrenetBinormal_arcCurve hI hy hz hs hκ).deriv

/-- The $3 \times 3$ *pseudo-Galilean Frenet matrix*
$M^{\mathbb{G}_3^1}_{\kappa, \tau} =
\begin{pmatrix} 0 & \kappa & 0 \\ 0 & 0 & \tau \\ 0 & \tau & 0 \end{pmatrix}$. -/
@[expose]
def pgFrenetMatrix (κ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 1 => κ
    | 1, 2 => τ
    | 2, 1 => τ
    | _, _ => 0

lemma pgFrenetMatrix_def (κ τ : ℝ) :
    pgFrenetMatrix κ τ =
      Matrix.of fun | 0, 1 => κ | 1, 2 => τ | 2, 1 => τ | _, _ => 0 := rfl

@[simp, grind =] lemma pgFrenetMatrix_zero_zero (κ τ : ℝ) : pgFrenetMatrix κ τ 0 0 = 0 := rfl

@[simp, grind =] lemma pgFrenetMatrix_zero_one (κ τ : ℝ) : pgFrenetMatrix κ τ 0 1 = κ := rfl

@[simp, grind =] lemma pgFrenetMatrix_zero_two (κ τ : ℝ) : pgFrenetMatrix κ τ 0 2 = 0 := rfl

@[simp, grind =] lemma pgFrenetMatrix_one_zero (κ τ : ℝ) : pgFrenetMatrix κ τ 1 0 = 0 := rfl

@[simp, grind =] lemma pgFrenetMatrix_one_one (κ τ : ℝ) : pgFrenetMatrix κ τ 1 1 = 0 := rfl

@[simp, grind =] lemma pgFrenetMatrix_one_two (κ τ : ℝ) : pgFrenetMatrix κ τ 1 2 = τ := rfl

@[simp, grind =] lemma pgFrenetMatrix_two_zero (κ τ : ℝ) : pgFrenetMatrix κ τ 2 0 = 0 := rfl

@[simp, grind =] lemma pgFrenetMatrix_two_one (κ τ : ℝ) : pgFrenetMatrix κ τ 2 1 = τ := rfl

@[simp, grind =] lemma pgFrenetMatrix_two_two (κ τ : ℝ) : pgFrenetMatrix κ τ 2 2 = 0 := rfl

lemma pgFrenetMatrix_action_zero (κ τ : ℝ) (T N B : Fin 3 → ℝ) :
    (∑ j : Fin 3, pgFrenetMatrix κ τ 0 j • ![T, N, B] j) = κ • N := by
  simp [Fin.sum_univ_three]

lemma pgFrenetMatrix_action_one (κ τ : ℝ) (T N B : Fin 3 → ℝ) :
    (∑ j : Fin 3, pgFrenetMatrix κ τ 1 j • ![T, N, B] j) = τ • B := by
  simp [Fin.sum_univ_three]

lemma pgFrenetMatrix_action_two (κ τ : ℝ) (T N B : Fin 3 → ℝ) :
    (∑ j : Fin 3, pgFrenetMatrix κ τ 2 j • ![T, N, B] j) = τ • N := by
  simp [Fin.sum_univ_three]

end AdmissibleCurvesAndFrenet

section IntrinsicReconstruction

/-- Intrinsic coordinate curve $\alpha(s) = (s, y(s), z(s))$ reconstructed from curvature $\kappa$
and torsion $\tau$ anchored at $s_0 \in \mathbb{R}$:
$y(s) = -\int_{s_0}^s \int_{s_0}^t \kappa(u) \sinh\!\left(\int_{s_0}^u \tau(v)\,dv\right)du\,dt$,
$z(s) = \int_{s_0}^s \int_{s_0}^t \kappa(u) \cosh\!\left(\int_{s_0}^u \tau(v)\,dv\right)du\,dt$. -/
@[expose]
noncomputable def intrinsicSpacelikeCurve (s₀ : ℝ) (κ τ : ℝ → ℝ) : ℝ → Fin 3 → ℝ :=
  arcCurve
    (fun s ↦ -∫ t in s₀..s, ∫ u in s₀..t, κ u * Real.sinh (∫ v in s₀..u, τ v))
    (fun s ↦ ∫ t in s₀..s, ∫ u in s₀..t, κ u * Real.cosh (∫ v in s₀..u, τ v))

lemma intrinsicSpacelikeCurve_def (s₀ : ℝ) (κ τ : ℝ → ℝ) :
    intrinsicSpacelikeCurve s₀ κ τ =
      arcCurve
        (fun s ↦ -∫ t in s₀..s, ∫ u in s₀..t, κ u * Real.sinh (∫ v in s₀..u, τ v))
        (fun s ↦ ∫ t in s₀..s, ∫ u in s₀..t, κ u * Real.cosh (∫ v in s₀..u, τ v)) := rfl

private lemma intervalIntegrable_on_open_connected {I : Set ℝ} (_hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {s₀ s : ℝ}
    (hs₀ : s₀ ∈ I) (hs : s ∈ I) : IntervalIntegrable f MeasureTheory.volume s₀ s :=
  (hf.mono (hI_conn.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable

private lemma hasDerivAt_integral_of_continuousOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {s₀ s : ℝ}
    (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    HasDerivAt (fun t ↦ ∫ u in s₀..t, f u) (f s) s := by
  have hint : IntervalIntegrable f MeasureTheory.volume s₀ s :=
    intervalIntegrable_on_open_connected hI_open hI_conn hf hs₀ hs
  have hmeas : StronglyMeasurableAtFilter f (nhds s) MeasureTheory.volume :=
    hf.stronglyMeasurableAtFilter hI_open s hs
  have hcont : ContinuousAt f s := hf.continuousAt (hI_open.mem_nhds hs)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

private lemma contDiffOn_succ_of_hasDerivAt_on {I : Set ℝ} (hI : IsOpen I) {m : ℕ}
    {f f' : ℝ → ℝ} (hf : ∀ s ∈ I, HasDerivAt f (f' s) s) (hf' : ContDiffOn ℝ m f' I) :
    ContDiffOn ℝ ((m : ℕ) + 1) f I := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt, fun h ↦ ?_,
    hf'.congr fun s hs ↦ (hf s hs).deriv⟩
  simp at h

/-- When $\kappa$ is $C^1$ and strictly positive on an open connected interval $I$ containing $s_0$,
and $\tau$ is continuous on $I$, `intrinsicSpacelikeCurve s₀ κ τ` is $C^3$ on $I$. -/
theorem contDiffOn_intrinsicSpacelikeCurve {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) {κ τ : ℝ → ℝ}
    (hκ_c1 : ContDiffOn ℝ 1 κ I) (hτ_c0 : ContinuousOn τ I) :
    ContDiffOn ℝ 3 (intrinsicSpacelikeCurve s₀ κ τ) I := by
  let θ : ℝ → ℝ := fun s ↦ ∫ v in s₀..s, τ v
  have hθ_deriv : ∀ s ∈ I, HasDerivAt θ (τ s) s :=
    fun s hs ↦ hasDerivAt_integral_of_continuousOn hI_open hI_conn hτ_c0 hs₀ hs
  have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ_deriv s hs).continuousAt.continuousWithinAt
  let gy : ℝ → ℝ := fun s ↦ -(κ s * Real.sinh (θ s))
  let gz : ℝ → ℝ := fun s ↦ κ s * Real.cosh (θ s)
  have hκ_c0 : ContinuousOn κ I := hκ_c1.continuousOn
  have hsy_c0 : ContinuousOn (fun u ↦ κ u * Real.sinh (θ u)) I :=
    hκ_c0.mul (Real.continuous_sinh.comp_continuousOn hθ_cont)
  have hgz_c0 : ContinuousOn gz I :=
    hκ_c0.mul (Real.continuous_cosh.comp_continuousOn hθ_cont)
  have hθ_c1 : ContDiffOn ℝ 1 θ I :=
    contDiffOn_succ_of_hasDerivAt_on hI_open hθ_deriv (contDiffOn_zero.mpr hτ_c0)
  have hgy_c1 : ContDiffOn ℝ 1 gy I :=
    (hκ_c1.mul (Real.contDiff_sinh.comp_contDiffOn hθ_c1)).neg
  have hgz_c1 : ContDiffOn ℝ 1 gz I :=
    hκ_c1.mul (Real.contDiff_cosh.comp_contDiffOn hθ_c1)
  let fy : ℝ → ℝ := fun s ↦ -∫ u in s₀..s, κ u * Real.sinh (θ u)
  let fz : ℝ → ℝ := fun s ↦ ∫ u in s₀..s, κ u * Real.cosh (θ u)
  have hfy_deriv : ∀ s ∈ I, HasDerivAt fy (gy s) s := fun s hs ↦
    (hasDerivAt_integral_of_continuousOn hI_open hI_conn hsy_c0 hs₀ hs).neg
  have hfz_deriv : ∀ s ∈ I, HasDerivAt fz (gz s) s := fun s hs ↦
    hasDerivAt_integral_of_continuousOn hI_open hI_conn hgz_c0 hs₀ hs
  have hfy_c2 : ContDiffOn ℝ 2 fy I :=
    contDiffOn_succ_of_hasDerivAt_on hI_open hfy_deriv hgy_c1
  have hfz_c2 : ContDiffOn ℝ 2 fz I :=
    contDiffOn_succ_of_hasDerivAt_on hI_open hfz_deriv hgz_c1
  have hy_deriv : ∀ s ∈ I,
      HasDerivAt (fun t ↦ -∫ u in s₀..t, ∫ v in s₀..u, κ v * Real.sinh (θ v)) (fy s) s := by
    intro s hs
    have hf_cont : ContinuousOn (fun u ↦ ∫ v in s₀..u, κ v * Real.sinh (θ v)) I :=
      fun u hu ↦
        (hasDerivAt_integral_of_continuousOn hI_open hI_conn hsy_c0 hs₀ hu).continuousAt
          |>.continuousWithinAt
    exact (hasDerivAt_integral_of_continuousOn hI_open hI_conn hf_cont hs₀ hs).neg
  have hz_deriv : ∀ s ∈ I,
      HasDerivAt (fun t ↦ ∫ u in s₀..t, ∫ v in s₀..u, κ v * Real.cosh (θ v)) (fz s) s := by
    intro s hs
    have hf_cont : ContinuousOn fz I :=
      fun u hu ↦ (hfz_deriv u hu).continuousAt.continuousWithinAt
    exact hasDerivAt_integral_of_continuousOn hI_open hI_conn hf_cont hs₀ hs
  rw [intrinsicSpacelikeCurve_def, contDiffOn_arcCurve_iff]
  exact ⟨contDiffOn_succ_of_hasDerivAt_on hI_open hy_deriv hfy_c2,
    contDiffOn_succ_of_hasDerivAt_on hI_open hz_deriv hfz_c2⟩

/-- Intrinsic reconstruction invariants on an open connected interval $I$ containing $s_0$:
`intrinsicSpacelikeCurve s₀ κ τ` is arc-length parameterized, spacelike, has curvature $\kappa$,
torsion $\tau$, and the exact Frenet frame $(T, N, B)$. -/
theorem intrinsicSpacelikeCurve_invariants {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) {κ τ : ℝ → ℝ}
    (hκ_c1 : ContDiffOn ℝ 1 κ I) (hκ_pos : ∀ s ∈ I, 0 < κ s) (hτ_c0 : ContinuousOn τ I) :
    IsPGArcLengthOn I (intrinsicSpacelikeCurve s₀ κ τ) ∧
      IsPGSpacelikeOn I (intrinsicSpacelikeCurve s₀ κ τ) ∧
      (∀ s ∈ I, pgCurvature (intrinsicSpacelikeCurve s₀ κ τ) s = κ s) ∧
      (∀ s ∈ I, pgTorsion (intrinsicSpacelikeCurve s₀ κ τ) s = τ s) ∧
      (∀ s ∈ I, pgFrenetTangent (intrinsicSpacelikeCurve s₀ κ τ) s =
        vec3 1 (-∫ u in s₀..s, κ u * Real.sinh (∫ v in s₀..u, τ v))
          (∫ u in s₀..s, κ u * Real.cosh (∫ v in s₀..u, τ v))) ∧
      (∀ s ∈ I, pgFrenetNormal (intrinsicSpacelikeCurve s₀ κ τ) s =
        vec3 0 (-Real.sinh (∫ v in s₀..s, τ v)) (Real.cosh (∫ v in s₀..s, τ v))) ∧
      (∀ s ∈ I, pgFrenetBinormal (intrinsicSpacelikeCurve s₀ κ τ) s =
        vec3 0 (-Real.cosh (∫ v in s₀..s, τ v)) (Real.sinh (∫ v in s₀..s, τ v))) := by
  let θ : ℝ → ℝ := fun s ↦ ∫ v in s₀..s, τ v
  let y : ℝ → ℝ := fun s ↦ -∫ t in s₀..s, ∫ u in s₀..t, κ u * Real.sinh (θ u)
  let z : ℝ → ℝ := fun s ↦ ∫ t in s₀..s, ∫ u in s₀..t, κ u * Real.cosh (θ u)
  have hθ_deriv : ∀ s ∈ I, HasDerivAt θ (τ s) s :=
    fun s hs ↦ hasDerivAt_integral_of_continuousOn hI_open hI_conn hτ_c0 hs₀ hs
  have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ_deriv s hs).continuousAt.continuousWithinAt
  have hκ_c0 : ContinuousOn κ I := hκ_c1.continuousOn
  have hsy_cont : ContinuousOn (fun u ↦ κ u * Real.sinh (θ u)) I :=
    hκ_c0.mul (Real.continuous_sinh.comp_continuousOn hθ_cont)
  have hcz_cont : ContinuousOn (fun u ↦ κ u * Real.cosh (θ u)) I :=
    hκ_c0.mul (Real.continuous_cosh.comp_continuousOn hθ_cont)
  have hy1_deriv : ∀ s ∈ I, HasDerivAt (fun t ↦ ∫ u in s₀..t, κ u * Real.sinh (θ u))
      (κ s * Real.sinh (θ s)) s :=
    fun s hs ↦ hasDerivAt_integral_of_continuousOn hI_open hI_conn hsy_cont hs₀ hs
  have hz1_deriv : ∀ s ∈ I, HasDerivAt (fun t ↦ ∫ u in s₀..t, κ u * Real.cosh (θ u))
      (κ s * Real.cosh (θ s)) s :=
    fun s hs ↦ hasDerivAt_integral_of_continuousOn hI_open hI_conn hcz_cont hs₀ hs
  have hy_deriv : ∀ s ∈ I, HasDerivAt y (-∫ u in s₀..s, κ u * Real.sinh (θ u)) s := fun s hs ↦ by
    have hcont : ContinuousOn (fun t ↦ ∫ u in s₀..t, κ u * Real.sinh (θ u)) I :=
      fun t ht ↦ (hy1_deriv t ht).continuousAt.continuousWithinAt
    exact (hasDerivAt_integral_of_continuousOn hI_open hI_conn hcont hs₀ hs).neg
  have hz_deriv : ∀ s ∈ I, HasDerivAt z (∫ u in s₀..s, κ u * Real.cosh (θ u)) s := fun s hs ↦ by
    have hcont : ContinuousOn (fun t ↦ ∫ u in s₀..t, κ u * Real.cosh (θ u)) I :=
      fun t ht ↦ (hz1_deriv t ht).continuousAt.continuousWithinAt
    exact hasDerivAt_integral_of_continuousOn hI_open hI_conn hcont hs₀ hs
  have hdy : ∀ s ∈ I, deriv y s = -∫ u in s₀..s, κ u * Real.sinh (θ u) :=
    fun s hs ↦ (hy_deriv s hs).deriv
  have hdz : ∀ s ∈ I, deriv z s = ∫ u in s₀..s, κ u * Real.cosh (θ u) :=
    fun s hs ↦ (hz_deriv s hs).deriv
  have hddy_has : ∀ s ∈ I, HasDerivAt (deriv y) (-(κ s * Real.sinh (θ s))) s := fun s hs ↦ by
    have hEv : deriv y =ᶠ[nhds s] fun t ↦ -∫ u in s₀..t, κ u * Real.sinh (θ u) := by
      filter_upwards [hI_open.mem_nhds hs] with t ht
      exact hdy t ht
    exact ((hy1_deriv s hs).neg).congr_of_eventuallyEq hEv
  have hddz_has : ∀ s ∈ I, HasDerivAt (deriv z) (κ s * Real.cosh (θ s)) s := fun s hs ↦ by
    have hEv : deriv z =ᶠ[nhds s] fun t ↦ ∫ u in s₀..t, κ u * Real.cosh (θ u) := by
      filter_upwards [hI_open.mem_nhds hs] with t ht
      exact hdz t ht
    exact (hz1_deriv s hs).congr_of_eventuallyEq hEv
  have hddy : ∀ s ∈ I, deriv (deriv y) s = -(κ s * Real.sinh (θ s)) :=
    fun s hs ↦ (hddy_has s hs).deriv
  have hddz : ∀ s ∈ I, deriv (deriv z) s = κ s * Real.cosh (θ s) :=
    fun s hs ↦ (hddz_has s hs).deriv
  have hdddy_has : ∀ s ∈ I, HasDerivAt (deriv (deriv y))
      (-(deriv κ s * Real.sinh (θ s) + κ s * (Real.cosh (θ s) * τ s))) s := fun s hs ↦ by
    have hEv : deriv (deriv y) =ᶠ[nhds s] fun t ↦ -(κ t * Real.sinh (θ t)) := by
      filter_upwards [hI_open.mem_nhds hs] with t ht
      exact hddy t ht
    have hκd := hasDerivAt_of_contDiffOn_one hI_open hκ_c1 hs
    have hsh := (Real.hasDerivAt_sinh (θ s)).comp s (hθ_deriv s hs)
    exact ((hκd.mul hsh).neg).congr_of_eventuallyEq hEv
  have hdddz_has : ∀ s ∈ I, HasDerivAt (deriv (deriv z))
      (deriv κ s * Real.cosh (θ s) + κ s * (Real.sinh (θ s) * τ s)) s := fun s hs ↦ by
    have hEv : deriv (deriv z) =ᶠ[nhds s] fun t ↦ κ t * Real.cosh (θ t) := by
      filter_upwards [hI_open.mem_nhds hs] with t ht
      exact hddz t ht
    have hκd := hasDerivAt_of_contDiffOn_one hI_open hκ_c1 hs
    have hch := (Real.hasDerivAt_cosh (θ s)).comp s (hθ_deriv s hs)
    exact (hκd.mul hch).congr_of_eventuallyEq hEv
  have hdddy : ∀ s ∈ I, deriv (deriv (deriv y)) s =
      -(deriv κ s * Real.sinh (θ s) + κ s * (Real.cosh (θ s) * τ s)) :=
    fun s hs ↦ (hdddy_has s hs).deriv
  have hdddz : ∀ s ∈ I, deriv (deriv (deriv z)) s =
      deriv κ s * Real.cosh (θ s) + κ s * (Real.sinh (θ s) * τ s) :=
    fun s hs ↦ (hdddz_has s hs).deriv
  have hc3 : ContDiffOn ℝ 3 (arcCurve y z) I :=
    contDiffOn_intrinsicSpacelikeCurve hI_open hI_conn hs₀ hκ_c1 hτ_c0
  have hy3 : ContDiffOn ℝ 3 y I := (contDiffOn_arcCurve_iff.mp hc3).1
  have hz3 : ContDiffOn ℝ 3 z I := (contDiffOn_arcCurve_iff.mp hc3).2
  have hy2 : ContDiffOn ℝ 2 y I := contDiffOn_two_of_three hy3
  have hz2 : ContDiffOn ℝ 2 z I := contDiffOn_two_of_three hz3
  have hy1 : ContDiffOn ℝ 1 y I := contDiffOn_one_of_two hy2
  have hz1 : ContDiffOn ℝ 1 z I := contDiffOn_one_of_two hz2
  have hsq_diff : ∀ s ∈ I, deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 = -κ s ^ 2 := by
    intro s hs
    rw [hddy s hs, hddz s hs]
    have hch : Real.cosh (θ s) ^ 2 - Real.sinh (θ s) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    calc
      (-(κ s * Real.sinh (θ s))) ^ 2 - (κ s * Real.cosh (θ s)) ^ 2
          = -(κ s ^ 2 * (Real.cosh (θ s) ^ 2 - Real.sinh (θ s) ^ 2)) := by ring
      _ = -κ s ^ 2 := by rw [hch, mul_one]
  have hsp : ∀ s ∈ I, deriv (deriv y) s ^ 2 - deriv (deriv z) s ^ 2 < 0 := by
    intro s hs
    rw [hsq_diff s hs]
    exact neg_lt_zero.mpr (sq_pos_of_pos (hκ_pos s hs))
  have hα_eq : intrinsicSpacelikeCurve s₀ κ τ = arcCurve y z := rfl
  rw [hα_eq]
  refine ⟨isPGArcLengthOn_arcCurve I y z, ⟨contDiffOn_two_of_three hc3,
    isPGAdmissibleOn_arcCurve hI_open hy1 hz1, fun s hs ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deriv_deriv_arcCurve_on hI_open hy2 hz2 hs, vec3_one, vec3_two]
    exact hsp s hs
  · intro s hs
    rw [pgCurvature_arcCurve_of_spacelike hI_open hy2 hz2 hs (hsp s hs),
      show deriv (deriv z) s ^ 2 - deriv (deriv y) s ^ 2 = κ s ^ 2 by linarith [hsq_diff s hs],
      Real.sqrt_sq (hκ_pos s hs).le]
  · intro s hs
    rw [pgTorsion_arcCurve hI_open hy3 hz3 hs, abs_of_neg (hsp s hs), hddy s hs, hddz s hs,
      hdddy s hs, hdddz s hs]
    have hch : Real.cosh (θ s) ^ 2 - Real.sinh (θ s) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hnum :
        -(κ s * Real.sinh (θ s)) * (deriv κ s * Real.cosh (θ s) + κ s * (Real.sinh (θ s) * τ s)) -
          -(deriv κ s * Real.sinh (θ s) + κ s * (Real.cosh (θ s) * τ s)) * (κ s * Real.cosh (θ s)) =
          κ s ^ 2 * τ s * (Real.cosh (θ s) ^ 2 - Real.sinh (θ s) ^ 2) := by ring
    have hden : -((-(κ s * Real.sinh (θ s))) ^ 2 - (κ s * Real.cosh (θ s)) ^ 2) =
        κ s ^ 2 * (Real.cosh (θ s) ^ 2 - Real.sinh (θ s) ^ 2) := by ring
    rw [hnum, hden, hch, mul_one]
    have hκ0 : κ s ≠ 0 := (hκ_pos s hs).ne'
    field_simp [hκ0]
  · intro s hs
    rw [pgFrenetTangent_arcCurve hI_open hy1 hz1 hs, hdy s hs, hdz s hs]
  · intro s hs
    have hκeq : pgCurvature (arcCurve y z) s = κ s := by
      rw [pgCurvature_arcCurve_of_spacelike hI_open hy2 hz2 hs (hsp s hs),
        show deriv (deriv z) s ^ 2 - deriv (deriv y) s ^ 2 = κ s ^ 2 by linarith [hsq_diff s hs],
        Real.sqrt_sq (hκ_pos s hs).le]
    rw [pgFrenetNormal_arcCurve hI_open hy2 hz2 hs, hκeq, hddy s hs, hddz s hs, vec3_smul]
    have hκ0 : κ s ≠ 0 := (hκ_pos s hs).ne'
    ext i
    fin_cases i <;> simp [hκ0, θ]
  · intro s hs
    have hκeq : pgCurvature (arcCurve y z) s = κ s := by
      rw [pgCurvature_arcCurve_of_spacelike hI_open hy2 hz2 hs (hsp s hs),
        show deriv (deriv z) s ^ 2 - deriv (deriv y) s ^ 2 = κ s ^ 2 by linarith [hsq_diff s hs],
        Real.sqrt_sq (hκ_pos s hs).le]
    have heps : pgCausalSign (arcCurve y z) s = -1 :=
      pgCausalSign_arcCurve_of_spacelike hI_open hy2 hz2 hs (hsp s hs)
    rw [pgFrenetBinormal_arcCurve hI_open hy2 hz2 hs, hκeq, heps, hddy s hs, hddz s hs, vec3_smul]
    have hκ0 : κ s ≠ 0 := (hκ_pos s hs).ne'
    ext i
    fin_cases i <;> simp [hκ0, θ]

end IntrinsicReconstruction

section SpheresLinesAndWitnesses

/-- The *pseudo-Galilean sphere* $S^2_\varepsilon(c, r) := \{u \in \mathbb{G}_3^1 \mid
g(u - c, u - c) = \varepsilon r^2\}$ ($\varepsilon = +1$ or $-1$). -/
@[expose]
def pgSphere (ε : ℝ) (c : Fin 3 → ℝ) (r : ℝ) : Set (Fin 3 → ℝ) :=
  {u : Fin 3 → ℝ | pgInner (u - c) (u - c) = ε * r ^ 2}

lemma pgSphere_def (ε : ℝ) (c : Fin 3 → ℝ) (r : ℝ) :
    pgSphere ε c r = {u : Fin 3 → ℝ | pgInner (u - c) (u - c) = ε * r ^ 2} := rfl

@[simp, grind =]
lemma mem_pgSphere_iff (ε : ℝ) (c : Fin 3 → ℝ) (r : ℝ) (u : Fin 3 → ℝ) :
    u ∈ pgSphere ε c r ↔ pgInner (u - c) (u - c) = ε * r ^ 2 := Iff.rfl

/-- Every non-isotropic straight line $l_{a_1, b_1, a_2, b_2}$ has identically zero pseudo-Galilean
curvature. -/
@[simp, grind =]
theorem pgCurvature_nonIsotropicLine (a₁ b₁ a₂ b₂ s : ℝ) :
    pgCurvature (nonIsotropicLine a₁ b₁ a₂ b₂) s = 0 := by
  have hy : ContDiffOn ℝ 2 (fun t ↦ a₁ * t + b₁) Set.univ :=
    ((contDiff_const.mul contDiff_fun_id).add contDiff_const).contDiffOn
  have hz : ContDiffOn ℝ 2 (fun t ↦ a₂ * t + b₂) Set.univ :=
    ((contDiff_const.mul contDiff_fun_id).add contDiff_const).contDiffOn
  rw [nonIsotropicLine_def, pgCurvature_arcCurve isOpen_univ hy hz (Set.mem_univ s)]
  have hd : ∀ a b : ℝ, deriv (deriv (fun t ↦ a * t + b)) s = 0 := fun a b ↦ by
    have h1 : deriv (fun t : ℝ ↦ a * t + b) = fun _ ↦ a :=
      funext fun t ↦ ((((hasDerivAt_id t).const_mul a).add_const b).congr_deriv (mul_one a)).deriv
    rw [h1, deriv_const]
  rw [hd, hd]
  simp

/-- No admissible curve on a nonempty open subset $I \subseteq \mathbb{R}$ can lie inside a
pseudo-Galilean sphere $S^2_\varepsilon(c, r)$. -/
theorem not_mem_pgSphere_of_isPGAdmissibleOn {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    {α : ℝ → Fin 3 → ℝ} (hα : IsPGAdmissibleOn I α) (ε : ℝ) (c : Fin 3 → ℝ) (r : ℝ) :
    ¬ (∀ s ∈ I, α s ∈ pgSphere ε c r) := by
  intro hmem
  rcases hIne with ⟨s₀, hs₀⟩
  let f : ℝ → ℝ := fun t ↦ α t 0 - c 0
  have hf_deriv : HasDerivAt f (deriv α s₀ 0) s₀ := by
    have ha : HasDerivAt α (deriv α s₀) s₀ :=
      (hα.1.differentiableAt (hI.mem_nhds hs₀)).hasDerivAt
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
      |>.comp_hasDerivAt s₀ ha).sub_const (c 0)
  have hne0 : deriv α s₀ 0 ≠ 0 := hα.2 s₀ hs₀
  let h : ℝ → ℝ := fun t ↦ f t * (f t ^ 2 - ε * r ^ 2)
  have hh_zero : ∀ t ∈ I, h t = 0 := by
    intro t ht
    have hsp := hmem t ht
    rw [mem_pgSphere_iff] at hsp
    by_cases hft : f t = 0
    · simp [h, hft]
    · have h0 : (α t - c) 0 ≠ 0 := hft
      rw [pgInner_of_nonIsotropic_left h0] at hsp
      have hsq : f t ^ 2 = ε * r ^ 2 := by simpa [f, sq] using hsp
      simp [h, hsq]
  have hh_ev : h =ᶠ[nhds s₀] 0 := by
    filter_upwards [hI.mem_nhds hs₀] with t ht
    exact hh_zero t ht
  have hh_d0 : HasDerivAt h 0 s₀ := (hasDerivAt_const s₀ 0).congr_of_eventuallyEq hh_ev
  have hh_d1 : HasDerivAt h ((3 * f s₀ ^ 2 - ε * r ^ 2) * deriv α s₀ 0) s₀ := by
    have hp : HasDerivAt (fun t ↦ f t ^ 2 - ε * r ^ 2) (2 * f s₀ ^ (2 - 1) * deriv α s₀ 0) s₀ :=
      (hf_deriv.pow 2).sub_const _
    refine (hf_deriv.mul hp).congr_deriv ?_
    ring
  have hcoeff : (3 * f s₀ ^ 2 - ε * r ^ 2) * deriv α s₀ 0 = 0 := hh_d1.unique hh_d0
  have h3 : 3 * f s₀ ^ 2 = ε * r ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hne0)
  have hs0_eq := hh_zero s₀ hs₀
  dsimp only [h] at hs0_eq
  rw [← h3] at hs0_eq
  have hf0 : f s₀ = 0 := by
    have : f s₀ ^ 3 = 0 := by nlinarith
    exact eq_zero_of_pow_eq_zero this
  have her : ε * r ^ 2 = 0 := by rw [← h3, hf0]; norm_num
  have hf_ev : f =ᶠ[nhds s₀] 0 := by
    filter_upwards [hI.mem_nhds hs₀] with t ht
    have ht_eq := hh_zero t ht
    dsimp only [h] at ht_eq
    rw [her, sub_zero] at ht_eq
    exact eq_zero_of_pow_eq_zero (by linarith : f t ^ 3 = 0)
  have hf_d0 : HasDerivAt f 0 s₀ := (hasDerivAt_const s₀ 0).congr_of_eventuallyEq hf_ev
  exact hne0 (hf_deriv.unique hf_d0)

/-- Concrete spacelike curve witness $\alpha(s) = (s, -\sinh s, \cosh s)$ with $\kappa \equiv 1$
and $\tau \equiv 1$. -/
theorem exists_isPGSpacelikeOn :
    ∃ α : ℝ → Fin 3 → ℝ, IsPGSpacelikeOn Set.univ α ∧ ∀ s : ℝ, pgCurvature α s = 1 := by
  refine ⟨arcCurve (fun s ↦ -Real.sinh s) Real.cosh, ?_, ?_⟩
  · have hy : ContDiffOn ℝ 2 (fun s ↦ -Real.sinh s) Set.univ :=
      Real.contDiff_sinh.neg.contDiffOn
    have hz : ContDiffOn ℝ 2 Real.cosh Set.univ := Real.contDiff_cosh.contDiffOn
    refine ⟨contDiffOn_arcCurve_iff.mpr ⟨hy, hz⟩,
      isPGAdmissibleOn_arcCurve isOpen_univ hy.of_succ
        (hz.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)),
      fun s _ ↦ ?_⟩
    rw [deriv_deriv_arcCurve_on isOpen_univ hy hz (Set.mem_univ s), vec3_one, vec3_two]
    have h1 : deriv (fun t ↦ -Real.sinh t) = fun t ↦ -Real.cosh t :=
      funext fun t ↦ (Real.hasDerivAt_sinh t).neg.deriv
    have h2 : deriv (deriv (fun t ↦ -Real.sinh t)) s = -Real.sinh s := by
      rw [h1]
      exact (Real.hasDerivAt_cosh s).neg.deriv
    have h3 : deriv Real.cosh = Real.sinh := funext fun t ↦ (Real.hasDerivAt_cosh t).deriv
    have h4 : deriv (deriv Real.cosh) s = Real.cosh s := by
      rw [h3]
      exact (Real.hasDerivAt_sinh s).deriv
    rw [h2, h4]
    have hch := Real.cosh_sq_sub_sinh_sq s
    linarith [show (-Real.sinh s) ^ 2 - Real.cosh s ^ 2 = -(Real.cosh s ^ 2 - Real.sinh s ^ 2)
      by ring]
  · intro s
    have hy : ContDiffOn ℝ 2 (fun s ↦ -Real.sinh s) Set.univ :=
      Real.contDiff_sinh.neg.contDiffOn
    have hz : ContDiffOn ℝ 2 Real.cosh Set.univ := Real.contDiff_cosh.contDiffOn
    rw [pgCurvature_arcCurve isOpen_univ hy hz (Set.mem_univ s)]
    have h1 : deriv (fun t ↦ -Real.sinh t) = fun t ↦ -Real.cosh t :=
      funext fun t ↦ (Real.hasDerivAt_sinh t).neg.deriv
    have h2 : deriv (deriv (fun t ↦ -Real.sinh t)) s = -Real.sinh s := by
      rw [h1]
      exact (Real.hasDerivAt_cosh s).neg.deriv
    have h3 : deriv Real.cosh = Real.sinh := funext fun t ↦ (Real.hasDerivAt_cosh t).deriv
    have h4 : deriv (deriv Real.cosh) s = Real.cosh s := by
      rw [h3]
      exact (Real.hasDerivAt_sinh s).deriv
    rw [h2, h4]
    have hch := Real.cosh_sq_sub_sinh_sq s
    have hsq : (-Real.sinh s) ^ 2 - Real.cosh s ^ 2 = -1 := by linarith
    rw [hsq]
    norm_num

/-- Null-acceleration curve witness $\beta(s) = (s, s^2 / 2, s^2 / 2)$ having $\ddot{\beta}(s) =
(0, 1, 1) \neq 0$ yet identically zero pseudo-Galilean curvature. -/
theorem nullAccelCurve_pgCurvature_eq_zero (s : ℝ) :
    pgCurvature (arcCurve (fun t ↦ t ^ 2 / 2) (fun t ↦ t ^ 2 / 2)) s = 0 := by
  have hy : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2 / 2) Set.univ :=
    ((contDiff_id.pow 2).div_const 2).contDiffOn
  rw [pgCurvature_arcCurve isOpen_univ hy hy (Set.mem_univ s)]
  simp

end SpheresLinesAndWitnesses

end PaperLib.PseudoGalileanSpace
