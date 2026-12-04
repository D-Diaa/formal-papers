/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.DamekRicci.Group
public import PaperLib.Geometry.Riemannian.CartanHadamard

/-!
# Koszul Connection and Nonpositive Sectional Curvature on Damek–Ricci Spaces

Explicit algebraic formulas for the left-invariant Levi-Civita connection and Riemann sectional
curvature on a Damek–Ricci space $S = N \rtimes A$ (`PaperLib.Geometry.DamekRicci L`) associated to
an $H$-type Lie algebra $\mathfrak{n} = \mathfrak{v} \oplus \mathfrak{z}$:

1. **Koszul Levi-Civita connection** (`damekRicciLeviCivita`, `metricLeviCivita_ofProd`,
   `apply_mulInvariantVectorField_eq`): for $u = (X + Z, \ell)$ and $v = (X' + Z', \ell')$,
   $\nabla_u v = (\tfrac{1}{2}[X, X'] - \tfrac{1}{2}\ell' X -
   \tfrac{1}{2}(J_Z X' + J_{Z'} X) - \ell' Z,\; \tfrac{1}{2}\langle X, X'\rangle +
   \langle Z, Z'\rangle)$.
2. **Exact sectional curvature numerator** (`damekRicciSectionalNum_eq`) and **nonpositive
   sectional curvature** (`damekRicciSectionalNum_nonpos`, `instIsHadamardManifold`,
   `hasNonposSectionalCurvature`): orthogonal projection of $(X', Z')$ onto $(X, Z)$ expresses
   $K_{\mathrm{num}}(u, v)$ as a sum of nonpositive squares, proving $K \le 0$ everywhere and
   making every `DamekRicci L` a Cartan–Hadamard manifold.
3. **Curvature values and flat planes** (`sectionalCurvature_reeb_center`,
   `sectionalCurvature_reeb_v`, `sectionalCurvature_quat2_eq_zero`):
   $K((0,1),(z,0)) = -1$, $K((0,1),(x,0)) = -1/4$, and an explicit flat $2$-plane ($K = 0$) on the
   non-symmetric $7$-dimensional space `DamekRicci HTypeQuat2`.

## Main definitions

* `PaperLib.Geometry.DamekRicci.damekRicciLeviCivita`,
  `PaperLib.Geometry.DamekRicci.instIsHadamardManifold`.

## Main results

* `PaperLib.Geometry.DamekRicci.damekRicciLeviCivita_def`,
  `PaperLib.Geometry.DamekRicci.metricLeviCivita_ofProd`,
  `PaperLib.Geometry.DamekRicci.apply_mulInvariantVectorField_eq`.
* `PaperLib.Geometry.DamekRicci.damekRicciSectionalNum_eq`,
  `PaperLib.Geometry.DamekRicci.damekRicciSectionalNum_nonpos`,
  `PaperLib.Geometry.DamekRicci.hasNonposSectionalCurvature`.
* `PaperLib.Geometry.DamekRicci.sectionalCurvature_reeb_center`,
  `PaperLib.Geometry.DamekRicci.sectionalCurvature_reeb_v`,
  `PaperLib.Geometry.DamekRicci.sectionalCurvature_quat2_eq_zero`.

## References

* E. Damek, *Curvature of a semi-direct extension of a Heisenberg type nilpotent group*,
  Colloq. Math. 53 (1987), 249–253, DOI `10.4064/cm-53-2-249-253`.
* E. Damek, F. Ricci, *Harmonic analysis on solvable extensions of H-type groups*,
  J. Geom. Anal. 2 (1992), 213–248, DOI `10.1007/bf02921294`.
* J. Berndt, F. Tricerri, L. Vanhecke, *Generalized Heisenberg Groups and Damek–Ricci Harmonic
  Spaces*, Lecture Notes in Mathematics 1598, Springer, Berlin, 1995,
  DOI `10.1007/bfb0076902`.
-/

public section

open Bundle CovariantDerivative LieAlgebra Manifold PaperLib.LieAlgebra Set TauCeti VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Geometry.DamekRicci

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Explicit Koszul Levi-Civita Connection on `DamekRicci L` -/

section LeviCivita

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Explicit algebraic Levi-Civita operator $\nabla_u v$ on $\mathfrak{s} = L \times \mathbb{R}$:
$\nabla_u v = (\tfrac{1}{2}[X, X'] - \tfrac{1}{2}\ell' X - \tfrac{1}{2}(J_Z X' + J_{Z'} X) -
\ell' Z,\; \tfrac{1}{2}\langle X, X'\rangle + \langle Z, Z'\rangle)$. -/
def damekRicciLeviCivita (u v : L × ℝ) : L × ℝ :=
  ((1 / 2 : ℝ) • ⁅vPart u.1, vPart v.1⁆ - (1 / 2 : ℝ) • (v.2 • vPart u.1) -
    (1 / 2 : ℝ) • (hTypeJ (zPart u.1) (vPart v.1) + hTypeJ (zPart v.1) (vPart u.1)) -
    v.2 • zPart u.1,
    (1 / 2 : ℝ) * ⟪vPart u.1, vPart v.1⟫ + ⟪zPart u.1, zPart v.1⟫)

theorem damekRicciLeviCivita_def (u v : L × ℝ) :
    damekRicciLeviCivita u v =
      ((1 / 2 : ℝ) • ⁅vPart u.1, vPart v.1⁆ - (1 / 2 : ℝ) • (v.2 • vPart u.1) -
        (1 / 2 : ℝ) • (hTypeJ (zPart u.1) (vPart v.1) + hTypeJ (zPart v.1) (vPart u.1)) -
        v.2 • zPart u.1,
        (1 / 2 : ℝ) * ⟪vPart u.1, vPart v.1⟫ + ⟪zPart u.1, zPart v.1⟫) := by
  unfold damekRicciLeviCivita; rfl

variable [IsHType L]

theorem vPart_damekRicciLeviCivita (u v : L × ℝ) :
    vPart (damekRicciLeviCivita u v).1 =
      -(1 / 2 : ℝ) • (v.2 • vPart u.1) -
        (1 / 2 : ℝ) • (hTypeJ (zPart u.1) (vPart v.1) + hTypeJ (zPart v.1) (vPart u.1)) := by
  have hv1 : v.2 • vPart u.1 ∈ vSubmodule L := Submodule.smul_mem _ _ (vPart_mem_vSubmodule u.1)
  have hv2 : hTypeJ (zPart u.1) (vPart v.1) + hTypeJ (zPart v.1) (vPart u.1) ∈ vSubmodule L :=
    Submodule.add_mem _ (hTypeJ_mem_vSubmodule _ _) (hTypeJ_mem_vSubmodule _ _)
  have hz : v.2 • zPart u.1 ∈ centerSubmodule L :=
    Submodule.smul_mem _ _ (zPart_mem_centerSubmodule u.1)
  rw [damekRicciLeviCivita_def]
  simp only [map_sub, map_smul, vPart_lie, smul_zero, zero_sub, vPart_of_mem_vSubmodule hv1,
    vPart_of_mem_vSubmodule hv2, vPart_of_mem_centerSubmodule hz, sub_zero, neg_smul]

theorem zPart_damekRicciLeviCivita (u v : L × ℝ) :
    zPart (damekRicciLeviCivita u v).1 =
      (1 / 2 : ℝ) • ⁅vPart u.1, vPart v.1⁆ - v.2 • zPart u.1 := by
  have hv1 : v.2 • vPart u.1 ∈ vSubmodule L := Submodule.smul_mem _ _ (vPart_mem_vSubmodule u.1)
  have hv2 : hTypeJ (zPart u.1) (vPart v.1) + hTypeJ (zPart v.1) (vPart u.1) ∈ vSubmodule L :=
    Submodule.add_mem _ (hTypeJ_mem_vSubmodule _ _) (hTypeJ_mem_vSubmodule _ _)
  have hz : v.2 • zPart u.1 ∈ centerSubmodule L :=
    Submodule.smul_mem _ _ (zPart_mem_centerSubmodule u.1)
  rw [damekRicciLeviCivita_def]
  simp only [map_sub, map_smul, zPart_lie, zPart_of_mem_vSubmodule hv1,
    zPart_of_mem_vSubmodule hv2, zPart_of_mem_centerSubmodule hz, smul_zero, sub_zero]

private theorem damekRicciLeviCivita_sub_swap (u v : L × ℝ) :
    damekRicciLeviCivita u v - damekRicciLeviCivita v u =
      (ofProd L).symm ⁅(ofProd L u : GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L)),
        (ofProd L v : GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L))⁆ := by
  rw [bracket_apply, damekRicciLeviCivita_def, damekRicciLeviCivita_def]
  ext
  · simp only [Prod.fst_sub, ← lie_skew (vPart u.1) (vPart v.1), smul_neg]
    have hcomm : hTypeJ (zPart v.1) (vPart u.1) + hTypeJ (zPart u.1) (vPart v.1) =
        hTypeJ (zPart u.1) (vPart v.1) + hTypeJ (zPart v.1) (vPart u.1) := add_comm _ _
    rw [hcomm]
    module
  · simp only [Prod.snd_sub, real_inner_comm (vPart u.1) (vPart v.1),
      real_inner_comm (zPart u.1) (zPart v.1)]
    ring

private theorem prodBilin_damekRicciLeviCivita_add (u v w : L × ℝ) :
    prodBilin L (damekRicciLeviCivita u v) w + prodBilin L v (damekRicciLeviCivita u w) = 0 := by
  rw [prodBilin_apply, prodBilin_apply, inner_eq_inner_vPart_add_inner_zPart _ w.1,
    inner_eq_inner_vPart_add_inner_zPart v.1 _, vPart_damekRicciLeviCivita,
    zPart_damekRicciLeviCivita, vPart_damekRicciLeviCivita, zPart_damekRicciLeviCivita]
  set X := vPart u.1; set Z := zPart u.1
  set X' := vPart v.1; set Z' := zPart v.1
  set X'' := vPart w.1; set Z'' := zPart w.1
  have hX : X ∈ vSubmodule L := vPart_mem_vSubmodule u.1
  have hX' : X' ∈ vSubmodule L := vPart_mem_vSubmodule v.1
  have hZ' : Z' ∈ centerSubmodule L := zPart_mem_centerSubmodule v.1
  have hX'' : X'' ∈ vSubmodule L := vPart_mem_vSubmodule w.1
  have hZ'' : Z'' ∈ centerSubmodule L := zPart_mem_centerSubmodule w.1
  have hJ1 : ⟪hTypeJ Z X', X''⟫ + ⟪X', hTypeJ Z X''⟫ = 0 := by
    rw [hTypeJ_skew]; ring
  have hJ2 : ⟪hTypeJ Z' X, X''⟫ = ⟪Z', ⁅X, X''⁆⟫ := inner_hTypeJ_of_mem hZ' hX hX''
  have hJ3 : ⟪X', hTypeJ Z'' X⟫ = ⟪Z'', ⁅X, X'⁆⟫ := by
    rw [real_inner_comm, inner_hTypeJ_of_mem hZ'' hX hX']
  simp only [damekRicciLeviCivita_def, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  dsimp only [X, Z, X', Z', X'', Z''] at hJ1 hJ2 hJ3 ⊢
  rw [hJ2, hJ3, real_inner_comm ⁅vPart u.1, vPart v.1⁆ (zPart w.1),
    real_inner_comm (vPart v.1) (vPart u.1), real_inner_comm (zPart v.1) (zPart u.1)]
  linarith [hJ1]

/-- Identification of `LieAlgebra.metricLeviCivita` on $T_1 S$ with `damekRicciLeviCivita`. -/
theorem metricLeviCivita_ofProd (u v : L × ℝ) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ))
      (G := DamekRicci L)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    LieAlgebra.metricLeviCivita (ofProd L u) (ofProd L v) =
      ofProd L (damekRicciLeviCivita u v) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  let U : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) →
      TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) →
      TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) :=
    fun a b ↦ ofProd L (damekRicciLeviCivita ((ofProd L).symm a) ((ofProd L).symm b))
  have htor : ∀ a b, U a b - U b a = ⁅a, b⁆ := by
    intro a b
    obtain ⟨u', rfl⟩ := (ofProd L).surjective a
    obtain ⟨v', rfl⟩ := (ofProd L).surjective b
    dsimp only [U]
    rw [ofProd_symm_apply, ofProd_symm_apply, ← map_sub, damekRicciLeviCivita_sub_swap]
    exact (ofProd L).apply_symm_apply _
  have hmet : ∀ a b c, ⟪U a b, c⟫ + ⟪b, U a c⟫ = 0 := by
    intro a b c
    obtain ⟨u', rfl⟩ := (ofProd L).surjective a
    obtain ⟨v', rfl⟩ := (ofProd L).surjective b
    obtain ⟨w', rfl⟩ := (ofProd L).surjective c
    dsimp only [U]
    rw [ofProd_symm_apply, ofProd_symm_apply, ofProd_symm_apply,
      inner_ofProd, inner_ofProd, ← prodBilin_apply, ← prodBilin_apply]
    exact prodBilin_damekRicciLeviCivita_add u' v' w'
  have heq := LieAlgebra.eq_metricLeviCivita_of_torsionFree_of_metricCompatible U htor hmet
    (ofProd L u) (ofProd L v)
  simpa only [U, ofProd_symm_apply] using heq.symm

/-- Action of any Levi-Civita connection on left-invariant vector fields on `DamekRicci L`:
$(\nabla_{X_u} X_v)(g) = X_{\nabla_u v}(g)$. -/
theorem apply_mulInvariantVectorField_eq
    {cov : CovariantDerivative 𝓘(ℝ, L × ℝ) (L × ℝ)
      (fun g : DamekRicci L ↦ TangentSpace 𝓘(ℝ, L × ℝ) g)}
    (hcov : cov.IsLeviCivitaConnection) (u v : L × ℝ) (g : DamekRicci L) :
    cov (mulInvariantVectorField (ofProd L v)) g (mulInvariantVectorField (ofProd L u) g) =
      mulInvariantVectorField (ofProd L (damekRicciLeviCivita u v)) g := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  rw [hcov.apply_mulInvariantVectorField_eq_metricLeviCivita inner_mulInvariantVectorField,
    metricLeviCivita_ofProd]

end LeviCivita

/-! ### 2. Sectional Curvature Numerator and Nonpositive Curvature -/

section SectionalCurvature

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] [IsHType L]

/-- Exact algebraic formula for the sectional curvature numerator
$K_{\mathrm{num}}(u, v) = \langle R(u, v) v, u \rangle$ on `DamekRicci L`
(`Curvature.tex`, Theorem `\ref{thm:damek-ricci-levi-civita-curvature}`(ii)). -/
theorem damekRicciSectionalNum_eq (u v : L × ℝ) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ))
      (G := DamekRicci L)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    let X := vPart u.1; let Z := zPart u.1; let ℓ := u.2
    let X' := vPart v.1; let Z' := zPart v.1; let ℓ' := v.2
    ⟪LieAlgebra.metricCurvature (ofProd L u) (ofProd L v) (ofProd L v), ofProd L u⟫ =
      -(1 / 4 : ℝ) * ‖ℓ • X' - ℓ' • X‖ ^ 2 -
        (1 / 4 : ℝ) * ‖ℓ • Z' - ℓ' • Z‖ ^ 2 -
        (3 / 4 : ℝ) * ‖ℓ • Z' - ℓ' • Z + ⁅X, X'⁆‖ ^ 2 -
        (1 / 4 : ℝ) * (‖X‖ ^ 2 * ‖X'‖ ^ 2 - ⟪X, X'⟫ ^ 2) -
        (‖Z‖ ^ 2 * ‖Z'‖ ^ 2 - ⟪Z, Z'⟫ ^ 2) -
        (1 / 4 : ℝ) * ‖X‖ ^ 2 * ‖Z'‖ ^ 2 -
        (1 / 4 : ℝ) * ‖X'‖ ^ 2 * ‖Z‖ ^ 2 -
        ⟪X, X'⟫ * ⟪Z, Z'⟫ +
        (3 / 2 : ℝ) * ⟪hTypeJ Z X', hTypeJ Z' X⟫ := by
  intro _ _ _ X Z ℓ X' Z' ℓ'
  have hX : X ∈ vSubmodule L := vPart_mem_vSubmodule u.1
  have hZ : Z ∈ centerSubmodule L := zPart_mem_centerSubmodule u.1
  have hX' : X' ∈ vSubmodule L := vPart_mem_vSubmodule v.1
  have hZ' : Z' ∈ centerSubmodule L := zPart_mem_centerSubmodule v.1
  have hdecomp : ⟪LieAlgebra.metricCurvature (ofProd L u) (ofProd L v) (ofProd L v), ofProd L u⟫ =
      -⟪LieAlgebra.metricLeviCivita (ofProd L v) (ofProd L v),
          LieAlgebra.metricLeviCivita (ofProd L u) (ofProd L u)⟫ +
        ⟪LieAlgebra.metricLeviCivita (ofProd L u) (ofProd L v),
          LieAlgebra.metricLeviCivita (ofProd L v) (ofProd L u)⟫ -
        ⟪LieAlgebra.metricLeviCivita ⁅ofProd L u, ofProd L v⁆ (ofProd L v), ofProd L u⟫ := by
    rw [LieAlgebra.metricCurvature_def, inner_sub_left, inner_sub_left]
    have h1 := LieAlgebra.inner_metricLeviCivita_add (ofProd L u)
      (LieAlgebra.metricLeviCivita (ofProd L v) (ofProd L v)) (ofProd L u)
    have h2 := LieAlgebra.inner_metricLeviCivita_add (ofProd L v)
      (LieAlgebra.metricLeviCivita (ofProd L u) (ofProd L v)) (ofProd L u)
    linarith
  have hbr_eq : (⁅ofProd L u, ofProd L v⁆ : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) =
      ofProd L (⁅X, X'⁆ + (1 / 2 : ℝ) • (ℓ • X' - ℓ' • X) + (ℓ • Z' - ℓ' • Z), 0) := by
    apply (ofProd L).symm.injective
    rw [ofProd_symm_apply]
    exact bracket_apply u v
  rw [hdecomp, hbr_eq, metricLeviCivita_ofProd, metricLeviCivita_ofProd, metricLeviCivita_ofProd,
    metricLeviCivita_ofProd, metricLeviCivita_ofProd]
  let w : L × ℝ := (⁅X, X'⁆ + (1 / 2 : ℝ) • (ℓ • X' - ℓ' • X) + (ℓ • Z' - ℓ' • Z), 0)
  have hw_v : vPart w.1 = (1 / 2 : ℝ) • (ℓ • X' - ℓ' • X) := by
    have hvm : (1 / 2 : ℝ) • (ℓ • X' - ℓ' • X) ∈ vSubmodule L :=
      Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ hX') (Submodule.smul_mem _ _ hX))
    have hzm : ℓ • Z' - ℓ' • Z ∈ centerSubmodule L :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hZ') (Submodule.smul_mem _ _ hZ)
    dsimp only [w]
    rw [map_add, map_add, vPart_lie, zero_add, vPart_of_mem_vSubmodule hvm,
      vPart_of_mem_centerSubmodule hzm, add_zero]
  have hw_z : zPart w.1 = ⁅X, X'⁆ + (ℓ • Z' - ℓ' • Z) := by
    have hvm : (1 / 2 : ℝ) • (ℓ • X' - ℓ' • X) ∈ vSubmodule L :=
      Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ hX') (Submodule.smul_mem _ _ hX))
    have hzm : ℓ • Z' - ℓ' • Z ∈ centerSubmodule L :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hZ') (Submodule.smul_mem _ _ hZ)
    dsimp only [w]
    rw [map_add, map_add, zPart_lie, zPart_of_mem_vSubmodule hvm, add_zero,
      zPart_of_mem_centerSubmodule hzm]
  -- Evaluate the three inner products in `(X, X', Z, Z', ℓ, ℓ')` invariants:
  set axx := ‖X‖ ^ 2
  set ayy := ‖X'‖ ^ 2
  set axy := ⟪X, X'⟫
  set bzz := ‖Z‖ ^ 2
  set bww := ‖Z'‖ ^ 2
  set bzw := ⟪Z, Z'⟫
  set cbr := ‖⁅X, X'⁆‖ ^ 2
  set pz := ⟪Z, ⁅X, X'⁆⟫
  set pw := ⟪Z', ⁅X, X'⁆⟫
  set jcr := ⟪hTypeJ Z X', hTypeJ Z' X⟫
  have hXu : vPart u.1 = X := rfl
  have hZu : zPart u.1 = Z := rfl
  have hlu : u.2 = ℓ := rfl
  have hXv : vPart v.1 = X' := rfl
  have hZv : zPart v.1 = Z' := rfl
  have hlv : v.2 = ℓ' := rfl
  have hJz_x_x' : ⟪hTypeJ Z X, X'⟫ = pz := inner_hTypeJ_of_mem hZ hX hX'
  have hJz'_x'_x : ⟪hTypeJ Z' X', X⟫ = -pw := by
    rw [inner_hTypeJ_of_mem hZ' hX' hX, ← lie_skew X' X, inner_neg_right]
  have hJz_x'_x : ⟪hTypeJ Z X', X⟫ = -pz := by
    rw [inner_hTypeJ_of_mem hZ hX' hX, ← lie_skew X' X, inner_neg_right]
  have hJz'_x_x' : ⟪hTypeJ Z' X, X'⟫ = pw := inner_hTypeJ_of_mem hZ' hX hX'
  have hJ_swap : ⟪hTypeJ Z' X', hTypeJ Z X⟫ = 2 * bzw * axy - jcr := by
    have hs := inner_hTypeJ_add_swap hZ hZ' hX hX'
    rw [real_inner_comm (hTypeJ Z' X') (hTypeJ Z X),
      real_inner_comm (hTypeJ Z X') (hTypeJ Z' X)] at hs
    linarith
  have hJ_n1 : ⟪hTypeJ Z X', hTypeJ Z X'⟫ = bzz * ayy := by
    rw [real_inner_self_eq_norm_sq, norm_hTypeJ_of_mem hZ hX', mul_pow]
  have hJ_n2 : ⟪hTypeJ Z' X, hTypeJ Z' X⟫ = bww * axx := by
    rw [real_inner_self_eq_norm_sq, norm_hTypeJ_of_mem hZ' hX, mul_pow]
  have h_t1 : ⟪ofProd L (damekRicciLeviCivita v v), ofProd L (damekRicciLeviCivita u u)⟫ =
      (1 / 4 : ℝ) * ℓ * ℓ' * axy - (1 / 2 : ℝ) * ℓ * pw + (1 / 2 : ℝ) * ℓ' * pz +
        (2 * bzw * axy - jcr) + ℓ * ℓ' * bzw +
        ((1 / 2 : ℝ) * ayy + bww) * ((1 / 2 : ℝ) * axx + bzz) := by
    rw [inner_ofProd, inner_eq_inner_vPart_add_inner_zPart,
      vPart_damekRicciLeviCivita, vPart_damekRicciLeviCivita,
      zPart_damekRicciLeviCivita, zPart_damekRicciLeviCivita]
    simp only [damekRicciLeviCivita_def, hXu, hZu, hlu, hXv, hZv, hlv,
      lie_self, smul_zero, zero_sub]
    have htwo1 : (1 / 2 : ℝ) • (hTypeJ Z' X' + hTypeJ Z' X') = hTypeJ Z' X' := by module
    have htwo2 : (1 / 2 : ℝ) • (hTypeJ Z X + hTypeJ Z X) = hTypeJ Z X := by module
    rw [htwo1, htwo2]
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm X X', real_inner_comm Z Z', real_inner_comm (hTypeJ Z X) X',
      hJz_x_x', hJz'_x'_x, hJ_swap,
      real_inner_self_eq_norm_sq X, real_inner_self_eq_norm_sq X',
      real_inner_self_eq_norm_sq Z, real_inner_self_eq_norm_sq Z']
    ring
  have h_t2 : ⟪ofProd L (damekRicciLeviCivita u v), ofProd L (damekRicciLeviCivita v u)⟫ =
      (1 / 4 : ℝ) * ℓ * ℓ' * axy - (1 / 4 : ℝ) * ℓ' * pz + (1 / 4 : ℝ) * ℓ * pw +
        (1 / 4 : ℝ) * (bzz * ayy + 2 * jcr + bww * axx) -
        (1 / 4 : ℝ) * cbr - (1 / 2 : ℝ) * ℓ * pw + (1 / 2 : ℝ) * ℓ' * pz + ℓ * ℓ' * bzw +
        ((1 / 2 : ℝ) * axy + bzw) ^ 2 := by
    rw [inner_ofProd, inner_eq_inner_vPart_add_inner_zPart,
      vPart_damekRicciLeviCivita, vPart_damekRicciLeviCivita,
      zPart_damekRicciLeviCivita, zPart_damekRicciLeviCivita]
    simp only [damekRicciLeviCivita_def, hXu, hZu, hlu, hXv, hZv, hlv]
    have hcommJ : hTypeJ Z' X + hTypeJ Z X' = hTypeJ Z X' + hTypeJ Z' X := add_comm _ _
    have hbr_skew : ⁅X', X⁆ = -⁅X, X'⁆ := by rw [← lie_skew X' X]
    rw [hcommJ, hbr_skew]
    simp only [smul_neg, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_neg_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (hTypeJ Z X') X, hJz_x'_x,
      real_inner_comm (hTypeJ Z' X) X, inner_hTypeJ_self Z' X,
      inner_hTypeJ_self Z X', hJz'_x_x',
      real_inner_comm (hTypeJ Z X') (hTypeJ Z' X), hJ_n1, hJ_n2,
      real_inner_self_eq_norm_sq ⁅X, X'⁆,
      real_inner_comm Z' ⁅X, X'⁆, real_inner_comm X X', real_inner_comm Z Z']
    ring
  have h_t3 : ⟪ofProd L (damekRicciLeviCivita w v), ofProd L u⟫ =
      -(1 / 4 : ℝ) * ℓ' * (ℓ * axy - ℓ' * axx) +
        (1 / 2 : ℝ) * (cbr + ℓ * pw - ℓ' * pz) +
        (1 / 4 : ℝ) * ℓ * pw -
        (1 / 4 : ℝ) * ℓ' * pz -
        ℓ' * (pz + ℓ * bzw - ℓ' * bzz) +
        ((1 / 4 : ℝ) * (ℓ * ayy - ℓ' * axy) + (pw + ℓ * bww - ℓ' * bzw)) * ℓ := by
    rw [inner_ofProd, inner_eq_inner_vPart_add_inner_zPart,
      vPart_damekRicciLeviCivita, zPart_damekRicciLeviCivita]
    simp only [damekRicciLeviCivita_def, hw_v, hw_z, hXu, hZu, hlu, hXv, hZv, hlv]
    have hJwz : ⟪hTypeJ (⁅X, X'⁆ + (ℓ • Z' - ℓ' • Z)) X', X⟫ = -(cbr + ℓ * pw - ℓ' * pz) := by
      have hwm : ⁅X, X'⁆ + (ℓ • Z' - ℓ' • Z) ∈ centerSubmodule L :=
        Submodule.add_mem _ (bracket_mem_centerSubmodule X X')
          (Submodule.sub_mem _ (Submodule.smul_mem _ _ hZ') (Submodule.smul_mem _ _ hZ))
      rw [inner_hTypeJ_of_mem hwm hX' hX, ← lie_skew X' X, inner_neg_right,
        inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq ⁅X, X'⁆]
      ring
    have hJw_v : ⟪hTypeJ Z' ((1 / 2 : ℝ) • (ℓ • X' - ℓ' • X)) , X⟫ = -(1 / 2 : ℝ) * ℓ * pw := by
      rw [hTypeJ_smul_right, hTypeJ_sub_right, hTypeJ_smul_right, hTypeJ_smul_right,
        inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial, hJz'_x'_x, inner_hTypeJ_self Z' X]
      ring
    have hbr_wv : ⁅(1 / 2 : ℝ) • (ℓ • X' - ℓ' • X), X'⁆ = -((1 / 2 : ℝ) * ℓ') • ⁅X, X'⁆ := by
      simp only [smul_lie, sub_lie, lie_self, smul_zero, zero_sub]
      rw [smul_neg, smul_smul, ← neg_smul]
    rw [hbr_wv]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [hJwz, hJw_v, real_inner_comm X X', real_inner_self_eq_norm_sq X,
      real_inner_self_eq_norm_sq X', real_inner_comm Z ⁅X, X'⁆, real_inner_comm Z' ⁅X, X'⁆,
      real_inner_comm Z Z', real_inner_self_eq_norm_sq Z, real_inner_self_eq_norm_sq Z']
    ring
  have hn1 : ‖ℓ • X' - ℓ' • X‖ ^ 2 = ℓ ^ 2 * ayy - 2 * ℓ * ℓ' * axy + ℓ' ^ 2 * axx := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm X X']
    ring
  have hn2 : ‖ℓ • Z' - ℓ' • Z‖ ^ 2 = ℓ ^ 2 * bww - 2 * ℓ * ℓ' * bzw + ℓ' ^ 2 * bzz := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm Z Z']
    ring
  have hn3 : ‖ℓ • Z' - ℓ' • Z + ⁅X, X'⁆‖ ^ 2 =
      (ℓ ^ 2 * bww - 2 * ℓ * ℓ' * bzw + ℓ' ^ 2 * bzz) +
        2 * (ℓ * pw - ℓ' * pz) + cbr := by
    rw [norm_add_sq_real, hn2, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rw [h_t1, h_t2, h_t3, hn1, hn2, hn3]
  ring

/-- **Nonpositivity of the algebraic sectional curvature numerator** on `DamekRicci L`:
$\langle R(u, v) v, u \rangle \le 0$ for all $u, v \in \mathfrak{s}$
(`Curvature.tex`, Theorem `\ref{thm:damek-ricci-levi-civita-curvature}`(iii)). -/
theorem damekRicciSectionalNum_nonpos (u v : L × ℝ) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ))
      (G := DamekRicci L)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    ⟪LieAlgebra.metricCurvature (ofProd L u) (ofProd L v) (ofProd L v), ofProd L u⟫ ≤ 0 := by
  intro _ _ _
  rw [damekRicciSectionalNum_eq u v]
  set X := vPart u.1; set Z := zPart u.1; set ℓ := u.2
  set X' := vPart v.1; set Z' := zPart v.1; set ℓ' := v.2
  have hX : X ∈ vSubmodule L := vPart_mem_vSubmodule u.1
  have hZ : Z ∈ centerSubmodule L := zPart_mem_centerSubmodule u.1
  have hX' : X' ∈ vSubmodule L := vPart_mem_vSubmodule v.1
  have hZ' : Z' ∈ centerSubmodule L := zPart_mem_centerSubmodule v.1
  have h_first3 :
      -(1 / 4 : ℝ) * ‖ℓ • X' - ℓ' • X‖ ^ 2 -
        (1 / 4 : ℝ) * ‖ℓ • Z' - ℓ' • Z‖ ^ 2 -
        (3 / 4 : ℝ) * ‖ℓ • Z' - ℓ' • Z + ⁅X, X'⁆‖ ^ 2 ≤ 0 := by
    have s1 : 0 ≤ ‖ℓ • X' - ℓ' • X‖ ^ 2 := sq_nonneg _
    have s2 : 0 ≤ ‖ℓ • Z' - ℓ' • Z‖ ^ 2 := sq_nonneg _
    have s3 : 0 ≤ ‖ℓ • Z' - ℓ' • Z + ⁅X, X'⁆‖ ^ 2 := sq_nonneg _
    linarith
  suffices hrem :
      -(1 / 4 : ℝ) * (‖X‖ ^ 2 * ‖X'‖ ^ 2 - ⟪X, X'⟫ ^ 2) -
        (‖Z‖ ^ 2 * ‖Z'‖ ^ 2 - ⟪Z, Z'⟫ ^ 2) -
        (1 / 4 : ℝ) * ‖X‖ ^ 2 * ‖Z'‖ ^ 2 -
        (1 / 4 : ℝ) * ‖X'‖ ^ 2 * ‖Z‖ ^ 2 -
        ⟪X, X'⟫ * ⟪Z, Z'⟫ +
        (3 / 2 : ℝ) * ⟪hTypeJ Z X', hTypeJ Z' X⟫ ≤ 0 by linarith
  by_cases hX0 : X = 0
  · rw [hX0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, inner_zero_left, hTypeJ_zero_right, inner_zero_right, sub_zero, add_zero]
    have hcs := real_inner_mul_inner_self_le Z Z'
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    have hs1 : 0 ≤ ‖Z‖ ^ 2 * ‖Z'‖ ^ 2 - ⟪Z, Z'⟫ ^ 2 := by nlinarith [hcs]
    have hs2 : 0 ≤ ‖X'‖ ^ 2 * ‖Z‖ ^ 2 := by positivity
    linarith [hs1, hs2]
  · by_cases hZ0 : Z = 0
    · rw [hZ0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero, inner_zero_left, hTypeJ_zero_left, sub_zero, add_zero]
      have hcs := real_inner_mul_inner_self_le X X'
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
      have hs1 : 0 ≤ ‖X‖ ^ 2 * ‖X'‖ ^ 2 - ⟪X, X'⟫ ^ 2 := by nlinarith [hcs]
      have hs2 : 0 ≤ ‖X‖ ^ 2 * ‖Z'‖ ^ 2 := by positivity
      linarith [hs1, hs2]
    · have hXn_pos : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX0)
      have hZn_pos : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZ0)
      let α : ℝ := ⟪X, X'⟫ / ‖X‖ ^ 2
      let β : ℝ := ⟪Z, Z'⟫ / ‖Z‖ ^ 2
      let Xp : L := X' - α • X
      let Zp : L := Z' - β • Z
      have hXp_mem : Xp ∈ vSubmodule L := Submodule.sub_mem _ hX' (Submodule.smul_mem _ α hX)
      have hZp_mem : Zp ∈ centerSubmodule L := Submodule.sub_mem _ hZ' (Submodule.smul_mem _ β hZ)
      have hX_split : X' = α • X + Xp := by simp [Xp]
      have hZ_split : Z' = β • Z + Zp := by simp [Zp]
      have h_ax : ⟪X, X'⟫ = α * ‖X‖ ^ 2 := by dsimp [α]; exact (div_mul_cancel₀ _ hXn_pos.ne').symm
      have h_bz : ⟪Z, Z'⟫ = β * ‖Z‖ ^ 2 := by dsimp [β]; exact (div_mul_cancel₀ _ hZn_pos.ne').symm
      have hXp_orth : ⟪X, Xp⟫ = 0 := by
        dsimp [Xp]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h_ax]
        ring
      have hZp_orth : ⟪Z, Zp⟫ = 0 := by
        dsimp [Zp]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h_bz]
        ring
      have hX'_norm : ‖X'‖ ^ 2 = α ^ 2 * ‖X‖ ^ 2 + ‖Xp‖ ^ 2 := by
        conv_lhs => rw [hX_split]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left, hXp_orth]
        ring
      have hZ'_norm : ‖Z'‖ ^ 2 = β ^ 2 * ‖Z‖ ^ 2 + ‖Zp‖ ^ 2 := by
        conv_lhs => rw [hZ_split]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left, hZp_orth]
        ring
      have hJ_expand : ⟪hTypeJ Z X', hTypeJ Z' X⟫ =
          α * β * ‖X‖ ^ 2 * ‖Z‖ ^ 2 + ⟪hTypeJ Z Xp, hTypeJ Zp X⟫ := by
        conv_lhs => rw [hX_split, hZ_split]
        rw [hTypeJ_add_right, hTypeJ_smul_right, hTypeJ_add_left, hTypeJ_smul_left]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq (hTypeJ Z X), norm_hTypeJ_of_mem hZ hX, mul_pow,
          inner_hTypeJ_hTypeJ_left hZ hZp_mem hX, hZp_orth,
          inner_hTypeJ_hTypeJ_right hZ hXp_mem hX, real_inner_comm X Xp, hXp_orth]
        ring
      have hJ_le : ⟪hTypeJ Z Xp, hTypeJ Zp X⟫ ≤ ‖X‖ * ‖Z‖ * ‖Xp‖ * ‖Zp‖ := by
        calc ⟪hTypeJ Z Xp, hTypeJ Zp X⟫
            ≤ ‖hTypeJ Z Xp‖ * ‖hTypeJ Zp X‖ := real_inner_le_norm _ _
          _ = (‖Z‖ * ‖Xp‖) * (‖Zp‖ * ‖X‖) := by
              rw [norm_hTypeJ_of_mem hZ hXp_mem, norm_hTypeJ_of_mem hZp_mem hX]
          _ = ‖X‖ * ‖Z‖ * ‖Xp‖ * ‖Zp‖ := by ring
      rw [hX'_norm, hZ'_norm, h_ax, h_bz, hJ_expand]
      have hsq1 : 0 ≤ (α - β) ^ 2 * ‖X‖ ^ 2 * ‖Z‖ ^ 2 := by positivity
      have hsq2 : 0 ≤ ((1 / 2 : ℝ) * ‖X‖ * ‖Xp‖ - ‖Z‖ * ‖Zp‖) ^ 2 := sq_nonneg _
      have hsq3 : 0 ≤ (‖X‖ * ‖Zp‖ - ‖Xp‖ * ‖Z‖) ^ 2 := sq_nonneg _
      have hpoly :
          -(1 / 4 : ℝ) * (‖X‖ ^ 2 * (α ^ 2 * ‖X‖ ^ 2 + ‖Xp‖ ^ 2) - (α * ‖X‖ ^ 2) ^ 2) -
            (‖Z‖ ^ 2 * (β ^ 2 * ‖Z‖ ^ 2 + ‖Zp‖ ^ 2) - (β * ‖Z‖ ^ 2) ^ 2) -
            (1 / 4 : ℝ) * ‖X‖ ^ 2 * (β ^ 2 * ‖Z‖ ^ 2 + ‖Zp‖ ^ 2) -
            (1 / 4 : ℝ) * (α ^ 2 * ‖X‖ ^ 2 + ‖Xp‖ ^ 2) * ‖Z‖ ^ 2 -
            α * ‖X‖ ^ 2 * (β * ‖Z‖ ^ 2) +
            (3 / 2 : ℝ) * (α * β * ‖X‖ ^ 2 * ‖Z‖ ^ 2 + ‖X‖ * ‖Z‖ * ‖Xp‖ * ‖Zp‖) =
          -(1 / 4 : ℝ) * ((α - β) ^ 2 * ‖X‖ ^ 2 * ‖Z‖ ^ 2) -
            ((1 / 2 : ℝ) * ‖X‖ * ‖Xp‖ - ‖Z‖ * ‖Zp‖) ^ 2 -
            (1 / 4 : ℝ) * (‖X‖ * ‖Zp‖ - ‖Xp‖ * ‖Z‖) ^ 2 := by
        ring
      linarith [hsq1, hsq2, hsq3, hpoly, hJ_le]

/-- **Every Damek–Ricci space is a Hadamard manifold** (`Manifold.IsHadamardManifold`): a complete,
connected, simply connected, boundaryless smooth Riemannian manifold of nonpositive sectional
curvature everywhere. -/
instance instIsHadamardManifold :
    Manifold.IsHadamardManifold 𝓘(ℝ, L × ℝ) (DamekRicci L) where
  nonpos_sectionalCurvature p u v := by
    obtain ⟨a, rfl⟩ := exists_mulInvariantVectorField_eq u
    obtain ⟨b, rfl⟩ := exists_mulInvariantVectorField_eq v
    obtain ⟨u₀, rfl⟩ := (ofProd L).surjective a
    obtain ⟨v₀, rfl⟩ := (ofProd L).surjective b
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ))
      (G := DamekRicci L)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    have hlc :=
      isLeviCivitaConnection_leviCivitaConnection (M := DamekRicci L) 𝓘(ℝ, L × ℝ)
    rw [hlc.curvatureTensor_mulInvariantVectorField_eq_metricCurvature
      inner_mulInvariantVectorField, inner_mulInvariantVectorField]
    exact damekRicciSectionalNum_nonpos u₀ v₀

/-- Every tangent two-plane on `DamekRicci L` has nonpositive sectional curvature $K \le 0$. -/
theorem hasNonposSectionalCurvature (p : DamekRicci L)
    (u v : TangentSpace 𝓘(ℝ, L × ℝ) p) (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection 𝓘(ℝ, L × ℝ) (DamekRicci L)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, L × ℝ)) p u v ≤ 0 :=
  Manifold.IsHadamardManifold.sectionalCurvature_nonpos 𝓘(ℝ, L × ℝ) p u v huv

private theorem mulInvariantVectorField_one_eq
    (a : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) :
    mulInvariantVectorField a (1 : DamekRicci L) = a := by
  apply (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).injective
  rw [tangentSpaceCastModel_mulInvariantVectorField]
  set w := tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) a
  ext
  · simp only [mulLeftLinearPart_apply, vert_one, zero_div, Real.exp_zero, one_smul, horiz_one,
      map_zero, zero_lie, smul_zero, add_zero, vPart_add_zPart]
  · simp only [mulLeftLinearPart_apply]

/-- Explicit sectional curvature quotient at the identity `1 : DamekRicci L`. -/
theorem sectionalCurvature_one_ofProd (u v : L × ℝ) :
    (leviCivitaConnection 𝓘(ℝ, L × ℝ) (DamekRicci L)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, L × ℝ)) (1 : DamekRicci L)
      (ofProd L u) (ofProd L v) =
    (let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
     let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ))
       (G := DamekRicci L)
     have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
     ⟪LieAlgebra.metricCurvature (ofProd L u) (ofProd L v) (ofProd L v), ofProd L u⟫) /
      ((‖u.1‖ ^ 2 + u.2 ^ 2) * (‖v.1‖ ^ 2 + v.2 ^ 2) - (⟪u.1, v.1⟫ + u.2 * v.2) ^ 2) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
  rw [sectionalCurvature_apply]
  have hcurv : (leviCivitaConnection 𝓘(ℝ, L × ℝ) (DamekRicci L)).curvatureTensor
      (1 : DamekRicci L) (ofProd L u) (ofProd L v) (ofProd L v) =
      LieAlgebra.metricCurvature (ofProd L u) (ofProd L v) (ofProd L v) := by
    have h := (isLeviCivitaConnection_leviCivitaConnection
      𝓘(ℝ, L × ℝ)).curvatureTensor_mulInvariantVectorField_eq_metricCurvature
      inner_mulInvariantVectorField (ofProd L u) (ofProd L v) (ofProd L v) (1 : DamekRicci L)
    dsimp only at h
    rwa [mulInvariantVectorField_one_eq, mulInvariantVectorField_one_eq,
      mulInvariantVectorField_one_eq] at h
  have hgram : (Matrix.gram ℝ ![ofProd L u, ofProd L v]).det =
      (‖u.1‖ ^ 2 + u.2 ^ 2) * (‖v.1‖ ^ 2 + v.2 ^ 2) - (⟪u.1, v.1⟫ + u.2 * v.2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_ofProd, real_inner_self_eq_norm_sq, real_inner_comm v.1 u.1, mul_comm v.2 u.2]
    rw [← real_inner_self_eq_norm_sq (ofProd L u), ← real_inner_self_eq_norm_sq (ofProd L v),
      inner_ofProd, inner_ofProd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hcurv, hgram]

/-- **Curvature witness $K = -1$**: for any unit central vector $z \in \mathfrak{z}$, the plane
spanned by $(0, 1)$ and $(z, 0)$ has sectional curvature $K((0, 1), (z, 0)) = -1$. -/
theorem sectionalCurvature_reeb_center {z : L} (hz : z ∈ centerSubmodule L) (hn : ‖z‖ = 1) :
    (leviCivitaConnection 𝓘(ℝ, L × ℝ) (DamekRicci L)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, L × ℝ)) (1 : DamekRicci L)
      (ofProd L (0, 1)) (ofProd L (z, 0)) = -1 := by
  rw [sectionalCurvature_one_ofProd, damekRicciSectionalNum_eq]
  simp only [map_zero, vPart_of_mem_centerSubmodule hz, zPart_of_mem_centerSubmodule hz,
    hn, smul_zero, sub_zero, lie_self, add_zero, norm_smul, Real.norm_eq_abs,
    norm_zero, inner_zero_left, hTypeJ_zero_right]
  norm_num

/-- **Curvature witness $K = -1/4$**: for any unit horizontal vector $x \in \mathfrak{v}$, the plane
spanned by $(0, 1)$ and $(x, 0)$ has sectional curvature $K((0, 1), (x, 0)) = -1/4$. -/
theorem sectionalCurvature_reeb_v {x : L} (hx : x ∈ vSubmodule L) (hn : ‖x‖ = 1) :
    (leviCivitaConnection 𝓘(ℝ, L × ℝ) (DamekRicci L)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, L × ℝ)) (1 : DamekRicci L)
      (ofProd L (0, 1)) (ofProd L (x, 0)) = -(1 / 4 : ℝ) := by
  rw [sectionalCurvature_one_ofProd, damekRicciSectionalNum_eq]
  simp only [map_zero, vPart_of_mem_vSubmodule hx, zPart_of_mem_vSubmodule hx,
    hn, smul_zero, sub_zero, zero_lie, add_zero, norm_smul, Real.norm_eq_abs,
    norm_zero, inner_zero_left, hTypeJ_zero_left]
  norm_num

end SectionalCurvature

/-! ### 3. Flat Two-Plane on Non-Symmetric $7$-Dimensional `DamekRicci HTypeQuat2` -/

/-- **Existence of a flat $2$-plane on `DamekRicci HTypeQuat2`** (`Curvature.tex`, Theorem
`\ref{thm:damek-ricci-levi-civita-curvature}`(iv)): on the $7$-dimensional non-symmetric
Damek–Ricci space over $\mathfrak{n}_{\mathbb{H}, 2}$, the linearly independent vectors
$u = (e_0 + \frac{1}{\sqrt{2}} z_0, 0)$ and $v = (-e_3 + \frac{1}{\sqrt{2}} z_1, 0)$ span a flat
tangent $2$-plane with $K(u, v) = 0$. -/
theorem sectionalCurvature_quat2_eq_zero :
    let u : HTypeQuat2 × ℝ :=
      (HTypeQuat2.basis 0 + (1 / Real.sqrt 2) • HTypeQuat2.basis 4, 0)
    let v : HTypeQuat2 × ℝ :=
      (-HTypeQuat2.basis 3 + (1 / Real.sqrt 2) • HTypeQuat2.basis 5, 0)
    LinearIndependent ℝ ![ofProd HTypeQuat2 u, ofProd HTypeQuat2 v] ∧
      (leviCivitaConnection 𝓘(ℝ, HTypeQuat2 × ℝ) (DamekRicci HTypeQuat2)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, HTypeQuat2 × ℝ))
        (1 : DamekRicci HTypeQuat2) (ofProd HTypeQuat2 u) (ofProd HTypeQuat2 v) = 0 := by
  intro u v
  have hb0 : HTypeQuat2.basis 0 ∈ vSubmodule HTypeQuat2 :=
    (HTypeQuat2.mem_vSubmodule_iff_coords _).mpr (by simp)
  have hb3 : -HTypeQuat2.basis 3 ∈ vSubmodule HTypeQuat2 :=
    Submodule.neg_mem _ ((HTypeQuat2.mem_vSubmodule_iff_coords _).mpr (by simp))
  have hb4 : HTypeQuat2.basis 4 ∈ centerSubmodule HTypeQuat2 :=
    (HTypeQuat2.mem_centerSubmodule_iff_coords _).mpr (by simp)
  have hb5 : HTypeQuat2.basis 5 ∈ centerSubmodule HTypeQuat2 :=
    (HTypeQuat2.mem_centerSubmodule_iff_coords _).mpr (by simp)
  have hvu : vPart u.1 = HTypeQuat2.basis 0 := by
    dsimp [u]
    rw [map_add, vPart_of_mem_vSubmodule hb0,
      vPart_of_mem_centerSubmodule (Submodule.smul_mem _ _ hb4), add_zero]
  have hzu : zPart u.1 = (1 / Real.sqrt 2) • HTypeQuat2.basis 4 := by
    dsimp [u]
    rw [map_add, zPart_of_mem_vSubmodule hb0, zero_add,
      zPart_of_mem_centerSubmodule (Submodule.smul_mem _ _ hb4)]
  have hvv : vPart v.1 = -HTypeQuat2.basis 3 := by
    dsimp [v]
    rw [map_add, vPart_of_mem_vSubmodule hb3,
      vPart_of_mem_centerSubmodule (Submodule.smul_mem _ _ hb5), add_zero]
  have hzv : zPart v.1 = (1 / Real.sqrt 2) • HTypeQuat2.basis 5 := by
    dsimp [v]
    rw [map_add, zPart_of_mem_vSubmodule hb3, zero_add,
      zPart_of_mem_centerSubmodule (Submodule.smul_mem _ _ hb5)]
  have hli : LinearIndependent ℝ ![ofProd HTypeQuat2 u, ofProd HTypeQuat2 v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg0 : g 0 • ofProd HTypeQuat2 u + g 1 • ofProd HTypeQuat2 v = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hp : g 0 • u + g 1 • v = 0 := by
      apply (ofProd HTypeQuat2).injective
      simpa [map_add, map_smul] using hg0
    have hfst : g 0 • u.1 + g 1 • v.1 = 0 := congrArg Prod.fst hp
    fin_cases i
    · dsimp
      simpa [u, v, inner_add_right, real_inner_smul_right, inner_neg_right] using
        congrArg (fun w : HTypeQuat2 ↦ ⟪HTypeQuat2.basis 0, w⟫) hfst
    · dsimp
      have h3 : -g 1 = 0 := by
        simpa [u, v, inner_add_right, real_inner_smul_right, inner_neg_right] using
          congrArg (fun w : HTypeQuat2 ↦ ⟪HTypeQuat2.basis 3, w⟫) hfst
      exact neg_eq_zero.mp h3
  refine ⟨hli, ?_⟩
  rw [sectionalCurvature_one_ofProd, damekRicciSectionalNum_eq]
  rw [hvu, hzu, hvv, hzv]
  have hbr : ⁅HTypeQuat2.basis 0, -HTypeQuat2.basis 3⁆ = (0 : HTypeQuat2) := by
    rw [lie_neg, neg_eq_zero]
    refine HTypeQuat2.ext fun i ↦ ?_
    fin_cases i <;> simp
  have hJ1 : hTypeJ (HTypeQuat2.basis 4) (-HTypeQuat2.basis 3) = HTypeQuat2.basis 2 := by
    have hneg_euc : ∀ (x : HTypeQuat2) (i : Fin 6), (-x).toEuclidean i = -x.toEuclidean i :=
      fun x i ↦ by
        change HTypeQuat2.euclideanEquiv (-x) i = -(HTypeQuat2.euclideanEquiv x i)
        rw [map_neg]; rfl
    rw [HTypeQuat2.hTypeJ_eq hb4 hb3]
    refine HTypeQuat2.ext fun i ↦ ?_
    fin_cases i <;> simp [hneg_euc]
  have hJ2 : hTypeJ (HTypeQuat2.basis 5) (HTypeQuat2.basis 0) = HTypeQuat2.basis 2 := by
    rw [HTypeQuat2.hTypeJ_eq hb5 hb0]
    refine HTypeQuat2.ext fun i ↦ ?_
    fin_cases i <;> simp
  have hn0 : ‖HTypeQuat2.basis 0‖ = 1 := HTypeQuat2.basis.norm_eq_one 0
  have hn2 : ‖HTypeQuat2.basis 2‖ = 1 := HTypeQuat2.basis.norm_eq_one 2
  have hn3 : ‖HTypeQuat2.basis 3‖ = 1 := HTypeQuat2.basis.norm_eq_one 3
  have hn4 : ‖HTypeQuat2.basis 4‖ = 1 := HTypeQuat2.basis.norm_eq_one 4
  have hn5 : ‖HTypeQuat2.basis 5‖ = 1 := HTypeQuat2.basis.norm_eq_one 5
  have hi03 : ⟪HTypeQuat2.basis 0, HTypeQuat2.basis 3⟫ = 0 := by simp
  have hi45 : ⟪HTypeQuat2.basis 4, HTypeQuat2.basis 5⟫ = 0 := by simp
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hnum :
      -(1 / 4 : ℝ) * ‖(0 : ℝ) • -HTypeQuat2.basis 3 - (0 : ℝ) • HTypeQuat2.basis 0‖ ^ 2 -
        (1 / 4 : ℝ) * ‖(0 : ℝ) • ((1 / Real.sqrt 2) • HTypeQuat2.basis 5) -
          (0 : ℝ) • ((1 / Real.sqrt 2) • HTypeQuat2.basis 4)‖ ^ 2 -
        (3 / 4 : ℝ) * ‖(0 : ℝ) • ((1 / Real.sqrt 2) • HTypeQuat2.basis 5) -
          (0 : ℝ) • ((1 / Real.sqrt 2) • HTypeQuat2.basis 4) +
          ⁅HTypeQuat2.basis 0, -HTypeQuat2.basis 3⁆‖ ^ 2 -
        (1 / 4 : ℝ) * (‖HTypeQuat2.basis 0‖ ^ 2 * ‖-HTypeQuat2.basis 3‖ ^ 2 -
          ⟪HTypeQuat2.basis 0, -HTypeQuat2.basis 3⟫ ^ 2) -
        (‖(1 / Real.sqrt 2) • HTypeQuat2.basis 4‖ ^ 2 *
          ‖(1 / Real.sqrt 2) • HTypeQuat2.basis 5‖ ^ 2 -
          ⟪(1 / Real.sqrt 2) • HTypeQuat2.basis 4,
            (1 / Real.sqrt 2) • HTypeQuat2.basis 5⟫ ^ 2) -
        (1 / 4 : ℝ) * ‖HTypeQuat2.basis 0‖ ^ 2 *
          ‖(1 / Real.sqrt 2) • HTypeQuat2.basis 5‖ ^ 2 -
        (1 / 4 : ℝ) * ‖-HTypeQuat2.basis 3‖ ^ 2 *
          ‖(1 / Real.sqrt 2) • HTypeQuat2.basis 4‖ ^ 2 -
        ⟪HTypeQuat2.basis 0, -HTypeQuat2.basis 3⟫ *
          ⟪(1 / Real.sqrt 2) • HTypeQuat2.basis 4,
            (1 / Real.sqrt 2) • HTypeQuat2.basis 5⟫ +
        (3 / 2 : ℝ) * ⟪hTypeJ ((1 / Real.sqrt 2) • HTypeQuat2.basis 4) (-HTypeQuat2.basis 3),
          hTypeJ ((1 / Real.sqrt 2) • HTypeQuat2.basis 5) (HTypeQuat2.basis 0)⟫ = 0 := by
    rw [hbr, hTypeJ_smul_left, hTypeJ_smul_left, hJ1, hJ2]
    simp only [zero_smul, sub_zero, add_zero, norm_zero, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn0, hn2, hn3, hn4, hn5, hi03, hi45]
    field_simp [hsne]
    have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hsq2]; norm_num
    rw [hsq4, hsq2]
    norm_num
  change _ / _ = 0
  rw [hnum, zero_div]

end PaperLib.Geometry.DamekRicci
