module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.StokesComplex
public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.VertexStarPatch

import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.PolynomialPoincare
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Discrete Freudenthal Stokes Complexes and Curl Potential Spaces

Develops the discrete $C^1$ piecewise polynomial spaces $S_h^m \le W^{2,2}((0, 1)^d)$ and
$S_{h,0}^m$ and the three-dimensional discrete curl-potential spaces
$\Sigma_h^k \le H^1(\mathrm{curl}, (0, 1)^3)$ and $\Sigma_{h,0}^k$ on uniform
Freudenthal–Kuhn triangulations of the unit cube:

1. **$C^1$ piecewise polynomials $S_h^m$ and $S_{h,0}^m$**: `freudenthalC1Submodule`,
   `freudenthalC1ZeroSubmodule`, finite-dimensionality, degree monotonicity, dyadic refinement
   nesting ($N \mapsto 2 N$), constant-field inclusion, and the global smooth polynomial lift
   `polyToW22`.
2. **2D & 3D discrete Stokes subcomplexes**: `sobolevCurl2DL` maps $S_h^{k+1}$ into $[CG_k]^2$
   (and $S_{h,0}^{k+1}$ into $[CG_{k,0}]^2$) with vanishing divergence; in 3D, `sobolevGradH2L` maps
   $S_h^{k+2}$ into $\Sigma_h^k$ (and $S_{h,0}^{k+2}$ into $\Sigma_{h,0}^k$), and
   `sobolevH1CurlOpL` maps $\Sigma_h^k$ into $[CG_k]^3 \cap \ker(\mathrm{div})$ (and
   $\Sigma_{h,0}^k$ into $[CG_{k,0}]^3 \cap \ker(\mathrm{div})$).
3. **Sharp degree inclusion $[S_h^{k+1}]^3 \subseteq \Sigma_h^k$ vs. $[S_h^{k+2}]^3 \not\subseteq
   \Sigma_h^k$**: every triple in $[S_h^{k+1}]^3$ lifts to $\Sigma_h^k$, whereas the explicit global
   monomial potential $\Psi_* = (x_0^{k+2}, 0, 0) \in [S_h^{k+2}]^3$ satisfies $\mathrm{curl}\,
   \Psi_* = 0$ yet $\Psi_* \notin \Sigma_h^k$ for every $N \ge 1$ and $k \ge 0$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace FiniteElement

open MeasureTheory MvPolynomial Set Filter TopologicalSpace TauCeti TauCeti.PDE
  PaperLib.Analysis.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev PolySub (d k : ℕ) := Module.polyFunSubmodule (Euc d) k

private theorem piLp2_ext {Y : Type*} {u v : PiLp 2 (fun _ : Fin 2 ↦ Y)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  PiLp.ext fun i ↦ by fin_cases i <;> assumption

private theorem piLp3_ext {Y : Type*} {u v : PiLp 2 (fun _ : Fin 3 ↦ Y)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  PiLp.ext fun i ↦ by fin_cases i <;> assumption

/-! ### 1. $C^1$ Piecewise Polynomial Spaces $S_h^m$ and Global Smooth Polynomial Lifts -/

section C1Spaces

/-- Scalar $C^1$ piecewise polynomial submodule $S_h^m \le W^{2,2}((0, 1)^d)$ consisting of
functions whose value lies in $CG_m(\mathcal{T}_{d,N})$ and whose first weak partial derivatives
all lie in $CG_{m-1}(\mathcal{T}_{d,N})$. -/
def freudenthalC1Submodule (d N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    Submodule ℝ (Wkp volume (unitCubeOpens d) 2 2) :=
  (freudenthalScalarCGSubmodule d N hN m).comap
      (Wkp.firstOrderL (mu := volume) (Omega := unitCubeOpens d) (p := 2) 1).toLinearMap ⊓
    ⨅ i : Fin d, (freudenthalScalarCGSubmodule d N hN (m - 1)).comap
      (w22PartialDerivL (Ω := unitCubeOpens d) i).toLinearMap

theorem freudenthalC1Submodule_def (d N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    freudenthalC1Submodule d N hN m =
      (freudenthalScalarCGSubmodule d N hN m).comap
          (Wkp.firstOrderL (mu := volume) (Omega := unitCubeOpens d) (p := 2) 1).toLinearMap ⊓
        ⨅ i : Fin d, (freudenthalScalarCGSubmodule d N hN (m - 1)).comap
          (w22PartialDerivL (Ω := unitCubeOpens d) i).toLinearMap := by rfl

theorem mem_freudenthalC1Submodule_iff {d N : ℕ} {hN : 1 ≤ N} {m : ℕ}
    {φ : Wkp volume (unitCubeOpens d) 2 2} :
    φ ∈ freudenthalC1Submodule d N hN m ↔
      Wkp.firstOrder 1 φ ∈ freudenthalScalarCGSubmodule d N hN m ∧
        ∀ i : Fin d, w22PartialDerivL i φ ∈ freudenthalScalarCGSubmodule d N hN (m - 1) := by
  simp only [freudenthalC1Submodule_def, Submodule.mem_inf, Submodule.mem_iInf,
    Submodule.mem_comap, ContinuousLinearMap.coe_coe]
  rw [Wkp.firstOrderL_apply]

attribute [local irreducible] freudenthalC1Submodule

/-- Homogeneous-Dirichlet $C^1$ piecewise polynomial submodule $S_{h,0}^m \le W^{2,2}((0, 1)^d)$
requiring both the scalar value and all first weak partial derivatives to vanish on
$\partial(0, 1)^d$. -/
def freudenthalC1ZeroSubmodule (d N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    Submodule ℝ (Wkp volume (unitCubeOpens d) 2 2) where
  carrier := {φ | (∃ f, IsFreudenthalCG0Fun d N hN m f ∧
      W1p.value (Wkp.firstOrder 1 φ) =ᵐ[volume.restrict (unitCubeOpen d)] f) ∧
    ∀ i : Fin d, ∃ g, IsFreudenthalCG0Fun d N hN (m - 1) g ∧
      W1p.value (w22PartialDerivL i φ) =ᵐ[volume.restrict (unitCubeOpen d)] g}
  zero_mem' := by
    refine ⟨⟨0, isFreudenthalCG0Fun_zero d N hN m, ?_⟩,
      fun i ↦ ⟨0, isFreudenthalCG0Fun_zero d N hN (m - 1), ?_⟩⟩
    · rw [← Wkp.firstOrderL_apply, map_zero, ← W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    · rw [map_zero, ← W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    obtain ⟨⟨f₁, hf₁, hae₁⟩, hd₁⟩ := h₁
    obtain ⟨⟨f₂, hf₂, hae₂⟩, hd₂⟩ := h₂
    refine ⟨⟨f₁ + f₂, hf₁.add hf₂, ?_⟩, fun i ↦ ?_⟩
    · rw [← Wkp.firstOrderL_apply, map_add, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
        ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      exact (Lp.coeFn_add _ _).trans (hae₁.add hae₂)
    · obtain ⟨g₁, hg₁, hgae₁⟩ := hd₁ i
      obtain ⟨g₂, hg₂, hgae₂⟩ := hd₂ i
      refine ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩
      rw [map_add, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      exact (Lp.coeFn_add _ _).trans (hgae₁.add hgae₂)
  smul_mem' c {φ} h := by
    obtain ⟨⟨f, hf, hae⟩, hd⟩ := h
    refine ⟨⟨c • f, hf.smul c, ?_⟩, fun i ↦ ?_⟩
    · rw [← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply,
        ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      exact (Lp.coeFn_smul c _).trans (hae.const_smul c)
    · obtain ⟨g, hg, hgae⟩ := hd i
      refine ⟨c • g, hg.smul c, ?_⟩
      rw [map_smul, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      exact (Lp.coeFn_smul c _).trans (hgae.const_smul c)

theorem mem_freudenthalC1ZeroSubmodule_iff {d N : ℕ} {hN : 1 ≤ N} {m : ℕ}
    {φ : Wkp volume (unitCubeOpens d) 2 2} :
    φ ∈ freudenthalC1ZeroSubmodule d N hN m ↔
      (∃ f, IsFreudenthalCG0Fun d N hN m f ∧
        W1p.value (Wkp.firstOrder 1 φ) =ᵐ[volume.restrict (unitCubeOpen d)] f) ∧
      ∀ i : Fin d, ∃ g, IsFreudenthalCG0Fun d N hN (m - 1) g ∧
        W1p.value (w22PartialDerivL i φ) =ᵐ[volume.restrict (unitCubeOpen d)] g := by rfl

attribute [local irreducible] freudenthalC1ZeroSubmodule

theorem freudenthalC1ZeroSubmodule_le (d N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    freudenthalC1ZeroSubmodule d N hN m ≤ freudenthalC1Submodule d N hN m := by
  intro φ hφ
  obtain ⟨⟨f, hf, hae⟩, hd⟩ := (mem_freudenthalC1ZeroSubmodule_iff).mp hφ
  rw [mem_freudenthalC1Submodule_iff]
  exact ⟨mem_freudenthalScalarCGSubmodule_iff.mpr ⟨f, hf.isFreudenthalCGFun, hae⟩,
    fun i ↦ let ⟨g, hg, hgae⟩ := hd i
      mem_freudenthalScalarCGSubmodule_iff.mpr ⟨g, hg.isFreudenthalCGFun, hgae⟩⟩

theorem w22PartialDerivL_mem_w1p0_of_mem_freudenthalC1ZeroSubmodule {d N : ℕ} {hN : 1 ≤ N} {m : ℕ}
    {φ : Wkp volume (unitCubeOpens d) 2 2} (hφ : φ ∈ freudenthalC1ZeroSubmodule d N hN m)
    (i : Fin d) :
    ∃ u : W1p0 volume (unitCubeOpens d) 2,
      (u : W1p volume (unitCubeOpens d) 2) = w22PartialDerivL i φ ∧
      u ∈ freudenthalScalarCG0Submodule d N hN (m - 1) := by
  obtain ⟨g, hg, hgae⟩ := ((mem_freudenthalC1ZeroSubmodule_iff).mp hφ).2 i
  have heq : (hg.toW1p0 : W1p volume (unitCubeOpens d) 2) = w22PartialDerivL i φ :=
    (IsFreudenthalCG0Fun.coe_toW1p0 hg).trans
      (hg.isFreudenthalCGFun.eq_toW1p_of_value_ae_eq hgae).symm
  exact ⟨hg.toW1p0, heq, mem_freudenthalScalarCG0Submodule_iff.mpr ⟨g, hg, hg.value_toW1p0_ae⟩⟩

instance instFiniteDimensionalFreudenthalC1Submodule (d N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    FiniteDimensional ℝ (freudenthalC1Submodule d N hN m) := by
  let emb : ↥(freudenthalC1Submodule d N hN m) →ₗ[ℝ] ↥(freudenthalScalarCGSubmodule d N hN m) :=
    { toFun := fun φ ↦ ⟨Wkp.firstOrder 1 φ.1, (mem_freudenthalC1Submodule_iff.mp φ.2).1⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext <| by
        change Wkp.firstOrder 1 (φ₁.1 + φ₂.1) = Wkp.firstOrder 1 φ₁.1 + Wkp.firstOrder 1 φ₂.1
        rw [← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, map_add]
      map_smul' := fun c φ ↦ Subtype.ext <| by
        change Wkp.firstOrder 1 (c • φ.1) = c • Wkp.firstOrder 1 φ.1
        rw [← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, map_smul] }
  exact FiniteDimensional.of_injective emb fun φ₁ φ₂ h ↦
    Subtype.ext (Wkp.ext_lowerOrder 1
      ((Wkp.firstOrder_one φ₁.1).symm.trans
        ((congrArg Subtype.val h).trans (Wkp.firstOrder_one φ₂.1))))

instance instFiniteDimensionalFreudenthalC1ZeroSubmodule (d N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    FiniteDimensional ℝ (freudenthalC1ZeroSubmodule d N hN m) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (freudenthalC1ZeroSubmodule_le d N hN m))
    (Submodule.inclusion_injective _)

theorem freudenthalC1Submodule_mono {d N : ℕ} (hN : 1 ≤ N) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    freudenthalC1Submodule d N hN m₁ ≤ freudenthalC1Submodule d N hN m₂ := fun φ hφ ↦ by
  rw [mem_freudenthalC1Submodule_iff] at hφ ⊢
  exact ⟨freudenthalScalarCGSubmodule_mono d N hN hm hφ.1,
    fun i ↦ freudenthalScalarCGSubmodule_mono d N hN (Nat.sub_le_sub_right hm 1) (hφ.2 i)⟩

theorem freudenthalC1ZeroSubmodule_mono {d N : ℕ} (hN : 1 ≤ N) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    freudenthalC1ZeroSubmodule d N hN m₁ ≤ freudenthalC1ZeroSubmodule d N hN m₂ := fun φ hφ ↦ by
  obtain ⟨⟨f, hf, hae⟩, hd⟩ := mem_freudenthalC1ZeroSubmodule_iff.mp hφ
  exact mem_freudenthalC1ZeroSubmodule_iff.mpr
    ⟨⟨f, hf.mono hm, hae⟩, fun i ↦ let ⟨g, hg, hgae⟩ := hd i
      ⟨g, hg.mono (Nat.sub_le_sub_right hm 1), hgae⟩⟩

theorem freudenthalC1Submodule_le_two_mul {d N : ℕ} (hN : 1 ≤ N) (h2N : 1 ≤ 2 * N) (m : ℕ) :
    freudenthalC1Submodule d N hN m ≤ freudenthalC1Submodule d (2 * N) h2N m := fun φ hφ ↦ by
  rw [mem_freudenthalC1Submodule_iff] at hφ ⊢
  exact ⟨freudenthalScalarCGSubmodule_le_two_mul d N hN h2N m hφ.1,
    fun i ↦ freudenthalScalarCGSubmodule_le_two_mul d N hN h2N (m - 1) (hφ.2 i)⟩

theorem freudenthalC1ZeroSubmodule_le_two_mul {d N : ℕ} (hN : 1 ≤ N) (h2N : 1 ≤ 2 * N) (m : ℕ) :
    freudenthalC1ZeroSubmodule d N hN m ≤ freudenthalC1ZeroSubmodule d (2 * N) h2N m :=
  fun φ hφ ↦ by
    obtain ⟨⟨f, hf, hae⟩, hd⟩ := mem_freudenthalC1ZeroSubmodule_iff.mp hφ
    exact mem_freudenthalC1ZeroSubmodule_iff.mpr
      ⟨⟨f, hf.dyadic_refine h2N, hae⟩, fun i ↦ let ⟨g, hg, hgae⟩ := hd i
        ⟨g, hg.dyadic_refine h2N, hgae⟩⟩

theorem constW22_mem_freudenthalC1Submodule (d N : ℕ) (hN : 1 ≤ N) (m : ℕ) (c : ℝ) :
    constW22 (volume_unitCubeOpens_lt_top d) c ∈ freudenthalC1Submodule d N hN m := by
  rw [mem_freudenthalC1Submodule_iff, Wkp.firstOrder_one, lowerOrder_constW22]
  refine ⟨mem_freudenthalScalarCGSubmodule_iff.mpr
      ⟨fun _ ↦ c, isFreudenthalCGFun_const d N hN m c,
        value_constW1p_ae (volume_unitCubeOpens_lt_top d) c⟩, fun i ↦ ?_⟩
  rw [w22PartialDerivL_constW22]
  exact Submodule.zero_mem _

private lemma exists_polyToW22 {d m : ℕ} {p : Euc d → ℝ} (hp : p ∈ PolySub d m) :
    ∃ φ : Wkp volume (unitCubeOpens d) 2 2,
      W1p.value (Wkp.firstOrder 1 φ) =ᵐ[volume.restrict (unitCubeOpen d)] p ∧
      ∀ i : Fin d, W1p.value (w22PartialDerivL i φ) =ᵐ[volume.restrict (unitCubeOpen d)]
        partialDeriv i p := by
  have hcg : IsFreudenthalCGFun d 1 le_rfl m p :=
    isFreudenthalCGFun_of_mem_polyFunSubmodule le_rfl hp
  let u : W1p volume (unitCubeOpens d) 2 := hcg.toW1p
  have hu_val : W1p.value u =ᵐ[volume.restrict (unitCubeOpen d)] p := hcg.value_toW1p_ae
  have hgrad_coord : ∀ j : Fin d,
      (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ)
        =ᵐ[volume.restrict (unitCubeOpen d)] partialDeriv j p := fun j ↦ by
    filter_upwards [hcg.gradient_toW1p_ae] with x hxg
    rw [hxg, EuclideanSpace.basisFun_apply]
    have hdual := congrArg (fun L : StrongDual ℝ (Euc d) ↦ L (EuclideanSpace.single j (1 : ℝ)))
      (toDual_gradient (f := p) (x := x))
    rw [InnerProductSpace.toDual_apply_apply] at hdual
    rw [hdual]
    exact (PaperLib.Analysis.PDE.partialDeriv_apply j p x).symm
  have hweak2 : ∀ i j : Fin d, ∃ g : Lp ℝ 2 (volume.restrict (unitCubeOpen d)),
      HasWeakLineDerivOn volume (unitCubeOpens d)
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ) g
        (EuclideanSpace.basisFun (Fin d) ℝ i) := fun i j ↦ by
    have hpj : partialDeriv j p ∈ PolySub d (m - 1) := partialDeriv_mem_polyFunSubmodule_pred hp j
    have hcgj : IsFreudenthalCGFun d 1 le_rfl (m - 1) (partialDeriv j p) :=
      isFreudenthalCGFun_of_mem_polyFunSubmodule le_rfl hpj
    refine ⟨w1pPartialDerivL i hcgj.toW1p, ?_⟩
    have hline := hasWeakLineDerivOn_w1pPartialDerivL (Ω := unitCubeOpens d) i hcgj.toW1p
    simp_rw [EuclideanSpace.basisFun_apply]
    have hgrad_j := hgrad_coord j
    simp only [EuclideanSpace.basisFun_apply] at hgrad_j
    exact hline.congr_ae (hcgj.value_toW1p_ae.trans hgrad_j.symm)
  obtain ⟨φ, hφ_lo⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u
    (EuclideanSpace.basisFun (Fin d) ℝ) hweak2
  have hφ_fo : Wkp.firstOrder 1 φ = u := (Wkp.firstOrder_one φ).trans hφ_lo
  refine ⟨φ, hφ_fo ▸ hu_val, fun i ↦ ?_⟩
  rw [value_w22PartialDerivL, hφ_lo]
  filter_upwards [w1pPartialDerivL_apply_ae (Ω := unitCubeOpens d) i u, hgrad_coord i]
    with x hx1 hx2
  rw [hx1, ← EuclideanSpace.basisFun_apply]; exact hx2

/-- Canonical Sobolev $W^{2,2}((0, 1)^d)$ lift of a global polynomial
$p \in \mathcal{P}_m(\mathbb{R}^d)$. -/
def polyToW22 {d m : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    Wkp volume (unitCubeOpens d) 2 2 :=
  (exists_polyToW22 hp).choose

theorem value_polyToW22_ae {d m : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    W1p.value (Wkp.firstOrder 1 (polyToW22 p hp)) =ᵐ[volume.restrict (unitCubeOpen d)] p :=
  (exists_polyToW22 hp).choose_spec.1

theorem value_w22PartialDerivL_polyToW22_ae {d m : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) (i : Fin d) :
    W1p.value (w22PartialDerivL i (polyToW22 p hp)) =ᵐ[volume.restrict (unitCubeOpen d)]
      partialDeriv i p :=
  (exists_polyToW22 hp).choose_spec.2 i

/-- Every global polynomial in $\mathcal{P}_m(\mathbb{R}^d)$ lifts into $S_h^m$ on every
Freudenthal mesh $(d, N)$. -/
theorem polyToW22_mem_freudenthalC1Submodule {d N m : ℕ} (hN : 1 ≤ N)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    polyToW22 p hp ∈ freudenthalC1Submodule d N hN m := by
  rw [mem_freudenthalC1Submodule_iff]
  refine ⟨mem_freudenthalScalarCGSubmodule_iff.mpr
      ⟨p, isFreudenthalCGFun_of_mem_polyFunSubmodule hN hp, value_polyToW22_ae hp⟩, fun i ↦ ?_⟩
  exact mem_freudenthalScalarCGSubmodule_iff.mpr
    ⟨partialDeriv i p, isFreudenthalCGFun_of_mem_polyFunSubmodule hN
      (partialDeriv_mem_polyFunSubmodule_pred hp i), value_w22PartialDerivL_polyToW22_ae hp i⟩

end C1Spaces

/-! ### 2. Discrete 2D & 3D Stokes Subcomplexes and Curl Potential Space $\Sigma_h^k$ -/

section DiscreteStokesComplex

/-- In 2D, `sobolevCurl2DL` maps $S_h^{k+1}$ into $[CG_k]^2$ with vanishing divergence. -/
theorem sobolevCurl2DL_mem_freudenthalCGVecSubmodule {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {ψ : Wkp volume (unitCubeOpens 2) 2 2} (hψ : ψ ∈ freudenthalC1Submodule 2 N hN (k + 1)) :
    sobolevCurl2DL ψ ∈ freudenthalCGVecSubmodule 2 N hN k ∧
      sobolevDivL (sobolevCurl2DL ψ) = 0 := by
  refine ⟨mem_freudenthalCGVecSubmodule_iff.mpr fun r ↦ ?_, sobolevDivL_sobolevCurl2DL ψ⟩
  fin_cases r
  · change sobolevCurl2DL ψ 0 ∈ freudenthalScalarCGSubmodule 2 N hN k
    rw [sobolevCurl2DL_apply_zero]
    exact (Nat.add_sub_cancel k 1) ▸ (mem_freudenthalC1Submodule_iff.mp hψ).2 1
  · change sobolevCurl2DL ψ 1 ∈ freudenthalScalarCGSubmodule 2 N hN k
    rw [sobolevCurl2DL_apply_one]
    exact Submodule.neg_mem _
      ((Nat.add_sub_cancel k 1) ▸ (mem_freudenthalC1Submodule_iff.mp hψ).2 0)

private def curl2DVel (u₀ u₁ : W1p0 volume (unitCubeOpens 2) 2) :
    SobolevH10Vec (unitCubeOpens 2) :=
  WithLp.toLp 2 (fun r : Fin 2 ↦ match r with | ⟨0, _⟩ => u₁ | ⟨1, _⟩ => -u₀)

private theorem curl2DVel_zero (u₀ u₁ : W1p0 volume (unitCubeOpens 2) 2) :
    curl2DVel u₀ u₁ 0 = u₁ := rfl

private theorem curl2DVel_one (u₀ u₁ : W1p0 volume (unitCubeOpens 2) 2) :
    curl2DVel u₀ u₁ 1 = -u₀ := rfl

private lemma curl2DVel_mem {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {u₀ u₁ : W1p0 volume (unitCubeOpens 2) 2}
    (hu₀ : u₀ ∈ freudenthalScalarCG0Submodule 2 N hN k)
    (hu₁ : u₁ ∈ freudenthalScalarCG0Submodule 2 N hN k) :
    curl2DVel u₀ u₁ ∈ freudenthalCG0VecSubmodule 2 N hN k := by
  refine mem_freudenthalCG0VecSubmodule_iff.mpr fun r ↦ ?_
  rcases r with ⟨r, hr⟩
  match r, hr with
  | 0, _ => exact hu₁
  | 1, _ => exact Submodule.neg_mem _ hu₀

/-- In 2D, `sobolevCurl2DL` maps $S_{h,0}^{k+1}$ into $[CG_{k,0}]^2$ with vanishing divergence. -/
theorem exists_sobolevCurl2DL_mem_freudenthalCG0VecSubmodule {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {ψ : Wkp volume (unitCubeOpens 2) 2 2} (hψ : ψ ∈ freudenthalC1ZeroSubmodule 2 N hN (k + 1)) :
    ∃ v ∈ freudenthalCG0VecSubmodule 2 N hN k,
      sobolevH10VecInclL v = sobolevCurl2DL ψ ∧ sobolevDivH10L v = 0 := by
  have h1 :=
    w22PartialDerivL_mem_w1p0_of_mem_freudenthalC1ZeroSubmodule (d := 2) (N := N) (hN := hN)
      (m := k + 1) hψ (1 : Fin 2)
  have h0 :=
    w22PartialDerivL_mem_w1p0_of_mem_freudenthalC1ZeroSubmodule (d := 2) (N := N) (hN := hN)
      (m := k + 1) hψ (0 : Fin 2)
  let u₁ := h1.choose
  let u₀ := h0.choose
  have hu₁_eq : (u₁ : W1p volume (unitCubeOpens 2) 2) = w22PartialDerivL 1 ψ := h1.choose_spec.1
  have hu₁_mem' : u₁ ∈ freudenthalScalarCG0Submodule 2 N hN k := by
    simpa only [Nat.add_sub_cancel] using h1.choose_spec.2
  have hu₀_eq : (u₀ : W1p volume (unitCubeOpens 2) 2) = w22PartialDerivL 0 ψ := h0.choose_spec.1
  have hu₀_mem' : u₀ ∈ freudenthalScalarCG0Submodule 2 N hN k := by
    simpa only [Nat.add_sub_cancel] using h0.choose_spec.2
  let v : SobolevH10Vec (unitCubeOpens 2) := curl2DVel u₀ u₁
  have hv_eq : sobolevH10VecInclL (Ω := unitCubeOpens 2) v = sobolevCurl2DL ψ := by
    refine piLp2_ext ?_ ?_
    · rw [sobolevH10VecInclL_apply, curl2DVel_zero, hu₁_eq, sobolevCurl2DL_apply_zero]
    · rw [sobolevH10VecInclL_apply, curl2DVel_one]
      exact (congrArg Neg.neg hu₀_eq).trans (sobolevCurl2DL_apply_one ψ).symm
  exact ⟨v, curl2DVel_mem hN k hu₀_mem' hu₁_mem', hv_eq,
    by rw [sobolevDivH10L_apply, hv_eq, sobolevDivL_sobolevCurl2DL]⟩

/-- Three-dimensional discrete curl-potential space $\Sigma_h^k \le H^1(\mathrm{curl}, (0, 1)^3)$
of continuous degree-$(k+1)$ piecewise polynomial vector fields whose curl lies in $[CG_k]^3$. -/
def freudenthalCurlPotentialSubmodule (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    Submodule ℝ (SobolevH1Curl (unitCubeOpens 3)) :=
  (freudenthalCGVecSubmodule 3 N hN (k + 1)).comap
      (sobolevH1CurlValL (Ω := unitCubeOpens 3)).toLinearMap ⊓
    (freudenthalCGVecSubmodule 3 N hN k).comap
      (sobolevH1CurlOpL (Ω := unitCubeOpens 3)).toLinearMap

theorem freudenthalCurlPotentialSubmodule_def (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    freudenthalCurlPotentialSubmodule N hN k =
      (freudenthalCGVecSubmodule 3 N hN (k + 1)).comap
          (sobolevH1CurlValL (Ω := unitCubeOpens 3)).toLinearMap ⊓
        (freudenthalCGVecSubmodule 3 N hN k).comap
          (sobolevH1CurlOpL (Ω := unitCubeOpens 3)).toLinearMap := by rfl

@[simp, grind =]
theorem mem_freudenthalCurlPotentialSubmodule_iff {N : ℕ} {hN : 1 ≤ N} {k : ℕ}
    {u : SobolevH1Curl (unitCubeOpens 3)} :
    u ∈ freudenthalCurlPotentialSubmodule N hN k ↔
      sobolevH1CurlValL u ∈ freudenthalCGVecSubmodule 3 N hN (k + 1) ∧
        sobolevH1CurlOpL u ∈ freudenthalCGVecSubmodule 3 N hN k := by
  simp only [freudenthalCurlPotentialSubmodule_def, Submodule.mem_inf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe]

attribute [local irreducible] freudenthalCurlPotentialSubmodule

/-- Homogeneous-Dirichlet 3D discrete curl-potential space $\Sigma_{h,0}^k \le \Sigma_h^k$
consisting of potentials $u \in \Sigma_h^k$ whose curl lies in $[CG_{k,0}]^3$ (after inclusion into
$H^1((0, 1)^3; \mathbb{R}^3)$). -/
def freudenthalCurlPotentialDirichletSubmodule (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    Submodule ℝ (SobolevH1Curl (unitCubeOpens 3)) :=
  freudenthalCurlPotentialSubmodule N hN k ⊓
    ((freudenthalCG0VecSubmodule 3 N hN k).map
      (sobolevH10VecInclL (Ω := unitCubeOpens 3)).toLinearMap).comap
      (sobolevH1CurlOpL (Ω := unitCubeOpens 3)).toLinearMap

theorem freudenthalCurlPotentialDirichletSubmodule_def (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    freudenthalCurlPotentialDirichletSubmodule N hN k =
      freudenthalCurlPotentialSubmodule N hN k ⊓
        ((freudenthalCG0VecSubmodule 3 N hN k).map
          (sobolevH10VecInclL (Ω := unitCubeOpens 3)).toLinearMap).comap
          (sobolevH1CurlOpL (Ω := unitCubeOpens 3)).toLinearMap := by rfl

@[simp, grind =]
theorem mem_freudenthalCurlPotentialDirichletSubmodule_iff {N : ℕ} {hN : 1 ≤ N} {k : ℕ}
    {u : SobolevH1Curl (unitCubeOpens 3)} :
    u ∈ freudenthalCurlPotentialDirichletSubmodule N hN k ↔
      u ∈ freudenthalCurlPotentialSubmodule N hN k ∧
        ∃ v ∈ freudenthalCG0VecSubmodule 3 N hN k, sobolevH10VecInclL v = sobolevH1CurlOpL u := by
  simp only [freudenthalCurlPotentialDirichletSubmodule_def, Submodule.mem_inf, Submodule.mem_comap,
    Submodule.mem_map, ContinuousLinearMap.coe_coe]

theorem freudenthalCurlPotentialDirichletSubmodule_le (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    freudenthalCurlPotentialDirichletSubmodule N hN k ≤
      freudenthalCurlPotentialSubmodule N hN k := inf_le_left

attribute [local irreducible] freudenthalCurlPotentialDirichletSubmodule

instance instFiniteDimensionalFreudenthalCurlPotentialSubmodule (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    FiniteDimensional ℝ (freudenthalCurlPotentialSubmodule N hN k) := by
  let emb : ↥(freudenthalCurlPotentialSubmodule N hN k) →ₗ[ℝ]
      ↥(freudenthalCGVecSubmodule 3 N hN (k + 1)) :=
    { toFun := fun u ↦ ⟨sobolevH1CurlValL u.1, (mem_freudenthalCurlPotentialSubmodule_iff.mp u.2).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  exact FiniteDimensional.of_injective emb fun _ _ h ↦
    Subtype.ext (sobolevH1CurlValL_injective (congrArg Subtype.val h))

instance instFiniteDimensionalFreudenthalCurlPotentialDirichletSubmodule (N : ℕ) (hN : 1 ≤ N)
    (k : ℕ) : FiniteDimensional ℝ (freudenthalCurlPotentialDirichletSubmodule N hN k) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (freudenthalCurlPotentialDirichletSubmodule_le N hN k))
    (Submodule.inclusion_injective _)

theorem freudenthalCurlPotentialSubmodule_mono {N : ℕ} (hN : 1 ≤ N) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    freudenthalCurlPotentialSubmodule N hN k₁ ≤ freudenthalCurlPotentialSubmodule N hN k₂ :=
  fun _ hu ↦ by
    rw [mem_freudenthalCurlPotentialSubmodule_iff] at hu ⊢
    exact ⟨freudenthalCGVecSubmodule_mono 3 N hN (Nat.add_le_add_right hk 1) hu.1,
      freudenthalCGVecSubmodule_mono 3 N hN hk hu.2⟩

theorem freudenthalCurlPotentialSubmodule_le_two_mul {N : ℕ} (hN : 1 ≤ N) (h2N : 1 ≤ 2 * N)
    (k : ℕ) :
    freudenthalCurlPotentialSubmodule N hN k ≤
      freudenthalCurlPotentialSubmodule (2 * N) h2N k := fun _ hu ↦ by
  rw [mem_freudenthalCurlPotentialSubmodule_iff] at hu ⊢
  exact ⟨freudenthalCGVecSubmodule_le_two_mul 3 N hN h2N (k + 1) hu.1,
    freudenthalCGVecSubmodule_le_two_mul 3 N hN h2N k hu.2⟩

theorem freudenthalCurlPotentialDirichletSubmodule_le_two_mul {N : ℕ} (hN : 1 ≤ N)
    (h2N : 1 ≤ 2 * N) (k : ℕ) :
    freudenthalCurlPotentialDirichletSubmodule N hN k ≤
      freudenthalCurlPotentialDirichletSubmodule (2 * N) h2N k := fun _ hu ↦ by
  obtain ⟨hmem, v, hv, hveq⟩ := mem_freudenthalCurlPotentialDirichletSubmodule_iff.mp hu
  exact mem_freudenthalCurlPotentialDirichletSubmodule_iff.mpr
    ⟨freudenthalCurlPotentialSubmodule_le_two_mul hN h2N k hmem, v,
      freudenthalCG0VecSubmodule_le_two_mul 3 N hN h2N k hv, hveq⟩

/-- First 3D discrete Stokes cochain map: `sobolevGradH2L` maps $S_h^{k+2}$ into
$\Sigma_{h,0}^k \le \Sigma_h^k$ with vanishing curl. -/
theorem sobolevGradH2L_mem_freudenthalCurlPotentialDirichletSubmodule {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {φ : Wkp volume (unitCubeOpens 3) 2 2} (hφ : φ ∈ freudenthalC1Submodule 3 N hN (k + 2)) :
    sobolevGradH2L φ ∈ freudenthalCurlPotentialDirichletSubmodule N hN k ∧
      sobolevH1CurlOpL (sobolevGradH2L φ) = 0 := by
  have hop : sobolevH1CurlOpL (sobolevGradH2L φ) = 0 := sobolevH1CurlOpL_sobolevGradH2L φ
  have hval : sobolevH1CurlValL (sobolevGradH2L φ) ∈ freudenthalCGVecSubmodule 3 N hN (k + 1) := by
    rw [mem_freudenthalCGVecSubmodule_iff]
    intro r; rw [sobolevH1CurlValL_sobolevGradH2L_apply]
    simpa only [show k + 2 - 1 = k + 1 by omega] using (mem_freudenthalC1Submodule_iff.mp hφ).2 r
  refine ⟨mem_freudenthalCurlPotentialDirichletSubmodule_iff.mpr
    ⟨mem_freudenthalCurlPotentialSubmodule_iff.mpr
      ⟨hval, hop.symm ▸ (freudenthalCGVecSubmodule 3 N hN k).zero_mem⟩,
      (0 : SobolevH10Vec (unitCubeOpens 3)), (freudenthalCG0VecSubmodule 3 N hN k).zero_mem,
      (sobolevH10VecInclL (Ω := unitCubeOpens 3)).map_zero.trans hop.symm⟩, hop⟩

/-- Second 3D discrete Stokes cochain map: `sobolevH1CurlOpL` maps $\Sigma_h^k$ into
$[CG_k]^3 \cap \ker(\mathrm{div})$. -/
theorem sobolevH1CurlOpL_mem_freudenthalCGVec_ker_div {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {u : SobolevH1Curl (unitCubeOpens 3)} (hu : u ∈ freudenthalCurlPotentialSubmodule N hN k) :
    sobolevH1CurlOpL u ∈ freudenthalCGVecSubmodule 3 N hN k ∧
      sobolevDivL (sobolevH1CurlOpL u) = 0 :=
  ⟨(mem_freudenthalCurlPotentialSubmodule_iff.mp hu).2, sobolevDivL_sobolevH1CurlOpL u⟩

/-- Dirichlet 3D discrete Stokes curl map: every $u \in \Sigma_{h,0}^k$ yields a unique
divergence-free discrete velocity $v \in [CG_{k,0}]^3$ with `sobolevH10VecInclL v = curl u`. -/
theorem existsUnique_sobolevH1CurlOpL_mem_freudenthalCG0Vec_ker_div {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    {u : SobolevH1Curl (unitCubeOpens 3)}
    (hu : u ∈ freudenthalCurlPotentialDirichletSubmodule N hN k) :
    ∃! v : ↥(freudenthalCG0VecSubmodule 3 N hN k),
      sobolevH10VecInclL v.1 = sobolevH1CurlOpL u ∧ sobolevDivH10L v.1 = 0 := by
  have h2 := (mem_freudenthalCurlPotentialDirichletSubmodule_iff.mp hu).2
  obtain ⟨v, hv, hveq⟩ := h2
  refine ⟨⟨v, hv⟩, ⟨hveq, by rw [sobolevDivH10L_apply, hveq, sobolevDivL_sobolevH1CurlOpL]⟩, ?_⟩
  rintro ⟨w, hw⟩ ⟨hweq, -⟩
  exact Subtype.ext <| PiLp.ext fun r ↦ Subtype.ext <| by
    have hr := congrArg (fun z : SobolevH1Vec (unitCubeOpens 3) ↦ z r) (hweq.trans hveq.symm)
    simpa only [sobolevH10VecInclL_apply] using hr

end DiscreteStokesComplex

/-! ### 3. Sharp Degree Inclusion $[S_h^{k+1}]^3 \subseteq \Sigma_h^k$ vs.
$[S_h^{k+2}]^3 \not\subseteq \Sigma_h^k$ -/

section DegreeSharpness

/-- Lower-order embedding $[W^{2,2}((0, 1)^3)]^3 \to H^1((0, 1)^3; \mathbb{R}^3)$ via
componentwise `Wkp.firstOrder 1`. -/
def w22VecToH1VecL :
    (Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) →ₗ[ℝ] SobolevH1Vec (unitCubeOpens 3) where
  toFun Φ := WithLp.toLp 2 fun r ↦ Wkp.firstOrder 1 (Φ r)
  map_add' Φ₁ Φ₂ := PiLp.ext fun r ↦ by
    change Wkp.firstOrder 1 (Φ₁ r + Φ₂ r) =
      Wkp.firstOrder 1 (Φ₁ r) + Wkp.firstOrder 1 (Φ₂ r)
    rw [← Wkp.firstOrderL_apply, map_add, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
  map_smul' c Φ := PiLp.ext fun r ↦ by
    change Wkp.firstOrder 1 (c • Φ r) = c • Wkp.firstOrder 1 (Φ r)
    rw [← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply]

@[simp, grind =]
theorem w22VecToH1VecL_apply (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) (r : Fin 3) :
    w22VecToH1VecL Φ r = Wkp.firstOrder 1 (Φ r) := by rfl

private lemma w1p_value_sub (u v : W1p volume (unitCubeOpens 3) 2) :
    W1p.value (u - v) = W1p.value u - W1p.value v :=
  Lp.ext <| by
    filter_upwards [W1p.value_sub_ae u v,
      Lp.coeFn_sub (W1p.value u) (W1p.value v)] with x h1 h2
    exact h1.trans h2.symm

private def w22CurlVec (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) :
    SobolevH1Vec (unitCubeOpens 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦ match r with
    | ⟨0, _⟩ => w22PartialDerivL 1 (Φ 2) - w22PartialDerivL 2 (Φ 1)
    | ⟨1, _⟩ => w22PartialDerivL 2 (Φ 0) - w22PartialDerivL 0 (Φ 2)
    | ⟨2, _⟩ => w22PartialDerivL 0 (Φ 1) - w22PartialDerivL 1 (Φ 0)

private theorem w22CurlVec_zero (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) :
    w22CurlVec Φ 0 = w22PartialDerivL 1 (Φ 2) - w22PartialDerivL 2 (Φ 1) := rfl

private theorem w22CurlVec_one (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) :
    w22CurlVec Φ 1 = w22PartialDerivL 2 (Φ 0) - w22PartialDerivL 0 (Φ 2) := rfl

private theorem w22CurlVec_two (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) :
    w22CurlVec Φ 2 = w22PartialDerivL 0 (Φ 1) - w22PartialDerivL 1 (Φ 0) := rfl

private lemma w1pPartialDerivL_firstOrder (i : Fin 3) (φ : Wkp volume (unitCubeOpens 3) 2 2) :
    w1pPartialDerivL i (Wkp.firstOrder 1 φ) = W1p.value (w22PartialDerivL i φ) := by
  rw [Wkp.firstOrder_one, ← value_w22PartialDerivL]

private theorem sobolevCurlL_w22VecToH1VecL_zero
    (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) :
    sobolevCurlL (w22VecToH1VecL Φ) 0 = sobolevH1VecValueL (w22CurlVec Φ) 0 := by
  calc sobolevCurlL (w22VecToH1VecL Φ) 0
      = w1pPartialDerivL 1 (w22VecToH1VecL Φ 2) -
          w1pPartialDerivL 2 (w22VecToH1VecL Φ 1) := sobolevCurlL_apply_zero _
    _ = W1p.value (w22PartialDerivL 1 (Φ 2)) - W1p.value (w22PartialDerivL 2 (Φ 1)) := by
          rw [w22VecToH1VecL_apply, w22VecToH1VecL_apply, w1pPartialDerivL_firstOrder,
            w1pPartialDerivL_firstOrder]
    _ = W1p.value (w22CurlVec Φ 0) := by rw [← w1p_value_sub, ← w22CurlVec_zero]
    _ = sobolevH1VecValueL (w22CurlVec Φ) 0 := (sobolevH1VecValueL_apply (w22CurlVec Φ) 0).symm

private theorem sobolevCurlL_w22VecToH1VecL_one
    (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) :
    sobolevCurlL (w22VecToH1VecL Φ) 1 = sobolevH1VecValueL (w22CurlVec Φ) 1 := by
  calc sobolevCurlL (w22VecToH1VecL Φ) 1
      = w1pPartialDerivL 2 (w22VecToH1VecL Φ 0) -
          w1pPartialDerivL 0 (w22VecToH1VecL Φ 2) := sobolevCurlL_apply_one _
    _ = W1p.value (w22PartialDerivL 2 (Φ 0)) - W1p.value (w22PartialDerivL 0 (Φ 2)) := by
          rw [w22VecToH1VecL_apply, w22VecToH1VecL_apply, w1pPartialDerivL_firstOrder,
            w1pPartialDerivL_firstOrder]
    _ = W1p.value (w22CurlVec Φ 1) := by rw [← w1p_value_sub, ← w22CurlVec_one]
    _ = sobolevH1VecValueL (w22CurlVec Φ) 1 := (sobolevH1VecValueL_apply (w22CurlVec Φ) 1).symm

private theorem sobolevCurlL_w22VecToH1VecL_two
    (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) :
    sobolevCurlL (w22VecToH1VecL Φ) 2 = sobolevH1VecValueL (w22CurlVec Φ) 2 := by
  calc sobolevCurlL (w22VecToH1VecL Φ) 2
      = w1pPartialDerivL 0 (w22VecToH1VecL Φ 1) -
          w1pPartialDerivL 1 (w22VecToH1VecL Φ 0) := sobolevCurlL_apply_two _
    _ = W1p.value (w22PartialDerivL 0 (Φ 1)) - W1p.value (w22PartialDerivL 1 (Φ 0)) := by
          rw [w22VecToH1VecL_apply, w22VecToH1VecL_apply, w1pPartialDerivL_firstOrder,
            w1pPartialDerivL_firstOrder]
    _ = W1p.value (w22CurlVec Φ 2) := by rw [← w1p_value_sub, ← w22CurlVec_two]
    _ = sobolevH1VecValueL (w22CurlVec Φ) 2 := (sobolevH1VecValueL_apply (w22CurlVec Φ) 2).symm

/-- **Positive inclusion $[S_h^{k+1}]^3 \subseteq \Sigma_h^k$**: every vector field with components
in $S_h^{k+1}$ lifts canonically into $\Sigma_h^k \le H^1(\mathrm{curl}, (0, 1)^3)$. -/
theorem exists_mem_freudenthalCurlPotentialSubmodule_of_mem_c1_succ {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2)
    (hΦ : ∀ r : Fin 3, Φ r ∈ freudenthalC1Submodule 3 N hN (k + 1)) :
    ∃ u ∈ freudenthalCurlPotentialSubmodule N hN k,
      sobolevH1CurlValL u = w22VecToH1VecL Φ := by
  let v : SobolevH1Vec (unitCubeOpens 3) := w22VecToH1VecL Φ
  let w : SobolevH1Vec (unitCubeOpens 3) := w22CurlVec Φ
  have hcurl_vw : sobolevCurlL v = sobolevH1VecValueL w :=
    piLp3_ext (sobolevCurlL_w22VecToH1VecL_zero Φ) (sobolevCurlL_w22VecToH1VecL_one Φ)
      (sobolevCurlL_w22VecToH1VecL_two Φ)
  have hgraph : WithLp.toLp 2 (v, w) ∈ sobolevH1CurlSubmodule (unitCubeOpens 3) :=
    (mem_sobolevH1CurlSubmodule_iff _).mpr hcurl_vw
  let u : SobolevH1Curl (unitCubeOpens 3) := ⟨WithLp.toLp 2 (v, w), hgraph⟩
  have hv_mem : sobolevH1CurlValL u ∈ freudenthalCGVecSubmodule 3 N hN (k + 1) := by
    rw [sobolevH1CurlValL_mk, mem_freudenthalCGVecSubmodule_iff]
    intro r; exact (mem_freudenthalC1Submodule_iff.mp (hΦ r)).1
  have hw_mem : sobolevH1CurlOpL u ∈ freudenthalCGVecSubmodule 3 N hN k := by
    rw [sobolevH1CurlOpL_mk, mem_freudenthalCGVecSubmodule_iff]
    have hpd (a b : Fin 3) :
        w22PartialDerivL a (Φ b) ∈ freudenthalScalarCGSubmodule 3 N hN k := by
      simpa only [Nat.add_sub_cancel] using (mem_freudenthalC1Submodule_iff.mp (hΦ b)).2 a
    intro r; rcases r with ⟨r, hr⟩
    match r, hr with
    | 0, _ => exact Submodule.sub_mem _ (hpd 1 2) (hpd 2 1)
    | 1, _ => exact Submodule.sub_mem _ (hpd 2 0) (hpd 0 2)
    | 2, _ => exact Submodule.sub_mem _ (hpd 0 1) (hpd 1 0)
  exact ⟨u, mem_freudenthalCurlPotentialSubmodule_iff.mpr ⟨hv_mem, hw_mem⟩,
    sobolevH1CurlValL_mk v w hgraph⟩

private lemma pow_coord_mem_polyFunSubmodule (d m : ℕ) (i : Fin d) :
    (fun x : Euc d ↦ (x i) ^ m) ∈ PolySub d m := by
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨(MvPolynomial.X i) ^ m, ?_, fun x ↦ by
    simp⟩
  rw [mem_restrictTotalDegree]
  exact (totalDegree_pow _ m).trans (by rw [totalDegree_X, mul_one])

private lemma univariate_poly_eval_ray (P : MvPolynomial (Fin 3) ℝ) (m : ℕ)
    (hP : P ∈ restrictTotalDegree (Fin 3) ℝ m) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ m ∧
      ∀ t : ℝ, MvPolynomial.eval (![t, t / 2, t / 4] : Fin 3 → ℝ) P = q.eval t := by
  let φ : Fin 3 → Polynomial ℝ := ![Polynomial.X, Polynomial.C (1 / 2) * Polynomial.X,
    Polynomial.C (1 / 4) * Polynomial.X]
  let q : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C φ P
  have hφ_deg : ∀ i : Fin 3, (φ i).natDegree ≤ 1 := fun i ↦ by
    fin_cases i
    · exact Polynomial.natDegree_X_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hq_deg : q.natDegree ≤ m := by
    rw [show q = ∑ s ∈ P.support, Polynomial.C (P.coeff s) * ∏ i ∈ s.support, (φ i) ^ s i by
      change (MvPolynomial.eval₂Hom Polynomial.C φ) P = _
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hprod : ∑ i ∈ s.support, ((φ i) ^ s i).natDegree ≤ s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (Polynomial.natDegree_pow_le).trans
        ((Nat.mul_le_mul_left (s i) (hφ_deg i)).trans_eq (mul_one _))
    rw [mem_restrictTotalDegree] at hP
    exact hprod.trans (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hs |>.trans hP)
  refine ⟨q, hq_deg, fun t ↦ ?_⟩
  have hcomp : Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C φ P) =
      MvPolynomial.eval (![t, t / 2, t / 4] : Fin 3 → ℝ) P := by
    change (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C φ) P =
      MvPolynomial.eval (![t, t / 2, t / 4] : Fin 3 → ℝ) P
    congr 1; apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp [φ, div_eq_inv_mul]
  exact hcomp.symm

private def monomPoly (k : ℕ) : Euc 3 → ℝ := fun x ↦ (x 0) ^ (k + 2)

private lemma monomPoly_mem (k : ℕ) : monomPoly k ∈ PolySub 3 (k + 2) :=
  pow_coord_mem_polyFunSubmodule 3 (k + 2) 0

private def monomW22 (k : ℕ) : Wkp volume (unitCubeOpens 3) 2 2 :=
  polyToW22 (monomPoly k) (monomPoly_mem k)

private def monomPhi (k : ℕ) : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2 :=
  fun r ↦ match r with | ⟨0, _⟩ => monomW22 k | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0

private theorem monomPhi_zero (k : ℕ) :
    w22VecToH1VecL (monomPhi k) 0 = Wkp.firstOrder 1 (monomW22 k) :=
  rfl

private theorem monomPhi_one (k : ℕ) : w22VecToH1VecL (monomPhi k) 1 = 0 := by
  change Wkp.firstOrder 1 (0 : Wkp volume (unitCubeOpens 3) 2 2) = 0
  rw [← Wkp.firstOrderL_apply, map_zero]

private theorem monomPhi_two (k : ℕ) : w22VecToH1VecL (monomPhi k) 2 = 0 := by
  change Wkp.firstOrder 1 (0 : Wkp volume (unitCubeOpens 3) 2 2) = 0
  rw [← Wkp.firstOrderL_apply, map_zero]

private lemma w1pPartialDerivL_monomW22_eq_zero (k : ℕ) {i : Fin 3} (hi : i ≠ 0) :
    w1pPartialDerivL i (Wkp.firstOrder 1 (monomW22 k)) = 0 := by
  dsimp only [monomW22]
  rw [Wkp.firstOrder_one, ← value_w22PartialDerivL]
  apply Lp.ext
  filter_upwards [value_w22PartialDerivL_polyToW22_ae (monomPoly_mem k) i,
    Lp.coeFn_zero ℝ 2 (volume.restrict (unitCubeOpen 3))] with x hx hz
  rw [hx, hz, Pi.zero_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
  have h0_proj : HasFDerivAt (fun y : Euc 3 ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt
  have hcomp : HasFDerivAt (monomPoly k) _ x := h0_proj.pow (k + 2)
  simp [hcomp.fderiv, hi.symm]

private theorem sobolevCurlL_monomPhi_zero (k : ℕ) :
    sobolevCurlL (w22VecToH1VecL (monomPhi k)) 0 =
      sobolevH1VecValueL (0 : SobolevH1Vec (unitCubeOpens 3)) 0 := by
  rw [ContinuousLinearMap.map_zero, sobolevCurlL_apply_zero, monomPhi_two, monomPhi_one,
    (w1pPartialDerivL _).map_zero, (w1pPartialDerivL _).map_zero, sub_self]
  rfl

private theorem sobolevCurlL_monomPhi_one (k : ℕ) :
    sobolevCurlL (w22VecToH1VecL (monomPhi k)) 1 =
      sobolevH1VecValueL (0 : SobolevH1Vec (unitCubeOpens 3)) 1 := by
  rw [ContinuousLinearMap.map_zero, sobolevCurlL_apply_one, monomPhi_zero, monomPhi_two,
    w1pPartialDerivL_monomW22_eq_zero k (by decide), (w1pPartialDerivL _).map_zero, sub_self]
  rfl

private theorem sobolevCurlL_monomPhi_two (k : ℕ) :
    sobolevCurlL (w22VecToH1VecL (monomPhi k)) 2 =
      sobolevH1VecValueL (0 : SobolevH1Vec (unitCubeOpens 3)) 2 := by
  rw [ContinuousLinearMap.map_zero, sobolevCurlL_apply_two, monomPhi_one, monomPhi_zero,
    (w1pPartialDerivL _).map_zero, w1pPartialDerivL_monomW22_eq_zero k (by decide), sub_self]
  rfl

private theorem sobolevCurlL_monomPhi (k : ℕ) :
    sobolevCurlL (w22VecToH1VecL (monomPhi k)) =
      sobolevH1VecValueL (0 : SobolevH1Vec (unitCubeOpens 3)) :=
  piLp3_ext (sobolevCurlL_monomPhi_zero k) (sobolevCurlL_monomPhi_one k)
    (sobolevCurlL_monomPhi_two k)

/-- **Sharp degree obstruction $[S_h^{k+2}]^3 \not\subseteq \Sigma_h^k$**: for every $N \ge 1$ and
$k \ge 0$, the explicit smooth monomial potential $\Psi_* = (x_0^{k+2}, 0, 0)$ belongs to
$[S_h^{k+2}]^3$ and lifts to $H^1(\mathrm{curl}, (0, 1)^3)$ with $\mathrm{curl}\, \Psi_* = 0$, yet
its $H^1$ field lies outside $[CG_{k+1}]^3$ and hence outside $\Sigma_h^k$. -/
theorem exists_mem_c1_add_two_not_mem_freudenthalCurlPotentialSubmodule {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    ∃ (Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2) (u : SobolevH1Curl (unitCubeOpens 3)),
      (∀ r : Fin 3, Φ r ∈ freudenthalC1Submodule 3 N hN (k + 2)) ∧
      sobolevH1CurlValL u = w22VecToH1VecL Φ ∧
      sobolevH1CurlOpL u = 0 ∧
      u ∉ freudenthalCurlPotentialSubmodule N hN k := by
  let p0 : Euc 3 → ℝ := monomPoly k
  have hp0 : p0 ∈ PolySub 3 (k + 2) := monomPoly_mem k
  let φ0 : Wkp volume (unitCubeOpens 3) 2 2 := monomW22 k
  let Φ : Fin 3 → Wkp volume (unitCubeOpens 3) 2 2 := monomPhi k
  have hΦ_mem : ∀ r : Fin 3, Φ r ∈ freudenthalC1Submodule 3 N hN (k + 2) := fun r ↦ by
    rcases r with ⟨r, hr⟩
    match r, hr with
    | 0, _ => exact polyToW22_mem_freudenthalC1Submodule hN hp0
    | 1, _ => exact Submodule.zero_mem _
    | 2, _ => exact Submodule.zero_mem _
  have hgraph : WithLp.toLp 2 (w22VecToH1VecL Φ, (0 : SobolevH1Vec (unitCubeOpens 3))) ∈
      sobolevH1CurlSubmodule (unitCubeOpens 3) :=
    (mem_sobolevH1CurlSubmodule_iff _).mpr (sobolevCurlL_monomPhi k)
  let u : SobolevH1Curl (unitCubeOpens 3) := ⟨WithLp.toLp 2 (w22VecToH1VecL Φ, 0), hgraph⟩
  refine ⟨Φ, u, hΦ_mem, sobolevH1CurlValL_mk _ _ hgraph, sobolevH1CurlOpL_mk _ _ hgraph,
    fun hu ↦ ?_⟩
  have hcg : Wkp.firstOrder 1 φ0 ∈ freudenthalScalarCGSubmodule 3 N hN (k + 1) := by
    have hvec := (mem_freudenthalCurlPotentialSubmodule_iff.mp hu).1
    rw [sobolevH1CurlValL_mk, mem_freudenthalCGVecSubmodule_iff] at hvec
    exact hvec 0
  obtain ⟨f, hf_cg, hf_ae⟩ := mem_freudenthalScalarCGSubmodule_iff.mp hcg
  have h0_mem : (0 : Fin 3 → ℤ) ∈ cubeBaseFinset 3 N := by
    rw [mem_cubeBaseFinset_iff]; intro r; exact ⟨le_rfl, Int.natCast_pos.mpr hN⟩
  obtain ⟨p, hp_mem, hfp⟩ := (isFreudenthalCGFun_iff.mp hf_cg).2 0 h0_mem 1
  obtain ⟨P, hP_deg, hP_eval⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp_mem
  have hae_eq : f =ᵐ[volume.restrict (unitCubeOpen 3)] p0 :=
    hf_ae.symm.trans (value_polyToW22_ae hp0)
  have hf_eq_p0 : Set.EqOn f p0 (unitCubeClosed 3) :=
    eqOn_unitCubeClosed_of_ae_eq hf_cg.continuousOn
      (polyFun_differentiable_and_gradient_mem hp0).1.continuous.continuousOn hae_eq
  obtain ⟨q, hq_deg, hq_eval⟩ := univariate_poly_eval_ray P (k + 1) hP_deg
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let rpoly : Polynomial ℝ := Polynomial.X ^ (k + 2) - q
  have hdeg_r : rpoly.natDegree = k + 2 := by
    have hlt : q.natDegree < (Polynomial.X ^ (k + 2) : Polynomial ℝ).natDegree := by
      rw [Polynomial.natDegree_X_pow]; omega
    rw [show rpoly = Polynomial.X ^ (k + 2) - q from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hr_ne : rpoly ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_r; omega
  have hroot : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / (N : ℝ)), Polynomial.IsRoot rpoly t :=
    fun t ⟨ht0, htN⟩ ↦ by
      let x : Euc 3 := WithLp.toLp 2 (fun r : Fin 3 ↦ match r with
        | ⟨0, _⟩ => t | ⟨1, _⟩ => t / 2 | ⟨2, _⟩ => t / 4)
      have hNt : (N : ℝ) * t ≤ 1 := (le_div_iff₀' hNpos).mp htN.le
      have hx_cell : x ∈ (freudenthalSimplex 3 N hN 0 1).closedInterior := by
        rw [mem_closedInterior_freudenthalSimplex_iff]
        refine ⟨fun r ↦ ?_, fun i j hij ↦ ?_⟩
        · simp only [Pi.zero_apply, Int.cast_zero, sub_zero]
          rcases r with ⟨r, hr⟩
          match r, hr with
          | 0, _ => exact ⟨mul_nonneg hNpos.le ht0.le, hNt⟩
          | 1, _ =>
            change 0 ≤ (N : ℝ) * (t / 2) ∧ (N : ℝ) * (t / 2) ≤ 1
            exact ⟨mul_nonneg hNpos.le (by linarith), by nlinarith⟩
          | 2, _ =>
            change 0 ≤ (N : ℝ) * (t / 4) ∧ (N : ℝ) * (t / 4) ≤ 1
            exact ⟨mul_nonneg hNpos.le (by linarith), by nlinarith⟩
        · simp only [Equiv.Perm.coe_one, id_eq, Pi.zero_apply, Int.cast_zero, sub_zero]
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          have hij' : i ≤ j := hij
          match i, hi, j, hj with
          | 0, _, 1, _ =>
            change (N : ℝ) * (t / 2) ≤ (N : ℝ) * t; nlinarith [mul_nonneg hNpos.le ht0.le]
          | 0, _, 2, _ =>
            change (N : ℝ) * (t / 4) ≤ (N : ℝ) * t; nlinarith [mul_nonneg hNpos.le ht0.le]
          | 1, _, 2, _ =>
            change (N : ℝ) * (t / 4) ≤ (N : ℝ) * (t / 2); nlinarith [mul_nonneg hNpos.le ht0.le]
          | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact le_rfl
          | 1, _, 0, _ | 2, _, 0, _ | 2, _, 1, _ => omega
      have hx_cl : x ∈ unitCubeClosed 3 :=
        closedInterior_freudenthalSimplex_subset_unitCubeClosed hN
          (mem_cubeBaseFinset_iff.mp h0_mem) 1 hx_cell
      have hfx : p0 x = p x := (hf_eq_p0 hx_cl).symm.trans (hfp hx_cell)
      have hx_vec : x.ofLp = ![t, t / 2, t / 4] := funext fun r ↦ by
        rcases r with ⟨r, hr⟩; match r, hr with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      have hpx : p x = q.eval t := (hP_eval x).trans (by rw [hx_vec]; exact hq_eval t)
      change (Polynomial.X ^ (k + 2) - q).eval t = 0
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← hpx, ← hfx]
      exact sub_self _
  have hinf : (Set.Ioo (0 : ℝ) (1 / (N : ℝ))).Infinite :=
    Set.Ioo_infinite (div_pos zero_lt_one hNpos)
  have hsub : Set.Ioo (0 : ℝ) (1 / (N : ℝ)) ⊆ (rpoly.roots.toFinset : Set ℝ) := fun t ht ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr (hroot t ht)))
  exact hinf ((Finset.finite_toSet _).subset hsub)

end DegreeSharpness

end FiniteElement

end
