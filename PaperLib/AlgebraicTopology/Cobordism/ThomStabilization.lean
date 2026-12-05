module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Stiefel–Borel Frame Moduli, Madsen–Tillmann Thom Stabilization, and Lefschetz Transfer Degree

Orthogonal-complement geometry of stabilized sphere-bundle subspaces in $\ell_2$ direct sums,
block-diagonal stabilization on general linear groups and Stiefel–Borel frame moduli, injectivity
and equivariance of the Madsen–Tillmann Thom stabilization map, and the Lefschetz–Dold–Puppe
computation of the sphere transfer degree.

## Main declarations

- `Cobordism.ThomStabilization.sphereBundleSubspace`,
  `Cobordism.ThomStabilization.orthogonalSphereBundleSubspaceEquiv`,
  `Cobordism.ThomStabilization.sphereBundleNorthPole`,
  `Cobordism.ThomStabilization.sphereBundleSouthPole`
- `Cobordism.ThomStabilization.matBlockEmbed`, `Cobordism.ThomStabilization.glBlockEmbed`,
  `Cobordism.ThomStabilization.frameExtendLinear`,
  `Cobordism.ThomStabilization.frameExtendLinearL2`, `Cobordism.ThomStabilization.glFrameAct`,
  `Cobordism.ThomStabilization.grassmannianDirectSumInclude`
- `Cobordism.ThomStabilization.BorelFrameModuli`,
  `Cobordism.ThomStabilization.borelClassifyingMap`,
  `Cobordism.ThomStabilization.StiefelBorelFrameModuli`,
  `Cobordism.ThomStabilization.borelStabilizationMap`,
  `Cobordism.ThomStabilization.FiberwiseThomQuotient`,
  `Cobordism.ThomStabilization.mtThetaStabilizationFibre`,
  `Cobordism.ThomStabilization.mtThetaStabilizationQuotientMap`
- `Cobordism.ThomStabilization.southPoleRadialField`,
  `Cobordism.ThomStabilization.northPoleRadialField`,
  `Cobordism.ThomStabilization.sphereEulerChar`, `ChainComplex.lefschetzTrace`,
  `ChainComplex.lefschetzTrace_eq_of_homotopy`,
  `Cobordism.ThomStabilization.doldPuppePullback`,
  `Cobordism.ThomStabilization.doldPuppeTransfer`,
  `Cobordism.ThomStabilization.sphereChainComplex`
-/

@[expose] public section

open scoped MatrixGroups

namespace Cobordism.ThomStabilization

/-! ### Stabilized sphere-bundle subspaces and orthogonal complements -/

section StabilizedSphereBundleSubspace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Direct-sum stabilization $W \mapsto \mathbb{R} \oplus W$ inside $\mathbb{R} \oplus_2 H$. -/
def sphereBundleSubspace (W : Submodule ℝ H) : Submodule ℝ (WithLp 2 (ℝ × H)) where
  carrier := {p | (WithLp.ofLp p).2 ∈ W}
  add_mem' ha hb := W.add_mem ha hb
  zero_mem' := W.zero_mem
  smul_mem' c _ hx := W.smul_mem c hx

/-- Membership characterization for `Cobordism.ThomStabilization.sphereBundleSubspace`. -/
@[simp, grind =] theorem mem_sphereBundleSubspace (W : Submodule ℝ H) (p : WithLp 2 (ℝ × H)) :
    p ∈ sphereBundleSubspace W ↔ (WithLp.ofLp p).2 ∈ W := Iff.rfl

/-- Membership in $(\mathbb{R} \oplus W)^\perp$: first coordinate $0$ and second in $W^\perp$. -/
@[simp, grind =]
theorem mem_orthogonal_sphereBundleSubspace (W : Submodule ℝ H) (q : WithLp 2 (ℝ × H)) :
    q ∈ (sphereBundleSubspace W)ᗮ ↔ (WithLp.ofLp q).1 = 0 ∧ (WithLp.ofLp q).2 ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun ⟨hq1, hq2⟩ u hu ↦ ?_⟩
  · have hp : WithLp.toLp 2 ((1 : ℝ), (0 : H)) ∈ sphereBundleSubspace W := W.zero_mem
    have h1 : (WithLp.ofLp q).1 = 0 := by simpa using h (WithLp.toLp 2 (1, 0)) hp
    refine ⟨h1, (Submodule.mem_orthogonal W _).mpr fun w hw ↦ ?_⟩
    have hpw : WithLp.toLp 2 ((0 : ℝ), w) ∈ sphereBundleSubspace W := hw
    simpa [h1] using h (WithLp.toLp 2 (0, w)) hpw
  · rw [WithLp.prod_inner_apply, hq1, inner_zero_right, zero_add]
    exact (Submodule.mem_orthogonal W (WithLp.ofLp q).2).mp hq2 (WithLp.ofLp u).2 hu

/-- Canonical linear isometry equivalence $(\mathbb{R} \oplus W)^\perp \simeq_{\ell_i} W^\perp$. -/
def orthogonalSphereBundleSubspaceEquiv (W : Submodule ℝ H) :
    ↥(sphereBundleSubspace W)ᗮ ≃ₗᵢ[ℝ] ↥Wᗮ where
  toFun q := ⟨(WithLp.ofLp q.1).2, ((mem_orthogonal_sphereBundleSubspace W q.1).mp q.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨WithLp.toLp 2 (0, w.1), (mem_orthogonal_sphereBundleSubspace W _).mpr ⟨rfl, w.2⟩⟩
  left_inv q := by
    rcases q with ⟨⟨_, _⟩, hq⟩
    obtain ⟨rfl, -⟩ := (mem_orthogonal_sphereBundleSubspace W _).mp hq; rfl
  right_inv _ := rfl
  norm_map' q := by
    rcases q with ⟨⟨r, _⟩, hq⟩
    have hr : r = 0 := ((mem_orthogonal_sphereBundleSubspace W _).mp hq).1
    rw [← Submodule.norm_coe, ← Submodule.norm_coe,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [hr]

/-- Underlying $H$-vector formula for `orthogonalSphereBundleSubspaceEquiv W`. -/
@[simp, grind =] theorem orthogonalSphereBundleSubspaceEquiv_apply_coe (W : Submodule ℝ H)
    (q : ↥(sphereBundleSubspace W)ᗮ) :
    ((orthogonalSphereBundleSubspaceEquiv W q : ↥Wᗮ) : H) = (WithLp.ofLp q.1).2 := rfl

/-- Underlying $\mathbb{R} \oplus_2 H$-vector formula for the inverse of
`orthogonalSphereBundleSubspaceEquiv W`. -/
@[simp, grind =] theorem orthogonalSphereBundleSubspaceEquiv_symm_apply_coe (W : Submodule ℝ H)
    (w : ↥Wᗮ) : (((orthogonalSphereBundleSubspaceEquiv W).symm w : ↥(sphereBundleSubspace W)ᗮ) :
      WithLp 2 (ℝ × H)) = WithLp.toLp 2 (0, w.1) := rfl

/-- For $r^2 = 1$, $(r, 0)$ lies on the unit sphere $S(\mathbb{R} \oplus W)$. -/
lemma sphereBundlePole_mem_sphere (W : Submodule ℝ H) {r : ℝ} (hr : r ^ 2 = 1) :
    (⟨WithLp.toLp 2 (r, (0 : H)), W.zero_mem⟩ : ↥(sphereBundleSubspace W)) ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, ← Submodule.norm_coe,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [hr]

/-- Canonical north pole $p_+ = (1, 0)$ in the unit sphere $S(\mathbb{R} \oplus W)$. -/
def sphereBundleNorthPole (W : Submodule ℝ H) : Metric.sphere (0 : ↥(sphereBundleSubspace W)) 1 :=
  ⟨⟨WithLp.toLp 2 (1, 0), W.zero_mem⟩, sphereBundlePole_mem_sphere W (one_pow 2)⟩

/-- Ambient $\mathbb{R} \oplus_2 H$-coordinate of `sphereBundleNorthPole W` is $(1, 0)$. -/
@[simp, grind =] theorem coe_sphereBundleNorthPole (W : Submodule ℝ H) :
    (((sphereBundleNorthPole W : ↥(sphereBundleSubspace W)) : WithLp 2 (ℝ × H))) =
      WithLp.toLp 2 (1, 0) := rfl

/-- Canonical south pole $p_- = (-1, 0)$ in the unit sphere $S(\mathbb{R} \oplus W)$. -/
def sphereBundleSouthPole (W : Submodule ℝ H) : Metric.sphere (0 : ↥(sphereBundleSubspace W)) 1 :=
  ⟨⟨WithLp.toLp 2 (-1, 0), W.zero_mem⟩, sphereBundlePole_mem_sphere W neg_one_sq⟩

/-- Ambient $\mathbb{R} \oplus_2 H$-coordinate of `sphereBundleSouthPole W` is $(-1, 0)$. -/
@[simp, grind =] theorem coe_sphereBundleSouthPole (W : Submodule ℝ H) :
    (((sphereBundleSouthPole W : ↥(sphereBundleSubspace W)) : WithLp 2 (ℝ × H))) =
      WithLp.toLp 2 (-1, 0) := rfl

/-- The poles $p_+ = (1, 0)$ and $p_- = (-1, 0)$ in $S(\mathbb{R} \oplus W)$ are distinct. -/
theorem sphereBundleNorthPole_ne_sphereBundleSouthPole (W : Submodule ℝ H) :
    sphereBundleNorthPole W ≠ sphereBundleSouthPole W := fun h ↦ by
  have h1 : (1 : ℝ) = -1 := by
    simpa using congrArg (fun x : Metric.sphere (0 : ↥(sphereBundleSubspace W)) 1 ↦
      (WithLp.ofLp ((x : ↥(sphereBundleSubspace W)) : WithLp 2 (ℝ × H))).1) h
  linarith
end StabilizedSphereBundleSubspace

/-! ### Block-diagonal general linear stabilization and frame actions -/

section FrameBlockExtension
/-- Index bijection $\mathrm{Unit} \oplus \mathrm{Fin}\, d \simeq \mathrm{Fin}(d + 1)$. -/
def finOneSumEquiv (d : ℕ) : Unit ⊕ Fin d ≃ Fin (d + 1) :=
  ⟨Sum.elim (fun _ ↦ 0) Fin.succ, Fin.cases (.inl ()) .inr,
    Sum.rec (fun ⟨⟩ ↦ rfl) Fin.cases_succ, Fin.cases rfl (fun _ ↦ rfl)⟩

/-- Definitional unfolding of `Cobordism.ThomStabilization.finOneSumEquiv`. -/
lemma finOneSumEquiv_def (d : ℕ) :
    finOneSumEquiv d =
      ⟨Sum.elim (fun _ ↦ 0) Fin.succ, Fin.cases (.inl ()) .inr,
        Sum.rec (fun ⟨⟩ ↦ rfl) Fin.cases_succ, Fin.cases rfl (fun _ ↦ rfl)⟩ := rfl

/-- `finOneSumEquiv d` sends the left summand `Sum.inl u` to `0`. -/
@[simp, grind =] lemma finOneSumEquiv_inl (d : ℕ) (u : Unit) :
    finOneSumEquiv d (.inl u) = 0 := rfl

/-- `finOneSumEquiv d` sends the right summand `Sum.inr i` to `i.succ`. -/
@[simp, grind =] lemma finOneSumEquiv_inr (d : ℕ) (i : Fin d) :
    finOneSumEquiv d (.inr i) = i.succ := rfl

/-- `(finOneSumEquiv d).symm` sends `0` to `Sum.inl ()`. -/
@[simp, grind =] lemma finOneSumEquiv_symm_zero (d : ℕ) :
    (finOneSumEquiv d).symm 0 = .inl () := rfl

/-- `(finOneSumEquiv d).symm` sends `i.succ` to `Sum.inr i`. -/
@[simp, grind =] lemma finOneSumEquiv_symm_succ (d : ℕ) (i : Fin d) :
    (finOneSumEquiv d).symm i.succ = .inr i := by simp [finOneSumEquiv]

variable {R : Type*} [CommRing R]

/-- Block-diagonal matrix embedding $A \mapsto 1 \oplus A$ in dimension $d + 1$. -/
def matBlockEmbed (d : ℕ) (A : Matrix (Fin d) (Fin d) R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.reindex (finOneSumEquiv d) (finOneSumEquiv d)
    (Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 0 A)

/-- Definitional unfolding of `Cobordism.ThomStabilization.matBlockEmbed`. -/
lemma matBlockEmbed_def (d : ℕ) (A : Matrix (Fin d) (Fin d) R) :
    matBlockEmbed d A =
      Matrix.reindex (finOneSumEquiv d) (finOneSumEquiv d)
        (Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 0 A) := rfl

/-- Top-left entry $(0, 0)$ of `matBlockEmbed d A` equals $1$. -/
@[simp, grind =] lemma matBlockEmbed_zero_zero (d : ℕ) (A : Matrix (Fin d) (Fin d) R) :
    matBlockEmbed d A 0 0 = 1 := rfl

/-- Top-row off-diagonal entries $(0, j + 1)$ of `matBlockEmbed d A` vanish. -/
@[simp, grind =] lemma matBlockEmbed_zero_succ (d : ℕ) (A : Matrix (Fin d) (Fin d) R) (j : Fin d) :
    matBlockEmbed d A 0 j.succ = 0 := by simp [matBlockEmbed]

/-- First-column off-diagonal entries $(i + 1, 0)$ of `matBlockEmbed d A` vanish. -/
@[simp, grind =] lemma matBlockEmbed_succ_zero (d : ℕ) (A : Matrix (Fin d) (Fin d) R) (i : Fin d) :
    matBlockEmbed d A i.succ 0 = 0 := by simp [matBlockEmbed]

/-- Lower-right block entry $(i + 1, j + 1)$ of `matBlockEmbed d A` equals $A_{i, j}$. -/
@[simp, grind =] lemma matBlockEmbed_succ_succ (d : ℕ) (A : Matrix (Fin d) (Fin d) R)
    (i j : Fin d) : matBlockEmbed d A i.succ j.succ = A i j := by simp [matBlockEmbed]

/-- `matBlockEmbed d` maps the identity matrix to the identity matrix. -/
@[simp, grind =] lemma matBlockEmbed_one (d : ℕ) :
    matBlockEmbed d (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  simp [matBlockEmbed, Matrix.fromBlocks_one]

/-- `matBlockEmbed d` preserves matrix multiplication. -/
@[simp, grind =] lemma matBlockEmbed_mul (d : ℕ) (A B : Matrix (Fin d) (Fin d) R) :
    matBlockEmbed d (A * B) = matBlockEmbed d A * matBlockEmbed d B := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [matBlockEmbed, finOneSumEquiv, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Block-diagonal stabilization $A \mapsto 1 \oplus A$ preserves matrix determinants. -/
@[simp, grind =] theorem det_matBlockEmbed (d : ℕ) (A : Matrix (Fin d) (Fin d) R) :
    (matBlockEmbed d A).det = A.det := by simp [matBlockEmbed, Matrix.det_fromBlocks_zero₂₁]

/-- Block-diagonal group homomorphism $\iota_d : \mathrm{GL}_d(R) \to \mathrm{GL}_{d+1}(R)$. -/
def glBlockEmbed (d : ℕ) : GL (Fin d) R →* GL (Fin (d + 1)) R :=
  Units.map ⟨⟨matBlockEmbed d, matBlockEmbed_one d⟩, matBlockEmbed_mul d⟩

/-- Underlying matrix of `glBlockEmbed d g` is `matBlockEmbed d g`. -/
@[simp, grind =] lemma coe_glBlockEmbed (d : ℕ) (g : GL (Fin d) R) :
    ((glBlockEmbed d g : GL (Fin (d + 1)) R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R) =
      matBlockEmbed d (g : Matrix (Fin d) (Fin d) R) := rfl

/-- Block-diagonal stabilization preserves unit determinants $\det(\iota_d(g)) = \det(g)$. -/
@[simp, grind =] theorem det_glBlockEmbed (d : ℕ) (g : GL (Fin d) R) :
    (glBlockEmbed d g).det = g.det := Units.ext (det_matBlockEmbed d (g : Matrix (Fin d) (Fin d) R))

variable {E : Type*} [AddCommMonoid E] [Module R E]

/-- Extended $(d + 1)$-frame $\widetilde{f}(w_0, w') = (w_0, f(w'))$. -/
def frameExtendLinear (d : ℕ) (f : (Fin d → R) →ₗ[R] E) : (Fin (d + 1) → R) →ₗ[R] R × E where
  toFun w := (w 0, f (fun i ↦ w i.succ))
  map_add' x y := Prod.ext rfl (map_add f (fun i ↦ x i.succ) (fun i ↦ y i.succ))
  map_smul' c x := Prod.ext rfl (map_smul f c (fun i ↦ x i.succ))

/-- Pointwise evaluation of `Cobordism.ThomStabilization.frameExtendLinear`. -/
@[simp, grind =] lemma frameExtendLinear_apply (d : ℕ) (f : (Fin d → R) →ₗ[R] E)
    (w : Fin (d + 1) → R) : frameExtendLinear d f w = (w 0, f (fun i ↦ w i.succ)) := rfl

/-- The extended $(d + 1)$-frame $\widetilde{f}$ is injective if and only if $f$ is injective. -/
@[simp, grind =] theorem frameExtendLinear_injective_iff (d : ℕ) (f : (Fin d → R) →ₗ[R] E) :
    Function.Injective (frameExtendLinear d f) ↔ Function.Injective f := by
  refine ⟨fun hinj u v huv ↦ funext fun i ↦ ?_, fun hinj u v huv ↦ funext (Fin.cases ?_ ?_)⟩
  · have h0 : frameExtendLinear d f (Fin.cons 0 u) = frameExtendLinear d f (Fin.cons 0 v) := by
      simp [frameExtendLinear_apply, huv]
    simpa using congr_fun (hinj h0) i.succ
  · exact congrArg Prod.fst huv
  · exact fun i ↦ congr_fun (hinj (congrArg Prod.snd huv)) i

/-- Left action $(g \cdot f)(v) = f(g^{-1} v)$ of $\mathrm{GL}_d(R)$ on $\mathrm{Hom}_R(R^d, E)$. -/
def glFrameAct (d : ℕ) (g : GL (Fin d) R) (f : (Fin d → R) →ₗ[R] E) : (Fin d → R) →ₗ[R] E :=
  f.comp (Matrix.toLin' ((g⁻¹ : GL (Fin d) R) : Matrix (Fin d) (Fin d) R))

/-- Definitional unfolding of `Cobordism.ThomStabilization.glFrameAct`. -/
lemma glFrameAct_def (d : ℕ) (g : GL (Fin d) R) (f : (Fin d → R) →ₗ[R] E) :
    glFrameAct d g f =
      f.comp (Matrix.toLin' ((g⁻¹ : GL (Fin d) R) : Matrix (Fin d) (Fin d) R)) := rfl

/-- Pointwise evaluation of `Cobordism.ThomStabilization.glFrameAct` at $v \in R^d$. -/
@[simp, grind =] lemma glFrameAct_apply (d : ℕ) (g : GL (Fin d) R)
    (f : (Fin d → R) →ₗ[R] E) (v : Fin d → R) :
    glFrameAct d g f v = f (Matrix.mulVec ((g⁻¹ : GL (Fin d) R) : Matrix (Fin d) (Fin d) R) v) :=
  rfl

/-- The identity element $1 \in \mathrm{GL}_d(R)$ acts trivially under `glFrameAct`. -/
@[simp, grind =] theorem glFrameAct_one (d : ℕ) (f : (Fin d → R) →ₗ[R] E) :
    glFrameAct d 1 f = f := by ext v; simp [glFrameAct]

/-- Multiplicativity $(g_1 g_2) \cdot f = g_1 \cdot (g_2 \cdot f)$ of `glFrameAct`. -/
theorem glFrameAct_mul (d : ℕ) (g₁ g₂ : GL (Fin d) R) (f : (Fin d → R) →ₗ[R] E) :
    glFrameAct d (g₁ * g₂) f = glFrameAct d g₁ (glFrameAct d g₂ f) := by
  ext v; simp [glFrameAct, mul_inv_rev]

/-- Scoped left scalar action of $\mathrm{GL}_d(R)$ on $\mathrm{Hom}_R(R^d, E)$ by inverse
precomposition. -/
scoped instance instSMulGeneralLinearGroupFrame (d : ℕ) :
    SMul (GL (Fin d) R) ((Fin d → R) →ₗ[R] E) :=
  ⟨glFrameAct d⟩

/-- Under the scoped frame action, $g \cdot f$ equals `glFrameAct d g f`. -/
@[simp, grind =] lemma generalLinearGroup_smul_frame (d : ℕ) (g : GL (Fin d) R)
    (f : (Fin d → R) →ₗ[R] E) : g • f = glFrameAct d g f := rfl

/-- Scoped distributive left multiplicative action of $\mathrm{GL}_d(R)$ on
$\mathrm{Hom}_R(R^d, E)$. -/
scoped instance instDistribMulActionGeneralLinearGroupFrame (d : ℕ) :
    DistribMulAction (GL (Fin d) R) ((Fin d → R) →ₗ[R] E) where
  one_smul := glFrameAct_one d
  mul_smul := glFrameAct_mul d
  smul_zero _ := LinearMap.ext fun _ ↦ by simp [glFrameAct]
  smul_add _ _ _ := LinearMap.ext fun _ ↦ by simp [glFrameAct]

/-- Equivariance $\widetilde{g \cdot f} = \iota_d(g) \cdot \widetilde{f}$ of `frameExtendLinear`. -/
@[simp, grind =] theorem frameExtendLinear_glFrameAct (d : ℕ) (g : GL (Fin d) R)
    (f : (Fin d → R) →ₗ[R] E) :
    frameExtendLinear d (glFrameAct d g f) =
      glFrameAct (d + 1) (glBlockEmbed d g) (frameExtendLinear d f) := by
  dsimp only [glFrameAct]; rw [← map_inv (glBlockEmbed d) g, coe_glBlockEmbed]
  refine LinearMap.ext fun w ↦ Prod.ext ?_ (congrArg f (funext fun i ↦ ?_)) <;>
    simp [frameExtendLinear, matBlockEmbed, finOneSumEquiv, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

private lemma toLin'_inv_toLin'_apply (d : ℕ) (g : GL (Fin d) R) (v : Fin d → R) :
    Matrix.toLin' (↑g⁻¹ : Matrix (Fin d) (Fin d) R)
      (Matrix.toLin' (↑g : Matrix (Fin d) (Fin d) R) v) = v := by
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]

/-- Precomposition by $g^{-1}$ preserves linear span $\mathrm{im}(g \cdot f) = \mathrm{im}(f)$. -/
@[simp, grind =] theorem range_glFrameAct (d : ℕ) (g : GL (Fin d) R) (f : (Fin d → R) →ₗ[R] E) :
    LinearMap.range (glFrameAct d g f) = LinearMap.range f := by
  ext y; simp only [LinearMap.mem_range, glFrameAct, LinearMap.coe_comp, Function.comp_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨Matrix.toLin' (↑g⁻¹ : Matrix (Fin d) (Fin d) R) v, hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨Matrix.toLin' (↑g : Matrix (Fin d) (Fin d) R) v,
      (congrArg f (toLin'_inv_toLin'_apply d g v)).trans hv⟩⟩

/-- Acting by $g \in \mathrm{GL}_d(R)$ preserves and reflects frame injectivity. -/
@[simp, grind =] theorem glFrameAct_injective_iff (d : ℕ) (g : GL (Fin d) R)
    (f : (Fin d → R) →ₗ[R] E) : Function.Injective (glFrameAct d g f) ↔ Function.Injective f := by
  refine ⟨fun hinj u v huv ↦ ?_, fun hinj u v huv ↦ ?_⟩
  · have h0 : glFrameAct d g f (Matrix.toLin' (↑g : Matrix (Fin d) (Fin d) R) u) =
        glFrameAct d g f (Matrix.toLin' (↑g : Matrix (Fin d) (Fin d) R) v) := by
      simp only [glFrameAct, LinearMap.coe_comp, Function.comp_apply, toLin'_inv_toLin'_apply, huv]
    simpa only [toLin'_inv_toLin'_apply] using
      congrArg (Matrix.toLin' (↑g⁻¹ : Matrix (Fin d) (Fin d) R)) (hinj h0)
  · have hg : ∀ w : Fin d → R, Matrix.toLin' (↑g : Matrix (Fin d) (Fin d) R)
        (Matrix.toLin' (↑g⁻¹ : Matrix (Fin d) (Fin d) R) w) = w := fun w ↦ by
      rw [← inv_inv g]; exact toLin'_inv_toLin'_apply d g⁻¹ w
    simpa only [hg] using congrArg (Matrix.toLin' (↑g : Matrix (Fin d) (Fin d) R)) (hinj huv)
end FrameBlockExtension

section GrassmannianDirectSum
variable (R E : Type*) [Semiring R] [AddCommMonoid E] [Module R E]

/-- Direct-sum Grassmannian inclusion $W \mapsto R \oplus W \le R \times E$. -/
def grassmannianDirectSumInclude (W : Submodule R E) : Submodule R (R × E) :=
  (⊤ : Submodule R R).prod W

variable {R E}

/-- Membership characterization for `Cobordism.ThomStabilization.grassmannianDirectSumInclude`. -/
@[simp, grind =] lemma mem_grassmannianDirectSumInclude (W : Submodule R E) (r : R) (x : E) :
    (r, x) ∈ grassmannianDirectSumInclude R E W ↔ x ∈ W := by simp [grassmannianDirectSumInclude]

/-- Every element $(r, 0)$ of $R \times \{0\}$ belongs to $R \oplus W$. -/
theorem fst_mem_grassmannianDirectSumInclude (W : Submodule R E) (r : R) :
    (r, (0 : E)) ∈ grassmannianDirectSumInclude R E W := by simp [grassmannianDirectSumInclude]

/-- The direct-sum Grassmannian inclusion $W \mapsto R \oplus W$ is injective on submodules. -/
theorem grassmannianDirectSumInclude_injective :
    Function.Injective (grassmannianDirectSumInclude R E) := fun W₁ W₂ h ↦ Submodule.ext fun x ↦ by
  rw [← mem_grassmannianDirectSumInclude W₁ (0 : R) x, h, mem_grassmannianDirectSumInclude]

/-- The direct-sum Grassmannian inclusion $W \mapsto R \oplus W$ is strictly order-preserving. -/
theorem grassmannianDirectSumInclude_strictMono : StrictMono (grassmannianDirectSumInclude R E) :=
  Monotone.strictMono_of_injective
    (fun W₁ W₂ hle ⟨r, x⟩ hp ↦ (mem_grassmannianDirectSumInclude W₂ r x).mpr
      (hle ((mem_grassmannianDirectSumInclude W₁ r x).mp hp)))
    grassmannianDirectSumInclude_injective

/-- Image span $\mathrm{im}(\widetilde{f}) = K \oplus \mathrm{im}(f)$ of an extended frame. -/
@[simp, grind =] theorem range_frameExtendLinear_eq_grassmannianDirectSumInclude
    {K F : Type*} [CommRing K] [AddCommMonoid F] [Module K F] (d : ℕ) (f : (Fin d → K) →ₗ[K] F) :
    LinearMap.range (frameExtendLinear d f) =
      grassmannianDirectSumInclude K F (LinearMap.range f) := by
  ext ⟨r, y⟩; simp only [LinearMap.mem_range, frameExtendLinear_apply, Prod.mk.injEq,
    mem_grassmannianDirectSumInclude]
  exact ⟨fun ⟨w, _, hw⟩ ↦ ⟨fun i ↦ w i.succ, hw⟩,
    fun ⟨u, hu⟩ ↦ ⟨Fin.cons r u, by simp, by simpa using hu⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pulling back $\mathbb{R} \oplus W$ along $\mathbb{R} \oplus_2 H \simeq \mathbb{R} \times H$. -/
@[simp, grind =] theorem comap_grassmannianDirectSumInclude_eq_sphereBundleSubspace
    (W : Submodule ℝ H) :
    (grassmannianDirectSumInclude ℝ H W).comap (WithLp.linearEquiv 2 ℝ (ℝ × H)).toLinearMap =
      sphereBundleSubspace W := by ext ⟨r, x⟩; simp

/-- Extended $(d + 1)$-frame $\widetilde{f}$ valued in $\mathbb{R} \oplus_2 H$. -/
def frameExtendLinearL2 (d : ℕ) (f : (Fin d → ℝ) →ₗ[ℝ] H) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] WithLp 2 (ℝ × H) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × H)).symm.toLinearMap.comp (frameExtendLinear d f)

/-- Pointwise evaluation of `Cobordism.ThomStabilization.frameExtendLinearL2`. -/
@[simp, grind =] lemma frameExtendLinearL2_apply (d : ℕ) (f : (Fin d → ℝ) →ₗ[ℝ] H)
    (w : Fin (d + 1) → ℝ) :
    frameExtendLinearL2 d f w = WithLp.toLp 2 (w 0, f (fun i ↦ w i.succ)) := rfl

/-- The $\ell_2$-valued extended $(d + 1)$-frame is injective if and only if $f$ is injective. -/
@[simp, grind =] theorem frameExtendLinearL2_injective_iff (d : ℕ) (f : (Fin d → ℝ) →ₗ[ℝ] H) :
    Function.Injective (frameExtendLinearL2 d f) ↔ Function.Injective f := by
  rw [frameExtendLinearL2, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    (WithLp.linearEquiv 2 ℝ (ℝ × H)).symm.injective.of_comp_iff, frameExtendLinear_injective_iff]

/-- Equivariance of `frameExtendLinearL2` with respect to `glBlockEmbed`. -/
@[simp, grind =] theorem frameExtendLinearL2_glFrameAct (d : ℕ) (g : GL (Fin d) ℝ)
    (f : (Fin d → ℝ) →ₗ[ℝ] H) :
    frameExtendLinearL2 d (glFrameAct d g f) =
      glFrameAct (d + 1) (glBlockEmbed d g) (frameExtendLinearL2 d f) :=
  LinearMap.ext fun w ↦
    congrArg (WithLp.toLp 2) (LinearMap.congr_fun (frameExtendLinear_glFrameAct d g f) w)

/-- The image of `frameExtendLinearL2 d f` equals `sphereBundleSubspace (LinearMap.range f)`. -/
@[simp, grind =] theorem range_frameExtendLinearL2_eq_sphereBundleSubspace (d : ℕ)
    (f : (Fin d → ℝ) →ₗ[ℝ] H) :
    LinearMap.range (frameExtendLinearL2 d f) = sphereBundleSubspace (LinearMap.range f) := by
  ext ⟨r, x⟩; simp only [LinearMap.mem_range, frameExtendLinearL2_apply, mem_sphereBundleSubspace]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨fun i ↦ w i.succ, congrArg (fun p ↦ (WithLp.ofLp p).2) hw⟩,
    fun ⟨u, hu⟩ ↦ ⟨Fin.cons r u, congrArg (WithLp.toLp 2) (Prod.ext (by simp) (by simpa using hu))⟩⟩
end GrassmannianDirectSum

/-! ### Borel frame moduli, Stiefel locus, and Madsen–Tillmann Thom stabilization -/

section BorelFrameModuli
section Defs
variable (d : ℕ) (F Θ : Type*) [AddCommGroup F] [Module ℝ F] [MulAction (GL (Fin d) ℝ) Θ]

/-- Diagonal $\mathrm{GL}_d(\mathbb{R})$-orbit relation on frames and tangential structures. -/
def BorelFrameRel (p q : ((Fin d → ℝ) →ₗ[ℝ] F) × Θ) : Prop :=
  ∃ g : GL (Fin d) ℝ, p.1 = glFrameAct d g q.1 ∧ p.2 = g • q.2

/-- Logical characterization of `Cobordism.ThomStabilization.BorelFrameRel`. -/
@[simp, grind =] lemma borelFrameRel_iff (p q : ((Fin d → ℝ) →ₗ[ℝ] F) × Θ) :
    BorelFrameRel d F Θ p q ↔ ∃ g : GL (Fin d) ℝ, p.1 = glFrameAct d g q.1 ∧ p.2 = g • q.2 :=
  Iff.rfl

/-- `BorelFrameRel` is an equivalence relation. -/
theorem equivalence_borelFrameRel : Equivalence (BorelFrameRel d F Θ) where
  refl _ := ⟨1, by simp, by simp⟩
  symm := fun ⟨g, hf, hx⟩ ↦
    ⟨g⁻¹, by rw [hf, ← glFrameAct_mul, inv_mul_cancel, glFrameAct_one], by rw [hx, inv_smul_smul]⟩
  trans := fun ⟨g₁, hf₁, hx₁⟩ ⟨g₂, hf₂, hx₂⟩ ↦
    ⟨g₁ * g₂, by rw [hf₁, hf₂, glFrameAct_mul], by rw [hx₁, hx₂, mul_smul]⟩

/-- Setoid on $\mathrm{Hom}_{\mathbb{R}}(\mathbb{R}^d, F) \times \Theta$ for `BorelFrameRel`. -/
def borelFrameSetoid : Setoid (((Fin d → ℝ) →ₗ[ℝ] F) × Θ) :=
  ⟨BorelFrameRel d F Θ, equivalence_borelFrameRel d F Θ⟩

/-- Borel frame moduli quotient $B_d(F, \Theta)$. -/
def BorelFrameModuli : Type _ := Quotient (borelFrameSetoid d F Θ)
end Defs

variable {d : ℕ} {F Θ : Type*} [AddCommGroup F] [Module ℝ F] [MulAction (GL (Fin d) ℝ) Θ]

/-- Quotient constructor sending $(f, x)$ to $[f, x] \in B_d(F, \Theta)$. -/
def borelFrameModuliMk (f : (Fin d → ℝ) →ₗ[ℝ] F) (x : Θ) : BorelFrameModuli d F Θ :=
  Quotient.mk (borelFrameSetoid d F Θ) (f, x)

/-- Diagonal $\mathrm{GL}_d(\mathbb{R})$-invariance $[g \cdot f, g \cdot x] = [f, x]$ in
`BorelFrameModuli`. -/
@[simp, grind =] theorem borelFrameModuliMk_glFrameAct_eq (g : GL (Fin d) ℝ)
    (f : (Fin d → ℝ) →ₗ[ℝ] F) (x : Θ) :
    borelFrameModuliMk (glFrameAct d g f) (g • x) = borelFrameModuliMk f x :=
  Quotient.sound ⟨g, rfl, rfl⟩

/-- Grassmannian classifier $\theta_d([f, x]) = \mathrm{im}(f)$ on $B_d(F, \Theta)$. -/
def borelClassifyingMap (b : BorelFrameModuli d F Θ) : Submodule ℝ F :=
  Quotient.liftOn b (fun p ↦ LinearMap.range p.1) fun _ p₂ ⟨g, hf, _⟩ ↦
    (congrArg LinearMap.range hf).trans (range_glFrameAct d g p₂.1)

/-- Evaluation of `borelClassifyingMap` on a class $[f, x]$ returns $\mathrm{im}(f)$. -/
@[simp, grind =] lemma borelClassifyingMap_mk (f : (Fin d → ℝ) →ₗ[ℝ] F) (x : Θ) :
    borelClassifyingMap (borelFrameModuliMk f x) = LinearMap.range f := rfl

/-- Every subspace $\theta_d(b)$ classified by `BorelFrameModuli` is finite-dimensional. -/
instance instFiniteDimensionalBorelClassifyingMap (b : BorelFrameModuli d F Θ) :
    FiniteDimensional ℝ ↥(borelClassifyingMap b) :=
  Quotient.inductionOn b fun p ↦ (inferInstance : FiniteDimensional ℝ ↥(LinearMap.range p.1))

/-- Predicate cutting out the injective Stiefel locus $B_d^{\mathrm{inj}}(F, \Theta)$. -/
def IsInjectiveBorelFrame (b : BorelFrameModuli d F Θ) : Prop :=
  Quotient.liftOn b (fun p ↦ Function.Injective p.1) fun _ p₂ ⟨g, hf, _⟩ ↦
    propext (hf ▸ glFrameAct_injective_iff d g p₂.1)

/-- A class $[f, x]$ lies in the injective Stiefel locus if and only if $f$ is injective. -/
@[simp, grind =] lemma isInjectiveBorelFrame_mk_iff (f : (Fin d → ℝ) →ₗ[ℝ] F) (x : Θ) :
    IsInjectiveBorelFrame (borelFrameModuliMk f x) ↔ Function.Injective f := Iff.rfl

variable (d F Θ) in
/-- Injective Stiefel–Borel moduli set $B_d^{\mathrm{inj}}(F, \Theta)$. -/
def StiefelBorelFrameModuli : Type _ := { b : BorelFrameModuli d F Θ // IsInjectiveBorelFrame b }

/-- Restricted Grassmannian classifier on $B_d^{\mathrm{inj}}(F, \Theta)$. -/
def stiefelBorelClassifyingMap (s : StiefelBorelFrameModuli d F Θ) : Submodule ℝ F :=
  borelClassifyingMap s.1

/-- Evaluation of `stiefelBorelClassifyingMap` on a subtype element `⟨b, hb⟩`. -/
@[simp, grind =] lemma stiefelBorelClassifyingMap_mk (b : BorelFrameModuli d F Θ)
    (hb : IsInjectiveBorelFrame b) : stiefelBorelClassifyingMap ⟨b, hb⟩ = borelClassifyingMap b :=
  rfl

/-- Every Stiefel–Borel class in $B_d^{\mathrm{inj}}(F, \Theta)$ has subspace dimension $d$. -/
@[simp] theorem finrank_stiefelBorelClassifyingMap (s : StiefelBorelFrameModuli d F Θ) :
    Module.finrank ℝ ↥(stiefelBorelClassifyingMap s) = d := by
  rcases s with ⟨b, hb⟩; induction b using Quotient.inductionOn with
  | h p => exact (LinearMap.finrank_range_of_inj hb).trans (Module.finrank_fin_fun ℝ)

section SymmetryMulAction
variable {M : Type*} [Monoid M] [MulAction M Θ] [SMulCommClass (GL (Fin d) ℝ) M Θ]

/-- Induced `MulAction` of a commuting monoid $M$ on $B_d(F, \Theta)$. -/
instance instMulActionBorelFrameModuli : MulAction M (BorelFrameModuli d F Θ) where
  smul m := Quotient.map (fun p ↦ (p.1, m • p.2)) fun _ p₂ ⟨g, hf, hx⟩ ↦
    ⟨g, hf, (congrArg (m • ·) hx).trans (smul_comm g m p₂.2).symm⟩
  one_smul := Quotient.ind fun p ↦ congrArg (borelFrameModuliMk p.1) (one_smul M p.2)
  mul_smul m₁ m₂ := Quotient.ind fun p ↦ congrArg (borelFrameModuliMk p.1) (mul_smul m₁ m₂ p.2)

/-- Action of $m \in M$ on a class $[f, x] \in B_d(F, \Theta)$ equals $[f, m \cdot x]$. -/
@[simp, grind =] lemma smul_borelFrameModuliMk (m : M) (f : (Fin d → ℝ) →ₗ[ℝ] F) (x : Θ) :
    m • borelFrameModuliMk f x = borelFrameModuliMk f (m • x) := rfl

/-- Acting by $m \in M$ preserves and reflects `IsInjectiveBorelFrame`. -/
@[simp, grind =] lemma isInjectiveBorelFrame_smul_iff (m : M) (b : BorelFrameModuli d F Θ) :
    IsInjectiveBorelFrame (m • b) ↔ IsInjectiveBorelFrame b :=
  Quotient.inductionOn b fun _ ↦ Iff.rfl

/-- Induced `MulAction` of a commuting monoid $M$ on $B_d^{\mathrm{inj}}(F, \Theta)$. -/
instance instMulActionStiefelBorelFrameModuli : MulAction M (StiefelBorelFrameModuli d F Θ) where
  smul m s := ⟨m • s.1, (isInjectiveBorelFrame_smul_iff m s.1).mpr s.2⟩
  one_smul s := Subtype.ext (one_smul M s.1)
  mul_smul m₁ m₂ s := Subtype.ext (mul_smul m₁ m₂ s.1)

/-- Strict invariance $\theta_d(m \cdot b) = \theta_d(b)$ of `borelClassifyingMap`. -/
@[simp, grind =] theorem borelClassifyingMap_smul (m : M) (b : BorelFrameModuli d F Θ) :
    borelClassifyingMap (m • b) = borelClassifyingMap b := Quotient.inductionOn b fun _ ↦ rfl

/-- Commuting monoid invariance of `stiefelBorelClassifyingMap`. -/
@[simp, grind =] theorem stiefelBorelClassifyingMap_smul (m : M)
    (s : StiefelBorelFrameModuli d F Θ) :
    stiefelBorelClassifyingMap (m • s) = stiefelBorelClassifyingMap s :=
  borelClassifyingMap_smul m s.1
end SymmetryMulAction

section BorelStabilization
variable {ΘBar : Type*} [MulAction (GL (Fin (d + 1)) ℝ) ΘBar] (uBar : Θ → ΘBar)
  (huBar : ∀ (g : GL (Fin d) ℝ) (x : Θ), uBar (g • x) = glBlockEmbed d g • uBar x)

/-- Borel stabilization map $B_d(F, \Theta) \to B_{d+1}(\mathbb{R} \times F, \overline{\Theta})$. -/
def borelStabilizationMap (b : BorelFrameModuli d F Θ) : BorelFrameModuli (d + 1) (ℝ × F) ΘBar :=
  Quotient.liftOn b (fun p ↦ borelFrameModuliMk (frameExtendLinear d p.1) (uBar p.2))
    fun _ p₂ ⟨g, hf, hx⟩ ↦ (congrArg₂ borelFrameModuliMk
      ((congrArg (frameExtendLinear d) hf).trans (frameExtendLinear_glFrameAct d g p₂.1))
      ((congrArg uBar hx).trans (huBar g p₂.2))).trans
      (borelFrameModuliMk_glFrameAct_eq (glBlockEmbed d g) (frameExtendLinear d p₂.1) (uBar p₂.2))

/-- Evaluation of `borelStabilizationMap` on a quotient class $[f, x]$. -/
@[simp, grind =] lemma borelStabilizationMap_mk (f : (Fin d → ℝ) →ₗ[ℝ] F) (x : Θ) :
    borelStabilizationMap uBar huBar (borelFrameModuliMk f x) =
      borelFrameModuliMk (frameExtendLinear d f) (uBar x) := rfl

/-- Borel stabilization covers `grassmannianDirectSumInclude`. -/
@[simp, grind =] theorem borelClassifyingMap_borelStabilizationMap (b : BorelFrameModuli d F Θ) :
    borelClassifyingMap (borelStabilizationMap uBar huBar b) =
      grassmannianDirectSumInclude ℝ F (borelClassifyingMap b) :=
  Quotient.inductionOn b fun p ↦ range_frameExtendLinear_eq_grassmannianDirectSumInclude d p.1

/-- Borel stabilization preserves and reflects `IsInjectiveBorelFrame`. -/
@[simp, grind =] theorem isInjectiveBorelFrame_borelStabilizationMap_iff
    (b : BorelFrameModuli d F Θ) :
    IsInjectiveBorelFrame (borelStabilizationMap uBar huBar b) ↔ IsInjectiveBorelFrame b :=
  Quotient.inductionOn b fun p ↦ frameExtendLinear_injective_iff d p.1

/-- Stiefel–Borel stabilization map on injective frame classes. -/
def stiefelBorelStabilizationMap (s : StiefelBorelFrameModuli d F Θ) :
    StiefelBorelFrameModuli (d + 1) (ℝ × F) ΘBar :=
  ⟨borelStabilizationMap uBar huBar s.1,
    (isInjectiveBorelFrame_borelStabilizationMap_iff uBar huBar s.1).mpr s.2⟩

/-- Stiefel–Borel stabilization covers `grassmannianDirectSumInclude`. -/
@[simp, grind =] theorem stiefelBorelClassifyingMap_stiefelBorelStabilizationMap
    (s : StiefelBorelFrameModuli d F Θ) :
    stiefelBorelClassifyingMap (stiefelBorelStabilizationMap uBar huBar s) =
      grassmannianDirectSumInclude ℝ F (stiefelBorelClassifyingMap s) :=
  borelClassifyingMap_borelStabilizationMap uBar huBar s.1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $\ell_2$ Borel stabilization map into $B_{d+1}(\mathbb{R} \oplus_2 H, \overline{\Theta})$. -/
def borelStabilizationMapL2 (b : BorelFrameModuli d H Θ) :
    BorelFrameModuli (d + 1) (WithLp 2 (ℝ × H)) ΘBar :=
  Quotient.liftOn b (fun p ↦ borelFrameModuliMk (frameExtendLinearL2 d p.1) (uBar p.2))
    fun _ p₂ ⟨g, hf, hx⟩ ↦ (congrArg₂ borelFrameModuliMk
      ((congrArg (frameExtendLinearL2 d) hf).trans (frameExtendLinearL2_glFrameAct d g p₂.1))
      ((congrArg uBar hx).trans (huBar g p₂.2))).trans
      (borelFrameModuliMk_glFrameAct_eq (glBlockEmbed d g) (frameExtendLinearL2 d p₂.1) (uBar p₂.2))

/-- Evaluation of `borelStabilizationMapL2` on a quotient class $[f, x]$. -/
@[simp, grind =] lemma borelStabilizationMapL2_mk (f : (Fin d → ℝ) →ₗ[ℝ] H) (x : Θ) :
    borelStabilizationMapL2 uBar huBar (borelFrameModuliMk f x) =
      borelFrameModuliMk (frameExtendLinearL2 d f) (uBar x) := rfl

/-- $\ell_2$ Borel stabilization covers `sphereBundleSubspace`. -/
@[simp, grind =] theorem borelClassifyingMap_borelStabilizationMapL2 (b : BorelFrameModuli d H Θ) :
    borelClassifyingMap (borelStabilizationMapL2 uBar huBar b) =
      sphereBundleSubspace (borelClassifyingMap b) :=
  Quotient.inductionOn b fun p ↦ range_frameExtendLinearL2_eq_sphereBundleSubspace d p.1

/-- $\ell_2$ Borel stabilization preserves and reflects `IsInjectiveBorelFrame`. -/
@[simp, grind =] theorem isInjectiveBorelFrame_borelStabilizationMapL2_iff
    (b : BorelFrameModuli d H Θ) :
    IsInjectiveBorelFrame (borelStabilizationMapL2 uBar huBar b) ↔ IsInjectiveBorelFrame b :=
  Quotient.inductionOn b fun p ↦ frameExtendLinearL2_injective_iff d p.1
end BorelStabilization
end BorelFrameModuli

section ThomSpaceStabilization
open OnePoint
variable {B : Type*}

/-- Pullback transport on $\sum_{b \in B} E(\theta(b))$ along $\theta(m \cdot b) = \theta(b)$. -/
def sigmaPullbackAct {M G : Type*} [SMul M B] {θ : B → G} {E : G → Type*}
    (m : M) (hθ : ∀ b : B, θ (m • b) = θ b) (p : Σ b : B, E (θ b)) : Σ b : B, E (θ b) :=
  ⟨m • p.1, (hθ p.1).symm ▸ p.2⟩

/-- Definitional unfolding of `Cobordism.ThomStabilization.sigmaPullbackAct`. -/
lemma sigmaPullbackAct_def {M G : Type*} [SMul M B] {θ : B → G} {E : G → Type*}
    (m : M) (hθ : ∀ b : B, θ (m • b) = θ b) (p : Σ b : B, E (θ b)) :
    sigmaPullbackAct m hθ p = ⟨m • p.1, (hθ p.1).symm ▸ p.2⟩ := rfl

/-- Base coordinate of `sigmaPullbackAct m hθ p` is $m \cdot p_1$. -/
@[simp, grind =] lemma sigmaPullbackAct_fst {M G : Type*} [SMul M B] {θ : B → G} {E : G → Type*}
    (m : M) (hθ : ∀ b : B, θ (m • b) = θ b) (p : Σ b : B, E (θ b)) :
    (sigmaPullbackAct m hθ p).1 = m • p.1 := rfl

/-- Fiber coordinate of `sigmaPullbackAct m hθ p` is transported along $(h_\theta(p_1))^{-1}$. -/
@[simp, grind =] lemma sigmaPullbackAct_snd {M G : Type*} [SMul M B] {θ : B → G} {E : G → Type*}
    (m : M) (hθ : ∀ b : B, θ (m • b) = θ b) (p : Σ b : B, E (θ b)) :
    (sigmaPullbackAct m hθ p).2 = (hθ p.1).symm ▸ p.2 := rfl

/-- Infinity-collapsing relation on $\sum_{b \in B} E(b)^+$ identifying all points $(b, \infty)$. -/
def FiberwiseThomRel (E : B → Type*) (p q : Σ b : B, OnePoint (E b)) : Prop :=
  p = q ∨ (p.2 = ∞ ∧ q.2 = ∞)

/-- Logical characterization of `Cobordism.ThomStabilization.FiberwiseThomRel`. -/
@[simp, grind =] lemma fiberwiseThomRel_iff (E : B → Type*) (p q : Σ b : B, OnePoint (E b)) :
    FiberwiseThomRel E p q ↔ p = q ∨ (p.2 = ∞ ∧ q.2 = ∞) := Iff.rfl

/-- `FiberwiseThomRel` is an equivalence relation on $\sum_{b \in B} E(b)^+$. -/
theorem equivalence_fiberwiseThomRel (E : B → Type*) : Equivalence (FiberwiseThomRel E) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun h1 ↦ Or.inl h1.symm) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
  trans := by
    rintro _ _ _ (rfl | ⟨hp, hq⟩) h2
    · exact h2
    · exact h2.elim (fun h ↦ h ▸ Or.inr ⟨hp, hq⟩) (fun ⟨_, hr⟩ ↦ Or.inr ⟨hp, hr⟩)

/-- Setoid on $\sum_{b \in B} E(b)^+$ collapsing the infinity section to a single basepoint. -/
def fiberwiseThomSetoid (E : B → Type*) : Setoid (Σ b : B, OnePoint (E b)) :=
  ⟨FiberwiseThomRel E, equivalence_fiberwiseThomRel E⟩

/-- Fiberwise pointed Thom quotient $\mathrm{Th}_B(E)$. -/
def FiberwiseThomQuotient (E : B → Type*) : Type _ := Quotient (fiberwiseThomSetoid E)

/-- Quotient projection $\sum_{b \in B} E(b)^+ \to \mathrm{Th}_B(E)$. -/
def fiberwiseThomMk (E : B → Type*) (p : Σ b : B, OnePoint (E b)) : FiberwiseThomQuotient E :=
  Quotient.mk (fiberwiseThomSetoid E) p

/-- All infinity fiber points represent the same basepoint class in `FiberwiseThomQuotient E`. -/
theorem fiberwiseThomMk_infty_eq (E : B → Type*) (b₁ b₂ : B) :
    fiberwiseThomMk E ⟨b₁, ∞⟩ = fiberwiseThomMk E ⟨b₂, ∞⟩ := Quotient.sound (Or.inr ⟨rfl, rfl⟩)

/-- Pullback transport on `FiberwiseThomQuotient` along $\theta(m \cdot b) = \theta(b)$. -/
def fiberwiseThomPullbackAct {M G : Type*} [SMul M B] (θ : B → G) (E : G → Type*)
    (m : M) (hθ : ∀ b : B, θ (m • b) = θ b) :
    FiberwiseThomQuotient (fun b ↦ E (θ b)) → FiberwiseThomQuotient (fun b ↦ E (θ b)) :=
  Quotient.map (sigmaPullbackAct (θ := θ) (E := fun x ↦ OnePoint (E x)) m hθ) fun p₁ p₂ h ↦ by
    rcases p₁ with ⟨b₁, z₁⟩; rcases p₂ with ⟨b₂, z₂⟩
    rcases h with h_eq | ⟨hz₁, hz₂⟩
    · cases h_eq; exact Or.inl rfl
    · dsimp only at hz₁ hz₂; subst hz₁ hz₂
      have key : ∀ {x y : G} (hxy : x = y),
          (hxy ▸ (∞ : OnePoint (E x)) : OnePoint (E y)) = ∞ := by rintro _ _ rfl; rfl
      exact Or.inr ⟨key (hθ b₁).symm, key (hθ b₂).symm⟩

/-- Evaluation of `fiberwiseThomPullbackAct` on a quotient class `[p]`. -/
@[simp, grind =] lemma fiberwiseThomPullbackAct_mk {M G : Type*} [SMul M B] (θ : B → G)
    (E : G → Type*) (m : M) (hθ : ∀ b : B, θ (m • b) = θ b) (p : Σ b : B, OnePoint (E (θ b))) :
    fiberwiseThomPullbackAct θ E m hθ (fiberwiseThomMk (fun b ↦ E (θ b)) p) =
      fiberwiseThomMk (fun b ↦ E (θ b))
        (sigmaPullbackAct (θ := θ) (E := fun x ↦ OnePoint (E x)) m hθ p) := rfl

/-- Functorial map $\mathrm{Th}_B(E_1) \to \mathrm{Th}_B(E_2)$ from pointed fiber maps. -/
def FiberwiseThomQuotient.map {E₁ E₂ : B → Type*}
    (f : ∀ b : B, OnePoint (E₁ b) → OnePoint (E₂ b)) (h_infty : ∀ b : B, f b ∞ = ∞) :
    FiberwiseThomQuotient E₁ → FiberwiseThomQuotient E₂ :=
  Quotient.map (fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ b : B, OnePoint (E₂ b))) fun p₁ p₂ h ↦
    h.elim (fun h' ↦ Or.inl (congrArg (fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ b : B, OnePoint (E₂ b))) h'))
      (fun ⟨hz₁, hz₂⟩ ↦ Or.inr ⟨hz₁ ▸ h_infty p₁.1, hz₂ ▸ h_infty p₂.1⟩)

/-- Evaluation of `FiberwiseThomQuotient.map` on a quotient class `[⟨b, z⟩]`. -/
@[simp, grind =] lemma FiberwiseThomQuotient.map_mk {E₁ E₂ : B → Type*}
    (f : ∀ b : B, OnePoint (E₁ b) → OnePoint (E₂ b)) (h_infty : ∀ b : B, f b ∞ = ∞)
    (b : B) (z : OnePoint (E₁ b)) :
    FiberwiseThomQuotient.map f h_infty (fiberwiseThomMk E₁ ⟨b, z⟩) =
      fiberwiseThomMk E₂ ⟨b, f b z⟩ := rfl

/-- Fiberwise injective pointed maps reflecting $\infty$ induce an injective Thom quotient map. -/
theorem FiberwiseThomQuotient.map_injective {E₁ E₂ : B → Type*}
    (f : ∀ b : B, OnePoint (E₁ b) → OnePoint (E₂ b)) (h_infty : ∀ b : B, f b ∞ = ∞)
    (h_inj : ∀ b : B, Function.Injective (f b))
    (h_refl : ∀ (b : B) (z : OnePoint (E₁ b)), f b z = ∞ ↔ z = ∞) :
    Function.Injective (FiberwiseThomQuotient.map f h_infty) := by
  refine Quotient.ind₂ fun ⟨b₁, z₁⟩ ⟨b₂, z₂⟩ h ↦ ?_
  rcases Quotient.exact h with h_eq | ⟨h₁, h₂⟩
  · rcases Sigma.mk.inj_iff.mp h_eq with ⟨rfl, hz⟩
    exact congrArg (fun z ↦ fiberwiseThomMk E₁ ⟨b₁, z⟩) (h_inj b₁ (eq_of_heq hz))
  · exact Quotient.sound (Or.inr ⟨(h_refl b₁ z₁).mp h₁, (h_refl b₂ z₂).mp h₂⟩)

/-- `FiberwiseThomQuotient.map` commutes with `fiberwiseThomPullbackAct`. -/
theorem FiberwiseThomQuotient.map_fiberwiseThomPullbackAct {M G : Type*} [SMul M B]
    (θ : B → G) {E₁ E₂ : G → Type*} (f : ∀ x : G, OnePoint (E₁ x) → OnePoint (E₂ x))
    (h_infty : ∀ x : G, f x ∞ = ∞) (m : M) (hθ : ∀ b : B, θ (m • b) = θ b)
    (q : FiberwiseThomQuotient (fun b ↦ E₁ (θ b))) :
    FiberwiseThomQuotient.map (fun b ↦ f (θ b)) (fun b ↦ h_infty (θ b))
      (fiberwiseThomPullbackAct θ E₁ m hθ q) =
      fiberwiseThomPullbackAct θ E₂ m hθ
        (FiberwiseThomQuotient.map (fun b ↦ f (θ b)) (fun b ↦ h_infty (θ b)) q) := by
  induction q using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨b, v⟩
    have key : ∀ {x y : G} (h : x = y) (w : OnePoint (E₁ x)), f y (h ▸ w) = h ▸ f x w := by
      rintro _ _ rfl _; rfl
    exact congrArg (fiberwiseThomMk (fun b ↦ E₂ (θ b)))
      (congrArg (Sigma.mk (m • b)) (key (hθ b).symm v))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Levelwise Madsen–Tillmann Thom quotient $\mathrm{Th}(\theta^\perp)$. -/
abbrev ThomSpaceQuotient (θ : B → Submodule ℝ H) : Type _ :=
  FiberwiseThomQuotient (fun b ↦ ↥(θ b)ᗮ)

/-- Once-suspended Thom quotient $\Sigma \mathrm{Th}(\theta^\perp)$. -/
abbrev SuspendedThomQuotient (θ : B → Submodule ℝ H) : Type _ :=
  FiberwiseThomQuotient (fun b ↦ ℝ × ↥(θ b)ᗮ)

/-- Stabilized sphere-bundle Thom fiber over $W \le H$. -/
abbrev SphereBundleThomFibre (W : Submodule ℝ H) : Type _ :=
  (Metric.sphere (0 : ↥(sphereBundleSubspace W)) 1 × ℝ) × ↥(sphereBundleSubspace W)ᗮ

/-- Stabilized sphere-bundle Thom quotient $\mathrm{Th}_S(\overline{\theta}^\perp)$. -/
abbrev SphereBundleThomQuotient (θ : B → Submodule ℝ H) : Type _ :=
  FiberwiseThomQuotient (fun b ↦ SphereBundleThomFibre (θ b))

/-- Fiberwise Madsen–Tillmann stabilization map $(t, w) \mapsto ((p_+, t), (0, w))$. -/
noncomputable def mtThetaStabilizationFibre (W : Submodule ℝ H) :
    OnePoint (ℝ × ↥Wᗮ) → OnePoint (SphereBundleThomFibre W) :=
  OnePoint.map fun p ↦
    ((sphereBundleNorthPole W, p.1), (orthogonalSphereBundleSubspaceEquiv W).symm p.2)

/-- `mtThetaStabilizationFibre W` preserves the basepoint $\infty$. -/
@[simp, grind =] theorem mtThetaStabilizationFibre_infty (W : Submodule ℝ H) :
    mtThetaStabilizationFibre W ∞ = ∞ := OnePoint.map_infty _

/-- On finite points $(t, w)$, `mtThetaStabilizationFibre W` sends $(t, w)$ to
$((p_+, t), (0, w))$. -/
@[simp, grind =] theorem mtThetaStabilizationFibre_some (W : Submodule ℝ H) (t : ℝ) (w : ↥Wᗮ) :
    mtThetaStabilizationFibre W (OnePoint.some (t, w)) =
      OnePoint.some ((sphereBundleNorthPole W, t),
        (orthogonalSphereBundleSubspaceEquiv W).symm w) := OnePoint.map_some _ (t, w)

/-- `mtThetaStabilizationFibre W z = ∞` if and only if $z = \infty$. -/
@[simp, grind =] theorem mtThetaStabilizationFibre_eq_infty_iff (W : Submodule ℝ H)
    (z : OnePoint (ℝ × ↥Wᗮ)) : mtThetaStabilizationFibre W z = ∞ ↔ z = ∞ :=
  OnePoint.rec (by simp) (fun ⟨_, _⟩ ↦ by simp) z

/-- Fiberwise injectivity of `mtThetaStabilizationFibre W`. -/
theorem mtThetaStabilizationFibre_injective (W : Submodule ℝ H) :
    Function.Injective (mtThetaStabilizationFibre W) := by
  refine OnePoint.rec (OnePoint.rec (fun _ ↦ rfl) fun _ h ↦ absurd h.symm (OnePoint.coe_ne_infty _))
    fun ⟨t₁, w₁⟩ ↦ OnePoint.rec (fun h ↦ absurd h (OnePoint.coe_ne_infty _)) fun ⟨t₂, w₂⟩ h ↦ ?_
  have h' := OnePoint.coe_injective h
  exact congrArg OnePoint.some (Prod.ext (congrArg (fun q ↦ q.1.2) h')
    ((orthogonalSphereBundleSubspaceEquiv W).symm.injective (congrArg Prod.snd h')))

/-- Global Madsen–Tillmann Thom stabilization map on pointed quotients. -/
noncomputable def mtThetaStabilizationQuotientMap (θ : B → Submodule ℝ H) :
    SuspendedThomQuotient θ → SphereBundleThomQuotient θ :=
  FiberwiseThomQuotient.map (fun b ↦ mtThetaStabilizationFibre (θ b))
    (fun b ↦ mtThetaStabilizationFibre_infty (θ b))

/-- Evaluation of `mtThetaStabilizationQuotientMap θ` on a quotient class `[⟨b, z⟩]`. -/
@[simp, grind =] lemma mtThetaStabilizationQuotientMap_mk (θ : B → Submodule ℝ H)
    (b : B) (z : OnePoint (ℝ × ↥(θ b)ᗮ)) :
    mtThetaStabilizationQuotientMap θ (fiberwiseThomMk (fun b ↦ ℝ × ↥(θ b)ᗮ) ⟨b, z⟩) =
      fiberwiseThomMk (fun b ↦ SphereBundleThomFibre (θ b))
        ⟨b, mtThetaStabilizationFibre (θ b) z⟩ := rfl

/-- Global injectivity of `mtThetaStabilizationQuotientMap`. -/
theorem mtThetaStabilizationQuotientMap_injective (θ : B → Submodule ℝ H) :
    Function.Injective (mtThetaStabilizationQuotientMap θ) :=
  FiberwiseThomQuotient.map_injective (fun b ↦ mtThetaStabilizationFibre (θ b))
    (fun b ↦ mtThetaStabilizationFibre_infty (θ b))
    (fun b ↦ mtThetaStabilizationFibre_injective (θ b))
    (fun b ↦ mtThetaStabilizationFibre_eq_infty_iff (θ b))

/-- Strict $M$-equivariance of `mtThetaStabilizationQuotientMap`. -/
@[simp, grind =] theorem mtThetaStabilizationQuotientMap_smul {M : Type*} [SMul M B]
    (θ : B → Submodule ℝ H) (m : M) (hθ : ∀ b : B, θ (m • b) = θ b)
    (q : SuspendedThomQuotient θ) :
    mtThetaStabilizationQuotientMap θ (fiberwiseThomPullbackAct θ (fun W ↦ ℝ × ↥Wᗮ) m hθ q) =
      fiberwiseThomPullbackAct θ SphereBundleThomFibre m hθ
        (mtThetaStabilizationQuotientMap θ q) :=
  FiberwiseThomQuotient.map_fiberwiseThomPullbackAct θ mtThetaStabilizationFibre
    mtThetaStabilizationFibre_infty m hθ q

/-- Unconditional $M$-equivariance of `mtThetaStabilizationQuotientMap` on `BorelFrameModuli`. -/
theorem borelMtThetaStabilizationQuotientMap_smul {d : ℕ} {Θ M : Type*}
    [MulAction (GL (Fin d) ℝ) Θ] [Monoid M] [MulAction M Θ] [SMulCommClass (GL (Fin d) ℝ) M Θ]
    (m : M) (q : SuspendedThomQuotient (borelClassifyingMap (d := d) (F := H) (Θ := Θ))) :
    let θ := borelClassifyingMap (d := d) (F := H) (Θ := Θ)
    mtThetaStabilizationQuotientMap θ
      (fiberwiseThomPullbackAct θ (fun W ↦ ℝ × ↥Wᗮ) m (borelClassifyingMap_smul m) q) =
      fiberwiseThomPullbackAct θ SphereBundleThomFibre m (borelClassifyingMap_smul m)
        (mtThetaStabilizationQuotientMap θ q) :=
  mtThetaStabilizationQuotientMap_smul _ m (borelClassifyingMap_smul m) q
end ThomSpaceStabilization

section BorelAndThomWitnesses
open OnePoint

/-- Positive and negative witnesses for `BorelFrameRel` in dimension $2$. -/
theorem borelFrameRel_witnesses :
    (∃ p q : ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) × GL (Fin 2) ℝ,
      p ≠ q ∧ BorelFrameRel 2 (Fin 2 → ℝ) (GL (Fin 2) ℝ) p q) ∧
    ¬ BorelFrameRel 2 (Fin 2 → ℝ) (GL (Fin 2) ℝ) (0, 1) (LinearMap.id, 1) := by
  refine ⟨?_, fun ⟨g, hg, _⟩ ↦ ?_⟩
  · let g : GL (Fin 2) ℝ := Units.map (Matrix.scalar (Fin 2)).toMonoidHom (-1)
    refine ⟨(glFrameAct 2 g LinearMap.id, g • 1), (LinearMap.id, 1), fun h ↦ ?_, ⟨g, rfl, rfl⟩⟩
    have h2 : (-1 : ℝ) = 1 := by
      simpa [g] using congrArg (fun u : GL (Fin 2) ℝ ↦ u.1 0 0) (congrArg Prod.snd h)
    linarith
  · dsimp only at hg
    have hinj : Function.Injective (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :=
      (glFrameAct_injective_iff 2 g LinearMap.id).mpr Function.injective_id |> (hg ▸ ·)
    exact zero_ne_one (congr_fun (hinj rfl : (0 : Fin 2 → ℝ) = fun _ ↦ (1 : ℝ)) 0)

/-- Positive and negative witnesses for `IsInjectiveBorelFrame` and `StiefelBorelFrameModuli`. -/
theorem isInjectiveBorelFrame_witnesses :
    (∃ s : StiefelBorelFrameModuli 2 (ℝ × (Fin 2 → ℝ)) (GL (Fin 2) ℝ),
      ⊥ < stiefelBorelClassifyingMap s ∧ stiefelBorelClassifyingMap s < ⊤) ∧
    ¬ IsInjectiveBorelFrame
        (borelFrameModuliMk (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (1 : GL (Fin 2) ℝ)) := by
  refine ⟨⟨⟨borelFrameModuliMk (LinearMap.inr ℝ ℝ (Fin 2 → ℝ)) 1,
    (isInjectiveBorelFrame_mk_iff _ _).mpr (Prod.mk_right_injective 0)⟩, ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [stiefelBorelClassifyingMap_mk, borelClassifyingMap_mk, bot_lt_iff_ne_bot, ne_eq,
      Submodule.eq_bot_iff]; push Not
    exact ⟨(0, 1), ⟨1, rfl⟩, fun h ↦ one_ne_zero (congr_fun (congrArg Prod.snd h) 0)⟩
  · rw [stiefelBorelClassifyingMap_mk, borelClassifyingMap_mk, lt_top_iff_ne_top, ne_eq,
      Submodule.eq_top_iff']; push Not
    exact ⟨(1, 0), fun ⟨_, hv⟩ ↦ zero_ne_one (congrArg Prod.fst hv)⟩
  · exact zero_ne_one (congr_fun (((isInjectiveBorelFrame_mk_iff _ _).mp h) rfl :
      (0 : Fin 2 → ℝ) = 1) 0)

/-- Positive and negative witnesses for `FiberwiseThomRel` and `ThomSpaceQuotient`. -/
theorem fiberwiseThomRel_witnesses :
    (∀ E : ℝ → Type*, ∃ p q : Σ b : ℝ, OnePoint (E b), p ≠ q ∧ FiberwiseThomRel E p q) ∧
    ∃ p q : Σ _ : ℝ, OnePoint ↥(⊥ : Submodule ℝ ℝ)ᗮ,
      ¬ FiberwiseThomRel _ p q ∧
        (fiberwiseThomMk _ p : ThomSpaceQuotient (fun _ : ℝ ↦ (⊥ : Submodule ℝ ℝ))) ≠
          fiberwiseThomMk _ q := by
  refine ⟨fun _ ↦ ⟨⟨0, ∞⟩, ⟨1, ∞⟩, fun h ↦ zero_ne_one (congrArg Sigma.fst h), Or.inr ⟨rfl, rfl⟩⟩,
    ?_⟩
  have hnot : ¬ FiberwiseThomRel (fun _ : ℝ ↦ ↥(⊥ : Submodule ℝ ℝ)ᗮ)
      ⟨0, OnePoint.some ⟨1, by simp⟩⟩ ⟨1, ∞⟩ := by
    rintro (h | ⟨h1, _⟩); · exact zero_ne_one (congrArg Sigma.fst h)
    · exact OnePoint.coe_ne_infty _ h1
  exact ⟨_, _, hnot, fun hq ↦ hnot (Quotient.exact hq)⟩
end BorelAndThomWitnesses

/-! ### Stereographic pole fields, Lefschetz trace, and sphere transfer degree -/

section PoincareHopfPoleIndices
/-- Outward stereographic radial vector field $V_-(x) = x$ on $\mathbb{R}^d$ near the south pole. -/
def southPoleRadialField (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x

/-- Pointwise evaluation of `Cobordism.ThomStabilization.southPoleRadialField`. -/
@[simp, grind =] lemma southPoleRadialField_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    southPoleRadialField d x = x := rfl

/-- Inward stereographic radial vector field $V_+(y) = -y$ on $\mathbb{R}^d$ near the north pole. -/
def northPoleRadialField (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := -y

/-- Pointwise evaluation of `Cobordism.ThomStabilization.northPoleRadialField`. -/
@[simp, grind =] lemma northPoleRadialField_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    northPoleRadialField d y = -y := rfl

/-- Jacobian determinant $\det(D_p V)$ of `fderiv ℝ V p` on $\mathbb{R}^d$. -/
noncomputable def jacobianDet {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.det (fderiv ℝ V p).toLinearMap

/-- Definitional unfolding of `Cobordism.ThomStabilization.jacobianDet`. -/
lemma jacobianDet_def {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d)) :
    jacobianDet V p = LinearMap.det (fderiv ℝ V p).toLinearMap := rfl

/-- At $0 \in \mathbb{R}^d$, the outward south-pole field satisfies $\det(D_0 V_-) = 1$. -/
@[simp, grind =] theorem jacobianDet_southPoleRadialField (d : ℕ) :
    jacobianDet (southPoleRadialField d) 0 = 1 := by
  have hf : fderiv ℝ (southPoleRadialField d) 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin d))).fderiv
  rw [jacobianDet, hf, ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- At $0 \in \mathbb{R}^d$, the inward north-pole field satisfies $\det(D_0 V_+) = (-1)^d$. -/
@[simp, grind =] theorem jacobianDet_northPoleRadialField (d : ℕ) :
    jacobianDet (northPoleRadialField d) 0 = (-1 : ℝ) ^ d := by
  have hf : fderiv ℝ (northPoleRadialField d) 0 =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    change fderiv ℝ (-(id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 0 = _
    exact (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin d))).neg.fderiv
  rw [jacobianDet, hf, ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.coe_id,
    ← neg_one_smul ℝ (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
    LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]

/-- Integer Euler characteristic $\chi(S^d) = 1 + (-1)^d \in \mathbb{Z}$ of the $d$-sphere $S^d$. -/
def sphereEulerChar (d : ℕ) : ℤ := 1 + (-1 : ℤ) ^ d

/-- Definitional unfolding of `Cobordism.ThomStabilization.sphereEulerChar`. -/
lemma sphereEulerChar_def (d : ℕ) : sphereEulerChar d = 1 + (-1 : ℤ) ^ d := rfl

/-- Every even-dimensional sphere $S^{2n}$ has Euler characteristic $2$. -/
@[simp, grind =] theorem sphereEulerChar_two_mul (n : ℕ) : sphereEulerChar (2 * n) = 2 := by
  rw [sphereEulerChar_def, pow_mul]; norm_num

/-- Every odd-dimensional sphere $S^{2n+1}$ has Euler characteristic $0$. -/
@[simp, grind =] theorem sphereEulerChar_two_mul_add_one (n : ℕ) :
    sphereEulerChar (2 * n + 1) = 0 := by rw [sphereEulerChar_def, pow_add, pow_mul]; norm_num

/-- Stereographic pole Jacobian determinants sum to $\chi(S^d) = 1 + (-1)^d$. -/
theorem jacobianDet_sum_poles_eq_sphereEulerChar (d : ℕ) :
    jacobianDet (southPoleRadialField d) 0 + jacobianDet (northPoleRadialField d) 0 =
      (sphereEulerChar d : ℝ) := by
  rw [jacobianDet_southPoleRadialField, jacobianDet_northPoleRadialField, sphereEulerChar_def]
  push_cast; rfl
end PoincareHopfPoleIndices
end Cobordism.ThomStabilization

section ChainComplexLefschetzTrace
open CategoryTheory
universe v u
namespace ChainComplex
variable (R : Type u) [CommRing R] (N : ℕ)

/-- Truncated Lefschetz trace $\Lambda_N(f) = \sum_{k=0}^N (-1)^k \mathrm{tr}_R(f_k) \in R$. -/
noncomputable def lefschetzTrace {C : ChainComplex (ModuleCat.{v} R) ℕ} (f : C ⟶ C) : R :=
  ∑ k ∈ Finset.range (N + 1), (-1 : R) ^ k * LinearMap.trace R (C.X k) (f.f k).hom

/-- Definitional unfolding of `ChainComplex.lefschetzTrace`. -/
lemma lefschetzTrace_def {C : ChainComplex (ModuleCat.{v} R) ℕ} (f : C ⟶ C) :
    lefschetzTrace R N f =
      ∑ k ∈ Finset.range (N + 1), (-1 : R) ^ k * LinearMap.trace R (C.X k) (f.f k).hom := rfl

/-- Conjugation invariance of `ChainComplex.lefschetzTrace` along $e : C \cong D$. -/
@[simp, grind =] theorem lefschetzTrace_congr {C D : ChainComplex (ModuleCat.{v} R) ℕ}
    (e : C ≅ D) (f : C ⟶ C) : lefschetzTrace R N (e.inv ≫ f ≫ e.hom) = lefschetzTrace R N f := by
  rw [lefschetzTrace_def, lefschetzTrace_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let ek : C.X k ≃ₗ[R] D.X k :=
    ((HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) k).mapIso e).toLinearEquiv
  have hconj : ((e.inv ≫ f ≫ e.hom).f k).hom = ek.conj (f.f k).hom := LinearMap.ext fun _ ↦ rfl
  rw [hconj, LinearMap.trace_conj']

/-- Truncated Lefschetz trace of $\mathrm{id}_C$ when $C_k$ is finite free for $k \le N$. -/
theorem lefschetzTrace_id_of_le (C : ChainComplex (ModuleCat.{v} R) ℕ)
    (hfree : ∀ k ≤ N, Module.Free R (C.X k)) (hfin : ∀ k ≤ N, Module.Finite R (C.X k)) :
    lefschetzTrace R N (𝟙 C) =
      ((∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank R (C.X k) : ℤ) : ℤ) : R) := by
  rw [lefschetzTrace_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have : Module.Free R (C.X k) := hfree k hkN
  have : Module.Finite R (C.X k) := hfin k hkN
  rw [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.trace_id]; push_cast; rfl

/-- Truncated Lefschetz trace of $\mathrm{id}_C$ on finite free chain complexes. -/
@[simp, grind =] theorem lefschetzTrace_id (C : ChainComplex (ModuleCat.{v} R) ℕ)
    [∀ k, Module.Free R (C.X k)] [∀ k, Module.Finite R (C.X k)] :
    lefschetzTrace R N (𝟙 C) =
      ((∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank R (C.X k) : ℤ) : ℤ) : R) :=
  lefschetzTrace_id_of_le R N C (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)

/-- Chain-homotopy invariance of `lefschetzTrace` when $\partial_{N+1} \circ h_{N,N+1} = 0$. -/
theorem lefschetzTrace_eq_of_homotopy {C : ChainComplex (ModuleCat.{v} R) ℕ}
    [∀ k, Module.Free R (C.X k)] [∀ k, Module.Finite R (C.X k)]
    {f g : C ⟶ C} (h : Homotopy f g)
    (htop : (C.d (N + 1) N).hom.comp (h.hom N (N + 1)).hom = 0) :
    lefschetzTrace R N f = lefschetzTrace R N g := by
  suffices hdiff : ∑ k ∈ Finset.range (N + 1),
      (-1 : R) ^ k * LinearMap.trace R (C.X k) ((f.f k).hom - (g.f k).hom) = 0 by
    rw [← sub_eq_zero, lefschetzTrace_def, lefschetzTrace_def, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [← mul_sub, ← map_sub]).trans hdiff
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * LinearMap.trace R (C.X k) ((f.f k).hom - (g.f k).hom) =
      (-1 : R) ^ n * LinearMap.trace R (C.X n)
        ((C.d (n + 1) n).hom.comp (h.hom n (n + 1)).hom) := fun n ↦ by
    induction n with
    | zero =>
      rw [Finset.sum_range_one, pow_zero, one_mul, one_mul]
      have hc0 := congr_arg ModuleCat.Hom.hom (h.comm 0)
      rw [dNext_eq_zero _ 0 (by simp), zero_add,
        prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel 1 0)] at hc0
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp] at hc0; rw [sub_eq_of_eq_add hc0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hcm := congr_arg ModuleCat.Hom.hom (h.comm (m + 1))
      rw [dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 1) m),
        prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 2) (m + 1))] at hcm
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp] at hcm
      rw [sub_eq_of_eq_add hcm, map_add, mul_add,
        LinearMap.trace_comp_comm' (h.hom m (m + 1)).hom (C.d (m + 1) m).hom, pow_succ]; ring
  rw [htele N, htop, map_zero, mul_zero]
end ChainComplex
end ChainComplexLefschetzTrace

namespace Cobordism.ThomStabilization
section DoldPuppeAndSphereTransfer
open CategoryTheory TensorProduct
universe w v u

section DoldPuppe
variable (R : Type u) [CommRing R] (C : ChainComplex (ModuleCat.{v} R) ℕ) (N : ℕ)
  (H : Type w) [AddCommGroup H] [Module R H]

/-- Dold–Puppe diagonal pullback $x \mapsto (\mathrm{id}_{C_k} \otimes x)_{0 \le k \le N}$. -/
noncomputable def doldPuppePullback : H →ₗ[R] ∀ k : Fin (N + 1), (C.X k →ₗ[R] C.X k) ⊗[R] H :=
  LinearMap.pi fun k : Fin (N + 1) ↦ TensorProduct.mk R (C.X k →ₗ[R] C.X k) H LinearMap.id

/-- Degree-$k$ coordinate of `doldPuppePullback R C N H x` is $\mathrm{id}_{C_k} \otimes x$. -/
@[simp, grind =] lemma doldPuppePullback_apply (x : H) (k : Fin (N + 1)) :
    doldPuppePullback R C N H x k = LinearMap.id ⊗ₜ[R] x := rfl

/-- Dold–Puppe alternating trace transfer on endomorphism-tensored modules. -/
noncomputable def doldPuppeTransfer :
    (∀ k : Fin (N + 1), (C.X k →ₗ[R] C.X k) ⊗[R] H) →ₗ[R] H :=
  ∑ k : Fin (N + 1), ((-1 : ℤ) ^ (k : ℕ)) •
    (((TensorProduct.lid R H).toLinearMap.comp ((LinearMap.trace R (C.X k)).rTensor H)).comp
      (LinearMap.proj k))

/-- Definitional unfolding of `Cobordism.ThomStabilization.doldPuppeTransfer`. -/
lemma doldPuppeTransfer_def : doldPuppeTransfer R C N H =
    ∑ k : Fin (N + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      (((TensorProduct.lid R H).toLinearMap.comp ((LinearMap.trace R (C.X k)).rTensor H)).comp
        (LinearMap.proj k)) := rfl

/-- Dold–Puppe composite $\tau^*(p^*(x))$ when $C_k$ is finite free for $k \le N$. -/
theorem doldPuppeTransfer_doldPuppePullback_of_le
    (hfree : ∀ k ≤ N, Module.Free R (C.X k)) (hfin : ∀ k ≤ N, Module.Finite R (C.X k)) (x : H) :
    doldPuppeTransfer R C N H (doldPuppePullback R C N H x) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank R (C.X k) : ℤ)) • x := by
  simp only [doldPuppeTransfer_def, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, doldPuppePullback_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
  rw [← Fin.sum_univ_eq_sum_range
    (fun k ↦ (-1 : ℤ) ^ k * (Module.finrank R (C.X k) : ℤ)), Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkN : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
  have : Module.Free R (C.X k) := hfree k hkN
  have : Module.Finite R (C.X k) := hfin k hkN
  rw [LinearMap.trace_id, mul_smul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul R]

/-- Dold–Puppe composite $\tau^*(p^*(x))$ on degreewise finite free chain complexes. -/
@[simp, grind =] theorem doldPuppeTransfer_doldPuppePullback
    [∀ k, Module.Free R (C.X k)] [∀ k, Module.Finite R (C.X k)] (x : H) :
    doldPuppeTransfer R C N H (doldPuppePullback R C N H x) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank R (C.X k) : ℤ)) • x :=
  doldPuppeTransfer_doldPuppePullback_of_le R C N H
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) x
end DoldPuppe

/-- Cellular basis $\mathcal{B}_d(k) = \{\epsilon \in \{0, 1\} \mid \epsilon \cdot d = k\}$. -/
abbrev SphereCellularBasis (d k : ℕ) : Type := { b : Bool // (if b then d else 0) = k }

/-- Degree-$k$ cellular chain module $C_k(S^d; R) = R^{\mathcal{B}_d(k)}$ of $S^d$. -/
abbrev SphereCellularChain (R : Type u) (d k : ℕ) : Type u := SphereCellularBasis d k → R

/-- Cellular chain complex $C_\bullet(S^d; R)$ with zero differentials. -/
def sphereChainComplex (R : Type u) [Ring R] (d : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of R (SphereCellularChain R d k)) (fun _ ↦ 0)
    (fun _ ↦ Limits.zero_comp)

/-- Definitional unfolding of `Cobordism.ThomStabilization.sphereChainComplex`. -/
lemma sphereChainComplex_def (R : Type u) [Ring R] (d : ℕ) :
    sphereChainComplex R d =
      ChainComplex.of (fun k ↦ ModuleCat.of R (SphereCellularChain R d k)) (fun _ ↦ 0)
        (fun _ ↦ Limits.zero_comp) := rfl

/-- Degree-$k$ chain module of `sphereChainComplex R d`. -/
@[simp, grind =] lemma sphereChainComplex_X (R : Type u) [Ring R] (d k : ℕ) :
    (sphereChainComplex R d).X k = ModuleCat.of R (SphereCellularChain R d k) := rfl

/-- Every differential of `sphereChainComplex R d` is zero. -/
@[simp, grind =] lemma sphereChainComplex_d (R : Type u) [Ring R] (d i j : ℕ) :
    (sphereChainComplex R d).d i j = 0 := by
  by_cases hrel : (ComplexShape.down ℕ).Rel i j
  · simp only [ComplexShape.down_Rel] at hrel; subst hrel
    dsimp [sphereChainComplex]; exact ChainComplex.of_d _ _ j
  · exact (sphereChainComplex R d).shape i j hrel

/-- Every degree of `sphereChainComplex R d` is a free $R$-module. -/
instance instModuleFreeSphereChainComplex (R : Type u) [CommRing R] (d k : ℕ) :
    Module.Free R ((sphereChainComplex R d).X k) :=
  inferInstanceAs (Module.Free R (SphereCellularChain R d k))

/-- Every degree of `sphereChainComplex R d` is finitely generated over $R$. -/
instance instModuleFiniteSphereChainComplex (R : Type u) [Ring R] (d k : ℕ) :
    Module.Finite R ((sphereChainComplex R d).X k) :=
  inferInstanceAs (Module.Finite R (SphereCellularChain R d k))

/-- Over nontrivial $R$, $C_k(S^d; R)$ has rank $\delta_{k, 0} + \delta_{k, d}$. -/
theorem finrank_sphereCellularChain (R : Type u) [CommRing R] [Nontrivial R] (d k : ℕ) :
    (Module.finrank R (SphereCellularChain R d k) : ℤ) =
      (if k = 0 then 1 else 0) + (if k = d then 1 else 0) := by
  rw [Module.finrank_pi, Fintype.card_subtype]
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv, Finset.filter_insert, Finset.filter_singleton]
  by_cases hk0 : k = 0
  · subst hk0; by_cases hd0 : d = 0 <;> simp [hd0, Ne.symm]
  · by_cases hkd : k = d
    · subst hkd; simp [hk0, Ne.symm hk0]
    · simp [hk0, hkd, Ne.symm hk0, Ne.symm hkd]

/-- Alternating rank sum of `sphereChainComplex R d` up to degree $d$ is $1 + (-1)^d$. -/
theorem sum_alt_finrank_sphereChainComplex (R : Type u) [CommRing R] [Nontrivial R]
    (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ k * (Module.finrank R ((sphereChainComplex R d).X k) : ℤ)) =
      sphereEulerChar d := by
  rw [sphereEulerChar_def, (Finset.sum_congr rfl fun k _ ↦
    congrArg ((-1 : ℤ) ^ k * ·) (finrank_sphereCellularChain R d k) :
      (∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ k * (Module.finrank R ((sphereChainComplex R d).X k) : ℤ)) = _)]
  simp_rw [mul_add, Finset.sum_add_distrib]; simp [Finset.mem_range]

/-- Sphere cellular Dold–Puppe transfer acts on $H$ as $(1 + (-1)^d) \cdot x$. -/
theorem doldPuppeTransfer_sphereChainComplex (R : Type u) [CommRing R] [Nontrivial R]
    (d : ℕ) (H : Type w) [AddCommGroup H] [Module R H] (x : H) :
    doldPuppeTransfer R (sphereChainComplex R d) d H
      (doldPuppePullback R (sphereChainComplex R d) d H x) = (1 + (-1 : ℤ) ^ d) • x := by
  rw [doldPuppeTransfer_doldPuppePullback, sum_alt_finrank_sphereChainComplex, sphereEulerChar_def]

/-- Even- and odd-dimensional sphere transfer degrees ($2x$ on $S^{2n}$ and $0$ on $S^{2n+1}$). -/
theorem doldPuppeTransfer_sphereChainComplex_parity (R : Type u) [CommRing R] [Nontrivial R]
    (n : ℕ) (H : Type w) [AddCommGroup H] [Module R H] (x : H) :
    doldPuppeTransfer R (sphereChainComplex R (2 * n)) (2 * n) H
      (doldPuppePullback R (sphereChainComplex R (2 * n)) (2 * n) H x) = (2 : ℤ) • x ∧
    doldPuppeTransfer R (sphereChainComplex R (2 * n + 1)) (2 * n + 1) H
      (doldPuppePullback R (sphereChainComplex R (2 * n + 1)) (2 * n + 1) H x) = 0 := by
  rw [doldPuppeTransfer_sphereChainComplex, doldPuppeTransfer_sphereChainComplex,
    ← sphereEulerChar_def, ← sphereEulerChar_def, sphereEulerChar_two_mul,
    sphereEulerChar_two_mul_add_one, zero_smul]
  exact ⟨rfl, rfl⟩

/-- Even-sphere witness on $\mathbb{Z}$: $(2 : \mathbb{Z}) \cdot 1 \neq 1$. -/
theorem doldPuppeTransfer_sphereChainComplex_int_even_ne_one (n : ℕ) :
    (2 : ℤ) • (1 : ℤ) ≠ (1 : ℤ) • (1 : ℤ) ∧
      doldPuppeTransfer ℤ (sphereChainComplex ℤ (2 * n)) (2 * n) ℤ
        (doldPuppePullback ℤ (sphereChainComplex ℤ (2 * n)) (2 * n) ℤ (1 : ℤ)) ≠
        (1 : ℤ) • (1 : ℤ) := by
  rw [(doldPuppeTransfer_sphereChainComplex_parity ℤ n ℤ 1).1]; exact ⟨by decide, by decide⟩
end DoldPuppeAndSphereTransfer
end Cobordism.ThomStabilization
