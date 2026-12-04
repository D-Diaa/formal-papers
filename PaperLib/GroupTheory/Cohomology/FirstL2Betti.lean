module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Schreier
public import PaperLib.GroupTheory.Index.FiniteIndexRigidity

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The First $L^2$-Betti Number and Finite-Index Rigidity

Elementary Hilbert-space theory of the first $L^2$-Betti number `firstL2Betti` of a finitely
generated discrete group via reduced $1$-cohomology with coefficients in `lp (fun _ : G ↦ ℝ) 2`,
under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.Cohomology.leftReg`, `PaperLib.GroupTheory.Cohomology.rightReg`,
  `PaperLib.GroupTheory.Cohomology.rightRegPi`, `PaperLib.GroupTheory.Cohomology.basisVec`:
  left/right regular representations on $\ell^2(G, \mathbb{R})$ and $\ell^2(G)^I$ and basis vectors.
* `PaperLib.GroupTheory.Cohomology.vonNeumannDim`: von Neumann dimension of closed subspaces.
* `PaperLib.GroupTheory.Cohomology.IsOneCocycle`, `PaperLib.GroupTheory.Cohomology.coboundaryMap`,
  `PaperLib.GroupTheory.Cohomology.cocycleSubmodule`,
  `PaperLib.GroupTheory.Cohomology.coboundarySubmodule`,
  `PaperLib.GroupTheory.Cohomology.harmonicSubmodule`: $1$-cocycles, coboundaries, and harmonics.
* `PaperLib.GroupTheory.Cohomology.firstL2BettiOfGen`,
  `PaperLib.GroupTheory.Cohomology.firstL2Betti`: first $L^2$-Betti number.

## Main results

* `PaperLib.GroupTheory.Cohomology.sum_norm_sq_eq_adjoint`,
  `PaperLib.GroupTheory.Cohomology.vonNeumannDim_eq_of_equivariant`: equivariant trace identity
  and polar-decomposition invariance of von Neumann dimension.
* `PaperLib.GroupTheory.Cohomology.firstL2BettiOfGen_eq`,
  `PaperLib.GroupTheory.Cohomology.firstL2Betti_eq_of_gen`,
  `PaperLib.GroupTheory.Cohomology.firstL2Betti_mulEquiv`,
  `PaperLib.GroupTheory.Cohomology.firstL2Betti_nonneg`,
  `PaperLib.GroupTheory.Cohomology.firstL2Betti_pos_iff`,
  `PaperLib.GroupTheory.Cohomology.firstL2Betti_subgroup`,
  `PaperLib.GroupTheory.Cohomology.isFiniteIndexRigid_of_firstL2Betti_pos`: invariance, positivity,
  finite-index multiplicativity via Eckmann--Shapiro, and finite-index rigidity.

## References

* M. E. B. Bekka and A. Valette, *Group cohomology, functional analysis and Kazhdan's property
  (T)*, J. Funct. Anal. 149 (1997), 273–296.
* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Springer, 2002.
* J. Peterson and A. Thom, *Group cocycles and the ring of affiliated operators*, Invent. Math.
  185 (2011), 561–592.
-/

public section

open scoped RealInnerProductSpace

universe u v w

namespace PaperLib.GroupTheory.Cohomology

/-! ### 1. Regular Representations and Standard Orthonormal Basis -/

private lemma memℓp_comp_equiv {α : Type u} {β : Type v} (e : α ≃ β)
    (f : lp (fun _ : β ↦ ℝ) 2) : Memℓp (fun x : α ↦ f (e x)) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  exact (e.summable_iff (f := fun y : β ↦ ‖(f : β → ℝ) y‖ ^ (2 : ENNReal).toReal)).mpr
    ((memℓp_gen_iff hpos).mp f.2)

private noncomputable def l2Pullback {α : Type u} {β : Type v} (e : α ≃ β) :
    lp (fun _ : β ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : α ↦ ℝ) 2 where
  toFun f := ⟨fun x ↦ f (e x), memℓp_comp_equiv e f⟩
  invFun g := ⟨fun y ↦ g (e.symm y), memℓp_comp_equiv e.symm g⟩
  left_inv f := by ext y; simp
  right_inv g := by ext x; simp
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    let f' : lp (fun _ : α ↦ ℝ) 2 := ⟨fun x ↦ f (e x), memℓp_comp_equiv e f⟩
    have h1 := lp.norm_rpow_eq_tsum hpos f'; have h2 := lp.norm_rpow_eq_tsum hpos f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have heq : ‖f'‖ ^ 2 = ‖f‖ ^ 2 := by rw [h1, h2]; exact e.tsum_eq (fun y ↦ ‖(f : β → ℝ) y‖ ^ 2)
    change ‖f'‖ = ‖f‖; nlinarith [norm_nonneg f', norm_nonneg f]

private noncomputable def piLpMapEquiv {E₁ E₂ : Type*} {I : Type v} [Fintype I]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (U : E₁ ≃ₗᵢ[ℝ] E₂) :
    PiLp 2 (fun _ : I ↦ E₁) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I ↦ E₂) where
  toFun v := WithLp.toLp 2 (fun i ↦ U (v.ofLp i))
  invFun w := WithLp.toLp 2 (fun i ↦ U.symm (w.ofLp i))
  left_inv v := by ext i; simp
  right_inv w := by ext i; simp
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  norm_map' v := by
    let v' : PiLp 2 (fun _ : I ↦ E₂) := WithLp.toLp 2 (fun i ↦ U (v.ofLp i))
    have h1 : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v', U.norm_map]
    change ‖v'‖ = ‖v‖; nlinarith [norm_nonneg v', norm_nonneg v]

/-- The left regular representation $\lambda_g$ of $G$ on $\ell^2(G, \mathbb{R})$,
$(\lambda_g f)(x) = f(g^{-1} x)$. -/
noncomputable def leftReg {G : Type u} [Group G] (g : G) :
    lp (fun _ : G ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : G ↦ ℝ) 2 := l2Pullback (Equiv.mulLeft g⁻¹)

/-- The right regular representation $\rho_g$ of $G$ on $\ell^2(G, \mathbb{R})$,
$(\rho_g f)(x) = f(x g)$. -/
noncomputable def rightReg {G : Type u} [Group G] (g : G) :
    lp (fun _ : G ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : G ↦ ℝ) 2 := l2Pullback (Equiv.mulRight g)

@[simp] theorem leftReg_apply {G : Type u} [Group G] (g : G) (f : lp (fun _ : G ↦ ℝ) 2) (x : G) :
    leftReg g f x = f (g⁻¹ * x) := by rfl

@[simp] theorem rightReg_apply {G : Type u} [Group G] (g : G) (f : lp (fun _ : G ↦ ℝ) 2) (x : G) :
    rightReg g f x = f (x * g) := by rfl

@[simp] theorem leftReg_one {G : Type u} [Group G] :
    leftReg (1 : G) = LinearIsometryEquiv.refl ℝ (lp (fun _ : G ↦ ℝ) 2) := by ext f x; simp

theorem leftReg_mul {G : Type u} [Group G] (g₁ g₂ : G) (f : lp (fun _ : G ↦ ℝ) 2) :
    leftReg (g₁ * g₂) f = leftReg g₁ (leftReg g₂ f) := by ext x; simp [mul_assoc]

@[simp] theorem rightReg_one {G : Type u} [Group G] :
    rightReg (1 : G) = LinearIsometryEquiv.refl ℝ (lp (fun _ : G ↦ ℝ) 2) := by ext f x; simp

theorem rightReg_mul {G : Type u} [Group G] (g₁ g₂ : G) (f : lp (fun _ : G ↦ ℝ) 2) :
    rightReg (g₁ * g₂) f = rightReg g₁ (rightReg g₂ f) := by ext x; simp [mul_assoc]

theorem leftReg_rightReg_comm {G : Type u} [Group G] (g h : G) (f : lp (fun _ : G ↦ ℝ) 2) :
    leftReg g (rightReg h f) = rightReg h (leftReg g f) := by ext x; simp [mul_assoc]

/-- The diagonal right regular representation of $G$ on $\ell^2(G)^I$. -/
noncomputable def rightRegPi {G : Type u} [Group G] {I : Type v} [Fintype I] (g : G) :
    PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) := piLpMapEquiv (rightReg g)

@[simp] theorem rightRegPi_apply {G : Type u} [Group G] {I : Type v} [Fintype I] (g : G)
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) (i : I) :
    (rightRegPi g v).ofLp i = rightReg g (v.ofLp i) := by rfl

@[simp] theorem rightRegPi_one {G : Type u} [Group G] {I : Type v} [Fintype I] :
    rightRegPi (G := G) (I := I) (1 : G) =
      LinearIsometryEquiv.refl ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) := by
  ext v i x; simp

theorem rightRegPi_mul {G : Type u} [Group G] {I : Type v} [Fintype I] (g₁ g₂ : G)
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    rightRegPi (g₁ * g₂) v = rightRegPi g₁ (rightRegPi g₂ v) := by ext i x; simp [mul_assoc]

theorem rightRegPi_symm_apply {G : Type u} [Group G] {I : Type v} [Fintype I] (g : G)
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    (rightRegPi g).symm v = rightRegPi g⁻¹ v := by
  apply (rightRegPi g).injective
  rw [(rightRegPi g).apply_symm_apply, ← rightRegPi_mul, mul_inv_cancel, rightRegPi_one]; rfl

/-- The standard orthonormal basis vector $\delta_{(i, g)}$ of $\ell^2(G)^I$. -/
noncomputable def basisVec {G : Type u} {I : Type v} (i : I) (g : G) :
    PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) :=
  WithLp.toLp 2 (fun j ↦ by
    classical exact if j = i then lp.single (E := fun _ : G ↦ ℝ) 2 g (1 : ℝ) else 0)

theorem basisVec_apply {G : Type u} {I : Type v} (i j : I) (g x : G) :
    (basisVec i g).ofLp j x = by classical exact if j = i ∧ x = g then 1 else 0 := by
  classical
  change (if j = i then lp.single (E := fun _ : G ↦ ℝ) 2 g (1 : ℝ) else 0) x =
    if j = i ∧ x = g then 1 else 0
  by_cases hji : j = i
  · by_cases hxg : x = g <;> simp [hji, hxg, lp.single_apply]
  · simp [hji]

theorem inner_basisVec {G : Type u} {I : Type v} [Fintype I]
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) (i : I) (g : G) :
    ⟪v, basisVec i g⟫ = v.ofLp i g := by
  classical
  rw [PiLp.inner_apply]
  have hterm : ∀ j : I, ⟪v.ofLp j, (basisVec i g).ofLp j⟫ =
      if j = i then v.ofLp i g else 0 := fun j ↦ by
    rw [lp.inner_eq_tsum]; split_ifs with hji
    · subst hji; rw [tsum_eq_single g]
      · simp [basisVec_apply]
      · intro x hx; simp [basisVec_apply, hx]
    · simp [basisVec_apply, hji]
  simp [hterm]

private lemma ite_one_zero_congr {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) :
    @ite ℝ p dp 1 0 = @ite ℝ q dq 1 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem rightRegPi_basisVec {G : Type u} [Group G] {I : Type v} [Fintype I]
    (h : G) (i : I) (g : G) :
    rightRegPi h (basisVec i g) = basisVec i (g * h⁻¹) := by
  ext j x; simp only [rightRegPi_apply, rightReg_apply, basisVec_apply]
  exact ite_one_zero_congr
    ⟨fun ⟨hj, hx⟩ ↦ ⟨hj, eq_mul_inv_of_mul_eq hx⟩, fun ⟨hj, hx⟩ ↦ ⟨hj, by simp [hx]⟩⟩

private lemma norm_sq_piLp_eq_sum_tsum_inner_basisVec {G : Type u} {I : Type v} [Fintype I]
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    ‖v‖ ^ 2 = ∑ i : I, ∑' g : G, ⟪v, basisVec i g⟫ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (v.ofLp i)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]; exact tsum_congr fun g ↦ by rw [inner_basisVec, Real.norm_eq_abs, sq_abs]

/-! ### 2. Von Neumann Dimension and Polar-Decomposition Invariance -/

/-- The von Neumann dimension $\dim_G(V) = \sum_{i \in I} \|P_V \delta_{(i, 1)}\|^2$ of a closed
subspace $V \subseteq \ell^2(G)^I$. -/
noncomputable def vonNeumannDim {G : Type u} [Group G] {I : Type v} [Fintype I]
    (V : Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)))
    [V.HasOrthogonalProjection] : ℝ :=
  ∑ i : I, ‖V.starProjection (basisVec i (1 : G))‖ ^ 2

theorem vonNeumannDim_nonneg {G : Type u} [Group G] {I : Type v} [Fintype I]
    (V : Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)))
    [V.HasOrthogonalProjection] : 0 ≤ vonNeumannDim V :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Equivariant Hilbert-Schmidt trace identity: for any bounded $\rho(G)$-equivariant operator
$T : \ell^2(G)^I \to \ell^2(G)^J$, $\sum_i \|T \delta_{(i, 1)}\|^2 =
\sum_j \|T^* \delta_{(j, 1)}\|^2$. -/
theorem sum_norm_sq_eq_adjoint {G : Type u} [Group G] {I : Type v} {J : Type w}
    [Fintype I] [Fintype J]
    (T : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) →L[ℝ]
      PiLp 2 (fun _ : J ↦ lp (fun _ : G ↦ ℝ) 2))
    (hT : ∀ (g : G) (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)),
      T (rightRegPi g v) = rightRegPi g (T v)) :
    ∑ i : I, ‖T (basisVec i (1 : G))‖ ^ 2 =
      ∑ j : J, ‖T.adjoint (basisVec j (1 : G))‖ ^ 2 := by
  have hinner : ∀ i j g, ⟪T (basisVec i (1 : G)), basisVec j g⟫ =
      ⟪T.adjoint (basisVec j (1 : G)), basisVec i g⁻¹⟫ := fun i j g ↦ by
    have hbg : basisVec j g = rightRegPi g⁻¹ (basisVec j (1 : G)) := by
      rw [rightRegPi_basisVec, inv_inv, one_mul]
    rw [hbg, ← (rightRegPi g).inner_map_map, ← rightRegPi_mul, mul_inv_cancel, rightRegPi_one]
    change ⟪(rightRegPi g) (T (basisVec i 1)), basisVec j 1⟫ = _
    rw [← hT g, rightRegPi_basisVec, one_mul, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm]
  calc ∑ i : I, ‖T (basisVec i (1 : G))‖ ^ 2
      = ∑ i : I, ∑ j : J, ∑' g : G, ⟪T (basisVec i (1 : G)), basisVec j g⟫ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ norm_sq_piLp_eq_sum_tsum_inner_basisVec _
    _ = ∑ j : J, ∑ i : I, ∑' g : G, ⟪T.adjoint (basisVec j (1 : G)), basisVec i g⁻¹⟫ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          tsum_congr fun g ↦ by rw [hinner]
    _ = ∑ j : J, ∑ i : I, ∑' h : G, ⟪T.adjoint (basisVec j (1 : G)), basisVec i h⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          (Equiv.inv G).tsum_eq (fun h : G ↦ ⟪T.adjoint (basisVec j (1 : G)), basisVec i h⟫ ^ 2)
    _ = ∑ j : J, ‖T.adjoint (basisVec j (1 : G))‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (norm_sq_piLp_eq_sum_tsum_inner_basisVec _).symm

private lemma starProjection_eq_zero_of_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Submodule ℝ E} [V.HasOrthogonalProjection] {x : E}
    (hx : x ∈ Vᗮ) : V.starProjection x = 0 :=
  LinearMap.mem_ker.mp (by rw [Submodule.ker_starProjection]; exact hx)

private lemma starProjection_eq_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V W : Submodule ℝ E} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (h : V = W) (x : E) : V.starProjection x = W.starProjection x := by subst h; congr

private lemma starProjection_map_equiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    [(V.map U.toLinearMap).HasOrthogonalProjection] (x : E) :
    (V.map U.toLinearMap).starProjection (U x) = U (V.starProjection x) := by
  have hmem : U (V.starProjection x) ∈ V.map U.toLinearMap :=
    ⟨V.starProjection x, Submodule.starProjection_apply_mem V x, rfl⟩
  have horth : U x - U (V.starProjection x) ∈ (V.map U.toLinearMap)ᗮ := by
    rw [← map_sub, Submodule.mem_orthogonal]; rintro _ ⟨v, hv, rfl⟩
    change ⟪U v, U (x - V.starProjection x)⟫ = 0; rw [U.inner_map_map]
    exact (Submodule.sub_starProjection_mem_orthogonal x) v hv
  have hsub := starProjection_eq_zero_of_mem_orthogonal horth
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hmem, sub_eq_zero] at hsub; exact hsub

private noncomputable def centralBinomCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * centralBinomCoeff n

private lemma centralBinomCoeff_pos (n : ℕ) : 0 < centralBinomCoeff n := by
  induction n with
  | zero => simp [centralBinomCoeff]
  | succ n ih => rw [centralBinomCoeff]; positivity

private lemma centralBinomCoeff_le_one (n : ℕ) : centralBinomCoeff n ≤ 1 := by
  induction n with
  | zero => simp [centralBinomCoeff]
  | succ n ih =>
    rw [centralBinomCoeff]
    have hfrac : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [centralBinomCoeff_pos n]

private lemma sum_centralBinomCoeff_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), centralBinomCoeff k * centralBinomCoeff (n - k) = 1 := by
  induction n with
  | zero => simp [centralBinomCoeff]
  | succ n ih =>
    let a : ℕ → ℝ := fun m ↦
      ∑ k ∈ Finset.range (m + 1), centralBinomCoeff k * centralBinomCoeff (m - k)
    have hdouble : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range (m + 1),
        (k : ℝ) * centralBinomCoeff k * centralBinomCoeff (m - k) = (m : ℝ) * a m := fun m ↦ by
      have hrefl : ∑ k ∈ Finset.range (m + 1),
            ((m - k : ℕ) : ℝ) * centralBinomCoeff k * centralBinomCoeff (m - k) =
          ∑ k ∈ Finset.range (m + 1),
            (k : ℝ) * centralBinomCoeff k * centralBinomCoeff (m - k) := by
        rw [← Finset.sum_range_reflect (fun k ↦
          (k : ℝ) * centralBinomCoeff k * centralBinomCoeff (m - k)) (m + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Nat.add_sub_cancel_right,
          Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
      have h2 : 2 * ∑ k ∈ Finset.range (m + 1),
            (k : ℝ) * centralBinomCoeff k * centralBinomCoeff (m - k) =
          (∑ k ∈ Finset.range (m + 1),
            (k : ℝ) * centralBinomCoeff k * centralBinomCoeff (m - k)) +
          ∑ k ∈ Finset.range (m + 1),
            ((m - k : ℕ) : ℝ) * centralBinomCoeff k * centralBinomCoeff (m - k) := by
        rw [hrefl]; ring
      rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    have hstep : ((n + 1 : ℕ) : ℝ) * a (n + 1) = ((n + 1 : ℕ) : ℝ) * a n := by
      rw [← hdouble (n + 1), Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hshift : ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℝ) *
            centralBinomCoeff (j + 1) * centralBinomCoeff (n + 1 - (j + 1)) =
          ∑ j ∈ Finset.range (n + 1),
            ((j : ℝ) * centralBinomCoeff j * centralBinomCoeff (n - j) +
              (1 / 2 : ℝ) * (centralBinomCoeff j * centralBinomCoeff (n - j))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, centralBinomCoeff]
        have hne : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hne]
      rw [hshift, Finset.sum_add_distrib, mul_add, hdouble n, ← Finset.mul_sum]
      change (n : ℝ) * a n + 2 * ((1 / 2 : ℝ) * a n) = ((n + 1 : ℕ) : ℝ) * a n; push_cast; ring
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hstep).trans ih

private lemma opNorm_le_of_psd_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {D : V →L[ℝ] V} (hDadj : D.adjoint = D) {r : ℝ} (hr : 0 ≤ r)
    (hDlo : ∀ v : V, 0 ≤ ⟪D v, v⟫) (hDhi : ∀ v : V, ⟪D v, v⟫ ≤ r * ‖v‖ ^ 2) : ‖D‖ ≤ r := by
  have hsym : ∀ u v : V, ⟪D u, v⟫ = ⟪D v, u⟫ := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hDadj, real_inner_comm]
  have hcs : ∀ u v : V, ⟪D v, u⟫ ^ 2 ≤ ⟪D v, v⟫ * ⟪D u, u⟫ := fun u v ↦ by
    have hquad : ∀ t : ℝ, 0 ≤ ⟪D v, v⟫ * t ^ 2 + (2 * ⟪D v, u⟫) * t + ⟪D u, u⟫ := fun t ↦ by
      have h0 := hDlo (u + t • v)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at h0
      rw [hsym u v] at h0; linarith
    by_cases hv : ⟪D v, v⟫ = 0
    · have hzero : ⟪D v, u⟫ = 0 := by
        by_contra hne
        have h := hquad (-(⟪D u, u⟫ + 1) / (2 * ⟪D v, u⟫))
        rw [hv, zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)] at h; linarith
      rw [hzero, hv, zero_mul]; norm_num
    · have hvpos : 0 < ⟪D v, v⟫ := lt_of_le_of_ne (hDlo v) (Ne.symm hv)
      have hmin := hquad (-⟪D v, u⟫ / ⟪D v, v⟫)
      have hcalc : ⟪D v, v⟫ * (-⟪D v, u⟫ / ⟪D v, v⟫) ^ 2 +
          2 * ⟪D v, u⟫ * (-⟪D v, u⟫ / ⟪D v, v⟫) + ⟪D u, u⟫ =
          (⟪D v, v⟫ * ⟪D u, u⟫ - ⟪D v, u⟫ ^ 2) / ⟪D v, v⟫ := by field_simp [hvpos.ne']; ring
      rw [hcalc, div_nonneg_iff] at hmin; rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  refine ContinuousLinearMap.opNorm_le_bound D hr fun v ↦ ?_
  by_cases hDv : ‖D v‖ = 0
  · rw [hDv]; positivity
  · have hDvpos : 0 < ‖D v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDv)
    have h4 : ‖D v‖ ^ 4 ≤ (r * ‖v‖) ^ 2 * ‖D v‖ ^ 2 := by
      have h3 := mul_le_mul (hDhi v) (hDhi (D v)) (hDlo (D v)) (by positivity)
      calc ‖D v‖ ^ 4 = ⟪D v, D v⟫ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
        _ ≤ ⟪D v, v⟫ * ⟪D (D v), D v⟫ := hcs (D v) v
        _ ≤ (r * ‖v‖) ^ 2 * ‖D v‖ ^ 2 := by linarith
    have h2 : ‖D v‖ ^ 2 ≤ (r * ‖v‖) ^ 2 := by nlinarith [sq_pos_of_pos hDvpos]
    nlinarith [norm_nonneg (D v), mul_nonneg hr (norm_nonneg v)]

private lemma one_sub_mul_tsum_pow {R : Type*} [NormedRing R] [CompleteSpace R]
    (h1 : ‖(1 : R)‖ ≤ 1) {D : R} (hD : ‖D‖ < 1) : (1 - D) * (∑' n : ℕ, D ^ n) = 1 := by
  have hpow_le : ∀ n : ℕ, ‖D ^ n‖ ≤ ‖D‖ ^ n := fun n ↦ by
    cases n with
    | zero => simpa using h1
    | succ n => exact norm_pow_le' D (Nat.succ_pos n)
  have hsum := (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow_le
    (summable_geometric_of_lt_one (norm_nonneg D) hD))).hasSum
  have htele : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 - D) * D ^ n = 1 - D ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, sub_mul, one_mul, pow_succ']; abel
  have hpow0 : Filter.Tendsto (fun N : ℕ ↦ D ^ N) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg D) hD))
  refine tendsto_nhds_unique (hsum.mul_left (1 - D)).tendsto_sum_nat ?_
  simp_rw [htele]; simpa using tendsto_const_nhds.sub hpow0

private lemma opNorm_pos_of_apply_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} {x : E} (hx : T x ≠ 0) :
    0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
  have := ContinuousLinearMap.le_opNorm T x; rw [← h, zero_mul] at this
  exact hx (norm_le_zero_iff.mp this)

private lemma exists_equivariant_unitary_of_equiv {G : Type u}
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ρV : G → V ≃ₗᵢ[ℝ] V) (ρW : G → W ≃ₗᵢ[ℝ] W)
    (Φ : V ≃L[ℝ] W) (hΦ : ∀ (g : G) (v : V), Φ (ρV g v) = ρW g (Φ v)) (hVne : ∃ v : V, v ≠ 0) :
    ∃ U : V ≃ₗᵢ[ℝ] W, ∀ (g : G) (v : V), U (ρV g v) = ρW g (U v) := by
  let ΦL := Φ.toContinuousLinearMap; let ΨL := Φ.symm.toContinuousLinearMap
  obtain ⟨v₀, hv₀⟩ := hVne
  have hΦpos := opNorm_pos_of_apply_ne_zero (T := ΦL) (x := v₀)
    (fun h ↦ hv₀ (Φ.injective (h.trans (map_zero Φ).symm)))
  have hΨpos := opNorm_pos_of_apply_ne_zero (T := ΨL) (x := Φ v₀) (by simpa [ΨL] using hv₀)
  let C : ℝ := ‖ΦL‖ ^ 2; let c : ℝ := ‖ΨL‖⁻¹ ^ 2
  have hCpos : 0 < C := sq_pos_of_pos hΦpos; have hcpos : 0 < c := sq_pos_of_pos (inv_pos.mpr hΨpos)
  have hhi : ∀ v : V, ‖ΦL v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := fun v ↦ by
    have := ContinuousLinearMap.le_opNorm ΦL v
    nlinarith [norm_nonneg (ΦL v), show (‖ΦL‖ * ‖v‖) ^ 2 = C * ‖v‖ ^ 2 by dsimp only [C]; ring]
  have hlo : ∀ v : V, c * ‖v‖ ^ 2 ≤ ‖ΦL v‖ ^ 2 := fun v ↦ by
    have h2 : ‖ΨL‖⁻¹ * ‖v‖ ≤ ‖ΦL v‖ := (inv_mul_le_iff₀ hΨpos).mpr
      (by simpa [ΦL, ΨL] using ContinuousLinearMap.le_opNorm ΨL (ΦL v))
    nlinarith [norm_nonneg (ΦL v), mul_nonneg (inv_pos.mpr hΨpos).le (norm_nonneg v),
      show (‖ΨL‖⁻¹ * ‖v‖) ^ 2 = c * ‖v‖ ^ 2 by dsimp only [c]; ring]
  let r : ℝ := 1 - c / C
  have hr0 : 0 ≤ r := by
    dsimp only [r]; rw [sub_nonneg, div_le_one hCpos]
    nlinarith [hlo v₀, hhi v₀, sq_pos_of_pos (norm_pos_iff.mpr hv₀)]
  have hr1 : r < 1 := by dsimp only [r]; linarith [div_pos hcpos hCpos]
  let A : V →L[ℝ] V := ΦL.adjoint.comp ΦL; let B : V →L[ℝ] V := C⁻¹ • A; let D : V →L[ℝ] V := 1 - B
  have h1adj : (1 : V →L[ℝ] V).adjoint = 1 := ContinuousLinearMap.adjoint_id
  have hDadj : D.adjoint = D := by simp [D, B, A, ContinuousLinearMap.adjoint_comp, h1adj]
  have hDinner : ∀ v : V, ⟪D v, v⟫ = ‖v‖ ^ 2 - C⁻¹ * ‖ΦL v‖ ^ 2 := fun v ↦ by
    change ⟪v - C⁻¹ • (ΦL.adjoint (ΦL v)), v⟫ = _
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hDnorm : ‖D‖ ≤ r := opNorm_le_of_psd_le hDadj hr0
    (fun v ↦ by
      rw [hDinner, sub_nonneg]
      have := mul_le_mul_of_nonneg_left (hhi v) (inv_nonneg.mpr hCpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul] at this)
    (fun v ↦ by
      rw [hDinner]; dsimp only [r]; rw [div_eq_inv_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hlo v) (inv_nonneg.mpr hCpos.le)])
  have h1norm : ‖(1 : V →L[ℝ] V)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ by simp)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖centralBinomCoeff n • D ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (centralBinomCoeff_pos n).le]
      have hpow : ‖D ^ n‖ ≤ r ^ n := by
        cases n with
        | zero => simpa using h1norm
        | succ n =>
          exact (norm_pow_le' D (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg D) hDnorm _)
      nlinarith [centralBinomCoeff_le_one n, norm_nonneg (D ^ n)])
      (summable_geometric_of_lt_one hr0 hr1)
  have hsum := (Summable.of_norm hsum_norm).hasSum
  let S₀ : V →L[ℝ] V := ∑' n : ℕ, centralBinomCoeff n • D ^ n
  have hS₀adj : S₀.adjoint = S₀ := by
    have hDpow_adj : ∀ n : ℕ, (D ^ n).adjoint = D ^ n := fun n ↦ by
      induction n with
      | zero => exact h1adj
      | succ n ih =>
        rw [pow_succ]; change ((D ^ n) ∘L D).adjoint = (D ^ n) ∘L D
        rw [ContinuousLinearMap.adjoint_comp, hDadj, ih]; exact (Commute.refl D).pow_right n
    have h1 : HasSum (fun n : ℕ ↦ (centralBinomCoeff n • D ^ n).adjoint) S₀.adjoint :=
      hsum.map ContinuousLinearMap.adjoint.toLinearMap ContinuousLinearMap.adjoint.continuous
    have heq : (fun n : ℕ ↦ (centralBinomCoeff n • D ^ n).adjoint) =
        (fun n ↦ centralBinomCoeff n • D ^ n) := funext fun n ↦ by simp [hDpow_adj n]
    rw [heq] at h1; exact h1.unique hsum
  have hBS₀sq : B * (S₀ * S₀) = 1 := by
    have hS₀sq : S₀ * S₀ = ∑' n : ℕ, D ^ n := by
      dsimp only [S₀]; rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_norm hsum_norm]
      refine tsum_congr fun n ↦ ?_
      have hinner : ∑ k ∈ Finset.range (n + 1),
            (centralBinomCoeff k • D ^ k) * (centralBinomCoeff (n - k) • D ^ (n - k)) =
          (∑ k ∈ Finset.range (n + 1),
            centralBinomCoeff k * centralBinomCoeff (n - k)) • D ^ n := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [hinner, sum_centralBinomCoeff_mul, one_smul]
    rw [show B = 1 - D by dsimp only [D]; abel, hS₀sq]
    exact one_sub_mul_tsum_pow h1norm (lt_of_le_of_lt hDnorm hr1)
  have hS₀comm : ∀ T : V →L[ℝ] V, D * T = T * D → S₀ * T = T * S₀ := fun T hDT ↦ by
    have hL := hsum.mul_right T
    have heq : (fun n : ℕ ↦ (centralBinomCoeff n • D ^ n) * T) =
        (fun n : ℕ ↦ T * (centralBinomCoeff n • D ^ n)) := funext fun n ↦ by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Commute.pow_left hDT n]
    rw [heq] at hL; exact hL.unique (hsum.mul_left T)
  let ρVL : G → V →L[ℝ] V := fun g ↦ (ρV g).toContinuousLinearEquiv.toContinuousLinearMap
  let ρWL : G → W →L[ℝ] W := fun g ↦ (ρW g).toContinuousLinearEquiv.toContinuousLinearMap
  have hρD : ∀ g : G, D * ρVL g = ρVL g * D := fun g ↦ by
    have hΦadj : ΦL.adjoint ∘L ρWL g = ρVL g ∘L ΦL.adjoint := by
      ext w; apply ext_inner_right ℝ; intro u
      change ⟪ΦL.adjoint (ρW g w), u⟫ = ⟪ρV g (ΦL.adjoint w), u⟫
      rw [ContinuousLinearMap.adjoint_inner_left,
        ← (ρV g).symm.inner_map_map (ρV g (ΦL.adjoint w)) u, (ρV g).symm_apply_apply,
        ContinuousLinearMap.adjoint_inner_left, ← (ρW g).inner_map_map w (ΦL ((ρV g).symm u))]
      congr 1; simpa [ΦL] using hΦ g ((ρV g).symm u)
    have hρA : A * ρVL g = ρVL g * A := by
      ext v; change ΦL.adjoint (ΦL (ρV g v)) = ρV g (ΦL.adjoint (ΦL v))
      rw [show ΦL (ρV g v) = ρW g (ΦL v) from hΦ g v]; exact DFunLike.congr_fun hΦadj (ΦL v)
    dsimp only [D, B]
    rw [sub_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hρA]
  let S : V →L[ℝ] V := (Real.sqrt C)⁻¹ • S₀
  have hSadj : S.adjoint = S := by simp [S, hS₀adj]
  have hScommA : S * A = A * S := by
    have hA : A = C • (1 - D) := by
      dsimp only [D, B]; rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hCpos.ne', one_smul]
    dsimp only [S]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hA, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hS₀comm D rfl]
  have hSsqA : A * (S * S) = 1 := by
    dsimp only [S]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, smul_smul, ← mul_inv, Real.mul_self_sqrt hCpos.le,
      ← Algebra.smul_mul_assoc]
    exact hBS₀sq
  let U : V →L[ℝ] W := ΦL ∘L S
  have hUadjU : U.adjoint ∘L U = 1 := by
    dsimp only [U]; rw [ContinuousLinearMap.adjoint_comp, hSadj]
    have hassoc : (S ∘L ΦL.adjoint) ∘L (ΦL ∘L S) = (S ∘L (ΦL.adjoint ∘L ΦL)) ∘L S := by ext v; rfl
    rw [hassoc]; change S * A * S = 1; rw [hScommA, mul_assoc, hSsqA]
  have hUUadj : U ∘L U.adjoint = 1 := by
    ext w; obtain ⟨v, rfl⟩ := Φ.surjective w
    have h1 : U.adjoint (ΦL v) = S (A v) := by
      dsimp only [U]; rw [ContinuousLinearMap.adjoint_comp, hSadj]; rfl
    change ΦL (S (U.adjoint (ΦL v))) = ΦL v; rw [h1]
    exact congrArg ΦL (show (S * S * A) v = v by
      rw [mul_assoc, hScommA, ← mul_assoc, hScommA, mul_assoc, hSsqA]; rfl)
  have hUnorm : ∀ v : V, ‖U v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_left]
      change ⟪(U.adjoint ∘L U) v, v⟫ = ⟪v, v⟫; rw [hUadjU]; rfl
    nlinarith [norm_nonneg (U v), norm_nonneg v]
  refine ⟨{ toFun := U, invFun := U.adjoint
            left_inv := fun v ↦ by simpa using DFunLike.congr_fun hUadjU v
            right_inv := fun w ↦ by simpa using DFunLike.congr_fun hUUadj w
            map_add' := U.map_add, map_smul' := U.map_smul, norm_map' := hUnorm }, fun g v ↦ ?_⟩
  change ΦL (S (ρV g v)) = ρW g (ΦL (S v))
  have hSρ : S (ρV g v) = ρV g (S v) := by
    change (Real.sqrt C)⁻¹ • (S₀ * ρVL g) v = ρV g ((Real.sqrt C)⁻¹ • S₀ v)
    rw [hS₀comm (ρVL g) (hρD g), map_smul]; rfl
  rw [hSρ]; exact hΦ g (S v)

private lemma starProjection_rightRegPi_comm {G : Type u} [Group G] {I : Type v} [Fintype I]
    (V : Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2))) [V.HasOrthogonalProjection]
    (hV : ∀ (g : G), ∀ v ∈ V, rightRegPi g v ∈ V) (g : G)
    (x : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    V.starProjection (rightRegPi g x) = rightRegPi g (V.starProjection x) := by
  have hmem := hV g _ (Submodule.starProjection_apply_mem V x)
  have horth : rightRegPi g x - rightRegPi g (V.starProjection x) ∈ Vᗮ := by
    rw [← map_sub, Submodule.mem_orthogonal]; intro v hv
    have h1 := (rightRegPi g).inner_map_map ((rightRegPi g).symm v) (x - V.starProjection x)
    rw [(rightRegPi g).apply_symm_apply] at h1; rw [h1]
    exact (Submodule.sub_starProjection_mem_orthogonal x) _
      (by rw [rightRegPi_symm_apply]; exact hV g⁻¹ v hv)
  have hsub := starProjection_eq_zero_of_mem_orthogonal horth
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hmem, sub_eq_zero] at hsub; exact hsub

private noncomputable def restrictRightRegPi {G : Type u} [Group G] {I : Type v} [Fintype I]
    (V : Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)))
    (hV : ∀ (g : G), ∀ v ∈ V, rightRegPi g v ∈ V) (g : G) : V ≃ₗᵢ[ℝ] V where
  toFun v := ⟨rightRegPi g v.1, hV g v.1 v.2⟩
  invFun v := ⟨rightRegPi g⁻¹ v.1, hV g⁻¹ v.1 v.2⟩
  left_inv v := Subtype.ext (by
    change rightRegPi g⁻¹ (rightRegPi g v.1) = v.1
    rw [← rightRegPi_mul, inv_mul_cancel, rightRegPi_one]; rfl)
  right_inv v := Subtype.ext (by
    change rightRegPi g (rightRegPi g⁻¹ v.1) = v.1
    rw [← rightRegPi_mul, mul_inv_cancel, rightRegPi_one]; rfl)
  map_add' _ _ := Subtype.ext (map_add (rightRegPi g) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (rightRegPi g) _ _)
  norm_map' v := (rightRegPi g).norm_map v.1

private lemma vonNeumannDim_eq_of_unitary {G : Type u} [Group G] {I : Type v} {J : Type w}
    [Fintype I] [Fintype J]
    (V : Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2))) [CompleteSpace V]
    (W : Submodule ℝ (PiLp 2 (fun _ : J ↦ lp (fun _ : G ↦ ℝ) 2))) [CompleteSpace W]
    (hV : ∀ (g : G), ∀ v ∈ V, rightRegPi g v ∈ V) (U : V ≃ₗᵢ[ℝ] W)
    (hU : ∀ (g : G) (v : V),
      (U ⟨rightRegPi g v.1, hV g v.1 v.2⟩ : PiLp 2 (fun _ : J ↦ lp (fun _ : G ↦ ℝ) 2)) =
        rightRegPi g (U v).1) : vonNeumannDim V = vonNeumannDim W := by
  let T := W.subtypeL.comp
    (U.toContinuousLinearEquiv.toContinuousLinearMap.comp V.orthogonalProjectionOnto)
  have hT_eq : ∀ g x, T (rightRegPi g x) = rightRegPi g (T x) := fun g x ↦ by
    have hproj : V.orthogonalProjectionOnto (rightRegPi g x) =
        ⟨rightRegPi g (V.orthogonalProjectionOnto x).1, hV g _ (V.orthogonalProjectionOnto x).2⟩ :=
      Subtype.ext (by
        change V.starProjection (rightRegPi g x) = rightRegPi g (V.orthogonalProjectionOnto x).1
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact starProjection_rightRegPi_comm V hV g x)
    change (U (V.orthogonalProjectionOnto (rightRegPi g x))).1 =
      rightRegPi g (U (V.orthogonalProjectionOnto x)).1; rw [hproj, hU g]
  have hTadj : T.adjoint = V.subtypeL.comp
      (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp W.orthogonalProjectionOnto) := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪(U (V.orthogonalProjectionOnto x)).1, y⟫ =
      ⟪x, (U.symm (W.orthogonalProjectionOnto y)).1⟫
    have h1 : ⟪(U (V.orthogonalProjectionOnto x)).1, y⟫ =
        ⟪U (V.orthogonalProjectionOnto x), W.orthogonalProjectionOnto y⟫ := by
      have h0 : ⟪(U (V.orthogonalProjectionOnto x)).1, y - W.starProjection y⟫ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal y _ (U (V.orthogonalProjectionOnto x)).2
      rw [inner_sub_right, sub_eq_zero] at h0; rw [h0, Submodule.starProjection_apply]; rfl
    have h2 : ⟪x, (U.symm (W.orthogonalProjectionOnto y)).1⟫ =
        ⟪V.orthogonalProjectionOnto x, U.symm (W.orthogonalProjectionOnto y)⟫ := by
      have h0 : ⟪(U.symm (W.orthogonalProjectionOnto y)).1, x - V.starProjection x⟫ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal x _ (U.symm (W.orthogonalProjectionOnto y)).2
      rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
      rw [h0, Submodule.starProjection_apply]; rfl
    rw [h1, h2, ← U.inner_map_map, U.apply_symm_apply]
  have hnormT : ∀ x, ‖T x‖ = ‖V.starProjection x‖ := fun x ↦ by
    change ‖(U (V.orthogonalProjectionOnto x)).1‖ = ‖V.starProjection x‖
    rw [Submodule.norm_coe, U.norm_map, ← Submodule.norm_coe,
      Submodule.coe_orthogonalProjectionOnto_apply]
  have hnormTadj : ∀ y, ‖T.adjoint y‖ = ‖W.starProjection y‖ := fun y ↦ by
    rw [hTadj]; change ‖(U.symm (W.orthogonalProjectionOnto y)).1‖ = ‖W.starProjection y‖
    rw [Submodule.norm_coe, U.symm.norm_map, ← Submodule.norm_coe,
      Submodule.coe_orthogonalProjectionOnto_apply]
  simpa only [vonNeumannDim, hnormT, hnormTadj] using sum_norm_sq_eq_adjoint T hT_eq

/-- Polar-decomposition invariance of von Neumann dimension: if $V \subseteq \ell^2(G)^I$ and
$W \subseteq \ell^2(G)^J$ are closed $\rho(G)$-invariant subspaces and $\Phi : V \simeq_L W$ is a
bounded $\rho(G)$-equivariant linear isomorphism, then $\dim_G(V) = \dim_G(W)$. -/
theorem vonNeumannDim_eq_of_equivariant {G : Type u} [Group G] {I : Type v} {J : Type w}
    [Fintype I] [Fintype J]
    (V : Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2))) [CompleteSpace V]
    (W : Submodule ℝ (PiLp 2 (fun _ : J ↦ lp (fun _ : G ↦ ℝ) 2))) [CompleteSpace W]
    (hV : ∀ (g : G), ∀ v ∈ V, rightRegPi g v ∈ V) (hW : ∀ (g : G), ∀ w ∈ W, rightRegPi g w ∈ W)
    (Φ : V ≃L[ℝ] W)
    (hΦ : ∀ (g : G) (v : V),
      (Φ ⟨rightRegPi g v.1, hV g v.1 v.2⟩ : PiLp 2 (fun _ : J ↦ lp (fun _ : G ↦ ℝ) 2)) =
        rightRegPi g (Φ v).1) : vonNeumannDim V = vonNeumannDim W := by
  by_cases hVbot : ∃ v : V, v ≠ 0
  · obtain ⟨U, hU⟩ := exists_equivariant_unitary_of_equiv (restrictRightRegPi V hV)
      (restrictRightRegPi W hW) Φ (fun g v ↦ Subtype.ext (hΦ g v)) hVbot
    exact vonNeumannDim_eq_of_unitary V W hV U fun g v ↦ congrArg Subtype.val (hU g v)
  · push Not at hVbot
    have hWbot : ∀ w : W, w = 0 := fun w ↦ by simpa using congrArg Φ (hVbot (Φ.symm w))
    have hV0 : vonNeumannDim V = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [Submodule.starProjection_apply, hVbot (V.orthogonalProjectionOnto _)]; simp
    have hW0 : vonNeumannDim W = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [Submodule.starProjection_apply, hWbot (W.orthogonalProjectionOnto _)]; simp
    rw [hV0, hW0]

/-! ### 3. 1-Cocycles, Coboundaries, Harmonic Cocycles, and `firstL2Betti` -/

/-- A map $c : G \to \ell^2(G, \mathbb{R})$ is a **$1$-cocycle** for the left regular
representation $\lambda$ if $c(g_1 g_2) = c(g_1) + \lambda_{g_1} c(g_2)$ for all $g_1, g_2 \in G$.
-/
def IsOneCocycle {G : Type u} [Group G] (c : G → lp (fun _ : G ↦ ℝ) 2) : Prop :=
  ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + leftReg g₁ (c g₂)

/-- Pointwise characterization of $1$-cocycles for the left regular representation. -/
theorem isOneCocycle_iff {G : Type u} [Group G] {c : G → lp (fun _ : G ↦ ℝ) 2} :
    IsOneCocycle c ↔ ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + leftReg g₁ (c g₂) := Iff.rfl

theorem IsOneCocycle.map_one {G : Type u} [Group G] {c : G → lp (fun _ : G ↦ ℝ) 2}
    (hc : IsOneCocycle c) : c 1 = 0 := by
  have h := hc 1 1; rw [mul_one, leftReg_one] at h; change c 1 = c 1 + c 1 at h
  simpa using (congrArg (· - c 1) h).symm

theorem IsOneCocycle.map_inv {G : Type u} [Group G] {c : G → lp (fun _ : G ↦ ℝ) 2}
    (hc : IsOneCocycle c) (g : G) : c g⁻¹ = -(leftReg g⁻¹ (c g)) := by
  have h := hc g⁻¹ g; rw [inv_mul_cancel, hc.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem IsOneCocycle.zero {G : Type u} [Group G] :
    IsOneCocycle (fun _ : G ↦ (0 : lp (fun _ : G ↦ ℝ) 2)) := fun _ _ ↦ by simp

theorem IsOneCocycle.add {G : Type u} [Group G] {c₁ c₂ : G → lp (fun _ : G ↦ ℝ) 2}
    (h₁ : IsOneCocycle c₁) (h₂ : IsOneCocycle c₂) : IsOneCocycle (fun g ↦ c₁ g + c₂ g) :=
  fun g₁ g₂ ↦ by dsimp only; rw [h₁, h₂, map_add]; abel

theorem IsOneCocycle.smul {G : Type u} [Group G] (a : ℝ) {c : G → lp (fun _ : G ↦ ℝ) 2}
    (hc : IsOneCocycle c) : IsOneCocycle (fun g ↦ a • c g) :=
  fun g₁ g₂ ↦ by dsimp only; rw [hc, map_smul, smul_add]

theorem IsOneCocycle.rightReg {G : Type u} [Group G] (h : G) {c : G → lp (fun _ : G ↦ ℝ) 2}
    (hc : IsOneCocycle c) : IsOneCocycle (fun g ↦ rightReg h (c g)) :=
  fun g₁ g₂ ↦ by dsimp only; rw [hc, map_add, leftReg_rightReg_comm]

theorem IsOneCocycle.coboundary {G : Type u} [Group G] (f : lp (fun _ : G ↦ ℝ) 2) :
    IsOneCocycle (fun g ↦ leftReg g f - f) :=
  fun g₁ g₂ ↦ by dsimp only; rw [leftReg_mul, map_sub]; abel

/-- The bounded coboundary operator $d_s : \ell^2(G) \to \ell^2(G)^I$ sending
$f \mapsto (\lambda_{s_i} f - f)_{i \in I}$. -/
noncomputable def coboundaryMap {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G) :
    lp (fun _ : G ↦ ℝ) 2 →L[ℝ] PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun i ↦ leftReg (s i) f - f)
      map_add' := fun _ _ ↦ by ext i x; simp [sub_eq_add_neg]; ring
      map_smul' := fun _ _ ↦ by ext i x; simp [smul_sub] }
    (2 * Real.sqrt (Fintype.card I))
    (fun f ↦ by
      change ‖WithLp.toLp 2 (fun i ↦ leftReg (s i) f - f)‖ ≤
        2 * Real.sqrt (Fintype.card I) * ‖f‖
      have hsq : ‖WithLp.toLp 2 (fun i ↦ leftReg (s i) f - f)‖ ^ 2 ≤
          (2 * Real.sqrt (Fintype.card I) * ‖f‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, show (2 * Real.sqrt (Fintype.card I) * ‖f‖) ^ 2 =
          (Fintype.card I : ℝ) * (2 * ‖f‖) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring]
        refine (Finset.sum_le_sum (g := fun _ ↦ (2 * ‖f‖) ^ 2) fun i _ ↦ ?_).trans (by simp)
        have htri : ‖leftReg (s i) f - f‖ ≤ 2 * ‖f‖ :=
          (norm_sub_le _ _).trans (by rw [(leftReg (s i)).norm_map]; linarith)
        nlinarith [norm_nonneg (leftReg (s i) f - f), norm_nonneg f]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ leftReg (s i) f - f)),
        mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (Fintype.card I))) (norm_nonneg f)])

@[simp] theorem coboundaryMap_apply {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G)
    (f : lp (fun _ : G ↦ ℝ) 2) (i : I) :
    (coboundaryMap s f).ofLp i = leftReg (s i) f - f := by rfl

theorem coboundaryMap_rightReg {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G)
    (h : G) (f : lp (fun _ : G ↦ ℝ) 2) :
    coboundaryMap s (rightReg h f) = rightRegPi h (coboundaryMap s f) := by
  ext i x; simp [coboundaryMap_apply, leftReg_rightReg_comm]

/-- The subspace $Z_s \subseteq \ell^2(G)^I$ of evaluations $(c(s_i))_{i \in I}$ of $1$-cocycles. -/
noncomputable def cocycleSubmodule {G : Type u} [Group G] {I : Type v} (s : I → G) :
    Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) where
  carrier := { v | ∃ c : G → lp (fun _ : G ↦ ℝ) 2,
    IsOneCocycle c ∧ v = WithLp.toLp 2 (fun i ↦ c (s i)) }
  add_mem' := by rintro _ _ ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩; exact ⟨_, h₁.add h₂, by ext i x; rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, IsOneCocycle.zero, by ext i x; rfl⟩
  smul_mem' := by rintro a _ ⟨c, hc, rfl⟩; exact ⟨_, hc.smul a, by ext i x; rfl⟩

theorem mem_cocycleSubmodule {G : Type u} [Group G] {I : Type v} (s : I → G)
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    v ∈ cocycleSubmodule s ↔ ∃ c : G → lp (fun _ : G ↦ ℝ) 2,
      IsOneCocycle c ∧ v = WithLp.toLp 2 (fun i ↦ c (s i)) := Iff.rfl

/-- The subspace $B_s \subseteq \ell^2(G)^I$ of coboundaries $(\lambda_{s_i} f - f)_{i \in I}$. -/
noncomputable def coboundarySubmodule {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G) :
    Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :=
  LinearMap.range (coboundaryMap s).toLinearMap

/-- Membership characterization for `coboundarySubmodule`. -/
theorem mem_coboundarySubmodule {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G)
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    v ∈ coboundarySubmodule s ↔ ∃ f : lp (fun _ : G ↦ ℝ) 2, coboundaryMap s f = v := Iff.rfl

/-- The subspace $\mathcal{H}_s = Z_s \cap B_s^\perp \subseteq \ell^2(G)^I$ of harmonic
$1$-cocycles. -/
noncomputable def harmonicSubmodule {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G) :
    Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :=
  cocycleSubmodule s ⊓ (coboundarySubmodule s)ᗮ

theorem coboundarySubmodule_le_cocycleSubmodule {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) : coboundarySubmodule s ≤ cocycleSubmodule s := by
  rintro _ ⟨f, rfl⟩; exact ⟨_, IsOneCocycle.coboundary f, by ext i x; rfl⟩

private lemma harmonicSubmodule_rightRegPi {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (h : G) {v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)}
    (hv : v ∈ harmonicSubmodule s) : rightRegPi h v ∈ harmonicSubmodule s := by
  refine ⟨?_, ?_⟩
  · rcases hv.1 with ⟨c, hc, rfl⟩; exact ⟨_, hc.rightReg h, by ext i x; rfl⟩
  · change rightRegPi h v ∈ (coboundarySubmodule s)ᗮ
    rw [Submodule.mem_orthogonal]; intro w hw
    have h1 := (rightRegPi h).inner_map_map ((rightRegPi h).symm w) v
    rw [(rightRegPi h).apply_symm_apply] at h1; rw [h1]
    refine hv.2 _ ?_; rw [rightRegPi_symm_apply]
    rcases hw with ⟨f, rfl⟩; exact ⟨rightReg h⁻¹ f, coboundaryMap_rightReg s h⁻¹ f⟩

private def evalWord {G : Type u} [Group G] {I : Type v} (s : I → G) : List (I × Bool) → G
  | [] => 1
  | (i, true) :: rest => s i * evalWord s rest
  | (i, false) :: rest => (s i)⁻¹ * evalWord s rest

private lemma evalWord_append {G : Type u} [Group G] {I : Type v} (s : I → G)
    (w₁ w₂ : List (I × Bool)) : evalWord s (w₁ ++ w₂) = evalWord s w₁ * evalWord s w₂ := by
  induction w₁ with
  | nil => simp [evalWord]
  | cons a rest ih => rcases a with ⟨i, b⟩; cases b <;> simp [evalWord, ih, mul_assoc]

private def invWord {I : Type v} : List (I × Bool) → List (I × Bool)
  | [] => []
  | (i, b) :: rest => invWord rest ++ [(i, !b)]

private lemma evalWord_invWord {G : Type u} [Group G] {I : Type v} (s : I → G)
    (w : List (I × Bool)) : evalWord s (invWord w) = (evalWord s w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons a rest ih =>
    rcases a with ⟨i, b⟩; cases b <;> simp [invWord, evalWord, evalWord_append, ih, mul_inv_rev]

private lemma exists_evalWord_eq {G : Type u} [Group G] {I : Type v} (s : I → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : List (I × Bool), evalWord s w = g := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by rw [hs]; trivial
  refine Subgroup.closure_induction
    (p := fun x _ ↦ ∃ w : List (I × Bool), evalWord s w = x) ?_ ⟨[], rfl⟩ ?_ ?_ hg
  · rintro _ ⟨i, rfl⟩; exact ⟨[(i, true)], by simp [evalWord]⟩
  · rintro _ _ _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩; exact ⟨w₁ ++ w₂, by rw [evalWord_append, h₁, h₂]⟩
  · rintro _ _ ⟨w, hw⟩; exact ⟨invWord w, by rw [evalWord_invWord, hw]⟩

private noncomputable def wordCocycleMap {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) :
    List (I × Bool) → (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) →L[ℝ] lp (fun _ : G ↦ ℝ) 2)
  | [] => 0
  | (i, true) :: rest => PiLp.proj 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) i +
      (leftReg (s i)).toContinuousLinearEquiv.toContinuousLinearMap.comp (wordCocycleMap s rest)
  | (i, false) :: rest => -((leftReg (s i)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (PiLp.proj 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) i)) +
      (leftReg (s i)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp (wordCocycleMap s rest)

private lemma wordCocycleMap_append {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G)
    (w₁ w₂ : List (I × Bool)) (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    wordCocycleMap s (w₁ ++ w₂) v =
      wordCocycleMap s w₁ v + leftReg (evalWord s w₁) (wordCocycleMap s w₂ v) := by
  induction w₁ with
  | nil => simp [wordCocycleMap, evalWord]
  | cons a rest ih =>
    rcases a with ⟨i, b⟩; cases b
    · change -(leftReg (s i)⁻¹ (v.ofLp i)) + leftReg (s i)⁻¹ (wordCocycleMap s (rest ++ w₂) v) =
        -(leftReg (s i)⁻¹ (v.ofLp i)) + leftReg (s i)⁻¹ (wordCocycleMap s rest v) +
          leftReg ((s i)⁻¹ * evalWord s rest) (wordCocycleMap s w₂ v)
      rw [ih, map_add, leftReg_mul]; abel
    · change v.ofLp i + leftReg (s i) (wordCocycleMap s (rest ++ w₂) v) =
        v.ofLp i + leftReg (s i) (wordCocycleMap s rest v) +
          leftReg (s i * evalWord s rest) (wordCocycleMap s w₂ v)
      rw [ih, map_add, leftReg_mul]; abel

private lemma wordCocycleMap_of_cocycle {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G)
    {c : G → lp (fun _ : G ↦ ℝ) 2} (hc : IsOneCocycle c) (w : List (I × Bool)) :
    wordCocycleMap s w (WithLp.toLp 2 (fun i ↦ c (s i))) = c (evalWord s w) := by
  induction w with
  | nil => simp [wordCocycleMap, evalWord, hc.map_one]
  | cons a rest ih =>
    rcases a with ⟨i, b⟩; cases b
    · change -(leftReg (s i)⁻¹ (c (s i))) + leftReg (s i)⁻¹ (wordCocycleMap s rest _) = _
      rw [ih, evalWord, hc (s i)⁻¹ _, hc.map_inv]
    · change c (s i) + leftReg (s i) (wordCocycleMap s rest _) = _
      rw [ih, evalWord, hc (s i) _]

private lemma wordCocycleMap_rightRegPi {G : Type u} [Group G] {I : Type v} [Fintype I] (s : I → G)
    (w : List (I × Bool)) (h : G) (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    wordCocycleMap s w (rightRegPi h v) = rightReg h (wordCocycleMap s w v) := by
  induction w with
  | nil => simp [wordCocycleMap]
  | cons a rest ih =>
    rcases a with ⟨i, b⟩; cases b
    · change -(leftReg (s i)⁻¹ (rightReg h (v.ofLp i))) +
          leftReg (s i)⁻¹ (wordCocycleMap s rest (rightRegPi h v)) =
        rightReg h (-(leftReg (s i)⁻¹ (v.ofLp i)) + leftReg (s i)⁻¹ (wordCocycleMap s rest v))
      rw [ih, map_add, map_neg, leftReg_rightReg_comm, leftReg_rightReg_comm]
    · change rightReg h (v.ofLp i) + leftReg (s i) (wordCocycleMap s rest (rightRegPi h v)) =
        rightReg h (v.ofLp i + leftReg (s i) (wordCocycleMap s rest v))
      rw [ih, map_add, leftReg_rightReg_comm]

private lemma mem_cocycleSubmodule_iff_word {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    v ∈ cocycleSubmodule s ↔ ∀ w₁ w₂ : List (I × Bool),
      evalWord s w₁ = evalWord s w₂ → wordCocycleMap s w₁ v = wordCocycleMap s w₂ v := by
  refine ⟨fun ⟨c, hc, hvc⟩ w₁ w₂ h ↦ by
      rw [hvc, wordCocycleMap_of_cocycle s hc w₁, wordCocycleMap_of_cocycle s hc w₂, h],
    fun hw ↦ ?_⟩
  let wordOf : G → List (I × Bool) := fun g ↦ (exists_evalWord_eq s hs g).choose
  have hword : ∀ g, evalWord s (wordOf g) = g := fun g ↦ (exists_evalWord_eq s hs g).choose_spec
  let c : G → lp (fun _ : G ↦ ℝ) 2 := fun g ↦ wordCocycleMap s (wordOf g) v
  have hc_word : ∀ w, wordCocycleMap s w v = c (evalWord s w) := fun w ↦
    hw w (wordOf (evalWord s w)) (hword (evalWord s w)).symm
  refine ⟨c, fun g₁ g₂ ↦ ?_, ?_⟩
  · have heq : evalWord s (wordOf g₁ ++ wordOf g₂) = g₁ * g₂ := by
      rw [evalWord_append, hword, hword]
    calc c (g₁ * g₂) = wordCocycleMap s (wordOf g₁ ++ wordOf g₂) v := by rw [← heq, hc_word]
      _ = wordCocycleMap s (wordOf g₁) v +
            leftReg (evalWord s (wordOf g₁)) (wordCocycleMap s (wordOf g₂) v) :=
          wordCocycleMap_append s _ _ v
      _ = c g₁ + leftReg g₁ (c g₂) := by rw [hword]
  · ext i x
    have hi : c (s i) = v.ofLp i := by
      have h1 := hc_word [(i, true)]
      change v.ofLp i + leftReg (s i) (0 : lp (fun _ : G ↦ ℝ) 2) = c (s i * 1) at h1
      simpa using h1.symm
    change (v.ofLp i) x = (c (s i)) x; rw [hi]

theorem isClosed_cocycleSubmodule {G : Type u} [Group G] {I : Type v} [Finite I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    IsClosed (cocycleSubmodule s : Set (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2))) := by
  have : Fintype I := Fintype.ofFinite I
  have heq : (cocycleSubmodule s : Set (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2))) =
      ⋂ (p : { p : List (I × Bool) × List (I × Bool) // evalWord s p.1 = evalWord s p.2 }),
        { v | wordCocycleMap s p.1.1 v = wordCocycleMap s p.1.2 v } := by
    ext v; simp only [SetLike.mem_coe, mem_cocycleSubmodule_iff_word s hs, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
  rw [heq]; exact isClosed_iInter fun p ↦ isClosed_eq (wordCocycleMap s p.1.1).continuous
    (wordCocycleMap s p.1.2).continuous

theorem isClosed_harmonicSubmodule {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    IsClosed (harmonicSubmodule s : Set (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2))) :=
  (isClosed_cocycleSubmodule s hs).inter (Submodule.isClosed_orthogonal (coboundarySubmodule s))

private noncomputable def cocycleEval {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) →L[ℝ] lp (fun _ : G ↦ ℝ) 2 :=
  wordCocycleMap s (exists_evalWord_eq s hs g).choose

private lemma cocycleEval_of_cocycle {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    {c : G → lp (fun _ : G ↦ ℝ) 2} (hc : IsOneCocycle c) (g : G) :
    cocycleEval s hs g (WithLp.toLp 2 (fun i ↦ c (s i))) = c g := by
  dsimp only [cocycleEval]
  rw [wordCocycleMap_of_cocycle s hc, (exists_evalWord_eq s hs g).choose_spec]

private lemma cocycleEval_rightRegPi {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤) (g h : G)
    (v : PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2)) :
    cocycleEval s hs g (rightRegPi h v) = rightReg h (cocycleEval s hs g v) :=
  wordCocycleMap_rightRegPi s _ h v

/-- The first $L^2$-Betti number $\beta_1^{(2)}(G; s) = \dim_G(\mathcal{H}_s)$ for a finite
generating family $s : I \to G$. -/
noncomputable def firstL2BettiOfGen {G : Type u} [Group G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤) : ℝ :=
  have : CompleteSpace (harmonicSubmodule s) := (isClosed_harmonicSubmodule s hs).completeSpace_coe
  vonNeumannDim (harmonicSubmodule s)

/-- The first $L^2$-Betti number $\beta_1^{(2)}(G)$ of a finitely generated group $G$. -/
noncomputable def firstL2Betti (G : Type u) [Group G] [hfg : Group.FG G] : ℝ :=
  let S : Finset G := (Group.fg_iff'.mp hfg).choose_spec.choose
  have hs : Subgroup.closure (Set.range (Subtype.val : S → G)) = ⊤ := by
    rw [Subtype.range_coe_subtype]; exact (Group.fg_iff'.mp hfg).choose_spec.choose_spec.2
  firstL2BettiOfGen (Subtype.val : S → G) hs

/-! ### 4. Generating-Set Invariance, Isomorphism Invariance, Positivity, and Multiplicativity -/

private lemma sub_starProjection_harmonic_mem_closure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Z B H : Submodule ℝ E}
    (hZ : IsClosed (Z : Set E)) (hBZ : B ≤ Z) (hH : H = Z ⊓ Bᗮ) [CompleteSpace ↥H]
    {z : E} (hz : z ∈ Z) : z - H.starProjection z ∈ B.topologicalClosure := by
  have : CompleteSpace ↥B.topologicalClosure := B.isClosed_topologicalClosure.completeSpace_coe
  let u : E := z - B.topologicalClosure.starProjection z
  have huH : u ∈ H := hH ▸ ⟨Z.sub_mem hz (B.topologicalClosure_minimal hBZ hZ
    (Submodule.starProjection_apply_mem _ z)), Submodule.orthogonal_le B.le_topologicalClosure
      (Submodule.sub_starProjection_mem_orthogonal (K := B.topologicalClosure) z)⟩
  have hzu : z - u = B.topologicalClosure.starProjection z := by dsimp only [u]; abel
  have hzuH : z - u ∈ Hᗮ := by
    rw [hzu, hH]
    exact Submodule.orthogonal_le inf_le_right ((Submodule.orthogonal_orthogonal_eq_closure B).symm
      ▸ Submodule.starProjection_apply_mem B.topologicalClosure z)
  have hproj : H.starProjection z = u := by
    have h0 := starProjection_eq_zero_of_mem_orthogonal hzuH
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr huH, sub_eq_zero] at h0; exact h0
  rw [hproj, hzu]; exact Submodule.starProjection_apply_mem _ z

private lemma harmonic_left_inv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Z₁ B₁ H₁ : Submodule ℝ E₁} {Z₂ B₂ H₂ : Submodule ℝ E₂}
    (hZ₂ : IsClosed (Z₂ : Set E₂)) (hB₂ : B₂ ≤ Z₂) (hH₁ : H₁ = Z₁ ⊓ B₁ᗮ) (hH₂ : H₂ = Z₂ ⊓ B₂ᗮ)
    [CompleteSpace ↥H₁] [CompleteSpace ↥H₂] (f : E₁ →L[ℝ] E₂) (g : E₂ →L[ℝ] E₁)
    (hfZ : ∀ z ∈ Z₁, f z ∈ Z₂) (hgB : ∀ b ∈ B₂, g b ∈ B₁.topologicalClosure)
    (hfg : ∀ z ∈ Z₁, z - g (f z) ∈ B₁.topologicalClosure) (v : H₁) :
    H₁.starProjection (g (H₂.starProjection (f v.1))) = v.1 := by
  have hvZ : v.1 ∈ Z₁ := (show v.1 ∈ Z₁ ⊓ B₁ᗮ by rw [← hH₁]; exact v.2).1
  have h1 := sub_starProjection_harmonic_mem_closure (H := H₂) hZ₂ hB₂ hH₂ (hfZ v.1 hvZ)
  have h2 : g (f v.1) - g (H₂.starProjection (f v.1)) ∈ B₁.topologicalClosure := by
    rw [← map_sub]
    exact (B₂.topologicalClosure_minimal (t := B₁.topologicalClosure.comap g.toLinearMap)
      (fun x hx ↦ hgB x hx) (B₁.isClosed_topologicalClosure.preimage g.continuous)) h1
  have h3 : v.1 - g (H₂.starProjection (f v.1)) ∈ B₁.topologicalClosure := by
    simpa only [sub_add_sub_cancel] using B₁.topologicalClosure.add_mem (hfg v.1 hvZ) h2
  have h4 : v.1 - g (H₂.starProjection (f v.1)) ∈ H₁ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure B₁] at h3
    exact Submodule.orthogonal_le (by rw [hH₁]; exact inf_le_right) h3
  have h0 := starProjection_eq_zero_of_mem_orthogonal h4
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr v.2, sub_eq_zero] at h0; exact h0.symm

private noncomputable def harmonicEquivOfMaps {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Z₁ B₁ H₁ : Submodule ℝ E₁} {Z₂ B₂ H₂ : Submodule ℝ E₂}
    (hZ₁ : IsClosed (Z₁ : Set E₁)) (hZ₂ : IsClosed (Z₂ : Set E₂))
    (hB₁ : B₁ ≤ Z₁) (hB₂ : B₂ ≤ Z₂) (hH₁ : H₁ = Z₁ ⊓ B₁ᗮ) (hH₂ : H₂ = Z₂ ⊓ B₂ᗮ)
    [CompleteSpace ↥H₁] [CompleteSpace ↥H₂] (f : E₁ →L[ℝ] E₂) (g : E₂ →L[ℝ] E₁)
    (hfZ : ∀ z ∈ Z₁, f z ∈ Z₂) (hgZ : ∀ z ∈ Z₂, g z ∈ Z₁)
    (hfB : ∀ b ∈ B₁, f b ∈ B₂.topologicalClosure) (hgB : ∀ b ∈ B₂, g b ∈ B₁.topologicalClosure)
    (hfg : ∀ z ∈ Z₁, z - g (f z) ∈ B₁.topologicalClosure)
    (hgf : ∀ z ∈ Z₂, z - f (g z) ∈ B₂.topologicalClosure) : ↥H₁ ≃L[ℝ] ↥H₂ :=
  ContinuousLinearEquiv.equivOfInverse
    (H₂.orthogonalProjectionOnto.comp (f.comp H₁.subtypeL))
    (H₁.orthogonalProjectionOnto.comp (g.comp H₂.subtypeL))
    (fun v ↦ Subtype.ext (harmonic_left_inv hZ₂ hB₂ hH₁ hH₂ f g hfZ hgB hfg v))
    (fun w ↦ Subtype.ext (harmonic_left_inv hZ₁ hB₁ hH₂ hH₁ g f hgZ hfB hgf w))

private noncomputable def piLpMap {E₁ E₂ : Type*} {I : Type v} {J : Type w}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [Fintype I] [Fintype J]
    (F : J → (PiLp 2 (fun _ : I ↦ E₁) →L[ℝ] E₂)) :
    PiLp 2 (fun _ : I ↦ E₁) →L[ℝ] PiLp 2 (fun _ : J ↦ E₂) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ F j v)
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    (Real.sqrt (∑ j : J, ‖F j‖ ^ 2))
    (fun v ↦ by
      change ‖WithLp.toLp 2 (fun j ↦ F j v)‖ ≤ Real.sqrt (∑ j : J, ‖F j‖ ^ 2) * ‖v‖
      have hsum_nonneg : 0 ≤ ∑ j : J, ‖F j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq : ‖WithLp.toLp 2 (fun j ↦ F j v)‖ ^ 2 ≤
          (Real.sqrt (∑ j : J, ‖F j‖ ^ 2) * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum_nonneg, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := ContinuousLinearMap.le_opNorm (F j) v
        nlinarith [norm_nonneg (F j v), show (‖F j‖ * ‖v‖) ^ 2 = ‖F j‖ ^ 2 * ‖v‖ ^ 2 by ring]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j ↦ F j v)),
        mul_nonneg (Real.sqrt_nonneg (∑ j : J, ‖F j‖ ^ 2)) (norm_nonneg v)])

/-- Generating-set independence of $\beta_1^{(2)}(G; s)$. -/
theorem firstL2BettiOfGen_eq {G : Type u} [Group G] {I : Type v} {J : Type w}
    [Fintype I] [Fintype J] (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (t : J → G) (ht : Subgroup.closure (Set.range t) = ⊤) :
    firstL2BettiOfGen s hs = firstL2BettiOfGen t ht := by
  have : CompleteSpace ↥(harmonicSubmodule s) := (isClosed_harmonicSubmodule s hs).completeSpace_coe
  have : CompleteSpace ↥(harmonicSubmodule t) := (isClosed_harmonicSubmodule t ht).completeSpace_coe
  let Ψst := piLpMap (fun j : J ↦ cocycleEval s hs (t j))
  let Ψts := piLpMap (fun i : I ↦ cocycleEval t ht (s i))
  have hΨst_coc : ∀ {c : G → lp (fun _ : G ↦ ℝ) 2}, IsOneCocycle c →
      Ψst (WithLp.toLp 2 (fun i ↦ c (s i))) = WithLp.toLp 2 (fun j ↦ c (t j)) := fun {c} hc ↦ by
    ext j x; change (cocycleEval s hs (t j) _) x = c (t j) x; rw [cocycleEval_of_cocycle s hs hc]
  have hΨts_coc : ∀ {c : G → lp (fun _ : G ↦ ℝ) 2}, IsOneCocycle c →
      Ψts (WithLp.toLp 2 (fun j ↦ c (t j))) = WithLp.toLp 2 (fun i ↦ c (s i)) := fun {c} hc ↦ by
    ext i x; change (cocycleEval t ht (s i) _) x = c (s i) x; rw [cocycleEval_of_cocycle t ht hc]
  let Φ : ↥(harmonicSubmodule s) ≃L[ℝ] ↥(harmonicSubmodule t) :=
    harmonicEquivOfMaps (isClosed_cocycleSubmodule s hs) (isClosed_cocycleSubmodule t ht)
      (coboundarySubmodule_le_cocycleSubmodule s) (coboundarySubmodule_le_cocycleSubmodule t)
      rfl rfl Ψst Ψts
      (by rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hc, hΨst_coc hc⟩)
      (by rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hc, hΨts_coc hc⟩)
      (by rintro _ ⟨f, rfl⟩; exact Submodule.le_topologicalClosure _
            ⟨f, (hΨst_coc (IsOneCocycle.coboundary f)).symm⟩)
      (by rintro _ ⟨f, rfl⟩; exact Submodule.le_topologicalClosure _
            ⟨f, (hΨts_coc (IsOneCocycle.coboundary f)).symm⟩)
      (by
        rintro _ ⟨c, hc, rfl⟩
        rw [hΨst_coc hc, hΨts_coc hc, sub_self]; exact Submodule.zero_mem _)
      (by
        rintro _ ⟨c, hc, rfl⟩
        rw [hΨts_coc hc, hΨst_coc hc, sub_self]; exact Submodule.zero_mem _)
  refine vonNeumannDim_eq_of_equivariant (harmonicSubmodule s) (harmonicSubmodule t)
    (fun g _ hv ↦ harmonicSubmodule_rightRegPi s g hv)
    (fun g _ hw ↦ harmonicSubmodule_rightRegPi t g hw) Φ (fun g v ↦ ?_)
  have hΨst_eq : Ψst (rightRegPi g v.1) = rightRegPi g (Ψst v.1) := by
    ext j x; change cocycleEval s hs (t j) (rightRegPi g v.1) x =
      rightReg g (cocycleEval s hs (t j) v.1) x; rw [cocycleEval_rightRegPi]
  change (harmonicSubmodule t).starProjection (Ψst (rightRegPi g v.1)) =
    rightRegPi g ((harmonicSubmodule t).starProjection (Ψst v.1))
  rw [hΨst_eq]
  exact starProjection_rightRegPi_comm (harmonicSubmodule t)
    (fun h _ hw ↦ harmonicSubmodule_rightRegPi t h hw) g (Ψst v.1)

/-- `firstL2Betti G` agrees with `firstL2BettiOfGen` for any finite generating family. -/
theorem firstL2Betti_eq_of_gen {G : Type u} [Group G] [Group.FG G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    firstL2Betti G = firstL2BettiOfGen s hs := by
  dsimp only [firstL2Betti]; exact firstL2BettiOfGen_eq _ _ s hs

theorem firstL2Betti_nonneg (G : Type u) [Group G] [hfg : Group.FG G] : 0 ≤ firstL2Betti G := by
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hfg
  have hs : Subgroup.closure (Set.range (Subtype.val : S → G)) = ⊤ := by
    rwa [Subtype.range_coe_subtype]
  rw [firstL2Betti_eq_of_gen (Subtype.val : S → G) hs]; dsimp only [firstL2BettiOfGen]
  have : CompleteSpace ↥(harmonicSubmodule (Subtype.val : S → G)) :=
    (isClosed_harmonicSubmodule _ hs).completeSpace_coe
  exact vonNeumannDim_nonneg _

/-- Group-isomorphism invariance of the first $L^2$-Betti number. -/
theorem firstL2Betti_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [hfg₁ : Group.FG G₁] [Group.FG G₂] (φ : G₁ ≃* G₂) : firstL2Betti G₁ = firstL2Betti G₂ := by
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hfg₁; let s : S → G₁ := Subtype.val
  have hs : Subgroup.closure (Set.range s) = ⊤ := by rwa [Subtype.range_coe_subtype]
  let t : S → G₂ := fun i ↦ φ (s i)
  have ht : Subgroup.closure (Set.range t) = ⊤ := by
    rw [show Set.range t = φ '' Set.range s from Set.range_comp φ s]
    change Subgroup.closure (φ.toMonoidHom '' Set.range s) = ⊤
    rw [← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective _ φ.surjective]
  rw [firstL2Betti_eq_of_gen s hs, firstL2Betti_eq_of_gen t ht]; dsimp only [firstL2BettiOfGen]
  have : CompleteSpace ↥(harmonicSubmodule s) := (isClosed_harmonicSubmodule s hs).completeSpace_coe
  have : CompleteSpace ↥(harmonicSubmodule t) := (isClosed_harmonicSubmodule t ht).completeSpace_coe
  let U0 : lp (fun _ : G₁ ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : G₂ ↦ ℝ) 2 := l2Pullback φ.symm.toEquiv
  let U := piLpMapEquiv (I := S) U0
  have hU0_left : ∀ g f, U0 (leftReg g f) = leftReg (φ g) (U0 f) := fun g f ↦ by
    ext y; change f (g⁻¹ * φ.symm y) = f (φ.symm ((φ g)⁻¹ * y))
    rw [map_mul, map_inv, φ.symm_apply_apply]
  have hU_cob : (coboundarySubmodule s).map U.toLinearMap = coboundarySubmodule t := by
    ext w; simp only [Submodule.mem_map, coboundarySubmodule, LinearMap.mem_range]; constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; refine ⟨U0 f, ?_⟩
      ext i y; change (leftReg (φ (s i)) (U0 f) - U0 f) y = U0 (leftReg (s i) f - f) y
      rw [map_sub, hU0_left]
    · rintro ⟨f, rfl⟩; refine ⟨coboundaryMap s (U0.symm f), ⟨U0.symm f, rfl⟩, ?_⟩
      ext i y; change U0 (leftReg (s i) (U0.symm f) - U0.symm f) y = (leftReg (φ (s i)) f - f) y
      rw [map_sub, hU0_left, U0.apply_symm_apply]
  have hU_coc : (cocycleSubmodule s).map U.toLinearMap = cocycleSubmodule t := by
    ext w; simp only [Submodule.mem_map, mem_cocycleSubmodule]; constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨fun g₂ ↦ U0 (c (φ.symm g₂)), fun g₁ g₂ ↦ ?_, ?_⟩
      · dsimp only; rw [map_mul, hc, map_add, hU0_left, φ.apply_symm_apply]
      · ext i y; change U0 (c (s i)) y = U0 (c (φ.symm (φ (s i)))) y; rw [φ.symm_apply_apply]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨WithLp.toLp 2 (fun i ↦ U0.symm (c (φ (s i)))),
        ⟨fun g₁ ↦ U0.symm (c (φ g₁)), fun g₁ g₂ ↦ ?_, rfl⟩, ?_⟩
      · dsimp only; apply U0.injective
        rw [map_add, U0.apply_symm_apply, U0.apply_symm_apply, hU0_left, U0.apply_symm_apply,
          map_mul, hc]
      · ext i y; simp [U, piLpMapEquiv, t]
  have hU_harm : (harmonicSubmodule s).map U.toLinearMap = harmonicSubmodule t := by
    ext w; constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩; refine ⟨hU_coc ▸ ⟨v, hv1, rfl⟩, ?_⟩
      change U v ∈ (coboundarySubmodule t)ᗮ; rw [Submodule.mem_orthogonal]; intro y hy
      rw [← hU_cob] at hy; rcases hy with ⟨b, hb, rfl⟩
      change ⟪U b, U v⟫ = 0; rw [U.inner_map_map]; exact hv2 b hb
    · rintro ⟨hw1, hw2⟩; refine ⟨U.symm w, ⟨?_, ?_⟩, U.apply_symm_apply w⟩
      · rw [← hU_coc] at hw1; rcases hw1 with ⟨v, hv, hvw⟩
        rwa [show U.symm w = v by rw [← hvw]; exact U.symm_apply_apply v]
      · change U.symm w ∈ (coboundarySubmodule s)ᗮ; rw [Submodule.mem_orthogonal]; intro b hb
        rw [← U.inner_map_map b (U.symm w), U.apply_symm_apply]
        exact hw2 (U b) (hU_cob ▸ ⟨b, hb, rfl⟩)
  have hU_basis : ∀ i : S, U (basisVec i (1 : G₁)) = basisVec i (1 : G₂) := fun i ↦ by
    ext j y; change (basisVec i (1 : G₁)).ofLp j (φ.symm y) = (basisVec i (1 : G₂)).ofLp j y
    simp only [basisVec_apply]
    exact ite_one_zero_congr (and_congr_right fun _ ↦
      ⟨fun h ↦ by rw [← φ.apply_symm_apply y, h, map_one], fun h ↦ by rw [h, map_one]⟩)
  have : ((harmonicSubmodule s).map U.toLinearMap).HasOrthogonalProjection :=
    hU_harm ▸ inferInstance
  dsimp only [vonNeumannDim]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hU_basis i, ← starProjection_eq_of_eq hU_harm,
    starProjection_map_equiv U (harmonicSubmodule s), U.norm_map]

/-- Positivity criterion: $\beta_1^{(2)}(G) > 0$ iff there exists a $1$-cocycle $c$ whose
evaluation on a finite generating family $s$ does not lie in $\overline{B_s}$. -/
theorem firstL2Betti_pos_iff {G : Type u} [Group G] [Group.FG G] {I : Type v} [Fintype I]
    (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    0 < firstL2Betti G ↔ ∃ c : G → lp (fun _ : G ↦ ℝ) 2, IsOneCocycle c ∧
      WithLp.toLp 2 (fun i ↦ c (s i)) ∉ (coboundarySubmodule s).topologicalClosure := by
  rw [firstL2Betti_eq_of_gen s hs]; dsimp only [firstL2BettiOfGen]
  have hZs := isClosed_cocycleSubmodule s hs
  have : CompleteSpace ↥(harmonicSubmodule s) := (isClosed_harmonicSubmodule s hs).completeSpace_coe
  have hpos_iff_ne_bot : 0 < vonNeumannDim (harmonicSubmodule s) ↔ harmonicSubmodule s ≠ ⊥ := by
    refine ⟨fun hpos hbot ↦ ?_, fun hne ↦ ?_⟩
    · have h0 : vonNeumannDim (harmonicSubmodule s) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hmem : (harmonicSubmodule s).starProjection (basisVec i (1 : G)) ∈
            (⊥ : Submodule ℝ _) := hbot ▸ Submodule.starProjection_apply_mem _ _
        simp [(Submodule.mem_bot ℝ).mp hmem]
      linarith
    · by_contra hle; push Not at hle
      have h0 := le_antisymm hle (vonNeumannDim_nonneg _)
      have hzero1 : ∀ i : I, (harmonicSubmodule s).starProjection (basisVec i (1 : G)) = 0 :=
        fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)))
      have hzerog : ∀ i g, (harmonicSubmodule s).starProjection (basisVec i g) = 0 := fun i g ↦ by
        rw [show basisVec i g = rightRegPi g⁻¹ (basisVec i (1 : G)) by
          rw [rightRegPi_basisVec, inv_inv, one_mul],
          starProjection_rightRegPi_comm (harmonicSubmodule s)
            (fun h _ hv ↦ harmonicSubmodule_rightRegPi s h hv), hzero1 i, map_zero]
      apply hne; rw [Submodule.eq_bot_iff]; intro v hv; ext i g; change v.ofLp i g = 0
      rw [← inner_basisVec v i g, ← Submodule.starProjection_eq_self_iff.mpr hv,
        Submodule.inner_starProjection_left_eq_right, hzerog i g, inner_zero_right]
  rw [hpos_iff_ne_bot]; constructor
  · intro hne
    have hex : ∃ v ∈ harmonicSubmodule s, v ≠ 0 := by
      by_contra hall; push Not at hall; exact hne ((Submodule.eq_bot_iff _).mpr hall)
    rcases hex with ⟨v, hv, hv0⟩; rcases hv.1 with ⟨c, hc, rfl⟩
    refine ⟨c, hc, fun hmem ↦ hv0 ?_⟩
    rw [← Submodule.orthogonal_orthogonal_eq_closure (coboundarySubmodule s)] at hmem
    exact inner_self_eq_zero.mp (hmem _ hv.2)
  · rintro ⟨c, hc, hnot⟩ hbot
    have hsub := sub_starProjection_harmonic_mem_closure (H := harmonicSubmodule s) hZs
      (coboundarySubmodule_le_cocycleSubmodule s) rfl (⟨c, hc, rfl⟩ : _ ∈ cocycleSubmodule s)
    have hmem : (harmonicSubmodule s).starProjection (WithLp.toLp 2 (fun i ↦ c (s i))) ∈
        (⊥ : Submodule ℝ _) := hbot ▸ Submodule.starProjection_apply_mem _ _
    rw [(Submodule.mem_bot ℝ).mp hmem, sub_zero] at hsub; exact hnot hsub

private noncomputable def cosetRep {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) : G := by
  classical exact if q = ((1 : G) : G ⧸ H) then 1 else Quotient.out q

private lemma cosetRep_one {G : Type u} [Group G] (H : Subgroup G) :
    cosetRep H ((1 : G) : G ⧸ H) = 1 := by classical simp [cosetRep]

private lemma coe_cosetRep {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    ((cosetRep H q : G) : G ⧸ H) = q := by
  classical dsimp only [cosetRep]; split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq q

private noncomputable def cosetEquiv {G : Type u} [Group G] (H : Subgroup G) :
    (G ⧸ H) × H ≃ G where
  toFun p := cosetRep H p.1 * (p.2 : G)
  invFun x := ((x : G ⧸ H),
    ⟨(cosetRep H (x : G ⧸ H))⁻¹ * x, QuotientGroup.eq.mp (coe_cosetRep H (x : G ⧸ H))⟩)
  left_inv := by
    rintro ⟨q, h⟩
    have hq : ((cosetRep H q * (h : G) : G) : G ⧸ H) = q := by
      conv_rhs => rw [← coe_cosetRep H q]
      symm; rw [QuotientGroup.eq, inv_mul_cancel_left]; exact h.2
    exact Prod.ext hq (Subtype.ext (by
      change (cosetRep H ((cosetRep H q * (h : G) : G) : G ⧸ H))⁻¹ * (cosetRep H q * (h : G)) = _
      rw [hq, inv_mul_cancel_left]))
  right_inv x := mul_inv_cancel_left _ x

private noncomputable def cosetL2Equiv {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    lp (fun _ : G ↦ ℝ) 2 ≃ₗᵢ[ℝ] PiLp 2 (fun _ : G ⧸ H ↦ lp (fun _ : H ↦ ℝ) 2) := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hmem : ∀ (f : lp (fun _ : G ↦ ℝ) 2) (q : G ⧸ H),
      Memℓp (fun h : H ↦ f (cosetRep H q * (h : G))) 2 := fun f q ↦ (memℓp_gen_iff hpos).mpr
    (((memℓp_gen_iff hpos).mp f.2).comp_injective fun _ _ hh ↦ Subtype.ext (mul_left_cancel hh))
  have hmem_inv : ∀ (w : PiLp 2 (fun _ : G ⧸ H ↦ lp (fun _ : H ↦ ℝ) 2)),
      Memℓp (fun x : G ↦ (w.ofLp ((cosetEquiv H).symm x).1) ((cosetEquiv H).symm x).2) 2 := by
    intro w; rw [memℓp_gen_iff hpos, ← (cosetEquiv H).summable_iff]
    have hprod := (summable_prod_of_nonneg (f := fun p : (G ⧸ H) × H ↦
      ‖(w.ofLp p.1 : H → ℝ) p.2‖ ^ (2 : ENNReal).toReal) (fun _ ↦ by positivity)).mpr
      ⟨fun q ↦ (memℓp_gen_iff hpos).mp (w.ofLp q).2, Summable.of_finite⟩
    exact hprod.congr fun p ↦ by simp
  exact
    { toFun := fun f ↦ WithLp.toLp 2 (fun q ↦ ⟨fun h ↦ f (cosetRep H q * (h : G)), hmem f q⟩)
      invFun := fun w ↦
        ⟨fun x ↦ (w.ofLp ((cosetEquiv H).symm x).1) ((cosetEquiv H).symm x).2, hmem_inv w⟩
      left_inv := fun f ↦ by
        ext x; change f (cosetEquiv H ((cosetEquiv H).symm x)) = f x
        rw [(cosetEquiv H).apply_symm_apply]
      right_inv := fun w ↦ by
        ext q h; change (w.ofLp ((cosetEquiv H).symm (cosetEquiv H (q, h))).1)
          ((cosetEquiv H).symm (cosetEquiv H (q, h))).2 = (w.ofLp q) h
        rw [(cosetEquiv H).symm_apply_apply]
      map_add' := fun _ _ ↦ by ext q h; rfl
      map_smul' := fun _ _ ↦ by ext q h; rfl
      norm_map' := fun f ↦ by
        let w : PiLp 2 (fun _ : G ⧸ H ↦ lp (fun _ : H ↦ ℝ) 2) :=
          WithLp.toLp 2 (fun q ↦ ⟨fun h ↦ f (cosetRep H q * (h : G)), hmem f q⟩)
        have hsq : ‖w‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, show ‖f‖ ^ 2 = ∑' x : G, ‖(f : G → ℝ) x‖ ^ 2 by
            simpa using lp.norm_rpow_eq_tsum hpos f,
            ← (cosetEquiv H).tsum_eq (fun x : G ↦ ‖(f : G → ℝ) x‖ ^ 2)]
          have hsum_prod : Summable (fun p : (G ⧸ H) × H ↦ ‖(f : G → ℝ) (cosetEquiv H p)‖ ^ 2) := by
            have hf := (memℓp_gen_iff hpos).mp f.2
            simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf
            exact (cosetEquiv H).summable_iff.mpr hf
          rw [Summable.tsum_prod hsum_prod, tsum_fintype]
          exact Finset.sum_congr rfl fun q _ ↦ by
            simpa [w, cosetEquiv] using lp.norm_rpow_eq_tsum hpos (w.ofLp q)
        change ‖w‖ = ‖f‖; nlinarith [norm_nonneg w, norm_nonneg f] }

private noncomputable def cosetPiEquiv {G : Type u} [Group G] (H : Subgroup G)
    [Fintype (G ⧸ H)] {I : Type v} [Fintype I] :
    PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : I × (G ⧸ H) ↦ lp (fun _ : H ↦ ℝ) 2) where
  toFun v := WithLp.toLp 2 (fun p ↦ (cosetL2Equiv H (v.ofLp p.1)).ofLp p.2)
  invFun w := WithLp.toLp 2 (fun i ↦ (cosetL2Equiv H).symm (WithLp.toLp 2 (fun q ↦ w.ofLp (i, q))))
  left_inv v := by
    ext i x; change ((cosetL2Equiv H).symm (cosetL2Equiv H (v.ofLp i))) x = (v.ofLp i) x
    rw [(cosetL2Equiv H).symm_apply_apply]
  right_inv w := by
    ext ⟨i, q⟩ h; change ((cosetL2Equiv H ((cosetL2Equiv H).symm
      (WithLp.toLp 2 (fun q' ↦ w.ofLp (i, q'))))).ofLp q) h = (w.ofLp (i, q)) h
    rw [(cosetL2Equiv H).apply_symm_apply]
  map_add' _ _ := by ext ⟨i, q⟩ h; rfl
  map_smul' _ _ := by ext ⟨i, q⟩ h; rfl
  norm_map' v := by
    let w : PiLp 2 (fun _ : I × (G ⧸ H) ↦ lp (fun _ : H ↦ ℝ) 2) :=
      WithLp.toLp 2 (fun p ↦ (cosetL2Equiv H (v.ofLp p.1)).ofLp p.2)
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← PiLp.norm_sq_eq_of_L2 (fun _ : G ⧸ H ↦ lp (fun _ : H ↦ ℝ) 2)
        (cosetL2Equiv H (v.ofLp i)), (cosetL2Equiv H).norm_map]
    change ‖w‖ = ‖v‖; nlinarith [norm_nonneg w, norm_nonneg v]

private lemma vonNeumannDim_map_cosetPiEquiv {G : Type u} [Group G] (H : Subgroup G)
    [Fintype (G ⧸ H)] {I : Type v} [Fintype I]
    (V : Submodule ℝ (PiLp 2 (fun _ : I ↦ lp (fun _ : G ↦ ℝ) 2))) [CompleteSpace V]
    (hV : ∀ g : G, ∀ v ∈ V, rightRegPi g v ∈ V) :
    vonNeumannDim (V.map (cosetPiEquiv H (I := I)).toLinearMap) =
      (H.index : ℝ) * vonNeumannDim V := by
  let ΘI := cosetPiEquiv H (I := I)
  have hbasis : ∀ (i : I) (q : G ⧸ H), ΘI (basisVec i (cosetRep H q)) = basisVec (i, q) (1 : H) :=
    fun i q ↦ by
      ext ⟨i', q'⟩ h; change (basisVec i (cosetRep H q)).ofLp i' (cosetRep H q' * (h : G)) =
        (basisVec (i, q) (1 : H)).ofLp (i', q') h
      simp only [basisVec_apply]
      exact ite_one_zero_congr
        ⟨fun ⟨hi, hmul⟩ ↦ by
          subst hi; have hp := (cosetEquiv H).injective
            (show cosetEquiv H (q', h) = cosetEquiv H (q, 1) by simpa [cosetEquiv] using hmul)
          exact ⟨Prod.ext rfl (congrArg Prod.fst hp), congrArg Prod.snd hp⟩,
         fun ⟨hp, hh⟩ ↦ by rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; subst hh; exact ⟨rfl, by simp⟩⟩
  dsimp only [vonNeumannDim]; rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq : ∀ q : G ⧸ H, ‖(V.map ΘI.toLinearMap).starProjection (basisVec (i, q) (1 : H))‖ ^ 2 =
      ‖V.starProjection (basisVec i (1 : G))‖ ^ 2 := fun q ↦ by
    rw [← hbasis i q, starProjection_map_equiv ΘI V, ΘI.norm_map,
      show basisVec i (cosetRep H q) = rightRegPi (cosetRep H q)⁻¹ (basisVec i (1 : G)) by
        rw [rightRegPi_basisVec, inv_inv, one_mul],
      starProjection_rightRegPi_comm V hV, (rightRegPi _).norm_map]
  rw [Finset.sum_congr rfl fun q _ ↦ hq q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]

private noncomputable def mapEquivOfLinearIsometry {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (V : Submodule ℝ E) : ↥(V.map U.toLinearMap) ≃L[ℝ] ↥V :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := fun w ↦ ⟨U.symm w.1, by
          rcases w.2 with ⟨v, hv, hvw⟩
          have : U.symm w.1 = v := by rw [← hvw]; exact U.symm_apply_apply v
          rwa [this]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add U.symm _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul U.symm _ _) }
      1 (fun w ↦ by change ‖U.symm w.1‖ ≤ 1 * ‖w.1‖; rw [one_mul, U.symm.norm_map]))
    (LinearMap.mkContinuous
      { toFun := fun v ↦ ⟨U v.1, ⟨v.1, v.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add U _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul U _ _) }
      1 (fun v ↦ by change ‖U v.1‖ ≤ 1 * ‖v.1‖; rw [one_mul, U.norm_map]))
    (fun w ↦ Subtype.ext (U.apply_symm_apply w.1)) (fun v ↦ Subtype.ext (U.symm_apply_apply v.1))

/-- Finite-index multiplicativity of the first $L^2$-Betti number via an explicit
Eckmann--Shapiro isomorphism: $\beta_1^{(2)}(H) = [G : H] \cdot \beta_1^{(2)}(G)$. -/
theorem firstL2Betti_subgroup {G : Type u} [Group G] [hfg : Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] : firstL2Betti H = (H.index : ℝ) * firstL2Betti G := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hfg; let s : S → G := Subtype.val
  have hs : Subgroup.closure (Set.range s) = ⊤ := by rwa [Subtype.range_coe_subtype]
  obtain ⟨_, T, _, hT⟩ := Group.fg_iff'.mp (inferInstance : Group.FG H)
  let t : T → H := Subtype.val
  have ht : Subgroup.closure (Set.range t) = ⊤ := by rwa [Subtype.range_coe_subtype]
  rw [firstL2Betti_eq_of_gen t ht, firstL2Betti_eq_of_gen s hs]; dsimp only [firstL2BettiOfGen]
  have : CompleteSpace ↥(harmonicSubmodule s) := (isClosed_harmonicSubmodule s hs).completeSpace_coe
  have : CompleteSpace ↥(harmonicSubmodule t) := (isClosed_harmonicSubmodule t ht).completeSpace_coe
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H); let Θ := cosetL2Equiv H; let ΘI := cosetPiEquiv H (I := S)
  let Htilde : Submodule ℝ (PiLp 2 (fun _ : S × (G ⧸ H) ↦ lp (fun _ : H ↦ ℝ) 2)) :=
    (harmonicSubmodule s).map ΘI.toLinearMap
  have hHtilde_closed :
      IsClosed (Htilde : Set (PiLp 2 (fun _ : S × (G ⧸ H) ↦ lp (fun _ : H ↦ ℝ) 2))) := by
    have heq : (Htilde : Set (PiLp 2 (fun _ : S × (G ⧸ H) ↦ lp (fun _ : H ↦ ℝ) 2))) =
        ΘI.symm ⁻¹' (harmonicSubmodule s : Set _) := by
      ext w; simp only [Htilde, SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ by simpa using hv,
        fun hw ↦ ⟨ΘI.symm w, hw, ΘI.apply_symm_apply w⟩⟩
    rw [heq]; exact (isClosed_harmonicSubmodule s hs).preimage ΘI.symm.continuous
  have : CompleteSpace ↥Htilde := hHtilde_closed.completeSpace_coe
  have hdim_mul := vonNeumannDim_map_cosetPiEquiv H (harmonicSubmodule s)
    (fun g _ hv ↦ harmonicSubmodule_rightRegPi s g hv)
  let σ : G → G ⧸ H → G ⧸ H := fun g q ↦ ((cosetEquiv H).symm (g⁻¹ * cosetRep H q)).1
  let α : G → G ⧸ H → H := fun g q ↦ ((cosetEquiv H).symm (g⁻¹ * cosetRep H q)).2
  have hschreier : ∀ g q, cosetRep H (σ g q) * (α g q : G) = g⁻¹ * cosetRep H q := fun g q ↦
    (cosetEquiv H).apply_symm_apply (g⁻¹ * cosetRep H q)
  have hΘ_left : ∀ g f q,
      (Θ (leftReg g f)).ofLp q = leftReg (α g q)⁻¹ ((Θ f).ofLp (σ g q)) := fun g f q ↦ by
    ext h; change f (g⁻¹ * (cosetRep H q * (h : G))) =
      f (cosetRep H (σ g q) * (((α g q)⁻¹)⁻¹ * h : H))
    exact congrArg (fun x ↦ (f : G → ℝ) x) (by
      rw [inv_inv, Subgroup.coe_mul, ← mul_assoc (cosetRep H _), hschreier, mul_assoc])
  have hcoc_α : ∀ g₁ g₂ q, (α (g₁ * g₂) q)⁻¹ = (α g₁ q)⁻¹ * (α g₂ (σ g₁ q))⁻¹ ∧
      σ (g₁ * g₂) q = σ g₂ (σ g₁ q) := fun g₁ g₂ q ↦ by
    have hp := Prod.mk.inj ((cosetEquiv H).injective
      (show cosetEquiv H (σ (g₁ * g₂) q, α (g₁ * g₂) q) =
          cosetEquiv H (σ g₂ (σ g₁ q), α g₂ (σ g₁ q) * α g₁ q) by
        change cosetRep H (σ (g₁ * g₂) q) * (α (g₁ * g₂) q : G) =
          cosetRep H (σ g₂ (σ g₁ q)) * ((α g₂ (σ g₁ q) * α g₁ q : H) : G)
        rw [hschreier, Subgroup.coe_mul, ← mul_assoc, hschreier, mul_assoc, hschreier,
          mul_inv_rev, mul_assoc]))
    exact ⟨by rw [hp.2, mul_inv_rev], hp.1⟩
  have hα_sub : ∀ h : H, (α (h : G) q₀)⁻¹ = h := fun h ↦ by
    have hp := Prod.mk.inj ((cosetEquiv H).injective
      (show cosetEquiv H (σ (h : G) q₀, α (h : G) q₀) = cosetEquiv H (q₀, h⁻¹) by
        change cosetRep H (σ (h : G) q₀) * (α (h : G) q₀ : G) = cosetRep H q₀ * ((h⁻¹ : H) : G)
        rw [hschreier, cosetRep_one, mul_one, one_mul, Subgroup.coe_inv]))
    rw [hp.2, inv_inv]
  let πH : lp (fun _ : G ↦ ℝ) 2 →L[ℝ] lp (fun _ : H ↦ ℝ) 2 :=
    (PiLp.proj 2 (fun _ : G ⧸ H ↦ lp (fun _ : H ↦ ℝ) 2) q₀).comp
      Θ.toContinuousLinearEquiv.toContinuousLinearMap
  have hπH_apply : ∀ (f : lp (fun _ : G ↦ ℝ) 2) (h : H), (πH f) h = f (h : G) := fun f h ↦ by
    change f (cosetRep H q₀ * (h : G)) = f (h : G); rw [cosetRep_one, one_mul]
  have hπH_left : ∀ (h₀ : H) f, πH (leftReg (h₀ : G) f) = leftReg h₀ (πH f) := fun h₀ f ↦ by
    ext h; simp [hπH_apply]
  have hπH_right : ∀ (h₀ : H) f, πH (rightReg (h₀ : G) f) = rightReg h₀ (πH f) := fun h₀ f ↦ by
    ext h; simp [hπH_apply]
  let Sh := piLpMap (fun j : T ↦ πH.comp (cocycleEval s hs (t j : G)))
  let Coind := piLpMap (fun i : S ↦ Θ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (piLpMap (fun q : G ⧸ H ↦ cocycleEval t ht (α (s i) q)⁻¹)))
  have hSh_coc : ∀ {c : G → lp (fun _ : G ↦ ℝ) 2}, IsOneCocycle c →
      IsOneCocycle (fun h : H ↦ πH (c (h : G))) ∧
      Sh (WithLp.toLp 2 (fun i ↦ c (s i))) = WithLp.toLp 2 (fun j ↦ πH (c (t j : G))) :=
    fun {c} hc ↦ ⟨fun h₁ h₂ ↦ by dsimp only; rw [Subgroup.coe_mul, hc, map_add, hπH_left], by
      ext j h; change (πH (cocycleEval s hs (t j : G) _)) h = (πH (c (t j : G))) h
      rw [cocycleEval_of_cocycle s hs hc]⟩
  have hCoind_coc : ∀ {b : H → lp (fun _ : H ↦ ℝ) 2}, IsOneCocycle b →
      let cb : G → lp (fun _ : G ↦ ℝ) 2 := fun g ↦ Θ.symm (WithLp.toLp 2 (fun q ↦ b (α g q)⁻¹))
      IsOneCocycle cb ∧
      Coind (WithLp.toLp 2 (fun j ↦ b (t j))) = WithLp.toLp 2 (fun i ↦ cb (s i)) := fun {b} hb ↦ by
    dsimp only; refine ⟨fun g₁ g₂ ↦ ?_, ?_⟩
    · dsimp only; apply Θ.injective; rw [map_add, Θ.apply_symm_apply, Θ.apply_symm_apply]
      ext q h; change (b (α (g₁ * g₂) q)⁻¹) h = ((WithLp.toLp 2 (fun q' ↦ b (α g₁ q')⁻¹)).ofLp q +
        (Θ (leftReg g₁ (Θ.symm (WithLp.toLp 2 (fun q' ↦ b (α g₂ q')⁻¹))))).ofLp q) h
      rw [hΘ_left, Θ.apply_symm_apply, (hcoc_α g₁ g₂ q).1, hb]
    · ext i x
      refine congrArg (fun u : lp (fun _ : G ↦ ℝ) 2 ↦ u x) (congrArg Θ.symm ?_)
      ext q h; change (cocycleEval t ht (α (s i) q)⁻¹ _) h = b (α (s i) q)⁻¹ h
      rw [cocycleEval_of_cocycle t ht hb]
  let Φ0 : ↥(harmonicSubmodule s) ≃L[ℝ] ↥(harmonicSubmodule t) :=
    harmonicEquivOfMaps (isClosed_cocycleSubmodule s hs) (isClosed_cocycleSubmodule t ht)
      (coboundarySubmodule_le_cocycleSubmodule s) (coboundarySubmodule_le_cocycleSubmodule t)
      rfl rfl Sh Coind
      (by rintro _ ⟨c, hc, rfl⟩; exact ⟨_, (hSh_coc hc).1, (hSh_coc hc).2⟩)
      (by rintro _ ⟨b, hb, rfl⟩; exact ⟨_, (hCoind_coc hb).1, (hCoind_coc hb).2⟩)
      (by
        rintro _ ⟨f, rfl⟩; refine Submodule.le_topologicalClosure _ ⟨πH f, ?_⟩
        rw [show (coboundaryMap s).toLinearMap f = WithLp.toLp 2 (fun i ↦ leftReg (s i) f - f) by
          ext i x; rfl, (hSh_coc (IsOneCocycle.coboundary f)).2]
        ext j h; simp [coboundaryMap_apply, map_sub, hπH_left])
      (by
        rintro _ ⟨f₀, rfl⟩; let F := Θ.symm (WithLp.toLp 2 (fun _ : G ⧸ H ↦ f₀))
        refine Submodule.le_topologicalClosure _ ⟨F, ?_⟩
        rw [show (coboundaryMap t).toLinearMap f₀ = WithLp.toLp 2 (fun j ↦ leftReg (t j) f₀ - f₀) by
          ext j h; rfl, (hCoind_coc (IsOneCocycle.coboundary f₀)).2]; ext i x
        have hF : ∀ g : G, leftReg g F - F =
            Θ.symm (WithLp.toLp 2 (fun q ↦ leftReg (α g q)⁻¹ f₀ - f₀)) := fun g ↦ by
          apply Θ.injective; rw [map_sub, Θ.apply_symm_apply, Θ.apply_symm_apply]; ext q h
          change ((Θ (leftReg g F)).ofLp q - f₀) h = (leftReg (α g q)⁻¹ f₀ - f₀) h
          rw [hΘ_left]; simp [F]
        change (leftReg (s i) F - F) x = _; rw [hF (s i)])
      (by
        rintro _ ⟨c, hc, rfl⟩; rw [(hSh_coc hc).2, (hCoind_coc (hSh_coc hc).1).2]
        let F := Θ.symm (WithLp.toLp 2 (fun q : G ⧸ H ↦ πH (c (cosetRep H q)⁻¹)))
        refine Submodule.le_topologicalClosure _ ⟨F, ?_⟩
        have hdiff : ∀ g : G, leftReg g F - F =
            c g - Θ.symm (WithLp.toLp 2 (fun q ↦ πH (c ((α g q)⁻¹ : G)))) := fun g ↦ by
          apply Θ.injective; rw [map_sub, map_sub, Θ.apply_symm_apply, Θ.apply_symm_apply]; ext q h
          have hFapp : ∀ q' : G ⧸ H, (Θ F).ofLp q' = πH (c (cosetRep H q')⁻¹) := fun q' ↦ by
            dsimp only [F]; rw [Θ.apply_symm_apply]
          change ((Θ (leftReg g F)).ofLp q - πH (c (cosetRep H q)⁻¹)) h =
            ((Θ (c g)).ofLp q - πH (c ((α g q)⁻¹ : G))) h
          rw [hΘ_left, hFapp]
          have hrel : (cosetRep H q)⁻¹ * g = ((α g q)⁻¹ : H) * (cosetRep H (σ g q))⁻¹ := by
            have := congrArg Inv.inv (hschreier g q); simp only [mul_inv_rev, inv_inv] at this
            rw [Subgroup.coe_inv]; exact this.symm
          have hcoc2 := congrArg πH
            (show c (cosetRep H q)⁻¹ + leftReg (cosetRep H q)⁻¹ (c g) =
                c (((α g q)⁻¹ : H) : G) +
                  leftReg (((α g q)⁻¹ : H) : G) (c (cosetRep H (σ g q))⁻¹) by
              rw [← hc, ← hc, hrel])
          rw [map_add, map_add, hπH_left (α g q)⁻¹] at hcoc2
          have hshift : πH (leftReg (cosetRep H q)⁻¹ (c g)) = (Θ (c g)).ofLp q := by
            ext h'; rw [hπH_apply, leftReg_apply, inv_inv]; rfl
          rw [hshift, Subgroup.coe_inv] at hcoc2
          have hpt := congrArg (fun u : lp (fun _ : H ↦ ℝ) 2 ↦ u h) hcoc2
          simp only [lp.coeFn_add, Pi.add_apply] at hpt
          simp only [lp.coeFn_sub, Pi.sub_apply]; linarith
        ext i x; change (leftReg (s i) F - F) x = _; rw [hdiff (s i)]; rfl)
      (by
        rintro _ ⟨b, hb, rfl⟩; rw [(hCoind_coc hb).2, (hSh_coc (hCoind_coc hb).1).2]
        have heq : WithLp.toLp 2 (fun j : T ↦ b (t j)) = WithLp.toLp 2 (fun j : T ↦
            πH (Θ.symm (WithLp.toLp 2 (fun q : G ⧸ H ↦ b (α (t j : G) q)⁻¹)))) := by
          ext j h
          change b (t j) h =
            ((Θ (Θ.symm (WithLp.toLp 2 (fun q : G ⧸ H ↦ b (α (t j : G) q)⁻¹)))).ofLp q₀) h
          rw [Θ.apply_symm_apply]; change b (t j) h = b (α (t j : G) q₀)⁻¹ h; rw [hα_sub]
        rw [← heq, sub_self]; exact Submodule.zero_mem _)
  have hΘI_right : ∀ (h₀ : H) (v : PiLp 2 (fun _ : S ↦ lp (fun _ : G ↦ ℝ) 2)),
      ΘI (rightRegPi (h₀ : G) v) = rightRegPi h₀ (ΘI v) := fun h₀ v ↦ by
    ext ⟨i, q⟩ h; change (v.ofLp i) (cosetRep H q * (h : G) * (h₀ : G)) =
      (v.ofLp i) (cosetRep H q * ((h * h₀ : H) : G)); rw [Subgroup.coe_mul, mul_assoc]
  have hdim_eq : vonNeumannDim Htilde = vonNeumannDim (harmonicSubmodule t) := by
    refine vonNeumannDim_eq_of_equivariant Htilde (harmonicSubmodule t)
      (by rintro h₀ _ ⟨v, hv, rfl⟩
          exact ⟨rightRegPi (h₀ : G) v, harmonicSubmodule_rightRegPi s (h₀ : G) hv, hΘI_right h₀ v⟩)
      (fun h₀ _ hw ↦ harmonicSubmodule_rightRegPi t h₀ hw)
      ((mapEquivOfLinearIsometry ΘI (harmonicSubmodule s)).trans Φ0) (fun h₀ w ↦ ?_)
    have hΘIsymm_right : ΘI.symm (rightRegPi h₀ w.1) = rightRegPi (h₀ : G) (ΘI.symm w.1) := by
      apply ΘI.injective; rw [ΘI.apply_symm_apply, hΘI_right, ΘI.apply_symm_apply]
    have hSh_right : Sh (rightRegPi (h₀ : G) (ΘI.symm w.1)) = rightRegPi h₀ (Sh (ΘI.symm w.1)) := by
      ext j h; change (πH (cocycleEval s hs (t j : G) (rightRegPi (h₀ : G) _))) h =
        (rightReg h₀ (πH (cocycleEval s hs (t j : G) _))) h
      rw [cocycleEval_rightRegPi, hπH_right]
    change (harmonicSubmodule t).starProjection (Sh (ΘI.symm (rightRegPi h₀ w.1))) =
      rightRegPi h₀ ((harmonicSubmodule t).starProjection (Sh (ΘI.symm w.1)))
    rw [hΘIsymm_right, hSh_right]
    exact starProjection_rightRegPi_comm (harmonicSubmodule t)
      (fun h _ hw ↦ harmonicSubmodule_rightRegPi t h hw) h₀ (Sh (ΘI.symm w.1))
  rw [← hdim_eq, hdim_mul]

/-- Strict positivity of the first $L^2$-Betti number implies finite-index rigidity:
any two isomorphic finite-index subgroups of $G$ have the same index. -/
theorem isFiniteIndexRigid_of_firstL2Betti_pos (G : Type u) [Group G] [Group.FG G]
    (hpos : 0 < firstL2Betti G) : Group.IsFiniteIndexRigid G := by
  intro H₁ H₂ _ _ ⟨φ⟩
  have h1 := firstL2Betti_subgroup H₁; have h2 := firstL2Betti_subgroup H₂
  have heq := firstL2Betti_mulEquiv φ
  exact_mod_cast (show (H₁.index : ℝ) = (H₂.index : ℝ) by nlinarith)

end PaperLib.GroupTheory.Cohomology
