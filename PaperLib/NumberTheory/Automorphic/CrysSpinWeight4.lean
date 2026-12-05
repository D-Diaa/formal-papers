module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crystalline and Borel-Ordinary Compatibility for Spinor Degree-Four Representations

Algebraic, symplectic, and non-archimedean Hodge-theoretic foundations of crystalline and
parabolic-ordinary compatibility at $p = \ell$ for regular Siegel weights $3 \le k_2 \le k_1$. -/
@[expose] public section
open Finset Matrix Polynomial Submodule
namespace NumberTheory.Automorphic.CrysSpinWeight4
private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
private theorem forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ r : Fin 5, P r
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
private theorem filter_lt_fin4 :
    (Finset.univ.filter (fun i : Fin 4 ↦ i.val < (0 : Fin 5).val) = ∅ ∧
      Finset.univ.filter (fun i : Fin 4 ↦ i.val < (1 : Fin 5).val) = {0}) ∧
      Finset.univ.filter (fun i : Fin 4 ↦ i.val < (2 : Fin 5).val) = {0, 1} ∧
      Finset.univ.filter (fun i : Fin 4 ↦ i.val < (3 : Fin 5).val) = {0, 1, 2} ∧
      Finset.univ.filter (fun i : Fin 4 ↦ i.val < (4 : Fin 5).val) = Finset.univ :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩
private theorem finrank_sub_congr {K : Type*} [Field K] {W₁ W₂ : Submodule K (Fin 4 → K)}
    (h : W₁ = W₂) : Module.finrank K W₁ = Module.finrank K W₂ := h ▸ rfl
private theorem finrank_top_fin4 {K : Type*} [Field K] :
    Module.finrank K (⊤ : Submodule K (Fin 4 → K)) = 4 := by
  rw [finrank_top, Module.finrank_fin_fun]
/-! ### 1. Regular Cohomological Siegel Weights and Spinor Hodge--Tate Weights -/
/-- Pair of cohomological genus-two Siegel weight parameters $(k_1, k_2) \in \mathbb{N}^2$. -/
structure SiegelWeight where
  /-- Dominant first Siegel weight parameter $k_1$. -/ k1 : ℕ
  /-- Second Siegel weight parameter $k_2$. -/ k2 : ℕ
/-- Canonical inhabited structure on `SiegelWeight` given by parallel weight $(3, 3)$. -/
scoped instance instInhabitedWeight : Inhabited SiegelWeight := ⟨⟨3, 3⟩⟩
/-- Parallel scalar Siegel weight $(k, k)$ of genus-two modular forms of scalar weight $k$. -/
def parallelWt (k : ℕ) : SiegelWeight := ⟨k, k⟩
/-- Coherent holomorphic Siegel weight range $2 \le k_2 \le k_1$. -/
def IsCoherentWt (w : SiegelWeight) : Prop := 2 ≤ w.k2 ∧ w.k2 ≤ w.k1
/-- Cohomological regular Siegel weight condition $3 \le k_2 \le k_1$. -/
def IsRegularWt (w : SiegelWeight) : Prop := 3 ≤ w.k2 ∧ w.k2 ≤ w.k1
/-- Parallel scalar weight $(k, k)$ is cohomologically regular if and only if $3 \le k$. -/
@[scoped simp] theorem isRegularWt_parallelWt_iff (k : ℕ) :
    IsRegularWt (parallelWt k) ↔ 3 ≤ k := by simp [IsRegularWt, parallelWt]
/-- Ordered 4-tuple of spinor Hodge--Tate weights $(0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3)$. -/
def spinHodge (w : SiegelWeight) : Fin 4 → ℕ := ![0, w.k2 - 2, w.k1 - 1, w.k1 + w.k2 - 3]
/-- Motivic similitude weight $m(k_1, k_2) = k_1 + k_2 - 3$ of the spinor representation. -/
def motivicWt (w : SiegelWeight) : ℕ := w.k1 + w.k2 - 3
/-- Total sum $\sum_{i=0}^3 w_i$ of the four spinor Hodge--Tate weights. -/
def hodgeSum (w : SiegelWeight) : ℕ := ∑ i : Fin 4, spinHodge w i
/-- Finite set of distinct values attained by `spinHodge w`. -/
def hodgeJumps (w : SiegelWeight) : Finset ℕ := Finset.univ.image (spinHodge w)
/-- Partial-sum function $r \mapsto \sum_{j < r} w_j \in \mathbb{Q}$ of the spinor Hodge polygon. -/
def hodgePoly (w : SiegelWeight) (r : Fin 5) : ℚ :=
  ∑ j ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.val < r.val), (spinHodge w j : ℚ)
/-- Zeroth spinor Hodge--Tate weight $w_0 = 0$. -/
@[scoped simp] theorem spinHodge_zero (w : SiegelWeight) : spinHodge w 0 = 0 := rfl
private theorem spinHodge_lt_chain {w : SiegelWeight} (hk2 : 3 ≤ w.k2) (hk12 : w.k2 ≤ w.k1) :
    0 < w.k2 - 2 ∧ w.k2 - 2 < w.k1 - 1 ∧ w.k1 - 1 < w.k1 + w.k2 - 3 := by omega
/-- Strict monotonicity of `spinHodge w` on `Fin 4` for every regular Siegel weight. -/
theorem spinHodge_strictMono {w : SiegelWeight} (hreg : IsRegularWt w) :
    StrictMono (spinHodge w) := by
  rcases spinHodge_lt_chain hreg.1 hreg.2 with ⟨h01, h12, h23⟩
  exact Fin.strictMono_iff_lt_succ.mpr fun ⟨i, hi⟩ ↦
    match i, hi with | 0, _ => h01 | 1, _ => h12 | 2, _ => h23
private theorem spinHodge_gaps_pos {w : SiegelWeight} (hreg : IsRegularWt w) :
    (0 : ℚ) < (spinHodge w 1 : ℚ) - (spinHodge w 0 : ℚ) ∧
      (0 : ℚ) < (spinHodge w 2 : ℚ) - (spinHodge w 1 : ℚ) ∧
      (0 : ℚ) < (spinHodge w 3 : ℚ) - (spinHodge w 2 : ℚ) :=
  have h := spinHodge_strictMono hreg
  ⟨sub_pos.mpr (Nat.cast_lt.mpr (h (by decide))), sub_pos.mpr (Nat.cast_lt.mpr (h (by decide))),
    sub_pos.mpr (Nat.cast_lt.mpr (h (by decide)))⟩
/-- Regular Siegel weights (including parallel $k \ge 3$) have four distinct Hodge jumps. -/
theorem regularWt_jumps_and_strictMono_iff {w : SiegelWeight} (hcoh : IsCoherentWt w)
    {u : SiegelWeight} (hreg : IsRegularWt u) {k : ℕ} (hk : 3 ≤ k) :
    (StrictMono (spinHodge w) ↔ IsRegularWt w) ∧
      (0 < u.k2 - 2 ∧ u.k2 - 2 < u.k1 - 1 ∧ u.k1 - 1 < u.k1 + u.k2 - 3) ∧
      (hodgeJumps u).card = 4 ∧ (hodgeJumps (parallelWt k)).card = 4 := by
  have hcard : ∀ v : SiegelWeight, IsRegularWt v → (hodgeJumps v).card = 4 := fun v hv ↦
    (Finset.card_image_of_injective _ (spinHodge_strictMono hv).injective).trans (by decide)
  refine ⟨⟨fun hsm ↦ ?_, spinHodge_strictMono⟩, spinHodge_lt_chain hreg.1 hreg.2,
    hcard u hreg, hcard (parallelWt k) ((isRegularWt_parallelWt_iff k).mpr hk)⟩
  have h01 : 0 < w.k2 - 2 := hsm (by decide : (0 : Fin 4) < 1)
  exact ⟨by omega, hcoh.2⟩
/-- Symplectic Hodge--Tate duality $w_i + w_{3-i} = k_1 + k_2 - 3$, sum, and polygon vertices. -/
theorem hodge_duality_and_vertices {w : SiegelWeight} (hk2 : 2 ≤ w.k2) (hk12 : w.k2 ≤ w.k1) :
    (∀ i : Fin 4, spinHodge w i + spinHodge w (Fin.rev i) = motivicWt w) ∧
      (spinHodge w 0 + spinHodge w 3 = motivicWt w ∧
        spinHodge w 1 + spinHodge w 2 = motivicWt w ∧ hodgeSum w = 2 * (w.k1 + w.k2 - 3)) ∧
      (hodgePoly w 0 = 0 ∧ hodgePoly w 1 = 0 ∧ hodgePoly w 2 = ((w.k2 - 2 : ℕ) : ℚ)) ∧
      (hodgePoly w 3 = ((w.k1 + w.k2 - 3 : ℕ) : ℚ) ∧
        hodgePoly w 4 = 2 * ((w.k1 + w.k2 - 3 : ℕ) : ℚ)) := by
  rcases filter_lt_fin4 with ⟨⟨_, hp1⟩, hp2, hp3, hp4⟩
  have hopp : ∀ i : Fin 4, spinHodge w i + spinHodge w (Fin.rev i) = motivicWt w :=
    forall_fin4 (Nat.zero_add _) (by omega : (w.k2 - 2) + (w.k1 - 1) = w.k1 + w.k2 - 3)
      (by omega : (w.k1 - 1) + (w.k2 - 2) = w.k1 + w.k2 - 3) (Nat.add_zero _)
  have htot : hodgeSum w = 2 * (w.k1 + w.k2 - 3) :=
    (Fin.sum_univ_four _).trans (by omega : 0 + (w.k2 - 2) + (w.k1 - 1) + (w.k1 + w.k2 - 3) = _)
  refine ⟨hopp, ⟨hopp 0, hopp 1, htot⟩, ⟨by simp [hodgePoly], ?_, ?_⟩, ?_, ?_⟩
  · rw [hodgePoly, hp1, Finset.sum_singleton, spinHodge_zero, Nat.cast_zero]
  · rw [hodgePoly, hp2, Finset.sum_pair (by decide)]
    simp [spinHodge]
  · rw [hodgePoly, hp3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    exact_mod_cast (by omega : 0 + ((w.k2 - 2) + (w.k1 - 1)) = w.k1 + w.k2 - 3)
  · rw [hodgePoly, hp4]
    exact_mod_cast (htot : ∑ i : Fin 4, spinHodge w i = 2 * (w.k1 + w.k2 - 3))
/-! ### 2. Four-Dimensional Symplectic Geometry, Pfaffian Identity, and Orthogonality -/
/-- Canonical $4 \times 4$ Siegel alternating matrix $J_4$ over a commutative ring $K$. -/
def sympForm (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K := TauCeti.JFin 2 K
private theorem sympForm_entries (K : Type*) [CommRing K] :
    (sympForm K 0 0 = 0 ∧ sympForm K 0 1 = 0 ∧ sympForm K 0 2 = -1 ∧ sympForm K 0 3 = 0) ∧
      (sympForm K 1 0 = 0 ∧ sympForm K 1 1 = 0 ∧ sympForm K 1 2 = 0 ∧ sympForm K 1 3 = -1) ∧
      (sympForm K 2 0 = 1 ∧ sympForm K 2 1 = 0 ∧ sympForm K 2 2 = 0 ∧ sympForm K 2 3 = 0) ∧
      (sympForm K 3 0 = 0 ∧ sympForm K 3 1 = 1 ∧ sympForm K 3 2 = 0 ∧ sympForm K 3 3 = 0) := by
  simp [sympForm, TauCeti.JFin_two_eq]
/-- Standard symplectic bilinear pairing $\langle u, v \rangle = u^{\mathsf{T}} J_4 v$ on $K^4$. -/
def sympPair {K : Type*} [CommRing K] (u v : Fin 4 → K) : K := u ⬝ᵥ (sympForm K *ᵥ v)
/-- Coordinate expansion and skew-symmetry of `sympPair`. -/
theorem sympPair_eq_and_swap {K : Type*} [CommRing K] (u v : Fin 4 → K) :
    sympPair u v = u 2 * v 0 + u 3 * v 1 - u 0 * v 2 - u 1 * v 3 ∧
      sympPair u v = -sympPair v u := by
  refine ⟨?_, TauCeti.dotProduct_JFin_mulVec_eq_neg (m := 2) v u⟩
  rcases sympForm_entries K with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  simp only [sympPair, dotProduct, Matrix.mulVec, Fin.sum_univ_four, e00, e01, e02, e03,
    e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  ring
/-- Alternating vanishing $\langle v, v \rangle = 0$ of `sympPair`. -/
@[scoped simp] theorem sympPair_self {K : Type*} [CommRing K] (v : Fin 4 → K) :
    sympPair v v = 0 := TauCeti.dotProduct_JFin_mulVec_self (m := 2) v
private def sympDual {K : Type*} [CommRing K] : (Fin 4 → K) →ₗ[K] ((Fin 4 → K) →ₗ[K] K) :=
  { toFun := fun v ↦ { toFun := fun u ↦ sympPair u v
                       map_add' := fun _ _ ↦ by simp [sympPair, add_dotProduct]
                       map_smul' := fun _ _ ↦ by simp [sympPair, smul_dotProduct] }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [sympPair, mulVec_add, dotProduct_add]
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [sympPair, mulVec_smul, dotProduct_smul] }
/-- Symplectic similitude relation $\varphi^{\mathsf{T}} J_4 \varphi = \mu J_4$ on $M_4(K)$. -/
def IsSympSim {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K) (mu : K) : Prop :=
  phiᵀ * sympForm K * phi = mu • sympForm K
private theorem isSympSim_sympForm (K : Type*) [CommRing K] : IsSympSim (sympForm K) 1 := by
  rw [IsSympSim, sympForm, TauCeti.JFin_transpose, Matrix.neg_mul, TauCeti.JFin_mul_self,
    neg_neg, Matrix.one_mul, one_smul]
/-- Siegel-form isometry, pairing equivariance, and Pfaffian identity $\det \varphi = \mu^2$. -/
theorem sympSim_pfaffian_and_pair {K : Type*} [CommRing K] {phi : Matrix (Fin 4) (Fin 4) K} {mu : K}
    (hsim : IsSympSim phi mu) (u v : Fin 4 → K) :
    IsSympSim (sympForm K) 1 ∧ sympPair (phi *ᵥ u) (phi *ᵥ v) = mu * sympPair u v ∧
      phi.det = mu ^ 2 ∧ (IsUnit phi.det ↔ IsUnit mu) := by
  have hpair : sympPair (phi *ᵥ u) (phi *ᵥ v) = mu * sympPair u v := by
    change (phi *ᵥ u) ⬝ᵥ (sympForm K *ᵥ (phi *ᵥ v)) = _
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hsim]
    simp [sympPair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rcases sympForm_entries K with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  let pf (A : Matrix (Fin 4) (Fin 4) K) : K := A 0 2 * A 1 3 - A 0 3 * A 1 2 - A 0 1 * A 2 3
  have hpf : phi.det = pf (phiᵀ * sympForm K * phi) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove, pf,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, e00, e01, e02, e03, e10, e11,
      e12, e13, e20, e21, e22, e23, e30, e31, e32, e33, mul_zero, add_zero, zero_add]
    dsimp
    ring
  have hdet : phi.det = mu ^ 2 := by
    rw [hpf, hsim]
    simp only [pf, Matrix.smul_apply, smul_eq_mul, e01, e02, e03, e12, e13, e23]
    ring
  refine ⟨isSympSim_sympForm K, hpair, hdet, ?_⟩
  rw [hdet]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨mu, mu * ↑w⁻¹, by rw [← mul_assoc, ← sq, ← hw, Units.mul_inv],
    by rw [mul_comm _ mu, ← mul_assoc, ← sq, ← hw, Units.mul_inv]⟩, rfl⟩, fun h ↦ h.pow 2⟩
/-- Determinant of `sympForm K` equals $1$. -/
@[scoped simp] theorem det_sympForm (K : Type*) [CommRing K] : (sympForm K).det = 1 :=
  (sympSim_pfaffian_and_pair (isSympSim_sympForm K) 0 0).2.2.1.trans (one_pow 2)
/-- Right symplectic orthogonal complement $W^\perp$ in $K^4$. -/
def sympOrtho {K : Type*} [CommRing K] (W : Submodule K (Fin 4 → K)) :
    Submodule K (Fin 4 → K) where
  carrier := {v | ∀ u ∈ W, sympPair u v = 0}
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    rw [sympPair, mulVec_add, dotProduct_add, ← sympPair, ← sympPair, hv₁ _ hu, hv₂ _ hu, add_zero]
  zero_mem' _ _ := by simp [sympPair]
  smul_mem' c {v} hv u hu := by
    rw [sympPair, Matrix.mulVec_smul, dotProduct_smul, ← sympPair, hv u hu, smul_zero]
/-- Symplectic orthogonal dimension law $\dim_K W + \dim_K W^\perp = 4$ over any field $K$. -/
theorem finrank_add_sympOrtho {K : Type*} [Field K] (W : Submodule K (Fin 4 → K)) :
    Module.finrank K W + Module.finrank K (sympOrtho W) = 4 := by
  let res : (Fin 4 → K) →ₗ[K] Module.Dual K W :=
    { toFun := fun v ↦ (sympDual v).domRestrict W
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have hker : LinearMap.ker res = sympOrtho W := SetLike.ext fun v ↦
    ⟨fun h u hu ↦ LinearMap.congr_fun h ⟨u, hu⟩, fun h ↦ LinearMap.ext fun ⟨u, hu⟩ ↦ h u hu⟩
  have hsurj : Function.Surjective res := fun f ↦ by
    obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W
    let psi := (LinearMap.coprod f 0).comp (Submodule.prodEquivOfIsCompl W Q hWQ).symm.toLinearMap
    refine ⟨![psi (Pi.single 2 1), psi (Pi.single 3 1),
      -psi (Pi.single 0 1), -psi (Pi.single 1 1)], LinearMap.ext fun ⟨u, hu⟩ ↦ ?_⟩
    have hsymm : (W.prodEquivOfIsCompl Q hWQ).symm u = (⟨u, hu⟩, 0) :=
      (W.prodEquivOfIsCompl Q hWQ).toEquiv.symm_apply_eq.mpr (by simp)
    have hpsi_u : psi u = f ⟨u, hu⟩ := by
      change LinearMap.coprod f 0 ((W.prodEquivOfIsCompl Q hWQ).symm u) = f ⟨u, hu⟩
      rw [hsymm]
      simp
    have hu_eq : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 +
        u 2 • Pi.single 2 1 + u 3 • Pi.single 3 1 :=
      funext (forall_fin4 (by simp) (by simp) (by simp) (by simp))
    have hpsi_lin : psi u = u 0 * psi (Pi.single 0 1) + u 1 * psi (Pi.single 1 1) +
        u 2 * psi (Pi.single 2 1) + u 3 * psi (Pi.single 3 1) := by
      conv_lhs => rw [hu_eq]
      simp [map_add, map_smul, smul_eq_mul]
    change sympPair u _ = f ⟨u, hu⟩
    rw [(sympPair_eq_and_swap u _).1, ← hpsi_u, hpsi_lin]
    dsimp
    ring
  have hsum := LinearMap.finrank_range_add_finrank_ker res
  rwa [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun] at hsum
/-- Double orthogonal involution $(W^\perp)^\perp = W$ on subspaces of $K^4$. -/
@[scoped simp] theorem sympOrtho_sympOrtho {K : Type*} [Field K] (W : Submodule K (Fin 4 → K)) :
    sympOrtho (sympOrtho W) = W := by
  have hle : W ≤ sympOrtho (sympOrtho W) := fun w hw v hv ↦ by
    rw [(sympPair_eq_and_swap v w).2, hv w hw, neg_zero]
  have h1 := finrank_add_sympOrtho W
  have h2 := finrank_add_sympOrtho (sympOrtho W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
/-- Isotropic subspace predicate $W \le W^\perp$ for `sympForm K`. -/
def IsIsotropic {K : Type*} [CommRing K] (W : Submodule K (Fin 4 → K)) : Prop := W ≤ sympOrtho W
/-- Maximal isotropic (Lagrangian) subspace predicate $W^\perp = W$ in $K^4$. -/
def IsLagrangian {K : Type*} [CommRing K] (W : Submodule K (Fin 4 → K)) : Prop := sympOrtho W = W
/-- Over a field $K$, $W \le K^4$ is Lagrangian iff $W$ is isotropic and $\dim_K W = 2$. -/
theorem isLagrangian_iff_isotropic_finrank {K : Type*} [Field K] (W : Submodule K (Fin 4 → K)) :
    IsLagrangian W ↔ IsIsotropic W ∧ Module.finrank K W = 2 := by
  have hdim := finrank_add_sympOrtho W
  refine ⟨fun hlag ↦ ?_, fun ⟨hiso, hrk⟩ ↦ (Submodule.eq_of_le_of_finrank_eq hiso (by omega)).symm⟩
  rw [show sympOrtho W = W from hlag] at hdim
  exact ⟨le_of_eq hlag.symm, by omega⟩
/-- Stability of $W \le K^4$ under multiplication by $\varphi \in M_4(K)$. -/
def IsPhiStable {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K)
    (W : Submodule K (Fin 4 → K)) : Prop := ∀ v ∈ W, phi *ᵥ v ∈ W
/-- Orthogonal complement $W^\perp$ of a $\varphi$-stable subspace is $\varphi$-stable. -/
theorem sympOrtho_phiStable {K : Type*} [Field K] {phi : Matrix (Fin 4) (Fin 4) K} {mu : K}
    (hsim : IsSympSim phi mu) (hmu : mu ≠ 0) {W : Submodule K (Fin 4 → K)}
    (hW : IsPhiStable phi W) : IsPhiStable phi (sympOrtho W) := by
  have hdet : IsUnit phi.det := (sympSim_pfaffian_and_pair hsim 0 0).2.2.2.mpr (IsUnit.mk0 mu hmu)
  have hinj : Function.Injective (phi.mulVecLin.domRestrict W) := fun x y hxy ↦ by
    rcases (Matrix.isUnit_iff_isUnit_det phi).mpr hdet with ⟨u, rfl⟩
    exact Subtype.ext (by simpa [Matrix.mulVec_mulVec] using congrArg (u⁻¹.val *ᵥ ·) hxy)
  have hle : LinearMap.range (phi.mulVecLin.domRestrict W) ≤ W := by
    rintro _ ⟨w, rfl⟩
    exact hW w.1 w.2
  have heq := Submodule.eq_of_le_of_finrank_eq hle (LinearMap.finrank_range_of_inj hinj)
  intro v hv u hu
  rcases heq.symm ▸ hu with ⟨u₀, rfl⟩
  change sympPair (phi *ᵥ u₀.1) (phi *ᵥ v) = 0
  rw [(sympSim_pfaffian_and_pair hsim u₀.1 v).2.1, hv u₀.1 u₀.2, mul_zero]
/-- Coordinate subspace $\{v \in K^4 \mid \forall i \notin s,\, v_i = 0\} \le K^4$. -/
def coordSub (K : Type*) [CommRing K] (s : Finset (Fin 4)) : Submodule K (Fin 4 → K) where
  carrier := {v | ∀ i : Fin 4, i ∉ s → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hv i hi := by simp [hv i hi]
private theorem coordSub_inf_disjoint {K : Type*} [CommRing K] {s₁ s₂ : Finset (Fin 4)}
    (hdisj : s₁ ∩ s₂ = ∅) : coordSub K s₁ ⊓ coordSub K s₂ = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨h1, h2⟩ ↦ (Submodule.mem_bot K).mpr <| funext fun i ↦
    if hi : i ∈ s₁ then h2 i fun h' ↦ Finset.notMem_empty i (hdisj ▸ Finset.mem_inter.mpr ⟨hi, h'⟩)
    else h1 i hi
/-- Dimension of `coordSub K s` over a field $K$ equals `s.card`. -/
@[scoped simp] theorem finrank_coordSub {K : Type*} [Field K] (s : Finset (Fin 4)) :
    Module.finrank K (coordSub K s) = s.card := by
  let e : (s → K) ≃ₗ[K] coordSub K s :=
    { toFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0, fun i hi ↦ by simp [hi]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦
        if hi : i ∈ s then by simp [hi] else by simp [hi])
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun i ↦
        if hi : i ∈ s then by simp [hi] else by simp [hi])
      invFun := fun v j ↦ v.1 j.1
      left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj]
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun i ↦
        if hi : i ∈ s then by simp [hi] else by simp [hi, hv i hi]) }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
private theorem sympOrtho_coordSub {K : Type*} [Field K] (s : Finset (Fin 4)) :
    sympOrtho (coordSub K s) = coordSub K (Finset.univ \ s.image ![2, 3, 0, 1]) := by
  let rJ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hinv : ∀ j : Fin 4, rJ (rJ j) = j := by decide
  ext v
  change (∀ u ∈ coordSub K s, sympPair u v = 0) ↔ ∀ i : Fin 4, i ∉ _ → v i = 0
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_image]
  refine ⟨fun hv i ⟨j, hj, hji⟩ ↦ ?_, fun hv u hu ↦ ?_⟩
  · have hp := hv (Pi.single j 1) fun k hk ↦
      Pi.single_eq_of_ne (M := fun _ ↦ K) (fun h : k = j ↦ hk (h.symm ▸ hj)) 1
    rw [(sympPair_eq_and_swap _ v).1] at hp
    subst hji
    match j, hp with
    | ⟨0, _⟩, h => simpa [Pi.single_apply] using h | ⟨1, _⟩, h => simpa [Pi.single_apply] using h
    | ⟨2, _⟩, h => simpa [Pi.single_apply] using h | ⟨3, _⟩, h => simpa [Pi.single_apply] using h
  · have ht : ∀ j : Fin 4, u (rJ j) * v j = 0 := fun j ↦
      if h : rJ j ∈ s then by rw [hv j ⟨rJ j, h, hinv j⟩, mul_zero]
      else by rw [hu (rJ j) h, zero_mul]
    rw [(sympPair_eq_and_swap u v).1, show u 2 * v 0 = 0 from ht 0, show u 3 * v 1 = 0 from ht 1,
      show u 0 * v 2 = 0 from ht 2, show u 1 * v 3 = 0 from ht 3]
    ring
/-- Diagonal $4 \times 4$ matrix $\mathrm{diag}(d_0, d_1, d_2, d_3) \in M_4(K)$. -/
def diagSim4 {K : Type*} [Zero K] (d0 d1 d2 d3 : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal ![d0, d1, d2, d3]
/-- Symplectic similitude criterion `d0 * d2 = mu` and `d1 * d3 = mu` for `diagSim4`. -/
theorem isSympSim_diagSim4 {K : Type*} [CommRing K] {d0 d1 d2 d3 mu : K}
    (h02 : d0 * d2 = mu) (h13 : d1 * d3 = mu) : IsSympSim (diagSim4 d0 d1 d2 d3) mu := by
  rcases sympForm_entries K with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  refine Matrix.ext (forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_))
  all_goals simp only [diagSim4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Fin.reduceEq, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22,
    e23, e30, e31, e32, e33]
  all_goals first | linear_combination | linear_combination -h02 | linear_combination -h13 |
    linear_combination h02 | linear_combination h13
/-! ### 3. Filtered Symplectic $\varphi$-Modules $D_{\mathrm{cris}}$ and Spinor Hecke Polynomials -/
/-- Four-dimensional filtered symplectic $\varphi$-module $D_{\mathrm{cris}}$ over $K$. -/
structure CrysPhiMod (K : Type*) [CommRing K] where
  /-- Underlying cohomological Siegel weight $(k_1, k_2)$. -/ wt : SiegelWeight
  /-- Crystalline Frobenius $4 \times 4$ matrix $\varphi$. -/ phi : Matrix (Fin 4) (Fin 4) K
  /-- Symplectic similitude multiplier $\mu_\ell \in K$. -/ sim : K
  /-- Descending Hodge chain $V_0, \dots, V_4$. -/ hodgeStep : Fin 5 → Submodule K (Fin 4 → K)
/-- Symplectic descending 4-step Hodge chain conditions on $V_\bullet$. -/
def IsHodgeChain {K : Type*} [Field K] (V : Fin 5 → Submodule K (Fin 4 → K)) : Prop :=
  (V 0 = ⊤ ∧ V 4 = ⊥) ∧ (∀ i : Fin 4, V i.succ ≤ V i.castSucc) ∧
    (∀ r : Fin 5, Module.finrank K (V r) + r.val = 4) ∧ (IsLagrangian (V 2) ∧ sympOrtho (V 3) = V 1)
/-- Well-formedness predicate for a regular 4D crystalline symplectic $\varphi$-module. -/
def IsCrysMod {K : Type*} [Field K] (D : CrysPhiMod K) : Prop :=
  IsRegularWt D.wt ∧ (IsSympSim D.phi D.sim ∧ IsUnit D.phi.det) ∧ IsHodgeChain D.hodgeStep
/-- Exhaustive separated Hodge filtration $\mathrm{Fil}^n D \le K^4$ jumping at `spinHodge D.wt`. -/
def hodgeFil {K : Type*} [CommRing K] (D : CrysPhiMod K) (n : ℕ) : Submodule K (Fin 4 → K) :=
  D.hodgeStep (if n ≤ spinHodge D.wt 0 then 0 else if n ≤ spinHodge D.wt 1 then 1
    else if n ≤ spinHodge D.wt 2 then 2 else if n ≤ spinHodge D.wt 3 then 3 else 4)
/-- Dimension $\dim_K \mathrm{Fil}^n D - \dim_K \mathrm{Fil}^{n+1} D$ of the $n$-th Hodge piece. -/
noncomputable def grHodgeDim {K : Type*} [Field K] (D : CrysPhiMod K) (n : ℕ) : ℕ :=
  Module.finrank K (hodgeFil D n) - Module.finrank K (hodgeFil D (n + 1))
/-- Exhaustiveness, separatedness, antitonicity, and jump characterization of `hodgeFil D`. -/
theorem hodgeFil_props_and_jumps {K : Type*} [Field K] {D : CrysPhiMod K} (hcrys : IsCrysMod D)
    {n : ℕ} (hn : spinHodge D.wt 3 < n) (m : ℕ) :
    hodgeFil D 0 = ⊤ ∧ hodgeFil D n = ⊥ ∧ Antitone (hodgeFil D) ∧
      grHodgeDim D m = if m ∈ hodgeJumps D.wt then 1 else 0 := by
  rcases hcrys with ⟨hreg, _, ⟨hV0, hV4⟩, hdesc, hrk, _⟩
  rcases spinHodge_lt_chain hreg.1 hreg.2 with ⟨_, _, _⟩
  rcases (⟨rfl, rfl, rfl, rfl⟩ : spinHodge D.wt 0 = 0 ∧ spinHodge D.wt 1 = D.wt.k2 - 2 ∧
    spinHodge D.wt 2 = D.wt.k1 - 1 ∧ spinHodge D.wt 3 = D.wt.k1 + D.wt.k2 - 3) with
    ⟨hw0, hw1, hw2, hw3⟩
  rw [hw3] at hn
  let idx (t : ℕ) : Fin 5 := if t ≤ spinHodge D.wt 0 then 0 else if t ≤ spinHodge D.wt 1 then 1
    else if t ≤ spinHodge D.wt 2 then 2 else if t ≤ spinHodge D.wt 3 then 3 else 4
  refine ⟨by simp [hodgeFil, hV0], ?_, fun a b hab ↦ ?_, ?_⟩
  · rw [hodgeFil, hw0, hw1, hw2, hw3]
    split_ifs
    all_goals first | exact hV4 | omega
  · rw [hodgeFil, hodgeFil, hw0, hw1, hw2, hw3]
    apply Fin.antitone_iff_succ_le.mpr hdesc
    split_ifs
    all_goals first | exact le_rfl | decide | omega
  · have hmem : m ∈ hodgeJumps D.wt ↔
        m = 0 ∨ m = D.wt.k2 - 2 ∨ m = D.wt.k1 - 1 ∨ m = D.wt.k1 + D.wt.k2 - 3 := by
      simp [hodgeJumps, spinHodge, Fin.exists_fin_succ, eq_comm]
    have hfil_rk : ∀ t : ℕ, Module.finrank K (D.hodgeStep (idx t)) = 4 - (idx t).val :=
      fun t ↦ Nat.eq_sub_of_add_eq (hrk (idx t))
    change Module.finrank K (D.hodgeStep (idx m)) - Module.finrank K (D.hodgeStep (idx (m + 1))) = _
    rw [hfil_rk m, hfil_rk (m + 1), ite_congr (propext hmem) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    dsimp only [idx]
    rw [hw0, hw1, hw2, hw3]
    simp only [apply_ite Fin.val]
    split_ifs
    all_goals omega
/-- Degree-$4$ crystalline Frobenius polynomial $Q_\varphi(X) = \det(I_4 - X \varphi) \in K[X]$. -/
noncomputable def frobPoly {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K) : K[X] :=
  phi.charpolyRev
/-- Factored degree-$4$ Frobenius polynomial $\prod_{i=0}^3 (1 - \beta_i X) \in K[X]$. -/
noncomputable def eigenPoly {K : Type*} [CommRing K] (beta : Fin 4 → K) : K[X] :=
  ∏ i : Fin 4, (1 - C (beta i) * X)
/-- Constant/linear coefficients of `frobPoly` and factorization on `diagSim4`. -/
theorem frobPoly_diag_and_trace {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K)
    (d0 d1 d2 d3 : K) :
    (frobPoly phi).coeff 0 = 1 ∧ (frobPoly phi).coeff 1 = -phi.trace ∧
      frobPoly (diagSim4 d0 d1 d2 d3) = eigenPoly ![d0, d1, d3, d2] := by
  refine ⟨by rw [frobPoly, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev],
    Matrix.coeff_charpolyRev_eq_neg_trace phi, ?_⟩
  let d : Fin 4 → K := ![d0, d1, d2, d3]
  have hdiag : (1 : Matrix (Fin 4) (Fin 4) K[X]) - (X : K[X]) • (diagSim4 d0 d1 d2 d3).map C =
      Matrix.diagonal fun i ↦ 1 - C (d i) * X := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [diagSim4, d, smul_eq_mul]
    · simp [diagSim4, hij]
  rw [frobPoly, Matrix.charpolyRev, hdiag, Matrix.det_diagonal, eigenPoly, Fin.prod_univ_four,
    Fin.prod_univ_four]
  dsimp [d]
  ring
/-- Local unramified $\mathrm{GSp}_4(\mathbb{Q}_\ell)$ spinor Hecke parameters at prime $\ell$. -/
structure SpinHecke (K : Type*) where
  /-- Rational prime $\ell$ at which $\pi_\ell$ is unramified. -/ primeNat : ℕ
  /-- Cohomological Siegel weight $(k_1, k_2)$. -/ wt : SiegelWeight
  /-- Spinor $T(\ell)$-eigenvalue $a_1 \in K$. -/ a1 : K
  /-- Klingen degree-$2$ Hecke parameter $a_2 \in K$. -/ a2 : K
  /-- Unramified central-character value $\chi_\pi(\ell) \in K$. -/ centralVal : K
/-- Motivic similitude eigenvalue $\mu_\ell = \chi_\pi(\ell)\,\ell^{k_1 + k_2 - 3} \in K$. -/
def heckeSim {K : Type*} [CommRing K] (H : SpinHecke K) : K :=
  H.centralVal * (H.primeNat : K) ^ motivicWt H.wt
/-- Degree-$4$ spinor Hecke polynomial $Q_{\pi, \ell}(X)$ over $K$. -/
noncomputable def heckePoly {K : Type*} [CommRing K] (H : SpinHecke K) : K[X] :=
  1 - C H.a1 * X + C (H.a2 + 2 * heckeSim H) * X ^ 2 -
    C (heckeSim H * H.a1) * X ^ 3 + C (heckeSim H ^ 2) * X ^ 4
/-- Algebraic identification `eigenPoly beta = heckePoly H` and coefficient reciprocity under
symplectic pairing and symmetric-sum relations on `beta`. -/
theorem heckePoly_compat_and_reciprocity {K : Type*} [CommRing K] (H : SpinHecke K)
    (beta : Fin 4 → K) (hp03 : beta 0 * beta 3 = heckeSim H) (hp12 : beta 1 * beta 2 = heckeSim H)
    (ha1 : H.a1 = beta 0 + beta 1 + beta 2 + beta 3)
    (ha2 : H.a2 = (beta 0 + beta 3) * (beta 1 + beta 2)) :
    eigenPoly beta = heckePoly H ∧ (heckePoly H).coeff 0 = 1 ∧
      (heckePoly H).coeff 3 = heckeSim H * (heckePoly H).coeff 1 ∧
      (heckePoly H).coeff 4 = heckeSim H ^ 2 := by
  have hc2 : H.a2 + 2 * heckeSim H = beta 0 * beta 1 + beta 0 * beta 2 + beta 0 * beta 3 +
      beta 1 * beta 2 + beta 1 * beta 3 + beta 2 * beta 3 := by
    linear_combination ha2 - hp03 - hp12
  have hc3 : heckeSim H * H.a1 = beta 0 * beta 1 * beta 2 + beta 0 * beta 1 * beta 3 +
      beta 0 * beta 2 * beta 3 + beta 1 * beta 2 * beta 3 := by
    linear_combination heckeSim H * ha1 - (beta 1 + beta 2) * hp03 - (beta 0 + beta 3) * hp12
  have hc4 : heckeSim H ^ 2 = beta 0 * beta 1 * beta 2 * beta 3 := by
    linear_combination -(heckeSim H * hp03) - beta 0 * beta 3 * hp12
  refine ⟨by rw [eigenPoly, Fin.prod_univ_four, heckePoly, hc2, hc3, hc4, ha1]
             simp only [map_add, map_mul]
             ring, ?_⟩
  simp only [heckePoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Nat.reduceEqDiff,
    ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  exact ⟨trivial, by ring, trivial⟩
/-! ### 4. Non-Archimedean Valuations, Schubert Bounds, and Mazur's Polygon Inequalities -/
/-- Rational-valued local valuation map $v : K \to \mathbb{Q}$ on a field $K$. -/
structure LocalVal (K : Type*) where
  /-- Underlying additive valuation map $v : K \to \mathbb{Q}$. -/ vFun : K → ℚ
/-- Non-archimedean additive valuation axioms on nonzero elements of a field $K$. -/
def IsNonarchVal {K : Type*} [Field K] (val : LocalVal K) : Prop :=
  (val.vFun 1 = 0 ∧ val.vFun (-1) = 0) ∧
    (∀ x y : K, x ≠ 0 → y ≠ 0 → val.vFun (x * y) = val.vFun x + val.vFun y) ∧
    (∀ x y : K, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (val.vFun x) (val.vFun y) ≤ val.vFun (x + y))
private theorem ne_of_vFun_ne {K : Type*} {val : LocalVal K} {x y : K}
    (h : val.vFun x ≠ val.vFun y) : x ≠ y := fun hxy ↦ h (congrArg val.vFun hxy)
private theorem vFun_finset_prod {K : Type*} [Field K] {val : LocalVal K} (hv : IsNonarchVal val)
    {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    val.vFun (∏ i ∈ s, f i) = ∑ i ∈ s, val.vFun (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hv.1.1
  | @insert a s has ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, Finset.sum_insert has,
      hv.2.1 (f a) _ (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]
/-- Canonical $\ell$-adic valuation on $\mathbb{Q}$ wrapped as `LocalVal ℚ` via `padicValRat`. -/
noncomputable def ratPadicVal (ell : ℕ) : LocalVal ℚ := ⟨fun q ↦ (padicValRat ell q : ℚ)⟩
/-- For every prime $\ell$, `ratPadicVal ell` satisfies `IsNonarchVal` on $\mathbb{Q}$. -/
theorem isNonarchVal_ratPadicVal (ell : ℕ) [Fact ell.Prime] : IsNonarchVal (ratPadicVal ell) := by
  refine ⟨⟨by simp [ratPadicVal], by simp [ratPadicVal]⟩, fun _ _ hx hy ↦ ?_, fun _ _ _ _ hxy ↦ ?_⟩
  · dsimp [ratPadicVal]
    exact_mod_cast padicValRat.mul (p := ell) hx hy
  · dsimp [ratPadicVal]
    exact_mod_cast padicValRat.min_le_padicValRat_add (p := ell) hxy
private theorem ratPadicVal_eq_of_pow (ell n : ℕ) [Fact ell.Prime] (q : ℚ)
    (hq : q = (ell : ℚ) ^ n) : (ratPadicVal ell).vFun q = (n : ℚ) := by
  simp [hq, ratPadicVal, padicValRat.pow (ell : ℚ)]
/-- Four-tuple of rational Newton slopes $(s_0, s_1, s_2, s_3) \in \mathbb{Q}^4$. -/
structure SlopeQuad where
  /-- First Newton slope $s_0$. -/ s0 : ℚ
  /-- Second Newton slope $s_1$. -/ s1 : ℚ
  /-- Third Newton slope $s_2$. -/ s2 : ℚ
  /-- Fourth Newton slope $s_3$. -/ s3 : ℚ
/-- Canonical inhabited instance on `SlopeQuad` given by $(0, 1, 2, 3)$. -/
scoped instance instInhabitedSlope : Inhabited SlopeQuad := ⟨⟨0, 1, 2, 3⟩⟩
/-- Indexed coordinate access `Fin 4 → ℚ` on `SlopeQuad`. -/
def slopeAt (s : SlopeQuad) : Fin 4 → ℚ := ![s.s0, s.s1, s.s2, s.s3]
/-- Partial Newton polygon sum $r \mapsto \sum_{j < r} s_j$ ($0 \le r \le 4$). -/
def newtonSum (s : SlopeQuad) (r : Fin 5) : ℚ :=
  ∑ j ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.val < r.val), slopeAt s j
/-- Nondecreasing slope ordering $s_0 \le s_1 \le s_2 \le s_3$. -/
def IsOrderedSlope (s : SlopeQuad) : Prop := s.s0 ≤ s.s1 ∧ s.s1 ≤ s.s2 ∧ s.s2 ≤ s.s3
/-- Mazur's Newton-above-Hodge polygon condition for Siegel weight $w$. -/
def IsAboveHodge (w : SiegelWeight) (s : SlopeQuad) : Prop :=
  (0 ≤ s.s0 ∧ ((w.k2 - 2 : ℕ) : ℚ) ≤ s.s0 + s.s1) ∧
    ((w.k1 + w.k2 - 3 : ℕ) : ℚ) ≤ s.s0 + s.s1 + s.s2 ∧
    s.s0 + s.s1 + s.s2 + s.s3 = 2 * ((w.k1 + w.k2 - 3 : ℕ) : ℚ)
/-- Symplectic Newton slope duality $s_0 + s_3 = s_1 + s_2 = k_1 + k_2 - 3$. -/
def IsSympSlope (w : SiegelWeight) (s : SlopeQuad) : Prop :=
  s.s0 + s.s3 = ((w.k1 + w.k2 - 3 : ℕ) : ℚ) ∧ s.s1 + s.s2 = ((w.k1 + w.k2 - 3 : ℕ) : ℚ)
/-- Equivalence between `IsAboveHodge w s` and vertexwise polygon domination. -/
theorem isAboveHodge_iff_polygon_dom {w : SiegelWeight} (hk2 : 2 ≤ w.k2) (hk12 : w.k2 ≤ w.k1)
    (s : SlopeQuad) : IsAboveHodge w s ↔
      (∀ r : Fin 5, hodgePoly w r ≤ newtonSum s r) ∧ newtonSum s 4 = hodgePoly w 4 := by
  rcases hodge_duality_and_vertices hk2 hk12 with ⟨_, _, ⟨hp0, hp1, hp2⟩, hp3, hp4⟩
  rcases filter_lt_fin4 with ⟨⟨_, hf1⟩, hf2, hf3, hf4⟩
  have hn0 : newtonSum s 0 = 0 := by simp [newtonSum]
  have hn1 : newtonSum s 1 = s.s0 :=
    (congrArg (∑ j ∈ ·, slopeAt s j) hf1).trans (Finset.sum_singleton _ 0)
  have hn2 : newtonSum s 2 = s.s0 + s.s1 :=
    (congrArg (∑ j ∈ ·, slopeAt s j) hf2).trans (Finset.sum_pair (by decide))
  have hn3 : newtonSum s 3 = s.s0 + s.s1 + s.s2 := by
    rw [newtonSum, hf3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp [slopeAt]
    ring
  have hn4 : newtonSum s 4 = s.s0 + s.s1 + s.s2 + s.s3 :=
    (congrArg (∑ j ∈ ·, slopeAt s j) hf4).trans (Fin.sum_univ_four _)
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨forall_fin5 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith), by linarith⟩, fun ⟨hall, h4⟩ ↦
    ⟨⟨by linarith [hall 1], by linarith [hall 2]⟩, by linarith [hall 3], by linarith⟩⟩
/-- Symplectic pairing $\beta_0 \beta_3 = \beta_1 \beta_2 = \mu_\ell$ implies `IsSympSlope w`. -/
theorem sympSlope_of_eigen_pairing {K : Type*} [Field K] {val : LocalVal K} (hv : IsNonarchVal val)
    {w : SiegelWeight} {beta : Fin 4 → K} {mu : K} (hbeta : ∀ i : Fin 4, beta i ≠ 0)
    (hp03 : beta 0 * beta 3 = mu) (hp12 : beta 1 * beta 2 = mu)
    (hvmu : val.vFun mu = ((w.k1 + w.k2 - 3 : ℕ) : ℚ)) :
    let s : SlopeQuad := ⟨val.vFun (beta 0), val.vFun (beta 1), val.vFun (beta 2),
      val.vFun (beta 3)⟩
    IsSympSlope w s ∧ s.s0 + s.s1 + s.s2 + s.s3 = 2 * ((w.k1 + w.k2 - 3 : ℕ) : ℚ) := by
  intro s
  have hs03 : s.s0 + s.s3 = ((w.k1 + w.k2 - 3 : ℕ) : ℚ) :=
    (hv.2.1 (beta 0) (beta 3) (hbeta 0) (hbeta 3)).symm.trans ((congrArg val.vFun hp03).trans hvmu)
  have hs12 : s.s1 + s.s2 = ((w.k1 + w.k2 - 3 : ℕ) : ℚ) :=
    (hv.2.1 (beta 1) (beta 2) (hbeta 1) (hbeta 2)).symm.trans ((congrArg val.vFun hp12).trans hvmu)
  exact ⟨⟨hs03, hs12⟩, by linarith⟩
/-- Fontaine's induced Hodge number $t_H(D, W)$ on $W \le K^4$. -/
noncomputable def subHodgeNum {K : Type*} [Field K] (D : CrysPhiMod K)
    (W : Submodule K (Fin 4 → K)) : ℚ :=
  ∑ j : Fin 4, (spinHodge D.wt j : ℚ) * ((Module.finrank K ↥(W ⊓ D.hodgeStep j.castSucc) : ℚ) -
    (Module.finrank K ↥(W ⊓ D.hodgeStep j.succ) : ℚ))
private theorem subHodgeNum_eq_abel_gaps {K : Type*} [Field K] {D : CrysPhiMod K}
    (hV4 : D.hodgeStep 4 = ⊥) (W : Submodule K (Fin 4 → K)) :
    subHodgeNum D W = ((spinHodge D.wt 1 : ℚ) - (spinHodge D.wt 0 : ℚ)) *
        (Module.finrank K ↥(W ⊓ D.hodgeStep 1) : ℚ) +
      ((spinHodge D.wt 2 : ℚ) - (spinHodge D.wt 1 : ℚ)) *
        (Module.finrank K ↥(W ⊓ D.hodgeStep 2) : ℚ) +
      ((spinHodge D.wt 3 : ℚ) - (spinHodge D.wt 2 : ℚ)) *
        (Module.finrank K ↥(W ⊓ D.hodgeStep 3) : ℚ) := by
  rcases (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (0 : Fin 4).castSucc = 0 ∧
    (0 : Fin 4).succ = 1 ∧ (1 : Fin 4).castSucc = 1 ∧ (1 : Fin 4).succ = 2 ∧
    (2 : Fin 4).castSucc = 2 ∧ (2 : Fin 4).succ = 3 ∧ (3 : Fin 4).castSucc = 3 ∧
    (3 : Fin 4).succ = 4) with ⟨c0, s0, c1, s1, c2, s2, c3, s3⟩
  rw [subHodgeNum, Fin.sum_univ_four, c0, s0, c1, s1, c2, s2, c3, s3, spinHodge_zero, hV4,
    inf_bot_eq, finrank_bot, Nat.cast_zero]
  ring
private theorem weighted_gap_lb {g1 g2 g3 d1 d2 d3 b1 b2 b3 : ℚ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hg3 : 0 < g3) (hd1 : b1 ≤ d1) (hd2 : b2 ≤ d2) (hd3 : b3 ≤ d3) :
    g1 * b1 + g2 * b2 + g3 * b3 ≤ g1 * d1 + g2 * d2 + g3 * d3 ∧
      (g1 * d1 + g2 * d2 + g3 * d3 = g1 * b1 + g2 * b2 + g3 * b3 →
        d1 = b1 ∧ d2 = b2 ∧ d3 = b3) := by
  have p1 : 0 ≤ g1 * (d1 - b1) := mul_nonneg hg1.le (sub_nonneg.mpr hd1)
  have p2 : 0 ≤ g2 * (d2 - b2) := mul_nonneg hg2.le (sub_nonneg.mpr hd2)
  have p3 : 0 ≤ g3 * (d3 - b3) := mul_nonneg hg3.le (sub_nonneg.mpr hd3)
  exact ⟨by linarith, fun heq ↦
    ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : g1 * (d1 - b1) = 0)).resolve_left hg1.ne'),
     sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : g2 * (d2 - b2) = 0)).resolve_left hg2.ne'),
     sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : g3 * (d3 - b3) = 0)).resolve_left hg3.ne')⟩⟩
/-- **Grassmann--Schubert Hodge bound and transversality criterion** on `subHodgeNum D W`. -/
theorem subHodgeNum_schubert_iff {K : Type*} [Field K] {D : CrysPhiMod K} (hcrys : IsCrysMod D)
    {W : Submodule K (Fin 4 → K)} (r : Fin 5) (hr : Module.finrank K W = r.val) :
    hodgePoly D.wt r ≤ subHodgeNum D W ∧
      (subHodgeNum D W = hodgePoly D.wt r ↔ W ⊓ D.hodgeStep r = ⊥) := by
  rcases hcrys with ⟨hreg, _, ⟨_, hV4⟩, hdesc, hrk, _⟩
  rcases spinHodge_gaps_pos hreg with ⟨hg1, hg2, hg3⟩
  have hanti := Fin.antitone_iff_succ_le.mpr hdesc
  have hlb : ∀ j : Fin 5, r.val - j.val ≤ Module.finrank K ↥(W ⊓ D.hodgeStep j) := fun j ↦ by
    have hsup : Module.finrank K ↥(W ⊔ D.hodgeStep j) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W ⊔ D.hodgeStep j)
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq W (D.hodgeStep j)
    have hj := hrk j
    omega
  have hub_of_bot : W ⊓ D.hodgeStep r = ⊥ → ∀ j : Fin 5,
      Module.finrank K ↥(W ⊓ D.hodgeStep j) = r.val - j.val := fun hbot j ↦ by
    by_cases hrj : r ≤ j
    · have hrj_val : r.val ≤ j.val := hrj
      rw [eq_bot_iff.mpr ((inf_le_inf_left W (hanti hrj)).trans hbot.le), finrank_bot]
      omega
    · have hjr : j ≤ r := le_of_not_ge hrj
      have hinf : (W ⊓ D.hodgeStep j) ⊓ D.hodgeStep r = ⊥ := by
        rw [inf_assoc, inf_eq_right.mpr (hanti hjr), hbot]
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ D.hodgeStep j) (D.hodgeStep r)
      have hsup := Submodule.finrank_mono (sup_le (inf_le_right (a := W)) (hanti hjr))
      have hj := hrk j
      have hr_rk := hrk r
      have hlb_j := hlb j
      rw [hinf, finrank_bot, add_zero] at hgr
      omega
  have hpoly_eq : ((spinHodge D.wt 1 : ℚ) - (spinHodge D.wt 0 : ℚ)) *
        ((r.val - (1 : Fin 5).val : ℕ) : ℚ) +
      ((spinHodge D.wt 2 : ℚ) - (spinHodge D.wt 1 : ℚ)) * ((r.val - (2 : Fin 5).val : ℕ) : ℚ) +
      ((spinHodge D.wt 3 : ℚ) - (spinHodge D.wt 2 : ℚ)) * ((r.val - (3 : Fin 5).val : ℕ) : ℚ) =
      hodgePoly D.wt r := by
    rcases filter_lt_fin4 with ⟨⟨_, hf1⟩, hf2, hf3, hf4⟩
    clear hr hlb hub_of_bot
    revert r
    refine forall_fin5 (by simp [hodgePoly]) ?_ ?_ ?_ ?_
    on_goal 1 => rw [hodgePoly, hf1, Finset.sum_singleton]
    on_goal 2 => rw [hodgePoly, hf2, Finset.sum_pair (by decide)]
    on_goal 3 => rw [hodgePoly, hf3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    on_goal 4 => rw [hodgePoly, hf4, Fin.sum_univ_four]
    all_goals rw [spinHodge_zero, Nat.cast_zero]
    all_goals dsimp
    all_goals ring
  have hw := weighted_gap_lb hg1 hg2 hg3 (Nat.cast_le.mpr (hlb 1)) (Nat.cast_le.mpr (hlb 2))
    (Nat.cast_le.mpr (hlb 3))
  rw [subHodgeNum_eq_abel_gaps hV4 W]
  refine ⟨hpoly_eq ▸ hw.1, fun heq ↦ ?_, fun hbot ↦ by
    rw [hub_of_bot hbot 1, hub_of_bot hbot 2, hub_of_bot hbot 3, hpoly_eq]⟩
  rcases hw.2 (heq.trans hpoly_eq.symm) with ⟨hd1, hd2, hd3⟩
  match r with
  | ⟨0, _⟩ => simp [Submodule.finrank_eq_zero.mp hr]
  | ⟨1, _⟩ => exact Submodule.finrank_eq_zero.mp (Nat.cast_injective hd1)
  | ⟨2, _⟩ => exact Submodule.finrank_eq_zero.mp (Nat.cast_injective hd2)
  | ⟨3, _⟩ => exact Submodule.finrank_eq_zero.mp (Nat.cast_injective hd3)
  | ⟨4, _⟩ => simp [hV4]
/-- Intrinsic Newton number $t_N(D, W) = v_\ell(\det(\varphi|_W))$ via `LinearMap.det`. -/
noncomputable def subNewtonNum {K : Type*} [Field K] (val : LocalVal K) (D : CrysPhiMod K)
    (W : Submodule K (Fin 4 → K)) (hW : IsPhiStable D.phi W) : ℚ :=
  val.vFun (LinearMap.det (D.phi.mulVecLin.restrict hW))
/-- **Fontaine weak admissibility** of a filtered $\varphi$-module $D$ with respect to `val`. -/
def IsWeaklyAdmissible {K : Type*} [Field K] (val : LocalVal K) (D : CrysPhiMod K) : Prop :=
  (∀ (W : Submodule K (Fin 4 → K)) (hW : IsPhiStable D.phi W),
      subHodgeNum D W ≤ subNewtonNum val D W hW) ∧
    subHodgeNum D ⊤ = subNewtonNum val D ⊤ (fun _ _ ↦ Submodule.mem_top)
private theorem finrank_eigen_span {K : Type*} [Field K] {b : Fin 4 → (Fin 4 → K)}
    (hli : LinearIndependent K b) (S : Finset (Fin 4)) :
    Module.finrank K (Submodule.span K (b '' (S : Set (Fin 4)))) = S.card := by
  have hrng : Set.range (b ∘ (Subtype.val : S → Fin 4)) = b '' (S : Set (Fin 4)) :=
    Set.ext fun x ↦ by simp
  rw [← hrng, finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective), Fintype.card_coe]
private theorem subNewtonNum_congr {K : Type*} [Field K] (val : LocalVal K) (D : CrysPhiMod K)
    {W₁ W₂ : Submodule K (Fin 4 → K)} (h : W₁ = W₂)
    (hW₁ : IsPhiStable D.phi W₁) (hW₂ : IsPhiStable D.phi W₂) :
    subNewtonNum val D W₁ hW₁ = subNewtonNum val D W₂ hW₂ := h ▸ rfl
/-- Newton number `subNewtonNum` on a span of linearly independent $\varphi$-eigenvectors. -/
theorem subNewtonNum_eigen_span {K : Type*} [Field K] {val : LocalVal K} (hv : IsNonarchVal val)
    (D : CrysPhiMod K) {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K} (hli : LinearIndependent K b)
    (heig : ∀ i : Fin 4, D.phi *ᵥ b i = beta i • b i) (hbeta : ∀ i : Fin 4, beta i ≠ 0)
    (S : Finset (Fin 4)) : ∃ hW : IsPhiStable D.phi (Submodule.span K (b '' (S : Set (Fin 4)))),
      subNewtonNum val D (Submodule.span K (b '' (S : Set (Fin 4)))) hW =
        ∑ i ∈ S, val.vFun (beta i) := by
  let f : S → (Fin 4 → K) := fun j ↦ b j.1
  have hf_li : LinearIndependent K f := hli.comp Subtype.val Subtype.val_injective
  have hrng : b '' (S : Set (Fin 4)) = Set.range f := Set.ext fun x ↦ by simp [f]
  rw [hrng]
  have hW : IsPhiStable D.phi (Submodule.span K (Set.range f)) := fun v hv_mem ↦
    Submodule.span_induction (p := fun w _ ↦ D.phi *ᵥ w ∈ Submodule.span K (Set.range f))
      (fun x hx ↦ by
        rcases hx with ⟨j, rfl⟩
        simpa only [f, heig j.1] using Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self j)))
      (by simp) (fun _ _ _ _ hx hy ↦ by simpa [Matrix.mulVec_add] using Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by simpa [Matrix.mulVec_smul] using Submodule.smul_mem _ c hx) hv_mem
  refine ⟨hW, ?_⟩
  classical
  let bS : Module.Basis S K (Submodule.span K (Set.range f)) := Module.Basis.span hf_li
  let phiW := D.phi.mulVecLin.restrict hW
  have hmat : LinearMap.toMatrix bS bS phiW = Matrix.diagonal (fun j : S ↦ beta j.1) := by
    ext i j
    have hact : phiW (bS j) = beta j.1 • bS j := Subtype.ext (by
      change D.phi *ᵥ (bS j : Fin 4 → K) = beta j.1 • (bS j : Fin 4 → K)
      rw [Module.Basis.coe_span_apply hf_li j, heig j.1])
    rcases eq_or_ne i j with rfl | hij
    · simp [LinearMap.toMatrix_apply, hact, bS.repr_self]
    · simp [LinearMap.toMatrix_apply, hact, bS.repr_self, hij]
  rw [subNewtonNum, ← LinearMap.det_toMatrix bS phiW, hmat, Matrix.det_diagonal,
    vFun_finset_prod hv Finset.univ (fun j : S ↦ beta j.1) (fun j _ ↦ hbeta j.1)]
  exact Finset.sum_coe_sort S (fun i ↦ val.vFun (beta i))
private theorem subNewtonNum_top_eq {K : Type*} [Field K] {val : LocalVal K}
    (hv : IsNonarchVal val) (D : CrysPhiMod K) {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K}
    (hli : LinearIndependent K b) (heig : ∀ i : Fin 4, D.phi *ᵥ b i = beta i • b i)
    (hbeta : ∀ i : Fin 4, beta i ≠ 0) :
    subNewtonNum val D ⊤ (fun _ _ ↦ Submodule.mem_top) = ∑ i : Fin 4, val.vFun (beta i) := by
  have hrk4 : Module.finrank K ↥(Submodule.span K (b '' ↑(Finset.univ : Finset (Fin 4)))) =
      Module.finrank K (Fin 4 → K) := by
    rw [finrank_eigen_span hli Finset.univ, Module.finrank_fin_fun]
    rfl
  obtain ⟨hW4s, hN4⟩ := subNewtonNum_eigen_span hv D hli heig hbeta Finset.univ
  exact (subNewtonNum_congr val D (Submodule.eq_top_of_finrank_eq hrk4).symm
    (fun _ _ ↦ Submodule.mem_top) hW4s).trans hN4
/-- Newton-above-Hodge inequality for a weakly admissible `CrysPhiMod K` admitting a $K$-eigenbasis
of `D.phi` with nonzero eigenvalues `beta`. -/
theorem mazur_above_hodge_of_weakAdm {K : Type*} [Field K] {val : LocalVal K}
    (hv : IsNonarchVal val) {D : CrysPhiMod K} (hcrys : IsCrysMod D)
    (hwadm : IsWeaklyAdmissible val D) {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K}
    (hli : LinearIndependent K b) (heig : ∀ i : Fin 4, D.phi *ᵥ b i = beta i • b i)
    (hbeta : ∀ i : Fin 4, beta i ≠ 0) :
    let s : SlopeQuad := ⟨val.vFun (beta 0), val.vFun (beta 1), val.vFun (beta 2),
      val.vFun (beta 3)⟩
    IsAboveHodge D.wt s := by
  intro s
  rw [isAboveHodge_iff_polygon_dom (Nat.le_of_succ_le hcrys.1.1) hcrys.1.2]
  let pref (r : Fin 5) := Finset.univ.filter (fun i : Fin 4 ↦ i.val < r.val)
  have hcard : ∀ r : Fin 5, (pref r).card = r.val :=
    forall_fin5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsum : ∀ r : Fin 5, ∑ i ∈ pref r, val.vFun (beta i) = newtonSum s r := fun r ↦
    Finset.sum_congr rfl fun i _ ↦ forall_fin4 (P := fun j ↦ val.vFun (beta j) = slopeAt s j)
      rfl rfl rfl rfl i
  refine ⟨fun r ↦ ?_, ?_⟩
  · obtain ⟨hWr, hN⟩ := subNewtonNum_eigen_span hv D hli heig hbeta (pref r)
    exact (subHodgeNum_schubert_iff hcrys r ((finrank_eigen_span hli _).trans (hcard r))).1.trans
      ((hwadm.1 _ hWr).trans (by rw [hN, hsum r]))
  · rw [← hsum 4, show pref 4 = Finset.univ from filter_lt_fin4.2.2.2,
      ← subNewtonNum_top_eq hv D hli heig hbeta, ← hwadm.2]
    exact (subHodgeNum_schubert_iff hcrys 4 finrank_top_fin4).2.mpr (by simp [hcrys.2.2.1.2])
/-! ### 5. Borel-Ordinary Flag Equivalence and Uniqueness for Filtered $\varphi$-Modules -/
/-- Complete 4-step flag $F_0, F_1, F_2, F_3, F_4 \le K^4$ in four-dimensional symplectic space. -/
structure BorelFlag4 (K : Type*) [CommRing K] where
  /-- Ascending flag subspaces $F_0 \le \dots \le F_4$. -/ step : Fin 5 → Submodule K (Fin 4 → K)
/-- Symplectic Borel flag axioms: $F_0=\bot$, $F_4=\top$, $\dim F_r=r$, $F_1^\perp=F_3$. -/
def IsBorelFlag {K : Type*} [Field K] (F : BorelFlag4 K) : Prop :=
  (F.step 0 = ⊥ ∧ F.step 4 = ⊤) ∧ (∀ i : Fin 4, F.step i.castSucc ≤ F.step i.succ) ∧
    (∀ r : Fin 5, Module.finrank K (F.step r) = r.val) ∧
    (IsLagrangian (F.step 2) ∧ sympOrtho (F.step 1) = F.step 3)
/-- Stability of every step of `BorelFlag4 K` under $\varphi \in M_4(K)$. -/
def IsFlagStable {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K) (F : BorelFlag4 K) :
    Prop := ∀ r : Fin 5, IsPhiStable phi (F.step r)
/-- Transversality $F_r \cap V_r = \bot$ ($0 \le r \le 4$) of `F` to `D.hodgeStep`. -/
def IsTransverse {K : Type*} [CommRing K] (D : CrysPhiMod K) (F : BorelFlag4 K) : Prop :=
  ∀ r : Fin 5, F.step r ⊓ D.hodgeStep r = ⊥
/-- Graded $\varphi$-eigenvalue action $(\varphi - \lambda_i)(F_{i+1}) \subseteq F_i$ on `F`. -/
def HasGradedEigen {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K) (F : BorelFlag4 K)
    (lam : Fin 4 → K) : Prop :=
  ∀ i : Fin 4, ∀ v ∈ F.step i.succ, phi *ᵥ v - lam i • v ∈ F.step i.castSucc
/-- Ordinary $\varphi$-stable Hodge-transverse symplectic Borel flag on $D$. -/
def IsOrdinaryFlag {K : Type*} [Field K] (val : LocalVal K) (D : CrysPhiMod K) (F : BorelFlag4 K) :
    Prop := IsBorelFlag F ∧ IsFlagStable D.phi F ∧ IsTransverse D F ∧
    ∃ lam : Fin 4 → K, HasGradedEigen D.phi F lam ∧
      ∀ i : Fin 4, lam i ≠ 0 ∧ val.vFun (lam i) = (spinHodge D.wt i : ℚ)
/-- Borel-ordinary slope predicate $(s_0, s_1, s_2, s_3) = (0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3)$. -/
def IsBorelSlope (w : SiegelWeight) (s : SlopeQuad) : Prop :=
  s.s0 = 0 ∧ s.s1 = ((w.k2 - 2 : ℕ) : ℚ) ∧
    s.s2 = ((w.k1 - 1 : ℕ) : ℚ) ∧ s.s3 = ((w.k1 + w.k2 - 3 : ℕ) : ℚ)
private theorem isBorelSlope_iff_two {w : SiegelWeight} (hk2 : 2 ≤ w.k2) (hk12 : w.k2 ≤ w.k1)
    {s : SlopeQuad} (hsymp : IsSympSlope w s) :
    IsBorelSlope w s ↔ s.s0 = 0 ∧ s.s0 + s.s1 = ((w.k2 - 2 : ℕ) : ℚ) := by
  rcases hsymp with ⟨hs03, hs12⟩
  have hw12 : ((w.k2 - 2 : ℕ) : ℚ) + ((w.k1 - 1 : ℕ) : ℚ) = ((w.k1 + w.k2 - 3 : ℕ) : ℚ) :=
    by exact_mod_cast (by omega : (w.k2 - 2) + (w.k1 - 1) = w.k1 + w.k2 - 3)
  exact ⟨fun ⟨h0, h1, _, _⟩ ↦ ⟨h0, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith,
    by linarith, by linarith⟩⟩
/-- **Iwahori and Klingen Hecke valuation criterion** for `IsBorelSlope`. -/
theorem borelSlope_iff_iwahori_klingen_val {K : Type*} [Field K] {val : LocalVal K}
    (hv : IsNonarchVal val) {w : SiegelWeight} (hk2 : 2 ≤ w.k2) (hk12 : w.k2 ≤ w.k1)
    {beta : Fin 4 → K} {mu : K} (hbeta : ∀ i : Fin 4, beta i ≠ 0)
    (hp03 : beta 0 * beta 3 = mu) (hp12 : beta 1 * beta 2 = mu)
    (hvmu : val.vFun mu = ((w.k1 + w.k2 - 3 : ℕ) : ℚ)) :
    let s : SlopeQuad := ⟨val.vFun (beta 0), val.vFun (beta 1), val.vFun (beta 2),
      val.vFun (beta 3)⟩
    IsBorelSlope w s ↔
      val.vFun (beta 0) = 0 ∧ val.vFun (beta 0 * beta 1) = ((w.k2 - 2 : ℕ) : ℚ) := by
  intro s
  rw [isBorelSlope_iff_two hk2 hk12 (sympSlope_of_eigen_pairing hv hbeta hp03 hp12 hvmu).1,
    hv.2.1 (beta 0) (beta 1) (hbeta 0) (hbeta 1)]
private def shiftEnd {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K) (c : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  { toFun := fun x ↦ phi *ᵥ x - c • x
    map_add' := fun x y ↦ by
      rw [Matrix.mulVec_add, smul_add]
      abel
    map_smul' := fun a x ↦ (by rw [Matrix.mulVec_smul, smul_sub, smul_comm] :
      phi *ᵥ (a • x) - c • (a • x) = a • (phi *ᵥ x - c • x)) }
/-- Flag $F_r = \mathrm{span}_K\{b_j \mid j < r\}$ attached to four vectors $b$. -/
def flagOfVecs {K : Type*} [CommRing K] (b : Fin 4 → (Fin 4 → K)) : BorelFlag4 K :=
  ⟨fun r ↦ Submodule.span K (b '' (Finset.univ.filter (fun i : Fin 4 ↦ i.val < r.val) :
    Set (Fin 4)))⟩
private theorem ordinary_flagOfVecs {K : Type*} [Field K] {val : LocalVal K}
    (hv : IsNonarchVal val) {D : CrysPhiMod K} (hreg : IsRegularWt D.wt)
    (hsim : IsSympSim D.phi D.sim) (hvmu : val.vFun D.sim = ((D.wt.k1 + D.wt.k2 - 3 : ℕ) : ℚ))
    {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K} (hli : LinearIndependent K b)
    (heig : ∀ i : Fin 4, D.phi *ᵥ b i = beta i • b i) (hbeta : ∀ i : Fin 4, beta i ≠ 0)
    (hvbeta : ∀ i : Fin 4, val.vFun (beta i) = (spinHodge D.wt i : ℚ)) :
    IsBorelFlag (flagOfVecs b) ∧ IsFlagStable D.phi (flagOfVecs b) ∧
      HasGradedEigen D.phi (flagOfVecs b) beta := by
  have hopp := (hodge_duality_and_vertices (Nat.le_of_succ_le hreg.1) hreg.2).1
  have hp_lt3 : ∀ i j : Fin 4, i.val + j.val < 3 → sympPair (b i) (b j) = 0 := fun i j hij ↦ by
    have hj : j < Fin.rev i := (by decide : ∀ a c : Fin 4, a.1 + c.1 < 3 → c < Fin.rev a) i j hij
    have hlt : spinHodge D.wt i + spinHodge D.wt j < D.wt.k1 + D.wt.k2 - 3 :=
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (spinHodge_strictMono hreg hj) _) (hopp i)
    have hprod_ne : beta i * beta j ≠ D.sim := ne_of_vFun_ne (val := val) (by
      rw [hv.2.1 _ _ (hbeta i) (hbeta j), hvbeta i, hvbeta j, hvmu]
      exact_mod_cast hlt.ne)
    have heq := (sympSim_pfaffian_and_pair hsim (b i) (b j)).2.1
    rw [heig i, heig j] at heq
    simp only [sympPair, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at heq
    exact (mul_eq_zero.mp (by linear_combination heq :
      (beta i * beta j - D.sim) * (b i ⬝ᵥ (sympForm K *ᵥ b j)) = 0)).resolve_left
      (sub_ne_zero.mpr hprod_ne)
  let pref (r : Fin 5) := Finset.univ.filter (fun i : Fin 4 ↦ i.val < r.val)
  have hcard : ∀ r : Fin 5, (pref r).card = r.val :=
    forall_fin5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrk (r : Fin 5) : Module.finrank K ((flagOfVecs b).step r) = r.val :=
    (finrank_eigen_span hli (pref r)).trans (hcard r)
  have hasc : ∀ i : Fin 4, (flagOfVecs b).step i.castSucc ≤ (flagOfVecs b).step i.succ := fun i ↦
    Submodule.span_mono (Set.image_mono fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans (Nat.lt_succ_self _))
  have hspan_ortho (S T : Finset (Fin 4)) (hST : ∀ i ∈ S, ∀ j ∈ T, i.val + j.val < 3) :
      Submodule.span K (b '' (T : Set (Fin 4))) ≤
        sympOrtho (Submodule.span K (b '' (S : Set (Fin 4)))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    change Submodule.span K (b '' (S : Set (Fin 4))) ≤ LinearMap.ker (sympDual (b j))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact hp_lt3 i j (hST i hi j hj)
  have hF2_iso : IsIsotropic ((flagOfVecs b).step 2) := by
    change Submodule.span K _ ≤ sympOrtho (Submodule.span K _)
    rw [filter_lt_fin4.2.1]
    exact hspan_ortho {0, 1} {0, 1} (by decide)
  have hF1_ortho : sympOrtho ((flagOfVecs b).step 1) = (flagOfVecs b).step 3 := by
    have hle : (flagOfVecs b).step 3 ≤ sympOrtho ((flagOfVecs b).step 1) := by
      change Submodule.span K _ ≤ sympOrtho (Submodule.span K _)
      rw [filter_lt_fin4.1.2, filter_lt_fin4.2.2.1]
      exact hspan_ortho {0} {0, 1, 2} (by decide)
    have hdim := finrank_add_sympOrtho ((flagOfVecs b).step 1)
    rw [hrk 1] at hdim
    have hr3 := hrk 3
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hgrad : HasGradedEigen D.phi (flagOfVecs b) beta := fun i ↦ by
    change (flagOfVecs b).step i.succ ≤
      ((flagOfVecs b).step i.castSucc).comap (shiftEnd D.phi (beta i))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    change D.phi *ᵥ b j - beta i • b j ∈ (flagOfVecs b).step i.castSucc
    rw [heig j, ← sub_smul]
    by_cases hji : j = i
    · simp [hji]
    · have hlt : j < i := Fin.lt_def.mpr (Nat.lt_of_le_of_ne
        (Nat.le_of_lt_succ (Finset.mem_filter.mp hj).2) (Fin.val_ne_of_ne hji))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp [hlt], rfl⟩)
  exact ⟨⟨⟨Submodule.finrank_eq_zero.mp (hrk 0),
    Submodule.eq_top_of_finrank_eq (by simpa using hrk 4)⟩,
    hasc, hrk, (isLagrangian_iff_isotropic_finrank _).mpr ⟨hF2_iso, hrk 2⟩, hF1_ortho⟩,
    fun r ↦ (subNewtonNum_eigen_span hv D hli heig hbeta (pref r)).1, hgrad⟩
private def iterShift {K : Type*} [CommRing K] (phi : Matrix (Fin 4) (Fin 4) K)
    (lam : Fin 4 → K) : ℕ → (Fin 4 → K) →ₗ[K] (Fin 4 → K)
  | 0 => { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | n + 1 => (iterShift phi lam n).comp (shiftEnd phi (lam ⟨n % 4, Nat.mod_lt _ (by decide)⟩))
private theorem iterShift_sum_eigen {K : Type*} [CommRing K] {phi : Matrix (Fin 4) (Fin 4) K}
    (lam : Fin 4 → K) {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K}
    (heig : ∀ i : Fin 4, phi *ᵥ b i = beta i • b i) (f : Fin 4 → K) (n : ℕ) :
    iterShift phi lam n (∑ j : Fin 4, f j • b j) = ∑ j : Fin 4,
      (f j * ∏ m ∈ Finset.range n, (beta j - lam ⟨m % 4, Nat.mod_lt _ (by decide)⟩)) • b j := by
  have h1 (j : Fin 4) : iterShift phi lam n (b j) =
      (∏ m ∈ Finset.range n, (beta j - lam ⟨m % 4, Nat.mod_lt _ (by decide)⟩)) • b j := by
    induction n with
    | zero => simp [iterShift]
    | succ m ih =>
      change iterShift phi lam m (phi *ᵥ b j - lam _ • b j) = _
      rw [heig j, ← sub_smul, map_smul, ih, smul_smul, Finset.prod_range_succ, mul_comm]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, h1 j, smul_smul]
private theorem iterShift_flag_zero {K : Type*} [Field K] {phi : Matrix (Fin 4) (Fin 4) K}
    {G : BorelFlag4 K} (hG_bor : IsBorelFlag G) {lam : Fin 4 → K}
    (hG_grad : HasGradedEigen phi G lam) (k : ℕ) (hk : k ≤ 4) :
    ∀ x ∈ G.step ⟨k, Nat.lt_succ_of_le hk⟩, iterShift phi lam k x = 0 := by
  induction k with
  | zero => exact fun x hx ↦ (Submodule.mem_bot K).mp (hG_bor.1.1 ▸ hx)
  | succ k ih =>
    intro x hx
    have hk_lt : k < 4 := Nat.lt_of_succ_le hk
    change iterShift phi lam k (phi *ᵥ x - lam ⟨k % 4, _⟩ • x) = 0
    rw [show (⟨k % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨k, hk_lt⟩ from
      Fin.ext (Nat.mod_eq_of_lt hk_lt)]
    exact ih (Nat.le_of_succ_le hk) _ (hG_grad ⟨k, hk_lt⟩ x hx)
private theorem eigen_mem_of_sum {K : Type*} [Field K] {phi : Matrix (Fin 4) (Fin 4) K}
    {bBas : Module.Basis (Fin 4) K (Fin 4 → K)} {beta : Fin 4 → K}
    (heig : ∀ i : Fin 4, phi *ᵥ bBas i = beta i • bBas i) (hinj : Function.Injective beta)
    {W : Submodule K (Fin 4 → K)} (hW : IsPhiStable phi W) (T : Finset (Fin 4)) :
    ∀ (f : Fin 4 → K), ∑ j ∈ T, f j • bBas j ∈ W → ∀ j ∈ T, f j • bBas j ∈ W := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    intro f hmem
    rw [Finset.sum_insert ha] at hmem
    have hsh : shiftEnd phi (beta a) (f a • bBas a + ∑ j ∈ T, f j • bBas j) ∈ W :=
      Submodule.sub_mem W (hW _ hmem) (Submodule.smul_mem W (beta a) hmem)
    have hsh_eq : shiftEnd phi (beta a) (f a • bBas a + ∑ j ∈ T, f j • bBas j) =
        ∑ j ∈ T, ((beta j - beta a) * f j) • bBas j := by
      rw [map_add, map_smul, map_sum, show shiftEnd phi (beta a) (bBas a) = 0 by
        change phi *ᵥ bBas a - beta a • bBas a = 0
        rw [heig a, sub_self], smul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      change f j • (phi *ᵥ bBas j - beta a • bBas j) = _
      rw [heig j, ← sub_smul, smul_smul, mul_comm]
    rw [hsh_eq] at hsh
    have hT : ∀ j ∈ T, f j • bBas j ∈ W := fun j hj ↦ by
      have hne : beta j - beta a ≠ 0 := sub_ne_zero.mpr (hinj.ne fun hja ↦ ha (hja ▸ hj))
      have hsm := Submodule.smul_mem W (beta j - beta a)⁻¹ (ih _ hsh j hj)
      rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hsm
    have hfa : f a • bBas a ∈ W :=
      by simpa using Submodule.sub_mem W hmem (Submodule.sum_mem W fun j hj ↦ hT j hj)
    exact fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hfa) (hT j)
/-- For a weakly admissible `CrysPhiMod K` with a $K$-eigenbasis `b` of `D.phi` (nonzero
eigenvalues `beta`) and `val.vFun D.sim = k₁ + k₂ - 3`, characterizes the Borel-ordinary slope
condition `IsBorelSlope D.wt s` in terms of an ordinary symplectic Borel flag on `D`. -/
theorem urban_mok_borel_ordinary_iff {K : Type*} [Field K] {val : LocalVal K}
    (hv : IsNonarchVal val) {D : CrysPhiMod K} (hcrys : IsCrysMod D)
    (hwadm : IsWeaklyAdmissible val D) (hvmu : val.vFun D.sim = ((D.wt.k1 + D.wt.k2 - 3 : ℕ) : ℚ))
    {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K} (hli : LinearIndependent K b)
    (heig : ∀ i : Fin 4, D.phi *ᵥ b i = beta i • b i) (hbeta : ∀ i : Fin 4, beta i ≠ 0) :
    let s : SlopeQuad := ⟨val.vFun (beta 0), val.vFun (beta 1), val.vFun (beta 2),
      val.vFun (beta 3)⟩
    IsOrderedSlope s → (IsBorelSlope D.wt s ↔ ∃! F : BorelFlag4 K, IsOrdinaryFlag val D F) := by
  intro s hord
  let bBas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbBas : ∀ i : Fin 4, bBas i = b i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp))
  have heig_bas : ∀ i : Fin 4, D.phi *ᵥ bBas i = beta i • bBas i := fun i ↦ by rw [hbBas, heig i]
  have hsm := spinHodge_strictMono hcrys.1
  refine ⟨fun hbor ↦ ?_, fun ⟨F, ⟨hF_bor, hF_stab, _, lam, hF_grad, hlam⟩, _⟩ ↦ ?_⟩
  · have hvbeta : ∀ i : Fin 4, val.vFun (beta i) = (spinHodge D.wt i : ℚ) :=
      forall_fin4 hbor.1 hbor.2.1 hbor.2.2.1 hbor.2.2.2
    obtain ⟨hF_bor, hF_stab, hF_grad⟩ :=
      ordinary_flagOfVecs hv hcrys.1 hcrys.2.1.1 hvmu hli heig hbeta hvbeta
    have htrans : IsTransverse D (flagOfVecs b) := fun r ↦ by
      obtain ⟨hWr, hNr⟩ := subNewtonNum_eigen_span hv D hli heig hbeta
        (Finset.univ.filter (fun i : Fin 4 ↦ i.val < r.val))
      have hNr_eq : subNewtonNum val D ((flagOfVecs b).step r) hWr = hodgePoly D.wt r := by
        dsimp only [flagOfVecs]
        rw [hNr, hodgePoly]
        exact Finset.sum_congr rfl fun i _ ↦ hvbeta i
      exact (subHodgeNum_schubert_iff hcrys r (hF_bor.2.2.1 r)).2.mp
        (le_antisymm ((hwadm.1 _ hWr).trans_eq hNr_eq)
          (subHodgeNum_schubert_iff hcrys r (hF_bor.2.2.1 r)).1)
    refine ⟨flagOfVecs b, ⟨hF_bor, hF_stab, htrans, beta, hF_grad, fun i ↦ ⟨hbeta i, hvbeta i⟩⟩,
      fun G ⟨hG_bor, _, _, muG, hG_grad, hgl⟩ ↦ congrArg BorelFlag4.mk (funext fun r ↦ ?_)⟩
    refine Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_)
      ((hG_bor.2.2.1 r).trans (hF_bor.2.2.1 r).symm)
    have hann := iterShift_flag_zero hG_bor hG_grad r.val (Nat.le_of_lt_succ r.isLt) x hx
    have hlin0 : ∑ j : Fin 4, (bBas.repr x j * ∏ m ∈ Finset.range r.val,
        (beta j - muG ⟨m % 4, Nat.mod_lt _ (by decide)⟩)) • bBas j = 0 := by
      rw [← iterShift_sum_eigen muG heig_bas (bBas.repr x) r.val, bBas.sum_repr x, hann]
    rw [← bBas.sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j.val < r.val
    · rw [hbBas j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp [hj], rfl⟩)
    · have hc := Fintype.linearIndependent_iff.mp bBas.linearIndependent _ hlin0 j
      have hp_ne : (∏ m ∈ Finset.range r.val,
          (beta j - muG ⟨m % 4, Nat.mod_lt _ (by decide)⟩)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
          have hm_lt : m < 4 := (Finset.mem_range.mp hm).trans_le (Nat.le_of_lt_succ r.isLt)
          apply sub_ne_zero.mpr (ne_of_vFun_ne (val := val) ?_)
          rw [hvbeta j, show (⟨m % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨m, hm_lt⟩ from
            Fin.ext (Nat.mod_eq_of_lt hm_lt), (hgl ⟨m, hm_lt⟩).2]
          exact Nat.cast_injective.ne
            (hsm (Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) (not_lt.mp hj))).ne'
      rw [(mul_eq_zero.mp hc).resolve_right hp_ne, zero_smul]
      exact Submodule.zero_mem _
  · have hval_mem : ∀ i : Fin 4, ∃ j : Fin 4, val.vFun (beta j) = (spinHodge D.wt i : ℚ) := by
      intro i
      have hnot_le : ¬ F.step i.succ ≤ F.step i.castSucc := fun hle ↦ by
        have hm := Submodule.finrank_mono hle
        rw [hF_bor.2.2.1 i.succ, hF_bor.2.2.1 i.castSucc] at hm
        exact Nat.not_succ_le_self i.val hm
      obtain ⟨vi, hvi_mem, hvi_not⟩ := Set.not_subset.mp hnot_le
      by_contra hnone
      have hker_zero : ∀ x : Fin 4 → K, shiftEnd D.phi (lam i) x = 0 → x = 0 := fun x hx ↦ by
        have hsum : ∑ j : Fin 4, (bBas.repr x j * (beta j - lam i)) • bBas j = 0 := by
          have hsh : shiftEnd D.phi (lam i) (∑ j : Fin 4, bBas.repr x j • bBas j) = 0 := by
            rwa [bBas.sum_repr x]
          rw [← hsh, eq_comm, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
          change bBas.repr x j • (D.phi *ᵥ bBas j - lam i • bBas j) = _
          rw [heig_bas j, ← sub_smul, smul_smul]
        rw [← bBas.sum_repr x]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [(mul_eq_zero.mp (Fintype.linearIndependent_iff.mp bBas.linearIndependent _
            hsum j)).resolve_right (sub_ne_zero.mpr fun hj ↦ hnone ⟨j, hj ▸ (hlam i).2⟩)]
      let L := (shiftEnd D.phi (lam i)).restrict fun x hx ↦
        Submodule.sub_mem _ (hF_stab i.castSucc x hx) (Submodule.smul_mem _ _ hx)
      have hinj_L : Function.Injective L := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun u hu ↦
        Subtype.ext (hker_zero u.1 (congrArg Subtype.val hu))
      obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj_L) ⟨_, hF_grad i vi hvi_mem⟩
      have hsub0 : shiftEnd D.phi (lam i) (vi - w.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact (congrArg Subtype.val hw).symm
      exact hvi_not ((sub_eq_zero.mp (hker_zero _ hsub0)) ▸ w.2)
    let f : Fin 4 → Fin 4 := fun i ↦ (hval_mem i).choose
    have hf : ∀ i : Fin 4, slopeAt s (f i) = (spinHodge D.wt i : ℚ) := fun i ↦
      (forall_fin4 (P := fun j ↦ slopeAt s j = val.vFun (beta j)) rfl rfl rfl rfl (f i)).trans
        (hval_mem i).choose_spec
    have hs_mono : Monotone (slopeAt s) := Fin.monotone_iff_le_succ.mpr fun ⟨k, hk⟩ ↦
      match k, hk with | 0, _ => hord.1 | 1, _ => hord.2.1 | 2, _ => hord.2.2
    have hf_mono : StrictMono f := fun i₁ i₂ hi ↦ by
      by_contra hge
      have hle := hs_mono (not_lt.mp hge)
      rw [hf i₁, hf i₂] at hle
      linarith [Nat.cast_lt (α := ℚ).mpr (hsm hi)]
    have ⟨h01, h12, h23, h34⟩ :
        (f 0).val < (f 1).val ∧ (f 1).val < (f 2).val ∧ (f 2).val < (f 3).val ∧ (f 3).val < 4 :=
      ⟨hf_mono (by decide), hf_mono (by decide), hf_mono (by decide), (f 3).isLt⟩
    have hf_id : ∀ i : Fin 4, f i = i := forall_fin4 (Fin.ext (by omega)) (Fin.ext (by omega))
      (Fin.ext (by omega)) (Fin.ext (by omega))
    have hat (i : Fin 4) := (congrArg (slopeAt s) (hf_id i)).symm.trans (hf i)
    exact ⟨hat 0, hat 1, hat 2, hat 3⟩
/-- A `CrysPhiMod K` admitting a $K$-eigenbasis `b` of `D.phi` with ordinary slopes
`val.vFun (beta i) = spinHodge D.wt i` and Hodge-transverse flag `flagOfVecs b` is weakly
admissible. -/
theorem isWeaklyAdmissible_of_transverse_ordinary {K : Type*} [Field K] {val : LocalVal K}
    (hv : IsNonarchVal val) {D : CrysPhiMod K} (hcrys : IsCrysMod D)
    {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K} (hli : LinearIndependent K b)
    (heig : ∀ i : Fin 4, D.phi *ᵥ b i = beta i • b i) (hbeta : ∀ i : Fin 4, beta i ≠ 0)
    (hvbeta : ∀ i : Fin 4, val.vFun (beta i) = (spinHodge D.wt i : ℚ))
    (htrans : IsTransverse D (flagOfVecs b)) : IsWeaklyAdmissible val D := by
  refine ⟨fun W hW ↦ ?_, ?_⟩
  · classical
    let bBas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hbBas : ∀ i : Fin 4, bBas i = b i :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp))
    have heig_bas : ∀ i : Fin 4, D.phi *ᵥ bBas i = beta i • bBas i := fun i ↦ by rw [hbBas, heig i]
    have hinj_beta : Function.Injective beta := fun i j hij ↦
      (spinHodge_strictMono hcrys.1).injective <| Nat.cast_injective (R := ℚ) <| by
        rw [← hvbeta i, ← hvbeta j, hij]
    let S : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 ↦ b i ∈ W)
    have hW_eq : W = Submodule.span K (b '' (S : Set (Fin 4))) := by
      refine le_antisymm (fun v hv_mem ↦ ?_) (Submodule.span_le.mpr ?_)
      · have hall := eigen_mem_of_sum heig_bas hinj_beta hW Finset.univ (bBas.repr v)
          (by rwa [bBas.sum_repr v])
        rw [← bBas.sum_repr v]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        by_cases hci : bBas.repr v i = 0
        · simp [hci]
        · have hsm := Submodule.smul_mem W (bBas.repr v i)⁻¹ (hall i (Finset.mem_univ i))
          rw [smul_smul, inv_mul_cancel₀ hci, one_smul, hbBas i] at hsm
          rw [hbBas i]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp [S, hsm], rfl⟩)
      · rintro _ ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
    let cnt (k : ℕ) : ℕ := (S.filter (fun i : Fin 4 ↦ k ≤ i.val)).card
    have hd_bound : ∀ r : Fin 4,
        Module.finrank K ↥(W ⊓ D.hodgeStep r.castSucc) ≤ cnt r.val := fun r ↦ by
      let Slt := S.filter (fun i : Fin 4 ↦ i.val < r.val)
      let Wlt := Submodule.span K (b '' (Slt : Set (Fin 4)))
      have hcard_split : S.card = Slt.card + cnt r.val :=
        (by decide : ∀ (T : Finset (Fin 4)) (k : Fin 4),
          T.card = (T.filter (fun i ↦ i.val < k.val)).card +
            (T.filter (fun i ↦ k.val ≤ i.val)).card) S r
      have hWlt_le_W : Wlt ≤ W := hW_eq.symm ▸
        Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      have hWlt_le_Fr : Wlt ≤ (flagOfVecs b).step r.castSucc :=
        Submodule.span_mono (Set.image_mono fun i hi ↦ by
          simp only [Slt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2)
      have hinf_bot : (W ⊓ D.hodgeStep r.castSucc) ⊓ Wlt = ⊥ := eq_bot_iff.mpr <|
        (inf_le_inf inf_le_right hWlt_le_Fr).trans ((inf_comm _ _).le.trans (htrans r.castSucc).le)
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ D.hodgeStep r.castSucc) Wlt
      have hub : Module.finrank K ↥((W ⊓ D.hodgeStep r.castSucc) ⊔ Wlt) ≤ S.card :=
        (Submodule.finrank_mono (sup_le (inf_le_left (b := D.hodgeStep r.castSucc))
          hWlt_le_W)).trans_eq (by rw [hW_eq, finrank_eigen_span hli S])
      rw [hinf_bot, finrank_bot, add_zero, finrank_eigen_span hli Slt] at hgr
      omega
    obtain ⟨hWS, hN⟩ := subNewtonNum_eigen_span hv D hli heig hbeta S
    have hN_eq : subNewtonNum val D W hW = ∑ i ∈ S, (spinHodge D.wt i : ℚ) :=
      ((subNewtonNum_congr val D hW_eq hW hWS).trans hN).trans
        (Finset.sum_congr rfl fun i _ ↦ hvbeta i)
    rw [hN_eq, subHodgeNum_eq_abel_gaps hcrys.2.2.1.2 W]
    rcases spinHodge_gaps_pos hcrys.1 with ⟨hg1, hg2, hg3⟩
    have hd1 : Module.finrank K ↥(W ⊓ D.hodgeStep 1) ≤ cnt 1 := hd_bound 1
    have hd2 : Module.finrank K ↥(W ⊓ D.hodgeStep 2) ≤ cnt 2 := hd_bound 2
    have hd3 : Module.finrank K ↥(W ⊓ D.hodgeStep 3) ≤ cnt 3 := hd_bound 3
    have hw_ub := (weighted_gap_lb hg1 hg2 hg3 (Nat.cast_le.mpr hd1)
      (Nat.cast_le.mpr hd2) (Nat.cast_le.mpr hd3)).1
    have hsum_id : ((spinHodge D.wt 1 : ℚ) - (spinHodge D.wt 0 : ℚ)) * (cnt 1 : ℚ) +
          ((spinHodge D.wt 2 : ℚ) - (spinHodge D.wt 1 : ℚ)) * (cnt 2 : ℚ) +
          ((spinHodge D.wt 3 : ℚ) - (spinHodge D.wt 2 : ℚ)) * (cnt 3 : ℚ) =
        ∑ i ∈ S, (spinHodge D.wt i : ℚ) := by
      dsimp only [cnt]
      rw [spinHodge_zero, Nat.cast_zero, sub_zero]
      simp only [← Finset.sum_boole (R := ℚ), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ match i with
        | ⟨0, _⟩ => by simp [spinHodge_zero] | ⟨1, _⟩ => by simp
        | ⟨2, _⟩ => by norm_num | ⟨3, _⟩ => by norm_num
    linarith
  · rw [(subHodgeNum_schubert_iff hcrys 4 finrank_top_fin4).2.mpr (by simp [hcrys.2.2.1.2]),
      subNewtonNum_top_eq hv D hli heig hbeta, hodgePoly, filter_lt_fin4.2.2.2]
    exact (Finset.sum_congr rfl fun i _ ↦ hvbeta i).symm
/-! ### 6. Klingen-Ordinary ($1 + 2 + 1$) and Siegel-Ordinary ($2 + 2$) Parabolic Comparisons -/
/-- Klingen parabolic $1 + 2 + 1$ flag predicate on an isotropic line $L$ and hyperplane $H$. -/
def IsKlingenPair {K : Type*} [Field K] (L H : Submodule K (Fin 4 → K)) : Prop :=
  Module.finrank K L = 1 ∧ H = sympOrtho L ∧ L ≤ H ∧ Module.finrank K H = 3
/-- Siegel $2 + 2$ Lagrangian splitting predicate $K^4 = W_1 \oplus W_2$. -/
def IsSiegelSplit {K : Type*} [CommRing K] (W₁ W₂ : Submodule K (Fin 4 → K)) : Prop :=
  IsLagrangian W₁ ∧ IsLagrangian W₂ ∧ W₁ ⊓ W₂ = ⊥ ∧ W₁ ⊔ W₂ = ⊤
/-- Klingen-ordinary slope condition $s_0 = 0$ ($\mathrm{U}_\ell$-ordinarity). -/
def IsKlingenSlope (s : SlopeQuad) : Prop := s.s0 = 0
/-- Siegel-ordinary slope condition $s_0 + s_1 = k_2 - 2$. -/
def IsSiegelSlope (w : SiegelWeight) (s : SlopeQuad) : Prop := s.s0 + s.s1 = ((w.k2 - 2 : ℕ) : ℚ)
/-- **Parabolic slope lattice**: Borel equals Klingen $\cap$ Siegel, strict cases exclude Borel. -/
theorem parabolic_slope_hierarchy {w : SiegelWeight} (hk2 : 2 ≤ w.k2) (hk12 : w.k2 ≤ w.k1)
    {s : SlopeQuad} (hsymp : IsSympSlope w s) :
    (IsBorelSlope w s ↔ IsKlingenSlope s ∧ IsSiegelSlope w s) ∧
      (s.s0 = 0 ∧ ((w.k2 - 2 : ℕ) : ℚ) < s.s1 → ¬ IsBorelSlope w s) ∧
      (0 < s.s0 ∧ s.s0 + s.s1 = ((w.k2 - 2 : ℕ) : ℚ) → ¬ IsBorelSlope w s) :=
  ⟨isBorelSlope_iff_two hk2 hk12 hsymp,
    fun ⟨_, hgt⟩ ⟨_, hs1, _, _⟩ ↦ by linarith, fun ⟨hpos, _⟩ ⟨hs0, _, _, _⟩ ↦ by linarith⟩
/-- **Klingen-ordinary $1 + 2 + 1$ theorem**: unit $b_0$ spans a transverse Klingen pair. -/
theorem klingen_ordinary_flag_transverse {K : Type*} [Field K] {val : LocalVal K}
    (hv : IsNonarchVal val) {D : CrysPhiMod K} (hcrys : IsCrysMod D)
    (hwadm : IsWeaklyAdmissible val D) (hmu_ne : D.sim ≠ 0)
    {b : Fin 4 → (Fin 4 → K)} {beta : Fin 4 → K} (hli : LinearIndependent K b)
    (heig : ∀ i : Fin 4, D.phi *ᵥ b i = beta i • b i) (hbeta : ∀ i : Fin 4, beta i ≠ 0)
    (hval0 : val.vFun (beta 0) = 0) :
    let L := Submodule.span K (b '' (({0} : Finset (Fin 4)) : Set (Fin 4)))
    IsKlingenPair L (sympOrtho L) ∧ (IsPhiStable D.phi L ∧ IsPhiStable D.phi (sympOrtho L)) ∧
      L ⊓ D.hodgeStep 1 = ⊥ := by
  intro L
  have hrk1 : Module.finrank K L = 1 := finrank_eigen_span hli {0}
  have hiso : L ≤ sympOrtho L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    change L ≤ LinearMap.ker (sympDual (b j))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    change sympPair (b i) (b j) = 0
    rw [Finset.mem_coe.mp hi |> Finset.mem_singleton.mp,
      Finset.mem_coe.mp hj |> Finset.mem_singleton.mp, sympPair_self]
  have hdim := finrank_add_sympOrtho L
  rw [hrk1] at hdim
  obtain ⟨hstab_L, hNL⟩ := subNewtonNum_eigen_span hv D hli heig hbeta {0}
  have hp1 := (hodge_duality_and_vertices (Nat.le_of_succ_le hcrys.1.1) hcrys.1.2).2.2.1.2.1
  have heqH : subHodgeNum D L = hodgePoly D.wt 1 :=
    le_antisymm ((hwadm.1 L hstab_L).trans_eq (by rw [hNL, Finset.sum_singleton, hval0, hp1]))
      (subHodgeNum_schubert_iff hcrys 1 hrk1).1
  exact ⟨⟨hrk1, rfl, hiso, Nat.add_left_cancel hdim⟩,
    ⟨hstab_L, sympOrtho_phiStable hcrys.2.1.1 hmu_ne hstab_L⟩,
    (subHodgeNum_schubert_iff hcrys 1 hrk1).2.mp heqH⟩
/-- **Siegel-ordinary $2 + 2$ Lagrangian theorem**: rank-$2$ isotropic $W_2$ splits $K^4$. -/
theorem siegel_ordinary_lagrangian_transverse {K : Type*} [Field K] {val : LocalVal K}
    {D : CrysPhiMod K} (hcrys : IsCrysMod D) (hwadm : IsWeaklyAdmissible val D)
    {W2 : Submodule K (Fin 4 → K)} (hW2_stab : IsPhiStable D.phi W2)
    (hW2_iso : IsIsotropic W2) (hW2_rk : Module.finrank K W2 = 2)
    (hNW2 : subNewtonNum val D W2 hW2_stab = ((D.wt.k2 - 2 : ℕ) : ℚ)) :
    IsSiegelSplit W2 (D.hodgeStep 2) := by
  have hp2 := (hodge_duality_and_vertices (Nat.le_of_succ_le hcrys.1.1) hcrys.1.2).2.2.1.2.2
  have hbot : W2 ⊓ D.hodgeStep 2 = ⊥ := (subHodgeNum_schubert_iff hcrys 2 hW2_rk).2.mp
    (le_antisymm ((hwadm.1 W2 hW2_stab).trans_eq (hNW2.trans hp2.symm))
      (subHodgeNum_schubert_iff hcrys 2 hW2_rk).1)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq W2 (D.hodgeStep 2)
  have hrV2 : Module.finrank K (D.hodgeStep 2) = 2 :=
    Nat.add_right_cancel (hcrys.2.2.2.2.1 2 : Module.finrank K (D.hodgeStep 2) + 2 = 2 + 2)
  rw [hbot, finrank_bot, add_zero, hW2_rk, hrV2] at hgr
  exact ⟨(isLagrangian_iff_isotropic_finrank W2).mpr ⟨hW2_iso, hW2_rk⟩, hcrys.2.2.2.2.2.1, hbot,
    Submodule.eq_top_of_finrank_eq (by simpa using hgr)⟩
/-! ### 7. Concrete Ground Realizations over $\mathbb{Q}$ and Sharpness Counterexamples -/
/-- Ground producer 1 for `SiegelWeight`: parallel weight $(3, 3)$. -/
def wtThree : SiegelWeight := ⟨3, 3⟩
/-- Ground producer 2 for `SiegelWeight`: regular non-parallel weight $(5, 4)$. -/
def wtFiveFour : SiegelWeight := ⟨5, 4⟩
/-- Ground producer 1 for `LocalVal ℚ`: $5$-adic valuation on $\mathbb{Q}$. -/
noncomputable def valFive : LocalVal ℚ := ratPadicVal 5
/-- Ground producer 2 for `LocalVal ℚ`: $7$-adic valuation on $\mathbb{Q}$. -/
noncomputable def valSeven : LocalVal ℚ := ratPadicVal 7
/-- Ground producer 1 for `SlopeQuad`: Borel-ordinary slope $(0, 1, 2, 3)$ of weight $(3, 3)$. -/
def ordSlope33 : SlopeQuad := ⟨0, 1, 2, 3⟩
/-- Ground producer 2 for `SlopeQuad`: Borel-ordinary slope $(0, 2, 4, 6)$ of weight $(5, 4)$. -/
def ordSlope54 : SlopeQuad := ⟨0, 2, 4, 6⟩
/-- Ground producer 1 for `SpinHecke ℚ`: Satake tuple $(1, 5, 25, 125)$ at $\ell = 5$. -/
def heckeFive33 : SpinHecke ℚ := ⟨5, wtThree, 156, 3780, 1⟩
/-- Ground producer 2 for `SpinHecke ℚ`: Satake tuple $(1, 49, 2401, 117649)$ at $\ell = 7$. -/
def heckeSeven54 : SpinHecke ℚ := ⟨7, wtFiveFour, 120100, 288242500, 1⟩
/-- Canonical opposite symplectic Hodge chain over $\mathbb{Q}$. -/
def stdHodgeChain : Fin 5 → Submodule ℚ (Fin 4 → ℚ) :=
  ![⊤, coordSub ℚ {1, 2, 3}, coordSub ℚ {2, 3}, coordSub ℚ {2}, ⊥]
/-- Ground producer 1 for `BorelFlag4 ℚ`: standard symplectic Borel flag over $\mathbb{Q}$. -/
def stdBorelFlag : BorelFlag4 ℚ :=
  ⟨![⊥, coordSub ℚ {0}, coordSub ℚ {0, 1}, coordSub ℚ {0, 1, 3}, ⊤]⟩
/-- Ground producer 2 for `BorelFlag4 ℚ`: opposite symplectic Borel flag over $\mathbb{Q}$. -/
def oppBorelFlag : BorelFlag4 ℚ :=
  ⟨![⊥, coordSub ℚ {2}, coordSub ℚ {2, 3}, coordSub ℚ {1, 2, 3}, ⊤]⟩
/-- Ground producer 1 for `CrysPhiMod ℚ`: parallel weight $(3, 3)$ module at $\ell = 5$. -/
def crysModFive : CrysPhiMod ℚ := ⟨wtThree, diagSim4 1 5 125 25, 125, stdHodgeChain⟩
/-- Ground producer 2 for `CrysPhiMod ℚ`: regular weight $(5, 4)$ module at $\ell = 7$. -/
def crysModSeven : CrysPhiMod ℚ := ⟨wtFiveFour, diagSim4 1 49 117649 2401, 117649, stdHodgeChain⟩
private theorem isLagrangian_coordSub_of_eq {s : Finset (Fin 4)}
    (hs : Finset.univ \ s.image ![2, 3, 0, 1] = s) : IsLagrangian (coordSub ℚ s) :=
  (sympOrtho_coordSub s).trans (congrArg (coordSub ℚ) hs)
private theorem isBorelFlag_coord {s1 s2 s3 : Finset (Fin 4)}
    (h : s1 ⊆ s2 ∧ s2 ⊆ s3 ∧ s1.card = 1 ∧ s2.card = 2 ∧ s3.card = 3 ∧
      Finset.univ \ s2.image ![2, 3, 0, 1] = s2 ∧ Finset.univ \ s1.image ![2, 3, 0, 1] = s3) :
    IsBorelFlag (K := ℚ) ⟨![⊥, coordSub ℚ s1, coordSub ℚ s2, coordSub ℚ s3, ⊤]⟩ := by
  have rk (r : Fin 5) {W} (h1 : (![⊥, coordSub ℚ s1, coordSub ℚ s2, coordSub ℚ s3, ⊤] r) = W)
      (h2 : Module.finrank ℚ W = r.val) := (finrank_sub_congr h1).trans h2
  exact ⟨⟨rfl, rfl⟩, forall_fin4 bot_le (fun _ hv i hi ↦ hv i fun m ↦ hi (h.1 m))
      (fun _ hv i hi ↦ hv i fun m ↦ hi (h.2.1 m)) le_top,
    forall_fin5 (rk 0 rfl (finrank_bot ℚ _)) (rk 1 rfl ((finrank_coordSub s1).trans h.2.2.1))
      (rk 2 rfl ((finrank_coordSub s2).trans h.2.2.2.1)) (rk 3 rfl ((finrank_coordSub s3).trans
        h.2.2.2.2.1)) (rk 4 rfl finrank_top_fin4), isLagrangian_coordSub_of_eq h.2.2.2.2.2.1,
    (sympOrtho_coordSub s1).trans (congrArg (coordSub ℚ) h.2.2.2.2.2.2)⟩
private theorem isHodgeChain_stdHodgeChain : IsHodgeChain stdHodgeChain := by
  have hb : IsBorelFlag oppBorelFlag := isBorelFlag_coord (by decide)
  have hr (r : Fin 5) {W} (h1 : stdHodgeChain r = W) (h2 : Module.finrank ℚ W + r.val = 4) :
      Module.finrank ℚ (stdHodgeChain r) + r.val = 4 := by rw [finrank_sub_congr h1, h2]
  have hc (r : Fin 5) (s : Finset (Fin 4)) (hs : s.card + r.val = 4) (h1 : stdHodgeChain r =
      coordSub ℚ s) := hr r h1 ((congrArg (· + r.val) (finrank_coordSub s)).trans hs)
  exact ⟨⟨rfl, rfl⟩, forall_fin4 le_top (hb.2.1 2) (hb.2.1 1) bot_le,
    forall_fin5 (hr 0 rfl finrank_top_fin4) (hc 1 {1, 2, 3} (by decide) rfl)
      (hc 2 {2, 3} (by decide) rfl) (hc 3 {2} (by decide) rfl)
      (hr 4 rfl ((congrArg (· + 4) (finrank_bot ℚ _)).trans (by decide))),
    hb.2.2.2.1, hb.2.2.2.2⟩
private theorem isCrysMod_diagSim4 (w : SiegelWeight) (hw : IsRegularWt w)
    (d0 d1 d2 d3 mu : ℚ) (hmu : mu ≠ 0) (h02 : d0 * d2 = mu) (h13 : d1 * d3 = mu) :
    IsCrysMod ⟨w, diagSim4 d0 d1 d2 d3, mu, stdHodgeChain⟩ :=
  have hs := isSympSim_diagSim4 h02 h13
  ⟨hw, ⟨hs, (sympSim_pfaffian_and_pair hs 0 0).2.2.2.mpr (IsUnit.mk0 mu hmu)⟩,
    isHodgeChain_stdHodgeChain⟩
private def stdSympBasis : Fin 4 → (Fin 4 → ℚ) := fun j ↦ Pi.single (![0, 1, 3, 2] j) 1
private theorem stdSympBasis_props (d0 d1 d2 d3 : ℚ) :
    LinearIndependent ℚ stdSympBasis ∧
      (∀ i : Fin 4, diagSim4 d0 d1 d2 d3 *ᵥ stdSympBasis i =
        (![d0, d1, d3, d2] : Fin 4 → ℚ) i • stdSympBasis i) ∧
      flagOfVecs stdSympBasis = stdBorelFlag := by
  have hbeq : stdSympBasis = (Pi.basisFun ℚ (Fin 4)) ∘ ![0, 1, 3, 2] :=
    funext fun _ ↦ (Pi.basisFun_apply ℚ (Fin 4) _).symm
  have hli := hbeq ▸ (Pi.basisFun ℚ (Fin 4)).linearIndependent.comp ![0, 1, 3, 2] (by decide)
  have heig : ∀ i : Fin 4, diagSim4 d0 d1 d2 d3 *ᵥ stdSympBasis i =
      (![d0, d1, d3, d2] : Fin 4 → ℚ) i • stdSympBasis i := by
    refine forall_fin4 (funext (forall_fin4 ?_ ?_ ?_ ?_)) (funext (forall_fin4 ?_ ?_ ?_ ?_))
      (funext (forall_fin4 ?_ ?_ ?_ ?_)) (funext (forall_fin4 ?_ ?_ ?_ ?_))
    all_goals simp [diagSim4, stdSympBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hb : IsBorelFlag stdBorelFlag := isBorelFlag_coord (by decide)
  have hsub (r : Fin 5) (s : Finset (Fin 4))
      (hs : ∀ j : Fin 4, j.val < r.val → (![0, 1, 3, 2] : Fin 4 → Fin 4) j ∈ s) :
      (flagOfVecs stdSympBasis).step r ≤ coordSub ℚ s := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩ i hi
    exact Pi.single_eq_of_ne (M := fun _ ↦ ℚ)
      (fun he : i = (![0, 1, 3, 2] : Fin 4 → Fin 4) j ↦
        hi (he.symm ▸ hs j (Finset.mem_filter.mp hj).2)) 1
  have hcard : ∀ r : Fin 5, (Finset.univ.filter (fun i : Fin 4 ↦ i.val < r.val)).card = r.val :=
    forall_fin5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrk (r : Fin 5) := ((finrank_eigen_span hli _).trans (hcard r)).trans (hb.2.2.1 r).symm
  exact ⟨hli, heig, congrArg BorelFlag4.mk (funext (forall_fin5
    (Submodule.finrank_eq_zero.mp ((finrank_eigen_span hli _).trans (hcard 0)))
    (eq_of_le_of_finrank_eq (hsub 1 {0} (by decide)) (hrk 1)) (eq_of_le_of_finrank_eq
      (hsub 2 {0, 1} (by decide)) (hrk 2)) (eq_of_le_of_finrank_eq (hsub 3 {0, 1, 3} (by decide))
      (hrk 3)) (eq_of_le_of_finrank_eq le_top (hrk 4))))⟩
/-- Verification of ground `SiegelWeight`, `LocalVal ℚ`, and `SlopeQuad` realizations. -/
theorem ground_weights_vals_slopes :
    (wtThree = parallelWt 3 ∧ wtThree.k1 = 3 ∧ wtThree.k2 = 3 ∧ IsCoherentWt wtThree ∧
        IsRegularWt wtThree ∧ hodgeSum wtThree = 6 ∧ IsRegularWt wtFiveFour ∧
        hodgeSum wtFiveFour = 12) ∧
      (IsNonarchVal valFive ∧ valFive.vFun 125 = 3 ∧
        IsNonarchVal valSeven ∧ valSeven.vFun 117649 = 6) ∧
      (ordSlope33.s0 = 0 ∧ ordSlope33.s1 = 1 ∧ ordSlope33.s2 = 2 ∧ ordSlope33.s3 = 3 ∧
        slopeAt ordSlope33 2 = 2 ∧ IsOrderedSlope ordSlope33 ∧ IsSympSlope wtThree ordSlope33) ∧
      (IsBorelSlope wtThree ordSlope33 ∧ IsBorelSlope wtFiveFour ordSlope54 ∧
        IsKlingenSlope ordSlope33 ∧ IsSiegelSlope wtThree ordSlope33 ∧
        IsAboveHodge wtFiveFour ordSlope54) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨⟨rfl, rfl, rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      (hodge_duality_and_vertices (by decide) (by decide)).2.1.2.2, ⟨by decide, by decide⟩,
      (hodge_duality_and_vertices (by decide) (by decide)).2.1.2.2⟩,
    ⟨isNonarchVal_ratPadicVal 5, ratPadicVal_eq_of_pow 5 3 125 (by norm_num),
      isNonarchVal_ratPadicVal 7, ratPadicVal_eq_of_pow 7 6 117649 (by norm_num)⟩,
    by norm_num [ordSlope33, slopeAt, wtThree, IsOrderedSlope, IsSympSlope],
    by norm_num [wtThree, wtFiveFour, ordSlope33, ordSlope54, IsBorelSlope, IsKlingenSlope,
      IsSiegelSlope, IsAboveHodge]⟩
/-- Verification of `SpinHecke ℚ`, `BorelFlag4 ℚ`, Klingen, and Siegel ground realizations. -/
theorem ground_hecke_flags_splits :
    (heckeFive33.primeNat = 5 ∧ heckeFive33.wt = wtThree ∧ heckeFive33.a1 = 156 ∧
        heckeFive33.a2 = 3780 ∧ heckeFive33.centralVal = 1 ∧ heckeSim heckeSeven54 = 117649) ∧
      (eigenPoly ![1, 5, 25, 125] = heckePoly heckeFive33 ∧
        eigenPoly ![1, 49, 2401, 117649] = heckePoly heckeSeven54) ∧
      (stdBorelFlag.step 1 = coordSub ℚ {0} ∧
        flagOfVecs (fun j ↦ Pi.single (![0, 1, 3, 2] j) 1) = stdBorelFlag ∧
        IsHodgeChain stdHodgeChain ∧ IsBorelFlag stdBorelFlag ∧ IsBorelFlag oppBorelFlag) ∧
      (IsIsotropic (coordSub ℚ {0}) ∧ IsLagrangian (coordSub ℚ {0, 1}) ∧ IsKlingenPair
        (coordSub ℚ {0}) (coordSub ℚ {0, 1, 3}) ∧ IsSiegelSplit (coordSub ℚ {0, 1})
        (coordSub ℚ {2, 3})) := by
  have hs5 : heckeSim heckeFive33 = 125 := by norm_num [heckeSim, heckeFive33, motivicWt, wtThree]
  have hs7 : heckeSim heckeSeven54 = 117649 := by
    norm_num [heckeSim, heckeSeven54, motivicWt, wtFiveFour]
  have hstdB : IsBorelFlag stdBorelFlag := isBorelFlag_coord (by decide)
  have hoppB : IsBorelFlag oppBorelFlag := isBorelFlag_coord (by decide)
  have hinf : coordSub ℚ {0, 1} ⊓ coordSub ℚ {2, 3} = ⊥ := coordSub_inf_disjoint (by decide)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (coordSub ℚ {0, 1}) (coordSub ℚ {2, 3})
  rw [hinf, finrank_bot, add_zero, finrank_coordSub, finrank_coordSub] at hgr
  have hiso0 : coordSub ℚ {0} ≤ coordSub ℚ {0, 1, 3} := (hstdB.2.1 1).trans (hstdB.2.1 2)
  have hiso_sub : IsIsotropic (coordSub ℚ {0}) :=
    hiso0.trans (le_of_eq (hstdB.2.2.2.2 : sympOrtho (coordSub ℚ {0}) = coordSub ℚ {0, 1, 3}).symm)
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, hs7⟩,
    ⟨(heckePoly_compat_and_reciprocity heckeFive33 ![1, 5, 25, 125] (by norm_num [hs5])
        (by norm_num [hs5]) (by norm_num [heckeFive33]) (by norm_num [heckeFive33])).1,
      (heckePoly_compat_and_reciprocity heckeSeven54 ![1, 49, 2401, 117649] (by norm_num [hs7])
        (by norm_num [hs7]) (by norm_num [heckeSeven54]) (by norm_num [heckeSeven54])).1⟩,
    ⟨rfl, (stdSympBasis_props 0 0 0 0).2.2, isHodgeChain_stdHodgeChain, hstdB, hoppB⟩,
    ⟨hiso_sub, hstdB.2.2.2.1,
      ⟨finrank_coordSub {0}, hstdB.2.2.2.2.symm, hiso0, finrank_coordSub {0, 1, 3}⟩,
      ⟨hstdB.2.2.2.1, hoppB.2.2.2.1, hinf, Submodule.eq_top_of_finrank_eq (by simpa using hgr)⟩⟩⟩
private theorem diag_mod_ordinary (ell e1 e2 e3 : ℕ) [Fact ell.Prime] (w : SiegelWeight)
    (hw : IsRegularWt w) (d1 d2 d3 : ℚ) (h13 : d1 * d3 = d2) (hd2 : d2 ≠ 0)
    (hp : d1 = (ell : ℚ) ^ e1 ∧ d3 = (ell : ℚ) ^ e2 ∧ d2 = (ell : ℚ) ^ e3)
    (he : (e1 : ℚ) = spinHodge w 1 ∧ (e2 : ℚ) = spinHodge w 2 ∧ (e3 : ℚ) = spinHodge w 3) :
    let D : CrysPhiMod ℚ := ⟨w, diagSim4 1 d1 d2 d3, d2, stdHodgeChain⟩
    IsCrysMod D ∧ IsWeaklyAdmissible (ratPadicVal ell) D ∧ IsTransverse D stdBorelFlag ∧
      IsFlagStable D.phi stdBorelFlag ∧ HasGradedEigen D.phi stdBorelFlag ![1, d1, d3, d2] ∧
      IsOrdinaryFlag (ratPadicVal ell) D stdBorelFlag := by
  intro D
  have hc := isCrysMod_diagSim4 w hw 1 d1 d2 d3 d2 hd2 (one_mul d2) h13
  have htr : IsTransverse D stdBorelFlag :=
    forall_fin5 (by simp [stdBorelFlag, D, stdHodgeChain]) (coordSub_inf_disjoint (by decide))
      (coordSub_inf_disjoint (by decide)) (coordSub_inf_disjoint (by decide))
      (by simp [stdBorelFlag, D, stdHodgeChain])
  have hv_at : ∀ i : Fin 4, (ratPadicVal ell).vFun ((![1, d1, d3, d2] : Fin 4 → ℚ) i) =
      (spinHodge w i : ℚ) := forall_fin4 (by simp [ratPadicVal, spinHodge])
    ((ratPadicVal_eq_of_pow ell e1 d1 hp.1).trans he.1) ((ratPadicVal_eq_of_pow ell e2 d3
      hp.2.1).trans he.2.1) ((ratPadicVal_eq_of_pow ell e3 d2 hp.2.2).trans he.2.2)
  have hbn : ∀ i : Fin 4, (![1, d1, d3, d2] : Fin 4 → ℚ) i ≠ 0 := forall_fin4 one_ne_zero
    (left_ne_zero_of_mul (h13.trans_ne hd2)) (right_ne_zero_of_mul (h13.trans_ne hd2)) hd2
  obtain ⟨hli, heig, hf_eq⟩ := stdSympBasis_props 1 d1 d2 d3
  obtain ⟨hbor, hstab, hgrad⟩ := ordinary_flagOfVecs (isNonarchVal_ratPadicVal ell) hc.1 hc.2.1.1
    (hv_at 3) hli heig hbn hv_at
  rw [hf_eq] at hbor hstab hgrad
  exact ⟨hc, isWeaklyAdmissible_of_transverse_ordinary (isNonarchVal_ratPadicVal ell) hc hli heig
      hbn hv_at (hf_eq.symm ▸ htr), htr, hstab, hgrad,
    ⟨hbor, hstab, htr, ![1, d1, d3, d2], hgrad, fun i ↦ ⟨hbn i, hv_at i⟩⟩⟩
/-- **Ground verification of `crysModFive` and `crysModSeven` over $\mathbb{Q}$**. -/
theorem ground_crysMods_ordinary :
    (crysModFive.wt = wtThree ∧ crysModFive.sim = 125 ∧ crysModFive.hodgeStep = stdHodgeChain ∧
        crysModFive.phi 0 0 = 1 ∧ IsSympSim crysModFive.phi 125 ∧ IsCrysMod crysModFive ∧
        IsWeaklyAdmissible valFive crysModFive) ∧
      (crysModSeven.wt = wtFiveFour ∧ crysModSeven.sim = 117649 ∧
        IsCrysMod crysModSeven ∧ IsWeaklyAdmissible valSeven crysModSeven) ∧
      (frobPoly crysModFive.phi = heckePoly heckeFive33 ∧
        frobPoly crysModSeven.phi = heckePoly heckeSeven54) ∧
      (IsPhiStable crysModFive.phi (coordSub ℚ {0}) ∧ IsTransverse crysModFive stdBorelFlag ∧
        IsFlagStable crysModFive.phi stdBorelFlag ∧ HasGradedEigen crysModFive.phi stdBorelFlag
        ![1, 5, 25, 125] ∧ IsOrdinaryFlag valFive crysModFive stdBorelFlag ∧
        IsOrdinaryFlag valSeven crysModSeven stdBorelFlag) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hc5, hw5, htr5, hst5, hgr5, ho5⟩ := diag_mod_ordinary 5 1 2 3 wtThree
    ⟨by decide, by decide⟩ 5 125 25 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [spinHodge, wtThree])
  obtain ⟨hc7, hw7, _, _, _, ho7⟩ := diag_mod_ordinary 7 2 4 6 wtFiveFour
    ⟨by decide, by decide⟩ 49 117649 2401 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [spinHodge, wtFiveFour])
  exact ⟨⟨rfl, rfl, rfl, rfl, hc5.2.1.1, hc5, hw5⟩, ⟨rfl, rfl, hc7, hw7⟩,
    ⟨(frobPoly_diag_and_trace crysModFive.phi 1 5 125 25).2.2.trans ground_hecke_flags_splits.2.1.1,
      (frobPoly_diag_and_trace 0 1 49 117649 2401).2.2.trans ground_hecke_flags_splits.2.1.2⟩,
    ⟨hst5 1, htr5, hst5, hgr5, ho5, ho7⟩⟩
/-- **Sharpness 1 (Low Siegel weight $k_2 = 2$ Hodge--Tate collision at $(3, 2)$)**. -/
theorem sharpness_low_weight_collision :
    IsCoherentWt ⟨3, 2⟩ ∧ ¬ IsRegularWt ⟨3, 2⟩ ∧
      spinHodge ⟨3, 2⟩ 0 = spinHodge ⟨3, 2⟩ 1 ∧ (hodgeJumps ⟨3, 2⟩).card = 2 := by
  have hset : hodgeJumps ⟨3, 2⟩ = {0, 2} := Finset.ext fun x ↦ by
    simp [hodgeJumps, spinHodge, Fin.exists_fin_succ, eq_comm]
  exact ⟨⟨by decide, by decide⟩, by simp [IsRegularWt], rfl, hset ▸ by decide⟩
/-- **Sharpness 2 (Supersingular slope fails Borel, Klingen, and Siegel ordinarity)**. -/
theorem sharpness_supersingular_no_borel :
    let Dss : CrysPhiMod ℚ := ⟨wtFiveFour, diagSim4 343 343 343 343, 117649, stdHodgeChain⟩
    (IsAboveHodge wtFiveFour ⟨3, 3, 3, 3⟩ ∧ IsSympSlope wtFiveFour ⟨3, 3, 3, 3⟩) ∧
      (¬ IsBorelSlope wtFiveFour ⟨3, 3, 3, 3⟩ ∧ ¬ IsKlingenSlope ⟨3, 3, 3, 3⟩ ∧
        ¬ IsSiegelSlope wtFiveFour ⟨3, 3, 3, 3⟩) ∧
      ¬ ∃ F : BorelFlag4 ℚ, IsOrdinaryFlag valSeven Dss F := by
  intro Dss
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨by norm_num [IsAboveHodge, IsSympSlope, wtFiveFour],
    by norm_num [IsBorelSlope, IsKlingenSlope, IsSiegelSlope, wtFiveFour], ?_⟩
  rintro ⟨F, hF_bor, _, _, lam, hgrad, hlam⟩
  let b1 := Module.finBasis ℚ (F.step 1)
  let v0 := b1 ⟨0, (hF_bor.2.2.1 1).symm ▸ Nat.zero_lt_one⟩
  have hv0_ne : v0.1 ≠ 0 := fun hz ↦ b1.ne_zero _ (Subtype.ext hz)
  have hv0_eig : Dss.phi *ᵥ v0.1 - lam 0 • v0.1 ∈ F.step 0 := hgrad 0 v0.1 v0.2
  have hsc : Dss.phi *ᵥ v0.1 = (343 : ℚ) • v0.1 := by
    refine funext (forall_fin4 ?_ ?_ ?_ ?_)
    all_goals simp [Dss, diagSim4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hF_bor.1.1, Submodule.mem_bot, hsc, ← sub_smul, smul_eq_zero] at hv0_eig
  have hv0_val := (hlam 0).2
  rw [(sub_eq_zero.mp (hv0_eig.resolve_right hv0_ne)).symm, valSeven,
    ratPadicVal_eq_of_pow 7 3 343 (by norm_num)] at hv0_val
  norm_num [spinHodge] at hv0_val
/-- **Sharpness 3 (Sub-Hodge symplectic slope violates weak admissibility)**. -/
theorem sharpness_sub_hodge_inadmissible :
    let Dsub : CrysPhiMod ℚ := ⟨wtFiveFour, diagSim4 1 7 117649 16807, 117649, stdHodgeChain⟩
    IsOrderedSlope ⟨0, 1, 5, 6⟩ ∧ IsSympSlope wtFiveFour ⟨0, 1, 5, 6⟩ ∧
      ¬ IsAboveHodge wtFiveFour ⟨0, 1, 5, 6⟩ ∧
      (IsCrysMod Dsub ∧ ¬ IsWeaklyAdmissible valSeven Dsub) := by
  intro Dsub
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcsub := isCrysMod_diagSim4 wtFiveFour ⟨by decide, by decide⟩ 1 7 117649 16807 117649
    (by norm_num) (by norm_num) (by norm_num)
  have hnot_above : ¬ IsAboveHodge wtFiveFour ⟨0, 1, 5, 6⟩ := by norm_num [IsAboveHodge, wtFiveFour]
  obtain ⟨hli, heig, _⟩ := stdSympBasis_props 1 7 117649 16807
  refine ⟨by norm_num [IsOrderedSlope], by norm_num [IsSympSlope, wtFiveFour], hnot_above, hcsub,
    fun hwadm ↦ hnot_above ?_⟩
  have hmaz := mazur_above_hodge_of_weakAdm (isNonarchVal_ratPadicVal 7) hcsub hwadm
    hli heig (forall_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hs_eq : (⟨valSeven.vFun 1, valSeven.vFun 7, valSeven.vFun 16807,
      valSeven.vFun 117649⟩ : SlopeQuad) = ⟨0, 1, 5, 6⟩ := by
    dsimp [valSeven]
    rw [show (ratPadicVal 7).vFun 1 = 0 by simp [ratPadicVal],
      ratPadicVal_eq_of_pow 7 1 7 (by norm_num), ratPadicVal_eq_of_pow 7 5 16807 (by norm_num),
      ratPadicVal_eq_of_pow 7 6 117649 (by norm_num)]
    norm_num
  exact hs_eq ▸ hmaz
/-- **Sharpness 4 (Non-Lagrangian rank-$2$ plane breaks Borel self-orthogonality)**. -/
theorem sharpness_nonlagrangian_fails_borel :
    let NF : BorelFlag4 ℚ := ⟨![⊥, coordSub ℚ {0}, coordSub ℚ {0, 2}, coordSub ℚ {0, 1, 2}, ⊤]⟩
    Module.finrank ℚ (coordSub ℚ {0, 2}) = 2 ∧ sympOrtho (NF.step 2) = coordSub ℚ {1, 3} ∧
      ¬ IsLagrangian (NF.step 2) ∧ ¬ IsBorelFlag NF := by
  intro NF
  have hortho : sympOrtho (NF.step 2) = coordSub ℚ {1, 3} :=
    (sympOrtho_coordSub {0, 2}).trans (congrArg (coordSub ℚ) (by decide))
  have hnlag : ¬ IsLagrangian (NF.step 2) := fun heq ↦ by
    have hm : (Pi.single 1 1 : Fin 4 → ℚ) ∈ coordSub ℚ {0, 2} := by
      change (Pi.single 1 1 : Fin 4 → ℚ) ∈ NF.step 2
      rw [← heq, hortho]
      exact fun i hi ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℚ)
        (fun h : i = 1 ↦ hi (h.symm ▸ (by decide : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))))) 1
    exact one_ne_zero (hm 1 (by decide))
  exact ⟨finrank_coordSub {0, 2}, hortho, hnlag, fun hb ↦ hnlag hb.2.2.2.1⟩
end NumberTheory.Automorphic.CrysSpinWeight4
