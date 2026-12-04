module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2QuantumTensor

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Quasi-$\mathcal{R}$-Matrix and $U_v(\mathfrak{g}_2)$-Equivariant Braiding

Building on `G2QuantumTensor`, this module constructs Lusztig's quasi-$\mathcal{R}$-matrix
`g2Theta M N` and universal braiding `g2Braiding M N := swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N`
on finite-dimensional $U_v(\mathfrak{g}_2)$-weight modules, and proves:

- Basis-independence (`g2ThetaTerm_eq_of_dualBasis`), box stabilization (`g2Theta_eq_box`),
  naturality (`g2Braiding_natural`), and explicit nilpotent invertibility (`g2Braiding_comp_inv`,
  `g2BraidingInv_comp`).
- Commutators `comm_E1_g2Theta`, `comm_F2_g2Theta` and full $U_v(\mathfrak{g}_2)$-equivariance,
  yielding `g2BraidingHom : G2ModHom (M.tensor N) (N.tensor M)`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section RMatrix

variable {F : Type*} [Field F] {v : Fˣ}

/-! ### 1. Graded Quasi-$\mathcal{R}$-Matrix Terms and Box Stabilization -/

/-- Multidegree-`ν` summand $\Theta_\nu = \sum_r F(b_r) \otimes E(b^*_r)$ of Lusztig's
quasi-$\mathcal{R}$-matrix on `M ⊗ N`. -/
noncomputable def g2ThetaTerm (M N : G2WeightMod F v) (ν : ℕ × ℕ) :
    Module.End F (M.ι × N.ι → F) :=
  let D := g2DualBasis v ν
  ∑ r : Fin D.dim, kronMap (M.evalF ν (D.b r)) (N.evalE ν (D.bStar r))

lemma g2ThetaTerm_def (M N : G2WeightMod F v) (ν : ℕ × ℕ) :
    g2ThetaTerm M N ν =
      ∑ r : Fin (g2DualBasis v ν).dim,
        kronMap (M.evalF ν ((g2DualBasis v ν).b r)) (N.evalE ν ((g2DualBasis v ν).bStar r)) := rfl

/-- Basis-independence of `g2ThetaTerm`: any dual basis pair `D : G2DualBasis v ν` gives the
same endomorphism of `M ⊗ N`. -/
theorem g2ThetaTerm_eq_of_dualBasis (M N : G2WeightMod F v) {ν : ℕ × ℕ}
    (D : G2DualBasis v ν) :
    g2ThetaTerm M N ν =
      ∑ r : Fin D.dim, kronMap (M.evalF ν (D.b r)) (N.evalE ν (D.bStar r)) := by
  let D₀ := g2DualBasis v ν
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨a', b'⟩
  change (∑ s : Fin D₀.dim, kronMap (M.evalF ν (D₀.b s)) (N.evalE ν (D₀.bStar s)))
      (Pi.single (a, b) 1) (a', b') =
    (∑ r : Fin D.dim, kronMap (M.evalF ν (D.b r)) (N.evalE ν (D.bStar r)))
      (Pi.single (a, b) 1) (a', b')
  simp only [LinearMap.sum_apply, Finset.sum_apply, kronMap_single]
  let φ : G2Free F ν →ₗ[F] F :=
    { toFun := fun x ↦ M.evalF ν x (Pi.single a 1) a'
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  let β : G2Free F ν →ₗ[F] F :=
    { toFun := fun y ↦ N.evalE ν y (Pi.single b 1) b'
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  have hφ_rad (x : G2Free F ν) (hx : x ∈ g2Rad v ν) : φ x = 0 := by
    change M.evalF ν x (Pi.single a 1) a' = 0
    rw [G2WeightMod.evalF_def, M.actF_rad ν x hx]; rfl
  have hβ_rad (y : G2Free F ν) (hy : y ∈ g2Rad v ν) : β y = 0 := by
    change N.evalE ν y (Pi.single b 1) b' = 0
    rw [G2WeightMod.evalE_def, N.actE_rad ν y hy]; rfl
  change (∑ s : Fin D₀.dim, φ (D₀.b s) * β (D₀.bStar s)) =
    ∑ r : Fin D.dim, φ (D.b r) * β (D.bStar r)
  have hφ_exp (r : Fin D.dim) :
      φ (D.b r) = ∑ s : Fin D₀.dim, g2Pair v ν (D.b r) (D₀.bStar s) * φ (D₀.b s) := by
    have h0 := hφ_rad _ (D₀.repr_b (D.b r))
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  have hβ_exp (s : Fin D₀.dim) :
      β (D₀.bStar s) =
        ∑ r : Fin D.dim, g2Pair v ν (D.b r) (D₀.bStar s) * β (D.bStar r) := by
    have h0 := hβ_rad _ (D.repr_bStar (D₀.bStar s))
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  calc ∑ s : Fin D₀.dim, φ (D₀.b s) * β (D₀.bStar s)
      = ∑ s : Fin D₀.dim, ∑ r : Fin D.dim,
          φ (D₀.b s) * (g2Pair v ν (D.b r) (D₀.bStar s) * β (D.bStar r)) := by
        refine Finset.sum_congr rfl fun s _ ↦ by rw [hβ_exp s, Finset.mul_sum]
    _ = ∑ r : Fin D.dim, ∑ s : Fin D₀.dim,
          g2Pair v ν (D.b r) (D₀.bStar s) * φ (D₀.b s) * β (D.bStar r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ r : Fin D.dim, φ (D.b r) * β (D.bStar r) := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [hφ_exp r, Finset.sum_mul]

/-- The degree-`(0, 0)` term of the quasi-$\mathcal{R}$-matrix is the identity. -/
@[simp] lemma g2ThetaTerm_zero (M N : G2WeightMod F v) :
    g2ThetaTerm M N (0, 0) = LinearMap.id := by
  let D0 : G2DualBasis v (0, 0) :=
    { dim := 1
      b := fun _ ↦ g2BasisVec G2Word.nil
      bStar := fun _ ↦ g2BasisVec G2Word.nil
      repr_b := fun x ↦ by
        have h : x - ∑ _ : Fin 1, g2Pair v (0, 0) x (g2BasisVec G2Word.nil) •
            g2BasisVec G2Word.nil = 0 := by
          funext w
          have hw : w = G2Word.nil := Unique.eq_default w
          subst hw
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
            g2Pair_basisVec_right, Fintype.sum_unique]
          have hdef : (default : G2Word (0, 0)) = G2Word.nil := rfl
          rw [hdef]
          simp
        rw [h]; exact Submodule.zero_mem _
      repr_bStar := fun x ↦ by
        have h : x - ∑ _ : Fin 1, g2Pair v (0, 0) (g2BasisVec G2Word.nil) x •
            g2BasisVec G2Word.nil = 0 := by
          funext w
          have hw : w = G2Word.nil := Unique.eq_default w
          subst hw
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
            g2Pair_symm, g2Pair_basisVec_right, Fintype.sum_unique]
          have hdef : (default : G2Word (0, 0)) = G2Word.nil := rfl
          rw [hdef]
          simp
        rw [h]; exact Submodule.zero_mem _ }
  rw [g2ThetaTerm_eq_of_dualBasis M N D0]
  simp only [D0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
    G2WeightMod.evalF_def, G2WeightMod.evalE_def, evalFree_basisVec, G2Word.nil_val,
    evalWordList_nil, kronMap_id]

lemma g2ThetaTerm_eq_zero_of_height_gt_left (M N : G2WeightMod F v) {ν : ℕ × ℕ}
    (hν : M.heightSpan < ν.1 + 3 * ν.2) : g2ThetaTerm M N ν = 0 := by
  unfold g2ThetaTerm
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [M.evalF_eq_zero_of_height_gt hν, kronMap_zero_left]

lemma g2ThetaTerm_eq_zero_of_height_gt_right (M N : G2WeightMod F v) {ν : ℕ × ℕ}
    (hν : N.heightSpan < ν.1 + 3 * ν.2) : g2ThetaTerm M N ν = 0 := by
  unfold g2ThetaTerm
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [N.evalE_eq_zero_of_height_gt hν, kronMap_zero_right]

lemma g2ThetaTerm_wt (M N : G2WeightMod F v) (ν : ℕ × ℕ) (a a' : M.ι) (b b' : N.ι)
    (h : g2ThetaTerm M N ν (Pi.single (a, b) 1) (a', b') ≠ 0) :
    M.wt a' = M.wt a - g2RootVec ν ∧ N.wt b' = N.wt b + g2RootVec ν := by
  unfold g2ThetaTerm at h
  simp only [LinearMap.sum_apply, Finset.sum_apply, kronMap_single] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨M.evalF_wt _ a' a (left_ne_zero_of_mul hr),
    N.evalE_wt _ b' b (right_ne_zero_of_mul hr)⟩

lemma g2ThetaTerm_natural {M M' N N' : G2WeightMod F v}
    (f : G2ModHom M M') (g : G2ModHom N N') (ν : ℕ × ℕ) :
    kronMap f.toFun g.toFun ∘ₗ g2ThetaTerm M N ν =
      g2ThetaTerm M' N' ν ∘ₗ kronMap f.toFun g.toFun := by
  unfold g2ThetaTerm
  simp only [linMap_comp_sum, linMap_sum_comp, kronMap_comp, f.map_evalF, g.map_evalE]

/-- Square multidegree box $[0, B] \times [0, B]$. -/
def g2DegBox (B : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (B + 1) ×ˢ Finset.range (B + 1)

lemma mem_g2DegBox_iff {B : ℕ} {ν : ℕ × ℕ} :
    ν ∈ g2DegBox B ↔ ν.1 ≤ B ∧ ν.2 ≤ B := by
  simp only [g2DegBox, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]

lemma g2DegBox_subset {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) : g2DegBox B₁ ⊆ g2DegBox B₂ := by
  intro ν hν
  rw [mem_g2DegBox_iff] at hν ⊢
  omega

/-- Partial sum of `g2ThetaTerm` over `g2DegBox B`. -/
noncomputable def g2ThetaBox (M N : G2WeightMod F v) (B : ℕ) :
    Module.End F (M.ι × N.ι → F) :=
  ∑ ν ∈ g2DegBox B, g2ThetaTerm M N ν

lemma g2ThetaBox_def (M N : G2WeightMod F v) (B : ℕ) :
    g2ThetaBox M N B = ∑ ν ∈ g2DegBox B, g2ThetaTerm M N ν := rfl

lemma g2ThetaBox_eq_of_le (M N : G2WeightMod F v) {B₁ B₂ : ℕ}
    (h1 : min M.heightSpan N.heightSpan ≤ B₁) (h12 : B₁ ≤ B₂) :
    g2ThetaBox M N B₁ = g2ThetaBox M N B₂ := by
  unfold g2ThetaBox
  refine Finset.sum_subset (g2DegBox_subset h12) fun ν _ hnot ↦ ?_
  rw [mem_g2DegBox_iff] at hnot
  have hgt : B₁ < ν.1 + 3 * ν.2 := by omega
  rcases le_total M.heightSpan N.heightSpan with hMN | hNM
  · have hM : M.heightSpan < ν.1 + 3 * ν.2 := by rw [min_eq_left hMN] at h1; omega
    exact g2ThetaTerm_eq_zero_of_height_gt_left M N hM
  · have hN : N.heightSpan < ν.1 + 3 * ν.2 := by rw [min_eq_right hNM] at h1; omega
    exact g2ThetaTerm_eq_zero_of_height_gt_right M N hN

/-- Lusztig's quasi-$\mathcal{R}$-matrix $\Theta_{M, N} = \sum_\nu \Theta_\nu$ on `M ⊗ N`. -/
noncomputable def g2Theta (M N : G2WeightMod F v) : Module.End F (M.ι × N.ι → F) :=
  g2ThetaBox M N (min M.heightSpan N.heightSpan)

lemma g2Theta_def (M N : G2WeightMod F v) :
    g2Theta M N = g2ThetaBox M N (min M.heightSpan N.heightSpan) := rfl

lemma g2Theta_eq_box (M N : G2WeightMod F v) {B : ℕ}
    (hB : min M.heightSpan N.heightSpan ≤ B) : g2Theta M N = g2ThetaBox M N B :=
  g2ThetaBox_eq_of_le M N le_rfl hB

lemma g2Theta_natural {M M' N N' : G2WeightMod F v}
    (f : G2ModHom M M') (g : G2ModHom N N') :
    kronMap f.toFun g.toFun ∘ₗ g2Theta M N = g2Theta M' N' ∘ₗ kronMap f.toFun g.toFun := by
  let B := max (min M.heightSpan N.heightSpan) (min M'.heightSpan N'.heightSpan)
  have hB1 : min M.heightSpan N.heightSpan ≤ B := le_max_left _ _
  have hB2 : min M'.heightSpan N'.heightSpan ≤ B := le_max_right _ _
  rw [g2Theta_eq_box M N hB1, g2Theta_eq_box M' N' hB2]
  simp only [g2ThetaBox, linMap_comp_sum, linMap_sum_comp]
  refine Finset.sum_congr rfl fun ν _ ↦ g2ThetaTerm_natural f g ν

/-! ### 2. Nilpotent Invertibility of `g2Theta` -/

/-- Strictly lower-triangular part `g2Theta M N - 1`. -/
noncomputable def g2ThetaNil (M N : G2WeightMod F v) : Module.End F (M.ι × N.ι → F) :=
  g2Theta M N - LinearMap.id

lemma g2ThetaNil_eq_sum (M N : G2WeightMod F v) :
    g2ThetaNil M N = ∑ ν ∈ (g2DegBox (min M.heightSpan N.heightSpan)).erase (0, 0),
      g2ThetaTerm M N ν := by
  have h0 : (0, 0) ∈ g2DegBox (min M.heightSpan N.heightSpan) := by
    rw [mem_g2DegBox_iff]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  unfold g2ThetaNil g2Theta g2ThetaBox
  rw [← Finset.add_sum_erase _ _ h0, g2ThetaTerm_zero, add_sub_cancel_left]

lemma g2ThetaNil_height_drop (M N : G2WeightMod F v) (a a' : M.ι) (b b' : N.ι)
    (h : g2ThetaNil M N (Pi.single (a, b) 1) (a', b') ≠ 0) :
    g2Height (M.wt a') + 1 ≤ g2Height (M.wt a) := by
  rw [g2ThetaNil_eq_sum] at h
  simp only [LinearMap.sum_apply, Finset.sum_apply] at h
  obtain ⟨ν, hν, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hne : ν ≠ (0, 0) := (Finset.mem_erase.mp hν).1
  have hwt := (g2ThetaTerm_wt M N ν a a' b b' hterm).1
  have hh := congrArg g2Height hwt
  rw [g2Height_sub, g2Height_rootVec] at hh
  have hpos : 1 ≤ (ν.1 : ℤ) + 3 * (ν.2 : ℤ) := by
    by_contra hlt
    apply hne
    ext <;> omega
  omega

lemma g2ThetaNil_pow_height_drop (M N : G2WeightMod F v) (k : ℕ) (a a' : M.ι) (b b' : N.ι)
    (h : (g2ThetaNil M N ^ k) (Pi.single (a, b) 1) (a', b') ≠ 0) :
    g2Height (M.wt a') + (k : ℤ) ≤ g2Height (M.wt a) := by
  induction k generalizing a' b' with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Pi.single_apply, Prod.mk.injEq, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at h
    rw [h.1]; simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp] at h
    have hex : (g2ThetaNil M N ^ k) (Pi.single (a, b) 1) =
        ∑ p : M.ι × N.ι, (g2ThetaNil M N ^ k) (Pi.single (a, b) 1) p • Pi.single p 1 := by
      funext p; simp [Pi.single_apply]
    rw [hex, map_sum, Finset.sum_apply] at h
    obtain ⟨⟨a₁, b₁⟩, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hp
    have h1 := ih a₁ b₁ hp.1
    have h2 := g2ThetaNil_height_drop M N a₁ a' b₁ b' hp.2
    push_cast
    omega

lemma g2ThetaNil_pow_eq_zero (M N : G2WeightMod F v) :
    g2ThetaNil M N ^ (M.heightSpan + 1) = 0 := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨a', b'⟩
  by_contra hne
  have hdrop := g2ThetaNil_pow_height_drop M N (M.heightSpan + 1) a a' b b' hne
  have hle := M.height_sub_le_heightSpan a a'
  push_cast at hdrop
  omega

/-- Explicit inverse $\Theta_{M, N}^{-1} = \sum_{k=0}^{H} (-1)^k (\Theta_{M, N} - 1)^k$. -/
noncomputable def g2ThetaInv (M N : G2WeightMod F v) : Module.End F (M.ι × N.ι → F) :=
  ∑ k ∈ Finset.range (M.heightSpan + 1), ((-1 : F) ^ k) • (g2ThetaNil M N ^ k)

lemma g2Theta_comp_inv (M N : G2WeightMod F v) :
    g2Theta M N ∘ₗ g2ThetaInv M N = LinearMap.id := by
  have hth : g2Theta M N = 1 + g2ThetaNil M N := by
    change g2Theta M N = LinearMap.id + (g2Theta M N - LinearMap.id)
    abel
  change g2Theta M N * g2ThetaInv M N = 1
  rw [hth, g2ThetaInv, add_mul, one_mul, Finset.mul_sum]
  simp_rw [Algebra.mul_smul_comm, ← pow_succ']
  have hsum :
      (∑ k ∈ Finset.range (M.heightSpan + 1), ((-1 : F) ^ k) • (g2ThetaNil M N ^ k)) +
      (∑ k ∈ Finset.range (M.heightSpan + 1), ((-1 : F) ^ k) • (g2ThetaNil M N ^ (k + 1))) =
      1 - ((-1 : F) ^ (M.heightSpan + 1)) • (g2ThetaNil M N ^ (M.heightSpan + 1)) := by
    rw [Finset.sum_range_succ', pow_zero, pow_zero, one_smul]
    rw [Finset.sum_range_succ (f := fun k ↦ ((-1 : F) ^ k) • (g2ThetaNil M N ^ (k + 1)))]
    let S₁ := ∑ k ∈ Finset.range M.heightSpan, ((-1 : F) ^ (k + 1)) • (g2ThetaNil M N ^ (k + 1))
    let S₂ := ∑ k ∈ Finset.range M.heightSpan, ((-1 : F) ^ k) • (g2ThetaNil M N ^ (k + 1))
    have hcancel : S₁ + S₂ = 0 := by
      dsimp only [S₁, S₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← add_smul, pow_succ]
      have h0 : (-1 : F) ^ k * -1 + (-1 : F) ^ k = 0 := by ring
      rw [h0, zero_smul]
    have hlast :
        ((-1 : F) ^ M.heightSpan) • (g2ThetaNil M N ^ (M.heightSpan + 1)) =
        -(((-1 : F) ^ (M.heightSpan + 1)) • (g2ThetaNil M N ^ (M.heightSpan + 1))) := by
      rw [← neg_smul, pow_succ]
      congr 1; ring
    change S₁ + 1 + (S₂ + ((-1 : F) ^ M.heightSpan) • (g2ThetaNil M N ^ (M.heightSpan + 1))) = _
    calc S₁ + 1 + (S₂ + ((-1 : F) ^ M.heightSpan) • (g2ThetaNil M N ^ (M.heightSpan + 1)))
        = (S₁ + S₂) + 1 +
            ((-1 : F) ^ M.heightSpan) • (g2ThetaNil M N ^ (M.heightSpan + 1)) := by abel
      _ = 1 - ((-1 : F) ^ (M.heightSpan + 1)) • (g2ThetaNil M N ^ (M.heightSpan + 1)) := by
          rw [hcancel, zero_add, hlast, sub_eq_add_neg]
  rw [hsum, g2ThetaNil_pow_eq_zero, smul_zero, sub_zero]

lemma g2ThetaInv_comp (M N : G2WeightMod F v) :
    g2ThetaInv M N ∘ₗ g2Theta M N = LinearMap.id := by
  have hcomm : g2ThetaInv M N * g2Theta M N = g2Theta M N * g2ThetaInv M N := by
    have hth : g2Theta M N = 1 + g2ThetaNil M N := by
      change g2Theta M N = LinearMap.id + (g2Theta M N - LinearMap.id); abel
    rw [hth, g2ThetaInv, mul_add, add_mul, mul_one, one_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← pow_succ, ← pow_succ']
  change g2ThetaInv M N * g2Theta M N = 1
  rw [hcomm]
  exact g2Theta_comp_inv M N

/-! ### 3. Diagonal Factor $D_{M,N}$, Braiding $\beta_{M,N}$, and $U_v$-Equivariance -/

/-- Diagonal braiding factor $D_{M,N}(e_a \otimes e_b) = v^{\langle \mathrm{wt}\,a,
\mathrm{wt}\,b \rangle_3} (e_a \otimes e_b)$. -/
def g2DiagD (M N : G2WeightMod F v) : Module.End F (M.ι × N.ι → F) :=
  diagEnd (fun p : M.ι × N.ι ↦ (v : F) ^ g2WeightForm3 (M.wt p.1) (N.wt p.2))

lemma g2DiagD_def (M N : G2WeightMod F v) :
    g2DiagD M N = diagEnd (fun p : M.ι × N.ι ↦ (v : F) ^ g2WeightForm3 (M.wt p.1) (N.wt p.2)) :=
  rfl

/-- Inverse diagonal braiding factor $D_{M,N}^{-1}$. -/
def g2DiagDInv (M N : G2WeightMod F v) : Module.End F (M.ι × N.ι → F) :=
  diagEnd (fun p : M.ι × N.ι ↦ (v : F) ^ (-g2WeightForm3 (M.wt p.1) (N.wt p.2)))

lemma g2DiagD_comp_inv (M N : G2WeightMod F v) :
    g2DiagD M N ∘ₗ g2DiagDInv M N = LinearMap.id := by
  simp only [g2DiagD, g2DiagDInv, diagEnd_comp]
  have h : (fun p : M.ι × N.ι ↦ (v : F) ^ g2WeightForm3 (M.wt p.1) (N.wt p.2) *
      (v : F) ^ (-g2WeightForm3 (M.wt p.1) (N.wt p.2))) = fun _ ↦ 1 := by
    funext p; rw [← zpow_add₀ v.ne_zero, add_neg_cancel, zpow_zero]
  rw [h, diagEnd_one]

lemma g2DiagDInv_comp (M N : G2WeightMod F v) :
    g2DiagDInv M N ∘ₗ g2DiagD M N = LinearMap.id := by
  simp only [g2DiagD, g2DiagDInv, diagEnd_comp]
  have h : (fun p : M.ι × N.ι ↦ (v : F) ^ (-g2WeightForm3 (M.wt p.1) (N.wt p.2)) *
      (v : F) ^ g2WeightForm3 (M.wt p.1) (N.wt p.2)) = fun _ ↦ 1 := by
    funext p; rw [← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero]
  rw [h, diagEnd_one]

lemma g2DiagD_natural {M M' N N' : G2WeightMod F v}
    (f : G2ModHom M M') (g : G2ModHom N N') :
    kronMap f.toFun g.toFun ∘ₗ g2DiagD M N = g2DiagD M' N' ∘ₗ kronMap f.toFun g.toFun := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨a', b'⟩
  simp only [LinearMap.comp_apply, g2DiagD, diagEnd_apply, diagEnd_single_vec, map_smul,
    Pi.smul_apply, smul_eq_mul, kronMap_single]
  by_cases h0 : f.toFun (Pi.single a 1) a' * g.toFun (Pi.single b 1) b' = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [f.map_wt a a' (left_ne_zero_of_mul h0), g.map_wt b b' (right_ne_zero_of_mul h0)]

/-- Universal braiding $\beta_{M, N} = P \circ D_{M, N} \circ \Theta_{M, N} : M \otimes N \to
N \otimes M$. -/
noncomputable def g2Braiding (M N : G2WeightMod F v) :
    (M.ι × N.ι → F) →ₗ[F] (N.ι × M.ι → F) :=
  swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N

lemma g2Braiding_def (M N : G2WeightMod F v) :
    g2Braiding M N = swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N := rfl

/-- Inverse braiding $\beta_{M, N}^{-1} = \Theta_{M, N}^{-1} \circ D_{M, N}^{-1} \circ P$. -/
noncomputable def g2BraidingInv (M N : G2WeightMod F v) :
    (N.ι × M.ι → F) →ₗ[F] (M.ι × N.ι → F) :=
  g2ThetaInv M N ∘ₗ g2DiagDInv M N ∘ₗ swapLin

lemma g2Braiding_comp_inv (M N : G2WeightMod F v) :
    g2Braiding M N ∘ₗ g2BraidingInv M N = LinearMap.id := by
  unfold g2Braiding g2BraidingInv
  calc (swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N) ∘ₗ
          (g2ThetaInv M N ∘ₗ g2DiagDInv M N ∘ₗ swapLin)
      = swapLin ∘ₗ g2DiagD M N ∘ₗ (g2Theta M N ∘ₗ g2ThetaInv M N) ∘ₗ
          g2DiagDInv M N ∘ₗ swapLin := by
        simp only [LinearMap.comp_assoc]
    _ = swapLin ∘ₗ (g2DiagD M N ∘ₗ g2DiagDInv M N) ∘ₗ swapLin := by
        rw [g2Theta_comp_inv, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by rw [g2DiagD_comp_inv, LinearMap.id_comp, swapLin_comp_swapLin]

lemma g2BraidingInv_comp (M N : G2WeightMod F v) :
    g2BraidingInv M N ∘ₗ g2Braiding M N = LinearMap.id := by
  unfold g2Braiding g2BraidingInv
  calc (g2ThetaInv M N ∘ₗ g2DiagDInv M N ∘ₗ swapLin) ∘ₗ
          (swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N)
      = g2ThetaInv M N ∘ₗ g2DiagDInv M N ∘ₗ (swapLin ∘ₗ swapLin) ∘ₗ
          g2DiagD M N ∘ₗ g2Theta M N := by
        simp only [LinearMap.comp_assoc]
    _ = g2ThetaInv M N ∘ₗ (g2DiagDInv M N ∘ₗ g2DiagD M N) ∘ₗ g2Theta M N := by
        rw [swapLin_comp_swapLin, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by rw [g2DiagDInv_comp, LinearMap.id_comp, g2ThetaInv_comp]

lemma g2Braiding_natural {M M' N N' : G2WeightMod F v}
    (f : G2ModHom M M') (g : G2ModHom N N') :
    kronMap g.toFun f.toFun ∘ₗ g2Braiding M N =
      g2Braiding M' N' ∘ₗ kronMap f.toFun g.toFun := by
  unfold g2Braiding
  calc kronMap g.toFun f.toFun ∘ₗ swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N
      = (kronMap g.toFun f.toFun ∘ₗ swapLin) ∘ₗ g2DiagD M N ∘ₗ g2Theta M N := by
        simp only [LinearMap.comp_assoc]
    _ = swapLin ∘ₗ (kronMap f.toFun g.toFun ∘ₗ g2DiagD M N) ∘ₗ g2Theta M N := by
        rw [← swapLin_comp_kronMap]; simp only [LinearMap.comp_assoc]
    _ = swapLin ∘ₗ g2DiagD M' N' ∘ₗ (kronMap f.toFun g.toFun ∘ₗ g2Theta M N) := by
        rw [g2DiagD_natural f g]; simp only [LinearMap.comp_assoc]
    _ = (swapLin ∘ₗ g2DiagD M' N' ∘ₗ g2Theta M' N') ∘ₗ kronMap f.toFun g.toFun := by
        rw [g2Theta_natural f g]; simp only [LinearMap.comp_assoc]

private lemma dualBasis_rightR_eval (hv : ValidParam v) (i : Fin 2) (μ ν : ℕ × ℕ)
    (hν : ν = μ + g2UnitDeg i) (D₁ : G2DualBasis v ν) (D₀ : G2DualBasis v μ)
    (αR : G2Free F μ →ₗ[F] F) (hαR : ∀ x ∈ g2Rad v μ, αR x = 0)
    {V : Type*} [AddCommGroup V] [Module F V] (T : Fin 2 → Module.End F V)
    (hTrad : ∀ ρ, ∀ y ∈ g2Rad v ρ, evalFree T ρ y = 0) (φ : Module.End F V →ₗ[F] F) :
    ∑ r : Fin D₁.dim,
      αR (fun u ↦ ∑ w : G2Word ν, D₁.b r w * rightRCoeff v i w.1 u.1) *
        φ (evalFree T ν (D₁.bStar r)) =
    g2Denom v i * ∑ s : Fin D₀.dim,
      αR (D₀.b s) * φ (evalFree T μ (D₀.bStar s) ∘ₗ T i) := by
  subst hν
  let β : G2Free F (μ + g2UnitDeg i) →ₗ[F] F := φ.comp (evalFree T (μ + g2UnitDeg i))
  have hβ : ∀ y ∈ g2Rad v (μ + g2UnitDeg i), β y = 0 := fun y hy ↦ by
    change φ (evalFree T _ y) = 0; rw [hTrad _ y hy, map_zero]
  have h := g2DualBasis_rightR_sum hv i μ D₁ D₀ αR hαR β hβ
  simp only [smul_eq_mul] at h
  have hL : (∑ r : Fin D₁.dim,
      αR (fun u ↦ ∑ w : G2Word (μ + g2UnitDeg i), D₁.b r w * rightRCoeff v i w.1 u.1) *
        φ (evalFree T (μ + g2UnitDeg i) (D₁.bStar r))) =
      ∑ r : Fin D₁.dim, αR (rightR v i μ (D₁.b r)) * β (D₁.bStar r) := rfl
  rw [hL, h]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change αR (D₀.b s) * φ (evalFree T (μ + g2UnitDeg i)
    (mulFree μ (g2UnitDeg i) (D₀.bStar s) (g2BasisVec (G2Word.single i)))) = _
  rw [evalFree_mulFree, evalFree_basisVec, G2Word.single_val, evalWordList_single]

/-- Commutator $[E_i \otimes 1, \Theta_{M, N}] = \Theta_{M, N} (K_i \otimes E_i) -
(K_i^{-1} \otimes E_i) \Theta_{M, N}$. -/
theorem comm_E1_g2Theta (hv : ValidParam v) (M N : G2WeightMod F v) (i : Fin 2) :
    kronMap (M.actE i) LinearMap.id ∘ₗ g2Theta M N -
        g2Theta M N ∘ₗ kronMap (M.actE i) LinearMap.id =
      g2Theta M N ∘ₗ kronMap (M.opK i) (N.actE i) -
        kronMap (M.opKInv i) (N.actE i) ∘ₗ g2Theta M N := by
  let B := min M.heightSpan N.heightSpan
  rw [g2Theta_eq_box M N (B := B + 1) (Nat.le_succ B)]
  have hRHS_box : g2Theta M N = g2ThetaBox M N B := rfl
  have hterm_add (μ : ℕ × ℕ) :
      kronMap (M.actE i) LinearMap.id ∘ₗ g2ThetaTerm M N (g2UnitDeg i + μ) -
        g2ThetaTerm M N (g2UnitDeg i + μ) ∘ₗ kronMap (M.actE i) LinearMap.id =
      g2ThetaTerm M N μ ∘ₗ kronMap (M.opK i) (N.actE i) -
        kronMap (M.opKInv i) (N.actE i) ∘ₗ g2ThetaTerm M N μ := by
    let D₁ := g2DualBasis v (g2UnitDeg i + μ)
    let D₀ := g2DualBasis v μ
    rw [g2ThetaTerm_eq_of_dualBasis M N D₁, g2ThetaTerm_eq_of_dualBasis M N D₀]
    apply linMap_ext_single
    intro ⟨a, b⟩ ⟨a', b'⟩
    have hLHS :
        (kronMap (M.actE i) LinearMap.id ∘ₗ
            (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.b r))
              (N.evalE (g2UnitDeg i + μ) (D₁.bStar r))) -
          (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.b r))
              (N.evalE (g2UnitDeg i + μ) (D₁.bStar r))) ∘ₗ
            kronMap (M.actE i) LinearMap.id) (Pi.single (a, b) 1) (a', b') =
        (g2Denom v i)⁻¹ *
          ((∑ r : Fin D₁.dim,
              (M.evalF μ (fun u ↦ ∑ w : G2Word (g2UnitDeg i + μ),
                  D₁.b r w * rightRCoeff v i w.1 u.1) ∘ₗ M.opK i) (Pi.single a 1) a' *
              N.evalE (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single b 1) b') -
            ∑ r : Fin D₁.dim,
              (M.opKInv i ∘ₗ M.evalF μ (leftR v i μ (D₁.b r))) (Pi.single a 1) a' *
              N.evalE (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single b 1) b') := by
      have hsub :
          kronMap (M.actE i) LinearMap.id ∘ₗ
              (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.b r))
                (N.evalE (g2UnitDeg i + μ) (D₁.bStar r))) -
            (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.b r))
                (N.evalE (g2UnitDeg i + μ) (D₁.bStar r))) ∘ₗ
              kronMap (M.actE i) LinearMap.id =
          ∑ r : Fin D₁.dim,
            kronMap (M.actE i ∘ₗ M.evalF (g2UnitDeg i + μ) (D₁.b r) -
                M.evalF (g2UnitDeg i + μ) (D₁.b r) ∘ₗ M.actE i)
              (N.evalE (g2UnitDeg i + μ) (D₁.bStar r)) := by
        simp only [linMap_comp_sum, linMap_sum_comp, ← Finset.sum_sub_distrib, kronMap_comp,
          LinearMap.id_comp, LinearMap.comp_id, ← kronMap_sub_left]
      rw [hsub]
      simp_rw [comm_actE_evalF_add M i μ, kronMap_smul_left, kronMap_sub_left,
        ← Finset.smul_sum, Finset.sum_sub_distrib]
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, LinearMap.sub_apply,
        Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply, kronMap_single]
    rw [hLHS]
    let αR : G2Free F μ →ₗ[F] F :=
      { toFun := fun x ↦ (M.evalF μ x ∘ₗ M.opK i) (Pi.single a 1) a'
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    let αL : G2Free F μ →ₗ[F] F :=
      { toFun := fun x ↦ (M.opKInv i ∘ₗ M.evalF μ x) (Pi.single a 1) a'
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    let βL : G2Free F (g2UnitDeg i + μ) →ₗ[F] F :=
      { toFun := fun y ↦ N.evalE (g2UnitDeg i + μ) y (Pi.single b 1) b'
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    have hαR_rad (x : G2Free F μ) (hx : x ∈ g2Rad v μ) : αR x = 0 := by
      change (M.evalF μ x ∘ₗ M.opK i) (Pi.single a 1) a' = 0
      rw [G2WeightMod.evalF_def, M.actF_rad μ x hx]; simp
    have hαL_rad (x : G2Free F μ) (hx : x ∈ g2Rad v μ) : αL x = 0 := by
      change (M.opKInv i ∘ₗ M.evalF μ x) (Pi.single a 1) a' = 0
      rw [G2WeightMod.evalF_def, M.actF_rad μ x hx]; simp
    have hβL_rad (y : G2Free F (g2UnitDeg i + μ)) (hy : y ∈ g2Rad v (g2UnitDeg i + μ)) :
        βL y = 0 := by
      change N.evalE (g2UnitDeg i + μ) y (Pi.single b 1) b' = 0
      rw [G2WeightMod.evalE_def, N.actE_rad _ y hy]; rfl
    have hLsum :
        (∑ r : Fin D₁.dim,
          (M.opKInv i ∘ₗ M.evalF μ (leftR v i μ (D₁.b r))) (Pi.single a 1) a' *
          N.evalE (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single b 1) b') =
        g2Denom v i * ∑ s : Fin D₀.dim,
          (M.opKInv i ∘ₗ M.evalF μ (D₀.b s)) (Pi.single a 1) a' *
          (N.actE i ∘ₗ N.evalE μ (D₀.bStar s)) (Pi.single b 1) b' := by
      have h := g2DualBasis_leftR_sum hv i μ D₁ D₀ αL hαL_rad βL hβL_rad
      simp only [smul_eq_mul] at h
      convert h using 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change _ = αL (D₀.b s) * N.evalE (g2UnitDeg i + μ)
        (mulFree (g2UnitDeg i) μ (g2BasisVec (G2Word.single i)) (D₀.bStar s)) (Pi.single b 1) b'
      rw [N.evalE_def (g2UnitDeg i + μ), evalFree_mulFree, evalFree_basisVec, G2Word.single_val,
        evalWordList_single]
      rfl
    have hRsum :
        (∑ r : Fin D₁.dim,
          (M.evalF μ (fun u ↦ ∑ w : G2Word (g2UnitDeg i + μ),
              D₁.b r w * rightRCoeff v i w.1 u.1) ∘ₗ M.opK i) (Pi.single a 1) a' *
          N.evalE (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single b 1) b') =
        g2Denom v i * ∑ s : Fin D₀.dim,
          (M.evalF μ (D₀.b s) ∘ₗ M.opK i) (Pi.single a 1) a' *
          (N.evalE μ (D₀.bStar s) ∘ₗ N.actE i) (Pi.single b 1) b' := by
      let φ : Module.End F (N.ι → F) →ₗ[F] F :=
        { toFun := fun f ↦ f (Pi.single b 1) b'
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact dualBasis_rightR_eval hv i μ (g2UnitDeg i + μ) (add_comm _ _) D₁ D₀
        αR hαR_rad N.actE N.actE_rad φ
    rw [hRsum, hLsum, ← mul_sub, ← mul_assoc, inv_mul_cancel₀ (hv.denom_ne_zero i), one_mul]
    simp only [LinearMap.sub_apply, Pi.sub_apply, linMap_sum_comp, linMap_comp_sum,
      LinearMap.sum_apply, Finset.sum_apply, kronMap_comp, kronMap_single]
  have hterm_zero (ν : ℕ × ℕ) (hν : g2HasLetter i ν = false) :
      kronMap (M.actE i) LinearMap.id ∘ₗ g2ThetaTerm M N ν -
        g2ThetaTerm M N ν ∘ₗ kronMap (M.actE i) LinearMap.id = 0 := by
    unfold g2ThetaTerm
    simp only [linMap_comp_sum, linMap_sum_comp, ← Finset.sum_sub_distrib, kronMap_comp,
      LinearMap.id_comp, LinearMap.comp_id, ← kronMap_sub_left]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [comm_actE_evalF_of_no_letter M i hν, kronMap_zero_left]
  rw [g2ThetaBox, linMap_comp_sum, linMap_sum_comp, ← Finset.sum_sub_distrib]
  have hfilter :
      (∑ ν ∈ g2DegBox (B + 1),
        (kronMap (M.actE i) LinearMap.id ∘ₗ g2ThetaTerm M N ν -
          g2ThetaTerm M N ν ∘ₗ kronMap (M.actE i) LinearMap.id)) =
      ∑ ν ∈ (g2DegBox (B + 1)).filter (fun ν ↦ g2HasLetter i ν = true),
        (kronMap (M.actE i) LinearMap.id ∘ₗ g2ThetaTerm M N ν -
          g2ThetaTerm M N ν ∘ₗ kronMap (M.actE i) LinearMap.id) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ν hν hnot ↦ ?_
    have hf : g2HasLetter i ν = false :=
      Bool.eq_false_iff.mpr (fun ht ↦ hnot (Finset.mem_filter.mpr ⟨hν, ht⟩))
    exact hterm_zero ν hf
  rw [hfilter]
  let S := (g2DegBox (B + 1)).filter (fun ν ↦ g2HasLetter i ν = true)
  let T := S.image (g2PredDeg i)
  have hbij :
      (∑ ν ∈ S,
        (kronMap (M.actE i) LinearMap.id ∘ₗ g2ThetaTerm M N ν -
          g2ThetaTerm M N ν ∘ₗ kronMap (M.actE i) LinearMap.id)) =
      ∑ μ ∈ T,
        (g2ThetaTerm M N μ ∘ₗ kronMap (M.opK i) (N.actE i) -
          kronMap (M.opKInv i) (N.actE i) ∘ₗ g2ThetaTerm M N μ) := by
    refine Finset.sum_nbij' (g2PredDeg i) (fun μ ↦ g2UnitDeg i + μ) ?_ ?_ ?_ ?_ ?_
    · intro ν hν; exact Finset.mem_image_of_mem _ hν
    · intro μ hμ
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
      have hν' := (Finset.mem_filter.mp hν).2
      rwa [g2UnitDeg_add_predDeg hν']
    · intro ν hν; exact g2UnitDeg_add_predDeg (Finset.mem_filter.mp hν).2
    · intro μ _; exact g2PredDeg_add i μ
    · intro ν hν
      have hν' := (Finset.mem_filter.mp hν).2
      conv_lhs => rw [← g2UnitDeg_add_predDeg hν']
      exact hterm_add (g2PredDeg i ν)
  rw [hbij]
  have hB_sub : g2DegBox B ⊆ T := by
    intro μ hμ
    rw [Finset.mem_image]
    refine ⟨g2UnitDeg i + μ, ?_, g2PredDeg_add i μ⟩
    rw [Finset.mem_filter]
    refine ⟨?_, g2HasLetter_add i μ⟩
    rw [mem_g2DegBox_iff] at hμ ⊢
    fin_cases i <;> simp <;> omega
  have hT_eq :
      (∑ μ ∈ T,
        (g2ThetaTerm M N μ ∘ₗ kronMap (M.opK i) (N.actE i) -
          kronMap (M.opKInv i) (N.actE i) ∘ₗ g2ThetaTerm M N μ)) =
      ∑ μ ∈ g2DegBox B,
        (g2ThetaTerm M N μ ∘ₗ kronMap (M.opK i) (N.actE i) -
          kronMap (M.opKInv i) (N.actE i) ∘ₗ g2ThetaTerm M N μ) := by
    symm
    refine Finset.sum_subset hB_sub fun μ _ hnot ↦ ?_
    rw [mem_g2DegBox_iff] at hnot
    have hgt : B < μ.1 + 3 * μ.2 := by omega
    have hzero : g2ThetaTerm M N μ = 0 := by
      rcases le_total M.heightSpan N.heightSpan with hMN | hNM
      · exact g2ThetaTerm_eq_zero_of_height_gt_left M N
          (by dsimp only [B] at hgt; rw [min_eq_left hMN] at hgt; omega)
      · exact g2ThetaTerm_eq_zero_of_height_gt_right M N
          (by dsimp only [B] at hgt; rw [min_eq_right hNM] at hgt; omega)
    rw [hzero, LinearMap.zero_comp, LinearMap.comp_zero, sub_self]
  rw [hT_eq, Finset.sum_sub_distrib, ← linMap_sum_comp, ← linMap_comp_sum]
  change g2ThetaBox M N B ∘ₗ kronMap (M.opK i) (N.actE i) -
      kronMap (M.opKInv i) (N.actE i) ∘ₗ g2ThetaBox M N B =
    g2ThetaBox M N (B + 1) ∘ₗ kronMap (M.opK i) (N.actE i) -
      kronMap (M.opKInv i) (N.actE i) ∘ₗ g2ThetaBox M N (B + 1)
  rw [← hRHS_box, ← g2Theta_eq_box M N (B := B + 1) (Nat.le_succ B)]

/-- Commutator $[1 \otimes F_i, \Theta_{M, N}] = \Theta_{M, N} (F_i \otimes K_i^{-1}) -
(F_i \otimes K_i) \Theta_{M, N}$. -/
theorem comm_F2_g2Theta (hv : ValidParam v) (M N : G2WeightMod F v) (i : Fin 2) :
    kronMap LinearMap.id (N.actF i) ∘ₗ g2Theta M N -
        g2Theta M N ∘ₗ kronMap LinearMap.id (N.actF i) =
      g2Theta M N ∘ₗ kronMap (M.actF i) (N.opKInv i) -
        kronMap (M.actF i) (N.opK i) ∘ₗ g2Theta M N := by
  let B := min M.heightSpan N.heightSpan
  rw [g2Theta_eq_box M N (B := B + 1) (Nat.le_succ B)]
  have hRHS_box : g2Theta M N = g2ThetaBox M N B := rfl
  have hterm_add (μ : ℕ × ℕ) :
      kronMap LinearMap.id (N.actF i) ∘ₗ g2ThetaTerm M N (g2UnitDeg i + μ) -
        g2ThetaTerm M N (g2UnitDeg i + μ) ∘ₗ kronMap LinearMap.id (N.actF i) =
      g2ThetaTerm M N μ ∘ₗ kronMap (M.actF i) (N.opKInv i) -
        kronMap (M.actF i) (N.opK i) ∘ₗ g2ThetaTerm M N μ := by
    let D₁ := (g2DualBasis v (g2UnitDeg i + μ)).swap
    let D₀ := (g2DualBasis v μ).swap
    rw [g2ThetaTerm_eq_of_dualBasis M N D₁.swap, g2ThetaTerm_eq_of_dualBasis M N D₀.swap]
    apply linMap_ext_single
    intro ⟨a, b⟩ ⟨a', b'⟩
    have hLHS :
        (kronMap LinearMap.id (N.actF i) ∘ₗ
            (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.bStar r))
              (N.evalE (g2UnitDeg i + μ) (D₁.b r))) -
          (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.bStar r))
              (N.evalE (g2UnitDeg i + μ) (D₁.b r))) ∘ₗ
            kronMap LinearMap.id (N.actF i)) (Pi.single (a, b) 1) (a', b') =
        (g2Denom v i)⁻¹ *
          ((∑ r : Fin D₁.dim,
              (N.evalE μ (fun u ↦ ∑ w : G2Word (g2UnitDeg i + μ),
                  D₁.b r w * rightRCoeff v i w.1 u.1) ∘ₗ N.opKInv i) (Pi.single b 1) b' *
              M.evalF (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single a 1) a') -
            ∑ r : Fin D₁.dim,
              (N.opK i ∘ₗ N.evalE μ (leftR v i μ (D₁.b r))) (Pi.single b 1) b' *
              M.evalF (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single a 1) a') := by
      have hsub :
          kronMap LinearMap.id (N.actF i) ∘ₗ
              (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.bStar r))
                (N.evalE (g2UnitDeg i + μ) (D₁.b r))) -
            (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.bStar r))
                (N.evalE (g2UnitDeg i + μ) (D₁.b r))) ∘ₗ
              kronMap LinearMap.id (N.actF i) =
          ∑ r : Fin D₁.dim,
            kronMap (M.evalF (g2UnitDeg i + μ) (D₁.bStar r))
              (N.actF i ∘ₗ N.evalE (g2UnitDeg i + μ) (D₁.b r) -
                N.evalE (g2UnitDeg i + μ) (D₁.b r) ∘ₗ N.actF i) := by
        simp only [linMap_comp_sum, linMap_sum_comp, ← Finset.sum_sub_distrib, kronMap_comp,
          LinearMap.id_comp, LinearMap.comp_id, ← kronMap_sub_right]
      rw [hsub]
      simp_rw [comm_actF_evalE_add N i μ, kronMap_smul_right, kronMap_sub_right,
        ← Finset.smul_sum, Finset.sum_sub_distrib]
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, LinearMap.sub_apply,
        Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply, kronMap_single]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ by ring
      · refine Finset.sum_congr rfl fun r _ ↦ by ring
    change (kronMap LinearMap.id (N.actF i) ∘ₗ
        (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.bStar r))
          (N.evalE (g2UnitDeg i + μ) (D₁.b r))) -
      (∑ r : Fin D₁.dim, kronMap (M.evalF (g2UnitDeg i + μ) (D₁.bStar r))
          (N.evalE (g2UnitDeg i + μ) (D₁.b r))) ∘ₗ
        kronMap LinearMap.id (N.actF i)) (Pi.single (a, b) 1) (a', b') = _
    rw [hLHS]
    let αR : G2Free F μ →ₗ[F] F :=
      { toFun := fun x ↦ (N.evalE μ x ∘ₗ N.opKInv i) (Pi.single b 1) b'
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    let αL : G2Free F μ →ₗ[F] F :=
      { toFun := fun x ↦ (N.opK i ∘ₗ N.evalE μ x) (Pi.single b 1) b'
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    let βL : G2Free F (g2UnitDeg i + μ) →ₗ[F] F :=
      { toFun := fun y ↦ M.evalF (g2UnitDeg i + μ) y (Pi.single a 1) a'
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    have hαR_rad (x : G2Free F μ) (hx : x ∈ g2Rad v μ) : αR x = 0 := by
      change (N.evalE μ x ∘ₗ N.opKInv i) (Pi.single b 1) b' = 0
      rw [G2WeightMod.evalE_def, N.actE_rad μ x hx]; simp
    have hαL_rad (x : G2Free F μ) (hx : x ∈ g2Rad v μ) : αL x = 0 := by
      change (N.opK i ∘ₗ N.evalE μ x) (Pi.single b 1) b' = 0
      rw [G2WeightMod.evalE_def, N.actE_rad μ x hx]; simp
    have hβL_rad (y : G2Free F (g2UnitDeg i + μ)) (hy : y ∈ g2Rad v (g2UnitDeg i + μ)) :
        βL y = 0 := by
      change M.evalF (g2UnitDeg i + μ) y (Pi.single a 1) a' = 0
      rw [G2WeightMod.evalF_def, M.actF_rad _ y hy]; rfl
    have hLsum :
        (∑ r : Fin D₁.dim,
          (N.opK i ∘ₗ N.evalE μ (leftR v i μ (D₁.b r))) (Pi.single b 1) b' *
          M.evalF (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single a 1) a') =
        g2Denom v i * ∑ s : Fin D₀.dim,
          (N.opK i ∘ₗ N.evalE μ (D₀.b s)) (Pi.single b 1) b' *
          (M.actF i ∘ₗ M.evalF μ (D₀.bStar s)) (Pi.single a 1) a' := by
      have h := g2DualBasis_leftR_sum hv i μ D₁ D₀ αL hαL_rad βL hβL_rad
      simp only [smul_eq_mul] at h
      convert h using 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change _ = αL (D₀.b s) * M.evalF (g2UnitDeg i + μ)
        (mulFree (g2UnitDeg i) μ (g2BasisVec (G2Word.single i)) (D₀.bStar s)) (Pi.single a 1) a'
      rw [M.evalF_def (g2UnitDeg i + μ), evalFree_mulFree, evalFree_basisVec, G2Word.single_val,
        evalWordList_single]
      rfl
    have hRsum :
        (∑ r : Fin D₁.dim,
          (N.evalE μ (fun u ↦ ∑ w : G2Word (g2UnitDeg i + μ),
              D₁.b r w * rightRCoeff v i w.1 u.1) ∘ₗ N.opKInv i) (Pi.single b 1) b' *
          M.evalF (g2UnitDeg i + μ) (D₁.bStar r) (Pi.single a 1) a') =
        g2Denom v i * ∑ s : Fin D₀.dim,
          (N.evalE μ (D₀.b s) ∘ₗ N.opKInv i) (Pi.single b 1) b' *
          (M.evalF μ (D₀.bStar s) ∘ₗ M.actF i) (Pi.single a 1) a' := by
      let φ : Module.End F (M.ι → F) →ₗ[F] F :=
        { toFun := fun f ↦ f (Pi.single a 1) a'
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact dualBasis_rightR_eval hv i μ (g2UnitDeg i + μ) (add_comm _ _) D₁ D₀
        αR hαR_rad M.actF M.actF_rad φ
    rw [hRsum, hLsum, ← mul_sub, ← mul_assoc, inv_mul_cancel₀ (hv.denom_ne_zero i), one_mul]
    simp only [G2DualBasis.swap_dim, G2DualBasis.swap_b, G2DualBasis.swap_bStar,
      LinearMap.sub_apply, Pi.sub_apply, linMap_sum_comp,
      linMap_comp_sum, LinearMap.sum_apply, Finset.sum_apply, kronMap_comp, kronMap_single]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ by ring
    · refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hterm_zero (ν : ℕ × ℕ) (hν : g2HasLetter i ν = false) :
      kronMap LinearMap.id (N.actF i) ∘ₗ g2ThetaTerm M N ν -
        g2ThetaTerm M N ν ∘ₗ kronMap LinearMap.id (N.actF i) = 0 := by
    unfold g2ThetaTerm
    simp only [linMap_comp_sum, linMap_sum_comp, ← Finset.sum_sub_distrib, kronMap_comp,
      LinearMap.id_comp, LinearMap.comp_id, ← kronMap_sub_right]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [comm_actF_evalE_of_no_letter N i hν, kronMap_zero_right]
  rw [g2ThetaBox, linMap_comp_sum, linMap_sum_comp, ← Finset.sum_sub_distrib]
  have hfilter :
      (∑ ν ∈ g2DegBox (B + 1),
        (kronMap LinearMap.id (N.actF i) ∘ₗ g2ThetaTerm M N ν -
          g2ThetaTerm M N ν ∘ₗ kronMap LinearMap.id (N.actF i))) =
      ∑ ν ∈ (g2DegBox (B + 1)).filter (fun ν ↦ g2HasLetter i ν = true),
        (kronMap LinearMap.id (N.actF i) ∘ₗ g2ThetaTerm M N ν -
          g2ThetaTerm M N ν ∘ₗ kronMap LinearMap.id (N.actF i)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ν hν hnot ↦ ?_
    have hf : g2HasLetter i ν = false :=
      Bool.eq_false_iff.mpr (fun ht ↦ hnot (Finset.mem_filter.mpr ⟨hν, ht⟩))
    exact hterm_zero ν hf
  rw [hfilter]
  let S := (g2DegBox (B + 1)).filter (fun ν ↦ g2HasLetter i ν = true)
  let T := S.image (g2PredDeg i)
  have hbij :
      (∑ ν ∈ S,
        (kronMap LinearMap.id (N.actF i) ∘ₗ g2ThetaTerm M N ν -
          g2ThetaTerm M N ν ∘ₗ kronMap LinearMap.id (N.actF i))) =
      ∑ μ ∈ T,
        (g2ThetaTerm M N μ ∘ₗ kronMap (M.actF i) (N.opKInv i) -
          kronMap (M.actF i) (N.opK i) ∘ₗ g2ThetaTerm M N μ) := by
    refine Finset.sum_nbij' (g2PredDeg i) (fun μ ↦ g2UnitDeg i + μ) ?_ ?_ ?_ ?_ ?_
    · intro ν hν; exact Finset.mem_image_of_mem _ hν
    · intro μ hμ
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
      have hν' := (Finset.mem_filter.mp hν).2
      rwa [g2UnitDeg_add_predDeg hν']
    · intro ν hν; exact g2UnitDeg_add_predDeg (Finset.mem_filter.mp hν).2
    · intro μ _; exact g2PredDeg_add i μ
    · intro ν hν
      have hν' := (Finset.mem_filter.mp hν).2
      conv_lhs => rw [← g2UnitDeg_add_predDeg hν']
      exact hterm_add (g2PredDeg i ν)
  rw [hbij]
  have hB_sub : g2DegBox B ⊆ T := by
    intro μ hμ
    rw [Finset.mem_image]
    refine ⟨g2UnitDeg i + μ, ?_, g2PredDeg_add i μ⟩
    rw [Finset.mem_filter]
    refine ⟨?_, g2HasLetter_add i μ⟩
    rw [mem_g2DegBox_iff] at hμ ⊢
    fin_cases i <;> simp <;> omega
  have hT_eq :
      (∑ μ ∈ T,
        (g2ThetaTerm M N μ ∘ₗ kronMap (M.actF i) (N.opKInv i) -
          kronMap (M.actF i) (N.opK i) ∘ₗ g2ThetaTerm M N μ)) =
      ∑ μ ∈ g2DegBox B,
        (g2ThetaTerm M N μ ∘ₗ kronMap (M.actF i) (N.opKInv i) -
          kronMap (M.actF i) (N.opK i) ∘ₗ g2ThetaTerm M N μ) := by
    symm
    refine Finset.sum_subset hB_sub fun μ _ hnot ↦ ?_
    rw [mem_g2DegBox_iff] at hnot
    have hgt : B < μ.1 + 3 * μ.2 := by omega
    have hzero : g2ThetaTerm M N μ = 0 := by
      rcases le_total M.heightSpan N.heightSpan with hMN | hNM
      · exact g2ThetaTerm_eq_zero_of_height_gt_left M N
          (by dsimp only [B] at hgt; rw [min_eq_left hMN] at hgt; omega)
      · exact g2ThetaTerm_eq_zero_of_height_gt_right M N
          (by dsimp only [B] at hgt; rw [min_eq_right hNM] at hgt; omega)
    rw [hzero, LinearMap.zero_comp, LinearMap.comp_zero, sub_self]
  rw [hT_eq, Finset.sum_sub_distrib, ← linMap_sum_comp, ← linMap_comp_sum]
  change g2ThetaBox M N B ∘ₗ kronMap (M.actF i) (N.opKInv i) -
      kronMap (M.actF i) (N.opK i) ∘ₗ g2ThetaBox M N B =
    g2ThetaBox M N (B + 1) ∘ₗ kronMap (M.actF i) (N.opKInv i) -
      kronMap (M.actF i) (N.opK i) ∘ₗ g2ThetaBox M N (B + 1)
  rw [← hRHS_box, ← g2Theta_eq_box M N (B := B + 1) (Nat.le_succ B)]

lemma g2DiagD_conj_E (M N : G2WeightMod F v) (i : Fin 2) :
    (kronMap LinearMap.id (N.actE i) + kronMap (M.actE i) (N.opK i)) ∘ₗ g2DiagD M N =
      g2DiagD M N ∘ₗ (kronMap (M.opKInv i) (N.actE i) + kronMap (M.actE i) LinearMap.id) := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨a', b'⟩
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply, g2DiagD, diagEnd_single_vec,
    map_smul, Pi.smul_apply, smul_eq_mul, diagEnd_apply, kronMap_single, LinearMap.id_apply,
    M.opKInv_eq_diag, N.opK_eq_diag, mul_add]
  congr 1
  · by_cases ha : a' = a
    · subst ha
      by_cases hb : N.actE i (Pi.single b 1) b' = 0
      · simp [hb]
      · have hwt := N.actE_wt i b' b hb
        rw [hwt]
        have hlin : g2WeightForm3 (M.wt a') (N.wt b + g2SimpleRoot i) +
            (-g2WeightForm3 (M.wt a') (g2SimpleRoot i)) =
            g2WeightForm3 (M.wt a') (N.wt b) := by
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        simp only [Pi.single_eq_same, one_mul, mul_one]
        calc (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b) * N.actE i (Pi.single b 1) b'
            = ((v : F) ^ g2WeightForm3 (M.wt a') (N.wt b + g2SimpleRoot i) *
                (v : F) ^ (-g2WeightForm3 (M.wt a') (g2SimpleRoot i))) *
                N.actE i (Pi.single b 1) b' := by rw [← zpow_add₀ v.ne_zero, hlin]
          _ = _ := by ring
    · simp [ha]
  · by_cases hb : b' = b
    · subst hb
      by_cases ha : M.actE i (Pi.single a 1) a' = 0
      · simp [ha]
      · have hwt := M.actE_wt i a' a ha
        rw [hwt]
        have hlin : g2WeightForm3 (M.wt a) (N.wt b') + g2WeightForm3 (N.wt b') (g2SimpleRoot i) =
            g2WeightForm3 (M.wt a + g2SimpleRoot i) (N.wt b') := by
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        simp only [Pi.single_eq_same, mul_one]
        calc (v : F) ^ g2WeightForm3 (M.wt a) (N.wt b') *
              (M.actE i (Pi.single a 1) a' * (v : F) ^ g2WeightForm3 (N.wt b') (g2SimpleRoot i))
            = ((v : F) ^ g2WeightForm3 (M.wt a) (N.wt b') *
                (v : F) ^ g2WeightForm3 (N.wt b') (g2SimpleRoot i)) *
                M.actE i (Pi.single a 1) a' := by ring
          _ = _ := by rw [← zpow_add₀ v.ne_zero, hlin]
    · simp [hb]

lemma g2DiagD_conj_F (M N : G2WeightMod F v) (i : Fin 2) :
    (kronMap (M.opKInv i) (N.actF i) + kronMap (M.actF i) LinearMap.id) ∘ₗ g2DiagD M N =
      g2DiagD M N ∘ₗ (kronMap LinearMap.id (N.actF i) + kronMap (M.actF i) (N.opK i)) := by
  apply linMap_ext_single
  intro ⟨a, b⟩ ⟨a', b'⟩
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply, g2DiagD, diagEnd_single_vec,
    map_smul, Pi.smul_apply, smul_eq_mul, diagEnd_apply, kronMap_single, LinearMap.id_apply,
    M.opKInv_eq_diag, N.opK_eq_diag, mul_add]
  congr 1
  · by_cases ha : a' = a
    · subst ha
      by_cases hb : N.actF i (Pi.single b 1) b' = 0
      · simp [hb]
      · have hwt := N.actF_wt i b' b hb
        rw [hwt]
        have hlin : g2WeightForm3 (M.wt a') (N.wt b) +
            (-g2WeightForm3 (M.wt a') (g2SimpleRoot i)) =
            g2WeightForm3 (M.wt a') (N.wt b - g2SimpleRoot i) := by
          simp only [g2WeightForm3_eq, Prod.fst_sub, Prod.snd_sub]; ring
        simp only [Pi.single_eq_same, one_mul, mul_one]
        calc (v : F) ^ g2WeightForm3 (M.wt a') (N.wt b) *
              ((v : F) ^ (-g2WeightForm3 (M.wt a') (g2SimpleRoot i)) * N.actF i (Pi.single b 1) b')
            = ((v : F) ^ g2WeightForm3 (M.wt a') (N.wt b) *
                (v : F) ^ (-g2WeightForm3 (M.wt a') (g2SimpleRoot i))) *
                N.actF i (Pi.single b 1) b' := by ring
          _ = _ := by rw [← zpow_add₀ v.ne_zero, hlin]
    · simp [ha]
  · by_cases hb : b' = b
    · subst hb
      by_cases ha : M.actF i (Pi.single a 1) a' = 0
      · simp [ha]
      · have hwt := M.actF_wt i a' a ha
        rw [hwt]
        have hlin : g2WeightForm3 (M.wt a - g2SimpleRoot i) (N.wt b') +
            g2WeightForm3 (N.wt b') (g2SimpleRoot i) = g2WeightForm3 (M.wt a) (N.wt b') := by
          simp only [g2WeightForm3_eq, Prod.fst_sub, Prod.snd_sub]; ring
        simp only [Pi.single_eq_same, mul_one]
        calc (v : F) ^ g2WeightForm3 (M.wt a) (N.wt b') * M.actF i (Pi.single a 1) a'
            = ((v : F) ^ g2WeightForm3 (M.wt a - g2SimpleRoot i) (N.wt b') *
                (v : F) ^ g2WeightForm3 (N.wt b') (g2SimpleRoot i)) *
                M.actF i (Pi.single a 1) a' := by rw [← zpow_add₀ v.ne_zero, hlin]
          _ = _ := by ring
    · simp [hb]

/-- Universal braiding as a $U_v(\mathfrak{g}_2)$-module homomorphism
`M ⊗ N → N ⊗ M`. -/
noncomputable def g2BraidingHom (hv : ValidParam v) (M N : G2WeightMod F v) :
    G2ModHom (M.tensor N) (N.tensor M) where
  toFun := g2Braiding M N
  map_wt a b h := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    change (swapLin (g2DiagD M N (g2Theta M N (Pi.single (a₁, a₂) 1)))) (b₁, b₂) ≠ 0 at h
    simp only [swapLin_apply, g2DiagD, diagEnd_apply] at h
    have hth : g2Theta M N (Pi.single (a₁, a₂) 1) (b₂, b₁) ≠ 0 := right_ne_zero_of_mul h
    unfold g2Theta g2ThetaBox at hth
    simp only [LinearMap.sum_apply, Finset.sum_apply] at hth
    obtain ⟨ν, _, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hth
    obtain ⟨h1, h2⟩ := g2ThetaTerm_wt M N ν a₁ b₂ a₂ b₁ hν
    change N.wt b₁ + M.wt b₂ = M.wt a₁ + N.wt a₂
    rw [h1, h2]; abel
  map_E i := by
    change g2Braiding M N ∘ₗ tensorActE M N i = tensorActE N M i ∘ₗ g2Braiding M N
    unfold g2Braiding
    have hsw : tensorActE N M i ∘ₗ swapLin =
        swapLin ∘ₗ (kronMap LinearMap.id (N.actE i) + kronMap (M.actE i) (N.opK i)) := by
      simp only [tensorActE_def, LinearMap.add_comp, LinearMap.comp_add, ← swapLin_comp_kronMap]
    have hth :
        g2Theta M N ∘ₗ tensorActE M N i =
        (kronMap (M.opKInv i) (N.actE i) + kronMap (M.actE i) LinearMap.id) ∘ₗ g2Theta M N := by
      have hc := comm_E1_g2Theta hv M N i
      simp only [tensorActE_def, LinearMap.comp_add, LinearMap.add_comp]
      rw [sub_eq_sub_iff_add_eq_add] at hc
      calc g2Theta M N ∘ₗ kronMap (M.actE i) LinearMap.id +
              g2Theta M N ∘ₗ kronMap (M.opK i) (N.actE i)
          = kronMap (M.actE i) LinearMap.id ∘ₗ g2Theta M N +
              kronMap (M.opKInv i) (N.actE i) ∘ₗ g2Theta M N := by
            rw [add_comm (g2Theta M N ∘ₗ _), ← hc]
        _ = _ := by rw [add_comm]
    calc (swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N) ∘ₗ tensorActE M N i
        = swapLin ∘ₗ g2DiagD M N ∘ₗ (g2Theta M N ∘ₗ tensorActE M N i) := by
          simp only [LinearMap.comp_assoc]
      _ = swapLin ∘ₗ (g2DiagD M N ∘ₗ (kronMap (M.opKInv i) (N.actE i) +
            kronMap (M.actE i) LinearMap.id)) ∘ₗ g2Theta M N := by
          rw [hth]; simp only [LinearMap.comp_assoc]
      _ = (swapLin ∘ₗ (kronMap LinearMap.id (N.actE i) + kronMap (M.actE i) (N.opK i))) ∘ₗ
            g2DiagD M N ∘ₗ g2Theta M N := by
          rw [← g2DiagD_conj_E M N i]; simp only [LinearMap.comp_assoc]
      _ = tensorActE N M i ∘ₗ (swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N) := by
          rw [← hsw]; simp only [LinearMap.comp_assoc]
  map_F i := by
    change g2Braiding M N ∘ₗ tensorActF M N i = tensorActF N M i ∘ₗ g2Braiding M N
    unfold g2Braiding
    have hsw : tensorActF N M i ∘ₗ swapLin =
        swapLin ∘ₗ (kronMap (M.opKInv i) (N.actF i) + kronMap (M.actF i) LinearMap.id) := by
      simp only [tensorActF_def, LinearMap.add_comp, LinearMap.comp_add, ← swapLin_comp_kronMap]
    have hth :
        g2Theta M N ∘ₗ tensorActF M N i =
        (kronMap LinearMap.id (N.actF i) + kronMap (M.actF i) (N.opK i)) ∘ₗ g2Theta M N := by
      have hc := comm_F2_g2Theta hv M N i
      simp only [tensorActF_def, LinearMap.comp_add, LinearMap.add_comp]
      rw [sub_eq_sub_iff_add_eq_add] at hc
      exact hc.symm
    calc (swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N) ∘ₗ tensorActF M N i
        = swapLin ∘ₗ g2DiagD M N ∘ₗ (g2Theta M N ∘ₗ tensorActF M N i) := by
          simp only [LinearMap.comp_assoc]
      _ = swapLin ∘ₗ (g2DiagD M N ∘ₗ (kronMap LinearMap.id (N.actF i) +
            kronMap (M.actF i) (N.opK i))) ∘ₗ g2Theta M N := by
          rw [hth]; simp only [LinearMap.comp_assoc]
      _ = (swapLin ∘ₗ
            (kronMap (M.opKInv i) (N.actF i) + kronMap (M.actF i) LinearMap.id)) ∘ₗ
            g2DiagD M N ∘ₗ g2Theta M N := by
          rw [← g2DiagD_conj_F M N i]; simp only [LinearMap.comp_assoc]
      _ = tensorActF N M i ∘ₗ (swapLin ∘ₗ g2DiagD M N ∘ₗ g2Theta M N) := by
          rw [← hsw]; simp only [LinearMap.comp_assoc]

end RMatrix

end G2Quantum

end CategoryTheory
