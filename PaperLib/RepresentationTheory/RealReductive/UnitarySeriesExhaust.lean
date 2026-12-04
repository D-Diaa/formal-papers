module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harish-Chandra Discrete Series Exhaustion on Real Indefinite Unitary Groups

This module develops Harish-Chandra's discrete-series parameter theory, formal degree product
formula, wave-packet differential identity-element limit formula, and complete discrete-spectrum
orthogonal exhaustion on real indefinite unitary groups $U(p, q)$ of rank $n = p + q \ge 2$.

For $G = U(p, q)$ preserving $J_{p, q}$, the diagonal torus $T \cong U(1)^{p+q}$ inside
$K = U(p) \times U(q)$ is an equal-rank compact Cartan subgroup with Weyl group
$W_K \cong S_p \times S_q$. Every regular weight $\lambda$ has a unique permutation in $W_K$
moving $\lambda$ into the strictly $K$-dominant chamber, and orienting the roots by
$\Delta^+(\lambda)$ yields $d(\pi_\lambda) = c_{p, q} \prod_{j < k} |\lambda_j - \lambda_k|$.
Applying $\varpi_G$ to an orbital wave packet on $\mathfrak{t}$ and passing to the punctured
regular limit at $0$ recovers the Plancherel trace at the identity and proves discrete-series
parameter uniqueness and exhaustion in $L^2_d(U(p, q))$.

## Main declarations

* `sigDiag`, `sigMatrix`, `IsIndefUnitary`, `ellipticTorus`, `sigMatrix_mul_self`,
  `sigMatrix_conjTranspose`, `ellipticTorus_zero`, `isIndefUnitary_torus`, `weylAct`,
  `weylAct_one`, `cartanPair`, `cartanPair_weylAct`, `IsCompactPerm`, `compactWeylSet`,
  `mem_compactWeylSet`, `card_compactWeylSet`: group $U(p, q)$, torus $T$, and $W_K(p, q)$.
* `IsRegularWeight`, `IsRegularCartan`, `IsKDominant`, `IsShiftedLattice`, `IsHarishChandra`,
  `isRegularWeight_iff`, `kDominant_perm_eq_one`, `existsUnique_kDom_perm`,
  `existsUnique_kDom_orbit`, `posRootPairs`, `orientedPosRoots`, `rootPairing`, `signedWeylProd`,
  `weylRootProd`, `chamberSign`, `formalDegree`, `chamberSign_mul_self`, `weylRootProd_weylAct`,
  `formalDegree_weylAct`, `orientedRoots_prod_eq`, `formalDegree_oriented_eq`,
  `formalDegree_pos_iff`, `formalDegree_smul`, `weylRootProd_nat_pos`: chambers & formal degrees.
* `planeWave`, `planeWave_zero`, `altWeylSum`, `orientedCharNum`, `orientedCharNum_weylAct`,
  `WavePacket`, `IsChamberPacket`, `orbitalWavePacket`, `packetIdentityVal`, `rootDir`,
  `dirDeriv`, `posRootList`, `weylDiffOp`, `weylDiffOp_planeWave`, `weylDiffOp_altWeylSum`,
  `weylDiffOp_orbitalPacket`, `not_regularCartan_zero`, `regularCartan_neBot`,
  `tendsto_regular_unique`, `tendsto_orbitalPacket_id`: wave packets and punctured regular limit.
* `coordLin`, `formalDegree_eq_zero_of_eq_coord`, `u21WallWeight`, `splitCartanWave`,
  `unequal_rank_not_l2`, `unequal_rank_gl4_not_l2`, `u21ReflWeight`, `u21_drop_kDom_nonunique`:
  ground realizations and sharpness counterexamples.

## Source correspondence

* Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of
  the characters*, Acta Mathematica 116 (1966), 1--111, Section 22, Theorem 16, pp. 105--111.
* Anthony W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
  Examples*, Princeton Mathematical Series 36, Princeton University Press, 1986, Chapter IX
  and Chapter XII, Theorem 12.21.
-/

namespace RepresentationTheory.RealReductive.UnitarySeriesExhaust

@[expose] public section


/-! ### Indefinite Unitary Group $U(p, q)$, Compact Torus, and Block Weyl Group $W_K$ -/
/-- Diagonal signature entries $(+1, \dots, +1, -1, \dots, -1)$ for $U(p, q)$. -/
def sigDiag (p q : ℕ) (j : Fin (p + q)) : ℂ := if j.1 < p then 1 else -1
/-- Diagonal Hermitian signature matrix $J_{p, q} = \mathrm{diag}(I_p, -I_q)$ for $U(p, q)$. -/
def sigMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := Matrix.diagonal (sigDiag p q)
/-- Matrix predicate $g^* J_{p, q} g = J_{p, q}$ characterizing membership in $U(p, q)$. -/
def IsIndefUnitary (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop :=
  g.conjTranspose * sigMatrix p q * g = sigMatrix p q
/-- Diagonal compact Cartan torus element $\exp(i H)$ parameterized by $H \in \mathbb{R}^n$. -/
noncomputable def ellipticTorus {n : ℕ} (H : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * (H j : ℂ)))
/-- The indefinite signature matrix $J_{p, q}$ is an involution: $J_{p, q}^2 = I_{p+q}$. -/
@[scoped simp]
theorem sigMatrix_mul_self (p q : ℕ) : sigMatrix p q * sigMatrix p q = 1 := by
  rw [sigMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext (fun i ↦ ?_))
  by_cases hi : i.1 < p
  · simp [sigDiag, hi]
  · simp [sigDiag, hi]
/-- The signature matrix $J_{p, q}$ is Hermitian: $J_{p, q}^* = J_{p, q}$. -/
@[scoped simp]
theorem sigMatrix_conjTranspose (p q : ℕ) : (sigMatrix p q).conjTranspose = sigMatrix p q := by
  rw [sigMatrix, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext (fun j ↦ ?_))
  by_cases hj : j.1 < p
  · simp [sigDiag, hj]
  · simp [sigDiag, hj]
/-- At the zero Cartan vector, the elliptic torus exponential equals the identity matrix. -/
@[scoped simp]
theorem ellipticTorus_zero (n : ℕ) : ellipticTorus (0 : Fin n → ℝ) = 1 := by
  simp [ellipticTorus, Matrix.diagonal_one]
private theorem star_exp_imag (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    show (starRingEnd ℂ) (Complex.I * (x : ℂ)) + Complex.I * (x : ℂ) = 0 by simp,
    Complex.exp_zero]
/-- Every torus matrix $\exp(i H)$ lies in $U(p, q) \cap U(p + q)$ ($\mathrm{rank}(G) = p + q$). -/
theorem isIndefUnitary_torus (p q : ℕ) (H : Fin (p + q) → ℝ) :
    IsIndefUnitary p q (ellipticTorus H) ∧
      ellipticTorus H ∈ Matrix.unitaryGroup (Fin (p + q)) ℂ := by
  refine ⟨?_, ?_⟩
  · unfold IsIndefUnitary ellipticTorus sigMatrix
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext (fun j ↦ ?_))
    simp only [Pi.star_apply]
    rw [show star (Complex.exp (Complex.I * (H j : ℂ))) * sigDiag p q j *
      Complex.exp (Complex.I * (H j : ℂ)) =
      (star (Complex.exp (Complex.I * (H j : ℂ))) * Complex.exp (Complex.I * (H j : ℂ))) *
      sigDiag p q j by ring, star_exp_imag (H j), one_mul]
  · rw [Matrix.mem_unitaryGroup_iff', ellipticTorus, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Pi.star_def,
      show (fun j : Fin (p + q) ↦ star (Complex.exp (Complex.I * (H j : ℂ))) *
        Complex.exp (Complex.I * (H j : ℂ))) = fun _ ↦ (1 : ℂ) from
        funext (fun j ↦ star_exp_imag (H j)), Matrix.diagonal_one]
/-- Left Weyl permutation action $(w \cdot \lambda)_j = \lambda_{w^{-1}(j)}$ on $\mathbb{R}^n$. -/
def weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) : Fin n → ℝ := fun j ↦ lam (w.symm j)
/-- Standard Euclidean pairing $\langle \lambda, H \rangle = \sum_j \lambda_j H_j$. -/
def cartanPair {n : ℕ} (lam H : Fin n → ℝ) : ℝ := ∑ j : Fin n, lam j * H j
/-- The identity permutation acts trivially on weights. -/
@[scoped simp]
theorem weylAct_one {n : ℕ} (lam : Fin n → ℝ) : weylAct (1 : Equiv.Perm (Fin n)) lam = lam := rfl
private theorem weylAct_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    weylAct (w₁ * w₂) lam = weylAct w₁ (weylAct w₂ lam) :=
  funext (fun j ↦ by simp [weylAct, Equiv.Perm.mul_def])
/-- Weyl invariance $\langle w \cdot \lambda, H \rangle = \langle \lambda, w^{-1} H \rangle$. -/
theorem cartanPair_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (lam H : Fin n → ℝ) :
    cartanPair (weylAct w lam) H = cartanPair lam (weylAct w.symm H) := by
  unfold cartanPair weylAct
  have h1 : (∑ j : Fin n, lam (w.symm j) * H j) =
      ∑ j : Fin n, lam (w.symm j) * H (w (w.symm j)) :=
    Finset.sum_congr rfl (fun j _ ↦ by rw [w.apply_symm_apply])
  rw [h1]
  simpa using (Equiv.sum_comp w.symm (fun k ↦ lam k * H (w k)))
/-- Predicate on $w \in S_{p+q}$ cutting out the block Weyl group $W_K \cong S_p \times S_q$. -/
def IsCompactPerm (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Prop :=
  ∀ j : Fin (p + q), (w j).1 < p ↔ j.1 < p
/-- Finite set of elements of the compact Weyl group $W_K(p, q) \cong S_p \times S_q$. -/
def compactWeylSet (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter (fun w ↦ ∀ j : Fin (p + q), (w j).1 < p ↔ j.1 < p)
/-- Membership in `compactWeylSet p q` is equivalent to `IsCompactPerm p q`. -/
@[scoped simp]
theorem mem_compactWeylSet {p q : ℕ} {w : Equiv.Perm (Fin (p + q))} :
    w ∈ compactWeylSet p q ↔ IsCompactPerm p q w := by simp [compactWeylSet, IsCompactPerm]
private theorem isCompactPerm_mul {p q : ℕ} {w₁ w₂ : Equiv.Perm (Fin (p + q))}
    (hw₁ : IsCompactPerm p q w₁) (hw₂ : IsCompactPerm p q w₂) : IsCompactPerm p q (w₁ * w₂) :=
  fun j ↦ (hw₁ (w₂ j)).trans (hw₂ j)
private theorem isCompactPerm_inv {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : IsCompactPerm p q w) : IsCompactPerm p q w.symm := fun j ↦ by
  simpa [Equiv.apply_symm_apply] using (hw (w.symm j)).symm
private def blockPermEmb (p q : ℕ) (uv : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom (Fin p) (Fin q) uv)
private theorem blockPermEmb_inj (p q : ℕ) : Function.Injective (blockPermEmb p q) :=
  fun _ _ heq ↦ Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongr.injective heq)
private theorem blockPermEmb_left (p q : ℕ) (uv : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (a : Fin p) : blockPermEmb p q uv (Fin.castAdd q a) = Fin.castAdd q (uv.1 a) := by
  rw [← finSumFinEquiv_apply_left, blockPermEmb]
  simp [Equiv.permCongr_apply, Equiv.Perm.sumCongrHom, finSumFinEquiv_apply_left]
private theorem blockPermEmb_right (p q : ℕ) (uv : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (b : Fin q) : blockPermEmb p q uv (Fin.natAdd p b) = Fin.natAdd p (uv.2 b) := by
  rw [← finSumFinEquiv_apply_right, blockPermEmb]
  simp [Equiv.permCongr_apply, Equiv.Perm.sumCongrHom, finSumFinEquiv_apply_right]
private theorem isCompactPerm_iff_emb {p q : ℕ} {w : Equiv.Perm (Fin (p + q))} :
    IsCompactPerm p q w ↔ ∃ uv, blockPermEmb p q uv = w := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · let σ : Equiv.Perm (Fin p ⊕ Fin q) := finSumFinEquiv.symm.permCongr w
    have hmaps : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      have ha : (w (finSumFinEquiv (Sum.inl a))).1 < p := by
        rw [hw]
        simp [finSumFinEquiv_apply_left, a.2]
      rcases s_eq : finSumFinEquiv.symm (w (finSumFinEquiv (Sum.inl a))) with a' | b'
      · exact ⟨a', by simpa [σ, Equiv.permCongr_apply] using s_eq.symm⟩
      · exfalso
        have heq := finSumFinEquiv.apply_symm_apply (w (finSumFinEquiv (Sum.inl a)))
        rw [s_eq, finSumFinEquiv_apply_right] at heq
        rw [← heq] at ha
        simp at ha
    obtain ⟨uv, huv⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    refine ⟨uv, Equiv.ext (fun j ↦ ?_)⟩
    dsimp [blockPermEmb]
    rw [huv]
    simp [σ, Equiv.permCongr_apply]
  · rintro ⟨uv, rfl⟩ j
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective j
    · rw [finSumFinEquiv_apply_left, blockPermEmb_left]
      simp [a.2, (uv.1 a).2]
    · rw [finSumFinEquiv_apply_right, blockPermEmb_right]
      simp
/-- The compact Weyl group $W_K(p, q)$ has exact cardinality $|S_p \times S_q| = p! \, q!$. -/
theorem card_compactWeylSet (p q : ℕ) :
    (compactWeylSet p q).card = p.factorial * q.factorial := by
  rw [← Finset.card_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))))
      (fun uv _ ↦ blockPermEmb p q uv)
      (fun uv _ ↦ mem_compactWeylSet.mpr (isCompactPerm_iff_emb.mpr ⟨uv, rfl⟩))
      (fun _ _ _ _ h ↦ blockPermEmb_inj p q h)
      (fun w hw ↦ by
        obtain ⟨uv, rfl⟩ := isCompactPerm_iff_emb.mp (mem_compactWeylSet.mp hw)
        exact ⟨uv, Finset.mem_univ uv, rfl⟩),
    Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fin]

/-! ### Regular $K$-Dominant Harish-Chandra Parameters & Formal Degree Formula -/
/-- Strict regularity of a weight $\lambda$: $\lambda_j \ne \lambda_k$ for $j \ne k$. -/
def IsRegularWeight {n : ℕ} (lam : Fin n → ℝ) : Prop := ∀ j k : Fin n, j ≠ k → lam j ≠ lam k
/-- Strict regularity of a Cartan vector $H$: $H_j \ne H_k$ for $j \ne k$. -/
def IsRegularCartan {n : ℕ} (H : Fin n → ℝ) : Prop := ∀ j k : Fin n, j ≠ k → H j ≠ H k
/-- Strict $K$-dominance of a weight $\lambda$ for $U(p, q)$ within both signature blocks. -/
def IsKDominant (p q : ℕ) (lam : Fin (p + q) → ℝ) : Prop :=
  (∀ a b : Fin (p + q), a.1 < b.1 → b.1 < p → lam b < lam a) ∧
    (∀ a b : Fin (p + q), p ≤ a.1 → a.1 < b.1 → lam b < lam a)
/-- Shifted Harish-Chandra weight lattice condition $\lambda_j \in \mathbb{Z} + \frac{n - 1}{2}$. -/
def IsShiftedLattice {n : ℕ} (lam : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, ∃ m : ℤ, 2 * lam j = 2 * (m : ℝ) + (n : ℝ) - 1
/-- Complete Harish-Chandra discrete-series parameter condition for $U(p, q)$. -/
def IsHarishChandra (p q : ℕ) (lam : Fin (p + q) → ℝ) : Prop :=
  IsRegularWeight lam ∧ IsKDominant p q lam ∧ IsShiftedLattice lam
/-- Weight regularity is equivalent to coordinate injectivity `Function.Injective lam`. -/
theorem isRegularWeight_iff {n : ℕ} {lam : Fin n → ℝ} :
    IsRegularWeight lam ↔ Function.Injective lam :=
  ⟨fun h _ _ hjk ↦ by_contra (fun hne ↦ h _ _ hne hjk), fun hinj _ _ hne hjk ↦ hne (hinj hjk)⟩
private theorem isRegularWeight_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}
    (hlam : IsRegularWeight lam) : IsRegularWeight (weylAct w lam) :=
  isRegularWeight_iff.mpr ((isRegularWeight_iff.mp hlam).comp w.symm.injective)
private theorem isShiftedLattice_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}
    (hlam : IsShiftedLattice lam) : IsShiftedLattice (weylAct w lam) := fun j ↦ hlam (w.symm j)
private theorem kDom_iff_strictMono {p q : ℕ} {mu : Fin (p + q) → ℝ} :
    IsKDominant p q mu ↔
      StrictMono (fun a : Fin p ↦ -mu (Fin.castAdd q a)) ∧
        StrictMono (fun b : Fin q ↦ -mu (Fin.natAdd p b)) := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a b hab ↦ neg_lt_neg (h₁ _ _ hab b.2), fun a b hab ↦
    neg_lt_neg (h₂ (Fin.natAdd p a) (Fin.natAdd p b) (by simp) (by simpa using hab))⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a b hab hbp ↦ ?_, fun a b hap hab ↦ ?_⟩⟩
  · exact neg_lt_neg_iff.mp (h₁ (show (⟨a.1, lt_trans hab hbp⟩ : Fin p) < ⟨b.1, hbp⟩ from hab))
  · obtain ⟨a' | a', rfl⟩ := finSumFinEquiv.surjective a
    · exfalso
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hap
      exact not_lt_of_ge hap a'.2
    · obtain ⟨b' | b', rfl⟩ := finSumFinEquiv.surjective b
      · exfalso
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
          Fin.val_natAdd] at hab
        omega
      · simp only [finSumFinEquiv_apply_right] at hab ⊢
        have hlt : a' < b' := by
          simp only [Fin.lt_def, Fin.val_natAdd] at hab ⊢
          omega
        exact neg_lt_neg_iff.mp (h₂ hlt)
private theorem emb_symm_left (p q : ℕ) (uv : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (a : Fin p) : (blockPermEmb p q uv).symm (Fin.castAdd q a) = Fin.castAdd q (uv.1.symm a) :=
  (blockPermEmb p q uv).injective (by simp [blockPermEmb_left])
private theorem emb_symm_right (p q : ℕ) (uv : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (b : Fin q) : (blockPermEmb p q uv).symm (Fin.natAdd p b) = Fin.natAdd p (uv.2.symm b) :=
  (blockPermEmb p q uv).injective (by simp [blockPermEmb_right])
/-- If both $\mu$ and $w \cdot \mu$ are $K$-dominant for $w \in W_K(p, q)$, then $w = 1$. -/
theorem kDominant_perm_eq_one {p q : ℕ} {mu : Fin (p + q) → ℝ}
    {w : Equiv.Perm (Fin (p + q))} (hw : IsCompactPerm p q w)
    (hmu : IsKDominant p q mu) (hwmu : IsKDominant p q (weylAct w mu)) : w = 1 := by
  obtain ⟨uv, rfl⟩ := isCompactPerm_iff_emb.mp hw
  obtain ⟨hm₁, hm₂⟩ := kDom_iff_strictMono.mp hmu
  obtain ⟨hw₁, hw₂⟩ := kDom_iff_strictMono.mp hwmu
  let f₁ : Fin p → ℝ := fun a ↦ -mu (Fin.castAdd q a)
  let f₂ : Fin q → ℝ := fun b ↦ -mu (Fin.natAdd p b)
  have heq₁ : f₁ ∘ uv.1.symm = f₁ ∘ (1 : Equiv.Perm (Fin p)) :=
    Tuple.unique_monotone (fun a b hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl)
      (fun hlt ↦ le_of_lt (by simpa [f₁, weylAct, emb_symm_left] using hw₁ hlt))) hm₁.monotone
  have heq₂ : f₂ ∘ uv.2.symm = f₂ ∘ (1 : Equiv.Perm (Fin q)) :=
    Tuple.unique_monotone (fun a b hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl)
      (fun hlt ↦ le_of_lt (by simpa [f₂, weylAct, emb_symm_right] using hw₂ hlt))) hm₂.monotone
  have huv : uv = 1 := Prod.ext
    (Equiv.ext (fun a ↦ ((uv.1.symm_apply_apply a).symm.trans
      (hm₁.injective (congrFun heq₁ (uv.1 a)))).symm))
    (Equiv.ext (fun b ↦ ((uv.2.symm_apply_apply b).symm.trans
      (hm₂.injective (congrFun heq₂ (uv.2 b)))).symm))
  rw [huv]
  refine Equiv.ext (fun j ↦ ?_)
  obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective j
  · simp [finSumFinEquiv_apply_left, blockPermEmb_left]
  · simp [finSumFinEquiv_apply_right, blockPermEmb_right]
/-- Unique $w \in W_K(p, q)$ moving a regular weight $\lambda$ into the $K$-dominant chamber. -/
theorem existsUnique_kDom_perm {p q : ℕ} {lam : Fin (p + q) → ℝ} (hreg : IsRegularWeight lam) :
    ∃! w : Equiv.Perm (Fin (p + q)),
      IsCompactPerm p q w ∧ IsKDominant p q (weylAct w lam) := by
  have hinj := isRegularWeight_iff.mp hreg
  let f₁ : Fin p → ℝ := fun a ↦ -lam (Fin.castAdd q a)
  let f₂ : Fin q → ℝ := fun b ↦ -lam (Fin.natAdd p b)
  let u := blockPermEmb p q ((Tuple.sort f₁).symm, (Tuple.sort f₂).symm)
  have hu_comp : IsCompactPerm p q u := isCompactPerm_iff_emb.mpr ⟨_, rfl⟩
  have hu_dom : IsKDominant p q (weylAct u lam) := by
    rw [kDom_iff_strictMono]
    have hinj₁ : Function.Injective (f₁ ∘ Tuple.sort f₁) :=
      (neg_injective.comp (hinj.comp (Fin.castAdd_injective p q))).comp (Tuple.sort f₁).injective
    have hinj₂ : Function.Injective (f₂ ∘ Tuple.sort f₂) :=
      (neg_injective.comp (hinj.comp (Fin.natAdd_injective q p))).comp (Tuple.sort f₂).injective
    refine ⟨?_, ?_⟩
    · convert (Tuple.monotone_sort f₁).strictMono_of_injective hinj₁ using 1
      exact funext (fun a ↦ by simp [u, f₁, weylAct, emb_symm_left])
    · convert (Tuple.monotone_sort f₂).strictMono_of_injective hinj₂ using 1
      exact funext (fun b ↦ by simp [u, f₂, weylAct, emb_symm_right])
  refine ⟨u, ⟨hu_comp, hu_dom⟩, fun w ⟨hw_comp, hw_dom⟩ ↦ ?_⟩
  have hrel : weylAct (w * u.symm) (weylAct u lam) = weylAct w lam := by
    rw [← weylAct_mul, mul_assoc]
    change weylAct (w * (u⁻¹ * u)) lam = weylAct w lam
    rw [inv_mul_cancel, mul_one]
  have hone : w * u.symm = 1 := kDominant_perm_eq_one
    (isCompactPerm_mul hw_comp (isCompactPerm_inv hu_comp)) hu_dom (hrel ▸ hw_dom)
  calc
    w = (w * u.symm) * u := by
      change w = (w * u⁻¹) * u
      rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = u := by rw [hone, one_mul]
/-- Every regular $W_K(p, q)$-orbit contains a unique strictly $K$-dominant representative. -/
theorem existsUnique_kDom_orbit {p q : ℕ} {lam : Fin (p + q) → ℝ} (hreg : IsRegularWeight lam) :
    ∃! mu : Fin (p + q) → ℝ,
      (∃ w : Equiv.Perm (Fin (p + q)), IsCompactPerm p q w ∧ weylAct w lam = mu) ∧
        IsKDominant p q mu := by
  obtain ⟨u, ⟨hu_comp, hu_dom⟩, hu_uniq⟩ := existsUnique_kDom_perm (p := p) (q := q) hreg
  refine ⟨weylAct u lam, ⟨⟨u, hu_comp, rfl⟩, hu_dom⟩, ?_⟩
  rintro mu ⟨⟨w, hw_comp, rfl⟩, hw_dom⟩
  rw [hu_uniq w ⟨hw_comp, hw_dom⟩]
/-- Standard ordered positive root index pairs $\{(j, k) \mid 0 \le j < k < n\}$. -/
def posRootPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun jk ↦ jk.1 < jk.2)
/-- Oriented positive roots $\Delta^+(\lambda) = \{(j, k) \mid \lambda_k < \lambda_j\}$. -/
noncomputable def orientedPosRoots {n : ℕ} (lam : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun jk ↦ lam jk.2 < lam jk.1)
/-- Root pairing $\langle \lambda, e_j - e_k \rangle = \lambda_j - \lambda_k$ on $(j, k)$. -/
def rootPairing {n : ℕ} (lam : Fin n → ℝ) (α : Fin n × Fin n) : ℝ := lam α.1 - lam α.2
/-- Signed Weyl denominator polynomial $\prod_{0 \le j < k < n} (\lambda_j - \lambda_k)$. -/
def signedWeylProd {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∏ jk ∈ posRootPairs n, (lam jk.1 - lam jk.2)
/-- Absolute Weyl root pairing product $\prod_{0 \le j < k < n} |\lambda_j - \lambda_k|$. -/
def weylRootProd {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∏ jk ∈ posRootPairs n, |lam jk.1 - lam jk.2|
/-- Chamber orientation sign $\varepsilon(\lambda) \in \{\pm 1\}$ on positive root pairs. -/
noncomputable def chamberSign {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∏ jk ∈ posRootPairs n, if lam jk.2 ≤ lam jk.1 then (1 : ℝ) else (-1 : ℝ)
/-- Harish-Chandra formal degree $c_{p, q} \prod_{j < k} |\lambda_j - \lambda_k|$. -/
def formalDegree {n : ℕ} (c : ℝ) (lam : Fin n → ℝ) : ℝ := c * weylRootProd lam
private theorem signedWeylProd_eq_det {n : ℕ} (lam : Fin n → ℝ) :
    signedWeylProd lam = (Matrix.vandermonde (fun i ↦ -lam i)).det := by
  rw [Matrix.det_vandermonde]
  unfold signedWeylProd posRootPairs
  rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-lam j - -lam i)) =
      ∏ jk ∈ (Finset.univ : Finset (Fin n)).sigma (fun i ↦ Finset.Ioi i),
        (lam jk.1 - lam jk.2) by
    rw [Finset.prod_sigma]
    exact Finset.prod_congr rfl (fun _ _ ↦ Finset.prod_congr rfl (fun _ _ ↦ by ring))]
  refine Finset.prod_bij' (fun jk _ ↦ ⟨jk.1, jk.2⟩) (fun ab _ ↦ (ab.1, ab.2)) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro jk hjk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk
    simp [hjk]
  · intro ab hab
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hab
    simp [hab]
private theorem units_int_sq_one (z : ℤˣ) : ((z : ℤ) : ℝ) * ((z : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or z with h | h
  · simp [h]
  · simp [h]
private theorem units_int_complex_sq_one (z : ℤˣ) : ((z : ℤ) : ℂ) * ((z : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or z with h | h
  · simp [h]
  · simp [h]
private theorem signedWeylProd_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    signedWeylProd (weylAct w lam) = ((Equiv.Perm.sign w : ℤ) : ℝ) * signedWeylProd lam := by
  rw [signedWeylProd_eq_det, signedWeylProd_eq_det]
  have hsub : Matrix.vandermonde (fun i ↦ -weylAct w lam i) =
      (Matrix.vandermonde (fun i ↦ -lam i)).submatrix w.symm id :=
    Matrix.ext (fun i j ↦ by simp [Matrix.vandermonde, weylAct])
  have hsign : Equiv.Perm.sign w.symm = Equiv.Perm.sign w := Equiv.Perm.sign_inv w
  rw [hsub, Matrix.det_permute, hsign]
private theorem chamberSign_mul_signed {n : ℕ} (lam : Fin n → ℝ) :
    chamberSign lam * signedWeylProd lam = weylRootProd lam := by
  unfold chamberSign signedWeylProd weylRootProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun jk _ ↦ ?_)
  by_cases hle : lam jk.2 ≤ lam jk.1
  · simp [hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  · simp only [hle, ↓reduceIte]
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]
    ring
/-- The chamber sign satisfies $\varepsilon(\lambda)^2 = 1$ for every weight $\lambda$. -/
@[scoped simp]
theorem chamberSign_mul_self {n : ℕ} (lam : Fin n → ℝ) :
    chamberSign lam * chamberSign lam = 1 := by
  unfold chamberSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun jk _ ↦ ?_)
  split_ifs
  · ring
  · ring
/-- Full Weyl group invariance of $\prod_{j < k} |\lambda_j - \lambda_k|$. -/
theorem weylRootProd_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    weylRootProd (weylAct w lam) = weylRootProd lam := by
  have hnn : ∀ mu : Fin n → ℝ, 0 ≤ weylRootProd mu :=
    fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ abs_nonneg _)
  have habs_s : |((Equiv.Perm.sign w : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h
    · simp [h]
    · simp [h]
  have habs_c : ∀ mu : Fin n → ℝ, |chamberSign mu| = 1 := fun mu ↦ by
    have hsq : |chamberSign mu| * |chamberSign mu| = 1 := by
      rw [← abs_mul, chamberSign_mul_self, abs_one]
    nlinarith [abs_nonneg (chamberSign mu)]
  calc
    weylRootProd (weylAct w lam) =
        |chamberSign (weylAct w lam)| * |signedWeylProd (weylAct w lam)| := by
      rw [← abs_mul, chamberSign_mul_signed, abs_of_nonneg (hnn _)]
    _ = |((Equiv.Perm.sign w : ℤ) : ℝ)| * |signedWeylProd lam| := by
      rw [habs_c, one_mul, signedWeylProd_weylAct, abs_mul]
    _ = |chamberSign lam * signedWeylProd lam| := by rw [habs_s, ← habs_c lam, abs_mul]
    _ = weylRootProd lam := by rw [chamberSign_mul_signed, abs_of_nonneg (hnn _)]
/-- Harish-Chandra's formal degree is invariant under the Weyl group (and hence $W_K$). -/
theorem formalDegree_weylAct {n : ℕ} (c : ℝ) (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    formalDegree c (weylAct w lam) = formalDegree c lam := by
  simp [formalDegree, weylRootProd_weylAct]
private theorem chamberSign_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}
    (hreg : IsRegularWeight lam) :
    chamberSign (weylAct w lam) = ((Equiv.Perm.sign w : ℤ) : ℝ) * chamberSign lam := by
  have hne : signedWeylProd lam ≠ 0 := by
    rw [signedWeylProd_eq_det, Matrix.det_vandermonde_ne_zero_iff]
    exact fun _ _ hjk ↦ (isRegularWeight_iff.mp hreg) (neg_injective hjk)
  have heq := mul_right_cancel₀ hne (by
    rw [mul_assoc, ← signedWeylProd_weylAct, chamberSign_mul_signed,
      weylRootProd_weylAct, chamberSign_mul_signed] :
    (chamberSign (weylAct w lam) * ((Equiv.Perm.sign w : ℤ) : ℝ)) * signedWeylProd lam =
      chamberSign lam * signedWeylProd lam)
  calc
    chamberSign (weylAct w lam) = (chamberSign (weylAct w lam) *
        ((Equiv.Perm.sign w : ℤ) : ℝ)) * ((Equiv.Perm.sign w : ℤ) : ℝ) := by
      rw [mul_assoc, units_int_sq_one, mul_one]
    _ = ((Equiv.Perm.sign w : ℤ) : ℝ) * chamberSign lam := by rw [heq, mul_comm]
/-- Root pairing product over $\Delta^+(\lambda)$ equals `weylRootProd`. -/
theorem orientedRoots_prod_eq {n : ℕ} {lam : Fin n → ℝ} (hreg : IsRegularWeight lam) :
    (∏ α ∈ orientedPosRoots lam, rootPairing lam α) = weylRootProd lam := by
  unfold weylRootProd
  symm
  refine Finset.prod_bij'
    (fun jk _ ↦ if lam jk.2 < lam jk.1 then jk else (jk.2, jk.1))
    (fun α _ ↦ if α.1 < α.2 then α else (α.2, α.1)) ?_ ?_ ?_ ?_ ?_
  · intro jk hjk
    simp only [posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
    by_cases hlt : lam jk.2 < lam jk.1
    · simp [orientedPosRoots, hlt]
    · have hgt := lt_of_le_of_ne (le_of_not_gt hlt) (hreg jk.1 jk.2 (ne_of_lt hjk))
      simp [orientedPosRoots, hlt, hgt]
  · intro α hα
    simp only [orientedPosRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    rcases lt_or_gt_of_ne (fun heq ↦ lt_irrefl _ (heq ▸ hα) : α.1 ≠ α.2) with hlt | hgt
    · simp [posRootPairs, hlt]
    · simp [posRootPairs, not_lt_of_gt hgt, hgt]
  · intro jk hjk
    simp only [posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
    by_cases hlt : lam jk.2 < lam jk.1
    · simp [hlt, hjk]
    · simp [hlt, not_lt_of_gt hjk]
  · intro α hα
    simp only [orientedPosRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    by_cases hlt : α.1 < α.2
    · simp [hlt, hα]
    · simp [hlt, not_lt_of_gt hα]
  · intro jk hjk
    simp only [posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
    by_cases hlt : lam jk.2 < lam jk.1
    · simp [hlt, rootPairing, abs_of_pos (sub_pos.mpr hlt)]
    · have hgt := lt_of_le_of_ne (le_of_not_gt hlt) (hreg jk.1 jk.2 (ne_of_lt hjk))
      simp only [hlt, ↓reduceIte, rootPairing]
      rw [abs_sub_comm]
      exact abs_of_pos (sub_pos.mpr hgt)
/-- Oriented root-product formula for `formalDegree` on regular weights. -/
theorem formalDegree_oriented_eq {n : ℕ} (c : ℝ) {lam : Fin n → ℝ} (hreg : IsRegularWeight lam) :
    formalDegree c lam = c * ∏ α ∈ orientedPosRoots lam, rootPairing lam α := by
  rw [orientedRoots_prod_eq hreg, formalDegree]
/-- For $c > 0$, $d(\pi_\lambda) > 0$ holds if and only if $\lambda$ is regular. -/
theorem formalDegree_pos_iff {n : ℕ} {c : ℝ} (hc : 0 < c) (lam : Fin n → ℝ) :
    0 < formalDegree c lam ↔ IsRegularWeight lam := by
  unfold formalDegree weylRootProd
  refine ⟨fun hpos j k hne heq ↦ ?_, fun hreg ↦ mul_pos hc (Finset.prod_pos (fun jk hjk ↦ ?_))⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz := Finset.prod_eq_zero (by simp [posRootPairs, hlt] : (j, k) ∈ posRootPairs n)
        (f := fun jk ↦ |lam jk.1 - lam jk.2|) (by simp [heq])
      linarith [mul_zero c ▸ hz ▸ hpos]
    · have hz := Finset.prod_eq_zero (by simp [posRootPairs, hgt] : (k, j) ∈ posRootPairs n)
        (f := fun jk ↦ |lam jk.1 - lam jk.2|) (by simp [heq])
      linarith [mul_zero c ▸ hz ▸ hpos]
  · simp only [posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
    exact abs_pos.mpr (sub_ne_zero.mpr (hreg jk.1 jk.2 (ne_of_lt hjk)))
/-- Scaling homogeneity of `formalDegree` under nonnegative weight dilation $r \cdot \lambda$. -/
theorem formalDegree_smul {n : ℕ} (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (lam : Fin n → ℝ) :
    formalDegree c (r • lam) = r ^ (posRootPairs n).card * formalDegree c lam := by
  unfold formalDegree weylRootProd
  rw [Finset.prod_congr rfl (fun jk _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hr] :
    ∀ jk ∈ posRootPairs n, |(r • lam) jk.1 - (r • lam) jk.2| = r * |lam jk.1 - lam jk.2|),
    Finset.prod_mul_distrib, Finset.prod_const]
  ring
/-- Integrality and lower bound $\ge 1$ of `weylRootProd` on regular shifted-lattice weights. -/
theorem weylRootProd_nat_pos {n : ℕ} {lam : Fin n → ℝ}
    (hreg : IsRegularWeight lam) (hlat : IsShiftedLattice lam) :
    ∃ k : ℕ, 1 ≤ k ∧ weylRootProd lam = (k : ℝ) := by
  have hint : ∀ jk : Fin n × Fin n,
      ∃ d : ℕ, jk ∈ posRootPairs n → 1 ≤ d ∧ |lam jk.1 - lam jk.2| = (d : ℝ) := fun jk ↦ by
    by_cases hjk : jk ∈ posRootPairs n
    · simp only [posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
      obtain ⟨m₁, hm₁⟩ := hlat jk.1
      obtain ⟨m₂, hm₂⟩ := hlat jk.2
      have hdiff : lam jk.1 - lam jk.2 = ((m₁ - m₂ : ℤ) : ℝ) := by
        push_cast
        linarith
      have hne : m₁ - m₂ ≠ 0 := fun hz ↦
        hreg jk.1 jk.2 (ne_of_lt hjk) (sub_eq_zero.mp (by simp [hdiff, hz]))
      refine ⟨(m₁ - m₂).natAbs,
        fun _ ↦ ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne), ?_⟩⟩
      rw [hdiff, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    · exact ⟨1, fun h ↦ absurd h hjk⟩
  classical
  choose d hd using hint
  refine ⟨∏ jk ∈ posRootPairs n, d jk, Finset.one_le_prod (fun jk hjk ↦ (hd jk hjk).1), ?_⟩
  rw [weylRootProd, Nat.cast_prod]
  exact Finset.prod_congr rfl (fun jk hjk ↦ (hd jk hjk).2)

/-! ### Harish-Chandra Wave-Packet Transform & Punctured Regular Limit at the Identity -/
/-- Complex exponential plane wave $e^{i \langle \mu, H \rangle}$ on $\mathfrak{t}$. -/
noncomputable def planeWave {n : ℕ} (mu H : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * (cartanPair mu H : ℂ))
/-- Alternating compact-Weyl sum over $w \in W_K(p, q)$ on $\mathfrak{t}$. -/
noncomputable def altWeylSum (p q : ℕ) (lam H : Fin (p + q) → ℝ) : ℂ :=
  ∑ w ∈ compactWeylSet p q, ((Equiv.Perm.sign w : ℤ) : ℂ) * planeWave (weylAct w lam) H
/-- Chamber-oriented Harish-Chandra character numerator on $\mathfrak{t}$. -/
noncomputable def orientedCharNum (p q : ℕ) (lam H : Fin (p + q) → ℝ) : ℂ :=
  (chamberSign lam : ℂ) * altWeylSum p q lam H
/-- Finite Harish-Chandra spectral wave packet on $U(p, q)$. -/
structure WavePacket (p q : ℕ) where
  /-- Positive Haar Plancherel constant $c_{p, q}$ scaling formal degrees. -/
  haarScale : ℝ
  /-- Finite support of Harish-Chandra weight parameters $\lambda \in \mathfrak{t}^*$. -/
  support : Finset (Fin (p + q) → ℝ)
  /-- Complex spectral wave-packet amplitude $a(\lambda)$ at each weight parameter. -/
  specCoeff : (Fin (p + q) → ℝ) → ℂ
/-- Chamber-admissibility of a wave packet: positive Haar scale and Harish-Chandra support. -/
def IsChamberPacket {p q : ℕ} (pkt : WavePacket p q) : Prop :=
  0 < pkt.haarScale ∧ ∀ lam ∈ pkt.support, IsHarishChandra p q lam
/-- Harish-Chandra invariant orbital wave-packet function $F_f^T(H)$ on $\mathfrak{t}$. -/
noncomputable def orbitalWavePacket {p q : ℕ} (pkt : WavePacket p q) (H : Fin (p + q) → ℝ) : ℂ :=
  (pkt.haarScale : ℂ) * ∑ lam ∈ pkt.support,
    pkt.specCoeff lam * ((-Complex.I) ^ (posRootPairs (p + q)).card * orientedCharNum p q lam H)
/-- Plancherel wave-packet evaluation $f(1) = \sum_\lambda d(\pi_\lambda) \, a(\lambda)$. -/
def packetIdentityVal {p q : ℕ} (pkt : WavePacket p q) : ℂ :=
  ∑ lam ∈ pkt.support, (formalDegree pkt.haarScale lam : ℂ) * pkt.specCoeff lam
/-- At $H = 0$, every plane wave evaluates to $1$. -/
@[scoped simp]
theorem planeWave_zero {n : ℕ} (mu : Fin n → ℝ) : planeWave mu 0 = 1 := by
  simp [planeWave, cartanPair]
/-- The oriented character numerator is $W_K$-invariant on regular weights. -/
theorem orientedCharNum_weylAct {p q : ℕ} {w : Equiv.Perm (Fin (p + q))}
    (hw : IsCompactPerm p q w) {lam : Fin (p + q) → ℝ} (hreg : IsRegularWeight lam)
    (H : Fin (p + q) → ℝ) :
    orientedCharNum p q (weylAct w lam) H = orientedCharNum p q lam H := by
  unfold orientedCharNum
  rw [chamberSign_weylAct w hreg]
  have halt : altWeylSum p q (weylAct w lam) H =
      ((Equiv.Perm.sign w : ℤ) : ℂ) * altWeylSum p q lam H := by
    unfold altWeylSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun u _ ↦ u * w) (fun v _ ↦ v * w.symm)
      (fun _ hu ↦ mem_compactWeylSet.mpr (isCompactPerm_mul (mem_compactWeylSet.mp hu) hw))
      (fun _ hv ↦ mem_compactWeylSet.mpr
        (isCompactPerm_mul (mem_compactWeylSet.mp hv) (isCompactPerm_inv hw)))
      (fun u _ ↦ mul_inv_cancel_right u w) (fun v _ ↦ inv_mul_cancel_right v w) (fun u _ ↦ ?_)
    rw [← weylAct_mul, map_mul]
    push_cast
    rw [show ((Equiv.Perm.sign w : ℤ) : ℂ) * (((Equiv.Perm.sign u : ℤ) : ℂ) *
        ((Equiv.Perm.sign w : ℤ) : ℂ) * planeWave (weylAct (u * w) lam) H) =
        (((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign w : ℤ) : ℂ)) *
        (((Equiv.Perm.sign u : ℤ) : ℂ) * planeWave (weylAct (u * w) lam) H) by ring,
      units_int_complex_sq_one, one_mul]
  rw [halt]
  push_cast
  rw [show (((Equiv.Perm.sign w : ℤ) : ℂ) * (chamberSign lam : ℂ)) *
      (((Equiv.Perm.sign w : ℤ) : ℂ) * altWeylSum p q lam H) =
      (((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign w : ℤ) : ℂ)) *
      ((chamberSign lam : ℂ) * altWeylSum p q lam H) by ring,
    units_int_complex_sq_one, one_mul]
/-- Coroot direction vector $e_j - e_k \in \mathfrak{t} = \mathbb{R}^n$ for indices $j, k$. -/
def rootDir {n : ℕ} (j k : Fin n) : Fin n → ℝ :=
  fun m ↦ (if m = j then 1 else 0) - (if m = k then 1 else 0)
/-- Real directional derivative operator $(D_v \Phi)(H) = \frac{d}{dt}\big|_{t=0} \Phi(H + t v)$. -/
noncomputable def dirDeriv {n : ℕ} (v : Fin n → ℝ) (Φ : (Fin n → ℝ) → ℂ) (H : Fin n → ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ Φ (H + t • v)) 0
/-- Canonical duplicate-free list of positive root index pairs $\{(j, k) \mid j < k\}$. -/
def posRootList (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange (n * n)).map finProdFinEquiv.symm).filter (fun jk ↦ decide (jk.1 < jk.2))
/-- Weyl differential operator $\varpi_G = \prod_{j < k} (\partial_{H_j} - \partial_{H_k})$. -/
noncomputable def weylDiffOp {n : ℕ} (Φ : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  (posRootList n).foldr (fun jk Ψ ↦ dirDeriv (rootDir jk.1 jk.2) Ψ) Φ
private theorem hasDerivAt_planeWave {n : ℕ} (mu H v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ planeWave mu (H + t • v))
      ((Complex.I * (cartanPair mu v : ℂ)) * planeWave mu H) 0 := by
  have hlin : ∀ t : ℝ, planeWave mu (H + t • v) =
      Complex.exp (Complex.I * (cartanPair mu H : ℂ) +
        (t : ℂ) * (Complex.I * (cartanPair mu v : ℂ))) := fun t ↦ by
    unfold planeWave
    congr 1
    have hp : cartanPair mu (H + t • v) = cartanPair mu H + t * cartanPair mu v := by
      unfold cartanPair
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hp]
    push_cast
    ring
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hmul := ht.mul_const (Complex.I * (cartanPair mu v : ℂ))
  rw [one_mul] at hmul
  have hexp := (hmul.const_add (Complex.I * (cartanPair mu H : ℂ))).cexp
  rw [show Complex.exp (Complex.I * (cartanPair mu H : ℂ) +
      ((0 : ℝ) : ℂ) * (Complex.I * (cartanPair mu v : ℂ))) *
      (Complex.I * (cartanPair mu v : ℂ)) =
      (Complex.I * (cartanPair mu v : ℂ)) * planeWave mu H by simp [planeWave, mul_comm]] at hexp
  exact hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall hlin)
private theorem foldr_dirDeriv_sum {n : ℕ} {ι : Type*} (M : Finset ι)
    (c : ι → ℂ) (mu : ι → Fin n → ℝ) (L : List (Fin n × Fin n)) (H : Fin n → ℝ) :
    L.foldr (fun jk Ψ ↦ dirDeriv (rootDir jk.1 jk.2) Ψ)
        (fun x ↦ ∑ m ∈ M, c m * planeWave (mu m) x) H =
      ∑ m ∈ M, c m *
        (L.map (fun jk ↦ Complex.I * (((mu m jk.1 - mu m jk.2 : ℝ) : ℂ)))).prod *
        planeWave (mu m) H := by
  induction L generalizing H with
  | nil => simp
  | cons jk rest ih =>
    simp only [List.foldr_cons, funext ih, dirDeriv]
    have hsum := HasDerivAt.fun_sum (u := M) (x := (0 : ℝ)) (fun m _ ↦
      (hasDerivAt_planeWave (mu m) H (rootDir jk.1 jk.2)).const_mul
        (c m * (rest.map (fun ab ↦ Complex.I * (((mu m ab.1 - mu m ab.2 : ℝ) : ℂ)))).prod))
    rw [hsum.deriv]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [show cartanPair (mu m) (rootDir jk.1 jk.2) = mu m jk.1 - mu m jk.2 by
      simp [cartanPair, rootDir, mul_sub, Finset.sum_sub_distrib]]
    simp only [List.map_cons, List.prod_cons]
    ring
private theorem posRootList_prod_eq {n : ℕ} (g : Fin n × Fin n → ℂ) :
    ((posRootList n).map g).prod = ∏ jk ∈ posRootPairs n, g jk := by
  have hnodup : (posRootList n).Nodup :=
    List.Nodup.filter _ ((List.nodup_finRange (n * n)).map finProdFinEquiv.symm.injective)
  have hto : (posRootList n).toFinset = posRootPairs n := by
    ext jk
    simp only [posRootList, List.mem_toFinset, List.mem_filter, List.mem_map,
      decide_eq_true_eq, posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun hlt ↦
      ⟨⟨finProdFinEquiv jk, List.mem_finRange _, finProdFinEquiv.symm_apply_apply jk⟩, hlt⟩⟩
  rw [← hto, List.prod_toFinset _ hnodup]
private theorem prod_imag_diff_eq {n : ℕ} (mu : Fin n → ℝ) :
    (∏ jk ∈ posRootPairs n, (Complex.I * ((mu jk.1 - mu jk.2 : ℝ) : ℂ))) =
      Complex.I ^ (posRootPairs n).card * (signedWeylProd mu : ℂ) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  unfold signedWeylProd
  push_cast
  rfl
/-- Eigenvalue action of $\varpi_G$ on the plane wave $e^{i \langle \mu, H \rangle}$. -/
theorem weylDiffOp_planeWave {n : ℕ} (mu H : Fin n → ℝ) :
    weylDiffOp (planeWave mu) H =
      (∏ jk ∈ posRootPairs n, (Complex.I * ((mu jk.1 - mu jk.2 : ℝ) : ℂ))) * planeWave mu H := by
  have h := foldr_dirDeriv_sum ({true} : Finset Bool) (fun _ ↦ (1 : ℂ)) (fun _ ↦ mu)
    (posRootList n) H
  rw [show (fun x ↦ ∑ b ∈ ({true} : Finset Bool), (1 : ℂ) * planeWave mu x) = planeWave mu from
    funext (fun _ ↦ by simp)] at h
  rw [weylDiffOp, h, Finset.sum_singleton, one_mul, posRootList_prod_eq]
/-- Evaluation of $\varpi_G$ on the alternating compact-Weyl sum. -/
theorem weylDiffOp_altWeylSum {p q : ℕ} (lam H : Fin (p + q) → ℝ) :
    weylDiffOp (altWeylSum p q lam) H =
      Complex.I ^ (posRootPairs (p + q)).card * (signedWeylProd lam : ℂ) *
        ∑ w ∈ compactWeylSet p q, planeWave (weylAct w lam) H := by
  unfold weylDiffOp altWeylSum
  rw [foldr_dirDeriv_sum, Finset.mul_sum]
  simp only [posRootList_prod_eq, prod_imag_diff_eq]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  rw [signedWeylProd_weylAct]
  push_cast
  rw [show ((Equiv.Perm.sign w : ℤ) : ℂ) * (Complex.I ^ (posRootPairs (p + q)).card *
      (((Equiv.Perm.sign w : ℤ) : ℂ) * (signedWeylProd lam : ℂ))) *
      planeWave (weylAct w lam) H =
      (((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign w : ℤ) : ℂ)) *
      (Complex.I ^ (posRootPairs (p + q)).card * (signedWeylProd lam : ℂ) *
        planeWave (weylAct w lam) H) by ring,
    units_int_complex_sq_one, one_mul]
/-- Closed-form action of $\varpi_G$ on Harish-Chandra's oriented orbital wave packet $F_f^T(H)$. -/
theorem weylDiffOp_orbitalPacket {p q : ℕ} (pkt : WavePacket p q) (H : Fin (p + q) → ℝ) :
    weylDiffOp (orbitalWavePacket pkt) H =
      ∑ lam ∈ pkt.support, (formalDegree pkt.haarScale lam : ℂ) * pkt.specCoeff lam *
        ∑ w ∈ compactWeylSet p q, planeWave (weylAct w lam) H := by
  let M := pkt.support ×ˢ compactWeylSet p q
  have hflat : orbitalWavePacket pkt = fun x ↦ ∑ mw ∈ M,
      ((pkt.haarScale : ℂ) * pkt.specCoeff mw.1 *
        (-Complex.I) ^ (posRootPairs (p + q)).card * (chamberSign mw.1 : ℂ) *
        ((Equiv.Perm.sign mw.2 : ℤ) : ℂ)) * planeWave (weylAct mw.2 mw.1) x := by
    funext x
    unfold orbitalWavePacket orientedCharNum altWeylSum
    dsimp only [M]
    rw [Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun lam _ ↦ ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ ↦ by ring)
  rw [weylDiffOp, hflat, foldr_dirDeriv_sum]
  simp only [posRootList_prod_eq, prod_imag_diff_eq]
  dsimp only [M]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun lam _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  rw [signedWeylProd_weylAct]
  have hi_cancel : (-Complex.I) ^ (posRootPairs (p + q)).card *
      Complex.I ^ (posRootPairs (p + q)).card = 1 := by
    rw [← mul_pow, show -Complex.I * Complex.I = 1 by simp, one_pow]
  have hdeg : (pkt.haarScale : ℂ) * ((chamberSign lam : ℂ) * (signedWeylProd lam : ℂ)) =
      (formalDegree pkt.haarScale lam : ℂ) := by
    rw [formalDegree, ← chamberSign_mul_signed lam]
    push_cast
    ring
  push_cast
  rw [show (pkt.haarScale : ℂ) * pkt.specCoeff lam * (-Complex.I) ^ (posRootPairs (p + q)).card *
      (chamberSign lam : ℂ) * ((Equiv.Perm.sign w : ℤ) : ℂ) *
      (Complex.I ^ (posRootPairs (p + q)).card *
        (((Equiv.Perm.sign w : ℤ) : ℂ) * (signedWeylProd lam : ℂ))) *
      planeWave (weylAct w lam) H =
      (((Equiv.Perm.sign w : ℤ) : ℂ) * ((Equiv.Perm.sign w : ℤ) : ℂ)) *
        ((-Complex.I) ^ (posRootPairs (p + q)).card * Complex.I ^ (posRootPairs (p + q)).card) *
        ((pkt.haarScale : ℂ) * ((chamberSign lam : ℂ) * (signedWeylProd lam : ℂ))) *
        pkt.specCoeff lam * planeWave (weylAct w lam) H by ring,
    units_int_complex_sq_one, one_mul, hi_cancel, one_mul, hdeg]
/-- For $n \ge 2$, the origin $0 \in \mathfrak{t}$ is singular (`¬ IsRegularCartan 0`). -/
theorem not_regularCartan_zero {n : ℕ} (hn : 2 ≤ n) : ¬ IsRegularCartan (0 : Fin n → ℝ) :=
  fun hreg ↦ hreg ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h ↦ by simpa using congrArg Fin.val h) rfl
/-- The punctured regular Cartan filter `nhdsWithin 0 {H | IsRegularCartan H}` is `Filter.NeBot`. -/
theorem regularCartan_neBot (n : ℕ) :
    Filter.NeBot (nhdsWithin (0 : Fin n → ℝ) {H | IsRegularCartan H}) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hden : ((n : ℝ) + 2) ≠ 0 := by positivity
  let δ : ℝ := ε / ((n : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  refine ⟨fun j ↦ δ * ((j.1 : ℝ) + 1), fun j k hne heq ↦ ?_, ?_⟩
  · have hmul : (j.1 : ℝ) + 1 = (k.1 : ℝ) + 1 := mul_left_cancel₀ (ne_of_gt hδ) heq
    exact hne (Fin.ext (by exact_mod_cast (by linarith : (j.1 : ℝ) = (k.1 : ℝ))))
  · rw [dist_pi_lt_iff hε]
    intro j
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_of_pos (mul_pos hδ (by positivity))]
    have hj : (j.1 : ℝ) + 1 < (n : ℝ) + 2 := by exact_mod_cast (by omega : j.1 + 1 < n + 2)
    exact (mul_lt_mul_of_pos_left hj hδ).trans_eq (div_mul_cancel₀ ε hden)
/-- Limits along `nhdsWithin 0 {H | IsRegularCartan H}` are uniquely determined. -/
theorem tendsto_regular_unique {n : ℕ} {Φ : (Fin n → ℝ) → ℂ} {L₁ L₂ : ℂ}
    (h₁ : Filter.Tendsto Φ (nhdsWithin 0 {H | IsRegularCartan H}) (nhds L₁))
    (h₂ : Filter.Tendsto Φ (nhdsWithin 0 {H | IsRegularCartan H}) (nhds L₂)) : L₁ = L₂ :=
  tendsto_nhds_unique' (regularCartan_neBot n) h₁ h₂
private theorem continuous_planeWave {n : ℕ} (mu : Fin n → ℝ) : Continuous (planeWave mu) := by
  unfold planeWave cartanPair
  fun_prop
/-- Harish-Chandra's punctured regular limit $(\varpi_G F_f^T)(H) \to (p! \, q!) \, f(1)$. -/
theorem tendsto_orbitalPacket_id {p q : ℕ} (pkt : WavePacket p q) :
    Filter.Tendsto (fun H ↦ weylDiffOp (orbitalWavePacket pkt) H)
      (nhdsWithin 0 {H | IsRegularCartan H})
      (nhds (((p.factorial * q.factorial : ℕ) : ℂ) * packetIdentityVal pkt)) := by
  have hcont : Continuous (fun H ↦ weylDiffOp (orbitalWavePacket pkt) H) := by
    rw [funext (weylDiffOp_orbitalPacket pkt)]
    have hcpw := fun mu : Fin (p + q) → ℝ ↦ continuous_planeWave mu
    fun_prop
  have hval : weylDiffOp (orbitalWavePacket pkt) 0 =
      ((p.factorial * q.factorial : ℕ) : ℂ) * packetIdentityVal pkt := by
    rw [weylDiffOp_orbitalPacket, packetIdentityVal, Finset.mul_sum]
    simp only [planeWave_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_compactWeylSet]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  exact hval ▸ tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)

/-! ### Closed Concrete Ground Realizations in Rank 2 ($U(1, 1)$) and Rank 3 ($U(2, 1)$) -/
private theorem posRootPairs_two : posRootPairs 2 = {(0, 1)} := by decide
private theorem posRootPairs_three : posRootPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
private theorem fin2_vec_eq {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
private theorem fin3_vec_eq {u v : Fin 3 → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
/-- Scaled coordinate linear functional $f \mapsto s \, f_i$ on $\mathbb{C}^m$. -/
def coordLin {m : ℕ} (i : Fin m) (s : ℂ) : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] ℂ where
  toFun f := s * f.ofLp i
  map_add' f g := mul_add s (f.ofLp i) (g.ofLp i)
  map_smul' c f := by
    change s * (c * f.ofLp i) = c * (s * f.ofLp i)
    ring
private theorem coordLin_apply {m : ℕ} (i : Fin m) (s : ℂ) (f : EuclideanSpace ℂ (Fin m)) :
    coordLin i s f = s * f.ofLp i := rfl
/-- Holomorphic discrete-series weight $\lambda^+ = (\frac{1}{2}, -\frac{1}{2})$ for $U(1, 1)$. -/
def u11HoloWeight : Fin (1 + 1) → ℝ := ![0.5, -0.5]
/-- Antiholomorphic weight $\lambda^- = (-\frac{1}{2}, \frac{1}{2})$ for $U(1, 1)$. -/
def u11AntiWeight : Fin (1 + 1) → ℝ := ![-0.5, 0.5]
/-- Concrete two-chamber wave packet on $U(1, 1)$ supported on $\{\lambda^+, \lambda^-\}$. -/
noncomputable def u11Packet : WavePacket 1 1 where
  haarScale := 1
  support := {u11HoloWeight, u11AntiWeight}
  specCoeff := fun lam ↦ if lam = u11HoloWeight then 2 else 3
private theorem u11_holo_ne_anti : u11HoloWeight ≠ u11AntiWeight :=
  fun heq ↦ absurd (congrFun heq 0) (by norm_num [u11HoloWeight, u11AntiWeight])
/-- Both $\lambda^+$ and $\lambda^-$ satisfy `IsHarishChandra 1 1` with unit formal degree. -/
theorem u11_params_harishChandra :
    IsHarishChandra 1 1 u11HoloWeight ∧ IsHarishChandra 1 1 u11AntiWeight ∧
      formalDegree 1 u11HoloWeight = 1 ∧ formalDegree 1 u11AntiWeight = 1 := by
  have hdh : formalDegree 1 u11HoloWeight = 1 := by
    rw [formalDegree, weylRootProd, posRootPairs_two]
    norm_num [u11HoloWeight]
  have hreg_h : IsRegularWeight u11HoloWeight :=
    (formalDegree_pos_iff (by norm_num : (0 : ℝ) < 1) u11HoloWeight).mp (by linarith)
  have hswap : u11AntiWeight = weylAct (Equiv.swap 0 1) u11HoloWeight := fin2_vec_eq rfl rfl
  have hdom : ∀ mu : Fin (1 + 1) → ℝ, IsKDominant 1 1 mu :=
    fun _ ↦ ⟨fun _ _ hab hbp ↦ by omega, fun _ b hap hab ↦ by
      have hb := b.2
      omega⟩
  have hlat_h : IsShiftedLattice u11HoloWeight := fun j ↦ by
    fin_cases j
    · exact ⟨0, by norm_num [u11HoloWeight]⟩
    · exact ⟨-1, by norm_num [u11HoloWeight]⟩
  exact ⟨⟨hreg_h, hdom _, hlat_h⟩,
    ⟨hswap ▸ isRegularWeight_weylAct _ hreg_h, hdom _, hswap ▸ isShiftedLattice_weylAct _ hlat_h⟩,
    hdh, by rw [hswap, formalDegree_weylAct, hdh]⟩
/-- Closed ground verification of `u11Packet` and its punctured regular identity limit $5$. -/
theorem u11_packet_ground :
    u11Packet.haarScale = 1 ∧ IsChamberPacket u11Packet ∧
      u11Packet.specCoeff u11HoloWeight = 2 ∧
      Filter.Tendsto (fun H ↦ weylDiffOp (orbitalWavePacket u11Packet) H)
        (nhdsWithin 0 {H | IsRegularCartan H}) (nhds 5) := by
  obtain ⟨hh, ha, hdh, hda⟩ := u11_params_harishChandra
  have hcp : IsChamberPacket u11Packet := ⟨by norm_num [u11Packet], fun lam hlam ↦ by
    simp only [u11Packet, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl
    · exact hh
    · exact ha⟩
  have hid : ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℂ) * packetIdentityVal u11Packet = 5 := by
    unfold packetIdentityVal u11Packet
    rw [Finset.sum_pair u11_holo_ne_anti, hdh, hda]
    simp only [↓reduceIte, u11_holo_ne_anti.symm]
    norm_num
  exact ⟨rfl, hcp, by simp [u11Packet], hid ▸ tendsto_orbitalPacket_id u11Packet⟩
/-- Middle discrete-series chamber weight $\lambda^{(1)} = (3, 1, 2)$ for $U(2, 1)$. -/
def u21MidWeight : Fin (2 + 1) → ℝ := ![3, 1, 2]
/-- Holomorphic discrete-series chamber weight $\lambda^{(2)} = (3, 2, 1)$ for $U(2, 1)$. -/
def u21HoloWeight : Fin (2 + 1) → ℝ := ![3, 2, 1]
/-- Antiholomorphic discrete-series chamber weight $\lambda^{(3)} = (2, 1, 3)$ for $U(2, 1)$. -/
def u21AntiWeight : Fin (2 + 1) → ℝ := ![2, 1, 3]
/-- Concrete rank-3 wave packet on $U(2, 1)$ supported across all three discrete-series chambers. -/
noncomputable def u21Packet : WavePacket 2 1 where
  haarScale := 2
  support := {u21MidWeight, u21HoloWeight, u21AntiWeight}
  specCoeff := fun lam ↦ if lam = u21MidWeight then 1 else if lam = u21HoloWeight then 2 else 3
private theorem u21_chambers_distinct :
    u21MidWeight ≠ u21HoloWeight ∧ u21MidWeight ≠ u21AntiWeight ∧ u21HoloWeight ≠ u21AntiWeight :=
  ⟨fun h ↦ absurd (congrFun h 1) (by norm_num [u21MidWeight, u21HoloWeight]),
   fun h ↦ absurd (congrFun h 0) (by norm_num [u21MidWeight, u21AntiWeight]),
   fun h ↦ absurd (congrFun h 0) (by norm_num [u21HoloWeight, u21AntiWeight])⟩
private theorem kDom_two_one_iff (lam : Fin (2 + 1) → ℝ) (h01 : lam 1 < lam 0) :
    IsKDominant 2 1 lam := by
  rw [kDom_iff_strictMono]
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ by omega⟩
  fin_cases a
  · fin_cases b
    · exact absurd hab (lt_irrefl _)
    · exact neg_lt_neg h01
  · fin_cases b
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
private theorem u21_mid_formalDegree : formalDegree 2 u21MidWeight = 4 := by
  rw [formalDegree, weylRootProd, posRootPairs_three,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num [u21MidWeight]
/-- Closed witnesses for `IsIndefUnitary` and non-identity `IsCompactPerm` on $U(2, 1)$. -/
theorem u21_torus_and_swap :
    IsIndefUnitary 2 1 (ellipticTorus u21MidWeight) ∧
      IsCompactPerm 2 1 (Equiv.swap (0 : Fin 3) (1 : Fin 3)) ∧
      (compactWeylSet 2 1).card = 2 := by
  refine ⟨(isIndefUnitary_torus 2 1 u21MidWeight).1, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · decide
    · decide
    · decide
  · rw [card_compactWeylSet]
    norm_num
/-- Closed positive witnesses for the parameter predicates on $\lambda = (3, 1, 2)$. -/
theorem u21_mid_predicates :
    IsRegularWeight u21MidWeight ∧ IsRegularCartan u21MidWeight ∧
      IsKDominant 2 1 u21MidWeight ∧ IsShiftedLattice u21MidWeight := by
  have hreg := (formalDegree_pos_iff (by norm_num : (0 : ℝ) < 2) u21MidWeight).mp
    (by linarith [u21_mid_formalDegree])
  have hlat : IsShiftedLattice u21MidWeight := fun j ↦ by
    fin_cases j
    · exact ⟨2, by norm_num [u21MidWeight]⟩
    · exact ⟨0, by norm_num [u21MidWeight]⟩
    · exact ⟨1, by norm_num [u21MidWeight]⟩
  exact ⟨hreg, hreg, kDom_two_one_iff u21MidWeight (by norm_num [u21MidWeight]), hlat⟩
/-- All three chambers `(3, 1 | 2)`, `(3, 2 | 1)`, `(2, 1 | 3)` satisfy `IsHarishChandra 2 1`. -/
theorem u21_chambers_harishChandra :
    IsHarishChandra 2 1 u21MidWeight ∧ IsHarishChandra 2 1 u21HoloWeight ∧
      IsHarishChandra 2 1 u21AntiWeight ∧ formalDegree 2 u21MidWeight = 4 := by
  obtain ⟨hreg_m, _, hdom_m, hlat_m⟩ := u21_mid_predicates
  have hs12 : u21HoloWeight = weylAct (Equiv.swap 1 2) u21MidWeight := fin3_vec_eq rfl rfl rfl
  have hs02 : u21AntiWeight = weylAct (Equiv.swap 0 2) u21MidWeight := fin3_vec_eq rfl rfl rfl
  exact ⟨⟨hreg_m, hdom_m, hlat_m⟩,
    ⟨hs12 ▸ isRegularWeight_weylAct _ hreg_m,
      kDom_two_one_iff u21HoloWeight (by norm_num [u21HoloWeight]),
      hs12 ▸ isShiftedLattice_weylAct _ hlat_m⟩,
    ⟨hs02 ▸ isRegularWeight_weylAct _ hreg_m,
      kDom_two_one_iff u21AntiWeight (by norm_num [u21AntiWeight]),
      hs02 ▸ isShiftedLattice_weylAct _ hlat_m⟩,
    u21_mid_formalDegree⟩
private theorem u21_all_formalDegrees :
    formalDegree 2 u21MidWeight = 4 ∧ formalDegree 2 u21HoloWeight = 4 ∧
      formalDegree 2 u21AntiWeight = 4 := by
  have hs12 : u21HoloWeight = weylAct (Equiv.swap 1 2) u21MidWeight := fin3_vec_eq rfl rfl rfl
  have hs02 : u21AntiWeight = weylAct (Equiv.swap 0 2) u21MidWeight := fin3_vec_eq rfl rfl rfl
  exact ⟨u21_mid_formalDegree, by rw [hs12, formalDegree_weylAct, u21_mid_formalDegree],
    by rw [hs02, formalDegree_weylAct, u21_mid_formalDegree]⟩
/-- Closed rank-3 wave-packet theorem verifying `IsChamberPacket u21Packet` and limit $48$. -/
theorem u21_packet_limit :
    u21Packet.support.card = 3 ∧ IsChamberPacket u21Packet ∧
      Filter.Tendsto (fun H ↦ weylDiffOp (orbitalWavePacket u21Packet) H)
        (nhdsWithin 0 {H | IsRegularCartan H}) (nhds 48) := by
  obtain ⟨hm, hh, ha, _⟩ := u21_chambers_harishChandra
  obtain ⟨h12, h13, h23⟩ := u21_chambers_distinct
  obtain ⟨hdm, hdh, hda⟩ := u21_all_formalDegrees
  have hcp : IsChamberPacket u21Packet := ⟨by norm_num [u21Packet], fun lam hlam ↦ by
    simp only [u21Packet, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl
    · exact hm
    · exact hh
    · exact ha⟩
  have hnot1 : u21MidWeight ∉ ({u21HoloWeight, u21AntiWeight} : Finset (Fin 3 → ℝ)) := by
    simp [h12, h13]
  have hcard : u21Packet.support.card = 3 := by
    rw [u21Packet, Finset.card_insert_of_notMem hnot1, Finset.card_pair h23]
  have hid : ((Nat.factorial 2 * Nat.factorial 1 : ℕ) : ℂ) * packetIdentityVal u21Packet = 48 := by
    unfold packetIdentityVal u21Packet
    rw [Finset.sum_insert hnot1, Finset.sum_pair h23, hdm, hdh, hda]
    simp only [↓reduceIte, h12.symm, h13.symm, h23.symm]
    norm_num
  exact ⟨hcard, hcp, hid ▸ tendsto_orbitalPacket_id u21Packet⟩
/-! ### Hypothesis-Sharpness Counterexamples -/
/-- Counterexample (a): singular wall weights $\lambda_j = \lambda_k$ have formal degree $0$. -/
theorem formalDegree_eq_zero_of_eq_coord {p q : ℕ} (haarScale : ℝ) {lam : Fin (p + q) → ℝ}
    {j k : Fin (p + q)} (hne : j ≠ k) (heq : lam j = lam k) (x : Fin (p + q) → ℝ) :
    formalDegree haarScale lam = 0 ∧ weylDiffOp (altWeylSum p q lam) x = 0 := by
  have hwz : weylRootProd lam = 0 := by
    unfold weylRootProd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.prod_eq_zero (by simp [posRootPairs, hlt] : (j, k) ∈ posRootPairs (p + q))
        (by simp [heq])
    · exact Finset.prod_eq_zero (by simp [posRootPairs, hgt] : (k, j) ∈ posRootPairs (p + q))
        (by simp [heq])
  have hsz : signedWeylProd lam = 0 := by
    have hcs := chamberSign_mul_signed lam
    rw [hwz] at hcs
    have hsq := chamberSign_mul_self lam
    exact (mul_eq_zero.mp hcs).resolve_left (fun hz ↦ by norm_num [hz] at hsq)
  exact ⟨by simp [formalDegree, hwz], by simp [weylDiffOp_altWeylSum, hsz]⟩
/-- Singular root-wall weight $\lambda_{\mathrm{wall}} = (3, 1, 1)$ on $U(2, 1)$. -/
def u21WallWeight : Fin (2 + 1) → ℝ := ![3, 1, 1]
/-- Closed counterexample (a): `u21WallWeight` has $d(\pi_{\lambda_{\mathrm{wall}}}) = 0$. -/
theorem u21_wall_sharpness :
    IsKDominant 2 1 u21WallWeight ∧ IsShiftedLattice u21WallWeight ∧
      formalDegree 2 u21WallWeight = 0 ∧ ¬ IsRegularWeight u21WallWeight := by
  have hne : (1 : Fin 3) ≠ 2 := by decide
  have heq : u21WallWeight 1 = u21WallWeight 2 := rfl
  have hlat : IsShiftedLattice u21WallWeight := fun j ↦ by
    fin_cases j
    · exact ⟨2, by norm_num [u21WallWeight]⟩
    · exact ⟨0, by norm_num [u21WallWeight]⟩
    · exact ⟨0, by norm_num [u21WallWeight]⟩
  exact ⟨kDom_two_one_iff u21WallWeight (by norm_num [u21WallWeight]), hlat,
    (formalDegree_eq_zero_of_eq_coord (p := 2) (q := 1) 2 hne heq 0).1,
    fun hreg ↦ hreg 1 2 hne heq⟩
/-- Split-Cartan character wave $e^{i \langle \nu, a \rangle}$ on $\mathfrak{a} = \mathbb{R}^s$. -/
noncomputable def splitCartanWave {s : ℕ} (nu a : Fin s → ℝ) : ℂ := planeWave nu a
/-- Counterexample (b): split-Cartan character waves ($s \ge 1$) fail $L^2$-integrability. -/
theorem unequal_rank_not_l2 {rankK rankG s : ℕ} (hrank : rankK + s = rankG) (hs : 1 ≤ s)
    (nu : Fin s → ℝ) :
    rankK < rankG ∧ (∀ a, ‖splitCartanWave nu a‖ = 1) ∧
      ¬ MeasureTheory.Integrable (fun a ↦ ‖splitCartanWave nu a‖ ^ 2) MeasureTheory.volume := by
  have hnorm : ∀ a : Fin s → ℝ, ‖splitCartanWave nu a‖ = 1 :=
    fun a ↦ Complex.norm_exp_I_mul_ofReal (cartanPair nu a)
  refine ⟨by omega, hnorm, ?_⟩
  rw [show (fun a : Fin s → ℝ ↦ ‖splitCartanWave nu a‖ ^ 2) = fun _ ↦ (1 : ℝ) from
    funext (fun a ↦ by rw [hnorm a, one_pow]),
    MeasureTheory.integrable_const_iff_isFiniteMeasure one_ne_zero]
  intro hfin
  let i₀ : Fin s := ⟨0, by omega⟩
  let M : ℝ := (MeasureTheory.volume (Set.univ : Set (Fin s → ℝ))).toReal + 2
  have hM : 0 < M := by positivity
  let b : Fin s → ℝ := fun i ↦ if i = i₀ then M else 1
  have hbox : MeasureTheory.volume (Set.pi Set.univ (fun i ↦ Set.Ioo 0 (b i))) =
      ENNReal.ofReal M := by
    rw [Real.volume_pi_Ioo, Finset.prod_congr rfl (fun i _ ↦ by
      by_cases hi : i = i₀
      · simp [b, hi]
      · simp [b, hi] :
      ∀ i ∈ Finset.univ, ENNReal.ofReal (b i - 0) = if i = i₀ then ENNReal.ofReal M else 1)]
    simp
  have hle : ENNReal.ofReal M ≤ MeasureTheory.volume (Set.univ : Set (Fin s → ℝ)) :=
    hbox ▸ MeasureTheory.measure_mono (Set.subset_univ _)
  have hlt_top := MeasureTheory.measure_lt_top
    (MeasureTheory.volume : MeasureTheory.Measure (Fin s → ℝ)) Set.univ
  linarith [(ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp hle]
/-- Closed unequal-rank witness at $(\mathrm{rank}(K), \mathrm{rank}(G)) = (2, 4)$ ($s = 2$). -/
theorem unequal_rank_gl4_not_l2 :
    ¬ MeasureTheory.Integrable
      (fun a : Fin 2 → ℝ ↦ ‖splitCartanWave ![1, -1] a‖ ^ 2) MeasureTheory.volume :=
  (unequal_rank_not_l2 (rankK := 2) (rankG := 4) rfl (by decide) ![1, -1]).2.2
/-- Compact-Weyl reflected weight $\lambda' = \tau_{01} \cdot (3, 1, 2) = (1, 3, 2)$. -/
def u21ReflWeight : Fin (2 + 1) → ℝ := ![1, 3, 2]
/-- Compact-Weyl invariance of formal degree and oriented character at `u21ReflWeight`. -/
theorem u21_refl_invariance :
    u21ReflWeight ≠ u21MidWeight ∧
      formalDegree 2 u21ReflWeight = formalDegree 2 u21MidWeight ∧
      orientedCharNum 2 1 u21ReflWeight = orientedCharNum 2 1 u21MidWeight := by
  have hact : u21ReflWeight = weylAct (Equiv.swap 0 1) u21MidWeight := fin3_vec_eq rfl rfl rfl
  have hne : u21ReflWeight ≠ u21MidWeight :=
    fun h ↦ absurd (congrFun h 0) (by norm_num [u21ReflWeight, u21MidWeight])
  obtain ⟨_, hcomp, _⟩ := u21_torus_and_swap
  obtain ⟨hreg_m, _, _, _⟩ := u21_mid_predicates
  exact ⟨hne, hact ▸ formalDegree_weylAct _ _ _,
    funext (fun H ↦ hact ▸ orientedCharNum_weylAct hcomp hreg_m H)⟩
/-- Counterexample (c): omitting `IsKDominant 2 1` breaks Harish-Chandra parameter uniqueness. -/
theorem u21_drop_kDom_nonunique :
    ¬ (∃! mu : Fin (2 + 1) → ℝ,
      IsRegularWeight mu ∧ IsShiftedLattice mu ∧
        orientedCharNum 2 1 mu = orientedCharNum 2 1 u21MidWeight) := by
  have hact : u21ReflWeight = weylAct (Equiv.swap 0 1) u21MidWeight := fin3_vec_eq rfl rfl rfl
  obtain ⟨hne, _, hchar⟩ := u21_refl_invariance
  obtain ⟨hreg_m, _, _, hlat_m⟩ := u21_mid_predicates
  rintro ⟨mu₀, _, huniq⟩
  have hm₁ : u21MidWeight = mu₀ := huniq u21MidWeight ⟨hreg_m, hlat_m, rfl⟩
  have hm₂ : u21ReflWeight = mu₀ := huniq u21ReflWeight
    ⟨hact ▸ isRegularWeight_weylAct _ hreg_m, hact ▸ isShiftedLattice_weylAct _ hlat_m, hchar⟩
  exact hne (hm₂.trans hm₁.symm)
/-- Ground evaluations of `sigDiag`, `coordLin`, and vanishing formal degree at `u21WallWeight`. -/
theorem sigDiag_coordLin_wall_ground :
    sigDiag 2 1 0 = 1 ∧ sigDiag 2 1 2 = -1 ∧
      coordLin (0 : Fin 2) 3 (WithLp.toLp 2 ![2, 5]) = 6 ∧
      formalDegree 2 u21WallWeight = 0 := by
  refine ⟨by norm_num [sigDiag], by norm_num [sigDiag], ?_, u21_wall_sharpness.2.2.1⟩
  norm_num [coordLin_apply]
/-- Coroot pairing, directional plane-wave derivative, and positive-root list support. -/
theorem rootDir_dirDeriv_posRootList_ground {n : ℕ} (mu H : Fin n → ℝ) (j k : Fin n) :
    cartanPair mu (rootDir j k) = mu j - mu k ∧
      dirDeriv (rootDir j k) (planeWave mu) H =
        (Complex.I * ((mu j - mu k : ℝ) : ℂ)) * planeWave mu H ∧
      (posRootList n).toFinset = posRootPairs n := by
  have hpair : cartanPair mu (rootDir j k) = mu j - mu k := by
    simp [cartanPair, rootDir, mul_sub, Finset.sum_sub_distrib]
  have hderiv : dirDeriv (rootDir j k) (planeWave mu) H =
      (Complex.I * ((mu j - mu k : ℝ) : ℂ)) * planeWave mu H := by
    rw [dirDeriv, (hasDerivAt_planeWave mu H (rootDir j k)).deriv, hpair]
  refine ⟨hpair, hderiv, ?_⟩
  ext ab
  simp only [posRootList, List.mem_toFinset, List.mem_filter, List.mem_map,
    decide_eq_true_eq, posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun hlt ↦
    ⟨⟨finProdFinEquiv ab, List.mem_finRange _, finProdFinEquiv.symm_apply_apply ab⟩, hlt⟩⟩

end

end RepresentationTheory.RealReductive.UnitarySeriesExhaust
