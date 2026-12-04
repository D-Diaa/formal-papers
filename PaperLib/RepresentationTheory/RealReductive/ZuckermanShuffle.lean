module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Vogan–Zuckerman Unitary Shuffles, Theta-Stable Borels, and Cohomological Chambers

Concrete matrix and Weyl-shuffle theory for `U(p, q)` in `GL_{p+q}(K)` (Vogan–Zuckerman 1984, §2 &
Thm. 5.3, Knapp–Vogan 1995, Chs. V & XI): `θ_{p,q}`, shuffles `Sh(p, q)`, `q_w = t ⊕ u_w`, good
range, Hodge bidegrees, Blattner minimal `K`-types, ground chambers, and sharpness witnesses.
-/

namespace RepresentationTheory.RealReductive.ZuckermanShuffle

@[expose] public section

/-! ## 1. Cartan Involution and Symmetric Decomposition -/

private theorem eq_zero_of_eq_neg {K : Type*} [Field K] [CharZero K] {x : K} (h : x = -x) :
    x = 0 := (mul_eq_zero.mp (by
      rw [two_mul]
      nth_rw 2 [h]
      exact add_neg_cancel x : (2 : K) * x = 0)).resolve_left two_ne_zero
/-- Block signature matrix `I_{p,q} = diag(I_p, -I_q)` in `M_{p+q}(K)`. -/
def signatureMatrix (K : Type*) [Field K] (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) K :=
  Matrix.diagonal (fun i => if i.1 < p then 1 else -1)
/-- The signature matrix `I_{p,q}` is involutive under matrix multiplication. -/
@[scoped simp]
theorem signatureMatrix_mul_self (K : Type*) [Field K] (p q : ℕ) :
    signatureMatrix K p q * signatureMatrix K p q = 1 := by
  unfold signatureMatrix
  rw [Matrix.diagonal_mul_diagonal]
  exact Matrix.ext (fun i j => (em (i = j)).elim
    (fun hij => hij ▸ (em (i.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h]))
    (fun hij => by simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]))
private theorem posIndices_card (p q : ℕ) : (Finset.univ.filter (fun i : Fin (p + q) => i.1 <
    p)).card = p :=
  (Finset.card_bij (fun (a : Fin p) _ => (⟨a.1, by omega⟩ : Fin (p + q)))
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
    (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin (p + q) => z.1) h))
    (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
    (by rw [Finset.card_univ, Fintype.card_fin])
private theorem negIndices_card (p q : ℕ) : (Finset.univ.filter (fun i : Fin (p + q) => p ≤
    i.1)).card = q := by
  refine (Finset.card_bij (fun (a : Fin q) _ => (⟨p + a.1, by omega⟩ : Fin (p + q)))
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right p a.1⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (fun z : Fin (p + q) => z.1) h)))
    (fun b hb => ?_)).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hbp : p ≤ b.1 := (Finset.mem_filter.mp hb).2
  exact ⟨⟨b.1 - p, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le hbp)⟩
private theorem card_lt_fin {n : ℕ} (r : Fin n) : (Finset.univ.filter (fun m : Fin n => m <
    r)).card = r.1 :=
  (Finset.card_bij (fun (x : Fin r.1) _ => (⟨x.1, lt_trans x.2 r.2⟩ : Fin n))
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ hx => Fin.ext (congrArg (fun z : Fin n => z.1) hx))
    (fun m hm => ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
    (by rw [Finset.card_univ, Fintype.card_fin])
/-- The determinant of `I_{p,q}` equals `(-1)^q` and is a unit in `K`. -/
theorem signatureMatrix_det_isUnit (K : Type*) [Field K] (p q : ℕ) :
    (signatureMatrix K p q).det = (-1 : K) ^ q ∧ IsUnit (signatureMatrix K p q).det := by
  have hdet : (signatureMatrix K p q).det = (-1 : K) ^ q := by
    unfold signatureMatrix
    rw [Matrix.det_diagonal]
    let P := Finset.univ.filter (fun i : Fin (p + q) => i.1 < p)
    let N := Finset.univ.filter (fun i : Fin (p + q) => p ≤ i.1)
    have hsplit : (Finset.univ : Finset (Fin (p + q))) = P ∪ N := Finset.ext (fun i => by
      simp only [P, N, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega)
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr (fun _ _ hlt => by omega)),
      Finset.prod_eq_one (fun i hi => by simp [(Finset.mem_filter.mp hi).2]),
      Finset.prod_congr rfl (s₂ := N) (g := fun _ => (-1 : K))
        (fun i hi => by simp [not_lt_of_ge (Finset.mem_filter.mp hi).2]),
      Finset.prod_const, negIndices_card, one_mul]
  exact ⟨hdet, hdet ▸ IsUnit.pow q isUnit_one.neg⟩
/-- Cartan involution `θ_{p,q}(X) = I_{p,q} X I_{p,q}` on `gl_{p+q}(K) = M_{p+q}(K)`. -/
def cartanInvolution (K : Type*) [Field K] (p q : ℕ) :
    Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K where
  toFun X := signatureMatrix K p q * X * signatureMatrix K p q
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
private theorem cartanInvolution_entry (K : Type*) [Field K] (p q : ℕ)
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) (i j : Fin (p + q)) :
    cartanInvolution K p q X i j = if (i.1 < p ↔ j.1 < p) then X i j else -X i j := by
  change (Matrix.diagonal (fun r : Fin (p + q) => if r.1 < p then (1 : K) else -1) * X *
    Matrix.diagonal (fun r : Fin (p + q) => if r.1 < p then (1 : K) else -1)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact (em (i.1 < p)).elim
    (fun hi => (em (j.1 < p)).elim (fun hj => by simp [hi, hj]) (fun hj => by simp [hi, hj]))
    (fun hi => (em (j.1 < p)).elim (fun hj => by simp [hi, hj]) (fun hj => by simp [hi, hj]))
private theorem cartanInvolution_mul (K : Type*) [Field K] (p q : ℕ)
    (X Y : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInvolution K p q (X * Y) = cartanInvolution K p q X * cartanInvolution K p q Y := by
  change signatureMatrix K p q * (X * Y) * signatureMatrix K p q =
    (signatureMatrix K p q * X * signatureMatrix K p q) *
      (signatureMatrix K p q * Y * signatureMatrix K p q)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (signatureMatrix K p q) (signatureMatrix K p q),
    signatureMatrix_mul_self, Matrix.one_mul]
/-- The Cartan involution `θ_{p,q}` is involutive on `M_{p+q}(K)`. -/
@[scoped simp]
theorem cartanInvolution_involutive (K : Type*) [Field K] (p q : ℕ)
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInvolution K p q (cartanInvolution K p q X) = X := Matrix.ext (fun i j => by
  rw [cartanInvolution_entry, cartanInvolution_entry]
  exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h]))
/-- The Cartan involution preserves the commutator Lie bracket `[X, Y] = X * Y - Y * X`. -/
theorem cartanInvolution_lieBracket (K : Type*) [Field K] (p q : ℕ)
    (X Y : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInvolution K p q (X * Y - Y * X) = cartanInvolution K p q X *
      cartanInvolution K p q Y - cartanInvolution K p q Y * cartanInvolution K p q X := by
  rw [map_sub, cartanInvolution_mul, cartanInvolution_mul]
/-- Projection `P_k(X) = 2⁻¹ • (X + θ_{p,q}(X))` onto the `+1` compact eigenspace. -/
def compactProj (K : Type*) [Field K] [CharZero K] (p q : ℕ) :
    Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K :=
  (Rat.castHom K 2⁻¹) • (LinearMap.id + cartanInvolution K p q)
/-- Projection `P_p(X) = 2⁻¹ • (X - θ_{p,q}(X))` onto the `-1` noncompact eigenspace. -/
def noncompactProj (K : Type*) [Field K] [CharZero K] (p q : ℕ) :
    Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K :=
  (Rat.castHom K 2⁻¹) • (LinearMap.id - cartanInvolution K p q)
private theorem compactProj_entry (K : Type*) [Field K] [CharZero K] (p q : ℕ)
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) (i j : Fin (p + q)) :
    compactProj K p q X i j = if (i.1 < p ↔ j.1 < p) then X i j else 0 := by
  simp only [compactProj, map_inv₀, map_ofNat, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, Matrix.smul_apply, Matrix.add_apply, cartanInvolution_entry, smul_eq_mul]
  exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h, ← two_mul]) (fun h => by simp [h])
private theorem noncompactProj_entry (K : Type*) [Field K] [CharZero K] (p q : ℕ)
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) (i j : Fin (p + q)) :
    noncompactProj K p q X i j = if (i.1 < p ↔ j.1 < p) then 0 else X i j := by
  simp only [noncompactProj, map_inv₀, map_ofNat, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.smul_apply, Matrix.sub_apply, cartanInvolution_entry, smul_eq_mul]
  exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h])
    (fun h => by simp [h, sub_neg_eq_add, ← two_mul])
/-- Idempotence and `±1` `θ_{p,q}`-eigenspace laws for `P_k` and `P_p`. -/
theorem proj_idempotent_and_eigen (K : Type*) [Field K] [CharZero K] (p q : ℕ) (X : Matrix (Fin (p
    + q)) (Fin (p + q)) K) : compactProj K p q (compactProj K p q X) = compactProj K p q X ∧
    cartanInvolution K p q (compactProj K p q X) = compactProj K p q X ∧ noncompactProj K p q
    (noncompactProj K p q X) = noncompactProj K p q X ∧ cartanInvolution K p q (noncompactProj K p
    q X) = -noncompactProj K p q X := ⟨Matrix.ext (fun i j => by
      rw [compactProj_entry, compactProj_entry]
      exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h])),
   Matrix.ext (fun i j => by
      rw [cartanInvolution_entry, compactProj_entry]
      exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h])),
   Matrix.ext (fun i j => by
      rw [noncompactProj_entry, noncompactProj_entry]
      exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h])),
   Matrix.ext (fun i j => by
      rw [cartanInvolution_entry, Matrix.neg_apply, noncompactProj_entry]
      exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h]))⟩
/-- Mutual orthogonality `P_k ∘ P_p = 0 = P_p ∘ P_k` and direct-sum recovery `X = P_k X + P_p X`. -/
theorem proj_orthog_and_recovery (K : Type*) [Field K] [CharZero K] (p q : ℕ) (X : Matrix (Fin (p +
    q)) (Fin (p + q)) K) : compactProj K p q (noncompactProj K p q X) = 0 ∧ noncompactProj K p q
    (compactProj K p q X) = 0 ∧ compactProj K p q X + noncompactProj K p q X = X :=
    ⟨Matrix.ext (fun i j => by
      rw [compactProj_entry, noncompactProj_entry]
      exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h])),
   Matrix.ext (fun i j => by
      rw [noncompactProj_entry, compactProj_entry]
      exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h])),
   Matrix.ext (fun i j => by
      rw [Matrix.add_apply, compactProj_entry, noncompactProj_entry]
      exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h]))⟩
/-- The `+1` compact Cartan eigenspace `k = range(P_k)` inside `M_{p+q}(K)`. -/
def compactLieMod (K : Type*) [Field K] [CharZero K] (p q : ℕ) : Submodule K (Matrix (Fin (p + q))
    (Fin (p + q)) K) := LinearMap.range (compactProj K p q)
/-- The `-1` noncompact Cartan eigenspace `p = range(P_p)` inside `M_{p+q}(K)`. -/
def noncompactLieMod (K : Type*) [Field K] [CharZero K] (p q : ℕ) : Submodule K (Matrix (Fin (p +
    q)) (Fin (p + q)) K) := LinearMap.range (noncompactProj K p q)
private theorem mem_compactLieMod_iff (K : Type*) [Field K] [CharZero K] (p q : ℕ) (X : Matrix (Fin
    (p + q)) (Fin (p + q)) K) : X ∈ compactLieMod K p q ↔ ∀ i j : Fin (p + q), ¬ (i.1 < p ↔ j.1 <
    p) → X i j = 0 := by
  refine ⟨fun ⟨Y, hY⟩ i j h => hY ▸ by simp [compactProj_entry, h],
    fun hX => ⟨X, Matrix.ext (fun i j => ?_)⟩⟩
  rw [compactProj_entry]
  exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h]) (fun h => by simp [h, hX i j h])
private theorem mem_noncompactLieMod_iff (K : Type*) [Field K] [CharZero K] (p q : ℕ) (X : Matrix
    (Fin (p + q)) (Fin (p + q)) K) : X ∈ noncompactLieMod K p q ↔ ∀ i j : Fin (p + q), (i.1 < p ↔
    j.1 < p) → X i j = 0 := by
  refine ⟨fun ⟨Y, hY⟩ i j h => hY ▸ by simp [noncompactProj_entry, h],
    fun hX => ⟨X, Matrix.ext (fun i j => ?_)⟩⟩
  rw [noncompactProj_entry]
  exact (em (i.1 < p ↔ j.1 < p)).elim (fun h => by simp [h, hX i j h]) (fun h => by simp [h])
/-- The subspaces `k` and `p` form complementary `K`-submodules of `gl_{p+q}(K)`. -/
theorem cartan_isCompl_decomp (K : Type*) [Field K] [CharZero K] (p q : ℕ) : IsCompl (compactLieMod
    K p q) (noncompactLieMod K p q) := by
  rw [isCompl_iff]
  refine ⟨Submodule.disjoint_def.mpr (fun X hXk hXp => Matrix.ext (fun i j => (em (i.1 < p ↔ j.1 <
    p)).elim (fun h => (mem_noncompactLieMod_iff K p q X).mp hXp i j h) (fun h =>
    (mem_compactLieMod_iff K p q X).mp hXk i j h))),
    codisjoint_iff_le_sup.mpr (fun X _ =>
      (proj_orthog_and_recovery K p q X).2.2 ▸ Submodule.add_mem_sup ⟨X, rfl⟩ ⟨X, rfl⟩)⟩
/-- Symmetric Lie-algebra grading `[k, k] ⊆ k`, `[k, p] ⊆ p`, and `[p, p] ⊆ k`. -/
theorem cartan_symmetric_brackets (K : Type*) [Field K] [CharZero K] (p q : ℕ)
    {X₁ X₂ Y₁ Y₂ : Matrix (Fin (p + q)) (Fin (p + q)) K} (hX₁ : X₁ ∈ compactLieMod K p q) (hX₂ : X₂
    ∈ compactLieMod K p q) (hY₁ : Y₁ ∈ noncompactLieMod K p q) (hY₂ : Y₂ ∈ noncompactLieMod K p q)
    : X₁ * X₂ - X₂ * X₁ ∈ compactLieMod K p q ∧ X₁ * Y₁ - Y₁ * X₁ ∈ noncompactLieMod K p q ∧ Y₁ *
    Y₂ - Y₂ * Y₁ ∈ compactLieMod K p q := by
  rcases hX₁, hX₂, hY₁, hY₂ with ⟨⟨A₁, rfl⟩, ⟨A₂, rfl⟩, ⟨B₁, rfl⟩, ⟨B₂, rfl⟩⟩
  have hfix : ∀ Z, cartanInvolution K p q Z = Z → Z ∈ compactLieMod K p q := fun Z hZ =>
    (mem_compactLieMod_iff K p q Z).mpr (fun i j h => eq_zero_of_eq_neg (by
      have he := congrFun (congrFun hZ i) j
      rw [cartanInvolution_entry] at he
      simpa [h] using he.symm))
  have hanti : ∀ Z, cartanInvolution K p q Z = -Z → Z ∈ noncompactLieMod K p q := fun Z hZ =>
    (mem_noncompactLieMod_iff K p q Z).mpr (fun i j h => eq_zero_of_eq_neg (by
      have he := congrFun (congrFun hZ i) j
      rw [cartanInvolution_entry, Matrix.neg_apply] at he
      simpa [h] using he))
  refine ⟨hfix _ (by rw [cartanInvolution_lieBracket, (proj_idempotent_and_eigen K p q A₁).2.1,
      (proj_idempotent_and_eigen K p q A₂).2.1]), hanti _ ?_, hfix _ ?_⟩
  · rw [cartanInvolution_lieBracket, (proj_idempotent_and_eigen K p q A₁).2.1,
      (proj_idempotent_and_eigen K p q B₁).2.2.2]
    simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_sub]
    abel
  · rw [cartanInvolution_lieBracket, (proj_idempotent_and_eigen K p q B₁).2.2.2,
      (proj_idempotent_and_eigen K p q B₂).2.2.2]
    simp
private noncomputable def entrySupportEquiv (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n × Fin
    n)) (M : Submodule K (Matrix (Fin n) (Fin n) K)) (hsingle : ∀ jk ∈ S, Matrix.single jk.1 jk.2
    (1 : K) ∈ M) (hzero : ∀ X ∈ M, ∀ j k : Fin n, (j, k) ∉ S → X j k = 0) :
    M ≃ₗ[K] ({jk : Fin n × Fin n // jk ∈ S} → K) where
  toFun X jk := X.1 jk.1.1 jk.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨∑ jk : {jk : Fin n × Fin n // jk ∈ S}, f jk • Matrix.single jk.1.1 jk.1.2 (1 : K),
    Submodule.sum_mem M (fun jk _ => Submodule.smul_mem M (f jk) (hsingle jk.1 jk.2))⟩
  left_inv X := Subtype.ext (Matrix.ext (fun i j => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
    by_cases hij : (i, j) ∈ S
    · refine (Finset.sum_eq_single (⟨(i, j), hij⟩ : {jk : Fin n × Fin n // jk ∈ S})
        (fun b _ hbne => ?_) (fun hnot => False.elim (hnot (Finset.mem_univ _)))).trans (by simp)
      simp [show ¬ (b.1.1 = i ∧ b.1.2 = j) from fun ⟨h1, h2⟩ => hbne (Subtype.ext (Prod.ext h1 h2))]
    · refine (Finset.sum_eq_zero (fun b _ => ?_)).trans (hzero X.1 X.2 i j hij).symm
      simp [show ¬ (b.1.1 = i ∧ b.1.2 = j) from fun ⟨h1, h2⟩ => hij (h1 ▸ h2 ▸ b.2)]))
  right_inv f := funext (fun jk => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
    refine (Finset.sum_eq_single jk (fun b _ hbne => ?_)
      (fun hnot => False.elim (hnot (Finset.mem_univ _)))).trans (by simp)
    simp [show ¬ (b.1.1 = jk.1.1 ∧ b.1.2 = jk.1.2) from fun ⟨h1, h2⟩ => hbne (Subtype.ext (Prod.ext
      h1 h2))])
private theorem finrank_of_entrySupport (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n × Fin n))
    (M : Submodule K (Matrix (Fin n) (Fin n) K)) (hsingle : ∀ jk ∈ S, Matrix.single jk.1 jk.2 (1 :
    K) ∈ M) (hzero : ∀ X ∈ M, ∀ j k : Fin n, (j, k) ∉ S → X j k = 0) : Module.finrank K M = S.card
    := by
  rw [LinearEquiv.finrank_eq (entrySupportEquiv K S M hsingle hzero), Module.finrank_pi,
    Fintype.card_coe]
private theorem noncompactEntryPairs_card (p q : ℕ) : (Finset.univ.filter (fun jk : Fin (p + q) ×
    Fin (p + q) => ¬ (jk.1.1 < p ↔ jk.2.1 < p))).card = 2 * p * q := by
  let P := Finset.univ.filter (fun i : Fin (p + q) => i.1 < p)
  let N := Finset.univ.filter (fun i : Fin (p + q) => p ≤ i.1)
  have heq : Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) =>
      ¬ (jk.1.1 < p ↔ jk.2.1 < p)) = P ×ˢ N ∪ N ×ˢ P := Finset.ext (fun ⟨j, k⟩ => by
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product]
    omega)
  have hdisj : Disjoint (P ×ˢ N) (N ×ˢ P) := Finset.disjoint_iff_ne.mpr (by
    rintro ⟨j₁, _⟩ h₁ ⟨j₂, _⟩ h₂ h
    have hj : j₁.1 = j₂.1 := congrArg (fun x : Fin (p + q) × Fin (p + q) => x.1.1) h
    have h₁p : j₁.1 < p := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
    have h₂p : p ≤ j₂.1 := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
    omega)
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    posIndices_card, negIndices_card]
  ring
private theorem compactEntryPairs_card (p q : ℕ) : (Finset.univ.filter (fun jk : Fin (p + q) × Fin
    (p + q) => jk.1.1 < p ↔ jk.2.1 < p)).card = p ^ 2 + q ^ 2 := by
  let S := Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) => jk.1.1 < p ↔ jk.2.1 < p)
  have h := Finset.card_add_card_compl S
  rw [show Sᶜ = Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) =>
    ¬ (jk.1.1 < p ↔ jk.2.1 < p)) from Finset.ext (fun _ => by simp [S]),
    noncompactEntryPairs_card, Fintype.card_prod, Fintype.card_fin, ← sq] at h
  exact Nat.add_right_cancel (h.trans (by ring : (p ^ 2 + q ^ 2) + 2 * p * q = (p + q) ^ 2).symm)
private theorem finrank_compact_aux (K : Type*) [Field K] [CharZero K] (p q : ℕ) : Module.finrank K
    (compactLieMod K p q) = p ^ 2 + q ^ 2 ∧ Module.finrank K (noncompactLieMod K p q) = 2 * p * q
    := ⟨(finrank_of_entrySupport K _ _ (fun jk hjk => (mem_compactLieMod_iff K p q _).mpr (fun i j
      h => by simp [show ¬ (jk.1 = i ∧ jk.2 = j) from fun ⟨h1, h2⟩ =>
        h (h1 ▸ h2 ▸ (Finset.mem_filter.mp hjk).2)]))
      (fun X hX j k hjk => (mem_compactLieMod_iff K p q X).mp hX j k
        (fun hh => hjk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)))).trans
      (compactEntryPairs_card p q),
    (finrank_of_entrySupport K _ _ (fun jk hjk => (mem_noncompactLieMod_iff K p q _).mpr (fun i j h
      => by simp [show ¬ (jk.1 = i ∧ jk.2 = j) from fun ⟨h1, h2⟩ =>
        (Finset.mem_filter.mp hjk).2 (h1 ▸ h2 ▸ h)]))
      (fun X hX j k hjk => (mem_noncompactLieMod_iff K p q X).mp hX j k
        (of_not_not (fun hh => hjk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))))).trans
      (noncompactEntryPairs_card p q)⟩
/-- Exact dimensions `dim_K k = p^2 + q^2`, `dim_K p = 2 p q`, complexified specialization over `ℂ`,
and `(p^2 + q^2) + 2 p q = (p + q)^2`. -/
theorem finrank_compact_and_noncompact (K : Type*) [Field K] [CharZero K] (p q : ℕ) :
    Module.finrank K (compactLieMod K p q) = p ^ 2 + q ^ 2 ∧ Module.finrank K (noncompactLieMod K p
    q) = 2 * p * q ∧ Module.finrank ℂ (compactLieMod ℂ p q) = p ^ 2 + q ^ 2 ∧ (p ^ 2 + q ^ 2) + 2 *
    p * q = (p + q) ^ 2 := ⟨(finrank_compact_aux K p q).1, (finrank_compact_aux K p q).2,
    (finrank_compact_aux ℂ p q).1, by ring⟩

/-! ## 2. Elementary Root Matrices and Compact vs. Noncompact Roots -/

private theorem single_mul_eq_one {K : Type*} [Field K] {n : ℕ} (i j m : Fin n) : Matrix.single i j
    (1 : K) * Matrix.single j m (1 : K) = Matrix.single i m (1 : K) := by
  rw [Matrix.single_mul_single_same, mul_one]
private theorem single_mul_ne_one {K : Type*} [Field K] {n : ℕ} (i j k m : Fin n) (hjk : j ≠ k) :
    Matrix.single i j (1 : K) * Matrix.single k m (1 : K) = 0 := Matrix.ext (fun r c => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero (fun s _ => (em (j = s)).elim
      (fun hs => hs ▸ by simp [Matrix.single_apply, hjk.symm])
      (fun hs => by simp [Matrix.single_apply, hs])))
/-- Elementary root matrix `E_{j,k} = Matrix.single j k 1` in `M_{p+q}(K)`. -/
def rootMatrix (K : Type*) [Field K] (p q : ℕ) (j k : Fin (p + q)) :
    Matrix (Fin (p + q)) (Fin (p + q)) K := Matrix.single j k 1
/-- Commutator `[E_{j,k}, E_{k,m}] = E_{j,m}` whenever `m ≠ j`. -/
theorem rootMatrix_commutator_step (K : Type*) [Field K] (p q : ℕ)
    {j k m : Fin (p + q)} (hjm : m ≠ j) : rootMatrix K p q j k * rootMatrix K p q k m - rootMatrix
    K p q k m * rootMatrix K p q j k = rootMatrix K p q j m := by
  unfold rootMatrix
  rw [single_mul_eq_one, single_mul_ne_one k m j k hjm, sub_zero]
/-- Finite set `Δ(k, t)` of off-diagonal compact root pairs `(j, k)` in the same sign block. -/
def compactRootSet (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := Finset.univ.filter (fun jk =>
    jk.1 ≠ jk.2 ∧ (jk.1.1 < p ↔ jk.2.1 < p))
/-- Finite set `Δ(p, t)` of noncompact root pairs `(j, k)` straddling opposite sign blocks. -/
def noncompactRootSet (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := Finset.univ.filter (fun jk
    => ¬ (jk.1.1 < p ↔ jk.2.1 < p))
/-- Every compact root vector `E_{j,k}` (`(j, k) ∈ Δ(k, t)`) has `θ_{p,q}`-eigenvalue `+1`. -/
theorem rootMatrix_compact_eigen (K : Type*) [Field K] [CharZero K] (p q : ℕ)
    {jk : Fin (p + q) × Fin (p + q)} (hjk : jk ∈ compactRootSet p q) : cartanInvolution K p q
    (rootMatrix K p q jk.1 jk.2) = rootMatrix K p q jk.1 jk.2 ∧ rootMatrix K p q jk.1 jk.2 ∈
    compactLieMod K p q := by
  have hs := (Finset.mem_filter.mp hjk).2.2
  refine ⟨Matrix.ext (fun i m => ?_), (mem_compactLieMod_iff K p q _).mpr (fun i m h =>
    by simp [rootMatrix, show ¬ (jk.1 = i ∧ jk.2 = m) from fun ⟨h1, h2⟩ => h (h1 ▸ h2 ▸ hs)])⟩
  rw [cartanInvolution_entry]
  exact (em (jk.1 = i ∧ jk.2 = m)).elim (fun ⟨h1, h2⟩ => by simp [h1 ▸ h2 ▸ hs])
    (fun him => by simp [rootMatrix, him])
/-- Every noncompact root vector `E_{j,k}` (`(j, k) ∈ Δ(p, t)`) has `θ_{p,q}`-eigenvalue `-1`. -/
theorem rootMatrix_noncompact_eigen (K : Type*) [Field K] [CharZero K] (p q : ℕ)
    {jk : Fin (p + q) × Fin (p + q)} (hjk : jk ∈ noncompactRootSet p q) : cartanInvolution K p q
    (rootMatrix K p q jk.1 jk.2) = -rootMatrix K p q jk.1 jk.2 ∧ rootMatrix K p q jk.1 jk.2 ∈
    noncompactLieMod K p q := by
  have hd := (Finset.mem_filter.mp hjk).2
  refine ⟨Matrix.ext (fun i m => ?_), (mem_noncompactLieMod_iff K p q _).mpr (fun i m h =>
    by simp [rootMatrix, show ¬ (jk.1 = i ∧ jk.2 = m) from fun ⟨h1, h2⟩ => hd (h1 ▸ h2 ▸ h)])⟩
  rw [cartanInvolution_entry, Matrix.neg_apply]
  exact (em (jk.1 = i ∧ jk.2 = m)).elim (fun ⟨h1, h2⟩ => by simp [h1 ▸ h2 ▸ hd])
    (fun him => by simp [rootMatrix, him])
private theorem diagPairs_card (n : ℕ) : (Finset.univ.filter (fun jk : Fin n × Fin n => jk.1 =
    jk.2)).card = n := by
  refine (Finset.card_bij (fun (i : Fin n) _ => (i, i))
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun jk hjk => ⟨jk.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp
      hjk).2⟩)).symm.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
/-- Exact cardinalities `|Δ(k, t)| = p(p - 1) + q(q - 1)` and `|Δ(p, t)| = 2 p q` (`1 ≤ p, q`). -/
theorem compact_and_noncompact_root_card {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : (compactRootSet p
    q).card = p * (p - 1) + q * (q - 1) ∧ (compactRootSet p q).card + (p + q) = p ^ 2 + q ^ 2 ∧
    (noncompactRootSet p q).card = 2 * p * q := by
  let D := Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) => jk.1 = jk.2)
  have hunion : compactRootSet p q ∪ D = Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) =>
    jk.1.1 < p ↔ jk.2.1 < p) := Finset.ext (fun ⟨j, k⟩ => by
    simp only [compactRootSet, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (em (j = k)).elim (fun h => by simp [h]) (fun h => by simp [h]))
  have hdisj : Disjoint (compactRootSet p q) D := Finset.disjoint_iff_ne.mpr (by
    rintro jk₁ h₁ jk₂ h₂ rfl
    exact (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2)
  have hadd : (compactRootSet p q).card + (p + q) = p ^ 2 + q ^ 2 := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, diagPairs_card, compactEntryPairs_card] at hc
    exact hc
  refine ⟨?_, hadd, noncompactEntryPairs_card p q⟩
  zify [hp, hq] at hadd ⊢
  linarith

/-! ## 3. Unitary `(p, q)`-Shuffles and Compact-Weyl Coset Factorization -/

/-- Intra-block monotonicity predicate defining unitary `(p, q)`-shuffles in `S_{p+q}`. -/
def IsUnitaryShuffle (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Prop := (∀ j k : Fin (p + q), j < k
    → k.1 < p → w.symm j < w.symm k) ∧ (∀ j k : Fin (p + q), p ≤ j.1 → j < k → w.symm j < w.symm k)
/-- The identity permutation in `S_{p+q}` is always a unitary `(p, q)`-shuffle. -/
theorem isUnitaryShuffle_one (p q : ℕ) : IsUnitaryShuffle p q (1 : Equiv.Perm (Fin (p + q))) :=
  ⟨fun _ _ hjk _ => hjk, fun _ _ _ hjk => hjk⟩
/-- Finite chamber cross-section `Sh(p, q)` of unitary `(p, q)`-shuffles in `S_{p+q}`. -/
def shuffleSet (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  @Finset.filter _ (IsUnitaryShuffle p q) (fun w =>
    inferInstanceAs (Decidable ((∀ j k : Fin (p + q), j < k → k.1 < p → w.symm j < w.symm k) ∧ (∀ j
      k : Fin (p + q), p ≤ j.1 → j < k → w.symm j < w.symm k)))) Finset.univ
private theorem mem_shuffleSet_iff {p q : ℕ} {w : Equiv.Perm (Fin (p + q))} : w ∈ shuffleSet p q ↔
    IsUnitaryShuffle p q w := by simp [shuffleSet]
/-- The `p`-element image `w⁻¹({0, ..., p - 1})` of the positive block under `w⁻¹`. -/
def shufflePosImage (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Finset (Fin (p + q)) :=
    (Finset.univ.filter (fun j : Fin (p + q) => j.1 < p)).image w.symm
/-- For every `w ∈ S_{p+q}`, `shufflePosImage p q w` belongs to `powersetCard p univ`. -/
theorem shufflePosImage_mem_powerset (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : shufflePosImage p q
    w ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))) := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ w.symm.injective).trans
    (posIndices_card p q)⟩
private theorem compl_card_of_card {p q : ℕ} {S : Finset (Fin (p + q))} (hS : S.card = p) :
    Sᶜ.card = q := by
  have h := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at h
  omega
/-- Canonical unitary `(p, q)`-shuffle reconstructed from a `p`-element subset `S`. -/
noncomputable def shuffleOfSubset (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) :
    Equiv.Perm (Fin (p + q)) := by
  have hSc : Sᶜ.card = q := Nat.add_left_cancel
    ((congrArg (· + Sᶜ.card) hS.symm).trans
      ((Finset.card_add_card_compl S).trans (Fintype.card_fin (p + q))))
  let vFun : Fin (p + q) → Fin (p + q) := fun j => if hj : j.1 < p then S.orderEmbOfFin hS ⟨j.1, hj⟩
    else Sᶜ.orderEmbOfFin hSc ⟨j.1 - p, by omega⟩
  have hinj : Function.Injective vFun := fun j₁ j₂ heq => by
    dsimp [vFun] at heq
    split_ifs at heq with h₁ h₂ h₂
    · exact Fin.ext (Fin.mk.inj_iff.mp ((S.orderEmbOfFin hS).injective heq))
    · exact False.elim (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc ⟨j₂.1 - p, by omega⟩)
        (heq ▸ Finset.orderEmbOfFin_mem S hS ⟨j₁.1, h₁⟩))
    · exact False.elim (Finset.mem_compl.mp (heq ▸ Finset.orderEmbOfFin_mem Sᶜ hSc
        ⟨j₁.1 - p, by omega⟩) (Finset.orderEmbOfFin_mem S hS ⟨j₂.1, h₂⟩))
    · have hv : j₁.1 - p = j₂.1 - p := congrArg Fin.val ((Sᶜ.orderEmbOfFin hSc).injective heq)
      exact Fin.ext (by omega)
  exact (Equiv.ofBijective vFun (Finite.injective_iff_bijective.mp hinj)).symm
/-- `shuffleOfSubset p q S hS` lies in `shuffleSet p q` and recovers `S` via `shufflePosImage`. -/
theorem shuffleOfSubset_mem_and_image (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) :
    shuffleOfSubset p q S hS ∈ shuffleSet p q ∧ shufflePosImage p q (shuffleOfSubset p q S hS) = S
    := by
  have hSc := compl_card_of_card hS
  have hpos : ∀ (j : Fin (p + q)) (hj : j.1 < p), (shuffleOfSubset p q S hS).symm j =
    S.orderEmbOfFin hS ⟨j.1, hj⟩ := fun j hj => by simp [shuffleOfSubset, hj]
  have hneg : ∀ (j : Fin (p + q)) (_ : ¬ j.1 < p),
      (shuffleOfSubset p q S hS).symm j = Sᶜ.orderEmbOfFin hSc ⟨j.1 - p, by omega⟩ :=
    fun j hj => by simp [shuffleOfSubset, hj]
  refine ⟨mem_shuffleSet_iff.mpr ⟨fun j k hjk hkp => ?_, fun j k hpj hjk => ?_⟩,
    Finset.eq_of_subset_of_card_le (fun x hx => ?_)
      (by rw [(Finset.mem_powersetCard.mp (shufflePosImage_mem_powerset p q _)).2, hS])⟩
  · rw [hpos j (lt_trans (show j.1 < k.1 from hjk) hkp), hpos k hkp]
    exact (S.orderEmbOfFin hS).strictMono hjk
  · have hlt : j.1 < k.1 := hjk
    rw [hneg j (by omega), hneg k (by omega)]
    exact (Sᶜ.orderEmbOfFin hSc).strictMono (Fin.mk_lt_mk.mpr (by omega))
  · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [hpos j (Finset.mem_filter.mp hj).2]
    exact Finset.orderEmbOfFin_mem S hS _
private theorem shuffle_eq_of_posImage_eq {p q : ℕ} {w₁ w₂ : Equiv.Perm (Fin (p + q))} (hw₁ :
    IsUnitaryShuffle p q w₁) (hw₂ : IsUnitaryShuffle p q w₂) (himg : shufflePosImage p q w₁ =
    shufflePosImage p q w₂) : w₁ = w₂ := by
  let S := shufflePosImage p q w₁
  have hS : S.card = p := (Finset.mem_powersetCard.mp (shufflePosImage_mem_powerset p q w₁)).2
  have hSc := compl_card_of_card hS
  have hpos_eq : ∀ w : Equiv.Perm (Fin (p + q)), IsUnitaryShuffle p q w →
      shufflePosImage p q w = S → (fun a : Fin p => w.symm ⟨a.1, by omega⟩) = S.orderEmbOfFin hS :=
    fun w hw hSw => Finset.orderEmbOfFin_unique hS (fun a => hSw ▸ Finset.mem_image.mpr
      ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
      (fun a₁ a₂ ha => hw.1 ⟨a₁.1, by omega⟩ ⟨a₂.1, by omega⟩ ha a₂.2)
  have hneg_eq : ∀ w : Equiv.Perm (Fin (p + q)), IsUnitaryShuffle p q w → shufflePosImage p q w = S
    →
      (fun b : Fin q => w.symm ⟨p + b.1, by omega⟩) = Sᶜ.orderEmbOfFin hSc :=
    fun w hw hSw => Finset.orderEmbOfFin_unique hSc (fun b => by
      rw [Finset.mem_compl, ← hSw, shufflePosImage, Finset.mem_image]
      rintro ⟨j, hj, hj_eq⟩
      have hv : j.1 = p + b.1 := congrArg Fin.val (w.symm.injective hj_eq)
      have hjp := (Finset.mem_filter.mp hj).2
      omega)
      (fun b₁ b₂ hb => hw.2 ⟨p + b₁.1, by omega⟩ ⟨p + b₂.1, by omega⟩ (Nat.le_add_right p b₁.1)
        (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (show b₁.1 < b₂.1 from hb) p)))
  refine Equiv.symm_bijective.injective (Equiv.ext (fun j => (em (j.1 < p)).elim (fun hj =>
    (congrFun (hpos_eq w₁ hw₁ rfl) ⟨j.1, hj⟩).trans (congrFun (hpos_eq w₂ hw₂ himg.symm) ⟨j.1,
    hj⟩).symm) (fun hj => ?_)))
  have he₁ := congrFun (hneg_eq w₁ hw₁ rfl) ⟨j.1 - p, by omega⟩
  have he₂ := congrFun (hneg_eq w₂ hw₂ himg.symm) ⟨j.1 - p, by omega⟩
  dsimp at he₁ he₂
  have hidx : (⟨p + (j.1 - p), by omega⟩ : Fin (p + q)) = j :=
    Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj))
  rw [hidx] at he₁ he₂
  exact he₁.trans he₂.symm
/-- Chamber cardinality `|Sh(p, q)| = (p + q).choose p` and `(p! q!) |Sh(p, q)| = (p + q)!`. -/
theorem shuffleSet_card_and_factorial (p q : ℕ) : (shuffleSet p q).card = (p + q).choose p ∧
    (p.factorial * q.factorial) * (shuffleSet p q).card = (p + q).factorial := by
  have hcard : (shuffleSet p q).card = (p + q).choose p := (Finset.card_bij
    (fun w _ => shufflePosImage p q w) (fun w _ => shufflePosImage_mem_powerset p q w)
    (fun _ hw₁ _ hw₂ himg => shuffle_eq_of_posImage_eq (mem_shuffleSet_iff.mp hw₁)
      (mem_shuffleSet_iff.mp hw₂) himg) (fun S hS =>
        let hc := (Finset.mem_powersetCard.mp hS).2
        ⟨shuffleOfSubset p q S hc, (shuffleOfSubset_mem_and_image p q S hc).1,
          (shuffleOfSubset_mem_and_image p q S hc).2⟩)).trans
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
  refine ⟨hcard, hcard ▸ (?_ : (p.factorial * q.factorial) * (p + q).choose p = _)⟩
  have hcomm : (p.factorial * q.factorial) * (p + q).choose p =
      (q + p).choose p * q.factorial * p.factorial := by
    rw [Nat.add_comm p q]
    ring
  exact hcomm.trans ((Nat.add_choose_mul_factorial_mul_factorial q p).trans
    (Nat.add_comm q p ▸ rfl))
/-- Compact Weyl subgroup predicate `u ∈ S_p × S_q` preserving the positive and negative blocks. -/
def IsCompactWeylPerm (p q : ℕ) (u : Equiv.Perm (Fin (p + q))) : Prop := ∀ i : Fin (p + q), (u i).1
    < p ↔ i.1 < p
/-- Finite set `W_K ≅ S_p × S_q` of block-preserving permutations in `S_{p+q}`. -/
def compactWeylSet (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  @Finset.filter _ (IsCompactWeylPerm p q) (fun u =>
    inferInstanceAs (Decidable (∀ i : Fin (p + q), (u i).1 < p ↔ i.1 < p))) Finset.univ
private theorem mem_compactWeylSet_iff {p q : ℕ} {u : Equiv.Perm (Fin (p + q))} : u ∈
    compactWeylSet p q ↔ IsCompactWeylPerm p q u := by simp [compactWeylSet]
private theorem posImage_mul_compact {p q : ℕ} {u w : Equiv.Perm (Fin (p + q))} (hu :
    IsCompactWeylPerm p q u) : shufflePosImage p q (u * w) = shufflePosImage p q w := by
  ext x
  simp only [shufflePosImage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  refine ⟨fun ⟨j, hjp, hx⟩ => ⟨u.symm j, ?_, hx⟩, fun ⟨j, hjp, hx⟩ => ⟨u j, (hu j).mpr hjp, ?_⟩⟩
  · have h := hu (u.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact h.mp hjp
  · rw [← hx]
    simp
/-- Unique factorization `σ = u * w` (`u ∈ S_p × S_q`, `w ∈ Sh(p, q)`) in `S_{p+q}`. -/
theorem existsUnique_coset_shuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : (∃! uw : Equiv.Perm
    (Fin (p + q)) × Equiv.Perm (Fin (p + q)), IsCompactWeylPerm p q uw.1 ∧ IsUnitaryShuffle p q
    uw.2 ∧ uw.1 * uw.2 = σ) := by
  let S := shufflePosImage p q σ
  have hS : S.card = p := (Finset.mem_powersetCard.mp (shufflePosImage_mem_powerset p q σ)).2
  let w₀ := shuffleOfSubset p q S hS
  have hw₀_mem := shuffleOfSubset_mem_and_image p q S hS
  have hw₀ : IsUnitaryShuffle p q w₀ := mem_shuffleSet_iff.mp hw₀_mem.1
  let u₀ := σ * w₀⁻¹
  have hu₀ : IsCompactWeylPerm p q u₀ := fun i => ⟨fun hlt => by
      have hm : w₀.symm i ∈ S := Finset.mem_image.mpr
        ⟨σ (w₀.symm i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
      rcases Finset.mem_image.mp (hw₀_mem.2.symm ▸ hm) with ⟨j, hj, he⟩
      exact (w₀.symm.injective he) ▸ (Finset.mem_filter.mp hj).2,
    fun hi => by
      have hm : w₀.symm i ∈ shufflePosImage p q w₀ := Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      rcases Finset.mem_image.mp (hw₀_mem.2 ▸ hm) with ⟨j, hj, he⟩
      have hσ : u₀ i = j := by simp [u₀, ← he]
      exact hσ ▸ (Finset.mem_filter.mp hj).2⟩
  refine ⟨(u₀, w₀), ⟨hu₀, hw₀, by simp [u₀]⟩, ?_⟩
  rintro ⟨u, w⟩ ⟨hu, hw, huw⟩
  dsimp at hu hw huw ⊢
  have hw_eq : w = w₀ := shuffle_eq_of_posImage_eq hw hw₀
    ((posImage_mul_compact hu).symm.trans ((congrArg (shufflePosImage p q) huw).trans
      hw₀_mem.2.symm))
  exact Prod.ext (by simp [u₀, ← huw, hw_eq]) hw_eq
/-- Exact cardinality `|W_K| = p! * q!` and unique shuffle representative in every right coset. -/
theorem compactWeylSet_card_and_coset (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : (compactWeylSet p
    q).card = p.factorial * q.factorial ∧ (∃! w : Equiv.Perm (Fin (p + q)), IsUnitaryShuffle p q w
    ∧ ∃ u : Equiv.Perm (Fin (p + q)), IsCompactWeylPerm p q u ∧ σ = u * w) := by
  have hbij : (compactWeylSet p q ×ˢ shuffleSet p q).card = (Finset.univ : Finset (Equiv.Perm (Fin
    (p + q)))).card := by
    refine Finset.card_bij (fun uw _ => uw.1 * uw.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro uw₁ h₁ uw₂ h₂ heq
      have hp₁ := Finset.mem_product.mp h₁
      have hp₂ := Finset.mem_product.mp h₂
      rcases existsUnique_coset_shuffle p q (uw₁.1 * uw₁.2) with ⟨_, _, huniq⟩
      exact (huniq uw₁ ⟨mem_compactWeylSet_iff.mp hp₁.1, mem_shuffleSet_iff.mp hp₁.2, rfl⟩).trans
        (huniq uw₂ ⟨mem_compactWeylSet_iff.mp hp₂.1, mem_shuffleSet_iff.mp hp₂.2, heq.symm⟩).symm
    · intro τ _
      rcases existsUnique_coset_shuffle p q τ with ⟨⟨u, w⟩, ⟨hu, hw, huw⟩, _⟩
      exact ⟨(u, w), Finset.mem_product.mpr ⟨mem_compactWeylSet_iff.mpr hu, mem_shuffleSet_iff.mpr
        hw⟩, huw⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ←
    (shuffleSet_card_and_factorial p q).2] at hbij
  refine ⟨Nat.eq_of_mul_eq_mul_right (Finset.card_pos.mpr ⟨1, mem_shuffleSet_iff.mpr
    (isUnitaryShuffle_one p q)⟩) hbij, ?_⟩
  rcases existsUnique_coset_shuffle p q σ with ⟨⟨u₀, w₀⟩, ⟨hu₀, hw₀, huw₀⟩, huniq⟩
  exact ⟨w₀, ⟨hw₀, u₀, hu₀, huw₀.symm⟩, fun w ⟨hw, u, hu, hσ⟩ => congrArg Prod.snd (huniq (u, w)
    ⟨hu, hw, hσ.symm⟩)⟩

/-! ## 4. Theta-Stable Borel Subalgebras `q_w = t ⊕ u_w` and Middle Degree -/

/-- Diagonal Cartan subalgebra `t ⊆ M_{p+q}(K)` of `K`-linear diagonal matrices. -/
def cartanDiagMod (K : Type*) [Field K] (p q : ℕ) :
    Submodule K (Matrix (Fin (p + q)) (Fin (p + q)) K) :=
  LinearMap.range (Matrix.diagonalLinearMap (Fin (p + q)) K K)
/-- Nilradical root set `Δ(u_w) = {(j, k) | w⁻¹(j) < w⁻¹(k)}`. -/
def nilradicalRootSet (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Finset (Fin (p + q) × Fin (p + q))
    := Finset.univ.filter (fun jk => w.symm jk.1 < w.symm jk.2)
/-- Compact nilradical root intersection `Δ(u_w ∩ k)`. -/
def compactNilRoots (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Finset (Fin (p + q) × Fin (p + q))
    := (nilradicalRootSet p q w).filter (fun jk => jk.1.1 < p ↔ jk.2.1 < p)
/-- Noncompact nilradical root intersection `Δ(u_w ∩ p)`. -/
def noncompactNilRoots (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Finset (Fin (p + q) × Fin (p +
    q)) := (nilradicalRootSet p q w).filter (fun jk => ¬ (jk.1.1 < p ↔ jk.2.1 < p))
/-- Nilradical submodule `u_w ⊆ M_{p+q}(K)` spanned by `E_{j,k}` for `(j, k) ∈ Δ(u_w)`. -/
def nilradicalMod (K : Type*) [Field K] (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    Submodule K (Matrix (Fin (p + q)) (Fin (p + q)) K) := Submodule.span K ((fun jk : Fin (p + q) ×
    Fin (p + q) => rootMatrix K p q jk.1 jk.2) '' (nilradicalRootSet p q w : Set (Fin (p + q) × Fin
    (p + q))))
/-- Theta-stable Borel subalgebra `q_w = t ⊕ u_w ⊆ M_{p+q}(K)`. -/
def borelMod (K : Type*) [Field K] (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    Submodule K (Matrix (Fin (p + q)) (Fin (p + q)) K) := cartanDiagMod K p q ⊔ nilradicalMod K p q
    w
private theorem mem_cartanDiagMod_iff (K : Type*) [Field K] (p q : ℕ)
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    X ∈ cartanDiagMod K p q ↔ ∀ j k : Fin (p + q), j ≠ k → X j k = 0 :=
  ⟨fun ⟨d, hd⟩ j k hjk => hd ▸ Matrix.diagonal_apply_ne _ hjk,
   fun hdiag => ⟨fun i => X i i, Matrix.ext (fun j k => (em (j = k)).elim (fun h => by simp [h])
     (fun h => by simp [Matrix.diagonal_apply_ne _ h, hdiag j k h]))⟩⟩
/-- The Cartan subalgebra `t` lies in `k`, satisfies `t ∩ p = ⊥`, and has dimension `p + q`. -/
theorem cartanDiagMod_sub_compact_disjoint (K : Type*) [Field K] [CharZero K] (p q : ℕ) :
    cartanDiagMod K p q ≤ compactLieMod K p q ∧ cartanDiagMod K p q ⊓ noncompactLieMod K p q = ⊥ ∧
    Module.finrank K (cartanDiagMod K p q) = p + q := by
  have hle : cartanDiagMod K p q ≤ compactLieMod K p q := fun X hX => (mem_compactLieMod_iff K p q
    X).mpr (fun j k h => (mem_cartanDiagMod_iff K p q X).mp hX j k (fun heq => h (heq ▸ Iff.rfl)))
  refine ⟨hle, eq_bot_iff.mpr (fun X hX => (Submodule.mem_bot K).mpr (Submodule.disjoint_def.mp
    (cartan_isCompl_decomp K p q).disjoint X (hle hX.1) hX.2)), (finrank_of_entrySupport K
    (Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) => jk.1 = jk.2)) (cartanDiagMod K p q)
    ?_ ?_).trans (diagPairs_card (p + q))⟩
  · rintro ⟨j, k⟩ hjk
    have heq : j = k := (Finset.mem_filter.mp hjk).2
    exact heq ▸ (mem_cartanDiagMod_iff K p q _).mpr (fun a b hab => by
      simp [show ¬ (j = a ∧ j = b) from fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)])
  · exact fun X hX j k hjk => (mem_cartanDiagMod_iff K p q X).mp hX j k (fun heq => hjk
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
private theorem mem_nilradicalMod_iff (K : Type*) [Field K] (p q : ℕ)
    (w : Equiv.Perm (Fin (p + q))) (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    X ∈ nilradicalMod K p q w ↔ ∀ j k : Fin (p + q), w.symm k ≤ w.symm j → X j k = 0 :=
  ⟨fun hX => Submodule.span_induction (by
      rintro Y ⟨⟨a, b⟩, hab, rfl⟩ j k hle
      have hlt := (Finset.mem_filter.mp hab).2
      simp [rootMatrix, show ¬ (a = j ∧ b = k) from
        fun ⟨h1, h2⟩ => not_lt_of_ge hle (h1 ▸ h2 ▸ hlt)])
      (fun _ _ _ => rfl) (fun _ _ _ _ ih₁ ih₂ j k hle => by simp [ih₁ j k hle, ih₂ j k hle])
      (fun _ _ _ ih j k hle => by simp [ih j k hle]) hX,
   fun hzero => by
    rw [Matrix.matrix_eq_sum_single X]
    refine Submodule.sum_mem _ (fun j _ => Submodule.sum_mem _ (fun k _ => ?_))
    by_cases hlt : w.symm j < w.symm k
    · rw [← show X j k • Matrix.single j k (1 : K) = Matrix.single j k (X j k) from
        Matrix.ext (fun _ _ => by simp [Matrix.single_apply])]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, k),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
    · rw [hzero j k (le_of_not_gt hlt), Matrix.single_zero]
      exact Submodule.zero_mem _⟩
private theorem mem_borelMod_iff (K : Type*) [Field K] (p q : ℕ) (w : Equiv.Perm (Fin (p + q)))
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    X ∈ borelMod K p q w ↔ ∀ j k : Fin (p + q), w.symm k < w.symm j → X j k = 0 := by
  refine ⟨fun hX j k hlt => ?_, fun hzero => ?_⟩
  · rcases Submodule.mem_sup.mp hX with ⟨D, hD, U, hU, rfl⟩
    have hD0 := (mem_cartanDiagMod_iff K p q D).mp hD j k (fun h => lt_irrefl _ (h ▸ hlt))
    rw [Matrix.add_apply, hD0, (mem_nilradicalMod_iff K p q w U).mp hU j k (le_of_lt hlt), add_zero]
  · rw [borelMod, Submodule.mem_sup]
    let D := Matrix.diagonal (fun i => X i i)
    refine ⟨D, ⟨fun i => X i i, rfl⟩, X - D,
      (mem_nilradicalMod_iff K p q w _).mpr (fun j k hle => ?_), by simp⟩
    exact (em (j = k)).elim (fun h => by simp [D, h]) (fun h => by
      simp [D, Matrix.diagonal_apply_ne _ h, hzero j k (lt_of_le_of_ne hle (fun heq => h
        (w.symm.injective heq.symm)))])
/-- Direct-sum decomposition `q_w = t ⊕ u_w` and `θ_{p,q}`-stability of `q_w`. -/
theorem borelMod_decomp_and_theta (K : Type*) [Field K] (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    cartanDiagMod K p q ⊔ nilradicalMod K p q w = borelMod K p q w ∧ cartanDiagMod K p q ⊓
      nilradicalMod K p q w = ⊥ ∧
      (∀ X ∈ borelMod K p q w, cartanInvolution K p q X ∈ borelMod K p q w) := by
  refine ⟨rfl, eq_bot_iff.mpr (fun X hX => (Submodule.mem_bot K).mpr (Matrix.ext (fun j k => ?_))),
    fun X hX => (mem_borelMod_iff K p q w _).mpr (fun j k hlt => ?_)⟩
  · exact (em (j = k)).elim (fun h => h ▸ (mem_nilradicalMod_iff K p q w X).mp hX.2 j j (le_refl
      _)) (fun h => (mem_cartanDiagMod_iff K p q X).mp hX.1 j k h)
  · rw [cartanInvolution_entry, (mem_borelMod_iff K p q w X).mp hX j k hlt]
    simp
/-- `θ_{p,q}`-stability of `u_w` and Lie-bracket closure of both `u_w` and `q_w`. -/
theorem nilradical_and_borel_lieBracket (K : Type*) [Field K] (p q : ℕ)
    (w : Equiv.Perm (Fin (p + q))) {U₁ U₂ X₁ X₂ : Matrix (Fin (p + q)) (Fin (p + q)) K}
    (hU₁ : U₁ ∈ nilradicalMod K p q w) (hU₂ : U₂ ∈ nilradicalMod K p q w)
    (hX₁ : X₁ ∈ borelMod K p q w) (hX₂ : X₂ ∈ borelMod K p q w) :
    cartanInvolution K p q U₁ ∈ nilradicalMod K p q w ∧ U₁ * U₂ - U₂ * U₁ ∈ nilradicalMod K p q w
      ∧ X₁ * X₂ - X₂ * X₁ ∈ borelMod K p q w := by
  rw [mem_nilradicalMod_iff] at hU₁ hU₂
  rw [mem_borelMod_iff] at hX₁ hX₂
  have hmU : ∀ A B : Matrix (Fin (p + q)) (Fin (p + q)) K, (∀ j k, w.symm k ≤ w.symm j → A j k = 0)
    → (∀ j k, w.symm k ≤ w.symm j → B j k = 0) → A * B ∈ nilradicalMod K p q w := fun A B hA hB =>
    (mem_nilradicalMod_iff K p q w _).mpr (fun j k hle => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun m _ => (em (w.symm m ≤ w.symm j)).elim
        (fun h => by rw [hA j m h, zero_mul])
        (fun h => by rw [hB m k (le_trans hle (le_of_lt (lt_of_not_ge h))), mul_zero])))
  have hmB : ∀ A B : Matrix (Fin (p + q)) (Fin (p + q)) K, (∀ j k, w.symm k < w.symm j → A j k = 0)
    → (∀ j k, w.symm k < w.symm j → B j k = 0) → A * B ∈ borelMod K p q w := fun A B hA hB =>
    (mem_borelMod_iff K p q w _).mpr (fun j k hlt => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun m _ => (em (w.symm m < w.symm j)).elim
        (fun h => by rw [hA j m h, zero_mul])
        (fun h => by rw [hB m k (lt_of_lt_of_le hlt (le_of_not_gt h)), mul_zero])))
  refine ⟨(mem_nilradicalMod_iff K p q w _).mpr (fun j k hle => ?_), Submodule.sub_mem _ (hmU U₁ U₂
    hU₁ hU₂) (hmU U₂ U₁ hU₂ hU₁), Submodule.sub_mem _ (hmB X₁ X₂ hX₁ hX₂) (hmB X₂ X₁ hX₂ hX₁)⟩
  rw [cartanInvolution_entry, hU₁ j k hle]
  simp
private theorem half_swap_split_card {n : ℕ} (R : Finset (Fin n × Fin n)) (w : Equiv.Perm (Fin n))
    (hne : ∀ jk ∈ R, jk.1 ≠ jk.2) (hsymm : ∀ jk ∈ R, Prod.swap jk ∈ R) : 2 * (R.filter (fun jk =>
    w.symm jk.1 < w.symm jk.2)).card = R.card := by
  let P := R.filter (fun jk => w.symm jk.1 < w.symm jk.2)
  have hun : P ∪ P.image Prod.swap = R := Finset.ext (fun ⟨j, k⟩ => by
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun h => h.elim And.left (fun ⟨ab, ⟨hm, _⟩, heq⟩ => heq ▸ hsymm ab hm), fun hR =>
      (lt_or_gt_of_ne (w.symm.injective.ne (hne (j, k) hR))).imp (fun hlt => ⟨hR, hlt⟩) (fun hgt =>
      ⟨(k, j), ⟨hsymm (j, k) hR, hgt⟩, rfl⟩)⟩)
  have hdj : Disjoint P (P.image Prod.swap) := Finset.disjoint_iff_ne.mpr (by
    rintro ⟨j, k⟩ h₁ _ h₂ rfl
    rcases Finset.mem_image.mp h₂ with ⟨⟨a, b⟩, hab, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp hab).2)
  have hc := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injective _ Prod.swap_injective] at hc
  change 2 * P.card = R.card
  omega
private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := (congrArg (2 * ·)
    (Nat.choose_two_right n)).trans (Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n))
/-- Nilradical dimension `dim_K u_w = (p + q).choose 2` and `2 dim_K u_w = (p + q)(p + q - 1)`. -/
theorem nilradical_card_and_finrank (K : Type*) [Field K] {p q : ℕ} (hpq : 1 ≤ p + q)
    (w : Equiv.Perm (Fin (p + q))) : (nilradicalRootSet p q w).card = (p + q).choose 2 ∧
    Module.finrank K (nilradicalMod K p q w) = (p + q).choose 2 ∧ 2 * Module.finrank K
    (nilradicalMod K p q w) = (p + q) * (p + q - 1) := by
  let R := Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) => jk.1 ≠ jk.2)
  let D := Finset.univ.filter (fun jk : Fin (p + q) × Fin (p + q) => jk.1 = jk.2)
  have hRD : R.card + (p + q) = (p + q) * (p + q) := by
    have hc := congrArg Finset.card (show R ∪ D = Finset.univ from Finset.ext (fun ⟨j, k⟩ =>
      by simp [R, D, ne_or_eq j k]))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h₁ h₂ => h₁ h₂)),
      diagPairs_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    exact hc
  have heq : nilradicalRootSet p q w = R.filter (fun jk => w.symm jk.1 < w.symm jk.2) :=
    Finset.ext (fun _ => by
      simp only [nilradicalRootSet, R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨fun he => lt_irrefl _ (he ▸ h), h⟩, And.right⟩)
  have h2 := half_swap_split_card R w (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.symm⟩)
  rw [← heq] at h2
  have hch := two_mul_choose_two (p + q)
  have hcard : (nilradicalRootSet p q w).card = (p + q).choose 2 := by
    zify [hpq] at hRD h2 hch ⊢
    linarith
  have hfin : Module.finrank K (nilradicalMod K p q w) = (nilradicalRootSet p q w).card :=
    finrank_of_entrySupport K (nilradicalRootSet p q w) _ (fun jk hjk => Submodule.subset_span ⟨jk,
    hjk, rfl⟩) (fun X hX j k hjk => (mem_nilradicalMod_iff K p q w X).mp hX j k (le_of_not_gt (fun
    hlt => hjk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))))
  rw [hcard] at hfin
  exact ⟨hcard, hfin, by rw [hfin, two_mul_choose_two]⟩
/-- Compact nilradical cardinality and `2 dim_K (u_w ∩ k) = p(p - 1) + q(q - 1)` (`1 ≤ p, q`). -/
theorem compactNil_card_and_finrank (K : Type*) [Field K] [CharZero K] {p q : ℕ} (hp : 1 ≤ p) (hq :
    1 ≤ q) (w : Equiv.Perm (Fin (p + q))) : (compactNilRoots p q w).card = p.choose 2 + q.choose 2
    ∧ 2 * Module.finrank K ↥(nilradicalMod K p q w ⊓ compactLieMod K p q) = p * (p - 1) + q * (q -
    1) := by
  have heq : compactNilRoots p q w =
      (compactRootSet p q).filter (fun jk => w.symm jk.1 < w.symm jk.2) := Finset.ext (fun _ => by
    simp only [compactNilRoots, nilradicalRootSet, compactRootSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hlt, hs⟩ => ⟨ ⟨fun he => lt_irrefl _ (he ▸ hlt), hs⟩, hlt⟩, fun ⟨ ⟨_, hs⟩, hlt⟩ =>
      ⟨hlt, hs⟩⟩)
  have h2 := half_swap_split_card (compactRootSet p q) w (fun _ h => (Finset.mem_filter.mp h).2.1)
    (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1.symm,
    (Finset.mem_filter.mp h).2.2.symm⟩)
  rw [← heq, (compact_and_noncompact_root_card hp hq).1] at h2
  have hp2 := two_mul_choose_two p
  have hq2 := two_mul_choose_two q
  have hfin : Module.finrank K ↥(nilradicalMod K p q w ⊓ compactLieMod K p q) = (compactNilRoots p
    q w).card := finrank_of_entrySupport K (compactNilRoots p q w) (nilradicalMod K p q w ⊓
    compactLieMod K p q) (fun jk hjk => ⟨Submodule.subset_span ⟨jk, (Finset.mem_filter.mp hjk).1,
    rfl⟩, (mem_compactLieMod_iff K p q _).mpr (fun i j h => by
          simp [show ¬ (jk.1 = i ∧ jk.2 = j) from fun ⟨h1, h2⟩ => h (h1 ▸ h2 ▸
            (Finset.mem_filter.mp hjk).2)])⟩)
      (fun X hX j k hjk => (em (w.symm j < w.symm k)).elim (fun hlt => (mem_compactLieMod_iff K p q
        X).mp hX.2 j k (fun hh => hjk (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt⟩, hh⟩))) (fun hlt => (mem_nilradicalMod_iff K p q w X).mp hX.1 j k
        (le_of_not_gt hlt)))
  exact ⟨by omega, by rw [hfin, h2]⟩
/-- Vogan–Zuckerman middle cohomological degree `S(w) = |Δ(u_w ∩ p)|`. -/
def middleDegree (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : ℕ := (noncompactNilRoots p q w).card
/-- The middle cohomological degree `S(w) = dim_K (u_w ∩ p) = p * q` is independent of `w`. -/
theorem middleDegree_eq_mul (K : Type*) [Field K] [CharZero K] (p q : ℕ) (w : Equiv.Perm (Fin (p +
    q))) : (noncompactNilRoots p q w).card = p * q ∧ middleDegree p q w = p * q ∧ Module.finrank K
    ↥(nilradicalMod K p q w ⊓ noncompactLieMod K p q) = p * q := by
  have heq : noncompactNilRoots p q w = (noncompactRootSet p q).filter (fun jk => w.symm jk.1 <
    w.symm jk.2) :=
    Finset.ext (fun _ => by
      simp only [noncompactNilRoots, nilradicalRootSet, noncompactRootSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact and_comm)
  have h2 := half_swap_split_card (noncompactRootSet p q) w (fun _ h he => (Finset.mem_filter.mp
    h).2 (he ▸ Iff.rfl)) (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh =>
    (Finset.mem_filter.mp h).2 hh.symm⟩)
  rw [← heq, show (noncompactRootSet p q).card = 2 * p * q from noncompactEntryPairs_card p q,
    Nat.mul_assoc] at h2
  have hcard : (noncompactNilRoots p q w).card = p * q := Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two
    h2
  have hfin : Module.finrank K ↥(nilradicalMod K p q w ⊓ noncompactLieMod K p q) =
    (noncompactNilRoots p q w).card := by
    refine finrank_of_entrySupport K (noncompactNilRoots p q w) (nilradicalMod K p q w ⊓
      noncompactLieMod K p q) (fun jk hjk => ⟨Submodule.subset_span ⟨jk, (Finset.mem_filter.mp
      hjk).1, rfl⟩, (mem_noncompactLieMod_iff K p q _).mpr (fun i j h => by
          simp [show ¬ (jk.1 = i ∧ jk.2 = j) from fun ⟨h1, h2⟩ => (Finset.mem_filter.mp hjk).2 (h1
            ▸ h2 ▸ h)])⟩) (fun X hX j k hjk => ?_)
    exact (em (w.symm j < w.symm k)).elim (fun hlt => (mem_noncompactLieMod_iff K p q X).mp hX.2 j
      k (of_not_not (fun hh => hjk (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ
      _, hlt⟩, hh⟩)))) (fun hlt => (mem_nilradicalMod_iff K p q w X).mp hX.1 j k (le_of_not_gt
      hlt))
  exact ⟨hcard, hcard, hfin.trans hcard⟩
private theorem card_symm_lt {n : ℕ} (e : Equiv.Perm (Fin n)) (j : Fin n) : (Finset.univ.filter
    (fun k : Fin n => e.symm k < e.symm j)).card = (e.symm j).1 :=
  (Finset.card_bij (fun k _ => e.symm k)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h => e.symm.injective h)
    (fun m hm => ⟨e m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hm).2⟩, by simp⟩)).trans (card_lt_fin (e.symm j))
/-- Pairwise distinctness `q_{w₁} = q_{w₂} ↔ w₁ = w₂` and chamber count `(p + q).choose p`. -/
theorem borelMod_inj_and_chamber_card (K : Type*) [Field K] (p q : ℕ)
    (w₁ w₂ : Equiv.Perm (Fin (p + q))) : (borelMod K p q w₁ = borelMod K p q w₂ ↔ w₁ = w₂) ∧
    ((shuffleSet p q).image (borelMod K p q)).card = (p + q).choose p := by
  have hinj : Function.Injective (borelMod K p q) := fun a b hab => by
    have hms : ∀ (e : Equiv.Perm (Fin (p + q))) (j k : Fin (p + q)), ¬ e.symm k < e.symm j →
      rootMatrix K p q j k ∈ borelMod K p q e := fun e j k hnlt => (mem_borelMod_iff K p q e _).mpr
      (fun r s hrs =>
        by simp [rootMatrix, show ¬ (j = r ∧ k = s) from fun ⟨h1, h2⟩ => hnlt (h1 ▸ h2 ▸ hrs)])
    have hlt_iff : ∀ j k : Fin (p + q), a.symm k < a.symm j ↔ b.symm k < b.symm j := fun j k =>
      ⟨fun ha => of_not_not (fun hb => by
        have hz := (mem_borelMod_iff K p q a _).mp (hab ▸ hms b j k hb) j k ha
        simp [rootMatrix] at hz),
       fun hb => of_not_not (fun ha => by
        have hz := (mem_borelMod_iff K p q b _).mp (hab ▸ hms a j k ha) j k hb
        simp [rootMatrix] at hz)⟩
    refine Equiv.symm_bijective.injective (Equiv.ext (fun j => Fin.ext ?_))
    have hfilt : Finset.univ.filter (fun k : Fin (p + q) => a.symm k < a.symm j) =
      Finset.univ.filter (fun k : Fin (p + q) => b.symm k < b.symm j) :=
      Finset.ext (fun k => by simp [hlt_iff j k])
    rw [← card_symm_lt a j, hfilt, card_symm_lt b j]
  exact ⟨⟨fun h => hinj h, fun h => h ▸ rfl⟩,
    by rw [Finset.card_image_of_injective _ hinj, (shuffleSet_card_and_factorial p q).1]⟩

/-! ## 5. Good Range, Hodge Bidegree, Bottom `K`-Types, and Middle Cohomology -/

/-- Coroot evaluation `⟨μ, α_{j,k}^∨⟩ = μ_j - μ_k` on rational weights `μ : Fin (p + q) → ℚ`. -/
def corootEval (p q : ℕ) (μ : Fin (p + q) → ℚ) (jk : Fin (p + q) × Fin (p + q)) : ℚ := μ jk.1 - μ
    jk.2
/-- Half-sum `ρ_w = (1/2) ∑_{α ∈ Δ(u_w)} α` of positive roots of `q_w`. -/
def rhoBorel (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Fin (p + q) → ℚ := fun i => (2⁻¹ : ℚ) * ∑
    jk ∈ nilradicalRootSet p q w, ((if i = jk.1 then (1 : ℚ) else 0) - (if i = jk.2 then 1 else 0))
/-- Compact half-sum `ρ(u_w ∩ k) = (1/2) ∑_{α ∈ Δ(u_w ∩ k)} α`. -/
def rhoCompact (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Fin (p + q) → ℚ := fun i => (2⁻¹ : ℚ) * ∑
    jk ∈ compactNilRoots p q w, ((if i = jk.1 then (1 : ℚ) else 0) - (if i = jk.2 then 1 else 0))
/-- Noncompact half-sum `ρ(u_w ∩ p) = (1/2) ∑_{α ∈ Δ(u_w ∩ p)} α`. -/
def rhoNoncompact (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Fin (p + q) → ℚ := fun i => (2⁻¹ : ℚ)
    * ∑ jk ∈ noncompactNilRoots p q w, ((if i = jk.1 then (1 : ℚ) else 0) - (if i = jk.2 then 1
    else 0))
private theorem rhoBorel_apply_eq (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (i : Fin (p + q)) :
    rhoBorel p q w i = ((p : ℚ) + (q : ℚ) - 1 - 2 * ((w.symm i).1 : ℚ)) * (2⁻¹ : ℚ) := by
  unfold rhoBorel
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  let A := (nilradicalRootSet p q w).filter (fun jk => i = jk.1)
  let B := (nilradicalRootSet p q w).filter (fun jk => i = jk.2)
  let U := Finset.univ.filter (fun m : Fin (p + q) => w.symm i < m)
  have hAU : A.card = U.card := Finset.card_bij (fun jk _ => w.symm jk.2)
    (fun jk hjk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjk).2 ▸
      (Finset.mem_filter.mp (Finset.mem_filter.mp hjk).1).2⟩)
    (fun _ h₁ _ h₂ heq => Prod.ext ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp
      h₂).2) (w.symm.injective heq))
    (fun m hm => ⟨(i, w m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hm).2⟩, rfl⟩, by simp⟩)
  have hBV : B.card = (w.symm i).1 := (Finset.card_bij (fun jk _ => jk.1)
    (fun jk hjk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjk).2 ▸
      (Finset.mem_filter.mp (Finset.mem_filter.mp hjk).1).2⟩)
    (fun _ h₁ _ h₂ heq => Prod.ext heq ((Finset.mem_filter.mp h₁).2.symm.trans
      (Finset.mem_filter.mp h₂).2))
    (fun k hk => ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hk).2⟩, rfl⟩, rfl⟩)).trans (card_symm_lt w i)
  have hUc : Uᶜ = insert (w.symm i) (Finset.univ.filter (fun m : Fin (p + q) => m < w.symm i)) :=
    Finset.ext (fun m => by
      simp only [U, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_lt]
      exact ⟨eq_or_lt_of_le, fun h => h.elim le_of_eq le_of_lt⟩)
  have hsum := Finset.card_add_card_compl U
  have hnot : w.symm i ∉ Finset.univ.filter (fun m : Fin (p + q) => m < w.symm i) := fun h =>
    lt_irrefl (w.symm i) (Finset.mem_filter.mp h).2
  rw [hUc, Finset.card_insert_of_notMem hnot, card_lt_fin (w.symm i), Fintype.card_fin] at hsum
  change (2⁻¹ : ℚ) * ((A.card : ℚ) - (B.card : ℚ)) = _
  rw [hAU, hBV]
  have hqUV : (U.card : ℚ) + ((w.symm i).1 : ℚ) + 1 = (p : ℚ) + (q : ℚ) := by
    exact_mod_cast (by omega : U.card + (w.symm i).1 + 1 = p + q)
  linarith
private theorem root_half_sum_zero {n : ℕ} (S : Finset (Fin n × Fin n)) : ∑ r : Fin n, (2⁻¹ : ℚ) *
    (∑ jk ∈ S, ((if r = jk.1 then (1 : ℚ) else 0) - (if r = jk.2 then 1 else 0))) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [Finset.sum_sub_distrib]
/-- Tracelessness of `ρ_w`, `ρ(u_w ∩ k)`, splitting `ρ_k + ρ_p = ρ_w`, and `2 ρ_w` formula. -/
theorem rho_sum_zero_and_split (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (i : Fin (p + q)) : (∑ r :
    Fin (p + q), rhoBorel p q w r = 0) ∧ (∑ r : Fin (p + q), rhoCompact p q w r = 0) ∧ rhoCompact p
    q w + rhoNoncompact p q w = rhoBorel p q w ∧ 2 * rhoBorel p q w i = (p : ℚ) + (q : ℚ) - 1 - 2 *
    ((w.symm i).1 : ℚ) := by
  refine ⟨root_half_sum_zero _, root_half_sum_zero _, funext (fun r => ?_), ?_⟩
  · have hun : compactNilRoots p q w ∪ noncompactNilRoots p q w = nilradicalRootSet p q w :=
      Finset.ext (fun jk => by
        simp only [compactNilRoots, noncompactNilRoots, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (em (jk.1.1 < p ↔ jk.2.1 < p)).imp (fun
          hs => ⟨h, hs⟩) (fun hd => ⟨h, hd⟩)⟩)
    have hdj : Disjoint (compactNilRoots p q w) (noncompactNilRoots p q w) :=
      Finset.disjoint_filter.mpr (fun _ _ hs hd => hd hs)
    simp only [Pi.add_apply, rhoCompact, rhoNoncompact, rhoBorel, ← mul_add]
    rw [← Finset.sum_union hdj, hun]
  · rw [rhoBorel_apply_eq]
    ring
/-- Harish-Chandra infinitesimal parameter `Λ(w, λ) = λ + ρ_w` of `A_{q_w}(λ)`. -/
def infinitesimalParam (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (lam : Fin (p + q) → ℤ) : Fin (p +
    q) → ℚ := fun i => (lam i : ℚ) + rhoBorel p q w i
/-- Vogan–Zuckerman good-range dominance `⟨λ + ρ_w, α^∨⟩ > 0` for all `α ∈ Δ(u_w)`. -/
def IsInGoodRange (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (lam : Fin (p + q) → ℤ) : Prop := ∀ jk ∈
    nilradicalRootSet p q w, 0 < corootEval p q (infinitesimalParam p q w lam) jk
/-- Weakly fair dominance `⟨λ, α^∨⟩ ≥ 0` for all `α ∈ Δ(u_w)`. -/
def IsWeaklyFair (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (lam : Fin (p + q) → ℤ) : Prop := ∀ jk ∈
    nilradicalRootSet p q w, 0 ≤ corootEval p q (fun i => (lam i : ℚ)) jk
/-- Regularity predicate `Λ_j ≠ Λ_k` (`j ≠ k`) on rational Cartan weights. -/
def IsRegularParam (p q : ℕ) (μ : Fin (p + q) → ℚ) : Prop := Function.Injective μ
/-- Weakly fair weights `λ` lie in the good range with `⟨λ + ρ_w, α^∨⟩ ≥ 1` and regular `Λ`. -/
theorem weaklyFair_goodRange_corootEval (p q : ℕ) (w : Equiv.Perm (Fin (p + q)))
    {lam : Fin (p + q) → ℤ} (hwf : IsWeaklyFair p q w lam) : IsInGoodRange p q w lam ∧
    IsRegularParam p q (infinitesimalParam p q w lam) ∧ ∀ jk ∈ nilradicalRootSet p q w, (1 : ℚ) ≤
    corootEval p q (infinitesimalParam p q w lam) jk := by
  have hge : ∀ jk ∈ nilradicalRootSet p q w, (1 : ℚ) ≤ corootEval p q (infinitesimalParam p q w
    lam) jk := fun jk hjk => by
    have hq : ((w.symm jk.1).1 : ℚ) + 1 ≤ ((w.symm jk.2).1 : ℚ) := by
      exact_mod_cast (show (w.symm jk.1).1 + 1 ≤ (w.symm jk.2).1 from (Finset.mem_filter.mp hjk).2)
    have hw := hwf jk hjk
    simp only [corootEval, infinitesimalParam, rhoBorel_apply_eq] at hw ⊢
    linarith
  refine ⟨fun jk hjk => lt_of_lt_of_le zero_lt_one (hge jk hjk), fun j k hjk => ?_, hge⟩
  by_contra hne
  rcases lt_or_gt_of_ne (w.symm.injective.ne hne) with hlt | hgt
  · linarith [hge (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩),
      show corootEval p q (infinitesimalParam p q w lam) (j, k) = 0 by simp [corootEval, hjk]]
  · linarith [hge (k, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩),
      show corootEval p q (infinitesimalParam p q w lam) (k, j) = 0 by simp [corootEval, hjk]]
/-- The trivial character `λ = 0` is weakly fair, in the good range, and has regular `ρ_w`. -/
theorem zero_weaklyFair_and_goodRange (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : IsWeaklyFair p q w
    0 ∧ IsInGoodRange p q w 0 ∧ IsRegularParam p q (infinitesimalParam p q w 0) := by
  have hwf : IsWeaklyFair p q w 0 := fun _ _ => by simp [corootEval]
  exact ⟨hwf, (weaklyFair_goodRange_corootEval p q w hwf).1, (weaklyFair_goodRange_corootEval p q w
    hwf).2.1⟩
/-- Holomorphic Hodge degree `r(w) = |{(j, k) ∈ Δ(u_w) | j < p ≤ k}|`. -/
def holomorphicDegree (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : ℕ := ((nilradicalRootSet p q
    w).filter (fun jk => jk.1.1 < p ∧ p ≤ jk.2.1)).card
/-- Antiholomorphic Hodge degree `s(w) = |{(j, k) ∈ Δ(u_w) | p ≤ j ∧ k < p}|`. -/
def antiholomorphicDegree (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : ℕ := ((nilradicalRootSet p q
    w).filter (fun jk => p ≤ jk.1.1 ∧ jk.2.1 < p)).card
/-- The Hodge bidegree `(r(w), s(w))` satisfies `r(w) + s(w) = p q` for every `w ∈ S_{p+q}`. -/
theorem hodgeBidegree_sum_eq_mul (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : holomorphicDegree p q w
    + antiholomorphicDegree p q w = p * q ∧ holomorphicDegree p q w ≤ p * q ∧ antiholomorphicDegree
    p q w ≤ p * q := by
  let H := (nilradicalRootSet p q w).filter (fun jk => jk.1.1 < p ∧ p ≤ jk.2.1)
  let A := (nilradicalRootSet p q w).filter (fun jk => p ≤ jk.1.1 ∧ jk.2.1 < p)
  have hun : H ∪ A = noncompactNilRoots p q w := Finset.ext (fun ⟨j, k⟩ => by
    simp only [H, A, noncompactNilRoots, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨h1, _, _⟩ => ⟨h1, by omega⟩) (fun ⟨h1, _, _⟩ => ⟨h1, by omega⟩),
      fun ⟨h1, _⟩ => (lt_or_ge j.1 p).imp (fun hj => ⟨h1, hj, by omega⟩)
        (fun hj => ⟨h1, hj, by omega⟩)⟩)
  have hdj : Disjoint H A := Finset.disjoint_filter.mpr (fun _ _ _ _ => by omega)
  have hsum : holomorphicDegree p q w + antiholomorphicDegree p q w = p * q := by
    change H.card + A.card = p * q
    rw [← Finset.card_union_of_disjoint hdj, hun, (middleDegree_eq_mul ℚ p q w).1]
  exact ⟨hsum, by omega, by omega⟩
private theorem holomorphicDegree_rankOne_eq (p : ℕ) (w : Equiv.Perm (Fin (p + 1))) :
    holomorphicDegree p 1 w = (w.symm ⟨p, Nat.lt_succ_self p⟩).1 := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  unfold holomorphicDegree
  rw [← card_symm_lt w ip]
  refine Finset.card_bij (fun jk _ => jk.1) ?_ ?_ ?_
  · rintro ⟨j, k⟩ hjk
    simp only [nilradicalRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
    exact (show k = ip from Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp k.2) hjk.2.2)) ▸ hjk.1
  · rintro ⟨j₁, k₁⟩ ha ⟨j₂, k₂⟩ hb h
    simp only [Finset.mem_filter] at ha hb
    exact Prod.ext h (Fin.ext ((Nat.le_antisymm (Nat.lt_succ_iff.mp k₁.2) ha.2.2).trans
      (Nat.le_antisymm (Nat.lt_succ_iff.mp k₂.2) hb.2.2).symm))
  · intro j hj
    have hlt : w.symm j < w.symm ip := (Finset.mem_filter.mp hj).2
    have hjne : j.1 ≠ p := fun he => lt_irrefl _ ((show j = ip from Fin.ext he) ▸ hlt)
    refine ⟨(j, ip), ?_, rfl⟩
    simp only [nilradicalRootSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hlt, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjne, le_refl p⟩
/-- At rank one (`q = 1`), `r(w)` bijects `Sh(p, 1)` onto `{0, ..., p}`. -/
theorem rankOne_holomorphicDegree_bij (p : ℕ) : (shuffleSet p 1).image (holomorphicDegree p 1) =
    Finset.range (p + 1) ∧ ∀ r ≤ p, (∃! w : Equiv.Perm (Fin (p + 1)), IsUnitaryShuffle p 1 w ∧
    holomorphicDegree p 1 w = r) := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hex : ∀ r ≤ p, (∃! w : Equiv.Perm (Fin (p + 1)), IsUnitaryShuffle p 1 w ∧ holomorphicDegree
    p 1 w = r) := fun r hr => by
    let kr : Fin (p + 1) := ⟨r, by omega⟩
    let S : Finset (Fin (p + 1)) := ({kr} : Finset (Fin (p + 1)))ᶜ
    have hS : S.card = p := by
      have hc := Finset.card_add_card_compl ({kr} : Finset (Fin (p + 1)))
      rw [Finset.card_singleton, Fintype.card_fin] at hc
      exact Nat.add_left_cancel (hc.trans (Nat.add_comm p 1))
    let w₀ := shuffleOfSubset p 1 S hS
    have hw₀ := shuffleOfSubset_mem_and_image p 1 S hS
    have hip_not_pos : ∀ w : Equiv.Perm (Fin (p + 1)), w.symm ip ∉ shufflePosImage p 1 w :=
      fun w hm => by
        rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
        exact Nat.ne_of_lt (Finset.mem_filter.mp hj).2 (congrArg Fin.val (w.symm.injective heq))
    have hw₀_ip : w₀.symm ip = kr := by simpa [S] using (hw₀.2 ▸ hip_not_pos w₀ : w₀.symm ip ∉ S)
    refine ⟨w₀, ⟨mem_shuffleSet_iff.mp hw₀.1, by rw [holomorphicDegree_rankOne_eq, hw₀_ip]⟩, ?_⟩
    rintro w ⟨hw, hdeg⟩
    have hw_ip : w.symm ip = kr := Fin.ext (by rw [← holomorphicDegree_rankOne_eq p w, hdeg])
    refine shuffle_eq_of_posImage_eq hw (mem_shuffleSet_iff.mp hw₀.1)
      (hw₀.2 ▸ Finset.ext (fun m => ?_))
    simp only [S, Finset.mem_compl, Finset.mem_singleton, ← hw_ip, shufflePosImage,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hjp, hm⟩ hmeq =>
        Nat.ne_of_lt hjp (congrArg Fin.val (w.symm.injective (hm.trans hmeq))),
      fun hne => ⟨w m, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (w m).2) (fun he => hne
        ((Equiv.symm_apply_apply w m).symm.trans (congrArg w.symm (Fin.ext he : w m = ip)))),
        by simp⟩⟩
  refine ⟨Finset.ext (fun r => ?_), hex⟩
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨w, _, hwr⟩ => hwr ▸ (holomorphicDegree_rankOne_eq p w).symm ▸ (w.symm ip).2,
    fun hr => let ⟨w, ⟨hw, hwr⟩, _⟩ := hex r (Nat.lt_succ_iff.mp hr)
      ⟨w, mem_shuffleSet_iff.mpr hw, hwr⟩⟩
/-- Blattner minimal `K`-type parameter `μ(w, λ) = λ + 2 ρ(u_w ∩ p)` of `A_{q_w}(λ)`. -/
def blattnerWeight (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (lam : Fin (p + q) → ℤ) : Fin (p + q) →
    ℚ := fun i => (lam i : ℚ) + 2 * rhoNoncompact p q w i
private theorem rhoCompact_pos_eq_one {p q : ℕ} {w : Equiv.Perm (Fin (p + q))} (hw :
    IsUnitaryShuffle p q w) {i : Fin (p + q)} (hi : i.1 < p) : rhoCompact p q w i = rhoCompact p q
    1 i := by
  unfold rhoCompact
  simp only [Finset.sum_sub_distrib, Finset.sum_boole]
  have hiff : ∀ j k : Fin (p + q), j.1 < p → k.1 < p → (w.symm j < w.symm k ↔ j < k) := fun j k hj
    hk => ⟨fun hlt => lt_of_not_ge (fun hle => (eq_or_lt_of_le hle).elim (fun he => lt_irrefl _ (he
    ▸ hlt)) (fun hkj => lt_asymm hlt (hw.1 k j hkj hj))), fun hlt => hw.1 j k hlt hk⟩
  have h1 : (compactNilRoots p q w).filter (fun jk => i = jk.1) = (compactNilRoots p q 1).filter
    (fun jk => i = jk.1) := Finset.ext (fun ⟨j, k⟩ => by
    simp only [compactNilRoots, nilradicalRootSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((w.symm j < w.symm k ∧ (j.1 < p ↔ k.1 < p)) ∧ i = j) ↔ ((j < k ∧ (j.1 < p ↔ k.1 < p)) ∧
      i = j)
    exact ⟨fun ⟨ ⟨hlt, hs⟩, hij⟩ => ⟨ ⟨(hiff j k (hij ▸ hi) (hs.mp (hij ▸ hi))).mp hlt, hs⟩, hij⟩,
      fun ⟨ ⟨hlt, hs⟩, hij⟩ => ⟨ ⟨(hiff j k (hij ▸ hi) (hs.mp (hij ▸ hi))).mpr hlt, hs⟩, hij⟩⟩)
  have h2 : (compactNilRoots p q w).filter (fun jk => i = jk.2) = (compactNilRoots p q 1).filter
    (fun jk => i = jk.2) := Finset.ext (fun ⟨j, k⟩ => by
    simp only [compactNilRoots, nilradicalRootSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((w.symm j < w.symm k ∧ (j.1 < p ↔ k.1 < p)) ∧ i = k) ↔ ((j < k ∧ (j.1 < p ↔ k.1 < p)) ∧
      i = k)
    exact ⟨fun ⟨ ⟨hlt, hs⟩, hik⟩ => ⟨ ⟨(hiff j k (hs.mpr (hik ▸ hi)) (hik ▸ hi)).mp hlt, hs⟩, hik⟩,
      fun ⟨ ⟨hlt, hs⟩, hik⟩ => ⟨ ⟨(hiff j k (hs.mpr (hik ▸ hi)) (hik ▸ hi)).mpr hlt, hs⟩, hik⟩⟩)
  rw [h1, h2]
/-- Distinct shuffles `w₁ ≠ w₂` produce distinct Blattner minimal `K`-types `μ(w, λ)`. -/
theorem blattnerWeight_inj_and_shift (p q : ℕ) {w₁ w₂ : Equiv.Perm (Fin (p + q))} (hw₁ :
    IsUnitaryShuffle p q w₁) (hw₂ : IsUnitaryShuffle p q w₂) (lam : Fin (p + q) → ℤ) :
    (blattnerWeight p q w₁ lam = blattnerWeight p q w₂ lam ↔ w₁ = w₂) ∧ ∀ i : Fin (p + q), i.1 < p
    → blattnerWeight p q w₁ lam i + 2 * rhoCompact p q 1 i = (lam i : ℚ) + 2 * rhoBorel p q w₁ i :=
    by
  have hshift : ∀ (w : Equiv.Perm (Fin (p + q))), IsUnitaryShuffle p q w → ∀ i : Fin (p + q), i.1 <
    p → blattnerWeight p q w lam i + 2 * rhoCompact p q 1 i = (lam i : ℚ) + 2 * rhoBorel p q w i :=
    fun w hw i hi => by
    have hsp := congrFun (rho_sum_zero_and_split p q w i).2.2.1 i
    simp only [Pi.add_apply] at hsp
    rw [← rhoCompact_pos_eq_one hw hi]
    unfold blattnerWeight
    linarith
  refine ⟨⟨fun heq => shuffle_eq_of_posImage_eq hw₁ hw₂ ?_, fun h => h ▸ rfl⟩, hshift w₁ hw₁⟩
  have hpt : ∀ j : Fin (p + q), j.1 < p → w₁.symm j = w₂.symm j := fun j hj => by
    have h1 := hshift w₁ hw₁ j hj
    have h2 := hshift w₂ hw₂ j hj
    rw [heq] at h1
    have hrho : 2 * rhoBorel p q w₁ j = 2 * rhoBorel p q w₂ j := by linarith
    rw [(rho_sum_zero_and_split p q w₁ j).2.2.2, (rho_sum_zero_and_split p q w₂ j).2.2.2] at hrho
    exact Fin.ext (by exact_mod_cast (by linarith : ((w₁.symm j).1 : ℚ) = ((w₂.symm j).1 : ℚ)))
  ext x
  simp only [shufflePosImage, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, (hpt j hj).symm.trans hx⟩, fun ⟨j, hj, hx⟩ => ⟨j, hj, (hpt j
    hj).trans hx⟩⟩
/-- Integral exterior weight shift `∑_{α ∈ I} α` of a root subset `I ⊆ Δ(u_w ∩ p)`. -/
def exteriorWeightShift (p q : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) : Fin (p + q) → ℤ := fun
    i => ∑ jk ∈ I, ((if i = jk.1 then (1 : ℤ) else 0) - (if i = jk.2 then 1 else 0))
/-- Relative exterior cohomology weight-matching subsets in degree `d` against `F_ν^*`. -/
def cohomologyMatchSet (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (lam nu : Fin (p + q) → ℤ) (d : ℕ)
    : Finset (Finset (Fin (p + q) × Fin (p + q))) := ((noncompactNilRoots p q w).powersetCard
    d).filter (fun I => ∀ i : Fin (p + q), (nu i : ℚ) + (exteriorWeightShift p q I i : ℚ) =
    blattnerWeight p q w lam i)
private theorem cohomologyMatchSet_diag_eq (p q : ℕ) (w : Equiv.Perm (Fin (p + q)))
    (lam : Fin (p + q) → ℤ) (d : ℕ) : cohomologyMatchSet p q w lam lam d =
      if d = p * q then {noncompactNilRoots p q w} else ∅ := by
  let R := noncompactNilRoots p q w
  have hR_card : R.card = p * q := (middleDegree_eq_mul ℚ p q w).1
  have hR_shift : ∀ i, (exteriorWeightShift p q R i : ℚ) = 2 * rhoNoncompact p q w i := fun i => by
    unfold exteriorWeightShift rhoNoncompact
    push_cast
    ring
  have heq_R : ∀ I ⊆ R, (∀ i, (lam i : ℚ) + (exteriorWeightShift p q I i : ℚ) = blattnerWeight p q
      w lam i) → I = R := fun I hIR hmatch => by
    let J := R \ I
    have hJ0 : ∀ i : Fin (p + q), exteriorWeightShift p q J i = 0 := fun i => by
      have hadd : exteriorWeightShift p q I i + exteriorWeightShift p q J i =
          exteriorWeightShift p q R i := by
        unfold exteriorWeightShift
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hIR]
      have hm := hmatch i
      rw [blattnerWeight, ← hR_shift i] at hm
      have hz : exteriorWeightShift p q I i = exteriorWeightShift p q R i := by
        exact_mod_cast (by linarith : (exteriorWeightShift p q I i : ℚ) =
          (exteriorWeightShift p q R i : ℚ))
      omega
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr (fun he => hne (Finset.Subset.antisymm hIR
      (Finset.sdiff_eq_empty_iff_subset.mp he))) with ⟨jk₀, hjk₀⟩
    change jk₀ ∈ J at hjk₀
    have hsum0 : ∑ jk ∈ J, (((w.symm jk.1).1 : ℤ) - ((w.symm jk.2).1 : ℤ)) = 0 := by
      have hp : ∑ i : Fin (p + q), ((w.symm i).1 : ℤ) * exteriorWeightShift p q J i =
          ∑ jk ∈ J, (((w.symm jk.1).1 : ℤ) - ((w.symm jk.2).1 : ℤ)) := by
        unfold exteriorWeightShift
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => by simp [mul_sub, Finset.sum_sub_distrib])
      simpa [hJ0] using hp.symm
    have hneg : ∀ jk ∈ J, (((w.symm jk.1).1 : ℤ) - ((w.symm jk.2).1 : ℤ)) < 0 := fun jk hjk => by
      have hlt : (w.symm jk.1).1 < (w.symm jk.2).1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.sdiff_subset hjk)).1).2
      omega
    have hle : ∀ S : Finset (Fin (p + q) × Fin (p + q)), (∀ jk ∈ S, (((w.symm jk.1).1 : ℤ) -
        ((w.symm jk.2).1 : ℤ)) ≤ 0) → ∑ jk ∈ S, (((w.symm jk.1).1 : ℤ) - ((w.symm jk.2).1 : ℤ)) ≤ 0
        := fun S => Finset.induction_on S (by simp) (fun a s has ih hs => by
      rw [Finset.sum_insert has]
      linarith [hs a (Finset.mem_insert_self a s),
        ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))])
    rw [← Finset.insert_erase hjk₀, Finset.sum_insert (Finset.notMem_erase _ _)] at hsum0
    linarith [hneg jk₀ hjk₀,
      hle (J.erase jk₀) (fun b hb => le_of_lt (hneg b (Finset.mem_of_mem_erase hb)))]
  ext I
  simp only [cohomologyMatchSet, Finset.mem_filter, Finset.mem_powersetCard]
  by_cases hd : d = p * q
  · subst hd
    simp only [↓reduceIte, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hsub, _⟩, hm⟩ => heq_R I hsub hm, fun hIR =>
      ⟨⟨le_of_eq hIR, hIR.symm ▸ hR_card⟩, fun i => by rw [hIR, hR_shift, blattnerWeight]⟩⟩
  · simp only [hd, ↓reduceIte, Finset.notMem_empty, iff_false]
    exact fun ⟨⟨hsub, hc⟩, hm⟩ =>
      hd (hc.symm.trans ((congrArg Finset.card (heq_R I hsub hm)).trans hR_card))
/-- Vogan–Zuckerman cohomology concentration at `d = p q`, vanishing off `p q`, and Euler sign. -/
theorem cohomology_middle_concentration (p q : ℕ) (w : Equiv.Perm (Fin (p + q)))
    (lam : Fin (p + q) → ℤ) (d : ℕ) :
    cohomologyMatchSet p q w lam lam d = (if d = p * q then {noncompactNilRoots p q w} else ∅) ∧
      (cohomologyMatchSet p q w lam lam (p * q)).card = 1 ∧
      (∀ i, (exteriorWeightShift p q (noncompactNilRoots p q w) i : ℚ) = 2 * rhoNoncompact p q w i)
        ∧ ∑ r ∈ Finset.range (p * q + 1),
          (-1 : ℤ) ^ r * ((cohomologyMatchSet p q w lam lam r).card : ℤ) = (-1 : ℤ) ^ (p * q) := by
  have hmid : cohomologyMatchSet p q w lam lam (p * q) = {noncompactNilRoots p q w} := by
    simp [cohomologyMatchSet_diag_eq]
  refine ⟨cohomologyMatchSet_diag_eq p q w lam d, by rw [hmid, Finset.card_singleton],
    fun i => by unfold exteriorWeightShift rhoNoncompact
                push_cast
                ring,
    (Finset.sum_eq_single (p * q) (fun r _ hr => by simp [cohomologyMatchSet_diag_eq, hr])
      (fun hnot => False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))))).trans
      (by simp [hmid])⟩

/-! ## 6. Ground Realizations at `U(1, 1)` and `U(2, 1)` and Sharpness Counterexamples -/

/-- Discrete chamber record for `A_{q_w}(λ)` with Hodge bidegree, HC, and Blattner invariants. -/
structure CohomologicalChamber (p q : ℕ) where
  /-- Underlying Weyl permutation `w ∈ S_{p+q}` indexing the Borel subalgebra `q_w`. -/
  perm : Equiv.Perm (Fin (p + q))
  /-- Positive-block `w⁻¹`-image `S = w⁻¹({0, ..., p - 1})` of cardinality `p`. -/
  posImage : Finset (Fin (p + q))
  /-- Holomorphic Hodge degree `r(w) = |Δ(u_w ∩ p⁺)|`. -/
  holomorphicDeg : ℕ
  /-- Antiholomorphic Hodge degree `s(w) = |Δ(u_w ∩ p⁻)|`. -/
  antiholomorphicDeg : ℕ
  /-- Integral Levi character `λ : Fin (p + q) → ℤ` inducing `A_{q_w}(λ)`. -/
  leviWeight : Fin (p + q) → ℤ
  /-- Harish-Chandra infinitesimal character `Λ(w, λ) = λ + ρ_w`. -/
  hcParam : Fin (p + q) → ℚ
  /-- Blattner minimal `K`-type parameter `μ(w, λ) = λ + 2 ρ(u_w ∩ p)`. -/
  bottomKType : Fin (p + q) → ℚ
/-- Canonical `CohomologicalChamber` attached to `(w, λ)`. -/
def cohomologicalChamberOf (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (lam : Fin (p + q) → ℤ) :
    CohomologicalChamber p q := ⟨w, shufflePosImage p q w, holomorphicDegree p q w,
    antiholomorphicDegree p q w, lam, infinitesimalParam p q w lam, blattnerWeight p q w lam⟩
/-- Existence and structural invariants of `CohomologicalChamber` and `cohomologicalChamberOf`. -/
theorem exists_cohomologicalChamber (p q : ℕ) (w : Equiv.Perm (Fin (p + q)))
    (lam : Fin (p + q) → ℤ) : (∃ C : CohomologicalChamber p q, IsUnitaryShuffle p q C.perm ∧
      C.bottomKType = blattnerWeight p q C.perm C.leviWeight) ∧
    CohomologicalChamber.holomorphicDeg (cohomologicalChamberOf p q w lam) +
      CohomologicalChamber.antiholomorphicDeg (cohomologicalChamberOf p q w lam) = p * q ∧
    IsRegularParam p q (CohomologicalChamber.hcParam (cohomologicalChamberOf p q w 0)) :=
  ⟨⟨cohomologicalChamberOf p q 1 lam, isUnitaryShuffle_one p q, rfl⟩,
    (hodgeBidegree_sum_eq_mul p q w).1, (zero_weaklyFair_and_goodRange p q w).2.2⟩
/-- Holomorphic chamber `w = 1`, `λ = 0` of `U(1, 1)` with Hodge bidegree `(1, 0)`. -/
def u11HolomorphicChamber : CohomologicalChamber 1 1 := cohomologicalChamberOf 1 1 1 0
/-- Antiholomorphic chamber `w = (0 1)`, `λ = 0` of `U(1, 1)` with Hodge bidegree `(0, 1)`. -/
def u11AntiholomorphicChamber : CohomologicalChamber 1 1 := cohomologicalChamberOf 1 1 (Equiv.swap
    0 1) 0
/-- Exhaustion of `Sh(1, 1)` and Hodge/HC/Blattner invariants for `U(1, 1)`. -/
theorem u11_chambers_exhaust_and_invariants : shuffleSet 1 1 =
    {CohomologicalChamber.perm u11HolomorphicChamber,
      CohomologicalChamber.perm u11AntiholomorphicChamber} ∧
    (CohomologicalChamber.posImage u11HolomorphicChamber,
      CohomologicalChamber.holomorphicDeg u11HolomorphicChamber,
      CohomologicalChamber.antiholomorphicDeg u11HolomorphicChamber,
      CohomologicalChamber.leviWeight u11HolomorphicChamber 0) = ({0}, 1, 0, 0) ∧
    (CohomologicalChamber.hcParam u11HolomorphicChamber 0,
      CohomologicalChamber.bottomKType u11HolomorphicChamber 0) = ((2⁻¹ : ℚ), 1) ∧
    (CohomologicalChamber.holomorphicDeg u11AntiholomorphicChamber,
      CohomologicalChamber.antiholomorphicDeg u11AntiholomorphicChamber,
      CohomologicalChamber.bottomKType u11AntiholomorphicChamber 0) = (0, 1, -1) := by
  have hs1 := (cohomology_middle_concentration 1 1 1 0 0).2.2.1 0
  have hs2 := (cohomology_middle_concentration 1 1 (Equiv.swap 0 1) 0 0).2.2.1 0
  norm_num [show exteriorWeightShift 1 1 (noncompactNilRoots 1 1 1) 0 = 1 by decide] at hs1
  norm_num [show exteriorWeightShift 1 1 (noncompactNilRoots 1 1 (Equiv.swap 0 1)) 0 = -1
    by decide] at hs2
  have hb0 : (0 : ℚ) + rhoBorel 1 1 1 0 = 2⁻¹ := by
    rw [zero_add, rhoBorel_apply_eq]
    simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, Fin.val_zero]
    norm_num
  have hb1 : (0 : ℚ) + 2 * rhoNoncompact 1 1 1 0 = 1 := by linarith
  have hb2 : (0 : ℚ) + 2 * rhoNoncompact 1 1 (Equiv.swap 0 1) 0 = -1 := by linarith
  exact ⟨by decide, by decide, Prod.ext hb0 hb1, Prod.ext (by decide) (Prod.ext (by decide) hb2)⟩
/-- Holomorphic discrete chamber `w = 1` of `U(2, 1)` with Hodge bidegree `(2, 0)`. -/
def u21HolomorphicChamber : CohomologicalChamber 2 1 := cohomologicalChamberOf 2 1 1 0
/-- Mixed non-holomorphic discrete chamber `w = (1 2)` of `U(2, 1)` with Hodge bidegree `(1, 1)`. -/
def u21MixedChamber : CohomologicalChamber 2 1 := cohomologicalChamberOf 2 1 (Equiv.swap 1 2) 0
/-- Antiholomorphic discrete chamber `w = (1 2)(0 1)` of `U(2, 1)` with Hodge bidegree `(0, 2)`. -/
def u21AntiholomorphicChamber : CohomologicalChamber 2 1 := cohomologicalChamberOf 2 1 (Equiv.swap
    1 2 * Equiv.swap 0 1) 0
/-- Exhaustion of `Sh(2, 1)` covering all three `H²` Hodge types `(2, 0)`, `(1, 1)`, `(0, 2)`. -/
theorem u21_chambers_hodge_exhaustion : shuffleSet 2 1 =
    {CohomologicalChamber.perm u21HolomorphicChamber, CohomologicalChamber.perm u21MixedChamber,
      CohomologicalChamber.perm u21AntiholomorphicChamber} ∧
    (CohomologicalChamber.holomorphicDeg u21HolomorphicChamber,
      CohomologicalChamber.antiholomorphicDeg u21HolomorphicChamber) = (2, 0) ∧
    (CohomologicalChamber.holomorphicDeg u21MixedChamber,
      CohomologicalChamber.antiholomorphicDeg u21MixedChamber) = (1, 1) ∧
    (CohomologicalChamber.holomorphicDeg u21AntiholomorphicChamber,
      CohomologicalChamber.antiholomorphicDeg u21AntiholomorphicChamber) = (0, 2) := by decide
/-- Singular wall weight `λ = (-1, 0, ..., 0)` violating weakly-fair dominance on `α_{0,1}`. -/
def singularWallWeight (p q : ℕ) : Fin (p + q) → ℤ := fun i => if i.1 = 0 then -1 else 0
/-- At `singularWallWeight`, `Λ(1, λ)_0 = Λ(1, λ)_1` lies directly on the `α_{0,1}` root wall. -/
theorem singularWallWeight_root_wall {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    infinitesimalParam p q 1 (singularWallWeight p q) ⟨0, by omega⟩ =
      infinitesimalParam p q 1 (singularWallWeight p q) ⟨1, by omega⟩ ∧
    corootEval p q (infinitesimalParam p q 1 (singularWallWeight p q))
      (⟨0, by omega⟩, ⟨1, by omega⟩) = 0 :=
  have heq : infinitesimalParam p q 1 (singularWallWeight p q) ⟨0, by omega⟩ =
      infinitesimalParam p q 1 (singularWallWeight p q) ⟨1, by omega⟩ := by
    simp only [infinitesimalParam, singularWallWeight, rhoBorel_apply_eq, Equiv.Perm.one_def,
      Equiv.refl_symm, Equiv.refl_apply]
    norm_num
    ring
  ⟨heq, by simp [corootEval, heq]⟩
/-- Sharpness 1: on the singular root wall `α_{0,1}`, `IsInGoodRange` and `IsRegularParam` fail. -/
theorem sharpness_singular_wall_not_goodRange {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : ¬ IsInGoodRange
    p q 1 (singularWallWeight p q) ∧ ¬ IsRegularParam p q (infinitesimalParam p q 1
    (singularWallWeight p q)) := by
  have hw := singularWallWeight_root_wall hp hq
  refine ⟨fun hgood => ?_, fun hreg => Nat.zero_ne_one (congrArg Fin.val (hreg hw.1))⟩
  linarith [hw.2, hgood (⟨0, by omega⟩, ⟨1, by omega⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩)]
/-- Unipotent non-diagonal Cayley element `C = I + E_{p,0}` when `1 ≤ p, q` (otherwise `I`). -/
def cayleyMatrix (K : Type*) [Field K] (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) K :=
  if h : 1 ≤ p ∧ 1 ≤ q then 1 + rootMatrix K p q ⟨p, by omega⟩ ⟨0, by omega⟩ else 1
/-- `cayleyMatrix` has explicit two-sided inverse `2 - C` and unit determinant in `K`. -/
theorem cayleyMatrix_mul_inv_isUnit (K : Type*) [Field K] (p q : ℕ) :
    cayleyMatrix K p q * (2 - cayleyMatrix K p q) = 1 ∧
      (2 - cayleyMatrix K p q) * cayleyMatrix K p q = 1 ∧ IsUnit (cayleyMatrix K p q).det := by
  have hmul : cayleyMatrix K p q * (2 - cayleyMatrix K p q) = 1 ∧ (2 - cayleyMatrix K p q) *
    cayleyMatrix K p q = 1 := by
    unfold cayleyMatrix
    by_cases hpq : 1 ≤ p ∧ 1 ≤ q
    · simp only [hpq, rootMatrix]
      have hip0 : (⟨p, by omega⟩ : Fin (p + q)) ≠ ⟨0, by omega⟩ :=
        fun h => Nat.ne_of_gt hpq.1 (Fin.mk.inj_iff.mp h)
      let Ep0 := Matrix.single (⟨p, by omega⟩ : Fin (p + q)) (⟨0, by omega⟩ : Fin (p + q)) (1 : K)
      have hpp : Ep0 * Ep0 = 0 := single_mul_ne_one _ _ _ _ hip0.symm
      change (1 + Ep0) * (2 - (1 + Ep0)) = 1 ∧ (2 - (1 + Ep0)) * (1 + Ep0) = 1
      rw [show (2 : Matrix (Fin (p + q)) (Fin (p + q)) K) - (1 + Ep0) = 1 - Ep0 by
        rw [← one_add_one_eq_two]
        abel]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hpp, sub_zero]
      exact ⟨by abel, by abel⟩
    · simp only [hpq, ↓reduceDIte, Matrix.mul_one, Matrix.one_mul, and_self]
      rw [← one_add_one_eq_two, add_sub_cancel_right]
  exact ⟨hmul.1, hmul.2, IsUnit.of_mul_eq_one ((2 - cayleyMatrix K p q).det)
    (by rw [← Matrix.det_mul, hmul.1, Matrix.det_one])⟩
/-- Borel subalgebra `C q_1 C⁻¹` conjugated to the non-diagonal Cayley torus. -/
def cayleyBorelMod (K : Type*) [Field K] (p q : ℕ) :
    Submodule K (Matrix (Fin (p + q)) (Fin (p + q)) K) := (borelMod K p q 1).map
    ({ toFun := fun X => cayleyMatrix K p q * X * (2 - cayleyMatrix K p q)
       map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } :
      Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K)
/-- The identity matrix belongs to `cayleyBorelMod K p q`. -/
theorem one_mem_cayleyBorelMod (K : Type*) [Field K] (p q : ℕ) :
    (1 : Matrix (Fin (p + q)) (Fin (p + q)) K) ∈ cayleyBorelMod K p q := Submodule.mem_map.mpr
  ⟨1, (mem_borelMod_iff K p q 1 1).mpr (fun _ _ hlt =>
    Matrix.one_apply_ne (fun h => lt_irrefl _ (h ▸ hlt))),
    by simp [(cayleyMatrix_mul_inv_isUnit K p q).1]⟩
/-- Sharpness 2: when `1 ≤ p, q`, `cayleyBorelMod K p q` is NOT `θ_{p,q}`-stable. -/
theorem sharpness_cayleyBorel_not_theta_stable (K : Type*) [Field K] [CharZero K] {p q : ℕ} (hp : 1
    ≤ p) (hq : 1 ≤ q) : ¬ ∀ X ∈ cayleyBorelMod K p q, cartanInvolution K p q X ∈ cayleyBorelMod K p
    q := by
  intro hstab
  let i0 : Fin (p + q) := ⟨0, by omega⟩
  let ip : Fin (p + q) := ⟨p, by omega⟩
  have hip0 : ip ≠ i0 := fun h => Nat.ne_of_gt hp (Fin.mk.inj_iff.mp h)
  let E00 := rootMatrix K p q i0 i0
  let Ep0 := rootMatrix K p q ip i0
  have hE00 : E00 ∈ borelMod K p q 1 := (mem_borelMod_iff K p q 1 E00).mpr (fun j k hlt => by
    simp [E00, rootMatrix, show ¬ (i0 = j ∧ i0 = k) from fun ⟨h1, h2⟩ => lt_irrefl _ (h1 ▸ h2 ▸
      hlt)])
  let C := cayleyMatrix K p q
  let X := C * E00 * (2 - C)
  rcases Submodule.mem_map.mp (hstab X (Submodule.mem_map.mpr ⟨E00, hE00, rfl⟩)) with ⟨Y, hY, hYX⟩
  change C * Y * (2 - C) = cartanInvolution K p q X at hYX
  have hm := cayleyMatrix_mul_inv_isUnit K p q
  have hYeq : Y = (2 - C) * cartanInvolution K p q X * C := by
    rw [← hYX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hm.2.1, Matrix.one_mul, Matrix.mul_assoc,
      hm.2.1, Matrix.mul_one]
  have hC : C = 1 + Ep0 := by simp [C, cayleyMatrix, hp, hq, Ep0, i0, ip]
  have h2C : 2 - C = 1 - Ep0 := by
    rw [hC, ← one_add_one_eq_two]
    abel
  have h0p : E00 * Ep0 = 0 := single_mul_ne_one i0 i0 ip i0 hip0.symm
  have hp0 : Ep0 * E00 = Ep0 := single_mul_eq_one ip i0 i0
  have hpp : Ep0 * Ep0 = 0 := single_mul_ne_one ip i0 ip i0 hip0.symm
  have hXval : X = E00 + Ep0 := by
    dsimp [X]
    rw [h2C, hC]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h0p, hp0, hpp]
    abel
  have hth00 : cartanInvolution K p q E00 = E00 := Matrix.ext (fun a b => by
    rw [cartanInvolution_entry]
    exact (em (i0 = a ∧ i0 = b)).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ by simp [E00, rootMatrix, i0])
      (fun hab => by simp [E00, rootMatrix, hab]))
  have hthp0 : cartanInvolution K p q Ep0 = -Ep0 := (rootMatrix_noncompact_eigen K p q (jk := (ip,
    i0)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => Nat.lt_irrefl p (h.mpr hp)⟩)).1
  have hYval : Y = E00 - (2 : K) • Ep0 := by
    rw [hYeq, hXval, map_add, hth00, hthp0, ← sub_eq_add_neg, h2C, hC]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h0p,
      hp0, hpp, sub_zero, add_zero, two_smul]
    abel
  have hY0 : Y ip i0 = 0 := (mem_borelMod_iff K p q 1 Y).mp hY ip i0 (Fin.mk_lt_mk.mpr hp)
  rw [hYval] at hY0
  simp only [Matrix.sub_apply, Matrix.smul_apply, E00, Ep0, rootMatrix, Matrix.single_apply,
    hip0.symm, false_and, ↓reduceIte, true_and, smul_eq_mul, mul_one, zero_sub] at hY0
  exact two_ne_zero (neg_eq_zero.mp hY0)
/-- Intra-block swap `(0 1)` inside `S_p` when `2 ≤ p` (otherwise `1`). -/
def nonMonotoneBlockPerm (p q : ℕ) : Equiv.Perm (Fin (p + q)) :=
  if h : 2 ≤ p then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1
/-- `nonMonotoneBlockPerm p q` lies in `W_K` and shares the same positive-block image as `1`. -/
theorem nonMonotoneBlockPerm_same_coset (p q : ℕ) : IsCompactWeylPerm p q (nonMonotoneBlockPerm p
    q) ∧ shufflePosImage p q (nonMonotoneBlockPerm p q) = shufflePosImage p q 1 := by
  have hc : IsCompactWeylPerm p q (nonMonotoneBlockPerm p q) := fun i => by
    unfold nonMonotoneBlockPerm
    by_cases hp : 2 ≤ p
    · simp only [hp, ↓reduceDIte]
      exact (em (i = ⟨0, by omega⟩)).elim (fun h => by
          rw [h]
          simp [Nat.lt_of_lt_of_le Nat.one_lt_two hp, Nat.lt_of_lt_of_le Nat.zero_lt_two hp])
        (fun hi0 => (em (i = ⟨1, by omega⟩)).elim (fun h => by
            rw [h]
            simp [Nat.lt_of_lt_of_le Nat.zero_lt_two hp, Nat.lt_of_lt_of_le Nat.one_lt_two hp])
          (fun hi1 => by rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]))
    · simp [hp]
  exact ⟨hc, by simpa using posImage_mul_compact (w := 1) hc⟩
/-- Sharpness 3: when `2 ≤ p`, `nonMonotoneBlockPerm p q` lies in `W_K * 1` yet fails `Sh(p, q)`. -/
theorem sharpness_nonunique_without_monotone {p q : ℕ} (hp : 2 ≤ p) : nonMonotoneBlockPerm p q ≠ 1
    ∧ ¬ IsUnitaryShuffle p q (nonMonotoneBlockPerm p q) := by
  let i0 : Fin (p + q) := ⟨0, by omega⟩
  let i1 : Fin (p + q) := ⟨1, by omega⟩
  have happ0 : (nonMonotoneBlockPerm p q).symm i0 = i1 := by simp [nonMonotoneBlockPerm, hp, i0, i1]
  have happ1 : (nonMonotoneBlockPerm p q).symm i1 = i0 := by
    simp [nonMonotoneBlockPerm, hp, i0, i1, Equiv.swap_apply_right]
  refine ⟨fun heq => ?_, fun hsh => ?_⟩
  · rw [heq] at happ0
    exact Nat.zero_ne_one (congrArg Fin.val happ0)
  · have hi1p : i1.1 < p := Nat.lt_of_lt_of_le Nat.one_lt_two hp
    have hlt := hsh.1 i0 i1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one) hi1p
    rw [happ0, happ1] at hlt
    exact Nat.not_lt_zero 1 hlt

end

end RepresentationTheory.RealReductive.ZuckermanShuffle
