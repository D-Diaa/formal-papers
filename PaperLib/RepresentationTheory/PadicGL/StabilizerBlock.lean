module

public import PaperLib.RepresentationTheory.PadicGL.ParabolicStabilizer

/-!
# Parabolic-Mirabolic Intersections and Grassmannian Stabilizer Block Structure

General-rank ($0 \le k \le n$, $0 \le 2a \le k$) algebraic structure for the parabolic-mirabolic
intersections `P_{l,2n+1-l} ∩ Q_{2n+1}` and `Q_{2n+1} ∩ ω⁻¹ P_{l,2n+1-l} ω`, the five-block
decomposition of the Grassmannian stabilizer `S_{k,a}`, its characteristic-zero $Z$-block
parametrization, its Levi subgroup embedding `Sp_{2a} × GL_r × Sp_m ↪ S_{k,a}`, and its quotient
action on `Y_{k,a} ⊕ R_{k,a}^\vee`.

## Main declarations

* `PadicGL.unipotentLastCol_mul_embedUpperLeft_inj`,
  `PadicGL.mem_twoBlockParabolicFin_inter_mirabolic_iff`,
  `PadicGL.mem_mirabolic_inter_conj_twoBlockParabolicFin_iff`.
* `PadicGL.grassmannBlockEquiv`, `PadicGL.grassmannStabBlockMat`,
  `PadicGL.grassmannStabilizer_block_iff`, `PadicGL.grassmannStabilizer_blockZ_charZero_iff`,
  `PadicGL.grassmannStabilizerLeviHom`, `PadicGL.grassmannStabilizerLeviHom_injective`,
  `PadicGL.grassmannComplY`, `PadicGL.grassmannComplR`,
  `PadicGL.grassmannStabilizer_quotient_action`, `PadicGL.exists_grassmannCompl_nontrivial`.
-/

@[expose] public section

open Matrix Finset Module

namespace PadicGL

open PaperLib.ZelevinskyLanglands

/-! ### Section 1: Parabolic-mirabolic intersections -/

section ParabolicMirabolicInter

/-- The shear-block factorization $(x, m) \mapsto u(x)\,\mathrm{diag}(m, 1)$ is injective. -/
theorem unipotentLastCol_mul_embedUpperLeft_inj {R : Type*} [CommRing R] {m : ℕ}
    {x₁ x₂ : Fin m → R} {g₁ g₂ : GL (Fin m) R}
    (h : unipotentLastCol R x₁ * embedUpperLeft m g₁ =
      unipotentLastCol R x₂ * embedUpperLeft m g₂) :
    x₁ = x₂ ∧ g₁ = g₂ := by
  have hent : ∀ (x : Fin m → R) (g : GL (Fin m) R) (i : Fin m),
      (∀ j : Fin m, (unipotentLastCol R x * embedUpperLeft m g).val i.castSucc j.castSucc =
        g.val i j) ∧
      (unipotentLastCol R x * embedUpperLeft m g).val i.castSucc (Fin.last m) = x i := by
    intro x g i; constructor
    · intro j
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single i
        (fun k _ hki ↦ by simp [Fin.ext_iff, show i.1 ≠ k.1 from fun h0 ↦ hki (Fin.ext h0.symm),
          show k.1 ≠ m by omega]) (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
      simp [i.2, j.2]
    · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc,
        Finset.sum_eq_zero fun k _ ↦ by simp [k.2]]
      simp [Fin.ext_iff, i.2, show i.1 ≠ m by omega]
  refine ⟨funext fun i ↦ ?_, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  · have h0 := congrArg (fun M : GL (Fin (m + 1)) R ↦ M.val i.castSucc (Fin.last m)) h
    rwa [(hent x₁ g₁ i).2, (hent x₂ g₂ i).2] at h0
  · have h0 := congrArg (fun M : GL (Fin (m + 1)) R ↦ M.val i.castSucc j.castSucc) h
    rwa [(hent x₁ g₁ i).1 j, (hent x₂ g₂ i).1 j] at h0

/-- **First-cell intersection**: $P_{l, 2n+1-l} \cap Q_{2n+1} = P_{l, 2n-l} \ltimes u(F^{2n})$. -/
theorem mem_twoBlockParabolicFin_inter_mirabolic_iff {F : Type*} [Field F] {n l : ℕ}
    (hln : l ≤ 2 * n) (q : GL (Fin (2 * n + 1)) F) :
    q ∈ twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ⊓ mirabolicSubgroup F (2 * n + 1) ↔
      ∃ (x : Fin (2 * n) → F) (m : GL (Fin (2 * n)) F),
        m ∈ twoBlockParabolicFin F l hln ∧
          q = unipotentLastCol F x * embedUpperLeft (2 * n) m := by
  simp only [Subgroup.mem_inf]
  constructor
  · rintro ⟨hqP, hqQ⟩
    obtain ⟨x, m, rfl⟩ := mirabolicSubgroup_factor F hqQ
    refine ⟨x, m, ?_, rfl⟩
    rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
    have h0 := (mem_twoBlockParabolicFin_iff (by omega)).mp hqP i.castSucc j.castSucc hi hj
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [Fin.ext_iff, show i.1 ≠ k.1 from fun h1 ↦ hki (Fin.ext h1.symm),
        show k.1 ≠ 2 * n by omega]) (fun h1 ↦ absurd (Finset.mem_univ _) h1)] at h0
    simpa [embedUpperLeft_val, i.2, j.2] using h0
  · rintro ⟨x, m, hmP, rfl⟩
    refine ⟨Subgroup.mul_mem _ (unipotentLastCol_mem_twoBlockParabolicFin hln x) ?_,
      Subgroup.mul_mem _ (unipotentLastCol_mem_mirabolicSubgroup x)
        (embedUpperLeft_mem_mirabolicSubgroup m)⟩
    rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
    rw [embedUpperLeft_val]
    by_cases hi2 : i.1 < 2 * n
    · simp [hi2, show j.1 < 2 * n by omega,
        (mem_twoBlockParabolicFin_iff hln).mp hmP ⟨i.1, hi2⟩ ⟨j.1, by omega⟩ hi hj]
    · simp [hi2, show j.1 < 2 * n by omega]

/-- **Second-cell intersection**: $Q_{2n+1} \cap \omega^{-1} P_{l, 2n+1-l} \omega =
P_{l-1, 2n-l+1} \ltimes u(E_{l-1})$ for $1 \le l \le n$. -/
theorem mem_mirabolic_inter_conj_twoBlockParabolicFin_iff {F : Type*} [Field F] {n l : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (q : GL (Fin (2 * n + 1)) F) :
    q ∈ mirabolicSubgroup F (2 * n + 1) ⊓
        (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1)).map
          (MulAut.conj (swapLastUnit F hl (by omega))⁻¹).toMonoidHom ↔
      ∃ (x : Fin (2 * n) → F) (m : GL (Fin (2 * n)) F),
        m ∈ twoBlockParabolicFin F (l - 1) (by omega : l - 1 ≤ 2 * n) ∧
          x ∈ stdSpan F (N := 2 * n) (l - 1) ∧
          q = unipotentLastCol F x * embedUpperLeft (2 * n) m := by
  let ω := swapLastUnit F (n := n) (l := l) hl (by omega)
  simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_inv]
  constructor
  · rintro ⟨hqQ, p, hpP, hpq⟩
    obtain ⟨x, m, rfl⟩ := mirabolicSubgroup_factor F hqQ
    have hconj : ω * unipotentLastCol F x * embedUpperLeft (2 * n) m * ω⁻¹ = p := by
      calc ω * unipotentLastCol F x * embedUpperLeft (2 * n) m * ω⁻¹
            = ω * (unipotentLastCol F x * embedUpperLeft (2 * n) m) * ω⁻¹ := by group
        _ = ω * (ω⁻¹ * p * ω) * ω⁻¹ := by rw [← hpq]
        _ = p := by group
    obtain ⟨hm, hx⟩ := (omega_conj_mirabolic_mem hl hln x m).mp (hconj.symm ▸ hpP)
    exact ⟨x, m, hm, hx, rfl⟩
  · rintro ⟨x, m, hm, hx, rfl⟩
    refine ⟨Subgroup.mul_mem _ (unipotentLastCol_mem_mirabolicSubgroup x)
        (embedUpperLeft_mem_mirabolicSubgroup m),
      ω * unipotentLastCol F x * embedUpperLeft (2 * n) m * ω⁻¹,
      (omega_conj_mirabolic_mem hl hln x m).mpr ⟨hm, hx⟩, by dsimp only [ω]; group⟩

end ParabolicMirabolicInter

/-! ### Section 2: Block structure of `S_{k,a}`, Levi embedding, and quotient action -/

section GrassmannStabilizerStructure

/-- Reordering equivalence `(Fin (2 * a) ⊕ Fin r) ⊕ (Fin m ⊕ Fin r) ≃ Fin (2 * n)` grouping the
five `(a, r, m, r, a)` blocks into `(Block 1+5, Block 2)` (spanning $V_{k,a}$) and
`(Block 3, Block 4)` (spanning $Y_{k,a} \oplus R_{k,a}^\vee$), where $r = k - 2a$ and
$m = 2(n - k + a)$. -/
def grassmannBlockEquiv {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k) :
    (Fin (2 * a) ⊕ Fin (k - 2 * a)) ⊕ (Fin (2 * (n - k + a)) ⊕ Fin (k - 2 * a)) ≃
      Fin (2 * n) where
  toFun
    | .inl (.inl p) => if h : p.1 < a then ⟨p.1, by omega⟩ else ⟨2 * n - 2 * a + p.1, by omega⟩
    | .inl (.inr p) => ⟨a + p.1, by omega⟩
    | .inr (.inl p) => ⟨k - a + p.1, by omega⟩
    | .inr (.inr p) => ⟨2 * n - k + a + p.1, by omega⟩
  invFun i :=
    if h1 : i.1 < a then .inl (.inl ⟨i.1, by omega⟩)
    else if h2 : i.1 < k - a then .inl (.inr ⟨i.1 - a, by omega⟩)
    else if h3 : i.1 < 2 * n - k + a then .inr (.inl ⟨i.1 - (k - a), by omega⟩)
    else if h4 : i.1 < 2 * n - a then .inr (.inr ⟨i.1 - (2 * n - k + a), by omega⟩)
    else .inl (.inl ⟨i.1 - (2 * n - 2 * a), by omega⟩)
  left_inv x := by
    rcases x with (p | p) | (p | p)
    · dsimp only
      by_cases hp : p.1 < a
      · simp [hp]
      · simp only [hp, ↓reduceDIte, show ¬ (2 * n - 2 * a + p.1 < a) by omega,
          show ¬ (2 * n - 2 * a + p.1 < k - a) by omega,
          show ¬ (2 * n - 2 * a + p.1 < 2 * n - k + a) by omega,
          show ¬ (2 * n - 2 * a + p.1 < 2 * n - a) by omega]
        congr 2; ext; dsimp; omega
    · simp only [show ¬ (a + p.1 < a) by omega, show a + p.1 < k - a by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · simp only [show ¬ (k - a + p.1 < a) by omega, show ¬ (k - a + p.1 < k - a) by omega,
        show k - a + p.1 < 2 * n - k + a by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · simp only [show ¬ (2 * n - k + a + p.1 < a) by omega,
        show ¬ (2 * n - k + a + p.1 < k - a) by omega,
        show ¬ (2 * n - k + a + p.1 < 2 * n - k + a) by omega,
        show 2 * n - k + a + p.1 < 2 * n - a by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
  right_inv i := by
    dsimp only; split_ifs with h1 h2 h3 h4
    · simp [h1]
    · ext; dsimp; omega
    · ext; dsimp; omega
    · ext; dsimp; omega
    · have hge : ¬ (i.1 - (2 * n - 2 * a) < a) := by omega
      simp only [hge, ↓reduceDIte]; ext; dsimp; omega

/-- Defining formula for `PadicGL.grassmannBlockEquiv`. -/
lemma grassmannBlockEquiv_def {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k) :
    (grassmannBlockEquiv hk ha :
      (Fin (2 * a) ⊕ Fin (k - 2 * a)) ⊕ (Fin (2 * (n - k + a)) ⊕ Fin (k - 2 * a)) → Fin (2 * n)) =
    fun
      | .inl (.inl p) => if h : p.1 < a then ⟨p.1, by omega⟩ else ⟨2 * n - 2 * a + p.1, by omega⟩
      | .inl (.inr p) => ⟨a + p.1, by omega⟩
      | .inr (.inl p) => ⟨k - a + p.1, by omega⟩
      | .inr (.inr p) => ⟨2 * n - k + a + p.1, by omega⟩ := rfl

@[simp, grind =] lemma grassmannBlockEquiv_inl_inl {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (p : Fin (2 * a)) :
    grassmannBlockEquiv hk ha (.inl (.inl p)) =
      if h : p.1 < a then ⟨p.1, by omega⟩ else ⟨2 * n - 2 * a + p.1, by omega⟩ := rfl

@[simp, grind =] lemma grassmannBlockEquiv_inl_inr {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (p : Fin (k - 2 * a)) :
    grassmannBlockEquiv hk ha (.inl (.inr p)) = ⟨a + p.1, by omega⟩ := rfl

@[simp, grind =] lemma grassmannBlockEquiv_inr_inl {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (p : Fin (2 * (n - k + a))) :
    grassmannBlockEquiv hk ha (.inr (.inl p)) = ⟨k - a + p.1, by omega⟩ := rfl

@[simp, grind =] lemma grassmannBlockEquiv_inr_inr {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (p : Fin (k - 2 * a)) :
    grassmannBlockEquiv hk ha (.inr (.inr p)) = ⟨2 * n - k + a + p.1, by omega⟩ := rfl

private def grassmannBlockJ (R : Type*) [Ring R] (a r m2 : ℕ) :
    Matrix ((Fin (2 * a) ⊕ Fin r) ⊕ (Fin (2 * m2) ⊕ Fin r))
      ((Fin (2 * a) ⊕ Fin r) ⊕ (Fin (2 * m2) ⊕ Fin r)) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (antiDiagJ R a) 0 0 0)
    (Matrix.fromBlocks 0 0 0 (antiDiagMat R r))
    (Matrix.fromBlocks 0 0 0 (-antiDiagMat R r))
    (Matrix.fromBlocks (antiDiagJ R m2) 0 0 0)

private lemma antiDiagJ_submatrix_grassmannBlockEquiv (R : Type*) [Ring R] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) :
    (antiDiagJ R n).submatrix (grassmannBlockEquiv hk ha) (grassmannBlockEquiv hk ha) =
      grassmannBlockJ R a (k - 2 * a) (n - k + a) := by
  ext x y
  rcases x with (p | p) | (p | p) <;> rcases y with (q | q) | (q | q) <;>
    simp only [Matrix.submatrix_apply, grassmannBlockJ, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, grassmannBlockEquiv_inl_inl,
      grassmannBlockEquiv_inl_inr, grassmannBlockEquiv_inr_inl, grassmannBlockEquiv_inr_inr]
  · have hp0 := p.2; have hq0 := q.2
    by_cases hp : p.1 < a <;> by_cases hq : q.1 < a <;>
      simp only [hp, hq, ↓reduceDIte, antiDiagJ_apply]
    · simp [show p.1 < n by omega, show p.1 + q.1 ≠ 2 * n - 1 by omega,
        show p.1 + q.1 ≠ 2 * a - 1 by omega]
    · simp [show p.1 < n by omega, show p.1 + (2 * n - 2 * a + q.1) = 2 * n - 1 ↔
        p.1 + q.1 = 2 * a - 1 by omega]
    · simp [show ¬ (2 * n - 2 * a + p.1 < n) by omega,
        show 2 * n - 2 * a + p.1 + q.1 = 2 * n - 1 ↔ p.1 + q.1 = 2 * a - 1 by omega]
    · simp [show ¬ (2 * n - 2 * a + p.1 < n) by omega,
        show 2 * n - 2 * a + p.1 + (2 * n - 2 * a + q.1) ≠ 2 * n - 1 by omega,
        show p.1 + q.1 ≠ 2 * a - 1 by omega]
  · have hp0 : p.1 < 2 * a := p.2; have hq : q.1 + 2 * a < k := by have := q.2; omega
    by_cases hp' : p.1 < a
    · simp [hp', antiDiagJ_apply, show p.1 + (a + q.1) ≠ 2 * n - 1 by omega]
    · simp [hp', antiDiagJ_apply, show 2 * n - 2 * a + p.1 + (a + q.1) ≠ 2 * n - 1 by omega]
  · have hp0 : p.1 < 2 * a := p.2; have hq : k - a + q.1 < 2 * n - k + a := by have := q.2; omega
    by_cases hp' : p.1 < a
    · simp [hp', antiDiagJ_apply, show p.1 + (k - a + q.1) ≠ 2 * n - 1 by omega]
    · simp [hp', antiDiagJ_apply, show 2 * n - 2 * a + p.1 + (k - a + q.1) ≠ 2 * n - 1 by omega]
  · have hp0 : p.1 < 2 * a := p.2; have hq : q.1 + 2 * a < k := by have := q.2; omega
    by_cases hp' : p.1 < a
    · simp [hp', antiDiagJ_apply, show p.1 + (2 * n - k + a + q.1) ≠ 2 * n - 1 by omega]
    · simp [hp', antiDiagJ_apply,
        show 2 * n - 2 * a + p.1 + (2 * n - k + a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq0 : q.1 < 2 * a := q.2
    by_cases hq' : q.1 < a
    · simp [hq', antiDiagJ_apply, show a + p.1 + q.1 ≠ 2 * n - 1 by omega]
    · simp [hq', antiDiagJ_apply, show a + p.1 + (2 * n - 2 * a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq : q.1 + 2 * a < k := by have := q.2; omega
    simp [antiDiagJ_apply, show a + p.1 + (a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq : k - a + q.1 < 2 * n - k + a := by have := q.2; omega
    simp [antiDiagJ_apply, show a + p.1 + (k - a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq : q.1 + 2 * a < k := by have := q.2; omega
    rw [antiDiagJ_apply, antiDiagMat_apply]
    simp only [show a + p.1 < n by omega, ↓reduceIte, Fin.ext_iff, Fin.val_rev]
    simp [show a + p.1 + (2 * n - k + a + q.1) = 2 * n - 1 ↔ k - 2 * a - (p.1 + 1) = q.1 by omega]
  · have hp : k - a + p.1 < 2 * n - k + a := by have := p.2; omega
    have hq0 : q.1 < 2 * a := q.2
    by_cases hq' : q.1 < a
    · simp [hq', antiDiagJ_apply, show k - a + p.1 + q.1 ≠ 2 * n - 1 by omega]
    · simp [hq', antiDiagJ_apply, show k - a + p.1 + (2 * n - 2 * a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : k - a + p.1 < 2 * n - k + a := by have := p.2; omega
    have hq : q.1 + 2 * a < k := by have := q.2; omega
    simp [antiDiagJ_apply, show k - a + p.1 + (a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : k - a + p.1 < 2 * n - k + a := by have := p.2; omega
    have hq : k - a + q.1 < 2 * n - k + a := by have := q.2; omega
    rw [antiDiagJ_apply, antiDiagJ_apply]
    simp only [show k - a + p.1 < n ↔ p.1 < n - k + a by omega,
      show k - a + p.1 + (k - a + q.1) = 2 * n - 1 ↔ p.1 + q.1 = 2 * (n - k + a) - 1 by omega]
  · have hp : k - a + p.1 < 2 * n - k + a := by have := p.2; omega
    have hq : q.1 + 2 * a < k := by have := q.2; omega
    simp [antiDiagJ_apply, show k - a + p.1 + (2 * n - k + a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq0 : q.1 < 2 * a := q.2
    by_cases hq' : q.1 < a
    · simp [hq', antiDiagJ_apply, show 2 * n - k + a + p.1 + q.1 ≠ 2 * n - 1 by omega]
    · simp [hq', antiDiagJ_apply,
        show 2 * n - k + a + p.1 + (2 * n - 2 * a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq : q.1 + 2 * a < k := by have := q.2; omega
    rw [antiDiagJ_apply, antiDiagMat_apply]
    simp only [show ¬ (2 * n - k + a + p.1 < n) by omega, ↓reduceIte, Fin.ext_iff, Fin.val_rev]
    have hiff : 2 * n - k + a + p.1 + (a + q.1) = 2 * n - 1 ↔ k - 2 * a - (p.1 + 1) = q.1 := by
      omega
    by_cases h : k - 2 * a - (p.1 + 1) = q.1 <;> simp [h, hiff]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq : k - a + q.1 < 2 * n - k + a := by have := q.2; omega
    simp [antiDiagJ_apply, show 2 * n - k + a + p.1 + (k - a + q.1) ≠ 2 * n - 1 by omega]
  · have hp : p.1 + 2 * a < k := by have := p.2; omega
    have hq : q.1 + 2 * a < k := by have := q.2; omega
    simp [antiDiagJ_apply, show 2 * n - k + a + p.1 + (2 * n - k + a + q.1) ≠ 2 * n - 1 by omega]

/-- Block matrix constructor in the `(Block 1+5, Block 2; Block 3, Block 4)` decomposition for
`grassmannStabilizer`. -/
def grassmannStabBlockMat {R : Type*} [Zero R] {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (g g4 : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) R)
    (h : Matrix (Fin (2 * (n - k + a))) (Fin (2 * (n - k + a))) R)
    (U : Matrix (Fin (k - 2 * a)) (Fin (2 * a)) R)
    (X : Matrix (Fin (k - 2 * a)) (Fin (2 * (n - k + a))) R)
    (Z : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) R)
    (V : Matrix (Fin (2 * a)) (Fin (k - 2 * a)) R)
    (K : Matrix (Fin (2 * (n - k + a))) (Fin (k - 2 * a)) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (Matrix.fromBlocks (Matrix.fromBlocks sA 0 U g) (Matrix.fromBlocks 0 V X Z)
    0 (Matrix.fromBlocks h K 0 g4)).submatrix
      (grassmannBlockEquiv hk ha).symm (grassmannBlockEquiv hk ha).symm

/-- Defining formula for `PadicGL.grassmannStabBlockMat`. -/
lemma grassmannStabBlockMat_def {R : Type*} [Zero R] {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (g g4 : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) R)
    (h : Matrix (Fin (2 * (n - k + a))) (Fin (2 * (n - k + a))) R)
    (U : Matrix (Fin (k - 2 * a)) (Fin (2 * a)) R)
    (X : Matrix (Fin (k - 2 * a)) (Fin (2 * (n - k + a))) R)
    (Z : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) R)
    (V : Matrix (Fin (2 * a)) (Fin (k - 2 * a)) R)
    (K : Matrix (Fin (2 * (n - k + a))) (Fin (k - 2 * a)) R) :
    grassmannStabBlockMat hk ha sA g g4 h U X Z V K =
      (Matrix.fromBlocks (Matrix.fromBlocks sA 0 U g) (Matrix.fromBlocks 0 V X Z)
        0 (Matrix.fromBlocks h K 0 g4)).submatrix
          (grassmannBlockEquiv hk ha).symm (grassmannBlockEquiv hk ha).symm := rfl

@[simp, grind =] lemma grassmannStabBlockMat_submatrix {R : Type*} [Zero R] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k)
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (g g4 : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) R)
    (h : Matrix (Fin (2 * (n - k + a))) (Fin (2 * (n - k + a))) R)
    (U : Matrix (Fin (k - 2 * a)) (Fin (2 * a)) R)
    (X : Matrix (Fin (k - 2 * a)) (Fin (2 * (n - k + a))) R)
    (Z : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) R)
    (V : Matrix (Fin (2 * a)) (Fin (k - 2 * a)) R)
    (K : Matrix (Fin (2 * (n - k + a))) (Fin (k - 2 * a)) R) :
    (grassmannStabBlockMat hk ha sA g g4 h U X Z V K).submatrix
        (grassmannBlockEquiv hk ha) (grassmannBlockEquiv hk ha) =
      Matrix.fromBlocks (Matrix.fromBlocks sA 0 U g) (Matrix.fromBlocks 0 V X Z)
        0 (Matrix.fromBlocks h K 0 g4) := by
  rw [grassmannStabBlockMat_def, Matrix.submatrix_submatrix]
  ext x y; simp

private lemma antiDiagSymplectic_left_mul_J {R : Type*} [CommRing R] {r : ℕ}
    {S : Matrix (Fin (2 * r)) (Fin (2 * r)) R}
    (hS : Sᵀ * antiDiagJ R r * S = antiDiagJ R r) :
    S * antiDiagJ R r * (Sᵀ * antiDiagJ R r) = -1 ∧
      ∃ u : GL (Fin (2 * r)) R, u.val = S ∧ u ∈ antiDiagSymplectic R r := by
  have hL : (-antiDiagJ R r * Sᵀ * antiDiagJ R r) * S = 1 := by
    calc (-antiDiagJ R r * Sᵀ * antiDiagJ R r) * S
          = -antiDiagJ R r * (Sᵀ * antiDiagJ R r * S) := by simp only [Matrix.mul_assoc]
      _ = -antiDiagJ R r * antiDiagJ R r := by rw [hS]
      _ = -(antiDiagJ R r * antiDiagJ R r) := Matrix.neg_mul _ _
      _ = 1 := by rw [antiDiagJ_mul_self, neg_neg]
  have hR : S * (-antiDiagJ R r * Sᵀ * antiDiagJ R r) = 1 := mul_eq_one_comm.mp hL
  refine ⟨?_, ⟨S, -antiDiagJ R r * Sᵀ * antiDiagJ R r, hR, hL⟩, rfl, hS⟩
  calc S * antiDiagJ R r * (Sᵀ * antiDiagJ R r)
        = -(S * (-antiDiagJ R r * Sᵀ * antiDiagJ R r)) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = -1 := by rw [hR]

private lemma grassmannBlock_lowerLeft_zero_iff {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) (s : GL (Fin (2 * n)) F) :
    grassmannRep F n k a * s * (grassmannRep F n k a)⁻¹ ∈
        twoBlockParabolicFin F k (by omega : k ≤ 2 * n) ↔
      ∀ (x : Fin (2 * (n - k + a)) ⊕ Fin (k - 2 * a))
        (y : Fin (2 * a) ⊕ Fin (k - 2 * a)),
        s.val (grassmannBlockEquiv hk ha (.inr x)) (grassmannBlockEquiv hk ha (.inl y)) = 0 := by
  rw [mem_twoBlockParabolicFin_iff]
  have hrep : grassmannRep F n k a = permUnit F (grassmannPerm n k a) :=
    Units.ext ((grassmannRep_def F n k a).trans (permUnit_def F (grassmannPerm n k a)).symm)
  have hconj : ∀ i j : Fin (2 * n),
      (grassmannRep F n k a * s * (grassmannRep F n k a)⁻¹).val i j =
        s.val (grassmannPerm n k a i) (grassmannPerm n k a j) := fun i j ↦ by
    rw [hrep, permUnit_conj_apply, grassmannPerm_symm]
  simp_rw [hconj]
  have hinl : ∀ i : Fin (2 * n),
      (∃ j : Fin (2 * n), j.1 < k ∧ grassmannPerm n k a j = i) ↔
        ((grassmannBlockEquiv hk ha).symm i).isLeft = true := fun i ↦ by
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hval := grassmannPerm_def n k a j
      simp only [hk, ha, and_self, ↓reduceIte] at hval
      dsimp only [grassmannBlockEquiv, Equiv.coe_fn_symm_mk]
      split_ifs at hval ⊢ <;> first | rfl | omega
    · intro hL
      refine ⟨grassmannPerm n k a i, ?_, (grassmannPerm n k a).apply_symm_apply i⟩
      have hval := grassmannPerm_def n k a i
      simp only [hk, ha, and_self, ↓reduceIte] at hval
      dsimp only [grassmannBlockEquiv, Equiv.coe_fn_symm_mk] at hL
      split_ifs at hL hval <;> first | omega | simp at hL
  have hinr : ∀ i : Fin (2 * n),
      (∃ j : Fin (2 * n), k ≤ j.1 ∧ grassmannPerm n k a j = i) ↔
        ((grassmannBlockEquiv hk ha).symm i).isRight = true := fun i ↦ by
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hval := grassmannPerm_def n k a j
      simp only [hk, ha, and_self, ↓reduceIte] at hval
      dsimp only [grassmannBlockEquiv, Equiv.coe_fn_symm_mk]
      split_ifs at hval ⊢ <;> first | rfl | omega
    · intro hR
      refine ⟨grassmannPerm n k a i, ?_, (grassmannPerm n k a).apply_symm_apply i⟩
      have hval := grassmannPerm_def n k a i
      simp only [hk, ha, and_self, ↓reduceIte] at hval
      dsimp only [grassmannBlockEquiv, Equiv.coe_fn_symm_mk] at hR
      split_ifs at hR hval <;> first | omega | simp at hR
  constructor
  · intro hP x y
    obtain ⟨i, hi, hiEq⟩ := (hinr (grassmannBlockEquiv hk ha (.inr x))).mpr (by simp)
    obtain ⟨j, hj, hjEq⟩ := (hinl (grassmannBlockEquiv hk ha (.inl y))).mpr (by simp)
    rw [← hiEq, ← hjEq]; exact hP i j hi hj
  · intro h0 i j hi hj
    have hiR := (hinr (grassmannPerm n k a i)).mp ⟨i, hi, rfl⟩
    have hjL := (hinl (grassmannPerm n k a j)).mp ⟨j, hj, rfl⟩
    cases hx : (grassmannBlockEquiv hk ha).symm (grassmannPerm n k a i) with
    | inl _ => simp [hx] at hiR
    | inr x =>
      cases hy : (grassmannBlockEquiv hk ha).symm (grassmannPerm n k a j) with
      | inr _ => simp [hy] at hjL
      | inl y =>
        have h1 : grassmannPerm n k a i = grassmannBlockEquiv hk ha (.inr x) := by
          rw [← hx]; exact ((grassmannBlockEquiv hk ha).apply_symm_apply _).symm
        have h2 : grassmannPerm n k a j = grassmannBlockEquiv hk ha (.inl y) := by
          rw [← hy]; exact ((grassmannBlockEquiv hk ha).apply_symm_apply _).symm
        rw [h1, h2]; exact h0 x y

private lemma fromBlocks_symp_eq_iff {F : Type*} [Field F] {a r m2 : ℕ}
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) F) (g : GL (Fin r) F)
    (h : Matrix (Fin (2 * m2)) (Fin (2 * m2)) F)
    (U : Matrix (Fin r) (Fin (2 * a)) F) (X : Matrix (Fin r) (Fin (2 * m2)) F)
    (Z : Matrix (Fin r) (Fin r) F) (V : Matrix (Fin (2 * a)) (Fin r) F)
    (K : Matrix (Fin (2 * m2)) (Fin r) F) :
    (Matrix.fromBlocks (Matrix.fromBlocks sA 0 U g.val)
      (Matrix.fromBlocks 0 V X Z) 0
      (Matrix.fromBlocks h K 0 (antiDiagInvTranspose g).val))ᵀ *
        grassmannBlockJ F a r m2 *
      Matrix.fromBlocks (Matrix.fromBlocks sA 0 U g.val)
        (Matrix.fromBlocks 0 V X Z) 0
        (Matrix.fromBlocks h K 0 (antiDiagInvTranspose g).val) =
      grassmannBlockJ F a r m2 ↔
      sAᵀ * antiDiagJ F a * sA = antiDiagJ F a ∧
      hᵀ * antiDiagJ F m2 * h = antiDiagJ F m2 ∧
      sAᵀ * antiDiagJ F a * V + Uᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val = 0 ∧
      Xᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val + hᵀ * antiDiagJ F m2 * K = 0 ∧
      (antiDiagInvTranspose g).valᵀ * antiDiagMat F r * Z -
        Zᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val =
          Vᵀ * antiDiagJ F a * V + Kᵀ * antiDiagJ F m2 * K := by
  have hg4 : g.valᵀ * (antiDiagMat F r * (antiDiagInvTranspose g).val) = antiDiagMat F r := by
    rw [coe_antiDiagInvTranspose]
    calc g.valᵀ * (antiDiagMat F r * (antiDiagMat F r * g.invᵀ * antiDiagMat F r))
          = (g.valᵀ * ((antiDiagMat F r * antiDiagMat F r) * g.invᵀ)) * antiDiagMat F r := by
              simp only [Matrix.mul_assoc]
      _ = (g.valᵀ * g.invᵀ) * antiDiagMat F r := by rw [antiDiagMat_mul_self, Matrix.one_mul]
      _ = antiDiagMat F r := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one,
          Matrix.one_mul]
  have hg4' : (antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * g.val) = antiDiagMat F r := by
    have ht := congrArg Matrix.transpose hg4
    simp only [Matrix.transpose_mul, antiDiagMat_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc] at ht
    exact ht
  dsimp only [grassmannBlockJ]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.fromBlocks_inj, Matrix.mul_assoc, hg4, hg4',
    true_and, and_true]
  constructor
  · rintro ⟨hS, hV, _, hH, hK, _, hZ⟩
    refine ⟨hS, hH, hV, by rw [add_comm]; exact hK, ?_⟩
    rw [sub_eq_iff_eq_add]
    calc (antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * Z)
          = (antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * Z) +
              (Vᵀ * (antiDiagJ F a * V) + -((antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * Z)) +
                (Kᵀ * (antiDiagJ F m2 * K) +
                  Zᵀ * (antiDiagMat F r * (antiDiagInvTranspose g).val))) := by
              rw [hZ, add_zero]
      _ = Vᵀ * (antiDiagJ F a * V) + Kᵀ * (antiDiagJ F m2 * K) +
            Zᵀ * (antiDiagMat F r * (antiDiagInvTranspose g).val) := by abel
  · rintro ⟨hS, hH, hV, hK, hZ⟩
    have hV' : Vᵀ * (antiDiagJ F a * sA) +
        -((antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * U)) = 0 := by
      have ht := congrArg Matrix.transpose hV
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        antiDiagJ_transpose, antiDiagMat_transpose, Matrix.transpose_zero, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc] at ht
      simpa only [neg_add, neg_neg, neg_zero] using congrArg Neg.neg ht
    have hK' : -((antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * X)) +
        Kᵀ * (antiDiagJ F m2 * h) = 0 := by
      have ht := congrArg Matrix.transpose hK
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        antiDiagJ_transpose, antiDiagMat_transpose, Matrix.transpose_zero, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc] at ht
      simpa only [neg_add, neg_neg, neg_zero] using congrArg Neg.neg ht
    refine ⟨hS, hV, hV', hH, by rw [add_comm]; exact hK, hK', ?_⟩
    calc Vᵀ * (antiDiagJ F a * V) + -((antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * Z)) +
          (Kᵀ * (antiDiagJ F m2 * K) + Zᵀ * (antiDiagMat F r * (antiDiagInvTranspose g).val))
          = (Vᵀ * (antiDiagJ F a * V) + Kᵀ * (antiDiagJ F m2 * K)) -
              ((antiDiagInvTranspose g).valᵀ * (antiDiagMat F r * Z) -
                Zᵀ * (antiDiagMat F r * (antiDiagInvTranspose g).val)) := by abel
      _ = 0 := by rw [hZ, sub_self]

/-- **Exact block characterization of $S_{k,a}$**: an element $s \in \mathrm{GL}_{2n}(F)$ lies in
`grassmannStabilizer F hk a` if and only if in the `(a, r, m, r, a)` decomposition
(`grassmannBlockEquiv`) it has the block form `grassmannStabBlockMat` with
$s_a \in \mathrm{Sp}_{2a}(F)$, $g \in \mathrm{GL}_r(F)$, $h \in \mathrm{Sp}_m(F)$,
$g^\#$ in block $(4,4)$, $V = s_a J_{2a} U^\top w_{0,r} g^\#$,
$K = h J_m X^\top w_{0,r} g^\#$, and
$(g^\#)^\top w_{0,r} Z - Z^\top w_{0,r} g^\# = V^\top J_{2a} V + K^\top J_m K$. -/
theorem grassmannStabilizer_block_iff {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) (s : GL (Fin (2 * n)) F) :
    s ∈ grassmannStabilizer F hk a ↔
      ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (k - 2 * a)) F)
        (h : antiDiagSymplectic F (n - k + a))
        (U : Matrix (Fin (k - 2 * a)) (Fin (2 * a)) F)
        (X : Matrix (Fin (k - 2 * a)) (Fin (2 * (n - k + a))) F)
        (Z : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) F),
        let V := sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F (k - 2 * a) *
          (antiDiagInvTranspose g).val
        let K := h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F (k - 2 * a) *
          (antiDiagInvTranspose g).val
        (antiDiagInvTranspose g).valᵀ * antiDiagMat F (k - 2 * a) * Z -
          Zᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val =
            Vᵀ * antiDiagJ F a * V + Kᵀ * antiDiagJ F (n - k + a) * K ∧
        s.val = grassmannStabBlockMat hk ha sA.1.val g.val (antiDiagInvTranspose g).val h.1.val
          U X Z V K := by
  let e := grassmannBlockEquiv hk ha
  have hJ : (antiDiagJ F n).submatrix e e = grassmannBlockJ F a (k - 2 * a) (n - k + a) :=
    antiDiagJ_submatrix_grassmannBlockEquiv F hk ha
  rw [mem_grassmannStabilizer_iff, mem_antiDiagSymplectic_iff,
    grassmannBlock_lowerLeft_zero_iff hk ha]
  constructor
  · rintro ⟨hSp, hLL⟩
    let M := s.val.submatrix e e
    have hM_sp : Mᵀ * grassmannBlockJ F a (k - 2 * a) (n - k + a) * M =
        grassmannBlockJ F a (k - 2 * a) (n - k + a) := by
      have h1 := congrArg (fun A : Matrix _ _ F ↦ A.submatrix e e) hSp
      rw [← hJ]; dsimp only [M]
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      exact h1
    let sA0 := Matrix.toBlocks₁₁ (Matrix.toBlocks₁₁ M)
    let B12 := Matrix.toBlocks₁₂ (Matrix.toBlocks₁₁ M)
    let U := Matrix.toBlocks₂₁ (Matrix.toBlocks₁₁ M)
    let g0 := Matrix.toBlocks₂₂ (Matrix.toBlocks₁₁ M)
    let B13 := Matrix.toBlocks₁₁ (Matrix.toBlocks₁₂ M)
    let V := Matrix.toBlocks₁₂ (Matrix.toBlocks₁₂ M)
    let X := Matrix.toBlocks₂₁ (Matrix.toBlocks₁₂ M)
    let Z := Matrix.toBlocks₂₂ (Matrix.toBlocks₁₂ M)
    let h0 := Matrix.toBlocks₁₁ (Matrix.toBlocks₂₂ M)
    let K := Matrix.toBlocks₁₂ (Matrix.toBlocks₂₂ M)
    let B43 := Matrix.toBlocks₂₁ (Matrix.toBlocks₂₂ M)
    let g40 := Matrix.toBlocks₂₂ (Matrix.toBlocks₂₂ M)
    have hM_eq : M = Matrix.fromBlocks (Matrix.fromBlocks sA0 B12 U g0)
        (Matrix.fromBlocks B13 V X Z) 0 (Matrix.fromBlocks h0 K B43 g40) := by
      have h21 : Matrix.toBlocks₂₁ M = 0 := by ext x y; exact hLL x y
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h21,
        ← Matrix.fromBlocks_toBlocks (Matrix.toBlocks₁₁ M),
        ← Matrix.fromBlocks_toBlocks (Matrix.toBlocks₁₂ M),
        ← Matrix.fromBlocks_toBlocks (Matrix.toBlocks₂₂ M)]
    rw [hM_eq] at hM_sp
    dsimp only [grassmannBlockJ] at hM_sp
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.fromBlocks_inj, Matrix.mul_assoc] at hM_sp
    rcases hM_sp with ⟨⟨hsA_sp, hB12_eq, -, -⟩, ⟨hB13_eq, hV_eq, hB43_eq, hg4_eq⟩, -, -⟩
    have hsA_sp' : sA0ᵀ * antiDiagJ F a * sA0 = antiDiagJ F a := by
      simpa only [Matrix.mul_assoc] using hsA_sp
    obtain ⟨hsA_inv, sA, hsA_val, hsA_mem⟩ := antiDiagSymplectic_left_mul_J hsA_sp'
    have hB12 : B12 = 0 := by
      have h0 := congrArg (fun A ↦ -(sA0 * antiDiagJ F a) * A) hB12_eq
      have h1 : -(sA0 * antiDiagJ F a) * (sA0ᵀ * (antiDiagJ F a * B12)) =
          -((sA0 * antiDiagJ F a * (sA0ᵀ * antiDiagJ F a)) * B12) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [h1, hsA_inv, Matrix.neg_mul, Matrix.one_mul, neg_neg, Matrix.mul_zero] at h0; exact h0
    have hg4_eq' : g0ᵀ * (antiDiagMat F (k - 2 * a) * g40) = antiDiagMat F (k - 2 * a) := by
      simpa [hB12] using hg4_eq
    have hg_inv : (antiDiagMat F (k - 2 * a) * g0ᵀ * antiDiagMat F (k - 2 * a)) * g40 = 1 := by
      calc (antiDiagMat F (k - 2 * a) * g0ᵀ * antiDiagMat F (k - 2 * a)) * g40
            = antiDiagMat F (k - 2 * a) * (g0ᵀ * (antiDiagMat F (k - 2 * a) * g40)) := by
                simp only [Matrix.mul_assoc]
        _ = antiDiagMat F (k - 2 * a) * antiDiagMat F (k - 2 * a) := by rw [hg4_eq']
        _ = 1 := antiDiagMat_mul_self F (k - 2 * a)
    have hg_invR : g40 * (antiDiagMat F (k - 2 * a) * g0ᵀ * antiDiagMat F (k - 2 * a)) = 1 :=
      mul_eq_one_comm.mp hg_inv
    have hg_inv_val : (antiDiagMat F (k - 2 * a) * g40ᵀ * antiDiagMat F (k - 2 * a)) * g0 = 1 := by
      have ht := congrArg Matrix.transpose hg_inv
      simp only [Matrix.transpose_mul, antiDiagMat_transpose, Matrix.transpose_transpose,
        Matrix.transpose_one] at ht
      have ht2 := mul_eq_one_comm.mp
        (show g40ᵀ * (antiDiagMat F (k - 2 * a) * g0 * antiDiagMat F (k - 2 * a)) = 1 by
          simpa only [Matrix.mul_assoc] using ht)
      have ht3 := congrArg (fun A ↦ antiDiagMat F (k - 2 * a) * A * antiDiagMat F (k - 2 * a)) ht2
      exact mul_eq_one_comm.mp (by
        simpa [Matrix.mul_assoc,
          ← Matrix.mul_assoc (antiDiagMat F (k - 2 * a)) (antiDiagMat F (k - 2 * a))] using ht3)
    let g : GL (Fin (k - 2 * a)) F :=
      { val := g0
        inv := antiDiagMat F (k - 2 * a) * g40ᵀ * antiDiagMat F (k - 2 * a)
        val_inv := mul_eq_one_comm.mp hg_inv_val
        inv_val := hg_inv_val }
    have hg40_eq : g40 = (antiDiagInvTranspose g).val := by
      rw [coe_antiDiagInvTranspose]
      calc g40 = g40 * 1 := (Matrix.mul_one _).symm
        _ = antiDiagMat F (k - 2 * a) * (antiDiagMat F (k - 2 * a) * g40ᵀ *
              antiDiagMat F (k - 2 * a))ᵀ * antiDiagMat F (k - 2 * a) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc,
              ← Matrix.mul_assoc (antiDiagMat F (k - 2 * a)) (antiDiagMat F (k - 2 * a))]
    have hB43 : B43 = 0 := by
      rw [hB12, Matrix.transpose_zero, Matrix.zero_mul, zero_add] at hB43_eq
      have h0 := congrArg (fun A ↦ g40 * antiDiagMat F (k - 2 * a) * A) hB43_eq
      have h1 : g40 * antiDiagMat F (k - 2 * a) * (g0ᵀ * (antiDiagMat F (k - 2 * a) * B43)) =
          (g40 * (antiDiagMat F (k - 2 * a) * g0ᵀ * antiDiagMat F (k - 2 * a))) * B43 := by
        simp only [Matrix.mul_assoc]
      rw [h1, hg_invR, Matrix.one_mul, Matrix.mul_zero] at h0; exact h0
    have hB13 : B13 = 0 := by
      rw [hB43, Matrix.mul_zero, Matrix.mul_zero, add_zero] at hB13_eq
      have h0 := congrArg (fun A ↦ -(sA0 * antiDiagJ F a) * A) hB13_eq
      have h1 : -(sA0 * antiDiagJ F a) * (sA0ᵀ * (antiDiagJ F a * B13)) =
          -((sA0 * antiDiagJ F a * (sA0ᵀ * antiDiagJ F a)) * B13) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [h1, hsA_inv, Matrix.neg_mul, Matrix.one_mul, neg_neg, Matrix.mul_zero] at h0; exact h0
    have hM_clean : M = Matrix.fromBlocks (Matrix.fromBlocks sA.val 0 U g.val)
        (Matrix.fromBlocks 0 V X Z) 0 (Matrix.fromBlocks h0 K 0 (antiDiagInvTranspose g).val) := by
      rw [hM_eq, hsA_val, hB12, hB13, hB43, hg40_eq]
    have hM_sp2 : Mᵀ * grassmannBlockJ F a (k - 2 * a) (n - k + a) * M =
        grassmannBlockJ F a (k - 2 * a) (n - k + a) := by
      rw [← hJ, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      exact congrArg (fun A : Matrix _ _ F ↦ A.submatrix e e) hSp
    rw [hM_clean, fromBlocks_symp_eq_iff] at hM_sp2
    rcases hM_sp2 with ⟨_, hh_sp, hV_rel, hK_rel, hZ_rel⟩
    obtain ⟨hh_inv, h, hh_val, hh_mem⟩ := antiDiagSymplectic_left_mul_J hh_sp
    have hV_sol : V = sA.val * antiDiagJ F a * Uᵀ * antiDiagMat F (k - 2 * a) *
        (antiDiagInvTranspose g).val := by
      have h1 : -V + sA.val * antiDiagJ F a * Uᵀ * antiDiagMat F (k - 2 * a) *
          (antiDiagInvTranspose g).val = 0 := by
        calc -V + sA.val * antiDiagJ F a * Uᵀ * antiDiagMat F (k - 2 * a) *
              (antiDiagInvTranspose g).val
            = (sA0 * antiDiagJ F a * (sA0ᵀ * antiDiagJ F a)) * V +
                sA.val * antiDiagJ F a * Uᵀ * antiDiagMat F (k - 2 * a) *
                  (antiDiagInvTranspose g).val := by
                rw [hsA_inv, Matrix.neg_mul, Matrix.one_mul]
          _ = sA.val * antiDiagJ F a *
                (sA.valᵀ * antiDiagJ F a * V +
                  Uᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val) := by
                rw [hsA_val]; simp only [Matrix.mul_add, Matrix.mul_assoc]
          _ = 0 := by rw [hV_rel, Matrix.mul_zero]
      exact eq_of_neg_add_eq_zero h1
    have hK_sol : K = h.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F (k - 2 * a) *
        (antiDiagInvTranspose g).val := by
      have h1 : h.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F (k - 2 * a) *
          (antiDiagInvTranspose g).val + -K = 0 := by
        calc h.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F (k - 2 * a) *
              (antiDiagInvTranspose g).val + -K
            = h.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F (k - 2 * a) *
                (antiDiagInvTranspose g).val +
              (h0 * antiDiagJ F (n - k + a) * (h0ᵀ * antiDiagJ F (n - k + a))) * K := by
                rw [hh_inv, Matrix.neg_mul, Matrix.one_mul]
          _ = h.val * antiDiagJ F (n - k + a) *
                (Xᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val +
                  h0ᵀ * antiDiagJ F (n - k + a) * K) := by
                rw [hh_val]; simp only [Matrix.mul_add, Matrix.mul_assoc]
          _ = 0 := by rw [hK_rel, Matrix.mul_zero]
      exact (eq_of_add_neg_eq_zero h1).symm
    refine ⟨⟨sA, hsA_mem⟩, g, ⟨h, hh_mem⟩, U, X, Z, ?_, ?_⟩
    · dsimp only; rwa [← hV_sol, ← hK_sol]
    · dsimp only; rw [← hV_sol, ← hK_sol, grassmannStabBlockMat_def, hh_val, ← hM_clean]
      ext i j; simp [M, e]
  · rintro ⟨sA, g, h, U, X, Z, hZ, hs_eq⟩
    let V := sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F (k - 2 * a) *
      (antiDiagInvTranspose g).val
    let K := h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F (k - 2 * a) *
      (antiDiagInvTranspose g).val
    have hM : s.val.submatrix e e =
        Matrix.fromBlocks (Matrix.fromBlocks sA.1.val 0 U g.val)
          (Matrix.fromBlocks 0 V X Z) 0
          (Matrix.fromBlocks h.1.val K 0 (antiDiagInvTranspose g).val) := by
      rw [hs_eq]; exact grassmannStabBlockMat_submatrix hk ha _ _ _ _ _ _ _ _ _
    have hsA_sp : sA.1.valᵀ * antiDiagJ F a * sA.1.val = antiDiagJ F a := sA.2
    have hh_sp : h.1.valᵀ * antiDiagJ F (n - k + a) * h.1.val = antiDiagJ F (n - k + a) := h.2
    have hV_rel : sA.1.valᵀ * antiDiagJ F a * V +
        Uᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val = 0 := by
      dsimp only [V]
      calc sA.1.valᵀ * antiDiagJ F a *
              (sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F (k - 2 * a) *
                (antiDiagInvTranspose g).val) +
            Uᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val
            = ((sA.1.valᵀ * antiDiagJ F a * sA.1.val) * antiDiagJ F a) *
                (Uᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val) +
              Uᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val := by
                simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hsA_sp, antiDiagJ_mul_self, Matrix.neg_mul, Matrix.one_mul, neg_add_cancel]
    have hK_rel : Xᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val +
        h.1.valᵀ * antiDiagJ F (n - k + a) * K = 0 := by
      dsimp only [K]
      calc Xᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val +
            h.1.valᵀ * antiDiagJ F (n - k + a) *
              (h.1.val * antiDiagJ F (n - k + a) * Xᵀ * antiDiagMat F (k - 2 * a) *
                (antiDiagInvTranspose g).val)
            = Xᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val +
              ((h.1.valᵀ * antiDiagJ F (n - k + a) * h.1.val) * antiDiagJ F (n - k + a)) *
                (Xᵀ * antiDiagMat F (k - 2 * a) * (antiDiagInvTranspose g).val) := by
                simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hh_sp, antiDiagJ_mul_self, Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]
    refine ⟨?_, fun x y ↦ ?_⟩
    · have hM_sp := (fromBlocks_symp_eq_iff sA.1.val g h.1.val U X Z V K).mpr
        ⟨hsA_sp, hh_sp, hV_rel, hK_rel, hZ⟩
      rw [← hM, ← hJ, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv] at hM_sp
      have h1 := congrArg (fun A : Matrix _ _ F ↦ A.submatrix e.symm e.symm) hM_sp
      simpa [Matrix.submatrix_submatrix] using h1
    · have h0 := congrArg (fun A : Matrix _ _ F ↦ A (.inr x) (.inl y)) hM
      simpa [Matrix.submatrix_apply] using h0

/-- Over a field of characteristic zero, the skew-symmetric equation
$(g^\#)^\top w_{0,r} Z - Z^\top w_{0,r} g^\# = \Theta$ (for $\Theta^\top = -\Theta$) holds iff
$Z = g w_{0,r} (T + \frac{1}{2}\Theta)$ for some symmetric matrix $T = T^\top$. -/
theorem grassmannStabilizer_blockZ_charZero_iff {F : Type*} [Field F] [CharZero F] {r : ℕ}
    (g : GL (Fin r) F) (Z Θ : Matrix (Fin r) (Fin r) F) (hΘ : Θᵀ = -Θ) :
    (antiDiagInvTranspose g).valᵀ * antiDiagMat F r * Z -
        Zᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val = Θ ↔
      ∃ T : Matrix (Fin r) (Fin r) F, Tᵀ = T ∧
        Z = g.val * antiDiagMat F r * (T + (2⁻¹ : F) • Θ) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hgw : (antiDiagInvTranspose g).valᵀ * antiDiagMat F r = antiDiagMat F r * g.inv := by
    rw [coe_antiDiagInvTranspose, Matrix.transpose_mul, Matrix.transpose_mul,
      antiDiagMat_transpose, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
      antiDiagMat_mul_self, Matrix.mul_one]
  have hwg : antiDiagMat F r * (antiDiagInvTranspose g).val = g.invᵀ * antiDiagMat F r := by
    rw [coe_antiDiagInvTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, antiDiagMat_mul_self,
      Matrix.one_mul]
  constructor
  · intro hZ
    let W := antiDiagMat F r * g.inv * Z
    have hW : W - Wᵀ = Θ := by
      have hWT : Wᵀ = Zᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val := by
        dsimp only [W]
        calc (antiDiagMat F r * g.inv * Z)ᵀ
              = Zᵀ * (g.invᵀ * antiDiagMat F r) := by
                  simp only [Matrix.transpose_mul, antiDiagMat_transpose, Matrix.mul_assoc]
          _ = Zᵀ * (antiDiagMat F r * (antiDiagInvTranspose g).val) := by rw [← hwg]
          _ = Zᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val := (Matrix.mul_assoc _ _ _).symm
      rw [hWT]; dsimp only [W]; rwa [← hgw]
    refine ⟨(2⁻¹ : F) • (W + Wᵀ), by simp [Matrix.transpose_add, add_comm], ?_⟩
    have hsum : (2⁻¹ : F) • (W + Wᵀ) + (2⁻¹ : F) • Θ = W := by
      rw [← hW, ← smul_add]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, smul_eq_mul]; field_simp [h2]; ring
    rw [hsum]; dsimp only [W]
    calc Z = (g.val * (antiDiagMat F r * antiDiagMat F r) * g.inv) * Z := by
            rw [antiDiagMat_mul_self, Matrix.mul_one, g.val_inv, Matrix.one_mul]
      _ = g.val * antiDiagMat F r * (antiDiagMat F r * g.inv * Z) := by simp only [Matrix.mul_assoc]
  · rintro ⟨T, hT, rfl⟩
    have hW : (antiDiagInvTranspose g).valᵀ * antiDiagMat F r *
        (g.val * antiDiagMat F r * (T + (2⁻¹ : F) • Θ)) = T + (2⁻¹ : F) • Θ := by
      rw [hgw]
      calc antiDiagMat F r * g.inv * (g.val * antiDiagMat F r * (T + (2⁻¹ : F) • Θ))
            = (antiDiagMat F r * ((g.inv * g.val) * antiDiagMat F r)) * (T + (2⁻¹ : F) • Θ) := by
                simp only [Matrix.mul_assoc]
        _ = T + (2⁻¹ : F) • Θ := by
              rw [g.inv_val, Matrix.one_mul, antiDiagMat_mul_self, Matrix.one_mul]
    have hWt : (g.val * antiDiagMat F r * (T + (2⁻¹ : F) • Θ))ᵀ * antiDiagMat F r *
        (antiDiagInvTranspose g).val = (T + (2⁻¹ : F) • Θ)ᵀ := by
      have ht := congrArg Matrix.transpose hW
      simpa only [Matrix.transpose_mul, antiDiagMat_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc] using ht
    rw [hW, hWt, Matrix.transpose_add, Matrix.transpose_smul, hT, hΘ]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]; field_simp [h2]; ring

lemma grassmannStabBlockMat_diag_mul {R : Type*} [Semiring R] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k)
    (sA₁ sA₂ : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (g₁ g₂ g4₁ g4₂ : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) R)
    (h₁ h₂ : Matrix (Fin (2 * (n - k + a))) (Fin (2 * (n - k + a))) R) :
    grassmannStabBlockMat hk ha sA₁ g₁ g4₁ h₁ 0 0 0 0 0 *
      grassmannStabBlockMat hk ha sA₂ g₂ g4₂ h₂ 0 0 0 0 0 =
      grassmannStabBlockMat hk ha (sA₁ * sA₂) (g₁ * g₂) (g4₁ * g4₂) (h₁ * h₂) 0 0 0 0 0 := by
  simp only [grassmannStabBlockMat_def, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

lemma grassmannStabBlockMat_diag_one {R : Type*} [Semiring R] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) :
    grassmannStabBlockMat (R := R) hk ha 1 1 1 1 0 0 0 0 0 = 1 := by
  rw [grassmannStabBlockMat_def, Matrix.fromBlocks_zero, Matrix.fromBlocks_one,
    Matrix.fromBlocks_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Auxiliary `GL (Fin (2 * n)) F` unit for the block-diagonal Levi embedding into $S_{k,a}$. -/
def grassmannStabilizerLeviUnit {F : Type*} [Field F] {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k)
    (t : antiDiagSymplectic F a × GL (Fin (k - 2 * a)) F × antiDiagSymplectic F (n - k + a)) :
    GL (Fin (2 * n)) F where
  val := grassmannStabBlockMat hk ha t.1.1.val t.2.1.val
    (antiDiagInvTranspose t.2.1).val t.2.2.1.val 0 0 0 0 0
  inv := grassmannStabBlockMat hk ha t.1.1.inv t.2.1.inv
    (antiDiagInvTranspose t.2.1).inv t.2.2.1.inv 0 0 0 0 0
  val_inv := by
    rw [grassmannStabBlockMat_diag_mul, Units.val_inv, Units.val_inv, Units.val_inv,
      Units.val_inv, grassmannStabBlockMat_diag_one]
  inv_val := by
    rw [grassmannStabBlockMat_diag_mul, Units.inv_val, Units.inv_val, Units.inv_val,
      Units.inv_val, grassmannStabBlockMat_diag_one]

@[simp, grind =] lemma coe_grassmannStabilizerLeviUnit {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k)
    (t : antiDiagSymplectic F a × GL (Fin (k - 2 * a)) F × antiDiagSymplectic F (n - k + a)) :
    (grassmannStabilizerLeviUnit hk ha t).val =
      grassmannStabBlockMat hk ha t.1.1.val t.2.1.val
        (antiDiagInvTranspose t.2.1).val t.2.2.1.val 0 0 0 0 0 := rfl

lemma grassmannStabilizerLeviUnit_mem {F : Type*} [Field F] {n k a : ℕ} (hk : k ≤ n)
    (ha : 2 * a ≤ k)
    (t : antiDiagSymplectic F a × GL (Fin (k - 2 * a)) F × antiDiagSymplectic F (n - k + a)) :
    grassmannStabilizerLeviUnit hk ha t ∈ grassmannStabilizer F hk a :=
  (grassmannStabilizer_block_iff hk ha _).mpr ⟨t.1, t.2.1, t.2.2, 0, 0, 0, by simp, by simp⟩

/-- Explicit Levi subgroup embedding
$\mathrm{Sp}_{2a}(F) \times \mathrm{GL}_r(F) \times \mathrm{Sp}_m(F) \hookrightarrow S_{k,a}$
into `grassmannStabilizer F hk a`. -/
def grassmannStabilizerLeviHom {F : Type*} [Field F] {n k a : ℕ} (hk : k ≤ n) (ha : 2 * a ≤ k) :
    antiDiagSymplectic F a × GL (Fin (k - 2 * a)) F × antiDiagSymplectic F (n - k + a) →*
      grassmannStabilizer F hk a where
  toFun t := ⟨grassmannStabilizerLeviUnit hk ha t, grassmannStabilizerLeviUnit_mem hk ha t⟩
  map_one' := Subtype.ext <| Units.ext <| by
    change (grassmannStabilizerLeviUnit hk ha 1).val = 1
    simp only [coe_grassmannStabilizerLeviUnit, Prod.fst_one, Prod.snd_one, Subgroup.coe_one,
      map_one, Units.val_one]
    exact grassmannStabBlockMat_diag_one (R := F) hk ha
  map_mul' t₁ t₂ := Subtype.ext <| Units.ext <| by
    change (grassmannStabilizerLeviUnit hk ha (t₁ * t₂)).val =
      (grassmannStabilizerLeviUnit hk ha t₁).val * (grassmannStabilizerLeviUnit hk ha t₂).val
    simp only [coe_grassmannStabilizerLeviUnit, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul,
      map_mul, Units.val_mul, grassmannStabBlockMat_diag_mul]

/-- Defining matrix formula for `PadicGL.grassmannStabilizerLeviHom`. -/
lemma grassmannStabilizerLeviHom_def {F : Type*} [Field F] {n k a : ℕ} (hk : k ≤ n)
    (ha : 2 * a ≤ k)
    (t : antiDiagSymplectic F a × GL (Fin (k - 2 * a)) F × antiDiagSymplectic F (n - k + a)) :
    (grassmannStabilizerLeviHom hk ha t).1.val =
      grassmannStabBlockMat hk ha t.1.1.val t.2.1.val
        (antiDiagInvTranspose t.2.1).val t.2.2.1.val 0 0 0 0 0 := rfl

/-- The Levi embedding `grassmannStabilizerLeviHom` is injective. -/
theorem grassmannStabilizerLeviHom_injective {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) :
    Function.Injective (grassmannStabilizerLeviHom (F := F) hk ha) := by
  intro t₁ t₂ hEq
  have hM := congrArg (fun s : grassmannStabilizer F hk a ↦
    s.1.val.submatrix (grassmannBlockEquiv hk ha) (grassmannBlockEquiv hk ha)) hEq
  simp only [grassmannStabilizerLeviHom_def, grassmannStabBlockMat_submatrix,
    Matrix.fromBlocks_inj] at hM
  exact Prod.ext (Subtype.ext (Units.ext hM.1.1))
    (Prod.ext (Units.ext hM.1.2.2.2) (Subtype.ext (Units.ext hM.2.2.2.1)))

/-- Complementary symplectic subspace $Y_{k,a} = \mathrm{span}\{e_{k-a+1},\dots,f_{k-a+1}\}$. -/
def grassmannComplY (F : Type*) [Field F] (n k a : ℕ) :
    Submodule F (Fin (2 * n) → F) where
  carrier := {v | ∀ i : Fin (2 * n), i.1 < k - a ∨ 2 * n - k + a ≤ i.1 → v i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx i hi := by simp [hx i hi]

/-- Underlying carrier set of `PadicGL.grassmannComplY`. -/
lemma grassmannComplY_def (F : Type*) [Field F] (n k a : ℕ) :
    (grassmannComplY F n k a : Set (Fin (2 * n) → F)) =
      {v | ∀ i : Fin (2 * n), i.1 < k - a ∨ 2 * n - k + a ≤ i.1 → v i = 0} := rfl

/-- Complementary dual-radical subspace $R_{k,a}^\vee = \mathrm{span}\{f_{k-a},\dots,f_{a+1}\}$. -/
def grassmannComplR (F : Type*) [Field F] (n k a : ℕ) :
    Submodule F (Fin (2 * n) → F) where
  carrier := {v | ∀ i : Fin (2 * n), i.1 < 2 * n - k + a ∨ 2 * n - a ≤ i.1 → v i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx i hi := by simp [hx i hi]

/-- Underlying carrier set of `PadicGL.grassmannComplR`. -/
lemma grassmannComplR_def (F : Type*) [Field F] (n k a : ℕ) :
    (grassmannComplR F n k a : Set (Fin (2 * n) → F)) =
      {v | ∀ i : Fin (2 * n), i.1 < 2 * n - k + a ∨ 2 * n - a ≤ i.1 → v i = 0} := rfl

@[simp, grind =] lemma mem_grassmannComplY_iff {F : Type*} [Field F] (n k a : ℕ)
    (v : Fin (2 * n) → F) :
    v ∈ grassmannComplY F n k a ↔
      ∀ i : Fin (2 * n), i.1 < k - a ∨ 2 * n - k + a ≤ i.1 → v i = 0 := Iff.rfl

@[simp, grind =] lemma mem_grassmannComplR_iff {F : Type*} [Field F] (n k a : ℕ)
    (v : Fin (2 * n) → F) :
    v ∈ grassmannComplR F n k a ↔
      ∀ i : Fin (2 * n), i.1 < 2 * n - k + a ∨ 2 * n - a ≤ i.1 → v i = 0 := Iff.rfl

/-- **Quotient action of $S_{k,a}$ on $Y_{k,a} \oplus R_{k,a}^\vee \simeq F^{2n}/V_{k,a}$**:
for $s \in S_{k,a}$ with blocks $(h, K, g^\#)$ and any $y \in Y_{k,a}$, $\eta \in R_{k,a}^\vee$,
$s(y + \eta) - (h y + K \eta + g^\# \eta) \in V_{k,a}$. -/
theorem grassmannStabilizer_quotient_action {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) {s : GL (Fin (2 * n)) F}
    {sA : antiDiagSymplectic F a} {g : GL (Fin (k - 2 * a)) F}
    {h : antiDiagSymplectic F (n - k + a)}
    {U : Matrix (Fin (k - 2 * a)) (Fin (2 * a)) F}
    {X : Matrix (Fin (k - 2 * a)) (Fin (2 * (n - k + a))) F}
    {Z : Matrix (Fin (k - 2 * a)) (Fin (k - 2 * a)) F}
    {V : Matrix (Fin (2 * a)) (Fin (k - 2 * a)) F}
    {K : Matrix (Fin (2 * (n - k + a))) (Fin (k - 2 * a)) F}
    (hs : s.val = grassmannStabBlockMat hk ha sA.1.val g.val (antiDiagInvTranspose g).val h.1.val
      U X Z V K)
    (y : Fin (2 * (n - k + a)) → F) (η : Fin (k - 2 * a) → F) :
    let liftY : (Fin (2 * (n - k + a)) → F) → (Fin (2 * n) → F) := fun u i ↦
      if hi : k - a ≤ i.1 ∧ i.1 < 2 * n - k + a then u ⟨i.1 - (k - a), by omega⟩ else 0
    let liftR : (Fin (k - 2 * a) → F) → (Fin (2 * n) → F) := fun u i ↦
      if hi : 2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a then u ⟨i.1 - (2 * n - k + a), by omega⟩
      else 0
    liftY y ∈ grassmannComplY F n k a ∧ liftR η ∈ grassmannComplR F n k a ∧
    s.val.mulVec (liftY y + liftR η) -
        (liftY (h.1.val.mulVec y + K.mulVec η) + liftR ((antiDiagInvTranspose g).val.mulVec η)) ∈
      grassmannModelSubspace F n k a := by
  intro liftY liftR
  refine ⟨fun i hi ↦ by dsimp only [liftY]; split_ifs with h0 <;> first | rfl | omega,
    fun i hi ↦ by dsimp only [liftR]; split_ifs with h0 <;> first | rfl | omega, ?_⟩
  rw [mem_grassmannModelSubspace_iff hk ha]
  intro i hi1 hi2
  let e := grassmannBlockEquiv hk ha
  have hv : ∀ w : Fin (2 * n) → F, (s.val.mulVec w) i =
      ∑ x, (s.val.submatrix e e) (e.symm i) x * w (e x) := fun w ↦ by
    rw [Matrix.mulVec, dotProduct]
    refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
    rw [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  have hsub := grassmannStabBlockMat_submatrix hk ha sA.1.val g.val
    (antiDiagInvTranspose g).val h.1.val U X Z V K
  rw [Pi.sub_apply, hv, hs, hsub, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  by_cases hi3 : i.1 < 2 * n - k + a
  · have hsymm : e.symm i = .inr (.inl ⟨i.1 - (k - a), by omega⟩) :=
      e.injective (by simp [e, Fin.ext_iff]; omega)
    rw [hsymm]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Pi.add_apply, liftY, liftR, hi1, hi3, and_self, ↓reduceDIte,
      show ¬ (2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a) by omega, add_zero]
    have hsum1 : ∑ x : Fin (2 * (n - k + a)),
        h.1.val ⟨i.1 - (k - a), by omega⟩ x *
          ((if h0 : k - a ≤ (e (.inr (.inl x))).1 ∧ (e (.inr (.inl x))).1 < 2 * n - k + a then
              y ⟨(e (.inr (.inl x))).1 - (k - a), by omega⟩ else 0) +
            if h0 : 2 * n - k + a ≤ (e (.inr (.inl x))).1 ∧ (e (.inr (.inl x))).1 < 2 * n - a then
              η ⟨(e (.inr (.inl x))).1 - (2 * n - k + a), by omega⟩ else 0) =
        (h.1.val.mulVec y) ⟨i.1 - (k - a), by omega⟩ := by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [e, show k - a ≤ k - a + x.1 ∧ k - a + x.1 < 2 * n - k + a by omega,
        show ¬ (2 * n - k + a ≤ k - a + x.1 ∧ k - a + x.1 < 2 * n - a) by omega]
    have hsum2 : ∑ x : Fin (k - 2 * a),
        K ⟨i.1 - (k - a), by omega⟩ x *
          ((if h0 : k - a ≤ (e (.inr (.inr x))).1 ∧ (e (.inr (.inr x))).1 < 2 * n - k + a then
              y ⟨(e (.inr (.inr x))).1 - (k - a), by omega⟩ else 0) +
            if h0 : 2 * n - k + a ≤ (e (.inr (.inr x))).1 ∧ (e (.inr (.inr x))).1 < 2 * n - a then
              η ⟨(e (.inr (.inr x))).1 - (2 * n - k + a), by omega⟩ else 0) =
        (K.mulVec η) ⟨i.1 - (k - a), by omega⟩ := by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [e, show 2 * n - k + a ≤ 2 * n - k + a + x.1 ∧ 2 * n - k + a + x.1 < 2 * n - a by omega]
    rw [hsum1, hsum2, sub_self]
  · have hsymm : e.symm i = .inr (.inr ⟨i.1 - (2 * n - k + a), by omega⟩) :=
      e.injective (by simp [e, Fin.ext_iff]; omega)
    rw [hsymm]
    have hcond : 2 * n - k + a ≤ i.1 ∧ i.1 < 2 * n - a := by omega
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add, Pi.add_apply, liftY, liftR,
      show ¬ (k - a ≤ i.1 ∧ i.1 < 2 * n - k + a) by omega, hcond, and_self, ↓reduceDIte]
    have hsum2 : ∑ x : Fin (k - 2 * a),
        (antiDiagInvTranspose g).val ⟨i.1 - (2 * n - k + a), by omega⟩ x *
          ((if h0 : k - a ≤ (e (.inr (.inr x))).1 ∧ (e (.inr (.inr x))).1 < 2 * n - k + a then
              y ⟨(e (.inr (.inr x))).1 - (k - a), by omega⟩ else 0) +
            if h0 : 2 * n - k + a ≤ (e (.inr (.inr x))).1 ∧ (e (.inr (.inr x))).1 < 2 * n - a then
              η ⟨(e (.inr (.inr x))).1 - (2 * n - k + a), by omega⟩ else 0) =
        ((antiDiagInvTranspose g).val.mulVec η) ⟨i.1 - (2 * n - k + a), by omega⟩ := by
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [e, show 2 * n - k + a ≤ 2 * n - k + a + x.1 ∧ 2 * n - k + a + x.1 < 2 * n - a by omega]
    rw [hsum2, sub_self]

/-- `[Nontrivial]` separation witness over `ℚ`: for $(n, k, a) = (2, 1, 0)$ on `Fin 4 → ℚ`,
`e_1` lies in $Y_{2,1,0} \setminus R_{2,1,0}^\vee$ and `e_3` lies in
$R_{2,1,0}^\vee \setminus Y_{2,1,0}$. -/
theorem exists_grassmannCompl_nontrivial :
    (Pi.single (1 : Fin 4) (1 : ℚ) ∈ grassmannComplY ℚ 2 1 0 ∧
      Pi.single (1 : Fin 4) (1 : ℚ) ∉ grassmannComplR ℚ 2 1 0) ∧
    (Pi.single (3 : Fin 4) (1 : ℚ) ∈ grassmannComplR ℚ 2 1 0 ∧
      Pi.single (3 : Fin 4) (1 : ℚ) ∉ grassmannComplY ℚ 2 1 0) := by
  refine ⟨⟨fun i hi ↦ ?_, fun h ↦ ?_⟩, ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩⟩
  · fin_cases i <;> simp at hi ⊢
  · simpa using h 1 (Or.inl (by decide))
  · fin_cases i <;> simp at hi ⊢
  · simpa using h 3 (Or.inr (by decide))

end GrassmannStabilizerStructure

end PadicGL
