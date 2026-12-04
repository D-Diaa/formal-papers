module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.GaussWhittakerSum

/-!
# Closed-Form Unramified Local Euler Densities and Cayley Norm Tori

Formalizes the Shimura--Kudla--Rallis unramified local Euler factor, proves the exact finite-field
bilinear factorization count $B_p(I_n, T_0) = p^{m(n - m)} \prod_{j = 0}^{m - 1} (p^n - p^j)$ for
all primes $p$, all $m \le n$, and all $T_0 \in \mathrm{GL}_m(\mathbb{F}_p)$ via block-column right
inversion, deduces the closed-form split local representation density across all $k \ge 1$, proves
the exact $p + 1$ norm-one count and Euler density $(1 + p^{-1})$ at all odd inert primes via
rational Cayley parametrization, and establishes sharpness of the Siegel--Weil rank bound $m \le n$,
following Shimura (1997, Theorem 19.8) and Kudla and Rallis (1988, Section 3).

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HenselHermitianDensity.shimuraLocalEulerFactor`
- `UnitaryShimura.HenselHermitianDensity.splitEulerFactor`
- `UnitaryShimura.HenselHermitianDensity.splitBilinearFactorCount_gl_right`
- `UnitaryShimura.HenselHermitianDensity.splitBilinearFactorCount_id_eq`
- `UnitaryShimura.HenselHermitianDensity.splitLocalDensity_eq_eulerFactor`
- `UnitaryShimura.HenselHermitianDensity.inert_rankOne_unit_count`
- `UnitaryShimura.HenselHermitianDensity.inert_rankOne_density_eq_eulerFactor`
- `UnitaryShimura.HenselHermitianDensity.splitBilinearFactorCount_overdetermined_eq_zero`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Theorem 19.8 (`\label{sec:hhd-split-euler-density}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 3.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HenselHermitianDensity

open Matrix

/-! ### 1. Shimura--Kudla--Rallis Unramified Local Euler Factors -/

/-- Unramified Shimura--Kudla--Rallis local Euler factor
`ℰ_p(ε, n, m) = ∏_{j = 0}^{m - 1} (1 - ε^{n - j} p^{-(n - j)}) ∈ ℚ`. -/
def shimuraLocalEulerFactor (ε : ℚ) (p n m : ℕ) : ℚ :=
  ∏ j ∈ Finset.range m, (1 - ε ^ (n - j) * ((p : ℚ) ^ (n - j))⁻¹)

theorem shimuraLocalEulerFactor_def (ε : ℚ) (p n m : ℕ) :
    shimuraLocalEulerFactor ε p n m =
      ∏ j ∈ Finset.range m, (1 - ε ^ (n - j) * ((p : ℚ) ^ (n - j))⁻¹) :=
  rfl

/-- Split specialization `ℰ_p^{sp}(n, m) = ℰ_p(1, n, m) = ∏_{j = 0}^{m - 1} (1 - p^{-(n - j)})`. -/
def splitEulerFactor (p n m : ℕ) : ℚ :=
  shimuraLocalEulerFactor 1 p n m

theorem splitEulerFactor_def (p n m : ℕ) :
    splitEulerFactor p n m = shimuraLocalEulerFactor 1 p n m :=
  rfl

theorem splitEulerFactor_eq_prod (p n m : ℕ) :
    splitEulerFactor p n m =
      ∏ j ∈ Finset.range m, (1 - ((p : ℚ) ^ (n - j))⁻¹) := by
  rw [splitEulerFactor_def, shimuraLocalEulerFactor_def]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [one_pow, one_mul]

/-- Rank-zero Euler factor equals `1` (producer #1 for `shimuraLocalEulerFactor`). -/
@[scoped simp]
theorem shimuraLocalEulerFactor_zero_rank (ε : ℚ) (p n : ℕ) :
    shimuraLocalEulerFactor ε p n 0 = 1 := by
  simp [shimuraLocalEulerFactor]

/-- Rank-one Euler factor formula (producer #2 for `shimuraLocalEulerFactor`). -/
theorem shimuraLocalEulerFactor_rank_one (ε : ℚ) (p n : ℕ) :
    shimuraLocalEulerFactor ε p n 1 = 1 - ε ^ n * ((p : ℚ) ^ n)⁻¹ := by
  simp [shimuraLocalEulerFactor]

/-- Step recursion for `shimuraLocalEulerFactor` in target rank `m`. -/
theorem shimuraLocalEulerFactor_succ (ε : ℚ) (p n m : ℕ) :
    shimuraLocalEulerFactor ε p n (m + 1) =
      shimuraLocalEulerFactor ε p n m *
        (1 - ε ^ (n - m) * ((p : ℚ) ^ (n - m))⁻¹) := by
  rw [shimuraLocalEulerFactor_def, shimuraLocalEulerFactor_def, Finset.prod_range_succ]

/-- Rank-zero split Euler factor equals `1` (producer #1 for `splitEulerFactor`). -/
@[scoped simp]
theorem splitEulerFactor_zero_rank (p n : ℕ) :
    splitEulerFactor p n 0 = 1 := by
  simp [splitEulerFactor]

/-- Rank-one split Euler factor formula (producer #2 for `splitEulerFactor`). -/
theorem splitEulerFactor_rank_one (p n : ℕ) :
    splitEulerFactor p n 1 = 1 - ((p : ℚ) ^ n)⁻¹ := by
  rw [splitEulerFactor_eq_prod]
  simp

/-- Strict positivity of `splitEulerFactor p n m` for `p ≥ 2` and `m ≤ n`. -/
theorem splitEulerFactor_pos {p n m : ℕ} (hp : 2 ≤ p) (hmn : m ≤ n) :
    0 < splitEulerFactor p n m := by
  rw [splitEulerFactor_eq_prod]
  refine Finset.prod_pos (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hnj : 1 ≤ n - j := by omega
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpow_ge2 : (2 : ℚ) ≤ (p : ℚ) ^ (n - j) := by
    calc
      (2 : ℚ) ≤ (p : ℚ) ^ 1 := by
        rw [pow_one]
        exact hp_q
      _ ≤ (p : ℚ) ^ (n - j) := pow_le_pow_right₀ (by linarith) hnj
  have hinv_lt1 : ((p : ℚ) ^ (n - j))⁻¹ < 1 := by
    have hpos : (0 : ℚ) < (p : ℚ) ^ (n - j) := by linarith
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  linarith

/-- Strict positivity of `shimuraLocalEulerFactor ε p n m` for `ε ∈ {1, -1}`, `p ≥ 2`,
and `m ≤ n`. -/
theorem shimuraLocalEulerFactor_sign_pos {ε : ℚ} (hε : ε = 1 ∨ ε = -1)
    {p n m : ℕ} (hp : 2 ≤ p) (hmn : m ≤ n) :
    0 < shimuraLocalEulerFactor ε p n m := by
  rw [shimuraLocalEulerFactor_def]
  refine Finset.prod_pos (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hnj : 1 ≤ n - j := by omega
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpow_ge2 : (2 : ℚ) ≤ (p : ℚ) ^ (n - j) := by
    calc
      (2 : ℚ) ≤ (p : ℚ) ^ 1 := by
        rw [pow_one]
        exact hp_q
      _ ≤ (p : ℚ) ^ (n - j) := pow_le_pow_right₀ (by linarith) hnj
  have hinv_pos : 0 < ((p : ℚ) ^ (n - j))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt1 : ((p : ℚ) ^ (n - j))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  have hbound : ε ^ (n - j) ≤ 1 := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · rcases Nat.even_or_odd' (n - j) with ⟨r, hr | hr⟩
      · rw [hr, pow_mul, neg_one_sq, one_pow]
      · rw [hr, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        norm_num
  have hprod_lt1 : ε ^ (n - j) * ((p : ℚ) ^ (n - j))⁻¹ < 1 := by
    have hle : ε ^ (n - j) * ((p : ℚ) ^ (n - j))⁻¹ ≤ 1 * ((p : ℚ) ^ (n - j))⁻¹ :=
      mul_le_mul_of_nonneg_right hbound (le_of_lt hinv_pos)
    linarith
  linarith

/-! ### 2. Exact Split Factorization Counts and Closed-Form Euler Density -/

/-- Right-`GL_m` invariance: `B_N(S₀, T₀) = B_N(S₀, I_m)` whenever `T₀` is invertible. -/
theorem splitBilinearFactorCount_gl_right {N n m : ℕ} [NeZero N]
    (S₀ : Matrix (Fin n) (Fin n) (ZMod N))
    (T₀ : Matrix (Fin m) (Fin m) (ZMod N))
    (hT : IsUnit T₀) :
    splitBilinearFactorCount S₀ T₀ =
      splitBilinearFactorCount S₀ (1 : Matrix (Fin m) (Fin m) (ZMod N)) := by
  let u := hT.unit
  have hu_val : u.val = T₀ := IsUnit.unit_spec hT
  rw [splitBilinearFactorCount_def, splitBilinearFactorCount_def]
  refine Finset.card_bij (fun P _ => (P.1 * (u⁻¹).val, P.2)) ?_ ?_ ?_
  · intro P hP
    rw [mem_splitBilinearFactorFinset_iff] at hP ⊢
    dsimp only
    rw [← Matrix.mul_assoc, hP, ← hu_val]
    exact Units.mul_inv u
  · intro P₁ _ P₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    have h1_eq : P₁.1 = P₂.1 := by
      have hm : (P₁.1 * (u⁻¹).val) * u.val = (P₂.1 * (u⁻¹).val) * u.val :=
        congrArg (fun M => M * u.val) h1
      rwa [Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul,
        Matrix.mul_one, Matrix.mul_one] at hm
    exact Prod.ext h1_eq h2
  · intro Q hQ
    rw [mem_splitBilinearFactorFinset_iff] at hQ
    refine ⟨(Q.1 * u.val, Q.2), ?_, ?_⟩
    · rw [mem_splitBilinearFactorFinset_iff]
      dsimp only
      rw [← Matrix.mul_assoc, hQ, Matrix.one_mul, hu_val]
    · dsimp only
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Prod.eta]

/-- Column-appending helper `[Y | v]` from `n × m` and `n × 1` into `n × (m + 1)`. -/
private def joinLastCol {R : Type*} {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) R) (v : Matrix (Fin n) (Fin 1) R) :
    Matrix (Fin n) (Fin (m + 1)) R :=
  Matrix.of (fun i j => if h : j.val < m then Y i ⟨j.val, h⟩ else v i 0)

private lemma joinLastCol_castSucc {R : Type*} {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) R) (v : Matrix (Fin n) (Fin 1) R)
    (i : Fin n) (j : Fin m) :
    joinLastCol Y v i j.castSucc = Y i j := by
  simp only [joinLastCol, Matrix.of_apply, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]

private lemma joinLastCol_last {R : Type*} {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) R) (v : Matrix (Fin n) (Fin 1) R) (i : Fin n) :
    joinLastCol Y v i (Fin.last m) = v i 0 := by
  simp only [joinLastCol, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- Single-column right-inverse fiber cardinality over a finite commutative ring `A`:
if `L * Rinv = 1` with `L : M_{m, n}(A)` and `m ≤ n`, then
`#{v ∈ M_{n, 1}(A) | L * v = w} = |A|^{n - m}`. -/
private lemma card_leftMul_col_of_rightInv {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]
    (hcard_pos : 0 < Fintype.card A) {n m : ℕ} (hmn : m ≤ n)
    {L : Matrix (Fin m) (Fin n) A} {Rinv : Matrix (Fin n) (Fin m) A}
    (hLR : L * Rinv = 1) (w : Matrix (Fin m) (Fin 1) A) :
    (Finset.univ.filter (fun v : Matrix (Fin n) (Fin 1) A => L * v = w)).card =
      Fintype.card A ^ (n - m) := by
  let kerSet : Finset (Matrix (Fin n) (Fin 1) A) :=
    Finset.univ.filter (fun u => L * u = 0)
  have hsplit : kerSet.card * Fintype.card (Matrix (Fin m) (Fin 1) A) =
      Fintype.card (Matrix (Fin n) (Fin 1) A) := by
    rw [← Finset.card_univ, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun uz _ => uz.1 + Rinv * uz.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro uz₁ h₁ uz₂ h₂ heq
      rw [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      have hL₁ : L * (uz₁.1 + Rinv * uz₁.2) = uz₁.2 := by
        rw [Matrix.mul_add, h₁.1.2, zero_add, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
      have hL₂ : L * (uz₂.1 + Rinv * uz₂.2) = uz₂.2 := by
        rw [Matrix.mul_add, h₂.1.2, zero_add, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
      have h2eq : uz₁.2 = uz₂.2 := by rw [← hL₁, heq, hL₂]
      have h1eq : uz₁.1 = uz₂.1 := by
        rw [h2eq] at heq
        exact add_right_cancel heq
      exact Prod.ext h1eq h2eq
    · intro v _
      refine ⟨(v - Rinv * (L * v), L * v), ?_, sub_add_cancel _ _⟩
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hLR, Matrix.one_mul, sub_self]
  have hcard_col : ∀ d : ℕ, Fintype.card (Matrix (Fin d) (Fin 1) A) = Fintype.card A ^ d := by
    intro d
    change Fintype.card (Fin d → Fin 1 → A) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin 1, Fintype.card_fin d, pow_one]
  rw [hcard_col m, hcard_col n] at hsplit
  have hn_split : n = (n - m) + m := by omega
  have hrhs : Fintype.card A ^ n = Fintype.card A ^ (n - m) * Fintype.card A ^ m := by
    conv_lhs => rw [hn_split]
    exact pow_add _ (n - m) m
  rw [hrhs] at hsplit
  have hker_card : kerSet.card = Fintype.card A ^ (n - m) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hcard_pos m) hsplit
  rw [← hker_card]
  refine Finset.card_bij (fun v _ => v - Rinv * w) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mul_sub, hv.2, ← Matrix.mul_assoc, hLR, Matrix.one_mul, sub_self]
  · intro v₁ _ v₂ _ h
    exact sub_left_injective h
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨u + Rinv * w, ?_, add_sub_cancel_right _ _⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mul_add, hu.2, zero_add, ← Matrix.mul_assoc, hLR, Matrix.one_mul]

private def takeInitCols {R : Type*} {n m : ℕ}
    (X : Matrix (Fin n) (Fin (m + 1)) R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of (fun i j => X i j.castSucc)

private def takeLastCol {R : Type*} {n m : ℕ}
    (X : Matrix (Fin n) (Fin (m + 1)) R) : Matrix (Fin n) (Fin 1) R :=
  Matrix.of (fun i _ => X i (Fin.last m))

private lemma joinLastCol_take {R : Type*} {n m : ℕ}
    (X : Matrix (Fin n) (Fin (m + 1)) R) :
    joinLastCol (takeInitCols X) (takeLastCol X) = X := by
  ext i k
  by_cases hk : k.val < m
  · have hk_eq : k = (⟨k.val, hk⟩ : Fin m).castSucc := by
      ext
      rfl
    rw [hk_eq, joinLastCol_castSucc]
    rfl
  · have hk_eq : k = Fin.last m := by
      ext
      have hlt := k.isLt
      simp only [Fin.val_last]
      omega
    rw [hk_eq, joinLastCol_last]
    rfl

private lemma takeInitCols_joinLastCol {R : Type*} {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) R) (v : Matrix (Fin n) (Fin 1) R) :
    takeInitCols (joinLastCol Y v) = Y := by
  ext i j
  exact joinLastCol_castSucc Y v i j

private lemma takeLastCol_joinLastCol {R : Type*} {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) R) (v : Matrix (Fin n) (Fin 1) R) :
    takeLastCol (joinLastCol Y v) = v := by
  ext i c
  fin_cases c
  exact joinLastCol_last Y v i

/-- **Exact Finite-Field Split Factorization Count**:
Over `𝔽_p = ZMod p` with `m ≤ n`,
`B_p(I_n, I_m) = p^{m(n - m)} ∏_{j = 0}^{m - 1} (p^n - p^j)`. -/
theorem splitBilinearFactorCount_id_eq {p n m : ℕ} [Fact p.Prime] (hmn : m ≤ n) :
    splitBilinearFactorCount
        (1 : Matrix (Fin n) (Fin n) (ZMod p))
        (1 : Matrix (Fin m) (Fin m) (ZMod p)) =
      p ^ (m * (n - m)) * ∏ j ∈ Finset.range m, (p ^ n - p ^ j) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hcard_Zp : Fintype.card (ZMod p) = p := ZMod.card p
  have hcard_Zp_pos : 0 < Fintype.card (ZMod p) := by
    rw [hcard_Zp]
    exact hp_pos
  induction m with
  | zero =>
    rw [splitBilinearFactorCount_def]
    have hsing : splitBilinearFactorFinset
        (1 : Matrix (Fin n) (Fin n) (ZMod p))
        (1 : Matrix (Fin 0) (Fin 0) (ZMod p)) = {(0, 0)} := by
      ext P
      rw [mem_splitBilinearFactorFinset_iff, Finset.mem_singleton]
      exact ⟨fun _ => Prod.ext (Matrix.ext fun _ j => Fin.elim0 j)
        (Matrix.ext fun _ j => Fin.elim0 j),
        fun _ => Matrix.ext fun a _ => Fin.elim0 a⟩
    rw [hsing, Finset.card_singleton]
    simp
  | succ m ih =>
    have hm_le : m ≤ n := by omega
    have ih_m := ih hm_le
    let eLast : Matrix (Fin (m + 1)) (Fin 1) (ZMod p) :=
      Matrix.of (fun a _ => if a.val < m then 0 else 1)
    have heLast_cast : ∀ j : Fin m, eLast j.castSucc 0 = 0 := by
      intro j
      simp [eLast, j.isLt]
    have heLast_last : eLast (Fin.last m) 0 = 1 := by
      simp [eLast]
    -- Equivalence of `(joinLastCol Y₁ v₁, joinLastCol Y₂ v₂) ∈ splitBilinearFactorFinset 1 1`
    -- with the block conditions on `(Y₁, Y₂)` and `(v₁, v₂)`.
    have hblock_iff : ∀ (Y₁ Y₂ : Matrix (Fin n) (Fin m) (ZMod p))
        (v₁ v₂ : Matrix (Fin n) (Fin 1) (ZMod p)),
        (joinLastCol Y₁ v₁, joinLastCol Y₂ v₂) ∈ splitBilinearFactorFinset
            (1 : Matrix (Fin n) (Fin n) (ZMod p))
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p)) ↔
          (Y₁, Y₂) ∈ splitBilinearFactorFinset
              (1 : Matrix (Fin n) (Fin n) (ZMod p))
              (1 : Matrix (Fin m) (Fin m) (ZMod p)) ∧
            Y₂.transpose * v₁ = 0 ∧
            (joinLastCol Y₁ v₁).transpose * v₂ = eLast := by
      intro Y₁ Y₂ v₁ v₂
      rw [mem_splitBilinearFactorFinset_iff, mem_splitBilinearFactorFinset_iff]
      simp only [Matrix.mul_one]
      constructor
      · intro hfull
        refine ⟨?_, ?_, ?_⟩
        · ext j₁ j₂
          have hent := congrFun (congrFun hfull j₁.castSucc) j₂.castSucc
          simp only [Matrix.mul_apply, Matrix.transpose_apply,
            joinLastCol_castSucc] at hent
          have hone : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p))
              j₁.castSucc j₂.castSucc =
              (1 : Matrix (Fin m) (Fin m) (ZMod p)) j₁ j₂ := by
            by_cases h : j₁ = j₂
            · subst h
              simp
            · have hc : j₁.castSucc ≠ j₂.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
              simp [h, hc]
          rw [hone] at hent
          simpa [Matrix.mul_apply] using hent
        · ext j c
          fin_cases c
          have hent := congrFun (congrFun hfull j.castSucc) (Fin.last m)
          have hne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_castSucc,
            joinLastCol_last, Matrix.one_apply_ne hne] at hent
          simpa [Matrix.mul_apply] using hent
        · ext a c
          fin_cases c
          dsimp only
          rw [Fin.zero_eta]
          by_cases ha : a.val < m
          · have ha_eq : a = (⟨a.val, ha⟩ : Fin m).castSucc := by
              ext
              rfl
            rw [ha_eq, heLast_cast]
            have hent := congrFun (congrFun hfull (Fin.last m)) (⟨a.val, ha⟩ : Fin m).castSucc
            have hne : (Fin.last m : Fin (m + 1)) ≠ (⟨a.val, ha⟩ : Fin m).castSucc :=
              (Fin.castSucc_ne_last _).symm
            simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_last,
              joinLastCol_castSucc, Matrix.one_apply_ne hne] at hent
            simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_castSucc]
            calc
              (∑ r : Fin n, Y₁ r ⟨a.val, ha⟩ * v₂ r 0)
                  = ∑ r : Fin n, v₂ r 0 * Y₁ r ⟨a.val, ha⟩ :=
                    Finset.sum_congr rfl (fun r _ => mul_comm _ _)
              _ = 0 := hent
          · have ha_eq : a = Fin.last m := by
              ext
              have hlt := a.isLt
              simp only [Fin.val_last]
              omega
            rw [ha_eq, heLast_last]
            have hent := congrFun (congrFun hfull (Fin.last m)) (Fin.last m)
            simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_last,
              Matrix.one_apply_eq] at hent
            simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_last]
            calc
              (∑ r : Fin n, v₁ r 0 * v₂ r 0)
                  = ∑ r : Fin n, v₂ r 0 * v₁ r 0 :=
                    Finset.sum_congr rfl (fun r _ => mul_comm _ _)
              _ = 1 := hent
      · rintro ⟨hY, hv₁, hv₂⟩
        ext a b
        by_cases ha : a.val < m
        · have ha_eq : a = (⟨a.val, ha⟩ : Fin m).castSucc := by
            ext
            rfl
          rw [ha_eq]
          by_cases hb : b.val < m
          · have hb_eq : b = (⟨b.val, hb⟩ : Fin m).castSucc := by
              ext
              rfl
            rw [hb_eq]
            have hent := congrFun (congrFun hY ⟨a.val, ha⟩) ⟨b.val, hb⟩
            have hone : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p))
                (⟨a.val, ha⟩ : Fin m).castSucc (⟨b.val, hb⟩ : Fin m).castSucc =
                (1 : Matrix (Fin m) (Fin m) (ZMod p)) ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
              by_cases h : (⟨a.val, ha⟩ : Fin m) = ⟨b.val, hb⟩
              · rw [h]
                simp
              · have hc : (⟨a.val, ha⟩ : Fin m).castSucc ≠ (⟨b.val, hb⟩ : Fin m).castSucc :=
                  fun heq => h (Fin.castSucc_inj.mp heq)
                rw [Matrix.one_apply_ne hc, Matrix.one_apply_ne h]
            rw [hone]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_castSucc] at hent ⊢
            exact hent
          · have hb_eq : b = Fin.last m := by
              ext
              have hlt := b.isLt
              simp only [Fin.val_last]
              omega
            rw [hb_eq]
            have hne : (⟨a.val, ha⟩ : Fin m).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
            rw [Matrix.one_apply_ne hne]
            have hent := congrFun (congrFun hv₁ ⟨a.val, ha⟩) 0
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hent
            simp only [Matrix.mul_apply, Matrix.transpose_apply,
              joinLastCol_castSucc, joinLastCol_last]
            exact hent
        · have ha_eq : a = Fin.last m := by
            ext
            have hlt := a.isLt
            simp only [Fin.val_last]
            omega
          rw [ha_eq]
          by_cases hb : b.val < m
          · have hb_eq : b = (⟨b.val, hb⟩ : Fin m).castSucc := by
              ext
              rfl
            rw [hb_eq]
            have hne : (Fin.last m : Fin (m + 1)) ≠ (⟨b.val, hb⟩ : Fin m).castSucc :=
              (Fin.castSucc_ne_last _).symm
            rw [Matrix.one_apply_ne hne]
            have hent := congrFun (congrFun hv₂ (⟨b.val, hb⟩ : Fin m).castSucc) 0
            rw [heLast_cast] at hent
            simp only [Matrix.mul_apply, Matrix.transpose_apply,
              joinLastCol_castSucc] at hent
            simp only [Matrix.mul_apply, Matrix.transpose_apply,
              joinLastCol_last, joinLastCol_castSucc]
            calc
              (∑ r : Fin n, v₂ r 0 * Y₁ r ⟨b.val, hb⟩)
                  = ∑ r : Fin n, Y₁ r ⟨b.val, hb⟩ * v₂ r 0 :=
                    Finset.sum_congr rfl (fun r _ => mul_comm _ _)
              _ = 0 := hent
          · have hb_eq : b = Fin.last m := by
              ext
              have hlt := b.isLt
              simp only [Fin.val_last]
              omega
            rw [hb_eq, Matrix.one_apply_eq]
            have hent := congrFun (congrFun hv₂ (Fin.last m)) 0
            rw [heLast_last] at hent
            simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_last] at hent ⊢
            calc
              (∑ r : Fin n, v₂ r 0 * v₁ r 0)
                  = ∑ r : Fin n, v₁ r 0 * v₂ r 0 :=
                    Finset.sum_congr rfl (fun r _ => mul_comm _ _)
              _ = 1 := hent
    -- Fiber cardinality over each `(Y₁, Y₂) ∈ splitBilinearFactorFinset 1 1`.
    let baseSet := splitBilinearFactorFinset
      (1 : Matrix (Fin n) (Fin n) (ZMod p))
      (1 : Matrix (Fin m) (Fin m) (ZMod p))
    let extFiber (P : Matrix (Fin n) (Fin m) (ZMod p) × Matrix (Fin n) (Fin m) (ZMod p)) :=
      Finset.univ.filter
        (fun V : Matrix (Fin n) (Fin 1) (ZMod p) × Matrix (Fin n) (Fin 1) (ZMod p) =>
          P.2.transpose * V.1 = 0 ∧ (joinLastCol P.1 V.1).transpose * V.2 = eLast)
    have hfiber_eq : ∀ P ∈ baseSet,
        (extFiber P).card = (p ^ (n - m) - 1) * p ^ (n - (m + 1)) := by
      intro P hP
      rw [mem_splitBilinearFactorFinset_iff, Matrix.mul_one] at hP
      have hY12 : P.1.transpose * P.2 = 1 := by
        rw [← Matrix.transpose_transpose P.2, ← Matrix.transpose_mul, hP, Matrix.transpose_one]
      let kerSet := Finset.univ.filter
        (fun v₁ : Matrix (Fin n) (Fin 1) (ZMod p) => P.2.transpose * v₁ = 0)
      have hker_card : kerSet.card = p ^ (n - m) := by
        have hc := card_leftMul_col_of_rightInv hcard_Zp_pos hm_le hP 0
        rwa [hcard_Zp] at hc
      have h0_mem : (0 : Matrix (Fin n) (Fin 1) (ZMod p)) ∈ kerSet := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Matrix.mul_zero _⟩
      have hker_erase_card : (kerSet.erase 0).card = p ^ (n - m) - 1 := by
        rw [Finset.card_erase_of_mem h0_mem, hker_card]
      -- Partition `extFiber P` by `V.1 ∈ kerSet`.
      have hpart : (extFiber P).card =
          ∑ v₁ ∈ kerSet, (Finset.univ.filter
            (fun v₂ : Matrix (Fin n) (Fin 1) (ZMod p) =>
              (joinLastCol P.1 v₁).transpose * v₂ = eLast)).card := by
        dsimp only [extFiber]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Fintype.sum_prod_type]
        simp_rw [ite_and]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun v₁ _ => ?_)
        by_cases hv : P.2.transpose * v₁ = 0
        · simp [hv]
        · simp [hv]
      rw [hpart, ← Finset.sum_erase_add _ _ h0_mem]
      have hv0_empty : (Finset.univ.filter
          (fun v₂ : Matrix (Fin n) (Fin 1) (ZMod p) =>
            (joinLastCol P.1 0).transpose * v₂ = eLast)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v₂ hv₂
        rw [Finset.mem_filter] at hv₂
        have hent := congrFun (congrFun hv₂.2 (Fin.last m)) 0
        rw [heLast_last] at hent
        simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_last,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hent
        exact zero_ne_one hent
      have hv_ne_card : ∀ v₁ ∈ kerSet.erase 0,
          (Finset.univ.filter
            (fun v₂ : Matrix (Fin n) (Fin 1) (ZMod p) =>
              (joinLastCol P.1 v₁).transpose * v₂ = eLast)).card = p ^ (n - (m + 1)) := by
        intro v₁ hv₁
        rw [Finset.mem_erase, Finset.mem_filter] at hv₁
        rcases hv₁ with ⟨hv₁_ne, _, hv₁_ker⟩
        have hex_i : ∃ i₀ : Fin n, v₁ i₀ 0 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hv₁_ne
          ext i c
          fin_cases c
          exact hall i
        rcases hex_i with ⟨i₀, hi₀⟩
        let u₀ : Matrix (Fin n) (Fin 1) (ZMod p) :=
          Matrix.of (fun r _ => if r = i₀ then (v₁ i₀ 0)⁻¹ else 0)
        have hvu₀ : v₁.transpose * u₀ = 1 := by
          ext a b
          fin_cases a
          fin_cases b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, u₀, Matrix.of_apply,
            Matrix.one_apply_eq]
          rw [Fintype.sum_eq_single i₀]
          · simp [mul_inv_cancel₀ hi₀]
          · intro r hr
            simp [hr]
        have hv1_Y2 : v₁.transpose * P.2 = 0 := by
          rw [← Matrix.transpose_transpose P.2, ← Matrix.transpose_mul, hv₁_ker,
            Matrix.transpose_zero]
        let w₀ : Matrix (Fin n) (Fin 1) (ZMod p) := u₀ - P.2 * (P.1.transpose * u₀)
        have hY1_w0 : P.1.transpose * w₀ = 0 := by
          dsimp only [w₀]
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, hY12, Matrix.one_mul, sub_self]
        have hv1_w0 : v₁.transpose * w₀ = 1 := by
          dsimp only [w₀]
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, hv1_Y2, Matrix.zero_mul, sub_zero, hvu₀]
        have hright_inv : (joinLastCol P.1 v₁).transpose * joinLastCol P.2 w₀ = 1 := by
          ext a b
          by_cases ha : a.val < m
          · have ha_eq : a = (⟨a.val, ha⟩ : Fin m).castSucc := by
              ext
              rfl
            rw [ha_eq]
            by_cases hb : b.val < m
            · have hb_eq : b = (⟨b.val, hb⟩ : Fin m).castSucc := by
                ext
                rfl
              rw [hb_eq]
              have hent := congrFun (congrFun hY12 ⟨a.val, ha⟩) ⟨b.val, hb⟩
              have hone : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p))
                  (⟨a.val, ha⟩ : Fin m).castSucc (⟨b.val, hb⟩ : Fin m).castSucc =
                  (1 : Matrix (Fin m) (Fin m) (ZMod p)) ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
                by_cases h : (⟨a.val, ha⟩ : Fin m) = ⟨b.val, hb⟩
                · rw [h]
                  simp
                · have hc : (⟨a.val, ha⟩ : Fin m).castSucc ≠ (⟨b.val, hb⟩ : Fin m).castSucc :=
                    fun heq => h (Fin.castSucc_inj.mp heq)
                  rw [Matrix.one_apply_ne hc, Matrix.one_apply_ne h]
              rw [hone]
              simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_castSucc] at hent ⊢
              exact hent
            · have hb_eq : b = Fin.last m := by
                ext
                have hlt := b.isLt
                simp only [Fin.val_last]
                omega
              rw [hb_eq]
              have hne : (⟨a.val, ha⟩ : Fin m).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
              rw [Matrix.one_apply_ne hne]
              have hent := congrFun (congrFun hY1_w0 ⟨a.val, ha⟩) 0
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hent
              simp only [Matrix.mul_apply, Matrix.transpose_apply,
                joinLastCol_castSucc, joinLastCol_last]
              exact hent
          · have ha_eq : a = Fin.last m := by
              ext
              have hlt := a.isLt
              simp only [Fin.val_last]
              omega
            rw [ha_eq]
            by_cases hb : b.val < m
            · have hb_eq : b = (⟨b.val, hb⟩ : Fin m).castSucc := by
                ext
                rfl
              rw [hb_eq]
              have hne : (Fin.last m : Fin (m + 1)) ≠ (⟨b.val, hb⟩ : Fin m).castSucc :=
                (Fin.castSucc_ne_last _).symm
              rw [Matrix.one_apply_ne hne]
              have hent := congrFun (congrFun hv1_Y2 0) ⟨b.val, hb⟩
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hent
              simp only [Matrix.mul_apply, Matrix.transpose_apply,
                joinLastCol_last, joinLastCol_castSucc]
              exact hent
            · have hb_eq : b = Fin.last m := by
                ext
                have hlt := b.isLt
                simp only [Fin.val_last]
                omega
              rw [hb_eq, Matrix.one_apply_eq]
              have hent := congrFun (congrFun hv1_w0 0) 0
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hent
              simp only [Matrix.mul_apply, Matrix.transpose_apply, joinLastCol_last]
              exact hent
        have hc := card_leftMul_col_of_rightInv hcard_Zp_pos hmn hright_inv eLast
        rwa [hcard_Zp] at hc
      rw [hv0_empty, add_zero, Finset.sum_congr rfl hv_ne_card, Finset.sum_const,
        hker_erase_card, smul_eq_mul]
    -- Assemble total count via bijection with `baseSet.biUnion (fun P => (extFiber P).image ...)`.
    let totalPairs := baseSet.biUnion
      (fun P => (extFiber P).image (fun V => (P, V)))
    have htotal_bij : (splitBilinearFactorFinset
        (1 : Matrix (Fin n) (Fin n) (ZMod p))
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p))).card = totalPairs.card := by
      refine Finset.card_bij
        (fun X _ => ((takeInitCols X.1, takeInitCols X.2),
          (takeLastCol X.1, takeLastCol X.2))) ?_ ?_ ?_
      · intro X hX
        have hjoin1 : joinLastCol (takeInitCols X.1) (takeLastCol X.1) = X.1 :=
          joinLastCol_take X.1
        have hjoin2 : joinLastCol (takeInitCols X.2) (takeLastCol X.2) = X.2 :=
          joinLastCol_take X.2
        have hblk : (joinLastCol (takeInitCols X.1) (takeLastCol X.1),
            joinLastCol (takeInitCols X.2) (takeLastCol X.2)) ∈
            splitBilinearFactorFinset 1 1 := by
          rwa [hjoin1, hjoin2]
        rw [hblock_iff] at hblk
        rw [Finset.mem_biUnion]
        refine ⟨(takeInitCols X.1, takeInitCols X.2), hblk.1,
          Finset.mem_image.mpr ⟨(takeLastCol X.1, takeLastCol X.2), ?_, rfl⟩⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hblk.2⟩
      · intro X₁ _ X₂ _ h
        rcases Prod.mk.inj h with ⟨hP, hV⟩
        rcases Prod.mk.inj hP with ⟨hP1, hP2⟩
        rcases Prod.mk.inj hV with ⟨hV1, hV2⟩
        have h1 : X₁.1 = X₂.1 := by
          rw [← joinLastCol_take X₁.1, ← joinLastCol_take X₂.1, hP1, hV1]
        have h2 : X₁.2 = X₂.2 := by
          rw [← joinLastCol_take X₁.2, ← joinLastCol_take X₂.2, hP2, hV2]
        exact Prod.ext h1 h2
      · intro PV hPV
        rw [Finset.mem_biUnion] at hPV
        rcases hPV with ⟨P, hP, himg⟩
        rw [Finset.mem_image] at himg
        rcases himg with ⟨V, hV, rfl⟩
        rw [Finset.mem_filter] at hV
        refine ⟨(joinLastCol P.1 V.1, joinLastCol P.2 V.2), ?_, ?_⟩
        · rw [hblock_iff]
          exact ⟨hP, hV.2⟩
        · simp only [takeInitCols_joinLastCol, takeLastCol_joinLastCol, Prod.eta]
    rw [splitBilinearFactorCount_def, htotal_bij, Finset.card_biUnion]
    · have hsum_eq : (∑ P ∈ baseSet, ((extFiber P).image (fun V => (P, V))).card) =
          baseSet.card * ((p ^ (n - m) - 1) * p ^ (n - (m + 1))) := by
        have hcard_img : ∀ P ∈ baseSet,
            ((extFiber P).image (fun V => (P, V))).card =
              (p ^ (n - m) - 1) * p ^ (n - (m + 1)) := by
          intro P hP
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
          exact hfiber_eq P hP
        rw [Finset.sum_congr rfl hcard_img, Finset.sum_const, smul_eq_mul]
      rw [hsum_eq]
      have hbase_eq : baseSet.card = splitBilinearFactorCount
          (1 : Matrix (Fin n) (Fin n) (ZMod p))
          (1 : Matrix (Fin m) (Fin m) (ZMod p)) :=
        (splitBilinearFactorCount_def _ _).symm
      rw [hbase_eq, ih_m]
      -- Exponent arithmetic with `r := n - (m + 1)` so `n - m = r + 1` and `m + (r + 1) = n`.
      set r := n - (m + 1)
      have hnm_eq : n - m = r + 1 := by omega
      have hmr_eq : m + (r + 1) = n := by omega
      have hexp : m * (r + 1) + r = (m + 1) * r + m := by ring
      have hpow_split : p ^ (m * (r + 1)) * p ^ r = p ^ ((m + 1) * r) * p ^ m := by
        rw [← pow_add, hexp, pow_add]
      have hsub_mul : p ^ m * (p ^ (r + 1) - 1) = p ^ n - p ^ m := by
        rw [Nat.mul_sub_left_distrib, ← pow_add, hmr_eq, mul_one]
      rw [hnm_eq, Finset.prod_range_succ]
      calc
        (p ^ (m * (r + 1)) * ∏ j ∈ Finset.range m, (p ^ n - p ^ j)) *
            ((p ^ (r + 1) - 1) * p ^ r)
            = (p ^ (m * (r + 1)) * p ^ r) *
                ((∏ j ∈ Finset.range m, (p ^ n - p ^ j)) * (p ^ (r + 1) - 1)) := by ring
        _ = (p ^ ((m + 1) * r) * p ^ m) *
              ((∏ j ∈ Finset.range m, (p ^ n - p ^ j)) * (p ^ (r + 1) - 1)) := by
              rw [hpow_split]
        _ = p ^ ((m + 1) * r) *
              ((∏ j ∈ Finset.range m, (p ^ n - p ^ j)) * (p ^ m * (p ^ (r + 1) - 1))) := by
              ring
        _ = p ^ ((m + 1) * r) *
              ((∏ j ∈ Finset.range m, (p ^ n - p ^ j)) * (p ^ n - p ^ m)) := by
              rw [hsub_mul]
    · intro P₁ _ P₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm

/-- **Closed-Form Split Local Representation Density**:
For every prime `p`, `m ≤ n`, `k ≥ 1`, and integral `T₀` with `T₀ mod p` invertible,
`splitLocalDensity p n m k 1 T₀ = splitEulerFactor p n m > 0`. -/
theorem splitLocalDensity_eq_eulerFactor {p n m k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hmn : m ≤ n) (T₀ : Matrix (Fin m) (Fin m) ℤ)
    (hT_unit : IsUnit (T₀.map (Int.castRingHom (ZMod p)))) :
    splitLocalDensity p n m k 1 T₀ = splitEulerFactor p n m ∧
      0 < splitEulerFactor p n m := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne_q : (p : ℚ) ≠ 0 := ne_of_gt hp_pos_q
  refine ⟨?_, splitEulerFactor_pos hp_ge2 hmn⟩
  rw [splitLocalDensity_eq_level_one hk hmn 1 T₀ hT_unit, splitLocalDensity_def]
  have hcnt_N : ∀ (N : ℕ) [NeZero N], N = p →
      splitBilinearFactorCount
          ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod N)))
          (T₀.map (Int.castRingHom (ZMod N))) =
        p ^ (m * (n - m)) * ∏ j ∈ Finset.range m, (p ^ n - p ^ j) := by
    intro N _ hN
    subst hN
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod N))) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [h1, splitBilinearFactorCount_gl_right _ _ hT_unit, splitBilinearFactorCount_id_eq hmn]
  rw [hcnt_N (p ^ 1) (pow_one p), Nat.cast_mul, Nat.cast_pow]
  have hexp_den : 1 * m * (2 * n - m) = m * (n - m) + m * n := by
    rw [one_mul, ← mul_add]
    congr 1
    omega
  rw [hexp_den, pow_add,
    mul_div_mul_left _ _ (ne_of_gt (pow_pos hp_pos_q (m * (n - m)))),
    splitEulerFactor_eq_prod]
  -- Induction on `m' ≤ n` for the normalized polynomial quotient.
  have hprod_div : ∀ m' : ℕ, m' ≤ n →
      ((∏ j ∈ Finset.range m', (p ^ n - p ^ j) : ℕ) : ℚ) / (p : ℚ) ^ (m' * n) =
        ∏ j ∈ Finset.range m', (1 - ((p : ℚ) ^ (n - j))⁻¹) := by
    intro m'
    induction m' with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd1
      have hd_le : d ≤ n := by omega
      have hpow_le : p ^ d ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd_le
      have hexp_d : (d + 1) * n = d * n + n := by ring
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.cast_mul, hexp_d, pow_add,
        mul_div_mul_comm, ih hd_le]
      congr 1
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
      have hsplit_n : n = d + (n - d) := by omega
      have hpn_eq : (p : ℚ) ^ n = (p : ℚ) ^ d * (p : ℚ) ^ (n - d) := by
        conv_lhs => rw [hsplit_n]
        exact pow_add (p : ℚ) d (n - d)
      rw [sub_div, div_self (pow_ne_zero n hp_ne_q)]
      congr 1
      rw [hpn_eq]
      field_simp
  exact hprod_div m hmn

/-! ### 3. Cayley Parametrization of Inert Norm-One Tori and Rank-Bound Sharpness -/

/-- **Cayley Norm-One Torus Count for Odd Inert Primes**:
Let `p ≠ 2` be an odd prime such that `x² + t x + ν ≠ 0` for all `x ∈ ZMod p`. Then the
rank-one Hermitian representation count in `QuadQuotient t ν p` satisfies
`A_{σ_{t, ν}}(I_1, I_1) = p + 1`. -/
theorem inert_rankOne_unit_count {t ν : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2)
    (hirr : ∀ x : ZMod p, x ^ 2 + (t : ZMod p) * x + (ν : ZMod p) ≠ 0) :
    gramRepCount (quadConj t ν p)
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient t ν p))
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient t ν p)) = p + 1 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  let u₂ : ZMod p := (2 : ZMod p)⁻¹
  have hu₂ : 2 * u₂ = 1 := mul_inv_cancel₀ h2_ne
  let δ : ZMod p := (ν : ZMod p) - u₂ ^ 2 * (t : ZMod p) ^ 2
  have hsq_complete : ∀ x : ZMod p,
      x ^ 2 + (t : ZMod p) * x + (ν : ZMod p) = (x + u₂ * (t : ZMod p)) ^ 2 + δ := by
    intro x
    dsimp only [δ]
    calc
      x ^ 2 + (t : ZMod p) * x + (ν : ZMod p)
          = x ^ 2 + (2 * u₂) * (t : ZMod p) * x + (ν : ZMod p) := by rw [hu₂, one_mul]
      _ = (x + u₂ * (t : ZMod p)) ^ 2 + ((ν : ZMod p) - u₂ ^ 2 * (t : ZMod p) ^ 2) := by ring
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have heval := hsq_complete (-(u₂ * (t : ZMod p)))
    rw [neg_add_cancel, zero_pow (by decide), zero_add, h0] at heval
    exact hirr _ heval
  have hden_ne : ∀ s : ZMod p, 1 + δ * s ^ 2 ≠ 0 := by
    intro s
    by_cases hs : s = 0
    · subst hs
      simp
    · intro h0
      let x : ZMod p := s⁻¹ - u₂ * (t : ZMod p)
      have hx_zero : x ^ 2 + (t : ZMod p) * x + (ν : ZMod p) = 0 := by
        rw [hsq_complete x]
        have hx_sum : x + u₂ * (t : ZMod p) = s⁻¹ := sub_add_cancel _ _
        rw [hx_sum]
        have hmul : s ^ 2 * ((s⁻¹) ^ 2 + δ) = 1 + δ * s ^ 2 := by
          calc
            s ^ 2 * ((s⁻¹) ^ 2 + δ) = (s * s⁻¹) ^ 2 + δ * s ^ 2 := by ring
            _ = 1 + δ * s ^ 2 := by rw [mul_inv_cancel₀ hs, one_pow]
        rw [h0] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hs)
      exact hirr x hx_zero
  -- Step 1: Identify `gramRepCount` on `1 × 1` matrices with `{cb | c² + δ b² = 1}`.
  let torus := Finset.univ.filter (fun cb : ZMod p × ZMod p => cb.1 ^ 2 + δ * cb.2 ^ 2 = 1)
  have hcount_torus : gramRepCount (quadConj t ν p)
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient t ν p))
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient t ν p)) = torus.card := by
    rw [gramRepCount_def]
    refine Finset.card_bij
      (fun X _ => ((X 0 0).re + u₂ * (t : ZMod p) * (X 0 0).im, (X 0 0).im)) ?_ ?_ ?_
    · intro X hX
      rw [mem_gramRepFinset_iff] at hX
      have hent := congrFun (congrFun hX 0) 0
      simp only [sesquilinearGram_def, Matrix.mul_apply, Fin.sum_univ_one,
        sesquilinearAdjoint_apply, Matrix.one_apply_eq, mul_one] at hent
      rw [mul_comm, mul_quadConj_eq_quadNorm] at hent
      have hnorm : quadNorm (X 0 0) = 1 := by
        have hre := congrArg QuadQuotient.re hent
        simpa [quadScalar_re] using hre
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [δ]
      rw [← hnorm, quadNorm_def]
      calc
        ((X 0 0).re + u₂ * (t : ZMod p) * (X 0 0).im) ^ 2 +
            ((ν : ZMod p) - u₂ ^ 2 * (t : ZMod p) ^ 2) * (X 0 0).im ^ 2
            = (X 0 0).re ^ 2 + (2 * u₂) * (t : ZMod p) * (X 0 0).re * (X 0 0).im +
                (ν : ZMod p) * (X 0 0).im ^ 2 := by ring
        _ = (X 0 0).re ^ 2 + (t : ZMod p) * (X 0 0).re * (X 0 0).im +
              (ν : ZMod p) * (X 0 0).im ^ 2 := by rw [hu₂, one_mul]
    · intro X₁ _ X₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      apply Matrix.ext
      intro i j
      fin_cases i
      fin_cases j
      apply QuadQuotient.ext
      · rw [h2] at h1
        exact add_right_cancel h1
      · exact h2
    · intro cb hcb
      rw [Finset.mem_filter] at hcb
      let z : QuadQuotient t ν p := ⟨cb.1 - u₂ * (t : ZMod p) * cb.2, cb.2⟩
      refine ⟨Matrix.of (fun _ _ => z), ?_, ?_⟩
      · rw [mem_gramRepFinset_iff]
        apply Matrix.ext
        intro i j
        fin_cases i
        fin_cases j
        simp only [sesquilinearGram_def, Matrix.mul_apply, Fin.sum_univ_one,
          sesquilinearAdjoint_apply, Matrix.of_apply, Matrix.one_apply_eq, mul_one]
        rw [mul_comm, mul_quadConj_eq_quadNorm]
        have hzn : quadNorm z = 1 := by
          rw [quadNorm_def]
          dsimp only [z]
          have hu2_sub : u₂ ^ 2 - u₂ = -(u₂ ^ 2) := by
            calc
              u₂ ^ 2 - u₂ = u₂ ^ 2 - (2 * u₂) * u₂ := by rw [hu₂, one_mul]
              _ = -(u₂ ^ 2) := by ring
          calc
            (cb.1 - u₂ * (t : ZMod p) * cb.2) ^ 2 +
                (t : ZMod p) * (cb.1 - u₂ * (t : ZMod p) * cb.2) * cb.2 +
                (ν : ZMod p) * cb.2 ^ 2
                = cb.1 ^ 2 + (1 - 2 * u₂) * (t : ZMod p) * cb.1 * cb.2 +
                    ((ν : ZMod p) + (u₂ ^ 2 - u₂) * (t : ZMod p) ^ 2) * cb.2 ^ 2 := by ring
            _ = cb.1 ^ 2 + δ * cb.2 ^ 2 := by
                  rw [hu₂, hu2_sub]
                  dsimp only [δ]
                  ring
            _ = 1 := hcb.2
        rw [hzn, map_one]
      · simp [z]
  rw [hcount_torus]
  -- Step 2: Cayley rational parametrization of `torus.erase (-1, 0)` by `s ∈ ZMod p`.
  have hneg1_mem : ((-1, 0) : ZMod p × ZMod p) ∈ torus := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by ring⟩
  let cayley (s : ZMod p) : ZMod p × ZMod p :=
    ((1 - δ * s ^ 2) * (1 + δ * s ^ 2)⁻¹, (2 * s) * (1 + δ * s ^ 2)⁻¹)
  have hcayley_bij : (torus.erase (-1, 0)).card = (Finset.univ : Finset (ZMod p)).card := by
    symm
    refine Finset.card_bij (fun s _ => cayley s) ?_ ?_ ?_
    · intro s _
      have hd := hden_ne s
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, Finset.mem_univ _, ?_⟩
      · intro heq
        have hc_eq : (cayley s).1 = -1 := congrArg Prod.fst heq
        have hsum : (cayley s).1 + 1 = 2 * (1 + δ * s ^ 2)⁻¹ := by
          dsimp only [cayley]
          field_simp
          ring
        rw [hc_eq, neg_add_cancel] at hsum
        exact mul_ne_zero h2_ne (inv_ne_zero hd) hsum.symm
      · dsimp only [cayley]
        field_simp
        ring
    · intro s₁ _ s₂ _ h
      have hrecover : ∀ s : ZMod p, (cayley s).2 * ((cayley s).1 + 1)⁻¹ = s := by
        intro s
        have hd := hden_ne s
        have hsum : (cayley s).1 + 1 = 2 * (1 + δ * s ^ 2)⁻¹ := by
          dsimp only [cayley]
          field_simp
          ring
        rw [hsum]
        dsimp only [cayley]
        calc
          2 * s * (1 + δ * s ^ 2)⁻¹ * (2 * (1 + δ * s ^ 2)⁻¹)⁻¹
              = s * ((2 * (1 + δ * s ^ 2)⁻¹) * (2 * (1 + δ * s ^ 2)⁻¹)⁻¹) := by ring
          _ = s := by rw [mul_inv_cancel₀ (mul_ne_zero h2_ne (inv_ne_zero hd)), mul_one]
      rw [← hrecover s₁, ← hrecover s₂, h]
    · intro cb hcb
      rw [Finset.mem_erase, Finset.mem_filter] at hcb
      rcases hcb with ⟨hcb_ne, _, hcb_eq⟩
      have hc1_ne : cb.1 + 1 ≠ 0 := by
        intro hc0
        have hc_neg1 : cb.1 = -1 := eq_neg_of_add_eq_zero_left hc0
        have hb0 : cb.2 = 0 := by
          rw [hc_neg1] at hcb_eq
          have hdb : δ * cb.2 ^ 2 = 0 := by
            calc
              δ * cb.2 ^ 2 = ((-1 : ZMod p) ^ 2 + δ * cb.2 ^ 2) - 1 := by ring
              _ = 1 - 1 := by rw [hcb_eq]
              _ = 0 := sub_self 1
          rcases mul_eq_zero.mp hdb with hδ0 | hb2
          · exact (hδ_ne hδ0).elim
          · rw [sq, mul_eq_zero] at hb2
            exact hb2.elim id id
        exact hcb_ne (Prod.ext hc_neg1 hb0)
      let s : ZMod p := cb.2 * (cb.1 + 1)⁻¹
      refine ⟨s, Finset.mem_univ s, ?_⟩
      have hd := hden_ne s
      have hrel : (cb.1 + 1) * (1 + δ * s ^ 2) = 2 := by
        have hsq : (cb.1 + 1) * ((cb.1 + 1) * (1 + δ * s ^ 2)) = (cb.1 + 1) * 2 := by
          have hs_sq : (cb.1 + 1) ^ 2 * (δ * s ^ 2) = δ * cb.2 ^ 2 := by
            dsimp only [s]
            calc
              (cb.1 + 1) ^ 2 * (δ * (cb.2 * (cb.1 + 1)⁻¹) ^ 2)
                  = δ * cb.2 ^ 2 * ((cb.1 + 1) * (cb.1 + 1)⁻¹) ^ 2 := by ring
              _ = δ * cb.2 ^ 2 := by rw [mul_inv_cancel₀ hc1_ne, one_pow, mul_one]
          have hdb_eq : δ * cb.2 ^ 2 = 1 - cb.1 ^ 2 := eq_sub_of_add_eq' hcb_eq
          calc
            (cb.1 + 1) * ((cb.1 + 1) * (1 + δ * s ^ 2))
                = (cb.1 + 1) ^ 2 + (cb.1 + 1) ^ 2 * (δ * s ^ 2) := by ring
            _ = (cb.1 + 1) ^ 2 + (1 - cb.1 ^ 2) := by rw [hs_sq, hdb_eq]
            _ = (cb.1 + 1) * 2 := by ring
        exact mul_left_cancel₀ hc1_ne hsq
      ext
      · dsimp only [cayley]
        have hnum : (cb.1 + 1) * (1 - δ * s ^ 2) = (cb.1 + 1) * (cb.1 * (1 + δ * s ^ 2)) := by
          calc
            (cb.1 + 1) * (1 - δ * s ^ 2)
                = 2 * (cb.1 + 1) - (cb.1 + 1) * (1 + δ * s ^ 2) := by ring
            _ = 2 * (cb.1 + 1) - 2 := by rw [hrel]
            _ = cb.1 * 2 := by ring
            _ = cb.1 * ((cb.1 + 1) * (1 + δ * s ^ 2)) := by rw [hrel]
            _ = (cb.1 + 1) * (cb.1 * (1 + δ * s ^ 2)) := by ring
        have h1m : 1 - δ * s ^ 2 = cb.1 * (1 + δ * s ^ 2) := mul_left_cancel₀ hc1_ne hnum
        rw [h1m, mul_assoc, mul_inv_cancel₀ hd, mul_one]
      · change (2 * s) * (1 + δ * s ^ 2)⁻¹ = cb.2
        rw [← hrel]
        have hprod_s : ((cb.1 + 1) * (1 + δ * s ^ 2) * s) * (1 + δ * s ^ 2)⁻¹ =
            (cb.2 * ((cb.1 + 1) * (cb.1 + 1)⁻¹)) * ((1 + δ * s ^ 2) * (1 + δ * s ^ 2)⁻¹) := by
          dsimp only [s]
          ring
        rw [hprod_s, mul_inv_cancel₀ hc1_ne, mul_inv_cancel₀ hd, mul_one, mul_one]
  have hc_add := Finset.card_erase_add_one hneg1_mem
  rw [hcayley_bij, Finset.card_univ, ZMod.card] at hc_add
  exact hc_add.symm

/-- **Closed-Form Inert Rank-One Local Density Across All Levels**:
For every odd prime `p ≠ 2` with `x² + t x + ν ≠ 0` on `ZMod p` and every `k ≥ 1`,
`quadLocalDensity t ν p 1 1 k 1 1 = shimuraLocalEulerFactor (-1) p 1 1 = 1 + p⁻¹`. -/
theorem inert_rankOne_density_eq_eulerFactor {t ν : ℤ} {p k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hirr : ∀ x : ZMod p, x ^ 2 + (t : ZMod p) * x + (ν : ZMod p) ≠ 0) :
    quadLocalDensity t ν p 1 1 k 1 1 = shimuraLocalEulerFactor (-1) p 1 1 ∧
      shimuraLocalEulerFactor (-1) p 1 1 = 1 + (p : ℚ)⁻¹ := by
  have hp_ne_q : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1_sym : (1 : Matrix (Fin 1) (Fin 1) ℤ).transpose = 1 := Matrix.transpose_one
  have h1_unit : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℤ).map
      ((quadScalar t ν p).comp (Int.castRingHom (ZMod p)))) := by
    have hmap1 : (1 : Matrix (Fin 1) (Fin 1) ℤ).map
        ((quadScalar t ν p).comp (Int.castRingHom (ZMod p))) = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i
      fin_cases j
      simp
    rw [hmap1]
    exact isUnit_one
  have hstab := quadLocalDensity_eq_level_one hp2 hk (le_refl 1) h1_sym h1_sym h1_unit
  have heuler : shimuraLocalEulerFactor (-1) p 1 1 = 1 + (p : ℚ)⁻¹ := by
    rw [shimuraLocalEulerFactor_rank_one, pow_one, pow_one]
    ring
  refine ⟨?_, heuler⟩
  rw [hstab, heuler, quadLocalDensity_def]
  have hcnt_N : ∀ (N : ℕ) [NeZero N], N = p →
      gramRepCount (quadConj t ν N)
          ((1 : Matrix (Fin 1) (Fin 1) ℤ).map
            ((quadScalar t ν N).comp (Int.castRingHom (ZMod N))))
          ((1 : Matrix (Fin 1) (Fin 1) ℤ).map
            ((quadScalar t ν N).comp (Int.castRingHom (ZMod N)))) = p + 1 := by
    intro N _ hN
    subst hN
    have hm1 : (1 : Matrix (Fin 1) (Fin 1) ℤ).map
        ((quadScalar t ν N).comp (Int.castRingHom (ZMod N))) = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i
      fin_cases j
      simp
    rw [hm1]
    exact inert_rankOne_unit_count hp2 hirr
  rw [hcnt_N (p ^ 1) (pow_one p)]
  push_cast
  norm_num
  field_simp

/-- **Sharpness of the Siegel--Weil Rank Bound (`n < m`)**:
Whenever `p` is prime, `n < m`, `k ≥ 1`, and `T₀ mod p ∈ GL_m(ZMod p)`, there are zero split
bilinear factorizations modulo `p^k` and `splitLocalDensity p n m k S₀ T₀ = 0`. -/
theorem splitBilinearFactorCount_overdetermined_eq_zero {p n m k : ℕ} [Fact p.Prime]
    (hnm : n < m) (hk : 1 ≤ k)
    (S₀ : Matrix (Fin n) (Fin n) ℤ) (T₀ : Matrix (Fin m) (Fin m) ℤ)
    (hT_unit : IsUnit (T₀.map (Int.castRingHom (ZMod p)))) :
    splitBilinearFactorCount
        (S₀.map (Int.castRingHom (ZMod (p ^ k))))
        (T₀.map (Int.castRingHom (ZMod (p ^ k)))) = 0 ∧
      splitLocalDensity p n m k S₀ T₀ = 0 := by
  have hcnt0 : splitBilinearFactorCount
      (S₀.map (Int.castRingHom (ZMod (p ^ k))))
      (T₀.map (Int.castRingHom (ZMod (p ^ k)))) = 0 := by
    rw [splitBilinearFactorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rw [mem_splitBilinearFactorFinset_iff] at hP
    let hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    let φ := ZMod.castHom hdvd (ZMod p)
    have hmap_mul : ∀ {a b c : ℕ}
        (A : Matrix (Fin a) (Fin b) (ZMod (p ^ k)))
        (B : Matrix (Fin b) (Fin c) (ZMod (p ^ k))),
        (A * B).map φ = A.map φ * B.map φ := by
      intro a b c A B
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have hS_red : (S₀.map (Int.castRingHom (ZMod (p ^ k)))).map φ =
        S₀.map (Int.castRingHom (ZMod p)) := by
      ext i j
      simp only [Matrix.map_apply]
      exact (map_intCast (φ.comp (Int.castRingHom (ZMod (p ^ k)))) (S₀ i j)).trans
        (map_intCast (Int.castRingHom (ZMod p)) (S₀ i j)).symm
    have hT_red : (T₀.map (Int.castRingHom (ZMod (p ^ k)))).map φ =
        T₀.map (Int.castRingHom (ZMod p)) := by
      ext i j
      simp only [Matrix.map_apply]
      exact (map_intCast (φ.comp (Int.castRingHom (ZMod (p ^ k)))) (T₀ i j)).trans
        (map_intCast (Int.castRingHom (ZMod p)) (T₀ i j)).symm
    have hP_red := congrArg (fun M => M.map φ) hP
    rw [hmap_mul, hmap_mul, hS_red, hT_red] at hP_red
    have htr : P.2.transpose.map φ = (P.2.map φ).transpose := rfl
    rw [htr] at hP_red
    let u := hT_unit.unit
    have hu_val : u.val = T₀.map (Int.castRingHom (ZMod p)) := IsUnit.unit_spec hT_unit
    let L_inv : Matrix (Fin m) (Fin n) (ZMod p) :=
      (u⁻¹).val * (P.2.map φ).transpose * S₀.map (Int.castRingHom (ZMod p))
    have hleft_inv : L_inv * (P.1.map φ) = 1 := by
      dsimp only [L_inv]
      calc
        ((u⁻¹).val * (P.2.map φ).transpose * S₀.map (Int.castRingHom (ZMod p))) * (P.1.map φ)
            = (u⁻¹).val * ((P.2.map φ).transpose * S₀.map (Int.castRingHom (ZMod p)) *
                (P.1.map φ)) := by
              simp only [Matrix.mul_assoc]
        _ = (u⁻¹).val * u.val := by rw [hP_red, hu_val]
        _ = 1 := Units.inv_mul u
    have hinj : Function.Injective (fun v : Fin m → ZMod p => (P.1.map φ) *ᵥ v) := by
      intro v₁ v₂ hv
      have hmul := congrArg (fun w => L_inv *ᵥ w) hv
      dsimp only at hmul
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hleft_inv,
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    have hcard_le := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin m, Fintype.card_fin n,
      ZMod.card] at hcard_le
    have hcard_lt : p ^ n < p ^ m :=
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hnm
    omega
  refine ⟨hcnt0, ?_⟩
  rw [splitLocalDensity_def, hcnt0]
  simp

end UnitaryShimura.HenselHermitianDensity
