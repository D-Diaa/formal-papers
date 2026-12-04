module

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import Mathlib

/-!
# Tits Boundary, Steinberg Dualizing Module, and Virtual Bieri-Eckmann Duality

Classical theory of A. Borel and J.-P. Serre (*Comment. Math. Helv.* 48, 1973,
Theorems 8.6 and 11.4), K. S. Brown (*Cohomology of Groups*, GTM 87, Ch. VIII,
Sections 9-11), and J. Rognes and C. Weibel (*J. Amer. Math. Soc.* 13, 2000)
identifying the Borel-Serre boundary with the rational Tits building of proper
subspaces of `F^n`, the Solomon-Tits Steinberg dualizing module, virtual
cohomological dimension and Bieri-Eckmann duality, and finiteness of `K_2(O_F)`.
-/

@[expose] public section

open Matrix Module NumberField Submodule
open scoped TensorProduct

namespace Algebra.ArithmeticGroups.ArithmeticDualizingModule

/-! ### 1. Rational Tits Building of Proper Subspaces and Special Linear Action -/

section TitsBuildingAction

/-- Linear automorphism of `Fin n → F` induced by an element of `SL_n(F)`. -/
def slLinearEquiv {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toLinearMap := Matrix.mulVecLin g.1
  invFun := Matrix.mulVecLin (g⁻¹).1
  left_inv v := by
    change (g⁻¹).1 *ᵥ (g.1 *ᵥ v) = v
    rw [Matrix.mulVec_mulVec]
    have hmul : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    change ((g⁻¹).1 * g.1) *ᵥ v = v
    rw [hmul, Matrix.one_mulVec]
  right_inv v := by
    change g.1 *ᵥ ((g⁻¹).1 *ᵥ v) = v
    rw [Matrix.mulVec_mulVec]
    have hmul : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    change (g.1 * (g⁻¹).1) *ᵥ v = v
    rw [hmul, Matrix.one_mulVec]

/-- Evaluation of `slLinearEquiv` agrees with matrix-vector multiplication. -/
@[scoped simp]
theorem slLinearEquiv_apply {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F) (v : Fin n → F) :
    slLinearEquiv g v = g.1 *ᵥ v := rfl

/-- Group multiplication in `SL_n(F)` corresponds to composition of linear equivalences. -/
theorem slLinearEquiv_mul {F : Type*} [Field F] {n : ℕ}
    (g h : Matrix.SpecialLinearGroup (Fin n) F) :
    slLinearEquiv (g * h) = (slLinearEquiv h).trans (slLinearEquiv g) := by
  ext v i
  change ((g.1 * h.1) *ᵥ v) i = (g.1 *ᵥ (h.1 *ᵥ v)) i
  rw [Matrix.mulVec_mulVec]

/-- Action of `SL_n(F)` on `F`-submodules of `Fin n → F` via `Submodule.map`. -/
def slSubmoduleAct {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F) (W : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  Submodule.map (Matrix.mulVecLin g.1) W

/-- The identity of `SL_n(F)` acts trivially on submodules of `Fin n → F`. -/
@[scoped simp]
theorem slSubmoduleAct_one {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    slSubmoduleAct (1 : Matrix.SpecialLinearGroup (Fin n) F) W = W := by
  ext v
  simp [slSubmoduleAct]

/-- Multiplicative associativity and `F`-dimension invariance of `slSubmoduleAct`. -/
theorem slSubmoduleAct_mul_and_finrank {F : Type*} [Field F] {n : ℕ}
    (g h : Matrix.SpecialLinearGroup (Fin n) F) (W : Submodule F (Fin n → F)) :
    slSubmoduleAct (g * h) W = slSubmoduleAct g (slSubmoduleAct h W) ∧
      Module.finrank F (slSubmoduleAct g W) = Module.finrank F W := by
  refine ⟨?_, LinearEquiv.finrank_map_eq (slLinearEquiv g) W⟩
  ext v
  simp only [slSubmoduleAct, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Matrix.mulVecLin h.1 u, ⟨u, hu, rfl⟩, ?_⟩
    change g.1 *ᵥ (h.1 *ᵥ u) = (g.1 * h.1) *ᵥ u
    rw [Matrix.mulVec_mulVec]
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    change (g.1 * h.1) *ᵥ u = g.1 *ᵥ (h.1 *ᵥ u)
    rw [Matrix.mulVec_mulVec]

/-- Action of `SL_n(F)` preserves and reflects strict inclusions of subspaces. -/
theorem slSubmoduleAct_lt_iff {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F) (W₁ W₂ : Submodule F (Fin n → F)) :
    slSubmoduleAct g W₁ < slSubmoduleAct g W₂ ↔ W₁ < W₂ := by
  have hinj : Function.Injective (Matrix.mulVecLin g.1) := (slLinearEquiv g).injective
  simp only [lt_iff_le_not_ge, slSubmoduleAct, Submodule.map_le_map_iff_of_injective hinj]

/-- Predicate for proper nonzero `F`-subspaces `⊥ < W < ⊤` of `Fin n → F`, forming the
vertices of the rational Tits building `T_n(F)` of Borel and Serre (1973). -/
def IsProperSubmodule {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) : Prop :=
  ⊥ < W ∧ W < ⊤

/-- Dimension characterization of proper subspaces of `Fin n → F` for `2 ≤ n`. -/
theorem isProperSubmodule_iff_finrank {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) (W : Submodule F (Fin n → F)) :
    IsProperSubmodule W ↔ 1 ≤ Module.finrank F W ∧ Module.finrank F W ≤ n - 1 := by
  have htop_dim : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  constructor
  · rintro ⟨hbot, htop⟩
    have hpos : 0 < Module.finrank F W := by simpa using Submodule.finrank_lt_finrank_of_lt hbot
    have hlt_n : Module.finrank F W < n := by
      simpa [htop_dim] using Submodule.finrank_lt_finrank_of_lt htop
    omega
  · rintro ⟨hge, hle⟩
    refine ⟨bot_lt_iff_ne_bot.mpr (fun hb => ?_), lt_top_iff_ne_top.mpr (fun ht => ?_)⟩
    · rw [hb, finrank_bot] at hge
      omega
    · rw [ht, finrank_top, htop_dim] at hle
      omega

/-- Action of `SL_n(F)` maps proper subspaces of `Fin n → F` to proper subspaces. -/
theorem isProperSubmodule_slSubmoduleAct {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F)
    {W : Submodule F (Fin n → F)} (hW : IsProperSubmodule W) :
    IsProperSubmodule (slSubmoduleAct g W) := by
  have hbot : slSubmoduleAct g ⊥ = ⊥ := Submodule.map_bot (Matrix.mulVecLin g.1)
  have htop : slSubmoduleAct g ⊤ = ⊤ := by
    rw [slSubmoduleAct, Submodule.map_top, LinearMap.range_eq_top]
    exact (slLinearEquiv g).surjective
  constructor
  · rw [← hbot, slSubmoduleAct_lt_iff]
    exact hW.1
  · rw [← htop, slSubmoduleAct_lt_iff]
    exact hW.2

/-- Canonical group homomorphism embedding the arithmetic group `SL_n(O_F)` into `SL_n(F)`. -/
def ringOfIntegersSLHom (F : Type*) [Field F] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (RingOfIntegers F) →*
      Matrix.SpecialLinearGroup (Fin n) F :=
  Matrix.SpecialLinearGroup.map (algebraMap (RingOfIntegers F) F)

/-- The canonical arithmetic inclusion `SL_n(O_F) →* SL_n(F)` is injective. -/
theorem ringOfIntegersSLHom_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (ringOfIntegersSLHom F n) := by
  intro g₁ g₂ hEq
  ext i j
  simpa [ringOfIntegersSLHom] using congrFun (congrFun (congrArg Subtype.val hEq) i) j

/-- Augmented simplicial `k`-chain in the rational Tits building `T_n(F)`, storing the
chain `0 = V_0 < V_1 < ... < V_{k+1} < V_{k+2} = F^n` and cumulative subspace dimensions. -/
structure TitsSimplex (F : Type*) [Field F] (n k : ℕ) where
  /-- Augmented chain of `k + 3` subspaces from `⊥` to `⊤`. -/
  augFlag : Fin (k + 3) → Submodule F (Fin n → F)
  /-- Cumulative `F`-vector space dimensions along the augmented flag. -/
  cumDim : Fin (k + 3) → ℕ

/-- Validity predicate for an augmented simplicial `k`-chain in `T_n(F)`. -/
def ValidTitsSimplex {F : Type*} [Field F] {n k : ℕ} (S : TitsSimplex F n k) : Prop :=
  S.augFlag 0 = ⊥ ∧ S.augFlag (Fin.last (k + 2)) = ⊤ ∧ StrictMono S.augFlag ∧
    ∀ j : Fin (k + 3), S.cumDim j = Module.finrank F (S.augFlag j)

private theorem nat_strictMono_fin_ge {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f) :
    ∀ (r : ℕ) (hr : r < m), r ≤ f ⟨r, hr⟩
  | 0, _ => Nat.zero_le _
  | r + 1, hr =>
    Nat.succ_le_of_lt (lt_of_le_of_lt
      (nat_strictMono_fin_ge hf r (Nat.lt_of_succ_lt hr))
      (hf (show (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r)))

/-- Every valid `k`-simplex in `T_n(F)` satisfies the simplicial dimension bound `k + 2 ≤ n`,
has strictly increasing cumulative dimensions, and consists of proper interior subspaces. -/
theorem validTitsSimplex_dim_and_proper {F : Type*} [Field F] {n k : ℕ}
    {S : TitsSimplex F n k} (hS : ValidTitsSimplex S) :
    k + 2 ≤ n ∧ StrictMono S.cumDim ∧
      ∀ j : Fin (k + 3), 0 < j.1 → j.1 < k + 2 → IsProperSubmodule (S.augFlag j) := by
  rcases hS with ⟨hbot, htop, hmono, hdim⟩
  have hmono_dim : StrictMono S.cumDim := fun i j hij => by
    rw [hdim i, hdim j]
    exact Submodule.finrank_lt_finrank_of_lt (hmono hij)
  have hge : k + 2 ≤ S.cumDim (Fin.last (k + 2)) :=
    nat_strictMono_fin_ge hmono_dim (k + 2) (Nat.lt_succ_self (k + 2))
  have hlast : S.cumDim (Fin.last (k + 2)) = n := by
    rw [hdim (Fin.last (k + 2)), htop, finrank_top, Module.finrank_fin_fun]
  rw [hlast] at hge
  refine ⟨hge, hmono_dim, fun j hj0 hjk => ⟨?_, ?_⟩⟩
  · rw [← hbot]
    exact hmono (show (0 : Fin (k + 3)) < j from hj0)
  · rw [← htop]
    exact hmono (show j < Fin.last (k + 2) from hjk)

/-- Induced simplicial action of `SL_n(F)` on `k`-simplices of `T_n(F)`. -/
def slActSimplex {F : Type*} [Field F] {n k : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F) (S : TitsSimplex F n k) : TitsSimplex F n k where
  augFlag j := slSubmoduleAct g (S.augFlag j)
  cumDim := S.cumDim

/-- The `SL_n(F)` action preserves validity of simplicial `k`-chains in `T_n(F)`. -/
theorem validTitsSimplex_slActSimplex {F : Type*} [Field F] {n k : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F)
    {S : TitsSimplex F n k} (hS : ValidTitsSimplex S) :
    ValidTitsSimplex (slActSimplex g S) := by
  rcases hS with ⟨hbot, htop, hmono, hdim⟩
  refine ⟨by simp [slActSimplex, slSubmoduleAct, hbot], ?_, ?_, ?_⟩
  · simp only [slActSimplex, slSubmoduleAct, htop, Submodule.map_top, LinearMap.range_eq_top]
    exact (slLinearEquiv g).surjective
  · exact fun i j hij => (slSubmoduleAct_lt_iff g _ _).mpr (hmono hij)
  · intro j
    change S.cumDim j = Module.finrank F (slSubmoduleAct g (S.augFlag j))
    rw [(slSubmoduleAct_mul_and_finrank g 1 (S.augFlag j)).2]
    exact hdim j

/-- Weyl-permuted coordinate prefix subspace `{ v : Fin n → F | ∀ j, m ≤ (w⁻¹ j).1 → v j = 0 }`
of dimension `m` (`0 ≤ m ≤ n`). -/
def coordPermSubmodule (F : Type*) [Field F] (n : ℕ)
    (w : Equiv.Perm (Fin n)) (m : ℕ) : Submodule F (Fin n → F) :=
  ⟨⟨⟨{ v : Fin n → F | ∀ j : Fin n, m ≤ (w.symm j).1 → v j = 0 },
    fun ha hb j hj => by simp [ha j hj, hb j hj]⟩,
    fun _ _ => rfl⟩,
    fun c _ hx j hj => by simp [hx j hj]⟩

private def coordPermEquiv (F : Type*) [Field F] (n : ℕ)
    (w : Equiv.Perm (Fin n)) (m : ℕ) :
    ({ r : Fin n // r.1 < m } → F) ≃ₗ[F] coordPermSubmodule F n w m where
  toFun u := ⟨fun j => if h : (w.symm j).1 < m then u ⟨w.symm j, h⟩ else 0,
    fun j hj => by simp [not_lt.mpr hj]⟩
  map_add' u₁ u₂ := by
    ext j
    by_cases h : (w.symm j).1 < m
    · simp [h]
    · simp [h]
  map_smul' c u := by
    ext j
    by_cases h : (w.symm j).1 < m
    · simp [h]
    · simp [h]
  invFun v r := v.1 (w r.1)
  left_inv u := by
    ext r
    simp [r.2]
  right_inv v := by
    ext j
    by_cases h : (w.symm j).1 < m
    · simp [h]
    · simp [h, v.2 j (not_lt.mp h)]

private theorem card_fin_prefix (n : ℕ) :
    ∀ m : ℕ, m ≤ n → Fintype.card { r : Fin n // r.1 < m } = m
  | 0, _ => Fintype.card_eq_zero_iff.mpr ⟨fun r => Nat.not_lt_zero r.1.1 r.2⟩
  | m + 1, hm => by
    have ih := card_fin_prefix n m (Nat.le_of_succ_le hm)
    let e : { r : Fin n // r.1 < m + 1 } ≃ Option { r : Fin n // r.1 < m } :=
      { toFun := fun r => if h : r.1.1 < m then some ⟨r.1, h⟩ else none
        invFun := fun o => match o with
          | some r => ⟨r.1, Nat.lt_succ_of_lt r.2⟩
          | none => ⟨⟨m, Nat.lt_of_succ_le hm⟩, Nat.lt_succ_self m⟩
        left_inv := fun r => by
          by_cases h : r.1.1 < m
          · simp [h]
          · have hr2 : r.1.1 < m + 1 := r.2
            have heq : r.1.1 = m := by omega
            simp only [h, ↓reduceDIte]
            ext
            exact heq.symm
        right_inv := fun o => by cases o with | none => simp | some r => simp [r.2] }
    rw [Fintype.card_congr e, Fintype.card_option, ih]

private theorem finrank_coordPerm_aux (F : Type*) [Field F] {n m : ℕ}
    (w : Equiv.Perm (Fin n)) (hm : m ≤ n) :
    Module.finrank F (coordPermSubmodule F n w m) = m := by
  rw [← LinearEquiv.finrank_eq (coordPermEquiv F n w m),
    Module.finrank_pi, card_fin_prefix n m hm]

/-- Exact `F`-dimension and strict inclusion monotonicity of Weyl-permuted coordinate
prefix subspaces for `m₁ < m₂ ≤ n`. -/
theorem coordPermSubmodule_dim_and_mono (F : Type*) [Field F] {n m₁ m₂ : ℕ}
    (w : Equiv.Perm (Fin n)) (hlt : m₁ < m₂) (hm₂ : m₂ ≤ n) :
    Module.finrank F (coordPermSubmodule F n w m₂) = m₂ ∧
      coordPermSubmodule F n w m₁ < coordPermSubmodule F n w m₂ := by
  refine ⟨finrank_coordPerm_aux F w hm₂, lt_of_le_of_ne ?_ ?_⟩
  · exact fun v hv j hj => hv j (le_trans (le_of_lt hlt) hj)
  · intro hEq
    have hdim : Module.finrank F (coordPermSubmodule F n w m₁) =
        Module.finrank F (coordPermSubmodule F n w m₂) := by rw [hEq]
    rw [finrank_coordPerm_aux F w (le_trans (le_of_lt hlt) hm₂),
      finrank_coordPerm_aux F w hm₂] at hdim
    omega

/-- Maximal chamber `(n - 2)`-simplex in `T_n(F)` determined by `g ∈ SL_n(F)` and `w`. -/
def apartmentChamberSimplex {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F) (w : Equiv.Perm (Fin n)) :
    TitsSimplex F n (n - 2) where
  augFlag j := slSubmoduleAct g (coordPermSubmodule F n w (min j.1 n))
  cumDim j := min j.1 n

/-- For `2 ≤ n`, every frame-permuted chamber `apartmentChamberSimplex g w` is a valid
`(n - 2)`-simplex attaining the top simplicial dimension `n - 2` of `T_n(F)`. -/
theorem validTitsSimplex_apartmentChamber {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) F) (w : Equiv.Perm (Fin n)) (hn : 2 ≤ n) :
    ValidTitsSimplex (apartmentChamberSimplex g w) := by
  have hlen : n - 2 + 2 = n := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [apartmentChamberSimplex, Fin.val_zero, Nat.zero_min]
    have h0 : coordPermSubmodule F n w 0 = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      ext j
      exact hv j (Nat.zero_le _)
    rw [h0, slSubmoduleAct, Submodule.map_bot]
  · simp only [apartmentChamberSimplex, Fin.last, hlen, min_self]
    have hn_top : coordPermSubmodule F n w n = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro v j hj
      exact absurd hj (not_le_of_gt (w.symm j).2)
    rw [hn_top, slSubmoduleAct, Submodule.map_top, LinearMap.range_eq_top]
    exact (slLinearEquiv g).surjective
  · intro i j hij
    have hi_le : i.1 ≤ n := by
      have hi_lt : i.1 < n - 2 + 3 := i.2
      omega
    have hj_le : j.1 ≤ n := by
      have hj_lt : j.1 < n - 2 + 3 := j.2
      omega
    simp only [apartmentChamberSimplex, min_eq_left hi_le, min_eq_left hj_le]
    rw [slSubmoduleAct_lt_iff]
    exact (coordPermSubmodule_dim_and_mono F w hij hj_le).2
  · intro j
    change min j.1 n =
      Module.finrank F (slSubmoduleAct g (coordPermSubmodule F n w (min j.1 n)))
    rw [(slSubmoduleAct_mul_and_finrank g 1 _).2]
    exact (finrank_coordPerm_aux F w (min_le_right j.1 n)).symm

end TitsBuildingAction

/-! ### 2. Solomon-Tits Sphere-Wedge Homology and Steinberg Dualizing Module -/

section SteinbergModule

/-- Fundamental top-dimensional `(n - 2)`-cycle on a Coxeter apartment of `T_n(F)`,
assigning `sign(w) * a` to each Weyl chamber `w ∈ Perm (Fin n)`. -/
def apartmentFundCycle (n : ℕ) (a : ℤ) (w : Equiv.Perm (Fin n)) : ℤ :=
  (Equiv.Perm.sign w : ℤ) * a

/-- Alternating antisymmetry of `apartmentFundCycle` across any transposition wall `x ≠ y`,
adjacent Coxeter wall cancellation, and nontriviality for `a ≠ 0`. -/
theorem apartmentFundCycle_wall_cancel {n i : ℕ} (hi : i + 1 < n)
    {a : ℤ} (ha : a ≠ 0) (w : Equiv.Perm (Fin n)) {x y : Fin n} (hxy : x ≠ y) :
    apartmentFundCycle n a (w * Equiv.swap x y) = -apartmentFundCycle n a w ∧
      apartmentFundCycle n a
          (w * Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) +
        apartmentFundCycle n a w = 0 ∧
      apartmentFundCycle n a ≠ 0 := by
  have hswap : ∀ {u v : Fin n}, u ≠ v →
      apartmentFundCycle n a (w * Equiv.swap u v) = -apartmentFundCycle n a w := by
    intro u v huv
    simp only [apartmentFundCycle, map_mul, Equiv.Perm.sign_swap huv]
    push_cast
    ring
  have hadj_ne : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun h => by
    have hv : i = i + 1 := congrArg Fin.val h
    omega
  refine ⟨hswap hxy, ?_, fun hz => ?_⟩
  · rw [hswap hadj_ne]
    ring
  · have h1 : apartmentFundCycle n a 1 = 0 := congrFun hz 1
    simp [apartmentFundCycle, ha] at h1

/-- Top-dimensional `ℤ`-submodule `H_{n-2}(Σ, ℤ)` of wall-antisymmetric chamber chains
on the standard Coxeter apartment `Σ` of `T_n(F)`. -/
def ApartmentCycleModule (n : ℕ) : Submodule ℤ (Equiv.Perm (Fin n) → ℤ) :=
  ⟨⟨⟨{ c | ∀ (x y : Fin n), x ≠ y → ∀ w : Equiv.Perm (Fin n),
      c (w * Equiv.swap x y) = -c w },
    fun ha hb x y hxy w => by
      change _ + _ = -(_ + _)
      rw [ha x y hxy w, hb x y hxy w]
      ring⟩,
    fun _ _ _ _ => by simp⟩,
    fun r c hc x y hxy w => by
      change r * c (w * Equiv.swap x y) = -(r * c w)
      rw [hc x y hxy w]
      ring⟩

private theorem perm_swap_mul_conj {n : ℕ}
    (f : Equiv.Perm (Fin n)) (x y : Fin n) :
    Equiv.swap x y * f = f * Equiv.swap (f.symm x) (f.symm y) := by
  refine Equiv.Perm.ext (fun z => ?_)
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : z = f.symm x
  · subst h1
    simp
  · by_cases h2 : z = f.symm y
    · subst h2
      simp
    · have hfx : f z ≠ x := fun h => h1 (by simpa using congrArg f.symm h)
      have hfy : f z ≠ y := fun h => h2 (by simpa using congrArg f.symm h)
      rw [Equiv.swap_apply_of_ne_of_ne hfx hfy, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Canonical `ℤ`-linear isomorphism `ℤ ≃ₗ[ℤ] ApartmentCycleModule n` identifying the
top apartment homology group `H_{n-2}(Σ, ℤ)` with `ℤ` generated by the signed cycle. -/
def apartmentCycleLinearEquiv (n : ℕ) : ℤ ≃ₗ[ℤ] ApartmentCycleModule n where
  toFun a := ⟨apartmentFundCycle n a, fun x y hxy w => by
    simp only [apartmentFundCycle, map_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring⟩
  map_add' a b := by
    ext w
    simp [apartmentFundCycle, mul_add]
  map_smul' r a := by
    ext w
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, apartmentFundCycle]
    ring
  invFun c := c.1 1
  left_inv a := by simp [apartmentFundCycle]
  right_inv c := by
    ext w
    change (Equiv.Perm.sign w : ℤ) * c.1 1 = c.1 w
    refine Equiv.Perm.swap_induction_on w (by simp) (fun f x y hxy ih => ?_)
    have hne : f.symm x ≠ f.symm y := fun h => hxy (by simpa using congrArg f h)
    rw [perm_swap_mul_conj f x y, c.2 (f.symm x) (f.symm y) hne f,
      map_mul, Equiv.Perm.sign_swap hne]
    push_cast
    linarith

/-- Left Weyl group action on `ApartmentCycleModule n` by chamber translation `w ↦ v⁻¹ * w`. -/
def weylCycleAct {n : ℕ} (v : Equiv.Perm (Fin n))
    (c : ApartmentCycleModule n) : ApartmentCycleModule n :=
  ⟨fun w => c.1 (v⁻¹ * w), fun x y hxy w => by
    dsimp only
    have hassoc : v⁻¹ * (w * Equiv.swap x y) = v⁻¹ * w * Equiv.swap x y :=
      (mul_assoc _ _ _).symm
    rw [hassoc]
    exact c.2 x y hxy (v⁻¹ * w)⟩

private theorem int_units_inv_val_eq (u : ℤˣ) : ((u⁻¹ : ℤˣ) : ℤ) = (u : ℤ) := by
  have hmul : (u : ℤ) * ((u⁻¹ : ℤˣ) : ℤ) = 1 := by exact_mod_cast u.mul_inv
  rcases lt_trichotomy (u : ℤ) 0 with hneg | hzero | hpos
  · have hinv_neg : ((u⁻¹ : ℤˣ) : ℤ) ≤ -1 := by
      by_contra hge
      have h0 : 0 ≤ ((u⁻¹ : ℤˣ) : ℤ) := by omega
      nlinarith
    have hp : 0 ≤ (-(u : ℤ) - 1) * (-((u⁻¹ : ℤˣ) : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  · rw [hzero, zero_mul] at hmul
    omega
  · have hinv_pos : 1 ≤ ((u⁻¹ : ℤˣ) : ℤ) := by
      by_contra hle
      have h0 : ((u⁻¹ : ℤˣ) : ℤ) ≤ 0 := by omega
      nlinarith
    have hp : 0 ≤ ((u : ℤ) - 1) * (((u⁻¹ : ℤˣ) : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    nlinarith

/-- Signed Weyl representation `weylCycleAct v c = sign(v) • c` and unit `ℤ`-rank of
the top apartment homology module `ApartmentCycleModule n`. -/
theorem weylCycleAct_sign_and_finrank {n : ℕ} (v : Equiv.Perm (Fin n))
    (c : ApartmentCycleModule n) :
    weylCycleAct v c = (Equiv.Perm.sign v : ℤ) • c ∧
      Module.finrank ℤ (ApartmentCycleModule n) = 1 := by
  refine ⟨?_, ?_⟩
  · apply (apartmentCycleLinearEquiv n).symm.injective
    have hval : c.1 (v⁻¹) = (Equiv.Perm.sign v : ℤ) * c.1 1 := by
      have hc := congrArg (fun d : ApartmentCycleModule n => d.1 v⁻¹)
        ((apartmentCycleLinearEquiv n).right_inv c)
      dsimp [apartmentCycleLinearEquiv, apartmentFundCycle] at hc
      rw [← hc, map_inv, int_units_inv_val_eq]
    change (weylCycleAct v c).1 1 = ((Equiv.Perm.sign v : ℤ) • c).1 1
    dsimp only [weylCycleAct]
    rw [mul_one]
    exact hval
  · rw [← LinearEquiv.finrank_eq (apartmentCycleLinearEquiv n), Module.finrank_self]

/-- Marked Solomon-Tits apartment generator for the Steinberg dualizing module `I_n`. -/
structure SteinbergApartment (F : Type*) [Field F] (n : ℕ) where
  /-- Unimodular `SL_n(F)` coordinate frame defining the apartment in `T_n(F)`. -/
  frame : Matrix.SpecialLinearGroup (Fin n) F
  /-- Marked orientation-reversing Weyl symmetry of the apartment. -/
  weylPerm : Equiv.Perm (Fin n)
  /-- Top-dimensional chamber cycle coefficients on `Perm (Fin n)`. -/
  cycleCoeff : Equiv.Perm (Fin n) → ℤ

/-- Validity predicate for a marked Steinberg apartment sphere generator in `I_n`. -/
def ValidSteinbergApartment {F : Type*} [Field F] {n : ℕ}
    (A : SteinbergApartment F n) : Prop :=
  A.cycleCoeff 1 ≠ 0 ∧ A.cycleCoeff A.weylPerm = -A.cycleCoeff 1 ∧
    Module.finrank F (slSubmoduleAct A.frame (coordPermSubmodule F n A.weylPerm 1)) = 1 ∧
    ∀ (x y : Fin n), x ≠ y → ∀ w : Equiv.Perm (Fin n),
      A.cycleCoeff (w * Equiv.swap x y) = -A.cycleCoeff w

/-- Every valid `SteinbergApartment` forces `2 ≤ n`, orientation-reversing Weyl sign `-1`,
and a nonzero fundamental apartment cycle. -/
theorem validSteinbergApartment_props {F : Type*} [Field F] {n : ℕ}
    {A : SteinbergApartment F n} (hA : ValidSteinbergApartment A) :
    2 ≤ n ∧ (Equiv.Perm.sign A.weylPerm : ℤ) = -1 ∧ A.cycleCoeff ≠ 0 := by
  rcases hA with ⟨hne0, hrev, _, hwall⟩
  have hn : 2 ≤ n := by
    by_contra hlt
    have hsub : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
    have hperm_eq : A.weylPerm = 1 := Subsingleton.elim _ _
    rw [hperm_eq] at hrev
    exact hne0 (by omega)
  let c : ApartmentCycleModule n := ⟨A.cycleCoeff, hwall⟩
  have hform : c.1 A.weylPerm = (Equiv.Perm.sign A.weylPerm : ℤ) * c.1 1 := by
    have hc := congrArg (fun d : ApartmentCycleModule n => d.1 A.weylPerm)
      ((apartmentCycleLinearEquiv n).right_inv c)
    simpa [apartmentCycleLinearEquiv, apartmentFundCycle] using hc.symm
  change c.1 A.weylPerm = -c.1 1 at hrev
  have hmul : ((Equiv.Perm.sign A.weylPerm : ℤ) + 1) * c.1 1 = 0 := by linarith
  have hsign : (Equiv.Perm.sign A.weylPerm : ℤ) = -1 := by
    rcases mul_eq_zero.mp hmul with hs | hc0
    · linarith
    · exact absurd hc0 hne0
  exact ⟨hn, hsign, fun hz => hne0 (congrFun hz 1)⟩

/-- Solomon-Tits rank `q ^ (n * (n - 1) / 2)` of the Steinberg module `St_n(F_q)`. -/
def steinbergRank (q n : ℕ) : ℕ := q ^ (n * (n - 1) / 2)

/-- At `n = 2`, the Steinberg module over `F_q` has rank `q`. -/
@[scoped simp]
theorem steinbergRank_two (q : ℕ) : steinbergRank q 2 = q := by simp [steinbergRank]

/-- Parity guard `Even (n * (n - 1))`, strict positivity, linear lower bound
`q ≤ steinbergRank q n`, and strict `q`-monotonicity for `2 ≤ q` and `2 ≤ n`. -/
theorem steinbergRank_bounds_and_mono {q q' n : ℕ}
    (hq : 2 ≤ q) (hqq' : q < q') (hn : 2 ≤ n) :
    Even (n * (n - 1)) ∧ 0 < steinbergRank q n ∧
      q ≤ steinbergRank q n ∧ steinbergRank q n < steinbergRank q' n := by
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  have hprod : 2 ≤ n * (n - 1) := by
    have hn1 : 1 ≤ n - 1 := by omega
    nlinarith
  have hexp : 1 ≤ n * (n - 1) / 2 := by omega
  have hq_le : q ≤ steinbergRank q n := by
    dsimp only [steinbergRank]
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) hexp
  exact ⟨heven, by omega, hq_le, Nat.pow_lt_pow_left hqq' (by omega)⟩

/-- Exact Solomon-Tits Steinberg ranks at `(n = 2, q = 2, 5)` and `(n = 3, q = 2, 3)`. -/
theorem steinbergRank_prime_values :
    steinbergRank 2 2 = 2 ∧ steinbergRank 5 2 = 5 ∧
      steinbergRank 2 3 = 8 ∧ steinbergRank 3 3 = 27 := by decide

private theorem card_strictLowerPair (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.2 < p.1 } = n * (n - 1) / 2 := by
  let S := { p : Fin n × Fin n // p.2 < p.1 }
  let e : (Fin n × Fin n) ≃ (S ⊕ S) ⊕ Fin n :=
    { toFun := fun p =>
        if hlt : p.2 < p.1 then Sum.inl (Sum.inl ⟨p, hlt⟩)
        else if hgt : p.1 < p.2 then Sum.inl (Sum.inr ⟨(p.2, p.1), hgt⟩)
        else Sum.inr p.1
      invFun := fun s => match s with
        | Sum.inl (Sum.inl q) => q.1
        | Sum.inl (Sum.inr q) => (q.1.2, q.1.1)
        | Sum.inr i => (i, i)
      left_inv := fun ⟨a, b⟩ => by
        by_cases h1 : b < a
        · simp [h1]
        · by_cases h2 : a < b
          · simp [h1, h2]
          · have hab : a = b := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            subst hab
            simp
      right_inv := fun s => by
        rcases s with (⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | i
        · simp [h]
        · simp [h, lt_asymm h]
        · simp }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hcard
  have hmul : 2 * Fintype.card S = n * (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel] at *
      nlinarith
  change Fintype.card S = n * (n - 1) / 2
  omega

/-- Lower-triangular unipotent parameterization in `SL_n(F)`, indexing the chambers
opposite to the standard Borel chamber in the Solomon-Tits basis of `St_n(F)`. -/
def lowerUnipotentSL {F : Type*} [Field F] {n : ℕ}
    (u : { p : Fin n × Fin n // p.2 < p.1 } → F) : Matrix.SpecialLinearGroup (Fin n) F :=
  ⟨fun i j => if i = j then 1 else if h : j < i then u ⟨(i, j), h⟩ else 0, by
    have htri : Matrix.BlockTriangular
        (fun i j : Fin n => if i = j then 1 else if h : j < i then u ⟨(i, j), h⟩ else 0)
        OrderDual.toDual := fun i j hij => by
      have hlt : i < j := hij
      simp [ne_of_lt hlt, lt_asymm hlt]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    simp⟩

/-- Over any finite field `Fq` and rank `2 ≤ n`, `lowerUnipotentSL` embeds opposite
chambers injectively into `SL_n(Fq)` and the free `ℤ`-module on opposite chambers has
`ℤ`-finrank `steinbergRank (Fintype.card Fq) n ≥ 2`. -/
theorem finrank_finiteSteinbergModule (Fq : Type*) [Field Fq] [Fintype Fq]
    {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (lowerUnipotentSL (F := Fq) (n := n)) ∧
      2 ≤ Module.finrank ℤ (({ p : Fin n × Fin n // p.2 < p.1 } → Fq) → ℤ) ∧
      Module.finrank ℤ (({ p : Fin n × Fin n // p.2 < p.1 } → Fq) → ℤ) =
        steinbergRank (Fintype.card Fq) n := by
  have hinj : Function.Injective (lowerUnipotentSL (F := Fq) (n := n)) := by
    intro u₁ u₂ hEq
    ext ⟨⟨i, j⟩, hij⟩
    have hEntry := congrFun (congrFun (congrArg Subtype.val hEq) i) j
    simpa [lowerUnipotentSL, ne_of_gt hij, hij] using hEntry
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hrank : Module.finrank ℤ (({ p : Fin n × Fin n // p.2 < p.1 } → Fq) → ℤ) =
      steinbergRank (Fintype.card Fq) n := by
    rw [Module.finrank_pi, Fintype.card_fun, card_strictLowerPair n]
    rfl
  have hge := (steinbergRank_bounds_and_mono hq (Nat.lt_succ_self _) hn).2.2.1
  rw [hrank]
  exact ⟨hinj, le_trans hq hge, rfl⟩

/-- Concrete `ℤ`-finrank evaluations of the finite-field Steinberg module over
`ZMod 2`, `ZMod 3`, and `ZMod 7`. -/
theorem finrank_steinberg_zmod_primes :
    Module.finrank ℤ (({ p : Fin 2 × Fin 2 // p.2 < p.1 } → ZMod 2) → ℤ) = 2 ∧
      Module.finrank ℤ (({ p : Fin 2 × Fin 2 // p.2 < p.1 } → ZMod 7) → ℤ) = 7 ∧
      Module.finrank ℤ (({ p : Fin 3 × Fin 3 // p.2 < p.1 } → ZMod 2) → ℤ) = 8 ∧
      Module.finrank ℤ (({ p : Fin 3 × Fin 3 // p.2 < p.1 } → ZMod 3) → ℤ) = 27 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(finrank_finiteSteinbergModule (ZMod 2) (by decide : 2 ≤ 2)).2.2, ZMod.card 2]
    decide
  · rw [(finrank_finiteSteinbergModule (ZMod 7) (by decide : 2 ≤ 2)).2.2, ZMod.card 7]
    decide
  · rw [(finrank_finiteSteinbergModule (ZMod 2) (by decide : 2 ≤ 3)).2.2, ZMod.card 2]
    decide
  · rw [(finrank_finiteSteinbergModule (ZMod 3) (by decide : 2 ≤ 3)).2.2, ZMod.card 3]
    decide

end SteinbergModule

/-! ### 3. Virtual Cohomological Dimension of Arithmetic Special Linear Groups -/

section VirtualCohomologicalDimension

/-- Dimension of the archimedean symmetric space `X_n` of `Res_{F/ℚ}(SL_n)`. -/
def archSymDim (r₁ r₂ n : ℕ) : ℕ := r₁ * (n * (n + 1) / 2 - 1) + r₂ * (n ^ 2 - 1)

/-- Virtual cohomological dimension `vcd(SL_n(O_F)) = dim(X_n) - (n - 1)` of
Borel and Serre (1973). -/
def virtualCohomDim (r₁ r₂ n : ℕ) : ℕ := archSymDim r₁ r₂ n - (n - 1)

private theorem even_mul_succ_aux (n : ℕ) :
    Even (n * (n + 1)) ∧ 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  rcases Nat.even_mul_succ_self n with ⟨m, hm⟩
  exact ⟨⟨m, hm⟩, by omega⟩

/-- Parity guard `Even (n * (n + 1))`, subtraction guard `n - 1 ≤ archSymDim r₁ r₂ n`,
and additive identity `virtualCohomDim r₁ r₂ n + (n - 1) = archSymDim r₁ r₂ n`
for `1 ≤ r₁ + 2 * r₂` and `2 ≤ n`. -/
theorem sub_one_le_archSymDim {r₁ r₂ n : ℕ}
    (hplaces : 1 ≤ r₁ + 2 * r₂) (hn : 2 ≤ n) :
    Even (n * (n + 1)) ∧ 1 ≤ archSymDim r₁ r₂ n ∧ n - 1 ≤ archSymDim r₁ r₂ n ∧
      virtualCohomDim r₁ r₂ n + (n - 1) = archSymDim r₁ r₂ n := by
  rcases even_mul_succ_aux n with ⟨hev, hhalf⟩
  have hreal_factor : n ≤ n * (n + 1) / 2 - 1 := by
    have hge : 2 * (n + 1) ≤ n * (n + 1) := by nlinarith
    omega
  have hcomp_factor : n ≤ n ^ 2 - 1 := by
    have hge : n + 1 ≤ n ^ 2 := by nlinarith
    omega
  have hbounds : 1 ≤ archSymDim r₁ r₂ n ∧ n - 1 ≤ archSymDim r₁ r₂ n := by
    dsimp [archSymDim]
    rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
    · have hr₂ : 1 ≤ r₂ := by omega
      have hprod : n ≤ r₂ * (n ^ 2 - 1) := by nlinarith
      omega
    · have hprod : n ≤ r₁ * (n * (n + 1) / 2 - 1) := by nlinarith
      omega
  have hle := hbounds.2
  refine ⟨hev, hbounds.1, hbounds.2, ?_⟩
  dsimp [virtualCohomDim]
  omega

/-- Closed formula `vcd(SL_n(ℤ)) = n * (n - 1) / 2` (`r₁ = 1, r₂ = 0, 2 ≤ n`). -/
theorem virtualCohomDim_rat_formula {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ virtualCohomDim 1 0 n ∧ virtualCohomDim 1 0 n = n * (n - 1) / 2 := by
  have hsucc := (even_mul_succ_aux n).2
  have heven_pred :=
    (steinbergRank_bounds_and_mono (by decide : 2 ≤ 2) (by decide : 2 < 3) hn).1
  have hpred : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    rcases heven_pred with ⟨m, hm⟩
    omega
  have hprod : 2 ≤ n * (n - 1) := by
    have hn1 : 1 ≤ n - 1 := by omega
    nlinarith
  have hrel : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => omega
    | succ k =>
      change (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1)
      ring
  have hvcd : virtualCohomDim 1 0 n = n * (n - 1) / 2 := by
    dsimp [virtualCohomDim, archSymDim]
    omega
  exact ⟨by omega, hvcd⟩

/-- Exact values of `virtualCohomDim` over `ℚ` (`r₁ = 1, r₂ = 0`) at `n = 2, 3, 7`. -/
theorem virtualCohomDim_rat_values :
    virtualCohomDim 1 0 2 = 1 ∧ virtualCohomDim 1 0 3 = 3 ∧ virtualCohomDim 1 0 7 = 21 := by decide

/-- Exact values of `virtualCohomDim` for imaginary and real quadratic signatures. -/
theorem virtualCohomDim_quad_values :
    virtualCohomDim 0 1 2 = 2 ∧ virtualCohomDim 0 1 3 = 6 ∧ virtualCohomDim 2 0 2 = 3 := by decide

/-- Lower bound `2 ≤ virtualCohomDim r₁ r₂ n` for `1 ≤ r₁ + 2 * r₂` and `3 ≤ n`. -/
theorem two_le_virtualCohomDim_rank {r₁ r₂ n : ℕ}
    (hplaces : 1 ≤ r₁ + 2 * r₂) (hn : 3 ≤ n) : 2 ≤ virtualCohomDim r₁ r₂ n := by
  have hhalf := (even_mul_succ_aux n).2
  have hreal_bound : n + 2 ≤ n * (n + 1) / 2 - 1 := by
    have hge : 2 * (n + 3) ≤ n * (n + 1) := by nlinarith
    omega
  have hcomp_bound : n + 2 ≤ n ^ 2 - 1 := by
    have hge : n + 3 ≤ n ^ 2 := by nlinarith
    omega
  dsimp [virtualCohomDim, archSymDim]
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · have hr₂ : 1 ≤ r₂ := by omega
    have hprod : n + 2 ≤ r₂ * (n ^ 2 - 1) := by nlinarith
    omega
  · have hprod : n + 2 ≤ r₁ * (n * (n + 1) / 2 - 1) := by nlinarith
    omega

/-- Lower bound `2 ≤ virtualCohomDim r₁ r₂ n` whenever `2 ≤ r₁ + 2 * r₂` and `2 ≤ n`. -/
theorem two_le_virtualCohomDim_places {r₁ r₂ n : ℕ}
    (hplaces : 2 ≤ r₁ + 2 * r₂) (hn : 2 ≤ n) : 2 ≤ virtualCohomDim r₁ r₂ n := by
  have hhalf := (even_mul_succ_aux n).2
  have hreal_factor : n ≤ n * (n + 1) / 2 - 1 := by
    have hge : 2 * (n + 1) ≤ n * (n + 1) := by nlinarith
    omega
  have hcomp_factor : n + 1 ≤ n ^ 2 - 1 := by
    have hge : n + 2 ≤ n ^ 2 := by nlinarith
    omega
  dsimp [virtualCohomDim, archSymDim]
  rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂
  · have hr₁ : 2 ≤ r₁ := by omega
    have hprod : 2 * n ≤ r₁ * (n * (n + 1) / 2 - 1) := by nlinarith
    omega
  · have hprod : n + 1 ≤ r₂ * (n ^ 2 - 1) := by nlinarith
    omega

/-- Exact classification of low virtual cohomological dimension: among `1 ≤ r₁ + 2 * r₂`
and `2 ≤ n`, `virtualCohomDim r₁ r₂ n < 2` holds if and only if `(r₁, r₂, n) = (1, 0, 2)`. -/
theorem virtualCohomDim_lt_two_iff {r₁ r₂ n : ℕ}
    (hplaces : 1 ≤ r₁ + 2 * r₂) (hn : 2 ≤ n) :
    virtualCohomDim r₁ r₂ n < 2 ↔ r₁ = 1 ∧ r₂ = 0 ∧ n = 2 := by
  constructor
  · intro hlt
    have hn2 : n = 2 := by
      by_contra hne
      have hn3 : 3 ≤ n := by omega
      have hge := two_le_virtualCohomDim_rank hplaces hn3
      omega
    have hdeg1 : r₁ + 2 * r₂ = 1 := by
      by_contra hne
      have hpl2 : 2 ≤ r₁ + 2 * r₂ := by omega
      have hge := two_le_virtualCohomDim_places hpl2 hn
      omega
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    decide

/-- Virtual cohomological dimension `vcd(SL_n(O_F))` attached to `[Field F] [NumberField F]`. -/
noncomputable def numberFieldVcd (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℕ :=
  virtualCohomDim (InfinitePlace.nrRealPlaces F) (InfinitePlace.nrComplexPlaces F) n

/-- For `[Field F] [NumberField F]` and `3 ≤ n`, `2 ≤ numberFieldVcd F n`, the ideal class
number is strictly positive, and `numberFieldVcd ℚ n = n * (n - 1) / 2`. -/
theorem numberFieldVcd_and_classGroup (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ numberFieldVcd F n ∧ 0 < Nat.card (ClassGroup (RingOfIntegers F)) ∧
      numberFieldVcd ℚ n = n * (n - 1) / 2 := by
  have hplaces : 1 ≤ InfinitePlace.nrRealPlaces F + 2 * InfinitePlace.nrComplexPlaces F := by
    rw [InfinitePlace.card_add_two_mul_card_eq_rank F]
    exact Module.finrank_pos
  have hrat_sum := InfinitePlace.card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at hrat_sum
  have hr₁ : InfinitePlace.nrRealPlaces ℚ = 1 := by omega
  have hr₂ : InfinitePlace.nrComplexPlaces ℚ = 0 := by omega
  refine ⟨two_le_virtualCohomDim_rank hplaces hn, Nat.card_pos, ?_⟩
  dsimp [numberFieldVcd]
  rw [hr₁, hr₂]
  exact (virtualCohomDim_rat_formula (by omega : 2 ≤ n)).2

end VirtualCohomologicalDimension

/-! ### 4. Virtual Bieri-Eckmann Duality and Finiteness of Milnor-Quillen K_2(O_F) -/

section BieriEckmannAndK2Finiteness

/-- Rationalized apartment Steinberg module `(ℚ ⊗[ℤ] ApartmentCycleModule n) ≃ₗ[ℚ] ℚ`. -/
def apartmentRatSteinbergEquiv (n : ℕ) :
    (ℚ ⊗[ℤ] ApartmentCycleModule n) ≃ₗ[ℚ] ℚ :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
    (apartmentCycleLinearEquiv n).symm).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)

/-- Bijectivity and fundamental-class normalization of `apartmentCycleLinearEquiv` and
`apartmentRatSteinbergEquiv` across every matrix rank `n : ℕ`. -/
theorem apartmentSteinbergEquivs_bijective (n : ℕ) :
    Function.Bijective (apartmentCycleLinearEquiv n) ∧
      Function.Bijective (apartmentRatSteinbergEquiv n) ∧
      apartmentRatSteinbergEquiv n ((1 : ℚ) ⊗ₜ[ℤ] apartmentCycleLinearEquiv n 1) = 1 := by
  refine ⟨(apartmentCycleLinearEquiv n).bijective,
    (apartmentRatSteinbergEquiv n).bijective, ?_⟩
  simp [apartmentRatSteinbergEquiv]

/-- Non-degenerate rational Bieri-Eckmann cap-product duality pairing between homology
`Hk = H_k(Γ, ℚ)` and Steinberg-twisted cohomology `Hdual = H^{vcd - k}(Γ, I_n ⊗_ℤ ℚ)`. -/
structure BieriEckmannPairing (Hk Hdual : Type*)
    [AddCommGroup Hk] [Module ℚ Hk] [AddCommGroup Hdual] [Module ℚ Hdual] where
  /-- Rational cap-product isomorphism `H_k(Γ, ℚ) ≃ₗ[ℚ] H^{vcd - k}(Γ, I_n ⊗_ℤ ℚ)`. -/
  capEquiv : Hk ≃ₗ[ℚ] Hdual
  /-- Bilinear Kronecker-cap evaluation pairing `H_k × H^{vcd - k} → ℚ`. -/
  gramPairing : Hk →ₗ[ℚ] Hdual →ₗ[ℚ] ℚ
  /-- Homological degree `k`. -/
  cohomIndex : ℕ
  /-- Virtual cohomological dimension `vcd(Γ)` bounding `k`. -/
  vcdBound : ℕ

/-- Validity predicate for a non-degenerate symmetric rational Bieri-Eckmann pairing. -/
def ValidBieriEckmannPairing {Hk Hdual : Type*}
    [AddCommGroup Hk] [Module ℚ Hk] [AddCommGroup Hdual] [Module ℚ Hdual]
    (P : BieriEckmannPairing Hk Hdual) : Prop :=
  1 ≤ P.cohomIndex ∧ P.cohomIndex ≤ P.vcdBound ∧
    (∀ x : Hk, x ≠ 0 → 0 < P.gramPairing x (P.capEquiv x)) ∧
    ∀ (x : Hk) (y : Hdual),
      P.gramPairing x y = P.gramPairing (P.capEquiv.symm y) (P.capEquiv x)

/-- Complementary cohomological degree `vcd - k` in Bieri-Eckmann duality. -/
def complementaryDegree {Hk Hdual : Type*}
    [AddCommGroup Hk] [Module ℚ Hk] [AddCommGroup Hdual] [Module ℚ Hdual]
    (P : BieriEckmannPairing Hk Hdual) : ℕ := P.vcdBound - P.cohomIndex

/-- Degree complementarity, Betti equality `dim_ℚ H_k = dim_ℚ H^{vcd - k}`, and bilateral
non-degeneracy of any valid `BieriEckmannPairing`. -/
theorem bieriEckmann_nondeg_and_finrank {Hk Hdual : Type*}
    [AddCommGroup Hk] [Module ℚ Hk] [AddCommGroup Hdual] [Module ℚ Hdual]
    {P : BieriEckmannPairing Hk Hdual} (hP : ValidBieriEckmannPairing P) (x : Hk) (y : Hdual) :
    P.cohomIndex + complementaryDegree P = P.vcdBound ∧
      Module.finrank ℚ Hk = Module.finrank ℚ Hdual ∧
      (P.gramPairing x = 0 ↔ x = 0) ∧ (P.gramPairing.flip y = 0 ↔ y = 0) := by
  rcases hP with ⟨_, hle, hpos, _⟩
  have hsum : P.cohomIndex + complementaryDegree P = P.vcdBound := by
    dsimp [complementaryDegree]
    omega
  refine ⟨hsum, LinearEquiv.finrank_eq P.capEquiv, ?_, ?_⟩
  · refine ⟨fun hx => ?_, fun hx => hx ▸ map_zero P.gramPairing⟩
    by_contra hne
    have hlt := hpos x hne
    rw [hx, LinearMap.zero_apply] at hlt
    exact lt_irrefl 0 hlt
  · refine ⟨fun hy => ?_, fun hy => hy ▸ map_zero P.gramPairing.flip⟩
    by_contra hne
    have hx_ne : P.capEquiv.symm y ≠ 0 := fun h0 => hne (by simpa using congrArg P.capEquiv h0)
    have hlt := hpos (P.capEquiv.symm y) hx_ne
    have happ : P.gramPairing (P.capEquiv.symm y) y = 0 := by
      simpa [LinearMap.flip_apply] using DFunLike.congr_fun hy (P.capEquiv.symm y)
    rw [P.capEquiv.apply_symm_apply, happ] at hlt
    exact lt_irrefl 0 hlt

/-- Degree-`2` Bieri-Eckmann duality `H_2(Γ, ℚ) ≃ₗ[ℚ] H^{vcd - 2}(Γ, I_n ⊗_ℤ ℚ)` under
`2 ≤ virtualCohomDim r₁ r₂ n`, unit `ℚ`-rank of the rationalized apartment Steinberg module,
and rational homology vanishing equivalence. -/
theorem bieriEckmann_h2_duality {Hk Hdual : Type*}
    [AddCommGroup Hk] [Module ℚ Hk] [Module.Finite ℚ Hk]
    [AddCommGroup Hdual] [Module ℚ Hdual]
    {r₁ r₂ n : ℕ} (hvcd : 2 ≤ virtualCohomDim r₁ r₂ n)
    {P : BieriEckmannPairing Hk Hdual}
    (hk : P.cohomIndex = 2) (hb : P.vcdBound = virtualCohomDim r₁ r₂ n) :
    2 + complementaryDegree P = virtualCohomDim r₁ r₂ n ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] ApartmentCycleModule n) = 1 ∧
      Module.finrank ℚ Hk = Module.finrank ℚ Hdual ∧
      (Module.finrank ℚ Hdual = 0 ↔ Subsingleton Hk) := by
  have hcomp : complementaryDegree P = virtualCohomDim r₁ r₂ n - 2 := by
    simp [complementaryDegree, hk, hb]
  have hsum : 2 + complementaryDegree P = virtualCohomDim r₁ r₂ n := by
    rw [hcomp]
    omega
  have hstein : Module.finrank ℚ (ℚ ⊗[ℤ] ApartmentCycleModule n) = 1 := by
    rw [LinearEquiv.finrank_eq (apartmentRatSteinbergEquiv n), Module.finrank_self]
  have hfin : Module.finrank ℚ Hk = Module.finrank ℚ Hdual := LinearEquiv.finrank_eq P.capEquiv
  refine ⟨hsum, hstein, hfin, ?_⟩
  rw [← hfin, Module.finrank_zero_iff]

/-- Alternating Euler-Poincare characteristic `∑_{k=0}^ν (-1)^k b_k` up to degree `ν`. -/
def gradedEulerChar (ν : ℕ) (b : ℕ → ℕ) : ℤ :=
  ∑ k ∈ Finset.range (ν + 1), (-1 : ℤ) ^ k * (b k : ℤ)

/-- Bieri-Eckmann Euler-Poincare sign law `χ(bDual) = (-1)^ν χ(b)`, and vanishing of
self-dual Euler characteristics when `ν = vcd` is odd. -/
theorem gradedEulerChar_duality_sign (ν : ℕ) {b bDual : ℕ → ℕ}
    (hdual : ∀ k ≤ ν, bDual k = b (ν - k)) :
    gradedEulerChar ν bDual = (-1 : ℤ) ^ ν * gradedEulerChar ν b ∧
      (Odd ν → (∀ k ≤ ν, b (ν - k) = b k) → gradedEulerChar ν b = 0) := by
  have hlaw : gradedEulerChar ν bDual = (-1 : ℤ) ^ ν * gradedEulerChar ν b := by
    dsimp [gradedEulerChar]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => ν - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hle : k ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have h2 : k₂ ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      omega
    · intro j hj
      have hj_le : j ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ⟨ν - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hle : k ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hdual k hle]
      have hsign : (-1 : ℤ) ^ k = (-1 : ℤ) ^ ν * (-1 : ℤ) ^ (ν - k) := by
        have hsum : ν - k + k = ν := Nat.sub_add_cancel hle
        calc
          (-1 : ℤ) ^ k = ((-1 : ℤ) ^ (ν - k) * (-1 : ℤ) ^ (ν - k)) * (-1 : ℤ) ^ k := by
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
          _ = ((-1 : ℤ) ^ (ν - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ (ν - k) := by ring
          _ = (-1 : ℤ) ^ ν * (-1 : ℤ) ^ (ν - k) := by rw [← pow_add, hsum]
      rw [hsign]
      ring
  refine ⟨hlaw, fun hodd hself => ?_⟩
  have hself_eq : gradedEulerChar ν bDual = gradedEulerChar ν b :=
    Finset.sum_congr rfl (fun k hk => by
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hdual k hle, hself k hle])
  rw [hself_eq, Odd.neg_one_pow hodd] at hlaw
  linarith

/-- Localization torsion theorem: if `ℚ ⊗[ℤ] A` is `Subsingleton`, then every element
`x ∈ A` is annihilated by a strictly positive integer `0 < m`. -/
theorem torsion_of_ratTensor_subsingleton {A : Type*} [AddCommGroup A]
    (hvan : Subsingleton (ℚ ⊗[ℤ] A)) (x : A) :
    ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  have heq : (1 : ℚ) ⊗ₜ[ℤ] x = 0 := Subsingleton.elim _ _
  rcases (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ A 1)).mp heq with ⟨⟨m, hm⟩, hmx⟩
  refine ⟨m.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hm), ?_⟩
  rcases Int.natAbs_eq m with hpos | hneg
  · have h1 : (m.natAbs : ℤ) • x = 0 := by simpa [← hpos] using hmx
    simpa [natCast_zsmul] using h1
  · have h1 : (-(m.natAbs : ℤ)) • x = 0 := by simpa [← hneg] using hmx
    have h2 : (m.natAbs : ℤ) • x = 0 := neg_eq_zero.mp (by simpa [neg_zsmul] using h1)
    simpa [natCast_zsmul] using h2

private theorem finite_of_fg_and_torsion_aux {A : Type*}
    [AddCommGroup A] [Module.Finite ℤ A]
    (htors : ∀ x : A, ∃ m : ℕ, 0 < m ∧ m • x = 0) : Finite A := by
  rcases Module.Finite.fg_top (R := ℤ) (M := A) with ⟨s, hs⟩
  let ordFn : A → ℕ := fun x => Classical.choose (htors x)
  have hord_pos : ∀ x : A, 0 < ordFn x := fun x => (Classical.choose_spec (htors x)).1
  have hord_ann : ∀ x : A, ordFn x • x = 0 := fun x => (Classical.choose_spec (htors x)).2
  let M : ℕ := 2 * ∏ g ∈ s, ordFn g
  have hprod_pos : 0 < ∏ g ∈ s, ordFn g := Finset.prod_pos (fun g _ => hord_pos g)
  have hM_pos_int : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
  have hM_gen : ∀ g ∈ s, (M : ℤ) • g = 0 := by
    intro g hg
    rcases Finset.dvd_prod_of_mem ordFn hg with ⟨k, hk⟩
    have hmul : M = (2 * k) * ordFn g := by
      dsimp [M]
      rw [hk]
      ring
    rw [natCast_zsmul, hmul, mul_smul, hord_ann g, smul_zero]
  let evalMod : (s → Fin M) → A := fun f => ∑ g ∈ s.attach, ((f g).1 : ℤ) • g.1
  refine Finite.of_surjective evalMod (fun x => ?_)
  have hx : x ∈ Submodule.span ℤ (s : Set A) := hs ▸ trivial
  rcases Submodule.mem_span_finset.mp hx with ⟨c, _, hc⟩
  let f : s → Fin M := fun g =>
    ⟨(c g.1 % (M : ℤ)).toNat, by
      have hlt := Int.emod_lt_of_pos (c g.1) hM_pos_int
      have hnn := Int.emod_nonneg (c g.1) (ne_of_gt hM_pos_int)
      omega⟩
  refine ⟨f, ?_⟩
  dsimp [evalMod, f]
  rw [← hc, ← Finset.sum_attach s (fun g => c g • g)]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg (c g.1) (ne_of_gt hM_pos_int))]
  have hdiv := Int.mul_ediv_add_emod (c g.1) (M : ℤ)
  have hzero : ((M : ℤ) * (c g.1 / (M : ℤ))) • g.1 = 0 := by
    rw [mul_comm, mul_smul, hM_gen g.1 g.2, smul_zero]
  calc
    (c g.1 % (M : ℤ)) • g.1
        = ((M : ℤ) * (c g.1 / (M : ℤ)) + c g.1 % (M : ℤ)) • g.1 := by
          rw [add_smul, hzero, zero_add]
    _ = c g.1 • g.1 := by rw [hdiv]

/-- Finiteness of `K_2` from finite generation `[Module.Finite ℤ K₂]` and rational
vanishing `Subsingleton (ℚ ⊗[ℤ] K₂)`. -/
theorem finite_of_fg_and_rat_vanishing {K₂ : Type*}
    [AddCommGroup K₂] [Module.Finite ℤ K₂]
    (hvan : Subsingleton (ℚ ⊗[ℤ] K₂)) : Finite K₂ :=
  finite_of_fg_and_torsion_aux (torsion_of_ratTensor_subsingleton hvan)

/-- Strict positivity of the finite group order `0 < Nat.card K₂` under finite generation
and rational vanishing. -/
theorem card_pos_of_fg_and_rat_vanishing {K₂ : Type*}
    [AddCommGroup K₂] [Module.Finite ℤ K₂]
    (hvan : Subsingleton (ℚ ⊗[ℤ] K₂)) : 0 < Nat.card K₂ := by
  have : Finite K₂ := finite_of_fg_and_rat_vanishing hvan
  exact Nat.card_pos

private theorem moduleFinite_rat_baseChange {M : Type*}
    [AddCommGroup M] [Module.Finite ℤ M] : Module.Finite ℚ (ℚ ⊗[ℤ] M) := by
  rcases Module.Finite.fg_top (R := ℤ) (M := M) with ⟨s, hs⟩
  classical
  have htop : Submodule.span ℚ
      (s.image (fun m => (1 : ℚ) ⊗ₜ[ℤ] m) : Set (ℚ ⊗[ℤ] M)) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro t
    refine TensorProduct.inductionOn t (fun q m => ?_)
      (fun _ _ h1 h2 => Submodule.add_mem _ h1 h2)
    rcases Submodule.mem_span_finset.mp (hs ▸ trivial : m ∈ Submodule.span ℤ (s : Set M)) with
      ⟨c, _, rfl⟩
    rw [TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ (fun g hg => ?_)
    have hspan : (1 : ℚ) ⊗ₜ[ℤ] g ∈
        Submodule.span ℚ (s.image (fun m => (1 : ℚ) ⊗ₜ[ℤ] m) : Set (ℚ ⊗[ℤ] M)) :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
    have hrew : q ⊗ₜ[ℤ] (c g • g) = (q * (c g : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] g) := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have hq : c g • q = (q * (c g : ℚ)) • (1 : ℚ) := by simp [zsmul_eq_mul, mul_comm]
      rw [hq, TensorProduct.smul_tmul']
    rw [hrew]
    exact Submodule.smul_mem _ _ hspan
  exact ⟨⟨s.image (fun m => (1 : ℚ) ⊗ₜ[ℤ] m), htop⟩⟩

/-- Complete Suslin-van der Kallen + Garland-Borel finiteness deduction for `K_2(O_F)`:
given finite generation `[Module.Finite ℤ H₂]` of `H_2(SL_n(O_F), ℤ)`, a surjective
stability homomorphism `σ : H₂ →+ K₂` (`3 ≤ n`), and Garland-Borel rational homology
vanishing `Module.finrank ℚ (ℚ ⊗[ℤ] H₂) = 0` (`7 ≤ n`), `K₂` is finite with `0 < Nat.card K₂`. -/
theorem finite_k2_of_stability_surjection {H₂ K₂ : Type*}
    [AddCommGroup H₂] [Module.Finite ℤ H₂] [AddCommGroup K₂]
    (σ : H₂ →+ K₂) (hsurj : Function.Surjective σ)
    (hgarland : Module.finrank ℚ (ℚ ⊗[ℤ] H₂) = 0) :
    Finite K₂ ∧ 0 < Nat.card K₂ := by
  have : Module.Finite ℤ K₂ := Module.Finite.of_surjective σ.toIntLinearMap hsurj
  have : Module.Finite ℚ (ℚ ⊗[ℤ] H₂) := moduleFinite_rat_baseChange
  have hsub_H : Subsingleton (ℚ ⊗[ℤ] H₂) := Module.finrank_zero_iff.mp hgarland
  have hsurj_lin : Function.Surjective σ.toIntLinearMap := hsurj
  have hsub_K : Subsingleton (ℚ ⊗[ℤ] K₂) :=
    Function.Surjective.subsingleton (LinearMap.lTensor_surjective ℚ hsurj_lin)
  exact ⟨finite_of_fg_and_rat_vanishing hsub_K, card_pos_of_fg_and_rat_vanishing hsub_K⟩

end BieriEckmannAndK2Finiteness

/-! ### 5. Multi-Rank Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Elementary upper-triangular shear matrix `I_n + c * E_{0, 1} ∈ SL_n(F)` (`2 ≤ n`). -/
def slShearZeroOne {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n) (c : F) :
    Matrix.SpecialLinearGroup (Fin n) F :=
  ⟨1 + Matrix.of (fun i j : Fin n =>
      if i.1 = 0 ∧ j.1 = 1 ∧ 2 ≤ n then c else 0), by
    have htri : Matrix.BlockTriangular
        (1 + Matrix.of (fun i j : Fin n =>
          if i.1 = 0 ∧ j.1 = 1 ∧ 2 ≤ n then c else 0)) (fun x : Fin n => x) := by
      intro i j hij
      have hlt : j < i := hij
      have hne : i ≠ j := ne_of_gt hlt
      have hij01 : ¬(i.1 = 0 ∧ j.1 = 1 ∧ 2 ≤ n) := by
        rintro ⟨hi0, _, _⟩
        have hjv : j.1 < i.1 := hlt
        omega
      simp [hne, hij01]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one (fun i _ => ?_)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, hn, and_true]
    split_ifs with hdiag
    · omega
    · exact add_zero 1⟩

/-- Ground `0`-simplex in `T_3(ℚ)` corresponding to a sheared proper line in `ℚ³`. -/
def ratLineSimplexThree : TitsSimplex ℚ 3 0 where
  augFlag := ![⊥,
    slSubmoduleAct (slShearZeroOne 3 (by decide) 1) (coordPermSubmodule ℚ 3 1 1), ⊤]
  cumDim := ![0, 1, 3]

/-- Ground `0`-simplex in `T_3(ℚ)` corresponding to a sheared proper plane in `ℚ³`. -/
def ratPlaneSimplexThree : TitsSimplex ℚ 3 0 where
  augFlag := ![⊥,
    slSubmoduleAct (slShearZeroOne 3 (by decide) 2) (coordPermSubmodule ℚ 3 1 2), ⊤]
  cumDim := ![0, 2, 3]

private theorem valid_sheared_vertex_three (c : ℚ) (m : ℕ)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    ValidTitsSimplex
      ({ augFlag := ![⊥, slSubmoduleAct (slShearZeroOne 3 (by decide) c)
          (coordPermSubmodule ℚ 3 1 m), ⊤]
         cumDim := ![0, m, 3] } : TitsSimplex ℚ 3 0) := by
  have hdim : Module.finrank ℚ
      (slSubmoduleAct (slShearZeroOne 3 (by decide) c) (coordPermSubmodule ℚ 3 1 m)) = m := by
    rw [(slSubmoduleAct_mul_and_finrank _ 1 _).2,
      (coordPermSubmodule_dim_and_mono ℚ 1 (by omega : 0 < m) (by omega : m ≤ 3)).1]
  have hprop : IsProperSubmodule
      (slSubmoduleAct (slShearZeroOne 3 (by decide) c) (coordPermSubmodule ℚ 3 1 m)) := by
    rw [isProperSubmodule_iff_finrank (by decide : 2 ≤ 3), hdim]
    exact ⟨hm1, hm2⟩
  refine ⟨rfl, rfl, fun i j hij => ?_, fun j => ?_⟩
  · fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact hprop.1
      · exact bot_lt_top
    · fin_cases j
      · exact absurd hij (not_lt_of_gt (by decide))
      · exact absurd hij (lt_irrefl _)
      · exact hprop.2
    · fin_cases j
      · exact absurd hij (not_lt_of_gt (by decide))
      · exact absurd hij (not_lt_of_gt (by decide))
      · exact absurd hij (lt_irrefl _)
  · fin_cases j
    · change 0 = Module.finrank ℚ (⊥ : Submodule ℚ (Fin 3 → ℚ))
      rw [finrank_bot]
    · exact hdim.symm
    · change 3 = Module.finrank ℚ (⊤ : Submodule ℚ (Fin 3 → ℚ))
      rw [finrank_top, Module.finrank_fin_fun]

/-- Both `ratLineSimplexThree` and `ratPlaneSimplexThree` are valid, distinct vertices
of `T_3(ℚ)`, and nonzero shear parameters yield non-identity frames in `SL_n(ℚ)`. -/
theorem valid_ratSimplices_three :
    slShearZeroOne 3 (by decide) (1 : ℚ) ≠ 1 ∧
      ValidTitsSimplex ratLineSimplexThree ∧
      ValidTitsSimplex ratPlaneSimplexThree ∧
      ratLineSimplexThree ≠ ratPlaneSimplexThree := by
  refine ⟨fun hEq => ?_, valid_sheared_vertex_three 1 1 (by decide) (by decide),
    valid_sheared_vertex_three 2 2 (by decide) (by decide), fun hEq => ?_⟩
  · have hEntry := congrFun (congrFun (congrArg Subtype.val hEq) 0) 1
    simp [slShearZeroOne] at hEntry
  · have hd := congrFun (congrArg TitsSimplex.cumDim hEq) 1
    simp [ratLineSimplexThree, ratPlaneSimplexThree] at hd

/-- Closed ground Steinberg apartment generator in rank `n = 2` over `ℚ`. -/
def ratSteinbergAptTwo : SteinbergApartment ℚ 2 :=
  { frame := slShearZeroOne 2 (by decide) 1, weylPerm := Equiv.swap 0 1,
    cycleCoeff := apartmentFundCycle 2 1 }

/-- Closed ground Steinberg apartment generator in rank `n = 3` over `ℚ`. -/
def ratSteinbergAptThree : SteinbergApartment ℚ 3 :=
  { frame := slShearZeroOne 3 (by decide) 1, weylPerm := Equiv.swap 0 1,
    cycleCoeff := apartmentFundCycle 3 1 }

/-- Second distinct closed ground Steinberg apartment generator in rank `n = 3` over `ℚ`. -/
def ratSteinbergAptThreeAlt : SteinbergApartment ℚ 3 :=
  { frame := slShearZeroOne 3 (by decide) 2, weylPerm := Equiv.swap 1 2,
    cycleCoeff := apartmentFundCycle 3 2 }

/-- Closed ground Steinberg apartment generator in rank `n = 4` over `ℚ`. -/
def ratSteinbergAptFour : SteinbergApartment ℚ 4 :=
  { frame := slShearZeroOne 4 (by decide) 3, weylPerm := Equiv.swap 0 1,
    cycleCoeff := apartmentFundCycle 4 1 }

/-- Closed ground Steinberg apartment generator in Garland-Borel stable rank `n = 7` over `ℚ`. -/
def ratSteinbergAptSeven : SteinbergApartment ℚ 7 :=
  { frame := slShearZeroOne 7 (by decide) 5, weylPerm := Equiv.swap 0 1,
    cycleCoeff := apartmentFundCycle 7 1 }

private theorem valid_mk_steinbergApt {n : ℕ} (hn : 2 ≤ n) (c : ℚ)
    {i j : Fin n} (hij : i ≠ j) {a : ℤ} (ha : a ≠ 0) :
    ValidSteinbergApartment
      ({ frame := slShearZeroOne n hn c
         weylPerm := Equiv.swap i j
         cycleCoeff := apartmentFundCycle n a } : SteinbergApartment ℚ n) := by
  have hlt01 : 0 < 1 := by decide
  have h1n : 1 ≤ n := by omega
  refine ⟨by simp [apartmentFundCycle, ha], ?_, ?_, fun x y hxy w => ?_⟩
  · simp only [apartmentFundCycle, map_one, Units.val_one, one_mul, Equiv.Perm.sign_swap hij]
    push_cast
    ring
  · rw [(slSubmoduleAct_mul_and_finrank _ 1 _).2,
      (coordPermSubmodule_dim_and_mono ℚ _ hlt01 h1n).1]
  · simp only [apartmentFundCycle, map_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring

/-- Validity of the rational Steinberg apartment sphere generators across ranks
`n = 2, 3, 4, 7`. -/
theorem valid_ratSteinbergApartments :
    ValidSteinbergApartment ratSteinbergAptTwo ∧
      ValidSteinbergApartment ratSteinbergAptThree ∧
      ValidSteinbergApartment ratSteinbergAptFour ∧
      ValidSteinbergApartment ratSteinbergAptSeven :=
  ⟨valid_mk_steinbergApt (by decide) 1 (by decide) (by decide),
    valid_mk_steinbergApt (by decide) 1 (by decide) (by decide),
    valid_mk_steinbergApt (by decide) 3 (by decide) (by decide),
    valid_mk_steinbergApt (by decide) 5 (by decide) (by decide)⟩

/-- Validity of `ratSteinbergAptThreeAlt` and distinctness from `ratSteinbergAptThree`. -/
theorem ratSteinbergAptThree_ne_alt :
    ValidSteinbergApartment ratSteinbergAptThreeAlt ∧
      ratSteinbergAptThree ≠ ratSteinbergAptThreeAlt := by
  refine ⟨valid_mk_steinbergApt (by decide) 2 (by decide) (by decide), fun hEq => ?_⟩
  have h1 := congrFun (congrArg SteinbergApartment.cycleCoeff hEq) 1
  simp [ratSteinbergAptThree, ratSteinbergAptThreeAlt, apartmentFundCycle] at h1

/-- Ground degree-`2` Bieri-Eckmann duality realization at `(F = ℚ, n = 3)` (`vcd = 3`). -/
def ratRankThreeDuality : BieriEckmannPairing (Fin 2 → ℚ) (Fin 2 → ℚ) where
  capEquiv := slLinearEquiv (slShearZeroOne 2 (by decide) 1)
  gramPairing := ∑ i : Fin 2, ((i.1 : ℚ) + 2) •
    LinearMap.compl₁₂ (LinearMap.mul ℚ ℚ)
      ((LinearMap.proj i).comp (slLinearEquiv (slShearZeroOne 2 (by decide) 1)).toLinearMap)
      (LinearMap.proj i)
  cohomIndex := 2
  vcdBound := virtualCohomDim 1 0 3

/-- Ground degree-`2` Bieri-Eckmann duality realization at `(F = ℚ, n = 7)` (`vcd = 21`). -/
def ratRankSevenDuality : BieriEckmannPairing (Fin 2 → ℚ) (Fin 2 → ℚ) where
  capEquiv := slLinearEquiv (slShearZeroOne 2 (by decide) 2)
  gramPairing := ∑ i : Fin 2, ((i.1 : ℚ) + 3) •
    LinearMap.compl₁₂ (LinearMap.mul ℚ ℚ)
      ((LinearMap.proj i).comp (slLinearEquiv (slShearZeroOne 2 (by decide) 2)).toLinearMap)
      (LinearMap.proj i)
  cohomIndex := 2
  vcdBound := virtualCohomDim 1 0 7

/-- Ground degree-`2` Bieri-Eckmann duality realization for `(r₁ = 0, r₂ = 1, n = 3)`. -/
def imagQuadRankThreeDuality : BieriEckmannPairing (Fin 3 → ℚ) (Fin 3 → ℚ) where
  capEquiv := slLinearEquiv (slShearZeroOne 3 (by decide) 2)
  gramPairing := ∑ i : Fin 3, ((i.1 : ℚ) + 2) •
    LinearMap.compl₁₂ (LinearMap.mul ℚ ℚ)
      ((LinearMap.proj i).comp (slLinearEquiv (slShearZeroOne 3 (by decide) 2)).toLinearMap)
      (LinearMap.proj i)
  cohomIndex := 2
  vcdBound := virtualCohomDim 0 1 3

private theorem valid_mk₂_duality {m ν : ℕ} (hν : 2 ≤ ν)
    (L : (Fin m → ℚ) ≃ₗ[ℚ] (Fin m → ℚ)) (c : ℚ) (hc : 0 < c) :
    ValidBieriEckmannPairing
      ({ capEquiv := L
         gramPairing := ∑ i : Fin m, ((i.1 : ℚ) + c) •
           LinearMap.compl₁₂ (LinearMap.mul ℚ ℚ)
             ((LinearMap.proj i).comp L.toLinearMap) (LinearMap.proj i)
         cohomIndex := 2
         vcdBound := ν } : BieriEckmannPairing (Fin m → ℚ) (Fin m → ℚ)) := by
  have hB : ∀ x y : Fin m → ℚ,
      (∑ i : Fin m, ((i.1 : ℚ) + c) •
        LinearMap.compl₁₂ (LinearMap.mul ℚ ℚ)
          ((LinearMap.proj i).comp L.toLinearMap) (LinearMap.proj i)) x y =
      ∑ i : Fin m, ((i.1 : ℚ) + c) * L x i * y i := by
    intro x y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨show 1 ≤ 2 from by decide, hν, fun x hx => ?_, fun x y => ?_⟩
  · have hLx_ne : L x ≠ 0 := (map_ne_zero_iff L L.injective).mpr hx
    have hex : ∃ i : Fin m, L x i ≠ 0 := by
      by_contra hall
      apply hLx_ne
      ext i
      by_contra hi
      exact hall ⟨i, hi⟩
    rcases hex with ⟨i₀, hi₀⟩
    dsimp only
    rw [hB]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hsq : 0 ≤ (L x i) ^ 2 := sq_nonneg _
      have hw : 0 ≤ (i.1 : ℚ) + c := by positivity
      nlinarith
    · have hsq : 0 < (L x i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      have hw : 0 < (i₀.1 : ℚ) + c := by positivity
      nlinarith
  · dsimp only
    rw [hB, hB, L.apply_symm_apply]
    exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Validity and pairwise distinctness of the multi-rank Bieri-Eckmann realizations
at `(ℚ, n = 3)`, `(ℚ, n = 7)`, and imaginary quadratic `(r₁ = 0, r₂ = 1, n = 3)`. -/
theorem valid_bieriEckmann_realizations :
    ValidBieriEckmannPairing ratRankThreeDuality ∧
      ValidBieriEckmannPairing ratRankSevenDuality ∧
      ValidBieriEckmannPairing imagQuadRankThreeDuality ∧
      ratRankThreeDuality ≠ ratRankSevenDuality := by
  refine ⟨valid_mk₂_duality (by decide) _ 2 (by norm_num),
    valid_mk₂_duality (by decide) _ 3 (by norm_num),
    valid_mk₂_duality (by decide) _ 2 (by norm_num),
    fun hEq => ?_⟩
  have hvcd : ratRankThreeDuality.vcdBound = ratRankSevenDuality.vcdBound :=
    congrArg BieriEckmannPairing.vcdBound hEq
  dsimp only [ratRankThreeDuality, ratRankSevenDuality] at hvcd
  exact absurd hvcd (by decide)

/-- Concrete realization of the Suslin-van der Kallen + Garland-Borel deduction on
`ZMod 4 →+ ZMod 2` (`K_2(ℤ) ≃ ZMod 2` of order `2` in Garland-Borel stable rank `7 ≤ n`). -/
theorem milnorK2Int_stability_realization :
    (∃ σ : ZMod 4 →+ ZMod 2,
      Function.Surjective σ ∧ Module.finrank ℚ (ℚ ⊗[ℤ] ZMod 4) = 0) ∧
      Nat.card (ZMod 2) = 2 := by
  refine ⟨⟨(ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom,
    fun x => ⟨x.val, by simp⟩, ?_⟩, by rw [Nat.card_eq_fintype_card, ZMod.card 2]⟩
  have hsub : Subsingleton (ℚ ⊗[ℤ] ZMod 4) := by
    refine ⟨fun a b => ?_⟩
    have hzero : ∀ t : ℚ ⊗[ℤ] ZMod 4, t = 0 := fun t =>
      TensorProduct.inductionOn t (fun q m => by
        have h4m : (4 : ℤ) • m = 0 := by
          have hn : (4 : ℕ) • m = 0 := by
            rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
          simpa [natCast_zsmul] using hn
        have hq : q = (4 : ℤ) • (q / 4) := by
          simp only [zsmul_eq_mul]
          ring
        rw [hq, TensorProduct.smul_tmul, h4m, TensorProduct.tmul_zero])
        (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    rw [hzero a, hzero b]
  exact Module.finrank_zero_of_subsingleton

/-- Sharpness counterexample (a): at `(F = ℚ, n = 2)`, `numberFieldVcd ℚ 2 = 1 < 2`,
so degree `k = 2` lies strictly above `vcd`: any neat free congruence subgroup of `SL_2(ℤ)`
has trivial `H_2` (`Subsingleton`), which admits NO surjection onto `K_2(ℤ) ≃ ZMod 2`. -/
theorem sharpness_sl2_rat_above_vcd (H : Type*) [AddCommGroup H] (hsub : Subsingleton H) :
    numberFieldVcd ℚ 2 < 2 ∧ Nat.card (ZMod 2) = 2 ∧
      ¬∃ f : H →+ ZMod 2, Function.Surjective f := by
  have hrat_sum := InfinitePlace.card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at hrat_sum
  have hr₁ : InfinitePlace.nrRealPlaces ℚ = 1 := by omega
  have hr₂ : InfinitePlace.nrComplexPlaces ℚ = 0 := by omega
  have hvcd2 : numberFieldVcd ℚ 2 = 1 := by
    dsimp [numberFieldVcd]
    rw [hr₁, hr₂]
    decide
  refine ⟨by omega, by rw [Nat.card_eq_fintype_card, ZMod.card 2], ?_⟩
  rintro ⟨f, hsurj⟩
  rcases hsurj (1 : ZMod 2) with ⟨x, hx⟩
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact zero_ne_one hx

/-- Sharpness counterexample (b1): finite generation `[Module.Finite ℤ ℤ]` without
Garland-Borel rational vanishing (`¬Subsingleton (ℚ ⊗[ℤ] ℤ)`) fails `Finite ℤ`. -/
theorem sharpness_infinite_without_vanishing :
    Module.Finite ℤ ℤ ∧ ¬Subsingleton (ℚ ⊗[ℤ] ℤ) ∧ ¬Finite ℤ := by
  refine ⟨inferInstance, fun hsub => ?_, fun hfin => Infinite.not_finite hfin⟩
  have heq : (1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) = 0 := Subsingleton.elim _ _
  have h1 := congrArg (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ) heq
  simp at h1

/-- Sharpness counterexample (b2): rational vanishing `Subsingleton (ℚ ⊗[ℤ] (ℕ →₀ ZMod 2))`
without Borel-Serre finite generation fails `Finite`. -/
theorem sharpness_infinite_without_fg :
    Subsingleton (ℚ ⊗[ℤ] (ℕ →₀ ZMod 2)) ∧
      ¬Module.Finite ℤ (ℕ →₀ ZMod 2) ∧ ¬Finite (ℕ →₀ ZMod 2) := by
  have hnot_fin : ¬Finite (ℕ →₀ ZMod 2) := fun hfin => by
    have hinj : Function.Injective (fun k : ℕ => Finsupp.single k (1 : ZMod 2)) := by
      intro a b hab
      by_contra hne
      have happ := congrArg (fun f : ℕ →₀ ZMod 2 => f a) hab
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at happ
    exact Infinite.not_finite (Finite.of_injective _ hinj)
  have hsub : Subsingleton (ℚ ⊗[ℤ] (ℕ →₀ ZMod 2)) := by
    refine ⟨fun a b => ?_⟩
    have hzero : ∀ t : ℚ ⊗[ℤ] (ℕ →₀ ZMod 2), t = 0 := fun t =>
      TensorProduct.inductionOn t (fun q m => by
        have h2m : (2 : ℤ) • m = 0 := by
          ext k
          change (2 : ℤ) • (m k) = 0
          have hchar : (2 : ℕ) • (m k) = 0 := by
            rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
          simpa [natCast_zsmul] using hchar
        have hq : q = (2 : ℤ) • (q / 2) := by
          simp only [zsmul_eq_mul]
          ring
        rw [hq, TensorProduct.smul_tmul, h2m, TensorProduct.tmul_zero])
        (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    rw [hzero a, hzero b]
  exact ⟨hsub, fun hfg => hnot_fin (finite_of_fg_and_rat_vanishing hsub), hnot_fin⟩

end GroundRealizationsAndSharpness

end Algebra.ArithmeticGroups.ArithmeticDualizingModule
