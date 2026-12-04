/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import PaperLib.LinearAlgebra.OperatorScaling.CommutativeRank
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Shrunk Subspaces, Symbol Division Algebras, and Bounded Integer Blow-Up Witnesses

Algebraic and division-ring foundations for operator scaling, blow-up rank divisibility, bidiagonal
Wong augmentation, characteristic-zero field descent, and bounded integer blow-up witnesses.

## Main declarations

- `IsCShrunkSubspace`, `HasCShrunkSubspace`, `HasShrunkSubspace`, `hasCShrunkSubspace_zero`,
  `hasCShrunkSubspace_mono`, `hasCShrunkSubspace_scale_iff`, `hasCShrunkSubspace_smul_iff`,
  `hasCShrunkSubspace_transpose_iff`.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

section ShrunkSubspaces

/-- `U ≤ (n → F)` is a `c`-shrunk subspace for `A` if `(A i) *ᵥ U ≤ W` with
`finrank W + c ≤ finrank U`. -/
def IsCShrunkSubspace {ι n F : Type*} [Fintype n] [Field F] (c : ℕ)
    (A : ι → Matrix n n F) (U : Submodule F (n → F)) : Prop :=
  ∃ W : Submodule F (n → F),
    (∀ i, U.map (A i).mulVecLin ≤ W) ∧ Module.finrank F W + c ≤ Module.finrank F U

/-- Definitional expansion of `Matrix.IsCShrunkSubspace`. -/
theorem isCShrunkSubspace_def {ι n F : Type*} [Fintype n] [Field F] (c : ℕ)
    (A : ι → Matrix n n F) (U : Submodule F (n → F)) :
    IsCShrunkSubspace c A U ↔ ∃ W : Submodule F (n → F),
      (∀ i, U.map (A i).mulVecLin ≤ W) ∧ Module.finrank F W + c ≤ Module.finrank F U := by rfl

/-- `A` admits a `c`-shrunk subspace if `IsCShrunkSubspace c A U` holds for some `U`. -/
def HasCShrunkSubspace {ι n F : Type*} [Fintype n] [Field F] (c : ℕ)
    (A : ι → Matrix n n F) : Prop :=
  ∃ U : Submodule F (n → F), IsCShrunkSubspace c A U

/-- Definitional expansion of `Matrix.HasCShrunkSubspace`. -/
theorem hasCShrunkSubspace_def {ι n F : Type*} [Fintype n] [Field F] (c : ℕ)
    (A : ι → Matrix n n F) :
    HasCShrunkSubspace c A ↔ ∃ U : Submodule F (n → F), IsCShrunkSubspace c A U := by rfl

/-- `A` admits a shrunk subspace if it admits a `1`-shrunk subspace. -/
def HasShrunkSubspace {ι n F : Type*} [Fintype n] [Field F] (A : ι → Matrix n n F) : Prop :=
  HasCShrunkSubspace 1 A

/-- Definitional expansion of `Matrix.HasShrunkSubspace`. -/
theorem hasShrunkSubspace_def {ι n F : Type*} [Fintype n] [Field F] (A : ι → Matrix n n F) :
    HasShrunkSubspace A ↔ HasCShrunkSubspace 1 A := by rfl

/-- Every matrix tuple trivially admits a `0`-shrunk subspace. -/
@[simp] theorem hasCShrunkSubspace_zero {ι n F : Type*} [Fintype n] [Field F]
    (A : ι → Matrix n n F) : HasCShrunkSubspace 0 A := ⟨⊥, ⊥, fun _ ↦ by simp, by simp⟩

/-- Monotonicity of `HasCShrunkSubspace` in `c`. -/
theorem hasCShrunkSubspace_mono {ι n F : Type*} [Fintype n] [Field F] {c₁ c₂ : ℕ}
    (hc : c₁ ≤ c₂) {A : ι → Matrix n n F} (h : HasCShrunkSubspace c₂ A) :
    HasCShrunkSubspace c₁ A := by rcases h with ⟨U, W, hUW, hdim⟩; exact ⟨U, W, hUW, by omega⟩

private lemma hasCShrunkSubspace_scale_imp {ι n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (c : ℕ) (A : ι → Matrix n n F) {B C : Matrix n n F} (hB : IsUnit B) (hC : IsUnit C)
    (h : HasCShrunkSubspace c A) : HasCShrunkSubspace c (fun i ↦ B * A i * C) := by
  rcases hB with ⟨uB, rfl⟩; rcases hC with ⟨uC, rfl⟩; rcases h with ⟨U, W, hUW, hdim⟩
  let eB : (n → F) ≃ₗ[F] (n → F) := LinearEquiv.ofLinearMap
    (uB : Matrix n n F).mulVecLin (↑uB⁻¹ : Matrix n n F).mulVecLin
    (LinearMap.ext fun x ↦ by simp [mulVec_mulVec]) (LinearMap.ext fun x ↦ by simp [mulVec_mulVec])
  let eC : (n → F) ≃ₗ[F] (n → F) := LinearEquiv.ofLinearMap
    (uC : Matrix n n F).mulVecLin (↑uC⁻¹ : Matrix n n F).mulVecLin
    (LinearMap.ext fun x ↦ by simp [mulVec_mulVec]) (LinearMap.ext fun x ↦ by simp [mulVec_mulVec])
  refine ⟨U.map (eC.symm : (n → F) →ₗ[F] (n → F)), W.map (eB : (n → F) →ₗ[F] (n → F)),
    fun i ↦ ?_, by rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]; exact hdim⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; refine ⟨(A i) *ᵥ x, hUW i ⟨x, hx, rfl⟩, ?_⟩
  change eB ((A i) *ᵥ x) = ((uB : Matrix n n F) * A i * (uC : Matrix n n F)) *ᵥ (eC.symm x)
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    show (uC : Matrix n n F) *ᵥ eC.symm x = x from eC.apply_symm_apply x]; rfl

/-- Invertible left and right matrix scalings preserve `HasCShrunkSubspace`. -/
theorem hasCShrunkSubspace_scale_iff {ι n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (c : ℕ) (A : ι → Matrix n n F) {B C : Matrix n n F} (hB : IsUnit B) (hC : IsUnit C) :
    HasCShrunkSubspace c (fun i ↦ B * A i * C) ↔ HasCShrunkSubspace c A := by
  refine ⟨fun h ↦ ?_, hasCShrunkSubspace_scale_imp c A hB hC⟩
  rcases hB with ⟨uB, rfl⟩; rcases hC with ⟨uC, rfl⟩
  have h' := hasCShrunkSubspace_scale_imp c
    (fun i ↦ (uB : Matrix n n F) * A i * (uC : Matrix n n F)) uB⁻¹.isUnit uC⁻¹.isUnit h
  rwa [show (fun i ↦ (↑uB⁻¹ : Matrix n n F) * ((uB : Matrix n n F) * A i * (uC : Matrix n n F)) *
      (↑uC⁻¹ : Matrix n n F)) = A from funext fun i ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one]] at h'

/-- Scaling every matrix by a nonzero scalar preserves `HasCShrunkSubspace`. -/
theorem hasCShrunkSubspace_smul_iff {ι n F : Type*} [Fintype n] [Field F]
    (c : ℕ) (A : ι → Matrix n n F) {c₀ : F} (hc₀ : c₀ ≠ 0) :
    HasCShrunkSubspace c (fun i ↦ c₀ • A i) ↔ HasCShrunkSubspace c A := by
  have hdir : ∀ (B : ι → Matrix n n F) (s : F),
      HasCShrunkSubspace c B → HasCShrunkSubspace c (fun i ↦ s • B i) := by
    rintro B s ⟨U, W, hUW, hdim⟩; refine ⟨U, W, fun i ↦ ?_, hdim⟩; rintro _ ⟨x, hx, rfl⟩
    rw [show (s • B i).mulVecLin x = (B i).mulVecLin (s • x) by
      ext j; simp [mulVec, dotProduct, Finset.mul_sum]]
    exact hUW i ⟨s • x, U.smul_mem s hx, rfl⟩
  exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc₀] using hdir _ c₀⁻¹ h, hdir A c₀⟩

private def dotPerp {n F : Type*} [Fintype n] [Field F] (S : Submodule F (n → F)) :
    Submodule F (n → F) where
  carrier := { y : n → F | ∀ x ∈ S, x ⬝ᵥ y = 0 }
  zero_mem' x _ := dotProduct_zero x
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [dotProduct_add, hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' r {y} hy x hx := by rw [dotProduct_smul, hy x hx, smul_zero]

private lemma finrank_add_finrank_dotPerp {n F : Type*} [Fintype n] [Field F]
    (S : Submodule F (n → F)) :
    Module.finrank F S + Module.finrank F (dotPerp S) = Fintype.card n := by
  classical
  let res : (n → F) →ₗ[F] Module.Dual F S :=
    { toFun := fun y ↦
        { toFun := fun x ↦ x.1 ⬝ᵥ y, map_add' := fun x₁ x₂ ↦ add_dotProduct x₁.1 x₂.1 y,
          map_smul' := fun _ _ ↦ by simp [smul_dotProduct] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ dotProduct_add x.1 y₁ y₂
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [dotProduct_smul] }
  have hker : LinearMap.ker res = dotPerp S := by ext y; simp [res, dotPerp, LinearMap.ext_iff]
  have hsurj : Function.Surjective res := fun φ ↦ by
    obtain ⟨ψ, hψ⟩ := φ.exists_extend
    refine ⟨fun j ↦ ψ (Pi.single j 1), LinearMap.ext fun x ↦ ?_⟩
    have hx : x.1 = ∑ j : n, x.1 j • Pi.single j (1 : F) := by ext k; simp [Pi.single_apply]
    have hdot : x.1 ⬝ᵥ (fun j ↦ ψ (Pi.single j 1)) = ψ x.1 := by
      conv_rhs => rw [hx, map_sum]; simp only [map_smul, smul_eq_mul]
      simp [dotProduct]
    exact hdot.trans (congrArg (fun f : S →ₗ[F] F ↦ f x) hψ)
  have hrn := res.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_pi] at hrn

/-- Transposing every matrix preserves `HasCShrunkSubspace`. -/
theorem hasCShrunkSubspace_transpose_iff {ι n F : Type*} [Fintype n] [Field F]
    (c : ℕ) (A : ι → Matrix n n F) :
    HasCShrunkSubspace c (fun i ↦ (A i)ᵀ) ↔ HasCShrunkSubspace c A := by
  have hdir : ∀ (B : ι → Matrix n n F),
      HasCShrunkSubspace c B → HasCShrunkSubspace c (fun i ↦ (B i)ᵀ) := by
    rintro B ⟨U, W, hUW, hdim⟩; refine ⟨dotPerp W, dotPerp U, fun i ↦ ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ x hx; change x ⬝ᵥ ((B i)ᵀ *ᵥ y) = 0
      rw [dotProduct_mulVec, vecMul_transpose]; exact hy ((B i) *ᵥ x) (hUW i ⟨x, hx, rfl⟩)
    · have hU := finrank_add_finrank_dotPerp U; have hW := finrank_add_finrank_dotPerp W; omega
  exact ⟨fun h ↦ by simpa [transpose_transpose] using hdir (fun i ↦ (A i)ᵀ) h, hdir A⟩

private lemma map_ringHom_det {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix n n R) :
    (M.map φ).det = φ M.det := (φ.map_det M).symm

private lemma rank_map_ringHom {m n F E : Type*} [Finite m] [Fintype n] [Field F] [Field E]
    (f : F →+* E) (M : Matrix m n F) : (M.map f).rank = M.rank :=
  M.rank_map f

/-- Basis-factorization characterization of `HasCShrunkSubspace` via linear maps out of `Fin q`.
-/
theorem hasCShrunkSubspace_iff_exists_fac {ι n F : Type*} [Fintype n] [Field F]
    (c : ℕ) (A : ι → Matrix n n F) :
    HasCShrunkSubspace c A ↔ ∃ (u w : ℕ) (MU : Matrix n (Fin u) F) (MW : Matrix n (Fin w) F)
      (C : ι → Matrix (Fin w) (Fin u) F), MU.rank = u ∧ w + c ≤ u ∧ ∀ i, A i * MU = MW * C i := by
  refine ⟨fun ⟨U, W, hUW, hdim⟩ ↦ ?_, fun ⟨u, w, MU, MW, C, hMU, hdim, hfac⟩ ↦ ?_⟩
  · let bU := Module.finBasis F U; let bW := Module.finBasis F W
    let MU : Matrix n (Fin (Module.finrank F U)) F := of fun j r ↦ (bU r : n → F) j
    let MW : Matrix n (Fin (Module.finrank F W)) F := of fun j s ↦ (bW s : n → F) j
    have hMU_rng : LinearMap.range MU.mulVecLin = U := le_antisymm
      (by rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, show MU *ᵥ x = ∑ r, x r • (bU r : n → F) by
            ext j; simp [MU, mulVec, dotProduct, Finset.sum_apply, mul_comm]]
          exact U.sum_mem fun r _ ↦ U.smul_mem (x r) (bU r).2)
      (fun v hv ↦ ⟨bU.repr ⟨v, hv⟩, funext fun j ↦ by
        have hrepr := congrArg (fun z : U ↦ (z : n → F) j) (bU.sum_repr ⟨v, hv⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hrepr
        simpa [MU, mulVec, dotProduct, mul_comm] using hrepr⟩)
    refine ⟨_, _, MU, MW, fun i ↦ of fun s r ↦
      bW.repr ⟨(A i) *ᵥ (bU r : n → F), hUW i ⟨bU r, (bU r).2, rfl⟩⟩ s,
      by change Module.finrank F _ = _; rw [hMU_rng], hdim, fun i ↦ Matrix.ext fun j r ↦ ?_⟩
    have hrepr := congrArg (fun v : W ↦ (v : n → F) j)
      (bW.sum_repr ⟨(A i) *ᵥ (bU r : n → F), hUW i ⟨bU r, (bU r).2, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hrepr
    simpa [MU, MW, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using hrepr.symm
  · have hMW : Module.finrank F (LinearMap.range MW.mulVecLin) ≤ w :=
      (MW.divRingRank_eq_rank_of_field.symm.trans_le MW.divRingRank_le_card_cols).trans_eq
        (Fintype.card_fin w)
    have hMU' : Module.finrank F (LinearMap.range MU.mulVecLin) = u := hMU
    refine ⟨LinearMap.range MU.mulVecLin, LinearMap.range MW.mulVecLin, fun i ↦ ?_, by omega⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨C i *ᵥ x, ?_⟩
    change MW *ᵥ (C i *ᵥ x) = A i *ᵥ (MU *ᵥ x); rw [mulVec_mulVec, mulVec_mulVec, hfac i]

/-- Image of a `c`-shrunk subspace under any field homomorphism `f : F →+* E`.
-/
theorem hasCShrunkSubspace_map_of_ringHom {ι n F E : Type*} [Fintype n] [Field F] [Field E]
    (c : ℕ) {A : ι → Matrix n n F} (f : F →+* E) (h : HasCShrunkSubspace c A) :
    HasCShrunkSubspace c (fun i ↦ (A i).map f) := by
  obtain ⟨u, w, MU, MW, C, hMU, hdim, hfac⟩ := (hasCShrunkSubspace_iff_exists_fac c A).mp h
  exact (hasCShrunkSubspace_iff_exists_fac c _).mpr ⟨u, w, MU.map f, MW.map f, fun i ↦ (C i).map f,
    (rank_map_ringHom f MU).trans hMU, hdim,
    fun i ↦ by rw [← Matrix.map_mul, ← Matrix.map_mul, hfac i]⟩

end ShrunkSubspaces

section SymbolDivisionAlgebra

/-- The bivariate rational function field `Frac(ℂ[s, t])` underlying `SymbolDivAlg`. -/
abbrev SymbolField : Type := FractionRing (MvPolynomial (Fin 2) ℂ)

/-- Definitional expansion of `Matrix.SymbolField`. -/
theorem symbolField_def : SymbolField = FractionRing (MvPolynomial (Fin 2) ℂ) := by rfl

/-- Canonical primitive `d`-th root of unity `exp(2πi / d) ∈ ℂ`. -/
noncomputable def symbolRoot (d : ℕ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (d : ℂ))

/-- Definitional expansion of `Matrix.symbolRoot`. -/
theorem symbolRoot_def (d : ℕ) :
    symbolRoot d = Complex.exp (2 * ↑Real.pi * Complex.I / (d : ℂ)) := by rfl

private lemma symbolRoot_ne_zero (d : ℕ) : symbolRoot d ≠ 0 := Complex.exp_ne_zero _

private lemma symbolRoot_pow_self {d : ℕ} (hd : 1 ≤ d) : symbolRoot d ^ d = 1 := by
  rw [symbolRoot_def, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : d ≠ 0)), Complex.exp_two_pi_mul_I]

private lemma symbolRoot_pow_eq_iff {d : ℕ} (hd : 1 ≤ d) (j k : Fin d) :
    symbolRoot d ^ j.1 = symbolRoot d ^ k.1 ↔ j = k := by
  refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ h ▸ rfl⟩
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  wlog hle : k.1 ≤ j.1 generalizing j k
  · exact (this k j h.symm (by omega)).symm
  have hpow1 : symbolRoot d ^ (j.1 - k.1) = 1 :=
    mul_right_cancel₀ (pow_ne_zero k.1 (symbolRoot_ne_zero d))
      (by rw [← pow_add, Nat.sub_add_cancel hle, one_mul, h])
  rw [symbolRoot_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hpow1
  rcases hpow1 with ⟨m, hm⟩
  have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hm' : ((j.1 - k.1 : ℕ) : ℂ) = (m : ℂ) * (d : ℂ) := mul_left_cancel₀ hpi <| by
    have hmul := congrArg (· * (d : ℂ)) hm
    rwa [show ↑(j.1 - k.1) * (2 * ↑Real.pi * Complex.I / ↑d) * ↑d =
      (2 * ↑Real.pi * Complex.I) * ↑(j.1 - k.1) by rw [mul_assoc, div_mul_cancel₀ _ hd0, mul_comm],
      show ↑m * (2 * ↑Real.pi * Complex.I) * ↑d =
        (2 * ↑Real.pi * Complex.I) * (↑m * ↑d) by ring] at hmul
  have hint : ((j.1 - k.1 : ℕ) : ℤ) = m * (d : ℤ) := by exact_mod_cast hm'
  have hnonneg : (0 : ℤ) ≤ ((j.1 - k.1 : ℕ) : ℤ) := Nat.cast_nonneg _
  have hlt : ((j.1 - k.1 : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : j.1 - k.1 < d)
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · linarith [mul_neg_of_neg_of_pos hm_neg (by omega : (0 : ℤ) < d)]
  · simp at hint; omega
  · have : (1 : ℤ) ≤ m := by omega
    nlinarith

private noncomputable def clockC (d a : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun k : Fin d ↦ symbolRoot d ^ (a * k.1)

private def shiftC (d b : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k l : Fin d ↦ if (k.1 + b) % d = l.1 then 1 else 0

private lemma clockC_pow (d a : ℕ) : clockC d 1 ^ a = clockC d a := by
  induction a with
  | zero => ext r c; by_cases h : r = c <;> simp [clockC, h]
  | succ a ih =>
    rw [pow_succ, ih]; ext r c; by_cases h : r = c
    · subst h; simp only [clockC, diagonal_mul_diagonal, diagonal_apply_eq, ← pow_add, one_mul]
      congr 1; ring
    · simp [clockC, h]

private lemma shiftC_pow {d : ℕ} (hd : 1 ≤ d) (b : ℕ) : shiftC d 1 ^ b = shiftC d b := by
  induction b with
  | zero =>
    ext r c; simp only [pow_zero, shiftC, of_apply, add_zero, Nat.mod_eq_of_lt r.2]
    by_cases h : r = c
    · subst h; simp
    · simp [h, show r.1 ≠ c.1 from fun heq ↦ h (Fin.ext heq)]
  | succ b ih =>
    rw [pow_succ, ih]; ext r c
    let m₀ : Fin d := ⟨(r.1 + b) % d, Nat.mod_lt _ hd⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single m₀]
    · simp only [shiftC, of_apply, show (r.1 + b) % d = m₀.1 from rfl, ↓reduceIte, one_mul]
      rw [show (m₀.1 + 1) % d = (r.1 + (b + 1)) % d by
        dsimp [m₀]; rw [Nat.mod_add_mod, Nat.add_assoc]]
    · intro m _ hmm₀; simp [shiftC, show (r.1 + b) % d ≠ m.1 from fun h ↦ hmm₀ (Fin.ext h.symm)]
    · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀

private lemma clockC_mul_shiftC_apply (d a b : ℕ) (r c : Fin d) :
    (clockC d a * shiftC d b) r c =
      if (r.1 + b) % d = c.1 then symbolRoot d ^ (a * r.1) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · simp only [clockC, shiftC, diagonal_apply_eq, of_apply, mul_ite, mul_one, mul_zero]
  · intro m _ hmr; simp [clockC, hmr.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma shiftC_one_mul_clockC_one {d : ℕ} (hd : 1 ≤ d) :
    shiftC d 1 * clockC d 1 = symbolRoot d • (clockC d 1 * shiftC d 1) := by
  ext r c; rw [Matrix.smul_apply, clockC_mul_shiftC_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_eq_single c]
  · simp only [shiftC, clockC, of_apply, diagonal_apply_eq, one_mul, ite_mul, zero_mul]
    split_ifs with hmod
    · by_cases hlt : r.1 + 1 < d
      · rw [show c.1 = r.1 + 1 by rw [← hmod, Nat.mod_eq_of_lt hlt], pow_succ']
      · have hrd : r.1 + 1 = d := by omega
        rw [show c.1 = 0 by rw [← hmod, hrd, Nat.mod_self], pow_zero, ← pow_succ', hrd,
          symbolRoot_pow_self hd]
    · exact (mul_zero _).symm
  · intro m _ hmc; simp [clockC, hmc]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- The Weyl clock generator `U_d = s • diag(1, ζ_d, ..., ζ_d^{d-1})` over `SymbolField`. -/
noncomputable def symbolMatU (d : ℕ) : Matrix (Fin d) (Fin d) SymbolField :=
  algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 0) •
    Matrix.diagonal (fun k : Fin d ↦ algebraMap ℂ SymbolField (symbolRoot d ^ k.1))

/-- Definitional expansion of `Matrix.symbolMatU`. -/
theorem symbolMatU_def (d : ℕ) :
    symbolMatU d = algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 0) •
      Matrix.diagonal (fun k : Fin d ↦ algebraMap ℂ SymbolField (symbolRoot d ^ k.1)) := by rfl

/-- The Weyl cyclic shift generator `V_d = t • P_cyc` over `SymbolField`. -/
noncomputable def symbolMatV (d : ℕ) : Matrix (Fin d) (Fin d) SymbolField :=
  algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 1) •
    Matrix.of (fun k l : Fin d ↦ if (k.1 + 1) % d = l.1 then 1 else 0)

/-- Definitional expansion of `Matrix.symbolMatV`. -/
theorem symbolMatV_def (d : ℕ) :
    symbolMatV d = algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 1) •
      Matrix.of (fun k l : Fin d ↦ if (k.1 + 1) % d = l.1 then 1 else 0) := by rfl

private lemma symbolMatU_eq_smul (d : ℕ) :
    symbolMatU d = algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 0) •
      (clockC d 1).map (algebraMap ℂ SymbolField) := by
  ext r c; by_cases h : r = c <;> simp [symbolMatU, clockC, h]

private lemma symbolMatV_eq_smul (d : ℕ) :
    symbolMatV d = algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 1) •
      (shiftC d 1).map (algebraMap ℂ SymbolField) := by
  ext r c; simp only [symbolMatV, shiftC, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma symbolMatU_pow_mul_symbolMatV_pow {d : ℕ} (hd : 1 ≤ d) (a b : ℕ) :
    symbolMatU d ^ a * symbolMatV d ^ b =
      algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) •
        (clockC d a * shiftC d b).map (algebraMap ℂ SymbolField) := by
  rw [symbolMatU_eq_smul, symbolMatV_eq_smul, smul_pow, smul_pow, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Matrix.map_pow, ← Matrix.map_pow, clockC_pow, shiftC_pow hd, ← Matrix.map_mul,
    map_mul, map_pow, map_pow]

/-- Central power identity `(symbolMatU d) ^ d = s ^ d • 1` for `1 ≤ d`. -/
theorem symbolMatU_pow_eq_smul_one {d : ℕ} (hd : 1 ≤ d) :
    symbolMatU d ^ d =
      algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 0 ^ d) • 1 := by
  rw [symbolMatU_eq_smul, smul_pow, ← Matrix.map_pow, clockC_pow, map_pow]
  congr 1; ext r c; by_cases h : r = c
  · subst h; simp [clockC, pow_mul, symbolRoot_pow_self hd]
  · simp [clockC, h]

/-- Central power identity `(symbolMatV d) ^ d = t ^ d • 1` for `1 ≤ d`. -/
theorem symbolMatV_pow_eq_smul_one {d : ℕ} (hd : 1 ≤ d) :
    symbolMatV d ^ d =
      algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 1 ^ d) • 1 := by
  rw [symbolMatV_eq_smul, smul_pow, ← Matrix.map_pow, shiftC_pow hd, map_pow]
  congr 1; ext r c
  simp only [shiftC, Matrix.map_apply, Matrix.of_apply, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  by_cases h : r = c
  · subst h; simp
  · simp [h, show r.1 ≠ c.1 from fun heq ↦ h (Fin.ext heq)]

/-- Weyl commutation relation `V_d * U_d = ζ_d • (U_d * V_d)` for `1 ≤ d`. -/
theorem symbolMatV_mul_symbolMatU {d : ℕ} (hd : 1 ≤ d) :
    symbolMatV d * symbolMatU d =
      algebraMap ℂ SymbolField (symbolRoot d) • (symbolMatU d * symbolMatV d) := by
  rw [symbolMatU_eq_smul, symbolMatV_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← Matrix.map_mul, ← Matrix.map_mul,
    shiftC_one_mul_clockC_one hd]
  ext r c; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]; ring

private lemma symbolMatV_pow_mul_symbolMatU_pow {d : ℕ} (hd : 1 ≤ d) (a b : ℕ) :
    symbolMatV d ^ b * symbolMatU d ^ a =
      algebraMap ℂ SymbolField (symbolRoot d ^ (a * b)) •
        (symbolMatU d ^ a * symbolMatV d ^ b) := by
  have h1 : ∀ m : ℕ, symbolMatV d * symbolMatU d ^ m =
      algebraMap ℂ SymbolField (symbolRoot d ^ m) • (symbolMatU d ^ m * symbolMatV d) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc,
        symbolMatV_mul_symbolMatU hd, Matrix.mul_smul, smul_smul, ← map_mul, ← pow_succ,
        ← Matrix.mul_assoc, ← pow_succ]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Matrix.mul_assoc, h1 a, Matrix.mul_smul, ← Matrix.mul_assoc, ih,
      Matrix.smul_mul, smul_smul, ← map_mul, ← pow_add, Matrix.mul_assoc, ← pow_succ,
      show a + a * b = a * (b + 1) by ring]

private lemma monomial_fin2_eq (m : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  exact congrArg (MvPolynomial.monomial · c) (Finsupp.ext fun i ↦ by fin_cases i <;> simp)

private noncomputable def powSubst (d : ℕ) : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 2 ↦ MvPolynomial.X i ^ d)

private lemma powSubst_monomial (d : ℕ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    powSubst d (MvPolynomial.monomial m c) = MvPolynomial.monomial (d • m) c := by
  rw [monomial_fin2_eq m c, monomial_fin2_eq (d • m) c]; simp [powSubst, ← pow_mul]

private lemma powSubst_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (powSubst d) := by
  have hcoeff : ∀ (p : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ),
      (powSubst d p).coeff (d • m) = p.coeff m := fun p m ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial m' c =>
      rw [powSubst_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hinj : d • m' = d • m ↔ m' = m := ⟨fun h ↦ Finsupp.ext fun i ↦
        Nat.eq_of_mul_eq_mul_left hd (congrArg (fun f : Fin 2 →₀ ℕ ↦ f i) h), fun h ↦ h ▸ rfl⟩
      by_cases h : m' = m <;> simp [h, mt hinj.mp]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp; ext m; rw [← hcoeff p m, hp]; rfl

private lemma powSubst_map_units (d : ℕ) [Fact (1 ≤ d)]
    (y : nonZeroDivisors (MvPolynomial (Fin 2) ℂ)) :
    IsUnit (((algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 2 ↦ MvPolynomial.X i ^ d))) y) := by
  have hp_ne : powSubst d y.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero y.2
    (powSubst_injective (Fact.out : 1 ≤ d) (h0.trans (map_zero _).symm))
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ hp_ne
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) SymbolField (h0.trans (map_zero _).symm))

/-- Field endomorphism of `SymbolField` induced by `s ↦ s^d, t ↦ t^d` for `1 ≤ d`. -/
noncomputable def symbolCenterHom (d : ℕ) [Fact (1 ≤ d)] : SymbolField →+* SymbolField :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) ℂ))
    (g := (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 2 ↦ MvPolynomial.X i ^ d)))
    (by exact powSubst_map_units d)

/-- Definitional expansion of `Matrix.symbolCenterHom`. -/
theorem symbolCenterHom_def (d : ℕ) [Fact (1 ≤ d)] :
    symbolCenterHom d = IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) ℂ))
      (g := (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField).comp
        (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 2 ↦ MvPolynomial.X i ^ d)))
      (by exact powSubst_map_units d) := by rfl

private lemma symbolCenterHom_algebraMap (d : ℕ) [Fact (1 ≤ d)] (p : MvPolynomial (Fin 2) ℂ) :
    symbolCenterHom d (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField p) =
      algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (powSubst d p) := IsLocalization.lift_eq _ p

/-- The central subfield `Z_d = Frac(ℂ[s^d, t^d]) ⊆ SymbolField` for `1 ≤ d`. -/
noncomputable def symbolCenterSubfield (d : ℕ) [Fact (1 ≤ d)] : Subfield SymbolField :=
  (symbolCenterHom d).fieldRange

/-- Definitional expansion of `Matrix.symbolCenterSubfield`. -/
theorem symbolCenterSubfield_def (d : ℕ) [Fact (1 ≤ d)] :
    symbolCenterSubfield d = (symbolCenterHom d).fieldRange := by rfl

/-- Complex scalars embed into `symbolCenterSubfield d`.
-/
theorem algebraMap_complex_mem_symbolCenter (d : ℕ) [Fact (1 ≤ d)] (z : ℂ) :
    algebraMap ℂ SymbolField z ∈ symbolCenterSubfield d := by
  rw [symbolCenterSubfield_def, RingHom.mem_fieldRange]; refine ⟨algebraMap ℂ SymbolField z, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) SymbolField,
    symbolCenterHom_algebraMap]; simp [powSubst]

private lemma pow_X_mem_symbolCenter (d : ℕ) [Fact (1 ≤ d)] (i : Fin 2) (q : ℕ) :
    (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X i ^ d)) ^ q ∈
      symbolCenterSubfield d := by
  rw [← map_pow, symbolCenterSubfield_def, RingHom.mem_fieldRange]
  refine ⟨algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X i ^ q), ?_⟩
  rw [symbolCenterHom_algebraMap]; simp [powSubst, ← pow_mul]

/-- Basis monomials `U_d^a * V_d^b` of `SymbolDivAlg d`. -/
noncomputable def symbolBasis (d : ℕ) (ab : Fin d × Fin d) :
    Matrix (Fin d) (Fin d) SymbolField := symbolMatU d ^ ab.1.1 * symbolMatV d ^ ab.2.1

/-- Definitional expansion of `Matrix.symbolBasis`. -/
theorem symbolBasis_def (d : ℕ) (ab : Fin d × Fin d) :
    symbolBasis d ab = symbolMatU d ^ ab.1.1 * symbolMatV d ^ ab.2.1 := by rfl

private noncomputable def symbolSpanSubmodule (d : ℕ) [Fact (1 ≤ d)] :
    Submodule (symbolCenterSubfield d) (Matrix (Fin d) (Fin d) SymbolField) :=
  Submodule.span (symbolCenterSubfield d) (Set.range (symbolBasis d))

private lemma one_mem_symbolSpanSubmodule (d : ℕ) [Fact (1 ≤ d)] :
    (1 : Matrix (Fin d) (Fin d) SymbolField) ∈ symbolSpanSubmodule d := by
  have hd : 1 ≤ d := Fact.out
  rw [← show symbolBasis d (⟨0, hd⟩, ⟨0, hd⟩) = 1 by simp [symbolBasis]]
  exact Submodule.subset_span ⟨(⟨0, hd⟩, ⟨0, hd⟩), rfl⟩

private lemma mul_symbolBasis_mem (d : ℕ) [Fact (1 ≤ d)] (ab₁ ab₂ : Fin d × Fin d) :
    symbolBasis d ab₁ * symbolBasis d ab₂ ∈ symbolSpanSubmodule d := by
  have hd : 1 ≤ d := Fact.out
  rcases ab₁ with ⟨a₁, b₁⟩; rcases ab₂ with ⟨a₂, b₂⟩; dsimp [symbolBasis]
  have hcomm : (symbolMatU d ^ a₁.1 * symbolMatV d ^ b₁.1) *
      (symbolMatU d ^ a₂.1 * symbolMatV d ^ b₂.1) =
      algebraMap ℂ SymbolField (symbolRoot d ^ (a₂.1 * b₁.1)) •
        (symbolMatU d ^ (a₁.1 + a₂.1) * symbolMatV d ^ (b₁.1 + b₂.1)) := by
    calc (symbolMatU d ^ a₁.1 * symbolMatV d ^ b₁.1) * (symbolMatU d ^ a₂.1 * symbolMatV d ^ b₂.1)
        = symbolMatU d ^ a₁.1 * (symbolMatV d ^ b₁.1 * symbolMatU d ^ a₂.1) *
            symbolMatV d ^ b₂.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [symbolMatV_pow_mul_symbolMatU_pow hd, Matrix.mul_smul, Matrix.smul_mul,
            ← Matrix.mul_assoc, ← pow_add, Matrix.mul_assoc, ← pow_add]
  let ra : Fin d := ⟨(a₁.1 + a₂.1) % d, Nat.mod_lt _ hd⟩
  let rb : Fin d := ⟨(b₁.1 + b₂.1) % d, Nat.mod_lt _ hd⟩
  let qa := (a₁.1 + a₂.1) / d; let qb := (b₁.1 + b₂.1) / d
  have hU : symbolMatU d ^ (a₁.1 + a₂.1) =
      (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 0 ^ d)) ^ qa •
        symbolMatU d ^ ra.1 := by
    conv_lhs => rw [← Nat.div_add_mod (a₁.1 + a₂.1) d]
    rw [pow_add, pow_mul, symbolMatU_pow_eq_smul_one hd, smul_pow, one_pow,
      Matrix.smul_mul, Matrix.one_mul]
  have hV : symbolMatV d ^ (b₁.1 + b₂.1) =
      (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 1 ^ d)) ^ qb •
        symbolMatV d ^ rb.1 := by
    conv_lhs => rw [← Nat.div_add_mod (b₁.1 + b₂.1) d]
    rw [pow_add, pow_mul, symbolMatV_pow_eq_smul_one hd, smul_pow, one_pow,
      Matrix.smul_mul, Matrix.one_mul]
  rw [hcomm, hU, hV, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have hc_mem := Subfield.mul_mem (symbolCenterSubfield d)
    (Subfield.mul_mem (symbolCenterSubfield d)
      (algebraMap_complex_mem_symbolCenter d (symbolRoot d ^ (a₂.1 * b₁.1)))
      (pow_X_mem_symbolCenter d 0 qa)) (pow_X_mem_symbolCenter d 1 qb)
  exact (symbolSpanSubmodule d).smul_mem ⟨_, hc_mem⟩ (Submodule.subset_span ⟨(ra, rb), rfl⟩)

/-- The symbol division algebra `SymbolDivAlg d` over `Z_d = Frac(ℂ[s^d, t^d])`, realized as the
`Z_d`-subalgebra of `Matrix (Fin d) (Fin d) SymbolField` spanned by `{ U_d^a * V_d^b }`. -/
noncomputable def SymbolDivAlg (d : ℕ) [Fact (1 ≤ d)] :
    Subalgebra (symbolCenterSubfield d) (Matrix (Fin d) (Fin d) SymbolField) where
  __ := Submodule.span (symbolCenterSubfield d)
    (Set.range fun ab : Fin d × Fin d ↦ symbolMatU d ^ ab.1.1 * symbolMatV d ^ ab.2.1)
  one_mem' := by exact one_mem_symbolSpanSubmodule d
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ symbolSpanSubmodule d) ?_
      (by rw [zero_mul]; exact (symbolSpanSubmodule d).zero_mem)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact (symbolSpanSubmodule d).add_mem hu hv)
      (fun r u _ hu ↦ by
        change (r : SymbolField) • u * y ∈ symbolSpanSubmodule d
        rw [smul_mul_assoc]; exact (symbolSpanSubmodule d).smul_mem r hu) hx
    rintro _ ⟨ab₁, rfl⟩
    exact Submodule.span_induction (p := fun y _ ↦ symbolBasis d ab₁ * y ∈ symbolSpanSubmodule d)
      (by rintro _ ⟨ab₂, rfl⟩; exact mul_symbolBasis_mem d ab₁ ab₂)
      (by rw [mul_zero]; exact (symbolSpanSubmodule d).zero_mem)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact (symbolSpanSubmodule d).add_mem hu hv)
      (fun r u _ hu ↦ by
        change symbolBasis d ab₁ * (r : SymbolField) • u ∈ symbolSpanSubmodule d
        rw [mul_smul_comm]; exact (symbolSpanSubmodule d).smul_mem r hu) hy
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (symbolSpanSubmodule d).smul_mem r (one_mem_symbolSpanSubmodule d)

/-- Definitional expansion of `Matrix.SymbolDivAlg`. -/
theorem symbolDivAlg_def (d : ℕ) [Fact (1 ≤ d)] :
    (SymbolDivAlg d).toSubmodule = Submodule.span (symbolCenterSubfield d)
      (Set.range fun ab : Fin d × Fin d ↦ symbolMatU d ^ ab.1.1 * symbolMatV d ^ ab.2.1) := by rfl

private lemma exists_sum_smul_of_mem_span_range {α K M : Type*} [Fintype α]
    [Semiring K] [AddCommMonoid M] [Module K M] {v : α → M} {x : M}
    (hx : x ∈ Submodule.span K (Set.range v)) : ∃ c : α → K, x = ∑ i : α, c i • v i := by
  classical
  exact Submodule.span_induction (p := fun y _ ↦ ∃ c : α → K, y = ∑ i : α, c i • v i)
    (by rintro _ ⟨i₀, rfl⟩; exact ⟨Pi.single i₀ 1, by simp [Pi.single_apply]⟩) ⟨0, by simp⟩
    (by rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩)
    (by rintro r _ _ ⟨c, rfl⟩; exact ⟨r • c, by simp [mul_smul, Finset.smul_sum]⟩) hx

/-- Finite dimensionality of `SymbolDivAlg d` over its central subfield `symbolCenterSubfield d`. -/
instance instFiniteDimensionalSymbolDivAlg (d : ℕ) [Fact (1 ≤ d)] :
    FiniteDimensional (symbolCenterSubfield d) (SymbolDivAlg d) :=
  Module.Finite.span_of_finite (symbolCenterSubfield d) (Set.finite_range (symbolBasis d))

/-- Dimension of `SymbolDivAlg d` over `symbolCenterSubfield d` is at most `d ^ 2`. -/
theorem finrank_symbolDivAlg_le (d : ℕ) [Fact (1 ≤ d)] :
    Module.finrank (symbolCenterSubfield d) (SymbolDivAlg d) ≤ d ^ 2 := by
  classical
  change Module.finrank (symbolCenterSubfield d) (symbolSpanSubmodule d) ≤ d ^ 2
  let lin : (Fin d × Fin d → symbolCenterSubfield d) →ₗ[symbolCenterSubfield d]
      symbolSpanSubmodule d :=
    { toFun := fun c ↦
        ∑ ab : Fin d × Fin d, c ab • ⟨symbolBasis d ab, Submodule.subset_span ⟨ab, rfl⟩⟩
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective lin := fun ⟨x, hx⟩ ↦ by
    obtain ⟨c, rfl⟩ := exists_sum_smul_of_mem_span_range hx
    exact ⟨c, Subtype.ext (by simp [lin])⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker lin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi] at hrn
  simp [sq] at hrn ⊢; omega

private lemma poly_coeff_sum {α : Type*} (s : Finset α) (g : α → Polynomial ℂ) (k : ℕ) :
    (∑ x ∈ s, g x).coeff k = ∑ x ∈ s, (g x).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma coeff_prod_poly_top {α : Type*} (s : Finset α) (f : α → Polynomial ℂ) (W : ℕ)
    (hdeg : ∀ i ∈ s, ∀ k > W, (f i).coeff k = 0) :
    (∀ k > s.card * W, (∏ i ∈ s, f i).coeff k = 0) ∧
      (∏ i ∈ s, f i).coeff (s.card * W) = ∏ i ∈ s, (f i).coeff W := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun k hk ↦ ?_, by simp⟩
    have hk0 : k ≠ 0 := by simp at hk; omega
    simp [Polynomial.coeff_one, hk0]
  | @insert a s ha ih =>
    obtain ⟨ih_hi, ih_top⟩ := ih (fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi))
    have ha_hi := hdeg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsum_w : (s.card + 1) * W = s.card * W + W := by ring
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : uv.1 > W
      · rw [ha_hi uv.1 hu, zero_mul]
      · rw [ih_hi uv.2 (by omega), mul_zero]
    · rw [Polynomial.coeff_mul, Finset.prod_insert ha, ← ih_top,
        Finset.sum_eq_single (W, s.card * W)]
      · intro uv huv hne; rw [Finset.mem_antidiagonal] at huv
        by_cases hu : uv.1 > W
        · rw [ha_hi uv.1 hu, zero_mul]
        · by_cases hv : uv.2 > s.card * W
          · rw [ih_hi uv.2 hv, mul_zero]
          · exfalso; apply hne; ext <;> omega
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm

private noncomputable def polyBasisMat (d : ℕ) (ab : Fin d × Fin d) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin 2) ℂ) :=
  ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ ab.1.1 * MvPolynomial.X 1 ^ ab.2.1) •
    (clockC d ab.1.1 * shiftC d ab.2.1).map MvPolynomial.C

private lemma map_polyBasisMat {d : ℕ} (hd : 1 ≤ d) (ab : Fin d × Fin d) :
    (polyBasisMat d ab).map (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField) =
      symbolBasis d ab := by
  ext r c
  rw [symbolBasis, symbolMatU_pow_mul_symbolMatV_pow hd, polyBasisMat, Matrix.map_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul,
    smul_eq_mul, map_mul, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) SymbolField]
  rfl

private lemma det_polySymbol_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d × Fin d → MvPolynomial (Fin 2) ℂ) (hp : ∃ ab, p ab ≠ 0) :
    (∑ ab : Fin d × Fin d, powSubst d (p ab) • polyBasisMat d ab).det ≠ 0 := by
  classical
  let B : ℕ := d * (1 + Finset.univ.sup fun ab : Fin d × Fin d ↦ (p ab).totalDegree)
  have hB_pos : 1 ≤ B := by dsimp [B]; nlinarith
  let kronHom : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 ↦ if i = 0 then Polynomial.X ^ B else Polynomial.X)
  let yMat := (∑ ab : Fin d × Fin d, powSubst d (p ab) • polyBasisMat d ab).map kronHom
  have hm1_bound : ∀ ab, ∀ m ∈ (p ab).support, d * m 1 + ab.2.1 < B := fun ab m hm ↦ by
    have hdeg1 := (MvPolynomial.le_degreeOf_of_mem_support 1 hm).trans
      (MvPolynomial.degreeOf_le_totalDegree _ 1)
    have hsup := Finset.le_sup (f := fun x : Fin d × Fin d ↦ (p x).totalDegree) (Finset.mem_univ ab)
    have hb := ab.2.2; dsimp [B]; nlinarith
  let expVal (ab : Fin d × Fin d) (m : Fin 2 →₀ ℕ) : ℕ :=
    B * (d * m 0 + ab.1.1) + (d * m 1 + ab.2.1)
  have hy_coeff : ∀ (r c : Fin d) (k : ℕ), (yMat r c).coeff k =
      ∑ ab : Fin d × Fin d, ∑ m ∈ (p ab).support,
        if k = expVal ab m then (p ab).coeff m *
          (if (r.1 + ab.2.1) % d = c.1 then symbolRoot d ^ (ab.1.1 * r.1) else 0) else 0 := by
    intro r c k; dsimp only [yMat]
    rw [Matrix.map_apply, Matrix.sum_apply, map_sum, poly_coeff_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp only [polyBasisMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      clockC_mul_shiftC_apply]
    conv_lhs => rw [(p ab).as_sum]
    rw [map_sum, Finset.sum_mul, map_sum, poly_coeff_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    set γ : ℂ := if (r.1 + ab.2.1) % d = c.1 then symbolRoot d ^ (ab.1.1 * r.1) else 0
    rw [powSubst_monomial, monomial_fin2_eq (d • m)]
    have hmap : kronHom (MvPolynomial.C ((p ab).coeff m) * MvPolynomial.X 0 ^ (d • m) 0 *
        MvPolynomial.X 1 ^ (d • m) 1 * ((MvPolynomial.X (0 : Fin 2) ^ ab.1.1 *
          MvPolynomial.X 1 ^ ab.2.1) * MvPolynomial.C γ)) =
        Polynomial.C ((p ab).coeff m * γ) * Polynomial.X ^ (expVal ab m) := by
      simp only [kronHom, expVal, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.smul_apply, smul_eq_mul, ← pow_mul, ← pow_add]; ring
    rw [hmap, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  let S : Finset ℕ := Finset.univ.biUnion fun ab ↦ (p ab).support.image (expVal ab)
  obtain ⟨ab_nz, hab_nz⟩ := hp
  obtain ⟨m_nz, hm_nz⟩ := MvPolynomial.support_nonempty.mpr hab_nz
  have hS_ne : S.Nonempty := ⟨expVal ab_nz m_nz, Finset.mem_biUnion.mpr
    ⟨ab_nz, Finset.mem_univ _, Finset.mem_image_of_mem _ hm_nz⟩⟩
  let W := S.max' hS_ne
  have hdeg_le : ∀ (r c : Fin d) (k : ℕ), k > W → (yMat r c).coeff k = 0 := fun r c k hk ↦ by
    rw [hy_coeff]; refine Finset.sum_eq_zero fun ab _ ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    have hle : expVal ab m ≤ W := Finset.le_max' S _
      (Finset.mem_biUnion.mpr ⟨ab, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    simp [show k ≠ expVal ab m by omega]
  obtain ⟨ab₀, _, hab₀_mem⟩ := Finset.mem_biUnion.mp (Finset.max'_mem S hS_ne)
  obtain ⟨m₀, hm₀_supp, hm₀_eq⟩ := Finset.mem_image.mp hab₀_mem
  have hm₀B := hm1_bound ab₀ m₀ hm₀_supp
  have hexp_inj : ∀ ab, ∀ m ∈ (p ab).support, W = expVal ab m → ab = ab₀ ∧ m = m₀ := by
    intro ab m hm heq; have hmB := hm1_bound ab m hm
    have heq' : expVal ab m = expVal ab₀ m₀ := heq.symm.trans hm₀_eq.symm
    have hdB : d * m 0 + ab.1.1 = d * m₀ 0 + ab₀.1.1 := by
      simpa only [expVal, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hmB,
        Nat.div_eq_of_lt hm₀B, add_zero] using congrArg (· / B) heq'
    have hmB' : d * m 1 + ab.2.1 = d * m₀ 1 + ab₀.2.1 := by
      simpa only [expVal, Nat.mul_add_mod, Nat.mod_eq_of_lt hmB,
        Nat.mod_eq_of_lt hm₀B] using congrArg (· % B) heq'
    have ha_eq : ab.1 = ab₀.1 := Fin.ext (by
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ab.1.2, Nat.mod_eq_of_lt ab₀.1.2] using
        congrArg (· % d) hdB)
    have hb_eq : ab.2 = ab₀.2 := Fin.ext (by
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ab.2.2, Nat.mod_eq_of_lt ab₀.2.2] using
        congrArg (· % d) hmB')
    have hm0 : m 0 = m₀ 0 := by
      simpa [Nat.mul_add_div hd, Nat.div_eq_of_lt ab.1.2, Nat.div_eq_of_lt ab₀.1.2] using
        congrArg (· / d) hdB
    have hm1 : m 1 = m₀ 1 := by
      simpa [Nat.mul_add_div hd, Nat.div_eq_of_lt ab.2.2, Nat.div_eq_of_lt ab₀.2.2] using
        congrArg (· / d) hmB'
    exact ⟨Prod.ext ha_eq hb_eq, Finsupp.ext fun i ↦ by fin_cases i <;> simp [hm0, hm1]⟩
  have hy_W : ∀ r c : Fin d, (yMat r c).coeff W =
      if (r.1 + ab₀.2.1) % d = c.1 then
        (p ab₀).coeff m₀ * symbolRoot d ^ (ab₀.1.1 * r.1) else 0 := fun r c ↦ by
    rw [hy_coeff, Finset.sum_eq_single ab₀]
    · rw [Finset.sum_eq_single m₀]
      · have hWeq : W = expVal ab₀ m₀ := hm₀_eq.symm
        simp [hWeq, mul_ite, mul_zero]
      · intro m hm hne; simp [show W ≠ expVal ab₀ m from fun h ↦ hne (hexp_inj ab₀ m hm h).2]
      · intro hm; exact absurd hm₀_supp hm
    · intro ab _ hab; refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp [show W ≠ expVal ab m from fun h ↦ hab (hexp_inj ab m hm h).1]
    · intro hab; exact absurd (Finset.mem_univ ab₀) hab
  let σ₀ : Equiv.Perm (Fin d) :=
    { toFun := fun r ↦ ⟨(r.1 + ab₀.2.1) % d, Nat.mod_lt _ hd⟩
      invFun := fun c ↦ ⟨(c.1 + (d - ab₀.2.1)) % d, Nat.mod_lt _ hd⟩
      left_inv := fun r ↦ Fin.ext (by
        dsimp only; have hb := ab₀.2.2; rw [Nat.mod_add_mod,
          show r.1 + ab₀.2.1 + (d - ab₀.2.1) = r.1 + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt r.2])
      right_inv := fun c ↦ Fin.ext (by
        dsimp only; have hb := ab₀.2.2; rw [Nat.mod_add_mod,
          show c.1 + (d - ab₀.2.1) + ab₀.2.1 = c.1 + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt c.2]) }
  intro hdet0
  have htop0 : yMat.det.coeff (d * W) = 0 := by
    dsimp [yMat]; rw [map_ringHom_det, hdet0, map_zero, Polynomial.coeff_zero]
  rw [Matrix.det_apply', poly_coeff_sum, Finset.sum_eq_single σ₀.symm] at htop0
  · have hc_prod := (coeff_prod_poly_top Finset.univ (fun i ↦ yMat (σ₀.symm i) i) W
      (fun i _ k hk ↦ hdeg_le (σ₀.symm i) i k hk)).2
    rw [Finset.card_univ, Fintype.card_fin] at hc_prod
    have hprod_nz : (∏ i : Fin d, (yMat (σ₀.symm i) i).coeff W) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rw [hy_W, show ((σ₀.symm i).1 + ab₀.2.1) % d = i.1 from
          congrArg Fin.val (σ₀.apply_symm_apply i)]
        simp only [↓reduceIte]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀_supp)
          (pow_ne_zero _ (symbolRoot_ne_zero d))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀.symm) with hs | hs
    · simp only [hs, Units.val_one, Int.cast_one, one_mul] at htop0
      exact hprod_nz (hc_prod ▸ htop0)
    · simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        Polynomial.coeff_neg, neg_eq_zero] at htop0
      exact hprod_nz (hc_prod ▸ htop0)
  · intro σ _ hσ
    have hc_prod := (coeff_prod_poly_top Finset.univ (fun i ↦ yMat (σ i) i) W
      (fun i _ k hk ↦ hdeg_le (σ i) i k hk)).2
    rw [Finset.card_univ, Fintype.card_fin] at hc_prod
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, σ i ≠ σ₀.symm i := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    have hne_mod : ((σ i₀).1 + ab₀.2.1) % d ≠ i₀.1 := fun hmod ↦ hi₀ <|
      (σ₀.symm_apply_apply (σ i₀)).symm.trans (congrArg σ₀.symm (Fin.ext hmod : σ₀ (σ i₀) = i₀))
    have hprod0 : ∏ i : Fin d, (yMat (σ i) i).coeff W = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hy_W]; simp [hne_mod])
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp only [hs, Units.val_one, Int.cast_one, one_mul, hc_prod, hprod0]
    · simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        Polynomial.coeff_neg, hc_prod, hprod0, neg_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Every nonzero element of `SymbolDivAlg d` is invertible in `SymbolDivAlg d`. -/
theorem isUnit_of_symbolDivAlg_ne_zero {d : ℕ} [Fact (1 ≤ d)]
    {x : SymbolDivAlg d} (hx : x ≠ 0) : IsUnit x := by
  classical
  have hd : 1 ≤ d := Fact.out
  obtain ⟨c, hc⟩ := exists_sum_smul_of_mem_span_range x.2
  have hfrac : ∀ ab : Fin d × Fin d, ∃ (p : MvPolynomial (Fin 2) ℂ)
      (q : nonZeroDivisors (MvPolynomial (Fin 2) ℂ)),
      (c ab : SymbolField) * algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (powSubst d q.1) =
      algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (powSubst d p) := fun ab ↦ by
    obtain ⟨r, hr⟩ := RingHom.mem_fieldRange.mp (c ab).2
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) ℂ)) r
    have hmap := congrArg (symbolCenterHom d) hpq
    simp only [map_mul, hr, symbolCenterHom_algebraMap] at hmap; exact ⟨p, q, hmap⟩
  choose p q hpq using hfrac
  let Q_prod : MvPolynomial (Fin 2) ℂ := ∏ ab : Fin d × Fin d, (q ab).1
  have hQp_nz : powSubst d Q_prod ≠ 0 := fun h0 ↦
    (Finset.prod_ne_zero_iff.mpr fun ab _ ↦ nonZeroDivisors.ne_zero (q ab).2)
      (powSubst_injective hd (h0.trans (map_zero _).symm))
  set Q_sf : SymbolField := algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (powSubst d Q_prod)
  have hQ_sf_nz : Q_sf ≠ 0 := fun h0 ↦ hQp_nz
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) SymbolField (h0.trans (map_zero _).symm))
  let P : Fin d × Fin d → MvPolynomial (Fin 2) ℂ := fun ab ↦
    p ab * ∏ ab' ∈ Finset.univ.erase ab, (q ab').1
  have hQ_mul : ∀ ab : Fin d × Fin d, Q_sf * (c ab : SymbolField) =
      algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (powSubst d (P ab)) := fun ab ↦ by
    have hsplit := (Finset.mul_prod_erase Finset.univ (fun ab' ↦ (q ab').1)
      (Finset.mem_univ ab)).symm
    dsimp only [Q_sf, Q_prod, P]; rw [hsplit, map_mul, map_mul, map_mul, map_mul]
    set q_rest := algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField
      (powSubst d (∏ ab' ∈ Finset.univ.erase ab, (q ab').1))
    calc (algebraMap _ SymbolField (powSubst d (q ab).1) * q_rest) * (c ab : SymbolField)
        = ((c ab : SymbolField) * algebraMap _ SymbolField (powSubst d (q ab).1)) *
            q_rest := by ring
      _ = _ := by rw [hpq ab]
  have hQx : Q_sf • x.1 = (∑ ab : Fin d × Fin d, powSubst d (P ab) • polyBasisMat d ab).map
      (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField) := by
    rw [hc, Finset.smul_sum]; ext r col
    rw [Matrix.sum_apply, Matrix.map_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    change Q_sf * ((c ab : SymbolField) * symbolBasis d ab r col) = _
    rw [← mul_assoc, hQ_mul ab, ← map_polyBasisMat hd ab, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, ← map_mul]
  have hP_nz : ∃ ab, P ab ≠ 0 := by
    by_contra hall; push Not at hall
    rcases smul_eq_zero.mp (by simp [hQx, hall] : Q_sf • x.1 = 0) with hQ | hx0
    · exact hQ_sf_nz hQ
    · exact hx (Subtype.ext hx0)
  have hdet_Q : (Q_sf • x.1).det ≠ 0 := by
    rw [hQx, map_ringHom_det]; exact fun h0 ↦ det_polySymbol_ne_zero hd P hP_nz
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) SymbolField (h0.trans (map_zero _).symm))
  rw [Matrix.det_smul, Fintype.card_fin] at hdet_Q
  have hu_mat : IsUnit x.1 :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_Q))
  let instFD : FiniteDimensional (symbolCenterSubfield d) (SymbolDivAlg d).toSubmodule :=
    Module.Finite.span_of_finite (symbolCenterSubfield d) (Set.finite_range (symbolBasis d))
  let Lx : (SymbolDivAlg d).toSubmodule →ₗ[symbolCenterSubfield d]
      (SymbolDivAlg d).toSubmodule :=
    { toFun := fun y ↦ ⟨x.1 * y.1, (SymbolDivAlg d).mul_mem x.2 y.2⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (Matrix.mul_add x.1 y₁.1 y₂.1)
      map_smul' := fun r y ↦ Subtype.ext (by
        change x.1 * (r : SymbolField) • y.1 = (r : SymbolField) • (x.1 * y.1)
        exact mul_smul_comm _ _ _) }
  have hLx_inj : Function.Injective Lx := by
    rcases hu_mat with ⟨ux, hux⟩; intro y₁ y₂ hy; apply Subtype.ext
    have h1 : x.1 * y₁.1 = x.1 * y₂.1 := congrArg Subtype.val hy
    rw [← hux] at h1
    simpa [← Matrix.mul_assoc] using
      congrArg (fun M ↦ (↑ux⁻¹ : Matrix (Fin d) (Fin d) SymbolField) * M) h1
  obtain ⟨y, hxy⟩ := LinearMap.surjective_of_injective hLx_inj ⟨1, (SymbolDivAlg d).one_mem⟩
  exact ⟨⟨x, y, Subtype.ext (congrArg Subtype.val hxy),
    Subtype.ext (mul_eq_one_comm.mp (congrArg Subtype.val hxy))⟩, rfl⟩

/-- Division ring structure on the degree-`d` symbol division algebra `SymbolDivAlg d`. -/
noncomputable instance instDivisionRingSymbolDivAlg (d : ℕ) [Fact (1 ≤ d)] :
    DivisionRing (SymbolDivAlg d) :=
  { (inferInstance : Ring (SymbolDivAlg d)) with
    inv := Ring.inverse
    exists_pair_ne := by
      have hd : 1 ≤ d := Fact.out
      exact ⟨0, 1, fun h01 ↦ zero_ne_one
        (congrArg (fun M : SymbolDivAlg d ↦ M.1 ⟨0, hd⟩ ⟨0, hd⟩) h01)⟩
    mul_inv_cancel := fun a ha ↦ Ring.mul_inverse_cancel a (isUnit_of_symbolDivAlg_ne_zero ha)
    inv_zero := Ring.inverse_zero _
    nnqsmul := _, nnqsmul_def := fun _ _ ↦ rfl, qsmul := _, qsmul_def := fun _ _ ↦ rfl }

/-- The `SymbolField`-span of `SymbolDivAlg d` equals `Matrix (Fin d) (Fin d) SymbolField`. -/
theorem span_symbolDivAlg_eq_top (d : ℕ) [Fact (1 ≤ d)] :
    Submodule.span SymbolField (SymbolDivAlg d : Set (Matrix (Fin d) (Fin d) SymbolField)) = ⊤ := by
  classical
  have hd : 1 ≤ d := Fact.out
  let S := Submodule.span SymbolField (SymbolDivAlg d : Set (Matrix (Fin d) (Fin d) SymbolField))
  set s_sf : SymbolField := algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 0)
  set t_sf : SymbolField := algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (MvPolynomial.X 1)
  have hs_nz : s_sf ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero (0 : Fin 2)
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) SymbolField (h0.trans (map_zero _).symm))
  have ht_nz : t_sf ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero (1 : Fin 2)
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) SymbolField (h0.trans (map_zero _).symm))
  have hsingle_mem : ∀ r c : Fin d, Matrix.single r c (1 : SymbolField) ∈ S := fun r c ↦ by
    let b : Fin d := ⟨(c.1 + (d - r.1)) % d, Nat.mod_lt _ hd⟩
    have hrb : (r.1 + b.1) % d = c.1 := by
      dsimp [b]; rw [Nat.add_mod_mod, show r.1 + (c.1 + (d - r.1)) = c.1 + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
    have hd_sf_nz : (d : SymbolField) ≠ 0 := by
      rw [← map_natCast (algebraMap ℂ SymbolField) d]
      exact fun h0 ↦ Nat.cast_ne_zero.mpr (by omega : d ≠ 0)
        ((algebraMap ℂ SymbolField).injective (h0.trans (map_zero _).symm))
    let coeffA (a : Fin d) : SymbolField :=
      algebraMap ℂ SymbolField ((symbolRoot d)⁻¹ ^ (a.1 * r.1)) * s_sf⁻¹ ^ a.1 * t_sf⁻¹ ^ b.1
    have hsum_eq : ((d : SymbolField)⁻¹ • ∑ a : Fin d, coeffA a • symbolBasis d (a, b) :
        Matrix (Fin d) (Fin d) SymbolField) = Matrix.single r c 1 := by
      ext i j; rw [Matrix.smul_apply, Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, single_apply]
      have entry_eq : ∀ a : Fin d, symbolBasis d (a, b) i j =
          if (i.1 + b.1) % d = j.1 then
            s_sf ^ a.1 * t_sf ^ b.1 * algebraMap ℂ SymbolField (symbolRoot d ^ (a.1 * i.1))
          else 0 := fun a ↦ by
        rw [symbolBasis, symbolMatU_pow_mul_symbolMatV_pow hd, Matrix.smul_apply, Matrix.map_apply,
          clockC_mul_shiftC_apply, smul_eq_mul, map_mul, map_pow, map_pow]
        split_ifs <;> simp [s_sf, t_sf]
      simp_rw [entry_eq]
      by_cases hij : (i.1 + b.1) % d = j.1
      · simp only [hij, ↓reduceIte]
        have hcancel : ∀ a : Fin d, coeffA a * (s_sf ^ a.1 * t_sf ^ b.1 *
            algebraMap ℂ SymbolField (symbolRoot d ^ (a.1 * i.1))) =
            algebraMap ℂ SymbolField ((symbolRoot d ^ i.1 * (symbolRoot d)⁻¹ ^ r.1) ^ a.1) := by
          intro a; dsimp only [coeffA]
          have hs_c : s_sf⁻¹ ^ a.1 * s_sf ^ a.1 = 1 :=
            inv_pow s_sf a.1 ▸ inv_mul_cancel₀ (pow_ne_zero a.1 hs_nz)
          have ht_c : t_sf⁻¹ ^ b.1 * t_sf ^ b.1 = 1 :=
            inv_pow t_sf b.1 ▸ inv_mul_cancel₀ (pow_ne_zero b.1 ht_nz)
          have hroot_c : (symbolRoot d)⁻¹ ^ (a.1 * r.1) * symbolRoot d ^ (a.1 * i.1) =
              (symbolRoot d ^ i.1 * (symbolRoot d)⁻¹ ^ r.1) ^ a.1 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i.1 a.1, mul_comm r.1 a.1, mul_comm]
          calc _ = (s_sf⁻¹ ^ a.1 * s_sf ^ a.1) * (t_sf⁻¹ ^ b.1 * t_sf ^ b.1) *
                (algebraMap ℂ SymbolField ((symbolRoot d)⁻¹ ^ (a.1 * r.1)) *
                  algebraMap ℂ SymbolField (symbolRoot d ^ (a.1 * i.1))) := by ring
            _ = _ := by rw [hs_c, ht_c, one_mul, one_mul, ← map_mul, hroot_c]
        simp_rw [hcancel, ← map_sum]
        set ω : ℂ := symbolRoot d ^ i.1 * (symbolRoot d)⁻¹ ^ r.1
        rw [Fin.sum_univ_eq_sum_range (fun a ↦ ω ^ a) d]
        by_cases hir : r = i
        · subst hir; cases Fin.ext (hrb.symm.trans hij)
          simp [ω, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (symbolRoot_ne_zero d)),
            map_natCast, inv_mul_cancel₀ hd_sf_nz]
        · simp only [show ¬ (r = i ∧ c = j) from fun h ↦ hir h.1, ↓reduceIte]
          have hω_ne1 : ω ≠ 1 := fun h1 ↦ hir <| ((symbolRoot_pow_eq_iff hd i r).mp <| by
            have hm := congrArg (· * symbolRoot d ^ r.1) h1; dsimp [ω] at hm
            rwa [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (symbolRoot_ne_zero d)),
              mul_one, one_mul] at hm).symm
          have hωd : ω ^ d = 1 := by
            dsimp [ω]; rw [mul_pow, ← pow_mul, mul_comm i.1 d, pow_mul, symbolRoot_pow_self hd,
              one_pow, one_mul, ← pow_mul, mul_comm r.1 d, pow_mul, inv_pow,
              symbolRoot_pow_self hd, inv_one, one_pow]
          have hgeom := geom_sum_mul ω d; rw [hωd, sub_self] at hgeom
          simp [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne1)]
      · simp [hij, show ¬ (r = i ∧ c = j) by rintro ⟨rfl, rfl⟩; exact hij hrb]
    rw [← hsum_eq]; refine S.smul_mem _ (S.sum_mem fun a _ ↦ S.smul_mem _ ?_)
    exact Submodule.subset_span (Submodule.subset_span ⟨(a, b), rfl⟩)
  rw [eq_top_iff]; intro M _
  have hM : M = ∑ r : Fin d, ∑ c : Fin d, M r c • Matrix.single r c (1 : SymbolField) := by
    ext i j; rw [Matrix.sum_apply]; simp_rw [Matrix.sum_apply, Matrix.smul_apply, single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj; simp [hcj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro r _ hri; exact Finset.sum_eq_zero fun c _ ↦ by simp [hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hM]; exact S.sum_mem fun r _ ↦ S.sum_mem fun c _ ↦ S.smul_mem (M r c) (hsingle_mem r c)

end SymbolDivisionAlgebra

end Matrix
