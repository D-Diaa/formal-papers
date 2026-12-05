module

public import PaperLib.InformationTheory.EntanglementAssistedCode.EntanglementAssisted
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The Quantum Singleton Bound for Entanglement-Assisted Quantum Codes

This module establishes the Lai–Ashikhmin Quantum Singleton Bound `k + 2 * (d - 1) ≤ n + c` for
`[[n, k, d; c]]_q` Entanglement-Assisted Quantum Error-Correcting Codes in the pure-channel
bipartite regime `2 * (d - 1) ≤ n`, via finite-qudit clock-and-shift Weyl operator Parseval
duality on `EAQuditSpace Q ι c`.

## Main declarations

* `EntanglementAssisted.localWeylMat`: register-local clock-and-shift Weyl unitary matrices on a
  subset `T : Finset (ι ⊕ Fin c)`.
* `EntanglementAssisted.weylTraceSum`: Rains–Grassl Weyl weight enumerator
  `∑ α, ‖∑ m, ⟨b_m, W_α b_m⟩‖ ^ 2` of a code subspace `C`.
* `EntanglementAssisted.weylTraceSum_complement_of_detectsChannelErrors`: bipartite complement
  duality `(q ^ |Tᶜ|) * weylTraceSum hq C T = K * (q ^ |T|) * weylTraceSum hq C Tᶜ` for any
  register subset `T` on Alice's channel of size `≤ t` when `C` detects `t` channel errors.
* `EntanglementAssisted.eaqecc_singleton_bound_finrank` and
  `EntanglementAssisted.eaqecc_singleton_bound`: the Quantum Singleton Bound
  `Module.finrank ℂ C ≤ |Q| ^ (|ι| + c - 2 * (d - 1))` and `k + 2 * (d - 1) ≤ n + c`.
-/

public section

noncomputable section

open scoped Matrix ComplexOrder

namespace EntanglementAssisted

section QuantumSingletonBound

/-- Equivalence `Q ≃ ZMod (Fintype.card Q)` for a finite alphabet `Q` with `1 < |Q|`. -/
def quditToZMod {Q : Type*} [Fintype Q] (hq : 1 < Fintype.card Q) :
    Q ≃ ZMod (Fintype.card Q) := let _ : NeZero (Fintype.card Q) := ⟨by omega⟩
  (Fintype.equivFin Q).trans
    { toFun := fun i ↦ (i.1 : ZMod (Fintype.card Q))
      invFun := fun x ↦ ⟨ZMod.val x, ZMod.val_lt x⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }

/-- Single-site generalized clock-and-shift Weyl orthogonality over `ZMod N` (`[NeZero N]`):
`∑ (a, b), W(a, b)_{u, v} * star W(a, b)_{u', v'} = if u = u' ∧ v = v' then N else 0`. -/
theorem sum_singleSite_zmodWeyl (N : ℕ) [NeZero N] (u v u' v' : ZMod N) :
    (∑ ab : ZMod N × ZMod N,
      (if u = v + ab.1 then ZMod.stdAddChar (ab.2 * v) else 0) *
        star (if u' = v' + ab.1 then ZMod.stdAddChar (ab.2 * v') else 0)) =
      if u = u' ∧ v = v' then (N : ℂ) else 0 := by
  have hchar : 0 < ringChar (ZMod N) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (u - v)]
  · dsimp only
    have huv : u = v + (u - v) := by ring
    simp_rw [ite_eq_left huv]
    by_cases heq : u' = v' + (u - v)
    · simp_rw [ite_eq_left heq]
      have hprod (b : ZMod N) :
          ZMod.stdAddChar (b * v) * star (ZMod.stdAddChar (b * v')) =
            ZMod.stdAddChar (b * (v - v')) := by
        rw [RCLike.star_def, AddChar.starComp_apply hchar, AddChar.inv_apply,
          ← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hprod]
      rw [AddChar.sum_mulShift (v - v') (ZMod.isPrimitive_stdAddChar N), ZMod.card]
      by_cases hvv : v = v'
      · subst hvv
        have huu : u' = u := by linear_combination heq
        simp [huu]
      · have hsub_ne : v - v' ≠ 0 := sub_ne_zero.mpr hvv
        simp [hvv, hsub_ne]
    · have hfalse : ¬ (u = u' ∧ v = v') := by
        rintro ⟨rfl, rfl⟩
        exact heq (by ring)
      simp [heq, hfalse]
  · intro a _ ha
    have hnot : u ≠ v + a := fun h ↦ ha (by linear_combination h.symm)
    simp [hnot]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Multi-register generalized clock-and-shift Weyl matrix on `EAQuditSpace Q ι c` indexed by a
phase-space assignment `α : T → ZMod q × ZMod q` on a register subset `T : Finset (ι ⊕ Fin c)`. -/
def localWeylMat {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (hq : 1 < Fintype.card Q) (T : Finset (ι ⊕ Fin c))
    (α : T → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) :
    Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ :=
  let _ : NeZero (Fintype.card Q) := ⟨by omega⟩
  let φ := quditToZMod hq
  fun x y ↦
    ∏ j : ι ⊕ Fin c,
      if hj : j ∈ T then
        if φ (x j) = φ (y j) + (α ⟨j, hj⟩).1 then
          ZMod.stdAddChar ((α ⟨j, hj⟩).2 * φ (y j))
        else 0
      else
        @ite ℂ (x j = y j) (Classical.propDecidable _) 1 0

/-- `eaMatOp (localWeylMat hq T α)` is supported on the register subset `T`. -/
theorem isRegisterSupportedOn_localWeylMat {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c
    : ℕ}
    (hq : 1 < Fintype.card Q) (T : Finset (ι ⊕ Fin c))
    (α : T → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) :
    IsRegisterSupportedOn T (eaMatOp (localWeylMat hq T α)) := by
  classical
  let _ : NeZero (Fintype.card Q) := ⟨by omega⟩
  let φ := quditToZMod hq
  rw [isRegisterSupportedOn_def]
  refine ⟨fun xT yT ↦
    ∏ j : T,
      if φ (xT j) = φ (yT j) + (α j).1 then
        ZMod.stdAddChar ((α j).2 * φ (yT j))
      else 0, fun x y ↦ ?_⟩
  rw [eaOpMat_eaMatOp]
  dsimp [localWeylMat]
  by_cases hout : ∀ j, j ∉ T → x j = y j
  · rw [ite_eq_left hout]
    rw [← Finset.prod_subset T.subset_univ fun j _ hj ↦ by simp [hj, hout j hj]]
    symm
    refine Finset.prod_bij (fun (j : T) _ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun ⟨j, hj⟩ _ ↦ ?_
    simp [hj, φ]
  · rw [ite_eq_right hout]
    push Not at hout
    obtain ⟨j₀, hj₀, hne₀⟩ := hout
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [hj₀, hne₀]

/-- Multi-site Parseval product identity for `localWeylMat`: summing
`W(α)_{x, y} * star W(α)_{x', y'}` over all `α : T → ZMod q × ZMod q` yields `q ^ |T|` when
`(x_j = x'_j ∧ y_j = y'_j)` on `T` and `(x_j = y_j ∧ x'_j = y'_j)` outside `T`, and `0` else. -/
theorem sum_localWeylMat_mul_star {Q ι : Type*} [Fintype Q] [NeZero (Fintype.card Q)]
    [Fintype ι] [DecidableEq Q] [DecidableEq ι] {c : ℕ}
    (hq : 1 < Fintype.card Q) (T : Finset (ι ⊕ Fin c))
    (x y x' y' : (ι ⊕ Fin c) → Q) :
    (∑ α : T → ZMod (Fintype.card Q) × ZMod (Fintype.card Q),
      localWeylMat hq T α x y * star (localWeylMat hq T α x' y')) =
      if (∀ j ∈ T, x j = x' j ∧ y j = y' j) ∧ (∀ j, j ∉ T → x j = y j ∧ x' j = y' j) then
        ((Fintype.card Q : ℂ) ^ T.card)
      else 0 := by
  let N := Fintype.card Q
  let _ : NeZero N := ⟨by omega⟩
  let φ := quditToZMod hq
  by_cases hout : ∀ j, j ∉ T → x j = y j ∧ x' j = y' j
  · have hterm (α : T → ZMod N × ZMod N) :
        localWeylMat hq T α x y * star (localWeylMat hq T α x' y') =
          ∏ j : T,
            ((if φ (x j.1) = φ (y j.1) + (α j).1 then
                ZMod.stdAddChar ((α j).2 * φ (y j.1)) else 0) *
              star (if φ (x' j.1) = φ (y' j.1) + (α j).1 then
                ZMod.stdAddChar ((α j).2 * φ (y' j.1)) else 0)) := by
      have h1 : localWeylMat hq T α x y =
          ∏ j : T, if φ (x j.1) = φ (y j.1) + (α j).1 then
            ZMod.stdAddChar ((α j).2 * φ (y j.1)) else 0 := by
        dsimp [localWeylMat]
        rw [← Finset.prod_subset T.subset_univ fun j _ hj ↦ by simp [hj, (hout j hj).1]]
        symm
        refine Finset.prod_bij (fun (j : T) _ ↦ j.1) (fun j _ ↦ j.2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun ⟨j, hj⟩ _ ↦ ?_
        simp [hj, φ]
      have h2 : localWeylMat hq T α x' y' =
          ∏ j : T, if φ (x' j.1) = φ (y' j.1) + (α j).1 then
            ZMod.stdAddChar ((α j).2 * φ (y' j.1)) else 0 := by
        dsimp [localWeylMat]
        rw [← Finset.prod_subset T.subset_univ fun j _ hj ↦ by simp [hj, (hout j hj).2]]
        symm
        refine Finset.prod_bij (fun (j : T) _ ↦ j.1) (fun j _ ↦ j.2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun ⟨j, hj⟩ _ ↦ ?_
        simp [hj, φ]
      rw [h1, h2, RCLike.star_def, map_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (j : T) (ab : ZMod N × ZMod N) ↦
      (if φ (x j.1) = φ (y j.1) + ab.1 then ZMod.stdAddChar (ab.2 * φ (y j.1)) else 0) *
        star (if φ (x' j.1) = φ (y' j.1) + ab.1 then
          ZMod.stdAddChar (ab.2 * φ (y' j.1)) else 0))]
    have hsite (j : T) :
        (∑ ab : ZMod N × ZMod N,
          (if φ (x j.1) = φ (y j.1) + ab.1 then ZMod.stdAddChar (ab.2 * φ (y j.1)) else 0) *
            star (if φ (x' j.1) = φ (y' j.1) + ab.1 then
              ZMod.stdAddChar (ab.2 * φ (y' j.1)) else 0)) =
          if x j.1 = x' j.1 ∧ y j.1 = y' j.1 then (N : ℂ) else 0 := by
      rw [sum_singleSite_zmodWeyl N (φ (x j.1)) (φ (y j.1)) (φ (x' j.1)) (φ (y' j.1))]
      simp [φ.injective.eq_iff]
    simp_rw [hsite]
    by_cases hin : ∀ j ∈ T, x j = x' j ∧ y j = y' j
    · have hboth : (∀ j ∈ T, x j = x' j ∧ y j = y' j) ∧
          (∀ j, j ∉ T → x j = y j ∧ x' j = y' j) := ⟨hin, hout⟩
      rw [ite_eq_left hboth]
      have hin' (j : T) : x j.1 = x' j.1 ∧ y j.1 = y' j.1 := hin j.1 j.2
      simp [hin', N]
    · have hnotboth : ¬ ((∀ j ∈ T, x j = x' j ∧ y j = y' j) ∧
          (∀ j, j ∉ T → x j = y j ∧ x' j = y' j)) := fun h ↦ hin h.1
      rw [ite_eq_right hnotboth]
      push Not at hin
      obtain ⟨j₀, hj₀, hne₀⟩ := hin
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀⟩) ?_
      have hnot : ¬ (x j₀ = x' j₀ ∧ y j₀ = y' j₀) := fun h ↦ hne₀ h.1 h.2
      simp [hnot]
  · have hnotboth : ¬ ((∀ j ∈ T, x j = x' j ∧ y j = y' j) ∧
        (∀ j, j ∉ T → x j = y j ∧ x' j = y' j)) := fun h ↦ hout h.2
    rw [ite_eq_right hnotboth]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    push Not at hout
    obtain ⟨j₀, hj₀, hne₀⟩ := hout
    by_cases hxy : x j₀ = y j₀
    · have hx'y' : x' j₀ ≠ y' j₀ := hne₀ hxy
      have h2 : localWeylMat hq T α x' y' = 0 := by
        dsimp [localWeylMat]
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, hx'y'])
      rw [h2, star_zero, mul_zero]
    · have h1 : localWeylMat hq T α x y = 0 := by
        dsimp [localWeylMat]
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, hxy])
      rw [h1, zero_mul]

/-- Embedding `(T₁ → ZMod q × ZMod q) → (T₂ → ZMod q × ZMod q)` by padding with `(0, 0)` outside
`T₁`, for `T₁ ⊆ T₂`. -/
def padWeylIdx {Q ι : Type*} [Fintype Q] [DecidableEq ι] {c : ℕ}
    (T₁ T₂ : Finset (ι ⊕ Fin c)) :
    (T₁ → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) →
      (T₂ → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) :=
  fun α j ↦ if hj : j.1 ∈ T₁ then α ⟨j.1, hj⟩ else (0, 0)

/-- `padWeylIdx T₁ T₂` preserves `localWeylMat`. -/
theorem localWeylMat_padWeylIdx {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (hq : 1 < Fintype.card Q) {T₁ T₂ : Finset (ι ⊕ Fin c)} (hsub : T₁ ⊆ T₂)
    (α : T₁ → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) :
    localWeylMat hq T₂ (padWeylIdx T₁ T₂ α) = localWeylMat hq T₁ α := by
  let _ : NeZero (Fintype.card Q) := ⟨by omega⟩
  let φ := quditToZMod hq
  ext x y
  dsimp only [localWeylMat]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj₁ : j ∈ T₁
  · have hj₂ : j ∈ T₂ := hsub hj₁
    have hpad : padWeylIdx T₁ T₂ α ⟨j, hj₂⟩ = α ⟨j, hj₁⟩ := dite_eq_left hj₁
    rw [dite_eq_left hj₂, dite_eq_left hj₁, hpad]
  · by_cases hj₂ : j ∈ T₂
    · have hpad : padWeylIdx T₁ T₂ α ⟨j, hj₂⟩ = (0, 0) := dite_eq_right hj₁
      rw [dite_eq_left hj₂, dite_eq_right hj₁, hpad]
      dsimp only
      rw [add_zero, zero_mul, AddChar.map_zero_eq_one]
      by_cases hxy : x j = y j
      · rw [ite_eq_left (congrArg φ hxy), ite_eq_left hxy]
      · rw [ite_eq_right (fun hc ↦ hxy (φ.injective hc)), ite_eq_right hxy]
    · rw [dite_eq_right hj₂, dite_eq_right hj₁]

/-- `padWeylIdx T₁ T₂` is injective. -/
theorem injective_padWeylIdx {Q ι : Type*} [Fintype Q] [DecidableEq ι] {c : ℕ}
    {T₁ T₂ : Finset (ι ⊕ Fin c)}
    (hsub : T₁ ⊆ T₂) :
    Function.Injective (padWeylIdx (Q := Q) T₁ T₂) := by
  intro α₁ α₂ h
  ext1 ⟨j, hj⟩
  have hj₂ : j ∈ T₂ := hsub hj
  have h1 := congrFun h ⟨j, hj₂⟩
  dsimp only [padWeylIdx] at h1
  rwa [dite_eq_left hj, dite_eq_left hj] at h1

/-- The unnormalized Weyl expectation-norm functional
`weylTraceSum hq C T = ∑ α : T → ZMod q × ZMod q, ‖∑ m, ⟪b m, W(α) (b m)⟫‖²` of a subspace `C`. -/
def weylTraceSum {Q ι : Type*} [Fintype Q] [NeZero (Fintype.card Q)] [Fintype ι] [DecidableEq ι] {c
    : ℕ}
    (hq : 1 < Fintype.card Q) (C : Submodule ℂ (EAQuditSpace Q ι c))
    (T : Finset (ι ⊕ Fin c)) : ℝ := let K := Module.finrank ℂ C
  let b : OrthonormalBasis (Fin K) ℂ C := stdOrthonormalBasis ℂ C
  ∑ α : T → ZMod (Fintype.card Q) × ZMod (Fintype.card Q),
    ‖∑ m : Fin K, inner ℂ (b m : EAQuditSpace Q ι c)
      (eaMatOp (localWeylMat hq T α) (b m : EAQuditSpace Q ι c))‖ ^ 2

/-- Subset monotonicity of `weylTraceSum`: if `T₁ ⊆ T₂`, then
`weylTraceSum hq C T₁ ≤ weylTraceSum hq C T₂`. -/
theorem weylTraceSum_mono {Q ι : Type*} [Fintype Q] [NeZero (Fintype.card Q)] [Fintype ι]
    [DecidableEq ι]
    {c : ℕ}
    (hq : 1 < Fintype.card Q) (C : Submodule ℂ (EAQuditSpace Q ι c))
    {T₁ T₂ : Finset (ι ⊕ Fin c)} (hsub : T₁ ⊆ T₂) :
    weylTraceSum hq C T₁ ≤ weylTraceSum hq C T₂ := by
  dsimp [weylTraceSum]
  let emb : (T₁ → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) ↪
      (T₂ → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) :=
    ⟨padWeylIdx T₁ T₂, injective_padWeylIdx hsub⟩
  have heq :
      (∑ α : T₁ → ZMod (Fintype.card Q) × ZMod (Fintype.card Q),
        ‖∑ m : Fin (Module.finrank ℂ C), inner ℂ (stdOrthonormalBasis ℂ C m : EAQuditSpace Q ι c)
          (eaMatOp (localWeylMat hq T₁ α)
            (stdOrthonormalBasis ℂ C m : EAQuditSpace Q ι c))‖ ^ 2) =
      ∑ β ∈ Finset.univ.map emb,
        ‖∑ m : Fin (Module.finrank ℂ C), inner ℂ (stdOrthonormalBasis ℂ C m : EAQuditSpace Q ι c)
          (eaMatOp (localWeylMat hq T₂ β)
            (stdOrthonormalBasis ℂ C m : EAQuditSpace Q ι c))‖ ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [emb, localWeylMat_padWeylIdx hq hsub α]
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- At `T = ∅`, `weylTraceSum hq C ∅ = (Module.finrank ℂ C : ℝ) ^ 2`. -/
theorem weylTraceSum_empty {Q ι : Type*} [Fintype Q] [NeZero (Fintype.card Q)] [Fintype ι]
    [DecidableEq ι]
    {c : ℕ}
    (hq : 1 < Fintype.card Q) (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    weylTraceSum hq C ∅ = (Module.finrank ℂ C : ℝ) ^ 2 := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  dsimp only [weylTraceSum]
  rw [Finset.univ_unique, Finset.sum_singleton]
  have h1 (α₀ : (∅ : Finset (ι ⊕ Fin c)) → ZMod (Fintype.card Q) × ZMod (Fintype.card Q)) :
      localWeylMat hq (∅ : Finset (ι ⊕ Fin c)) α₀ = 1 := by
    ext x y
    dsimp [localWeylMat]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Matrix.one_apply_ne hxy]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  have hid : eaMatOp (1 : Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ) =
      (LinearMap.id : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) := by
    apply Function.LeftInverse.injective eaMatOp_eaOpMat
    ext x y
    rw [eaOpMat_eaMatOp, eaOpMat_apply]
    simp [Matrix.one_apply]
  rw [h1, hid]
  have hinner (m : Fin (Module.finrank ℂ C)) :
      inner ℂ (stdOrthonormalBasis ℂ C m : EAQuditSpace Q ι c)
        ((LinearMap.id : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c)
          (stdOrthonormalBasis ℂ C m : EAQuditSpace Q ι c)) = 1 := by
    simpa only [LinearMap.id_apply, Submodule.coe_inner] using
      (stdOrthonormalBasis ℂ C).inner_eq_one m
  simp_rw [hinner]
  simp

/-- Positivity of `weylTraceSum hq C T` whenever `1 ≤ Module.finrank ℂ C`. -/
theorem weylTraceSum_pos {Q ι : Type*} [Fintype Q] [NeZero (Fintype.card Q)] [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (hq : 1 < Fintype.card Q) {C : Submodule ℂ (EAQuditSpace Q ι c)}
    (hK : 1 ≤ Module.finrank ℂ C) (T : Finset (ι ⊕ Fin c)) :
    0 < weylTraceSum hq C T := by
  have h0 : 0 < weylTraceSum hq C ∅ := by
    rw [weylTraceSum_empty hq C]
    have : (1 : ℝ) ≤ (Module.finrank ℂ C : ℝ) := Nat.one_le_cast.mpr hK
    positivity
  exact lt_of_lt_of_le h0 (weylTraceSum_mono hq C (Finset.empty_subset T))

/-- Closed-form matrix expansion of `(weylTraceSum hq C U : ℂ)` in terms of the projector `P`. -/
theorem ofReal_weylTraceSum_eq {Q ι : Type*} [Fintype Q] [NeZero (Fintype.card Q)]
    [Fintype ι] [DecidableEq Q] [DecidableEq ι] {c : ℕ}
    (hq : 1 < Fintype.card Q) (C : Submodule ℂ (EAQuditSpace Q ι c))
    (U : Finset (ι ⊕ Fin c)) :
    let K := Module.finrank ℂ C
    let b : OrthonormalBasis (Fin K) ℂ C := stdOrthonormalBasis ℂ C
    let P : ((ι ⊕ Fin c) → Q) → ((ι ⊕ Fin c) → Q) → ℂ :=
      fun x y ↦ ∑ m : Fin K,
        (b m : EAQuditSpace Q ι c).ofLp x * star ((b m : EAQuditSpace Q ι c).ofLp y)
    (weylTraceSum hq C U : ℂ) =
      ((Fintype.card Q : ℂ) ^ U.card) *
        ∑ x : (ι ⊕ Fin c) → Q, ∑ y : (ι ⊕ Fin c) → Q,
        ∑ x' : (ι ⊕ Fin c) → Q, ∑ y' : (ι ⊕ Fin c) → Q,
          if (∀ j ∈ U, x j = x' j ∧ y j = y' j) ∧
              (∀ j, j ∉ U → x j = y j ∧ x' j = y' j) then
            P y x * star (P y' x')
          else 0 := by
  intro K b P
  let q := Fintype.card Q
  let _ : NeZero q := ⟨by omega⟩
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
  have htr (α : U → ZMod q × ZMod q) :
      (∑ m : Fin K, inner ℂ (b m : EAQuditSpace Q ι c)
        (eaMatOp (localWeylMat hq U α) (b m : EAQuditSpace Q ι c))) =
        ∑ x, ∑ y, P y x * localWeylMat hq U α x y := by
    simp_rw [inner_eaMatOp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [P]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  dsimp only [weylTraceSum, K, b, q] at htr ⊢
  rw [Complex.ofReal_sum]
  simp_rw [hnorm_sq, htr]
  have hexp (α : U → ZMod q × ZMod q) :
      (∑ x, ∑ y, P y x * localWeylMat hq U α x y) *
        star (∑ x', ∑ y', P y' x' * localWeylMat hq U α x' y') =
      ∑ x, ∑ y, ∑ x', ∑ y',
        (P y x * star (P y' x')) *
          (localWeylMat hq U α x y * star (localWeylMat hq U α x' y')) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    simp only [star_mul]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]
    arg 2; ext y; rw [Finset.sum_comm]
    arg 2; ext x'; rw [Finset.sum_comm]
  have hinner_sum (x y x' y' : (ι ⊕ Fin c) → Q) :
      (∑ α : U → ZMod q × ZMod q,
        (P y x * star (P y' x')) *
          (localWeylMat hq U α x y * star (localWeylMat hq U α x' y'))) =
      (q : ℂ) ^ U.card *
        if (∀ j ∈ U, x j = x' j ∧ y j = y' j) ∧
            (∀ j, j ∉ U → x j = y j ∧ x' j = y' j) then
          P y x * star (P y' x')
        else 0 := by
    rw [← Finset.mul_sum, sum_localWeylMat_mul_star hq U x y x' y']
    split_ifs <;> ring
  have h4 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦
    (Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) ↦
      (Finset.sum_congr rfl fun x' (_ : x' ∈ Finset.univ) ↦
        Finset.sum_congr rfl fun y' (_ : y' ∈ Finset.univ) ↦ hinner_sum x y x' y'))
  rw [h4]
  simp only [← Finset.mul_sum]
  rfl

private lemma ofReal_sum_norm_sq_inner_localWeylMat {Q ι : Type*} [Fintype Q] [DecidableEq Q]
    [NeZero (Fintype.card Q)] [Fintype ι] [DecidableEq ι] {c K : ℕ} (hq : 1 < Fintype.card Q)
    {C : Submodule ℂ (EAQuditSpace Q ι c)} (b : OrthonormalBasis (Fin K) ℂ C)
    (T : Finset (ι ⊕ Fin c)) :
    let q := Fintype.card Q
    let P : ((ι ⊕ Fin c) → Q) → ((ι ⊕ Fin c) → Q) → ℂ :=
      fun x y ↦ ∑ m : Fin K,
        (b m : EAQuditSpace Q ι c).ofLp x * star ((b m : EAQuditSpace Q ι c).ofLp y)
    ((∑ α : T → ZMod q × ZMod q, ∑ m₁ : Fin K, ∑ m₂ : Fin K,
      ‖inner ℂ (b m₁ : EAQuditSpace Q ι c)
        (eaMatOp (localWeylMat hq T α) (b m₂ : EAQuditSpace Q ι c))‖ ^ 2 : ℝ) : ℂ) =
    ((q : ℂ) ^ T.card) *
      ∑ x : (ι ⊕ Fin c) → Q, ∑ y : (ι ⊕ Fin c) → Q,
      ∑ x' : (ι ⊕ Fin c) → Q, ∑ y' : (ι ⊕ Fin c) → Q,
        if (∀ j ∈ Tᶜ, x j = x' j ∧ y j = y' j) ∧
            (∀ j, j ∉ Tᶜ → x j = y j ∧ x' j = y' j) then
          P y x * star (P y' x')
        else 0 := by
  intro q P
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
  have hm12 (α : T → ZMod q × ZMod q) :
      (∑ m₁ : Fin K, ∑ m₂ : Fin K,
        ((‖inner ℂ (b m₁ : EAQuditSpace Q ι c)
          (eaMatOp (localWeylMat hq T α) (b m₂ : EAQuditSpace Q ι c))‖ ^ 2 : ℝ) : ℂ)) =
      ∑ x, ∑ y, ∑ x', ∑ y',
        (P x' x * star (P y' y)) *
          (localWeylMat hq T α x y * star (localWeylMat hq T α x' y')) := by
    simp_rw [hnorm_sq, inner_eaMatOp]
    have hterm (m₁ m₂ : Fin K) :
        (∑ x, ∑ y, star ((b m₁ : EAQuditSpace Q ι c).ofLp x) *
            localWeylMat hq T α x y * (b m₂ : EAQuditSpace Q ι c).ofLp y) *
          star (∑ x', ∑ y', star ((b m₁ : EAQuditSpace Q ι c).ofLp x') *
            localWeylMat hq T α x' y' * (b m₂ : EAQuditSpace Q ι c).ofLp y') =
        ∑ x, ∑ y, ∑ x', ∑ y',
          ((b m₁ : EAQuditSpace Q ι c).ofLp x' * star ((b m₁ : EAQuditSpace Q ι c).ofLp x)) *
          ((b m₂ : EAQuditSpace Q ι c).ofLp y * star ((b m₂ : EAQuditSpace Q ι c).ofLp y')) *
          (localWeylMat hq T α x y * star (localWeylMat hq T α x' y')) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
      simp only [star_mul, star_star]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext m₂; rw [Finset.sum_comm]
      arg 2; ext x; rw [Finset.sum_comm]
      arg 2; ext y; rw [Finset.sum_comm]
      arg 2; ext x'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x; rw [Finset.sum_comm]
      arg 2; ext y; rw [Finset.sum_comm]
      arg 2; ext x'; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only [P]
    have hfactor :
        ((∑ m₁ : Fin K,
          (b m₁ : EAQuditSpace Q ι c).ofLp x' * star ((b m₁ : EAQuditSpace Q ι c).ofLp x)) *
            star (∑ m₂ : Fin K,
              (b m₂ : EAQuditSpace Q ι c).ofLp y' * star ((b m₂ : EAQuditSpace Q ι c).ofLp y))) *
          (localWeylMat hq T α x y * star (localWeylMat hq T α x' y')) =
        ∑ m₁ : Fin K, ∑ m₂ : Fin K,
          ((b m₁ : EAQuditSpace Q ι c).ofLp x' * star ((b m₁ : EAQuditSpace Q ι c).ofLp x)) *
          ((b m₂ : EAQuditSpace Q ι c).ofLp y * star ((b m₂ : EAQuditSpace Q ι c).ofLp y')) *
          (localWeylMat hq T α x y * star (localWeylMat hq T α x' y')) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [star_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      simp only [star_mul, star_star]
    rw [Finset.sum_comm]
    exact hfactor.symm
  simp only [Complex.ofReal_sum]
  simp_rw [hm12]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]
    arg 2; ext y; rw [Finset.sum_comm]
    arg 2; ext x'; rw [Finset.sum_comm]
  have hinner_sum (x y x' y' : (ι ⊕ Fin c) → Q) :
      (∑ α : T → ZMod q × ZMod q,
        (P x' x * star (P y' y)) *
          (localWeylMat hq T α x y * star (localWeylMat hq T α x' y'))) =
      (q : ℂ) ^ T.card *
        if (∀ j ∈ T, x j = x' j ∧ y j = y' j) ∧
            (∀ j, j ∉ T → x j = y j ∧ x' j = y' j) then
          P x' x * star (P y' y)
        else 0 := by
    rw [← Finset.mul_sum, sum_localWeylMat_mul_star hq T x y x' y']
    split_ifs <;> ring
  simp_rw [hinner_sum, ← Finset.mul_sum]
  apply congrArg ((q : ℂ) ^ T.card * ·)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x' _ ↦
    Finset.sum_congr rfl fun y' _ ↦ ?_
  have hcond :
      ((∀ j ∈ T, x j = y j ∧ x' j = y' j) ∧
        (∀ j, j ∉ T → x j = x' j ∧ y j = y' j)) ↔
      ((∀ j ∈ Tᶜ, x j = x' j ∧ y j = y' j) ∧
        (∀ j, j ∉ Tᶜ → x j = y j ∧ x' j = y' j)) := by
    rw [and_comm]
    exact and_congr
      (forall_congr' fun j ↦ by simp [Finset.mem_compl])
      (forall_congr' fun j ↦ by simp [Finset.mem_compl])
  simp only [hcond]

/-- **Bipartite Weyl Complement Identity**: if `C` detects all channel errors of weight `≤ t`,
then for every channel subset `S ⊆ ι` with `S.card ≤ t` and `T = S.map Sum.inl` with complement
`Tᶜ`,
`(q ^ Tᶜ.card : ℝ) * weylTraceSum hq C T = (K : ℝ) * (q ^ T.card : ℝ) * weylTraceSum hq C Tᶜ`. -/
theorem weylTraceSum_complement_of_detectsChannelErrors {Q ι : Type*} [Fintype Q]
    [NeZero (Fintype.card Q)] [Fintype ι] [DecidableEq ι] {c t : ℕ} (hq : 1 < Fintype.card Q)
    {C : Submodule ℂ (EAQuditSpace Q ι c)} (hdet : DetectsChannelErrors t C)
    {S : Finset ι} (hS : S.card ≤ t) :
    let T : Finset (ι ⊕ Fin c) := S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩
    ((Fintype.card Q : ℝ) ^ Tᶜ.card) * weylTraceSum hq C T =
      (Module.finrank ℂ C : ℝ) * ((Fintype.card Q : ℝ) ^ T.card) * weylTraceSum hq C Tᶜ := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  intro T
  let K := Module.finrank ℂ C
  let b : OrthonormalBasis (Fin K) ℂ C := stdOrthonormalBasis ℂ C
  let q := Fintype.card Q
  have hPsi := ofReal_sum_norm_sq_inner_localWeylMat hq b T
  dsimp only at hPsi
  have hKL_alpha (α : T → ZMod q × ZMod q) :
      ‖∑ m : Fin K, inner ℂ (b m : EAQuditSpace Q ι c)
        (eaMatOp (localWeylMat hq T α) (b m : EAQuditSpace Q ι c))‖ ^ 2 =
      (K : ℝ) * ∑ m₁ : Fin K, ∑ m₂ : Fin K,
        ‖inner ℂ (b m₁ : EAQuditSpace Q ι c)
          (eaMatOp (localWeylMat hq T α) (b m₂ : EAQuditSpace Q ι c))‖ ^ 2 := by
    have hch : IsChannelSupportedOn S (eaMatOp (localWeylMat hq T α)) :=
      (isChannelSupportedOn_def S _).mpr (isRegisterSupportedOn_localWeylMat hq T α)
    obtain ⟨μ, hμ⟩ := (detectsChannelErrors_def t C).mp hdet S hS _ hch
    have hdiag (m : Fin K) :
        inner ℂ (b m : EAQuditSpace Q ι c)
          (eaMatOp (localWeylMat hq T α) (b m : EAQuditSpace Q ι c)) = μ := by
      rw [hμ _ (b m).2 _ (b m).2]
      have h1 : inner ℂ (b m : EAQuditSpace Q ι c) (b m : EAQuditSpace Q ι c) = 1 := by
        simpa only [Submodule.coe_inner] using b.inner_eq_one m
      rw [h1, mul_one]
    have hoff (m₁ : Fin K) :
        (∑ m₂ : Fin K,
          ‖inner ℂ (b m₁ : EAQuditSpace Q ι c)
            (eaMatOp (localWeylMat hq T α) (b m₂ : EAQuditSpace Q ι c))‖ ^ 2) = ‖μ‖ ^ 2 := by
      rw [Finset.sum_eq_single m₁]
      · rw [hdiag m₁]
      · intro m₂ _ hne
        rw [hμ _ (b m₁).2 _ (b m₂).2]
        have h0 : inner ℂ (b m₁ : EAQuditSpace Q ι c) (b m₂ : EAQuditSpace Q ι c) = 0 := by
          simpa only [Submodule.coe_inner] using b.orthonormal.2 (Ne.symm hne)
        simp [h0]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hdiag, hoff]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast, mul_pow]
    ring
  have hKL_sum :
      weylTraceSum hq C T =
        (K : ℝ) * ∑ α : T → ZMod q × ZMod q, ∑ m₁ : Fin K, ∑ m₂ : Fin K,
          ‖inner ℂ (b m₁ : EAQuditSpace Q ι c)
            (eaMatOp (localWeylMat hq T α) (b m₂ : EAQuditSpace Q ι c))‖ ^ 2 := by
    dsimp only [weylTraceSum, K, b, q] at hKL_alpha ⊢
    simp_rw [hKL_alpha, ← Finset.mul_sum]
  apply Complex.ofReal_injective
  push_cast
  change ((q : ℂ) ^ Tᶜ.card) * (weylTraceSum hq C T : ℂ) =
    (K : ℂ) * ((q : ℂ) ^ T.card) * (weylTraceSum hq C Tᶜ : ℂ)
  have hPhi_Tc := ofReal_weylTraceSum_eq hq C Tᶜ
  dsimp only at hPhi_Tc
  rw [hKL_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hPsi, hPhi_Tc]
  ring

/-- **Lai–Ashikhmin Quantum Singleton Bound (dimension form)**: for any subspace
`C ≤ EAQuditSpace Q ι c` over `Q` (`1 < |Q|`) detecting all channel errors of weight `≤ d - 1`
(`1 ≤ d`) in the regime `2 * (d - 1) ≤ Fintype.card ι`,
`Module.finrank ℂ C ≤ (Fintype.card Q) ^ (Fintype.card ι + c - 2 * (d - 1))`. -/
theorem eaqecc_singleton_bound_finrank {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι]
    {c d : ℕ} (hq : 1 < Fintype.card Q) (hdn : 2 * (d - 1) ≤ Fintype.card ι)
    {C : Submodule ℂ (EAQuditSpace Q ι c)} (hdet : DetectsChannelErrors (d - 1) C) :
    Module.finrank ℂ C ≤ (Fintype.card Q) ^ (Fintype.card ι + c - 2 * (d - 1)) := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  let _ : NeZero (Fintype.card Q) := ⟨by omega⟩
  let K := Module.finrank ℂ C
  by_cases hK0 : K = 0
  · change K ≤ _
    rw [hK0]
    exact Nat.zero_le _
  · have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hK0
    let t := d - 1
    have ht_le : t ≤ Fintype.card ι := by omega
    obtain ⟨S₁, _, hS₁_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := t)
        (by rw [Finset.card_univ]; exact ht_le)
    have ht_sdiff : t ≤ (Finset.univ \ S₁).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS₁_card]
      omega
    obtain ⟨S₂, hS₂_sub, hS₂_card⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ \ S₁) (n := t) ht_sdiff
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact (Finset.mem_sdiff.mp (hS₂_sub hi₂)).2 hi₁
    let A : Finset (ι ⊕ Fin c) := S₁.map ⟨Sum.inl, Sum.inl_injective⟩
    let B : Finset (ι ⊕ Fin c) := S₂.map ⟨Sum.inl, Sum.inl_injective⟩
    have hA_card : A.card = t := (Finset.card_map _).trans hS₁_card
    have hB_card : B.card = t := (Finset.card_map _).trans hS₂_card
    have hAc_card : Aᶜ.card = Fintype.card ι + c - t := by
      rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, hA_card]
    have hBc_card : Bᶜ.card = Fintype.card ι + c - t := by
      rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, hB_card]
    have hABc : A ⊆ Bᶜ := by
      intro x hx
      rw [Finset.mem_compl]
      intro hxB
      rcases Finset.mem_map.mp hx with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_map.mp hxB with ⟨i₂, hi₂, heq⟩
      cases Sum.inl.inj heq
      exact Finset.disjoint_left.mp hdisj hi₁ hi₂
    have hBAc : B ⊆ Aᶜ := fun x hx ↦
      Finset.mem_compl.mpr fun hxA ↦ (Finset.mem_compl.mp (hABc hxA)) hx
    have hKL_A := weylTraceSum_complement_of_detectsChannelErrors hq hdet (le_of_eq hS₁_card)
    have hKL_B := weylTraceSum_complement_of_detectsChannelErrors hq hdet (le_of_eq hS₂_card)
    dsimp only at hKL_A hKL_B
    change ((Fintype.card Q : ℝ) ^ Aᶜ.card) * weylTraceSum hq C A =
      (K : ℝ) * ((Fintype.card Q : ℝ) ^ A.card) * weylTraceSum hq C Aᶜ at hKL_A
    change ((Fintype.card Q : ℝ) ^ Bᶜ.card) * weylTraceSum hq C B =
      (K : ℝ) * ((Fintype.card Q : ℝ) ^ B.card) * weylTraceSum hq C Bᶜ at hKL_B
    rw [hA_card, hAc_card] at hKL_A
    rw [hB_card, hBc_card] at hKL_B
    have hmono_AB : weylTraceSum hq C A ≤ weylTraceSum hq C Bᶜ := weylTraceSum_mono hq C hABc
    have hmono_BA : weylTraceSum hq C B ≤ weylTraceSum hq C Aᶜ := weylTraceSum_mono hq C hBAc
    have hpos_Ac : 0 < weylTraceSum hq C Aᶜ := weylTraceSum_pos hq hK_pos Aᶜ
    have hpos_Bc : 0 < weylTraceSum hq C Bᶜ := weylTraceSum_pos hq hK_pos Bᶜ
    let qr : ℝ := (Fintype.card Q : ℝ)
    have hqr_pos : 0 < qr := Nat.cast_pos.mpr (by omega)
    have hqpow_nn : 0 ≤ qr ^ (Fintype.card ι + c - t) := pow_nonneg hqr_pos.le _
    have hprod_le :
        (qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C A) *
          (qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C B) ≤
        (qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C Bᶜ) *
          (qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C Aᶜ) := by
      have h1 : qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C A ≤
          qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C Bᶜ :=
        mul_le_mul_of_nonneg_left hmono_AB hqpow_nn
      have h2 : qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C B ≤
          qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C Aᶜ :=
        mul_le_mul_of_nonneg_left hmono_BA hqpow_nn
      have hB_nn : 0 ≤ qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C B :=
        mul_nonneg hqpow_nn (weylTraceSum_pos hq hK_pos B).le
      have hBc_nn : 0 ≤ qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C Bᶜ :=
        mul_nonneg hqpow_nn hpos_Bc.le
      exact mul_le_mul h1 h2 hB_nn hBc_nn
    rw [hKL_A, hKL_B] at hprod_le
    have hcancel_pos : 0 < weylTraceSum hq C Aᶜ * weylTraceSum hq C Bᶜ := mul_pos hpos_Ac hpos_Bc
    have hK_sq : (K : ℝ) ^ 2 * (qr ^ t) ^ 2 ≤ (qr ^ (Fintype.card ι + c - t)) ^ 2 := by
      apply le_of_mul_le_mul_right _ hcancel_pos
      calc (K : ℝ) ^ 2 * (qr ^ t) ^ 2 * (weylTraceSum hq C Aᶜ * weylTraceSum hq C Bᶜ)
          = ((K : ℝ) * qr ^ t * weylTraceSum hq C Aᶜ) *
              ((K : ℝ) * qr ^ t * weylTraceSum hq C Bᶜ) := by ring
        _ ≤ (qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C Bᶜ) *
              (qr ^ (Fintype.card ι + c - t) * weylTraceSum hq C Aᶜ) := hprod_le
        _ = (qr ^ (Fintype.card ι + c - t)) ^ 2 *
              (weylTraceSum hq C Aᶜ * weylTraceSum hq C Bᶜ) := by ring
    have hpow_split : Fintype.card ι + c - t = (Fintype.card ι + c - 2 * t) + t := by omega
    rw [hpow_split, pow_add] at hK_sq
    have hqt_pos : 0 < (qr ^ t) ^ 2 := pow_pos (pow_pos hqr_pos t) 2
    have hK_sq' : (K : ℝ) ^ 2 ≤ (qr ^ (Fintype.card ι + c - 2 * t)) ^ 2 := by
      apply le_of_mul_le_mul_right _ hqt_pos
      calc (K : ℝ) ^ 2 * (qr ^ t) ^ 2 ≤
          (qr ^ (Fintype.card ι + c - 2 * t) * qr ^ t) ^ 2 := hK_sq
        _ = (qr ^ (Fintype.card ι + c - 2 * t)) ^ 2 * (qr ^ t) ^ 2 := by ring
    dsimp only [K, qr] at hK_sq'
    have hnat_sq :
        (Module.finrank ℂ C) ^ 2 ≤ ((Fintype.card Q) ^ (Fintype.card ι + c - 2 * t)) ^ 2 := by
      exact_mod_cast hK_sq'
    exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hnat_sq

/-- **Lai–Ashikhmin Quantum Singleton Bound for EAQECCs**: for any `[[n, k, d; c]]_q` EAQECC `C`
satisfying `2 * (d - 1) ≤ n` (i.e., `d ≤ (n + 2) / 2`), `k + 2 * (d - 1) ≤ n + c`. -/
theorem eaqecc_singleton_bound {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {n k d c : ℕ}
    {C : Submodule ℂ (EAQuditSpace Q ι c)}
    (hC : IsEAQECC n k d c C) (hdn : 2 * (d - 1) ≤ n) :
    k + 2 * (d - 1) ≤ n + c := by
  obtain ⟨hq, hn, hd, hdim, hdet⟩ := (isEAQECC_def n k d c C).mp hC
  have hfin := eaqecc_singleton_bound_finrank hq (hn.symm ▸ hdn) hdet
  rw [hdim, hn] at hfin
  have hk_le : k ≤ n + c - 2 * (d - 1) := (Nat.pow_le_pow_iff_right hq).mp hfin
  omega

end QuantumSingletonBound

end EntanglementAssisted

end
