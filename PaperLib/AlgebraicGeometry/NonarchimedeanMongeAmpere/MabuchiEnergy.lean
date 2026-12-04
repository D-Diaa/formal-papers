module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.MixedPairing

import TauCeti.Data.Fin.Basic

/-!
# Nonarchimedean Monge–Ampère Energy, Aubin–Mabuchi Functionals, and Variational Principle

In arbitrary dimension `n : ℕ`, Boucksom, Favre, and Jonsson cast `MA(φ) = ν` as the Euler–Lagrange
maximization problem for `φ ↦ E(φ) - ν(φ)`. Given real vector spaces `E, F`, an `(n + 1)`-ary
intersection pairing `B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ`, a vertical embedding `ι : F →ₗ[ℝ] E`, and
`L₀ : E`, this module develops the Monge–Ampère energy, Aubin–Mabuchi `I` and `J` functionals,
semipositive cones, homogeneous potential and cocycle laws, Stokes shifts, directional derivatives,
sharp Aubin–Mabuchi bounds, concavity, the Boucksom–Favre–Jonsson variational principle, Calabi
uniqueness, and `[Nontrivial]` witnesses on `ℝ × ℝ`.

## Main declarations

* `AlgebraicGeometry.mongeAmpereEnergy`, `AlgebraicGeometry.aubinMabuchiI`,
  `AlgebraicGeometry.aubinMabuchiJ`, `AlgebraicGeometry.mongeAmpereVariational`,
  `AlgebraicGeometry.IsVerticallySemipositive`: energy, Aubin–Mabuchi functionals, and cones.
* `AlgebraicGeometry.succ_mul_mongeAmpereEnergy`,
  `AlgebraicGeometry.mongeAmpereEnergy_sub_mongeAmpereEnergy`,
  `AlgebraicGeometry.IsStokesFlat.mongeAmpereEnergy_add_smul`,
  `AlgebraicGeometry.hasDerivAt_mongeAmpereEnergy`, `AlgebraicGeometry.hasDerivAt_pureMongeAmpere`:
  potential identity, cocycle law, Stokes shift covariance, and directional derivatives.
* `AlgebraicGeometry.one_div_succ_mul_aubinMabuchiI_le_aubinMabuchiJ`,
  `AlgebraicGeometry.aubinMabuchiJ_le_div_succ_mul_aubinMabuchiI`,
  `AlgebraicGeometry.concaveOn_mongeAmpereEnergy`,
  `AlgebraicGeometry.pureMongeAmpere_eq_iff_forall_mongeAmpereVariational_le`,
  `AlgebraicGeometry.exists_sub_eq_smul_of_pureMongeAmpere_eq`: Aubin–Mabuchi bounds, concavity,
  Boucksom–Favre–Jonsson variational principle, and Calabi uniqueness.
* `AlgebraicGeometry.energySemipositiveWitnessPairing`,
  `AlgebraicGeometry.energyNonSemipositiveWitnessPairing`: `[Nontrivial]` witnesses on `ℝ × ℝ`.
-/

@[expose] public section

open Finset

namespace AlgebraicGeometry

/-! ### 1. Private Multilinear Telescoping and Affine-Line Derivative Helpers -/

section PrivateHelpers

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma succAbove_val_lt_iff {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (j.succAbove i).val < j.val ↔ i.val < j.val := by
  by_cases h : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt j i h, Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc j i (not_lt.mp h), Fin.val_succ]
    have hle : j.val ≤ i.val := not_lt.mp h; omega

private lemma multilinear_const_add_sub {k : ℕ} (M : (Fin k → E) →ₘₗ[ℝ] ℝ) (x d : E) :
    M (fun _ ↦ x + d) - M (fun _ ↦ x) = ∑ j : Fin k,
      M (Function.update (fun i : Fin k ↦ if i.val < j.val then x + d else x) j d) := by
  let S : ℕ → Fin k → E := fun m i ↦ if i.val < m then x + d else x
  have h0 : S 0 = fun _ ↦ x := funext fun i ↦ by simp [S]
  have hk : S k = fun _ ↦ x + d := funext fun i ↦ by simp [S, i.isLt]
  have hstep : ∀ j : Fin k,
      M (S (j.val + 1)) - M (S j.val) = M (Function.update (S j.val) j d) := fun j ↦ by
    have hsucc : S (j.val + 1) = Function.update (S j.val) j (x + d) := funext fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [S]
      · have hiff : i.val < j.val + 1 ↔ i.val < j.val := by
          have : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv); omega
        simp [S, hij, hiff]
    rw [hsucc, M.map_update_add, Function.update_eq_self_iff.mpr (by simp [S] : x = S j.val j),
      add_sub_cancel_left]
  rw [← hk, ← h0, ← Finset.sum_range_sub (fun m ↦ M (S m)) k, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ ↦ hstep j

private lemma hasDerivAt_multilinear_diag {k : ℕ} (M : (Fin k → E) →ₘₗ[ℝ] ℝ) (x y : E) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ M (fun _ : Fin k ↦ x + t • y))
      (∑ j : Fin k, M (Function.update (fun _ : Fin k ↦ x + t₀ • y) j y)) t₀ := by
  induction k with
  | zero =>
    have hc : (fun t : ℝ ↦ M (fun _ : Fin 0 ↦ x + t • y)) = fun _ ↦ M Fin.elim0 := by
      ext t; congr 1; ext i; exact i.elim0
    rw [hc]; simpa using hasDerivAt_const t₀ (M Fin.elim0)
  | succ k ih =>
    have hexp : (fun t : ℝ ↦ M (fun _ : Fin (k + 1) ↦ x + t • y)) =
        fun t ↦ (M.curryLeft x) (fun _ : Fin k ↦ x + t • y) +
          t * (M.curryLeft y) (fun _ : Fin k ↦ x + t • y) := funext fun t ↦ by
      have hc : (fun _ : Fin (k + 1) ↦ x + t • y) =
          Fin.cons (x + t • y) (fun _ : Fin k ↦ x + t • y) :=
        funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      rw [hc, M.cons_add, M.cons_smul, smul_eq_mul]; rfl
    rw [hexp]
    have hmul : HasDerivAt (fun t : ℝ ↦ t * (M.curryLeft y) (fun _ : Fin k ↦ x + t • y))
        (1 * (M.curryLeft y) (fun _ : Fin k ↦ x + t₀ • y) + t₀ * ∑ i : Fin k,
          (M.curryLeft y) (Function.update (fun _ : Fin k ↦ x + t₀ • y) i y)) t₀ :=
      (hasDerivAt_id t₀).mul (ih (M.curryLeft y))
    convert (ih (M.curryLeft x)).add hmul using 1
    have hc0 : (fun _ : Fin (k + 1) ↦ x + t₀ • y) =
        Fin.cons (x + t₀ • y) (fun _ : Fin k ↦ x + t₀ • y) :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    have hzero : M (Function.update (fun _ : Fin (k + 1) ↦ x + t₀ • y) 0 y) =
        (M.curryLeft y) (fun _ : Fin k ↦ x + t₀ • y) := by
      have hu : Function.update (fun _ : Fin (k + 1) ↦ x + t₀ • y) 0 y =
          Fin.cons y (fun _ : Fin k ↦ x + t₀ • y) := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      rw [hu]; rfl
    have htail : ∑ i : Fin k, M (Function.update (fun _ : Fin (k + 1) ↦ x + t₀ • y) i.succ y) =
        ∑ i : Fin k, (M.curryLeft x) (Function.update (fun _ : Fin k ↦ x + t₀ • y) i y) +
          t₀ * ∑ i : Fin k, (M.curryLeft y) (Function.update (fun _ : Fin k ↦ x + t₀ • y) i y) := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
      rw [hc0, ← Fin.cons_update, M.cons_add, M.cons_smul, smul_eq_mul]; rfl
    rw [Fin.sum_univ_succ, hzero, htail]; ring

end PrivateHelpers

/-! ### 2. Monge–Ampère Energy, Variational Functional, and Semipositive Cones -/

section MonoidDefs

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The **Monge–Ampère energy** `E_{B, ι, L₀}(φ)`, defined as `(1 / (n + 1))` times the sum over
`j : Fin (n + 1)` of `B(ι φ, L_φ, …, L_φ, L₀, …, L₀)` with `j` copies of `L_φ`. -/
noncomputable def mongeAmpereEnergy {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ : F) : ℝ :=
  (1 / (n + 1 : ℝ)) * ∑ j : Fin (n + 1),
    B (Fin.cons (ι φ) (fun i : Fin n ↦ if i.val < j.val then twistedClass ι L₀ φ else L₀))

/-- Explicit sum definition of `AlgebraicGeometry.mongeAmpereEnergy`. -/
theorem mongeAmpereEnergy_def {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ : F) : mongeAmpereEnergy B ι L₀ φ = (1 / (n + 1 : ℝ)) * ∑ j : Fin (n + 1),
      B (Fin.cons (ι φ) (fun i : Fin n ↦ if i.val < j.val then twistedClass ι L₀ φ else L₀)) := rfl

/-- The Monge–Ampère energy vanishes at `0 : F`. -/
@[simp, grind =]
theorem mongeAmpereEnergy_zero {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E) (L₀ : E) :
    mongeAmpereEnergy B ι L₀ 0 = 0 := by
  rw [mongeAmpereEnergy_def, sum_eq_zero fun j _ ↦ B.map_coord_zero 0 (by simp), mul_zero]

/-- The Monge–Ampère energy vanishes identically for the zero intersection pairing. -/
@[simp, grind =]
theorem mongeAmpereEnergy_zero_left {n : ℕ} (ι : F →ₗ[ℝ] E) (L₀ : E) (φ : F) :
    mongeAmpereEnergy (0 : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) ι L₀ φ = 0 := by simp [mongeAmpereEnergy_def]

/-- The Monge–Ampère energy vanishes identically along the zero vertical embedding. -/
@[simp, grind =]
theorem mongeAmpereEnergy_zero_map {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (L₀ : E) (φ : F) :
    mongeAmpereEnergy B (0 : F →ₗ[ℝ] E) L₀ φ = 0 := by
  rw [mongeAmpereEnergy_def, sum_eq_zero fun j _ ↦ B.map_coord_zero 0 (by simp), mul_zero]

/-- In dimension `n = 0`, `mongeAmpereEnergy` reduces to `pureMongeAmpere B ι L₀ 0 φ`. -/
theorem mongeAmpereEnergy_fin_zero (B : (Fin 1 → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E) (L₀ : E) (φ : F) :
    mongeAmpereEnergy B ι L₀ φ = pureMongeAmpere B ι L₀ 0 φ := by
  rw [mongeAmpereEnergy_def, pureMongeAmpere_apply, Fin.sum_univ_one]
  have ht : (fun i : Fin 0 ↦ if i.val < (0 : Fin 1).val then twistedClass ι L₀ φ else L₀) =
      fun _ : Fin 0 ↦ twistedClass ι L₀ 0 := funext fun i ↦ i.elim0
  rw [ht]; norm_num

/-- The **twisted Monge–Ampère variational functional** `ℱ_{B, ι, L₀, ν}(φ) := E(φ) - ν(φ)`. -/
noncomputable def mongeAmpereVariational {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (ν : F →ₗ[ℝ] ℝ) (φ : F) : ℝ := mongeAmpereEnergy B ι L₀ φ - ν φ

/-- Explicit definition of `AlgebraicGeometry.mongeAmpereVariational`. -/
theorem mongeAmpereVariational_def {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (ν : F →ₗ[ℝ] ℝ) (φ : F) :
    mongeAmpereVariational B ι L₀ ν φ = mongeAmpereEnergy B ι L₀ φ - ν φ := rfl

/-- The Monge–Ampère variational functional vanishes at `0 : F`. -/
@[simp, grind =]
theorem mongeAmpereVariational_zero {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (ν : F →ₗ[ℝ] ℝ) : mongeAmpereVariational B ι L₀ ν 0 = 0 := by
  simp [mongeAmpereVariational_def]

/-- For `ν = 0`, `mongeAmpereVariational` reduces to `mongeAmpereEnergy`. -/
@[simp, grind =]
theorem mongeAmpereVariational_zero_measure {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ : F) :
    mongeAmpereVariational B ι L₀ 0 φ = mongeAmpereEnergy B ι L₀ φ := by
  simp [mongeAmpereVariational_def]

/-- **Vertical semipositivity**: `C : Set F` is vertically semipositive for `(B, ι, L₀)` if
replacing any slot `k : Fin n` of `(L_{φ_1}, …, L_{φ_n})` (`φ_i ∈ C`) by `ι v` and pairing against
`ι v` in slot `0` yields a nonpositive intersection number. -/
def IsVerticallySemipositive {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (C : Set F) : Prop :=
  ∀ (v : F) (φ : Fin n → F), (∀ i, φ i ∈ C) → ∀ k : Fin n,
    B (Fin.cons (ι v) (Function.update (fun i ↦ twistedClass ι L₀ (φ i)) k (ι v))) ≤ 0

/-- Explicit definition of `AlgebraicGeometry.IsVerticallySemipositive`. -/
theorem isVerticallySemipositive_def {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (C : Set F) :
    IsVerticallySemipositive B ι L₀ C = ∀ (v : F) (φ : Fin n → F), (∀ i, φ i ∈ C) → ∀ k : Fin n,
      B (Fin.cons (ι v) (Function.update (fun i ↦ twistedClass ι L₀ (φ i)) k (ι v))) ≤ 0 := rfl

/-- Unfolding equivalence for `AlgebraicGeometry.IsVerticallySemipositive`. -/
@[grind =]
theorem isVerticallySemipositive_iff {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} {ι : F →ₗ[ℝ] E}
    {L₀ : E} {C : Set F} : IsVerticallySemipositive B ι L₀ C ↔
      ∀ (v : F) (φ : Fin n → F), (∀ i, φ i ∈ C) → ∀ k : Fin n,
        B (Fin.cons (ι v) (Function.update (fun i ↦ twistedClass ι L₀ (φ i)) k (ι v))) ≤ 0 :=
  Iff.rfl

/-- Vertical semipositivity is downward closed under set inclusion `C₁ ⊆ C₂`. -/
theorem IsVerticallySemipositive.mono {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} {ι : F →ₗ[ℝ] E}
    {L₀ : E} {C₁ C₂ : Set F} (hsub : C₁ ⊆ C₂) (hC₂ : IsVerticallySemipositive B ι L₀ C₂) :
    IsVerticallySemipositive B ι L₀ C₁ := fun v φ hφ k ↦ hC₂ v φ (fun i ↦ hsub (hφ i)) k

/-- The empty set is vertically semipositive in every dimension `n : ℕ`. -/
theorem isVerticallySemipositive_empty {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) : IsVerticallySemipositive B ι L₀ (∅ : Set F) := fun _ _ hφ k ↦ False.elim (hφ k)

/-- In dimension `n = 0`, vertical semipositivity holds unconditionally because `Fin 0` is empty. -/
theorem isVerticallySemipositive_zero (B : (Fin 1 → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E) (L₀ : E)
    (C : Set F) : IsVerticallySemipositive B ι L₀ C := fun _ _ _ k ↦ k.elim0

/-- For symmetric `B`, vertical semipositivity across all `m + 1` slots reduces to slot `0`. -/
theorem isVerticallySemipositive_iff_slot_zero {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E) (C : Set F) :
    IsVerticallySemipositive B ι L₀ C ↔ ∀ (v : F) (φ : Fin (m + 1) → F), (∀ i, φ i ∈ C) →
      B (Fin.cons (ι v) (Function.update (fun i ↦ twistedClass ι L₀ (φ i)) 0 (ι v))) ≤ 0 := by
  refine ⟨fun hC v φ hφ ↦ hC v φ hφ 0, fun h0 v φ hφ k ↦ ?_⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
  have hcomp : Function.update (fun i ↦ twistedClass ι L₀ (φ i)) k (ι v) ∘ σ =
      Function.update (fun i ↦ twistedClass ι L₀ (φ (σ i))) 0 (ι v) := funext fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [σ]
    · have hne : σ j ≠ k := fun h ↦ hj (σ.injective (h.trans (Equiv.swap_apply_left 0 k).symm))
      simp [hj, hne]
  rw [← cons_comp_perm_of_isSymmetric hB _ _ σ, hcomp]; exact h0 v (φ ∘ σ) (fun i ↦ hφ (σ i))

/-- On a nonempty set `C`, vertical semipositivity for symmetric `B` is equivalent to
`B(ι v, ι v, L_{φ₁}, …, L_{φₘ}) ≤ 0` for all `v : F` and `φ : Fin m → F` in `C`. -/
theorem isVerticallySemipositive_iff_cons_cons {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E) {C : Set F} (hC_ne : C.Nonempty) :
    IsVerticallySemipositive B ι L₀ C ↔ ∀ (v : F) (φ : Fin m → F), (∀ i, φ i ∈ C) →
      B (Fin.cons (ι v) (Fin.cons (ι v) (fun i ↦ twistedClass ι L₀ (φ i)))) ≤ 0 := by
  obtain ⟨c₀, hc₀⟩ := hC_ne
  refine ⟨fun hC v φ hφ ↦ ?_, fun h0 v φ hφ k ↦ ?_⟩
  · let φ' : Fin (m + 1) → F := Fin.cons c₀ φ
    have hu : Function.update (fun j ↦ twistedClass ι L₀ (φ' j)) 0 (ι v) =
        Fin.cons (ι v) (fun i : Fin m ↦ twistedClass ι L₀ (φ i)) :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [← hu]; exact hC v φ' (fun j ↦ Fin.cases hc₀ hφ j) 0
  · rw [cons_update_eq_cons_cons_of_isSymmetric hB]
    exact h0 v (fun i ↦ φ (k.succAbove i)) (fun i ↦ hφ (k.succAbove i))

/-- Global vertical semipositivity (`C = Set.univ`) for symmetric `B` in single-slot form. -/
theorem isVerticallySemipositive_univ_iff {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E) :
    IsVerticallySemipositive B ι L₀ Set.univ ↔ ∀ (v : F) (φ : Fin m → F),
      B (Fin.cons (ι v) (Fin.cons (ι v) (fun i ↦ twistedClass ι L₀ (φ i)))) ≤ 0 := by
  rw [isVerticallySemipositive_iff_cons_cons hB ι L₀ ⟨0, trivial⟩]
  exact ⟨fun h v φ ↦ h v φ (fun _ ↦ trivial), fun h v φ _ ↦ h v φ⟩

/-- Characterization of vertical semipositivity via `AlgebraicGeometry.verticalDirichletForm`. -/
theorem isVerticallySemipositive_iff_verticalDirichletForm_nonneg {m : ℕ}
    {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E)
    {C : Set F} (hC_ne : C.Nonempty) :
    IsVerticallySemipositive B ι L₀ C ↔ ∀ (v : F) (φ : Fin m → F), (∀ i, φ i ∈ C) →
      0 ≤ verticalDirichletForm B ι (fun i ↦ twistedClass ι L₀ (φ i)) v v := by
  rw [isVerticallySemipositive_iff_cons_cons hB ι L₀ hC_ne]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by
    rw [verticalDirichletForm_apply, Left.nonneg_neg_iff]

end MonoidDefs

/-! ### 3. Aubin–Mabuchi `I` and `J` Functionals -/

section GroupDefs

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The **Aubin–Mabuchi `I`-functional** `MA(ψ)(φ - ψ) - MA(φ)(φ - ψ)`. -/
noncomputable def aubinMabuchiI {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ ψ : F) : ℝ := pureMongeAmpere B ι L₀ ψ (φ - ψ) - pureMongeAmpere B ι L₀ φ (φ - ψ)

/-- Explicit definition of `AlgebraicGeometry.aubinMabuchiI`. -/
theorem aubinMabuchiI_def {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ ψ : F) : aubinMabuchiI B ι L₀ φ ψ =
      pureMongeAmpere B ι L₀ ψ (φ - ψ) - pureMongeAmpere B ι L₀ φ (φ - ψ) := rfl

/-- The Aubin–Mabuchi `I`-functional vanishes on the diagonal `φ = ψ`. -/
@[simp, grind =]
theorem aubinMabuchiI_self {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ : F) : aubinMabuchiI B ι L₀ φ φ = 0 := by rw [aubinMabuchiI_def, sub_self]

/-- The Aubin–Mabuchi `I`-functional vanishes identically for the zero intersection pairing. -/
@[simp, grind =]
theorem aubinMabuchiI_zero_left {n : ℕ} (ι : F →ₗ[ℝ] E) (L₀ : E) (φ ψ : F) :
    aubinMabuchiI (0 : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) ι L₀ φ ψ = 0 := by
  simp [aubinMabuchiI_def, pureMongeAmpere_def]

/-- The Aubin–Mabuchi `I`-functional vanishes identically along the zero vertical embedding. -/
@[simp, grind =]
theorem aubinMabuchiI_zero_map {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (L₀ : E) (φ ψ : F) :
    aubinMabuchiI B (0 : F →ₗ[ℝ] E) L₀ φ ψ = 0 := by simp [aubinMabuchiI_def, pureMongeAmpere_def]

/-- Re-anchoring `L₀` at `twistedClass ι L₀ χ` in `aubinMabuchiI` translates both arguments. -/
@[simp, grind =]
theorem aubinMabuchiI_twistedClass {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (χ φ ψ : F) :
    aubinMabuchiI B ι (twistedClass ι L₀ χ) φ ψ = aubinMabuchiI B ι L₀ (χ + φ) (χ + ψ) := by
  simp [aubinMabuchiI_def, add_sub_add_left_eq_sub]

/-- **Symmetry of the Aubin–Mabuchi `I`-functional**: `I(φ, ψ) = I(ψ, φ)`. -/
theorem aubinMabuchiI_symm {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ ψ : F) : aubinMabuchiI B ι L₀ φ ψ = aubinMabuchiI B ι L₀ ψ φ := by
  have hsub : ψ - φ = -(φ - ψ) := (neg_sub φ ψ).symm
  rw [aubinMabuchiI_def, aubinMabuchiI_def, hsub, map_neg, map_neg]; ring

/-- The **Aubin–Mabuchi `J`-functional** `MA(ψ)(φ - ψ) - (E(φ) - E(ψ))`. -/
noncomputable def aubinMabuchiJ {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (ψ φ : F) : ℝ :=
  pureMongeAmpere B ι L₀ ψ (φ - ψ) - (mongeAmpereEnergy B ι L₀ φ - mongeAmpereEnergy B ι L₀ ψ)

/-- Explicit definition of `AlgebraicGeometry.aubinMabuchiJ`. -/
theorem aubinMabuchiJ_def {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (ψ φ : F) : aubinMabuchiJ B ι L₀ ψ φ = pureMongeAmpere B ι L₀ ψ (φ - ψ) -
      (mongeAmpereEnergy B ι L₀ φ - mongeAmpereEnergy B ι L₀ ψ) := rfl

/-- The Aubin–Mabuchi `J`-functional vanishes on the diagonal `ψ = φ`. -/
@[simp, grind =]
theorem aubinMabuchiJ_self {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ : F) : aubinMabuchiJ B ι L₀ φ φ = 0 := by
  rw [aubinMabuchiJ_def, sub_self, map_zero, sub_self, sub_zero]

/-- The Aubin–Mabuchi `J`-functional vanishes identically for the zero intersection pairing. -/
@[simp, grind =]
theorem aubinMabuchiJ_zero_left {n : ℕ} (ι : F →ₗ[ℝ] E) (L₀ : E) (ψ φ : F) :
    aubinMabuchiJ (0 : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) ι L₀ ψ φ = 0 := by
  simp [aubinMabuchiJ_def, pureMongeAmpere_def]

/-- The Aubin–Mabuchi `J`-functional vanishes identically along the zero vertical embedding. -/
@[simp, grind =]
theorem aubinMabuchiJ_zero_map {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (L₀ : E) (ψ φ : F) :
    aubinMabuchiJ B (0 : F →ₗ[ℝ] E) L₀ ψ φ = 0 := by simp [aubinMabuchiJ_def, pureMongeAmpere_def]

/-- Evaluating `aubinMabuchiJ` at basepoint `ψ = 0`. -/
theorem aubinMabuchiJ_zero_first {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ : F) :
    aubinMabuchiJ B ι L₀ 0 φ = pureMongeAmpere B ι L₀ 0 φ - mongeAmpereEnergy B ι L₀ φ := by
  simp [aubinMabuchiJ_def]

/-- **Symmetrized sum identity for `J` and `I`**: `J(ψ, φ) + J(φ, ψ) = I(φ, ψ)`. -/
theorem aubinMabuchiJ_add_symm {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ) (ι : F →ₗ[ℝ] E)
    (L₀ : E) (φ ψ : F) :
    aubinMabuchiJ B ι L₀ ψ φ + aubinMabuchiJ B ι L₀ φ ψ = aubinMabuchiI B ι L₀ φ ψ := by
  have hsub : ψ - φ = -(φ - ψ) := (neg_sub φ ψ).symm
  rw [aubinMabuchiJ_def, aubinMabuchiJ_def, aubinMabuchiI_def, hsub, map_neg]; ring

end GroupDefs

/-! ### 4. Homogeneous Potential Identity, Cocycle Law, Constant Shift, and Derivatives -/

section PotentialAndStokes

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- **Homogeneous degree-`(n + 1)` potential identity**:
`(n + 1) * E_{B, ι, L₀}(φ) = B(L_φ, …, L_φ) - B(L₀, …, L₀)` for symmetric `B`. -/
theorem succ_mul_mongeAmpereEnergy {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ : F) : ((n : ℝ) + 1) * mongeAmpereEnergy B ι L₀ φ =
      B (fun _ ↦ twistedClass ι L₀ φ) - B (fun _ ↦ L₀) := by
  rw [mongeAmpereEnergy_def, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have htel := multilinear_const_add_sub B L₀ (ι φ)
  simp only [← twistedClass_def] at htel; rw [htel]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [apply_update_eq_cons_of_isSymmetric hB]
  congr 1; ext k; exact Fin.cases rfl (fun i ↦ by simp only [Fin.cons_succ, succAbove_val_lt_iff]) k

/-- Closed-form potential representation of `mongeAmpereEnergy` for symmetric `B`. -/
theorem mongeAmpereEnergy_eq_of_isSymmetric {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E) (φ : F) : mongeAmpereEnergy B ι L₀ φ =
      (1 / ((n : ℝ) + 1)) * (B (fun _ ↦ twistedClass ι L₀ φ) - B (fun _ ↦ L₀)) := by
  rw [← succ_mul_mongeAmpereEnergy hB ι L₀ φ, ← mul_assoc,
    one_div_mul_cancel (by positivity : (n : ℝ) + 1 ≠ 0), one_mul]

/-- **Additive cocycle formula** for `mongeAmpereEnergy` under baseline re-anchoring. -/
theorem mongeAmpereEnergy_add {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (ψ φ : F) : mongeAmpereEnergy B ι L₀ (ψ + φ) =
      mongeAmpereEnergy B ι L₀ ψ + mongeAmpereEnergy B ι (twistedClass ι L₀ ψ) φ := by
  rw [mongeAmpereEnergy_eq_of_isSymmetric hB, mongeAmpereEnergy_eq_of_isSymmetric hB,
    mongeAmpereEnergy_eq_of_isSymmetric hB]
  simp only [twistedClass_add]; ring

/-- **Constant-shift covariance of Monge–Ampère energy** under `IsStokesFlat B ι one`. -/
theorem IsStokesFlat.mongeAmpereEnergy_add_smul {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {one : F} (hS : IsStokesFlat B ι one) (L₀ : E) (φ : F)
    (c : ℝ) : mongeAmpereEnergy B ι L₀ (φ + c • one) =
      mongeAmpereEnergy B ι L₀ φ + c * pureMongeAmpere B ι L₀ 0 one := by
  rw [mongeAmpereEnergy_add hB ι L₀ φ (c • one)]; congr 1; rw [mongeAmpereEnergy_def]
  have hterm : ∀ j : Fin (n + 1),
      B (Fin.cons (ι (c • one)) (fun i : Fin n ↦
        if i.val < j.val then twistedClass ι (twistedClass ι L₀ φ) (c • one)
        else twistedClass ι L₀ φ)) = c * pureMongeAmpere B ι L₀ 0 one := fun j ↦ by
    have htail : (fun i : Fin n ↦
          if i.val < j.val then twistedClass ι (twistedClass ι L₀ φ) (c • one)
          else twistedClass ι L₀ φ) = fun i : Fin n ↦
        twistedClass ι (twistedClass ι L₀ φ) (if i.val < j.val then c • one else 0) := by
      ext i; split_ifs <;> simp
    rw [htail, hS.cons_smul_twistedClass_eq, ← pureMongeAmpere_def, hS.pureMongeAmpere_eq]
  simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  rw [← mul_assoc, one_div_mul_cancel (by positivity : (n : ℝ) + 1 ≠ 0), one_mul]

/-- **Constant-shift translation invariance of `mongeAmpereVariational`** under mass normalization
`ν one = pureMongeAmpere B ι L₀ 0 one`. -/
theorem IsStokesFlat.mongeAmpereVariational_add_smul {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {one : F} (hS : IsStokesFlat B ι one) (L₀ : E)
    {ν : F →ₗ[ℝ] ℝ} (hν : ν one = pureMongeAmpere B ι L₀ 0 one) (φ : F) (c : ℝ) :
    mongeAmpereVariational B ι L₀ ν (φ + c • one) = mongeAmpereVariational B ι L₀ ν φ := by
  rw [mongeAmpereVariational_def, mongeAmpereVariational_def,
    hS.mongeAmpereEnergy_add_smul hB L₀ φ c, map_add, map_smul, smul_eq_mul, hν]; ring

end PotentialAndStokes

section CocycleAndDerivatives

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **Exact cocycle formula**: `E_{B, ι, L₀}(φ) - E_{B, ι, L₀}(ψ) = E_{B, ι, L_ψ}(φ - ψ)`. -/
theorem mongeAmpereEnergy_sub_mongeAmpereEnergy {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E) (φ ψ : F) :
    mongeAmpereEnergy B ι L₀ φ - mongeAmpereEnergy B ι L₀ ψ =
      mongeAmpereEnergy B ι (twistedClass ι L₀ ψ) (φ - ψ) := by
  have hadd := mongeAmpereEnergy_add hB ι L₀ ψ (φ - ψ); rw [add_sub_cancel] at hadd; linarith

/-- Re-anchoring `L₀` at `twistedClass ι L₀ χ` in `aubinMabuchiJ` translates both arguments. -/
theorem aubinMabuchiJ_twistedClass {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (χ ψ φ : F) :
    aubinMabuchiJ B ι (twistedClass ι L₀ χ) ψ φ = aubinMabuchiJ B ι L₀ (χ + ψ) (χ + φ) := by
  rw [aubinMabuchiJ_def, aubinMabuchiJ_def, pureMongeAmpere_twistedClass,
    mongeAmpereEnergy_sub_mongeAmpereEnergy hB ι (twistedClass ι L₀ χ) φ ψ,
    mongeAmpereEnergy_sub_mongeAmpereEnergy hB ι L₀ (χ + φ) (χ + ψ),
    twistedClass_add, add_sub_add_left_eq_sub]

/-- **First directional derivative of Monge–Ampère energy** along `t ↦ φ + t • v`. -/
theorem hasDerivAt_mongeAmpereEnergy {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ v : F) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mongeAmpereEnergy B ι L₀ (φ + t • v))
      (pureMongeAmpere B ι L₀ (φ + t₀ • v) v) t₀ := by
  have hfun : (fun t : ℝ ↦ mongeAmpereEnergy B ι L₀ (φ + t • v)) = fun t : ℝ ↦
      (1 / ((n : ℝ) + 1)) * (B (fun _ ↦ twistedClass ι L₀ φ + t • ι v) - B (fun _ ↦ L₀)) := by
    ext t; rw [mongeAmpereEnergy_eq_of_isSymmetric hB, twistedClass_add_right, map_smul]
  rw [hfun]
  have hmul := (hasDerivAt_const t₀ (1 / ((n : ℝ) + 1))).mul
    ((hasDerivAt_multilinear_diag B (twistedClass ι L₀ φ) (ι v) t₀).sub
      (hasDerivAt_const t₀ (B (fun _ ↦ L₀))))
  convert hmul using 1
  have hterm : ∀ j : Fin (n + 1),
      B (Function.update (fun _ : Fin (n + 1) ↦ twistedClass ι L₀ φ + t₀ • ι v) j (ι v)) =
        pureMongeAmpere B ι L₀ (φ + t₀ • v) v := fun j ↦ by
    rw [apply_update_eq_cons_of_isSymmetric hB, pureMongeAmpere_apply]
    congr 1; ext k; exact Fin.cases rfl (fun _ ↦ by rw [twistedClass_add_right, map_smul]) k
  simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, sub_zero, zero_mul, zero_add]
  rw [← mul_assoc, one_div_mul_cancel (by positivity : (n : ℝ) + 1 ≠ 0), one_mul]

/-- `deriv` form of `AlgebraicGeometry.hasDerivAt_mongeAmpereEnergy`. -/
theorem deriv_mongeAmpereEnergy {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ v : F) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ mongeAmpereEnergy B ι L₀ (φ + t • v)) t₀ =
      pureMongeAmpere B ι L₀ (φ + t₀ • v) v := (hasDerivAt_mongeAmpereEnergy hB ι L₀ φ v t₀).deriv

/-- **First directional derivative of `mongeAmpereVariational`** along `t ↦ φ + t • v`. -/
theorem hasDerivAt_mongeAmpereVariational {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E) (ν : F →ₗ[ℝ] ℝ) (φ v : F) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mongeAmpereVariational B ι L₀ ν (φ + t • v))
      (pureMongeAmpere B ι L₀ (φ + t₀ • v) v - ν v) t₀ := by
  have hν : HasDerivAt (fun t : ℝ ↦ ν (φ + t • v)) (ν v) t₀ := by
    have hl : (fun t : ℝ ↦ ν (φ + t • v)) = fun t : ℝ ↦ ν φ + t * ν v :=
      funext fun t ↦ by rw [map_add, map_smul, smul_eq_mul]
    rw [hl]; simpa [one_mul] using ((hasDerivAt_id t₀).mul_const (ν v)).const_add (ν φ)
  exact (hasDerivAt_mongeAmpereEnergy hB ι L₀ φ v t₀).sub hν

/-- `deriv` form of `AlgebraicGeometry.hasDerivAt_mongeAmpereVariational`. -/
theorem deriv_mongeAmpereVariational {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (ν : F →ₗ[ℝ] ℝ) (φ v : F) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ mongeAmpereVariational B ι L₀ ν (φ + t • v)) t₀ =
      pureMongeAmpere B ι L₀ (φ + t₀ • v) v - ν v :=
  (hasDerivAt_mongeAmpereVariational hB ι L₀ ν φ v t₀).deriv

/-- **Directional derivative of `pureMongeAmpere`** (`n = m + 1 ≥ 1`) along `t ↦ φ + t • v`. -/
theorem hasDerivAt_pureMongeAmpere {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ v : F) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pureMongeAmpere B ι L₀ (φ + t • v) v) (((m + 1 : ℕ) : ℝ) *
      B (Fin.cons (ι v) (Fin.cons (ι v) (fun _ : Fin m ↦ twistedClass ι L₀ (φ + t₀ • v))))) t₀ := by
  have hfun : (fun t : ℝ ↦ pureMongeAmpere B ι L₀ (φ + t • v) v) =
      fun t : ℝ ↦ (B.curryLeft (ι v)) (fun _ : Fin (m + 1) ↦ twistedClass ι L₀ φ + t • ι v) := by
    ext t; rw [pureMongeAmpere_apply, MultilinearMap.curryLeft_apply]
    congr 1; ext k; exact Fin.cases rfl (fun _ ↦ by rw [twistedClass_add_right, map_smul]) k
  rw [hfun]
  convert hasDerivAt_multilinear_diag (B.curryLeft (ι v)) (twistedClass ι L₀ φ) (ι v) t₀ using 1
  have hterm : ∀ j : Fin (m + 1),
      (B.curryLeft (ι v))
        (Function.update (fun _ : Fin (m + 1) ↦ twistedClass ι L₀ φ + t₀ • ι v) j (ι v)) =
        B (Fin.cons (ι v) (Fin.cons (ι v) (fun _ : Fin m ↦ twistedClass ι L₀ (φ + t₀ • v)))) :=
    fun j ↦ by
      rw [MultilinearMap.curryLeft_apply, cons_update_eq_cons_cons_of_isSymmetric hB]
      congr 1; ext k; refine Fin.cases rfl (fun i ↦ Fin.cases rfl (fun _ ↦ ?_) i) k
      rw [twistedClass_add_right, map_smul]
  simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `deriv` form of `AlgebraicGeometry.hasDerivAt_pureMongeAmpere`. -/
theorem deriv_pureMongeAmpere {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ v : F) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ pureMongeAmpere B ι L₀ (φ + t • v) v) t₀ = ((m + 1 : ℕ) : ℝ) *
      B (Fin.cons (ι v) (Fin.cons (ι v) (fun _ : Fin m ↦ twistedClass ι L₀ (φ + t₀ • v)))) :=
  (hasDerivAt_pureMongeAmpere hB ι L₀ φ v t₀).deriv

/-- **Second directional derivative of Monge–Ampère energy** (`n = m + 1 ≥ 1`). -/
theorem deriv_deriv_mongeAmpereEnergy {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ v : F) (t₀ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ mongeAmpereEnergy B ι L₀ (φ + t • v))) t₀ = ((m + 1 : ℕ) : ℝ) *
      B (Fin.cons (ι v) (Fin.cons (ι v) (fun _ : Fin m ↦ twistedClass ι L₀ (φ + t₀ • v)))) := by
  have hd1 : deriv (fun t : ℝ ↦ mongeAmpereEnergy B ι L₀ (φ + t • v)) =
      fun t : ℝ ↦ pureMongeAmpere B ι L₀ (φ + t • v) v :=
    funext fun t ↦ deriv_mongeAmpereEnergy hB ι L₀ φ v t
  rw [hd1, deriv_pureMongeAmpere hB ι L₀ φ v t₀]

/-- Second directional derivative of `mongeAmpereEnergy` via `verticalDirichletForm`. -/
theorem deriv_deriv_mongeAmpereEnergy_eq_neg_mul_verticalDirichletForm {m : ℕ}
    {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E)
    (φ v : F) (t₀ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ mongeAmpereEnergy B ι L₀ (φ + t • v))) t₀ = -(((m + 1 : ℕ) : ℝ) *
      verticalDirichletForm B ι (fun _ : Fin m ↦ twistedClass ι L₀ (φ + t₀ • v)) v v) := by
  rw [deriv_deriv_mongeAmpereEnergy hB, verticalDirichletForm_apply, mul_neg, neg_neg]

end CocycleAndDerivatives

/-! ### 5. Aubin–Mabuchi Bounds, Concavity, Variational Principle, and Calabi Uniqueness -/

section VariationalTheory

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private noncomputable def aubinMabuchiStepTerm {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ ψ : F) (j : Fin n) : ℝ :=
  -B (Fin.cons (ι (φ - ψ)) (Function.update
    (fun i : Fin n ↦ if i.val < j.val then twistedClass ι L₀ φ else twistedClass ι L₀ ψ)
    j (ι (φ - ψ))))

private lemma aubinMabuchiStepTerm_nonneg {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} {ι : F →ₗ[ℝ] E}
    {L₀ : E} {C : Set F} (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C)
    (hψ : ψ ∈ C) (j : Fin n) : 0 ≤ aubinMabuchiStepTerm B ι L₀ φ ψ j := by
  rw [aubinMabuchiStepTerm, Left.nonneg_neg_iff]
  let χ : Fin n → F := fun i ↦ if i.val < j.val then φ else ψ
  have htw : (fun i : Fin n ↦
        if i.val < j.val then twistedClass ι L₀ φ else twistedClass ι L₀ ψ) =
      fun i : Fin n ↦ twistedClass ι L₀ (χ i) := by ext i; dsimp [χ]; split_ifs <;> rfl
  rw [htw]; exact hC (φ - ψ) χ (fun i ↦ by dsimp [χ]; split_ifs <;> assumption) j

private lemma aubinMabuchi_partial_sub_eq_sum {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ ψ : F) : ∀ k : ℕ, k ≤ n →
      pureMongeAmpere B ι L₀ ψ (φ - ψ) - B (Fin.cons (ι (φ - ψ))
        (fun i : Fin n ↦ if i.val < k then twistedClass ι L₀ φ else twistedClass ι L₀ ψ)) =
      ∑ j : Fin n, if j.val < k then aubinMabuchiStepTerm B ι L₀ φ ψ j else 0 := by
  intro k hk
  let u := φ - ψ
  let G : ℕ → Fin n → E := fun m i ↦ if i.val < m then twistedClass ι L₀ φ else twistedClass ι L₀ ψ
  induction k with
  | zero => simp [pureMongeAmpere_apply]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    let j₀ : Fin n := ⟨k, hkn⟩
    have htw : twistedClass ι L₀ φ = twistedClass ι L₀ ψ + ι u := by
      have h := twistedClass_add_right ι L₀ ψ u; rwa [add_sub_cancel] at h
    have hsucc : G (k + 1) = Function.update (G k) j₀ (twistedClass ι L₀ ψ + ι u) :=
      funext fun i ↦ by
        by_cases hij : i = j₀
        · subst hij; simp [G, j₀, htw]
        · have hiff : i.val < k + 1 ↔ i.val < k := by
            have : i.val ≠ k := fun hv ↦ hij (Fin.ext hv); omega
          simp [G, hij, hiff]
    have hdiff : B (Fin.cons (ι u) (G k)) - B (Fin.cons (ι u) (G (k + 1))) =
        aubinMabuchiStepTerm B ι L₀ φ ψ j₀ := by
      have hmap := (B.curryLeft (ι u)).map_update_add (G k) j₀ (twistedClass ι L₀ ψ) (ι u)
      simp only [MultilinearMap.curryLeft_apply] at hmap
      rw [hsucc, hmap, Function.update_eq_self_iff.mpr (by simp [G, j₀]), aubinMabuchiStepTerm]
      ring
    have hsum : (∑ j : Fin n, if j.val < k + 1 then aubinMabuchiStepTerm B ι L₀ φ ψ j else 0) =
        (∑ j : Fin n, if j.val < k then aubinMabuchiStepTerm B ι L₀ φ ψ j else 0) +
          aubinMabuchiStepTerm B ι L₀ φ ψ j₀ := by
      have hf : (fun j : Fin n ↦
            if j.val < k + 1 then aubinMabuchiStepTerm B ι L₀ φ ψ j else 0) = fun j : Fin n ↦
          (if j.val < k then aubinMabuchiStepTerm B ι L₀ φ ψ j else 0) +
            (if j = j₀ then aubinMabuchiStepTerm B ι L₀ φ ψ j else 0) := funext fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · have hiff : j.val < k + 1 ↔ j.val < k := by
            have : j.val ≠ k := fun hv ↦ hj (Fin.ext hv); omega
          simp [hj, hiff]
      rw [hf, sum_add_distrib, sum_ite_eq' univ j₀]; simp
    rw [hsum, ← ih (Nat.le_of_lt hkn), ← hdiff]; dsimp [G, u]; ring

private lemma aubinMabuchiI_eq_sum_stepTerm {n : ℕ} (B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ)
    (ι : F →ₗ[ℝ] E) (L₀ : E) (φ ψ : F) :
    aubinMabuchiI B ι L₀ φ ψ = ∑ j : Fin n, aubinMabuchiStepTerm B ι L₀ φ ψ j := by
  have hn := aubinMabuchi_partial_sub_eq_sum B ι L₀ φ ψ n le_rfl
  have ht : (fun i : Fin n ↦ if i.val < n then twistedClass ι L₀ φ else twistedClass ι L₀ ψ) =
      fun _ : Fin n ↦ twistedClass ι L₀ φ := funext fun i ↦ by simp [i.isLt]
  rw [ht, ← pureMongeAmpere_apply, ← aubinMabuchiI_def] at hn
  rw [hn]; exact sum_congr rfl fun j _ ↦ by simp [j.isLt]

private lemma succ_mul_aubinMabuchiJ_eq_weighted_sum {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (ι : F →ₗ[ℝ] E) (L₀ : E) (ψ φ : F) :
    ((n : ℝ) + 1) * aubinMabuchiJ B ι L₀ ψ φ = ∑ j : Fin n,
      ((univ.filter (fun k : Fin (n + 1) ↦ j.val < k.val)).card : ℝ) *
        aubinMabuchiStepTerm B ι L₀ φ ψ j := by
  rw [aubinMabuchiJ_def, mongeAmpereEnergy_sub_mongeAmpereEnergy hB ι L₀ φ ψ,
    mongeAmpereEnergy_def, mul_sub, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have hc : ((n : ℝ) + 1) * pureMongeAmpere B ι L₀ ψ (φ - ψ) =
      ∑ _k : Fin (n + 1), pureMongeAmpere B ι L₀ ψ (φ - ψ) := by simp [sum_const, nsmul_eq_mul]
  rw [hc, ← sum_sub_distrib]
  have ht : ∀ k : Fin (n + 1), pureMongeAmpere B ι L₀ ψ (φ - ψ) - B (Fin.cons (ι (φ - ψ))
      (fun i : Fin n ↦ if i.val < k.val then twistedClass ι (twistedClass ι L₀ ψ) (φ - ψ)
        else twistedClass ι L₀ ψ)) =
      ∑ j : Fin n, if j.val < k.val then aubinMabuchiStepTerm B ι L₀ φ ψ j else 0 := fun k ↦ by
    simp only [twistedClass_sub_cancel]
    exact aubinMabuchi_partial_sub_eq_sum B ι L₀ φ ψ k.val (Nat.le_of_lt_succ k.isLt)
  rw [sum_congr rfl fun k _ ↦ ht k, sum_comm]
  exact sum_congr rfl fun j _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- **Nonnegativity of `aubinMabuchiI`** on any vertically semipositive subset `C : Set F`. -/
theorem aubinMabuchiI_nonneg {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} {ι : F →ₗ[ℝ] E} {L₀ : E}
    {C : Set F} (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C) (hψ : ψ ∈ C) :
    0 ≤ aubinMabuchiI B ι L₀ φ ψ := by
  rw [aubinMabuchiI_eq_sum_stepTerm]
  exact sum_nonneg fun j _ ↦ aubinMabuchiStepTerm_nonneg hC hφ hψ j

/-- **Sharp Aubin–Mabuchi lower bound**: `(1 / (n + 1)) * I(φ, ψ) ≤ J(ψ, φ)` on `C`. -/
theorem one_div_succ_mul_aubinMabuchiI_le_aubinMabuchiJ {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F}
    (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C) (hψ : ψ ∈ C) :
    (1 / ((n : ℝ) + 1)) * aubinMabuchiI B ι L₀ φ ψ ≤ aubinMabuchiJ B ι L₀ ψ φ := by
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm,
    succ_mul_aubinMabuchiJ_eq_weighted_sum hB, aubinMabuchiI_eq_sum_stepTerm]
  refine sum_le_sum fun j _ ↦ ?_
  have hc : 1 ≤ (univ.filter (fun k : Fin (n + 1) ↦ j.val < k.val)).card :=
    Finset.one_le_card.mpr ⟨j.succ, mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self j.val⟩⟩
  simpa using mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hc)
    (aubinMabuchiStepTerm_nonneg hC hφ hψ j)

/-- **Sharp Aubin–Mabuchi upper bound**: `J(ψ, φ) ≤ (n / (n + 1)) * I(φ, ψ)` on `C`. -/
theorem aubinMabuchiJ_le_div_succ_mul_aubinMabuchiI {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F}
    (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C) (hψ : ψ ∈ C) :
    aubinMabuchiJ B ι L₀ ψ φ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * aubinMabuchiI B ι L₀ φ ψ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (aubinMabuchiJ B ι L₀ ψ φ),
    succ_mul_aubinMabuchiJ_eq_weighted_sum hB, aubinMabuchiI_eq_sum_stepTerm, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hsub : univ.filter (fun k : Fin (n + 1) ↦ j.val < k.val) ⊆ univ.erase 0 := fun k hk ↦ by
    rw [mem_filter] at hk
    exact mem_erase.mpr ⟨fun h0 ↦ by subst h0; exact Nat.not_lt_zero _ hk.2, mem_univ k⟩
  have hc : (univ.filter (fun k : Fin (n + 1) ↦ j.val < k.val)).card ≤ n :=
    (card_le_card hsub).trans_eq (by simp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (aubinMabuchiStepTerm_nonneg hC hφ hψ j)

/-- **Nonnegativity of `aubinMabuchiJ`** on a vertically semipositive set `C`. -/
theorem aubinMabuchiJ_nonneg {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F} (hC : IsVerticallySemipositive B ι L₀ C) {ψ φ : F}
    (hψ : ψ ∈ C) (hφ : φ ∈ C) : 0 ≤ aubinMabuchiJ B ι L₀ ψ φ :=
  (mul_nonneg (by positivity) (aubinMabuchiI_nonneg hC hφ hψ)).trans
    (one_div_succ_mul_aubinMabuchiI_le_aubinMabuchiJ hB hC hφ hψ)

/-- **Concavity of Monge–Ampère energy** on a convex vertically semipositive set `C`. -/
theorem concaveOn_mongeAmpereEnergy {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F} (hconv : Convex ℝ C)
    (hC : IsVerticallySemipositive B ι L₀ C) : ConcaveOn ℝ C (mongeAmpereEnergy B ι L₀) := by
  refine ⟨hconv, fun φ hφ ψ hψ a b ha hb hab ↦ ?_⟩
  set E' := mongeAmpereEnergy B ι L₀; let χ : F := a • φ + b • ψ
  have hχ : χ ∈ C := hconv hφ hψ ha hb hab
  have hcomb := add_nonneg (mul_nonneg ha (aubinMabuchiJ_nonneg hB hC hχ hφ))
    (mul_nonneg hb (aubinMabuchiJ_nonneg hB hC hχ hψ))
  rw [aubinMabuchiJ_def, aubinMabuchiJ_def] at hcomb
  have hlin : a * pureMongeAmpere B ι L₀ χ (φ - χ) + b * pureMongeAmpere B ι L₀ χ (ψ - χ) = 0 := by
    have hv : a • (φ - χ) + b • (ψ - χ) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hv, map_zero]
  have halg : a * (pureMongeAmpere B ι L₀ χ (φ - χ) - (E' φ - E' χ)) +
      b * (pureMongeAmpere B ι L₀ χ (ψ - χ) - (E' ψ - E' χ)) =
      (a + b) * E' χ - (a * E' φ + b * E' ψ) := by linear_combination hlin
  rw [halg, hab, one_mul] at hcomb
  simpa [smul_eq_mul, χ] using sub_nonneg.mp hcomb

/-- **Concavity of `mongeAmpereVariational`** on a convex vertically semipositive set `C`. -/
theorem concaveOn_mongeAmpereVariational {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F} (hconv : Convex ℝ C)
    (hC : IsVerticallySemipositive B ι L₀ C) (ν : F →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ C (mongeAmpereVariational B ι L₀ ν) := by
  have hE := concaveOn_mongeAmpereEnergy hB hconv hC
  refine ⟨hconv, fun φ hφ ψ hψ a b ha hb hab ↦ ?_⟩
  have hineq := hE.2 hφ hψ ha hb hab; simp only [smul_eq_mul] at hineq ⊢
  rw [mongeAmpereVariational_def, mongeAmpereVariational_def, mongeAmpereVariational_def,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linarith

/-- **Variational increment identity**: `ℱ_ν(φ) - ℱ_ν(ψ) = J(φ, ψ)` when `MA(φ) = ν`. -/
theorem mongeAmpereVariational_sub_eq_aubinMabuchiJ {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    {ι : F →ₗ[ℝ] E} {L₀ : E} {ν : F →ₗ[ℝ] ℝ} {φ : F} (hφ : pureMongeAmpere B ι L₀ φ = ν) (ψ : F) :
    mongeAmpereVariational B ι L₀ ν φ - mongeAmpereVariational B ι L₀ ν ψ =
      aubinMabuchiJ B ι L₀ φ ψ := by
  have hlin : ν φ - ν ψ = -pureMongeAmpere B ι L₀ φ (ψ - φ) := by
    rw [← hφ, ← map_sub, ← map_neg, neg_sub]
  rw [mongeAmpereVariational_def, mongeAmpereVariational_def, aubinMabuchiJ_def]; linarith

/-- **Quantitative variational coercion**: `(1 / (n + 1)) * I(φ, ψ) ≤ ℱ_ν(φ) - ℱ_ν(ψ)` on `C`. -/
theorem one_div_succ_mul_aubinMabuchiI_le_mongeAmpereVariational_sub {n : ℕ}
    {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F}
    {ν : F →ₗ[ℝ] ℝ} {φ ψ : F} (hC : IsVerticallySemipositive B ι L₀ C) (hφC : φ ∈ C) (hψC : ψ ∈ C)
    (hφ : pureMongeAmpere B ι L₀ φ = ν) : (1 / ((n : ℝ) + 1)) * aubinMabuchiI B ι L₀ φ ψ ≤
      mongeAmpereVariational B ι L₀ ν φ - mongeAmpereVariational B ι L₀ ν ψ := by
  rw [mongeAmpereVariational_sub_eq_aubinMabuchiJ hφ ψ, aubinMabuchiI_symm]
  exact one_div_succ_mul_aubinMabuchiI_le_aubinMabuchiJ hB hC hψC hφC

/-- **Boucksom–Favre–Jonsson forward maximization**: solutions to `MA(φ) = ν` maximize `ℱ_ν`. -/
theorem mongeAmpereVariational_le_of_pureMongeAmpere_eq {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F} {ν : F →ₗ[ℝ] ℝ} {φ ψ : F}
    (hC : IsVerticallySemipositive B ι L₀ C) (hφC : φ ∈ C) (hψC : ψ ∈ C)
    (hφ : pureMongeAmpere B ι L₀ φ = ν) :
    mongeAmpereVariational B ι L₀ ν ψ ≤ mongeAmpereVariational B ι L₀ ν φ := by
  have hsub := one_div_succ_mul_aubinMabuchiI_le_mongeAmpereVariational_sub hB hC hφC hψC hφ
  have hnonneg : 0 ≤ (1 / ((n : ℝ) + 1)) * aubinMabuchiI B ι L₀ φ ψ :=
    mul_nonneg (by positivity) (aubinMabuchiI_nonneg hC hφC hψC)
  linarith

/-- **Boucksom–Favre–Jonsson Euler–Lagrange converse**: a maximizer of `ℱ_ν` on a radially
absorbing subset `C` around `φ` solves `pureMongeAmpere B ι L₀ φ = ν`. -/
theorem pureMongeAmpere_eq_of_mongeAmpereVariational_le {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F} {ν : F →ₗ[ℝ] ℝ} {φ : F}
    (hmax : ∀ ψ ∈ C, mongeAmpereVariational B ι L₀ ν ψ ≤ mongeAmpereVariational B ι L₀ ν φ)
    (habs : ∀ v : F, ∃ δ > (0 : ℝ), ∀ t : ℝ, |t| < δ → φ + t • v ∈ C) :
    pureMongeAmpere B ι L₀ φ = ν := by
  ext v; obtain ⟨δ, hδ, hmem⟩ := habs v
  have hloc : IsLocalMax (fun t : ℝ ↦ mongeAmpereVariational B ι L₀ ν (φ + t • v)) 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun t ht ↦ by
      simpa using hmax (φ + t • v) (hmem t (by simpa [Real.dist_eq] using ht))
  have hd : HasDerivAt (fun t : ℝ ↦ mongeAmpereVariational B ι L₀ ν (φ + t • v))
      (pureMongeAmpere B ι L₀ φ v - ν v) 0 := by
    simpa using hasDerivAt_mongeAmpereVariational hB ι L₀ ν φ v 0
  exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hd)

/-- **Constrained Boucksom–Favre–Jonsson variational equivalence** on a radially absorbing
vertically semipositive subset `C`. -/
theorem pureMongeAmpere_eq_iff_mongeAmpereVariational_le_on {n : ℕ}
    {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F}
    {ν : F →ₗ[ℝ] ℝ} {φ : F} (hC : IsVerticallySemipositive B ι L₀ C)
    (habs : ∀ v : F, ∃ δ > (0 : ℝ), ∀ t : ℝ, |t| < δ → φ + t • v ∈ C) :
    pureMongeAmpere B ι L₀ φ = ν ↔
      ∀ ψ ∈ C, mongeAmpereVariational B ι L₀ ν ψ ≤ mongeAmpereVariational B ι L₀ ν φ := by
  refine ⟨fun hφ ψ hψ ↦ ?_, fun hmax ↦ pureMongeAmpere_eq_of_mongeAmpereVariational_le hB hmax habs⟩
  obtain ⟨δ, hδ, hmem⟩ := habs 0
  exact mongeAmpereVariational_le_of_pureMongeAmpere_eq hB hC
    (by simpa using hmem 0 (by simpa using hδ)) hψ hφ

/-- **Global Boucksom–Favre–Jonsson variational equivalence** when `Set.univ` is vertically
semipositive. -/
theorem pureMongeAmpere_eq_iff_forall_mongeAmpereVariational_le {n : ℕ}
    {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E}
    (hC : IsVerticallySemipositive B ι L₀ Set.univ) (ν : F →ₗ[ℝ] ℝ) (φ : F) :
    pureMongeAmpere B ι L₀ φ = ν ↔
      ∀ ψ : F, mongeAmpereVariational B ι L₀ ν ψ ≤ mongeAmpereVariational B ι L₀ ν φ := by
  have habs : ∀ v : F, ∃ δ > (0 : ℝ), ∀ t : ℝ, |t| < δ → φ + t • v ∈ (Set.univ : Set F) :=
    fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩
  rw [pureMongeAmpere_eq_iff_mongeAmpereVariational_le_on hB hC habs]
  exact ⟨fun h ψ ↦ h ψ trivial, fun h ψ _ ↦ h ψ⟩

/-- Vanishing of `aubinMabuchiI` whenever two potentials have equal pure Monge–Ampère operators. -/
theorem aubinMabuchiI_eq_zero_of_pureMongeAmpere_eq {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    {ι : F →ₗ[ℝ] E} {L₀ : E} {φ ψ : F} (hMA : pureMongeAmpere B ι L₀ φ = pureMongeAmpere B ι L₀ ψ) :
    aubinMabuchiI B ι L₀ φ ψ = 0 := by rw [aubinMabuchiI_def, hMA, sub_self]

/-- **Vanishing of vertical self-intersection under equal Monge–Ampère measures** (`n = m + 1 ≥ 1`):
`B(ι(φ - ψ), ι(φ - ψ), L_φ, …, L_φ) = 0`. -/
theorem cons_cons_sub_eq_zero_of_pureMongeAmpere_eq {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F}
    (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C) (hψ : ψ ∈ C)
    (hMA : pureMongeAmpere B ι L₀ φ = pureMongeAmpere B ι L₀ ψ) :
    B (Fin.cons (ι (φ - ψ)) (Fin.cons (ι (φ - ψ)) (fun _ : Fin m ↦ twistedClass ι L₀ φ))) = 0 := by
  have hsum : ∑ j : Fin (m + 1), aubinMabuchiStepTerm B ι L₀ φ ψ j = 0 := by
    rw [← aubinMabuchiI_eq_sum_stepTerm]; exact aubinMabuchiI_eq_zero_of_pureMongeAmpere_eq hMA
  have hall := (sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ aubinMabuchiStepTerm_nonneg hC hφ hψ j)).mp hsum
  have hlast := hall (Fin.last m) (mem_univ _)
  rw [aubinMabuchiStepTerm, neg_eq_zero, cons_update_eq_cons_cons_of_isSymmetric hB] at hlast
  convert hlast using 2; ext k
  refine Fin.cases rfl (fun i ↦ Fin.cases rfl (fun l ↦ ?_) i) k
  simp only [Fin.cons_succ, succAbove_val_lt_iff]; simp only [Fin.val_last, l.isLt, ↓reduceIte]

/-- Vertical Dirichlet-form restatement of `cons_cons_sub_eq_zero_of_pureMongeAmpere_eq`. -/
theorem verticalDirichletForm_sub_eq_zero_of_pureMongeAmpere_eq {m : ℕ}
    {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F}
    (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C) (hψ : ψ ∈ C)
    (hMA : pureMongeAmpere B ι L₀ φ = pureMongeAmpere B ι L₀ ψ) :
    verticalDirichletForm B ι (fun _ : Fin m ↦ twistedClass ι L₀ φ) (φ - ψ) (φ - ψ) = 0 := by
  rw [verticalDirichletForm_apply,
    cons_cons_sub_eq_zero_of_pureMongeAmpere_eq hB hC hφ hψ hMA, neg_zero]

/-- **Calabi uniqueness via vanishing Aubin–Mabuchi energy** (`n = m + 1 ≥ 1`). -/
theorem exists_sub_eq_smul_of_pureMongeAmpere_eq {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F} {one : F}
    (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C) (hψ : ψ ∈ C)
    (haniso : ∀ u : F,
      B (Fin.cons (ι u) (Fin.cons (ι u) (fun _ : Fin m ↦ twistedClass ι L₀ φ))) = 0 →
        ∃ c : ℝ, u = c • one)
    (hMA : pureMongeAmpere B ι L₀ φ = pureMongeAmpere B ι L₀ ψ) : ∃ c : ℝ, φ - ψ = c • one :=
  haniso (φ - ψ) (cons_cons_sub_eq_zero_of_pureMongeAmpere_eq hB hC hφ hψ hMA)

/-- Under `IsStokesFlat B ι one` and symmetry of `B`, `pureMongeAmpere` is shift-invariant. -/
theorem IsStokesFlat.pureMongeAmpere_add_smul_eq {n : ℕ} {B : (Fin (n + 1) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {one : F} (hS : IsStokesFlat B ι one) (L₀ : E)
    (φ : F) (c : ℝ) : pureMongeAmpere B ι L₀ (φ + c • one) = pureMongeAmpere B ι L₀ φ := by
  ext f; apply sub_eq_zero.mp
  have htw : (fun _ : Fin n ↦ twistedClass ι L₀ (φ + c • one)) =
      fun _ : Fin n ↦ twistedClass ι L₀ φ + ι (c • one) :=
    funext fun _ ↦ twistedClass_add_right ι L₀ φ (c • one)
  have hdiff : pureMongeAmpere B ι L₀ (φ + c • one) f - pureMongeAmpere B ι L₀ φ f =
      (B.curryLeft (ι f)) (fun _ : Fin n ↦ twistedClass ι L₀ φ + ι (c • one)) -
        (B.curryLeft (ι f)) (fun _ : Fin n ↦ twistedClass ι L₀ φ) := by
    rw [pureMongeAmpere_apply, pureMongeAmpere_apply, htw]; rfl
  rw [hdiff, multilinear_const_add_sub]; refine sum_eq_zero fun j _ ↦ ?_
  rw [MultilinearMap.curryLeft_apply, cons_update_eq_cons_of_isSymmetric hB,
    map_smul, B.cons_smul, smul_eq_mul, isStokesFlat_iff.mp hS j f _, mul_zero]

/-- **Full Calabi uniqueness equivalence** up to scalar multiples of `one : F`. -/
theorem pureMongeAmpere_eq_iff_exists_sub_eq_smul {m : ℕ} {B : (Fin (m + 2) → E) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {ι : F →ₗ[ℝ] E} {L₀ : E} {C : Set F} {one : F} (hS : IsStokesFlat B ι one)
    (hC : IsVerticallySemipositive B ι L₀ C) {φ ψ : F} (hφ : φ ∈ C) (hψ : ψ ∈ C)
    (haniso : ∀ u : F,
      B (Fin.cons (ι u) (Fin.cons (ι u) (fun _ : Fin m ↦ twistedClass ι L₀ φ))) = 0 →
        ∃ c : ℝ, u = c • one) :
    pureMongeAmpere B ι L₀ φ = pureMongeAmpere B ι L₀ ψ ↔ ∃ c : ℝ, φ - ψ = c • one := by
  refine ⟨exists_sub_eq_smul_of_pureMongeAmpere_eq hB hC hφ hψ haniso, ?_⟩
  rintro ⟨c, hc⟩; rw [sub_eq_iff_eq_add'.mp hc, hS.pureMongeAmpere_add_smul_eq hB]

end VariationalTheory

/-! ### 6. Domain-Authentic `[Nontrivial]` Witnesses on `ℝ × ℝ` -/

section NontrivialWitnesses

/-- Curve-type symmetric Deligne bilinear pairing `a₁ * φ₂ + a₂ * φ₁ - φ₁ * φ₂` on `ℝ × ℝ`. -/
noncomputable def energySemipositiveWitnessPairing : (Fin 2 → ℝ × ℝ) →ₘₗ[ℝ] ℝ :=
  let π := MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ
  π.compLinearMap ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ] +
    π.compLinearMap ![LinearMap.snd ℝ ℝ ℝ, LinearMap.fst ℝ ℝ ℝ] -
    π.compLinearMap ![LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ]

/-- Explicit definition of `AlgebraicGeometry.energySemipositiveWitnessPairing`. -/
theorem energySemipositiveWitnessPairing_def : energySemipositiveWitnessPairing =
    let π := MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ
    π.compLinearMap ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ] +
      π.compLinearMap ![LinearMap.snd ℝ ℝ ℝ, LinearMap.fst ℝ ℝ ℝ] -
      π.compLinearMap ![LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ] := rfl

/-- Explicit formula for `energySemipositiveWitnessPairing` on `v : Fin 2 → ℝ × ℝ`. -/
@[simp, grind =]
theorem energySemipositiveWitnessPairing_apply (v : Fin 2 → ℝ × ℝ) :
    energySemipositiveWitnessPairing v =
      (v 0).1 * (v 1).2 + (v 1).1 * (v 0).2 - (v 0).2 * (v 1).2 := by
  simp [energySemipositiveWitnessPairing_def, Fin.prod_univ_two, mul_comm]

/-- `energySemipositiveWitnessPairing` is symmetric. -/
theorem isSymmetric_energySemipositiveWitnessPairing :
    energySemipositiveWitnessPairing.IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]; intro σ v
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl <;>
    simp [energySemipositiveWitnessPairing_apply, add_comm, mul_comm]

/-- Positive `[Nontrivial]` witness: `Set.univ : Set ℝ` is globally vertically semipositive. -/
theorem isVerticallySemipositive_energySemipositiveWitnessPairing :
    IsVerticallySemipositive energySemipositiveWitnessPairing
      (LinearMap.inr ℝ ℝ ℝ) (1, 0) Set.univ := by
  rw [isVerticallySemipositive_univ_iff isSymmetric_energySemipositiveWitnessPairing]
  intro v _; rw [energySemipositiveWitnessPairing_apply]
  simp only [Fin.cons_zero, Fin.cons_one, LinearMap.inr_apply, zero_mul, zero_add, zero_sub,
    Left.neg_nonpos_iff]
  exact mul_self_nonneg v

/-- Explicit pure Monge–Ampère evaluation `MA(φ)(f) = (1 - φ) * f` on `ℝ × ℝ`. -/
theorem pureMongeAmpere_energySemipositiveWitnessPairing_apply (φ f : ℝ) :
    pureMongeAmpere energySemipositiveWitnessPairing (LinearMap.inr ℝ ℝ ℝ) (1, 0) φ f =
      (1 - φ) * f := by
  rw [pureMongeAmpere_apply, energySemipositiveWitnessPairing_apply]
  simp only [Fin.cons_zero, Fin.cons_one, LinearMap.inr_apply, twistedClass_def,
    Prod.fst_add, Prod.snd_add]; ring

/-- Explicit concave quadratic Monge–Ampère energy `E(φ) = φ - φ ^ 2 / 2`. -/
theorem mongeAmpereEnergy_energySemipositiveWitnessPairing (φ : ℝ) :
    mongeAmpereEnergy energySemipositiveWitnessPairing (LinearMap.inr ℝ ℝ ℝ) (1, 0) φ =
      φ - φ ^ 2 / 2 := by
  rw [mongeAmpereEnergy_eq_of_isSymmetric isSymmetric_energySemipositiveWitnessPairing,
    energySemipositiveWitnessPairing_apply, energySemipositiveWitnessPairing_apply]
  simp only [twistedClass_def, LinearMap.inr_apply, Prod.fst_add, Prod.snd_add]; ring

/-- Explicit Aubin–Mabuchi `I`-functional `I(φ, ψ) = (φ - ψ) ^ 2`. -/
theorem aubinMabuchiI_energySemipositiveWitnessPairing (φ ψ : ℝ) :
    aubinMabuchiI energySemipositiveWitnessPairing (LinearMap.inr ℝ ℝ ℝ) (1, 0) φ ψ =
      (φ - ψ) ^ 2 := by
  rw [aubinMabuchiI_def, pureMongeAmpere_energySemipositiveWitnessPairing_apply,
    pureMongeAmpere_energySemipositiveWitnessPairing_apply]; ring

/-- Explicit `[Nontrivial]` solution witness: `φ = 1 - c` solves `MA(φ) = c • LinearMap.id`. -/
theorem pureMongeAmpere_energySemipositiveWitnessPairing_solution (c : ℝ) :
    pureMongeAmpere energySemipositiveWitnessPairing (LinearMap.inr ℝ ℝ ℝ) (1, 0) (1 - c) =
      c • LinearMap.id := by
  ext; rw [pureMongeAmpere_energySemipositiveWitnessPairing_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul]; ring

/-- Global variational optimality of the explicit solution `1 - c : ℝ` on `ℝ`. -/
theorem mongeAmpereVariational_energySemipositiveWitnessPairing_le (c ψ : ℝ) :
    mongeAmpereVariational energySemipositiveWitnessPairing (LinearMap.inr ℝ ℝ ℝ) (1, 0)
        (c • LinearMap.id) ψ ≤ mongeAmpereVariational energySemipositiveWitnessPairing
        (LinearMap.inr ℝ ℝ ℝ) (1, 0) (c • LinearMap.id) (1 - c) :=
  (pureMongeAmpere_eq_iff_forall_mongeAmpereVariational_le
    isSymmetric_energySemipositiveWitnessPairing
    isVerticallySemipositive_energySemipositiveWitnessPairing (c • LinearMap.id) (1 - c)).mp
    (pureMongeAmpere_energySemipositiveWitnessPairing_solution c) ψ

/-- Anti-curve symmetric vertical-product pairing `φ₁ * φ₂` on `E = ℝ × ℝ` (`n = 1`). -/
noncomputable def energyNonSemipositiveWitnessPairing : (Fin 2 → ℝ × ℝ) →ₘₗ[ℝ] ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap ![LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ]

/-- Explicit definition of `AlgebraicGeometry.energyNonSemipositiveWitnessPairing`. -/
theorem energyNonSemipositiveWitnessPairing_def :
    energyNonSemipositiveWitnessPairing = (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap
      ![LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ] := rfl

/-- Explicit formula for `energyNonSemipositiveWitnessPairing` on `v : Fin 2 → ℝ × ℝ`. -/
@[simp, grind =]
theorem energyNonSemipositiveWitnessPairing_apply (v : Fin 2 → ℝ × ℝ) :
    energyNonSemipositiveWitnessPairing v = (v 0).2 * (v 1).2 := by
  simp [energyNonSemipositiveWitnessPairing_def, Fin.prod_univ_two]

/-- `energyNonSemipositiveWitnessPairing` is symmetric. -/
theorem isSymmetric_energyNonSemipositiveWitnessPairing :
    energyNonSemipositiveWitnessPairing.IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]; intro σ v
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl <;>
    simp [energyNonSemipositiveWitnessPairing_apply, mul_comm]

/-- Negative `[Nontrivial]` witness: `energyNonSemipositiveWitnessPairing` fails
`IsVerticallySemipositive` on `Set.univ : Set ℝ`. -/
theorem not_isVerticallySemipositive_energyNonSemipositiveWitnessPairing :
    ¬ IsVerticallySemipositive energyNonSemipositiveWitnessPairing
        (LinearMap.inr ℝ ℝ ℝ) (1, 0) Set.univ := by
  rw [isVerticallySemipositive_univ_iff isSymmetric_energyNonSemipositiveWitnessPairing]
  intro h; have h1 := h 1 Fin.elim0
  rw [energyNonSemipositiveWitnessPairing_apply] at h1; norm_num at h1

/-- Non-concavity witness: `mongeAmpereEnergy` for `energyNonSemipositiveWitnessPairing` is not
concave on `Set.univ : Set ℝ`. -/
theorem not_concaveOn_mongeAmpereEnergy_energyNonSemipositiveWitnessPairing : ¬ ConcaveOn ℝ Set.univ
        (mongeAmpereEnergy energyNonSemipositiveWitnessPairing (LinearMap.inr ℝ ℝ ℝ) (1, 0)) := by
  intro hconc
  have hmid := @hconc.2 (0 : ℝ) trivial (2 : ℝ) trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by positivity) (by positivity) (by norm_num)
  have hval : ∀ φ : ℝ,
      mongeAmpereEnergy energyNonSemipositiveWitnessPairing (LinearMap.inr ℝ ℝ ℝ) (1, 0) φ =
        φ ^ 2 / 2 := fun φ ↦ by
    rw [mongeAmpereEnergy_eq_of_isSymmetric isSymmetric_energyNonSemipositiveWitnessPairing,
      energyNonSemipositiveWitnessPairing_apply, energyNonSemipositiveWitnessPairing_apply]
    simp only [twistedClass_def, LinearMap.inr_apply, Prod.snd_add]; ring
  simp only [smul_eq_mul, hval] at hmid; norm_num at hmid

end NontrivialWitnesses

end AlgebraicGeometry
