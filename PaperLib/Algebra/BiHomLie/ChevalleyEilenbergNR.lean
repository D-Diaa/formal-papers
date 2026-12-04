module

public import PaperLib.Algebra.BiHomLie.NijenhuisRichardson

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Chevalley–Eilenberg Differential via Nijenhuis–Richardson Brackets

This module packages the Lie bracket of a Lie algebra `g` over any commutative ring `R` as an
alternating `2`-cochain `LieAlgebra.bracketAlt R g : g [⋀^Fin 2]→ₗ[R] g`, proves `μ ∘_{NR} μ = 0`
and `[μ, μ]_{NR} = 0`, defines the Nijenhuis–Richardson Chevalley–Eilenberg differential
`LieAlgebra.nrDiffAt` / `LieAlgebra.nrDiff`, identifies it with `(-1)^(k+1) • d_k` of
`TauCeti.LieModule.Cohomology`, proves `nrDiff ∘ nrDiff = 0` without dividing by `2`, and
establishes `TauCeti.IsDGLieAlgebra (alternatingCochainPiece R g) (-1) (bracketNR R g)
(nrDiff R g)`.

## Main declarations

- `LieAlgebra.bracketAlt`, `LieAlgebra.bracketAlt_compNR_self`,
  `LieAlgebra.bracketNR_lof_bracketAlt_self`, `LieAlgebra.compNR_compLinearMap`.
- `LieAlgebra.nrDiffAt`, `LieAlgebra.nrDiff`, `LieAlgebra.nrDiff_lof`,
  `LieAlgebra.nrDiffAt_compLinearMap`, `LieAlgebra.nrDiffAt_eq_d`, `LieAlgebra.nrDiffAt_nrDiffAt`,
  `LieAlgebra.nrDiff_nrDiff`, `LieAlgebra.nrDiff_mem_piece`,
  `LieAlgebra.isDGLieAlgebra_bracketNR`, `LieAlgebra.nrDiffAt_one_apply`.
-/

@[expose] public section

open scoped DirectSum

universe u v w

namespace LieAlgebra

open AlternatingMap Equiv

/-! ### 1. Chevalley–Eilenberg Differential via Nijenhuis–Richardson Brackets -/

section ChevalleyEilenbergNR

variable (R : Type u) (g : Type v) [CommRing R] [LieRing g] [LieAlgebra R g]

/-- The Lie bracket of `g` packaged as an alternating `2`-cochain `g [⋀^Fin 2]→ₗ[R] g`. -/
def bracketAlt : g [⋀^Fin 2]→ₗ[R] g :=
  (TauCeti.LieModule.Cohomology.twoCochainEquiv R g g).symm
    ⟨LieModule.toEnd R g g, lie_self⟩

variable {R g}

/-- Definitional unfolding of `LieAlgebra.bracketAlt`. -/
theorem bracketAlt_def :
    bracketAlt R g = (TauCeti.LieModule.Cohomology.twoCochainEquiv R g g).symm
      ⟨LieModule.toEnd R g g, lie_self⟩ := rfl

@[simp, grind =]
theorem bracketAlt_apply (v : Fin 2 → g) : bracketAlt R g v = ⁅v 0, v 1⁆ := by
  rw [bracketAlt_def, TauCeti.LieModule.Cohomology.twoCochainEquiv_symm_apply]
  rfl

theorem bracketAlt_pair (x y : g) : bracketAlt R g ![x, y] = ⁅x, y⁆ := by
  simp

theorem bracketAlt_curryLeft_apply (x y : g) : (bracketAlt R g).curryLeft x ![y] = ⁅x, y⁆ := by
  simp [curryLeft_apply_apply]

theorem bracketAlt_compLinearMap (φ : g →ₗ⁅R⁆ g) :
    (bracketAlt R g).compLinearMap φ.toLinearMap =
      φ.toLinearMap.compAlternatingMap (bracketAlt R g) := by
  ext v
  simp [compLinearMap_apply, LinearMap.compAlternatingMap_apply]

private lemma modSumCongr_fin2_fin1_well_defined (σ₁ σ₂ : Perm (Fin 2 ⊕ Fin 1))
    (H : QuotientGroup.leftRel (Perm.sumCongrHom (Fin 2) (Fin 1)).range σ₁ σ₂) :
    σ₁ (Sum.inr 0) = σ₂ (Sum.inr 0) := by
  rw [QuotientGroup.leftRel_apply] at H
  obtain ⟨⟨sl, sr⟩, h⟩ := H
  replace h := inv_mul_eq_iff_eq_mul.mp h.symm
  have hsr : sr 0 = 0 := Subsingleton.elim _ _
  calc σ₁ (Sum.inr 0) = σ₁ ((Perm.sumCongrHom (Fin 2) (Fin 1) (sl, sr)) (Sum.inr 0)) := by
        simp [hsr]
    _ = (σ₁ * Perm.sumCongrHom (Fin 2) (Fin 1) (sl, sr)) (Sum.inr 0) := rfl
    _ = σ₂ (Sum.inr 0) := by rw [← h]

private lemma perm_fix_inr0_mem_range (τ : Perm (Fin 2 ⊕ Fin 1))
    (hτ : τ (Sum.inr 0) = Sum.inr 0) :
    τ ∈ (Perm.sumCongrHom (Fin 2) (Fin 1)).range := by
  have hL : ∀ a : Fin 2, ∃ a' : Fin 2, τ (Sum.inl a) = Sum.inl a' := fun a ↦ by
    cases ha : τ (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b =>
      exfalso
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      cases τ.injective (ha.trans hτ.symm)
  have hLinv : ∀ a : Fin 2, ∃ a' : Fin 2, τ⁻¹ (Sum.inl a) = Sum.inl a' := fun a ↦ by
    cases ha : τ⁻¹ (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b =>
      exfalso
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      have hinj := congrArg τ ha
      simp [hτ] at hinj
  let sl : Perm (Fin 2) :=
    { toFun := fun a ↦ (hL a).choose
      invFun := fun a ↦ (hLinv a).choose
      left_inv := fun a ↦ by
        apply Sum.inl.inj
        rw [← (hLinv _).choose_spec, ← (hL _).choose_spec]
        simp
      right_inv := fun a ↦ by
        apply Sum.inl.inj
        rw [← (hL _).choose_spec, ← (hLinv _).choose_spec]
        simp }
  refine ⟨(sl, 1), ?_⟩
  ext x
  rcases x with a | b
  · exact (hL a).choose_spec.symm
  · have hb : b = 0 := Subsingleton.elim _ _
    subst hb
    simpa using hτ.symm

private noncomputable def modSumCongr21Equiv :
    Perm.ModSumCongr (Fin 2) (Fin 1) ≃ Fin 2 ⊕ Fin 1 where
  toFun q := Quotient.liftOn' q (fun σ ↦ σ (Sum.inr 0)) modSumCongr_fin2_fin1_well_defined
  invFun
    | Sum.inl i => Quotient.mk'' (Equiv.swap (Sum.inl i) (Sum.inr 0))
    | Sum.inr 0 => Quotient.mk'' (1 : Perm (Fin 2 ⊕ Fin 1))
  left_inv q := by
    induction q using Quotient.inductionOn' with | _ σ
    rcases hσ : σ (Sum.inr 0) with i | j
    · change (match σ (Sum.inr 0) with
        | Sum.inl i => Quotient.mk'' (Equiv.swap (Sum.inl i) (Sum.inr 0))
        | Sum.inr 0 => Quotient.mk'' (1 : Perm (Fin 2 ⊕ Fin 1))) = Quotient.mk'' σ
      rw [hσ]
      refine Quotient.sound' ((@QuotientGroup.leftRel_apply (Perm (Fin 2 ⊕ Fin 1)) _
        (Perm.sumCongrHom (Fin 2) (Fin 1)).range _ _).mpr ?_)
      exact perm_fix_inr0_mem_range ((Equiv.swap (Sum.inl i) (Sum.inr 0))⁻¹ * σ) (by simp [hσ])
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      change (match σ (Sum.inr 0) with
        | Sum.inl i => Quotient.mk'' (Equiv.swap (Sum.inl i) (Sum.inr 0))
        | Sum.inr 0 => Quotient.mk'' (1 : Perm (Fin 2 ⊕ Fin 1))) = Quotient.mk'' σ
      rw [hσ]
      refine Quotient.sound' ((@QuotientGroup.leftRel_apply (Perm (Fin 2 ⊕ Fin 1)) _
        (Perm.sumCongrHom (Fin 2) (Fin 1)).range _ _).mpr ?_)
      exact perm_fix_inr0_mem_range ((1 : Perm (Fin 2 ⊕ Fin 1))⁻¹ * σ) (by simpa using hσ)
  right_inv x := by
    rcases x with i | j
    · simp
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp

/-- The Nijenhuis–Richardson self-composition of `bracketAlt R g` vanishes identically over any
commutative ring `R`, expressing the Jacobi identity of `g`. -/
theorem bracketAlt_compNR_self :
    compNR 2 2 (bracketAlt R g) (bracketAlt R g) = 0 := by
  ext v
  simp only [compNR_succ_left, domDomCongr_apply, compNRSucc_apply, unshuffleAlternating_apply,
    zero_apply]
  rw [← Fintype.sum_equiv modSumCongr21Equiv.symm _ _ fun _ ↦ rfl]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  change unshuffleSummand ((curryLeft (bracketAlt R g)).compAlternatingMap (bracketAlt R g))
        (Quotient.mk'' (Equiv.swap (Sum.inl 0) (Sum.inr 0))) (v ∘ finSumFinEquiv) +
      unshuffleSummand ((curryLeft (bracketAlt R g)).compAlternatingMap (bracketAlt R g))
        (Quotient.mk'' (Equiv.swap (Sum.inl 1) (Sum.inr 0))) (v ∘ finSumFinEquiv) +
      unshuffleSummand ((curryLeft (bracketAlt R g)).compAlternatingMap (bracketAlt R g))
        (Quotient.mk'' (1 : Perm (Fin 2 ⊕ Fin 1))) (v ∘ finSumFinEquiv) = 0
  rw [unshuffleSummand_mk, unshuffleSummand_mk, unshuffleSummand_mk]
  have hs0 : Perm.sign (Equiv.swap (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inr 0)) = -1 :=
    Perm.sign_swap (by decide)
  have hs1 : Perm.sign (Equiv.swap (Sum.inl 1 : Fin 2 ⊕ Fin 1) (Sum.inr 0)) = -1 :=
    Perm.sign_swap (by decide)
  rw [hs0, hs1, Perm.sign_one, one_smul, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
  simp only [LinearMap.compAlternatingMap_apply, curryLeft_apply_apply, Function.comp_apply,
    bracketAlt_apply, Matrix.vecCons]
  have h1 : -⁅⁅v (finSumFinEquiv (Equiv.swap (Sum.inl 0) (Sum.inr (0 : Fin 1)) (Sum.inl 0))),
      v (finSumFinEquiv (Equiv.swap (Sum.inl 0) (Sum.inr (0 : Fin 1)) (Sum.inl 1)))⁆,
      v (finSumFinEquiv (Equiv.swap (Sum.inl 0) (Sum.inr (0 : Fin 1)) (Sum.inr 0)))⁆ =
      ⁅⁅v 1, v 2⁆, v 0⁆ := by
    have ha : finSumFinEquiv (Equiv.swap (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inr 0) (Sum.inl 0)) =
        2 := by decide
    have hb : finSumFinEquiv (Equiv.swap (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inr 0) (Sum.inl 1)) =
        1 := by decide
    have hc : finSumFinEquiv (Equiv.swap (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inr 0) (Sum.inr 0)) =
        0 := by decide
    rw [ha, hb, hc, ← lie_skew (v 2) (v 1), neg_lie, neg_neg]
  have h2 : -⁅⁅v (finSumFinEquiv (Equiv.swap (Sum.inl 1) (Sum.inr (0 : Fin 1)) (Sum.inl 0))),
      v (finSumFinEquiv (Equiv.swap (Sum.inl 1) (Sum.inr (0 : Fin 1)) (Sum.inl 1)))⁆,
      v (finSumFinEquiv (Equiv.swap (Sum.inl 1) (Sum.inr (0 : Fin 1)) (Sum.inr 0)))⁆ =
      -⁅⁅v 0, v 2⁆, v 1⁆ := by
    have ha : finSumFinEquiv (Equiv.swap (Sum.inl 1 : Fin 2 ⊕ Fin 1) (Sum.inr 0) (Sum.inl 0)) =
        0 := by decide
    have hb : finSumFinEquiv (Equiv.swap (Sum.inl 1 : Fin 2 ⊕ Fin 1) (Sum.inr 0) (Sum.inl 1)) =
        2 := by decide
    have hc : finSumFinEquiv (Equiv.swap (Sum.inl 1 : Fin 2 ⊕ Fin 1) (Sum.inr 0) (Sum.inr 0)) =
        1 := by decide
    rw [ha, hb, hc]
  have h3 : ⁅⁅v (finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inl 0))),
      v (finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inl 1)))⁆,
      v (finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inr 0)))⁆ = ⁅⁅v 0, v 1⁆, v 2⁆ := by
    have ha : finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inl 0)) = 0 := by decide
    have hb : finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inl 1)) = 1 := by decide
    have hc : finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inr 0)) = 2 := by decide
    rw [ha, hb, hc]
  change (-⁅⁅v (finSumFinEquiv (Equiv.swap (Sum.inl 0) (Sum.inr (0 : Fin 1)) (Sum.inl 0))),
      v (finSumFinEquiv (Equiv.swap (Sum.inl 0) (Sum.inr (0 : Fin 1)) (Sum.inl 1)))⁆,
      v (finSumFinEquiv (Equiv.swap (Sum.inl 0) (Sum.inr (0 : Fin 1)) (Sum.inr 0)))⁆ +
    -⁅⁅v (finSumFinEquiv (Equiv.swap (Sum.inl 1) (Sum.inr (0 : Fin 1)) (Sum.inl 0))),
      v (finSumFinEquiv (Equiv.swap (Sum.inl 1) (Sum.inr (0 : Fin 1)) (Sum.inl 1)))⁆,
      v (finSumFinEquiv (Equiv.swap (Sum.inl 1) (Sum.inr (0 : Fin 1)) (Sum.inr 0)))⁆) +
    ⁅⁅v (finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inl 0))),
      v (finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inl 1)))⁆,
      v (finSumFinEquiv ((1 : Perm (Fin 2 ⊕ Fin 1)) (Sum.inr 0)))⁆ = 0
  rw [h1, h2, h3]
  have hj := lie_jacobi (v 0) (v 1) (v 2)
  have e1 : ⁅⁅v 1, v 2⁆, v 0⁆ = -⁅v 0, ⁅v 1, v 2⁆⁆ := (lie_skew ⁅v 1, v 2⁆ (v 0)).symm
  have e2 : -⁅⁅v 0, v 2⁆, v 1⁆ = -⁅v 1, ⁅v 2, v 0⁆⁆ := by
    rw [← lie_skew (v 2) (v 0), lie_neg, ← lie_skew (v 1) ⁅v 0, v 2⁆, neg_neg]
  have e3 : ⁅⁅v 0, v 1⁆, v 2⁆ = -⁅v 2, ⁅v 0, v 1⁆⁆ := (lie_skew ⁅v 0, v 1⁆ (v 2)).symm
  rw [e1, e2, e3, ← neg_add, ← neg_add, hj, neg_zero]

/-- In `AlternatingCochain R g`, `[lof 2 (bracketAlt R g), lof 2 (bracketAlt R g)]_{NR} = 0`. -/
theorem bracketNR_lof_bracketAlt_self :
    bracketNR R g
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g))
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g)) = 0 := by
  rw [bracketNR_lof_lof, compNRDS_lof_lof, bracketAlt_compNR_self]
  simp

/-- Functoriality of `AlternatingMap.compNR` along a linear map `f : M →ₗ[R] N`. -/
theorem compNR_compLinearMap {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (p q : ℕ) (f : M →ₗ[R] N)
    {K₁ : N [⋀^Fin p]→ₗ[R] N} {K₀ : M [⋀^Fin p]→ₗ[R] M}
    {L₁ : N [⋀^Fin q]→ₗ[R] N} {L₀ : M [⋀^Fin q]→ₗ[R] M}
    (hK : K₁.compLinearMap f = f.compAlternatingMap K₀)
    (hL : L₁.compLinearMap f = f.compAlternatingMap L₀) :
    (compNR p q K₁ L₁).compLinearMap f = f.compAlternatingMap (compNR p q K₀ L₀) := by
  rcases p with _ | p'
  · ext v; simp
  · ext v
    have h := congrArg (fun g ↦ g (v ∘ finCongr (by omega : q + p' = (p' + 1) + q - 1)))
      (compNRSucc_compLinearMap f hK hL)
    simp only [compLinearMap_apply, LinearMap.compAlternatingMap_apply, compNR_succ_left,
      domDomCongr_apply] at h ⊢
    exact h

private lemma negOnePow_natCast_lw (n : ℕ) : (n : ℤ).negOnePow = (-1 : ℤˣ) ^ n := by
  induction n with
  | zero => simp
  | succ m hm => rw [Nat.cast_succ, Int.negOnePow_succ, hm, pow_succ', neg_mul, one_mul]

variable (R g) in
/-- The homogeneous Nijenhuis–Richardson differential `nrDiffAt R g k K = [μ, K]_{NR}` in degree
`k`, mapping `k`-cochains to `(k + 1)`-cochains. -/
noncomputable def nrDiffAt (k : ℕ) :
    (g [⋀^Fin k]→ₗ[R] g) →ₗ[R] (g [⋀^Fin (k + 1)]→ₗ[R] g) where
  toFun K :=
    (compNR 2 k (bracketAlt R g) K).domDomCongr (finCongr (by omega : 2 + k - 1 = k + 1)) -
      (((k : ℤ) - 1).negOnePow •
        (compNR k 2 K (bracketAlt R g)).domDomCongr (finCongr (by omega : k + 2 - 1 = k + 1)))
  map_add' K₁ K₂ := by
    ext v
    simp only [map_add, LinearMap.add_apply, domDomCongr_apply, sub_apply, add_apply, smul_apply,
      smul_add]
    abel
  map_smul' c K := by
    ext v
    simp only [map_smul, LinearMap.smul_apply, domDomCongr_apply, sub_apply, smul_apply,
      RingHom.id_apply, smul_sub, smul_comm c]

theorem nrDiffAt_def (k : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) :
    nrDiffAt R g k K =
      (compNR 2 k (bracketAlt R g) K).domDomCongr (finCongr (by omega : 2 + k - 1 = k + 1)) -
        (((k : ℤ) - 1).negOnePow •
          (compNR k 2 K (bracketAlt R g)).domDomCongr (finCongr (by omega : k + 2 - 1 = k + 1))) :=
  rfl

variable (R g) in
/-- Total Nijenhuis–Richardson differential `nrDiff R g := [lof 2 (bracketAlt R g), -]_{NR}` on
`AlternatingCochain R g`. -/
noncomputable def nrDiff : AlternatingCochain R g →ₗ[R] AlternatingCochain R g :=
  bracketNR R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g))

theorem nrDiff_def :
    nrDiff R g =
      bracketNR R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g)) := rfl

/-- Reindexing the arity of an alternating map across `finCongr h` preserves its `DirectSum.lof`
image. -/
theorem lof_domDomCongr_finCongr {M : Type*} [AddCommGroup M] [Module R M]
    {a b : ℕ} (h : a = b) (K : M [⋀^Fin a]→ₗ[R] M) :
    DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) b (K.domDomCongr (finCongr h)) =
      DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) a K := by
  subst h; simp

@[simp]
theorem nrDiff_lof (k : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) :
    nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K) =
      DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (k + 1) (nrDiffAt R g k K) := by
  rw [nrDiff_def, bracketNR_lof_lof, compNRDS_lof_lof, compNRDS_lof_lof, nrDiffAt_def, map_sub,
    LinearMap.map_smul_of_tower, lof_domDomCongr_finCongr, lof_domDomCongr_finCongr]
  have h1 : (((2 : ℕ) : ℤ) - 1) * ((k : ℤ) - 1) = (k : ℤ) - 1 := by norm_num
  rw [h1]

theorem nrDiffAt_compLinearMap (k : ℕ) (φ : g →ₗ⁅R⁆ g) {K : g [⋀^Fin k]→ₗ[R] g}
    (hK : K.compLinearMap φ.toLinearMap = φ.toLinearMap.compAlternatingMap K) :
    (nrDiffAt R g k K).compLinearMap φ.toLinearMap =
      φ.toLinearMap.compAlternatingMap (nrDiffAt R g k K) := by
  have h1 := compNR_compLinearMap 2 k φ.toLinearMap (bracketAlt_compLinearMap φ) hK
  have h2 := compNR_compLinearMap k 2 φ.toLinearMap hK (bracketAlt_compLinearMap φ)
  ext v
  simp only [nrDiffAt_def, compLinearMap_apply, LinearMap.compAlternatingMap_apply, sub_apply,
    smul_apply, domDomCongr_apply, map_sub, LinearMap.map_smul_of_tower]
  have h1v := congrArg (· (v ∘ finCongr (by omega : 2 + k - 1 = k + 1))) h1
  have h2v := congrArg (· (v ∘ finCongr (by omega : k + 2 - 1 = k + 1))) h2
  simp only [compLinearMap_apply, LinearMap.compAlternatingMap_apply] at h1v h2v
  change compNR 2 k (bracketAlt R g) K
      (fun i ↦ φ.toLinearMap ((v ∘ finCongr (by omega : 2 + k - 1 = k + 1)) i)) -
    ((k : ℤ) - 1).negOnePow • compNR k 2 K (bracketAlt R g)
      (fun i ↦ φ.toLinearMap ((v ∘ finCongr (by omega : k + 2 - 1 = k + 1)) i)) = _
  rw [h1v, h2v]

private lemma compNR_one_eq_alternatingDerivation :
    ∀ (k : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) (f : g →ₗ[R] g),
      (compNR k 1 K ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f)).domDomCongr
          (finCongr (by omega : k + 1 - 1 = k)) =
        f.alternatingDerivation K := by
  intro k
  induction k with
  | zero =>
    intro K f
    ext v
    simp only [domDomCongr_apply, LinearMap.alternatingDerivation_apply, Finset.univ_eq_empty,
      Finset.sum_empty]
    rw [compNR_zero_left]
    rfl
  | succ k ih =>
    intro K f
    rcases k with _ | k'
    · ext v
      have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      simp only [domDomCongr_apply, LinearMap.alternatingDerivation_apply,
        Matrix.cons_val_fin_one]
      rw [compNR_one_left]
      have hupd : Function.update ![v 0] (0 : Fin 1) (f (v 0)) = ![f (v 0)] := by
        ext i; fin_cases i; simp
      have hfin : ∑ x : Fin 1, K (Function.update ![v 0] x (f (v 0))) =
          K (Function.update ![v 0] 0 (f (v 0))) := Fin.sum_univ_one _
      rw [hfin, hupd]
      congr 1; ext i; fin_cases i
      change (TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f
        ((![v 0] ∘ finCongr (by omega : 1 + 1 - 1 = 1)) ∘ finCongr (by omega : 1 = 1 + 1 - 1)) =
        f (v 0)
      rw [TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply]
      rfl
    · apply AlternatingMap.curryLeft_injective
      ext x v
      have hcur := congrArg (· v)
        (curryLeft_compNR K ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f) x)
      simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, pow_zero,
        one_smul] at hcur ⊢
      have h1 : compNR (k' + 2) 1 K
            ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f)
            (Matrix.vecCons x v ∘ finCongr (by omega : (k' + 2) + 1 - 1 = (k' + 1) + 1)) =
          compNR (k' + 2) 0 K
            (((TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f).curryLeft x)
            (v ∘ finCongr (by omega : k' + 2 + 0 - 1 = k' + 1)) +
          compNR (k' + 1) 1 (K.curryLeft x)
            ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f)
            (v ∘ finCongr (by omega : k' + 1 + 1 - 1 = k' + 1)) := by
        convert hcur using 2
      have h0 : compNR (k' + 2) 0 K
            (((TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f).curryLeft x)
            (v ∘ finCongr (by omega : k' + 2 + 0 - 1 = k' + 1)) =
          K (Matrix.vecCons (f x) v) := by
        rw [curryLeft_compNR_zero_right]
        simp only [domDomCongr_apply, curryLeft_apply_apply,
          TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply]
        congr 1
      have ihv := congrArg (· v) (ih (K.curryLeft x) f)
      simp only [domDomCongr_apply] at ihv
      change compNR (k' + 2) 1 K
          ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm f)
          (Matrix.vecCons x v ∘ finCongr (by omega : (k' + 2) + 1 - 1 = (k' + 1) + 1)) = _
      rw [h1, h0, ihv, LinearMap.alternatingDerivation_apply, LinearMap.alternatingDerivation_apply]
      rw [Fin.sum_univ_succ (n := k' + 1)]
      congr 1
      · congr 1
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [curryLeft_apply_apply]
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        | succ m =>
          by_cases hm : m = j
          · subst hm; simp
          · simp [Function.update_of_ne hm, Function.update_of_ne (Fin.succ_inj.ne.mpr hm)]

private lemma bracketAlt_curryLeft_eq_oneCochain (x : g) :
    (bracketAlt R g).curryLeft x =
      (TauCeti.LieModule.Cohomology.oneCochainEquiv R g g).symm (LieModule.toEnd R g g x) := by
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply]
  simp

private lemma curryLeft_nrDiffAt_zero (K : g [⋀^Fin 0]→ₗ[R] g) (x : g) :
    (nrDiffAt R g 0 K).curryLeft x = -⁅x, K⁆ := by
  ext v
  simp only [nrDiffAt_def, curryLeft_apply_apply, sub_apply, smul_apply, domDomCongr_apply,
    compNR_zero_left, zero_apply, smul_zero, sub_zero, _root_.neg_apply,
    AlternatingMap.lie_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rw [curryLeft_compNR_zero_right]
  simp only [domDomCongr_apply, curryLeft_apply_apply, bracketAlt_apply]
  have h0 : Matrix.vecCons (K ![])
      ((Matrix.vecCons x v ∘ finCongr (by omega : 2 + 0 - 1 = 0 + 1)) ∘
        finCongr (by omega : 1 = 2 + 0 - 1)) 0 = K ![] := rfl
  have h1 : Matrix.vecCons (K ![])
      ((Matrix.vecCons x v ∘ finCongr (by omega : 2 + 0 - 1 = 0 + 1)) ∘
        finCongr (by omega : 1 = 2 + 0 - 1)) 1 = x := rfl
  rw [h0, h1, ← lie_skew, Subsingleton.elim v ![]]

private lemma curryLeft_nrDiffAt_succ (k : ℕ) (K : g [⋀^Fin (k + 1)]→ₗ[R] g) (x : g) :
    (nrDiffAt R g (k + 1) K).curryLeft x =
      ((-1 : ℤˣ) ^ k) • ⁅x, K⁆ + nrDiffAt R g k (K.curryLeft x) := by
  ext v
  have hA := congrArg (· (v ∘ finCongr (by omega : 0 + k + 1 = k + 1)))
    (curryLeft_compNR (bracketAlt R g) K x)
  have hB : ((compNR (k + 1) 2 K (bracketAlt R g)).domDomCongr
        (finCongr (by omega : k + 1 + 2 - 1 = k + 1 + 1))).curryLeft x v =
      compNR (k + 1) 1 K ((bracketAlt R g).curryLeft x)
        (v ∘ finCongr (by omega : k + 1 + 1 - 1 = k + 1)) -
      compNR k 2 (K.curryLeft x) (bracketAlt R g)
        (v ∘ finCongr (by omega : k + 2 - 1 = k + 1)) := by
    rcases k with _ | k'
    · simp only [curryLeft_apply_apply, domDomCongr_apply, compNR_zero_left, zero_apply, sub_zero]
      rw [compNR_one_left, compNR_one_left]
      rfl
    · have hc := congrArg (· (v ∘ finCongr (by omega : k' + 1 + 1 = k' + 1 + 1)))
        (curryLeft_compNR K (bracketAlt R g) x)
      simp only [curryLeft_apply_apply, add_apply, domDomCongr_apply, pow_one,
        Units.neg_smul, one_smul, _root_.neg_apply] at hc ⊢
      rw [← sub_eq_add_neg] at hc
      have hv1 : Matrix.vecCons x (v ∘ finCongr (by omega : k' + 1 + 1 = k' + 1 + 1)) ∘
            finCongr (by omega : (k' + 2) + (1 + 1) - 1 = (k' + 1 + 1) + 1) =
          Matrix.vecCons x v ∘ finCongr (by omega : (k' + 1 + 1) + 2 - 1 = (k' + 1 + 1) + 1) := by
        funext ⟨j, hj⟩; cases j <;> rfl
      have hv2 : (v ∘ finCongr (by omega : k' + 1 + 1 = k' + 1 + 1)) ∘
            finCongr (by omega : (k' + 2) + 1 - 1 = k' + 1 + 1) =
          v ∘ finCongr (by omega : (k' + 1 + 1) + 1 - 1 = k' + 1 + 1) := by
        funext ⟨j, hj⟩; rfl
      rw [hv1, hv2] at hc
      exact hc
  have hAd1 : compNR 1 (k + 1) ((bracketAlt R g).curryLeft x) K
        (v ∘ finCongr (by omega : 1 + (k + 1) - 1 = k + 1)) = ⁅x, K v⁆ := by
    rw [compNR_one_left]
    have hv : (v ∘ finCongr (by omega : 1 + (k + 1) - 1 = k + 1)) ∘
        finCongr (by omega : k + 1 = 1 + (k + 1) - 1) = v := rfl
    rw [hv, bracketAlt_curryLeft_apply]
  have hDer : compNR (k + 1) 1 K ((bracketAlt R g).curryLeft x)
        (v ∘ finCongr (by omega : k + 1 + 1 - 1 = k + 1)) =
      (LieModule.toEnd R g g x).alternatingDerivation K v := by
    rw [bracketAlt_curryLeft_eq_oneCochain]
    have h := congrArg (· v)
      (compNR_one_eq_alternatingDerivation (k + 1) K (LieModule.toEnd R g g x))
    simpa [domDomCongr_apply] using h
  have hSgn : (((k + 1 : ℕ) : ℤ) - 1).negOnePow = (-1 : ℤˣ) ^ k := by
    rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, negOnePow_natCast_lw]
  have hSgnPrev : ((k : ℤ) - 1).negOnePow = -((-1 : ℤˣ) ^ k) := by
    have : (k : ℤ) - 1 = (k : ℤ) + (-1 : ℤ) := by ring
    rw [this, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, negOnePow_natCast_lw,
      mul_neg, mul_one]
  simp only [nrDiffAt_def, curryLeft_apply_apply, sub_apply, add_apply, smul_apply,
    domDomCongr_apply] at hA hB ⊢
  have hA' : compNR 2 (k + 1) (bracketAlt R g) K
        (Matrix.vecCons x v ∘ finCongr (by omega : 2 + (k + 1) - 1 = k + 1 + 1)) =
      compNR 2 k (bracketAlt R g) (K.curryLeft x)
        (v ∘ finCongr (by omega : 2 + k - 1 = k + 1)) +
      ((-1 : ℤˣ) ^ k) • ⁅x, K v⁆ := by
    rw [← hAd1]
    have h1 : Matrix.vecCons x v ∘ finCongr (by omega : 2 + (k + 1) - 1 = k + 1 + 1) =
        Matrix.vecCons x (v ∘ finCongr (by omega : 0 + k + 1 = k + 1)) ∘
          finCongr (by omega : (0 + 2) + (k + 1) - 1 = (0 + k + 1) + 1) := by
      funext ⟨j, hj⟩; cases j <;> rfl
    have h2 : v ∘ finCongr (by omega : 2 + k - 1 = k + 1) =
        (v ∘ finCongr (by omega : 0 + k + 1 = k + 1)) ∘
          finCongr (by omega : (0 + 2) + k - 1 = 0 + k + 1) := by
      funext ⟨j, hj⟩; rfl
    have h3 : v ∘ finCongr (by omega : 1 + (k + 1) - 1 = k + 1) =
        (v ∘ finCongr (by omega : 0 + k + 1 = k + 1)) ∘
          finCongr (by omega : (0 + 1) + (k + 1) - 1 = 0 + k + 1) := by
      funext ⟨j, hj⟩; rfl
    simpa only [Nat.zero_add, h1, h2, h3] using hA
  rw [hA', hB, hDer, hSgn, hSgnPrev]
  simp only [AlternatingMap.lie_def, sub_apply, LinearMap.compAlternatingMapₗ_apply,
    LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply, smul_sub, Units.neg_smul]
  abel

/-- Identification of the Nijenhuis–Richardson differential with the Chevalley–Eilenberg
differential: `nrDiffAt R g k K = (-1)^(k + 1) • d_k K`. -/
theorem nrDiffAt_eq_d (k : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) :
    nrDiffAt R g k K = ((-1 : ℤˣ) ^ (k + 1)) • TauCeti.LieModule.Cohomology.d R g g k K := by
  induction k with
  | zero =>
    apply AlternatingMap.curryLeft_injective
    ext x v
    have h := congrArg (· v) (curryLeft_nrDiffAt_zero K x)
    simp only [curryLeft_apply_apply, _root_.neg_apply] at h
    change (nrDiffAt R g 0 K).curryLeft x v =
      ((-1 : ℤˣ) ^ 1) • (TauCeti.LieModule.Cohomology.d R g g 0 K).curryLeft x v
    rw [curryLeft_nrDiffAt_zero, TauCeti.LieModule.Cohomology.curryLeft_d_zero, pow_one,
      Units.neg_smul, one_smul]
    rfl
  | succ k ih =>
    apply AlternatingMap.curryLeft_injective
    ext x v
    change (nrDiffAt R g (k + 1) K).curryLeft x v =
      ((-1 : ℤˣ) ^ (k + 2)) • (TauCeti.LieModule.Cohomology.d R g g (k + 1) K).curryLeft x v
    rw [curryLeft_nrDiffAt_succ, add_apply, smul_apply, ih (K.curryLeft x),
      TauCeti.LieModule.Cohomology.curryLeft_d_succ, sub_apply, smul_sub,
      show (-1 : ℤˣ) ^ (k + 2) = (-1 : ℤˣ) ^ k by
        rw [pow_add, show (-1 : ℤˣ) ^ 2 = 1 by decide, mul_one],
      show (-1 : ℤˣ) ^ (k + 1) = -((-1 : ℤˣ) ^ k) by
        rw [pow_succ, mul_neg, mul_one], smul_apply, Units.neg_smul]
    abel

/-- The homogeneous Nijenhuis–Richardson differential squares to zero over any commutative ring
`R`, with no invertibility hypothesis on `2`. -/
@[simp]
theorem nrDiffAt_nrDiffAt (k : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) :
    nrDiffAt R g (k + 1) (nrDiffAt R g k K) = 0 := by
  rw [nrDiffAt_eq_d, nrDiffAt_eq_d, LinearMap.map_smul_of_tower,
    TauCeti.LieModule.Cohomology.d_d, smul_zero, smul_zero]

/-- The total Nijenhuis–Richardson differential `nrDiff R g` squares to zero over any commutative
ring `R`. -/
@[simp]
theorem nrDiff_nrDiff (x : AlternatingCochain R g) :
    nrDiff R g (nrDiff R g x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k K =>
    change nrDiff R g (nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)) = 0
    rw [nrDiff_lof, nrDiff_lof, nrDiffAt_nrDiffAt, _root_.map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem nrDiff_mem_piece {p : ℤ} {x : AlternatingCochain R g}
    (hx : x ∈ alternatingCochainPiece R g p) :
    nrDiff R g x ∈ alternatingCochainPiece R g (p + 1) := by
  have hμ : DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g) ∈
      alternatingCochainPiece R g 2 := lof_mem_alternatingCochainPiece R g 2 (bracketAlt R g)
  have hmem := (isGradedLieAlgebra_bracketNR R g).bracket_mem hμ hx
  have hdeg : (2 : ℤ) + p + (-1 : ℤ) = p + 1 := by omega
  rwa [hdeg] at hmem

/-- `(AlternatingCochain R g, bracketNR R g, nrDiff R g)` is a shifted differential graded Lie
algebra of degree `-1` over any commutative ring `R`. -/
theorem isDGLieAlgebra_bracketNR :
    TauCeti.IsDGLieAlgebra (alternatingCochainPiece R g) (-1) (bracketNR R g) (nrDiff R g) where
  __ := isGradedLieAlgebra_bracketNR R g
  map_mem {_ _} hx := nrDiff_mem_piece hx
  sq_zero := nrDiff_nrDiff
  leibniz {p x} hx y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, smul_add, hy₁, hy₂]; abel
    | of q L =>
      have hμ : DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g) ∈
          alternatingCochainPiece R g 2 := lof_mem_alternatingCochainPiece R g 2 (bracketAlt R g)
      have hy : DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) q L ∈
          alternatingCochainPiece R g (q : ℤ) := lof_mem_alternatingCochainPiece R g q L
      have hj := (isGradedLieAlgebra_bracketNR R g).jacobi hμ hx hy
      rw [show ((2 : ℤ) + (-1 : ℤ)) * (p + (-1 : ℤ)) = p + (-1 : ℤ) by ring] at hj
      exact hj

/-- Explicit evaluation of `nrDiffAt R g 1 N` on a pair `(x, y)`:
`(nrDiffAt 1 N) ![x, y] = ⁅N ![x], y⁆ + ⁅x, N ![y]⁆ - N ![⁅x, y⁆]`. -/
theorem nrDiffAt_one_apply (N : g [⋀^Fin 1]→ₗ[R] g) (x y : g) :
    nrDiffAt R g 1 N ![x, y] = ⁅N ![x], y⁆ + ⁅x, N ![y]⁆ - N ![⁅x, y⁆] := by
  have h := congrArg (· ![y]) (curryLeft_nrDiffAt_succ 0 N x)
  simp only [curryLeft_apply_apply, pow_zero, one_smul, add_apply, AlternatingMap.lie_apply,
    Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_fin_one] at h
  have hupd : Function.update ![y] 0 ⁅x, y⁆ = ![⁅x, y⁆] := by ext i; fin_cases i; simp
  have h0 := congrArg (· ![]) (curryLeft_nrDiffAt_zero (N.curryLeft x) y)
  simp only [curryLeft_apply_apply, _root_.neg_apply, AlternatingMap.lie_apply,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h0
  have hxy : Matrix.vecCons x ![y] = ![x, y] := rfl
  have hx1 : Matrix.vecCons x ![] = ![x] := by ext i; fin_cases i; rfl
  rw [← hxy, h, hupd, h0, hx1, ← lie_skew (N ![x]) y]
  abel

end ChevalleyEilenbergNR


end LieAlgebra
